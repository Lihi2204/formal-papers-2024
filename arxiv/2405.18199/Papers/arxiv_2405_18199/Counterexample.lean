module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v2), https://arxiv.org/abs/2405.18199v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.CounterexampleTrajectory

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in `arXiv:2405.18199v2`

This module formalizes compiling Lean 4 refutations of two errata in Ahn and Cutkosky
(`arXiv:2405.18199v2`), proved entirely under standard Lean axioms (building on
`CounterexampleObjective` and `CounterexampleTrajectory`):

1. **Missing `1 / 2` regularizer factor**:
   `exists_not_isMinOn_without_half_scaleFreeFTRL_finOne` shows on `EuclideanSpace ℝ (Fin 1)`
   with `D = 1`, `g s = e₀`, `t = 2` that omitting the `1 / 2` factor shifts the closed-ball
   minimizer away from `Optimization.scaleFreeFTRL 1 g 2`.
2. **Omitted EMA variance contribution**:
   `exists_counterexample_thm_global` and `exists_counterexample_thm_coordinate` show that on the
   1D `C²` objective `ceF` satisfying both `Assump` and `AssumpCoordinate` at `λ = ε = 1`,
   `G = 101 / 50`, `σ = 1 / 100`, `C = 10 ^ 11`, and exact `β`, `D`, `T`, the averaged expected
   regularized stationarity strictly exceeds `(1 + (G + σ) / C) * ε`
   (resp. `(1 + ‖Gvec + σvec‖₁ / C) * ε`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Part 1: Erratum 1 -/

section ErratumFTRL

private abbrev ceE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma finOne_inner_ceE0 (v : EuclideanSpace ℝ (Fin 1)) : ⟪ceE0, v⟫ = v 0 := by
  simp [ceE0, PiLp.inner_apply]

private lemma finOne_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 1)) :
    (∑ i ∈ s, f i) 0 = ∑ i ∈ s, f i 0 := by
  simp only [← finOne_inner_ceE0, inner_sum]

/-- **Counterexample to `\label{ftrl}` without the `1 / 2` regularizer factor** on
`EuclideanSpace ℝ (Fin 1)`: with `D = 1`, `g s = e₀`, and `t = 2`, the iterate
`Optimization.scaleFreeFTRL 1 g 2 = -e₀` fails to minimize the unscaled objective
`z ↦ ∑ s < 2, ⟪g s, z⟫ + (√(∑ s < 2, ‖g s‖ ^ 2) / 1) * ‖z‖ ^ 2` over `Metric.closedBall 0 1`,
whose true minimizer is `-(√2 / 2) • e₀`. -/
theorem exists_not_isMinOn_without_half_scaleFreeFTRL_finOne :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
      ∑ s ∈ Finset.range 2, ⟪g s, z⟫ +
        (Real.sqrt (∑ s ∈ Finset.range 2, ‖g s‖ ^ 2) / (1 : ℝ)) * ‖z‖ ^ 2
    Optimization.scaleFreeFTRL 1 g 2 = -e₀ ∧
      IsMinOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (-(Real.sqrt 2 / 2) • e₀) ∧
      ¬ IsMinOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (Optimization.scaleFreeFTRL 1 g 2) := by
  dsimp only; let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ceE0
  have hne0 : ‖ceE0‖ = 1 := by simp [ceE0]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_sq : ∑ s ∈ Finset.range 2, ‖g s‖ ^ 2 = (2 : ℝ) := by simp [g, hne0]
  have hval : Optimization.scaleFreeFTRL 1 g 2 = -ceE0 := by
    rw [Optimization.scaleFreeFTRL_def, hsum_sq, show ∑ s ∈ Finset.range 2, g s = (2 : ℝ) • ceE0
      by simp [g]; module, smul_smul, show (1 : ℝ) / Real.sqrt 2 * 2 = Real.sqrt 2 by
      field_simp [(Real.sqrt_pos.2 two_pos).ne']; rw [hsq2]]
    have hn : ‖Real.sqrt 2 • ceE0‖ = Real.sqrt 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hne0, mul_one]
    rw [Optimization.clipBall_of_lt_norm (by rw [hn]; nlinarith [Real.sqrt_nonneg 2, hsq2]),
      hn, smul_smul, div_mul_cancel₀ 1 (Real.sqrt_pos.2 two_pos).ne', one_smul]
  have hf_eval : ∀ z : EuclideanSpace ℝ (Fin 1), ∑ s ∈ Finset.range 2, ⟪g s, z⟫ +
      (Real.sqrt (∑ s ∈ Finset.range 2, ‖g s‖ ^ 2) / (1 : ℝ)) * ‖z‖ ^ 2 =
      2 * z 0 + Real.sqrt 2 * (z 0) ^ 2 := fun z ↦ by
    rw [hsum_sq, div_one, Finset.sum_range_succ, Finset.sum_range_one,
      show ‖z‖ ^ 2 = (z 0) ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]]
    simp only [g, finOne_inner_ceE0]; ring
  have hcube : Real.sqrt 2 * (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 / 2 := by
    rw [div_pow, ← mul_div_assoc, show Real.sqrt 2 * Real.sqrt 2 ^ 2 = Real.sqrt 2 * 2 by rw [hsq2]]
    ring
  have hcoord : (-(Real.sqrt 2 / 2) • ceE0) 0 = -(Real.sqrt 2 / 2) := by simp [ceE0]
  refine ⟨hval, fun z _ ↦ ?_, fun hcontra ↦ ?_⟩
  · change (fun w ↦ _) _ ≤ (fun w ↦ _) _; dsimp only; rw [hf_eval, hf_eval, hcoord, neg_sq]
    have h3 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by rw [← mul_div_assoc, ← sq, hsq2]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (z 0 + Real.sqrt 2 / 2))]
  · have hmem : -(Real.sqrt 2 / 2) • ceE0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity), hne0, mul_one]; nlinarith [Real.sqrt_nonneg 2, hsq2]
    have hle := hcontra hmem
    change (fun w ↦ _) _ ≤ (fun w ↦ _) _ at hle; dsimp only at hle
    rw [hval, hf_eval, hf_eval, hcoord, show (-ceE0) 0 = -1 by simp [ceE0], neg_sq, neg_sq,
      hcube] at hle
    nlinarith [Real.sqrt_nonneg 2, hsq2]

end ErratumFTRL

/-! ### Part 2: EMA Lag, Dirichlet Bound, Trough Counting, and Main Refutations -/

section MainRefutation

private def ceK1 : ℕ := 30 * 10 ^ 24
private lemma ceK1_cast : (ceK1 : ℝ) = 30 * (10 : ℝ) ^ 24 := by unfold ceK1; norm_num
private lemma ceK1_lt_ceT0 : ceK1 < ceT0 := Nat.cast_lt.1 (lt_of_mul_lt_mul_left (by
  have hdk : ceD * (ceK1 : ℝ) = 15 / 2 := by rw [ceD_val, ceK1_cast]; norm_num
  have hD1 : ceD < 1 := by rw [ceD_val]; norm_num
  linarith [ceM_sub_one_lt_ceD_mul_ceT0_succ, ceM_bounds.2, ceN_cast] :
  ceD * (ceK1 : ℝ) < ceD * (ceT0 : ℝ)) ceD_pos.le)

private lemma sum_nat_mul_pow (β : ℝ) (n : ℕ) :
    (1 - β) ^ 2 * ∑ u ∈ Finset.range n, (u : ℝ) * β ^ u =
      β * (1 - β ^ n) - (1 - β) * (n : ℝ) * β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring

private lemma mul_exp_neg_le_of_ge_thirty {y : ℝ} (hy : 30 ≤ y) :
    y * Real.exp (-y) ≤ 1 / (10 : ℝ) ^ 6 := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : 2 * (10 : ℝ) ^ 6 ≤ Real.exp (y / 2) := by
    have hpow : (27 / 10 : ℝ) ^ 15 < (Real.exp 1) ^ 15 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((15 : ℕ) : ℝ) * 1 = (15 : ℝ) by norm_num] at hpow
    exact (le_of_lt (lt_trans (by norm_num) hpow)).trans (Real.exp_le_exp.2 (by linarith))
  have hprod : y * (10 : ℝ) ^ 6 ≤ Real.exp y := by
    rw [show y = y / 2 + y / 2 by ring, Real.exp_add]
    nlinarith [mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]; linarith

private lemma ceXBar_coord_good {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) {k : ℕ}
    (hk1 : ceK1 ≤ k) (hk0 : k < ceT0) :
    0 ≤ ceXBar (k + 1) ω 0 ∧ ceXBar (k + 1) ω 0 ≤ ceM ∧
    |ceXBar (k + 1) ω 0 - (ceD * (k : ℝ) - ceBeta / 4)| ≤ 11 / 100000 := by
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hcoord : ceXBar (k + 1) ω 0 =
      ∑ s ∈ Finset.range (k + 1), emaWeight ceBeta (k + 1) s * ceX (s + 1) ω 0 := by
    change o2ncXBar 0 ceStoGrad ceBeta (scaleFreeFTRLAlg ceD) (k + 1) ω 0 = _
    rw [o2ncXBar_succ_eq_sum _ _ ceBeta_pos ceBeta_lt_one, PiLp.smul_apply, smul_eq_mul,
      finOne_sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [emaWeight_def, mul_assoc]
  have hw_nn := emaWeight_nonneg ceBeta_pos ceBeta_lt_one hpos
  have hw_sum := sum_emaWeight_eq_one ceBeta_pos ceBeta_lt_one hpos
  have h1βk : 0 < 1 - ceBeta ^ (k + 1) :=
    sub_pos.2 (pow_lt_one₀ ceBeta_pos.le ceBeta_lt_one hpos.ne')
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoord]; exact Finset.sum_nonneg fun s hs ↦
      mul_nonneg (hw_nn s) (ceX_coord_good hω (by have := Finset.mem_range.1 hs; omega)).1
  · rw [hcoord]
    exact (Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
      (ceX_coord_good hω (by have := Finset.mem_range.1 hs; omega)).2.1 (hw_nn s)).trans_eq
      (by rw [← Finset.sum_mul, hw_sum, one_mul])
  have hdet : ∑ s ∈ Finset.range (k + 1), emaWeight ceBeta (k + 1) s * (ceD * (s : ℝ)) =
      ceD * (k : ℝ) - ceBeta / 4 +
        ceD * ((k + 1 : ℕ) : ℝ) * ceBeta ^ (k + 1) / (1 - ceBeta ^ (k + 1)) := by
    have hsub : ceD * (k : ℝ) -
        ∑ s ∈ Finset.range (k + 1), emaWeight ceBeta (k + 1) s * (ceD * (s : ℝ)) =
        ceD * ((1 - ceBeta) / (1 - ceBeta ^ (k + 1))) *
          ∑ u ∈ Finset.range (k + 1), (u : ℝ) * ceBeta ^ u := by
      have hks : ∑ s ∈ Finset.range (k + 1), emaWeight ceBeta (k + 1) s * (ceD * (k : ℝ)) =
          ceD * (k : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
      have href := Finset.sum_range_reflect (fun u ↦ (u : ℝ) * ceBeta ^ u) (k + 1)
      simp only [Nat.add_sub_cancel] at href
      rw [← hks, ← Finset.sum_sub_distrib, ← href, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [emaWeight_def, Nat.add_sub_cancel,
          Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]; ring
    have hceD : ceD = (1 - ceBeta) / 4 := by rw [ceD_eq, ceOneSubBeta]
    have h1β : 1 - ceBeta ≠ 0 := by rw [ceOneSubBeta]; exact ceTheta_pos.ne'
    have hterm : ceD * ((1 - ceBeta) / (1 - ceBeta ^ (k + 1))) *
        ∑ u ∈ Finset.range (k + 1), (u : ℝ) * ceBeta ^ u =
        ceBeta / 4 - ceD * ((k + 1 : ℕ) : ℝ) * ceBeta ^ (k + 1) / (1 - ceBeta ^ (k + 1)) := by
      rw [show ceD * ((1 - ceBeta) / (1 - ceBeta ^ (k + 1))) *
          ∑ u ∈ Finset.range (k + 1), (u : ℝ) * ceBeta ^ u =
          ((1 - ceBeta) ^ 2 * ∑ u ∈ Finset.range (k + 1), (u : ℝ) * ceBeta ^ u) /
            (4 * (1 - ceBeta ^ (k + 1))) by rw [hceD]; field_simp [h1βk.ne'],
        sum_nat_mul_pow, hceD]; field_simp [h1βk.ne', h1β]
    linarith
  have hnoise : |ceXBar (k + 1) ω 0 -
      ∑ s ∈ Finset.range (k + 1), emaWeight ceBeta (k + 1) s * (ceD * (s : ℝ))| ≤ ceDelta := by
    rw [hcoord, ← Finset.sum_sub_distrib]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nn s)])).trans ((Finset.sum_le_sum fun s hs ↦
        mul_le_mul_of_nonneg_left
          (ceX_coord_good hω (by have := Finset.mem_range.1 hs; omega)).2.2 (hw_nn s)).trans_eq
        (by rw [← Finset.sum_mul, hw_sum, one_mul]))
  have htail :
      ceD * ((k + 1 : ℕ) : ℝ) * ceBeta ^ (k + 1) / (1 - ceBeta ^ (k + 1)) ≤ 1 / 100000 := by
    let y : ℝ := ceTheta * ((k + 1 : ℕ) : ℝ)
    have hy30 : 30 ≤ y := by
      have hk1' : (ceK1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      have h30 : ceTheta * (ceK1 : ℝ) = 30 := by rw [ceTheta_eq, ceK1_cast]; norm_num
      dsimp [y]; nlinarith [ceTheta_pos]
    have hβ_le : ceBeta ^ (k + 1) ≤ Real.exp (-y) := by
      simpa [y, neg_mul] using ceBeta_pow_le_exp (k + 1)
    have hexp_le : Real.exp (-y) ≤ 1 / 2 := by nlinarith [mul_exp_neg_le_of_ge_thirty hy30]
    have hnum : ceD * ((k + 1 : ℕ) : ℝ) * ceBeta ^ (k + 1) ≤ (1 / 4) * (1 / (10 : ℝ) ^ 6) := by
      rw [ceD_eq, show ceTheta / 4 * ((k + 1 : ℕ) : ℝ) = y / 4 by dsimp [y]; ring]
      nlinarith [mul_le_mul_of_nonneg_left hβ_le (show 0 ≤ y / 4 by linarith),
        mul_exp_neg_le_of_ge_thirty hy30]
    rw [div_le_iff₀ h1βk]; linarith
  have hnn : 0 ≤ ceD * ((k + 1 : ℕ) : ℝ) * ceBeta ^ (k + 1) / (1 - ceBeta ^ (k + 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg ceD_pos.le (Nat.cast_nonneg _))
      (pow_nonneg ceBeta_pos.le _)) h1βk.le
  have hdel : ceDelta = 1 / 10000 := rfl
  rw [abs_le] at hnoise ⊢; constructor <;> linarith

private lemma abs_sum_cos_Ico_le (t₀ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : |∑ k ∈ Finset.Ico a b, Real.cos (t₀ + (k : ℝ) * α)| ≤ 4 / α := by
  have hsin : α / 4 ≤ Real.sin (α / 2) := by
    have := Real.sin_ge_sub_cube (x := α / 2) (by positivity); nlinarith [sq_nonneg α]
  have htel : 2 * Real.sin (α / 2) * ∑ k ∈ Finset.Ico a b, Real.cos (t₀ + (k : ℝ) * α) =
      Real.sin (t₀ + (b : ℝ) * α - α / 2) - Real.sin (t₀ + (a : ℝ) * α - α / 2) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ k : ℕ, 2 * Real.sin (α / 2) * Real.cos (t₀ + (k : ℝ) * α) =
        Real.sin (t₀ + ((k + 1 : ℕ) : ℝ) * α - α / 2) - Real.sin (t₀ + (k : ℝ) * α - α / 2) from
      fun k ↦ by rw [show t₀ + ((k + 1 : ℕ) : ℝ) * α - α / 2 = (t₀ + (k : ℝ) * α) + α / 2 by
        push_cast; ring, Real.sin_add, Real.sin_sub]; ring]
    linarith [Finset.sum_range_sub (fun k ↦ Real.sin (t₀ + (k : ℝ) * α - α / 2)) a,
      Finset.sum_range_sub (fun k ↦ Real.sin (t₀ + (k : ℝ) * α - α / 2)) b,
      Finset.sum_range_add_sum_Ico (fun k ↦ Real.sin (t₀ + ((k + 1 : ℕ) : ℝ) * α - α / 2) -
        Real.sin (t₀ + (k : ℝ) * α - α / 2)) hab]
  have h2le : |2 * Real.sin (α / 2) * ∑ k ∈ Finset.Ico a b, Real.cos (t₀ + (k : ℝ) * α)| ≤ 2 := by
    rw [htel]; exact (abs_sub _ _).trans (by
      linarith [Real.abs_sin_le_one (t₀ + (b : ℝ) * α - α / 2),
        Real.abs_sin_le_one (t₀ + (a : ℝ) * α - α / 2)])
  rw [abs_mul, abs_of_pos (by linarith)] at h2le
  rw [le_div_iff₀ hα0]; nlinarith [abs_nonneg (∑ k ∈ Finset.Ico a b, Real.cos (t₀ + (k : ℝ) * α))]

private lemma trough_excess_sum_ge :
    let t₀ : ℝ := -ceW * ceBeta / 4; let α : ℝ := ceW * ceD
    (4 / 10000 : ℝ) * (ceT : ℝ) ≤
      ∑ k ∈ Finset.Ico ceK1 ceT0, max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) := by
  intro t₀ α
  have hW_pos : 0 < ceW := by rw [ceW_eq]; norm_num
  have hB_pos : 0 ≤ ceB := by rw [ceB_eq]; norm_num
  have hα_pos : 0 < α := mul_pos hW_pos ceD_pos
  have hα_val : α = 7 / (20 * (10 : ℝ) ^ 24) := by dsimp [α]; rw [ceW_eq, ceD_val]; norm_num
  have ht0_bounds : -7 / 20 ≤ t₀ ∧ t₀ < 0 := by
    dsimp [t₀]; rw [ceW_eq]; constructor <;> nlinarith [ceBeta_pos, ceBeta_lt_one]
  have hm_ge : 10 ≤ ceMNat := Nat.cast_le.1 (lt_of_mul_lt_mul_right (by
    change (10 : ℝ) * ceP < ceM; linarith [ceM_bounds.2, ceN_cast, ceP_bounds.2] :
    (10 : ℝ) * ceP < (ceMNat : ℝ) * ceP) (by linarith [ceP_bounds.1])).le
  let aJ : ℕ → ℝ := fun j ↦ (2 * Real.pi * (j : ℝ) + Real.pi - 1 / 10 - t₀) / α
  let bJ : ℕ → ℝ := fun j ↦ (2 * Real.pi * (j : ℝ) + Real.pi + 1 / 10 - t₀) / α
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Icc (Nat.ceil (aJ j)) (Nat.floor (bJ j))
  have ha_nn : ∀ j : ℕ, 0 ≤ aJ j := fun j ↦
    div_nonneg (by nlinarith [Real.pi_gt_d2, Nat.cast_nonneg (α := ℝ) j]) hα_pos.le
  have hb_nn : ∀ j : ℕ, 0 ≤ bJ j := fun j ↦
    (ha_nn j).trans (div_le_div_of_nonneg_right (by linarith) hα_pos.le)
  have hI_mem : ∀ j ∈ Finset.Ico 3 (ceMNat - 2), ∀ k ∈ I j,
      |t₀ + (k : ℝ) * α - (2 * Real.pi * (j : ℝ) + Real.pi)| ≤ 1 / 10 := fun j _ k hk ↦ by
    have h1 := (div_le_iff₀ hα_pos).1
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (Finset.mem_Icc.1 hk).1))
    have h2 := (le_div_iff₀ hα_pos).1
      ((Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans (Nat.floor_le (hb_nn j)))
    rw [abs_le]; constructor <;> linarith
  have hI_sub : ∀ j ∈ Finset.Ico 3 (ceMNat - 2), I j ⊆ Finset.Ico ceK1 ceT0 := fun j hj k hk ↦ by
    have ⟨hj3, hjM⟩ := Finset.mem_Ico.1 hj; have hdist := abs_le.1 (hI_mem j hj k hk)
    refine Finset.mem_Ico.2 ⟨Nat.cast_le.1 (lt_of_mul_lt_mul_right ?_ hα_pos.le).le,
      Nat.cast_lt.1 (lt_of_mul_lt_mul_right ?_ hα_pos.le)⟩
    · have hka : (ceK1 : ℝ) * α = 21 / 2 := by rw [ceK1_cast, hα_val]; norm_num
      have hj3' : (3 : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj3; nlinarith [Real.pi_gt_d2]
    · have hjM' : (j : ℝ) + 3 ≤ (ceMNat : ℝ) := by exact_mod_cast (by omega : j + 3 ≤ ceMNat)
      have hwM : ceW * ceM = 2 * Real.pi * (ceMNat : ℝ) := by rw [ceW_mul_ceM]; push_cast; ring
      have hT0 : ceW * (ceM - 1) - α < (ceT0 : ℝ) * α := by
        have := mul_lt_mul_of_pos_left ceM_sub_one_lt_ceD_mul_ceT0_succ hW_pos
        dsimp [α]; linarith
      have hα1 : α < 1 := by rw [hα_val]; norm_num
      have hW : ceW = 7 / 5 := ceW_eq; nlinarith [Real.pi_gt_d2]
  have hI_disj : Set.PairwiseDisjoint (↑(Finset.Ico 3 (ceMNat - 2)) : Set ℕ) I := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    have h1 := abs_le.1 (hI_mem j₁ hj₁ k hk₁); have h2 := abs_le.1 (hI_mem j₂ hj₂ k hk₂)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · nlinarith [Real.pi_gt_d2, show (j₁ : ℝ) + 1 ≤ j₂ by exact_mod_cast Nat.succ_le_of_lt hlt]
    · nlinarith [Real.pi_gt_d2, show (j₂ : ℝ) + 1 ≤ j₁ by exact_mod_cast Nat.succ_le_of_lt hlt]
  have hI_card : ∀ j : ℕ, 19 / (100 * α) ≤ ((I j).card : ℝ) := fun j ↦ by
    have hdiff : bJ j - aJ j = 1 / (5 * α) := by dsimp [aJ, bJ]; field_simp [hα_pos.ne']; ring
    have hlo := Nat.ceil_lt_add_one (ha_nn j); have hhi := Nat.lt_floor_add_one (bJ j)
    have hα_sm : 100 * α < 1 := by rw [hα_val]; norm_num
    have h5 : (2 : ℝ) < 1 / (5 * α) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    have hle : Nat.ceil (aJ j) ≤ Nat.floor (bJ j) + 1 := by exact_mod_cast (by linarith :
      (Nat.ceil (aJ j) : ℝ) ≤ (Nat.floor (bJ j) : ℝ) + 1)
    rw [Nat.card_Icc, Nat.cast_sub hle]; push_cast
    have h1 : 1 ≤ 1 / (100 * α) := (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith [show 1 / (5 * α) - 1 / (100 * α) = 19 / (100 * α) by field_simp [hα_pos.ne']; ring]
  have hval : ∀ j ∈ Finset.Ico 3 (ceMNat - 2), ∀ k ∈ I j,
      (149 / 10000 : ℝ) ≤ max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) := fun j hj k hk ↦ by
    refine le_max_of_le_right ?_
    let δ : ℝ := t₀ + (k : ℝ) * α - (2 * Real.pi * (j : ℝ) + Real.pi)
    have hδ : |δ| ≤ 1 / 10 := hI_mem j hj k hk
    rw [show Real.cos (t₀ + (k : ℝ) * α) = -Real.cos δ by
      rw [show t₀ + (k : ℝ) * α = (δ + Real.pi) + (j : ℕ) * (2 * Real.pi) by dsimp [δ]; ring,
        (Real.cos_periodic.nat_mul j) (δ + Real.pi), Real.cos_add_pi]]
    have hδ2 : δ ^ 2 ≤ 1 / 100 := by nlinarith [sq_abs δ, abs_nonneg δ]
    rw [ceB_eq]; linarith [one_sub_sq_div_two_le_cos δ]
  have hbase : (4 / 10000 : ℝ) * (ceT : ℝ) ≤
      ((ceMNat - 5 : ℕ) : ℝ) * ((19 / (100 * α)) * (149 / 10000)) := by
    have hdiv : (999 / 1000 : ℝ) * (ceN : ℝ) / ceP ≤ ((ceMNat - 5 : ℕ) : ℝ) :=
      (div_le_iff₀ (by linarith [ceP_bounds.1] : 0 < ceP)).2 (by
        rw [Nat.cast_sub (by omega : 5 ≤ ceMNat), sub_mul]
        change (999 / 1000 : ℝ) * (ceN : ℝ) ≤ ceM - 5 * ceP
        linarith [ceM_bounds.2, ceP_bounds.2, ceN_cast])
    have hprod_eq : (ceN : ℝ) / ceP * (1 / α) = (ceT : ℝ) / (2 * Real.pi) := by
      have hPα : ceP * α = 2 * Real.pi * ceD := by dsimp [α]; rw [ceP_eq, ceW_eq]; field_simp
      rw [← ceD_mul_ceT, show ceD * (ceT : ℝ) / ceP * (1 / α) =
        ceD * (ceT : ℝ) / (ceP * α) by ring, hPα]; field_simp [ceD_pos.ne', Real.pi_pos.ne']
    have hstep := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (19 / (100 * α)) * (149 / 10000) by
      positivity)
    have hlhs : (999 / 1000 : ℝ) * (ceN : ℝ) / ceP * ((19 / (100 * α)) * (149 / 10000)) =
        ((999 / 1000 : ℝ) * (19 / 100) * (149 / 10000) / (2 * Real.pi)) * (ceT : ℝ) := by
      rw [show (999 / 1000 : ℝ) * (ceN : ℝ) / ceP * ((19 / (100 * α)) * (149 / 10000)) =
        (999 / 1000 : ℝ) * (19 / 100) * (149 / 10000) * ((ceN : ℝ) / ceP * (1 / α)) by ring,
        hprod_eq]; ring
    have hconst : (4 / 10000 : ℝ) ≤
        (999 / 1000 : ℝ) * (19 / 100) * (149 / 10000) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    exact (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _)).trans (hlhs ▸ hstep)
  calc (4 / 10000 : ℝ) * (ceT : ℝ)
      ≤ ∑ _j ∈ Finset.Ico 3 (ceMNat - 2), (19 / (100 * α)) * (149 / 10000) := by
        rw [Finset.sum_const, Nat.card_Ico, show ceMNat - 2 - 3 = ceMNat - 5 by omega, nsmul_eq_mul]
        exact hbase
    _ ≤ ∑ j ∈ Finset.Ico 3 (ceMNat - 2),
          ∑ k ∈ I j, max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) :=
        Finset.sum_le_sum fun j hj ↦ (mul_le_mul_of_nonneg_right (hI_card j) (by norm_num)).trans
          (by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum (hval j hj))
    _ = ∑ k ∈ (Finset.Ico 3 (ceMNat - 2)).biUnion I,
          max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) := (Finset.sum_biUnion hI_disj).symm
    _ ≤ ∑ k ∈ Finset.Ico ceK1 ceT0, max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hI_sub) fun _ _ _ ↦
          le_max_left 0 _

private lemma ce_path_sum_ge {ω : ℕ → ℝ × Unit} (hω : ω ∈ ceGoodEvent) :
    (1 + 3 / 10000 : ℝ) * (ceT : ℝ) ≤
      ∑ k ∈ Finset.range ceT, regStationNorm 1 ceF (ceXBar (k + 1) ω) := by
  let t₀ : ℝ := -ceW * ceBeta / 4; let α : ℝ := ceW * ceD
  have hW_pos : 0 < ceW := by rw [ceW_eq]; norm_num
  have hB_pos : 0 ≤ ceB := by rw [ceB_eq]; norm_num
  have hpt : ∀ k ∈ Finset.Ico ceK1 ceT0,
      (1 - 3 / 10000 : ℝ) + ceB * Real.cos (t₀ + (k : ℝ) * α) +
        2 * max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) ≤
      regStationNorm 1 ceF (ceXBar (k + 1) ω) := fun k hk ↦ by
    have ⟨hk1, hk0⟩ := Finset.mem_Ico.1 hk
    have ⟨hx0, hxM, hxerr⟩ := ceXBar_coord_good hω hk1 hk0
    have hreg := abs_ceF1Deriv_le_regStationNorm (ceXBar (k + 1) ω)
    rw [ceF1Deriv_on_Icc hx0 hxM, show -1 - ceB * Real.cos (ceW * ceXBar (k + 1) ω 0) =
      -(1 + ceB * Real.cos (ceW * ceXBar (k + 1) ω 0)) by ring, abs_neg] at hreg
    have h1 : |(1 + ceB * Real.cos (t₀ + (k : ℝ) * α)) -
        (1 + ceB * Real.cos (ceW * ceXBar (k + 1) ω 0))| ≤ 3 / 10000 := by
      have hcos_err : |Real.cos (ceW * ceXBar (k + 1) ω 0) - Real.cos (t₀ + (k : ℝ) * α)| ≤
          2 / 10000 := (Real.abs_cos_sub_cos_le _ _).trans (by
        rw [show ceW * ceXBar (k + 1) ω 0 - (t₀ + (k : ℝ) * α) =
            ceW * (ceXBar (k + 1) ω 0 - (ceD * (k : ℝ) - ceBeta / 4)) by dsimp [t₀, α]; ring,
          abs_mul, abs_of_nonneg hW_pos.le]; rw [ceW_eq]; linarith)
      rw [show (1 + ceB * Real.cos (t₀ + (k : ℝ) * α)) -
          (1 + ceB * Real.cos (ceW * ceXBar (k + 1) ω 0)) =
          -ceB * (Real.cos (ceW * ceXBar (k + 1) ω 0) - Real.cos (t₀ + (k : ℝ) * α)) by ring,
        abs_mul, abs_neg, abs_of_nonneg hB_pos]; rw [ceB_eq]; linarith
    have hsplit : |1 + ceB * Real.cos (t₀ + (k : ℝ) * α)| =
        (1 + ceB * Real.cos (t₀ + (k : ℝ) * α)) +
          2 * max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) := by
      rcases le_total 0 (1 + ceB * Real.cos (t₀ + (k : ℝ) * α)) with hu | hu
      · rw [abs_of_nonneg hu, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos hu, max_eq_right (by linarith)]; ring
    linarith [abs_sub_abs_le_abs_sub (1 + ceB * Real.cos (t₀ + (k : ℝ) * α))
      (1 + ceB * Real.cos (ceW * ceXBar (k + 1) ω 0))]
  have hcard_ge : (1 - 1 / 100000 : ℝ) * (ceT : ℝ) ≤ ((ceT0 - ceK1 : ℕ) : ℝ) := by
    have hD_diff : ceD * ((ceT : ℝ) - ((ceT0 - ceK1 : ℕ) : ℝ)) ≤ 26 := by
      rw [Nat.cast_sub ceK1_lt_ceT0.le]
      have hdk : ceD * (ceK1 : ℝ) = 15 / 2 := by rw [ceD_val, ceK1_cast]; norm_num
      have hD1 : ceD < 1 := by rw [ceD_val]; norm_num
      linarith [ceD_mul_ceT, ceM_sub_one_lt_ceD_mul_ceT0_succ, ceM_bounds.2]
    refine le_of_mul_le_mul_left ?_ ceD_pos
    have : ceD * ((1 / 100000 : ℝ) * (ceT : ℝ)) = (ceN : ℝ) / 100000 := by
      rw [show ceD * ((1 / 100000 : ℝ) * (ceT : ℝ)) = (ceD * (ceT : ℝ)) / 100000 by ring,
        ceD_mul_ceT]
    linarith [ceN_cast]
  have hdir : -(1 / 10000 : ℝ) * (ceT : ℝ) ≤
      ceB * ∑ k ∈ Finset.Ico ceK1 ceT0, Real.cos (t₀ + (k : ℝ) * α) := by
    have hα0 : 0 < α := mul_pos hW_pos ceD_pos
    have hα1 : α ≤ 1 := by dsimp [α]; rw [ceW_eq, ceD_val]; norm_num
    have hcos := (abs_le.1 (abs_sum_cos_Ico_le t₀ hα0 hα1 ceK1_lt_ceT0.le)).1
    have hbd : ceB * (4 / α) ≤ (1 / 10000 : ℝ) * (ceT : ℝ) := by
      dsimp [α]; rw [ceB_eq, ceW_eq, ceD_val, ceT_cast]; norm_num
    nlinarith
  have htrough := trough_excess_sum_ge
  calc (1 + 3 / 10000 : ℝ) * (ceT : ℝ)
      ≤ ((ceT0 - ceK1 : ℕ) : ℝ) * (1 - 3 / 10000) +
          ceB * (∑ k ∈ Finset.Ico ceK1 ceT0, Real.cos (t₀ + (k : ℝ) * α)) +
          2 * ∑ k ∈ Finset.Ico ceK1 ceT0, max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α)) := by
        nlinarith [show (0 : ℝ) ≤ (ceT : ℝ) from Nat.cast_nonneg _]
    _ = ∑ k ∈ Finset.Ico ceK1 ceT0, ((1 - 3 / 10000 : ℝ) + ceB * Real.cos (t₀ + (k : ℝ) * α) +
          2 * max 0 (-1 - ceB * Real.cos (t₀ + (k : ℝ) * α))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Ico ceK1 ceT0, regStationNorm 1 ceF (ceXBar (k + 1) ω) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ k ∈ Finset.range ceT, regStationNorm 1 ceF (ceXBar (k + 1) ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦
          Finset.mem_range.2 (lt_trans (Finset.mem_Ico.1 hk).2 ceT0_lt_ceT)) fun _ _ _ ↦
            regStationNorm_nonneg zero_le_one ceF _

/-- On the explicit 1D instance `ceF`, the averaged expected `(1, ·)`-stationarity strictly exceeds
the unadjusted `(1 + (G + σ) / C) * ε` upper bound from `\label{thm:global}` (and simultaneously
`\label{thm:coordinate}` at `d = 1` via `regStationNormL1_eq_regStationNorm_finOne`). -/
theorem ce_averaged_regStationNorm_gt (T : ℕ) (hT : T = ceT) :
    (1 + (ceG + ceSigma) / ceC) * 1 <
      (∑ k ∈ Finset.range T,
        ∫ ω, regStationNorm 1 ceF
          (o2ncXBar 0 ceStoGrad ceBeta (scaleFreeFTRLAlg ceD) (k + 1) ω)
          ∂(o2ncMeasure (Measure.dirac ()))) / (T : ℝ) := by
  subst hT
  have hint : ∀ k ∈ Finset.range ceT,
      Integrable (fun ω ↦ regStationNorm 1 ceF (ceXBar (k + 1) ω)) ceMu := fun k _ ↦
    integrable_regStationNorm_o2ncXBar ceAssump zero_le_one ceBeta (scaleFreeFTRLAlg ceD)
      (measurable_scaleFreeFTRLAlg ceD) (k + 1)
  have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range ceT,
      regStationNorm 1 ceF (ceXBar (k + 1) ω)) ceMu := integrable_finsetSum _ hint
  have hge : (1 - 1 / 10000 : ℝ) * ((1 + 3 / 10000) * (ceT : ℝ)) ≤
      ∑ k ∈ Finset.range ceT, ∫ ω, regStationNorm 1 ceF (ceXBar (k + 1) ω) ∂ceMu := by
    rw [← integral_finsetSum _ hint]
    refine ((mul_le_mul_of_nonneg_right measureReal_ceGoodEvent_ge (by positivity)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans ((setIntegral_mono_on
        (integrable_const _).integrableOn hsum_int.integrableOn measurableSet_ceGoodEvent
        fun _ hω ↦ ce_path_sum_ge hω).trans (setIntegral_le_integral hsum_int
          (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
            regStationNorm_nonneg zero_le_one ceF _)))
  have hTpos : (0 : ℝ) < (ceT : ℝ) := by rw [ceT_cast]; positivity
  have hgap : (1 + (ceG + ceSigma) / ceC) * 1 < (1 - 1 / 10000 : ℝ) * (1 + 3 / 10000) := by
    rw [ceG_eq, ceC_eq, ceSigma_eq]; norm_num
  rw [lt_div_iff₀ hTpos]; nlinarith

/-- **Refutation of the unadjusted bound in `\label{thm:global}`** (`arXiv:2405.18199v2`):
there exists a 1D smooth objective `F`, oracle `stoGrad`, noise law `ν`, and valid parameters
`(G, σ, C, λ, ε, T)` satisfying `Assump` and the exact `β`, `D`, `T` formulas of Theorem 1 for
which the averaged expected `(λ, ·)`-stationarity strictly exceeds `(1 + (G + σ) / C) * ε`. -/
theorem exists_counterexample_thm_global :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (stoGrad : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
      (ν : Measure Unit) (G σ C lam eps : ℝ) (T : ℕ)
      (hF : Assump F x₀ stoGrad ν G σ),
      0 < G ∧ 0 < σ ∧ 0 < C ∧ 0 < lam ∧ 0 < eps ∧ eps < 10 * C ∧
      let β := 1 - (eps / (10 * C)) ^ 2
      let D := (1 - β) * Real.sqrt eps / (4 * Real.sqrt lam)
      (T : ℝ) = (1 - β)⁻¹ * max (4 * hF.delta * Real.sqrt lam / (eps * Real.sqrt eps))
          (12 * C / eps) ∧
      0 < T ∧
      (1 + (G + σ) / C) * eps <
        (∑ k ∈ Finset.range T,
          ∫ ω, regStationNorm lam F
            (o2ncXBar x₀ stoGrad β (scaleFreeFTRLAlg D) (k + 1) ω)
            ∂(o2ncMeasure ν)) / (T : ℝ) :=
  ⟨ceF, 0, ceStoGrad, Measure.dirac (), ceG, ceSigma, ceC, 1, 1, ceT, ceAssump,
    by rw [ceG_eq]; norm_num, by rw [ceSigma_eq]; norm_num, by rw [ceC_eq]; positivity,
    one_pos, one_pos, by rw [ceC_eq]; norm_num,
    ceT_eq_paper_formula, ceT_pos, ce_averaged_regStationNorm_gt ceT rfl⟩

/-- **Refutation of the unadjusted bound in `\label{thm:coordinate}`** (`arXiv:2405.18199v2`)
at `d = 1`: using the same smooth 1D objective `ceF`, `ceAssumpCoordinate`, and `clippedAdamAlg`,
the averaged expected `(λ, ·)`-`L₁`-stationarity strictly exceeds
`(1 + l1Norm (Gvec + σvec) / C) * ε`. -/
theorem exists_counterexample_thm_coordinate :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1))
      (stoGrad : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
      (ν : Measure Unit) (Gvec σvec : EuclideanSpace ℝ (Fin 1)) (C lam eps : ℝ) (T : ℕ)
      (hF : AssumpCoordinate F x₀ stoGrad ν Gvec σvec),
      (∀ i, 0 < Gvec i) ∧ (∀ i, 0 < σvec i) ∧
      0 < C ∧ 0 < lam ∧ 0 < eps ∧ eps < 10 * C ∧
      let β := 1 - (eps / (10 * C)) ^ 2
      let D := (1 - β) * Real.sqrt eps / (4 * Real.sqrt (1 : ℝ) * Real.sqrt lam)
      (T : ℝ) = (1 - β)⁻¹ *
          max (4 * hF.delta * Real.sqrt (1 : ℝ) * Real.sqrt lam / (eps * Real.sqrt eps))
            (12 * C / eps) ∧
      0 < T ∧
      (1 + l1Norm (Gvec + σvec) / C) * eps <
        (∑ k ∈ Finset.range T,
          ∫ ω, regStationNormL1 lam F
            (o2ncXBar x₀ stoGrad β (clippedAdamAlg D) (k + 1) ω)
            ∂(o2ncMeasure ν)) / (T : ℝ) := by
  let Gvec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ceG
  let σvec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ceSigma
  have hG_pos : ∀ i, 0 < Gvec i := fun i ↦ by
    fin_cases i; simp [Gvec, EuclideanSpace.single, ceG_eq]
  have hσ_pos : ∀ i, 0 < σvec i := fun i ↦ by
    fin_cases i
    simp only [σvec, Fin.zero_eta, Fin.isValue, EuclideanSpace.single, PiLp.single_eq_same]
    rw [ceSigma_eq]; norm_num
  have hl1 : l1Norm (Gvec + σvec) = ceG + ceSigma := by
    rw [show Gvec + σvec = EuclideanSpace.single 0 (ceG + ceSigma) from
        (PiLp.single_add 2 0).symm,
      l1Norm_def, Fin.sum_univ_one]
    simp only [EuclideanSpace.single]
    exact abs_of_nonneg (by rw [ceG_eq, ceSigma_eq]; norm_num)
  have hβ_eq : 1 - ((1 : ℝ) / (10 * ceC)) ^ 2 = ceBeta := by
    rw [ceBeta_eq, ceTheta_eq, ceC_eq]; norm_num
  have hD_eq : (1 - ceBeta) * Real.sqrt 1 / (4 * Real.sqrt (1 : ℝ) * Real.sqrt 1) = ceD := by
    rw [ceD_eq, ceOneSubBeta, Real.sqrt_one]; ring
  have hT_eq : (ceT : ℝ) = (1 - (1 - ((1 : ℝ) / (10 * ceC)) ^ 2))⁻¹ *
      max (4 * ceAssumpCoordinate.delta * Real.sqrt (1 : ℝ) * Real.sqrt 1 /
        ((1 : ℝ) * Real.sqrt 1)) (12 * ceC / 1) := by
    rw [hβ_eq, Real.sqrt_one, mul_one, ceAssumpCoordinate_delta, ← ceAssump_delta]
    simpa [Real.sqrt_one] using ceT_eq_paper_formula
  have halg : scaleFreeFTRLAlg ceD = clippedAdamAlg ceD :=
    funext fun k ↦ funext fun vs ↦ scaleFreeFTRLAlg_eq_clippedAdamAlg_finOne ceD k vs
  have hgt := ce_averaged_regStationNorm_gt ceT rfl
  simp only [halg, ← regStationNormL1_eq_regStationNorm_finOne 1 ceF] at hgt
  refine ⟨ceF, 0, ceStoGrad, Measure.dirac (), Gvec, σvec, ceC, 1, 1, ceT, ceAssumpCoordinate,
    hG_pos, hσ_pos, by rw [ceC_eq]; positivity, one_pos, one_pos, by rw [ceC_eq]; norm_num,
    hT_eq, ceT_pos, ?_⟩
  rw [hl1, hβ_eq, hD_eq]
  exact hgt

end MainRefutation

end Papers.arxiv_2405_18199

end
