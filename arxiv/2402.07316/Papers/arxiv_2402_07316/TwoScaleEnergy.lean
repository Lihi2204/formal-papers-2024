module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.SlowGrowthLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Max

/-! # Two-Scale Cluster Energy Estimates and Claim 13

Two-scale extension of cluster energy derivative bounds, interaction energy approximations,
time-signed drift estimates, and Claim 13 from `arXiv:2402.07316` under standard Lean axioms. -/

public section
noncomputable section
namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped InnerProductSpace Topology

/-! ### Two-Scale Cluster Constants -/
section TwoScaleConstants

/-- Uniform `m ↦ -m`-symmetric scale-separation constant `twoScaleClusterConst m` (`≥ 4`). -/
def twoScaleClusterConst {M : ℕ} (m : Fin M → ℝ) : ℝ := clusterScaleConst m
/-- Definitional unfolding of `twoScaleClusterConst`. -/
theorem twoScaleClusterConst_def {M : ℕ} (m : Fin M → ℝ) :
    twoScaleClusterConst m = clusterScaleConst m := by rfl
/-- Evaluation formula for `twoScaleClusterConst`. -/
@[simp, grind =] theorem twoScaleClusterConst_apply {M : ℕ} (m : Fin M → ℝ) :
    twoScaleClusterConst m = clusterScaleConst m := by rfl
/-- Mass-negation invariance `twoScaleClusterConst (-m) = twoScaleClusterConst m`. -/
@[grind =] theorem twoScaleClusterConst_neg {M : ℕ} (m : Fin M → ℝ) :
    twoScaleClusterConst (-m) = twoScaleClusterConst m := clusterScaleConst_neg m
/-- `clusterScaleConst m ≤ twoScaleClusterConst m`. -/
theorem clusterScaleConst_le_twoScaleClusterConst {M : ℕ} (m : Fin M → ℝ) :
    clusterScaleConst m ≤ twoScaleClusterConst m := le_rfl
/-- `4 ≤ twoScaleClusterConst m`. -/
theorem four_le_twoScaleClusterConst {M : ℕ} (m : Fin M → ℝ) :
    4 ≤ twoScaleClusterConst m := four_le_clusterScaleConst m
/-- Positivity `0 < twoScaleClusterConst m`. -/
theorem twoScaleClusterConst_pos {M : ℕ} (m : Fin M → ℝ) :
    0 < twoScaleClusterConst m := clusterScaleConst_pos m
/-- Mass-ratio bound `4 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) ≤ twoScaleClusterConst m`. -/
theorem four_mul_massRatio_le_twoScaleClusterConst {M : ℕ} (m : Fin M → ℝ) {A : Finset (Fin M)}
    (hmA : subsetMass m A ≠ 0) :
    4 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) ≤ twoScaleClusterConst m :=
  four_mul_massRatio_le_clusterScaleConst m hmA
/-- Fraction mass-ratio bound for `twoScaleClusterConst`. -/
theorem four_mul_sum_abs_div_le_twoScaleClusterConst {M : ℕ} (m : Fin M → ℝ) {A : Finset (Fin M)}
    (hmA : subsetMass m A ≠ 0) :
    4 * (∑ j ∈ A, |m j|) / |subsetMass m A| ≤ twoScaleClusterConst m := by
  rw [mul_div_assoc]; exact four_mul_massRatio_le_twoScaleClusterConst m hmA
/-- Uniform `m ↦ -m`-symmetric single-cluster derivative constant for two-scale Lemma 9. -/
def twoScaleIndivDerivConst {M : ℕ} (m : Fin M → ℝ) : ℝ := 1 + ∑ A : Finset (Fin M),
  if subsetMass m A = 0 then 0 else 88 * (∑ i : Fin M, |m i|) ^ 5 / |subsetMass m A| ^ 2
/-- Definitional unfolding of `twoScaleIndivDerivConst`. -/
theorem twoScaleIndivDerivConst_def {M : ℕ} (m : Fin M → ℝ) : twoScaleIndivDerivConst m = 1 +
    ∑ A : Finset (Fin M), if subsetMass m A = 0 then 0 else
      88 * (∑ i : Fin M, |m i|) ^ 5 / |subsetMass m A| ^ 2 := by rfl
/-- Evaluation formula for `twoScaleIndivDerivConst`. -/
@[simp, grind =] theorem twoScaleIndivDerivConst_apply {M : ℕ} (m : Fin M → ℝ) :
    twoScaleIndivDerivConst m = 1 + ∑ A : Finset (Fin M), if subsetMass m A = 0 then 0 else
      88 * (∑ i : Fin M, |m i|) ^ 5 / |subsetMass m A| ^ 2 := by rfl
/-- Mass-negation invariance `twoScaleIndivDerivConst (-m) = twoScaleIndivDerivConst m`. -/
@[grind =] theorem twoScaleIndivDerivConst_neg {M : ℕ} (m : Fin M → ℝ) :
    twoScaleIndivDerivConst (-m) = twoScaleIndivDerivConst m := by
  simp only [twoScaleIndivDerivConst_apply, subsetMass_neg, neg_eq_zero, Pi.neg_apply, abs_neg]
/-- Lower bound `1 ≤ twoScaleIndivDerivConst m`. -/
theorem one_le_twoScaleIndivDerivConst {M : ℕ} (m : Fin M → ℝ) : 1 ≤ twoScaleIndivDerivConst m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
/-- Positivity `0 < twoScaleIndivDerivConst m`. -/
theorem twoScaleIndivDerivConst_pos {M : ℕ} (m : Fin M → ℝ) : 0 < twoScaleIndivDerivConst m :=
  lt_of_lt_of_le zero_lt_one (one_le_twoScaleIndivDerivConst m)
/-- Uniform `m ↦ -m`-symmetric inner `1 / T` derivative constant for two-scale subclusters. -/
def twoScaleInnerDerivConst {M : ℕ} (m : Fin M → ℝ) : ℝ :=
  ((M : ℝ) + 1) * twoScaleIndivDerivConst m
/-- Definitional unfolding of `twoScaleInnerDerivConst`. -/
theorem twoScaleInnerDerivConst_def {M : ℕ} (m : Fin M → ℝ) :
    twoScaleInnerDerivConst m = ((M : ℝ) + 1) * twoScaleIndivDerivConst m := by rfl
/-- Evaluation formula for `twoScaleInnerDerivConst`. -/
@[simp, grind =] theorem twoScaleInnerDerivConst_apply {M : ℕ} (m : Fin M → ℝ) :
    twoScaleInnerDerivConst m = ((M : ℝ) + 1) * twoScaleIndivDerivConst m := by rfl
/-- Mass-negation invariance `twoScaleInnerDerivConst (-m) = twoScaleInnerDerivConst m`. -/
@[grind =] theorem twoScaleInnerDerivConst_neg {M : ℕ} (m : Fin M → ℝ) :
    twoScaleInnerDerivConst (-m) = twoScaleInnerDerivConst m :=
  congrArg (((M : ℝ) + 1) * ·) (twoScaleIndivDerivConst_neg m)
/-- Positivity `0 < twoScaleInnerDerivConst m`. -/
theorem twoScaleInnerDerivConst_pos {M : ℕ} (m : Fin M → ℝ) : 0 < twoScaleInnerDerivConst m :=
  mul_pos (by positivity) (twoScaleIndivDerivConst_pos m)
/-- Uniform `m ↦ -m`-symmetric outer `a^2 / b_out^4` derivative constant. -/
def twoScaleOuterDerivConst {M : ℕ} (m : Fin M → ℝ) : ℝ :=
  ((M : ℝ) + 2) * twoScaleIndivDerivConst m
/-- Definitional unfolding of `twoScaleOuterDerivConst`. -/
theorem twoScaleOuterDerivConst_def {M : ℕ} (m : Fin M → ℝ) :
    twoScaleOuterDerivConst m = ((M : ℝ) + 2) * twoScaleIndivDerivConst m := by rfl
/-- Evaluation formula for `twoScaleOuterDerivConst`. -/
@[simp, grind =] theorem twoScaleOuterDerivConst_apply {M : ℕ} (m : Fin M → ℝ) :
    twoScaleOuterDerivConst m = ((M : ℝ) + 2) * twoScaleIndivDerivConst m := by rfl
/-- Mass-negation invariance `twoScaleOuterDerivConst (-m) = twoScaleOuterDerivConst m`. -/
@[grind =] theorem twoScaleOuterDerivConst_neg {M : ℕ} (m : Fin M → ℝ) :
    twoScaleOuterDerivConst (-m) = twoScaleOuterDerivConst m :=
  congrArg (((M : ℝ) + 2) * ·) (twoScaleIndivDerivConst_neg m)
/-- Positivity `0 < twoScaleOuterDerivConst m`. -/
theorem twoScaleOuterDerivConst_pos {M : ℕ} (m : Fin M → ℝ) : 0 < twoScaleOuterDerivConst m :=
  mul_pos (by positivity) (twoScaleIndivDerivConst_pos m)
/-- Uniform `m ↦ -m`-symmetric total drift constant `twoScaleInnerDerivConst m + 1`. -/
def twoScaleDerivTotalConst {M : ℕ} (m : Fin M → ℝ) : ℝ := twoScaleInnerDerivConst m + 1
/-- Definitional unfolding of `twoScaleDerivTotalConst`. -/
theorem twoScaleDerivTotalConst_def {M : ℕ} (m : Fin M → ℝ) :
    twoScaleDerivTotalConst m = twoScaleInnerDerivConst m + 1 := by rfl
/-- Evaluation formula for `twoScaleDerivTotalConst`. -/
@[simp, grind =] theorem twoScaleDerivTotalConst_apply {M : ℕ} (m : Fin M → ℝ) :
    twoScaleDerivTotalConst m = twoScaleInnerDerivConst m + 1 := by rfl
/-- Mass-negation invariance `twoScaleDerivTotalConst (-m) = twoScaleDerivTotalConst m`. -/
@[grind =] theorem twoScaleDerivTotalConst_neg {M : ℕ} (m : Fin M → ℝ) :
    twoScaleDerivTotalConst (-m) = twoScaleDerivTotalConst m :=
  congrArg (· + 1) (twoScaleInnerDerivConst_neg m)
/-- Positivity `0 < twoScaleDerivTotalConst m`. -/
theorem twoScaleDerivTotalConst_pos {M : ℕ} (m : Fin M → ℝ) : 0 < twoScaleDerivTotalConst m :=
  add_pos (twoScaleInnerDerivConst_pos m) zero_lt_one
/-- Outer and inner constants bound `((M : ℝ) + 1) * twoScaleIndivDerivConst m`. -/
theorem mul_twoScaleIndivDerivConst_le_min {M : ℕ} (m : Fin M → ℝ) :
    ((M : ℝ) + 1) * twoScaleIndivDerivConst m ≤
      min (twoScaleInnerDerivConst m) (twoScaleOuterDerivConst m) :=
  le_min le_rfl (mul_le_mul_of_nonneg_right (by linarith) (twoScaleIndivDerivConst_pos m).le)

end TwoScaleConstants

/-! ### Two-Scale Lemma 9 Derivative Bound -/
section TwoScaleEnergyDerivative

/-- Elementary cross-scale inequality `(b₁ ^ 3 * b₂)⁻¹ ≤ b₁⁻¹ ^ 4 + b₂⁻¹ ^ 4` for `0 < b₁, b₂`. -/
theorem twoScale_inv_cube_mul_le {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (b₁ ^ 3 * b₂)⁻¹ ≤ b₁⁻¹ ^ 4 + b₂⁻¹ ^ 4 := by
  rcases le_total b₁ b₂ with h | h
  · have := inv_anti₀ (pow_pos hb₁ 4) (by nlinarith [pow_nonneg hb₁.le 3] : b₁ ^ 4 ≤ b₁ ^ 3 * b₂)
    rw [← inv_pow] at this; linarith [show (0 : ℝ) ≤ b₂⁻¹ ^ 4 by positivity]
  · have := inv_anti₀ (pow_pos hb₂ 4)
      (by nlinarith [pow_le_pow_left₀ hb₂.le h 3] : b₂ ^ 4 ≤ b₁ ^ 3 * b₂)
    rw [← inv_pow] at this; linarith [show (0 : ℝ) ≤ b₁⁻¹ ^ 4 by positivity]

private lemma exists_isolated_agreeOn {ι : Type*} [DecidableEq ι] {x : ι → ℂ} {A T : Finset ι}
    {a b : ℝ} (hA : IsClusterAt x A a) (hb : 0 ≤ b)
    (hdist : ∀ p ∈ A, ∀ q ∈ T \ A, b ≤ ‖x p - x q‖) :
    ∃ y : ι → ℂ, (∀ k ∈ A ∪ T, y k = x k) ∧ IsIsolatedClusterAt y A a b := by
  classical obtain ⟨p₀, hp₀⟩ := hA.nonempty; have hR : 0 ≤ a + b := add_nonneg hA.nonneg hb
  let y : ι → ℂ := fun k ↦ if k ∈ A ∪ T then x k else x p₀ + ((a + b : ℝ) : ℂ)
  have hy {k} (hk : k ∈ A ∪ T) : y k = x k := ite_eq_left_iff.mpr fun h ↦ absurd hk h
  refine ⟨y, fun _ ↦ hy, isIsolatedClusterAt_iff.mpr ⟨isClusterAt_iff.mpr ⟨⟨p₀, hp₀⟩,
    fun p hp q hq ↦ (hy (Finset.mem_union_left T hp)).symm ▸
      (hy (Finset.mem_union_left T hq)).symm ▸ hA.norm_sub_le hp hq⟩, fun p hp q hq ↦ ?_⟩⟩
  rw [hy (Finset.mem_union_left T hp)]; by_cases hqT : q ∈ T
  · rw [hy (Finset.mem_union_right A hqT)]; exact hdist p hp q (Finset.mem_sdiff.mpr ⟨hqT, hq⟩)
  · dsimp [y]; rw [ite_eq_right_iff.mpr fun h ↦
      (Finset.mem_union.mp h).elim (absurd · hq) (absurd · hqT)]
    have ht := norm_sub_norm_le ((a + b : ℝ) : ℂ) (x p - x p₀)
    rw [Complex.norm_real, Real.norm_of_nonneg hR, show ‖((a + b : ℝ) : ℂ) - (x p - x p₀)‖ =
      ‖x p - (x p₀ + ((a + b : ℝ) : ℂ))‖ by rw [norm_sub_rev]; congr 1; ring] at ht
    linarith [hA.norm_sub_le hp hp₀]

private lemma velAdjOut_eq_of_agreeOn {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ}
    {x y : ι → ℂ} {A : Finset ι} {i : ι} (hA : ∀ j ∈ A, y j = x j) (hi : y i = x i) :
    velAdjOut m y A i = velAdjOut m x A i := by
  have hc : clusterCenter m y A = clusterCenter m x A := by
    simp only [clusterCenter_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hA j hj])
  simp only [velAdjOut_eq_sum, hi, hc]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hA j hj]

/-- Pointwise first-order Taylor bound for `velAdjOut m x A i` using only `b_i`. -/
theorem norm_velAdjOut_le_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {A : Finset ι} {a_cl b_i : ℝ} (hA : IsClusterAt x A a_cl)
    (hb : 0 < b_i) (hmA : subsetMass m A ≠ 0)
    (hsep : 2 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) * a_cl ≤ b_i) {i : ι} (hi : i ∉ A)
    (hdist : ∀ p ∈ A, b_i ≤ ‖x p - x i‖) : ‖velAdjOut m x A i‖ ≤
      (8 * (∑ j ∈ A, |m j|) ^ 3 / |subsetMass m A| ^ 2) * (a_cl ^ 2 / b_i ^ 3) := by
  obtain ⟨y, hy, hIso⟩ := exists_isolated_agreeOn hA hb.le (T := {i}) fun p hp q hq ↦
    Finset.mem_singleton.mp (Finset.mem_sdiff.mp hq).1 ▸ hdist p hp
  exact (velAdjOut_eq_of_agreeOn (fun j hj ↦ hy j (Finset.mem_union_left _ hj))
    (hy i (Finset.mem_union_right _ (Finset.mem_singleton_self i)))) ▸
    norm_velAdjOut_le hIso hb hmA hsep hi

/-- Pointwise difference Taylor bound for `velAdjOut m x A i - velAdjOut m x A j`. -/
theorem norm_velAdjOut_sub_le_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {A : Finset ι} {a_cl R : ℝ} (hA : IsClusterAt x A a_cl)
    (hR : 0 < R) (hmA : subsetMass m A ≠ 0)
    (hsep : 2 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) * a_cl ≤ R) {i j : ι} (hi : i ∉ A)
    (hj : j ∉ A) (hdi : ∀ p ∈ A, R ≤ ‖x p - x i‖) (hdj : ∀ p ∈ A, R ≤ ‖x p - x j‖) :
    ‖velAdjOut m x A i - velAdjOut m x A j‖ ≤
      (80 * (∑ l ∈ A, |m l|) ^ 3 / |subsetMass m A| ^ 2) * (a_cl ^ 2 * ‖x i - x j‖ / R ^ 4) := by
  obtain ⟨y, hy, hIso⟩ := exists_isolated_agreeOn hA hR.le (T := {i, j}) fun p hp q hq ↦
    (Finset.mem_insert.mp (Finset.mem_sdiff.mp hq).1).elim (· ▸ hdi p hp)
      fun h ↦ Finset.mem_singleton.mp h ▸ hdj p hp
  have hi' := hy i (by simp); have hj' := hy j (by simp)
  rw [← velAdjOut_eq_of_agreeOn (fun l hl ↦ hy l (Finset.mem_union_left _ hl)) hi',
    ← velAdjOut_eq_of_agreeOn (fun l hl ↦ hy l (Finset.mem_union_left _ hl)) hj',
    ← show y i - y j = x i - x j by rw [hi', hj']]
  exact norm_velAdjOut_sub_le hIso hR hmA hsep hi hj

/-- Two-scale first-order Taylor bound for `velAdjCenter m x A` for `A ⊆ S₀`. -/
theorem norm_velAdjCenter_le_twoScale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S₀ A : Finset ι} {a_cl b_in b_out : ℝ} (hAS : A ⊆ S₀)
    (hA : IsClusterAt x A a_cl) (hb_in : 0 < b_in) (hb_out : 0 < b_out)
    (hmA : subsetMass m A ≠ 0)
    (hsep_in : 2 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) * a_cl ≤ b_in)
    (hsep_out : 2 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) * a_cl ≤ b_out)
    (hIn : ∀ p ∈ A, ∀ q ∈ S₀ \ A, b_in ≤ ‖x p - x q‖)
    (hOut : ∀ p ∈ S₀, ∀ q ∉ S₀, b_out ≤ ‖x p - x q‖) :
    ‖velAdjCenter m x A‖ ≤
      (8 * (∑ j ∈ A, |m j|) ^ 3 * (∑ i ∈ Finset.univ \ A, |m i|) / |subsetMass m A| ^ 3) *
        (a_cl ^ 2 / b_in ^ 3 + a_cl ^ 2 / b_out ^ 3) := by
  let xA := clusterCenter m x A; let mA := subsetMass m A; let M₁ := ∑ j ∈ A, |m j|
  let r := (M₁ / |mA|) * a_cl; have hmA_pos := abs_pos.mpr hmA
  have hterm {b : ℝ} (hb : 0 < b) (hs : 2 * (M₁ / |mA|) * a_cl ≤ b) {i : ι}
      (hd : ∀ p ∈ A, b ≤ ‖x p - x i‖) : ‖∑ j ∈ A, (m i * (m j / mA)) •
        (vortexKernel (x j - x i) - vortexKernel (xA - x i))‖ ≤
        |m i| * (8 * M₁ ^ 3 / |mA| ^ 3) * (a_cl ^ 2 / b ^ 3) := by
    obtain ⟨p₀, hp₀⟩ := hA.nonempty
    have hxi : b / 2 ≤ ‖xA - x i‖ := by
      have := norm_sub_clusterCenter_le hA hmA hp₀; have := norm_add_le (x p₀ - xA) (xA - x i)
      rw [sub_add_sub_cancel] at this; linarith [hd p₀ hp₀]
    have hlin : (∑ j ∈ A, (m i * (m j / mA)) • fderiv ℝ vortexKernel (xA - x i) (x j - xA)) =
        0 := by
      simp_rw [show ∀ j, (m i * (m j / mA)) • fderiv ℝ vortexKernel (xA - x i) (x j - xA) =
        (m i / mA) • fderiv ℝ vortexKernel (xA - x i) (m j • (x j - xA)) from fun j ↦ by
        rw [map_smul, smul_smul]; congr 1; ring, ← Finset.smul_sum]
      rw [← map_sum (fderiv ℝ vortexKernel (xA - x i)), sum_sub_clusterCenter_eq_zero hmA x,
        map_zero, smul_zero]
    have heq (j : ι) : (xA - x i) + (x j - xA) = x j - x i := by ring
    rw [show (∑ j ∈ A, (m i * (m j / mA)) • (vortexKernel (x j - x i) - vortexKernel (xA - x i)))
        = ∑ j ∈ A, (m i * (m j / mA)) • (vortexKernel ((xA - x i) + (x j - xA)) -
          vortexKernel (xA - x i) - fderiv ℝ vortexKernel (xA - x i) (x j - xA)) by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hlin, sub_zero, heq]]
    calc ‖∑ j ∈ A, (m i * (m j / mA)) • (vortexKernel ((xA - x i) + (x j - xA)) -
          vortexKernel (xA - x i) - fderiv ℝ vortexKernel (xA - x i) (x j - xA))‖
        ≤ ∑ j ∈ A, ‖(m i * (m j / mA)) • (vortexKernel ((xA - x i) + (x j - xA)) -
            vortexKernel (xA - x i) - fderiv ℝ vortexKernel (xA - x i) (x j - xA))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ A, |m i| * (|m j| / |mA|) * (r ^ 2 / (b ^ 3 / 8)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, norm_vortexKernel_taylor_sub
            (norm_pos_iff.mp ((half_pos hb).trans_le hxi))
            (norm_pos_iff.mp (hb.trans_le (heq j ▸ hd j hj))), heq]
          refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_clusterCenter_le hA hmA hj) 2)
            (by positivity) ((by linarith [pow_pos hb 3] : b ^ 3 / 8 ≤ (b / 2) ^ 2 * b).trans
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hxi 2) (hd j hj) hb.le
                (by positivity)))) (by positivity)
      _ = |m i| * (8 * M₁ ^ 3 / |mA| ^ 3) * (a_cl ^ 2 / b ^ 3) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
          have := hmA_pos.ne'; have := hb.ne'; dsimp only [M₁, r]; field_simp
  have hsum (i : ι) (hi : i ∈ Finset.univ \ A) : ‖∑ j ∈ A, (m i * (m j / mA)) •
      (vortexKernel (x j - x i) - vortexKernel (xA - x i))‖ ≤
      |m i| * (8 * M₁ ^ 3 / |mA| ^ 3) * (a_cl ^ 2 / b_in ^ 3 + a_cl ^ 2 / b_out ^ 3) := by
    have hiA := (Finset.mem_sdiff.mp hi).2; by_cases hiS : i ∈ S₀
    · exact (hterm hb_in hsep_in (hIn · · i (Finset.mem_sdiff.mpr ⟨hiS, hiA⟩))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    · exact (hterm hb_out hsep_out fun p hp ↦ hOut p (hAS hp) i hiS).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [velAdjCenter_eq_sum hmA, Finset.sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hsum).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]; dsimp only [M₁, mA]; ring

private lemma abs_inner_div_sq_le {z w : ℂ} (hz : 0 < ‖z‖) : |⟪z, w⟫_ℝ| / ‖z‖ ^ 2 ≤ ‖w‖ / ‖z‖ :=
  have := hz.ne'; (div_le_div_of_nonneg_right (abs_real_inner_le_norm z w)
    (by positivity)).trans_eq (by field_simp)

private lemma hasDerivWithinAt_log_norm_loc {z : ℝ → ℂ} {z' : ℂ} {J : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' J t) (hne : z t ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.log ‖z s‖) (⟪z t, z'⟫_ℝ / ‖z t‖ ^ 2) J t := by
  have hd_sq : HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2) (2 * ⟪z t, z'⟫_ℝ) J t := by
    simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id (z t)).norm_sq).comp_hasDerivWithinAt t hz
  rw [show (fun s ↦ Real.log ‖z s‖) = fun s ↦ (1 / 2 : ℝ) * Real.log (‖z s‖ ^ 2) from
    funext fun s ↦ by rw [Real.log_pow]; norm_num; ring]
  exact (((Real.hasDerivAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).comp_hasDerivWithinAt t
    hd_sq).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp)

private lemma hasDerivWithinAt_clusterEnergy_formula {M : ℕ} {m : Fin M → ℝ} {J : Set ℝ}
    {x : ℝ → Fin M → ℂ} {t : ℝ} {A : Finset (Fin M)} (ht : t ∈ J)
    (hx : IsPointVortexSolOn m J x)
    (hxA_ne : ∀ i ∈ Finset.univ \ A, clusterCenter m (x t) A - x t i ≠ 0) :
    let Out := Finset.univ \ A; let c := clusterCenter m (x t) A
    let R' : ℝ := ((1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, m i * m j * (⟪x t i - x t j,
        velAdjOut m (x t) A i - velAdjOut m (x t) A j⟫_ℝ / ‖x t i - x t j‖ ^ 2)) +
      ∑ i ∈ Out, m i * subsetMass m A * (⟪x t i - c, velAdjOut m (x t) A i -
        velAdjCenter m (x t) A⟫_ℝ / ‖x t i - c‖ ^ 2)
    HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) A) (-R') J t := by
  intro Out c R'; let mA := subsetMass m A
  have hxA_vel : HasDerivWithinAt (fun s ↦ clusterCenter m (x s) A)
      ((mA)⁻¹ • ∑ j ∈ A, m j • vortexVelocity m (x t) j) J t := by
    simp_rw [clusterCenter_apply]; exact (HasDerivWithinAt.fun_sum fun j _ ↦
      (hx.hasDerivWithinAt ht j).const_smul (m j)).const_smul (mA)⁻¹
  have hd_energy : HasDerivWithinAt (fun s ↦ vortexEnergy m (x s)) 0 J t := by
    simp_rw [vortexEnergy_eq_kirchhoff]; simpa only [mul_zero] using
      ((isPointVortexSolOn_iff_kirchhoff.mp hx).hasDerivWithinAt_kirchhoffHamiltonian
        ht).const_mul (-(2 * Real.pi)⁻¹)
  have hd_rep : HasDerivWithinAt (fun s ↦ replacedEnergy m (x s) A) R' J t := by
    have hpair : ∀ i ∈ Out, ∀ j ∈ Out,
        HasDerivWithinAt (fun s ↦ m i * m j * Real.log ‖x s i - x s j‖)
          (m i * m j * (⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ /
            ‖x t i - x t j‖ ^ 2)) J t := by
      intro i _ j _
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, norm_zero, Real.log_zero, mul_zero, inner_zero_left, zero_div]
        exact hasDerivWithinAt_const t J (0 : ℝ)
      · exact (hasDerivWithinAt_log_norm_loc ((hx.hasDerivWithinAt ht i).sub
          (hx.hasDerivWithinAt ht j)) (sub_ne_zero.mpr (hx.pairwise_ne ht hij))).const_mul _
    have hcenter : ∀ i ∈ Out,
        HasDerivWithinAt (fun s ↦ m i * mA * Real.log ‖clusterCenter m (x s) A - x s i‖)
          (m i * mA * (⟪x t i - c, vortexVelocity m (x t) i -
            ((mA)⁻¹ • ∑ j ∈ A, m j • vortexVelocity m (x t) j)⟫_ℝ / ‖x t i - c‖ ^ 2)) J t := by
      intro i hi
      refine ((hasDerivWithinAt_log_norm_loc (hxA_vel.sub (hx.hasDerivWithinAt ht i))
        (hxA_ne i hi)).const_mul _).congr_deriv ?_
      dsimp only [Pi.sub_apply]
      rw [← neg_sub (x t i) c, ← neg_sub (vortexVelocity m (x t) i), inner_neg_neg, norm_neg]
    simp_rw [replacedEnergy_apply]
    refine (((HasDerivWithinAt.fun_sum fun i hi ↦
      HasDerivWithinAt.fun_sum fun j hj ↦ hpair i hi j hj).const_mul (1 / 2 : ℝ)).add
      (HasDerivWithinAt.fun_sum fun i hi ↦ hcenter i hi)).congr_deriv ?_
    simp only [show ∀ i j, vortexVelocity m (x t) i - vortexVelocity m (x t) j =
        (replacedVelOut m (x t) A i - replacedVelOut m (x t) A j) +
          (velAdjOut m (x t) A i - velAdjOut m (x t) A j) from fun i j ↦ by
        simp only [velAdjOut_apply]; ring,
      show ∀ i, vortexVelocity m (x t) i - ((mA)⁻¹ • ∑ j ∈ A, m j • vortexVelocity m (x t) j) =
        (replacedVelOut m (x t) A i - replacedVelCenter m (x t) A) +
          (velAdjOut m (x t) A i - velAdjCenter m (x t) A) from fun i ↦ by
        simp only [velAdjOut_apply, velAdjCenter_apply]; ring, inner_add_right, add_div, mul_add,
      Finset.sum_add_distrib, mul_add]
    have := replaced_vel_energy_cancel_eq_zero m (x t) A; dsimp only [R', Out, mA, c]; linarith
  simp_rw [clusterEnergy_def]; simpa only [zero_sub] using hd_energy.fun_sub hd_rep

/-- **Two-scale Lemma 9**: cluster-energy derivative bound for `A ⊆ S₀` with
`subsetMass m A ≠ 0`, inner separation `b_in` inside `S₀`, and outer separation `b_out`. -/
theorem clusterEnergy_deriv_bound_twoScale {M : ℕ} {m : Fin M → ℝ} {J : Set ℝ}
    {x : ℝ → Fin M → ℂ} {t a_cl b_in b_out : ℝ} {S₀ A : Finset (Fin M)}
    (hAS : A ⊆ S₀) (hmA : subsetMass m A ≠ 0) (ht : t ∈ J) (hx : IsPointVortexSolOn m J x)
    (ha : 0 ≤ a_cl) (hb_in : 0 < b_in) (hb_out : 0 < b_out)
    (hsep_in : twoScaleClusterConst m * a_cl ≤ b_in)
    (hsep_out : twoScaleClusterConst m * a_cl ≤ b_out) (hA : IsClusterAt (x t) A a_cl)
    (hIn : ∀ p ∈ A, ∀ q ∈ S₀ \ A, b_in ≤ ‖x t p - x t q‖)
    (hOut : ∀ p ∈ S₀, ∀ q ∉ S₀, b_out ≤ ‖x t p - x t q‖) :
    ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) A) E' J t ∧
      |E'| ≤ twoScaleIndivDerivConst m * (a_cl ^ 2 / b_in ^ 4 + a_cl ^ 2 / b_out ^ 4) := by
  let mA := subsetMass m A; let M₁ := ∑ j ∈ A, |m j|; let M_tot := ∑ i : Fin M, |m i|
  let Out := Finset.univ \ A; let M₂ := ∑ i ∈ Out, |m i|; let c := clusterCenter m (x t) A
  let u := velAdjOut m (x t) A; let uA := velAdjCenter m (x t) A; have hmA_pos := abs_pos.mpr hmA
  have hM₁_ge : |mA| ≤ M₁ := by simpa [mA, M₁] using Finset.abs_sum_le_sum_abs m A
  have hratio : 2 * (M₁ / |mA|) ≤ twoScaleClusterConst m := by
    linarith [four_mul_massRatio_le_twoScaleClusterConst m hmA, show 0 ≤ M₁ / |mA| by positivity]
  have hsi := (mul_le_mul_of_nonneg_right hratio ha).trans hsep_in
  have hso := (mul_le_mul_of_nonneg_right hratio ha).trans hsep_out
  have hhalf {R : ℝ} (hs : 2 * (M₁ / |mA|) * a_cl ≤ R) {i} (hd : ∀ p ∈ A, R ≤ ‖x t p - x t i‖) :
      R / 2 ≤ ‖x t i - c‖ := by
    obtain ⟨p, hp⟩ := hA.nonempty; have := norm_sub_clusterCenter_le hA hmA hp
    have := norm_add_le (x t p - c) (c - x t i); rw [sub_add_sub_cancel, norm_sub_rev c] at this
    linarith [hd p hp]
  have hxA_ne : ∀ i ∈ Out, c - x t i ≠ 0 := fun i hi ↦ by
    rw [← neg_ne_zero, neg_sub]; by_cases hiS : i ∈ S₀
    · exact norm_pos_iff.mp ((half_pos hb_in).trans_le
        (hhalf hsi (hIn · · i (Finset.mem_sdiff.mpr ⟨hiS, (Finset.mem_sdiff.mp hi).2⟩))))
    · exact norm_pos_iff.mp
        ((half_pos hb_out).trans_le (hhalf hso fun p hp ↦ hOut p (hAS hp) i hiS))
  let Sum1 := (1 / 2 : ℝ) * ∑ i ∈ Out, ∑ j ∈ Out, m i * m j *
    (⟪x t i - x t j, u i - u j⟫_ℝ / ‖x t i - x t j‖ ^ 2)
  let Sum2 := ∑ i ∈ Out, m i * mA * (⟪x t i - c, u i - uA⟫_ℝ / ‖x t i - c‖ ^ 2)
  refine ⟨-(Sum1 + Sum2), hasDerivWithinAt_clusterEnergy_formula ht hx hxA_ne, ?_⟩; rw [abs_neg]
  let S2 := a_cl ^ 2 / b_in ^ 4 + a_cl ^ 2 / b_out ^ 4; have hS2_nn : 0 ≤ S2 := by positivity
  have hdiv4 {w v : ℝ} (hw : w = b_in ∨ w = b_out) (hv : v = b_in ∨ v = b_out) :
      a_cl ^ 2 / (w ^ 3 * v) ≤ S2 := by
    rcases hw with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [S2, div_eq_mul_inv]
    · rw [← pow_succ]; exact le_add_of_nonneg_right (by positivity)
    · simpa [inv_pow, mul_add] using
        mul_le_mul_of_nonneg_left (twoScale_inv_cube_mul_le hb_in hb_out) (sq_nonneg a_cl)
    · simpa [inv_pow, mul_add, add_comm] using
        mul_le_mul_of_nonneg_left (twoScale_inv_cube_mul_le hb_out hb_in) (sq_nonneg a_cl)
    · rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity)
  have hu_in {i} (hi : i ∈ S₀ \ A) : ‖u i‖ ≤ (8 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / b_in ^ 3) :=
    norm_velAdjOut_le_pointwise hA hb_in hmA hsi (Finset.mem_sdiff.mp hi).2 (hIn · · i hi)
  have hu_out {i} (hi : i ∉ S₀) : ‖u i‖ ≤ (8 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / b_out ^ 3) :=
    norm_velAdjOut_le_pointwise hA hb_out hmA hso (fun h ↦ hi (hAS h))
      fun p hp ↦ hOut p (hAS hp) i hi
  have huA_le := norm_velAdjCenter_le_twoScale hAS hA hb_in hb_out hmA hsi hso hIn hOut
  have hcross {p q} (hp : p ∈ S₀ \ A) (hq : q ∉ S₀) :
      ‖u p - u q‖ / ‖x t p - x t q‖ ≤ (80 * M₁ ^ 3 / |mA| ^ 2) * S2 := by
    have := hb_in.ne'; have := hb_out.ne'
    have h1 := (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add (hu_in hp)
      (hu_out hq))) hb_out (hOut p (Finset.mem_sdiff.mp hp).1 q hq)).trans_eq (show _ = (8 * M₁ ^
        3 / |mA| ^ 2) * (a_cl ^ 2 / (b_in ^ 3 * b_out) + a_cl ^ 2 / b_out ^ 4) by field_simp)
    have h2 : a_cl ^ 2 / (b_in ^ 3 * b_out) + a_cl ^ 2 / b_out ^ 4 ≤ 10 * S2 := by
      linarith [hdiv4 (.inl rfl) (.inr rfl), show a_cl ^ 2 / b_out ^ 4 ≤ S2 from
        le_add_of_nonneg_left (by positivity), hS2_nn]
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have h_out_pair {i} (hi : i ∈ Out) {j} (hj : j ∈ Out) : |m i * m j * (⟪x t i - x t j,
      u i - u j⟫_ℝ / ‖x t i - x t j‖ ^ 2)| ≤ |m i| * |m j| * ((80 * M₁ ^ 3 / |mA| ^ 2) * S2) := by
    by_cases hij : i = j
    · subst hij; simp only [sub_self, norm_zero, inner_zero_left, zero_div, mul_zero, abs_zero]
      dsimp [M₁]; positivity
    · have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.pairwise_ne ht hij))
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_norm]
      refine mul_le_mul_of_nonneg_left ((abs_inner_div_sq_le hd).trans ?_) (by positivity)
      have hi_n := (Finset.mem_sdiff.mp hi).2; have hj_n := (Finset.mem_sdiff.mp hj).2
      have hs {R : ℝ} (hR : 0 < R) (hs : 2 * (M₁ / |mA|) * a_cl ≤ R) (h4 : a_cl ^ 2 / R ^ 4 ≤ S2)
          (hdi : ∀ p ∈ A, R ≤ ‖x t p - x t i‖) (hdj : ∀ p ∈ A, R ≤ ‖x t p - x t j‖) :
          ‖u i - u j‖ / ‖x t i - x t j‖ ≤ (80 * M₁ ^ 3 / |mA| ^ 2) * S2 := by
        have hmA' : |mA| ≠ 0 := hmA_pos.ne'
        have hhd' : ‖x t i - x t j‖ ≠ 0 := hd.ne'
        have h1 : ‖u i - u j‖ / ‖x t i - x t j‖ ≤
            (80 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / R ^ 4) := by
          calc ‖u i - u j‖ / ‖x t i - x t j‖
              ≤ ((80 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 * ‖x t i - x t j‖ / R ^ 4)) /
                  ‖x t i - x t j‖ :=
                div_le_div_of_nonneg_right
                  (norm_velAdjOut_sub_le_pointwise hA hR hmA hs hi_n hj_n hdi hdj) hd.le
            _ = (80 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / R ^ 4) := by field_simp
        exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      by_cases hiS : i ∈ S₀ <;> by_cases hjS : j ∈ S₀
      · exact hs hb_in hsi (hdiv4 (.inl rfl) (.inl rfl)) (hIn · · i (Finset.mem_sdiff.mpr
          ⟨hiS, hi_n⟩)) (hIn · · j (Finset.mem_sdiff.mpr ⟨hjS, hj_n⟩))
      · exact hcross (Finset.mem_sdiff.mpr ⟨hiS, hi_n⟩) hjS
      · rw [norm_sub_rev (u i), norm_sub_rev (x t i)]
        exact hcross (Finset.mem_sdiff.mpr ⟨hjS, hj_n⟩) hiS
      · exact hs hb_out hso (hdiv4 (.inr rfl) (.inr rfl)) (fun p hp ↦ hOut p (hAS hp) i hiS)
          (fun p hp ↦ hOut p (hAS hp) j hjS)
  let C_ctr := 16 * M₁ ^ 3 / |mA| ^ 2 + 32 * M₁ ^ 3 * M₂ / |mA| ^ 3
  have hctr {R : ℝ} (hR : 0 < R) (hRe : R = b_in ∨ R = b_out) (i : Fin M)
      (hd : R / 2 ≤ ‖x t i - c‖) (hui : ‖u i‖ ≤ (8 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / R ^ 3)) :
      |⟪x t i - c, u i - uA⟫_ℝ| / ‖x t i - c‖ ^ 2 ≤ C_ctr * S2 := by
    have := hR.ne'; have := hb_in.ne'; have := hb_out.ne'; have := hmA_pos.ne'
    have h1 : ‖u i‖ / (R / 2) ≤ (16 * M₁ ^ 3 / |mA| ^ 2) * S2 := by
      calc ‖u i‖ / (R / 2)
          ≤ ((8 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / R ^ 3)) / (R / 2) :=
            div_le_div_of_nonneg_right hui (half_pos hR).le
        _ = (16 * M₁ ^ 3 / |mA| ^ 2) * (a_cl ^ 2 / R ^ 4) := by field_simp; ring
        _ ≤ (16 * M₁ ^ 3 / |mA| ^ 2) * S2 :=
            mul_le_mul_of_nonneg_left (hdiv4 hRe hRe) (by positivity)
    have h2 : ‖uA‖ / (R / 2) ≤ (32 * M₁ ^ 3 * M₂ / |mA| ^ 3) * S2 := by
      calc ‖uA‖ / (R / 2)
          ≤ ((8 * M₁ ^ 3 * M₂ / |mA| ^ 3) * (a_cl ^ 2 / b_in ^ 3 + a_cl ^ 2 / b_out ^ 3)) /
              (R / 2) := div_le_div_of_nonneg_right huA_le (half_pos hR).le
        _ = (16 * M₁ ^ 3 * M₂ / |mA| ^ 3) *
              (a_cl ^ 2 / (b_in ^ 3 * R) + a_cl ^ 2 / (b_out ^ 3 * R)) := by field_simp; ring
        _ ≤ (16 * M₁ ^ 3 * M₂ / |mA| ^ 3) * (2 * S2) :=
            mul_le_mul_of_nonneg_left (by linarith [hdiv4 (.inl rfl) hRe, hdiv4 (.inr rfl) hRe])
              (by positivity)
        _ = (32 * M₁ ^ 3 * M₂ / |mA| ^ 3) * S2 := by ring
    exact ((abs_inner_div_sq_le ((half_pos hR).trans_le hd)).trans (div_le_div₀ (by positivity)
      (norm_sub_le (u i) uA) (half_pos hR) hd)).trans (by rw [add_div]; dsimp [C_ctr]; linarith)
  have hM_le (B : Finset (Fin M)) : ∑ i ∈ B, |m i| ≤ M_tot :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have := hM_le A; have := hM_le Out; have : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have : 0 ≤ M₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum1 : |Sum1| ≤ (40 * M₁ ^ 3 * M₂ ^ 2 / |mA| ^ 2) * S2 := by
    have hle := ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦ h_out_pair hi hj
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq (by
      change (1 / 2 : ℝ) * (M₂ * M₂ * ((80 * M₁ ^ 3 / |mA| ^ 2) * S2)) = _; ring)
  have hsum2 : |Sum2| ≤ ((16 * M₁ ^ 4 * M₂ + 32 * M₁ ^ 3 * M₂ ^ 2) / |mA| ^ 2) * S2 := by
    have := hmA_pos.ne'
    have h1 : |Sum2| ≤ M₂ * |mA| * (C_ctr * S2) := by
      calc |Sum2| ≤ ∑ i ∈ Out, |m i * mA * (⟪x t i - c, u i - uA⟫_ℝ / ‖x t i - c‖ ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Out, |m i| * |mA| * (C_ctr * S2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_mul, abs_div, abs_pow, abs_norm]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hiS : i ∈ S₀
            · have hs := Finset.mem_sdiff.mpr ⟨hiS, (Finset.mem_sdiff.mp hi).2⟩
              exact hctr hb_in (.inl rfl) i (hhalf hsi (hIn · · i hs)) (hu_in hs)
            · exact hctr hb_out (.inr rfl) i (hhalf hso fun p hp ↦ hOut p (hAS hp) i hiS)
                (hu_out hiS)
        _ = M₂ * |mA| * (C_ctr * S2) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [show M₂ * |mA| * (C_ctr * S2) = ((16 * M₁ ^ 3 * M₂ * |mA| + 32 * M₁ ^ 3 * M₂ ^ 2) /
      |mA| ^ 2) * S2 by dsimp [C_ctr]; field_simp] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      hS2_nn)
    rw [show 16 * M₁ ^ 4 * M₂ = 16 * M₁ ^ 3 * M₂ * M₁ by ring]; gcongr
  have hmem := Finset.single_le_sum (f := fun B : Finset (Fin M) ↦
      if subsetMass m B = 0 then 0 else 88 * M_tot ^ 5 / |subsetMass m B| ^ 2)
    (fun B _ ↦ by split_ifs <;> positivity) (Finset.mem_univ A)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmA] at hmem
  exact ((abs_add_le _ _).trans (add_le_add hsum1 hsum2)).trans (((show _ =
    ((72 * M₁ ^ 3 * M₂ ^ 2 + 16 * M₁ ^ 4 * M₂) / |mA| ^ 2) * S2 by ring).trans_le
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((by gcongr : _ ≤ 72 * M_tot ^ 3 *
        M_tot ^ 2 + 16 * M_tot ^ 4 * M_tot).trans_eq (by ring : _ = 88 * M_tot ^ 5))
        (by positivity)) hS2_nn)).trans
      (mul_le_mul_of_nonneg_right (by rw [twoScaleIndivDerivConst_apply]; linarith) hS2_nn))

end TwoScaleEnergyDerivative

/-! ### Two-Scale Separation Predicate and Energy Approximation -/
section TwoScaleSeparationAndApprox

/-- Two-scale separation predicate for an outer cluster `S₀` with diameter
`δ_out * (1 + t_base + dir * u) ^ a_exp` and separation `c_out * √(1 + t_base + dir * u)`
together with inner subclusters `sub i` and intermediate cluster `A ⊆ S₀`. -/
def IsTwoScaleSeparatedAt {M k : ℕ} (m : Fin M → ℝ) (T C₀ δ_out c_out a_exp t_base dir u : ℝ)
    (x : Fin M → ℂ) (S₀ A : Finset (Fin M)) (sub : Fin k → Finset (Fin M))
    (b : Fin k → ℝ) (f_in : ℝ) : Prop :=
  0 < c_out ∧ 0 ≤ δ_out ∧ 0 ≤ a_exp ∧ a_exp < 1 / 2 ∧ (dir = 1 ∨ dir = -1) ∧
  0 ≤ t_base + dir * u ∧ 2 * C₀ * δ_out ≤ c_out ∧
  twoScaleOuterDerivConst m * δ_out ^ 2 / (c_out ^ 4 * (1 - 2 * a_exp)) ≤ 1 ∧
  IsIsolatedClusterAt x S₀ (δ_out * (1 + t_base + dir * u) ^ a_exp)
    (c_out * Real.sqrt (1 + t_base + dir * u)) ∧
  (∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2 / Real.sqrt T) ≤ b i ∧ IsClusterAt x (sub i)
    (b i ^ 2 / Real.sqrt T) ∧ ∀ p ∈ sub i, ∀ q ∈ S₀ \ sub i, b i ≤ ‖x p - x q‖) ∧
  (A = S₀ ∨ (0 < f_in ∧ C₀ * (f_in ^ 2 / Real.sqrt T) ≤ f_in ∧ IsClusterAt x A
    (f_in ^ 2 / Real.sqrt T) ∧ ∀ p ∈ A, ∀ q ∈ S₀ \ A, f_in ≤ ‖x p - x q‖))
/-- Definitional equality for `IsTwoScaleSeparatedAt`. -/
theorem isTwoScaleSeparatedAt_def {M k : ℕ} (m : Fin M → ℝ)
    (T C₀ δ_out c_out a_exp t_base dir u : ℝ) (x : Fin M → ℂ) (S₀ A : Finset (Fin M))
    (sub : Fin k → Finset (Fin M)) (b : Fin k → ℝ) (f_in : ℝ) :
    IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in =
      (0 < c_out ∧ 0 ≤ δ_out ∧ 0 ≤ a_exp ∧ a_exp < 1 / 2 ∧ (dir = 1 ∨ dir = -1) ∧
      0 ≤ t_base + dir * u ∧ 2 * C₀ * δ_out ≤ c_out ∧ twoScaleOuterDerivConst m * δ_out ^ 2 /
      (c_out ^ 4 * (1 - 2 * a_exp)) ≤ 1 ∧ IsIsolatedClusterAt x S₀ (δ_out * (1 + t_base + dir * u)
      ^ a_exp) (c_out * Real.sqrt (1 + t_base + dir * u)) ∧ (∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2
      / Real.sqrt T) ≤ b i ∧ IsClusterAt x (sub i) (b i ^ 2 / Real.sqrt T) ∧ ∀ p ∈ sub i,
      ∀ q ∈ S₀ \ sub i, b i ≤ ‖x p - x q‖) ∧ (A = S₀ ∨ (0 < f_in ∧ C₀ * (f_in ^ 2 / Real.sqrt T) ≤
      f_in ∧ IsClusterAt x A (f_in ^ 2 / Real.sqrt T) ∧ ∀ p ∈ A, ∀ q ∈ S₀ \ A,
      f_in ≤ ‖x p - x q‖))) := by rfl
/-- Characterization of `IsTwoScaleSeparatedAt`. -/
@[simp, grind =] theorem isTwoScaleSeparatedAt_iff {M k : ℕ} {m : Fin M → ℝ}
    {T C₀ δ_out c_out a_exp t_base dir u : ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)}
    {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ} {f_in : ℝ} :
    IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in ↔
      0 < c_out ∧ 0 ≤ δ_out ∧ 0 ≤ a_exp ∧ a_exp < 1 / 2 ∧ (dir = 1 ∨ dir = -1) ∧
      0 ≤ t_base + dir * u ∧ 2 * C₀ * δ_out ≤ c_out ∧ twoScaleOuterDerivConst m * δ_out ^ 2 /
      (c_out ^ 4 * (1 - 2 * a_exp)) ≤ 1 ∧ IsIsolatedClusterAt x S₀ (δ_out * (1 + t_base + dir * u)
      ^ a_exp) (c_out * Real.sqrt (1 + t_base + dir * u)) ∧ (∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2
      / Real.sqrt T) ≤ b i ∧ IsClusterAt x (sub i) (b i ^ 2 / Real.sqrt T) ∧ ∀ p ∈ sub i,
      ∀ q ∈ S₀ \ sub i, b i ≤ ‖x p - x q‖) ∧ (A = S₀ ∨ (0 < f_in ∧ C₀ * (f_in ^ 2 / Real.sqrt T) ≤
      f_in ∧ IsClusterAt x A (f_in ^ 2 / Real.sqrt T) ∧ ∀ p ∈ A, ∀ q ∈ S₀ \ A,
      f_in ≤ ‖x p - x q‖)) := by rfl
/-- Mass-negation invariance of `IsTwoScaleSeparatedAt`. -/
@[grind =] theorem isTwoScaleSeparatedAt_neg {M k : ℕ} {m : Fin M → ℝ}
    {T C₀ δ_out c_out a_exp t_base dir u : ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)}
    {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ} {f_in : ℝ} :
    IsTwoScaleSeparatedAt (-m) T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in ↔
      IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in := by
  simp only [isTwoScaleSeparatedAt_iff, twoScaleOuterDerivConst_neg]
/-- Dot-notation mass-negation invariance of `IsTwoScaleSeparatedAt`. -/
theorem IsTwoScaleSeparatedAt.neg {M k : ℕ} {m : Fin M → ℝ}
    {T C₀ δ_out c_out a_exp t_base dir u : ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)}
    {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ} {f_in : ℝ}
    (h : IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in) :
    IsTwoScaleSeparatedAt (-m) T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in :=
  isTwoScaleSeparatedAt_neg.mpr h
/-- Weakening the threshold constant `C₀' ≤ C₀` preserves `IsTwoScaleSeparatedAt`. -/
theorem IsTwoScaleSeparatedAt.mono_const {M k : ℕ} {m : Fin M → ℝ}
    {T C₀ C₀' δ_out c_out a_exp t_base dir u : ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)}
    {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ} {f_in : ℝ} (hC : C₀' ≤ C₀)
    (h : IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in) :
    IsTwoScaleSeparatedAt m T C₀' δ_out c_out a_exp t_base dir u x S₀ A sub b f_in := by
  rcases h with ⟨hc, hδ, ha0, ha12, hdir, hτ, h2C, hE, hS₀, hsub, hA⟩
  exact ⟨hc, hδ, ha0, ha12, hdir, hτ, by nlinarith, hE, hS₀, fun i ↦
    let ⟨hb, hs, hcl, hd⟩ := hsub i
    ⟨hb, (mul_le_mul_of_nonneg_right hC (by positivity)).trans hs, hcl, hd⟩,
    hA.imp id fun ⟨hf, hs, hcl, hd⟩ ↦
      ⟨hf, (mul_le_mul_of_nonneg_right hC (by positivity)).trans hs, hcl, hd⟩⟩

private lemma twoScale_outer_scales_sep {M k : ℕ} {m : Fin M → ℝ}
    {T C₀ δ_out c_out a_exp t_base dir u : ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)}
    {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ} {f_in : ℝ}
    (h : IsTwoScaleSeparatedAt m T C₀ δ_out c_out a_exp t_base dir u x S₀ A sub b f_in) :
    0 < c_out * Real.sqrt (1 + t_base + dir * u) ∧ 0 ≤ δ_out * (1 + t_base + dir * u) ^ a_exp ∧
      2 * C₀ * (δ_out * (1 + t_base + dir * u) ^ a_exp) ≤ c_out * Real.sqrt (1 + t_base + dir * u)
    := by
  rcases h with ⟨hc, hδ, _, ha12, _, hτ, h2C, _⟩
  have h1τ : 0 < 1 + t_base + dir * u := by linarith
  have hr := Real.sqrt_eq_rpow (1 + t_base + dir * u) ▸
    Real.rpow_le_rpow_of_exponent_le (by linarith) ha12.le
  rcases le_or_gt 0 C₀ with hC | hC <;> refine ⟨by positivity, by positivity, ?_⟩
  · exact (mul_le_mul h2C hr (by positivity) hc.le).trans_eq' (by ring)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)

private lemma norm_sub_clusterCenter_le_quarter_twoScale {M : ℕ} {m : Fin M → ℝ} {x : Fin M → ℂ}
    {B : Finset (Fin M)} {a R : ℝ} (hB : IsClusterAt x B a) (hmB : subsetMass m B ≠ 0)
    (hsep : twoScaleClusterConst m * a ≤ R) {i : Fin M} (hi : i ∈ B) :
    ‖x i - clusterCenter m x B‖ ≤ R / 4 := by
  have := norm_sub_clusterCenter_le hB hmB hi; have := (mul_le_mul_of_nonneg_right
    (four_mul_massRatio_le_twoScaleClusterConst m hmB) hB.nonneg).trans hsep; linarith

/-- Under `IsTwoScaleSeparatedAt`, distinct subclusters of `A ⊆ S₀` satisfy
`(1 / 2) * max (b i) (b j) ≤ clusterDist m x (sub i) (sub j)` and `0 < clusterDist`. -/
theorem clusterDist_pos_of_twoScale {M k : ℕ} {κ T δ_out c_out a_exp t_base dir u f_in : ℝ}
    {m : Fin M → ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)}
    {b : Fin k → ℝ} (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A) (hAS : A ⊆ S₀)
    (hpart : IsSubclusterPartition A sub) (hsep : IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u x S₀ A sub b f_in)
    {i j : Fin k} (hij : i ≠ j) :
    (1 / 2 : ℝ) * max (b i) (b j) ≤ clusterDist m x (sub i) (sub j) ∧
      0 < clusterDist m x (sub i) (sub j) := by
  obtain ⟨hbi, hsepi, hisoi, hdi⟩ := hsep.2.2.2.2.2.2.2.2.2.1 i
  obtain ⟨hbj, hsepj, hisoj, hdj⟩ := hsep.2.2.2.2.2.2.2.2.2.1 j
  obtain ⟨p, hp⟩ := hpart.nonempty i; obtain ⟨q, hq⟩ := hpart.nonempty j
  have := hdi p hp q (Finset.mem_sdiff.mpr ⟨hAS (hpart.subset j hq),
    Finset.disjoint_left.mp (hpart.disjoint hij.symm) hq⟩)
  have := norm_sub_rev (x p) (x q) ▸ hdj q hq p (Finset.mem_sdiff.mpr ⟨hAS (hpart.subset i hp),
    Finset.disjoint_left.mp (hpart.disjoint hij) hp⟩)
  have := norm_sub_clusterCenter_le_quarter_twoScale hisoi
    (hm.subsetMass_ne_zero hκ (hpart.subset i) ⟨p, hp⟩) hsepi hp
  have := norm_sub_clusterCenter_le_quarter_twoScale hisoj
    (hm.subsetMass_ne_zero hκ (hpart.subset j) ⟨q, hq⟩) hsepj hq
  have h1 := norm_add_le (x p - clusterCenter m x (sub j)) (clusterCenter m x (sub j) - x q)
  have h2 := norm_add_le (x p - clusterCenter m x (sub i))
    (clusterCenter m x (sub i) - clusterCenter m x (sub j))
  rw [sub_add_sub_cancel, norm_sub_rev (clusterCenter m x (sub j))] at h1
  rw [sub_add_sub_cancel, ← clusterDist_apply] at h2
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨max_le (by linarith) (by linarith),
    lt_of_lt_of_le (by positivity) (by linarith : b i / 2 ≤ _)⟩

private lemma abs_log_norm_sub_le_log_two_loc {u v : ℂ} (hv : 0 < ‖v‖) (huv : ‖u - v‖ ≤ ‖v‖ / 2) :
    |Real.log ‖u‖ - Real.log ‖v‖| ≤ Real.log 2 := by
  have hlow : ‖v‖ / 2 ≤ ‖u‖ := by
    have := norm_add_le u (v - u); rw [add_sub_cancel, norm_sub_rev] at this; linarith
  have hhigh : ‖u‖ ≤ 2 * ‖v‖ := by
    have := norm_add_le v (u - v); rw [add_sub_cancel] at this; linarith
  have := (Real.log_div hv.ne' two_ne_zero) ▸ Real.log_le_log (half_pos hv) hlow
  have := (Real.log_le_log ((half_pos hv).trans_le hlow) hhigh).trans_eq
    (by rw [Real.log_mul two_ne_zero hv.ne', add_comm])
  rw [abs_le]; constructor <;> linarith

/-- Two-scale analogue of `\eqref{eq:ES1Skapprox}`: approximation of `subclusterEnergy m x A sub`
by `∑_{i < j} m_{sub i} m_{sub j} log d(sub i, sub j)` up to `subclusterEnergyApproxConst m`. -/
theorem subclusterEnergy_approx_twoScale {M k : ℕ} {κ T δ_out c_out a_exp t_base dir u f_in : ℝ}
    {m : Fin M → ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)}
    {b : Fin k → ℝ} (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A) (hAS : A ⊆ S₀)
    (hpart : IsSubclusterPartition A sub) (hsep : IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u x S₀ A sub b f_in) :
    |subclusterEnergy m x A sub - ∑ i : Fin k, ∑ j : Fin k, if i < j then
        subsetMass m (sub i) * subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j))
      else 0| ≤ subclusterEnergyApproxConst m := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hS₀_iso := hsep.2.2.2.2.2.2.2.2.1; have hsub_sep := hsep.2.2.2.2.2.2.2.2.2.1
  have hA_sep := hsep.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hb_out, _, h2C_out⟩ := twoScale_outer_scales_sep hsep
  let c := clusterCenter m x; let d := clusterDist m x
  let OuterErr := ∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ A, m j * m ℓ *
    (Real.log ‖c (sub i) - x j‖ - Real.log ‖c A - x j‖)
  let CrossErr := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
    m ℓ₁ * m ℓ₂ * ((Real.log ‖c (sub i) - x ℓ₂‖ - Real.log (d (sub i) (sub j))) +
      (1 / 2 : ℝ) * (Real.log (d (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖))
  have hdiff : subclusterEnergy m x A sub - ∑ i : Fin k, ∑ j : Fin k, (if i < j then
      subsetMass m (sub i) * subsetMass m (sub j) * Real.log (d (sub i) (sub j)) else 0) =
      OuterErr + CrossErr := by
    let g (a e : Fin M) := m a * m e * Real.log ‖x a - x e‖
    let T_out (v : Fin k → ℂ) := ∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ A,
      m j * m ℓ * (Real.log ‖x j - x ℓ‖ - Real.log ‖v i - x j‖)
    let T_in := ∑ i : Fin k, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub i, g ℓ₁ ℓ₂
    let T_cross := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j, g ℓ₁ ℓ₂
    let T_csub := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
      m ℓ₂ * m ℓ₁ * (Real.log ‖x ℓ₂ - x ℓ₁‖ - Real.log ‖c (sub i) - x ℓ₂‖)
    let T_d := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
      m ℓ₁ * m ℓ₂ * Real.log (d (sub i) (sub j))
    have hAA : (∑ a ∈ A, ∑ e ∈ A, g a e) = T_in + T_cross := by
      rw [hpart.sum_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← Finset.sum_sdiff (hpart.subset i), add_comm (∑ _ ∈ A \ sub i, _),
        Finset.sum_add_distrib, hpart.sum_sdiff_eq i]; congr 1; exact Finset.sum_comm
    have hE_A : clusterEnergy m x A =
        T_out (fun _ ↦ c A) + (1 / 2 : ℝ) * T_in + (1 / 2 : ℝ) * T_cross := by
      rw [clusterEnergy_eq, hpart.sum_eq]
      have hAA' : (∑ a ∈ A, ∑ e ∈ A, m a * m e * Real.log ‖x a - x e‖) = T_in + T_cross := hAA
      rw [hAA']; ring
    have hE_sub : ∑ i : Fin k, clusterEnergy m x (sub i) =
        T_out (fun i ↦ c (sub i)) + T_csub + (1 / 2 : ℝ) * T_in := by
      simp only [clusterEnergy_eq, T_out, T_csub, T_in, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : Finset.univ \ sub i = (Finset.univ \ A) ∪ (A \ sub i) := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun h ↦ by by_cases ha : a ∈ A <;> simp [ha, h],
          fun h ha ↦ h.elim (· (hpart.subset i ha)) (·.2 ha)⟩
      simp_rw [hc, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1), Finset.sum_add_distrib,
        hpart.sum_sdiff_eq i]; congr 1; congr 1; exact Finset.sum_comm
    have htarget : (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
          subsetMass m (sub j) * Real.log (d (sub i) (sub j)) else 0) = (1 / 2 : ℝ) * T_d := by
      rw [← half_sum_offdiag_eq_ordered _ (fun i j ↦ by
        dsimp [d]; rw [mul_comm (subsetMass m _), clusterDist_comm]) (fun i ↦ by simp [d])]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show d (sub i) (sub i) = 0 from
        clusterDist_self _ _ _, Real.log_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [subsetMass_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    have hO : T_out (fun _ ↦ c A) - T_out (fun i ↦ c (sub i)) = OuterErr := by
      simp_rw [T_out, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hC : (1 / 2 : ℝ) * T_cross - T_csub - (1 / 2 : ℝ) * T_d = CrossErr := by
      simp_rw [T_cross, T_csub, T_d, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [g, norm_sub_rev (x _) (x _)]; ring
    rw [subclusterEnergy_apply, hE_A, hE_sub, htarget]; linarith
  have houter_term (i : Fin k) (ℓ) (hℓ : ℓ ∈ sub i) (j) (hj : j ∈ Finset.univ \ A) :
      |Real.log ‖c (sub i) - x j‖ - Real.log ‖c A - x j‖| ≤ Real.log 2 := by
    by_cases hsubA : sub i = A
    · rw [hsubA, sub_self, abs_zero]; exact hlog2
    · have hj_n := (Finset.mem_sdiff.mp hj).2; have hℓA := hpart.subset i hℓ
      have hmi := hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)
      have hmA := hm.subsetMass_ne_zero hκ Subset.rfl ⟨ℓ, hℓA⟩
      suffices hbd : ‖c (sub i) - x ℓ‖ + ‖x ℓ - c A‖ ≤ ‖c A - x j‖ / 2 ∧ 0 < ‖c A - x j‖ from
        abs_log_norm_sub_le_log_two_loc hbd.2 (by
          have := norm_add_le (c (sub i) - x ℓ) (x ℓ - c A)
          rw [show (c (sub i) - x ℓ) + (x ℓ - c A) = (c (sub i) - x j) - (c A - x j) by ring]
            at this; linarith [hbd.1])
      by_cases hjS : j ∈ S₀
      · rcases hA_sep with rfl | ⟨_, hsepf, hisof, hdistf⟩
        · exact (hj_n hjS).elim
        · have := norm_sub_clusterCenter_le_quarter_twoScale hisof hmA hsepf hℓA
          have := hdistf ℓ hℓA j (Finset.mem_sdiff.mpr ⟨hjS, hj_n⟩)
          have ht := norm_add_le (x ℓ - c A) (c A - x j); rw [sub_add_sub_cancel] at ht
          obtain ⟨a, haA, ha_not⟩ : ∃ a ∈ A, a ∉ sub i := by
            by_contra hn; push Not at hn; exact hsubA (Finset.Subset.antisymm (hpart.subset i) hn)
          obtain ⟨_, hsepi, hisoi, hdisti⟩ := hsub_sep i
          have := (hdisti ℓ hℓ a (Finset.mem_sdiff.mpr ⟨hAS haA, ha_not⟩)).trans
            (hisof.norm_sub_le hℓA haA)
          have := four_le_twoScaleClusterConst m; have := hisof.nonneg
          have := (norm_sub_rev (c (sub i)) (x ℓ)).trans_le
            ((norm_sub_clusterCenter_le_quarter_twoScale hisoi hmi hsepi hℓ).trans
              (by nlinarith : b i / 4 ≤ f_in / 16))
          exact ⟨by linarith, by linarith⟩
      · have hC_a : twoScaleClusterConst m * (δ_out * (1 + t_base + dir * u) ^ a_exp) ≤
            (c_out * Real.sqrt (1 + t_base + dir * u)) / 2 := by linarith
        have hclA : IsClusterAt x A (δ_out * (1 + t_base + dir * u) ^ a_exp) :=
          isClusterAt_iff.mpr ⟨⟨ℓ, hℓA⟩, fun p hp q hq ↦ hS₀_iso.norm_sub_le (hAS hp) (hAS hq)⟩
        have := norm_sub_clusterCenter_le_quarter_twoScale hclA hmA hC_a hℓA
        have := (norm_sub_rev (c (sub i)) (x ℓ)).trans_le
          (norm_sub_clusterCenter_le_quarter_twoScale (isClusterAt_iff.mpr ⟨⟨ℓ, hℓ⟩,
            fun p hp q hq ↦ hclA.norm_sub_le (hpart.subset i hp) (hpart.subset i hq)⟩)
            hmi hC_a hℓ)
        have := hS₀_iso.norm_sub_ge (hAS hℓA) hjS
        have ht := norm_add_le (x ℓ - c A) (c A - x j); rw [sub_add_sub_cancel] at ht
        exact ⟨by linarith, by linarith⟩
  let M_tot := ∑ a : Fin M, |m a|
  have hM_le (B : Finset (Fin M)) : ∑ a ∈ B, |m a| ≤ M_tot :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  have hO_bd : |OuterErr| ≤ Real.log 2 * M_tot ^ 2 := by
    have h1 := ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ hℓ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (houter_term i ℓ hℓ j hj) (by positivity) :
      |OuterErr| ≤ ∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ A, |m j| * |m ℓ| * Real.log 2)
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum] at h1; rw [← hpart.sum_eq (fun ℓ ↦ |m ℓ|)] at h1
    have hA_le := hM_le A; have hU_le := hM_le (Finset.univ \ A)
    have hA_nn : 0 ≤ ∑ ℓ ∈ A, |m ℓ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hU_nn : 0 ≤ ∑ j ∈ Finset.univ \ A, |m j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact h1.trans ((by gcongr : _ ≤ M_tot * M_tot * Real.log 2).trans_eq (by ring))
  have hcross_term (i : Fin k) (j) (hj : j ∈ Finset.univ.erase i) (ℓ₁) (hℓ₁ : ℓ₁ ∈ sub i)
      (ℓ₂) (hℓ₂ : ℓ₂ ∈ sub j) :
      |(Real.log ‖c (sub i) - x ℓ₂‖ - Real.log (d (sub i) (sub j))) + (1 / 2 : ℝ) *
        (Real.log (d (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖)| ≤ 2 * Real.log 2 := by
    have hij := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨hbi, hsepi, hisoi, hdisti⟩ := hsub_sep i
    obtain ⟨hbj, hsepj, hisoj, hdistj⟩ := hsub_sep j
    obtain ⟨hd_max, hd_pos⟩ := clusterDist_pos_of_twoScale hκ hm hAS hpart hsep hij
    have h1 := norm_sub_clusterCenter_le_quarter_twoScale hisoi
      (hm.subsetMass_ne_zero hκ (hpart.subset i) ⟨ℓ₁, hℓ₁⟩) hsepi hℓ₁
    have h2 := norm_sub_clusterCenter_le_quarter_twoScale hisoj
      (hm.subsetMass_ne_zero hκ (hpart.subset j) ⟨ℓ₂, hℓ₂⟩) hsepj hℓ₂
    have hbj_le : b j / 2 ≤ d (sub i) (sub j) := ((mul_le_mul_of_nonneg_left (le_max_right (b i)
      (b j)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hd_max).trans_eq' (by ring)
    have hpart1 : |Real.log ‖c (sub i) - x ℓ₂‖ - Real.log (d (sub i) (sub j))| ≤ Real.log 2 := by
      dsimp only [d] at hd_pos hbj_le ⊢; rw [clusterDist_apply] at hd_pos hbj_le ⊢
      refine abs_log_norm_sub_le_log_two_loc hd_pos ?_
      rw [show (c (sub i) - x ℓ₂) - (c (sub i) - c (sub j)) = c (sub j) - x ℓ₂ by ring,
        norm_sub_rev]; linarith
    have hpart2 : |Real.log (d (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖| ≤ Real.log 2 := by
      have hbi_uv := hdisti ℓ₁ hℓ₁ ℓ₂ (Finset.mem_sdiff.mpr
        ⟨hAS (hpart.subset j hℓ₂), Finset.disjoint_left.mp (hpart.disjoint hij.symm) hℓ₂⟩)
      have hbj_uv : b j ≤ ‖x ℓ₁ - x ℓ₂‖ := norm_sub_rev (x ℓ₁) (x ℓ₂) ▸ hdistj ℓ₂ hℓ₂ ℓ₁
        (Finset.mem_sdiff.mpr
          ⟨hAS (hpart.subset i hℓ₁), Finset.disjoint_left.mp (hpart.disjoint hij) hℓ₁⟩)
      have ht := norm_add_le (c (sub i) - x ℓ₁) (x ℓ₂ - c (sub j))
      rw [show (c (sub i) - x ℓ₁) + (x ℓ₂ - c (sub j)) = (c (sub i) - c (sub j)) -
        (x ℓ₁ - x ℓ₂) by ring, norm_sub_rev (c (sub i))] at ht
      dsimp only [d]; rw [clusterDist_apply]
      exact abs_log_norm_sub_le_log_two_loc (hbi.trans_le hbi_uv) (by linarith)
    have habs := abs_add_le (Real.log ‖c (sub i) - x ℓ₂‖ - Real.log (d (sub i) (sub j)))
      ((1 / 2 : ℝ) * (Real.log (d (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs; linarith
  have hC_bd : |CrossErr| ≤ (2 * Real.log 2) * M_tot ^ 2 := by
    have h1 := (((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ₁ hℓ₁ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ₂ hℓ₂ ↦ by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hcross_term i j hj ℓ₁ hℓ₁ ℓ₂ hℓ₂)
          (by positivity)).trans (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) :
      |CrossErr| ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
        |m ℓ₁| * |m ℓ₂| * (2 * Real.log 2))
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul] at h1; rw [← hpart.sum_eq (fun a ↦ |m a|)] at h1
    have hA_le := hM_le A
    have hA_nn : 0 ≤ ∑ a ∈ A, |m a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact h1.trans ((by gcongr : _ ≤ M_tot * M_tot * (2 * Real.log 2)).trans_eq (by ring))
  rw [hdiff, subclusterEnergyApproxConst_apply]; linarith [abs_add_le OuterErr CrossErr]

/-- Two-scale analogue of `\eqref{eq:hatdisaverage}`: for `1 < T`, `avgLogDist` equals the
`m_{sub i} m_{sub j}`-weighted average of `shiftedLogDist` up to
`subclusterEnergyApproxConst m / (|subclusterMassWeightSum m sub| * log T)`. -/
theorem avgLogDist_approx_twoScale {M k : ℕ} {κ T δ_out c_out a_exp t_base dir u f_in : ℝ}
    {m : Fin M → ℝ} {x : Fin M → ℂ} {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)}
    {b : Fin k → ℝ} (hT : 1 < T) (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A)
    (hAS : A ⊆ S₀) (hpart : IsSubclusterPartition A sub) (hsep : IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u x S₀ A sub b f_in)
    (hD : subclusterMassWeightSum m sub ≠ 0) :
    |avgLogDist T m x A sub - (∑ i : Fin k, ∑ j : Fin k, if i < j then
          subsetMass m (sub i) * subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j)
        else 0) / subclusterMassWeightSum m sub| ≤
      subclusterEnergyApproxConst m / (|subclusterMassWeightSum m sub| * Real.log T) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT; let D := subclusterMassWeightSum m sub
  let E_approx := ∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
    subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j)) else 0
  have hnum : (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
      subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j) else 0) =
      (1 / 2 : ℝ) * D - E_approx / Real.log T := by
    simp_rw [show ∀ i j : Fin k, (if i < j then subsetMass m (sub i) * subsetMass m (sub j) *
        shiftedLogDist T m x (sub i) (sub j) else 0) = (1 / 2 : ℝ) * (if i < j then
          subsetMass m (sub i) * subsetMass m (sub j) else 0) - (if i < j then
          subsetMass m (sub i) * subsetMass m (sub j) *
          Real.log (clusterDist m x (sub i) (sub j)) else 0) / Real.log T from fun i j ↦ by
        split_ifs <;> [ (rw [shiftedLogDist_apply]; ring); simp ], Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, ← subclusterMassWeightSum_apply]; rfl
  have hdiff : avgLogDist T m x A sub - (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m
      (sub i) * subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j) else 0) / D =
      -(subclusterEnergy m x A sub - E_approx) / (Real.log T * D) := by
    rw [avgLogDist_apply, hnum]; dsimp only [D]; have := hlogT.ne'; field_simp; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hlogT, mul_comm (Real.log T) |D|]
  exact div_le_div_of_nonneg_right (subclusterEnergy_approx_twoScale hκ hm hAS hpart hsep)
    (mul_nonneg (abs_nonneg D) hlogT.le)

end TwoScaleSeparationAndApprox

/-! ### Two-Scale Energy Drift and Claim 13 -/
section TwoScaleDriftAndClaim14

/-- Time-signed power-decay MVT bound: for `a < 1 / 2`, `dir ∈ {1, -1}`, `K₂ ≥ 0`, and
`|f'(s)| ≤ K₁ + K₂ * (1 + t_base + dir * s) ^ (2 * a - 2)` on `[u₁, u₂]` where
`0 ≤ t_base + dir * s`, we have `|f u₂ - f u₁| ≤ K₁ * (u₂ - u₁) + K₂ / (1 - 2 * a)`. -/
theorem abs_sub_le_of_deriv_le_rpow_signed {f : ℝ → ℝ} {u₁ u₂ K₁ K₂ a t_base dir : ℝ}
    (hu : u₁ ≤ u₂) (ha : a < 1 / 2) (hdir : dir = 1 ∨ dir = -1) (hK₂ : 0 ≤ K₂)
    (ht_nonneg : ∀ s ∈ Icc u₁ u₂, 0 ≤ t_base + dir * s)
    (hf_deriv : ∀ s ∈ Icc u₁ u₂, ∃ f', HasDerivWithinAt f f' (Icc u₁ u₂) s ∧
      |f'| ≤ K₁ + K₂ * (1 + t_base + dir * s) ^ (2 * a - 2)) :
    |f u₂ - f u₁| ≤ K₁ * (u₂ - u₁) + K₂ / (1 - 2 * a) := by
  classical have h12a : 0 < 1 - 2 * a := by linarith
  let Φ (s : ℝ) := K₁ * s - dir * (K₂ / (1 - 2 * a)) * (1 + t_base + dir * s) ^ (2 * a - 1)
  let g (s : ℝ) := if hs : s ∈ Icc u₁ u₂ then (hf_deriv s hs).choose else 0
  have hg {s} (hs : s ∈ Icc u₁ u₂) : HasDerivWithinAt f (g s) (Icc u₁ u₂) s ∧
      |g s| ≤ K₁ + K₂ * (1 + t_base + dir * s) ^ (2 * a - 2) :=
    (show g s = (hf_deriv s hs).choose from dite_eq_left hs) ▸ (hf_deriv s hs).choose_spec
  have hΦ {s} (hs : s ∈ Icc u₁ u₂) :
      HasDerivAt Φ (K₁ + K₂ * (1 + t_base + dir * s) ^ (2 * a - 2)) s := by
    have hp := (Real.hasDerivAt_rpow_const (p := 2 * a - 1)
      (Or.inl (by linarith [ht_nonneg s hs] : 1 + t_base + dir * s ≠ 0))).comp s
      (((hasDerivAt_id' s).const_mul dir).const_add (1 + t_base))
    refine (((hasDerivAt_id' s).const_mul K₁).sub
      (hp.const_mul (dir * (K₂ / (1 - 2 * a))))).congr_deriv ?_
    rw [show 2 * a - 1 - 1 = 2 * a - 2 by ring, mul_one]; have := h12a.ne'
    rcases hdir with rfl | rfl <;> (field_simp; ring)
  have hmono (c : ℝ) (hc : c = 1 ∨ c = -1) : MonotoneOn (fun s ↦ Φ s + c * f s) (Icc u₁ u₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u₁ u₂)
      (fun _ hs ↦ (hΦ hs).continuousAt.continuousWithinAt.add
        ((hg hs).1.continuousWithinAt.const_mul c))
      (fun _ hs ↦ ((hΦ (interior_subset hs)).hasDerivWithinAt).fun_add
        (((hg (interior_subset hs)).1.mono interior_subset).const_mul c))
      fun _ hs ↦ by rcases hc with rfl | rfl <;> linarith [abs_le.mp (hg (interior_subset hs)).2]
  have hu₁ : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, hu⟩; have hu₂ : u₂ ∈ Icc u₁ u₂ := ⟨hu, le_rfl⟩
  have hplus := hmono (-1) (.inr rfl) hu₁ hu₂ hu; have hminus := hmono 1 (.inl rfl) hu₁ hu₂ hu
  have hle {u} (hu' : u ∈ Icc u₁ u₂) : (1 + t_base + dir * u) ^ (2 * a - 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [ht_nonneg u hu']) (by linarith)).trans_eq
      (Real.rpow_zero _)
  have hΦ_diff : Φ u₂ - Φ u₁ ≤ K₁ * (u₂ - u₁) + K₂ / (1 - 2 * a) := by
    have := div_nonneg hK₂ h12a.le; have := hle hu₁; have := hle hu₂
    have := Real.rpow_nonneg
      (by linarith [ht_nonneg u₁ hu₁] : 0 ≤ 1 + t_base + dir * u₁) (2 * a - 1)
    have := Real.rpow_nonneg
      (by linarith [ht_nonneg u₂ hu₂] : 0 ≤ 1 + t_base + dir * u₂) (2 * a - 1)
    rcases hdir with rfl | rfl <;> (dsimp [Φ]; nlinarith)
  rw [abs_le]; constructor <;> linarith only [hplus, hminus, hΦ_diff]

private lemma deriv_clusterEnergy_twoScale_min_eff {M : ℕ} {m : Fin M → ℝ} {J : Set ℝ}
    {x : ℝ → Fin M → ℂ} {u T b_in a_out b_out : ℝ} {S₀ B : Finset (Fin M)}
    (hBS₀ : B ⊆ S₀) (hmB : subsetMass m B ≠ 0) (hu : u ∈ J) (hx : IsPointVortexSolOn m J x)
    (hT : 0 < T) (hb_in : 0 < b_in) (hb_out : 0 < b_out) (ha_out : 0 ≤ a_out)
    (hsep_in : twoScaleClusterConst m * (b_in ^ 2 / Real.sqrt T) ≤ b_in)
    (hsep_out : twoScaleClusterConst m * a_out ≤ b_out)
    (hB_in : IsClusterAt (x u) B (b_in ^ 2 / Real.sqrt T))
    (hIn : ∀ p ∈ B, ∀ q ∈ S₀ \ B, b_in ≤ ‖x u p - x u q‖)
    (hS₀ : IsIsolatedClusterAt (x u) S₀ a_out b_out) :
    ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) B) E' J u ∧
      |E'| ≤ twoScaleIndivDerivConst m * (1 / T + a_out ^ 2 / b_out ^ 4) := by
  let a_eff := min (b_in ^ 2 / Real.sqrt T) a_out
  have ha_eff : 0 ≤ a_eff := le_min (by positivity) ha_out
  have hcl_eff : IsClusterAt (x u) B a_eff := by
    rcases min_cases (b_in ^ 2 / Real.sqrt T) a_out with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp only [a_eff, hm]
    exacts [hB_in, isClusterAt_iff.mpr
      ⟨hB_in.nonempty, fun p hp q hq ↦ hS₀.norm_sub_le (hBS₀ hp) (hBS₀ hq)⟩]
  obtain ⟨E', hd, hbd⟩ := clusterEnergy_deriv_bound_twoScale hBS₀ hmB hu hx ha_eff hb_in hb_out
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (twoScaleClusterConst_pos m).le).trans hsep_in)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (twoScaleClusterConst_pos m).le).trans hsep_out) hcl_eff hIn
    fun p hp q hq ↦ hS₀.norm_sub_ge hp hq
  have := hT.ne'; have := hb_in.ne'
  have h2 : (b_in ^ 2 / Real.sqrt T) ^ 2 / b_in ^ 4 = 1 / T := by
    rw [div_pow, Real.sq_sqrt hT.le]; field_simp
  exact ⟨E', hd, hbd.trans (mul_le_mul_of_nonneg_left (add_le_add ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ha_eff (min_le_left _ _) 2) (by positivity)).trans_eq h2)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_eff (min_le_right _ _) 2) (by positivity)))
    (twoScaleIndivDerivConst_pos m).le)⟩

/-- Pointwise derivative bound for `subclusterEnergy m (x s) A sub` under
`IsTwoScaleSeparatedAt`. -/
theorem hasDerivWithinAt_subclusterEnergy_twoScale {M k : ℕ}
    {κ T δ_out c_out a_exp t_base dir u f_in : ℝ} {m : Fin M → ℝ} {J : Set ℝ} {x : ℝ → Fin M → ℂ}
    {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ}
    (hT : 0 < T) (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A)
    (hAS : A ⊆ S₀) (hpart : IsSubclusterPartition A sub) (hu : u ∈ J)
    (hx : IsPointVortexSolOn m J x) (hsep : IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u (x u) S₀ A sub b f_in) :
    ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ subclusterEnergy m (x s) A sub) E' J u ∧
      |E'| ≤ twoScaleInnerDerivConst m / T + twoScaleOuterDerivConst m *
        (δ_out ^ 2 / c_out ^ 4) * (1 + t_base + dir * u) ^ (2 * a_exp - 2) := by
  have hsep_full := hsep
  rcases hsep with ⟨hc, hδ, ha0, ha12, hdir, hτ, h2C, hE, hS₀, hsub, hA_sep⟩
  obtain ⟨hb_out_pos, ha_out_nn, h2C_out⟩ := twoScale_outer_scales_sep hsep_full
  let a_out := δ_out * (1 + t_base + dir * u) ^ a_exp
  let b_out := c_out * Real.sqrt (1 + t_base + dir * u)
  have hC_out : twoScaleClusterConst m * a_out ≤ b_out := by
    have := twoScaleClusterConst_pos m
    change 2 * twoScaleClusterConst m * a_out ≤ b_out at h2C_out; nlinarith
  have h1τ : 0 < 1 + t_base + dir * u := by linarith
  let M_ind := twoScaleIndivDerivConst m; have hMind_pos := twoScaleIndivDerivConst_pos m
  let OutTerm := (δ_out ^ 2 / c_out ^ 4) * (1 + t_base + dir * u) ^ (2 * a_exp - 2)
  have hOut_eq : a_out ^ 2 / b_out ^ 4 = OutTerm := by
    dsimp [a_out, b_out, OutTerm]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ a_exp),
      ← Real.rpow_mul h1τ.le, show (Real.sqrt (1 + t_base + dir * u)) ^ 4 =
      (1 + t_base + dir * u) ^ (2 : ℝ) by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        Real.sq_sqrt h1τ.le, ← Real.rpow_natCast]; norm_num, mul_div_mul_comm,
      ← Real.rpow_sub h1τ]; congr 3; ring
  have hOut_nn : 0 ≤ OutTerm := by dsimp [OutTerm]; positivity
  have hsub_deriv (i : Fin k) : ∃ Ei' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s)
      (sub i)) Ei' J u ∧ |Ei'| ≤ M_ind * (1 / T + OutTerm) := by
    obtain ⟨hbi, hsepi, hisoi, hdisti⟩ := hsub i
    obtain ⟨Ei', hd, hbd⟩ := deriv_clusterEnergy_twoScale_min_eff (hAS.trans' (hpart.subset i))
      (hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)) hu hx hT hbi hb_out_pos
      ha_out_nn hsepi hC_out hisoi hdisti hS₀
    exact ⟨Ei', hd, by
      change _ ≤ M_ind * (1 / T + a_out ^ 2 / b_out ^ 4) at hbd; rwa [hOut_eq] at hbd⟩
  have hA_deriv : ∃ EA' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) A) EA' J u ∧
      |EA'| ≤ M_ind * (1 / T) + (2 * M_ind) * OutTerm := by
    rcases hA_sep with rfl | ⟨hf, hsepf, hisof, hdistf⟩
    · obtain ⟨EA', hd, hbd⟩ := clusterEnergy_deriv_bound_twoScale Subset.rfl
        (hm.subsetMass_ne_zero hκ Subset.rfl hS₀.nonempty) hu hx ha_out_nn hb_out_pos hb_out_pos
        hC_out hC_out hS₀.isClusterAt (fun p _ q hq ↦
          ((Finset.mem_sdiff.mp hq).2 (Finset.mem_sdiff.mp hq).1).elim) fun p hp q hq ↦
          hS₀.norm_sub_ge hp hq
      exact ⟨EA', hd, hbd.trans
        (by rw [hOut_eq]; linarith [show 0 ≤ M_ind * (1 / T) by positivity])⟩
    · obtain ⟨EA', hd, hbd⟩ := deriv_clusterEnergy_twoScale_min_eff hAS
        (hm.subsetMass_ne_zero hκ Subset.rfl hisof.nonempty) hu hx hT hf hb_out_pos ha_out_nn
        hsepf hC_out hisof hdistf hS₀
      change _ ≤ M_ind * (1 / T + a_out ^ 2 / b_out ^ 4) at hbd; rw [hOut_eq] at hbd
      exact ⟨EA', hd, by nlinarith⟩
  obtain ⟨EA', hdA, hbdA⟩ := hA_deriv; choose Ei' hdi hbdi using hsub_deriv
  refine ⟨EA' - ∑ i : Fin k, Ei' i, ?_, ?_⟩
  · rw [show (fun s ↦ subclusterEnergy m (x s) A sub) = fun s ↦ clusterEnergy m (x s) A -
      ∑ i : Fin k, clusterEnergy m (x s) (sub i) from funext fun s ↦
        subclusterEnergy_apply _ _ _ _]
    exact hdA.fun_sub (HasDerivWithinAt.fun_sum fun i _ ↦ hdi i)
  · have hk_le : (k : ℝ) ≤ M := by
      exact_mod_cast hpart.card_le.trans ((Finset.card_le_univ A).trans_eq (Fintype.card_fin M))
    have hsum_le : |∑ i : Fin k, Ei' i| ≤ (k : ℝ) * (M_ind * (1 / T + OutTerm)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hbdi i).trans_eq (by simp)
    have : 0 ≤ 1 / T := by positivity
    calc |EA' - ∑ i : Fin k, Ei' i| ≤ |EA'| + |∑ i : Fin k, Ei' i| := abs_sub _ _
      _ ≤ ((k : ℝ) + 1) * M_ind * (1 / T) + ((k : ℝ) + 2) * M_ind * OutTerm := by linarith
      _ ≤ ((M : ℝ) + 1) * M_ind * (1 / T) + ((M : ℝ) + 2) * M_ind * OutTerm := by gcongr
      _ = _ := by
        rw [twoScaleInnerDerivConst_apply, twoScaleOuterDerivConst_apply]; dsimp [OutTerm]; ring

/-- **Two-scale time variation of `subclusterEnergy`**: over `[u₁, u₂]` of length `≤ T`,
`subclusterEnergy` changes by at most `twoScaleDerivTotalConst m`. -/
theorem subclusterEnergy_change_le_twoScale {M k : ℕ}
    {κ T δ_out c_out a_exp t_base dir u₁ u₂ f_in : ℝ} {m : Fin M → ℝ} {J : Set ℝ}
    {x : ℝ → Fin M → ℂ} {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ}
    (hT : 0 < T) (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A) (hAS : A ⊆ S₀)
    (hpart : IsSubclusterPartition A sub) (hx : IsPointVortexSolOn m J x) (hIcc : Icc u₁ u₂ ⊆ J)
    (hu₁₂ : u₁ ≤ u₂) (hlen : u₂ - u₁ ≤ T) (hsep : ∀ u ∈ Icc u₁ u₂, IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u (x u) S₀ A sub b f_in) :
    |subclusterEnergy m (x u₂) A sub - subclusterEnergy m (x u₁) A sub| ≤
      twoScaleDerivTotalConst m := by
  rcases hsep u₁ ⟨le_rfl, hu₁₂⟩ with ⟨hc, hδ, _, ha12, hdir, _, _, hE, _, _, _⟩
  let K₁ := twoScaleInnerDerivConst m / T
  let K₂ := twoScaleOuterDerivConst m * (δ_out ^ 2 / c_out ^ 4)
  have hmvt := abs_sub_le_of_deriv_le_rpow_signed hu₁₂ ha12 hdir
    (mul_nonneg (twoScaleOuterDerivConst_pos m).le (by positivity))
    (fun s hs ↦ (hsep s hs).2.2.2.2.2.1) (fun s hs ↦
      hasDerivWithinAt_subclusterEnergy_twoScale hT hκ hm hAS hpart hs (hx.mono hIcc) (hsep s hs))
  have := (mul_le_mul_of_nonneg_left hlen (div_nonneg (twoScaleInnerDerivConst_pos m).le hT.le :
    0 ≤ K₁)).trans_eq (div_mul_cancel₀ _ hT.ne')
  have : K₂ / (1 - 2 * a_exp) ≤ 1 := by simpa only [K₂, mul_div_assoc, div_div] using hE
  rw [twoScaleDerivTotalConst_apply]; linarith

/-- **Two-scale time variation of `avgLogDist`**: over `[u₁, u₂]` of length `≤ T` (`1 < T`),
`avgLogDist` changes by at most
`twoScaleDerivTotalConst m / (|subclusterMassWeightSum m sub| * Real.log T)`. -/
theorem avgLogDist_change_le_twoScale {M k : ℕ}
    {κ T δ_out c_out a_exp t_base dir u₁ u₂ f_in : ℝ} {m : Fin M → ℝ} {J : Set ℝ}
    {x : ℝ → Fin M → ℂ} {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ}
    (hT : 1 < T) (hκ : (A.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m A) (hAS : A ⊆ S₀)
    (hpart : IsSubclusterPartition A sub) (hx : IsPointVortexSolOn m J x) (hIcc : Icc u₁ u₂ ⊆ J)
    (hu₁₂ : u₁ ≤ u₂) (hlen : u₂ - u₁ ≤ T) (hsep : ∀ u ∈ Icc u₁ u₂, IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u (x u) S₀ A sub b f_in) :
    |avgLogDist T m (x u₂) A sub - avgLogDist T m (x u₁) A sub| ≤
      twoScaleDerivTotalConst m / (|subclusterMassWeightSum m sub| * Real.log T) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [show avgLogDist T m (x u₂) A sub - avgLogDist T m (x u₁) A sub =
      -(subclusterEnergy m (x u₂) A sub - subclusterEnergy m (x u₁) A sub) /
        (Real.log T * subclusterMassWeightSum m sub) by simp only [avgLogDist_apply]; ring,
    abs_div, abs_neg, abs_mul, abs_of_pos hlogT, mul_comm (Real.log T)]
  exact div_le_div_of_nonneg_right (subclusterEnergy_change_le_twoScale (zero_lt_one.trans hT)
    hκ hm hAS hpart hx hIcc hu₁₂ hlen hsep) (mul_nonneg (abs_nonneg _) hlogT.le)

private lemma claim13_core_twoScale {k s : ℕ} {κ ε R err avg : ℝ}
    {Ω : Fin k → ℝ} {p : Fin k → Fin k → ℝ} {i₀ j₀ c₁ c₂ : Fin k} {P : ℝ}
    (hk_le : k ≤ s) (hε : 0 < ε) (hR_ge1 : 1 ≤ R)
    (hκ_ge_R : 16 * ((s : ℝ) + 1) ^ 4 * R ≤ κ) (herr_le : err ≤ ε / (4 * ((s : ℝ) + 1) ^ 4 * R))
    (hdist_ge : ∀ μ ν : Fin k, μ ≠ ν → ε ≤ p μ ν)
    (hp_ratio : ∀ μ ν a b : Fin k, μ ≠ ν → a ≠ b → p μ ν < R * p a b)
    (hij₀ : i₀ ≠ j₀) (hP_pos : 0 < P) (hΩc_ne : Ω c₁ * Ω c₂ ≠ 0)
    (hpair_up : ∀ i j : Fin k, i ≠ j → |Ω i * Ω j| ≤ (s : ℝ) ^ 2 * P)
    (hopp_pair : ∀ i j : Fin k, i ≠ j →
      (Ω i * Ω j) * (Ω c₁ * Ω c₂) < 0 → |Ω i * Ω j| ≤ ((s : ℝ) ^ 2 / κ) * P)
    (hD_pos_case : 0 < Ω c₁ * Ω c₂ → ((1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ) * P ≤
      ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0)
    (hD_neg_case : Ω c₁ * Ω c₂ < 0 → ((1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ) * P ≤
      -(∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0))
    (havg : |avg - (∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j * p i j else 0) /
      (∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0)| ≤ err)
    (hclaim : (32 * ((s : ℝ) + 1) ^ 4 * R) / 2 ≤ avg / p i₀ j₀ ∨
      avg / p i₀ j₀ ≤ 2 / (32 * ((s : ℝ) + 1) ^ 4 * R)) : False := by
  let D := ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0
  let W := ∑ μ : Fin k, ∑ ν : Fin k, if μ < ν then Ω μ * Ω ν * p μ ν else 0
  have hR_pos := zero_lt_one.trans_le hR_ge1
  have hκ_pos : 0 < κ := (by positivity : 0 < 16 * ((s : ℝ) + 1) ^ 4 * R).trans_le hκ_ge_R
  have hs1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have h1R : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 * R := by nlinarith only [hs1, hR_ge1]
  have hks4 : (k : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 4 := (mul_le_mul (pow_le_pow_left₀
    (Nat.cast_nonneg k) (by exact_mod_cast hk_le.trans (Nat.le_succ s) : (k : ℝ) ≤ (s : ℝ) + 1)
    2) (pow_le_pow_left₀ (Nat.cast_nonneg s) (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) 2)
    (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h16R : 16 * ((s : ℝ) + 1) ^ 4 ≤ 16 * ((s : ℝ) + 1) ^ 4 * R := by
    have : (0 : ℝ) ≤ 16 * ((s : ℝ) + 1) ^ 4 := by positivity
    nlinarith only [this, hR_ge1]
  have hdiv16 {v : ℝ} (hv : v ≤ ((s : ℝ) + 1) ^ 4) : v / κ ≤ 1 / 16 :=
    (div_le_div_iff₀ hκ_pos (by norm_num)).mpr (by nlinarith only [hv, h16R, hκ_ge_R])
  have hk2s2_R : (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R ≤ 1 / 16 := by
    rw [show (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R = ((k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R) / κ by ring,
      div_le_div_iff₀ hκ_pos (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_right hks4 hR_pos.le, hκ_ge_R]
  have hcoeff_D : (1 / 2 : ℝ) ≤ (1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ := by
    have h1 := hdiv16 hks4
    have h2 := hdiv16 ((by linarith : (s : ℝ) ≤ (s : ℝ) + 1).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by norm_num : 4 ≠ 0)))
    nlinarith only [h1, h2]
  let sgnP : ℝ := if 0 < Ω c₁ * Ω c₂ then 1 else -1
  have hsgnP_sq : sgnP ^ 2 = 1 := by dsimp [sgnP]; split_ifs <;> norm_num
  have hsgnP_abs : |sgnP| = 1 := by dsimp [sgnP]; split_ifs <;> norm_num
  have hsgnP_pos : 0 < sgnP * (Ω c₁ * Ω c₂) := by
    dsimp [sgnP]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hΩc_ne]
  have hD_ge_half : (1 / 2 : ℝ) * P ≤ sgnP * D := (mul_le_mul_of_nonneg_right hcoeff_D
    hP_pos.le).trans (by dsimp [sgnP]; split_ifs with h <;>
      [simpa using hD_pos_case h; simpa using hD_neg_case (lt_of_le_of_ne (not_lt.mp h) hΩc_ne)])
  have hsgnP_D : sgnP * D = |D| := by
    rw [← abs_of_pos ((by positivity : (0 : ℝ) < 1 / 2 * P).trans_le hD_ge_half), abs_mul,
      hsgnP_abs, one_mul]
  have hD_abs_ge : (1 / 2 : ℝ) * P ≤ |D| := hsgnP_D ▸ hD_ge_half
  have hp_pos (μ ν : Fin k) (h : μ ≠ ν) : 0 < p μ ν := hε.trans_le (hdist_ge μ ν h)
  have hp0 := hp_pos i₀ j₀ hij₀
  have hupper : avg < ((32 * ((s : ℝ) + 1) ^ 4 * R) / 2) * p i₀ j₀ := by
    have hW_le : |W| ≤ (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * P * (R * p i₀ j₀) := by
      have h1 : |W| ≤ ∑ _μ : Fin k, ∑ _ν : Fin k, (s : ℝ) ^ 2 * P * (R * p i₀ j₀) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun μ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ν _ ↦ ?_
        split_ifs with h
        · rw [abs_mul, abs_of_pos (hp_pos μ ν h.ne)]
          exact mul_le_mul (hpair_up μ ν h.ne) (hp_ratio μ ν i₀ j₀ h.ne hij₀).le
            (hp_pos μ ν h.ne).le (by positivity)
        · rw [abs_zero]; positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1.trans_eq (by ring)
    have := hP_pos.ne'
    have hWD_le : W / D ≤ 2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R * p i₀ j₀ := (le_abs_self _).trans <|
      (abs_div W D).symm ▸ (div_le_div₀ (by positivity) hW_le (by positivity) hD_abs_ge).trans_eq
        (by field_simp)
    have herr_lt : err ≤ p i₀ j₀ := herr_le.trans (((div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [h1R, hε])).trans (hdist_ge i₀ j₀ hij₀))
    have := (abs_sub_le_iff.mp havg).1; have := mul_le_mul_of_nonneg_right hks4 hR_pos.le
    exact (show avg ≤ (2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R + 1) * p i₀ j₀ by linarith).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hp0)
  have hlower : (2 / (32 * ((s : ℝ) + 1) ^ 4 * R)) * p i₀ j₀ < avg := by
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := Finset.exists_min_image (Finset.univ.filter fun q :
      Fin k × Fin k ↦ q.1 ≠ q.2) (fun q ↦ p q.1 q.2) ⟨(i₀, j₀), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij₀⟩⟩
    have hq₀_ne : q₀.1 ≠ q₀.2 := (Finset.mem_filter.mp hq₀_mem).2
    let p_min := p q₀.1 q₀.2; have hpmin_pos := hp_pos q₀.1 q₀.2 hq₀_ne
    let oppErr : ℝ := ((s : ℝ) ^ 2 / κ) * R * P * p_min
    have hoppErr_nn : 0 ≤ oppErr := by positivity
    have hW_low : (|D| - (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P) * p_min ≤ sgnP * W := by
      have hsum := Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) ↦
        Finset.sum_le_sum fun ν (_ : ν ∈ Finset.univ) ↦ (by
          change (if μ < ν then sgnP * (Ω μ * Ω ν) * p_min else 0) - oppErr ≤
            sgnP * (if μ < ν then Ω μ * Ω ν * p μ ν else 0)
          split_ifs with hlt
          · by_cases hneg : sgnP * (Ω μ * Ω ν) < 0
            · have hopp : (Ω μ * Ω ν) * (Ω c₁ * Ω c₂) < 0 := by
                have h1 := mul_neg_of_pos_of_neg hsgnP_pos hneg
                rwa [show (sgnP * (Ω c₁ * Ω c₂)) * (sgnP * (Ω μ * Ω ν)) = sgnP ^ 2 *
                  ((Ω μ * Ω ν) * (Ω c₁ * Ω c₂)) by ring, hsgnP_sq, one_mul] at h1
              have habs : |Ω μ * Ω ν| = -(sgnP * (Ω μ * Ω ν)) := by
                rw [← one_mul |Ω μ * Ω ν|, ← hsgnP_abs, ← abs_mul, abs_of_neg hneg]
              have hmul1 : |Ω μ * Ω ν| * p μ ν ≤ oppErr := (mul_le_mul (hopp_pair μ ν hlt.ne hopp)
                (hp_ratio μ ν q₀.1 q₀.2 hlt.ne hq₀_ne).le (hp_pos μ ν hlt.ne).le
                (by positivity)).trans_eq (by dsimp only [oppErr]; ring)
              have := mul_nonpos_of_nonpos_of_nonneg hneg.le hpmin_pos.le
              have : sgnP * (Ω μ * Ω ν * p μ ν) = -(|Ω μ * Ω ν| * p μ ν) := by rw [habs]; ring
              linarith
            · have := mul_le_mul_of_nonneg_left
                (hq₀_min (μ, ν) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.ne⟩))
                (not_lt.mp hneg)
              linarith
          · rw [mul_zero]; linarith)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hLHS : (∑ μ : Fin k, ∑ ν : Fin k, if μ < ν then sgnP * (Ω μ * Ω ν) * p_min else 0) =
          |D| * p_min := by
        rw [← hsgnP_D]; simp only [D, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by split_ifs <;> ring
      rw [hLHS, show (∑ μ : Fin k, ∑ ν : Fin k, sgnP * if μ < ν then Ω μ * Ω ν * p μ ν else 0) =
        sgnP * W by simp only [W, Finset.mul_sum]] at hsum
      have : (k : ℝ) * ((k : ℝ) * oppErr) = (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P * p_min := by
        dsimp [oppErr]; ring
      linarith
    have hneg_small : (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P ≤ (1 / 4 : ℝ) * |D| :=
      ((mul_le_mul_of_nonneg_right hk2s2_R hP_pos.le).trans (by linarith only [hP_pos] :
        (1 / 16 : ℝ) * P ≤ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * P))).trans
        (mul_le_mul_of_nonneg_left hD_abs_ge (by norm_num))
    have hWD_ge : (3 / 4 : ℝ) * p_min ≤ W / D := by
      have hsgnP_ne : sgnP ≠ 0 := by dsimp [sgnP]; split_ifs <;> norm_num
      have hD_pos : 0 < |D| := (by positivity : (0 : ℝ) < 1 / 2 * P).trans_le hD_abs_ge
      rw [show W / D = (sgnP * W) / (sgnP * D) by field_simp, hsgnP_D, le_div_iff₀ hD_pos]
      exact (show (3 / 4 : ℝ) * p_min * |D| = ((3 / 4 : ℝ) * |D|) * p_min by ring).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith) hpmin_pos.le).trans hW_low)
    have herr_small : err ≤ (1 / 4 : ℝ) * p_min := by
      have h1 : ε / (4 * ((s : ℝ) + 1) ^ 4 * R) ≤ (1 / 4 : ℝ) * ε := by
        rw [div_le_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_left h1R hε.le]
      exact herr_le.trans (h1.trans (by linarith [hdist_ge q₀.1 q₀.2 hq₀_ne]))
    have := (abs_sub_le_iff.mp havg).2; have hp0_lt : p i₀ j₀ < R * p_min :=
      hp_ratio i₀ j₀ q₀.1 q₀.2 hij₀ hq₀_ne
    have hcoeff : 2 / (32 * ((s : ℝ) + 1) ^ 4 * R) * (R * p_min) ≤ (1 / 2 : ℝ) * p_min := by
      have := hR_pos.ne'; rw [show 2 / (32 * ((s : ℝ) + 1) ^ 4 * R) * (R * p_min) =
        p_min / (16 * ((s : ℝ) + 1) ^ 4) by field_simp; ring, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (by linarith : 2 ≤ 16 * ((s : ℝ) + 1) ^ 4) hpmin_pos.le]
    exact (mul_lt_mul_of_pos_left hp0_lt (by positivity)).trans_le (hcoeff.trans (by linarith))
  rcases hclaim with hbig | hsmall
  · exact not_lt_of_ge ((le_div_iff₀ hp0).mp hbig) hupper
  · exact not_lt_of_ge ((div_le_iff₀ hp0).mp hsmall) hlower

/-- **Two-scale Claim 13**: dichotomy yielding distant-scale pairs `(i₁, j₁)` and `(i₂, j₂)` with
`i₁ < j₁`, `i₂ < j₂` under `IsTwoScaleSeparatedAt`. -/
theorem claim13_distant_scales_twoScale {M k : ℕ}
    {κ T δ_out c_out a_exp t_base dir u f_in ε : ℝ} {m : Fin M → ℝ} {x : Fin M → ℂ}
    {S₀ A : Finset (Fin M)} {sub : Fin k → Finset (Fin M)} {b : Fin k → ℝ}
    (hk : 3 ≤ k) (hκ : slowGrowthKappa A.card ≤ κ) (hm : SubsetOrderMassCondition κ m A)
    (hAS : A ⊆ S₀) (hpart : IsSubclusterPartition A sub) (hsep : IsTwoScaleSeparatedAt m T
      (twoScaleClusterConst m) δ_out c_out a_exp t_base dir u x S₀ A sub b f_in)
    (hε : 0 < ε) (hdist_ge : ∀ μ ν : Fin k, μ ≠ ν → ε ≤ shiftedLogDist T m x (sub μ) (sub ν))
    (hT : claim13Threshold m A ε ≤ T) {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀)
    (hclaim : Real.sqrt (slowGrowthAlpha A.card k) / 2 ≤
        avgLogDist T m x A sub / shiftedLogDist T m x (sub i₀) (sub j₀) ∨
      avgLogDist T m x A sub / shiftedLogDist T m x (sub i₀) (sub j₀) ≤
        2 / Real.sqrt (slowGrowthAlpha A.card k)) :
    ∃ i₁ j₁ i₂ j₂ : Fin k, i₁ < j₁ ∧ i₂ < j₂ ∧
      (3 * (slowGrowthAlpha A.card (k - 1)) ^ 2) ^ (k ^ 2) ≤
        shiftedLogDist T m x (sub i₁) (sub j₁) / shiftedLogDist T m x (sub i₂) (sub j₂) := by
  by_contra hcon; push Not at hcon
  let s := A.card; let R := (3 * (slowGrowthAlpha s (k - 1)) ^ 2) ^ (k ^ 2)
  let p (μ ν : Fin k) := shiftedLogDist T m x (sub μ) (sub ν)
  have hk_le := hpart.card_le; have hT_gt1 := (one_lt_claim13Threshold m A ε).trans_le hT
  have hκ_s := (cast_lt_slowGrowthKappa s).trans_le hκ
  have hR_ge1 : 1 ≤ R := one_le_pow₀ (by have := two_le_slowGrowthAlpha s (k - 1); nlinarith)
  have hR_le_s : R ≤ (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) := by
    have := (slowGrowthAlpha_pos s (k - 1)).le
    have := slowGrowthAlpha_mono s (by omega : k - 1 ≤ s); have := two_le_slowGrowthAlpha s s
    exact (pow_le_pow_left₀ (by positivity) (by gcongr) (k ^ 2)).trans
      (pow_le_pow_right₀ (by nlinarith) (Nat.pow_le_pow_left hk_le 2))
  have hp_ratio (μ ν a b : Fin k) (hμν : μ ≠ ν) (hab : a ≠ b) : p μ ν < R * p a b := by
    have hp_ord (u v : Fin k) (huv : u ≠ v) :
        shiftedLogDist T m x (sub (min u v)) (sub (max u v)) = p u v := by
      rcases lt_or_gt_of_ne huv with h | h <;>
        simp only [p, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h.le,
          shiftedLogDist_comm]
    have hlt := hcon (min μ ν) (max μ ν) (min a b) (max a b)
      (min_lt_max.mpr hμν) (min_lt_max.mpr hab)
    rw [hp_ord μ ν hμν, hp_ord a b hab] at hlt
    exact (div_lt_iff₀ (hε.trans_le (hdist_ge a b hab))).mp hlt
  obtain ⟨hD_min, hD_ne⟩ := minSubclusterWeightBound_le_abs_weightSum hκ hm (by omega) hpart
  obtain ⟨c₁, c₂, P, _, hP_pos, hpair_up, hopp_pair, _, hD_pos_case, hD_neg_case⟩ :=
    hm.clusterPair_domination hκ_s (by omega) hpart.nonempty (fun _ _ h ↦ hpart.disjoint h)
      hpart.subset
  have hκ_ge_R : 16 * ((s : ℝ) + 1) ^ 4 * R ≤ κ :=
    (show 16 * ((s : ℝ) + 1) ^ 4 * R ≤ slowGrowthKappa s by
      rw [slowGrowthKappa_apply]; gcongr).trans hκ
  have herr_le : subclusterEnergyApproxConst m / (|subclusterMassWeightSum m sub| * Real.log T) ≤
      ε / (4 * ((s : ℝ) + 1) ^ 4 * R) := by
    have hlogT := Real.log_pos hT_gt1; have hR_pos := zero_lt_one.trans_le hR_ge1
    have hexp_lt : Real.exp (4 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) *
        subclusterEnergyApproxConst m / (minSubclusterWeightBound m A * ε)) < T := by
      rw [claim13Threshold_def] at hT; linarith
    have hlogT_ge : 4 * ((s : ℝ) + 1) ^ 4 * R * subclusterEnergyApproxConst m /
        (minSubclusterWeightBound m A * ε) ≤ Real.log T := by
      refine le_trans ?_
        ((Real.log_le_log (Real.exp_pos _) hexp_lt.le).trans_eq' (Real.log_exp _))
      have := subclusterEnergyApproxConst_pos m; have := minSubclusterWeightBound_pos m A; gcongr
    rw [div_le_iff₀ (mul_pos (minSubclusterWeightBound_pos m A) hε),
      mul_comm (Real.log T)] at hlogT_ge
    rw [div_le_div_iff₀ (mul_pos ((minSubclusterWeightBound_pos m A).trans_le hD_min) hlogT)
      (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hD_min (mul_nonneg hε.le hlogT.le)]
  have havg := avgLogDist_approx_twoScale hT_gt1 hκ_s hm hAS hpart hsep hD_ne
  rw [subclusterMassWeightSum_apply] at havg herr_le
  rw [sqrt_slowGrowthAlpha_eq (s := s) hk] at hclaim
  exact claim13_core_twoScale hk_le hε hR_ge1 hκ_ge_R herr_le hdist_ge hp_ratio hij₀ hP_pos
    (mul_ne_zero (hm.subsetMass_ne_zero hκ_s (hpart.subset c₁) (hpart.nonempty c₁))
      (hm.subsetMass_ne_zero hκ_s (hpart.subset c₂) (hpart.nonempty c₂)))
    hpair_up hopp_pair hD_pos_case hD_neg_case havg hclaim

end TwoScaleDriftAndClaim14

end Papers.arxiv_2402_07316
end
