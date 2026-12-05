/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Hsin Wang, Justin Baker, Cory Hauck,
   Bao Wang, "Learning to Control the Smoothness of Graph Convolutional Network Features",
   arXiv:2410.14604 (v1), https://arxiv.org/abs/2410.14604v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14604.SmoothnessLinearAndLeaky
public import Papers.arxiv_2410_14604.SmoothnessReLU

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Disproofs, Non-Vacuity Witnesses, and Sharp Repairs

Formalizes standing-hypothesis non-vacuity together with counterexamples and sharp repairs for
the three compiled mathematical discrepancies in `arXiv:2410.14604v1` using standard Lean axioms:

1. **Non-vacuity**: `standing_hypotheses_nonempty` exhibits `K_2` and `z = (1, -1)`.
2. **Erratum 1 (`cor:smoothness effective control`)**: `disproof_cor_effective_control_relu` and
   `disproof_cor_effective_control_leakyRelu` refute the unconditional `<`/`=` claims; sharp IFFs
   are proved in `cor_effective_control_part1`, `_relu_iff`, and `_leakyRelu_iff`.
3. **Erratum 2 (ELU/SELU range `[0, 1)`)**: `path3` refutes `[0, 1)` equality for `Real.elu`
   and `selu`, while `elu_smoothness_control_sharp`, `selu_smoothness_control_sharp`, and
   `elu_smoothness_control_eq_Ico_of_regular` prove sharp bounds and regular-graph equality.
4. **Erratum 3 (General activation Remark)**: `deadzoneAct` gives
   `disproof_remark_general_activation` and `not_remark_general_activation`, while
   `remark_general_activation_repair` restores the result under `∀ x, f x = 0 → x = 0`.
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 0. Shared Scaling Lemma and Standing-Hypothesis Non-Vacuity -/

section SharedAndWitnesses

/-- Nonzero scalar multiplication preserves `normalizedSmoothness`. -/
theorem normalizedSmoothness_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ V) :
    normalizedSmoothness G (c • x) = normalizedSmoothness G x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [normalizedSmoothness_of_ne_zero G (smul_ne_zero hc hx),
      normalizedSmoothness_of_ne_zero G hx, projVecM_smul, norm_smul, norm_smul, Real.norm_eq_abs]
    exact mul_div_mul_left _ _ (abs_pos.mpr hc).ne'

private theorem top_fin2_connected : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .refl u
    · exact ((SimpleGraph.top_adj u v).mpr huv).reachable⟩

private theorem top_fin2_augDeg [DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj] (v : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).augDeg v = 2 := by
  rw [SimpleGraph.augDeg_def, ← SimpleGraph.card_neighborFinset_eq_degree,
    show (⊤ : SimpleGraph (Fin 2)).neighborFinset v = Finset.univ.erase v from by
      ext w; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

private theorem top_fin2_augConstEigenvector [DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj] :
    (⊤ : SimpleGraph (Fin 2)).augConstEigenvector =
      WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  have hsum : ∑ w : Fin 2, ((⊤ : SimpleGraph (Fin 2)).augDeg w : ℝ) = 4 := by
    rw [Fin.sum_univ_two, top_fin2_augDeg 0, top_fin2_augDeg 1]; norm_num
  ext v
  rw [SimpleGraph.augConstEigenvector_apply, hsum, top_fin2_augDeg v, Nat.cast_ofNat,
    show Real.sqrt 2 / Real.sqrt 4 = 1 / Real.sqrt 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        div_eq_div_iff (by norm_num) (by positivity), one_mul, mul_comm,
        Real.mul_self_sqrt (by norm_num)]]
  fin_cases v <;> rfl

private theorem top_fin2_z_props :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    projVecMPerp K₂ z ≠ 0 ∧ normalizedSmoothness K₂ z = 0 := by
  intro K₂ z
  have hs0 : normalizedSmoothness K₂ z = 0 := by
    rw [normalizedSmoothness_of_connected_of_ne_zero K₂ top_fin2_connected
        fun h0 ↦ by simpa [z] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0,
      show ⟪K₂.augConstEigenvector, z⟫_ℝ = 0 by
        rw [EuclideanSpace.inner_eq_star_dotProduct, top_fin2_augConstEigenvector]
        simp [star_trivial, dotProduct, Fin.sum_univ_two, z],
      abs_zero, zero_div]
  exact ⟨fun hp ↦ by linarith [(normalizedSmoothness_eq_one_iff K₂ z).mpr hp], hs0⟩

/-- Standing-hypothesis non-vacuity witness: `K_2` on `Fin 2`, `z = (1, -1)`, and `a = 1 / 2`
jointly satisfy connectivity, `projVecMPerp K_2 z ≠ 0`, `0 < a < 1`, `s(z) = 0`, and
`augConstEigenvector = (1/√2, 1/√2)`. -/
theorem standing_hypotheses_nonempty :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      projVecMPerp (⊤ : SimpleGraph (Fin 2)) (WithLp.toLp 2 ![1, -1]) ≠ 0 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      normalizedSmoothness (⊤ : SimpleGraph (Fin 2)) (WithLp.toLp 2 ![1, -1]) = 0 ∧
      (⊤ : SimpleGraph (Fin 2)).augConstEigenvector =
        WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] :=
  ⟨top_fin2_connected, top_fin2_z_props.1, by norm_num, by norm_num, top_fin2_z_props.2,
    top_fin2_augConstEigenvector⟩

end SharedAndWitnesses

/-! ### 1. Erratum 1: `cor:smoothness effective control` -/

section Erratum1

private theorem top_fin2_reluMinSmoothness :
    reluMinSmoothness (⊤ : SimpleGraph (Fin 2)) (WithLp.toLp 2 ![1, -1]) =
      1 / Real.sqrt 2 := by
  let K₂ : SimpleGraph (Fin 2) := ⊤
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hws0 : weightedSignal K₂ z 0 = 1 / Real.sqrt 2 := by
    rw [weightedSignal_apply, top_fin2_augDeg 0]; simp [z]
  have hws1 : weightedSignal K₂ z 1 = -1 / Real.sqrt 2 := by
    rw [weightedSignal_apply, top_fin2_augDeg 1]; simp [z]
  have hws_lt : weightedSignal K₂ z 1 < weightedSignal K₂ z 0 := by
    rw [hws0, hws1]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hmax : maxWeightedSignal K₂ z = 1 / Real.sqrt 2 := by
    rw [maxWeightedSignal_def]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by
        fin_cases v <;> [exact hws0.le; exact hws_lt.le.trans_eq hws0])
      (hws0 ▸ Finset.le_sup' (weightedSignal K₂ z) (Finset.mem_univ 0))
  have hsum : ∑ v : Fin 2, (K₂.augDeg v : ℝ) = 4 := by
    rw [Fin.sum_univ_two, top_fin2_augDeg 0, top_fin2_augDeg 1]; norm_num
  rw [reluMinSmoothness_def]; dsimp only
  rw [Finset.sum_filter, Fin.sum_univ_two,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hws0.trans hmax.symm) h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (hws_lt.trans_eq (hws0.trans hmax.symm)).ne),
    add_zero, top_fin2_augDeg 0, hsum, Nat.cast_ofNat,
    show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Disproof of the ReLU case of `cor:smoothness effective control`: on `K_2` with `z = (1, -1)`,
`s(z) = 0` while `s(ReLU(z(α))) ≥ 1 / √2 > 0` for all `α`, so neither `< s(z)` nor `= s(z)` is
ever achieved. -/
theorem disproof_cor_effective_control_relu :
    ¬ (∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj], G.Connected →
      ∀ (z : EuclideanSpace ℝ (Fin 2)), projVecMPerp G z ≠ 0 →
        (∃ α, normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) <
            normalizedSmoothness G z) ∧
          (∃ α, normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) =
            normalizedSmoothness G z) ∧
          (∃ α, normalizedSmoothness G z <
            normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)))) := by
  intro h
  obtain ⟨⟨α, hlt⟩, _, _⟩ := h ⊤ top_fin2_connected (WithLp.toLp 2 ![1, -1]) top_fin2_z_props.1
  have hmin := reluMinSmoothness_le_normalizedSmoothness_actVec_relu top_fin2_connected
    (WithLp.toLp 2 ![1, -1]) α
  rw [top_fin2_reluMinSmoothness] at hmin; rw [top_fin2_z_props.2] at hlt
  linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

/-- Disproof of the Leaky ReLU strict-decrease claim in `cor:smoothness effective control`:
on `K_2` with `z = (1, -1)`, `s(z) = 0 ≤ s(σ_a(z(α)))` for every `a ∈ (0, 1)` and `α ∈ ℝ`. -/
theorem disproof_cor_effective_control_leakyRelu :
    ¬ (∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj], G.Connected →
      ∀ (z : EuclideanSpace ℝ (Fin 2)), projVecMPerp G z ≠ 0 →
        ∀ (a : ℝ), 0 < a → a < 1 →
          ∃ α, normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)) <
            normalizedSmoothness G z) := by
  intro h
  obtain ⟨α, hlt⟩ := h ⊤ top_fin2_connected (WithLp.toLp 2 ![1, -1]) top_fin2_z_props.1
    (1 / 2) (by norm_num) (by norm_num)
  rw [top_fin2_z_props.2] at hlt
  linarith [normalizedSmoothness_nonneg (⊤ : SimpleGraph (Fin 2))
    (actVec (Real.leakyRelu (1 / 2)) (shiftedVec ⊤ (WithLp.toLp 2 ![1, -1]) α))]

/-- Unnormalized contraction part of `cor:smoothness effective control` (unconditional). -/
theorem cor_effective_control_part1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : EuclideanSpace ℝ V) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (α : ℝ) :
    ‖projVecMPerp G (actVec Real.relu (shiftedVec G z α))‖ ≤ ‖projVecMPerp G z‖ ∧
      ‖projVecMPerp G (actVec (Real.leakyRelu a) (shiftedVec G z α))‖ ≤ ‖projVecMPerp G z‖ :=
  ⟨shiftedVec_projVecMPerp G hconn z α ▸ norm_projVecMPerp_actVec_relu_le G (shiftedVec G z α),
    shiftedVec_projVecMPerp G hconn z α ▸
      (norm_projVecMPerp_actVec_leakyRelu_bounds G ha0 ha1 (shiftedVec G z α)).2⟩

/-- Sharp characterization for ReLU in `cor:smoothness effective control`: `< s(z)` holds iff
`reluMinSmoothness G z < s(z)`, `= s(z)` holds iff `reluMinSmoothness G z ≤ s(z)`, and `> s(z)`
holds unconditionally. -/
theorem cor_effective_control_relu_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) :
    ((∃ α, normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) <
        normalizedSmoothness G z) ↔
      reluMinSmoothness G z < normalizedSmoothness G z) ∧
    ((∃ α, normalizedSmoothness G (actVec Real.relu (shiftedVec G z α)) =
        normalizedSmoothness G z) ↔
      reluMinSmoothness G z ≤ normalizedSmoothness G z) ∧
    (∃ α, normalizedSmoothness G z <
        normalizedSmoothness G (actVec Real.relu (shiftedVec G z α))) := by
  obtain ⟨hleast, hgreatest, _, _, hrange⟩ := prop_smoothness_control_relu hconn hz
  have hs_lt_one : normalizedSmoothness G z < 1 :=
    lt_of_le_of_ne (normalizedSmoothness_le_one G z)
      fun heq ↦ hz ((normalizedSmoothness_eq_one_iff G z).mp heq)
  refine ⟨⟨fun ⟨α, hα⟩ ↦
      (reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z α).trans_lt hα,
      fun hlt ↦ let ⟨α, hα⟩ := hleast.1; ⟨α, lt_of_eq_of_lt hα hlt⟩⟩,
    ⟨fun ⟨α, hα⟩ ↦ hα ▸ reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z α,
      fun hle ↦ by rw [← Set.mem_range, hrange]; exact ⟨hle, normalizedSmoothness_le_one G z⟩⟩,
    let ⟨α, hα⟩ := hgreatest.1; ⟨α, lt_of_lt_of_eq hs_lt_one hα.symm⟩⟩

/-- Sharp characterization for Leaky ReLU (`0 < a < 1`) in `cor:smoothness effective control`:
`< s(z)` holds iff `0 < s(z)`, while `= s(z)` and `> s(z)` hold unconditionally. -/
theorem cor_effective_control_leakyRelu_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((∃ α, normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)) <
        normalizedSmoothness G z) ↔
      0 < normalizedSmoothness G z) ∧
    (∃ α, normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)) =
        normalizedSmoothness G z) ∧
    (∃ α, normalizedSmoothness G z <
        normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α))) := by
  obtain ⟨⟨α₀, h0⟩, _, _, hrange⟩ := prop_smoothness_control_leaky_relu G hconn hz ha0 ha1
  have hs_lt_one : normalizedSmoothness G z < 1 :=
    lt_of_le_of_ne (normalizedSmoothness_le_one G z)
      fun heq ↦ hz ((normalizedSmoothness_eq_one_iff G z).mp heq)
  have hmem : (normalizedSmoothness G z + 1) / 2 ∈
      Set.range fun α ↦ normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z α)) :=
    hrange ▸ ⟨by linarith [normalizedSmoothness_nonneg G z], by linarith⟩
  obtain ⟨α₁, hα₁⟩ := hmem
  exact ⟨⟨fun ⟨α, hα⟩ ↦ (normalizedSmoothness_nonneg G _).trans_lt hα,
      fun hpos ↦ ⟨α₀, h0 ▸ hpos⟩⟩,
    by rw [← Set.mem_range, hrange]; exact ⟨normalizedSmoothness_nonneg G z, hs_lt_one⟩,
    ⟨α₁, by linarith⟩⟩

end Erratum1

/-! ### 2. Erratum 2: ELU / SELU Smoothness Range and `P_3` Counterexample -/

section Erratum2

/-- Scaled exponential linear unit `selu a c x = c * Real.elu a x` (paper footnote 3). -/
noncomputable def selu (a c x : ℝ) : ℝ :=
  c * Real.elu a x

/-- Definitional expansion of `selu`. -/
theorem selu_def (a c x : ℝ) : selu a c x = c * Real.elu a x := by rfl

/-- Equivalence of `Real.elu` with the paper's `max x 0 + min 0 (a * (exp x - 1))` formula. -/
theorem elu_eq_max_add_min {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.elu a x = max x 0 + min 0 (a * (Real.exp x - 1)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.elu_of_nonneg hx, max_eq_left hx,
      min_eq_left (mul_nonneg ha.le (sub_nonneg.mpr (Real.one_le_exp hx))), add_zero]
  · have hexp : a * (Real.exp x - 1) < 0 :=
      mul_neg_of_pos_of_neg ha (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx))
    rw [Real.elu_of_neg hx, max_eq_right hx.le, min_eq_right hexp.le, zero_add]

/-- Equivalence of `selu` with `c * (max x 0 + min 0 (a * (exp x - 1)))` from footnote 3. -/
theorem selu_eq_mul_max_add_min {a : ℝ} (ha : 0 < a) (c x : ℝ) :
    selu a c x = c * (max x 0 + min 0 (a * (Real.exp x - 1))) := by
  rw [selu_def, elu_eq_max_add_min ha]

private theorem continuous_elu {a : ℝ} (ha : 0 < a) : Continuous (Real.elu a) := by
  rw [show Real.elu a = fun x ↦ max x 0 + min 0 (a * (Real.exp x - 1)) from
    funext (elu_eq_max_add_min ha)]
  exact (continuous_id.max continuous_const).add
    (continuous_const.min (continuous_const.mul ((Real.continuous_exp).sub continuous_const)))

private theorem strictMono_elu {a : ℝ} (ha : 0 < a) : StrictMono (Real.elu a) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.elu_of_nonneg hx, Real.elu_of_nonneg (hx.trans hxy.le)]; exact hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [Real.elu_of_neg hx, Real.elu_of_nonneg hy]
      exact (mul_neg_of_pos_of_neg ha (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx))).trans_le hy
    · rw [Real.elu_of_neg hx, Real.elu_of_neg hy]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr hxy) 1) ha

/-- The 3-vertex path graph `P_3` with edges `0 ~ 1` and `1 ~ 2`. -/
def path3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Definitional expansion of `path3`. -/
theorem path3_def :
    path3 = SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by rfl

/-- Explicit adjacency characterization of `path3`. -/
theorem path3_adj (i j : Fin 3) :
    path3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  rw [path3_def, SimpleGraph.fromRel_adj]; fin_cases i <;> fin_cases j <;> decide

/-- Decidable adjacency for `path3`. -/
instance instDecidableRelPath3Adj : DecidableRel path3.Adj :=
  fun i j ↦ decidable_of_iff _ (path3_adj i j).symm

/-- `path3` is connected. -/
theorem path3_connected : path3.Connected := by
  have h01 : path3.Adj 0 1 := (path3_adj 0 1).mpr (by simp)
  have h12 : path3.Adj 1 2 := (path3_adj 1 2).mpr (by simp)
  exact ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact .refl _ | exact h01.reachable | exact h12.reachable
      | exact h01.reachable.symm | exact h12.reachable.symm
      | exact h01.reachable.trans h12.reachable | exact (h01.reachable.trans h12.reachable).symm⟩

/-- Augmented degrees of `path3` are `(2, 3, 2)` with total augmented degree `7`. -/
theorem path3_augDeg :
    path3.augDeg 0 = 2 ∧ path3.augDeg 1 = 3 ∧ path3.augDeg 2 = 2 ∧
      ∑ v : Fin 3, (path3.augDeg v : ℝ) = 7 := by
  have hnb : ∀ (v : Fin 3) (s : Finset (Fin 3)),
      (∀ w, path3.Adj v w ↔ w ∈ s) → path3.augDeg v = s.card + 1 := fun v s hw ↦ by
    rw [SimpleGraph.augDeg_def, ← SimpleGraph.card_neighborFinset_eq_degree,
      show path3.neighborFinset v = s from by ext w; simp [SimpleGraph.mem_neighborFinset, hw]]
  have hd0 := hnb 0 {1} (fun w ↦ by fin_cases w <;> simp [path3_adj])
  have hd1 := hnb 1 {0, 2} (fun w ↦ by fin_cases w <;> simp [path3_adj])
  have hd2 := hnb 2 {1} (fun w ↦ by fin_cases w <;> simp [path3_adj])
  exact ⟨hd0, hd1, hd2, by rw [Fin.sum_univ_three, hd0, hd1, hd2]; norm_num⟩

private theorem path3_counterexample_signal :
    let z : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun v ↦ Real.log (1 - path3.augConstEigenvector v / 2)
    projVecMPerp path3 z ≠ 0 ∧
      normalizedSmoothness path3 (actVec (Real.elu 1) (shiftedVec path3 z 0)) = 1 := by
  let e := path3.augConstEigenvector
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun v ↦ Real.log (1 - e v / 2)
  have he_pos : ∀ v : Fin 3, 0 < e v := fun v ↦ path3.augConstEigenvector_pos v
  have harg_pos : ∀ v : Fin 3, 0 < 1 - e v / 2 := fun v ↦ by
    have he_lt : e v < 1 := by
      rw [SimpleGraph.augConstEigenvector_apply, path3_augDeg.2.2.2]
      refine (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) ?_)
      fin_cases v <;> simp [path3_augDeg.1, path3_augDeg.2.1, path3_augDeg.2.2.1] <;> norm_num
    linarith
  have hz_neg : ∀ v : Fin 3, z v < 0 := fun v ↦ Real.log_neg (harg_pos v) (by linarith [he_pos v])
  have hexp_z : ∀ v : Fin 3, Real.exp (z v) = 1 - e v / 2 := fun v ↦ Real.exp_log (harg_pos v)
  have hperp : projVecMPerp path3 z ≠ 0 := by
    intro hp
    have hz_mem : z = ⟪e, z⟫_ℝ • e := by
      rw [projVecMPerp_def, sub_eq_zero, projVecM_eq_of_connected path3_connected] at hp; exact hp
    have hzc : ∀ i : Fin 3, z i = ⟪e, z⟫_ℝ * e i := fun i ↦ by
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) hz_mem
    have he01 : e 0 < e 1 := by
      simp only [e, SimpleGraph.augConstEigenvector_apply, path3_augDeg.1, path3_augDeg.2.1,
        path3_augDeg.2.2.2]
      exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
        (by positivity)
    let r : ℝ := e 0 / e 1
    have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (z 1))
      (hz_neg 1).ne.symm (sub_pos.mpr ((div_lt_one (he_pos 1)).mpr he01))
      (div_pos (he_pos 0) (he_pos 1)) (by ring)
    rw [show (1 - r) • (0 : ℝ) + r • z 1 = z 0 by
        simp only [smul_eq_mul, mul_zero, zero_add, hzc 0, hzc 1, r]; field_simp [(he_pos 1).ne'],
      show (1 - r) • Real.exp 0 + r • Real.exp (z 1) = Real.exp (z 0) by
        simp only [smul_eq_mul, Real.exp_zero, mul_one, hexp_z 0, hexp_z 1, r]
        field_simp [(he_pos 1).ne']; ring] at hconv
    exact lt_irrefl _ hconv
  have hact : actVec (Real.elu 1) (shiftedVec path3 z 0) = (-1 / 2 : ℝ) • e := by
    ext v
    rw [actVec_apply, show shiftedVec path3 z 0 v = z v by simp [shiftedVec_apply],
      Real.elu_of_neg (hz_neg v), hexp_z v]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hs1 : normalizedSmoothness path3 (actVec (Real.elu 1) (shiftedVec path3 z 0)) = 1 := by
    rw [hact, normalizedSmoothness_smul path3 (by norm_num), normalizedSmoothness_eq_one_iff,
      projVecMPerp_def, projVecM_def, Submodule.starProjection_eq_self_iff.mpr
        (path3_connected.augNormAdjEigenspace_eq_span.symm ▸ Submodule.subset_span rfl),
      sub_self]
  exact ⟨hperp, hs1⟩

/-- Disproof of the ELU range `[0, 1)` claim on `path3`. -/
theorem disproof_elu_range_eq_Ico :
    ¬ (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj], G.Connected →
      ∀ (z : EuclideanSpace ℝ (Fin 3)), projVecMPerp G z ≠ 0 → ∀ (a : ℝ), 0 < a →
        Set.range (fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α))) =
          Set.Ico 0 1) := by
  intro h
  have hrange := h path3 path3_connected
    (WithLp.toLp 2 fun v ↦ Real.log (1 - path3.augConstEigenvector v / 2))
    path3_counterexample_signal.1 1 one_pos
  exact absurd (hrange ▸ ⟨0, path3_counterexample_signal.2⟩ : (1 : ℝ) ∈ Set.Ico 0 1).2
    (by norm_num)

/-- Disproof of the SELU range `[0, 1)` claim on `path3` (`a = 1, c = 2`). -/
theorem disproof_selu_range_eq_Ico :
    ¬ (∀ (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj], G.Connected →
      ∀ (z : EuclideanSpace ℝ (Fin 3)), projVecMPerp G z ≠ 0 → ∀ (a c : ℝ), 0 < a → 0 < c →
        Set.range (fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α))) =
          Set.Ico 0 1) := by
  intro h
  let z : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun v ↦ Real.log (1 - path3.augConstEigenvector v / 2)
  have hrange := h path3 path3_connected z path3_counterexample_signal.1 1 2 one_pos (by norm_num)
  have hs1 : normalizedSmoothness path3 (actVec (selu 1 2) (shiftedVec path3 z 0)) = 1 := by
    rw [show actVec (selu 1 2) (shiftedVec path3 z 0) =
        (2 : ℝ) • actVec (Real.elu 1) (shiftedVec path3 z 0) by ext v; simp [selu_def],
      normalizedSmoothness_smul path3 (by norm_num)]
    exact path3_counterexample_signal.2
  exact absurd (hrange ▸ ⟨0, hs1⟩ : (1 : ℝ) ∈ Set.Ico 0 1).2 (by norm_num)

end Erratum2

/-! ### 3. General Continuous Activation Repair and Erratum 3 (`deadzoneAct`) -/

section Erratum3AndRepairs

private theorem projVecMPerp_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : EuclideanSpace ℝ V) :
    projVecMPerp G y = 0 ↔ y ∈ G.augNormAdjEigenspace := by
  rw [projVecMPerp_def, projVecM_def, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

private theorem le_normalizedSmoothness_shiftedVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {t α : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdist : Real.sqrt (t ^ 2 / (1 - t ^ 2)) * ‖projVecMPerp G z‖ ≤
      |⟪G.augConstEigenvector, z⟫_ℝ - α|) :
    t ≤ normalizedSmoothness G (shiftedVec G z α) := by
  let p := ‖projVecMPerp G z‖; let d := ⟪G.augConstEigenvector, z⟫_ℝ - α
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hsq_le := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hdist 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg t) h1mt.le), sq_abs] at hsq_le
  have hden_pos : 0 < p ^ 2 + d ^ 2 := by positivity [norm_pos_iff.mpr hz]
  have hmul_le : t ^ 2 * p ^ 2 ≤ (1 - t ^ 2) * d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq_le h1mt.le,
      show (1 - t ^ 2) * (t ^ 2 / (1 - t ^ 2) * p ^ 2) = t ^ 2 * p ^ 2 by field_simp [h1mt.ne']]
  have ht_sq : t ^ 2 ≤ normalizedSmoothness G (shiftedVec G z α) ^ 2 := by
    rw [normalizedSmoothness_shiftedVec_eq G hconn hz α, div_pow, sq_abs,
      Real.sq_sqrt hden_pos.le, le_div_iff₀ hden_pos]; linarith
  exact (pow_le_pow_iff_left₀ ht0 (normalizedSmoothness_nonneg G _) two_ne_zero).mp ht_sq

private theorem actVec_shiftedVec_not_mem_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ u v : V, G.augDeg u = G.augDeg v) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) {f : ℝ → ℝ} (hf : Function.Injective f) (α : ℝ) :
    actVec f (shiftedVec G z α) ∉ G.augNormAdjEigenspace := by
  let _ : Nonempty V := hconn.nonempty
  intro hmem
  rw [hconn.augNormAdjEigenspace_eq_span, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have he_const : ∀ u v : V, G.augConstEigenvector u = G.augConstEigenvector v := fun u v ↦ by
    simp only [SimpleGraph.augConstEigenvector_apply, hreg u v]
  have hz_const : ∀ u v : V, z u = z v := fun u v ↦ by
    have h := hf (by
      have hu := congrArg (fun w : EuclideanSpace ℝ V ↦ w u) hc.symm
      have hv := congrArg (fun w : EuclideanSpace ℝ V ↦ w v) hc.symm
      simp only [actVec_apply, PiLp.smul_apply, smul_eq_mul] at hu hv
      rw [hu, hv, he_const u v] : f (shiftedVec G z α u) = f (shiftedVec G z α v))
    rw [shiftedVec_apply, shiftedVec_apply, he_const u v] at h; linarith
  obtain ⟨v₀⟩ := hconn.nonempty
  have hz_span : z = (z v₀ / G.augConstEigenvector v₀) • G.augConstEigenvector := by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [he_const v v₀, div_mul_cancel₀ _ (G.augConstEigenvector_pos v₀).ne', hz_const v v₀]
  exact hz ((projVecMPerp_eq_zero_iff G _).mpr <| hconn.augNormAdjEigenspace_eq_span ▸
    hz_span ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private theorem exists_eq_of_le_of_le {f : ℝ → ℝ} (hf : Continuous f) {a b y : ℝ}
    (ha : f a ≤ y) (hb : y ≤ f b) : ∃ x, f x = y := by
  rcases le_or_gt a b with h | h
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hf.continuousOn ⟨ha, hb⟩; exact ⟨x, hx⟩
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' h.le hf.continuousOn ⟨ha, hb⟩; exact ⟨x, hx⟩

/-- Sharp repair for the General Activation Remark (`main.tex:2041-2049`): assuming continuity,
Conditions 1 and 2, and the non-vanishing condition `∀ x, f x = 0 → x = 0`, normalized smoothness
attains minimum `0`, has supremum `1`, covers `[0, 1)`, and equals `[0, 1)` whenever `f(z(α))`
avoids `G.augNormAdjEigenspace`. -/
theorem remark_general_activation_repair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (h1 : ((∀ᶠ x in Filter.atTop, 0 < f x) ∧ (∀ᶠ x in Filter.atBot, f x < 0)) ∨
      ((∀ᶠ x in Filter.atTop, f x < 0) ∧ (∀ᶠ x in Filter.atBot, 0 < f x)))
    (h2 : ∃ c ≠ 0,
      (∀ᶠ x in Filter.atTop, f x = c * x) ∨ (∀ᶠ x in Filter.atBot, f x = c * x))
    (hzero : ∀ x, f x = 0 → x = 0) :
    (∃ α₀, normalizedSmoothness G (actVec f (shiftedVec G z α₀)) = 0) ∧
      IsLeast (Set.range fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) 0 ∧
      sSup (Set.range fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) = 1 ∧
      Set.Ico (0 : ℝ) 1 ⊆
        Set.range (fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) ∧
      Set.range (fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) ⊆ Set.Icc 0 1 ∧
      ((∀ α, actVec f (shiftedVec G z α) ∉ G.augNormAdjEigenspace) →
        Set.range (fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) =
          Set.Ico 0 1) := by
  have hneV : Nonempty V := hconn.nonempty
  have hne_act : ∀ α, actVec f (shiftedVec G z α) ≠ 0 := fun α h0 ↦
    shiftedVec_ne_zero_of_projVecMPerp_ne_zero G hconn hz α <| by
      ext v
      exact hzero _ (by simpa [actVec_apply] using congrArg (fun w : EuclideanSpace ℝ V ↦ w v) h0)
  let h : ℝ → EuclideanSpace ℝ V := fun α ↦ actVec f (shiftedVec G z α)
  let p : ℝ → ℝ := fun α ↦ ⟪G.augConstEigenvector, h α⟫_ℝ
  let g : ℝ → ℝ := fun α ↦ normalizedSmoothness G (h α)
  have hh_cont : Continuous h := by
    rw [show h = WithLp.toLp 2 ∘ fun (α : ℝ) (v : V) ↦ f (shiftedVec G z α v) from
      funext fun α ↦ actVec_def f _]
    exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun v ↦ hf_cont.comp (by
      simp_rw [shiftedVec_apply]; exact continuous_const.sub (continuous_id.mul continuous_const))
  have hp_cont : Continuous p := continuous_const.inner hh_cont
  have hg_eq : ∀ α, g α = |p α| / ‖h α‖ := fun α ↦
    normalizedSmoothness_of_connected_of_ne_zero G hconn (hne_act α)
  have hg_cont : Continuous g := by
    rw [show g = fun α ↦ |p α| / ‖h α‖ from funext hg_eq]
    exact (continuous_abs.comp hp_cont).div hh_cont.norm fun α ↦ norm_ne_zero_iff.mpr (hne_act α)
  have hall_ge : ∀ M : ℝ, ∃ α_lo : ℝ, ∀ α ≤ α_lo, ∀ v : V, M ≤ shiftedVec G z α v := fun M ↦
    ⟨Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (z v - M) / G.augConstEigenvector v),
      fun α hα v ↦ by
        rw [shiftedVec_apply]
        linarith [(le_div_iff₀ (G.augConstEigenvector_pos v)).mp
          (hα.trans (Finset.inf'_le _ (Finset.mem_univ v)))]⟩
  have hall_le : ∀ M : ℝ, ∃ α_hi : ℝ, ∀ α, α_hi ≤ α → ∀ v : V, shiftedVec G z α v ≤ M := fun M ↦
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (z v - M) / G.augConstEigenvector v),
      fun α hα v ↦ by
        rw [shiftedVec_apply]
        linarith [(div_le_iff₀ (G.augConstEigenvector_pos v)).mp
          ((Finset.le_sup' _ (Finset.mem_univ v)).trans hα)]⟩
  have hp_sum : ∀ α, p α = ∑ v : V, G.augConstEigenvector v * h α v := fun α ↦ by
    simp only [p, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  have hp_pos_of : ∀ {α : ℝ}, (∀ v : V, 0 < h α v) → 0 < p α := fun hv ↦ hp_sum _ ▸
    Finset.sum_pos (fun v _ ↦ mul_pos (G.augConstEigenvector_pos v) (hv v)) Finset.univ_nonempty
  have hp_neg_of : ∀ {α : ℝ}, (∀ v : V, h α v < 0) → p α < 0 := fun hv ↦ hp_sum _ ▸
    Finset.sum_neg (fun v _ ↦ mul_neg_of_pos_of_neg (G.augConstEigenvector_pos v) (hv v))
      Finset.univ_nonempty
  have hivt0 : ∀ {a b : ℝ}, p a ≤ 0 → 0 ≤ p b → ∃ α₀, g α₀ = 0 := fun ha hb ↦
    let ⟨α₀, hp0⟩ := exists_eq_of_le_of_le hp_cont ha hb
    ⟨α₀, by rw [hg_eq, hp0, abs_zero, zero_div]⟩
  obtain ⟨α₀, hgα₀⟩ : ∃ α₀, g α₀ = 0 := by
    rcases h1 with ⟨htop, hbot⟩ | ⟨htop, hbot⟩
    all_goals
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp htop
      obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp hbot
      obtain ⟨α₁, hα₁⟩ := hall_ge M₁; obtain ⟨α₂, hα₂⟩ := hall_le M₂
    · exact hivt0 (hp_neg_of fun v ↦ (actVec_apply f _ v).symm ▸ hM₂ _ (hα₂ α₂ le_rfl v)).le
        (hp_pos_of fun v ↦ (actVec_apply f _ v).symm ▸ hM₁ _ (hα₁ α₁ le_rfl v)).le
    · exact hivt0 (hp_neg_of fun v ↦ (actVec_apply f _ v).symm ▸ hM₁ _ (hα₁ α₁ le_rfl v)).le
        (hp_pos_of fun v ↦ (actVec_apply f _ v).symm ▸ hM₂ _ (hα₂ α₂ le_rfl v)).le
  have hIco_sub : Set.Ico (0 : ℝ) 1 ⊆ Set.range g := by
    rintro t ⟨ht0, ht1⟩
    let r : ℝ := Real.sqrt (t ^ 2 / (1 - t ^ 2)) * ‖projVecMPerp G z‖
    have hstep : ∀ {c : ℝ}, c ≠ 0 → ∀ α_hi, h α_hi = c • shiftedVec G z α_hi →
        r ≤ |⟪G.augConstEigenvector, z⟫_ℝ - α_hi| → ∃ α, g α = t := fun {c} hc α_hi hact hd ↦
      exists_eq_of_le_of_le hg_cont (hgα₀.symm ▸ ht0) <| by
        rw [show g α_hi = normalizedSmoothness G (shiftedVec G z α_hi) by
          simp only [g, hact, normalizedSmoothness_smul G hc]]
        exact le_normalizedSmoothness_shiftedVec_of_le hconn hz ht0 ht1 hd
    obtain ⟨c, hc_ne, htop | hbot⟩ := h2
    · obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp htop
      obtain ⟨α_tail, htail⟩ := hall_ge X₀
      let α_hi := min α_tail (⟪G.augConstEigenvector, z⟫_ℝ - r)
      exact hstep hc_ne α_hi (by
        ext v; rw [actVec_apply, PiLp.smul_apply, smul_eq_mul]
        exact hX₀ _ (htail α_hi (min_le_left _ _) v))
        (le_trans (by linarith [min_le_right α_tail (⟪G.augConstEigenvector, z⟫_ℝ - r)])
          (le_abs_self _))
    · obtain ⟨X₀, hX₀⟩ := Filter.eventually_atBot.mp hbot
      obtain ⟨α_tail, htail⟩ := hall_le X₀
      let α_hi := max α_tail (⟪G.augConstEigenvector, z⟫_ℝ + r)
      exact hstep hc_ne α_hi (by
        ext v; rw [actVec_apply, PiLp.smul_apply, smul_eq_mul]
        exact hX₀ _ (htail α_hi (le_max_left _ _) v))
        (by
          rw [abs_sub_comm]
          exact le_trans (by linarith [le_max_right α_tail (⟪G.augConstEigenvector, z⟫_ℝ + r)])
            (le_abs_self _))
  have hsub_Icc : Set.range g ⊆ Set.Icc 0 1 :=
    fun _ ⟨_, hα⟩ ↦ hα ▸ ⟨normalizedSmoothness_nonneg G _, normalizedSmoothness_le_one G _⟩
  have hsup : sSup (Set.range g) = 1 :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, ⟨α₀, hgα₀⟩⟩ (fun _ hy ↦ (hsub_Icc hy).2)
      fun w hw ↦ (lt_or_ge w 0).elim (fun hw0 ↦ ⟨0, ⟨α₀, hgα₀⟩, hw0⟩)
        fun _ ↦ ⟨(w + 1) / 2, hIco_sub ⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨⟨α₀, hgα₀⟩, ⟨⟨α₀, hgα₀⟩, by rintro y ⟨α, rfl⟩; exact normalizedSmoothness_nonneg G _⟩,
    hsup, hIco_sub, hsub_Icc, fun hnotmem ↦ Set.Subset.antisymm ?_ hIco_sub⟩
  rintro y ⟨α, rfl⟩
  exact ⟨normalizedSmoothness_nonneg G _,
    lt_of_le_of_ne (normalizedSmoothness_le_one G _) fun h1 ↦
      hnotmem α ((projVecMPerp_eq_zero_iff G _).mp ((normalizedSmoothness_eq_one_iff G _).mp h1))⟩

/-- Sharp ELU smoothness control repair (`0 < a`): minimum `0`, supremum `1`, and
`[0, 1) ⊆ range ⊆ [0, 1]`. -/
theorem elu_smoothness_control_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha : 0 < a) :
    IsLeast (Set.range fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α)))
        0 ∧
      sSup (Set.range fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α))) =
        1 ∧
      Set.Ico (0 : ℝ) 1 ⊆
        Set.range (fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α))) ∧
      Set.range (fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α))) ⊆
        Set.Icc 0 1 := by
  have hrep := remark_general_activation_repair hconn hz (continuous_elu ha)
    (Or.inl ⟨Filter.eventually_atTop.mpr
        ⟨1, fun x hx ↦ by rw [Real.elu_of_nonneg (by linarith)]; linarith⟩,
      Filter.eventually_atBot.mpr ⟨-1, fun x hx ↦ by
        rw [Real.elu_of_neg (by linarith)]
        exact mul_neg_of_pos_of_neg ha (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by linarith)))⟩⟩)
    ⟨1, one_ne_zero, Or.inl (Filter.eventually_atTop.mpr
      ⟨0, fun x hx ↦ by rw [Real.elu_of_nonneg hx, one_mul]⟩)⟩
    fun x hx ↦ (le_or_gt 0 x).elim (fun h ↦ by simpa [Real.elu_of_nonneg h] using hx) fun h ↦ by
      rw [Real.elu_of_neg h, mul_eq_zero] at hx
      linarith [Real.exp_lt_one_iff.mpr h, hx.resolve_left ha.ne']
  exact ⟨hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1⟩

private theorem normalizedSmoothness_actVec_selu {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : EuclideanSpace ℝ V} {a c : ℝ} (hc : c ≠ 0)
    (α : ℝ) :
    normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α)) =
      normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α)) := by
  rw [show actVec (selu a c) (shiftedVec G z α) = c • actVec (Real.elu a) (shiftedVec G z α) by
      ext v; simp [selu_def],
    normalizedSmoothness_smul G hc]

/-- Sharp SELU smoothness control repair (`0 < a`, `0 < c`), deduced from ELU via scaling
invariance `normalizedSmoothness_smul`. -/
theorem selu_smoothness_control_sharp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {z : EuclideanSpace ℝ V} (hz : projVecMPerp G z ≠ 0) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsLeast (Set.range fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α)))
        0 ∧
      sSup (Set.range fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α))) =
        1 ∧
      Set.Ico (0 : ℝ) 1 ⊆
        Set.range (fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α))) ∧
      Set.range (fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α))) ⊆
        Set.Icc 0 1 := by
  simp_rw [normalizedSmoothness_actVec_selu G hc.ne']
  exact elu_smoothness_control_sharp hconn hz ha

/-- On a connected regular graph (`∀ u v, G.augDeg u = G.augDeg v`), ELU (`a > 0`) achieves
the exact half-open range `[0, 1)`. -/
theorem elu_smoothness_control_eq_Ico_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ u v : V, G.augDeg u = G.augDeg v) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) {a : ℝ} (ha : 0 < a) :
    Set.range (fun α ↦ normalizedSmoothness G (actVec (Real.elu a) (shiftedVec G z α))) =
      Set.Ico 0 1 := by
  refine Set.Subset.antisymm ?_ (elu_smoothness_control_sharp hconn hz ha).2.2.1
  rintro y ⟨α, rfl⟩
  exact ⟨normalizedSmoothness_nonneg G _,
    lt_of_le_of_ne (normalizedSmoothness_le_one G _) fun heq ↦
      actVec_shiftedVec_not_mem_of_regular hconn hreg hz (strictMono_elu ha).injective α
        ((projVecMPerp_eq_zero_iff G _).mp ((normalizedSmoothness_eq_one_iff G _).mp heq))⟩

/-- On a connected regular graph (`∀ u v, G.augDeg u = G.augDeg v`), SELU (`a > 0, c ≠ 0`)
achieves the exact half-open range `[0, 1)`. -/
theorem selu_smoothness_control_eq_Ico_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ u v : V, G.augDeg u = G.augDeg v) {z : EuclideanSpace ℝ V}
    (hz : projVecMPerp G z ≠ 0) {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) :
    Set.range (fun α ↦ normalizedSmoothness G (actVec (selu a c) (shiftedVec G z α))) =
      Set.Ico 0 1 := by
  simp_rw [normalizedSmoothness_actVec_selu G hc]
  exact elu_smoothness_control_eq_Ico_of_regular hconn hreg hz ha

/-- Continuous odd deadzone piecewise linear activation vanishing on `[-1, 1]`, with slope `2` on
`(1, 2)` and `(-2, -1)` and identity on `|x| ≥ 2`. -/
def deadzoneAct (x : ℝ) : ℝ :=
  max 0 (min x (2 * (x - 1))) - max 0 (min (-x) (2 * (-x - 1)))

/-- Definitional expansion of `deadzoneAct`. -/
theorem deadzoneAct_def (x : ℝ) :
    deadzoneAct x = max 0 (min x (2 * (x - 1))) - max 0 (min (-x) (2 * (-x - 1))) := by rfl

private theorem deadzoneAct_eq_of_ge_neg_one {x : ℝ} (hx : -1 ≤ x) :
    deadzoneAct x = max 0 (min x (2 * (x - 1))) := by
  rw [deadzoneAct_def, show max 0 (min (-x) (2 * (-x - 1))) = 0 from
    max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero]

private theorem deadzoneAct_eq_of_le_one {x : ℝ} (hx : x ≤ 1) :
    deadzoneAct x = -max 0 (min (-x) (2 * (-x - 1))) := by
  rw [deadzoneAct_def, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_sub]

/-- Counterexample properties for `deadzoneAct` on `K_2` with `z = (1/2, -1/2)`: it satisfies
continuity and Conditions 1–2 of the General Activation Remark, yet `s(f(z(0))) = 1` and
`1 / √2 ≤ s(f(z(α)))` for every `α : ℝ` (so neither `min = 0` nor `range = [0, 1)` holds). -/
theorem disproof_remark_general_activation :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
    Continuous deadzoneAct ∧
      (∀ x, 1 < x → 0 < deadzoneAct x) ∧
      (∀ x, x < -1 → deadzoneAct x < 0) ∧
      (∀ x, 2 ≤ |x| → deadzoneAct x = 1 * x) ∧
      projVecMPerp K₂ z ≠ 0 ∧
      normalizedSmoothness K₂ (actVec deadzoneAct (shiftedVec K₂ z 0)) = 1 ∧
      (∀ α, 1 / Real.sqrt 2 ≤
        normalizedSmoothness K₂ (actVec deadzoneAct (shiftedVec K₂ z α))) := by
  intro K₂ z
  have hcont : Continuous deadzoneAct := by
    rw [show deadzoneAct = _ from funext deadzoneAct_def]
    exact (continuous_const.max (continuous_id.min
      (continuous_const.mul (continuous_id.sub continuous_const)))).sub
      (continuous_const.max (continuous_id.neg.min
        (continuous_const.mul (continuous_id.neg.sub continuous_const))))
  have hc1_pos : ∀ x, 1 < x → 0 < deadzoneAct x := fun x hx ↦ by
    rw [deadzoneAct_eq_of_ge_neg_one (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
  have hc1_neg : ∀ x, x < -1 → deadzoneAct x < 0 := fun x hx ↦ by
    rw [deadzoneAct_eq_of_le_one (by linarith)]
    exact neg_lt_zero.mpr (lt_max_of_lt_right (lt_min (by linarith) (by linarith)))
  have hc2 : ∀ x, 2 ≤ |x| → deadzoneAct x = 1 * x := fun x hx ↦ by
    rw [one_mul]; rcases abs_cases x with ⟨hax, _⟩ | ⟨hax, _⟩ <;> rw [hax] at hx
    · rw [deadzoneAct_eq_of_ge_neg_one (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
    · rw [deadzoneAct_eq_of_le_one (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith), neg_neg]
  have hge : ∀ {x : ℝ}, -1 ≤ x → 0 ≤ deadzoneAct x :=
    fun hx ↦ deadzoneAct_eq_of_ge_neg_one hx ▸ le_max_left _ _
  have hle : ∀ {x : ℝ}, x ≤ 1 → deadzoneAct x ≤ 0 :=
    fun hx ↦ deadzoneAct_eq_of_le_one hx ▸ neg_nonpos.mpr (le_max_left _ _)
  have hperp : projVecMPerp K₂ z ≠ 0 := by
    rw [show z = (1 / 2 : ℝ) • WithLp.toLp 2 ![1, -1] from by
        ext v; fin_cases v <;> [simp [z]; (simp [z]; norm_num)], projVecMPerp_smul]
    exact smul_ne_zero (by norm_num) top_fin2_z_props.1
  have hact0 : actVec deadzoneAct (shiftedVec K₂ z 0) = 0 := by
    ext v; rw [actVec_apply, show shiftedVec K₂ z 0 v = z v by simp [shiftedVec_apply]]
    fin_cases v <;> exact le_antisymm (hle (by simp [z]; norm_num)) (hge (by simp [z]; norm_num))
  have hbound : ∀ α, 1 / Real.sqrt 2 ≤
      normalizedSmoothness K₂ (actVec deadzoneAct (shiftedVec K₂ z α)) := fun α ↦ by
    let w := actVec deadzoneAct (shiftedVec K₂ z α)
    by_cases hw : w = 0
    · change 1 / Real.sqrt 2 ≤ normalizedSmoothness K₂ w
      rw [hw, normalizedSmoothness_zero]
      exact (div_le_one (by positivity)).mpr
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    · set u := shiftedVec K₂ z α 0; set v := shiftedVec K₂ z α 1
      have huv_diff : u - v = 1 := by
        dsimp [u, v]
        rw [shiftedVec_apply, shiftedVec_apply, top_fin2_augConstEigenvector]; simp [z]; ring
      have hprod : 0 ≤ deadzoneAct u * deadzoneAct v := (le_or_gt (-1) v).elim
        (fun hv ↦ mul_nonneg (hge (by linarith)) (hge hv))
        (fun hv ↦ mul_nonneg_of_nonpos_of_nonpos (hle (by linarith)) (hle (by linarith)))
      have hinner : ⟪K₂.augConstEigenvector, w⟫_ℝ =
          (deadzoneAct u + deadzoneAct v) / Real.sqrt 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, top_fin2_augConstEigenvector]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, w, actVec_apply, u, v,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hnorm_sq : ‖w‖ ^ 2 = deadzoneAct u ^ 2 + deadzoneAct v ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [w, actVec_apply, Real.norm_eq_abs, sq_abs, u, v]
      have hhalf_le : (1 / Real.sqrt 2) ^ 2 ≤ normalizedSmoothness K₂ w ^ 2 := by
        have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
        rw [normalizedSmoothness_of_connected_of_ne_zero K₂ top_fin2_connected hw, div_pow,
          div_pow, sq_abs, one_pow, Real.sq_sqrt (by norm_num), hinner, div_pow,
          Real.sq_sqrt (by norm_num), div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hnorm_sq, hprod]
      exact (pow_le_pow_iff_left₀ (by positivity) (normalizedSmoothness_nonneg K₂ w)
        two_ne_zero).mp hhalf_le
  exact ⟨hcont, hc1_pos, hc1_neg, hc2, hperp, by rw [hact0, normalizedSmoothness_zero], hbound⟩

/-- Universal negation form of the General Activation Remark (`main.tex:2041-2049`). -/
theorem not_remark_general_activation :
    ¬ (∀ (f : ℝ → ℝ), Continuous f →
      (((∀ᶠ x in Filter.atTop, 0 < f x) ∧ (∀ᶠ x in Filter.atBot, f x < 0)) ∨
        ((∀ᶠ x in Filter.atTop, f x < 0) ∧ (∀ᶠ x in Filter.atBot, 0 < f x))) →
      (∃ c ≠ 0,
        (∀ᶠ x in Filter.atTop, f x = c * x) ∨ (∀ᶠ x in Filter.atBot, f x = c * x)) →
      ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj], G.Connected →
        ∀ (z : EuclideanSpace ℝ (Fin 2)), projVecMPerp G z ≠ 0 →
          (∃ α₀, normalizedSmoothness G (actVec f (shiftedVec G z α₀)) = 0) ∨
            Set.range (fun α ↦ normalizedSmoothness G (actVec f (shiftedVec G z α))) =
              Set.Ico 0 1) := by
  intro h
  obtain ⟨hcont, hc1p, hc1n, hc2, hperp, hs0, hbound⟩ := disproof_remark_general_activation
  rcases h deadzoneAct hcont
      (Or.inl ⟨Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ hc1p x (by linarith)⟩,
        Filter.eventually_atBot.mpr ⟨-2, fun x hx ↦ hc1n x (by linarith)⟩⟩)
      ⟨1, one_ne_zero, Or.inl (Filter.eventually_atTop.mpr
        ⟨2, fun x hx ↦ hc2 x (by rw [abs_of_nonneg (by linarith)]; exact hx)⟩)⟩
      ⊤ top_fin2_connected (WithLp.toLp 2 ![1 / 2, -1 / 2]) hperp with ⟨α₀, hα₀⟩ | hrange
  · linarith [hbound α₀, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  · exact absurd (hrange ▸ ⟨0, hs0⟩ : (1 : ℝ) ∈ Set.Ico 0 1).2 (by norm_num)

end Erratum3AndRepairs

end Papers.arxiv_2410_14604
