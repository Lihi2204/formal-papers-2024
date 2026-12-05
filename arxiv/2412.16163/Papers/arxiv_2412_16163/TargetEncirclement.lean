/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v1),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.TimeVarying

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Four-Robot Target Encirclement Formation Witness

Concrete non-vacuity and Filippov existence/convergence witness for the time-varying
predefined-time distributed optimization theorem
(`theorem_PT_Algorithm_time_varying_filippov_repaired`) using the four-robot target encirclement
communication topology, cost functions, target trajectory, biases, and algorithm parameters from
Section V-B of Zhang, Guo, and Zhou (`arXiv:2412.16163v1`), proved under standard Lean axioms.

This module instantiates the four-node path graph `P_4` (`path4Matrix`, matching
`figures/graph_B.png`), cost functions, formation offsets, initial positions, and parameters
(`\eta = 1/2`, `p = 3/10`, `T_m = 2`, `c = 3`, `\mu = 44`) from Section V-B to construct an
explicit global Filippov solution satisfying all hypotheses of Theorem 2.

## Source correspondence

* Section V-B (`bare_jrnl_Final_Revised_SGN.tex`, L1171–1179, L1205–1209; `figures/graph_B.png`):
  four-node path communication graph `P_4`, four-robot target encirclement cost functions,
  formation offsets, initial positions, and parameters (`T_m = 2`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

/-! ### Four-Robot Target Encirclement Formation Witness
(`bare_jrnl_Final_Revised_SGN.tex`, L1171–1179, L1205–1209; `P_4` communication graph) -/

section TargetEncirclement
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-- Unweighted adjacency matrix of the four-node path graph `P_4` (`0 ↔ 1 ↔ 2 ↔ 3`) on `Fin 4`. -/
def path4Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Defining formula for `path4Matrix`. -/
theorem path4Matrix_def : path4Matrix =
    Matrix.of (fun i j : Fin 4 ↦
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `path4Matrix`. -/
@[simp] theorem path4Matrix_apply (i j : Fin 4) :
    path4Matrix i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by rfl

/-- `path4Matrix` is an undirected connected zero-diagonal nonnegative weight matrix. -/
theorem isUndirectedConnectedWeight_path4Matrix : IsUndirectedConnectedWeight path4Matrix := by
  rw [isUndirectedConnectedWeight_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp, Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_,
    by ext i j; simp [Matrix.transpose_apply, or_comm], ?_⟩
  · simp only [path4Matrix_apply]; split_ifs <;> norm_num
  · have hadj : ∀ i : Fin 3,
        path4Matrix.supportSimpleGraph.Adj i.castSucc i.succ := fun i ↦
      (Matrix.supportSimpleGraph_adj ..).mpr
        ⟨by fin_cases i <;> decide, by fin_cases i <;> simp, by fin_cases i <;> simp⟩
    have h0 : ∀ u : Fin 4, path4Matrix.supportSimpleGraph.Reachable 0 u := fun u ↦ by
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact (hadj 0).reachable
      · exact (hadj 0).reachable.trans (hadj 1).reachable
      · exact ((hadj 0).reachable.trans (hadj 1).reachable).trans (hadj 2).reachable
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- The minimum positive edge weight of `path4Matrix` equals `1`. -/
theorem minPosWeight_path4Matrix : minPosWeight path4Matrix = 1 := by
  rw [minPosWeight_def]
  have hset : {w : ℝ | ∃ i j : Fin 4, path4Matrix i j ≠ 0 ∧ w = path4Matrix i j} = {1} := by
    ext w; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, 1, by simp, by simp⟩⟩
    rintro ⟨i, j, hne, rfl⟩
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val <;> simp [h] at hne ⊢
  rw [hset, csInf_singleton]

/-- The undirected edge count of `path4Matrix` equals `3`. -/
theorem undirectedEdgeCount_path4Matrix : undirectedEdgeCount path4Matrix = 3 := by
  rw [undirectedEdgeCount_def]; classical
  have hfilt : (Finset.univ.filter fun e : Fin 4 × Fin 4 ↦
      e.1 < e.2 ∧ 0 < path4Matrix e.1 e.2) = {(0, 1), (1, 2), (2, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [hfilt]; decide

/-- The algebraic connectivity of `path4Matrix` equals `2 - √2`. -/
theorem algebraicConnectivity_path4Matrix :
    path4Matrix.algebraicConnectivity = 2 - Real.sqrt 2 := by
  rw [Matrix.algebraicConnectivity_def]
  let s2 : ℝ := Real.sqrt 2
  have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_gt1 : 1 < s2 := by nlinarith
  have hs2_lt2 : s2 < 2 := by nlinarith
  let S := {r : ℝ | ∃ u : Fin 4 → ℝ, (∑ x : Fin 4, u x ^ 2) = 1 ∧ (∑ x : Fin 4, u x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : Fin 4, ∑ y : Fin 4, path4Matrix x y * (u x - u y) ^ 2}
  have hray : ∀ u : Fin 4 → ℝ,
      (1 / 2 : ℝ) * ∑ x : Fin 4, ∑ y : Fin 4, path4Matrix x y * (u x - u y) ^ 2 =
        (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 3) ^ 2 := fun u ↦ by
    simp only [Fin.sum_univ_four, path4Matrix_apply]; norm_num; ring
  have hmem : 2 - s2 ∈ S := by
    let v : Fin 4 → ℝ := fun | 0 => 1 | 1 => s2 - 1 | 2 => 1 - s2 | 3 => -1
    have hnorm_pos : 0 < 4 * (2 - s2) := by linarith
    let c : ℝ := (Real.sqrt (4 * (2 - s2)))⁻¹
    let u₀ : Fin 4 → ℝ := fun i ↦ c * v i
    have hc_sq : c ^ 2 = (4 * (2 - s2))⁻¹ := by rw [inv_pow, Real.sq_sqrt hnorm_pos.le]
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 4 * (2 - s2) := by
      dsimp only [v]; nlinarith [hs2_sq]
    have hv_ray : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 3) ^ 2 =
        (2 - s2) * (4 * (2 - s2)) := by dsimp only [v]; nlinarith [hs2_sq]
    refine ⟨u₀, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_four, u₀, mul_pow]
      rw [← mul_add, ← mul_add, ← mul_add, hv_sq, hc_sq, inv_mul_cancel₀ hnorm_pos.ne']
    · simp only [Fin.sum_univ_four, u₀]; dsimp only [v]; ring
    · rw [hray u₀]; simp only [u₀, show ∀ a b : ℝ, (c * a - c * b) ^ 2 = c ^ 2 * (a - b) ^ 2 from
        fun a b ↦ by ring]
      rw [← mul_add, ← mul_add, hv_ray, hc_sq]; field_simp [hnorm_pos.ne']
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨2 - s2, hmem⟩ ?_)
  · rintro _ ⟨u, _, _, rfl⟩; rw [hray u]; positivity
  · rintro _ ⟨u, hu1, hu0, rfl⟩; rw [hray u]; simp only [Fin.sum_univ_four] at hu1 hu0
    have hsos :
        (u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 3) ^ 2 -
          (2 - s2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) +
          ((2 - s2) / 4) * (u 0 + u 1 + u 2 + u 3) ^ 2 =
        (s2 / 4) * (u 0 - u 1 - u 2 + u 3) ^ 2 +
          ((s2 - 1) / 2) * ((u 0 - u 3) - (1 + s2) * (u 1 - u 2)) ^ 2 := by
      linear_combination
        (-(u 1 - u 2) ^ 2 * ((s2 + 1) / 2) + (u 0 - u 3) * (u 1 - u 2)) * hs2_sq
    have hrhs_nn : 0 ≤ (s2 / 4) * (u 0 - u 1 - u 2 + u 3) ^ 2 +
        ((s2 - 1) / 2) * ((u 0 - u 3) - (1 + s2) * (u 1 - u 2)) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))
    rw [hu1, hu0] at hsos; linarith

/-- Time-varying target trajectory `p^*(t) = [2 \sin t + \frac{1}{2} t, t]^T`. -/
def encirclementTarget (t : ℝ) : Euc2 := WithLp.toLp 2 ![2 * Real.sin t + (1 / 2 : ℝ) * t, t]
/-- Defining formula for `encirclementTarget`. -/
theorem encirclementTarget_def (t : ℝ) :
    encirclementTarget t = WithLp.toLp 2 ![2 * Real.sin t + (1 / 2 : ℝ) * t, t] := by rfl

/-- Observation bias vectors `\varpi_i` of the four robots. -/
def encirclementBias : Fin 4 → Euc2 := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![-3 / 10, -3 / 10]]
/-- Defining formula for `encirclementBias`. -/
theorem encirclementBias_def : encirclementBias = ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1],
    WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![-3 / 10, -3 / 10]] := by rfl

/-- Circular formation offsets `h_i = 2 [\cos(2 \pi (i + 1) / 4), \sin(2 \pi (i + 1) / 4)]^T`. -/
def encirclementFormation (i : Fin 4) : Euc2 :=
  WithLp.toLp 2 ![2 * Real.cos (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / 4),
    2 * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / 4)]
/-- Defining formula for `encirclementFormation`. -/
theorem encirclementFormation_def (i : Fin 4) : encirclementFormation i =
    WithLp.toLp 2 ![2 * Real.cos (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / 4),
      2 * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / 4)] := by rfl

/-- Initial positions `p_i(0)` of the four robots. -/
def encirclementInitPos : Fin 4 → Euc2 :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]]
/-- Defining formula for `encirclementInitPos`. -/
theorem encirclementInitPos_def : encirclementInitPos = ![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]] := by rfl

/-- Initial shifted optimization states `x_i(0) = p_i(0) - h_i` of the four robots. -/
def encirclementInitState (i : Fin 4) : Euc2 := encirclementInitPos i - encirclementFormation i
/-- Defining formula for `encirclementInitState`. -/
theorem encirclementInitState_def (i : Fin 4) :
    encirclementInitState i = encirclementInitPos i - encirclementFormation i := by rfl

/-- Local time-varying encirclement cost `f_i(z, t) = ‖z - (p^*(t) + \varpi_i)‖^2`. -/
def encirclementCost (i : Fin 4) (z : Euc2) (t : ℝ) : ℝ :=
  ‖z - (encirclementTarget t + encirclementBias i)‖ ^ 2
/-- Defining formula for `encirclementCost`. -/
theorem encirclementCost_def (i : Fin 4) (z : Euc2) (t : ℝ) :
    encirclementCost i z t = ‖z - (encirclementTarget t + encirclementBias i)‖ ^ 2 := by rfl

/-- Spatial gradient `g_i(z, t) = 2 (z - (p^*(t) + \varpi_i))` of `encirclementCost`. -/
def encirclementGrad (i : Fin 4) (z : Euc2) (t : ℝ) : Euc2 :=
  (2 : ℝ) • (z - (encirclementTarget t + encirclementBias i))
/-- Defining formula for `encirclementGrad`. -/
theorem encirclementGrad_def (i : Fin 4) (z : Euc2) (t : ℝ) :
    encirclementGrad i z t = (2 : ℝ) • (z - (encirclementTarget t + encirclementBias i)) := by rfl

/-- Mixed partial derivative `\partial_t \nabla_z f_i(z, t) = -2 \dot{p}^*(t)`. -/
def encirclementGradTime (_i : Fin 4) (_z : Euc2) (t : ℝ) : Euc2 :=
  -(2 : ℝ) • WithLp.toLp 2 ![2 * Real.cos t + (1 / 2 : ℝ), 1]
/-- Defining formula for `encirclementGradTime`. -/
theorem encirclementGradTime_def (i : Fin 4) (z : Euc2) (t : ℝ) : encirclementGradTime i z t =
    -(2 : ℝ) • WithLp.toLp 2 ![2 * Real.cos t + (1 / 2 : ℝ), 1] := by rfl

/-- Common spatial Hessian `H(t) = 2 I_2` of `encirclementCost`. -/
def encirclementHessian (_t : ℝ) : Euc2 →L[ℝ] Euc2 := (2 : ℝ) • ContinuousLinearMap.id ℝ Euc2
/-- Defining formula for `encirclementHessian`. -/
theorem encirclementHessian_def (t : ℝ) :
    encirclementHessian t = (2 : ℝ) • ContinuousLinearMap.id ℝ Euc2 := by rfl

/-- Global minimizer trajectory `x^*(t) = p^*(t) + \frac{1}{4} \sum_{i=1}^4 \varpi_i`. -/
def encirclementOpt (t : ℝ) : Euc2 :=
  encirclementTarget t + (1 / 4 : ℝ) • ∑ i : Fin 4, encirclementBias i
/-- Defining formula for `encirclementOpt`. -/
theorem encirclementOpt_def (t : ℝ) : encirclementOpt t =
    encirclementTarget t + (1 / 4 : ℝ) • ∑ i : Fin 4, encirclementBias i := by rfl

private lemma toLp_fin2_eq_single (a b : ℝ) : WithLp.toLp 2 ![a, b] =
    a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext k; fin_cases k <;> simp

/-- The encirclement cost family satisfies `IsIdenticalHessianTimeVaryingCost` with strong
convexity `\psi_i = 2`, smoothness `\Psi_i = 2`, and coordinatewise drift bound `\omega = 5`. -/
theorem isIdenticalHessianTimeVaryingCost_encirclement :
    IsIdenticalHessianTimeVaryingCost encirclementCost encirclementGrad encirclementGradTime
      encirclementHessian (fun _ ↦ 2) (fun _ ↦ 2) 5 := by
  rw [isIdenticalHessianTimeVaryingCost_iff]
  refine ⟨by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t _ i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hsub : ContDiff ℝ 2 (fun z : Euc2 ↦ z - (encirclementTarget t + encirclementBias i)) :=
      contDiff_id.sub contDiff_const
    rw [show (fun z : Euc2 ↦ encirclementCost i z t) =
        fun z ↦ ⟪z - (encirclementTarget t + encirclementBias i),
          z - (encirclementTarget t + encirclementBias i)⟫ from
      funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hsub.inner ℝ hsub
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    set p₀ : Euc2 := encirclementTarget t + encirclementBias i
    have hcomb : a • u + b • v - p₀ = a • (u - p₀) + b • (v - p₀) := by
      calc a • u + b • v - p₀ = a • u + b • v - (a + b) • p₀ := by rw [hab, one_smul]
        _ = a • (u - p₀) + b • (v - p₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hquad : ‖a • u + b • v - p₀‖ ^ 2 =
        a * ‖u - p₀‖ ^ 2 + b * ‖v - p₀‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
      rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow,
        mul_pow]
      have hsub := norm_sub_sq_real (u - p₀) (v - p₀)
      rw [show (u - p₀) - (v - p₀) = u - v by abel] at hsub
      rw [show b = 1 - a by linarith, hsub]; ring
    change ‖a • u + b • v - p₀‖ ^ 2 ≤
      a * ‖u - p₀‖ ^ 2 + b * ‖v - p₀‖ ^ 2 - a * b * (2 / 2 * ‖u - v‖ ^ 2)
    linarith
  · rw [TauCeti.hasLipschitzGrad_iff]
    set p₀ : Euc2 := encirclementTarget t + encirclementBias i
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc2)).hasFDerivAt (z - p₀)
      have h1 : HasFDerivAt (fun w : Euc2 ↦ ‖w - p₀‖ ^ 2 / 2) (innerSL ℝ (z - p₀)) z := by
        simpa [Function.comp_def] using hhalf.comp z ((hasFDerivAt_id z).sub_const p₀)
      refine ((h1.const_mul 2).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by dsimp only [encirclementCost]; ring)).congr_fderiv ?_
      ext w; simp [encirclementGrad, p₀]
    · rw [show encirclementGrad i z₁ t - encirclementGrad i z₂ t = (2 : ℝ) • (z₁ - z₂) by
        simp only [encirclementGrad]; module, norm_smul, Real.norm_of_nonneg zero_le_two]
  · intro z; exact (((hasFDerivAt_id z).sub_const _).const_smul (2 : ℝ)).fderiv
  · intro z
    have htar : HasDerivAt encirclementTarget
        (WithLp.toLp 2 ![2 * Real.cos t + (1 / 2 : ℝ), 1]) t := by
      have h1 : HasDerivAt (fun τ ↦ 2 * Real.sin τ + (1 / 2 : ℝ) * τ)
          (2 * Real.cos t + (1 / 2 : ℝ)) t :=
        (((Real.hasDerivAt_sin t).const_mul 2).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)))
          |>.congr_deriv (by ring)
      refine ((h1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
      · simp only [Pi.add_apply, encirclementTarget, toLp_fin2_eq_single, id_eq]
      · rw [toLp_fin2_eq_single]
    exact (((htar.add_const (encirclementBias i)).const_sub z).const_smul (2 : ℝ)).congr_deriv
      (by simp only [encirclementGradTime, neg_smul, smul_neg])
  · intro _ k; fin_cases k
    · simp only [encirclementGradTime, PiLp.smul_apply, Fin.zero_eta, Matrix.cons_val_zero,
        smul_eq_mul, neg_mul]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp (Real.abs_cos_le_one t)).2],
        by linarith [(abs_le.mp (Real.abs_cos_le_one t)).1]⟩
    · norm_num [encirclementGradTime]

/-- `encirclementOpt` is the unique global minimizer trajectory of `encirclementCost`. -/
theorem isGlobalOptTimeVarying_encirclement :
    IsGlobalOptTimeVarying encirclementCost encirclementOpt := by
  rw [(existsUnique_timeVaryingMinimizer (by decide)
    isIdenticalHessianTimeVaryingCost_encirclement).2 encirclementOpt]
  intro t _; simp only [encirclementGrad, encirclementOpt, Fin.sum_univ_four]; module

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private def path4Xi (dq : Fin 3 → Euc2) (x : Fin 4 → Euc2) (i j : Fin 4) : Euc2 :=
  if i.val + 1 = j.val then dq ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  else if j.val + 1 = i.val then -dq ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
  else sgnNorm (x i - x j)

private def path4SignSum (dq : Fin 3 → Euc2) : Fin 4 → Euc2
  | 0 => dq 0
  | 1 => -dq 0 + dq 1
  | 2 => -dq 1 + dq 2
  | 3 => -dq 2

private lemma continuous_path4SignSum (i : Fin 4) :
    Continuous (fun dq : Fin 3 → Euc2 ↦ path4SignSum dq i) := by
  fin_cases i <;> [exact continuous_apply 0;
    exact (continuous_apply 0).neg.add (continuous_apply 1);
    exact (continuous_apply 1).neg.add (continuous_apply 2); exact (continuous_apply 2).neg]

private lemma norm_path4SignSum_le {dq : Fin 3 → Euc2} (hdq : ∀ k : Fin 3, ‖dq k‖ ≤ 1)
    (i : Fin 4) : ‖path4SignSum dq i‖ ≤ 2 := by
  fin_cases i
  · exact (hdq 0).trans one_le_two
  · dsimp only [path4SignSum]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hdq 0, hdq 1])
  · dsimp only [path4SignSum]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hdq 1, hdq 2])
  · dsimp only [path4SignSum]; rw [norm_neg]; exact (hdq 2).trans one_le_two

private lemma path4SignSum_linear (a b : ℝ) (dq₁ dq₂ : Fin 3 → Euc2) (i : Fin 4) :
    path4SignSum (a • dq₁ + b • dq₂) i =
      a • path4SignSum dq₁ i + b • path4SignSum dq₂ i := by
  fin_cases i <;> dsimp only [path4SignSum] <;> simp only [Pi.add_apply, Pi.smul_apply] <;> module

private lemma sum_path4Matrix_smul_path4Xi (dq : Fin 3 → Euc2) (x : Fin 4 → Euc2) (i : Fin 4) :
    ∑ j : Fin 4, path4Matrix i j • path4Xi dq x i j = path4SignSum dq i := by
  fin_cases i <;> simp [Fin.sum_univ_four, path4Matrix_apply, path4Xi, path4SignSum]

private lemma path4Xi_mem_and_antisymm {dq : Fin 3 → Euc2} {x : Fin 4 → Euc2}
    (hdq : ∀ k : Fin 3, dq k ∈ ODE.unitBallSgn (x k.castSucc - x k.succ)) (i j : Fin 4) :
    path4Xi dq x i j ∈ ODE.unitBallSgn (x i - x j) ∧
      path4Xi dq x j i = -path4Xi dq x i j := by
  by_cases hij : i.val + 1 = j.val
  · have hji : ¬ (j.val + 1 = i.val) := by omega
    have hk : i.val < 3 := by omega
    have hi_eq : (⟨i.val, hk⟩ : Fin 3).castSucc = i := Fin.ext rfl
    have hj_eq : (⟨i.val, hk⟩ : Fin 3).succ = j := Fin.ext hij
    have hof : (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨i.val, hk⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    refine ⟨?_, by simp only [path4Xi, hij, hji, ↓reduceIte]⟩
    simpa only [path4Xi, hij, ↓reduceIte, hof, hi_eq, hj_eq] using hdq ⟨i.val, hk⟩
  · by_cases hji : j.val + 1 = i.val
    · have hk : j.val < 3 := by omega
      have hi_eq : (⟨j.val, hk⟩ : Fin 3).castSucc = j := Fin.ext rfl
      have hj_eq : (⟨j.val, hk⟩ : Fin 3).succ = i := Fin.ext hji
      have hof : (⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨j.val, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      refine ⟨?_, by simp only [path4Xi, hij, hji, ↓reduceIte, neg_neg]⟩
      simpa only [path4Xi, hij, hji, ↓reduceIte, hof, hi_eq, hj_eq, neg_sub] using
        ODE.neg_mem_unitBallSgn_neg (hdq ⟨j.val, hk⟩)
    · refine ⟨?_, ?_⟩
      · simp only [path4Xi, hij, hji, ↓reduceIte]; exact sgnNorm_mem_unitBallSgn _
      · simp only [path4Xi, hij, hji, ↓reduceIte, ← neg_sub (x i) (x j), sgnNorm_neg]

private lemma intervalIntegrable_path4SignSum_deriv {q : Fin 3 → ℝ → Euc2} {T : ℝ} (hT : 0 ≤ T)
    (hq : ∀ k : Fin 3, ODE.IsAbsolutelyContinuousOn (q k) 0 T) (i : Fin 4) :
    IntervalIntegrable (fun τ ↦ path4SignSum (fun k ↦ deriv (q k) τ) i) volume 0 T := by
  have hi := fun k ↦ (hq k).intervalIntegrable_deriv hT
  fin_cases i <;> [exact hi 0; exact (hi 0).neg.add (hi 1); exact (hi 1).neg.add (hi 2);
    exact (hi 2).neg]

private lemma projClosedBall_zero_neg (R : ℝ) (z : Euc2) :
    TauCeti.projClosedBall 0 R (-z) = -TauCeti.projClosedBall 0 R z := by
  rw [TauCeti.projClosedBall_def, TauCeti.projClosedBall_def]
  simp only [sub_zero, norm_neg, zero_add, smul_neg]; split_ifs <;> rfl

private lemma projClosedBall_zero_nonneg_smul {R : ℝ} (hR : 0 ≤ R) (z : Euc2) :
    ∃ r : ℝ, 0 ≤ r ∧ TauCeti.projClosedBall 0 R z = r • z := by
  rw [TauCeti.projClosedBall_def]; simp only [sub_zero, zero_add]
  split_ifs with h
  · exact ⟨1, zero_le_one, (one_smul ℝ z).symm⟩
  · exact ⟨R / ‖z‖, div_nonneg hR (norm_nonneg z), rfl⟩

private def encSlid (Rs : ℝ) (z : Euc2) : Euc2 :=
  algSlidingTerm (1 / 2) (3 / 10) 2 (TauCeti.projClosedBall 0 Rs z)

private def encUnclampedPair (w : Euc2) : Euc2 :=
  Real.exp ((‖w‖ ^ 2) ^ (3 / 10 : ℝ)) • sigNorm (1 - 2 * (3 / 10 : ℝ)) w

private def encClampedPair (Rx : ℝ) (v : Euc2) : Euc2 :=
  encUnclampedPair (TauCeti.projClosedBall 0 Rx v)

private def encClampedSig (Rx : ℝ) (x : Fin 4 → Euc2) (i : Fin 4) : Euc2 :=
  ∑ j : Fin 4, path4Matrix i j • encClampedPair Rx (x i - x j)

private lemma inner_encSlid_nonneg {Rs : ℝ} (hRs : 0 ≤ Rs) (z : Euc2) :
    0 ≤ ⟪z, encSlid Rs z⟫ := by
  obtain ⟨r, hr, hproj⟩ := projClosedBall_zero_nonneg_smul hRs z
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [encSlid, hproj, zero_smul, algSlidingTerm_zero, inner_zero_right]
  · have hz : z = r⁻¹ • TauCeti.projClosedBall 0 Rs z := by rw [hproj, inv_smul_smul₀ hr_pos.ne']
    nth_rw 1 [hz]
    rw [encSlid, real_inner_smul_left, algSlidingTerm_def, real_inner_smul_right,
      inner_sigVec (by norm_num : (0 : ℝ) < 1 - 2 * (3 / 10))]
    exact mul_nonneg (inv_nonneg.mpr hr_pos.le) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))

private lemma sum_inner_encClampedSig_nonneg {Rx : ℝ} (hRx : 0 ≤ Rx) (x : Fin 4 → Euc2) :
    0 ≤ ∑ i : Fin 4, ⟪x i - (4 : ℝ)⁻¹ • ∑ k : Fin 4, x k, encClampedSig Rx x i⟫ := by
  obtain ⟨_, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp
    isUndirectedConnectedWeight_path4Matrix
  let xTilde : Fin 4 → Euc2 := fun i ↦ x i - (4 : ℝ)⁻¹ • ∑ k : Fin 4, x k
  simp_rw [encClampedSig, inner_sum]
  rw [sum_inner_odd_coupling_eq_half xTilde fun i j ↦ by
    rw [hsymm.apply j i, show x j - x i = -(x i - x j) by abel]
    simp only [encClampedPair, encUnclampedPair, projClosedBall_zero_neg, norm_neg, sigNorm_neg,
      smul_neg]]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rw [sub_sub_sub_cancel_right, real_inner_smul_right]; refine mul_nonneg (hnn i j) ?_
  obtain ⟨r, hr, hproj⟩ := projClosedBall_zero_nonneg_smul hRx (x i - x j)
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [encClampedPair, encUnclampedPair, hproj, zero_smul, sigNorm_zero, smul_zero,
      inner_zero_right]
  · have hv : x i - x j = r⁻¹ • TauCeti.projClosedBall 0 Rx (x i - x j) := by
      rw [hproj, inv_smul_smul₀ hr_pos.ne']
    nth_rw 1 [hv]
    rw [encClampedPair, encUnclampedPair, real_inner_smul_left, real_inner_smul_right]
    set w := TauCeti.projClosedBall 0 Rx (x i - x j)
    by_cases hw : w = 0
    · simp [hw]
    · rw [sigNorm_eq_rpow_sub_one_smul _ hw, real_inner_smul_right, real_inner_self_eq_norm_sq]
      positivity

private lemma encClampedSig_eq_alg2SigCoupling {Rx : ℝ} {x : Fin 4 → Euc2} {i : Fin 4}
    (hx : ∀ j : Fin 4, ‖x i - x j‖ ≤ Rx) :
    encClampedSig Rx x i = alg2SigCoupling path4Matrix (3 / 10) x i := by
  rw [encClampedSig, alg2SigCoupling_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : TauCeti.projClosedBall 0 Rx (x i - x j) = x i - x j :=
    TauCeti.projClosedBall_of_norm_sub_le (by simpa using hx j)
  simp only [encClampedPair, encUnclampedPair, hw, path4Matrix_apply]
  split_ifs <;> simp [Real.zero_rpow (by norm_num : (1 - (3 / 10 : ℝ)) ≠ 0)]

private abbrev EncState := (Fin 4 → Euc2) × (Fin 4 → Euc2) × (Fin 3 → Euc2)

private def encField (Rs Rx : ℝ) (t : ℝ) (Y : EncState) : Set EncState :=
  {V : EncState |
    (∀ k : Fin 3, V.2.2 k ∈ ODE.unitBallSgn (Y.1 k.castSucc - Y.1 k.succ)) ∧
    (∀ i : Fin 4, V.2.1 i = -encSlid Rs (Y.2.1 i)) ∧
    (∀ i : Fin 4, V.1 i = -(1 / 2 : ℝ) •
      (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
        (44 : ℝ) • path4SignSum V.2.2 i + encirclementGradTime 0 0 t))}

private lemma exists_encField_sol {Rs Rx : ℝ} (hRs : 0 ≤ Rs) (hRx : 0 ≤ Rx) (Y₀ : EncState) :
    ∃ γ : ℝ → EncState, γ 0 = Y₀ ∧ ODE.IsNonautDiffInclusionSolFrom (encField Rs Rx) 0 γ := by
  have hc_slid : Continuous (encSlid Rs) :=
    (continuous_algSlidingTerm (1 / 2) (3 / 10) 2 (by norm_num) (by norm_num)).comp
      (TauCeti.continuous_projClosedBall 0 hRs)
  have hc_un : Continuous encUnclampedPair := (Real.continuous_exp.comp
    (((continuous_pow 2).comp continuous_norm).rpow_const
      fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 10))).smul (continuous_sigNorm (by norm_num))
  have hc_pair : Continuous (encClampedPair Rx) :=
    hc_un.comp (TauCeti.continuous_projClosedBall 0 hRx)
  have hc_sig : ∀ i : Fin 4, Continuous (fun x : Fin 4 → Euc2 ↦ encClampedSig Rx x i) := by
    intro i; have hf : ∀ j : Fin 4, Continuous fun x : Fin 4 → Euc2 ↦
        path4Matrix i j • encClampedPair Rx (x i - x j) := fun j ↦
      (continuous_const (y := path4Matrix i j)).smul
        (hc_pair.comp ((continuous_apply i).sub (continuous_apply j)))
    exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).congr fun x ↦ by
      simp only [encClampedSig, Fin.sum_univ_four]; rfl
  have hc_gt : Continuous (fun t : ℝ ↦ encirclementGradTime 0 0 t) := by
    have hv : Continuous (fun t : ℝ ↦ WithLp.toLp 2 ![2 * Real.cos t + (1 / 2 : ℝ), 1]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ by
        fin_cases k <;> [exact (continuous_const.mul Real.continuous_cos).add continuous_const;
          exact continuous_const])
    exact ((continuous_const (y := -(2 : ℝ))).smul hv).congr fun t ↦ by
      simp [encirclementGradTime, neg_smul]
  obtain ⟨Ms₀, hMs₀⟩ := (isCompact_closedBall (0 : Euc2) Rs).exists_bound_of_continuousOn
    (continuous_algSlidingTerm (1 / 2) (3 / 10) 2 (by norm_num) (by norm_num)).continuousOn
  obtain ⟨Mx₀, hMx₀⟩ := (isCompact_closedBall (0 : Euc2) Rx).exists_bound_of_continuousOn
    hc_un.continuousOn
  set Ms := max Ms₀ 0; set Mx := max Mx₀ 0
  have hMs : ∀ z : Euc2, ‖encSlid Rs z‖ ≤ Ms := fun z ↦
    (hMs₀ _ (TauCeti.mem_closedBall_projClosedBall hRs z)).trans (le_max_left _ _)
  have hMx : ∀ v : Euc2, ‖encClampedPair Rx v‖ ≤ Mx := fun v ↦
    (hMx₀ _ (TauCeti.mem_closedBall_projClosedBall hRx v)).trans (le_max_left _ _)
  refine ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (fun t _ Y ↦ ?_) (fun t _ Y V₁ hV₁ V₂ hV₂ a b ha hb hab ↦ ?_) (fun T _ ↦ ?_) (fun T _ ↦ ?_) Y₀
  · let dq : Fin 3 → Euc2 := fun k ↦ sgnNorm (Y.1 k.castSucc - Y.1 k.succ)
    exact ⟨(fun i ↦ -(1 / 2 : ℝ) • (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
      (44 : ℝ) • path4SignSum dq i + encirclementGradTime 0 0 t),
      fun i ↦ -encSlid Rs (Y.2.1 i), dq),
      fun k ↦ sgnNorm_mem_unitBallSgn _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · refine ⟨fun k ↦ ODE.convex_unitBallSgn _ (hV₁.1 k) (hV₂.1 k) ha hb hab, fun i ↦ ?_,
      fun i ↦ ?_⟩
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply,
        Pi.smul_apply, hV₁.2.1 i, hV₂.2.1 i, ← add_smul, hab, one_smul]
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, hV₁.2.2 i, hV₂.2.2 i, path4SignSum_linear]
      have hsum : a • -(1 / 2 : ℝ) • (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
            (44 : ℝ) • path4SignSum V₁.2.2 i + encirclementGradTime 0 0 t) +
          b • -(1 / 2 : ℝ) • (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
            (44 : ℝ) • path4SignSum V₂.2.2 i + encirclementGradTime 0 0 t) =
          -(1 / 2 : ℝ) • ((a + b) • (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
            encirclementGradTime 0 0 t) + (44 : ℝ) •
            (a • path4SignSum V₁.2.2 i + b • path4SignSum V₂.2.2 i)) := by module
      rw [hsum, hab, one_smul]; module
  · have hset : {p : (ℝ × EncState) × EncState |
        p.1.1 ∈ Icc 0 T ∧ p.2 ∈ encField Rs Rx p.1.1 p.1.2}
        = {p : (ℝ × EncState) × EncState | p.1.1 ∈ Icc 0 T} ∩
          ((⋂ k : Fin 3, {p : (ℝ × EncState) × EncState |
              p.2.2.2 k ∈ ODE.unitBallSgn (p.1.2.1 k.castSucc - p.1.2.1 k.succ)}) ∩
          ((⋂ i : Fin 4, {p : (ℝ × EncState) × EncState |
              p.2.2.1 i = -encSlid Rs (p.1.2.2.1 i)}) ∩
            ⋂ i : Fin 4, {p : (ℝ × EncState) × EncState |
              p.2.1 i = -(1 / 2 : ℝ) • (encSlid Rs (p.1.2.2.1 i) +
                (20 : ℝ) • encClampedSig Rx p.1.2.1 i + (44 : ℝ) • path4SignSum p.2.2.2 i +
                encirclementGradTime 0 0 p.1.1)})) := by
      ext p; simp only [encField, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hset]
    have hcl_sgn := ODE.hasClosedGraphSetValued_iff.mp
      (ODE.hasClosedGraphSetValued_unitBallSgn (E := Euc2))
    have hct : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.1.1) :=
      continuous_fst.comp continuous_fst
    have hcx : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hcs : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.1.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hcv : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.2.1) :=
      continuous_fst.comp continuous_snd
    have hcvs : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hcvq : Continuous (fun p : (ℝ × EncState) × EncState ↦ p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    refine (isClosed_Icc.preimage hct).inter ((isClosed_iInter fun k ↦ ?_).inter
      ((isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun i ↦ ?_)))
    · exact hcl_sgn.preimage ((((continuous_apply k.castSucc).comp hcx).sub
        ((continuous_apply k.succ).comp hcx)).prodMk ((continuous_apply k).comp hcvq))
    · exact isClosed_eq ((continuous_apply i).comp hcvs)
        (hc_slid.comp ((continuous_apply i).comp hcs)).neg
    · exact isClosed_eq ((continuous_apply i).comp hcv) ((continuous_const (y := -(1 / 2 : ℝ))).smul
        ((((hc_slid.comp ((continuous_apply i).comp hcs)).add
          ((continuous_const (y := (20 : ℝ))).smul ((hc_sig i).comp hcx))).add
          ((continuous_const (y := (44 : ℝ))).smul
            ((continuous_path4SignSum i).comp hcvq))).add (hc_gt.comp hct)))
  · set α := max (Ms + 80 * Mx + 100) 1
    refine ⟨α, by positivity, 0, le_rfl, fun t ht Y V hV ↦ ?_⟩
    rw [zero_mul, add_zero, Prod.norm_def, Prod.norm_def]
    have hq : ‖V.2.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦
      ODE.norm_le_one_of_mem_unitBallSgn (hV.1 k)
    have hs_bd : ‖V.2.1‖ ≤ Ms := (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i ↦ by
      rw [hV.2.1 i, norm_neg]; exact hMs _
    have hx_bd : ‖V.1‖ ≤ Ms + 80 * Mx + 100 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i ↦ by
        rw [hV.2.2 i, norm_smul, Real.norm_eq_abs]; norm_num
        have hsig_bd : ‖encClampedSig Rx Y.1 i‖ ≤ 4 * Mx := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin 4 ↦ Mx)
            fun j _ ↦ ?_).trans_eq ?_)
          · rw [norm_smul, Real.norm_eq_abs]
            have hA1 : |path4Matrix i j| ≤ 1 := by
              simp only [path4Matrix_apply]; split_ifs <;> norm_num
            exact (mul_le_mul hA1 (hMx _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hc := (isIdenticalHessianTimeVaryingCost_iff.mp
          isIdenticalHessianTimeVaryingCost_encirclement).2.2 t ht.1 0
        have hgt_bd : ‖encirclementGradTime 0 0 t‖ ≤ 10 := by
          have h1 := norm_le_sqrt_mul_linf _ (by norm_num) (hc.2.2.2.2.2 0)
          norm_num at h1; nlinarith [sqrt_two_le_two]
        have hdq_bd : ‖path4SignSum V.2.2 i‖ ≤ 2 :=
          norm_path4SignSum_le (fun k ↦ ODE.norm_le_one_of_mem_unitBallSgn (hV.1 k)) i
        have h20 : ‖(20 : ℝ) • encClampedSig Rx Y.1 i‖ ≤ 80 * Mx := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; linarith
        have h44 : ‖(44 : ℝ) • path4SignSum V.2.2 i‖ ≤ 88 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; linarith
        have hsum_bd : ‖encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
            (44 : ℝ) • path4SignSum V.2.2 i + encirclementGradTime 0 0 t‖ ≤
            Ms + 80 * Mx + 98 := by
          linarith [norm_add_le (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i +
              (44 : ℝ) • path4SignSum V.2.2 i) (encirclementGradTime 0 0 t),
            norm_add_le (encSlid Rs (Y.2.1 i) + (20 : ℝ) • encClampedSig Rx Y.1 i)
              ((44 : ℝ) • path4SignSum V.2.2 i),
            norm_add_le (encSlid Rs (Y.2.1 i)) ((20 : ℝ) • encClampedSig Rx Y.1 i), hMs (Y.2.1 i)]
        linarith [le_max_right Ms₀ 0, le_max_right Mx₀ 0]
    have hMs_le : Ms ≤ Ms + 80 * Mx + 100 := by linarith [le_max_right Mx₀ 0]
    exact max_le (hx_bd.trans (le_max_left _ _))
      (max_le (hs_bd.trans (hMs_le.trans (le_max_left _ _))) (hq.trans (le_max_right _ _)))

/-- Complete predefined-time target encirclement witness: verifies cost regularity, global
minimizer trajectory, existence of a global Filippov solution from `encirclementInitState`, and
exact convergence of all four robots to `encirclementOpt` within `T_m = 2`. -/
theorem encirclement_predefinedTime_witness :
    IsIdenticalHessianTimeVaryingCost encirclementCost encirclementGrad
      encirclementGradTime encirclementHessian (fun _ ↦ 2) (fun _ ↦ 2) 5 ∧
    IsGlobalOptTimeVarying encirclementCost encirclementOpt ∧
    ∃ x s : Fin 4 → ℝ → Euc2,
      (∀ i : Fin 4, x i 0 = encirclementInitState i) ∧
      IsAlg2FilippovSol path4Matrix encirclementGrad encirclementGradTime
        encirclementHessian (1 / 2) (3 / 10) 2 3 44 x s ∧
      (∀ i : Fin 4, ∀ t ≥ (2 : ℝ), x i t = encirclementOpt t) ∧
      AchievesPredefinedTimeOpt x encirclementOpt 2 := by
  classical
  have hf := isIdenticalHessianTimeVaryingCost_encirclement
  have hopt := isGlobalOptTimeVarying_encirclement
  refine ⟨hf, hopt, ?_⟩
  let x₀ := encirclementInitState; let s₀ : Fin 4 → Euc2 := fun i ↦ encirclementGrad i (x₀ i) 0
  set Rs : ℝ := 1 + ∑ i : Fin 4, ‖s₀ i‖
  have hRs_pos : 0 < Rs := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨Ms₀, hMs₀⟩ := (isCompact_closedBall (0 : Euc2) Rs).exists_bound_of_continuousOn
    (continuous_algSlidingTerm (1 / 2) (3 / 10) 2 (by norm_num) (by norm_num)).continuousOn
  set Ms : ℝ := max Ms₀ 0
  have hMs : ∀ z : Euc2, ‖encSlid Rs z‖ ≤ Ms := fun z ↦
    (hMs₀ _ (TauCeti.mem_closedBall_projClosedBall hRs_pos.le z)).trans (le_max_left _ _)
  set Wmax : ℝ := (alg2ConsensusLyapunov x₀ + Ms ^ 2) * Real.exp 1
  have hW₀_nn : 0 ≤ alg2ConsensusLyapunov x₀ := by
    rw [alg2ConsensusLyapunov_def]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hWmax_nn : 0 ≤ Wmax := by positivity
  set Rx : ℝ := 2 * Real.sqrt (2 * Wmax); have hRx_nn : 0 ≤ Rx := by positivity
  obtain ⟨γ, hγ0, hγ⟩ := exists_encField_sol hRs_pos.le hRx_nn (x₀, s₀, 0)
  let x : Fin 4 → ℝ → Euc2 := fun i t ↦ (γ t).1 i
  let s : Fin 4 → ℝ → Euc2 := fun i t ↦ (γ t).2.1 i
  let q : Fin 3 → ℝ → Euc2 := fun k t ↦ (γ t).2.2 k
  have hx0 : ∀ i : Fin 4, x i 0 = x₀ i := fun i ↦ congrArg (fun Y : EncState ↦ Y.1 i) hγ0
  have hs0 : ∀ i : Fin 4, s i 0 = s₀ i := fun i ↦ congrArg (fun Y : EncState ↦ Y.2.1 i) hγ0
  let px : Fin 4 → EncState →L[ℝ] Euc2 := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 4 → Euc2) _)
  let ps : Fin 4 → EncState →L[ℝ] Euc2 := fun i ↦ (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin 4 → Euc2) _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pq : Fin 3 → EncState →L[ℝ] Euc2 := fun k ↦ (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hx_ac : ∀ i : Fin 4, ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T :=
    fun i T hT ↦ (px i).lipschitzWith.comp_absolutelyContinuousOnInterval
      ((hγ.isAbsolutelyContinuousOn hT).absolutelyContinuousOnInterval hT)
  have hs_ac : ∀ i : Fin 4, ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (s i) 0 T :=
    fun i T hT ↦ (ps i).lipschitzWith.comp_absolutelyContinuousOnInterval
      ((hγ.isAbsolutelyContinuousOn hT).absolutelyContinuousOnInterval hT)
  have hq_ac : ∀ k : Fin 3, ∀ T ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (q k) 0 T := fun k T hT ↦
    ODE.isAbsolutelyContinuousOn_comp_lipschitz hT (pq k).lipschitzWith.lipschitzOnWith
      (mapsTo_univ _ _) (hγ.isAbsolutelyContinuousOn hT)
  have hae_comp : ∀ T ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ i : Fin 4, HasDerivAt (x i) (deriv (x i) t) t ∧ deriv (x i) t = (deriv γ t).1 i) ∧
      (∀ i : Fin 4, HasDerivAt (s i) (deriv (s i) t) t ∧ deriv (s i) t = (deriv γ t).2.1 i) ∧
      (∀ k : Fin 3, HasDerivAt (q k) (deriv (q k) t) t ∧ deriv (q k) t = (deriv γ t).2.2 k) ∧
      deriv γ t ∈ encField Rs Rx t (γ t) := fun T hT ↦ by
    filter_upwards [hγ.ae_hasDerivAt_mem hT] with t ⟨hdγ, hmem⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, hmem⟩
    · have h := (px i).hasFDerivAt.comp_hasDerivAt t hdγ; exact ⟨h.deriv ▸ h, h.deriv⟩
    · have h := (ps i).hasFDerivAt.comp_hasDerivAt t hdγ; exact ⟨h.deriv ▸ h, h.deriv⟩
    · have h := (pq k).hasFDerivAt.comp_hasDerivAt t hdγ; exact ⟨h.deriv ▸ h, h.deriv⟩
  have hs_clamp : ∀ i : Fin 4, ∀ t ≥ (0 : ℝ), ‖s i t‖ ≤ Rs := fun i t ht ↦ by
    let φ : ℝ → ℝ := fun τ ↦ ‖s i τ‖ ^ 2
    have hφ_ac : ODE.IsAbsolutelyContinuousOn φ 0 t := ODE.isAbsolutelyContinuousOn_norm_sq ht
      (ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht (hs_ac i t ht))
    have hφ_d : ∀ᵐ τ ∂(volume.restrict (Icc 0 t)), deriv φ τ ≤ 0 := by
      filter_upwards [hae_comp t ht] with τ ⟨_, hs_d, _, hmem⟩
      have hd : HasDerivAt (s i) (-encSlid Rs (s i τ)) τ := by
        have h := (hs_d i).1; rwa [(hs_d i).2, hmem.2.1 i] at h
      have hφ_τ : HasDerivAt φ (2 * ⟪s i τ, -encSlid Rs (s i τ)⟫) τ := by
        rw [show φ = fun r ↦ ⟪s i r, s i r⟫ from
          funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
        exact (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm _ (s i τ)]; ring)
      rw [hφ_τ.deriv, inner_neg_right]; linarith [inner_encSlid_nonneg hRs_pos.le (s i τ)]
    have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht hφ_ac hφ_d
    have h0_le : ‖s i 0‖ ≤ Rs := by
      rw [hs0 i]; dsimp only [Rs]
      linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (s₀ j)) (Finset.mem_univ i)]
    have hsq_le : ‖s i t‖ ^ 2 ≤ Rs ^ 2 := hle.trans (pow_le_pow_left₀ (norm_nonneg _) h0_le 2)
    nlinarith [norm_nonneg (s i t), hRs_pos]
  have hslid_eq : ∀ i : Fin 4, ∀ t ≥ (0 : ℝ),
      encSlid Rs (s i t) = algSlidingTerm (1 / 2) (3 / 10) 2 (s i t) := fun i t ht ↦ by
    rw [encSlid, TauCeti.projClosedBall_of_norm_sub_le (by simpa using hs_clamp i t ht)]
  have hs_zero : ∀ i : Fin 4, ∀ t ≥ (1 : ℝ), s i t = 0 := fun i t ht ↦
    (sliding_ode_eq_zero_of_ae_hasDerivAt (η := 1 / 2) (p := 3 / 10) (Tm := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun T hT ↦ hs_ac i T hT.le)
      fun T hT ↦ by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
            (hae_comp T hT.le), ae_restrict_mem measurableSet_Ioc] with τ ⟨_, hs_d, _, hmem⟩ hτ
        have hd := (hs_d i).1
        rwa [(hs_d i).2, hmem.2.1 i, hslid_eq i τ hτ.1.le] at hd).1 t (by linarith)
  let W : ℝ → ℝ := fun t ↦ alg2ConsensusLyapunov (fun i ↦ x i t)
  have hW_d_le : ∀ T ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      deriv W t ≤ -(1 / 2 : ℝ) * ∑ i : Fin 4,
        ⟪x i t - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k t, encSlid Rs (s i t)⟫ := fun T hT ↦ by
    filter_upwards [hae_comp T hT, ae_restrict_mem measurableSet_Icc] with
      t ⟨hx_d, _, _, hmem⟩ ht_mem
    rw [(hasDerivAt_alg2ConsensusLyapunov (by decide) fun i ↦ (hx_d i).1).deriv]
    let invH : Euc2 →L[ℝ] Euc2 := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Euc2
    let ξt : Fin 4 → Fin 4 → Euc2 := fun i j ↦ path4Xi (deriv γ t).2.2 (fun k ↦ x k t) i j
    let xTil : Fin 4 → Euc2 := fun i ↦ x i t - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k t
    have hsplit : ∑ i : Fin 4, ⟪xTil i, deriv (x i) t⟫ =
        (-(1 / 2 : ℝ) * ∑ i : Fin 4, ⟪xTil i, encSlid Rs (s i t)⟫) +
        (-10 * ∑ i : Fin 4, ⟪xTil i, encClampedSig Rx (fun k ↦ x k t) i⟫) +
        ((-44 * ∑ i : Fin 4, ∑ j : Fin 4, ⟪xTil i, invH (path4Matrix i j • ξt i j)⟫) +
          (-∑ i : Fin 4, ⟪xTil i, invH (encirclementGradTime i (x i t) t)⟫)) := by
      trans ∑ i : Fin 4, (-(1 / 2 : ℝ) * ⟪xTil i, encSlid Rs (s i t)⟫ +
          (-10 * ⟪xTil i, encClampedSig Rx (fun k ↦ x k t) i⟫) +
          (-(44 * ∑ j : Fin 4, ⟪xTil i, invH (path4Matrix i j • ξt i j)⟫) +
            -⟪xTil i, invH (encirclementGradTime i (x i t) t)⟫))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdxi : deriv (x i) t = -(1 / 2 : ℝ) • (encSlid Rs (s i t) +
            (20 : ℝ) • encClampedSig Rx (fun k ↦ x k t) i +
            (44 : ℝ) • (∑ j : Fin 4, path4Matrix i j • ξt i j) +
            encirclementGradTime i (x i t) t) := by
          rw [(hx_d i).2, hmem.2.2 i, sum_path4Matrix_smul_path4Xi]; rfl
        rw [hdxi, real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, inner_sum]
        simp only [invH, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
          ← Finset.mul_sum]; ring
      · simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    have hsgn_le := alg2_sgn_drift_le_zero (N := 4) (n := 2) (by decide)
      isUndirectedConnectedWeight_path4Matrix (invH := invH) (maxΨ := 2) (minψ := 2)
      (ω₂ := Real.sqrt 2 * 5) (μ := 44) (by norm_num) (by norm_num) (by positivity)
      (fun v ↦ by simp [invH, norm_smul])
      (fun v ↦ by simp [invH, real_inner_smul_right])
      (by rw [minPosWeight_path4Matrix]; norm_num; linarith [sqrt_two_le_two])
      (fun i ↦ x i t) (ξ := ξt) (fun i j ↦ path4Xi_mem_and_antisymm hmem.1 i j) fun i ↦
        norm_le_sqrt_mul_linf _ (by norm_num)
          (((isIdenticalHessianTimeVaryingCost_iff.mp hf).2.2 t ht_mem.1 i).2.2.2.2.2 (x i t))
    have hsig_le : -10 * ∑ i : Fin 4, ⟪xTil i, encClampedSig Rx (fun k ↦ x k t) i⟫ ≤ 0 := by
      have hnn := sum_inner_encClampedSig_nonneg hRx_nn fun k ↦ x k t
      norm_num [xTil] at hnn ⊢; linarith
    change ∑ i : Fin 4, ⟪xTil i, deriv (x i) t⟫ ≤ _
    rw [hsplit]; dsimp only [xTil] at hsgn_le hsig_le ⊢; linarith
  have hW_le_Icc : ∀ t ∈ Icc (0 : ℝ) 1, W t ≤ Wmax := fun t ht ↦ by
    let F : ℝ → ℝ := fun τ ↦ W τ + Ms ^ 2
    have hW_ac_int := alg2ConsensusLyapunov_ac ht.1 fun i ↦ hx_ac i t ht.1
    obtain ⟨vW, hvW_int, hvW_rep⟩ :=
      ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht.1 hW_ac_int
    have hF_ac : ODE.IsAbsolutelyContinuousOn F 0 t :=
      ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht.1
        (hW_ac_int.add
          (LipschitzWith.const (Ms ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval)
    have hF_d : ∀ᵐ τ ∂(volume.restrict (Icc 0 t)), deriv F τ ≤ -(-1 : ℝ) * F τ := by
      filter_upwards [hW_d_le t ht.1,
        ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht.1 hvW_int hvW_rep] with τ hWd hW_hd
      have hFd : HasDerivAt F (vW τ) τ := by simpa only [add_zero] using hW_hd.add_const (Ms ^ 2)
      rw [hFd.deriv, ← hW_hd.deriv]
      have hterm : ∀ i : Fin 4, -(1 / 2 : ℝ) *
          ⟪x i τ - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k τ, encSlid Rs (s i τ)⟫ ≤
          (1 / 4 : ℝ) * ‖x i τ - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k τ‖ ^ 2 +
            (1 / 4 : ℝ) * Ms ^ 2 := fun i ↦ by
        set u := x i τ - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k τ
        have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm u (encSlid Rs (s i τ)))
        have h2 := mul_le_mul_of_nonneg_left (hMs (s i τ)) (norm_nonneg u)
        nlinarith [sq_nonneg (‖u‖ - Ms)]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hterm i
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have hW_eq : ∑ i : Fin 4, ‖x i τ - ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k τ‖ ^ 2 = 2 * W τ := by
        dsimp only [W]; rw [alg2ConsensusLyapunov_def]; ring
      have hW_nn : 0 ≤ W τ := by
        dsimp only [W]; rw [alg2ConsensusLyapunov_def]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      change deriv (fun r ↦ W r) τ ≤ -(-1 : ℝ) * (W τ + Ms ^ 2)
      dsimp only [W] at hWd hW_eq hW_nn ⊢; norm_num at hsum hWd hW_eq hW_nn ⊢; linarith
    have hgr := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht.1 hF_ac hF_d
    have hW0_eq : W 0 = alg2ConsensusLyapunov x₀ :=
      congrArg alg2ConsensusLyapunov (funext fun i ↦ hx0 i)
    have hexp_le : Real.exp (-(-1 : ℝ) * (t - 0)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hF0_nn : 0 ≤ F 0 := by dsimp only [F]; rw [hW0_eq]; positivity
    have hle_Wmax : F t ≤ Wmax := hgr.trans
      ((mul_le_mul_of_nonneg_left hexp_le hF0_nn).trans_eq (by dsimp [F, Wmax]; rw [hW0_eq]))
    dsimp only [F] at hle_Wmax; linarith [sq_nonneg Ms]
  have hW_le : ∀ t ≥ (0 : ℝ), W t ≤ Wmax := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · exact hW_le_Icc t ⟨ht, ht1⟩
    · push Not at ht1
      have hW_ac1 : ODE.IsAbsolutelyContinuousOn W 1 t :=
        ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht1.le
          (alg2ConsensusLyapunov_ac ht1.le fun i ↦ (hx_ac i t ht).mono <| by
            rw [uIcc_of_le ht1.le, uIcc_of_le ht]; exact Icc_subset_Icc_left zero_le_one)
      have hW_d1 : ∀ᵐ τ ∂(volume.restrict (Icc 1 t)), deriv W τ ≤ 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left zero_le_one)
          (hW_d_le t ht), ae_restrict_mem measurableSet_Icc] with τ hWd hτ
        have h0 : ∀ i : Fin 4, encSlid Rs (s i τ) = 0 := fun i ↦ by
          rw [hslid_eq i τ (zero_le_one.trans hτ.1), hs_zero i τ hτ.1, algSlidingTerm_zero]
        exact hWd.trans (by simp [h0])
      exact (ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht1.le hW_ac1 hW_d1).trans
        (hW_le_Icc 1 ⟨zero_le_one, le_rfl⟩)
  have hx_clamp : ∀ t ≥ (0 : ℝ), ∀ i j : Fin 4, ‖x i t - x j t‖ ≤ Rx := fun t ht i j ↦ by
    let xBar := ((4 : ℕ) : ℝ)⁻¹ • ∑ k : Fin 4, x k t
    have hcomp : ∀ l : Fin 4, ‖x l t - xBar‖ ≤ Real.sqrt (2 * Wmax) := fun l ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : ‖x l t - xBar‖ ^ 2 ≤ ∑ m : Fin 4, ‖x m t - xBar‖ ^ 2 :=
        Finset.single_le_sum (f := fun m : Fin 4 ↦ ‖x m t - xBar‖ ^ 2)
          (fun m _ ↦ sq_nonneg _) (Finset.mem_univ l)
      have h2 := hW_le t ht; dsimp only [W] at h2; rw [alg2ConsensusLyapunov_def] at h2
      change _ ≤ ∑ m : Fin 4, ‖x m t - xBar‖ ^ 2 at h1
      change 1 / 2 * ∑ m : Fin 4, ‖x m t - xBar‖ ^ 2 ≤ Wmax at h2
      linarith
    calc ‖x i t - x j t‖ = ‖(x i t - xBar) - (x j t - xBar)‖ := by congr 1; abel
      _ ≤ ‖x i t - xBar‖ + ‖x j t - xBar‖ := norm_sub_le _ _
      _ ≤ Rx := by dsimp only [Rx]; linarith [hcomp i, hcomp j]
  let dq : Fin 3 → ℝ → Euc2 := fun k t ↦
    if deriv (q k) t ∈ ODE.unitBallSgn (x k.castSucc t - x k.succ t) then deriv (q k) t
    else sgnNorm (x k.castSucc t - x k.succ t)
  let ξ : Fin 4 → Fin 4 → ℝ → Euc2 := fun i j t ↦ path4Xi (fun k ↦ dq k t) (fun k ↦ x k t) i j
  have hξ_anti : ∀ i j : Fin 4, ∀ t ≥ (0 : ℝ),
      ξ i j t ∈ ODE.unitBallSgn (x i t - x j t) ∧ ξ j i t = -ξ i j t := fun i j t _ ↦
    path4Xi_mem_and_antisymm (fun k ↦ by
      dsimp only [dq]; split_ifs with h <;> [exact h; exact sgnNorm_mem_unitBallSgn _]) i j
  have hae_xi_sum : ∀ i : Fin 4, ∀ T > (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Icc 0 T)),
      (∑ j : Fin 4, path4Matrix i j • ξ i j τ) = path4SignSum (fun k ↦ deriv (q k) τ) i ∧
        path4SignSum (fun k ↦ deriv (q k) τ) i = path4SignSum (deriv γ τ).2.2 i :=
    fun i T hT ↦ by
      filter_upwards [hae_comp T hT.le] with τ ⟨_, _, hq_d, hmem⟩
      have hdq_eq : (fun k ↦ dq k τ) = fun k ↦ deriv (q k) τ := funext fun k ↦ by
        dsimp only [dq]; exact ite_eq_left_iff.mpr fun h ↦ ((h ((hq_d k).2 ▸ hmem.1 k))).elim
      have hderiv_eq : (fun k ↦ deriv (q k) τ) = (deriv γ τ).2.2 := funext fun k ↦ (hq_d k).2
      exact ⟨by dsimp only [ξ]; rw [hdq_eq, sum_path4Matrix_smul_path4Xi],
        by rw [hderiv_eq]⟩
  have hξ_int : ∀ i : Fin 4, ∀ T > (0 : ℝ),
      IntervalIntegrable (fun τ ↦ ∑ j : Fin 4, path4Matrix i j • ξ i j τ) volume 0 T :=
    fun i T hT ↦ (intervalIntegrable_path4SignSum_deriv hT.le
      (fun k ↦ hq_ac k T hT.le) i).congr_ae <| by
        rw [uIoc_of_le hT.le]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
          (hae_xi_sum i T hT)] with τ hτ
        exact hτ.1.symm
  have hode_ae : ∀ i : Fin 4, ∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      encirclementHessian t (deriv (x i) t) =
        -(algSlidingTerm (1 / 2) (3 / 10) 2 (s i t) +
          ((2 : ℝ) * 3 / ((3 / 10) * (1 - 1 / 2) * 2)) •
            alg2SigCoupling path4Matrix (3 / 10) (fun j ↦ x j t) i +
          (44 : ℝ) • (∑ j : Fin 4, path4Matrix i j • ξ i j t) +
          encirclementGradTime i (x i t) t) := fun i T hT ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hae_comp T hT.le),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (hae_xi_sum i T hT),
      ae_restrict_mem measurableSet_Ioc] with t ⟨hx_d, _, _, hmem⟩ hxi ht
    rw [encirclementHessian_def, smul_apply, ContinuousLinearMap.id_apply, (hx_d i).2, hmem.2.2 i,
      hslid_eq i t ht.1.le, encClampedSig_eq_alg2SigCoupling (hx_clamp t ht.1.le i), ← hxi.2,
      ← hxi.1, show ((2 : ℝ) * 3 / ((3 / 10) * (1 - 1 / 2) * 2)) = 20 by norm_num, smul_smul]
    change ((2 : ℝ) * -(1 / 2 : ℝ)) • _ = _
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]; rfl
  have hsol : IsAlg2FilippovSol path4Matrix encirclementGrad encirclementGradTime
      encirclementHessian (1 / 2) (3 / 10) 2 3 44 x s := by
    rw [isAlg2FilippovSol_def]
    refine ⟨ξ, hξ_anti, fun i T hT ↦ hx_ac i T hT.le, hξ_int, fun i t ht ↦ ?_, hode_ae⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hs0 i, hx0 i, s₀]
    · let G : ℝ → Euc2 := fun τ ↦ s i τ - encirclementGrad i (x i τ) τ
      let F : ℝ → Euc2 := fun τ ↦ (44 : ℝ) • (∑ j : Fin 4, path4Matrix i j • ξ i j τ) +
        ((2 : ℝ) * 3 / ((3 / 10) * (1 - 1 / 2) * 2)) •
          alg2SigCoupling path4Matrix (3 / 10) (fun j ↦ x j τ) i
      have hG_ac : ODE.IsAbsolutelyContinuousOn G 0 t :=
        ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht_pos.le
          ((hs_ac i t ht_pos.le).sub
            (absolutelyContinuousOnInterval_timeVaryingGrad_comp hf ht_pos i
              (hx_ac i t ht_pos.le)))
      have hae_G : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → F τ = deriv G τ := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht_pos.le]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
          (hae_comp t ht_pos.le), hode_ae i t ht_pos,
          ae_restrict_mem measurableSet_Ioc] with τ ⟨hx_d, hs_d, _, hmem⟩ hode_τ hτ
        have hs_hd : HasDerivAt (s i) (-algSlidingTerm (1 / 2) (3 / 10) 2 (s i τ)) τ := by
          have hd := (hs_d i).1; rwa [(hs_d i).2, hmem.2.1 i, hslid_eq i τ hτ.1.le] at hd
        have hG_hd := hs_hd.sub (hasDerivAt_timeVaryingGrad_comp (by decide) hf hτ.1 i (hx_d i).1)
        have hG_d : deriv G τ = -algSlidingTerm (1 / 2) (3 / 10) 2 (s i τ) -
            (encirclementHessian τ (deriv (x i) τ) + encirclementGradTime i (x i τ) τ) :=
          hG_hd.deriv
        rw [hG_d, hode_τ]; dsimp only [F]; abel
      rw [intervalIntegral.integral_congr_ae hae_G, hG_ac.integral_deriv_eq_sub ht_pos.le,
        show G 0 = 0 by simp [G, hs0 i, hx0 i, s₀], sub_zero]
      dsimp only [G]; abel
  have hmax : maxParam (fun _ : Fin 4 ↦ (2 : ℝ)) = 2 := by
    rw [maxParam_def, Set.range_const, csSup_singleton]
  have hmin : minParam (fun _ : Fin 4 ↦ (2 : ℝ)) = 2 := by
    rw [minParam_def, Set.range_const, csInf_singleton]
  have hc : kappaFactor (undirectedEdgeCount path4Matrix) (3 / 10) *
      (maxParam (fun _ : Fin 4 ↦ (2 : ℝ)) / (4 * path4Matrix.algebraicConnectivity)) ≤ 3 := by
    rw [undirectedEdgeCount_path4Matrix, algebraicConnectivity_path4Matrix, hmax]
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hdiv : 2 / (4 * (2 - Real.sqrt 2)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hk : kappaFactor 3 (3 / 10) ≤ 3 := by
      have h1 := kappaFactor_le_one_add_mul_log (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) < 3 / 10)
      have h2 : Real.log (3 : ℝ) ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      norm_num at h1; linarith
    exact (mul_le_mul_of_nonneg_left hdiv (kappaFactor_pos 3 (by norm_num)).le).trans
      ((mul_one _).trans_le hk)
  have hμ : ((4 - 1 : ℕ) : ℝ) * Real.sqrt 2 * 5 * maxParam (fun _ : Fin 4 ↦ (2 : ℝ)) /
      (minPosWeight path4Matrix * minParam (fun _ : Fin 4 ↦ (2 : ℝ))) ≤ 44 := by
    rw [minPosWeight_path4Matrix, hmax, hmin]; norm_num; linarith [sqrt_two_le_two]
  have hconv := theorem_PT_Algorithm_time_varying_filippov_repaired (by decide)
    isUndirectedConnectedWeight_path4Matrix hf hopt (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hc hμ hsol
  exact ⟨x, s, hx0, hsol, hconv.1, hconv.2⟩

end TargetEncirclement

end Papers.arxiv_2412_16163
