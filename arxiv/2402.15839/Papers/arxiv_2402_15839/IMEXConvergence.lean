module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Serino, Allen Alvarez Loya,
   Joshua W. Burby, Ioannis G. Kevrekidis, Qi Tang, "Fast-Slow Neural Networks for Learning
   Singularly Perturbed Dynamical Systems", arXiv:2402.15839, https://arxiv.org/abs/2402.15839.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15839.IMEXIntegration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Perturbed IMEX Rollout Stability and Consistent Global Convergence

This module proves perturbed discrete Grönwall rollout stability (`imexRollout_approx_trajectory`)
and vanishing global discretization error (`imexRollout_consistent_convergence`) for Section 3.4's
diagonally implicit-explicit (IMEX) Runge–Kutta integrator (`main.tex:758–761`, `1262–1348`) of
*Fast-Slow Neural Networks for Learning Singularly Perturbed Dynamical Systems*
(`arXiv:2402.15839`, May 2025 version).

## Source correspondence

* Source file: `main.tex` (`arXiv:2402.15839`), Section 3.0 &
  Section 3.4 (`main.tex:758–761`, `1262–1348`):
  `imexRollout_approx_trajectory`, `imexRollout_consistent_convergence`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_15839

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal Polynomial

section IMEXConvergence

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] (S : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contOn_finset_sum {α ι : Type*} [TopologicalSpace α] {s : Set α} (S : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! #### Perturbed IMEX Rollout Stability and Consistent Convergence -/

private def matEntrySum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |M i j|

private lemma matEntrySum_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matEntrySum M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma norm_toLp_mulVec_le_matEntrySum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ matEntrySum M * ‖v‖ := by
  have coord_le : ∀ j : Fin n, |v.ofLp j| ≤ ‖v‖ := fun j ↦ by
    have hsq : (v.ofLp j) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have ht : (v.ofLp j) ^ 2 = ‖v.ofLp j‖ ^ 2 := by simp [Real.norm_eq_abs]
      rw [ht]
      exact Finset.single_le_sum (f := fun k : Fin n ↦ ‖v.ofLp k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    nlinarith [abs_nonneg (v.ofLp j), sq_abs (v.ofLp j), norm_nonneg v]
  have hl1 : ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      ∑ i : Fin n, |(M *ᵥ v.ofLp) i| := by
    have hsq : ‖(WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (∑ i : Fin n, |(M *ᵥ v.ofLp) i|) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h1 : (∑ i : Fin n, ‖(M *ᵥ v.ofLp) i‖ ^ 2) =
          ∑ i : Fin n, |(M *ᵥ v.ofLp) i| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
      rw [h1]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n)),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg ((M *ᵥ v.ofLp) i)]
  refine hl1.trans ?_
  calc ∑ i : Fin n, |(M *ᵥ v.ofLp) i|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * |v.ofLp j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [Matrix.mulVec, dotProduct, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun j : Fin n ↦ M i j * v.ofLp j) Finset.univ
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * ‖v‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (coord_le j) (abs_nonneg _)
    _ = matEntrySum M * ‖v‖ := by
          simp only [matEntrySum, Finset.sum_mul]

private lemma uniform_inv_entry_bound {Nx Ny : ℕ} {R_xs γ_max : ℝ}
    {T_true : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ}
    (hT_hurw : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_xs,
      (T_true x).IsHurwitzStable)
    (hT_cont : ∀ i j : Fin Ny,
      ContinuousOn (fun x ↦ T_true x i j)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_xs)) :
    ∃ (M_inv δ_T : ℝ), 0 < M_inv ∧ 0 < δ_T ∧
      ∀ {T_approx : EuclideanSpace ℝ (Fin Nx) → Matrix (Fin Ny) (Fin Ny) ℝ},
        (∀ x ∈ Metric.closedBall 0 R_xs, ∀ i j : Fin Ny,
          |T_approx x i j - T_true x i j| ≤ δ_T) →
        ∀ γ ∈ Set.Icc (0 : ℝ) γ_max, ∀ x ∈ Metric.closedBall 0 R_xs,
          (1 - γ • T_approx x).det ≠ 0 ∧ matEntrySum ((1 - γ • T_approx x)⁻¹) ≤ M_inv := by
  let B_xs := Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_xs
  by_cases hKne : (Set.Icc (0 : ℝ) γ_max ×ˢ B_xs).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun _ γ hγ x hx ↦ ?_⟩
    have hm : (γ, x) ∈ Set.Icc (0 : ℝ) γ_max ×ˢ B_xs := ⟨hγ, hx⟩
    rw [hKne] at hm
    exact False.elim hm
  have hK_prod : IsCompact (Set.Icc (0 : ℝ) γ_max ×ˢ B_xs) :=
    isCompact_Icc.prod (ProperSpace.isCompact_closedBall 0 R_xs)
  have hγ_max_nn : 0 ≤ γ_max := by
    rcases hKne with ⟨⟨γ₀, _⟩, hγ₀, _⟩
    exact hγ₀.1.trans hγ₀.2
  have hT_norm_cont : ContinuousOn (fun x ↦ matEntrySum (T_true x)) B_xs :=
    contOn_finset_sum Finset.univ _ fun i _ ↦
      contOn_finset_sum Finset.univ _ fun j _ ↦ (hT_cont i j).abs
  obtain ⟨B_T0, hB_T0⟩ := (ProperSpace.isCompact_closedBall 0 R_xs).exists_bound_of_continuousOn
    hT_norm_cont
  let R_mat : ℝ := 1 + (γ_max + 1) * (max B_T0 0 + (Ny : ℝ) ^ 2 + 1)
  let C_pi : Set (Fin Ny → Fin Ny → ℝ) :=
    Set.pi Set.univ fun _ : Fin Ny ↦ Set.pi Set.univ fun _ : Fin Ny ↦ Set.Icc (-R_mat) R_mat
  have hC_pi_comp : IsCompact C_pi :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmap_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin Nx) ↦ 1 - p.1 • T_true p.2)
      (Set.Icc 0 γ_max ×ˢ B_xs) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuousOn_const.sub (continuous_fst.continuousOn.mul
      ((hT_cont i j).comp continuous_snd.continuousOn fun p hp ↦ hp.2))
  have hdet_inv_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin Nx) ↦
      |(1 - p.1 • T_true p.2).det|⁻¹) (Set.Icc 0 γ_max ×ˢ B_xs) := by
    have hd_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin Nx) ↦
        |(1 - p.1 • T_true p.2).det|) (Set.Icc 0 γ_max ×ˢ B_xs) :=
      continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hmap_cont)
    refine hd_c.inv₀ fun p hp ↦ abs_ne_zero.mpr ?_
    exact (isUnit_one_sub_smul_of_isHurwitzStable (hT_hurw p.2 hp.2) hp.1.1).1
  obtain ⟨C_dinv, hC_dinv⟩ := hK_prod.exists_bound_of_continuousOn hdet_inv_cont
  let d_min : ℝ := (max C_dinv 1 + 1)⁻¹
  have hd_min_pos : 0 < d_min := inv_pos.mpr (by positivity)
  have hd_true_ge : ∀ γ ∈ Set.Icc (0 : ℝ) γ_max, ∀ x ∈ B_xs,
      d_min ≤ |(1 - γ • T_true x).det| := by
    intro γ hγ x hx
    have hdet_pos : 0 < |(1 - γ • T_true x).det| :=
      abs_pos.mpr (isUnit_one_sub_smul_of_isHurwitzStable (hT_hurw x hx) hγ.1).1
    have hb := hC_dinv (γ, x) ⟨hγ, hx⟩
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdet_pos)] at hb
    have hle : |(1 - γ • T_true x).det|⁻¹ ≤ max C_dinv 1 + 1 := by
      linarith [le_max_left C_dinv 1]
    have hm := mul_le_mul_of_nonneg_left hle hdet_pos.le
    rw [mul_inv_cancel₀ hdet_pos.ne'] at hm
    dsimp [d_min]
    have hpos_m : 0 < max C_dinv 1 + 1 := by positivity
    exact (inv_le_iff_one_le_mul₀' hpos_m).mpr (by linarith)
  have hof_cont : Continuous (fun M : Fin Ny → Fin Ny → ℝ ↦ Matrix.of M) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  have hdet_ucont : UniformContinuousOn (fun M : Fin Ny → Fin Ny → ℝ ↦ (Matrix.of M).det) C_pi :=
    hC_pi_comp.uniformContinuousOn_of_continuous hof_cont.matrix_det.continuousOn
  obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ := Metric.uniformContinuousOn_iff.mp hdet_ucont
    (d_min / 2) (half_pos hd_min_pos)
  have hadj_cont : Continuous
      (fun M : Fin Ny → Fin Ny → ℝ ↦ matEntrySum (Matrix.of M).adjugate) := by
    refine cont_finset_sum Finset.univ _ fun i _ ↦
      cont_finset_sum Finset.univ _ fun j _ ↦ ?_
    have hentry : Continuous (fun M : Fin Ny → Fin Ny → ℝ ↦ (Matrix.of M).adjugate i j) := by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det ?_
      exact continuous_pi fun r ↦ continuous_pi fun c ↦ by
        simp only [Matrix.updateRow_apply, Matrix.of_apply]
        by_cases hrc : r = j
        · simp [hrc, continuous_const]
        · simp only [hrc, ↓reduceIte]
          exact (continuous_apply c).comp (continuous_apply r)
    exact hentry.abs
  obtain ⟨B_adj0, hB_adj0⟩ := hC_pi_comp.exists_bound_of_continuousOn hadj_cont.continuousOn
  let B_adj : ℝ := max B_adj0 0 + 1
  let δ_T : ℝ := min 1 (δ_m / (2 * (γ_max + 1)))
  have hδ_T_pos : 0 < δ_T := lt_min zero_lt_one (div_pos hδ_m_pos (by positivity))
  let M_inv : ℝ := (2 / d_min) * B_adj + 1
  refine ⟨M_inv, δ_T, by positivity, hδ_T_pos, fun {T_approx} hT_err γ hγ x hx ↦ ?_⟩
  have hT_true_ij : ∀ i j : Fin Ny, |T_true x i j| ≤ max B_T0 0 := by
    intro i j
    have hb := hB_T0 x hx
    rw [Real.norm_eq_abs] at hb
    change |matEntrySum (T_true x)| ≤ B_T0 at hb
    rw [abs_of_nonneg (matEntrySum_nonneg _)] at hb
    have h1 : |T_true x i j| ≤ ∑ c : Fin Ny, |T_true x i c| :=
      Finset.single_le_sum (f := fun c : Fin Ny ↦ |T_true x i c|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ c : Fin Ny, |T_true x i c|) ≤ matEntrySum (T_true x) :=
      Finset.single_le_sum (f := fun r : Fin Ny ↦ ∑ c : Fin Ny, |T_true x r c|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact (h1.trans h2).trans (hb.trans (le_max_left _ _))
  let f_true : Fin Ny → Fin Ny → ℝ := fun i j ↦ (1 - γ • T_true x) i j
  let f_app : Fin Ny → Fin Ny → ℝ := fun i j ↦ (1 - γ • T_approx x) i j
  have hM_true_mem : f_true ∈ C_pi := by
    intro i _ j _
    rw [Set.mem_Icc, ← abs_le]
    dsimp only [f_true]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |γ * T_true x i j| ≤ (γ_max + 1) * (max B_T0 0 + (Ny : ℝ) ^ 2 + 1) := by
      rw [abs_mul, abs_of_nonneg hγ.1]
      exact mul_le_mul (by linarith [hγ.2])
        (by linarith [hT_true_ij i j, sq_nonneg (Ny : ℝ)]) (abs_nonneg _) (by positivity)
    dsimp [R_mat]
    linarith [abs_sub (if i = j then (1 : ℝ) else 0) (γ * T_true x i j)]
  have hM_app_mem : f_app ∈ C_pi := by
    intro i _ j _
    rw [Set.mem_Icc, ← abs_le]
    dsimp only [f_app]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have herr_ij : |T_approx x i j| ≤ max B_T0 0 + 1 := by
      have htri := abs_add_le (T_approx x i j - T_true x i j) (T_true x i j)
      rw [sub_add_cancel] at htri
      linarith [hT_true_ij i j, (hT_err x hx i j).trans (min_le_left _ _)]
    have h2 : |γ * T_approx x i j| ≤ (γ_max + 1) * (max B_T0 0 + (Ny : ℝ) ^ 2 + 1) := by
      rw [abs_mul, abs_of_nonneg hγ.1]
      exact mul_le_mul (by linarith [hγ.2])
        (by linarith [herr_ij, sq_nonneg (Ny : ℝ)]) (abs_nonneg _) (by positivity)
    dsimp [R_mat]
    linarith [abs_sub (if i = j then (1 : ℝ) else 0) (γ * T_approx x i j)]
  have hdist_lt : dist f_app f_true < δ_m := by
    rw [dist_pi_lt_iff hδ_m_pos]
    intro i
    rw [dist_pi_lt_iff hδ_m_pos]
    intro j
    rw [Real.dist_eq]
    dsimp only [f_app, f_true]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (1 : Matrix (Fin Ny) (Fin Ny) ℝ) i j - γ * T_approx x i j -
        ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) i j - γ * T_true x i j) =
      -γ * (T_approx x i j - T_true x i j) by ring, abs_mul, abs_neg, abs_of_nonneg hγ.1]
    have hd_le : δ_T ≤ δ_m / (2 * (γ_max + 1)) := min_le_right _ _
    calc γ * |T_approx x i j - T_true x i j|
        ≤ (γ_max + 1) * (δ_m / (2 * (γ_max + 1))) :=
          mul_le_mul (by linarith [hγ.2]) ((hT_err x hx i j).trans hd_le)
            (abs_nonneg _) (by positivity)
      _ = δ_m / 2 := by field_simp [show (γ_max + 1 : ℝ) ≠ 0 by positivity]
      _ < δ_m := half_lt_self hδ_m_pos
  have hdet_diff := hδ_m _ hM_app_mem _ hM_true_mem hdist_lt
  rw [Real.dist_eq] at hdet_diff
  change |(1 - γ • T_approx x).det - (1 - γ • T_true x).det| < d_min / 2 at hdet_diff
  have hdet_app_ge : d_min / 2 ≤ |(1 - γ • T_approx x).det| := by
    have htri := abs_sub_abs_le_abs_sub (1 - γ • T_true x).det (1 - γ • T_approx x).det
    rw [abs_sub_comm] at htri
    linarith [hd_true_ge γ hγ x hx]
  have hdet_ne : (1 - γ • T_approx x).det ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (half_pos hd_min_pos) hdet_app_ge)
  refine ⟨hdet_ne, ?_⟩
  have hadj_le : matEntrySum (1 - γ • T_approx x).adjugate ≤ B_adj := by
    have hb := hB_adj0 _ hM_app_mem
    rw [Real.norm_eq_abs] at hb
    change |matEntrySum (1 - γ • T_approx x).adjugate| ≤ B_adj0 at hb
    rw [abs_of_nonneg (matEntrySum_nonneg _)] at hb
    dsimp [B_adj]; linarith [le_max_left B_adj0 0]
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hsum_smul : matEntrySum (((1 - γ • T_approx x).det)⁻¹ • (1 - γ • T_approx x).adjugate) =
      |(1 - γ • T_approx x).det|⁻¹ * matEntrySum (1 - γ • T_approx x).adjugate := by
    simp only [matEntrySum, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, Finset.mul_sum]
  rw [hsum_smul]
  have hinv_le : |(1 - γ • T_approx x).det|⁻¹ ≤ 2 / d_min := by
    rw [inv_le_iff_one_le_mul₀' (abs_pos.mpr hdet_ne)]
    calc 1 = (d_min / 2) * (2 / d_min) := by field_simp [hd_min_pos.ne']
      _ ≤ |(1 - γ • T_approx x).det| * (2 / d_min) :=
          mul_le_mul_of_nonneg_right hdet_app_ge (by positivity)
  calc |(1 - γ • T_approx x).det|⁻¹ * matEntrySum (1 - γ • T_approx x).adjugate
      ≤ (2 / d_min) * B_adj :=
        mul_le_mul hinv_le hadj_le (matEntrySum_nonneg _) (by positivity)
    _ ≤ M_inv := by dsimp [M_inv]; linarith

private lemma single_imexStep_consistency_bound {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (hcons : tab.IsFirstOrderConsistent)
    (snf_true snf_app : SchurNormalFormData Nx Ny) (ε : ℝ)
    {R_step R_tube A_tab M_inv M_comp K_rhs C_stage δ_uc η_sub η_step : ℝ}
    (hR_sub : R_step + 1 ≤ R_tube)
    (hA_tab_def : A_tab = ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) +
      ∑ i : Fin s, (|tab.b i| + |tab.β i|) + 1)
    (hM_inv_pos : 0 < M_inv) (hM_comp_pos : 0 < M_comp) (hK_rhs_pos : 0 < K_rhs)
    (hkm : |ε| * M_comp ≤ K_rhs)
    (hC_stage_def : C_stage = (2 * M_inv + 2) * A_tab * K_rhs + 1)
    (hδ_uc_pos : 0 < δ_uc) (hδ_uc_le1 : δ_uc ≤ 1)
    (hη_sub_def : η_sub = η_step / (12 * A_tab * (|ε| + 1))) (hη_step_pos : 0 < η_step)
    (hinv_spec : ∀ γ ∈ Set.Icc (0 : ℝ) A_tab, ∀ x ∈ Metric.closedBall 0 R_tube,
      (1 - γ • snf_app.T x).det ≠ 0 ∧ matEntrySum ((1 - γ • snf_app.T x)⁻¹) ≤ M_inv)
    (hfnl_bd : ∀ x ∈ Metric.closedBall 0 R_tube, ∀ y ∈ Metric.closedBall 0 R_tube,
      ‖snf_app.nonlinearFastRHS x y ε‖ ≤ K_rhs ∧ ‖snf_app.g x y ε‖ ≤ M_comp ∧
      ‖(WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖ ≤ K_rhs)
    (hpt_err : ∀ x ∈ Metric.closedBall 0 R_tube, ∀ y ∈ Metric.closedBall 0 R_tube,
      ‖(WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny)) -
        WithLp.toLp 2 (snf_true.T x *ᵥ y.ofLp)‖ ≤ η_sub ∧
      ‖snf_app.nonlinearFastRHS x y ε - snf_true.nonlinearFastRHS x y ε‖ ≤ η_sub ∧
      ‖snf_app.g x y ε - snf_true.g x y ε‖ ≤ η_sub)
    (huc_T : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube, dist p q < δ_uc →
        ‖(WithLp.toLp 2 (snf_true.T p.1 *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny)) -
          WithLp.toLp 2 (snf_true.T q.1 *ᵥ q.2.ofLp)‖ < η_sub)
    (huc_f : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube, dist p q < δ_uc →
        ‖snf_true.nonlinearFastRHS p.1 p.2 ε - snf_true.nonlinearFastRHS q.1 q.2 ε‖ < η_sub)
    (huc_g : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube, dist p q < δ_uc →
        ‖snf_true.g p.1 p.2 ε - snf_true.g q.1 q.2 ε‖ < η_sub)
    {Δt : ℝ} (hΔt_nn : 0 ≤ Δt) (hΔt_le1 : Δt ≤ 1) (hC_Δt_le : C_stage * Δt ≤ δ_uc / 2)
    (u : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))
    (hux : ‖u.1‖ ≤ R_step) (huy : ‖u.2‖ ≤ R_step) :
    ‖imexStep tab snf_app ε Δt u -
      (u + Δt • (ε • snf_true.g u.1 u.2 ε, snf_true.fastRHS u.1 u.2 ε))‖ ≤
      (η_step / 2) * Δt := by
  obtain ⟨hcons_b, hcons_β⟩ := tab.isFirstOrderConsistent_iff.mp hcons
  have hA_tab_pos : 0 < A_tab := by
    rw [hA_tab_def]
    have h1 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ ∑ i : Fin s, (|tab.b i| + |tab.β i|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hC_Δt_le1 : C_stage * Δt ≤ 1 := hC_Δt_le.trans (by linarith)
  have hu_mem : u ∈ Metric.closedBall 0 R_tube ×ˢ Metric.closedBall 0 R_tube :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
     by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  let stages := imexStages tab snf_app ε Δt u.1 u.2
  have hstage_disp : ∀ i : Fin s,
      ‖(stages i).1 - u.1‖ ≤ C_stage * Δt ∧ ‖(stages i).2 - u.2‖ ≤ C_stage * Δt := by
    suffices hind : ∀ m : ℕ, ∀ idx : Fin s, idx.1 = m →
        ‖(stages idx).1 - u.1‖ ≤ C_stage * Δt ∧ ‖(stages idx).2 - u.2‖ ≤ C_stage * Δt from
      fun i ↦ hind i.1 i rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro idx hidx
      have hprev : ∀ j ∈ Finset.univ.filter (· < idx),
          (stages j).1 ∈ Metric.closedBall 0 R_tube ∧
            (stages j).2 ∈ Metric.closedBall 0 R_tube := by
        intro j hj
        have hj_lt : j.1 < m := by rw [← hidx]; exact (Finset.mem_filter.mp hj).2
        obtain ⟨hxj, hyj⟩ := ih j.1 hj_lt j rfl
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have htri := norm_add_le ((stages j).1 - u.1) u.1
          rw [sub_add_cancel] at htri; linarith
        · rw [Metric.mem_closedBall, dist_zero_right]
          have htri := norm_add_le ((stages j).2 - u.2) u.2
          rw [sub_add_cancel] at htri; linarith
      have hrow_sum_le : (∑ j : Fin s, (|tab.a idx j| + |tab.α idx j|)) ≤ A_tab := by
        have h1 : (∑ j : Fin s, (|tab.a idx j| + |tab.α idx j|)) ≤
            ∑ i' : Fin s, ∑ j : Fin s, (|tab.a i' j| + |tab.α i' j|) :=
          Finset.single_le_sum (f := fun i' : Fin s ↦ ∑ j : Fin s, (|tab.a i' j| + |tab.α i' j|))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ idx)
        have h2 : 0 ≤ ∑ i' : Fin s, (|tab.b i'| + |tab.β i'|) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        rw [hA_tab_def]; linarith
      have hseq := imexStages_eq tab snf_app ε Δt u.1 u.2 idx
      dsimp only at hseq
      have hX_eq : (stages idx).1 = u.1 + (ε * Δt) • ∑ j ∈ Finset.univ.filter (· < idx),
          tab.α idx j • snf_app.g (stages j).1 (stages j).2 ε :=
        congrArg Prod.fst hseq
      have hX_diff : ‖(stages idx).1 - u.1‖ ≤ C_stage * Δt := by
        rw [hX_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hΔt_nn]
        have hsum_le : ‖∑ j ∈ Finset.univ.filter (· < idx),
            tab.α idx j • snf_app.g (stages j).1 (stages j).2 ε‖ ≤ A_tab * M_comp := by
          calc ‖∑ j ∈ Finset.univ.filter (· < idx),
                tab.α idx j • snf_app.g (stages j).1 (stages j).2 ε‖
              ≤ ∑ j ∈ Finset.univ.filter (· < idx), |tab.α idx j| * M_comp := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left
                  (hfnl_bd _ (hprev j hj).1 _ (hprev j hj).2).2.1 (abs_nonneg _)
            _ ≤ (∑ j : Fin s, (|tab.a idx j| + |tab.α idx j|)) * M_comp := by
                rw [← Finset.sum_mul]
                refine mul_le_mul_of_nonneg_right ?_ hM_comp_pos.le
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ abs_nonneg _).trans
                  (Finset.sum_le_sum fun j _ ↦ by linarith [abs_nonneg (tab.a idx j)])
            _ ≤ A_tab * M_comp := mul_le_mul_of_nonneg_right hrow_sum_le hM_comp_pos.le
        calc (|ε| * Δt) * ‖∑ j ∈ Finset.univ.filter (· < idx),
                tab.α idx j • snf_app.g (stages j).1 (stages j).2 ε‖
            ≤ (|ε| * Δt) * (A_tab * M_comp) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (|ε| * M_comp * A_tab) * Δt := by ring
          _ ≤ C_stage * Δt := by
              refine mul_le_mul_of_nonneg_right ?_ hΔt_nn
              rw [hC_stage_def]
              have hm1 : |ε| * M_comp * A_tab ≤ K_rhs * A_tab :=
                mul_le_mul_of_nonneg_right hkm hA_tab_pos.le
              have hm2 : 0 ≤ M_inv * (A_tab * K_rhs) := by positivity
              have hm3 : 0 ≤ A_tab * K_rhs := by positivity
              linarith
      have hXi_mem : (stages idx).1 ∈ Metric.closedBall 0 R_tube := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri := norm_add_le ((stages idx).1 - u.1) u.1
        rw [sub_add_cancel] at htri; linarith
      let γ := Δt * tab.a idx idx
      have hγ_mem : γ ∈ Set.Icc (0 : ℝ) A_tab := by
        refine ⟨mul_nonneg hΔt_nn (tab.ha_diag_nonneg idx), ?_⟩
        have ha_le : tab.a idx idx ≤ A_tab := by
          have h1 : tab.a idx idx ≤ |tab.a idx idx| + |tab.α idx idx| :=
            (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
          have h2 : |tab.a idx idx| + |tab.α idx idx| ≤
              ∑ j : Fin s, (|tab.a idx j| + |tab.α idx j|) :=
            Finset.single_le_sum (f := fun j : Fin s ↦ |tab.a idx j| + |tab.α idx j|)
              (fun _ _ ↦ by positivity) (Finset.mem_univ idx)
          linarith
        calc Δt * tab.a idx idx ≤ 1 * A_tab :=
              mul_le_mul hΔt_le1 ha_le (tab.ha_diag_nonneg idx) zero_le_one
          _ = A_tab := one_mul _
      obtain ⟨hdet_st, hinv_bd⟩ := hinv_spec γ hγ_mem (stages idx).1 hXi_mem
      let M_st := 1 - γ • snf_app.T (stages idx).1
      let sum_st : EuclideanSpace ℝ (Fin Ny) := ∑ j ∈ Finset.univ.filter (· < idx),
        (tab.a idx j • WithLp.toLp 2 (snf_app.T (stages j).1 *ᵥ (stages j).2.ofLp) +
          tab.α idx j • snf_app.nonlinearFastRHS (stages j).1 (stages j).2 ε)
      have hY_eq : (stages idx).2 = WithLp.toLp 2 (M_st⁻¹ *ᵥ (u.2 + Δt • sum_st).ofLp) := by
        have hsnd := congrArg Prod.snd hseq
        dsimp only at hsnd
        rw [← hX_eq] at hsnd
        exact hsnd
      have hY_sub_vec : (stages idx).2 - u.2 =
          WithLp.toLp 2 (M_st⁻¹ *ᵥ (Δt • (sum_st +
            tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp))).ofLp) := by
        have hvec_eq : M_st⁻¹ *ᵥ (u.2 + Δt • sum_st).ofLp - u.2.ofLp =
            M_st⁻¹ *ᵥ (Δt • (sum_st +
              tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp))).ofLp := by
          have hu_id : u.2.ofLp = M_st⁻¹ *ᵥ (M_st *ᵥ u.2.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_st hdet_st.isUnit,
              Matrix.one_mulVec]
          conv_lhs => rhs; rw [hu_id]
          rw [← Matrix.mulVec_sub]
          congr 1
          ext c
          simp only [M_st, γ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        rw [hY_eq]
        ext r
        exact congrFun hvec_eq r
      have hsum_st_le : ‖sum_st +
          tab.a idx idx • (WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp) :
            EuclideanSpace ℝ (Fin Ny))‖ ≤ 2 * A_tab * K_rhs := by
        have h1 : ‖sum_st‖ ≤ A_tab * K_rhs := by
          calc ‖sum_st‖
              ≤ ∑ j ∈ Finset.univ.filter (· < idx),
                  (|tab.a idx j| * K_rhs + |tab.α idx j| * K_rhs) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
                have hb := hfnl_bd _ (hprev j hj).1 _ (hprev j hj).2
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left hb.2.2 (abs_nonneg _)
                · rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)
            _ = (∑ j ∈ Finset.univ.filter (· < idx), (|tab.a idx j| + |tab.α idx j|)) * K_rhs := by
                simp only [← add_mul, Finset.sum_mul]
            _ ≤ A_tab * K_rhs := by
                refine mul_le_mul_of_nonneg_right ?_ hK_rhs_pos.le
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ by positivity).trans hrow_sum_le
        have h2 : ‖tab.a idx idx • (WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp) :
            EuclideanSpace ℝ (Fin Ny))‖ ≤ A_tab * K_rhs := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tab.ha_diag_nonneg idx)]
          have ha_le : tab.a idx idx ≤ A_tab := by
            have ha1 : tab.a idx idx ≤ |tab.a idx idx| + |tab.α idx idx| :=
              (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
            have ha2 : |tab.a idx idx| + |tab.α idx idx| ≤
                ∑ j : Fin s, (|tab.a idx j| + |tab.α idx j|) :=
              Finset.single_le_sum (f := fun j : Fin s ↦ |tab.a idx j| + |tab.α idx j|)
                (fun _ _ ↦ by positivity) (Finset.mem_univ idx)
            linarith
          exact mul_le_mul ha_le (hfnl_bd _ hXi_mem _ hu_mem.2).2.2 (norm_nonneg _) hA_tab_pos.le
        calc ‖sum_st + tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp)‖
            ≤ ‖sum_st‖ + ‖tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp)‖ :=
              norm_add_le _ _
          _ ≤ A_tab * K_rhs + A_tab * K_rhs := add_le_add h1 h2
          _ = 2 * A_tab * K_rhs := by ring
      refine ⟨hX_diff, ?_⟩
      rw [hY_sub_vec]
      calc ‖(WithLp.toLp 2 (M_st⁻¹ *ᵥ (Δt • (sum_st +
              tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp))).ofLp) :
              EuclideanSpace ℝ (Fin Ny))‖
          ≤ matEntrySum M_st⁻¹ *
              ‖Δt • (sum_st +
                tab.a idx idx • WithLp.toLp 2 (snf_app.T (stages idx).1 *ᵥ u.2.ofLp))‖ :=
            norm_toLp_mulVec_le_matEntrySum _ _
        _ ≤ M_inv * (Δt * (2 * A_tab * K_rhs)) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt_nn]
            exact mul_le_mul hinv_bd (mul_le_mul_of_nonneg_left hsum_st_le hΔt_nn)
              (by positivity) hM_inv_pos.le
        _ = (2 * M_inv * A_tab * K_rhs) * Δt := by ring
        _ ≤ C_stage * Δt := by
            refine mul_le_mul_of_nonneg_right ?_ hΔt_nn
            rw [hC_stage_def]
            refine sub_nonneg.mp ?_
            rw [show (2 * M_inv + 2) * A_tab * K_rhs + 1 - 2 * M_inv * A_tab * K_rhs =
              2 * A_tab * K_rhs + 1 by ring]
            positivity
  -- Every stage `(stages i)` lies in `Box_tube` and within `dist < δ_uc` of `u`
  have hst_mem_and_close : ∀ i : Fin s,
      stages i ∈ Metric.closedBall 0 R_tube ×ˢ Metric.closedBall 0 R_tube ∧
      dist (stages i) u < δ_uc := by
    intro i
    obtain ⟨hdx, hdy⟩ := hstage_disp i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le ((stages i).1 - u.1) u.1
      rw [sub_add_cancel] at htri; linarith
    · rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le ((stages i).2 - u.2) u.2
      rw [sub_add_cancel] at htri; linarith
    · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact (max_le hdx hdy).trans_lt (by linarith)
  -- Compare `imexStep` against `(u + Δt • F_true u)` using `hcons` (`∑ b_i = 1`, `∑ β_i = 1`)
  have hslow_diff : ‖(imexStep tab snf_app ε Δt u).1 - (u.1 + (ε * Δt) • snf_true.g u.1 u.2 ε)‖ ≤
      (|ε| * Δt) * (A_tab * (2 * η_sub)) := by
    have hsum_β : (∑ i : Fin s, tab.β i • snf_true.g u.1 u.2 ε) = snf_true.g u.1 u.2 ε := by
      rw [← Finset.sum_smul, hcons_β, one_smul]
    rw [imexStep_fst, ← hsum_β]
    change ‖(u.1 + (ε * Δt) • ∑ i : Fin s, tab.β i • snf_app.g (stages i).1 (stages i).2 ε) -
      (u.1 + (ε * Δt) • ∑ i : Fin s, tab.β i • snf_true.g u.1 u.2 ε)‖ ≤ _
    have hsub : (u.1 + (ε * Δt) • ∑ i : Fin s, tab.β i • snf_app.g (stages i).1 (stages i).2 ε) -
        (u.1 + (ε * Δt) • ∑ i : Fin s, tab.β i • snf_true.g u.1 u.2 ε) =
        (ε * Δt) • ∑ i : Fin s, tab.β i •
          (snf_app.g (stages i).1 (stages i).2 ε - snf_true.g u.1 u.2 ε) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hΔt_nn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ i : Fin s, tab.β i • (snf_app.g (stages i).1 (stages i).2 ε - snf_true.g u.1 u.2 ε)‖
        ≤ ∑ i : Fin s, |tab.β i| * (2 * η_sub) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          obtain ⟨hsm, hsd⟩ := hst_mem_and_close i
          have h1 := (hpt_err (stages i).1 hsm.1 (stages i).2 hsm.2).2.2
          have h2 := (huc_g (stages i) hsm u hu_mem hsd).le
          have hsp : snf_app.g (stages i).1 (stages i).2 ε - snf_true.g u.1 u.2 ε =
              (snf_app.g (stages i).1 (stages i).2 ε - snf_true.g (stages i).1 (stages i).2 ε) +
              (snf_true.g (stages i).1 (stages i).2 ε - snf_true.g u.1 u.2 ε) := by abel
          rw [hsp]
          linarith [norm_add_le
            (snf_app.g (stages i).1 (stages i).2 ε - snf_true.g (stages i).1 (stages i).2 ε)
            (snf_true.g (stages i).1 (stages i).2 ε - snf_true.g u.1 u.2 ε)]
      _ = (∑ i : Fin s, |tab.β i|) * (2 * η_sub) := by rw [← Finset.sum_mul]
      _ ≤ A_tab * (2 * η_sub) := by
          have hη_nn : 0 ≤ 2 * η_sub := by rw [hη_sub_def]; positivity
          refine mul_le_mul_of_nonneg_right ?_ hη_nn
          have h1 : (∑ i : Fin s, |tab.β i|) ≤ ∑ i : Fin s, (|tab.b i| + |tab.β i|) :=
            Finset.sum_le_sum fun i _ ↦ by linarith [abs_nonneg (tab.b i)]
          have h2 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
          rw [hA_tab_def]; linarith
  have hfast_diff : ‖(imexStep tab snf_app ε Δt u).2 - (u.2 + Δt • snf_true.fastRHS u.1 u.2 ε)‖ ≤
      Δt * (A_tab * (2 * η_sub)) := by
    rw [snf_true.fastRHS_eq_add_nonlinear]
    have hsum_b : (∑ i : Fin s, tab.b i • WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp)) =
        WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp) := by
      rw [← Finset.sum_smul, hcons_b, one_smul]
    have hsum_β : (∑ i : Fin s, tab.β i • snf_true.nonlinearFastRHS u.1 u.2 ε) =
        snf_true.nonlinearFastRHS u.1 u.2 ε := by
      rw [← Finset.sum_smul, hcons_β, one_smul]
    rw [imexStep_snd, ← hsum_b, ← hsum_β, ← Finset.sum_add_distrib]
    change ‖(u.2 + Δt • ∑ i : Fin s,
          (tab.b i • WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) +
            tab.β i • snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε)) -
        (u.2 + Δt • ∑ i : Fin s,
          (tab.b i • WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp) +
            tab.β i • snf_true.nonlinearFastRHS u.1 u.2 ε))‖ ≤ _
    have hsub : (u.2 + Δt • ∑ i : Fin s,
          (tab.b i • WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) +
            tab.β i • snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε)) -
        (u.2 + Δt • ∑ i : Fin s,
          (tab.b i • WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp) +
            tab.β i • snf_true.nonlinearFastRHS u.1 u.2 ε)) =
        Δt • ∑ i : Fin s,
          (tab.b i • (WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) -
              WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp)) +
            tab.β i • (snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
              snf_true.nonlinearFastRHS u.1 u.2 ε)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt_nn]
    refine mul_le_mul_of_nonneg_left ?_ hΔt_nn
    calc ‖∑ i : Fin s, _‖
        ≤ ∑ i : Fin s, (|tab.b i| + |tab.β i|) * (2 * η_sub) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          obtain ⟨hsm, hsd⟩ := hst_mem_and_close i
          obtain ⟨hpT, hpf, _⟩ := hpt_err (stages i).1 hsm.1 (stages i).2 hsm.2
          have huT := (huc_T (stages i) hsm u hu_mem hsd).le
          have huf := (huc_f (stages i) hsm u hu_mem hsd).le
          have hb1 : ‖(WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) :
              EuclideanSpace ℝ (Fin Ny)) - WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp)‖ ≤
              2 * η_sub := by
            have hsp : (WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) :
                EuclideanSpace ℝ (Fin Ny)) - WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp) =
                (WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) -
                  WithLp.toLp 2 (snf_true.T (stages i).1 *ᵥ (stages i).2.ofLp)) +
                (WithLp.toLp 2 (snf_true.T (stages i).1 *ᵥ (stages i).2.ofLp) -
                  WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp)) := by abel
            rw [hsp]
            linarith [norm_add_le
              ((WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) :
                  EuclideanSpace ℝ (Fin Ny)) -
                WithLp.toLp 2 (snf_true.T (stages i).1 *ᵥ (stages i).2.ofLp))
              (WithLp.toLp 2 (snf_true.T (stages i).1 *ᵥ (stages i).2.ofLp) -
                WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp))]
          have hb2 : ‖snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
              snf_true.nonlinearFastRHS u.1 u.2 ε‖ ≤ 2 * η_sub := by
            have hsp : snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
                snf_true.nonlinearFastRHS u.1 u.2 ε =
                (snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
                  snf_true.nonlinearFastRHS (stages i).1 (stages i).2 ε) +
                (snf_true.nonlinearFastRHS (stages i).1 (stages i).2 ε -
                  snf_true.nonlinearFastRHS u.1 u.2 ε) := by abel
            rw [hsp]
            linarith [norm_add_le
              (snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
                snf_true.nonlinearFastRHS (stages i).1 (stages i).2 ε)
              (snf_true.nonlinearFastRHS (stages i).1 (stages i).2 ε -
                snf_true.nonlinearFastRHS u.1 u.2 ε)]
          have htri := norm_add_le
            (tab.b i • ((WithLp.toLp 2 (snf_app.T (stages i).1 *ᵥ (stages i).2.ofLp) :
                EuclideanSpace ℝ (Fin Ny)) - WithLp.toLp 2 (snf_true.T u.1 *ᵥ u.2.ofLp)))
            (tab.β i • (snf_app.nonlinearFastRHS (stages i).1 (stages i).2 ε -
              snf_true.nonlinearFastRHS u.1 u.2 ε))
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
          have hm1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg (tab.b i))
          have hm2 := mul_le_mul_of_nonneg_left hb2 (abs_nonneg (tab.β i))
          linarith
      _ = (∑ i : Fin s, (|tab.b i| + |tab.β i|)) * (2 * η_sub) := by rw [← Finset.sum_mul]
      _ ≤ A_tab * (2 * η_sub) := by
          have hη_nn : 0 ≤ 2 * η_sub := by rw [hη_sub_def]; positivity
          refine mul_le_mul_of_nonneg_right ?_ hη_nn
          have h2 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
          rw [hA_tab_def]; linarith
  -- Combine slow and fast components in `Prod` norm (`max`)
  rw [Prod.norm_def]
  have h1_rew : ((u + Δt • (ε • snf_true.g u.1 u.2 ε, snf_true.fastRHS u.1 u.2 ε)).1) =
      u.1 + (ε * Δt) • snf_true.g u.1 u.2 ε := by simp [mul_comm Δt ε, smul_smul]
  have h2_rew : ((u + Δt • (ε • snf_true.g u.1 u.2 ε, snf_true.fastRHS u.1 u.2 ε)).2) =
      u.2 + Δt • snf_true.fastRHS u.1 u.2 ε := rfl
  change max ‖(imexStep tab snf_app ε Δt u).1 -
      (u + Δt • (ε • snf_true.g u.1 u.2 ε, snf_true.fastRHS u.1 u.2 ε)).1‖
    ‖(imexStep tab snf_app ε Δt u).2 -
      (u + Δt • (ε • snf_true.g u.1 u.2 ε, snf_true.fastRHS u.1 u.2 ε)).2‖ ≤ _
  rw [h1_rew, h2_rew]
  have hcap : (|ε| + 1) * A_tab * (2 * η_sub) ≤ η_step / 2 := by
    rw [hη_sub_def]
    have hden_pos : 0 < 12 * A_tab * (|ε| + 1) := by positivity
    have heq : (|ε| + 1) * A_tab * (2 * (η_step / (12 * A_tab * (|ε| + 1)))) = η_step / 6 := by
      field_simp [hA_tab_pos.ne', (show |ε| + 1 ≠ 0 by positivity)]
      ring
    linarith
  have hη_nn : 0 ≤ 2 * η_sub := by rw [hη_sub_def]; positivity
  refine max_le ?_ ?_
  · calc ‖(imexStep tab snf_app ε Δt u).1 - (u.1 + (ε * Δt) • snf_true.g u.1 u.2 ε)‖
        ≤ (|ε| * A_tab * (2 * η_sub)) * Δt := by linarith
      _ ≤ ((|ε| + 1) * A_tab * (2 * η_sub)) * Δt := by
          refine mul_le_mul_of_nonneg_right ?_ hΔt_nn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hA_tab_pos.le) hη_nn
      _ ≤ (η_step / 2) * Δt := mul_le_mul_of_nonneg_right hcap hΔt_nn
  · calc ‖(imexStep tab snf_app ε Δt u).2 - (u.2 + Δt • snf_true.fastRHS u.1 u.2 ε)‖
        ≤ (1 * A_tab * (2 * η_sub)) * Δt := by linarith
      _ ≤ ((|ε| + 1) * A_tab * (2 * η_sub)) * Δt := by
          refine mul_le_mul_of_nonneg_right ?_ hΔt_nn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ε]) hA_tab_pos.le) hη_nn
      _ ≤ (η_step / 2) * Δt := mul_le_mul_of_nonneg_right hcap hΔt_nn

private lemma approx_snf_bounds_and_errors {Nx Ny : ℕ}
    (snf_true snf_app : SchurNormalFormData Nx Ny) (ε : ℝ)
    {R_tube B_T0 B_B0 B_C0 B_g0 B_F0 M_comp K_rhs scale_err η_sub δ_model : ℝ}
    (hR_tube_pos : 0 < R_tube)
    (hM_comp_def : M_comp = max B_T0 0 + max B_B0 0 + max B_C0 0 + max B_g0 0 + (Ny : ℝ) ^ 2 + 2)
    (hM_comp_pos : 0 < M_comp)
    (hK_rhs_def : K_rhs = (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1)
    (hscale_def : scale_err = ((Ny : ℝ) ^ 2 + 1) * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1))
    (hscale_pos : 0 < scale_err)
    (hδ_model_pos : 0 < δ_model) (hdm1 : δ_model ≤ 1) (hdm_sub : δ_model ≤ η_sub / scale_err)
    (hB_T0 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube,
      matEntrySum (snf_true.T x) ≤ B_T0)
    (hB_B0 : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube, ‖snf_true.B p.1 p.2 ε‖ ≤ B_B0)
    (hB_C0 : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      matEntrySum (snf_true.C p.1 p.2 ε) ≤ B_C0)
    (hB_g0 : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube, ‖snf_true.g p.1 p.2 ε‖ ≤ B_g0)
    (hT_app : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube, ∀ i j : Fin Ny,
      |snf_app.T x i j - snf_true.T x i j| ≤ δ_model)
    (hBCg_app : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ‖snf_app.B x y ε - snf_true.B x y ε‖ ≤ δ_model ∧
      (∀ i j : Fin Ny, |snf_app.C x y ε i j - snf_true.C x y ε i j| ≤ δ_model) ∧
      ‖snf_app.g x y ε - snf_true.g x y ε‖ ≤ δ_model) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
        ‖snf_app.nonlinearFastRHS x y ε‖ ≤ K_rhs ∧ ‖snf_app.g x y ε‖ ≤ M_comp ∧
        ‖(WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖ ≤ K_rhs) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
        ‖(WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny)) -
          WithLp.toLp 2 (snf_true.T x *ᵥ y.ofLp)‖ ≤ η_sub ∧
        ‖snf_app.nonlinearFastRHS x y ε - snf_true.nonlinearFastRHS x y ε‖ ≤ η_sub ∧
        ‖snf_app.g x y ε - snf_true.g x y ε‖ ≤ η_sub) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    have hp : (x, y) ∈ Metric.closedBall 0 R_tube ×ˢ Metric.closedBall 0 R_tube := ⟨hx, hy⟩
    have hy_r : ‖y‖ ≤ R_tube := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    obtain ⟨hB_err, hC_err, hg_err⟩ := hBCg_app x hx y hy
    have hT_sum : matEntrySum (snf_app.T x) ≤ M_comp := by
      have hb := hB_T0 x hx
      have h1 : matEntrySum (snf_app.T x) ≤
          matEntrySum (snf_true.T x) + ∑ _i : Fin Ny, ∑ _j : Fin Ny, (1 : ℝ) := by
        dsimp [matEntrySum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri := abs_add_le (snf_app.T x i j - snf_true.T x i j) (snf_true.T x i j)
        rw [sub_add_cancel] at htri
        linarith [(hT_app x hx i j).trans hdm1]
      have hsq : matEntrySum (snf_app.T x) ≤ matEntrySum (snf_true.T x) + (Ny : ℝ) ^ 2 := by
        simpa [sq] using h1
      rw [hM_comp_def]
      linarith [hb.trans (le_max_left B_T0 0), le_max_right B_B0 0, le_max_right B_C0 0,
        le_max_right B_g0 0]
    have hB_norm : ‖snf_app.B x y ε‖ ≤ M_comp := by
      have hb := hB_B0 (x, y) hp
      have htri := norm_add_le (snf_app.B x y ε - snf_true.B x y ε) (snf_true.B x y ε)
      rw [sub_add_cancel] at htri
      rw [hM_comp_def]
      linarith [hb.trans (le_max_left B_B0 0), hB_err.trans hdm1, le_max_right B_T0 0,
        le_max_right B_C0 0, le_max_right B_g0 0, sq_nonneg (Ny : ℝ)]
    have hC_sum : matEntrySum (snf_app.C x y ε) ≤ M_comp := by
      have hb := hB_C0 (x, y) hp
      have h1 : matEntrySum (snf_app.C x y ε) ≤
          matEntrySum (snf_true.C x y ε) + ∑ _i : Fin Ny, ∑ _j : Fin Ny, (1 : ℝ) := by
        dsimp [matEntrySum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have htri := abs_add_le (snf_app.C x y ε i j - snf_true.C x y ε i j)
          (snf_true.C x y ε i j)
        rw [sub_add_cancel] at htri
        linarith [(hC_err i j).trans hdm1]
      have hsq : matEntrySum (snf_app.C x y ε) ≤
          matEntrySum (snf_true.C x y ε) + (Ny : ℝ) ^ 2 := by
        simpa [sq] using h1
      rw [hM_comp_def]
      linarith [hb.trans (le_max_left B_C0 0), le_max_right B_T0 0, le_max_right B_B0 0,
        le_max_right B_g0 0]
    have hg_norm : ‖snf_app.g x y ε‖ ≤ M_comp := by
      have hb := hB_g0 (x, y) hp
      have htri := norm_add_le (snf_app.g x y ε - snf_true.g x y ε) (snf_true.g x y ε)
      rw [sub_add_cancel] at htri
      rw [hM_comp_def]
      linarith [hb.trans (le_max_left B_g0 0), hg_err.trans hdm1, le_max_right B_T0 0,
        le_max_right B_B0 0, le_max_right B_C0 0, sq_nonneg (Ny : ℝ)]
    have hB_yy : ‖snf_app.B x y ε y y‖ ≤ M_comp * R_tube ^ 2 := by
      calc ‖snf_app.B x y ε y y‖
          ≤ (‖snf_app.B x y ε‖ * ‖y‖) * ‖y‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y))
        _ ≤ (M_comp * R_tube) * R_tube :=
            mul_le_mul (mul_le_mul hB_norm hy_r (norm_nonneg _) hM_comp_pos.le) hy_r
              (norm_nonneg _) (by positivity)
        _ = M_comp * R_tube ^ 2 := by ring
    have hC_y : ‖ε • (WithLp.toLp 2 (snf_app.C x y ε *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖ ≤
        |ε| * M_comp * R_tube := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ε| * ‖(WithLp.toLp 2 (snf_app.C x y ε *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖
          ≤ |ε| * (matEntrySum (snf_app.C x y ε) * ‖y‖) :=
            mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le_matEntrySum _ _) (abs_nonneg _)
        _ ≤ |ε| * (M_comp * R_tube) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hC_sum hy_r (norm_nonneg _) hM_comp_pos.le) (abs_nonneg _)
        _ = |ε| * M_comp * R_tube := by ring
    refine ⟨?_, hg_norm, ?_⟩
    · rw [SchurNormalFormData.nonlinearFastRHS_def]
      calc ‖snf_app.B x y ε y y +
              ε • (WithLp.toLp 2 (snf_app.C x y ε *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖
          ≤ M_comp * R_tube ^ 2 + |ε| * M_comp * R_tube :=
            (norm_add_le _ _).trans (add_le_add hB_yy hC_y)
        _ ≤ K_rhs := by
            rw [hK_rhs_def]
            refine sub_nonneg.mp ?_
            rw [show (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1 -
                (M_comp * R_tube ^ 2 + |ε| * M_comp * R_tube) =
              |ε| * M_comp * R_tube ^ 2 + |ε| * M_comp + M_comp * R_tube + M_comp +
                max B_F0 0 + 1 by ring]
            positivity
    · calc ‖(WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖
          ≤ matEntrySum (snf_app.T x) * ‖y‖ := norm_toLp_mulVec_le_matEntrySum _ _
        _ ≤ M_comp * R_tube := mul_le_mul hT_sum hy_r (norm_nonneg _) hM_comp_pos.le
        _ ≤ K_rhs := by
            rw [hK_rhs_def]
            refine sub_nonneg.mp ?_
            rw [show (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1 -
                M_comp * R_tube =
              |ε| * M_comp * (R_tube ^ 2 + R_tube + 1) + M_comp * R_tube ^ 2 + M_comp +
                max B_F0 0 + 1 by ring]
            positivity
  · intro x hx y hy
    have hy_r : ‖y‖ ≤ R_tube := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
    obtain ⟨hB_err, hC_err, hg_err⟩ := hBCg_app x hx y hy
    have hT_sub : matEntrySum (snf_app.T x - snf_true.T x) ≤ (Ny : ℝ) ^ 2 * δ_model := by
      have h1 : matEntrySum (snf_app.T x - snf_true.T x) ≤
          ∑ _i : Fin Ny, ∑ _j : Fin Ny, δ_model :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa [Matrix.sub_apply] using hT_app x hx i j
      simpa [sq, mul_assoc] using h1
    have hC_sub : matEntrySum (snf_app.C x y ε - snf_true.C x y ε) ≤ (Ny : ℝ) ^ 2 * δ_model := by
      have h1 : matEntrySum (snf_app.C x y ε - snf_true.C x y ε) ≤
          ∑ _i : Fin Ny, ∑ _j : Fin Ny, δ_model :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa [Matrix.sub_apply] using hC_err i j
      simpa [sq, mul_assoc] using h1
    refine ⟨?_, ?_, ?_⟩
    · have hvec : (WithLp.toLp 2 (snf_app.T x *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny)) -
          WithLp.toLp 2 (snf_true.T x *ᵥ y.ofLp) =
          WithLp.toLp 2 ((snf_app.T x - snf_true.T x) *ᵥ y.ofLp) := by
        ext i; simp [Matrix.sub_mulVec]
      rw [hvec]
      calc ‖(WithLp.toLp 2 ((snf_app.T x - snf_true.T x) *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin Ny))‖
          ≤ ((Ny : ℝ) ^ 2 * δ_model) * R_tube :=
            (norm_toLp_mulVec_le_matEntrySum _ _).trans
              (mul_le_mul hT_sub hy_r (norm_nonneg _) (by positivity))
        _ ≤ scale_err * δ_model := by
            rw [hscale_def]
            refine sub_nonneg.mp ?_
            rw [show ((Ny : ℝ) ^ 2 + 1) * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1) * δ_model -
                (Ny : ℝ) ^ 2 * δ_model * R_tube =
              ((Ny : ℝ) ^ 2 * (R_tube ^ 2 + |ε| * R_tube + 1) +
                (R_tube ^ 2 + (|ε| + 1) * R_tube + 1)) * δ_model by ring]
            positivity
        _ ≤ scale_err * (η_sub / scale_err) := mul_le_mul_of_nonneg_left hdm_sub hscale_pos.le
        _ = η_sub := mul_div_cancel₀ _ hscale_pos.ne'
    · have hsplit : snf_app.nonlinearFastRHS x y ε - snf_true.nonlinearFastRHS x y ε =
          (snf_app.B x y ε - snf_true.B x y ε) y y +
          ε • (WithLp.toLp 2 ((snf_app.C x y ε - snf_true.C x y ε) *ᵥ y.ofLp) :
            EuclideanSpace ℝ (Fin Ny)) := by
        rw [SchurNormalFormData.nonlinearFastRHS_def, SchurNormalFormData.nonlinearFastRHS_def]
        ext i
        simp [Matrix.sub_mulVec]
        ring
      rw [hsplit]
      have h1 : ‖(snf_app.B x y ε - snf_true.B x y ε) y y‖ ≤ δ_model * R_tube ^ 2 := by
        calc ‖(snf_app.B x y ε - snf_true.B x y ε) y y‖
            ≤ (‖snf_app.B x y ε - snf_true.B x y ε‖ * ‖y‖) * ‖y‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg y))
          _ ≤ (δ_model * R_tube) * R_tube :=
              mul_le_mul (mul_le_mul hB_err hy_r (norm_nonneg _) hδ_model_pos.le) hy_r
                (norm_nonneg _) (by positivity)
          _ = δ_model * R_tube ^ 2 := by ring
      have h2 : ‖ε • (WithLp.toLp 2 ((snf_app.C x y ε - snf_true.C x y ε) *ᵥ y.ofLp) :
          EuclideanSpace ℝ (Fin Ny))‖ ≤ |ε| * ((Ny : ℝ) ^ 2 * δ_model) * R_tube := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |ε| * ‖(WithLp.toLp 2 ((snf_app.C x y ε - snf_true.C x y ε) *ᵥ y.ofLp) :
              EuclideanSpace ℝ (Fin Ny))‖
            ≤ |ε| * (((Ny : ℝ) ^ 2 * δ_model) * R_tube) :=
              mul_le_mul_of_nonneg_left ((norm_toLp_mulVec_le_matEntrySum _ _).trans
                (mul_le_mul hC_sub hy_r (norm_nonneg _) (by positivity))) (abs_nonneg _)
          _ = |ε| * ((Ny : ℝ) ^ 2 * δ_model) * R_tube := by ring
      calc ‖(snf_app.B x y ε - snf_true.B x y ε) y y +
              ε • (WithLp.toLp 2 ((snf_app.C x y ε - snf_true.C x y ε) *ᵥ y.ofLp) :
                EuclideanSpace ℝ (Fin Ny))‖
          ≤ δ_model * R_tube ^ 2 + |ε| * ((Ny : ℝ) ^ 2 * δ_model) * R_tube :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ scale_err * δ_model := by
            rw [hscale_def]
            refine sub_nonneg.mp ?_
            rw [show ((Ny : ℝ) ^ 2 + 1) * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1) * δ_model -
                (δ_model * R_tube ^ 2 + |ε| * ((Ny : ℝ) ^ 2 * δ_model) * R_tube) =
              ((Ny : ℝ) ^ 2 * (R_tube ^ 2 + R_tube + 1) + (|ε| + 1) * R_tube + 1) * δ_model
              by ring]
            positivity
        _ ≤ scale_err * (η_sub / scale_err) := mul_le_mul_of_nonneg_left hdm_sub hscale_pos.le
        _ = η_sub := mul_div_cancel₀ _ hscale_pos.ne'
    · calc ‖snf_app.g x y ε - snf_true.g x y ε‖
          ≤ δ_model := hg_err
        _ ≤ scale_err * δ_model := by
            have h1 : 1 ≤ scale_err := by
              rw [hscale_def]
              refine sub_nonneg.mp ?_
              rw [show ((Ny : ℝ) ^ 2 + 1) * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1) - 1 =
                (Ny : ℝ) ^ 2 * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1) +
                  R_tube ^ 2 + (|ε| + 1) * R_tube by ring]
              positivity
            calc δ_model = 1 * δ_model := (one_mul _).symm
              _ ≤ scale_err * δ_model := mul_le_mul_of_nonneg_right h1 hδ_model_pos.le
        _ ≤ scale_err * (η_sub / scale_err) := mul_le_mul_of_nonneg_left hdm_sub hscale_pos.le
        _ = η_sub := mul_div_cancel₀ _ hscale_pos.ne'

private lemma true_trajectory_euler_error {Nx Ny : ℕ}
    (snf_true : SchurNormalFormData Nx Ny) (ε : ℝ)
    {t₀ tf R_tube L_rhs K_rhs η_step : ℝ}
    (hL_rhs_pos : 0 < L_rhs) (hK_rhs_pos : 0 < K_rhs) (hη_step_pos : 0 < η_step)
    (hF_lip : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ∀ q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ‖((ε • snf_true.g p.1 p.2 ε, snf_true.fastRHS p.1 p.2 ε) :
          EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) -
        (ε • snf_true.g q.1 q.2 ε, snf_true.fastRHS q.1 q.2 ε)‖ ≤ L_rhs * ‖p - q‖)
    (hF_norm_le : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube,
      ‖((ε • snf_true.g p.1 p.2 ε, snf_true.fastRHS p.1 p.2 ε) :
          EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny))‖ ≤ K_rhs)
    {x_tr : ℝ → EuclideanSpace ℝ (Fin Nx)} {y_tr : ℝ → EuclideanSpace ℝ (Fin Ny)}
    (htraj : snf_true.IsFastTrajectory ε x_tr y_tr (Set.Icc t₀ tf))
    (htr_tube : ∀ τ ∈ Set.Icc t₀ tf,
      (x_tr τ, y_tr τ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube)
    {t_k t_k1 : ℝ} (ht_sub : Set.Icc t_k t_k1 ⊆ Set.Icc t₀ tf)
    (hle : t_k ≤ t_k1) (hΔt_small : t_k1 - t_k ≤ η_step / (4 * L_rhs * K_rhs + 1)) :
    let Δt := t_k1 - t_k
    ‖(x_tr t_k1, y_tr t_k1) -
      ((x_tr t_k, y_tr t_k) +
        Δt • (ε • snf_true.g (x_tr t_k) (y_tr t_k) ε,
          snf_true.fastRHS (x_tr t_k) (y_tr t_k) ε))‖ ≤ (η_step / 2) * Δt := by
  intro Δt
  have hΔt_nn : 0 ≤ Δt := sub_nonneg.mpr hle
  let F_true (p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
    (ε • snf_true.g p.1 p.2 ε, snf_true.fastRHS p.1 p.2 ε)
  let z_tr (τ : ℝ) : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) := (x_tr τ, y_tr τ)
  have hz_in_box : ∀ τ ∈ Set.Icc t_k t_k1,
      z_tr τ ∈ Metric.closedBall 0 R_tube ×ˢ Metric.closedBall 0 R_tube :=
    fun τ hτ ↦ htr_tube τ (ht_sub hτ)
  have hz_deriv : ∀ τ ∈ Set.Icc t_k t_k1,
      HasDerivWithinAt z_tr (F_true (z_tr τ)) (Set.Icc t_k t_k1) τ := by
    intro τ hτ
    obtain ⟨hdx, hdy⟩ := htraj τ (ht_sub hτ)
    simpa [z_tr, F_true] using
      (hdx.hasFDerivAt.prodMk hdy.hasFDerivAt).hasDerivAt.hasDerivWithinAt
  have hz_disp : ∀ τ ∈ Set.Icc t_k t_k1, ‖z_tr τ - z_tr t_k‖ ≤ K_rhs * Δt := by
    intro τ hτ
    have hd_sub : ∀ s_t ∈ Set.Icc t_k τ,
        HasDerivWithinAt z_tr (F_true (z_tr s_t)) (Set.Icc t_k τ) s_t :=
      fun s_t hs_t ↦ (hz_deriv s_t ⟨hs_t.1, hs_t.2.trans hτ.2⟩).mono
        (Set.Icc_subset_Icc_right hτ.2)
    have hb_sub : ∀ s_t ∈ Set.Icc t_k τ, ‖F_true (z_tr s_t)‖ ≤ K_rhs :=
      fun s_t hs_t ↦ hF_norm_le _ (hz_in_box s_t ⟨hs_t.1, hs_t.2.trans hτ.2⟩)
    have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_sub hb_sub
      (convex_Icc _ _) ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_left (by dsimp [Δt]; linarith [hτ.2]) hK_rhs_pos.le)
  let g_rem (τ : ℝ) := z_tr τ - z_tr t_k - (τ - t_k) • F_true (z_tr t_k)
  have hg0 : g_rem t_k = 0 := by simp [g_rem]
  have hg_d : ∀ τ ∈ Set.Icc t_k t_k1,
      HasDerivWithinAt g_rem (F_true (z_tr τ) - F_true (z_tr t_k)) (Set.Icc t_k t_k1) τ := by
    intro τ hτ
    have hd_lin : HasDerivAt (fun r : ℝ ↦ (r - t_k) • F_true (z_tr t_k))
        (F_true (z_tr t_k)) τ := by
      simpa using ((hasDerivAt_id τ).sub_const t_k).smul_const (F_true (z_tr t_k))
    exact ((hz_deriv τ hτ).sub_const _).sub hd_lin.hasDerivWithinAt
  have hg_bd : ∀ τ ∈ Set.Icc t_k t_k1,
      ‖F_true (z_tr τ) - F_true (z_tr t_k)‖ ≤ L_rhs * K_rhs * Δt := by
    intro τ hτ
    calc ‖F_true (z_tr τ) - F_true (z_tr t_k)‖
        ≤ L_rhs * ‖z_tr τ - z_tr t_k‖ := hF_lip _ (hz_in_box τ hτ) _ (hz_in_box _ ⟨le_rfl, hle⟩)
      _ ≤ L_rhs * (K_rhs * Δt) := mul_le_mul_of_nonneg_left (hz_disp τ hτ) hL_rhs_pos.le
      _ = L_rhs * K_rhs * Δt := by ring
  have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_bd
    (convex_Icc _ _) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [hg0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hΔt_nn] at hm2
  have hrew : g_rem t_k1 = (x_tr t_k1, y_tr t_k1) -
      ((x_tr t_k, y_tr t_k) + Δt • F_true (x_tr t_k, y_tr t_k)) := by
    refine Prod.ext ?_ ?_ <;> dsimp [g_rem, z_tr, Δt] <;> abel
  rw [← hrew]
  have hlk_le : L_rhs * K_rhs * Δt ≤ η_step / 2 := by
    have hm := mul_le_mul_of_nonneg_left hΔt_small (by positivity : 0 ≤ L_rhs * K_rhs)
    have hden_pos : 0 < 4 * L_rhs * K_rhs + 1 := by positivity
    have hlt : L_rhs * K_rhs * (η_step / (4 * L_rhs * K_rhs + 1)) ≤ η_step / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos two_pos]
      nlinarith [hη_step_pos, mul_pos hL_rhs_pos hK_rhs_pos]
    exact hm.trans hlt
  exact hm2.trans (mul_le_mul_of_nonneg_right hlk_le hΔt_nn)

/-- **Perturbed IMEX Rollout Approximation Theorem**: given a consistent `IMEXButcherTableau`, a
$C^1$ `SchurNormalFormData` `snf_true` with Hurwitz-stable $T(x)$, and any family of trajectories
$(x(t), y(t))$ on $[t_0, t_f]$ remaining inside a compact box $K_x \times K_y$, for every error
tolerance $\varepsilon_{\mathrm{out}} > 0$ there exist a tube radius $R_{\mathrm{tube}} > 0$, a
component perturbation threshold $\delta_{\mathrm{model}} > 0$, an initial-error threshold
$\delta_{\mathrm{init}} > 0$, and a step-size threshold $\delta_t > 0$ such that every approximate
model `snf_app` within $\delta_{\mathrm{model}}$ on the tube, every initial condition within
$\delta_{\mathrm{init}}$ of $(x(t_0), y(t_0))$, and every monotone grid with $\max_n \Delta t_n <
\delta_t$ satisfies $\|(x_n, y_n) - (x(t_n), y(t_n))\| < \varepsilon_{\mathrm{out}}$ for all
$n$. -/
theorem imexRollout_approx_trajectory {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (hcons : tab.IsFirstOrderConsistent)
    (snf_true : SchurNormalFormData Nx Ny) (ε : ℝ)
    {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {Kx : Set (EuclideanSpace ℝ (Fin Nx))} (hKx : IsCompact Kx)
    {Ky : Set (EuclideanSpace ℝ (Fin Ny))} (hKy : IsCompact Ky)
    (hT_hurw : ∀ x : EuclideanSpace ℝ (Fin Nx), (snf_true.T x).IsHurwitzStable)
    (hT_cd : ∀ i j : Fin Ny, ContDiff ℝ 1 (fun x ↦ snf_true.T x i j))
    (hB_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf_true.B p.1 p.2 ε))
    (hC_cd : ∀ i j : Fin Ny, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ snf_true.C p.1 p.2 ε i j))
    (hg_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf_true.g p.1 p.2 ε))
    {ε_out : ℝ} (hε_out : 0 < ε_out) :
    ∃ (R_tube δ_model δ_init δ_t : ℝ),
      0 < R_tube ∧ 0 < δ_model ∧ 0 < δ_init ∧ 0 < δ_t ∧
      (Kx ⊆ Metric.closedBall 0 R_tube ∧ Ky ⊆ Metric.closedBall 0 R_tube) ∧
      ∀ (snf_app : SchurNormalFormData Nx Ny),
        (∀ x ∈ Metric.closedBall 0 R_tube, ∀ i j : Fin Ny,
          |snf_app.T x i j - snf_true.T x i j| ≤ δ_model) →
        (∀ x ∈ Metric.closedBall 0 R_tube, ∀ y ∈ Metric.closedBall 0 R_tube,
          ‖snf_app.B x y ε - snf_true.B x y ε‖ ≤ δ_model ∧
          (∀ i j : Fin Ny, |snf_app.C x y ε i j - snf_true.C x y ε i j| ≤ δ_model) ∧
          ‖snf_app.g x y ε - snf_true.g x y ε‖ ≤ δ_model) →
      ∀ (x_tr : ℝ → EuclideanSpace ℝ (Fin Nx)) (y_tr : ℝ → EuclideanSpace ℝ (Fin Ny)),
        snf_true.IsFastTrajectory ε x_tr y_tr (Set.Icc t₀ tf) →
        (∀ τ ∈ Set.Icc t₀ tf, x_tr τ ∈ Kx ∧ y_tr τ ∈ Ky) →
      ∀ (xy₀ : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)),
        ‖xy₀ - (x_tr t₀, y_tr t₀)‖ < δ_init →
      ∀ {Nt : ℕ} (t : Fin (Nt + 1) → ℝ),
        t 0 = t₀ → t (Fin.last Nt) = tf →
        (∀ n : Fin Nt, t n.castSucc ≤ t n.succ ∧ t n.succ - t n.castSucc < δ_t) →
      ∀ n : Fin (Nt + 1),
        ‖imexRollout tab snf_app ε t xy₀ n - (x_tr (t n), y_tr (t n))‖ < ε_out := by
  obtain ⟨Rx0, hKx_sub⟩ := hKx.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin Nx))
  obtain ⟨Ry0, hKy_sub⟩ := hKy.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin Ny))
  let R_base : ℝ := max (max Rx0 Ry0) 0
  let R_step : ℝ := R_base + 1
  let R_tube : ℝ := R_base + 2
  have hR_tube_pos : 0 < R_tube := by dsimp [R_tube, R_base]; positivity
  have hKx_in_base : ∀ x ∈ Kx, ‖x‖ ≤ R_base := fun x hx ↦ by
    have hm := hKx_sub hx; rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans ((le_max_left Rx0 Ry0).trans (le_max_left _ 0))
  have hKy_in_base : ∀ y ∈ Ky, ‖y‖ ≤ R_base := fun y hy ↦ by
    have hm := hKy_sub hy; rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hm.trans ((le_max_right Rx0 Ry0).trans (le_max_left _ 0))
  have hKx_in_tube : Kx ⊆ Metric.closedBall 0 R_tube := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R_tube]; linarith [hKx_in_base x hx]
  have hKy_in_tube : Ky ⊆ Metric.closedBall 0 R_tube := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R_tube]; linarith [hKy_in_base y hy]
  let Box_tube := Metric.closedBall (0 : EuclideanSpace ℝ (Fin Nx)) R_tube ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin Ny)) R_tube
  have hBox_comp : IsCompact Box_tube :=
    (ProperSpace.isCompact_closedBall 0 R_tube).prod (ProperSpace.isCompact_closedBall 0 R_tube)
  let F_true (p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny)) :
      EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) :=
    (ε • snf_true.g p.1 p.2 ε, snf_true.fastRHS p.1 p.2 ε)
  have hproj_cd : ∀ j : Fin Ny,
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ p.2.ofLp j) :=
    fun j ↦ ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin Ny) →L[ℝ] ℝ).contDiff
      (n := 1)).comp contDiff_snd
  have hT_vec_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        (WithLp.toLp 2 (snf_true.T p.1 *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny))) := by
    have hsum_eq : (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        (WithLp.toLp 2 (snf_true.T p.1 *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny))) =
        fun p ↦ ∑ i : Fin Ny, ∑ j : Fin Ny,
          (snf_true.T p.1 i j * p.2.ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
      ext p i
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply, Matrix.mulVec, dotProduct]
    rw [hsum_eq]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.T p.1 i j) := (hT_cd i j).comp contDiff_fst
    exact (h1.mul (hproj_cd j)).smul contDiff_const
  have hC_vec_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        (WithLp.toLp 2 (snf_true.C p.1 p.2 ε *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny))) := by
    have hsum_eq : (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        (WithLp.toLp 2 (snf_true.C p.1 p.2 ε *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny))) =
        fun p ↦ ∑ i : Fin Ny, ∑ j : Fin Ny,
          (snf_true.C p.1 p.2 ε i j * p.2.ofLp j) • EuclideanSpace.single i (1 : ℝ) := by
      ext p i
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply, Matrix.mulVec, dotProduct]
    rw [hsum_eq]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    exact ((hC_cd i j).mul (hproj_cd j)).smul contDiff_const
  have hB_app_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.B p.1 p.2 ε p.2 p.2) :=
    (hB_cd.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hfnl_cd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.nonlinearFastRHS p.1 p.2 ε) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.nonlinearFastRHS p.1 p.2 ε) =
        fun p ↦ snf_true.B p.1 p.2 ε p.2 p.2 +
          ε • WithLp.toLp 2 (snf_true.C p.1 p.2 ε *ᵥ p.2.ofLp) :=
      funext fun p ↦ snf_true.nonlinearFastRHS_def p.1 p.2 ε
    rw [heq]
    exact hB_app_cd.add (hC_vec_cd.const_smul ε)
  have hF_cd : ContDiff ℝ 1 F_true := by
    refine ContDiff.prodMk (hg_cd.const_smul ε) ?_
    have heq : (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.fastRHS p.1 p.2 ε) =
        fun p ↦ WithLp.toLp 2 (snf_true.T p.1 *ᵥ p.2.ofLp) + snf_true.nonlinearFastRHS p.1 p.2 ε :=
      funext fun p ↦ snf_true.fastRHS_eq_add_nonlinear p.1 p.2 ε
    rw [show (fun p ↦ (F_true p).2) = fun p ↦ snf_true.fastRHS p.1 p.2 ε from rfl, heq]
    exact hT_vec_cd.add hfnl_cd
  obtain ⟨L_raw, hL_raw⟩ := hBox_comp.exists_bound_of_continuousOn
    (hF_cd.continuous_fderiv one_ne_zero).norm.continuousOn
  let L_rhs : ℝ := max L_raw 1
  have hL_rhs_pos : 0 < L_rhs := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_lip : ∀ p ∈ Box_tube, ∀ q ∈ Box_tube,
      ‖F_true p - F_true q‖ ≤ L_rhs * ‖p - q‖ := by
    intro p hp q hq
    have hconv : Convex ℝ Box_tube :=
      (convex_closedBall 0 R_tube).prod (convex_closedBall 0 R_tube)
    have hdiff : ∀ z ∈ Box_tube, DifferentiableAt ℝ F_true z :=
      fun z _ ↦ hF_cd.differentiable one_ne_zero z
    have hbd : ∀ z ∈ Box_tube, ‖fderiv ℝ F_true z‖₊ ≤ (⟨L_rhs, hL_rhs_pos.le⟩ : ℝ≥0) := by
      intro z hz
      change ‖fderiv ℝ F_true z‖ ≤ L_rhs
      have hb := hL_raw z hz
      rw [Real.norm_eq_abs, abs_norm] at hb
      exact hb.trans (le_max_left _ _)
    have hlip := Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) hdiff hbd hconv
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hlip) p hp q hq
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist
  let A_tab : ℝ := ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) +
    ∑ i : Fin s, (|tab.b i| + |tab.β i|) + 1
  have hA_tab_pos : 0 < A_tab := by
    dsimp [A_tab]
    have h1 : 0 ≤ ∑ i : Fin s, ∑ j : Fin s, (|tab.a i j| + |tab.α i j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ ∑ i : Fin s, (|tab.b i| + |tab.β i|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  obtain ⟨M_inv, δ_T_inv, hM_inv_pos, hδ_T_inv_pos, hM_inv_spec⟩ :=
    uniform_inv_entry_bound (R_xs := R_tube) (γ_max := A_tab)
      (fun x _ ↦ hT_hurw x) (fun i j ↦ (hT_cd i j).continuous.continuousOn)
  have hT_ms_cont : ContinuousOn (fun x ↦ matEntrySum (snf_true.T x))
      (Metric.closedBall 0 R_tube) :=
    contOn_finset_sum Finset.univ _ fun i _ ↦
      contOn_finset_sum Finset.univ _ fun j _ ↦ (hT_cd i j).continuous.abs.continuousOn
  obtain ⟨B_T0, hB_T0_raw⟩ :=
    (ProperSpace.isCompact_closedBall 0 R_tube).exists_bound_of_continuousOn hT_ms_cont
  obtain ⟨B_B0, hB_B0_raw⟩ :=
    hBox_comp.exists_bound_of_continuousOn hB_cd.continuous.norm.continuousOn
  have hC_ms_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      matEntrySum (snf_true.C p.1 p.2 ε)) Box_tube :=
    contOn_finset_sum Finset.univ _ fun i _ ↦
      contOn_finset_sum Finset.univ _ fun j _ ↦ (hC_cd i j).continuous.abs.continuousOn
  obtain ⟨B_C0, hB_C0_raw⟩ := hBox_comp.exists_bound_of_continuousOn hC_ms_cont
  obtain ⟨B_g0, hB_g0_raw⟩ :=
    hBox_comp.exists_bound_of_continuousOn hg_cd.continuous.norm.continuousOn
  obtain ⟨B_F0, hB_F0_raw⟩ :=
    hBox_comp.exists_bound_of_continuousOn hF_cd.continuous.norm.continuousOn
  let M_comp : ℝ := max B_T0 0 + max B_B0 0 + max B_C0 0 + max B_g0 0 + (Ny : ℝ) ^ 2 + 2
  have hM_comp_pos : 0 < M_comp := by
    dsimp [M_comp]
    nlinarith [le_max_right B_T0 0, le_max_right B_B0 0, le_max_right B_C0 0,
      le_max_right B_g0 0, sq_nonneg (Ny : ℝ)]
  let K_rhs : ℝ := (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1
  have hK_rhs_pos : 0 < K_rhs := by positivity
  let C_stage : ℝ := (2 * M_inv + 2) * A_tab * K_rhs + 1
  have hC_stage_pos : 0 < C_stage := by positivity
  let E_grow : ℝ := Real.exp (L_rhs * (tf - t₀))
  let ε_cap : ℝ := min 1 ε_out
  have hε_cap_pos : 0 < ε_cap := lt_min zero_lt_one hε_out
  let δ_init : ℝ := ε_cap / (4 * E_grow)
  have hδ_init_pos : 0 < δ_init := div_pos hε_cap_pos (by positivity)
  let η_step : ℝ := ε_cap / (4 * E_grow * (tf - t₀ + 1))
  have htf_pos1 : 0 < tf - t₀ + 1 := by linarith [sub_nonneg.mpr ht]
  have hη_step_pos : 0 < η_step := div_pos hε_cap_pos (by positivity)
  let η_sub : ℝ := η_step / (12 * A_tab * (|ε| + 1))
  have hη_sub_pos : 0 < η_sub := div_pos hη_step_pos (by positivity)
  have hT_lin_uc : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        (WithLp.toLp 2 (snf_true.T p.1 *ᵥ p.2.ofLp) : EuclideanSpace ℝ (Fin Ny))) Box_tube :=
    hBox_comp.uniformContinuousOn_of_continuous hT_vec_cd.continuous.continuousOn
  have hf_nl_uc : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
        snf_true.nonlinearFastRHS p.1 p.2 ε) Box_tube :=
    hBox_comp.uniformContinuousOn_of_continuous hfnl_cd.continuous.continuousOn
  have hg_sl_uc : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ snf_true.g p.1 p.2 ε)
      Box_tube :=
    hBox_comp.uniformContinuousOn_of_continuous hg_cd.continuous.continuousOn
  obtain ⟨δ_uc1, hδ_uc1_pos, hδ_uc1⟩ :=
    Metric.uniformContinuousOn_iff.mp hT_lin_uc η_sub hη_sub_pos
  obtain ⟨δ_uc2, hδ_uc2_pos, hδ_uc2⟩ := Metric.uniformContinuousOn_iff.mp hf_nl_uc η_sub hη_sub_pos
  obtain ⟨δ_uc3, hδ_uc3_pos, hδ_uc3⟩ := Metric.uniformContinuousOn_iff.mp hg_sl_uc η_sub hη_sub_pos
  let δ_uc : ℝ := min 1 (min δ_uc1 (min δ_uc2 δ_uc3))
  have hδ_uc_pos : 0 < δ_uc :=
    lt_min zero_lt_one (lt_min hδ_uc1_pos (lt_min hδ_uc2_pos hδ_uc3_pos))
  let scale_err : ℝ := ((Ny : ℝ) ^ 2 + 1) * (R_tube ^ 2 + (|ε| + 1) * R_tube + 1)
  have hscale_pos : 0 < scale_err := by positivity
  let δ_model : ℝ := min 1 (min δ_T_inv (η_sub / scale_err))
  have hδ_model_pos : 0 < δ_model :=
    lt_min zero_lt_one (lt_min hδ_T_inv_pos (div_pos hη_sub_pos hscale_pos))
  let δ_t : ℝ := min 1 (min (δ_uc / (2 * C_stage)) (η_step / (4 * L_rhs * K_rhs + 1)))
  have hδ_t_pos : 0 < δ_t :=
    lt_min zero_lt_one (lt_min (div_pos hδ_uc_pos (by positivity))
      (div_pos hη_step_pos (by positivity)))
  have hkm_bound : |ε| * M_comp ≤ K_rhs := by
    dsimp [K_rhs]
    refine sub_nonneg.mp ?_
    rw [show (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1 - |ε| * M_comp =
      |ε| * M_comp * (R_tube ^ 2 + R_tube) + M_comp * (R_tube ^ 2 + R_tube + 1) +
        max B_F0 0 + 1 by ring]
    positivity
  have hF_norm_le : ∀ p ∈ Box_tube, ‖F_true p‖ ≤ K_rhs := fun p hp ↦ by
    have hb := hB_F0_raw p hp
    rw [Real.norm_eq_abs, abs_norm] at hb
    calc ‖F_true p‖ ≤ max B_F0 0 := hb.trans (le_max_left B_F0 0)
      _ ≤ K_rhs := by
          dsimp [K_rhs]
          refine sub_nonneg.mp ?_
          rw [show (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + max B_F0 0 + 1 -
              max B_F0 0 =
            (|ε| + 1) * M_comp * (R_tube ^ 2 + R_tube + 1) + 1 by ring]
          positivity
  refine ⟨R_tube, δ_model, δ_init, δ_t, hR_tube_pos, hδ_model_pos, hδ_init_pos, hδ_t_pos,
    ⟨hKx_in_tube, hKy_in_tube⟩,
    fun snf_app hT_app hBCg_app x_tr y_tr htraj htr_mem xy₀ hxy₀ {Nt} t ht0 htf hgrid ↦ ?_⟩
  obtain ⟨hfnl_bd, hpt_err⟩ := approx_snf_bounds_and_errors snf_true snf_app ε
    (B_F0 := B_F0) hR_tube_pos rfl hM_comp_pos rfl rfl hscale_pos hδ_model_pos
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    (fun x hx ↦ by
      have hb := hB_T0_raw x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (matEntrySum_nonneg _)] at hb
      exact hb)
    (fun p hp ↦ by
      have hb := hB_B0_raw p hp; rwa [Real.norm_eq_abs, abs_norm] at hb)
    (fun p hp ↦ by
      have hb := hB_C0_raw p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (matEntrySum_nonneg _)] at hb
      exact hb)
    (fun p hp ↦ by
      have hb := hB_g0_raw p hp; rwa [Real.norm_eq_abs, abs_norm] at hb)
    hT_app hBCg_app
  have ht_mem : ∀ n : Fin (Nt + 1), t n ∈ Set.Icc t₀ tf := by
    have hmono : Monotone t := Fin.monotone_iff_le_succ.mpr fun k ↦ (hgrid k).1
    intro n
    exact ⟨ht0 ▸ hmono (Fin.zero_le n), htf ▸ hmono (Fin.le_last n)⟩
  let e (n : Fin (Nt + 1)) : ℝ :=
    ‖imexRollout tab snf_app ε t xy₀ n - (x_tr (t n), y_tr (t n))‖
  have hG_cap : ∀ n : Fin (Nt + 1),
      Real.exp (L_rhs * (t n - t 0)) * (δ_init + (t n - t 0) * η_step) < ε_cap := by
    intro n
    have htn := ht_mem n
    have hsub_le : t n - t 0 ≤ tf - t₀ := by rw [ht0]; linarith [htn.2]
    have hsub_nn : 0 ≤ t n - t 0 := by rw [ht0]; linarith [htn.1]
    have hexp_le : Real.exp (L_rhs * (t n - t 0)) ≤ E_grow :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub_le hL_rhs_pos.le)
    calc Real.exp (L_rhs * (t n - t 0)) * (δ_init + (t n - t 0) * η_step)
        ≤ E_grow * (δ_init + (tf - t₀) * η_step) := by
          refine mul_le_mul hexp_le
            (add_le_add_right (mul_le_mul_of_nonneg_right hsub_le hη_step_pos.le) _)
            (by positivity) (by positivity)
      _ = ε_cap / 4 + ε_cap * ((tf - t₀) / (4 * (tf - t₀ + 1))) := by
          dsimp [δ_init, η_step]
          have hE_ne : E_grow ≠ 0 := by positivity
          have htf_ne : tf - t₀ + 1 ≠ 0 := htf_pos1.ne'
          field_simp [hE_ne, htf_ne]
      _ ≤ ε_cap / 4 + ε_cap * (1 / 4) := by
          have hfrac : (tf - t₀) / (4 * (tf - t₀ + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith [mul_le_mul_of_nonneg_left hfrac hε_cap_pos.le]
      _ < ε_cap := by linarith
  have he_gronwall : ∀ n : Fin (Nt + 1),
      e n ≤ Real.exp (L_rhs * (t n - t 0)) * (δ_init + (t n - t 0) * η_step) := by
    intro n
    induction n using Fin.induction with
    | zero =>
        simp only [e, imexRollout_zero, ht0, sub_self, mul_zero, Real.exp_zero, one_mul,
          zero_mul, add_zero]
        exact hxy₀.le
    | succ k ih =>
        have rek_lt1 : e k.castSucc ≤ 1 :=
          (ih.trans (hG_cap k.castSucc).le).trans (min_le_left 1 ε_out)
        let u_k := imexRollout tab snf_app ε t xy₀ k.castSucc
        let v_k := (x_tr (t k.castSucc), y_tr (t k.castSucc))
        have hv_mem := htr_mem (t k.castSucc) (ht_mem k.castSucc)
        have hux_step : ‖u_k.1‖ ≤ R_step := by
          have h1 : ‖u_k.1 - v_k.1‖ ≤ e k.castSucc := le_max_left _ _
          have htri := norm_add_le (u_k.1 - v_k.1) v_k.1
          rw [sub_add_cancel] at htri
          dsimp [R_step]; linarith [hKx_in_base _ hv_mem.1]
        have huy_step : ‖u_k.2‖ ≤ R_step := by
          have h1 : ‖u_k.2 - v_k.2‖ ≤ e k.castSucc := le_max_right _ _
          have htri := norm_add_le (u_k.2 - v_k.2) v_k.2
          rw [sub_add_cancel] at htri
          dsimp [R_step]; linarith [hKy_in_base _ hv_mem.2]
        let Δt := t k.succ - t k.castSucc
        have hΔt_nn : 0 ≤ Δt := sub_nonneg.mpr (hgrid k).1
        have hΔt_lt : Δt < δ_t := (hgrid k).2
        have hdm_inv : δ_model ≤ δ_T_inv := (min_le_right _ _).trans (min_le_left _ _)
        have herr_imex := single_imexStep_consistency_bound tab hcons snf_true snf_app ε
          (by dsimp [R_tube, R_step]; linarith) rfl hM_inv_pos hM_comp_pos hK_rhs_pos
          hkm_bound rfl hδ_uc_pos (min_le_left _ _) rfl hη_step_pos
          (fun γ hγ x hx ↦ hM_inv_spec (fun z hz i j ↦ (hT_app z hz i j).trans hdm_inv) γ hγ x hx)
          hfnl_bd hpt_err
          (fun p hp q hq hd ↦ by
            simpa [dist_eq_norm] using hδ_uc1 p hp q hq
              (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
          (fun p hp q hq hd ↦ by
            have hlt : dist p q < δ_uc2 :=
              hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            simpa [dist_eq_norm] using hδ_uc2 p hp q hq hlt)
          (fun p hp q hq hd ↦ by
            have hlt : dist p q < δ_uc3 :=
              hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            simpa [dist_eq_norm] using hδ_uc3 p hp q hq hlt)
          hΔt_nn (hΔt_lt.le.trans (min_le_left _ _))
          (by
            have h1 : Δt ≤ δ_uc / (2 * C_stage) :=
              hΔt_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
            have hm := mul_le_mul_of_nonneg_left h1 hC_stage_pos.le
            have hrew : C_stage * (δ_uc / (2 * C_stage)) = δ_uc / 2 := by
              field_simp [hC_stage_pos.ne']
            linarith)
          u_k hux_step huy_step
        have herr_tr : ‖(x_tr (t k.succ), y_tr (t k.succ)) - (v_k + Δt • F_true v_k)‖ ≤
            (η_step / 2) * Δt :=
          true_trajectory_euler_error snf_true ε hL_rhs_pos hK_rhs_pos hη_step_pos hF_lip
            hF_norm_le htraj
            (fun τ hτ ↦ ⟨hKx_in_tube (htr_mem τ hτ).1, hKy_in_tube (htr_mem τ hτ).2⟩)
            (fun τ hτ ↦ ⟨(ht_mem k.castSucc).1.trans hτ.1, hτ.2.trans (ht_mem k.succ).2⟩)
            (hgrid k).1
            (hΔt_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hu_box : u_k ∈ Box_tube :=
          ⟨by
              rw [Metric.mem_closedBall, dist_zero_right]
              dsimp [R_tube, R_step] at hux_step ⊢; linarith,
           by
              rw [Metric.mem_closedBall, dist_zero_right]
              dsimp [R_tube, R_step] at huy_step ⊢; linarith⟩
        have hv_box : v_k ∈ Box_tube := ⟨hKx_in_tube hv_mem.1, hKy_in_tube hv_mem.2⟩
        have heuler_diff : ‖(u_k + Δt • F_true u_k) - (v_k + Δt • F_true v_k)‖ ≤
            (1 + L_rhs * Δt) * e k.castSucc := by
          have hsp : (u_k + Δt • F_true u_k) - (v_k + Δt • F_true v_k) =
              (u_k - v_k) + Δt • (F_true u_k - F_true v_k) := by rw [smul_sub]; abel
          rw [hsp]
          calc ‖(u_k - v_k) + Δt • (F_true u_k - F_true v_k)‖
              ≤ ‖u_k - v_k‖ + ‖Δt • (F_true u_k - F_true v_k)‖ := norm_add_le _ _
            _ ≤ e k.castSucc + Δt * (L_rhs * e k.castSucc) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΔt_nn]
                exact add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left (hF_lip u_k hu_box v_k hv_box) hΔt_nn)
            _ = (1 + L_rhs * Δt) * e k.castSucc := by ring
        have hstep_k : e k.succ ≤ (1 + L_rhs * Δt) * e k.castSucc + η_step * Δt := by
          dsimp only [e]
          rw [imexRollout_succ]
          have h3sp : imexStep tab snf_app ε Δt u_k - (x_tr (t k.succ), y_tr (t k.succ)) =
              (imexStep tab snf_app ε Δt u_k - (u_k + Δt • F_true u_k)) +
              ((u_k + Δt • F_true u_k) - (v_k + Δt • F_true v_k)) -
              ((x_tr (t k.succ), y_tr (t k.succ)) - (v_k + Δt • F_true v_k)) := by abel
          rw [h3sp]
          have htri1 := norm_sub_le
            ((imexStep tab snf_app ε Δt u_k - (u_k + Δt • F_true u_k)) +
              ((u_k + Δt • F_true u_k) - (v_k + Δt • F_true v_k)))
            ((x_tr (t k.succ), y_tr (t k.succ)) - (v_k + Δt • F_true v_k))
          have htri2 := norm_add_le
            (imexStep tab snf_app ε Δt u_k - (u_k + Δt • F_true u_k))
            ((u_k + Δt • F_true u_k) - (v_k + Δt • F_true v_k))
          linarith
        have htk_ge0 : t 0 ≤ t k.castSucc := by
          rw [ht0]; exact (ht_mem k.castSucc).1
        have hts_ge0 : t 0 ≤ t k.succ := by
          rw [ht0]; exact (ht_mem k.succ).1
        have h1_exp : 1 + L_rhs * Δt ≤ Real.exp (L_rhs * Δt) := by
          linarith [Real.add_one_le_exp (L_rhs * Δt)]
        have hexp_add : Real.exp (L_rhs * Δt) * Real.exp (L_rhs * (t k.castSucc - t 0)) =
            Real.exp (L_rhs * (t k.succ - t 0)) := by
          rw [← Real.exp_add]; congr 1; dsimp [Δt]; ring
        have hexp_ge1 : 1 ≤ Real.exp (L_rhs * (t k.succ - t 0)) :=
          Real.one_le_exp (mul_nonneg hL_rhs_pos.le (sub_nonneg.mpr hts_ge0))
        have hrhs_nn : 0 ≤ Real.exp (L_rhs * (t k.castSucc - t 0)) *
            (δ_init + (t k.castSucc - t 0) * η_step) := by
          have h1 : 0 ≤ t k.castSucc - t 0 := sub_nonneg.mpr htk_ge0
          positivity
        calc e k.succ
            ≤ (1 + L_rhs * Δt) * e k.castSucc + η_step * Δt := hstep_k
          _ ≤ Real.exp (L_rhs * Δt) *
                (Real.exp (L_rhs * (t k.castSucc - t 0)) *
                  (δ_init + (t k.castSucc - t 0) * η_step)) + η_step * Δt := by
              have hm1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + L_rhs * Δt)
              have hm2 := mul_le_mul_of_nonneg_right h1_exp hrhs_nn
              linarith
          _ = Real.exp (L_rhs * (t k.succ - t 0)) *
                (δ_init + (t k.castSucc - t 0) * η_step) + 1 * (η_step * Δt) := by
              rw [← mul_assoc, hexp_add, one_mul]
          _ ≤ Real.exp (L_rhs * (t k.succ - t 0)) *
                (δ_init + (t k.castSucc - t 0) * η_step) +
              Real.exp (L_rhs * (t k.succ - t 0)) * (η_step * Δt) := by
              have hηΔ : 0 ≤ η_step * Δt := mul_nonneg hη_step_pos.le hΔt_nn
              linarith [mul_le_mul_of_nonneg_right hexp_ge1 hηΔ]
          _ = Real.exp (L_rhs * (t k.succ - t 0)) * (δ_init + (t k.succ - t 0) * η_step) := by
              dsimp [Δt]; ring
  intro n
  exact ((he_gronwall n).trans_lt (hG_cap n)).trans_le (min_le_right 1 ε_out)

/-- **Consistent IMEX Global Convergence Theorem (`main.tex:758–761`)**: for any consistent
`IMEXButcherTableau` (`∑ b_i = 1`, `∑ β_i = 1`) and any trajectory $(x(t), y(t))$ on $[t_0, t_f]$
of a $C^1$ Hurwitz `SchurNormalFormData`, the `imexRollout` global error vanishes uniformly as
$\max_n (t_n - t_{n-1}) \to 0$. -/
theorem imexRollout_consistent_convergence {s Nx Ny : ℕ} (tab : IMEXButcherTableau s)
    (hcons : tab.IsFirstOrderConsistent)
    (snf : SchurNormalFormData Nx Ny) (ε : ℝ)
    {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (hT_hurw : ∀ x : EuclideanSpace ℝ (Fin Nx), (snf.T x).IsHurwitzStable)
    (hT_cd : ∀ i j : Fin Ny, ContDiff ℝ 1 (fun x ↦ snf.T x i j))
    (hB_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.B p.1 p.2 ε))
    (hC_cd : ∀ i j : Fin Ny, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦ snf.C p.1 p.2 ε i j))
    (hg_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Ny) ↦
      snf.g p.1 p.2 ε))
    {x_tr : ℝ → EuclideanSpace ℝ (Fin Nx)} {y_tr : ℝ → EuclideanSpace ℝ (Fin Ny)}
    (htraj : snf.IsFastTrajectory ε x_tr y_tr (Set.Icc t₀ tf))
    {ε_out : ℝ} (hε_out : 0 < ε_out) :
    ∃ δ_t > 0, ∀ {Nt : ℕ} (t : Fin (Nt + 1) → ℝ),
      t 0 = t₀ → t (Fin.last Nt) = tf →
      (∀ n : Fin Nt, t n.castSucc ≤ t n.succ ∧ t n.succ - t n.castSucc < δ_t) →
      ∀ n : Fin (Nt + 1),
        ‖imexRollout tab snf ε t (x_tr t₀, y_tr t₀) n - (x_tr (t n), y_tr (t n))‖ < ε_out := by
  have hx_cont : ContinuousOn x_tr (Set.Icc t₀ tf) :=
    fun τ hτ ↦ (htraj τ hτ).1.continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y_tr (Set.Icc t₀ tf) :=
    fun τ hτ ↦ (htraj τ hτ).2.continuousAt.continuousWithinAt
  have hKx : IsCompact (x_tr '' Set.Icc t₀ tf) := isCompact_Icc.image_of_continuousOn hx_cont
  have hKy : IsCompact (y_tr '' Set.Icc t₀ tf) := isCompact_Icc.image_of_continuousOn hy_cont
  obtain ⟨_, δ_model, δ_init, δ_t, _, hδ_m, hδ_i, hδ_t, _, happrox⟩ :=
    imexRollout_approx_trajectory tab hcons snf ε ht hKx hKy hT_hurw hT_cd hB_cd hC_cd hg_cd
      hε_out
  refine ⟨δ_t, hδ_t, fun {Nt} t ht0 htf hgrid n ↦ ?_⟩
  exact happrox snf
    (fun _ _ _ _ ↦ by simp [hδ_m.le])
    (fun _ _ _ _ ↦ ⟨by simp [hδ_m.le], fun _ _ ↦ by simp [hδ_m.le], by simp [hδ_m.le]⟩)
    x_tr y_tr htraj (fun τ hτ ↦ ⟨⟨τ, hτ, rfl⟩, ⟨τ, hτ, rfl⟩⟩)
    (x_tr t₀, y_tr t₀) (by simpa using hδ_i) t ht0 htf hgrid n

end IMEXConvergence

end Papers.arxiv_2402_15839
