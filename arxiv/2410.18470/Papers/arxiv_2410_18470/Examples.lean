module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.CollisionAvoidance
public import Papers.arxiv_2410_18470.DoubleIntegratorMoving

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Simulation Configurations and Joint-Hypothesis Non-Vacuity Witnesses

This module formalizes the two concrete benchmark beacon configurations from Section 5 of
Le-Phan, Nguyen, Ahn, and Trinh (`arXiv:2410.18470v1`, `lines 810-964`) and verifies that the
standing and theorem-level hypotheses of Theorems 1–9 and Lemma 6 are jointly inhabited on
non-degenerate 2D and 3D configurations:

1. **Simulation 1 (`sim1Config`, 2D 6-beacon configuration, `lines 813-883`)**:
   - Positions `![1, 1], ![0, 2], ![-1, 1], ![-1, -1], ![0, -2], ![1, -1]`, unit weights
     `ω_i = 1`, `sim1Config.SubgradientCondition`, `fermatWeberPoint = 0`, `minEqDist 0 = √2`,
     `maxEqDist 0 = 2`, and `eqProjMatrix 0 = diag(4, 2)` (`λ_min = 2`, `λ_max = 4`).
   - Simulation 1a (`sim1aAngles`): rotation measurement errors `π/3, sin t, (5/4) sin t`
     satisfying `|θ_i(t)| ≤ 5/4 < π/2` and `cos(5/4) > 0`; Theorems 1–3 and Remark 1 witnesses.
   - Simulation 1b (`sim1bVel`): constant velocity `v* = ![1/2, 4/5]`, `k = 1` (Theorem 4).
   - Simulation 1c (`sim1cVel`, `sim1cShift`): time-varying velocity
     `v*(t) = ![(1 - sin(2t))/√2, (1 + sin(2t))/√2]` with `‖v*(t)‖_∞ ≤ √2 < 2 = β`,
     witnessing Theorem 5, Theorem 6, and Lemma 6.
2. **Simulation 2 (`sim2Config`, 3D 8-beacon cube configuration, `lines 886-887, 941-964`)**:
   - Cube vertices `[±2, ±2, ±2]`, unit weights `ω_i = 1`, `sim2Config.SubgradientCondition`,
     `fermatWeberPoint = 0`, `minEqDist 0 = maxEqDist 0 = 2√3`.
   - Simulation 2a (`k = 1`, Theorem 7), Simulation 2b (`v* = ![1/2, 3/10, 2/5]`, `k₁ = k₂ = 1`,
     Theorem 8), and Simulation 2c (`v*(t) = ![sin(t/2), 1, 0]`, `β = 1`, `η = 1/2`, Theorem 9,
     showing `‖v*'(t)‖_∞ ≤ 1/2 < β` while `‖v*(t)‖_∞ = 1 = β`).

## Main declarations

- `Papers.arxiv_2410_18470.sim1Config`, `sim1Config_subgradientCondition`,
  `sim1Config_fermatWeberPoint_eq_zero`, `sim1Config_eqProjMatrix_zero`
- `Papers.arxiv_2410_18470.sim1aAngles`, `sim1aAngles_abs_le`,
  `sim1a_theorems_nonvacuous`
- `Papers.arxiv_2410_18470.sim1b_theorem4_witness`, `sim1c_theorem5_witness`,
  `sim1c_theorem6_and_lemma6_witness`
- `Papers.arxiv_2410_18470.sim2Config`, `sim2Config_subgradientCondition`,
  `sim2Config_fermatWeberPoint_eq_zero`, `sim2_theorems_nonvacuous`

## Source correspondence

- `autosam.tex`:
  - Section 5.1 (`lines 813-883`, Simulation 1a–1c): `sim1Config`, `sim1aAngles`, `sim1bVel`,
    `sim1cVel`, `sim1cShift`, `sim1a_theorems_nonvacuous`, `sim1b_theorem4_witness`,
    `sim1c_theorem5_witness`, `sim1c_theorem6_and_lemma6_witness`.
  - Section 5.2 (`lines 886-887, 941-964`, Simulation 2a–2c): `sim2Config`, `sim2bVel`,
    `sim2cVel`, `sim2cAcc`, `sim2cShift`, `sim2_theorems_nonvacuous`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

section Helpers

private lemma sum_weight_bearing_zero_of_opp {d n : ℕ} (cfg : BeaconConfig d n)
    (hw : ∀ i, cfg.weight i = 1) (σ : Equiv.Perm (Fin n))
    (hopp : ∀ i : Fin n, cfg.pos (σ i) = -cfg.pos i) :
    ∑ i : Fin n, cfg.weight i • cfg.bearing 0 i = 0 := by
  let S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, cfg.bearing 0 i
  have hsum : ∑ i : Fin n, cfg.weight i • cfg.bearing 0 i = S :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hw i, one_smul]
  have hneg : S = -S := calc
    S = ∑ i : Fin n, cfg.bearing 0 (σ i) := (Equiv.sum_comp σ (cfg.bearing 0)).symm
    _ = ∑ i : Fin n, -cfg.bearing 0 i := Finset.sum_congr rfl fun i _ ↦ by
      rw [BeaconConfig.bearing_def, BeaconConfig.bearing_def, BeaconConfig.distTo_def,
        BeaconConfig.distTo_def, BeaconConfig.disp_def, BeaconConfig.disp_def, sub_zero,
        sub_zero, hopp i, norm_neg, smul_neg]
    _ = -S := Finset.sum_neg_distrib (s := Finset.univ) (f := cfg.bearing 0)
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
  rw [hsum]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma hasDerivAt_toLp {d : ℕ} {f : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {t : ℝ}
    (hf : ∀ k : Fin d, HasDerivAt (fun s ↦ f s k) (v k) t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin d)))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) t := by
  have hpi : HasDerivAt f v t := hasDerivAt_pi.mpr hf
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

private lemma continuousOn_toLp {d : ℕ} {f : ℝ → Fin d → ℝ} {S : Set ℝ}
    (hf : ∀ k : Fin d, ContinuousOn (fun s ↦ f s k) S) :
    ContinuousOn (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin d))) S :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr hf)

private lemma isNonautDiffInclusionSolFrom_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → Set E} {p v : ℝ → E}
    (hp : ∀ t ≥ (0 : ℝ), HasDerivAt p (v t) t) (hv_cont : ContinuousOn v (Set.Ici (0 : ℝ)))
    (hmem : ∀ t ≥ (0 : ℝ), v t ∈ F t (p t)) :
    ODE.IsNonautDiffInclusionSolFrom F 0 p := by
  rw [ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt, fun T hT ↦ ?_⟩
  rw [ODE.isNonautDiffInclusionSolOn_iff]
  have hsubT : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le hT.le]; exact fun _ hs ↦ hs.1
  refine ⟨v, (hv_cont.mono hsubT).intervalIntegrable, fun t ht ↦ ?_, ?_⟩
  · have hsubt : Set.uIcc (0 : ℝ) t ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le ht.1]; exact fun _ hs ↦ hs.1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hp s (hsubt hs))
      (hv_cont.mono hsubt).intervalIntegrable, add_sub_cancel]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hmem t ht.1

private lemma ofLp_vec2 {a₁ b₁ a₂ b₂ : ℝ}
    (h : (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![a₂, b₂]) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrArg (fun x ↦ x.ofLp 0) h, congrArg (fun x ↦ x.ofLp 1) h⟩

private lemma ofLp_vec3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h : (WithLp.toLp 2 ![a₁, b₁, c₁] : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![a₂, b₂, c₂]) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨congrArg (fun x ↦ x.ofLp 0) h, congrArg (fun x ↦ x.ofLp 1) h, congrArg (fun x ↦ x.ofLp 2) h⟩

end Helpers

/-! ### Simulation 1: 2D Six-Beacon Configuration (`autosam.tex`, lines 813–883) -/

section Simulation1

/-- Six beacon positions at `t = 0` in Simulation 1 (`autosam.tex:815`):
`(1,1), (0,2), (-1,1), (-1,-1), (0,-2), (1,-1)`. -/
@[expose] noncomputable def sim1Pos : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![0, 2]
  | 2 => WithLp.toLp 2 ![-1, 1]
  | 3 => WithLp.toLp 2 ![-1, -1]
  | 4 => WithLp.toLp 2 ![0, -2]
  | 5 => WithLp.toLp 2 ![1, -1]

@[simp]
theorem sim1Pos_0 : sim1Pos 0 = WithLp.toLp 2 ![1, 1] := rfl
@[simp]
theorem sim1Pos_1 : sim1Pos 1 = WithLp.toLp 2 ![0, 2] := rfl
@[simp]
theorem sim1Pos_2 : sim1Pos 2 = WithLp.toLp 2 ![-1, 1] := rfl
@[simp]
theorem sim1Pos_3 : sim1Pos 3 = WithLp.toLp 2 ![-1, -1] := rfl
@[simp]
theorem sim1Pos_4 : sim1Pos 4 = WithLp.toLp 2 ![0, -2] := rfl
@[simp]
theorem sim1Pos_5 : sim1Pos 5 = WithLp.toLp 2 ![1, -1] := rfl

/-- Canonical 2D 6-beacon `BeaconConfig 2 6` for Simulation 1 (`autosam.tex:813-816`). -/
@[expose] noncomputable def sim1Config : BeaconConfig 2 6 where
  three_le_n := by norm_num
  pos := sim1Pos
  pos_injective := by
    intro i j h
    by_contra hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (dsimp only [sim1Pos] at h
         obtain ⟨h0, h1⟩ := ofLp_vec2 h
         first | (exfalso; linarith only [h0]) | (exfalso; linarith only [h1]))
  weight := fun _ ↦ 1
  weight_pos := fun _ ↦ zero_lt_one
  not_collinear := by
    intro hcol
    rw [collinear_iff_of_mem (p₀ := sim1Pos 0) (Set.mem_range_self 0)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hv (sim1Pos 1) (Set.mem_range_self 1)
    obtain ⟨r₃, hr₃⟩ := hv (sim1Pos 3) (Set.mem_range_self 3)
    simp only [sim1Pos_1, sim1Pos_3, sim1Pos_0] at hr₁ hr₃
    have h₁₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hr₁
    have h₁₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hr₁
    have h₃₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hr₃
    have h₃₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hr₃
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁₀ h₁₁ h₃₀ h₃₁
    norm_num at h₁₀ h₁₁ h₃₀ h₃₁
    have hsum1 : r₁ * (v.ofLp 0 + v.ofLp 1) = 0 := by linarith
    have hr₁_ne : r₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at h₁₁; norm_num at h₁₁
    have hv_sum : v.ofLp 0 + v.ofLp 1 = 0 := (mul_eq_zero.mp hsum1).resolve_left hr₁_ne
    have hsum3 : r₃ * (v.ofLp 0 + v.ofLp 1) = -4 := by linarith
    rw [hv_sum, mul_zero] at hsum3
    norm_num at hsum3

@[simp]
theorem sim1Config_pos (i : Fin 6) : sim1Config.pos i = sim1Pos i := rfl

@[simp]
theorem sim1Config_weight (i : Fin 6) : sim1Config.weight i = 1 := rfl

theorem sim1Config_ne_zero (i : Fin 6) : (0 : EuclideanSpace ℝ (Fin 2)) ≠ sim1Config.pos i := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
  fin_cases i <;> simp [sim1Pos] at h0 h1

theorem sum_weight_bearing_sim1Config_zero :
    ∑ i : Fin 6, sim1Config.weight i • sim1Config.bearing 0 i = 0 := by
  refine sum_weight_bearing_zero_of_opp sim1Config (fun _ ↦ rfl) (Equiv.addRight (3 : Fin 6)) ?_
  intro i
  fin_cases i <;> ext k <;> fin_cases k <;> norm_num [sim1Pos]

/-- Simulation 1 satisfies the non-dominance subgradient condition (`Lemma 1`). -/
theorem sim1Config_subgradientCondition : sim1Config.SubgradientCondition :=
  sim1Config.subgradientCondition_of_ne_of_eq sim1Config_ne_zero sum_weight_bearing_sim1Config_zero

/-- The unique Fermat–Weber point of Simulation 1 is `0` (`autosam.tex:816`). -/
@[simp]
theorem sim1Config_fermatWeberPoint_eq_zero :
    sim1Config.fermatWeberPoint sim1Config_subgradientCondition = 0 :=
  (sim1Config.eq_fermatWeberPoint_of_isMinOn sim1Config_subgradientCondition
    (sim1Config.isMinOn_of_sum_bearing_eq_zero sum_weight_bearing_sim1Config_zero)).symm

private lemma sim1Pos_norm_sq (i : Fin 6) :
    ‖sim1Pos i‖ = if i = 1 ∨ i = 4 then 2 else Real.sqrt 2 := by
  have hnorm2 : ∀ a b : ℝ, ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (a ^ 2 + b ^ 2) := fun a b ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp [hnorm2] <;> norm_num

theorem sim1Config_minEqDist_zero : sim1Config.minEqDist 0 = Real.sqrt 2 := by
  rw [BeaconConfig.minEqDist_def]
  apply le_antisymm
  · refine (Finset.inf'_le (f := sim1Config.distTo 0) (Finset.mem_univ (0 : Fin 6))).trans_eq ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim1Config_pos, sim1Pos_norm_sq]
    simp
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim1Config_pos, sim1Pos_norm_sq]
    split_ifs
    · have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    · exact le_rfl

theorem sim1Config_maxEqDist_zero : sim1Config.maxEqDist 0 = 2 := by
  rw [BeaconConfig.maxEqDist_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim1Config_pos, sim1Pos_norm_sq]
    split_ifs
    · exact le_rfl
    · have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
  · refine le_trans ?_ (Finset.le_sup' (f := sim1Config.distTo 0) (Finset.mem_univ (1 : Fin 6)))
    rw [BeaconConfig.distTo_def, sub_zero, sim1Config_pos, sim1Pos_norm_sq]
    simp

/-- Explicit equilibrium projection matrix `M* = diag(4, 2)` for Simulation 1. -/
theorem sim1Config_eqProjMatrix_zero :
    sim1Config.eqProjMatrix 0 = Matrix.diagonal ![4, 2] := by
  have hpair_proj : ∀ i j : Fin 6, sim1Pos j = -sim1Pos i →
      projMatrix (sim1Config.bearing 0 j) = projMatrix (sim1Config.bearing 0 i) := fun i j hij ↦ by
    have hbg : sim1Config.bearing 0 j = -sim1Config.bearing 0 i := by
      simp only [BeaconConfig.bearing_def, BeaconConfig.distTo_def, BeaconConfig.disp_def,
        sub_zero, sim1Config_pos, hij, norm_neg, smul_neg]
    rw [hbg, projMatrix_def, projMatrix_def]
    ext a b; simp
  have h14 : projMatrix (sim1Config.bearing 0 1) = Matrix.diagonal ![1, 0] := by
    have hb1 : sim1Config.bearing 0 1 = WithLp.toLp 2 ![0, 1] := by
      rw [BeaconConfig.bearing_def, BeaconConfig.distTo_def, BeaconConfig.disp_def, sub_zero,
        sim1Config_pos, sim1Pos_norm_sq 1]
      ext k; fin_cases k <;> simp
    rw [hb1, projMatrix_def]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have h02 : projMatrix (sim1Config.bearing 0 0) + projMatrix (sim1Config.bearing 0 2) =
      Matrix.diagonal ![1, 1] := by
    have hnorm0 : ‖sim1Pos 0‖ = Real.sqrt 2 := by rw [sim1Pos_norm_sq]; simp
    have hnorm2 : ‖sim1Pos 2‖ = Real.sqrt 2 := by rw [sim1Pos_norm_sq]; simp
    have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hb0 : sim1Config.bearing 0 0 = (Real.sqrt 2)⁻¹ • sim1Pos 0 := by
      rw [BeaconConfig.bearing_def, BeaconConfig.distTo_def, BeaconConfig.disp_def, sub_zero,
        sim1Config_pos, hnorm0]
    have hb2 : sim1Config.bearing 0 2 = (Real.sqrt 2)⁻¹ • sim1Pos 2 := by
      rw [BeaconConfig.bearing_def, BeaconConfig.distTo_def, BeaconConfig.disp_def, sub_zero,
        sim1Config_pos, hnorm2]
    rw [hb0, hb2, projMatrix_def, projMatrix_def]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sim1Pos_0, sim1Pos_2] <;> nlinarith [hinv_sq]
  rw [BeaconConfig.eqProjMatrix_def, Fin.sum_univ_six]
  simp only [sim1Config_weight, one_smul]
  rw [hpair_proj 0 3 (by ext k; fin_cases k <;> simp),
      hpair_proj 1 4 (by ext k; fin_cases k <;> simp),
      hpair_proj 2 5 (by ext k; fin_cases k <;> simp)]
  have hsum_proj :
      (projMatrix (sim1Config.bearing 0 0) + projMatrix (sim1Config.bearing 0 1) +
        projMatrix (sim1Config.bearing 0 2)) +
      (projMatrix (sim1Config.bearing 0 0) + projMatrix (sim1Config.bearing 0 1) +
        projMatrix (sim1Config.bearing 0 2)) =
      Matrix.diagonal ![4, 2] := by
    have hsum1 : projMatrix (sim1Config.bearing 0 0) + projMatrix (sim1Config.bearing 0 1) +
        projMatrix (sim1Config.bearing 0 2) = Matrix.diagonal ![2, 1] := by
      rw [add_right_comm, h02, h14]
      ext a b; fin_cases a <;> fin_cases b <;> simp; norm_num
    rw [hsum1]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  convert hsum_proj using 1; abel

theorem sim1Config_minEigenvalue_zero :
    (sim1Config.eqProjMatrix_isHermitian 0).minEigenvalue = 2 := by
  rw [(sim1Config.eqProjMatrix_isHermitian 0).minEigenvalue_fin_two]
  simp only [RCLike.re_to_real, sim1Config_eqProjMatrix_zero,
    Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [show (4 + 2 : ℝ) ^ 2 - 4 * (4 * 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem sim1Config_maxEigenvalue_zero :
    (sim1Config.eqProjMatrix_isHermitian 0).maxEigenvalue = 4 := by
  rw [(sim1Config.eqProjMatrix_isHermitian 0).maxEigenvalue_fin_two]
  simp only [RCLike.re_to_real, sim1Config_eqProjMatrix_zero,
    Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [show (4 + 2 : ℝ) ^ 2 - 4 * (4 * 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Measurement-error angles in Simulation 1a (`autosam.tex:818-819`):
`θ₁,₄(t) = π/3`, `θ₂,₅(t) = sin(t)`, `θ₃,₆(t) = 5 sin(t) / 4`. -/
@[expose] noncomputable def sim1aAngles (i : Fin 6) (t : ℝ) : ℝ :=
  if i = 0 ∨ i = 3 then Real.pi / 3
  else if i = 1 ∨ i = 4 then Real.sin t
  else (5 / 4 : ℝ) * Real.sin t

theorem sim1aAngles_abs_le (i : Fin 6) (t : ℝ) :
    |sim1aAngles i t| ≤ 5 / 4 ∧ 5 / 4 < Real.pi / 2 ∧
      0 < Real.cos (5 / 4 : ℝ) ∧
      2 * Real.cos (5 / 4 : ℝ) ≤
        (isHermitian_add_transpose (rot2D (sim1aAngles i t))).minEigenvalue := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h54_lt : (5 / 4 : ℝ) < Real.pi / 2 := by linarith
  have hsin_le : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have habs_le : |sim1aAngles i t| ≤ 5 / 4 := by
    dsimp only [sim1aAngles]
    split_ifs
    · rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]
      have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      linarith
    · exact hsin_le.trans (by norm_num)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      linarith
  have hcos_pos : 0 < Real.cos (5 / 4 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h54_lt⟩
  have hcos_ge : Real.cos (5 / 4 : ℝ) ≤ Real.cos (sim1aAngles i t) := by
    rw [← Real.cos_abs (sim1aAngles i t)]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ habs_le
    · exact ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by norm_num, by linarith [Real.pi_pos]⟩
  rw [minEigenvalue_rot2D_add_transpose]
  exact ⟨habs_le, h54_lt, hcos_pos, by linarith⟩

private lemma sim1_gradControl_zero :
    sim1Config.gradControl (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simpa using sim1Config.gradControl_fermatWeberPoint sim1Config_subgradientCondition

private lemma sim1_zero_hasDerivAt_gradControl :
    ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (sim1Config.gradControl (0 : EuclideanSpace ℝ (Fin 2))) t := fun t _ ↦ by
  simpa [sim1_gradControl_zero] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))

/-- Joint-hypothesis non-vacuity for Simulation 1a (Theorems 1, 2, 3 and Remark 1 on `sim1Config`
with exact measurement errors `sim1aAngles` and finite-time exponent `a = 3 / 10`). -/
theorem sim1a_theorems_nonvacuous :
    let pZero : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let pStar₀ := sim1Config.fermatWeberPoint sim1Config_subgradientCondition
    -- Theorem 1 & Remark 1 (`ε = 1`):
    (0 < (sim1Config.eqProjMatrix_isHermitian pStar₀).minEigenvalue /
        (‖pZero 0 - pStar₀‖ + sim1Config.maxEqDist pStar₀) ∧
      Tendsto pZero atTop (𝓝 pStar₀) ∧
      ∀ t ≥ (0 : ℝ), ∀ i : Fin 6, (1 : ℝ) < sim1Config.distTo (pZero t) i) ∧
    -- Theorem 2 global UUB on exact Simulation 1a angles:
    (∃ B > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ t ≥ T, ‖pZero t - pStar₀‖ ≤ B) ∧
    -- Theorem 2 safe-ball UUB with small non-zero rotation `θ`:
    (∃ m > (0 : ℝ), (∀ q ∈ sim1Config.safeBall pStar₀ 1,
        m ≤ (sim1Config.hessianMatrix_isHermitian q).minEigenvalue) ∧
      ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
        ∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) * ‖pZero t - pStar₀‖ ^ 2 ≤
          (1 - Real.cos θ) * sim1Config.cost pStar₀ / (m * Real.cos θ)) ∧
    -- Theorem 3 (`a = 3 / 10`, `autosam.tex:817`):
    (∃ T ≥ (0 : ℝ), ∀ t ≥ T, pZero t = pStar₀) := by
  intro pZero pStar₀
  have hε1 : (1 : ℝ) < sim1Config.minEqDist pStar₀ := by
    dsimp only [pStar₀]
    rw [sim1Config_fermatWeberPoint_eq_zero, sim1Config_minEqDist_zero]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp0_ball : pZero 0 ∈ sim1Config.safeBall pStar₀ 1 := by
    dsimp only [pZero, pStar₀]
    rw [BeaconConfig.safeBall_def, Metric.mem_ball, sim1Config_fermatWeberPoint_eq_zero, dist_self]
    exact sim1Config.safeRadius_pos (by
      rw [sim1Config_minEqDist_zero]; exact Real.lt_sqrt_of_sq_lt (by norm_num))
  have hrem1 : ∀ t ≥ (0 : ℝ), ∀ i : Fin 6, (1 : ℝ) < sim1Config.distTo (pZero t) i :=
    fun t ht ↦ (sim1Config.mem_safeBall_fermatWeberPoint_of_gradControl
      sim1Config_subgradientCondition sim1_zero_hasDerivAt_gradControl hp0_ball ht).2
  let Rrot : Fin 6 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun i t ↦ rot2D (sim1aAngles i t)
  have hR_orth : ∀ i t, (Rrot i t)ᵀ * Rrot i t = 1 := fun i t ↦ rot2D_transpose_mul_self _
  have hnoisy_zero : ∀ t, sim1Config.noisyGradControl (fun i ↦ Rrot i t) (pZero t) = 0 := by
    intro t
    rw [BeaconConfig.noisyGradControl_def, Fin.sum_univ_six]
    have hp_opp : ∀ j k : Fin 6, sim1Pos k = -sim1Pos j → Rrot k t = Rrot j t →
        sim1Config.weight k • WithLp.toLp 2 (Rrot k t *ᵥ (sim1Config.bearing 0 k).ofLp) +
          sim1Config.weight j • WithLp.toLp 2 (Rrot j t *ᵥ (sim1Config.bearing 0 j).ofLp) = 0 := by
      intro j k hpos hR
      have hbg : sim1Config.bearing 0 k = -sim1Config.bearing 0 j := by
        simp only [BeaconConfig.bearing_def, BeaconConfig.distTo_def, BeaconConfig.disp_def,
          sub_zero, sim1Config_pos, hpos, norm_neg, smul_neg]
      rw [sim1Config_weight, sim1Config_weight, one_smul, one_smul, hR, hbg]
      ext a; simp [Matrix.mulVec_neg]
    have h03 := hp_opp 0 3 (by ext k; fin_cases k <;> norm_num [sim1Pos]) rfl
    have h14 := hp_opp 1 4 (by ext k; fin_cases k <;> norm_num [sim1Pos]) rfl
    have h25 := hp_opp 2 5 (by ext k; fin_cases k <;> norm_num [sim1Pos]) rfl
    dsimp only [pZero]
    have hcomb :
        (sim1Config.weight 0 • WithLp.toLp 2 (Rrot 0 t *ᵥ (sim1Config.bearing 0 0).ofLp) +
          sim1Config.weight 1 • WithLp.toLp 2 (Rrot 1 t *ᵥ (sim1Config.bearing 0 1).ofLp) +
          sim1Config.weight 2 • WithLp.toLp 2 (Rrot 2 t *ᵥ (sim1Config.bearing 0 2).ofLp) +
          sim1Config.weight 3 • WithLp.toLp 2 (Rrot 3 t *ᵥ (sim1Config.bearing 0 3).ofLp) +
          sim1Config.weight 4 • WithLp.toLp 2 (Rrot 4 t *ᵥ (sim1Config.bearing 0 4).ofLp) +
          sim1Config.weight 5 • WithLp.toLp 2 (Rrot 5 t *ᵥ (sim1Config.bearing 0 5).ofLp)) =
        (sim1Config.weight 3 • WithLp.toLp 2 (Rrot 3 t *ᵥ (sim1Config.bearing 0 3).ofLp) +
          sim1Config.weight 0 • WithLp.toLp 2 (Rrot 0 t *ᵥ (sim1Config.bearing 0 0).ofLp)) +
        (sim1Config.weight 4 • WithLp.toLp 2 (Rrot 4 t *ᵥ (sim1Config.bearing 0 4).ofLp) +
          sim1Config.weight 1 • WithLp.toLp 2 (Rrot 1 t *ᵥ (sim1Config.bearing 0 1).ofLp)) +
        (sim1Config.weight 5 • WithLp.toLp 2 (Rrot 5 t *ᵥ (sim1Config.bearing 0 5).ofLp) +
          sim1Config.weight 2 • WithLp.toLp 2
            (Rrot 2 t *ᵥ (sim1Config.bearing 0 2).ofLp)) := by abel
    rw [hcomb, h03, h14, h25, add_zero, add_zero]
  obtain ⟨B, hB, hglob⟩ := sim1Config.uub_of_noisyGradControl_global pStar₀
    hR_orth (fun i t ↦ (sim1aAngles_abs_le i t).2.2.2)
    ((Finset.lt_inf'_iff _).mpr fun _ _ ↦ (sim1aAngles_abs_le 0 0).2.2.1)
  have hB_ex := hglob (p := pZero) fun t _ ↦ by
    simpa [hnoisy_zero t] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨m, hm_pos, hm_bound⟩ :=
    sim1Config.exists_pos_minEigenvalue_hessianMatrix (pStar := pStar₀)
      (by norm_num : (0 : ℝ) < 1) hε1
  have hm_ball : ∀ q ∈ sim1Config.safeBall pStar₀ 1,
      m ≤ (sim1Config.hessianMatrix_isHermitian q).minEigenvalue :=
    fun q hq ↦ hm_bound q (Metric.ball_subset_closedBall hq)
  let rSafe := sim1Config.safeRadius pStar₀ 1
  have hrSafe_pos : 0 < rSafe := sim1Config.safeRadius_pos hε1
  let c₀ := sim1Config.cost pStar₀
  have htend_cos : Tendsto (fun θ : ℝ ↦ Real.cos θ) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall_ev : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      θ < Real.pi / 2 ∧ 0 < Real.cos θ ∧
      2 * (1 - Real.cos θ) * c₀ / (m * Real.cos θ) < rSafe ^ 2 := by
    have hlt_pi : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (half_pos Real.pi_pos))
    have hcos_pos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < Real.cos θ :=
      htend_cos.eventually (Ioi_mem_nhds zero_lt_one)
    have hsmall : ∀ᶠ θ : ℝ in 𝓝[>] 0, 2 * (1 - Real.cos θ) * c₀ / (m * Real.cos θ) < rSafe ^ 2 := by
      have ht_small : Tendsto (fun θ : ℝ ↦ 2 * (1 - Real.cos θ) * c₀ / (m * Real.cos θ))
          (𝓝[>] 0) (𝓝 0) := by
        have hlim : Tendsto (fun θ : ℝ ↦ 2 * (1 - Real.cos θ) * c₀ / (m * Real.cos θ))
            (𝓝[>] 0) (𝓝 (2 * (1 - 1) * c₀ / (m * 1))) :=
          (((tendsto_const_nhds.mul (tendsto_const_nhds.sub htend_cos)).mul tendsto_const_nhds).div
            (tendsto_const_nhds.mul htend_cos) (by simp [hm_pos.ne']))
        simpa using hlim
      exact ht_small.eventually (Iio_mem_nhds (sq_pos_of_pos hrSafe_pos))
    exact hlt_pi.and (hcos_pos.and hsmall)
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨θ, ⟨hθ_lt_pi, hθ_cos_pos, hθ_small⟩, hθ_pos⟩ := (hsmall_ev.and self_mem_nhdsWithin).exists
  have hRθ_orth : ∀ (i : Fin 6) (_t : ℝ), (rot2D θ)ᵀ * rot2D θ = 1 :=
    fun _ _ ↦ rot2D_transpose_mul_self θ
  have hRθ_eig : ∀ (i : Fin 6) (_t : ℝ),
      2 * Real.cos θ ≤ (isHermitian_add_transpose (rot2D θ)).minEigenvalue :=
    fun _ _ ↦ by rw [minEigenvalue_rot2D_add_transpose]
  have hθ_noisy_zero : ∀ t, sim1Config.noisyGradControl (fun _ ↦ rot2D θ) (pZero t) = 0 := by
    intro t
    have hlin : (WithLp.toLp 2 (rot2D θ *ᵥ (sim1Config.gradControl (pZero t)).ofLp) :
        EuclideanSpace ℝ (Fin 2)) =
        sim1Config.noisyGradControl (fun _ ↦ rot2D θ) (pZero t) := by
      rw [BeaconConfig.noisyGradControl_def, BeaconConfig.gradControl_def]
      ext k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec_smul]
    rw [← hlin]; dsimp only [pZero]; rw [sim1_gradControl_zero]
    ext k; simp [Matrix.mulVec_zero]
  have hinf_cos : ∀ H, (Finset.univ.inf' H fun _ : Fin 6 ↦ Real.cos θ) = Real.cos θ :=
    fun H ↦ Finset.inf'_const H (Real.cos θ)
  obtain ⟨_, hexp_th2⟩ := sim1Config.exp_bound_fermatWeberPoint_of_noisyGradControl_mem_safeBall
    sim1Config_subgradientCondition (by norm_num : (0 : ℝ) < 1) hε1 hm_pos hm_ball
    hRθ_orth hRθ_eig ((Finset.lt_inf'_iff _).mpr fun _ _ ↦ hθ_cos_pos)
    (by erw [hinf_cos]; simpa [c₀, rSafe, pStar₀] using hθ_small) (p := pZero)
    (fun t _ ↦ by rw [hθ_noisy_zero t]; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2)))
    hp0_ball
  have ha_mem : (3 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp_ft :
      ∀ t ≥ (0 : ℝ), HasDerivAt pZero (sim1Config.finiteTimeControl (3 / 10) (pZero t)) t :=
    fun t _ ↦ by
      have h0 : sim1Config.finiteTimeControl (3 / 10) (pZero t) = 0 := by
        rw [BeaconConfig.finiteTimeControl_def]
        dsimp only [pZero]
        rw [sim1_gradControl_zero]
        ext k; simp [sigPow_apply, ODE.scalarSgn_zero]
      simpa [h0] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hft_ex := sim1Config.exists_eq_fermatWeberPoint_of_finiteTimeControl
    sim1Config_subgradientCondition ha_mem hp_ft fun t _ i ↦ sim1Config_ne_zero i
  refine ⟨⟨(sim1Config.norm_sub_fermatWeberPoint_le_exp_of_gradControl
        sim1Config_subgradientCondition sim1_zero_hasDerivAt_gradControl).1,
      sim1Config.tendsto_fermatWeberPoint_of_gradControl
        sim1Config_subgradientCondition sim1_zero_hasDerivAt_gradControl, hrem1⟩,
    ⟨B, hB, hB_ex⟩, ⟨m, hm_pos, hm_ball, θ, hθ_pos, hθ_lt_pi, fun t ht ↦ ?_⟩, hft_ex⟩
  have hexp_t := hexp_th2 t ht
  erw [hinf_cos] at hexp_t
  simpa [pZero, pStar₀] using hexp_t

/-- Constant beacon velocity in Simulation 1b (`autosam.tex:831-835`):
`v* = [0.5, 0.8]ᵀ = [1/2, 4/5]ᵀ`. -/
@[expose] noncomputable def sim1bVel : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 4 / 5]

/-- Joint-hypothesis non-vacuity for Simulation 1b (Theorem 4 on `sim1Config` with `k = 1`). -/
theorem sim1b_theorem4_witness :
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • sim1bVel
    let vHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ sim1bVel
    Tendsto (fun t ↦
        p t - (sim1Config.fermatWeberPoint sim1Config_subgradientCondition + t • sim1bVel))
      atTop (𝓝 0) ∧ Tendsto vHat atTop (𝓝 sim1bVel) := by
  intro p vHat
  have hdelta : ∀ t : ℝ, p t - t • sim1bVel = 0 := fun t ↦ sub_self (t • sim1bVel)
  have hgrad0 : ∀ t : ℝ, sim1Config.gradControl (p t - t • sim1bVel) = 0 := fun t ↦ by
    rw [hdelta t, sim1_gradControl_zero]
  refine sim1Config.tendsto_fermatWeberPoint_of_piControl sim1Config_subgradientCondition
    (k := 1) zero_lt_one ?_ ?_ ?_
  · intro t _; rw [hgrad0 t, zero_add]
    simpa using (hasDerivAt_id' t).smul_const sim1bVel
  · intro t _; rw [hgrad0 t, smul_zero]; exact hasDerivAt_const t sim1bVel
  · intro t _ i; rw [hdelta t]; exact sim1Config_ne_zero i

/-- Time-varying beacon velocity in Simulation 1c (`autosam.tex:877-881`):
`v*(t) = [(1 - sin(2t)) / √2, (1 + sin(2t)) / √2]ᵀ`. -/
@[expose] noncomputable def sim1cVel (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - Real.sin (2 * t)) / Real.sqrt 2, (1 + Real.sin (2 * t)) / Real.sqrt 2]

/-- Beacon displacement `c(t) = ∫₀^t v*(s) ds` in Simulation 1c (`c(0) = 0`). -/
@[expose] noncomputable def sim1cShift (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t + (Real.cos (2 * t) - 1) / 2) / Real.sqrt 2,
    (t - (Real.cos (2 * t) - 1) / 2) / Real.sqrt 2]

theorem sim1cShift_zero : sim1cShift 0 = 0 := by
  ext k; fin_cases k <;> simp [sim1cShift]

theorem hasDerivAt_sim1cShift (t : ℝ) : HasDerivAt sim1cShift (sim1cVel t) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * t)).comp t h2
  have h0 : HasDerivAt (fun s : ℝ ↦ (s + (Real.cos (2 * s) - 1) / 2) / Real.sqrt 2)
      ((1 - Real.sin (2 * t)) / Real.sqrt 2) t := by
    convert (((hasDerivAt_id' t).add ((hcos.sub_const 1).div_const 2)).div_const
      (Real.sqrt 2)) using 1
    ring
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - (Real.cos (2 * s) - 1) / 2) / Real.sqrt 2)
      ((1 + Real.sin (2 * t)) / Real.sqrt 2) t := by
    convert (((hasDerivAt_id' t).sub ((hcos.sub_const 1).div_const 2)).div_const
      (Real.sqrt 2)) using 1
    ring
  refine hasDerivAt_toLp
    (f := fun s ↦ ![(s + (Real.cos (2 * s) - 1) / 2) / Real.sqrt 2,
      (s - (Real.cos (2 * s) - 1) / 2) / Real.sqrt 2])
    (v := ![(1 - Real.sin (2 * t)) / Real.sqrt 2, (1 + Real.sin (2 * t)) / Real.sqrt 2])
    fun k ↦ ?_
  fin_cases k
  · exact h0
  · exact h1

theorem sim1cVel_bound (t : ℝ) (j : Fin 2) : |(sim1cVel t).ofLp j| ≤ Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin := abs_le.mp (Real.abs_sin_le_one (2 * t))
  have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (by norm_num)]
  fin_cases j
  · dsimp [sim1cVel]
    rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      hsqrt_pos.le).trans_eq h2_div
  · dsimp [sim1cVel]
    rw [abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      hsqrt_pos.le).trans_eq h2_div

/-- Joint-hypothesis non-vacuity for Simulation 1c bounded-SMC Theorem 5 (`k = 1, β = 2`,
`η_v = √2 < 2`) along the non-stationary moving trajectory `p(t) = sim1cShift t`. -/
theorem sim1c_theorem5_witness :
    Tendsto (fun t ↦ sim1cShift t -
      (sim1Config.fermatWeberPoint sim1Config_subgradientCondition + sim1cShift t))
      atTop (𝓝 0) := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hv_cont : ContinuousOn sim1cVel (Set.Ici (0 : ℝ)) := by
    refine continuousOn_toLp fun k ↦ ?_
    fin_cases k
    · exact ((continuous_const.sub (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).div_const _).continuousOn
    · exact ((continuous_const.add (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).div_const _).continuousOn
  have hp_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t x ↦ sim1Config.filippovSMCControlSet 1 2 (x - sim1cShift t)) 0 sim1cShift := by
    refine isNonautDiffInclusionSolFrom_of_hasDerivAt (fun t _ ↦ hasDerivAt_sim1cShift t)
      hv_cont fun t _ ↦ ?_
    rw [BeaconConfig.mem_filippovSMCControlSet_iff]
    refine ⟨(1 / 2 : ℝ) • sim1cVel t, ?_, ?_⟩
    · rw [ODE.mem_euclideanSetValuedSgn_iff]
      intro j
      rw [sub_self, sim1_gradControl_zero, PiLp.zero_apply, ODE.setValuedSgn_zero, Set.mem_Icc]
      have hbd := abs_le.mp (sim1cVel_bound t j)
      rw [PiLp.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [hbd.1, hbd.2, hsqrt2_lt]
    · rw [sub_self, sim1_gradControl_zero, smul_zero, zero_add, smul_smul]; norm_num
  exact sim1Config.tendsto_fermatWeberPoint_of_boundedSMC sim1Config_subgradientCondition
    (k := 1) (β := 2) (η_v := Real.sqrt 2) zero_le_one hsqrt2_lt sim1cShift_zero
    (fun t _ ↦ hasDerivAt_sim1cShift t) hv_cont (fun t _ j ↦ sim1cVel_bound t j) hp_sol
    fun _ _ i ↦ by rw [sub_self]; exact sim1Config_ne_zero i

/-- Joint-hypothesis non-vacuity for Simulation 1c adaptive SMC (Theorem 6 safe-ball with exact
`k = 1, k_β = 2, τ_β = 1/10`, sublevel Theorem 6 with small `τ_β = 1/1000`, and Lemma 6 on
`sim1Config`). -/
theorem sim1c_theorem6_and_lemma6_witness :
    let pStar₀ := sim1Config.fermatWeberPoint sim1Config_subgradientCondition
    -- Sim 1c exact parameters (`k = 1, k_β = 2, τ_β = 1/10`) safe-ball UUB:
    ((∀ t ≥ (0 : ℝ), sim1Config.adaptiveSMCLyap pStar₀ 2 (1 / 10) 0 (Real.exp (-t / 5)) ≤
      sim1Config.adaptiveSMCLyapBound pStar₀ 1 1 2 (1 / 10) (1 / 10) 0 1 t) ∧
      ∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - (pStar₀ + 0)‖ ≤
          sim1Config.adaptiveSMCUltimateRadius pStar₀ 1 1 2 (1 / 10) (1 / 10) μ) ∧
    -- Sublevel invariant Theorem 6 witness (`k = 1, k_β = 2, τ_β = 1/1000`):
    (∃ T ≥ (0 : ℝ), ∀ t ≥ T, ‖(0 : EuclideanSpace ℝ (Fin 2)) - (pStar₀ + 0)‖ ≤
      sim1Config.adaptiveSMCUltimateRadius pStar₀ (1 / 2) 1 2 (1 / 1000) (1 / 10) (1 / 2)) ∧
    -- Lemma 6 common sublevel threshold witness (`ε = 1/2`):
    (∃ α > (0 : ℝ), α = sim1Config.quarterSafeThresh pStar₀ (1 / 2) ∧ (1 / 400 : ℝ) ≤ α ∧
      ∀ t ≥ (0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)) - 0 ∈ sim1Config.safeBall pStar₀ (1 / 2) ∧
        ∀ i : Fin 6, (1 / 2 : ℝ) < sim1Config.distTo ((0 : EuclideanSpace ℝ (Fin 2)) - 0) i) := by
  intro pStar₀
  have hpStar₀ : pStar₀ = 0 := sim1Config_fermatWeberPoint_eq_zero
  have hε1 : (1 : ℝ) < sim1Config.minEqDist pStar₀ := by
    rw [hpStar₀, sim1Config_minEqDist_zero]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hεhalf : (1 / 2 : ℝ) < sim1Config.minEqDist pStar₀ := by linarith
  let p0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let c0 : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hp0_smc : ∀ (k : ℝ) (β : ℝ → ℝ),
      ODE.IsNonautDiffInclusionSolFrom
        (fun t x ↦ sim1Config.filippovSMCControlSet k (β t) (x - c0 t)) 0 p0 := fun k β ↦ by
    refine isNonautDiffInclusionSolFrom_of_hasDerivAt (fun _ _ ↦ hasDerivAt_const _ 0)
      continuousOn_const fun t _ ↦ ?_
    rw [BeaconConfig.mem_filippovSMCControlSet_iff]
    refine ⟨0, ?_, ?_⟩
    · rw [ODE.mem_euclideanSetValuedSgn_iff]
      intro j
      dsimp only [p0, c0]
      rw [sub_self, sim1_gradControl_zero, PiLp.zero_apply, ODE.setValuedSgn_zero]; simp
    · dsimp only [p0, c0]; rw [sub_self, sim1_gradControl_zero, smul_zero, smul_zero, add_zero]
  let β1c : ℝ → ℝ := fun t ↦ Real.exp (-t / 5)
  have hβ1c_d : ∀ t ≥ (0 : ℝ), HasDerivAt β1c
      (2 * ((∑ j : Fin 2, |(sim1Config.gradControl (p0 t - c0 t)).ofLp j|) -
        (1 / 10) * β1c t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 5) (-1 / 5) t := by
      convert ((hasDerivAt_id' t).neg.div_const 5) using 1
    convert h1.exp using 1
    dsimp only [p0, c0, β1c]; rw [sub_self, sim1_gradControl_zero]; simp; ring
  have hsafe1 : ∀ t ≥ (0 : ℝ), p0 t - c0 t ∈ sim1Config.safeBall pStar₀ 1 := fun t _ ↦ by
    rw [BeaconConfig.safeBall_def, Metric.mem_ball, hpStar₀]
    dsimp only [p0, c0]; rw [sub_self, dist_self]
    exact sim1Config.safeRadius_pos (hpStar₀ ▸ hε1)
  have huub1c := sim1Config.uub_fermatWeberPoint_of_adaptiveSMC_mem_safeBall
    sim1Config_subgradientCondition zero_lt_one hε1 zero_lt_one zero_lt_two
    (by norm_num : (0 : ℝ) < 1 / 10) (η_v := 0) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ _ ↦ hasDerivAt_const _ 0) continuousOn_const (fun _ _ _ ↦ by simp)
    (hp0_smc 1 β1c) hβ1c_d hsafe1
  have huub1c_clean : (∀ t ≥ (0 : ℝ),
      sim1Config.adaptiveSMCLyap pStar₀ 2 (1 / 10) 0 (Real.exp (-t / 5)) ≤
        sim1Config.adaptiveSMCLyapBound pStar₀ 1 1 2 (1 / 10) (1 / 10) 0 1 t) ∧
      ∀ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - (pStar₀ + 0)‖ ≤
          sim1Config.adaptiveSMCUltimateRadius pStar₀ 1 1 2 (1 / 10) (1 / 10) μ := by
    simpa [p0, c0, β1c, Real.exp_zero, pStar₀] using huub1c
  let βSub : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * Real.exp (-t / 500)
  have hβSub_d : ∀ t ≥ (0 : ℝ), HasDerivAt βSub
      (2 * ((∑ j : Fin 2, |(sim1Config.gradControl (p0 t - c0 t)).ofLp j|) -
        (1 / 1000) * βSub t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s / 500) (-1 / 500) t := by
      convert ((hasDerivAt_id' t).neg.div_const 500) using 1
    convert h1.exp.const_mul (1 / 10 : ℝ) using 1
    dsimp only [p0, c0, βSub]; rw [sub_self, sim1_gradControl_zero]; simp; ring
  have hsqrt2_lo : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hchi_eq : sim1Config.lyapDissipationChi pStar₀ = 1 / 4 := by
    rw [BeaconConfig.lyapDissipationChi_def, hpStar₀]
    dsimp only
    rw [sim1Config_minEigenvalue_zero, sim1Config_maxEigenvalue_zero]
    norm_num
  have hh_gt :
      (1 / 18 : ℝ) <
        sim1Config.distRatioLowerBound pStar₀ (sim1Config.safeRadius pStar₀ (1 / 2)) := by
    rw [BeaconConfig.distRatioLowerBound_def, BeaconConfig.safeRadius_def, hpStar₀,
      sim1Config_minEqDist_zero, sim1Config_maxEqDist_zero]
    have hden_pos : 0 < (Real.sqrt 2 - 1 / 2 + 2) ^ 2 := sq_pos_of_pos (by linarith)
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hvarrho_eq : sim1Config.adaptiveSMCDecayRate pStar₀ (1 / 2) 1 2 (1 / 1000) = 1 / 500 := by
    rw [BeaconConfig.adaptiveSMCDecayRate_def, one_mul, hchi_eq]
    exact (min_eq_right (by linarith)).trans (by norm_num)
  have hV0_sub :
      sim1Config.adaptiveSMCLyap pStar₀ 2 (1 / 10) (p0 0 - c0 0) (βSub 0) = 0 := by
    rw [BeaconConfig.adaptiveSMCLyap_def]
    dsimp only [p0, c0, βSub]
    rw [sub_self, hpStar₀, sim1Config.bearingLyap_self 0 sim1Config_ne_zero]
    norm_num
  have heqV_sub :
      (1 / 1000 : ℝ) * (1 / 10) ^ 2 /
        (2 * sim1Config.adaptiveSMCDecayRate pStar₀ (1 / 2) 1 2 (1 / 1000)) = 1 / 400 := by
    rw [hvarrho_eq]; norm_num
  have hqthresh_gt : (1 / 400 : ℝ) < sim1Config.quarterSafeThresh pStar₀ (1 / 2) := by
    rw [BeaconConfig.quarterSafeThresh_def, BeaconConfig.safeRadius_def, hpStar₀,
      sim1Config_minEigenvalue_zero, sim1Config_minEqDist_zero, sim1Config_maxEqDist_zero,
      lt_div_iff₀ (by linarith)]
    nlinarith
  have hinit_sub :
      max (sim1Config.adaptiveSMCLyap pStar₀ 2 (1 / 10) (p0 0 - c0 0) (βSub 0))
        ((1 / 1000) * (1 / 10) ^ 2 /
          (2 * sim1Config.adaptiveSMCDecayRate pStar₀ (1 / 2) 1 2 (1 / 1000))) <
        (sim1Config.eqProjMatrix_isHermitian pStar₀).minEigenvalue *
          (sim1Config.safeRadius pStar₀ (1 / 2)) ^ 2 /
          (2 * (sim1Config.safeRadius pStar₀ (1 / 2) + sim1Config.maxEqDist pStar₀)) := by
    rw [hV0_sub, heqV_sub, max_eq_right (by norm_num)]
    have hq2 := hqthresh_gt
    rw [BeaconConfig.quarterSafeThresh_def] at hq2
    have hden_pos :
        0 < 2 * (sim1Config.safeRadius pStar₀ (1 / 2) + sim1Config.maxEqDist pStar₀) := by
      rw [BeaconConfig.safeRadius_def, hpStar₀,
        sim1Config_minEqDist_zero, sim1Config_maxEqDist_zero]
      linarith
    rw [lt_div_iff₀ hden_pos]
    rw [lt_div_iff₀ (by linarith)] at hq2
    nlinarith
  have hsublevel := sim1Config.uub_fermatWeberPoint_of_adaptiveSMC_sublevel
    sim1Config_subgradientCondition (by norm_num : (0 : ℝ) < 1 / 2) hεhalf
    zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 1 / 1000) (η_v := 0)
    (by norm_num : (0 : ℝ) < 1 / 10)
    (fun _ _ ↦ hasDerivAt_const _ 0) continuousOn_const (fun _ _ _ ↦ by simp)
    (hp0_smc 1 βSub) hβSub_d hinit_sub
  have hsublevel_uub :
      ∃ T ≥ (0 : ℝ), ∀ t ≥ T, ‖(0 : EuclideanSpace ℝ (Fin 2)) - (pStar₀ + 0)‖ ≤
        sim1Config.adaptiveSMCUltimateRadius pStar₀ (1 / 2) 1 2 (1 / 1000) (1 / 10) (1 / 2) := by
    simpa [p0, c0, pStar₀] using hsublevel.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have hlem6_pos : 0 < sim1Config.quarterSafeThresh pStar₀ (1 / 2) :=
    sim1Config.quarterSafeThresh_pos (sim1Config.fermatWeberPoint_ne_pos
      sim1Config_subgradientCondition) hεhalf
  exact ⟨huub1c_clean, hsublevel_uub,
    ⟨sim1Config.quarterSafeThresh pStar₀ (1 / 2), hlem6_pos, rfl, hqthresh_gt.le,
      fun t ht ↦ by simpa [p0, c0, pStar₀] using hsublevel.1 t ht⟩⟩

end Simulation1

/-! ### Simulation 2: 3D Eight-Beacon Cube Configuration (`autosam.tex`, lines 886–964) -/

section Simulation2

/-- Eight cube vertex beacon positions `[±2, ±2, ±2]` in Simulation 2 (`autosam.tex:887, 941`). -/
@[expose] noncomputable def sim2Pos : Fin 8 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![2, 2, -2]
  | 1 => WithLp.toLp 2 ![2, -2, -2]
  | 2 => WithLp.toLp 2 ![-2, -2, -2]
  | 3 => WithLp.toLp 2 ![-2, 2, -2]
  | 4 => WithLp.toLp 2 ![2, 2, 2]
  | 5 => WithLp.toLp 2 ![2, -2, 2]
  | 6 => WithLp.toLp 2 ![-2, -2, 2]
  | 7 => WithLp.toLp 2 ![-2, 2, 2]

@[simp] theorem sim2Pos_0 : sim2Pos 0 = WithLp.toLp 2 ![2, 2, -2] := rfl
@[simp] theorem sim2Pos_1 : sim2Pos 1 = WithLp.toLp 2 ![2, -2, -2] := rfl
@[simp] theorem sim2Pos_2 : sim2Pos 2 = WithLp.toLp 2 ![-2, -2, -2] := rfl
@[simp] theorem sim2Pos_3 : sim2Pos 3 = WithLp.toLp 2 ![-2, 2, -2] := rfl
@[simp] theorem sim2Pos_4 : sim2Pos 4 = WithLp.toLp 2 ![2, 2, 2] := rfl
@[simp] theorem sim2Pos_5 : sim2Pos 5 = WithLp.toLp 2 ![2, -2, 2] := rfl
@[simp] theorem sim2Pos_6 : sim2Pos 6 = WithLp.toLp 2 ![-2, -2, 2] := rfl
@[simp] theorem sim2Pos_7 : sim2Pos 7 = WithLp.toLp 2 ![-2, 2, 2] := rfl

/-- Canonical 3D 8-beacon `BeaconConfig 3 8` for Simulation 2 (`autosam.tex:886-887, 941-942`). -/
@[expose] noncomputable def sim2Config : BeaconConfig 3 8 where
  three_le_n := by norm_num
  pos := sim2Pos
  pos_injective := by
    intro i j h
    by_contra hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (dsimp only [sim2Pos] at h
         obtain ⟨h0, h1, h2⟩ := ofLp_vec3 h
         first
         | (exfalso; linarith only [h0])
         | (exfalso; linarith only [h1])
         | (exfalso; linarith only [h2]))
  weight := fun _ ↦ 1
  weight_pos := fun _ ↦ zero_lt_one
  not_collinear := by
    intro hcol
    rw [collinear_iff_of_mem (p₀ := sim2Pos 0) (Set.mem_range_self 0)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hv (sim2Pos 1) (Set.mem_range_self 1)
    obtain ⟨r₃, hr₃⟩ := hv (sim2Pos 3) (Set.mem_range_self 3)
    simp only [sim2Pos_1, sim2Pos_3, sim2Pos_0] at hr₁ hr₃
    have h₁₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hr₁
    have h₁₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) hr₁
    have h₃₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hr₃
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁₀ h₁₁ h₃₀
    norm_num at h₁₀ h₁₁ h₃₀
    have hr₁_ne : r₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at h₁₁; norm_num at h₁₁
    have hv0 : v.ofLp 0 = 0 := h₁₀.resolve_left hr₁_ne
    rw [hv0, mul_zero] at h₃₀
    norm_num at h₃₀

@[simp]
theorem sim2Config_pos (i : Fin 8) : sim2Config.pos i = sim2Pos i := rfl

@[simp]
theorem sim2Config_weight (i : Fin 8) : sim2Config.weight i = 1 := rfl

theorem sim2Config_ne_zero (i : Fin 8) : (0 : EuclideanSpace ℝ (Fin 3)) ≠ sim2Config.pos i := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) h
  fin_cases i <;> norm_num [sim2Pos] at h0

theorem sum_weight_bearing_sim2Config_zero :
    ∑ i : Fin 8, sim2Config.weight i • sim2Config.bearing 0 i = 0 := by
  let σ : Equiv.Perm (Fin 8) :=
    Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 2 4 * Equiv.swap 3 5
  refine sum_weight_bearing_zero_of_opp sim2Config (fun _ ↦ rfl) σ fun i ↦ ?_
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [σ, sim2Pos, Equiv.swap_apply_def]

/-- Simulation 2 satisfies the non-dominance subgradient condition (`Lemma 1`). -/
theorem sim2Config_subgradientCondition : sim2Config.SubgradientCondition :=
  sim2Config.subgradientCondition_of_ne_of_eq sim2Config_ne_zero sum_weight_bearing_sim2Config_zero

/-- The unique Fermat–Weber point of Simulation 2 is the cube center `0` (`autosam.tex:941`). -/
@[simp]
theorem sim2Config_fermatWeberPoint_eq_zero :
    sim2Config.fermatWeberPoint sim2Config_subgradientCondition = 0 :=
  (sim2Config.eq_fermatWeberPoint_of_isMinOn sim2Config_subgradientCondition
    (sim2Config.isMinOn_of_sum_bearing_eq_zero sum_weight_bearing_sim2Config_zero)).symm

private lemma sim2Pos_norm (i : Fin 8) : ‖sim2Pos i‖ = 2 * Real.sqrt 3 := by
  have hnorm3 : ∀ a b c : ℝ, ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq : ‖sim2Pos i‖ = Real.sqrt 12 := by
    fin_cases i <;> dsimp [sim2Pos] <;> rw [hnorm3] <;> norm_num
  exact hsq.trans h12

theorem sim2Config_minEqDist_zero : sim2Config.minEqDist 0 = 2 * Real.sqrt 3 := by
  rw [BeaconConfig.minEqDist_def]
  apply le_antisymm
  · refine (Finset.inf'_le (f := sim2Config.distTo 0) (Finset.mem_univ (0 : Fin 8))).trans_eq ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim2Config_pos, sim2Pos_norm]
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim2Config_pos, sim2Pos_norm]

theorem sim2Config_maxEqDist_zero : sim2Config.maxEqDist 0 = 2 * Real.sqrt 3 := by
  rw [BeaconConfig.maxEqDist_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [BeaconConfig.distTo_def, sub_zero, sim2Config_pos, sim2Pos_norm]
  · refine le_trans ?_ (Finset.le_sup' (f := sim2Config.distTo 0) (Finset.mem_univ (0 : Fin 8)))
    rw [BeaconConfig.distTo_def, sub_zero, sim2Config_pos, sim2Pos_norm]

/-- Constant beacon velocity in Simulation 2b (`autosam.tex:946-947`):
`v* = [0.5, 0.3, 0.4]ᵀ = [1/2, 3/10, 2/5]ᵀ`. -/
@[expose] noncomputable def sim2bVel : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 3 / 10, 2 / 5]

/-- Time-varying beacon velocity in Simulation 2c (`autosam.tex:963`):
`v*(t) = [sin(t / 2), 1, 0]ᵀ`. -/
@[expose] noncomputable def sim2cVel (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (t / 2), 1, 0]

/-- Beacon acceleration `v*'(t) = [cos(t / 2) / 2, 0, 0]ᵀ` in Simulation 2c, bounded coordinatewise
by `η = 1 / 2 < 1 = β` (whereas `‖v*(t)‖_∞ = 1 = β`). -/
@[expose] noncomputable def sim2cAcc (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (t / 2) / 2, 0, 0]

/-- Beacon displacement `c(t) = ∫₀^t v*(s) ds = [2 (1 - cos(t / 2)), t, 0]ᵀ` in Simulation 2c. -/
@[expose] noncomputable def sim2cShift (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (1 - Real.cos (t / 2)), t, 0]

theorem hasDerivAt_sim2cShift (t : ℝ) : HasDerivAt sim2cShift (sim2cVel t) t := by
  have hh : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id' t).div_const 2
  have hcos : HasDerivAt (fun s ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t hh
  have h0 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - Real.cos (s / 2))) (Real.sin (t / 2)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub hcos).const_mul 2 using 1; ring
  refine hasDerivAt_toLp (f := fun s ↦ ![2 * (1 - Real.cos (s / 2)), s, 0])
    (v := ![Real.sin (t / 2), 1, 0]) fun k ↦ ?_
  fin_cases k
  · exact h0
  · exact hasDerivAt_id' t
  · exact hasDerivAt_const t (0 : ℝ)

theorem hasDerivAt_sim2cVel (t : ℝ) : HasDerivAt sim2cVel (sim2cAcc t) t := by
  have hh : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id' t).div_const 2
  have hsin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t hh
  refine hasDerivAt_toLp (f := fun s ↦ ![Real.sin (s / 2), 1, 0])
    (v := ![Real.cos (t / 2) / 2, 0, 0]) fun k ↦ ?_
  fin_cases k
  · simpa [mul_comm, div_eq_mul_inv] using hsin
  · exact hasDerivAt_const t (1 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)

theorem sim2cAcc_bound (t : ℝ) (j : Fin 3) : |(sim2cAcc t).ofLp j| ≤ 1 / 2 := by
  fin_cases j
  · dsimp [sim2cAcc]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (t / 2)]
  · simp [sim2cAcc]
  · simp [sim2cAcc]

private lemma sim2_gradControl_zero :
    sim2Config.gradControl (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simpa using sim2Config.gradControl_fermatWeberPoint sim2Config_subgradientCondition

/-- Joint-hypothesis non-vacuity for Simulation 2a–2c (Theorems 7, 8, and 9 on `sim2Config`). -/
theorem sim2_theorems_nonvacuous :
    let pStar := sim2Config.fermatWeberPoint sim2Config_subgradientCondition
    -- Sim 2a (`k = 1`, Theorem 7):
    (Tendsto (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 0) ∧
      Tendsto (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 pStar)) ∧
    -- Sim 2b (`v* = ![1/2, 3/10, 2/5]`, `k₁ = k₂ = 1`, Theorem 8):
    (Tendsto (fun t : ℝ ↦ t • sim2bVel - (pStar + t • sim2bVel)) atTop (𝓝 0) ∧
      Tendsto (fun _ : ℝ ↦ sim2bVel) atTop (𝓝 sim2bVel) ∧
      Tendsto (fun _ : ℝ ↦ sim2bVel) atTop (𝓝 sim2bVel)) ∧
    -- Sim 2c (`v*(t) = ![sin(t/2), 1, 0]`, `β = 1`, `η = 1/2`, Theorem 9):
    (Tendsto (fun t : ℝ ↦ sim2cShift t - (pStar + sim2cShift t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ sim2cVel t - sim2cVel t) atTop (𝓝 0) ∧
      Tendsto (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3))) atTop (𝓝 0)) := by
  intro pStar
  have hth7 := sim2Config.tendsto_fermatWeberPoint_of_doubleIntegratorStationaryControl
    sim2Config_subgradientCondition (k := 1) zero_lt_one (p := fun _ ↦ 0) (v := fun _ ↦ 0)
    (fun t _ ↦ ⟨hasDerivAt_const t 0, by
      simpa [BeaconConfig.doubleIntegratorStationaryControl_apply, sim2_gradControl_zero] using
        hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))⟩)
    fun _ _ i ↦ sim2Config_ne_zero i
  have hth8 := sim2Config.tendsto_fermatWeberPoint_of_doubleIntegratorConstantVelControl
    sim2Config_subgradientCondition (vStar := sim2bVel) (k₁ := 1) (k₂ := 1) zero_lt_one zero_lt_one
    (p := fun t ↦ t • sim2bVel) (v := fun _ ↦ sim2bVel) (vHat := fun _ ↦ sim2bVel)
    (fun t _ ↦ ⟨by simpa using (hasDerivAt_id' t).smul_const sim2bVel, by
      simpa [BeaconConfig.doubleIntegratorConstantVelControl_apply, sim2_gradControl_zero] using
        hasDerivAt_const t sim2bVel⟩)
    (fun t _ ↦ by
      simpa [BeaconConfig.doubleIntegratorConstantVelEstimatorRHS_apply,
        sim2_gradControl_zero] using hasDerivAt_const t sim2bVel)
    fun _ _ i ↦ by rw [sub_self]; exact sim2Config_ne_zero i
  have haStar_cont : ContinuousOn sim2cAcc (Set.Ici (0 : ℝ)) := by
    refine continuousOn_toLp fun k ↦ ?_
    fin_cases k
    · exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).div_const 2).continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
  have hv_sol : ODE.IsNonautDiffInclusionSolFrom
      (fun t vt ↦ sim2Config.doubleIntegratorBoundedFilippovRHS 1
        (sim2cShift t - sim2cShift t) 0 vt (sim2cVel t)) 0 sim2cVel := by
    refine isNonautDiffInclusionSolFrom_of_hasDerivAt (fun t _ ↦ hasDerivAt_sim2cVel t)
      haStar_cont fun t _ ↦ ?_
    rw [BeaconConfig.mem_doubleIntegratorBoundedFilippovRHS_iff]
    refine ⟨sim2cAcc t, ?_, ?_⟩
    · rw [ODE.mem_euclideanSetValuedSgn_iff]
      intro j
      have hsub_z : (0 - sim2cVel t + sim2cVel t : EuclideanSpace ℝ (Fin 3)) = 0 := by abel
      rw [hsub_z, PiLp.zero_apply, ODE.setValuedSgn_zero, Set.mem_Icc]
      have hbd := abs_le.mp (sim2cAcc_bound t j)
      constructor <;> linarith [hbd.1, hbd.2]
    · rw [sub_self, sim2_gradControl_zero, sub_self, smul_zero, sub_zero, zero_add, one_smul]
  have hth9 := sim2Config.tendsto_fermatWeberPoint_of_doubleIntegratorBoundedControl
    sim2Config_subgradientCondition (β := 1) (η := 1 / 2) (by norm_num) (by norm_num)
    (fun t _ ↦ hasDerivAt_sim2cShift t) (fun t _ ↦ hasDerivAt_sim2cShift t)
    (fun t _ ↦ hasDerivAt_sim2cVel t) haStar_cont (fun t _ j ↦ sim2cAcc_bound t j)
    (fun t _ ↦ by
      simpa [BeaconConfig.doubleIntegratorBoundedObserverRHS_apply, sim2_gradControl_zero] using
        hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3)))
    hv_sol fun _ _ i ↦ by rw [sub_self]; exact sim2Config_ne_zero i
  exact ⟨hth7, hth8, hth9⟩

end Simulation2

end Papers.arxiv_2410_18470
