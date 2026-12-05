module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_08561.LocalConvergence

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample Witnesses for Source Discrepancies

This module constructs concrete, non-degenerate counterexamples on Euclidean spaces satisfying all
standing and local hypotheses of the source statements, witnessing four numerical and exponent
discrepancies in `{main,appendix}.tex` (`arXiv:2412.08561v1`).
(The two sequence-level counterexamples for Lemma 18 live in
`PositiveSequences.lean`.)

See `README.md#formalization-notes` for full explanations and repaired theorems.

## Main declarations

- `Papers.arxiv_2412_08561.appendix_global_bound_L1_sq_counterexample`: 2D linear system with
  `L₁ = 1000`, `L₂ = 0`, `M = c = 10⁹`, `m = 1`, `ε = 1`, `x₀ = (0, 1/50)` refuting the explicit
  iteration bound `⌈24 Δ₀ c² / L₁⁶ + 24 Δ₀ L₁² / (c^(1/2) ε^(5/2))⌉`.
- `Papers.arxiv_2412_08561.main_amgm_exponent_counterexample`: asymptotic witness `α = 4`,
  `β = 0`, `ε = d₀^(-16/5)` refuting the lower-bound exponent `2 + 1.25 α`.
- `Papers.arxiv_2412_08561.thm_LMlocal_pi_exp_counterexample`: scalar identity system on `Fin 1`
  with `μ = L₁ = c = 1`, `L₂ = 0`, `m = 2`, `x₀ = (1/128) e₀` at `t = 4`, refuting the
  `π(t) = m ⌊t / m⌋` exponent in the local convergence bound.
- `Papers.arxiv_2412_08561.lm_superlm_two_alpha1_counterexample`: continuously differentiable
  piecewise-quadratic map on `Fin 1` with `L₁ = 1001/1000`, `L₂ = 1`, `μ = 1`, `m = 2`,
  `c = 10⁻¹⁶`, `x₀ = (1/25) e₀` at `t = 1`, refuting the `2 α₁ ‖z_t - x*‖ ‖x_t - x*‖` bound.

## Source correspondence

- `appendix.tex:175,185,191,196`:
  `appendix_global_bound_L1_sq_counterexample`.
- `main.tex:484`: `main_amgm_exponent_counterexample`.
- `main.tex:553`, `appendix.tex:267`:
  `thm_LMlocal_pi_exp_counterexample`.
- `main.tex:536`, `appendix.tex:238-240`:
  `lm_superlm_two_alpha1_counterexample`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2412_08561

/-! ### 1. Discrepancy in `L₁²` vs `L₁⁴` in the Explicit Global Bound -/

private lemma diag2_norm_le {a b : ℝ} (ha : |a| ≤ 1000) (hb : |b| ≤ 1000) :
    ‖Matrix.diagonal ![a, b]‖ ≤ (1000 : ℝ) := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private lemma diagonal_mulVec_basis1 {d₀ d₁ lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ((gramMatrix (Matrix.diagonal ![d₀, d₁]) +
        lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).toEuclideanLin
      (y • EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      (y / (d₁ ^ 2 + lam)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  have hgram : gramMatrix (Matrix.diagonal ![d₀, d₁]) = Matrix.diagonal ![d₀ ^ 2, d₁ ^ 2] := by
    rw [gramMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [sq]
  have hsum : Matrix.diagonal ![d₀ ^ 2, d₁ ^ 2] + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![d₀ ^ 2 + lam, d₁ ^ 2 + lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv : (Matrix.diagonal ![d₀ ^ 2 + lam, d₁ ^ 2 + lam])⁻¹ =
      Matrix.diagonal ![(d₀ ^ 2 + lam)⁻¹, (d₁ ^ 2 + lam)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h0 : d₀ ^ 2 + lam ≠ 0 := by positivity
    have h1 : d₁ ^ 2 + lam ≠ 0 := by positivity
    have hfn : (fun i : Fin 2 ↦
        ![d₀ ^ 2 + lam, d₁ ^ 2 + lam] i * ![(d₀ ^ 2 + lam)⁻¹, (d₁ ^ 2 + lam)⁻¹] i) =
        fun _ ↦ 1 := by
      ext i
      fin_cases i <;> simp [h0, h1]
    rw [hfn, Matrix.diagonal_one]
  rw [hgram, hsum, hinv]
  ext i
  fin_cases i
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
      div_eq_mul_inv]

/-- Concrete 2D linear system with `L₁ = 1000`, `L₂ = 0`, `M = c = 10⁹`, `m = 1`, `ε = 1`, and
`x₀ = (0, 1/50)` demonstrating that the explicit iteration bound
`⌈24 Δ₀ c² / L₁⁶ + 24 Δ₀ L₁² / (c^(1/2) ε^(5/2))⌉` is strictly too small to contain an
`ε`-stationary iterate. -/
theorem appendix_global_bound_L1_sq_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1000, 10]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
    let L₁ : ℝ := 1000
    let L₂ : ℝ := 0
    let M : ℝ := 10 ^ 9
    let m : ℕ := 1
    let c : ℝ := max (4 * L₁ * L₂ * m) M
    let ε : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 50 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1
    let Δ₀ : ℝ := ‖F x₀‖ ^ 2
    let T : ℕ := Nat.ceil
      (24 * Δ₀ * c ^ 2 / L₁ ^ 6 + 24 * Δ₀ * L₁ ^ 2 / (c ^ (1 / 2 : ℝ) * ε ^ (5 / 2 : ℝ)))
    HasBoundedLipJacobian F L₁ L₂ ∧
    HasCubicGrowth F M ∧
    0 < m ∧
    m ∣ T ∧
    0 < T ∧
    ∀ t < T, ¬ IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1000, 10]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  set x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 50 : ℝ) • e₁
  have hF_eq : F = fun y ↦ A.toEuclideanLin y + 0 := by
    ext y i
    simp [F]
  have hAnorm : ‖A‖ ≤ (1000 : ℝ) := diag2_norm_le (by norm_num) (by norm_num)
  have hLip : HasBoundedLipJacobian F 1000 0 := by
    have h0 := hasBoundedLipJacobian_affine A 0
    rw [← hF_eq] at h0
    refine ⟨h0.differentiable, by norm_num, le_rfl, ?_, h0.norm_jacobian_sub_le⟩
    intro x
    exact (h0.norm_jacobian_le x).trans hAnorm
  have hCub : HasCubicGrowth F (10 ^ 9) := by
    have h0 := hasCubicGrowth_affine A 0 (by positivity : (0 : ℝ) < 10 ^ 9)
    simpa only [← hF_eq] using h0
  have hc_eq : max (4 * (1000 : ℝ) * 0 * ((1 : ℕ) : ℝ)) (10 ^ 9) = (10 ^ 9 : ℝ) := by norm_num
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
  have hJ_all : ∀ x, jacobian F x = A := by
    intro x
    rw [hF_eq, jacobian_affine]
  have hF_e₁ : ∀ y : ℝ, F (y • e₁) = (10 * y) • e₁ := by
    intro y
    ext i
    fin_cases i <;>
      simp [F, A, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        EuclideanSpace.basisFun_apply]
  have hgrad_e₁ : ∀ y : ℝ,
      (jacobian F (y • e₁))ᵀ.toEuclideanLin (F (y • e₁)) = (100 * y) • e₁ := by
    intro y
    rw [hJ_all, hF_e₁]
    ext i
    fin_cases i <;>
      simp [A, e₁, Matrix.diagonal_transpose, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply]
    ring
  have hFx₀ : F x₀ = (1 / 5 : ℝ) • e₁ := by
    have h := hF_e₁ (1 / 50 : ℝ)
    norm_num at h
    exact h
  have hΔ₀ : ‖F x₀‖ ^ 2 = (1 / 25 : ℝ) := by
    rw [hFx₀, norm_smul, Real.norm_of_nonneg (by norm_num), he₁_norm]
    norm_num
  have hc_sqrt : (10 ^ 9 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (10 ^ 9) := by
    rw [Real.sqrt_eq_rpow]
  have hsqrt_gt : (31600 : ℝ) < Real.sqrt (10 ^ 9) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hT_ub :
      Nat.ceil (24 * ‖F x₀‖ ^ 2 * (10 ^ 9) ^ 2 / 1000 ^ 6 +
        24 * ‖F x₀‖ ^ 2 * 1000 ^ 2 /
          ((10 ^ 9 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (5 / 2 : ℝ))) ≤ 32 := by
    rw [hΔ₀, hc_sqrt, Real.one_rpow, mul_one]
    refine Nat.ceil_le.mpr ?_
    have hterm1 : 24 * (1 / 25 : ℝ) * (10 ^ 9 : ℝ) ^ 2 / (1000 : ℝ) ^ 6 = 24 / 25 := by norm_num
    have hterm2 : 24 * (1 / 25 : ℝ) * (1000 : ℝ) ^ 2 / Real.sqrt (10 ^ 9) ≤ 960000 / 31600 := by
      have hnum : 24 * (1 / 25 : ℝ) * (1000 : ℝ) ^ 2 = 960000 := by norm_num
      rw [hnum]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_gt.le
    linarith
  have hT_pos :
      0 < Nat.ceil (24 * ‖F x₀‖ ^ 2 * (10 ^ 9) ^ 2 / 1000 ^ 6 +
        24 * ‖F x₀‖ ^ 2 * 1000 ^ 2 /
          ((10 ^ 9 : ℝ) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (5 / 2 : ℝ))) := by
    refine Nat.ceil_pos.mpr ?_
    rw [hΔ₀]
    positivity
  let c : ℝ := 10 ^ 9
  let y : ℕ → ℝ := fun t ↦ (grlmSeq F x₀ c 1 t).ofLp 1
  have he₁_val : e₁.ofLp 1 = 1 := by simp [e₁, EuclideanSpace.basisFun_apply]
  have htraj : ∀ t ≤ 31,
      grlmSeq F x₀ c 1 t = y t • e₁ ∧
      (1 / 50 : ℝ) - (t : ℝ) / 15000 ≤ y t ∧ y t ≤ 1 / 50 := by
    intro t ht
    induction t with
    | zero =>
      have hy0 : y 0 = 1 / 50 := by
        simp [y, grlmSeq_zero, x₀, he₁_val]
      refine ⟨?_, ?_, ?_⟩
      · rw [grlmSeq_zero, hy0]
      · rw [hy0]; norm_num
      · rw [hy0]
    | succ k ih =>
      obtain ⟨hxk, hlb, hub⟩ := ih (Nat.le_of_succ_le ht)
      have hk_le : k ≤ 30 := Nat.lt_succ_iff.mp ht
      have hlb_val : (1 / 100 : ℝ) < y k := by
        have hk_real : (k : ℝ) ≤ 30 := by exact_mod_cast hk_le
        linarith
      have hgrad_k : (jacobian F (grlmSeq F x₀ c 1 k))ᵀ.toEuclideanLin
          (F (grlmSeq F x₀ c 1 k)) = (100 * y k) • e₁ := by
        rw [hxk]
        exact hgrad_e₁ (y k)
      have hgrad_norm : ‖(jacobian F (grlmSeq F x₀ c 1 k))ᵀ.toEuclideanLin
          (F (grlmSeq F x₀ c 1 k))‖ = 100 * y k := by
        rw [hgrad_k, norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
      have hlam_eq : grlmReg F c (grlmSeq F x₀ c 1 k) = Real.sqrt (10 ^ 9 * (100 * y k)) := by
        rw [grlmReg_def, hgrad_norm]
      have hlam_gt : (30000 : ℝ) < grlmReg F c (grlmSeq F x₀ c 1 k) := by
        rw [hlam_eq, Real.lt_sqrt (by norm_num)]
        nlinarith
      have hlam_pos : 0 < grlmReg F c (grlmSeq F x₀ c 1 k) := by linarith
      have hlam_pos_y : 0 < grlmReg F c (y k • e₁) := by rwa [← hxk]
      have hstep : grlmSeq F x₀ c 1 (k + 1) =
          (grlmReg F c (grlmSeq F x₀ c 1 k) /
            (100 + grlmReg F c (grlmSeq F x₀ c 1 k)) * y k) • e₁ := by
        rw [grlmSeq_succ, snapshotIdx_one, grlmStep_eq_sub, hgrad_k, hxk, hJ_all]
        have hinv := diagonal_mulVec_basis1 (d₀ := 1000) (d₁ := 10) hlam_pos_y (100 * y k)
        have h100 : (10 : ℝ) ^ 2 = 100 := by norm_num
        rw [h100] at hinv
        rw [hinv, ← hxk]
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        set lam := grlmReg F c (grlmSeq F x₀ c 1 k)
        have hden : (100 + lam) ≠ 0 := by positivity
        rw [hxk]
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hden]
        ring
      have hy_succ : y (k + 1) =
          grlmReg F c (grlmSeq F x₀ c 1 k) /
            (100 + grlmReg F c (grlmSeq F x₀ c 1 k)) * y k := by
        dsimp [y]
        rw [hstep]
        simp only [PiLp.smul_apply, smul_eq_mul, he₁_val, mul_one]
        rfl
      set lam := grlmReg F c (grlmSeq F x₀ c 1 k)
      have hlam_lt1 : lam / (100 + lam) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      have hy_ub : y (k + 1) ≤ 1 / 50 := by
        rw [hy_succ]
        exact (mul_le_of_le_one_left (by linarith) hlam_lt1).trans hub
      have hy_diff : y k - y (k + 1) = (100 * y k) / (100 + lam) := by
        rw [hy_succ]
        have hden : (100 + lam) ≠ 0 := by positivity
        field_simp [hden]
        ring
      have hdrop_ub : (100 * y k) / (100 + lam) ≤ 1 / 15000 := by
        have h1 : (100 * y k) / (100 + lam) ≤ (2 : ℝ) / 30100 :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
        linarith
      have hy_lb : (1 / 50 : ℝ) - ((k + 1 : ℕ) : ℝ) / 15000 ≤ y (k + 1) := by
        push_cast
        linarith
      exact ⟨by rw [hstep, hy_succ], hy_lb, hy_ub⟩
  rw [hc_eq]
  refine ⟨hLip, hCub, Nat.one_pos, one_dvd _, hT_pos, ?_⟩
  intro t ht hstat
  have ht31 : t ≤ 31 := Nat.le_of_lt_succ (ht.trans_le hT_ub)
  obtain ⟨hxt, hlb, _⟩ := htraj t ht31
  rw [isEpsStationary_iff, hxt, hgrad_e₁, norm_smul, Real.norm_of_nonneg (by
    have ht_real : (t : ℝ) ≤ 31 := by exact_mod_cast ht31
    linarith), he₁_norm, mul_one] at hstat
  have ht_real : (t : ℝ) ≤ 31 := by exact_mod_cast ht31
  linarith

/-! ### 2. Discrepancy in the Parametric AM--GM Exponent `2 + 1.25 α` vs `2 + 0.75 α` -/

/-- Asymptotic counterexample showing that replacing `2 + 0.75 α` with `2 + 1.25 α` fails for
every constant `C > 0` when `α = 4`, `β = 0`, `ε = d₀ ^ (-16 / 5)`, and `d₀ → ∞`. -/
theorem main_amgm_exponent_counterexample :
    let α : ℝ := 4
    let β : ℝ := 0
    ∀ C > 0, ∃ d₀ ≥ (1 : ℝ), ∃ ε > 0,
      d₀ ^ (3 + α) * ε ^ (-β) + d₀ ^ (3 - 1.5 * α) * ε ^ (-2.5 + 1.5 * β) +
        d₀ ^ (2 + 2 * α) * ε ^ (-2 * β) + d₀ ^ (2 - 0.5 * α) * ε ^ (-2.5 + 0.5 * β) <
      C * (d₀ ^ (3 - 0.25 * α) * ε ^ (-1.25 + 0.25 * β) +
        d₀ ^ (2 + 1.25 * α) * ε ^ (-1.25 - 0.75 * β)) := by
  dsimp only
  intro C hC
  let d₀ : ℝ := max 1 (5 / C)
  have hd₀_ge1 : (1 : ℝ) ≤ d₀ := le_max_left _ _
  have hd₀_pos : 0 < d₀ := zero_lt_one.trans_le hd₀_ge1
  have h5C : 5 ≤ C * d₀ := by
    have h1 : 5 / C ≤ d₀ := le_max_right _ _
    exact (div_le_iff₀' hC).mp h1
  let ε : ℝ := d₀ ^ (-16 / 5 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hd₀_pos _
  refine ⟨d₀, hd₀_ge1, ε, hε_pos, ?_⟩
  have hε0 : ε ^ (-(0 : ℝ)) = 1 := by simp
  have hε20 : ε ^ (-2 * (0 : ℝ)) = 1 := by simp
  have hε25 : ε ^ (-2.5 + 1.5 * (0 : ℝ)) = d₀ ^ (8 : ℝ) := by
    rw [show -2.5 + 1.5 * (0 : ℝ) = -5 / 2 by norm_num,
      show ε = d₀ ^ (-16 / 5 : ℝ) from rfl, ← Real.rpow_mul hd₀_pos.le]
    congr 1
    norm_num
  have hε25' : ε ^ (-2.5 + 0.5 * (0 : ℝ)) = d₀ ^ (8 : ℝ) := by
    rw [show -2.5 + 0.5 * (0 : ℝ) = -5 / 2 by norm_num,
      show ε = d₀ ^ (-16 / 5 : ℝ) from rfl, ← Real.rpow_mul hd₀_pos.le]
    congr 1
    norm_num
  have hε125a : ε ^ (-1.25 + 0.25 * (0 : ℝ)) = d₀ ^ (4 : ℝ) := by
    rw [show -1.25 + 0.25 * (0 : ℝ) = -5 / 4 by norm_num,
      show ε = d₀ ^ (-16 / 5 : ℝ) from rfl, ← Real.rpow_mul hd₀_pos.le]
    congr 1
    norm_num
  have hε125b : ε ^ (-1.25 - 0.75 * (0 : ℝ)) = d₀ ^ (4 : ℝ) := by
    rw [show -1.25 - 0.75 * (0 : ℝ) = -5 / 4 by norm_num,
      show ε = d₀ ^ (-16 / 5 : ℝ) from rfl, ← Real.rpow_mul hd₀_pos.le]
    congr 1
    norm_num
  rw [hε0, hε20, hε25, hε25', hε125a, hε125b]
  have hd38 : d₀ ^ (3 - 1.5 * (4 : ℝ)) * d₀ ^ (8 : ℝ) = d₀ ^ (5 : ℝ) := by
    rw [← Real.rpow_add hd₀_pos]
    congr 1
    norm_num
  have hd28 : d₀ ^ (2 - 0.5 * (4 : ℝ)) * d₀ ^ (8 : ℝ) = d₀ ^ (8 : ℝ) := by
    rw [← Real.rpow_add hd₀_pos]
    congr 1
    norm_num
  have hd74 : d₀ ^ (2 + 1.25 * (4 : ℝ)) * d₀ ^ (4 : ℝ) = d₀ ^ (11 : ℝ) := by
    rw [← Real.rpow_add hd₀_pos]
    congr 1
    norm_num
  rw [hd38, hd28, hd74,
    show (3 + (4 : ℝ)) = 7 by norm_num,
    show (2 + 2 * (4 : ℝ)) = 10 by norm_num,
    show (3 - 0.25 * (4 : ℝ)) = 2 by norm_num,
    mul_one, mul_one]
  have h7 : d₀ ^ (7 : ℝ) ≤ d₀ ^ (10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd₀_ge1 (by norm_num)
  have h5 : d₀ ^ (5 : ℝ) ≤ d₀ ^ (10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd₀_ge1 (by norm_num)
  have h8 : d₀ ^ (8 : ℝ) ≤ d₀ ^ (10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd₀_ge1 (by norm_num)
  have h11 : d₀ ^ (11 : ℝ) = d₀ * d₀ ^ (10 : ℝ) := by
    rw [show (11 : ℝ) = 1 + 10 by norm_num, Real.rpow_add hd₀_pos, Real.rpow_one]
  have hterm1 : 0 ≤ C * (d₀ ^ (2 : ℝ) * d₀ ^ (4 : ℝ)) := by positivity
  have h5d10 : 5 * d₀ ^ (10 : ℝ) ≤ C * d₀ ^ (11 : ℝ) := by
    rw [h11, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5C (Real.rpow_nonneg hd₀_pos.le _)
  have hd10_pos : 0 < d₀ ^ (10 : ℝ) := Real.rpow_pos_of_pos hd₀_pos _
  linarith

/-! ### 3. Discrepancy in `π(t)` vs `⌊t / m⌋` in the Local Superlinear Exponent -/

private lemma scalar1_norm_eq (a : ℝ) :
    ‖Matrix.diagonal (fun _ : Fin 1 ↦ a)‖ = |a| := by
  rw [Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

private lemma scalar1_id_matrix :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ 1) :=
  Matrix.diagonal_one.symm

private lemma scalar1_step_eq (c a : ℝ) (hc : 0 < c) (ha : 0 < a) (z : EuclideanSpace ℝ (Fin 1)) :
    let e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
    grlmStep (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) c z (a • e₀) =
      (a * Real.sqrt (c * a) / (1 + Real.sqrt (c * a))) • e₀ := by
  dsimp only
  set e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  have hid_eq : (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun y ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y + 0 := by
    ext y i
    simp [Matrix.toEuclideanLin]
  have hJ : ∀ x, jacobian (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x = 1 := by
    intro x
    rw [hid_eq, jacobian_affine]
  have hreg : grlmReg (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) c (a • e₀) =
      Real.sqrt (c * a) := by
    rw [grlmReg_def, hJ, Matrix.transpose_one]
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (a • e₀) = a • e₀ := by
      ext i
      simp [Matrix.toEuclideanLin]
    rw [id_eq, h1, norm_smul, Real.norm_of_nonneg ha.le, he₀_norm, mul_one]
  set lam := Real.sqrt (c * a)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (mul_pos hc ha)
  have hinv : (gramMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 + lam)⁻¹) := by
    rw [gramMatrix_one]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    have hden : (1 + lam) ≠ 0 := by positivity
    simp [hden]
  rw [grlmStep_eq_sub, hJ, hJ, hreg, Matrix.transpose_one, hinv]
  ext i
  fin_cases i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  simp only [id_eq]
  have hden : 1 + lam ≠ 0 := by positivity
  have he0_val : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have he0_zero : ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (a • e₀).ofLp) 0 = a := by
    rw [Matrix.one_mulVec]
    simp [he0_val]
  change a * e₀.ofLp 0 - (1 + lam)⁻¹ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (a • e₀).ofLp) 0 =
    a * lam / (1 + lam) * e₀.ofLp 0
  rw [he0_zero, he0_val]
  field_simp [hden]
  ring

private lemma scalar1_step_lb {a N K : ℝ} (hN : 0 < N) (hK : 0 < K)
    (ha : 1 / N ≤ a) (hNK : N < K ^ 2) :
    1 / (N * (K + 1)) < a * Real.sqrt a / (1 + Real.sqrt a) := by
  have ha_pos : 0 < a := (one_div_pos.mpr hN).trans_le ha
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hNa : 1 ≤ N * a := by
    calc
      (1 : ℝ) = N * (1 / N) := by field_simp [hN.ne']
      _ ≤ N * a := mul_le_mul_of_nonneg_left ha hN.le
  have hKsq : 1 < a * K ^ 2 := by
    calc
      (1 : ℝ) = (1 / N) * N := by field_simp [hN.ne']
      _ < a * K ^ 2 := mul_lt_mul' ha hNK hN.le ha_pos
  have hKsqrt : 1 < K * Real.sqrt a := by
    have hsq : 1 ^ 2 < (K * Real.sqrt a) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt ha_pos.le]
      linarith
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hcross : 1 + Real.sqrt a < N * (K + 1) * (a * Real.sqrt a) := by
    have h1 : 1 + Real.sqrt a < (K + 1) * Real.sqrt a := by linarith
    have h2 : (K + 1) * Real.sqrt a ≤ (N * a) * ((K + 1) * Real.sqrt a) :=
      le_mul_of_one_le_left (by positivity) hNa
    linarith
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

/-- Scalar identity system on `Fin 1` with `μ = L₁ = c = 1`, `L₂ = 0`, `m = 2`, and
`x₀ = (1/128) e₀` satisfying `‖x₀ - x*‖ = 1 / (32 (α₁ + α₂²))` yet violating the
`π(t) = m ⌊t / m⌋` exponent at `t = 4`. -/
theorem thm_LMlocal_pi_exp_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let L₁ : ℝ := 1
    let L₂ : ℝ := 0
    let μ : ℝ := 1
    let c : ℝ := 1
    let m : ℕ := 2
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let α₁ : ℝ := localAlpha₁ L₁ L₂ μ
    let α₂ : ℝ := localAlpha₂ L₁ c μ
    let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 128 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ 0
    HasBoundedLipJacobian F L₁ L₂ ∧
    IsNonDegenerateSolution F xStar μ ∧
    ‖x₀ - xStar‖ ≤ 1 / (32 * (α₁ + α₂ ^ 2)) ∧
    (1 / (2 * (α₁ + α₂ ^ 2))) *
        (1 / 2 : ℝ) ^
          (2 * (1 + (1 + (m : ℝ) / 2) ^ (snapshotIdx m 4 : ℝ)) *
            (1 + ((4 % m : ℕ) : ℝ) / 2)) <
      ‖grlmSeq F x₀ c m 4 - xStar‖ := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  have hid_eq : (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun y ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y + 0 := by
    ext y i
    simp [Matrix.toEuclideanLin]
  have h1norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [scalar1_id_matrix, scalar1_norm_eq, abs_one]
  have hLip : HasBoundedLipJacobian
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 0 := by
    simpa only [← hid_eq, h1norm] using
      hasBoundedLipJacobian_affine (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
  have hSol : IsNonDegenerateSolution
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 1 := by
    rw [isNonDegenerateSolution_iff]
    have hJ0 : jacobian (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      rw [hid_eq, jacobian_affine]
    exact ⟨rfl, one_pos, by rw [hJ0, minSingularValue_one]⟩
  have hα₁ : localAlpha₁ 1 0 1 = 0 := by simp [localAlpha₁_def]
  have hα₂ : localAlpha₂ 1 1 1 = 2 := by simp [localAlpha₂_def]
  have hx₀_init : ‖((1 / 128 : ℝ) • e₀) - 0‖ ≤
      1 / (32 * (localAlpha₁ 1 0 1 + localAlpha₂ 1 1 1 ^ 2)) := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one, hα₁, hα₂]
    norm_num
  set x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 128 : ℝ) • e₀
  let f : ℝ → ℝ := fun a ↦ a * Real.sqrt a / (1 + Real.sqrt a)
  have hseq : ∀ t, ∃ a > 0,
      grlmSeq (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x₀ 1 2 t = a • e₀ ∧
      (grlmSeq (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x₀ 1 2 (t + 1) =
        f a • e₀) := by
    intro t
    induction t with
    | zero =>
      refine ⟨1 / 128, by norm_num, ?_, ?_⟩
      · simp [grlmSeq_zero, x₀]
      · rw [grlmSeq_succ, snapshotIdx_zero, grlmSeq_zero]
        have hs := scalar1_step_eq 1 (1 / 128) one_pos (by norm_num) x₀
        simpa only [one_mul, x₀, e₀, f] using hs
    | succ k ih =>
      obtain ⟨ak, hak_pos, hxk, hxk1⟩ := ih
      have hfk_pos : 0 < f ak := by
        dsimp [f]
        positivity
      refine ⟨f ak, hfk_pos, hxk1, ?_⟩
      rw [grlmSeq_succ, hxk1]
      have hs := scalar1_step_eq 1 (f ak) one_pos hfk_pos
        (grlmSeq (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x₀ 1 2
          (snapshotIdx 2 (k + 1)))
      simpa only [one_mul] using hs
  obtain ⟨a₀, ha₀_pos, hx0_eq, hx1_eq⟩ := hseq 0
  obtain ⟨a₁, ha₁_pos, hx1_eq', hx2_eq⟩ := hseq 1
  obtain ⟨a₂, ha₂_pos, hx2_eq', hx3_eq⟩ := hseq 2
  obtain ⟨a₃, ha₃_pos, hx3_eq', hx4_eq⟩ := hseq 3
  obtain ⟨a₄, ha₄_pos, hx4_eq', _⟩ := hseq 4
  have ha0_val : a₀ = 1 / 128 := by
    have h0 : a₀ • e₀ = (1 / 128 : ℝ) • e₀ := by
      rw [← hx0_eq, grlmSeq_zero]
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simpa [e₀, EuclideanSpace.basisFun_apply] using h0'
  have ha1_val : a₁ = f a₀ := by
    have h0 : a₁ • e₀ = f a₀ • e₀ := hx1_eq'.symm.trans hx1_eq
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simpa [e₀, EuclideanSpace.basisFun_apply] using h0'
  have ha2_val : a₂ = f a₁ := by
    have h0 : a₂ • e₀ = f a₁ • e₀ := hx2_eq'.symm.trans hx2_eq
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simpa [e₀, EuclideanSpace.basisFun_apply] using h0'
  have ha3_val : a₃ = f a₂ := by
    have h0 : a₃ • e₀ = f a₂ • e₀ := hx3_eq'.symm.trans hx3_eq
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simpa [e₀, EuclideanSpace.basisFun_apply] using h0'
  have ha4_val : a₄ = f a₃ := by
    have h0 : a₄ • e₀ = f a₃ • e₀ := hx4_eq'.symm.trans hx4_eq
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simpa [e₀, EuclideanSpace.basisFun_apply] using h0'
  have ha1_lb : (1 / 1664 : ℝ) < a₁ := by
    rw [ha1_val, ha0_val]
    dsimp [f]
    have h := scalar1_step_lb (a := 1 / 128) (N := 128) (K := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_eq_of_lt (by norm_num) h
  have ha2_lb : (1 / 69888 : ℝ) < a₂ := by
    rw [ha2_val]
    dsimp [f]
    have h := scalar1_step_lb (a := a₁) (N := 1664) (K := 41)
      (by norm_num) (by norm_num) ha1_lb.le (by norm_num)
    exact lt_of_eq_of_lt (by norm_num) h
  have ha3_lb : (1 / 18590208 : ℝ) < a₃ := by
    rw [ha3_val]
    dsimp [f]
    have h := scalar1_step_lb (a := a₂) (N := 69888) (K := 265)
      (by norm_num) (by norm_num) ha2_lb.le (by norm_num)
    exact lt_of_eq_of_lt (by norm_num) h
  have ha4_lb : (1 / 80179567104 : ℝ) < a₄ := by
    rw [ha4_val]
    dsimp [f]
    have h := scalar1_step_lb (a := a₃) (N := 18590208) (K := 4312)
      (by norm_num) (by norm_num) ha3_lb.le (by norm_num)
    exact lt_of_eq_of_lt (by norm_num) h
  refine ⟨hLip, hSol, hx₀_init, ?_⟩
  have hpi : snapshotIdx 2 4 = 4 := by
    rw [snapshotIdx_def]
  have hmod : 4 % 2 = 0 := by decide
  have hlhs :
      (1 / (2 * (localAlpha₁ 1 0 1 + localAlpha₂ 1 1 1 ^ 2))) *
          (1 / 2 : ℝ) ^
            (2 * (1 + (1 + ((2 : ℕ) : ℝ) / 2) ^ (snapshotIdx 2 4 : ℝ)) *
              (1 + ((4 % 2 : ℕ) : ℝ) / 2)) = 1 / 2 ^ 37 := by
    rw [hα₁, hα₂, hpi, hmod]
    norm_num
  have hrhs : ‖grlmSeq (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x₀ 1 2 4 - 0‖ =
      a₄ := by
    rw [sub_zero, hx4_eq', norm_smul, Real.norm_of_nonneg ha₄_pos.le, he₀_norm, mul_one]
  rw [hlhs, hrhs]
  linarith

/-! ### 4. Discrepancy in `2 α₁ ‖z_t - x*‖` vs `4 α₁ ‖z_t - x_t‖` in `Lemma \ref{lm:superlm}` -/

private noncomputable def pwDeriv (t : ℝ) : ℝ :=
  min (1001 / 1000) (max 0 (1 - t))

private noncomputable def pwVal (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, pwDeriv s

private noncomputable def pwMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (pwVal (x.ofLp 0)) • EuclideanSpace.basisFun (Fin 1) ℝ 0

private lemma continuous_pwDeriv : Continuous pwDeriv :=
  Continuous.min continuous_const
    (Continuous.max continuous_const (continuous_const.sub continuous_id))

private lemma pwDeriv_zero : pwDeriv 0 = 1 := by
  simp [pwDeriv]
  norm_num

private lemma pwDeriv_abs_le (t : ℝ) : |pwDeriv t| ≤ 1001 / 1000 := by
  rw [abs_le]
  constructor
  · have h : (0 : ℝ) ≤ pwDeriv t := le_min (by norm_num) (le_max_left _ _)
    linarith
  · exact min_le_left _ _

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma pwDeriv_sub_abs_le (s t : ℝ) : |pwDeriv s - pwDeriv t| ≤ |s - t| := by
  have h1 : |pwDeriv s - pwDeriv t| ≤ |max (0 : ℝ) (1 - s) - max 0 (1 - t)| :=
    abs_min_const_sub_le _ _ _
  have h2 : |max (0 : ℝ) (1 - s) - max 0 (1 - t)| ≤ |1 - s - (1 - t)| :=
    abs_max_zero_sub_le _ _
  have h3 : |1 - s - (1 - t)| = |s - t| := by
    rw [show 1 - s - (1 - t) = -(s - t) by ring, abs_neg]
  exact h1.trans (h2.trans_eq h3)

private lemma pwDeriv_eq_one_sub {s : ℝ} (hs1 : -1 / 1000 ≤ s) (hs2 : s ≤ 1) :
    pwDeriv s = 1 - s := by
  rw [pwDeriv, max_eq_right (by linarith), min_eq_right (by linarith)]

private lemma pwVal_zero : pwVal 0 = 0 := by
  simp [pwVal]

private lemma pwVal_eq_quad {t : ℝ} (ht1 : -1 / 1000 ≤ t) (ht2 : t ≤ 1) :
    pwVal t = t - t ^ 2 / 2 := by
  rw [pwVal]
  have hcongr : Set.EqOn pwDeriv (fun s : ℝ ↦ 1 - s) (Set.uIcc 0 t) := by
    intro s hs
    have hsub : Set.uIcc 0 t ⊆ Set.Icc (-1 / 1000 : ℝ) 1 :=
      Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨ht1, ht2⟩
    exact pwDeriv_eq_one_sub (hsub hs).1 (hsub hs).2
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s := by
    intro s _
    have h1 := hasDerivAt_id s
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      have hsq := HasDerivAt.div_const (hasDerivAt_pow 2 s) (2 : ℝ)
      simpa using hsq
    exact h1.sub h2
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 - s) MeasureTheory.volume 0 t :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma pwVal_hasDerivAt (t : ℝ) : HasDerivAt pwVal (pwDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_pwDeriv.intervalIntegrable 0 t)
    continuous_pwDeriv.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_pwDeriv.continuousAt

private lemma pwMap_jacobian (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt pwMap
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (x.ofLp 0)))) x ∧
    jacobian pwMap x = Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (x.ofLp 0)) := by
  set e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : HasDerivAt pwVal (pwDeriv (x.ofLp 0)) (p0 x) := pwVal_hasDerivAt (x.ofLp 0)
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ pwVal (p0 y))
      (pwDeriv (x.ofLp 0) • p0) x :=
    hcomp.comp_hasFDerivAt x p0.hasFDerivAt
  have hmap : HasFDerivAt pwMap ((pwDeriv (x.ofLp 0) • p0).smulRight e₀) x :=
    hf.smul_const e₀
  have hclm : (pwDeriv (x.ofLp 0) • p0).smulRight e₀ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (x.ofLp 0))) := by
    ext1 v
    ext i
    fin_cases i
    simp [p0, e₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
      EuclideanSpace.basisFun_apply, mul_comm]
  rw [hclm] at hmap
  exact ⟨hmap, jacobian_eq_of_hasFDerivAt hmap (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)⟩

private lemma pwMap_step_eq (c a : ℝ) (z x : EuclideanSpace ℝ (Fin 1)) (ha : x.ofLp 0 = a) :
    let e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
    grlmStep pwMap c z x =
      (a - pwDeriv a * pwVal a / (pwDeriv (z.ofLp 0) ^ 2 +
        Real.sqrt (c * |pwDeriv a * pwVal a|))) • e₀ := by
  dsimp only
  set e₀ := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  have hJx : jacobian pwMap x = Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv a) := by
    rw [← ha]
    exact (pwMap_jacobian x).2
  have hJz : jacobian pwMap z = Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (z.ofLp 0)) :=
    (pwMap_jacobian z).2
  have hx_eq : x = a • e₀ := by
    ext i
    fin_cases i
    simp [ha, e₀, EuclideanSpace.basisFun_apply]
  have hFx : pwMap x = pwVal a • e₀ := by
    ext i
    fin_cases i
    simp [pwMap, ha, e₀, EuclideanSpace.basisFun_apply]
  have hgrad : (jacobian pwMap x)ᵀ.toEuclideanLin (pwMap x) = (pwDeriv a * pwVal a) • e₀ := by
    rw [hJx, hFx, Matrix.diagonal_transpose]
    ext i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, e₀, EuclideanSpace.basisFun_apply]
    ring
  have hgrad_norm : ‖(jacobian pwMap x)ᵀ.toEuclideanLin (pwMap x)‖ = |pwDeriv a * pwVal a| := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  set lam := Real.sqrt (c * |pwDeriv a * pwVal a|)
  have hreg : grlmReg pwMap c x = lam := by
    rw [grlmReg_def, hgrad_norm]
  have hgram : gramMatrix (jacobian pwMap z) =
      Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (z.ofLp 0) ^ 2) := by
    rw [hJz, gramMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [sq]
  have hinv : (gramMatrix (jacobian pwMap z) + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (pwDeriv (z.ofLp 0) ^ 2 + lam)⁻¹) := by
    rw [hgram]
    ext i j
    fin_cases i; fin_cases j
    simp [Ring.inverse_eq_inv]
  rw [grlmStep_eq_sub, hreg, hinv, hgrad]
  conv_lhs => lhs; rw [hx_eq]
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, e₀, EuclideanSpace.basisFun_apply,
    div_eq_mul_inv, mul_comm]

/-- Continuously differentiable piecewise-quadratic map on `Fin 1` with `L₁ = 1001/1000`,
`L₂ = 1`, `μ = 1`, `m = 2`, `c = 10⁻¹⁶`, and `x₀ = (1/25) e₀`, showing that at `t = 1` both
`x₁` and `z₁ = x₀` lie in the local region `S` while
`α₁ ‖x₁ - x*‖² + α₂ ‖x₁ - x*‖^(3/2) + 2 α₁ ‖z₁ - x*‖ ‖x₁ - x*‖ < ‖x₂ - x*‖`. -/
theorem lm_superlm_two_alpha1_counterexample :
    let L₁ : ℝ := 1001 / 1000
    let L₂ : ℝ := 1
    let μ : ℝ := 1
    let c : ℝ := 1 / 10 ^ 16
    let m : ℕ := 2
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 25 : ℝ) • EuclideanSpace.basisFun (Fin 1) ℝ 0
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ∃ F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      HasBoundedLipJacobian F L₁ L₂ ∧
      IsNonDegenerateSolution F xStar μ ∧
      0 < c ∧
      ‖grlmSeq F x₀ c m 1 - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) ∧
      ‖grlmSnap F x₀ c m 1 - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) ∧
      α₁ * ‖grlmSeq F x₀ c m 1 - xStar‖ ^ 2 +
          α₂ * ‖grlmSeq F x₀ c m 1 - xStar‖ ^ (3 / 2 : ℝ) +
          2 * α₁ * ‖grlmSnap F x₀ c m 1 - xStar‖ * ‖grlmSeq F x₀ c m 1 - xStar‖ <
        ‖grlmSeq F x₀ c m 2 - xStar‖ := by
  dsimp only
  refine ⟨pwMap, ?_⟩
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  set L₁ : ℝ := 1001 / 1000
  set L₂ : ℝ := 1
  set μ : ℝ := 1
  set c : ℝ := 1 / 10 ^ 16
  set x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 25 : ℝ) • e₀
  have hLip : HasBoundedLipJacobian pwMap L₁ L₂ := by
    refine ⟨fun x ↦ (pwMap_jacobian x).1.differentiableAt, by norm_num, by norm_num, ?_, ?_⟩
    · intro x
      rw [(pwMap_jacobian x).2, scalar1_norm_eq]
      exact pwDeriv_abs_le (x.ofLp 0)
    · intro x y
      rw [(pwMap_jacobian x).2, (pwMap_jacobian y).2]
      have hsub : Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (x.ofLp 0)) -
          Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (y.ofLp 0)) =
          Matrix.diagonal (fun _ : Fin 1 ↦ pwDeriv (x.ofLp 0) - pwDeriv (y.ofLp 0)) := by
        ext i j
        fin_cases i; fin_cases j
        simp
      rw [hsub, scalar1_norm_eq, one_mul]
      have hdiff : |pwDeriv (x.ofLp 0) - pwDeriv (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| :=
        pwDeriv_sub_abs_le _ _
      have hnorm : |x.ofLp 0 - y.ofLp 0| = ‖x - y‖ := by
        have hsq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp
        have h1 : |x.ofLp 0 - y.ofLp 0| ^ 2 = ‖x - y‖ ^ 2 := by rw [sq_abs, hsq]
        exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp h1
      linarith
  have hSol : IsNonDegenerateSolution pwMap 0 μ := by
    rw [isNonDegenerateSolution_iff]
    have hF0 : pwMap 0 = 0 := by
      ext i
      simp [pwMap, pwVal_zero]
    have hJ0 : jacobian pwMap 0 = 1 := by
      rw [(pwMap_jacobian 0).2]
      ext i j
      fin_cases i; fin_cases j
      simp [pwDeriv_zero]
    exact ⟨hF0, one_pos, by rw [hJ0, minSingularValue_one]⟩
  have hx₀_coord : x₀.ofLp 0 = 1 / 25 := by
    simp [x₀, e₀, EuclideanSpace.basisFun_apply]
  have hstep1 := pwMap_step_eq c (1 / 25) x₀ x₀ hx₀_coord
  dsimp only at hstep1
  have hx₁_eq : grlmSeq pwMap x₀ c 2 1 =
      (1 / 25 - pwDeriv (1 / 25) * pwVal (1 / 25) /
        (pwDeriv (1 / 25) ^ 2 + Real.sqrt (c * |pwDeriv (1 / 25) * pwVal (1 / 25)|))) • e₀ := by
    rw [grlmSeq_succ, snapshotIdx_zero, grlmSeq_zero]
    simpa only [hx₀_coord, e₀] using hstep1
  have hpwD0 : pwDeriv (1 / 25) = 24 / 25 :=
    (pwDeriv_eq_one_sub (s := 1 / 25) (by norm_num) (by norm_num)).trans (by norm_num)
  have hpwV0 : pwVal (1 / 25) = 49 / 1250 := by
    rw [pwVal_eq_quad (t := 1 / 25) (by norm_num) (by norm_num)]
    norm_num
  set lam₀ := Real.sqrt (c * |pwDeriv (1 / 25) * pwVal (1 / 25)|)
  have hlam₀_pos : 0 < lam₀ := by
    dsimp [lam₀]
    rw [hpwD0, hpwV0]
    positivity
  have hlam₀_lt : lam₀ < 1 / 10 ^ 8 := by
    dsimp [lam₀]
    rw [hpwD0, hpwV0, Real.sqrt_lt' (by positivity)]
    norm_num [c]
  set x₁ := grlmSeq pwMap x₀ c 2 1
  set x₁_c : ℝ := x₁.ofLp 0
  have hx₁_c_eq : x₁_c = 1 / 25 - (588 / 15625 : ℝ) / (576 / 625 + lam₀) := by
    have h1 : x₁ = (1 / 25 - (588 / 15625 : ℝ) / (576 / 625 + lam₀)) • e₀ := by
      have hx1' := hx₁_eq
      rw [hpwD0, hpwV0] at hx1'
      norm_num at hx1'
      exact hx1'
    dsimp [x₁_c]
    rw [h1]
    simp [e₀, EuclideanSpace.basisFun_apply]
  have hx₁_vec : x₁ = x₁_c • e₀ := by
    ext i
    fin_cases i
    simp [x₁_c, e₀, EuclideanSpace.basisFun_apply]
  have hx₁_lb : (-1 / 1200 : ℝ) < x₁_c := by
    rw [hx₁_c_eq]
    have hdiv : (588 / 15625 : ℝ) / (576 / 625 + lam₀) < (588 / 15625 : ℝ) / (576 / 625) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hx₁_ub : x₁_c < -1 / 1201 := by
    rw [hx₁_c_eq]
    have hdiv : (588 / 15625 : ℝ) / (576 / 625 + 1 / 10 ^ 8) <
        (588 / 15625 : ℝ) / (576 / 625 + lam₀) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  set u : ℝ := -x₁_c
  have hu_lb : (1 / 1201 : ℝ) < u := by linarith
  have hu_ub : u < 1 / 1200 := by linarith
  have hu_pos : 0 < u := by linarith
  have hz₁_eq : grlmSnap pwMap x₀ c 2 1 = x₀ := by
    rw [grlmSnap_def, show snapshotIdx 2 1 = 0 by rw [snapshotIdx_def], grlmSeq_zero]
  have hx₁_norm : ‖x₁ - 0‖ = u := by
    rw [sub_zero, hx₁_vec, norm_smul, Real.norm_of_nonpos (by linarith), he₀_norm, mul_one]
  have hz₁_norm : ‖grlmSnap pwMap x₀ c 2 1 - 0‖ = 1 / 25 := by
    rw [hz₁_eq, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hx₀_ball :
      (1 / 25 : ℝ) ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) := by
    rw [le_min_iff]
    norm_num [L₁, L₂, μ, c]
  have hx₁_ball : ‖x₁ - 0‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) := by
    rw [hx₁_norm]
    exact le_trans (by linarith) hx₀_ball
  have hz₁_ball :
      ‖grlmSnap pwMap x₀ c 2 1 - 0‖ ≤
        min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) := by
    rw [hz₁_norm]
    exact hx₀_ball
  have hstep2 := pwMap_step_eq c x₁_c x₀ x₁ rfl
  dsimp only at hstep2
  have hx₂_eq : grlmSeq pwMap x₀ c 2 2 =
      (x₁_c - pwDeriv x₁_c * pwVal x₁_c / (pwDeriv (x₀.ofLp 0) ^ 2 +
        Real.sqrt (c * |pwDeriv x₁_c * pwVal x₁_c|))) • e₀ := by
    rw [grlmSeq_succ]
    have hsnap : grlmSeq pwMap x₀ c 2 (snapshotIdx 2 1) = x₀ := by
      rw [show snapshotIdx 2 1 = 0 by rw [snapshotIdx_def], grlmSeq_zero]
    rw [hsnap]
    exact hstep2
  have hpwD1 : pwDeriv x₁_c = 1 + u := by
    rw [pwDeriv_eq_one_sub (by linarith) (by linarith)]
    ring
  have hpwV1 : pwVal x₁_c = -(u + u ^ 2 / 2) := by
    rw [pwVal_eq_quad (by linarith) (by linarith)]
    have hux : x₁_c = -u := by ring
    rw [hux]
    ring
  set lam₁ := Real.sqrt (c * |pwDeriv x₁_c * pwVal x₁_c|)
  have hlam₁_nn : 0 ≤ lam₁ := Real.sqrt_nonneg _
  have hlam₁_lt : lam₁ < 1 / 10 ^ 8 := by
    dsimp [lam₁]
    rw [hpwD1, hpwV1, Real.sqrt_lt' (by positivity)]
    have hprod_lt : |(1 + u) * -(u + u ^ 2 / 2)| < 1 := by
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
    have hc_pos : (0 : ℝ) < c := by positivity
    nlinarith [show c < 1 by norm_num [c]]
  have hx₂_coord_gt :
      (48 / 577 : ℝ) * u <
        x₁_c - pwDeriv x₁_c * pwVal x₁_c / (pwDeriv (x₀.ofLp 0) ^ 2 + lam₁) := by
    rw [hx₀_coord, hpwD0, hpwD1, hpwV1]
    have hnum_gt : u ≤ -((1 + u) * -(u + u ^ 2 / 2)) := by
      have heq : -((1 + u) * -(u + u ^ 2 / 2)) = u + (3 / 2 : ℝ) * u ^ 2 + u ^ 3 / 2 := by ring
      rw [heq]
      nlinarith [pow_nonneg hu_pos.le 3]
    have hden_lt : (24 / 25 : ℝ) ^ 2 + lam₁ < 576 / 625 + 1 / 10 ^ 8 := by linarith
    have hdiv_gt :
        u / (576 / 625 + 1 / 10 ^ 8) <
          (-((1 + u) * -(u + u ^ 2 / 2))) / ((24 / 25 : ℝ) ^ 2 + lam₁) := by
      calc
        u / (576 / 625 + 1 / 10 ^ 8)
          < u / ((24 / 25 : ℝ) ^ 2 + lam₁) :=
            div_lt_div_of_pos_left hu_pos (by positivity) hden_lt
        _ ≤ (-((1 + u) * -(u + u ^ 2 / 2))) / ((24 / 25 : ℝ) ^ 2 + lam₁) :=
            div_le_div_of_nonneg_right hnum_gt (by positivity)
    have heq2 : x₁_c - (1 + u) * -(u + u ^ 2 / 2) / ((24 / 25 : ℝ) ^ 2 + lam₁) =
        -u + (-((1 + u) * -(u + u ^ 2 / 2))) / ((24 / 25 : ℝ) ^ 2 + lam₁) := by
      have hux : x₁_c = -u := by ring
      rw [hux]
      ring
    rw [heq2]
    have hcoeff : (48 / 577 : ℝ) + 1 < 1 / (576 / 625 + 1 / 10 ^ 8) := by norm_num
    have hmul := mul_lt_mul_of_pos_right hcoeff hu_pos
    rw [one_div_mul_eq_div] at hmul
    linarith only [hmul, hdiv_gt]
  have hx₂_norm_gt : (48 / 577 : ℝ) * u < ‖grlmSeq pwMap x₀ c 2 2 - 0‖ := by
    rw [sub_zero, hx₂_eq]
    have hcpos : 0 < x₁_c - pwDeriv x₁_c * pwVal x₁_c / (pwDeriv (x₀.ofLp 0) ^ 2 + lam₁) := by
      linarith
    rw [norm_smul, Real.norm_of_nonneg hcpos.le, he₀_norm, mul_one]
    exact hx₂_coord_gt
  refine ⟨hLip, hSol, by positivity, hx₁_ball, hz₁_ball, ?_⟩
  have hrhs_lt :
      localAlpha₁ L₁ L₂ μ * ‖x₁ - 0‖ ^ 2 + localAlpha₂ L₁ c μ * ‖x₁ - 0‖ ^ (3 / 2 : ℝ) +
          2 * localAlpha₁ L₁ L₂ μ * ‖grlmSnap pwMap x₀ c 2 1 - 0‖ * ‖x₁ - 0‖ <
        (48 / 577 : ℝ) * u := by
    rw [hx₁_norm, hz₁_norm]
    have hα₁ : localAlpha₁ L₁ L₂ μ = 1001 / 1000 := by
      norm_num [localAlpha₁_def, L₁, L₂, μ]
    have hα₂ : localAlpha₂ L₁ c μ = 2002 / 10 ^ 11 := by
      rw [localAlpha₂_def]
      have hsqrtc : Real.sqrt c = 1 / 10 ^ 8 := by
        rw [show c = (1 / 10 ^ 8) ^ 2 by norm_num [c], Real.sqrt_sq (by positivity)]
      rw [hsqrtc]
      norm_num [L₁, μ]
    have hu_rpow : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_u : Real.sqrt u ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    rw [hα₁, hα₂, hu_rpow]
    have hu_sq : u ^ 2 < (1 / 1200 : ℝ) * u := by nlinarith only [hu_pos, hu_ub]
    have hu_sqrt : u * Real.sqrt u ≤ u := mul_le_of_le_one_right hu_pos.le hsqrt_u
    linarith only [hu_sq, hu_sqrt, hu_pos]
  exact hrhs_lt.trans hx₂_norm_gt

end Papers.arxiv_2412_08561
