module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v1),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_18131.EnsembleOCP
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearization and Time-Discretization of Bilinear Systems

Formalization of Section III (`\label{sec:linearization_discretization}`) of Luke S. Baker,
Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, *"Convergence of
Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems"*
(`arXiv:2403.18131v1`), in Lean with standard Lean axioms.

## Source correspondence

- **Time grids, ZOH control, and exact transition (`\eqref{eq:transition}`)**: `TimeGrid`,
  `TimeGrid.uniform`, `stepSize`, `stepSize_pos`, `sum_stepSize_eq`, `zohControl`,
  `zohControl_eq_of_mem_Ico`, `zohTransitionMatrix`, `zohStep`, `zohRollout`,
  `bilinearFlow_const_eq_exp_mulVec`, `bilinearFlow_zohStep_eq`.
- **Section III-A (`\label{sec:disc_then_lin}`, `\eqref{eq:discrete_lin}`, `\eqref{eq:A}`,
  `\eqref{eq:B}`)**: `discThenLinA`, `discThenLinB`, `discThenLinStep`, `discThenLinRollout`.
- **Section III-B (`\eqref{eq:lin_sys}`, `\eqref{eq:lin_discrete}`)**: `nominalSubintervalState`,
  `linControlMatrix`, `IsLinearizedTrajectory`, `linThenDiscB`, `linThenDiscStep`,
  `linThenDiscRollout`, `variationalSubinterval_eq_linThenDiscStep`, `hasFDerivAt_zohStep`,
  `hasDerivAt_zohStep_line`.
- **Proposition 1 (`\eqref{eq:left_endpoint_transition}`, `\eqref{eq:error_evolution}`, and
  `O(\Delta t_k^2)` / `O(T \max_k \Delta t_k)` convergence)**: `leftEndpointQuad_linThenDiscB_eq`,
  `leftEndpoint_error_evolution`, `prop_leftEndpoint_eq_discrete_lin`,
  `norm_linThenDiscB_sub_discThenLinB_le`, `norm_linThenDiscRollout_sub_discThenLinRollout_le`.
- **Source discrepancies**: `README.md#formalization-notes` (Section III-A lines 272–273 and
  line 323
  on non-commuting matrix exponential derivatives, witnessed by
  `noncommuting_exp_deriv_ne_discThenLinB`).
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2403_18131

namespace Discretization

/-! ### Private Matrix Exponential, Integral, and Operator-Norm Helpers -/

section Helpers

open scoped Matrix.Norms.Operator

private def mulVecRightLM {n m : ℕ} (x : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun M := M.mulVec x
  map_add' M₁ M₂ := Matrix.add_mulVec M₁ M₂ x
  map_smul' c M := Matrix.smul_mulVec c M x

private theorem norm_mulVecCLM_eq_linfty_opNorm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ‖M.mulVecLin.toContinuousLinearMap‖ = ‖M‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Matrix.linfty_opNorm_mulVec M)) ?_
  rw [Matrix.linfty_opNorm_def,
    ← NNReal.coe_mk ‖M.mulVecLin.toContinuousLinearMap‖ (norm_nonneg _),
    NNReal.coe_le_coe, Finset.sup_le_iff]
  intro j _; rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_sum]
  let v : Fin m → ℝ := fun i ↦ if 0 ≤ M j i then 1 else -1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    dsimp [v]; split_ifs <;> norm_num
  have hrow : (∑ i : Fin m, ‖M j i‖₊ : ℝ) = ‖(M.mulVecLin.toContinuousLinearMap v) j‖ := by
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Real.norm_eq_abs, coe_nnNorm]
    have hterm : ∀ i : Fin m, |M j i| = M j i * v i := fun i ↦ by
      dsimp [v]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
    simp_rw [hterm]
    exact (abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by rw [← hterm]; exact abs_nonneg _)).symm
  rw [hrow]
  exact ((norm_le_pi_norm (M.mulVecLin.toContinuousLinearMap v) j).trans
    (M.mulVecLin.toContinuousLinearMap.le_opNorm v)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)

private noncomputable def mulVecBilinCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ({ toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
     map_add' := fun M₁ M₂ ↦ by ext v j; simp
     map_smul' := fun c M ↦ by ext v j; simp } :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).mkContinuous 1
    (fun M ↦ by simp [norm_mulVecCLM_eq_linfty_opNorm])

private theorem norm_exp_le_real_exp_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
  rw [NormedSpace.exp_eq_tsum_rat, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_rat]
  have hterm : ∀ k : ℕ,
      ‖((Nat.factorial k : ℚ)⁻¹) • M ^ k‖ ≤ ‖((Nat.factorial k : ℚ)⁻¹) • ‖M‖ ^ k‖ := fun k ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg M) k)]
    have hpow : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
      cases k with
      | zero =>
        simp only [pow_zero]
        rw [Matrix.linfty_opNorm_def]
        exact_mod_cast Finset.sup_le fun j _ ↦ by simp [Matrix.one_apply, apply_ite nnNorm]
      | succ k => exact norm_pow_le' M (Nat.succ_pos k)
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hsum₂ : Summable fun k : ℕ ↦ ‖((Nat.factorial k : ℚ)⁻¹) • ‖M‖ ^ k‖ :=
    NormedSpace.norm_expSeries_summable' ‖M‖
  have hsum₁ : Summable fun k : ℕ ↦ ‖((Nat.factorial k : ℚ)⁻¹) • M ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum₂
  refine (norm_tsum_le_tsum_norm hsum₁).trans ((hsum₁.tsum_le_tsum hterm hsum₂).trans ?_)
  refine le_of_eq (tsum_congr fun k ↦ ?_)
  rw [Real.norm_of_nonneg]
  positivity

private theorem norm_exp_smul_le_of_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (M : Matrix (Fin n) (Fin n) ℝ) : ‖NormedSpace.exp (t • M)‖ ≤ Real.exp (t * ‖M‖) := by
  refine (norm_exp_le_real_exp_norm (t • M)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht]

private theorem norm_mulVec_le_opNorm_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m → ℝ) : ‖M.mulVec v‖ ≤ ‖M‖ * ‖v‖ :=
  Matrix.linfty_opNorm_mulVec M v

private theorem opNorm_mulVec_le_of_entry_bound {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hM : ∀ j i, |M j i| ≤ C) :
    ‖M.mulVecLin.toContinuousLinearMap‖ ≤ (m : ℝ) * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Real.norm_eq_abs]
  calc |∑ i : Fin m, M j i * v i|
      ≤ ∑ i : Fin m, |M j i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, C * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hM j i) ((Real.norm_eq_abs (v i)).symm ▸ norm_le_pi_norm v i)
          (abs_nonneg _) hC
    _ = (m : ℝ) * C * ‖v‖ := by simp [mul_assoc]

private theorem hasDerivAt_exp_smul_sub_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (t_next τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t_next - s) • M))
      (-M * NormedSpace.exp ((t_next - τ) • M)) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ t_next - s) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub t_next
  exact ((hasDerivAt_exp_smul_const' M (t_next - τ)).scomp τ h1).congr_deriv
    (by simp only [neg_smul, one_smul, neg_mul]; rfl)

private theorem duhamel_exp_sub_eq {n : ℕ} (M₀ δM : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • (M₀ + δM)) - NormedSpace.exp (t • M₀) =
      ∫ τ in (0 : ℝ)..t,
        NormedSpace.exp ((t - τ) • M₀) * δM * NormedSpace.exp (τ • (M₀ + δM)) := by
  let Φ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦
    NormedSpace.exp ((t - τ) • M₀) * NormedSpace.exp (τ • (M₀ + δM))
  let Φ' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦
    NormedSpace.exp ((t - τ) • M₀) * δM * NormedSpace.exp (τ • (M₀ + δM))
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt Φ (Φ' τ) τ := fun τ _ ↦ by
    refine ((hasDerivAt_exp_smul_sub_mul M₀ t τ).mul
      (hasDerivAt_exp_smul_const' (M₀ + δM) τ)).congr_deriv ?_
    have hcomm : M₀ * NormedSpace.exp ((t - τ) • M₀) =
        NormedSpace.exp ((t - τ) • M₀) * M₀ :=
      ((Commute.refl M₀).smul_right (t - τ)).exp_right.eq
    simp only [Φ', Matrix.neg_mul, add_mul, mul_add, Matrix.mul_assoc, hcomm]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have hΦt : Φ t = NormedSpace.exp (t • (M₀ + δM)) := by simp [Φ]
  have hΦ0 : Φ 0 = NormedSpace.exp (t • M₀) := by simp [Φ]
  rw [hΦt, hΦ0] at hftc
  exact hftc.symm

private theorem norm_exp_smul_sub_le {n : ℕ} (M₀ δM : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    ‖NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀)‖ ≤
      T * ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖)) := by
  rw [duhamel_exp_sub_eq M₀ δM τ]
  have hC : ∀ u ∈ uIoc (0 : ℝ) τ,
      ‖NormedSpace.exp ((τ - u) • M₀) * δM * NormedSpace.exp (u • (M₀ + δM))‖ ≤
        ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖)) := fun u hu ↦ by
    rw [uIoc_of_le hτ0] at hu
    have h1 := norm_exp_smul_le_of_nonneg (sub_nonneg.mpr hu.2) M₀
    have h2 := norm_exp_smul_le_of_nonneg hu.1.le (M₀ + δM)
    have hexp1 : Real.exp ((τ - u) * ‖M₀‖) ≤ Real.exp (T * ‖M₀‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (norm_nonneg _))
    have hexp2 : Real.exp (u * ‖M₀ + δM‖) ≤ Real.exp (T * (‖M₀‖ + ‖δM‖)) :=
      Real.exp_le_exp.mpr (mul_le_mul (hu.2.trans hτT) (norm_add_le _ _) (norm_nonneg _) hT)
    calc ‖NormedSpace.exp ((τ - u) • M₀) * δM * NormedSpace.exp (u • (M₀ + δM))‖
        ≤ (‖NormedSpace.exp ((τ - u) • M₀)‖ * ‖δM‖) * ‖NormedSpace.exp (u • (M₀ + δM))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp (T * ‖M₀‖) * ‖δM‖) * Real.exp (T * (‖M₀‖ + ‖δM‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h1.trans hexp1) (norm_nonneg _))
            (h2.trans hexp2) (norm_nonneg _) (by positivity)
      _ = ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
  calc ‖∫ u in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - u) • M₀) * δM * NormedSpace.exp (u • (M₀ + δM))‖
      ≤ (‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖))) * |τ - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ (‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖))) * T := by
        rw [sub_zero, abs_of_nonneg hτ0]
        exact mul_le_mul_of_nonneg_left hτT (by positivity)
    _ = T * ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + ‖δM‖)) := by ring

private noncomputable def duhamelMatrixLM {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun δM := ∫ τ in (0 : ℝ)..Δt,
    NormedSpace.exp ((Δt - τ) • M₀) * δM * NormedSpace.exp (τ • M₀)
  map_add' δM₁ δM₂ := by
    simp_rw [mul_add, add_mul]
    exact intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 Δt)
      (Continuous.intervalIntegrable (by fun_prop) 0 Δt)
  map_smul' c δM := by
    simp only [RingHom.id_apply]
    have h : (fun τ ↦ NormedSpace.exp ((Δt - τ) • M₀) * (c • δM) * NormedSpace.exp (τ • M₀)) =
        fun τ ↦ c • (NormedSpace.exp ((Δt - τ) • M₀) * δM * NormedSpace.exp (τ • M₀)) := by
      ext τ; simp
    rw [h, intervalIntegral.integral_smul]

private theorem abs_mem_uIoc_le {Δt τ : ℝ} (hτ : τ ∈ uIoc (0 : ℝ) Δt) : |τ| ≤ |Δt| := by
  rcases le_total 0 Δt with h | h
  · rw [uIoc_of_le h] at hτ; rw [abs_of_nonneg hτ.1.le, abs_of_nonneg h]; exact hτ.2
  · rw [uIoc_of_ge h] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h]; linarith [hτ.1]

private theorem abs_sub_mem_uIoc_le {Δt τ : ℝ} (hτ : τ ∈ uIoc (0 : ℝ) Δt) : |Δt - τ| ≤ |Δt| := by
  rcases le_total 0 Δt with h | h
  · rw [uIoc_of_le h] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg h]; linarith [hτ.1]
  · rw [uIoc_of_ge h] at hτ
    rw [abs_of_nonpos (sub_nonpos.mpr hτ.1.le), abs_of_nonpos h]; linarith [hτ.2]

private noncomputable def duhamelMatrixDeriv {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (duhamelMatrixLM M₀ Δt).mkContinuous
    (|Δt| * Real.exp (|Δt| * ‖M₀‖) * Real.exp (|Δt| * ‖M₀‖)) fun δM ↦ by
      have hC : ∀ τ ∈ uIoc (0 : ℝ) Δt,
          ‖NormedSpace.exp ((Δt - τ) • M₀) * δM * NormedSpace.exp (τ • M₀)‖ ≤
            (Real.exp (|Δt| * ‖M₀‖) * Real.exp (|Δt| * ‖M₀‖)) * ‖δM‖ := fun τ hτ ↦ by
        have h1 : ‖NormedSpace.exp ((Δt - τ) • M₀)‖ ≤ Real.exp (|Δt| * ‖M₀‖) :=
          (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.mpr (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_sub_mem_uIoc_le hτ) (norm_nonneg _)))
        have h2 : ‖NormedSpace.exp (τ • M₀)‖ ≤ Real.exp (|Δt| * ‖M₀‖) :=
          (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.mpr (by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_mem_uIoc_le hτ) (norm_nonneg _)))
        calc ‖NormedSpace.exp ((Δt - τ) • M₀) * δM * NormedSpace.exp (τ • M₀)‖
            ≤ (‖NormedSpace.exp ((Δt - τ) • M₀)‖ * ‖δM‖) * ‖NormedSpace.exp (τ • M₀)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (Real.exp (|Δt| * ‖M₀‖) * ‖δM‖) * Real.exp (|Δt| * ‖M₀‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
                (by positivity)
          _ = (Real.exp (|Δt| * ‖M₀‖) * Real.exp (|Δt| * ‖M₀‖)) * ‖δM‖ := by ring
      calc ‖∫ τ in (0 : ℝ)..Δt,
              NormedSpace.exp ((Δt - τ) • M₀) * δM * NormedSpace.exp (τ • M₀)‖
          ≤ ((Real.exp (|Δt| * ‖M₀‖) * Real.exp (|Δt| * ‖M₀‖)) * ‖δM‖) * |Δt - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hC
        _ = (|Δt| * Real.exp (|Δt| * ‖M₀‖) * Real.exp (|Δt| * ‖M₀‖)) * ‖δM‖ := by
            rw [sub_zero]; ring

private theorem hasFDerivAt_exp_smul_matrix {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ ↦ NormedSpace.exp (Δt • M))
      (duhamelMatrixDeriv M₀ Δt) M₀ := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  let T : ℝ := |Δt|
  have hT : 0 ≤ T := abs_nonneg Δt
  let C : ℝ := T * (T * Real.exp (T * ‖M₀‖) * Real.exp (T * (2 * ‖M₀‖ + 1)))
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun δM : Matrix (Fin n) (Fin n) ℝ ↦ ‖δM‖ ^ 2)
    ?_ (((Asymptotics.isLittleO_pow_id (n := 2) (by norm_num)).comp_tendsto
      tendsto_norm_zero).of_norm_right)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin n) (Fin n) ℝ) zero_lt_one] with δM hδM
  rw [mem_ball_zero_iff] at hδM
  have hsub : NormedSpace.exp (Δt • (M₀ + δM)) - NormedSpace.exp (Δt • M₀) -
      duhamelMatrixDeriv M₀ Δt δM =
      ∫ τ in (0 : ℝ)..Δt, NormedSpace.exp ((Δt - τ) • M₀) * δM *
        (NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀)) := by
    rw [duhamel_exp_sub_eq M₀ δM Δt]
    change (∫ τ in (0 : ℝ)..Δt, _) - (∫ τ in (0 : ℝ)..Δt, _) = _
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 Δt)
      (Continuous.intervalIntegrable (by fun_prop) 0 Δt)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp [mul_sub]
  have hbound : ∀ τ ∈ uIoc (0 : ℝ) Δt,
      ‖NormedSpace.exp ((Δt - τ) • M₀) * δM *
        (NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀))‖ ≤
        (T * Real.exp (T * ‖M₀‖) * Real.exp (T * (2 * ‖M₀‖ + 1))) * ‖δM‖ ^ 2 := fun τ hτ ↦ by
    have hτ_abs : |τ| ≤ T := abs_mem_uIoc_le hτ
    have hL : ‖NormedSpace.exp ((Δt - τ) • M₀)‖ ≤ Real.exp (T * ‖M₀‖) := by
      refine (norm_exp_le_real_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_sub_mem_uIoc_le hτ) (norm_nonneg _)
    have hR : ‖NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀)‖ ≤
        T * ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + 1)) := by
      rcases le_total 0 τ with hτ0 | hτ0
      · exact (norm_exp_smul_sub_le M₀ δM hT hτ0 ((le_abs_self τ).trans hτ_abs)).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hT)) (by positivity))
      · have hneg : τ • (M₀ + δM) = (-τ) • (-M₀ + -δM) := by simp [smul_neg]
        have hneg₀ : τ • M₀ = (-τ) • (-M₀) := by simp
        rw [hneg, hneg₀]
        refine (norm_exp_smul_sub_le (-M₀) (-δM) hT (neg_nonneg.mpr hτ0)
          ((neg_le_abs τ).trans hτ_abs)).trans ?_
        rw [norm_neg, norm_neg]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hT)) (by positivity)
    calc ‖NormedSpace.exp ((Δt - τ) • M₀) * δM *
            (NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀))‖
        ≤ (‖NormedSpace.exp ((Δt - τ) • M₀)‖ * ‖δM‖) *
            ‖NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp (T * ‖M₀‖) * ‖δM‖) * (T * ‖δM‖ * Real.exp (T * (2 * ‖M₀‖ + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
            (by positivity)
      _ = (T * Real.exp (T * ‖M₀‖) * Real.exp (T * (2 * ‖M₀‖ + 1))) * ‖δM‖ ^ 2 := by ring
  calc ‖NormedSpace.exp (Δt • (M₀ + δM)) - NormedSpace.exp (Δt • M₀) -
          duhamelMatrixDeriv M₀ Δt δM‖
      = ‖∫ τ in (0 : ℝ)..Δt, NormedSpace.exp ((Δt - τ) • M₀) * δM *
          (NormedSpace.exp (τ • (M₀ + δM)) - NormedSpace.exp (τ • M₀))‖ := congrArg norm hsub
    _ ≤ ((T * Real.exp (T * ‖M₀‖) * Real.exp (T * (2 * ‖M₀‖ + 1))) * ‖δM‖ ^ 2) * |Δt - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * ‖‖δM‖ ^ 2‖ := by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; simp [C, T]; ring

end Helpers

/-! ### Time Discretization Grid and Zero-Order Hold Control -/

section GridAndControl

/-- Discretization grid `0 = t_0 < t_1 < ... < t_K` of `[0, T]` into `K` subintervals (`K + 1`
sampling instants). -/
structure TimeGrid (K : ℕ) where
  /-- Sampling instants `t_0, ..., t_K`. -/
  t : Fin (K + 1) → ℝ
  /-- Initial grid point `t_0 = 0`. -/
  zero_eq : t 0 = 0
  /-- Strict monotonicity `t_k < t_{k+1}` across subintervals. -/
  step_pos : ∀ k : Fin K, t k.castSucc < t k.succ

/-- Canonical uniform time grid on `[0, T]` with `K > 0` subintervals. -/
noncomputable def TimeGrid.uniform {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 < T) : TimeGrid K where
  t i := (i : ℝ) / (K : ℝ) * T
  zero_eq := by simp
  step_pos k := by
    have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    gcongr; linarith

theorem TimeGrid.strictMono {K : ℕ} (G : TimeGrid K) : StrictMono G.t :=
  Fin.strictMono_iff_lt_succ.mpr G.step_pos

theorem TimeGrid.monotone {K : ℕ} (G : TimeGrid K) : Monotone G.t := G.strictMono.monotone

theorem TimeGrid.nonneg {K : ℕ} (G : TimeGrid K) (i : Fin (K + 1)) : 0 ≤ G.t i :=
  G.zero_eq ▸ G.monotone (Fin.zero_le i)

theorem TimeGrid.le_last {K : ℕ} (G : TimeGrid K) (i : Fin (K + 1)) :
    G.t i ≤ G.t (Fin.last K) := G.monotone (Fin.le_last i)

/-- Step size `Δt_k = t_{k+1} - t_k` on the `k`-th subinterval `[t_k, t_{k+1}]`. -/
def stepSize {K : ℕ} (G : TimeGrid K) (k : Fin K) : ℝ := G.t k.succ - G.t k.castSucc

theorem stepSize_def {K : ℕ} (G : TimeGrid K) (k : Fin K) :
    stepSize G k = G.t k.succ - G.t k.castSucc := by rfl

@[simp, grind =]
theorem stepSize_apply {K : ℕ} (G : TimeGrid K) (k : Fin K) :
    stepSize G k = G.t k.succ - G.t k.castSucc := by rfl

theorem stepSize_pos {K : ℕ} (G : TimeGrid K) (k : Fin K) : 0 < stepSize G k :=
  sub_pos.mpr (G.step_pos k)

private theorem sum_stepSize_prefix {K : ℕ} (G : TimeGrid K) (i : ℕ) (hi : i ≤ K) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < i), stepSize G k = G.t ⟨i, by omega⟩ := by
  induction i with
  | zero => simp [G.zero_eq]
  | succ i ih =>
    have hsplit : Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < i + 1) =
        insert ⟨i, Nat.lt_of_succ_le hi⟩ (Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < i)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hi)]
    simp [Fin.castSucc, Fin.succ]

theorem sum_stepSize_eq {K : ℕ} (G : TimeGrid K) :
    ∑ k : Fin K, stepSize G k = G.t (Fin.last K) := by
  have huniv : Finset.univ.filter (fun k : Fin K ↦ (k : ℕ) < K) = Finset.univ := by ext k; simp
  have h := sum_stepSize_prefix G K le_rfl
  simp only [huniv] at h
  exact h

theorem sum_stepSize_eq_of_last_eq {K : ℕ} {G : TimeGrid K} {T : ℝ}
    (hT : G.t (Fin.last K) = T) : ∑ k : Fin K, stepSize G k = T :=
  (sum_stepSize_eq G).trans hT

/-- Zero-order hold (ZOH) piecewise-constant control `U(s)` equal to `U_seq k` on `[t_k, t_{k+1})`
(and equal to `U_seq k` at `s = t_K` when `k.succ = Fin.last K`). -/
noncomputable def zohControl {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (s : ℝ) : Fin m → ℝ :=
  @dite _ (∃ k : Fin K, s ∈ Ico (G.t k.castSucc) (G.t k.succ)) (Classical.propDecidable _)
    (fun h ↦ U_seq h.choose)
    (fun _ ↦ @dite _ (∃ k : Fin K, k.succ = Fin.last K ∧ s = G.t (Fin.last K))
      (Classical.propDecidable _) (fun hlast ↦ U_seq hlast.choose) (fun _ ↦ 0))

theorem zohControl_def {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ) (s : ℝ) :
    zohControl G U_seq s =
      @dite _ (∃ k : Fin K, s ∈ Ico (G.t k.castSucc) (G.t k.succ)) (Classical.propDecidable _)
        (fun h ↦ U_seq h.choose)
        (fun _ ↦ @dite _ (∃ k : Fin K, k.succ = Fin.last K ∧ s = G.t (Fin.last K))
          (Classical.propDecidable _) (fun hlast ↦ U_seq hlast.choose) (fun _ ↦ 0)) := by rfl

private theorem timeGrid_mem_Ico_unique {K : ℕ} (G : TimeGrid K) {k₁ k₂ : Fin K} {s : ℝ}
    (h₁ : s ∈ Ico (G.t k₁.castSucc) (G.t k₁.succ))
    (h₂ : s ∈ Ico (G.t k₂.castSucc) (G.t k₂.succ)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : G.t k₁.succ ≤ G.t k₂.castSucc := G.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [h₁.2, h₂.1]
  · have hle : G.t k₂.succ ≤ G.t k₁.castSucc := G.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [h₂.2, h₁.1]

theorem zohControl_eq_of_mem_Ico {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    {k : Fin K} {s : ℝ} (hs : s ∈ Ico (G.t k.castSucc) (G.t k.succ)) :
    zohControl G U_seq s = U_seq k := by
  have hex : ∃ j : Fin K, s ∈ Ico (G.t j.castSucc) (G.t j.succ) := ⟨k, hs⟩
  simp only [zohControl_def, dite_eq_left, hex]
  exact congrArg U_seq (timeGrid_mem_Ico_unique G hex.choose_spec hs)

@[simp]
theorem zohControl_left {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ) (k : Fin K) :
    zohControl G U_seq (G.t k.castSucc) = U_seq k :=
  zohControl_eq_of_mem_Ico G U_seq ⟨le_rfl, G.step_pos k⟩

theorem zohControl_eqOn_Ioo {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ) (k : Fin K) :
    EqOn (zohControl G U_seq) (fun _ ↦ U_seq k) (Ioo (G.t k.castSucc) (G.t k.succ)) :=
  fun _ hs ↦ zohControl_eq_of_mem_Ico G U_seq ⟨hs.1.le, hs.2⟩

theorem zohControl_last {K m : ℕ} (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    {k : Fin K} (hk : k.succ = Fin.last K) :
    zohControl G U_seq (G.t (Fin.last K)) = U_seq k := by
  have hnot : ¬ ∃ j : Fin K, G.t (Fin.last K) ∈ Ico (G.t j.castSucc) (G.t j.succ) := by
    rintro ⟨j, _, hj2⟩; exact not_lt_of_ge (G.le_last j.succ) hj2
  have hex : ∃ j : Fin K, j.succ = Fin.last K ∧ True := ⟨k, hk, trivial⟩
  simp only [zohControl_def, hnot, hex, ↓reduceDIte]
  rw [Fin.succ_injective K (hex.choose_spec.1.trans hk.symm)]

end GridAndControl

/-! ### Exact ZOH Discrete Transition and Continuous-Time ODE Equivalence -/

section ZOHTransition

/-- Exact ZOH state transition matrix `exp(Δt (A + ∑_i u_i B_i))` (`\eqref{eq:transition}`). -/
noncomputable def zohTransitionMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (Δt • OptimalControl.bilinearGen A B u)

theorem zohTransitionMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u : Fin m → ℝ) :
    zohTransitionMatrix A B Δt u = NormedSpace.exp (Δt • OptimalControl.bilinearGen A B u) := by
  rfl

@[simp, grind =]
theorem zohTransitionMatrix_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) :
    zohTransitionMatrix A B 0 u = 1 := by
  simp [zohTransitionMatrix_def]

theorem zohTransitionMatrix_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (u : Fin m → ℝ) :
    zohTransitionMatrix A B (s + t) u =
      zohTransitionMatrix A B s u * zohTransitionMatrix A B t u := by
  simp only [zohTransitionMatrix_def, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (OptimalControl.bilinearGen A B u)).smul_left s).smul_right t)

theorem hasDerivAt_zohTransitionMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun τ ↦ zohTransitionMatrix A B τ u)
      (OptimalControl.bilinearGen A B u * zohTransitionMatrix A B s u) s := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const' (OptimalControl.bilinearGen A B u) s

/-- Single-step discrete ZOH state update `x_{k+1} = zohTransitionMatrix A B Δt u * x_k`. -/
noncomputable def zohStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Fin n → ℝ :=
  (zohTransitionMatrix A B Δt u).mulVec x

@[simp, grind =]
theorem zohStep_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    zohStep A B Δt x u = (zohTransitionMatrix A B Δt u).mulVec x := by rfl

private noncomputable def zohRolloutAux {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (x₀ : Fin n → ℝ) : (i : ℕ) → i ≤ K → Fin n → ℝ
  | 0, _ => x₀
  | i + 1, hi =>
    let k : Fin K := ⟨i, Nat.lt_of_succ_le hi⟩
    zohStep A B (stepSize G k) (zohRolloutAux A B G U_seq x₀ i (Nat.le_of_succ_le hi)) (U_seq k)

/-- Exact discrete ZOH state trajectory `{x(t_k)}_{k=0}^K` from `x_0` (`\eqref{eq:transition}`). -/
noncomputable def zohRollout {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (x₀ : Fin n → ℝ) (i : Fin (K + 1)) : Fin n → ℝ :=
  zohRolloutAux A B G U_seq x₀ i.1 (Nat.lt_succ_iff.mp i.2)

@[simp, grind =]
theorem zohRollout_zero {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (x₀ : Fin n → ℝ) : zohRollout A B G U_seq x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem zohRollout_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (x₀ : Fin n → ℝ) (k : Fin K) :
    zohRollout A B G U_seq x₀ k.succ =
      zohStep A B (stepSize G k) (zohRollout A B G U_seq x₀ k.castSucc) (U_seq k) := by rfl

/-- On each subinterval `[t_k, t_{k+1}]` with constant control `u_k`, the exact continuous-time
bilinear ODE flow `OptimalControl.bilinearFlow A B (fun _ ↦ u_k) x_k (t_{k+1} - t_k)` equals
`(zohTransitionMatrix A B (t_{k+1} - t_k) u_k).mulVec x_k` (`\eqref{eq:transition}`). -/
theorem bilinearFlow_const_eq_exp_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u_k : Fin m → ℝ) (x_k : Fin n → ℝ)
    (t_k t_next : ℝ) :
    OptimalControl.bilinearFlow A B (fun _ ↦ u_k) x_k (t_next - t_k) =
      (zohTransitionMatrix A B (t_next - t_k) u_k).mulVec x_k := by
  open scoped Matrix.Norms.Operator in
  let y : ℝ → Fin n → ℝ := fun s ↦ (zohTransitionMatrix A B s u_k).mulVec x_k
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) := (mulVecRightLM x_k).toContinuousLinearMap
  have hy : ∀ s : ℝ, HasDerivAt y ((OptimalControl.bilinearGen A B u_k).mulVec (y s)) s :=
    fun s ↦ by
      refine (ev.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_zohTransitionMatrix A B u_k s)).congr_deriv ?_
      change (OptimalControl.bilinearGen A B u_k * zohTransitionMatrix A B s u_k).mulVec x_k =
        (OptimalControl.bilinearGen A B u_k).mulVec ((zohTransitionMatrix A B s u_k).mulVec x_k)
      rw [Matrix.mulVec_mulVec]
  have hy0 : y 0 = x_k := by simp [y]
  exact (OptimalControl.eq_bilinearFlow_of_hasDerivAt continuous_const hy hy0 (t_next - t_k)).symm

theorem bilinearFlow_zohStep_eq {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_seq : Fin K → Fin m → ℝ)
    (x₀ : Fin n → ℝ) (k : Fin K) :
    OptimalControl.bilinearFlow A B (fun _ ↦ U_seq k)
        (zohRollout A B G U_seq x₀ k.castSucc) (stepSize G k) =
      zohRollout A B G U_seq x₀ k.succ :=
  bilinearFlow_const_eq_exp_mulVec A B (U_seq k) (zohRollout A B G U_seq x₀ k.castSucc)
    (G.t k.castSucc) (G.t k.succ)

end ZOHTransition

/-! ### Section III-A: Discretization Followed by Linearization -/

section DiscThenLin

/-- Discrete-then-linearized state transition matrix `\bm{A}(t_k)` (`\eqref{eq:A}`). -/
noncomputable def discThenLinA {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  zohTransitionMatrix A B Δt u_bar

theorem discThenLinA_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) :
    discThenLinA A B Δt u_bar = zohTransitionMatrix A B Δt u_bar := by rfl

@[simp]
theorem discThenLinA_eq_zohTransitionMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) :
    discThenLinA A B Δt u_bar = zohTransitionMatrix A B Δt u_bar := by rfl

/-- Discrete-then-linearized control sensitivity matrix `\bm{B}(t_k)` (`\eqref{eq:B}`). -/
noncomputable def discThenLinB {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ (Δt • (discThenLinA A B Δt u_bar).mulVec ((B i).mulVec x_bar)) j

theorem discThenLinB_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    discThenLinB A B Δt u_bar x_bar =
      Matrix.of fun j i ↦ (Δt • (discThenLinA A B Δt u_bar).mulVec ((B i).mulVec x_bar)) j := by
  rfl

@[simp, grind =]
theorem discThenLinB_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (j : Fin n) (i : Fin m) :
    discThenLinB A B Δt u_bar x_bar j i =
      Δt * ((discThenLinA A B Δt u_bar).mulVec ((B i).mulVec x_bar)) j := by
  simp [discThenLinB_def]

theorem discThenLinB_col {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (i : Fin m) :
    (discThenLinB A B Δt u_bar x_bar).col i =
      Δt • (discThenLinA A B Δt u_bar).mulVec ((B i).mulVec x_bar) := by ext j; simp

theorem discThenLinB_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (δu : Fin m → ℝ) :
    (discThenLinB A B Δt u_bar x_bar).mulVec δu =
      Δt • (discThenLinA A B Δt u_bar).mulVec (∑ i, δu i • (B i).mulVec x_bar) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, discThenLinB_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Single-step discrete-then-linearized perturbation transition (`\eqref{eq:discrete_lin}`). -/
noncomputable def discThenLinStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (δx : Fin n → ℝ) (δu : Fin m → ℝ) : Fin n → ℝ :=
  (discThenLinA A B Δt u_bar).mulVec δx + (discThenLinB A B Δt u_bar x_bar).mulVec δu

@[simp, grind =]
theorem discThenLinStep_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (δx : Fin n → ℝ) (δu : Fin m → ℝ) :
    discThenLinStep A B Δt u_bar x_bar δx δu =
      (discThenLinA A B Δt u_bar).mulVec δx + (discThenLinB A B Δt u_bar x_bar).mulVec δu := by
  rfl

private noncomputable def discThenLinRolloutAux {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    (i : ℕ) → i ≤ K → Fin n → ℝ
  | 0, _ => 0
  | i + 1, hi =>
    let k : Fin K := ⟨i, Nat.lt_of_succ_le hi⟩
    discThenLinStep A B (stepSize G k) (U_bar k) (x_bar k.castSucc)
      (discThenLinRolloutAux A B G U_bar x_bar δU i (Nat.le_of_succ_le hi)) (δU k)

/-- Discrete-then-linearized perturbation trajectory with `\delta x_0 = 0`
(`\eqref{eq:discrete_lin}`). -/
noncomputable def discThenLinRollout {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (i : Fin (K + 1)) :
    Fin n → ℝ :=
  discThenLinRolloutAux A B G U_bar x_bar δU i.1 (Nat.lt_succ_iff.mp i.2)

@[simp, grind =]
theorem discThenLinRollout_zero {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    discThenLinRollout A B G U_bar x_bar δU 0 = 0 := by rfl

@[simp, grind =]
theorem discThenLinRollout_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin K) :
    discThenLinRollout A B G U_bar x_bar δU k.succ =
      discThenLinStep A B (stepSize G k) (U_bar k) (x_bar k.castSucc)
        (discThenLinRollout A B G U_bar x_bar δU k.castSucc) (δU k) := by rfl

end DiscThenLin

/-! ### Section III-B: Linearization Followed by Discretization and Duhamel Sensitivity -/

section LinThenDisc

/-- Continuous-time nominal trajectory `\overline{x}(\tau)` on `[t_k, t_{k+1}]`. -/
noncomputable def nominalSubintervalState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (τ : ℝ) : Fin n → ℝ :=
  (NormedSpace.exp ((τ - t_k) • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar

theorem nominalSubintervalState_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (τ : ℝ) :
    nominalSubintervalState A B t_k u_bar x_bar τ =
      (NormedSpace.exp ((τ - t_k) • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar := by
  rfl

@[simp, grind =]
theorem nominalSubintervalState_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (τ : ℝ) :
    nominalSubintervalState A B t_k u_bar x_bar τ =
      (NormedSpace.exp ((τ - t_k) • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar := by
  rfl

theorem nominalSubintervalState_left {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    nominalSubintervalState A B t_k u_bar x_bar t_k = x_bar := by simp

theorem nominalSubintervalState_right {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) :
    nominalSubintervalState A B t_k u_bar x_bar t_next =
      (zohTransitionMatrix A B (t_next - t_k) u_bar).mulVec x_bar := by
  simp [zohTransitionMatrix_def]

theorem hasDerivAt_nominalSubintervalState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (τ : ℝ) :
    HasDerivAt (nominalSubintervalState A B t_k u_bar x_bar)
      ((OptimalControl.bilinearGen A B u_bar).mulVec
        (nominalSubintervalState A B t_k u_bar x_bar τ)) τ := by
  open scoped Matrix.Norms.Operator in
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) := (mulVecRightLM x_bar).toContinuousLinearMap
  have h1 : HasDerivAt (fun s : ℝ ↦ s - t_k) 1 τ := (hasDerivAt_id τ).sub_const t_k
  have h2 :=
    (hasDerivAt_exp_smul_const' (OptimalControl.bilinearGen A B u_bar) (τ - t_k)).scomp τ h1
  refine (ev.hasFDerivAt.comp_hasDerivAt τ h2).congr_deriv ?_
  change (1 • (OptimalControl.bilinearGen A B u_bar *
      NormedSpace.exp ((τ - t_k) • OptimalControl.bilinearGen A B u_bar))).mulVec x_bar =
    (OptimalControl.bilinearGen A B u_bar).mulVec
      ((NormedSpace.exp ((τ - t_k) • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar)
  rw [one_smul, Matrix.mulVec_mulVec]

theorem continuous_nominalSubintervalState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    Continuous (nominalSubintervalState A B t_k u_bar x_bar) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (hasDerivAt_nominalSubintervalState A B t_k u_bar x_bar τ).continuousAt

/-- Continuous-time control sensitivity matrix `\overline{B}(t)` (`\eqref{eq:lin_sys}`). -/
def linControlMatrix {n m : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ ((B i).mulVec x) j

@[simp, grind =]
theorem linControlMatrix_apply {n m : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j : Fin n) (i : Fin m) : linControlMatrix B x j i = ((B i).mulVec x) j := by
  simp [linControlMatrix]

theorem linControlMatrix_mulVec {n m : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (δu : Fin m → ℝ) :
    (linControlMatrix B x).mulVec δu = ∑ i, δu i • (B i).mulVec x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, linControlMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Continuous-time variational ODE predicate
`\Delta\dot{x}(t) = \overline{A}(t)\Delta x(t) + \overline{B}(t)\delta u(t)`
(`\eqref{eq:lin_sys}`). -/
def IsLinearizedTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U_bar : ℝ → Fin m → ℝ)
    (x_bar : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (T : ℝ) (Δx : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt Δx
    ((OptimalControl.bilinearGen A B (U_bar t)).mulVec (Δx t) +
      (linControlMatrix B (x_bar t)).mulVec (δu t)) (Icc 0 T) t

@[simp, grind =]
theorem isLinearizedTrajectory_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U_bar : ℝ → Fin m → ℝ)
    (x_bar : ℝ → Fin n → ℝ) (δu : ℝ → Fin m → ℝ) (T : ℝ) (Δx : ℝ → Fin n → ℝ) :
    IsLinearizedTrajectory A B U_bar x_bar δu T Δx ↔
      ∀ t ∈ Icc 0 T, HasDerivWithinAt Δx
        ((OptimalControl.bilinearGen A B (U_bar t)).mulVec (Δx t) +
          (linControlMatrix B (x_bar t)).mulVec (δu t)) (Icc 0 T) t := by rfl

/-- Integrand `\tau \mapsto \exp((t_{k+1}-\tau)\overline{A}_k) \overline{B}(\tau)` in
`\eqref{eq:lin_discrete}`. -/
noncomputable def linThenDiscIntegrand {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (τ : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦
    ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
      (nominalSubintervalState A B t_k u_bar x_bar τ)) j

/-- Exact integrated control sensitivity matrix (`\eqref{eq:lin_discrete}`). -/
noncomputable def linThenDiscB {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ ∫ τ in t_k..t_next,
    ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
      (nominalSubintervalState A B t_k u_bar x_bar τ)) j

theorem linThenDiscB_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) :
    linThenDiscB A B t_k t_next u_bar x_bar =
      Matrix.of fun j i ↦ ∫ τ in t_k..t_next,
        ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B t_k u_bar x_bar τ)) j := by rfl

@[simp, grind =]
theorem linThenDiscB_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (j : Fin n) (i : Fin m) :
    linThenDiscB A B t_k t_next u_bar x_bar j i =
      ∫ τ in t_k..t_next,
        ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B t_k u_bar x_bar τ)) j := by
  simp [linThenDiscB_def]

theorem linThenDiscB_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (δu : Fin m → ℝ) (j : Fin n) :
    ((linThenDiscB A B t_k t_next u_bar x_bar).mulVec δu) j =
      ∫ τ in t_k..t_next, ∑ i : Fin m,
        ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B t_k u_bar x_bar τ)) j * δu i := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun τ ↦
        ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B t_k u_bar x_bar τ)) j * δu i)
        MeasureTheory.volume t_k t_next := fun i _ ↦ by
    refine Continuous.intervalIntegrable ?_ t_k t_next
    open scoped Matrix.Norms.Operator in
    have hc := continuous_nominalSubintervalState A B t_k u_bar x_bar
    fun_prop
  change ∑ i : Fin m,
      (∫ τ in t_k..t_next,
        ((NormedSpace.exp ((t_next - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B t_k u_bar x_bar τ)) j) * δu i = _
  simp_rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.integral_finsetSum hint).symm

/-- Single-step linearized-then-discretized transition (`\eqref{eq:lin_discrete}`). -/
noncomputable def linThenDiscStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (Δx : Fin n → ℝ) (δu : Fin m → ℝ) : Fin n → ℝ :=
  (discThenLinA A B (t_next - t_k) u_bar).mulVec Δx +
    (linThenDiscB A B t_k t_next u_bar x_bar).mulVec δu

@[simp, grind =]
theorem linThenDiscStep_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (Δx : Fin n → ℝ) (δu : Fin m → ℝ) :
    linThenDiscStep A B t_k t_next u_bar x_bar Δx δu =
      (discThenLinA A B (t_next - t_k) u_bar).mulVec Δx +
        (linThenDiscB A B t_k t_next u_bar x_bar).mulVec δu := by rfl

private noncomputable def linThenDiscRolloutAux {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    (i : ℕ) → i ≤ K → Fin n → ℝ
  | 0, _ => 0
  | i + 1, hi =>
    let k : Fin K := ⟨i, Nat.lt_of_succ_le hi⟩
    linThenDiscStep A B (G.t k.castSucc) (G.t k.succ) (U_bar k) (x_bar k.castSucc)
      (linThenDiscRolloutAux A B G U_bar x_bar δU i (Nat.le_of_succ_le hi)) (δU k)

/-- Linearized-then-discretized perturbation trajectory with `\Delta x_0 = 0`
(`\eqref{eq:lin_discrete}`). -/
noncomputable def linThenDiscRollout {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (i : Fin (K + 1)) :
    Fin n → ℝ :=
  linThenDiscRolloutAux A B G U_bar x_bar δU i.1 (Nat.lt_succ_iff.mp i.2)

@[simp, grind =]
theorem linThenDiscRollout_zero {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    linThenDiscRollout A B G U_bar x_bar δU 0 = 0 := by rfl

@[simp, grind =]
theorem linThenDiscRollout_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin K) :
    linThenDiscRollout A B G U_bar x_bar δU k.succ =
      linThenDiscStep A B (G.t k.castSucc) (G.t k.succ) (U_bar k) (x_bar k.castSucc)
        (linThenDiscRollout A B G U_bar x_bar δU k.castSucc) (δU k) := by rfl

/-- Variation-of-constants formula: any solution `Δx` of the continuous-time linearized ODE
`\Delta\dot{x}(\tau) = \overline{A}_k \Delta x(\tau) + \overline{B}(\tau) \delta u` on
`[t_k, t_next]` satisfies `\Delta x(t_{next}) = linThenDiscStep A B t_k t_next u_bar x_bar`
(`(Δx t_k)`) `δu` (`\eqref{eq:lin_discrete}`). -/
theorem variationalSubinterval_eq_linThenDiscStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (δu : Fin m → ℝ) {Δx : ℝ → Fin n → ℝ}
    (hΔx : ∀ τ ∈ uIcc t_k t_next, HasDerivAt Δx
      ((OptimalControl.bilinearGen A B u_bar).mulVec (Δx τ) +
        (linControlMatrix B (nominalSubintervalState A B t_k u_bar x_bar τ)).mulVec δu) τ) :
    Δx t_next = linThenDiscStep A B t_k t_next u_bar x_bar (Δx t_k) δu := by
  open scoped Matrix.Norms.Operator in
  let A_bar := OptimalControl.bilinearGen A B u_bar
  let ψ : ℝ → Fin n → ℝ := fun τ ↦ (NormedSpace.exp ((t_next - τ) • A_bar)).mulVec (Δx τ)
  let ψ' : ℝ → Fin n → ℝ := fun τ ↦
    (NormedSpace.exp ((t_next - τ) • A_bar)).mulVec
      ((linControlMatrix B (nominalSubintervalState A B t_k u_bar x_bar τ)).mulVec δu)
  have hderiv : ∀ τ ∈ uIcc t_k t_next, HasDerivAt ψ (ψ' τ) τ := fun τ hτ ↦ by
    have hL := ((mulVecBilinCLM n n).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_exp_smul_sub_mul A_bar t_next τ))
    refine (hL.clm_apply (hΔx τ hτ)).congr_deriv ?_
    change (-A_bar * NormedSpace.exp ((t_next - τ) • A_bar)).mulVec (Δx τ) +
        (NormedSpace.exp ((t_next - τ) • A_bar)).mulVec
          (A_bar.mulVec (Δx τ) +
            (linControlMatrix B (nominalSubintervalState A B t_k u_bar x_bar τ)).mulVec δu) =
      ψ' τ
    have hcomm : A_bar * NormedSpace.exp ((t_next - τ) • A_bar) =
        NormedSpace.exp ((t_next - τ) • A_bar) * A_bar :=
      ((Commute.refl A_bar).smul_right (t_next - τ)).exp_right.eq
    rw [Matrix.neg_mul, Matrix.neg_mulVec, hcomm, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, neg_add_cancel_left]
  have hint : IntervalIntegrable ψ' MeasureTheory.volume t_k t_next := by
    refine Continuous.intervalIntegrable ?_ t_k t_next
    rw [continuous_pi_iff]
    intro j
    simp only [ψ', Matrix.mulVec, dotProduct, linControlMatrix_apply]
    have hc := continuous_nominalSubintervalState A B t_k u_bar x_bar
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hψt : ψ t_next = Δx t_next := by simp [ψ]
  have hψk : ψ t_k = (discThenLinA A B (t_next - t_k) u_bar).mulVec (Δx t_k) := by
    simp [ψ, zohTransitionMatrix_def, A_bar]
  rw [hψt, hψk, eq_sub_iff_add_eq, add_comm] at hftc
  rw [← hftc, linThenDiscStep_apply]
  congr 1
  ext j
  have happ : (∫ y in t_k..t_next, ψ' y) j = ∫ y in t_k..t_next, ψ' y j :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).intervalIntegral_comp_comm
      hint).symm
  rw [linThenDiscB_mulVec, happ]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [ψ', linControlMatrix_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_bar]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private noncomputable def zohStepFDerivLM {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p := linThenDiscStep A B 0 Δt u_bar x_bar p.1 p.2
  map_add' p q := by ext j; simp [Matrix.mulVec_add]; ring
  map_smul' c p := by ext j; simp [Matrix.mulVec_smul]; ring

/-- Continuous linear map `(δx, δu) ↦ linThenDiscStep A B 0 Δt u_bar x_bar δx δu` representing the
exact Fréchet derivative of `zohStep A B Δt` at `(x_bar, u_bar)`. -/
noncomputable def zohStepFDerivCLM {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  (zohStepFDerivLM A B Δt u_bar x_bar).toContinuousLinearMap

@[simp, grind =]
theorem zohStepFDerivCLM_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    zohStepFDerivCLM A B Δt u_bar x_bar p =
      linThenDiscStep A B 0 Δt u_bar x_bar p.1 p.2 := by rfl

/-- Exact first-order Fréchet derivative identity: `linThenDiscStep A B 0 Δt u_bar x_bar` is the
exact Fréchet derivative of `(x, u) ↦ zohStep A B Δt x u` at `(x_bar, u_bar)`. -/
theorem hasFDerivAt_zohStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ zohStep A B Δt p.1 p.2)
      (zohStepFDerivCLM A B Δt u_bar x_bar) (x_bar, u_bar) := by
  open scoped Matrix.Norms.Operator in
  let genCLM : (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ({ toFun := fun u ↦ ∑ i, u i • B i
       map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun c u ↦ by simp [mul_smul, Finset.smul_sum] } :
      (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ).toContinuousLinearMap
  have hgen : HasFDerivAt (fun u : Fin m → ℝ ↦ OptimalControl.bilinearGen A B u) genCLM u_bar := by
    have hadd : (fun u : Fin m → ℝ ↦ OptimalControl.bilinearGen A B u) = fun u ↦ A + genCLM u := by
      ext u j k; simp [genCLM, Matrix.sum_apply]
    rw [hadd]
    exact genCLM.hasFDerivAt.const_add A
  let sndCLM := ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)
  let fstCLM := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)
  have hexp : HasFDerivAt
      ((fun M : Matrix (Fin n) (Fin n) ℝ ↦ NormedSpace.exp (Δt • M)) ∘
        (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ OptimalControl.bilinearGen A B p.2))
      ((duhamelMatrixDeriv (OptimalControl.bilinearGen A B u_bar) Δt).comp
        (genCLM.comp sndCLM))
      (x_bar, u_bar) :=
    (hasFDerivAt_exp_smul_matrix (OptimalControl.bilinearGen A B u_bar) Δt).comp
      (x_bar, u_bar) (hgen.comp (x_bar, u_bar) sndCLM.hasFDerivAt)
  have hmul := ((mulVecBilinCLM n n).hasFDerivAt.comp (x_bar, u_bar) hexp).clm_apply
    fstCLM.hasFDerivAt
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨δx, δu⟩ ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, fstCLM, sndCLM, ContinuousLinearMap.coe_fst']
  rw [zohStepFDerivCLM_apply, linThenDiscStep_apply, sub_zero, discThenLinA_def]
  change (NormedSpace.exp (Δt • OptimalControl.bilinearGen A B u_bar)).mulVec δx +
      (∫ τ in (0 : ℝ)..Δt, NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) *
        (∑ i, δu i • B i) * NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec
          x_bar =
    (NormedSpace.exp (Δt • OptimalControl.bilinearGen A B u_bar)).mulVec δx +
      (linThenDiscB A B 0 Δt u_bar x_bar).mulVec δu
  congr 1; ext j
  have happ : ((∫ τ in (0 : ℝ)..Δt,
        NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) *
          (∑ i, δu i • B i) *
          NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar) j =
      ∫ τ in (0 : ℝ)..Δt,
        ((NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) *
          (∑ i, δu i • B i) *
          NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar) j :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      ((mulVecRightLM x_bar).toContinuousLinearMap)).intervalIntegral_comp_comm
        (Continuous.intervalIntegrable (by fun_prop) 0 Δt) |>.symm
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun τ ↦
        ((NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) * (δu i • B i) *
          NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar) j)
        MeasureTheory.volume 0 Δt := fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 Δt
  have hsum : (fun τ ↦
        ((NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) *
          (∑ i, δu i • B i) *
          NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar) j) =
      fun τ ↦ ∑ i,
        ((NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) * (δu i • B i) *
          NormedSpace.exp (τ • OptimalControl.bilinearGen A B u_bar)).mulVec x_bar) j := by
    ext τ; simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, Finset.sum_apply]
  rw [happ, hsum, intervalIntegral.integral_finsetSum hint]
  have hrhs : ((linThenDiscB A B 0 Δt u_bar x_bar).mulVec δu) j =
      ∑ i, ∫ τ in (0 : ℝ)..Δt,
        ((NormedSpace.exp ((Δt - τ) • OptimalControl.bilinearGen A B u_bar) * B i).mulVec
          (nominalSubintervalState A B 0 u_bar x_bar τ)) j * δu i := by
    simp only [Matrix.mulVec, dotProduct, linThenDiscB_apply]
    simp_rw [← intervalIntegral.integral_mul_const]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [nominalSubintervalState_def, sub_zero, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, mul_assoc]
  ring

/-- Directional derivative specialization of `hasFDerivAt_zohStep` along `(δx, δu)`. -/
theorem hasDerivAt_zohStep_line {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (Δt : ℝ) (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ)
    (δx : Fin n → ℝ) (δu : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohStep A B Δt (x_bar + s • δx) (u_bar + s • δu))
      (linThenDiscStep A B 0 Δt u_bar x_bar δx δu) 0 := by
  have hx : HasDerivAt (fun s : ℝ ↦ x_bar + s • δx) δx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δx).const_add x_bar
  have hu : HasDerivAt (fun s : ℝ ↦ u_bar + s • δu) δu 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δu).const_add u_bar
  have hpair : HasDerivAt (fun s : ℝ ↦ (x_bar + s • δx, u_bar + s • δu)) (δx, δu) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hx hu ⊢
    simpa [Prod.smul_mk] using hx.prodMk_nhds hu
  have hderiv := hasFDerivAt_zohStep A B Δt u_bar x_bar
  have h0 : (x_bar + (0 : ℝ) • δx, u_bar + (0 : ℝ) • δu) = (x_bar, u_bar) := by simp
  rw [← h0] at hderiv
  exact hderiv.comp_hasDerivAt 0 hpair

/-! ### Explicit Non-Commuting `2 × 2` Witness for Section III-A Erratum -/

/-- Upper-triangular nilpotent `2 × 2` drift matrix `![![0, 1], ![0, 0]]`. -/
def noncommWitnessA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Lower-triangular nilpotent `2 × 2` control matrix `B 0 = !![0, 0; 1, 0]`. -/
def noncommWitnessB : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 1, 0]

/-- Initial state vector `![1, 0]` for the non-commuting witness. -/
def noncommWitnessX : Fin 2 → ℝ := ![1, 0]

private theorem noncommWitnessA_sq : noncommWitnessA ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [noncommWitnessA, sq, Matrix.mul_apply]

private theorem exp_smul_noncommWitnessA (t : ℝ) :
    NormedSpace.exp (t • noncommWitnessA) = 1 + t • noncommWitnessA := by
  rw [NormedSpace.exp_eq_tsum_rat]; dsimp only
  have hzero : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
      ((k.factorial : ℚ)⁻¹) • (t • noncommWitnessA) ^ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [smul_pow, pow_add noncommWitnessA m 2, noncommWitnessA_sq, mul_zero, smul_zero, smul_zero]
  rw [tsum_eq_sum hzero]
  simp [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]

/-- Explicit `2 × 2` counterexample to lines 272–273 & 323: for `A = !![0, 1; 0, 0]`,
`B_0 = !![0, 0; 1, 0]`, `Δt = 1`, `u_bar = 0`, and `x_bar = ![1, 0]`, the exact directional
derivative of `ε ↦ exp(1 • (A + ε • B_0)).mulVec x_bar` at `ε = 0` equals `![1 / 2, 1]`, whereas
`(discThenLinB A B 1 0 x_bar).mulVec (fun _ ↦ 1)` equals `![1, 1]`. -/
theorem noncommuting_exp_deriv_ne_discThenLinB :
    HasDerivAt
        (fun ε : ℝ ↦ (NormedSpace.exp ((1 : ℝ) • (noncommWitnessA + ε • noncommWitnessB 0))).mulVec
          noncommWitnessX)
        ![(1 / 2 : ℝ), 1] 0 ∧
      (discThenLinB noncommWitnessA noncommWitnessB 1 0 noncommWitnessX).mulVec (fun _ ↦ 1) =
        ![(1 : ℝ), 1] ∧
      ![(1 / 2 : ℝ), 1] ≠ ![(1 : ℝ), 1] := by
  have hdisc : (discThenLinB noncommWitnessA noncommWitnessB 1 0 noncommWitnessX).mulVec
      (fun _ ↦ 1) = ![(1 : ℝ), 1] := by
    ext j
    simp only [discThenLinB_mulVec, discThenLinA_def, zohTransitionMatrix_def,
      OptimalControl.bilinearGen_zero, one_smul]
    rw [← one_smul ℝ noncommWitnessA, exp_smul_noncommWitnessA]
    fin_cases j <;>
      simp [noncommWitnessA, noncommWitnessB, noncommWitnessX, Matrix.mulVec, dotProduct]
  have hlin : linThenDiscStep noncommWitnessA noncommWitnessB 0 1 0 noncommWitnessX 0 (fun _ ↦ 1) =
      ![(1 / 2 : ℝ), 1] := by
    ext j
    simp only [linThenDiscStep_apply, Matrix.mulVec_zero, zero_add, linThenDiscB_mulVec,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, mul_one,
      nominalSubintervalState_def, sub_zero, OptimalControl.bilinearGen_zero,
      exp_smul_noncommWitnessA]
    fin_cases j
    · dsimp only [Fin.zero_eta]
      have hfn : (fun τ : ℝ ↦ (((1 + (1 - τ) • noncommWitnessA) * noncommWitnessB 0).mulVec
          ((1 + τ • noncommWitnessA).mulVec noncommWitnessX)) 0) = fun τ ↦ 1 - τ := by
        ext τ; simp [noncommWitnessA, noncommWitnessB, noncommWitnessX, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
      have hsub : (∫ τ in (0 : ℝ)..1, (1 - τ)) =
          (∫ _τ in (0 : ℝ)..1, (1 : ℝ)) - (∫ τ in (0 : ℝ)..1, τ) :=
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
          (continuous_id.intervalIntegrable 0 1)
      rw [hfn, hsub]; simp; norm_num
    · dsimp only [Fin.mk_one]
      have hfn : (fun τ : ℝ ↦ (((1 + (1 - τ) • noncommWitnessA) * noncommWitnessB 0).mulVec
          ((1 + τ • noncommWitnessA).mulVec noncommWitnessX)) 1) = fun _ ↦ 1 := by
        ext τ; simp [noncommWitnessA, noncommWitnessB, noncommWitnessX, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
      rw [hfn]; simp
  have hderiv := hasDerivAt_zohStep_line noncommWitnessA noncommWitnessB 1 0 noncommWitnessX
    0 (fun _ ↦ 1)
  have hfun : (fun s : ℝ ↦ zohStep noncommWitnessA noncommWitnessB 1 (noncommWitnessX + s • 0)
      ((0 : Fin 1 → ℝ) + s • fun _ ↦ 1)) =
      fun ε : ℝ ↦ (NormedSpace.exp ((1 : ℝ) • (noncommWitnessA + ε • noncommWitnessB 0))).mulVec
        noncommWitnessX := by
    ext ε; simp [zohTransitionMatrix_def, OptimalControl.bilinearGen_def]
  rw [hfun, hlin] at hderiv
  exact ⟨hderiv, hdisc, fun h ↦ by have h0 := congrFun h 0; simp at h0⟩

end LinThenDisc

/-! ### Proposition 1: Left-Endpoint Quadrature Equivalence and Error Bounds -/

section Proposition1

/-- Left-endpoint quadrature of `linThenDiscIntegrand` on `[t_k, t_{k+1}]` equals `discThenLinB`
(`\eqref{eq:left_endpoint_transition}`). -/
theorem leftEndpointQuad_linThenDiscB_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) :
    (t_next - t_k) • linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k =
      discThenLinB A B (t_next - t_k) u_bar x_bar := by
  ext j i
  simp [linThenDiscIntegrand, discThenLinB_apply, zohTransitionMatrix_def, Matrix.mulVec_mulVec]

/-- Single step of `linThenDiscStep` with `linThenDiscB` approximated by left-endpoint
quadrature. -/
noncomputable def leftEndpointLinThenDiscStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (t_k t_next : ℝ) (u_bar : Fin m → ℝ)
    (x_bar : Fin n → ℝ) (Δx : Fin n → ℝ) (δu : Fin m → ℝ) : Fin n → ℝ :=
  (discThenLinA A B (t_next - t_k) u_bar).mulVec Δx +
    ((t_next - t_k) • linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k).mulVec δu

/-- Rollout of `leftEndpointLinThenDiscStep` with zero initial perturbation. -/
noncomputable def leftEndpointLinThenDiscRollout {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    Fin (K + 1) → Fin n → ℝ :=
  Fin.induction 0 fun k Δx_k ↦
    leftEndpointLinThenDiscStep A B (G.t k.castSucc) (G.t k.succ) (U_bar k) (x_bar k.castSucc)
      Δx_k (δU k)

@[simp]
theorem leftEndpointLinThenDiscRollout_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin K) :
    leftEndpointLinThenDiscRollout A B G U_bar x_bar δU k.succ =
      leftEndpointLinThenDiscStep A B (G.t k.castSucc) (G.t k.succ) (U_bar k) (x_bar k.castSucc)
        (leftEndpointLinThenDiscRollout A B G U_bar x_bar δU k.castSucc) (δU k) := by
  simp [leftEndpointLinThenDiscRollout]

/-- Error evolution `\delta x_{k+1} - \Delta x_{k+1} = \bm{A}_k (\delta x_k - \Delta x_k)` under
left-endpoint quadrature (`\eqref{eq:error_evolution}`). -/
theorem leftEndpoint_error_evolution {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin K) :
    discThenLinRollout A B G U_bar x_bar δU k.succ -
      leftEndpointLinThenDiscRollout A B G U_bar x_bar δU k.succ =
    (discThenLinA A B (stepSize G k) (U_bar k)).mulVec
      (discThenLinRollout A B G U_bar x_bar δU k.castSucc -
        leftEndpointLinThenDiscRollout A B G U_bar x_bar δU k.castSucc) := by
  simp only [discThenLinRollout_succ, discThenLinStep_apply, leftEndpointLinThenDiscRollout_succ,
    leftEndpointLinThenDiscStep, stepSize_def, leftEndpointQuad_linThenDiscB_eq,
    Matrix.mulVec_sub]; abel

/-- **Proposition 1** (`main.tex` lines 308–321): when the integral in `\eqref{eq:lin_discrete}` is
evaluated by left-endpoint quadrature, `\delta x_k = \Delta x_k` for all `k = 0, \dots, K`. -/
theorem prop_leftEndpoint_eq_discrete_lin {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin (K + 1)) :
    discThenLinRollout A B G U_bar x_bar δU k =
      leftEndpointLinThenDiscRollout A B G U_bar x_bar δU k := by
  obtain ⟨i, hi⟩ := k
  induction i with
  | zero => simp [leftEndpointLinThenDiscRollout]
  | succ i ih =>
    let kf : Fin K := ⟨i, Nat.lt_of_succ_le (Nat.lt_succ_iff.mp hi)⟩
    have hev := leftEndpoint_error_evolution A B G U_bar x_bar δU kf
    have hprev : discThenLinRollout A B G U_bar x_bar δU kf.castSucc =
        leftEndpointLinThenDiscRollout A B G U_bar x_bar δU kf.castSucc :=
      ih (Nat.lt_succ_of_lt kf.isLt)
    rw [hprev, sub_self, Matrix.mulVec_zero, sub_eq_zero] at hev
    exact hev

/-- Local `O(\Delta t_k^2)` quadrature bound between `linThenDiscB` and `discThenLinB` (`main.tex`
line 323). -/
theorem norm_linThenDiscB_sub_discThenLinB_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {t_k t_next : ℝ} (ht : t_k ≤ t_next)
    (u_bar : Fin m → ℝ) (x_bar : Fin n → ℝ) :
    let A_bar := (OptimalControl.bilinearGen A B u_bar).mulVecLin.toContinuousLinearMap
    let B_max := ∑ i : Fin m, ‖(B i).mulVecLin.toContinuousLinearMap‖
    ‖(linThenDiscB A B t_k t_next u_bar x_bar -
        discThenLinB A B (t_next - t_k) u_bar x_bar).mulVecLin.toContinuousLinearMap‖ ≤
      (2 * (m : ℝ) * B_max * ‖A_bar‖ *
        Real.exp (2 * (t_next - t_k) * ‖A_bar‖) * ‖x_bar‖) * (t_next - t_k) ^ 2 := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  simp_rw [norm_mulVecCLM_eq_linfty_opNorm]
  let A_mat := OptimalControl.bilinearGen A B u_bar
  let B_max := ∑ i : Fin m, ‖B i‖
  let Δt := t_next - t_k
  have hΔt : 0 ≤ Δt := sub_nonneg.mpr ht
  have hB_le : ∀ i : Fin m, ‖B i‖ ≤ B_max := fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have h_entry : ∀ (j : Fin n) (i : Fin m),
      |(linThenDiscB A B t_k t_next u_bar x_bar - discThenLinB A B Δt u_bar x_bar) j i| ≤
        (2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * ‖x_bar‖) * Δt ^ 2 := by
    intro j i
    rw [← leftEndpointQuad_linThenDiscB_eq A B t_k t_next u_bar x_bar, Matrix.sub_apply,
      linThenDiscB_apply, Matrix.smul_apply, smul_eq_mul]
    have hconst : Δt * linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k j i =
        ∫ _τ in t_k..t_next, linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k j i := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    let f : ℝ → ℝ := fun τ ↦
      ((NormedSpace.exp ((t_next - τ) • A_mat) * B i).mulVec
        (nominalSubintervalState A B t_k u_bar x_bar τ)) j
    have hint1 : IntervalIntegrable f MeasureTheory.volume t_k t_next := by
      have hc := continuous_nominalSubintervalState A B t_k u_bar x_bar
      exact Continuous.intervalIntegrable (by fun_prop) t_k t_next
    rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const, ← Real.norm_eq_abs]
    have hdiff_bound : ∀ τ ∈ uIoc t_k t_next,
        ‖f τ - linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k j i‖ ≤
          (2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * ‖x_bar‖) * Δt := by
      intro τ hτ
      rw [uIoc_of_le ht] at hτ
      have hτk : 0 ≤ τ - t_k := sub_nonneg.mpr hτ.1.le
      have hτ_le : τ - t_k ≤ Δt := sub_le_sub_right hτ.2 t_k
      have hnt : 0 ≤ t_next - τ := sub_nonneg.mpr hτ.2
      have hnt_le : t_next - τ ≤ Δt := sub_le_sub_left hτ.1.le t_next
      let M₁ := NormedSpace.exp ((t_next - τ) • A_mat)
      let M₂ := NormedSpace.exp (Δt • A_mat)
      let N₁ := NormedSpace.exp ((τ - t_k) • A_mat)
      have hM₁ : ‖M₁‖ ≤ Real.exp (Δt * ‖A_mat‖) :=
        (norm_exp_smul_le_of_nonneg hnt A_mat).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnt_le (norm_nonneg _)))
      have hN_sub : ‖N₁ - 1‖ ≤ (τ - t_k) * ‖A_mat‖ * Real.exp ((τ - t_k) * ‖A_mat‖) := by
        dsimp only [N₁]
        have h0 := norm_exp_smul_sub_le (0 : Matrix (Fin n) (Fin n) ℝ) A_mat hτk hτk le_rfl
        simpa only [zero_add, smul_zero, NormedSpace.exp_zero, norm_zero, mul_zero] using h0
      have hN_diff : ‖N₁ - 1‖ ≤ Δt * ‖A_mat‖ * Real.exp (Δt * ‖A_mat‖) :=
        hN_sub.trans (mul_le_mul (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _)))
          (Real.exp_pos _).le (by positivity))
      have hM_diff : ‖M₁ - M₂‖ ≤ Δt * ‖A_mat‖ * Real.exp (Δt * ‖A_mat‖) := by
        have heq : M₂ - M₁ = M₁ * (N₁ - 1) := by
          have hsplit : Δt • A_mat = (t_next - τ) • A_mat + (τ - t_k) • A_mat := by
            rw [← add_smul]; congr 1; simp only [Δt]; ring
          have hcomm : Commute ((t_next - τ) • A_mat) ((τ - t_k) • A_mat) :=
            ((Commute.refl A_mat).smul_left _).smul_right _
          simp only [M₁, M₂, N₁, hsplit, Matrix.exp_add_of_commute _ _ hcomm, mul_sub, mul_one]
        rw [norm_sub_rev, heq]
        have hexp_split : Real.exp (Δt * ‖A_mat‖) =
            Real.exp ((t_next - τ) * ‖A_mat‖) * Real.exp ((τ - t_k) * ‖A_mat‖) := by
          rw [← Real.exp_add]; congr 1; simp only [Δt]; ring
        calc ‖M₁ * (N₁ - 1)‖ ≤ ‖M₁‖ * ‖N₁ - 1‖ := norm_mul_le _ _
          _ ≤ Real.exp ((t_next - τ) * ‖A_mat‖) *
                ((τ - t_k) * ‖A_mat‖ * Real.exp ((τ - t_k) * ‖A_mat‖)) :=
              mul_le_mul (norm_exp_smul_le_of_nonneg hnt A_mat) hN_sub (norm_nonneg _)
                (Real.exp_pos _).le
          _ = (τ - t_k) * ‖A_mat‖ * Real.exp (Δt * ‖A_mat‖) := by rw [hexp_split]; ring
          _ ≤ Δt * ‖A_mat‖ * Real.exp (Δt * ‖A_mat‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _))
                (Real.exp_pos _).le
      have hmat : ‖M₁ * B i * N₁ - M₂ * B i‖ ≤
          2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt := by
        rw [show M₁ * B i * N₁ - M₂ * B i = M₁ * B i * (N₁ - 1) + (M₁ - M₂) * B i by
          simp [mul_sub, sub_mul]]
        have ht1 :
            ‖M₁ * B i * (N₁ - 1)‖ ≤ B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt := by
          have hexp2 : Real.exp (Δt * ‖A_mat‖) * Real.exp (Δt * ‖A_mat‖) =
              Real.exp (2 * Δt * ‖A_mat‖) := by rw [← Real.exp_add]; ring_nf
          calc ‖M₁ * B i * (N₁ - 1)‖ ≤ (‖M₁‖ * ‖B i‖) * ‖N₁ - 1‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (Real.exp (Δt * ‖A_mat‖) * B_max) * (Δt * ‖A_mat‖ * Real.exp (Δt * ‖A_mat‖)) :=
                mul_le_mul (mul_le_mul hM₁ (hB_le i) (norm_nonneg _) (by positivity)) hN_diff
                  (norm_nonneg _) (by positivity)
            _ = B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt := by rw [← hexp2]; ring
        have ht2 : ‖(M₁ - M₂) * B i‖ ≤ B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt := by
          have hexp_le : Real.exp (Δt * ‖A_mat‖) ≤ Real.exp (2 * Δt * ‖A_mat‖) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A_mat])
          calc ‖(M₁ - M₂) * B i‖ ≤ ‖M₁ - M₂‖ * ‖B i‖ := norm_mul_le _ _
            _ ≤ (Δt * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖)) * B_max :=
                mul_le_mul (hM_diff.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
                  (hB_le i) (norm_nonneg _) (by positivity)
            _ = B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt := by ring
        exact (norm_add_le _ _).trans (by linarith)
      have hvec : f τ - linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k j i =
          ((M₁ * B i * N₁ - M₂ * B i).mulVec x_bar) j := by
        simp [f, linThenDiscIntegrand, M₁, M₂, N₁, Δt, A_mat, Matrix.sub_mulVec,
          Matrix.mulVec_mulVec]
      rw [hvec]
      calc ‖((M₁ * B i * N₁ - M₂ * B i).mulVec x_bar) j‖
          ≤ ‖(M₁ * B i * N₁ - M₂ * B i).mulVec x_bar‖ := norm_le_pi_norm _ j
        _ ≤ ‖M₁ * B i * N₁ - M₂ * B i‖ * ‖x_bar‖ := norm_mulVec_le_opNorm_mul _ _
        _ ≤ (2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * Δt) * ‖x_bar‖ :=
            mul_le_mul_of_nonneg_right hmat (norm_nonneg _)
        _ = (2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * ‖x_bar‖) * Δt := by ring
    calc ‖∫ τ in t_k..t_next, (f τ - linThenDiscIntegrand A B t_k t_next u_bar x_bar t_k j i)‖
        ≤ ((2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * ‖x_bar‖) * Δt) * |t_next - t_k| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hdiff_bound
      _ = (2 * B_max * ‖A_mat‖ * Real.exp (2 * Δt * ‖A_mat‖) * ‖x_bar‖) * Δt ^ 2 := by
          rw [abs_of_nonneg hΔt]; ring
  have hop := opNorm_mulVec_le_of_entry_bound
    (linThenDiscB A B t_k t_next u_bar x_bar - discThenLinB A B Δt u_bar x_bar)
    (by positivity) h_entry
  rw [norm_mulVecCLM_eq_linfty_opNorm] at hop
  exact hop.trans (le_of_eq (by ring))

/-- Global `O(T \cdot h_{\max})` convergence bound (`main.tex` line 323): the difference between the
linearized-then-discretized rollout `linThenDiscRollout` and the discrete-then-linearized rollout
`discThenLinRollout` is uniformly `O(T * h_max)` across all grid steps `k = 0, \dots, K`. -/
theorem norm_linThenDiscRollout_sub_discThenLinRollout_le {n m K : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ)
    (δU : Fin K → Fin m → ℝ) {T h_max M_U M_x M_δU : ℝ}
    (hT : G.t (Fin.last K) = T) (hh : ∀ k : Fin K, stepSize G k ≤ h_max)
    (hU : ∀ k : Fin K, ‖U_bar k‖ ≤ M_U) (hx : ∀ k : Fin K, ‖x_bar k.castSucc‖ ≤ M_x)
    (hδU : ∀ k : Fin K, ‖δU k‖ ≤ M_δU) (hMU : 0 ≤ M_U) (hMx : 0 ≤ M_x) (hMδU : 0 ≤ M_δU)
    (k : Fin (K + 1)) :
    let B_max := ∑ i : Fin m, ‖(B i).mulVecLin.toContinuousLinearMap‖
    let L_A := ‖A.mulVecLin.toContinuousLinearMap‖ + M_U * B_max
    ‖linThenDiscRollout A B G U_bar x_bar δU k - discThenLinRollout A B G U_bar x_bar δU k‖ ≤
      (2 * (m : ℝ) * B_max * L_A * Real.exp (3 * T * L_A) * M_x * M_δU) * T * h_max := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  simp_rw [norm_mulVecCLM_eq_linfty_opNorm]
  let B_max := ∑ i : Fin m, ‖B i‖
  let L_A := ‖A‖ + M_U * B_max
  have hB_nonneg : 0 ≤ B_max := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hLA_nonneg : 0 ≤ L_A := by positivity
  have hT_nonneg : 0 ≤ T := hT ▸ G.nonneg (Fin.last K)
  have hA_bound : ∀ j : Fin K, ‖OptimalControl.bilinearGen A B (U_bar j)‖ ≤ L_A := fun j ↦ by
    rw [OptimalControl.bilinearGen_def]
    have hsum : ∑ i : Fin m, ‖U_bar j i • B i‖ ≤ ∑ i : Fin m, M_U * ‖B i‖ :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm (U_bar j) i).trans (hU j))
          (norm_nonneg _)
    calc ‖A + ∑ i, U_bar j i • B i‖
        ≤ ‖A‖ + ∑ i, ‖U_bar j i • B i‖ := (norm_add_le _ _).trans
          (add_le_add_right (norm_sum_le _ _) ‖A‖)
      _ ≤ ‖A‖ + ∑ i : Fin m, M_U * ‖B i‖ := add_le_add_right hsum ‖A‖
      _ = L_A := by simp [L_A, B_max, Finset.mul_sum]
  let C_loc := 2 * (m : ℝ) * B_max * L_A * Real.exp (2 * T * L_A) * M_x * M_δU
  have hCloc_nonneg : 0 ≤ C_loc := by positivity
  have h_ind : ∀ (i : ℕ) (hi : i ≤ K),
      Real.exp (-(G.t ⟨i, by omega⟩ * L_A)) *
        ‖linThenDiscRollout A B G U_bar x_bar δU ⟨i, by omega⟩ -
          discThenLinRollout A B G U_bar x_bar δU ⟨i, by omega⟩‖ ≤
        C_loc * h_max * G.t ⟨i, by omega⟩ := by
    intro i hi
    induction i with
    | zero => simp [G.zero_eq]
    | succ i ih =>
      let jf : Fin K := ⟨i, Nat.lt_of_succ_le hi⟩
      have hΔt_pos : 0 < stepSize G jf := stepSize_pos G jf
      have hΔt_le_T : stepSize G jf ≤ T := by
        have h1 : G.t jf.succ ≤ T := hT ▸ G.le_last jf.succ
        have h0 : 0 ≤ G.t jf.castSucc := G.nonneg jf.castSucc
        simp only [stepSize_def]; linarith
      have hAj : ‖discThenLinA A B (stepSize G jf) (U_bar jf)‖ ≤
          Real.exp (stepSize G jf * L_A) :=
        (norm_exp_smul_le_of_nonneg hΔt_pos.le _).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hA_bound jf) hΔt_pos.le))
      have hBj : ‖linThenDiscB A B (G.t jf.castSucc) (G.t jf.succ) (U_bar jf) (x_bar jf.castSucc) -
          discThenLinB A B (stepSize G jf) (U_bar jf) (x_bar jf.castSucc)‖ ≤
          (2 * (m : ℝ) * B_max * L_A * Real.exp (2 * T * L_A) * M_x) * (stepSize G jf) ^ 2 := by
        have hloc := norm_linThenDiscB_sub_discThenLinB_le A B (G.step_pos jf).le (U_bar jf)
          (x_bar jf.castSucc)
        dsimp only at hloc; simp_rw [norm_mulVecCLM_eq_linfty_opNorm] at hloc
        have hLA_j : ‖OptimalControl.bilinearGen A B (U_bar jf)‖ ≤ L_A := hA_bound jf
        have hΔt_jf : G.t jf.succ - G.t jf.castSucc ≤ T := hΔt_le_T
        refine hloc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hLA_j (by positivity))
            (Real.exp_le_exp.mpr (mul_le_mul (by linarith) hLA_j (norm_nonneg _) (by positivity)))
            (Real.exp_pos _).le (by positivity))
          (hx jf) (norm_nonneg _) (by positivity)
      have hstep_vec :
          linThenDiscRollout A B G U_bar x_bar δU jf.succ -
            discThenLinRollout A B G U_bar x_bar δU jf.succ =
          (discThenLinA A B (stepSize G jf) (U_bar jf)).mulVec
            (linThenDiscRollout A B G U_bar x_bar δU jf.castSucc -
              discThenLinRollout A B G U_bar x_bar δU jf.castSucc) +
          (linThenDiscB A B (G.t jf.castSucc) (G.t jf.succ) (U_bar jf) (x_bar jf.castSucc) -
            discThenLinB A B (stepSize G jf) (U_bar jf) (x_bar jf.castSucc)).mulVec (δU jf) := by
        simp only [linThenDiscRollout_succ, discThenLinRollout_succ, linThenDiscStep_apply,
          discThenLinStep_apply, stepSize_def, Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
      have hstep_norm :
          ‖linThenDiscRollout A B G U_bar x_bar δU jf.succ -
            discThenLinRollout A B G U_bar x_bar δU jf.succ‖ ≤
          Real.exp (stepSize G jf * L_A) *
            ‖linThenDiscRollout A B G U_bar x_bar δU jf.castSucc -
              discThenLinRollout A B G U_bar x_bar δU jf.castSucc‖ +
            C_loc * h_max * stepSize G jf := by
        rw [hstep_vec]
        have hsq : (stepSize G jf) ^ 2 ≤ h_max * stepSize G jf := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hh jf) hΔt_pos.le
        have hterm2 :
            ‖(linThenDiscB A B (G.t jf.castSucc) (G.t jf.succ) (U_bar jf) (x_bar jf.castSucc) -
              discThenLinB A B (stepSize G jf) (U_bar jf) (x_bar jf.castSucc)).mulVec (δU jf)‖ ≤
              C_loc * h_max * stepSize G jf := by
          calc _ ≤
                ‖linThenDiscB A B (G.t jf.castSucc) (G.t jf.succ) (U_bar jf) (x_bar jf.castSucc) -
                  discThenLinB A B (stepSize G jf) (U_bar jf) (x_bar jf.castSucc)‖ * ‖δU jf‖ :=
                norm_mulVec_le_opNorm_mul _ _
            _ ≤ ((2 * (m : ℝ) * B_max * L_A * Real.exp (2 * T * L_A) * M_x) *
                  (stepSize G jf) ^ 2) * M_δU :=
                mul_le_mul hBj (hδU jf) (norm_nonneg _) (by positivity)
            _ = C_loc * (stepSize G jf) ^ 2 := by simp only [C_loc]; ring
            _ ≤ C_loc * (h_max * stepSize G jf) := mul_le_mul_of_nonneg_left hsq hCloc_nonneg
            _ = C_loc * h_max * stepSize G jf := by ring
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_mulVec_le_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hAj (norm_nonneg _)))
          hterm2)
      have hidx_succ : (⟨i + 1, by omega⟩ : Fin (K + 1)) = jf.succ := rfl
      have hidx_cast : (⟨i, by omega⟩ : Fin (K + 1)) = jf.castSucc := rfl
      rw [hidx_succ]
      have hexp_split : Real.exp (-(G.t jf.succ * L_A)) =
          Real.exp (-(G.t jf.castSucc * L_A)) * Real.exp (-(stepSize G jf * L_A)) := by
        rw [← Real.exp_add]; congr 1; simp only [stepSize_def]; ring
      have hexp_cancel :
          Real.exp (-(stepSize G jf * L_A)) * Real.exp (stepSize G jf * L_A) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_le_one : Real.exp (-(G.t jf.succ * L_A)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (G.nonneg jf.succ) hLA_nonneg))
      have hh_nonneg : 0 ≤ h_max := hΔt_pos.le.trans (hh jf)
      let e_prev := ‖linThenDiscRollout A B G U_bar x_bar δU jf.castSucc -
        discThenLinRollout A B G U_bar x_bar δU jf.castSucc‖
      calc Real.exp (-(G.t jf.succ * L_A)) *
              ‖linThenDiscRollout A B G U_bar x_bar δU jf.succ -
                discThenLinRollout A B G U_bar x_bar δU jf.succ‖
          ≤ Real.exp (-(G.t jf.succ * L_A)) *
              (Real.exp (stepSize G jf * L_A) * e_prev + C_loc * h_max * stepSize G jf) :=
            mul_le_mul_of_nonneg_left hstep_norm (Real.exp_pos _).le
        _ = (Real.exp (-(G.t jf.castSucc * L_A)) * e_prev) +
            Real.exp (-(G.t jf.succ * L_A)) * (C_loc * h_max * stepSize G jf) := by
            rw [mul_add, hexp_split, mul_assoc (Real.exp (-(G.t jf.castSucc * L_A))),
              ← mul_assoc (Real.exp (-(stepSize G jf * L_A))), hexp_cancel, one_mul]
        _ ≤ C_loc * h_max * G.t jf.castSucc + 1 * (C_loc * h_max * stepSize G jf) :=
            add_le_add (hidx_cast ▸ ih (Nat.le_of_succ_le hi))
              (mul_le_mul_of_nonneg_right hexp_le_one (by positivity))
        _ = C_loc * h_max * G.t jf.succ := by simp only [stepSize_def]; ring
  rcases K with _ | K'
  · have hT0 : T = 0 := hT ▸ G.zero_eq; simp [Fin.eq_zero k, hT0]
  · have hk := h_ind k.1 (Nat.lt_succ_iff.mp k.2)
    have htk_le : G.t k ≤ T := hT ▸ G.le_last k
    have hh_nonneg : 0 ≤ h_max :=
      (stepSize_pos G ⟨0, Nat.zero_lt_succ K'⟩).le.trans (hh ⟨0, Nat.zero_lt_succ K'⟩)
    have hexp_3 : Real.exp (T * L_A) * Real.exp (2 * T * L_A) = Real.exp (3 * T * L_A) := by
      rw [← Real.exp_add]; ring_nf
    calc ‖linThenDiscRollout A B G U_bar x_bar δU k - discThenLinRollout A B G U_bar x_bar δU k‖
        = Real.exp (G.t k * L_A) * (Real.exp (-(G.t k * L_A)) *
            ‖linThenDiscRollout A B G U_bar x_bar δU k -
              discThenLinRollout A B G U_bar x_bar δU k‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (T * L_A) * (C_loc * h_max * T) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htk_le hLA_nonneg))
            (hk.trans (mul_le_mul_of_nonneg_left htk_le (by positivity))) (by positivity)
            (Real.exp_pos _).le
      _ = (2 * (m : ℝ) * B_max * L_A * Real.exp (3 * T * L_A) * M_x * M_δU) * T * h_max := by
          simp only [C_loc]; rw [← hexp_3]; ring

end Proposition1

end Discretization

end Papers.arxiv_2403_18131
