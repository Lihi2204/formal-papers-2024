module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.SpectralMultiplicity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

/-!
# Approximate Singular Functions and Approximate Orthonormality

This module defines the $L^2([0, 1])$ approximate singular functions $\tilde{v}_{jm}$ from
`\eqref{sing}` of Griebel and Jahn (2025), `arXiv:2401.16250`, proves that every $\tilde{v}_{jm}$
lies in $(\ker K)^\perp$, and establishes the approximate orthonormality bound `\eqref{lem002:e1}`
and the squared-norm bound $\|\tilde{v}_{jm}\|^2 \le 2$ (part of Lemma `\ref{lem002}`).

## Main declarations

- `approxSingFunFun`, `approxSingFun`, `approxSingFunFun_midpointGrid`,
  `contDiffOn_approxSingFunFun`, `approxSingFun_eq_smul_adjoint`, `inner_approxSingFun_eq_div`,
  `sqrt_smul_normSemiDiscreteOp_apply`, `inner_sqrt_smul_div_eq_inner_approxSingFun`
- `normSemiDiscreteOp_eq_zero_of_mem_ker`, `approxSingFun_mem_ker_orthogonal`
- `abs_inner_approxSingFun_sub_ite_le`, `norm_sq_approxSingFun_le_two`

## Source correspondence

- `\eqref{sing}`: `approxSingFunFun`, `approxSingFun`
- `\label{lem002}`, `\eqref{lem002:e1}`: `abs_inner_approxSingFun_sub_ite_le`,
  `norm_sq_approxSingFun_le_two`

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### Approximate Singular Functions $\tilde{v}_{jm}$ (`\eqref{sing}`) -/

section ApproxSingFun

private lemma isFiniteMeasure_unitIcc : IsFiniteMeasure unitIccMeasure := by
  change IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)); exact ⟨by simp [Real.volume_Icc]⟩
private lemma unitIcc_real_univ : unitIccMeasure.real Set.univ = 1 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1
  simp [Measure.real, Real.volume_Icc]
private lemma integral_unitIcc_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, f x := by
  change ∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = _
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
private lemma intervalIntegrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert a s ha ih =>
      obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hsum_int, by rw [intervalIntegral.integral_add ha_int hsum_int, hsum_eq]⟩
private lemma norm_le_of_ae_abs_le {f : Lp ℝ 2 unitIccMeasure} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂unitIccMeasure, |f x| ≤ C) : ‖f‖ ≤ C := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  refine (Lp.norm_le_of_ae_bound hC (hf.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).trans_eq ?_
  have h1 : (measureUnivNNReal unitIccMeasure : ℝ) = 1 := by
    rw [← ENNReal.coe_toReal, coe_measureUnivNNReal, ← Measure.real_def, unitIcc_real_univ]
  rw [h1]; norm_num
private lemma sum_abs_le_sqrt_of_norm_eq_one {m : ℕ} (w : EuclideanSpace ℝ (Fin m))
    (hw : ‖w‖ = 1) : ∑ l : Fin m, |w l| ≤ Real.sqrt (m : ℝ) := by
  have hsq : (∑ l : Fin m, |w l|) ^ 2 ≤ (m : ℝ) := by
    calc (∑ l : Fin m, |w l|) ^ 2
        ≤ (Fintype.card (Fin m) : ℝ) * ∑ l : Fin m, |w l| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (m : ℝ) * ‖w‖ ^ 2 := by
          rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq]
          exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs])
      _ = (m : ℝ) := by rw [hw, one_pow, mul_one]
  exact Real.le_sqrt_of_sq_le hsq

/-- Pointwise continuous representative $\tilde{v}_{jm}^{\mathrm{fun}}$ of $\tilde{v}_{jm}$
(`\eqref{sing}`), defined as `0` when $j \ge m$ or $\tilde{\sigma}_{jm} = 0$. -/
def approxSingFunFun (κ : ℝ → ℝ → ℝ) (m j : ℕ) (y : ℝ) : ℝ :=
  if hj : j < m then
    (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
      ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y
  else 0
theorem approxSingFunFun_def (κ : ℝ → ℝ → ℝ) (m j : ℕ) (y : ℝ) :
    approxSingFunFun κ m j y =
      if hj : j < m then
        (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
          ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y
      else 0 := by rfl
theorem approxSingFunFun_of_lt (κ : ℝ → ℝ → ℝ) {m j : ℕ} (hj : j < m) (y : ℝ) :
    approxSingFunFun κ m j y = (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
      ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y := by
  rw [approxSingFunFun_def]; split_ifs; rfl
theorem approxSingFunFun_of_ge (κ : ℝ → ℝ → ℝ) {m j : ℕ} (hj : m ≤ j) (y : ℝ) :
    approxSingFunFun κ m j y = 0 := by
  rw [approxSingFunFun_def]; split_ifs with h
  · exact (not_lt_of_ge hj h).elim
  · rfl

/-- At the midpoint nodes, $\tilde{v}_{jm}(\xi_{tm}) = \sqrt{m}\,(\tilde{z}_{jm})_t$ whenever
$j < m$ and $\tilde{\sigma}_{jm} > 0$. -/
theorem approxSingFunFun_midpointGrid (κ : ℝ → ℝ → ℝ) {m j : ℕ} (hj : j < m)
    (hσ : quadSingVal κ m j ≠ 0) (t : Fin m) :
    approxSingFunFun κ m j (midpointGrid m t) =
      Real.sqrt (m : ℝ) * quadRightSingVec κ m ⟨j, hj⟩ t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne'
  have hsqrt0 : Real.sqrt (m : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj))
  have hmul := congrFun (quadratureMatrix_transpose_mulVec_left κ m ⟨j, hj⟩) t
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, quadratureMatrix_apply,
    Pi.smul_apply, smul_eq_mul] at hmul
  have hsum :
      ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) (midpointGrid m t) =
        (m : ℝ) * (quadSingVal κ m j * quadRightSingVec κ m ⟨j, hj⟩ t) := by
    have h1 : (1 / (m : ℝ)) * ∑ l : Fin m, (quadLeftSingVec κ m ⟨j, hj⟩ l *
        κ (midpointGrid m l) (midpointGrid m t)) =
        quadSingVal κ m j * quadRightSingVec κ m ⟨j, hj⟩ t := by
      rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun l _ ↦ by ring).trans hmul
    calc ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) (midpointGrid m t)
        = (m : ℝ) * ((1 / (m : ℝ)) * ∑ l : Fin m,
            quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) (midpointGrid m t)) := by
          field_simp [hm0]
      _ = (m : ℝ) * (quadSingVal κ m j * quadRightSingVec κ m ⟨j, hj⟩ t) := by rw [h1]
  rw [approxSingFunFun_of_lt κ hj, hsum]
  field_simp [hσ, hsqrt0]
  rw [Real.sq_sqrt (Nat.cast_nonneg m)]

theorem contDiffOn_approxSingFunFun {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) : ContDiffOn ℝ 2 (approxSingFunFun κ m j) (Set.Icc 0 1) := by
  by_cases hj : j < m
  · rw [show approxSingFunFun κ m j = fun y ↦ (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y from
      funext (approxSingFunFun_of_lt κ hj)]
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦
      contDiffOn_const.mul (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l)))
  · rw [show approxSingFunFun κ m j = fun _ ↦ (0 : ℝ) from
      funext (approxSingFunFun_of_ge κ (not_lt.mp hj))]
    exact contDiffOn_const

private lemma abs_sum_leftSingVec_mul_bound {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hC : 0 ≤ C_K)
    (m j : ℕ) (hj : j < m) (f : Fin m → ℝ) (hf : ∀ l, |f l| ≤ C_K) :
    |(quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * f l| ≤ C_K / quadSingVal κ m j := by
  have hσ_nn : 0 ≤ quadSingVal κ m j := quadSingVal_nonneg κ m j
  rcases eq_or_lt_of_le hσ_nn with hσ0 | _hσpos
  · simp [← hσ0]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hw_norm : ‖quadLeftSingVec κ m ⟨j, hj⟩‖ = 1 :=
    (orthonormal_quadLeftSingVec κ m).1 ⟨j, hj⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hσ_nn),
    abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
  calc (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        |∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * f l|
      ≤ (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
          ∑ l : Fin m, |quadLeftSingVec κ m ⟨j, hj⟩ l * f l| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
          (∑ l : Fin m, |quadLeftSingVec κ m ⟨j, hj⟩ l| * C_K) := by
        gcongr with l _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf l) (abs_nonneg _)
    _ = (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
          ((∑ l : Fin m, |quadLeftSingVec κ m ⟨j, hj⟩ l|) * C_K) := by rw [← Finset.sum_mul]
    _ ≤ (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * C_K) := by
        gcongr; exact sum_abs_le_sqrt_of_norm_eq_one _ hw_norm
    _ = C_K / quadSingVal κ m j := by field_simp [hsqrt_pos.ne']

theorem abs_approxSingFunFun_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |approxSingFunFun κ m j y| ≤ C_K / quadSingVal κ m j := by
  by_cases hj : j < m
  · rw [approxSingFunFun_of_lt κ hj]
    exact abs_sum_leftSingVec_mul_bound hκ.nonneg m j hj _
      fun l ↦ hκ.abs_le _ (midpointGrid_mem_Icc m l) y hy
  · rw [approxSingFunFun_of_ge κ (not_lt.mp hj), abs_zero]
    exact div_nonneg hκ.nonneg (quadSingVal_nonneg κ m j)

private lemma iteratedDeriv_approxSingFunFun {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hj : j < m) {n : ℕ} (hn : n ≤ 2) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv n (approxSingFunFun κ m j) y =
      (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * iteratedDeriv n (κ (midpointGrid m l)) y := by
  have hfun : approxSingFunFun κ m j = fun z ↦ (quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
      ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) z :=
    funext (approxSingFunFun_of_lt κ hj)
  have hcd : ∀ l : Fin m, ContDiffAt ℝ n (fun z ↦ quadLeftSingVec κ m ⟨j, hj⟩ l *
      κ (midpointGrid m l) z) y := fun l ↦
    contDiffAt_const.mul (((hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l)).contDiffAt
      (Icc_mem_nhds hy.1 hy.2)).of_le (by exact_mod_cast hn))
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum fun l _ ↦ hcd l]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ iteratedDeriv_const_mul_field _ _

theorem abs_deriv_approxSingFunFun_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (approxSingFunFun κ m j) y| ≤ C_K / quadSingVal κ m j := by
  by_cases hj : j < m
  · rw [← iteratedDeriv_one, iteratedDeriv_approxSingFunFun hκ hj (by norm_num) hy]
    simp_rw [iteratedDeriv_one]
    exact abs_sum_leftSingVec_mul_bound hκ.nonneg m j hj _
      fun l ↦ hκ.abs_deriv_snd_le _ (midpointGrid_mem_Icc m l) y hy
  · rw [show approxSingFunFun κ m j = fun _ ↦ (0 : ℝ) from
      funext (approxSingFunFun_of_ge κ (not_lt.mp hj)), deriv_const, abs_zero]
    exact div_nonneg hκ.nonneg (quadSingVal_nonneg κ m j)

theorem abs_iteratedDeriv_two_approxSingFunFun_le {κ : ℝ → ℝ → ℝ} {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m j : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |iteratedDeriv 2 (approxSingFunFun κ m j) y| ≤ C_K / quadSingVal κ m j := by
  by_cases hj : j < m
  · rw [iteratedDeriv_approxSingFunFun hκ hj le_rfl hy]
    exact abs_sum_leftSingVec_mul_bound hκ.nonneg m j hj _
      fun l ↦ hκ.abs_iteratedDeriv_snd_le _ (midpointGrid_mem_Icc m l) y hy
  · rw [show approxSingFunFun κ m j = fun _ ↦ (0 : ℝ) from
      funext (approxSingFunFun_of_ge κ (not_lt.mp hj))]
    simp [div_nonneg hκ.nonneg (quadSingVal_nonneg κ m j)]

private lemma memLp_approxSingFunFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) : MemLp (approxSingFunFun κ m j) 2 unitIccMeasure := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  refine MemLp.of_bound ?_ (C_K / quadSingVal κ m j)
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_approxSingFunFun_le hκ m j hy)
  change AEStronglyMeasurable (approxSingFunFun κ m j) (volume.restrict (Set.Icc (0 : ℝ) 1))
  exact (contDiffOn_approxSingFunFun hκ m j).continuousOn.aestronglyMeasurable measurableSet_Icc

/-- The $L^2([0, 1])$ approximate singular function $\tilde{v}_{jm}$ (`\eqref{sing}`). -/
def approxSingFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m j : ℕ) :
    Lp ℝ 2 unitIccMeasure :=
  (memLp_approxSingFunFun κ hκ m j).toLp (approxSingFunFun κ m j)
theorem coeFn_approxSingFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K) (m j : ℕ) :
    (approxSingFun κ hκ m j : ℝ → ℝ) =ᵐ[unitIccMeasure] approxSingFunFun κ m j :=
  (memLp_approxSingFunFun κ hκ m j).coeFn_toLp
theorem approxSingFun_of_ge (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hj : m ≤ j) : approxSingFun κ hκ m j = 0 := by
  refine Lp.ext ((coeFn_approxSingFun κ hκ m j).trans ?_)
  have hzero : (approxSingFunFun κ m j : ℝ → ℝ) =ᵐ[unitIccMeasure] 0 :=
    Filter.Eventually.of_forall fun y ↦ approxSingFunFun_of_ge κ hj y
  exact hzero.trans (Lp.coeFn_zero ℝ 2 unitIccMeasure).symm
theorem inner_approxSingFun_eq_integral (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    ⟪approxSingFun κ hκ m j, f⟫_ℝ = ∫ y in (0 : ℝ)..1, approxSingFunFun κ m j y * f y := by
  rw [L2.inner_def, ← integral_unitIcc_eq_intervalIntegral]
  refine integral_congr_ae ((coeFn_approxSingFun κ hκ m j).mono fun y hy ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]

/-- Representation $\tilde{v}_{jm} = \tilde{\sigma}_{jm}^{-1} K_m^* \tilde{w}_{jm}$ for $j < m$. -/
theorem approxSingFun_eq_smul_adjoint (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hj : j < m) :
    approxSingFun κ hκ m j =
      (quadSingVal κ m j)⁻¹ •
        (normSemiDiscreteOp κ hκ m).adjoint (quadLeftSingVec κ m ⟨j, hj⟩) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, adjoint_inner_left,
    PiLp.inner_apply, inner_approxSingFun_eq_integral]
  have hint : ∀ l : Fin m, IntervalIntegrable (fun y ↦ κ (midpointGrid m l) y * f y) volume 0 1 :=
    fun l ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have h1 : MemLp (fun y ↦ κ (midpointGrid m l) y) 2 unitIccMeasure := by
        have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
        refine MemLp.of_bound ?_ C_K ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
          rw [Real.norm_eq_abs]; exact hκ.abs_le _ (midpointGrid_mem_Icc m l) y hy)
        change AEStronglyMeasurable (fun y ↦ κ (midpointGrid m l) y)
          (volume.restrict (Set.Icc (0 : ℝ) 1))
        exact (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l)).continuousOn.aestronglyMeasurable
          measurableSet_Icc
      have h2 := memLp_one_iff_integrable.mp (h1.mul (Lp.memLp f))
      change Integrable (fun y ↦ κ (midpointGrid m l) y * f y)
        (volume.restrict (Set.Icc 0 1)) at h2
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at h2
  have hfun : (fun y ↦ approxSingFunFun κ m j y * f y) = fun y ↦
      ∑ l : Fin m, ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        quadLeftSingVec κ m ⟨j, hj⟩ l) * (κ (midpointGrid m l) y * f y) := by
    ext y; rw [approxSingFunFun_of_lt κ hj, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum_eq := (intervalIntegrable_and_integral_finset_sum Finset.univ
    (fun l y ↦ ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
      quadLeftSingVec κ m ⟨j, hj⟩ l) * (κ (midpointGrid m l) y * f y))
    fun l _ ↦ (hint l).const_mul _).2
  rw [hfun, hsum_eq]
  simp only [intervalIntegral.integral_const_mul, normSemiDiscreteOp_apply, Real.inner_apply,
    one_div]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Dual inner-product identity (`coarse.tex` L1046):
$\langle f, \tilde{v}_{jm} \rangle = \langle K_m f, \tilde{w}_{jm} \rangle_{\mathbb{R}^m} /
\tilde{\sigma}_{jm}$ for $j < m$. -/
theorem inner_approxSingFun_eq_div (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hj : j < m) (f : Lp ℝ 2 unitIccMeasure) :
    ⟪f, approxSingFun κ hκ m j⟫_ℝ =
      ⟪normSemiDiscreteOp κ hκ m f, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ / quadSingVal κ m j := by
  rw [approxSingFun_eq_smul_adjoint κ hκ hj, inner_smul_right, adjoint_inner_right, div_eq_inv_mul]

/-- Scaling $\sqrt{m}\,K_m f$ recovers exact kernel values at the midpoint nodes. -/
theorem sqrt_smul_normSemiDiscreteOp_apply (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m : ℕ} (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    (Real.sqrt (m : ℝ) • normSemiDiscreteOp κ hκ m f) l =
      ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * f y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  have hsqrt0 : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  simp [PiLp.smul_apply, smul_eq_mul, normSemiDiscreteOp_apply, one_div, hsqrt0]

/-- Data-vector inner-product identity:
$\langle \sqrt{m}\,K_m f, \tilde{w}_{jm} \rangle_{\mathbb{R}^m} / (\sqrt{m}\,\tilde{\sigma}_{jm})
= \langle f, \tilde{v}_{jm} \rangle$ for $j < m$. -/
theorem inner_sqrt_smul_div_eq_inner_approxSingFun (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m j : ℕ} (hj : j < m) (f : Lp ℝ 2 unitIccMeasure) :
    ⟪Real.sqrt (m : ℝ) • normSemiDiscreteOp κ hκ m f, quadLeftSingVec κ m ⟨j, hj⟩⟫_ℝ /
        (Real.sqrt (m : ℝ) * quadSingVal κ m j) =
      ⟪f, approxSingFun κ hκ m j⟫_ℝ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hsqrt0 : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  rw [inner_approxSingFun_eq_div κ hκ hj f, inner_smul_left, starRingEnd_apply, star_trivial,
    mul_div_mul_left _ _ hsqrt0]

/-- Every element in the kernel of the continuous Fredholm operator $K$ also lies in the kernel of
the semi-discrete operator $K_m$, by continuity of $x \mapsto \int_0^1 \kappa(x, y) h(y)\,dy$. -/
theorem normSemiDiscreteOp_eq_zero_of_mem_ker (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) (m : ℕ) {h : Lp ℝ 2 unitIccMeasure}
    (hh : h ∈ LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure)) :
    normSemiDiscreteOp κ hκ m h = 0 := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  ext l
  rw [PiLp.zero_apply, normSemiDiscreteOp_apply]
  suffices hzero : ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * h y = 0 by rw [hzero, mul_zero]
  let g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..1, κ x y * h y
  have hg_ae : g =ᵐ[unitIccMeasure] 0 :=
    (coeFn_fredholmOp κ hκ h).symm.trans
      ((show fredholmOp κ hκ h = 0 from hh) ▸ Lp.coeFn_zero ℝ 2 unitIccMeasure)
  let x₀ := midpointGrid m l
  have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 := midpointGrid_mem_Ioo m l
  change g x₀ = 0
  by_contra hne
  have hε : 0 < |g x₀| / 2 := half_pos (abs_pos.mpr hne)
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hκ.continuousOn
  obtain ⟨η, hη, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc ((|g x₀| / 2) / (‖h‖ + 1)) (by positivity)
  let r : ℝ := min (min x₀ (1 - x₀)) (η / 2)
  have hr : 0 < r := lt_min (lt_min hx₀.1 (sub_pos.mpr hx₀.2)) (half_pos hη)
  let J := Set.Icc (x₀ - r) (x₀ + r)
  have hJ_sub : J ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (min x₀ (1 - x₀)) (η / 2), min_le_left x₀ (1 - x₀)],
     by linarith [hx.2, min_le_left (min x₀ (1 - x₀)) (η / 2), min_le_right x₀ (1 - x₀)]⟩
  have hmem_row : ∀ x ∈ Set.Icc (0 : ℝ) 1, MemLp (κ x) 2 unitIccMeasure := fun x hx ↦ by
    refine MemLp.of_bound ?_ C_K ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact hκ.abs_le x hx y hy)
    change AEStronglyMeasurable (κ x) (volume.restrict (Set.Icc (0 : ℝ) 1))
    exact (hκ.contDiffOn_snd x hx).continuousOn.aestronglyMeasurable measurableSet_Icc
  have hg_inner : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), g x = ⟪(hmem_row x hx).toLp (κ x), h⟫_ℝ :=
    fun x hx ↦ by
      dsimp only [g]
      rw [L2.inner_def, ← integral_unitIcc_eq_intervalIntegral]
      exact integral_congr_ae ((hmem_row x hx).coeFn_toLp.mono fun y hy ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, hy, mul_comm])
  have hJ_ne : ∀ x ∈ J, g x ≠ 0 := fun x hx hgx0 ↦ by
    have hxI := hJ_sub hx
    have hx₀I := Set.Ioo_subset_Icc_self hx₀
    have hdist_lt : |x - x₀| < η := by
      have : r ≤ η / 2 := min_le_right _ _
      rw [abs_sub_lt_iff]; constructor <;> linarith [hx.1, hx.2]
    let dLp := (hmem_row x hxI).toLp (κ x) - (hmem_row x₀ hx₀I).toLp (κ x₀)
    have hd_norm : ‖dLp‖ ≤ (|g x₀| / 2) / (‖h‖ + 1) := by
      refine norm_le_of_ae_abs_le (by positivity) ?_
      filter_upwards [Lp.coeFn_sub ((hmem_row x hxI).toLp (κ x)) ((hmem_row x₀ hx₀I).toLp (κ x₀)),
        (hmem_row x hxI).coeFn_toLp, (hmem_row x₀ hx₀I).coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with y hsub hy1 hy2 hyI
      rw [hsub, Pi.sub_apply, hy1, hy2]
      have hp : dist (x, y) (x₀, y) < η := by simpa [Prod.dist_eq, dist_self, Real.dist_eq]
      exact le_of_lt (by simpa [Real.dist_eq] using hη_uc (x, y) ⟨hxI, hyI⟩ (x₀, y) ⟨hx₀I, hyI⟩ hp)
    have hdiff : |g x - g x₀| < |g x₀| / 2 := by
      conv_lhs => rw [hg_inner x hxI, hg_inner x₀ hx₀I, ← inner_sub_left]
      calc |⟪dLp, h⟫_ℝ| ≤ ‖dLp‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ ((|g x₀| / 2) / (‖h‖ + 1)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hd_norm (norm_nonneg h)
        _ < ((|g x₀| / 2) / (‖h‖ + 1)) * (‖h‖ + 1) := by gcongr; linarith
        _ = |g x₀| / 2 := div_mul_cancel₀ _ (by positivity)
    rw [hgx0, zero_sub, abs_neg] at hdiff; linarith
  have hmeas0 : unitIccMeasure J = 0 :=
    measure_mono_null (fun x hx ↦ hJ_ne x hx) (ae_iff.mp hg_ae)
  have hmeas_pos : unitIccMeasure J ≠ 0 := by
    change volume.restrict (Set.Icc (0 : ℝ) 1) J ≠ 0
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hJ_sub,
      Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact hmeas_pos hmeas0

/-- Every approximate singular function $\tilde{v}_{jm}$ belongs to $(\ker K)^\perp$. -/
theorem approxSingFun_mem_ker_orthogonal (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    (m j : ℕ) :
    approxSingFun κ hκ m j ∈
      (LinearMap.ker (fredholmOp κ hκ : Lp ℝ 2 unitIccMeasure →ₗ[ℝ] Lp ℝ 2 unitIccMeasure))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro h hh
  by_cases hj : j < m
  · rw [inner_approxSingFun_eq_div κ hκ hj h, normSemiDiscreteOp_eq_zero_of_mem_ker κ hκ m hh,
      inner_zero_left, zero_div]
  · rw [approxSingFun_of_ge κ hκ (not_lt.mp hj), inner_zero_right]

end ApproxSingFun

/-! ### Lemma `\ref{lem002}` (Part 1): Approximate Orthonormality and Residual Bound -/

section Lemma002Residual

private lemma inner_approxSingFun_eq_sum_integral (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ⟪approxSingFun κ hκ m j, approxSingFun κ hκ m i⟫_ℝ =
      (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ *
        ∑ l : Fin m, ∑ l' : Fin m,
          quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l' *
            ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * κ (midpointGrid m l') y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt hm_pos.le
  rw [L2.inner_def]
  have hae : (fun y ↦ approxSingFun κ hκ m j y * approxSingFun κ hκ m i y) =ᵐ[unitIccMeasure]
      fun y ↦ approxSingFunFun κ m j y * approxSingFunFun κ m i y :=
    ((coeFn_approxSingFun κ hκ m j).and (coeFn_approxSingFun κ hκ m i)).mono fun y ⟨h1, h2⟩ ↦ by
      dsimp only; rw [h1, h2]
  have hint_eq : ∫ y, inner ℝ (approxSingFun κ hκ m j y) (approxSingFun κ hκ m i y)
      ∂unitIccMeasure = ∫ y in (0 : ℝ)..1, approxSingFunFun κ m j y * approxSingFunFun κ m i y := by
    rw [← integral_unitIcc_eq_intervalIntegral]
    exact integral_congr_ae (hae.mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [Real.inner_apply]; linarith)
  rw [hint_eq]
  have hprod : (fun y ↦ approxSingFunFun κ m j y * approxSingFunFun κ m i y) = fun y ↦
      (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ * ∑ l : Fin m, ∑ l' : Fin m,
        (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
          (κ (midpointGrid m l) y * κ (midpointGrid m l') y) := by
    ext y
    rw [approxSingFunFun_of_lt κ hj, approxSingFunFun_of_lt κ hi]
    have hcoeff : ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹) *
        ((quadSingVal κ m i)⁻¹ * (Real.sqrt (m : ℝ))⁻¹) =
        (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ := by
      rw [mul_mul_mul_comm, ← mul_inv, ← mul_inv, hsq, ← mul_inv]
    rw [show ((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        ∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y) *
        ((quadSingVal κ m i)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ *
        ∑ l' : Fin m, quadLeftSingVec κ m ⟨i, hi⟩ l' * κ (midpointGrid m l') y) =
        (((quadSingVal κ m j)⁻¹ * (Real.sqrt (m : ℝ))⁻¹) *
        ((quadSingVal κ m i)⁻¹ * (Real.sqrt (m : ℝ))⁻¹)) *
        ((∑ l : Fin m, quadLeftSingVec κ m ⟨j, hj⟩ l * κ (midpointGrid m l) y) *
        (∑ l' : Fin m, quadLeftSingVec κ m ⟨i, hi⟩ l' * κ (midpointGrid m l') y)) by ring]
    rw [hcoeff, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Finset.sum_congr rfl fun l' _ ↦ by ring
  have hcont : ∀ l l' : Fin m, IntervalIntegrable
      (fun y ↦ (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
        (κ (midpointGrid m l) y * κ (midpointGrid m l') y)) volume 0 1 := fun l l' ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (continuousOn_const.mul
      ((hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l)).continuousOn.mul
        (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l')).continuousOn)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
  have hsum_inner : ∀ l : Fin m, IntervalIntegrable
      (fun y ↦ ∑ l' : Fin m, (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
        (κ (midpointGrid m l) y * κ (midpointGrid m l') y)) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, ∑ l' : Fin m,
        (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
          (κ (midpointGrid m l) y * κ (midpointGrid m l') y)) =
        ∑ l' : Fin m, ∫ y in (0 : ℝ)..1,
          (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
            (κ (midpointGrid m l) y * κ (midpointGrid m l') y) := fun l ↦
    intervalIntegrable_and_integral_finset_sum Finset.univ _ fun l' _ ↦ hcont l l'
  have hsum_outer := (intervalIntegrable_and_integral_finset_sum Finset.univ
    (fun l y ↦ ∑ l' : Fin m, (quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l') *
      (κ (midpointGrid m l) y * κ (midpointGrid m l') y)) fun l _ ↦ (hsum_inner l).1).2
  rw [hprod, intervalIntegral.integral_const_mul, hsum_outer]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(hsum_inner l).2]
  exact Finset.sum_congr rfl fun l' _ ↦ by rw [intervalIntegral.integral_const_mul, mul_assoc]

private lemma ite_eq_sum_midpoint (κ : ℝ → ℝ → ℝ) {m i j : ℕ} (hi : i < m) (hj : j < m)
    (hσi : quadSingVal κ m i ≠ 0) (hσj : quadSingVal κ m j ≠ 0) :
    (if i = j then (1 : ℝ) else 0) =
      (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ *
        ∑ l : Fin m, ∑ l' : Fin m,
          quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l' *
            ((1 / (m : ℝ)) * ∑ t : Fin m,
              κ (midpointGrid m l) (midpointGrid m t) *
                κ (midpointGrid m l') (midpointGrid m t)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hi).ne'
  have hδ : (if i = j then (1 : ℝ) else 0) =
      ⟪quadRightSingVec κ m ⟨j, hj⟩, quadRightSingVec κ m ⟨i, hi⟩⟫_ℝ := by
    rw [inner_quadRightSingVec]
    by_cases h1 : i = j
    · subst h1; simp
    · have h2 : (⟨j, hj⟩ : Fin m) ≠ ⟨i, hi⟩ := fun h ↦ h1 (congrArg Fin.val h).symm
      simp [h1, h2]
  rw [hδ, PiLp.inner_apply]
  have hmulj := congrFun (quadratureMatrix_transpose_mulVec_left κ m ⟨j, hj⟩)
  have hmuli := congrFun (quadratureMatrix_transpose_mulVec_left κ m ⟨i, hi⟩)
  have hterm : ∀ t : Fin m,
      ⟪quadRightSingVec κ m ⟨j, hj⟩ t, quadRightSingVec κ m ⟨i, hi⟩ t⟫_ℝ =
        (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ *
          ((1 / (m : ℝ)) * ∑ l : Fin m, ∑ l' : Fin m,
            quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l' *
              (κ (midpointGrid m l) (midpointGrid m t) *
                κ (midpointGrid m l') (midpointGrid m t))) := fun t ↦ by
    have hjt := hmulj t; have hit := hmuli t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, quadratureMatrix_apply,
      Pi.smul_apply, smul_eq_mul] at hjt hit
    rw [Real.inner_apply]
    have hprod_t : (quadSingVal κ m j * quadRightSingVec κ m ⟨j, hj⟩ t) *
        (quadSingVal κ m i * quadRightSingVec κ m ⟨i, hi⟩ t) =
        (1 / (m : ℝ) ^ 2) * ∑ l : Fin m, ∑ l' : Fin m,
          quadLeftSingVec κ m ⟨j, hj⟩ l * quadLeftSingVec κ m ⟨i, hi⟩ l' *
            (κ (midpointGrid m l) (midpointGrid m t) *
              κ (midpointGrid m l') (midpointGrid m t)) := by
      rw [← hjt, ← hit, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
    have hinv : quadRightSingVec κ m ⟨j, hj⟩ t * quadRightSingVec κ m ⟨i, hi⟩ t =
        (quadSingVal κ m j * quadSingVal κ m i)⁻¹ *
          ((quadSingVal κ m j * quadRightSingVec κ m ⟨j, hj⟩ t) *
            (quadSingVal κ m i * quadRightSingVec κ m ⟨i, hi⟩ t)) := by field_simp [hσi, hσj]
    rw [hinv, hprod_t]; field_simp [hm0, hσi, hσj]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Approximate orthonormality (Lemma `\ref{lem002}`, `\eqref{lem002:e1}`): for $i, j < J_m$,
$|\langle \tilde{v}_{jm}, \tilde{v}_{im} \rangle - \delta_{ij}| \le
\frac{C_K^2}{3 \sigma_j \sigma_i m^2}$. -/
theorem abs_inner_approxSingFun_sub_ite_le (κ : ℝ → ℝ → ℝ) {C_K : ℝ}
    (hκ : IsC2KernelBound κ C_K) {m i j : ℕ} (hm : 1 ≤ m)
    (hcut :
      BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m (max i j)) :
    |⟪approxSingFun κ hκ m j, approxSingFun κ hκ m i⟫_ℝ - (if i = j then 1 else 0)| ≤
      C_K ^ 2 / (3 * ((fredholmOp κ hκ).singularValue j : ℝ) *
        ((fredholmOp κ hκ).singularValue i : ℝ) * (m : ℝ) ^ 2) := by
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hci : BelowSpectralCutoff σ C_K m i := belowSpectralCutoff_mono (le_max_left i j) hcut
  have hcj : BelowSpectralCutoff σ C_K m j := belowSpectralCutoff_mono (le_max_right i j) hcut
  have hi_lt : i < m := lt_of_belowSpectralCutoff hκ hm hci
  have hj_lt : j < m := lt_of_belowSpectralCutoff hκ hm hcj
  have hσi_pos : 0 < σ i := (hci.apply i le_rfl).1
  have hσj_pos : 0 < σ j := (hcj.apply j le_rfl).1
  have hqt_i_pos : 0 < quadSingVal κ m i :=
    quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm hci
  have hqt_j_pos : 0 < quadSingVal κ m j :=
    quadratureSingularValue_pos_of_belowSpectralCutoff hκ hm hcj
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [inner_approxSingFun_eq_sum_integral κ hκ hi_lt hj_lt,
    ite_eq_sum_midpoint κ hi_lt hj_lt hqt_i_pos.ne' hqt_j_pos.ne',
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hsub :
      (∑ l : Fin m, ∑ l' : Fin m, quadLeftSingVec κ m ⟨j, hj_lt⟩ l *
          quadLeftSingVec κ m ⟨i, hi_lt⟩ l' *
          ∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * κ (midpointGrid m l') y) -
        ∑ l : Fin m, ∑ l' : Fin m, quadLeftSingVec κ m ⟨j, hj_lt⟩ l *
          quadLeftSingVec κ m ⟨i, hi_lt⟩ l' * ((1 / (m : ℝ)) * ∑ t : Fin m,
            κ (midpointGrid m l) (midpointGrid m t) *
              κ (midpointGrid m l') (midpointGrid m t)) =
      ∑ l : Fin m, ∑ l' : Fin m, quadLeftSingVec κ m ⟨j, hj_lt⟩ l *
        quadLeftSingVec κ m ⟨i, hi_lt⟩ l' *
        ((∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * κ (midpointGrid m l') y) -
          (1 / (m : ℝ)) * ∑ t : Fin m,
            κ (midpointGrid m l) (midpointGrid m t) *
              κ (midpointGrid m l') (midpointGrid m t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [hsub]
  have hquad : ∀ l l' : Fin m,
      |(∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * κ (midpointGrid m l') y) -
        (1 / (m : ℝ)) * ∑ t : Fin m,
          κ (midpointGrid m l) (midpointGrid m t) *
             κ (midpointGrid m l') (midpointGrid m t)| ≤
        C_K ^ 2 / (6 * (m : ℝ) ^ 2) := fun l l' ↦
    (abs_integral_sub_midpoint_mul_le hm
      (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l))
      (hκ.contDiffOn_snd _ (midpointGrid_mem_Icc m l'))
      (fun y hy ↦ hκ.abs_le _ (midpointGrid_mem_Icc m l) y (Set.Ioo_subset_Icc_self hy))
      (fun y hy ↦ hκ.abs_deriv_snd_le _ (midpointGrid_mem_Icc m l) y hy)
      (fun y hy ↦ hκ.abs_iteratedDeriv_snd_le _ (midpointGrid_mem_Icc m l) y hy)
      (fun y hy ↦ hκ.abs_le _ (midpointGrid_mem_Icc m l') y (Set.Ioo_subset_Icc_self hy))
      (fun y hy ↦ hκ.abs_deriv_snd_le _ (midpointGrid_mem_Icc m l') y hy)
      (fun y hy ↦ hκ.abs_iteratedDeriv_snd_le _ (midpointGrid_mem_Icc m l') y hy)).trans_eq
      (by ring)
  have hsum_abs :
      |∑ l : Fin m, ∑ l' : Fin m, quadLeftSingVec κ m ⟨j, hj_lt⟩ l *
          quadLeftSingVec κ m ⟨i, hi_lt⟩ l' *
          ((∫ y in (0 : ℝ)..1, κ (midpointGrid m l) y * κ (midpointGrid m l') y) -
            (1 / (m : ℝ)) * ∑ t : Fin m,
              κ (midpointGrid m l) (midpointGrid m t) *
                κ (midpointGrid m l') (midpointGrid m t))| ≤
        (m : ℝ) * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
    calc _ ≤ ∑ l : Fin m, ∑ l' : Fin m, |quadLeftSingVec κ m ⟨j, hj_lt⟩ l| *
          |quadLeftSingVec κ m ⟨i, hi_lt⟩ l'| * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_))
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hquad l l') (by positivity)
      _ = (∑ l : Fin m, |quadLeftSingVec κ m ⟨j, hj_lt⟩ l|) *
          (∑ l' : Fin m, |quadLeftSingVec κ m ⟨i, hi_lt⟩ l'|) *
          (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
          simp_rw [← Finset.sum_mul]
          rw [Finset.sum_mul_sum]
      _ ≤ (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by
          gcongr
          · exact sum_abs_le_sqrt_of_norm_eq_one _ ((orthonormal_quadLeftSingVec κ m).1 ⟨j, hj_lt⟩)
          · exact sum_abs_le_sqrt_of_norm_eq_one _ ((orthonormal_quadLeftSingVec κ m).1 ⟨i, hi_lt⟩)
      _ = (m : ℝ) * (C_K ^ 2 / (6 * (m : ℝ) ^ 2)) := by rw [Real.mul_self_sqrt hm_pos.le]
  have hqt_prod : σ j * σ i < 2 * (quadSingVal κ m j * quadSingVal κ m i) := by
    have hsi : σ i ^ 2 / 2 < quadSingVal κ m i ^ 2 :=
      sq_quadratureSingularValue_gt_half_sq hκ hm hci
    have hsj : σ j ^ 2 / 2 < quadSingVal κ m j ^ 2 :=
      sq_quadratureSingularValue_gt_half_sq hκ hm hcj
    have hsq : (σ j * σ i) ^ 2 < (2 * (quadSingVal κ m j * quadSingVal κ m i)) ^ 2 := by
      nlinarith [sq_pos_of_pos hσi_pos, sq_pos_of_pos hσj_pos, sq_pos_of_pos hqt_i_pos,
        sq_pos_of_pos hqt_j_pos]
    exact (sq_lt_sq₀ (mul_pos hσj_pos hσi_pos).le (by positivity)).mp hsq
  calc (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ * _
      ≤ (quadSingVal κ m j * quadSingVal κ m i * (m : ℝ))⁻¹ *
          ((m : ℝ) * (C_K ^ 2 / (6 * (m : ℝ) ^ 2))) := by gcongr
    _ = C_K ^ 2 / (6 * quadSingVal κ m j * quadSingVal κ m i * (m : ℝ) ^ 2) := by
        field_simp [hm_pos.ne', hqt_i_pos.ne', hqt_j_pos.ne']
    _ ≤ C_K ^ 2 / (3 * σ j * σ i * (m : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [sq_pos_of_pos hm_pos])

/-- Sharper squared-norm bound $\|\tilde{v}_{jm}\|^2 \le 3 / 2$ for $j < J_m$. -/
theorem norm_sq_approxSingFun_le_three_halves (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    ‖approxSingFun κ hκ m j‖ ^ 2 ≤ 3 / 2 := by
  let σ : ℕ → ℝ := fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)
  have hlim : Filter.Tendsto σ Filter.atTop (nhds 0) := NNReal.tendsto_coe.mpr
    (IsCompactOperator.tendsto_singularValue (isCompactOperator_fredholmOp κ hκ))
  have hj := hcut.apply j le_rfl
  have hgap_le : specGap σ j ≤ σ j ^ 2 := specGap_le_sq hlim hj.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgap_pos : 0 < specGap σ j := hj.2.1
  have hlt : 2 * C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) < 1 :=
    (le_max_left _ _).trans_lt hj.2.2
  have hhalf : C_K ^ 2 / (3 * σ j ^ 2 * (m : ℝ) ^ 2) < 1 / 2 := by
    have h1 : C_K ^ 2 / (3 * σ j ^ 2 * (m : ℝ) ^ 2) ≤
        C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg C_K) (by positivity)
        (by nlinarith [sq_pos_of_pos hm_pos])
    have h2 : C_K ^ 2 / (3 * specGap σ j * (m : ℝ) ^ 2) < 1 / 2 := by
      have hden : 0 < 3 * specGap σ j * (m : ℝ) ^ 2 := by positivity
      rw [div_lt_one hden] at hlt
      rw [div_lt_iff₀ hden]; linarith
    exact h1.trans_lt h2
  have hinner := abs_inner_approxSingFun_sub_ite_le κ hκ hm (i := j) (j := j)
    (by simpa [max_self] using hcut)
  simp only [ite_true, real_inner_self_eq_norm_sq] at hinner
  have hle := (le_abs_self _).trans hinner
  rw [show 3 * σ j * σ j * (m : ℝ) ^ 2 = 3 * σ j ^ 2 * (m : ℝ) ^ 2 by ring] at hle
  linarith

/-- Squared-norm bound $\|\tilde{v}_{jm}\|^2 \le 2$ for $j < J_m$. -/
theorem norm_sq_approxSingFun_le_two (κ : ℝ → ℝ → ℝ) {C_K : ℝ} (hκ : IsC2KernelBound κ C_K)
    {m j : ℕ} (hm : 1 ≤ m)
    (hcut : BelowSpectralCutoff (fun l ↦ ((fredholmOp κ hκ).singularValue l : ℝ)) C_K m j) :
    ‖approxSingFun κ hκ m j‖ ^ 2 ≤ 2 :=
  (norm_sq_approxSingFun_le_three_halves κ hκ hm hcut).trans (by norm_num)

end Lemma002Residual

end Papers.arxiv_2401_16250
