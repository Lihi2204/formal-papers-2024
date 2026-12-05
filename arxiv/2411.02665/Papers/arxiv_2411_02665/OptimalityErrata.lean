module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust-Region
   Algorithm for Noisy Equality Constrained Optimization", arXiv:2411.02665 (v1),
   https://arxiv.org/abs/2411.02665. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02665.OptimalityConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Optimality-Phase Formalization-Note Counterexamples

Compiling Lean 4 counterexamples witnessing source discrepancies in the optimality analysis
(Section 3.3 of `arXiv:2411.02665v1`, `Noisy_BO.tex`), corresponding to Items 7 and 10 under
`## Formalization Notes` in `Papers/arxiv_2411_02665/README.md`.

## Main declarations

- `counterexample_nu_gt_nuBar_of_large_nuInit` (Note 7: `ν_{k''} ≤ ν̄` fails when `ν_{-1} > ν̄`,
  Lemma 8);
- `counterexample_prop4_one_sub_tau_neg` (Note 10: `(1 - τ) < 0` denominator in `P_{gZ}^{II}`,
  Prop. 4);
- `counterexample_prop4_missing_Lf_Lc` (Note 10: dropped `(L_f + ν_{k''} L_c)` factor in
  `P_{gZ}^{II}`, Prop. 4).
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

section OptimalityErrata

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev F1 : Type := EuclideanSpace ℝ (Fin 1)

private noncomputable def unitF1 : F1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)

private lemma unitF1_apply : unitF1 0 = 1 := rfl

private lemma norm_unitF1 : ‖unitF1‖ = 1 := by
  have hsq : ‖unitF1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [unitF1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma norm_f1_eq_abs (y : F1) : ‖y‖ = |y 0| := by
  have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_e2_coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def witnessProj0 : E2 →L[ℝ] F1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight unitF1

private lemma witnessProj0_apply (x : E2) : (witnessProj0 x) 0 = x 0 := by
  simp [witnessProj0, unitF1_apply]

private lemma norm_witnessProj0_apply (x : E2) : ‖witnessProj0 x‖ = |x 0| := by
  rw [norm_f1_eq_abs, witnessProj0_apply]

private lemma norm_witnessProj0_le_one : ‖witnessProj0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_witnessProj0_apply]; exact norm_e2_coord_le x 0

private noncomputable def witnessInc1 : F1 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (WithLp.toLp 2 ![0, 1])

private lemma witnessInc1_apply_zero (t : F1) : (witnessInc1 t) 0 = 0 := by
  simp [witnessInc1]

private lemma witnessInc1_apply_one (t : F1) : (witnessInc1 t) 1 = t 0 := by
  simp [witnessInc1]

private lemma norm_witnessInc1_apply (t : F1) : ‖witnessInc1 t‖ = ‖t‖ := by
  have hsq : ‖witnessInc1 t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessInc1_apply_zero, witnessInc1_apply_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def witnessInc0 : F1 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (WithLp.toLp 2 ![1, 0])

private lemma witnessProj0_adjoint_eq : witnessProj0.adjoint = witnessInc0 := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, witnessProj0_apply, witnessInc0]

private lemma norm_witnessInc0_unitF1 : ‖witnessInc0 unitF1‖ = 1 := by
  have hsq : ‖witnessInc0 unitF1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessInc0, unitF1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma witnessProj0_fullRank (P : NoisyEqualityProblem E2 F1)
    (it : ByrdOmojokunIterate E2) (hA : ∀ k, P.ATilde (it.x k) = witnessProj0) :
    HasFullRankJacobian P it 1 1 where
  sigmaMin_pos := zero_lt_one
  sigmaMin_le_sigmaMax := le_rfl
  singularValues_ge k i hi := by
    have hfin1 : Module.finrank ℝ F1 = 1 := finrank_euclideanSpace_fin
    rw [hfin1] at hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    set A : E2 →ₗ[ℝ] F1 := (P.ATilde (it.x k)).toLinearMap
    have hsing := (LinearMap.adjoint A).singularValues_eq_single_of_finrank_eq_one hfin1
      norm_unitF1
    rw [← LinearMap.singularValues_adjoint A, hsing, Finsupp.single_eq_same]
    have hA_eq : LinearMap.adjoint A unitF1 = witnessInc0 unitF1 := by
      have h1 : LinearMap.adjoint A = ((P.ATilde (it.x k)).adjoint : F1 →ₗ[ℝ] E2) := by
        rw [ContinuousLinearMap.adjoint_toLinearMap]
      rw [h1, hA k, witnessProj0_adjoint_eq]; rfl
    rw [hA_eq, norm_witnessInc0_unitF1]
  norm_le k := by rw [hA k]; exact norm_witnessProj0_le_one

private lemma witnessProj0_nullSpace (P : NoisyEqualityProblem E2 F1)
    (hc : ∀ x, fderiv ℝ P.c x = witnessProj0) (hA : ∀ x, P.ATilde x = witnessProj0) :
    HasNullSpaceBasisBound P (fun _ ↦ witnessInc1) (fun _ ↦ witnessInc1) 0 where
  epsZ_nonneg := le_rfl
  Z_isometry _ d := norm_witnessInc1_apply d
  ZTilde_isometry _ d := norm_witnessInc1_apply d
  Z_range x := by
    rw [hc x]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i; simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simpa [witnessProj0_apply] using h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  ZTilde_range x := by
    rw [hA x]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i; simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simpa [witnessProj0_apply] using h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  deltaZ_bound _ := by rw [sub_self, norm_zero]

/-- **Formalization Note 7 (`README.md#formalization-notes` §7, `Noisy_BO.tex` Lemma 8,
L1483)**: `it.nu k ≤ nuBar` fails whenever the initial penalty parameter `ν_{-1}`
strictly exceeds `nuBar` and no penalty increases occur. -/
theorem counterexample_nu_gt_nuBar_of_large_nuInit :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 1))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 0 0 ∧
      HasBoundedIterates P it 1 1 1 0 ∧
      HasBoundedGradIterates P it 1 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      nuBar C 1 1 1 1 1 < C.nuInit ∧
      ∀ k, nuBar C 1 1 1 1 1 < it.nu k := by
  let C : ByrdOmojokunConstants := {
    pi1 := 1 / 2, pi0 := 1 / 4, zeta := 1 / 2, tau := 2, nuInit := 100, delta0 := 1,
    epsF := 1, epsC := 0, epsG := 0, epsA := 0,
    pi1_pos := by norm_num, pi1_lt_one := by norm_num,
    pi0_pos := by norm_num, pi0_lt_one := by norm_num,
    zeta_pos := by norm_num, zeta_lt_one := by norm_num,
    tau_gt_one := by norm_num, nuInit_pos := by norm_num, delta0_pos := by norm_num,
    epsF_nonneg := zero_le_one, epsC_nonneg := le_rfl, epsG_nonneg := le_rfl,
    epsA_nonneg := le_rfl }
  let P : NoisyEqualityProblem F1 F1 := {
    f := fun _ ↦ 0, c := fun y ↦ y, fTilde := fun _ ↦ 0, cTilde := fun y ↦ y,
    gTilde := fun _ ↦ 0, ATilde := fun _ ↦ ContinuousLinearMap.id ℝ F1 }
  let it : ByrdOmojokunIterate F1 := {
    x := fun _ ↦ 0, W := fun _ ↦ 0, v := fun _ ↦ 0, p := fun _ ↦ 0,
    nu := fun _ ↦ 100, delta := fun k ↦ 2 ^ k }
  have hnb : nuBar C 1 1 1 1 1 = 48 := by
    rw [nuBar_def, normalStepBound_def]
    simp only [C]; norm_num
  have hxi : C.xi = 8 / 3 := by
    rw [ByrdOmojokunConstants.xi_def]; simp only [C]; norm_num
  have hc_id : ∀ y : F1, fderiv ℝ P.c y = ContinuousLinearMap.id ℝ F1 :=
    fun y ↦ (hasFDerivAt_id y).fderiv
  have hrun : IsByrdOmojokunRun C P it := {
    delta_init := by simp [it, C]
    W_symm := fun _ _ _ ↦ by simp [it]
    v_norm := fun k ↦ by
      simp only [it, C, norm_zero]
      positivity
    v_mem_range_adjoint := fun _ ↦ Submodule.zero_mem _
    v_opt := fun _ _ _ ↦ by simp [it, P]
    p_eq_lin := fun _ ↦ by simp [it, P]
    p_norm := fun k ↦ by
      simp only [it, norm_zero]
      positivity
    p_opt := fun _ _ _ _ ↦ by simp [it, P]
    nu_update := fun k ↦ ⟨0, by cases k <;> simp [it, C],
      by simp [it, P],
      fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    step_update := fun k ↦ Or.inl ⟨by
      rw [relaxedRatio_apply, ared_apply, predRed_eq_vpred_sub, vpred_apply, hxi]
      simp [it, P, C]
      norm_num, by simp [it], by simp [it, C, pow_succ']⟩ }
  have hsmooth : HasSmoothProblem P 0 0 := {
    Lf_nonneg := le_rfl, Lc_nonneg := le_rfl
    f_diff := differentiable_const 0, c_diff := differentiable_id
    grad_lip := fun u v ↦ by simp [P, gradient]
    jac_lip := fun u v ↦ by rw [hc_id, hc_id, sub_self, norm_zero, zero_mul] }
  have hbdd : HasBoundedIterates P it 1 1 1 0 := {
    MA_nonneg := zero_le_one, MW_nonneg := zero_le_one, Mc_nonneg := zero_le_one
    A_bound := fun _ ↦ ContinuousLinearMap.norm_id_le
    W_bound := fun _ ↦ by simp [it]
    c_bound := fun _ ↦ by simp [it, P]
    f_bddBelow := fun _ ↦ by simp [P] }
  have hgrad : HasBoundedGradIterates P it 1 := {
    Mg_nonneg := zero_le_one
    g_bound := fun _ ↦ by simp [P] }
  have hnoise : HasBoundedNoise C P := {
    deltaF_bound := fun _ ↦ by simp [NoisyEqualityProblem.deltaF_apply, P, C]
    deltaC_bound := fun _ ↦ by simp [NoisyEqualityProblem.deltaC_apply, P, C]
    deltaG_bound := fun _ ↦ by simp [NoisyEqualityProblem.deltaG_apply, P, C, gradient]
    deltaA_bound := fun x ↦ by rw [NoisyEqualityProblem.deltaA_apply, hc_id]; simp [P, C] }
  have hfull : HasFullRankJacobian P it 1 1 := {
    sigmaMin_pos := zero_lt_one, sigmaMin_le_sigmaMax := le_rfl
    singularValues_ge := fun k i hi ↦ by
      have hfin1 : Module.finrank ℝ F1 = 1 := finrank_euclideanSpace_fin
      rw [hfin1] at hi
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have hsing := (ContinuousLinearMap.id ℝ F1 :
        F1 →ₗ[ℝ] F1).singularValues_eq_single_of_finrank_eq_one hfin1 norm_unitF1
      simp only [P] at hsing ⊢
      rw [hsing, Finsupp.single_eq_same]
      simp [norm_unitF1]
    norm_le := fun _ ↦ ContinuousLinearMap.norm_id_le }
  exact ⟨C, P, it, hrun, hsmooth, hbdd, hgrad, hnoise, hfull, by rw [hnb]; simp [C]; norm_num,
    fun _ ↦ by rw [hnb]; simp [it]; norm_num⟩

section Prop4Setup

private noncomputable def prop4Constants : ByrdOmojokunConstants where
  pi1 := 1 / 2
  pi0 := 1 / 4
  zeta := 1 / 2
  tau := 2
  nuInit := 1
  delta0 := 1
  epsF := 0
  epsC := 0
  epsG := 0
  epsA := 0
  pi1_pos := by norm_num
  pi1_lt_one := by norm_num
  pi0_pos := by norm_num
  pi0_lt_one := by norm_num
  zeta_pos := by norm_num
  zeta_lt_one := by norm_num
  tau_gt_one := by norm_num
  nuInit_pos := zero_lt_one
  delta0_pos := zero_lt_one
  epsF_nonneg := le_rfl
  epsC_nonneg := le_rfl
  epsG_nonneg := le_rfl
  epsA_nonneg := le_rfl

private noncomputable def prop4GradF (x : E2) : E2 :=
  WithLp.toLp 2 ![0, (4 / 5 : ℝ) * Real.sin (20 * x 1)]

private noncomputable def prop4Problem : NoisyEqualityProblem E2 F1 where
  f x := (1 / 25 : ℝ) * (1 - Real.cos (20 * x 1))
  c x := witnessProj0 x
  fTilde x := (1 / 25 : ℝ) * (1 - Real.cos (20 * x 1))
  cTilde x := witnessProj0 x
  gTilde := prop4GradF
  ATilde _ := witnessProj0

private lemma prop4_hasGradientAt (x : E2) :
    HasGradientAt prop4Problem.f (prop4GradF x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hmul : HasFDerivAt (fun y : E2 ↦ 20 * y 1)
      ((20 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ)) x :=
    hp1.const_mul (20 : ℝ)
  have hcos := (Real.hasDerivAt_cos (20 * x 1)).comp_hasFDerivAt x hmul
  have hf := ((hasFDerivAt_const (1 : ℝ) x).sub hcos).const_mul (1 / 25 : ℝ)
  have heq : (1 / 25 : ℝ) • ((0 : E2 →L[ℝ] ℝ) - (-Real.sin (20 * x 1)) •
      ((20 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ))) =
      (InnerProductSpace.toDual ℝ E2 (prop4GradF x) : E2 →L[ℝ] ℝ) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [prop4GradF, dotProduct, Fin.sum_univ_two, sub_neg_eq_add]
    ring
  exact heq ▸ hf

private lemma prop4_gradient_eq (x : E2) : gradient prop4Problem.f x = prop4GradF x :=
  (prop4_hasGradientAt x).gradient

private lemma prop4_fderiv_c (x : E2) : fderiv ℝ prop4Problem.c x = witnessProj0 :=
  witnessProj0.hasFDerivAt.fderiv

private noncomputable def prop4Iterate : ByrdOmojokunIterate E2 where
  x _ := 0
  W _ := ContinuousLinearMap.id ℝ E2
  v _ := 0
  p _ := 0
  nu _ := 1
  delta k := (1 / 2 : ℝ) ^ k

private lemma prop4_isRun : IsByrdOmojokunRun prop4Constants prop4Problem prop4Iterate where
  delta_init := by simp [prop4Iterate, prop4Constants]
  W_symm _ _ _ := by simp [prop4Iterate]
  v_norm k := by
    simp only [prop4Iterate, prop4Constants, norm_zero]
    positivity
  v_mem_range_adjoint _ := Submodule.zero_mem _
  v_opt k v _ := by simp [prop4Iterate, prop4Problem, witnessProj0]
  p_eq_lin _ := rfl
  p_norm k := by
    simp only [prop4Iterate, norm_zero]
    positivity
  p_opt k p _ _ := by
    have hg0 : prop4Problem.gTilde (prop4Iterate.x k) = 0 := by
      ext i; fin_cases i <;> simp [prop4Iterate, prop4Problem, prop4GradF, Real.sin_zero]
    rw [show prop4Iterate.p k = 0 from rfl, show prop4Iterate.W k = ContinuousLinearMap.id ℝ E2
      from rfl, hg0]
    simp only [ContinuousLinearMap.coe_id', id_eq, inner_zero_right, mul_zero,
      add_zero, zero_add]
    exact mul_nonneg (by norm_num) (real_inner_self_nonneg (x := p))
  nu_update k := ⟨0, by cases k <;> simp [prop4Iterate, prop4Constants], by
    rw [predRed_eq_vpred_sub, vpred_apply]
    simp [prop4Iterate, prop4Problem, prop4GradF, witnessProj0, Real.sin_zero],
    fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  step_update k := Or.inr ⟨by
    rw [relaxedRatio_apply, ared_apply, predRed_eq_vpred_sub, vpred_apply]
    simp [prop4Iterate, prop4Problem, prop4Constants, prop4GradF, witnessProj0, Real.sin_zero],
    rfl, by dsimp only [prop4Iterate, prop4Constants]; rw [pow_succ]; ring⟩

private lemma prop4_smooth : HasSmoothProblem prop4Problem 16 0 where
  Lf_nonneg := by norm_num
  Lc_nonneg := le_rfl
  f_diff x := (prop4_hasGradientAt x).differentiableAt
  c_diff _ := witnessProj0.differentiableAt
  grad_lip u v := by
    rw [prop4_gradient_eq, prop4_gradient_eq]
    have hsq : ‖prop4GradF u - prop4GradF v‖ =
        (4 / 5 : ℝ) * |Real.sin (20 * u 1) - Real.sin (20 * v 1)| := by
      have hs : ‖prop4GradF u - prop4GradF v‖ ^ 2 =
          ((4 / 5 : ℝ) * |Real.sin (20 * u 1) - Real.sin (20 * v 1)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖(0 : ℝ) - 0‖ ^ 2 +
            ‖(4 / 5 : ℝ) * Real.sin (20 * u 1) - (4 / 5 : ℝ) * Real.sin (20 * v 1)‖ ^ 2 = _
        rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← mul_sub]
        simp only [Real.norm_eq_abs, sq_abs, mul_pow]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs
    rw [hsq]
    have hsin : |Real.sin (20 * u 1) - Real.sin (20 * v 1)| ≤ 20 * ‖u - v‖ := by
      refine (Real.abs_sin_sub_sin_le (20 * u 1) (20 * v 1)).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      exact mul_le_mul_of_nonneg_left (norm_e2_coord_le (u - v) 1) (by norm_num)
    calc (4 / 5 : ℝ) * |Real.sin (20 * u 1) - Real.sin (20 * v 1)|
        ≤ (4 / 5 : ℝ) * (20 * ‖u - v‖) := mul_le_mul_of_nonneg_left hsin (by norm_num)
      _ = 16 * ‖u - v‖ := by ring
  jac_lip _ _ := by rw [prop4_fderiv_c, prop4_fderiv_c, sub_self, norm_zero, zero_mul]

private lemma prop4_boundedIterates :
    HasBoundedIterates prop4Problem prop4Iterate 1 1000 0 0 where
  MA_nonneg := zero_le_one
  MW_nonneg := by norm_num
  Mc_nonneg := le_rfl
  A_bound _ := norm_witnessProj0_le_one
  W_bound _ := ContinuousLinearMap.norm_id_le.trans (by norm_num)
  c_bound _ := by simp [prop4Iterate, prop4Problem, witnessProj0]
  f_bddBelow _ := by simp [prop4Iterate, prop4Problem]

private lemma prop4_boundedGradIterates :
    HasBoundedGradIterates prop4Problem prop4Iterate 1 where
  Mg_nonneg := zero_le_one
  g_bound _ := by
    have hz : prop4Problem.gTilde 0 = 0 := by
      ext i; fin_cases i <;> simp [prop4Problem, prop4GradF, Real.sin_zero]
    change ‖prop4Problem.gTilde 0‖ ≤ 1
    rw [hz, norm_zero]; exact zero_le_one

private lemma prop4_boundedNoise : HasBoundedNoise prop4Constants prop4Problem where
  deltaF_bound _ := by simp [NoisyEqualityProblem.deltaF_apply, prop4Problem, prop4Constants]
  deltaC_bound _ := by simp [NoisyEqualityProblem.deltaC_apply, prop4Problem, prop4Constants]
  deltaG_bound x := by
    rw [NoisyEqualityProblem.deltaG_apply, prop4_gradient_eq]
    simp [prop4Problem, prop4Constants]
  deltaA_bound x := by
    rw [NoisyEqualityProblem.deltaA_apply, prop4_fderiv_c]
    simp [prop4Problem, prop4Constants]

private lemma prop4_f_bounds (x : E2) :
    0 ≤ prop4Problem.f x ∧ prop4Problem.f x ≤ 2 / 25 := by
  simp only [prop4Problem]
  constructor
  · linarith only [Real.cos_le_one (20 * x 1)]
  · linarith only [Real.neg_one_le_cos (20 * x 1)]

private lemma prop4_grad_bound (x : E2) : ‖gradient prop4Problem.f x‖ ≤ 4 / 5 := by
  rw [prop4_gradient_eq]
  have hsq : ‖prop4GradF x‖ = (4 / 5 : ℝ) * |Real.sin (20 * x 1)| := by
    have hs : ‖prop4GradF x‖ ^ 2 = ((4 / 5 : ℝ) * |Real.sin (20 * x 1)|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(4 / 5 : ℝ) * Real.sin (20 * x 1)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, zero_add]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs
  rw [hsq]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one (20 * x 1))

private lemma prop4_tangGammaBar :
    tangGammaBar prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2) = 1 / 2 := by
  rw [tangGammaBar_def, tangErrorLevel_def]
  simp only [prop4Constants, prop4Iterate, mul_zero, add_zero, zero_div, zero_pow
    two_ne_zero, Real.sqrt_zero, neg_zero]
  norm_num

private lemma prop4_tangDeltaHat :
    tangDeltaHat prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1
      (tangGammaBar prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)) =
      1 / 97536 := by
  rw [prop4_tangGammaBar, tangDeltaHat_def, predHredScale_def, normalStepBound_def,
    nuBar_def, feasModelLip_def, ByrdOmojokunConstants.xi_def]
  dsimp only [prop4Constants, prop4Iterate]
  norm_num

private lemma prop4_eAc2_bounds :
    1 / 2 ≤ noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ∧
      noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 3 / 5 ∧
      BddAbove ((fun x ↦ ‖(prop4Problem.ATilde x).adjoint (prop4Problem.cTilde x)‖) ''
        criticalRegionAcII prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)) := by
  have hev : feasErrorLevel prop4Constants 0 (prop4Iterate.nu 0) = 0 := by
    rw [feasErrorLevel_def]; dsimp only [prop4Constants, prop4Iterate]; norm_num
  have hnes : noiseErrorSum prop4Constants (prop4Iterate.nu 0) = 0 := by
    rw [noiseErrorSum_def]; dsimp only [prop4Constants, prop4Iterate]; norm_num
  have hgam : feasGamma prop4Constants 16 1000 0 1 0 (prop4Iterate.nu 0)
      (prop4Iterate.nu 0) (1 / 2) = 1 / 2 := by
    rw [feasGamma_def, hev, hnes]; norm_num
  have hE1 : feasRegionIBound prop4Constants 16 1000 0 1 0 (prop4Iterate.nu 0)
      (prop4Iterate.nu 0) (1 / 2) = 1 / 2 := by
    rw [feasRegionIBound_def, hev, hgam]; dsimp only [prop4Constants]; norm_num
  have hnorm_adj_c : ∀ x : E2,
      ‖(prop4Problem.ATilde x).adjoint (prop4Problem.cTilde x)‖ = |x 0| := fun x ↦ by
    have h1 : (prop4Problem.ATilde x).adjoint (prop4Problem.cTilde x) =
        x 0 • witnessInc0 unitF1 := by
      rw [show prop4Problem.ATilde x = witnessProj0 from rfl, witnessProj0_adjoint_eq]
      change witnessInc0 (witnessProj0 x) = x 0 • witnessInc0 unitF1
      apply ext_inner_left ℝ; intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [witnessInc0, witnessProj0_apply, unitF1_apply, dotProduct, Fin.sum_univ_two]
    rw [h1, norm_smul, norm_witnessInc0_unitF1, mul_one, Real.norm_eq_abs]
  have h0_mem : (0 : E2) ∈ criticalRegionAcI prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
    rw [mem_criticalRegionAcI_iff, hE1, prop4_fderiv_c]
    change ‖(prop4Problem.ATilde 0).adjoint (prop4Problem.cTilde 0)‖ ≤ 1 / 2
    rw [hnorm_adj_c 0]; simp
  have hphi_ub : ∀ r ∈ {r | ∃ x ∈ criticalRegionAcI prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2),
      ∃ nu ≥ prop4Iterate.nu 0, r = rescaledMeritPhi prop4Problem x nu}, r ≤ 29 / 50 := by
    rintro r ⟨x, hx, nu, hnu, rfl⟩
    rw [mem_criticalRegionAcI_iff, hE1, prop4_fderiv_c] at hx
    have hcx : |x 0| ≤ 1 / 2 := by
      simpa only [show prop4Problem.c x = prop4Problem.cTilde x from rfl,
        show witnessProj0 = prop4Problem.ATilde x from rfl, hnorm_adj_c x] using hx
    rw [rescaledMeritPhi_apply]
    have hnu1 : (1 : ℝ) ≤ nu := hnu
    have h2 : (1 / nu) * prop4Problem.f x ≤ 1 * (2 / 25) :=
      mul_le_mul (div_le_one_of_le₀ hnu1 (by linarith)) (prop4_f_bounds x).2
        (prop4_f_bounds x).1 zero_le_one
    have hc : ‖prop4Problem.c x‖ = |x 0| := norm_witnessProj0_apply x
    linarith only [h2, hcx, hc]
  have hphi_I : phiBarAcI prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 29 / 50 := by
    rw [phiBarAcI_def]
    exact csSup_le ⟨rescaledMeritPhi prop4Problem 0 1, 0, h0_mem, 1, le_rfl, rfl⟩ hphi_ub
  have hG_I : gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 4 / 5 := by
    rw [gradBarAcI_def]
    refine csSup_le ⟨‖gradient prop4Problem.f 0‖, 0, h0_mem, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    exact prop4_grad_bound x
  have hG_I_nn : 0 ≤ gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
    rw [gradBarAcI_def]
    exact le_csSup_of_le ⟨4 / 5, by rintro _ ⟨x, _, rfl⟩; exact prop4_grad_bound x⟩
      ⟨0, h0_mem, rfl⟩ (norm_nonneg _)
  have hexc_bd : excursionAcII prop4Constants 16 1000 0 1 0 (prop4Iterate.nu 0)
      (prop4Iterate.nu 0) (1 / 2) (gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)) ≤ 1 / 50 := by
    rw [excursionAcII_def, feasDeltaBar_def, feasStepScale_def, hgam, ByrdOmojokunConstants.xi_def]
    have hstep : (prop4Constants.tau / (prop4Constants.tau - 1)) *
        ((prop4Constants.pi1 * prop4Constants.zeta /
          ((2 / (1 - prop4Constants.pi0)) * max 1 0 *
            max ((16 + 1000) / prop4Iterate.nu 0) (max 0 (1 ^ 2)))) * (1 / 2)) =
        3 / 32512 := by
      dsimp only [prop4Constants, prop4Iterate]; norm_num
    rw [hstep]
    have hnu : prop4Iterate.nu 0 = 1 := rfl
    have hepsA : prop4Constants.epsA = 0 := rfl
    have hG1 : gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0 1 1 (1 / 2) ≤ 4 / 5 := by
      simpa only [hnu] using hG_I
    rw [hnu, hepsA]
    linarith only [hG1]
  have hE2_bd : feasRegionIIBound prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 3 / 5 := by
    rw [feasRegionIIBound_def, hnes, mul_zero, add_zero, max_eq_left (by
      rw [excursionAcII_def, hgam]
      have h1 : 0 ≤ (prop4Constants.tau / (prop4Constants.tau - 1)) *
          feasDeltaBar prop4Constants 16 1000 0 1 0 (prop4Iterate.nu 0) (1 / 2) := by
        rw [feasDeltaBar_def, feasStepScale_def, ByrdOmojokunConstants.xi_def]
        dsimp only [prop4Constants, prop4Iterate]; norm_num
      have hnu : prop4Iterate.nu 0 = 1 := rfl
      have hepsA : prop4Constants.epsA = 0 := rfl
      have hGnn1 : 0 ≤ gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0 1 1 (1 / 2) := by
        simpa only [hnu] using hG_I_nn
      have h1' : 0 ≤ (prop4Constants.tau / (prop4Constants.tau - 1)) *
          feasDeltaBar prop4Constants 16 1000 0 1 0 1 (1 / 2) := by
        simpa only [hnu] using h1
      have h2 : 0 ≤ gradBarAcI prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) / prop4Iterate.nu 0 +
          (1 + prop4Constants.epsA) +
          (16 / prop4Iterate.nu 0 + 0) * ((prop4Constants.tau / (prop4Constants.tau - 1)) *
            feasDeltaBar prop4Constants 16 1000 0 1 0 (prop4Iterate.nu 0) (1 / 2)) := by
        rw [hnu, hepsA]
        linarith only [hGnn1, h1']
      exact mul_nonneg h2 h1)]
    linarith only [hphi_I, hexc_bd]
  have hbdd_spec : ∀ r ∈ (fun x ↦ ‖(prop4Problem.ATilde x).adjoint (prop4Problem.cTilde x)‖) ''
      criticalRegionAcII prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2), r ≤ 3 / 5 := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [mem_criticalRegionAcII_iff] at hx
    obtain ⟨nu, hnu, hphi⟩ := hx
    rw [rescaledMeritPhi_apply] at hphi
    have hnu_pos : (0 : ℝ) < nu := lt_of_lt_of_le (by dsimp only [prop4Iterate]; norm_num) hnu
    have h1 : 0 ≤ (1 / nu) * prop4Problem.f x :=
      mul_nonneg (div_nonneg zero_le_one hnu_pos.le) (prop4_f_bounds x).1
    have hcx : ‖prop4Problem.c x‖ ≤ 3 / 5 := by linarith only [h1, hphi, hE2_bd]
    rw [hnorm_adj_c x, ← norm_witnessProj0_apply x]
    exact hcx
  have hbdd : BddAbove ((fun x ↦ ‖(prop4Problem.ATilde x).adjoint (prop4Problem.cTilde x)‖) ''
      criticalRegionAcII prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)) := ⟨3 / 5, hbdd_spec⟩
  have hx_half : WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∈
      criticalRegionAcII prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
    rw [mem_criticalRegionAcII_iff]
    refine ⟨1, le_rfl, ?_⟩
    rw [rescaledMeritPhi_apply]
    have hf : prop4Problem.f (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) = 0 := by
      simp [prop4Problem, Real.cos_zero]
    have hc : ‖prop4Problem.c (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])‖ = 1 / 2 := by
      rw [show prop4Problem.c (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) =
        witnessProj0 (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) from rfl, norm_witnessProj0_apply]
      change |(1 / 2 : ℝ)| = 1 / 2
      norm_num
    rw [hf, hc, mul_zero, zero_add]
    have hE2_ge : 1 / 2 ≤ feasRegionIIBound prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
      rw [feasRegionIIBound_def, hnes, mul_zero, add_zero]
      have hphi_ge : 1 / 2 ≤ phiBarAcI prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
        rw [phiBarAcI_def]
        refine le_csSup_of_le ⟨29 / 50, hphi_ub⟩
          ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, 1, le_rfl, rfl⟩ ?_
        · rw [mem_criticalRegionAcI_iff, hE1, prop4_fderiv_c]
          change ‖(prop4Problem.ATilde (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])).adjoint
            (prop4Problem.cTilde (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]))‖ ≤ 1 / 2
          rw [hnorm_adj_c]
          change |(1 / 2 : ℝ)| ≤ 1 / 2
          norm_num
        · rw [rescaledMeritPhi_apply, hf, hc, mul_zero, zero_add]
      linarith only [hphi_ge, le_max_right (excursionAcII prop4Constants 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) (gradBarAcI prop4Constants prop4Problem
        16 1000 0 1 0 (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2))) (2 * (0 : ℝ))]
    exact hE2_ge
  have h1 : 1 / 2 ≤ noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) := by
    rw [noisyAcNormSupII_def]
    refine le_csSup_of_le hbdd ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], hx_half, rfl⟩ ?_
    dsimp only; rw [hnorm_adj_c]; change (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ)|; norm_num
  have h2 : noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 3 / 5 := by
    rw [noisyAcNormSupII_def]
    exact csSup_le ⟨1 / 2, WithLp.toLp 2 ![(1 / 2 : ℝ), 0], hx_half,
      by dsimp only; rw [hnorm_adj_c]; change |(1 / 2 : ℝ)| = 1 / 2; norm_num⟩ hbdd_spec
  exact ⟨h1, h2, hbdd⟩

private lemma prop4_gradBarGZI_bounds :
    let eAc2 := noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)
    let gBar2 := gradBarAcII prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)
    let optB := optRegionIBound prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)
      eAc2 gBar2 0
    4 / 5 ≤ gradBarGZI prop4Problem (fun _ ↦ witnessInc1) optB ∧
      gradBarGZI prop4Problem (fun _ ↦ witnessInc1) optB ≤ 4 / 5 := by
  dsimp only
  set eAc2 := noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
    (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)
  set gBar2 := gradBarAcII prop4Constants prop4Problem 16 1000 0 1 0
    (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)
  set optB := optRegionIBound prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)
    eAc2 gBar2 0
  have hopt_ge : 4 / 5 ≤ optB := by
    dsimp only [optB]
    rw [optRegionIBound_def, tangErrorLevel_def, reducedGradNoiseBound_def, prop4_tangGammaBar,
      normalStepBound_def]
    have he1 : 1 / 2 ≤ eAc2 := prop4_eAc2_bounds.1
    have hnb : (2 : ℝ) / (1 * min 1 ((1 / 1 : ℝ) ^ (-2 : ℝ) / 2)) = 4 := by norm_num
    rw [hnb]
    dsimp only [prop4Constants]
    linarith only [he1]
  have hbdd_g : BddAbove ((fun x ↦ ‖gradient prop4Problem.f x‖) ''
      criticalRegionGZI prop4Problem (fun _ ↦ witnessInc1) optB) :=
    ⟨4 / 5, by rintro _ ⟨x, _, rfl⟩; exact prop4_grad_bound x⟩
  let xTest : E2 := WithLp.toLp 2 ![0, Real.pi / 40]
  have hxTest_grad : ‖gradient prop4Problem.f xTest‖ = 4 / 5 := by
    rw [prop4_gradient_eq]
    have hx1 : xTest 1 = Real.pi / 40 := rfl
    have hsin : Real.sin (20 * xTest 1) = 1 := by
      rw [hx1, show 20 * (Real.pi / 40) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hsq : ‖prop4GradF xTest‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(4 / 5 : ℝ) * Real.sin (20 * xTest 1)‖ ^ 2 = _
      rw [hsin, mul_one, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hxTest_mem : xTest ∈ criticalRegionGZI prop4Problem (fun _ ↦ witnessInc1) optB := by
    rw [mem_criticalRegionGZI_iff]
    have hadj : ‖(witnessInc1).adjoint‖ ≤ 1 := by
      rw [(ContinuousLinearMap.adjoint : (F1 →L[ℝ] E2) ≃ₗᵢ⋆[ℝ] (E2 →L[ℝ] F1)).norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
        rw [one_mul, norm_witnessInc1_apply d]
    have hle := ((witnessInc1).adjoint.le_opNorm (gradient prop4Problem.f xTest)).trans
      (mul_le_mul hadj hxTest_grad.le (norm_nonneg _) zero_le_one)
    linarith only [hle, hopt_ge]
  constructor
  · rw [gradBarGZI_def]
    exact le_csSup_of_le hbdd_g ⟨xTest, hxTest_mem, rfl⟩ hxTest_grad.ge
  · rw [gradBarGZI_def]
    exact csSup_le ⟨4 / 5, xTest, hxTest_mem, hxTest_grad⟩ (fun r hr ↦ by
      obtain ⟨x, _, rfl⟩ := hr; exact prop4_grad_bound x)

end Prop4Setup

/-- **Formalization Note 10 (`README.md#formalization-notes` §10, `Noisy_BO.tex` Proposition 4,
L1951 & L2079)**: Using `(1 - τ) < 0` in the denominator of `P_{gZ}^{II}` makes the paper's
excursion term strictly negative even under a full `2D → 1D` run satisfying Assumptions 1–5
(`ν_{-1} ≤ ν̄`, `ε_f = ε_c = 0`), causing `E_{gZ}^{II}` to omit genuine positive merit excursions
`φ(x₀ + d, ν_0) - φ(x₀, ν_0) > 0` for steps `‖d‖ ≤ (τ/(τ-1)) Δ̂(γ̄)`. -/
theorem counterexample_prop4_one_sub_tau_neg :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 2)))
      (Z ZTilde : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 16 0 ∧
      HasBoundedIterates P it 1 1000 0 0 ∧
      HasBoundedGradIterates P it 1 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      HasNullSpaceBasisBound P Z ZTilde 0 ∧
      C.nuInit ≤ nuBar C 1000 0 1 1 1 ∧
      let eAc2 := noisyAcNormSupII C P 16 1000 0 1 0 (it.nu 0) (it.nu 0) (1 / 2)
      let gBar2 := gradBarAcII C P 16 1000 0 1 0 (it.nu 0) (it.nu 0) (1 / 2)
      let optB := optRegionIBound C 16 1000 0 0 1 (it.nu 0) 1 1 (1 / 2) eAc2 gBar2 0
      let nb := nuBar C 1000 0 1 1 1
      let gbar := tangGammaBar C 16 1000 0 0 1 (it.nu 0) 1 1 (1 / 2)
      let paperNegStep := (C.tau * predHredScale C 1000 0 1 (it.nu 0) 1 1 * (1 - C.zeta) /
        ((1 - C.tau) * C.xi * feasModelLip 16 1000 0 nb)) * gbar
      let paperPGZII := (gradBarGZI P Z optB + it.nu 0 * eAc2 + paperNegStep) * paperNegStep
      paperNegStep < 0 ∧
      paperPGZII < 0 ∧
      max paperPGZII (2 * optErrorBar C nb) = 0 ∧
      ∃ d : EuclideanSpace ℝ (Fin 2),
        ‖d‖ ≤ (C.tau / (C.tau - 1)) *
          tangDeltaHat C 16 1000 0 0 1 (it.nu 0) 1 1 gbar ∧
        paperPGZII < meritPhi P (it.x 0 + d) (it.nu 0) - meritPhi P (it.x 0) (it.nu 0) ∧
        max paperPGZII (2 * optErrorBar C nb) + 2 * optErrorBar C nb <
          meritPhi P (it.x 0 + d) (it.nu 0) - meritPhi P (it.x 0) (it.nu 0) := by
  have hInit : prop4Constants.nuInit ≤ nuBar prop4Constants 1000 0 1 1 1 := by
    rw [nuBar_def, normalStepBound_def]; dsimp only [prop4Constants]; norm_num
  have hneg_step : (prop4Constants.tau * predHredScale prop4Constants 1000 0 1
      (prop4Iterate.nu 0) 1 1 * (1 - prop4Constants.zeta) /
      ((1 - prop4Constants.tau) * prop4Constants.xi *
        feasModelLip 16 1000 0 (nuBar prop4Constants 1000 0 1 1 1))) *
      tangGammaBar prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2) =
      -(1 / 48768) := by
    rw [prop4_tangGammaBar, predHredScale_def, normalStepBound_def, nuBar_def, feasModelLip_def,
      ByrdOmojokunConstants.xi_def]
    dsimp only [prop4Constants, prop4Iterate]; norm_num
  have hebar0 : optErrorBar prop4Constants (nuBar prop4Constants 1000 0 1 1 1) = 0 := by
    rw [optErrorBar_def]; dsimp only [prop4Constants]; ring
  have hgBar_ge := prop4_gradBarGZI_bounds.1
  have heAc2_ge := prop4_eAc2_bounds.1
  have hnu0 : prop4Iterate.nu 0 = 1 := rfl
  have hpaper_neg : (gradBarGZI prop4Problem (fun _ ↦ witnessInc1)
      (optRegionIBound prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)
        (noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2))
        (gradBarAcII prop4Constants prop4Problem 16 1000 0 1 0
          (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2)) 0) +
      prop4Iterate.nu 0 * noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
        (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) +
      (-(1 / 48768 : ℝ))) * (-(1 / 48768 : ℝ)) < 0 := by
    nlinarith only [hgBar_ge, heAc2_ge, hnu0]
  let d : E2 := WithLp.toLp 2 ![0, (1 / 48768 : ℝ)]
  have hd_norm : ‖d‖ = 1 / 48768 := by
    have hs : ‖d‖ ^ 2 = (1 / 48768 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(1 / 48768 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_of_nonneg (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs
  have hd_le : ‖d‖ ≤ (prop4Constants.tau / (prop4Constants.tau - 1)) *
      tangDeltaHat prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1
        (tangGammaBar prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)) := by
    rw [hd_norm, prop4_tangDeltaHat]; dsimp only [prop4Constants]; norm_num
  have hmerit_pos : 0 < meritPhi prop4Problem (prop4Iterate.x 0 + d) (prop4Iterate.nu 0) -
      meritPhi prop4Problem (prop4Iterate.x 0) (prop4Iterate.nu 0) := by
    have hx0 : prop4Iterate.x 0 = 0 := rfl
    have hc0 : prop4Problem.c 0 = 0 := by ext i; fin_cases i; simp [prop4Problem]
    have hcd : prop4Problem.c d = 0 := by
      ext i; fin_cases i; simp [prop4Problem, witnessProj0_apply, d]
    have hf0 : prop4Problem.f 0 = 0 := by simp [prop4Problem, Real.cos_zero]
    rw [hx0, zero_add, meritPhi_apply, meritPhi_apply, hc0, hcd, hf0, norm_zero, mul_zero,
      add_zero, add_zero, sub_zero]
    have hfd : prop4Problem.f d = (1 / 25 : ℝ) * (1 - Real.cos (20 * (1 / 48768 : ℝ))) := rfl
    rw [hfd]
    have h1 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have h2 : 20 * (1 / 48768 : ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨by norm_num, by linarith [Real.two_le_pi]⟩
    have hcos_lt : Real.cos (20 * (1 / 48768 : ℝ)) < 1 := by
      simpa only [Real.cos_zero] using Real.strictAntiOn_cos h1 h2 (by norm_num)
    linarith only [hcos_lt]
  refine ⟨prop4Constants, prop4Problem, prop4Iterate, fun _ ↦ witnessInc1,
    fun _ ↦ witnessInc1, prop4_isRun, prop4_smooth, prop4_boundedIterates,
    prop4_boundedGradIterates, prop4_boundedNoise,
    witnessProj0_fullRank prop4Problem prop4Iterate (fun _ ↦ rfl),
    witnessProj0_nullSpace prop4Problem prop4_fderiv_c (fun _ ↦ rfl), hInit, ?_, ?_, ?_,
    d, hd_le, ?_, ?_⟩
  · rw [hneg_step]; norm_num
  · rw [hneg_step]; exact hpaper_neg
  · rw [hneg_step, hebar0, mul_zero]; exact max_eq_right hpaper_neg.le
  · rw [hneg_step]; exact hpaper_neg.trans hmerit_pos
  · rw [hneg_step, hebar0, mul_zero, max_eq_right hpaper_neg.le, add_zero]
    exact hmerit_pos

/-- **Formalization Note 10 (`README.md#formalization-notes` §10, `Noisy_BO.tex` Proposition 4,
L2078–2079)**: Dropping `(L_f + ν_{k''} L_c)` at L2079 strictly underestimates both the quadratic
step term `(L_f + ν_{k''} L_c) s^2` and the repaired excursion penalty `excursionGZII` whenever
`L_f + ν_{k''} L_c > 1`, as well as the actual merit increase `φ(x₀ + d, ν_0) - φ(x₀, ν_0)` along
a displacement `‖d‖ ≤ s` from `(0, 0)` where `∇ f(x₀) = 0` and `c(x₀) = 0`. -/
theorem counterexample_prop4_missing_Lf_Lc :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 2)))
      (Z ZTilde : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 16 0 ∧
      HasBoundedIterates P it 1 1000 0 0 ∧
      HasBoundedGradIterates P it 1 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it 1 1 ∧
      HasNullSpaceBasisBound P Z ZTilde 0 ∧
      C.nuInit ≤ nuBar C 1000 0 1 1 1 ∧
      let eAc2 := noisyAcNormSupII C P 16 1000 0 1 0 (it.nu 0) (it.nu 0) (1 / 2)
      let gBar2 := gradBarAcII C P 16 1000 0 1 0 (it.nu 0) (it.nu 0) (1 / 2)
      let optB := optRegionIBound C 16 1000 0 0 1 (it.nu 0) 1 1 (1 / 2) eAc2 gBar2 0
      let step := (C.tau / (C.tau - 1)) * tangDeltaHat C 16 1000 0 0 1 (it.nu 0) 1 1
        (tangGammaBar C 16 1000 0 0 1 (it.nu 0) 1 1 (1 / 2))
      let gBar := gradBarGZI P Z optB
      (gBar + it.nu 0 * eAc2 + 1 * step) * step <
        (gBar + it.nu 0 * eAc2 + (16 + it.nu 0 * 0) * step) * step ∧
      (gBar + it.nu 0 * eAc2 + 1 * step) * step <
        excursionGZII C 16 1000 0 1 0 1 (it.nu 0) 1 1 (1 / 2) (it.nu 0) gBar ∧
      ∃ d : EuclideanSpace ℝ (Fin 2), ‖d‖ ≤ step ∧
        1 * step ^ 2 < meritPhi P (it.x 0 + d) (it.nu 0) - meritPhi P (it.x 0) (it.nu 0) := by
  have hInit : prop4Constants.nuInit ≤ nuBar prop4Constants 1000 0 1 1 1 := by
    rw [nuBar_def, normalStepBound_def]; dsimp only [prop4Constants]; norm_num
  have hstep : (prop4Constants.tau / (prop4Constants.tau - 1)) *
      tangDeltaHat prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1
        (tangGammaBar prop4Constants 16 1000 0 0 1 (prop4Iterate.nu 0) 1 1 (1 / 2)) =
      1 / 48768 := by
    rw [prop4_tangDeltaHat]; dsimp only [prop4Constants]; norm_num
  have heAc2_le : noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0
      (prop4Iterate.nu 0) (prop4Iterate.nu 0) (1 / 2) ≤ 3 / 5 := prop4_eAc2_bounds.2.1
  have hnu0 : prop4Iterate.nu 0 = 1 := rfl
  have hepsA0 : prop4Constants.epsA = 0 := rfl
  let d : E2 := WithLp.toLp 2 ![0, (1 / 48768 : ℝ)]
  have hd_norm : ‖d‖ = 1 / 48768 := by
    have hs : ‖d‖ ^ 2 = (1 / 48768 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖(0 : ℝ)‖ ^ 2 + ‖(1 / 48768 : ℝ)‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_of_nonneg (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hs
  have hmerit_quad : 1 * (1 / 48768 : ℝ) ^ 2 <
      meritPhi prop4Problem (prop4Iterate.x 0 + d) (prop4Iterate.nu 0) -
        meritPhi prop4Problem (prop4Iterate.x 0) (prop4Iterate.nu 0) := by
    have hx0 : prop4Iterate.x 0 = 0 := rfl
    have hc0 : prop4Problem.c 0 = 0 := by ext i; fin_cases i; simp [prop4Problem]
    have hcd : prop4Problem.c d = 0 := by
      ext i; fin_cases i; simp [prop4Problem, witnessProj0_apply, d]
    have hf0 : prop4Problem.f 0 = 0 := by simp [prop4Problem, Real.cos_zero]
    rw [hx0, zero_add, meritPhi_apply, meritPhi_apply, hc0, hcd, hf0, norm_zero, mul_zero,
      add_zero, add_zero, sub_zero]
    have hfd : prop4Problem.f d = (1 / 25 : ℝ) * (1 - Real.cos (2 * (10 * (1 / 48768 : ℝ)))) := by
      change (1 / 25 : ℝ) * (1 - Real.cos (20 * (1 / 48768 : ℝ))) = _
      ring_nf
    have hsin_sq : 1 - Real.cos (2 * (10 * (1 / 48768 : ℝ))) =
        2 * Real.sin (10 * (1 / 48768 : ℝ)) ^ 2 := by
      rw [Real.cos_two_mul']
      linarith only [Real.sin_sq_add_cos_sq (10 * (1 / 48768 : ℝ))]
    rw [hfd, hsin_sq]
    have hu_lt : 10 * (1 / 48768 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    have hsin_lb := Real.mul_lt_sin (by norm_num) hu_lt
    have hpi_lb : (1 / 2 : ℝ) * (10 * (1 / 48768 : ℝ)) <
        2 / Real.pi * (10 * (1 / 48768 : ℝ)) := by
      have hdiv : (1 / 2 : ℝ) < 2 / Real.pi := by
        rw [div_lt_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
      exact mul_lt_mul_of_pos_right hdiv (by norm_num)
    have hsin_gt : (1 / 2 : ℝ) * (10 * (1 / 48768 : ℝ)) < Real.sin (10 * (1 / 48768 : ℝ)) :=
      hpi_lb.trans hsin_lb
    have hsq_gt : ((1 / 2 : ℝ) * (10 * (1 / 48768 : ℝ))) ^ 2 <
        Real.sin (10 * (1 / 48768 : ℝ)) ^ 2 := by
      nlinarith [hsin_gt]
    linarith only [hsq_gt]
  refine ⟨prop4Constants, prop4Problem, prop4Iterate, fun _ ↦ witnessInc1,
    fun _ ↦ witnessInc1, prop4_isRun, prop4_smooth, prop4_boundedIterates,
    prop4_boundedGradIterates, prop4_boundedNoise,
    witnessProj0_fullRank prop4Problem prop4Iterate (fun _ ↦ rfl),
    witnessProj0_nullSpace prop4Problem prop4_fderiv_c (fun _ ↦ rfl), hInit, ?_, ?_,
    d, (hd_norm.trans hstep.symm).le, ?_⟩
  · rw [hstep, hnu0]; norm_num
  · rw [excursionGZII_def, hstep, hnu0, hepsA0]
    have heAc2' : noisyAcNormSupII prop4Constants prop4Problem 16 1000 0 1 0 1 1 (1 / 2) ≤
        3 / 5 := by
      simpa only [hnu0] using heAc2_le
    nlinarith only [heAc2']
  · rw [hstep]; exact hmerit_quad

end OptimalityErrata

end Papers.arxiv_2411_02665
