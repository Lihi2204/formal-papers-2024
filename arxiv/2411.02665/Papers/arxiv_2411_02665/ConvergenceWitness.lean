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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Intended-Domain Non-Vacuity Witness (`Fin 2 → Fin 1`)

Constructs a concrete, non-degenerate `2D → 1D` equality-constrained optimization instance
(`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)`) for `arXiv:2411.02665v1`
(`Noisy_BO.tex`), with nonlinear objective and constraint, bounded nonzero
evaluation/gradient/Jacobian noise, symmetric Hessian approximation `W̃_k = I ≠ 0`, full-rank
Jacobian, bounded iterate gradients (`HasBoundedGradIterates`), orthonormal null-space bases, and
an accepted nonzero step `x₀ = (0, 1/2) ↦ x₁ = (0, 0)` that jointly inhabits every hypothesis of
Theorem 2 (`final_convergence_theorem` and `final_convergence_theorem_of_nonneg`).

## Main declarations

- **Intended-domain witness**: `exists_intendedDomain_convergence_witness`.
-/

public section

open Filter InnerProductSpace Module

namespace Papers.arxiv_2411_02665

section NonVacuityWitness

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

private lemma norm_witnessInc0_unitF1 : ‖witnessInc0 unitF1‖ = 1 := by
  have hsq : ‖witnessInc0 unitF1‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessInc0, unitF1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private noncomputable def witnessConstants : ByrdOmojokunConstants where
  pi1 := 1 / 2
  pi0 := 1 / 4
  zeta := 1 / 2
  tau := 2
  nuInit := 1
  delta0 := 2
  epsF := 1 / 4
  epsC := 1 / 4
  epsG := 1 / 2
  epsA := 1 / 2
  pi1_pos := by norm_num
  pi1_lt_one := by norm_num
  pi0_pos := by norm_num
  pi0_lt_one := by norm_num
  zeta_pos := by norm_num
  zeta_lt_one := by norm_num
  tau_gt_one := by norm_num
  nuInit_pos := by norm_num
  delta0_pos := by norm_num
  epsF_nonneg := by norm_num
  epsC_nonneg := by norm_num
  epsG_nonneg := by norm_num
  epsA_nonneg := by norm_num

private noncomputable def witnessX0 : E2 := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]

private lemma witnessX0_zero : witnessX0 0 = 0 := rfl

private lemma witnessX0_one : witnessX0 1 = 1 / 2 := rfl

private lemma witnessX0_ne_zero : witnessX0 ≠ 0 := fun h0 ↦ by
  have := congr_arg (fun z : E2 ↦ z 1) h0
  simp [witnessX0] at this

private noncomputable def witnessGradF (x : E2) : E2 :=
  WithLp.toLp 2 ![Real.sin (x 0), Real.sin (x 1)]

private noncomputable def witnessProblem : NoisyEqualityProblem E2 F1 where
  f x := (1 - Real.cos (x 0)) + (1 - Real.cos (x 1))
  c x := (Real.arctan (x 0)) • unitF1
  fTilde x := (1 - Real.cos (x 0)) + (1 - Real.cos (x 1)) + (1 / 4 : ℝ) * Real.sin (x 0)
  cTilde x := (Real.arctan (x 0) + (1 / 4 : ℝ) * Real.sin (x 0)) • unitF1
  gTilde x := if x = witnessX0 then WithLp.toLp 2 ![0, (1 / 2 : ℝ)] else witnessGradF x
  ATilde _ := (1 / 2 : ℝ) • witnessProj0

private lemma witness_hasGradientAt (x : E2) :
    HasGradientAt witnessProblem.f (witnessGradF x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hcos0 := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hp0
  have hcos1 := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hp1
  have hf := ((hasFDerivAt_const (1 : ℝ) x).sub hcos0).add
    ((hasFDerivAt_const (1 : ℝ) x).sub hcos1)
  have heq :
      ((0 - (-Real.sin (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ)) +
        (0 - (-Real.sin (x 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ))) =
      (InnerProductSpace.toDual ℝ E2 (witnessGradF x) : E2 →L[ℝ] ℝ) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [witnessGradF, dotProduct, Fin.sum_univ_two, sub_neg_eq_add]
    ring
  exact heq ▸ hf

private lemma witness_gradient_eq (x : E2) : gradient witnessProblem.f x = witnessGradF x :=
  (witness_hasGradientAt x).gradient

private lemma witness_c_hasFDerivAt (x : E2) :
    HasFDerivAt witnessProblem.c (((1 + x 0 ^ 2)⁻¹ : ℝ) • witnessProj0) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have harc := (Real.hasDerivAt_arctan (x 0)).comp_hasFDerivAt x hp0
  have hsm := harc.smul_const unitF1
  have hc_eq : (fun y : E2 ↦ (Real.arctan ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) y •
      unitF1) = witnessProblem.c := funext fun _ ↦ rfl
  have hd_eq : ((1 / (1 + x 0 ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
      E2 →L[ℝ] ℝ)).smulRight unitF1 = ((1 + x 0 ^ 2)⁻¹ : ℝ) • witnessProj0 := by
    ext v i; fin_cases i
    simp [witnessProj0_apply, unitF1_apply]
  exact hc_eq ▸ hd_eq ▸ hsm

private lemma witness_fderiv_c (x : E2) :
    fderiv ℝ witnessProblem.c x = ((1 + x 0 ^ 2)⁻¹ : ℝ) • witnessProj0 :=
  (witness_c_hasFDerivAt x).fderiv

private lemma witness_smooth : HasSmoothProblem witnessProblem 1 1 where
  Lf_nonneg := zero_le_one
  Lc_nonneg := zero_le_one
  f_diff x := (witness_hasGradientAt x).differentiableAt
  c_diff x := (witness_c_hasFDerivAt x).differentiableAt
  grad_lip x y := by
    rw [witness_gradient_eq, witness_gradient_eq, one_mul]
    have hs0 := Real.abs_sin_sub_sin_le (x 0) (y 0)
    have hs1 := Real.abs_sin_sub_sin_le (x 1) (y 1)
    have hsq : ‖witnessGradF x - witnessGradF y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, witnessGradF, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have h0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 :=
        sq_le_sq.mpr (by simpa only [Real.norm_eq_abs] using hs0)
      have h1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 :=
        sq_le_sq.mpr (by simpa only [Real.norm_eq_abs] using hs1)
      exact add_le_add h0 h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  jac_lip x y := by
    rw [witness_fderiv_c, witness_fderiv_c, one_mul, ← sub_smul]
    let phi : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    have hphi_deriv : ∀ t : ℝ, HasDerivAt phi (-((2 * t) / (1 + t ^ 2) ^ 2)) t := fun t ↦ by
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hd := (((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).inv hden
      have hfn : (fun s : ℝ ↦ (1 + (id ^ 2) s)⁻¹) = phi := funext fun _ ↦ rfl
      have hval : -(↑2 * id t ^ (2 - 1) * 1) / (1 + (id ^ 2) t) ^ 2 =
          -((2 * t) / (1 + t ^ 2) ^ 2) := by simp; ring
      exact hfn ▸ hval ▸ hd
    have hphi_bd : ∀ t : ℝ, ‖deriv phi t‖ ≤ 1 := fun t ↦ by
      rw [(hphi_deriv t).deriv, norm_neg, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
      refine (div_le_one (by positivity)).mpr ?_
      have hsq1 : (1 - |t|) ^ 2 ≥ 0 := sq_nonneg _
      have h2t : |2 * t| ≤ 1 + t ^ 2 := by
        rw [abs_mul, abs_two, ← sq_abs t]; nlinarith [hsq1]
      have h1t : 1 ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
      nlinarith [h2t, h1t]
    have hlip : |phi (x 0) - phi (y 0)| ≤ 1 * |x 0 - y 0| :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hphi_deriv t).differentiableAt)
        (fun t _ ↦ hphi_bd t) (Set.mem_univ _) (Set.mem_univ _)
    calc ‖(phi (x 0) - phi (y 0)) • witnessProj0‖
        = |phi (x 0) - phi (y 0)| * ‖witnessProj0‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |x 0 - y 0| * 1 := mul_le_mul (by simpa only [one_mul] using hlip)
          norm_witnessProj0_le_one (norm_nonneg _) (abs_nonneg _)
      _ ≤ ‖x - y‖ := by
          rw [mul_one]; simpa only [PiLp.sub_apply] using norm_e2_coord_le (x - y) 0

private lemma witness_boundedNoise : HasBoundedNoise witnessConstants witnessProblem where
  deltaF_bound x := by
    rw [NoisyEqualityProblem.deltaF_apply]
    simp only [witnessProblem, add_sub_cancel_left, witnessConstants]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := Real.abs_sin_le_one (x 0)
    linarith only [h1]
  deltaC_bound x := by
    rw [NoisyEqualityProblem.deltaC_apply]
    simp only [witnessProblem, ← sub_smul, add_sub_cancel_left, norm_smul, norm_unitF1, mul_one,
      Real.norm_eq_abs, witnessConstants]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := Real.abs_sin_le_one (x 0)
    linarith only [h1]
  deltaG_bound x := by
    rw [NoisyEqualityProblem.deltaG_apply, witness_gradient_eq]
    simp only [witnessProblem, witnessConstants]
    split_ifs with h
    · subst h
      have hsin_nn : 0 ≤ Real.sin (1 / 2 : ℝ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi])
      have hsin_le : Real.sin (1 / 2 : ℝ) ≤ 1 / 2 := Real.sin_le (by norm_num)
      have hsq : ‖WithLp.toLp 2 ![0, (1 / 2 : ℝ)] - witnessGradF witnessX0‖ =
          |1 / 2 - Real.sin (1 / 2 : ℝ)| := by
        have hs : ‖WithLp.toLp 2 ![0, (1 / 2 : ℝ)] - witnessGradF witnessX0‖ ^ 2 =
            |1 / 2 - Real.sin (1 / 2 : ℝ)| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, witnessGradF, witnessX0, Real.sin_zero, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hs
      rw [hsq, abs_of_nonneg (sub_nonneg.mpr hsin_le)]
      linarith only [hsin_nn]
    · simp
  deltaA_bound x := by
    rw [NoisyEqualityProblem.deltaA_apply, witness_fderiv_c]
    simp only [witnessProblem, ← sub_smul, witnessConstants]
    have hpos : 0 < (1 + x 0 ^ 2)⁻¹ := by positivity
    have hle1 : (1 + x 0 ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have habs : |1 / 2 - (1 + x 0 ^ 2)⁻¹| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul habs norm_witnessProj0_le_one (norm_nonneg _) (by norm_num)
    linarith only [hmul]

private noncomputable def witnessIterate : ByrdOmojokunIterate E2 where
  x k := if k = 0 then witnessX0 else 0
  W _ := ContinuousLinearMap.id ℝ E2
  v _ := 0
  p k := if k = 0 then WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] else 0
  nu _ := 1
  delta k := 2 ^ (k + 1)

private lemma witness_cTilde_iterate (k : ℕ) :
    witnessProblem.cTilde (witnessIterate.x k) = 0 := by
  simp only [witnessIterate, witnessProblem]
  split_ifs <;> simp [witnessX0, Real.arctan_zero, Real.sin_zero]

private lemma witness_isRun :
    IsByrdOmojokunRun witnessConstants witnessProblem witnessIterate where
  delta_init := by simp [witnessIterate, witnessConstants]
  W_symm _ _ _ := rfl
  v_norm k := by
    simp only [witnessIterate, witnessConstants, norm_zero]
    positivity
  v_mem_range_adjoint _ := Submodule.zero_mem _
  v_opt k v _ := by
    rw [witness_cTilde_iterate, show witnessIterate.v k = 0 from rfl, map_zero, zero_add,
      norm_zero]
    exact norm_nonneg _
  p_eq_lin k := by
    simp only [witnessIterate, witnessProblem]
    split_ifs <;> (ext i; fin_cases i; simp [witnessProj0_apply])
  p_norm k := by
    simp only [witnessIterate]
    split_ifs with hk
    · have hsq : ‖(WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hp : ‖(WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)‖ = 1 / 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      rw [hp, hk]; norm_num
    · rw [norm_zero]; positivity
  p_opt k p hp _ := by
    simp only [witnessIterate, witnessProblem] at hp ⊢
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, smul_apply, ContinuousLinearMap.coe_id', id_eq] at hp ⊢
      have hp0 : p 0 = 0 := by
        have h0 := congr_arg (fun y : F1 ↦ y 0) hp
        simpa [witnessProj0_apply] using h0
      have hin1 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
          (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) = -(1 / 4 : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]; norm_num
      have hin2 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
          (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2) = 1 / 4 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]; norm_num
      have hinp : inner ℝ p (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) = (1 / 2 : ℝ) * p 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, hp0]
      have hinpp : inner ℝ p p = p 1 ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, hp0]; ring
      rw [hin1, hin2, hinp, hinpp]
      nlinarith [sq_nonneg (p 1 + 1 / 2)]
    · have hz : witnessGradF 0 = 0 := by
        ext i; fin_cases i <;> simp [witnessGradF]
      simp only [hk, ↓reduceIte, witnessX0_ne_zero.symm, ContinuousLinearMap.coe_id', id_eq, hz,
        inner_zero_right, mul_zero, add_zero, zero_add]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (real_inner_self_nonneg (x := p))
  nu_update k := by
    refine ⟨0, ?_, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · cases k <;> simp [witnessIterate, witnessConstants]
    · have hvp : vpred witnessProblem (witnessIterate.x k) (witnessIterate.p k) = 0 := by
        rw [vpred_apply, witness_cTilde_iterate]
        have hpA : witnessProblem.ATilde (witnessIterate.x k) (witnessIterate.p k) = 0 := by
          simp only [witnessIterate, witnessProblem]
          split_ifs <;> (ext i; fin_cases i; simp [witnessProj0_apply])
        rw [hpA, zero_add, norm_zero, sub_zero]
      rw [hvp, mul_zero, predRed_eq_vpred_sub, hvp, mul_zero, add_zero]
      by_cases hk : k = 0
      · subst hk
        simp only [witnessIterate, ↓reduceIte, witnessProblem, ContinuousLinearMap.coe_id', id_eq]
        have hin1 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
            (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) = -(1 / 4 : ℝ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        have hin2 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
            (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2) = 1 / 4 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        rw [hin1, hin2]; norm_num
      · simp [witnessIterate, hk]
  step_update k := by
    left
    have hxi : witnessConstants.xi = 8 / 3 := by
      rw [ByrdOmojokunConstants.xi_def]; simp [witnessConstants]; norm_num
    have hnu : witnessIterate.nu k = 1 := rfl
    have h_step : witnessIterate.x (k + 1) = witnessIterate.x k + witnessIterate.p k := by
      by_cases hk : k = 0
      · subst hk; simp only [witnessIterate, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte]
        ext i; fin_cases i <;> simp [witnessX0]
      · simp [witnessIterate, hk]
    have h_del : witnessIterate.delta (k + 1) = witnessConstants.tau * witnessIterate.delta k := by
      simp only [witnessIterate, witnessConstants]; ring
    refine ⟨?_, h_step, h_del⟩
    rw [relaxedRatio_apply, ared_apply, predRed_eq_vpred_sub, hnu, hxi]
    have hvp : vpred witnessProblem (witnessIterate.x k) (witnessIterate.p k) = 0 := by
      rw [vpred_apply, witness_cTilde_iterate]
      have hpA : witnessProblem.ATilde (witnessIterate.x k) (witnessIterate.p k) = 0 := by
        simp only [witnessIterate, witnessProblem]
        split_ifs <;> (ext i; fin_cases i; simp [witnessProj0_apply])
      rw [hpA, zero_add, norm_zero, sub_zero]
    rw [hvp, mul_zero, add_zero]
    have hpi0 : witnessConstants.pi0 = 1 / 4 := rfl
    have hepsF : witnessConstants.epsF = 1 / 4 := rfl
    have hepsC : witnessConstants.epsC = 1 / 4 := rfl
    rw [hpi0, hepsF, hepsC]
    by_cases hk : k = 0
    · subst hk
      have hared_nn : 0 ≤ noisyMeritPhi witnessProblem (witnessIterate.x 0) 1 -
          noisyMeritPhi witnessProblem (witnessIterate.x 0 + witnessIterate.p 0) 1 := by
        have hx0p0 : witnessIterate.x 0 + witnessIterate.p 0 = 0 := by
          ext i; fin_cases i <;> simp [witnessIterate, witnessX0]
        rw [hx0p0, noisyMeritPhi_apply, noisyMeritPhi_apply, witness_cTilde_iterate]
        have hct0 : witnessProblem.cTilde 0 = 0 := by
          simp [witnessProblem, Real.arctan_zero, Real.sin_zero]
        rw [hct0, norm_zero, mul_zero, add_zero, add_zero]
        have hfT0 : witnessProblem.fTilde (witnessIterate.x 0) = 1 - Real.cos (1 / 2) := by
          change (1 - Real.cos (witnessX0 0)) + (1 - Real.cos (witnessX0 1)) +
              (1 / 4 : ℝ) * Real.sin (witnessX0 0) = _
          rw [witnessX0_zero, witnessX0_one, Real.cos_zero, Real.sin_zero]
          ring
        have hfT1 : witnessProblem.fTilde 0 = 0 := by
          simp [witnessProblem, Real.cos_zero, Real.sin_zero]
        rw [hfT0, hfT1, sub_zero]
        linarith only [Real.cos_le_one (1 / 2 : ℝ)]
      have hpred_eq : -inner ℝ (witnessIterate.p 0) (witnessProblem.gTilde (witnessIterate.x 0)) -
          (1 / 2 : ℝ) * inner ℝ (witnessIterate.p 0) (witnessIterate.W 0 (witnessIterate.p 0)) =
          1 / 8 := by
        have hx0 : witnessIterate.x 0 = witnessX0 := rfl
        have hp0 : witnessIterate.p 0 = WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] := rfl
        have hW0 : witnessIterate.W 0 = ContinuousLinearMap.id ℝ E2 := rfl
        have hg0 : witnessProblem.gTilde witnessX0 = WithLp.toLp 2 ![0, (1 / 2 : ℝ)] := by
          simp [witnessProblem]
        rw [hx0, hp0, hW0, hg0, ContinuousLinearMap.coe_id', id_eq]
        have hin1 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
            (WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2) = -(1 / 4 : ℝ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        have hin2 : inner ℝ (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2)
            (WithLp.toLp 2 ![0, -(1 / 2 : ℝ)] : E2) = 1 / 4 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two]; norm_num
        rw [hin1, hin2]; norm_num
      rw [hpred_eq, lt_div_iff₀ (by norm_num)]
      linarith only [hared_nn]
    · have hp0 : witnessIterate.p k = 0 := by simp [witnessIterate, hk]
      have hx_eq : witnessIterate.x k = 0 := by simp [witnessIterate, hk]
      simp only [hp0, hx_eq, add_zero, sub_self, inner_zero_left, neg_zero, map_zero,
        inner_zero_right, mul_zero]
      norm_num

private lemma witness_boundedIterates :
    HasBoundedIterates witnessProblem witnessIterate (1 / 2) 1 2 0 where
  MA_nonneg := by norm_num
  MW_nonneg := zero_le_one
  Mc_nonneg := by norm_num
  A_bound _ := by
    simp only [witnessProblem, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [norm_witnessProj0_le_one]
  W_bound _ := ContinuousLinearMap.norm_id_le
  c_bound k := by rw [witness_cTilde_iterate, norm_zero]; norm_num
  f_bddBelow k := by
    by_cases hk : k = 0
    · subst hk
      simp only [witnessIterate, ↓reduceIte, witnessProblem, witnessX0,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, sub_self, Real.sin_zero,
        mul_zero, add_zero, zero_add]
      linarith only [Real.cos_le_one (1 / 2 : ℝ)]
    · simp [witnessIterate, hk, witnessProblem]

private lemma witness_boundedGradIterates :
    HasBoundedGradIterates witnessProblem witnessIterate 1 where
  Mg_nonneg := zero_le_one
  g_bound k := by
    by_cases hk : k = 0
    · subst hk
      simp only [witnessIterate, ↓reduceIte, witnessProblem]
      have hsq : ‖(WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hn : ‖(WithLp.toLp 2 ![0, (1 / 2 : ℝ)] : E2)‖ = 1 / 2 :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      rw [hn]; norm_num
    · have hz : witnessGradF 0 = 0 := by
        ext i; fin_cases i <;> simp [witnessGradF, Real.sin_zero]
      simp [witnessIterate, hk, witnessProblem, witnessX0_ne_zero.symm, hz]

private lemma witness_fullRank :
    HasFullRankJacobian witnessProblem witnessIterate (1 / 2) (1 / 2) where
  sigmaMin_pos := by norm_num
  sigmaMin_le_sigmaMax := le_rfl
  singularValues_ge k i hi := by
    have hfin1 : Module.finrank ℝ F1 = 1 := finrank_euclideanSpace_fin
    rw [hfin1] at hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    set A : E2 →ₗ[ℝ] F1 := (witnessProblem.ATilde (witnessIterate.x k)).toLinearMap
    have hadj : (LinearMap.adjoint A).singularValues = A.singularValues :=
      LinearMap.singularValues_adjoint A
    have hsing : (LinearMap.adjoint A).singularValues =
        Finsupp.single 0 ‖LinearMap.adjoint A unitF1‖ :=
      (LinearMap.adjoint A).singularValues_eq_single_of_finrank_eq_one hfin1 norm_unitF1
    rw [← hadj, hsing, Finsupp.single_eq_same]
    have hA_eq : LinearMap.adjoint A unitF1 = (1 / 2 : ℝ) • witnessInc0 unitF1 := by
      have hadj_eq : (witnessProblem.ATilde (witnessIterate.x k)).adjoint =
          (1 / 2 : ℝ) • witnessInc0 := by
        apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro x
        rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp [witnessProblem, dotProduct, Fin.sum_univ_two, witnessProj0_apply, witnessInc0]
        ring
      have h1 : LinearMap.adjoint A =
          ((witnessProblem.ATilde (witnessIterate.x k)).adjoint : F1 →ₗ[ℝ] E2) := by
        rw [ContinuousLinearMap.adjoint_toLinearMap]
      rw [h1, hadj_eq]; rfl
    rw [hA_eq, norm_smul, norm_witnessInc0_unitF1, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_le _ := by
    simp only [witnessProblem, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [norm_witnessProj0_le_one]

private lemma witness_nullSpace :
    HasNullSpaceBasisBound witnessProblem (fun _ ↦ witnessInc1) (fun _ ↦ witnessInc1) 0 where
  epsZ_nonneg := le_rfl
  Z_isometry _ d := norm_witnessInc1_apply d
  ZTilde_isometry _ d := norm_witnessInc1_apply d
  Z_range x := by
    rw [witness_fderiv_c]
    have hpos : (1 + x 0 ^ 2)⁻¹ ≠ 0 := by positivity
    ext v; constructor
    · rintro ⟨t, rfl⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply]
      ext i; fin_cases i
      simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply] at hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simp only [smul_eq_mul, PiLp.smul_apply, witnessProj0_apply, PiLp.zero_apply,
          mul_eq_zero, hpos, false_or] at h
        exact h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  ZTilde_range _ := by
    simp only [witnessProblem]
    ext v; constructor
    · rintro ⟨t, rfl⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply]
      ext i; fin_cases i
      simp [witnessProj0_apply, witnessInc1_apply_zero]
    · intro hv
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply] at hv
      have hv0 : v 0 = 0 := by
        have h := congr_arg (fun y : F1 ↦ y 0) hv
        simp only [smul_eq_mul, PiLp.smul_apply, witnessProj0_apply, PiLp.zero_apply,
          mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
        exact h
      refine ⟨WithLp.toLp 2 ![v 1], ?_⟩
      ext i; fin_cases i
      · simp [witnessInc1_apply_zero, hv0]
      · simp [witnessInc1_apply_one]
  deltaZ_bound _ := by rw [sub_self, norm_zero]

private lemma witness_f_bounds (x : E2) : 0 ≤ witnessProblem.f x ∧ witnessProblem.f x ≤ 4 := by
  simp only [witnessProblem]
  constructor
  · linarith only [Real.cos_le_one (x 0), Real.cos_le_one (x 1)]
  · linarith only [Real.neg_one_le_cos (x 0), Real.neg_one_le_cos (x 1)]

private lemma witness_c_bound (x : E2) : ‖witnessProblem.c x‖ ≤ 2 := by
  simp only [witnessProblem, norm_smul, norm_unitF1, mul_one, Real.norm_eq_abs]
  exact (Real.abs_arctan_lt_pi_div_two (x 0)).le.trans (by linarith [Real.pi_lt_four])

private lemma witness_grad_bound (x : E2) : ‖gradient witnessProblem.f x‖ ≤ 2 := by
  rw [witness_gradient_eq]
  have hsq : ‖witnessGradF x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, witnessGradF, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith only [Real.sin_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- **Intended-Domain Joint Non-Vacuity Witness**:
There exist algorithmic constants, a genuine `2D → 1D` nonlinear equality-constrained problem
with nonzero evaluation/gradient/Jacobian noise (`E = EuclideanSpace ℝ (Fin 2)`,
`F = EuclideanSpace ℝ (Fin 1)`), an algorithm iterate sequence taking a nontrivial step
`x₀ = (0, 1/2) ↦ x₁ = (0, 0)`, and isometric null-space bases jointly satisfying all hypotheses
of `final_convergence_theorem_of_nonneg` and `final_convergence_theorem`. -/
theorem exists_intendedDomain_convergence_witness :
    ∃ (C : ByrdOmojokunConstants)
      (P : NoisyEqualityProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (it : ByrdOmojokunIterate (EuclideanSpace ℝ (Fin 2)))
      (Z ZTilde : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      IsByrdOmojokunRun C P it ∧
      HasSmoothProblem P 1 1 ∧
      HasBoundedIterates P it (1 / 2) 1 2 0 ∧
      HasBoundedGradIterates P it 1 ∧
      HasBoundedNoise C P ∧
      HasFullRankJacobian P it (1 / 2) (1 / 2) ∧
      HasNullSpaceBasisBound P Z ZTilde 0 ∧
      C.nuInit ≤ nuBar C 1 2 1 (1 / 2) (1 / 2) ∧
      it.x 1 ≠ it.x 0 ∧
      Filter.Frequently (fun k ↦ it.x k ∈ criticalRegionAcI C P 1 1 1 (1 / 2) 2
        (it.nu 0) (it.nu 0) 1) Filter.atTop ∧
      ∃ k'' k1, k'' ≤ k1 ∧ (∀ j ≥ k'', it.nu j = it.nu k'') ∧
        ∀ k ≥ k1, it.x k ∈ criticalRegionGZII P (it.nu k'')
          (optRegionIIBound C P Z 1 1 1 (1 / 2) 2 1 (it.nu 0) (1 / 2) (1 / 2) 1
            (optRegionIBound C 1 1 1 2 1 (it.nu 0) (1 / 2) (1 / 2) 1
              (noisyAcNormSupII C P 1 1 1 (1 / 2) 2 (it.nu 0) (it.nu 0) 1)
              (gradBarAcII C P 1 1 1 (1 / 2) 2 (it.nu 0) (it.nu 0) 1) 0)
            (it.nu k'')) := by
  have hInit : witnessConstants.nuInit ≤ nuBar witnessConstants 1 2 1 (1 / 2) (1 / 2) := by
    rw [nuBar_def, normalStepBound_def]
    simp only [witnessConstants]
    have hdiv : ((1 / 2 : ℝ) / (1 / 2 : ℝ)) ^ (-2 : ℝ) = 1 := by norm_num
    rw [hdiv]
    norm_num
  have hf_nn : ∀ k ≥ 0, 0 ≤ witnessProblem.f (witnessIterate.x k) :=
    fun k _ ↦ (witness_f_bounds (witnessIterate.x k)).1
  have hfT_nn : ∀ k ≥ 0, 0 ≤ witnessProblem.fTilde (witnessIterate.x k) :=
    fun k _ ↦ witness_boundedIterates.f_bddBelow k
  have hbdd_phiI : BddAbove {r | ∃ x ∈ criticalRegionAcI witnessConstants witnessProblem
      1 1 1 (1 / 2) 2 (witnessIterate.nu 0) (witnessIterate.nu 0) 1,
      ∃ nu ≥ witnessIterate.nu 0, r = rescaledMeritPhi witnessProblem x nu} := by
    refine ⟨6, ?_⟩
    rintro r ⟨x, _, nu, hnu, rfl⟩
    rw [rescaledMeritPhi_apply]
    have hnu1 : (1 : ℝ) ≤ nu := hnu
    have hf4 := (witness_f_bounds x).2
    have hf0 := (witness_f_bounds x).1
    have h1 : 1 / nu ≤ 1 := div_le_one_of_le₀ hnu1 (by linarith)
    have h2 : (1 / nu) * witnessProblem.f x ≤ 1 * 4 :=
      mul_le_mul h1 hf4 hf0 zero_le_one
    linarith only [h2, witness_c_bound x]
  have hbdd_gradI : BddAbove ((fun x ↦ ‖gradient witnessProblem.f x‖) ''
      criticalRegionAcI witnessConstants witnessProblem 1 1 1 (1 / 2) 2
        (witnessIterate.nu 0) (witnessIterate.nu 0) 1) :=
    ⟨2, by rintro _ ⟨x, _, rfl⟩; exact witness_grad_bound x⟩
  have hbdd_gradII : BddAbove ((fun x ↦ ‖gradient witnessProblem.f x‖) ''
      criticalRegionAcII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
        (witnessIterate.nu 0) (witnessIterate.nu 0) 1) :=
    ⟨2, by rintro _ ⟨x, _, rfl⟩; exact witness_grad_bound x⟩
  have hbdd_acII : BddAbove ((fun x ↦ ‖(witnessProblem.ATilde x).adjoint
      (witnessProblem.cTilde x)‖) ''
      criticalRegionAcII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
        (witnessIterate.nu 0) (witnessIterate.nu 0) 1) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    have hadj : ‖(witnessProblem.ATilde x).adjoint‖ ≤ 1 / 2 := by
      rw [(ContinuousLinearMap.adjoint : (E2 →L[ℝ] F1) ≃ₗᵢ⋆[ℝ] (F1 →L[ℝ] E2)).norm_map]
      exact witness_boundedIterates.A_bound 0
    have hcT : ‖witnessProblem.cTilde x‖ ≤ 3 := by
      simp only [witnessProblem, norm_smul, norm_unitF1, mul_one, Real.norm_eq_abs]
      have h1 := Real.abs_arctan_lt_pi_div_two (x 0)
      have h2 := Real.abs_sin_le_one (x 0)
      have htri : |Real.arctan (x 0) + (1 / 4 : ℝ) * Real.sin (x 0)| ≤
          |Real.arctan (x 0)| + |(1 / 4 : ℝ) * Real.sin (x 0)| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
      linarith only [htri, h1, h2, Real.pi_lt_four]
    have hmul : ‖(witnessProblem.ATilde x).adjoint (witnessProblem.cTilde x)‖ ≤ (1 / 2) * 3 :=
      ((witnessProblem.ATilde x).adjoint.le_opNorm _).trans
        (mul_le_mul hadj hcT (norm_nonneg _) (by norm_num))
    linarith only [hmul]
  have hbdd_phiGZI : ∀ nu, witnessIterate.nu 0 ≤ nu →
      nu ≤ nuBar witnessConstants 1 2 1 (1 / 2) (1 / 2) →
      BddAbove ((fun x ↦ meritPhi witnessProblem x nu) '' criticalRegionGZI witnessProblem
        (fun _ ↦ witnessInc1)
        (optRegionIBound witnessConstants 1 1 1 2 1 (witnessIterate.nu 0) (1 / 2) (1 / 2) 1
          (noisyAcNormSupII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
            (witnessIterate.nu 0) (witnessIterate.nu 0) 1)
          (gradBarAcII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
            (witnessIterate.nu 0) (witnessIterate.nu 0) 1) 0)) := by
    intro nu hnu0 _
    refine ⟨4 + nu * 2, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    dsimp only; rw [meritPhi_apply]
    have hnu_nn : 0 ≤ nu := (witness_isRun.nu_pos 0).le.trans hnu0
    linarith only [(witness_f_bounds x).2,
      mul_le_mul_of_nonneg_left (witness_c_bound x) hnu_nn]
  have hbdd_gradGZI : BddAbove ((fun x ↦ ‖gradient witnessProblem.f x‖) ''
      criticalRegionGZI witnessProblem (fun _ ↦ witnessInc1)
        (optRegionIBound witnessConstants 1 1 1 2 1 (witnessIterate.nu 0) (1 / 2) (1 / 2) 1
          (noisyAcNormSupII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
            (witnessIterate.nu 0) (witnessIterate.nu 0) 1)
          (gradBarAcII witnessConstants witnessProblem 1 1 1 (1 / 2) 2
            (witnessIterate.nu 0) (witnessIterate.nu 0) 1) 0)) :=
    ⟨2, by rintro _ ⟨x, _, rfl⟩; exact witness_grad_bound x⟩
  obtain ⟨hfreqI, _, _, hsettle_ex, hfreqGZI, hGZ2_univ⟩ :=
    final_convergence_theorem_of_nonneg witness_isRun witness_smooth witness_boundedIterates
      witness_boundedGradIterates witness_boundedNoise witness_fullRank witness_nullSpace
      zero_lt_one zero_lt_one hInit 0
      hf_nn hfT_nn hbdd_phiI hbdd_gradI hbdd_gradII hbdd_acII hbdd_phiGZI hbdd_gradGZI
  obtain ⟨k0, hk0_ge, hk0_mem⟩ := frequently_atTop.mp hfreqI 0
  obtain ⟨k'', hsettle⟩ := hsettle_ex
  obtain ⟨k1, hk1_ge, hk1_mem⟩ := frequently_atTop.mp hfreqGZI (max k0 k'')
  have hx1_ne : witnessIterate.x 1 ≠ witnessIterate.x 0 := by
    simp only [witnessIterate]; exact witnessX0_ne_zero.symm
  exact ⟨witnessConstants, witnessProblem, witnessIterate, fun _ ↦ witnessInc1,
    fun _ ↦ witnessInc1, witness_isRun, witness_smooth, witness_boundedIterates,
    witness_boundedGradIterates, witness_boundedNoise, witness_fullRank, witness_nullSpace,
    hInit, hx1_ne, hfreqI,
    ⟨k'', k1, (le_max_right k0 k'').trans hk1_ge, hsettle,
      fun k hk ↦ (hGZ2_univ k'' hsettle k0 hk0_ge hk0_mem k1 hk1_ge hk1_mem k hk).2⟩⟩

end NonVacuityWitness

end Papers.arxiv_2411_02665
