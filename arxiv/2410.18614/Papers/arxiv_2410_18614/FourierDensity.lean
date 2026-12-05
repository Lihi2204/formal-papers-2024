module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.FourierCoercivity

import Papers.arxiv_2410_18614.Witnesses

/-!
# Smoothness and Polynomial Derivative Bounds for the Small-Jump Kinetic Fourier Exponent

$C^\infty$ regularity (`ContDiff ℝ (⊤ : ℕ∞)`) and polynomial bounds on the small-jump kinetic
Fourier exponent $\phi_{\nu^{(0)}}(1, w)$ and all its iterated Fréchet derivatives
for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"*
(`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* `contDiff_kineticFourierExponent_smallJump`: $w \mapsto \phi_{\nu^{(0)}}(1, w)$ is $C^\infty$.
* `norm_kineticFourierExponent_smallJump_le`: sharp zeroth-order bound
  $\|\phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^2 + 1)$.
* `norm_iteratedFDeriv_kineticFourierExponent_smallJump_le`: higher-order bounds
  $\|\nabla^j \phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^j + 1)$ for $j \ge 1$.
* `not_exists_norm_kineticFourierExponent_smallJump_le_zero`: Case-1 counterexample showing the
  literal $j = 0$ bound $\|\phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^0 + 1)$ in
  `\label{eq20}` fails for every `IsStableLikeKernel κ`.
* `not_exists_norm_kineticFourierExponent_smallJump_const_one_le_zero`: concrete instantiation at
  $d = 1$, $\alpha = 1$, and $\kappa \equiv 1$.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: `\label{eq20}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### Smoothness and polynomial derivative bounds -/

section SmoothnessAndBounds

private def smallJumpLin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ x))

private lemma smallJumpLin_apply {d : ℕ} (x ζ : EuclideanSpace ℝ (Fin d)) :
    smallJumpLin x ζ = Complex.I * (⟪ζ, x⟫ : ℂ) := by
  simp [smallJumpLin, real_inner_comm]

private lemma norm_smallJumpLin_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖smallJumpLin x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun ζ ↦ ?_
  rw [smallJumpLin_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm]
  exact abs_real_inner_le_norm ζ x

private lemma continuous_smallJumpLin {d : ℕ} :
    Continuous (smallJumpLin (d := d)) := by
  refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  have hsub : smallJumpLin y - smallJumpLin x = smallJumpLin (y - x) := by
    ext ζ
    simp [smallJumpLin_apply, inner_sub_right, mul_sub]
  rw [dist_eq_norm, hsub]
  exact (norm_smallJumpLin_le (y - x)).trans_lt (by simpa [dist_eq_norm] using hy)

private def smallJumpIntegrand {d : ℕ} (x ζ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  1 - Complex.exp (smallJumpLin x ζ) + smallJumpLin x ζ

private def multLinPow {d : ℕ} (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ).compContinuousLinearMap fun _ ↦ smallJumpLin x

private lemma norm_multLinPow_le {d : ℕ} (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖multLinPow j x‖ ≤ ‖x‖ ^ j := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ‖ ≤ 1 := by
    simp
  have hprod : ∏ _ : Fin j, ‖smallJumpLin x‖ ≤ ∏ _ : Fin j, ‖x‖ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_smallJumpLin_le x) j
  calc ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ‖ * ∏ _ : Fin j, ‖smallJumpLin x‖
      ≤ 1 * ∏ _ : Fin j, ‖x‖ := mul_le_mul h1 hprod (by positivity) zero_le_one
    _ = ‖x‖ ^ j := by simp

private lemma continuous_multLinPow {d : ℕ} (j : ℕ) :
    Continuous (multLinPow (d := d) j) := by
  induction j with
  | zero =>
      have heq : multLinPow (d := d) 0 =
          fun _ ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm 1 := by
        ext x
        simp [multLinPow, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
      rw [heq]
      exact continuous_const
  | succ j ih =>
      let curry := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) ↦ EuclideanSpace ℝ (Fin d)) ℂ
      have heq : multLinPow (d := d) (j + 1) =
          fun x ↦ curry.symm ((smallJumpLin x).smulRight (multLinPow j x)) := by
        ext x m
        simp [curry, multLinPow, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Fin.tail]
      rw [heq]
      refine curry.symm.continuous.comp (Metric.continuous_iff.2 fun x ε hε ↦ ?_)
      have hsr_le : ∀ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
          (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℂ),
          ‖L.smulRight M‖ ≤ ‖L‖ * ‖M‖ := fun L M ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        exact (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg M)).trans_eq (by ring)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.1 continuous_smallJumpLin x
        (ε / (2 * (‖multLinPow j x‖ + 1))) (by positivity)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.1 ih x
        (min 1 (ε / (2 * (‖smallJumpLin x‖ + 1)))) (lt_min zero_lt_one (by positivity))
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy ↦ ?_⟩
      have hy₁ : dist y x < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
      have hy₂ : dist y x < δ₂ := lt_of_lt_of_le hy (min_le_right _ _)
      have hdiff1 : ‖smallJumpLin y - smallJumpLin x‖ < ε / (2 * (‖multLinPow j x‖ + 1)) := by
        simpa [dist_eq_norm] using hδ₁ y hy₁
      have hdiff2 : ‖multLinPow j y - multLinPow j x‖ <
          min 1 (ε / (2 * (‖smallJumpLin x‖ + 1))) := by
        simpa [dist_eq_norm] using hδ₂ y hy₂
      have hmy_le : ‖multLinPow j y‖ ≤ ‖multLinPow j x‖ + 1 := by
        calc ‖multLinPow j y‖ = ‖multLinPow j x + (multLinPow j y - multLinPow j x)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖multLinPow j x‖ + ‖multLinPow j y - multLinPow j x‖ := norm_add_le _ _
          _ ≤ ‖multLinPow j x‖ + 1 := by linarith [lt_of_lt_of_le hdiff2 (min_le_left _ _)]
      have hsplit_sr : (smallJumpLin y).smulRight (multLinPow j y) -
          (smallJumpLin x).smulRight (multLinPow j x) =
          (smallJumpLin y - smallJumpLin x).smulRight (multLinPow j y) +
            (smallJumpLin x).smulRight (multLinPow j y - multLinPow j x) := by
        ext v m
        simp [sub_mul, mul_sub]
      rw [dist_eq_norm, hsplit_sr]
      have ht1 : ‖(smallJumpLin y - smallJumpLin x).smulRight (multLinPow j y)‖ < ε / 2 := by
        calc ‖(smallJumpLin y - smallJumpLin x).smulRight (multLinPow j y)‖
            ≤ ‖smallJumpLin y - smallJumpLin x‖ * ‖multLinPow j y‖ := hsr_le _ _
          _ ≤ ‖smallJumpLin y - smallJumpLin x‖ * (‖multLinPow j x‖ + 1) :=
              mul_le_mul_of_nonneg_left hmy_le (norm_nonneg _)
          _ < (ε / (2 * (‖multLinPow j x‖ + 1))) * (‖multLinPow j x‖ + 1) :=
              mul_lt_mul_of_pos_right hdiff1 (by positivity)
          _ = ε / 2 := by field_simp
      have ht2 : ‖(smallJumpLin x).smulRight (multLinPow j y - multLinPow j x)‖ < ε / 2 := by
        calc ‖(smallJumpLin x).smulRight (multLinPow j y - multLinPow j x)‖
            ≤ ‖smallJumpLin x‖ * ‖multLinPow j y - multLinPow j x‖ := hsr_le _ _
          _ < (‖smallJumpLin x‖ + 1) * (ε / (2 * (‖smallJumpLin x‖ + 1))) := by
              have hlt : ‖multLinPow j y - multLinPow j x‖ <
                  ε / (2 * (‖smallJumpLin x‖ + 1)) :=
                lt_of_lt_of_le hdiff2 (min_le_right _ _)
              nlinarith [norm_nonneg (smallJumpLin x),
                norm_nonneg (multLinPow j y - multLinPow j x)]
          _ = ε / 2 := by field_simp
      linarith [norm_add_le ((smallJumpLin y - smallJumpLin x).smulRight (multLinPow j y))
        ((smallJumpLin x).smulRight (multLinPow j y - multLinPow j x))]

private lemma iteratedFDeriv_cexp_smallJumpLin {d : ℕ} (j : ℕ)
    (x ζ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ j (fun z ↦ Complex.exp (smallJumpLin x z)) ζ =
      Complex.exp (smallJumpLin x ζ) • multLinPow j x := by
  induction j generalizing ζ with
  | zero =>
      ext m
      simp [multLinPow, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      ext h
      have hfun : iteratedFDeriv ℝ j (fun z ↦ Complex.exp (smallJumpLin x z)) =
          fun z ↦ Complex.exp (smallJumpLin x z) • multLinPow j x := funext ih
      rw [hfun]
      have hexp_fd : HasFDerivAt (fun z ↦ Complex.exp (smallJumpLin x z))
          (Complex.exp (smallJumpLin x ζ) • smallJumpLin x) ζ := by
        refine (((Complex.hasDerivAt_exp (smallJumpLin x ζ)).hasFDerivAt.restrictScalars ℝ).comp
          ζ (smallJumpLin x).hasFDerivAt).congr_fderiv ?_
        ext v
        simp [mul_comm]
      have hfd : HasFDerivAt (fun z ↦ Complex.exp (smallJumpLin x z) • multLinPow j x)
          ((Complex.exp (smallJumpLin x ζ) • smallJumpLin x).smulRight (multLinPow j x)) ζ :=
        hexp_fd.smul_const (multLinPow j x)
      simp only [Function.comp_apply]
      rw [hfd.fderiv]
      simp [continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.smulRight_apply,
        multLinPow, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.tail, mul_assoc]

private lemma norm_one_sub_cexp_I_mul_le (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have hftc : ∫ u in (0 : ℝ)..θ, Complex.I * Complex.exp (Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) - 1 := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) θ,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
      intro u _
      simpa [mul_comm] using
        (HasDerivAt.cexp ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I))
    have hcont : Continuous (fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) := by
      fun_prop
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  rw [norm_sub_rev, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u _ ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_I, one_mul, mul_comm]; exact (Complex.norm_exp_ofReal_mul_I u).le
  · simp

private lemma norm_one_sub_cexp_I_mul_add_I_mul_le (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  have hftc : ∫ u in (0 : ℝ)..θ, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) =
      Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ) := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) θ,
        HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)) - Complex.I * (r : ℂ))
          (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) u := by
      intro u _
      have h1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)))
          (Complex.exp (Complex.I * (u : ℂ)) * (Complex.I * 1)) u :=
        HasDerivAt.cexp ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I)
      have h2 : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ)) (Complex.I * 1) u :=
        (hasDerivAt_id u).ofReal_comp.const_mul Complex.I
      convert h1.sub h2 using 1
      ring
    have hcont : Continuous
        (fun u : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) := by
      fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 θ)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hint
  have heq : 1 - Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) =
      -(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)) := by ring
  rw [heq, norm_neg, ← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |θ|) fun u hu ↦ ?_).trans ?_
  · rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    refine (norm_one_sub_cexp_I_mul_le u).trans ?_
    rcases le_or_gt 0 θ with hθ | hθ
    · rw [Set.uIoc_of_le hθ] at hu
      rw [abs_of_pos hu.1, abs_of_nonneg hθ]
      exact hu.2
    · rw [Set.uIoc_of_ge hθ.le] at hu
      rw [abs_of_nonpos hu.2, abs_of_neg hθ]
      linarith [hu.1]
  · simp [sq]

private lemma norm_smallJumpIntegrand_le {d : ℕ} (x ζ : EuclideanSpace ℝ (Fin d)) :
    ‖smallJumpIntegrand x ζ‖ ≤ 2 * (‖ζ‖ ^ 2 + 1) * ‖x‖ ^ 2 := by
  rw [smallJumpIntegrand, smallJumpLin_apply]
  have h1 : ‖1 - Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) + Complex.I * (⟪ζ, x⟫ : ℂ)‖ ≤
      ⟪ζ, x⟫ ^ 2 :=
    norm_one_sub_cexp_I_mul_add_I_mul_le ⟪ζ, x⟫
  have hcs : ⟪ζ, x⟫ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm ζ x
    nlinarith [abs_nonneg ⟪ζ, x⟫, sq_abs ⟪ζ, x⟫, norm_nonneg ζ, norm_nonneg x]
  have hnonneg : 0 ≤ ‖ζ‖ ^ 2 * ‖x‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖x‖]

private lemma iteratedFDeriv_clm_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {j : ℕ} (hj : 2 ≤ j) (ζ : E) :
    iteratedFDeriv ℝ j L ζ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 k]
  clear hj
  induction k generalizing ζ with
  | zero =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      have h1 : iteratedFDeriv ℝ 1 L =
          fun _ ↦ (continuousMultilinearCurryFin1 ℝ E F).symm L := by
        ext z m
        simp [iteratedFDeriv_one_apply]
      rw [h1]
      ext
      simp
  | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      have hk : iteratedFDeriv ℝ (k + 2) L = fun _ ↦ 0 := funext ih
      rw [hk]
      ext
      simp

private lemma norm_iteratedFDeriv_smallJumpIntegrand_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ‖ ≤ 2 * (‖ζ‖ ^ j + 1) * ‖x‖ ^ 2 := by
  let f1 : EuclideanSpace ℝ (Fin d) → ℂ := fun _ ↦ 1
  let f2 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ Complex.exp (smallJumpLin x z)
  let f12 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ 1 - Complex.exp (smallJumpLin x z)
  let f3 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ smallJumpLin x z
  have hc1 : ContDiff ℝ j f1 := contDiff_const
  have hc2 : ContDiff ℝ j f2 := Complex.contDiff_exp.comp (smallJumpLin x).contDiff
  have hc12 : ContDiff ℝ j f12 := hc1.sub hc2
  have hc3 : ContDiff ℝ j f3 := (smallJumpLin x).contDiff
  have hsplit : iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ =
      iteratedFDeriv ℝ j f1 ζ - iteratedFDeriv ℝ j f2 ζ + iteratedFDeriv ℝ j f3 ζ := by
    have heq : smallJumpIntegrand x = f12 + f3 := rfl
    have heq12 : f12 = f1 - f2 := rfl
    rw [heq, congr_fun (iteratedFDeriv_add hc12 hc3) ζ, Pi.add_apply,
      heq12, congr_fun (iteratedFDeriv_sub hc1 hc2) ζ, Pi.sub_apply]
  have hexp1 : ‖Complex.exp (smallJumpLin x ζ)‖ = 1 := by
    rw [smallJumpLin_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h0 : iteratedFDeriv ℝ j f1 ζ = 0 :=
    congr_fun (iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (1 : ℂ)) ζ
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [hsplit]
    have hlin1 : iteratedFDeriv ℝ 1 f3 ζ = multLinPow 1 x := by
      ext m
      simp [f3, iteratedFDeriv_one_apply, multLinPow, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    have hsub : (-(Complex.exp (smallJumpLin x ζ) • multLinPow 1 x) + multLinPow 1 x) =
        (1 - Complex.exp (smallJumpLin x ζ)) • multLinPow 1 x := by
      ext m; simp [sub_mul]; ring
    rw [h0, zero_sub, iteratedFDeriv_cexp_smallJumpLin, hlin1, hsub, norm_smul]
    have h1_sub : ‖1 - Complex.exp (smallJumpLin x ζ)‖ ≤ ‖ζ‖ * ‖x‖ := by
      rw [smallJumpLin_apply]
      exact (norm_one_sub_cexp_I_mul_le ⟪ζ, x⟫).trans (abs_real_inner_le_norm ζ x)
    have hpow1 : ‖multLinPow 1 x‖ ≤ ‖x‖ := by simpa using norm_multLinPow_le 1 x
    calc ‖1 - Complex.exp (smallJumpLin x ζ)‖ * ‖multLinPow 1 x‖
        ≤ (‖ζ‖ * ‖x‖) * ‖x‖ := mul_le_mul h1_sub hpow1 (norm_nonneg _) (by positivity)
      _ = ‖ζ‖ * ‖x‖ ^ 2 := by ring
      _ ≤ 2 * (‖ζ‖ ^ 1 + 1) * ‖x‖ ^ 2 := by
          have : 0 ≤ ‖ζ‖ := norm_nonneg ζ
          nlinarith [sq_nonneg ‖x‖]
  · rw [hsplit]
    have hlinj : iteratedFDeriv ℝ j f3 ζ = 0 :=
      iteratedFDeriv_clm_eq_zero (smallJumpLin x) hj2 ζ
    rw [h0, hlinj, zero_sub, add_zero, norm_neg, iteratedFDeriv_cexp_smallJumpLin, norm_smul,
      hexp1, one_mul]
    have hpow_le : ‖x‖ ^ j ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg x) hx hj2
    calc ‖multLinPow j x‖ ≤ ‖x‖ ^ j := norm_multLinPow_le j x
      _ ≤ ‖x‖ ^ 2 := hpow_le
      _ ≤ 2 * (‖ζ‖ ^ j + 1) * ‖x‖ ^ 2 := by
          have : 0 ≤ ‖ζ‖ ^ j := pow_nonneg (norm_nonneg ζ) j
          nlinarith [sq_nonneg ‖x‖]

private lemma smallJumpMeasure0_ae_norm_le_one {d : ℕ} (α : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᵐ x ∂(smallJumpMeasure0 α κ), ‖x‖ ≤ 1 := by
  rw [smallJumpMeasure0_def, ae_restrict_iff' measurableSet_closedBall]
  exact ae_of_all _ fun x hx ↦ by simpa [Metric.mem_closedBall] using hx

private lemma integrableOn_rpow_norm_closedBall_one {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα2 : α < 2) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d + α : ℝ)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
  have : NeZero d := ⟨by omega⟩
  rw [← integrable_indicator_iff measurableSet_closedBall]
  let g : ℝ → ℝ := fun r ↦ if r ≤ 1 then r ^ (2 - (d + α : ℝ)) else 0
  have heq : (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d + α : ℝ))) = fun x ↦ g ‖x‖ := by
    ext x; simp [Set.indicator, Metric.mem_closedBall, g]
  rw [heq, integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hr; rcases le_or_gt r 1 with h | h <;> [exact Or.inl ⟨hr, h⟩; exact Or.inr h]
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact lt_trans zero_lt_one hr
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo (0 : ℝ) 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    refine (hint1.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    have hr0 : 0 < r := hr.1
    dsimp only [g]
    rw [smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h,
      ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0, Nat.cast_sub hd, Nat.cast_one,
      show ((d : ℝ) - 1) + (2 - ((d : ℝ) + α)) = 1 - α by ring]
  · refine (integrableOn_zero (μ := volume) (s := Ioi 1)).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioi
    simp [g, not_le.2 hr]

private lemma integrable_norm_sq_smallJumpMeasure0 {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (smallJumpMeasure0 α κ) := by
  have : NeZero d := ⟨by omega⟩
  have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ)))) :=
    Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
      (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
  rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
    restrict_withDensity measurableSet_closedBall,
    integrable_withDensity_iff hmeas_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrableOn_rpow_norm_closedBall_one hd hα2).const_mul hκ.κ₁).mono'
    ((continuous_norm.pow 2).measurable.mul
      (hmeas_dens.ennreal_toReal)).aestronglyMeasurable.restrict
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx0 : x = 0
  · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁) (Real.rpow_nonneg le_rfl _)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [ite_eq_right hx0, ENNReal.toReal_ofReal (mul_nonneg
      (hκ.κ₀_pos.le.trans (hκ.lower x)) (Real.rpow_nonneg hx_pos.le _)), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hκ.κ₀_pos.le.trans (hκ.lower x))
        (Real.rpow_nonneg hx_pos.le _)))]
    calc ‖x‖ ^ 2 * (κ x * ‖x‖ ^ (-(d + α : ℝ)))
        = κ x * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
      _ = κ x * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf
      _ ≤ hκ.κ₁ * ‖x‖ ^ (2 - (d + α : ℝ)) :=
          mul_le_mul_of_nonneg_right (hκ.upper x) (Real.rpow_nonneg hx_pos.le _)

private lemma kineticLevyExponent_smallJump_eq_integral {d : ℕ}
    {α : ℝ} {κ : EuclideanSpace ℝ (Fin d) → ℝ} (ζ : EuclideanSpace ℝ (Fin d)) :
    kineticLevyExponent (smallJumpMeasure0 α κ) ζ =
      ∫ x, smallJumpIntegrand x ζ ∂(smallJumpMeasure0 α κ) := by
  rw [kineticLevyExponent_def, smallJumpMeasure0_def]
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
  exact ae_of_all _ fun x hx ↦ by simp [smallJumpIntegrand, smallJumpLin_apply, hx]

private lemma contDiff_smallJumpIntegrand {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (smallJumpIntegrand x) :=
  (contDiff_const.sub (Complex.contDiff_exp.comp (smallJumpLin x).contDiff)).add
    (smallJumpLin x).contDiff

private lemma continuous_iteratedFDeriv_smallJumpIntegrand_left {d : ℕ} (j : ℕ)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ) := by
  have hexp_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ j (fun z ↦ Complex.exp (smallJumpLin x z)) ζ) := by
    simp_rw [iteratedFDeriv_cexp_smallJumpLin]
    have hev : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (smallJumpLin x ζ)) :=
      Complex.continuous_exp.comp
        ((ContinuousLinearMap.apply ℝ ℂ ζ).continuous.comp continuous_smallJumpLin)
    exact hev.smul (continuous_multLinPow j)
  have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ) =
      fun x ↦ iteratedFDeriv ℝ j (fun _ ↦ (1 : ℂ)) ζ -
        iteratedFDeriv ℝ j (fun z ↦ Complex.exp (smallJumpLin x z)) ζ +
        iteratedFDeriv ℝ j (fun z ↦ smallJumpLin x z) ζ := by
    ext x
    let f1 : EuclideanSpace ℝ (Fin d) → ℂ := fun _ ↦ 1
    let f2 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ Complex.exp (smallJumpLin x z)
    let f12 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ 1 - Complex.exp (smallJumpLin x z)
    let f3 : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ smallJumpLin x z
    have h1 : ContDiff ℝ j f1 := contDiff_const
    have h2 : ContDiff ℝ j f2 := Complex.contDiff_exp.comp (smallJumpLin x).contDiff
    have h12 : ContDiff ℝ j f12 := h1.sub h2
    have h3 : ContDiff ℝ j f3 := (smallJumpLin x).contDiff
    have heq : smallJumpIntegrand x = f12 + f3 := rfl
    have heq12 : f12 = f1 - f2 := rfl
    rw [heq, congr_fun (iteratedFDeriv_add h12 h3) ζ, Pi.add_apply,
      heq12, congr_fun (iteratedFDeriv_sub h1 h2) ζ, Pi.sub_apply]
  rw [hsplit]
  refine (continuous_const.sub hexp_cont).add ?_
  rcases eq_or_ne j 1 with rfl | hj1
  · have hlin1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ 1 (fun z ↦ smallJumpLin x z) ζ) = fun x ↦ multLinPow 1 x := by
      ext x m
      simp [iteratedFDeriv_one_apply, multLinPow, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [hlin1]
    exact continuous_multLinPow 1
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hlin0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ 0 (fun z ↦ smallJumpLin x z) ζ) =
          fun x ↦ (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm
            (smallJumpLin x ζ) := by
        ext x; simp
      rw [hlin0]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℂ).symm.continuous.comp
        ((ContinuousLinearMap.apply ℝ ℂ ζ).continuous.comp continuous_smallJumpLin)
    · have hlinj : (fun x : EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ j (fun z ↦ smallJumpLin x z) ζ) = fun _ ↦ 0 :=
        funext fun x ↦ iteratedFDeriv_clm_eq_zero (smallJumpLin x) (by omega : 2 ≤ j) ζ
      rw [hlinj]
      exact continuous_const

private lemma hasFDerivAt_integral_iteratedFDeriv {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : α → E → F}
    (hg_smooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (g a))
    (hg_meas : ∀ j : ℕ, ∀ x : E, AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (g a) x) μ)
    (hg_dom : ∀ (j : ℕ) (x₀ : E), ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ j (g a) x‖ ≤ bound a)
    (j : ℕ) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ a, iteratedFDeriv ℝ j (g a) x ∂μ)
      (∫ a, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F)
        (iteratedFDeriv ℝ (j + 1) (g a) x₀) ∂μ) x₀ := by
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
  obtain ⟨bound_j, hbj_int, hbj⟩ := hg_dom j x₀
  obtain ⟨bound_s, hbs_int, hbs⟩ := hg_dom (j + 1) x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x a ↦ curry (iteratedFDeriv ℝ (j + 1) (g a) x))
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ hg_meas j x)
    (hbj_int.mono' (hg_meas j x₀) ?_)
    (curry.continuous.comp_aestronglyMeasurable (hg_meas (j + 1) x₀))
    ?_ hbs_int ?_
  · filter_upwards [hbj] with a ha
    exact ha x₀ (Metric.mem_ball_self zero_lt_one)
  · filter_upwards [hbs] with a ha x hx
    simpa [curry, LinearIsometryEquiv.norm_map] using ha x hx
  · refine ae_of_all _ fun a x _ ↦ ?_
    have hdj : DifferentiableAt ℝ (iteratedFDeriv ℝ j (g a)) x :=
      ((hg_smooth a).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j))) x
    have hfd := hdj.hasFDerivAt
    have hsucc : fderiv ℝ (iteratedFDeriv ℝ j (g a)) x =
        curry (iteratedFDeriv ℝ (j + 1) (g a) x) := by
      have h1 := congr_fun
        (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g a) (n := j)) x
      simp only [Function.comp_apply] at h1
      exact (LinearIsometryEquiv.symm_apply_eq curry).1 h1.symm
    rwa [hsucc] at hfd

private lemma contDiff_and_iteratedFDeriv_integral {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : α → E → F}
    (hg_smooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (g a))
    (hg_meas : ∀ j : ℕ, ∀ x : E, AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (g a) x) μ)
    (hg_dom : ∀ (j : ℕ) (x₀ : E), ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ j (g a) x‖ ≤ bound a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ a, g a x ∂μ) ∧
      ∀ (j : ℕ) (x : E),
        iteratedFDeriv ℝ j (fun y ↦ ∫ a, g a y ∂μ) x = ∫ a, iteratedFDeriv ℝ j (g a) x ∂μ := by
  let φ : E → F := fun y ↦ ∫ a, g a y ∂μ
  have heq : ∀ (j : ℕ) (x : E),
      iteratedFDeriv ℝ j φ x = ∫ a, iteratedFDeriv ℝ j (g a) x ∂μ := by
    intro j
    induction j with
    | zero =>
        intro x
        have hcomm :=
          (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm
            (μ := μ) (fun a ↦ g a x)
        ext m
        simp only [iteratedFDeriv_zero_apply] at hcomm ⊢
        exact (congr_arg (fun L ↦ L m) hcomm).symm
    | succ j ih =>
        intro x₀
        let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F
        have hd_j := hasFDerivAt_integral_iteratedFDeriv hg_smooth hg_meas hg_dom j x₀
        have hfun_j : (fun x ↦ ∫ a, iteratedFDeriv ℝ j (g a) x ∂μ) = iteratedFDeriv ℝ j φ :=
          (funext ih).symm
        rw [hfun_j] at hd_j
        have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
          (E := ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F)
          (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
          curry.toLinearIsometry fun a ↦ iteratedFDeriv ℝ (j + 1) (g a) x₀
        have h1 := congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := φ) (n := j)) x₀
        simp only [Function.comp_apply, hd_j.fderiv] at h1
        rw [h1]
        change curry.symm
          (∫ a, curry.toLinearIsometry (iteratedFDeriv ℝ (j + 1) (g a) x₀) ∂μ) = _
        rw [hcomm]
        exact curry.symm_apply_apply _
  have hdiff : ∀ j : ℕ, Differentiable ℝ (iteratedFDeriv ℝ j φ) := by
    intro j x₀
    have hd_j := hasFDerivAt_integral_iteratedFDeriv hg_smooth hg_meas hg_dom j x₀
    have hfun_j : (fun x ↦ ∫ a, iteratedFDeriv ℝ j (g a) x ∂μ) = iteratedFDeriv ℝ j φ :=
      (funext (heq j)).symm
    rw [hfun_j] at hd_j
    exact hd_j.differentiableAt
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (n := (⊤ : ℕ∞)) fun m _ ↦ hdiff m, heq⟩

private lemma contDiff_and_iteratedFDeriv_kineticLevyExponent_smallJump {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticLevyExponent (smallJumpMeasure0 α κ)) ∧
      ∀ (j : ℕ) (ζ : EuclideanSpace ℝ (Fin d)),
        iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ)) ζ =
          ∫ x, iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ ∂(smallJumpMeasure0 α κ) := by
  have hint_sq := integrable_norm_sq_smallJumpMeasure0 hd hα2 hκ
  have hdom : ∀ (j : ℕ) (ζ₀ : EuclideanSpace ℝ (Fin d)),
      ∃ bound : EuclideanSpace ℝ (Fin d) → ℝ, Integrable bound (smallJumpMeasure0 α κ) ∧
        ∀ᵐ x ∂(smallJumpMeasure0 α κ), ∀ ζ ∈ Metric.ball ζ₀ 1,
          ‖iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ‖ ≤ bound x := by
    intro j ζ₀
    refine ⟨fun x ↦ 2 * ((‖ζ₀‖ + 1) ^ (max j 2) + 1) * ‖x‖ ^ 2, hint_sq.const_mul _, ?_⟩
    filter_upwards [smallJumpMeasure0_ae_norm_le_one α κ] with x hx ζ hζ
    have hζ_le : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      calc ‖ζ‖ = ‖ζ₀ + (ζ - ζ₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := norm_add_le _ _
        _ ≤ ‖ζ₀‖ + 1 := by linarith
    have hpow_le : ‖ζ‖ ^ max j 2 ≤ (‖ζ₀‖ + 1) ^ max j 2 :=
      pow_le_pow_left₀ (norm_nonneg ζ) hζ_le _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero]
      have h2 : ‖ζ‖ ^ 2 ≤ (‖ζ₀‖ + 1) ^ max 0 2 := by simpa using hpow_le
      exact (norm_smallJumpIntegrand_le x ζ).trans (by nlinarith [sq_nonneg ‖x‖])
    · have hj_le : ‖ζ‖ ^ j ≤ (‖ζ₀‖ + 1) ^ max j 2 := by
        by_cases h1 : ‖ζ‖ ≤ 1
        · exact (pow_le_one₀ (norm_nonneg ζ) h1).trans
            (one_le_pow₀ (by linarith [norm_nonneg ζ₀]))
        · push Not at h1
          exact (pow_le_pow_right₀ h1.le (le_max_left j 2)).trans hpow_le
      exact (norm_iteratedFDeriv_smallJumpIntegrand_le hx hj ζ).trans (by nlinarith [sq_nonneg ‖x‖])
  have hres := contDiff_and_iteratedFDeriv_integral contDiff_smallJumpIntegrand
    (fun j ζ ↦ (continuous_iteratedFDeriv_smallJumpIntegrand_left j ζ).aestronglyMeasurable) hdom
  have hfun : kineticLevyExponent (smallJumpMeasure0 α κ) =
      fun ζ ↦ ∫ x, smallJumpIntegrand x ζ ∂(smallJumpMeasure0 α κ) :=
    funext kineticLevyExponent_smallJump_eq_integral
  rw [hfun]
  exact hres

private lemma norm_iteratedFDeriv_kineticLevyExponent_smallJump_le {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
    (j : ℕ) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ)) ζ‖ ≤
      4 * (‖ζ‖ ^ max j 2 + 1) * ∫ x, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ) := by
  have ⟨_, hψ_iter⟩ := contDiff_and_iteratedFDeriv_kineticLevyExponent_smallJump hd hα2 hκ
  have hint_sq := integrable_norm_sq_smallJumpMeasure0 hd hα2 hκ
  rw [hψ_iter j ζ]
  have hnorm : ‖∫ x, iteratedFDeriv ℝ j (smallJumpIntegrand x) ζ ∂(smallJumpMeasure0 α κ)‖ ≤
      ∫ x, 4 * (‖ζ‖ ^ max j 2 + 1) * ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ) := by
    refine norm_integral_le_of_norm_le (hint_sq.const_mul _) ?_
    filter_upwards [smallJumpMeasure0_ae_norm_le_one α κ] with x hx
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero]
      simp only [Nat.zero_max]
      exact (norm_smallJumpIntegrand_le x ζ).trans (by nlinarith [sq_nonneg ‖x‖])
    · by_cases h1 : ‖ζ‖ ≤ 1
      · have hj1 : ‖ζ‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg ζ) h1
        have hnonneg : 0 ≤ ‖ζ‖ ^ max j 2 := pow_nonneg (norm_nonneg ζ) _
        exact (norm_iteratedFDeriv_smallJumpIntegrand_le hx hj ζ).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖))
      · push Not at h1
        have hj_le : ‖ζ‖ ^ j ≤ ‖ζ‖ ^ max j 2 := pow_le_pow_right₀ h1.le (le_max_left j 2)
        have hnonneg : 0 ≤ ‖ζ‖ ^ max j 2 := pow_nonneg (norm_nonneg ζ) _
        exact (norm_iteratedFDeriv_smallJumpIntegrand_le hx hj ζ).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖))
  rwa [integral_const_mul] at hnorm

private lemma contDiff_and_iteratedFDeriv_kineticFourierExponent_smallJump {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticFourierExponent (smallJumpMeasure0 α κ) 1) ∧
      ∀ (j : ℕ) (w : PhaseSpace d),
        iteratedFDeriv ℝ j (kineticFourierExponent (smallJumpMeasure0 α κ) 1) w =
          ∫ s in (0 : ℝ)..1,
            (iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ))
              (s • phasePos w + phaseVel w)).compContinuousLinearMap
              (fun _ ↦ s • phasePosCLM d + phaseVelCLM d) := by
  have ⟨hψ_smooth, _⟩ := contDiff_and_iteratedFDeriv_kineticLevyExponent_smallJump hd hα2 hκ
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  let I₂ : ℝ := ∫ x, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ)
  have hI₂_nonneg : 0 ≤ I₂ := integral_nonneg fun x ↦ sq_nonneg ‖x‖
  have hψ_bound : ∀ (j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ ζ : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ)) ζ‖ ≤
        C * hκ.κ₁ * (‖ζ‖ ^ max j 2 + 1) := by
    intro j
    refine ⟨4 * (I₂ + 1) / hκ.κ₁, by positivity, fun ζ ↦ ?_⟩
    have h1 := norm_iteratedFDeriv_kineticLevyExponent_smallJump_le hd hα2 hκ j ζ
    rw [div_mul_cancel₀ _ hκ₁_pos.ne']
    have hnonneg : 0 ≤ ‖ζ‖ ^ max j 2 + 1 := by positivity
    nlinarith
  let L : ℝ → PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun s ↦ s • phasePosCLM d + phaseVelCLM d
  have hL_norm : ∀ s ∈ uIoc (0 : ℝ) 1, ‖L s‖ ≤ 2 := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    calc ‖s • phasePosCLM d + phaseVelCLM d‖
        ≤ ‖s • phasePosCLM d‖ + ‖phaseVelCLM d‖ := norm_add_le _ _
      _ = |s| * ‖phasePosCLM d‖ + ‖phaseVelCLM d‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * 1 + 1 := by
          rw [abs_of_pos hs.1]
          exact add_le_add (mul_le_mul hs.2 (norm_phasePosCLM_le d) (norm_nonneg _) zero_le_one)
            (norm_phaseVelCLM_le d)
      _ = 2 := by norm_num
  have hL_iter : ∀ (j : ℕ) (s : ℝ) (w : PhaseSpace d),
      iteratedFDeriv ℝ j (fun y ↦ kineticLevyExponent (smallJumpMeasure0 α κ) (L s y)) w =
        (iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ))
          (s • phasePos w + phaseVel w)).compContinuousLinearMap (fun _ ↦ L s) := by
    intro j s w
    have hcomp := (L s).iteratedFDeriv_comp_right hψ_smooth w
      (WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤))
    simpa [Function.comp_def, L, phasePosCLM_apply, phaseVelCLM_apply] using hcomp
  let μ₀ : Measure ℝ := volume.restrict (uIoc (0 : ℝ) 1)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hres := contDiff_and_iteratedFDeriv_integral (μ := μ₀)
    (g := fun s w ↦ kineticLevyExponent (smallJumpMeasure0 α κ) (L s w))
    (fun s ↦ hψ_smooth.comp (L s).contDiff)
    (fun j w ↦ by
      simp_rw [hL_iter]
      have h1 : Continuous (fun s : ℝ ↦
          iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ))
            (s • phasePos w + phaseVel w)) :=
        ((hψ_smooth.continuous_iteratedFDeriv (hm := WithTop.coe_le_coe.2 le_top)).comp
          (by fun_prop : Continuous fun s : ℝ ↦ s • phasePos w + phaseVel w))
      have h2 : Continuous (fun s : ℝ ↦ L s) := by dsimp [L]; fun_prop
      let hcompL := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin j ↦ PhaseSpace d) (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℂ
      have h2' : Continuous (fun s : ℝ ↦ hcompL (fun _ ↦ L s)) :=
        hcompL.cont.comp (continuous_pi fun _ ↦ h2)
      refine (h2'.clm_apply h1).aestronglyMeasurable.congr (ae_of_all _ fun s ↦ ?_)
      simp [hcompL])
    (fun j w₀ ↦ by
      obtain ⟨C, hC_pos, hC⟩ := hψ_bound j
      let B : ℝ := C * hκ.κ₁ * ((2 * (‖w₀‖ + 1)) ^ max j 2 + 1) * 2 ^ j
      refine ⟨fun _ ↦ B, integrableOn_const (by simp), ?_⟩
      dsimp [μ₀]
      rw [uIoc_of_le zero_le_one, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun s hs w hw ↦ ?_
      have hs' : s ∈ uIoc (0 : ℝ) 1 := by rwa [uIoc_of_le zero_le_one]
      have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
          _ ≤ ‖w₀‖ + 1 := by linarith
      have hLsw : ‖s • phasePos w + phaseVel w‖ ≤ 2 * (‖w₀‖ + 1) := by
        have h1 : ‖L s w‖ ≤ ‖L s‖ * ‖w‖ := (L s).le_opNorm w
        have h2 : L s w = s • phasePos w + phaseVel w := by
          simp [L, phasePosCLM_apply, phaseVelCLM_apply]
        rw [← h2]
        exact h1.trans (mul_le_mul (hL_norm s hs') hw_le (norm_nonneg w) zero_le_two)
      rw [hL_iter]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _ : Fin j, ‖L s‖ ≤ ∏ _ : Fin j, (2 : ℝ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) (hL_norm s hs') j
      calc ‖iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ))
              (s • phasePos w + phaseVel w)‖ * ∏ _ : Fin j, ‖L s‖
          ≤ (C * hκ.κ₁ * (‖s • phasePos w + phaseVel w‖ ^ max j 2 + 1)) * ∏ _ : Fin j, (2 : ℝ) :=
            mul_le_mul (hC _) hprod (by positivity) (by positivity)
        _ ≤ B := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, B]
            have hpow : ‖s • phasePos w + phaseVel w‖ ^ max j 2 ≤ (2 * (‖w₀‖ + 1)) ^ max j 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hLsw _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity))
  have hfun : kineticFourierExponent (smallJumpMeasure0 α κ) 1 =
      fun w ↦ ∫ s, kineticLevyExponent (smallJumpMeasure0 α κ) (L s w) ∂μ₀ := by
    ext w
    rw [kineticFourierExponent_def, intervalIntegral.integral_of_le zero_le_one]
    simp [L, μ₀, phasePosCLM_apply, phaseVelCLM_apply]
  rw [hfun]
  refine ⟨hres.1, fun j w ↦ ?_⟩
  have hμ₀_eq : μ₀ = volume.restrict (Ioc (0 : ℝ) 1) := by simp [μ₀]
  rw [hres.2 j w, intervalIntegral.integral_of_le zero_le_one, hμ₀_eq]
  exact integral_congr_ae (ae_of_all _ fun s ↦ hL_iter j s w)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the small-jump kinetic Fourier exponent
$\phi_{\nu^{(0)}}(1, w)$. -/
theorem contDiff_kineticFourierExponent_smallJump {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ) :
    ContDiff ℝ (⊤ : ℕ∞) (kineticFourierExponent (smallJumpMeasure0 α κ) 1) :=
  (contDiff_and_iteratedFDeriv_kineticFourierExponent_smallJump hd hα2 hκ).1

/-- Polynomial bound (`\label{eq20}`, $j = 0$) on the small-jump kinetic Fourier exponent,
with constant $C > 0$ depending only on $d$ and $\alpha$ (uniform over all kernels $\kappa$):
$\|\phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^2 + 1)$. -/
theorem norm_kineticFourierExponent_smallJump_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
      (w : PhaseSpace d),
      ‖kineticFourierExponent (smallJumpMeasure0 α κ) 1 w‖ ≤ C * hκ.κ₁ * (‖w‖ ^ 2 + 1) := by
  let J₂ : ℝ := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ (2 - (d + α : ℝ))
  have hJ₂_nn : 0 ≤ J₂ := setIntegral_nonneg measurableSet_closedBall fun x _ ↦
    Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨16 * (J₂ + 1), by positivity, fun {κ} hκ w ↦ ?_⟩
  have ⟨_, hiter⟩ := contDiff_and_iteratedFDeriv_kineticFourierExponent_smallJump hd hα2 hκ
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  let I₂ : ℝ := ∫ x, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ)
  have hI₂_le : I₂ ≤ hκ.κ₁ * J₂ := by
    have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ)))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
    have hint_sq := integrable_norm_sq_smallJumpMeasure0 hd hα2 hκ
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hmeas_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_sq
    dsimp [I₂, J₂]
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      ← integral_const_mul]
    refine setIntegral_mono_on (hint_sq.congr (ae_of_all _ fun x ↦ mul_comm _ _))
      ((integrableOn_rpow_norm_closedBall_one hd hα2).const_mul hκ.κ₁)
      measurableSet_closedBall fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero]
      exact mul_nonneg hκ₁_pos.le (Real.rpow_nonneg le_rfl _)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [ite_eq_right hx0, ENNReal.toReal_ofReal (mul_nonneg
        (hκ.κ₀_pos.le.trans (hκ.lower x)) (Real.rpow_nonneg hx_pos.le _)), smul_eq_mul]
      calc (κ x * ‖x‖ ^ (-(d + α : ℝ))) * ‖x‖ ^ 2
          = κ x * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
        _ = κ x * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf
        _ ≤ hκ.κ₁ * ‖x‖ ^ (2 - (d + α : ℝ)) :=
            mul_le_mul_of_nonneg_right (hκ.upper x) (Real.rpow_nonneg hx_pos.le _)
  have h0 := congr_arg norm (hiter 0 w)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [h0]
  have hle_int : ‖∫ s in (0 : ℝ)..1,
      (iteratedFDeriv ℝ 0 (kineticLevyExponent (smallJumpMeasure0 α κ))
        (s • phasePos w + phaseVel w)).compContinuousLinearMap
        (fun _ ↦ s • phasePosCLM d + phaseVelCLM d)‖ ≤
      (16 * (J₂ + 1) * hκ.κ₁ * (‖w‖ ^ 2 + 1)) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hψ0 := norm_iteratedFDeriv_kineticLevyExponent_smallJump_le hd hα2 hκ 0
      (s • phasePos w + phaseVel w)
    simp only [Nat.zero_max] at hψ0
    have hsw : ‖s • phasePos w + phaseVel w‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
      have h1 : ‖s • phasePos w + phaseVel w‖ ≤ 2 * ‖w‖ := by
        calc ‖s • phasePos w + phaseVel w‖
            ≤ ‖s • phasePos w‖ + ‖phaseVel w‖ := norm_add_le _ _
          _ = |s| * ‖phasePos w‖ + ‖phaseVel w‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖w‖ + ‖w‖ := by
              rw [abs_of_pos hs.1]
              exact add_le_add (mul_le_mul hs.2 (norm_phasePos_le w) (norm_nonneg _) zero_le_one)
                (norm_phaseVel_le w)
          _ = 2 * ‖w‖ := by ring
      nlinarith [norm_nonneg (s • phasePos w + phaseVel w), norm_nonneg w]
    calc ‖iteratedFDeriv ℝ 0 (kineticLevyExponent (smallJumpMeasure0 α κ))
            (s • phasePos w + phaseVel w)‖
        ≤ 4 * (‖s • phasePos w + phaseVel w‖ ^ 2 + 1) * I₂ := hψ0
      _ ≤ 4 * (4 * ‖w‖ ^ 2 + 1) * (hκ.κ₁ * J₂) :=
          mul_le_mul (by linarith) hI₂_le (integral_nonneg fun x ↦ sq_nonneg ‖x‖) (by positivity)
      _ ≤ 16 * (J₂ + 1) * hκ.κ₁ * (‖w‖ ^ 2 + 1) := by nlinarith [sq_nonneg ‖w‖, hκ₁_pos]
  simpa only [sub_zero, abs_one, mul_one] using hle_int

/-- Polynomial derivative bounds (`\label{eq20}`, $j \ge 1$) on the small-jump kinetic Fourier
exponent, with constant $C > 0$ depending only on $d, \alpha, j$ (uniform over all $\kappa$):
$\|\nabla^j \phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^j + 1)$. -/
theorem norm_iteratedFDeriv_kineticFourierExponent_smallJump_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα2 : α < 2) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ)
      (w : PhaseSpace d),
      ‖iteratedFDeriv ℝ j (kineticFourierExponent (smallJumpMeasure0 α κ) 1) w‖ ≤
        C * hκ.κ₁ * (‖w‖ ^ j + 1) := by
  let J₂ : ℝ := ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ (2 - (d + α : ℝ))
  have hJ₂_nn : 0 ≤ J₂ := setIntegral_nonneg measurableSet_closedBall fun x _ ↦
    Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨2 ^ (2 * j + 1) * (J₂ + 1), by positivity, fun {κ} hκ w ↦ ?_⟩
  have ⟨_, hiter⟩ := contDiff_and_iteratedFDeriv_kineticFourierExponent_smallJump hd hα2 hκ
  have ⟨_, hψ_iter⟩ := contDiff_and_iteratedFDeriv_kineticLevyExponent_smallJump hd hα2 hκ
  have hint_sq := integrable_norm_sq_smallJumpMeasure0 hd hα2 hκ
  have hκ₁_pos : 0 < hκ.κ₁ := lt_of_lt_of_le hκ.κ₀_pos hκ.κ₀_le_κ₁
  let I₂ : ℝ := ∫ x, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ)
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun x ↦ sq_nonneg ‖x‖
  have hI₂_le : I₂ ≤ hκ.κ₁ * J₂ := by
    have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (if x = 0 then 0 else κ x * ‖x‖ ^ (-(d + α : ℝ)))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hκ.measurable_κ.mul (continuous_norm.measurable.pow_const _)))
    have hsq' := hint_sq
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      restrict_withDensity measurableSet_closedBall,
      integrable_withDensity_iff hmeas_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq'
    dsimp [I₂, J₂]
    rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall,
      ← integral_const_mul]
    refine setIntegral_mono_on (hsq'.congr (ae_of_all _ fun x ↦ mul_comm _ _))
      ((integrableOn_rpow_norm_closedBall_one hd hα2).const_mul hκ.κ₁)
      measurableSet_closedBall fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · simp only [hx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        smul_zero]
      exact mul_nonneg hκ₁_pos.le (Real.rpow_nonneg le_rfl _)
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [ite_eq_right hx0, ENNReal.toReal_ofReal (mul_nonneg
        (hκ.κ₀_pos.le.trans (hκ.lower x)) (Real.rpow_nonneg hx_pos.le _)), smul_eq_mul]
      calc (κ x * ‖x‖ ^ (-(d + α : ℝ))) * ‖x‖ ^ 2
          = κ x * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (-(d + α : ℝ))) := by rw [Real.rpow_two]; ring
        _ = κ x * ‖x‖ ^ (2 - (d + α : ℝ)) := by rw [← Real.rpow_add hx_pos]; ring_nf
        _ ≤ hκ.κ₁ * ‖x‖ ^ (2 - (d + α : ℝ)) :=
            mul_le_mul_of_nonneg_right (hκ.upper x) (Real.rpow_nonneg hx_pos.le _)
  rw [hiter j w]
  have hle_int : ‖∫ s in (0 : ℝ)..1,
      (iteratedFDeriv ℝ j (kineticLevyExponent (smallJumpMeasure0 α κ))
        (s • phasePos w + phaseVel w)).compContinuousLinearMap
        (fun _ ↦ s • phasePosCLM d + phaseVelCLM d)‖ ≤
      (2 ^ (2 * j + 1) * (J₂ + 1) * hκ.κ₁ * (‖w‖ ^ j + 1)) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hL_norm : ‖s • phasePosCLM d + phaseVelCLM d‖ ≤ 2 := by
      calc ‖s • phasePosCLM d + phaseVelCLM d‖
          ≤ ‖s • phasePosCLM d‖ + ‖phaseVelCLM d‖ := norm_add_le _ _
        _ = |s| * ‖phasePosCLM d‖ + ‖phaseVelCLM d‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * 1 + 1 := by
            rw [abs_of_pos hs.1]
            exact add_le_add (mul_le_mul hs.2 (norm_phasePosCLM_le d) (norm_nonneg _) zero_le_one)
              (norm_phaseVelCLM_le d)
        _ = 2 := by norm_num
    rw [hψ_iter j]
    have hψj : ‖∫ x, iteratedFDeriv ℝ j (smallJumpIntegrand x) (s • phasePos w + phaseVel w)
        ∂(smallJumpMeasure0 α κ)‖ ≤
        ∫ x, 2 * (‖s • phasePos w + phaseVel w‖ ^ j + 1) * ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ) := by
      refine norm_integral_le_of_norm_le (hint_sq.const_mul _) ?_
      filter_upwards [smallJumpMeasure0_ae_norm_le_one α κ] with x hx
      exact norm_iteratedFDeriv_smallJumpIntegrand_le hx hj _
    rw [integral_const_mul] at hψj
    have hsw : ‖s • phasePos w + phaseVel w‖ ≤ 2 * ‖w‖ := by
      calc ‖s • phasePos w + phaseVel w‖
          ≤ ‖s • phasePos w‖ + ‖phaseVel w‖ := norm_add_le _ _
        _ = |s| * ‖phasePos w‖ + ‖phaseVel w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖w‖ + ‖w‖ := by
            rw [abs_of_pos hs.1]
            exact add_le_add (mul_le_mul hs.2 (norm_phasePos_le w) (norm_nonneg _) zero_le_one)
              (norm_phaseVel_le w)
        _ = 2 * ‖w‖ := by ring
    have hsw_pow : ‖s • phasePos w + phaseVel w‖ ^ j + 1 ≤ 2 ^ j * (‖w‖ ^ j + 1) := by
      have h1 : ‖s • phasePos w + phaseVel w‖ ^ j ≤ (2 * ‖w‖) ^ j :=
        pow_le_pow_left₀ (norm_nonneg _) hsw j
      rw [mul_pow] at h1
      have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      linarith
    have hprod : ∏ _ : Fin j, ‖s • phasePosCLM d + phaseVelCLM d‖ ≤ ∏ _ : Fin j, (2 : ℝ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hL_norm j
    have h2pow : (2 : ℝ) ^ (2 * j + 1) = 2 * 2 ^ j * 2 ^ j := by
      rw [pow_add, pow_one, two_mul, pow_add]; ring
    calc ‖∫ x, iteratedFDeriv ℝ j (smallJumpIntegrand x) (s • phasePos w + phaseVel w)
            ∂(smallJumpMeasure0 α κ)‖ *
          ∏ _ : Fin j, ‖s • phasePosCLM d + phaseVelCLM d‖
        ≤ (2 * (‖s • phasePos w + phaseVel w‖ ^ j + 1) * I₂) * ∏ _ : Fin j, (2 : ℝ) :=
          mul_le_mul hψj hprod (by positivity) (by positivity)
      _ ≤ (2 * (2 ^ j * (‖w‖ ^ j + 1)) * (hκ.κ₁ * (J₂ + 1))) * 2 ^ j := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 2 * (‖s • phasePos w + phaseVel w‖ ^ j + 1) ≤ 2 * (2 ^ j * (‖w‖ ^ j + 1)) :=
            by linarith
          have h2 : I₂ ≤ hκ.κ₁ * (J₂ + 1) := hI₂_le.trans (by nlinarith [hκ₁_pos])
          exact mul_le_mul h1 h2 hI₂_nn (by positivity)
      _ = 2 ^ (2 * j + 1) * (J₂ + 1) * hκ.κ₁ * (‖w‖ ^ j + 1) := by
          rw [h2pow]; ring
  simpa only [sub_zero, abs_one, mul_one] using hle_int

/-- Case-1 counterexample to the literal $j = 0$ bound in `\label{eq20}`
(`Heat-Kernel-Estimate-11.18.tex:554-557`): for every $d \ge 1$, $\alpha \in (0, 2)$, and
`IsStableLikeKernel κ`, no constant $C \in \mathbb{R}$ satisfies
$\|\phi_{\nu^{(0)}}(1, w)\| \le C \kappa_1 (\|w\|^0 + 1)$ for all $w \in \mathbb{R}^{2d}$; the
sharp corrected $j = 0$ bound is `norm_kineticFourierExponent_smallJump_le` with $\|w\|^2 + 1$. -/
theorem not_exists_norm_kineticFourierExponent_smallJump_le_zero {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {κ : EuclideanSpace ℝ (Fin d) → ℝ} (hκ : IsStableLikeKernel κ) :
    ¬ ∃ C : ℝ, ∀ w : PhaseSpace d,
      ‖kineticFourierExponent (smallJumpMeasure0 α κ) 1 w‖ ≤ C * hκ.κ₁ * (‖w‖ ^ 0 + 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨c', hc'_pos, hc'⟩ := re_kineticFourierExponent_smallJump_ge hd hα0 hα2
  have hc'κ₀_pos : 0 < c' * hκ.κ₀ := mul_pos hc'_pos hκ.κ₀_pos
  let A : ℝ := max (2 * C * hκ.κ₁ / (c' * hκ.κ₀) + 1) 1
  have hA_ge_one : 1 ≤ A := le_max_right _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge_one
  let R : ℝ := A ^ α⁻¹
  have hR_ge_one : 1 ≤ R := Real.one_le_rpow hA_ge_one (inv_nonneg.2 hα0.le)
  have hR_nonneg : 0 ≤ R := zero_le_one.trans hR_ge_one
  have hR_rpow_alpha : R ^ α = A := by
    dsimp [R]
    rw [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hR_alpha_le_sq : R ^ α ≤ R ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast R 2]
    exact Real.rpow_le_rpow_of_exponent_le hR_ge_one (by exact_mod_cast hα2.le)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let w : PhaseSpace d := phaseVec (R • e₀) 0
  have hw_norm : ‖w‖ = R := by
    change ‖phaseInlLI d (R • e₀)‖ = R
    rw [(phaseInlLI d).norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_nonneg, he₀_norm,
      mul_one]
  have hmin : min (‖w‖ ^ 2) (‖w‖ ^ α) = A := by
    rw [hw_norm, min_eq_right hR_alpha_le_sq, hR_rpow_alpha]
  have hlow : c' * hκ.κ₀ * A ≤ ‖kineticFourierExponent (smallJumpMeasure0 α κ) 1 w‖ := by
    calc c' * hκ.κ₀ * A
        = c' * hκ.κ₀ * min (‖w‖ ^ 2) (‖w‖ ^ α) := by rw [hmin]
      _ ≤ (kineticFourierExponent (smallJumpMeasure0 α κ) 1 w).re := hc' hκ w
      _ ≤ ‖kineticFourierExponent (smallJumpMeasure0 α κ) 1 w‖ := Complex.re_le_norm _
  have hup : ‖kineticFourierExponent (smallJumpMeasure0 α κ) 1 w‖ ≤ 2 * C * hκ.κ₁ := by
    have hCw := hC w
    rw [pow_zero] at hCw
    linarith [show C * hκ.κ₁ * (1 + 1) = 2 * C * hκ.κ₁ by ring]
  have hA_gt : 2 * C * hκ.κ₁ / (c' * hκ.κ₀) < A :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hmul_gt : 2 * C * hκ.κ₁ < c' * hκ.κ₀ * A := by
    rw [div_lt_iff₀ hc'κ₀_pos] at hA_gt
    linarith
  linarith

/-- Concrete Case-1 counterexample to `\label{eq20}` at $j = 0$ for $d = 1$, $\alpha = 1$, and
the canonical isotropic kernel $\kappa \equiv 1$ (`isStableLikeKernel_const_one`). -/
theorem not_exists_norm_kineticFourierExponent_smallJump_const_one_le_zero :
    ¬ ∃ C : ℝ, ∀ w : PhaseSpace 1,
      ‖kineticFourierExponent (smallJumpMeasure0 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 1)) 1 w‖ ≤
        C * (‖w‖ ^ 0 + 1) := by
  rintro ⟨C, hC⟩
  refine not_exists_norm_kineticFourierExponent_smallJump_le_zero
    (d := 1) le_rfl (α := 1) zero_lt_one one_lt_two
    (isStableLikeKernel_const_one (d := 1) le_rfl) ⟨C, fun w ↦ ?_⟩
  rw [show (isStableLikeKernel_const_one (d := 1) le_rfl).κ₁ = 1 from rfl, mul_one]
  exact hC w

end SmoothnessAndBounds

end Papers.arxiv_2410_18614
