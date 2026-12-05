module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.BallisticPoincare
public import Papers.arxiv_2411_11415.DefectiveAsymptoticLSI
public import Papers.arxiv_2411_11415.LowerBound
public import Papers.arxiv_2411_11415.TighteningVariance

/-!
# Upper Bound and Main Ballistic Log-Sobolev Equals PL Theorem

This module completes Steps 2–5 of `Theorem~\ref{thm:upper_bound}` (`main.tex:1018–1223`) and
establishes `Theorem~\ref{thm:upper_bound}` (`main.tex:956–967`) and `Theorem~\ref{thm:main}`
(`main.tex:134–146`) of Chewi and Stromme (2024, `arXiv:2411.11415`) under standard Lean axioms:

* `defectiveLogSobolevInequality_gibbsMeasure_asymptotic`: for $f \in C^2(E)$ with unique
  minimizer, $\cpl(f) < \infty$, $\Delta f \le L_0 + L_1 \|\nabla f\|^2$, scale $A \ge 1$, and
  small $t > 0$, $\mu_t \propto e^{-f/t}$ satisfies a $(C(A, t), D(A, t))$-defective log-Sobolev
  inequality with $C(A, t) / t \to \cpl(f) + O(A^{-2})$ and $D(A, t) \to O(A^{-2})$ as
  $t \to 0^+$.
* `limsup_inv_mul_logSobolevConstant_le_plConstant` (`Theorem~\ref{thm:upper_bound}`):
  $\limsup_{t \to 0^+} t^{-1} \cls(\mu_t) \le \cpl(f)$.
* `hasBallisticLogSobolevLimit_of_pl`, `hasBallisticLogSobolevLimit_iff_plConstant_lt_top`, and
  `ballisticLogSobolevConstant_eq_plConstant` (`Theorem~\ref{thm:main}`): the ballistic
  log-Sobolev limit exists in $\mathbb{R}$ if and only if $\cpl(f) < \infty$, and equals
  $\cpl(f)$.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section AsymptoticDefectiveLSI

private lemma norm_gradient_eq_norm_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) (x : E) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma isSymmetric_hessianOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (TauCeti.hessianOperator f x).toLinearMap.IsSymmetric := fun u v ↦ by
  have hsa := (hf.contDiffAt (x := x)).isSelfAdjoint_hessianOperator
  simpa [hsa.adjoint_eq] using
    (ContinuousLinearMap.adjoint_inner_right (TauCeti.hessianOperator f x) u v).symm

private lemma integrable_of_continuous_hasCompactSupport_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {u g : E → ℝ} (hucs : HasCompactSupport u) (hg : Continuous g)
    (hzero : ∀ x : E, u x = 0 → gradient u x = 0 → fderiv ℝ u x = 0 → g x = 0) :
    Integrable g μ := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hucs.isCompact fun x hx ↦ ?_)
  by_contra hnot
  have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hu0 : u x = 0 := hev.eq_of_nhds
  have hfd0 : fderiv ℝ u x = 0 := by rw [hev.fderiv_eq]; simp
  have hgu0 : gradient u x = 0 := by rw [gradient, hfd0, map_zero]
  exact hx (hzero x hu0 hgu0 hfd0)

private lemma asymptotic_pointwise_inner_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hpl : plConstant f < ⊤)
    (hf0 : f 0 = 0) (hgrad0 : gradient f 0 = 0) (hinf0 : sInf (Set.range f) = 0)
    {H_inv : E →L[ℝ] E} (hH_inv_symm : H_inv.toLinearMap.IsSymmetric)
    (hH_invH : ∀ v : E, H_inv (TauCeti.hessianOperator f 0 v) = v)
    (hH_inv_nn : ∀ v : E, 0 ≤ ⟪v, H_inv v⟫_ℝ)
    (hH_inv_ub : ∀ v : E, ⟪v, H_inv v⟫_ℝ ≤ (plConstant f).toReal * ‖v‖ ^ 2)
    {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t)
    {ζ : E → ℝ} (hζ01 : ∀ x : E, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ0 : ∀ x : E, 2 * (A * Real.sqrt t) ≤ ‖x‖ → ζ x = 0)
    (u : E → ℝ) (x : E) :
    let cpl := (plConstant f).toReal
    let r₀ := A * Real.sqrt t
    let ρ := hessianModulus f 0 (3 * r₀)
    let v := gradient u x - (u x / (2 * t)) • gradient f x
    2 * t * ⟪v, H_inv v⟫_ℝ + t⁻¹ * (f x * u x ^ 2) ≤
      2 * t * cpl * ‖fderiv ℝ u x‖ ^ 2 -
        2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
        2 * cpl * ((1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) +
        t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
        cpl * t⁻¹ * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) +
        ((27 / 2) * ρ * A ^ 2) * u x ^ 2 := by
  intro cpl r₀ ρ v
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hρ_nn : 0 ≤ ρ := hessianModulus_nonneg hf 0 (by positivity)
  have hζ_nn : 0 ≤ ζ x := (hζ01 x).1
  have h1ζ_nn : 0 ≤ 1 - ζ x := sub_nonneg.mpr (hζ01 x).2
  have hv_in :
      ⟪v, H_inv v⟫_ℝ =
        ⟪gradient u x, H_inv (gradient u x)⟫_ℝ -
          (u x / t) * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ +
          (u x ^ 2 / (4 * t ^ 2)) * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ := by
    dsimp [v]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial]
    have hsym : ⟪gradient u x, H_inv (gradient f x)⟫_ℝ =
        ⟪gradient f x, H_inv (gradient u x)⟫_ℝ :=
      (hH_inv_symm (gradient u x) (gradient f x)).symm.trans (real_inner_comm _ _)
    rw [hsym]; field_simp [ht.ne']; ring
  have hv_norm :
      ‖v‖ ^ 2 =
        ‖gradient u x‖ ^ 2 - (u x / t) * ⟪gradient f x, gradient u x⟫_ℝ +
          (u x ^ 2 / (4 * t ^ 2)) * ‖gradient f x‖ ^ 2 := by
    dsimp [v]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs,
      real_inner_comm (gradient u x) (gradient f x)]
    field_simp [ht.ne']; ring
  have hv_split :
      2 * t * ⟪v, H_inv v⟫_ℝ ≤
        2 * t * cpl * ‖fderiv ℝ u x‖ ^ 2 -
          2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
          2 * cpl * ((1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) +
          (1 / (2 * t)) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
          (cpl / (2 * t)) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) := by
    have h1 : 2 * t * ⟪v, H_inv v⟫_ℝ =
        2 * t * (ζ x * ⟪v, H_inv v⟫_ℝ) +
          2 * t * ((1 - ζ x) * ⟪v, H_inv v⟫_ℝ) := by ring
    have h2 : 2 * t * ((1 - ζ x) * ⟪v, H_inv v⟫_ℝ) ≤
        2 * t * ((1 - ζ x) * (cpl * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hH_inv_ub v) h1ζ_nn) (by positivity)
    have h4 : 2 * t * (ζ x * ⟪gradient u x, H_inv (gradient u x)⟫_ℝ) +
        2 * t * cpl * ((1 - ζ x) * ‖gradient u x‖ ^ 2) ≤
        2 * t * cpl * ‖gradient u x‖ ^ 2 := by
      calc 2 * t * (ζ x * ⟪gradient u x, H_inv (gradient u x)⟫_ℝ) +
            2 * t * cpl * ((1 - ζ x) * ‖gradient u x‖ ^ 2)
          ≤ 2 * t * (ζ x * (cpl * ‖gradient u x‖ ^ 2)) +
              2 * t * cpl * ((1 - ζ x) * ‖gradient u x‖ ^ 2) := by
            gcongr; exact hH_inv_ub (gradient u x)
        _ = 2 * t * cpl * ‖gradient u x‖ ^ 2 := by ring
    rw [hv_in] at h1 h2 ⊢
    rw [hv_norm] at h2
    rw [← norm_gradient_eq_norm_fderiv u x]
    have heq_in :
        2 * t * (ζ x * (⟪gradient u x, H_inv (gradient u x)⟫_ℝ -
          u x / t * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ +
          u x ^ 2 / (4 * t ^ 2) * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ)) =
          2 * t * (ζ x * ⟪gradient u x, H_inv (gradient u x)⟫_ℝ) -
            2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) +
            1 / (2 * t) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) := by
      field_simp [ht.ne']; ring
    have heq_out :
        2 * t * ((1 - ζ x) * (cpl * (‖gradient u x‖ ^ 2 -
          u x / t * ⟪gradient f x, gradient u x⟫_ℝ +
          u x ^ 2 / (4 * t ^ 2) * ‖gradient f x‖ ^ 2))) =
          2 * t * cpl * ((1 - ζ x) * ‖gradient u x‖ ^ 2) -
            2 * cpl * ((1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) +
            cpl / (2 * t) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) := by
      field_simp [ht.ne']; ring
    linarith only [h1, h2, h4, heq_in, heq_out]
  have hsmall_f :
      t⁻¹ * (ζ x * (f x * u x ^ 2)) ≤
        (1 / (2 * t)) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
          ((27 / 2) * ρ * A ^ 2) * u x ^ 2 := by
    rcases eq_or_lt_of_le hζ_nn with hζ_eq0 | hζ_pos
    · rw [← hζ_eq0]
      simp only [zero_mul, mul_zero]
      positivity
    · have hx_lt : ‖x‖ < 2 * r₀ := by
        by_contra hge; push Not at hge; linarith only [hζ_pos, hζ0 x hge]
      have hx_ball : x ∈ Metric.ball (0 : E) (3 * r₀) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith only [hx_lt, hr₀]
      have hsf := small_scale_f_le_inner_H_inv_grad hf hf0 hgrad0 hH_inv_symm
        hH_invH hH_inv_nn hr₀ hx_ball
      have hmul := mul_le_mul_of_nonneg_left hsf (show 0 ≤ t⁻¹ * ζ x * u x ^ 2 by positivity)
      have hA_sq : r₀ ^ 2 / t = A ^ 2 := by
        dsimp [r₀]; rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']
      have hrem : t⁻¹ * ζ x * u x ^ 2 * ((27 / 2) * ρ * r₀ ^ 2) ≤
          ((27 / 2) * ρ * A ^ 2) * u x ^ 2 := by
        have h1 : t⁻¹ * ζ x * u x ^ 2 * ((27 / 2) * ρ * r₀ ^ 2) =
            ζ x * ((27 / 2) * ρ * (r₀ ^ 2 / t) * u x ^ 2) := by ring
        rw [h1, hA_sq]
        exact (mul_le_mul_of_nonneg_right (hζ01 x).2
          (by positivity : 0 ≤ (27 / 2) * ρ * A ^ 2 * u x ^ 2)).trans_eq (by ring)
      have hid_l : t⁻¹ * ζ x * u x ^ 2 * f x = t⁻¹ * (ζ x * (f x * u x ^ 2)) := by ring
      have hid_r :
          t⁻¹ * ζ x * u x ^ 2 * ((1 / 2) * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ) =
            (1 / (2 * t)) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) := by ring
      linarith only [hmul, hrem, hid_l, hid_r]
  have hpl_f :
      t⁻¹ * ((1 - ζ x) * (f x * u x ^ 2)) ≤
        (cpl / (2 * t)) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) := by
    have hpl_x := sub_sInf_le_half_plConstant_mul_norm_gradient_sq hpl.ne x
    rw [hinf0, sub_zero] at hpl_x
    have hmul := mul_le_mul_of_nonneg_left hpl_x
      (show 0 ≤ t⁻¹ * (1 - ζ x) * u x ^ 2 by positivity)
    have hid_l : t⁻¹ * (1 - ζ x) * u x ^ 2 * f x =
        t⁻¹ * ((1 - ζ x) * (f x * u x ^ 2)) := by ring
    have hid_r : t⁻¹ * (1 - ζ x) * u x ^ 2 * (cpl / 2 * ‖gradient f x‖ ^ 2) =
        (cpl / (2 * t)) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) := by
      dsimp [cpl]; ring
    linarith only [hmul, hid_l, hid_r]
  have hsplit_f : t⁻¹ * (f x * u x ^ 2) =
      t⁻¹ * (ζ x * (f x * u x ^ 2)) + t⁻¹ * ((1 - ζ x) * (f x * u x ^ 2)) := by ring
  have hcomb_1 :
      (1 / (2 * t)) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
        (1 / (2 * t)) * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) =
        t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) := by
    field_simp [ht.ne']; ring
  have hcomb_2 :
      (cpl / (2 * t)) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) +
        (cpl / (2 * t)) * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) =
        cpl * t⁻¹ * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) := by
    field_simp [ht.ne']; ring
  linarith only [hv_split, hsmall_f, hpl_f, hsplit_f, hcomb_1, hcomb_2]

private def asympM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x₀ : E) (L₀ L₁ A t : ℝ) : ℝ :=
  (plConstant f).toReal * L₁ +
    (plConstant f).toReal ^ 3 *
      (L₀ + 4 * radialCutoffConst * (‖TauCeti.hessianOperator f x₀‖ +
        hessianModulus f x₀ (3 * (A * Real.sqrt t)))) / (A ^ 2 * t)

private def asympC {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x₀ : E) (L₀ L₁ A t : ℝ) : ℝ :=
  (plConstant f).toReal * t + asympM f x₀ L₀ L₁ A t * (2 * t ^ 2 / (1 - 2 * L₁ * t))

private def asympD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (x₀ : E) (L₀ L₁ A t : ℝ) : ℝ :=
  asympM f x₀ L₀ L₁ A t * (2 * L₀ * t / (1 - 2 * L₁ * t)) +
    (27 / 2) * hessianModulus f x₀ (3 * (A * Real.sqrt t)) * A ^ 2 +
    (Module.finrank ℝ E : ℝ) * (plConstant f).toReal *
      hessianModulus f x₀ (3 * (A * Real.sqrt t)) +
    |Real.log (gibbsPartition f t / gaussianHessianPartition (TauCeti.hessianOperator f x₀) t)|

private lemma asymptotic_pointwise_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0) (hgrad0 : gradient f 0 = 0) (hinf0 : sInf (Set.range f) = 0)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t)
    {H_inv : E →L[ℝ] E} (hH_inv_norm : ‖H_inv‖ ≤ (plConstant f).toReal)
    (htr_M : ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (M : E →L[ℝ] E),
      ∑ i, ⟪b i, H_inv (M (b i))⟫_ℝ ≤
        Module.finrank ℝ E + Module.finrank ℝ E * (plConstant f).toReal *
          ‖M - TauCeti.hessianOperator f 0‖)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {ζ : E → ℝ} (hζ01 : ∀ x : E, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ1 : ∀ x : E, ‖x‖ ≤ A * Real.sqrt t → ζ x = 1)
    (hζ0 : ∀ x : E, 2 * (A * Real.sqrt t) ≤ ‖x‖ → ζ x = 0)
    (hgradζ_in : ∀ x : E, ‖x‖ < A * Real.sqrt t → gradient ζ x = 0)
    (hgradζ_out : ∀ x : E, 2 * (A * Real.sqrt t) < ‖x‖ → gradient ζ x = 0)
    (hgradζ_bd : ∀ x : E, ‖gradient ζ x‖ ≤ radialCutoffConst / (A * Real.sqrt t))
    (u : E → ℝ) (x : E) :
    let cpl := (plConstant f).toReal
    let d : ℝ := Module.finrank ℝ E
    let r₀ := A * Real.sqrt t
    let ρ := hessianModulus f 0 (3 * r₀)
    let M := asympM f 0 L₀ L₁ A t
    let trH := ∑ i : Fin (Module.finrank ℝ E), ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ
    (ζ x * trH - d) * u x ^ 2 +
      (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) * u x ^ 2 +
      cpl * ((1 - ζ x) * Δ f x * u x ^ 2) ≤
      (d * cpl * ρ) * u x ^ 2 + M * (‖gradient f x‖ ^ 2 * u x ^ 2) := by
  intro cpl d r₀ ρ M trH
  let H := TauCeti.hessianOperator f 0
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hρ_nn : 0 ≤ ρ := hessianModulus_nonneg hf 0 (by positivity)
  have hqg_one : ∀ y : E, r₀ ≤ ‖y‖ → 1 ≤ (cpl ^ 2 / r₀ ^ 2) * ‖gradient f y‖ ^ 2 := fun y hy ↦ by
    have hqg := quadratic_growth_unique_minimizer hf hbdd hpl huniq y
    rw [sub_zero, hf0, sub_zero] at hqg
    have hpl_y := sub_sInf_le_half_plConstant_mul_norm_gradient_sq hpl.ne y
    rw [hinf0, sub_zero] at hpl_y
    have hr2 : r₀ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hr₀.le hy 2
    have h1 : (1 / (2 * cpl)) * r₀ ^ 2 ≤ (cpl / 2) * ‖gradient f y‖ ^ 2 := by
      have h2 : (1 / (2 * cpl)) * r₀ ^ 2 ≤ (1 / (2 * cpl)) * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      dsimp [cpl] at h2 ⊢; linarith only [hqg, hpl_y, h2]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * cpl) / r₀ ^ 2 by positivity)
    have hl : (2 * cpl) / r₀ ^ 2 * ((1 / (2 * cpl)) * r₀ ^ 2) = 1 := by
      field_simp [hcpl.ne', hr₀.ne']
    have hr : (2 * cpl) / r₀ ^ 2 * ((cpl / 2) * ‖gradient f y‖ ^ 2) =
        (cpl ^ 2 / r₀ ^ 2) * ‖gradient f y‖ ^ 2 := by field_simp
    linarith only [hmul, hl, hr]
  have h1 : ζ x * trH - d ≤ d * cpl * ρ := by
    rcases eq_or_lt_of_le (hζ01 x).1 with hζ_eq0 | hζ_pos
    · rw [← hζ_eq0, zero_mul, zero_sub]
      linarith only [show 0 ≤ d by positivity, show 0 ≤ d * cpl * ρ by positivity]
    · have hx_lt : ‖x‖ < 2 * r₀ := by
        by_contra hge; push Not at hge; linarith only [hζ_pos, hζ0 x hge]
      have hx_ball : x ∈ Metric.ball (0 : E) (3 * r₀) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith only [hx_lt, hr₀]
      have htr_ub := htr_M b (TauCeti.hessianOperator f x)
      have hmod_le := norm_hessianOperator_sub_le_hessianModulus hf hx_ball
      have htr_bd : trH ≤ d + d * cpl * ρ := by
        have hmul : d * cpl * ‖TauCeti.hessianOperator f x - H‖ ≤ d * cpl * ρ :=
          mul_le_mul_of_nonneg_left hmod_le (by positivity)
        dsimp [trH, H, d, cpl, ρ] at htr_ub hmul ⊢; linarith only [htr_ub, hmul]
      have hbd_nn : 0 ≤ d + d * cpl * ρ := by positivity
      calc ζ x * trH - d ≤ ζ x * (d + d * cpl * ρ) - d :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left htr_bd hζ_pos.le) d
        _ ≤ 1 * (d + d * cpl * ρ) - d :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right (hζ01 x).2 hbd_nn) d
        _ = d * cpl * ρ := by ring
  have h2 :
      ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ ≤
        (4 * cpl ^ 3 * radialCutoffConst * (‖H‖ + ρ) / (A ^ 2 * t)) *
          ‖gradient f x‖ ^ 2 := by
    rcases lt_or_ge ‖x‖ r₀ with hx_in | hx_ge
    · rw [hgradζ_in x hx_in, inner_zero_left, inner_zero_left, mul_zero, sub_self]
      have := radialCutoffConst_nonneg; positivity
    · rcases lt_or_ge (2 * r₀) ‖x‖ with hx_out | hx_le
      · rw [hgradζ_out x hx_out, inner_zero_left, inner_zero_left, mul_zero, sub_self]
        have := radialCutoffConst_nonneg; positivity
      · have hx_ball : x ∈ Metric.ball (0 : E) (3 * r₀) := by
          rw [Metric.mem_ball, dist_zero_right]; linarith only [hx_le, hr₀]
        have htay := norm_gradient_sub_hessianOperator_le hf hgrad0 hx_ball
        rw [sub_zero] at htay
        have hgf_bd : ‖gradient f x‖ ≤ (‖H‖ + ρ) * (2 * r₀) := by
          have htri : ‖gradient f x‖ ≤ ‖H x‖ + ‖gradient f x - H x‖ := by
            simpa [sub_eq_add_neg] using norm_add_le (H x) (gradient f x - H x)
          have hHx : ‖H x‖ ≤ ‖H‖ * ‖x‖ := ContinuousLinearMap.le_opNorm H x
          have h1' : ‖gradient f x‖ ≤ (‖H‖ + ρ) * ‖x‖ := by
            dsimp [H, ρ] at htri hHx htay ⊢; linarith only [htri, hHx, htay]
          exact h1'.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))
        have ha : |⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ| ≤
            (radialCutoffConst / r₀) * (cpl * ‖gradient f x‖) := by
          calc |⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ|
              ≤ ‖gradient ζ x‖ * ‖H_inv (gradient f x)‖ := abs_real_inner_le_norm _ _
            _ ≤ (radialCutoffConst / r₀) * (‖H_inv‖ * ‖gradient f x‖) :=
                mul_le_mul (hgradζ_bd x) (ContinuousLinearMap.le_opNorm H_inv _)
                  (norm_nonneg _) (div_nonneg radialCutoffConst_nonneg hr₀.le)
            _ ≤ (radialCutoffConst / r₀) * (cpl * ‖gradient f x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hH_inv_norm (norm_nonneg _))
                  (div_nonneg radialCutoffConst_nonneg hr₀.le)
        have hb : |cpl * ⟪gradient ζ x, gradient f x⟫_ℝ| ≤
            (radialCutoffConst / r₀) * (cpl * ‖gradient f x‖) := by
          rw [abs_mul, abs_of_pos hcpl]
          calc cpl * |⟪gradient ζ x, gradient f x⟫_ℝ|
              ≤ cpl * (‖gradient ζ x‖ * ‖gradient f x‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hcpl.le
            _ ≤ cpl * ((radialCutoffConst / r₀) * ‖gradient f x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hgradζ_bd x) (norm_nonneg _)) hcpl.le
            _ = (radialCutoffConst / r₀) * (cpl * ‖gradient f x‖) := by ring
        have hdiff_bd :
            ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ ≤
              4 * cpl * radialCutoffConst * (‖H‖ + ρ) := by
          have hcs :
              ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ ≤
                |⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ| +
                  |cpl * ⟪gradient ζ x, gradient f x⟫_ℝ| := by
            linarith only [le_abs_self ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ,
              neg_le_abs (cpl * ⟪gradient ζ x, gradient f x⟫_ℝ)]
          have hmul :
              2 * ((radialCutoffConst / r₀) * (cpl * ‖gradient f x‖)) ≤
                2 * ((radialCutoffConst / r₀) * (cpl * ((‖H‖ + ρ) * (2 * r₀)))) := by
            gcongr; exact div_nonneg radialCutoffConst_nonneg hr₀.le
          have heq :
              2 * ((radialCutoffConst / r₀) * (cpl * ((‖H‖ + ρ) * (2 * r₀)))) =
                4 * cpl * radialCutoffConst * (‖H‖ + ρ) := by
            field_simp [hr₀.ne']; ring
          linarith only [hcs, ha, hb, hmul, heq]
        have hA_sq : r₀ ^ 2 = A ^ 2 * t := by
          dsimp [r₀]; rw [mul_pow, Real.sq_sqrt ht.le]
        have hmul := mul_le_mul hdiff_bd (hqg_one x hx_ge) zero_le_one
          (mul_nonneg (mul_nonneg (by positivity) radialCutoffConst_nonneg) (by positivity))
        have hid :
            (4 * cpl * radialCutoffConst * (‖H‖ + ρ)) *
                ((cpl ^ 2 / r₀ ^ 2) * ‖gradient f x‖ ^ 2) =
              (4 * cpl ^ 3 * radialCutoffConst * (‖H‖ + ρ) / (A ^ 2 * t)) *
                ‖gradient f x‖ ^ 2 := by
          rw [hA_sq]; ring
        linarith only [hmul, hid]
  have h3 : cpl * ((1 - ζ x) * Δ f x) ≤
      (cpl * L₁ + cpl ^ 3 * L₀ / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2 := by
    rcases le_or_gt ‖x‖ r₀ with hx_in | hx_out
    · rw [hζ1 x hx_in, sub_self, zero_mul, mul_zero]; positivity
    · have h1ζ_nn : 0 ≤ 1 - ζ x := sub_nonneg.mpr (hζ01 x).2
      have h1ζ_le : 1 - ζ x ≤ 1 := by linarith only [(hζ01 x).1]
      have hlap_x := hlap x
      have hrhs_nn : 0 ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2 := by positivity
      have hlap_bd : (1 - ζ x) * Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2 := by
        calc (1 - ζ x) * Δ f x ≤ (1 - ζ x) * (L₀ + L₁ * ‖gradient f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlap_x h1ζ_nn
          _ ≤ 1 * (L₀ + L₁ * ‖gradient f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1ζ_le hrhs_nn
          _ = L₀ + L₁ * ‖gradient f x‖ ^ 2 := one_mul _
      have hA_sq : r₀ ^ 2 = A ^ 2 * t := by
        dsimp [r₀]; rw [mul_pow, Real.sq_sqrt ht.le]
      have hqg := hqg_one x hx_out.le
      rw [hA_sq] at hqg
      have hmul1 : cpl * ((1 - ζ x) * Δ f x) ≤ cpl * (L₀ + L₁ * ‖gradient f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlap_bd hcpl.le
      have hmul2 : cpl * L₀ ≤ (cpl ^ 3 * L₀ / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2 := by
        calc cpl * L₀ = (cpl * L₀) * 1 := (mul_one _).symm
          _ ≤ (cpl * L₀) * ((cpl ^ 2 / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hqg (by positivity)
          _ = (cpl ^ 3 * L₀ / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2 := by ring
      linarith only [hmul1, hmul2]
  have hsum :
      (ζ x * trH - d) +
        (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) +
        cpl * ((1 - ζ x) * Δ f x) ≤
        d * cpl * ρ + M * ‖gradient f x‖ ^ 2 := by
    have hM_mul : M * ‖gradient f x‖ ^ 2 =
        (4 * cpl ^ 3 * radialCutoffConst * (‖H‖ + ρ) / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2 +
          (cpl * L₁ + cpl ^ 3 * L₀ / (A ^ 2 * t)) * ‖gradient f x‖ ^ 2 := by
      dsimp [M, asympM]; ring
    linarith only [h1, h2, h3, hM_mul]
  have hmul := mul_le_mul_of_nonneg_right hsum (sq_nonneg (u x))
  linarith only [hmul]

private lemma asymptotic_unit_entropy_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0) (hf0 : f 0 = 0)
    (hgrad0 : gradient f 0 = 0) (hinf0 : sInf (Set.range f) = 0)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t) (ht_small : t < (4 * L₁)⁻¹)
    {H_inv : E →L[ℝ] E} (hH_inv_symm : H_inv.toLinearMap.IsSymmetric)
    (hHH_inv : ∀ v : E, TauCeti.hessianOperator f 0 (H_inv v) = v)
    (hH_invH : ∀ v : E, H_inv (TauCeti.hessianOperator f 0 v) = v)
    (hH_inv_nn : ∀ v : E, 0 ≤ ⟪v, H_inv v⟫_ℝ)
    (hH_inv_ub : ∀ v : E, ⟪v, H_inv v⟫_ℝ ≤ (plConstant f).toReal * ‖v‖ ^ 2)
    (hH_inv_norm : ‖H_inv‖ ≤ (plConstant f).toReal)
    (htr_M : ∀ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (M : E →L[ℝ] E),
      ∑ i, ⟪b i, H_inv (M (b i))⟫_ℝ ≤
        Module.finrank ℝ E + Module.finrank ℝ E * (plConstant f).toReal *
          ‖M - TauCeti.hessianOperator f 0‖)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {ζ : E → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζcs : HasCompactSupport ζ)
    (hζ01 : ∀ x : E, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζ1 : ∀ x : E, ‖x‖ ≤ A * Real.sqrt t → ζ x = 1)
    (hζ0 : ∀ x : E, 2 * (A * Real.sqrt t) ≤ ‖x‖ → ζ x = 0)
    (hgradζ_in : ∀ x : E, ‖x‖ < A * Real.sqrt t → gradient ζ x = 0)
    (hgradζ_out : ∀ x : E, 2 * (A * Real.sqrt t) < ‖x‖ → gradient ζ x = 0)
    (hgradζ_bd : ∀ x : E, ‖gradient ζ x‖ ≤ radialCutoffConst / (A * Real.sqrt t))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u)
    (hu_norm : ∫ x, u x ^ 2 ∂gibbsMeasure f t = 1) :
    (gibbsMeasure f t).entropy (fun x ↦ u x ^ 2) ≤
      2 * asympC f 0 L₀ L₁ A t * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure f t +
        asympD f 0 L₀ L₁ A t := by
  let cpl := (plConstant f).toReal
  let H := TauCeti.hessianOperator f 0
  let d : ℝ := Module.finrank ℝ E
  let r₀ := A * Real.sqrt t
  let ρ := hessianModulus f 0 (3 * r₀)
  let M := asympM f 0 L₀ L₁ A t
  let den := 1 - 2 * L₁ * t
  let C := asympC f 0 L₀ L₁ A t
  let D := asympD f 0 L₀ L₁ A t
  let μ_t : Measure E := gibbsMeasure f t
  have hprob : IsProbabilityMeasure μ_t := isProbabilityMeasure_gibbsMeasure hint
  have hM_nn : 0 ≤ M := by
    have hρ_nn : 0 ≤ ρ := hessianModulus_nonneg hf 0 (by positivity)
    dsimp [M, asympM]; have := radialCutoffConst_nonneg; positivity
  have hstep1 := step1_gaussian_comparison_at_zero hf hbdd hpl huniq hf0 hH_inv_symm
    hHH_inv hH_invH ht hu hucs hu_norm
  let b := stdOrthonormalBasis ℝ E
  let trH : E → ℝ := fun x ↦
    ∑ i : Fin (Module.finrank ℝ E), ⟪b i, H_inv (TauCeti.hessianOperator f x (b i))⟫_ℝ
  let v : E → E := fun x ↦ gradient u x - (u x / (2 * t)) • gradient f x
  have hgf_cont : Continuous (gradient f) := (hf.gradient_right (m := 1) (by norm_num)).continuous
  have hgu_cont : Continuous (gradient u) := (hu.gradient_right (m := 1) (by norm_num)).continuous
  have hv_cont : Continuous v :=
    hgu_cont.sub ((hu.continuous.div_const (2 * t)).smul hgf_cont)
  have hgζ_cont : Continuous (gradient ζ) := (hζ.gradient_right (m := 1) (by norm_num)).continuous
  have htr_cont : Continuous trH := continuous_finsetSum _ fun i _ ↦
    (innerSL ℝ (b i)).continuous.comp (H_inv.continuous.comp
      (((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous).clm_apply
        continuous_const))
  have hlap_cont : Continuous (Δ f) := by
    rw [show Δ f = fun x ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f) x) from
      funext fun x ↦ TauCeti.laplacian_eq_traceL f x]
    exact TauCeti.traceL.continuous.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hi_int {g : E → ℝ} (hg : Continuous g)
      (hz : ∀ x : E, u x = 0 → gradient u x = 0 → fderiv ℝ u x = 0 → g x = 0) :
      Integrable g μ_t :=
    integrable_of_continuous_hasCompactSupport_tsupport hucs hg hz
  have hhi_v : Integrable (fun x ↦ ⟪v x, H_inv (v x)⟫_ℝ) μ_t :=
    hi_int (hv_cont.inner (H_inv.continuous.comp hv_cont)) fun x hu0 hgu0 _ ↦ by
      simp [v, hu0, hgu0]
  have hhi_fu2 : Integrable (fun x ↦ f x * u x ^ 2) μ_t :=
    hi_int (hf.continuous.mul (hu.continuous.pow 2)) fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_du2 : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ_t :=
    hi_int ((hu.continuous_fderiv (by norm_num)).norm.pow 2) fun x _ _ hfd0 ↦ by simp [hfd0]
  have hhi_ζigu : Integrable (fun x ↦ ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) μ_t :=
    hi_int ((hζ.continuous.mul hu.continuous).mul
        (hgf_cont.inner (H_inv.continuous.comp hgu_cont)))
      fun x hu0 hgu0 _ ↦ by simp [hu0, hgu0]
  have hhi_1ζgu :
      Integrable (fun x ↦ (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) μ_t :=
    hi_int (((continuous_const (y := (1 : ℝ)).sub hζ.continuous).mul hu.continuous).mul
        (hgf_cont.inner hgu_cont))
      fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_ζigf :
      Integrable (fun x ↦ ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) μ_t :=
    hi_int ((hζ.continuous.mul (hgf_cont.inner
        (H_inv.continuous.comp hgf_cont))).mul (hu.continuous.pow 2))
      fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_1ζgf : Integrable (fun x ↦ (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) μ_t :=
    hi_int (((continuous_const (y := (1 : ℝ)).sub hζ.continuous).mul
        (hgf_cont.norm.pow 2)).mul (hu.continuous.pow 2))
      fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_u2 : Integrable (fun x ↦ u x ^ 2) μ_t :=
    hi_int (hu.continuous.pow 2) fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_tr : Integrable (fun x ↦ ζ x * trH x * u x ^ 2) μ_t :=
    hi_int ((hζ.continuous.mul htr_cont).mul (hu.continuous.pow 2)) fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_gζi : Integrable (fun x ↦ ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) μ_t :=
    hi_int ((hgζ_cont.inner (H_inv.continuous.comp hgf_cont)).mul (hu.continuous.pow 2))
      fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_gζ : Integrable (fun x ↦ ⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2) μ_t :=
    hi_int ((hgζ_cont.inner hgf_cont).mul (hu.continuous.pow 2)) fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_1ζlap : Integrable (fun x ↦ (1 - ζ x) * Δ f x * u x ^ 2) μ_t :=
    hi_int (((continuous_const (y := (1 : ℝ)).sub hζ.continuous).mul hlap_cont).mul
        (hu.continuous.pow 2))
      fun x hu0 _ _ ↦ by simp [hu0]
  have hhi_gf2 : Integrable (fun x ↦ ‖gradient f x‖ ^ 2 * u x ^ 2) μ_t :=
    hi_int ((hgf_cont.norm.pow 2).mul (hu.continuous.pow 2)) fun x hu0 _ _ ↦ by simp [hu0]
  have hpt1 (x : E) :=
    asymptotic_pointwise_inner_bound hf hpl hf0 hgrad0 hinf0
      hH_inv_symm hH_invH hH_inv_nn hH_inv_ub hA ht hζ01 hζ0 u x
  have hint_lhs : Integrable (fun x ↦ 2 * t * ⟪v x, H_inv (v x)⟫_ℝ + t⁻¹ * (f x * u x ^ 2)) μ_t :=
    (hhi_v.const_mul (2 * t)).add (hhi_fu2.const_mul t⁻¹)
  have hint_rhs : Integrable (fun x ↦
      2 * t * cpl * ‖fderiv ℝ u x‖ ^ 2 -
        2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
        2 * cpl * ((1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) +
        t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
        cpl * t⁻¹ * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) +
        ((27 / 2) * ρ * A ^ 2) * u x ^ 2) μ_t :=
    (((((hhi_du2.const_mul (2 * t * cpl)).sub (hhi_ζigu.const_mul 2)).sub
      (hhi_1ζgu.const_mul (2 * cpl))).add (hhi_ζigf.const_mul t⁻¹)).add
      (hhi_1ζgf.const_mul (cpl * t⁻¹))).add (hhi_u2.const_mul ((27 / 2) * ρ * A ^ 2))
  have hm1 := integral_mono hint_lhs hint_rhs hpt1
  have h_lhs_eq :
      ∫ x, (2 * t * ⟪v x, H_inv (v x)⟫_ℝ + t⁻¹ * (f x * u x ^ 2)) ∂μ_t =
        2 * t * ∫ x, ⟪v x, H_inv (v x)⟫_ℝ ∂μ_t + t⁻¹ * ∫ x, f x * u x ^ 2 ∂μ_t := by
    rw [integral_add (hhi_v.const_mul (2 * t)) (hhi_fu2.const_mul t⁻¹),
      integral_const_mul, integral_const_mul]
  have h_rhs_eq :
      ∫ x, (2 * t * cpl * ‖fderiv ℝ u x‖ ^ 2 -
          2 * (ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ) -
          2 * cpl * ((1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ) +
          t⁻¹ * (ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2) +
          cpl * t⁻¹ * ((1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2) +
          ((27 / 2) * ρ * A ^ 2) * u x ^ 2) ∂μ_t =
        2 * t * cpl * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t -
          2 * ∫ x, ζ x * u x * ⟪gradient f x, H_inv (gradient u x)⟫_ℝ ∂μ_t -
          2 * cpl * ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂μ_t +
          t⁻¹ * ∫ x, ζ x * ⟪gradient f x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 ∂μ_t +
          cpl * t⁻¹ * ∫ x, (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t +
          ((27 / 2) * ρ * A ^ 2) * ∫ x, u x ^ 2 ∂μ_t := by
    rw [integral_add _ (hhi_u2.const_mul _),
      integral_add _ (hhi_1ζgf.const_mul _),
      integral_add _ (hhi_ζigf.const_mul _),
      integral_sub _ (hhi_1ζgu.const_mul _),
      integral_sub (hhi_du2.const_mul _) (hhi_ζigu.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    · exact (hhi_du2.const_mul _).sub (hhi_ζigu.const_mul _)
    · exact ((hhi_du2.const_mul _).sub (hhi_ζigu.const_mul _)).sub (hhi_1ζgu.const_mul _)
    · exact (((hhi_du2.const_mul _).sub (hhi_ζigu.const_mul _)).sub
        (hhi_1ζgu.const_mul _)).add (hhi_ζigf.const_mul _)
    · exact ((((hhi_du2.const_mul _).sub (hhi_ζigu.const_mul _)).sub
        (hhi_1ζgu.const_mul _)).add (hhi_ζigf.const_mul _)).add (hhi_1ζgf.const_mul _)
  rw [h_lhs_eq, h_rhs_eq] at hm1
  have hibp1 := ibp_cutoff_H_inv_gradient hf hH_inv_symm ht hint hζ hζcs hu hucs
  have hibp2 := ibp_one_sub_cutoff_gradient hf ht hint hζ hζcs hu hucs
  have hibp2_cpl :
      2 * cpl * ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂μ_t =
        cpl * t⁻¹ * ∫ x, (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t -
          cpl * ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂μ_t +
          cpl * ∫ x, ⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2 ∂μ_t := by
    calc 2 * cpl * ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂μ_t
        = cpl * (2 * ∫ x, (1 - ζ x) * u x * ⟪gradient f x, gradient u x⟫_ℝ ∂gibbsMeasure f t) :=
            by ring
      _ = cpl * (t⁻¹ * ∫ x, (1 - ζ x) * ‖gradient f x‖ ^ 2 * u x ^ 2 ∂gibbsMeasure f t -
            ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂gibbsMeasure f t +
            ∫ x, ⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2 ∂gibbsMeasure f t) :=
            congrArg (cpl * ·) hibp2
      _ = _ := by ring
  have hm2 :
      2 * t * ∫ x, ⟪v x, H_inv (v x)⟫_ℝ ∂μ_t + t⁻¹ * ∫ x, f x * u x ^ 2 ∂μ_t -
          d * ∫ x, u x ^ 2 ∂μ_t ≤
        2 * t * cpl * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t +
          ∫ x, (ζ x * trH x - d) * u x ^ 2 ∂μ_t +
          ∫ x, (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ -
            cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) * u x ^ 2 ∂μ_t +
          cpl * ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂μ_t +
          ((27 / 2) * ρ * A ^ 2) * ∫ x, u x ^ 2 ∂μ_t := by
    have htr_sub :
        ∫ x, (ζ x * trH x - d) * u x ^ 2 ∂μ_t =
          ∫ x, ζ x * trH x * u x ^ 2 ∂μ_t - d * ∫ x, u x ^ 2 ∂μ_t := by
      rw [show (fun x ↦ (ζ x * trH x - d) * u x ^ 2) =
          fun x ↦ ζ x * trH x * u x ^ 2 - d * u x ^ 2 from funext fun x ↦ by ring,
        integral_sub hhi_tr (hhi_u2.const_mul d), integral_const_mul]
    have hgζ_sub :
        ∫ x, (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ -
            cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) * u x ^ 2 ∂μ_t =
          ∫ x, ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 ∂μ_t -
            cpl * ∫ x, ⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2 ∂μ_t := by
      rw [show (fun x ↦ (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ -
            cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) * u x ^ 2) =
          fun x ↦ ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 -
            cpl * (⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2) from funext fun x ↦ by ring,
        integral_sub hhi_gζi (hhi_gζ.const_mul cpl), integral_const_mul]
    dsimp only [μ_t, trH, b] at hibp1 hibp2_cpl hm1 htr_sub hgζ_sub ⊢
    linarith only [hm1, hibp1, hibp2_cpl, htr_sub, hgζ_sub]
  have hpt2 (x : E) :=
    asymptotic_pointwise_remainder_bound hf hbdd hpl huniq hf0 hgrad0 hinf0 hL₀ hL₁ hlap hA ht
      hH_inv_norm htr_M b hζ01 hζ1 hζ0 hgradζ_in hgradζ_out hgradζ_bd u x
  have hsub_tr : Integrable (fun x ↦ (ζ x * trH x - d) * u x ^ 2) μ_t := by
    rw [show (fun x ↦ (ζ x * trH x - d) * u x ^ 2) =
        fun x ↦ ζ x * trH x * u x ^ 2 - d * u x ^ 2 from funext fun x ↦ by ring]
    exact hhi_tr.sub (hhi_u2.const_mul d)
  have hsub_gζ : Integrable (fun x ↦
      (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) *
        u x ^ 2) μ_t := by
    rw [show (fun x ↦ (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ -
          cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) * u x ^ 2) =
        fun x ↦ ⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ * u x ^ 2 -
          cpl * (⟪gradient ζ x, gradient f x⟫_ℝ * u x ^ 2) from funext fun x ↦ by ring]
    exact hhi_gζi.sub (hhi_gζ.const_mul cpl)
  have hint_rem_l : Integrable (fun x ↦
      (ζ x * trH x - d) * u x ^ 2 +
        (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) *
          u x ^ 2 +
        cpl * ((1 - ζ x) * Δ f x * u x ^ 2)) μ_t :=
    (hsub_tr.add hsub_gζ).add (hhi_1ζlap.const_mul cpl)
  have hint_rem_r : Integrable (fun x ↦
      (d * cpl * ρ) * u x ^ 2 + M * (‖gradient f x‖ ^ 2 * u x ^ 2)) μ_t :=
    (hhi_u2.const_mul (d * cpl * ρ)).add (hhi_gf2.const_mul M)
  have hm3 := integral_mono hint_rem_l hint_rem_r hpt2
  have hm3_lhs :
      ∫ x, ((ζ x * trH x - d) * u x ^ 2 +
          (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) *
            u x ^ 2 +
          cpl * ((1 - ζ x) * Δ f x * u x ^ 2)) ∂μ_t =
        ∫ x, (ζ x * trH x - d) * u x ^ 2 ∂μ_t +
          ∫ x, (⟪gradient ζ x, H_inv (gradient f x)⟫_ℝ - cpl * ⟪gradient ζ x, gradient f x⟫_ℝ) *
            u x ^ 2 ∂μ_t +
          cpl * ∫ x, (1 - ζ x) * Δ f x * u x ^ 2 ∂μ_t := by
    rw [integral_add _ (hhi_1ζlap.const_mul cpl), integral_add hsub_tr hsub_gζ,
      integral_const_mul]
    exact hsub_tr.add hsub_gζ
  have hm3_rhs :
      ∫ x, ((d * cpl * ρ) * u x ^ 2 + M * (‖gradient f x‖ ^ 2 * u x ^ 2)) ∂μ_t =
        (d * cpl * ρ) * ∫ x, u x ^ 2 ∂μ_t + M * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t := by
    rw [integral_add (hhi_u2.const_mul (d * cpl * ρ)) (hhi_gf2.const_mul M),
      integral_const_mul, integral_const_mul]
  rw [hm3_lhs, hm3_rhs] at hm3
  have hstep4 := integral_norm_gradient_sq_mul_sq_le hf hL₁ hlap ht ht_small hint hu hucs
  change ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t ≤
      (4 * t ^ 2 / den) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t +
        (2 * L₀ * t / den) * ∫ x, u x ^ 2 ∂μ_t at hstep4
  have hstep4_mul : M * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t ≤
      M * (4 * t ^ 2 / den) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t + M * (2 * L₀ * t / den) := by
    calc M * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ_t
        ≤ M * ((4 * t ^ 2 / den) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t +
            (2 * L₀ * t / den) * ∫ x, u x ^ 2 ∂μ_t) := mul_le_mul_of_nonneg_left hstep4 hM_nn
      _ = M * (4 * t ^ 2 / den) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t + M * (2 * L₀ * t / den) := by
          rw [hu_norm, mul_one]; ring
  have hlog_bd : Real.log (gibbsPartition f t / gaussianHessianPartition H t) ≤
      |Real.log (gibbsPartition f t / gaussianHessianPartition H t)| := le_abs_self _
  dsimp only [μ_t] at hstep1 hm2 hm3 hstep4_mul hu_norm ⊢
  rw [hu_norm, mul_one] at hstep1 hm2 hm3
  rw [show 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure f t =
      2 * t * cpl * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure f t +
        M * (4 * t ^ 2 / den) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂gibbsMeasure f t from by
    dsimp [C, asympC, M, asympM]; ring]
  dsimp only [v, trH, d, b, D, asympD, M, asympM] at hstep1 hm2 hm3 hstep4_mul ⊢
  linarith only [hstep1, hm2, hm3, hstep4_mul, hlog_bd]

private lemma defectiveLogSobolevInequality_gibbsMeasure_asymptotic_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0) (hf0 : f 0 = 0)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t) (ht_small : t < (4 * L₁)⁻¹) :
    DefectiveLogSobolevInequality (gibbsMeasure f t)
      (asympC f 0 L₀ L₁ A t) (asympD f 0 L₀ L₁ A t) := by
  let cpl := (plConstant f).toReal
  let H := TauCeti.hessianOperator f 0
  let r₀ := A * Real.sqrt t
  let ρ := hessianModulus f 0 (3 * r₀)
  let M := asympM f 0 L₀ L₁ A t
  let den := 1 - 2 * L₁ * t
  let C := asympC f 0 L₀ L₁ A t
  let D := asympD f 0 L₀ L₁ A t
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hH_symm : H.toLinearMap.IsSymmetric := isSymmetric_hessianOperator hf 0
  have hH_lb : ∀ v : E, cpl⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  obtain ⟨H_inv, hH_inv_symm, hHH_inv, hH_invH, hH_inv_nn, hH_inv_ub, hH_inv_norm, _, htr_M⟩ :=
    exists_symm_hessian_inverse hH_symm (inv_pos.mpr hcpl) hH_lb
  rw [inv_inv] at hH_inv_ub hH_inv_norm htr_M
  have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
  let μ_t : Measure E := gibbsMeasure f t
  have hprob : IsProbabilityMeasure μ_t := isProbabilityMeasure_gibbsMeasure hint
  have hmin : IsMinOn f Set.univ (0 : E) := by
    intro y _; rw [(huniq 0).mpr rfl]; exact csInf_le hbdd ⟨y, rfl⟩
  have hgrad0 : gradient f 0 = 0 := by
    rw [gradient, (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  have hinf0 : sInf (Set.range f) = 0 := by rw [← (huniq 0).mpr rfl, hf0]
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hρ_nn : 0 ≤ ρ := hessianModulus_nonneg hf 0 (by positivity)
  have hden_pos : 0 < den := by
    have hlt : t * (4 * L₁) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 4 * L₁)).mp (by simpa [one_div] using ht_small)
    dsimp [den]; linarith
  have hM_nn : 0 ≤ M := by
    dsimp [M, asympM]; have := radialCutoffConst_nonneg; positivity
  have hC_nn : 0 ≤ C := by dsimp [C, asympC]; positivity
  have hD_nn : 0 ≤ D := by dsimp [D, asympD]; positivity
  obtain ⟨ζ, hζ, hζcs, hζ01, hζ1, hζ0, hgradζ_in, hgradζ_out, hgradζ_bd⟩ :=
    exists_radial_cutoff (E := E) hr₀
  refine defectiveLogSobolevInequality_of_hasCompactSupport hC_nn hD_nn fun u hu hucs ↦ ?_
  have hu2_int : Integrable (fun x ↦ u x ^ 2) μ_t :=
    integrable_of_continuous_hasCompactSupport_tsupport hucs (hu.continuous.pow 2)
      fun x hu0 _ _ ↦ by simp [hu0]
  have hu2log_int : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ_t :=
    integrable_of_continuous_hasCompactSupport_tsupport hucs
      (continuous_mul_log.comp (hu.continuous.pow 2)) fun x hu0 _ _ ↦ by simp [hu0]
  set N : ℝ := ∫ x, u x ^ 2 ∂μ_t
  have hN_nn : 0 ≤ N := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hN_nn with hN0 | hNpos
  · have hae : (fun x ↦ u x ^ 2) =ᵐ[μ_t] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2_int).mp hN0.symm
    rw [Measure.entropy_congr_ae hae, Measure.entropy_zero]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hD_nn hN_nn)
  · set c : ℝ := (Real.sqrt N)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
    have hc2 : c ^ 2 = N⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hNpos.le]
    set u₁ : E → ℝ := fun x ↦ c * u x
    have hu₁ : ContDiff ℝ ∞ u₁ := contDiff_const.mul hu
    have hu₁cs : HasCompactSupport u₁ :=
      HasCompactSupport.mul_left (f := fun _ ↦ c) hucs
    have hu₁2_eq : (fun x ↦ u₁ x ^ 2) = fun x ↦ c ^ 2 * u x ^ 2 := by
      ext x; dsimp [u₁]; ring
    have hu₁2_int : ∫ x, u₁ x ^ 2 ∂μ_t = 1 := by
      rw [hu₁2_eq, integral_const_mul, hc2, inv_mul_cancel₀ hNpos.ne']
    have hstep := asymptotic_unit_entropy_at_zero hf hbdd hpl huniq hf0 hgrad0 hinf0 hL₀ hL₁ hlap
      hA ht ht_small hH_inv_symm hHH_inv hH_invH hH_inv_nn hH_inv_ub hH_inv_norm htr_M hint
      hζ hζcs hζ01 hζ1 hζ0 hgradζ_in hgradζ_out hgradζ_bd hu₁ hu₁cs hu₁2_int
    change μ_t.entropy (fun x ↦ u₁ x ^ 2) ≤
      2 * C * ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ_t + D at hstep
    rw [hu₁2_eq, Measure.entropy_const_mul (sq_nonneg c) hu2_int hu2log_int] at hstep
    have hgrad_int : ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ_t = c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t := by
      have heq : (fun x ↦ ‖fderiv ℝ u₁ x‖ ^ 2) = fun x ↦ c ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
        ext x
        rw [show fderiv ℝ u₁ x = c • fderiv ℝ u x from
            fderiv_const_mul (hu.differentiable (by norm_num) x) c,
          norm_smul, Real.norm_of_nonneg hc_pos.le]
        ring
      rw [heq, integral_const_mul]
    rw [hgrad_int] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep hNpos.le
    have hcancel_ent : μ_t.entropy (fun x ↦ u x ^ 2) =
        N * (c ^ 2 * μ_t.entropy (fun x ↦ u x ^ 2)) := by
      rw [← mul_assoc, hc2, mul_inv_cancel₀ hNpos.ne', one_mul]
    calc μ_t.entropy (fun x ↦ u x ^ 2)
        = N * (c ^ 2 * μ_t.entropy (fun x ↦ u x ^ 2)) := hcancel_ent
      _ ≤ N * (2 * C * (c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t) + D) := hmul
      _ = 2 * C * ((N * c ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t) + D * N := by ring
      _ = 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ_t + D * N := by
          rw [hc2, mul_inv_cancel₀ hNpos.ne', one_mul]

/-- **Asymptotic defective log-Sobolev inequality (Steps 1–4 of Theorem `thm:upper_bound`)**:
for $f \in C^2(E)$ with unique minimizer $x_\star$, $\cpl(f) < \infty$,
$\Delta f \le L_0 + L_1 \|\nabla f\|^2$, scale $A \ge 1$, and $0 < t < (4 L_1)^{-1}$, the Gibbs
measure $\mu_t \propto e^{-f/t}$ satisfies a $(C(A, t), D(A, t))$-defective log-Sobolev
inequality with $C(A, t) / t \to \cpl(f) + O(A^{-2})$ and $D(A, t) \to O(A^{-2})$ as
$t \to 0^+$. -/
theorem defectiveLogSobolevInequality_gibbsMeasure_asymptotic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2)
    {A t : ℝ} (hA : 1 ≤ A) (ht : 0 < t) (ht_small : t < (4 * L₁)⁻¹) :
    let cpl := (plConstant f).toReal
    let H := TauCeti.hessianOperator f xStar
    let d : ℝ := Module.finrank ℝ E
    let r₀ := A * Real.sqrt t
    let ρ := hessianModulus f xStar (3 * r₀)
    let M := cpl * L₁ +
      cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ)) / (A ^ 2 * t)
    let den := 1 - 2 * L₁ * t
    let C := cpl * t + M * (2 * t ^ 2 / den)
    let D := M * (2 * L₀ * t / den) + (27 / 2) * ρ * A ^ 2 + d * cpl * ρ +
      |Real.log (gibbsPartition (fun x ↦ f x - f xStar) t / gaussianHessianPartition H t)|
    DefectiveLogSobolevInequality (gibbsMeasure f t) C D := by
  intro cpl H d r₀ ρ M den C D
  let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
  have hf₀ : ContDiff ℝ 2 f₀ := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have htr_pl : plConstant f₀ = plConstant f := plConstant_translate_sub hbdd xStar
  have hinf_f : f xStar = sInf (Set.range f) := (huniq xStar).mpr rfl
  have hf₀_nn (z : E) : 0 ≤ f₀ z := by
    dsimp [f₀]; rw [hinf_f]; exact sub_nonneg.mpr (csInf_le hbdd ⟨xStar + z, rfl⟩)
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hbdd₀ : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hf₀_nn z⟩
  have hinf_f₀ : sInf (Set.range f₀) = 0 :=
    le_antisymm (csInf_le hbdd₀ ⟨0, hf₀_zero⟩)
      (le_csInf ⟨0, ⟨0, hf₀_zero⟩⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ hf₀_nn z)
  have huniq₀ (z : E) : f₀ z = sInf (Set.range f₀) ↔ z = 0 := by
    rw [hinf_f₀]; dsimp [f₀]; rw [sub_eq_zero, hinf_f, huniq]; simp
  have hfd₀ : fderiv ℝ f₀ = fun w ↦ fderiv ℝ f (w + xStar) := by
    ext w u
    rw [show f₀ = fun y ↦ f (y + xStar) - f xStar from
      funext fun y ↦ by dsimp [f₀]; rw [add_comm], fderiv_sub_const, fderiv_comp_add_right]
  have hfd2₀ (z : E) : fderiv ℝ (fderiv ℝ f₀) z = fderiv ℝ (fderiv ℝ f) (xStar + z) := by
    rw [hfd₀, fderiv_comp_add_right, add_comm]
  have hgrad₀ (z : E) : gradient f₀ z = gradient f (xStar + z) := by
    rw [gradient, gradient, hfd₀, add_comm]
  have hlap₀ (z : E) : Δ f₀ z ≤ L₀ + L₁ * ‖gradient f₀ z‖ ^ 2 := by
    have h1 := hlap (xStar + z)
    rw [TauCeti.laplacian_eq_traceL f₀ z, hfd2₀, hgrad₀ z]
    rwa [TauCeti.laplacian_eq_traceL f (xStar + z)] at h1
  have hH_at (z : E) : TauCeti.hessianOperator f₀ z = TauCeti.hessianOperator f (xStar + z) := by
    ext u; apply ext_inner_right ℝ; intro w
    rw [TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left, hfd2₀]
  have hH0 : TauCeti.hessianOperator f₀ 0 = H := by
    simpa [H] using hH_at 0
  have hmod₀ : hessianModulus f₀ 0 (3 * r₀) = ρ := by
    dsimp only [ρ]
    rw [hessianModulus_def, hessianModulus_def]
    congr 1
    ext a
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨xStar + z, by simpa using hz, ?_⟩
      rw [hH_at z, hH0]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - xStar, by simpa using hx, ?_⟩
      rw [hH_at (x - xStar), hH0, add_sub_cancel]
  have hZ₀ : gibbsPartition f₀ t = gibbsPartition (fun x ↦ f x - f xStar) t := by
    have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
      measurePreserving_add_right (volume : Measure E) xStar
    have hemb : MeasurableEmbedding (· + xStar) := (Homeomorph.addRight xStar).measurableEmbedding
    rw [gibbsPartition_def, gibbsPartition_def,
      ← hmp.integral_comp hemb (fun x ↦ Real.exp (-(f x - f xStar) / t))]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [f₀, add_comm z xStar]
  have hbase := defectiveLogSobolevInequality_gibbsMeasure_asymptotic_at_zero hf₀ hbdd₀
    (htr_pl ▸ hpl) huniq₀ hf₀_zero hL₀ hL₁ hlap₀ hA ht ht_small
  dsimp only [asympC, asympD, asympM] at hbase
  rw [htr_pl, hH0, hmod₀, hZ₀] at hbase
  have hmap := hbase.map_add_right xStar
  have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
  have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
    measurePreserving_add_right (volume : Measure E) xStar
  have hint_tr : Integrable (fun z ↦ Real.exp (-f (xStar + z) / t)) (volume : Measure E) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.addRight xStar).measurableEmbedding] at hint
    simpa [Function.comp_def, add_comm xStar] using hint
  have hmeas_eq : (gibbsMeasure f₀ t).map (· + xStar) = gibbsMeasure f t := by
    dsimp [f₀]
    rw [gibbsMeasure_sub_const t (f xStar) hint_tr, map_add_right_gibbsMeasure]
  rwa [hmeas_eq] at hmap

end AsymptoticDefectiveLSI

section UpperBoundAndMainTheorem

private lemma limsup_inv_mul_logSobolevConstant_le_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0) (hf0 : f 0 = 0)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2) :
    limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
      (𝓝[>] 0) ≤ plConstant f := by
  let cpl := (plConstant f).toReal
  have hcpl : 0 < cpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hpl_eq : plConstant f = ENNReal.ofReal cpl := (ENNReal.ofReal_toReal hpl.ne).symm
  have heps_bound : ∀ ε : ℝ, 0 < ε →
      limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
        (𝓝[>] 0) ≤ ENNReal.ofReal ((1 + ε) ^ 2 * cpl) := by
    intro ε hε
    obtain ⟨D₀, hD₀_pos, hsd⟩ :=
      logSobolevConstant_le_of_defectiveLogSobolevInequality_small_defect (E := E) hε
    let L : ℝ := max L₀ L₁
    have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left L₀ L₁)
    have hlap' : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2) := fun x ↦ by
      have h1 := hlap x
      have hL₀_le : L₀ ≤ L := le_max_left _ _
      have hL₁_le : L₁ ≤ L := le_max_right _ _
      nlinarith [sq_nonneg ‖gradient f x‖]
    have hpoinc_limsup := limsup_inv_mul_poincareConstant_le hf hbdd hpl huniq hL hlap'
    have hlam_inv_le : (lambdaMinHessian f 0)⁻¹ ≤ cpl := by
      have hinv := inv_plConstant_le_lambdaMinHessian hf hbdd hpl huniq
      have hpos : 0 < cpl⁻¹ := inv_pos.mpr hcpl
      calc (lambdaMinHessian f 0)⁻¹ ≤ (cpl⁻¹)⁻¹ :=
            inv_anti₀ hpos hinv
        _ = cpl := inv_inv cpl
    have hlam_lt : ENNReal.ofReal (lambdaMinHessian f 0)⁻¹ < ENNReal.ofReal ((1 + ε) * cpl) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hcpl)).mpr (by nlinarith)
    have hev_poinc : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ENNReal.ofReal t⁻¹ * Measure.poincareConstant (gibbsMeasure f t) <
          ENNReal.ofReal ((1 + ε) * cpl) :=
      eventually_lt_of_limsup_lt (hpoinc_limsup.trans_lt hlam_lt)
    let H := TauCeti.hessianOperator f 0
    let d : ℝ := Module.finrank ℝ E
    let K₁ : ℝ := 2 * cpl ^ 3 * (L₀ + 4 * radialCutoffConst * ‖H‖)
    let K₂ : ℝ := 2 * cpl ^ 3 * L₀ * (L₀ + 4 * radialCutoffConst * ‖H‖)
    have hK₁_nn : 0 ≤ K₁ := by have := radialCutoffConst_nonneg; positivity
    have hK₂_nn : 0 ≤ K₂ := by have := radialCutoffConst_nonneg; positivity
    let B₀ : ℝ := max (K₁ / ((ε / 2) * cpl)) (K₂ / (D₀ / 2))
    have hB₀_nn : 0 ≤ B₀ := le_trans (div_nonneg hK₁_nn (by positivity)) (le_max_left _ _)
    let A : ℝ := max 1 (Real.sqrt B₀ + 1)
    have hA1 : 1 ≤ A := le_max_left 1 _
    have hA_gt_sqrt : Real.sqrt B₀ < A :=
      lt_of_lt_of_le (lt_add_one (Real.sqrt B₀)) (le_max_right 1 _)
    have hB₀_lt_A2 : B₀ < A ^ 2 := by
      calc B₀ = Real.sqrt B₀ ^ 2 := (Real.sq_sqrt hB₀_nn).symm
        _ < A ^ 2 := pow_lt_pow_left₀ hA_gt_sqrt (Real.sqrt_nonneg _) two_ne_zero
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
    have hK₁_lt : K₁ / A ^ 2 < (ε / 2) * cpl := by
      have h1 : K₁ / ((ε / 2) * cpl) < A ^ 2 := (le_max_left _ _).trans_lt hB₀_lt_A2
      rw [div_lt_iff₀ (by positivity)] at h1 ⊢
      linarith only [h1]
    have hK₂_lt : K₂ / A ^ 2 < D₀ / 2 := by
      have h1 : K₂ / (D₀ / 2) < A ^ 2 := (le_max_right _ _).trans_lt hB₀_lt_A2
      rw [div_lt_iff₀ (by positivity)] at h1 ⊢
      linarith only [h1]
    let ρ : ℝ → ℝ := fun t ↦ hessianModulus f 0 (3 * (A * Real.sqrt t))
    let den : ℝ → ℝ := fun t ↦ 1 - 2 * L₁ * t
    let C_rat : ℝ → ℝ := fun t ↦
      cpl + (2 * cpl * L₁ * t +
        2 * cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2) / den t
    let D_exp : ℝ → ℝ := fun t ↦
      (2 * cpl * L₀ * L₁ * t +
        2 * cpl ^ 3 * L₀ * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2) / den t +
        (27 / 2) * ρ t * A ^ 2 + d * cpl * ρ t +
        |Real.log (gibbsPartition f t / gaussianHessianPartition H t)|
    have hrad_tend : Tendsto (fun t : ℝ ↦ 3 * (A * Real.sqrt t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ ↦ 3 * (A * Real.sqrt t)) (𝓝 0)
            (𝓝 (3 * (A * Real.sqrt 0))) :=
          ((continuous_const.mul (continuous_const.mul Real.continuous_sqrt)).tendsto 0)
        rw [Real.sqrt_zero, mul_zero, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        change 0 < 3 * (A * Real.sqrt t)
        positivity
    have hρ_tend : Tendsto ρ (𝓝[>] 0) (𝓝 0) :=
      (tendsto_hessianModulus_zero hf 0).comp hrad_tend
    have hden_tend : Tendsto den (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto den (𝓝 0) (𝓝 (1 - 2 * L₁ * 0)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0)
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hlog_tend :
        Tendsto (fun t : ℝ ↦ |Real.log (gibbsPartition f t / gaussianHessianPartition H t)|)
          (𝓝[>] 0) (𝓝 0) := by
      dsimp only [H]
      simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp
        (tendsto_log_gibbsPartition_div_gaussianHessianPartition hf hbdd hpl huniq hf0)
    have hC_tend : Tendsto C_rat (𝓝[>] 0) (𝓝 (cpl + K₁ / A ^ 2)) := by
      have hnum : Tendsto (fun t : ℝ ↦ 2 * cpl * L₁ * t +
            2 * cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2)
          (𝓝[>] 0) (𝓝 (0 + K₁ / A ^ 2)) := by
        refine Tendsto.add ?_ ?_
        · have h0 : Tendsto (fun t : ℝ ↦ 2 * cpl * L₁ * t) (𝓝 0) (𝓝 (2 * cpl * L₁ * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          rw [mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · have h1 : Tendsto (fun t : ℝ ↦
              2 * cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2)
              (𝓝[>] 0) (𝓝 (2 * cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + 0)) / A ^ 2)) :=
            (((tendsto_const_nhds.add ((tendsto_const_nhds.add hρ_tend).const_mul _)).const_mul
              _).div_const _)
          simpa [K₁] using h1
      simpa using tendsto_const_nhds.add (hnum.div hden_tend one_ne_zero)
    have hD_tend : Tendsto D_exp (𝓝[>] 0) (𝓝 (K₂ / A ^ 2)) := by
      have hnum : Tendsto (fun t : ℝ ↦ 2 * cpl * L₀ * L₁ * t +
            2 * cpl ^ 3 * L₀ * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2)
          (𝓝[>] 0) (𝓝 (0 + K₂ / A ^ 2)) := by
        refine Tendsto.add ?_ ?_
        · have h0 : Tendsto (fun t : ℝ ↦ 2 * cpl * L₀ * L₁ * t) (𝓝 0)
              (𝓝 (2 * cpl * L₀ * L₁ * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          rw [mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · have h1 : Tendsto (fun t : ℝ ↦
              2 * cpl ^ 3 * L₀ * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / A ^ 2)
              (𝓝[>] 0) (𝓝 (2 * cpl ^ 3 * L₀ * (L₀ + 4 * radialCutoffConst * (‖H‖ + 0)) /
                A ^ 2)) :=
            (((tendsto_const_nhds.add ((tendsto_const_nhds.add hρ_tend).const_mul _)).const_mul
              _).div_const _)
          simpa [K₂] using h1
      have hq1 : Tendsto (fun t : ℝ ↦ (27 / 2) * ρ t * A ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hρ_tend.const_mul (27 / 2)).mul_const (A ^ 2)
      have hq2 : Tendsto (fun t : ℝ ↦ d * cpl * ρ t) (𝓝[>] 0) (𝓝 0) := by
        simpa using hρ_tend.const_mul (d * cpl)
      simpa using (((hnum.div hden_tend one_ne_zero).add hq1).add hq2).add hlog_tend
    have hev_C : ∀ᶠ t : ℝ in 𝓝[>] 0, C_rat t < (1 + ε) * cpl :=
      hC_tend.eventually (Iio_mem_nhds (by nlinarith))
    have hev_D : ∀ᶠ t : ℝ in 𝓝[>] 0, D_exp t < D₀ :=
      hD_tend.eventually (Iio_mem_nhds (by linarith))
    have hev_t : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 (4 * L₁)⁻¹ :=
      Ioo_mem_nhdsGT (inv_pos.mpr (by positivity))
    have hev_lsi : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t) ≤
          ENNReal.ofReal ((1 + ε) ^ 2 * cpl) := by
      filter_upwards [hev_t, hev_poinc, hev_C, hev_D] with t ht_mem ht_poinc ht_C ht_D
      have ht : 0 < t := ht_mem.1
      have ht_small : t < (4 * L₁)⁻¹ := ht_mem.2
      have hden_pos : 0 < den t := by
        have hlt : t * (4 * L₁) < 1 :=
          (lt_div_iff₀ (by positivity : 0 < 4 * L₁)).mp (by simpa [one_div] using ht_small)
        dsimp [den]; linarith
      have hdlsi := defectiveLogSobolevInequality_gibbsMeasure_asymptotic_at_zero hf hbdd hpl huniq
        hf0 hL₀ hL₁ hlap hA1 ht ht_small
      dsimp only [asympC, asympD, asympM] at hdlsi
      let M_t := cpl * L₁ +
        cpl ^ 3 * (L₀ + 4 * radialCutoffConst * (‖H‖ + ρ t)) / (A ^ 2 * t)
      let C_t := cpl * t + M_t * (2 * t ^ 2 / den t)
      let D_t := M_t * (2 * L₀ * t / den t) + (27 / 2) * ρ t * A ^ 2 + d * cpl * ρ t +
        |Real.log (gibbsPartition f t / gaussianHessianPartition H t)|
      have hC_t_eq : C_t = C_rat t * t := by
        dsimp [C_t, M_t, C_rat]
        field_simp [ht.ne', hden_pos.ne', hA_pos.ne']
      have hD_t_eq : D_t = D_exp t := by
        dsimp [D_t, M_t, D_exp]
        field_simp [ht.ne', hden_pos.ne', hA_pos.ne']
      have hρ_nn : 0 ≤ ρ t := hessianModulus_nonneg hf 0 (by positivity)
      have hM_nn : 0 ≤ M_t := by dsimp [M_t]; have := radialCutoffConst_nonneg; positivity
      have hC_nn : 0 ≤ C_t := by dsimp [C_t]; positivity
      have hD_nn : 0 ≤ D_t := by dsimp [D_t]; positivity
      have hC_le : C_t ≤ (1 + ε) * cpl * t := by
        rw [hC_t_eq]
        exact mul_le_mul_of_nonneg_right ht_C.le ht.le
      have hD_le : D_t ≤ D₀ := hD_t_eq ▸ ht_D.le
      have hCP_nn : 0 ≤ (1 + ε) * cpl * t := by positivity
      have hpc_le : Measure.poincareConstant (gibbsMeasure f t) ≤
          ENNReal.ofReal ((1 + ε) * cpl * t) := by
        have hmul := mul_le_mul_of_nonneg_left ht_poinc.le (bot_le : 0 ≤ ENNReal.ofReal t)
        have h1 : ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ *
              Measure.poincareConstant (gibbsMeasure f t)) =
            Measure.poincareConstant (gibbsMeasure f t) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,
            one_mul]
        rw [h1, ← ENNReal.ofReal_mul ht.le, mul_comm t] at hmul
        exact hmul
      let CP_nn : ℝ≥0 := ⟨(1 + ε) * cpl * t, hCP_nn⟩
      have hpc_nn : Measure.poincareConstant (gibbsMeasure f t) ≤ (CP_nn : ℝ≥0∞) :=
        hpc_le.trans_eq (ENNReal.ofReal_coe_nnreal (p := CP_nn))
      have hpi : Measure.PoincareInequality (gibbsMeasure f t) ((1 + ε) * cpl * t) :=
        Measure.poincareConstant_le_iff.mp hpc_nn
      have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
        integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
      have _ : IsProbabilityMeasure (gibbsMeasure f t) := isProbabilityMeasure_gibbsMeasure hint
      have hlsi := hsd hC_nn hCP_nn hD_nn hD_le hdlsi hpi
      rw [max_eq_right hC_le] at hlsi
      have hmul := mul_le_mul_of_nonneg_left hlsi (bot_le : 0 ≤ ENNReal.ofReal t⁻¹)
      have hrhs_eq : ENNReal.ofReal t⁻¹ * ENNReal.ofReal ((1 + ε) * ((1 + ε) * cpl * t)) =
          ENNReal.ofReal ((1 + ε) ^ 2 * cpl) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
        congr 1
        field_simp [ht.ne']
      exact hmul.trans_eq hrhs_eq
    exact limsup_le_of_le (by isBoundedDefault) hev_lsi
  have htend_eps :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((n : ℝ) + 1)) ^ 2 * cpl))
        atTop (𝓝 (ENNReal.ofReal cpl)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2).mul
      (tendsto_const_nhds (x := cpl))
  rw [hpl_eq]
  exact ge_of_tendsto htend_eps (.of_forall fun n ↦ heps_bound _ (by positivity))

/-- **Upper bound of ballistic LSI by PL** (`Theorem~\ref{thm:upper_bound}`, `main.tex:956–967`):
for any $f \in C^2(E)$ with unique global minimizer $x_\star$ satisfying
$\Delta f \le L_0 + L_1 \|\nabla f\|^2$ ($L_0, L_1 > 0$),
$$\limsup_{t \to 0^+} \frac{\cls(\mu_t)}{t} \le \cpl(f).$$ -/
theorem limsup_inv_mul_logSobolevConstant_le_plConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f)) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L₀ L₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hlap : ∀ x : E, Δ f x ≤ L₀ + L₁ * ‖gradient f x‖ ^ 2) :
    limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
      (𝓝[>] 0) ≤ plConstant f := by
  by_cases htop : plConstant f = ⊤
  · rw [htop]; exact le_top
  · have hpl : plConstant f < ⊤ := lt_top_iff_ne_top.mpr htop
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hev0 : ∀ᶠ t : ℝ in 𝓝[>] 0,
          ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
          integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
        have _ : IsProbabilityMeasure (gibbsMeasure f t) := isProbabilityMeasure_gibbsMeasure hint
        have hlsi0 : (gibbsMeasure f t).LogSobolevInequality (0 : ℝ≥0) := by
          rw [Measure.LogSobolevInequality_def]
          intro u _ _ _ _
          have hconst : (fun x : E ↦ u x ^ 2) = fun _ : E ↦ u 0 ^ 2 :=
            funext fun x ↦ by rw [Subsingleton.elim x 0]
          rw [hconst, Measure.entropy_def]
          simp [integral_const, probReal_univ]
        have hcls0 : Measure.logSobolevConstant (gibbsMeasure f t) = 0 :=
          le_antisymm (by simpa using hlsi0.logSobolevConstant_le) bot_le
        rw [hcls0, mul_zero]
      rw [limsup_congr hev0, limsup_const]
      exact bot_le
    · let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
      have hf₀ : ContDiff ℝ 2 f₀ := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
      have htr_pl : plConstant f₀ = plConstant f := plConstant_translate_sub hbdd xStar
      have hinf_f : f xStar = sInf (Set.range f) := (huniq xStar).mpr rfl
      have hf₀_nn (z : E) : 0 ≤ f₀ z := by
        dsimp [f₀]; rw [hinf_f]; exact sub_nonneg.mpr (csInf_le hbdd ⟨xStar + z, rfl⟩)
      have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
      have hbdd₀ : BddBelow (Set.range f₀) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hf₀_nn z⟩
      have hinf_f₀ : sInf (Set.range f₀) = 0 :=
        le_antisymm (csInf_le hbdd₀ ⟨0, hf₀_zero⟩)
          (le_csInf ⟨0, ⟨0, hf₀_zero⟩⟩ fun _ ⟨z, hz⟩ ↦ hz ▸ hf₀_nn z)
      have huniq₀ (z : E) : f₀ z = sInf (Set.range f₀) ↔ z = 0 := by
        rw [hinf_f₀]; dsimp [f₀]; rw [sub_eq_zero, hinf_f, huniq]; simp
      have hfd₀ : fderiv ℝ f₀ = fun w ↦ fderiv ℝ f (w + xStar) := by
        ext w u
        rw [show f₀ = fun y ↦ f (y + xStar) - f xStar from
          funext fun y ↦ by dsimp [f₀]; rw [add_comm], fderiv_sub_const, fderiv_comp_add_right]
      have hfd2₀ (z : E) : fderiv ℝ (fderiv ℝ f₀) z = fderiv ℝ (fderiv ℝ f) (xStar + z) := by
        rw [hfd₀, fderiv_comp_add_right, add_comm]
      have hgrad₀ (z : E) : gradient f₀ z = gradient f (xStar + z) := by
        rw [gradient, gradient, hfd₀, add_comm]
      have hlap₀ (z : E) : Δ f₀ z ≤ L₀ + L₁ * ‖gradient f₀ z‖ ^ 2 := by
        have h1 := hlap (xStar + z)
        rw [TauCeti.laplacian_eq_traceL f₀ z, hfd2₀, hgrad₀ z]
        rwa [TauCeti.laplacian_eq_traceL f (xStar + z)] at h1
      have hlimsup_eq :
          limsup (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t))
              (𝓝[>] 0) =
            limsup (fun t : ℝ ↦
              ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f₀ t)) (𝓝[>] 0) := by
        refine limsup_congr (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
        have hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) :=
          integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
        rw [← logSobolevConstant_gibbsMeasure_translate_sub xStar t hint]
      rw [hlimsup_eq, ← htr_pl]
      exact limsup_inv_mul_logSobolevConstant_le_at_zero hf₀ hbdd₀ (htr_pl ▸ hpl) huniq₀
        hf₀_zero hL₀ hL₁ hlap₀

/-- **Main result (`Theorem~\ref{thm:main}`, `main.tex:134–146`, finite-PL direction)**:
if $f \in C^2(E)$ has a unique global minimizer $x_\star$, $\cpl(f) < \infty$, and
$\Delta f \le L(1 + \|\nabla f\|^2)$ for some $L > 0$, then the ballistic log-Sobolev limit
$\lim_{t \to 0^+} t^{-1} \cls(\mu_t)$ exists in $\mathbb{R}$ and equals $\cpl(f)$. -/
theorem hasBallisticLogSobolevLimit_of_pl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2)) :
    HasBallisticLogSobolevLimit f (plConstant f).toReal := by
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    rw [(huniq xStar).mpr rfl]; exact csInf_le hbdd ⟨y, rfl⟩
  have hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E) :=
    eventually_of_mem self_mem_nhdsWithin fun _ ht ↦
      integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
  have hlap' : ∀ x : E, Δ f x ≤ L + L * ‖gradient f x‖ ^ 2 := fun x ↦ by linarith [hlap x]
  have hpl_eq : plConstant f = ENNReal.ofReal (plConstant f).toReal :=
    (ENNReal.ofReal_toReal hpl.ne).symm
  rw [hasBallisticLogSobolevLimit_def, ← hpl_eq]
  exact tendsto_of_le_liminf_of_limsup_le
    (plConstant_le_ballisticLogSobolevConstant (hf.of_le (by norm_num)) hmin hint)
    (limsup_inv_mul_logSobolevConstant_le_plConstant hf hbdd huniq hL hL hlap')

/-- **Main result (`Theorem~\ref{thm:main}`, `main.tex:134–146`, equivalence)**:
under the hypotheses of `Theorem~\ref{thm:main}`, the ballistic log-Sobolev limit
$\cals(f) = \lim_{t \to 0^+} t^{-1} \cls(\mu_t)$ exists in $\mathbb{R}$ if and only if
$\cpl(f) < \infty$. -/
theorem hasBallisticLogSobolevLimit_iff_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f)) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2))
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E)) :
    (∃ C : ℝ, HasBallisticLogSobolevLimit f C) ↔ plConstant f < ⊤ := by
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    rw [(huniq xStar).mpr rfl]; exact csInf_le hbdd ⟨y, rfl⟩
  constructor
  · rintro ⟨C, hC⟩
    exact (plConstant_lt_top_of_hasBallisticLogSobolevLimit (hf.of_le (by norm_num)) hmin hint
      hC).2
  · intro hpl
    exact ⟨(plConstant f).toReal, hasBallisticLogSobolevLimit_of_pl hf hbdd hpl huniq hL hlap⟩

/-- **Exact identity $\cals(f) = \cpl(f)$ in `ℝ≥0∞`** (`Theorem~\ref{thm:main}`,
`main.tex:143–145`). -/
theorem ballisticLogSobolevConstant_eq_plConstant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f)) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L : ℝ} (hL : 0 < L) (hlap : ∀ x : E, Δ f x ≤ L * (1 + ‖gradient f x‖ ^ 2))
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E)) :
    ballisticLogSobolevConstant f = plConstant f := by
  have hmin : IsMinOn f Set.univ xStar := fun y _ ↦ by
    rw [(huniq xStar).mpr rfl]; exact csInf_le hbdd ⟨y, rfl⟩
  have hlap' : ∀ x : E, Δ f x ≤ L + L * ‖gradient f x‖ ^ 2 := fun x ↦ by linarith [hlap x]
  refine le_antisymm ?_
    (plConstant_le_ballisticLogSobolevConstant (hf.of_le (by norm_num)) hmin hint)
  rw [ballisticLogSobolevConstant_def]
  exact le_trans (liminf_le_limsup)
    (limsup_inv_mul_logSobolevConstant_le_plConstant hf hbdd huniq hL hL hlap')

/-- Non-vacuity witness for `Theorem~\ref{thm:main}` and `Theorem~\ref{thm:main_poincare}` on
the two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)` with
$f(x) = \frac{1}{2}\|x\|^2$: all hypotheses hold jointly, $\cpl(f) = 1$,
$\lambda_{\min}(\nabla^2 f(0)) = 1$, and both ballistic limits equal `1`. -/
theorem nonvacuity_quadratic_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ContDiff ℝ 2 f ∧ BddBelow (Set.range f) ∧ plConstant f = 1 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), f y = sInf (Set.range f) ↔ y = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Δ f x ≤ 2 * (1 + ‖gradient f x‖ ^ 2)) ∧
      HasBallisticLogSobolevLimit f 1 ∧ HasBallisticPoincareLimit f 1 := by
  intro f
  have hf_inner : f = fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
    funext fun x ↦ by simp [f]
  have hf : ContDiff ℝ 2 f := by
    rw [hf_inner]
    exact contDiff_const.mul ((contDiff_id.inner ℝ contDiff_id).of_le le_top)
  have hf_nn (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ f x := by dsimp [f]; positivity
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf_nn x⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hinf0 : sInf (Set.range f) = 0 :=
    le_antisymm (csInf_le hbdd ⟨0, hf0⟩) (le_csInf ⟨0, ⟨0, hf0⟩⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hf_nn x)
  have huniq (y : EuclideanSpace ℝ (Fin 2)) : f y = sInf (Set.range f) ↔ y = 0 := by
    rw [hinf0]; dsimp [f]; simp [norm_eq_zero]
  have hfd1 (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f x = innerSL ℝ x := by
    rw [hf_inner]
    have hd := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    change fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ⟪id y, id y⟫_ℝ) x = innerSL ℝ x
    rw [hd.fderiv]
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply]
    rw [real_inner_comm v x]
    ring
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) : gradient f x = x := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, hfd1 x, innerSL_apply_apply]
  have hpl_le : plConstant f ≤ 1 := by
    refine plConstant_le_of_forall (C := (1 : ℝ≥0)) fun x ↦ ?_
    rw [hinf0, sub_zero, hgrad x]
    dsimp [f]
    simp
  have hpl_lt : plConstant f < ⊤ := lt_of_le_of_lt hpl_le ENNReal.coe_lt_top
  have hfd2 (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fderiv ℝ f) x = innerSL ℝ := by
    rw [show fderiv ℝ f = innerSL ℝ from funext hfd1]
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
  have hlap (x : EuclideanSpace ℝ (Fin 2)) : Δ f x ≤ 2 * (1 + ‖gradient f x‖ ^ 2) := by
    let hb := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
    rw [TauCeti.laplacian_eq_traceL f x, TauCeti.traceL_apply, hfd2 x]
    have hsum : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        (innerSL ℝ (hb i)) (hb i) = 2 := by
      have hterm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
          (innerSL ℝ (hb i)) (hb i) = (1 : ℝ) := by
        simp [innerSL_apply_apply, hb.norm_eq_one i]
      simp [hterm]
    change (∑ i, (innerSL ℝ (hb i)) (hb i)) ≤ _
    rw [hsum]
    nlinarith [sq_nonneg ‖gradient f x‖]
  have hH_ray (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪v, TauCeti.hessianOperator f 0 v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [real_inner_comm, TauCeti.inner_hessianOperator_left, hfd2 0]
    change (innerSL ℝ v) v = ‖v‖ ^ 2
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hlam : lambdaMinHessian f 0 = 1 := by
    have hle : lambdaMinHessian f 0 ≤ 1 := by
      obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_rayleigh_eq_lambdaMinHessian f 0
      rw [← hv_eq, hH_ray v, hv_norm, one_pow]
    have hge : 1 ≤ lambdaMinHessian f 0 := by
      obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_rayleigh_eq_lambdaMinHessian f 0
      rw [← hv_eq, hH_ray v, hv_norm, one_pow]
    linarith
  have hpl_ge : (1 : ℝ) ≤ (plConstant f).toReal := by
    have hcpl := plConstant_toReal_pos_of_unique_minimizer hbdd hpl_lt huniq
    have hinv := inv_plConstant_le_lambdaMinHessian hf hbdd hpl_lt huniq
    rw [hlam] at hinv
    exact (inv_le_one_iff₀.mp hinv).resolve_left hcpl.not_ge
  have hpl_toReal : (plConstant f).toReal = 1 := by
    have h1 : (plConstant f).toReal ≤ ((1 : ℝ≥0) : ℝ) :=
      ENNReal.toReal_mono ENNReal.coe_ne_top hpl_le
    norm_num at h1
    linarith
  have hpl_eq : plConstant f = 1 := by
    rw [← ENNReal.ofReal_toReal hpl_lt.ne, hpl_toReal, ENNReal.ofReal_one]
  refine ⟨hf, hbdd, hpl_eq, huniq, hlap, ?_, ?_⟩
  · have hbls := hasBallisticLogSobolevLimit_of_pl hf hbdd hpl_lt huniq
      (by norm_num : (0 : ℝ) < 2) hlap
    rwa [hpl_toReal] at hbls
  · have hbp := hasBallisticPoincareLimit_of_pl hf hbdd hpl_lt huniq
      (by norm_num : (0 : ℝ) < 2) hlap
    rwa [hlam, inv_one] at hbp

end UpperBoundAndMainTheorem

end Papers.arxiv_2411_11415

