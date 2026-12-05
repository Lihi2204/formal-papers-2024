module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16657.HyperbolicTransform

import Papers.arxiv_2406_16657.HyperbolicSymbol
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Coherent State Transform and Smooth Conjugation Identities

Formalization of the coherent state transform `Φ`, its adjoint `Φ^*`, and the smooth compactly
supported (`C^2_c(ℝⁿ⁺¹)`) symbol conjugation identities underlying `Lemma 3.3` and `Lemma 3.4` of
Timon Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic Laplacian*
(`arXiv:2406.16657v2`), under standard Lean axioms.

## Source correspondence

- **Section 3.3 (`main.tex` lines `357–446`)** (`arXiv:2406.16657v2`):
  - `coherentTransform`, `adjoint_comp_coherentTransform`: coherent state transform `Φ` and
    left-invertibility `Φ^* Φ = I` (`main.tex` line `361`).
  - `integral_xi0_sq_norm_coherentTransform_contDiff`: `C^2_c(ℝⁿ⁺¹)` frequency-`ξ₁` identity
    backing `Lemma 3.3` (`main.tex` lines `372–375`, proof at `376–404`).
  - `integral_exp_xiTilde_sq_norm_coherentTransform_contDiff`: `C^2_c(ℝⁿ⁺¹)` weighted transversal
    identity backing `Lemma 3.4` (`main.tex` lines `405–410`, proof at `411–446`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2406_16657

/-! ### Section 3.3: Coherent State Transform and Smooth Conjugation Identities -/

section HyperbolicTransformContDiff

/-- Coherent state transform `Φ : L²(ℝᵈ) →ₗᵢ[ℂ] L²(ℝᵈ × ℝᵈ, (2π)⁻ᵈ dξ dy)` sending `ψ` to
`(ξ, y) ↦ ⟪e_{ξ,y}, ψ⟫_{L²(ℝᵈ)}`. -/
def coherentTransform {d : ℕ} (g : CoherentWindow d) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (liouvilleMeasure d) :=
  (isOverfilling_coherentState g).transformₗᵢ

/-- Definitional unfolding of `coherentTransform`. -/
theorem coherentTransform_def {d : ℕ} (g : CoherentWindow d) :
    coherentTransform g = (isOverfilling_coherentState g).transformₗᵢ := by
  rfl

/-- Almost-everywhere evaluation `(coherentTransform g ψ)(ξ, y) = ⟪e_{ξ,y}, ψ⟫`. -/
theorem coeFn_coherentTransform {d : ℕ} (g : CoherentWindow d)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (coherentTransform g ψ :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[liouvilleMeasure d]
      fun p ↦ ⟪coherentState g p.1 p.2, ψ⟫_ℂ :=
  (isOverfilling_coherentState g).coeFn_transformₗᵢ ψ

/-- Left-invertibility `Φ† ∘ Φ = I` of the coherent state transform. -/
theorem adjoint_comp_coherentTransform {d : ℕ} (g : CoherentWindow d) :
    (coherentTransform g).toContinuousLinearMap.adjoint.comp
        (coherentTransform g).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (isOverfilling_coherentState g).adjoint_comp_transform

/-- Weak synthesis formula `⟪ψ, Φ† Ψ⟫ = ∫ p, ⟪ψ, e_p⟫ * Ψ(p) dμ` for the coherent state
transform. -/
theorem inner_adjoint_coherentTransform {d : ℕ} (g : CoherentWindow d)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Ψ : Lp ℂ 2 (liouvilleMeasure d)) :
    ⟪ψ, (coherentTransform g).toContinuousLinearMap.adjoint Ψ⟫_ℂ =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ⟪ψ, coherentState g p.1 p.2⟫_ℂ *
          (Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) p ∂liouvilleMeasure d :=
  (isOverfilling_coherentState g).inner_adjoint_transform ψ Ψ

/-- Bochner-integral synthesis formula `(Φ† Ψ) = ∫ p, Ψ(p) • e_p dμ` when integrable. -/
theorem adjoint_coherentTransform_eq_integral {d : ℕ} (g : CoherentWindow d)
    (Ψ : Lp ℂ 2 (liouvilleMeasure d))
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) p) •
        coherentState g p.1 p.2) (liouvilleMeasure d)) :
    (coherentTransform g).toContinuousLinearMap.adjoint Ψ =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ((Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ) p) •
          coherentState g p.1 p.2 ∂liouvilleMeasure d :=
  (isOverfilling_coherentState g).adjoint_transform_eq_integral Ψ hint

private lemma partialCoordComplex_mul_real_left {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialCoordComplex (fun w ↦ (u w : ℂ) * ψ w) i x =
      (partialCoord u i x : ℂ) * ψ x + (u x : ℂ) * partialCoordComplex ψ i x := by
  have hu1 : HasFDerivAt (fun w ↦ (u w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ u x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hψ1 : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    (hψ.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  rw [partialCoordComplex_def]
  change (fderiv ℝ ((fun w ↦ (u w : ℂ)) * ψ) x) (EuclideanSpace.single i 1) = _
  rw [(hu1.mul hψ1).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, partialCoord_def, partialCoordComplex_def]
  ring

private lemma norm_sq_ofReal_mul_add_ofReal_mul (a b : ℝ) (u v : ℂ) :
    ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * (u.re * v.re + u.im * v.im) + b ^ 2 * ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private lemma integral_freqMeasure_coord_sq_inner_coherentState {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    ∫ ξ, (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2 ∂(freqMeasure (n + 1)) =
    ∫ x, ‖partialCoordComplex (fun w ↦ (g (w - y) : ℂ) * ψ w) i x‖ ^ 2 := by
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun w ↦ (g (w - y) : ℂ) * ψ w
  have hg_smooth : ContDiff ℝ 2 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_smooth : ContDiff ℝ 2 F :=
    (Complex.ofRealCLM.contDiff.comp (hg_smooth.comp (contDiff_id.sub contDiff_const))).mul
      hψ_smooth
  have hF_supp : HasCompactSupport F := hψ_supp.mul_left
  have hF_int : Integrable F volume :=
    hF_smooth.continuous.integrable_of_hasCompactSupport hF_supp
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable two_ne_zero
  have hfderiv_int : Integrable (fderiv ℝ F) volume :=
    (hF_smooth.continuous_fderiv two_ne_zero).integrable_of_hasCompactSupport (hF_supp.fderiv ℝ)
  let dF : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := partialCoordComplex F i
  have hdF_smooth : ContDiff ℝ 1 dF := contDiff_partialCoordComplex hF_smooth i
  have hdF_supp : HasCompactSupport dF := by
    refine (hF_supp.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
      ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
    by_contra hnot
    have h0 : fderiv ℝ F =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    simp [dF, partialCoordComplex_def, h0.eq_of_nhds] at hx
  have hdF_int : Integrable dF volume :=
    hdF_smooth.continuous.integrable_of_hasCompactSupport hdF_supp
  have hdF_memLp : MemLp dF 2 volume :=
    hdF_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hdF_supp
  have hfourier_dF (η : EuclideanSpace ℝ (Fin (n + 1))) :
      (𝓕 dF) η = (2 * Real.pi * Complex.I * ↑(η i)) * (𝓕 F) η := by
    have h1 := congrArg (fun L ↦ L (EuclideanSpace.single i 1))
      (congrFun (Real.fourier_fderiv hF_int hF_diff hfderiv_int) η)
    have h2 : (𝓕 (fderiv ℝ F) η) (EuclideanSpace.single i 1) = (𝓕 dF) η :=
      Real.fourier_continuousLinearMap_apply hfderiv_int
    have hinner : ((innerSL ℝ) η) (EuclideanSpace.single i 1) = η i := by
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [h2] at h1
    simpa [VectorFourier.fourierSMulRight_apply, hinner, Complex.real_smul, mul_assoc] using h1
  have hfourier_F (η : EuclideanSpace ℝ (Fin (n + 1))) :
      (𝓕 F) η = ⟪coherentState g ((2 * Real.pi) • η) y, ψLp⟫_ℂ := by
    rw [L2.inner_def, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coherentState g ((2 * Real.pi) • η) y, hψLp] with x hcs hψx
    rw [RCLike.inner_apply, hcs, hψx, coherentStateFun_apply, Circle.smul_def,
      Real.fourierChar_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, real_inner_comm]
    have harg : (↑(2 * Real.pi * -⟪η, x⟫_ℝ) : ℂ) * Complex.I =
        -Complex.I * ↑⟪(2 * Real.pi) • η, x⟫_ℝ := by
      rw [real_inner_smul_left]; push_cast; ring
    rw [harg]; dsimp only [F]; ring
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hscale : ∫ η : EuclideanSpace ℝ (Fin (n + 1)),
      (((2 * Real.pi) • η) i) ^ 2 * ‖⟪coherentState g ((2 * Real.pi) • η) y, ψLp⟫_ℂ‖ ^ 2 =
      ((2 * Real.pi) ^ (n + 1))⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin (n + 1)), (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2 := by
    have h := Measure.integral_comp_smul_of_nonneg (hR := h2pi_pos.le) volume
      (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2)
      (2 * Real.pi)
    simpa [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using h
  rw [freqMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← hscale]
  have hplanch : ∫ η, ‖(𝓕 dF) η‖ ^ 2 = ∫ x, ‖dF x‖ ^ 2 := by
    have hfour_mem := MeasureTheory.Integrable.memLp_fourier_two hdF_int hdF_memLp
    have heq : ‖hfour_mem.toLp (𝓕 dF)‖ ^ 2 = ‖hdF_memLp.toLp dF‖ ^ 2 := by
      rw [Lp.norm_toLp _ hfour_mem, Lp.norm_toLp _ hdF_memLp,
        MeasureTheory.Integrable.eLpNorm_fourier_two_eq hdF_int hdF_memLp]
    rw [l2_norm_sq_eq_integral_general, l2_norm_sq_eq_integral_general] at heq
    calc ∫ η, ‖(𝓕 dF) η‖ ^ 2
        = ∫ η, ‖(hfour_mem.toLp (𝓕 dF) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) η‖ ^ 2 :=
          integral_congr_ae (hfour_mem.coeFn_toLp.mono fun η hη ↦ by dsimp only; rw [hη])
      _ = ∫ x, ‖(hdF_memLp.toLp dF : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x‖ ^ 2 := heq
      _ = ∫ x, ‖dF x‖ ^ 2 :=
          integral_congr_ae (hdF_memLp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hpoint_eq : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (((2 * Real.pi) • η) i) ^ 2 * ‖⟪coherentState g ((2 * Real.pi) • η) y, ψLp⟫_ℂ‖ ^ 2) =
      fun η ↦ ‖(𝓕 dF) η‖ ^ 2 := by
    ext η
    rw [hfourier_dF, hfourier_F, PiLp.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    ring_nf; rw [sq_abs]; ring
  rw [hpoint_eq]
  exact hplanch

private lemma integrable_coord_sq_inner_coherentState_freqMeasure {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    Integrable (fun ξ ↦ (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2)
      (freqMeasure (n + 1)) := by
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun w ↦ (g (w - y) : ℂ) * ψ w
  have hg_smooth : ContDiff ℝ 2 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_smooth : ContDiff ℝ 2 F :=
    (Complex.ofRealCLM.contDiff.comp (hg_smooth.comp (contDiff_id.sub contDiff_const))).mul
      hψ_smooth
  have hF_supp : HasCompactSupport F := hψ_supp.mul_left
  have hF_int : Integrable F volume :=
    hF_smooth.continuous.integrable_of_hasCompactSupport hF_supp
  have hfderiv_int : Integrable (fderiv ℝ F) volume :=
    (hF_smooth.continuous_fderiv two_ne_zero).integrable_of_hasCompactSupport (hF_supp.fderiv ℝ)
  let dF : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := partialCoordComplex F i
  have hdF_supp : HasCompactSupport dF := by
    refine (hF_supp.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
      ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
    by_contra hnot
    simp [dF, partialCoordComplex_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds] at hx
  have hdF_int : Integrable dF volume :=
    (contDiff_partialCoordComplex hF_smooth i).continuous.integrable_of_hasCompactSupport hdF_supp
  have hdF_memLp : MemLp dF 2 volume :=
    (contDiff_partialCoordComplex hF_smooth i).continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := volume) hdF_supp
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [freqMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integrable_comp_smul_iff volume _ h2pi_pos.ne']
  have h_eq : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (((2 * Real.pi) • η) i) ^ 2 * ‖⟪coherentState g ((2 * Real.pi) • η) y, ψLp⟫_ℂ‖ ^ 2) =
      fun η ↦ ‖(𝓕 dF) η‖ ^ 2 := by
    ext η
    have h1 := congrArg (fun L ↦ L (EuclideanSpace.single i 1))
      (congrFun (Real.fourier_fderiv hF_int (hF_smooth.differentiable two_ne_zero) hfderiv_int) η)
    have h2 : (𝓕 (fderiv ℝ F) η) (EuclideanSpace.single i 1) = (𝓕 dF) η :=
      Real.fourier_continuousLinearMap_apply hfderiv_int
    have hinner : ((innerSL ℝ) η) (EuclideanSpace.single i 1) = η i := by
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [h2] at h1
    have h3 : (𝓕 F) η = ⟪coherentState g ((2 * Real.pi) • η) y, ψLp⟫_ℂ := by
      rw [L2.inner_def, Real.fourier_eq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_coherentState g ((2 * Real.pi) • η) y, hψLp] with x hcs hψx
      rw [RCLike.inner_apply, hcs, hψx, coherentStateFun_apply, Circle.smul_def,
        Real.fourierChar_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, real_inner_comm]
      have harg : (↑(2 * Real.pi * -⟪η, x⟫_ℝ) : ℂ) * Complex.I =
          -Complex.I * ↑⟪(2 * Real.pi) • η, x⟫_ℝ := by
        rw [real_inner_smul_left]; push_cast; ring
      rw [harg]; dsimp only [F]; ring
    have hneg_inner : ((-innerSL ℝ) η) (EuclideanSpace.single i 1) = -η i := by
      change -((innerSL ℝ) η (EuclideanSpace.single i 1)) = -η i
      rw [hinner]
    rw [h1, VectorFourier.fourierSMulRight_apply, h3, PiLp.smul_apply, smul_eq_mul,
      hneg_inner, Complex.real_smul, norm_smul, norm_mul, norm_neg,
      Complex.norm_mul, Complex.norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    ring_nf; rw [sq_abs]; ring
  rw [h_eq]
  exact (MeasureTheory.Integrable.memLp_fourier_two hdF_int hdF_memLp).integrable_norm_pow
    two_ne_zero

private lemma hasCompactSupport_prod_shift {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_supp : HasCompactSupport u)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_supp : HasCompactSupport v) :
    HasCompactSupport (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u (q.2 - q.1) * v q.2) := by
  obtain ⟨R₁, hR₁⟩ := hu_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨R₂, hR₂⟩ := hv_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₁ 0 + max R₂ 0
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).of_isClosed_subset
    (isClosed_tsupport _) (IsClosed.closure_subset_iff
      ((isCompact_closedBall _ R).prod (isCompact_closedBall _ R)).isClosed |>.mpr fun q hq ↦ ?_)
  rw [Function.mem_support] at hq
  have hu_nz : u (q.2 - q.1) ≠ 0 := left_ne_zero_of_mul hq
  have hv_nz : v q.2 ≠ 0 := right_ne_zero_of_mul hq
  have h1 : ‖q.2 - q.1‖ ≤ max R₁ 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ (subset_tsupport _ hu_nz) :
      ‖q.2 - q.1‖ ≤ R₁).trans (le_max_left R₁ 0)
  have h2 : ‖q.2‖ ≤ max R₂ 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ (subset_tsupport _ hv_nz) :
      ‖q.2‖ ≤ R₂).trans (le_max_left R₂ 0)
  have hq1 : ‖q.1‖ ≤ R := by
    calc ‖q.1‖ = ‖q.2 - (q.2 - q.1)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖q.2‖ + ‖q.2 - q.1‖ := norm_sub_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have hq2 : ‖q.2‖ ≤ R := h2.trans (by dsimp [R]; linarith [le_max_right R₁ 0])
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hq1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hq2⟩

private lemma integrable_prod_shift_term {d : ℕ}
    {w u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w q.1 * (u (q.2 - q.1) * v q.2)) (volume.prod volume) :=
  ((hw.comp continuous_fst).mul
    ((hu.comp (continuous_snd.sub continuous_fst)).mul (hv.comp continuous_snd))
    ).integrable_of_hasCompactSupport ((hasCompactSupport_prod_shift hu_supp hv_supp).mul_left)

private lemma integrable_y_shift_term {d : ℕ}
    {w u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : Continuous w) (hu : Continuous u)
    (hu_supp : HasCompactSupport u) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ w y * (u (x - y) * v x)) volume :=
  (hw.mul ((hu.comp (continuous_const.sub continuous_id)).mul continuous_const)
    ).integrable_of_hasCompactSupport
      (((hu_supp.comp_homeomorph (Homeomorph.subLeft x)).mul_right).mul_left)

private lemma partialCoord_sub_right {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) (y x : EuclideanSpace ℝ (Fin d)) :
    partialCoord (fun z ↦ f (z - y)) i x = partialCoord f i (x - y) := by
  have hd : HasFDerivAt (fun z ↦ f (z - y))
      ((fderiv ℝ f (x - y)).comp (ContinuousLinearMap.id ℝ _)) x :=
    ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp x
      ((hasFDerivAt_id x).sub_const y)
  simp [partialCoord_def, hd.fderiv]

private lemma hasCompactSupport_re_mul_add_im_mul {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ (u x).re * (v x).re + (u x).im * (v x).im) :=
  ((hu.comp_left (g := Complex.re) Complex.zero_re).mul_right).add
    ((hu.comp_left (g := Complex.im) Complex.zero_im).mul_right)

private lemma continuous_shift_weighted_integral {d : ℕ}
    {wgt u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwgt_cont : Continuous wgt) (hwgt_nn : ∀ y, 0 ≤ wgt y)
    (hu_cont : Continuous u) (hu_supp : HasCompactSupport u) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, wgt y * u (x - y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨Ru, hRu⟩ := hu_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨Mu, hMu⟩ := hu_supp.exists_bound_of_continuous hu_cont
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (‖x₀‖ + 1 + max Ru 0)
  refine continuousAt_of_dominated (bound := B.indicator fun y ↦ wgt y * |Mu|) ?_ ?_ ?_ ?_
  · exact .of_forall fun x ↦
      (hwgt_cont.mul (hu_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine .of_forall fun y ↦ ?_
    by_cases hyB : y ∈ B
    · simp only [hyB, indicator_of_mem, norm_mul, Real.norm_of_nonneg (hwgt_nn y)]
      exact mul_le_mul_of_nonneg_left ((hMu (x - y)).trans (le_abs_self Mu)) (hwgt_nn y)
    · have hnot : u (x - y) = 0 := by
        by_contra hnz
        have hxy : ‖x - y‖ ≤ Ru := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hRu (subset_tsupport _ hnz)
        have hx0 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hy_in : y ∈ B := by
          simp only [B, Metric.mem_closedBall, dist_zero_right]
          calc ‖y‖ = ‖(x - x₀) + x₀ - (x - y)‖ := by abel_nf
            _ ≤ ‖(x - x₀) + x₀‖ + ‖x - y‖ := norm_sub_le _ _
            _ ≤ ‖x - x₀‖ + ‖x₀‖ + ‖x - y‖ := by linarith [norm_add_le (x - x₀) x₀]
            _ ≤ ‖x₀‖ + 1 + max Ru 0 := by linarith [le_max_left Ru 0]
        exact hyB hy_in
      simp [hyB, hnot]
  · exact ((hwgt_cont.mul (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ |Mu|)
      ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  · exact .of_forall fun y ↦
      (continuous_const.mul (hu_cont.comp (continuous_id.sub continuous_const))).continuousAt

private lemma hasCompactSupport_partialCoordComplex {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ_supp : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (partialCoordComplex ψ i) := by
  refine (hψ_supp.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
    ((isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_)
  by_contra hnot
  simp [partialCoordComplex_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds] at hx

private lemma integrable_shift_expansion {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hwgt_cont : Continuous wgt)
    (i : Fin (n + 1)) :
    Integrable (fun q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      wgt q.1 * ((partialCoord g i (q.2 - q.1)) ^ 2 * ‖ψ q.2‖ ^ 2) +
      (2 * wgt q.1) * ((partialCoord g i (q.2 - q.1) * g (q.2 - q.1)) *
        ((ψ q.2).re * (partialCoordComplex ψ i q.2).re +
          (ψ q.2).im * (partialCoordComplex ψ i q.2).im)) +
      wgt q.1 * (g (q.2 - q.1) ^ 2 * ‖partialCoordComplex ψ i q.2‖ ^ 2))
      (volume.prod volume) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_dg := (contDiff_partialCoord hg1 i).continuous
  have hcont_dψ := (contDiff_partialCoordComplex hψ_smooth i).continuous
  have hsupp_dg := hasCompactSupport_partialCoord g.compactSupport i
  have hsupp_dψ := hasCompactSupport_partialCoordComplex hψ_supp i
  refine ((integrable_prod_shift_term (u := fun z ↦ (partialCoord g i z) ^ 2)
      (v := fun z ↦ ‖ψ z‖ ^ 2) hwgt_cont (by fun_prop) (by fun_prop)
      (hsupp_dg.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
      (hψ_supp.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp))).add
    (integrable_prod_shift_term (continuous_const.mul hwgt_cont) (hcont_dg.mul g.continuous)
      (((Complex.continuous_re.comp hψ_smooth.continuous).mul
          (Complex.continuous_re.comp hcont_dψ)).add
        ((Complex.continuous_im.comp hψ_smooth.continuous).mul
          (Complex.continuous_im.comp hcont_dψ)))
      hsupp_dg.mul_right (hasCompactSupport_re_mul_add_im_mul hψ_supp))).add
    (integrable_prod_shift_term (u := fun z ↦ g z ^ 2)
      (v := fun z ↦ ‖partialCoordComplex ψ i z‖ ^ 2) hwgt_cont (by fun_prop) (by fun_prop)
      (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
      (hsupp_dψ.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)))

private lemma integral_freqMeasure_weight_coord_sq {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ ξ, wgt y * (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2 ∂(freqMeasure (n + 1))) =
      ∫ x, (wgt y * ((partialCoord g i (x - y)) ^ 2 * ‖ψ x‖ ^ 2) +
        (2 * wgt y) * ((partialCoord g i (x - y) * g (x - y)) *
          ((ψ x).re * (partialCoordComplex ψ i x).re +
            (ψ x).im * (partialCoordComplex ψ i x).im)) +
        wgt y * (g (x - y) ^ 2 * ‖partialCoordComplex ψ i x‖ ^ 2)) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ1 : ContDiff ℝ 1 ψ := hψ_smooth.of_le (by norm_num)
  simp_rw [mul_assoc (wgt y)]
  rw [integral_const_mul,
    integral_freqMeasure_coord_sq_inner_coherentState g hψ_smooth hψ_supp ψLp hψLp y i,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [partialCoordComplex_mul_real_left
    (u := fun z ↦ g (z - y)) (hg1.comp (contDiff_id.sub contDiff_const)) hψ1 i x,
    partialCoord_sub_right hg1 i y x, norm_sq_ofReal_mul_add_ofReal_mul]
  ring

/-- Integrability of `w(y) ξᵢ² |⟪e_{ξ,y}, ψ⟫|²` with respect to Liouville measure for
`ψ ∈ C²_c(ℝⁿ⁺¹)` and any continuous nonnegative weight `w`. -/
theorem integrable_liouville_weight_coord_sq {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hwgt_cont : Continuous wgt)
    (hwgt_nn : ∀ y, 0 ≤ wgt y) (i : Fin (n + 1)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      wgt p.2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  rw [liouvilleMeasure_eq_prod]
  have hslice_int : Integrable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∫ ξ, wgt y * (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2 ∂(freqMeasure (n + 1)))
      volume :=
    (integrable_shift_expansion g hψ_smooth hψ_supp wgt hwgt_cont i).integral_prod_left.congr
      (.of_forall fun y ↦
        (integral_freqMeasure_weight_coord_sq g hψ_smooth hψ_supp ψLp hψLp wgt i y).symm)
  have hinner_int (y : EuclideanSpace ℝ (Fin (n + 1))) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦
        wgt y * (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2)
        (freqMeasure (n + 1)) := by
    simp_rw [mul_assoc (wgt y)]
    exact (integrable_coord_sq_inner_coherentState_freqMeasure g hψ_smooth hψ_supp ψLp hψLp y i
      ).const_mul (wgt y)
  have hcont_cs := continuous_coherentState g
  have hcont_orig : Continuous fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦
      wgt p.2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2 :=
    ((hwgt_cont.comp continuous_snd).mul
      (((EuclideanSpace.proj i).continuous.comp continuous_fst).pow 2)).mul
      (((continuous_inner.comp ((hcont_cs.comp (continuous_fst.prodMk continuous_snd)).prodMk
        continuous_const)).norm).pow 2)
  rw [integrable_prod_iff' hcont_orig.aestronglyMeasurable]
  refine ⟨.of_forall hinner_int, hslice_int.congr (.of_forall fun y ↦ ?_)⟩
  simp_rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (hwgt_nn y) (sq_nonneg _)) (sq_nonneg _))]

private lemma integral_shift_expansion_x {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hwgt_cont : Continuous wgt)
    (i : Fin (n + 1)) (W_dg W_g : ℝ → ℝ)
    (hW_dg : ∀ x, (∫ y, wgt y * (partialCoord g i (x - y)) ^ 2) = W_dg (x 0))
    (hW_cross : ∀ x, (∫ y, wgt y * (partialCoord g i (x - y) * g (x - y))) = 0)
    (hW_g : ∀ x, (∫ y, wgt y * g (x - y) ^ 2) = W_g (x 0))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (∫ y : EuclideanSpace ℝ (Fin (n + 1)),
      (wgt y * ((partialCoord g i (x - y)) ^ 2 * ‖ψ x‖ ^ 2) +
        (2 * wgt y) * ((partialCoord g i (x - y) * g (x - y)) *
          ((ψ x).re * (partialCoordComplex ψ i x).re +
            (ψ x).im * (partialCoordComplex ψ i x).im)) +
        wgt y * (g (x - y) ^ 2 * ‖partialCoordComplex ψ i x‖ ^ 2))) =
      W_dg (x 0) * ‖ψ x‖ ^ 2 + W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2 := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_dg := (contDiff_partialCoord hg1 i).continuous
  have hsupp_dg := hasCompactSupport_partialCoord g.compactSupport i
  have hiA := integrable_y_shift_term (w := wgt) (u := fun z ↦ (partialCoord g i z) ^ 2)
    (v := fun z ↦ ‖ψ z‖ ^ 2) hwgt_cont (by fun_prop)
    (hsupp_dg.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)) x
  have hiB := integrable_y_shift_term (w := fun y ↦ 2 * wgt y)
    (u := fun z ↦ partialCoord g i z * g z)
    (v := fun z ↦ (ψ z).re * (partialCoordComplex ψ i z).re +
      (ψ z).im * (partialCoordComplex ψ i z).im)
    (continuous_const.mul hwgt_cont) (hcont_dg.mul g.continuous) hsupp_dg.mul_right x
  have hiC := integrable_y_shift_term (w := wgt) (u := fun z ↦ g z ^ 2)
    (v := fun z ↦ ‖partialCoordComplex ψ i z‖ ^ 2) hwgt_cont (by fun_prop)
    (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)) x
  let fA : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ wgt y * ((partialCoord g i (x - y)) ^ 2 * ‖ψ x‖ ^ 2)
  let fB : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
    (2 * wgt y) * ((partialCoord g i (x - y) * g (x - y)) *
      ((ψ x).re * (partialCoordComplex ψ i x).re +
        (ψ x).im * (partialCoordComplex ψ i x).im))
  let fC : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ wgt y * (g (x - y) ^ 2 * ‖partialCoordComplex ψ i x‖ ^ 2)
  change ∫ y, ((fA y + fB y) + fC y) = _
  rw [integral_add (f := fun y ↦ fA y + fB y) (g := fC) (hiA.add hiB) hiC,
    integral_add (f := fA) (g := fB) hiA hiB]
  have hA_val : (∫ y, fA y) = W_dg (x 0) * ‖ψ x‖ ^ 2 := by
    dsimp only [fA]; simp_rw [← mul_assoc]; rw [integral_mul_const, hW_dg x]
  have hB_val : (∫ y, fB y) = 0 := by
    have hBeq : fB = fun y ↦ (wgt y * (partialCoord g i (x - y) * g (x - y))) *
        (2 * ((ψ x).re * (partialCoordComplex ψ i x).re +
          (ψ x).im * (partialCoordComplex ψ i x).im)) := by ext y; dsimp only [fB]; ring
    rw [hBeq, integral_mul_const, hW_cross x, zero_mul]
  have hC_val : (∫ y, fC y) = W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2 := by
    dsimp only [fC]; simp_rw [← mul_assoc]; rw [integral_mul_const, hW_g x]
  rw [hA_val, hB_val, hC_val, add_zero]

private lemma integral_liouville_weight_coord_sq_step1 {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hwgt_cont : Continuous wgt)
    (hwgt_nn : ∀ y, 0 ≤ wgt y) (i : Fin (n + 1)) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      wgt p.2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      ∫ x, ∫ y, (wgt y * ((partialCoord g i (x - y)) ^ 2 * ‖ψ x‖ ^ 2) +
        (2 * wgt y) * ((partialCoord g i (x - y) * g (x - y)) *
          ((ψ x).re * (partialCoordComplex ψ i x).re +
            (ψ x).im * (partialCoordComplex ψ i x).im)) +
        wgt y * (g (x - y) ^ 2 * ‖partialCoordComplex ψ i x‖ ^ 2)) := by
  have : SFinite (freqMeasure (n + 1)) := by rw [freqMeasure_def]; infer_instance
  have hABC_int := integrable_shift_expansion g hψ_smooth hψ_supp wgt hwgt_cont i
  have hprod_int := integrable_liouville_weight_coord_sq g hψ_smooth hψ_supp ψLp hψLp
    wgt hwgt_cont hwgt_nn i
  rw [liouvilleMeasure_eq_prod] at hprod_int ⊢
  rw [integral_prod_symm _ hprod_int]
  have hswap : (∫ y, ∫ ξ, wgt y * (ξ i) ^ 2 * ‖⟪coherentState g ξ y, ψLp⟫_ℂ‖ ^ 2
      ∂(freqMeasure (n + 1))) =
      ∫ q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (wgt q.1 * ((partialCoord g i (q.2 - q.1)) ^ 2 * ‖ψ q.2‖ ^ 2) +
          (2 * wgt q.1) * ((partialCoord g i (q.2 - q.1) * g (q.2 - q.1)) *
            ((ψ q.2).re * (partialCoordComplex ψ i q.2).re +
              (ψ q.2).im * (partialCoordComplex ψ i q.2).im)) +
          wgt q.1 * (g (q.2 - q.1) ^ 2 * ‖partialCoordComplex ψ i q.2‖ ^ 2))
      ∂(volume.prod volume) := by
    rw [integral_prod _ hABC_int]
    exact integral_congr_ae (.of_forall
      (integral_freqMeasure_weight_coord_sq g hψ_smooth hψ_supp ψLp hψLp wgt i))
  rw [hswap, integral_prod_symm _ hABC_int]

private lemma integral_liouville_weight_coord_sq {n : ℕ} (g : CoherentWindow (n + 1))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ)
    (ψLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
    (hψLp : (ψLp : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume] ψ)
    (wgt : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hwgt_cont : Continuous wgt)
    (hwgt_nn : ∀ y, 0 ≤ wgt y) (i : Fin (n + 1)) (W_dg W_g : ℝ → ℝ)
    (hW_dg : ∀ x, (∫ y, wgt y * (partialCoord g i (x - y)) ^ 2) = W_dg (x 0))
    (hW_cross : ∀ x, (∫ y, wgt y * (partialCoord g i (x - y) * g (x - y))) = 0)
    (hW_g : ∀ x, (∫ y, wgt y * g (x - y) ^ 2) = W_g (x 0)) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      wgt p.2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      (∫ x, W_dg (x 0) * ‖ψ x‖ ^ 2) +
        (∫ x, W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2) := by
  have hg1 : ContDiff ℝ 1 g := g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont_dg := (contDiff_partialCoord (m := 0) hg1 i).continuous
  have hcont_dψ := (contDiff_partialCoordComplex (m := 1) hψ_smooth i).continuous
  have hsupp_dg := hasCompactSupport_partialCoord g.compactSupport i
  have hsupp_dψ := hasCompactSupport_partialCoordComplex hψ_supp i
  have hWdg_cont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ W_dg (x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ W_dg (x 0)) =
        fun x ↦ ∫ y, wgt y * (partialCoord g i (x - y)) ^ 2 := funext fun x ↦ (hW_dg x).symm
    rw [heq]
    exact continuous_shift_weighted_integral (u := fun z ↦ (partialCoord g i z) ^ 2)
      hwgt_cont hwgt_nn
      (continuous_iff_continuousAt.mpr fun z ↦ (hcont_dg.continuousAt (x := z)).pow 2)
      (hsupp_dg.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hWg_cont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ W_g (x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ W_g (x 0)) =
        fun x ↦ ∫ y, wgt y * g (x - y) ^ 2 := funext fun x ↦ (hW_g x).symm
    rw [heq]
    exact continuous_shift_weighted_integral (u := fun z ↦ g z ^ 2)
      hwgt_cont hwgt_nn
      (continuous_iff_continuousAt.mpr fun z ↦ (g.continuous.continuousAt (x := z)).pow 2)
      (g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hi_lhs : Integrable (fun x ↦ W_dg (x 0) * ‖ψ x‖ ^ 2) volume :=
    (hWdg_cont.mul
      ((continuous_pow 2).comp hψ_smooth.continuous.norm)).integrable_of_hasCompactSupport
      ((hψ_supp.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)).mul_left)
  have hi_rhs : Integrable (fun x ↦ W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2) volume :=
    (hWg_cont.mul ((continuous_pow 2).comp hcont_dψ.norm)).integrable_of_hasCompactSupport
      ((hsupp_dψ.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)).mul_left)
  calc ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        wgt p.2 * (p.1 i) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2
        ∂liouvilleMeasure (n + 1)
      = ∫ x, ∫ y, (wgt y * ((partialCoord g i (x - y)) ^ 2 * ‖ψ x‖ ^ 2) +
          (2 * wgt y) * ((partialCoord g i (x - y) * g (x - y)) *
            ((ψ x).re * (partialCoordComplex ψ i x).re +
              (ψ x).im * (partialCoordComplex ψ i x).im)) +
          wgt y * (g (x - y) ^ 2 * ‖partialCoordComplex ψ i x‖ ^ 2)) :=
        integral_liouville_weight_coord_sq_step1 g hψ_smooth hψ_supp ψLp hψLp
          wgt hwgt_cont hwgt_nn i
    _ = ∫ x, (W_dg (x 0) * ‖ψ x‖ ^ 2 + W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2) :=
        integral_congr_ae (.of_forall
          (integral_shift_expansion_x g wgt hwgt_cont i W_dg W_g hW_dg hW_cross hW_g))
    _ = (∫ x, W_dg (x 0) * ‖ψ x‖ ^ 2) +
          (∫ x, W_g (x 0) * ‖partialCoordComplex ψ i x‖ ^ 2) :=
        integral_add hi_lhs hi_rhs

/-- Integrability of `ξ₀² |⟪e_{ξ,y}, ψ⟫|²` with respect to Liouville measure for
`ψ ∈ C²_c(ℝⁿ⁺¹)`. -/
theorem integrable_xi0_sq_norm_coherentTransform_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      (p.1 0) ^ 2 *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) := by
  have hm := hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψ_supp
  simpa only [one_mul] using integrable_liouville_weight_coord_sq g hψ_smooth hψ_supp
    (hm.toLp ψ) hm.coeFn_toLp (fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) 0

/-- Frequency-`ξ₀` quadratic-form identity for the coherent state transform on `C²_c(ℝⁿ⁺¹)`. -/
theorem integral_xi0_sq_norm_coherentTransform_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      (p.1 0) ^ 2 *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      (∫ x, ‖partialCoordComplex ψ 0 x‖ ^ 2) +
        windowMomentC1 g * (∫ x, ‖ψ x‖ ^ 2) := by
  have hm := hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψ_supp
  have h := integral_liouville_weight_coord_sq g hψ_smooth hψ_supp (hm.toLp ψ) hm.coeFn_toLp
    (fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) 0
    (fun _ ↦ windowMomentC1 g) (fun _ ↦ (1 : ℝ))
    (fun x ↦ by
      simp only [one_mul]
      exact integral_sub_left_eq_self (fun z ↦ (partialCoord g 0 z) ^ 2) volume x)
    (fun x ↦ by
      simp only [one_mul]
      rw [integral_sub_left_eq_self (fun z ↦ partialCoord g 0 z * g z) volume x]
      exact integral_partialCoord0_mul_self_eq_zero g)
    (fun x ↦ by
      simp only [one_mul]
      rw [integral_sub_left_eq_self (fun z ↦ g z ^ 2) volume x]
      exact g.l2_norm_sq)
  simp only [one_mul, integral_const_mul] at h
  exact h.trans (add_comm _ _)

private lemma partialCoord_even_neg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_even : ∀ z, f (-z) = f z)
    (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    partialCoord f i (-z) = -partialCoord f i z := by
  have h1 : HasFDerivAt (fun w ↦ f (-w))
      ((fderiv ℝ f (-z)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
    (hf_diff (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have h2 : (fun w ↦ f (-w)) = f := funext hf_even
  rw [h2] at h1
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    h1.fderiv
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h3
  rw [partialCoord_def, partialCoord_def]
  linarith [h3]

private lemma integrable_liouville_exp_coord_sq_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (j : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) := by
  have hm := hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψ_supp
  exact integrable_liouville_weight_coord_sq g hψ_smooth hψ_supp (hm.toLp ψ) hm.coeFn_toLp
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * y 0)) (by fun_prop)
    (fun _ ↦ Real.exp_nonneg _) j.succ

/-- Weighted transversal-coordinate quadratic-form identity `e^{2y₀} ξⱼ₊₁²` for the coherent
state transform on `C²_c(ℝⁿ⁺¹)`. -/
theorem integral_liouville_exp_coord_sq_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (j : Fin n) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        (∫ x, Real.exp (2 * x 0) * ‖ψ x‖ ^ 2) +
        windowMomentC3 g *
          (∫ x, Real.exp (2 * x 0) * ‖partialCoordComplex ψ j.succ x‖ ^ 2) := by
  have hm := hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψ_supp
  set ψLp := hm.toLp ψ
  have hg_diff : Differentiable ℝ g :=
    (g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
  have h := integral_liouville_weight_coord_sq g hψ_smooth hψ_supp ψLp hm.coeFn_toLp
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (2 * y 0)) (by fun_prop)
    (fun _ ↦ Real.exp_nonneg _) j.succ
    (fun t ↦ Real.exp (2 * t) * ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2)
    (fun t ↦ Real.exp (2 * t) * windowMomentC3 g)
    (fun x ↦ by
      have heq : (fun y ↦ Real.exp (2 * y 0) * (partialCoord g j.succ (x - y)) ^ 2) =
          fun y ↦ Real.exp (2 * x 0) *
            (Real.exp (2 * (y - x) 0) * (partialCoord g j.succ (y - x)) ^ 2) := by
        ext y
        have hneg : x - y = -(y - x) := (neg_sub y x).symm
        rw [hneg, partialCoord_even_neg hg_diff g.even, neg_sq, exp0_split y x]; ring
      rw [heq, integral_const_mul,
        integral_sub_right_eq_self
          (fun z ↦ Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) x])
    (fun x ↦ by
      have heq : (fun y ↦ Real.exp (2 * y 0) *
          (partialCoord g j.succ (x - y) * g (x - y))) =
          fun y ↦ (-Real.exp (2 * x 0)) *
            (Real.exp (2 * (y - x) 0) * (partialCoord g j.succ (y - x) * g (y - x))) := by
        ext y
        have hneg : x - y = -(y - x) := (neg_sub y x).symm
        rw [hneg, partialCoord_even_neg hg_diff g.even, g.even, exp0_split y x]; ring
      rw [heq, integral_const_mul,
        integral_sub_right_eq_self
          (fun z ↦ Real.exp (2 * z 0) * (partialCoord g j.succ z * g z)) x,
        integral_exp_partialCoord_mul_self_eq_zero g j, mul_zero])
    (fun x ↦ by
      have heq : (fun y ↦ Real.exp (2 * y 0) * g (x - y) ^ 2) =
          fun y ↦ Real.exp (2 * x 0) * (Real.exp (2 * (y - x) 0) * g (y - x) ^ 2) := by
        ext y
        have hneg : x - y = -(y - x) := (neg_sub y x).symm
        rw [hneg, g.even, exp0_split y x]; ring
      rw [heq, integral_const_mul,
        integral_sub_right_eq_self (fun z ↦ Real.exp (2 * z 0) * g z ^ 2) x]; rfl)
  have h1 : (∫ x, (Real.exp (2 * x 0) *
      ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) * ‖ψ x‖ ^ 2) =
      (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
        (∫ x, Real.exp (2 * x 0) * ‖ψ x‖ ^ 2) := by
    have ha : (fun x ↦ (Real.exp (2 * x 0) *
        ∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) * ‖ψ x‖ ^ 2) =
        fun x ↦ (∫ z, Real.exp (2 * z 0) * (partialCoord g j.succ z) ^ 2) *
          (Real.exp (2 * x 0) * ‖ψ x‖ ^ 2) := by ext x; ring
    rw [ha, integral_const_mul]
  have h2 : (∫ x, Real.exp (2 * x 0) *
      windowMomentC3 g * ‖partialCoordComplex ψ j.succ x‖ ^ 2) =
      windowMomentC3 g * (∫ x, Real.exp (2 * x 0) * ‖partialCoordComplex ψ j.succ x‖ ^ 2) := by
    have hb : (fun x ↦ Real.exp (2 * x 0) *
        windowMomentC3 g * ‖partialCoordComplex ψ j.succ x‖ ^ 2) =
        fun x ↦ windowMomentC3 g *
          (Real.exp (2 * x 0) * ‖partialCoordComplex ψ j.succ x‖ ^ 2) := by
      ext x; ring
    rw [hb, integral_const_mul]
  rw [h1, h2] at h
  exact h

/-- Integrability of `e^{2y₀} |\tilde{ξ}|² |⟪e_{ξ,y}, ψ⟫|²` with respect to Liouville measure
for `ψ ∈ C²_c(ℝⁿ⁺¹)`. -/
theorem integrable_exp_xiTilde_sq_norm_coherentTransform_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2)
      (liouvilleMeasure (n + 1)) := by
  have hsum_eq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2) =
      fun p ↦ ∑ j : Fin n, Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2 := by
    ext p; rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_eq]
  exact integrable_finsetSum _ fun j _ ↦
    integrable_liouville_exp_coord_sq_contDiff g hψ_smooth hψ_supp j

/-- Weighted transversal frequency quadratic-form identity for the coherent state transform on
`C²_c(ℝⁿ⁺¹)`. -/
theorem integral_exp_xiTilde_sq_norm_coherentTransform_contDiff {n : ℕ}
    (g : CoherentWindow (n + 1)) {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2,
          (hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
            hψ_supp).toLp ψ⟫_ℂ‖ ^ 2
      ∂liouvilleMeasure (n + 1) =
      windowMomentC2 g * (∫ x, Real.exp (2 * x 0) * ‖ψ x‖ ^ 2) +
        windowMomentC3 g *
          (∑ j : Fin n, ∫ x, Real.exp (2 * x 0) * ‖partialCoordComplex ψ j.succ x‖ ^ 2) := by
  have hm := hψ_smooth.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψ_supp
  set ψLp := hm.toLp ψ
  have hsum_eq : (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (2 * p.2 0) * (∑ j : Fin n, (p.1 j.succ) ^ 2) *
        ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2) =
      fun p ↦ ∑ j : Fin n,
        Real.exp (2 * p.2 0) * (p.1 j.succ) ^ 2 * ‖⟪coherentState g p.1 p.2, ψLp⟫_ℂ‖ ^ 2 := by
    ext p; rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum_eq, integral_finsetSum _ fun j _ ↦
    integrable_liouville_exp_coord_sq_contDiff g hψ_smooth hψ_supp j]
  simp_rw [integral_liouville_exp_coord_sq_contDiff g hψ_smooth hψ_supp]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

end HyperbolicTransformContDiff

end Papers.arxiv_2406_16657
