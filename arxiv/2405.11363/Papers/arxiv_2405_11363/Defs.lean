module
/- Source paper attribution (adapted work):
   Adapted from K. Yu. Osipenko (https://arxiv.org/abs/2405.11363v1); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2405.11363/README.md. -/
public import PaperLib.Analysis.Fourier.BochnerPlancherel
/-!
# Optimal Recovery of Linear Operators from Random Functional Information
Foundational definitions, $L_2(\mathbb{R})$ angular-frequency Fourier infrastructure, weighted
Sobolev-type ellipsoids, multiplier operators, admissible random $L_2$ observations, recovery
errors, cutoff objective, and optimal cutoff multiplier methods for K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`).
## Main declarations
* **Non-unitary angular-frequency $L_2$ Fourier transform**:
  `Papers.arxiv_2405_11363.fourierL2`, `Papers.arxiv_2405_11363.fourierL2_def`,
  `Papers.arxiv_2405_11363.fourierL2_apply`, `Papers.arxiv_2405_11363.fourierL2_symm_apply`,
  `norm_sq_fourierL2`, `norm_sq_eq_inv_two_pi_mul_fourierL2`,
  `Papers.arxiv_2405_11363.integral_norm_sq_eq_inv_two_pi_fourierL2`,
  `coeFn_fourierL2_toLp`, `coeFn_fourierL2_symm_toLp`.
* **Weighted $L_2$ ellipsoids and multiplier operator $\Lambda$**:
  `memWeightedL2Subspace`, `memWeightedL2Subspace_iff`,
  `weightedL2Ellipsoid`, `mem_weightedL2Ellipsoid_iff`,
  `Papers.arxiv_2405_11363.zero_mem_weightedL2Ellipsoid`,
  `Papers.arxiv_2405_11363.memWeightedL2Subspace_of_mem_weightedL2Ellipsoid`,
  `Papers.arxiv_2405_11363.weighted_integral_le_one_of_mem_weightedL2Ellipsoid`,
  `Papers.arxiv_2405_11363.mulOp`, `Papers.arxiv_2405_11363.mulOp_def`,
  `Papers.arxiv_2405_11363.coeFn_mulOp`, `Papers.arxiv_2405_11363.mulOp_zero`,
  `Papers.arxiv_2405_11363.norm_sq_mulOp`, `Papers.arxiv_2405_11363.mulOp_add`,
  `Papers.arxiv_2405_11363.mulOp_sub`, `Papers.arxiv_2405_11363.mulOp_neg`,
  `Papers.arxiv_2405_11363.mulOp_smul`, `Papers.arxiv_2405_11363.pos_of_ae_pos_of_antitoneOn`,
  `Papers.arxiv_2405_11363.memLp_mul_of_memLp_of_weighted_integrable`,
  `Papers.arxiv_2405_11363.memLp_mul_of_memWeightedL2Subspace`,
  `continuousOn_ratio_Ioi`, `continuousOn_inv_ratio_Ioi`.
* **Random $L_2$ functions, admissibility, and recovery errors**:
  `Papers.arxiv_2405_11363.RandomL2Fun`, `Papers.arxiv_2405_11363.RandomL2Fun.toLp`,
  `Papers.arxiv_2405_11363.RandomL2Fun.toLp_def`, `Papers.arxiv_2405_11363.RandomL2Fun.coeFn_toLp`,
  `RandomL2Fun.measurable_eval`, `RandomL2Fun.measurable_eval_swap`,
  `admissibleRandomL2Funs`, `mem_admissibleRandomL2Funs_iff`,
  `mem_admissibleRandomL2Funs_ae_mean`, `mem_admissibleRandomL2Funs_ae_var`,
  `mem_admissibleRandomL2Funs_eq1`, `mem_admissibleRandomL2Funs_eq2`,
  `Papers.arxiv_2405_11363.constRandomL2Fun`, `Papers.arxiv_2405_11363.constRandomL2Fun_def`,
  `Papers.arxiv_2405_11363.constRandomL2Fun_eval`, `Papers.arxiv_2405_11363.constRandomL2Fun_toLp`,
  `constRandomL2Fun_mem_admissible`, `rademacherShiftRandomL2Fun`,
  `rademacherShiftRandomL2Fun_def`, `rademacherShiftRandomL2Fun_eval`,
  `rademacherShiftRandomL2Fun_var_on_Icc`, `rademacherShiftRandomL2Fun_mem_admissible`,
  `Papers.arxiv_2405_11363.methodErrorSq`, `Papers.arxiv_2405_11363.methodErrorSq_def`,
  `Papers.arxiv_2405_11363.methodErrorSq_empty`, `Papers.arxiv_2405_11363.methodError`,
  `Papers.arxiv_2405_11363.methodError_def`, `Papers.arxiv_2405_11363.methodError_nonneg`,
  `optimalRecoveryErrorSq`, `optimalRecoveryErrorSq_def`,
  `optimalRecoveryErrorSq_empty`, `optimalRecoveryError`,
  `optimalRecoveryError_def`, `optimalRecoveryError_nonneg`,
  `Papers.arxiv_2405_11363.le_methodErrorSq`, `Papers.arxiv_2405_11363.methodErrorSq_le`,
  `optimalRecoveryErrorSq_le`, `le_optimalRecoveryErrorSq`,
  `methodError_eq_of_sq_eq`, `optimalRecoveryError_eq_of_sq_eq`.
* **Cutoff objective, existence of $t_\delta$, optimal multiplier method, and non-vacuity**:
  `Papers.arxiv_2405_11363.cutoffIntegrand`, `Papers.arxiv_2405_11363.cutoffIntegrand_def`,
  `Papers.arxiv_2405_11363.cutoffIntegrand_self`, `Papers.arxiv_2405_11363.cutoffIntegrand_zero_nu`,
  `Papers.arxiv_2405_11363.cutoffObjective`, `Papers.arxiv_2405_11363.cutoffObjective_def`,
  `cutoffObjective_zero`, `cutoffObjective_eq_intervalIntegral`,
  `cutoffIntegrand_ae_eq`, `integrableOn_cutoffIntegrand`,
  `continuousOn_cutoffObjective_Ioi`, `monotoneOn_cutoffObjective_Ioi`,
  `tendsto_cutoffObjective_nhdsWithin_zero`, `exists_cutoffObjective_eq_inv_sq`,
  `optimalMultiplierWeight`, `optimalMultiplierWeight_def`,
  `optimalMultiplierWeight_nonneg`, `optimalMultiplierWeight_le_one`,
  `optimalMultiplierWeight_self`, `optimalMultiplierWeight_eq_zero_of_abs_ge`,
  `optimalMultiplierMethod`, `optimalMultiplierMethod_def`,
  `optimalMultiplierMethod_zero`, `memLp_optimalMultiplierWeight_mul`,
  `memLp_optimalMultiplierMethod_integrand`, `coeFn_optimalMultiplierMethod`,
  `Papers.arxiv_2405_11363.exists_section2_joint_witness`.

## Source correspondence

Read against `main.tex` (Section 2, lines 65–110; Sections 3–4,
lines 414–445 and 462–502):

* Weighted subspace $\mathcal W$ (line 67) & ellipsoid $W$ (line 70):
  `memWeightedL2Subspace`, `weightedL2Ellipsoid`.
* Multiplier operator $\Lambda x(\cdot) = \mu(\cdot) x(\cdot)$ (line 71):
  `mulOp`, `memLp_mul_of_memWeightedL2Subspace`.
* Random $L_2$ functions $Y_\delta(x)$ (line 72) & Fubini conditions `\eqref{eq1}`, `\eqref{eq2}`
  (lines 74–80): `RandomL2Fun`, `admissibleRandomL2Funs`, `mem_admissibleRandomL2Funs_eq1`,
  `mem_admissibleRandomL2Funs_eq2`.
* Method & optimal recovery errors `\eqref{bas}` (lines 84–89): `methodErrorSq`, `methodError`,
  `optimalRecoveryErrorSq`, `optimalRecoveryError`.
* Cutoff objective `\eqref{fs}` (lines 93–96) & $t_\delta$ (line 97): `cutoffIntegrand`,
  `cutoffObjective`, `monotoneOn_cutoffObjective_Ioi`, `exists_cutoffObjective_eq_inv_sq`.
* Optimal recovery method in Theorem `\label{T1}` (lines 105–108):
  `optimalMultiplierWeight`, `optimalMultiplierMethod`.
* Non-unitary Fourier transform $F$ and Parseval identities (lines 434–436, 482–484):
  `fourierL2`, `integral_norm_sq_eq_inv_two_pi_fourierL2`, `coeFn_fourierL2_toLp`,
  `coeFn_fourierL2_symm_toLp`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_11363

section Helpers

private theorem continuous_nonneg_of_ae_pos {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (t : ℝ) : 0 ≤ ν t := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < volume {s : ℝ | ν s < 0} :=
    (isOpen_lt hν_cont continuous_const).measure_pos volume ⟨t, hlt⟩
  have hzero : volume {s : ℝ | ν s < 0} = 0 :=
    measure_mono_null (fun s (hs : ν s < 0) ↦ not_lt.mpr hs.le) (ae_iff.mp hν_pos)
  exact hpos.ne' hzero

private theorem exists_pos_nu_mu_in_open {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ t ∈ U, 0 < ν t ∧ 0 < ‖μ t‖ := by
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  by_contra hnone
  push Not at hnone
  have hsub : U ⊆ {t : ℝ | ¬ (0 < ν t ∧ 0 < ‖μ t‖)} :=
    fun t ht hboth ↦ (hnone t ht hboth.1).not_gt hboth.2
  exact hU_pos.ne' (measure_mono_null hsub (ae_iff.mp (hν_pos.and hμ_pos)))

private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private theorem ae_even_eval {α : Type*} {f : ℝ → α} (hf : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, hf t]

private theorem volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private theorem indicator_Icc_const_memLp (a b : ℝ) (c : ℂ) :
    MemLp ((Set.Icc a b).indicator (fun _ : ℝ ↦ c)) 2 volume := by
  have hint : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrableOn_const (hs := volume_Icc_ne_top a b)).integrable_indicator measurableSet_Icc
  have h1 : Integrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ ‖c‖ ^ 2)) volume :=
    (integrableOn_const (hs := volume_Icc_ne_top a b)).integrable_indicator measurableSet_Icc
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr (h1.congr (.of_forall ?_))
  intro t
  by_cases ht : t ∈ Set.Icc a b <;> simp [ht]

private theorem isFiniteMeasure_uniformBool :
    IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) :=
  ⟨by rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
        smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (by simp)⟩

private theorem integrable_uniformBool {E : Type*} [NormedAddCommGroup E] (g : Bool → E) :
    Integrable g ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) :=
    isFiniteMeasure_uniformBool
  exact Integrable.of_finite

private theorem integral_uniformBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b : Bool, g b ∂((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) =
      (2⁻¹ : ℝ) • (g true + g false) := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) :=
    isFiniteMeasure_uniformBool
  rw [integral_fintype (integrable_uniformBool g), Fintype.sum_bool]
  simp only [Measure.real_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

end Helpers

section FourierL2

/-- Non-unitary angular-frequency $L_2(\mathbb{R})$ Fourier transform equivalence `F` scaled by
`\sqrt{2\pi}` relative to `Lp.bochnerPlancherelEquivReal ℂ`, so that on $L_1 \cap L_2$ we have
`(fourierL2 f) t = \int_{\mathbb{R}} e^{-i s t} f(s)\,ds` and
`‖f‖^2 = (2\pi)^{-1} ‖fourierL2 f‖^2`. -/
def fourierL2 :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • Lp.bochnerPlancherelEquivReal ℂ f
  invFun g :=
    (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.bochnerPlancherelEquivReal ℂ).symm g
  map_add' f₁ f₂ := by simp [smul_add]
  map_smul' c f := by simp [smul_comm c]
  left_inv f := by
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only
    rw [LinearIsometryEquiv.map_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt,
      Complex.ofReal_one, one_smul, LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only
    rw [LinearIsometryEquiv.map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt,
      Complex.ofReal_one, one_smul, LinearIsometryEquiv.apply_symm_apply]
  continuous_toFun :=
    (continuous_const_smul _).comp (Lp.bochnerPlancherelEquivReal ℂ).continuous
  continuous_invFun :=
    (continuous_const_smul _).comp (Lp.bochnerPlancherelEquivReal ℂ).symm.continuous

/-- Definitional unfolding of `fourierL2`. -/
theorem fourierL2_def :
    fourierL2 =
      { toFun := fun f ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • Lp.bochnerPlancherelEquivReal ℂ f
        invFun := fun g ↦
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.bochnerPlancherelEquivReal ℂ).symm g
        map_add' := fourierL2.map_add', map_smul' := fourierL2.map_smul'
        left_inv := fourierL2.left_inv, right_inv := fourierL2.right_inv
        continuous_toFun := fourierL2.continuous_toFun
        continuous_invFun := fourierL2.continuous_invFun } := rfl

/-- Evaluation formula for `fourierL2`. -/
@[simp, grind =] theorem fourierL2_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2 f = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • Lp.bochnerPlancherelEquivReal ℂ f := rfl

/-- Evaluation formula for `fourierL2.symm`. -/
@[simp, grind =] theorem fourierL2_symm_apply (g : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2.symm g =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) • (Lp.bochnerPlancherelEquivReal ℂ).symm g := rfl

/-- Plancherel norm-squared scaling for `fourierL2`: `‖fourierL2 f‖^2 = 2π ‖f‖^2`. -/
theorem norm_sq_fourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖fourierL2 f‖ ^ 2 = (2 * Real.pi) * ‖f‖ ^ 2 := by
  rw [fourierL2_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), Lp.bochnerPlancherelEquivReal_def,
    Lp.norm_bochnerPlancherelEquiv]

/-- Inverse Plancherel norm-squared scaling: `‖f‖^2 = (2π)⁻¹ ‖fourierL2 f‖^2`. -/
theorem norm_sq_eq_inv_two_pi_mul_fourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖fourierL2 f‖ ^ 2 := by
  rw [norm_sq_fourierL2]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Integral Parseval identity for `fourierL2`:
`∫ t, ‖f t‖^2 = (2π)⁻¹ * ∫ t, ‖(fourierL2 f) t‖^2`. -/
theorem integral_norm_sq_eq_inv_two_pi_fourierL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖(fourierL2 f : ℝ → ℂ) t‖ ^ 2 := by
  rw [← lp_norm_sq_eq_integral_norm_sq f, ← lp_norm_sq_eq_integral_norm_sq (fourierL2 f)]
  exact norm_sq_eq_inv_two_pi_mul_fourierL2 f

/-- On `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `fourierL2` agrees almost everywhere with the non-unitary
Fourier integral `t ↦ ∫ s, exp (-(s * t : ℂ) * I) * f s`. -/
theorem coeFn_fourierL2_toLp {f : ℝ → ℂ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑(fourierL2 (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ∫ s : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * f s := by
  have hsmul := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquivReal ℂ (hf₂.toLp f))
  filter_upwards [hsmul, hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with t ht1 ht2
  rw [fourierL2_apply, ht1, Pi.smul_apply, ht2, bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpi]
    have hexp : (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 := by norm_num
    rw [hexp, Real.rpow_zero]
  have hexp : ∀ s : ℝ, Complex.exp (-(⟪s, t⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (-(s * t : ℂ) * Complex.I) := fun s ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm t s]; push_cast; rfl
  simp_rw [hexp, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hsqrt, Complex.ofReal_one, one_mul]

/-- On `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `fourierL2.symm` agrees almost everywhere with the non-unitary
inverse Fourier integral `s ↦ (2π)⁻¹ * ∫ t, exp ((t * s : ℂ) * I) * g t`. -/
theorem coeFn_fourierL2_symm_toLp {g : ℝ → ℂ}
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (⇑(fourierL2.symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      fun s ↦ ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, Complex.exp ((t * s : ℂ) * Complex.I) * g t := by
  have hsmul := Lp.coeFn_smul (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
    ((Lp.bochnerPlancherelEquivReal ℂ).symm (hg₂.toLp g))
  filter_upwards [hsmul, hg.coeFn_bochnerPlancherelEquiv_symm_toLp hg₂] with s hs1 hs2
  rw [fourierL2_symm_apply, hs1, Pi.smul_apply, hs2, bochnerFourierInv_def]
  simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi, ← Real.rpow_neg_one]
    congr 1; norm_num
  have hexp : ∀ t : ℝ, Complex.exp ((⟪t, s⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp ((t * s : ℂ) * Complex.I) := fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm s t]; push_cast; rfl
  simp_rw [hexp, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoeff]
  push_cast; rfl

end FourierL2

section WeightedEllipsoidAndMulOp

/-- The weighted $L_2$ subspace $\mathcal{W}$ of functions $x \in L_2(\mathbb{R})$ with
$\int_{\mathbb{R}} \nu(t) \|x(t)\|^2\,dt < \infty$. -/
def memWeightedL2Subspace (ν : ℝ → ℝ) (x : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  Integrable (fun t ↦ ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) volume

/-- The weighted ellipsoid
$W = \{ x \in \mathcal{W} \mid \int_{\mathbb{R}} \nu(t) \|x(t)\|^2\,dt \le 1 \}$. -/
def weightedL2Ellipsoid (ν : ℝ → ℝ) : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {x | memWeightedL2Subspace ν x ∧ ∫ t : ℝ, ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 ≤ 1}

/-- Equivalence characterization of `memWeightedL2Subspace`. -/
@[simp, grind =] theorem memWeightedL2Subspace_iff (ν : ℝ → ℝ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    memWeightedL2Subspace ν x ↔ Integrable (fun t ↦ ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) volume := Iff.rfl

/-- Membership characterization of `weightedL2Ellipsoid`. -/
@[simp, grind =] theorem mem_weightedL2Ellipsoid_iff (ν : ℝ → ℝ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    x ∈ weightedL2Ellipsoid ν ↔
      memWeightedL2Subspace ν x ∧ ∫ t : ℝ, ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 ≤ 1 := Iff.rfl

/-- `0` always belongs to `weightedL2Ellipsoid ν`. -/
theorem zero_mem_weightedL2Ellipsoid (ν : ℝ → ℝ) :
    (0 : Lp ℂ 2 (volume : Measure ℝ)) ∈ weightedL2Ellipsoid ν := by
  have hae : (fun t ↦ ν t * ‖((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht; simp
  refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_zero]; norm_num

/-- Every element of `weightedL2Ellipsoid ν` lies in `memWeightedL2Subspace ν`. -/
theorem memWeightedL2Subspace_of_mem_weightedL2Ellipsoid {ν : ℝ → ℝ}
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : x ∈ weightedL2Ellipsoid ν) :
    memWeightedL2Subspace ν x := hx.1

/-- Every element of `weightedL2Ellipsoid ν` has weighted $L_2$ integral at most `1`. -/
theorem weighted_integral_le_one_of_mem_weightedL2Ellipsoid {ν : ℝ → ℝ}
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : x ∈ weightedL2Ellipsoid ν) :
    ∫ t : ℝ, ν t * ‖(x : ℝ → ℂ) t‖ ^ 2 ≤ 1 := hx.2

/-- The multiplier operator $\Lambda x(\cdot) = \mu(\cdot) x(\cdot)$ on $L_2(\mathbb{R})$,
returning the $L_2$ equivalence class when $t \mapsto \mu(t) x(t)$ belongs to $L_2(\mathbb{R})$
and `0` otherwise. -/
def mulOp (μ : ℝ → ℂ) (x : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume then
    h.toLp (fun t ↦ μ t * (x : ℝ → ℂ) t)
  else 0

/-- Definitional unfolding of `mulOp`. -/
theorem mulOp_def (μ : ℝ → ℂ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    mulOp μ x = by
      classical
      exact if h : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume then
        h.toLp (fun t ↦ μ t * (x : ℝ → ℂ) t)
      else 0 := rfl

/-- Almost-everywhere evaluation formula for `mulOp` when `t ↦ μ t * x t` is in `L²`. -/
theorem coeFn_mulOp {μ : ℝ → ℂ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume) :
    (⇑(mulOp μ x) : ℝ → ℂ) =ᵐ[volume] fun t ↦ μ t * (x : ℝ → ℂ) t := by
  rw [mulOp_def, dite_eq_left hx]; exact hx.coeFn_toLp

/-- `mulOp μ` sends `0` to `0`. -/
@[simp] theorem mulOp_zero (μ : ℝ → ℂ) : mulOp μ 0 = 0 := by
  have hae : (fun t ↦ μ t * ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht; simp
  have hmem : MemLp (fun t ↦ μ t * ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm
  exact Lp.ext_iff.mpr <|
    (coeFn_mulOp hmem).trans (hae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)

/-- Squared $L_2$ norm formula for `mulOp` when `t ↦ μ t * x t` is in `L²`. -/
theorem norm_sq_mulOp {μ : ℝ → ℂ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume) :
    ‖mulOp μ x‖ ^ 2 = ∫ t : ℝ, ‖μ t‖ ^ 2 * ‖(x : ℝ → ℂ) t‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral_norm_sq (mulOp μ x)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp hx] with t ht
  rw [ht, norm_mul, mul_pow]

/-- Additivity of `mulOp` on functions whose products with `μ` lie in `L²`. -/
theorem mulOp_add {μ : ℝ → ℂ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume)
    (hy : MemLp (fun t ↦ μ t * (y : ℝ → ℂ) t) 2 volume) :
    mulOp μ (x + y) = mulOp μ x + mulOp μ y := by
  have hae : (fun t ↦ μ t * ((x + y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ μ t * (x : ℝ → ℂ) t + μ t * (y : ℝ → ℂ) t := by
    filter_upwards [Lp.coeFn_add x y] with t ht; rw [ht, Pi.add_apply, mul_add]
  have hxy : MemLp (fun t ↦ μ t * ((x + y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume :=
    (hx.add hy).ae_eq hae.symm
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_mulOp hxy, Lp.coeFn_add (mulOp μ x) (mulOp μ y),
    coeFn_mulOp hx, coeFn_mulOp hy, hae] with t ht1 ht2 ht3 ht4 ht5
  rw [ht1, ht2, Pi.add_apply, ht3, ht4, ht5]

/-- Negation preservation for `mulOp` on functions whose product with `μ` lies in `L²`. -/
theorem mulOp_neg {μ : ℝ → ℂ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume) :
    mulOp μ (-x) = -mulOp μ x := by
  have hae : (fun t ↦ μ t * ((-x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ -(μ t * (x : ℝ → ℂ) t) := by
    filter_upwards [Lp.coeFn_neg x] with t ht; rw [ht, Pi.neg_apply, mul_neg]
  have hnx : MemLp (fun t ↦ μ t * ((-x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume :=
    hx.neg.ae_eq hae.symm
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_mulOp hnx, Lp.coeFn_neg (mulOp μ x), coeFn_mulOp hx, hae] with
    t ht1 ht2 ht3 ht4
  rw [ht1, ht2, Pi.neg_apply, ht3, ht4]

/-- Subtractivity of `mulOp` on functions whose products with `μ` lie in `L²`. -/
theorem mulOp_sub {μ : ℝ → ℂ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume)
    (hy : MemLp (fun t ↦ μ t * (y : ℝ → ℂ) t) 2 volume) :
    mulOp μ (x - y) = mulOp μ x - mulOp μ y := by
  have hae : (fun t ↦ μ t * ((-y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ -(μ t * (y : ℝ → ℂ) t) := by
    filter_upwards [Lp.coeFn_neg y] with t ht; rw [ht, Pi.neg_apply, mul_neg]
  rw [sub_eq_add_neg, mulOp_add hx (hy.neg.ae_eq hae.symm), mulOp_neg hy, sub_eq_add_neg]

/-- Scalar homogeneity of `mulOp` on functions whose product with `μ` lies in `L²`. -/
theorem mulOp_smul {μ : ℝ → ℂ} (c : ℂ) {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume) :
    mulOp μ (c • x) = c • mulOp μ x := by
  have hae : (fun t ↦ μ t * ((c • x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ c * (μ t * (x : ℝ → ℂ) t) := by
    filter_upwards [Lp.coeFn_smul c x] with t ht; rw [ht, Pi.smul_apply, smul_eq_mul]; ring
  have hcx : MemLp (fun t ↦ μ t * ((c • x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume :=
    (hx.const_smul c).ae_eq hae.symm
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_mulOp hcx, Lp.coeFn_smul c (mulOp μ x), coeFn_mulOp hx, hae] with
    t ht1 ht2 ht3 ht4
  rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, ht3, ht4]

/-- Automatic strict positivity away from `0` for continuous even weights `ν` and `‖μ‖` that are
positive a.e. and satisfy `AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)`. -/
theorem pos_of_ae_pos_of_antitoneOn {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    ∀ t ≠ 0, 0 < ν t ∧ 0 < ‖μ t‖ := by
  have hpos_of_pos : ∀ t₀ > 0, 0 < ν t₀ ∧ 0 < ‖μ t₀‖ := by
    intro t₀ ht₀
    have hμ₀ : 0 < ‖μ t₀‖ := by
      by_contra hle
      have hzero : ‖μ t₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      obtain ⟨t, ht_mem, htν, htμ⟩ := exists_pos_nu_mu_in_open hν_pos hμ_pos isOpen_Ioi
        ⟨t₀ + 1, lt_add_one t₀⟩
      have hle_ratio : ‖μ t‖ / Real.sqrt (ν t) ≤ ‖μ t₀‖ / Real.sqrt (ν t₀) :=
        hratio_anti ht₀ (ht₀.trans ht_mem) ht_mem.le
      rw [hzero, zero_div] at hle_ratio
      exact (div_pos htμ (Real.sqrt_pos.mpr htν)).not_ge hle_ratio
    refine ⟨?_, hμ₀⟩
    by_contra hν_le
    have hν₀ : ν t₀ = 0 :=
      le_antisymm (not_lt.mp hν_le) (continuous_nonneg_of_ae_pos hν_cont hν_pos t₀)
    obtain ⟨t₁, ht₁_mem, ht₁ν, ht₁μ⟩ := exists_pos_nu_mu_in_open hν_pos hμ_pos
      (isOpen_Ioo (a := 0) (b := t₀)) ⟨t₀ / 2, half_pos ht₀, half_lt_self ht₀⟩
    let C : ℝ := ‖μ t₁‖ / Real.sqrt (ν t₁)
    have hC_pos : 0 < C := div_pos ht₁μ (Real.sqrt_pos.mpr ht₁ν)
    have hμ_nhds : ∀ᶠ t in 𝓝 t₀, ‖μ t₀‖ / 2 < ‖μ t‖ :=
      (continuous_norm.comp hμ_cont).continuousAt.tendsto.eventually
        (Ioi_mem_nhds (half_lt_self hμ₀))
    have hν_nhds : ∀ᶠ t in 𝓝 t₀, ν t < (‖μ t₀‖ / (2 * (C + 1))) ^ 2 :=
      (hν₀ ▸ hν_cont.continuousAt.tendsto).eventually
        (Iio_mem_nhds (sq_pos_of_pos (div_pos hμ₀ (by positivity))))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hμ_nhds
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hν_nhds
    let a : ℝ := max t₁ (t₀ - min δ₁ δ₂)
    have ha_lt : a < t₀ := max_lt ht₁_mem.2 (sub_lt_self t₀ (lt_min hδ₁ hδ₂))
    obtain ⟨t, ht_mem, htν, htμ⟩ := exists_pos_nu_mu_in_open hν_pos hμ_pos
      (isOpen_Ioo (a := a) (b := t₀)) ⟨(a + t₀) / 2, by linarith, by linarith⟩
    have hdist : dist t t₀ < min δ₁ δ₂ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨lt_of_le_of_lt (sub_nonpos.mpr ht_mem.2.le) (lt_min hδ₁ hδ₂),
        by linarith [ht_mem.1, le_max_right t₁ (t₀ - min δ₁ δ₂)]⟩
    have hμ_gt : ‖μ t₀‖ / 2 < ‖μ t‖ := hball₁ (hdist.trans_le (min_le_left _ _))
    have hν_lt : ν t < (‖μ t₀‖ / (2 * (C + 1))) ^ 2 :=
      hball₂ (hdist.trans_le (min_le_right _ _))
    have hsqrt_lt : Real.sqrt (ν t) < ‖μ t₀‖ / (2 * (C + 1)) := by
      rw [← Real.sqrt_sq (div_pos hμ₀ (by positivity)).le]
      exact Real.sqrt_lt_sqrt htν.le hν_lt
    have hC_lt : C + 1 < ‖μ t‖ / Real.sqrt (ν t) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr htν)]
      have h1 : (C + 1) * Real.sqrt (ν t) < (C + 1) * (‖μ t₀‖ / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      have h2 : (C + 1) * (‖μ t₀‖ / (2 * (C + 1))) = ‖μ t₀‖ / 2 := by
        field_simp [hC_pos.ne']
      linarith
    have ht₁_lt_t : t₁ < t := (le_max_left _ _).trans_lt ht_mem.1
    linarith [hratio_anti ht₁_mem.1 (ht₁_mem.1.trans ht₁_lt_t) ht₁_lt_t.le]
  intro t ht
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simpa [hν_even t, hμ_even t] using hpos_of_pos (-t) (neg_pos.mpr hneg)
  · exact (ht rfl).elim
  · exact hpos_of_pos t hpos

/-- For any `f ∈ L²(ℝ)` satisfying `Integrable (fun t ↦ ν t * ‖f t‖ ^ 2) volume`, the product
`t ↦ μ t * f t` belongs to `L²(ℝ)` under Section 2 hypotheses on `(μ, ν)`. -/
theorem memLp_mul_of_memLp_of_weighted_integrable {ν : ℝ → ℝ} {μ : ℝ → ℂ} {f : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hf₂ : MemLp f 2 volume) (hfν : Integrable (fun t ↦ ν t * ‖f t‖ ^ 2) volume) :
    MemLp (fun t ↦ μ t * f t) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t ↦ μ t * f t) volume :=
    hμ_cont.measurable.aestronglyMeasurable.mul hf₂.aestronglyMeasurable
  have hpos_all := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti
  obtain ⟨hν1, _⟩ := hpos_all 1 one_ne_zero
  have hν_nonneg : ∀ t : ℝ, 0 ≤ ν t := continuous_nonneg_of_ae_pos hν_cont hν_pos
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμ_cont.continuousOn : ContinuousOn μ (Set.Icc (-1 : ℝ) 1))
  let C₁ : ℝ := (max M 0) ^ 2
  let C₂ : ℝ := ‖μ 1‖ ^ 2 / ν 1
  have hbound : ∀ t : ℝ, ‖μ t * f t‖ ^ 2 ≤ C₁ * ‖f t‖ ^ 2 + C₂ * (ν t * ‖f t‖ ^ 2) := by
    intro t
    rw [norm_mul, mul_pow]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · have hμ_sq : ‖μ t‖ ^ 2 ≤ C₁ := by
        nlinarith [(hM t ht).trans (le_max_left M 0), norm_nonneg (μ t), le_max_right M 0]
      have hterm2 : 0 ≤ C₂ * (ν t * ‖f t‖ ^ 2) :=
        mul_nonneg (div_nonneg (sq_nonneg _) hν1.le) (mul_nonneg (hν_nonneg t) (sq_nonneg _))
      linarith [mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg (‖f t‖))]
    · have habs_gt : 1 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hgt)
      obtain ⟨hν_abs, _⟩ := hpos_all |t| (zero_lt_one.trans habs_gt).ne'
      have hratio_le := hratio_anti zero_lt_one (zero_lt_one.trans habs_gt) habs_gt.le
      have hsq_le : (‖μ |t|‖ / Real.sqrt (ν |t|)) ^ 2 ≤ (‖μ 1‖ / Real.sqrt (ν 1)) ^ 2 := by
        have hnonneg : 0 ≤ ‖μ |t|‖ / Real.sqrt (ν |t|) :=
          div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      rw [div_pow, div_pow, Real.sq_sqrt hν_abs.le, Real.sq_sqrt hν1.le,
        ae_even_eval hμ_even t, ae_even_eval hν_even t] at hsq_le
      have hνt : 0 < ν t := by simpa [ae_even_eval hν_even t] using hν_abs
      have hμ_sq : ‖μ t‖ ^ 2 ≤ C₂ * ν t := by rwa [div_le_iff₀ hνt] at hsq_le
      have hterm2 : ‖μ t‖ ^ 2 * ‖f t‖ ^ 2 ≤ C₂ * (ν t * ‖f t‖ ^ 2) := by
        calc
          ‖μ t‖ ^ 2 * ‖f t‖ ^ 2 ≤ (C₂ * ν t) * ‖f t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg _)
          _ = C₂ * (ν t * ‖f t‖ ^ 2) := by ring
      linarith [mul_nonneg (sq_nonneg (max M 0)) (sq_nonneg (‖f t‖))]
  have hfsq : Integrable (fun t ↦ ‖f t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂
  have hsq_int : Integrable (fun t ↦ ‖μ t * f t‖ ^ 2) volume := by
    refine ((hfsq.const_mul C₁).add (hfν.const_mul C₂)).mono' (hmeas.norm.pow 2)
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound t
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int

/-- Every `x ∈ memWeightedL2Subspace ν` satisfies `MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume`
under Section 2 hypotheses on `(μ, ν)`. -/
theorem memLp_mul_of_memWeightedL2Subspace {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : memWeightedL2Subspace ν x) :
    MemLp (fun t ↦ μ t * (x : ℝ → ℂ) t) 2 volume :=
  memLp_mul_of_memLp_of_weighted_integrable hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti (Lp.memLp x) hx

/-- Continuity of `t ↦ ‖μ t‖ / Real.sqrt (ν t)` on `Set.Ioi 0`. -/
theorem continuousOn_ratio_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    ContinuousOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  exact (continuous_norm.comp hμ_cont).continuousOn.div hν_cont.sqrt.continuousOn
    fun t ht ↦ (Real.sqrt_pos.mpr (hpos t ht.ne').1).ne'

/-- Continuity of `t ↦ Real.sqrt (ν t) / ‖μ t‖` on `Set.Ioi 0`. -/
theorem continuousOn_inv_ratio_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    ContinuousOn (fun t ↦ Real.sqrt (ν t) / ‖μ t‖) (Set.Ioi 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  exact hν_cont.sqrt.continuousOn.div (continuous_norm.comp hμ_cont).continuousOn
    fun t ht ↦ (hpos t ht.ne').2.ne'

end WeightedEllipsoidAndMulOp

section RandomL2AndRecoveryError

/-- A random $L_2(\mathbb{R})$ function on a probability space `(Ω, prob)`, jointly measurable in
`(ω, t)` with square-integrable paths `eval ω ∈ L_2(ℝ)`. -/
@[ext]
structure RandomL2Fun where
  /-- Sample space. -/
  Ω : Type
  /-- Measurable space instance on `Ω`. -/
  [instMeas : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  prob : Measure Ω
  /-- Probability-measure witness on `prob`. -/
  [instProb : IsProbabilityMeasure prob]
  /-- Sample-path evaluation `(ω, t) ↦ y_ω(t)`. -/
  eval : Ω → ℝ → ℂ
  /-- Joint measurability of `(ω, t) ↦ eval ω t`. -/
  jointMeas : Measurable (Function.uncurry eval)
  /-- Every sample path lies in `L²(ℝ; ℂ)`. -/
  memLp_eval : ∀ ω : Ω, MemLp (eval ω) 2 (volume : Measure ℝ)

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

namespace RandomL2Fun

/-- The `Lp ℂ 2 volume` element represented by sample path `ω` of `y`. -/
def toLp (y : RandomL2Fun) (ω : y.Ω) : Lp ℂ 2 (volume : Measure ℝ) :=
  (y.memLp_eval ω).toLp (y.eval ω)

/-- Definitional unfolding of `RandomL2Fun.toLp`. -/
theorem toLp_def (y : RandomL2Fun) (ω : y.Ω) : y.toLp ω = (y.memLp_eval ω).toLp (y.eval ω) := rfl

/-- Almost-everywhere agreement of `y.toLp ω` with `y.eval ω`. -/
@[simp] theorem coeFn_toLp (y : RandomL2Fun) (ω : y.Ω) :
    (⇑(y.toLp ω) : ℝ → ℂ) =ᵐ[volume] y.eval ω := (y.memLp_eval ω).coeFn_toLp

/-- Measurability of each sample path `t ↦ y.eval ω t`. -/
theorem measurable_eval (y : RandomL2Fun) (ω : y.Ω) : Measurable (y.eval ω) :=
  y.jointMeas.comp measurable_prodMk_left

/-- Measurability of each evaluation coordinate `ω ↦ y.eval ω t`. -/
theorem measurable_eval_swap (y : RandomL2Fun) (t : ℝ) : Measurable (fun ω ↦ y.eval ω t) :=
  y.jointMeas.comp measurable_prodMk_right

end RandomL2Fun

/-- The set `Y_δ(x)` of admissible random $L_2(\mathbb{R})$ observations of `x` with pointwise
mean `x`, pointwise variance at most `δ^2` (Erratum 1), and Fubini exchange identities
`\eqref{eq1}` and `\eqref{eq2}`. -/
def admissibleRandomL2Funs (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) : Set RandomL2Fun :=
  {y |
    (∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
      (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t) ∧
    (∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal (δ ^ 2)) ∧
    (∀ p : Lp ℂ 2 (volume : Measure ℝ),
      Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
      (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
        ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) ∧
    ((∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
      ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume)}

/-- Membership characterization for `admissibleRandomL2Funs`. -/
@[simp, grind =] theorem mem_admissibleRandomL2Funs_iff (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ)
    (y : RandomL2Fun) :
    y ∈ admissibleRandomL2Funs x δ ↔
      (∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
        (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t) ∧
      (∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
        ENNReal.ofReal (δ ^ 2)) ∧
      (∀ p : Lp ℂ 2 (volume : Measure ℝ),
        Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
        (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
          ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) ∧
      ((∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
        ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume) := Iff.rfl

/-- Almost-everywhere expectation identity for admissible random $L_2$ functions. -/
theorem mem_admissibleRandomL2Funs_ae_mean {x : Lp ℂ 2 (volume : Measure ℝ)} {δ : ℝ}
    {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    ∀ᵐ t ∂volume, Integrable (fun ω ↦ y.eval ω t) y.prob ∧
      (∫ ω, y.eval ω t ∂y.prob) = (x : ℝ → ℂ) t := hy.1

/-- Almost-everywhere variance bound `≤ δ^2` for admissible random $L_2$ functions. -/
theorem mem_admissibleRandomL2Funs_ae_var {x : Lp ℂ 2 (volume : Measure ℝ)} {δ : ℝ}
    {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    ∀ᵐ t ∂volume, (∫⁻ ω, ‖y.eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂y.prob) ≤
      ENNReal.ofReal (δ ^ 2) := hy.2.1

/-- Linear pairing Fubini identity `\eqref{eq1}` for admissible random $L_2$ functions. -/
theorem mem_admissibleRandomL2Funs_eq1 {x : Lp ℂ 2 (volume : Measure ℝ)} {δ : ℝ}
    {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) (p : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun ω ↦ ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume) y.prob ∧
      (∫ ω, ∫ t : ℝ, (p : ℝ → ℂ) t * y.eval ω t ∂volume ∂y.prob) =
        ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume := hy.2.2.1 p

/-- Second-moment Tonelli identity `\eqref{eq2}` for admissible random $L_2$ functions. -/
theorem mem_admissibleRandomL2Funs_eq2 {x : Lp ℂ 2 (volume : Measure ℝ)} {δ : ℝ}
    {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω, ∫⁻ t : ℝ, ‖y.eval ω t‖ₑ ^ 2 ∂volume ∂y.prob) =
      ∫⁻ t : ℝ, ∫⁻ ω, ‖y.eval ω t‖ₑ ^ 2 ∂y.prob ∂volume := hy.2.2.2

/-- Deterministic `RandomL2Fun` on `Unit` with constant sample path `x`. -/
def constRandomL2Fun (x : Lp ℂ 2 (volume : Measure ℝ)) : RandomL2Fun where
  Ω := Unit
  prob := Measure.dirac ()
  eval _ t := (x : ℝ → ℂ) t
  jointMeas := (Lp.stronglyMeasurable x).measurable.comp measurable_snd
  memLp_eval _ := Lp.memLp x

/-- Definitional unfolding of `constRandomL2Fun`. -/
theorem constRandomL2Fun_def (x : Lp ℂ 2 (volume : Measure ℝ)) :
    constRandomL2Fun x =
      { Ω := Unit
        prob := Measure.dirac ()
        eval := fun _ t ↦ (x : ℝ → ℂ) t
        jointMeas := (Lp.stronglyMeasurable x).measurable.comp measurable_snd
        memLp_eval := fun _ ↦ Lp.memLp x } := rfl

/-- Evaluation formula for `constRandomL2Fun`. -/
@[simp] theorem constRandomL2Fun_eval (x : Lp ℂ 2 (volume : Measure ℝ))
    (ω : (constRandomL2Fun x).Ω) (t : ℝ) :
    (constRandomL2Fun x).eval ω t = (x : ℝ → ℂ) t := rfl

/-- `toLp` evaluation formula for `constRandomL2Fun`. -/
@[simp] theorem constRandomL2Fun_toLp (x : Lp ℂ 2 (volume : Measure ℝ))
    (ω : (constRandomL2Fun x).Ω) :
    (constRandomL2Fun x).toLp ω = x :=
  Lp.ext_iff.mpr ((constRandomL2Fun x).coeFn_toLp ω)

/-- `constRandomL2Fun x` is admissible in `admissibleRandomL2Funs x δ` for every `δ : ℝ`. -/
theorem constRandomL2Fun_mem_admissible (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) :
    constRandomL2Fun x ∈ admissibleRandomL2Funs x δ := by
  refine ⟨.of_forall fun t ↦ ?_, .of_forall fun t ↦ ?_, fun p ↦ ?_, ?_⟩
  · refine ⟨integrable_const _, ?_⟩
    change ∫ _ : Unit, (x : ℝ → ℂ) t ∂Measure.dirac () = (x : ℝ → ℂ) t; simp
  · change ∫⁻ _ : Unit, ‖(x : ℝ → ℂ) t - (x : ℝ → ℂ) t‖ₑ ^ 2 ∂Measure.dirac () ≤
      ENNReal.ofReal (δ ^ 2); simp
  · refine ⟨integrable_const (∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume), ?_⟩
    change ∫ _ : Unit, ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume ∂Measure.dirac () =
      ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume; simp
  · change (∫⁻ _ : Unit, ∫⁻ t : ℝ, ‖(x : ℝ → ℂ) t‖ₑ ^ 2 ∂volume ∂Measure.dirac ()) =
      ∫⁻ t : ℝ, ∫⁻ _ : Unit, ‖(x : ℝ → ℂ) t‖ₑ ^ 2 ∂Measure.dirac () ∂volume; simp

/-- Rademacher-shifted random $L_2$ function on `Bool` with uniform probability, adding
`± δ * indicator [-1, 1] 1 t` to `x t`. -/
def rademacherShiftRandomL2Fun (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) : RandomL2Fun where
  Ω := Bool
  prob := (2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)
  instProb := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      Nat.cast_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  eval b t :=
    (x : ℝ → ℂ) t + (((if b then δ else -δ) * (Set.Icc (-1 : ℝ) 1).indicator 1 t : ℝ) : ℂ)
  jointMeas := by
    refine ((Lp.stronglyMeasurable x).measurable.comp measurable_snd).add ?_
    refine Complex.continuous_ofReal.measurable.comp ?_
    exact ((measurable_of_finite (fun b : Bool ↦ if b then δ else -δ)).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)
  memLp_eval b := by
    have hshift : (fun t : ℝ ↦
        (((if b then δ else -δ) * (Set.Icc (-1 : ℝ) 1).indicator 1 t : ℝ) : ℂ)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ((if b then δ else -δ : ℝ) : ℂ)) := by
      ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht]
    exact (Lp.memLp x).add (hshift ▸ indicator_Icc_const_memLp (-1) 1 _)

/-- Definitional unfolding of `rademacherShiftRandomL2Fun`. -/
theorem rademacherShiftRandomL2Fun_def (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) :
    rademacherShiftRandomL2Fun x δ =
      { Ω := Bool
        prob := (2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)
        instProb := (rademacherShiftRandomL2Fun x δ).instProb
        eval := fun b t ↦
          (x : ℝ → ℂ) t +
            (((if b then δ else -δ) * (Set.Icc (-1 : ℝ) 1).indicator 1 t : ℝ) : ℂ)
        jointMeas := (rademacherShiftRandomL2Fun x δ).jointMeas
        memLp_eval := (rademacherShiftRandomL2Fun x δ).memLp_eval } := rfl

/-- Evaluation formula for `rademacherShiftRandomL2Fun`. -/
@[simp] theorem rademacherShiftRandomL2Fun_eval (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ)
    (b : Bool) (t : ℝ) :
    (rademacherShiftRandomL2Fun x δ).eval b t =
      (x : ℝ → ℂ) t + (((if b then δ else -δ) * (Set.Icc (-1 : ℝ) 1).indicator 1 t : ℝ) : ℂ) := rfl

/-- On `Set.Icc (-1) 1`, `rademacherShiftRandomL2Fun x δ` has exact pointwise variance `δ ^ 2`. -/
theorem rademacherShiftRandomL2Fun_var_on_Icc (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (∫⁻ ω, ‖(rademacherShiftRandomL2Fun x δ).eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2
      ∂(rademacherShiftRandomL2Fun x δ).prob) = ENNReal.ofReal (δ ^ 2) := by
  change ∫⁻ b : Bool, ‖(rademacherShiftRandomL2Fun x δ).eval b t - (x : ℝ → ℂ) t‖ₑ ^ 2
    ∂((2⁻¹ : ℝ≥0∞) • Measure.count) = ENNReal.ofReal (δ ^ 2)
  rw [lintegral_smul_measure, lintegral_count]
  simp only [tsum_fintype, Fintype.sum_bool, rademacherShiftRandomL2Fun_eval,
    add_sub_cancel_left, Set.indicator_of_mem ht, Pi.one_apply, mul_one,
    Bool.false_eq_true, ↓reduceIte, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [← ENNReal.ofReal_pow (abs_nonneg δ), sq_abs, ← two_mul, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- `rademacherShiftRandomL2Fun x δ` is admissible in `admissibleRandomL2Funs x δ` for every
`δ : ℝ`. -/
theorem rademacherShiftRandomL2Fun_mem_admissible (x : Lp ℂ 2 (volume : Measure ℝ)) (δ : ℝ) :
    rademacherShiftRandomL2Fun x δ ∈ admissibleRandomL2Funs x δ := by
  refine ⟨.of_forall fun t ↦ ?_, .of_forall fun t ↦ ?_, fun p ↦ ?_, ?_⟩
  · refine ⟨integrable_uniformBool _, ?_⟩
    change ∫ b : Bool, (rademacherShiftRandomL2Fun x δ).eval b t
      ∂((2⁻¹ : ℝ≥0∞) • Measure.count) = (x : ℝ → ℂ) t
    rw [integral_uniformBool, rademacherShiftRandomL2Fun_eval, rademacherShiftRandomL2Fun_eval]
    simp [Complex.real_smul]; ring
  · by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · exact (rademacherShiftRandomL2Fun_var_on_Icc x δ ht).le
    · change ∫⁻ b : Bool, ‖(rademacherShiftRandomL2Fun x δ).eval b t - (x : ℝ → ℂ) t‖ₑ ^ 2
        ∂((2⁻¹ : ℝ≥0∞) • Measure.count) ≤ ENNReal.ofReal (δ ^ 2)
      rw [lintegral_smul_measure, lintegral_count]; simp [tsum_fintype, ht]
  · refine ⟨integrable_uniformBool _, ?_⟩
    change ∫ b : Bool, ∫ t : ℝ, (p : ℝ → ℂ) t * (rademacherShiftRandomL2Fun x δ).eval b t ∂volume
      ∂((2⁻¹ : ℝ≥0∞) • Measure.count) = ∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume
    have hint_px : Integrable (fun t : ℝ ↦ (p : ℝ → ℂ) t * (x : ℝ → ℂ) t) volume :=
      (Lp.memLp p).integrable_mul (Lp.memLp x)
    let shift : ℝ → ℂ := fun t ↦ ((δ * (Set.Icc (-1 : ℝ) 1).indicator 1 t : ℝ) : ℂ)
    have hshift_mem : MemLp shift 2 volume := by
      have h : shift = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (δ : ℂ)) := by
        ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [shift, ht]
      exact h ▸ indicator_Icc_const_memLp (-1) 1 (δ : ℂ)
    have hint_ps : Integrable (fun t : ℝ ↦ (p : ℝ → ℂ) t * shift t) volume :=
      (Lp.memLp p).integrable_mul hshift_mem
    have htrue : ∫ t : ℝ, (p : ℝ → ℂ) t * (rademacherShiftRandomL2Fun x δ).eval true t ∂volume =
        (∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) +
          ∫ t : ℝ, (p : ℝ → ℂ) t * shift t ∂volume := by
      rw [← integral_add hint_px hint_ps]
      exact integral_congr_ae (.of_forall fun t ↦ by simp [shift, mul_add])
    have hfalse : ∫ t : ℝ, (p : ℝ → ℂ) t * (rademacherShiftRandomL2Fun x δ).eval false t ∂volume =
        (∫ t : ℝ, (p : ℝ → ℂ) t * (x : ℝ → ℂ) t ∂volume) -
          ∫ t : ℝ, (p : ℝ → ℂ) t * shift t ∂volume := by
      rw [← integral_sub hint_px hint_ps]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [rademacherShiftRandomL2Fun_eval, Bool.false_eq_true, ↓reduceIte, shift]
      push_cast; ring
    rw [integral_uniformBool, htrue, hfalse, Complex.real_smul]; push_cast; ring
  · exact lintegral_lintegral_swap
      ((rademacherShiftRandomL2Fun x δ).jointMeas.eNorm.pow_const 2).aemeasurable

/-- Squared worst-case recovery error `e^2(\Lambda, W, \delta, \varphi)` in `ℝ≥0∞`. -/
def methodErrorSq (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ⨆ (x : W) (y : admissibleRandomL2Funs x.1 δ),
    ∫⁻ ω : y.1.Ω, ‖mulOp μ x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob

/-- Recovery error `e(\Lambda, W, \delta, \varphi)`. -/
def methodError (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (methodErrorSq μ W δ φ).toReal

/-- Squared optimal recovery error `E^2(\Lambda, W, \delta)` in `ℝ≥0∞`. -/
def optimalRecoveryErrorSq (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ), methodErrorSq μ W δ φ

/-- Optimal recovery error `E(\Lambda, W, \delta)`. -/
def optimalRecoveryError (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ) : ℝ :=
  Real.sqrt (optimalRecoveryErrorSq μ W δ).toReal

/-- Definitional unfolding of `methodErrorSq`. -/
theorem methodErrorSq_def (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    methodErrorSq μ W δ φ = ⨆ (x : W) (y : admissibleRandomL2Funs x.1 δ),
      ∫⁻ ω : y.1.Ω, ‖mulOp μ x.1 - φ (y.1.toLp ω)‖ₑ ^ 2 ∂y.1.prob := rfl

/-- Definitional unfolding of `methodError`. -/
theorem methodError_def (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    methodError μ W δ φ = Real.sqrt (methodErrorSq μ W δ φ).toReal := rfl

/-- Definitional unfolding of `optimalRecoveryErrorSq`. -/
theorem optimalRecoveryErrorSq_def (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ) :
    optimalRecoveryErrorSq μ W δ =
      ⨅ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
        methodErrorSq μ W δ φ := rfl

/-- Definitional unfolding of `optimalRecoveryError`. -/
theorem optimalRecoveryError_def (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ) :
    optimalRecoveryError μ W δ = Real.sqrt (optimalRecoveryErrorSq μ W δ).toReal := rfl

/-- `methodErrorSq` vanishes on the empty class `∅`. -/
@[simp] theorem methodErrorSq_empty (μ : ℝ → ℂ) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    methodErrorSq μ ∅ δ φ = 0 := by rw [methodErrorSq_def]; simp

/-- `optimalRecoveryErrorSq` vanishes on the empty class `∅`. -/
@[simp] theorem optimalRecoveryErrorSq_empty (μ : ℝ → ℂ) (δ : ℝ) :
    optimalRecoveryErrorSq μ ∅ δ = 0 := by rw [optimalRecoveryErrorSq_def]; simp

/-- Non-negativity of `methodError`. -/
@[simp] theorem methodError_nonneg (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ methodError μ W δ φ := Real.sqrt_nonneg _

/-- Non-negativity of `optimalRecoveryError`. -/
@[simp] theorem optimalRecoveryError_nonneg (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ)))
    (δ : ℝ) : 0 ≤ optimalRecoveryError μ W δ := Real.sqrt_nonneg _

/-- Lower bound on `methodErrorSq` from any witness `(x, y)` with `x ∈ W` and
`y ∈ admissibleRandomL2Funs x δ`. -/
theorem le_methodErrorSq {μ : ℝ → ℂ} {W : Set (Lp ℂ 2 (volume : Measure ℝ))} {δ : ℝ}
    {φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : x ∈ W)
    {y : RandomL2Fun} (hy : y ∈ admissibleRandomL2Funs x δ) :
    (∫⁻ ω : y.Ω, ‖mulOp μ x - φ (y.toLp ω)‖ₑ ^ 2 ∂y.prob) ≤ methodErrorSq μ W δ φ := by
  rw [methodErrorSq_def]; exact le_iSup_of_le ⟨x, hx⟩ (le_iSup_of_le ⟨y, hy⟩ le_rfl)

/-- Upper bound on `methodErrorSq` from a uniform bound over all `x ∈ W` and
`y ∈ admissibleRandomL2Funs x δ`. -/
theorem methodErrorSq_le {μ : ℝ → ℂ} {W : Set (Lp ℂ 2 (volume : Measure ℝ))} {δ : ℝ}
    {φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)} {C : ℝ≥0∞}
    (hC : ∀ x ∈ W, ∀ y ∈ admissibleRandomL2Funs x δ,
      (∫⁻ ω : y.Ω, ‖mulOp μ x - φ (y.toLp ω)‖ₑ ^ 2 ∂y.prob) ≤ C) :
    methodErrorSq μ W δ φ ≤ C := by
  rw [methodErrorSq_def]; exact iSup_le fun x ↦ iSup_le fun y ↦ hC x.1 x.2 y.1 y.2

/-- Any recovery method `φ` upper-bounds `optimalRecoveryErrorSq`. -/
theorem optimalRecoveryErrorSq_le (μ : ℝ → ℂ) (W : Set (Lp ℂ 2 (volume : Measure ℝ))) (δ : ℝ)
    (φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :
    optimalRecoveryErrorSq μ W δ ≤ methodErrorSq μ W δ φ := iInf_le _ φ

/-- Uniform lower bound on `methodErrorSq` yields a lower bound on `optimalRecoveryErrorSq`. -/
theorem le_optimalRecoveryErrorSq {μ : ℝ → ℂ} {W : Set (Lp ℂ 2 (volume : Measure ℝ))} {δ : ℝ}
    {C : ℝ≥0∞}
    (hC : ∀ φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ),
      C ≤ methodErrorSq μ W δ φ) :
    C ≤ optimalRecoveryErrorSq μ W δ := le_iInf hC

/-- Converting an exact `ENNReal.ofReal r` formula for `methodErrorSq` (with `0 ≤ r`) into
`methodError = Real.sqrt r`. -/
theorem methodError_eq_of_sq_eq {μ : ℝ → ℂ} {W : Set (Lp ℂ 2 (volume : Measure ℝ))} {δ r : ℝ}
    {φ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (hr : 0 ≤ r) (h : methodErrorSq μ W δ φ = ENNReal.ofReal r) :
    methodError μ W δ φ = Real.sqrt r := by rw [methodError_def, h, ENNReal.toReal_ofReal hr]

/-- Converting an exact `ENNReal.ofReal r` formula for `optimalRecoveryErrorSq` (with `0 ≤ r`) into
`optimalRecoveryError = Real.sqrt r`. -/
theorem optimalRecoveryError_eq_of_sq_eq {μ : ℝ → ℂ} {W : Set (Lp ℂ 2 (volume : Measure ℝ))}
    {δ r : ℝ} (hr : 0 ≤ r) (h : optimalRecoveryErrorSq μ W δ = ENNReal.ofReal r) :
    optimalRecoveryError μ W δ = Real.sqrt r := by
  rw [optimalRecoveryError_def, h, ENNReal.toReal_ofReal hr]

end RandomL2AndRecoveryError

section CutoffAndOptimalMethod

/-- Integrand of the cutoff objective `\eqref{fs}`:
`(√(ν s) / ‖μ s‖ * (‖μ t‖ / √(ν t)) - 1) * ν t`. -/
def cutoffIntegrand (μ : ℝ → ℂ) (ν : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1) * ν t

/-- Definitional unfolding of `cutoffIntegrand`. -/
theorem cutoffIntegrand_def (μ : ℝ → ℂ) (ν : ℝ → ℝ) (s t : ℝ) :
    cutoffIntegrand μ ν s t =
      (Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1) * ν t := rfl

/-- `cutoffIntegrand` vanishes on the diagonal `t = s` when `0 < ν s` and `μ s ≠ 0`. -/
@[simp] theorem cutoffIntegrand_self {μ : ℝ → ℂ} {ν : ℝ → ℝ} {s : ℝ}
    (hν : 0 < ν s) (hμ : μ s ≠ 0) : cutoffIntegrand μ ν s s = 0 := by
  rw [cutoffIntegrand_def]
  have h1 : Real.sqrt (ν s) ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have h2 : ‖μ s‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
  have hmul : Real.sqrt (ν s) / ‖μ s‖ * (‖μ s‖ / Real.sqrt (ν s)) = 1 := by field_simp [h1, h2]
  rw [hmul, sub_self, zero_mul]

/-- `cutoffIntegrand` vanishes identically when `ν = 0`. -/
@[simp] theorem cutoffIntegrand_zero_nu (μ : ℝ → ℂ) (s t : ℝ) :
    cutoffIntegrand μ 0 s t = 0 := by simp [cutoffIntegrand_def]

/-- The cutoff objective `\eqref{fs}`: `f(s) = ∫ t in Set.Icc (-s) s, cutoffIntegrand μ ν s t`. -/
def cutoffObjective (μ : ℝ → ℂ) (ν : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Icc (-s) s, cutoffIntegrand μ ν s t

/-- Definitional unfolding of `cutoffObjective`. -/
theorem cutoffObjective_def (μ : ℝ → ℂ) (ν : ℝ → ℝ) (s : ℝ) :
    cutoffObjective μ ν s = ∫ t in Set.Icc (-s) s, cutoffIntegrand μ ν s t := rfl

/-- `cutoffObjective` vanishes at `s = 0`. -/
@[simp] theorem cutoffObjective_zero (μ : ℝ → ℂ) (ν : ℝ → ℝ) :
    cutoffObjective μ ν 0 = 0 := by rw [cutoffObjective_def]; simp

/-- For `0 ≤ s`, `cutoffObjective μ ν s` equals the interval integral over `(-s)..s`. -/
theorem cutoffObjective_eq_intervalIntegral (μ : ℝ → ℂ) (ν : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    cutoffObjective μ ν s = ∫ t in (-s)..s, cutoffIntegrand μ ν s t := by
  rw [cutoffObjective_def, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

/-- Almost-everywhere division-free expression for `cutoffIntegrand` when `ν > 0` almost
everywhere. -/
theorem cutoffIntegrand_ae_eq {μ : ℝ → ℂ} {ν : ℝ → ℝ}
    (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (s : ℝ) :
    cutoffIntegrand μ ν s =ᵐ[volume]
      fun t ↦ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ * Real.sqrt (ν t)) - ν t := by
  filter_upwards [hν_pos] with t ht
  rw [cutoffIntegrand_def, sub_mul, one_mul]
  congr 1
  have hsqrt : Real.sqrt (ν t) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt (ν t) * Real.sqrt (ν t) = ν t := Real.mul_self_sqrt ht.le
  calc
    Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) * ν t
      = Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) *
          (Real.sqrt (ν t) * Real.sqrt (ν t)) := by rw [hsq]
    _ = Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ * Real.sqrt (ν t)) := by field_simp [hsqrt]

/-- Local integrability of `cutoffIntegrand μ ν s` on any closed interval `Set.Icc a b`. -/
theorem integrableOn_cutoffIntegrand {μ : ℝ → ℂ} {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (s a b : ℝ) :
    IntegrableOn (cutoffIntegrand μ ν s) (Set.Icc a b) volume := by
  have hcont : Continuous
      (fun t : ℝ ↦ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ * Real.sqrt (ν t)) - ν t) :=
    (continuous_const.mul ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt)).sub hν_cont
  exact hcont.integrableOn_Icc.congr (cutoffIntegrand_ae_eq hν_pos s).symm.restrict

private theorem cutoffObjective_eq_sub_integrals {μ : ℝ → ℂ} {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hμ_cont : Continuous μ)
    (s : ℝ) :
    cutoffObjective μ ν s =
      Real.sqrt (ν s) / ‖μ s‖ * (∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t)) -
        ∫ t in Set.Icc (-s) s, ν t := by
  have hint1 : IntegrableOn (fun t ↦ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ * Real.sqrt (ν t)))
      (Set.Icc (-s) s) volume :=
    (continuous_const.mul ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt)).integrableOn_Icc
  rw [cutoffObjective_def, integral_congr_ae (cutoffIntegrand_ae_eq hν_pos s).restrict,
    integral_sub hint1 hν_cont.integrableOn_Icc, integral_const_mul]

private theorem inv_ratio_mul_ratio_ge_one {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {s t : ℝ} (hs : 0 < s) (ht0 : t ≠ 0) (hst : |t| ≤ s)
    (hνs : 0 < ν s) (hμs : 0 < ‖μ s‖) :
    1 ≤ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) := by
  have hratio_le : ‖μ s‖ / Real.sqrt (ν s) ≤ ‖μ t‖ / Real.sqrt (ν t) := by
    simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
      hratio_anti (abs_pos.mpr ht0) hs hst
  calc
    (1 : ℝ) = Real.sqrt (ν s) / ‖μ s‖ * (‖μ s‖ / Real.sqrt (ν s)) := by
      field_simp [(Real.sqrt_pos.mpr hνs).ne', hμs.ne']
    _ ≤ Real.sqrt (ν s) / ‖μ s‖ * (‖μ t‖ / Real.sqrt (ν t)) :=
      mul_le_mul_of_nonneg_left hratio_le (div_pos (Real.sqrt_pos.mpr hνs) hμs).le

private theorem cutoffIntegrand_ae_nonneg_on_Icc {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (-s) s), 0 ≤ cutoffIntegrand μ ν s t := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ae_ne_zero] with t ht ht0
  obtain ⟨hνs, hμs⟩ := hpos s hs.ne'
  obtain ⟨hνt, _⟩ := hpos t ht0
  have hge := inv_ratio_mul_ratio_ge_one hν_even hμ_even hratio_anti hs ht0 (abs_le.mpr ht) hνs hμs
  rw [cutoffIntegrand_def]
  exact mul_nonneg (sub_nonneg.mpr hge) hνt.le

/-- Continuity of `cutoffObjective μ ν` on `Set.Ioi 0`. -/
theorem continuousOn_cutoffObjective_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    ContinuousOn (cutoffObjective μ ν) (Set.Ioi 0) := by
  have hg1 : Continuous (fun t : ℝ ↦ ‖μ t‖ * Real.sqrt (ν t)) :=
    (continuous_norm.comp hμ_cont).mul hν_cont.sqrt
  have hsplit : ∀ {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : 0 < s),
      ∫ t in Set.Icc (-s) s, g t = (∫ t in (0 : ℝ)..s, g t) - ∫ t in (0 : ℝ)..(-s), g t := by
    intro g hg s hs
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-s) 0) (hg.intervalIntegrable 0 s),
      intervalIntegral.integral_symm (-s) 0]; ring
  have heq : EqOn (cutoffObjective μ ν)
      (fun s ↦ Real.sqrt (ν s) / ‖μ s‖ *
        ((∫ t in (0 : ℝ)..s, ‖μ t‖ * Real.sqrt (ν t)) -
          ∫ t in (0 : ℝ)..(-s), ‖μ t‖ * Real.sqrt (ν t)) -
        ((∫ t in (0 : ℝ)..s, ν t) - ∫ t in (0 : ℝ)..(-s), ν t))
      (Set.Ioi 0) := fun s hs ↦ by
    rw [cutoffObjective_eq_sub_integrals hν_cont hν_pos hμ_cont s, hsplit hg1 hs.out,
      hsplit hν_cont hs.out]
  have hinv := continuousOn_inv_ratio_Ioi hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  have hc1 : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, ‖μ t‖ * Real.sqrt (ν t)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg1.intervalIntegrable a b) 0
  have hc2 : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, ν t) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hν_cont.intervalIntegrable a b) 0
  exact ((hinv.mul (hc1.sub (hc1.comp continuous_neg)).continuousOn).sub
    (hc2.sub (hc2.comp continuous_neg)).continuousOn).congr heq

/-- Monotonicity of `cutoffObjective μ ν` on `Set.Ioi 0`. -/
theorem monotoneOn_cutoffObjective_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    MonotoneOn (cutoffObjective μ ν) (Set.Ioi 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [cutoffObjective_def, cutoffObjective_def]
  have hstep1 : ∫ t in Set.Icc (-s₁) s₁, cutoffIntegrand μ ν s₁ t ≤
      ∫ t in Set.Icc (-s₁) s₁, cutoffIntegrand μ ν s₂ t := by
    refine setIntegral_mono_ae_restrict
      (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s₁ (-s₁) s₁)
      (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s₂ (-s₁) s₁) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae ae_ne_zero] with t _ ht0
    obtain ⟨hν₂, hμ₂⟩ := hpos s₂ hs₂.out.ne'
    obtain ⟨hνt, _⟩ := hpos t ht0
    have hinv_le : Real.sqrt (ν s₁) / ‖μ s₁‖ ≤ Real.sqrt (ν s₂) / ‖μ s₂‖ := by
      have hp2 : 0 < ‖μ s₂‖ / Real.sqrt (ν s₂) := div_pos hμ₂ (Real.sqrt_pos.mpr hν₂)
      simpa [inv_div] using inv_anti₀ hp2 (hratio_anti hs₁ hs₂ hs₁₂)
    have h1 : Real.sqrt (ν s₁) / ‖μ s₁‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1 ≤
        Real.sqrt (ν s₂) / ‖μ s₂‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1 := by
      linarith [mul_le_mul_of_nonneg_right hinv_le
        (div_nonneg (norm_nonneg (μ t)) (Real.sqrt_nonneg (ν t)))]
    exact mul_le_mul_of_nonneg_right h1 hνt.le
  have hnonneg2 := cutoffIntegrand_ae_nonneg_on_Icc hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti hs₂.out
  exact hstep1.trans (setIntegral_mono_set
    (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s₂ (-s₂) s₂)
    hnonneg2 (.of_forall (Set.Icc_subset_Icc (by linarith) hs₁₂)))

/-- `cutoffObjective μ ν s` tends to `0` as `s → 0⁺`. -/
theorem tendsto_cutoffObjective_nhdsWithin_zero {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0)) :
    Tendsto (cutoffObjective μ ν) (𝓝[>] 0) (𝓝 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hν1, hμ1⟩ := hpos 1 one_ne_zero
  let R₁ : ℝ := Real.sqrt (ν 1) / ‖μ 1‖
  have hR₁_nonneg : 0 ≤ R₁ := div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt).continuousOn (s := Set.Icc (-1 : ℝ) 1)
  let K : ℝ := max M 0
  have hlower : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ cutoffObjective μ ν s :=
    eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [cutoffObjective_def]
      exact integral_nonneg_of_ae (cutoffIntegrand_ae_nonneg_on_Icc hν_cont hν_pos hν_even
        hμ_cont hμ_pos hμ_even hratio_anti hs)
  have hupper : ∀ᶠ s in 𝓝[>] (0 : ℝ), cutoffObjective μ ν s ≤ R₁ * (2 * K * s) := by
    refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ ?_
    rw [cutoffObjective_eq_sub_integrals hν_cont hν_pos hμ_cont s]
    have hν_int_nonneg : 0 ≤ ∫ t in Set.Icc (-s) s, ν t :=
      setIntegral_nonneg measurableSet_Icc fun t _ ↦ continuous_nonneg_of_ae_pos hν_cont hν_pos t
    have hinv_le : Real.sqrt (ν s) / ‖μ s‖ ≤ R₁ := by
      have hp1 : 0 < ‖μ 1‖ / Real.sqrt (ν 1) := div_pos hμ1 (Real.sqrt_pos.mpr hν1)
      simpa [R₁, inv_div] using inv_anti₀ hp1 (hratio_anti hs.1 zero_lt_one hs.2.le)
    have hint_le : ∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t) ≤ 2 * K * s := by
      have h1 : ∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t) ≤ ∫ _ in Set.Icc (-s) s, K := by
        refine setIntegral_mono_on
          ((continuous_norm.comp hμ_cont).mul hν_cont.sqrt).integrableOn_Icc
          (integrableOn_const (hs := volume_Icc_ne_top (-s) s)) measurableSet_Icc fun t ht ↦ ?_
        have hle := hM t ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.2]⟩
        simp only [Pi.mul_apply, Function.comp_apply] at hle
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))] at hle
        exact hle.trans (le_max_left _ _)
      have hvol : ∫ _ in Set.Icc (-s) s, K = 2 * K * s := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [hs.1])]; ring
      exact h1.trans_eq hvol
    have hint_nonneg : 0 ≤ ∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t) :=
      setIntegral_nonneg measurableSet_Icc fun t _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    calc
      Real.sqrt (ν s) / ‖μ s‖ * (∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t)) -
          ∫ t in Set.Icc (-s) s, ν t
        ≤ Real.sqrt (ν s) / ‖μ s‖ * (∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t)) := by linarith
      _ ≤ R₁ * (∫ t in Set.Icc (-s) s, ‖μ t‖ * Real.sqrt (ν t)) :=
          mul_le_mul_of_nonneg_right hinv_le hint_nonneg
      _ ≤ R₁ * (2 * K * s) := mul_le_mul_of_nonneg_left hint_le hR₁_nonneg
  have hlim : Tendsto (fun s : ℝ ↦ R₁ * (2 * K * s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun s : ℝ ↦ R₁ * (2 * K * s)) (𝓝 (0 : ℝ)) (𝓝 (R₁ * (2 * K * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa using hc.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlower hupper

/-- Existence of a positive cutoff threshold `t_δ > 0` solving `cutoffObjective μ ν t_δ = (δ^2)⁻¹`
(Erratum 2b). -/
theorem exists_cutoffObjective_eq_inv_sq {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (htend : Tendsto (cutoffObjective μ ν) atTop atTop) (hδ : 0 < δ) :
    ∃ t_δ > 0, cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹ := by
  have hinv_pos : 0 < (δ ^ 2)⁻¹ := by positivity
  have ht0 := tendsto_cutoffObjective_nhdsWithin_zero hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((ht0.eventually (Iio_mem_nhds hinv_pos)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hab⟩ :=
    ((htend.eventually (Ioi_mem_atTop (δ ^ 2)⁻¹)).and (Ici_mem_atTop a)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hcont := (continuousOn_cutoffObjective_Ioi hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti).mono hsub
  obtain ⟨t_δ, ht_mem, ht_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨t_δ, lt_of_lt_of_le ha_pos ht_mem.1, ht_eq⟩

/-- Optimal cutoff multiplier weight
`\alpha(t) = (1 - \frac{\sqrt{\nu(t)}}{|\mu(t)|}\frac{|\mu(t_\delta)|}{\sqrt{\nu(t_\delta)}})_+`
from Theorem `\label{T1}`. -/
def optimalMultiplierWeight (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ t : ℝ) : ℝ :=
  max (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) 0

/-- Definitional unfolding of `optimalMultiplierWeight`. -/
theorem optimalMultiplierWeight_def (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ t : ℝ) :
    optimalMultiplierWeight μ ν t_δ t =
      max (1 - Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ))) 0 := rfl

/-- Non-negativity of `optimalMultiplierWeight`. -/
@[simp] theorem optimalMultiplierWeight_nonneg (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ t : ℝ) :
    0 ≤ optimalMultiplierWeight μ ν t_δ t := le_max_right _ _

/-- Upper bound `optimalMultiplierWeight μ ν t_δ t ≤ 1`. -/
@[simp] theorem optimalMultiplierWeight_le_one (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ t : ℝ) :
    optimalMultiplierWeight μ ν t_δ t ≤ 1 := by
  rw [optimalMultiplierWeight_def]
  have hnonneg : 0 ≤ Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by positivity
  exact max_le (by linarith) zero_le_one

/-- `optimalMultiplierWeight μ ν t_δ t_δ = 0` when `0 < ν t_δ` and `μ t_δ ≠ 0`. -/
@[simp] theorem optimalMultiplierWeight_self {μ : ℝ → ℂ} {ν : ℝ → ℝ} {t_δ : ℝ}
    (hν : 0 < ν t_δ) (hμ : μ t_δ ≠ 0) : optimalMultiplierWeight μ ν t_δ t_δ = 0 := by
  rw [optimalMultiplierWeight_def]
  have h1 : Real.sqrt (ν t_δ) ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have h2 : ‖μ t_δ‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
  have hmul : Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) = 1 := by
    field_simp [h1, h2]
  rw [hmul, sub_self, max_self]

/-- Vanishing of `optimalMultiplierWeight μ ν t_δ t` for `|t| ≥ t_δ`. -/
theorem optimalMultiplierWeight_eq_zero_of_abs_ge {ν : ℝ → ℝ} {μ : ℝ → ℂ} {t_δ t : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ s ∂volume, 0 < ν s) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ s ∂volume, 0 < ‖μ s‖)
    (hμ_even : Function.Even (fun s ↦ ‖μ s‖))
    (hratio_anti : AntitoneOn (fun s ↦ ‖μ s‖ / Real.sqrt (ν s)) (Set.Ioi 0))
    (ht_δ : 0 < t_δ) (ht : t_δ ≤ |t|) :
    optimalMultiplierWeight μ ν t_δ t = 0 := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hνt, hμt⟩ := hpos t (abs_pos.mp (ht_δ.trans_le ht))
  have hratio_le : ‖μ t‖ / Real.sqrt (ν t) ≤ ‖μ t_δ‖ / Real.sqrt (ν t_δ) := by
    simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
      hratio_anti ht_δ (ht_δ.trans_le ht) ht
  have hprod_ge : 1 ≤ Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by
    calc
      (1 : ℝ) = Real.sqrt (ν t) / ‖μ t‖ * (‖μ t‖ / Real.sqrt (ν t)) := by
        field_simp [(Real.sqrt_pos.mpr hνt).ne', hμt.ne']
      _ ≤ Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) :=
        mul_le_mul_of_nonneg_left hratio_le (div_pos (Real.sqrt_pos.mpr hνt) hμt).le
  rw [optimalMultiplierWeight_def]; exact max_eq_right (sub_nonpos.mpr hprod_ge)

/-- Optimal recovery multiplier method
`\varphi(y)(t) = \alpha(t) \mu(t) y(t)` on `L²(ℝ; ℂ)`. -/
def optimalMultiplierMethod (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ : ℝ)
    (y : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp
      (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t)
      2 volume then
    h.toLp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t)
  else 0

/-- Definitional unfolding of `optimalMultiplierMethod`. -/
theorem optimalMultiplierMethod_def (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ : ℝ)
    (y : Lp ℂ 2 (volume : Measure ℝ)) :
    optimalMultiplierMethod μ ν t_δ y = by
      classical
      exact if h : MemLp
          (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t)
          2 volume then
        h.toLp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t)
      else 0 := rfl

/-- `optimalMultiplierMethod μ ν t_δ` sends `0` to `0`. -/
@[simp] theorem optimalMultiplierMethod_zero (μ : ℝ → ℂ) (ν : ℝ → ℝ) (t_δ : ℝ) :
    optimalMultiplierMethod μ ν t_δ 0 = 0 := by
  have hae : (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t *
      ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht; simp
  have hmem : MemLp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t *
      ((0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) 2 volume :=
    (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm
  apply Lp.ext_iff.mpr
  rw [optimalMultiplierMethod_def, dite_eq_left hmem]
  exact hmem.coeFn_toLp.trans (hae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)

private theorem optimalMultiplierWeight_mul_bound {ν : ℝ → ℝ} {μ : ℝ → ℂ} {t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (ht_δ : 0 < t_δ) :
    ∃ C ≥ 0, ∀ t : ℝ, ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t‖ ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμ_cont.continuousOn : ContinuousOn μ (Set.Icc (-t_δ) t_δ))
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (optimalMultiplierWeight_nonneg _ _ _ _)]
    calc
      optimalMultiplierWeight μ ν t_δ t * ‖μ t‖ ≤ 1 * M :=
        mul_le_mul (optimalMultiplierWeight_le_one _ _ _ _) (hM t ht) (norm_nonneg _) zero_le_one
      _ ≤ max M 0 := by linarith [le_max_left M 0]
  · have habs_ge : t_δ ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hgt.le)
    simp [optimalMultiplierWeight_eq_zero_of_abs_ge hν_cont hν_pos hν_even hμ_cont hμ_pos
      hμ_even hratio_anti ht_δ habs_ge]

private theorem aestronglyMeasurable_optimalMultiplierWeight_mul {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (t_δ : ℝ) :
    AEStronglyMeasurable
      (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t) volume := by
  have hm_w : Measurable (optimalMultiplierWeight μ ν t_δ) :=
    (measurable_const.sub ((hν_cont.sqrt.measurable.div
      (continuous_norm.comp hμ_cont).measurable).mul measurable_const)).max measurable_const
  exact ((Complex.continuous_ofReal.measurable.comp hm_w).mul
    hμ_cont.measurable).aestronglyMeasurable

/-- The effective symbol `t ↦ α(t) * μ(t)` belongs to `L^∞(ℝ)` whenever `0 < t_δ`. -/
theorem memLp_optimalMultiplierWeight_mul {ν : ℝ → ℝ} {μ : ℝ → ℂ} {t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (ht_δ : 0 < t_δ) :
    MemLp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t) ∞ volume := by
  obtain ⟨C, _, hC⟩ := optimalMultiplierWeight_mul_bound hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti ht_δ
  exact memLp_top_of_bound (aestronglyMeasurable_optimalMultiplierWeight_mul hν_cont hμ_cont t_δ)
    C (.of_forall hC)

/-- For every `y ∈ L²(ℝ; ℂ)`, `t ↦ α(t) * μ(t) * y(t)` belongs to `L²(ℝ; ℂ)`. -/
theorem memLp_optimalMultiplierMethod_integrand {ν : ℝ → ℝ} {μ : ℝ → ℂ} {t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (ht_δ : 0 < t_δ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t)
      2 volume := by
  obtain ⟨C, _, hC⟩ := optimalMultiplierWeight_mul_bound hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti ht_δ
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t) volume :=
    (aestronglyMeasurable_optimalMultiplierWeight_mul hν_cont hμ_cont t_δ).mul
      (Lp.aestronglyMeasurable y)
  have hysq : Integrable (fun t ↦ ‖(y : ℝ → ℂ) t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable y)).mp (Lp.memLp y)
  have hsq_int : Integrable
      (fun t ↦ ‖((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t‖ ^ 2)
      volume := by
    refine (hysq.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t)])
        (hC t)) (sq_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int

/-- Almost-everywhere evaluation formula for `optimalMultiplierMethod`. -/
theorem coeFn_optimalMultiplierMethod {ν : ℝ → ℝ} {μ : ℝ → ℂ} {t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (ht_δ : 0 < t_δ) (y : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(optimalMultiplierMethod μ ν t_δ y) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ((optimalMultiplierWeight μ ν t_δ t : ℝ) : ℂ) * μ t * (y : ℝ → ℂ) t := by
  have hmem := memLp_optimalMultiplierMethod_integrand hν_cont hν_pos hν_even hμ_cont hμ_pos
    hμ_even hratio_anti ht_δ y
  rw [optimalMultiplierMethod_def, dite_eq_left hmem]; exact hmem.coeFn_toLp

/-- Joint non-vacuity witness for the Section 2 optimal recovery setting: for
`μ(t) = 1`, `ν(t) = t^2 + 1`, and `δ = 1`, every hypothesis of Theorem `\label{T1}` holds,
`t_δ > 0` solves `cutoffObjective μ ν t_δ = (δ^2)⁻¹`, there exists a nonzero element
`x ∈ weightedL2Ellipsoid ν`, and `rademacherShiftRandomL2Fun x δ` is an admissible observation
with strictly positive variance on `Set.Icc (-1) 1`. -/
theorem exists_section2_joint_witness :
    let μ : ℝ → ℂ := fun _ ↦ 1
    let ν : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let δ : ℝ := 1
    Continuous ν ∧ (∀ᵐ t ∂volume, 0 < ν t) ∧ Function.Even ν ∧
      Continuous μ ∧ (∀ᵐ t ∂volume, 0 < ‖μ t‖) ∧ Function.Even (fun t ↦ ‖μ t‖) ∧
      AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0) ∧
      Tendsto (cutoffObjective μ ν) atTop atTop ∧ 0 < δ ∧
      (∃ t_δ > 0, cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) ∧
      (∃ x ∈ weightedL2Ellipsoid ν, x ≠ 0 ∧
        rademacherShiftRandomL2Fun x δ ∈ admissibleRandomL2Funs x δ ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          (0 : ℝ≥0∞) < ∫⁻ ω, ‖(rademacherShiftRandomL2Fun x δ).eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2
            ∂(rademacherShiftRandomL2Fun x δ).prob) := by
  let μ : ℝ → ℂ := fun _ ↦ 1; let ν : ℝ → ℝ := fun t ↦ t ^ 2 + 1; let δ : ℝ := 1
  have hν_cont : Continuous ν := by dsimp [ν]; fun_prop
  have hν_pos : ∀ᵐ t ∂volume, 0 < ν t := .of_forall fun t ↦ by dsimp [ν]; positivity
  have hν_even : Function.Even ν := fun t ↦ by dsimp [ν]; ring
  have hμ_cont : Continuous μ := continuous_const
  have hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖ := .of_forall fun _ ↦ by dsimp [μ]; simp
  have hμ_even : Function.Even (fun t ↦ ‖μ t‖) := fun _ ↦ rfl
  have hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0) :=
    fun a ha b hb hab ↦ by
      dsimp [μ, ν]; simp only [norm_one, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [ha.out, hb.out]))
  have htend : Tendsto (cutoffObjective μ ν) atTop atTop := by
    have hbound : ∀ᶠ s in atTop, 2 * (s - 2) ≤ cutoffObjective μ ν s := by
      refine eventually_atTop.mpr ⟨2, fun s hs ↦ ?_⟩
      have hs_pos : 0 < s := by linarith
      rw [cutoffObjective_def]
      have hmono : ∫ t in Set.Icc (-1 : ℝ) 1, cutoffIntegrand μ ν s t ≤
          ∫ t in Set.Icc (-s) s, cutoffIntegrand μ ν s t :=
        setIntegral_mono_set (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s (-s) s)
          (cutoffIntegrand_ae_nonneg_on_Icc hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
            hratio_anti hs_pos) (.of_forall (Set.Icc_subset_Icc (by linarith) (by linarith)))
      have hconst_le : ∫ _ in Set.Icc (-1 : ℝ) 1, (s - 2) ≤
          ∫ t in Set.Icc (-1 : ℝ) 1, cutoffIntegrand μ ν s t := by
        refine setIntegral_mono_on (integrableOn_const (hs := volume_Icc_ne_top (-1) 1))
          (integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont s (-1) 1) measurableSet_Icc
          fun t ht ↦ ?_
        have hνt : 0 < t ^ 2 + 1 := by positivity
        have hsq : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hνt).ne'
        have hce : cutoffIntegrand μ ν s t = Real.sqrt (s ^ 2 + 1) * Real.sqrt (t ^ 2 + 1) -
            (t ^ 2 + 1) := by
          rw [cutoffIntegrand_def]; dsimp [μ, ν]; simp only [norm_one, div_one, one_mul, sub_mul]
          nth_rw 2 [← Real.mul_self_sqrt hνt.le]; field_simp [hsq]
        rw [hce]
        have hs_le_sqrt : s ≤ Real.sqrt (s ^ 2 + 1) := by
          nth_rw 1 [← Real.sqrt_sq hs_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
        have ht_ge_one : 1 ≤ Real.sqrt (t ^ 2 + 1) := by
          nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
        have hprod : s ≤ Real.sqrt (s ^ 2 + 1) * Real.sqrt (t ^ 2 + 1) := by
          simpa using mul_le_mul hs_le_sqrt ht_ge_one zero_le_one (Real.sqrt_nonneg _)
        linarith [show t ^ 2 + 1 ≤ 2 by nlinarith [ht.1, ht.2]]
      have hvol : ∫ _ in Set.Icc (-1 : ℝ) 1, (s - 2) = 2 * (s - 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]; ring
      exact hvol.symm.trans_le (hconst_le.trans hmono)
    exact tendsto_atTop_mono' atTop hbound
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))).const_mul_atTop zero_lt_two)
  have htδ := exists_cutoffObjective_eq_inv_sq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti htend zero_lt_one
  let f : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ ((1 / 2 : ℝ) : ℂ))
  have hf₂ : MemLp f 2 volume := indicator_Icc_const_memLp (-1) 1 ((1 / 2 : ℝ) : ℂ)
  let x : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have hx_mem : x ∈ weightedL2Ellipsoid ν := by
    have hae : (fun t ↦ ν t * ‖(x : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
        (Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ (t ^ 2 + 1) / 4) := by
      filter_upwards [hf₂.coeFn_toLp] with t ht
      rw [ht]; by_cases hmem : t ∈ Set.Icc (-1 : ℝ) 1
      · simp [f, ν, hmem]; ring
      · simp [f, hmem]
    have hint_ind : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ (t ^ 2 + 1) / 4))
        volume :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 2 + 1) / 4).integrableOn_Icc.integrable_indicator
        measurableSet_Icc
    refine ⟨hint_ind.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_indicator measurableSet_Icc]
    have hle : ∫ t in Set.Icc (-1 : ℝ) 1, (t ^ 2 + 1) / 4 ≤
        ∫ _ in Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) :=
      setIntegral_mono_on
        (by fun_prop : Continuous fun t : ℝ ↦ (t ^ 2 + 1) / 4).integrableOn_Icc
        (integrableOn_const (hs := volume_Icc_ne_top (-1) 1)) measurableSet_Icc
        fun t ht ↦ by linarith [show t ^ 2 ≤ 1 by nlinarith [ht.1, ht.2]]
    have hvol : ∫ _ in Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    exact hle.trans_eq hvol
  have hx_ne : x ≠ 0 := by
    intro hzero
    have hae : f =ᵐ[volume] (0 : ℝ → ℂ) := hf₂.coeFn_toLp.symm.trans (by
      change (⇑x : ℝ → ℂ) =ᵐ[volume] 0; rw [hzero]; exact Lp.coeFn_zero ℂ 2 _)
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {t : ℝ | f t ≠ 0} := fun t ht ↦ by
      simp only [Set.mem_ofPred_eq, f]; rw [Set.indicator_of_mem ht]; norm_num
    have hpos_meas : 0 < volume (Set.Icc (-1 : ℝ) 1) := by rw [Real.volume_Icc]; positivity
    exact hpos_meas.ne' (measure_mono_null hsub (ae_iff.mp hae))
  have hrad := rademacherShiftRandomL2Fun_mem_admissible x δ
  have hvar : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (0 : ℝ≥0∞) < ∫⁻ ω, ‖(rademacherShiftRandomL2Fun x δ).eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2
        ∂(rademacherShiftRandomL2Fun x δ).prob := fun t ht ↦ by
    rw [rademacherShiftRandomL2Fun_var_on_Icc x δ ht]; simp [δ]
  exact ⟨hν_cont, hν_pos, hν_even, hμ_cont, hμ_pos, hμ_even, hratio_anti, htend, zero_lt_one,
    htδ, x, hx_mem, hx_ne, hrad, hvar⟩

end CutoffAndOptimalMethod
end Papers.arxiv_2405_11363
