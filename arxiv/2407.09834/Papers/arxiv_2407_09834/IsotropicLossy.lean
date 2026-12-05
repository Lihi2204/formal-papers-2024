module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2407_09834.MaxwellProblems
public import Papers.arxiv_2407_09834.ScalarAndNormalFields

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Isotropic Lossy Electromagnetic Media

This module formalizes Section 5.1 of Ciarlet and Modave (arXiv:2407.09834) on isotropic lossy
time-harmonic electromagnetic media, proved in Lean with standard axioms:
scalar-to-isotropic-tensor ellipticity bridges, $L^\infty$ boundedness and phase-angle bounds for
complex lossy permittivities $\varepsilon_c = \varepsilon_r + i\sigma/\omega$, directional
coercivity and Hadamard well-posedness for the Dirichlet, Neumann, and Robin Maxwell
formulations, sharp $\Theta$-set intersection characterizations, and explicit coercivity constants
for homogeneous coefficients.

## Main declarations

* Isotropic tensor bridges: `isoTensor`, `memTensorLInfOn_isoTensor_iff`,
  `tensorLInfNormOn_isoTensor`, `isEllipticityDirectionWithOn_isoTensor_iff`,
  `isEllipticityDirectionOn_isoTensor_iff`, `isEllipticTensorOn_isoTensor_iff`,
  `thetaSetOn_isoTensor`, `isoTensor_inv`, `memTensorLInfOn_inv_isoTensor_pos`, and
  `thetaSetOn_neg_inv_isoTensor_pos`.
* Lossy permittivity bounds: `lossyPermittivity`, `arg_eq_arctan_of_re_pos`, and
  `lossyPermittivity_properties`.
* Dirichlet and Neumann coercivity & sharp $\Theta$-sets: `isotropicLossy_thetaSet_inter_subset`,
  `isotropicLossy_dirichlet_neumann_coercive`, `isotropicLossy_thetaSet_inter_eq`,
  `isotropicLossy_thetaSet_inter_eq_of_continuousOn`, and
  `isotropicLossy_const_dirichlet_neumann_coercive`.
* Robin coercivity & sharp $\Theta$-sets: `isotropicLossy_robin_thetaSet_inter_subset`,
  `isotropicLossy_robin_coercive`, `isotropicLossy_robin_thetaSet_inter_eq`, and
  `isotropicLossy_const_robin_coercive`.

## Source correspondence

Corresponds to Section 5.1 (`5_applications.tex` lines 13–296):
* Scalar lossy permittivity and isotropic tensors (`5_applications.tex` lines 15–39): `isoTensor`,
  `lossyPermittivity`, `lossyPermittivity_properties`.
* Dirichlet and Neumann coercivity and $\Theta$-set characterization (`5_applications.tex` lines
  41–58): `isotropicLossy_thetaSet_inter_subset`, `isotropicLossy_dirichlet_neumann_coercive`,
  `isotropicLossy_thetaSet_inter_eq`, `isotropicLossy_thetaSet_inter_eq_of_continuousOn`.
* Robin coercivity and $\Theta$-set characterization (`5_applications.tex` lines 164–235):
  `isotropicLossy_robin_thetaSet_inter_subset`, `isotropicLossy_robin_coercive`,
  `isotropicLossy_robin_thetaSet_inter_eq`.
* Homogeneous coercivity constants (`5_applications.tex` lines 237–296):
  `isotropicLossy_const_dirichlet_neumann_coercive`, `isotropicLossy_const_robin_coercive`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section IsotropicLossyMedia

/-- Isotropic complex $d \times d$ tensor field $\xi(\mathbf{x}) I_d$. -/
def isoTensor {d : ℕ} (ξ : Euclid3 → ℂ) : Euclid3 → Matrix (Fin d) (Fin d) ℂ :=
  fun x ↦ (ξ x) • (1 : Matrix (Fin d) (Fin d) ℂ)

lemma isoTensor_def {d : ℕ} (ξ : Euclid3 → ℂ) :
    isoTensor (d := d) ξ = fun x ↦ (ξ x) • (1 : Matrix (Fin d) (Fin d) ℂ) := rfl

@[simp, grind =] lemma isoTensor_apply {d : ℕ} (ξ : Euclid3 → ℂ) (x : Euclid3) :
    isoTensor (d := d) ξ x = (ξ x) • (1 : Matrix (Fin d) (Fin d) ℂ) := rfl

private lemma norm_smul_one_complex {d : ℕ} (hd : 0 < d) (c : ℂ) :
    ‖c • (1 : Matrix (Fin d) (Fin d) ℂ)‖ = ‖c‖ := by
  rw [norm_smul, l2_opNorm_one_eq_one hd, mul_one]

lemma memTensorLInfOn_isoTensor_iff {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    (ξ : Euclid3 → ℂ) :
    MemTensorLInfOn μ (isoTensor (d := d) ξ) ↔ MemScalarLInfOn μ ξ := by
  have hmeas : AEStronglyMeasurable (isoTensor (d := d) ξ) μ ↔ AEStronglyMeasurable ξ μ := by
    refine ⟨fun h ↦ ?_, fun h ↦ (continuous_id.smul continuous_const).comp_aestronglyMeasurable h⟩
    have h0 := (continuous_apply_apply (⟨0, hd⟩ : Fin d) ⟨0, hd⟩).comp_aestronglyMeasurable h
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    simp [isoTensor_apply]
  have hnorm : ∀ x, ‖isoTensor (d := d) ξ x‖₊ = ‖ξ x‖₊ := fun x ↦
    Subtype.ext (norm_smul_one_complex hd (ξ x))
  simp_rw [memTensorLInfOn_def, memScalarLInfOn_def, hmeas, hnorm]

lemma tensorLInfNormOn_isoTensor {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d) (ξ : Euclid3 → ℂ) :
    tensorLInfNormOn μ (isoTensor (d := d) ξ) = scalarLInfNormOn μ ξ := by
  have hnorm : ∀ x, ‖isoTensor (d := d) ξ x‖₊ = ‖ξ x‖₊ := fun x ↦
    Subtype.ext (norm_smul_one_complex hd (ξ x))
  simp_rw [tensorLInfNormOn_def, scalarLInfNormOn_def, hnorm]

private lemma inner_toVecC_smul_one {d : ℕ} (c : ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    ⟪z, toVecC ((c • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ z.ofLp)⟫_ℂ =
      c * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, toVecC_smul, toVecC_ofLp, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp

lemma isEllipticityDirectionWithOn_isoTensor_iff {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    (ξ : Euclid3 → ℂ) (θ c : ℝ) :
    IsEllipticityDirectionWithOn μ (isoTensor (d := d) ξ) θ c ↔
      IsEllipticScalarWithOn μ ξ θ c := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx z ↦ ?_⟩
  · let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    simpa [isoTensor_apply, inner_toVecC_smul_one, he] using hx e
  · rw [isoTensor_apply, inner_toVecC_smul_one]
    have hmul : Complex.exp (Complex.I * θ) * (ξ x * ((‖z‖ ^ 2 : ℝ) : ℂ)) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) * ξ x) := by ring
    rw [hmul, Complex.re_ofReal_mul, mul_comm (‖z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg ‖z‖)

lemma isEllipticityDirectionOn_isoTensor_iff {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    (ξ : Euclid3 → ℂ) (θ : ℝ) :
    IsEllipticityDirectionOn μ (isoTensor (d := d) ξ) θ ↔ IsEllipticScalarDirOn μ ξ θ :=
  exists_congr fun _ ↦ isEllipticityDirectionWithOn_isoTensor_iff hd ξ θ _

lemma isEllipticTensorOn_isoTensor_iff {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    (ξ : Euclid3 → ℂ) :
    IsEllipticTensorOn μ (isoTensor (d := d) ξ) ↔ IsEllipticScalarOn μ ξ :=
  and_congr (memTensorLInfOn_isoTensor_iff hd ξ)
    (exists_congr fun θ ↦ isEllipticityDirectionOn_isoTensor_iff hd ξ θ)

lemma thetaSetOn_isoTensor {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d) (ξ : Euclid3 → ℂ) :
    thetaSetOn μ (isoTensor (d := d) ξ) = thetaSetScalarOn μ ξ := by
  ext θ; exact and_congr_right fun _ ↦ isEllipticityDirectionOn_isoTensor_iff hd ξ θ

lemma isoTensor_inv {d : ℕ} (ξ : Euclid3 → ℂ) (x : Euclid3) (hx : ξ x ≠ 0) :
    (isoTensor (d := d) ξ x)⁻¹ = (ξ x)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let invM : Matrix (Fin d) (Fin d) ℂ := (ξ x)⁻¹ • 1
  let inst : Invertible (isoTensor (d := d) ξ x) :=
    ⟨invM, by
      rw [isoTensor_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ hx, one_smul],
      by
      rw [isoTensor_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hx, one_smul]⟩
  rw [← Matrix.invOf_eq_nonsing_inv (isoTensor (d := d) ξ x)]
  rfl

lemma memTensorLInfOn_inv_isoTensor_pos {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    {μ_s : Euclid3 → ℝ} (hμ_mem : MemScalarLInfOn μ (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂μ, μ_min ≤ μ_s x) :
    MemTensorLInfOn μ (fun x ↦ (isoTensor (d := d) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) := by
  obtain ⟨μ_min, hmin_pos, hae⟩ := hμ_pos
  have hnorm_pos : ∀ᵐ x ∂μ, μ_min ≤ ‖(μ_s x : ℂ)‖ := hae.mono fun x hx ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hmin_pos.le.trans hx)]; exact hx
  have hEll : IsEllipticTensorOn μ (isoTensor (d := d) (fun x ↦ (μ_s x : ℂ))) :=
    (isEllipticTensorOn_isoTensor_iff hd _).mpr ⟨hμ_mem, 0, μ_min, hmin_pos,
      hae.mono fun x hx ↦ by simpa using hx⟩
  exact memTensorLInfOn_inv_of_isEllipticTensorOn hEll

lemma thetaSetOn_neg_inv_isoTensor_pos {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {μ_s : Euclid3 → ℝ} (hμ_mem : MemScalarLInfOn μ (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂μ, μ_min ≤ μ_s x) :
    thetaSetOn μ (fun x ↦ -(isoTensor (d := d) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) =
      Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi := by
  obtain ⟨μ_min, hmin_pos, hae⟩ := hμ_pos
  let ξ_inv : Euclid3 → ℂ := fun x ↦ -((μ_s x : ℂ)⁻¹)
  have hae_eq : (fun x ↦ -(isoTensor (d := d) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) =ᵐ[μ]
      isoTensor (d := d) ξ_inv := hae.mono fun x hx ↦ by
    have hne : (μ_s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmin_pos.trans_le hx).ne'
    dsimp only [ξ_inv]
    rw [isoTensor_inv (d := d) (fun x ↦ (μ_s x : ℂ)) x hne, isoTensor_apply, neg_smul]
  have hmem_inv : MemScalarLInfOn μ ξ_inv := by
    have hmem_ten := memTensorLInfOn_inv_isoTensor_pos hd hμ_mem ⟨μ_min, hmin_pos, hae⟩
    have hmem_neg : MemTensorLInfOn μ (fun x ↦ -(isoTensor (d := d) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) :=
      memTensorLInfOn_neg.mpr hmem_ten
    exact (memTensorLInfOn_isoTensor_iff hd ξ_inv).mp
      ((memTensorLInfOn_congr_ae hae_eq).mp hmem_neg)
  have hreal : ∀ᵐ x ∂μ, (ξ_inv x).im = 0 := ae_of_all _ fun x ↦ by
    simp [ξ_inv, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
  let M : ℝ := max (scalarLInfNormOn μ (fun x ↦ (μ_s x : ℂ))) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hneg : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, (ξ_inv x).re ≤ -c := by
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, ?_⟩
    filter_upwards [hae, ae_norm_le_scalarLInfNormOn hμ_mem] with x hx hle
    have hμ_le : μ_s x ≤ M := by
      have hnorm : ‖(μ_s x : ℂ)‖ = μ_s x := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hmin_pos.le.trans hx)]
      exact (hnorm ▸ hle).trans (le_max_left _ _)
    have hre : (ξ_inv x).re = -(μ_s x)⁻¹ := by
      simp [ξ_inv, ← Complex.ofReal_inv, ← Complex.ofReal_neg]
    rw [hre]
    exact neg_le_neg (inv_anti₀ (hmin_pos.trans_le hx) hμ_le)
  rw [thetaSetOn_congr_ae hae_eq, thetaSetOn_isoTensor hd ξ_inv]
  exact thetaSetScalarOn_real_neg hμ hmem_inv hreal hneg

/-- Complex lossy permittivity $\varepsilon_c(\mathbf{x}) = \varepsilon(\mathbf{x}) + i
\sigma(\mathbf{x}) / \omega$. -/
def lossyPermittivity (ε_r σ : Euclid3 → ℝ) (ω : ℝ) (x : Euclid3) : ℂ :=
  (ε_r x : ℂ) + Complex.I * ((σ x / ω : ℝ) : ℂ)

lemma lossyPermittivity_def (ε_r σ : Euclid3 → ℝ) (ω : ℝ) (x : Euclid3) :
    lossyPermittivity ε_r σ ω x = (ε_r x : ℂ) + Complex.I * ((σ x / ω : ℝ) : ℂ) := rfl

@[simp, grind =] lemma lossyPermittivity_apply (ε_r σ : Euclid3 → ℝ) (ω : ℝ) (x : Euclid3) :
    lossyPermittivity ε_r σ ω x = (ε_r x : ℂ) + Complex.I * ((σ x / ω : ℝ) : ℂ) := rfl

lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hmem : Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  exact (Real.arctan_eq_of_tan_eq (Complex.tan_arg z) hmem).symm

/-- For measurable positive real permittivity $\varepsilon_r$ and conductivity $\sigma$ with
essential bounds $[\varepsilon_-, \varepsilon_+]$ and $[\sigma_-, \sigma_+]$ on $D$ and
frequency $\omega > 0$, the lossy permittivity $\varepsilon_c = \varepsilon_r + i\sigma/\omega$
belongs to $L^\infty(D)$, has positive essential infimum, admits $\arg(\varepsilon_c)$ as a
scalar polar phase, and satisfies $\arg(\varepsilon_c) \in [\varphi_-, \varphi_+] \subset
(0, \pi/2)$ almost everywhere for $\varphi_- = \arctan((\sigma_- / \omega) / \varepsilon_+)$ and
$\varphi_+ = \arctan((\sigma_+ / \omega) / \varepsilon_-)$. -/
lemma lossyPermittivity_properties {D : Set Euclid3} {ε_r σ : Euclid3 → ℝ} {ω : ℝ}
    (hω : 0 < ω) (hε_meas : AEStronglyMeasurable ε_r (volume.restrict D))
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict D))
    {ε_minus ε_plus σ_minus σ_plus : ℝ}
    (hε_pos : 0 < ε_minus) (hε_le : ε_minus ≤ ε_plus)
    (hσ_pos : 0 < σ_minus) (hσ_le : σ_minus ≤ σ_plus)
    (hε_bd : ∀ᵐ x ∂(volume.restrict D), ε_r x ∈ Set.Icc ε_minus ε_plus)
    (hσ_bd : ∀ᵐ x ∂(volume.restrict D), σ x ∈ Set.Icc σ_minus σ_plus) :
    let ε_c := lossyPermittivity ε_r σ ω
    let φ_minus := Real.arctan ((σ_minus / ω) / ε_plus)
    let φ_plus := Real.arctan ((σ_plus / ω) / ε_minus)
    MemScalarLInf D ε_c ∧ 0 < scalarEssInf D ε_c ∧
      IsScalarPolarRep D ε_c (fun x ↦ Complex.arg (ε_c x)) ∧
      0 < φ_minus ∧ φ_minus ≤ φ_plus ∧ φ_plus < Real.pi / 2 ∧
      ∀ᵐ x ∂(volume.restrict D), Complex.arg (ε_c x) ∈ Set.Icc φ_minus φ_plus := by
  intro ε_c φ_minus φ_plus
  have hε_aes : AEStronglyMeasurable (fun x ↦ (ε_r x : ℂ)) (volume.restrict D) :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hε_meas
  have hσ_aes : AEStronglyMeasurable (fun x ↦ Complex.I * ((σ x / ω : ℝ) : ℂ))
      (volume.restrict D) :=
    (continuous_const.mul (Complex.ofRealCLM.continuous.comp
      (continuous_id.div_const ω))).comp_aestronglyMeasurable hσ_meas
  have hmem : MemScalarLInf D ε_c := by
    have hnorm : ∀ᵐ x ∂(volume.restrict D),
        (‖ε_c x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (ε_plus + σ_plus / ω) := by
      filter_upwards [hε_bd, hσ_bd] with x hxε hxσ
      have h1 : ‖ε_c x‖ ≤ ε_plus + σ_plus / ω := by
        calc ‖(ε_r x : ℂ) + Complex.I * ((σ x / ω : ℝ) : ℂ)‖
          _ ≤ ‖(ε_r x : ℂ)‖ + ‖Complex.I * ((σ x / ω : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |ε_r x| + |σ x / ω| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ = ε_r x + σ x / ω := by
              rw [abs_of_nonneg (hε_pos.le.trans hxε.1),
                abs_of_nonneg (div_nonneg (hσ_pos.le.trans hxσ.1) hω.le)]
          _ ≤ ε_plus + σ_plus / ω := add_le_add hxε.2 (div_le_div_of_nonneg_right hxσ.2 hω.le)
      simpa [eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal h1
    exact ⟨hε_aes.add hσ_aes, (essSup_le_of_ae_le _ hnorm).trans_lt ENNReal.ofReal_lt_top⟩
  have hess : 0 < scalarEssInf D ε_c := (scalarEssInfOn_pos_iff (volume.restrict D) ε_c).mpr
    ⟨ε_minus, hε_pos, hε_bd.mono fun x hx ↦ by
      have hre : (ε_c x).re = ε_r x := by simp [ε_c]
      exact hx.1.trans (hre ▸ Complex.re_le_norm (ε_c x))⟩
  have hεp_pos : 0 < ε_plus := hε_pos.trans_le hε_le
  have hφ_pos : 0 < φ_minus := Real.arctan_pos.mpr (div_pos (div_pos hσ_pos hω) hεp_pos)
  have hφ_le : φ_minus ≤ φ_plus := Real.arctan_mono <|
    div_le_div₀ (div_nonneg (hσ_pos.le.trans hσ_le) hω.le)
      (div_le_div_of_nonneg_right hσ_le hω.le) hε_pos hε_le
  have hφ_lt : φ_plus < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hae_arg : ∀ᵐ x ∂(volume.restrict D), Complex.arg (ε_c x) ∈ Set.Icc φ_minus φ_plus := by
    filter_upwards [hε_bd, hσ_bd] with x hxε hxσ
    have hre : (ε_c x).re = ε_r x := by simp [ε_c]
    have him : (ε_c x).im = σ x / ω := by simp [ε_c]
    have hre_pos : 0 < (ε_c x).re := hre ▸ hε_pos.trans_le hxε.1
    rw [arg_eq_arctan_of_re_pos hre_pos, hre, him]
    exact ⟨Real.arctan_mono (div_le_div₀ (div_nonneg (hσ_pos.le.trans hxσ.1) hω.le)
        (div_le_div_of_nonneg_right hxσ.1 hω.le) (hε_pos.trans_le hxε.1) hxε.2),
      Real.arctan_mono (div_le_div₀ (div_nonneg (hσ_pos.le.trans hσ_le) hω.le)
        (div_le_div_of_nonneg_right hxσ.2 hω.le) hε_pos hxε.1)⟩
  exact ⟨hmem, hess, isScalarPolarRepOn_arg _ ε_c, hφ_pos, hφ_le, hφ_lt, hae_arg⟩

private lemma restrict_ne_zero_of_open_nonempty {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) : volume.restrict Ω ≠ 0 := by
  rw [ne_eq, Measure.restrict_eq_zero]; exact (hopen.measure_pos volume hne).ne'

/-- On an open nonempty set $\Omega \subseteq \mathbb{R}^3$, if a scalar field $\varepsilon_c$
has positive essential infimum and polar phase $\varphi_\varepsilon \in [\varphi_{\varepsilon,-},
\varphi_{\varepsilon,+}] \subset (0, \pi/2)$ a.e. and a bounded real scalar field $\mu_s$ is
bounded below by $\mu_{\min} > 0$ a.e., then the open interval $(-\pi/2 - \varphi_{\varepsilon,-},
-\pi/2)$ is contained in the intersection of the $\Theta$-sets of $\varepsilon_c I_3$ and
$-(\mu_s I_3)^{-1}$. -/
theorem isotropicLossy_thetaSet_inter_subset {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) {ε_c : Euclid3 → ℂ} {φ_ε : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus : ℝ} (hess : 0 < scalarEssInf Ω ε_c)
    (hpol : IsScalarPolarRep Ω ε_c φ_ε)
    (hbd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hpos : 0 < φ_ε_minus) (hle : φ_ε_minus ≤ φ_ε_plus) (hlt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x) :
    Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) ⊆
      thetaSet Ω (isoTensor (d := 3) ε_c) ∩
        thetaSet Ω (fun x ↦ -(isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) := by
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  have hlo : φ_ε_minus ∈ Set.Ioc (-3 * Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hhi : φ_ε_plus ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsub_ε := thetaSetScalarOn_case1 hess hpol hbd hlo hhi
  have heq_μ := thetaSetOn_neg_inv_isoTensor_pos hvol (d := 3) (by norm_num) hμ_mem hμ_pos
  intro θ ⟨hθ₁, hθ₂⟩
  refine ⟨?_, ?_⟩
  · rw [thetaSet_def, thetaSetOn_isoTensor (d := 3) (by norm_num)]
    exact hsub_ε ⟨hθ₁, by linarith⟩
  · rw [thetaSet_def, heq_μ]
    exact Or.inl ⟨by linarith, hθ₂⟩

/-- On a bounded open nonempty domain $\Omega \subseteq \mathbb{R}^3$ with frequency
$\omega > 0$, bounded scalar permittivity $\varepsilon_c$ satisfying positive essential infimum
and phase bounds $\varphi_\varepsilon \in [\varphi_{\varepsilon,-}, \varphi_{\varepsilon,+}]
\subset (0, \pi/2)$ a.e., and uniformly positive bounded permeability $\mu_s$, the isotropic
tensors $\varepsilon = \varepsilon_c I_3$ and $-\mu^{-1} = -(\mu_s I_3)^{-1}$ are simultaneously
elliptic; both the Dirichlet and Neumann sesquilinear forms are coercive in every direction
$\theta \in (-\pi/2 - \varphi_{\varepsilon,-}, -\pi/2)$ and are Hadamard well-posed. -/
theorem isotropicLossy_dirichlet_neumann_coercive {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {ω : ℝ} (hω : 0 < ω)
    {ε_c : Euclid3 → ℂ} {φ_ε : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus : ℝ}
    (hε_mem : MemScalarLInf Ω ε_c) (hε_ess : 0 < scalarEssInf Ω ε_c)
    (hε_pol : IsScalarPolarRep Ω ε_c φ_ε)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x) :
    let ε := isoTensor (d := 3) ε_c
    let μ := isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ))
    let hεT : MemTensorLInf Ω ε :=
      (memTensorLInfOn_isoTensor_iff (d := 3) (by norm_num) ε_c).mpr hε_mem
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_inv_isoTensor_pos (d := 3) (by norm_num) hμ_mem hμ_pos
    Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) ⊆
        thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∧
      IsEllipticTensor Ω ε ∧ IsEllipticTensor Ω μ ∧
      IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹) ∧
      (∀ θ ∈ Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2),
        (∃ C > 0, IsSesqCoerciveDir θ C (dirichletForm hbdd ω ε μ hεT hμinvT)) ∧
        (∃ C > 0, IsSesqCoerciveDir θ C (neumannForm Ω ω ε μ hεT hμinvT))) ∧
      IsHadamardWellPosed (dirichletForm hbdd ω ε μ hεT hμinvT) ∧
      IsHadamardWellPosed (neumannForm Ω ω ε μ hεT hμinvT) := by
  intro ε μ hεT hμinvT
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  have hsub := isotropicLossy_thetaSet_inter_subset hopen hne hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos
  have hε_ell : IsEllipticTensor Ω ε :=
    (isEllipticTensorOn_isoTensor_iff (d := 3) (by norm_num) ε_c).mpr
      (ellipticScalarOn_of_phase_bounds hε_mem hε_ess hε_pol hε_bd (by linarith))
  obtain ⟨μ_min, hmin_pos, hae_μ⟩ := hμ_pos
  have hμ_ell : IsEllipticTensor Ω μ :=
    (isEllipticTensorOn_isoTensor_iff (d := 3) (by norm_num) _).mpr
      ⟨hμ_mem, 0, μ_min, hmin_pos, hae_μ.mono fun x hx ↦ by simpa using hx⟩
  have hθ_mid : -Real.pi / 2 - φ_ε_minus / 2 ∈
      Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hsim : IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹) :=
    ⟨hε_ell, isEllipticTensorOn_neg_inv hvol (by norm_num) hμ_ell, _, hsub hθ_mid⟩
  refine ⟨hsub, hε_ell, hμ_ell, hsim, fun θ hθ ↦ ?_,
    isHadamardWellPosed_dirichletForm hopen hne hbdd hω.ne' hε_ell hμ_ell hsim,
    isHadamardWellPosed_neumannForm hopen hne hω.ne' hε_ell hμ_ell hsim⟩
  obtain ⟨_, _, _, _, hcd⟩ := isSesqCoerciveDir_dirichletForm hopen hne hbdd hω.ne'
    hε_ell hμ_ell (hsub hθ)
  obtain ⟨_, _, _, _, hcn⟩ := isSesqCoerciveDir_neumannForm hopen hne hω.ne'
    hε_ell hμ_ell (hsub hθ)
  exact ⟨⟨_, hcd.1, hcd⟩, ⟨_, hcn.1, hcn⟩⟩

private lemma cos_neg_of_mem_Ioo_pi_div_two_three_pi_div_two {y : ℝ}
    (h1 : Real.pi / 2 < y) (h2 : y < 3 * Real.pi / 2) : Real.cos y < 0 := by
  have hc := Real.cos_pos_of_mem_Ioo (show y - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    from ⟨by linarith, by linarith⟩)
  rw [Real.cos_sub_pi] at hc; linarith

private lemma cos_neg_of_mem_Ioo_neg_pi_neg_pi_div_two {y : ℝ}
    (h1 : -Real.pi < y) (h2 : y < -Real.pi / 2) : Real.cos y < 0 := by
  have hc := Real.cos_pos_of_mem_Ioo (show y + Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    from ⟨by linarith, by linarith [Real.pi_pos]⟩)
  rw [Real.cos_add_pi] at hc; linarith

/-- Under the scalar lossy-medium phase and positivity hypotheses on an open nonempty domain
$\Omega$, if $\varphi_{\varepsilon,-}$ is the essential infimum of $\varphi_\varepsilon$ (every
sublevel $\{x \in \Omega \mid \varphi_\varepsilon(x) < \varphi_{\varepsilon,-} + \delta\}$ for
$\delta > 0$ has positive measure), then the $\Theta$-set intersection for $\varepsilon_c I_3$
and $-(\mu_s I_3)^{-1}$ equals $(-\pi/2 - \varphi_{\varepsilon,-}, -\pi/2)$. -/
theorem isotropicLossy_thetaSet_inter_eq {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) {ε_c : Euclid3 → ℂ} {φ_ε : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus : ℝ}
    (hε_mem : MemScalarLInf Ω ε_c) (hε_ess : 0 < scalarEssInf Ω ε_c)
    (hε_pol : IsScalarPolarRep Ω ε_c φ_ε)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x)
    (hmin : ∀ δ > 0, volume.restrict Ω {x | φ_ε x < φ_ε_minus + δ} ≠ 0) :
    thetaSet Ω (isoTensor (d := 3) ε_c) ∩
        thetaSet Ω (fun x ↦ -(isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) =
      Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) := by
  refine subset_antisymm ?_ (isotropicLossy_thetaSet_inter_subset hopen hne hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos)
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  have : NeZero (volume.restrict Ω) := ⟨hvol⟩
  have heq_μ := thetaSetOn_neg_inv_isoTensor_pos hvol (d := 3) (by norm_num) hμ_mem hμ_pos
  intro θ ⟨hθ_ε, hθ_μ⟩
  rw [thetaSet_def, heq_μ] at hθ_μ
  rw [thetaSet_def, thetaSetOn_isoTensor (d := 3) (by norm_num), mem_thetaSetScalarOn_iff] at hθ_ε
  obtain ⟨c, hcw⟩ := hθ_ε.2
  obtain ⟨hc_pos, hae_c⟩ := (isEllipticScalarWithOn_iff_polar hε_pol θ c).mp hcw
  rcases hθ_μ with ⟨hθ_ge, hθ_lt⟩ | ⟨hθ_gt, hθ_le⟩
  · by_contra hnot
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle_θ | hge_θ
    · rcases eq_or_lt_of_le hle_θ with rfl | hlt_θ
      · let M : ℝ := scalarLInfNorm Ω ε_c + 1
        have hM_pos : 0 < M := by linarith [scalarLInfNormOn_nonneg (volume.restrict Ω) ε_c]
        let δ : ℝ := min (Real.pi / 4) (c / (2 * M))
        have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hc_pos (by positivity))
        have hex : ∃ x, φ_ε x < φ_ε_minus + δ ∧ φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus ∧
            ‖ε_c x‖ ≤ scalarLInfNorm Ω ε_c ∧
            c ≤ ‖ε_c x‖ * Real.cos ((-Real.pi / 2 - φ_ε_minus) + φ_ε x) := by
          by_contra hno; push Not at hno
          refine hmin δ hδ_pos (measure_mono_null ?_ (ae_iff.mp (hε_bd.and
            ((ae_norm_le_scalarLInfNormOn hε_mem).and hae_c))))
          intro x hx hgood; exact not_le.mpr (hno x hx hgood.1 hgood.2.1) hgood.2.2
        obtain ⟨x, hxδ, hxb, hxM, hxc⟩ := hex
        let t : ℝ := φ_ε x - φ_ε_minus
        have ht_nn : 0 ≤ t := sub_nonneg.mpr hxb.1
        have ht_lt : t < δ := by linarith
        have hcos_eq : Real.cos ((-Real.pi / 2 - φ_ε_minus) + φ_ε x) = Real.sin t := by
          rw [show (-Real.pi / 2 - φ_ε_minus) + φ_ε x = t - Real.pi / 2 by dsimp [t]; ring,
            Real.cos_sub_pi_div_two]
        have hsin_le : Real.sin t ≤ c / (2 * M) :=
          (Real.sin_le ht_nn).trans (ht_lt.le.trans (min_le_right _ _))
        have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_nn
          (ht_lt.le.trans ((min_le_left _ _).trans (by linarith [Real.pi_pos])))
        have hbd1 : ‖ε_c x‖ * Real.sin t ≤ M * (c / (2 * M)) :=
          mul_le_mul (hxM.trans (by linarith)) hsin_le hsin_nn hM_pos.le
        rw [hcos_eq] at hxc
        have : M * (c / (2 * M)) = c / 2 := by field_simp [hM_pos.ne']
        linarith
      · let δ : ℝ := (-Real.pi / 2 - φ_ε_minus - θ) / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        have hex : ∃ x, φ_ε x < φ_ε_minus + δ ∧ φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus ∧
            c ≤ ‖ε_c x‖ * Real.cos (θ + φ_ε x) := by
          by_contra hno; push Not at hno
          refine hmin δ hδ_pos (measure_mono_null ?_ (ae_iff.mp (hε_bd.and hae_c)))
          intro x hx hgood; exact not_le.mpr (hno x hx hgood.1) hgood.2
        obtain ⟨x, hxδ, hxb, hxc⟩ := hex
        have hcos_neg := cos_neg_of_mem_Ioo_neg_pi_neg_pi_div_two (y := θ + φ_ε x)
          (by linarith [hθ_ge, hxb.1, hφ_pos]) (by dsimp [δ] at hxδ; linarith [hxδ])
        have hle0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (ε_c x)) hcos_neg.le
        linarith
    · exact absurd hθ_lt (not_lt.mpr hge_θ)
  · obtain ⟨x, hx_bd, hx_c⟩ := (hε_bd.and hae_c).exists
    have hcos_neg := cos_neg_of_mem_Ioo_pi_div_two_three_pi_div_two (y := θ + φ_ε x)
      (by linarith [hθ_gt, hx_bd.1, hφ_pos]) (by linarith [hθ_le, hx_bd.2, hφ_lt])
    have hle0 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (ε_c x)) hcos_neg.le
    linarith

/-- Specialization of `isotropicLossy_thetaSet_inter_eq` when the polar phase
$\varphi_\varepsilon$ is continuous on the open set $\Omega$ and attains its lower bound
$\varphi_{\varepsilon,-}$ at a point $x_0 \in \Omega$, yielding exact equality of the
$\Theta$-set intersection with $(-\pi/2 - \varphi_{\varepsilon,-}, -\pi/2)$. -/
theorem isotropicLossy_thetaSet_inter_eq_of_continuousOn {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) {ε_c : Euclid3 → ℂ} {φ_ε : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus : ℝ}
    (hε_mem : MemScalarLInf Ω ε_c) (hε_ess : 0 < scalarEssInf Ω ε_c)
    (hε_pol : IsScalarPolarRep Ω ε_c φ_ε) (hcont : ContinuousOn φ_ε Ω)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x)
    (hx_min : ∃ x₀ ∈ Ω, φ_ε x₀ = φ_ε_minus) :
    thetaSet Ω (isoTensor (d := 3) ε_c) ∩
        thetaSet Ω (fun x ↦ -(isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) =
      Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx_min
  refine isotropicLossy_thetaSet_inter_eq hopen hne hε_mem hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos fun δ hδ ↦ ?_
  have hmem : Ω ∩ {x | φ_ε x < φ_ε x₀ + δ} ∈ 𝓝 x₀ := Filter.inter_mem (hopen.mem_nhds hx₀)
    ((hcont.continuousAt (hopen.mem_nhds hx₀)).preimage_mem_nhds (Iio_mem_nhds (by linarith)))
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
  have hpos : 0 < volume.restrict Ω (Metric.ball x₀ r) := by
    rw [Measure.restrict_apply measurableSet_ball,
      Set.inter_eq_left.mpr (hsub.trans Set.inter_subset_left)]
    exact Metric.measure_ball_pos volume x₀ hr
  exact ne_of_gt (hpos.trans_le (measure_mono (hsub.trans Set.inter_subset_right)))

/-- Inclusion characterization for the Robin $\Theta$-set intersection on an open nonempty set
$\Omega$: under the bulk phase bounds on $\varepsilon_c$ and positivity of $\mu_s$ together with
positive boundary essential infimum and polar phase bounds $\varphi_\alpha \in [\varphi_{\alpha,-},
\varphi_{\alpha,+}]$, the interval $(-\pi/2 - \min(\varphi_{\varepsilon,-}, \varphi_{\alpha,-}),
-\pi/2 - \max(0, \varphi_{\alpha,+} - \pi))$ lies in $\Theta_\varepsilon \cap
\Theta_{-\mu^{-1}} \cap \Theta_\alpha$. -/
theorem isotropicLossy_robin_thetaSet_inter_subset {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    {ε_c α_s : Euclid3 → ℂ} {φ_ε φ_α : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus φ_α_minus φ_α_plus : ℝ}
    (hε_ess : 0 < scalarEssInf Ω ε_c) (hε_pol : IsScalarPolarRep Ω ε_c φ_ε)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x)
    (hα_ess : 0 < scalarEssInfOn (G.boundaryMeasure.restrict (frontier Ω)) α_s)
    (hα_pol : IsScalarPolarRepOn (G.boundaryMeasure.restrict (frontier Ω)) α_s φ_α)
    (hα_bd : ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
      φ_α x ∈ Set.Icc φ_α_minus φ_α_plus) :
    Set.Ioo (-Real.pi / 2 - min φ_ε_minus φ_α_minus)
        (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi)) ⊆
      thetaSet Ω (isoTensor (d := 3) ε_c) ∩
        thetaSet Ω (fun x ↦ -(isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) ∩
        thetaSetOn (G.boundaryMeasure.restrict (frontier Ω)) (isoTensor (d := 2) α_s) := by
  have hsub_εμ := isotropicLossy_thetaSet_inter_subset hopen hne hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos
  intro θ ⟨hθ₁, hθ₂⟩
  have hθ_εμ : θ ∈ Set.Ioo (-Real.pi / 2 - φ_ε_minus) (-Real.pi / 2) :=
    ⟨by linarith [min_le_left φ_ε_minus φ_α_minus],
      by linarith [le_max_left 0 (φ_α_plus - Real.pi)]⟩
  refine ⟨hsub_εμ hθ_εμ, ?_⟩
  rw [thetaSetOn_isoTensor (d := 2) (by norm_num), mem_thetaSetScalarOn_iff]
  refine ⟨⟨by linarith [hθ_εμ.1, hφ_lt, hφ_le], by linarith [hθ_εμ.2, Real.pi_pos]⟩, ?_⟩
  refine isEllipticScalarDirOn_of_phase_bounds hα_ess hα_pol hα_bd (Set.mem_iUnion.mpr ⟨0, ?_⟩)
  push_cast
  exact ⟨by linarith [min_le_right φ_ε_minus φ_α_minus],
    by linarith [le_max_right 0 (φ_α_plus - Real.pi)]⟩

/-- On a bounded open nonempty Gauss--Green domain $\Omega$ with frequency $\omega > 0$, under
the isotropic lossy bulk hypotheses on $\varepsilon_c, \mu_s$ and bounded boundary impedance
$\alpha_s$ with positive essential infimum and phase $\varphi_\alpha \in [\varphi_{\alpha,-},
\varphi_{\alpha,+}]$ satisfying $0 < \varphi_{\alpha,-}$, $\varphi_{\alpha,+} < \pi +
\varphi_{\varepsilon,-}$, and $\varphi_{\alpha,+} - \varphi_{\alpha,-} < \pi$, the triple
$\Theta$-set intersection contains the nonempty open interval $(-\pi/2 -
\min(\varphi_{\varepsilon,-}, \varphi_{\alpha,-}), -\pi/2 - \max(0, \varphi_{\alpha,+} - \pi))$,
the Robin sesquilinear form is coercive in every direction of that interval, and the Robin
problem is Hadamard well-posed. -/
theorem isotropicLossy_robin_coercive {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω G) {ω : ℝ} (hω : 0 < ω)
    {ε_c α_s : Euclid3 → ℂ} {φ_ε φ_α : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus φ_α_minus φ_α_plus : ℝ}
    (hε_mem : MemScalarLInf Ω ε_c) (hε_ess : 0 < scalarEssInf Ω ε_c)
    (hε_pol : IsScalarPolarRep Ω ε_c φ_ε)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x)
    (hα_mem : MemScalarLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α_s)
    (hα_ess : 0 < scalarEssInfOn (G.boundaryMeasure.restrict (frontier Ω)) α_s)
    (hα_pol : IsScalarPolarRepOn (G.boundaryMeasure.restrict (frontier Ω)) α_s φ_α)
    (hα_bd : ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
      φ_α x ∈ Set.Icc φ_α_minus φ_α_plus)
    (hφα_pos : 0 < φ_α_minus)
    (hφα_lt : φ_α_plus < Real.pi + φ_ε_minus) (hφα_diff : φ_α_plus - φ_α_minus < Real.pi) :
    let σ := G.boundaryMeasure.restrict (frontier Ω)
    let ε := isoTensor (d := 3) ε_c
    let μ := isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ))
    let α := isoTensor (d := 2) α_s
    let hεT : MemTensorLInf Ω ε :=
      (memTensorLInfOn_isoTensor_iff (d := 3) (by norm_num) ε_c).mpr hε_mem
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_inv_isoTensor_pos (d := 3) (by norm_num) hμ_mem hμ_pos
    let hαT : MemTensorLInfOn σ α :=
      (memTensorLInfOn_isoTensor_iff (d := 2) (by norm_num) α_s).mpr hα_mem
    Set.Ioo (-Real.pi / 2 - min φ_ε_minus φ_α_minus)
        (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi)) ⊆
        thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∩ thetaSetOn σ α ∧
      (thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∩ thetaSetOn σ α).Nonempty ∧
      (∀ θ ∈ Set.Ioo (-Real.pi / 2 - min φ_ε_minus φ_α_minus)
          (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi)),
        ∃ C > 0, IsSesqCoerciveDir (V := HPlusCurlSpace hbdd hGG) θ C
          (robinForm hbdd hGG ω ε μ α hεT hμinvT hαT)) ∧
      IsHadamardWellPosed (V := HPlusCurlSpace hbdd hGG)
        (robinForm hbdd hGG ω ε μ α hεT hμinvT hαT) := by
  intro σ ε μ α hεT hμinvT hαT
  have hsub := isotropicLossy_robin_thetaSet_inter_subset hopen hne hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos hα_ess hα_pol hα_bd
  have hlo_lt_hi : -Real.pi / 2 - min φ_ε_minus φ_α_minus <
      -Real.pi / 2 - max 0 (φ_α_plus - Real.pi) := by
    have h1 : max 0 (φ_α_plus - Real.pi) < φ_ε_minus := max_lt hφ_pos (by linarith)
    have h2 : max 0 (φ_α_plus - Real.pi) < φ_α_minus := max_lt hφα_pos (by linarith)
    linarith [lt_min h1 h2]
  let θ₀ : ℝ := ((-Real.pi / 2 - min φ_ε_minus φ_α_minus) +
    (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi))) / 2
  have hθ₀ : θ₀ ∈ Set.Ioo (-Real.pi / 2 - min φ_ε_minus φ_α_minus)
      (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi)) := by
    dsimp [θ₀]; constructor <;> linarith
  have hne_inter : (thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∩ thetaSetOn σ α).Nonempty :=
    ⟨θ₀, hsub hθ₀⟩
  have hε_ell : IsEllipticTensor Ω ε :=
    (isEllipticTensorOn_isoTensor_iff (d := 3) (by norm_num) ε_c).mpr
      (ellipticScalarOn_of_phase_bounds hε_mem hε_ess hε_pol hε_bd (by linarith))
  obtain ⟨μ_min, hmin_pos, hae_μ⟩ := hμ_pos
  have hμ_ell : IsEllipticTensor Ω μ :=
    (isEllipticTensorOn_isoTensor_iff (d := 3) (by norm_num) _).mpr
      ⟨hμ_mem, 0, μ_min, hmin_pos, hae_μ.mono fun x hx ↦ by simpa using hx⟩
  have hα_ell : IsEllipticTensorOn σ α :=
    (isEllipticTensorOn_isoTensor_iff (d := 2) (by norm_num) α_s).mpr
      (ellipticScalarOn_of_phase_bounds hα_mem hα_ess hα_pol hα_bd hφα_diff)
  refine ⟨hsub, hne_inter, fun θ hθ ↦ ?_,
    isHadamardWellPosed_robinForm hopen hne hbdd hGG hω.ne' hε_ell hμ_ell hα_ell hne_inter⟩
  obtain ⟨_, _, _, _, _, _, hcr⟩ := isSesqCoerciveDir_robinForm hopen hne hbdd hGG hω.ne'
    hε_ell hμ_ell hα_ell (hsub hθ)
  exact ⟨_, hcr.1, hcr⟩

/-- Sharp equality for the Robin $\Theta$-set intersection under the bulk and boundary phase
bounds of `isotropicLossy_robin_coercive` together with essential-infimum and essential-supremum
attainment conditions on $\varphi_\varepsilon$ and $\varphi_\alpha$: the triple intersection
$\Theta_\varepsilon \cap \Theta_{-\mu^{-1}} \cap \Theta_\alpha$ equals
$(-\pi/2 - \min(\varphi_{\varepsilon,-}, \varphi_{\alpha,-}), -\pi/2 - \max(0,
\varphi_{\alpha,+} - \pi))$. -/
theorem isotropicLossy_robin_thetaSet_inter_eq {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    {ε_c α_s : Euclid3 → ℂ} {φ_ε φ_α : Euclid3 → ℝ} {μ_s : Euclid3 → ℝ}
    {φ_ε_minus φ_ε_plus φ_α_minus φ_α_plus : ℝ}
    (hε_mem : MemScalarLInf Ω ε_c) (hε_ess : 0 < scalarEssInf Ω ε_c)
    (hε_pol : IsScalarPolarRep Ω ε_c φ_ε)
    (hε_bd : ∀ᵐ x ∂(volume.restrict Ω), φ_ε x ∈ Set.Icc φ_ε_minus φ_ε_plus)
    (hφ_pos : 0 < φ_ε_minus) (hφ_le : φ_ε_minus ≤ φ_ε_plus) (hφ_lt : φ_ε_plus < Real.pi / 2)
    (hμ_mem : MemScalarLInf Ω (fun x ↦ (μ_s x : ℂ)))
    (hμ_pos : ∃ μ_min : ℝ, 0 < μ_min ∧ ∀ᵐ x ∂(volume.restrict Ω), μ_min ≤ μ_s x)
    (hα_mem : MemScalarLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α_s)
    (hα_ess : 0 < scalarEssInfOn (G.boundaryMeasure.restrict (frontier Ω)) α_s)
    (hα_pol : IsScalarPolarRepOn (G.boundaryMeasure.restrict (frontier Ω)) α_s φ_α)
    (hα_bd : ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
      φ_α x ∈ Set.Icc φ_α_minus φ_α_plus)
    (hφα_pos : 0 < φ_α_minus) (hφα_le : φ_α_minus ≤ φ_α_plus)
    (hφα_lt : φ_α_plus < Real.pi + φ_ε_minus) (hφα_diff : φ_α_plus - φ_α_minus < Real.pi)
    (hmin_ε : ∀ δ > 0, volume.restrict Ω {x | φ_ε x < φ_ε_minus + δ} ≠ 0)
    (hmin_α : ∀ δ > 0, G.boundaryMeasure.restrict (frontier Ω) {x | φ_α x < φ_α_minus + δ} ≠ 0)
    (hmax_α : ∀ δ > 0, G.boundaryMeasure.restrict (frontier Ω) {x | φ_α_plus - δ < φ_α x} ≠ 0) :
    thetaSet Ω (isoTensor (d := 3) ε_c) ∩
        thetaSet Ω (fun x ↦ -(isoTensor (d := 3) (fun x ↦ (μ_s x : ℂ)) x)⁻¹) ∩
        thetaSetOn (G.boundaryMeasure.restrict (frontier Ω)) (isoTensor (d := 2) α_s) =
      Set.Ioo (-Real.pi / 2 - min φ_ε_minus φ_α_minus)
        (-Real.pi / 2 - max 0 (φ_α_plus - Real.pi)) := by
  refine subset_antisymm ?_ (isotropicLossy_robin_thetaSet_inter_subset hopen hne hε_ess
    hε_pol hε_bd hφ_pos hφ_le hφ_lt hμ_mem hμ_pos hα_ess hα_pol hα_bd)
  have h_εμ := isotropicLossy_thetaSet_inter_eq hopen hne hε_mem hε_ess hε_pol hε_bd
    hφ_pos hφ_le hφ_lt hμ_mem hμ_pos hmin_ε
  intro θ ⟨hθ_εμ, hθ_α⟩
  rw [h_εμ] at hθ_εμ
  rw [thetaSetOn_isoTensor (d := 2) (by norm_num), mem_thetaSetScalarOn_iff] at hθ_α
  by_contra hnot
  have hmem_uni : θ ∈ ⋃ n : ℤ,
      Set.Ioo (2 * (n : ℝ) * Real.pi - Real.pi / 2 - φ_α_minus)
        (2 * (n : ℝ) * Real.pi + Real.pi / 2 - φ_α_plus) := by
    by_contra hnout
    exact not_isEllipticScalarDirOn_of_ess_phase_bounds hα_mem hα_pol hα_bd hφα_diff
      hmin_α hmax_α hnout hθ_α.2
  obtain ⟨_, ⟨n, rfl⟩, hn1, hn2⟩ := hmem_uni
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    nlinarith [Real.pi_pos, hθ_εμ.1, hφα_pos, hφα_le, hφ_lt, hφ_le]
  · push_cast at hn1 hn2
    have hlo : -Real.pi / 2 - min φ_ε_minus φ_α_minus < θ := by
      rcases le_total φ_ε_minus φ_α_minus with h | h
      · rw [min_eq_left h]; exact hθ_εμ.1
      · rw [min_eq_right h]; linarith
    have hhi : θ < -Real.pi / 2 - max 0 (φ_α_plus - Real.pi) := by
      rcases le_total 0 (φ_α_plus - Real.pi) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [hθ_εμ.2]
    exact hnot ⟨hlo, hhi⟩
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos, hθ_εμ.2, hφα_le, hφα_lt, hφ_lt, hφ_le]

private lemma isEllipticityDirectionWith_const_polar {μ : Measure Euclid3} {d : ℕ} (hd : 0 < d)
    {r φ θ : ℝ} (hr : 0 < r) (hcos : 0 < Real.cos (θ + φ)) :
    IsEllipticityDirectionWithOn μ
      (isoTensor (d := d) (fun _ ↦ (r : ℂ) * Complex.exp (Complex.I * φ)))
      θ (r * Real.cos (θ + φ)) := by
  refine (isEllipticityDirectionWithOn_isoTensor_iff hd _ _ _).mpr ⟨mul_pos hr hcos, ?_⟩
  refine ae_of_all _ fun _ ↦ ?_
  have heq : Complex.re (Complex.exp (Complex.I * θ) * ((r : ℂ) * Complex.exp (Complex.I * φ))) =
      r * Real.cos (θ + φ) := by
    have h1 : Complex.exp (Complex.I * θ) * ((r : ℂ) * Complex.exp (Complex.I * φ)) =
        (r : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_comm (Complex.exp (Complex.I * θ)), mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
      congr 2; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  exact le_of_eq heq.symm

/-- For constant isotropic lossy coefficients
$\varepsilon_c = r_\varepsilon e^{i\varphi_\varepsilon}$ with $r_\varepsilon > 0$,
$\varphi_\varepsilon \in (0, \pi/2)$ and constant real permeability $\mu_{\mathrm{const}} > 0$ on a
bounded open nonempty domain $\Omega$ with $\omega > 0$, every direction
$\theta \in (-\pi/2 - \varphi_\varepsilon, -\pi/2)$ yields a positive explicit coercivity constant
$\min(-\mu_{\mathrm{const}}^{-1}\cos\theta,
\omega^2 r_\varepsilon \cos(\theta + \varphi_\varepsilon))$ for both the Dirichlet and Neumann
sesquilinear forms. -/
theorem isotropicLossy_const_dirichlet_neumann_coercive {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {ω μ_const r_ε φ_ε : ℝ}
    (hω : 0 < ω) (hμ_pos : 0 < μ_const) (hr_ε : 0 < r_ε)
    (hφ_ε : φ_ε ∈ Set.Ioo 0 (Real.pi / 2))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi / 2 - φ_ε) (-Real.pi / 2)) :
    let ε_c : ℂ := (r_ε : ℂ) * Complex.exp (Complex.I * φ_ε)
    let ε : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ := isoTensor (d := 3) (fun _ ↦ ε_c)
    let μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ := isoTensor (d := 3) (fun _ ↦ (μ_const : ℂ))
    let hεT : MemTensorLInf Ω ε := memTensorLInfOn_const _ _
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((μ_const : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹
    let C_coe := min (-(μ_const⁻¹) * Real.cos θ) (ω ^ 2 * r_ε * Real.cos (θ + φ_ε))
    0 < C_coe ∧
      IsSesqCoerciveDir θ C_coe (dirichletForm hbdd ω ε μ hεT hμinvT) ∧
      IsSesqCoerciveDir θ C_coe (neumannForm Ω ω ε μ hεT hμinvT) := by
  intro ε_c ε μ hεT hμinvT C_coe
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  have hμT : MemTensorLInf Ω μ := memTensorLInfOn_const _ _
  have hcos_θ : Real.cos θ < 0 :=
    cos_neg_of_mem_Ioo_neg_pi_neg_pi_div_two (by linarith [hθ.1, hφ_ε.2]) hθ.2
  have hcos_ε : 0 < Real.cos (θ + φ_ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, hφ_ε.2, Real.pi_pos]⟩
  have hε_dir : IsEllipticityDirectionWith Ω ε θ (r_ε * Real.cos (θ + φ_ε)) :=
    isEllipticityDirectionWith_const_polar (d := 3) (by norm_num) hr_ε hcos_ε
  have hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) (μ_const * (-Real.cos θ)) := by
    refine (isEllipticityDirectionWithOn_isoTensor_iff (d := 3) (by norm_num) _ _ _).mpr
      ⟨mul_pos hμ_pos (neg_pos.mpr hcos_θ), ae_of_all _ fun _ ↦ ?_⟩
    have hre : Complex.re (Complex.exp (Complex.I * ((Real.pi - θ : ℝ) : ℂ)) * (μ_const : ℂ)) =
        μ_const * (-Real.cos θ) := by
      rw [mul_comm _ (μ_const : ℂ), mul_comm Complex.I _, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_pi_sub]
      ring
    exact le_of_eq hre.symm
  have hnorm_μ : tensorLInfNorm Ω μ = μ_const := by
    dsimp only [μ, isoTensor_def]
    rw [tensorLInfNorm_def, tensorLInfNormOn_const hvol,
      norm_smul_one_complex (by norm_num), Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
  have hC_eq : C_coe =
      min (μ_const * (-Real.cos θ) * (tensorLInfNorm Ω μ) ^ (-2 : ℤ))
        (ω ^ 2 * (r_ε * Real.cos (θ + φ_ε))) := by
    rw [hnorm_μ]
    dsimp only [C_coe]
    congr 1
    · rw [zpow_neg, zpow_two]; field_simp [hμ_pos.ne']
    · ring
  have hd := isSesqCoerciveDir_dirichletForm_of_ellipticityDirectionWith hopen hne hbdd ω
    hω.ne' hεT hμT hμinvT hε_dir hμ_dir
  have hn := isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith hopen hne ω
    hω.ne' hεT hμT hμinvT hε_dir hμ_dir
  rw [← hC_eq] at hd hn
  exact ⟨hd.1, hd, hn⟩

/-- For constant isotropic lossy bulk coefficients and constant isotropic boundary impedance
$\alpha_c = r_\alpha e^{i\varphi_\alpha}$ ($r_\alpha > 0$) on a bounded open nonempty
Gauss--Green domain $\Omega$ with $\omega > 0$, every direction $\theta \in (-\pi/2 -
\min(\varphi_\varepsilon, \varphi_\alpha), -\pi/2 - \max(0, \varphi_\alpha - \pi))$ yields a
positive explicit coercivity constant $\min(-\mu_{\mathrm{const}}^{-1}\cos\theta, \omega^2
r_\varepsilon \cos(\theta + \varphi_\varepsilon), r_\alpha \cos(\theta + \varphi_\alpha))$
for the Robin sesquilinear form. -/
theorem isotropicLossy_const_robin_coercive {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hGG : IsGaussGreenBoundaryDomain Ω G) {ω μ_const r_ε φ_ε r_α φ_α : ℝ}
    (hω : 0 < ω) (hμ_pos : 0 < μ_const) (hr_ε : 0 < r_ε) (hr_α : 0 < r_α)
    (hφ_ε : φ_ε ∈ Set.Ioo 0 (Real.pi / 2))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi / 2 - min φ_ε φ_α)
      (-Real.pi / 2 - max 0 (φ_α - Real.pi))) :
    let ε_c : ℂ := (r_ε : ℂ) * Complex.exp (Complex.I * φ_ε)
    let α_c : ℂ := (r_α : ℂ) * Complex.exp (Complex.I * φ_α)
    let ε : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ := isoTensor (d := 3) (fun _ ↦ ε_c)
    let μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ := isoTensor (d := 3) (fun _ ↦ (μ_const : ℂ))
    let α : Euclid3 → Matrix (Fin 2) (Fin 2) ℂ := isoTensor (d := 2) (fun _ ↦ α_c)
    let hεT : MemTensorLInf Ω ε := memTensorLInfOn_const _ _
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((μ_const : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹
    let hαT : MemTensorLInfOn (G.boundaryMeasure.restrict (frontier Ω)) α :=
      memTensorLInfOn_const _ _
    let C_coe := min (-(μ_const⁻¹) * Real.cos θ)
      (min (ω ^ 2 * r_ε * Real.cos (θ + φ_ε)) (r_α * Real.cos (θ + φ_α)))
    0 < C_coe ∧
      IsSesqCoerciveDir (V := HPlusCurlSpace hbdd hGG) θ C_coe
        (robinForm hbdd hGG ω ε μ α hεT hμinvT hαT) := by
  intro ε_c α_c ε μ α hεT hμinvT hαT C_coe
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  have hμT : MemTensorLInf Ω μ := memTensorLInfOn_const _ _
  have hθ_lo_ε : -Real.pi / 2 - φ_ε < θ := by linarith [hθ.1, min_le_left φ_ε φ_α]
  have hθ_hi_ε : θ < -Real.pi / 2 := by linarith [hθ.2, le_max_left 0 (φ_α - Real.pi)]
  have hcos_θ : Real.cos θ < 0 :=
    cos_neg_of_mem_Ioo_neg_pi_neg_pi_div_two (by linarith [hφ_ε.2]) hθ_hi_ε
  have hcos_ε : 0 < Real.cos (θ + φ_ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hφ_ε.2, Real.pi_pos]⟩
  have hcos_α : 0 < Real.cos (θ + φ_α) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, min_le_right φ_ε φ_α],
      by linarith [hθ.2, le_max_right 0 (φ_α - Real.pi)]⟩
  have hε_dir : IsEllipticityDirectionWith Ω ε θ (r_ε * Real.cos (θ + φ_ε)) :=
    isEllipticityDirectionWith_const_polar (d := 3) (by norm_num) hr_ε hcos_ε
  have hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) (μ_const * (-Real.cos θ)) := by
    refine (isEllipticityDirectionWithOn_isoTensor_iff (d := 3) (by norm_num) _ _ _).mpr
      ⟨mul_pos hμ_pos (neg_pos.mpr hcos_θ), ae_of_all _ fun _ ↦ ?_⟩
    have hre : Complex.re (Complex.exp (Complex.I * ((Real.pi - θ : ℝ) : ℂ)) * (μ_const : ℂ)) =
        μ_const * (-Real.cos θ) := by
      rw [mul_comm _ (μ_const : ℂ), mul_comm Complex.I _, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_pi_sub]
      ring
    exact le_of_eq hre.symm
  have hα_dir : IsEllipticityDirectionWithOn (G.boundaryMeasure.restrict (frontier Ω))
      α θ (r_α * Real.cos (θ + φ_α)) :=
    isEllipticityDirectionWith_const_polar (d := 2) (by norm_num) hr_α hcos_α
  have hnorm_μ : tensorLInfNorm Ω μ = μ_const := by
    dsimp only [μ, isoTensor_def]
    rw [tensorLInfNorm_def, tensorLInfNormOn_const hvol,
      norm_smul_one_complex (by norm_num), Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
  have hC_eq : C_coe = min (μ_const * (-Real.cos θ) * (tensorLInfNorm Ω μ) ^ (-2 : ℤ))
      (min (ω ^ 2 * (r_ε * Real.cos (θ + φ_ε))) (r_α * Real.cos (θ + φ_α))) := by
    rw [hnorm_μ]
    dsimp only [C_coe]
    congr 1
    · rw [zpow_neg, zpow_two]; field_simp [hμ_pos.ne']
    · congr 1; ring
  have hcr := isSesqCoerciveDir_robinForm_of_ellipticityDirectionWith hopen hne hbdd hGG ω
    hω.ne' hεT hμT hμinvT hαT hε_dir hμ_dir hα_dir
  rw [← hC_eq] at hcr
  exact ⟨hcr.1, hcr⟩

end IsotropicLossyMedia

end Papers.arxiv_2407_09834

end
