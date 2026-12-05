module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates

/-!
# Cylindrical Bargmann–Fock Spaces, Theta Reproducing Kernel, and Weyl Translations

Formalization of the cylindrical Bargmann–Fock spaces on `ℂ / ℤ` from `arXiv:2412.21094v2`:
1. Strip `cylinderStrip`, measure `cylinderGaussianMeasure`, and shift invariance.
2. Quasi-periodicity `IsCylinderQuasiPeriodic` and `cylinderGaussianMeasure`-a.e. rigidity.
3. Hilbert space `CylinderFockSpace α ν` (`0 < α`), scalar `RKHS`, and pointwise bound.
4. Orthogonal modes `cylinderFockMode`, `HilbertBasis` `cylinderFockBasis`,
   theta and periodization kernel formulas, and kernel norm bounds.
5. Weighted supremum space `MemCylinderFockInf` and `montel_cylinderFockInf`.
6. Unitary Weyl translations `cylinderWeylShift`, `cylinderWeyl`, and `nuZeroEquiv`.

## Main declarations

- `cylinderStrip`, `cylinderGaussianMeasure`, `lintegral_cylinderStrip_shift`,
  `integral_cylinderStrip_shift`, `IsCylinderQuasiPeriodic`,
  `norm_mul_exp_add_int_of_isCylinderQuasiPeriodic`, `eq_of_ae_eq_cylinderGaussianMeasure`
- `cylinderFockSubmodule`, `CylinderFockSpace`, `CylinderFockSpace.ofEntire`,
  `cylinderFockPointwiseConst`, `CylinderFockSpace.norm_apply_le`
- `cylinderFockMode`, `norm_cylinderFockMode_sq`, `cylinderFockBasis`, `cylinderFockKernel`,
  `cylinderFockNormKernel`, `cylinderFockKernel_apply`, `cylinderFockKernel_eq_periodization`,
  `norm_cylinderFockKernel`
- `cylinderFockInfNorm`, `MemCylinderFockInf`, `cylinderFockInfNorm_eq_sSup_univ`,
  `MemCylinderFockInf.of_cylinderFockSpace`, `montel_cylinderFockInf`, `cylinderWeylRaw`,
  `cylinderWeylShift`, `cylinderWeyl`, `nuZeroEquiv`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
quasi-periodicity Eq. (1.1) (`L111`), fundamental strip (`L195`, `L203`),
orthogonal basis (`L415`–`L445`), norm equality (`L447`–`L481`),
and Weyl translations (`L732`–`L752`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### 1. Fundamental Vertical Strip and Cylindrical Gaussian Measure -/

/-- Fundamental vertical strip `[0, 1) × ℝ` representing `ℂ / ℤ`. -/
@[expose] def cylinderStrip : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < 1}
theorem cylinderStrip_def : cylinderStrip = {z : ℂ | 0 ≤ z.re ∧ z.re < 1} := rfl
@[simp, grind =] theorem mem_cylinderStrip_iff {z : ℂ} :
    z ∈ cylinderStrip ↔ 0 ≤ z.re ∧ z.re < 1 := Iff.rfl
@[measurability] theorem measurableSet_cylinderStrip : MeasurableSet cylinderStrip :=
  (continuous_re.measurable (measurableSet_Ico (a := (0 : ℝ)) (b := 1))).congr
    (by ext z; simp [cylinderStrip])
/-- `Complex.cylinderStrip` is a fundamental domain for `ℤ ∙ (1 : ℂ)` under planar `volume`. -/
theorem isAddFundamentalDomain_cylinderStrip :
    IsAddFundamentalDomain (AddSubgroup.zmultiples (1 : ℂ)) cylinderStrip volume := by
  refine IsAddFundamentalDomain.mk' measurableSet_cylinderStrip.nullMeasurableSet fun z ↦ ?_
  refine ⟨⟨(-⌊z.re⌋) • (1 : ℂ), AddSubgroup.zsmul_mem_zmultiples _ _⟩, ?_, ?_⟩
  · change 0 ≤ ((-⌊z.re⌋) • (1 : ℂ) + z).re ∧ ((-⌊z.re⌋) • (1 : ℂ) + z).re < 1
    simp only [zsmul_one, intCast_re, add_re, neg_re, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩
  · rintro ⟨g, hg⟩ hgz; obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    have hre : 0 ≤ (m : ℝ) + z.re ∧ (m : ℝ) + z.re < 1 := by simpa [zsmul_one] using hgz
    have hfl : ⌊z.re⌋ = -m := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have hm : m = -⌊z.re⌋ := by omega
    ext1; simp [hm]
private lemma vadd_cylinderStrip_eq_image (w : ℂ) :
    (fun z : ℂ ↦ z + w) '' cylinderStrip = (w +ᵥ cylinderStrip) := by
  ext z; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm]
private lemma periodic_one_zmultiples {β : Type*} {f : ℂ → β} (hf : ∀ z : ℂ, f (z + 1) = f z)
    (g : AddSubgroup.zmultiples (1 : ℂ)) (z : ℂ) : f (g +ᵥ z) = f z := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
  have hgen : ∀ (n : ℤ) (w : ℂ), f (w + n) = f w := fun n ↦ by
    induction n using Int.induction_on with
    | zero => intro w; simp
    | succ n ih => intro w; rw [Int.cast_add, Int.cast_one, ← add_assoc, hf, ih]
    | pred n ih =>
      intro w; rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
      have hstep := hf (w + (-n : ℤ) - 1); rw [sub_add_cancel] at hstep; rw [← hstep, ih]
  change f ((g : ℂ) + z) = f z; rw [← hk, zsmul_one, add_comm]; exact hgen k z
private lemma lintegral_cylinderStrip_vadd {f : ℂ → ℝ≥0∞} (hf : ∀ z : ℂ, f (z + 1) = f z)
    (w : ℂ) : (∫⁻ z in w +ᵥ cylinderStrip, f z) = ∫⁻ z in cylinderStrip, f z :=
  (isAddFundamentalDomain_cylinderStrip.vadd_of_comm w).setLIntegral_eq
    isAddFundamentalDomain_cylinderStrip f (periodic_one_zmultiples hf)
/-- Lower integral invariance on `cylinderStrip` under complex shifts for `1`-periodic maps. -/
theorem lintegral_cylinderStrip_add_right {f : ℂ → ℝ≥0∞} (hf : ∀ z : ℂ, f (z + 1) = f z)
    (w : ℂ) : (∫⁻ z in cylinderStrip, f (z + w)) = ∫⁻ z in cylinderStrip, f z := by
  have hmp := measurePreserving_add_right (volume : Measure ℂ) w
  have hemb := (Homeomorph.addRight w).measurableEmbedding
  nth_rw 1 [← preimage_image_eq cylinderStrip (add_left_injective w)]
  rw [hmp.setLIntegral_comp_preimage_emb hemb f ((fun z : ℂ ↦ z + w) '' cylinderStrip),
    vadd_cylinderStrip_eq_image]
  exact lintegral_cylinderStrip_vadd hf w
/-- Lower integral invariance under integer horizontal shifts of `cylinderStrip`. -/
theorem lintegral_cylinderStrip_shift {f : ℂ → ℝ≥0∞} (hf : ∀ z : ℂ, f (z + 1) = f z) (k : ℤ) :
    (∫⁻ z in (fun z : ℂ ↦ z + (k : ℂ)) '' cylinderStrip, f z) = ∫⁻ z in cylinderStrip, f z := by
  rw [vadd_cylinderStrip_eq_image]; exact lintegral_cylinderStrip_vadd hf k
/-- `IntegrableOn` invariance on `cylinderStrip` under complex shifts for `1`-periodic maps. -/
theorem integrableOn_cylinderStrip_add_right_iff {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : ∀ z : ℂ, f (z + 1) = f z) (w : ℂ) :
    IntegrableOn (fun z : ℂ ↦ f (z + w)) cylinderStrip volume ↔
      IntegrableOn f cylinderStrip volume := by
  have hemb := (Homeomorph.addRight w).measurableEmbedding
  have h1 : IntegrableOn (fun z : ℂ ↦ f (z + w)) cylinderStrip volume ↔
      IntegrableOn f ((fun z : ℂ ↦ z + w) '' cylinderStrip) volume := by
    have hmp := (measurePreserving_add_right (volume : Measure ℂ) w).integrableOn_comp_preimage
      hemb (f := f) (s := (fun z : ℂ ↦ z + w) '' cylinderStrip)
    rwa [preimage_image_eq cylinderStrip (add_left_injective w)] at hmp
  rw [h1, vadd_cylinderStrip_eq_image]
  exact (isAddFundamentalDomain_cylinderStrip.vadd_of_comm w).integrableOn_iff
    isAddFundamentalDomain_cylinderStrip (periodic_one_zmultiples hf)
private lemma integral_cylinderStrip_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ∀ z : ℂ, f (z + 1) = f z) (w : ℂ) :
    (∫ z in w +ᵥ cylinderStrip, f z) = ∫ z in cylinderStrip, f z :=
  (isAddFundamentalDomain_cylinderStrip.vadd_of_comm w).setIntegral_eq
    isAddFundamentalDomain_cylinderStrip (periodic_one_zmultiples hf)
/-- Bochner integral invariance on `cylinderStrip` under complex shifts for `1`-periodic maps. -/
theorem integral_cylinderStrip_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ∀ z : ℂ, f (z + 1) = f z) (w : ℂ) :
    (∫ z in cylinderStrip, f (z + w)) = ∫ z in cylinderStrip, f z := by
  have hmp := measurePreserving_add_right (volume : Measure ℂ) w
  have hemb := (Homeomorph.addRight w).measurableEmbedding
  rw [← hmp.setIntegral_image_emb hemb f cylinderStrip, vadd_cylinderStrip_eq_image]
  exact integral_cylinderStrip_vadd hf w
/-- Bochner integral invariance under integer horizontal shifts of `cylinderStrip`. -/
theorem integral_cylinderStrip_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ∀ z : ℂ, f (z + 1) = f z) (k : ℤ) :
    (∫ z in (fun z : ℂ ↦ z + (k : ℂ)) '' cylinderStrip, f z) = ∫ z in cylinderStrip, f z := by
  rw [vadd_cylinderStrip_eq_image]; exact integral_cylinderStrip_vadd hf k
/-- Cylindrical Gaussian Borel measure `dμ_{α, cyl}(z) = exp(-α |z|²) dA(z)` on `cylinderStrip`. -/
@[expose] def cylinderGaussianMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict cylinderStrip).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (-α * ‖z‖ ^ 2)))
theorem cylinderGaussianMeasure_def (α : ℝ) :
    cylinderGaussianMeasure α = (volume.restrict cylinderStrip).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp (-α * ‖z‖ ^ 2))) := rfl
private lemma measurable_cylinderGaussianDensity (α : ℝ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-α * ‖z‖ ^ 2))) := by fun_prop
/-- Integrability against `cylinderGaussianMeasure α` via `IntegrableOn` on `cylinderStrip`. -/
theorem integrable_cylinderGaussianMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) {f : ℂ → E} :
    Integrable f (cylinderGaussianMeasure α) ↔
      IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • f z) cylinderStrip volume := by
  rw [cylinderGaussianMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_cylinderGaussianDensity α) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, IntegrableOn]
/-- Bochner integral against `cylinderGaussianMeasure α` as a strip integral. -/
theorem integral_cylinderGaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : ℂ → E) :
    (∫ z, f z ∂cylinderGaussianMeasure α) =
      ∫ z in cylinderStrip, Real.exp (-α * ‖z‖ ^ 2) • f z := by
  rw [cylinderGaussianMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_cylinderGaussianDensity α) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
private lemma integrableOn_cylinderStrip_iff_prod {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) :
    IntegrableOn f cylinderStrip volume ↔
      Integrable (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' cylinderStrip = Ico (0 : ℝ) 1 ×ˢ univ := by
    ext p; simp [cylinderStrip, Ico]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage he,
    hpre, IntegrableOn, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  exact integrable_congr (ae_of_all _ fun p ↦ by
    change f (Complex.measurableEquivRealProd.symm p) = f ((p.1 : ℂ) + (p.2 : ℂ) * I)
    congr 1; apply Complex.ext <;> simp)
private lemma integral_cylinderStrip_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    (∫ z in cylinderStrip, f z) =
      ∫ p : ℝ × ℝ, f ((p.1 : ℂ) + (p.2 : ℂ) * I)
        ∂((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' cylinderStrip = Ico (0 : ℝ) 1 ×ˢ univ := by
    ext p; simp [cylinderStrip, Ico]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb he f cylinderStrip,
    hpre, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only; congr 1; apply Complex.ext <;> simp

/-! ### 2. Cylinder Quasi-Periodicity and A.E. Uniqueness -/

/-- Horizontal Weyl quasi-periodicity of parameters `(α, ν)` for functions `ℂ → ℂ`. -/
@[expose] def IsCylinderQuasiPeriodic (α ν : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ (z : ℂ) (k : ℤ), F (z + k) =
    Complex.exp (2 * Real.pi * Complex.I * k * ν + (α / 2 : ℂ) * (k : ℂ) ^ 2 +
      (α : ℂ) * z * k) * F z
theorem isCylinderQuasiPeriodic_def (α ν : ℝ) (F : ℂ → ℂ) :
    IsCylinderQuasiPeriodic α ν F = (∀ (z : ℂ) (k : ℤ), F (z + k) =
      Complex.exp (2 * Real.pi * Complex.I * k * ν + (α / 2 : ℂ) * (k : ℂ) ^ 2 +
        (α : ℂ) * z * k) * F z) := rfl
@[simp, grind =] theorem isCylinderQuasiPeriodic_iff {α ν : ℝ} {F : ℂ → ℂ} :
    IsCylinderQuasiPeriodic α ν F ↔ ∀ (z : ℂ) (k : ℤ), F (z + k) =
      Complex.exp (2 * Real.pi * Complex.I * k * ν + (α / 2 : ℂ) * (k : ℂ) ^ 2 +
        (α : ℂ) * z * k) * F z := Iff.rfl
theorem isCylinderQuasiPeriodic_zero (α ν : ℝ) : IsCylinderQuasiPeriodic α ν 0 := fun _ _ ↦ by simp
theorem IsCylinderQuasiPeriodic.add {α ν : ℝ} {F G : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (hG : IsCylinderQuasiPeriodic α ν G) :
    IsCylinderQuasiPeriodic α ν (F + G) := fun z k ↦ by
  simp only [Pi.add_apply, hF z k, hG z k, mul_add]
theorem IsCylinderQuasiPeriodic.neg {α ν : ℝ} {F : ℂ → ℂ} (hF : IsCylinderQuasiPeriodic α ν F) :
    IsCylinderQuasiPeriodic α ν (-F) := fun z k ↦ by simp only [Pi.neg_apply, hF z k, mul_neg]
theorem IsCylinderQuasiPeriodic.sub {α ν : ℝ} {F G : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (hG : IsCylinderQuasiPeriodic α ν G) :
    IsCylinderQuasiPeriodic α ν (F - G) := fun z k ↦ by
  simp only [Pi.sub_apply, hF z k, hG z k, mul_sub]
theorem IsCylinderQuasiPeriodic.const_smul {α ν : ℝ} {F : ℂ → ℂ} (c : ℂ)
    (hF : IsCylinderQuasiPeriodic α ν F) : IsCylinderQuasiPeriodic α ν (c • F) := fun z k ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hF z k]; ring
/-- Pointwise limits preserve `IsCylinderQuasiPeriodic`. -/
theorem isCylinderQuasiPeriodic_of_tendsto {α ν : ℝ} {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ n, IsCylinderQuasiPeriodic α ν (F n))
    (hlim : ∀ z : ℂ, Tendsto (fun n ↦ F n z) atTop (𝓝 (G z))) :
    IsCylinderQuasiPeriodic α ν G := fun z k ↦
  tendsto_nhds_unique (hlim (z + k)) (((hlim z).const_mul _).congr fun n ↦ (hF n z k).symm)
/-- Gaussian-weighted modulus invariance under integer horizontal shifts. -/
theorem norm_mul_exp_add_int_of_isCylinderQuasiPeriodic {α ν : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (z : ℂ) (k : ℤ) :
    ‖F (z + k)‖ * Real.exp (-(α / 2) * ‖z + k‖ ^ 2) =
      ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  rw [hF z k, norm_mul, Complex.norm_exp, mul_right_comm, ← Real.exp_add, mul_comm _ ‖F z‖]
  congr 2
  have hre : (2 * (π : ℂ) * I * (k : ℂ) * ν + (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * k).re =
      (α / 2) * (k : ℝ) ^ 2 + α * z.re * k := by
    rw [show (k : ℂ) ^ 2 = ((k : ℝ) ^ 2 : ℝ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
  rw [hre, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, add_zero]; ring
/-- Two continuous `(α, ν)`-quasi-periodic functions agreeing `cylinderGaussianMeasure α`-a.e.
agree everywhere on `ℂ`. -/
theorem eq_of_ae_eq_cylinderGaussianMeasure {α ν : ℝ} {F G : ℂ → ℂ}
    (hFc : Continuous F) (hGc : Continuous G)
    (hFq : IsCylinderQuasiPeriodic α ν F) (hGq : IsCylinderQuasiPeriodic α ν G)
    (hae : F =ᵐ[cylinderGaussianMeasure α] G) : F = G := by
  let U : Set ℂ := Complex.re ⁻¹' Ioo 0 1
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hU_sub : U ⊆ cylinderStrip := fun z hz ↦ ⟨hz.1.le, hz.2⟩
  let S : Set ℂ := U ∩ {z | F z ≠ G z}
  have hS_open : IsOpen S := hU_open.inter (isOpen_ne_fun hFc hGc)
  have hS_sub : S ⊆ cylinderStrip := inter_subset_left.trans hU_sub
  have hS_null : cylinderGaussianMeasure α S = 0 :=
    measure_mono_null (fun z hz ↦ hz.2) (ae_iff.mp hae)
  rw [cylinderGaussianMeasure_def, withDensity_apply _ hS_open.measurableSet,
    Measure.restrict_restrict hS_open.measurableSet, inter_eq_left.mpr hS_sub] at hS_null
  have hS_ae := (lintegral_eq_zero_iff' (μ := volume.restrict S)
    (measurable_cylinderGaussianDensity α).aemeasurable).mp hS_null
  have hS_vol : volume S = 0 := by
    have hru : volume.restrict S = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hfalse : ∀ᵐ z ∂volume.restrict S, False := by
        filter_upwards [hS_ae] with z hz
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hz
        exact absurd hz (not_le_of_gt (Real.exp_pos _))
      simpa using ae_iff.mpr hfalse
    exact Measure.restrict_eq_zero.mp hru
  have hU_eq : ∀ z ∈ U, F z = G z := fun z hz ↦ by
    by_contra hne; have h0 : z ∈ S := ⟨hz, hne⟩
    rw [hS_open.eq_empty_of_measure_zero hS_vol] at h0; exact h0
  have hstrip_eq : ∀ z ∈ cylinderStrip, F z = G z := fun z hz ↦ by
    rcases lt_or_eq_of_le hz.1 with hpos | hzero
    · exact hU_eq z ⟨hpos, hz.2⟩
    · let seq : ℕ → ℂ := fun n ↦ z + ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
      have hseq_lim : Tendsto seq atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa [seq] using
          tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
      exact tendsto_nhds_unique (hFc.continuousAt.tendsto.comp hseq_lim)
        ((hGc.continuousAt.tendsto.comp hseq_lim).congr fun n ↦ (hU_eq (seq n)
          ⟨by have hn : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
              simpa only [seq, Complex.add_re, Complex.ofReal_re, ← hzero, zero_add] using hn,
           by have hn : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
              simpa only [seq, Complex.add_re, Complex.ofReal_re,
                ← hzero, zero_add] using hn⟩).symm)
  ext z; let k : ℤ := ⌊z.re⌋; let z₀ : ℂ := z - (k : ℂ)
  rw [show z = z₀ + k by simp [z₀], hFq z₀ k, hGq z₀ k, hstrip_eq z₀
    ⟨by simp only [z₀, k, Complex.sub_re, Complex.intCast_re]; linarith [Int.floor_le z.re],
     by simp only [z₀, k, Complex.sub_re, Complex.intCast_re]
        linarith [Int.lt_floor_add_one z.re]⟩]

/-! ### 3. Cylindrical Bargmann–Fock Hilbert Space `CylinderFockSpace` -/

/-- Closed complex linear submodule of `Lp ℂ 2 (cylinderGaussianMeasure α)` of classes having an
entire `(α, ν)`-quasi-periodic representative. -/
@[expose] def cylinderFockSubmodule (α ν : ℝ) :
    Submodule ℂ (Lp ℂ 2 (cylinderGaussianMeasure α)) where
  carrier := {u : Lp ℂ 2 (cylinderGaussianMeasure α) | ∃ F : ℂ → ℂ,
    Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧ u =ᵐ[cylinderGaussianMeasure α] F}
  zero_mem' := ⟨0, differentiable_const 0, isCylinderQuasiPeriodic_zero α ν,
    by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨F, hFd, hFq, hu⟩ ⟨G, hGd, hGq, hv⟩ ↦
    ⟨F + G, hFd.add hGd, hFq.add hGq, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨F, hFd, hFq, hu⟩ ↦
    ⟨c • F, hFd.const_smul c, hFq.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩
theorem cylinderFockSubmodule_def (α ν : ℝ) :
    (cylinderFockSubmodule α ν : Set (Lp ℂ 2 (cylinderGaussianMeasure α))) =
      {u : Lp ℂ 2 (cylinderGaussianMeasure α) | ∃ F : ℂ → ℂ,
        Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧ u =ᵐ[cylinderGaussianMeasure α] F} :=
  rfl
@[simp, grind =] theorem mem_cylinderFockSubmodule_iff {α ν : ℝ}
    {u : Lp ℂ 2 (cylinderGaussianMeasure α)} :
    u ∈ cylinderFockSubmodule α ν ↔
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧
        u =ᵐ[cylinderGaussianMeasure α] F := Iff.rfl
/-- The cylindrical Bargmann–Fock Hilbert space `F_{2,ν}^α(ℂ / ℤ)`. -/
@[expose] def CylinderFockSpace (α ν : ℝ) : Type := ↥(cylinderFockSubmodule α ν)
/-- Explicit uniform pointwise growth constant `√((12 / π) * exp α)` for `CylinderFockSpace α ν`. -/
@[expose] def cylinderFockPointwiseConst (α : ℝ) : ℝ := Real.sqrt ((12 / π) * Real.exp α)
theorem cylinderFockPointwiseConst_pos (α : ℝ) : 0 < cylinderFockPointwiseConst α :=
  Real.sqrt_pos.mpr (by positivity)
private lemma norm_mul_exp_le_of_memLp_cylinderGaussianMeasure {α ν : ℝ} (hα : 0 < α)
    {u : Lp ℂ 2 (cylinderGaussianMeasure α)} {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFq : IsCylinderQuasiPeriodic α ν F) (hu : u =ᵐ[cylinderGaussianMeasure α] F) (z : ℂ) :
    ‖F z‖ ≤ cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2) * ‖u‖ := by
  have hFc : Continuous F := hFd.continuous
  let U : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let h : ℂ → ℂ := fun η ↦
    F (η + z) * Complex.exp (-(α : ℂ) * conj z * η) * Complex.exp (-((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  have hh_diff : Differentiable ℂ h := by fun_prop
  let H : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-α * ‖w‖ ^ 2)) * ‖F w‖ₑ ^ (2 : ℝ)
  have hH_per : ∀ w : ℂ, H (w + 1) = H w := fun w ↦ by
    have hform : ∀ x : ℂ, ENNReal.ofReal ((‖F x‖ * Real.exp (-(α / 2) * ‖x‖ ^ 2)) ^ 2) = H x :=
      fun x ↦ by
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (-(α / 2) * ‖x‖ ^ 2) = -α * ‖x‖ ^ 2 by ring,
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ← ENNReal.rpow_two, mul_comm]
    have hsq := congrArg (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2))
      (norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hFq w 1)
    simpa only [Int.cast_one, hform] using hsq
  let S : ℤ → Set ℂ := fun k ↦ (fun w : ℂ ↦ w + (k : ℂ)) '' cylinderStrip
  let k₀ : ℤ := ⌊z.re - 1⌋
  have hsub : ball z 1 ⊆ S k₀ ∪ S (k₀ + 1) ∪ S (k₀ + 2) := fun w hw ↦ by
    have hw1 := (Complex.abs_re_le_norm (w - z)).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hw)
    rw [Complex.sub_re, abs_lt] at hw1
    have hfl_low : k₀ ≤ ⌊w.re⌋ := Int.floor_mono (by linarith)
    have hfl_up : ⌊w.re⌋ ≤ k₀ + 2 := Int.le_of_lt_add_one (by
      exact_mod_cast (by push_cast [k₀]; linarith [Int.floor_le w.re,
        Int.lt_floor_add_one (z.re - 1)] : (⌊w.re⌋ : ℝ) < (k₀ + 2 + 1 : ℤ)))
    have hmem : w ∈ S ⌊w.re⌋ := ⟨w - (⌊w.re⌋ : ℂ),
      ⟨by simp only [sub_re, intCast_re]; linarith [Int.floor_le w.re],
       by simp only [sub_re, intCast_re]; linarith [Int.lt_floor_add_one w.re]⟩, by ring⟩
    rcases (show ⌊w.re⌋ = k₀ ∨ ⌊w.re⌋ = k₀ + 1 ∨ ⌊w.re⌋ = k₀ + 2 by omega) with h0 | h1 | h2
    · exact Or.inl (Or.inl (h0 ▸ hmem))
    · exact Or.inl (Or.inr (h1 ▸ hmem))
    · exact Or.inr (h2 ▸ hmem)
  have hunion : ∀ A B : Set ℂ,
      ∫⁻ w in A ∪ B, H w ≤ (∫⁻ w in A, H w) + ∫⁻ w in B, H w := fun A B ↦ by
    rw [← lintegral_add_measure]
    exact lintegral_mono' (Measure.restrict_union_le _ _) fun _ ↦ le_rfl
  have hstrip : ∫⁻ w in cylinderStrip, H w =
      ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂cylinderGaussianMeasure α := by
    rw [cylinderGaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_cylinderGaussianDensity α).aemeasurable
      (hFc.eNorm.measurable.pow_const _).aemeasurable]; rfl
  have hbd : ∫⁻ w in ball z 1, H w ≤ 3 * ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂cylinderGaussianMeasure α :=
    (lintegral_mono_set hsub).trans <| (hunion _ _).trans <|
      (add_le_add (hunion _ _) le_rfl).trans_eq <| by
        simp_rw [S, lintegral_cylinderStrip_shift hH_per, hstrip]; ring
  have hpt : ∀ η ∈ ball (0 : ℂ) 1,
      ‖h η‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (Real.exp α) * H (η + z) := fun η hη ↦ by
    have hη_sq : ‖η‖ ^ 2 ≤ 1 := by
      have hη1 : ‖η‖ < 1 := by simpa [mem_ball_zero_iff] using hη
      nlinarith [norm_nonneg η]
    have hid : 2 * (-(α : ℂ) * conj z * η).re - α * ‖z‖ ^ 2 =
        α * ‖η‖ ^ 2 + (-α * ‖η + z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
    have hnorm : ‖h η‖ ^ 2 ≤ Real.exp α * (Real.exp (-α * ‖η + z‖ ^ 2) * ‖F (η + z)‖ ^ 2) := by
      dsimp only [h]; rw [mul_assoc, norm_mul, Complex.norm_mul, Complex.norm_exp, Complex.norm_exp,
        mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * (-(α : ℂ) * conj z * η).re) *
            Real.exp (2 * (-((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)).re) =
          Real.exp (α * ‖η‖ ^ 2) * Real.exp (-α * ‖η + z‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        simp only [Complex.ofReal_re, Complex.neg_re]; linarith [hid]
      calc ‖F (η + z)‖ ^ 2 * _ = (Real.exp (α * ‖η‖ ^ 2) * Real.exp (-α * ‖η + z‖ ^ 2)) *
            ‖F (η + z)‖ ^ 2 := by rw [hexp, mul_comm]
        _ ≤ _ := by rw [← mul_assoc]; gcongr; nlinarith
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
  have hshift : ∫⁻ η in ball (0 : ℂ) 1, H (η + z) = ∫⁻ w in ball z 1, H w := by
    have he := (Homeomorph.addRight z).measurableEmbedding
    rw [← (measurePreserving_add_right (volume : Measure ℂ) z).setLIntegral_comp_preimage_emb he H]
    congr 1; ext w; simp [add_comm]
  have hle : eLpNorm h 2 (volume.restrict (U : Set ℂ)) ≤
      ENNReal.ofReal (3 * Real.exp α) ^ (1 / (2 : ℝ)) *
        eLpNorm u 2 (cylinderGaussianMeasure α) := by
    have hlint : ∫⁻ η in ball (0 : ℂ) 1, ‖h η‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (3 * Real.exp α) * ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂cylinderGaussianMeasure α :=
      calc _ ≤ ENNReal.ofReal (Real.exp α) * ∫⁻ w in ball z 1, H w := by
            rw [← hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_ball hpt
        _ ≤ ENNReal.ofReal (Real.exp α) *
              (3 * ∫⁻ w, ‖F w‖ₑ ^ (2 : ℝ) ∂cylinderGaussianMeasure α) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    rw [eLpNorm_congr_ae hu, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh_diff.continuous.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
        ENNReal.ofNat_ne_top hFc.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]; rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hlint (by positivity)
  have hh_mem : MemLp h 2 (volume.restrict (U : Set ℂ)) :=
    hle.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top u))
  have hball : closedBall (0 : ℂ) (1 / 2) ⊆ (U : Set ℂ) := fun η hη ↦ by
    have hη' : ‖η‖ ≤ 1 / 2 := by simpa only [mem_closedBall_zero_iff] using hη
    change η ∈ ball 0 1; rw [mem_ball_zero_iff]; linarith
  have hlp := TauCeti.HolomorphicFunctions.norm_le_Lp_norm hh_diff.differentiableOn
    hh_mem.coeFn_toLp (by norm_num : (0 : ℝ) < 1 / 2) hball
  have hvol : (volume.real (ball (0 : ℂ) (1 / 2)))⁻¹ *
      ((volume (ball (0 : ℂ) (1 / 2))) ^ (1 / 2 : ℝ)).toReal = Real.sqrt (4 / π) := by
    have hvb : volume (ball (0 : ℂ) (1 / 2)) = ENNReal.ofReal (π / 4) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [Measure.real_def, hvb, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, ← sq_eq_sq₀ (by positivity)
      (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  have hnorm_h : ‖hh_mem.toLp h‖ ≤ Real.sqrt (3 * Real.exp α) * ‖u‖ := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top u)) hle
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      ← Real.sqrt_eq_rpow, ← Lp.norm_def, ← Lp.norm_toLp (f := h) (hf := hh_mem)] at htr
  have hh0 : ‖h 0‖ = ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
    simp only [h, zero_add, mul_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_re]; ring_nf
  rw [hvol, hh0] at hlp
  have hmul : ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ cylinderFockPointwiseConst α * ‖u‖ :=
    hlp.trans ((mul_le_mul_of_nonneg_left hnorm_h (by positivity)).trans_eq (by
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity), cylinderFockPointwiseConst]; congr 2; ring))
  calc ‖F z‖ = (‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) * Real.exp (α / 2 * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le).trans_eq (by ring)
/-- For `α > 0`, `cylinderFockSubmodule α ν` is closed in `Lp ℂ 2 (cylinderGaussianMeasure α)`. -/
theorem isClosed_cylinderFockSubmodule (α ν : ℝ) [hα : Fact (0 < α)] :
    IsClosed (cylinderFockSubmodule α ν : Set (Lp ℂ 2 (cylinderGaussianMeasure α))) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose F hFd hFq hvu using hv
  have huc : ∀ K : Set ℂ, IsCompact K → UniformCauchySeqOn F atTop K := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    let M : ℝ := cylinderFockPointwiseConst α * Real.exp (α / 2 * max R 1 ^ 2)
    have hM : 0 < M := mul_pos (cylinderFockPointwiseConst_pos α) (Real.exp_pos _)
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / M) (div_pos hε hM)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hzr : ‖z‖ ^ 2 ≤ max R 1 ^ 2 := by
      have hzR : ‖z‖ ≤ max R 1 := (mem_ball_zero_iff.mp (hR hz)).le.trans (le_max_left R 1)
      exact sq_le_sq.mpr (by
        rw [abs_norm, abs_of_nonneg (le_trans zero_le_one (le_max_right R 1))]; exact hzR)
    have hpt := norm_mul_exp_le_of_memLp_cylinderGaussianMeasure hα.out
      ((hFd m).sub (hFd n)) ((hFq m).sub (hFq n))
      ((Lp.coeFn_sub (v m) (v n)).trans ((hvu m).sub (hvu n))) z
    have hmn : ‖F m z - F n z‖ ≤ M * dist (v m) (v n) := by
      rw [dist_eq_norm]
      exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hα.out])) (cylinderFockPointwiseConst_pos α).le)
        (norm_nonneg _))
    rw [dist_eq_norm]
    exact hmn.trans_lt
      ((mul_lt_mul_of_pos_left (hN m hm n hn) hM).trans_eq (mul_div_cancel₀ ε hM.ne'))
  let G : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ F n z)
  have hloc : TendstoLocallyUniformlyOn F G atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK
    exact (huc K hK).tendstoUniformlyOn_of_tendsto fun z hz ↦
      ((huc {z} isCompact_singleton).cauchySeq (mem_singleton z)).tendsto_limUnder
  refine ⟨G, differentiableOn_univ.mp (hloc.differentiableOn
    (Eventually.of_forall fun n ↦ (hFd n).differentiableOn) isOpen_univ),
    isCylinderQuasiPeriodic_of_tendsto hFq fun z ↦ hloc.tendsto_at (mem_univ z), ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hns_lim, ae_all_iff.2 hvu] with z hz hzu
  exact tendsto_nhds_unique hz (((hloc.tendsto_at (mem_univ z)).comp hns.tendsto_atTop).congr
    fun n ↦ (hzu (ns n)).symm)

namespace CylinderFockSpace

/-- Normed additive commutative group structure on `CylinderFockSpace α ν`. -/
instance instNormedAddCommGroup (α ν : ℝ) :
    NormedAddCommGroup (CylinderFockSpace α ν) :=
  inferInstanceAs (NormedAddCommGroup ↥(cylinderFockSubmodule α ν))
/-- Complex inner product space structure on `CylinderFockSpace α ν`. -/
instance instInnerProductSpace (α ν : ℝ) :
    InnerProductSpace ℂ (CylinderFockSpace α ν) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(cylinderFockSubmodule α ν))
/-- Completeness of `CylinderFockSpace α ν`. -/
instance instCompleteSpace (α ν : ℝ) [Fact (0 < α)] : CompleteSpace (CylinderFockSpace α ν) :=
  (isClosed_cylinderFockSubmodule α ν).completeSpace_coe
/-- Embedding of `CylinderFockSpace α ν` into `Lp ℂ 2 (cylinderGaussianMeasure α)`. -/
@[expose] def toLp {α ν : ℝ} (F : CylinderFockSpace α ν) :
    Lp ℂ 2 (cylinderGaussianMeasure α) := (F : ↥(cylinderFockSubmodule α ν)).1
/-- Injectivity of `CylinderFockSpace.toLp`. -/
theorem toLp_injective {α ν : ℝ} :
    Function.Injective (toLp (α := α) (ν := ν)) := fun _ _ h ↦ Subtype.ext h
@[simp] theorem toLp_zero {α ν : ℝ} : toLp (0 : CylinderFockSpace α ν) = 0 := rfl
@[simp] theorem toLp_neg {α ν : ℝ} (F : CylinderFockSpace α ν) :
    toLp (-F) = -toLp F := rfl
@[simp] theorem norm_toLp {α ν : ℝ} (F : CylinderFockSpace α ν) :
    ‖toLp F‖ = ‖F‖ := rfl
@[simp] theorem toLp_add {α ν : ℝ} (F G : CylinderFockSpace α ν) :
    toLp (F + G) = toLp F + toLp G := rfl
@[simp] theorem toLp_sub {α ν : ℝ} (F G : CylinderFockSpace α ν) :
    toLp (F - G) = toLp F - toLp G := rfl
@[simp] theorem toLp_smul {α ν : ℝ} (c : ℂ) (F : CylinderFockSpace α ν) :
    toLp (c • F) = c • toLp F := rfl
@[simp] theorem inner_toLp {α ν : ℝ} (F G : CylinderFockSpace α ν) :
    ⟪toLp F, toLp G⟫_ℂ = ⟪F, G⟫_ℂ := rfl
private def rep {α ν : ℝ} (F : CylinderFockSpace α ν) : ℂ → ℂ :=
  (F : ↥(cylinderFockSubmodule α ν)).2.choose
private lemma rep_spec {α ν : ℝ} (F : CylinderFockSpace α ν) :
    Differentiable ℂ (rep F) ∧ IsCylinderQuasiPeriodic α ν (rep F) ∧
      toLp F =ᵐ[cylinderGaussianMeasure α] rep F :=
  (F : ↥(cylinderFockSubmodule α ν)).2.choose_spec
/-- Scalar reproducing kernel Hilbert space structure on `CylinderFockSpace α ν` (`α > 0`). -/
@[no_expose] instance instRKHS (α ν : ℝ) [hα : Fact (0 < α)] :
    RKHS ℂ (CylinderFockSpace α ν) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi fun z ↦ LinearMap.mkContinuousOfExistsBound
    { toFun := fun F ↦ rep F z
      map_add' := fun F G ↦ congrFun (eq_of_ae_eq_cylinderGaussianMeasure
        (rep_spec (F + G)).1.continuous ((rep_spec F).1.add (rep_spec G).1).continuous
        (rep_spec (F + G)).2.1 ((rep_spec F).2.1.add (rep_spec G).2.1)
        ((rep_spec (F + G)).2.2.symm.trans ((toLp_add F G ▸ Lp.coeFn_add (toLp F) (toLp G)).trans
          ((rep_spec F).2.2.add (rep_spec G).2.2)))) z
      map_smul' := fun c F ↦ congrFun (eq_of_ae_eq_cylinderGaussianMeasure
        (rep_spec (c • F)).1.continuous ((rep_spec F).1.const_smul c).continuous
        (rep_spec (c • F)).2.1 ((rep_spec F).2.1.const_smul c)
        ((rep_spec (c • F)).2.2.symm.trans ((toLp_smul c F ▸ Lp.coeFn_smul c (toLp F)).trans
          ((rep_spec F).2.2.const_smul c)))) z }
    ⟨cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2), fun F ↦
      norm_mul_exp_le_of_memLp_cylinderGaussianMeasure hα.out (rep_spec F).1 (rep_spec F).2.1
        (rep_spec F).2.2 z⟩
  coeCLM_injective := fun F G hFG ↦ toLp_injective <| Lp.ext <| by
    filter_upwards [(rep_spec F).2.2, (rep_spec G).2.2] with z hF hG
    have hz : rep F z = rep G z := congrFun hFG z; rw [hF, hG, hz]
/-- Construct an element of `CylinderFockSpace α ν` from an entire `(α, ν)`-quasi-periodic
`L²(cylinderGaussianMeasure α)` function. -/
@[expose] def ofEntire {α ν : ℝ} {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFq : IsCylinderQuasiPeriodic α ν F)
    (hFm : MemLp F 2 (cylinderGaussianMeasure α)) : CylinderFockSpace α ν :=
  ⟨hFm.toLp F, ⟨F, hFd, hFq, hFm.coeFn_toLp⟩⟩
theorem ofEntire_def {α ν : ℝ} {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFq : IsCylinderQuasiPeriodic α ν F) (hFm : MemLp F 2 (cylinderGaussianMeasure α)) :
    ofEntire hFd hFq hFm = ⟨hFm.toLp F, ⟨F, hFd, hFq, hFm.coeFn_toLp⟩⟩ := rfl

section RKHSAPI

variable {α ν : ℝ} [hα : Fact (0 < α)]
@[fun_prop] theorem differentiable (F : CylinderFockSpace α ν) : Differentiable ℂ (F : ℂ → ℂ) :=
  (rep_spec F).1
@[fun_prop] theorem continuous (F : CylinderFockSpace α ν) : Continuous (F : ℂ → ℂ) :=
  (differentiable F).continuous
/-- Quasi-periodicity of the canonical entire representative of `F`. -/
theorem isCylinderQuasiPeriodic (F : CylinderFockSpace α ν) :
    IsCylinderQuasiPeriodic α ν (F : ℂ → ℂ) := (rep_spec F).2.1
/-- Almost-everywhere equality between `toLp F` and the entire representative `F`. -/
theorem coeFn_ae_eq (F : CylinderFockSpace α ν) :
    toLp F =ᵐ[cylinderGaussianMeasure α] (F : ℂ → ℂ) := (rep_spec F).2.2
/-- Uniqueness of continuous `(α, ν)`-quasi-periodic representatives in `CylinderFockSpace`. -/
theorem eq_of_ae_eq (F : CylinderFockSpace α ν) {G : ℂ → ℂ} (hGc : Continuous G)
    (hGq : IsCylinderQuasiPeriodic α ν G) (hu : toLp F =ᵐ[cylinderGaussianMeasure α] G) :
    (F : ℂ → ℂ) = G :=
  eq_of_ae_eq_cylinderGaussianMeasure (continuous F) hGc (isCylinderQuasiPeriodic F) hGq
    ((coeFn_ae_eq F).symm.trans hu)
/-- Square-integrability of `F` against `cylinderGaussianMeasure α`. -/
theorem memLp (F : CylinderFockSpace α ν) : MemLp (F : ℂ → ℂ) 2 (cylinderGaussianMeasure α) :=
  (Lp.memLp (toLp F)).ae_eq (coeFn_ae_eq F)
@[simp, grind =] theorem ofEntire_apply {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFq : IsCylinderQuasiPeriodic α ν F) (hFm : MemLp F 2 (cylinderGaussianMeasure α)) (z : ℂ) :
    ofEntire hFd hFq hFm z = F z :=
  congrFun (eq_of_ae_eq (ofEntire hFd hFq hFm) hFd.continuous hFq hFm.coeFn_toLp) z
@[simp] theorem coe_ofEntire {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hFq : IsCylinderQuasiPeriodic α ν F) (hFm : MemLp F 2 (cylinderGaussianMeasure α)) :
    ((ofEntire hFd hFq hFm : CylinderFockSpace α ν) : ℂ → ℂ) = F :=
  funext (ofEntire_apply hFd hFq hFm)
/-- Squared norm of `F : CylinderFockSpace α ν` as a `cylinderGaussianMeasure α` integral. -/
theorem norm_sq_eq_integral (F : CylinderFockSpace α ν) :
    ‖F‖ ^ 2 = ∫ z : ℂ, ‖F z‖ ^ 2 ∂cylinderGaussianMeasure α := by
  rw [← norm_toLp, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.reCLM_apply,
    ← RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (toLp F) (toLp F))]
  refine integral_congr_ae ?_; filter_upwards [coeFn_ae_eq F] with z hz
  change RCLike.re ⟪(toLp F : ℂ → ℂ) z, (toLp F : ℂ → ℂ) z⟫_ℂ = ‖F z‖ ^ 2
  rw [hz, inner_self_eq_norm_sq_to_K]; norm_cast
/-- Integrability of `z ↦ ‖F z‖ ^ 2` against `cylinderGaussianMeasure α`. -/
theorem integrable_norm_sq (F : CylinderFockSpace α ν) :
    Integrable (fun z : ℂ ↦ ‖F z‖ ^ 2) (cylinderGaussianMeasure α) :=
  (memLp_two_iff_integrable_sq_norm (continuous F).aestronglyMeasurable).mp (memLp F)
/-- Integrability of `z ↦ conj (F z) * G z` against `cylinderGaussianMeasure α`. -/
theorem integrable_conj_mul (F G : CylinderFockSpace α ν) :
    Integrable (fun z : ℂ ↦ conj (F z) * G z) (cylinderGaussianMeasure α) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (toLp F) (toLp G)).congr ?_
  filter_upwards [coeFn_ae_eq F, coeFn_ae_eq G] with z hF hG
  change ⟪(toLp F : ℂ → ℂ) z, (toLp G : ℂ → ℂ) z⟫_ℂ = conj (F z) * G z
  rw [RCLike.inner_apply, hF, hG, mul_comm]
/-- Inner product on `CylinderFockSpace α ν` as a `cylinderGaussianMeasure α` integral. -/
theorem inner_eq_integral (F G : CylinderFockSpace α ν) :
    ⟪F, G⟫_ℂ = ∫ z : ℂ, conj (F z) * G z ∂cylinderGaussianMeasure α := by
  rw [← inner_toLp, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq F, coeFn_ae_eq G] with z hF hG
  change ⟪(toLp F : ℂ → ℂ) z, (toLp G : ℂ → ℂ) z⟫_ℂ = conj (F z) * G z
  rw [RCLike.inner_apply, hF, hG, mul_comm]
/-- Explicit Gaussian-weighted pointwise bound on `CylinderFockSpace α ν`. -/
theorem norm_apply_le (F : CylinderFockSpace α ν) (z : ℂ) :
    ‖F z‖ ≤ cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2) * ‖F‖ :=
  norm_mul_exp_le_of_memLp_cylinderGaussianMeasure hα.out (differentiable F)
    (isCylinderQuasiPeriodic F) (coeFn_ae_eq F) z

end RKHSAPI

/-- Existence of a uniform Gaussian-weighted pointwise bound constant `C > 0`. -/
theorem exists_norm_apply_le (α ν : ℝ) [Fact (0 < α)] :
    ∃ C > 0, ∀ (F : CylinderFockSpace α ν) (z : ℂ),
      ‖F z‖ ≤ C * Real.exp (α / 2 * ‖z‖ ^ 2) * ‖F‖ :=
  ⟨cylinderFockPointwiseConst α, cylinderFockPointwiseConst_pos α, fun F z ↦ F.norm_apply_le z⟩

end CylinderFockSpace

/-! ### 4. Orthogonal Basis and Reproducing Kernel -/

private def cylinderModeFun (α ν : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp ((α / 2 : ℂ) * z ^ 2 + 2 * Real.pi * Complex.I * ((k : ℂ) + (ν : ℂ)) * z)
private lemma isCylinderQuasiPeriodic_cylinderModeFun (α ν : ℝ) (k : ℤ) :
    IsCylinderQuasiPeriodic α ν (cylinderModeFun α ν k) := fun z m ↦ by
  dsimp only [cylinderModeFun]
  have hid :
      ((α / 2 : ℂ) * (z + m) ^ 2 + 2 * π * I * ((k : ℂ) + ν) * (z + m)) +
        ((-(k * m : ℤ) : ℤ) : ℂ) * (2 * π * I) =
      2 * (π : ℂ) * I * (m : ℂ) * (ν : ℂ) + (α / 2 : ℂ) * (m : ℂ) ^ 2 + (α : ℂ) * z * m +
        ((α / 2 : ℂ) * z ^ 2 + 2 * π * I * ((k : ℂ) + ν) * z) := by push_cast; ring
  conv_rhs =>
    rw [← Complex.exp_add, ← hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma mode_density_factor (α ν : ℝ) (j k : ℤ) (x y : ℝ) :
    Real.exp (-α * ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2) •
        (conj (cylinderModeFun α ν j ((x : ℂ) + (y : ℂ) * I)) *
          cylinderModeFun α ν k ((x : ℂ) + (y : ℂ) * I)) =
      Complex.exp (2 * π * I * ((k - j : ℤ) : ℂ) * (x : ℂ)) *
        Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
          ((2 * π * ((j : ℝ) + (k : ℝ) + 2 * ν) : ℝ) : ℂ) * (y : ℂ)) := by
  have hns : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [Complex.real_smul, hns, Complex.ofReal_exp, cylinderModeFun, cylinderModeFun,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_pow, map_intCast]; push_cast; ring_nf; rw [Complex.I_sq]; ring
private lemma memLp_cylinderModeFun {α ν : ℝ} (hα : 0 < α) (k : ℤ) :
    MemLp (cylinderModeFun α ν k) 2 (cylinderGaussianMeasure α) := by
  have hcont : Continuous (cylinderModeFun α ν k) := by unfold cylinderModeFun; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    integrable_cylinderGaussianMeasure_iff, integrableOn_cylinderStrip_iff_prod]
  have hfy : Integrable (fun y : ℝ ↦
      Real.exp (-2 * α * y ^ 2 - 4 * π * ((k : ℝ) + ν) * y)) volume := by
    refine (integrable_cexp_quadratic (b := ((2 * α : ℝ) : ℂ)) (by simpa using hα)
      (-((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ)) 0).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [show -((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 + -((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ) * (y : ℂ) + 0 =
        ((-2 * α * y ^ 2 - 4 * π * ((k : ℝ) + ν) * y : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  refine ((integrableOn_const (hs := by simp) :
    Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico (0 : ℝ) 1))).mul_prod hfy).congr
    (ae_of_all _ fun p ↦ ?_)
  dsimp only
  have heq := congrArg Complex.re (mode_density_factor α ν k k p.1 p.2)
  rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re] at heq
  rw [smul_eq_mul, heq]
  simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [show -((2 * α : ℝ) : ℂ) * (p.2 : ℂ) ^ 2 -
      ((2 * π * ((k : ℝ) + (k : ℝ) + 2 * ν) : ℝ) : ℂ) * (p.2 : ℂ) =
      ((-2 * α * p.2 ^ 2 - 4 * π * ((k : ℝ) + ν) * p.2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]
private lemma integral_mode_y_eq {α ν : ℝ} (hα : 0 < α) (k : ℤ) :
    (∫ y : ℝ, Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
        ((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ) * (y : ℂ))) =
      ((Real.sqrt (Real.pi / (2 * α)) *
        Real.exp (2 * Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) : ℝ) : ℂ) := by
  have heq : (fun y : ℝ ↦ Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
      ((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ) * (y : ℂ))) = fun y : ℝ ↦
      Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 +
        (-((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ)) * (y : ℂ) + 0) := by ext y; congr 1; ring
  have hq := integral_cexp_quadratic (b := -((2 * α : ℝ) : ℂ)) (by simpa using hα)
    (-((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ)) 0
  have hexp_arg : 0 - (-((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ)) ^ 2 / (4 * -((2 * α : ℝ) : ℂ)) =
      ((2 * π ^ 2 * ((k : ℝ) + ν) ^ 2 / α : ℝ) : ℂ) := by push_cast; field_simp [hα.ne']; ring
  rw [heq, hq, neg_neg, hexp_arg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul]
/-- Orthogonal mode `φ_k(z) = exp ((α / 2) * z² + 2π i (k + ν) * z)` in
`CylinderFockSpace α ν`. -/
def cylinderFockMode (α ν : ℝ) [hα : Fact (0 < α)] (k : ℤ) : CylinderFockSpace α ν :=
  CylinderFockSpace.ofEntire (by unfold cylinderModeFun; fun_prop)
    (isCylinderQuasiPeriodic_cylinderModeFun α ν k) (memLp_cylinderModeFun hα.out k)
theorem cylinderFockMode_def (α ν : ℝ) [Fact (0 < α)] (k : ℤ) :
    (cylinderFockMode α ν k : ℂ → ℂ) = fun z ↦
      Complex.exp ((α / 2 : ℂ) * z ^ 2 + 2 * Real.pi * Complex.I * ((k : ℂ) + (ν : ℂ)) * z) :=
  funext fun z ↦ by rw [cylinderFockMode, CylinderFockSpace.ofEntire_apply]; rfl
@[simp, grind =] theorem cylinderFockMode_apply {α ν : ℝ} [Fact (0 < α)] (k : ℤ) (z : ℂ) :
    cylinderFockMode α ν k z =
      Complex.exp ((α / 2 : ℂ) * z ^ 2 + 2 * Real.pi * Complex.I * ((k : ℂ) + (ν : ℂ)) * z) :=
  congrFun (cylinderFockMode_def α ν k) z
/-- `CylinderFockSpace α ν` is nontrivial for every `α > 0`. -/
instance CylinderFockSpace.instNontrivial (α ν : ℝ) [Fact (0 < α)] :
    Nontrivial (CylinderFockSpace α ν) :=
  ⟨cylinderFockMode α ν 0, 0, fun h ↦ by
    have h0 := congrArg (fun F : CylinderFockSpace α ν ↦ F 0) h; simp at h0⟩
/-- Every `cylinderFockMode α ν k` is nonzero. -/
theorem cylinderFockMode_ne_zero {α ν : ℝ} [Fact (0 < α)] (k : ℤ) :
    cylinderFockMode α ν k ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun F : CylinderFockSpace α ν ↦ F 0) h; simp at h0
/-- Exact inner product between two orthogonal modes `cylinderFockMode α ν j` and `k`. -/
theorem inner_cylinderFockMode {α ν : ℝ} [hα : Fact (0 < α)] (j k : ℤ) :
    ⟪cylinderFockMode α ν j, cylinderFockMode α ν k⟫_ℂ =
      if j = k then
        ((Real.sqrt (Real.pi / (2 * α)) *
          Real.exp (2 * Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) : ℝ) : ℂ)
      else 0 := by
  have hpos : 0 < α := hα.out
  rw [CylinderFockSpace.inner_eq_integral, integral_cylinderGaussianMeasure,
    integral_cylinderStrip_eq_prod]
  let f₁ : ℝ → ℂ := fun x ↦ Complex.exp (2 * π * I * ((k - j : ℤ) : ℂ) * (x : ℂ))
  let f₂ : ℝ → ℂ := fun y ↦ Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
    ((2 * π * ((j : ℝ) + (k : ℝ) + 2 * ν) : ℝ) : ℂ) * (y : ℂ))
  have hfac : (fun p : ℝ × ℝ ↦ Real.exp (-α * ‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ ^ 2) •
      (conj (cylinderFockMode α ν j ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
        cylinderFockMode α ν k ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
      fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    ext p; simpa [cylinderFockMode_apply, cylinderModeFun, f₁, f₂] using
      mode_density_factor α ν j k p.1 p.2
  rw [hfac, integral_prod_mul]
  have hf₁_int : (∫ x in Ico (0 : ℝ) 1, f₁ x) = if j = k then 1 else 0 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    by_cases hjk : j = k
    · subst hjk; simp [f₁]
    · simp only [hjk, ↓reduceIte]
      have hne : ((k : ℂ) - (j : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hjk)
      have hc0 : (2 * (π : ℂ) * I * ((k - j : ℤ) : ℂ)) ≠ 0 := by
        push_cast; simp [Real.pi_ne_zero, Complex.I_ne_zero, hne]
      rw [show f₁ = fun x : ℝ ↦ Complex.exp ((2 * (π : ℂ) * I * ((k - j : ℤ) : ℂ)) * x) from rfl,
        integral_exp_mul_complex hc0]
      have hexp : Complex.exp (2 * (π : ℂ) * I * ((k - j : ℤ) : ℂ)) = 1 := by
        simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I (k - j)
      rw [Complex.ofReal_one, mul_one, hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        sub_self, zero_div]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, hf₁_int, one_mul]
    have hf₂_eq : f₂ = fun y : ℝ ↦ Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
        ((4 * π * ((j : ℝ) + ν) : ℝ) : ℂ) * (y : ℂ)) := by
      ext y; dsimp only [f₂]; congr 1; push_cast; ring
    rw [hf₂_eq, integral_mode_y_eq hpos j]
  · simp [hjk, hf₁_int]
/-- Orthogonality `⟪cylinderFockMode α ν j, cylinderFockMode α ν k⟫_ℂ = 0` for `j ≠ k`. -/
theorem inner_cylinderFockMode_of_ne {α ν : ℝ} [Fact (0 < α)] {j k : ℤ} (hjk : j ≠ k) :
    ⟪cylinderFockMode α ν j, cylinderFockMode α ν k⟫_ℂ = 0 := by
  simp [inner_cylinderFockMode, hjk]
/-- Exact squared norm `‖cylinderFockMode α ν k‖ ^ 2 = √(π / (2α)) * exp (2π² (k + ν)² / α)`. -/
theorem norm_cylinderFockMode_sq {α ν : ℝ} [Fact (0 < α)] (k : ℤ) :
    ‖cylinderFockMode α ν k‖ ^ 2 =
      Real.sqrt (Real.pi / (2 * α)) * Real.exp (2 * Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) := by
  have h := congrArg Complex.re (inner_cylinderFockMode (α := α) (ν := ν) k k)
  simpa only [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, ↓reduceIte, Complex.ofReal_re]
    using h
private lemma cauchy_rect_shift_periodic {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G)
    (hG_per : ∀ w : ℂ, G (w + 1) = G w) (k : ℤ) (y : ℝ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I)) =
      Complex.exp (-2 * π * (k : ℂ) * y) *
        ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G x := by
  let H : ℂ → ℂ := fun w ↦ Complex.exp (-2 * π * I * (k : ℂ) * w) * G w
  have hH_diff : Differentiable ℂ H := by fun_prop
  have hH_per : ∀ w : ℂ, H (w + 1) = H w := fun w ↦ by
    dsimp only [H]
    rw [hG_per w, show -2 * π * I * (k : ℂ) * (w + 1) =
      (-2 * π * I * (k : ℂ) * w) + (-(k : ℤ) : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H 0 (1 + (y : ℂ) * I)
    hH_diff.differentiableOn
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im,
    Complex.one_im, Complex.mul_im, mul_zero, sub_zero, add_zero, zero_add, zero_mul, mul_one,
    Complex.ofReal_one, Complex.ofReal_zero] at hrect
  have hvert : (∫ t in (0 : ℝ)..y, H (1 + t * I)) = ∫ t in (0 : ℝ)..y, H (t * I) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (1 : ℂ) + t * I = (t * I) + 1 by ring, hH_per]
  rw [hvert] at hrect
  have hfac : (fun x : ℝ ↦ H (x + (y : ℂ) * I)) = fun x : ℝ ↦
      Complex.exp (2 * π * (k : ℂ) * y) *
        (Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I)) := funext fun x ↦ by
    dsimp only [H]
    rw [show -2 * π * I * (k : ℂ) * (x + (y : ℂ) * I) =
        (2 * π * (k : ℂ) * y) + (-2 * π * I * (k : ℂ) * x) by
      calc _ = -2 * π * (k : ℂ) * y * (I ^ 2) + (-2 * π * I * (k : ℂ) * x) := by ring
        _ = _ := by rw [Complex.I_sq]; ring, Complex.exp_add, mul_assoc]
  have htop : Complex.exp (2 * π * (k : ℂ) * y) *
      (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I)) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G x := by
    rw [← intervalIntegral.integral_const_mul, ← hfac]; linear_combination -hrect
  calc (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I))
      = Complex.exp (-2 * π * (k : ℂ) * y) * (Complex.exp (2 * π * (k : ℂ) * y) *
          ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I)) := by
        rw [← mul_assoc, ← Complex.exp_add,
          show -2 * π * (k : ℂ) * y + 2 * π * (k : ℂ) * y = 0 by ring, Complex.exp_zero, one_mul]
    _ = _ := by rw [htop]
private lemma periodic_unweighted_of_cylinderFock {α ν : ℝ} [Fact (0 < α)]
    (F : CylinderFockSpace α ν) (w : ℂ) :
    F (w + 1) * Complex.exp (-((α / 2 : ℂ) * (w + 1) ^ 2 + 2 * π * I * (ν : ℂ) * (w + 1))) =
      F w * Complex.exp (-((α / 2 : ℂ) * w ^ 2 + 2 * π * I * (ν : ℂ) * w)) := by
  rw [show w + 1 = w + ((1 : ℤ) : ℂ) by simp, F.isCylinderQuasiPeriodic w 1,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 1; simp only [Int.cast_one, one_pow, mul_one]; ring_nf
private lemma cylinderFock_mode_coeff_identity {α ν : ℝ} [hα : Fact (0 < α)]
    (F : CylinderFockSpace α ν) (k : ℤ) :
    let G : ℂ → ℂ := fun z ↦
      F z * Complex.exp (-((α / 2 : ℂ) * z ^ 2 + 2 * π * I * (ν : ℂ) * z))
    ⟪cylinderFockMode α ν k, F⟫_ℂ =
      ((‖cylinderFockMode α ν k‖ ^ 2 : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G x := by
  intro G
  have hpos : 0 < α := hα.out
  have hF_diff := F.differentiable
  have hcauchy := cauchy_rect_shift_periodic (by fun_prop : Differentiable ℂ G)
    (periodic_unweighted_of_cylinderFock F) k
  let c0 : ℂ := ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * x) * G x
  have hint_prod := (integrableOn_cylinderStrip_iff_prod _).mp
    ((integrable_cylinderGaussianMeasure_iff α).mp ((cylinderFockMode α ν k).integrable_conj_mul F))
  have hF_fac : ∀ x y : ℝ,
      Real.exp (-α * ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2) •
          (conj (cylinderFockMode α ν k ((x : ℂ) + (y : ℂ) * I)) *
            F ((x : ℂ) + (y : ℂ) * I)) =
        Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
            ((2 * π * ((k : ℝ) + 2 * ν) : ℝ) : ℂ) * (y : ℂ)) *
          (Complex.exp (-2 * π * I * (k : ℂ) * x) * G (x + y * I)) := fun x y ↦ by
    have hns : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hFG : F ((x : ℂ) + (y : ℂ) * I) = G ((x : ℂ) + (y : ℂ) * I) *
        Complex.exp ((α / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * I) ^ 2 +
          2 * π * I * (ν : ℂ) * ((x : ℂ) + (y : ℂ) * I)) := by
      dsimp only [G]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [Complex.real_smul, hns, Complex.ofReal_exp, cylinderFockMode_apply, ← Complex.exp_conj, hFG,
      mul_comm (G ((x : ℂ) + y * I)) (Complex.exp _), ← mul_assoc (Complex.exp _) (Complex.exp _),
      ← Complex.exp_add, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
    congr 2; simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_pow, map_intCast]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [CylinderFockSpace.inner_eq_integral, integral_cylinderGaussianMeasure,
    integral_cylinderStrip_eq_prod, integral_prod_symm _ hint_prod]
  have hy_eq : ∀ y : ℝ, (∫ x in Ico (0 : ℝ) 1,
      Real.exp (-α * ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2) •
        (conj (cylinderFockMode α ν k ((x : ℂ) + (y : ℂ) * I)) *
          F ((x : ℂ) + (y : ℂ) * I))) =
      c0 * Complex.exp (-((2 * α : ℝ) : ℂ) * (y : ℂ) ^ 2 -
        ((4 * π * ((k : ℝ) + ν) : ℝ) : ℂ) * (y : ℂ)) := fun y ↦ by
    simp_rw [hF_fac, integral_const_mul, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, hcauchy y]
    rw [← mul_assoc, ← Complex.exp_add, mul_comm _ c0]; congr 2; push_cast; ring
  simp_rw [hy_eq, integral_const_mul, integral_mode_y_eq hpos k,
    ← norm_cylinderFockMode_sq (ν := ν) k]; rw [mul_comm c0]
/-- Triviality of the orthogonal complement of the span of `cylinderFockMode α ν`. -/
theorem orthogonal_span_cylinderFockMode_eq_bot (α ν : ℝ) [Fact (0 < α)] :
    (Submodule.span ℂ (Set.range (cylinderFockMode α ν)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro F hF
  let G : ℂ → ℂ := fun z ↦ F z * Complex.exp (-((α / 2 : ℂ) * z ^ 2 + 2 * π * I * (ν : ℂ) * z))
  have hF_diff := F.differentiable
  have hper_x : Function.Periodic (fun x : ℝ ↦ G x) 1 := fun x ↦ by
    simpa only [G, Complex.ofReal_add, Complex.ofReal_one] using
      periodic_unweighted_of_cylinderFock F x
  let G_circle : C(UnitAddCircle, ℂ) := ⟨hper_x.lift,
    continuous_coinduced_dom.mpr ((by fun_prop : Continuous G).comp Complex.continuous_ofReal)⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff G_circle k = 0 := fun k ↦ by
    have horth : ⟪cylinderFockMode α ν k, F⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [cylinderFock_mode_coeff_identity F k, mul_eq_zero] at horth
    have hne : ((‖cylinderFockMode α ν k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (cylinderFockMode_ne_zero k)))
    have hint0 := horth.resolve_left hne
    rw [fourierCoeff_eq_intervalIntegral G_circle k 0, div_one, one_smul, zero_add]
    convert hint0 using 3
    simp only [G_circle, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul,
      fourier_coe_apply]; congr 2; push_cast; ring
  have hsum : Summable (fourierCoeff G_circle) := summable_zero.congr fun k ↦ (hcoeff k).symm
  have hs := hasSum_fourier_series_of_summable (T := (1 : ℝ)) hsum
  have hG_circle_zero : G_circle = 0 := (hasSum_zero.unique (by simpa [hcoeff] using hs)).symm
  have hG_real_zero : ∀ x : ℝ, G x = 0 := fun x ↦ by
    simpa [G_circle, Function.Periodic.lift_coe] using
      DFunLike.congr_fun hG_circle_zero (x : UnitAddCircle)
  have han : AnalyticOnNhd ℂ G Set.univ :=
    (by fun_prop : Differentiable ℂ G).differentiableOn.analyticOnNhd isOpen_univ
  have hG_zero : ∀ z : ℂ, G z = 0 := fun z ↦ by
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    rw [frequently_iff]; intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨((r / 2 : ℝ) : ℂ), hball ⟨by simp [abs_of_pos hr, hr],
      by simpa [Complex.ext_iff] using (half_pos hr).ne'⟩, hG_real_zero (r / 2)⟩
  ext z; have hz := hG_zero z; dsimp only [G] at hz
  simp only [mul_eq_zero, Complex.exp_ne_zero, or_false] at hz; simpa using hz
private def cylinderFockUnitMode (α ν : ℝ) [Fact (0 < α)] (k : ℤ) : CylinderFockSpace α ν :=
  NormedSpace.normalize (cylinderFockMode α ν k)
private lemma orthonormal_cylinderFockUnitMode (α ν : ℝ) [Fact (0 < α)] :
    Orthonormal ℂ (cylinderFockUnitMode α ν) := by
  refine orthonormal_iff_ite.mpr fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [inner_self_eq_norm_sq_to_K, cylinderFockUnitMode,
      NormedSpace.norm_normalize (cylinderFockMode_ne_zero j)]
  · simp only [hjk, ↓reduceIte, cylinderFockUnitMode, NormedSpace.normalize, ← Complex.coe_smul]
    rw [inner_smul_left, inner_smul_right, inner_cylinderFockMode_of_ne hjk]; simp
private lemma orthogonal_span_cylinderFockUnitMode_eq_bot (α ν : ℝ) [Fact (0 < α)] :
    (Submodule.span ℂ (Set.range (cylinderFockUnitMode α ν)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro F hF
  have hmode : F ∈ (Submodule.span ℂ (Set.range (cylinderFockMode α ν)))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ ?_
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun u w _ _ hu hw ↦ by rw [inner_add_left, hu, hw, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hv
    obtain ⟨k, rfl⟩ := hu
    have hsmul : cylinderFockMode α ν k =
        (‖cylinderFockMode α ν k‖ : ℂ) • cylinderFockUnitMode α ν k := by
      rw [cylinderFockUnitMode, Complex.coe_smul, NormedSpace.norm_smul_normalize]
    rw [hsmul, inner_smul_left,
      (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span ⟨k, rfl⟩), mul_zero]
  exact (Submodule.eq_bot_iff _).mp (orthogonal_span_cylinderFockMode_eq_bot α ν) F hmode
/-- Orthonormal Hilbert basis of `CylinderFockSpace α ν` formed by `φ_k / ‖φ_k‖` (`k : ℤ`). -/
def cylinderFockBasis (α ν : ℝ) [Fact (0 < α)] : HilbertBasis ℤ ℂ (CylinderFockSpace α ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cylinderFockUnitMode α ν)
    (orthogonal_span_cylinderFockUnitMode_eq_bot α ν)
@[simp] theorem coe_cylinderFockBasis {α ν : ℝ} [Fact (0 < α)] (k : ℤ) :
    cylinderFockBasis α ν k = NormedSpace.normalize (cylinderFockMode α ν k) := by
  change (HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cylinderFockUnitMode α ν)
    (orthogonal_span_cylinderFockUnitMode_eq_bot α ν)) k = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl
theorem cylinderFockBasis_apply {α ν : ℝ} [Fact (0 < α)] (k : ℤ) (z : ℂ) :
    cylinderFockBasis α ν k z = (‖cylinderFockMode α ν k‖ : ℂ)⁻¹ * cylinderFockMode α ν k z := by
  rw [coe_cylinderFockBasis, NormedSpace.normalize, ← Complex.coe_smul, RKHS.coe_smul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
/-- Reproducing kernel vector `K_z := RKHS.scalarKer (CylinderFockSpace α ν) z`. -/
@[expose] def cylinderFockKernel (α ν : ℝ) [Fact (0 < α)] (z : ℂ) : CylinderFockSpace α ν :=
  RKHS.scalarKer (CylinderFockSpace α ν) z
theorem cylinderFockKernel_def (α ν : ℝ) [Fact (0 < α)] (z : ℂ) :
    cylinderFockKernel α ν z = RKHS.scalarKer (CylinderFockSpace α ν) z := rfl
/-- Normalized reproducing kernel vector `k̃_z := RKHS.normKerFun (CylinderFockSpace α ν) z`. -/
@[expose] def cylinderFockNormKernel (α ν : ℝ) [Fact (0 < α)] (z : ℂ) : CylinderFockSpace α ν :=
  RKHS.normKerFun (CylinderFockSpace α ν) z
theorem cylinderFockNormKernel_def (α ν : ℝ) [Fact (0 < α)] (z : ℂ) :
    cylinderFockNormKernel α ν z = RKHS.normKerFun (CylinderFockSpace α ν) z := rfl
@[simp, grind =] theorem inner_cylinderFockKernel_left {α ν : ℝ} [Fact (0 < α)] (z : ℂ)
    (F : CylinderFockSpace α ν) : ⟪cylinderFockKernel α ν z, F⟫_ℂ = F z :=
  RKHS.inner_scalarKer_left z F
theorem cylinderFockKernel_ne_zero {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    cylinderFockKernel α ν z ≠ 0 := fun h0 ↦ by
  have h1 := inner_cylinderFockKernel_left z (cylinderFockMode α ν 0)
  rw [h0, inner_zero_left, cylinderFockMode_apply] at h1; exact Complex.exp_ne_zero _ h1.symm
@[simp] theorem norm_cylinderFockNormKernel {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    ‖cylinderFockNormKernel α ν z‖ = 1 :=
  RKHS.norm_normKerFun (cylinderFockKernel_ne_zero z)
@[simp, grind =] theorem inner_cylinderFockNormKernel_left {α ν : ℝ} [Fact (0 < α)] (z : ℂ)
    (F : CylinderFockSpace α ν) :
    ⟪cylinderFockNormKernel α ν z, F⟫_ℂ = F z / (‖cylinderFockKernel α ν z‖ : ℂ) :=
  RKHS.inner_normKerFun_left z F
/-- Jacobi theta reproducing kernel formula for `CylinderFockSpace α ν`. -/
theorem cylinderFockKernel_apply {α ν : ℝ} [hα : Fact (0 < α)] (w z : ℂ) :
    cylinderFockKernel α ν w z =
      ((Real.sqrt (2 * α / Real.pi) : ℝ) : ℂ) *
        Complex.exp ((α / 2 : ℂ) * (z ^ 2 + conj w ^ 2) +
          2 * Real.pi * Complex.I * (ν : ℂ) * (z - conj w) -
          ((2 * Real.pi ^ 2 * ν ^ 2 / α : ℝ) : ℂ)) *
        jacobiTheta₂ (z - conj w + (ν : ℂ) * (2 * Real.pi * Complex.I / α))
          (2 * Real.pi * Complex.I / α) := by
  have hpos : 0 < α := hα.out
  have hrepr := ((RKHS.eval (CylinderFockSpace α ν) z).hasSum
    ((cylinderFockBasis α ν).hasSum_repr (cylinderFockKernel α ν w)))
  simp_rw [RKHS.eval_apply] at hrepr
  have hterm : ∀ k : ℤ,
      ((cylinderFockBasis α ν).repr (cylinderFockKernel α ν w) k • cylinderFockBasis α ν k) z =
        ((Real.sqrt (2 * α / π) : ℝ) : ℂ) *
          Complex.exp ((α / 2 : ℂ) * (z ^ 2 + conj w ^ 2) +
            2 * π * I * (ν : ℂ) * (z - conj w) - ((2 * π ^ 2 * ν ^ 2 / α : ℝ) : ℂ)) *
          jacobiTheta₂_term k (z - conj w + (ν : ℂ) * (2 * π * I / α)) (2 * π * I / α) := fun k ↦ by
    have hcoeff : (cylinderFockBasis α ν).repr (cylinderFockKernel α ν w) k =
        conj (cylinderFockBasis α ν k w) := by
      rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, inner_cylinderFockKernel_left]
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hcoeff, cylinderFockBasis_apply,
      cylinderFockBasis_apply, map_mul, map_inv₀, Complex.conj_ofReal]
    have hnorm_inv : (‖cylinderFockMode α ν k‖ : ℂ)⁻¹ * (‖cylinderFockMode α ν k‖ : ℂ)⁻¹ =
        ((Real.sqrt (2 * α / π) * Real.exp (-2 * π ^ 2 * ((k : ℝ) + ν) ^ 2 / α) : ℝ) : ℂ) := by
      rw [← mul_inv, ← sq, ← Complex.ofReal_pow, norm_cylinderFockMode_sq, ← Complex.ofReal_inv,
        mul_inv, ← Real.exp_neg, ← Real.sqrt_inv, inv_div]
      congr 2; ring_nf
    have hexp_modes : conj (cylinderFockMode α ν k w) * cylinderFockMode α ν k z =
        Complex.exp ((α / 2 : ℂ) * (z ^ 2 + conj w ^ 2) +
          2 * π * I * ((k : ℂ) + ν) * (z - conj w)) := by
      rw [cylinderFockMode_apply, cylinderFockMode_apply, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_pow, map_intCast]; ring
    calc _ = ((‖cylinderFockMode α ν k‖ : ℂ)⁻¹ * (‖cylinderFockMode α ν k‖ : ℂ)⁻¹) *
            (conj (cylinderFockMode α ν k w) * cylinderFockMode α ν k z) := by ring
      _ = _ := by
          rw [hnorm_inv, hexp_modes, Complex.ofReal_mul, Complex.ofReal_exp, jacobiTheta₂_term,
            mul_assoc ((Real.sqrt _ : ℝ) : ℂ), ← Complex.exp_add, mul_assoc ((Real.sqrt _ : ℝ) : ℂ),
            ← Complex.exp_add]
          congr 2; push_cast; field_simp [hpos.ne']; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hterm] at hrepr
  have hτ : 0 < (2 * (π : ℂ) * I / (α : ℂ)).im := by
    rw [div_eq_mul_inv, Complex.mul_im, ← Complex.ofReal_inv]; simp [Real.pi_pos, hpos]
  exact hrepr.unique ((hasSum_jacobiTheta₂_term _ hτ).mul_left _)
/-- Periodization representation of the cylindrical reproducing kernel. -/
theorem cylinderFockKernel_eq_periodization {α ν : ℝ} [hα : Fact (0 < α)] (w z : ℂ) :
    cylinderFockKernel α ν w z =
      ((α / Real.pi : ℝ) : ℂ) * Complex.exp ((α : ℂ) * z * conj w) *
        ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * k * ν - (α : ℂ) * z * k +
          (α : ℂ) * k * conj w - (α / 2 : ℂ) * (k : ℂ) ^ 2) := by
  have hpos : 0 < α := hα.out
  rw [cylinderFockKernel_apply, jacobiTheta₂_functional_equation]
  have htau : -I * (2 * (π : ℂ) * I / α) = ((2 * π / α : ℝ) : ℂ) := by
    calc _ = -(I ^ 2) * (2 * π / α) := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  have hsqrt : ((Real.sqrt (2 * α / π) : ℝ) : ℂ) *
      (1 / (-I * (2 * (π : ℂ) * I / α)) ^ (1 / 2 : ℂ)) = ((α / π : ℝ) : ℂ) := by
    rw [htau, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1; rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
      ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [hpos.ne', Real.pi_pos.ne']
  have hpre : Complex.exp ((α / 2 : ℂ) * (z ^ 2 + conj w ^ 2) +
          2 * π * I * (ν : ℂ) * (z - conj w) - ((2 * π ^ 2 * ν ^ 2 / α : ℝ) : ℂ)) *
        Complex.exp (-π * I * (z - conj w + (ν : ℂ) * (2 * π * I / α)) ^ 2 /
          (2 * π * I / α)) = Complex.exp ((α : ℂ) * z * conj w) := by
    rw [← Complex.exp_add]; congr 1
    push_cast; field_simp [hpos.ne', Real.pi_pos.ne', Complex.I_ne_zero]; ring_nf
    rw [Complex.I_sq]; ring
  have hsum : jacobiTheta₂ ((z - conj w + (ν : ℂ) * (2 * π * I / α)) / (2 * π * I / α))
          (-1 / (2 * π * I / α)) = ∑' k : ℤ, Complex.exp (-2 * π * I * k * ν - (α : ℂ) * z * k +
          (α : ℂ) * k * conj w - (α / 2 : ℂ) * (k : ℂ) ^ 2) := by
    rw [jacobiTheta₂, ← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, jacobiTheta₂_term]; congr 1
    push_cast; field_simp [hpos.ne', Real.pi_pos.ne', Complex.I_ne_zero]; ring
  rw [← hsqrt, ← hpre, ← hsum]; ring
/-- Strict positivity of `‖cylinderFockKernel α ν z‖`. -/
theorem norm_cylinderFockKernel_pos {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    0 < ‖cylinderFockKernel α ν z‖ := norm_pos_iff.mpr (cylinderFockKernel_ne_zero z)
/-- Explicit Gaussian upper bound on `‖cylinderFockKernel α ν z‖`. -/
theorem norm_cylinderFockKernel_le {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    ‖cylinderFockKernel α ν z‖ ≤ cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2) := by
  have hsq : ‖cylinderFockKernel α ν z‖ ^ 2 ≤
      (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2)) *
        ‖cylinderFockKernel α ν z‖ :=
    (by rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_cylinderFockKernel_left] :
        ‖cylinderFockKernel α ν z‖ ^ 2 = (cylinderFockKernel α ν z z).re).trans_le
      ((Complex.re_le_norm _).trans ((cylinderFockKernel α ν z).norm_apply_le z))
  rw [sq] at hsq; exact le_of_mul_le_mul_right hsq (norm_cylinderFockKernel_pos z)
/-- Strict positivity and explicit Gaussian upper bound for `‖cylinderFockKernel α ν z‖`. -/
theorem norm_cylinderFockKernel {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    0 < ‖cylinderFockKernel α ν z‖ ∧
      ‖cylinderFockKernel α ν z‖ ≤ cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2) :=
  ⟨norm_cylinderFockKernel_pos z, norm_cylinderFockKernel_le z⟩

/-! ### 5. Weighted Supremum Space `F_{∞,ν}^α` and Montel Compactness -/

/-- Weighted supremum seminorm `sup_{z ∈ cylinderStrip} ‖F z‖ * exp (-(α / 2) * ‖z‖²)`. -/
@[expose] def cylinderFockInfNorm (α : ℝ) (F : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip)
theorem cylinderFockInfNorm_def (α : ℝ) (F : ℂ → ℂ) :
    cylinderFockInfNorm α F =
      sSup ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip) := rfl
/-- Nonnegativity of `Complex.cylinderFockInfNorm`. -/
theorem cylinderFockInfNorm_nonneg (α : ℝ) (F : ℂ → ℂ) : 0 ≤ cylinderFockInfNorm α F := by
  rw [cylinderFockInfNorm_def]
  exact Real.sSup_nonneg fun y ⟨z, _, hz⟩ ↦ hz ▸ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
/-- Membership predicate for the cylindrical weighted Banach space `F_{∞,ν}^α(ℂ / ℤ)`. -/
@[expose] def MemCylinderFockInf (α ν : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧
    BddAbove ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip)
theorem memCylinderFockInf_def (α ν : ℝ) (F : ℂ → ℂ) :
    MemCylinderFockInf α ν F = (Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧
      BddAbove ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip)) := rfl
@[simp, grind =] theorem memCylinderFockInf_iff {α ν : ℝ} {F : ℂ → ℂ} :
    MemCylinderFockInf α ν F ↔ Differentiable ℂ F ∧ IsCylinderQuasiPeriodic α ν F ∧
      BddAbove ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip) := Iff.rfl
/-- Strip-to-plane equality for the weighted modulus image of `(α, ν)`-quasi-periodic maps. -/
theorem image_norm_mul_exp_cylinderStrip_eq_univ {α ν : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) :
    (fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip =
      (fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Set.univ := by
  refine subset_antisymm (image_mono (subset_univ _)) ?_
  rintro _ ⟨z, -, rfl⟩
  let k : ℤ := ⌊z.re⌋; let z₀ : ℂ := z - (k : ℂ)
  refine ⟨z₀, ⟨by simp only [z₀, k, sub_re, intCast_re]; linarith [Int.floor_le z.re],
    by simp only [z₀, k, sub_re, intCast_re]; linarith [Int.lt_floor_add_one z.re]⟩, ?_⟩
  simpa [z₀] using (norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hF z₀ k).symm
/-- Equality of cylindrical and planar weighted supremum norms for `(α, ν)`-quasi-periodic maps. -/
theorem cylinderFockInfNorm_eq_sSup_univ {α ν : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) :
    cylinderFockInfNorm α F =
      sSup ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Set.univ) := by
  rw [cylinderFockInfNorm_def, image_norm_mul_exp_cylinderStrip_eq_univ hF]
/-- Pointwise weighted bound `‖F z‖ * exp (-(α / 2) * ‖z‖²) ≤ cylinderFockInfNorm α F`. -/
theorem MemCylinderFockInf.norm_mul_exp_le {α ν : ℝ} {F : ℂ → ℂ}
    (hF : MemCylinderFockInf α ν F) (z : ℂ) :
    ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ cylinderFockInfNorm α F := by
  rw [cylinderFockInfNorm_eq_sSup_univ hF.2.1]
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖F w‖ * Real.exp (-(α / 2) * ‖w‖ ^ 2)) '' Set.univ) := by
    rw [← image_norm_mul_exp_cylinderStrip_eq_univ hF.2.1]; exact hF.2.2
  exact le_csSup hbdd ⟨z, mem_univ z, rfl⟩
/-- Pointwise growth bound `‖F z‖ ≤ cylinderFockInfNorm α F * exp (α / 2 * ‖z‖²)`. -/
theorem MemCylinderFockInf.norm_le {α ν : ℝ} {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F)
    (z : ℂ) : ‖F z‖ ≤ cylinderFockInfNorm α F * Real.exp (α / 2 * ‖z‖ ^ 2) := by
  calc _ = (‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) * Real.exp (α / 2 * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hF.norm_mul_exp_le z) (Real.exp_pos _).le
/-- Continuous inclusion of `CylinderFockSpace α ν` into `MemCylinderFockInf α ν`. -/
theorem MemCylinderFockInf.of_cylinderFockSpace {α ν : ℝ} [Fact (0 < α)]
    (F : CylinderFockSpace α ν) : MemCylinderFockInf α ν (F : ℂ → ℂ) := by
  refine ⟨F.differentiable, F.isCylinderQuasiPeriodic, ⟨cylinderFockPointwiseConst α * ‖F‖, ?_⟩⟩
  rintro _ ⟨z, -, rfl⟩
  calc ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
      ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2) * ‖F‖) *
          Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (F.norm_apply_le z) (Real.exp_pos _).le
    _ = (cylinderFockPointwiseConst α * ‖F‖) *
          (Real.exp (α / 2 * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; simp
/-- Montel compactness for `MemCylinderFockInf α ν`. -/
theorem montel_cylinderFockInf {α ν C : ℝ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MemCylinderFockInf α ν (F n)) (hC : ∀ n, cylinderFockInfNorm α (F n) ≤ C) :
    ∃ (φ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono φ ∧ MemCylinderFockInf α ν G ∧
      cylinderFockInfNorm α G ≤ C ∧
      TendstoLocallyUniformlyOn (fun n ↦ F (φ n)) G atTop Set.univ := by
  have hC_nonneg : 0 ≤ C := (cylinderFockInfNorm_nonneg α (F 0)).trans (hC 0)
  have hloc : TauCeti.IsLocallyBoundedOn F Set.univ := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0; have hR0 : 0 ≤ max R 0 := le_max_right R 0
    refine ⟨C * Real.exp (max (α / 2) 0 * (max R 0) ^ 2), fun n z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ max R 0 :=
      (le_of_lt (by simpa [mem_ball_zero_iff] using hR hz)).trans (le_max_left R 0)
    have hexp_le : Real.exp (α / 2 * ‖z‖ ^ 2) ≤ Real.exp (max (α / 2) 0 * (max R 0) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      calc α / 2 * ‖z‖ ^ 2 ≤ max (α / 2) 0 * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg hR0]; exact hzR)) (le_max_right _ _)
    exact ((hF n).norm_le z).trans (mul_le_mul (hC n) hexp_le (Real.exp_pos _).le hC_nonneg)
  obtain ⟨φ, G, hφ, hGd, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (hF n).1.differentiableOn) hloc
  have hG_pt : ∀ z : ℂ, ‖G z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ C := fun z ↦
    le_of_tendsto (((hconv.tendsto_at (mem_univ z)).norm).mul tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ ((hF (φ n)).norm_mul_exp_le z).trans (hC (φ n)))
  refine ⟨φ, G, hφ, ⟨differentiableOn_univ.mp hGd, isCylinderQuasiPeriodic_of_tendsto
    (fun n ↦ (hF (φ n)).2.1) fun z ↦ hconv.tendsto_at (mem_univ z),
    ⟨C, fun _ ⟨z, _, hz⟩ ↦ hz ▸ hG_pt z⟩⟩, ?_, hconv⟩
  rw [cylinderFockInfNorm_def]
  exact csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩ fun _ ⟨z, _, hz⟩ ↦ hz ▸ hG_pt z

/-! ### 6. Weyl Translation Operators and Reduction to `ν = 0` -/

/-- Raw Weyl translation `(cylinderWeylRaw α w F) z = exp (α z conj w - α/2 ‖w‖²) * F (z - w)`. -/
@[expose] def cylinderWeylRaw (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * z * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) * F (z - w)
theorem cylinderWeylRaw_def (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    cylinderWeylRaw α w F z =
      Complex.exp ((α : ℂ) * z * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) * F (z - w) := rfl
@[simp, grind =] theorem cylinderWeylRaw_apply (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    cylinderWeylRaw α w F z =
      Complex.exp ((α : ℂ) * z * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) * F (z - w) := rfl
/-- Covariance of Gaussian-weighted modulus under `cylinderWeylRaw`. -/
theorem norm_cylinderWeylRaw_mul_exp (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    ‖cylinderWeylRaw α w F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖F (z - w)‖ * Real.exp (-(α / 2) * ‖z - w‖ ^ 2) := by
  rw [cylinderWeylRaw_apply, norm_mul, Complex.norm_exp, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  congr 2
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
  ring
/-- `cylinderWeylRaw α w` maps `(α, ν)`-QP to `(α, ν - (α / π) * w.im)`-QP. -/
theorem isCylinderQuasiPeriodic_cylinderWeylRaw {α ν : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (w : ℂ) :
    IsCylinderQuasiPeriodic α (ν - (α / Real.pi) * w.im) (cylinderWeylRaw α w F) := fun z k ↦ by
  simp only [cylinderWeylRaw_apply]
  rw [show z + (k : ℂ) - w = (z - w) + (k : ℂ) by ring, hF (z - w) k, ← mul_assoc,
    ← Complex.exp_add, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
  congr 2
  have him : conj w - w = (-2 * w.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  have hcw : (α : ℂ) * k * (conj w - w) = 2 * π * I * k * (-((α : ℂ) / π) * w.im) := by
    rw [him]; push_cast; field_simp [Real.pi_ne_zero]
  push_cast; linear_combination hcw
private lemma isCylinderQuasiPeriodic_cylinderWeylRaw_of_eq {α ν ν' : ℝ} {F : ℂ → ℂ}
    (hF : IsCylinderQuasiPeriodic α ν F) (w : ℂ) (hν : ν - (α / Real.pi) * w.im = ν') :
    IsCylinderQuasiPeriodic α ν' (cylinderWeylRaw α w F) :=
  hν ▸ isCylinderQuasiPeriodic_cylinderWeylRaw hF w
private lemma cylinderWeylRaw_neg_comp {α : ℝ} (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    cylinderWeylRaw α (-w) (cylinderWeylRaw α w F) z = F z := by
  simp only [cylinderWeylRaw_apply, sub_neg_eq_add, add_sub_cancel_right, map_neg, norm_neg]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : (α : ℂ) * z * -conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ) +
      ((α : ℂ) * (z + w) * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have hcw : conj w * w = (‖w‖ ^ 2 : ℂ) := Complex.conj_mul' w
    push_cast; linear_combination (α : ℂ) * hcw
  rw [h0, Complex.exp_zero, one_mul]
private lemma sq_mul_exp_eq (α : ℝ) (a r : ℝ) :
    (a * Real.exp (-(α / 2) * r)) ^ 2 = Real.exp (-α * r) • a ^ 2 := by
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, smul_eq_mul,
    show (2 : ℝ) * (-(α / 2) * r) = -α * r by ring, mul_comm]
private lemma norm_sq_cylinderWeylRaw_mul_exp (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    Real.exp (-α * ‖z‖ ^ 2) • ‖cylinderWeylRaw α w F z‖ ^ 2 =
      Real.exp (-α * ‖z - w‖ ^ 2) • ‖F (z - w)‖ ^ 2 :=
  (sq_mul_exp_eq α _ _).symm.trans
    ((congrArg (· ^ 2) (norm_cylinderWeylRaw_mul_exp α w F z)).trans (sq_mul_exp_eq α _ _))
private lemma periodic_norm_sq_exp {α ν : ℝ} [Fact (0 < α)] (F : CylinderFockSpace α ν) :
    ∀ z : ℂ, (fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) • ‖F u‖ ^ 2) (z + 1) =
      Real.exp (-α * ‖z‖ ^ 2) • ‖F z‖ ^ 2 := fun z ↦ by
  have h1 := norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic z 1
  simpa only [Int.cast_one] using
    (sq_mul_exp_eq α _ _).symm.trans ((congrArg (· ^ 2) h1).trans (sq_mul_exp_eq α _ _))
private lemma memLp_cylinderWeylRaw {α ν : ℝ} [Fact (0 < α)] (w : ℂ)
    (F : CylinderFockSpace α ν) : MemLp (cylinderWeylRaw α w F) 2 (cylinderGaussianMeasure α) := by
  have hcont : Continuous (cylinderWeylRaw α w F) := by
    have := F.continuous; unfold cylinderWeylRaw; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    integrable_cylinderGaussianMeasure_iff]
  simp_rw [norm_sq_cylinderWeylRaw_mul_exp α w F, sub_eq_add_neg]
  exact (integrableOn_cylinderStrip_add_right_iff (periodic_norm_sq_exp F) (-w)).mpr
    ((integrable_cylinderGaussianMeasure_iff α).mp F.integrable_norm_sq)
private def cylinderWeylGeneralLI {α ν ν' : ℝ} [Fact (0 < α)] (w : ℂ)
    (hqp : ∀ F : CylinderFockSpace α ν, IsCylinderQuasiPeriodic α ν' (cylinderWeylRaw α w F)) :
    CylinderFockSpace α ν →ₗᵢ[ℂ] CylinderFockSpace α ν' where
  toFun F := CylinderFockSpace.ofEntire
    (by have := F.differentiable; unfold cylinderWeylRaw; fun_prop)
    (hqp F) (memLp_cylinderWeylRaw w F)
  map_add' F G := RKHS.ext fun z ↦ by
    simp [CylinderFockSpace.ofEntire_apply, cylinderWeylRaw_apply, mul_add]
  map_smul' c F := RKHS.ext fun z ↦ by
    simp only [CylinderFockSpace.ofEntire_apply, cylinderWeylRaw_apply, RingHom.id_apply,
      RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' F := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [CylinderFockSpace.norm_sq_eq_integral, CylinderFockSpace.norm_sq_eq_integral,
      integral_cylinderGaussianMeasure, integral_cylinderGaussianMeasure]
    have heq : (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) •
        ‖CylinderFockSpace.ofEntire
          (by have := F.differentiable; unfold cylinderWeylRaw; fun_prop)
          (hqp F) (memLp_cylinderWeylRaw w F) z‖ ^ 2) =
        fun z : ℂ ↦ (fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) • ‖F u‖ ^ 2) (z + (-w)) :=
      funext fun z ↦ by
        rw [CylinderFockSpace.ofEntire_apply, norm_sq_cylinderWeylRaw_mul_exp, sub_eq_add_neg]
    rw [heq]; exact integral_cylinderStrip_add_right
      (f := fun u : ℂ ↦ Real.exp (-α * ‖u‖ ^ 2) • ‖F u‖ ^ 2) (periodic_norm_sq_exp F) (-w)
private lemma cylinderWeylGeneralLI_apply {α ν ν' : ℝ} [Fact (0 < α)] (w : ℂ)
    (hqp : ∀ F : CylinderFockSpace α ν, IsCylinderQuasiPeriodic α ν' (cylinderWeylRaw α w F))
    (F : CylinderFockSpace α ν) (z : ℂ) :
    cylinderWeylGeneralLI w hqp F z = cylinderWeylRaw α w F z :=
  CylinderFockSpace.ofEntire_apply
    (by have := F.differentiable; unfold cylinderWeylRaw; fun_prop)
    (hqp F) (memLp_cylinderWeylRaw w F) z
private def cylinderWeylIso {α ν ν' : ℝ} [Fact (0 < α)] (w : ℂ)
    (hqp₁ : ∀ F : CylinderFockSpace α ν, IsCylinderQuasiPeriodic α ν' (cylinderWeylRaw α w F))
    (hqp₂ : ∀ G : CylinderFockSpace α ν', IsCylinderQuasiPeriodic α ν (cylinderWeylRaw α (-w) G)) :
    CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α ν' :=
  LinearIsometryEquiv.ofLinearIsometry
    (cylinderWeylGeneralLI w hqp₁) (cylinderWeylGeneralLI (-w) hqp₂)
    (LinearMap.ext fun G ↦ RKHS.ext fun z ↦ by
      change cylinderWeylGeneralLI w hqp₁ (cylinderWeylGeneralLI (-w) hqp₂ G) z = G z
      rw [cylinderWeylGeneralLI_apply, cylinderWeylRaw_apply, cylinderWeylGeneralLI_apply]
      simpa using cylinderWeylRaw_neg_comp (-w) G z)
    (LinearMap.ext fun F ↦ RKHS.ext fun z ↦ by
      change cylinderWeylGeneralLI (-w) hqp₂ (cylinderWeylGeneralLI w hqp₁ F) z = F z
      rw [cylinderWeylGeneralLI_apply, cylinderWeylRaw_apply, cylinderWeylGeneralLI_apply]
      exact cylinderWeylRaw_neg_comp w F z)
private lemma cylinderWeylIso_symm_apply {α ν ν' : ℝ} [Fact (0 < α)] (w : ℂ)
    (hqp₁ : ∀ F : CylinderFockSpace α ν, IsCylinderQuasiPeriodic α ν' (cylinderWeylRaw α w F))
    (hqp₂ : ∀ G : CylinderFockSpace α ν', IsCylinderQuasiPeriodic α ν (cylinderWeylRaw α (-w) G))
    (G : CylinderFockSpace α ν') (z : ℂ) :
    (cylinderWeylIso w hqp₁ hqp₂).symm G z = cylinderWeylRaw α (-w) G z :=
  cylinderWeylGeneralLI_apply (-w) hqp₂ G z
/-- Parameter-shifting unitary Weyl translation on `CylinderFockSpace`. -/
def cylinderWeylShift (α ν : ℝ) [Fact (0 < α)] (w : ℂ) :
    CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α (ν - (α / Real.pi) * w.im) :=
  cylinderWeylIso w (fun F ↦ isCylinderQuasiPeriodic_cylinderWeylRaw F.isCylinderQuasiPeriodic w)
    (fun G ↦ isCylinderQuasiPeriodic_cylinderWeylRaw_of_eq G.isCylinderQuasiPeriodic (-w) (by simp))
@[simp, grind =] theorem cylinderWeylShift_apply {α ν : ℝ} [Fact (0 < α)] (w : ℂ)
    (F : CylinderFockSpace α ν) (z : ℂ) :
    cylinderWeylShift α ν w F z = cylinderWeylRaw α w F z := cylinderWeylGeneralLI_apply w _ F z
@[simp, grind =] theorem cylinderWeylShift_symm_apply {α ν : ℝ} [Fact (0 < α)] (w : ℂ)
    (G : CylinderFockSpace α (ν - (α / Real.pi) * w.im)) (z : ℂ) :
    (cylinderWeylShift α ν w).symm G z = cylinderWeylRaw α (-w) G z :=
  cylinderWeylIso_symm_apply w _ _ G z
private lemma isCylinderQuasiPeriodic_cylinderWeylRaw_of_im {α ν : ℝ} [hα : Fact (0 < α)]
    {F : ℂ → ℂ} (hF : IsCylinderQuasiPeriodic α ν F) {w : ℂ}
    (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderQuasiPeriodic α ν (cylinderWeylRaw α w F) := by
  obtain ⟨m, hm⟩ := hw; have hqp := isCylinderQuasiPeriodic_cylinderWeylRaw hF w
  intro z k; rw [hqp z k]; congr 1
  have hval : (ν - (α / π) * w.im : ℝ) = ν - m := by
    rw [hm]; field_simp [hα.out.ne', Real.pi_pos.ne']
  rw [hval, show 2 * π * I * (k : ℂ) * ((ν - m : ℝ) : ℂ) + (α / 2 : ℂ) * (k : ℂ) ^ 2 +
      (α : ℂ) * z * k =
      (2 * π * I * (k : ℂ) * ν + (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * k) +
        (-(k * m : ℤ) : ℤ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- Unitary Weyl translation `T_w` on `CylinderFockSpace α ν` for `w.im ∈ (π / α) * ℤ`. -/
def cylinderWeyl (α ν : ℝ) [Fact (0 < α)] (w : ℂ)
    (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α ν :=
  cylinderWeylIso w
    (fun F ↦ isCylinderQuasiPeriodic_cylinderWeylRaw_of_im F.isCylinderQuasiPeriodic hw)
    (fun G ↦ isCylinderQuasiPeriodic_cylinderWeylRaw_of_im G.isCylinderQuasiPeriodic
      (let ⟨m, hm⟩ := hw; ⟨-m, by simp [hm]⟩))
@[simp, grind =] theorem cylinderWeyl_apply {α ν : ℝ} [Fact (0 < α)] {w : ℂ}
    (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) (F : CylinderFockSpace α ν) (z : ℂ) :
    cylinderWeyl α ν w hw F z = cylinderWeylRaw α w F z := cylinderWeylGeneralLI_apply w _ F z
@[simp, grind =] theorem cylinderWeyl_symm_apply {α ν : ℝ} [Fact (0 < α)] {w : ℂ}
    (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) (G : CylinderFockSpace α ν) (z : ℂ) :
    (cylinderWeyl α ν w hw).symm G z = cylinderWeylRaw α (-w) G z :=
  cylinderWeylIso_symm_apply w _ _ G z
/-- Unitary equivalence `CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α 0` via vertical shift. -/
def nuZeroEquiv (α ν : ℝ) [hα : Fact (0 < α)] :
    CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α 0 :=
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  have hw₀ : ν - (α / Real.pi) * w₀.im = 0 := by
    simp only [w₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]; field_simp [hα.out.ne', Real.pi_pos.ne']; ring
  cylinderWeylIso w₀
    (fun F ↦ isCylinderQuasiPeriodic_cylinderWeylRaw_of_eq F.isCylinderQuasiPeriodic w₀ hw₀)
    (fun G ↦ isCylinderQuasiPeriodic_cylinderWeylRaw_of_eq G.isCylinderQuasiPeriodic (-w₀)
      (by simp [← hw₀]))
@[simp, grind =] theorem nuZeroEquiv_apply {α ν : ℝ} [Fact (0 < α)]
    (F : CylinderFockSpace α ν) (z : ℂ) :
    nuZeroEquiv α ν F z = cylinderWeylRaw α (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) F z :=
  cylinderWeylGeneralLI_apply (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) _ F z
@[simp, grind =] theorem nuZeroEquiv_symm_apply {α ν : ℝ} [Fact (0 < α)]
    (G : CylinderFockSpace α 0) (z : ℂ) :
    (nuZeroEquiv α ν).symm G z =
      cylinderWeylRaw α (-(((ν * Real.pi / α : ℝ) : ℂ) * Complex.I)) G z :=
  cylinderWeylIso_symm_apply (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) _ _ G z
/-- Coherent-state covariance `T_w k̃_z = exp (i α Im(conj w * z)) • k̃_{z + w}`. -/
theorem cylinderWeylShift_cylinderFockNormKernel {α ν : ℝ} [Fact (0 < α)] (w z : ℂ) :
    cylinderWeylShift α ν w (cylinderFockNormKernel α ν z) =
      Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ)) •
        cylinderFockNormKernel α (ν - (α / Real.pi) * w.im) (z + w) := by
  let c : ℂ := Complex.exp (-(α : ℂ) * conj z * w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hker : cylinderWeylShift α ν w (cylinderFockKernel α ν z) =
      c • cylinderFockKernel α (ν - (α / Real.pi) * w.im) (z + w) := by
    refine ext_inner_right ℂ fun G ↦ ?_
    rw [inner_smul_left, inner_cylinderFockKernel_left,
      (cylinderWeylShift α ν w).inner_map_eq_flip, inner_cylinderFockKernel_left,
      cylinderWeylShift_symm_apply, cylinderWeylRaw_apply]
    simp only [c, ← Complex.exp_conj, map_sub, map_mul, map_neg, Complex.conj_ofReal,
      RCLike.conj_conj, norm_neg, sub_neg_eq_add]; congr 2; ring
  have hnorm_ker : ‖cylinderFockKernel α ν z‖ =
      ‖c‖ * ‖cylinderFockKernel α (ν - (α / Real.pi) * w.im) (z + w)‖ := by
    rw [← (cylinderWeylShift α ν w).norm_map, hker, norm_smul]
  have hc_div : c / (‖c‖ : ℂ) =
      Complex.exp (Complex.I * (α : ℂ) * ((starRingEnd ℂ w * z).im : ℂ)) := by
    dsimp only [c]; rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]; congr 1
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, sub_self, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero]
    · simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, Complex.neg_im, Complex.neg_re,
        Complex.mul_re, Complex.conj_im, Complex.conj_re]; ring
  rw [cylinderFockNormKernel_def, cylinderFockNormKernel_def, RKHS.normKerFun_eq_smul,
    RKHS.normKerFun_eq_smul, ← cylinderFockKernel_def, ← cylinderFockKernel_def, map_smul,
    hker, smul_smul, smul_smul, hnorm_ker]
  congr 1; rw [← hc_div, div_eq_mul_inv]
  simp only [Complex.coe_algebraMap, Complex.ofReal_mul, mul_inv]; ring

end Papers.arxiv_2412_21094
