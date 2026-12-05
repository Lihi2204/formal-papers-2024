module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Quasi-Periodic $L^2$ Spaces, Periodization, and Theta Gabor Systems

Formalizes $L^2_\nu(0, 1)$, its orthonormal exponential basis, the periodization operator
$\Sigma_\nu$ from $W(L^\infty, \ell^1)$ and Feichtinger's algebra $S_0(\mathbb{R})$, inner-product
pairing with $L^2(\mathbb{R})$, dense range of $\Sigma_\nu$, and the Poisson summation identity for
$\Sigma_\nu(\pi(x, \xi) g_0)$ via the Jacobi theta function with characteristics.

## Main declarations

- `IsQuasiPeriodic`, `isQuasiPeriodic_def`, `isQuasiPeriodic_iff`, `quasiPeriodicExtend`,
  `quasiPeriodicExtend_def`, `quasiPeriodicExtend_apply`, `isQuasiPeriodic_quasiPeriodicExtend`,
  `quasiPeriodicExtend_of_mem_Ico`, `quasiPeriodicExtend_eq_self_of_isQuasiPeriodic`
- `QuasiPeriodicL2`, `toIcoLp_injective`, `toIcoLpLinearMap`, `toIcoLpEquiv`,
  `quasiPeriodicL2_coe_apply`, `isQuasiPeriodic_coe`, `coeFn_coe_Ico`, `memLp_Ico_coe`,
  `aestronglyMeasurable_coe`, `ofQuasiPeriodic`, `coeFn_ofQuasiPeriodic_Ico`,
  `coeFn_ofQuasiPeriodic`, `QuasiPeriodicL2.ext_ae_Ico`, `norm_sq_eq_integral_Ico`,
  `inner_eq_integral_Ico`, `quasiPeriodicL2EquivUnitAddCircle`,
  `coeFn_quasiPeriodicL2EquivUnitAddCircle_symm`
- `quasiPeriodicMode`, `coeFn_quasiPeriodicMode_Ico`, `coeFn_quasiPeriodicMode`,
  `quasiPeriodicL2EquivUnitAddCircle_symm_fourierBasis`, `quasiPeriodicModeBasis`,
  `quasiPeriodicModeBasis_apply`
- `periodizeQuasi`, `periodizeQuasi_def`, `periodizeQuasi_apply`, `isQuasiPeriodic_periodizeQuasi`,
  `memLp_Ico_periodizeQuasi`, `periodizeQuasiLp`, `coeFn_periodizeQuasiLp_Ico`,
  `coeFn_periodizeQuasiLp`, `Gabor.MemWienerShiftSpace.timeFreqShift`, `MemFeichtingerAlgebra`,
  `memFeichtingerAlgebra_def`, `memFeichtingerAlgebra_iff`,
  `MemFeichtingerAlgebra.exists_ae_eq_memWienerShiftSpace`, `inner_periodizeQuasiLp_eq_integral`,
  `inner_periodizeQuasiLp_timeFreqShiftFun_eq_integral`,
  `approx_quasiPeriodicMode_periodizeQuasiLp`, `denseRange_periodizeQuasiLp`,
  `dense_periodizeQuasiLp_memFeichtingerAlgebra`
- `jacobiThetaChar`, `jacobiThetaChar_def`, `jacobiThetaChar_apply`,
  `jacobiThetaChar_eq_mul_jacobiTheta₂`, `periodizeQuasi_timeFreqShiftFun_gaussianWindow`,
  `thetaGaborFamily`, `thetaGaborFamily_def`, `coeFn_thetaGaborFamily`,
  `inner_thetaGaborFamily_eq_integral`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
quasi-periodicity condition (Eq. (1.3)), theta-Gabor system (Eqs. (1.2), (1.11)),
STFT pairing identity (Eq. (1.9)), and classical Jacobi theta function (Eq. (2.2)).
-/

public noncomputable section

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Papers.arxiv_2412_21094

/-! ### Partition, measure, and unimodular exponential helpers -/

private lemma iUnion_Ico_int : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial,
    fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k _; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma setLIntegral_Ico_int_shift (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre, ← (measurePreserving_add_right (volume : Measure ℝ)
    (k : ℝ)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) f]

private lemma sub_floor_mem_Ico (t : ℝ) : t - (⌊t⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩

private lemma norm_exp_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
    ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable fun m ↦ by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico

private lemma quasiMeasurePreserving_sub_floor :
    QuasiMeasurePreserving (fun t : ℝ ↦ t - (⌊t⌋ : ℝ)) volume
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun t : ℝ ↦ t - (⌊t⌋ : ℝ)) :=
    measurable_id.sub (measurable_from_top.comp measurable_floor_real)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hpre : (fun t : ℝ ↦ t - (⌊t⌋ : ℝ)) ⁻¹' s =
      ⋃ k : ℤ, (fun t : ℝ ↦ t - (k : ℝ)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1) := by
    ext t; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun ht ↦ ⟨⌊t⌋, ht, sub_floor_mem_Ico t⟩, ?_⟩
    rintro ⟨k, hts, htk⟩
    have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [htk.1], by linarith [htk.2]⟩
    simpa only [hfl] using hts
  rw [hpre]
  refine measure_iUnion_null fun k ↦ ?_
  rw [(measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).measure_preimage
    (hs.inter measurableSet_Ico).nullMeasurableSet]
  simpa only [Measure.restrict_apply hs] using hs0

private lemma isFiniteMeasure_Ico : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top⟩

private lemma isProbabilityMeasure_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-! ### 1. Quasi-periodicity on `ℝ` -/

/-- A function `f : ℝ → ℂ` is `ν`-quasi-periodic if `f (t + k) = exp (2π i k ν) * f t`
for all `t : ℝ` and `k : ℤ`. -/
def IsQuasiPeriodic (ν : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), f (t + k) = Complex.exp (2 * Real.pi * Complex.I * k * ν) * f t

/-- Definitional equation for `Gabor.IsQuasiPeriodic`. -/
theorem isQuasiPeriodic_def (ν : ℝ) (f : ℝ → ℂ) : IsQuasiPeriodic ν f =
    (∀ (t : ℝ) (k : ℤ), f (t + k) = Complex.exp (2 * Real.pi * Complex.I * k * ν) * f t) := by
  rfl

/-- Characterization of `Gabor.IsQuasiPeriodic`. -/
@[simp, grind =]
theorem isQuasiPeriodic_iff {ν : ℝ} {f : ℝ → ℂ} : IsQuasiPeriodic ν f ↔
    ∀ (t : ℝ) (k : ℤ), f (t + k) = Complex.exp (2 * Real.pi * Complex.I * k * ν) * f t := by
  rfl

private lemma IsQuasiPeriodic.norm_add_int {ν : ℝ} {f : ℝ → ℂ} (hf : IsQuasiPeriodic ν f)
    (t : ℝ) (k : ℤ) : ‖f (t + k)‖ = ‖f t‖ := by
  rw [hf t k, norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, one_mul]

/-- The unique `ν`-quasi-periodic extension of a function `g : ℝ → ℂ` from `[0, 1)` to `ℝ`:
`quasiPeriodicExtend ν g t = exp (2π i ⌊t⌋ ν) * g (t - ⌊t⌋)`. -/
def quasiPeriodicExtend (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * ν) * g (t - ⌊t⌋)

/-- Definitional equation for `Gabor.quasiPeriodicExtend`. -/
theorem quasiPeriodicExtend_def (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : quasiPeriodicExtend ν g t =
    Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * ν) * g (t - ⌊t⌋) := by rfl

/-- Pointwise evaluation of `Gabor.quasiPeriodicExtend`. -/
@[simp, grind =]
theorem quasiPeriodicExtend_apply (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : quasiPeriodicExtend ν g t =
    Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * ν) * g (t - ⌊t⌋) := by rfl

/-- Every `quasiPeriodicExtend ν g` satisfies `IsQuasiPeriodic ν`. -/
theorem isQuasiPeriodic_quasiPeriodicExtend (ν : ℝ) (g : ℝ → ℂ) :
    IsQuasiPeriodic ν (quasiPeriodicExtend ν g) := by
  intro t k; simp only [quasiPeriodicExtend_apply, Int.floor_add_intCast, Int.cast_add]
  rw [show t + (k : ℝ) - ((⌊t⌋ : ℝ) + (k : ℝ)) = t - (⌊t⌋ : ℝ) by ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((⌊t⌋ : ℂ) + (k : ℂ)) * (ν : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ν : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (⌊t⌋ : ℂ) * (ν : ℂ) by ring,
    Complex.exp_add, mul_assoc]

/-- On `[0, 1)`, `quasiPeriodicExtend ν g` agrees pointwise with `g`. -/
theorem quasiPeriodicExtend_of_mem_Ico (ν : ℝ) (g : ℝ → ℂ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : quasiPeriodicExtend ν g t = g t := by
  rw [quasiPeriodicExtend_apply, Int.floor_eq_zero_iff.mpr ht]; simp

/-- Any `ν`-quasi-periodic function equals the quasi-periodic extension of itself. -/
theorem quasiPeriodicExtend_eq_self_of_isQuasiPeriodic {ν : ℝ} {f : ℝ → ℂ}
    (hf : IsQuasiPeriodic ν f) (t : ℝ) : quasiPeriodicExtend ν f t = f t := by
  rw [quasiPeriodicExtend_apply]
  have h := hf (t - (⌊t⌋ : ℝ)) ⌊t⌋
  rw [sub_add_cancel] at h
  exact h.symm

private lemma quasiPeriodicExtend_ae_eq_of_ae_eq_Ico (ν : ℝ) {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g₂) :
    quasiPeriodicExtend ν g₁ =ᵐ[volume] quasiPeriodicExtend ν g₂ := by
  filter_upwards [quasiMeasurePreserving_sub_floor.ae_eq_comp h] with t ht
  simp only [quasiPeriodicExtend_apply]; exact congrArg _ ht

private lemma aestronglyMeasurable_quasiPeriodicExtend (ν : ℝ) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    AEStronglyMeasurable (quasiPeriodicExtend ν g) volume := by
  have hexp : Measurable (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ⌊t⌋ * ν)) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_from_top.comp measurable_floor_real)).mul measurable_const)
  exact (hexp.aestronglyMeasurable.mul
    (hg.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_floor)).congr
    (.of_forall fun t ↦ (quasiPeriodicExtend_apply ν g t).symm)

/-! ### 2. Hilbert space `QuasiPeriodicL2 (ν : ℝ)` -/

/-- The Hilbert space `L²_ν(0, 1)` of measurable `ν`-quasi-periodic functions `ℝ → ℂ`
whose restrictions to `[0, 1)` are square-integrable, represented canonically by their `L²([0, 1))`
classes. -/
@[ext]
structure QuasiPeriodicL2 (ν : ℝ) where
  /-- Underlying `L²([0, 1), ℂ)` equivalence class. -/
  toIcoLp : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))

section QuasiPeriodicL2Instances

variable {ν : ℝ}

/-- Injectivity of the projection `QuasiPeriodicL2.toIcoLp`. -/
theorem toIcoLp_injective (ν : ℝ) :
    Function.Injective (QuasiPeriodicL2.toIcoLp :
      QuasiPeriodicL2 ν → Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
  fun _ _ h ↦ QuasiPeriodicL2.ext h

/-- Zero element of `QuasiPeriodicL2 ν`. -/
instance : Zero (QuasiPeriodicL2 ν) := ⟨⟨0⟩⟩
/-- Addition on `QuasiPeriodicL2 ν`. -/
instance : Add (QuasiPeriodicL2 ν) := ⟨fun f g ↦ ⟨f.toIcoLp + g.toIcoLp⟩⟩
/-- Negation on `QuasiPeriodicL2 ν`. -/
instance : Neg (QuasiPeriodicL2 ν) := ⟨fun f ↦ ⟨-f.toIcoLp⟩⟩
/-- Subtraction on `QuasiPeriodicL2 ν`. -/
instance : Sub (QuasiPeriodicL2 ν) := ⟨fun f g ↦ ⟨f.toIcoLp - g.toIcoLp⟩⟩
/-- Natural scalar multiplication on `QuasiPeriodicL2 ν`. -/
instance : SMul ℕ (QuasiPeriodicL2 ν) := ⟨fun n f ↦ ⟨n • f.toIcoLp⟩⟩
/-- Integer scalar multiplication on `QuasiPeriodicL2 ν`. -/
instance : SMul ℤ (QuasiPeriodicL2 ν) := ⟨fun n f ↦ ⟨n • f.toIcoLp⟩⟩
/-- Complex scalar multiplication on `QuasiPeriodicL2 ν`. -/
instance : SMul ℂ (QuasiPeriodicL2 ν) := ⟨fun c f ↦ ⟨c • f.toIcoLp⟩⟩

@[simp] theorem toIcoLp_zero : (0 : QuasiPeriodicL2 ν).toIcoLp = 0 := by rfl
@[simp] theorem toIcoLp_add (f g : QuasiPeriodicL2 ν) :
    (f + g).toIcoLp = f.toIcoLp + g.toIcoLp := by rfl
@[simp] theorem toIcoLp_neg (f : QuasiPeriodicL2 ν) : (-f).toIcoLp = -f.toIcoLp := by rfl
@[simp] theorem toIcoLp_sub (f g : QuasiPeriodicL2 ν) :
    (f - g).toIcoLp = f.toIcoLp - g.toIcoLp := by rfl
@[simp] theorem toIcoLp_smul (c : ℂ) (f : QuasiPeriodicL2 ν) :
    (c • f).toIcoLp = c • f.toIcoLp := by rfl

/-- Additive commutative group structure on `QuasiPeriodicL2 ν`. -/
instance : AddCommGroup (QuasiPeriodicL2 ν) :=
  fast_instance% (toIcoLp_injective ν).addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) fun _ _ ↦ by rfl

/-- Complex module structure on `QuasiPeriodicL2 ν`. -/
instance : Module ℂ (QuasiPeriodicL2 ν) :=
  fast_instance% (toIcoLp_injective ν).module ℂ
    { toFun := QuasiPeriodicL2.toIcoLp, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    fun _ _ ↦ by rfl

/-- Underlying `ℂ`-linear map `QuasiPeriodicL2 ν →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ico 0 1))`. -/
@[expose] def toIcoLpLinearMap (ν : ℝ) :
    QuasiPeriodicL2 ν →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) where
  toFun := QuasiPeriodicL2.toIcoLp
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Normed additive commutative group structure on `QuasiPeriodicL2 ν` induced from `L²([0, 1))`. -/
instance : NormedAddCommGroup (QuasiPeriodicL2 ν) :=
  fast_instance% NormedAddCommGroup.induced (QuasiPeriodicL2 ν)
    (Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (toIcoLpLinearMap ν)
    (fun _ _ h ↦ toIcoLp_injective ν h)

@[simp] theorem norm_toIcoLp (f : QuasiPeriodicL2 ν) : ‖f.toIcoLp‖ = ‖f‖ := by rfl

/-- Complex normed space structure on `QuasiPeriodicL2 ν`. -/
instance : NormedSpace ℂ (QuasiPeriodicL2 ν) where
  norm_smul_le c f := by simpa only [← norm_toIcoLp, toIcoLp_smul] using norm_smul_le c f.toIcoLp

/-- Complex inner product space structure on `QuasiPeriodicL2 ν`. -/
instance : InnerProductSpace ℂ (QuasiPeriodicL2 ν) where
  inner f g := ⟪f.toIcoLp, g.toIcoLp⟫_ℂ
  norm_sq_eq_re_inner f := by
    simpa only [← norm_toIcoLp] using norm_sq_eq_re_inner (𝕜 := ℂ) f.toIcoLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) f.toIcoLp g.toIcoLp
  add_left f g h := by
    simpa only [toIcoLp_add] using inner_add_left (𝕜 := ℂ) f.toIcoLp g.toIcoLp h.toIcoLp
  smul_left f g c := by
    simpa only [toIcoLp_smul] using inner_smul_left (𝕜 := ℂ) f.toIcoLp g.toIcoLp c

@[simp] theorem inner_toIcoLp (f g : QuasiPeriodicL2 ν) :
    ⟪f.toIcoLp, g.toIcoLp⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

/-- Unitary identification `QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ico 0 1))`. -/
def toIcoLpEquiv (ν : ℝ) :
    QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) where
  toLinearMap := toIcoLpLinearMap ν
  invFun x := ⟨x⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  norm_map' _ := by rfl

@[simp] theorem toIcoLpEquiv_apply (f : QuasiPeriodicL2 ν) :
    toIcoLpEquiv ν f = f.toIcoLp := by rfl
@[simp] theorem toIcoLpEquiv_symm_apply (x : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (toIcoLpEquiv ν).symm x = ⟨x⟩ := by rfl

/-- Completeness of `QuasiPeriodicL2 ν` as a Hilbert space. -/
instance : CompleteSpace (QuasiPeriodicL2 ν) :=
  (toIcoLpEquiv ν).toIsometryEquiv.completeSpace

/-- Nontriviality of `QuasiPeriodicL2 ν`. -/
instance : Nontrivial (QuasiPeriodicL2 ν) := by
  have := isProbabilityMeasure_Ico
  refine ⟨⟨Lp.const 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) (1 : ℂ)⟩, 0, fun h ↦ ?_⟩
  have hn := congrArg (fun u : QuasiPeriodicL2 ν ↦ ‖u‖) h
  rw [← norm_toIcoLp, ← norm_toIcoLp, toIcoLp_zero, norm_zero,
    Lp.norm_const' (p := (2 : ℝ≥0∞)) (c := (1 : ℂ))
      (μ := volume.restrict (Set.Ico (0 : ℝ) 1)) (by norm_num) ENNReal.ofNat_ne_top] at hn
  simp at hn

/-- Coercion of `f : QuasiPeriodicL2 ν` to `ℝ → ℂ` via `quasiPeriodicExtend ν f.toIcoLp`. -/
instance : CoeFun (QuasiPeriodicL2 ν) (fun _ ↦ ℝ → ℂ) where
  coe f := quasiPeriodicExtend ν f.toIcoLp

/-- Pointwise evaluation formula for the function coercion of `f : QuasiPeriodicL2 ν`. -/
theorem quasiPeriodicL2_coe_apply (f : QuasiPeriodicL2 ν) (t : ℝ) :
    (f : ℝ → ℂ) t = quasiPeriodicExtend ν f.toIcoLp t := by rfl

/-- Every element of `QuasiPeriodicL2 ν` coerces to a `ν`-quasi-periodic function on `ℝ`. -/
theorem isQuasiPeriodic_coe (f : QuasiPeriodicL2 ν) : IsQuasiPeriodic ν f :=
  isQuasiPeriodic_quasiPeriodicExtend ν f.toIcoLp

/-- On `[0, 1)`, the coerced function `(f : ℝ → ℂ)` agrees a.e. with `f.toIcoLp`. -/
theorem coeFn_coe_Ico (f : QuasiPeriodicL2 ν) :
    (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] f.toIcoLp :=
  ae_restrict_of_forall_mem measurableSet_Ico fun _ ht ↦
    quasiPeriodicExtend_of_mem_Ico ν f.toIcoLp ht

/-- Every element of `QuasiPeriodicL2 ν` coerces to a function in `L²([0, 1), ℂ)`. -/
theorem memLp_Ico_coe (f : QuasiPeriodicL2 ν) :
    MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (Lp.memLp f.toIcoLp).ae_eq (coeFn_coe_Ico f).symm

/-- Every element of `QuasiPeriodicL2 ν` coerces to an `AEStronglyMeasurable` function on `ℝ`. -/
theorem aestronglyMeasurable_coe (f : QuasiPeriodicL2 ν) :
    AEStronglyMeasurable (f : ℝ → ℂ) volume :=
  aestronglyMeasurable_quasiPeriodicExtend ν (Lp.aestronglyMeasurable f.toIcoLp)

/-- Construct an element of `QuasiPeriodicL2 ν` from a `ν`-quasi-periodic function in
`L²([0, 1), ℂ)`. -/
def ofQuasiPeriodic {f : ℝ → ℂ} (hqp : IsQuasiPeriodic ν f)
    (hmem : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) : QuasiPeriodicL2 ν :=
  ⟨(hmem.ae_eq (.of_forall fun t ↦
    (quasiPeriodicExtend_eq_self_of_isQuasiPeriodic hqp t).symm)).toLp
    (quasiPeriodicExtend ν f)⟩

@[simp]
theorem ofQuasiPeriodic_toIcoLp {f : ℝ → ℂ} (hqp : IsQuasiPeriodic ν f)
    (hmem : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (ofQuasiPeriodic hqp hmem).toIcoLp = hmem.toLp f := by
  apply Lp.ext
  have hmem' := hmem.ae_eq
    (.of_forall fun t ↦ (quasiPeriodicExtend_eq_self_of_isQuasiPeriodic hqp t).symm)
  filter_upwards [hmem'.coeFn_toLp, hmem.coeFn_toLp] with t h1 h2
  rw [ofQuasiPeriodic, h1, quasiPeriodicExtend_eq_self_of_isQuasiPeriodic hqp t, h2]

/-- The function coercion of `ofQuasiPeriodic hqp hmem` agrees a.e. on `[0, 1)` with `f`. -/
theorem coeFn_ofQuasiPeriodic_Ico {f : ℝ → ℂ} (hqp : IsQuasiPeriodic ν f)
    (hmem : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (ofQuasiPeriodic hqp hmem : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] f := by
  filter_upwards [coeFn_coe_Ico (ofQuasiPeriodic hqp hmem), hmem.coeFn_toLp] with t h1 h2
  rw [h1, ofQuasiPeriodic_toIcoLp, h2]

/-- The function coercion of `ofQuasiPeriodic hqp hmem` agrees a.e. on `ℝ` with `f`. -/
theorem coeFn_ofQuasiPeriodic {f : ℝ → ℂ} (hqp : IsQuasiPeriodic ν f)
    (hmem : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (ofQuasiPeriodic hqp hmem : ℝ → ℂ) =ᵐ[volume] f := by
  have hIco : ((ofQuasiPeriodic hqp hmem).toIcoLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico 0 1)] f :=
    by rw [ofQuasiPeriodic_toIcoLp]; exact hmem.coeFn_toLp
  exact (quasiPeriodicExtend_ae_eq_of_ae_eq_Ico ν hIco).trans
    (.of_forall fun t ↦ quasiPeriodicExtend_eq_self_of_isQuasiPeriodic hqp t)

/-- Two elements of `QuasiPeriodicL2 ν` whose function coercions agree a.e. on `[0, 1)` are
equal. -/
theorem QuasiPeriodicL2.ext_ae_Ico {f g : QuasiPeriodicL2 ν}
    (h : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g) : f = g :=
  QuasiPeriodicL2.ext (Lp.ext ((coeFn_coe_Ico f).symm.trans (h.trans (coeFn_coe_Ico g))))

/-- Squared norm formula `‖f‖ ^ 2 = ∫ t in Ico 0 1, ‖f t‖ ^ 2` for `f : QuasiPeriodicL2 ν`. -/
theorem norm_sq_eq_integral_Ico (f : QuasiPeriodicL2 ν) :
    ‖f‖ ^ 2 = ∫ t in Set.Ico (0 : ℝ) 1, ‖f t‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← inner_toIcoLp, L2.inner_def,
    ← integral_re (L2.integrable_inner f.toIcoLp f.toIcoLp)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coe_Ico f] with t ht
  rw [← ht, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- Inner product formula `⟪f, g⟫_ℂ = ∫ t in Ico 0 1, conj (f t) * g t` for
`f, g : QuasiPeriodicL2 ν`. -/
theorem inner_eq_integral_Ico (f g : QuasiPeriodicL2 ν) :
    ⟪f, g⟫_ℂ = ∫ t in Set.Ico (0 : ℝ) 1, conj (f t) * g t := by
  rw [← inner_toIcoLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coe_Ico f, coeFn_coe_Ico g] with t hf hg
  rw [← hf, ← hg, RCLike.inner_apply, starRingEnd_apply, mul_comm]

end QuasiPeriodicL2Instances

section UnitAddCircleEquiv

private def icoModSymbol (b : ℝ) : Lp ℂ ∞ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (memLp_top_of_bound (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))).aestronglyMeasurable
    1 (.of_forall fun x ↦ (norm_exp_two_pi_I_mul b x).le)).toLp
    (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)))

private lemma coeFn_icoModSymbol (b : ℝ) :
    (⇑(icoModSymbol b) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) := MemLp.coeFn_toLp _

private lemma icoModSymbol_comp_cancel (b₁ b₂ : ℝ) (h : b₁ + b₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (icoModSymbol b₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (icoModSymbol b₂) = ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(icoModSymbol b₁ * icoModSymbol b₂) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (icoModSymbol b₁) (icoModSymbol b₂), coeFn_icoModSymbol b₁,
      coeFn_icoModSymbol b₂] with x hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (b₁ : ℂ) * (x : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b₂ : ℂ) * (x : ℂ) = 0 by
          have : (b₁ : ℂ) + (b₂ : ℂ) = 0 := by exact_mod_cast h
          linear_combination 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * this, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

private def icoModulateEquiv (b : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (icoModSymbol b)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_icoModSymbol b).mono fun x hx ↦ by rw [hx, norm_exp_two_pi_I_mul]) }
    (Lp.multiplicationOperator (E := ℂ) (icoModSymbol (-b))).toLinearMap
    (LinearMap.ext fun f ↦ by
      simpa using congrFun (congrArg DFunLike.coe
        (icoModSymbol_comp_cancel b (-b) (add_neg_cancel b))) f)
    (LinearMap.ext fun f ↦ by
      simpa using congrFun (congrArg DFunLike.coe
        (icoModSymbol_comp_cancel (-b) b (neg_add_cancel b))) f)

private lemma coeFn_icoModulateEquiv (b : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    (⇑(icoModulateEquiv b f) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) * f x := by
  filter_upwards [Lp.multiplicationOperator_ae (icoModSymbol b) f,
    coeFn_icoModSymbol b] with x hx hu
  simpa only [icoModulateEquiv, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, smul_eq_mul, hu] using hx

private lemma measurePreserving_mk_Ico :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  have hmp := UnitAddCircle.measurePreserving_mk 0
  rwa [zero_add, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
    AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hmp

private lemma measurePreserving_equivIco_unitAddCircle :
    MeasurePreserving (fun x : UnitAddCircle ↦ (AddCircle.equivIco 1 0 x : ℝ))
      (AddCircle.haarAddCircle (T := (1 : ℝ))) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hg_meas : Measurable (fun x : UnitAddCircle ↦ (AddCircle.equivIco 1 0 x : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  refine ⟨hg_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hg_meas hs,
    show ((fun x : UnitAddCircle ↦ (AddCircle.equivIco 1 0 x : ℝ)) ⁻¹' s) =
      (fun x : UnitAddCircle ↦ (AddCircle.equivIco 1 0 x : ℝ)) ⁻¹' s from rfl,
    ← measurePreserving_mk_Ico.measure_preimage (hg_meas hs).nullMeasurableSet,
    Measure.restrict_apply ((AddCircle.measurable_mk' : Measurable ((↑) : ℝ → UnitAddCircle))
      (hg_meas hs)), Measure.restrict_apply hs]
  congr 1; ext t; simp only [mem_inter_iff, mem_preimage]
  exact and_congr_left fun ht ↦ by
    rw [AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using ht)]

private def unitAddCircleEquivIco :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_mk_Ico
    measurePreserving_equivIco_unitAddCircle (.of_forall fun _ ↦ AddCircle.coe_equivIco)

/-- Unitary equivalence `QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))`
mapping `f` to the periodic function `t ↦ exp (-2π i ν t) * f t` on the unit circle. -/
def quasiPeriodicL2EquivUnitAddCircle (ν : ℝ) :
    QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  (toIcoLpEquiv ν).trans ((icoModulateEquiv (-ν)).trans unitAddCircleEquivIco.symm)

/-- Almost-everywhere evaluation on `[0, 1)` of `(quasiPeriodicL2EquivUnitAddCircle ν).symm`. -/
theorem coeFn_quasiPeriodicL2EquivUnitAddCircle_symm (ν : ℝ)
    (φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) :
    (⇑((quasiPeriodicL2EquivUnitAddCircle ν).symm φ) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico 0 1)]
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ν * t) * φ (t : UnitAddCircle) := by
  have hsymm : (icoModulateEquiv (-ν)).symm = icoModulateEquiv ν :=
    LinearIsometryEquiv.ext fun u ↦ (icoModulateEquiv (-ν)).injective (by
      apply Lp.ext
      filter_upwards [coeFn_icoModulateEquiv (-ν) (icoModulateEquiv ν u),
        coeFn_icoModulateEquiv ν u] with x h1 h2
      rw [h1, h2, ← mul_assoc, ← Complex.exp_add, LinearIsometryEquiv.apply_symm_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-ν : ℝ) : ℂ) * (x : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) * (x : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul])
  have hcomp : ((quasiPeriodicL2EquivUnitAddCircle ν).symm φ).toIcoLp =
      icoModulateEquiv ν (unitAddCircleEquivIco φ) := by
    change ((toIcoLpEquiv ν).symm ((icoModulateEquiv (-ν)).symm
      (unitAddCircleEquivIco.symm.symm φ))).toIcoLp = _
    rw [toIcoLpEquiv_symm_apply, LinearIsometryEquiv.symm_symm, hsymm]
  filter_upwards [coeFn_coe_Ico ((quasiPeriodicL2EquivUnitAddCircle ν).symm φ),
    coeFn_icoModulateEquiv ν (unitAddCircleEquivIco φ),
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_mk_Ico
      measurePreserving_equivIco_unitAddCircle (.of_forall fun _ ↦ AddCircle.coe_equivIco) φ]
    with t ht1 ht2 ht3
  rw [ht1, hcomp, ht2]
  exact congrArg _ (by simpa only [unitAddCircleEquivIco, Function.comp_apply] using ht3)

end UnitAddCircleEquiv

/-! ### 3. Orthonormal exponential basis `{e_{k, ν}(t) = e^{2π i (ν + k) t}}` -/

private lemma isQuasiPeriodic_modeFun (ν : ℝ) (k : ℤ) :
    IsQuasiPeriodic ν (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)) := by
  intro t m; dsimp only
  have hm : Complex.exp (2 * Real.pi * Complex.I * (k * m : ℤ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k * m : ℤ) : ℂ) =
      ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I (k * m)
  rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + (ν : ℂ)) *
      ((t + (m : ℝ) : ℝ) : ℂ) = (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ν : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + (ν : ℂ)) * (t : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * ((k * m : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, hm, mul_one]

private lemma memLp_Ico_modeFun (ν : ℝ) (k : ℤ) :
    MemLp (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)) 2
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ico
  exact MemLp.of_bound (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)).aestronglyMeasurable 1
    (.of_forall fun t ↦ by simpa only [Complex.ofReal_add, Complex.ofReal_intCast] using
      (norm_exp_two_pi_I_mul ((k : ℝ) + ν) t).le)

/-- The `(k, ν)`-th quasi-periodic exponential mode `e_{k, ν}(t) = exp (2π i (k + ν) t)` in
`QuasiPeriodicL2 ν`. -/
def quasiPeriodicMode (ν : ℝ) (k : ℤ) : QuasiPeriodicL2 ν :=
  ofQuasiPeriodic (isQuasiPeriodic_modeFun ν k) (memLp_Ico_modeFun ν k)

/-- Almost-everywhere evaluation on `[0, 1)` of `quasiPeriodicMode ν k`. -/
theorem coeFn_quasiPeriodicMode_Ico (ν : ℝ) (k : ℤ) :
    (quasiPeriodicMode ν k : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) :=
  coeFn_ofQuasiPeriodic_Ico (isQuasiPeriodic_modeFun ν k) (memLp_Ico_modeFun ν k)

/-- Almost-everywhere evaluation on `ℝ` of `quasiPeriodicMode ν k`. -/
theorem coeFn_quasiPeriodicMode (ν : ℝ) (k : ℤ) :
    (quasiPeriodicMode ν k : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) :=
  coeFn_ofQuasiPeriodic (isQuasiPeriodic_modeFun ν k) (memLp_Ico_modeFun ν k)

/-- Transporting `fourierBasis (T := 1) k` back along `quasiPeriodicL2EquivUnitAddCircle ν` yields
`quasiPeriodicMode ν k`. -/
theorem quasiPeriodicL2EquivUnitAddCircle_symm_fourierBasis (ν : ℝ) (k : ℤ) :
    (quasiPeriodicL2EquivUnitAddCircle ν).symm (fourierBasis (T := (1 : ℝ)) k) =
      quasiPeriodicMode ν k := by
  refine QuasiPeriodicL2.ext_ae_Ico ?_
  have hfl := coeFn_fourierLp (T := (1 : ℝ)) 2 k
  rw [← coe_fourierBasis (T := (1 : ℝ))] at hfl
  have h2 := measurePreserving_mk_Ico.quasiMeasurePreserving.ae_eq_comp hfl
  filter_upwards [coeFn_quasiPeriodicL2EquivUnitAddCircle_symm ν (fourierBasis (T := (1 : ℝ)) k),
    h2, coeFn_quasiPeriodicMode_Ico ν k] with t ht1 ht2 ht3
  simp only [Function.comp_apply, fourier_coe_apply, Complex.ofReal_one, div_one] at ht2
  rw [ht1, ht2, ht3, ← Complex.exp_add]; congr 1; ring

/-- The orthonormal exponential `HilbertBasis` `{e_{k, ν}(t) = exp (2π i (k + ν) t)}_{k ∈ ℤ}` of
`QuasiPeriodicL2 ν`, transported from `fourierBasis (T := 1)` via
`quasiPeriodicL2EquivUnitAddCircle ν`. -/
def quasiPeriodicModeBasis (ν : ℝ) : HilbertBasis ℤ ℂ (QuasiPeriodicL2 ν) :=
  HilbertBasis.ofRepr (ι := ℤ) (𝕜 := ℂ) (E := QuasiPeriodicL2 ν)
    ((quasiPeriodicL2EquivUnitAddCircle ν).trans (fourierBasis (T := (1 : ℝ))).repr)

/-- Pointwise basis evaluation `quasiPeriodicModeBasis ν k = quasiPeriodicMode ν k`. -/
@[simp]
theorem quasiPeriodicModeBasis_apply (ν : ℝ) (k : ℤ) :
    quasiPeriodicModeBasis ν k = quasiPeriodicMode ν k := by
  classical
  have h := (quasiPeriodicModeBasis ν).repr_self k
  rw [quasiPeriodicModeBasis, LinearIsometryEquiv.trans_apply] at h
  have h2 := congrArg (fourierBasis (T := (1 : ℝ))).repr.symm h
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single] at h2
  have h3 := congrArg (quasiPeriodicL2EquivUnitAddCircle ν).symm h2
  rwa [LinearIsometryEquiv.symm_apply_apply,
    quasiPeriodicL2EquivUnitAddCircle_symm_fourierBasis] at h3

/-! ### 4. Periodization operator `Σ_ν`, Feichtinger algebra `S₀(ℝ)`, and dense range -/

/-- Pointwise `ν`-quasi-periodization operator
`(Σ_ν g)(t) = ∑' k : ℤ, exp (2π i k ν) * g (t - k)`. -/
def periodizeQuasi (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k)

/-- Definitional equation for `Gabor.periodizeQuasi`. -/
theorem periodizeQuasi_def (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : periodizeQuasi ν g t =
    ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k) := by rfl

/-- Pointwise evaluation of `Gabor.periodizeQuasi`. -/
@[simp, grind =]
theorem periodizeQuasi_apply (ν : ℝ) (g : ℝ → ℂ) (t : ℝ) : periodizeQuasi ν g t =
    ∑' k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k) := by rfl

/-- The `ν`-quasi-periodization `periodizeQuasi ν g` satisfies `IsQuasiPeriodic ν`. -/
theorem isQuasiPeriodic_periodizeQuasi (ν : ℝ) (g : ℝ → ℂ) :
    IsQuasiPeriodic ν (periodizeQuasi ν g) := by
  intro t m; simp only [periodizeQuasi_apply, ← tsum_mul_left]
  rw [← (Equiv.addLeft m).tsum_eq]
  refine tsum_congr fun k ↦ ?_; simp only [Equiv.coe_addLeft, Int.cast_add]
  rw [show t + (m : ℝ) - ((m : ℝ) + (k : ℝ)) = t - (k : ℝ) by ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) + (k : ℂ)) * (ν : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ν : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ν : ℂ) by ring,
    Complex.exp_add, mul_assoc]

private lemma summable_periodizeQuasi_term (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (t : ℝ) :
    Summable (fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k)) :=
  Summable.of_norm (by
    simpa only [norm_mul, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, one_mul] using
      hg.summable_norm_shift t)

/-- For `g ∈ W(L∞, ℓ¹)`, `periodizeQuasi ν g` belongs to `L²([0, 1), ℂ)`. -/
theorem memLp_Ico_periodizeQuasi (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    MemLp (periodizeQuasi ν g) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ico
  obtain ⟨hmeas, w, _, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let term : ℤ → ℝ → ℂ := fun k t ↦
    Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k)
  have hsum_term := summable_periodizeQuasi_term ν hg
  have hterm_meas : ∀ k : ℤ,
      AEStronglyMeasurable (term k) (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun k ↦
    aestronglyMeasurable_const.mul ((hmeas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving).restrict)
  have hlim : ∀ t : ℝ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, term k t)
      atTop (𝓝 (periodizeQuasi ν g t)) := fun t ↦
    (hsum_term t).hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr (by
        have hle := (Finset.le_sup (f := Int.natAbs) hk).trans hN; exact ⟨by omega, by omega⟩)⟩)
  have hp_meas : AEStronglyMeasurable (periodizeQuasi ν g) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hterm_meas k) (.of_forall hlim)
  refine MemLp.of_bound hp_meas (∑' k : ℤ, w k)
    (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦ ?_)
  calc ‖periodizeQuasi ν g t‖
      ≤ ∑' k : ℤ, ‖term k t‖ := norm_tsum_le_tsum_norm (hsum_term t).norm
    _ = ∑' k : ℤ, ‖g (t + k)‖ := by
        rw [← (Equiv.neg ℤ).tsum_eq (fun k ↦ ‖g (t + k)‖)]
        exact tsum_congr fun k ↦ by
          simp [term, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, sub_eq_add_neg]
    _ ≤ ∑' k : ℤ, w k := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hbound k t ht) hwsum).tsum_le_tsum (fun k ↦ hbound k t ht) hwsum

/-- The `ν`-quasi-periodization `Σ_ν g` in `QuasiPeriodicL2 ν` for `g ∈ W(L∞, ℓ¹)`. -/
def periodizeQuasiLp (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) : QuasiPeriodicL2 ν :=
  ofQuasiPeriodic (isQuasiPeriodic_periodizeQuasi ν g) (memLp_Ico_periodizeQuasi ν hg)

/-- Almost-everywhere evaluation on `[0, 1)` of `periodizeQuasiLp ν hg`. -/
theorem coeFn_periodizeQuasiLp_Ico (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    (periodizeQuasiLp ν hg : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      periodizeQuasi ν g :=
  coeFn_ofQuasiPeriodic_Ico (isQuasiPeriodic_periodizeQuasi ν g) (memLp_Ico_periodizeQuasi ν hg)

/-- Almost-everywhere evaluation on `ℝ` of `periodizeQuasiLp ν hg`. -/
theorem coeFn_periodizeQuasiLp (ν : ℝ) {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    (periodizeQuasiLp ν hg : ℝ → ℂ) =ᵐ[volume] periodizeQuasi ν g :=
  coeFn_ofQuasiPeriodic (isQuasiPeriodic_periodizeQuasi ν g) (memLp_Ico_periodizeQuasi ν hg)

/-- `W(L∞, ℓ¹)` is closed under time-frequency shifts `timeFreqShiftFun x ξ`. -/
theorem MemWienerShiftSpace.timeFreqShift {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (x ξ : ℝ) : MemWienerShiftSpace (timeFreqShiftFun x ξ g) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let m : ℤ := ⌊-x⌋
  have hm1 : (m : ℝ) ≤ -x := Int.floor_le (-x)
  have hm2 : -x < (m : ℝ) + 1 := Int.lt_floor_add_one (-x)
  have hmeas' : AEStronglyMeasurable (timeFreqShiftFun x ξ g) volume := by
    have htr := hmeas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving
    have hmod : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ξ * (t : ℂ))) volume :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ξ * (t : ℂ))).aestronglyMeasurable
    exact (hmod.mul htr).congr (.of_forall fun t ↦ (timeFreqShiftFun_apply x ξ g t).symm)
  have hw1 : Summable (fun k : ℤ ↦ w (k + m)) := (Equiv.addRight m).summable_iff.mpr hwsum
  have hw2 : Summable (fun k : ℤ ↦ w (k + m + 1)) :=
    ((Equiv.addRight (m + 1)).summable_iff.mpr hwsum).congr fun k ↦ by
      dsimp only [Function.comp_def, Equiv.coe_addRight]; rw [add_assoc]
  refine memWienerShiftSpace_iff.mpr ⟨hmeas', fun k ↦ w (k + m) + w (k + m + 1),
    fun k ↦ add_nonneg (hw0 _) (hw0 _), hw1.add hw2, fun k t ht ↦ ?_⟩
  rw [timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul ξ (t + k), one_mul]
  by_cases hlt : t - x - m < 1
  · rw [show t + (k : ℝ) - x = (t - x - m) + ((k + m : ℤ) : ℝ) by push_cast; ring]
    exact (hbound (k + m) (t - x - m) ⟨by linarith [ht.1], hlt⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show t + (k : ℝ) - x = (t - x - m - 1) + ((k + m + 1 : ℤ) : ℝ) by push_cast; ring]
    exact (hbound (k + m + 1) (t - x - m - 1) ⟨by linarith, by linarith [ht.2]⟩).trans
      (le_add_of_nonneg_left (hw0 _))

/-- Membership in Feichtinger's algebra `S₀(ℝ)`: `g ∈ L²(ℝ)` with `V_{h₀} g ∈ L¹(ℝ²)`. -/
def MemFeichtingerAlgebra (g : ℝ → ℂ) : Prop :=
  ∃ hg : MemLp g 2 volume,
    Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2) volume

/-- Definitional equation for `Gabor.MemFeichtingerAlgebra`. -/
theorem memFeichtingerAlgebra_def (g : ℝ → ℂ) : MemFeichtingerAlgebra g =
    (∃ hg : MemLp g 2 volume,
      Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2) volume) := by rfl

/-- Characterization of `Gabor.MemFeichtingerAlgebra`. -/
@[simp, grind =]
theorem memFeichtingerAlgebra_iff {g : ℝ → ℂ} : MemFeichtingerAlgebra g ↔
    ∃ hg : MemLp g 2 volume,
      Integrable (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg.toLp g) p.1 p.2) volume := by rfl

private lemma norm_gaussianWindow_le_const (y : ℝ) :
    ‖gaussianWindow y‖ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _)
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y]))

private lemma norm_gaussianWindow_le_exp_abs (y : ℝ) :
    ‖gaussianWindow y‖ ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi) * Real.exp (-Real.pi * |y|) := by
  rw [gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg zero_le_two _)
  nlinarith [sq_nonneg (|y| - 1), sq_abs y, Real.pi_pos]

private lemma summable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun m : ℤ ↦ Real.exp (-γ * |(m : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) := by
    rw [show (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-γ)) ^ n
      from funext fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat,
     by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
       abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩

/-- Every function in Feichtinger's algebra `S₀(ℝ)` agrees almost everywhere on `ℝ` with a
continuous function in the Wiener shift space `W(L∞, ℓ¹)`, constructed by Gabor synthesis
`t ↦ ∫ p, V_{h₀} g p * M_{p.2} T_{p.1} h₀ t`. -/
theorem MemFeichtingerAlgebra.exists_ae_eq_memWienerShiftSpace {g : ℝ → ℂ}
    (hg : MemFeichtingerAlgebra g) :
    ∃ g' : ℝ → ℂ, MemWienerShiftSpace g' ∧ g =ᵐ[volume] g' := by
  obtain ⟨hg2, hV⟩ := hg
  let V : ℝ × ℝ → ℂ := fun p ↦ stft gaussianWindowLp (hg2.toLp g) p.1 p.2
  let g' : ℝ → ℂ := fun t ↦ ∫ p : ℝ × ℝ, V p * timeFreqShiftFun p.1 p.2 gaussianWindow t
  have hV_cont : Continuous V := continuous_stft gaussianWindowLp (hg2.toLp g)
  have hF_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      V q.2 * timeFreqShiftFun q.2.1 q.2.2 gaussianWindow q.1) := by
    refine (hV_cont.comp continuous_snd).mul ?_
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦ timeFreqShiftFun q.2.1 q.2.2 gaussianWindow q.1) =
      fun q ↦ Complex.exp (2 * Real.pi * Complex.I * (q.2.2 : ℂ) * (q.1 : ℂ)) *
        gaussianWindow (q.1 - q.2.1) from funext fun _ ↦ timeFreqShiftFun_apply _ _ _ _]
    exact (Complex.continuous_exp.comp (((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp continuous_fst)))).mul
      (continuous_gaussianWindow.comp (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  have hg'_cont : Continuous g' := continuous_of_dominated
    (fun t ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ↦ .of_forall fun p ↦ by
      rw [norm_mul, timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le_const _) (norm_nonneg _))
    (hV.norm.mul_const ((2 : ℝ) ^ (1 / 4 : ℝ)))
    (.of_forall fun p ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
  let C₀ : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi
  let M : ℝ := C₀ * Real.exp Real.pi
  let w : ℤ → ℝ := fun k ↦
    ∫ p : ℝ × ℝ, ‖V p‖ * (M * Real.exp (-Real.pi * |(k : ℝ) - p.1|)) ∂volume
  have hw_int : ∀ k : ℤ,
      Integrable (fun p : ℝ × ℝ ↦ ‖V p‖ * (M * Real.exp (-Real.pi * |(k : ℝ) - p.1|))) volume :=
    fun k ↦ (hV.norm.mul_const M).mono'
      ((hV_cont.norm.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        M * Real.exp (-Real.pi * |(k : ℝ) - p.1|))).aestronglyMeasurable)
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg ((k : ℝ) - p.1)])))
          (norm_nonneg _))
  have hw_sum : Summable w := by
    let S₀ : ℝ := Real.exp Real.pi * ∑' m : ℤ, Real.exp (-Real.pi * |(m : ℝ)|)
    refine summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (by positivity)) (c := (M * S₀) * ∫ p : ℝ × ℝ, ‖V p‖) fun s ↦ ?_
    calc ∑ k ∈ s, w k
        = ∫ p : ℝ × ℝ, ∑ k ∈ s, ‖V p‖ * (M * Real.exp (-Real.pi * |(k : ℝ) - p.1|)) :=
          (integral_finsetSum s fun k _ ↦ hw_int k).symm
      _ ≤ ∫ p : ℝ × ℝ, ‖V p‖ * (M * S₀) := by
          refine integral_mono (integrable_finsetSum s fun k _ ↦ hw_int k)
            (hV.norm.mul_const (M * S₀)) fun p ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (norm_nonneg _)
          let n : ℤ := ⌊p.1⌋
          have hfl : |p.1 - (n : ℝ)| ≤ 1 := by
            have hmem := sub_floor_mem_Ico p.1; rw [abs_of_nonneg hmem.1]; exact hmem.2.le
          calc ∑ k ∈ s, Real.exp (-Real.pi * |(k : ℝ) - p.1|)
              ≤ ∑ k ∈ s, Real.exp Real.pi * Real.exp (-Real.pi * |((k - n : ℤ) : ℝ)|) :=
                Finset.sum_le_sum fun k _ ↦ by
                  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                  have htri : |((k - n : ℤ) : ℝ)| ≤ |(k : ℝ) - p.1| + |p.1 - (n : ℝ)| := by
                    simpa [sub_eq_add_neg, add_assoc] using abs_add_le ((k : ℝ) - p.1) (p.1 - n)
                  nlinarith [Real.pi_pos]
            _ ≤ S₀ := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (((Equiv.subRight n).summable_iff.mpr
                  (summable_exp_neg_mul_abs Real.pi_pos)).sum_le_tsum s
                  (fun _ _ ↦ Real.exp_nonneg _) |>.trans_eq
                    ((Equiv.subRight n).tsum_eq fun m ↦ Real.exp (-Real.pi * |(m : ℝ)|)))
                  (Real.exp_nonneg _)
      _ = (M * S₀) * ∫ p : ℝ × ℝ, ‖V p‖ := by rw [integral_mul_const, mul_comm]
  have hg'_wiener : MemWienerShiftSpace g' := by
    refine memWienerShiftSpace_iff.mpr ⟨hg'_cont.aestronglyMeasurable, w,
      fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity),
      hw_sum, fun k u hu ↦ ?_⟩
    have hint_u : Integrable (fun p : ℝ × ℝ ↦
        V p * timeFreqShiftFun p.1 p.2 gaussianWindow (u + k)) volume :=
      (hV.norm.mul_const ((2 : ℝ) ^ (1 / 4 : ℝ))).mono'
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [norm_mul, timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul, one_mul]
          exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le_const _) (norm_nonneg _))
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hint_u.norm (hw_int k) fun p ↦ ?_)
    rw [norm_mul, timeFreqShiftFun_apply, norm_mul, norm_exp_two_pi_I_mul, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have htri : |(k : ℝ) - p.1| ≤ |u + (k : ℝ) - p.1| + |u| := by
      simpa only [show u + (k : ℝ) - p.1 - u = (k : ℝ) - p.1 by ring] using
        abs_sub (u + (k : ℝ) - p.1) u
    have hu_le : |u| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2.le
    calc ‖gaussianWindow (u + k - p.1)‖
        ≤ C₀ * Real.exp (-Real.pi * |u + (k : ℝ) - p.1|) := norm_gaussianWindow_le_exp_abs _
      _ ≤ C₀ * Real.exp (-Real.pi * (|(k : ℝ) - p.1| - 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
            (by positivity)
      _ = M * Real.exp (-Real.pi * |(k : ℝ) - p.1|) := by
          rw [show M = C₀ * Real.exp Real.pi from rfl, mul_assoc C₀, ← Real.exp_add,
            show Real.pi + -Real.pi * |(k : ℝ) - p.1| = -Real.pi * (|(k : ℝ) - p.1| - 1) by ring]
  have hg'_mem2 : MemLp g' 2 volume := hg'_wiener.memLp_two
  let g'Lp : Lp ℂ 2 (volume : Measure ℝ) := hg'_mem2.toLp g'
  have hinner_sch : ∀ φ : 𝓢(ℝ, ℂ), ⟪φ.toLp 2 volume, g'Lp⟫_ℂ = ⟪φ.toLp 2 volume, hg2.toLp g⟫_ℂ :=
    fun φ ↦ by
    have hswap_int : Integrable (Function.uncurry fun t (p : ℝ × ℝ) ↦
        conj ((φ : ℝ → ℂ) t) * (V p * timeFreqShiftFun p.1 p.2 gaussianWindow t))
        (volume.prod volume) := by
      refine ((φ.integrable.norm.const_mul ((2 : ℝ) ^ (1 / 4 : ℝ))).mul_prod hV.norm).mono'
        (((continuous_star.comp φ.continuous).comp continuous_fst).aestronglyMeasurable.mul
          hF_cont.aestronglyMeasurable) (.of_forall fun q ↦ ?_)
      dsimp only [Function.uncurry_def]
      rw [norm_mul, norm_mul, RCLike.norm_conj, timeFreqShiftFun_apply, norm_mul,
        norm_exp_two_pi_I_mul, one_mul]
      calc ‖(φ : ℝ → ℂ) q.1‖ * (‖V q.2‖ * ‖gaussianWindow (q.1 - q.2.1)‖)
          ≤ ‖(φ : ℝ → ℂ) q.1‖ * (‖V q.2‖ * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr; exact norm_gaussianWindow_le_const _
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ‖(φ : ℝ → ℂ) q.1‖ * ‖V q.2‖ := by ring
    calc ⟪φ.toLp 2 volume, g'Lp⟫_ℂ
        = ∫ t : ℝ, conj ((φ : ℝ → ℂ) t) * g' t := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [φ.coeFn_toLp 2 volume, hg'_mem2.coeFn_toLp] with t h1 h2
          rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
      _ = ∫ p : ℝ × ℝ, ∫ t : ℝ,
            conj ((φ : ℝ → ℂ) t) * (V p * timeFreqShiftFun p.1 p.2 gaussianWindow t) := by
          rw [← integral_integral_swap hswap_int]
          exact integral_congr_ae (.of_forall fun t ↦ (integral_const_mul _ _).symm)
      _ = ∫ p : ℝ × ℝ, V p * star (stft gaussianWindowLp (φ.toLp 2 volume) p.1 p.2) := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          calc ∫ t : ℝ, conj ((φ : ℝ → ℂ) t) * (V p * timeFreqShiftFun p.1 p.2 gaussianWindow t)
              = ∫ t : ℝ, V p * (conj ((φ : ℝ → ℂ) t) * timeFreqShiftFun p.1 p.2 gaussianWindow t) :=
                integral_congr_ae (.of_forall fun _ ↦ by ring)
            _ = V p * ∫ t : ℝ, conj ((φ : ℝ → ℂ) t) * timeFreqShiftFun p.1 p.2 gaussianWindow t :=
                integral_const_mul _ _
            _ = V p * star (stft gaussianWindowLp (φ.toLp 2 volume) p.1 p.2) := by
                congr 1; rw [stft_apply, ← starRingEnd_apply, inner_conj_symm, L2.inner_def]
                refine integral_congr_ae ?_
                have hgw := (measurePreserving_sub_right (volume : Measure ℝ)
                  p.1).quasiMeasurePreserving.ae_eq_comp coeFn_gaussianWindowLp
                filter_upwards [φ.coeFn_toLp 2 volume,
                  coeFn_timeFreqShiftLp p.1 p.2 gaussianWindowLp, hgw] with t h1 h2 h3
                have h3' : (gaussianWindowLp : ℝ → ℂ) (t - p.1) = gaussianWindow (t - p.1) := h3
                rw [show (φ.toLp 2 volume : ℝ → ℂ) t = (φ : ℝ → ℂ) t from h1, h2,
                  timeFreqShiftFun_apply, timeFreqShiftFun_apply, h3',
                  RCLike.inner_apply, starRingEnd_apply, mul_comm]
      _ = ⟪φ.toLp 2 volume, hg2.toLp g⟫_ℂ * ⟪gaussianWindowLp, gaussianWindowLp⟫_ℂ :=
          integral_stft_mul_star gaussianWindowLp (hg2.toLp g) gaussianWindowLp (φ.toLp 2 volume)
      _ = ⟪φ.toLp 2 volume, hg2.toLp g⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K, norm_gaussianWindowLp]
  have hvanish : ∀ x : Lp ℂ 2 (volume : Measure ℝ), ⟪x, g'Lp - hg2.toLp g⟫_ℂ = 0 := fun x ↦
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top).induction_on
      x (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun φ ↦ by
      rw [SchwartzMap.toLpCLM_apply, inner_sub_right, hinner_sch φ, sub_self]
  have h_eq : g'Lp = hg2.toLp g :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (hvanish (g'Lp - hg2.toLp g)))
  refine ⟨g', hg'_wiener, ?_⟩
  filter_upwards [hg2.coeFn_toLp, hg'_mem2.coeFn_toLp] with t h1 h2
  rw [← h1, ← h_eq, h2]

private lemma integrable_conj_mul_of_memWienerShiftSpace {ν : ℝ} (f : QuasiPeriodicL2 ν)
    {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    Integrable (fun t : ℝ ↦ conj (f t) * g t) volume := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  refine ⟨(continuous_star.comp_aestronglyMeasurable (aestronglyMeasurable_coe f)).mul
    hg.aestronglyMeasurable, ?_⟩
  change ∫⁻ t : ℝ, ‖conj (f t) * g t‖ₑ ∂volume < ⊤
  have hf1 : ∫⁻ u in Set.Ico (0 : ℝ) 1, ‖f u‖ₑ ∂volume < ⊤ :=
    (memLp_Ico_coe f).integrable one_le_two |>.2
  have hle_lint : ∫⁻ t : ℝ, ‖conj (f t) * g t‖ₑ ∂volume ≤
      (∑' k : ℤ, ENNReal.ofReal (w k)) * ∫⁻ u in Set.Ico (0 : ℝ) 1, ‖f u‖ₑ ∂volume := by
    rw [← setLIntegral_univ, ← iUnion_Ico_int,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k ↦ ?_
    rw [setLIntegral_Ico_int_shift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun u hu ↦ ?_)
    rw [eNorm_mul, RCLike.eNorm_conj, ← ofReal_norm ((f : ℝ → ℂ) (u + k)),
      (isQuasiPeriodic_coe f).norm_add_int u k, ofReal_norm, ← ofReal_norm (g (u + k)), mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbound k u hu)) bot_le
  have hw_top : ∑' k : ℤ, ENNReal.ofReal (w k) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hwsum]; exact ENNReal.ofReal_lt_top
  exact hle_lint.trans_lt (ENNReal.mul_lt_top hw_top hf1)

/-- Inner-product pairing identity: for `f ∈ L²_ν(0, 1)` and `g ∈ W(L∞, ℓ¹)`,
`⟪f, Σ_ν g⟫_{L²_ν(0, 1)} = ∫ t, conj (f t) * g t`. -/
theorem inner_periodizeQuasiLp_eq_integral (ν : ℝ) (f : QuasiPeriodicL2 ν)
    {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    ⟪f, periodizeQuasiLp ν hg⟫_ℂ = ∫ t : ℝ, conj (f t) * g t := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let F : ℤ → ℝ → ℂ := fun k t ↦
    conj (f t) * (Complex.exp (2 * Real.pi * Complex.I * k * ν) * g (t - k))
  have hF_meas : ∀ k : ℤ, AEStronglyMeasurable (F k) μ₀ := fun k ↦
    (continuous_star.comp_aestronglyMeasurable (memLp_Ico_coe f).aestronglyMeasurable).mul
      (aestronglyMeasurable_const.mul ((hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right (volume : Measure ℝ)
          (k : ℝ)).quasiMeasurePreserving).restrict))
  have hf1 : ∫⁻ t in Set.Ico (0 : ℝ) 1, ‖f t‖ₑ ∂volume < ⊤ :=
    (memLp_Ico_coe f).integrable one_le_two |>.2
  have hF_sum : (∑' k : ℤ, ∫⁻ t : ℝ, ‖F k t‖ₑ ∂μ₀) ≠ ⊤ := by
    have hle : ∑' k : ℤ, ∫⁻ t : ℝ, ‖F k t‖ₑ ∂μ₀ ≤
        (∑' k : ℤ, ENNReal.ofReal (w (-k))) * ∫⁻ t in Set.Ico (0 : ℝ) 1, ‖f t‖ₑ ∂volume := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun k ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun t ht ↦ ?_)
      simp only [F, eNorm_mul, RCLike.eNorm_conj]
      rw [show ‖Complex.exp (2 * Real.pi * Complex.I * k * ν)‖ₑ = 1 by
        rw [← ofReal_norm, ← Complex.ofReal_intCast, norm_exp_two_pi_I_mul, ENNReal.ofReal_one],
        one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [← ofReal_norm, Int.cast_neg,
        ← sub_eq_add_neg] using ENNReal.ofReal_le_ofReal (hbound (-k) t ht)) bot_le
    have hw_neg : Summable (fun k : ℤ ↦ w (-k)) := (Equiv.neg ℤ).summable_iff.mpr hwsum
    have hw_top : ∑' k : ℤ, ENNReal.ofReal (w (-k)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hw0 _) hw_neg]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt (ENNReal.mul_lt_top hw_top hf1)).ne
  have hsum_all := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int
    (integrable_conj_mul_of_memWienerShiftSpace f hg).integrableOn
  rw [iUnion_Ico_int, Measure.restrict_univ] at hsum_all
  calc ⟪f, periodizeQuasiLp ν hg⟫_ℂ
      = ∫ t : ℝ, ∑' k : ℤ, F k t ∂μ₀ := by
        rw [inner_eq_integral_Ico]; refine integral_congr_ae ?_
        filter_upwards [coeFn_periodizeQuasiLp_Ico ν hg] with t ht
        simp only [F, ht, periodizeQuasi_apply, tsum_mul_left]
    _ = ∑' k : ℤ, ∫ t : ℝ, F k t ∂μ₀ := integral_tsum hF_meas hF_sum
    _ = ∑' k : ℤ, ∫ s in Set.Ico ((-k : ℤ) : ℝ) ((-k : ℤ) + 1), conj (f s) * g s := by
        refine tsum_congr fun k ↦ ?_
        have hpre : (fun s : ℝ ↦ s + (k : ℝ)) ⁻¹' Set.Ico (0 : ℝ) 1 =
            Set.Ico ((-k : ℤ) : ℝ) ((-k : ℤ) + 1) := by
          ext s; simp only [mem_preimage, mem_Ico, Int.cast_neg]
          exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [← (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).setIntegral_preimage_emb
          (measurableEmbedding_addRight (k : ℝ)), hpre]
        refine setIntegral_congr_fun measurableSet_Ico fun s _ ↦ ?_
        dsimp only [F]
        rw [(isQuasiPeriodic_coe f) s k, add_sub_cancel_right, map_mul, ← Complex.exp_conj]
        have hce : Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * k * ν)) *
            Complex.exp (2 * Real.pi * Complex.I * k * ν) = 1 := by
          rw [← Complex.exp_add]; simp only [map_mul, map_ofNat, Complex.conj_ofReal,
            Complex.conj_I, map_intCast]
          rw [show 2 * (Real.pi : ℂ) * -Complex.I * (k : ℂ) * (ν : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ν : ℂ) = 0 by ring, Complex.exp_zero]
        calc Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * k * ν)) *
              starRingEnd ℂ (f s) * (Complex.exp (2 * Real.pi * Complex.I * k * ν) * g s)
            = (Complex.exp (starRingEnd ℂ (2 * Real.pi * Complex.I * k * ν)) *
                Complex.exp (2 * Real.pi * Complex.I * k * ν)) * (conj (f s) * g s) := by ring
          _ = conj (f s) * g s := by rw [hce, one_mul]
    _ = ∑' m : ℤ, ∫ s in Set.Ico (m : ℝ) ((m : ℝ) + 1), conj (f s) * g s :=
        (Equiv.neg ℤ).tsum_eq fun m ↦ ∫ s in Set.Ico (m : ℝ) ((m : ℝ) + 1), conj (f s) * g s
    _ = ∫ t : ℝ, conj (f t) * g t := hsum_all.tsum_eq

/-- Time-frequency shifted inner-product pairing identity:
`⟪f, Σ_ν (π(x, ξ) g)⟫_{L²_ν(0, 1)} = ∫ t, conj (f t) * π(x, ξ) g t`. -/
theorem inner_periodizeQuasiLp_timeFreqShiftFun_eq_integral (ν : ℝ) (f : QuasiPeriodicL2 ν)
    {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (x ξ : ℝ) :
    ⟪f, periodizeQuasiLp ν (MemWienerShiftSpace.timeFreqShift hg x ξ)⟫_ℂ =
      ∫ t : ℝ, conj (f t) * timeFreqShiftFun x ξ g t :=
  inner_periodizeQuasiLp_eq_integral ν f (MemWienerShiftSpace.timeFreqShift hg x ξ)

private def approxModeFun (ν : ℝ) (k : ℤ) (ε : ℝ) (t : ℝ) : ℂ :=
  ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
    Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2)

private lemma memWienerShiftSpace_approxModeFun (ν : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    MemWienerShiftSpace (approxModeFun ν k ε) := by
  refine memWienerShiftSpace_of_exp_decay
    (by unfold approxModeFun; fun_prop : Continuous (approxModeFun ν k ε)).aestronglyMeasurable
    hε (C := Real.sqrt (ε / Real.pi) * Real.exp ε) (by positivity) fun t ↦ ?_
  rw [approxModeFun, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + (ν : ℂ)) * (t : ℂ) =
      ((2 * Real.pi * ((k : ℝ) + ν) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show -(ε : ℂ) * (t : ℂ) ^ 2 = ((-(ε * t ^ 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

private lemma memFeichtingerAlgebra_approxModeFun (ν : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    MemFeichtingerAlgebra (approxModeFun ν k ε) := by
  have hW := memWienerShiftSpace_approxModeFun ν k hε
  refine ⟨hW.memLp_two, ?_⟩
  let b : ℂ := ((ε / Real.pi + 1 : ℝ) : ℂ)
  have hb_pos : 0 < ε / Real.pi + 1 := by positivity
  have hb_re : 0 < b.re := by simpa [b] using hb_pos
  have hstft : ∀ p : ℝ × ℝ,
      ‖stft gaussianWindowLp (hW.memLp_two.toLp (approxModeFun ν k ε)) p.1 p.2‖ =
        ‖(((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) / b ^ (1 / 2 : ℂ))‖ *
          (Real.exp (-(Real.pi * ε / (ε + Real.pi)) * p.1 ^ 2) *
            Real.exp (-(Real.pi ^ 2 / (ε + Real.pi)) * (p.2 - (k + ν)) ^ 2)) := fun p ↦ by
    rw [gaussianWindowLp_def, stft_toLp_eq_stftFun memLp_two_gaussianWindow hW.memLp_two,
      stftFun_apply]
    let c : ℂ := (p.1 : ℂ) + Complex.I * ((k : ℂ) + (ν : ℂ))
    have hft := congrFun (fourier_gaussian_pi' hb_re c) p.2
    rw [Real.fourier_eq'] at hft
    have hint_eq : (fun t : ℝ ↦ approxModeFun ν k ε t * star (gaussianWindow (t - p.1)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))) = fun t : ℝ ↦
        (((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (p.1 : ℂ) ^ 2)) *
        (Complex.exp (↑(-2 * Real.pi * ⟪t, p.2⟫_ℝ) * Complex.I) •
          Complex.exp (-Real.pi * b * (t : ℂ) ^ 2 + 2 * Real.pi * c * (t : ℂ))) := by
      funext t
      rw [approxModeFun, star_gaussianWindow, gaussianWindow_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      calc ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
            Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
            ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * (t - p.1) ^ 2 : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))
          = ((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
                Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
                Complex.exp (-(Real.pi * (t - p.1) ^ 2 : ℝ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (p.2 : ℂ))) := by
              push_cast; ring
        _ = _ := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
              mul_assoc (((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)),
              ← Complex.exp_add, ← Complex.exp_add]
            congr 2; simp only [b, c]; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [hint_eq, integral_const_mul, hft, show ((p.2 : ℂ) + Complex.I * c) ^ 2 =
        (p.2 - (k + ν) + Complex.I * p.1) ^ 2 by
      simp only [c]; rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]; ring]
    rw [show (((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (p.1 : ℂ) ^ 2)) *
          (1 / b ^ (1 / 2 : ℂ) *
            Complex.exp (-Real.pi / b * ((p.2 : ℂ) - ((k : ℂ) + (ν : ℂ)) +
              Complex.I * (p.1 : ℂ)) ^ 2)) =
        (((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) / b ^ (1 / 2 : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (p.1 : ℂ) ^ 2 +
            -Real.pi / b * ((p.2 : ℂ) - ((k : ℂ) + (ν : ℂ)) + Complex.I * (p.1 : ℂ)) ^ 2) by
        rw [Complex.exp_add]; ring,
      norm_mul, Complex.norm_exp, ← Real.exp_add, neg_div,
      show (Real.pi : ℂ) / b = (((Real.pi ^ 2 / (ε + Real.pi) : ℝ)) : ℂ) by
        simp only [b]; push_cast; field_simp [Real.pi_ne_zero]]
    congr 2
    rw [show -(Real.pi : ℂ) * (p.1 : ℂ) ^ 2 + -(((Real.pi ^ 2 / (ε + Real.pi) : ℝ)) : ℂ) *
        ((p.2 : ℂ) - ((k : ℂ) + (ν : ℂ)) + Complex.I * (p.1 : ℂ)) ^ 2 =
      (-(Real.pi : ℂ) * (p.1 : ℂ) ^ 2 - (((Real.pi ^ 2 / (ε + Real.pi) : ℝ)) : ℂ) *
        (((p.2 - ((k : ℝ) + ν) : ℝ) : ℂ) + Complex.I * (p.1 : ℂ)) ^ 2) by push_cast; ring]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq,
      Complex.add_re, Complex.add_im]
    field_simp [Real.pi_ne_zero, (show ε + Real.pi ≠ 0 by positivity)]; ring
  refine (((integrable_exp_neg_mul_sq (b := Real.pi * ε / (ε + Real.pi)) (by positivity)).mul_prod
    ((integrable_exp_neg_mul_sq (b := Real.pi ^ 2 / (ε + Real.pi)) (by positivity)).comp_sub_right
      (k + ν))).const_mul
      ‖(((Real.sqrt (ε / Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) / b ^ (1 / 2 : ℂ))‖).mono'
    (continuous_stft _ _).aestronglyMeasurable (.of_forall fun p ↦ (hstft p).le)

private lemma norm_exp_neg_pi_sq_div (ε : ℝ) (n : ℤ) (t : ℝ) :
    ‖Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ =
      Real.exp (-(Real.pi ^ 2 / ε) * (n : ℝ) ^ 2) := by
  rw [Complex.norm_exp,
    show (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) + 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) =
        ((-(Real.pi ^ 2 / ε) * (n : ℝ) ^ 2 : ℝ) : ℂ) +
          ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma natAbs_le_sq_real (n : ℤ) : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
  rw [← sq_abs (n : ℝ), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by rw [sq]; exact Nat.le_mul_self _)

private lemma periodizeQuasi_approxModeFun (ν : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    periodizeQuasi ν (approxModeFun ν k ε) t -
        Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) =
      Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
        ∑' n : ℤ, if n = 0 then 0 else
          Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
  have hpoisson := Complex.tsum_exp_neg_quadratic (a := ((Real.pi / ε : ℝ) : ℂ))
    (by simpa using div_pos Real.pi_pos hε) (Complex.I * (t : ℂ))
  rw [show (1 : ℂ) / (((Real.pi / ε : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (div_pos Real.pi_pos hε).le, one_div, ← Complex.ofReal_inv,
      Real.sqrt_eq_rpow, ← Real.inv_rpow (div_pos Real.pi_pos hε).le, inv_div],
    show ∑' m : ℤ, Complex.exp (-Real.pi / ((Real.pi / ε : ℝ) : ℂ) *
      ((m : ℂ) + Complex.I * (Complex.I * (t : ℂ))) ^ 2) =
      ∑' m : ℤ, Complex.exp (-(ε : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) ^ 2) from
      tsum_congr fun m ↦ by
        congr 1; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]; push_cast
        field_simp [Real.pi_ne_zero]; ring,
    show ∑' n : ℤ, Complex.exp (-Real.pi * ((Real.pi / ε : ℝ) : ℂ) * (n : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * (t : ℂ)) * (n : ℂ)) =
      ∑' n : ℤ, Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) from
      tsum_congr fun n ↦ by congr 1; push_cast; ring] at hpoisson
  have hp : periodizeQuasi ν (approxModeFun ν k ε) t =
      Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
        (((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
          ∑' m : ℤ, Complex.exp (-(ε : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) ^ 2)) := by
    rw [periodizeQuasi_apply, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [approxModeFun]
    have hm_int : Complex.exp (-(2 * Real.pi * Complex.I * ((k * m : ℤ) : ℂ))) = 1 := by
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((k * m : ℤ) : ℂ)) =
        ((-(k * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-(k * m))
    calc Complex.exp (2 * Real.pi * Complex.I * m * ν) *
          (((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k + ν) * ↑(t - (m : ℝ))) *
            Complex.exp (-(ε : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) ^ 2))
        = (Complex.exp (2 * Real.pi * Complex.I * m * ν) *
            Complex.exp (2 * Real.pi * Complex.I * (k + ν) * ↑(t - (m : ℝ)))) *
            (((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(ε : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) ^ 2)) := by ring
      _ = (Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((k * m : ℤ) : ℂ)))) *
            (((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(ε : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) ^ 2)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = _ := by rw [hm_int, mul_one]
  have hsum_n : Summable (fun n : ℤ ↦ Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
      2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) :=
    (summable_exp_neg_mul_abs (div_pos (sq_pos_of_pos Real.pi_pos) hε)).of_norm_bounded fun n ↦ by
      rw [norm_exp_neg_pi_sq_div]; refine Real.exp_le_exp.mpr ?_
      have hsq : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        simpa [Int.cast_abs, Int.natCast_natAbs] using natAbs_le_sq_real n
      nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hε]
  rw [hp, ← hpoisson, hsum_n.tsum_eq_add_tsum_ite 0]
  have h0 : Complex.exp (-Real.pi ^ 2 * ((0 : ℤ) : ℂ) ^ 2 / (ε : ℂ) +
      2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ)) = 1 := by simp
  rw [h0]; ring

private lemma norm_periodizeQuasi_approxModeFun_sub_le (ν : ℝ) (k : ℤ) {r₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) (t : ℝ) :
    ‖periodizeQuasi ν (approxModeFun ν k (Real.pi ^ 2 / (-Real.log r₀))) t -
        Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)‖ ≤
      2 * (r₀ / (1 - r₀)) := by
  let ε : ℝ := Real.pi ^ 2 / (-Real.log r₀)
  have hε : 0 < ε := div_pos (sq_pos_of_pos Real.pi_pos) (neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt))
  rw [periodizeQuasi_approxModeFun ν k hε t, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) + (ν : ℂ)) * (t : ℂ) =
      ((2 * Real.pi * ((k : ℝ) + ν) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  let g_dom : ℤ → ℝ := fun n ↦ if n = 0 then 0 else r₀ ^ n.natAbs
  have hg_even : g_dom.Even := fun n ↦ by simp [g_dom]
  have hgeom : Summable (fun m : ℕ ↦ r₀ ^ m) := summable_geometric_of_lt_one hr₀_pos.le hr₀_lt
  have hg_sum : Summable g_dom := summable_int_iff_summable_nat_and_neg.mpr
    ⟨Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g_dom]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g_dom]; split_ifs <;> simp [pow_nonneg hr₀_pos.le]) hgeom,
     Summable.of_nonneg_of_le (fun _ ↦ by dsimp [g_dom]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [g_dom]; split_ifs <;> simp [pow_nonneg hr₀_pos.le]) hgeom⟩
  have hg_tsum : ∑' n : ℤ, g_dom n = 2 * (r₀ / (1 - r₀)) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_sum]
    have hpnat : (∑' n : ℕ+, g_dom n) = r₀ / (1 - r₀) := by
      rw [show (fun n : ℕ+ ↦ g_dom n) = fun n : ℕ+ ↦ r₀ ^ (n : ℕ) from
        funext fun n ↦ by simp [g_dom, n.ne_zero],
        tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ r₀ ^ n)]
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr₀_pos.le hr₀_lt]; ring
    simp only [g_dom, ↓reduceIte, zero_add, nsmul_eq_mul, Nat.cast_ofNat, hpnat]
  have hbd : ∀ n : ℤ, ‖if n = 0 then (0 : ℂ) else
      Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ≤ g_dom n := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn, g_dom]
    · simp only [hn, ↓reduceIte, g_dom]
      rw [norm_exp_neg_pi_sq_div, ← Real.exp_log hr₀_pos, ← Real.exp_nat_mul, Real.exp_le_exp,
        show -(Real.pi ^ 2 / ε) = Real.log r₀ by dsimp only [ε]; field_simp [Real.pi_ne_zero]]
      nlinarith [natAbs_le_sq_real n, Real.log_neg hr₀_pos hr₀_lt]
  have hsum_c := hg_sum.of_norm_bounded hbd
  calc ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else
        Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
          2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖
      ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else
          Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (ε : ℂ) +
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ := norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' n : ℤ, g_dom n := hsum_c.norm.tsum_le_tsum hbd hg_sum
    _ = 2 * (r₀ / (1 - r₀)) := hg_tsum

/-- Every basis mode `quasiPeriodicMode ν k` can be arbitrarily closely approximated in
`QuasiPeriodicL2 ν` by `periodizeQuasiLp ν` applied to a Gaussian-truncated exponential in
`W(L∞, ℓ¹) ∩ S₀(ℝ)`. -/
theorem approx_quasiPeriodicMode_periodizeQuasiLp (ν : ℝ) (k : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : ℝ → ℂ) (hg : MemWienerShiftSpace g),
      MemFeichtingerAlgebra g ∧ ‖periodizeQuasiLp ν hg - quasiPeriodicMode ν k‖ < δ := by
  let r₀ : ℝ := min (1 / 2) (δ / 5)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_lt : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let ε : ℝ := Real.pi ^ 2 / (-Real.log r₀)
  have hε : 0 < ε := div_pos (sq_pos_of_pos Real.pi_pos) (neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt))
  let hg := memWienerShiftSpace_approxModeFun ν k hε
  refine ⟨approxModeFun ν k ε, hg, memFeichtingerAlgebra_approxModeFun ν k hε, ?_⟩
  have hbd : ∀ t : ℝ, ‖periodizeQuasi ν (approxModeFun ν k ε) t -
      Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)‖ ≤ 4 * r₀ := fun t ↦ by
    have h1r : 1 / 2 ≤ 1 - r₀ := by linarith [min_le_left (1 / 2 : ℝ) (δ / 5)]
    calc ‖periodizeQuasi ν (approxModeFun ν k ε) t -
          Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)‖
        ≤ 2 * (r₀ / (1 - r₀)) := norm_periodizeQuasi_approxModeFun_sub_le ν k hr₀_pos hr₀_lt t
      _ ≤ 2 * (r₀ / (1 / 2)) := by gcongr
      _ = 4 * r₀ := by ring
  have hsq_le : ‖periodizeQuasiLp ν hg - quasiPeriodicMode ν k‖ ^ 2 ≤ (4 * r₀) ^ 2 := by
    rw [norm_sq_eq_integral_Ico]
    have h_ae : (fun t : ℝ ↦ ‖((periodizeQuasiLp ν hg - quasiPeriodicMode ν k :
        QuasiPeriodicL2 ν) : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
        fun t : ℝ ↦ ‖periodizeQuasi ν (approxModeFun ν k ε) t -
          Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)‖ ^ 2 := by
      filter_upwards [coeFn_coe_Ico (periodizeQuasiLp ν hg - quasiPeriodicMode ν k),
        coeFn_coe_Ico (periodizeQuasiLp ν hg), coeFn_coe_Ico (quasiPeriodicMode ν k),
        Lp.coeFn_sub (periodizeQuasiLp ν hg).toIcoLp (quasiPeriodicMode ν k).toIcoLp,
        coeFn_periodizeQuasiLp_Ico ν hg, coeFn_quasiPeriodicMode_Ico ν k]
        with t hsub h1 h2 hlp hp hm
      rw [hsub, toIcoLp_sub, hlp, Pi.sub_apply, ← h1, ← h2, hp, hm]
    rw [integral_congr_ae h_ae]
    have := isProbabilityMeasure_Ico
    calc ∫ t in Set.Ico (0 : ℝ) 1, ‖periodizeQuasi ν (approxModeFun ν k ε) t -
            Complex.exp (2 * Real.pi * Complex.I * (k + ν) * t)‖ ^ 2
        ≤ ∫ _ in Set.Ico (0 : ℝ) 1, (4 * r₀) ^ 2 :=
          integral_mono_ae (((memLp_Ico_coe _).norm.integrable_sq).congr h_ae)
            (integrable_const _) (.of_forall fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2)
      _ = (4 * r₀) ^ 2 := by simp [Measure.real]
  have hnorm_le : ‖periodizeQuasiLp ν hg - quasiPeriodicMode ν k‖ ≤ 4 * r₀ := by
    nlinarith [norm_nonneg (periodizeQuasiLp ν hg - quasiPeriodicMode ν k)]
  exact hnorm_le.trans_lt (by linarith [min_le_right (1 / 2 : ℝ) (δ / 5)])

/-- Density of `Σ_ν (W(L∞, ℓ¹) ∩ S₀(ℝ))` in `QuasiPeriodicL2 ν`. -/
theorem dense_periodizeQuasiLp_memFeichtingerAlgebra (ν : ℝ) :
    Dense {f : QuasiPeriodicL2 ν |
      ∃ (g : ℝ → ℂ) (hg : MemWienerShiftSpace g),
        MemFeichtingerAlgebra g ∧ f = periodizeQuasiLp ν hg} := by
  let S : Set (QuasiPeriodicL2 ν) :=
    {f | ∃ (g : ℝ → ℂ) (hg : MemWienerShiftSpace g),
      MemFeichtingerAlgebra g ∧ f = periodizeQuasiLp ν hg}
  let M : Submodule ℂ (QuasiPeriodicL2 ν) :=
    { carrier := S
      zero_mem' := by
        have hg0 : MemWienerShiftSpace (0 : ℝ → ℂ) :=
          memWienerShiftSpace_of_exp_decay aestronglyMeasurable_zero one_pos le_rfl fun _ ↦ by simp
        refine ⟨0, hg0, ⟨hg0.memLp_two, ?_⟩, QuasiPeriodicL2.ext_ae_Ico ?_⟩
        · have h0 : (fun p : ℝ × ℝ ↦ stft gaussianWindowLp (hg0.memLp_two.toLp 0) p.1 p.2) =
              fun _ ↦ 0 := funext fun p ↦ by
            rw [show hg0.memLp_two.toLp (0 : ℝ → ℂ) = 0 from
              Lp.ext (hg0.memLp_two.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm),
              stft_zero_right]
          rw [h0]; exact integrable_zero _ _ _
        · filter_upwards [coeFn_coe_Ico (0 : QuasiPeriodicL2 ν),
            Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)),
            coeFn_periodizeQuasiLp_Ico ν hg0] with t h0 hz hp
          rw [h0, toIcoLp_zero, hz, hp, periodizeQuasi_apply]; simp
      add_mem' := by
        rintro _ _ ⟨g₁, hg₁, ⟨h1, hi1⟩, rfl⟩ ⟨g₂, hg₂, ⟨h2, hi2⟩, rfl⟩
        refine ⟨fun t ↦ g₁ t + g₂ t, hg₁.add hg₂, ⟨(hg₁.add hg₂).memLp_two, ?_⟩,
          QuasiPeriodicL2.ext_ae_Ico ?_⟩
        · have hsum : (hg₁.add hg₂).memLp_two.toLp (fun t ↦ g₁ t + g₂ t) =
              h1.toLp g₁ + h2.toLp g₂ := Lp.ext (by
            filter_upwards [(hg₁.add hg₂).memLp_two.coeFn_toLp,
              Lp.coeFn_add (h1.toLp g₁) (h2.toLp g₂), h1.coeFn_toLp, h2.coeFn_toLp]
              with t a b c d
            rw [a, b, Pi.add_apply, c, d])
          simp_rw [hsum, stft_add_right]; exact hi1.add hi2
        · filter_upwards [coeFn_coe_Ico (periodizeQuasiLp ν hg₁ + periodizeQuasiLp ν hg₂),
            Lp.coeFn_add (periodizeQuasiLp ν hg₁).toIcoLp (periodizeQuasiLp ν hg₂).toIcoLp,
            coeFn_coe_Ico (periodizeQuasiLp ν hg₁), coeFn_coe_Ico (periodizeQuasiLp ν hg₂),
            coeFn_periodizeQuasiLp_Ico ν (hg₁.add hg₂), coeFn_periodizeQuasiLp_Ico ν hg₁,
            coeFn_periodizeQuasiLp_Ico ν hg₂] with t ha hl h1' h2' hp12 hp1 hp2
          rw [ha, toIcoLp_add, hl, Pi.add_apply, ← h1', ← h2', hp1, hp2, hp12,
            periodizeQuasi_apply, periodizeQuasi_apply, periodizeQuasi_apply]
          simpa only [mul_add] using ((summable_periodizeQuasi_term ν hg₁ t).tsum_add
            (summable_periodizeQuasi_term ν hg₂ t)).symm
      smul_mem' := by
        rintro c _ ⟨g, hg, ⟨h, hi⟩, rfl⟩
        refine ⟨fun t ↦ c * g t, hg.const_mul c, ⟨(hg.const_mul c).memLp_two, ?_⟩,
          QuasiPeriodicL2.ext_ae_Ico ?_⟩
        · have hsm : (hg.const_mul c).memLp_two.toLp (fun t ↦ c * g t) = c • h.toLp g :=
            Lp.ext (by
              filter_upwards [(hg.const_mul c).memLp_two.coeFn_toLp,
                Lp.coeFn_smul c (h.toLp g), h.coeFn_toLp] with t a b d
              rw [a, b, Pi.smul_apply, smul_eq_mul, d])
          simp_rw [hsm, stft_smul_right]; exact hi.const_mul c
        · filter_upwards [coeFn_coe_Ico (c • periodizeQuasiLp ν hg),
            Lp.coeFn_smul c (periodizeQuasiLp ν hg).toIcoLp,
            coeFn_coe_Ico (periodizeQuasiLp ν hg),
            coeFn_periodizeQuasiLp_Ico ν (hg.const_mul c),
            coeFn_periodizeQuasiLp_Ico ν hg] with t hs hl h1 hpc hp
          rw [hs, toIcoLp_smul, hl, Pi.smul_apply, smul_eq_mul, ← h1, hp, hpc,
            periodizeQuasi_apply, periodizeQuasi_apply, ← tsum_mul_left]
          exact tsum_congr fun k ↦ by ring }
  have hmodes_mem : ∀ k : ℤ, quasiPeriodicModeBasis ν k ∈ M.topologicalClosure := fun k ↦ by
    rw [quasiPeriodicModeBasis_apply]
    change quasiPeriodicMode ν k ∈ (M.topologicalClosure : Set (QuasiPeriodicL2 ν))
    rw [Submodule.topologicalClosure_coe]
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨g, hg, hf, hlt⟩ := approx_quasiPeriodicMode_periodizeQuasiLp ν k hδ
    exact ⟨periodizeQuasiLp ν hg, ⟨g, hg, hf, rfl⟩, by simpa only [dist_eq_norm, norm_sub_rev]⟩
  have hspan_le := Submodule.topologicalClosure_minimal
    (Submodule.span ℂ (Set.range (quasiPeriodicModeBasis ν)))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmodes_mem)) M.isClosed_topologicalClosure
  rw [(quasiPeriodicModeBasis ν).dense_span, top_le_iff] at hspan_le
  intro x
  have hx : x ∈ (M.topologicalClosure : Set (QuasiPeriodicL2 ν)) := hspan_le ▸ trivial
  rw [Submodule.topologicalClosure_coe] at hx
  exact hx

/-- The periodization map `Σ_ν` from `W(L∞, ℓ¹)` to `QuasiPeriodicL2 ν` has dense range. -/
theorem denseRange_periodizeQuasiLp (ν : ℝ) :
    DenseRange (fun g : {g : ℝ → ℂ // MemWienerShiftSpace g} ↦ periodizeQuasiLp ν g.2) := by
  refine (dense_periodizeQuasiLp_memFeichtingerAlgebra ν).mono ?_
  rintro _ ⟨g, hg, _, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩

/-! ### 5. Jacobi theta with characteristics and Poisson summation identity -/

/-- Classical Jacobi theta function with characteristics `a, b : ℂ`:
`θ_{a, b}(z, τ) = ∑' k : ℤ, exp (i π (k + a)² τ + 2π i (k + a) (z + b))`. -/
def jacobiThetaChar (a b z τ : ℂ) : ℂ :=
  ∑' k : ℤ, Complex.exp (Complex.I * Real.pi * ((k : ℂ) + a) ^ 2 * τ +
    2 * Real.pi * Complex.I * ((k : ℂ) + a) * (z + b))

/-- Definitional equation for `Gabor.jacobiThetaChar`. -/
theorem jacobiThetaChar_def (a b z τ : ℂ) : jacobiThetaChar a b z τ =
    ∑' k : ℤ, Complex.exp (Complex.I * Real.pi * ((k : ℂ) + a) ^ 2 * τ +
      2 * Real.pi * Complex.I * ((k : ℂ) + a) * (z + b)) := by rfl

/-- Pointwise evaluation of `Gabor.jacobiThetaChar`. -/
@[simp, grind =]
theorem jacobiThetaChar_apply (a b z τ : ℂ) : jacobiThetaChar a b z τ =
    ∑' k : ℤ, Complex.exp (Complex.I * Real.pi * ((k : ℂ) + a) ^ 2 * τ +
      2 * Real.pi * Complex.I * ((k : ℂ) + a) * (z + b)) := by rfl

/-- Relationship between `jacobiThetaChar` and Mathlib's two-variable Jacobi theta function
`jacobiTheta₂`: `θ_{a, b}(z, τ) = exp (i π a² τ + 2π i a (z + b)) * θ(z + b + a τ, τ)`. -/
theorem jacobiThetaChar_eq_mul_jacobiTheta₂ (a b z τ : ℂ) :
    jacobiThetaChar a b z τ =
      Complex.exp (Complex.I * Real.pi * a ^ 2 * τ +
        2 * Real.pi * Complex.I * a * (z + b)) *
        jacobiTheta₂ (z + b + a * τ) τ := by
  rw [jacobiThetaChar_apply, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

/-- Poisson summation identity for the quasi-periodized time-frequency shifted Gaussian window:
`Σ_ν (π(x, ξ) g₀)(t) = 2^{1/4} exp (2π i ξ t) * θ_{ξ - ν, x}(-t, i)`. -/
theorem periodizeQuasi_timeFreqShiftFun_gaussianWindow (ν x ξ t : ℝ) :
    periodizeQuasi ν (timeFreqShiftFun x ξ gaussianWindow) t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        jacobiThetaChar (ξ - ν) x (-t) Complex.I := by
  let b : ℂ := ((t - x : ℝ) : ℂ) + Complex.I * ((ν - ξ : ℝ) : ℂ)
  have hpoisson := Complex.tsum_exp_neg_quadratic (a := (1 : ℂ)) (by simp) b
  rw [Complex.one_cpow, div_one, one_mul, mul_one, div_one] at hpoisson
  let pre : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
    Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2)
  have hmul := congrArg (fun w : ℂ ↦ pre * w) hpoisson
  have hlhs : pre * ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 +
      2 * Real.pi * b * (k : ℂ)) =
      periodizeQuasi ν (timeFreqShiftFun x ξ gaussianWindow) t := by
    rw [← tsum_mul_left, periodizeQuasi_apply]
    refine tsum_congr fun k ↦ ?_
    rw [timeFreqShiftFun_apply, gaussianWindow_apply,
      show pre * Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 + 2 * Real.pi * b * (k : ℂ)) =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
            (Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2) *
              Complex.exp (-(Real.pi : ℂ) * (k : ℂ) ^ 2 + 2 * Real.pi * b * (k : ℂ)))) by
        simp only [pre]; ring,
      ← Complex.exp_add, ← Complex.exp_add]
    have hrhs_k : Complex.exp (2 * Real.pi * Complex.I * k * ν) *
        (Complex.exp (2 * Real.pi * Complex.I * ξ * ↑(t - k)) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi * (t - ↑k - x) ^ 2 : ℝ)))) =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * k * ν +
            (2 * Real.pi * Complex.I * ξ * ↑(t - k) + -(Real.pi * (t - ↑k - x) ^ 2 : ℝ))) := by
      calc _ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * k * ν) *
              (Complex.exp (2 * Real.pi * Complex.I * ξ * ↑(t - k)) *
                Complex.exp (-(Real.pi * (t - ↑k - x) ^ 2 : ℝ)))) := by ring
        _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]
    rw [hrhs_k]
    congr 2; simp only [b]; push_cast; ring
  have hrhs : pre * ∑' n : ℤ, Complex.exp (-Real.pi * ((n : ℂ) + Complex.I * b) ^ 2) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        jacobiThetaChar (ξ - ν) x (-t) Complex.I := by
    rw [jacobiThetaChar_apply, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show pre * Complex.exp (-Real.pi * ((n : ℂ) + Complex.I * b) ^ 2) =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
          (Complex.exp (-(Real.pi : ℂ) * ((t - x : ℝ) : ℂ) ^ 2) *
            Complex.exp (-Real.pi * ((n : ℂ) + Complex.I * b) ^ 2)) by
        simp only [pre]; ring, ← Complex.exp_add]
    congr 2
    have hI : Complex.I * b = Complex.I * ((t - x : ℝ) : ℂ) + ((ξ - ν : ℝ) : ℂ) := by
      dsimp only [b]; rw [mul_add, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
    rw [hI]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  exact hlhs.symm.trans (hmul.trans hrhs)

/-- The theta-Gabor system `𝒢_ν(g₀, Z) = {Σ_ν(π(z₁, z₂) g₀) : z = z₁ + i z₂ ∈ Z}` in
`QuasiPeriodicL2 ν`. -/
def thetaGaborFamily (ν : ℝ) (Z : Set ℂ) (z : Z) : QuasiPeriodicL2 ν :=
  periodizeQuasiLp ν
    (MemWienerShiftSpace.timeFreqShift memWienerShiftSpace_gaussianWindow z.1.re z.1.im)

/-- Definitional equation for `thetaGaborFamily`. -/
theorem thetaGaborFamily_def (ν : ℝ) (Z : Set ℂ) (z : Z) : thetaGaborFamily ν Z z =
    periodizeQuasiLp ν
      (MemWienerShiftSpace.timeFreqShift memWienerShiftSpace_gaussianWindow z.1.re z.1.im) := by
  rfl

/-- Almost-everywhere theta-function representation of `thetaGaborFamily ν Z z` on `ℝ`. -/
theorem coeFn_thetaGaborFamily (ν : ℝ) (Z : Set ℂ) (z : Z) :
    (thetaGaborFamily ν Z z : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (z.1.im : ℂ) * (t : ℂ)) *
        jacobiThetaChar (z.1.im - ν) z.1.re (-t) Complex.I := by
  filter_upwards [coeFn_periodizeQuasiLp ν
    (MemWienerShiftSpace.timeFreqShift memWienerShiftSpace_gaussianWindow z.1.re z.1.im)] with
    t ht
  rw [thetaGaborFamily_def, ht, periodizeQuasi_timeFreqShiftFun_gaussianWindow]

/-- Inner-product pairing for `thetaGaborFamily`:
`⟪f, thetaGaborFamily ν Z z⟫_{L²_ν(0, 1)} = ∫ t, conj (f t) * π(Re z, Im z) g₀ t`. -/
theorem inner_thetaGaborFamily_eq_integral (ν : ℝ) (Z : Set ℂ) (z : Z)
    (f : QuasiPeriodicL2 ν) :
    ⟪f, thetaGaborFamily ν Z z⟫_ℂ =
      ∫ t : ℝ, conj (f t) * timeFreqShiftFun z.1.re z.1.im gaussianWindow t :=
  inner_periodizeQuasiLp_timeFreqShiftFun_eq_integral ν f memWienerShiftSpace_gaussianWindow
    z.1.re z.1.im

end Papers.arxiv_2412_21094
