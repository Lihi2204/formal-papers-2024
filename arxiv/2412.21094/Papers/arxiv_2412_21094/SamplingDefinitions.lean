module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.BeurlingDensity
public import Papers.arxiv_2412_21094.CylinderBargmann

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cylindrical Fock Sampling Definitions, Weyl Invariance, and Local Oscillation Estimates

Formalization of sampling sets in `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` and
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` from `arXiv:2412.21094v2`, together with:
1. Weighted sample supremum `cylinderSampleInfNorm`, `IsCylinderFockInfSamplingSet`,
   `IsCylinderFockSamplingSet`, and equivalence with weighted `ℓ²(Z)` sampling inequalities.
2. Invariance of sampling sets and Beurling densities under modulo-`1` strip translations
   `reduceStripShift w Z = (fun z ↦ reduceStrip (z + w)) '' Z` and reduction to `ν = 0`.
3. Uniform Lipschitz oscillation estimate on `MemCylinderFockInf α ν` (`\cite[Lemma 3.1]{seip1}`),
   disk mean-value Gaussian bounds, and uniform Bessel/tail bounds for `δ`-separated sequences.
4. Separated thinning for `F_{∞,ν}^α` sampling sets (Lemma 3, `\label{sub-sam}`).

## Main declarations

- `cylinderSampleInfNorm`, `IsCylinderFockInfSamplingSet`, `IsCylinderFockSamplingSet`,
  `isCylinderFockSamplingSet_iff_tsum`
- `HasCylinderLowerSamplingConst`, `cylinderSamplingLowerConst`, `HasCylinderUpperSamplingConst`,
  `cylinderSamplingUpperConst`, `HasCylinderFockInfSamplingConst`, `cylinderFockInfSamplingConst`
- `reduceStripShift`, `cylinderLowerBeurlingDensity_reduceStripShift`,
  `cylinderUpperBeurlingDensity_reduceStripShift`, `reduceStrip_image_star_of_subset`,
  `IsCylinderFockInfSamplingSet.reduceStripShift`, `isCylinderFockInfSamplingSet_nuZero_iff`,
  `IsCylinderFockSamplingSet.reduceStripShift`, `isCylinderFockSamplingSet_nuZero_iff`,
  `cylinderFockInfSamplingConst_reduceStripShift`, `cylinderSamplingLowerConst_reduceStripShift`,
  `cylinderSamplingUpperConst_reduceStripShift`
- `MemCylinderFockInf.norm_mul_exp_sub_le`,
  `tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith`,
  `tsum_tail_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith`,
  `IsCylinderFockInfSamplingSet.exists_isCylinderSeparated_subset`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Definition 1 (`L513`–`L533`): `cylinderSampleInfNorm`, `IsCylinderFockInfSamplingSet`,
  `IsCylinderFockSamplingSet`, `isCylinderFockSamplingSet_iff_tsum`,
  `cylinderSamplingLowerConst` ($M_2^-$), `cylinderSamplingUpperConst` ($M_2^+$),
  `cylinderFockInfSamplingConst` ($M_\infty$).
- Weyl translation invariance (`L730`–`L752`): `IsCylinderFockInfSamplingSet.reduceStripShift`,
  `IsCylinderFockSamplingSet.reduceStripShift`, `isCylinderFockInfSamplingSet_nuZero_iff`,
  `isCylinderFockSamplingSet_nuZero_iff`, `cylinderFockInfSamplingConst_reduceStripShift`,
  `cylinderSamplingLowerConst_reduceStripShift`, `cylinderSamplingUpperConst_reduceStripShift`.
- Oscillation & Lemma 3 (`L808`–`L842`): `MemCylinderFockInf.norm_mul_exp_sub_le`,
  `IsCylinderFockInfSamplingSet.exists_isCylinderSeparated_subset`.

## Formalization notes

None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise Function

namespace Papers.arxiv_2412_21094

/-! ### 1. Definitions of `F_{∞,ν}^α` and `F_{2,ν}^α` Sampling Sets -/

/-- Weighted sample supremum `‖F | Z‖_{∞, α} = sup_{z ∈ Z} ‖F z‖ exp (-(α / 2) ‖z‖²)`. -/
@[expose] def cylinderSampleInfNorm (α : ℝ) (Z : Set ℂ) (F : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z)

theorem cylinderSampleInfNorm_def (α : ℝ) (Z : Set ℂ) (F : ℂ → ℂ) :
    cylinderSampleInfNorm α Z F =
      sSup ((fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' Z) := rfl

/-- Nonnegativity of `cylinderSampleInfNorm`. -/
theorem cylinderSampleInfNorm_nonneg (α : ℝ) (Z : Set ℂ) (F : ℂ → ℂ) :
    0 ≤ cylinderSampleInfNorm α Z F := by
  rw [cylinderSampleInfNorm_def]
  exact Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- Upper bound `cylinderSampleInfNorm α Z F ≤ cylinderFockInfNorm α F`. -/
theorem cylinderSampleInfNorm_le_cylinderFockInfNorm {α ν : ℝ} (Z : Set ℂ)
    {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F) :
    cylinderSampleInfNorm α Z F ≤ cylinderFockInfNorm α F := by
  by_cases hne : Z.Nonempty
  · rw [cylinderSampleInfNorm_def]
    exact csSup_le (hne.image _) fun _ ⟨z, _, heq⟩ ↦ heq ▸ hF.norm_mul_exp_le z
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [cylinderSampleInfNorm_def, hne, image_empty, Real.sSup_empty]
    exact cylinderFockInfNorm_nonneg α F

/-- Monotonicity of `cylinderSampleInfNorm` in `Z` when `Z₂ ⊆ cylinderStrip` and `F ∈ F_{∞,ν}^α`. -/
theorem cylinderSampleInfNorm_mono {α ν : ℝ} {Z₁ Z₂ : Set ℂ} (hsub : Z₁ ⊆ Z₂)
    (hZ₂ : Z₂ ⊆ cylinderStrip) {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F) :
    cylinderSampleInfNorm α Z₁ F ≤ cylinderSampleInfNorm α Z₂ F := by
  by_cases hne : Z₁.Nonempty
  · rw [cylinderSampleInfNorm_def, cylinderSampleInfNorm_def]
    exact csSup_le (hne.image _) fun _ ⟨z, hz, heq⟩ ↦
      heq ▸ le_csSup (hF.2.2.mono (image_mono hZ₂)) (mem_image_of_mem _ (hsub hz))
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [cylinderSampleInfNorm_def, hne, image_empty, Real.sSup_empty]
    exact cylinderSampleInfNorm_nonneg α Z₂ F

/-- Pointwise evaluation bound from `cylinderSampleInfNorm`. -/
theorem norm_mul_exp_le_cylinderSampleInfNorm {α ν : ℝ} {Z : Set ℂ}
    (hZ : Z ⊆ cylinderStrip) {F : ℂ → ℂ} (hF : MemCylinderFockInf α ν F)
    {z : ℂ} (hz : z ∈ Z) :
    ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ cylinderSampleInfNorm α Z F := by
  rw [cylinderSampleInfNorm_def]
  exact le_csSup (hF.2.2.mono (image_mono hZ)) (mem_image_of_mem _ hz)

/-- `Z ⊆ cylinderStrip` is a sampling set for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`M_\infty(Z, \alpha) < \infty`). -/
def IsCylinderFockInfSamplingSet (α ν : ℝ) (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧ ∃ M : ℝ, 0 < M ∧
    ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F →
      cylinderFockInfNorm α F ≤ M * cylinderSampleInfNorm α Z F

theorem isCylinderFockInfSamplingSet_def (α ν : ℝ) (Z : Set ℂ) :
    IsCylinderFockInfSamplingSet α ν Z =
      (Z ⊆ cylinderStrip ∧ ∃ M : ℝ, 0 < M ∧
        ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F →
          cylinderFockInfNorm α F ≤ M * cylinderSampleInfNorm α Z F) := by
  simp only [IsCylinderFockInfSamplingSet]

/-- `Z ⊆ cylinderStrip` is a set of sampling for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`
(Definition 1 of `arXiv:2412.21094v2`, stated via canonical `RKHS.IsSamplingSet`). -/
def IsCylinderFockSamplingSet (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧ ∃ A B : ℝ, RKHS.IsSamplingSet (CylinderFockSpace α ν) Z A B

theorem isCylinderFockSamplingSet_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    IsCylinderFockSamplingSet α ν Z =
      (Z ⊆ cylinderStrip ∧ ∃ A B : ℝ, RKHS.IsSamplingSet (CylinderFockSpace α ν) Z A B) := by
  simp only [IsCylinderFockSamplingSet]

/-- Equivalence between `IsCylinderFockSamplingSet α ν Z` and two-sided weighted `ℓ²(Z)`
sampling inequalities `A' ‖F‖² ≤ ∑' z : Z, ‖F z‖² exp (-α ‖z‖²) ≤ B' ‖F‖²`. -/
theorem isCylinderFockSamplingSet_iff_tsum (α ν : ℝ) [hα : Fact (0 < α)] (Z : Set ℂ) :
    IsCylinderFockSamplingSet α ν Z ↔
      Z ⊆ cylinderStrip ∧ ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
        ∀ F : CylinderFockSpace α ν,
          Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
          A' * ‖F‖ ^ 2 ≤ ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ∧
          ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B' * ‖F‖ ^ 2 := by
  have hpos : 0 < α := hα.out
  have hc₁ : 0 < cylinderKernelLowerBound α := cylinderKernelLowerBound_pos hpos
  have hc₁₂ : cylinderKernelLowerBound α ≤ cylinderFockPointwiseConst α :=
    (cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (ν := ν) (α := α) 0).trans
      (norm_cylinderFockKernel_mul_exp_le (ν := ν) (α := α) 0)
  have hc₂ : 0 < cylinderFockPointwiseConst α := hc₁.trans_le hc₁₂
  have hterm_pinch : ∀ (F : CylinderFockSpace α ν) (z : ℂ),
      (cylinderFockPointwiseConst α)⁻¹ ^ 2 * (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
        ‖F z‖ ^ 2 / ‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ ^ 2 ∧
      ‖F z‖ ^ 2 / ‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ ^ 2 ≤
        (cylinderKernelLowerBound α)⁻¹ ^ 2 * (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
    intro F z
    rw [← cylinderFockKernel_def, div_eq_mul_inv, ← inv_pow]
    have hlo := cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (ν := ν) (α := α) z
    have hhi := norm_cylinderFockKernel_mul_exp_le (ν := ν) (α := α) z
    have hker_pos : 0 < ‖cylinderFockKernel α ν z‖ := norm_cylinderFockKernel_pos z
    have hexp_eq : Real.exp (-α * ‖z‖ ^ 2) = (Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
    have hinv_lo : (cylinderFockPointwiseConst α)⁻¹ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        ‖cylinderFockKernel α ν z‖⁻¹ := by
      rw [inv_mul_le_iff₀ hc₂]
      calc Real.exp (-(α / 2) * ‖z‖ ^ 2)
          = ‖cylinderFockKernel α ν z‖⁻¹ *
              (‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hker_pos.ne', one_mul]
        _ ≤ ‖cylinderFockKernel α ν z‖⁻¹ * cylinderFockPointwiseConst α :=
            mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hker_pos.le)
        _ = cylinderFockPointwiseConst α * ‖cylinderFockKernel α ν z‖⁻¹ := mul_comm _ _
    have hinv_hi : ‖cylinderFockKernel α ν z‖⁻¹ ≤
        (cylinderKernelLowerBound α)⁻¹ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
      rw [le_inv_mul_iff₀ hc₁]
      calc cylinderKernelLowerBound α * ‖cylinderFockKernel α ν z‖⁻¹
          ≤ (‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) *
              ‖cylinderFockKernel α ν z‖⁻¹ :=
            mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hker_pos.le)
        _ = Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
            rw [mul_comm ‖cylinderFockKernel α ν z‖, mul_assoc,
              mul_inv_cancel₀ hker_pos.ne', mul_one]
    have hsq_lo : ((cylinderFockPointwiseConst α)⁻¹ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2 ≤
        ‖cylinderFockKernel α ν z‖⁻¹ ^ 2 :=
      (sq_le_sq₀ (by positivity) (inv_nonneg.mpr hker_pos.le)).mpr hinv_lo
    have hsq_hi : ‖cylinderFockKernel α ν z‖⁻¹ ^ 2 ≤
        ((cylinderKernelLowerBound α)⁻¹ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2 :=
      (sq_le_sq₀ (inv_nonneg.mpr hker_pos.le) (by positivity)).mpr hinv_hi
    rw [mul_pow, ← hexp_eq] at hsq_lo hsq_hi
    refine ⟨?_, ?_⟩
    · calc (cylinderFockPointwiseConst α)⁻¹ ^ 2 * (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
          = ‖F z‖ ^ 2 * ((cylinderFockPointwiseConst α)⁻¹ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by ring
        _ ≤ ‖F z‖ ^ 2 * ‖cylinderFockKernel α ν z‖⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_lo (sq_nonneg _)
    · calc ‖F z‖ ^ 2 * ‖cylinderFockKernel α ν z‖⁻¹ ^ 2
          ≤ ‖F z‖ ^ 2 * ((cylinderKernelLowerBound α)⁻¹ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_hi (sq_nonneg _)
        _ = (cylinderKernelLowerBound α)⁻¹ ^ 2 * (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by ring
  rw [isCylinderFockSamplingSet_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨A, B, hS⟩
    rw [RKHS.isSamplingSet_iff] at hS
    obtain ⟨hA, hAB, _, hF⟩ := hS
    refine ⟨A * (cylinderKernelLowerBound α) ^ 2, B * (cylinderFockPointwiseConst α) ^ 2,
      by positivity, mul_le_mul hAB ((sq_le_sq₀ hc₁.le hc₂.le).mpr hc₁₂)
        (sq_nonneg _) (hA.le.trans hAB),
      fun F ↦ ?_⟩
    obtain ⟨hsum_k, hlo_k, hhi_k⟩ := hF F
    have hsum_w : Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
      have hdom : Summable (fun z : Z ↦ (cylinderFockPointwiseConst α) ^ 2 *
          (‖F z‖ ^ 2 / ‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ ^ 2)) := hsum_k.mul_left _
      refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_) hdom
      have hp := (hterm_pinch F z.1).1
      have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (cylinderFockPointwiseConst α))
      field_simp [hc₂.ne'] at hmul
      simpa [neg_mul, mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using hmul
    refine ⟨hsum_w, ?_, ?_⟩
    · have hts := Summable.tsum_le_tsum (fun z : Z ↦ (hterm_pinch F z.1).2) hsum_k
        (hsum_w.mul_left _)
      rw [tsum_mul_left] at hts
      have hmul := mul_le_mul_of_nonneg_left (hlo_k.trans hts)
        (sq_nonneg (cylinderKernelLowerBound α))
      field_simp [hc₁.ne'] at hmul
      simpa [neg_mul, mul_assoc, mul_comm, mul_left_comm] using hmul
    · have hts := Summable.tsum_le_tsum (fun z : Z ↦ (hterm_pinch F z.1).1)
        (hsum_w.mul_left _) hsum_k
      rw [tsum_mul_left] at hts
      have hmul := mul_le_mul_of_nonneg_left (hts.trans hhi_k)
        (sq_nonneg (cylinderFockPointwiseConst α))
      field_simp [hc₂.ne'] at hmul
      simpa [neg_mul, mul_assoc, mul_comm, mul_left_comm] using hmul
  · rintro ⟨A', B', hA', hA'B', hF⟩
    refine ⟨A' * (cylinderFockPointwiseConst α)⁻¹ ^ 2, B' * (cylinderKernelLowerBound α)⁻¹ ^ 2, ?_⟩
    rw [RKHS.isSamplingSet_iff]
    refine ⟨by positivity, mul_le_mul hA'B'
      ((sq_le_sq₀ (inv_nonneg.mpr hc₂.le) (inv_nonneg.mpr hc₁.le)).mpr (inv_anti₀ hc₁ hc₁₂))
      (sq_nonneg _) (hA'.le.trans hA'B'),
      fun z _ ↦ by rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z,
      fun F ↦ ?_⟩
    obtain ⟨hsum_w, hlo_w, hhi_w⟩ := hF F
    have hsum_k : Summable (fun z : Z ↦
        ‖F z‖ ^ 2 / ‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ (hterm_pinch F z.1).2)
        (hsum_w.mul_left _)
    refine ⟨hsum_k, ?_, ?_⟩
    · have hts := Summable.tsum_le_tsum (fun z : Z ↦ (hterm_pinch F z.1).1)
        (hsum_w.mul_left _) hsum_k
      rw [tsum_mul_left] at hts
      calc A' * (cylinderFockPointwiseConst α)⁻¹ ^ 2 * ‖F‖ ^ 2
          = (cylinderFockPointwiseConst α)⁻¹ ^ 2 * (A' * ‖F‖ ^ 2) := by ring
        _ ≤ (cylinderFockPointwiseConst α)⁻¹ ^ 2 *
              ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlo_w (sq_nonneg _)
        _ ≤ _ := hts
    · have hts := Summable.tsum_le_tsum (fun z : Z ↦ (hterm_pinch F z.1).2)
        hsum_k (hsum_w.mul_left _)
      rw [tsum_mul_left] at hts
      exact hts.trans ((mul_le_mul_of_nonneg_left hhi_w (sq_nonneg _)).trans_eq (by ring))

/-- `M > 0` is a valid lower `L²`-sampling constant for `Z` in `CylinderFockSpace α ν`, meaning
`‖F‖ ≤ M ‖F | Z‖_{2, α}` whenever `F | Z ∈ ℓ²_α(Z)` (Definition 1, `L514`–`L518`). -/
def HasCylinderLowerSamplingConst (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ F : CylinderFockSpace α ν,
    Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) →
      ‖F‖ ^ 2 ≤ M ^ 2 * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)

theorem hasCylinderLowerSamplingConst_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (M : ℝ) :
    HasCylinderLowerSamplingConst α ν Z M =
      (0 < M ∧ ∀ F : CylinderFockSpace α ν,
        Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) →
          ‖F‖ ^ 2 ≤ M ^ 2 * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
  simp only [HasCylinderLowerSamplingConst]

theorem HasCylinderLowerSamplingConst.mono {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ} {M M' : ℝ}
    (hM : HasCylinderLowerSamplingConst α ν Z M) (hMM' : M ≤ M') :
    HasCylinderLowerSamplingConst α ν Z M' := by
  refine ⟨hM.1.trans_le hMM', fun F hsum ↦ (hM.2 F hsum).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hM.1.le hMM' 2)
    (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- Optimal lower `L²`-sampling constant `M_2^-(Z, α)` of Definition 1 (`L514`–`L518`). -/
def cylinderSamplingLowerConst (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) : ℝ :=
  sInf {M : ℝ | HasCylinderLowerSamplingConst α ν Z M}

theorem cylinderSamplingLowerConst_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    cylinderSamplingLowerConst α ν Z =
      sInf {M : ℝ | HasCylinderLowerSamplingConst α ν Z M} := by
  simp only [cylinderSamplingLowerConst]

theorem cylinderSamplingLowerConst_nonneg (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    0 ≤ cylinderSamplingLowerConst α ν Z := by
  rw [cylinderSamplingLowerConst_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.le

theorem cylinderSamplingLowerConst_le_of_has {α ν M : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hM : HasCylinderLowerSamplingConst α ν Z M) :
    cylinderSamplingLowerConst α ν Z ≤ M := by
  rw [cylinderSamplingLowerConst_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hM

theorem exists_hasCylinderLowerSamplingConst_of_lt {α ν M : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hex : ∃ M₀, HasCylinderLowerSamplingConst α ν Z M₀)
    (hlt : cylinderSamplingLowerConst α ν Z < M) :
    HasCylinderLowerSamplingConst α ν Z M := by
  rw [cylinderSamplingLowerConst_def] at hlt
  have hbdd : BddBelow {M : ℝ | HasCylinderLowerSamplingConst α ν Z M} := ⟨0, fun _ h ↦ h.1.le⟩
  obtain ⟨M₀, hM₀, hM₀_lt⟩ := (csInf_lt_iff hbdd hex).mp hlt
  exact hM₀.mono hM₀_lt.le

theorem IsCylinderFockSamplingSet.exists_hasCylinderLowerSamplingConst {α ν : ℝ}
    [Fact (0 < α)] {Z : Set ℂ} (hZ : IsCylinderFockSamplingSet α ν Z) :
    ∃ M, HasCylinderLowerSamplingConst α ν Z M := by
  obtain ⟨_, A', B', hA', _, hF⟩ := (isCylinderFockSamplingSet_iff_tsum α ν Z).mp hZ
  refine ⟨(Real.sqrt A')⁻¹, by positivity, fun F _ ↦ ?_⟩
  obtain ⟨_, hlo, _⟩ := hF F
  rw [inv_pow, Real.sq_sqrt hA'.le]
  calc ‖F‖ ^ 2 = A'⁻¹ * (A' * ‖F‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hA'.ne', one_mul]
    _ ≤ A'⁻¹ * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hA'.le)

theorem HasCylinderLowerSamplingConst.isCylinderFockSamplingSet_of_bessel {α ν M B : ℝ}
    [Fact (0 < α)] {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    (hM : HasCylinderLowerSamplingConst α ν Z M) (hB : 0 < B)
    (hBessel : ∀ F : CylinderFockSpace α ν,
      Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B * ‖F‖ ^ 2) :
    IsCylinderFockSamplingSet α ν Z := by
  refine (isCylinderFockSamplingSet_iff_tsum α ν Z).mpr ?_
  let A' : ℝ := min (M ^ 2)⁻¹ B
  have hA' : 0 < A' := lt_min (inv_pos.mpr (sq_pos_of_pos hM.1)) hB
  refine ⟨hZ_sub, A', B, hA', min_le_right _ _, fun F ↦ ?_⟩
  obtain ⟨hsum, hup⟩ := hBessel F
  refine ⟨hsum, ?_, hup⟩
  have hlo : (M ^ 2)⁻¹ * ‖F‖ ^ 2 ≤ ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
    have hMsq : 0 < M ^ 2 := sq_pos_of_pos hM.1
    calc (M ^ 2)⁻¹ * ‖F‖ ^ 2 ≤
          (M ^ 2)⁻¹ * (M ^ 2 * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hM.2 F hsum) (inv_nonneg.mpr hMsq.le)
      _ = ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hMsq.ne', one_mul]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖F‖)).trans hlo

/-- `m ≥ 0` is a valid upper `L²`-sampling constant for `Z` in `CylinderFockSpace α ν`, meaning
`m ‖F | Z‖_{2, α} ≤ ‖F‖` (Definition 1, `L528`–`L532`). -/
def HasCylinderUpperSamplingConst (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ F : CylinderFockSpace α ν,
    Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      m ^ 2 * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ ‖F‖ ^ 2

theorem hasCylinderUpperSamplingConst_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (m : ℝ) :
    HasCylinderUpperSamplingConst α ν Z m =
      (0 ≤ m ∧ ∀ F : CylinderFockSpace α ν,
        Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
          m ^ 2 * ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ ‖F‖ ^ 2) := by
  simp only [HasCylinderUpperSamplingConst]

/-- Optimal upper `L²`-sampling constant `M_2^+(Z, α)` of Definition 1 (`L528`–`L532`). -/
def cylinderSamplingUpperConst (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) : ℝ :=
  sSup {m : ℝ | HasCylinderUpperSamplingConst α ν Z m}

theorem cylinderSamplingUpperConst_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    cylinderSamplingUpperConst α ν Z =
      sSup {m : ℝ | HasCylinderUpperSamplingConst α ν Z m} := by
  simp only [cylinderSamplingUpperConst]

theorem cylinderSamplingUpperConst_nonneg (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    0 ≤ cylinderSamplingUpperConst α ν Z := by
  rw [cylinderSamplingUpperConst_def]
  exact Real.sSup_nonneg fun _ h ↦ h.1

/-- `M > 0` is a valid `F_{∞,ν}^α`-sampling constant for `Z` (Definition 1, `L520`–`L524`). -/
def HasCylinderFockInfSamplingConst (α ν : ℝ) (Z : Set ℂ) (M : ℝ) : Prop :=
  0 < M ∧ ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F →
    cylinderFockInfNorm α F ≤ M * cylinderSampleInfNorm α Z F

theorem hasCylinderFockInfSamplingConst_def (α ν : ℝ) (Z : Set ℂ) (M : ℝ) :
    HasCylinderFockInfSamplingConst α ν Z M =
      (0 < M ∧ ∀ F : ℂ → ℂ, MemCylinderFockInf α ν F →
        cylinderFockInfNorm α F ≤ M * cylinderSampleInfNorm α Z F) := by
  simp only [HasCylinderFockInfSamplingConst]

/-- Optimal `F_{∞,ν}^α`-sampling constant `M_∞(Z, α)` of Definition 1 (`L520`–`L524`). -/
def cylinderFockInfSamplingConst (α ν : ℝ) (Z : Set ℂ) : ℝ :=
  sInf {M : ℝ | HasCylinderFockInfSamplingConst α ν Z M}

theorem cylinderFockInfSamplingConst_def (α ν : ℝ) (Z : Set ℂ) :
    cylinderFockInfSamplingConst α ν Z =
      sInf {M : ℝ | HasCylinderFockInfSamplingConst α ν Z M} := by
  simp only [cylinderFockInfSamplingConst]

theorem cylinderFockInfSamplingConst_nonneg (α ν : ℝ) (Z : Set ℂ) :
    0 ≤ cylinderFockInfSamplingConst α ν Z := by
  rw [cylinderFockInfSamplingConst_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.le

theorem isCylinderFockInfSamplingSet_iff_exists_const (α ν : ℝ) (Z : Set ℂ) :
    IsCylinderFockInfSamplingSet α ν Z ↔
      Z ⊆ cylinderStrip ∧ ∃ M, HasCylinderFockInfSamplingConst α ν Z M := Iff.rfl

/-! ### 2. Modulo-1 Translation Invariance of Sampling Sets and Beurling Densities -/

/-- Image of `Z ⊆ cylinderStrip` under modulo-1 reduced translation `z ↦ reduceStrip (z + w)`. -/
def reduceStripShift (w : ℂ) (Z : Set ℂ) : Set ℂ :=
  (fun z : ℂ ↦ reduceStrip (z + w)) '' Z

theorem reduceStripShift_def (w : ℂ) (Z : Set ℂ) :
    reduceStripShift w Z = (fun z : ℂ ↦ reduceStrip (z + w)) '' Z := by
  simp only [reduceStripShift]

theorem reduceStripShift_subset_cylinderStrip (w : ℂ) (Z : Set ℂ) :
    reduceStripShift w Z ⊆ cylinderStrip := by
  rintro _ ⟨z, _, rfl⟩; exact reduceStrip_mem_cylinderStrip _

theorem reduceStripShift_zero {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    reduceStripShift 0 Z = Z := by
  ext z; simp only [reduceStripShift_def, mem_image, add_zero]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ by rwa [← heq, reduceStrip_eq_self_of_mem (hZ hw)],
    fun hz ↦ ⟨z, hz, reduceStrip_eq_self_of_mem (hZ hz)⟩⟩

theorem reduceStripShift_neg_reduceStripShift {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) (w : ℂ) :
    reduceStripShift (-w) (reduceStripShift w Z) = Z := by
  ext z; simp only [reduceStripShift_def, mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : reduceStrip (u + w) + (-w) = (u + (-⌊(u + w).re⌋ : ℤ)) := by
      rw [reduceStrip_def]; push_cast; ring
    rw [h1, reduceStrip_add_int, reduceStrip_eq_self_of_mem (hZ hu)]
    exact hu
  · intro hz
    refine ⟨reduceStrip (z + w), ⟨z, hz, rfl⟩, ?_⟩
    have h1 : reduceStrip (z + w) + (-w) = (z + (-⌊(z + w).re⌋ : ℤ)) := by
      rw [reduceStrip_def]; push_cast; ring
    rw [h1, reduceStrip_add_int, reduceStrip_eq_self_of_mem (hZ hz)]

theorem injOn_reduceStrip_add {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) (w : ℂ) :
    Set.InjOn (fun z : ℂ ↦ reduceStrip (z + w)) Z :=
  fun _ hz₁ _ hz₂ heq ↦ reduceStrip_injOn_cylinderStrip w (hZ hz₁) (hZ hz₂) heq

private def equivReduceStripShift {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) (w : ℂ) :
    Z ≃ ↥(reduceStripShift w Z) where
  toFun z := ⟨reduceStrip (z.1 + w), z.1, z.2, rfl⟩
  invFun u := ⟨Classical.choose u.2, (Classical.choose_spec u.2).1⟩
  left_inv z := Subtype.ext (injOn_reduceStrip_add hZ w
    (Classical.choose_spec (⟨z.1, z.2, rfl⟩ : reduceStrip (z.1 + w) ∈ reduceStripShift w Z)).1
    z.2 (Classical.choose_spec (⟨z.1, z.2, rfl⟩ : reduceStrip (z.1 + w) ∈ reduceStripShift w Z)).2)
  right_inv u := Subtype.ext (Classical.choose_spec u.2).2

/-- Cardinality of `reduceStripShift w Z ∩ stripRect u r` equals
`(Z ∩ stripRect (u - w) r).ncard`. -/
theorem ncard_reduceStripShift_inter_stripRect {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    (w u : ℂ) (r : ℝ) :
    (reduceStripShift w Z ∩ stripRect u r).ncard = (Z ∩ stripRect (u - w) r).ncard := by
  have himg : reduceStripShift w Z ∩ stripRect u r =
      (fun z : ℂ ↦ reduceStrip (z + w)) '' (Z ∩ stripRect (u - w) r) := by
    ext ζ
    simp only [reduceStripShift_def, mem_inter_iff, mem_image, mem_stripRect_iff, sub_im]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, _, hlo, hhi⟩
      simp only [reduceStrip_im, add_im] at hlo hhi
      exact ⟨z, ⟨hz, hZ hz, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨z, ⟨hz, _, hlo, hhi⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, reduceStrip_mem_cylinderStrip _, ?_, ?_⟩
      · simp only [reduceStrip_im, add_im]; linarith
      · simp only [reduceStrip_im, add_im]; linarith
  rw [himg]
  exact ((injOn_reduceStrip_add hZ w).mono inter_subset_left).ncard_image

/-- Invariance of `cylinderLowerBeurlingDensity` under `reduceStripShift w`. -/
theorem cylinderLowerBeurlingDensity_reduceStripShift {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) (w : ℂ) :
    cylinderLowerBeurlingDensity (reduceStripShift w Z) = cylinderLowerBeurlingDensity Z := by
  rw [cylinderLowerBeurlingDensity_def, cylinderLowerBeurlingDensity_def]
  have hmin : ∀ r : ℝ,
      cylinderMinRectCount (reduceStripShift w Z) r = cylinderMinRectCount Z r := fun r ↦ by
    apply le_antisymm
    · rw [le_cylinderMinRectCount_iff]; intro u _
      have hsr : stripRect (reduceStrip (u + w) - w) r = stripRect u r := by
        ext z; simp [mem_stripRect_iff]
      rw [← hsr, ← ncard_reduceStripShift_inter_stripRect hZ]
      exact cylinderMinRectCount_le_ncard (reduceStripShift w Z) r (reduceStrip_mem_cylinderStrip _)
    · rw [le_cylinderMinRectCount_iff]; intro u _
      have hsr : stripRect (reduceStrip (u - w)) r = stripRect (u - w) r := by
        ext z; simp [mem_stripRect_iff]
      rw [ncard_reduceStripShift_inter_stripRect hZ, ← hsr]
      exact cylinderMinRectCount_le_ncard Z r (reduceStrip_mem_cylinderStrip _)
  simp_rw [hmin]

/-- Invariance of `HasBoundedStripCounts` under `reduceStripShift w`. -/
theorem HasBoundedStripCounts.reduceStripShift {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    (hZ : HasBoundedStripCounts Z) (w : ℂ) :
    HasBoundedStripCounts (Papers.arxiv_2412_21094.reduceStripShift w Z) := by
  rw [hasBoundedStripCounts_def] at hZ ⊢
  obtain ⟨_, K, hK⟩ := hZ
  refine ⟨reduceStripShift_subset_cylinderStrip w Z, K, fun u _ ↦ ?_⟩
  have hsr : stripRect (reduceStrip (u - w)) 1 = stripRect (u - w) 1 := by
    ext z; simp [mem_stripRect_iff]
  have hfin : (Papers.arxiv_2412_21094.reduceStripShift w Z ∩ stripRect u 1).Finite := by
    have himg : Papers.arxiv_2412_21094.reduceStripShift w Z ∩ stripRect u 1 =
        (fun z : ℂ ↦ reduceStrip (z + w)) '' (Z ∩ stripRect (u - w) 1) := by
      ext ζ; simp only [reduceStripShift_def, mem_inter_iff, mem_image, mem_stripRect_iff, sub_im]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, _, hlo, hhi⟩
        simp only [reduceStrip_im, add_im] at hlo hhi
        exact ⟨z, ⟨hz, hZ_sub hz, by linarith, by linarith⟩, rfl⟩
      · rintro ⟨z, ⟨hz, _, hlo, hhi⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, reduceStrip_mem_cylinderStrip _, ?_, ?_⟩
        · simp only [reduceStrip_im, add_im]; linarith
        · simp only [reduceStrip_im, add_im]; linarith
    rw [himg, ← hsr]
    exact ((hK (reduceStrip (u - w)) (reduceStrip_mem_cylinderStrip _)).1).image _
  refine ⟨hfin, ?_⟩
  rw [ncard_reduceStripShift_inter_stripRect hZ_sub, ← hsr]
  exact (hK (reduceStrip (u - w)) (reduceStrip_mem_cylinderStrip _)).2

/-- Invariance of `cylinderUpperBeurlingDensity` under `reduceStripShift w`
when `HasBoundedStripCounts Z`. -/
theorem cylinderUpperBeurlingDensity_reduceStripShift {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    (hZ : HasBoundedStripCounts Z) (w : ℂ) :
    cylinderUpperBeurlingDensity (Papers.arxiv_2412_21094.reduceStripShift w Z) =
      cylinderUpperBeurlingDensity Z := by
  have hZw := hZ.reduceStripShift hZ_sub w
  rw [cylinderUpperBeurlingDensity_def, cylinderUpperBeurlingDensity_def]
  have hmax : ∀ r : ℝ, 0 < r →
      cylinderMaxRectCount (Papers.arxiv_2412_21094.reduceStripShift w Z) r =
        cylinderMaxRectCount Z r := fun r hr ↦ by
    apply le_antisymm
    · rw [cylinderMaxRectCount_le_iff hZw hr]; intro u _
      have hsr : stripRect (reduceStrip (u - w)) r = stripRect (u - w) r := by
        ext z; simp [mem_stripRect_iff]
      rw [ncard_reduceStripShift_inter_stripRect hZ_sub, ← hsr]
      exact ncard_le_cylinderMaxRectCount hZ hr (reduceStrip_mem_cylinderStrip _)
    · rw [cylinderMaxRectCount_le_iff hZ hr]; intro u _
      have hsr : stripRect (reduceStrip (u + w) - w) r = stripRect u r := by
        ext z; simp [mem_stripRect_iff]
      rw [← hsr, ← ncard_reduceStripShift_inter_stripRect hZ_sub]
      exact ncard_le_cylinderMaxRectCount hZw hr (reduceStrip_mem_cylinderStrip _)
  refine Filter.limsup_congr ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hmax r hr]

/-- `reduceStrip '' (star '' Z) = star '' Z` when `Z ⊆ cylinderStrip`. -/
theorem reduceStrip_image_star_of_subset {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    reduceStrip '' (star '' Z) = star '' Z := by
  ext z; simp only [mem_image, star_def]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hws := hZ hw
    exact ⟨w, hw, (reduceStrip_eq_self_of_mem
      (mem_cylinderStrip_iff.mpr ⟨by simpa using hws.1, by simpa using hws.2⟩)).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have hws := hZ hw
    exact ⟨conj w, ⟨w, hw, rfl⟩, reduceStrip_eq_self_of_mem
      (mem_cylinderStrip_iff.mpr ⟨by simpa using hws.1, by simpa using hws.2⟩)⟩

/-- Sample supremum invariance under `cylinderWeylRaw α w` and `reduceStripShift w`. -/
theorem cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift {α ν : ℝ}
    {F : ℂ → ℂ} (hqp : IsCylinderQuasiPeriodic α ν F) (w : ℂ) (Z : Set ℂ) :
    cylinderSampleInfNorm α (reduceStripShift w Z) (cylinderWeylRaw α w F) =
      cylinderSampleInfNorm α Z F := by
  rw [cylinderSampleInfNorm_def, cylinderSampleInfNorm_def]
  refine congrArg sSup ?_
  ext r; simp only [reduceStripShift_def, mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hqp' := isCylinderQuasiPeriodic_cylinderWeylRaw hqp w
    rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic hqp' (z + w),
      norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨reduceStrip (z + w), ⟨z, hz, rfl⟩, ?_⟩
    have hqp' := isCylinderQuasiPeriodic_cylinderWeylRaw hqp w
    rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic hqp' (z + w),
      norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]

/-- `cylinderWeylRaw α w` preserves `MemCylinderFockInf` up to parameter shift
`ν ↦ ν - (α / π) w.im` and preserves `cylinderFockInfNorm`. -/
theorem memCylinderFockInf_cylinderWeylRaw {α ν : ℝ} {F : ℂ → ℂ}
    (hF : MemCylinderFockInf α ν F) (w : ℂ) :
    MemCylinderFockInf α (ν - (α / Real.pi) * w.im) (cylinderWeylRaw α w F) ∧
      cylinderFockInfNorm α (cylinderWeylRaw α w F) = cylinderFockInfNorm α F := by
  have hqp' := isCylinderQuasiPeriodic_cylinderWeylRaw hF.2.1 w
  have himg : (fun z : ℂ ↦ ‖cylinderWeylRaw α w F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ''
      cylinderStrip =
      (fun z : ℂ ↦ ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) '' cylinderStrip := by
    rw [image_norm_mul_exp_cylinderStrip_eq_univ hqp',
      image_norm_mul_exp_cylinderStrip_eq_univ hF.2.1]
    ext r; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z - w, by rwa [← norm_cylinderWeylRaw_mul_exp α w F z]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z + w, by rw [norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]; exact hz⟩⟩
  refine ⟨⟨?_, hqp', ?_⟩, ?_⟩
  · have := hF.1
    have hfun : cylinderWeylRaw α w F = fun z : ℂ ↦
        Complex.exp ((α : ℂ) * z * starRingEnd ℂ w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) * F (z - w) :=
      funext (cylinderWeylRaw_apply α w F)
    rw [hfun]; fun_prop
  · rw [himg]; exact hF.2.2
  · rw [cylinderFockInfNorm_def, cylinderFockInfNorm_def, himg]

/-- Periodicity of `MemCylinderFockInf` in `ν ↦ ν + m` (`m : ℤ`). -/
theorem memCylinderFockInf_add_int_nu {α ν : ℝ} (m : ℤ) {F : ℂ → ℂ} :
    MemCylinderFockInf α (ν + (m : ℝ)) F ↔ MemCylinderFockInf α ν F := by
  have hqp : IsCylinderQuasiPeriodic α (ν + (m : ℝ)) F ↔ IsCylinderQuasiPeriodic α ν F := by
    refine ⟨fun h z k ↦ ?_, fun h z k ↦ ?_⟩
    · have h1 := h z k
      have hexp : 2 * Real.pi * Complex.I * (k : ℂ) * ((ν + (m : ℝ) : ℝ) : ℂ) +
          (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ) =
          (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
            (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) +
            ((k * m : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rwa [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h1
    · have h1 := h z k
      have hexp : 2 * Real.pi * Complex.I * (k : ℂ) * ((ν + (m : ℝ) : ℝ) : ℂ) +
          (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ) =
          (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
            (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) +
            ((k * m : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact h1
  simp only [memCylinderFockInf_iff, hqp]

private lemma cylinderWeylRaw_cancel (α : ℝ) (w : ℂ) (G : ℂ → ℂ) (z : ℂ) :
    cylinderWeylRaw α w (cylinderWeylRaw α (-w) G) z = G z := by
  simp only [cylinderWeylRaw_apply, sub_neg_eq_add, sub_add_cancel, map_neg, norm_neg]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : (α : ℂ) * z * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ) +
      ((α : ℂ) * (z - w) * -conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have hcw : conj w * w = (‖w‖ ^ 2 : ℂ) := Complex.conj_mul' w
    push_cast; linear_combination (α : ℂ) * hcw
  rw [h0, Complex.exp_zero, one_mul]

/-- Invariance of `IsCylinderFockInfSamplingSet` under `reduceStripShift w` when
`w.im ∈ (π / α) ℤ` (`L730`–`L752`). -/
theorem IsCylinderFockInfSamplingSet.reduceStripShift {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ}
    (hZ : IsCylinderFockInfSamplingSet α ν Z) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderFockInfSamplingSet α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) := by
  obtain ⟨_, M, hM, hSamp⟩ := hZ
  obtain ⟨m, hm⟩ := hw
  refine ⟨reduceStripShift_subset_cylinderStrip w Z, M, hM, fun G hG ↦ ?_⟩
  let F := cylinderWeylRaw α (-w) G
  have hF_raw := memCylinderFockInf_cylinderWeylRaw hG (-w)
  have hnu_eq : ν - (α / Real.pi) * (-w).im = ν + (m : ℝ) := by
    simp only [neg_im, hm]; field_simp [hα.ne', Real.pi_pos.ne']; ring
  have hF : MemCylinderFockInf α ν F :=
    (memCylinderFockInf_add_int_nu m).mp (hnu_eq ▸ hF_raw.1)
  have hG_eq : G = cylinderWeylRaw α w F :=
    funext fun z ↦ (cylinderWeylRaw_cancel α w G z).symm
  rw [hG_eq, (memCylinderFockInf_cylinderWeylRaw hF w).2,
    cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 w Z]
  exact hSamp F hF

/-- Reduction of `IsCylinderFockInfSamplingSet α ν Z` (`Z ⊆ cylinderStrip`) to `ν = 0` via
vertical shift `i ν π / α`. -/
theorem isCylinderFockInfSamplingSet_nuZero_iff {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) :
    IsCylinderFockInfSamplingSet α ν Z ↔
      IsCylinderFockInfSamplingSet α 0
        (Papers.arxiv_2412_21094.reduceStripShift
          (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) Z) := by
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  have hw₀ : ν - (α / Real.pi) * w₀.im = 0 := by
    simp only [w₀, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
    field_simp [hα.ne', Real.pi_pos.ne']; ring
  constructor
  · rintro ⟨_, M, hM, hSamp⟩
    refine ⟨reduceStripShift_subset_cylinderStrip w₀ Z, M, hM, fun G hG ↦ ?_⟩
    let F := cylinderWeylRaw α (-w₀) G
    have hF_raw := memCylinderFockInf_cylinderWeylRaw hG (-w₀)
    have hnu_neg : (0 : ℝ) - (α / Real.pi) * (-w₀).im = ν := by
      simp only [neg_im]; linarith
    have hF : MemCylinderFockInf α ν F := hnu_neg ▸ hF_raw.1
    have hG_eq : G = cylinderWeylRaw α w₀ F :=
      funext fun z ↦ (cylinderWeylRaw_cancel α w₀ G z).symm
    rw [hG_eq, (memCylinderFockInf_cylinderWeylRaw hF w₀).2,
      cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 w₀ Z]
    exact hSamp F hF
  · rintro ⟨_, M, hM, hSamp⟩
    refine ⟨hZ_sub, M, hM, fun F hF ↦ ?_⟩
    let G := cylinderWeylRaw α w₀ F
    have hG_raw := memCylinderFockInf_cylinderWeylRaw hF w₀
    have hG : MemCylinderFockInf α 0 G := hw₀ ▸ hG_raw.1
    rw [← hG_raw.2, ← cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 w₀ Z]
    exact hSamp G hG

/-- Invariance of `IsCylinderFockSamplingSet` under `reduceStripShift w` when
`w.im ∈ (π / α) ℤ` (`L730`–`L752`). -/
theorem IsCylinderFockSamplingSet.reduceStripShift {α ν : ℝ} [hα : Fact (0 < α)] {Z : Set ℂ}
    (hZ : IsCylinderFockSamplingSet α ν Z) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderFockSamplingSet α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) := by
  have hZ_sub : Z ⊆ cylinderStrip := hZ.1
  rw [isCylinderFockSamplingSet_iff_tsum] at hZ ⊢
  obtain ⟨_, A', B', hA', hA'B', hSamp⟩ := hZ
  refine ⟨reduceStripShift_subset_cylinderStrip w Z, A', B', hA', hA'B', fun G ↦ ?_⟩
  let F : CylinderFockSpace α ν := (cylinderWeyl α ν w hw).symm G
  have hG_eq : G = cylinderWeyl α ν w hw F := ((cylinderWeyl α ν w hw).apply_symm_apply G).symm
  have hnorm_eq : ‖G‖ = ‖F‖ := by rw [hG_eq, (cylinderWeyl α ν w hw).norm_map]
  let e := equivReduceStripShift hZ_sub w
  have hterm : ∀ z : Z,
      ‖G (e z)‖ ^ 2 * Real.exp (-α * ‖(e z : ℂ)‖ ^ 2) =
        ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := fun z ↦ by
    have hsq : ∀ (a r : ℝ), (a * Real.exp (-(α / 2) * r)) ^ 2 = a ^ 2 * Real.exp (-α * r) :=
      fun a r ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
    rw [← hsq, ← hsq]; congr 1
    change ‖G (reduceStrip (z.1 + w))‖ * Real.exp (-(α / 2) * ‖reduceStrip (z.1 + w)‖ ^ 2) = _
    rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic G.isCylinderQuasiPeriodic (z.1 + w),
      hG_eq, cylinderWeyl_apply, norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]
  obtain ⟨hsum_F, hlo_F, hhi_F⟩ := hSamp F
  have hsum_G : Summable (fun u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z) ↦
      ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2)) :=
    (e.summable_iff).mp (hsum_F.congr fun z ↦ (hterm z).symm)
  have htsum_eq : ∑' u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z),
      ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) =
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
    rw [← e.tsum_eq]; exact tsum_congr hterm
  rw [htsum_eq, hnorm_eq]
  exact ⟨hsum_G, hlo_F, hhi_F⟩

/-- Reduction of `IsCylinderFockSamplingSet α ν Z` (`Z ⊆ cylinderStrip`) to `ν = 0`. -/
theorem isCylinderFockSamplingSet_nuZero_iff {α ν : ℝ} [hα : Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) :
    IsCylinderFockSamplingSet α ν Z ↔
      IsCylinderFockSamplingSet α 0
        (Papers.arxiv_2412_21094.reduceStripShift
          (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) Z) := by
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  let e := equivReduceStripShift hZ_sub w₀
  have hsq : ∀ (a r : ℝ), (a * Real.exp (-(α / 2) * r)) ^ 2 = a ^ 2 * Real.exp (-α * r) :=
    fun a r ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
  rw [isCylinderFockSamplingSet_iff_tsum, isCylinderFockSamplingSet_iff_tsum]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, A', B', hA', hA'B', hSamp⟩
    refine ⟨reduceStripShift_subset_cylinderStrip w₀ Z, A', B', hA', hA'B', fun G ↦ ?_⟩
    let F : CylinderFockSpace α ν := (nuZeroEquiv α ν).symm G
    have hG_eq : G = nuZeroEquiv α ν F := ((nuZeroEquiv α ν).apply_symm_apply G).symm
    have hnorm_eq : ‖G‖ = ‖F‖ := by rw [hG_eq, (nuZeroEquiv α ν).norm_map]
    have hterm : ∀ z : Z,
        ‖G (e z)‖ ^ 2 * Real.exp (-α * ‖(e z : ℂ)‖ ^ 2) =
          ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := fun z ↦ by
      rw [← hsq, ← hsq]; congr 1
      change ‖G (reduceStrip (z.1 + w₀))‖ * Real.exp (-(α / 2) * ‖reduceStrip (z.1 + w₀)‖ ^ 2) = _
      rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic G.isCylinderQuasiPeriodic (z.1 + w₀),
        hG_eq, nuZeroEquiv_apply, norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]
    obtain ⟨hsum_F, hlo_F, hhi_F⟩ := hSamp F
    refine ⟨(e.summable_iff).mp (hsum_F.congr fun z ↦ (hterm z).symm), ?_, ?_⟩
    · rw [← e.tsum_eq, tsum_congr hterm, hnorm_eq]; exact hlo_F
    · rw [← e.tsum_eq, tsum_congr hterm, hnorm_eq]; exact hhi_F
  · rintro ⟨_, A', B', hA', hA'B', hSamp⟩
    refine ⟨hZ_sub, A', B', hA', hA'B', fun F ↦ ?_⟩
    let G : CylinderFockSpace α 0 := nuZeroEquiv α ν F
    have hnorm_eq : ‖F‖ = ‖G‖ := ((nuZeroEquiv α ν).norm_map F).symm
    have hterm : ∀ z : Z,
        ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
          ‖G (e z)‖ ^ 2 * Real.exp (-α * ‖(e z : ℂ)‖ ^ 2) := fun z ↦ by
      rw [← hsq, ← hsq]; congr 1
      change _ =
        ‖G (reduceStrip (z.1 + w₀))‖ * Real.exp (-(α / 2) * ‖reduceStrip (z.1 + w₀)‖ ^ 2)
      rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic G.isCylinderQuasiPeriodic (z.1 + w₀),
        nuZeroEquiv_apply, norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]
    obtain ⟨hsum_G, hlo_G, hhi_G⟩ := hSamp G
    have htsum_eq : ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        ∑' b : ↥(Papers.arxiv_2412_21094.reduceStripShift w₀ Z),
          ‖G b‖ ^ 2 * Real.exp (-α * ‖(b : ℂ)‖ ^ 2) := by
      rw [tsum_congr hterm]
      exact e.tsum_eq (fun b : ↥(Papers.arxiv_2412_21094.reduceStripShift w₀ Z) ↦
        ‖G b‖ ^ 2 * Real.exp (-α * ‖(b : ℂ)‖ ^ 2))
    refine ⟨((e.summable_iff).mpr hsum_G).congr fun z ↦ (hterm z).symm, ?_, ?_⟩
    · rw [htsum_eq, hnorm_eq]; exact hlo_G
    · rw [htsum_eq, hnorm_eq]; exact hhi_G

/-- Weyl translation invariance of `M_∞(Z, α)` under `reduceStripShift w` when
`w.im ∈ (π / α) ℤ` (`L738`–`L746`). -/
theorem hasCylinderFockInfSamplingConst_reduceStripShift_iff {α ν M : ℝ} (hα : 0 < α)
    {Z : Set ℂ} {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    HasCylinderFockInfSamplingConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) M ↔
      HasCylinderFockInfSamplingConst α ν Z M := by
  obtain ⟨m, hm⟩ := hw
  constructor
  · rintro ⟨hM, hSamp⟩
    refine ⟨hM, fun F hF ↦ ?_⟩
    let G := cylinderWeylRaw α w F
    have hG_raw := memCylinderFockInf_cylinderWeylRaw hF w
    have hnu_eq : ν - (α / Real.pi) * w.im = ν + ((-m : ℤ) : ℝ) := by
      rw [hm]; push_cast; field_simp [hα.ne', Real.pi_pos.ne']; ring
    have hG : MemCylinderFockInf α ν G :=
      (memCylinderFockInf_add_int_nu (-m)).mp (hnu_eq ▸ hG_raw.1)
    rw [← hG_raw.2, ← cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 w Z]
    exact hSamp G hG
  · rintro ⟨hM, hSamp⟩
    refine ⟨hM, fun G hG ↦ ?_⟩
    let F := cylinderWeylRaw α (-w) G
    have hF_raw := memCylinderFockInf_cylinderWeylRaw hG (-w)
    have hnu_eq : ν - (α / Real.pi) * (-w).im = ν + (m : ℝ) := by
      simp only [neg_im, hm]; field_simp [hα.ne', Real.pi_pos.ne']; ring
    have hF : MemCylinderFockInf α ν F :=
      (memCylinderFockInf_add_int_nu m).mp (hnu_eq ▸ hF_raw.1)
    have hG_eq : G = cylinderWeylRaw α w F :=
      funext fun z ↦ (cylinderWeylRaw_cancel α w G z).symm
    rw [hG_eq, (memCylinderFockInf_cylinderWeylRaw hF w).2,
      cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 w Z]
    exact hSamp F hF

/-- Exact equality `M_∞(reduceStripShift w Z, α) = M_∞(Z, α)` for `w.im ∈ (π / α) ℤ`
(`L738`–`L746`). -/
theorem cylinderFockInfSamplingConst_reduceStripShift {α ν : ℝ} (hα : 0 < α) {Z : Set ℂ}
    {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    cylinderFockInfSamplingConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) =
      cylinderFockInfSamplingConst α ν Z := by
  simp only [cylinderFockInfSamplingConst_def]
  congr 1; ext M
  exact hasCylinderFockInfSamplingConst_reduceStripShift_iff hα hw

private lemma hasCylinderSampling_weyl_transfer {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    let e := equivReduceStripShift hZ_sub w
    ∀ (G : CylinderFockSpace α ν),
      let F : CylinderFockSpace α ν := (cylinderWeyl α ν w hw).symm G
      ‖G‖ = ‖F‖ ∧
      (∀ z : Z, ‖G (e z)‖ ^ 2 * Real.exp (-α * ‖(e z : ℂ)‖ ^ 2) =
        ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
  intro e G F
  have hG_eq : G = cylinderWeyl α ν w hw F := ((cylinderWeyl α ν w hw).apply_symm_apply G).symm
  refine ⟨by rw [hG_eq, (cylinderWeyl α ν w hw).norm_map], fun z ↦ ?_⟩
  have hsq : ∀ (a r : ℝ), (a * Real.exp (-(α / 2) * r)) ^ 2 = a ^ 2 * Real.exp (-α * r) :=
    fun a r ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
  rw [← hsq, ← hsq]; congr 1
  change ‖G (reduceStrip (z.1 + w))‖ * Real.exp (-(α / 2) * ‖reduceStrip (z.1 + w)‖ ^ 2) = _
  rw [norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic G.isCylinderQuasiPeriodic (z.1 + w),
    hG_eq, cylinderWeyl_apply, norm_cylinderWeylRaw_mul_exp, add_sub_cancel_right]

/-- Weyl translation invariance of `HasCylinderLowerSamplingConst` (`L738`–`L746`). -/
theorem hasCylinderLowerSamplingConst_reduceStripShift_iff {α ν M : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    HasCylinderLowerSamplingConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) M ↔
      HasCylinderLowerSamplingConst α ν Z M := by
  let e := equivReduceStripShift hZ_sub w
  have htr := hasCylinderSampling_weyl_transfer (α := α) (ν := ν) hZ_sub hw
  constructor
  · rintro ⟨hM, hSamp⟩
    refine ⟨hM, fun F hsumF ↦ ?_⟩
    let G : CylinderFockSpace α ν := cylinderWeyl α ν w hw F
    have hF_eq : (cylinderWeyl α ν w hw).symm G = F := (cylinderWeyl α ν w hw).symm_apply_apply F
    obtain ⟨hnorm, hterm⟩ := htr G
    rw [hF_eq] at hnorm hterm
    have hsumG : Summable (fun u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z) ↦
        ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2)) :=
      (e.summable_iff).mp (hsumF.congr fun z ↦ (hterm z).symm)
    have htsum : ∑' u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z),
        ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) =
        ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
      rw [← e.tsum_eq]; exact tsum_congr hterm
    have h1 := hSamp G hsumG
    rwa [hnorm, htsum] at h1
  · rintro ⟨hM, hSamp⟩
    refine ⟨hM, fun G hsumG ↦ ?_⟩
    let F : CylinderFockSpace α ν := (cylinderWeyl α ν w hw).symm G
    obtain ⟨hnorm, hterm⟩ := htr G
    have hsumF : Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
      (e.summable_iff.mpr hsumG).congr hterm
    have htsum : ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        ∑' u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z),
          ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) := by
      rw [← e.tsum_eq]; exact (tsum_congr hterm).symm
    have h1 := hSamp F hsumF
    rwa [← hnorm, htsum] at h1

/-- Exact equality `M_2^-(reduceStripShift w Z, α) = M_2^-(Z, α)` for `w.im ∈ (π / α) ℤ`
(`L738`–`L746`). -/
theorem cylinderSamplingLowerConst_reduceStripShift {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    cylinderSamplingLowerConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) =
      cylinderSamplingLowerConst α ν Z := by
  simp only [cylinderSamplingLowerConst_def]
  congr 1; ext M
  exact hasCylinderLowerSamplingConst_reduceStripShift_iff hZ_sub hw

/-- Weyl translation invariance of `HasCylinderUpperSamplingConst` (`L738`–`L746`). -/
theorem hasCylinderUpperSamplingConst_reduceStripShift_iff {α ν m : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ k : ℤ, w.im = k * (Real.pi / α)) :
    HasCylinderUpperSamplingConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) m ↔
      HasCylinderUpperSamplingConst α ν Z m := by
  let e := equivReduceStripShift hZ_sub w
  have htr := hasCylinderSampling_weyl_transfer (α := α) (ν := ν) hZ_sub hw
  constructor
  · rintro ⟨hm, hSamp⟩
    refine ⟨hm, fun F ↦ ?_⟩
    let G : CylinderFockSpace α ν := cylinderWeyl α ν w hw F
    have hF_eq : (cylinderWeyl α ν w hw).symm G = F := (cylinderWeyl α ν w hw).symm_apply_apply F
    obtain ⟨hnorm, hterm⟩ := htr G
    rw [hF_eq] at hnorm hterm
    obtain ⟨hsumG, hleG⟩ := hSamp G
    have hsumF : Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
      (e.summable_iff.mpr hsumG).congr hterm
    have htsum : ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        ∑' u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z),
          ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) := by
      rw [← e.tsum_eq]; exact (tsum_congr hterm).symm
    refine ⟨hsumF, ?_⟩
    rwa [htsum, ← hnorm]
  · rintro ⟨hm, hSamp⟩
    refine ⟨hm, fun G ↦ ?_⟩
    let F : CylinderFockSpace α ν := (cylinderWeyl α ν w hw).symm G
    obtain ⟨hnorm, hterm⟩ := htr G
    obtain ⟨hsumF, hleF⟩ := hSamp F
    have hsumG : Summable (fun u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z) ↦
        ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2)) :=
      (e.summable_iff).mp (hsumF.congr fun z ↦ (hterm z).symm)
    have htsum : ∑' u : ↥(Papers.arxiv_2412_21094.reduceStripShift w Z),
        ‖G u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2) =
        ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
      rw [← e.tsum_eq]; exact tsum_congr hterm
    refine ⟨hsumG, ?_⟩
    dsimp only [F] at hleF
    rw [htsum, hnorm]; exact hleF

/-- Exact equality `M_2^+(reduceStripShift w Z, α) = M_2^+(Z, α)` for `w.im ∈ (π / α) ℤ`
(`L738`–`L746`). -/
theorem cylinderSamplingUpperConst_reduceStripShift {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ k : ℤ, w.im = k * (Real.pi / α)) :
    cylinderSamplingUpperConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) =
      cylinderSamplingUpperConst α ν Z := by
  simp only [cylinderSamplingUpperConst_def]
  congr 1; ext m
  exact hasCylinderUpperSamplingConst_reduceStripShift_iff hZ_sub hw

/-! ### 3. Local Oscillation Estimate (`\cite[Lemma 3.1]{seip1}`) and Mean-Value Tail Bounds -/

/-- Uniform Lipschitz oscillation bound on `MemCylinderFockInf α ν` (`\cite[Lemma 3.1]{seip1}`):
for `0 < α` and `‖z - w‖ ≤ 1`,
`|‖F z‖ exp (-(α/2) ‖z‖²) - ‖F w‖ exp (-(α/2) ‖w‖²)| ≤ (exp (2 α) + α) ‖F‖_{∞, α} ‖z - w‖`. -/
theorem MemCylinderFockInf.norm_mul_exp_sub_le {α ν : ℝ} (hα : 0 < α) {F : ℂ → ℂ}
    (hF : MemCylinderFockInf α ν F) {z w : ℂ} (hzw : ‖z - w‖ ≤ 1) :
    |‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) - ‖F w‖ * Real.exp (-(α / 2) * ‖w‖ ^ 2)| ≤
      (Real.exp (2 * α) + α) * cylinderFockInfNorm α F * ‖z - w‖ := by
  let G : ℂ → ℂ := cylinderWeylRaw α (-w) F
  let u : ℂ := z - w
  have hG_mem := (memCylinderFockInf_cylinderWeylRaw hF (-w)).1
  have hG_norm : cylinderFockInfNorm α G = cylinderFockInfNorm α F :=
    (memCylinderFockInf_cylinderWeylRaw hF (-w)).2
  have hC_nn : 0 ≤ cylinderFockInfNorm α F := cylinderFockInfNorm_nonneg α F
  have hGu : ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖G u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2) := by
    have h1 := norm_cylinderWeylRaw_mul_exp α (-w) F u
    simpa [G, u, sub_neg_eq_add, sub_add_cancel] using h1.symm
  have hG0 : ‖F w‖ * Real.exp (-(α / 2) * ‖w‖ ^ 2) = ‖G 0‖ := by
    have h1 := norm_cylinderWeylRaw_mul_exp α (-w) F 0
    simpa [G] using h1.symm
  have hderiv_le : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      ‖deriv G ζ‖ ≤ cylinderFockInfNorm α F * Real.exp (2 * α) := by
    intro ζ hζ
    have hsph : ∀ ξ ∈ sphere ζ 1, ‖G ξ‖ ≤ cylinderFockInfNorm α F * Real.exp (2 * α) := by
      intro ξ hξ
      have hξ_norm : ‖ξ‖ ≤ 2 := by
        rw [mem_sphere_iff_norm] at hξ
        rw [mem_closedBall, dist_zero_right] at hζ
        calc ‖ξ‖ = ‖(ξ - ζ) + ζ‖ := by ring_nf
          _ ≤ ‖ξ - ζ‖ + ‖ζ‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (le_of_eq hξ) hζ
          _ = 2 := by norm_num
      have hexp_le : Real.exp (α / 2 * ‖ξ‖ ^ 2) ≤ Real.exp (2 * α) :=
        Real.exp_le_exp.mpr (by
          have hsq4 : ‖ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ξ]
          nlinarith)
      exact (hG_mem.norm_le ξ).trans
        (by rw [hG_norm]; exact mul_le_mul_of_nonneg_left hexp_le hC_nn)
    have hcd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      hG_mem.1.diffContOnCl hsph
    simpa using hcd
  have hlip_G : ‖G u - G 0‖ ≤ cylinderFockInfNorm α F * Real.exp (2 * α) * ‖u‖ := by
    have hu_mem : u ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall, dist_zero_right] using hzw
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have hmv := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun ζ _ ↦ hG_mem.1.differentiableAt) hderiv_le h0_mem hu_mem
    simpa only [sub_zero] using hmv
  have hexp_lip : |Real.exp (-(α / 2) * ‖u‖ ^ 2) - 1| ≤ α * ‖u‖ := by
    have hnonpos : -(α / 2) * ‖u‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hnonpos)), neg_sub]
    have h1 := Real.add_one_le_exp (-(α / 2) * ‖u‖ ^ 2)
    have h2 : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith [norm_nonneg u, show ‖u‖ ≤ 1 from hzw]
    nlinarith
  rw [hGu, hG0]
  have hsplit : ‖G u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2) - ‖G 0‖ =
      (‖G u‖ - ‖G 0‖) * Real.exp (-(α / 2) * ‖u‖ ^ 2) +
        ‖G 0‖ * (Real.exp (-(α / 2) * ‖u‖ ^ 2) - 1) := by ring
  rw [hsplit]
  have hG0_le : ‖G 0‖ ≤ cylinderFockInfNorm α F := by
    rw [← hG0]; exact hF.norm_mul_exp_le w
  calc |(‖G u‖ - ‖G 0‖) * Real.exp (-(α / 2) * ‖u‖ ^ 2) +
          ‖G 0‖ * (Real.exp (-(α / 2) * ‖u‖ ^ 2) - 1)|
      ≤ |(‖G u‖ - ‖G 0‖) * Real.exp (-(α / 2) * ‖u‖ ^ 2)| +
          |‖G 0‖ * (Real.exp (-(α / 2) * ‖u‖ ^ 2) - 1)| := abs_add_le _ _
    _ = |‖G u‖ - ‖G 0‖| * Real.exp (-(α / 2) * ‖u‖ ^ 2) +
          ‖G 0‖ * |Real.exp (-(α / 2) * ‖u‖ ^ 2) - 1| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖G u - G 0‖ * 1 + cylinderFockInfNorm α F * (α * ‖u‖) :=
        add_le_add
          (mul_le_mul (abs_norm_sub_norm_le _ _)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
            (Real.exp_pos _).le (norm_nonneg _))
          (mul_le_mul hG0_le hexp_lip (abs_nonneg _) hC_nn)
    _ ≤ (cylinderFockInfNorm α F * Real.exp (2 * α) * ‖u‖) * 1 +
          cylinderFockInfNorm α F * (α * ‖u‖) := by linarith
    _ = (Real.exp (2 * α) + α) * cylinderFockInfNorm α F * ‖z - w‖ := by dsimp [u]; ring

/-- Uniform Bessel and tail bound for any `Z ⊆ cylinderStrip` with `δ`-separated `cylinderLift Z`
(`0 < δ ≤ 1`): summing `‖F z‖² exp (-α ‖z‖²)` over `{z : Z | R ≤ |z.im|}` is bounded by `C(α, δ)`
times the integral of `‖F ζ‖² exp (-α ‖ζ‖²)` over `{ζ ∈ cylinderStrip | R - δ / 2 ≤ |ζ.im|}`. -/
theorem tsum_tail_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith {α ν δ : ℝ} [hα : Fact (0 < α)]
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    (hZ_ud : Metric.IsUniformlyDiscreteWith δ (cylinderLift Z))
    (F : CylinderFockSpace α ν) (R : ℝ) :
    let tailSet : Set ℂ := {z ∈ Z | R ≤ |z.im|}
    let band : Set ℂ := {ζ ∈ cylinderStrip | R - δ / 2 ≤ |ζ.im|}
    Summable (fun z : tailSet ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : tailSet, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤
        (3 * (α / Real.pi) * (Real.exp (α * (δ / 2) ^ 2) / (α * (δ / 2) ^ 2))) *
          ∫ ζ in band, ‖F ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2) := by
  intro tailSet band
  have hpos : 0 < α := hα.out
  have hr : 0 < δ / 2 := half_pos hδ
  let c : ℝ := Real.exp (α * (δ / 2) ^ 2) / (α * (δ / 2) ^ 2)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hZ_ud_pair := Metric.isUniformlyDiscreteWith_iff.mp hZ_ud
  have hdisj : Pairwise (Disjoint on fun z : tailSet ↦ Metric.ball (z : ℂ) (δ / 2)) := by
    intro z₁ z₂ hne
    refine Metric.ball_disjoint_ball ?_
    have hz₁_lift : (z₁ : ℂ) ∈ cylinderLift Z := subset_cylinderLift Z z₁.2.1
    have hz₂_lift : (z₂ : ℂ) ∈ cylinderLift Z := subset_cylinderLift Z z₂.2.1
    have hne' : (z₁ : ℂ) ≠ (z₂ : ℂ) := Subtype.coe_ne_coe.mpr hne
    have hd := hZ_ud_pair.2 (z₁ : ℂ) hz₁_lift (z₂ : ℂ) hz₂_lift hne'
    linarith
  let g : ℂ → ℝ := fun ζ ↦ ‖F ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2)
  have hg_nn : ∀ ζ, 0 ≤ g ζ := fun ζ ↦ by dsimp [g]; positivity
  have hg_per : ∀ ζ : ℂ, g (ζ + 1) = g ζ := fun ζ ↦ by
    dsimp [g]
    have h1 := norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic ζ 1
    simp only [Int.cast_one] at h1
    have hsq : ∀ (a r : ℝ), (a * Real.exp (-(α / 2) * r)) ^ 2 = a ^ 2 * Real.exp (-α * r) :=
      fun a r ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
    rw [← hsq, ← hsq, h1]
  have hg_int_strip : IntegrableOn g cylinderStrip volume := by
    simpa [g, smul_eq_mul, mul_comm] using
      (integrable_cylinderGaussianMeasure_iff α).mp F.integrable_norm_sq
  let band1 : Set ℂ := (fun ζ : ℂ ↦ ζ + (1 : ℂ)) ⁻¹' band
  let band2 : Set ℂ := (fun ζ : ℂ ↦ ζ + (-1 : ℂ)) ⁻¹' band
  let bigBand : Set ℂ := band ∪ band1 ∪ band2
  have hband_meas : MeasurableSet band :=
    measurableSet_cylinderStrip.inter
      (measurableSet_Ici.preimage (continuous_abs.comp continuous_im).measurable)
  have hsub0 : band ⊆ cylinderStrip := fun _ h ↦ h.1
  have hsub1 : band1 ⊆ (fun ζ : ℂ ↦ ζ + (1 : ℂ)) ⁻¹' cylinderStrip := fun _ h ↦ h.1
  have hsub2 : band2 ⊆ (fun ζ : ℂ ↦ ζ + (-1 : ℂ)) ⁻¹' cylinderStrip := fun _ h ↦ h.1
  have h1 : IntegrableOn g band volume := hg_int_strip.mono_set hsub0
  have h2 : IntegrableOn g band1 volume := by
    have hmp : MeasurePreserving (fun ζ : ℂ ↦ ζ + (-1 : ℂ)) volume volume :=
      measurePreserving_add_right volume (-1 : ℂ)
    refine (hmp.integrableOn_comp_preimage (f := g) (s := band1)
      (measurableEmbedding_addRight (-1 : ℂ))).mp ?_
    have hpre1 : ((fun ζ : ℂ ↦ ζ + (-1 : ℂ)) ⁻¹' band1) = band := by
      ext ζ; simp [band1]
    have hper1 : (g ∘ fun ζ : ℂ ↦ ζ + (-1 : ℂ)) = g := funext fun ζ ↦ by
      simpa using (hg_per (ζ + (-1 : ℂ))).symm
    rw [hpre1, hper1]; exact h1
  have h3 : IntegrableOn g band2 volume := by
    have hmp : MeasurePreserving (fun ζ : ℂ ↦ ζ + (1 : ℂ)) volume volume :=
      measurePreserving_add_right volume (1 : ℂ)
    refine (hmp.integrableOn_comp_preimage (f := g) (s := band2)
      (measurableEmbedding_addRight (1 : ℂ))).mp ?_
    have hpre2 : ((fun ζ : ℂ ↦ ζ + (1 : ℂ)) ⁻¹' band2) = band := by
      ext ζ; simp [band2]
    have hper2 : (g ∘ fun ζ : ℂ ↦ ζ + (1 : ℂ)) = g := funext hg_per
    rw [hpre2, hper2]; exact h1
  have hg_int_big : IntegrableOn g bigBand volume := (h1.union h2).union h3
  have hball_sub : ∀ z : tailSet, Metric.ball (z : ℂ) (δ / 2) ⊆ bigBand := by
    intro z ζ hζ
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hζ
    have hzs := hZ_sub z.2.1
    have him_ge : R - δ / 2 ≤ |ζ.im| := by
      have hdiff : |z.1.im - ζ.im| ≤ δ / 2 :=
        (Complex.abs_im_le_norm (z.1 - ζ)).trans hζ.le
      have htri : |z.1.im| ≤ |ζ.im| + |z.1.im - ζ.im| := by
        simpa [sub_add_cancel] using abs_add_le ζ.im (z.1.im - ζ.im)
      linarith [z.2.2]
    have hre_diff : -(δ / 2) < z.1.re - ζ.re ∧ z.1.re - ζ.re < δ / 2 :=
      abs_lt.mp ((Complex.abs_re_le_norm (z.1 - ζ)).trans_lt hζ)
    by_cases h0 : ζ.re < 0
    · left; right
      refine ⟨mem_cylinderStrip_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · simp only [add_re, one_re]; linarith [hzs.1]
      · simp only [add_re, one_re]; linarith
      · simp only [add_im, one_im, add_zero]; exact him_ge
    · by_cases h1_re : ζ.re < 1
      · left; left; exact ⟨mem_cylinderStrip_iff.mpr ⟨not_lt.mp h0, h1_re⟩, him_ge⟩
      · right
        refine ⟨mem_cylinderStrip_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [add_re, neg_re, one_re]; linarith
        · simp only [add_re, neg_re, one_re]; linarith [hzs.2]
        · simp only [add_im, neg_im, one_im, neg_zero, add_zero]; exact him_ge
  have hpt : ∀ z : tailSet,
      g z ≤ (c * (α / Real.pi)) * ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ := by
    intro z
    have hmv := Complex.norm_sq_mul_exp_le_setIntegral_ball hpos F.differentiable (z : ℂ) hr
    have hint_eq : ∫ ζ in Metric.ball (z : ℂ) (δ / 2), ‖F ζ‖ ^ 2 ∂gaussianPlanarMeasure α =
        (α / Real.pi) * ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ := by
      rw [← integral_indicator measurableSet_ball, integral_gaussianPlanarMeasure hpos.le,
        ← integral_indicator measurableSet_ball, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ Metric.ball (z : ℂ) (δ / 2) <;> simp [hζ, g, smul_eq_mul]; ring
    rw [hint_eq] at hmv
    dsimp [g, c]
    exact hmv.trans_eq (by ring)
  have hsum_ball_le : ∀ s : Finset tailSet,
      ∑ z ∈ s, ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ ≤ ∫ ζ in bigBand, g ζ := by
    intro s
    have hdisj_s : (s : Set tailSet).PairwiseDisjoint
        (fun z : tailSet ↦ Metric.ball (z : ℂ) (δ / 2)) := hdisj.set_pairwise s
    rw [← integral_biUnion_finset s (fun _ _ ↦ measurableSet_ball) hdisj_s
      (fun z _ ↦ hg_int_big.mono_set (hball_sub z))]
    exact setIntegral_mono_set hg_int_big (ae_of_all _ hg_nn)
      (Eventually.of_forall (iUnion₂_subset fun z _ ↦ hball_sub z))
  have hsum_ball : Summable (fun z : tailSet ↦ ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ) ∧
      (∑' z : tailSet, ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ) ≤ ∫ ζ in bigBand, g ζ :=
    ⟨summable_of_sum_le (fun z ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ hg_nn _)
      hsum_ball_le,
     Summable.tsum_le_of_sum_le
      (summable_of_sum_le (fun z ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ hg_nn _)
        hsum_ball_le)
      hsum_ball_le⟩
  have hunion_le : ∀ {A B : Set ℂ}, IntegrableOn g A volume → IntegrableOn g B volume →
      ∫ ζ in A ∪ B, g ζ ≤ (∫ ζ in A, g ζ) + ∫ ζ in B, g ζ := by
    intro A B hA hB
    rw [← integral_add_measure hA.integrable hB.integrable]
    exact integral_mono_measure (Measure.restrict_union_le A B) (ae_of_all _ hg_nn)
      (hA.integrable.add_measure hB.integrable)
  have hbig_le : ∫ ζ in bigBand, g ζ ≤ 3 * ∫ ζ in band, g ζ := by
    have hshift1 : ∫ ζ in band1, g ζ = ∫ ζ in band, g ζ := by
      have hp1 : MeasurePreserving (fun ζ : ℂ ↦ ζ + (1 : ℂ)) volume volume :=
        measurePreserving_add_right volume (1 : ℂ)
      rw [← hp1.setIntegral_preimage_emb (measurableEmbedding_addRight (1 : ℂ)) g band]
      exact setIntegral_congr_fun (hband_meas.preimage (measurable_add_const _))
        fun ζ _ ↦ (hg_per ζ).symm
    have hshift2 : ∫ ζ in band2, g ζ = ∫ ζ in band, g ζ := by
      have hp2 : MeasurePreserving (fun ζ : ℂ ↦ ζ + (-1 : ℂ)) volume volume :=
        measurePreserving_add_right volume (-1 : ℂ)
      rw [← hp2.setIntegral_preimage_emb (measurableEmbedding_addRight (-1 : ℂ)) g band]
      refine setIntegral_congr_fun (hband_meas.preimage (measurable_add_const _)) fun ζ _ ↦ ?_
      simpa using hg_per (ζ + (-1 : ℂ))
    have hu12 : ∫ ζ in band ∪ band1, g ζ ≤ (∫ ζ in band, g ζ) + ∫ ζ in band1, g ζ :=
      hunion_le h1 h2
    have hu123 : ∫ ζ in bigBand, g ζ ≤ (∫ ζ in band ∪ band1, g ζ) + ∫ ζ in band2, g ζ :=
      hunion_le (h1.union h2) h3
    linarith
  refine ⟨Summable.of_nonneg_of_le (fun z ↦ hg_nn z) hpt (hsum_ball.1.mul_left _), ?_⟩
  calc ∑' z : tailSet, g z
      ≤ ∑' z : tailSet, (c * (α / Real.pi)) * ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ :=
        Summable.tsum_le_tsum hpt
          (Summable.of_nonneg_of_le (fun z ↦ hg_nn z) hpt (hsum_ball.1.mul_left _))
          (hsum_ball.1.mul_left _)
    _ = (c * (α / Real.pi)) * ∑' z : tailSet, ∫ ζ in Metric.ball (z : ℂ) (δ / 2), g ζ :=
        tsum_mul_left
    _ ≤ (c * (α / Real.pi)) * ∫ ζ in bigBand, g ζ :=
        mul_le_mul_of_nonneg_left hsum_ball.2 (by positivity)
    _ ≤ (c * (α / Real.pi)) * (3 * ∫ ζ in band, g ζ) :=
        mul_le_mul_of_nonneg_left hbig_le (by positivity)
    _ = (3 * (α / Real.pi) * c) * ∫ ζ in band, g ζ := by ring

/-- Uniform Bessel upper bound for any `Z ⊆ cylinderStrip` with `δ`-separated `cylinderLift Z`
(`0 < δ ≤ 1`). -/
theorem tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith {α ν δ : ℝ} [hα : Fact (0 < α)]
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    (hZ_ud : Metric.IsUniformlyDiscreteWith δ (cylinderLift Z))
    (F : CylinderFockSpace α ν) :
    Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤
        (3 * (α / Real.pi) * (Real.exp (α * (δ / 2) ^ 2) / (α * (δ / 2) ^ 2))) * ‖F‖ ^ 2 := by
  have hpos : 0 < α := hα.out
  have htail := tsum_tail_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith hδ hδ1 hZ_sub hZ_ud F 0
  have hset : {z ∈ Z | (0 : ℝ) ≤ |z.im|} = Z := by
    ext z; simp [abs_nonneg]
  have hband_sub : {ζ ∈ cylinderStrip | (0 : ℝ) - δ / 2 ≤ |ζ.im|} ⊆ cylinderStrip :=
    fun _ h ↦ h.1
  have hsum : Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
    have h1 := htail.1; rw [hset] at h1; exact h1
  refine ⟨hsum, ?_⟩
  have h2 := htail.2; rw [hset] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hint_strip : ∫ ζ in cylinderStrip, ‖F ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2) = ‖F‖ ^ 2 := by
    rw [CylinderFockSpace.norm_sq_eq_integral, integral_cylinderGaussianMeasure]
    refine setIntegral_congr_fun measurableSet_cylinderStrip fun ζ _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [← hint_strip]
  exact setIntegral_mono_set
    (by simpa [smul_eq_mul, mul_comm] using
      (integrable_cylinderGaussianMeasure_iff α).mp F.integrable_norm_sq)
    (ae_of_all _ fun ζ ↦ by positivity) (Eventually.of_forall hband_sub)

/-! ### 4. Separated Thinning for `F_{∞,ν}^α` Sampling Sets (Lemma 3, `\label{sub-sam}`) -/

/-- **Lemma 3 (`\label{sub-sam}` of `arXiv:2412.21094v2`)**: every sampling set `Z` for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`0 < α`) contains a separated
subset `Z' ⊆ Z` (`IsCylinderSeparated Z'`) that is also sampling for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockInfSamplingSet.exists_isCylinderSeparated_subset {α ν : ℝ} (hα : 0 < α)
    {Z : Set ℂ} (hZ : IsCylinderFockInfSamplingSet α ν Z) :
    ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ IsCylinderFockInfSamplingSet α ν Z' := by
  obtain ⟨hZ_sub, M, hM, hSamp⟩ := hZ
  let L : ℝ := Real.exp (2 * α) + α
  have hL : 0 < L := by dsimp [L]; positivity
  let δ : ℝ := min (1 / 2) (1 / (2 * M * L))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_bound : L * M * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * M * L) := min_le_right _ _
    have hML : 0 < M * L := mul_pos hM hL
    calc L * M * δ = (M * L) * δ := by ring
      _ ≤ (M * L) * (1 / (2 * M * L)) := mul_le_mul_of_nonneg_left h1 hML.le
      _ = 1 / 2 := by field_simp [hML.ne']
  let ℱ : Set (Set ℂ) :=
    {S : Set ℂ | S ⊆ Z ∧ S ⊆ cylinderStrip ∧ Metric.IsUniformlyDiscreteWith δ (cylinderLift S)}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1,
      sUnion_subset fun s hs ↦ (hc hs).2.1,
      Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun ζ₁ hζ₁ ζ₂ hζ₂ hne ↦ ?_⟩⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    obtain ⟨w₁, ⟨s₁, hs₁, hw₁⟩, k₁, rfl⟩ := mem_cylinderLift_iff.mp hζ₁
    obtain ⟨w₂, ⟨s₂, hs₂, hw₂⟩, k₂, rfl⟩ := mem_cylinderLift_iff.mp hζ₂
    rcases hch.total hs₁ hs₂ with h12 | h21
    · exact (Metric.isUniformlyDiscreteWith_iff.mp (hc hs₂).2.2).2
        (w₁ + (k₁ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₁, h12 hw₁, k₁, rfl⟩)
        (w₂ + (k₂ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₂, hw₂, k₂, rfl⟩) hne
    · exact (Metric.isUniformlyDiscreteWith_iff.mp (hc hs₁).2.2).2
        (w₁ + (k₁ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₁, hw₁, k₁, rfl⟩)
        (w₂ + (k₂ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₂, h21 hw₂, k₂, rfl⟩) hne
  obtain ⟨Z', hZ'_mem, hZ'_max⟩ := zorn_subset ℱ hchain
  obtain ⟨hZ'_sub_Z, hZ'_sub_strip, hZ'_sep⟩ := hZ'_mem
  have hZ'_sep_pair := Metric.isUniformlyDiscreteWith_iff.mp hZ'_sep
  have hnear : ∀ z ∈ Z, ∃ ζ ∈ Z', ∃ k : ℤ, dist z (ζ + (k : ℂ)) < δ := by
    intro z hz
    by_contra hnot; push Not at hnot
    have hins_mem : insert z Z' ∈ ℱ := by
      refine ⟨insert_subset hz hZ'_sub_Z, insert_subset (hZ_sub hz) hZ'_sub_strip,
        Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩⟩
      obtain ⟨w₁, hw₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
      obtain ⟨w₂, hw₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
      rcases hw₁ with hw₁_eq | hw₁ <;> rcases hw₂ with hw₂_eq | hw₂
      · rw [hw₁_eq, hw₂_eq] at hne ⊢
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
        have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
        calc δ ≤ 1 / 2 := min_le_left _ _
          _ ≤ 1 := by norm_num
          _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
          _ = |((z + (k₁ : ℂ)) - (z + (k₂ : ℂ))).re| := by congr 1; simp
          _ ≤ dist (z + (k₁ : ℂ)) (z + (k₂ : ℂ)) := by
                rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
      · rw [hw₁_eq]
        have hdist : δ ≤ dist z (w₂ + ((k₂ - k₁ : ℤ) : ℂ)) := hnot w₂ hw₂ (k₂ - k₁)
        have heq : dist (z + (k₁ : ℂ)) (w₂ + (k₂ : ℂ)) = dist z (w₂ + ((k₂ - k₁ : ℤ) : ℂ)) := by
          simp only [dist_eq_norm]; congr 1; push_cast; ring
        rwa [heq]
      · rw [hw₂_eq]
        have hdist : δ ≤ dist z (w₁ + ((k₁ - k₂ : ℤ) : ℂ)) := hnot w₁ hw₁ (k₁ - k₂)
        have heq : dist (w₁ + (k₁ : ℂ)) (z + (k₂ : ℂ)) = dist z (w₁ + ((k₁ - k₂ : ℤ) : ℂ)) := by
          rw [dist_comm]; simp only [dist_eq_norm]; congr 1; push_cast; ring
        rwa [heq]
      · exact hZ'_sep_pair.2
          (w₁ + (k₁ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₁, hw₁, k₁, rfl⟩)
          (w₂ + (k₂ : ℂ)) (mem_cylinderLift_iff.mpr ⟨w₂, hw₂, k₂, rfl⟩) hne
    have hsub_eq := hZ'_max hins_mem (subset_insert z Z')
    have hz_in : z ∈ Z' := hsub_eq (mem_insert z Z')
    have h0 := hnot z hz_in 0
    simp only [Int.cast_zero, add_zero, dist_self] at h0
    linarith
  refine ⟨Z', hZ'_sub_Z, (isCylinderSeparated_def Z').mpr ⟨hZ'_sub_strip, δ, hZ'_sep⟩,
    hZ'_sub_strip, 2 * M, by positivity, fun F hF ↦ ?_⟩
  have hsample_le : cylinderSampleInfNorm α Z F ≤
      cylinderSampleInfNorm α Z' F + L * cylinderFockInfNorm α F * δ := by
    by_cases hZ_ne : Z.Nonempty
    · rw [cylinderSampleInfNorm_def]
      refine csSup_le (hZ_ne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ζ, hζ, k, hdist⟩ := hnear z hz
      have hnorm_le : ‖z - (ζ + (k : ℂ))‖ ≤ 1 := by
        rw [← dist_eq_norm]; exact hdist.le.trans hδ1
      have hosc := hF.norm_mul_exp_sub_le hα hnorm_le
      have hper := norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hF.2.1 ζ k
      rw [hper] at hosc
      have htri : ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
          ‖F ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) +
            |‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) - ‖F ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)| := by
        linarith [le_abs_self (‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) -
          ‖F ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2))]
      calc ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
          ≤ ‖F ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) +
              L * cylinderFockInfNorm α F * dist z (ζ + (k : ℂ)) := by
            rw [dist_eq_norm]; linarith
        _ ≤ cylinderSampleInfNorm α Z' F + L * cylinderFockInfNorm α F * δ :=
            add_le_add (norm_mul_exp_le_cylinderSampleInfNorm hZ'_sub_strip hF hζ)
              (mul_le_mul_of_nonneg_left hdist.le
                (mul_nonneg hL.le (cylinderFockInfNorm_nonneg α F)))
    · rw [not_nonempty_iff_eq_empty] at hZ_ne
      rw [cylinderSampleInfNorm_def, hZ_ne, image_empty, Real.sSup_empty]
      exact add_nonneg (cylinderSampleInfNorm_nonneg _ _ _)
        (mul_nonneg (mul_nonneg hL.le (cylinderFockInfNorm_nonneg α F)) hδ.le)
  have h1 := hSamp F hF
  have h2 : cylinderFockInfNorm α F ≤
      M * cylinderSampleInfNorm α Z' F + (L * M * δ) * cylinderFockInfNorm α F := by
    calc cylinderFockInfNorm α F ≤ M * cylinderSampleInfNorm α Z F := h1
      _ ≤ M * (cylinderSampleInfNorm α Z' F + L * cylinderFockInfNorm α F * δ) :=
          mul_le_mul_of_nonneg_left hsample_le hM.le
      _ = M * cylinderSampleInfNorm α Z' F + (L * M * δ) * cylinderFockInfNorm α F := by ring
  have h3 : (L * M * δ) * cylinderFockInfNorm α F ≤ (1 / 2) * cylinderFockInfNorm α F :=
    mul_le_mul_of_nonneg_right hδ_bound (cylinderFockInfNorm_nonneg α F)
  linarith

end Papers.arxiv_2412_21094
