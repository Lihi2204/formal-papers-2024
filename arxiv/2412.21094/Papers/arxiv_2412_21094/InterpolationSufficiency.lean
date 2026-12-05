module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.WeierstrassEstimates

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Cylindrical Fock Interpolation Sets and Sufficiency of `D^+(Z) < α / π` (Theorem 6)

Formalization of interpolating sets for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`,
the optimal interpolation constant `N_2(Z, \alpha)`, Weyl translation invariance reducing to
`\nu = 0`, and Theorem 6 (`L1329`–`L1417`) from Section 4 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
every cylindrically separated set `Z ⊆ cylinderStrip` with `cylinderUpperBeurlingDensity Z < α / π`
(`0 < α`) is an interpolating set for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`.

## Main declarations

- `IsCylinderFockInterpolatingSet`, `isCylinderFockInterpolatingSet_def`,
  `IsCylinderInterpolatingWith`, `isCylinderInterpolatingWith_def`,
  `IsCylinderInterpolatingWith.mono`, `cylinderInterpolatingConst`,
  `cylinderInterpolatingConst_def`, `isCylinderFockInterpolatingSet_iff_lp`,
  `isCylinderFockInterpolatingSet_iff_exists_with`
- `IsCylinderFockInterpolatingSet.subset`, `IsCylinderInterpolatingWith.reduceStripShift`,
  `isCylinderInterpolatingWith_reduceStripShift_iff`, `cylinderInterpolatingConst_reduceStripShift`,
  `IsCylinderFockInterpolatingSet.reduceStripShift`, `isCylinderFockInterpolatingSet_nuZero_iff`
- `IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Definition 2 (`L544`–`L561`): `IsCylinderFockInterpolatingSet`, `IsCylinderInterpolatingWith`,
  `cylinderInterpolatingConst` ($N_2(Z, \alpha)$), `isCylinderFockInterpolatingSet_iff_lp`.
- Weyl translation invariance (`L730`–`L752`, `L1344`–`L1347`):
  `cylinderInterpolatingConst_reduceStripShift`, `IsCylinderFockInterpolatingSet.reduceStripShift`,
  `isCylinderFockInterpolatingSet_nuZero_iff`.
- Theorem 6 (`L1329`–`L1417`): `IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt`.

## Formalization notes

None.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise

namespace Papers.arxiv_2412_21094

/-! ### 1. Cylindrical Fock Interpolating Sets, Optimal Constant, and Weyl Invariance -/

/-- `Z ⊆ cylinderStrip` is an interpolating set for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (Definition 2, `L544`–`L561` of
`arXiv:2412.21094v2`, stated via canonical `RKHS.IsInterpolatingSet`). -/
def IsCylinderFockInterpolatingSet (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) : Prop :=
  Z ⊆ cylinderStrip ∧ ∃ M : ℝ, RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z M

/-- Definitional equation for `IsCylinderFockInterpolatingSet`. -/
theorem isCylinderFockInterpolatingSet_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    IsCylinderFockInterpolatingSet α ν Z =
      (Z ⊆ cylinderStrip ∧ ∃ M : ℝ, RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Z M) := by
  simp only [IsCylinderFockInterpolatingSet]

/-- `C > 0` is a valid weighted `ℓ²(Z)` interpolation constant for `Z` in
`CylinderFockSpace α ν` (Definition 2, `L544`–`L561` of `arXiv:2412.21094v2`). -/
def IsCylinderInterpolatingWith (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ a : Z → ℂ, Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) →
    ∃ F : CylinderFockSpace α ν, (∀ z : Z, F z = a z) ∧
      ‖F‖ ^ 2 ≤ C ^ 2 * ∑' z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)

/-- Definitional equation for `IsCylinderInterpolatingWith`. -/
theorem isCylinderInterpolatingWith_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) (C : ℝ) :
    IsCylinderInterpolatingWith α ν Z C =
      (0 < C ∧ ∀ a : Z → ℂ,
        Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) →
          ∃ F : CylinderFockSpace α ν, (∀ z : Z, F z = a z) ∧
            ‖F‖ ^ 2 ≤ C ^ 2 * ∑' z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
  simp only [IsCylinderInterpolatingWith]

/-- Monotonicity of `IsCylinderInterpolatingWith` in the constant `C`. -/
theorem IsCylinderInterpolatingWith.mono {α ν C C' : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hC : IsCylinderInterpolatingWith α ν Z C) (hCC' : C ≤ C') :
    IsCylinderInterpolatingWith α ν Z C' := by
  refine ⟨hC.1.trans_le hCC', fun a ha ↦ ?_⟩
  obtain ⟨F, hFa, hF_sq⟩ := hC.2 a ha
  exact ⟨F, hFa, hF_sq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.1.le hCC' 2)
    (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))⟩

/-- Optimal interpolation constant `N_2(Z, \alpha)` (Definition 2, `L559`–`L560` of
`arXiv:2412.21094v2`): infimum of weighted `ℓ²(Z)` interpolation constants `C` for
`CylinderFockSpace α ν`. -/
def cylinderInterpolatingConst (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) : ℝ :=
  sInf {C : ℝ | IsCylinderInterpolatingWith α ν Z C}

/-- Definitional equation for `cylinderInterpolatingConst`. -/
theorem cylinderInterpolatingConst_def (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    cylinderInterpolatingConst α ν Z =
      sInf {C : ℝ | IsCylinderInterpolatingWith α ν Z C} := by
  simp only [cylinderInterpolatingConst]

/-- Equivalence between `IsCylinderFockInterpolatingSet α ν Z` and weighted `ℓ²(Z)` solvability:
for every `a : Z → ℂ` with `∑' z : Z, ‖a z‖² exp (-α ‖z‖²) < ∞`, there exists
`F : CylinderFockSpace α ν` with `F z = a z` on `Z` and
`‖F‖² ≤ C² ∑' z : Z, ‖a z‖² exp (-α ‖z‖²)`. -/
theorem isCylinderFockInterpolatingSet_iff_lp (α ν : ℝ) [hα : Fact (0 < α)] (Z : Set ℂ) :
    IsCylinderFockInterpolatingSet α ν Z ↔
      Z ⊆ cylinderStrip ∧ ∃ C : ℝ, 0 < C ∧
        ∀ a : Z → ℂ, Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) →
          ∃ F : CylinderFockSpace α ν, (∀ z : Z, F z = a z) ∧
            ‖F‖ ^ 2 ≤ C ^ 2 * ∑' z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) := by
  have hpos : 0 < α := hα.out
  have hc₁ : 0 < cylinderKernelLowerBound α := cylinderKernelLowerBound_pos hpos
  have hc₂ : 0 < cylinderFockPointwiseConst α := cylinderFockPointwiseConst_pos α
  have h2real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hterm_pinch : ∀ (a : Z → ℂ) (z : Z),
      (cylinderFockPointwiseConst α)⁻¹ ^ 2 * (‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ≤
        ‖a z / (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)‖ ^ 2 ∧
      ‖a z / (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)‖ ^ 2 ≤
        (cylinderKernelLowerBound α)⁻¹ ^ 2 * (‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) := by
    intro a z
    rw [← cylinderFockKernel_def, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_pow, div_eq_mul_inv, ← inv_pow]
    have hlo := cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (ν := ν) (α := α) z.1
    have hhi := norm_cylinderFockKernel_mul_exp_le (ν := ν) (α := α) z.1
    have hker_pos : 0 < ‖cylinderFockKernel α ν z.1‖ := norm_cylinderFockKernel_pos z.1
    have hexp_eq : Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        (Real.exp (-(α / 2) * ‖(z : ℂ)‖ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
    have hinv_lo : (cylinderFockPointwiseConst α)⁻¹ * Real.exp (-(α / 2) * ‖(z : ℂ)‖ ^ 2) ≤
        ‖cylinderFockKernel α ν z.1‖⁻¹ := by
      rw [inv_mul_le_iff₀ hc₂, ← div_eq_mul_inv, le_div_iff₀ hker_pos, mul_comm]; exact hhi
    have hinv_hi : ‖cylinderFockKernel α ν z.1‖⁻¹ ≤
        (cylinderKernelLowerBound α)⁻¹ * Real.exp (-(α / 2) * ‖(z : ℂ)‖ ^ 2) := by
      rw [le_inv_mul_iff₀ hc₁, ← div_eq_mul_inv, div_le_iff₀ hker_pos, mul_comm]; exact hlo
    have hsq_lo := (sq_le_sq₀ (by positivity) (inv_nonneg.mpr hker_pos.le)).mpr hinv_lo
    have hsq_hi := (sq_le_sq₀ (inv_nonneg.mpr hker_pos.le) (by positivity)).mpr hinv_hi
    rw [mul_pow, ← hexp_eq] at hsq_lo hsq_hi
    exact ⟨(mul_le_mul_of_nonneg_left hsq_lo (sq_nonneg _)).trans_eq' (by ring),
      (mul_le_mul_of_nonneg_left hsq_hi (sq_nonneg _)).trans_eq (by ring)⟩
  rw [isCylinderFockInterpolatingSet_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨M, hI⟩
    obtain ⟨hM, _, hsolve⟩ := RKHS.isInterpolatingSet_iff.mp hI
    refine ⟨M * (cylinderKernelLowerBound α)⁻¹, by positivity, fun a ha ↦ ?_⟩
    let f : Z → ℂ := fun z ↦ a z / (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)
    have hf_sum : Summable (fun z : Z ↦ ‖f z‖ ^ 2) :=
      (ha.mul_left ((cylinderKernelLowerBound α)⁻¹ ^ 2)).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) (fun z ↦ (hterm_pinch a z).2)
    let c : lp (fun _ : Z ↦ ℂ) 2 := ⟨f, memℓp_gen (by simpa [h2real] using hf_sum)⟩
    obtain ⟨F, hF_eq, hF_norm⟩ := hsolve c
    have hker_ne : ∀ z : Z, (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ) ≠ 0 := fun z ↦ by
      rw [← cylinderFockKernel_def]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cylinderFockKernel_ne_zero z.1))
    refine ⟨F, fun z ↦ ?_, ?_⟩
    · have := congr_arg (· * (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)) (hF_eq z)
      simpa [c, f, div_mul_cancel₀ _ (hker_ne z)] using this
    · have hc_sq : ‖c‖ ^ 2 = ∑' z : Z, ‖f z‖ ^ 2 := by
        simpa [h2real, c] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
      have hts := Summable.tsum_le_tsum (fun z ↦ (hterm_pinch a z).2) hf_sum
        (ha.mul_left ((cylinderKernelLowerBound α)⁻¹ ^ 2))
      rw [tsum_mul_left, ← hc_sq] at hts
      calc ‖F‖ ^ 2 ≤ (M * ‖c‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg F) (by positivity)).mpr hF_norm
        _ = M ^ 2 * ‖c‖ ^ 2 := mul_pow M ‖c‖ 2
        _ ≤ M ^ 2 * ((cylinderKernelLowerBound α)⁻¹ ^ 2 *
              ∑' z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hts (sq_nonneg M)
        _ = _ := by ring
  · rintro ⟨C, hC, hsolve⟩
    refine ⟨C * cylinderFockPointwiseConst α, RKHS.isInterpolatingSet_iff.mpr ⟨by positivity,
      fun z _ ↦ by rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z, fun c ↦ ?_⟩⟩
    let a : Z → ℂ := fun z ↦ c z * (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ)
    have hker_ne : ∀ z : Z, (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ) ≠ 0 := fun z ↦ by
      rw [← cylinderFockKernel_def]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cylinderFockKernel_ne_zero z.1))
    have ha_div : ∀ z : Z, a z / (‖RKHS.scalarKer (CylinderFockSpace α ν) z‖ : ℂ) = c z :=
      fun z ↦ mul_div_cancel_right₀ (c z) (hker_ne z)
    have hc_sum : Summable (fun z : Z ↦ ‖c z‖ ^ 2) := by
      simpa [h2real] using (lp.memℓp c).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have ha_le : ∀ z : Z, ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤
        (cylinderFockPointwiseConst α) ^ 2 * ‖c z‖ ^ 2 := fun z ↦ by
      have hp := (hterm_pinch a z).1
      rw [ha_div z] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (cylinderFockPointwiseConst α))
      field_simp [hc₂.ne'] at hmul
      simpa [neg_mul, mul_assoc, mul_comm, mul_left_comm] using hmul
    have ha_sum : Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
      (hc_sum.mul_left ((cylinderFockPointwiseConst α) ^ 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) ha_le
    obtain ⟨F, hFa, hF_sq⟩ := hsolve a ha_sum
    refine ⟨F, fun z ↦ by rw [hFa z]; exact ha_div z, ?_⟩
    have hc_sq : ‖c‖ ^ 2 = ∑' z : Z, ‖c z‖ ^ 2 := by
      simpa [h2real] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
    have hts := Summable.tsum_le_tsum ha_le ha_sum
      (hc_sum.mul_left ((cylinderFockPointwiseConst α) ^ 2))
    rw [tsum_mul_left, ← hc_sq] at hts
    exact (sq_le_sq₀ (norm_nonneg F) (by positivity)).mp (hF_sq.trans
      ((mul_le_mul_of_nonneg_left hts (sq_nonneg C)).trans_eq (by ring)))

/-- Characterization of `IsCylinderFockInterpolatingSet α ν Z` via
`IsCylinderInterpolatingWith`. -/
theorem isCylinderFockInterpolatingSet_iff_exists_with (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ) :
    IsCylinderFockInterpolatingSet α ν Z ↔
      Z ⊆ cylinderStrip ∧ ∃ C : ℝ, IsCylinderInterpolatingWith α ν Z C := by
  simpa only [IsCylinderInterpolatingWith] using isCylinderFockInterpolatingSet_iff_lp α ν Z

/-- Subsets of cylindrical Fock interpolating sets are interpolating (`L1343`–`L1344`). -/
theorem IsCylinderFockInterpolatingSet.subset {α ν : ℝ} [Fact (0 < α)] {Z₁ Z₂ : Set ℂ}
    (hsub : Z₁ ⊆ Z₂) (hZ₂ : IsCylinderFockInterpolatingSet α ν Z₂) :
    IsCylinderFockInterpolatingSet α ν Z₁ := by
  classical
  rw [isCylinderFockInterpolatingSet_iff_lp] at hZ₂ ⊢
  obtain ⟨hZ₂_sub, C, hC, hsolve⟩ := hZ₂
  refine ⟨hsub.trans hZ₂_sub, C, hC, fun a₁ ha₁ ↦ ?_⟩
  let S : Set Z₂ := {z : Z₂ | (z : ℂ) ∈ Z₁}
  let e : Z₁ ≃ S :=
    ⟨fun z ↦ ⟨⟨z.1, hsub z.2⟩, z.2⟩, fun z ↦ ⟨z.1.1, z.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  let a₂ : Z₂ → ℂ := fun z ↦ if hz : z ∈ S then a₁ (e.symm ⟨z, hz⟩) else 0
  let g₁ : Z₁ → ℝ := fun z ↦ ‖a₁ z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)
  let g₂ : Z₂ → ℝ := fun z ↦ ‖a₂ z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)
  have hg_sub : g₂ ∘ Subtype.val = g₁ ∘ e.symm := by
    ext z; simp [g₂, g₁, a₂, z.2, e]
  have hsupp : Function.support g₂ ⊆ S := fun z hz ↦ by
    by_contra hns; exact hz (by simp [g₂, a₂, hns])
  have hhas : HasSum g₂ (∑' z : Z₁, g₁ z) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mp (hg_sub ▸ e.symm.hasSum_iff.mpr ha₁.hasSum)
  obtain ⟨F, hFa₂, hF_sq⟩ := hsolve a₂ hhas.summable
  refine ⟨F, fun z ↦ ?_, ?_⟩
  · have h1 := hFa₂ ⟨z.1, hsub z.2⟩
    have hz : (⟨z.1, hsub z.2⟩ : Z₂) ∈ S := z.2
    simpa [a₂, hz, e] using h1
  · rwa [hhas.tsum_eq] at hF_sq

private lemma isCylinderInterpolatingWith_congr_of_weyl {α ν ν' C : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) (w : ℂ)
    (U : CylinderFockSpace α ν ≃ₗᵢ[ℂ] CylinderFockSpace α ν')
    (hU : ∀ (F : CylinderFockSpace α ν) (z : ℂ), U F z = cylinderWeylRaw α w F z)
    (hZ : IsCylinderInterpolatingWith α ν Z C) :
    IsCylinderInterpolatingWith α ν' (Papers.arxiv_2412_21094.reduceStripShift w Z) C := by
  have hpos : 0 < α := hα.out
  obtain ⟨hC, hsolve⟩ := isCylinderInterpolatingWith_def α ν Z C ▸ hZ
  rw [isCylinderInterpolatingWith_def]
  refine ⟨hC, fun b hb ↦ ?_⟩
  let k : ℂ → ℤ := fun z ↦ ⌊(z + w).re⌋
  let phase : ℂ → ℂ := fun z ↦
    Complex.exp (-(2 * Real.pi * Complex.I * (k z : ℂ) * (ν' : ℂ) +
      (α / 2 : ℂ) * (k z : ℂ) ^ 2 + (α : ℂ) * reduceStrip (z + w) * (k z : ℂ))) *
      Complex.exp ((α : ℂ) * (z + w) * starRingEnd ℂ w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hphase_ne : ∀ z : ℂ, phase z ≠ 0 := fun z ↦
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hUF_rel : ∀ (F : CylinderFockSpace α ν) (z : ℂ),
      U F (reduceStrip (z + w)) = phase z * F z := fun F z ↦ by
    have hqp := (U F).isCylinderQuasiPeriodic (reduceStrip (z + w)) (k z)
    rw [show reduceStrip (z + w) + (k z : ℂ) = z + w by simp [k],
      hU F (z + w), cylinderWeylRaw_apply, add_sub_cancel_right] at hqp
    have hinv := congrArg (Complex.exp (-(2 * Real.pi * Complex.I * (k z : ℂ) * (ν' : ℂ) +
      (α / 2 : ℂ) * (k z : ℂ) ^ 2 + (α : ℂ) * reduceStrip (z + w) * (k z : ℂ))) * ·) hqp
    conv_rhs at hinv =>
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hinv.symm]; dsimp [phase]; ring
  have hphase_norm : ∀ z : ℂ,
      ‖phase z‖ * Real.exp (-(α / 2) * ‖reduceStrip (z + w)‖ ^ 2) =
        Real.exp (-(α / 2) * ‖z‖ ^ 2) := fun z ↦ by
    have h0_ne : (cylinderFockMode α ν 0 : ℂ → ℂ) z ≠ 0 := by
      rw [cylinderFockMode_apply]; exact Complex.exp_ne_zero _
    have h1 := norm_mul_exp_reduceStrip_of_isCylinderQuasiPeriodic
      (U (cylinderFockMode α ν 0)).isCylinderQuasiPeriodic (z + w)
    rw [hUF_rel (cylinderFockMode α ν 0) z, norm_mul, mul_assoc,
      hU (cylinderFockMode α ν 0) (z + w), norm_cylinderWeylRaw_mul_exp,
      add_sub_cancel_right] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h0_ne) (by linarith)
  let e : Z → ↥(Papers.arxiv_2412_21094.reduceStripShift w Z) :=
    fun z ↦ ⟨reduceStrip (z.1 + w), by rw [reduceStripShift_def]; exact ⟨z.1, z.2, rfl⟩⟩
  have he_bij : Function.Bijective e := by
    refine ⟨fun z₁ z₂ h ↦ Subtype.ext (reduceStrip_injOn_cylinderStrip w (hZ_sub z₁.2) (hZ_sub z₂.2)
      (congrArg Subtype.val h)), fun ⟨u, hu⟩ ↦ ?_⟩
    rw [reduceStripShift_def] at hu; obtain ⟨z, hz, rfl⟩ := hu; exact ⟨⟨z, hz⟩, rfl⟩
  let equivZ : Z ≃ ↥(Papers.arxiv_2412_21094.reduceStripShift w Z) := Equiv.ofBijective e he_bij
  let a : Z → ℂ := fun z ↦ (phase z.1)⁻¹ * b (equivZ z)
  have hterm : ∀ z : Z,
      ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) =
        ‖b (equivZ z)‖ ^ 2 * Real.exp (-α * ‖(equivZ z : ℂ)‖ ^ 2) := fun z ↦ by
    have hsq : ∀ (r t : ℝ), (r * Real.exp (-(α / 2) * t)) ^ 2 = r ^ 2 * Real.exp (-α * t) :=
      fun r t ↦ by rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
    rw [← hsq, ← hsq]; congr 1
    dsimp [a, equivZ, e]; rw [norm_mul, norm_inv, ← hphase_norm z.1]
    field_simp [norm_ne_zero_iff.mpr (hphase_ne z.1)]
  have ha_sum : Summable (fun z : Z ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) :=
    (equivZ.summable_iff.mpr hb).congr fun z ↦ (hterm z).symm
  obtain ⟨F, hFa, hF_sq⟩ := hsolve a ha_sum
  refine ⟨U F, fun u ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := equivZ.surjective u
    change U F (reduceStrip (z.1 + w)) = b (equivZ z)
    rw [hUF_rel F z.1, hFa z]; dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ (hphase_ne z.1), one_mul]
  · rw [U.norm_map, ← equivZ.tsum_eq]
    exact hF_sq.trans_eq (by congr 1; exact tsum_congr hterm)

/-- Weyl translation invariance of `IsCylinderInterpolatingWith` (`Z ⊆ cylinderStrip`,
`w.im ∈ (π / α) ℤ`, `L730`–`L752`). -/
theorem IsCylinderInterpolatingWith.reduceStripShift {α ν C : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) (hZ : IsCylinderInterpolatingWith α ν Z C) {w : ℂ}
    (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderInterpolatingWith α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) C :=
  isCylinderInterpolatingWith_congr_of_weyl hZ_sub w (cylinderWeyl α ν w hw)
    (cylinderWeyl_apply hw) hZ

/-- Exact equivalence for `IsCylinderInterpolatingWith` under `reduceStripShift w` when
`w.im ∈ (π / α) ℤ` and `Z ⊆ cylinderStrip` (`L730`–`L752`). -/
theorem isCylinderInterpolatingWith_reduceStripShift_iff {α ν C : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderInterpolatingWith α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) C ↔
      IsCylinderInterpolatingWith α ν Z C := by
  obtain ⟨m, hm⟩ := hw
  have hwn : ∃ k : ℤ, (-w).im = k * (Real.pi / α) := ⟨-m, by simp [hm]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.reduceStripShift hZ_sub ⟨m, hm⟩⟩
  simpa only [reduceStripShift_neg_reduceStripShift hZ_sub w] using
    h.reduceStripShift (reduceStripShift_subset_cylinderStrip w Z) hwn

/-- Exact equality `N_2(reduceStripShift w Z, α) = N_2(Z, α)` for `w.im ∈ (π / α) ℤ` and
`Z ⊆ cylinderStrip` (`L730`–`L752`). -/
theorem cylinderInterpolatingConst_reduceStripShift {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    cylinderInterpolatingConst α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) =
      cylinderInterpolatingConst α ν Z := by
  simp only [cylinderInterpolatingConst_def]
  congr 1; ext C
  exact isCylinderInterpolatingWith_reduceStripShift_iff hZ_sub hw

/-- Invariance of `IsCylinderFockInterpolatingSet` under `reduceStripShift w` when
`w.im ∈ (π / α) ℤ` (`L730`–`L752`). -/
theorem IsCylinderFockInterpolatingSet.reduceStripShift {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ : IsCylinderFockInterpolatingSet α ν Z) {w : ℂ} (hw : ∃ m : ℤ, w.im = m * (Real.pi / α)) :
    IsCylinderFockInterpolatingSet α ν (Papers.arxiv_2412_21094.reduceStripShift w Z) := by
  rw [isCylinderFockInterpolatingSet_iff_exists_with] at hZ ⊢
  obtain ⟨hZ_sub, C, hC⟩ := hZ
  exact ⟨reduceStripShift_subset_cylinderStrip w Z, C, hC.reduceStripShift hZ_sub hw⟩

/-- Reduction of `IsCylinderFockInterpolatingSet α ν Z` (`Z ⊆ cylinderStrip`) to `ν = 0` via
vertical shift `i ν π / α` (`L730`–`L752`, `L1346`). -/
theorem isCylinderFockInterpolatingSet_nuZero_iff {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) :
    IsCylinderFockInterpolatingSet α ν Z ↔
      IsCylinderFockInterpolatingSet α 0
        (Papers.arxiv_2412_21094.reduceStripShift
          (((ν * Real.pi / α : ℝ) : ℂ) * Complex.I) Z) := by
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  rw [isCylinderFockInterpolatingSet_iff_exists_with,
    isCylinderFockInterpolatingSet_iff_exists_with]
  refine ⟨fun ⟨_, C, hC⟩ ↦ ⟨reduceStripShift_subset_cylinderStrip w₀ Z, C,
    isCylinderInterpolatingWith_congr_of_weyl hZ_sub w₀ (nuZeroEquiv α ν) nuZeroEquiv_apply hC⟩,
    fun ⟨_, C, hC⟩ ↦ ⟨hZ_sub, C, ?_⟩⟩
  have h1 := isCylinderInterpolatingWith_congr_of_weyl
    (reduceStripShift_subset_cylinderStrip w₀ Z) (-w₀) (nuZeroEquiv α ν).symm
    nuZeroEquiv_symm_apply hC
  rwa [reduceStripShift_neg_reduceStripShift hZ_sub w₀] at h1

/-! ### 2. Shifted Cylindrical Weierstrass Products `H_n` (`L1353`–`L1391`) -/

private def interpShiftedSeq (ζ : ℤ → ℂ) (n k : ℤ) : ℂ := ζ (k + n) - ζ n

private def interpReducedShiftedSeq (ζ : ℤ → ℂ) (n k : ℤ) : ℂ :=
  reduceStrip (interpShiftedSeq ζ n k)

private lemma interpReducedShiftedSeq_isUniformlyClose {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (n : ℤ) :
    IsUniformlyCloseToStripLattice β (2 * Q) (interpReducedShiftedSeq ζ n) := by
  rw [isUniformlyCloseToStripLattice_def] at hZ ⊢
  obtain ⟨hβ, hQ, hZk⟩ := hZ
  refine ⟨hβ, by positivity, fun k ↦ ⟨reduceStrip_mem_cylinderStrip _, ?_⟩⟩
  have him : (interpReducedShiftedSeq ζ n k).im - (Real.pi / β) * (k : ℝ) =
      ((ζ (k + n)).im - (Real.pi / β) * ((k + n : ℤ) : ℝ)) -
        ((ζ n).im - (Real.pi / β) * (n : ℝ)) := by
    simp only [interpReducedShiftedSeq, interpShiftedSeq, reduceStrip_im, sub_im, Int.cast_add]
    ring
  rw [him]
  exact (abs_sub _ _).trans (by linarith [(hZk (k + n)).2, (hZk n).2])

private lemma interpReducedShiftedSeq_properties {β Q δ : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ)
    (hδ_ud : Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ)))
    (hinj : Function.Injective ζ) (n : ℤ) :
    IsUniformlyCloseToStripLattice β (2 * Q) (interpReducedShiftedSeq ζ n) ∧
      Metric.IsUniformlyDiscreteWith δ
        (cylinderLift (Set.range (interpReducedShiftedSeq ζ n))) ∧
      Function.Injective (interpReducedShiftedSeq ζ n) ∧
      interpReducedShiftedSeq ζ n 0 = 0 := by
  have hZ' := isUniformlyCloseToStripLattice_def β Q ζ ▸ hZ
  obtain ⟨hβ, hQ, hZk⟩ := hZ'
  have hδ_pair := Metric.isUniformlyDiscreteWith_iff.mp hδ_ud
  have hclose := interpReducedShiftedSeq_isUniformlyClose hZ n
  have hsep : Metric.IsUniformlyDiscreteWith δ
      (cylinderLift (Set.range (interpReducedShiftedSeq ζ n))) := by
    refine Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ_pair.1, fun u hu v hv hne ↦ ?_⟩
    obtain ⟨_, ⟨k₁, rfl⟩, m₁, rfl⟩ := mem_cylinderLift_iff.mp hu
    obtain ⟨_, ⟨k₂, rfl⟩, m₂, rfl⟩ := mem_cylinderLift_iff.mp hv
    have hu_eq : interpReducedShiftedSeq ζ n k₁ + (m₁ : ℂ) =
        (ζ (k₁ + n) + ((m₁ - ⌊(ζ (k₁ + n) - ζ n).re⌋ : ℤ) : ℂ)) - ζ n := by
      simp only [interpReducedShiftedSeq, interpShiftedSeq, reduceStrip_def]; push_cast; ring
    have hv_eq : interpReducedShiftedSeq ζ n k₂ + (m₂ : ℂ) =
        (ζ (k₂ + n) + ((m₂ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℂ)) - ζ n := by
      simp only [interpReducedShiftedSeq, interpShiftedSeq, reduceStrip_def]; push_cast; ring
    have hu_mem : ζ (k₁ + n) + ((m₁ - ⌊(ζ (k₁ + n) - ζ n).re⌋ : ℤ) : ℂ) ∈
        cylinderLift (Set.range ζ) :=
      mem_cylinderLift_iff.mpr ⟨ζ (k₁ + n), Set.mem_range_self _, _, rfl⟩
    have hv_mem : ζ (k₂ + n) + ((m₂ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℂ) ∈
        cylinderLift (Set.range ζ) :=
      mem_cylinderLift_iff.mpr ⟨ζ (k₂ + n), Set.mem_range_self _, _, rfl⟩
    have hne' : ζ (k₁ + n) + ((m₁ - ⌊(ζ (k₁ + n) - ζ n).re⌋ : ℤ) : ℂ) ≠
        ζ (k₂ + n) + ((m₂ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℂ) := fun heq ↦ by
      apply hne; rw [hu_eq, hv_eq, heq]
    have hd := hδ_pair.2 _ hu_mem _ hv_mem hne'
    refine hd.trans_eq ?_
    rw [hu_eq, hv_eq, dist_eq_norm, dist_eq_norm]; congr 1; ring
  have hinj_n : Function.Injective (interpReducedShiftedSeq ζ n) := by
    intro k₁ k₂ heq
    have hdiff : ζ (k₁ + n) - ζ (k₂ + n) =
        ((⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℂ) := by
      simp only [interpReducedShiftedSeq, interpShiftedSeq, reduceStrip_def] at heq
      push_cast; linear_combination heq
    have hre1 := (hZk (k₁ + n)).1; have hre2 := (hZk (k₂ + n)).1
    have hre_eq : ((⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℝ) =
        (ζ (k₁ + n)).re - (ζ (k₂ + n)).re := by
      simpa using congrArg Complex.re hdiff.symm
    have hm0 : ⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ = 0 := by
      have hlt1 : (⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) < 1 := by
        exact_mod_cast (by linarith [hre1.2, hre2.1] :
          ((⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℝ) < 1)
      have hgt1 : (-1 : ℤ) < ⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ := by
        exact_mod_cast (by linarith [hre1.1, hre2.2] :
          (-1 : ℝ) < ((⌊(ζ (k₁ + n) - ζ n).re⌋ - ⌊(ζ (k₂ + n) - ζ n).re⌋ : ℤ) : ℝ))
      omega
    rw [hm0, Int.cast_zero, sub_eq_zero] at hdiff
    exact add_right_cancel (hinj hdiff)
  have hzero : interpReducedShiftedSeq ζ n 0 = 0 := by
    simp [interpReducedShiftedSeq, interpShiftedSeq]
  exact ⟨hclose, hsep, hinj_n, hzero⟩

private lemma cylinderWeierstrassProd_interpShiftedSeq_eq (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (u : ℂ) :
    cylinderWeierstrassProd β (interpShiftedSeq ζ n) u =
      cylinderWeierstrassProd β (interpReducedShiftedSeq ζ n) u := by
  have hpos : ∀ m : ℕ,
      cylinderWeierstrassPosTerm (interpShiftedSeq ζ n) u m =
        cylinderWeierstrassPosTerm (interpReducedShiftedSeq ζ n) u m := fun m ↦ by
    simp only [cylinderWeierstrassPosTerm_def, interpReducedShiftedSeq, reduceStrip_def]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (interpShiftedSeq ζ n m - u) =
        2 * Real.pi * Complex.I * ((interpShiftedSeq ζ n m -
          (⌊(interpShiftedSeq ζ n m).re⌋ : ℂ)) - u) +
          (⌊(interpShiftedSeq ζ n m).re⌋ : ℤ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hneg : ∀ m : ℕ,
      cylinderWeierstrassNegTerm (interpShiftedSeq ζ n) u m =
        cylinderWeierstrassNegTerm (interpReducedShiftedSeq ζ n) u m := fun m ↦ by
    simp only [cylinderWeierstrassNegTerm_def, interpReducedShiftedSeq, reduceStrip_def]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (u - interpShiftedSeq ζ n (-(m + 1 : ℤ))) =
        2 * Real.pi * Complex.I * (u - (interpShiftedSeq ζ n (-(m + 1 : ℤ)) -
          (⌊(interpShiftedSeq ζ n (-(m + 1 : ℤ))).re⌋ : ℂ))) +
          (-⌊(interpShiftedSeq ζ n (-(m + 1 : ℤ))).re⌋ : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [cylinderWeierstrassProd_eq_def, hpos, hneg]

private def interpProdFun (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  cylinderWeierstrassProd β (interpShiftedSeq ζ n) (z - ζ n) *
    Complex.exp (-((β : ℂ) / 2) * (z - ζ n) ^ 2)

private lemma interpProdFun_eq_reduced (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) :
    interpProdFun β ζ n = fun z : ℂ ↦
      cylinderWeierstrassProd β (interpReducedShiftedSeq ζ n) (z - ζ n) *
        Complex.exp (-((β : ℂ) / 2) * (z - ζ n) ^ 2) :=
  funext fun z ↦ by
    simp only [interpProdFun, cylinderWeierstrassProd_interpShiftedSeq_eq]

private lemma differentiable_interpProdFun {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (n : ℤ) :
    Differentiable ℂ (interpProdFun β ζ n) := by
  have hd := differentiable_cylinderWeierstrassProd (interpReducedShiftedSeq_isUniformlyClose hZ n)
  rw [interpProdFun_eq_reduced]
  fun_prop

private lemma interpProdFun_add_int (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (z : ℂ) (m : ℤ) :
    interpProdFun β ζ n (z + (m : ℂ)) = interpProdFun β ζ n z := by
  dsimp [interpProdFun]
  have hsub : z + (m : ℂ) - ζ n = (z - ζ n) + (m : ℂ) := by ring
  rw [hsub, isCylinderQuasiPeriodic_cylinderWeierstrassProd_raw β (interpShiftedSeq ζ n) _ m]
  simp only [Complex.ofReal_zero, mul_zero, zero_add]
  rw [mul_right_comm, ← Complex.exp_add, mul_comm]
  refine congr_arg (cylinderWeierstrassProd β (interpShiftedSeq ζ n) (z - ζ n) * ·) ?_
  refine congr_arg Complex.exp ?_
  ring

private lemma interpProdFun_eq_zero_at_node {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (n k m : ℤ) :
    interpProdFun β ζ n (ζ k + (m : ℂ)) = 0 := by
  have hclose := interpReducedShiftedSeq_isUniformlyClose hZ n
  rw [interpProdFun_eq_reduced]
  dsimp only
  have hmem : ζ k + (m : ℂ) - ζ n ∈ cylinderLift (Set.range (interpReducedShiftedSeq ζ n)) := by
    refine mem_cylinderLift_iff.mpr ⟨interpReducedShiftedSeq ζ n (k - n),
      Set.mem_range_self _, m + ⌊(ζ (k - n + n) - ζ n).re⌋, ?_⟩
    simp only [interpReducedShiftedSeq, interpShiftedSeq, reduceStrip_def, sub_add_cancel]
    push_cast; ring
  rw [(cylinderWeierstrassProd_eq_zero_iff hclose _).mpr hmem, zero_mul]

private lemma deriv_interpProdFun_add_int {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (n m : ℤ) :
    deriv (interpProdFun β ζ n) (ζ n + (m : ℂ)) =
      deriv (cylinderWeierstrassProd β (interpReducedShiftedSeq ζ n)) 0 := by
  have hshift : deriv (interpProdFun β ζ n) (ζ n + (m : ℂ)) =
      deriv (interpProdFun β ζ n) (ζ n) := by
    have hcomp : interpProdFun β ζ n = (fun w : ℂ ↦ interpProdFun β ζ n (w + (m : ℂ))) :=
      funext fun w ↦ (interpProdFun_add_int β ζ n w m).symm
    conv_rhs => rw [hcomp]
    exact (deriv_comp_add_const (f := interpProdFun β ζ n) (m : ℂ) (ζ n)).symm
  rw [hshift, interpProdFun_eq_reduced]
  let G : ℂ → ℂ := cylinderWeierstrassProd β (interpReducedShiftedSeq ζ n)
  have hclose := interpReducedShiftedSeq_isUniformlyClose hZ n
  have hGd := differentiable_cylinderWeierstrassProd hclose
  have hG0 : G 0 = 0 := by
    refine (cylinderWeierstrassProd_eq_zero_iff hclose 0).mpr ?_
    exact mem_cylinderLift_iff.mpr ⟨interpReducedShiftedSeq ζ n 0, Set.mem_range_self 0, 0, by
      simp [interpReducedShiftedSeq, interpShiftedSeq]⟩
  let Φ : ℂ → ℂ := fun u ↦ G u * Complex.exp (-((β : ℂ) / 2) * u ^ 2)
  have hΦ_eq : (fun z : ℂ ↦ G (z - ζ n) * Complex.exp (-((β : ℂ) / 2) * (z - ζ n) ^ 2)) =
      fun z : ℂ ↦ Φ (z - ζ n) := rfl
  rw [hΦ_eq]
  have hsub_chain : deriv (fun z : ℂ ↦ Φ (z - ζ n)) (ζ n) = deriv Φ 0 := by
    have h1 : (fun z : ℂ ↦ Φ (z - ζ n)) = fun z : ℂ ↦ Φ (z + (-ζ n)) :=
      funext fun z ↦ by ring_nf
    rw [h1, deriv_comp_add_const Φ (-ζ n) (ζ n), add_neg_cancel]
  rw [hsub_chain]
  have hd_prod : HasDerivAt Φ (deriv G 0 * 1 + G 0 * 0) 0 := by
    have hdG : HasDerivAt G (deriv G 0) 0 := (hGd 0).hasDerivAt
    have hdE : HasDerivAt (fun u : ℂ ↦ Complex.exp (-((β : ℂ) / 2) * u ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -((β : ℂ) / 2) * u ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (-((β : ℂ) / 2)))
      simpa using h1.cexp
    convert hdG.mul hdE using 1; simp
  rw [hd_prod.deriv, hG0, mul_one, zero_mul, add_zero]

private lemma exists_uniform_interpProdFun_bounds {β Q δ : ℝ}
    (hβ : 0 < β) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₁ > 0, ∃ γ_plus > 0, ∃ c₁ > 0, ∀ {ζ : ℤ → ℂ},
      IsUniformlyCloseToStripLattice β Q ζ →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ)) →
      Function.Injective ζ →
      ∀ (n : ℤ) (z : ℂ),
        ‖interpProdFun β ζ n z‖ ≤
          C₁ * Real.exp (β * (z.im - (ζ n).im) ^ 2 + γ_plus * |z.im - (ζ n).im|) ∧
        c₁ ≤ ‖deriv (interpProdFun β ζ n) (ζ n)‖ := by
  obtain ⟨C₁, hC₁, γ_plus, hγ_plus, hup⟩ :=
    exists_uniform_cylinderWeierstrassProd_upper hβ (show 0 ≤ 2 * Q by positivity)
  obtain ⟨c₁, hc₁, γ_minus, _, hlo⟩ :=
    exists_uniform_deriv_cylinderWeierstrassProd_lower hβ (show 0 ≤ 2 * Q by positivity) hδ hδ1
  refine ⟨C₁, hC₁, γ_plus, hγ_plus, c₁, hc₁, fun {ζ} hZ hδ_ud hinj n z ↦ ?_⟩
  obtain ⟨hclose_n, hsep_n, hinj_n, hzero_n⟩ :=
    interpReducedShiftedSeq_properties hZ hδ_ud hinj n
  have hclose_n' :=
    isUniformlyCloseToStripLattice_def β (2 * Q) (interpReducedShiftedSeq ζ n) ▸ hclose_n
  refine ⟨?_, ?_⟩
  · rw [interpProdFun_eq_reduced]
    dsimp only
    let u : ℂ := z - ζ n
    rw [norm_mul, Complex.norm_exp]
    have hre_u : (-((β : ℂ) / 2) * u ^ 2).re = -(β / 2) * ‖u‖ ^ 2 + β * u.im ^ 2 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.norm_def, Complex.normSq_apply, sq]
      rw [Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring
    rw [hre_u, Real.exp_add, ← mul_assoc]
    have h1 := hup (fun k ↦ (hclose_n'.2.2 k).2) u
    have hu_im : u.im = z.im - (ζ n).im := by simp [u]
    calc (‖cylinderWeierstrassProd β (interpReducedShiftedSeq ζ n) u‖ *
            Real.exp (-(β / 2) * ‖u‖ ^ 2)) * Real.exp (β * u.im ^ 2)
        ≤ (C₁ * Real.exp (γ_plus * |u.im|)) * Real.exp (β * u.im ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C₁ * Real.exp (β * (z.im - (ζ n).im) ^ 2 + γ_plus * |z.im - (ζ n).im|) := by
          rw [mul_assoc, ← Real.exp_add, hu_im]; ring_nf
  · have hder_eq := deriv_interpProdFun_add_int hZ n 0
    simp only [Int.cast_zero, add_zero] at hder_eq
    have hd := hlo hclose_n hsep_n hinj_n 0
    rw [hzero_n] at hd
    simpa [hder_eq] using hd

/-! ### 3. Fundamental Lagrange-Type Interpolating Basis Functions `Φ_n` (`L1362`–`L1409`) -/

private def interpAnchor (α : ℝ) (w : ℂ) : ℂ :=
  (w.re : ℂ) + ((((Real.pi / α) * (⌊(α / Real.pi) * w.im⌋ : ℝ)) : ℝ) : ℂ) * Complex.I

private def interpWeightExp (α : ℝ) (ζn z : ℂ) : ℂ :=
  let wn := interpAnchor α ζn
  Complex.exp ((α : ℂ) * (z - ζn) * starRingEnd ℂ wn +
    ((α : ℂ) / 2) * ((z - wn) ^ 2 - (ζn - wn) ^ 2))

private lemma interpWeightExp_self (α : ℝ) (ζn : ℂ) : interpWeightExp α ζn ζn = 1 := by
  simp [interpWeightExp]

private lemma isCylinderQuasiPeriodic_interpWeightExp {α : ℝ} (hα : 0 < α) (ζn : ℂ) :
    IsCylinderQuasiPeriodic α 0 (interpWeightExp α ζn) := by
  intro z k
  dsimp [interpWeightExp]
  simp only [mul_zero, zero_add]
  let m : ℤ := ⌊(α / Real.pi) * ζn.im⌋
  have hconj : starRingEnd ℂ (interpAnchor α ζn) - interpAnchor α ζn =
      (-2 * ((Real.pi / α) * (m : ℝ)) : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [interpAnchor, m]; ring
  have h1 : (α : ℂ) * (k : ℂ) * (starRingEnd ℂ (interpAnchor α ζn) - interpAnchor α ζn) =
      ((-(k * m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hconj]; push_cast; field_simp [hα.ne', Real.pi_ne_zero]
  have hexp_eq :
      (α : ℂ) * (z + (k : ℂ) - ζn) * starRingEnd ℂ (interpAnchor α ζn) +
        ((α : ℂ) / 2) * ((z + (k : ℂ) - interpAnchor α ζn) ^ 2 -
          (ζn - interpAnchor α ζn) ^ 2) =
      (((α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) +
        ((α : ℂ) * (z - ζn) * starRingEnd ℂ (interpAnchor α ζn) +
          ((α : ℂ) / 2) * ((z - interpAnchor α ζn) ^ 2 - (ζn - interpAnchor α ζn) ^ 2))) +
        ((-(k * m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination h1
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

private lemma norm_interpWeightExp_mul_exp_le {α : ℝ} (hα : 0 < α) (ζn z : ℂ) :
    ‖interpWeightExp α ζn z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
      Real.exp (-(α / 2) * ‖ζn‖ ^ 2) *
        Real.exp (-α * (z.im - ζn.im) ^ 2 + 2 * Real.pi * |z.im - ζn.im|) := by
  dsimp only [interpWeightExp]
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((α : ℂ) * (z - ζn) * starRingEnd ℂ (interpAnchor α ζn) +
      ((α : ℂ) / 2) * ((z - interpAnchor α ζn) ^ 2 - (ζn - interpAnchor α ζn) ^ 2)).re +
      -(α / 2) * ‖z‖ ^ 2 =
      -(α / 2) * ‖ζn‖ ^ 2 +
        (-α * (z.im - (interpAnchor α ζn).im) ^ 2 + α * (ζn.im - (interpAnchor α ζn).im) ^ 2) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.norm_def, Complex.normSq_apply, sq]
    have hsq_nn : ∀ w : ℂ, 0 ≤ w.re * w.re + w.im * w.im :=
      fun w ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [Real.mul_self_sqrt (hsq_nn z), Real.mul_self_sqrt (hsq_nn ζn)]; ring
  rw [hre]
  refine add_le_add_right ?_ _
  have hpi_a : 0 < Real.pi / α := div_pos Real.pi_pos hα
  have hη_lo : 0 ≤ ζn.im - (interpAnchor α ζn).im := by
    simp only [interpAnchor, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one,
      mul_zero, add_zero, zero_add]
    have hfl := mul_le_mul_of_nonneg_left (Int.floor_le ((α / Real.pi) * ζn.im)) hpi_a.le
    rw [show (Real.pi / α) * ((α / Real.pi) * ζn.im) = ζn.im by
      field_simp [hα.ne', Real.pi_pos.ne']] at hfl
    linarith
  have hη_hi : ζn.im - (interpAnchor α ζn).im ≤ Real.pi / α := by
    simp only [interpAnchor, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one,
      mul_zero, add_zero, zero_add]
    have hfl := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one ((α / Real.pi) * ζn.im)).le hpi_a.le
    rw [mul_add, mul_one, show (Real.pi / α) * ((α / Real.pi) * ζn.im) = ζn.im by
      field_simp [hα.ne', Real.pi_pos.ne']] at hfl
    linarith
  have hη_abs : |ζn.im - (interpAnchor α ζn).im| ≤ Real.pi / α := abs_le.mpr ⟨by linarith, hη_hi⟩
  have hcross : -2 * α * (z.im - ζn.im) * (ζn.im - (interpAnchor α ζn).im) ≤
      2 * Real.pi * |z.im - ζn.im| := by
    calc -2 * α * (z.im - ζn.im) * (ζn.im - (interpAnchor α ζn).im)
        ≤ |-2 * α * (z.im - ζn.im) * (ζn.im - (interpAnchor α ζn).im)| := le_abs_self _
      _ = 2 * α * |z.im - ζn.im| * |ζn.im - (interpAnchor α ζn).im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hα]
      _ ≤ 2 * α * |z.im - ζn.im| * (Real.pi / α) :=
          mul_le_mul_of_nonneg_left hη_abs (by positivity)
      _ = 2 * Real.pi * |z.im - ζn.im| := by field_simp [hα.ne']
  have hquad : -α * (z.im - (interpAnchor α ζn).im) ^ 2 + α * (ζn.im - (interpAnchor α ζn).im) ^ 2 =
      -α * (z.im - ζn.im) ^ 2 + (-2 * α * (z.im - ζn.im) * (ζn.im - (interpAnchor α ζn).im)) := by
    ring
  linarith

private def interpQuotient (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ := by
  classical
  exact if _ : ∃ m : ℤ, z = ζ n + (m : ℂ) then
    1
  else
    (2 * Real.pi * Complex.I * interpProdFun β ζ n z) /
      (deriv (interpProdFun β ζ n) (ζ n) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z))))

private lemma interpQuotient_of_not_mem (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) {z : ℂ}
    (hz : ∀ m : ℤ, z ≠ ζ n + (m : ℂ)) :
    interpQuotient β ζ n z =
      (2 * Real.pi * Complex.I * interpProdFun β ζ n z) /
        (deriv (interpProdFun β ζ n) (ζ n) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z)))) := by
  classical
  unfold interpQuotient
  exact dite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd hm (hz m)

private lemma interpQuotient_add_int (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (z : ℂ) (k : ℤ) :
    interpQuotient β ζ n (z + (k : ℂ)) = interpQuotient β ζ n z := by
  classical
  have hex_iff : (∃ m : ℤ, z + (k : ℂ) = ζ n + (m : ℂ)) ↔ ∃ m : ℤ, z = ζ n + (m : ℂ) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by push_cast; linear_combination hm⟩,
     fun ⟨m, hm⟩ ↦ ⟨m + k, by push_cast; linear_combination hm⟩⟩
  unfold interpQuotient
  by_cases hx : ∃ m : ℤ, z = ζ n + (m : ℂ)
  · rw [dite_eq_left_iff.mpr fun h ↦ absurd (hex_iff.mpr hx) h,
      dite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd (hex_iff.mp h) hx,
      dite_eq_right_iff.mpr fun h ↦ absurd h hx, interpProdFun_add_int]
    congr 3
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ζ n - (z + (k : ℂ))) =
        2 * Real.pi * Complex.I * (ζ n - z) + (-k : ℤ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma interpQuotient_at_node {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (hinj : Function.Injective ζ) (n k : ℤ) :
    interpQuotient β ζ n (ζ k) = if k = n then 1 else 0 := by
  classical
  have hZ' := isUniformlyCloseToStripLattice_def β Q ζ ▸ hZ
  split_ifs with hkn
  · subst hkn; unfold interpQuotient
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd ⟨0, by simp⟩ hnot
  · have hnot : ∀ m : ℤ, ζ k ≠ ζ n + (m : ℂ) := fun m heq ↦ by
      have h1 := (hZ'.2.2 k).1; have h2 := (hZ'.2.2 n).1
      have hre : (m : ℝ) = (ζ k).re - (ζ n).re := by
        have h := congrArg Complex.re heq
        simp only [add_re, intCast_re] at h; linarith
      have hm0 : m = 0 := by
        have : (-1 : ℤ) < m ∧ m < (1 : ℤ) :=
          ⟨by exact_mod_cast (by linarith [h1.1, h2.2, hre] : (-1 : ℝ) < (m : ℝ)),
           by exact_mod_cast (by linarith [h1.2, h2.1, hre] : (m : ℝ) < 1)⟩; omega
      subst hm0; simp only [Int.cast_zero, add_zero] at heq; exact hkn (hinj heq)
    rw [interpQuotient_of_not_mem β ζ n hnot]
    have hz0 := interpProdFun_eq_zero_at_node hZ n k 0
    simp only [Int.cast_zero, add_zero] at hz0
    rw [hz0]; simp

private lemma differentiable_interpQuotient {β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) {n : ℤ}
    (hden_ne : deriv (interpProdFun β ζ n) (ζ n) ≠ 0) :
    Differentiable ℂ (interpQuotient β ζ n) := by
  have hH_diff := differentiable_interpProdFun hZ n
  let Den : ℂ → ℂ := fun z ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - z))
  have hDen_diff : Differentiable ℂ Den := by unfold Den; fun_prop
  have hDen_zero_iff : ∀ z : ℂ, Den z = 0 ↔ ∃ m : ℤ, z = ζ n + (m : ℂ) := fun z ↦ by
    simp only [Den, sub_eq_zero, eq_comm (a := (1 : ℂ)), Complex.exp_eq_one_iff]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by rw [hm]; push_cast; ring⟩⟩
    have hsub : ζ n - z = (m : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hm)
    push_cast; linear_combination -hsub
  intro z₀
  by_cases hex : ∃ m : ℤ, z₀ = ζ n + (m : ℂ)
  · obtain ⟨m, rfl⟩ := hex
    let p : ℂ := ζ n + (m : ℂ)
    have hball_not : ∀ z ∈ Metric.ball p (1 / 2) \ {p}, ¬ ∃ m' : ℤ, z = ζ n + (m' : ℂ) := by
      rintro z ⟨hz_ball, hz_ne⟩ ⟨m', rfl⟩
      have hm_ne : m' ≠ m := fun h ↦ hz_ne (by simp [p, h])
      have h1 : (1 : ℝ) ≤ |((m' - m : ℤ) : ℝ)| :=
        by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm_ne)
      have hdist : ‖(ζ n + (m' : ℂ)) - p‖ = |((m' - m : ℤ) : ℝ)| := by
        have hsub : (ζ n + (m' : ℂ)) - p = (((m' - m : ℤ) : ℝ) : ℂ) := by
          dsimp [p]; push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      rw [Metric.mem_ball, dist_eq_norm, hdist] at hz_ball
      linarith
    have hd_punc : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (interpQuotient β ζ n) z := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)] with z hz_ball hz_ne
      have hnot := hball_not z ⟨hz_ball, hz_ne⟩
      have hDen_ne : Den z ≠ 0 := fun h0 ↦ hnot ((hDen_zero_iff z).mp h0)
      have hev : interpQuotient β ζ n =ᶠ[𝓝 z] fun w : ℂ ↦
          (2 * Real.pi * Complex.I * interpProdFun β ζ n w) /
            (deriv (interpProdFun β ζ n) (ζ n) * Den w) := by
        filter_upwards [(hDen_diff.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hDen_ne]
          with w hw
        exact interpQuotient_of_not_mem β ζ n fun m' hm' ↦ hw ((hDen_zero_iff w).mpr ⟨m', hm'⟩)
      exact (((hH_diff z).const_mul _).div ((hDen_diff z).const_mul _)
        (mul_ne_zero hden_ne hDen_ne)).congr_of_eventuallyEq hev
    have hHp : interpProdFun β ζ n p = 0 := interpProdFun_eq_zero_at_node hZ n n m
    have hDen_p : Den p = 0 := (hDen_zero_iff p).mpr ⟨m, rfl⟩
    have hDen_deriv : deriv Den p = 2 * Real.pi * Complex.I := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (ζ n - w))
          (-(2 * Real.pi * Complex.I)) p := by
        simpa using ((hasDerivAt_id p).const_sub (ζ n)).const_mul (2 * Real.pi * Complex.I)
      have hd2 : HasDerivAt Den (2 * Real.pi * Complex.I *
          Complex.exp (2 * Real.pi * Complex.I * (ζ n - p))) p := by
        convert (hd1.cexp.const_sub (1 : ℂ)) using 1; ring
      have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (ζ n - p)) = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (ζ n - p) =
            (-m : ℤ) * (2 * Real.pi * Complex.I) by dsimp [p]; push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hd2.deriv, hexp1, mul_one]
    have ht_H : Tendsto (fun z : ℂ ↦ (z - p)⁻¹ * interpProdFun β ζ n z)
        (𝓝[≠] p) (𝓝 (deriv (interpProdFun β ζ n) (ζ n))) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hH_diff p).hasDerivAt
      have hder_eq : deriv (interpProdFun β ζ n) p = deriv (interpProdFun β ζ n) (ζ n) := by
        have h0 := deriv_interpProdFun_add_int hZ n 0
        simp only [Int.cast_zero, add_zero] at h0
        exact (deriv_interpProdFun_add_int hZ n m).trans h0.symm
      rw [hder_eq] at h1
      exact h1.congr fun z ↦ by simp only [slope_def_field, hHp, sub_zero, div_eq_inv_mul]
    have ht_Den : Tendsto (fun z : ℂ ↦ (z - p)⁻¹ * Den z)
        (𝓝[≠] p) (𝓝 (2 * Real.pi * Complex.I)) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hDen_diff p).hasDerivAt
      rw [hDen_deriv] at h1
      exact h1.congr fun z ↦ by simp [slope_def_field, hDen_p, div_eq_inv_mul]
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have ht_quot : Tendsto (interpQuotient β ζ n) (𝓝[≠] p)
        (𝓝 (((2 * Real.pi * Complex.I) / deriv (interpProdFun β ζ n) (ζ n)) *
          (deriv (interpProdFun β ζ n) (ζ n) / (2 * Real.pi * Complex.I)))) := by
      refine (((ht_H.div ht_Den h2pi_ne).const_mul
        ((2 * Real.pi * Complex.I) / deriv (interpProdFun β ζ n) (ζ n)))).congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)] with z hz_ball hz_ne
      rw [interpQuotient_of_not_mem β ζ n (fun m' hm' ↦ hball_not z ⟨hz_ball, hz_ne⟩ ⟨m', hm'⟩)]
      have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr hz_ne
      have hDen_ne : Den z ≠ 0 := fun h0 ↦ hball_not z ⟨hz_ball, hz_ne⟩ ((hDen_zero_iff z).mp h0)
      dsimp only [Pi.div_apply]
      change _ = (2 * Real.pi * Complex.I * interpProdFun β ζ n z) /
        (deriv (interpProdFun β ζ n) (ζ n) * Den z)
      field_simp [hden_ne, h2pi_ne, hzp_ne, hDen_ne]
    have hval1 : (((2 * Real.pi * Complex.I) / deriv (interpProdFun β ζ n) (ζ n)) *
        (deriv (interpProdFun β ζ n) (ζ n) / (2 * Real.pi * Complex.I))) =
        interpQuotient β ζ n p := by
      have h1 : interpQuotient β ζ n p = 1 := by
        classical
        unfold interpQuotient
        exact dite_eq_left_iff.mpr fun hnot ↦ absurd ⟨m, rfl⟩ hnot
      rw [h1]; field_simp [hden_ne, h2pi_ne]
    rw [hval1] at ht_quot
    have hcont_p : ContinuousAt (interpQuotient β ζ n) p :=
      Metric.continuousAt_iff.mpr fun ε hε ↦ by
        obtain ⟨δ, hδ, hmap⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht_quot ε hε
        exact ⟨δ, hδ, fun w hw ↦ if hwp : w = p then by simp [hwp, hε] else hmap hwp hw⟩
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hd_punc hcont_p).differentiableAt
  · have hDen_ne : Den z₀ ≠ 0 := fun h0 ↦ hex ((hDen_zero_iff z₀).mp h0)
    have hev : interpQuotient β ζ n =ᶠ[𝓝 z₀] fun w : ℂ ↦
        (2 * Real.pi * Complex.I * interpProdFun β ζ n w) /
          (deriv (interpProdFun β ζ n) (ζ n) * Den w) := by
      filter_upwards [(hDen_diff.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hDen_ne]
        with w hw
      exact interpQuotient_of_not_mem β ζ n fun m' hm' ↦ hw ((hDen_zero_iff w).mpr ⟨m', hm'⟩)
    exact (((hH_diff z₀).const_mul _).div ((hDen_diff z₀).const_mul _)
      (mul_ne_zero hden_ne hDen_ne)).congr_of_eventuallyEq hev

private lemma exists_uniform_interpQuotient_bound {β Q δ : ℝ}
    (hβ : 0 < β) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C_q > 0, ∃ γ_q > 0, ∀ {ζ : ℤ → ℂ},
      IsUniformlyCloseToStripLattice β Q ζ →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ)) →
      Function.Injective ζ →
      ∀ (n : ℤ) (z : ℂ),
        ‖interpQuotient β ζ n z‖ ≤
          C_q * Real.exp (β * (z.im - (ζ n).im) ^ 2 + γ_q * |z.im - (ζ n).im|) := by
  obtain ⟨C₁, hC₁, γ_plus, hγ_plus, c₁, hc₁, hH_bds⟩ :=
    exists_uniform_interpProdFun_bounds hβ hQ hδ hδ1
  obtain ⟨c₀, hc₀, _, hcexp⟩ := norm_one_sub_cexp_two_pi_I_ge
  let C_raw : ℝ := (2 * Real.pi * C₁) / (c₁ * (c₀ / 4))
  have hCraw_pos : 0 < C_raw := by dsimp [C_raw]; positivity
  let C_q : ℝ := C_raw * Real.exp (β / 4 + γ_plus / 2)
  refine ⟨C_q, by dsimp [C_q]; positivity, β + γ_plus, by positivity,
    fun {ζ} hZ hδ_ud hinj n z ↦ ?_⟩
  have hfar_bd : ∀ w : ℂ, ∀ m : ℤ,
      1 / 4 ≤ ‖(ζ n - (m : ℂ)) - w‖ → |((ζ n - (m : ℂ)) - w).re| ≤ 3 / 4 →
      ‖interpQuotient β ζ n w‖ ≤
        C_raw * Real.exp (β * (w.im - (ζ n).im) ^ 2 + γ_plus * |w.im - (ζ n).im|) := by
    intro w m hw_far hw_re
    let q : ℂ := ζ n - (round (ζ n - w).re : ℂ)
    have hqu_ge : 1 / 4 ≤ ‖q - w‖ := by
      by_cases hm : round (ζ n - w).re = m
      · have hqm : q = ζ n - (m : ℂ) := by dsimp only [q]; rw [hm]
        rwa [hqm]
      · have h1 : (1 : ℝ) ≤ |((m - round (ζ n - w).re : ℤ) : ℝ)| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
        have hre_q : ((m - round (ζ n - w).re : ℤ) : ℝ) =
            (q - w).re - ((ζ n - (m : ℂ)) - w).re := by
          dsimp only [q]; simp only [sub_re, intCast_re, Int.cast_sub]; ring
        have habs_re : 1 / 4 ≤ |(q - w).re| := by
          have htri := abs_sub (q - w).re ((ζ n - (m : ℂ)) - w).re
          rw [← hre_q] at htri; linarith
        exact habs_re.trans (Complex.abs_re_le_norm (q - w))
    have hmin : (1 / 4 : ℝ) ≤ min 1 ‖(ζ n - w) - (round (ζ n - w).re : ℂ)‖ := by
      have hqw_eq : (ζ n - w) - (round (ζ n - w).re : ℂ) = q - w := by dsimp [q]; ring
      rw [hqw_eq]; exact le_min (by norm_num) hqu_ge
    have hden_low : c₀ * (1 / 4) ≤
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - w))‖ :=
      (mul_le_mul_of_nonneg_left hmin hc₀.le).trans (hcexp (ζ n - w))
    have hden_ne : 1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - w)) ≠ 0 :=
      norm_ne_zero_iff.mp (by linarith [show 0 < c₀ * (1 / 4) by positivity])
    have hnot : ∀ m' : ℤ, w ≠ ζ n + (m' : ℂ) := fun m' hm' ↦ by
      apply hden_ne
      rw [hm', show 2 * (Real.pi : ℂ) * Complex.I * (ζ n - (ζ n + (m' : ℂ))) =
          (-m' : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, sub_self]
    rw [interpQuotient_of_not_mem β ζ n hnot, norm_div,
      norm_mul (2 * (Real.pi : ℂ) * Complex.I), norm_mul (deriv (interpProdFun β ζ n) (ζ n))]
    have h2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2pi]
    obtain ⟨hH_up, hd_lo⟩ := hH_bds hZ hδ_ud hinj n w
    have hnum_le : 2 * Real.pi * ‖interpProdFun β ζ n w‖ ≤
        (2 * Real.pi * C₁) *
          Real.exp (β * (w.im - (ζ n).im) ^ 2 + γ_plus * |w.im - (ζ n).im|) := by
      calc 2 * Real.pi * ‖interpProdFun β ζ n w‖
          ≤ 2 * Real.pi * (C₁ * Real.exp (β * (w.im - (ζ n).im) ^ 2 +
              γ_plus * |w.im - (ζ n).im|)) :=
            mul_le_mul_of_nonneg_left hH_up (by positivity)
        _ = _ := by ring
    have hden_prod : c₁ * (c₀ / 4) ≤
        ‖deriv (interpProdFun β ζ n) (ζ n)‖ *
          ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - w))‖ :=
      mul_le_mul hd_lo (by linarith : c₀ / 4 ≤
        ‖1 - Complex.exp (2 * Real.pi * Complex.I * (ζ n - w))‖) (by positivity) (by positivity)
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_prod).trans_eq ?_
    dsimp [C_raw]; ring
  let m : ℤ := round (ζ n - z).re
  let p : ℂ := ζ n - (m : ℂ)
  have hpz_re : |(p - z).re| ≤ 1 / 2 := by
    have h1 : (p - z).re = (ζ n - z).re - (m : ℝ) := by
      dsimp only [p]; simp only [sub_re, intCast_re]; ring
    rw [h1]
    exact abs_sub_round (ζ n - z).re
  by_cases hfar : 1 / 4 ≤ ‖p - z‖
  · refine (hfar_bd z m hfar (hpz_re.trans (by norm_num))).trans ?_
    dsimp [C_q]; rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCraw_pos.le
    have h1 : 0 ≤ β / 4 + γ_plus / 2 := by positivity
    have h2 : γ_plus * |z.im - (ζ n).im| ≤ (β + γ_plus) * |z.im - (ζ n).im| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  · push Not at hfar
    have hQ_diff : Differentiable ℂ (interpQuotient β ζ n) := by
      have hd_ne : deriv (interpProdFun β ζ n) (ζ n) ≠ 0 :=
        norm_ne_zero_iff.mp (hc₁.trans_le (hH_bds hZ hδ_ud hinj n z).2).ne'
      exact differentiable_interpQuotient hZ hd_ne
    have hfront : ∀ u ∈ frontier (Metric.ball p (1 / 4)),
        ‖interpQuotient β ζ n u‖ ≤
          C_q * Real.exp (β * (z.im - (ζ n).im) ^ 2 + (β + γ_plus) * |z.im - (ζ n).im|) := by
      intro u hu
      rw [frontier_ball p (by norm_num : (1 / 4 : ℝ) ≠ 0), Metric.mem_sphere, dist_eq_norm,
        norm_sub_rev] at hu
      have hpu_re : |(p - u).re| ≤ 3 / 4 :=
        (Complex.abs_re_le_norm (p - u)).trans (by rw [hu]; norm_num)
      have him_uz : |u.im - z.im| ≤ 1 / 2 := by
        calc |u.im - z.im| = |(u - z).im| := by simp
          _ ≤ ‖u - z‖ := Complex.abs_im_le_norm _
          _ ≤ ‖u - p‖ + ‖p - z‖ := by
              rw [show u - z = (u - p) + (p - z) by ring]; exact norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 4 := by rw [norm_sub_rev] at hu; linarith
          _ = 1 / 2 := by norm_num
      have habs_u : |u.im - (ζ n).im| ≤ |z.im - (ζ n).im| + 1 / 2 := by
        have htri := abs_add_le (u.im - z.im) (z.im - (ζ n).im)
        rw [sub_add_sub_cancel] at htri; linarith
      have hsq_u : (u.im - (ζ n).im) ^ 2 ≤
          (z.im - (ζ n).im) ^ 2 + |z.im - (ζ n).im| + 1 / 4 := by
        have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs_u
        rw [sq_abs] at h1; linarith [show (|z.im - (ζ n).im| + 1 / 2) ^ 2 =
          |z.im - (ζ n).im| ^ 2 + |z.im - (ζ n).im| + 1 / 4 by ring, sq_abs (z.im - (ζ n).im)]
      refine (hfar_bd u m (le_of_eq hu.symm) hpu_re).trans ?_
      dsimp [C_q]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCraw_pos.le
      nlinarith
    have hz_cl : z ∈ closure (Metric.ball p (1 / 4)) := by
      rw [closure_ball p (by norm_num : (1 / 4 : ℝ) ≠ 0), Metric.mem_closedBall, dist_eq_norm,
        norm_sub_rev]
      exact hfar.le
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hQ_diff.diffContOnCl hfront hz_cl

private def interpLagrangeBasis (α β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  interpWeightExp α (ζ n) z * interpQuotient β ζ n z

private lemma differentiable_interpLagrangeBasis {α β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) {n : ℤ}
    (hden_ne : deriv (interpProdFun β ζ n) (ζ n) ≠ 0) :
    Differentiable ℂ (interpLagrangeBasis α β ζ n) := by
  have hQ_diff := differentiable_interpQuotient hZ hden_ne
  unfold interpLagrangeBasis interpWeightExp
  fun_prop

private lemma isCylinderQuasiPeriodic_interpLagrangeBasis {α : ℝ} (hα : 0 < α)
    (β : ℝ) (ζ : ℤ → ℂ) (n : ℤ) :
    IsCylinderQuasiPeriodic α 0 (interpLagrangeBasis α β ζ n) := by
  intro z k
  unfold interpLagrangeBasis
  rw [isCylinderQuasiPeriodic_interpWeightExp hα (ζ n) z k, interpQuotient_add_int, mul_assoc]

private lemma interpLagrangeBasis_at_node {α β Q : ℝ} {ζ : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice β Q ζ) (hinj : Function.Injective ζ) (n k : ℤ) :
    interpLagrangeBasis α β ζ n (ζ k) = if k = n then 1 else 0 := by
  dsimp [interpLagrangeBasis]
  rw [interpQuotient_at_node hZ hinj n k]
  split_ifs with hkn
  · subst hkn; rw [interpWeightExp_self, mul_one]
  · rw [mul_zero]

private lemma exists_uniform_interpLagrangeBasis_bound {α β Q δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ > 0, ∃ σ₁ > 0, ∀ {ζ : ℤ → ℂ},
      IsUniformlyCloseToStripLattice β Q ζ →
      Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ)) →
      Function.Injective ζ →
      ∀ (n : ℤ) (z : ℂ),
        ‖interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
          C₀ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) *
            Real.exp (-(α - β) * (z.im - (ζ n).im) ^ 2 + σ₁ * |z.im - (ζ n).im|) := by
  obtain ⟨C_q, hCq, γ_q, hγ_q, hQ_bd⟩ := exists_uniform_interpQuotient_bound hβ hQ hδ hδ1
  refine ⟨C_q, hCq, 2 * Real.pi + γ_q, by positivity, fun {ζ} hZ hδ_ud hinj n z ↦ ?_⟩
  dsimp [interpLagrangeBasis]
  rw [norm_mul, mul_right_comm]
  have h1 := mul_le_mul (norm_interpWeightExp_mul_exp_le hα (ζ n) z) (hQ_bd hZ hδ_ud hinj n z)
    (norm_nonneg _) (by positivity)
  refine h1.trans_eq ?_
  rw [show Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) *
        Real.exp (-α * (z.im - (ζ n).im) ^ 2 + 2 * Real.pi * |z.im - (ζ n).im|) *
        (C_q * Real.exp (β * (z.im - (ζ n).im) ^ 2 + γ_q * |z.im - (ζ n).im|)) =
      C_q * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) *
        (Real.exp (-α * (z.im - (ζ n).im) ^ 2 + 2 * Real.pi * |z.im - (ζ n).im|) *
          Real.exp (β * (z.im - (ζ n).im) ^ 2 + γ_q * |z.im - (ζ n).im|)) by ring,
    ← Real.exp_add]
  congr 2; ring

/-! ### 4. Interpolating Series Convergence, `L²` Bound, and Theorem 6 (`L1329`–`L1417`) -/

private lemma exp_neg_quad_sub_le_shift {ε γ L Q y yn : ℝ} {n : ℤ}
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hy : |yn - L * (n : ℝ)| ≤ Q) :
    Real.exp (-ε * (y - yn) ^ 2 + γ * |y - yn|) ≤
      Real.exp (ε * Q ^ 2 + γ * Q) *
        Real.exp (-(ε / 2) * (y - L * (n : ℝ)) ^ 2 + γ * |y - L * (n : ℝ)|) := by
  have hQ_nn : 0 ≤ Q := (abs_nonneg _).trans hy
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiff : (y - yn) - (y - L * (n : ℝ)) = -(yn - L * (n : ℝ)) := by ring
  have habs1 : |y - yn| ≤ |y - L * (n : ℝ)| + Q := by
    have := abs_sub_abs_le_abs_sub (y - yn) (y - L * (n : ℝ))
    rw [hdiff, abs_neg] at this; linarith
  have habs2 : |y - L * (n : ℝ)| ≤ |y - yn| + Q := by
    have := abs_sub_abs_le_abs_sub (y - L * (n : ℝ)) (y - yn)
    rw [abs_sub_comm (y - L * (n : ℝ)) (y - yn), hdiff, abs_neg] at this; linarith
  have hsq : (y - L * (n : ℝ)) ^ 2 ≤ 2 * (y - yn) ^ 2 + 2 * Q ^ 2 := by
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs2
    rw [sq_abs] at h1
    nlinarith [sq_abs (y - yn), sq_nonneg (|y - yn| - Q)]
  have h1 : (ε / 2) * (y - L * (n : ℝ)) ^ 2 ≤ ε * (y - yn) ^ 2 + ε * Q ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (half_pos hε).le]
  have h2 : γ * |y - yn| ≤ γ * (|y - L * (n : ℝ)| + Q) := mul_le_mul_of_nonneg_left habs1 hγ
  linarith

private lemma exp_neg_quad_add_abs_le_const {ε γ : ℝ} (hε : 0 < ε) (t : ℝ) :
    Real.exp (-ε * t ^ 2 + γ * |t|) ≤ Real.exp (γ ^ 2 / (2 * ε)) * Real.exp (-(ε / 2) * t ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (Real.sqrt (ε / 2) * |t| - γ / (2 * Real.sqrt (ε / 2))) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt (ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hrt_ne : Real.sqrt (ε / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hε)).ne'
  have hid : (Real.sqrt (ε / 2) * |t| - γ / (2 * Real.sqrt (ε / 2))) ^ 2 =
      (ε / 2) * t ^ 2 - γ * |t| + γ ^ 2 / (2 * ε) := by
    calc _ = Real.sqrt (ε / 2) ^ 2 * |t| ^ 2 -
          2 * (Real.sqrt (ε / 2) * (γ / (2 * Real.sqrt (ε / 2)))) * |t| +
          γ ^ 2 / (4 * Real.sqrt (ε / 2) ^ 2) := by ring
      _ = _ := by rw [hrt, sq_abs]; field_simp [hrt_ne, hε.ne']; ring
  linarith

private lemma integrable_exp_neg_quad_sub_real {ε γ : ℝ} (hε : 0 < ε) (y₀ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-ε * (y - y₀) ^ 2 + γ * |y - y₀|)) volume ∧
      (∫ y : ℝ, Real.exp (-ε * (y - y₀) ^ 2 + γ * |y - y₀|)) =
        ∫ t : ℝ, Real.exp (-ε * t ^ 2 + γ * |t|) := by
  have hint0 : Integrable (fun t : ℝ ↦ Real.exp (-ε * t ^ 2 + γ * |t|)) volume := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < ε / 2)).const_mul
      (Real.exp (γ ^ 2 / (2 * ε)))).mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-ε * t ^ 2 + γ * |t|)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_neg_quad_add_abs_le_const hε t
  exact ⟨hint0.comp_sub_right y₀,
    integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-ε * t ^ 2 + γ * |t|)) y₀⟩

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq_int {a b : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha_sum : Summable (fun i ↦ a i ^ 2)) (hb_sum : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) ∧
      (∑' i : ℤ, a i * b i) ^ 2 ≤ (∑' i : ℤ, a i ^ 2) * (∑' i : ℤ, b i ^ 2) := by
  have hab_sum : Summable (fun i ↦ a i * b i) :=
    ((ha_sum.add hb_sum).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha i) (hb i))
      (fun i ↦ by nlinarith [sq_nonneg (a i - b i)])
  refine ⟨hab_sum, le_of_tendsto (hab_sum.hasSum.pow 2) (Eventually.of_forall fun s ↦ ?_)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have ha_le : ∑ i ∈ s, a i ^ 2 ≤ ∑' i : ℤ, a i ^ 2 :=
    ha_sum.sum_le_tsum s (fun i _ ↦ sq_nonneg (a i))
  have hb_le : ∑ i ∈ s, b i ^ 2 ≤ ∑' i : ℤ, b i ^ 2 :=
    hb_sum.sum_le_tsum s (fun i _ ↦ sq_nonneg (b i))
  exact hcs.trans (mul_le_mul ha_le hb_le
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)) (tsum_nonneg fun i ↦ sq_nonneg (a i)))

private lemma exists_interp_series_envelope {α β Q δ : ℝ} [hα : Fact (0 < α)]
    (hβ : 0 < β) (hβα : β < α) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ζ : ℤ → ℂ} (hZ : IsUniformlyCloseToStripLattice β Q ζ)
    (hδ_ud : Metric.IsUniformlyDiscreteWith δ (cylinderLift (Set.range ζ)))
    (hinj : Function.Injective ζ) :
    ∃ C_int > 0, ∀ a : ℤ → ℂ,
      Summable (fun n : ℤ ↦ ‖a n‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) →
      let F : ℂ → ℂ := fun z ↦ ∑' n : ℤ, a n * interpLagrangeBasis α β ζ n z
      TendstoLocallyUniformlyOn (fun s : Finset ℤ ↦ fun z ↦
          ∑ n ∈ s, a n * interpLagrangeBasis α β ζ n z) F atTop Set.univ ∧
        Differentiable ℂ F ∧
        IsCylinderQuasiPeriodic α 0 F ∧
        (∀ m : ℤ, F (ζ m) = a m) ∧
        ∃ (hFd : Differentiable ℂ F) (hFq : IsCylinderQuasiPeriodic α 0 F)
          (hFm : MemLp F 2 (cylinderGaussianMeasure α)),
          ‖CylinderFockSpace.ofEntire hFd hFq hFm‖ ^ 2 ≤
            C_int ^ 2 * ∑' n : ℤ, ‖a n‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2) := by
  have hpos : 0 < α := hα.out
  have hab : 0 < α - β := sub_pos.mpr hβα
  have hZ' := isUniformlyCloseToStripLattice_def β Q ζ ▸ hZ
  obtain ⟨_, _, _, _, c₁, hc₁, hH_bds⟩ := exists_uniform_interpProdFun_bounds hβ hQ hδ hδ1
  obtain ⟨C₀, hC₀, σ₁, hσ₁, hΦ_bd⟩ := exists_uniform_interpLagrangeBasis_bound hpos hβ hQ hδ hδ1
  let C_sh : ℝ := Real.exp ((α - β) * Q ^ 2 + σ₁ * Q)
  obtain ⟨B₁, hB₁, hB₁_sum⟩ := exists_uniform_tsum_exp_neg_quad_shift
    (show 0 < (α - β) / 2 by positivity) hσ₁.le (div_pos Real.pi_pos hβ)
  let M₁ : ℝ := C_sh * B₁
  have hM₁_pos : 0 < M₁ := by dsimp [M₁, C_sh]; positivity
  let M₂ : ℝ := ∫ t : ℝ, Real.exp (-(α - β) * t ^ 2 + σ₁ * |t|)
  have hM₂_pos : 0 < M₂ := by
    have hint := (integrable_exp_neg_quad_sub_real (γ := σ₁) hab 0).1
    simp only [sub_zero] at hint
    simpa [M₂] using integral_pos_of_integrable_nonneg_ne_zero
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(α - β) * t ^ 2 + σ₁ * |t|))
      hint (fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos (-(α - β) * (0 : ℝ) ^ 2 + σ₁ * |(0 : ℝ)|)).ne'
  let C_int : ℝ := C₀ * Real.sqrt (M₁ * M₂)
  have hexp_le_one : ∀ t : ℝ, Real.exp (-((α - β) / 2) * t ^ 2) ≤ 1 := fun t ↦
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hab).le) (sq_nonneg t))
  have hΦ_diff : ∀ n : ℤ, Differentiable ℂ (interpLagrangeBasis α β ζ n) := fun n ↦
    differentiable_interpLagrangeBasis hZ
      (norm_ne_zero_iff.mp (hc₁.trans_le (hH_bds hZ hδ_ud hinj n 0).2).ne')
  refine ⟨C_int, by dsimp [C_int]; positivity, fun a ha_sum ↦ ?_⟩
  let b : ℤ → ℝ := fun n ↦ ‖a n‖ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2)
  have hb_nn : ∀ n : ℤ, 0 ≤ b n := fun n ↦ by dsimp [b]; positivity
  have hb_sq : ∀ n : ℤ, b n ^ 2 = ‖a n‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2) := fun n ↦ by
    dsimp [b]; rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
  have hb_sq_sum : Summable (fun n : ℤ ↦ b n ^ 2) := ha_sum.congr fun n ↦ (hb_sq n).symm
  let ψ : ℤ → ℝ → ℝ := fun n y ↦
    Real.exp (-(α - β) * (y - (ζ n).im) ^ 2 + σ₁ * |y - (ζ n).im|)
  have hψ_nn : ∀ (n : ℤ) (y : ℝ), 0 ≤ ψ n y := fun _ _ ↦ (Real.exp_pos _).le
  have hψ_row : ∀ y : ℝ, Summable (fun n : ℤ ↦ ψ n y) ∧ (∑' n : ℤ, ψ n y) ≤ M₁ := by
    intro y
    have hdom : Summable (fun n : ℤ ↦ C_sh *
        Real.exp (-((α - β) / 2) * (y - (Real.pi / β) * (n : ℝ)) ^ 2 +
          σ₁ * |y - (Real.pi / β) * (n : ℝ)|)) :=
      (hB₁_sum y).1.mul_left C_sh
    have hle : ∀ n : ℤ, ψ n y ≤ C_sh *
        Real.exp (-((α - β) / 2) * (y - (Real.pi / β) * (n : ℝ)) ^ 2 +
          σ₁ * |y - (Real.pi / β) * (n : ℝ)|) := fun n ↦
      exp_neg_quad_sub_le_shift hab hσ₁.le (hZ'.2.2 n).2
    have hs : Summable (fun n : ℤ ↦ ψ n y) := hdom.of_nonneg_of_le (hψ_nn · y) hle
    refine ⟨hs, (Summable.tsum_le_tsum hle hs hdom).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hB₁_sum y).2 (by dsimp [C_sh]; positivity)
  have hterm_pt : ∀ (n : ℤ) (z : ℂ),
      ‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        C₀ * (b n * ψ n z.im) := fun n z ↦ by
    rw [norm_mul, mul_assoc]
    calc ‖a n‖ * (‖interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2))
        ≤ ‖a n‖ * (C₀ * Real.exp (-(α / 2) * ‖ζ n‖ ^ 2) * ψ n z.im) :=
          mul_le_mul_of_nonneg_left (hΦ_bd hZ hδ_ud hinj n z) (norm_nonneg _)
      _ = C₀ * (b n * ψ n z.im) := by dsimp [b, ψ]; ring
  have hball_dom : ∀ R : ℝ, 0 < R → ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (n : ℤ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) R →
        ‖a n * interpLagrangeBasis α β ζ n z‖ ≤ u n := by
    intro R hR
    let C_ψ0 : ℝ := Real.exp (σ₁ ^ 2 / (α - β))
    let M_R : ℝ := C₀ * Real.exp ((α / 2) * R ^ 2) * Real.exp ((α - β) * R ^ 2 + σ₁ * R)
    let ψ_half : ℤ → ℝ := fun n ↦
      Real.exp (-((α - β) / 2) * (0 - (ζ n).im) ^ 2 + σ₁ * |0 - (ζ n).im|)
    have hψ_half_sum : Summable ψ_half := by
      obtain ⟨_, _, hB₂_sum⟩ := exists_uniform_tsum_exp_neg_quad_shift
        (show 0 < (α - β) / 4 by positivity) hσ₁.le (div_pos Real.pi_pos hβ)
      refine ((hB₂_sum 0).1.mul_left (Real.exp (((α - β) / 2) * Q ^ 2 + σ₁ * Q))).of_nonneg_of_le
        (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
      convert exp_neg_quad_sub_le_shift (half_pos hab) hσ₁.le (hZ'.2.2 n).2 (y := 0) using 4
      ring
    let u : ℤ → ℝ := fun n ↦ M_R * (b n ^ 2 + C_ψ0 * ψ_half n)
    refine ⟨u, (hb_sq_sum.add (hψ_half_sum.mul_left C_ψ0)).mul_left M_R, fun n z hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg z) hR.le).mpr hz.le
    have hzim : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz.le
    have hψ_rel : ψ n z.im ≤ Real.exp ((α - β) * R ^ 2 + σ₁ * R) * ψ_half n := by
      dsimp [ψ, ψ_half]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have habs : |z.im - (ζ n).im| ≤ R + |(ζ n).im| := by
        have := abs_add_le z.im (-(ζ n).im); rw [← sub_eq_add_neg, abs_neg] at this; linarith
      have hsq : (0 - (ζ n).im) ^ 2 ≤ 2 * (z.im - (ζ n).im) ^ 2 + 2 * R ^ 2 := by
        have h1 : |(ζ n).im| ≤ |z.im - (ζ n).im| + R := by
          have := abs_sub_abs_le_abs_sub (ζ n).im z.im; rw [abs_sub_comm] at this; linarith
        have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1; rw [sq_abs] at h2
        nlinarith [sq_abs (z.im - (ζ n).im), sq_nonneg (|z.im - (ζ n).im| - R)]
      have h1 := mul_le_mul_of_nonneg_left habs hσ₁.le; rw [mul_add] at h1
      have h2 : ((α - β) / 2) * (0 - (ζ n).im) ^ 2 ≤
          (α - β) * (z.im - (ζ n).im) ^ 2 + (α - β) * R ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq (half_pos hab).le).trans_eq (by ring)
      simp only [zero_sub, neg_sq, abs_neg, neg_mul] at h2 ⊢; linarith
    have hψ0_le : ψ_half n ≤ C_ψ0 := by
      dsimp [ψ_half, C_ψ0]; simp only [zero_sub, neg_sq, abs_neg]
      have h1 := exp_neg_quad_add_abs_le_const (γ := σ₁) (half_pos hab) (ζ n).im
      rw [show 2 * ((α - β) / 2) = α - β by ring] at h1
      exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))))
    have ham : b n * ψ_half n ≤ b n ^ 2 + C_ψ0 * ψ_half n := by
      have hsq_le : ψ_half n ^ 2 ≤ C_ψ0 * ψ_half n := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hψ0_le (Real.exp_pos _).le
      nlinarith [sq_nonneg (b n - ψ_half n)]
    have h1 : ‖a n * interpLagrangeBasis α β ζ n z‖ =
        (‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) *
          Real.exp ((α / 2) * ‖z‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]; simp
    rw [h1]
    have h2 : ‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        C₀ * Real.exp ((α - β) * R ^ 2 + σ₁ * R) * (b n ^ 2 + C_ψ0 * ψ_half n) :=
      calc ‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
          ≤ C₀ * (b n * ψ n z.im) := hterm_pt n z
        _ ≤ C₀ * (b n * (Real.exp ((α - β) * R ^ 2 + σ₁ * R) * ψ_half n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_rel (hb_nn n)) hC₀.le
        _ = (C₀ * Real.exp ((α - β) * R ^ 2 + σ₁ * R)) * (b n * ψ_half n) := by ring
        _ ≤ (C₀ * Real.exp ((α - β) * R ^ 2 + σ₁ * R)) * (b n ^ 2 + C_ψ0 * ψ_half n) :=
            mul_le_mul_of_nonneg_left ham (by positivity)
    calc (‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) *
          Real.exp ((α / 2) * ‖z‖ ^ 2)
        ≤ (C₀ * Real.exp ((α - β) * R ^ 2 + σ₁ * R) * (b n ^ 2 + C_ψ0 * ψ_half n)) *
            Real.exp ((α / 2) * R ^ 2) :=
          mul_le_mul h2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_sq (by positivity)))
            (Real.exp_pos _).le (by positivity)
      _ = u n := by dsimp [u, M_R]; ring
  let F : ℂ → ℂ := fun z ↦ ∑' n : ℤ, a n * interpLagrangeBasis α β ζ n z
  have hloc : TendstoLocallyUniformlyOn (fun s : Finset ℤ ↦ fun z ↦
      ∑ n ∈ s, a n * interpLagrangeBasis α β ζ n z) F atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
    let R : ℝ := max R₀ 1
    obtain ⟨u, hu_sum, hu_le⟩ := hball_dom R (by dsimp [R]; positivity)
    have hK_sub : K ⊆ Metric.ball (0 : ℂ) R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    exact (tendstoUniformlyOn_tsum hu_sum hu_le).mono hK_sub
  have hFd : Differentiable ℂ F := fun z ↦ by
    obtain ⟨u, hu_sum, hu_le⟩ := hball_dom (‖z‖ + 1) (by positivity)
    have hd_on := Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun n ↦ ((hΦ_diff n).const_mul (a n)).differentiableOn) isOpen_ball hu_le
    exact hd_on.differentiableAt (isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hF_sum : ∀ z : ℂ, Summable (fun n : ℤ ↦ a n * interpLagrangeBasis α β ζ n z) := fun z ↦ by
    obtain ⟨u, hu_sum, hu_le⟩ := hball_dom (‖z‖ + 1) (by positivity)
    exact hu_sum.of_norm_bounded fun n ↦
      hu_le n z (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  have hFq : IsCylinderQuasiPeriodic α 0 F := fun z k ↦ by
    dsimp [F]
    have hterm_qp : ∀ n : ℤ,
        a n * interpLagrangeBasis α β ζ n (z + (k : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ) +
            (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) *
            (a n * interpLagrangeBasis α β ζ n z) := fun n ↦ by
      rw [isCylinderQuasiPeriodic_interpLagrangeBasis hpos β ζ n z k]; ring
    simp_rw [hterm_qp, tsum_mul_left]
    simp only [Complex.ofReal_zero]
  have hF_interp : ∀ m : ℤ, F (ζ m) = a m := fun m ↦ by
    dsimp [F]
    have hterm_node : ∀ n : ℤ,
        a n * interpLagrangeBasis α β ζ n (ζ m) = if n = m then a m else 0 := fun n ↦ by
      rw [interpLagrangeBasis_at_node hZ hinj n m]
      split_ifs with hmn hnm hnm
      · subst hmn; simp
      · exact absurd hmn.symm hnm
      · exact absurd hnm.symm hmn
      · simp
    simp_rw [hterm_node, tsum_ite_eq]
  have hpt_sq : ∀ z : ℂ,
      ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
        (C₀ ^ 2 * M₁) * ∑' n : ℤ, b n ^ 2 * ψ n z.im := by
    intro z
    have hsq_a : ∀ n : ℤ, (b n * Real.sqrt (ψ n z.im)) ^ 2 = b n ^ 2 * ψ n z.im := fun n ↦ by
      rw [mul_pow, Real.sq_sqrt (hψ_nn n z.im)]
    have hsq_b : ∀ n : ℤ, (Real.sqrt (ψ n z.im)) ^ 2 = ψ n z.im := fun n ↦
      Real.sq_sqrt (hψ_nn n z.im)
    have hsum_a : Summable (fun n : ℤ ↦ (b n * Real.sqrt (ψ n z.im)) ^ 2) := by
      simp_rw [hsq_a]
      exact (hb_sq_sum.mul_left (Real.exp (σ₁ ^ 2 / (2 * (α - β))))).of_nonneg_of_le
        (fun n ↦ mul_nonneg (sq_nonneg _) (hψ_nn n z.im)) fun n ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((exp_neg_quad_add_abs_le_const hab (z.im - (ζ n).im)).trans
            (mul_le_of_le_one_right (Real.exp_pos _).le (hexp_le_one (z.im - (ζ n).im))))
          (sq_nonneg _)
    have hsum_b : Summable (fun n : ℤ ↦ (Real.sqrt (ψ n z.im)) ^ 2) := by
      simp_rw [hsq_b]; exact (hψ_row z.im).1
    obtain ⟨hab_sum, hcs⟩ := tsum_mul_sq_le_tsum_sq_mul_tsum_sq_int
      (fun n ↦ mul_nonneg (hb_nn n) (Real.sqrt_nonneg _))
      (fun n ↦ Real.sqrt_nonneg _) hsum_a hsum_b
    have hprod_eq : ∀ n : ℤ, (b n * Real.sqrt (ψ n z.im)) * Real.sqrt (ψ n z.im) =
        b n * ψ n z.im := fun n ↦ by
      rw [mul_assoc, Real.mul_self_sqrt (hψ_nn n z.im)]
    have hsum_bψ : Summable (fun n : ℤ ↦ b n * ψ n z.im) :=
      hab_sum.congr hprod_eq
    have hnorm_le : ‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ C₀ * ∑' n : ℤ, b n * ψ n z.im := by
      dsimp [F]
      calc ‖∑' n : ℤ, a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
          ≤ (∑' n : ℤ, ‖a n * interpLagrangeBasis α β ζ n z‖) * Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hF_sum z).norm)
              (Real.exp_pos _).le
        _ = ∑' n : ℤ, ‖a n * interpLagrangeBasis α β ζ n z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
            tsum_mul_right.symm
        _ ≤ ∑' n : ℤ, C₀ * (b n * ψ n z.im) :=
            Summable.tsum_le_tsum (fun n ↦ hterm_pt n z)
              ((hF_sum z).norm.mul_right _) (hsum_bψ.mul_left C₀)
        _ = C₀ * ∑' n : ℤ, b n * ψ n z.im := tsum_mul_left
    have hsq := (sq_le_sq₀ (by positivity)
      (mul_nonneg hC₀.le (tsum_nonneg fun n ↦ mul_nonneg (hb_nn n) (hψ_nn n z.im)))).mpr hnorm_le
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (-(α / 2) * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by ring, mul_pow] at hsq
    simp_rw [← hprod_eq, hsq_a, hsq_b] at hsq hcs
    calc ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
        ≤ C₀ ^ 2 * ((∑' n : ℤ, b n ^ 2 * ψ n z.im) * (∑' n : ℤ, ψ n z.im)) :=
          hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg C₀))
      _ ≤ C₀ ^ 2 * ((∑' n : ℤ, b n ^ 2 * ψ n z.im) * M₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hψ_row z.im).2
              (tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (hψ_nn n z.im)))
            (sq_nonneg C₀)
      _ = (C₀ ^ 2 * M₁) * ∑' n : ℤ, b n ^ 2 * ψ n z.im := by ring
  have hψ_strip : ∀ n : ℤ,
      ∫⁻ z in cylinderStrip, ENNReal.ofReal (ψ n z.im) = ENNReal.ofReal M₂ := by
    intro n
    have hfin : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ψ n p.2)
        ((volume.restrict (Ico (0 : ℝ) 1)).prod volume) :=
      (integrable_exp_neg_quad_sub_real (γ := σ₁) hab (ζ n).im).1.comp_snd
        (μ := volume.restrict (Ico (0 : ℝ) 1))
    have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' cylinderStrip =
        Ico (0 : ℝ) 1 ×ˢ univ := by
      ext p; simp
    have hint_strip : IntegrableOn (fun z : ℂ ↦ ψ n z.im) cylinderStrip volume := by
      rw [← Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage he,
        hpre, IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      exact hint_prod.congr (ae_of_all _ fun p ↦ by
        change ψ n (Complex.measurableEquivRealProd.symm p).im = ψ n p.2; simp)
    have hval_strip : (∫ z in cylinderStrip, ψ n z.im) = M₂ := by
      rw [← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb he _
          cylinderStrip,
        hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      have heq : (∫ p : ℝ × ℝ, ψ n (Complex.measurableEquivRealProd.symm p).im
          ∂((volume.restrict (Ico (0 : ℝ) 1)).prod volume)) =
          ∫ p : ℝ × ℝ, ψ n p.2 ∂((volume.restrict (Ico (0 : ℝ) 1)).prod volume) :=
        integral_congr_ae (ae_of_all _ fun p ↦ by simp)
      rw [heq, integral_prod _ hint_prod]; dsimp only
      rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
        Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
      exact (integrable_exp_neg_quad_sub_real (γ := σ₁) hab (ζ n).im).2
    rw [← hval_strip,
      ofReal_integral_eq_lintegral_ofReal hint_strip (ae_of_all _ fun z ↦ hψ_nn n z.im)]
  have hlint_bd :
      (∫⁻ z in cylinderStrip, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))) ≤
        ENNReal.ofReal (C_int ^ 2 * ∑' n : ℤ, ‖a n‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) := by
    have hpt_enn : ∀ z : ℂ,
        ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
          ∑' n : ℤ, ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2 * ψ n z.im) := fun z ↦ by
      have hsum_n : Summable (fun n : ℤ ↦ (C₀ ^ 2 * M₁) * (b n ^ 2 * ψ n z.im)) := by
        have hsum_bψ : Summable (fun n : ℤ ↦ b n ^ 2 * ψ n z.im) :=
          (hb_sq_sum.mul_left (Real.exp (σ₁ ^ 2 / (2 * (α - β))))).of_nonneg_of_le
            (fun n ↦ mul_nonneg (sq_nonneg _) (hψ_nn n z.im)) fun n ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((exp_neg_quad_add_abs_le_const hab (z.im - (ζ n).im)).trans
                (mul_le_of_le_one_right (Real.exp_pos _).le (hexp_le_one (z.im - (ζ n).im))))
              (sq_nonneg _)
        exact hsum_bψ.mul_left (C₀ ^ 2 * M₁)
      refine (ENNReal.ofReal_le_ofReal (hpt_sq z)).trans ?_
      rw [← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_n]
      exact le_of_eq (tsum_congr fun n ↦ by ring_nf)
    have hmeas : ∀ n : ℤ,
        AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2 * ψ n z.im))
          (volume.restrict cylinderStrip) := fun n ↦ by
      have hc : Continuous (fun z : ℂ ↦ C₀ ^ 2 * M₁ * b n ^ 2 * ψ n z.im) := by
        unfold ψ; fun_prop
      exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
    calc (∫⁻ z in cylinderStrip, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)))
        ≤ ∫⁻ z in cylinderStrip, ∑' n : ℤ, ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2 * ψ n z.im) :=
          lintegral_mono hpt_enn
      _ = ∑' n : ℤ, ∫⁻ z in cylinderStrip, ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2 * ψ n z.im) :=
          lintegral_tsum hmeas
      _ = ∑' n : ℤ, ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2) * ENNReal.ofReal M₂ := by
          refine tsum_congr fun n ↦ ?_
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ ^ 2 * M₁ * b n ^ 2)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hψ_strip n]
      _ = ENNReal.ofReal (C₀ ^ 2 * M₁ * M₂) * ∑' n : ℤ, ENNReal.ofReal (b n ^ 2) := by
          have hterm_eq : ∀ n : ℤ,
              ENNReal.ofReal (C₀ ^ 2 * M₁ * b n ^ 2) * ENNReal.ofReal M₂ =
                ENNReal.ofReal (C₀ ^ 2 * M₁ * M₂) * ENNReal.ofReal (b n ^ 2) := fun n ↦ by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          simp_rw [hterm_eq, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (C_int ^ 2 * ∑' n : ℤ, ‖a n‖ ^ 2 * Real.exp (-α * ‖ζ n‖ ^ 2)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg _) hb_sq_sum,
            ← ENNReal.ofReal_mul (by positivity)]
          have hCsq : C_int ^ 2 = C₀ ^ 2 * M₁ * M₂ := by
            dsimp [C_int]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          simp_rw [hb_sq, hCsq]
  have hFm : MemLp F 2 (cylinderGaussianMeasure α) := by
    rw [memLp_two_iff_integrable_sq_norm hFd.continuous.aestronglyMeasurable,
      integrable_cylinderGaussianMeasure_iff]
    refine ⟨((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
      (hFd.continuous.norm.pow 2)).aestronglyMeasurable, ?_⟩
    have hlint_eq :
        (∫⁻ z in cylinderStrip, ‖Real.exp (-α * ‖z‖ ^ 2) • ‖F z‖ ^ 2‖ₑ) =
        ∫⁻ z in cylinderStrip, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_cylinderStrip fun z _ ↦ ?_
      rw [smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        mul_comm]
    rw [HasFiniteIntegral, hlint_eq]
    exact hlint_bd.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hloc, hFd, hFq, hF_interp, hFd, hFq, hFm, ?_⟩
  let F_hilb : CylinderFockSpace α 0 := CylinderFockSpace.ofEntire hFd hFq hFm
  have hnorm_sq : ENNReal.ofReal (‖F_hilb‖ ^ 2) =
      ∫⁻ z in cylinderStrip, ENNReal.ofReal (‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
    have hint_g : IntegrableOn (fun z : ℂ ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
        cylinderStrip volume := by
      have h1 : IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) * ‖F_hilb z‖ ^ 2)
          cylinderStrip volume :=
        (integrable_cylinderGaussianMeasure_iff α).mp F_hilb.integrable_norm_sq
      refine h1.congr_fun (fun z _ ↦ ?_) measurableSet_cylinderStrip
      simp [F_hilb, CylinderFockSpace.ofEntire_apply, mul_comm]
    have hval_g : (∫ z in cylinderStrip, ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) = ‖F_hilb‖ ^ 2 := by
      rw [CylinderFockSpace.norm_sq_eq_integral, integral_cylinderGaussianMeasure]
      refine setIntegral_congr_fun measurableSet_cylinderStrip fun z _ ↦ ?_
      simp [F_hilb, CylinderFockSpace.ofEntire_apply, smul_eq_mul, mul_comm]
    rw [← hval_g, ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity))).mp
    (hnorm_sq.trans_le hlint_bd)

/-- **Theorem 6 (`L1329`–`L1417` of `arXiv:2412.21094v2`)**: every cylindrically separated set
`Z ⊆ cylinderStrip` whose upper cylindrical Beurling density satisfies
`cylinderUpperBeurlingDensity Z < α / π` (`0 < α`) is an interpolating set for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} (hsep : IsCylinderSeparated Z)
    (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) :
    IsCylinderFockInterpolatingSet α ν Z := by
  have hZ_sub : Z ⊆ cylinderStrip := ((isCylinderSeparated_def Z).mp hsep).1
  let w₀ : ℂ := ((ν * Real.pi / α : ℝ) : ℂ) * Complex.I
  rw [isCylinderFockInterpolatingSet_nuZero_iff hZ_sub]
  have hsep₀ : IsCylinderSeparated (Papers.arxiv_2412_21094.reduceStripShift w₀ Z) := by
    rw [reduceStripShift_def]; exact hsep.reduceStrip_add w₀
  have hdens₀ : cylinderUpperBeurlingDensity (Papers.arxiv_2412_21094.reduceStripShift w₀ Z) <
      α / Real.pi := by
    rwa [cylinderUpperBeurlingDensity_reduceStripShift hZ_sub hsep.hasBoundedStripCounts w₀]
  obtain ⟨β, Q, ζ, hβ, hβα, hinj, hsub_range, hsep_ζ, hclose_ζ⟩ :=
    exists_uniformlyClose_superseq_of_lt_upperBeurlingDensity hsep₀ hα.out hdens₀
  refine IsCylinderFockInterpolatingSet.subset hsub_range ?_
  have hQ : 0 ≤ Q := (isUniformlyCloseToStripLattice_def β Q ζ ▸ hclose_ζ).2.1
  obtain ⟨_, δ₀, hδ₀_pos, hζ_ud⟩ := (isCylinderSeparated_def (Set.range ζ)).mp hsep_ζ
  have hδ : 0 < min δ₀ 1 := lt_min hδ₀_pos zero_lt_one
  have hζ_ud' : Metric.IsUniformlyDiscreteWith (min δ₀ 1) (cylinderLift (Set.range ζ)) :=
    Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u hu v hv hne ↦
      (min_le_left δ₀ 1).trans (hζ_ud hu hv hne)⟩
  obtain ⟨C_int, hC_int, henv⟩ :=
    exists_interp_series_envelope hβ hβα hQ hδ (min_le_right δ₀ 1) hclose_ζ hζ_ud' hinj
  rw [isCylinderFockInterpolatingSet_iff_lp]
  refine ⟨((isCylinderSeparated_def (Set.range ζ)).mp hsep_ζ).1, C_int, hC_int, fun a ha ↦ ?_⟩
  let e : ℤ ≃ Set.range ζ := Equiv.ofInjective ζ hinj
  obtain ⟨_, _, _, hF_interp, hFd, hFq, hFm, hnorm_bd⟩ :=
    henv (fun n ↦ a (e n)) (e.summable_iff.mpr ha)
  refine ⟨CylinderFockSpace.ofEntire hFd hFq hFm, fun z ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := e.surjective z
    rw [CylinderFockSpace.ofEntire_apply]; exact hF_interp n
  · rw [← e.tsum_eq (fun z : Set.range ζ ↦ ‖a z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2))]
    exact hnorm_bd
end Papers.arxiv_2412_21094
