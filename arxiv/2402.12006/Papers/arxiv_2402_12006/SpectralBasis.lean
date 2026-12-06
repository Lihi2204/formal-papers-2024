module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.ImprovedFountain
public import Papers.arxiv_2402_12006.SpectralSplitting

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Denumerable
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Spectral Norm Equivalence, Separability, and Fountain Splitting on `H^s(ℝ³)`

This module connects the continuous functional calculus spectral decomposition
`Hs s = Y ⊕⊥ Z` of `SpectralSplitting.lean` to the Gu–Zhou Improved Fountain Theorem framework
in `ImprovedFountain.lean`:

1. `sqrtAbsFormOperatorCLE`: continuous linear equivalence `T = |L|^{1/2} : Hs s ≃L[ℝ] Hs s`
   isometrically transporting `specNorm s V` to the standard `Hs s` norm while commuting with
   `negProj s V` (`P`) and `posProj s V` (`Q`).
2. `secondCountableTopology_Hs`: second-countability (and hence separability) of `Hs s`, proved
   without exporting an orphan typeclass instance on `PaperLib.RealFracSobolev`.
3. `infiniteDimensional_posProj_range`: for `0 < s` and `HasSpectralGapPotential s V`, the
   positive spectral subspace `Z = range (posProj s V)` is infinite-dimensional, proved via
   compactly supported frequency-band bump functions whose inverse Fourier transforms are real
   `H^s(ℝ³)` functions supported above `(2πR)^{2s} > ‖V‖_∞ + 1`.
4. `exists_fountainSplitting` and `tendsto_toWeakSpace_zero_of_mem_fountainZ`: existence of an
   orthonormal-or-zero sequence `e : ℕ → Hs s` spanning `Y` and a countable Hilbert basis
   `f : HilbertBasis ℕ ℝ Z`, together with weak nullity of norm-bounded sequences in the
   tail subspaces `fountainZ f k`.

## Main declarations

* `Papers.arxiv_2402_12006.sqrtAbsFormOperatorCLE`: continuous linear equivalence `|L|^{1/2}`
  sending `specNorm s V` to `‖·‖` and commuting with `negProj` and `posProj`.
* `Papers.arxiv_2402_12006.secondCountableTopology_Hs`: second-countability of `Hs s`.
* `Papers.arxiv_2402_12006.infiniteDimensional_posProj_range`: infinite-dimensionality of `Z`.
* `Papers.arxiv_2402_12006.exists_fountainSplitting`: construction of `FountainSplitting` on
  `Hs s` for `P = negProj s V`, `Q = posProj s V`.
* `Papers.arxiv_2402_12006.tendsto_toWeakSpace_zero_of_mem_fountainZ`: weak convergence to `0`
  for norm-bounded sequences in `fountainZ f k`.

## Source correspondence

* `LMX24.tex` (Sections 2 and 3, lines 486–527 and 822–846):
  * Spectral projections `P`, `Q` and subspaces `Y`, `Z` (lines 486–494).
  * Equivalence of `‖·‖_X = ‖|L|^{1/2}·‖_{L²}` with `‖·‖_{H^s}` (lines 518–519):
    `sqrtAbsFormOperatorCLE`.
  * Separable Hilbert bases `{e_j}` of `Y` and `{f_j}` of `Z` (lines 822–835, 842–846):
    `secondCountableTopology_Hs`, `infiniteDimensional_posProj_range`, `exists_fountainSplitting`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal FourierTransform InnerProductSpace Real SchwartzMap

namespace Papers.arxiv_2402_12006

/-! ### Continuous Linear Equivalence `|L|^{1/2}` -/

section SpectralEquivalence

private lemma invSqrt_mul_sqrtAbs {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) * sqrtAbsFormOperator s V = 1 := by
  have ha := isSelfAdjoint_formOperator s V
  have hcont_inv :
      ContinuousOn (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (spectrum ℝ (formOperator s V)) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
  change cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) *
    cfc (fun t : ℝ ↦ Real.sqrt |t|) (formOperator s V) = 1
  rw [← cfc_mul (hf := hcont_inv) (hg := by fun_prop)]
  have heq : EqOn (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹ * Real.sqrt |t|) (1 : ℝ → ℝ)
      (spectrum ℝ (formOperator s V)) := fun t ht ↦ by
    have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
  rw [cfc_congr heq, cfc_one ℝ (formOperator s V) ha]

private lemma sqrtAbs_mul_invSqrt {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    sqrtAbsFormOperator s V * cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) = 1 := by
  have ha := isSelfAdjoint_formOperator s V
  have hcont_inv :
      ContinuousOn (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (spectrum ℝ (formOperator s V)) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
    have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
  change cfc (fun t : ℝ ↦ Real.sqrt |t|) (formOperator s V) *
    cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) = 1
  rw [← cfc_mul (hf := by fun_prop) (hg := hcont_inv)]
  have heq : EqOn (fun t : ℝ ↦ Real.sqrt |t| * (Real.sqrt |t|)⁻¹) (1 : ℝ → ℝ)
      (spectrum ℝ (formOperator s V)) := fun t ht ↦ by
    have hne : t ≠ 0 := fun h ↦ hV.2 (h ▸ ht)
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr hne)).ne'
  rw [cfc_congr heq, cfc_one ℝ (formOperator s V) ha]

/-- Continuous linear equivalence `|L|^{1/2} : Hs s ≃L[ℝ] Hs s` mapping the spectral norm
`specNorm s V u` to the Hilbert norm `‖|L|^{1/2} u‖` while commuting with `negProj` and
`posProj`. -/
@[nolint defsWithUnderscore]
def sqrtAbsFormOperatorCLE {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    Hs s ≃L[ℝ] Hs s where
  toLinearEquiv :=
    { toFun := ⇑(sqrtAbsFormOperator s V)
      invFun := ⇑(cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V) : Hs s →L[ℝ] Hs s)
      map_add' := fun u v ↦ map_add (sqrtAbsFormOperator s V) u v
      map_smul' := fun c u ↦ map_smul (sqrtAbsFormOperator s V) c u
      left_inv := fun u ↦ congrArg (fun T : Hs s →L[ℝ] Hs s ↦ T u) (invSqrt_mul_sqrtAbs hV)
      right_inv := fun u ↦ congrArg (fun T : Hs s →L[ℝ] Hs s ↦ T u) (sqrtAbs_mul_invSqrt hV) }
  continuous_toFun := (sqrtAbsFormOperator s V).continuous
  continuous_invFun := (cfc (fun t : ℝ ↦ (Real.sqrt |t|)⁻¹) (formOperator s V)).continuous

@[simp]
theorem sqrtAbsFormOperatorCLE_apply {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) :
    sqrtAbsFormOperatorCLE hV u = sqrtAbsFormOperator s V u := by rfl

theorem norm_sqrtAbsFormOperatorCLE {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) :
    ‖sqrtAbsFormOperatorCLE hV u‖ = specNorm s V u := by
  rw [sqrtAbsFormOperatorCLE_apply, specNorm_def]

theorem inner_sqrtAbsFormOperatorCLE {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u v : Hs s) :
    ⟪sqrtAbsFormOperatorCLE hV u, sqrtAbsFormOperatorCLE hV v⟫_ℝ = specInner s V u v := by
  rw [sqrtAbsFormOperatorCLE_apply, sqrtAbsFormOperatorCLE_apply]
  rfl

@[simp]
theorem specNorm_sqrtAbsFormOperatorCLE_symm {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (x : Hs s) :
    specNorm s V ((sqrtAbsFormOperatorCLE hV).symm x) = ‖x‖ := by
  rw [← norm_sqrtAbsFormOperatorCLE hV, ContinuousLinearEquiv.apply_symm_apply]

theorem sqrtAbsFormOperatorCLE_comm_negProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    sqrtAbsFormOperatorCLE hV (negProj s V u) = negProj s V (sqrtAbsFormOperatorCLE hV u) := by
  have hcomm : Commute (sqrtAbsFormOperator s V) (negProj s V) :=
    cfc_commute_cfc _ _ (formOperator s V)
  simpa [sqrtAbsFormOperatorCLE_apply] using DFunLike.congr_fun hcomm u

theorem sqrtAbsFormOperatorCLE_comm_posProj {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (u : Hs s) :
    sqrtAbsFormOperatorCLE hV (posProj s V u) = posProj s V (sqrtAbsFormOperatorCLE hV u) := by
  have hcomm : Commute (sqrtAbsFormOperator s V) (posProj s V) :=
    cfc_commute_cfc _ _ (formOperator s V)
  simpa [sqrtAbsFormOperatorCLE_apply] using DFunLike.congr_fun hcomm u

theorem negProj_sqrtAbsFormOperatorCLE_symm {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (x : Hs s) :
    negProj s V ((sqrtAbsFormOperatorCLE hV).symm x) =
      (sqrtAbsFormOperatorCLE hV).symm (negProj s V x) := by
  apply (sqrtAbsFormOperatorCLE hV).injective
  rw [sqrtAbsFormOperatorCLE_comm_negProj, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem posProj_sqrtAbsFormOperatorCLE_symm {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (x : Hs s) :
    posProj s V ((sqrtAbsFormOperatorCLE hV).symm x) =
      (sqrtAbsFormOperatorCLE hV).symm (posProj s V x) := by
  apply (sqrtAbsFormOperatorCLE hV).injective
  rw [sqrtAbsFormOperatorCLE_comm_posProj, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end SpectralEquivalence

/-! ### Second-Countability of `H^s(ℝ³)` -/

section SecondCountable

/-- Second-countability of `Hs s`, proved via the isometric embedding
`u ↦ (u.weightedFourier, u.toLp)` into `Lp ℂ 2 volume × Lp ℝ 2 volume`. -/
theorem secondCountableTopology_Hs (s : ℝ) : SecondCountableTopology (Hs s) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by decide⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 (volume : Measure R3)) := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure R3)) := inferInstance
  let Φ : Hs s → Lp ℂ 2 (volume : Measure R3) × Lp ℝ 2 (volume : Measure R3) :=
    fun u ↦ (PaperLib.RealFracSobolev.weightedFourierCLM u, PaperLib.RealFracSobolev.toLpCLM u)
  have hcont : Continuous Φ :=
    PaperLib.RealFracSobolev.weightedFourierCLM.continuous.prodMk
      PaperLib.RealFracSobolev.toLpCLM.continuous
  have hanti : AntilipschitzWith (NNReal.sqrt 2) Φ := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro u v
    rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    have hsq : ‖u - v‖ ^ 2 ≤ (Real.sqrt 2 *
        max ‖PaperLib.RealFracSobolev.weightedFourierCLM u -
              PaperLib.RealFracSobolev.weightedFourierCLM v‖
            ‖PaperLib.RealFracSobolev.toLpCLM u -
              PaperLib.RealFracSobolev.toLpCLM v‖) ^ 2 := by
      have hw : PaperLib.RealFracSobolev.weightedFourierCLM u -
          PaperLib.RealFracSobolev.weightedFourierCLM v = (u - v).weightedFourier := by
        rw [← map_sub, PaperLib.RealFracSobolev.weightedFourierCLM_apply]
      have hl : PaperLib.RealFracSobolev.toLpCLM u -
          PaperLib.RealFracSobolev.toLpCLM v = (u - v).toLp := by
        rw [← map_sub, PaperLib.RealFracSobolev.toLpCLM_apply]
      rw [hw, hl, PaperLib.RealFracSobolev.norm_sq_eq (u - v),
        PaperLib.RealFracSobolev.fracSeminormSq_eq_norm_sq (u - v), mul_pow,
        Real.sq_sqrt (by norm_num)]
      set m : ℝ := max ‖(u - v).weightedFourier‖ ‖(u - v).toLp‖
      have h1 : ‖(u - v).weightedFourier‖ ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      have h2 : ‖(u - v).toLp‖ ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      linarith
    have hrhs_nn : 0 ≤ (NNReal.sqrt 2 : ℝ) *
        max ‖PaperLib.RealFracSobolev.weightedFourierCLM u -
              PaperLib.RealFracSobolev.weightedFourierCLM v‖
            ‖PaperLib.RealFracSobolev.toLpCLM u -
              PaperLib.RealFracSobolev.toLpCLM v‖ := by
      positivity
    have hle_sq : ‖u - v‖ ^ 2 ≤ ((NNReal.sqrt 2 : ℝ) *
        max ‖PaperLib.RealFracSobolev.weightedFourierCLM u -
              PaperLib.RealFracSobolev.weightedFourierCLM v‖
            ‖PaperLib.RealFracSobolev.toLpCLM u -
              PaperLib.RealFracSobolev.toLpCLM v‖) ^ 2 := by
      simpa only [Real.coe_sqrt, NNReal.coe_ofNat] using hsq
    nlinarith [norm_nonneg (u - v), hrhs_nn]
  exact (hanti.isInducing hcont).secondCountableTopology

end SecondCountable

/-! ### Infinite-Dimensionality of the Positive Spectral Subspace `Z` -/

section PositiveSubspaceInfiniteDim

private lemma norm_euclideanSingle_zero :
    ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3)‖ = 1 := by
  simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0]

private lemma fourier_conj_symm_real {ψ : R3 → ℂ}
    (hψ_real : ∀ ξ : R3, star (ψ ξ) = ψ ξ)
    (hψ_even : ∀ ξ : R3, ψ (-ξ) = ψ ξ)
    (g : 𝓢(R3, ℂ)) (hg : ∀ ξ : R3, g ξ = ψ ξ) (x : R3) :
    ((𝓕⁻ g : 𝓢(R3, ℂ)) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change Complex.conjCLE ((𝓕⁻ g : 𝓢(R3, ℂ)) x) = (𝓕⁻ g : 𝓢(R3, ℂ)) x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hint : Integrable (fun ξ : R3 ↦
      Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ) volume := by
    refine (g.integrable (μ := volume)).norm.mono' ?_ ?_
    · exact (show Continuous (fun ξ : R3 ↦ Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I)) by
        fun_prop).aestronglyMeasurable.smul g.continuous.aestronglyMeasurable
    · filter_upwards with ξ
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← Complex.conjCLE.integral_comp_comm]
  let negEquiv : R3 ≃ᵐ R3 := (Homeomorph.neg R3).toMeasurableEquiv
  have hmp : MeasurePreserving negEquiv (volume : Measure R3) (volume : Measure R3) :=
    Measure.measurePreserving_neg (volume : Measure R3)
  calc ∫ ξ : R3, Complex.conjCLE (Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ)
      = ∫ ξ : R3, Complex.exp (↑(2 * π * ⟪-ξ, x⟫_ℝ) * Complex.I) • g (-ξ) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          change (starRingEnd ℂ) (Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) * g ξ) =
            Complex.exp (↑(2 * π * ⟪-ξ, x⟫_ℝ) * Complex.I) * g (-ξ)
          rw [map_mul, ← Complex.exp_conj, ← Complex.star_def, hg ξ,
            hψ_real ξ, ← hψ_even ξ, ← hg (-ξ)]
          congr 2
          simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
            inner_neg_left]
          push_cast
          ring
    _ = ∫ ξ : R3, Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ :=
        hmp.integral_comp' (fun ξ : R3 ↦ Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) • g ξ)

private lemma ae_eq_zero_of_continuous_zero_ae {f : R3 → ℂ} (hf : Continuous f)
    (hae : f =ᵐ[volume] 0) (x : R3) : f x = 0 := by
  by_contra hne
  have hopen : IsOpen (f ⁻¹' ({0}ᶜ : Set ℂ)) :=
    hf.isOpen_preimage _ isOpen_compl_singleton
  have hpos : 0 < volume (f ⁻¹' ({0}ᶜ : Set ℂ)) := hopen.measure_pos volume ⟨x, hne⟩
  have hsub : f ⁻¹' ({0}ᶜ : Set ℂ) ⊆ {y : R3 | f y ≠ 0} := fun _ hy ↦ hy
  have hzero : volume {y : R3 | f y ≠ 0} = 0 := ae_iff.mp hae
  exact hpos.ne' (measure_mono_null hsub hzero)

private lemma freq_band_Hs_vector {s : ℝ} (R₀ : ℝ) (_hR₀ : 1 ≤ R₀) (k : ℕ) :
    let b : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let ξk : R3 := (R₀ + 2 * (k : ℝ) + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let ψk : R3 → ℂ := fun η ↦ ((b (η - ξk) + b (-η - ξk) : ℝ) : ℂ)
    ∃ uk : Hs s, uk.fourierLp =ᵐ[volume] ψk := by
  intro b ξk ψk
  have hsmooth1 : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 ↦ b (η - ξk)) :=
    b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsmooth2 : ContDiff ℝ (⊤ : ℕ∞) (fun η : R3 ↦ b (-η - ξk)) :=
    b.contDiff.comp (contDiff_id.neg.sub contDiff_const)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) ψk :=
    Complex.ofRealCLM.contDiff.comp (hsmooth1.add hsmooth2)
  have hsupp1 : HasCompactSupport (fun η : R3 ↦ b (η - ξk)) :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight ξk)
  have hsupp2 : HasCompactSupport (fun η : R3 ↦ b (-η - ξk)) := by
    have heq : (fun η : R3 ↦ b (-η - ξk)) =
        (b : R3 → ℝ) ∘ ((Homeomorph.addRight ξk).trans (Homeomorph.neg R3)) := by
      ext η
      simp [sub_eq_add_neg, add_comm]
    rw [heq]
    exact b.hasCompactSupport.comp_homeomorph ((Homeomorph.addRight ξk).trans (Homeomorph.neg R3))
  have hsupp : HasCompactSupport ψk :=
    (hsupp1.add hsupp2).comp_left Complex.ofReal_zero
  let gk : 𝓢(R3, ℂ) := hsupp.toSchwartzMap hsmooth
  have hgk : ∀ η : R3, gk η = ψk η := fun η ↦ rfl
  have hreal_ψ : ∀ η : R3, star (ψk η) = ψk η := fun η ↦ by simp [ψk]
  have heven_ψ : ∀ η : R3, ψk (-η) = ψk η := fun η ↦ by
    simp only [ψk, neg_neg, add_comm]
  have him_zero : ∀ x : R3, ((𝓕⁻ gk : 𝓢(R3, ℂ)) x).im = 0 :=
    fourier_conj_symm_real hreal_ψ heven_ψ gk hgk
  let fk : 𝓢(R3, ℂ) := 𝓕⁻ gk
  let fkReal : 𝓢(R3, ℝ) := fk.postcompCLM Complex.reCLM
  let vk : Lp ℝ 2 (volume : Measure R3) := fkReal.toLp 2
  have hvk_eq : Complex.ofRealCLM.compLp vk = fk.toLp 2 := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp vk, fkReal.coeFn_toLp 2,
      fk.coeFn_toLp 2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, SchwartzMap.postcompCLM_apply]
    exact Complex.ext (by simp) (by simpa using (him_zero x).symm)
  have hfourier_vk : 𝓕 (Complex.ofRealCLM.compLp vk) = gk.toLp 2 := by
    rw [hvk_eq, SchwartzMap.toLp_fourier_eq]
    congr 1
    exact FourierInvPair.fourier_fourierInv_eq gk
  have hmem_lp : MemLp (fun η : R3 ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
      (𝓕 (Complex.ofRealCLM.compLp vk)) η) 2 volume := by
    have hcont_w : Continuous (fun η : R3 ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ψk η) := by
      refine Continuous.smul (Complex.continuous_ofReal.comp ?_) hsmooth.continuous
      exact ((continuous_const.add (continuous_norm.pow 2)).rpow continuous_const fun η ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2).ne')
    have hsupp_w : HasCompactSupport
        (fun η : R3 ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • ψk η) :=
      HasCompactSupport.smul_left (f := fun η : R3 ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) hsupp
    refine (hcont_w.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp_w).ae_eq ?_
    have hgk_coe : (gk.toLp 2 : Lp ℂ 2 (volume : Measure R3)) =ᵐ[volume] gk := gk.coeFn_toLp 2
    rw [← hfourier_vk] at hgk_coe
    filter_upwards [hgk_coe] with η hη
    rw [hη, hgk η]
  have hmem_sob : TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp vk)) :=
    (PaperLib.RealFracSobolev.memSobolev_iff_memLp_japaneseBracket_smul_fourier vk).mpr hmem_lp
  refine ⟨⟨vk, hmem_sob⟩, ?_⟩
  rw [PaperLib.RealFracSobolev.fourierLp_def]
  change ⇑(𝓕 (Complex.ofRealCLM.compLp vk) : Lp ℂ 2 (volume : Measure R3)) =ᵐ[volume] ψk
  rw [hfourier_vk]
  filter_upwards [gk.coeFn_toLp 2] with η hη
  exact hη.trans (hgk η)

private lemma shell_bounds_of_bump_ne_zero {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (k : ℕ) {η : R3}
    (hb : ContDiffBump (0 : R3)) (_hrIn : hb.rIn = 1 / 2) (hrOut : hb.rOut = 1)
    (hsupp : hb (η - (R₀ + 2 * (k : ℝ) + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      hb (-η - (R₀ + 2 * (k : ℝ) + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0) :
    R₀ + 2 * (k : ℝ) < ‖η‖ ∧ ‖η‖ < R₀ + 2 * (k : ℝ) + 2 := by
  set ξk : R3 := (R₀ + 2 * (k : ℝ) + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hξk_norm : ‖ξk‖ = R₀ + 2 * (k : ℝ) + 1 := by
    rw [norm_smul, norm_euclideanSingle_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hmem : η - ξk ∈ Metric.ball (0 : R3) 1 ∨ -η - ξk ∈ Metric.ball (0 : R3) 1 := by
    by_contra hnot
    push Not at hnot
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    have h1 : hb (η - ξk) = 0 :=
      hb.zero_of_le_dist (by rw [hrOut, dist_zero_right]; exact hnot.1)
    have h2 : hb (-η - ξk) = 0 :=
      hb.zero_of_le_dist (by rw [hrOut, dist_zero_right]; exact hnot.2)
    exact hsupp (by rw [h1, h2, add_zero])
  rcases hmem with hball | hball
  · rw [Metric.mem_ball, dist_zero_right] at hball
    have hlow : ‖ξk‖ - 1 < ‖η‖ := by
      have := norm_sub_norm_le ξk η
      rw [norm_sub_rev] at this
      linarith
    have hup : ‖η‖ < ‖ξk‖ + 1 := by
      calc ‖η‖ = ‖(η - ξk) + ξk‖ := by simp
        _ ≤ ‖η - ξk‖ + ‖ξk‖ := norm_add_le _ _
        _ < 1 + ‖ξk‖ := by linarith
        _ = ‖ξk‖ + 1 := by ring
    exact ⟨by linarith, by linarith⟩
  · rw [Metric.mem_ball, dist_zero_right] at hball
    have hlow : ‖ξk‖ - 1 < ‖η‖ := by
      have := norm_sub_norm_le ξk (-η)
      rw [norm_neg, norm_sub_rev] at this
      linarith
    have hup : ‖η‖ < ‖ξk‖ + 1 := by
      calc ‖η‖ = ‖-η‖ := (norm_neg η).symm
        _ = ‖(-η - ξk) + ξk‖ := by simp
        _ ≤ ‖-η - ξk‖ + ‖ξk‖ := norm_add_le _ _
        _ < 1 + ‖ξk‖ := by linarith
        _ = ‖ξk‖ + 1 := by ring
    exact ⟨by linarith, by linarith⟩

/-- Infinite-dimensionality of the positive spectral subspace `Z = range (posProj s V)` for
`0 < s` and `HasSpectralGapPotential s V`. -/
theorem infiniteDimensional_posProj_range {s : ℝ} (hs : 0 < s) {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) :
    ¬ FiniteDimensional ℝ (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) := by
  intro hfin
  let Z : Submodule ℝ (Hs s) := LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)
  let n : ℕ := Module.finrank ℝ Z
  let b : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_in : b.rIn = 1 / 2 := rfl
  have hb_out : b.rOut = 1 := rfl
  let M : ℝ := (eLpNorm V ⊤ volume).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  let R₀ : ℝ := max 1 (((M + 2) ^ (1 / (2 * s))) / (2 * π) + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_gt : ((M + 2) ^ (1 / (2 * s))) / (2 * π) < R₀ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let e₀ : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let ξ : ℕ → R3 := fun k ↦ (R₀ + 2 * (k : ℝ) + 1) • e₀
  let ψ : ℕ → R3 → ℂ := fun k η ↦ ((b (η - ξ k) + b (-η - ξ k) : ℝ) : ℂ)
  choose u hu_fourier using fun k : ℕ ↦ freq_band_Hs_vector (s := s) R₀ hR₀_ge1 k
  have hψ_cont : ∀ k : ℕ, Continuous (ψ k) := fun k ↦
    Complex.continuous_ofReal.comp
      ((b.continuous.comp (continuous_id.sub continuous_const)).add
        (b.continuous.comp (continuous_id.neg.sub continuous_const)))
  have hψ_diag : ∀ j : ℕ, 1 ≤ (ψ j (ξ j)).re := fun j ↦ by
    have h0 : b (ξ j - ξ j) = 1 := by
      rw [sub_self]
      exact b.one_of_mem_closedBall (by simp [hb_in])
    have hnn : 0 ≤ b (-ξ j - ξ j) := b.nonneg
    simp only [ψ, Complex.ofReal_re]
    linarith
  have hψ_off : ∀ i j : ℕ, i ≠ j → ψ i (ξ j) = 0 := fun i j hij ↦ by
    by_contra hne
    have hne_real : b (ξ j - ξ i) + b (-ξ j - ξ i) ≠ 0 := fun h ↦
      hne (by simp only [ψ, h, Complex.ofReal_zero])
    have hbd := shell_bounds_of_bump_ne_zero hR₀_ge1 i b hb_in hb_out hne_real
    have hξj_norm : ‖ξ j‖ = R₀ + 2 * (j : ℝ) + 1 := by
      dsimp only [ξ, e₀]
      rw [norm_smul, norm_euclideanSingle_zero, mul_one, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    rw [hξj_norm] at hbd
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hweight_ge : ∀ k : ℕ, ∀ {η : R3}, ψ k η ≠ 0 →
      M + 2 ≤ (2 * π * ‖η‖) ^ (2 * s) := fun k {η} hne ↦ by
    have hne_real : b (η - ξ k) + b (-η - ξ k) ≠ 0 := fun h ↦
      hne (by simp only [ψ, h, Complex.ofReal_zero])
    have hbd := shell_bounds_of_bump_ne_zero hR₀_ge1 k b hb_in hb_out hne_real
    have hη_gt : R₀ < ‖η‖ := by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
    have hbase : (M + 2) ^ (1 / (2 * s)) ≤ 2 * π * ‖η‖ := by
      have h1 : (M + 2) ^ (1 / (2 * s)) < 2 * π * R₀ :=
        (div_lt_iff₀' (by positivity : 0 < 2 * π)).mp hR₀_gt
      have h2 : 2 * π * R₀ < 2 * π * ‖η‖ := mul_lt_mul_of_pos_left hη_gt (by positivity)
      linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase
      (by positivity : 0 ≤ 2 * s)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * s ≠ 0),
      Real.rpow_one] at hpow
  let v : Fin (n + 1) → Z := fun i ↦ ⟨posProj s V (u i), LinearMap.mem_range_self _ (u i)⟩
  have hv_ind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let U : Hs s := ∑ i : Fin (n + 1), c i • u i
    have hQU : posProj s V U = 0 := by
      have heq : (∑ i : Fin (n + 1), c i • v i).1 = posProj s V U := by
        dsimp only [U]
        rw [map_sum, Submodule.coe_sum]
        congr 1 with i
        rw [map_smul, SetLike.val_smul]
      rw [← heq, hc, ZeroMemClass.coe_zero]
    have hB_le : formBilin s V U U ≤ 0 := by
      rw [formBilin_self_eq_specNorm_sq_sub hV U, hQU, specNorm_zero]
      linarith [sq_nonneg (specNorm s V (negProj s V U))]
    have hU_fourier : U.fourierLp =ᵐ[volume] fun η : R3 ↦ ∑ i : Fin (n + 1), (c i : ℂ) * ψ i η := by
      have hsum : U.fourierLp = ∑ i : Fin (n + 1), (c i : ℂ) • (u i).fourierLp := by
        dsimp only [U]
        clear hB_le hQU hc
        induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
        | empty => simp [PaperLib.RealFracSobolev.fourierLp_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PaperLib.RealFracSobolev.fourierLp_add,
            PaperLib.RealFracSobolev.fourierLp_smul, ih]
      rw [hsum]
      have hae : ∀ i : Fin (n + 1),
          (fun η : R3 ↦ ((c i : ℂ) • (u i).fourierLp) η) =ᵐ[volume]
            fun η : R3 ↦ (c i : ℂ) * ψ i η := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (c i : ℂ) (u i).fourierLp, hu_fourier i] with η h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have hfin_ae : ∀ᵐ η ∂volume, ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          ((c i : ℂ) • (u i).fourierLp) η = (c i : ℂ) * ψ i η :=
        (Filter.eventually_all.mpr fun i ↦ hae i).mono fun _ h i _ ↦ h i
      have hcoe_sum :
          (∑ i : Fin (n + 1), (c i : ℂ) • (u i).fourierLp : Lp ℂ 2 (volume : Measure R3))
            =ᵐ[volume] fun η ↦ ∑ i : Fin (n + 1), ((c i : ℂ) • (u i).fourierLp) η := by
        clear hB_le hQU hc U hsum hae hfin_ae
        induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℂ 2 volume
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((c a : ℂ) • (u a).fourierLp)
            (∑ i ∈ s, (c i : ℂ) • (u i).fourierLp), ih] with η hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      filter_upwards [hcoe_sum, hfin_ae] with η hη1 hη2
      rw [hη1]
      exact Finset.sum_congr rfl hη2
    have hsemi_ge : (M + 2) * ‖U.toLp‖ ^ 2 ≤ U.fracSeminormSq := by
      have hnorm_eq : ‖U.toLp‖ ^ 2 = ∫ η : R3, ‖U.fourierLp η‖ ^ 2 := by
        rw [← PaperLib.RealFracSobolev.norm_fourierLp U,
          norm_sq_eq_re_inner (𝕜 := ℂ) U.fourierLp, L2.inner_def, RCLike.re_to_complex]
        have hint : Integrable (fun η : R3 ↦ ⟪U.fourierLp η, U.fourierLp η⟫_ℂ) volume :=
          L2.integrable_inner U.fourierLp U.fourierLp
        change Complex.reCLM (∫ η : R3, ⟪U.fourierLp η, U.fourierLp η⟫_ℂ) = _
        rw [← Complex.reCLM.integral_comp_comm hint]
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        change (⟪U.fourierLp η, U.fourierLp η⟫_ℂ).re = ‖U.fourierLp η‖ ^ 2
        exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (U.fourierLp η)).symm
      rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hs.le U, hnorm_eq,
        ← integral_const_mul]
      have hint1 : Integrable (fun η : R3 ↦ (M + 2) * ‖U.fourierLp η‖ ^ 2) volume :=
        ((Lp.memLp U.fourierLp).norm.integrable_sq).const_mul (M + 2)
      have hint2 : Integrable (fun η : R3 ↦ (2 * π * ‖η‖) ^ (2 * s) * ‖U.fourierLp η‖ ^ 2)
          volume := by
        have hm := (PaperLib.RealFracSobolev.memLp_weightedFourier hs.le U).norm.integrable_sq
        refine hm.congr (.of_forall fun η ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
          ← Real.rpow_natCast ((2 * π * ‖η‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [hU_fourier] with η hη
      by_cases hsum0 : (∑ i : Fin (n + 1), (c i : ℂ) * ψ i η) = 0
      · have h0 : U.fourierLp η = 0 := hη.trans hsum0
        simp [h0]
      · have hex : ∃ i : Fin (n + 1), ψ i η ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hsum0 (Finset.sum_eq_zero fun i _ ↦ by simp [hall i])
        rcases hex with ⟨k, hk⟩
        have hw := hweight_ge k.val hk
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    have hpot_ge : -M * ‖U.toLp‖ ^ 2 ≤ ∫ x : R3, V x * (U.toLp x * U.toLp x) := by
      have hV_bd : ∀ᵐ x ∂volume, |V x| ≤ M := by
        have hlt : eLpNorm V ⊤ volume < ⊤ := hV.1.2.eLpNorm_lt_top
        dsimp only [M]
        rw [eLpNorm_exponent_top] at hlt ⊢
        · filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
          simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
        · exact hV.1.2.aestronglyMeasurable
        · exact hV.1.2.aestronglyMeasurable
      have hint_sq : Integrable (fun x : R3 ↦ U.toLp x * U.toLp x) volume :=
        (Lp.memLp U.toLp).integrable_mul (Lp.memLp U.toLp)
      have hint_V : Integrable (fun x : R3 ↦ V x * (U.toLp x * U.toLp x)) volume :=
        hint_sq.bdd_mul hV.1.2.aestronglyMeasurable hV_bd
      have hnorm_sq : ∫ x : R3, U.toLp x * U.toLp x = ‖U.toLp‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℝ) U.toLp, RCLike.re_to_real, L2.inner_def]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [RCLike.inner_apply, conj_trivial]
      rw [← hnorm_sq, ← integral_const_mul]
      refine integral_mono_ae (hint_sq.const_mul (-M)) hint_V ?_
      filter_upwards [hV_bd] with x hx
      have hle : -M ≤ V x := neg_le_of_abs_le hx
      exact mul_le_mul_of_nonneg_right hle (mul_self_nonneg _)
    have hB_ge : 2 * ‖U.toLp‖ ^ 2 ≤ formBilin s V U U := by
      rw [formBilin_def, ← PaperLib.RealFracSobolev.fracSeminormSq_def]
      linarith
    have hU_toLp_zero : U.toLp = 0 := by
      have hsq_nonpos : ‖U.toLp‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))
    have hU_zero : U = 0 := PaperLib.RealFracSobolev.toLp_injective hU_toLp_zero
    have hfourier_zero : U.fourierLp = 0 := by rw [hU_zero, PaperLib.RealFracSobolev.fourierLp_zero]
    have hae_sum_zero : (fun η : R3 ↦ ∑ i : Fin (n + 1), (c i : ℂ) * ψ i η) =ᵐ[volume] 0 := by
      filter_upwards [hU_fourier, hfourier_zero ▸ (Lp.coeFn_zero ℂ 2 volume)] with η h1 h2
      exact h1.symm.trans h2
    have hcont_sum : Continuous (fun η : R3 ↦ ∑ i : Fin (n + 1), (c i : ℂ) * ψ i η) :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hψ_cont i.val)
    intro j
    have hev := ae_eq_zero_of_continuous_zero_ae hcont_sum hae_sum_zero (ξ j.val)
    have hterm : (c j : ℂ) * ψ j.val (ξ j.val) = 0 := by
      rw [← hev, Finset.sum_eq_single j]
      · intro i _ hij
        rw [hψ_off i.val j.val (fun h ↦ hij (Fin.ext h)), mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hψ_ne : ψ j.val (ξ j.val) ≠ 0 := by
      intro h0
      have hre : (ψ j.val (ξ j.val)).re = 0 := by rw [h0, Complex.zero_re]
      linarith [hψ_diag j.val]
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hψ_ne)
  have hcard := hv_ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end PositiveSubspaceInfiniteDim

/-! ### Construction of `FountainSplitting` and Weak Tail Nullity -/

section FountainSplittingConstruction

private lemma isClosed_negProj_range {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    IsClosed (LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) : Set (Hs s)) := by
  have heq : (LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) : Set (Hs s)) =
      {u : Hs s | posProj s V u = 0} := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact posProj_negProj hV w
    · intro hu
      refine ⟨u, ?_⟩
      have hsum := negProj_add_posProj hV u
      change negProj s V u + posProj s V u = u at hsum
      rwa [hu, add_zero] at hsum
  rw [heq]
  exact isClosed_eq (posProj s V).continuous continuous_const

private lemma isClosed_posProj_range {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V) :
    IsClosed (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s) : Set (Hs s)) := by
  have heq : (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s) : Set (Hs s)) =
      {u : Hs s | negProj s V u = 0} := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact negProj_posProj hV w
    · intro hu
      refine ⟨u, ?_⟩
      have hsum := negProj_add_posProj hV u
      change negProj s V u + posProj s V u = u at hsum
      rwa [hu, zero_add] at hsum
  rw [heq]
  exact isClosed_eq (negProj s V).continuous continuous_const

private lemma inner_negProj_posProj {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u v : Hs s) : ⟪negProj s V u, posProj s V v⟫_ℝ = 0 := by
  have hneg_sa : IsSelfAdjoint (negProj s V) := cfc_predicate _ (formOperator s V)
  have hadj : ⟪negProj s V u, posProj s V v⟫_ℝ =
      ⟪u, negProj s V (posProj s V v)⟫_ℝ := by
    simpa using (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hneg_sa) u (posProj s V v)
  rw [hadj, negProj_posProj hV, inner_zero_right]

private lemma countable_of_orthonormal_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {w : Set E}
    (hw : Orthonormal ℝ ((↑) : w → E)) : Countable w := by
  have hdisj : Pairwise fun x y : w ↦
      Disjoint (Metric.ball (x : E) (1 / 2)) (Metric.ball (y : E) (1 / 2)) := by
    intro x y hxy
    rw [Set.disjoint_iff]
    intro z ⟨hzx, hzy⟩
    have hdist : dist (x : E) (y : E) < 1 := by
      calc dist (x : E) (y : E) ≤ dist (x : E) z + dist z (y : E) := dist_triangle _ _ _
        _ = dist z (x : E) + dist z (y : E) := by rw [dist_comm (x : E) z]
        _ < 1 / 2 + 1 / 2 := add_lt_add hzx hzy
        _ = 1 := by norm_num
    have hnorm2 : ‖(x : E) - (y : E)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hw.1 x, hw.1 y, hw.2 hxy]
      norm_num
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg ((x : E) - (y : E))]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun x ↦ ⟨(x : E), Metric.mem_ball_self (by norm_num)⟩)

/-- Existence of a `FountainSplitting` on `Hs s` for `P = negProj s V`, `Q = posProj s V`,
together with a countable Hilbert basis `f : HilbertBasis ℕ ℝ Z` of `Z = range (posProj s V)`. -/
theorem exists_fountainSplitting {s : ℝ} (hs : 0 < s) {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) :
    ∃ (e : ℕ → Hs s) (f : HilbertBasis ℕ ℝ (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))),
      FountainSplitting (negProj s V) (posProj s V) e
        (LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s))
        (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) f := by
  have hsc : SecondCountableTopology (Hs s) := secondCountableTopology_Hs s
  let Y : Submodule ℝ (Hs s) := LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s)
  let Z : Submodule ℝ (Hs s) := LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)
  have _ : SecondCountableTopology Y := inferInstance
  have _ : SecondCountableTopology Z := inferInstance
  have _ : CompleteSpace Y := (isClosed_negProj_range hV).completeSpace_coe
  have _ : CompleteSpace Z := (isClosed_posProj_range hV).completeSpace_coe
  obtain ⟨wY, bY, hbY_coe⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Y)
  have hbY_orth : Orthonormal ℝ ((↑) : wY → Y) := by
    rw [← hbY_coe]
    exact bY.orthonormal
  have _ : Countable wY := countable_of_orthonormal_subtype hbY_orth
  let _ : Encodable wY := Encodable.ofCountable wY
  let e : ℕ → Hs s := fun j ↦ match Encodable.decode₂ wY j with
    | some x => ((x : Y) : Hs s)
    | none => 0
  obtain ⟨wZ, bZ, hbZ_coe⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Z)
  have hbZ_orth : Orthonormal ℝ ((↑) : wZ → Z) := by
    rw [← hbZ_coe]
    exact bZ.orthonormal
  have _ : Countable wZ := countable_of_orthonormal_subtype hbZ_orth
  have _ : Infinite wZ := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (⇑bZ))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hclosed : IsClosed (Submodule.span ℝ (Set.range (⇑bZ)) : Set Z) :=
      Submodule.isClosed_of_finiteDimensional _
    have htop : Submodule.span ℝ (Set.range (⇑bZ)) = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq, bZ.dense_span]
    have hfin_Z : FiniteDimensional ℝ Z := by
      have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ Z) := htop ▸ hfin_span
      exact (LinearEquiv.ofTop (⊤ : Submodule ℝ Z) rfl).finiteDimensional
    exact infiniteDimensional_posProj_range hs hV hfin_Z
  let _ : Encodable wZ := Encodable.ofCountable wZ
  let _ : Denumerable wZ := Denumerable.ofEncodableOfInfinite wZ
  let eqvZ : ℕ ≃ wZ := (Denumerable.eqv wZ).symm
  let vZ : ℕ → Z := fun n ↦ bZ (eqvZ n)
  have hvZ_orth : Orthonormal ℝ vZ := bZ.orthonormal.comp eqvZ eqvZ.injective
  have hvZ_dense : ⊤ ≤ (Submodule.span ℝ (Set.range vZ)).topologicalClosure := by
    have hrange : Set.range vZ = Set.range (⇑bZ) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨n, rfl⟩
        exact ⟨eqvZ n, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨eqvZ.symm w, by simp [vZ]⟩
    rw [hrange, bZ.dense_span]
  let f : HilbertBasis ℕ ℝ Z := HilbertBasis.mk hvZ_orth hvZ_dense
  refine ⟨e, f, ?_⟩
  refine
    { range_P := rfl
      range_Q := rfl
      proj_add := negProj_add_posProj hV
      proj_P_idem := negProj_negProj hV
      proj_Q_idem := posProj_posProj hV
      proj_P_Q := negProj_posProj hV
      proj_Q_P := posProj_negProj hV
      inner_P_Q := inner_negProj_posProj hV
      e_mem := fun j ↦ by
        dsimp only [e]
        cases Encodable.decode₂ wY j with
        | none => exact Y.zero_mem
        | some x => exact (x : Y).2
      norm_e_le_one := fun j ↦ by
        dsimp only [e]
        cases hdec : Encodable.decode₂ wY j with
        | none => norm_num
        | some x =>
          have hn : ‖((x : Y) : Hs s)‖ = ‖bY x‖ := by rw [hbY_coe]; rfl
          rw [hn, bY.orthonormal.1 x]
      inner_e_orth := fun i j hij ↦ by
        dsimp only [e]
        cases hi : Encodable.decode₂ wY i with
        | none => simp
        | some x =>
          cases hj : Encodable.decode₂ wY j with
          | none => simp
          | some y =>
            have hxy : x ≠ y := by
              intro h
              subst h
              exact hij ((Encodable.decode₂_eq_some.mp hi).symm.trans
                (Encodable.decode₂_eq_some.mp hj))
            change ⟪(x : Y), (y : Y)⟫_ℝ = 0
            rw [← hbY_coe]
            exact bY.orthonormal.2 hxy
      e_complete := fun y hy horth ↦ by
        let y' : Y := ⟨y, hy⟩
        have hrepr : ∀ x : wY, bY.repr y' x = 0 := fun x ↦ by
          rw [bY.repr_apply_apply, real_inner_comm]
          have hdec : Encodable.decode₂ wY (Encodable.encode x) = some x :=
            Encodable.decode₂_encode x
          have h0 := horth (Encodable.encode x)
          dsimp only [e] at h0
          rw [hdec] at h0
          change ⟪y', bY x⟫_ℝ = 0
          rwa [hbY_coe]
        have hsum : HasSum (fun _ : wY ↦ (0 : Y)) y' := by
          have hs := bY.hasSum_repr y'
          simpa only [hrepr, zero_smul] using hs
        have hy'_zero : y' = 0 := hsum.unique hasSum_zero
        exact congrArg Subtype.val hy'_zero }

/-- Every norm-bounded sequence `z k ∈ fountainZ f k` converges weakly to `0` in `Hs s`. -/
theorem tendsto_toWeakSpace_zero_of_mem_fountainZ {s : ℝ} {V : R3 → ℝ}
    (hV : HasSpectralGapPotential s V)
    {f : HilbertBasis ℕ ℝ (LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))}
    {z : ℕ → Hs s} (hz_mem : ∀ k : ℕ, z k ∈ fountainZ f k)
    (hz_bd : ∃ M : ℝ, ∀ k : ℕ, ‖z k‖ ≤ M) :
    Tendsto (fun k : ℕ ↦ toWeakSpace ℝ (Hs s) (z k)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hz_bd
  have hM_nn : 0 ≤ M := (norm_nonneg (z 0)).trans (hM 0)
  rw [show (0 : WeakSpace ℝ (Hs s)) = toWeakSpace ℝ (Hs s) 0 from (map_zero _).symm,
    tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro L
  rw [map_zero]
  let w₀ : Hs s := (InnerProductSpace.toDual ℝ (Hs s)).symm L
  let Z : Submodule ℝ (Hs s) := LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)
  let wZ : Z := ⟨posProj s V w₀, LinearMap.mem_range_self _ w₀⟩
  have hLw : ∀ k : ℕ, L (z k) = ⟪wZ, (⟨z k, (hz_mem k).2⟩ : Z)⟫_ℝ := fun k ↦ by
    have hself : L (z k) = ⟪w₀, z k⟫_ℝ := by
      dsimp only [w₀]
      exact InnerProductSpace.toDual_symm_apply.symm
    have hQz : posProj s V (z k) = z k := by
      rcases (hz_mem k).2 with ⟨u, hu⟩
      rw [← hu]
      exact posProj_posProj hV u
    have hpos_sa : IsSelfAdjoint (posProj s V) := cfc_predicate _ (formOperator s V)
    have hadj : ⟪w₀, posProj s V (z k)⟫_ℝ = ⟪posProj s V w₀, z k⟫_ℝ := by
      simpa using ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hpos_sa) w₀ (z k)).symm
    rw [hself]
    conv_lhs => rw [← hQz]
    rw [hadj]
    rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (f.hasSum_repr wZ) (ε / (M + 1)) (by positivity)
  have hw_diff : ‖wZ - ∑ i ∈ s₀, f.repr wZ i • f i‖ < ε / (M + 1) := by
    have hdist := hs₀ s₀ le_rfl
    rwa [dist_comm, dist_eq_norm] at hdist
  let N : ℕ := s₀.sup (· + 1)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, hLw k]
  let z' : Z := ⟨z k, (hz_mem k).2⟩
  have horth_sum : ⟪∑ i ∈ s₀, f.repr wZ i • f i, z'⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [real_inner_smul_left]
    have hik : i < k := lt_of_lt_of_le (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) hi)) hk
    have hmem_fin : ((f i : Z) : Hs s) ∈ fountainFinZ f k := by
      rw [fountainFinZ_def]
      exact Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩
    have hi0 : ⟪f i, z'⟫_ℝ = 0 := by
      change ⟪((f i : Z) : Hs s), z k⟫_ℝ = 0
      exact Submodule.inner_right_of_mem_orthogonal hmem_fin (hz_mem k).1
    rw [hi0, mul_zero]
  have heq_sub : ⟪wZ, z'⟫_ℝ = ⟪wZ - ∑ i ∈ s₀, f.repr wZ i • f i, z'⟫_ℝ := by
    rw [inner_sub_left, horth_sum, sub_zero]
  rw [heq_sub]
  calc |⟪wZ - ∑ i ∈ s₀, f.repr wZ i • f i, z'⟫_ℝ|
      ≤ ‖wZ - ∑ i ∈ s₀, f.repr wZ i • f i‖ * ‖z'‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖wZ - ∑ i ∈ s₀, f.repr wZ i • f i‖ * M :=
        mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
    _ ≤ (ε / (M + 1)) * M :=
        mul_le_mul_of_nonneg_right hw_diff.le hM_nn
    _ < (ε / (M + 1)) * (M + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one M) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by linarith)

end FountainSplittingConstruction

end Papers.arxiv_2402_12006
