module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs
public import Papers.arxiv_2410_02951.SpectralVecMixing

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2410_02951.LMixingIntegral

/-!
# $L$-Mixing Properties of Spectral Data Matrices

Proves that Frobenius outer-product spectral matrices (`spectralMatrix`) preserve discrete-time
$L$-mixing under the shifted past/future filtrations `i ↦ ℱ (i * K + (M - 1))` and
`i ↦ ℱplus (i * K + (M - 1))`, together with moment, repaired Welch, tightened tail-overlap,
Bartlett (`K = M`), and overlapping Welch (`1 ≤ K ≤ M`) mixing-sum bounds under standard Lean
axioms. The vector-level `spectralVec` results live in
`Papers.arxiv_2410_02951.SpectralVecMixing` and are re-exported via `public import`.

## Main declarations

- `Papers.arxiv_2410_02951.prop_mixingMatrices_isDiscLMixing`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_momentBound`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_mixingSum_of_vec`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_mixingSum_repaired`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_mixingSum_tail`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_bartlett`,
  `Papers.arxiv_2410_02951.prop_mixingMatrices_welch_overlap`:
  $L$-mixing property, $M_q$ bound, repaired/tail Welch bounds, Bartlett specialization, and the
  literal overlapping Welch (`1 ≤ K ≤ M`) bound for
  `matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)`.

## Source correspondence

Corresponds to Section 4.3 of
`main.tex` (`arXiv:2410.02951v2`).

## Source notes

In `arXiv:2410.02951v2`, literal `\label{prop:mixingMatrices}` holds for all overlapping Welch
regimes `1 ≤ K ≤ M` (`prop_mixingMatrices_welch_overlap`, including the Bartlett specialization
`K = M` in `prop_mixingMatrices_bartlett`) and fails only when `K > M` (where `M / K < 1`
underestimates the `ℓ = 0` term).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_02951

/-! ### Section 2: $L$-mixing of `spectralMatrix` -/

section SpectralMatrixMixing

open scoped Matrix.Norms.Frobenius

private noncomputable def outerBilinLM (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℂ (Fin n × Fin n) where
  toFun u :=
    { toFun := fun v ↦ matrixFrobeniusEquiv n (outerProd u v)
      map_add' := fun v₁ v₂ ↦ by
        ext ⟨i, j⟩
        simp [outerProd_apply, mul_add]
      map_smul' := fun c v ↦ by
        ext ⟨i, j⟩
        simp [outerProd_apply, Complex.real_smul]
        ring }
  map_add' u₁ u₂ := by
    ext v ⟨i, j⟩
    simp [outerProd_apply, add_mul]
  map_smul' c u := by
    ext v ⟨i, j⟩
    simp [outerProd_apply, Complex.real_smul]
    ring

private noncomputable def outerBilin (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ]
      EuclideanSpace ℂ (Fin n × Fin n) :=
  (outerBilinLM n).mkContinuous₂ 1 fun u v ↦ by
    change ‖matrixFrobeniusEquiv n (outerProd u v)‖ ≤ 1 * ‖u‖ * ‖v‖
    rw [(matrixFrobeniusEquiv n).norm_map, norm_outerProd_frobenius, one_mul]

private lemma outerBilin_apply (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    outerBilin n u v = matrixFrobeniusEquiv n (outerProd u v) := by
  rfl

private lemma norm_outerBilin (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    ‖outerBilin n u v‖ = ‖u‖ * ‖v‖ := by
  rw [outerBilin_apply, (matrixFrobeniusEquiv n).norm_map, norm_outerProd_frobenius]

private lemma eLpNorm_outerBilin_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {f : Ω → EuclideanSpace ℂ (Fin n)} (hf : AEStronglyMeasurable f μ)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ outerBilin n (f ω) (f ω)) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal (2 * q)) μ ^ 2 := by
  have h2q : 0 < 2 * q := by linarith
  have hsm : AEStronglyMeasurable (fun ω ↦ outerBilin n (f ω) (f ω)) μ :=
    (outerBilin n).continuous₂.comp_aestronglyMeasurable (hf.prodMk hf)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hsm,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr h2q).ne' ENNReal.ofReal_ne_top hf,
    eLpNorm', eLpNorm', ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal h2q.le,
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (1 / (2 * q)) * (2 : ℕ) = 1 / q by push_cast; field_simp [hq.ne']]
  congr 1
  refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hen : ‖outerBilin n (f ω) (f ω)‖ₑ = ‖f ω‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, norm_outerBilin, ← sq, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  dsimp only
  rw [hen, ← ENNReal.rpow_mul, mul_comm (2 : ℝ) q]

private lemma matrixFrobeniusEquiv_spectralMatrix_eq {Ω : Type*} {n : ℕ}
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (w : Fin M → ℂ) (i : ℕ) :
    (fun ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) =
      fun ω ↦ outerBilin n (spectralVec y M K w i ω) (spectralVec y M K w i ω) := by
  ext ω p
  rw [outerBilin_apply, matrixFrobeniusEquiv_apply, spectralMatrix_def, outerProd_apply,
    matrixFrobeniusEquiv_apply, outerProd_apply]

private lemma discMixingCoeff_matrix_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℕ) :
    let 𝒢plus : ℕ → MeasurableSpace Ω := fun i ↦ ℱplus (i * K + (M - 1))
    let ŷ := spectralVec y M K w
    let Z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    discMixingCoeff μ 𝒢plus Z q ℓ ≤
      6 * discMomentBound μ ŷ (2 * q) * discMixingCoeff μ 𝒢plus ŷ (2 * q) ℓ := by
  intro 𝒢plus ŷ Z
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have h2q1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * q) := ENNReal.one_le_ofReal.mpr (by linarith)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h_holder : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
      (ENNReal.ofReal q) := by
    have hr : Real.HolderTriple (2 * q) (2 * q) q :=
      ⟨by field_simp [hq_pos.ne']; ring, by linarith, by linarith⟩
    exact hr.ennrealOfReal
  have hM_fin : discMomentBoundENN μ ŷ (2 * q) ≠ ⊤ :=
    (isDiscMBounded_iff.mp hŷ_mix.mBounded (2 * q) (by linarith)).ne
  have hg_fin : discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ ≠ ⊤ :=
    discMixingCoeffENN_ne_top hŷ_mix (by linarith) ℓ
  have h_enn : discMixingCoeffENN μ 𝒢plus Z q ℓ ≤
      6 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ := by
    rw [discMixingCoeffENN_def]
    refine iSup_le fun i ↦ ?_
    have hm_le : 𝒢plus (i.1 - ℓ) ≤ mΩ := hŷ_mix.pastFuture.le_future (i.1 - ℓ)
    let X : Ω → EuclideanSpace ℂ (Fin n) := ŷ i.1
    let C : Ω → EuclideanSpace ℂ (Fin n) := μ[X | 𝒢plus (i.1 - ℓ)]
    let Δ : Ω → EuclideanSpace ℂ (Fin n) := fun ω ↦ X ω - C ω
    have hX_mem2q : MemLp X (ENNReal.ofReal (2 * q)) μ := by
      rw [memLp_iff]
      refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hŷ_mix.mBounded (2 * q) (by linarith))
      rw [discMomentBoundENN_def]
      exact le_iSup (fun r : ℕ ↦ eLpNorm (ŷ r) (ENNReal.ofReal (2 * q)) μ) i.1
    have hC_mem2q : MemLp C (ENNReal.ofReal (2 * q)) μ := MemLp.condExp h2q1 hX_mem2q
    have hΔ_mem2q : MemLp Δ (ENNReal.ofReal (2 * q)) μ := hX_mem2q.sub hC_mem2q
    have hX_int : Integrable X μ := memLp_one_iff_integrable.mp (hX_mem2q.mono_exponent h2q1)
    have hΔ_int : Integrable Δ μ := memLp_one_iff_integrable.mp (hΔ_mem2q.mono_exponent h2q1)
    have hC_int : Integrable C μ := integrable_condExp
    have hbilin_mem : ∀ u v : Ω → EuclideanSpace ℂ (Fin n),
        MemLp u (ENNReal.ofReal (2 * q)) μ → MemLp v (ENNReal.ofReal (2 * q)) μ →
        eLpNorm (fun ω ↦ outerBilin n (u ω) (v ω)) (ENNReal.ofReal q) μ ≤
          eLpNorm u (ENNReal.ofReal (2 * q)) μ * eLpNorm v (ENNReal.ofReal (2 * q)) μ ∧
        Integrable (fun ω ↦ outerBilin n (u ω) (v ω)) μ := fun u v hu hv ↦ by
      have hel : eLpNorm (fun ω ↦ outerBilin n (u ω) (v ω)) (ENNReal.ofReal q) μ ≤
          eLpNorm u (ENNReal.ofReal (2 * q)) μ * eLpNorm v (ENNReal.ofReal (2 * q)) μ :=
        (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y ↦ outerBilin n x y)
          (1 : ℝ≥0) (outerBilin n).continuous₂ hu.aestronglyMeasurable hv.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            simp [norm_outerBilin]) (hpqr := h_holder)).trans_eq (by simp)
      have hint : Integrable (fun ω ↦ outerBilin n (u ω) (v ω)) μ := by
        refine memLp_one_iff_integrable.mp (MemLp.mono_exponent (p := 1) ?_ hq1)
        exact (memLp_iff).mpr
          (hel.trans_lt (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top))
      exact ⟨hel, hint⟩
    have hΔΔ := hbilin_mem Δ Δ hΔ_mem2q hΔ_mem2q
    have hΔC := hbilin_mem Δ C hΔ_mem2q hC_mem2q
    have hCΔ := hbilin_mem C Δ hC_mem2q hΔ_mem2q
    have hCC := hbilin_mem C C hC_mem2q hC_mem2q
    let f₁ : Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun ω ↦ outerBilin n (Δ ω) (Δ ω)
    let f₂ : Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun ω ↦ outerBilin n (Δ ω) (C ω)
    let f₃ : Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun ω ↦ outerBilin n (C ω) (Δ ω)
    let f₄ : Ω → EuclideanSpace ℂ (Fin n × Fin n) := fun ω ↦ outerBilin n (C ω) (C ω)
    have hZ_eq : Z i.1 = fun ω ↦ outerBilin n (X ω) (X ω) :=
      matrixFrobeniusEquiv_spectralMatrix_eq y M K w i.1
    have hdecomp : Z i.1 = f₁ + f₂ + f₃ + f₄ := by
      ext ω p
      have hZω := congrFun hZ_eq ω
      have hX_split : X ω = Δ ω + C ω := (sub_add_cancel (X ω) (C ω)).symm
      have hfirst : outerBilin n (Δ ω + C ω) = outerBilin n (Δ ω) + outerBilin n (C ω) :=
        map_add (outerBilin n) (Δ ω) (C ω)
      rw [hZω, hX_split, hfirst, add_apply, map_add, map_add]
      simp only [WithLp.ofLp_add, Pi.add_apply, f₁, f₂, f₃, f₄]
      ring
    have hce_Δ : μ[Δ | 𝒢plus (i.1 - ℓ)] =ᵐ[μ] 0 := by
      have hΔ_eq : Δ = X - C := rfl
      rw [hΔ_eq]
      filter_upwards [condExp_sub hX_int hC_int (𝒢plus (i.1 - ℓ)),
        condExp_condExp_of_le (le_refl (𝒢plus (i.1 - ℓ))) hm_le (f := X)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, sub_self, Pi.zero_apply]
    have hce_ΔC : μ[f₂ | 𝒢plus (i.1 - ℓ)] =ᵐ[μ] 0 := by
      refine (condExp_bilin_of_stronglyMeasurable_right (outerBilin n)
        stronglyMeasurable_condExp hΔC.2 hΔ_int).trans ?_
      filter_upwards [hce_Δ] with ω hω
      rw [hω, Pi.zero_apply, map_zero, zero_apply, Pi.zero_apply]
    have hce_CΔ : μ[f₃ | 𝒢plus (i.1 - ℓ)] =ᵐ[μ] 0 := by
      refine (condExp_bilin_of_stronglyMeasurable_left (outerBilin n)
        stronglyMeasurable_condExp hCΔ.2 hΔ_int).trans ?_
      filter_upwards [hce_Δ] with ω hω
      rw [hω, Pi.zero_apply, map_zero, Pi.zero_apply]
    have hce_CC : μ[f₄ | 𝒢plus (i.1 - ℓ)] = f₄ :=
      condExp_of_stronglyMeasurable hm_le
        ((outerBilin n).continuous₂.comp_stronglyMeasurable
          (stronglyMeasurable_condExp.prodMk stronglyMeasurable_condExp)) hCC.2
    have hce_Z : μ[Z i.1 | 𝒢plus (i.1 - ℓ)] =ᵐ[μ] μ[f₁ | 𝒢plus (i.1 - ℓ)] + f₄ := by
      rw [hdecomp]
      have h12 : Integrable (f₁ + f₂) μ := hΔΔ.2.add hΔC.2
      have h123 : Integrable (f₁ + f₂ + f₃) μ := h12.add hCΔ.2
      filter_upwards [condExp_add h123 hCC.2 (𝒢plus (i.1 - ℓ)),
        condExp_add h12 hCΔ.2 (𝒢plus (i.1 - ℓ)),
        condExp_add hΔΔ.2 hΔC.2 (𝒢plus (i.1 - ℓ)), hce_ΔC, hce_CΔ] with ω ha hb hc hdc hcd
      rw [ha, Pi.add_apply, hb, Pi.add_apply, hc, Pi.add_apply, hdc, hcd, Pi.zero_apply,
        add_zero, add_zero, hce_CC, Pi.add_apply]
    have hsub_ae : (fun ω ↦ Z i.1 ω - (μ[Z i.1 | 𝒢plus (i.1 - ℓ)]) ω) =ᵐ[μ]
        f₁ + -(μ[f₁ | 𝒢plus (i.1 - ℓ)]) + f₂ + f₃ := by
      filter_upwards [hce_Z] with ω hω
      have hd := congrFun hdecomp ω
      rw [hω, hd]
      simp only [Pi.add_apply, Pi.neg_apply]
      abel
    rw [eLpNorm_congr_ae hsub_ae]
    have hΔ_le_M : eLpNorm Δ (ENNReal.ofReal (2 * q)) μ ≤
        2 * discMomentBoundENN μ ŷ (2 * q) := by
      have hX_le : eLpNorm X (ENNReal.ofReal (2 * q)) μ ≤ discMomentBoundENN μ ŷ (2 * q) := by
        rw [discMomentBoundENN_def]
        exact le_iSup (fun r : ℕ ↦ eLpNorm (ŷ r) (ENNReal.ofReal (2 * q)) μ) i.1
      rw [show Δ = X + -C from rfl]
      refine (eLpNorm_add_le h2q1).trans ?_
      rw [eLpNorm_neg, two_mul (discMomentBoundENN μ ŷ (2 * q))]
      exact add_le_add hX_le ((eLpNorm_condExp_le_eLpNorm _ h2q1).trans hX_le)
    have hC_le_M : eLpNorm C (ENNReal.ofReal (2 * q)) μ ≤ discMomentBoundENN μ ŷ (2 * q) := by
      have hX_le : eLpNorm X (ENNReal.ofReal (2 * q)) μ ≤ discMomentBoundENN μ ŷ (2 * q) := by
        rw [discMomentBoundENN_def]
        exact le_iSup (fun r : ℕ ↦ eLpNorm (ŷ r) (ENNReal.ofReal (2 * q)) μ) i.1
      exact (eLpNorm_condExp_le_eLpNorm _ h2q1).trans hX_le
    have hΔ_le_g : eLpNorm Δ (ENNReal.ofReal (2 * q)) μ ≤
        discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ := by
      rw [discMixingCoeffENN_def]
      exact le_iSup (fun r : {r : ℕ // ℓ ≤ r} ↦
        eLpNorm (fun ω ↦ ŷ r.1 ω - (μ[ŷ r.1 | 𝒢plus (r.1 - ℓ)]) ω)
          (ENNReal.ofReal (2 * q)) μ) i
    have hΔΔ_le : eLpNorm f₁ (ENNReal.ofReal q) μ ≤
        2 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ :=
      hΔΔ.1.trans (mul_le_mul' hΔ_le_M hΔ_le_g)
    have hΔC_le : eLpNorm f₂ (ENNReal.ofReal q) μ ≤
        discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ := by
      rw [mul_comm (discMomentBoundENN μ ŷ (2 * q))]
      exact hΔC.1.trans (mul_le_mul' hΔ_le_g hC_le_M)
    have hCΔ_le : eLpNorm f₃ (ENNReal.ofReal q) μ ≤
        discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ :=
      hCΔ.1.trans (mul_le_mul' hC_le_M hΔ_le_g)
    have hce_ΔΔ_le : eLpNorm (-(μ[f₁ | 𝒢plus (i.1 - ℓ)])) (ENNReal.ofReal q) μ ≤
        2 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ := by
      rw [eLpNorm_neg]
      exact (eLpNorm_condExp_le_eLpNorm _ hq1).trans hΔΔ_le
    calc eLpNorm (f₁ + -(μ[f₁ | 𝒢plus (i.1 - ℓ)]) + f₂ + f₃) (ENNReal.ofReal q) μ
        ≤ eLpNorm (f₁ + -(μ[f₁ | 𝒢plus (i.1 - ℓ)]) + f₂) (ENNReal.ofReal q) μ +
            eLpNorm f₃ (ENNReal.ofReal q) μ :=
          eLpNorm_add_le hq1
      _ ≤ (eLpNorm (f₁ + -(μ[f₁ | 𝒢plus (i.1 - ℓ)])) (ENNReal.ofReal q) μ +
              eLpNorm f₂ (ENNReal.ofReal q) μ) +
            eLpNorm f₃ (ENNReal.ofReal q) μ :=
          add_le_add (eLpNorm_add_le hq1) le_rfl
      _ ≤ ((eLpNorm f₁ (ENNReal.ofReal q) μ +
              eLpNorm (-(μ[f₁ | 𝒢plus (i.1 - ℓ)])) (ENNReal.ofReal q) μ) +
              eLpNorm f₂ (ENNReal.ofReal q) μ) +
            eLpNorm f₃ (ENNReal.ofReal q) μ :=
          add_le_add (add_le_add (eLpNorm_add_le hq1) le_rfl) le_rfl
      _ ≤ ((2 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ +
              2 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ) +
              discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ) +
            discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ :=
          add_le_add (add_le_add (add_le_add hΔΔ_le hce_ΔΔ_le) hΔC_le) hCΔ_le
      _ = 6 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ := by ring
  rw [discMixingCoeff_def, discMomentBound_def, discMixingCoeff_def]
  have hfin_prod :
      6 * discMomentBoundENN μ ŷ (2 * q) * discMixingCoeffENN μ 𝒢plus ŷ (2 * q) ℓ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM_fin) hg_fin
  exact (ENNReal.toReal_mono hfin_prod h_enn).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; norm_num)

/-- Frobenius-embedded spectral matrix `Z_i = matrixFrobeniusEquiv n (spectralMatrix y M K w i)`
is discrete-time $L$-mixing with respect to `(ℱ (i * K + (M - 1)), ℱplus (i * K + (M - 1)))`. -/
theorem prop_mixingMatrices_isDiscLMixing {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) :
    IsDiscLMixing μ (fun i ↦ ℱ (i * K + (M - 1))) (fun i ↦ ℱplus (i * K + (M - 1)))
      (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) where
  pastFuture := isDiscPastFuture_spectral hy.pastFuture M K
  adapted i := by
    have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
    rw [matrixFrobeniusEquiv_spectralMatrix_eq]
    exact (outerBilin n).continuous₂.comp_stronglyMeasurable
      ((hŷ_mix.adapted i).prodMk (hŷ_mix.adapted i))
  mBounded := isDiscMBounded_iff.mpr fun q hq ↦ by
    have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
    have hM_fin := isDiscMBounded_iff.mp hŷ_mix.mBounded (2 * q) (by linarith)
    rw [discMomentBoundENN_def]
    refine (iSup_le fun i ↦ ?_).trans_lt (ENNReal.pow_lt_top hM_fin (n := 2))
    rw [matrixFrobeniusEquiv_spectralMatrix_eq, eLpNorm_outerBilin_self
      ((hŷ_mix.adapted i).mono (hŷ_mix.pastFuture.le_past i)).aestronglyMeasurable
      (zero_lt_one.trans_le hq)]
    refine pow_le_pow_left' ?_ 2
    rw [discMomentBoundENN_def]
    exact le_iSup (fun r : ℕ ↦ eLpNorm (spectralVec y M K w r) (ENNReal.ofReal (2 * q)) μ) i
  gammaSummable q hq := by
    have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
    exact Summable.of_nonneg_of_le (discMixingCoeff_nonneg _ _ _ q)
      (discMixingCoeff_matrix_le hy hzero hK hw hq)
      ((hŷ_mix.gammaSummable (2 * q) (by linarith)).mul_left _)

private lemma discMomentBound_matrix_le_sq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) q ≤
      discMomentBound μ (spectralVec y M K w) (2 * q) ^ 2 := by
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  have hM_fin := isDiscMBounded_iff.mp hŷ_mix.mBounded (2 * q) (by linarith)
  have h_enn : discMomentBoundENN μ
      (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) q ≤
      discMomentBoundENN μ (spectralVec y M K w) (2 * q) ^ 2 := by
    rw [discMomentBoundENN_def]
    refine iSup_le fun i ↦ ?_
    rw [matrixFrobeniusEquiv_spectralMatrix_eq, eLpNorm_outerBilin_self
      ((hŷ_mix.adapted i).mono (hŷ_mix.pastFuture.le_past i)).aestronglyMeasurable
      (zero_lt_one.trans_le hq)]
    refine pow_le_pow_left' ?_ 2
    rw [discMomentBoundENN_def]
    exact le_iSup (fun r : ℕ ↦ eLpNorm (spectralVec y M K w r) (ENNReal.ofReal (2 * q)) μ) i
  rw [discMomentBound_def, discMomentBound_def]
  exact (ENNReal.toReal_mono (ENNReal.pow_lt_top hM_fin (n := 2)).ne h_enn).trans_eq
    (ENNReal.toReal_pow _ 2)

/-- $M_q$ bound for `spectralMatrix`. -/
theorem prop_mixingMatrices_momentBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) q ≤
      8 * (2 * q - 1) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) := by
  have hŷ_bd := lem_transformMixing_momentBound hy hzero (K := K) hw (by linarith : 1 ≤ 2 * q)
  rw [max_eq_left (by linarith : 2 ≤ 2 * q)] at hŷ_bd
  have hrad_nn : 0 ≤ 2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
      discMixingSum μ ℱplus y (2 * q) :=
    mul_nonneg (mul_nonneg (by linarith) (discMomentBound_nonneg _ _ _))
      (discMixingSum_nonneg _ _ _ _)
  refine (discMomentBound_matrix_le_sq hy hzero hK hw hq).trans ?_
  refine (pow_le_pow_left₀ (discMomentBound_nonneg _ _ _) hŷ_bd 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hrad_nn]; ring

/-- Mixing-sum bound `Γ_{d,q}(Z) ≤ 6 M_{2q}(ŷ) Γ_{d,2q}(ŷ)` for `spectralMatrix`. -/
theorem prop_mixingMatrices_mixingSum_of_vec {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1)))
        (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) q ≤
      6 * discMomentBound μ (spectralVec y M K w) (2 * q) *
        discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) (2 * q) := by
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  rw [discMixingSum_def, discMixingSum_def, ← tsum_mul_left]
  exact (hZ_mix.gammaSummable q hq).tsum_le_tsum (discMixingCoeff_matrix_le hy hzero hK hw hq)
    ((hŷ_mix.gammaSummable (2 * q) (by linarith)).mul_left _)

/-- Homogeneity-repaired $\Gamma_{d,q}$ bound for `spectralMatrix`
in terms of `M_{2q}(y)` and `Γ_{d,2q}(y)`. -/
theorem prop_mixingMatrices_mixingSum_repaired {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1)))
        (fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)) q ≤
      12 * Real.sqrt (2 * (2 * q - 1) *
          discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) *
        (4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
            Real.sqrt (2 * (2 * q - 1) *
              discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) +
          ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y (2 * q)) := by
  have hM := lem_transformMixing_momentBound hy hzero (K := K) hw (by linarith : 1 ≤ 2 * q)
  have hG := lem_transformMixing_mixingSum_expanded hy hzero hK hw (by linarith : 1 ≤ 2 * q)
  rw [max_eq_left (by linarith : 2 ≤ 2 * q)] at hM hG
  refine (prop_mixingMatrices_mixingSum_of_vec hy hzero hK hw hq).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hG
    (discMixingSum_nonneg _ _ _ _) (by positivity)).trans_eq (by ring)

/-- Combined repaired statement of `\label{prop:mixingMatrices}` for any unit-norm spectral
window vector `w`. -/
theorem prop_mixingMatrices {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) :
    let Z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    IsDiscLMixing μ (fun i ↦ ℱ (i * K + (M - 1))) (fun i ↦ ℱplus (i * K + (M - 1))) Z ∧
      (∀ q : ℝ, 1 ≤ q → discMomentBound μ Z q ≤
        8 * (2 * q - 1) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) ∧
      (∀ q : ℝ, 1 ≤ q → discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) Z q ≤
        12 * Real.sqrt (2 * (2 * q - 1) *
            discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) *
          (4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
              Real.sqrt (2 * (2 * q - 1) *
                discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) +
            ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y (2 * q))) :=
  ⟨prop_mixingMatrices_isDiscLMixing hy hzero hK hw,
   fun _ hq ↦ prop_mixingMatrices_momentBound hy hzero hK hw hq,
   fun _ hq ↦ prop_mixingMatrices_mixingSum_repaired hy hzero hK hw hq⟩

/-- Tail-overlap mixing-sum bound for `spectralMatrix` splitting `ℓ = 0`, `1 ≤ ℓ ≤ L₀`, and
`ℓ ≥ L₀ + 1` via Cauchy–Schwarz and factor-2 lag monotonicity. -/
theorem prop_mixingMatrices_mixingSum_tail {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    let ŷ := spectralVec y M K w
    let Z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) Z q ≤
      2 * discMomentBound μ ŷ (2 * q) ^ 2 +
        2 * (L₀ : ℝ) * discMomentBound μ ŷ (2 * q) ^ 2 +
        12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) := by
  intro L₀ ŷ Z
  let 𝒢plus : ℕ → MeasurableSpace Ω := fun i ↦ ℱplus (i * K + (M - 1))
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  have hZ_mix := prop_mixingMatrices_isDiscLMixing hy hzero hK hw
  have hγZ_two : ∀ ℓ : ℕ, discMixingCoeff μ 𝒢plus Z q ℓ ≤ 2 * discMomentBound μ ŷ (2 * q) ^ 2 :=
    fun ℓ ↦ (discMixingCoeff_le_two_mul_momentBound 𝒢plus hZ_mix.mBounded hq ℓ).trans
      (mul_le_mul_of_nonneg_left (discMomentBound_matrix_le_sq hy hzero hK hw hq) zero_le_two)
  have hhead : ∑ ℓ ∈ Finset.range (L₀ + 1), discMixingCoeff μ 𝒢plus Z q ℓ ≤
      2 * discMomentBound μ ŷ (2 * q) ^ 2 + 2 * (L₀ : ℝ) * discMomentBound μ ŷ (2 * q) ^ 2 := by
    rw [Finset.sum_range_succ', add_comm]
    refine add_le_add (hγZ_two 0) ?_
    calc ∑ ℓ ∈ Finset.range L₀, discMixingCoeff μ 𝒢plus Z q (ℓ + 1)
        ≤ ∑ _ℓ ∈ Finset.range L₀, 2 * discMomentBound μ ŷ (2 * q) ^ 2 :=
          Finset.sum_le_sum fun ℓ _ ↦ hγZ_two (ℓ + 1)
      _ = 2 * (L₀ : ℝ) * discMomentBound μ ŷ (2 * q) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have htail : ∑' m : ℕ, discMixingCoeff μ 𝒢plus Z q (m + (L₀ + 1)) ≤
      12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) := by
    have hZ_tsum := (summable_nat_add_iff (L₀ + 1)).mpr (hZ_mix.gammaSummable q hq)
    have hŷ_tsum := (summable_nat_add_iff (L₀ + 1)).mpr (hŷ_mix.gammaSummable (2 * q) (by linarith))
    have hcs_M := lem_transformMixing_momentBound_cs hy (K := K) hw (by linarith : 1 ≤ 2 * q)
    have hcs_G := spectralVec_tail_cs_le hy hzero hK hw (by linarith : 1 ≤ 2 * q)
    calc ∑' m : ℕ, discMixingCoeff μ 𝒢plus Z q (m + (L₀ + 1))
        ≤ 6 * discMomentBound μ ŷ (2 * q) *
            ∑' m : ℕ, discMixingCoeff μ 𝒢plus ŷ (2 * q) (m + (L₀ + 1)) := by
          rw [← tsum_mul_left]
          exact hZ_tsum.tsum_le_tsum (fun m ↦ discMixingCoeff_matrix_le hy hzero hK hw hq _)
            (hŷ_tsum.mul_left _)
      _ ≤ 6 * (Real.sqrt M * discMomentBound μ y (2 * q)) *
            ((2 * Real.sqrt M / K) * discMixingSum μ ℱplus y (2 * q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcs_M (by norm_num)) hcs_G
            (tsum_nonneg fun _ ↦ discMixingCoeff_nonneg _ _ _ _ _)
            (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _)
              (discMomentBound_nonneg _ _ _)))
      _ = 12 * (Real.sqrt M ^ 2 / K) * discMomentBound μ y (2 * q) *
            discMixingSum μ ℱplus y (2 * q) := by ring
      _ = 12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [discMixingSum_def, ← (hZ_mix.gammaSummable q hq).sum_add_tsum_nat_add (L₀ + 1)]
  exact add_le_add hhead htail

/-- Bartlett specialization (`K = M ≥ 1`) of `\label{prop:mixingMatrices}`, matching the literal
`arXiv:2410.02951v2` bound with `contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)`. -/
theorem prop_mixingMatrices_bartlett {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M : ℕ} (hM : 1 ≤ M) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let Z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M M w i ω)
    discMixingSum μ (fun i ↦ ℱplus (i * M + (M - 1))) Z q ≤
      12 * Real.sqrt (2 * (2 * q - 1) *
          discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) *
        (4 * ((M : ℝ) / M) *
            Real.sqrt (2 * (2 * q - 1) *
              discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) +
          contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)) := by
  intro Z
  let S := Real.sqrt (2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
    discMixingSum μ ℱplus y (2 * q))
  have hMbd := lem_transformMixing_momentBound hy hzero (K := M) hw (by linarith : 1 ≤ 2 * q)
  rw [max_eq_left (by linarith : 2 ≤ 2 * q)] at hMbd
  have hG : discMixingSum μ (fun i ↦ ℱplus (i * M + (M - 1))) (spectralVec y M M w) (2 * q) ≤
      4 * ((M : ℝ) / M) * S + contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q) := by
    refine (lem_transformMixing_bartlett hy hzero hM hw (by linarith : 1 ≤ 2 * q)).trans ?_
    refine add_le_add ?_ le_rfl
    exact (mul_le_mul_of_nonneg_left hMbd (by positivity)).trans_eq (by dsimp only [S]; ring)
  refine (prop_mixingMatrices_mixingSum_of_vec hy hzero hM hw hq).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hMbd (by norm_num)) hG
    (discMixingSum_nonneg _ _ _ _) (by positivity)).trans_eq (by ring)

/-- Overlapping Welch (`1 ≤ K ≤ M`) literal bound of `\label{prop:mixingMatrices}` in
`arXiv:2410.02951v2` with `contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)`. -/
theorem prop_mixingMatrices_welch_overlap {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let Z := fun i ω ↦ matrixFrobeniusEquiv n (spectralMatrix y M K w i ω)
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) Z q ≤
      12 * Real.sqrt (2 * (2 * q - 1) *
          discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) *
        (4 * ((M : ℝ) / K) *
            Real.sqrt (2 * (2 * q - 1) *
              discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) +
          contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)) := by
  intro Z
  let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
  let ŷ := spectralVec y M K w
  let A : ℝ := 2 * (2 * q - 1) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hMK_ge : (1 : ℝ) ≤ (M : ℝ) / K := (one_le_div hKpos).mpr (by exact_mod_cast hKM)
  have hMK_nn : (0 : ℝ) ≤ (M : ℝ) / K := zero_le_one.trans hMK_ge
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hK.trans hKM
  have hMsub_nn : 0 ≤ ((M : ℝ) - 1) / K := div_nonneg (by linarith) hKpos.le
  have hL₀_lt : (L₀ : ℝ) < ((M : ℝ) - 1) / K + 1 := Nat.ceil_lt_add_one hMsub_nn
  have hsub_le : ((M : ℝ) - 1) / K ≤ (M : ℝ) / K :=
    div_le_div_of_nonneg_right (by linarith) hKpos.le
  have h1L₀ : 1 + (L₀ : ℝ) ≤ 3 * ((M : ℝ) / K) := by linarith
  have hMy_nn : 0 ≤ discMomentBound μ y (2 * q) := discMomentBound_nonneg _ _ _
  have hGy_nn : 0 ≤ discMixingSum μ ℱplus y (2 * q) := discMixingSum_nonneg _ _ _ _
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (by linarith) hMy_nn) hGy_nn
  have hŷ_bd := lem_transformMixing_momentBound hy hzero (K := K) hw (by linarith : 1 ≤ 2 * q)
  rw [max_eq_left (by linarith : 2 ≤ 2 * q)] at hŷ_bd
  have hŷ_sq : discMomentBound μ ŷ (2 * q) ^ 2 ≤ 4 * A := by
    refine (pow_le_pow_left₀ (discMomentBound_nonneg _ _ _) hŷ_bd 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hA_nn]; ring
  have htail_bd : 12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) *
      discMixingSum μ ℱplus y (2 * q) ≤ 6 * ((M : ℝ) / K) * A := by
    have hq_ge : (1 : ℝ) ≤ 2 * q - 1 := by linarith
    have hprod_nn : 0 ≤ 12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q) := by positivity
    calc 12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)
        = (12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) *
            discMixingSum μ ℱplus y (2 * q)) * 1 := (mul_one _).symm
      _ ≤ (12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) *
            discMixingSum μ ℱplus y (2 * q)) * (2 * q - 1) :=
          mul_le_mul_of_nonneg_left hq_ge hprod_nn
      _ = 6 * ((M : ℝ) / K) * A := by dsimp only [A]; ring
  have hcont_nn : 0 ≤ contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q) :=
    hGy_nn.trans (discMixingSum_le_contMixingSum_floorEmbed hy (by linarith : 1 ≤ 2 * q))
  have hmain := prop_mixingMatrices_mixingSum_tail hy hzero hK hw hq
  calc discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) Z q
      ≤ 2 * discMomentBound μ ŷ (2 * q) ^ 2 + 2 * (L₀ : ℝ) * discMomentBound μ ŷ (2 * q) ^ 2 +
          12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) :=
        hmain
    _ = 2 * (1 + (L₀ : ℝ)) * discMomentBound μ ŷ (2 * q) ^ 2 +
          12 * ((M : ℝ) / K) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q) := by
        ring
    _ ≤ 2 * (3 * ((M : ℝ) / K)) * (4 * A) + 6 * ((M : ℝ) / K) * A :=
        add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left h1L₀ zero_le_two) hŷ_sq
            (sq_nonneg _) (by positivity))
          htail_bd
    _ = 30 * ((M : ℝ) / K) * A := by ring
    _ ≤ 48 * ((M : ℝ) / K) * A := by
        have hMKA : 0 ≤ ((M : ℝ) / K) * A := mul_nonneg hMK_nn hA_nn
        linarith
    _ = 12 * Real.sqrt A * (4 * ((M : ℝ) / K) * Real.sqrt A) := by
        have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_nn
        calc 48 * ((M : ℝ) / K) * A
            = 48 * ((M : ℝ) / K) * (Real.sqrt A * Real.sqrt A) := by rw [hsq]
          _ = 12 * Real.sqrt A * (4 * ((M : ℝ) / K) * Real.sqrt A) := by ring
    _ ≤ 12 * Real.sqrt A *
          (4 * ((M : ℝ) / K) * Real.sqrt A +
            contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcont_nn) (by positivity)

end SpectralMatrixMixing

end Papers.arxiv_2410_02951
