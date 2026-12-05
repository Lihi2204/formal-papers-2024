module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "The Graph
   Fractional Fourier Transform in Hilbert Space", arXiv:2403.10527 (v1),
   https://arxiv.org/abs/2403.10527. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2403_10527.Defs

import Mathlib.Algebra.Field.GeomSum
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert Space Graph Fractional Fourier Transform: Algebraic Properties, Examples & Appendices

Formalization of Section III.2 (Properties 1–9, Remark L413, Remark L466 on cyclic graph DFT/DFRFT,
Proposition 1 `\label{pro1}`, Corollary 1), Section III.3 (Examples 1–4 `\label{sec3.1}`), and
Appendices A & B of Yu Zhang and
Bing-Zhao Li, *"The Graph Fractional Fourier Transform in Hilbert Space"* (`arXiv:2403.10527v1`).
Appendix A establishes the principal-branch identities `principalLog_eq`, `principalCpow_eq_exp`,
`principalLog_neg_real`, and `diagMatrixPow`, while Appendix B establishes the spectral expansions
`hasSum_spectral_expansion` and `hasSum_dfrftOp_spectral_expansion`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_10527

open Complex InnerProductSpace MeasureTheory
open scoped InnerProductSpace Kronecker Matrix TensorProduct

section Property1Nestability

variable {H ιH V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V]

omit [Fintype V] in
/-- Parseval identity for the partial Hilbert-space DFRFT slice `H_f^α(·)(v)` at vertex `v`
(`bare_jrnl_new_sample4.tex`, Property 1). -/
theorem tsum_norm_sq_partialDFRFTVec_coord (e ψ : HilbertBasis ιH ℂ H) (α : ℝ)
    (f : SignalSpace H V) (v : V) :
    ∑' i : ιH, ‖partialDFRFTVec e ψ α f i v‖ ^ 2 = ‖f v‖ ^ 2 := by
  simpa only [partialDFRFTVec_apply] using (psiRot e ψ α).tsum_norm_sq_inner (f v)

/-- Total `ℓ²` energy conservation of the partial Hilbert-space DFRFT slice `H_f^α`
(`bare_jrnl_new_sample4.tex`, Property 1). -/
theorem sum_norm_sq_partialDFRFTVec (e ψ : HilbertBasis ιH ℂ H) (α : ℝ)
    (f : SignalSpace H V) :
    ∑ v : V, ∑' i : ιH, ‖partialDFRFTVec e ψ α f i v‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [tsum_norm_sq_partialDFRFTVec_coord]
  rw [PiLp.norm_sq_eq_of_L2]

/-- Pointwise evaluation of `partialGFRFTOp` equals the partial GFRFT slice `partialGFRFTVec`. -/
@[simp, grind =]
theorem partialGFRFTOp_apply [DecidableEq V] (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (β : ℝ) (f : SignalSpace H V) (j : V) :
    partialGFRFTOp φ β f j = partialGFRFTVec φ β f j := by
  apply ext_inner_left ℂ
  intro w
  rw [partialGFRFTOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪w, (signalToTensorEquiv H V).symm
    (HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β)
      (signalToTensorEquiv H V f)) j⟫_ℂ = ⟪w, partialGFRFTVec φ β f j⟫_ℂ
  rw [inner_basis_signalToTensorEquiv_symm, ← ContinuousLinearMap.adjoint_inner_left,
    HilbertTensorProduct.adjoint_map, HilbertTensorProduct.map_tmulH,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, adjoint_gfrftOp,
    ← phiRot_apply, signalToTensorEquiv_apply, inner_sum]
  simp_rw [inner_tmulH]
  rw [partialGFRFTVec_def, inner_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [inner_smul_right, PiLp.inner_apply, Finset.sum_eq_single v]
  · simp [EuclideanSpace.basisFun_apply, RCLike.inner_apply, mul_comm]
  · intro u _ hu; simp [EuclideanSpace.basisFun_apply, hu]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Total `L²` energy conservation of the partial graph GFRFT slice `G_f^β`
(`bare_jrnl_new_sample4.tex`, Property 1). -/
theorem sum_norm_sq_partialGFRFTVec (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (f : SignalSpace H V) :
    ∑ j : V, ‖partialGFRFTVec φ β f j‖ ^ 2 = ‖f‖ ^ 2 := by
  classical
  have hid : ContinuousLinearMap.id ℂ H ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
    exact ⟨rfl, rfl⟩
  have hnorm : ‖partialGFRFTOp φ β f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [partialGFRFTOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ‖(signalToTensorEquiv H V).symm
      (HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β)
        (signalToTensorEquiv H V f))‖ ^ 2 = ‖f‖ ^ 2
    rw [LinearIsometryEquiv.norm_map]
    have hu := HilbertTensorProduct.unitary_map hid (gfrftOp_mem_unitary φ β)
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hu
    have hc :
        ⟪HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β)
            (signalToTensorEquiv H V f),
          HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β)
            (signalToTensorEquiv H V f)⟫_ℂ =
          ⟪signalToTensorEquiv H V f, signalToTensorEquiv H V f⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, hu.1, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
    simp only [inner_self_eq_norm_sq_to_K] at hc
    norm_cast at hc
    rw [hc, LinearIsometryEquiv.norm_map]
  simpa only [PiLp.norm_sq_eq_of_L2, partialGFRFTOp_apply] using hnorm

/-- Norm bound `‖G_f^β(j)‖ ≤ ‖f‖` ensuring `G_f^β(j) ∈ H`
(`bare_jrnl_new_sample4.tex`, Property 1). -/
theorem norm_partialGFRFTVec_le (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (f : SignalSpace H V) (j : V) :
    ‖partialGFRFTVec φ β f j‖ ≤ ‖f‖ := by
  have hsq : ‖partialGFRFTVec φ β f j‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← sum_norm_sq_partialGFRFTVec φ β f]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖partialGFRFTVec φ β f k‖))
      (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `L²(Ω, μ)` Fubini/Parseval inequality for `G_f^β(j)`
(`bare_jrnl_new_sample4.tex`, lines 329–332). -/
theorem partialGFRFTVec_L2_integrable_and_integral_norm_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (f : SignalSpace (Lp ℂ 2 μ) V) (j : V) :
    Integrable (fun x : Ω ↦ ‖((partialGFRFTVec φ β f j : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2) μ ∧
      (∫ x : Ω, ‖((partialGFRFTVec φ β f j : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2 ∂μ) ≤
        ∑ v : V, ∫ x : Ω, ‖((f v : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2 ∂μ ∧
      (∑ v : V, ∫ x : Ω, ‖((f v : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hint_g :
      Integrable (fun x : Ω ↦ ‖((partialGFRFTVec φ β f j : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2) μ := by
    simpa using (Lp.memLp (partialGFRFTVec φ β f j)).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top
  have hsum_eq :
      (∑ v : V, ∫ x : Ω, ‖((f v : Lp ℂ 2 μ) : Ω → ℂ) x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
    simp_rw [Lp.integral_norm_sq_eq_norm_sq]
    rw [PiLp.norm_sq_eq_of_L2]
  refine ⟨hint_g, ?_, hsum_eq⟩
  rw [Lp.integral_norm_sq_eq_norm_sq, hsum_eq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_partialGFRFTVec_le φ β f j)

end Property1Nestability

section Property2Associativity

variable {H ιH V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V]

/-- Associativity (first equality of Eq. `\label{FHG}`):
`F_f^{α,β}(i, j) = ⟪φ_j^β, H_f^α(i)⟫_{ℂ^V}`. -/
theorem hgfrftCoeff_eq_inner_partialDFRFTVec (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (i : ιH) (j : V) :
    hgfrftCoeff e ψ φ α β f (i, j) =
      ⟪phiRot φ β j, partialDFRFTVec e ψ α f i⟫_ℂ := by
  rw [hgfrftCoeff_def, signalToTensorEquiv_apply, inner_sum]
  simp_rw [inner_tmulH]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partialDFRFTVec_apply, PiLp.inner_apply, Finset.sum_eq_single v]
  · simp [EuclideanSpace.basisFun_apply, RCLike.inner_apply]
  · intro u _ hu; simp [EuclideanSpace.basisFun_apply, hu]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Associativity (second equality of Eq. `\label{FHG}`):
`F_f^{α,β}(i, j) = ⟪ψ_i^α, G_f^β(j)⟫_H`. -/
theorem hgfrftCoeff_eq_inner_partialGFRFTVec (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (i : ιH) (j : V) :
    hgfrftCoeff e ψ φ α β f (i, j) =
      ⟪psiRot e ψ α i, partialGFRFTVec φ β f j⟫_ℂ := by
  rw [hgfrftCoeff_eq_inner_partialDFRFTVec, PiLp.inner_apply, partialGFRFTVec_def, inner_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partialDFRFTVec_apply, inner_smul_right, RCLike.inner_apply, mul_comm]; rfl

private lemma signalToTensorEquiv_comp_partialDFRFTOp (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) :
    (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) ∘L partialDFRFTOp e ψ α =
      HilbertTensorProduct.map (dfrftOp e ψ α)
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V)) ∘L
      (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) := by
  apply ContinuousLinearMap.ext; intro f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change signalToTensorEquiv H V (partialDFRFTOp e ψ α f) =
    HilbertTensorProduct.map (dfrftOp e ψ α)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V)) (signalToTensorEquiv H V f)
  rw [signalToTensorEquiv_apply, signalToTensorEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [partialDFRFTOp_apply, HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply]

/-- Operator associativity: `F^{α,β} = G^β ∘ H^α`. -/
theorem hgfrftOp_eq_partialGFRFTOp_comp_partialDFRFTOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β = partialGFRFTOp φ β ∘L partialDFRFTOp e ψ α := by
  have hmap : HilbertTensorProduct.map (dfrftOp e ψ α) (gfrftOp φ β) =
      HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β) ∘L
        HilbertTensorProduct.map (dfrftOp e ψ α)
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V)) := by
    rw [← HilbertTensorProduct.map_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  apply ContinuousLinearMap.ext; intro f
  have h1 := congrArg (fun T : SignalSpace H V →L[ℂ] SignalTen H V ↦ T f)
    (signalToTensorEquiv_comp_partialDFRFTOp e ψ α)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [hgfrftOp_def, hgfrftTenOp_def, partialGFRFTOp_def, hmap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1]

/-- Operator associativity: `F^{α,β} = H^α ∘ G^β`. -/
theorem hgfrftOp_eq_partialDFRFTOp_comp_partialGFRFTOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β = partialDFRFTOp e ψ α ∘L partialGFRFTOp φ β := by
  have hmap : HilbertTensorProduct.map (dfrftOp e ψ α) (gfrftOp φ β) =
      HilbertTensorProduct.map (dfrftOp e ψ α)
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V)) ∘L
        HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β) := by
    rw [← HilbertTensorProduct.map_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  apply ContinuousLinearMap.ext; intro f
  rw [hgfrftOp_def, hgfrftTenOp_def, partialGFRFTOp_def, hmap]
  simp only [ContinuousLinearMap.comp_apply]
  apply (signalToTensorEquiv H V).injective
  have h1 := congrArg (fun T : SignalSpace H V →L[ℂ] SignalTen H V ↦
    T (((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V)
      (HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β)
        ((signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) f))))
    (signalToTensorEquiv_comp_partialDFRFTOp e ψ α)
  simp only [ContinuousLinearMap.comp_apply] at h1
  change (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V)
    (((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) _) =
    (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) (partialDFRFTOp e ψ α _)
  rw [h1]
  change (signalToTensorEquiv H V) ((signalToTensorEquiv H V).symm _) =
    HilbertTensorProduct.map (dfrftOp e ψ α)
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V))
      ((signalToTensorEquiv H V) ((signalToTensorEquiv H V).symm _))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end Property2Associativity

section Property3To9

variable {H ιH V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V]

/-- Property 3 (Zero rotation): `F^{0,0} = 1` on `SignalSpace H V`. -/
theorem hgfrftOp_zero_zero [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    hgfrftOp e ψ φ 0 0 = 1 := by
  apply ContinuousLinearMap.ext; intro f
  rw [hgfrftOp_def, hgfrftTenOp_def, dfrftOp_zero, gfrftOp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.one_def, HilbertTensorProduct.map_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  change (signalToTensorEquiv H V).symm (signalToTensorEquiv H V f) = f
  exact (signalToTensorEquiv H V).symm_apply_apply f

/-- Pointwise zero-rotation action of `hgfrftOp`. -/
theorem hgfrftOp_zero_zero_apply [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (f : SignalSpace H V) :
    hgfrftOp e ψ φ 0 0 f = f := by
  rw [hgfrftOp_zero_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Property 3 on spectral coefficients: `F_f^{0,0}(i, j) = ⟪e_i, f(j)⟫_H`. -/
theorem hgfrftCoeff_zero_zero [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ 0 0 f ij = ⟪e ij.1, f ij.2⟫_ℂ := by
  rw [hgfrftCoeff_def, psiRot_zero_apply, phiRot_zero_apply,
    inner_tmulH_basis_signalToTensorEquiv]

/-- Property 4 (Tensor-domain additivity):
`hgfrftTenOp (α₁ + α₂) (β₁ + β₂) = hgfrftTenOp α₁ β₁ * hgfrftTenOp α₂ β₂`. -/
theorem hgfrftTenOp_add (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α₁ α₂ β₁ β₂ : ℝ) :
    hgfrftTenOp e ψ φ (α₁ + α₂) (β₁ + β₂) =
      hgfrftTenOp e ψ φ α₁ β₁ * hgfrftTenOp e ψ φ α₂ β₂ := by
  rw [hgfrftTenOp_def, hgfrftTenOp_def, hgfrftTenOp_def, dfrftOp_add, gfrftOp_add,
    HilbertTensorProduct.map_mul]

/-- Property 4 (Signal-domain additivity):
`F^{α₁ + α₂, β₁ + β₂} = F^{α₁, β₁} * F^{α₂, β₂}`. -/
theorem hgfrftOp_add [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α₁ α₂ β₁ β₂ : ℝ) :
    hgfrftOp e ψ φ (α₁ + α₂) (β₁ + β₂) =
      hgfrftOp e ψ φ α₁ β₁ * hgfrftOp e ψ φ α₂ β₂ := by
  apply ContinuousLinearMap.ext; intro f
  rw [hgfrftOp_def, hgfrftOp_def, hgfrftOp_def]
  change (signalToTensorEquiv H V).symm (hgfrftTenOp e ψ φ (α₁ + α₂) (β₁ + β₂)
      (signalToTensorEquiv H V f)) =
    (signalToTensorEquiv H V).symm (hgfrftTenOp e ψ φ α₁ β₁
      (signalToTensorEquiv H V ((signalToTensorEquiv H V).symm
        (hgfrftTenOp e ψ φ α₂ β₂ (signalToTensorEquiv H V f)))))
  rw [LinearIsometryEquiv.apply_symm_apply, hgfrftTenOp_add]; rfl

/-- Property 5 (Commutativity):
`F^{α₁, β₁} * F^{α₂, β₂} = F^{α₂, β₂} * F^{α₁, β₁}`. -/
theorem hgfrftOp_commute [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α₁ β₁ α₂ β₂ : ℝ) :
    hgfrftOp e ψ φ α₁ β₁ * hgfrftOp e ψ φ α₂ β₂ =
      hgfrftOp e ψ φ α₂ β₂ * hgfrftOp e ψ φ α₁ β₁ := by
  rw [← hgfrftOp_add, add_comm α₁ α₂, add_comm β₁ β₂, hgfrftOp_add]

/-- Property 5 (Cross-commutativity):
`F^{α₁, β₁} * F^{α₂, β₂} = F^{α₁, β₂} * F^{α₂, β₁} = F^{α₂, β₁} * F^{α₁, β₂}`. -/
theorem hgfrftOp_cross_commute [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α₁ β₁ α₂ β₂ : ℝ) :
    hgfrftOp e ψ φ α₁ β₁ * hgfrftOp e ψ φ α₂ β₂ =
        hgfrftOp e ψ φ α₁ β₂ * hgfrftOp e ψ φ α₂ β₁ ∧
      hgfrftOp e ψ φ α₁ β₁ * hgfrftOp e ψ φ α₂ β₂ =
        hgfrftOp e ψ φ α₂ β₁ * hgfrftOp e ψ φ α₁ β₂ :=
  ⟨by rw [← hgfrftOp_add, add_comm β₁ β₂, hgfrftOp_add],
   by rw [← hgfrftOp_add, add_comm α₁ α₂, hgfrftOp_add]⟩

/-- Property 6 (Left invertibility): `F^{-α, -β} * F^{α, β} = 1`. -/
@[simp]
theorem hgfrftOp_inv_left [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ (-α) (-β) * hgfrftOp e ψ φ α β = 1 := by
  rw [← hgfrftOp_add, neg_add_cancel, neg_add_cancel, hgfrftOp_zero_zero]

/-- Property 6 (Right invertibility): `F^{α, β} * F^{-α, -β} = 1`. -/
@[simp]
theorem hgfrftOp_inv_right [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β * hgfrftOp e ψ φ (-α) (-β) = 1 := by
  rw [← hgfrftOp_add, add_neg_cancel, add_neg_cancel, hgfrftOp_zero_zero]

/-- Inverse transform on transformed signal `f̂ = F^{α,β} f`
(`bare_jrnl_new_sample4.tex`, Remark L413). -/
@[simp]
theorem hgfrftOp_symm_eq_inverse [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f : SignalSpace H V) :
    hgfrftOp e ψ φ (-α) (-β) (hgfrftOp e ψ φ α β f) = f := by
  exact congrArg (fun T : SignalSpace H V →L[ℂ] SignalSpace H V ↦ T f)
    (hgfrftOp_inv_left e ψ φ α β)

/-- Basis reconstruction series from spectral coefficients `F_f^{α,β}(i, j)`
(`bare_jrnl_new_sample4.tex`, Remark L413). -/
theorem hasSum_hgfrftCoeff_smul_signalBasis [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f : SignalSpace H V) :
    HasSum (fun ij : ιH × V ↦ hgfrftCoeff e ψ φ α β f ij • signalBasis e ψ φ α β ij) f := by
  have hrepr : ∀ ij : ιH × V,
      (signalBasis e ψ φ α β).repr f ij = hgfrftCoeff e ψ φ α β f ij := fun ij ↦ by
    rw [HilbertBasis.repr_apply_apply, signalBasis_apply,
      ← (signalToTensorEquiv H V).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      hgfrftCoeff_def, tenBasis_apply]
  simpa only [hrepr] using (signalBasis e ψ φ α β).hasSum_repr f

/-- Property 7 (Separability, partial DFRFT factor): `F^{α, 0} = H^α`. -/
@[simp]
theorem hgfrftOp_alpha_zero_eq_partialDFRFTOp [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α : ℝ) :
    hgfrftOp e ψ φ α 0 = partialDFRFTOp e ψ α := by
  rw [hgfrftOp_eq_partialGFRFTOp_comp_partialDFRFTOp, partialGFRFTOp_def, gfrftOp_zero,
    ContinuousLinearMap.one_def, HilbertTensorProduct.map_id, ContinuousLinearMap.id_comp]
  apply ContinuousLinearMap.ext; intro f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (signalToTensorEquiv H V).symm (signalToTensorEquiv H V (partialDFRFTOp e ψ α f)) =
    partialDFRFTOp e ψ α f
  exact (signalToTensorEquiv H V).symm_apply_apply _

/-- Property 7 (Separability, partial GFRFT factor): `F^{0, β} = G^β`. -/
@[simp]
theorem hgfrftOp_zero_beta_eq_partialGFRFTOp [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    hgfrftOp e ψ φ 0 β = partialGFRFTOp φ β := by
  rw [hgfrftOp_def, hgfrftTenOp_def, dfrftOp_zero, ContinuousLinearMap.one_def, partialGFRFTOp_def]

/-- Property 7 (Separability, first factorization): `F^{α, β} = F^{0, β} * F^{α, 0}`. -/
theorem hgfrftOp_separable_left [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β = hgfrftOp e ψ φ 0 β * hgfrftOp e ψ φ α 0 := by
  rw [← hgfrftOp_add, zero_add, add_zero]

/-- Property 7 (Separability, second factorization): `F^{α, β} = F^{α, 0} * F^{0, β}`. -/
theorem hgfrftOp_separable_right [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β = hgfrftOp e ψ φ α 0 * hgfrftOp e ψ φ 0 β := by
  rw [← hgfrftOp_add, add_zero, zero_add]

/-- Property 8 (Reducibility, operator form): `F^{1, 1} = F` (ordinary HGFT). -/
@[simp]
theorem hgfrftOp_one_one [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    hgfrftOp e ψ φ 1 1 = hgftOp e ψ φ :=
  (hgftOp_def e ψ φ).symm

/-- Property 8 (Reducibility, coefficient form): `F_f^{1, 1}(i, j) = F_f(i, j)`. -/
theorem hgfrftCoeff_one_one [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ 1 1 f ij = hgftCoeff ψ φ f ij := by
  rw [hgfrftCoeff_def, psiRot_one_apply, phiRot_one_apply, hgftCoeff_def]

/-- Property 9 (Unitarity, inner product preservation `\label{unitary}`):
`⟪F^{α,β} f, F^{α,β} g⟫ = ⟪f, g⟫`. -/
theorem inner_hgfrftOp_map_map [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f g : SignalSpace H V) :
    ⟪hgfrftOp e ψ φ α β f, hgfrftOp e ψ φ α β g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [hgfrftOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ⟪(signalToTensorEquiv H V).symm (hgfrftTenOp e ψ φ α β (signalToTensorEquiv H V f)),
    (signalToTensorEquiv H V).symm (hgfrftTenOp e ψ φ α β (signalToTensorEquiv H V g))⟫_ℂ =
    ⟪f, g⟫_ℂ
  rw [(signalToTensorEquiv H V).symm.inner_map_map]
  have hu := hgfrftTenOp_mem_unitary e ψ φ α β
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hu
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, hu.1, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, (signalToTensorEquiv H V).inner_map_map]

/-- Property 9 (Norm preservation): `‖F^{α,β} f‖ = ‖f‖`. -/
theorem norm_hgfrftOp_apply [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f : SignalSpace H V) :
    ‖hgfrftOp e ψ φ α β f‖ = ‖f‖ := by
  have hc := inner_hgfrftOp_map_map e ψ φ α β f f
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hc)

/-- Property 9 (Unitarity in `unitary (SignalSpace H V →L[ℂ] SignalSpace H V)`). -/
theorem hgfrftOp_mem_unitary [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β ∈ unitary (SignalSpace H V →L[ℂ] SignalSpace H V) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  constructor
  · apply ContinuousLinearMap.ext; intro f; apply ext_inner_left ℂ; intro g
    change ⟪g, (hgfrftOp e ψ φ α β).adjoint (hgfrftOp e ψ φ α β f)⟫_ℂ = ⟪g, f⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_hgfrftOp_map_map]
  · apply ContinuousLinearMap.ext; intro f
    change (hgfrftOp e ψ φ α β) ((hgfrftOp e ψ φ α β).adjoint f) = f
    have h1 : (hgfrftOp e ψ φ α β).adjoint f = hgfrftOp e ψ φ (-α) (-β) f := by
      apply ext_inner_left ℂ; intro g
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_hgfrftOp_map_map e ψ φ (-α) (-β),
        hgfrftOp_symm_eq_inverse]
    rw [h1]
    exact congrArg (fun T : SignalSpace H V →L[ℂ] SignalSpace H V ↦ T f)
      (hgfrftOp_inv_right e ψ φ α β)

/-- Plancherel inner-product expansion in spectral coefficients `F_f^{α,β}(i, j)`. -/
theorem hasSum_inner_hgfrftCoeff [DecidableEq V] (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f g : SignalSpace H V) :
    HasSum (fun ij : ιH × V ↦
      star (hgfrftCoeff e ψ φ α β f ij) * hgfrftCoeff e ψ φ α β g ij) ⟪f, g⟫_ℂ := by
  have hrepr : ∀ h : SignalSpace H V, ∀ ij : ιH × V,
      (signalBasis e ψ φ α β).repr h ij = hgfrftCoeff e ψ φ α β h ij := fun h ij ↦ by
    rw [HilbertBasis.repr_apply_apply, signalBasis_apply,
      ← (signalToTensorEquiv H V).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      hgfrftCoeff_def, tenBasis_apply]
  refine ((signalBasis e ψ φ α β).hasSum_inner_mul_inner f g).congr_fun fun ij ↦ ?_
  rw [← hrepr f ij, ← hrepr g ij, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← starRingEnd_apply, inner_conj_symm]

end Property3To9

section RemarkCyclicGraphDFT

/-- Cyclic shift adjacency matrix on `Fin N` (`bare_jrnl_new_sample4.tex`, Remark L466–476):
entry `(i, j)` is `1` when `i = j + 1` and `0` otherwise. -/
@[expose]
def cyclicShiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ if i = j + 1 then 1 else 0

/-- Entry formula for `cyclicShiftMatrix`. -/
@[simp, grind =]
theorem cyclicShiftMatrix_apply (N : ℕ) [NeZero N] (i j : Fin N) :
    cyclicShiftMatrix N i j = if i = j + 1 then 1 else 0 :=
  rfl

/-- `cyclicShiftMatrix N` is unitary (`Aᴴ * A = 1` and `A * Aᴴ = 1`). -/
theorem cyclicShiftMatrix_mem_unitary (N : ℕ) [NeZero N] :
    cyclicShiftMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, cyclicShiftMatrix_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin N, star (if k = i + 1 then (1 : ℂ) else 0) *
      if k = j + 1 then 1 else 0) = if i + 1 = j + 1 then 1 else 0 := by
    rw [Finset.sum_eq_single (i + 1)]
    · by_cases hij : i + 1 = j + 1 <;> simp [hij]
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
    simp [hij, hij']

/-- Normalized DFT column vector `φ_k(n) = N^{-1/2} exp(2π i k n / N)` on `Fin N`. -/
def dftVector (N : ℕ) (k : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦
    ((Real.sqrt N : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)))

private lemma dftVector_inner_term (N : ℕ) (k l n : Fin N) :
    ((Real.sqrt N : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ)) *
    star (((Real.sqrt N : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ))) =
    ((N : ℂ))⁻¹ *
      (Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ))) ^
        n.val := by
  rw [star_mul, star_inv₀, ← starRingEnd_apply, ← starRingEnd_apply, ← Complex.exp_conj,
    map_div₀, map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, Complex.conj_natCast,
    Complex.conj_natCast, ← Complex.exp_nat_mul]
  have hcoeff : ((Real.sqrt N : ℂ))⁻¹ * ((Real.sqrt N : ℂ))⁻¹ = ((N : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  calc
    ((Real.sqrt N : ℂ))⁻¹ *
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑↑l * ↑↑n / ↑N) *
        (Complex.exp (2 * ↑Real.pi * -Complex.I * ↑↑k * ↑↑n / ↑N) * ((Real.sqrt N : ℂ))⁻¹)
      = (((Real.sqrt N : ℂ))⁻¹ * ((Real.sqrt N : ℂ))⁻¹) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑↑l * ↑↑n / ↑N) *
            Complex.exp (2 * ↑Real.pi * -Complex.I * ↑↑k * ↑↑n / ↑N)) := by ring
    _ = ((N : ℂ))⁻¹ *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑↑l * ↑↑n / ↑N +
            2 * ↑Real.pi * -Complex.I * ↑↑k * ↑↑n / ↑N) := by
        rw [hcoeff, ← Complex.exp_add]
    _ = ((N : ℂ))⁻¹ *
          Complex.exp (↑n * (2 * ↑Real.pi * Complex.I * (↑↑l - ↑↑k) / ↑N)) := by
        congr 2; ring

private lemma dft_root_ne_one (N : ℕ) [NeZero N] {k l : Fin N} (hkl : k ≠ l) :
    Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ)) ≠ 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨m, hm⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiff : ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc
      2 * Real.pi * Complex.I * (((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ))
        = 2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ) := by ring
      _ = m * (2 * Real.pi * Complex.I) := hm
      _ = 2 * Real.pi * Complex.I * m := by ring
  have hdiff_int : (l.val : ℤ) - (k.val : ℤ) = m * (N : ℤ) := by
    have h1' : ((l.val : ℂ) - (k.val : ℂ)) = (m : ℂ) * (N : ℂ) := (div_eq_iff hN0).mp hdiff
    exact_mod_cast h1'
  have hkN : (k.val : ℤ) < N := Int.ofNat_lt.mpr k.isLt
  have hlN : (l.val : ℤ) < N := Int.ofNat_lt.mpr l.isLt
  have hlt : |(l.val : ℤ) - (k.val : ℤ)| < (N : ℤ) := by rw [abs_lt]; omega
  have hm0 : m = 0 := by
    by_contra hm_ne
    have habs : (N : ℤ) ≤ |m * (N : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      nlinarith [abs_pos.mpr hm_ne]
    rw [← hdiff_int] at habs; omega
  subst hm0
  simp only [zero_mul, sub_eq_zero] at hdiff_int
  exact hkl (Fin.ext (Int.ofNat.inj hdiff_int).symm)

/-- The normalized DFT vectors `{dftVector N k}_{k : Fin N}` form an orthonormal family. -/
theorem orthonormal_dftVector (N : ℕ) [NeZero N] : Orthonormal ℂ (dftVector N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [orthonormal_iff_ite]
  intro k l
  rw [PiLp.inner_apply]
  simp only [dftVector, RCLike.inner_apply, starRingEnd_apply]
  simp_rw [dftVector_inner_term N k l, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  by_cases hkl : k = l
  · subst hkl; simp [hN0]
  · simp only [hkl, ↓reduceIte]
    obtain ⟨ω, hω⟩ : ∃ ω, ω =
        Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ)) := ⟨_, rfl⟩
    rw [← hω]
    have hω_ne : ω ≠ 1 := hω ▸ dft_root_ne_one N hkl
    have hω_pow : ω ^ N = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((l.val : ℂ) - (k.val : ℂ)) / (N : ℂ)) =
          (((l.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [mul_div_cancel₀ _ hN0]
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

private lemma dftVector_span_top (N : ℕ) [NeZero N] :
    ⊤ ≤ Submodule.span ℂ (Set.range (dftVector N)) := by
  intro x _
  have hx : x = ∑ k : Fin N, ⟪dftVector N k, x⟫_ℂ • dftVector N k := by
    ext n
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ m : Fin N,
        (∑ k : Fin N, x.ofLp m * star (dftVector N k m) * dftVector N k n) =
          x.ofLp m * ⟪dftVector N m, dftVector N n⟫_ℂ := fun m ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [dftVector, RCLike.inner_apply, starRingEnd_apply]
      have hcomm :
          star (((Real.sqrt N : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ))) *
          (((Real.sqrt N : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ))) =
          (((Real.sqrt N : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ))) *
          star (((Real.sqrt N : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
        have hkm : 2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (N : ℂ) := by ring
        have hkn : 2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * (n.val : ℂ) * (k.val : ℂ) / (N : ℂ) := by ring
        rw [hkm, hkn, mul_comm]
      rw [mul_assoc, hcomm]
    simp_rw [hterm, orthonormal_iff_ite.mp (orthonormal_dftVector N)]
    simp
  rw [hx]
  exact Submodule.sum_smul_mem _ _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩

/-- The DFT orthonormal basis on `EuclideanSpace ℂ (Fin N)` (`[NeZero N]`). -/
def dftOrthonormalBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  OrthonormalBasis.mk (orthonormal_dftVector N) (dftVector_span_top N)

/-- Pointwise formula for `dftOrthonormalBasis`. -/
@[simp, grind =]
theorem dftOrthonormalBasis_apply (N : ℕ) [NeZero N] (k : Fin N) :
    dftOrthonormalBasis N k = dftVector N k := by
  simp [dftOrthonormalBasis]

private lemma fin_sub_one_val_cast (N : ℕ) [NeZero N] (n : Fin N) :
    ((n - 1).val : ℂ) = if n = 0 then (N : ℂ) - 1 else (n.val : ℂ) - 1 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hn0 : n = 0
  · subst hn0
    simp only [zero_sub, ↓reduceIte]
    have hval : (-1 : Fin N).val = N - 1 := by
      simp only [Fin.val_neg]
      split_ifs with h1
      · have hN1 : N = 1 := by
          have := congrArg Fin.val h1
          simp at this
          omega
        subst hN1; simp
      · have hN2 : 1 < N := by
          by_contra hle
          have hN1 : N = 1 := by omega
          subst hN1
          exact h1 (Subsingleton.elim _ _)
        simp [Nat.mod_eq_of_lt hN2]
    rw [hval, Nat.cast_sub (by omega), Nat.cast_one]
  · simp only [hn0, ↓reduceIte]
    have hpos : 1 ≤ n.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hn0)
    rw [Fin.val_sub_one_of_ne_zero hn0, Nat.cast_sub hpos, Nat.cast_one]

/-- `dftOrthonormalBasis N k` is an eigenvector of `cyclicShiftMatrix N` with eigenvalue
`exp(-2π i k / N)`. -/
theorem cyclicShiftMatrix_mulVec_dftVector (N : ℕ) [NeZero N] (k : Fin N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (cyclicShiftMatrix N) (dftOrthonormalBasis N k) =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) •
        dftOrthonormalBasis N k := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext n
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, dftOrthonormalBasis_apply,
    dftVector, smul_eq_mul]
  have hsum : (∑ j : Fin N, cyclicShiftMatrix N n j *
      (((Real.sqrt N : ℂ))⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)))) =
      ((Real.sqrt N : ℂ))⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((n - 1).val : ℂ) / (N : ℂ)) := by
    rw [Finset.sum_eq_single (n - 1)]
    · simp [cyclicShiftMatrix_apply]
    · intro j _ hj
      have hne : n ≠ j + 1 := fun h ↦ hj (eq_sub_of_add_eq h.symm)
      simp [cyclicShiftMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, fin_sub_one_val_cast]
  have hexp_eq :
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
          (if n = 0 then (N : ℂ) - 1 else (n.val : ℂ) - 1) / (N : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) := by
    rw [← Complex.exp_add]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, add_zero]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(k.val : ℤ), ?_⟩
      push_cast
      calc
        2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((N : ℂ) - 1) / (N : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((N : ℂ) / (N : ℂ)) -
              2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ) := by ring
        _ = -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ) +
              (k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [div_self hN0]; ring
    · simp only [hn0, ↓reduceIte]
      congr 1; ring
  rw [hexp_eq]; ring

/-- For the cyclic graph on `Fin N`, `gftGOp (dftOrthonormalBasis N)` coincides with the standard
unitary discrete Fourier transform (`bare_jrnl_new_sample4.tex`, Remark L466–476). -/
theorem gftGOp_dftOrthonormalBasis_apply (N : ℕ) [NeZero N] (x : EuclideanSpace ℂ (Fin N))
    (k : Fin N) :
    gftGOp (dftOrthonormalBasis N) x k =
      ((Real.sqrt N : ℂ))⁻¹ * ∑ n : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ)) * x n := by
  rw [gftGOp_apply_apply, PiLp.inner_apply, dftOrthonormalBasis_apply]
  simp only [dftVector, RCLike.inner_apply, starRingEnd_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [← starRingEnd_apply, ← Complex.exp_conj, map_div₀, map_mul, map_inv₀,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
  have harg : 2 * (Real.pi : ℂ) * -Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (n.val : ℂ) / (N : ℂ) := by ring
  rw [harg]; ring

/-- For the cyclic graph on `Fin N`, `gfrftOp (dftOrthonormalBasis N) β` reduces to the DFRFT
operator `dfrftOp` (`bare_jrnl_new_sample4.tex`, Remark L466–476). -/
theorem gfrftOp_dftOrthonormalBasis_eq_dfrftOp (N : ℕ) [NeZero N] (β : ℝ) :
    gfrftOp (dftOrthonormalBasis N) β =
      dfrftOp (EuclideanSpace.basisFun (Fin N) ℂ).toHilbertBasis
        (dftOrthonormalBasis N).toHilbertBasis β :=
  gfrftOp_eq_dfrftOp (dftOrthonormalBasis N) β

end RemarkCyclicGraphDFT

section Proposition1AndCorollary1

variable {H ιH V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V]

/-- Proposition 1 (`\label{pro1}`, operator form): when `A` has orthonormal eigenbasis `φ`,
`hgfrftOp` reduces to the two-dimensional Hilbert-space DFRFT of orders `(α, β)`. -/
theorem proposition1_hgfrftOp_eq_twoDimDFRFT (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β =
      ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) ∘L
        HilbertTensorProduct.map (dfrftOp e ψ α)
          (dfrftOp (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis β) ∘L
        (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) := by
  rw [hgfrftOp_def, hgfrftTenOp_def, gfrftOp_eq_dfrftOp]

/-- Proposition 1 (`\label{pro1}`, coefficient form): `F_f^{α,β}(i, j) = ⟪f, ψ_i^α ⊗ (ψ')_j^β⟫`. -/
theorem proposition1_hgfrftCoeff_eq_twoDimDFRFT (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (i : ιH) (j : V) :
    hgfrftCoeff e ψ φ α β f (i, j) =
      ⟪tmulH ℂ (psiRot e ψ α i)
        (psiRot (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis β j),
        signalToTensorEquiv H V f⟫_ℂ := by
  rw [hgfrftCoeff_def, phiRot_eq_psiRot]

/-- Corollary 1 (operator form): when `H = ℂ^{V'}` with eigenbasis `φ'`, `hgfrftOp` reduces to the
two-dimensional GFRFT of orders `(α, β)`. -/
theorem corollary1_hgfrftOp_eq_twoDimGFRFT {V' : Type*} [Fintype V']
    (φ' : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis φ'.toHilbertBasis φ α β =
      ((signalToTensorEquiv (EuclideanSpace ℂ V') V).symm :
          SignalTen (EuclideanSpace ℂ V') V →L[ℂ] SignalSpace (EuclideanSpace ℂ V') V) ∘L
        HilbertTensorProduct.map (gfrftOp φ' α) (gfrftOp φ β) ∘L
        (signalToTensorEquiv (EuclideanSpace ℂ V') V :
          SignalSpace (EuclideanSpace ℂ V') V →L[ℂ] SignalTen (EuclideanSpace ℂ V') V) := by
  rw [hgfrftOp_def, hgfrftTenOp_def, ← gfrftOp_eq_dfrftOp]

/-- Corollary 1 (coefficient form, including `B = A` when `V' = V` and `φ' = φ`):
`F_f^{α,β}(i, j) = ⟪f, (φ')_i^α ⊗ φ_j^β⟫`. -/
theorem corollary1_hgfrftCoeff_eq_twoDimGFRFT {V' : Type*} [Fintype V']
    (φ' : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace (EuclideanSpace ℂ V') V) (i : V') (j : V) :
    hgfrftCoeff (EuclideanSpace.basisFun V' ℂ).toHilbertBasis φ'.toHilbertBasis φ α β f (i, j) =
      ⟪tmulH ℂ (phiRot φ' α i) (phiRot φ β j),
        signalToTensorEquiv (EuclideanSpace ℂ V') V f⟫_ℂ := by
  rw [hgfrftCoeff_def, ← phiRot_eq_psiRot]

end Proposition1AndCorollary1

section Examples

/-- Canonical one-element Hilbert basis `{1}` of `ℂ` for Example 1 (`H = ℂ`). -/
def complexOneBasis : HilbertBasis Unit ℂ ℂ :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun _ : Unit ↦ (1 : ℂ))
    (by rw [orthonormal_iff_ite]; intro u v; cases u; cases v; simp)
    (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [Submodule.mem_orthogonal] at hz
      have h1 := hz 1 (Submodule.subset_span ⟨(), rfl⟩)
      simpa using h1)

/-- Example 1 (Traditional GFRFT, `bare_jrnl_new_sample4.tex`, Section III.3):
when `H = ℂ`, `hgfrftOp` coincides with the traditional vertex-domain GFRFT `gfrftOp φ β`. -/
theorem example1_traditional_gfrft {V : Type*} [Fintype V] [DecidableEq V]
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp complexOneBasis complexOneBasis φ α β = gfrftOp φ β := by
  have h1 : hilbertTransformOp complexOneBasis complexOneBasis = 1 := by
    apply ContinuousLinearMap.ext; intro z; apply complexOneBasis.repr.injective; ext i
    rw [repr_hilbertTransformOp, complexOneBasis.repr_apply_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hd : dfrftOp complexOneBasis complexOneBasis α = 1 := by
    apply ContinuousLinearMap.ext; intro z
    rw [dfrftOp_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    have h1z : hilbertTransformOp complexOneBasis complexOneBasis z = ((1 : Circle) : ℂ) • z := by
      rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Circle.coe_one, one_smul]
    rw [(hilbertTransformOp complexOneBasis complexOneBasis).circlePow_apply_of_apply_eq_smul
      (hilbertTransformOp_mem_unitary _ _) α h1z]
    simp
  apply ContinuousLinearMap.ext; intro f
  rw [hgfrftOp_def, hgfrftTenOp_def, hd, ContinuousLinearMap.one_def, ← partialGFRFTOp_def]
  ext v
  rw [partialGFRFTOp_apply, partialGFRFTVec_def, ← inner_phiRot_eq_gfrftOp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [RCLike.inner_apply, smul_eq_mul, mul_comm]; rfl

/-- Example 2 (GFRFT in finite closed intervals `[a, b]`,
`bare_jrnl_new_sample4.tex`, Section III.3): on `H = Lp ℂ 2 (volume.restrict (Set.Icc a b))`,
`hgfrftOp` decomposes into the interval DFRFT `partialDFRFTOp` and vertex GFRFT `partialGFRFTOp`
(JFRFT). -/
theorem example2_interval_hgfrft_separable {V : Type*} [Fintype V] [DecidableEq V] {ιH : Type*}
    (a b : ℝ) (e ψ : HilbertBasis ιH ℂ (Lp ℂ 2 (volume.restrict (Set.Icc a b))))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β = partialGFRFTOp φ β ∘L partialDFRFTOp e ψ α :=
  hgfrftOp_eq_partialGFRFTOp_comp_partialDFRFTOp e ψ φ α β

/-- Adjacency matrix `A' ⊗_K I + I ⊗_K A` of the Cartesian product graph `G' □ G` on `V' × V`
(`bare_jrnl_new_sample4.tex`, Example 3). -/
def cartesianProductMatrix {V' V : Type*} [DecidableEq V'] [DecidableEq V]
    (A' : Matrix V' V' ℂ) (A : Matrix V V ℂ) : Matrix (V' × V) (V' × V) ℂ :=
  A' ⊗ₖ (1 : Matrix V V ℂ) + (1 : Matrix V' V' ℂ) ⊗ₖ A

private lemma orthonormal_productGraphVec {V' V : Type*} [Fintype V'] [Fintype V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    Orthonormal ℂ (fun ij : V' × V ↦
      WithLp.toLp 2 (fun p : V' × V ↦ ψ ij.1 p.1 * φ ij.2 p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, map_mul]
  have h1 :
      (∑ x : V', ∑ y : V,
        (ψ q.1 x * φ q.2 y) * ((starRingEnd ℂ) (ψ p.1 x) * (starRingEnd ℂ) (φ p.2 y))) =
      (∑ x : V', (starRingEnd ℂ) (ψ p.1 x) * ψ q.1 x) *
        (∑ y : V, (starRingEnd ℂ) (φ p.2 y) * φ q.2 y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hψ_inner : (∑ x : V', (starRingEnd ℂ) (ψ p.1 x) * ψ q.1 x) = ⟪ψ p.1, ψ q.1⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  have hφ_inner : (∑ y : V, (starRingEnd ℂ) (φ p.2 y) * φ q.2 y) = ⟪φ p.2, φ q.2⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  rw [h1, hψ_inner, hφ_inner,
    orthonormal_iff_ite.mp ψ.orthonormal, orthonormal_iff_ite.mp φ.orthonormal]
  by_cases hpq : p = q
  · subst hpq; simp
  · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    by_cases h1' : p1 = q1
    · subst h1'
      have h2' : p2 ≠ q2 := fun h ↦ hpq (congrArg (Prod.mk p1) h)
      simp [h2']
    · simp [h1', hpq]

private lemma sum_star_orthonormalBasis_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (u' u : ι) :
    (∑ i : ι, star (b i u') * b i u) = if u' = u then 1 else 0 := by
  have h1 : ∀ z : EuclideanSpace ℂ ι,
      (∑ i : ι, ⟪b i, z⟫_ℂ • b i).ofLp u = z.ofLp u := fun z ↦
    congrArg (fun w : EuclideanSpace ℂ ι ↦ w.ofLp u) (b.sum_repr' z)
  have h2 := h1 (EuclideanSpace.basisFun ι ℂ u')
  rw [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.basisFun_apply] at h2
  have h3 : (∑ i : ι, (⟪b i, EuclideanSpace.basisFun ι ℂ u'⟫_ℂ • b i).ofLp u) =
      ∑ i : ι, star (b i u') * b i u := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
    have hinner : (∑ j : ι, ⟪b i j, (EuclideanSpace.basisFun ι ℂ u') j⟫_ℂ) = star (b i u') := by
      rw [Finset.sum_eq_single u']
      · simp [EuclideanSpace.basisFun_apply, RCLike.inner_apply]
      · intro j _ hj; simp [EuclideanSpace.basisFun_apply, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hinner]
  have h2' : (∑ i : ι, (⟪b i, EuclideanSpace.basisFun ι ℂ u'⟫_ℂ • b i).ofLp u) =
      if u' = u then 1 else 0 := by
    simpa [EuclideanSpace.basisFun_apply, eq_comm] using h2
  exact h3.symm.trans h2'

private lemma span_top_productGraphVec {V' V : Type*} [Fintype V'] [Fintype V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun ij : V' × V ↦
      WithLp.toLp 2 (fun p : V' × V ↦ ψ ij.1 p.1 * φ ij.2 p.2))) := by
  classical
  let v : V' × V → EuclideanSpace ℂ (V' × V) := fun ij ↦
    WithLp.toLp 2 (fun p : V' × V ↦ ψ ij.1 p.1 * φ ij.2 p.2)
  intro x _
  have hx : x = ∑ ij : V' × V, ⟪v ij, x⟫_ℂ • v ij := by
    ext ⟨u, w⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [v, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      Fintype.sum_prod_type, map_mul]
    have hsum :
        (∑ i : V', ∑ j : V,
          (∑ u' : V', ∑ w' : V,
            x.ofLp (u', w') * ((starRingEnd ℂ) (ψ i u') * (starRingEnd ℂ) (φ j w'))) *
            (ψ i u * φ j w)) =
        ∑ u' : V', ∑ w' : V,
          x.ofLp (u', w') * (∑ i : V', star (ψ i u') * ψ i u) *
            (∑ j : V, star (φ j w') * φ j w) := by
      have hstep1 :
          (∑ i : V', ∑ j : V,
            (∑ u' : V', ∑ w' : V,
              x.ofLp (u', w') * ((starRingEnd ℂ) (ψ i u') * (starRingEnd ℂ) (φ j w'))) *
              (ψ i u * φ j w)) =
          ∑ i : V', ∑ j : V, ∑ u' : V', ∑ w' : V,
            x.ofLp (u', w') * (star (ψ i u') * ψ i u) * (star (φ j w') * φ j w) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp only [starRingEnd_apply]; ring
      have hswap : ∀ f : V' → V → V' → V → ℂ,
          (∑ i : V', ∑ j : V, ∑ u' : V', ∑ w' : V, f i j u' w') =
            ∑ u' : V', ∑ w' : V, ∑ i : V', ∑ j : V, f i j u' w' := by
        intro f
        calc
          (∑ i : V', ∑ j : V, ∑ u' : V', ∑ w' : V, f i j u' w')
              = ∑ i : V', ∑ u' : V', ∑ j : V, ∑ w' : V, f i j u' w' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u' : V', ∑ i : V', ∑ j : V, ∑ w' : V, f i j u' w' :=
                  Finset.sum_comm
          _ = ∑ u' : V', ∑ j : V, ∑ i : V', ∑ w' : V, f i j u' w' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u' : V', ∑ j : V, ∑ w' : V, ∑ i : V', f i j u' w' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u' : V', ∑ w' : V, ∑ j : V, ∑ i : V', f i j u' w' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u' : V', ∑ w' : V, ∑ i : V', ∑ j : V, f i j u' w' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hstep1, hswap]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      calc
        (∑ i : V', ∑ j : V,
            x.ofLp (u', w') * (star (ψ i u') * ψ i u) * (star (φ j w') * φ j w))
          = ∑ i : V', x.ofLp (u', w') * (star (ψ i u') * ψ i u) *
              (∑ j : V, star (φ j w') * φ j w) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = (∑ i : V', x.ofLp (u', w') * (star (ψ i u') * ψ i u)) *
              (∑ j : V, star (φ j w') * φ j w) := by
              rw [Finset.sum_mul]
        _ = x.ofLp (u', w') * (∑ i : V', star (ψ i u') * ψ i u) *
              (∑ j : V, star (φ j w') * φ j w) := by
              rw [Finset.mul_sum (a := x.ofLp (u', w'))]
    rw [hsum]
    simp_rw [sum_star_orthonormalBasis_mul ψ _ u, sum_star_orthonormalBasis_mul φ _ w]
    simp
  rw [hx]
  exact Submodule.sum_smul_mem _ _ fun ij _ ↦ Submodule.subset_span ⟨ij, rfl⟩

/-- Product orthonormal basis `{ψ_i ⊗ φ_j}` on `EuclideanSpace ℂ (V' × V)` for Example 3. -/
def productGraphBasis {V' V : Type*} [Fintype V'] [Fintype V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    OrthonormalBasis (V' × V) ℂ (EuclideanSpace ℂ (V' × V)) :=
  OrthonormalBasis.mk (orthonormal_productGraphVec ψ φ) (span_top_productGraphVec ψ φ)

/-- Pointwise formula for `productGraphBasis`. -/
@[simp, grind =]
theorem productGraphBasis_apply {V' V : Type*} [Fintype V'] [Fintype V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (ij p : V' × V) :
    productGraphBasis ψ φ ij p = ψ ij.1 p.1 * φ ij.2 p.2 := by
  simp [productGraphBasis]

/-- Example 3 eigenvector property: `productGraphBasis ψ φ (i, j)` is an eigenvector of the
Cartesian product adjacency matrix `A' ⊗_K I + I ⊗_K A` with eigenvalue `μ i + ν j`. -/
theorem example3_cartesianProduct_eigenvector {V' V : Type*} [Fintype V'] [DecidableEq V']
    [Fintype V] [DecidableEq V]
    (A' : Matrix V' V' ℂ) (A : Matrix V V ℂ)
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (μ : V' → ℂ) (ν : V → ℂ)
    (hψ : ∀ i, Matrix.toEuclideanCLM (𝕜 := ℂ) A' (ψ i) = μ i • ψ i)
    (hφ : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℂ) A (φ j) = ν j • φ j)
    (i : V') (j : V) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (cartesianProductMatrix A' A)
        (productGraphBasis ψ φ (i, j)) =
      (μ i + ν j) • productGraphBasis ψ φ (i, j) := by
  ext ⟨u, v⟩
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, productGraphBasis_apply, smul_eq_mul]
  simp only [cartesianProductMatrix, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, add_mul, Fintype.sum_prod_type, Finset.sum_add_distrib]
  have hs1 : (∑ u' : V', ∑ v' : V,
      A' u u' * (if v = v' then (1 : ℂ) else 0) * productGraphBasis ψ φ (i, j) (u', v')) =
      μ i * ψ i u * φ j v := by
    have hinner : ∀ u' : V',
        (∑ v' : V,
          A' u u' * (if v = v' then (1 : ℂ) else 0) * productGraphBasis ψ φ (i, j) (u', v')) =
          A' u u' * ψ i u' * φ j v := fun u' ↦ by
      rw [Finset.sum_eq_single v]
      · simp [mul_assoc]
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, ← Finset.sum_mul]
    have hA' := congrArg (fun x : EuclideanSpace ℂ V' ↦ x u) (hψ i)
    rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul] at hA'
    rw [hA']
  have hs2 : (∑ u' : V', ∑ v' : V,
      (if u = u' then (1 : ℂ) else 0) * A v v' * productGraphBasis ψ φ (i, j) (u', v')) =
      ν j * ψ i u * φ j v := by
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, one_mul, productGraphBasis_apply]
      have hA := congrArg (fun x : EuclideanSpace ℂ V ↦ x v) (hφ j)
      rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul] at hA
      have hmul : (∑ v' : V, A v v' * (ψ i u * φ j v')) =
          ψ i u * ∑ v' : V, A v v' * φ j v' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v' _ ↦ by ring
      rw [hmul, hA]; ring
    · intro u' _ hu'; simp [Ne.symm hu']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hs1, hs2]; ring

/-- Example 3 (HGFT on `S(ℂ^{V'}, G)` equals GFT on the composite product graph `G' □ G`,
`bare_jrnl_new_sample4.tex`, lines 507–513). -/
theorem example3_hgftOp_eq_productGraph_gftGOp {V' V : Type*} [Fintype V']
    [Fintype V] [DecidableEq V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    ((signalProductEquiv V' V :
          SignalSpace (EuclideanSpace ℂ V') V →L[ℂ] EuclideanSpace ℂ (V' × V)) ∘L
        hgftOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ ∘L
        ((signalProductEquiv V' V).symm :
          EuclideanSpace ℂ (V' × V) →L[ℂ] SignalSpace (EuclideanSpace ℂ V') V)) =
      gftGOp (productGraphBasis ψ φ) := by
  classical
  apply ContinuousLinearMap.ext; intro x
  rw [← (productGraphBasis ψ φ).sum_repr' x]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; congr 1
  have hgft : gftGOp (productGraphBasis ψ φ) (productGraphBasis ψ φ (i, j)) =
      EuclideanSpace.basisFun (V' × V) ℂ (i, j) := by
    ext ⟨u, v⟩
    rw [gftGOp_apply_apply, EuclideanSpace.basisFun_apply,
      orthonormal_iff_ite.mp (productGraphBasis ψ φ).orthonormal (u, v) (i, j)]
    by_cases hu : u = i <;> by_cases hv : v = j <;> simp [hu, hv, eq_comm]
  rw [hgft, hgftOp_def, hgfrftOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hten_in :
      signalToTensorEquiv (EuclideanSpace ℂ V') V
          ((signalProductEquiv V' V).symm (productGraphBasis ψ φ (i, j))) =
        tmulH ℂ (ψ i) (φ j) := by
    apply HilbertTensorProduct.ext_inner_right; intro a b
    rw [signalToTensorEquiv_apply, sum_inner]
    simp_rw [inner_tmulH, EuclideanSpace.basisFun_inner]
    rw [PiLp.inner_apply]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    have h1 : (∑ v : V, (∑ u : V', a u * star (ψ i u)) * (b v * star (φ j v))) =
        (∑ u : V', a u * star (ψ i u)) * (∑ v : V, b v * star (φ j v)) := by
      rw [← Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [signalProductEquiv_symm_apply, productGraphBasis_apply, star_mul]
    ring
  change signalProductEquiv V' V ((signalToTensorEquiv (EuclideanSpace ℂ V') V).symm
    (hgfrftTenOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ 1 1
      (signalToTensorEquiv (EuclideanSpace ℂ V') V
        ((signalProductEquiv V' V).symm (productGraphBasis ψ φ (i, j)))))) = _
  rw [hten_in, hgfrftTenOp_def, dfrftOp_one, gfrftOp_one, HilbertTensorProduct.map_tmulH]
  have hψ1 : hilbertTransformOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis
      ψ.toHilbertBasis (ψ i) = EuclideanSpace.basisFun V' ℂ i := by
    simpa using hilbertTransformOp_apply_basis
      (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis i
  have hφ1 : gftGOp φ (φ j) = EuclideanSpace.basisFun V ℂ j := by
    ext v
    rw [gftGOp_apply_apply, EuclideanSpace.basisFun_apply,
      orthonormal_iff_ite.mp φ.orthonormal v j]
    by_cases hv : v = j <;> simp [hv]
  rw [hψ1, hφ1, signalToTensorEquiv_symm_tmulH]
  ext ⟨u, v⟩
  simp only [signalProductEquiv_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hu : i = u <;> by_cases hv : j = v <;> simp [hu, hv, eq_comm]

/-- Example 3 (Rotated product basis identification): under `signalProductEquiv V' V`, the
HGFRFT rotated basis `signalBasis` matches `productGraphBasis (phiRot ψ α) (phiRot φ β)`. -/
theorem example3_signalProductEquiv_signalBasis {V' V : Type*} [Fintype V']
    [Fintype V] [DecidableEq V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (ij : V' × V) :
    signalProductEquiv V' V
        (signalBasis (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ α β ij) =
      productGraphBasis (phiRot ψ α) (phiRot φ β) ij := by
  classical
  ext ⟨u, v⟩
  rw [signalProductEquiv_apply, signalBasis_apply,
    ← EuclideanSpace.basisFun_inner (𝕜 := ℂ) (i := u), inner_basis_signalToTensorEquiv_symm,
    tenBasis_apply, inner_tmulH, ← phiRot_eq_psiRot, EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_inner, productGraphBasis_apply]

/-- Gaussian function `z ↦ exp(-|z|²)` on the complex plane (`bare_jrnl_new_sample4.tex`,
Example 4 `\label{examp4}`). -/
def gaussianComplex (z : ℂ) : ℂ :=
  Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ))

/-- Pointwise norm of `gaussianComplex z` is `Real.exp (-‖z‖ ^ 2)`. -/
theorem norm_gaussianComplex (z : ℂ) : ‖gaussianComplex z‖ = Real.exp (-(‖z‖ ^ 2)) := by
  rw [gaussianComplex, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]

private lemma integral_gaussianComplex_norm_sq :
    ∫ z : ℂ, ‖gaussianComplex z‖ ^ 2 ∂(volume : Measure ℂ) = Real.pi / 2 := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2)
  have heq : (fun z : ℂ ↦ ‖gaussianComplex z‖ ^ 2) =
      fun z ↦ g (Complex.measurableEquivRealProd z) := by
    ext z
    simp only [g, norm_gaussianComplex, Complex.measurableEquivRealProd_apply]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
    congr 1; ring
  rw [heq, hmp.integral_comp' g]
  change (∫ p : ℝ × ℝ, Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2)
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
  rw [integral_prod_mul (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) (fun y : ℝ ↦ Real.exp (-2 * y ^ 2)),
    integral_gaussian (2 : ℝ), Real.mul_self_sqrt (by positivity)]

/-- `gaussianComplex` belongs to `L²(ℂ)` (`MemLp gaussianComplex 2 volume`). -/
theorem memLp_gaussianComplex : MemLp gaussianComplex 2 (volume : Measure ℂ) := by
  have hmeas : AEStronglyMeasurable gaussianComplex (volume : Measure ℂ) := by
    have hcont : Continuous gaussianComplex := by
      unfold gaussianComplex
      fun_prop
    exact hcont.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hmp : MeasurePreserving Complex.measurableEquivRealProd (volume : Measure ℂ)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Complex.volume_preserving_equiv_real_prod
  have hint_real :
      Integrable (fun p : ℝ × ℝ ↦ Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))
  have heq : (fun z : ℂ ↦ ‖gaussianComplex z‖ ^ 2) =
      (fun p : ℝ × ℝ ↦ Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2)) ∘
        Complex.measurableEquivRealProd := by
    ext z
    simp only [Function.comp_apply, norm_gaussianComplex, Complex.measurableEquivRealProd_apply]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
    congr 1; ring
  rw [heq]
  exact hmp.integrable_comp_of_integrable hint_real

/-- The Gaussian function `z ↦ exp(-|z|²)` as an element of `Lp ℂ 2 volume`. -/
def gaussianComplexLp : Lp ℂ 2 (volume : Measure ℂ) :=
  memLp_gaussianComplex.toLp gaussianComplex

/-- Squared `L²(ℂ)` norm of `gaussianComplexLp` equals `π / 2`. -/
theorem norm_sq_gaussianComplexLp : ‖gaussianComplexLp‖ ^ 2 = Real.pi / 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : (fun z : ℂ ↦ ‖(gaussianComplexLp : ℂ → ℂ) z‖ ^ 2) =ᵐ[(volume : Measure ℂ)]
      fun z : ℂ ↦ ‖gaussianComplex z‖ ^ 2 := by
    filter_upwards [memLp_gaussianComplex.coeFn_toLp] with z hz
    exact congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hz
  rw [integral_congr_ae hae, integral_gaussianComplex_norm_sq]

/-- `gaussianComplexLp` is nonzero in `L²(ℂ)`. -/
theorem gaussianComplexLp_ne_zero : gaussianComplexLp ≠ 0 := by
  intro h0
  have hsq := norm_sq_gaussianComplexLp
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [Real.pi_pos]

/-- Example 4 (`\label{examp4}`, `bare_jrnl_new_sample4.tex`, lines 516–528): a vertex-weighted
Gaussian signal in `S(L²(ℂ), G)` has squared norm `(π / 2) * ∑ v, ‖c v‖ ^ 2`, preserved by
`hgfrftOp e ψ φ α β`. -/
theorem example4_gaussianSignal_norm_preserving {V : Type*} [Fintype V] [DecidableEq V] {ιH : Type*}
    (e ψ : HilbertBasis ιH ℂ (Lp ℂ 2 (volume : Measure ℂ)))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (c : V → ℂ) :
    let f : SignalSpace (Lp ℂ 2 (volume : Measure ℂ)) V :=
      WithLp.toLp 2 (fun v : V ↦ c v • gaussianComplexLp)
    ‖hgfrftOp e ψ φ α β f‖ ^ 2 = (Real.pi / 2) * ∑ v : V, ‖c v‖ ^ 2 := by
  intro f
  rw [norm_hgfrftOp_apply]
  simp only [f, PiLp.norm_sq_eq_of_L2, norm_smul, mul_pow, norm_sq_gaussianComplexLp,
    ← Finset.sum_mul, mul_comm]

end Examples

section AppendixAUniqueness

/-- Appendix A (`\label{appendixA}`, `bare_jrnl_new_sample4.tex`, lines 1259–1266):
the principal complex logarithm satisfies `Log(z) = log ‖z‖ + i arg(z)` with `arg(z) ∈ (-π, π]`. -/
theorem principalLog_eq (z : ℂ) :
    Complex.log z = Real.log ‖z‖ + Complex.arg z * Complex.I ∧
      Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := by
  refine ⟨?_, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩⟩
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im]

/-- Principal complex power `z ^ (β : ℂ) = exp(β * Log(z))` for `z ≠ 0`. -/
theorem principalCpow_eq_exp {z : ℂ} (hz : z ≠ 0) (β : ℝ) :
    z ^ (β : ℂ) = Complex.exp ((β : ℂ) * Complex.log z) := by
  rw [Complex.cpow_def_of_ne_zero hz, mul_comm]

/-- Appendix A (`\label{appendixA}`, lines 1263–1265): for a negative real eigenvalue `r < 0`,
`arg(r) = π`, `Log(r) = log |r| + i π`, and `r ^ β = exp(β * (log |r| + i π))`. -/
theorem principalLog_neg_real {r : ℝ} (hr : r < 0) (β : ℝ) :
    Complex.arg (r : ℂ) = Real.pi ∧
      Complex.log (r : ℂ) = Real.log |r| + Real.pi * Complex.I ∧
      (r : ℂ) ^ (β : ℂ) = Complex.exp ((β : ℂ) * (Real.log |r| + Real.pi * Complex.I)) := by
  have harg : Complex.arg (r : ℂ) = Real.pi := Complex.arg_ofReal_of_neg hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hlog : Complex.log (r : ℂ) = Real.log |r| + Real.pi * Complex.I := by
    have h1 := (principalLog_eq (r : ℂ)).1
    rw [harg, Complex.norm_real] at h1
    exact h1
  refine ⟨harg, hlog, ?_⟩
  rw [principalCpow_eq_exp hr0, hlog]

/-- Principal-branch fractional power `Λ^β` of a diagonal matrix `diagonal d`
(`bare_jrnl_new_sample4.tex`, Appendix A `\label{appendixA}`). -/
def diagMatrixPow {V : Type*} [DecidableEq V] (d : V → ℂ) (β : ℝ) : Matrix V V ℂ :=
  Matrix.diagonal (fun j ↦ d j ^ (β : ℂ))

/-- Entry formula for `diagMatrixPow`. -/
@[simp, grind =]
theorem diagMatrixPow_apply {V : Type*} [DecidableEq V] (d : V → ℂ) (β : ℝ) (i j : V) :
    diagMatrixPow d β i j = if i = j then d i ^ (β : ℂ) else 0 := by
  simp [diagMatrixPow, Matrix.diagonal_apply]

/-- Exponential formula `Λ^β = exp(β Log(Λ))` on diagonal entries for nonvanishing eigenvalues. -/
theorem diagMatrixPow_eq_exp {V : Type*} [DecidableEq V] {d : V → ℂ} (hd : ∀ j, d j ≠ 0)
    (β : ℝ) :
    diagMatrixPow d β = Matrix.diagonal (fun j ↦ Complex.exp ((β : ℂ) * Complex.log (d j))) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [principalCpow_eq_exp (hd i)]
  · simp [hij]

/-- Zero-order diagonal matrix fractional power is the identity. -/
theorem diagMatrixPow_zero {V : Type*} [DecidableEq V] (d : V → ℂ) :
    diagMatrixPow d 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- First-order diagonal matrix fractional power recovers `Matrix.diagonal d`. -/
theorem diagMatrixPow_one {V : Type*} [DecidableEq V] (d : V → ℂ) :
    diagMatrixPow d 1 = Matrix.diagonal d := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Semigroup additivity `Λ^{β₁ + β₂} = Λ^{β₁} * Λ^{β₂}` for nonvanishing diagonal entries. -/
theorem diagMatrixPow_add {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℂ}
    (hd : ∀ j, d j ≠ 0) (β₁ β₂ : ℝ) :
    diagMatrixPow d (β₁ + β₂) = diagMatrixPow d β₁ * diagMatrixPow d β₂ := by
  ext i j
  change Matrix.diagonal (fun k ↦ d k ^ ((β₁ + β₂ : ℝ) : ℂ)) i j =
    (Matrix.diagonal (fun k ↦ d k ^ (β₁ : ℂ)) * Matrix.diagonal (fun k ↦ d k ^ (β₂ : ℂ))) i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_add, Complex.cpow_add _ _ (hd i)]
  · simp [hij]

/-- Unitary operator fractional power `U.circlePow hU β` on an eigenvector `v` with eigenvalue
`w : Circle` uses the principal-branch power `(w : ℂ) ^ (β : ℂ) = Circle.exp (β * arg w)`. -/
theorem circlePow_eigenvalue_principal_branch {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (β : ℝ) {v : H} {w : Circle} (hv : U v = (w : ℂ) • v) :
    U.circlePow hU β v = ((w : ℂ) ^ (β : ℂ)) • v ∧
      (w : ℂ) ^ (β : ℂ) = (Circle.exp (β * Complex.arg (w : ℂ)) : ℂ) :=
  ⟨U.circlePow_apply_of_apply_eq_smul hU β hv,
    (ContinuousLinearMap.circlePowSymbol_apply_eq_cpow β w).symm.trans
      (ContinuousLinearMap.circlePowSymbol_apply β w)⟩

end AppendixAUniqueness

section AppendixBSpectralDecomposition

variable {H ιH : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one outer-product operator `u v* : x ↦ ⟪v, x⟫_ℂ • u` on `H`
(`bare_jrnl_new_sample4.tex`, Appendix B `\label{appendixB}`). -/
def rankOneOp (u v : H) : H →L[ℂ] H :=
  (innerSL ℂ v).smulRight u

/-- Pointwise evaluation of `rankOneOp`. -/
@[simp, grind =]
theorem rankOneOp_apply (u v x : H) : rankOneOp u v x = ⟪v, x⟫_ℂ • u := by
  rw [rankOneOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Appendix B (`\label{appendixB}`, lines 1268–1274): if `B` is injective and `ψ i` is an
orthonormal eigenbasis with eigenvalues `lam i`, then every eigenvalue `lam i` is nonzero. -/
theorem eigenvalue_ne_zero_of_injective {B : H →L[ℂ] H} (hB_inj : Function.Injective B)
    (ψ : HilbertBasis ιH ℂ H) (lam : ιH → ℝ)
    (heig : ∀ i : ιH, B (ψ i) = (lam i : ℂ) • ψ i) (i : ιH) :
    lam i ≠ 0 := by
  intro h0
  have hBi : B (ψ i) = 0 := by
    rw [heig i, h0, Complex.ofReal_zero, zero_smul]
  have hψ0 : ψ i = 0 := hB_inj (hBi.trans (map_zero B).symm)
  have hnorm : ‖ψ i‖ = 1 := ψ.orthonormal.1 i
  rw [hψ0, norm_zero] at hnorm
  exact zero_ne_one' ℝ hnorm

/-- Appendix B (`\label{appendixB}`, lines 1270–1274): spectral outer-product series
`B x = ∑' i, (λ_i ψ_i ψ_i*) x` for an operator `B` with orthonormal eigenbasis `ψ`. -/
theorem hasSum_spectral_expansion (B : H →L[ℂ] H) (ψ : HilbertBasis ιH ℂ H) (lam : ιH → ℝ)
    (heig : ∀ i : ιH, B (ψ i) = (lam i : ℂ) • ψ i) (x : H) :
    HasSum (fun i : ιH ↦ ((lam i : ℂ) • rankOneOp (ψ i) (ψ i)) x) (B x) := by
  have hrepr : HasSum (fun i : ιH ↦ ψ.repr x i • ψ i) x := ψ.hasSum_repr x
  have hB : HasSum (fun i : ιH ↦ B (ψ.repr x i • ψ i)) (B x) :=
    hrepr.map B B.continuous
  have hterm : (fun i : ιH ↦ B (ψ.repr x i • ψ i)) =
      (fun i : ιH ↦ ((lam i : ℂ) • rankOneOp (ψ i) (ψ i)) x) := by
    ext i
    change B (ψ.repr x i • ψ i) = (lam i : ℂ) • (rankOneOp (ψ i) (ψ i) x)
    rw [map_smul, heig i, rankOneOp_apply, ψ.repr_apply_apply, smul_smul, smul_smul, mul_comm]
  rwa [hterm] at hB

/-- Appendix B (`\label{appendixB}`, lines 1275–1279): fractional spectral outer-product series
`F_H^α x = ∑' i, (κ_i^α ξ_i ξ_i*) x` in an eigenbasis `ξ` of `hilbertTransformOp e ψ`. -/
theorem hasSum_dfrftOp_spectral_expansion [CompleteSpace H] (e ψ ξ : HilbertBasis ιH ℂ H)
    (κ : ιH → Circle) (hξ : ∀ i : ιH, hilbertTransformOp e ψ (ξ i) = (κ i : ℂ) • ξ i)
    (α : ℝ) (x : H) :
    HasSum (fun i : ιH ↦ (((κ i : ℂ) ^ (α : ℂ)) • rankOneOp (ξ i) (ξ i)) x)
      (dfrftOp e ψ α x) := by
  rw [dfrftOp_def]
  have hs := (hilbertTransformOp e ψ).hasSum_circlePow_hilbertBasis
    (hilbertTransformOp_mem_unitary e ψ) ξ κ hξ α x
  have hterm : (fun i : ιH ↦ (((κ i : ℂ) ^ (α : ℂ)) * ξ.repr x i) • ξ i) =
      (fun i : ιH ↦ (((κ i : ℂ) ^ (α : ℂ)) • rankOneOp (ξ i) (ξ i)) x) := by
    ext i
    change (((κ i : ℂ) ^ (α : ℂ)) * ξ.repr x i) • ξ i =
      ((κ i : ℂ) ^ (α : ℂ)) • (rankOneOp (ξ i) (ξ i) x)
    rw [rankOneOp_apply, ξ.repr_apply_apply, smul_smul]
  rwa [hterm] at hs

end AppendixBSpectralDecomposition

end Papers.arxiv_2403_10527
