module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "The Graph
   Fractional Fourier Transform in Hilbert Space", arXiv:2403.10527 (v4),
   https://arxiv.org/abs/2403.10527. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10527.Defs

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Hilbert Space Graph Fractional Fourier Transform: Fractional Filtering

Sound results and sharp positive repairs for Section IV of Yu Zhang and Bing-Zhao Li,
*"The Graph Fractional Fourier Transform in Hilbert Space"* (`arXiv:2403.10527v4`).

## Main declarations

- Section IV.1: `IsShiftInvariant.isWeaklyShiftInvariant`,
  `isCompactOperator_jointShift`, `fractionalShiftInvariant_of_signalBasis_eigenvectors`,
  `isShiftInvariant_of_isWeaklyShiftInvariant_of_injective_prod`.
- Section IV.2: `convOp`, `hgfrftCoeff_convOp`, `convOp_apply_signalBasis`,
  `norm_convOp_le_sup`, `norm_convOp_le_norm`, `convOp_add`, `convOp_smul`,
  `convOp_apply_add_smul`, `isCompactOperator_convOp`,
  `not_isConvOp_id_of_infiniteDimensional`, `isSignalShiftInvariant_convOp_one_one`.
- Section IV.3: `freqRange`, `IsBandlimited`,
  `bandlimitedSubspace`, `isBandlimited_iff_finite_freqRange`,
  `finiteDimensional_bandlimitedSubspace`, `bandpassOp`, `hasSum_bandpassOp`,
  `hgfrftCoeff_bandpassOp`, `bandpassOp_idempotent`, `adjoint_bandpassOp`,
  `isSignalShiftInvariant_bandpassOp_one_one`, `isConvOp_bandpassOp_iff_finite_inter`.

## Source correspondence

Corresponds to `bare_jrnl_new_sample4.tex`, Section IV
(lines 531–635). Refutations of the unconditioned false statements in Section IV appear in
`Papers/arxiv_2403_10527/Disproofs.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_10527

open Complex InnerProductSpace
open scoped InnerProductSpace TensorProduct

section ShiftInvarianceSection

variable {H ιH V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype V]

/-- Every shift-invariant filter on `SignalTen H V` is weakly shift-invariant
(`bare_jrnl_new_sample4.tex`, Lemma 1 `\label{lem1}`). -/
theorem IsShiftInvariant.isWeaklyShiftInvariant
    {B : H →L[ℂ] H} {A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
    {L : SignalTen H V →L[ℂ] SignalTen H V} (hL : IsShiftInvariant B A L) :
    IsWeaklyShiftInvariant B A L := by
  rw [isShiftInvariant_iff] at hL
  rw [isWeaklyShiftInvariant_iff, jointShift_eq_comp]
  calc
    (shiftH B ∘L shiftG A) ∘L L = shiftH B ∘L (shiftG A ∘L L) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = shiftH B ∘L (L ∘L shiftG A) := by rw [hL.1]
    _ = (shiftH B ∘L L) ∘L shiftG A := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = (L ∘L shiftH B) ∘L shiftG A := by rw [hL.2]
    _ = L ∘L (shiftH B ∘L shiftG A) := ContinuousLinearMap.comp_assoc _ _ _

/-- Signal-space version of `IsShiftInvariant.isWeaklyShiftInvariant`. -/
theorem IsSignalShiftInvariant.isSignalWeaklyShiftInvariant [CompleteSpace H] [DecidableEq V]
    {B : H →L[ℂ] H} {A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}
    {L : SignalSpace H V →L[ℂ] SignalSpace H V} (hL : IsSignalShiftInvariant B A L) :
    IsSignalWeaklyShiftInvariant B A L := by
  rw [isSignalShiftInvariant_iff] at hL
  rw [isSignalWeaklyShiftInvariant_iff]
  exact hL.isWeaklyShiftInvariant

private def tmulHLeftCLM (y : EuclideanSpace ℂ V) : H →L[ℂ] SignalTen H V :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ tmulH ℂ x y
      map_add' := fun x₁ x₂ ↦ tmulH_add_left x₁ x₂ y
      map_smul' := fun c x ↦ tmulH_smul_left c x y }
    ‖y‖
    fun x ↦ by
      change ‖tmulH ℂ x y‖ ≤ ‖y‖ * ‖x‖
      rw [norm_tmulH, mul_comm]

private lemma tmulHLeftCLM_apply (y : EuclideanSpace ℂ V) (x : H) :
    tmulHLeftCLM y x = tmulH ℂ x y := rfl

private lemma tmulHLeftCLM_adjoint_tmulH [CompleteSpace H] (e y : EuclideanSpace ℂ V) (h : H) :
    (tmulHLeftCLM (H := H) e).adjoint (tmulH ℂ h y) = ⟪e, y⟫_ℂ • h := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, tmulHLeftCLM_apply, inner_tmulH,
    inner_smul_right, mul_comm]

private lemma tmulH_finset_sum_right {ι : Type*} (x : H) (s : Finset ι)
    (y : ι → EuclideanSpace ℂ V) :
    tmulH ℂ x (∑ i ∈ s, y i) = ∑ i ∈ s, tmulH ℂ x (y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tmulH_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tmulH_add_right, ih]

/-- If `B` is compact on `H` and `V` is finite, then the joint shift `B ⊗ A` is compact on
`SignalTen H V` (`bare_jrnl_new_sample4.tex`, lines 543–544). -/
theorem isCompactOperator_jointShift [CompleteSpace H]
    {B : H →L[ℂ] H} (hB : IsCompactOperator B)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    IsCompactOperator (jointShift B A) := by
  classical
  let term : V → SignalTen H V →L[ℂ] SignalTen H V := fun v ↦
    tmulHLeftCLM (A (EuclideanSpace.basisFun V ℂ v)) ∘L B ∘L
      (tmulHLeftCLM (EuclideanSpace.basisFun V ℂ v)).adjoint
  have hsum : jointShift B A = ∑ v : V, term v := by
    apply HilbertTensorProduct.ext
    intro x y
    rw [jointShift_def, HilbertTensorProduct.map_tmulH]
    have hy : y = ∑ v : V,
        ⟪EuclideanSpace.basisFun V ℂ v, y⟫_ℂ • EuclideanSpace.basisFun V ℂ v := by
      simpa only [EuclideanSpace.basisFun_inner] using
        ((EuclideanSpace.basisFun V ℂ).sum_repr' y).symm
    have hmap : A y = ∑ v : V,
        ⟪EuclideanSpace.basisFun V ℂ v, y⟫_ℂ • A (EuclideanSpace.basisFun V ℂ v) := by
      conv_lhs => rw [hy]
      simp only [map_sum, map_smul]
    rw [hmap, tmulH_finset_sum_right]
    have hsum_apply :
        (∑ v : V, term v) (tmulH ℂ x y) = ∑ v : V, term v (tmulH ℂ x y) := by
      simp only [sum_apply]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [term, ContinuousLinearMap.comp_apply, tmulHLeftCLM_adjoint_tmulH,
      tmulHLeftCLM_apply, map_smul, tmulH_smul_right]
  rw [hsum]
  refine Finset.sum_induction term (fun T ↦ IsCompactOperator T)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) isCompactOperator_zero fun v _ ↦ ?_
  have h1 : IsCompactOperator
      (B ∘L (tmulHLeftCLM (EuclideanSpace.basisFun V ℂ v)).adjoint) :=
    hB.comp_clm _
  change IsCompactOperator
    (⇑(tmulHLeftCLM (A (EuclideanSpace.basisFun V ℂ v))) ∘
      ⇑(B ∘L (tmulHLeftCLM (EuclideanSpace.basisFun V ℂ v)).adjoint))
  exact h1.clm_comp _

private lemma dfrftOp_sub_one_psiRot [CompleteSpace H] (e ψ : HilbertBasis ιH ℂ H)
    (α : ℝ) (i : ιH) :
    dfrftOp e ψ (α - 1) (psiRot e ψ α i) = ψ i := by
  rw [psiRot_apply, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← dfrftOp_add]
  have harg : α - 1 + -α = -1 := by ring
  rw [harg, ← psiRot_apply, psiRot_one_apply]

private lemma dfrftOp_one_sub_psi [CompleteSpace H] (e ψ : HilbertBasis ιH ℂ H)
    (α : ℝ) (i : ιH) :
    dfrftOp e ψ (1 - α) (ψ i) = psiRot e ψ α i := by
  rw [← psiRot_one_apply (e := e), psiRot_apply, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← dfrftOp_add]
  have harg : 1 - α + -1 = -α := by ring
  rw [harg, ← psiRot_apply]

private lemma gfrftOp_sub_one_phiRot (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (β : ℝ) (j : V) :
    gfrftOp φ (β - 1) (phiRot φ β j) = φ j := by
  rw [phiRot_apply, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← gfrftOp_add]
  have harg : β - 1 + -β = -1 := by ring
  rw [harg, ← phiRot_apply, phiRot_one_apply]

private lemma gfrftOp_one_sub_phi (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (β : ℝ) (j : V) :
    gfrftOp φ (1 - β) (φ j) = phiRot φ β j := by
  rw [← phiRot_one_apply (φ := φ), phiRot_apply, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← gfrftOp_add]
  have harg : 1 - β + -1 = -β := by ring
  rw [harg, ← phiRot_apply]

private lemma tenBasis_ext_clm [CompleteSpace H]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    {T₁ T₂ : SignalTen H V →L[ℂ] SignalTen H V}
    (h : ∀ ij : ιH × V, T₁ (tenBasis e ψ φ α β ij) = T₂ (tenBasis e ψ φ α β ij)) :
    T₁ = T₂ := by
  apply ContinuousLinearMap.ext
  intro z
  have h1 := (tenBasis e ψ φ α β).hasSum_repr z
  have hT₁ : HasSum (fun ij ↦ ((tenBasis e ψ φ α β).repr z ij) • T₁ (tenBasis e ψ φ α β ij))
      (T₁ z) := by
    convert h1.map T₁ T₁.continuous
    simp
  have hT₂ : HasSum (fun ij ↦ ((tenBasis e ψ φ α β).repr z ij) • T₂ (tenBasis e ψ φ α β ij))
      (T₂ z) := by
    convert h1.map T₂ T₂.continuous
    simp
  simp_rw [h] at hT₁
  exact hT₁.unique hT₂

/-- Sharp positive repair of Theorem 2(1) (`bare_jrnl_new_sample4.tex`, line 560):
if every rotated basis element `signalBasis e ψ φ α β ij` is an eigenvector of `L`, then `L` is
shift-invariant with respect to the rotated shift operators
`B_α = F_H^{1-α} B F_H^{α-1}` and `A_β = F_G^{1-β} A F_G^{β-1}`, and in particular at
`(α, β) = (1, 1)` `L` is shift-invariant with respect to `(B, A)`. -/
theorem fractionalShiftInvariant_of_signalBasis_eigenvectors [CompleteSpace H] [DecidableEq V]
    (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (B : H →L[ℂ] H) (lamB : ιH → ℝ) (hB : ∀ i, B (ψ i) = (lamB i : ℂ) • ψ i)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ)
    (hA : ∀ j, A (φ j) = (lamA j : ℂ) • φ j)
    (α β : ℝ) (L : SignalSpace H V →L[ℂ] SignalSpace H V)
    (hL : ∀ ij : ιH × V, ∃ μ : ℂ, L (signalBasis e ψ φ α β ij) = μ • signalBasis e ψ φ α β ij) :
    IsSignalShiftInvariant
      (dfrftOp e ψ (1 - α) ∘L B ∘L dfrftOp e ψ (α - 1))
      (gfrftOp φ (1 - β) ∘L A ∘L gfrftOp φ (β - 1)) L ∧
      (α = 1 → β = 1 → IsSignalShiftInvariant B A L) := by
  let Bα := dfrftOp e ψ (1 - α) ∘L B ∘L dfrftOp e ψ (α - 1)
  let Aβ := gfrftOp φ (1 - β) ∘L A ∘L gfrftOp φ (β - 1)
  have hBα_eig : ∀ i : ιH, Bα (psiRot e ψ α i) = (lamB i : ℂ) • psiRot e ψ α i := by
    intro i
    simp only [Bα, ContinuousLinearMap.comp_apply, dfrftOp_sub_one_psiRot, hB, map_smul,
      dfrftOp_one_sub_psi]
  have hAβ_eig : ∀ j : V, Aβ (phiRot φ β j) = (lamA j : ℂ) • phiRot φ β j := by
    intro j
    simp only [Aβ, ContinuousLinearMap.comp_apply, gfrftOp_sub_one_phiRot, hA, map_smul,
      gfrftOp_one_sub_phi]
  have hTenL : ∀ ij : ιH × V,
      ∃ μ : ℂ, signalToTensorOp L (tenBasis e ψ φ α β ij) = μ • tenBasis e ψ φ α β ij := by
    intro ij
    rcases hL ij with ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    rw [signalToTensorOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change signalToTensorEquiv H V (L ((signalToTensorEquiv H V).symm (tenBasis e ψ φ α β ij))) = _
    rw [← signalBasis_apply, hμ, map_smul, signalBasis_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hinv : IsSignalShiftInvariant Bα Aβ L := by
    rw [isSignalShiftInvariant_iff, isShiftInvariant_iff]
    refine ⟨tenBasis_ext_clm e ψ φ α β fun ij ↦ ?_, tenBasis_ext_clm e ψ φ α β fun ij ↦ ?_⟩
    · rcases hTenL ij with ⟨μ, hμ⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hμ, map_smul,
        tenBasis_apply, shiftG_def, HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply,
        hAβ_eig, tmulH_smul_right, smul_smul, ← tenBasis_apply, map_smul]
      conv_rhs => rw [hμ]
      rw [smul_smul, mul_comm]
    · rcases hTenL ij with ⟨μ, hμ⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hμ, map_smul,
        tenBasis_apply, shiftH_def, HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply,
        hBα_eig, tmulH_smul_left, smul_smul, ← tenBasis_apply, map_smul]
      conv_rhs => rw [hμ]
      rw [smul_smul, mul_comm]
  refine ⟨hinv, ?_⟩
  rintro rfl rfl
  have hB1 : Bα = B := by
    simp only [Bα, sub_self, dfrftOp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hA1 : Aβ = A := by
    simp only [Aβ, sub_self, gfrftOp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rwa [hB1, hA1] at hinv

/-- Sharp positive repair of Theorem 2(2) (`bare_jrnl_new_sample4.tex`, line 561):
when the joint spectral map `(i, j) ↦ lamB i * lamA j` is injective, every weakly shift-invariant
filter is shift-invariant. -/
theorem isShiftInvariant_of_isWeaklyShiftInvariant_of_injective_prod
    (ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (B : H →L[ℂ] H) (lamB : ιH → ℝ) (hB : ∀ i, B (ψ i) = (lamB i : ℂ) • ψ i)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ)
    (hA : ∀ j, A (φ j) = (lamA j : ℂ) • φ j)
    (hinj : Function.Injective (fun ij : ιH × V ↦ lamB ij.1 * lamA ij.2))
    (L : SignalTen H V →L[ℂ] SignalTen H V) (hL : IsWeaklyShiftInvariant B A L) :
    IsShiftInvariant B A L := by
  classical
  rw [isWeaklyShiftInvariant_iff] at hL
  let b : HilbertBasis (ιH × V) ℂ (SignalTen H V) :=
    ψ.hilbertTensorProduct φ.toHilbertBasis
  have hb_apply (ij : ιH × V) : b ij = tmulH ℂ (ψ ij.1) (φ ij.2) := by
    rw [HilbertBasis.hilbertTensorProduct_apply', OrthonormalBasis.coe_toHilbertBasis]
  have hjoint_eig (ij : ιH × V) :
      jointShift B A (b ij) = ((lamB ij.1 * lamA ij.2 : ℝ) : ℂ) • b ij := by
    rw [hb_apply, jointShift_def, HilbertTensorProduct.map_tmulH, hB, hA,
      tmulH_smul_left, tmulH_smul_right, smul_smul, Complex.ofReal_mul]
  have hjoint_adj (kl : ιH × V) :
      (jointShift B A).adjoint (b kl) = ((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl := by
    apply ext_inner_right ℂ
    intro z
    have h1 := b.hasSum_repr z
    have hLhs : HasSum
        (fun mn ↦ b.repr z mn * ⟪(jointShift B A).adjoint (b kl), b mn⟫_ℂ)
        ⟪(jointShift B A).adjoint (b kl), z⟫_ℂ := by
      convert h1.map (innerSL ℂ ((jointShift B A).adjoint (b kl)))
        (innerSL ℂ ((jointShift B A).adjoint (b kl))).continuous
      · simp [inner_smul_right]
      · rfl
    have hRhs : HasSum
        (fun mn ↦ b.repr z mn * ⟪((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl, b mn⟫_ℂ)
        ⟪((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl, z⟫_ℂ := by
      convert h1.map (innerSL ℂ (((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl))
        (innerSL ℂ (((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl)).continuous
      · simp [inner_smul_right, inner_smul_left]; ring
      · rfl
    have heq : ∀ mn : ιH × V,
        ⟪(jointShift B A).adjoint (b kl), b mn⟫_ℂ =
          ⟪((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) • b kl, b mn⟫_ℂ := by
      intro mn
      rw [ContinuousLinearMap.adjoint_inner_left, hjoint_eig mn, inner_smul_right,
        inner_smul_left, Complex.conj_ofReal,
        orthonormal_iff_ite.mp b.orthonormal kl mn]
      split_ifs with hkm
      · subst hkm; simp
      · simp
    simp_rw [heq] at hLhs
    exact hLhs.unique hRhs
  have hL_eig : ∀ ij : ιH × V, L (b ij) = ⟪b ij, L (b ij)⟫_ℂ • b ij := by
    intro ij
    have hcomm : jointShift B A (L (b ij)) = L (jointShift B A (b ij)) :=
      congrArg (fun T : SignalTen H V →L[ℂ] SignalTen H V ↦ T (b ij)) hL
    have horth : ∀ kl : ιH × V, kl ≠ ij → b.repr (L (b ij)) kl = 0 := by
      intro kl hne
      rw [HilbertBasis.repr_apply_apply]
      have h1 : ⟪b kl, jointShift B A (L (b ij))⟫_ℂ = ⟪b kl, L (jointShift B A (b ij))⟫_ℂ :=
        congrArg (inner ℂ (b kl)) hcomm
      rw [← ContinuousLinearMap.adjoint_inner_left, hjoint_adj kl, inner_smul_left,
        Complex.conj_ofReal, hjoint_eig ij, map_smul, inner_smul_right] at h1
      have hne_val : ((lamB kl.1 * lamA kl.2 : ℝ) : ℂ) ≠ ((lamB ij.1 * lamA ij.2 : ℝ) : ℂ) := by
        intro hcast
        exact hne (hinj (Complex.ofReal_injective hcast))
      exact mul_left_cancel₀ (sub_ne_zero.mpr hne_val) (by linear_combination h1)
    have hrepr : b.repr (L (b ij)) = lp.single 2 ij ⟪b ij, L (b ij)⟫_ℂ := by
      ext kl
      by_cases hkl : kl = ij
      · subst hkl
        rw [HilbertBasis.repr_apply_apply, lp.single_apply, Pi.single_eq_same]
      · rw [horth kl hkl, lp.single_apply, Pi.single_eq_of_ne hkl]
    have hsymm := congrArg b.repr.symm hrepr
    have hsingle : lp.single 2 ij ⟪b ij, L (b ij)⟫_ℂ = ⟪b ij, L (b ij)⟫_ℂ • b.repr (b ij) := by
      ext kl
      rw [HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, lp.single_apply]
      by_cases hkl : kl = ij
      · subst hkl; simp
      · simp [hkl]
    rw [hsingle, map_smul, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at hsymm
    exact hsymm
  have hb_ext : ∀ {T₁ T₂ : SignalTen H V →L[ℂ] SignalTen H V},
      (∀ ij : ιH × V, T₁ (b ij) = T₂ (b ij)) → T₁ = T₂ := by
    intro T₁ T₂ h
    apply ContinuousLinearMap.ext
    intro z
    have h1 := b.hasSum_repr z
    have hT₁ : HasSum (fun ij ↦ b.repr z ij • T₁ (b ij)) (T₁ z) := by
      convert h1.map T₁ T₁.continuous
      simp
    have hT₂ : HasSum (fun ij ↦ b.repr z ij • T₂ (b ij)) (T₂ z) := by
      convert h1.map T₂ T₂.continuous
      simp
    simp_rw [h] at hT₁
    exact hT₁.unique hT₂
  rw [isShiftInvariant_iff]
  refine ⟨hb_ext fun ij ↦ ?_, hb_ext fun ij ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_eig ij, map_smul,
      hb_apply, shiftG_def, HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply, hA,
      tmulH_smul_right, smul_smul, ← hb_apply, map_smul]
    conv_rhs => rw [hL_eig ij]
    rw [smul_smul, mul_comm]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL_eig ij, map_smul,
      hb_apply, shiftH_def, HilbertTensorProduct.map_tmulH, ContinuousLinearMap.id_apply, hB,
      tmulH_smul_left, smul_smul, ← hb_apply, map_smul]
    conv_rhs => rw [hL_eig ij]
    rw [smul_smul, mul_comm]

end ShiftInvarianceSection

section ConvolutionSection

variable {H ιH V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V]

private lemma signalBasis_repr_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (ij : ιH × V) :
    (signalBasis e ψ φ α β).repr f ij = hgfrftCoeff e ψ φ α β f ij := by
  rw [HilbertBasis.repr_apply_apply, signalBasis_apply,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    tenBasis_apply, hgfrftCoeff_def]

private lemma norm_hgfrftCoeff_le_norm (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) (ij : ιH × V) :
    ‖hgfrftCoeff e ψ φ α β g ij‖ ≤ ‖g‖ := by
  rw [hgfrftCoeff_def, ← tenBasis_apply]
  calc
    ‖⟪tenBasis e ψ φ α β ij, signalToTensorEquiv H V g⟫_ℂ‖
      ≤ ‖tenBasis e ψ φ α β ij‖ * ‖signalToTensorEquiv H V g‖ := norm_inner_le_norm _ _
    _ = 1 * ‖g‖ := by
        rw [(tenBasis e ψ φ α β).orthonormal.1 ij, LinearIsometryEquiv.norm_map]
    _ = ‖g‖ := one_mul _

private def convSymbol (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) : lp (fun _ : ιH × V ↦ ℂ) ⊤ :=
  ⟨fun ij ↦ hgfrftCoeff e ψ φ α β g ij,
    memℓp_infty_iff.mpr ⟨‖g‖, by
      rintro _ ⟨ij, rfl⟩
      exact norm_hgfrftCoeff_le_norm e ψ φ α β g ij⟩⟩

private lemma convSymbol_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) (ij : ιH × V) :
    convSymbol e ψ φ α β g ij = hgfrftCoeff e ψ φ α β g ij := rfl

/-- Fractional-order convolution filter `g ∗ · : S(H, G) →L[ℂ] S(H, G)` multiplying HGFRFT
coefficients by `F_g^{α,β}` (`bare_jrnl_new_sample4.tex`, Section IV.2, Eq. (576)). -/
def convOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) : SignalSpace H V →L[ℂ] SignalSpace H V :=
  ((signalBasis e ψ φ α β).repr.symm :
      lp (fun _ : ιH × V ↦ ℂ) 2 →L[ℂ] SignalSpace H V) ∘L
    lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g) ∘L
    ((signalBasis e ψ φ α β).repr :
      SignalSpace H V →L[ℂ] lp (fun _ : ιH × V ↦ ℂ) 2)

/-- Spectral action of `convOp` (`bare_jrnl_new_sample4.tex`, Eq. (576)):
`F_{g ∗ f}^{α,β}(i, j) = F_g^{α,β}(i, j) · F_f^{α,β}(i, j)`. -/
@[grind =]
theorem hgfrftCoeff_convOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ α β (convOp e ψ φ α β g f) ij =
      hgfrftCoeff e ψ φ α β g ij * hgfrftCoeff e ψ φ α β f ij := by
  rw [← signalBasis_repr_apply, convOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change (signalBasis e ψ φ α β).repr ((signalBasis e ψ φ α β).repr.symm
    (lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)
      ((signalBasis e ψ φ α β).repr f))) ij = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply, convSymbol_apply]
  have hrepr : ((signalBasis e ψ φ α β).repr f) ij = hgfrftCoeff e ψ φ α β f ij :=
    signalBasis_repr_apply e ψ φ α β f ij
  change hgfrftCoeff e ψ φ α β g ij * ((signalBasis e ψ φ α β).repr f) ij = _
  rw [hrepr]

/-- Every rotated basis element `ψ_i^α ⊗ φ_j^β` is an eigenvector of `g ∗ ·` with eigenvalue
`F_g^{α,β}(i, j)` (`bare_jrnl_new_sample4.tex`, line 586). -/
@[grind =]
theorem convOp_apply_signalBasis (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) (ij : ιH × V) :
    convOp e ψ φ α β g (signalBasis e ψ φ α β ij) =
      hgfrftCoeff e ψ φ α β g ij • signalBasis e ψ φ α β ij := by
  classical
  apply (signalBasis e ψ φ α β).repr.injective
  ext kl
  have hL : (signalBasis e ψ φ α β).repr
      (convOp e ψ φ α β g (signalBasis e ψ φ α β ij)) kl =
      hgfrftCoeff e ψ φ α β g kl *
        (signalBasis e ψ φ α β).repr (signalBasis e ψ φ α β ij) kl := by
    rw [signalBasis_repr_apply, hgfrftCoeff_convOp, signalBasis_repr_apply]
  rw [hL, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
    lp.single_apply]
  by_cases hkl : kl = ij
  · subst hkl; simp
  · simp [hkl]

/-- Operator-norm bound by the spectral supremum (`bare_jrnl_new_sample4.tex`, line 580):
`‖g ∗ ·‖ ≤ ⨆ ij, ‖F_g^{α,β}(ij)‖`. -/
theorem norm_convOp_le_sup (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) :
    ‖convOp e ψ φ α β g‖ ≤ ⨆ ij : ιH × V, ‖hgfrftCoeff e ψ φ α β g ij‖ := by
  have h1 : ‖convOp e ψ φ α β g‖ ≤ ‖lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [convOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ‖(signalBasis e ψ φ α β).repr.symm
        (lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)
          ((signalBasis e ψ φ α β).repr f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    calc
      ‖lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g) ((signalBasis e ψ φ α β).repr f)‖
        ≤ ‖lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)‖ *
            ‖(signalBasis e ψ φ α β).repr f‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)‖ * ‖f‖ := by
            rw [LinearIsometryEquiv.norm_map]
  rw [lp.norm_diagonalCLM] at h1
  refine h1.trans (lp.norm_le_of_forall_le
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun ij ↦ ?_)
  rw [convSymbol_apply]
  exact le_ciSup ⟨‖g‖, by rintro _ ⟨kl, rfl⟩; exact norm_hgfrftCoeff_le_norm e ψ φ α β g kl⟩ ij

/-- Operator-norm bound by `‖g‖`: `‖g ∗ ·‖ ≤ ‖g‖`. -/
theorem norm_convOp_le_norm (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) :
    ‖convOp e ψ φ α β g‖ ≤ ‖g‖ := by
  refine (norm_convOp_le_sup e ψ φ α β g).trans ?_
  by_cases hne : Nonempty (ιH × V)
  · exact ciSup_le fun ij ↦ norm_hgfrftCoeff_le_norm e ψ φ α β g ij
  · rw [not_nonempty_iff] at hne
    simp [norm_nonneg g]

/-- Additivity of `convOp` in the filter kernel `g`. -/
theorem convOp_add (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g₁ g₂ : SignalSpace H V) :
    convOp e ψ φ α β (g₁ + g₂) = convOp e ψ φ α β g₁ + convOp e ψ φ α β g₂ := by
  have hsym : convSymbol e ψ φ α β (g₁ + g₂) =
      convSymbol e ψ φ α β g₁ + convSymbol e ψ φ α β g₂ := by
    ext ij
    simp only [convSymbol_apply, lp.coeFn_add, Pi.add_apply, hgfrftCoeff_def, map_add,
      inner_add_right]
  apply ContinuousLinearMap.ext
  intro f
  simp only [convOp, hsym, lp.diagonalCLM_add, ContinuousLinearMap.comp_apply,
    FunLike.coe_add, Pi.add_apply, map_add]

/-- Scalar homogeneity of `convOp` in the filter kernel `g`. -/
theorem convOp_smul (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (c : ℂ) (g : SignalSpace H V) :
    convOp e ψ φ α β (c • g) = c • convOp e ψ φ α β g := by
  have hsym : convSymbol e ψ φ α β (c • g) = c • convSymbol e ψ φ α β g := by
    ext ij
    simp only [convSymbol_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hgfrftCoeff_def,
      map_smul, inner_smul_right]
  apply ContinuousLinearMap.ext
  intro f
  simp only [convOp, hsym, lp.diagonalCLM_smul, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, map_smul]

/-- Linearity of `g ∗ (c • f + h) = c • (g ∗ f) + g ∗ h`
(`bare_jrnl_new_sample4.tex`, Eq. (582)). -/
theorem convOp_apply_add_smul (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g f h : SignalSpace H V) (c : ℂ) :
    convOp e ψ φ α β g (c • f + h) =
      c • convOp e ψ φ α β g f + convOp e ψ φ α β g h := by
  rw [map_add, map_smul]

/-- Every fractional-order convolution filter `g ∗ ·` is a compact operator
(`bare_jrnl_new_sample4.tex`, line 586). -/
theorem isCompactOperator_convOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) :
    IsCompactOperator (convOp e ψ φ α β g) := by
  have hsum : Summable (fun ij : ιH × V ↦ ‖convSymbol e ψ φ α β g ij‖ ^ 2) :=
    summable_norm_sq_hgfrftCoeff e ψ φ α β g
  have htend_sq :
      Filter.Tendsto (fun ij : ιH × V ↦ ‖convSymbol e ψ φ α β g ij‖ ^ 2)
        Filter.cofinite (nhds 0) :=
    hsum.tendsto_cofinite_zero
  have htend :
      Filter.Tendsto (fun ij : ιH × V ↦ ‖convSymbol e ψ φ α β g ij‖)
        Filter.cofinite (nhds 0) := by
    rw [Metric.tendsto_nhds] at htend_sq ⊢
    intro ε hε
    filter_upwards [htend_sq (ε ^ 2) (sq_pos_of_pos hε)] with ij hij
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hij
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (convSymbol e ψ φ α β g ij)]
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g)) :=
    lp.isCompactOperator_diagonalCLM (convSymbol e ψ φ α β g) htend
  have h1 : IsCompactOperator
      (lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g) ∘L
        ((signalBasis e ψ φ α β).repr : SignalSpace H V →L[ℂ] lp (fun _ : ιH × V ↦ ℂ) 2)) :=
    hdiag.comp_clm _
  change IsCompactOperator
    (⇑((signalBasis e ψ φ α β).repr.symm :
        lp (fun _ : ιH × V ↦ ℂ) 2 →L[ℂ] SignalSpace H V) ∘
      ⇑(lp.diagonalCLM (p := 2) (convSymbol e ψ φ α β g) ∘L
        ((signalBasis e ψ φ α β).repr : SignalSpace H V →L[ℂ] lp (fun _ : ιH × V ↦ ℂ) 2)))
  exact h1.clm_comp _

/-- When `H` is infinite-dimensional and `V` is nonempty, the identity operator on `S(H, G)` is
noncompact and hence is not a convolution filter (`bare_jrnl_new_sample4.tex`, line 588). -/
theorem not_isConvOp_id_of_infiniteDimensional [Nonempty V]
    (hinf : ¬ FiniteDimensional ℂ H)
    (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (g : SignalSpace H V) :
    convOp e ψ φ α β g ≠ ContinuousLinearMap.id ℂ (SignalSpace H V) := by
  intro hid
  have hcomp : IsCompactOperator (ContinuousLinearMap.id ℂ (SignalSpace H V)) := by
    rw [← hid]
    exact isCompactOperator_convOp e ψ φ α β g
  have hfin : FiniteDimensional ℂ (SignalSpace H V) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := SignalSpace H V)).mp hcomp
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let incl : H →ₗ[ℂ] SignalSpace H V :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun v : V ↦ if v = v₀ then x else 0)
      map_add' := fun x y ↦ by
        ext v
        change (if v = v₀ then x + y else 0) = (if v = v₀ then x else 0) + (if v = v₀ then y else 0)
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext v
        change (if v = v₀ then c • x else 0) = c • (if v = v₀ then x else 0)
        split_ifs <;> simp }
  have hinj : Function.Injective incl := by
    intro x y hxy
    have h0 := congrArg (fun f : SignalSpace H V ↦ f v₀) hxy
    simpa [incl] using h0
  exact hinf (FiniteDimensional.of_injective incl hinj)

/-- At `(α, β) = (1, 1)`, every convolution filter `convOp e ψ φ 1 1 g` is shift-invariant. -/
theorem isSignalShiftInvariant_convOp_one_one (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (B : H →L[ℂ] H) (lamB : ιH → ℝ) (hB : ∀ i, B (ψ i) = (lamB i : ℂ) • ψ i)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ)
    (hA : ∀ j, A (φ j) = (lamA j : ℂ) • φ j)
    (g : SignalSpace H V) :
    IsSignalShiftInvariant B A (convOp e ψ φ 1 1 g) :=
  (fractionalShiftInvariant_of_signalBasis_eigenvectors e ψ φ B lamB hB A lamA hA 1 1
    (convOp e ψ φ 1 1 g)
    fun ij ↦ ⟨hgfrftCoeff e ψ φ 1 1 g ij, convOp_apply_signalBasis e ψ φ 1 1 g ij⟩).2 rfl rfl

end ConvolutionSection

section BandlimitedSection

variable {H ιH V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype V] [DecidableEq V]

/-- Joint spectral frequency range `{ ((lamB i)⁻¹, lamA j) | F_f^{α,β}(i, j) ≠ 0 } ⊆ ℝ × ℝ`
(`bare_jrnl_new_sample4.tex`, Definition 2 `\label{defn2}`, lines 593–601). -/
def freqRange (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (f : SignalSpace H V) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ ij : ιH × V,
    p = ((lamB ij.1)⁻¹, lamA ij.2) ∧ hgfrftCoeff e ψ φ α β f ij ≠ 0 }

/-- Membership characterization for `freqRange`. -/
@[simp, grind =]
theorem mem_freqRange_iff (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (f : SignalSpace H V) (p : ℝ × ℝ) :
    p ∈ freqRange e ψ φ α β lamB lamA f ↔
      ∃ ij : ιH × V, p = ((lamB ij.1)⁻¹, lamA ij.2) ∧ hgfrftCoeff e ψ φ α β f ij ≠ 0 :=
  Iff.rfl

/-- A signal `f ∈ S(H, G)` is `(α, β)`-bandlimited if its frequency range is bounded in `ℝ × ℝ`
(`bare_jrnl_new_sample4.tex`, line 604). -/
def IsBandlimited (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (f : SignalSpace H V) : Prop :=
  Bornology.IsBounded (freqRange e ψ φ α β lamB lamA f)

/-- Unfolding lemma for `IsBandlimited`. -/
@[simp, grind =]
theorem isBandlimited_iff (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (f : SignalSpace H V) :
    IsBandlimited e ψ φ α β lamB lamA f ↔ Bornology.IsBounded (freqRange e ψ φ α β lamB lamA f) :=
  Iff.rfl

/-- Subspace `S_K(H, G)` of signals whose `(α, β)`-frequency range is contained in `K ⊆ ℝ × ℝ`
(`bare_jrnl_new_sample4.tex`, line 604). -/
def bandlimitedSubspace (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) : Submodule ℂ (SignalSpace H V) where
  carrier := { f : SignalSpace H V | freqRange e ψ φ α β lamB lamA f ⊆ K }
  zero_mem' := by
    rintro p ⟨ij, _, hne⟩
    simp [hgfrftCoeff_def] at hne
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rintro p ⟨ij, rfl, hne⟩
    have hadd : hgfrftCoeff e ψ φ α β (f₁ + f₂) ij =
        hgfrftCoeff e ψ φ α β f₁ ij + hgfrftCoeff e ψ φ α β f₂ ij := by
      rw [hgfrftCoeff_def, hgfrftCoeff_def, hgfrftCoeff_def, map_add, inner_add_right]
    rw [hadd] at hne
    by_cases h1 : hgfrftCoeff e ψ φ α β f₁ ij = 0
    · have h2 : hgfrftCoeff e ψ φ α β f₂ ij ≠ 0 := fun h2' ↦ hne (by rw [h1, h2', add_zero])
      exact hf₂ ⟨ij, rfl, h2⟩
    · exact hf₁ ⟨ij, rfl, h1⟩
  smul_mem' c {f} hf := by
    rintro p ⟨ij, rfl, hne⟩
    have hsmul : hgfrftCoeff e ψ φ α β (c • f) ij = c * hgfrftCoeff e ψ φ α β f ij := by
      rw [hgfrftCoeff_def, hgfrftCoeff_def, map_smul, inner_smul_right]
    rw [hsmul, mul_ne_zero_iff] at hne
    exact hf ⟨ij, rfl, hne.2⟩

/-- Membership characterization for `bandlimitedSubspace`. -/
@[simp, grind =]
theorem mem_bandlimitedSubspace_iff (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) (f : SignalSpace H V) :
    f ∈ bandlimitedSubspace e ψ φ α β lamB lamA K ↔ freqRange e ψ φ α β lamB lamA f ⊆ K :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] in
private lemma finite_preimage_freq_of_isBounded [Finite V]
    (lamB : ιH → ℝ) (hB_compact : ∀ c : ℝ, 0 < c → { i : ιH | c ≤ |lamB i| }.Finite)
    (hB_inj : ∀ i : ιH, lamB i ≠ 0) (lamA : V → ℝ)
    {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    { ij : ιH × V | ((lamB ij.1)⁻¹, lamA ij.2) ∈ K }.Finite := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ × ℝ)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hI : { i : ιH | R'⁻¹ ≤ |lamB i| }.Finite := hB_compact R'⁻¹ (inv_pos.mpr hR')
  refine (hI.prod (Set.toFinite (Set.univ : Set V))).subset ?_
  rintro ⟨i, j⟩ hij
  refine ⟨?_, Set.mem_univ j⟩
  have hball : dist ((lamB i)⁻¹, lamA j) (0, 0) ≤ R := hR hij
  rw [Prod.dist_eq, max_le_iff, dist_zero_right] at hball
  have hfst : |(lamB i)⁻¹| ≤ R' :=
    (Real.norm_eq_abs _ ▸ hball.1).trans (le_max_left R 1)
  rw [abs_inv] at hfst
  have hpos : 0 < |lamB i| := abs_pos.mpr (hB_inj i)
  exact (inv_le_comm₀ hpos hR').mp hfst

/-- Lemma 2(1) (`bare_jrnl_new_sample4.tex`, line 610):
under compactness and injectivity of `B`, a signal is `(α, β)`-bandlimited if and only if its
frequency range is finite. -/
theorem isBandlimited_iff_finite_freqRange (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (hB_compact : ∀ c : ℝ, 0 < c → { i : ιH | c ≤ |lamB i| }.Finite)
    (hB_inj : ∀ i : ιH, lamB i ≠ 0) (lamA : V → ℝ) (f : SignalSpace H V) :
    IsBandlimited e ψ φ α β lamB lamA f ↔ (freqRange e ψ φ α β lamB lamA f).Finite := by
  constructor
  · intro hbl
    have hpre := finite_preimage_freq_of_isBounded lamB hB_compact hB_inj lamA hbl
    refine (hpre.image (fun ij : ιH × V ↦ ((lamB ij.1)⁻¹, lamA ij.2))).subset ?_
    rintro p ⟨ij, rfl, hne⟩
    exact ⟨ij, ⟨ij, rfl, hne⟩, rfl⟩
  · exact Set.Finite.isBounded

/-- Lemma 2(2) (`bare_jrnl_new_sample4.tex`, line 611):
under compactness and injectivity of `B`, for any bounded set `K ⊆ ℝ × ℝ`, the bandlimited
subspace `S_K(H, G)` is finite-dimensional. -/
theorem finiteDimensional_bandlimitedSubspace (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (hB_compact : ∀ c : ℝ, 0 < c → { i : ιH | c ≤ |lamB i| }.Finite)
    (hB_inj : ∀ i : ιH, lamB i ≠ 0) (lamA : V → ℝ)
    {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    FiniteDimensional ℂ (bandlimitedSubspace e ψ φ α β lamB lamA K) := by
  classical
  have hS : { ij : ιH × V | ((lamB ij.1)⁻¹, lamA ij.2) ∈ K }.Finite :=
    finite_preimage_freq_of_isBounded lamB hB_compact hB_inj lamA hK
  let s : Finset (ιH × V) := hS.toFinset
  have hsub : bandlimitedSubspace e ψ φ α β lamB lamA K ≤
      Submodule.span ℂ ((signalBasis e ψ φ α β) '' (s : Set (ιH × V))) := by
    intro f hf
    have hcoeff_zero : ∀ ij : ιH × V, ij ∉ s → hgfrftCoeff e ψ φ α β f ij = 0 := by
      intro ij hij
      by_contra hne
      have hmem : ((lamB ij.1)⁻¹, lamA ij.2) ∈ K := hf ⟨ij, rfl, hne⟩
      exact hij (hS.mem_toFinset.mpr hmem)
    let term : ιH × V → lp (fun _ : ιH × V ↦ ℂ) 2 :=
      fun ij ↦ lp.single 2 ij (hgfrftCoeff e ψ φ α β f ij)
    have hrepr_eq : (signalBasis e ψ φ α β).repr f = ∑ ij ∈ s, term ij := by
      ext kl
      rw [signalBasis_repr_apply]
      have hsum_eval : ∀ t : Finset (ιH × V), (∑ ij ∈ t, term ij) kl = ∑ ij ∈ t, term ij kl := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
      rw [hsum_eval]
      simp only [term, lp.single_apply]
      by_cases hkl : kl ∈ s
      · rw [Finset.sum_eq_single kl]
        · simp
        · intro ij _ hij; simp [hij]
        · intro hnot; exact absurd hkl hnot
      · rw [hcoeff_zero kl hkl, Finset.sum_eq_zero]
        intro ij _
        have hne : kl ≠ ij := fun h ↦ hkl (h ▸ ‹ij ∈ s›)
        simp [hne]
    have hf_eq : f = ∑ ij ∈ s, hgfrftCoeff e ψ φ α β f ij • signalBasis e ψ φ α β ij := by
      apply (signalBasis e ψ φ α β).repr.injective
      rw [hrepr_eq, map_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      have hsingle : hgfrftCoeff e ψ φ α β f ij • lp.single 2 ij (1 : ℂ) = term ij := by
        ext kl
        dsimp only [term]
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, lp.single_apply]
        by_cases hkl : kl = ij
        · subst hkl; simp
        · simp [hkl]
      rw [map_smul, HilbertBasis.repr_self, hsingle]
    rw [hf_eq]
    refine Submodule.sum_mem _ fun ij hij ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨ij, Finset.mem_coe.mpr hij, rfl⟩
  have hspan_fin : FiniteDimensional ℂ
      (Submodule.span ℂ ((signalBasis e ψ φ α β) '' (s : Set (ιH × V)))) :=
    FiniteDimensional.span_of_finite ℂ ((s.finite_toSet).image _)
  exact Submodule.finiteDimensional_of_le hsub

private def bandpassSymbol (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) :
    lp (fun _ : ιH × V ↦ ℂ) ⊤ :=
  ⟨fun ij ↦ by classical exact if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then (1 : ℂ) else 0,
    memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨ij, rfl⟩
      dsimp only
      split_ifs <;> simp⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma bandpassSymbol_apply (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ))
    (ij : ιH × V) :
    bandpassSymbol lamB lamA K ij =
      by classical exact if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then (1 : ℂ) else 0 := rfl

/-- Orthogonal `(α, β)`-bandpass filter `P_K`
(`bare_jrnl_new_sample4.tex`, Eqs. (617) and (622)). -/
def bandpassOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) :
    SignalSpace H V →L[ℂ] SignalSpace H V :=
  ((signalBasis e ψ φ α β).repr.symm :
      lp (fun _ : ιH × V ↦ ℂ) 2 →L[ℂ] SignalSpace H V) ∘L
    lp.diagonalCLM (p := 2) (bandpassSymbol lamB lamA K) ∘L
    ((signalBasis e ψ φ α β).repr :
      SignalSpace H V →L[ℂ] lp (fun _ : ιH × V ↦ ℂ) 2)

/-- Spectral coefficient formula for `P_K` (`bare_jrnl_new_sample4.tex`, Eq. (622)):
`F_{P_K f}^{α,β}(i, j) = δ_K(i, j) · F_f^{α,β}(i, j)`. -/
@[grind =]
theorem hgfrftCoeff_bandpassOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ))
    (f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ α β (bandpassOp e ψ φ α β lamB lamA K f) ij =
      by classical exact
        if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then hgfrftCoeff e ψ φ α β f ij else 0 := by
  classical
  rw [← signalBasis_repr_apply, bandpassOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change (signalBasis e ψ φ α β).repr ((signalBasis e ψ φ α β).repr.symm
    (lp.diagonalCLM (p := 2) (bandpassSymbol lamB lamA K)
      ((signalBasis e ψ φ α β).repr f))) ij = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply, bandpassSymbol_apply]
  have hrepr : ((signalBasis e ψ φ α β).repr f) ij = hgfrftCoeff e ψ φ α β f ij :=
    signalBasis_repr_apply e ψ φ α β f ij
  change (by classical exact if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then (1 : ℂ) else 0) *
      ((signalBasis e ψ φ α β).repr f) ij = _
  rw [hrepr]
  split_ifs <;> simp

/-- Action of `bandpassOp` on a rotated basis element `ψ_i^α ⊗ φ_j^β`. -/
@[grind =]
theorem bandpassOp_apply_signalBasis (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) (ij : ιH × V) :
    bandpassOp e ψ φ α β lamB lamA K (signalBasis e ψ φ α β ij) =
      by classical exact
        if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then signalBasis e ψ φ α β ij else 0 := by
  classical
  apply (signalBasis e ψ φ α β).repr.injective
  ext kl
  have hL : (signalBasis e ψ φ α β).repr
      (bandpassOp e ψ φ α β lamB lamA K (signalBasis e ψ φ α β ij)) kl =
      if ((lamB kl.1)⁻¹, lamA kl.2) ∈ K then
        (signalBasis e ψ φ α β).repr (signalBasis e ψ φ α β ij) kl
      else 0 := by
    rw [signalBasis_repr_apply, hgfrftCoeff_bandpassOp, signalBasis_repr_apply]
  rw [hL]
  by_cases hmem : ((lamB ij.1)⁻¹, lamA ij.2) ∈ K
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    by_cases hkl : kl = ij
    · subst hkl
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    · rw [HilbertBasis.repr_self, lp.single_apply]
      simp [hkl]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, map_zero, lp.coeFn_zero, Pi.zero_apply]
    by_cases hkl : kl = ij
    · subst hkl
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hmem
    · rw [HilbertBasis.repr_self, lp.single_apply]
      simp [hkl]

/-- Spectral series expansion of `P_K f` (`bare_jrnl_new_sample4.tex`, Eq. (617)):
`P_K(f) = ∑_{((λ_B)_i⁻¹, (λ_A)_j) ∈ K} F_f^{α,β}(i, j) · ψ_i^α ⊗ φ_j^β`. -/
theorem hasSum_bandpassOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) (f : SignalSpace H V) :
    HasSum
      (fun ij : ιH × V ↦
        by classical exact if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then
          hgfrftCoeff e ψ φ α β f ij • signalBasis e ψ φ α β ij else 0)
      (bandpassOp e ψ φ α β lamB lamA K f) := by
  classical
  have h := (signalBasis e ψ φ α β).hasSum_repr (bandpassOp e ψ φ α β lamB lamA K f)
  convert h using 1
  ext ij
  rw [signalBasis_repr_apply, hgfrftCoeff_bandpassOp]
  split_ifs <;> simp

/-- `P_K` is idempotent: `P_K ∘L P_K = P_K`. -/
theorem bandpassOp_idempotent (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) :
    bandpassOp e ψ φ α β lamB lamA K ∘L bandpassOp e ψ φ α β lamB lamA K =
      bandpassOp e ψ φ α β lamB lamA K := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply (signalBasis e ψ φ α β).repr.injective
  ext ij
  rw [ContinuousLinearMap.comp_apply, signalBasis_repr_apply, hgfrftCoeff_bandpassOp,
    hgfrftCoeff_bandpassOp, signalBasis_repr_apply, hgfrftCoeff_bandpassOp]
  split_ifs <;> simp

/-- `P_K` is self-adjoint: `P_K† = P_K`. -/
theorem adjoint_bandpassOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) :
    (bandpassOp e ψ φ α β lamB lamA K).adjoint = bandpassOp e ψ φ α β lamB lamA K := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hf : ⟪g, bandpassOp e ψ φ α β lamB lamA K f⟫_ℂ =
      ∑' ij : ιH × V,
        star (hgfrftCoeff e ψ φ α β g ij) *
          (if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then hgfrftCoeff e ψ φ α β f ij else 0) := by
    have h1 := ((signalBasis e ψ φ α β).repr).inner_map_map g (bandpassOp e ψ φ α β lamB lamA K f)
    rw [lp.inner_eq_tsum] at h1
    refine h1.symm.trans (tsum_congr fun ij ↦ ?_)
    rw [RCLike.inner_apply, starRingEnd_apply, signalBasis_repr_apply, signalBasis_repr_apply,
      hgfrftCoeff_bandpassOp, mul_comm]
  have hg : ⟪bandpassOp e ψ φ α β lamB lamA K g, f⟫_ℂ =
      ∑' ij : ιH × V,
        star (if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then hgfrftCoeff e ψ φ α β g ij else 0) *
          hgfrftCoeff e ψ φ α β f ij := by
    have h1 := ((signalBasis e ψ φ α β).repr).inner_map_map (bandpassOp e ψ φ α β lamB lamA K g) f
    rw [lp.inner_eq_tsum] at h1
    refine h1.symm.trans (tsum_congr fun ij ↦ ?_)
    rw [RCLike.inner_apply, starRingEnd_apply, signalBasis_repr_apply, signalBasis_repr_apply,
      hgfrftCoeff_bandpassOp, mul_comm]
  rw [hf, hg]
  refine tsum_congr fun ij ↦ ?_
  split_ifs <;> simp

/-- Sharp positive repair of Theorem 3 (`bare_jrnl_new_sample4.tex`, line 628, first claim):
at `(α, β) = (1, 1)`, `P_K` is shift-invariant. -/
theorem isSignalShiftInvariant_bandpassOp_one_one (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (B : H →L[ℂ] H) (lamB : ιH → ℝ) (hB : ∀ i, B (ψ i) = (lamB i : ℂ) • ψ i)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ)
    (hA : ∀ j, A (φ j) = (lamA j : ℂ) • φ j) (K : Set (ℝ × ℝ)) :
    IsSignalShiftInvariant B A (bandpassOp e ψ φ 1 1 lamB lamA K) := by
  classical
  refine (fractionalShiftInvariant_of_signalBasis_eigenvectors e ψ φ B lamB hB A lamA hA 1 1
    (bandpassOp e ψ φ 1 1 lamB lamA K) fun ij ↦ ?_).2 rfl rfl
  refine ⟨if ((lamB ij.1)⁻¹, lamA ij.2) ∈ K then 1 else 0, ?_⟩
  rw [bandpassOp_apply_signalBasis]
  split_ifs <;> simp

/-- Sharp positive repair of Theorem 3 (`bare_jrnl_new_sample4.tex`, line 628, second claim):
under compactness and injectivity of `B`, `P_K` is a fractional convolution filter if and only if
`K` intersects the discrete joint spectrum `Set.range (fun ij ↦ ((lamB ij.1)⁻¹, lamA ij.2))` in a
finite set. -/
theorem isConvOp_bandpassOp_iff_finite_inter (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (lamB : ιH → ℝ) (hB_compact : ∀ c : ℝ, 0 < c → { i : ιH | c ≤ |lamB i| }.Finite)
    (hB_inj : ∀ i : ιH, lamB i ≠ 0) (lamA : V → ℝ) (K : Set (ℝ × ℝ)) :
    (∃ g : SignalSpace H V, bandpassOp e ψ φ α β lamB lamA K = convOp e ψ φ α β g) ↔
      (K ∩ Set.range (fun ij : ιH × V ↦ ((lamB ij.1)⁻¹, lamA ij.2))).Finite := by
  classical
  let freq : ιH × V → ℝ × ℝ := fun ij ↦ ((lamB ij.1)⁻¹, lamA ij.2)
  let S : Set (ιH × V) := { ij : ιH × V | freq ij ∈ K }
  constructor
  · rintro ⟨g, hg⟩
    have hcoeff : ∀ ij ∈ S, hgfrftCoeff e ψ φ α β g ij = 1 := by
      intro ij hij
      have hij' : freq ij ∈ K := hij
      have h1 := congrArg (fun T : SignalSpace H V →L[ℂ] SignalSpace H V ↦
        hgfrftCoeff e ψ φ α β (T (signalBasis e ψ φ α β ij)) ij) hg
      rw [hgfrftCoeff_bandpassOp, hgfrftCoeff_convOp, ← signalBasis_repr_apply,
        HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, mul_one] at h1
      change (if freq ij ∈ K then (1 : ℂ) else 0) = hgfrftCoeff e ψ φ α β g ij at h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hij' h] at h1
      exact h1.symm
    have hsum : Summable (fun ij : ιH × V ↦ ‖hgfrftCoeff e ψ φ α β g ij‖ ^ 2) :=
      summable_norm_sq_hgfrftCoeff e ψ φ α β g
    have htend := hsum.tendsto_cofinite_zero
    rw [Metric.tendsto_nhds] at htend
    have hfin_big : { ij : ιH × V | (1 / 2 : ℝ) ≤ ‖hgfrftCoeff e ψ φ α β g ij‖ ^ 2 }.Finite := by
      have hev := htend (1 / 2) (by norm_num)
      rw [Filter.Eventually, Filter.mem_cofinite] at hev
      refine hev.subset fun ij hij hnot ↦ ?_
      have hlt : dist (‖hgfrftCoeff e ψ φ α β g ij‖ ^ 2) 0 < 1 / 2 := hnot
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hlt
      have hge : (1 / 2 : ℝ) ≤ ‖hgfrftCoeff e ψ φ α β g ij‖ ^ 2 := hij
      linarith
    have hS_fin : S.Finite := hfin_big.subset fun ij hij ↦ by
      change (1 / 2 : ℝ) ≤ ‖hgfrftCoeff e ψ φ α β g ij‖ ^ 2
      rw [hcoeff ij hij, norm_one]
      norm_num
    refine (hS_fin.image freq).subset ?_
    rintro p ⟨hpK, ij, rfl⟩
    exact ⟨ij, hpK, rfl⟩
  · intro hinter
    have hS_fin : S.Finite := by
      have hbi : S = ⋃ p ∈ K ∩ Set.range freq, { ij : ιH × V | freq ij = p } := by
        ext ij
        simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
        exact ⟨fun h ↦ ⟨freq ij, ⟨h, ij, rfl⟩, rfl⟩, fun ⟨p, ⟨hp, _⟩, heq⟩ ↦ heq ▸ hp⟩
      rw [hbi]
      refine hinter.biUnion fun p hp ↦ ?_
      rcases hp.2 with ⟨⟨i₀, j₀⟩, rfl⟩
      have hi₀ : lamB i₀ ≠ 0 := hB_inj i₀
      have hI : { i : ιH | |lamB i₀| ≤ |lamB i| }.Finite := hB_compact |lamB i₀| (abs_pos.mpr hi₀)
      refine (hI.prod (Set.toFinite (Set.univ : Set V))).subset ?_
      rintro ⟨i, j⟩ hij
      have hfst : (lamB i)⁻¹ = (lamB i₀)⁻¹ := congrArg Prod.fst hij
      have heq : lamB i = lamB i₀ := inv_injective hfst
      exact ⟨by simp [heq], Set.mem_univ j⟩
    let s : Finset (ιH × V) := hS_fin.toFinset
    refine ⟨∑ ij ∈ s, signalBasis e ψ φ α β ij, ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    apply (signalBasis e ψ φ α β).repr.injective
    ext kl
    rw [signalBasis_repr_apply, hgfrftCoeff_bandpassOp, signalBasis_repr_apply, hgfrftCoeff_convOp]
    have hg_coeff : hgfrftCoeff e ψ φ α β (∑ ij ∈ s, signalBasis e ψ φ α β ij) kl =
        if freq kl ∈ K then 1 else 0 := by
      rw [hgfrftCoeff_def, map_sum, inner_sum]
      have hterm : ∀ ij : ιH × V,
          ⟪tenBasis e ψ φ α β kl,
            signalToTensorEquiv H V (signalBasis e ψ φ α β ij)⟫_ℂ =
            if kl = ij then 1 else 0 := by
        intro ij
        rw [signalBasis_apply, LinearIsometryEquiv.apply_symm_apply,
          orthonormal_iff_ite.mp (tenBasis e ψ φ α β).orthonormal kl ij]
      simp_rw [← tenBasis_apply, hterm]
      by_cases hkl : freq kl ∈ K
      · have hmem : kl ∈ s := hS_fin.mem_toFinset.mpr hkl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkl h, Finset.sum_eq_single kl]
        · simp
        · intro ij _ hij; simp [Ne.symm hij]
        · intro hnot; exact absurd hmem hnot
      · have hnot : kl ∉ s := fun hmem ↦ hkl (hS_fin.mem_toFinset.mp hmem)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, Finset.sum_eq_zero]
        intro ij hij
        have hne : kl ≠ ij := fun h ↦ hnot (h ▸ hij)
        simp [hne]
    rw [hg_coeff]
    by_cases hkl : freq kl ∈ K
    · dsimp only [freq] at hkl ⊢
      simp [hkl]
    · dsimp only [freq] at hkl ⊢
      simp [hkl]

end BandlimitedSection

end Papers.arxiv_2403_10527
