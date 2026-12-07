/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v3, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_03086.Defs

import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The GKS Isomorphism and Its Properties

Formalization of Section 4 of `GCI_8.tex`:
superoperator Hilbert–Schmidt orthonormal bases, orthonormality and completeness of the GKS
superoperator family, identification of the matrix-unit GKS matrix with the Choi matrix,
unitary basis covariance, the GKS linear isomorphism and its explicit tensor conversion
formula (including disproof and repair of ), the characterization of Hermiticity
preservation, trace preservation, and complete positivity via the GKS matrix together with
explicit orthogonal spectral Kraus operators, and the single-qubit Pauli channel example.

## Main declarations

- **Superoperator Hilbert–Schmidt bases**: `IsSuperHSOrthonormal`,
  `IsSuperHSOrthonormalBasis`,
  `isSuperHSOrthonormalBasis_iff_card`,
  `superHS_sum_repr`.
- **GKS basis and Choi specialization**:
  `superHSInner_gksFamily_matrixUnitBasis`,
  `isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis`,
  `gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp`,
  `apply_eq_sum_gksMatrix_matrixUnitBasis`,
  `choiMatrixOfOp_eq_iff_apply_eq_sum`.
- **Unitary change of basis and general GKS isomorphism**:
  `unitaryChangeOfBasis`,
  `existsUnique_unitary_of_isHSOrthonormalBasis`,
  `isSuperHSOrthonormalBasis_gksFamily_iff`,
  `isSuperHSOrthonormalBasis_gksFamily`,
  `gksEquiv`, `eq_sum_gksMatrix`,
  `gksMatrix_eq_iff`.
- **Explicit conversion tensor**:
  `gksMatrix_eq_sum_gksGammaTensor_mul_superOpMatrix`,
  `erratum_1_gksGammaPrinted_counterexample`,
  `erratum_1_gksGammaPrinted_not_isHermitian`.
- **Basis covariance and GKS characterization**:
  `gksMatrix_change_of_basis`,
  `isHermiticityPreserving_iff_isHermitian_gksMatrix`,
  `isTracePreservingOp_iff_gksMatrix`,
  `isCompletelyPositive_iff_posSemidef_gksMatrix`,
  `spectralKrausOp`,
  `eq_sum_spectralKrausOp`,
  `pairwise_hsInner_spectralKrausOp`.
- **Single-qubit Pauli basis and Pauli channel**:
  `pauliOpONB`, `isHSOrthonormalBasis_pauliOpONB`,
  `pauliChannelOp`, `gksMatrix_pauliChannelOp`,
  `isTracePreservingOp_pauliChannelOp_iff`,
  `isCompletelyPositive_pauliChannelOp_iff`.

## Source correspondence

Cites `GCI_8.tex`: Section 4,
 (`superHSInner_gksFamily_matrixUnitBasis`,
`isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis`), –
(– / `superHSInner_gksFamily_matrixUnitBasis`),  and
 (`gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp`,
`apply_eq_sum_gksMatrix_matrixUnitBasis`, `choiMatrixOfOp_eq_iff_apply_eq_sum`),
 and  (`unitaryChangeOfBasis`,
`existsUnique_unitary_of_isHSOrthonormalBasis`, `isSuperHSOrthonormalBasis_gksFamily_iff`),
– (`isSuperHSOrthonormalBasis_gksFamily_iff`),
(`isSuperHSOrthonormalBasis_gksFamily`), – (`gksEquiv`),
 and  (`gksMatrix_eq_sum_gksGammaTensor_mul_superOpMatrix`),
 (`erratum_1_gksGammaPrinted_counterexample`),
– (`gksMatrix_change_of_basis`),
(`isHermiticityPreserving_iff_isHermitian_gksMatrix`, `isTracePreservingOp_iff_gksMatrix`,
`isCompletelyPositive_iff_posSemidef_gksMatrix`),  (`spectralKrausOp`,
`eq_sum_spectralKrausOp`, `pairwise_hsInner_spectralKrausOp`),
(`pauliOpONB`), and  (`pauliChannelOp`, `gksMatrix_pauliChannelOp`,
`isTracePreservingOp_pauliChannelOp_iff`, `isCompletelyPositive_pauliChannelOp_iff`).

## Formalization notes

- Equation  prints
  $\Gamma^{\delta\gamma\sigma\tau} = \mathrm{Tr}(F_\delta F_\sigma^* F_\gamma^* F_\tau)$,
  which fails on the rank-one CP map $X \mapsto E_{01} X E_{01}^*$ and need not even produce a
  Hermitian matrix; `gksMatrix_eq_sum_gksGammaTensor_mul_superOpMatrix` establishes the repaired
  formula using `gksGammaTensor`, and `erratum_1_gksGammaPrinted_counterexample` /
  `erratum_1_gksGammaPrinted_not_isHermitian` witness the failure of `gksGammaPrinted`.
- Equation  derives the trace-preservation condition assuming Hermiticity
  preservation; `isTracePreservingOp_iff_gksMatrix` establishes it for arbitrary linear
  superoperators without Hermiticity.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2408_03086

/-! ### 1. Superoperator Hilbert–Schmidt orthonormal bases -/

section SuperHSBasis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma superHSInner_zero_left (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    superHSInner (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) ℰ = 0 := by
  rw [← zero_smul ℂ (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), superHSInner_smul_left, star_zero,
    zero_mul]

private lemma superHSInner_zero_right (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    superHSInner ℰ (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) = 0 := by
  rw [← zero_smul ℂ (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), superHSInner_smul_right, zero_mul]

private lemma superHSInner_sum_left {ι : Type*} (s : Finset ι)
    (𝒢 : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    superHSInner (∑ i ∈ s, 𝒢 i) ℰ = ∑ i ∈ s, superHSInner (𝒢 i) ℰ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [superHSInner_zero_left]
  | insert a s ha ih => simp [ha, ih]

private lemma superHSInner_sum_right {ι : Type*} (s : Finset ι)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (𝒢 : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    superHSInner ℰ (∑ i ∈ s, 𝒢 i) = ∑ i ∈ s, superHSInner ℰ (𝒢 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [superHSInner_zero_right]
  | insert a s ha ih => simp [ha, ih]

private lemma isHSOrthonormalBasis_comp_equiv {α β : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (σ : β ≃ α) : IsHSOrthonormalBasis (F ∘ σ) := by
  refine ⟨⟨fun b ↦ hF.1.1 (σ b), fun b₁ b₂ hne ↦ hF.1.2 (σ.injective.ne hne)⟩, ?_⟩
  rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  exact hF.2

/-- A family `𝒢 : α → L(L(\mathcal{H}))` is superoperator Hilbert–Schmidt orthonormal if its
elements have unit norm and are pairwise orthogonal for `superHSInner`. -/
def IsSuperHSOrthonormal {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : Prop :=
  (∀ a, superHSInner (𝒢 a) (𝒢 a) = 1) ∧ Pairwise fun a b ↦ superHSInner (𝒢 a) (𝒢 b) = 0

theorem isSuperHSOrthonormal_def {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormal 𝒢 =
      ((∀ a, superHSInner (𝒢 a) (𝒢 a) = 1) ∧ Pairwise fun a b ↦ superHSInner (𝒢 a) (𝒢 b) = 0) :=
  rfl

@[simp, grind =] theorem isSuperHSOrthonormal_iff {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormal 𝒢 ↔
      (∀ a, superHSInner (𝒢 a) (𝒢 a) = 1) ∧ Pairwise fun a b ↦ superHSInner (𝒢 a) (𝒢 b) = 0 :=
  Iff.rfl

/-- Kronecker-delta characterization of superoperator Hilbert–Schmidt orthonormality. -/
theorem isSuperHSOrthonormal_iff_ite {α : Type*} [DecidableEq α]
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormal 𝒢 ↔ ∀ a b, superHSInner (𝒢 a) (𝒢 b) = if a = b then 1 else 0 := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ⟨fun a ↦ by simpa using h a a, fun a b hab ↦ ?_⟩⟩
  · by_cases hab : a = b
    · subst hab; simp [h.1]
    · simp [hab, h.2 hab]
  · simpa [hab] using h a b

/-- Every superoperator Hilbert–Schmidt orthonormal family is $\mathbb{C}$-linearly
independent. -/
theorem IsSuperHSOrthonormal.linearIndependent {α : Type*}
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormal 𝒢) :
    LinearIndependent ℂ 𝒢 := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg a ha ↦ ?_
  have h0 : superHSInner (𝒢 a) (∑ b ∈ s, g b • 𝒢 b) = 0 := by rw [hg, superHSInner_zero_right]
  rw [superHSInner_sum_right] at h0
  simp_rw [superHSInner_smul_right, (isSuperHSOrthonormal_iff_ite 𝒢).mp h𝒢] at h0
  rw [Finset.sum_eq_single a] at h0
  · simpa using h0
  · intro b _ hba; simp [hba.symm]
  · intro hmem; exact False.elim (hmem ha)

/-- A family `𝒢 : α → L(L(\mathcal{H}))` is a superoperator Hilbert–Schmidt orthonormal basis
if it is superoperator Hilbert–Schmidt orthonormal and spans `L(L(\mathcal{H}))`. -/
def IsSuperHSOrthonormalBasis {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) : Prop :=
  IsSuperHSOrthonormal 𝒢 ∧ Submodule.span ℂ (Set.range 𝒢) = ⊤

theorem isSuperHSOrthonormalBasis_def {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormalBasis 𝒢 =
      (IsSuperHSOrthonormal 𝒢 ∧ Submodule.span ℂ (Set.range 𝒢) = ⊤) :=
  rfl

@[simp, grind =] theorem isSuperHSOrthonormalBasis_iff {α : Type*}
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormalBasis 𝒢 ↔
      IsSuperHSOrthonormal 𝒢 ∧ Submodule.span ℂ (Set.range 𝒢) = ⊤ :=
  Iff.rfl

/-- Underlying `Module.Basis` of a superoperator Hilbert–Schmidt orthonormal basis. -/
def IsSuperHSOrthonormalBasis.toBasis {α : Type*}
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormalBasis 𝒢) :
    Module.Basis α ℂ ((H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :=
  Module.Basis.mk h𝒢.1.linearIndependent h𝒢.2.ge

@[simp] theorem IsSuperHSOrthonormalBasis.coe_toBasis {α : Type*}
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormalBasis 𝒢) :
    ⇑h𝒢.toBasis = 𝒢 :=
  Module.Basis.coe_mk _ _

/-- A finite superoperator Hilbert–Schmidt orthonormal family is a basis iff its cardinality
equals $(\dim \mathcal{H})^4$. -/
theorem isSuperHSOrthonormalBasis_iff_card {α : Type*} [Fintype α]
    (𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsSuperHSOrthonormalBasis 𝒢 ↔
      IsSuperHSOrthonormal 𝒢 ∧ Fintype.card α = Module.finrank ℂ H ^ 4 := by
  have hdim : Module.finrank ℂ ((H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) = Module.finrank ℂ H ^ 4 := by
    rw [Module.finrank_linearMap, Module.finrank_linearMap]; ring
  constructor
  · intro h𝒢; refine ⟨h𝒢.1, ?_⟩
    rw [← Module.finrank_eq_card_basis h𝒢.toBasis, hdim]
  · rintro ⟨h𝒢, hcard⟩; refine ⟨h𝒢, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [finrank_span_eq_card h𝒢.linearIndependent, hcard, hdim]

/-- Uniqueness of expansion coefficients in a superoperator Hilbert–Schmidt orthonormal basis. -/
theorem superHS_sum_repr_unique {α : Type*} [Fintype α]
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormalBasis 𝒢)
    {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {c : α → ℂ} (hc : ℰ = ∑ a, c a • 𝒢 a) (b : α) :
    c b = superHSInner (𝒢 b) ℰ := by
  classical
  rw [hc, superHSInner_sum_right]
  simp_rw [superHSInner_smul_right, (isSuperHSOrthonormal_iff_ite 𝒢).mp h𝒢.1]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ b))

/-- Unique coordinate expansion of a linear superoperator in a superoperator Hilbert–Schmidt
orthonormal basis. -/
theorem superHS_sum_repr {α : Type*} [Fintype α]
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormalBasis 𝒢)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    ∑ a, superHSInner (𝒢 a) ℰ • 𝒢 a = ℰ := by
  have hrep : ∑ a, h𝒢.toBasis.repr ℰ a • 𝒢 a = ℰ := by
    simpa [h𝒢.coe_toBasis] using h𝒢.toBasis.sum_repr ℰ
  have hcoeff (b : α) : h𝒢.toBasis.repr ℰ b = superHSInner (𝒢 b) ℰ :=
    superHS_sum_repr_unique h𝒢 hrep.symm b
  simpa [hcoeff] using hrep

end SuperHSBasis

/-! ### 2. Matrix-unit GKS basis and Choi specialization -/

section MatrixUnitGKS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma gksFamily_matrixUnitBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (i j k l r s : ι) :
    gksFamily (matrixUnitBasis e) (i, j) (k, l) (matrixUnitBasis e (r, s)) =
      if i = s ∧ r = k then matrixUnitOp e j l else 0 := by
  rw [gksFamily_apply, matrixUnitBasis_def, matrixUnitBasis_def, matrixUnitBasis_def]
  dsimp only
  rw [star_matrixUnitOp, ← LinearMap.comp_assoc, matrixUnitOp_comp_matrixUnitOp_ite]
  by_cases his : i = s <;> by_cases hrk : r = k <;> simp [his, hrk]

/-- Orthonormality of the GKS superoperator family built from the reordered matrix-unit basis
`matrixUnitBasis e` with respect to `superHSInner`. -/
theorem superHSInner_gksFamily_matrixUnitBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (a b c d : ι × ι) :
    superHSInner (gksFamily (matrixUnitBasis e) a b) (gksFamily (matrixUnitBasis e) c d) =
      if a = c ∧ b = d then 1 else 0 := by
  rcases a with ⟨i, j⟩; rcases b with ⟨k, l⟩; rcases c with ⟨m, n⟩; rcases d with ⟨p, q⟩
  rw [superHSInner_eq_sum_hsInner (isHSOrthonormalBasis_matrixUnitBasis e), Fintype.sum_prod_type]
  simp_rw [gksFamily_matrixUnitBasis_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, and_self]
      by_cases him : m = i
      · subst him
        by_cases hkp : k = p
        · subst hkp
          simp only [↓reduceIte, and_self, Prod.mk.injEq, true_and]
          rw [hsInner_matrixUnitOp]
        · simp [hkp, Prod.ext_iff]
      · simp [him, Ne.symm him, Prod.ext_iff]
    · intro s _ hsi; simp [hsi.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro r _ hrk
    exact Finset.sum_eq_zero fun s _ ↦ by
      by_cases his : i = s <;> simp [his, hrk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- The GKS superoperator family generated by `matrixUnitBasis e` is a superoperator
Hilbert–Schmidt orthonormal basis of `L(L(\mathcal{H}))`. -/
theorem isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) :
    IsSuperHSOrthonormalBasis (fun p : (ι × ι) × (ι × ι) ↦
      gksFamily (matrixUnitBasis e) p.1 p.2) := by
  classical
  have hcard : Fintype.card ((ι × ι) × (ι × ι)) = Module.finrank ℂ H ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_prod, Module.finrank_eq_card_basis e.toBasis]; ring
  refine (isSuperHSOrthonormalBasis_iff_card _).mpr ⟨?_, hcard⟩
  refine (isSuperHSOrthonormal_iff_ite _).mpr fun p q ↦ ?_
  rw [superHSInner_gksFamily_matrixUnitBasis]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]

/-- The GKS matrix of a linear superoperator in the reordered matrix-unit basis `matrixUnitBasis e`
coincides with the Choi matrix `choiMatrixOfOp e ℰ`. -/
theorem gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksMatrix (matrixUnitBasis e) ℰ = choiMatrixOfOp e ℰ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [gksMatrix_apply, choiMatrixOfOp_apply,
    superHSInner_eq_sum_hsInner (isHSOrthonormalBasis_matrixUnitBasis e), Fintype.sum_prod_type]
  simp_rw [gksFamily_matrixUnitBasis_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [matrixUnitBasis_def]
    · intro s _ hsi; simp [hsi.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro r _ hrj
    exact Finset.sum_eq_zero fun s _ ↦ by
      by_cases his : i = s <;> simp [his, hrj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Expansion of a linear superoperator in the matrix-unit GKS basis with Choi matrix
coefficients. -/
theorem apply_eq_sum_gksMatrix_matrixUnitBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) :
    ℰ A = ∑ p, ∑ q, choiMatrixOfOp e ℰ p q • gksFamily (matrixUnitBasis e) p q A := by
  have hrep := superHS_sum_repr (isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis e) ℰ
  have hA := congrArg (fun 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) ↦ 𝒯 A) hrep
  rw [Fintype.sum_prod_type] at hA
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hA
  simpa only [← gksMatrix_apply, gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp] using hA.symm

/-- Uniqueness characterization of the Choi matrix as the expansion coefficients of `ℰ` in the
matrix-unit GKS basis `gksFamily (matrixUnitBasis e)`. -/
theorem choiMatrixOfOp_eq_iff_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (c : Matrix (ι × ι) (ι × ι) ℂ) :
    choiMatrixOfOp e ℰ = c ↔
      ∀ A, ℰ A = ∑ p, ∑ q, c p q • gksFamily (matrixUnitBasis e) p q A := by
  constructor
  · rintro rfl A
    exact apply_eq_sum_gksMatrix_matrixUnitBasis e ℰ A
  · intro hA
    ext p q
    have hℰ : ℰ = ∑ r : (ι × ι) × (ι × ι),
        c r.1 r.2 • gksFamily (matrixUnitBasis e) r.1 r.2 := by
      refine LinearMap.ext fun A ↦ ?_
      rw [hA A]
      conv_rhs => rw [Fintype.sum_prod_type]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    have huniq := superHS_sum_repr_unique
      (isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis e) hℰ (p, q)
    simpa [← gksMatrix_apply, gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp] using huniq.symm

end MatrixUnitGKS

/-! ### 3. Unitary change of basis and general GKS isomorphism -/

section GeneralGKS
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The unique unitary change-of-basis matrix `U` satisfying `F a = ∑ a', U a a' • G a'` for two
Hilbert–Schmidt orthonormal bases `F` and `G`. -/
def unitaryChangeOfBasis {α : Type*} [Fintype α] [DecidableEq α] {F G : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G) : Matrix.unitaryGroup α ℂ :=
  ⟨Matrix.of fun a a' ↦ hsInner (G a') (F a), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hFa := hs_sum_repr hG (F a)
    have hinner : hsInner (F b) (F a) = ∑ a', hsInner (G a') (F a) * hsInner (F b) (G a') := by
      conv_lhs => rw [← hFa]
      simp [hsInner_sum_right, hsInner_smul_right]
    simp_rw [hsInner_conj_symm (G _) (F b), ← hinner, (isHSOrthonormal_iff_ite F).mp hF.1, eq_comm]⟩

theorem unitaryChangeOfBasis_def {α : Type*} [Fintype α] [DecidableEq α] {F G : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G) :
    (unitaryChangeOfBasis hF hG : Matrix α α ℂ) = Matrix.of fun a a' ↦ hsInner (G a') (F a) :=
  rfl

@[simp, grind =] theorem unitaryChangeOfBasis_apply {α : Type*} [Fintype α] [DecidableEq α]
    {F G : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G)
    (a a' : α) :
    (unitaryChangeOfBasis hF hG : Matrix α α ℂ) a a' = hsInner (G a') (F a) :=
  rfl

/-- Expansion of `F a` in terms of `G` via `unitaryChangeOfBasis hF hG`. -/
theorem sum_unitaryChangeOfBasis_smul {α : Type*} [Fintype α] [DecidableEq α]
    {F G : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G) (a : α) :
    ∑ a', (unitaryChangeOfBasis hF hG : Matrix α α ℂ) a a' • G a' = F a := by
  simpa [unitaryChangeOfBasis_apply] using hs_sum_repr hG (F a)

/-- Existence and uniqueness of the unitary change-of-basis matrix relating two Hilbert–Schmidt
orthonormal bases. -/
theorem existsUnique_unitary_of_isHSOrthonormalBasis {α : Type*} [Fintype α] [DecidableEq α]
    {F G : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G) :
    ∃! U : Matrix.unitaryGroup α ℂ, ∀ a, F a = ∑ a', (U : Matrix α α ℂ) a a' • G a' := by
  refine ⟨unitaryChangeOfBasis hF hG, fun a ↦ (sum_unitaryChangeOfBasis_smul hF hG a).symm, ?_⟩
  intro U hU
  ext a a'
  exact hs_sum_repr_unique hG (hU a) a'

private lemma isSuperHSOrthonormalBasis_gksFamily_of {α : Type*} {F G : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G)
    (hGs : IsSuperHSOrthonormalBasis (fun p : α × α ↦ gksFamily G p.1 p.2)) :
    IsSuperHSOrthonormalBasis (fun p : α × α ↦ gksFamily F p.1 p.2) := by
  classical
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  let U := unitaryChangeOfBasis hF hG
  have hU : (U : Matrix α α ℂ) * star (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hgks (a b : α) (X : H →ₗ[ℂ] H) :
      gksFamily F a b X = ∑ p : α × α,
        ((U : Matrix α α ℂ) a p.1 * star ((U : Matrix α α ℂ) b p.2)) •
          gksFamily G p.1 p.2 X := by
    rw [gksFamily_apply, ← sum_unitaryChangeOfBasis_smul hF hG a,
      ← sum_unitaryChangeOfBasis_smul hF hG b, Fintype.sum_prod_type]
    change (∑ a', (U : Matrix α α ℂ) a a' • G a') * X *
        star (∑ b', (U : Matrix α α ℂ) b b' • G b') = _
    simp only [star_sum, star_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul,
      smul_smul, gksFamily_apply]
    rw [mul_comm (star ((U : Matrix α α ℂ) b b')) _]
  have hcard : Fintype.card (α × α) = Module.finrank ℂ H ^ 4 := by
    have hc := ((isHSOrthonormalBasis_iff_card F).mp hF).2
    rw [Fintype.card_prod, hc]; ring
  refine (isSuperHSOrthonormalBasis_iff_card _).mpr ⟨(isSuperHSOrthonormal_iff_ite _).mpr ?_, hcard⟩
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [superHSInner_eq_sum_hsInner hF]
  let coeff : α × α → α × α → ℂ := fun (x, y) p ↦
    (U : Matrix α α ℂ) x p.1 * star ((U : Matrix α α ℂ) y p.2)
  have hterm (ε : α) :
      hsInner (gksFamily F a b (F ε)) (gksFamily F c d (F ε)) =
        ∑ p : α × α, ∑ q : α × α,
          (star (coeff (a, b) p) * coeff (c, d) q) *
            hsInner (gksFamily G p.1 p.2 (F ε)) (gksFamily G q.1 q.2 (F ε)) := by
    rw [hgks a b (F ε), hgks c d (F ε), hsInner_sum_left]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hsInner_sum_right]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hsInner_smul_left, hsInner_smul_right]
    simp only [coeff, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap :
      (∑ p : α × α, ∑ ε : α, ∑ q : α × α,
        (star (coeff (a, b) p) * coeff (c, d) q) *
          hsInner (gksFamily G p.1 p.2 (F ε)) (gksFamily G q.1 q.2 (F ε))) =
      ∑ p : α × α, ∑ q : α × α, ∑ ε : α,
        (star (coeff (a, b) p) * coeff (c, d) q) *
          hsInner (gksFamily G p.1 p.2 (F ε)) (gksFamily G q.1 q.2 (F ε)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hon : ∀ (p q : α × α), superHSInner (gksFamily G p.1 p.2) (gksFamily G q.1 q.2) =
      if p = q then 1 else 0 :=
    (isSuperHSOrthonormal_iff_ite _).mp hGs.1
  calc
    (∑ p : α × α, ∑ ε : α, ∑ q : α × α,
        (star (coeff (a, b) p) * coeff (c, d) q) *
          hsInner (gksFamily G p.1 p.2 (F ε)) (gksFamily G q.1 q.2 (F ε)))
      = ∑ p : α × α, ∑ q : α × α, ∑ ε : α,
          (star (coeff (a, b) p) * coeff (c, d) q) *
            hsInner (gksFamily G p.1 p.2 (F ε)) (gksFamily G q.1 q.2 (F ε)) := hswap
    _ = ∑ p : α × α, ∑ q : α × α,
          (star (coeff (a, b) p) * coeff (c, d) q) *
            superHSInner (gksFamily G p.1 p.2) (gksFamily G q.1 q.2) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.mul_sum, superHSInner_eq_sum_hsInner hF]
    _ = ∑ p : α × α, star (coeff (a, b) p) * coeff (c, d) p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · simp [hon p p]
          · intro q _ hqp; simp [hon p q, hqp.symm]
          · intro hp; exact False.elim (hp (Finset.mem_univ p))
    _ = (∑ a', (U : Matrix α α ℂ) c a' * star ((U : Matrix α α ℂ) a a')) *
          (∑ b', (U : Matrix α α ℂ) b b' * star ((U : Matrix α α ℂ) d b')) := by
          rw [Fintype.sum_prod_type]
          simp_rw [coeff, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
          ring
    _ = ((U : Matrix α α ℂ) * star (U : Matrix α α ℂ)) c a *
          ((U : Matrix α α ℂ) * star (U : Matrix α α ℂ)) b d := by
          simp only [Matrix.mul_apply, Matrix.star_apply]
    _ = if (a, b) = (c, d) then 1 else 0 := by
          rw [hU, Matrix.one_apply, Matrix.one_apply]
          by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [Prod.ext_iff, hac, hbd, eq_comm]

/-- Equivalence of the GKS basis property across any two Hilbert–Schmidt orthonormal bases with
the same index type. -/
theorem isSuperHSOrthonormalBasis_gksFamily_iff {α : Type*} {F G : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (hG : IsHSOrthonormalBasis G) :
    IsSuperHSOrthonormalBasis (fun p : α × α ↦ gksFamily F p.1 p.2) ↔
      IsSuperHSOrthonormalBasis (fun p : α × α ↦ gksFamily G p.1 p.2) :=
  ⟨fun h ↦ isSuperHSOrthonormalBasis_gksFamily_of hG hF h,
    fun h ↦ isSuperHSOrthonormalBasis_gksFamily_of hF hG h⟩

private lemma isSuperHSOrthonormalBasis_comp_equiv {α β : Type*}
    {𝒢 : α → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h𝒢 : IsSuperHSOrthonormalBasis 𝒢) (τ : β ≃ α) :
    IsSuperHSOrthonormalBasis (𝒢 ∘ τ) := by
  refine ⟨⟨fun b ↦ h𝒢.1.1 (τ b), fun b₁ b₂ hne ↦ h𝒢.1.2 (τ.injective.ne hne)⟩, ?_⟩
  rw [Set.range_comp, τ.range_eq_univ, Set.image_univ]
  exact h𝒢.2

/-- For any Hilbert–Schmidt orthonormal basis `F`, the GKS family `fun p ↦ gksFamily F p.1 p.2`
is a superoperator Hilbert–Schmidt orthonormal basis of `L(L(\mathcal{H}))`. -/
theorem isSuperHSOrthonormalBasis_gksFamily {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) :
    IsSuperHSOrthonormalBasis (fun p : α × α ↦ gksFamily F p.1 p.2) := by
  classical
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  let e := stdOrthonormalBasis ℂ H
  have hcard :
      Fintype.card α = Fintype.card (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) := by
    rw [((isHSOrthonormalBasis_iff_card F).mp hF).2, Fintype.card_prod, Fintype.card_fin, sq]
  refine Nonempty.elim ⟨Fintype.equivOfCardEq hcard⟩ fun σ ↦ ?_
  have hG : IsHSOrthonormalBasis (matrixUnitBasis e ∘ σ) :=
    isHSOrthonormalBasis_comp_equiv (isHSOrthonormalBasis_matrixUnitBasis e) σ
  rw [isSuperHSOrthonormalBasis_gksFamily_iff hF hG]
  have heq : (fun p : α × α ↦ gksFamily (matrixUnitBasis e ∘ σ) p.1 p.2) =
      (fun q : (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) ×
        (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) ↦
          gksFamily (matrixUnitBasis e) q.1 q.2) ∘ Equiv.prodCongr σ σ := rfl
  rw [heq]
  exact isSuperHSOrthonormalBasis_comp_equiv
    (isSuperHSOrthonormalBasis_gksFamily_matrixUnitBasis e) (Equiv.prodCongr σ σ)

/-- Expansion of a linear superoperator in the GKS basis of any Hilbert–Schmidt orthonormal
basis. -/
theorem eq_sum_gksMatrix {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (X : H →ₗ[ℂ] H) :
    ℰ X = ∑ a, ∑ b, gksMatrix F ℰ a b • F a ∘ₗ X ∘ₗ star (F b) := by
  have hrep := superHS_sum_repr (isSuperHSOrthonormalBasis_gksFamily hF) ℰ
  have hX := congrArg (fun 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) ↦ 𝒯 X) hrep
  rw [Fintype.sum_prod_type] at hX
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, gksFamily_apply, ← gksMatrix_apply] at hX
  exact hX.symm

/-- Uniqueness characterization of the GKS matrix of a linear superoperator. -/
theorem gksMatrix_eq_iff {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (g : Matrix α α ℂ) :
    gksMatrix F ℰ = g ↔ ∀ X, ℰ X = ∑ a, ∑ b, g a b • F a ∘ₗ X ∘ₗ star (F b) := by
  constructor
  · rintro rfl X
    exact eq_sum_gksMatrix hF ℰ X
  · intro hX
    ext a b
    have hℰ : ℰ = ∑ p : α × α, g p.1 p.2 • gksFamily F p.1 p.2 := by
      ext X
      rw [hX X, Fintype.sum_prod_type]
      simp [gksFamily_apply]
    rw [gksMatrix_apply]
    exact (superHS_sum_repr_unique (isSuperHSOrthonormalBasis_gksFamily hF) hℰ (a, b)).symm

/-- The GKS linear isomorphism $L(L(\mathcal{H})) \simeq_{\mathbb{C}} M_\alpha(\mathbb{C})$
associated with a Hilbert–Schmidt orthonormal basis `F`. -/
def gksEquiv {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) :
    ((H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) ≃ₗ[ℂ] Matrix α α ℂ where
  toFun := gksMatrix F
  invFun g :=
    { toFun X := ∑ a, ∑ b, g a b • F a ∘ₗ X ∘ₗ star (F b)
      map_add' _ _ := by
        simp only [LinearMap.comp_add, LinearMap.add_comp, smul_add, Finset.sum_add_distrib]
      map_smul' c X := by
        simp only [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, Finset.smul_sum,
          smul_comm (g _ _)] }
  left_inv ℰ := by
    dsimp only
    refine LinearMap.ext fun X ↦ ?_
    exact (eq_sum_gksMatrix hF ℰ X).symm
  right_inv g := by
    dsimp only
    let ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) := ∑ a, ∑ b, g a b • gksFamily F a b
    have hℰ : ∀ X, ℰ X = ∑ a, ∑ b, g a b • F a ∘ₗ X ∘ₗ star (F b) := fun X ↦ by
      simp [ℰ, gksFamily_apply]
    have heq :
        ({ toFun := fun X ↦ ∑ a, ∑ b, g a b • F a ∘ₗ X ∘ₗ star (F b)
           map_add' := fun _ _ ↦ by
             simp only [LinearMap.comp_add, LinearMap.add_comp, smul_add,
               Finset.sum_add_distrib]
           map_smul' := fun c X ↦ by
             simp only [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
               Finset.smul_sum, smul_comm (g _ _)] } :
          (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) = ℰ :=
      LinearMap.ext fun X ↦ (hℰ X).symm
    rw [heq]
    exact (gksMatrix_eq_iff hF ℰ g).mpr hℰ
  map_add' ℰ₁ ℰ₂ := by ext a b; simp [gksMatrix_apply]
  map_smul' c ℰ := by ext a b; simp [gksMatrix_apply]

@[simp, grind =] theorem gksEquiv_apply {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksEquiv hF ℰ = gksMatrix F ℰ :=
  rfl

@[simp, grind =] theorem gksEquiv_symm_apply {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (g : Matrix α α ℂ) (X : H →ₗ[ℂ] H) :
    (gksEquiv hF).symm g X = ∑ a, ∑ b, g a b • F a ∘ₗ X ∘ₗ star (F b) :=
  rfl

end GeneralGKS

/-! ### 4. Explicit conversion tensor -/

section ConversionAndErratum1
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Explicit conversion formula expressing the GKS matrix in terms of `superOpMatrix` and the
repaired rank-4 tensor `gksGammaTensor`. -/
theorem gksMatrix_eq_sum_gksGammaTensor_mul_superOpMatrix {α : Type*} [Fintype α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (δ γ : α) :
    gksMatrix F ℰ δ γ = ∑ σ, ∑ τ, gksGammaTensor F δ γ σ τ * superOpMatrix F ℰ σ τ := by
  rw [gksMatrix_apply, superHSInner_eq_sum_hsInner hF, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hrep : ℰ (F τ) = ∑ σ, superOpMatrix F ℰ σ τ • F σ := by
    simpa [superOpMatrix_apply] using (hs_sum_repr hF (ℰ (F τ))).symm
  conv_lhs => rw [hrep]
  simp only [hsInner_sum_right, hsInner_smul_right, gksFamily_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_comm, hsInner_def, gksGammaTensor_def]
  change (star (F δ * F τ * star (F γ)) * F σ).trace ℂ H * superOpMatrix F ℰ σ τ =
    (F γ * star (F τ) * star (F δ) * F σ).trace ℂ H * superOpMatrix F ℰ σ τ
  simp only [star_mul, star_star, mul_assoc]

private lemma isCompletelyPositive_iff_posSemidef_choiMatrixOfOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsCompletelyPositive ℰ ↔ (choiMatrixOfOp e ℰ).PosSemidef := by
  rw [isCompletelyPositive_iff_choiMatrix_nonneg e e ℰ,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, ← choiMatrixOfOp_eq_cstarChoiMatrix,
    CStarMatrix.nonneg_iff_posSemidef]
  rfl

private lemma isCompletelyPositive_single_kraus (K : H →ₗ[ℂ] H) :
    IsCompletelyPositive
      { toFun X := K ∘ₗ X ∘ₗ star K
        map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
        map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp] } := by
  let e := stdOrthonormalBasis ℂ H
  rw [isCompletelyPositive_iff_posSemidef_choiMatrixOfOp e]
  let R : Matrix (Fin 1) (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) ℂ :=
    Matrix.of fun _ p ↦ star ⟪e p.2, K (e p.1)⟫_ℂ
  have hchoi : choiMatrixOfOp e
      { toFun X := K ∘ₗ X ∘ₗ star K
        map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
        map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp] } = Rᴴ * R := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [choiMatrixOfOp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      matrixUnitOp_apply, map_smul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_star, R]
    rw [inner_smul_right, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right,
      Complex.star_def, inner_conj_symm, mul_comm]
  exact hchoi ▸ Matrix.posSemidef_conjTranspose_mul_self R

private lemma isCompletelyPositive_gksFamily_diag {α : Type*} (F : α → H →ₗ[ℂ] H) (a : α) :
    IsCompletelyPositive (gksFamily F a a) := by
  have heq : gksFamily F a a =
      { toFun X := F a ∘ₗ X ∘ₗ star (F a)
        map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
        map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp] } := by
    ext X; rfl
  rw [heq]
  exact isCompletelyPositive_single_kraus (F a)

/-- Counterexample for : on `EuclideanSpace ℂ (Fin 2)` with the standard
matrix-unit basis `F (i, j) = E_{ij}` and the completely positive superoperator
`ℰ(X) = E_{01} X E_{01}^*`, the printed conversion formula using `gksGammaPrinted` disagrees
with the true GKS matrix `gksMatrix F ℰ`. -/
theorem erratum_1_gksGammaPrinted_counterexample :
    let F : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun p ↦ matrixUnitOp (EuclideanSpace.basisFun (Fin 2) ℂ) p.1 p.2
    let ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      gksFamily F (0, 1) (0, 1)
    IsHSOrthonormalBasis F ∧
      IsCompletelyPositive ℰ ∧
      gksMatrix F ℰ (0, 1) (0, 1) = 1 ∧
      gksMatrix F ℰ (1, 0) (1, 0) = 0 ∧
      gksMatrix F ℰ (0, 0) (1, 1) = 0 ∧
      (∑ σ, ∑ τ, gksGammaPrinted F (0, 1) (0, 1) σ τ * superOpMatrix F ℰ σ τ) = 0 ∧
      (∑ σ, ∑ τ, gksGammaPrinted F (1, 0) (1, 0) σ τ * superOpMatrix F ℰ σ τ) = 1 ∧
      gksMatrix F ℰ ≠
        Matrix.of fun δ γ ↦ ∑ σ, ∑ τ, gksGammaPrinted F δ γ σ τ * superOpMatrix F ℰ σ τ := by
  intro F ℰ
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hF : IsHSOrthonormalBasis F := isHSOrthonormalBasis_matrixUnitOp e
  have hcp : IsCompletelyPositive ℰ := isCompletelyPositive_gksFamily_diag F (0, 1)
  have hgks : ∀ δ γ, gksMatrix F ℰ δ γ = if δ = (0, 1) ∧ γ = (0, 1) then 1 else 0 := by
    intro δ γ
    rw [gksMatrix_apply]
    have hon := (isSuperHSOrthonormal_iff_ite _).mp (isSuperHSOrthonormalBasis_gksFamily hF).1
      (δ, γ) ((0, 1), (0, 1))
    simpa [ℰ, Prod.ext_iff] using hon
  have hM : ∀ σ τ, superOpMatrix F ℰ σ τ = if σ = (0, 0) ∧ τ = (1, 1) then 1 else 0 := by
    intro σ τ
    rw [superOpMatrix_apply]
    change hsInner (matrixUnitOp e σ.1 σ.2)
      (matrixUnitOp e 0 1 ∘ₗ matrixUnitOp e τ.1 τ.2 ∘ₗ star (matrixUnitOp e 0 1)) = _
    rw [star_matrixUnitOp, ← LinearMap.comp_assoc, matrixUnitOp_comp_matrixUnitOp_ite]
    by_cases hτ : τ = (1, 1)
    · subst hτ
      simp only [↓reduceIte, matrixUnitOp_comp_matrixUnitOp_ite, and_true]
      rw [hsInner_matrixUnitOp]
      by_cases hσ : σ = (0, 0)
      · subst hσ; simp
      · have hσ' : ¬(σ.1 = 0 ∧ σ.2 = 0) := fun h ↦ hσ (Prod.ext h.1 h.2)
        simp [hσ, hσ']
    · have hzero :
          (if (1 : Fin 2) = τ.1 then matrixUnitOp e 0 τ.2 else 0) ∘ₗ matrixUnitOp e 1 0 = 0 := by
        split_ifs with h1
        · rw [matrixUnitOp_comp_matrixUnitOp_ite]
          split_ifs with h2
          · exact False.elim (hτ (Prod.ext h1.symm h2))
          · rfl
        · rw [LinearMap.zero_comp]
      rw [hzero, hsInner_zero_right]
      simp [hτ]
  have hprinted (δ γ : Fin 2 × Fin 2) :
      (∑ σ, ∑ τ, gksGammaPrinted F δ γ σ τ * superOpMatrix F ℰ σ τ) =
        gksGammaPrinted F δ γ (0, 0) (1, 1) := by
    simp_rw [hM, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (0, 0)]
    · rw [Finset.sum_eq_single (1, 1)]
      · simp
      · intro τ _ hτ; simp [hτ]
      · intro h11; exact False.elim (h11 (Finset.mem_univ (1, 1)))
    · intro σ _ hσ
      exact Finset.sum_eq_zero fun τ _ ↦ by
        simp only [ite_eq_right_iff, and_imp]
        intro hσ' _; exact False.elim (hσ hσ')
    · intro h00; exact False.elim (h00 (Finset.mem_univ (0, 0)))
  have hp01 : gksGammaPrinted F (0, 1) (0, 1) (0, 0) (1, 1) = 0 := by
    rw [gksGammaPrinted_def]
    simp [F, star_matrixUnitOp, matrixUnitOp_comp_matrixUnitOp_ite]
  have hp10 : gksGammaPrinted F (1, 0) (1, 0) (0, 0) (1, 1) = 1 := by
    rw [gksGammaPrinted_def]
    simp only [F, star_matrixUnitOp, matrixUnitOp_comp_matrixUnitOp_ite, ↓reduceIte, Fin.isValue]
    rw [← hsInner_one_left, ← hsInner_conj_symm, hsInner_matrixUnitOp_left]
    simp
  refine ⟨hF, hcp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hgks (0, 1) (0, 1)
  · simpa using hgks (1, 0) (1, 0)
  · simpa using hgks (0, 0) (1, 1)
  · rw [hprinted, hp01]
  · rw [hprinted, hp10]
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M (0, 1) (0, 1)) heq
    simp only [hgks, Matrix.of_apply, and_self, ↓reduceIte, hprinted, hp01] at h01
    exact one_ne_zero h01

/-- Non-Hermiticity witness for : on `EuclideanSpace ℂ (Fin 2)` with the
unitary 3-4-5 Hilbert–Schmidt orthonormal basis and the completely positive map
`X ↦ (E_{00} + E_{01}) X (E_{00} + E_{01})^*`, the printed `gksGammaPrinted` conversion formula
produces a non-Hermitian matrix. -/
theorem erratum_1_gksGammaPrinted_not_isHermitian :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let F : Fin 2 × Fin 2 → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)
      | (0, 0) => (3 / 5 : ℂ) • matrixUnitOp e 0 0 + (4 * Complex.I / 5) • matrixUnitOp e 1 1
      | (0, 1) => matrixUnitOp e 0 1
      | (1, 0) => matrixUnitOp e 1 0
      | (1, 1) => (4 * Complex.I / 5) • matrixUnitOp e 0 0 + (3 / 5 : ℂ) • matrixUnitOp e 1 1
    let K : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      matrixUnitOp e 0 0 + matrixUnitOp e 0 1
    let ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      { toFun X := K ∘ₗ X ∘ₗ star K
        map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
        map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp] }
    let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun δ γ ↦ ∑ σ, ∑ τ, gksGammaPrinted F δ γ σ τ * superOpMatrix F ℰ σ τ
    IsHSOrthonormalBasis F ∧ IsCompletelyPositive ℰ ∧ ¬ P.IsHermitian := by
  intro e F K ℰ P
  have hcard : Fintype.card (Fin 2 × Fin 2) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ^ 2 := by
    simp
  have hF : IsHSOrthonormalBasis F := by
    refine (isHSOrthonormalBasis_iff_card F).mpr ⟨(isHSOrthonormal_iff_ite F).mpr fun p q ↦ ?_,
      hcard⟩
    rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [F] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hcp : IsCompletelyPositive ℰ := isCompletelyPositive_single_kraus K
  have h01 : P (0, 0) (0, 1) = (96 / 125 : ℂ) := by
    dsimp [P]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, gksGammaPrinted_def,
      ℰ, K, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [F, star_add, star_smul, star_matrixUnitOp, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.comp_smul, map_add, map_smul, hsInner_add_left,
      hsInner_add_right, hsInner_smul_left, hsInner_smul_right, matrixUnitOp_comp_matrixUnitOp_ite]
    simp_rw [LinearMap.trace_eq_sum_inner _ e]
    simp only [Fin.sum_univ_two, Fin.isValue, hsInner_matrixUnitOp_left]
    norm_num [Complex.star_def, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]
  have h10 : P (0, 1) (0, 0) = (-96 / 125 : ℂ) := by
    dsimp [P]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, gksGammaPrinted_def,
      ℰ, K, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [F, star_add, star_smul, star_matrixUnitOp, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.comp_smul, map_add, map_smul, hsInner_add_left,
      hsInner_add_right, hsInner_smul_left, hsInner_smul_right, matrixUnitOp_comp_matrixUnitOp_ite]
    simp_rw [LinearMap.trace_eq_sum_inner _ e]
    simp only [Fin.sum_univ_two, Fin.isValue, hsInner_matrixUnitOp_left]
    norm_num [Complex.star_def, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]
  refine ⟨hF, hcp, fun hH ↦ ?_⟩
  have hconj := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M (0, 0) (0, 1)) hH.eq
  simp only [Matrix.conjTranspose_apply, h01, h10, Complex.star_def, map_neg, map_div₀,
    map_ofNat] at hconj
  have hre := congrArg Complex.re hconj
  norm_num at hre

end ConversionAndErratum1

/-! ### 5. Basis covariance and GKS characterization theorems -/

section GKSCharacterization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma isHSOrthonormalBasis_of_unitary_change {α : Type*} [Fintype α] [DecidableEq α]
    {F G : α → H →ₗ[ℂ] H} (hG : IsHSOrthonormalBasis G) (U : Matrix.unitaryGroup α ℂ)
    (hFG : ∀ a, F a = ∑ a', (U : Matrix α α ℂ) a a' • G a') :
    IsHSOrthonormalBasis F := by
  have hU : (U : Matrix α α ℂ) * star (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hcard : Fintype.card α = Module.finrank ℂ H ^ 2 :=
    ((isHSOrthonormalBasis_iff_card G).mp hG).2
  refine (isHSOrthonormalBasis_iff_card F).mpr ⟨(isHSOrthonormal_iff_ite F).mpr fun a b ↦ ?_, hcard⟩
  rw [hFG a, hFG b, hsInner_sum_left]
  simp_rw [hsInner_sum_right, hsInner_smul_left, hsInner_smul_right,
    (isHSOrthonormal_iff_ite G).mp hG.1]
  have hdiag (a' : α) :
      (∑ b', star ((U : Matrix α α ℂ) a a') * ((U : Matrix α α ℂ) b b' *
        if a' = b' then (1 : ℂ) else 0)) =
      (U : Matrix α α ℂ) b a' * star ((U : Matrix α α ℂ) a a') := by
    rw [Finset.sum_eq_single a']
    · simp [mul_comm]
    · intro b' _ hb'; simp [hb'.symm]
    · intro ha'; exact False.elim (ha' (Finset.mem_univ a'))
  simp_rw [hdiag]
  have hentry := congrArg (fun M : Matrix α α ℂ ↦ M b a) hU
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, eq_comm] using hentry

/-- **Basis covariance** of the GKS matrix: if `F a = ∑ a', U a a' • G a'` for a unitary matrix
`U`, then `V = Uᵀ` is unitary and `gksMatrix G ℰ = V * gksMatrix F ℰ * Vᴴ`. -/
theorem gksMatrix_change_of_basis {α : Type*} [Fintype α] [DecidableEq α]
    {F G : α → H →ₗ[ℂ] H} (hG : IsHSOrthonormalBasis G) (U : Matrix.unitaryGroup α ℂ)
    (hFG : ∀ a, F a = ∑ a', (U : Matrix α α ℂ) a a' • G a')
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    (U : Matrix α α ℂ)ᵀ ∈ Matrix.unitaryGroup α ℂ ∧
      gksMatrix G ℰ = (U : Matrix α α ℂ)ᵀ * gksMatrix F ℰ * ((U : Matrix α α ℂ)ᵀ)ᴴ := by
  have hF : IsHSOrthonormalBasis F := isHSOrthonormalBasis_of_unitary_change hG U hFG
  refine ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr U.2,
    (gksMatrix_eq_iff hG ℰ
      ((U : Matrix α α ℂ)ᵀ * gksMatrix F ℰ * ((U : Matrix α α ℂ)ᵀ)ᴴ)).mpr fun X ↦ ?_⟩
  rw [eq_sum_gksMatrix hF ℰ X]
  have hterm (a b : α) :
      gksMatrix F ℰ a b • F a ∘ₗ X ∘ₗ star (F b) =
        ∑ p : α × α, ((U : Matrix α α ℂ) a p.1 * gksMatrix F ℰ a b *
          star ((U : Matrix α α ℂ) b p.2)) • G p.1 ∘ₗ X ∘ₗ star (G p.2) := by
    rw [hFG a, hFG b, Fintype.sum_prod_type]
    change gksMatrix F ℰ a b • ((∑ a', (U : Matrix α α ℂ) a a' • G a') * X *
        star (∑ b', (U : Matrix α α ℂ) b b' • G b')) = _
    simp only [star_sum, star_smul]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul,
      smul_smul]
    congr 1
    ring
  simp_rw [hterm]
  have hlhs :
      (∑ a, ∑ b, ∑ p : α × α,
        ((U : Matrix α α ℂ) a p.1 * gksMatrix F ℰ a b * star ((U : Matrix α α ℂ) b p.2)) •
          G p.1 ∘ₗ X ∘ₗ star (G p.2)) =
      ∑ p : α × α, ∑ a, ∑ b,
        ((U : Matrix α α ℂ) a p.1 * gksMatrix F ℰ a b * star ((U : Matrix α α ℂ) b p.2)) •
          G p.1 ∘ₗ X ∘ₗ star (G p.2) := by
    simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (α × α)))]
  rw [hlhs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  simp only [← Finset.sum_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

/-- A linear superoperator is Hermiticity-preserving iff its GKS matrix in any Hilbert–Schmidt
orthonormal basis is Hermitian. -/
theorem isHermiticityPreserving_iff_isHermitian_gksMatrix {α : Type*}
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsHermiticityPreserving ℰ ↔ (gksMatrix F ℰ).IsHermitian := by
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  rw [isHermiticityPreserving_iff_map_star]
  constructor
  · intro h
    change (gksMatrix F ℰ)ᴴ = gksMatrix F ℰ
    symm
    rw [gksMatrix_eq_iff hF]
    intro X
    calc
      ℰ X = ℰ (star (star X)) := by rw [star_star]
      _ = star (ℰ (star X)) := h (star X)
      _ = star (∑ a, ∑ b, gksMatrix F ℰ a b • F a ∘ₗ star X ∘ₗ star (F b)) := by
          rw [eq_sum_gksMatrix hF ℰ (star X)]
      _ = ∑ a, ∑ b, star (gksMatrix F ℰ a b) • F b ∘ₗ X ∘ₗ star (F a) := by
          simp only [star_sum, star_smul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          change star (gksMatrix F ℰ a b) • star (F a * star X * star (F b)) =
            star (gksMatrix F ℰ a b) • (F b * X * star (F a))
          simp only [star_mul, star_star, mul_assoc]
      _ = ∑ b, ∑ a, (gksMatrix F ℰ)ᴴ b a • F b ∘ₗ X ∘ₗ star (F a) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  · intro hg X
    rw [eq_sum_gksMatrix hF ℰ (star X), eq_sum_gksMatrix hF ℰ X, star_sum]
    simp_rw [star_sum, star_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hba := congrArg (fun M : Matrix α α ℂ ↦ M b a) hg.eq
    simp only [Matrix.conjTranspose_apply] at hba
    change gksMatrix F ℰ a b • (F a * star X * star (F b)) =
      star (gksMatrix F ℰ b a) • star (F b * X * star (F a))
    rw [← hba, star_star]
    simp only [star_mul, star_star, mul_assoc]

/-- A linear superoperator is trace-preserving iff its GKS matrix satisfies
$\sum_{\alpha,\beta} \overline{g^{\alpha\beta}} F_\alpha^* F_\beta = 1$ (without requiring
Hermiticity preservation). -/
theorem isTracePreservingOp_iff_gksMatrix {α : Type*} [Fintype α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsTracePreservingOp ℰ ↔ ∑ a, ∑ b, star (gksMatrix F ℰ a b) • (star (F a) ∘ₗ F b) = 1 := by
  rw [isTracePreservingOp_iff_superAdjoint_one]
  have hℰ : ℰ = ∑ a, ∑ b, gksMatrix F ℰ a b • gksFamily F a b := by
    ext X
    rw [eq_sum_gksMatrix hF ℰ X]
    simp [gksFamily_apply]
  have hsa : superAdjoint ℰ 1 = ∑ a, ∑ b, star (gksMatrix F ℰ a b) • (star (F a) ∘ₗ F b) := by
    conv_lhs => rw [hℰ]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      superAdjoint_gksFamily, Module.End.one_eq_id]
    rfl
  rw [hsa]

/-- A linear superoperator is completely positive iff its GKS matrix in any Hilbert–Schmidt
orthonormal basis is positive semidefinite. -/
theorem isCompletelyPositive_iff_posSemidef_gksMatrix {α : Type*}
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsCompletelyPositive ℰ ↔ (gksMatrix F ℰ).PosSemidef := by
  classical
  have : Fintype α := FiniteDimensional.fintypeBasisIndex hF.toBasis
  let e := stdOrthonormalBasis ℂ H
  have hcard :
      Fintype.card α = Fintype.card (Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H)) := by
    rw [((isHSOrthonormalBasis_iff_card F).mp hF).2, Fintype.card_prod, Fintype.card_fin, sq]
  let σ : α ≃ Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) := Fintype.equivOfCardEq hcard
  let G : α → H →ₗ[ℂ] H := matrixUnitBasis e ∘ σ
  have hG : IsHSOrthonormalBasis G :=
    isHSOrthonormalBasis_comp_equiv (isHSOrthonormalBasis_matrixUnitBasis e) σ
  let U := unitaryChangeOfBasis hF hG
  have hcov := gksMatrix_change_of_basis hG U
    (fun a ↦ (sum_unitaryChangeOfBasis_smul hF hG a).symm) ℰ
  have hVunit : IsUnit ((U : Matrix α α ℂ)ᵀ) :=
    ⟨⟨(U : Matrix α α ℂ)ᵀ, star ((U : Matrix α α ℂ)ᵀ), hcov.1.2, hcov.1.1⟩, rfl⟩
  have hGsub : gksMatrix G ℰ = (gksMatrix (matrixUnitBasis e) ℰ).submatrix σ σ := by
    ext a b; rfl
  rw [isCompletelyPositive_iff_posSemidef_choiMatrixOfOp e ℰ,
    ← gksMatrix_matrixUnitBasis_eq_choiMatrixOfOp e ℰ, ← Matrix.posSemidef_submatrix_equiv σ,
    ← hGsub, hcov.2]
  change ((U : Matrix α α ℂ)ᵀ * gksMatrix F ℰ * star ((U : Matrix α α ℂ)ᵀ)).PosSemidef ↔
    (gksMatrix F ℰ).PosSemidef
  exact Matrix.IsUnit.posSemidef_star_right_conjugate_iff hVunit

/-- The spectral Kraus operators $\widetilde{A}_\gamma = \sqrt{g^\gamma} \sum_\alpha
W_{\alpha\gamma} F_\alpha$ constructed from the eigendecomposition of a positive semidefinite
GKS matrix `g = gksMatrix F ℰ`. -/
def spectralKrausOp {α : Type*} [Fintype α] [DecidableEq α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hg : (gksMatrix F ℰ).PosSemidef) (γ : α) : H →ₗ[ℂ] H :=
  ((Real.sqrt (hg.isHermitian.eigenvalues γ) : ℝ) : ℂ) •
    ∑ a, (hg.isHermitian.eigenvectorUnitary : Matrix α α ℂ) a γ • hF.toBasis a

theorem spectralKrausOp_def {α : Type*} [Fintype α] [DecidableEq α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hg : (gksMatrix F ℰ).PosSemidef) (γ : α) :
    spectralKrausOp hF hg γ =
      ((Real.sqrt (hg.isHermitian.eigenvalues γ) : ℝ) : ℂ) •
        ∑ a, (hg.isHermitian.eigenvectorUnitary : Matrix α α ℂ) a γ • F a := by
  simp [spectralKrausOp, hF.coe_toBasis]

/-- Every superoperator with a positive semidefinite GKS matrix `hg` admits a Kraus operator-sum
representation with Kraus operators `spectralKrausOp hF hg`. -/
theorem eq_sum_spectralKrausOp {α : Type*} [Fintype α] [DecidableEq α] {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hg : (gksMatrix F ℰ).PosSemidef) (X : H →ₗ[ℂ] H) :
    ℰ X = ∑ γ, spectralKrausOp hF hg γ ∘ₗ X ∘ₗ star (spectralKrausOp hF hg γ) := by
  let W : Matrix α α ℂ := (hg.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let lam := hg.isHermitian.eigenvalues
  have hsqrt (γ : α) :
      ((Real.sqrt (lam γ) : ℝ) : ℂ) * star ((Real.sqrt (lam γ) : ℝ) : ℂ) = (lam γ : ℂ) := by
    have hnn := hg.eigenvalues_nonneg γ
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  have hterm (γ : α) :
      spectralKrausOp hF hg γ ∘ₗ X ∘ₗ star (spectralKrausOp hF hg γ) =
        ∑ p : α × α, ((lam γ : ℂ) * W p.1 γ * star (W p.2 γ)) • (F p.1 ∘ₗ X ∘ₗ star (F p.2)) := by
    rw [spectralKrausOp_def, Fintype.sum_prod_type]
    change (((Real.sqrt (lam γ) : ℝ) : ℂ) • ∑ a, W a γ • F a) * X *
        star (((Real.sqrt (lam γ) : ℝ) : ℂ) • ∑ b, W b γ • F b) = _
    simp only [star_smul, star_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.comp_apply, map_smul,
      smul_smul]
    congr 1
    calc
      star (((Real.sqrt (lam γ) : ℝ) : ℂ) * W b γ) * (((Real.sqrt (lam γ) : ℝ) : ℂ) * W a γ)
        = (((Real.sqrt (lam γ) : ℝ) : ℂ) * star ((Real.sqrt (lam γ) : ℝ) : ℂ)) *
            W a γ * star (W b γ) := by rw [star_mul]; ring
      _ = (lam γ : ℂ) * W a γ * star (W b γ) := by rw [hsqrt γ]
  simp_rw [hterm]
  rw [Finset.sum_comm, Fintype.sum_prod_type, eq_sum_gksMatrix hF ℰ X]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only
  rw [← Finset.sum_smul]
  congr 1
  exact hg.isHermitian.apply_eq_sum_eigenvalues a b |>.symm ▸ rfl

/-- The spectral Kraus operators `spectralKrausOp hF hg` are pairwise Hilbert–Schmidt
orthogonal. -/
theorem pairwise_hsInner_spectralKrausOp {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F) {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hg : (gksMatrix F ℰ).PosSemidef) :
    Pairwise fun γ₁ γ₂ ↦ hsInner (spectralKrausOp hF hg γ₁) (spectralKrausOp hF hg γ₂) = 0 := by
  intro γ₁ γ₂ hne
  let W : Matrix α α ℂ := (hg.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hW : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hg.isHermitian.eigenvectorUnitary.2
  simp_rw [spectralKrausOp_def, hsInner_smul_left, hsInner_smul_right, hsInner_sum_left,
    hsInner_sum_right, hsInner_smul_left, hsInner_smul_right,
    (isHSOrthonormal_iff_ite F).mp hF.1]
  have hcol :
      (∑ a, ∑ b, star (W a γ₁) * (W b γ₂ * if a = b then (1 : ℂ) else 0)) =
        (star W * W) γ₁ γ₂ := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [Matrix.star_apply]
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [hcol, hW, Matrix.one_apply_ne hne, mul_zero, mul_zero]

end GKSCharacterization

/-! ### 6. Single-qubit Pauli orthonormal basis and Pauli channel -/

section PauliChannel

/-- The single-qubit normalized Pauli Hilbert–Schmidt orthonormal basis
$(F_0, F_1, F_2, F_3)$ as operators on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliOpONB (α : Fin 4) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (pauliONBMat α).toEuclideanLin

theorem pauliOpONB_def (α : Fin 4) : pauliOpONB α = (pauliONBMat α).toEuclideanLin :=
  rfl

@[simp, grind =] theorem pauliOpONB_apply (α : Fin 4) (x : EuclideanSpace ℂ (Fin 2)) :
    pauliOpONB α x = (pauliONBMat α).toEuclideanLin x :=
  rfl

private lemma star_pauliOpONB (α : Fin 4) : star (pauliOpONB α) = pauliOpONB α := by
  rw [pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α), ← map_star]
  congr 1
  exact (isHermitian_pauliONBMat α).eq

private lemma pauliOpONB_comp_self (α : Fin 4) :
    pauliOpONB α ∘ₗ pauliOpONB α =
      (2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α)]
  change (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).symm (pauliONBMat α) *
    (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).symm (pauliONBMat α) = (2⁻¹ : ℂ) • 1
  rw [← map_mul]
  have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
    calc ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)
        = ((Real.sqrt 2 : ℂ) * Real.sqrt 2)⁻¹ := (mul_inv _ _).symm
      _ = ((2 : ℝ) : ℂ)⁻¹ := by norm_cast; rw [Real.mul_self_sqrt (by norm_num)]
      _ = 2⁻¹ := by norm_num
  have hsq : pauliONBMat α * pauliONBMat α = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    fin_cases α
    · simp [smul_smul, hs2]
    · change pauliONBMat 1 * pauliONBMat 1 = _
      rw [pauliONBMat_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2,
        TauCeti.pauli_mul_self]
      simp [dotProduct, Fin.sum_univ_three]
    · change pauliONBMat 2 * pauliONBMat 2 = _
      rw [pauliONBMat_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2,
        TauCeti.pauli_mul_self]
      simp [dotProduct, Fin.sum_univ_three]
    · change pauliONBMat 3 * pauliONBMat 3 = _
      rw [pauliONBMat_three, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2,
        TauCeti.pauli_mul_self]
      simp [dotProduct, Fin.sum_univ_three]
  rw [hsq, map_smul, map_one]

/-- The single-qubit Pauli operators `pauliOpONB` form a Hilbert–Schmidt orthonormal basis. -/
theorem isHSOrthonormalBasis_pauliOpONB : IsHSOrthonormalBasis pauliOpONB := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ^ 2 := by
    simp
  refine (isHSOrthonormalBasis_iff_card pauliOpONB).mpr
    ⟨(isHSOrthonormal_iff_ite pauliOpONB).mpr fun α β ↦ ?_, hcard⟩
  rw [pauliOpONB_def, pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α),
    ← opToMatrix_basisFun_symm (pauliONBMat β),
    ← frobenius_inner_opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ),
    StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  exact frobenius_inner_pauliONBMat α β

/-- The single-qubit Pauli channel $\mathcal{E}(X) = \sum_{\alpha=0}^3 k_\alpha F_\alpha X
F_\alpha$ on `EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
def pauliChannelOp (k : Fin 4 → ℂ) :
    (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ
    pauliChannelMat k ∘ₗ
    (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap

theorem pauliChannelOp_def (k : Fin 4 → ℂ)
    (X : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    pauliChannelOp k X =
      (pauliChannelMat k (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ) X)).toEuclideanLin :=
  rfl

@[simp, grind =] theorem pauliChannelOp_apply (k : Fin 4 → ℂ)
    (X : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    pauliChannelOp k X = ∑ α : Fin 4, k α • (pauliOpONB α ∘ₗ X ∘ₗ pauliOpONB α) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [pauliChannelOp_def, pauliChannelMat_apply, ← opToMatrix_basisFun_symm, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_mul, map_mul]
  change k α • ((opToMatrix e).symm (pauliONBMat α) *
    (opToMatrix e).symm (opToMatrix e X) * (opToMatrix e).symm (pauliONBMat α)) = _
  rw [StarAlgEquiv.symm_apply_apply, opToMatrix_basisFun_symm, ← pauliOpONB_def]
  rfl

/-- The GKS matrix of the Pauli channel `pauliChannelOp k` in the Pauli basis `pauliOpONB`
is `Matrix.diagonal k`. -/
theorem gksMatrix_pauliChannelOp (k : Fin 4 → ℂ) :
    gksMatrix pauliOpONB (pauliChannelOp k) = Matrix.diagonal k := by
  rw [gksMatrix_eq_iff isHSOrthonormalBasis_pauliOpONB]
  intro X
  rw [pauliChannelOp_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp [star_pauliOpONB]
  · intro β _ hβα; simp [hβα.symm]
  · intro hα; exact False.elim (hα (Finset.mem_univ α))

/-- The Pauli channel `pauliChannelOp k` is trace-preserving iff
$\sum_{\alpha=0}^3 k_\alpha = 2$. -/
theorem isTracePreservingOp_pauliChannelOp_iff (k : Fin 4 → ℂ) :
    IsTracePreservingOp (pauliChannelOp k) ↔ ∑ α : Fin 4, k α = 2 := by
  rw [isTracePreservingOp_iff_gksMatrix isHSOrthonormalBasis_pauliOpONB, gksMatrix_pauliChannelOp]
  have hsum :
      (∑ α : Fin 4, ∑ β : Fin 4,
        star (Matrix.diagonal k α β) • (star (pauliOpONB α) ∘ₗ pauliOpONB β)) =
      ((∑ α : Fin 4, star (k α)) * (2⁻¹ : ℂ)) •
        (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    have hdiag (α : Fin 4) :
        (∑ β : Fin 4, star (Matrix.diagonal k α β) •
            (star (pauliOpONB α) ∘ₗ pauliOpONB β)) =
          (star (k α) * (2⁻¹ : ℂ)) •
            (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      rw [Finset.sum_eq_single α]
      · simp [star_pauliOpONB, pauliOpONB_comp_self, smul_smul]
      · intro β _ hβα; simp [hβα.symm]
      · intro hα; exact False.elim (hα (Finset.mem_univ α))
    simp_rw [hdiag, ← Finset.sum_smul, Finset.sum_mul]
  rw [hsum]
  constructor
  · intro h
    have hv := congrArg
      (fun T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        T (EuclideanSpace.basisFun (Fin 2) ℂ 0)) h
    simp only [LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply] at hv
    have hcoeff : (∑ α : Fin 4, star (k α)) * (2⁻¹ : ℂ) = 1 :=
      smul_left_injective ℂ
        ((EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0) (hv.trans (one_smul _ _).symm)
    have hstar : star (∑ α : Fin 4, k α) = (2 : ℂ) := by
      rw [star_sum]
      calc ∑ α : Fin 4, star (k α) = (∑ α : Fin 4, star (k α)) * (2⁻¹ : ℂ) * 2 := by ring
        _ = 1 * 2 := by rw [hcoeff]
        _ = 2 := one_mul 2
    simpa using congrArg star hstar
  · intro h
    have hcoeff : (∑ α : Fin 4, star (k α)) * (2⁻¹ : ℂ) = 1 := by
      rw [← star_sum, h]; norm_num
    rw [hcoeff, one_smul]

/-- The Pauli channel `pauliChannelOp k` is completely positive iff $0 \le k_\alpha$ for every
$\alpha \in \mathrm{Fin}\, 4$. -/
theorem isCompletelyPositive_pauliChannelOp_iff (k : Fin 4 → ℂ) :
    IsCompletelyPositive (pauliChannelOp k) ↔ ∀ α, 0 ≤ k α := by
  rw [isCompletelyPositive_iff_posSemidef_gksMatrix isHSOrthonormalBasis_pauliOpONB,
    gksMatrix_pauliChannelOp, Matrix.posSemidef_diagonal_iff]

/-- Every Pauli channel with strictly positive real weights summing to $2$ is completely positive
and trace-preserving. -/
theorem isCompletelyPositive_and_isTracePreservingOp_pauliChannelOp {k : Fin 4 → ℂ}
    (hpos : ∀ α, 0 < (k α).re ∧ (k α).im = 0) (htr : ∑ α : Fin 4, k α = 2) :
    IsCompletelyPositive (pauliChannelOp k) ∧ IsTracePreservingOp (pauliChannelOp k) := by
  refine ⟨(isCompletelyPositive_pauliChannelOp_iff k).mpr fun α ↦ ?_,
    (isTracePreservingOp_pauliChannelOp_iff k).mpr htr⟩
  exact Complex.nonneg_iff.mpr ⟨(hpos α).1.le, (hpos α).2.symm⟩

/-- Concrete positive CPTP Pauli channel witness with uniform weights $k_\alpha = 1/2$. -/
theorem pauliChannelOp_half_witness :
    let k : Fin 4 → ℂ := fun _ ↦ (2⁻¹ : ℂ)
    (∀ α, 0 < (k α).re ∧ (k α).im = 0) ∧
      IsCompletelyPositive (pauliChannelOp k) ∧
      IsTracePreservingOp (pauliChannelOp k) := by
  intro k
  have hpos : ∀ α, 0 < (k α).re ∧ (k α).im = 0 := fun _ ↦ by norm_num [k]
  have htr : ∑ α : Fin 4, k α = 2 := by norm_num [k]
  exact ⟨hpos, isCompletelyPositive_and_isTracePreservingOp_pauliChannelOp hpos htr⟩

end PauliChannel

end Papers.arxiv_2408_03086
