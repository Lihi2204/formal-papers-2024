module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import Papers.arxiv_2411_11663.CartanBorelExterior
public import Papers.arxiv_2411_11663.Examples
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson

import PaperLib.RepresentationTheory.Rep.DirectSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Theorem 1.5, Box-Choice Corollaries, Algorithm 1, and `GL_m(ℂ)` Hom-Multiplicity

This module completes the formalization, under standard Lean axioms, of Section 1
(`\label{thm:main}`, box-choice remarks, Algorithm 1 `\label{a:alg1}`, and
`\mathrm{GL}_m(\mathbb{C})` representation multiplicities) of Calvert–Grizelj–Krutov–Pandžić
(`arXiv:2411.11663v1`):

- **Inverse Schur evaluation matrix and spin-component projections**:
  `schurEvalInvMatrix`, two-sided inverse identities against `schurEvalMatrix`, the primitive
  idempotents `cliffordSpinProj` in `Cl(𝔭)^𝔨`, and the expansion of `alphaSchur` and
  `alphaSchur hk lam * alphaSchur hk mu` in `{cliffordSpinProj hk σ}`.
- **Degree-filtered Schubert/Hadamard theorem over any characteristic-zero field `K`**:
  `boxSchurDegProj`, `boxSchurSubspaceDegProj`, `alphaBoxEquiv`,
  `shiftedBasis_mul_degProj_eq_schubertClass_mul_field`, `hadamard_degProj_eq_schubertClass_mul`,
  and `hadamard_degProj_eq_lrCoeff`.
- **Theorem 1.5**:
  Hadamard multiplication in `(⋀ 𝔭)^𝔨` (`theorem_main_hadamard_exteriorInvariants`) and in
  `(⋀ 𝔭^*)^𝔨` (`theorem_main_hadamard_exteriorDualInvariants`), the linear-isomorphism form on
  `boxSchurSubspace` (`theorem_main_boxSchurSubspace_hadamard`,
  `theorem_main_schubertRing_hadamard`, `theorem_main_matrix_equation`), and the `n × (n - k)` vs.
  `k × (n - k)` box discrepancy witness `thmMain_box_dimension_erratum`.
- **Box-choice corollaries (`main.tex`, lines 628–631)**:
  `fitsInBox_of_card_le`, `lrCoeff_recovered_at_double_degree_box` (recovering `c_{λ, μ}^ν` for
  arbitrary Young diagrams `λ, μ, ν` via `n = 2(|λ| + |μ|)`, `k = |λ| + |μ|`), and
  `lrCoeff_recovered_in_containing_box`.
- **Algorithm 1 & errata**:
  `algorithm1Repaired`, `algorithm1Repaired_eq_lrCoeff`, plus witnesses
  `alg1_source_rho_length_and_noninjective` (duplicated `(n + 1)`-entry `ρ` typo) and
  `alg1_untransposed_mulVec_counterexample_ex31` (row/column matrix-transpose discrepancy).
- **Non-vacuity (`n = 4, k = 2`) & `GL_m(ℂ)` Hom-multiplicity**:
  `nonvacuity_four_two` and `finrank_intertwiningMap_weylRepOfShape_tprod`.

## Main declarations

- `Papers.arxiv_2411_11663.schurEvalInvMatrix`,
  `Papers.arxiv_2411_11663.cliffordSpinProj`,
  `Papers.arxiv_2411_11663.boxSchurDegProj`,
  `Papers.arxiv_2411_11663.boxSchurSubspaceDegProj`,
  `Papers.arxiv_2411_11663.alphaBoxEquiv`,
  `Papers.arxiv_2411_11663.hadamard_degProj_eq_schubertClass_mul`,
  `Papers.arxiv_2411_11663.hadamard_degProj_eq_lrCoeff`.
- `Papers.arxiv_2411_11663.theorem_main_hadamard_exteriorInvariants`,
  `Papers.arxiv_2411_11663.theorem_main_hadamard_exteriorDualInvariants`,
  `Papers.arxiv_2411_11663.theorem_main_boxSchurSubspace_hadamard`,
  `Papers.arxiv_2411_11663.theorem_main_schubertRing_hadamard`,
  `Papers.arxiv_2411_11663.theorem_main_matrix_equation`,
  `Papers.arxiv_2411_11663.thmMain_box_dimension_erratum`.
- `Papers.arxiv_2411_11663.fitsInBox_of_card_le`,
  `Papers.arxiv_2411_11663.lrCoeff_recovered_at_double_degree_box`,
  `Papers.arxiv_2411_11663.lrCoeff_recovered_in_containing_box`.
- `Papers.arxiv_2411_11663.algorithm1Repaired`,
  `Papers.arxiv_2411_11663.algorithm1Repaired_eq_lrCoeff`,
  `Papers.arxiv_2411_11663.alg1SourceRhoList`,
  `Papers.arxiv_2411_11663.alg1_source_rho_length_and_noninjective`,
  `Papers.arxiv_2411_11663.alg1_untransposed_mulVec_counterexample_ex31`.
- `Papers.arxiv_2411_11663.nonvacuity_four_two`,
  `Papers.arxiv_2411_11663.finrank_intertwiningMap_weylRepOfShape_tprod`.

## Source correspondence

- `main.tex` (`arXiv:2411.11663v1`):
  - Section 1, lines 563–566 (`\dim\Hom_{GL_m(\mathbb{C})}(V_\nu, V_\lambda \otimes V_\mu) =
    c^\nu_{\lambda\mu}`): `finrank_intertwiningMap_weylRepOfShape_tprod`.
  - Section 1, Theorem 1.5 (`\label{thm:main}`, lines 608–620):
    `theorem_main_hadamard_exteriorInvariants`, `theorem_main_hadamard_exteriorDualInvariants`,
    `theorem_main_boxSchurSubspace_hadamard`, `theorem_main_schubertRing_hadamard`,
    `theorem_main_matrix_equation`, `thmMain_box_dimension_erratum`.
  - Section 1, box-choice corollaries (lines 628–631): `fitsInBox_of_card_le`,
    `lrCoeff_recovered_at_double_degree_box`, `lrCoeff_recovered_in_containing_box`.
  - Section 1, Algorithm 1 (`\label{a:alg1}`, lines 635–665): `algorithm1Repaired`,
    `algorithm1Repaired_eq_lrCoeff`, `alg1SourceRhoList`,
    `alg1_source_rho_length_and_noninjective`, `alg1_untransposed_mulVec_counterexample_ex31`.

## Formalization Notes

- In Theorem 1.5 (`main.tex`, line 616, `arXiv:2411.11663v1`), the
  box index reads `\mathcal{P}_{n \times (n - k)}` instead of `\mathcal{P}_{k \times (n - k)}`
  (`thmMain_box_dimension_erratum`).
- In Algorithm 1 (`main.tex`, lines 643, 650, 653, 657,
  `arXiv:2411.11663v1`): (a) line 643 lists `n + 1` coordinates with a duplicated last coordinate
  and `+ 1` shift (`alg1_source_rho_length_and_noninjective`); (b) line 650 indexes `M[i, j] =
  Poly[i](Pts[j])` with partitions in rows and shuffles in columns, while lines 653 and 657
  multiply on the left by `M` and `M^{-1}` rather than `Mᵀ` and `(Mᵀ)⁻¹`
  (`alg1_untransposed_mulVec_counterexample_ex31`, repaired by `algorithm1Repaired`).
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix
open scoped DirectSum TensorProduct

/-! ### Inverse Schur Evaluation Matrix and Orthogonal Spin Projections -/

section InverseMatrixAndProjections

private noncomputable def schurEvalSquare (K : Type*) [CommRing K] (k m : ℕ)
    (ρ : Fin (k + m) → K) : Matrix (shuffles k m) (shuffles k m) K :=
  (schurEvalMatrix K k m ρ).submatrix id (boxDiagramEquivShuffle k m).symm

/-- Inverse of the Schur evaluation matrix `schurEvalMatrix K k m ρ`, of type
`Matrix (BoxDiagram k m) (shuffles k m) K`. -/
noncomputable def schurEvalInvMatrix (K : Type*) [Field K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (_hρ : Function.Injective ρ) :
    Matrix (YoungDiagram.BoxDiagram k m) (shuffles k m) K :=
  ((schurEvalSquare K k m ρ)⁻¹).submatrix (boxDiagramEquivShuffle k m) id

/-- Left-inverse matrix identity `schurEvalInvMatrix * schurEvalMatrix = 1`. -/
@[simp] theorem schurEvalInvMatrix_mul_schurEvalMatrix (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    schurEvalInvMatrix K k m hρ * schurEvalMatrix K k m ρ = 1 := by
  have hu : IsUnit (schurEvalSquare K k m ρ) := isUnit_schurEvalMatrix K k m hρ
  have hinv : (schurEvalSquare K k m ρ)⁻¹ * schurEvalSquare K k m ρ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (schurEvalSquare K k m ρ)).mp hu)
  ext lam mu
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ σ : shuffles k m,
      schurEvalInvMatrix K k m hρ lam σ * schurEvalMatrix K k m ρ σ mu) =
      ∑ σ : shuffles k m,
        (schurEvalSquare K k m ρ)⁻¹ (boxDiagramEquivShuffle k m lam) σ *
          schurEvalSquare K k m ρ σ (boxDiagramEquivShuffle k m mu) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [schurEvalInvMatrix, schurEvalSquare, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply]
  rw [hsum, ← Matrix.mul_apply, hinv, Matrix.one_apply]
  simp [(boxDiagramEquivShuffle k m).injective.eq_iff]

/-- Right-inverse matrix identity `schurEvalMatrix * schurEvalInvMatrix = 1`. -/
@[simp] theorem schurEvalMatrix_mul_schurEvalInvMatrix (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) :
    schurEvalMatrix K k m ρ * schurEvalInvMatrix K k m hρ = 1 := by
  have hu : IsUnit (schurEvalSquare K k m ρ) := isUnit_schurEvalMatrix K k m hρ
  have hinv : schurEvalSquare K k m ρ * (schurEvalSquare K k m ρ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (schurEvalSquare K k m ρ)).mp hu)
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ lam : YoungDiagram.BoxDiagram k m,
      schurEvalMatrix K k m ρ σ lam * schurEvalInvMatrix K k m hρ lam τ) =
      ∑ κ : shuffles k m,
        schurEvalSquare K k m ρ σ κ * (schurEvalSquare K k m ρ)⁻¹ κ τ := by
    refine (Equiv.sum_comp (boxDiagramEquivShuffle k m).symm
      (fun lam ↦ schurEvalMatrix K k m ρ σ lam * schurEvalInvMatrix K k m hρ lam τ)).symm.trans
      (Finset.sum_congr rfl fun κ _ ↦ ?_)
    simp only [schurEvalInvMatrix, schurEvalSquare, Matrix.submatrix_apply, id_eq,
      Equiv.apply_symm_apply]
  rw [hsum, ← Matrix.mul_apply, hinv, Matrix.one_apply]

/-- Cancellation `schurEvalInvMatrix *ᵥ (schurEvalMatrix *ᵥ v) = v`. -/
theorem mulVec_schurEvalInvMatrix_cancel (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (v : YoungDiagram.BoxDiagram k m → K) :
    schurEvalInvMatrix K k m hρ *ᵥ (schurEvalMatrix K k m ρ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, schurEvalInvMatrix_mul_schurEvalMatrix K k m hρ, Matrix.one_mulVec]

/-- Cancellation `schurEvalMatrix *ᵥ (schurEvalInvMatrix *ᵥ w) = w`. -/
theorem mulVec_schurEvalMatrix_cancel (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) (w : shuffles k m → K) :
    schurEvalMatrix K k m ρ *ᵥ (schurEvalInvMatrix K k m hρ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, schurEvalMatrix_mul_schurEvalInvMatrix K k m hρ, Matrix.one_mulVec]

/-- Orthogonal spin-component idempotent `\pr_σ ∈ Cl(𝔭)^𝔨` corresponding under
`cliffordInvariantsEquivShufflePi hk` to the indicator `Pi.single σ 1`. -/
noncomputable def cliffordSpinProj {n k : ℕ} (hk : k ≤ n) (σ : shuffles k (n - k)) :
    cliffordInvariants n k :=
  (cliffordInvariantsEquivShufflePi hk).symm (Pi.single σ 1)

@[simp] theorem cliffordInvariantsEquivShufflePi_cliffordSpinProj {n k : ℕ} (hk : k ≤ n)
    (σ : shuffles k (n - k)) :
    cliffordInvariantsEquivShufflePi hk (cliffordSpinProj hk σ) = Pi.single σ 1 :=
  (cliffordInvariantsEquivShufflePi hk).apply_symm_apply _

@[simp] theorem cliffordSpinProj_mul_same {n k : ℕ} (hk : k ≤ n) (σ : shuffles k (n - k)) :
    cliffordSpinProj hk σ * cliffordSpinProj hk σ = cliffordSpinProj hk σ := by
  apply (cliffordInvariantsEquivShufflePi hk).injective
  rw [map_mul, cliffordInvariantsEquivShufflePi_cliffordSpinProj]
  ext τ
  simp [Pi.single_apply]

theorem cliffordSpinProj_mul_ne {n k : ℕ} (hk : k ≤ n) {σ τ : shuffles k (n - k)} (h : σ ≠ τ) :
    cliffordSpinProj hk σ * cliffordSpinProj hk τ = 0 := by
  apply (cliffordInvariantsEquivShufflePi hk).injective
  ext κ
  rw [map_mul, map_zero, Pi.zero_apply, Pi.mul_apply,
    cliffordInvariantsEquivShufflePi_cliffordSpinProj,
    cliffordInvariantsEquivShufflePi_cliffordSpinProj]
  by_cases hσ : κ = σ
  · subst hσ; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hσ]

/-- Expansion of `alphaSchur hk lam` in the orthogonal projection basis `{cliffordSpinProj hk σ}`
using the matrix `M = schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k)))`. -/
theorem alphaSchur_eq_sum_cliffordSpinProj {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    alphaSchur hk lam =
      ∑ σ : shuffles k (n - k),
        schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ lam •
          cliffordSpinProj hk σ := by
  apply (cliffordInvariantsEquivShufflePi hk).injective
  ext τ
  rw [alphaSchur_def, cliffordInvariantsEquivShufflePi_alphaWeylHom, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul,
    cliffordInvariantsEquivShufflePi_cliffordSpinProj, Pi.single_apply]
  rw [Finset.sum_eq_single τ]
  · simp [schurEvalMatrix_apply]
  · intro σ _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Clifford product of `alphaSchur hk lam` and `alphaSchur hk mu` expressed as the Hadamard
product in `{cliffordSpinProj hk σ}`. -/
theorem alphaSchur_mul_eq_sum_hadamard {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    alphaSchur hk lam * alphaSchur hk mu =
      ∑ σ : shuffles k (n - k),
        (schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ lam *
          schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ mu) •
          cliffordSpinProj hk σ := by
  rw [alphaSchur_eq_sum_cliffordSpinProj hk lam, alphaSchur_eq_sum_cliffordSpinProj hk mu]
  apply (cliffordInvariantsEquivShufflePi hk).injective
  ext τ
  simp only [map_mul, map_sum, map_smul, Finset.sum_apply, Pi.mul_apply, Pi.smul_apply,
    smul_eq_mul, cliffordInvariantsEquivShufflePi_cliffordSpinProj, Pi.single_apply, mul_boole,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end InverseMatrixAndProjections

/-! ### Degree Projection and Field-General Schubert/Hadamard Multiplication -/

section DegreeProjAndSchubert

/-- Coordinate projection `P_{[d]}` onto partitions of size `d` on
`YoungDiagram.BoxDiagram k m → K`. -/
noncomputable def boxSchurDegProj (K : Type*) [CommRing K] (k m d : ℕ) :
    (YoungDiagram.BoxDiagram k m → K) →ₗ[K] (YoungDiagram.BoxDiagram k m → K) where
  toFun v ν := if ν.1.card = d then v ν else 0
  map_add' u v := by ext ν; by_cases h : ν.1.card = d <;> simp [h]
  map_smul' c v := by ext ν; by_cases h : ν.1.card = d <;> simp [h]

@[simp, grind =] theorem boxSchurDegProj_apply (K : Type*) [CommRing K] (k m d : ℕ)
    (v : YoungDiagram.BoxDiagram k m → K) (ν : YoungDiagram.BoxDiagram k m) :
    boxSchurDegProj K k m d v ν = if ν.1.card = d then v ν else 0 := (rfl)

/-- Homogeneous degree-`d` projection `P_{[d]}` on the polynomial space `boxSchurSubspace K k m`
(`\mathcal{P}_{k × m}`). -/
noncomputable def boxSchurSubspaceDegProj (K : Type*) [CommRing K] (k m d : ℕ) :
    boxSchurSubspace K k m →ₗ[K] boxSchurSubspace K k m :=
  (boxSchurBasis K k m).constr K fun ν ↦
    if ν.1.card = d then boxSchurBasis K k m ν else 0

@[simp] theorem boxSchurSubspaceDegProj_basis (K : Type*) [CommRing K] (k m d : ℕ)
    (ν : YoungDiagram.BoxDiagram k m) :
    boxSchurSubspaceDegProj K k m d (boxSchurBasis K k m ν) =
      if ν.1.card = d then boxSchurBasis K k m ν else 0 := by
  rw [boxSchurSubspaceDegProj, Module.Basis.constr_basis]

theorem boxSchurSubspaceDegProj_equivFun_symm (K : Type*) [CommRing K] (k m d : ℕ)
    (v : YoungDiagram.BoxDiagram k m → K) :
    boxSchurSubspaceDegProj K k m d ((boxSchurBasis K k m).equivFun.symm v) =
      (boxSchurBasis K k m).equivFun.symm (boxSchurDegProj K k m d v) := by
  rw [(boxSchurBasis K k m).equivFun_symm_apply, (boxSchurBasis K k m).equivFun_symm_apply,
    map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, boxSchurSubspaceDegProj_basis, boxSchurDegProj_apply]
  split_ifs <;> simp

/-- Linear isomorphism `\mathcal{P}_{k × (n - k)} ≃ₗ[ℂ] Cl(𝔭)^𝔨` induced by `alphaWeylHom`
sending `s_λ` to `α(s_λ)`. -/
noncomputable def alphaBoxEquiv {n k : ℕ} (hk : k ≤ n) :
    boxSchurSubspace ℂ k (n - k) ≃ₗ[ℂ] cliffordInvariants n k :=
  (boxSchurBasis ℂ k (n - k)).equiv (alphaSchurBasis hk) (Equiv.refl _)

@[simp] theorem alphaBoxEquiv_basis {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) lam) = alphaSchur hk lam := by
  rw [alphaBoxEquiv, Module.Basis.equiv_apply, Equiv.refl_apply, alphaSchurBasis_apply]

theorem alphaBoxEquiv_apply {n k : ℕ} (hk : k ≤ n) (p : boxSchurSubspace ℂ k (n - k)) :
    alphaBoxEquiv hk p = alphaWeylHom hk p.1 := by
  conv_lhs => rw [← (boxSchurBasis ℂ k (n - k)).sum_repr p, ← LinearEquiv.coe_toLinearMap,
    map_sum]
  conv_rhs =>
    rw [← (boxSchurBasis ℂ k (n - k)).sum_repr p, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul (alphaBoxEquiv hk).toLinearMap, LinearEquiv.coe_toLinearMap,
    alphaBoxEquiv_basis, alphaSchur_def, SetLike.val_smul, map_smul, coe_boxSchurBasis_apply]

private theorem firstVarsSchur_symmInvariants_hom (K : Type*) [Field K] (k m : ℕ)
    (ν : YoungDiagram.BoxDiagram k m) :
    ((symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
      (firstVarsSchur K k m ν.1)).1 ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (Module.Dual K (Fin (k + m) → K)) ν.1.card := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff (b := stdDualBasis K (k + m)),
    ← coe_symmetricAlgebraInvariantsEquivWeylInvariants_apply K k m
      (e.symm (firstVarsSchur K k m ν.1)),
    e.apply_symm_apply, coe_firstVarsSchur]
  exact TauCeti.isHomogeneous_diagramSchurPoly.rename_isHomogeneous

private theorem top_le_span_positiveWeylIdeal_firstVarsSchur_field
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) :
    ⊤ ≤ Submodule.span K
      (Set.range fun ν : YoungDiagram.BoxDiagram k m ↦
        Ideal.Quotient.mk
          (positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m))
          ((symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
            (firstVarsSchur K k m ν.1))) := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let b : YoungDiagram.BoxDiagram k m →
      Representation.symmetricAlgebraInvariants
        ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) :=
    fun ν ↦ e.symm (firstVarsSchur K k m ν.1)
  rintro q -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  let bPos := basisQuotientTypeAPositiveIdeal K k m
  let α := fun ν ↦ bPos.repr (Ideal.Quotient.mk (typeAPositiveIdeal K k m) (e p)) ν
  have hmem_pos : p - ∑ ν, α ν • b ν ∈
      positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m) := by
    rw [← comap_typeAPositiveIdeal K k m, Ideal.mem_comap]
    change e.toAlgHom (p - ∑ ν, α ν • b ν) ∈ typeAPositiveIdeal K k m
    rw [map_sub, map_sum]
    have hsum : ∑ ν, e.toAlgHom (α ν • b ν) = ∑ ν, α ν • firstVarsSchur K k m ν.1 :=
      Finset.sum_congr rfl fun ν _ ↦ by
        change e.toAlgHom (α ν • e.symm (firstVarsSchur K k m ν.1)) = _
        rw [map_smul]
        exact congrArg (α ν • ·) (e.apply_symm_apply _)
    rw [hsum, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, map_sub,
      map_sum]
    have hsum2 : ∑ ν, (Ideal.Quotient.mkₐ K (typeAPositiveIdeal K k m))
        (α ν • firstVarsSchur K k m ν.1) = ∑ ν, α ν • bPos ν :=
      Finset.sum_congr rfl fun ν _ ↦ by
        rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, basisQuotientTypeAPositiveIdeal_apply]
    rw [hsum2, Ideal.Quotient.mkₐ_eq_mk, bPos.sum_repr]
    exact sub_self _
  have hmem_pos' : Ideal.Quotient.mkₐ K
      (positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m))
      (p - ∑ ν, α ν • b ν) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_pos
  rw [map_sub, map_sum, sub_eq_zero] at hmem_pos'
  simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk] at hmem_pos'
  rw [hmem_pos']
  exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

private theorem sub_topDeg_mem_positiveWeylIdeal_field {ι : Type*} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) {ρ : Fin (k + m) → K}
    (hρ : Function.Injective ρ)
    (b : ι → Representation.symmetricAlgebraInvariants
      ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype))
    (deg : ι → ℕ)
    (hb_hom : ∀ ν : ι, (b ν).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K
      (Module.Dual K (Fin (k + m) → K)) (deg ν))
    (lam mu : ι) (c' : ι → K)
    (r' : Representation.symmetricAlgebraInvariants
      ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype))
    (hc'_zero : ∀ ν : ι, deg lam + deg mu < deg ν → c' ν = 0)
    (hr'_mem : r' ∈ shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
      (Module.Dual.eval K (Fin (k + m) → K) ρ))
    (hprod_eq : b lam * b mu = ∑ ν, c' ν • b ν + r') :
    b lam * b mu - ∑ ν, (if deg ν = deg lam + deg mu then c' ν else 0) • b ν ∈
      positiveWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m) := by
  set d := deg lam + deg mu
  have hprod_hom : (b lam * b mu).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K
      (Module.Dual K (Fin (k + m) → K)) d := by
    rw [Subalgebra.coe_mul]
    exact SetLike.GradedMul.mul_mem (hb_hom lam) (hb_hom mu)
  have hprod_filt : b lam * b mu ∈
      invariantsFiltration (permWeightAction K (k + m)).dual (youngSubgroup k m) d := by
    rw [mem_invariantsFiltration_iff]
    exact TauCeti.Algebra.range_pow_le_wordFiltration _ d hprod_hom
  have hP_hom : (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν).1 ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Module.Dual K (Fin (k + m) → K)) d := by
    rw [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum]
    refine sub_mem hprod_hom (Submodule.sum_mem _ fun ν _ ↦ ?_)
    rw [SetLike.val_smul]
    split_ifs with hν
    · rw [← hν]; exact Submodule.smul_mem _ _ (hb_hom ν)
    · rw [zero_smul]; exact Submodule.zero_mem _
  have hr'_eq : r' = b lam * b mu - ∑ ν, c' ν • b ν := by rw [hprod_eq, add_sub_cancel_left]
  have hr'_filt : r' ∈
      invariantsFiltration (permWeightAction K (k + m)).dual (youngSubgroup k m) d := by
    rw [hr'_eq]
    refine sub_mem hprod_filt (Submodule.sum_mem _ fun ν _ ↦ ?_)
    by_cases hle : deg ν ≤ d
    · refine Submodule.smul_mem _ _ ?_
      rw [mem_invariantsFiltration_iff]
      exact TauCeti.Algebra.wordFiltration_mono _ hle
        (TauCeti.Algebra.range_pow_le_wordFiltration _ (deg ν) (hb_hom ν))
    · rw [hc'_zero ν (not_le.mp hle), zero_smul]; exact Submodule.zero_mem _
  have hPr'_prev :
      (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) - r' ∈
        invariantsFiltrationPrevious (permWeightAction K (k + m)).dual (youngSubgroup k m) d := by
    have hdiff :
        (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) - r' =
          ∑ ν, (c' ν - if deg ν = d then c' ν else 0) • b ν := by
      rw [hr'_eq, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    split_ifs with heq
    · rw [sub_self, zero_smul]; exact Submodule.zero_mem _
    · rw [sub_zero]
      by_cases hlt : deg ν < d
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le _).trans_lt hlt).ne'
        rw [hd', mem_invariantsFiltrationPrevious_iff,
          TauCeti.Algebra.wordFiltrationPrevious_succ]
        exact Submodule.smul_mem _ _ <|
          TauCeti.Algebra.wordFiltration_mono _ (Nat.le_of_lt_succ (hd' ▸ hlt)) <|
            TauCeti.Algebra.range_pow_le_wordFiltration _ (deg ν) (hb_hom ν)
      · rw [hc'_zero ν (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)), zero_smul]
        exact Submodule.zero_mem _
  exact (mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal_dual
    (permWeightAction K (k + m)) (youngSubgroup k m) (shuffles k m)
    (Module.Dual.eval K (Fin (k + m) → K) ρ)
    (pseudoreflectionSubgroup_permWeightAction K (k + m))
    (permWeightAction_injective K (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
    (injective_dual_dual_eval hρ) hP_hom).mpr ⟨r', hr'_mem, hr'_filt, hPr'_prev⟩

private theorem basis_repr_eq_of_eq_sum_field {ι R A : Type*} [Fintype ι]
    [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) (b0 : Module.Basis ι R (A ⧸ I)) (x : A ⧸ I) (c' : ι → R)
    (h : x = ∑ i, c' i • b0 i) (ν : ι) :
    b0.repr x ν = c' ν := by
  classical
  change ((Finsupp.lapply ν : (ι →₀ R) →ₗ[R] R).comp b0.repr.toLinearMap) x = c' ν
  rw [h, map_sum, Finset.sum_eq_single ν]
  · simp
  · intro i _ hne
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem quotient_basis_mul_eq_sum_field {ι R A : Type*} [Fintype ι]
    [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) (f : ι → A) (b0 : Module.Basis ι R (A ⧸ I))
    (hb0 : ∀ i, b0 i = Ideal.Quotient.mk I (f i))
    (i j : ι) (c' : ι → R) (r : A) (hr : r ∈ I)
    (hprod : f i * f j = (∑ x, c' x • f x) + r) :
    b0 i * b0 j = ∑ x, c' x • b0 x := by
  let π := Ideal.Quotient.mkₐ R I
  have hb0' : ∀ x, b0 x = π (f x) := hb0
  rw [hb0' i, hb0' j, ← map_mul, hprod, map_add, map_sum]
  have hr0 : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
  rw [hr0, add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hb0' x]

private theorem algEquiv_quotient_mul_eq_sum_field {ι R A B : Type*} [Fintype ι]
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (I : Ideal A) (φ : (A ⧸ I) ≃ₐ[R] B) (f : ι → A) (g : ι → B)
    (hφ : ∀ x, φ (Ideal.Quotient.mk I (f x)) = g x)
    (i j : ι) (w : ι → R)
    (hmem : f i * f j - ∑ x, w x • f x ∈ I) :
    ∑ x, w x • g x = g i * g j := by
  let π := Ideal.Quotient.mkₐ R I
  have hφ' : ∀ x, φ (π (f x)) = g x := hφ
  have h0 : φ (π (f i * f j - ∑ x, w x • f x)) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, map_mul, map_sum, map_sub, map_mul, map_sum, sub_eq_zero] at h0
  symm
  rw [← hφ' i, ← hφ' j, h0]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, hφ' x]

private theorem shiftedBasis_mul_repr_eq_field
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) {ρ : Fin (k + m) → K}
    (hρ : Function.Injective ρ) (lam mu : YoungDiagram.BoxDiagram k m)
    (c' : YoungDiagram.BoxDiagram k m → K)
    (r' : Representation.symmetricAlgebraInvariants
      ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype))
    (hr'_mem : r' ∈ shiftedWeylIdeal (permWeightAction K (k + m)).dual (youngSubgroup k m)
      (Module.Dual.eval K (Fin (k + m) → K) ρ))
    (hprod_eq :
      (symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
          (firstVarsSchur K k m lam.1) *
        (symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
          (firstVarsSchur K k m mu.1) =
        ∑ x, c' x •
          (symmetricAlgebraInvariantsEquivWeylInvariants K k m).symm
            (firstVarsSchur K k m x.1) + r') :
    (fun ν ↦ (basisQuotientTypeAShiftedIdeal K k m hρ).repr
      (basisQuotientTypeAShiftedIdeal K k m hρ lam *
        basisQuotientTypeAShiftedIdeal K k m hρ mu) ν) = c' := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let bShift := basisQuotientTypeAShiftedIdeal K k m hρ
  have her' : e.toAlgHom r' ∈ typeAShiftedIdeal K k m ρ := by
    have hcomap := comap_typeAShiftedIdeal K k m ρ
    have hmem : r' ∈ (typeAShiftedIdeal K k m ρ).comap e.toRingHom := by rwa [hcomap]
    exact hmem
  have he_prod := congrArg e.toAlgHom hprod_eq
  rw [map_add, map_mul, map_sum] at he_prod
  have hsum_e : ∑ x, e.toAlgHom (c' x • e.symm (firstVarsSchur K k m x.1)) =
      ∑ x, c' x • firstVarsSchur K k m x.1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [map_smul]
      exact congrArg (c' x • ·) (e.apply_symm_apply _)
  have hlhs_e :
      e.toAlgHom (e.symm (firstVarsSchur K k m lam.1)) *
        e.toAlgHom (e.symm (firstVarsSchur K k m mu.1)) =
      firstVarsSchur K k m lam.1 * firstVarsSchur K k m mu.1 := by
    change e (e.symm (firstVarsSchur K k m lam.1)) *
        e (e.symm (firstVarsSchur K k m mu.1)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [hlhs_e, hsum_e] at he_prod
  have hq_shift : bShift lam * bShift mu = ∑ x, c' x • bShift x :=
    quotient_basis_mul_eq_sum_field (typeAShiftedIdeal K k m ρ)
      (fun ν : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur K k m ν.1) bShift
      (basisQuotientTypeAShiftedIdeal_apply K k m hρ) lam mu c' (e.toAlgHom r') her' he_prod
  funext ν
  exact basis_repr_eq_of_eq_sum_field (typeAShiftedIdeal K k m ρ) bShift
    (bShift lam * bShift mu) c' hq_shift ν

/-- General-field filtration and Schubert-product theorem for `basisQuotientTypeAShiftedIdeal` over
any field `K` of characteristic zero and any injective weight `ρ : Fin (k + m) → K`. -/
theorem shiftedBasis_mul_degProj_eq_schubertClass_mul_field
    (K : Type*) [Field K] [CharZero K] (k m : ℕ) {ρ : Fin (k + m) → K}
    (hρ : Function.Injective ρ) (lam mu : YoungDiagram.BoxDiagram k m) :
    let bShift := basisQuotientTypeAShiftedIdeal K k m hρ
    let c : YoungDiagram.BoxDiagram k m → K :=
      fun ν ↦ bShift.repr (bShift lam * bShift mu) ν
    (∀ ν : YoungDiagram.BoxDiagram k m, lam.1.card + mu.1.card < ν.1.card → c ν = 0) ∧
      (∑ ν : YoungDiagram.BoxDiagram k m,
          (if ν.1.card = lam.1.card + mu.1.card then c ν else 0) •
            MvPolynomial.schubertClass K k m ν.1 =
        MvPolynomial.schubertClass K k m lam.1 * MvPolynomial.schubertClass K k m mu.1) := by
  intro bShift c
  let e := symmetricAlgebraInvariantsEquivWeylInvariants K k m
  let b : YoungDiagram.BoxDiagram k m →
      Representation.symmetricAlgebraInvariants
        ((permWeightAction K (k + m)).dual.comp (youngSubgroup k m).subtype) :=
    fun ν ↦ e.symm (firstVarsSchur K k m ν.1)
  let deg : YoungDiagram.BoxDiagram k m → ℕ := fun ν ↦ ν.1.card
  have hb_hom := firstVarsSchur_symmInvariants_hom K k m
  have hb_span := top_le_span_positiveWeylIdeal_firstVarsSchur_field K k m
  set d := deg lam + deg mu
  have hprod_filt : b lam * b mu ∈
      invariantsFiltration (permWeightAction K (k + m)).dual (youngSubgroup k m) d := by
    rw [mem_invariantsFiltration_iff]
    exact TauCeti.Algebra.range_pow_le_wordFiltration _ d <| by
      rw [Subalgebra.coe_mul]
      exact SetLike.GradedMul.mul_mem (hb_hom lam) (hb_hom mu)
  obtain ⟨c', r', hc'_zero, hr'_mem, hprod_eq⟩ :=
    exists_sum_of_mem_invariantsFiltration_of_span_positiveWeylIdeal
      (permWeightAction K (k + m)).dual (youngSubgroup k m)
      (Module.Dual.eval K (Fin (k + m) → K) ρ) b deg hb_hom hb_span d hprod_filt
  have hc_eq : c = c' :=
    shiftedBasis_mul_repr_eq_field K k m hρ lam mu c' r' hr'_mem hprod_eq
  have hc_zero : ∀ ν : YoungDiagram.BoxDiagram k m, d < deg ν → c ν = 0 := by
    rw [hc_eq]; exact hc'_zero
  refine ⟨hc_zero, ?_⟩
  have hP_pos := sub_topDeg_mem_positiveWeylIdeal_field K k m hρ b deg hb_hom lam mu c' r'
    hc'_zero hr'_mem hprod_eq
  have heP_pos : e.toAlgHom (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) ∈
      typeAPositiveIdeal K k m := by
    have hcomap := comap_typeAPositiveIdeal K k m
    have hmem : b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν ∈
        (typeAPositiveIdeal K k m).comap e.toRingHom := by rwa [hcomap]
    exact hmem
  have heP_eq :
      e.toAlgHom (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) =
        firstVarsSchur K k m lam.1 * firstVarsSchur K k m mu.1 -
          ∑ ν, (if deg ν = d then c ν else 0) • firstVarsSchur K k m ν.1 := by
    rw [hc_eq, map_sub, map_mul, map_sum]
    congr 1
    · change e (b lam) * e (b mu) = _
      dsimp only [b]; rw [e.apply_symm_apply, e.apply_symm_apply]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      change e.toAlgHom
          ((if deg ν = d then c' ν else 0) • e.symm (firstVarsSchur K k m ν.1)) = _
      rw [map_smul]
      exact congrArg ((if deg ν = d then c' ν else 0) • ·) (e.apply_symm_apply _)
  rw [heP_eq] at heP_pos
  exact algEquiv_quotient_mul_eq_sum_field (typeAPositiveIdeal K k m)
    (typeAPositiveQuotientEquivSchubert K k m)
    (fun ν : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur K k m ν.1)
    (fun ν : YoungDiagram.BoxDiagram k m ↦ MvPolynomial.schubertClass K k m ν.1)
    (fun ν ↦ typeAPositiveQuotientEquivSchubert_mk_firstVarsSchur K k m ν.1)
    lam mu (fun ν ↦ if deg ν = d then c ν else 0) heP_pos

private theorem schurEvalMatrix_mulVec_equivFun_symm (K : Type*) [Field K] [CharZero K]
    (k m : ℕ) {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (v : YoungDiagram.BoxDiagram k m → K) :
    schurEvalMatrix K k m ρ *ᵥ v =
      typeAShiftedQuotientAlgEquiv K k m hρ
        ((basisQuotientTypeAShiftedIdeal K k m hρ).equivFun.symm v) := by
  let bShift := basisQuotientTypeAShiftedIdeal K k m hρ
  rw [bShift.equivFun_symm_apply, ← AlgEquiv.coe_toAlgHom (typeAShiftedQuotientAlgEquiv K k m hρ),
    map_sum]
  ext σ
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, AlgEquiv.coe_toAlgHom,
    basisQuotientTypeAShiftedIdeal_apply, typeAShiftedQuotientAlgEquiv_mk, Matrix.row_apply,
    schurEvalMatrix_apply, typeAOrbitEval_apply, mul_comm]

theorem hadamard_eq_basis_mul_repr (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (lam mu : YoungDiagram.BoxDiagram k m) :
    let bShift := basisQuotientTypeAShiftedIdeal K k m hρ
    let M := schurEvalMatrix K k m ρ
    let MInv := schurEvalInvMatrix K k m hρ
    MInv *ᵥ ((M *ᵥ Pi.single lam (1 : K)) * (M *ᵥ Pi.single mu (1 : K))) =
      fun ν ↦ bShift.repr (bShift lam * bShift mu) ν := by
  classical
  intro bShift M MInv
  let φ := typeAShiftedQuotientAlgEquiv K k m hρ
  have hsingle (κ : YoungDiagram.BoxDiagram k m) :
      bShift.equivFun.symm (Pi.single κ (1 : K)) = bShift κ := by
    apply bShift.equivFun.injective; simp [bShift.equivFun_apply]
  set z := MInv *ᵥ ((M *ᵥ Pi.single lam (1 : K)) * (M *ᵥ Pi.single mu (1 : K)))
  have hz_eq : φ (bShift.equivFun.symm z) = φ (bShift lam * bShift mu) := by
    rw [← schurEvalMatrix_mulVec_equivFun_symm, mulVec_schurEvalMatrix_cancel, map_mul,
      ← hsingle lam, ← hsingle mu, ← schurEvalMatrix_mulVec_equivFun_symm,
      ← schurEvalMatrix_mulVec_equivFun_symm]
  have hbe := φ.injective hz_eq
  funext ν
  rw [← hbe, ← bShift.equivFun_apply, (bShift.equivFun.apply_symm_apply z)]

/-- **Hadamard formula in `SchubertRing K k m`**: over any field `K` of characteristic zero and any
injective `ρ : Fin (k + m) → K`, projecting `M⁻¹ *ᵥ ((M *ᵥ e_λ) * (M *ᵥ e_μ))` onto partition size
`|λ| + |μ|` equals `σ_λ * σ_μ`. -/
theorem hadamard_degProj_eq_schubertClass_mul (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ) (lam mu : YoungDiagram.BoxDiagram k m) :
    ∑ ν : YoungDiagram.BoxDiagram k m,
        boxSchurDegProj K k m (lam.1.card + mu.1.card)
          (schurEvalInvMatrix K k m hρ *ᵥ
            ((schurEvalMatrix K k m ρ *ᵥ Pi.single lam 1) *
              (schurEvalMatrix K k m ρ *ᵥ Pi.single mu 1))) ν •
          MvPolynomial.schubertClass K k m ν.1 =
      MvPolynomial.schubertClass K k m lam.1 * MvPolynomial.schubertClass K k m mu.1 := by
  have heq := hadamard_eq_basis_mul_repr K k m hρ lam mu
  obtain ⟨-, hschub⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul_field K k m hρ lam mu
  rw [← hschub]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [boxSchurDegProj_apply, congr_fun heq ν]

/-- **Coordinate recovery of Littlewood–Richardson coefficients**: for all `λ, μ, ν ∈ ℬ(k, m)`
over any field `K` of characteristic zero and injective `ρ`, the degree-`(|λ| + |μ|)` projection of
`M⁻¹ *ᵥ ((M *ᵥ e_λ) * (M *ᵥ e_μ))` at `ν` equals `(Nat.card (LRTableau λ ν μ) : K)`. -/
theorem hadamard_degProj_eq_lrCoeff (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (lam mu ν : YoungDiagram.BoxDiagram k m) :
    boxSchurDegProj K k m (lam.1.card + mu.1.card)
        (schurEvalInvMatrix K k m hρ *ᵥ
          ((schurEvalMatrix K k m ρ *ᵥ Pi.single lam 1) *
            (schurEvalMatrix K k m ρ *ᵥ Pi.single mu 1))) ν =
      (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : K) := by
  have heq := (hadamard_degProj_eq_schubertClass_mul K k m hρ lam mu).trans
    (MvPolynomial.schubertClass_mul_schubertClass K lam mu)
  simp_rw [← MvPolynomial.schubertBasis_apply K k m] at heq
  have hrepr := congrArg
    (fun u ↦ ((Finsupp.lapply ν : _ →ₗ[K] K).comp
      (MvPolynomial.schubertBasis K k m).repr.toLinearMap) u) heq
  simp only [map_sum, map_smul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.lapply_apply,
    Finsupp.single_apply, smul_eq_mul, mul_boole, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hrepr
  exact hrepr

end DegreeProjAndSchubert

/-! ### Theorem 1.5 and Dimension Erratum -/

section TheoremMain

/-- **Theorem 1.5 (`\label{thm:main}`, Part 1 — Exterior algebra `(⋀ 𝔭)^𝔨`)**:
`gr α(s_λ) ∧ gr α(s_μ)` equals the top homogeneous exterior component
`(equivExterior (α(s_λ) •_H α(s_μ)))_{[2|λ| + 2|μ|]}` expressed in the orthogonal projection
basis `{cliffordSpinProj hk σ}`. -/
theorem theorem_main_hadamard_exteriorInvariants {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    grAlphaSchur hk lam * grAlphaSchur hk mu =
      ⟨extComp (2 * lam.1.card + 2 * mu.1.card)
          (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)
            ((∑ σ : shuffles k (n - k),
              (schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ lam *
                schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ mu) •
                cliffordSpinProj hk σ : cliffordInvariants n k).1)),
        extComp_equivExterior_mem_invariants _ _⟩ := by
  rw [grAlphaSchur_wedge_eq_cliffordMul_extComp hk lam mu, ← alphaSchur_mul_eq_sum_hadamard]

/-- **Theorem 1.5 (`\label{thm:main}`, Part 1 — Cohomology model `(⋀ 𝔭^*)^𝔨`)**:
the same Hadamard multiplication formula inside the Cartan–Borel cohomology model `(⋀ 𝔭^*)^𝔨` of
`Gr(k, ℂ^n)`. -/
theorem theorem_main_hadamard_exteriorDualInvariants {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    exteriorInvariantsEquivDual n k (grAlphaSchur hk lam) *
        exteriorInvariantsEquivDual n k (grAlphaSchur hk mu) =
      exteriorInvariantsEquivDual n k
        ⟨extComp (2 * lam.1.card + 2 * mu.1.card)
            (CliffordAlgebra.equivExterior (isotropyQuadraticForm n k)
              ((∑ σ : shuffles k (n - k),
                (schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ lam *
                  schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) σ mu) •
                  cliffordSpinProj hk σ : cliffordInvariants n k).1)),
          extComp_equivExterior_mem_invariants _ _⟩ := by
  rw [← map_mul, theorem_main_hadamard_exteriorInvariants]

/-- **Theorem 1.5 (`\label{thm:main}`, Part 2 — Linear isomorphism on `boxSchurSubspace`)**:
transporting `α(s_λ) * α(s_μ)` back along `(alphaBoxEquiv hk).symm : Cl(𝔭)^𝔨 →ₗ[ℂ] 𝒫_{k × (n-k)}`
and projecting via `P_{[|λ| + |μ|]}` expands directly in `boxSchurBasis` with Littlewood–Richardson
coefficients `c_{λ, μ}^ν`. -/
theorem theorem_main_boxSchurSubspace_hadamard {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    boxSchurSubspaceDegProj ℂ k (n - k) (lam.1.card + mu.1.card)
        ((alphaBoxEquiv hk).symm
          (alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) lam) *
            alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) mu))) =
      ∑ ν : YoungDiagram.BoxDiagram k (n - k),
        (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) •
          boxSchurBasis ℂ k (n - k) ν := by
  have hM (v : YoungDiagram.BoxDiagram k (n - k) → ℂ) :
      cliffordInvariantsEquivShufflePi hk
          (alphaBoxEquiv hk ((boxSchurBasis ℂ k (n - k)).equivFun.symm v)) =
        schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) *ᵥ v := by
    rw [alphaBoxEquiv_apply, (boxSchurBasis ℂ k (n - k)).equivFun_symm_apply,
      AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
    ext σ
    rw [Finset.sum_apply, Matrix.mulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [SetLike.val_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
      coe_boxSchurBasis_apply, cliffordInvariantsEquivShufflePi_alphaWeylHom,
      typeAOrbitEval_apply, Matrix.row_apply, schurEvalMatrix_apply, mul_comm]
  let w : YoungDiagram.BoxDiagram k (n - k) → ℂ :=
    schurEvalInvMatrix ℂ k (n - k) (weylVector_injective ℂ (k + (n - k))) *ᵥ
      ((schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) *ᵥ Pi.single lam 1) *
        (schurEvalMatrix ℂ k (n - k) (weylVector ℂ (k + (n - k))) *ᵥ Pi.single mu 1))
  have hsingle (κ : YoungDiagram.BoxDiagram k (n - k)) :
      (boxSchurBasis ℂ k (n - k)).equivFun.symm (Pi.single κ 1) =
        boxSchurBasis ℂ k (n - k) κ := by
    apply (boxSchurBasis ℂ k (n - k)).equivFun.injective
    simp [Module.Basis.equivFun_apply]
  have hw_eq : (alphaBoxEquiv hk).symm
      (alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) lam) *
        alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) mu)) =
      (boxSchurBasis ℂ k (n - k)).equivFun.symm w := by
    apply (cliffordInvariantsEquivShufflePi hk).injective.comp (alphaBoxEquiv hk).injective
    dsimp only [Function.comp_apply]
    rw [(alphaBoxEquiv hk).apply_symm_apply, hM w, mulVec_schurEvalMatrix_cancel, map_mul,
      ← hsingle lam, ← hsingle mu, hM (Pi.single lam 1), hM (Pi.single mu 1)]
  rw [hw_eq, boxSchurSubspaceDegProj_equivFun_symm,
    (boxSchurBasis ℂ k (n - k)).equivFun_symm_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hadamard_degProj_eq_lrCoeff ℂ k (n - k) (weylVector_injective ℂ (k + (n - k))) lam mu ν]

/-- **Theorem 1.5 (`\label{thm:main}`, Part 2 — Cohomology ring `H^*(Gr(k, ℂ^n))`)**:
passing `theorem_main_boxSchurSubspace_hadamard` to `SchubertRing ℂ k (n - k)` yields
`σ_λ * σ_μ`. -/
theorem theorem_main_schubertRing_hadamard {n k : ℕ} (hk : k ≤ n)
    (lam mu : YoungDiagram.BoxDiagram k (n - k)) :
    typeAPositiveQuotientEquivSchubert ℂ k (n - k)
        (Ideal.Quotient.mk (typeAPositiveIdeal ℂ k (n - k))
          (boxSchurSubspaceDegProj ℂ k (n - k) (lam.1.card + mu.1.card)
            ((alphaBoxEquiv hk).symm
              (alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) lam) *
                alphaBoxEquiv hk (boxSchurBasis ℂ k (n - k) mu)))).1) =
      MvPolynomial.schubertClass ℂ k (n - k) lam.1 *
        MvPolynomial.schubertClass ℂ k (n - k) mu.1 := by
  rw [theorem_main_boxSchurSubspace_hadamard hk lam mu, AddSubmonoidClass.coe_finsetSum,
    ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum,
    ← AlgEquiv.coe_toAlgHom (typeAPositiveQuotientEquivSchubert ℂ k (n - k)), map_sum,
    MvPolynomial.schubertClass_mul_schubertClass ℂ lam mu]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [SetLike.val_smul, AlgEquiv.coe_toAlgHom, coe_boxSchurBasis_apply]
  have h1 : (typeAPositiveQuotientEquivSchubert ℂ k (n - k)).toLinearEquiv.toLinearMap
      ((Ideal.Quotient.mkₐ ℂ (typeAPositiveIdeal ℂ k (n - k))).toLinearMap
        (firstVarsSchur ℂ k (n - k) ν.1)) =
      MvPolynomial.schubertClass ℂ k (n - k) ν.1 := by
    change typeAPositiveQuotientEquivSchubert ℂ k (n - k)
        (Ideal.Quotient.mkₐ ℂ (typeAPositiveIdeal ℂ k (n - k))
          (firstVarsSchur ℂ k (n - k) ν.1)) = _
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact typeAPositiveQuotientEquivSchubert_mk_firstVarsSchur ℂ k (n - k) ν.1
  change (typeAPositiveQuotientEquivSchubert ℂ k (n - k)).toLinearEquiv.toLinearMap
      ((Ideal.Quotient.mkₐ ℂ (typeAPositiveIdeal ℂ k (n - k))).toLinearMap
        ((Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) •
          firstVarsSchur ℂ k (n - k) ν.1)) = _
  rw [LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg ((Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : ℂ) • ·) h1

/-- **Theorem 1.5 (`\label{thm:main}`, Part 2 — Matrix-Hadamard form on `boxSchurSubspace`)**:
explicit matrix formulation `P_{[|λ| + |μ|]} M⁻¹ (M e_λ •_H M e_μ)` over any field `K` of
characteristic zero and any injective weight `ρ`. -/
theorem theorem_main_matrix_equation (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    {ρ : Fin (k + m) → K} (hρ : Function.Injective ρ)
    (lam mu : YoungDiagram.BoxDiagram k m) :
    boxSchurSubspaceDegProj K k m (lam.1.card + mu.1.card)
        ((boxSchurBasis K k m).equivFun.symm
          (schurEvalInvMatrix K k m hρ *ᵥ
            ((schurEvalMatrix K k m ρ *ᵥ Pi.single lam 1) *
              (schurEvalMatrix K k m ρ *ᵥ Pi.single mu 1)))) =
      ∑ ν : YoungDiagram.BoxDiagram k m,
        (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : K) • boxSchurBasis K k m ν := by
  rw [boxSchurSubspaceDegProj_equivFun_symm, (boxSchurBasis K k m).equivFun_symm_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hadamard_degProj_eq_lrCoeff K k m hρ lam mu ν]

/-- **Erratum witness for Theorem 1.5 (`main.tex`, line 616)**: the text writes
`\mathcal{P}_{n \times (n - k)}` instead of `\mathcal{P}_{k \times (n - k)}`. For `(n, k) = (4, 2)`
the `4 × 2` box has `15` partitions whereas `dim_ℂ Cl(𝔭)^𝔨 = 6`. -/
theorem thmMain_box_dimension_erratum :
    Fintype.card (YoungDiagram.BoxDiagram 4 2) = 15 ∧
      Module.finrank ℂ (cliffordInvariants 4 2) = 6 ∧
      Fintype.card (YoungDiagram.BoxDiagram 4 2) ≠ Module.finrank ℂ (cliffordInvariants 4 2) := by
  have h1 : Fintype.card (YoungDiagram.BoxDiagram 4 2) = 15 := by
    rw [YoungDiagram.BoxDiagram.card_boxDiagram]
    decide
  have h2 : Module.finrank ℂ (cliffordInvariants 4 2) = 6 := by
    rw [finrank_cliffordInvariants (by decide)]
    decide
  omega

end TheoremMain

/-! ### Box-Choice Corollaries (`main.tex`, lines 628–631) -/

section BoxChoiceCorollaries

/-- Any Young diagram of size at most `d` fits in the `d × d` square box. -/
theorem fitsInBox_of_card_le {μ : YoungDiagram} {d : ℕ} (hd : μ.card ≤ d) :
    μ.FitsInBox d d := by
  have hcol : μ.colLen 0 ≤ μ.card := by
    have hsub : (Finset.range (μ.colLen 0)).image (fun i ↦ (i, 0)) ⊆ μ.cells := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      exact Finset.mem_range.mp hi
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_range] at hcard
    exact hcard
  have hrow : μ.rowLen 0 ≤ μ.card := by
    have hsub : (Finset.range (μ.rowLen 0)).image (fun j ↦ (0, j)) ⊆ μ.cells := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      exact Finset.mem_range.mp hj
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_range] at hcard
    exact hcard
  exact YoungDiagram.fitsInBox_iff.mpr ⟨hcol.trans hd, hrow.trans hd⟩

/-- **Double-degree box corollary (`n = 2(|λ| + |μ|)`, `k = |λ| + |μ|`)**: for arbitrary Young
diagrams `λ, μ, ν` with no box hypotheses, running the Hadamard formula in `BoxDiagram d d`
(`d = |λ| + |μ|`) recovers `(Nat.card (LRTableau λ ν μ) : K)`. -/
theorem lrCoeff_recovered_at_double_degree_box (K : Type*) [Field K] [CharZero K]
    (lam mu ν : YoungDiagram) :
    let d := lam.card + mu.card
    let hlam : lam.FitsInBox d d := fitsInBox_of_card_le (Nat.le_add_right _ _)
    let hmu : mu.FitsInBox d d := fitsInBox_of_card_le (Nat.le_add_left _ _)
    (if hν : ν.colLen 0 ≤ d ∧ ν.rowLen 0 ≤ d then
      boxSchurDegProj K d d d
        (schurEvalInvMatrix K d d (weylVector_injective K (d + d)) *ᵥ
          ((schurEvalMatrix K d d (weylVector K (d + d)) *ᵥ Pi.single ⟨lam, hlam⟩ 1) *
            (schurEvalMatrix K d d (weylVector K (d + d)) *ᵥ Pi.single ⟨mu, hmu⟩ 1)))
        ⟨ν, YoungDiagram.fitsInBox_iff.mpr hν⟩
    else 0) = (Nat.card (TauCeti.LRTableau lam ν mu) : K) := by
  intro d hlam hmu
  split_ifs with hν
  · exact hadamard_degProj_eq_lrCoeff K d d (weylVector_injective K (d + d))
      ⟨lam, hlam⟩ ⟨mu, hmu⟩ ⟨ν, YoungDiagram.fitsInBox_iff.mpr hν⟩
  · have hne : ν.card ≠ lam.card + mu.card := fun heq ↦
      hν (YoungDiagram.fitsInBox_iff.mp (fitsInBox_of_card_le heq.le))
    have hempty : IsEmpty (TauCeti.LRTableau lam ν mu) :=
      TauCeti.isEmpty_lrTableau_of_card_ne hne
    simp [Nat.card_of_isEmpty]

/-- **Containing-box corollary (`main.tex`, lines 629–631)**: for any `n, k` (`hk : k ≤ n`) and any
diagrams `λ, μ, ν ∈ ℬ(k, n - k)`, the Hadamard projection in `ℬ(k, n - k)` computes
`(Nat.card (LRTableau λ ν μ) : K)`. -/
theorem lrCoeff_recovered_in_containing_box (K : Type*) [Field K] [CharZero K] {n k : ℕ}
    (_hk : k ≤ n) {lam mu ν : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) (hmu : mu.FitsInBox k (n - k))
    (hν : ν.FitsInBox k (n - k)) :
    boxSchurDegProj K k (n - k) (lam.card + mu.card)
        (schurEvalInvMatrix K k (n - k) (weylVector_injective K (k + (n - k))) *ᵥ
          ((schurEvalMatrix K k (n - k) (weylVector K (k + (n - k))) *ᵥ
              Pi.single (⟨lam, hlam⟩ : YoungDiagram.BoxDiagram k (n - k)) 1) *
            (schurEvalMatrix K k (n - k) (weylVector K (k + (n - k))) *ᵥ
              Pi.single (⟨mu, hmu⟩ : YoungDiagram.BoxDiagram k (n - k)) 1)))
        ⟨ν, hν⟩ =
      (Nat.card (TauCeti.LRTableau lam ν mu) : K) :=
  hadamard_degProj_eq_lrCoeff K k (n - k) (weylVector_injective K (k + (n - k)))
    ⟨lam, hlam⟩ ⟨mu, hmu⟩ ⟨ν, hν⟩

end BoxChoiceCorollaries

/-! ### Algorithm 1 and Source Discrepancies -/

section AlgorithmOne

/-- Repaired Algorithm 1 over any characteristic-zero field `K` and box `(k, m)`,
using the `k + m`-coordinate Weyl vector `weylVector K (k + m)`, row-indexed Schur evaluation
matrix `M[i, j] = Poly[i](Pts[j])` (`(schurEvalMatrix K k m ρ)ᵀ`), row-vector multiplication
`E ᵥ* M` (equivalently `Mᵀ *ᵥ E`), Hadamard product, left inverse `W ᵥ* M⁻¹`, and degree filtering
`ν.1.card = |λ| + |μ|`. -/
noncomputable def algorithm1Repaired (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    (lam mu : YoungDiagram.BoxDiagram k m) : YoungDiagram.BoxDiagram k m → K :=
  let ρ := weylVector K (k + m)
  let M : Matrix (YoungDiagram.BoxDiagram k m) (shuffles k m) K :=
    (schurEvalMatrix K k m ρ)ᵀ
  let MInv : Matrix (shuffles k m) (YoungDiagram.BoxDiagram k m) K :=
    (schurEvalInvMatrix K k m (weylVector_injective K (k + m)))ᵀ
  let X_lam := Pi.single lam (1 : K) ᵥ* M
  let X_mu := Pi.single mu (1 : K) ᵥ* M
  let W := X_lam * X_mu
  let Z := W ᵥ* MInv
  fun ν ↦ if ν.1.card = lam.1.card + mu.1.card then Z ν else 0

/-- Correctness of `algorithm1Repaired`: returns `(Nat.card (LRTableau lam ν mu) : K)` for all
`lam, mu, ν ∈ BoxDiagram k m`. -/
theorem algorithm1Repaired_eq_lrCoeff (K : Type*) [Field K] [CharZero K] (k m : ℕ)
    (lam mu ν : YoungDiagram.BoxDiagram k m) :
    algorithm1Repaired K k m lam mu ν =
      (Nat.card (TauCeti.LRTableau lam.1 ν.1 mu.1) : K) := by
  dsimp only [algorithm1Repaired]
  have hvec (v : YoungDiagram.BoxDiagram k m → K) :
      v ᵥ* (schurEvalMatrix K k m (weylVector K (k + m)))ᵀ =
        schurEvalMatrix K k m (weylVector K (k + m)) *ᵥ v := by
    rw [Matrix.vecMul_transpose]
  have hvecInv (w : shuffles k m → K) :
      w ᵥ* (schurEvalInvMatrix K k m (weylVector_injective K (k + m)))ᵀ =
        schurEvalInvMatrix K k m (weylVector_injective K (k + m)) *ᵥ w := by
    rw [Matrix.vecMul_transpose]
  rw [hvec, hvec, hvecInv]
  exact hadamard_degProj_eq_lrCoeff K k m (weylVector_injective K (k + m)) lam mu ν

/-- Literal list `\rho = \{\frac{n+1}{2}, \frac{n+1}{2} - 1, \dots, \frac{n+1}{2} - (n-1),
\frac{n+1}{2} - (n-1)\}` from Algorithm 1 (`main.tex`, line 643). -/
def alg1SourceRhoList (n : ℕ) : List ℚ :=
  (List.range n).map (fun i : ℕ ↦ ((n : ℚ) + 1) / 2 - (i : ℚ)) ++
    [((n : ℚ) + 1) / 2 - ((n - 1 : ℕ) : ℚ)]

/-- Erratum witness for Algorithm 1 (`main.tex`, line 643): for every `n ≥ 1`,
`alg1SourceRhoList n` has length `n + 1 ≠ n` and is not duplicate-free (its last two coordinates
both equal `(n + 1)/2 - (n - 1)`). -/
theorem alg1_source_rho_length_and_noninjective {n : ℕ} (hn : 1 ≤ n) :
    (alg1SourceRhoList n).length = n + 1 ∧ (alg1SourceRhoList n).length ≠ n ∧
      ¬ (alg1SourceRhoList n).Nodup := by
  refine ⟨by simp [alg1SourceRhoList], by simp [alg1SourceRhoList], ?_⟩
  intro hnodup
  have hmem : ((n : ℚ) + 1) / 2 - ((n - 1 : ℕ) : ℚ) ∈
      (List.range n).map (fun i : ℕ ↦ ((n : ℚ) + 1) / 2 - (i : ℚ)) :=
    List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (Nat.sub_lt hn Nat.one_pos), rfl⟩
  rw [alg1SourceRhoList, List.nodup_append] at hnodup
  exact hnodup.2.2 _ hmem _ (List.mem_singleton.mpr rfl) rfl

/-- Erratum witness for Algorithm 1 (`main.tex`, lines 650, 653, 657): on `(k, m) = (2, 2)`
(`ex31M`), where row `i` corresponds to `Poly[i]` and column `j` to `Pts[j]` (`line 650`),
replacing row multiplication `E ᵥ* ex31M` by the literally written left matrix-vector product
`ex31M *ᵥ E` gives the wrong result on `s_{(1,0)} \cdot s_{(1,0)}`. -/
theorem alg1_untransposed_mulVec_counterexample_ex31 :
    let E := ex31Basis 1
    let X := ex31M *ᵥ E
    let W := X * X
    let Z := ex31MInv *ᵥ W
    (fun k : Fin 6 ↦ if (ex31Diag k).1.card = 2 then Z k else 0) ≠
      fun k : Fin 6 ↦
        (Nat.card (TauCeti.LRTableau (ex31Diag 1).1 (ex31Diag k).1 (ex31Diag 1).1) : ℚ) := by
  intro E X W Z hEq
  have h0 := congr_fun hEq 2
  have hc2 : (ex31Diag 2).1.card = 2 := by simp [ex31Diag_card]
  have hlr : (Nat.card (TauCeti.LRTableau (ex31Diag 1).1 (ex31Diag 2).1 (ex31Diag 1).1) : ℚ) =
      ex31DegProj ((ex31Diag 1).1.card + (ex31Diag 1).1.card)
        (ex31Bullet (ex31Basis 1) (ex31Basis 1)) 2 :=
    (ex31Bullet_degProj_eq_lrCoeff 1 1 2).symm
  rw [hlr, ex31_bullet_10_10, ex31DegProj_apply] at h0
  have hd : (ex31Diag 1).1.card + (ex31Diag 1).1.card = 2 := by simp [ex31Diag_card]
  simp only [hc2, hd, eq_self, ↓reduceIte] at h0
  have hz2 : Z 2 =
      ex31MInv 2 0 * (ex31M 0 1 * ex31M 0 1) + ex31MInv 2 1 * (ex31M 1 1 * ex31M 1 1) +
      ex31MInv 2 2 * (ex31M 2 1 * ex31M 2 1) + ex31MInv 2 3 * (ex31M 3 1 * ex31M 3 1) +
      ex31MInv 2 4 * (ex31M 4 1 * ex31M 4 1) + ex31MInv 2 5 * (ex31M 5 1 * ex31M 5 1) := by
    have hX (i : Fin 6) : X i = ex31M i 1 := by
      change (ex31M *ᵥ ex31Basis 1) i = ex31M i 1
      rw [ex31Basis_def, Matrix.mulVec_single_one, Matrix.col_apply]
    change (ex31MInv *ᵥ W) 2 = _
    rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_six]
    simp only [W, Pi.mul_apply, Matrix.row_apply, hX]
  rw [hz2, ex31M_def, ex31MInv_def] at h0
  norm_num [ex31Basis_apply] at h0

end AlgorithmOne

/-! ### Concrete Non-Vacuity (`n = 4, k = 2`) -/

section NonVacuity

private theorem eq_of_boxDiagram_two_rowLen {m : ℕ} {x y : YoungDiagram.BoxDiagram 2 m}
    (h0 : x.1.rowLen 0 = y.1.rowLen 0) (h1 : x.1.rowLen 1 = y.1.rowLen 1) : x = y := by
  apply Subtype.ext
  apply YoungDiagram.rowLen_injective
  funext r
  rcases r with _ | _ | r
  · exact h0
  · exact h1
  · have hz (z : YoungDiagram.BoxDiagram 2 m) : z.1.rowLen (r + 2) = 0 := by
      by_contra hne
      have hmem : (r + 2, 0) ∈ z.1 :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have hc := YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hle := z.colLen_zero_le
      omega
    rw [hz x, hz y]

/-- Concrete intended-domain non-vacuity witness for `(n, k) = (4, 2)`: the invariants algebras
`Cl(𝔭)^𝔨`, `(⋀ 𝔭)^𝔨`, and `(⋀ 𝔭^*)^𝔨` are nontrivial of dimension `6`, `structureAlgEquiv` and
`cartanBorelAlgEquiv` / `cartanBorelDualAlgEquiv` act faithfully, and
`gr α(s_{(1,0)}) ∧ gr α(s_{(1,0)}) = gr α(s_{(2,0)}) + gr α(s_{(1,1)})` recovers the `2 × 2`
Littlewood–Richardson coefficients. -/
theorem nonvacuity_four_two :
    Nontrivial (cliffordInvariants 4 2) ∧
    Nontrivial (exteriorInvariants 4 2) ∧
    Nontrivial (exteriorDualInvariants 4 2) ∧
    Module.finrank ℂ (cliffordInvariants 4 2) = 6 ∧
    Module.finrank ℂ (exteriorInvariants 4 2) = 6 ∧
    Module.finrank ℂ (exteriorDualInvariants 4 2) = 6 ∧
    (let lam := twoRowBox (m := 2) 1 0 (by decide) (by decide)
     let nu20 := twoRowBox (m := 2) 2 0 (by decide) le_rfl
     let nu11 := twoRowBox (m := 2) 1 1 le_rfl (by decide)
     let nu22 := twoRowBox (m := 2) 2 2 le_rfl le_rfl
     grAlphaSchur (n := 4) (k := 2) (by decide) lam *
         grAlphaSchur (n := 4) (k := 2) (by decide) lam =
       grAlphaSchur (n := 4) (k := 2) (by decide) nu20 +
         grAlphaSchur (n := 4) (k := 2) (by decide) nu11 ∧
     (grAlphaSchurBasis (n := 4) (k := 2) (by decide)).repr
       (grAlphaSchur (n := 4) (k := 2) (by decide) lam *
         grAlphaSchur (n := 4) (k := 2) (by decide) lam) nu22 = 0 ∧
     Nat.card (TauCeti.LRTableau lam.1 nu20.1 lam.1) = 1 ∧
     Nat.card (TauCeti.LRTableau lam.1 nu11.1 lam.1) = 1 ∧
     Nat.card (TauCeti.LRTableau lam.1 nu22.1 lam.1) = 0) := by
  have hfinC : Module.finrank ℂ (cliffordInvariants 4 2) = 6 := by
    rw [finrank_cliffordInvariants (by decide)]; decide
  have hfinE : Module.finrank ℂ (exteriorInvariants 4 2) = 6 := by
    rw [finrank_exteriorInvariants (by decide)]; decide
  have hfinD : Module.finrank ℂ (exteriorDualInvariants 4 2) = 6 := by
    rw [← (exteriorInvariantsEquivDual 4 2).toLinearEquiv.finrank_eq, hfinE]
  refine ⟨Module.nontrivial_of_finrank_pos (R := ℂ) (by omega),
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega),
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega), hfinC, hfinE, hfinD, ?_⟩
  intro lam nu20 nu11 nu22
  have hi1 : ex31Diag 1 = lam := by
    have hr := congr_fun ex31Diag_rowLens 1
    exact eq_of_boxDiagram_two_rowLen
      (by simpa [lam] using congrArg Prod.fst hr)
      (by simpa [lam] using congrArg Prod.snd hr)
  have hi2 : ex31Diag 2 = nu20 := by
    have hr := congr_fun ex31Diag_rowLens 2
    exact eq_of_boxDiagram_two_rowLen
      (by simpa [nu20] using congrArg Prod.fst hr)
      (by simpa [nu20] using congrArg Prod.snd hr)
  have hi3 : ex31Diag 3 = nu11 := by
    have hr := congr_fun ex31Diag_rowLens 3
    exact eq_of_boxDiagram_two_rowLen
      (by simpa [nu11] using congrArg Prod.fst hr)
      (by simpa [nu11] using congrArg Prod.snd hr)
  have hlr : ∀ ν : YoungDiagram.BoxDiagram 2 2,
      (Nat.card (TauCeti.LRTableau lam.1 ν.1 lam.1) : ℚ) =
        if ν = nu20 then 1 else if ν = nu11 then 1 else 0 := by
    intro ν
    obtain ⟨i, rfl⟩ := ex31Diag.surjective ν
    have hc := ex31Bullet_degProj_eq_lrCoeff 1 1 i
    rw [hi1] at hc
    rw [← hc, ex31_bullet_10_10, ex31DegProj_apply]
    have hcard1 : lam.1.card + lam.1.card = 2 := by rw [← hi1]; simp [ex31Diag_card]
    have heq20 : ex31Diag i = nu20 ↔ i = 2 := by rw [← hi2, ex31Diag.injective.eq_iff]
    have heq11 : ex31Diag i = nu11 ↔ i = 3 := by rw [← hi3, ex31Diag.injective.eq_iff]
    simp only [heq20, heq11]
    fin_cases i <;> simp [hcard1, ex31Basis_apply]
  have hmul_gr := grAlphaSchur_mul (n := 4) (k := 2) (by decide) lam lam
  have hlrC (ν : YoungDiagram.BoxDiagram 2 2) :
      (Nat.card (TauCeti.LRTableau lam.1 ν.1 lam.1) : ℂ) =
        if ν = nu20 then 1 else if ν = nu11 then 1 else 0 := by
    have hq := hlr ν
    exact_mod_cast hq
  have hgr_eq : grAlphaSchur (n := 4) (k := 2) (by decide) lam *
      grAlphaSchur (n := 4) (k := 2) (by decide) lam =
      grAlphaSchur (n := 4) (k := 2) (by decide) nu20 +
        grAlphaSchur (n := 4) (k := 2) (by decide) nu11 := by
    rw [hmul_gr]
    simp_rw [hlrC]
    have hne : nu20 ≠ nu11 := fun h ↦ by
      have hr := congrArg (fun x : YoungDiagram.BoxDiagram 2 2 ↦ x.1.rowLen 0) h
      simp [nu20, nu11] at hr
    rw [Finset.sum_eq_add nu20 nu11 hne]
    · simp [hne.symm]
    · intro ν _ ⟨h1, h2⟩; simp [h1, h2]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hne20_22 : nu20 ≠ nu22 := fun h ↦ by
    have hr := congrArg (fun x : YoungDiagram.BoxDiagram 2 2 ↦ x.1.rowLen 1) h
    simp [nu20, nu22] at hr
  have hne11_22 : nu11 ≠ nu22 := fun h ↦ by
    have hr := congrArg (fun x : YoungDiagram.BoxDiagram 2 2 ↦ x.1.rowLen 0) h
    simp [nu11, nu22] at hr
  have h20 : Nat.card (TauCeti.LRTableau lam.1 nu20.1 lam.1) = 1 :=
    Nat.cast_injective (R := ℚ) (by simpa using hlr nu20)
  have h11 : Nat.card (TauCeti.LRTableau lam.1 nu11.1 lam.1) = 1 :=
    Nat.cast_injective (R := ℚ) (by simpa [hne20_22, hne11_22] using hlr nu11)
  have h22 : Nat.card (TauCeti.LRTableau lam.1 nu22.1 lam.1) = 0 :=
    Nat.cast_injective (R := ℚ) (by simpa [hne20_22.symm, hne11_22.symm] using hlr nu22)
  refine ⟨hgr_eq, ?_, h20, h11, h22⟩
  rw [hgr_eq, map_add, ← grAlphaSchurBasis_apply, ← grAlphaSchurBasis_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_of_ne hne20_22.symm, Finsupp.single_eq_of_ne hne11_22.symm, add_zero]

end NonVacuity

/-! ### Representation-Theoretic `GL_m(ℂ)` Hom-Multiplicity (`main.tex`, lines 563–566) -/

section GLHomMultiplicity

private noncomputable def intertwiningMapCongrRight {k G V W₁ W₂ : Type*} [CommSemiring k]
    [Monoid G] [AddCommMonoid V] [Module k V] [AddCommMonoid W₁] [Module k W₁]
    [AddCommMonoid W₂] [Module k W₂] {ρ : Representation k G V}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂} (φ : σ₁.Equiv σ₂) :
    ρ.IntertwiningMap σ₁ ≃ₗ[k] ρ.IntertwiningMap σ₂ where
  toFun f := φ.toIntertwiningMap.comp f
  invFun g := φ.symm.toIntertwiningMap.comp g
  left_inv f := by ext v; simp
  right_inv g := by ext v; simp
  map_add' f₁ f₂ := by ext v; simp
  map_smul' c f := by ext v; simp

private noncomputable def intertwiningMapToDirectSumEquiv {k G ι V : Type*}
    {W : ι → Type*} [CommSemiring k] [Monoid G] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module k V] [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    (ρ : Representation k G V) (τ : ∀ i, Representation k G (W i)) :
    ρ.IntertwiningMap (Representation.directSum τ) ≃ₗ[k] (∀ i, ρ.IntertwiningMap (τ i)) where
  toFun f i := (Representation.componentIntertwiningMap τ i).comp f
  invFun f := ∑ i : ι, (Representation.lofIntertwiningMap τ i).comp (f i)
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.comp_apply,
      Representation.lofIntertwiningMap_apply, Representation.componentIntertwiningMap_apply,
      DirectSum.lof_eq_of]
    exact DirectSum.sum_univ_of (f v)
  right_inv f := by
    funext i
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    rw [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.sum_apply, map_sum]
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.componentIntertwiningMap_apply,
      Representation.lofIntertwiningMap_apply, DirectSum.lof_eq_of]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; exact DirectSum.of_eq_of_ne j i _ hne.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  map_add' _ _ := by funext i; ext v; simp
  map_smul' _ _ := by funext i; ext v; simp

/-- **Tensor-product Hom-multiplicity for `GL_m(ℂ)` (`main.tex`, lines 563–566)**: for any
Young diagrams `λ, μ, ν` with `ν.colLen 0 ≤ m`,
`dim_ℂ Hom_{GL_m(ℂ)}(V_ν, V_λ ⊗ V_μ) = c_{λ, μ}^ν = Nat.card (LRTableau λ ν μ)`. -/
theorem finrank_intertwiningMap_weylRepOfShape_tprod (m : ℕ) {lam mu ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ m) :
    Module.finrank ℂ
        (Representation.IntertwiningMap (TauCeti.weylRepOfShape ℂ m ν)
          ((TauCeti.weylRepOfShape ℂ m lam).tprod (TauCeti.weylRepOfShape ℂ m mu))) =
      Nat.card (TauCeti.LRTableau lam ν mu) := by
  classical
  let _ : AddCommGroup
      (TensorProduct ℂ (TauCeti.weylModuleOfShape ℂ m lam).toSubmodule
        (TauCeti.weylModuleOfShape ℂ m mu).toSubmodule) :=
    TensorProduct.addCommGroup
  let _ (κ : (lam.card + mu.card).Partition) :
      Fintype (TauCeti.LRTableau lam (YoungDiagram.ofPartition κ) mu) :=
    Fintype.ofFinite _
  obtain ⟨φ⟩ := TauCeti.nonempty_equiv_tprod_weylRepOfShape_lrTableau m lam mu
  let τ := fun p : Σ κ : {κ : (lam.card + mu.card).Partition //
      (YoungDiagram.ofPartition κ).colLen 0 ≤ m},
      TauCeti.LRTableau lam (YoungDiagram.ofPartition κ.1) mu ↦
    TauCeti.weylRepOfShape ℂ m (YoungDiagram.ofPartition p.1.1)
  have heqv :
      Representation.IntertwiningMap (TauCeti.weylRepOfShape ℂ m ν)
          ((TauCeti.weylRepOfShape ℂ m lam).tprod (TauCeti.weylRepOfShape ℂ m mu)) ≃ₗ[ℂ]
        (∀ p, Representation.IntertwiningMap (TauCeti.weylRepOfShape ℂ m ν) (τ p)) :=
    (intertwiningMapCongrRight φ).trans
      (intertwiningMapToDirectSumEquiv (TauCeti.weylRepOfShape ℂ m ν) τ)
  rw [heqv.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  have hirr_ν : (TauCeti.weylRepOfShape ℂ m ν).IsIrreducible :=
    (TauCeti.isIrreducible_weylRepOfShape_iff ν).mpr hν
  have hterm (κ : {κ : (lam.card + mu.card).Partition //
      (YoungDiagram.ofPartition κ).colLen 0 ≤ m})
      (T : TauCeti.LRTableau lam (YoungDiagram.ofPartition κ.1) mu) :
      Module.finrank ℂ (Representation.IntertwiningMap (TauCeti.weylRepOfShape ℂ m ν)
          (TauCeti.weylRepOfShape ℂ m (YoungDiagram.ofPartition κ.1))) =
        if YoungDiagram.ofPartition κ.1 = ν then 1 else 0 := by
    have hirr_κ : (TauCeti.weylRepOfShape ℂ m (YoungDiagram.ofPartition κ.1)).IsIrreducible :=
      (TauCeti.isIrreducible_weylRepOfShape_iff (YoungDiagram.ofPartition κ.1)).mpr κ.2
    split_ifs with heq
    · subst heq
      exact Representation.IsIrreducible.finrank_intertwiningMap_self _
    · have hempty : IsEmpty ((TauCeti.weylRepOfShape ℂ m ν).Equiv
          (TauCeti.weylRepOfShape ℂ m (YoungDiagram.ofPartition κ.1))) :=
        not_nonempty_iff.mp ((TauCeti.nonempty_equiv_weylRepOfShape_iff ℂ hν).not.mpr
          (Ne.symm heq))
      have hsub : Subsingleton (Representation.IntertwiningMap (TauCeti.weylRepOfShape ℂ m ν)
          (TauCeti.weylRepOfShape ℂ m (YoungDiagram.ofPartition κ.1))) := inferInstance
      exact Module.finrank_zero_of_subsingleton
  have hsum : (∑ κ : {κ : (lam.card + mu.card).Partition //
        (YoungDiagram.ofPartition κ).colLen 0 ≤ m},
      ∑ _T : TauCeti.LRTableau lam (YoungDiagram.ofPartition κ.1) mu,
        if YoungDiagram.ofPartition κ.1 = ν then (1 : ℕ) else 0) =
      Nat.card (TauCeti.LRTableau lam ν mu) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ← Nat.card_eq_fintype_card]
    by_cases hcard : ν.card = lam.card + mu.card
    · let κ₀ : {κ : (lam.card + mu.card).Partition //
          (YoungDiagram.ofPartition κ).colLen 0 ≤ m} :=
        ⟨ν.toPartition hcard, by rwa [YoungDiagram.ofPartition_toPartition]⟩
      rw [Fintype.sum_eq_single κ₀ fun κ hne ↦ ite_eq_right_iff.mpr fun h ↦
        (hne (Subtype.ext (YoungDiagram.ofPartition_injective
          (h.trans (YoungDiagram.ofPartition_toPartition hcard).symm)))).elim]
      simp [κ₀]
    · rw [@Nat.card_of_isEmpty _ (TauCeti.isEmpty_lrTableau_of_card_ne hcard)]
      refine Fintype.sum_eq_zero _ fun κ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      exact (hcard (by rw [← h, YoungDiagram.card_ofPartition])).elim
  convert hsum using 2 with κ
  exact Finset.sum_congr rfl fun T _ ↦ hterm κ T

end GLHomMultiplicity

end Papers.arxiv_2411_11663
