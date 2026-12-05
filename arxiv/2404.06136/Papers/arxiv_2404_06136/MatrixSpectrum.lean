module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2404_06136.Defs

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Spectral Properties of Non-Negative Matrices and Classification of Finite Discounted MDPs

This module formalizes the non-negative matrix spectral theory and finite discounted MDP
classification of Section 2, together with the policy-evaluation Jacobian eigenvalue disk used in
Section 4, of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic Liao-McPherson, and John Lygeros,
*Inexact Policy Iteration Methods for Large-Scale Markov Decision Processes*
(`arXiv:2404.06136v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.06136».perronRoot_mem_spectrum_of_nonneg`,
  `Papers.«arxiv-2404.06136».hasEigenvalue_perronRoot_of_nonneg`,
  `Papers.«arxiv-2404.06136».one_mem_spectrum_of_isStochasticMatrix`,
  `Papers.«arxiv-2404.06136».norm_le_one_of_mem_spectrum_of_isStochasticMatrix`: Perron root as an
  eigenvalue of any non-negative matrix, unit Perron root and eigenvalue `1` of row-stochastic
  matrices, and containment of the spectrum of a row-stochastic matrix in the closed unit disk via
  Gershgorin's circle theorem.
- `Papers.«arxiv-2404.06136».isIrreducible_iff_nonneg_and_exists_pow_pos`,
  `Papers.«arxiv-2404.06136».isIrreducible_iff_nonneg_and_isStronglyConnected_supportDigraph`,
  `Papers.«arxiv-2404.06136».rootMultiplicity_perronRoot_eq_one`,
  `Papers.«arxiv-2404.06136».rootMultiplicity_eq_one_of_isIrreducible_of_norm_eq_perronRoot`:
  positive-power and support-digraph characterizations of irreducibility, and Wielandt's algebraic
  simplicity of the Perron root and of every peripheral complex eigenvalue of modulus
  `perronRoot`.
- `Papers.«arxiv-2404.06136».cyclicityIndex`,
  `Papers.«arxiv-2404.06136».mem_spectrum_and_norm_eq_perronRoot_iff`,
  `Papers.«arxiv-2404.06136».cyclicityIndex_eq_matrixPeriod`,
  `Papers.«arxiv-2404.06136».isPrimitive_iff_forall_norm_lt_perronRoot`,
  `Papers.«arxiv-2404.06136».isPrimitive_iff_cyclicityIndex_eq_one`,
  `Papers.«arxiv-2404.06136».swapExampleMatrix`: index of cyclicity `h(A)` counting complex
  eigenvalues of modulus `perronRoot A`, cyclic root-of-unity structure of the peripheral
  spectrum, equality `h(A) = matrixPeriod A`, spectral and cyclicity characterizations of
  primitivity, and the `2 × 2` swap matrix witness with spectrum `{1, -1}` and `h(A) = 2`.
- `Papers.«arxiv-2404.06136».DiscountedMDP.IsErgodic`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.IsRegular`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.policyCyclicity`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.isRegular_iff_isErgodic_and_policyCyclicity_eq_one`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.mem_spectrum_policyJacobian_iff`,
  `Papers.«arxiv-2404.06136».DiscountedMDP.norm_sub_one_le_of_mem_spectrum_policyJacobian`:
  ergodic and regular finite discounted MDPs, policy cyclicity index `h_π`, peripheral simplicity
  of `P^π` and `I - γ P^π`, and containment of the spectrum of `I - γ P^π` in the closed disk of
  center `1` and radius `γ`.

## Source correspondence

- `sn-article.tex:322-328` (`\label{prop: rho_eigenvalue}`):
  `exists_mulVec_eq_perronRoot_smul_of_nonneg`, `perronRoot_mem_spectrum_of_nonneg`,
  `hasEigenvalue_perronRoot_of_nonneg`, `perronRoot_eq_one_of_isStochasticMatrix`,
  `one_mem_spectrum_of_isStochasticMatrix`, `norm_le_one_of_mem_spectrum_of_isStochasticMatrix`,
  `one_mem_spectrum_of_mem_rowStochastic`, `norm_le_one_of_mem_spectrum_of_mem_rowStochastic`.
- `sn-article.tex:330-337`, `sn-article.tex:358-359` (`\label{def:irreducible_matrices}`,
  `\label{prop: irreducible_matrix_simple}`):
  `isIrreducible_iff_nonneg_and_exists_pow_pos`,
  `isIrreducible_iff_nonneg_and_isStronglyConnected_supportDigraph`,
  `rootMultiplicity_perronRoot_eq_one`,
  `rootMultiplicity_eq_one_of_isIrreducible_of_norm_eq_perronRoot`.
- `sn-article.tex:340-366` (`\label{eq:example_A}`, `\label{prop: rhoA_greater1}`):
  `cyclicityIndex`, `countP_roots_norm_eq_perronRoot`,
  `mem_spectrum_and_norm_eq_perronRoot_iff`, `cyclicityIndex_eq_matrixPeriod`,
  `one_le_cyclicityIndex_of_isIrreducible`, `isPrimitive_iff_forall_norm_lt_perronRoot`,
  `isPrimitive_iff_cyclicityIndex_eq_one`, `swapExampleMatrix`, `swapExampleMatrix_properties`.
- `sn-article.tex:369-374`: `DiscountedMDP.IsErgodic`, `DiscountedMDP.IsRegular`,
  `DiscountedMDP.policyCyclicity`, `DiscountedMDP.IsErgodic.one_le_policyCyclicity`,
  `DiscountedMDP.IsErgodic.rootMultiplicity_eq_one_of_norm_eq_one`,
  `DiscountedMDP.isRegular_iff_isErgodic_and_policyCyclicity_eq_one`.
- `sn-article.tex:1059`, `sn-article.tex:1402`, `sn-article.tex:1420`:
  `DiscountedMDP.mem_spectrum_policyJacobian_iff`,
  `DiscountedMDP.norm_sub_one_le_of_mem_spectrum_policyJacobian`,
  `DiscountedMDP.mem_closedBall_of_mem_spectrum_policyJacobian`,
  `DiscountedMDP.IsErgodic.rootMultiplicity_policyJacobian_eq_one_of_norm_sub_one_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Matrix Polynomial ProbabilityTheory
open scoped BigOperators

/-! ### Non-Negative and Row-Stochastic Matrix Spectra -/

section NonnegAndStochastic

variable {S : Type*} [Fintype S]

/-- Every non-negative square real matrix on a nonempty finite index type admits a nonzero
entrywise non-negative right eigenvector for its Perron root `perronRoot A`. -/
theorem exists_mulVec_eq_perronRoot_smul_of_nonneg [Nonempty S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : S → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = A.perronRoot • v := by
  classical
  obtain ⟨r, hr, hρ, v, hv, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.perronRoot = r := by
    rw [Matrix.perronRoot_def, hρ, ENNReal.toReal_ofReal hr]
  exact ⟨v, hv, hv0, hr_eq ▸ hAv⟩

/-- Every row-stochastic matrix on a nonempty finite state space has Perron root equal to `1`. -/
theorem perronRoot_eq_one_of_isStochasticMatrix [Nonempty S] {A : Matrix S S ℝ}
    (hA : IsStochasticMatrix A) :
    A.perronRoot = 1 := by
  classical
  exact Matrix.perronRoot_eq_one_of_mem_rowStochastic
    (Matrix.mem_rowStochastic_iff_sum.mpr ⟨hA.nonneg, hA.row_sum⟩)

section DecidableSpectrum

variable [DecidableEq S]

/-- For any non-negative square real matrix `A` on a nonempty finite index type, `perronRoot A` is
a real eigenvalue of `Matrix.toLin' A`. -/
theorem hasEigenvalue_perronRoot_of_nonneg [Nonempty S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    Module.End.HasEigenvalue (Matrix.toLin' A) A.perronRoot := by
  obtain ⟨v, -, hv0, hAv⟩ := exists_mulVec_eq_perronRoot_smul_of_nonneg hA
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hAv), hv0⟩

/-- For any non-negative square real matrix `A` on a nonempty finite index type,
`(perronRoot A : ℂ)` belongs to the complex spectrum of `A` and `A` admits a nonzero non-negative
real eigenvector for `perronRoot A`. -/
theorem perronRoot_mem_spectrum_of_nonneg [Nonempty S] {A : Matrix S S ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    (A.perronRoot : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      ∃ v : S → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = A.perronRoot • v := by
  obtain ⟨v, hv, hv0, hAv⟩ := exists_mulVec_eq_perronRoot_smul_of_nonneg hA
  refine ⟨Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩,
    v, hv, hv0, hAv⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    intro hz
    exact hi (Complex.ofReal_eq_zero.mp (congr_fun hz i))
  · ext i
    simpa [mulVec, dotProduct] using congr_arg Complex.ofReal (congr_fun hAv i)

/-- Every complex eigenvalue `μ` of a finite real square matrix `A` has modulus bounded above by
`perronRoot A`. -/
theorem norm_le_perronRoot_of_mem_spectrum {A : Matrix S S ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ A.perronRoot := by
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂
      (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖k‖₊ : ENNReal)) μ hμ
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hle

/-- Every row-stochastic matrix on a nonempty finite state space has `1` in its complex
spectrum. -/
theorem one_mem_spectrum_of_isStochasticMatrix [Nonempty S] {A : Matrix S S ℝ}
    (hA : IsStochasticMatrix A) :
    (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  have hmem := (perronRoot_mem_spectrum_of_nonneg hA.nonneg).1
  rwa [perronRoot_eq_one_of_isStochasticMatrix hA, Complex.ofReal_one] at hmem

/-- Every matrix in `Matrix.rowStochastic ℝ S` on a nonempty finite state space has `1` in its
complex spectrum. -/
theorem one_mem_spectrum_of_mem_rowStochastic [Nonempty S] {A : Matrix S S ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ S) :
    (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨hnn, hsum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hA
  exact one_mem_spectrum_of_isStochasticMatrix ⟨hnn, hsum⟩

/-- By Gershgorin's circle theorem, every complex eigenvalue `μ` of a row-stochastic matrix lies
in the closed unit disk `‖μ‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_of_isStochasticMatrix {A : Matrix S S ℝ}
    (hA : IsStochasticMatrix A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hAz hz
  rw [Matrix.mem_gershgorinRowDisk_iff] at hi
  have hdiag : ‖(A.map Complex.ofReal) i i‖ = A i i := by
    simp [Real.norm_of_nonneg (hA.nonneg i i)]
  have hoff : (A.map Complex.ofReal).offDiagRowSum i + A i i = 1 := by
    have hsum := hA.row_sum i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
    have herase : (A.map Complex.ofReal).offDiagRowSum i =
        ∑ j ∈ Finset.univ.erase i, A i j := by
      change ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ)‖ = _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hA.nonneg i j)]
    linarith
  calc
    ‖μ‖ = ‖(μ - (A.map Complex.ofReal) i i) + (A.map Complex.ofReal) i i‖ := by ring_nf
    _ ≤ ‖μ - (A.map Complex.ofReal) i i‖ + ‖(A.map Complex.ofReal) i i‖ := norm_add_le _ _
    _ ≤ (A.map Complex.ofReal).offDiagRowSum i + A i i := add_le_add hi (le_of_eq hdiag)
    _ = 1 := hoff

/-- Every complex eigenvalue `μ` of a matrix in `Matrix.rowStochastic ℝ S` satisfies `‖μ‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_of_mem_rowStochastic {A : Matrix S S ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ S) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hA
  exact norm_le_one_of_mem_spectrum_of_isStochasticMatrix ⟨hnn, hsum⟩ hμ

end DecidableSpectrum

end NonnegAndStochastic

/-! ### Irreducible Matrices and Wielandt Peripheral Simplicity -/

section IrreducibleAndSimplicity

/-- On a state space with at least two elements, a real square matrix `A` is irreducible if and
only if it is entrywise non-negative and its support digraph is strongly connected. -/
theorem isIrreducible_iff_nonneg_and_isStronglyConnected_supportDigraph {S : Type*} [Nontrivial S]
    {A : Matrix S S ℝ} :
    A.IsIrreducible ↔ (∀ i j, 0 ≤ A i j) ∧ A.supportDigraph.IsStronglyConnected :=
  ⟨fun h ↦ ⟨h.nonneg, h.isStronglyConnected_supportDigraph⟩,
    fun ⟨hnn, hsc⟩ ↦ (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnn).mpr hsc⟩

variable {S : Type*} [Fintype S]

/-- A real square matrix `A` is irreducible if and only if it is entrywise non-negative and for
every pair `(i, j)` there exists a positive integer `q` with `(A ^ q) i j > 0`. -/
theorem isIrreducible_iff_nonneg_and_exists_pow_pos [DecidableEq S] {A : Matrix S S ℝ} :
    A.IsIrreducible ↔
      (∀ i j, 0 ≤ A i j) ∧ ∀ i j, ∃ q : ℕ, 0 < q ∧ 0 < (A ^ q) i j :=
  ⟨fun h ↦ ⟨h.nonneg, (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).mp h⟩,
    fun ⟨hnn, hp⟩ ↦ (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr hp⟩

variable [DecidableEq S]

/-- Affine transformation `B ↦ c • B + β • 1` (`c ≠ 0`) preserves characteristic-polynomial root
multiplicities:
`(c • B + β • 1).charpoly.rootMultiplicity (c * α + β) = B.charpoly.rootMultiplicity α`. -/
private theorem rootMultiplicity_charpoly_affine_eq {K : Type*} [Field K] (B : Matrix S S K)
    {c : K} (hc : c ≠ 0) (β α : K) :
    (c • B + β • 1).charpoly.rootMultiplicity (c * α + β) = B.charpoly.rootMultiplicity α := by
  rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin',
    ← LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.finrank_maxGenEigenspace_eq]
  have hsub : Module.End.maxGenEigenspace (Matrix.toLin' (c • B + β • 1)) (c * α + β) =
      Module.End.maxGenEigenspace (Matrix.toLin' B) α := by
    ext x
    rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
    have hlin : Matrix.toLin' (c • B + β • 1) - (c * α + β) • (1 : Module.End K (S → K)) =
        c • (Matrix.toLin' B - α • (1 : Module.End K (S → K))) := by
      refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Matrix.toLin'_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    refine exists_congr fun k ↦ ?_
    rw [hlin, smul_pow, LinearMap.smul_apply, smul_eq_zero, or_iff_right (pow_ne_zero k hc)]
  rw [hsub]

/-- **Wielandt diagonal similarity for peripheral eigenvalues**: if `A` is irreducible on a
nonempty finite index type and `μ ∈ spectrum ℂ (A.map Complex.ofReal)` satisfies
`‖μ‖ = perronRoot A`, then there exists a unit-modulus vector `u : S → ℂ` (`∀ i, ‖u i‖ = 1`)
such that `diagonal u⁻¹ * A_ℂ * diagonal u = (μ / perronRoot A) • A_ℂ`. -/
private theorem exists_diagonal_conj_eq_smul_of_isIrreducible_of_norm_eq_perronRoot [Nonempty S]
    {A : Matrix S S ℝ} (hA : A.IsIrreducible) {μ : ℂ}
    (hμ_spec : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ_norm : ‖μ‖ = A.perronRoot) :
    ∃ u : S → ℂ, (∀ i, ‖u i‖ = 1) ∧
      Matrix.diagonal (fun i ↦ (u i)⁻¹) * A.map Complex.ofReal * Matrix.diagonal u =
        (μ / (A.perronRoot : ℂ)) • A.map Complex.ofReal := by
  set r : ℝ := A.perronRoot
  have hr_pos : 0 < r := Matrix.perronRoot_pos_of_isIrreducible hA
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  obtain ⟨r₀, hr₀, v, hv, hAv₀⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : r = r₀ := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr₀.le hv hAv₀
  have hAv : A *ᵥ v = r • v := hr_eq ▸ hAv₀
  obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
  set w : S → ℝ := fun i ↦ ‖z i‖
  have hw_nonneg : 0 ≤ w := fun i ↦ norm_nonneg (z i)
  have hw_ne : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    intro hw0
    exact hi (norm_eq_zero.mp (congr_fun hw0 i))
  have hw_le : r • w ≤ A *ᵥ w := by
    intro i
    have hi := congr_arg norm (congr_fun hAz i)
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hμ_norm, mulVec, dotProduct,
      Matrix.map_apply] at hi ⊢
    rw [← hi]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA.nonneg i j)]
  have hAw : A *ᵥ w = r • w := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hw_le
  have hw_pos : ∀ i, 0 < w i := hA.pos_of_mulVec_eq_smul hw_nonneg hw_ne hAw
  set ζ : ℂ := μ / (r : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_div, hμ_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_norm
  have hμ_eq : μ = ζ * (r : ℂ) := (div_mul_cancel₀ μ hr_ne).symm
  set u : S → ℂ := fun i ↦ z i / (w i : ℂ)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw_pos i).le]
    exact div_self (hw_pos i).ne'
  have hu_ne : ∀ i, u i ≠ 0 := fun i h ↦ by
    have h1 := hu_norm i
    simp [h] at h1
  have hz_eq : ∀ i, z i = (w i : ℂ) * u i := fun i ↦ by
    have hw_c : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos i).ne'
    exact (mul_div_cancel₀ (z i) hw_c).symm
  have halign : ∀ i j, 0 < A i j → u j = ζ * u i := by
    intro i j hij
    set α : S → ℂ := fun k ↦ u k / (ζ * u i)
    set p : S → ℝ := fun k ↦ A i k * w k / (r * w i)
    have hrwi_pos : 0 < r * w i := mul_pos hr_pos (hw_pos i)
    have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦
      div_nonneg (mul_nonneg (hA.nonneg i k) (hw_pos k).le) hrwi_pos.le
    have hp_sum : ∑ k : S, p k = 1 := by
      simp only [p, ← Finset.sum_div]
      have hrow : ∑ k : S, A i k * w k = r * w i := by
        simpa [mulVec, dotProduct] using congr_fun hAw i
      rw [hrow, div_self hrwi_pos.ne']
    have hα_norm : ∀ k, ‖α k‖ = 1 := fun k ↦ by
      simp only [α, norm_div, norm_mul, hu_norm, hζ_norm, mul_one, div_one]
    have hα_re_le : ∀ k, (α k).re ≤ 1 := fun k ↦
      (Complex.re_le_norm (α k)).trans_eq (hα_norm k)
    have hsum_c : ∑ k : S, (p k : ℂ) * α k = 1 := by
      have hζui : ζ * u i ≠ 0 := mul_ne_zero hζ_ne (hu_ne i)
      have hrwi_c : ((r * w i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrwi_pos.ne'
      have hwi_c : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos i).ne'
      have hrow_c : ∑ k : S, (A i k : ℂ) * z k = μ * z i := by
        simpa [mulVec, dotProduct] using congr_fun hAz i
      have hterm : ∀ k : S, (p k : ℂ) * α k =
          ((A i k : ℂ) * z k) / (((r * w i : ℝ) : ℂ) * (ζ * u i)) := fun k ↦ by
        simp only [p, α, hz_eq k, Complex.ofReal_div, Complex.ofReal_mul]
        field_simp [hζui, hrwi_c]
      simp_rw [hterm, ← Finset.sum_div, hrow_c, hμ_eq, hz_eq i, Complex.ofReal_mul]
      have hdenom : (r : ℂ) * (w i : ℂ) * (ζ * u i) = ζ * (r : ℂ) * ((w i : ℂ) * u i) := by ring
      rw [hdenom]
      exact div_self (mul_ne_zero (mul_ne_zero hζ_ne hr_ne) (mul_ne_zero hwi_c (hu_ne i)))
    have hre_sum : ∑ k : S, p k * (α k).re = 1 := by
      have h := congr_arg Complex.re hsum_c
      rw [Complex.re_sum, Complex.one_re] at h
      simpa [Complex.mul_re] using h
    have hzero_sum : ∑ k : S, p k * (1 - (α k).re) = 0 := by
      have hsplit : ∑ k : S, p k * (1 - (α k).re) =
          ∑ k : S, p k - ∑ k : S, p k * (α k).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit, hp_sum, hre_sum, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hp_nonneg k) (sub_nonneg.mpr (hα_re_le k))).mp hzero_sum j (Finset.mem_univ j)
    have hpj_pos : 0 < p j := div_pos (mul_pos hij (hw_pos j)) hrwi_pos
    have hre_eq : (α j).re = 1 := by
      rcases mul_eq_zero.mp hterm_zero with hp0 | hsub0
      · exact absurd hp0 hpj_pos.ne'
      · linarith
    have him_eq : (α j).im = 0 := by
      have hnsq : (α j).re * (α j).re + (α j).im * (α j).im = 1 := by
        have h1 : Complex.normSq (α j) = ‖α j‖ ^ 2 := Complex.normSq_eq_norm_sq (α j)
        rw [hα_norm j, one_pow] at h1
        simpa [Complex.normSq_apply] using h1
      rw [hre_eq] at hnsq
      nlinarith
    have hαj_one : α j = 1 := Complex.ext hre_eq him_eq
    exact (div_eq_one_iff_eq (mul_ne_zero hζ_ne (hu_ne i))).mp hαj_one
  refine ⟨u, hu_norm, ?_⟩
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul]
  rcases eq_or_lt_of_le (hA.nonneg i j) with hij0 | hij_pos
  · simp [← hij0]
  · rw [halign i j hij_pos]
    have hui := hu_ne i
    calc
      (u i)⁻¹ * (A i j : ℂ) * (ζ * u i) = ζ * (A i j : ℂ) * ((u i)⁻¹ * u i) := by ring
      _ = ζ * (A i j : ℂ) := by rw [inv_mul_cancel₀ hui, mul_one]

/-- For an irreducible matrix `A` on a nonempty finite state space, `perronRoot A` is a simple
root of both the real and complex characteristic polynomials of `A`. -/
theorem rootMultiplicity_perronRoot_eq_one [Nonempty S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) :
    A.charpoly.rootMultiplicity A.perronRoot = 1 ∧
      (A.map Complex.ofReal).charpoly.rootMultiplicity (A.perronRoot : ℂ) = 1 := by
  obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv
  have hreal : A.charpoly.rootMultiplicity A.perronRoot = 1 := by
    rw [hr_eq]
    exact hA.rootMultiplicity_charpoly_eq_one hv hAv
  refine ⟨hreal, ?_⟩
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := by
    ext i j; rfl
  rw [hmap, Matrix.charpoly_map]
  exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective
    A.perronRoot).symm.trans hreal

/-- **Wielandt peripheral simplicity**: if `A` is irreducible on a nonempty finite state space,
then every complex eigenvalue `μ` of `A` with `‖μ‖ = perronRoot A` has algebraic multiplicity
`1`. -/
theorem rootMultiplicity_eq_one_of_isIrreducible_of_norm_eq_perronRoot [Nonempty S]
    {A : Matrix S S ℝ} (hA : A.IsIrreducible) {μ : ℂ}
    (hμ_spec : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ_norm : ‖μ‖ = A.perronRoot) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := by
  obtain ⟨u, hu_norm, hconj⟩ :=
    exists_diagonal_conj_eq_smul_of_isIrreducible_of_norm_eq_perronRoot hA hμ_spec hμ_norm
  have hu_ne : ∀ i, u i ≠ 0 := fun i h ↦ by
    have h1 := hu_norm i
    simp [h] at h1
  set D := Matrix.diagonal u
  set D_inv := Matrix.diagonal (fun i ↦ (u i)⁻¹)
  have hDD : D * D_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact mul_inv_cancel₀ (hu_ne i)
  have hchar : (A.map Complex.ofReal).charpoly =
      ((μ / (A.perronRoot : ℂ)) • A.map Complex.ofReal).charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm (D_inv * A.map Complex.ofReal) D,
      ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  have hr_pos : 0 < A.perronRoot := Matrix.perronRoot_pos_of_isIrreducible hA
  have hr_ne : (A.perronRoot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hζ_ne : μ / (A.perronRoot : ℂ) ≠ 0 := by
    refine div_ne_zero ?_ hr_ne
    intro h0
    rw [h0, norm_zero] at hμ_norm
    linarith
  have hμ_eq : μ = (μ / (A.perronRoot : ℂ)) * (A.perronRoot : ℂ) :=
    (div_mul_cancel₀ μ hr_ne).symm
  have hsmul :=
    rootMultiplicity_charpoly_affine_eq (A.map Complex.ofReal) hζ_ne 0 (A.perronRoot : ℂ)
  simp only [zero_smul, add_zero, ← hμ_eq] at hsmul
  rw [hchar, hsmul]
  exact (rootMultiplicity_perronRoot_eq_one hA).2

end IrreducibleAndSimplicity

/-! ### Index of Cyclicity, Peripheral Cyclic Spectrum, and Primitive Matrices -/

section CyclicityAndPrimitive

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Index of cyclicity `h(A)` of a square real matrix `A`, defined as the number of distinct
complex eigenvalues of `A` with modulus equal to `perronRoot A`. -/
noncomputable def cyclicityIndex (A : Matrix S S ℝ) : ℕ :=
  by
    classical
    exact ((A.map Complex.ofReal).charpoly.roots.toFinset.filter
      (fun μ : ℂ ↦ ‖μ‖ = A.perronRoot)).card

/-- Definitional unfolding of `cyclicityIndex`. -/
theorem cyclicityIndex_def (A : Matrix S S ℝ) :
    cyclicityIndex A =
      by
        classical
        exact ((A.map Complex.ofReal).charpoly.roots.toFinset.filter
          (fun μ : ℂ ↦ ‖μ‖ = A.perronRoot)).card := rfl

/-- Because every peripheral eigenvalue of an irreducible matrix has algebraic multiplicity `1`,
counting roots of `(A.map Complex.ofReal).charpoly` of modulus `perronRoot A` with multiplicity
agrees with `cyclicityIndex A`. -/
theorem countP_roots_norm_eq_perronRoot [Nonempty S] {A : Matrix S S ℝ} (hA : A.IsIrreducible) :
    (by
      classical
      exact (A.map Complex.ofReal).charpoly.roots.countP (fun μ : ℂ ↦ ‖μ‖ = A.perronRoot)) =
      cyclicityIndex A := by
  classical
  set p := (A.map Complex.ofReal).charpoly
  set P : ℂ → Prop := fun μ ↦ ‖μ‖ = A.perronRoot
  have hnodup : (p.roots.filter P).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro μ
    rw [Multiset.count_filter]
    split_ifs with hP
    · rw [Polynomial.count_roots]
      by_cases hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal)
      · exact le_of_eq (rootMultiplicity_eq_one_of_isIrreducible_of_norm_eq_perronRoot hA hmem hP)
      · rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hmem
        rw [Polynomial.rootMultiplicity_eq_zero hmem]
        exact Nat.zero_le 1
    · exact Nat.zero_le 1
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup hnodup,
    Multiset.toFinset_filter, cyclicityIndex_def]

/-- If `ζ ^ d = 1` in a monoid and `(a : ℤ) ≡ (b : ℤ) [ZMOD (d : ℤ)]`, then `ζ ^ a = ζ ^ b`. -/
private lemma pow_eq_pow_of_nat_modEq {M : Type*} [Monoid M] {ζ : M} {d a b : ℕ}
    (hζ : ζ ^ d = 1) (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (d : ℤ)]) :
    ζ ^ a = ζ ^ b := by
  have aux : ∀ m n : ℕ, m ≤ n → (m : ℤ) ≡ (n : ℤ) [ZMOD (d : ℤ)] → ζ ^ m = ζ ^ n := by
    intro m n hmn hm
    have hdvd_z : (d : ℤ) ∣ ((n - m : ℕ) : ℤ) := by
      rw [Nat.cast_sub hmn]
      exact hm.dvd
    obtain ⟨k, hk⟩ := Int.ofNat_dvd.mp hdvd_z
    have hn_eq : n = m + d * k := by omega
    rw [hn_eq, pow_add, pow_mul, hζ, one_pow, mul_one]
  rcases le_total a b with hab | hba
  · exact aux a b hab hmod
  · exact (aux b a hba hmod.symm).symm

/-- **Cyclic structure of the peripheral spectrum**: for an irreducible real matrix `A` on a
nonempty finite state space, the complex eigenvalues `μ` of `A` with `‖μ‖ = perronRoot A` are
precisely `(perronRoot A) * ζ` as `ζ` ranges over the `matrixPeriod A`-th roots of unity in
`ℂ`. -/
theorem mem_spectrum_and_norm_eq_perronRoot_iff [Nonempty S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) {μ : ℂ} :
    (μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ‖μ‖ = A.perronRoot) ↔
      ∃ ζ : ℂ, ζ ^ A.matrixPeriod = 1 ∧ μ = (A.perronRoot : ℂ) * ζ := by
  set r : ℝ := A.perronRoot
  set d : ℕ := A.matrixPeriod
  have hr_pos : 0 < r := Matrix.perronRoot_pos_of_isIrreducible hA
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hd_ge : 1 ≤ d := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  obtain ⟨i₀⟩ := ‹Nonempty S›
  constructor
  · rintro ⟨hμ_spec, hμ_norm⟩
    obtain ⟨u, hu_norm, hconj⟩ :=
      exists_diagonal_conj_eq_smul_of_isIrreducible_of_norm_eq_perronRoot hA hμ_spec hμ_norm
    have hu_ne : ∀ i, u i ≠ 0 := fun i h ↦ by
      have h1 := hu_norm i
      simp [h] at h1
    set ζ : ℂ := μ / (r : ℂ)
    set D := Matrix.diagonal u
    set D_inv := Matrix.diagonal (fun i ↦ (u i)⁻¹)
    have hD_invD : D_inv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      exact inv_mul_cancel₀ (hu_ne i)
    have hDD_inv : D * D_inv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      exact mul_inv_cancel₀ (hu_ne i)
    set A_ℂ := A.map Complex.ofReal
    have hpow_conj : ∀ q : ℕ, D_inv * A_ℂ ^ q * D = (ζ ^ q) • (A_ℂ ^ q) := by
      intro q
      induction q with
      | zero => simp [hD_invD]
      | succ q ih =>
        calc
          D_inv * A_ℂ ^ (q + 1) * D
            = (D_inv * A_ℂ ^ q * D) * (D_inv * A_ℂ * D) := by
              rw [pow_succ]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc D D_inv (A_ℂ * D), hDD_inv, Matrix.one_mul]
          _ = ((ζ ^ q) • A_ℂ ^ q) * (ζ • A_ℂ) := by rw [ih, hconj]
          _ = (ζ ^ (q + 1)) • A_ℂ ^ (q + 1) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ, ← pow_succ]
    have hpow_map : ∀ q : ℕ, A_ℂ ^ q = (A ^ q).map Complex.ofReal := fun q ↦ by
      change (A.map Complex.ofRealHom) ^ q = (A ^ q).map Complex.ofRealHom
      exact (Matrix.map_pow A Complex.ofRealHom q).symm
    have hret : ∀ q : ℕ, 1 ≤ q → 0 < (A ^ q) i₀ i₀ → ζ ^ q = 1 := by
      intro q _ hpos
      have hdiag := congr_fun (congr_fun (hpow_conj q) i₀) i₀
      simp only [D_inv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, hpow_map q, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul] at hdiag
      have hcancel : (u i₀)⁻¹ * ((A ^ q) i₀ i₀ : ℂ) * u i₀ = ((A ^ q) i₀ i₀ : ℂ) := by
        calc
          (u i₀)⁻¹ * ((A ^ q) i₀ i₀ : ℂ) * u i₀ = ((A ^ q) i₀ i₀ : ℂ) * ((u i₀)⁻¹ * u i₀) := by
            ring
          _ = ((A ^ q) i₀ i₀ : ℂ) := by rw [inv_mul_cancel₀ (hu_ne i₀), mul_one]
      rw [hcancel] at hdiag
      have ha_ne : ((A ^ q) i₀ i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      exact mul_right_cancel₀ ha_ne (by simpa [one_mul] using hdiag.symm)
    have hdvd_state : orderOf ζ ∣ Matrix.statePeriod A i₀ :=
      Matrix.dvd_statePeriod_iff.mpr fun q hq1 hqpos ↦
        orderOf_dvd_of_pow_eq_one (hret q hq1 hqpos)
    have hdvd : orderOf ζ ∣ d := by
      dsimp only [d]
      rwa [Matrix.matrixPeriod_eq_statePeriod hA i₀]
    refine ⟨ζ, orderOf_dvd_iff_pow_eq_one.mp hdvd, ?_⟩
    exact (mul_div_cancel₀ μ hr_ne).symm
  · rintro ⟨ζ, hζ_pow, rfl⟩
    have hd_ne : d ≠ 0 := by omega
    have hζ_norm : ‖ζ‖ = 1 := by
      have hpow_norm : ‖ζ‖ ^ d = 1 := by
        rw [← norm_pow, hζ_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hd_ne).mp hpow_norm
    have hζ_ne : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_norm
    have hμ_norm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    refine ⟨?_, hμ_norm⟩
    obtain ⟨r₀, hr₀, v, hv, hAv₀⟩ := hA.exists_mulVec_eq_smul
    have hr_eq : r = r₀ := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr₀.le hv hAv₀
    have hAv : A *ᵥ v = r • v := hr_eq ▸ hAv₀
    set t : S → ℕ := fun j ↦ Matrix.firstPassageTime A i₀ j
    set z : S → ℂ := fun j ↦ ζ ^ (t j) * (v j : ℂ)
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hi₀ := congr_fun hz0 i₀
      simp only [z, Pi.zero_apply] at hi₀
      exact mul_ne_zero (pow_ne_zero (t i₀) hζ_ne)
        (Complex.ofReal_ne_zero.mpr (hv i₀).ne') hi₀
    have hstep : ∀ i j : S, 0 < A i j → ζ ^ (t j) = ζ * ζ ^ (t i) := by
      intro i j hij
      have hti_pos : 0 < (A ^ (t i)) i₀ i := Matrix.pow_firstPassageTime_pos (hA.hasAccess i₀ i)
      have hA1_pos : 0 < (A ^ 1) i j := by simpa using hij
      have hti1_pos : 0 < (A ^ (t i + 1)) i₀ j :=
        Matrix.pow_apply_add_pos_of_pos hA.nonneg hti_pos hA1_pos
      have hmod : ((t i + 1 : ℕ) : ℤ) ≡ (t j : ℤ) [ZMOD (d : ℤ)] :=
        (Matrix.exists_pow_cyclic_pos_iff_modEq hA i₀ j (t i + 1)).mp
          ⟨0, by simpa using hti1_pos⟩
      have heq := pow_eq_pow_of_nat_modEq hζ_pow hmod
      rw [← heq, pow_succ, mul_comm]
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, ?_⟩
    ext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z]
    have hterm : ∀ j : S, (A i j : ℂ) * (ζ ^ t j * (v j : ℂ)) =
        ζ * ζ ^ t i * ((A i j : ℂ) * (v j : ℂ)) := by
      intro j
      rcases eq_or_lt_of_le (hA.nonneg i j) with hij0 | hij_pos
      · simp [← hij0]
      · rw [hstep i j hij_pos]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrow : ∑ j : S, (A i j : ℂ) * (v j : ℂ) = (r : ℂ) * (v i : ℂ) := by
      simpa [mulVec, dotProduct] using congr_arg Complex.ofReal (congr_fun hAv i)
    rw [hrow]
    ring

/-- For any irreducible real matrix `A` on a nonempty finite state space, the index of cyclicity
`cyclicityIndex A` equals the combinatorial period `matrixPeriod A`. -/
theorem cyclicityIndex_eq_matrixPeriod [Nonempty S] {A : Matrix S S ℝ} (hA : A.IsIrreducible) :
    cyclicityIndex A = A.matrixPeriod := by
  classical
  set d := A.matrixPeriod
  set r := A.perronRoot
  have hd_ge : 1 ≤ d := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  have hd_ne : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd_ne⟩
  have hr_pos : 0 < r := Matrix.perronRoot_pos_of_isIrreducible hA
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd_ne
  set f : ℕ → ℂ := fun k ↦ (r : ℂ) * ω ^ k
  set F := (A.map Complex.ofReal).charpoly.roots.toFinset.filter (fun μ : ℂ ↦ ‖μ‖ = r)
  have hF_eq : F = (Finset.range d).image f := by
    ext μ
    rw [Finset.mem_image]
    have hmem : μ ∈ F ↔ μ ∈ spectrum ℂ (A.map Complex.ofReal) ∧ ‖μ‖ = r := by
      simp only [F, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots ((Matrix.charpoly_monic _).ne_zero),
        ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    rw [hmem, mem_spectrum_and_norm_eq_perronRoot_iff hA]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hω.eq_pow_of_pow_eq_one hζ
      exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · rintro ⟨k, -, rfl⟩
      refine ⟨ω ^ k, ?_, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hinj : Set.InjOn f (Finset.range d) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hω.pow_inj hi hj (mul_left_cancel₀ hr_ne hij)
  have hcard : F.card = d := by
    rw [hF_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [cyclicityIndex_def]
  convert hcard

/-- Every irreducible real matrix on a nonempty finite state space has cyclicity index at least
`1`. -/
theorem one_le_cyclicityIndex_of_isIrreducible [Nonempty S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) :
    1 ≤ cyclicityIndex A := by
  rw [cyclicityIndex_eq_matrixPeriod hA]
  exact Matrix.one_le_matrixPeriod_of_isIrreducible hA

/-- **Spectral characterization of primitivity**: an irreducible matrix `A` on a nonempty finite
state space is primitive if and only if `perronRoot A` is strictly greater in magnitude than every
other complex eigenvalue of `A`. -/
theorem isPrimitive_iff_forall_norm_lt_perronRoot [Nonempty S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) :
    A.IsPrimitive ↔
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (A.perronRoot : ℂ) → ‖μ‖ < A.perronRoot := by
  constructor
  · intro hprim μ hμ hne
    obtain ⟨r, hr, v, hv, hAv⟩ := hA.exists_mulVec_eq_smul
    have hr_eq : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hv hAv
    rw [hr_eq] at hne ⊢
    exact hprim.norm_lt_of_mem_spectrum hv hAv hμ hne
  · intro hlt
    have hcard : cyclicityIndex A = 1 := by
      classical
      set F := (A.map Complex.ofReal).charpoly.roots.toFinset.filter
        (fun μ : ℂ ↦ ‖μ‖ = A.perronRoot)
      have hset : F = {(A.perronRoot : ℂ)} := by
        ext μ
        simp only [F, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots ((Matrix.charpoly_monic _).ne_zero),
          ← Matrix.mem_spectrum_iff_isRoot_charpoly, Finset.mem_singleton]
        constructor
        · rintro ⟨hμ_spec, hμ_norm⟩
          by_contra hne
          linarith [hlt μ hμ_spec hne]
        · rintro rfl
          exact ⟨(perronRoot_mem_spectrum_of_nonneg hA.nonneg).1,
            by rw [Complex.norm_real, Real.norm_of_nonneg (Matrix.perronRoot_nonneg A)]⟩
      have hc : F.card = 1 := by rw [hset, Finset.card_singleton]
      rw [cyclicityIndex_def]
      convert hc
    rw [cyclicityIndex_eq_matrixPeriod hA] at hcard
    exact Matrix.isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hA hcard

/-- An irreducible matrix `A` on a nonempty finite state space is primitive if and only if its
index of cyclicity equals `1`. -/
theorem isPrimitive_iff_cyclicityIndex_eq_one [Nonempty S] {A : Matrix S S ℝ}
    (hA : A.IsIrreducible) :
    A.IsPrimitive ↔ cyclicityIndex A = 1 := by
  rw [Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one,
    cyclicityIndex_eq_matrixPeriod hA]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩

/-! ### Two-State Swap Matrix Example -/

/-- The `2 × 2` off-diagonal swap matrix `![![0, 1], ![1, 0]]`, serving as the canonical
irreducible non-primitive row-stochastic matrix with spectrum `{1, -1}` and cyclicity index
`2`. -/
def swapExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `swapExampleMatrix`. -/
theorem swapExampleMatrix_def :
    swapExampleMatrix = Matrix.of ![![0, 1], ![1, 0]] := rfl

/-- `swapExampleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_swapExampleMatrix : IsStochasticMatrix swapExampleMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swapExampleMatrix]
  · fin_cases i <;> simp [swapExampleMatrix, Fin.sum_univ_two]

/-- `swapExampleMatrix` is irreducible. -/
theorem isIrreducible_swapExampleMatrix : swapExampleMatrix.IsIrreducible := by
  rw [isIrreducible_iff_nonneg_and_exists_pow_pos]
  refine ⟨isStochasticMatrix_swapExampleMatrix.nonneg, fun i j ↦ ?_⟩
  have hsq : swapExampleMatrix ^ 2 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sq, swapExampleMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by simp [hsq]⟩
  · exact ⟨1, by omega, by simp [swapExampleMatrix]⟩
  · exact ⟨1, by omega, by simp [swapExampleMatrix]⟩
  · exact ⟨2, by omega, by simp [hsq]⟩

/-- The complex characteristic polynomial of `swapExampleMatrix` is `X ^ 2 - 1`. -/
theorem charpoly_map_swapExampleMatrix :
    (swapExampleMatrix.map Complex.ofReal).charpoly = X ^ 2 - 1 := by
  rw [Matrix.charpoly_fin_two]
  simp [swapExampleMatrix, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- The complex spectrum of `swapExampleMatrix` is `{1, -1}`. -/
theorem spectrum_swapExampleMatrix :
    spectrum ℂ (swapExampleMatrix.map Complex.ofReal) = {1, -1} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_swapExampleMatrix]
  simp [Polynomial.IsRoot, sub_eq_zero, sq_eq_one_iff]

/-- `swapExampleMatrix` has cyclicity index `2`. -/
theorem cyclicityIndex_swapExampleMatrix : cyclicityIndex swapExampleMatrix = 2 := by
  classical
  have hρ : swapExampleMatrix.perronRoot = 1 :=
    perronRoot_eq_one_of_isStochasticMatrix isStochasticMatrix_swapExampleMatrix
  set F := (swapExampleMatrix.map Complex.ofReal).charpoly.roots.toFinset.filter
    (fun μ : ℂ ↦ ‖μ‖ = swapExampleMatrix.perronRoot)
  have hset : F = {1, -1} := by
    ext μ
    simp only [F, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots ((Matrix.charpoly_monic _).ne_zero),
      ← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum_swapExampleMatrix, hρ,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl) <;> simp
  have hc : F.card = 2 := by rw [hset, Finset.card_pair (by norm_num : (1 : ℂ) ≠ -1)]
  rw [cyclicityIndex_def]
  convert hc

/-- `swapExampleMatrix` is not primitive. -/
theorem not_isPrimitive_swapExampleMatrix : ¬ swapExampleMatrix.IsPrimitive := by
  rw [isPrimitive_iff_cyclicityIndex_eq_one isIrreducible_swapExampleMatrix,
    cyclicityIndex_swapExampleMatrix]
  decide

/-- Combined spectral and structural properties of `swapExampleMatrix`: irreducibility, failure of
primitivity, exact spectrum `{1, -1}`, and cyclicity index `2`. -/
theorem swapExampleMatrix_properties :
    swapExampleMatrix.IsIrreducible ∧
      ¬ swapExampleMatrix.IsPrimitive ∧
      spectrum ℂ (swapExampleMatrix.map Complex.ofReal) = {1, -1} ∧
      cyclicityIndex swapExampleMatrix = 2 :=
  ⟨isIrreducible_swapExampleMatrix, not_isPrimitive_swapExampleMatrix,
    spectrum_swapExampleMatrix, cyclicityIndex_swapExampleMatrix⟩

end CyclicityAndPrimitive

/-! ### Ergodic and Regular MDPs and Policy Jacobian Eigenvalue Disk -/

namespace DiscountedMDP

section ErgodicAndRegular

/-- A finite discounted MDP is ergodic if the transition matrix `P^π` associated with every
deterministic stationary policy `π` is irreducible. -/
def IsErgodic {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A) : Prop :=
  ∀ π : S → A, (M.policyMatrix π).IsIrreducible

/-- Definitional unfolding of `DiscountedMDP.IsErgodic`. -/
theorem isErgodic_def {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A) :
    M.IsErgodic = ∀ π : S → A, (M.policyMatrix π).IsIrreducible := rfl

/-- Characterization of `DiscountedMDP.IsErgodic` by policywise irreducibility of `P^π`. -/
@[simp, grind =]
theorem isErgodic_iff {S A : Type*} [Fintype S] [Fintype A] {M : DiscountedMDP S A} :
    M.IsErgodic ↔ ∀ π : S → A, (M.policyMatrix π).IsIrreducible := Iff.rfl

/-- A finite discounted MDP is regular if the transition matrix `P^π` associated with every
deterministic stationary policy `π` is primitive. -/
def IsRegular {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A) : Prop :=
  by
    classical
    exact ∀ π : S → A, (M.policyMatrix π).IsPrimitive

/-- Definitional unfolding of `DiscountedMDP.IsRegular`. -/
theorem isRegular_def {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A) :
    M.IsRegular = by
      classical
      exact ∀ π : S → A, (M.policyMatrix π).IsPrimitive := rfl

/-- Characterization of `DiscountedMDP.IsRegular` by policywise primitivity of `P^π`. -/
@[simp, grind =]
theorem isRegular_iff {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {M : DiscountedMDP S A} :
    M.IsRegular ↔ ∀ π : S → A, (M.policyMatrix π).IsPrimitive := by
  rw [isRegular_def]
  convert Iff.rfl

/-- Every regular finite discounted MDP is ergodic. -/
theorem IsRegular.isErgodic {S A : Type*} [Fintype S] [Fintype A] {M : DiscountedMDP S A}
    (hM : M.IsRegular) : M.IsErgodic := by
  classical
  intro π
  exact (isRegular_iff.mp hM π).isIrreducible

/-- On a nonempty state space, every policy transition matrix `P^π` has Perron root `1`. -/
@[simp]
theorem perronRoot_policyMatrix {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (M : DiscountedMDP S A) (π : S → A) :
    (M.policyMatrix π).perronRoot = 1 :=
  perronRoot_eq_one_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π)

/-- Policy cyclicity index `h_π = h(P^π)` counting the complex eigenvalues of `P^π` of modulus
`perronRoot (P^π)`. -/
noncomputable def policyCyclicity {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (M : DiscountedMDP S A) (π : S → A) : ℕ :=
  cyclicityIndex (M.policyMatrix π)

/-- Definitional unfolding of `DiscountedMDP.policyCyclicity`. -/
theorem policyCyclicity_def {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (M : DiscountedMDP S A) (π : S → A) :
    M.policyCyclicity π = cyclicityIndex (M.policyMatrix π) := rfl

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- On a nonempty state space, `1` belongs to the complex spectrum of `P^π` for every policy
`π`. -/
theorem one_mem_spectrum_policyMatrix [Nonempty S] (M : DiscountedMDP S A) (π : S → A) :
    (1 : ℂ) ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal) :=
  one_mem_spectrum_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π)

/-- Every complex eigenvalue `μ` of `P^π` satisfies `‖μ‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_policyMatrix (M : DiscountedMDP S A) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal)) :
    ‖μ‖ ≤ 1 :=
  norm_le_one_of_mem_spectrum_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π) hμ

/-- Every complex eigenvalue `μ` of `P^π` with `‖μ‖ ≠ 1` lies strictly inside the unit circle
(`‖μ‖ < 1`). -/
theorem norm_lt_one_of_mem_spectrum_policyMatrix_of_norm_ne_one (M : DiscountedMDP S A)
    (π : S → A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal))
    (hnorm : ‖μ‖ ≠ 1) :
    ‖μ‖ < 1 :=
  (M.norm_le_one_of_mem_spectrum_policyMatrix π hμ).lt_of_ne hnorm

/-- For an ergodic MDP on a nonempty state space, `h_π ≥ 1` for every policy `π`. -/
theorem IsErgodic.one_le_policyCyclicity [Nonempty S] {M : DiscountedMDP S A} (hM : M.IsErgodic)
    (π : S → A) :
    1 ≤ M.policyCyclicity π :=
  one_le_cyclicityIndex_of_isIrreducible (hM π)

/-- For an ergodic MDP on a nonempty state space, `h_π` equals the combinatorial period of
`P^π`. -/
theorem IsErgodic.policyCyclicity_eq_matrixPeriod [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsErgodic) (π : S → A) :
    M.policyCyclicity π = (M.policyMatrix π).matrixPeriod :=
  cyclicityIndex_eq_matrixPeriod (hM π)

/-- For an ergodic MDP on a nonempty state space, every unit-modulus eigenvalue of `P^π` is a
simple root of its characteristic polynomial. -/
theorem IsErgodic.rootMultiplicity_eq_one_of_norm_eq_one [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsErgodic) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal)) (hnorm : ‖μ‖ = 1) :
    ((M.policyMatrix π).map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := by
  refine rootMultiplicity_eq_one_of_isIrreducible_of_norm_eq_perronRoot (hM π) hμ ?_
  rw [M.perronRoot_policyMatrix π, hnorm]

/-- On a nonempty state space, a finite discounted MDP is regular if and only if it is ergodic and
`h_π = 1` for every deterministic policy `π`. -/
theorem isRegular_iff_isErgodic_and_policyCyclicity_eq_one [Nonempty S] {M : DiscountedMDP S A} :
    M.IsRegular ↔ M.IsErgodic ∧ ∀ π : S → A, M.policyCyclicity π = 1 := by
  rw [isRegular_iff]
  refine ⟨fun h ↦ ⟨fun π ↦ (h π).isIrreducible, fun π ↦ ?_⟩, fun ⟨herg, hcyc⟩ π ↦ ?_⟩
  · exact (isPrimitive_iff_cyclicityIndex_eq_one (h π).isIrreducible).mp (h π)
  · exact (isPrimitive_iff_cyclicityIndex_eq_one (herg π)).mpr (hcyc π)

/-- For a regular MDP on a nonempty state space, every complex eigenvalue `μ ≠ 1` of `P^π` lies
strictly inside the unit circle (`‖μ‖ < 1`). -/
theorem IsRegular.norm_lt_one_of_mem_spectrum_policyMatrix [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsRegular) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ < 1 := by
  have hprim : (M.policyMatrix π).IsPrimitive := isRegular_iff.mp hM π
  have hlt := (isPrimitive_iff_forall_norm_lt_perronRoot hprim.isIrreducible).mp hprim μ hμ
  rw [M.perronRoot_policyMatrix π, Complex.ofReal_one] at hlt
  exact hlt hne

/-! ### Spectrum of the Policy Evaluation Jacobian `I - γ P^π` -/

/-- Complex cast of `policyJacobian π = I - γ P^π`. -/
theorem map_ofReal_policyJacobian (M : DiscountedMDP S A) (π : S → A) :
    (M.policyJacobian π).map Complex.ofReal =
      1 - (M.γ : ℂ) • (M.policyMatrix π).map Complex.ofReal := by
  ext i j
  by_cases hij : i = j <;> simp [policyJacobian_def, hij]

/-- Affine spectral correspondence between the policy Jacobian `I - γ P^π` and `P^π`: `μ` belongs
to the complex spectrum of `I - γ P^π` if and only if `μ = 1 - γ * lam` for some complex
eigenvalue `lam` of `P^π`. -/
theorem mem_spectrum_policyJacobian_iff (M : DiscountedMDP S A) (π : S → A) {μ : ℂ} :
    μ ∈ spectrum ℂ ((M.policyJacobian π).map Complex.ofReal) ↔
      ∃ lam ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal), μ = 1 - (M.γ : ℂ) * lam := by
  rw [M.map_ofReal_policyJacobian π, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  have hγ_ne : (M.γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.γ_pos.ne'
  constructor
  · rintro ⟨z, hz, hJz⟩
    rw [sub_mulVec, one_mulVec, smul_mulVec] at hJz
    set lam : ℂ := (1 - μ) / (M.γ : ℂ)
    refine ⟨lam, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, ?_⟩, ?_⟩
    · ext i
      have hi := congr_fun hJz i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul : (M.γ : ℂ) * (((M.policyMatrix π).map Complex.ofReal *ᵥ z) i) =
          (1 - μ) * z i := by linear_combination -hi
      calc
        ((M.policyMatrix π).map Complex.ofReal *ᵥ z) i
          = (M.γ : ℂ)⁻¹ * ((M.γ : ℂ) * (((M.policyMatrix π).map Complex.ofReal *ᵥ z) i)) := by
            rw [inv_mul_cancel_left₀ hγ_ne]
        _ = (M.γ : ℂ)⁻¹ * ((1 - μ) * z i) := by rw [hmul]
        _ = lam * z i := by simp only [lam, div_eq_mul_inv]; ring
    · simp only [lam]
      field_simp [hγ_ne]
      ring
  · rintro ⟨lam, hlam, rfl⟩
    obtain ⟨z, hz, hPz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    refine ⟨z, hz, ?_⟩
    rw [sub_mulVec, one_mulVec, smul_mulVec, hPz]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Every complex eigenvalue `μ` of `I - γ P^π` lies within distance `γ` of `1`:
`‖μ - 1‖ ≤ γ`. -/
theorem norm_sub_one_le_of_mem_spectrum_policyJacobian (M : DiscountedMDP S A) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyJacobian π).map Complex.ofReal)) :
    ‖μ - 1‖ ≤ M.γ := by
  obtain ⟨lam, hlam, rfl⟩ := (M.mem_spectrum_policyJacobian_iff π).mp hμ
  have hsub : (1 - (M.γ : ℂ) * lam) - 1 = -(M.γ : ℂ) * lam := by ring
  rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg M.γ_nonneg]
  exact mul_le_of_le_one_right M.γ_nonneg (M.norm_le_one_of_mem_spectrum_policyMatrix π hlam)

/-- Every complex eigenvalue of `I - γ P^π` belongs to the closed disk `Metric.closedBall 1 γ` in
the complex plane. -/
theorem mem_closedBall_of_mem_spectrum_policyJacobian (M : DiscountedMDP S A) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyJacobian π).map Complex.ofReal)) :
    μ ∈ Metric.closedBall (1 : ℂ) M.γ := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact M.norm_sub_one_le_of_mem_spectrum_policyJacobian π hμ

/-- Algebraic multiplicity preservation under the affine transformation `lam ↦ 1 - γ * lam`
between `P^π` and `I - γ P^π`. -/
theorem rootMultiplicity_policyJacobian_eq (M : DiscountedMDP S A) (π : S → A) (lam : ℂ) :
    ((M.policyJacobian π).map Complex.ofReal).charpoly.rootMultiplicity (1 - (M.γ : ℂ) * lam) =
      ((M.policyMatrix π).map Complex.ofReal).charpoly.rootMultiplicity lam := by
  have hγ_ne : -(M.γ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr M.γ_pos.ne')
  have haff := rootMultiplicity_charpoly_affine_eq ((M.policyMatrix π).map Complex.ofReal)
    hγ_ne 1 lam
  have hmat : -(M.γ : ℂ) • (M.policyMatrix π).map Complex.ofReal + (1 : ℂ) • 1 =
      (M.policyJacobian π).map Complex.ofReal := by
    rw [M.map_ofReal_policyJacobian π, neg_smul, one_smul, sub_eq_neg_add]
  have hval : -(M.γ : ℂ) * lam + 1 = 1 - (M.γ : ℂ) * lam := by ring
  rwa [hmat, hval] at haff

/-- For an ergodic MDP on a nonempty state space, every peripheral complex eigenvalue `μ` of
`I - γ P^π` on the boundary circle `‖μ - 1‖ = γ` has algebraic multiplicity `1`. -/
theorem IsErgodic.rootMultiplicity_policyJacobian_eq_one_of_norm_sub_one_eq [Nonempty S]
    {M : DiscountedMDP S A} (hM : M.IsErgodic) (π : S → A) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((M.policyJacobian π).map Complex.ofReal)) (hnorm : ‖μ - 1‖ = M.γ) :
    ((M.policyJacobian π).map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := by
  obtain ⟨lam, hlam, rfl⟩ := (M.mem_spectrum_policyJacobian_iff π).mp hμ
  rw [M.rootMultiplicity_policyJacobian_eq π lam]
  have hlam_norm : ‖lam‖ = 1 := by
    have hsub : (1 - (M.γ : ℂ) * lam) - 1 = -(M.γ : ℂ) * lam := by ring
    rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg M.γ_nonneg] at hnorm
    exact mul_left_cancel₀ M.γ_pos.ne' (by linarith)
  exact hM.rootMultiplicity_eq_one_of_norm_eq_one π hlam hlam_norm

end ErgodicAndRegular

end DiscountedMDP

end Papers.arxiv_2404_06136
