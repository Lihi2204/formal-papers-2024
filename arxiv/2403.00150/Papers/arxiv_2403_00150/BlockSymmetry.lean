module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Concepción Torres-Guzmán, Alfredo
   Díaz-de-Anda, Jesús Arriaga, "Exact closed forms for the transmittance of electromagnetic
   waves in one-dimensional anisotropic periodic media", arXiv:2403.00150 (v1),
   https://arxiv.org/abs/2403.00150v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00150.Defs
public import PaperLib.LinearAlgebra.Matrix.QuarticPowerReduction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block Symmetry, Eigenvector Reduction, and Reciprocal Characteristic Polynomials

This module formalizes Section 4 and Appendices A–B of `arXiv:2403.00150v1` under standard Lean
axioms, using the definitions from `Papers.arxiv_2403_00150.Defs` and the quartic trace
invariants from `PaperLib.LinearAlgebra.Matrix.QuarticPowerReduction`:

* **Section 4 (Traceless matrix condition and diagonalized transfer matrix)**:
  equivalence between vanishing odd quartic invariants `η = τ = 0` and vanishing odd power
  traces `tr(Δ) = tr(Δ^3) = 0`, even biquadratic characteristic polynomial and Cayley–Hamilton
  identity, root non-degeneracy (`det Δ ≠ 0` and `(tr(Δ^2))^2 ≠ 16 det Δ`), and the
  diagonalized form of `layerTransfer` with determinant `1`.
* **Appendix A (`2 × 2` block trace criteria, Type I / Type II classes, and eigenvector blocks)**:
  the `2 × 2` traceless cube identity `A^3 = (-det A) A`, `4 × 4` block trace criteria for
  `tr(Δ^3) = 0` and the decoupled-block determinant/non-degeneracy formula, Pauli `σ_z`
  conjugation characterizations of `HasZeroDiag` / `HasZeroOffDiag` and `IsLayerType`, and
  the `2 × 2` block relations for the eigenvector matrix `V` and its inverse `V⁻¹`.
* **Appendix B (Interchange matrix `W = V₁⁻¹ V₂`, trace expansion, and `η = τ`)**:
  definitions of `layerInterchangeW`, `omegaBlock`, `lambdaBlock`, `gammaBlock`, `sigmaBlock`,
  the `2 × 2` block formulas for `W` and `W'`, the 4-term block trace expansion for `Tr(T_c)`
  and `Tr(T_c⁻¹)`, the unconditional proof that two layers of the same symmetry type satisfy
  `J_t T_c J_t = T₂⁻¹ T₁⁻¹`, `Tr(T_c) = Tr(T_c⁻¹)`, `η(T_c) = τ(T_c)`, and `det(T_c) = 1`,
  and the inverse Cayley–Hamilton equation for `T_c⁻¹`.
* **Source discrepancy counterexamples**:
  explicit non-degenerate witnesses refuting the Appendix A converse claim on products of
  off-diagonal blocks and the Appendix B converse claim that `Tr(T_c) = Tr(T_c⁻¹)` forces
  the two layers to have the same symmetry type.

## Main declarations

* `Papers.arxiv_2403_00150.even_charpoly_trace_conditions`,
  `Papers.arxiv_2403_00150.even_quartic_roots_nondeg`,
  `Papers.arxiv_2403_00150.layerTransfer_eq_conj_diagonal`,
  `Papers.arxiv_2403_00150.det_layerTransfer_of_even`.
* `Papers.arxiv_2403_00150.trace_cube_of_block_trace_zero`,
  `Papers.arxiv_2403_00150.det_of_offDiagBlock_zero`,
  `Papers.arxiv_2403_00150.pauliZ_conj_neg_iff`,
  `Papers.arxiv_2403_00150.pauliZ_conj_pos_iff`,
  `Papers.arxiv_2403_00150.isLayerType_iff_blockSymmJ_conj`,
  `Papers.arxiv_2403_00150.eigenBlock_eqs_of_diag`,
  `Papers.arxiv_2403_00150.eigenvectorBlock_eq`,
  `Papers.arxiv_2403_00150.invEigenvectorBlock_eq`.
* `Papers.arxiv_2403_00150.layerInterchangeW`, `Papers.arxiv_2403_00150.omegaBlock`,
  `Papers.arxiv_2403_00150.lambdaBlock`, `Papers.arxiv_2403_00150.gammaBlock`,
  `Papers.arxiv_2403_00150.sigmaBlock`,
  `Papers.arxiv_2403_00150.same_type_unitCellTransfer_trace_inv`,
  `Papers.arxiv_2403_00150.same_type_quarticEta_eq_tau`,
  `Papers.arxiv_2403_00150.inv_unitCellTransfer_charpoly`.
* `Papers.arxiv_2403_00150.erratum_appendixA_diag_product_converse_counterexample`,
  `Papers.arxiv_2403_00150.erratum_appendixB_converse_counterexample`.

## Source correspondence

* Section 4 (Eqs. (22)-(28)): `even_charpoly_trace_conditions`, `charpoly_of_even_traces`,
  `cayleyHamilton_of_even_traces`, `even_quartic_roots_nondeg`,
  `quarticZeta_sq_ne_four_mul_det_iff`, `eigenvalue_smul_det_eq_zero_iff`,
  `layerTransfer_eq_conj_diagonal`, `det_layerTransfer_of_even`.
* Appendix A (Eqs. (51)-(79)): `trace_cube_of_block_trace_zero`, `det_of_offDiagBlock_zero`,
  `nondeg_of_offDiagBlock_zero_iff`, `pauliZ_conj_neg_iff`, `pauliZ_conj_pos_iff`,
  `isLayerType_iff_blockSymmJ_conj`, `eigenBlock_eqs_of_diag`, `eigenvectorBlock_eq`,
  `invEigenvectorBlock_eq`.
* Appendix B (Eqs. (80)-(89)): `omegaBlock`, `lambdaBlock`, `gammaBlock`, `sigmaBlock`,
  `layerInterchangeW`, `layerInterchangeW_eq_from2x2Blocks`,
  `layerInterchangeW_inv_eq_from2x2Blocks`, `trace_block_interchange_eq`,
  `trace_block_interchange_inv_eq`, `same_type_unitCellTransfer_trace_inv`,
  `same_type_quarticEta_eq_tau`, `inv_unitCellTransfer_charpoly`.

## Formalization Notes

* Appendix A (`periodic-optic-rev2.tex:1041-1049`): the prose claims that if `Δ₁₂ Δ₂₁` and
  `Δ₂₁ Δ₁₂` both have zero off-diagonal entries, then `Δ₁₂` and `Δ₂₁` must both have zero
  diagonal or both have zero off-diagonal entries;
  `erratum_appendixA_diag_product_converse_counterexample` constructs an explicit non-degenerate
  traceless matrix satisfying all trace and product hypotheses while belonging to neither Type I
  nor Type II.
* Appendix B (`periodic-optic-rev2.tex:1343-1347`): the prose claims that `Tr(T_c) = Tr(T_c⁻¹)`
  holds only if the two layers have the same symmetry type;
  `erratum_appendixB_converse_counterexample` constructs explicit non-degenerate Type I and
  Type II layers at positive thicknesses `ℓ₁ = ℓ₂ = π` satisfying `Tr(T_c) = Tr(T_c⁻¹)` and
  `η(T_c) = τ(T_c)` despite having opposite types.
-/

public section

namespace Papers.arxiv_2403_00150

open Matrix Polynomial

/-! ### 1. Section 4: Even Characteristic Polynomial, Non-degeneracy, and Diagonalization -/

/-- A `4 × 4` complex matrix has vanishing odd quartic invariants `η = 0` and `τ = 0` if and only
if both `Δ` and `Δ ^ 3` are traceless. -/
theorem even_charpoly_trace_conditions (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.quarticEta Δ = 0 ∧ Matrix.quarticTau Δ = 0 ↔ Δ.trace = 0 ∧ (Δ ^ 3).trace = 0 :=
  (Matrix.even_charpoly_fin_four_iff Δ).symm

/-- When `Δ` and `Δ ^ 3` are traceless, the characteristic polynomial of `Δ` takes the even
biquadratic form `X ^ 4 + C (quarticZeta Δ) * X ^ 2 + C Δ.det`. -/
theorem charpoly_of_even_traces {Δ : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Δ.trace = 0)
    (h3 : (Δ ^ 3).trace = 0) :
    Δ.charpoly = X ^ 4 + C (Matrix.quarticZeta Δ) * X ^ 2 + C Δ.det := by
  have hζ : Matrix.quarticZeta Δ = -(⅟(2 : ℂ) * (Δ ^ 2).trace) := by
    rw [Matrix.quarticZeta_def, h1]
    ring
  rw [Matrix.charpoly_fin_four_of_trace_eq_zero h1 h3, hζ, C_neg, neg_mul, sub_eq_add_neg]

/-- When `Δ` and `Δ ^ 3` are traceless, `Δ` satisfies the even Cayley–Hamilton identity
`Δ ^ 4 + quarticZeta Δ • Δ ^ 2 + Δ.det • 1 = 0`. -/
theorem cayleyHamilton_of_even_traces {Δ : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Δ.trace = 0)
    (h3 : (Δ ^ 3).trace = 0) :
    Δ ^ 4 + Matrix.quarticZeta Δ • Δ ^ 2 + Δ.det • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  have hζ : Matrix.quarticZeta Δ = -(⅟(2 : ℂ) * (Δ ^ 2).trace) := by
    rw [Matrix.quarticZeta_def, h1]
    ring
  have h := Matrix.cayleyHamilton_fin_four_of_trace_eq_zero h1 h3
  rwa [hζ, neg_smul, ← sub_eq_add_neg]

/-- Vieta relations for a factored even quartic polynomial
`X ^ 4 + C ζ * X ^ 2 + C δ₀ = (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂)`. -/
theorem even_quartic_vieta_of_factor {ζ δ₀ p₁ p₂ : ℂ}
    (hpoly : X ^ 4 + C ζ * X ^ 2 + C δ₀ =
      (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂)) :
    p₁ ^ 2 + p₂ ^ 2 = -ζ ∧ p₁ ^ 2 * p₂ ^ 2 = δ₀ := by
  have hexp :
      (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂) =
        X ^ 4 - C (p₁ ^ 2 + p₂ ^ 2) * X ^ 2 + C (p₁ ^ 2 * p₂ ^ 2) := by
    simp only [map_add, map_mul, map_pow]
    ring
  rw [hexp] at hpoly
  have hc2 := congrArg (fun q : ℂ[X] ↦ q.coeff 2) hpoly
  have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hpoly
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C, mul_ite, mul_one,
    mul_zero] at hc2 hc0
  norm_num at hc2 hc0
  exact ⟨by linear_combination hc2, hc0.symm⟩

/-- Non-degeneracy of paired roots `±p₁, ±p₂` from the Vieta relations `p₁ ^ 2 + p₂ ^ 2 = -ζ`
and `p₁ ^ 2 * p₂ ^ 2 = δ₀`. -/
theorem even_quartic_roots_nondeg_of_vieta {ζ δ₀ p₁ p₂ : ℂ}
    (hsum : p₁ ^ 2 + p₂ ^ 2 = -ζ) (hprod : p₁ ^ 2 * p₂ ^ 2 = δ₀) :
    (p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ ≠ p₂ ∧ p₁ ≠ -p₂) ↔ (δ₀ ≠ 0 ∧ ζ ^ 2 ≠ 4 * δ₀) := by
  have hdisc : ζ ^ 2 - 4 * δ₀ = ((p₁ - p₂) * (p₁ + p₂)) ^ 2 := by
    rw [← hprod, show ζ = -(p₁ ^ 2 + p₂ ^ 2) by linear_combination hsum]
    ring
  constructor
  · rintro ⟨hp1, hp2, hne, hneneg⟩
    refine ⟨?_, ?_⟩
    · rw [← hprod]
      exact mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 2 hp2)
    · intro h
      have h0 : ζ ^ 2 - 4 * δ₀ = 0 := sub_eq_zero.mpr h
      rw [hdisc, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h0
      rcases h0 with rfl | rfl
      · exact hne rfl
      · exact hneneg rfl
  · rintro ⟨hδ, hdiscne⟩
    have hmul : p₁ ^ 2 * p₂ ^ 2 ≠ 0 := by rwa [hprod]
    have hp1 : p₁ ≠ 0 := fun h ↦ hmul (by simp [h])
    have hp2 : p₂ ≠ 0 := fun h ↦ hmul (by simp [h])
    have hsq : ((p₁ - p₂) * (p₁ + p₂)) ^ 2 ≠ 0 := by
      rw [← hdisc]
      exact sub_ne_zero.mpr hdiscne
    have hsub : p₁ - p₂ ≠ 0 := fun h ↦ hsq (by simp [h])
    have hadd : p₁ + p₂ ≠ 0 := fun h ↦ hsq (by simp [h])
    refine ⟨hp1, hp2, sub_ne_zero.mp hsub, fun h ↦ hadd (by rw [h, neg_add_cancel])⟩

/-- **Root non-degeneracy for factored even quartics** (Section 4): the four roots
`p₁, p₂, -p₁, -p₂` of `X ^ 4 + C ζ * X ^ 2 + C δ₀` are nonzero and pairwise distinct if and
only if `δ₀ ≠ 0` and `ζ ^ 2 ≠ 4 * δ₀`. -/
theorem even_quartic_roots_nondeg {ζ δ₀ p₁ p₂ : ℂ}
    (hpoly : X ^ 4 + C ζ * X ^ 2 + C δ₀ =
      (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂)) :
    (p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ ≠ p₂ ∧ p₁ ≠ -p₂) ↔ (δ₀ ≠ 0 ∧ ζ ^ 2 ≠ 4 * δ₀) := by
  obtain ⟨hsum, hprod⟩ := even_quartic_vieta_of_factor hpoly
  exact even_quartic_roots_nondeg_of_vieta hsum hprod

/-- Trace form of the non-degeneracy discriminant for traceless `4 × 4` matrices:
`quarticZeta Δ ^ 2 ≠ 4 * Δ.det ↔ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det`. -/
theorem quarticZeta_sq_ne_four_mul_det_iff {Δ : Matrix (Fin 4) (Fin 4) ℂ} (h1 : Δ.trace = 0) :
    Matrix.quarticZeta Δ ^ 2 ≠ 4 * Δ.det ↔ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det := by
  have hζ : Matrix.quarticZeta Δ = -(1 / 2 : ℂ) * (Δ ^ 2).trace := by
    rw [Matrix.quarticZeta_def, h1, invOf_eq_inv]
    norm_num
  have hid : 4 * (Matrix.quarticZeta Δ ^ 2 - 4 * Δ.det) = ((Δ ^ 2).trace) ^ 2 - 16 * Δ.det := by
    rw [hζ]
    ring
  constructor <;> intro h heq
  · apply h
    have h0 : ((Δ ^ 2).trace) ^ 2 - 16 * Δ.det = 0 := sub_eq_zero.mpr heq
    rw [← hid, mul_eq_zero] at h0
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    exact sub_eq_zero.mp (h0.resolve_left h4)
  · apply h
    have h0 : Matrix.quarticZeta Δ ^ 2 - 4 * Δ.det = 0 := sub_eq_zero.mpr heq
    have h0' : ((Δ ^ 2).trace) ^ 2 - 16 * Δ.det = 0 := by rw [← hid, h0, mul_zero]
    exact sub_eq_zero.mp h0'

/-- Over `ℂ`, any `4 × 4` matrix with `Δ.trace = 0` and `(Δ ^ 3).trace = 0` has paired eigenvalues
`±p₁, ±p₂` whose nonzero pairwise distinctness is equivalent to
`Δ.det ≠ 0 ∧ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det`. -/
theorem exists_even_roots_nondeg_of_even_traces {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    (h1 : Δ.trace = 0) (h3 : (Δ ^ 3).trace = 0) :
    ∃ p₁ p₂ : ℂ,
      Δ.charpoly = (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂) ∧
        (p₁ ^ 2 + p₂ ^ 2 = -Matrix.quarticZeta Δ ∧ p₁ ^ 2 * p₂ ^ 2 = Δ.det) ∧
        ((p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ ≠ p₂ ∧ p₁ ≠ -p₂) ↔
          (Δ.det ≠ 0 ∧ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det)) := by
  obtain ⟨p₁, p₂, hcp, _, _, _⟩ := Matrix.exists_even_charpoly_roots_of_trace_eq_zero h1 h3
  have hpoly : X ^ 4 + C (Matrix.quarticZeta Δ) * X ^ 2 + C Δ.det =
      (X - C p₁) * (X + C p₁) * (X - C p₂) * (X + C p₂) := by
    rw [← charpoly_of_even_traces h1 h3, hcp]
  obtain ⟨hsum, hprod⟩ := even_quartic_vieta_of_factor hpoly
  have hnd := even_quartic_roots_nondeg_of_vieta hsum hprod
  rw [quarticZeta_sq_ne_four_mul_det_iff h1] at hnd
  exact ⟨p₁, p₂, hcp, ⟨hsum, hprod⟩, hnd⟩

/-- Relation between the wavevector eigenvalue equation `det ((ω * p) I - ω Δ) = 0` in
Eqs. (22)-(23) (`k_z = ω p`) and the characteristic roots of `Δ`. -/
theorem eigenvalue_smul_det_eq_zero_iff (ω p : ℂ) (hω : ω ≠ 0) (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    ((ω * p) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ω • Δ).det = 0 ↔ Δ.charpoly.IsRoot p := by
  have hsmul : (ω * p) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - ω • Δ =
      ω • (p • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Δ) := by
    rw [mul_smul, smul_sub]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin, mul_eq_zero]
  have hω4 : ω ^ 4 ≠ 0 := pow_ne_zero 4 hω
  have hsc : p • (1 : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.scalar (Fin 4) p := by
    ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, diagonal_apply]
  simp only [hω4, false_or, IsRoot.def, Matrix.eval_charpoly, hsc]

private lemma normSpace_exp_pi_apply {n : Type*} (v : n → ℂ) (i : n) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hpi : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • v ^ k) := by
    rw [Pi.summable]
    intro j
    simpa only [Pi.smul_apply, Pi.pow_apply] using
      NormedSpace.expSeries_summable' (𝕂 := ℝ) (v j)
  dsimp only
  rw [Pi.tsum_apply hpi]
  simp only [Pi.smul_apply, Pi.pow_apply]

/-- **Diagonalized layer transfer matrix** (Eqs. (25)-(28)): if
`Δ = V diag(p₁, p₂, -p₁, -p₂) V⁻¹`, then
`layerTransfer ω Δ ℓ =`
`V diag(exp(i ω p₁ ℓ), exp(i ω p₂ ℓ), exp(-i ω p₁ ℓ), exp(-i ω p₂ ℓ)) V⁻¹`. -/
theorem layerTransfer_eq_conj_diagonal (ω ℓ p₁ p₂ : ℂ) {Δ V Vinv : Matrix (Fin 4) (Fin 4) ℂ}
    (hV₁ : V * Vinv = 1) (hV₂ : Vinv * V = 1)
    (hdiag : Δ = V * diagonal ![p₁, p₂, -p₁, -p₂] * Vinv) :
    layerTransfer ω Δ ℓ =
      V * diagonal ![Complex.exp (Complex.I * ω * p₁ * ℓ),
        Complex.exp (Complex.I * ω * p₂ * ℓ),
        Complex.exp (-Complex.I * ω * p₁ * ℓ),
        Complex.exp (-Complex.I * ω * p₂ * ℓ)] * Vinv := by
  have hunit : IsUnit V := ⟨⟨V, Vinv, hV₁, hV₂⟩, rfl⟩
  have hinv : V⁻¹ = Vinv := Matrix.inv_eq_right_inv hV₁
  have hsmul : (Complex.I * ω * ℓ) • Δ =
      V * diagonal ((Complex.I * ω * ℓ) • ![p₁, p₂, -p₁, -p₂]) * V⁻¹ := by
    rw [hdiag, hinv, Matrix.diagonal_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [layerTransfer_def, hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
  have hexp :
      NormedSpace.exp ((Complex.I * ω * ℓ) • ![p₁, p₂, -p₁, -p₂]) =
        ![Complex.exp (Complex.I * ω * p₁ * ℓ),
          Complex.exp (Complex.I * ω * p₂ * ℓ),
          Complex.exp (-Complex.I * ω * p₁ * ℓ),
          Complex.exp (-Complex.I * ω * p₂ * ℓ)] := by
    ext i
    rw [normSpace_exp_pi_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp <;> congr 1 <;> ring
  rw [hexp]

/-- Unimodularity of the layer transfer matrix for any traceless differential propagation matrix
`Δ`. -/
theorem det_layerTransfer_of_even (ω : ℂ) {Δ : Matrix (Fin 4) (Fin 4) ℂ} (htr : Δ.trace = 0)
    (ℓ : ℂ) :
    (layerTransfer ω Δ ℓ).det = 1 :=
  det_layerTransfer_eq_one ω htr ℓ

/-- Unimodularity of a diagonalized layer transfer matrix with paired eigenvalues `±p₁, ±p₂`. -/
theorem det_layerTransfer_of_conj_diagonal (ω ℓ p₁ p₂ : ℂ) {Δ V Vinv : Matrix (Fin 4) (Fin 4) ℂ}
    (hV₁ : V * Vinv = 1) (hV₂ : Vinv * V = 1)
    (hdiag : Δ = V * diagonal ![p₁, p₂, -p₁, -p₂] * Vinv) :
    (layerTransfer ω Δ ℓ).det = 1 := by
  rw [layerTransfer_eq_conj_diagonal ω ℓ p₁ p₂ hV₁ hV₂ hdiag]
  have hdetV : V.det * Vinv.det = 1 := by rw [← Matrix.det_mul, hV₁, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    V.det * (Complex.exp (Complex.I * ω * p₁ * ℓ) * Complex.exp (Complex.I * ω * p₂ * ℓ) *
        Complex.exp (-Complex.I * ω * p₁ * ℓ) * Complex.exp (-Complex.I * ω * p₂ * ℓ)) *
        Vinv.det
        = (V.det * Vinv.det) *
            ((Complex.exp (Complex.I * ω * p₁ * ℓ) * Complex.exp (-Complex.I * ω * p₁ * ℓ)) *
              (Complex.exp (Complex.I * ω * p₂ * ℓ) *
                Complex.exp (-Complex.I * ω * p₂ * ℓ))) := by
          ring
    _ = 1 := by
      rw [hdetV, ← Complex.exp_add, ← Complex.exp_add]
      simp

/-! ### 2. Appendix A: 2×2 Block Trace Criteria, Type I/II Symmetry, and Eigenvector Blocks -/

section BlockLemmas

private lemma from2x2Blocks_neg {R : Type*} [CommRing R] (A B C D : Matrix (Fin 2) (Fin 2) R) :
    -from2x2Blocks A B C D = from2x2Blocks (-A) (-B) (-C) (-D) := by
  simpa only [neg_one_smul] using from2x2Blocks_smul (-1 : R) A B C D

private lemma fin_two_sq_eq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
    ring

private lemma fin_two_cube_of_trace_zero {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}
    (htr : A.trace = 0) :
    A ^ 3 = (-A.det) • A := by
  have hsq : A ^ 2 = (-A.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [fin_two_sq_eq, htr, zero_smul, zero_sub, neg_smul]
  rw [pow_succ, hsq, Matrix.smul_mul, one_mul]

private lemma fin_two_trace_cube_of_trace_zero {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (htr : A.trace = 0) :
    (A ^ 3).trace = 0 := by
  rw [fin_two_cube_of_trace_zero htr, trace_smul, smul_eq_mul, htr, mul_zero]

/-- Expansion of `tr(Δ ^ 2)` in terms of `2 × 2` block traces (Eq. (54) LHS). -/
theorem trace_sq_eq_block_traces {R : Type*} [CommRing R] (Δ : Matrix (Fin 4) (Fin 4) R) :
    (Δ ^ 2).trace =
      (block11 Δ ^ 2).trace + (block22 Δ ^ 2).trace + 2 * (block12 Δ * block21 Δ).trace := by
  have hsq : Δ ^ 2 =
      from2x2Blocks (block11 Δ ^ 2 + block12 Δ * block21 Δ)
        (block11 Δ * block12 Δ + block12 Δ * block22 Δ)
        (block21 Δ * block11 Δ + block22 Δ * block21 Δ)
        (block21 Δ * block12 Δ + block22 Δ ^ 2) := by
    conv_lhs => rw [sq, eq_from2x2Blocks Δ]
    rw [from2x2Blocks_mul, sq, sq]
  rw [hsq, from2x2Blocks_trace, trace_add, trace_add,
    Matrix.trace_mul_comm (block21 Δ) (block12 Δ)]
  ring

/-- **Block trace criteria for `tr(Δ) = 0` and `tr(Δ ^ 3) = 0`** (Eqs. (52)-(53)):
if `(block11 Δ).trace = 0` and `(block22 Δ).trace = 0`, then `Δ.trace = 0` and
`(Δ ^ 3).trace = 3 * (block11 Δ * block12 Δ * block21 Δ +`
`block22 Δ * block21 Δ * block12 Δ).trace`. -/
theorem trace_cube_of_block_trace_zero {R : Type*} [CommRing R] {Δ : Matrix (Fin 4) (Fin 4) R}
    (h11 : (block11 Δ).trace = 0) (h22 : (block22 Δ).trace = 0) :
    Δ.trace = 0 ∧
      (Δ ^ 3).trace =
        3 * (block11 Δ * block12 Δ * block21 Δ + block22 Δ * block21 Δ * block12 Δ).trace := by
  refine ⟨?_, ?_⟩
  · rw [trace_eq_trace_block11_add_block22, h11, h22, add_zero]
  · set A := block11 Δ
    set B := block12 Δ
    set C := block21 Δ
    set D := block22 Δ
    have hΔ : Δ = from2x2Blocks A B C D := eq_from2x2Blocks Δ
    have hcube : Δ ^ 3 = Δ ^ 2 * Δ := pow_succ Δ 2
    have h2 : Δ ^ 2 =
        from2x2Blocks (A ^ 2 + B * C) (A * B + B * D) (C * A + D * C) (C * B + D ^ 2) := by
      conv_lhs => rw [sq, hΔ]
      rw [from2x2Blocks_mul, sq, sq]
    rw [hcube, h2]
    conv_lhs =>
      arg 1; arg 2; rw [hΔ]
    rw [from2x2Blocks_mul, from2x2Blocks_trace]
    have ht1 : (A ^ 3).trace = 0 := fin_two_trace_cube_of_trace_zero h11
    have ht2 : (D ^ 3).trace = 0 := fin_two_trace_cube_of_trace_zero h22
    have hc1 : (B * C * A).trace = (A * B * C).trace := by
      rw [Matrix.trace_mul_comm (B * C) A, ← mul_assoc]
    have hc2 : (B * D * C).trace = (D * C * B).trace := by
      rw [mul_assoc B D C, Matrix.trace_mul_comm B (D * C)]
    have hc3 : (C * A * B).trace = (A * B * C).trace := by
      rw [mul_assoc C A B, Matrix.trace_mul_comm C (A * B)]
    have hc4 : (C * B * D).trace = (D * C * B).trace := by
      rw [Matrix.trace_mul_comm (C * B) D, ← mul_assoc]
    simp only [add_mul, mul_add, trace_add, ← pow_succ, ht1, ht2, hc1, hc2, hc3, hc4]
    ring

private lemma from2x2Blocks_eq_reindex_fromBlocks {R : Type*}
    (A B C D : Matrix (Fin 2) (Fin 2) R) :
    from2x2Blocks A B C D =
      (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv := by
  rw [from2x2Blocks_def]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant formula when an off-diagonal `2 × 2` block vanishes and the diagonal blocks are
traceless (Eq. (55)): `Δ.det = (1 / 4) * tr(Δ₁₁^2) * tr(Δ₂₂^2)`. -/
theorem det_of_offDiagBlock_zero {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    (hoff : block12 Δ = 0 ∨ block21 Δ = 0)
    (h11 : (block11 Δ).trace = 0) (h22 : (block22 Δ).trace = 0) :
    Δ.det = (1 / 4 : ℂ) * ((block11 Δ) ^ 2).trace * ((block22 Δ) ^ 2).trace := by
  have hdet_mul : Δ.det = (block11 Δ).det * (block22 Δ).det := by
    conv_lhs => rw [eq_from2x2Blocks Δ, from2x2Blocks_eq_reindex_fromBlocks]
    rw [Matrix.det_reindex_self]
    rcases hoff with h12 | h21
    · rw [h12, Matrix.det_fromBlocks_zero₁₂]
    · rw [h21, Matrix.det_fromBlocks_zero₂₁]
  have hd11 : (block11 Δ).det = -(1 / 2 : ℂ) * ((block11 Δ) ^ 2).trace := by
    have hsq := fin_two_sq_eq (block11 Δ)
    rw [h11, zero_smul, zero_sub] at hsq
    have htr := congrArg Matrix.trace hsq
    simp only [trace_neg, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      Nat.cast_ofNat] at htr
    linear_combination (1 / 2 : ℂ) * htr
  have hd22 : (block22 Δ).det = -(1 / 2 : ℂ) * ((block22 Δ) ^ 2).trace := by
    have hsq := fin_two_sq_eq (block22 Δ)
    rw [h22, zero_smul, zero_sub] at hsq
    have htr := congrArg Matrix.trace hsq
    simp only [trace_neg, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      Nat.cast_ofNat] at htr
    linear_combination (1 / 2 : ℂ) * htr
  rw [hdet_mul, hd11, hd22]
  ring

/-- Non-degeneracy equivalence when an off-diagonal `2 × 2` block vanishes (Eqs. (56)-(57)):
`(tr(Δ^2))^2 ≠ 16 det Δ ↔ tr(Δ₁₁^2) ≠ tr(Δ₂₂^2)`. -/
theorem nondeg_of_offDiagBlock_zero_iff {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    (hoff : block12 Δ = 0 ∨ block21 Δ = 0)
    (h11 : (block11 Δ).trace = 0) (h22 : (block22 Δ).trace = 0) :
    ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det ↔ ((block11 Δ) ^ 2).trace ≠ ((block22 Δ) ^ 2).trace := by
  have htr2 : (Δ ^ 2).trace = ((block11 Δ) ^ 2).trace + ((block22 Δ) ^ 2).trace := by
    rw [trace_sq_eq_block_traces]
    rcases hoff with h12 | h21
    · simp [h12]
    · simp [h21]
  have hdet := det_of_offDiagBlock_zero hoff h11 h22
  have hid : ((Δ ^ 2).trace) ^ 2 - 16 * Δ.det =
      (((block11 Δ) ^ 2).trace - ((block22 Δ) ^ 2).trace) ^ 2 := by
    rw [htr2, hdet]
    ring
  rw [ne_eq, ← sub_eq_zero, hid, sq_eq_zero_iff, sub_eq_zero]

/-- Pauli `σ_z` conjugation negates a `2 × 2` matrix if and only if its diagonal vanishes. -/
theorem pauliZ_conj_neg_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZ ℂ * A * pauliZ ℂ = -A ↔ HasZeroDiag A := by
  rw [hasZeroDiag_iff]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply_zero_zero, pauliZ_apply_zero_one,
      pauliZ_apply_one_zero, pauliZ_apply_one_one, Matrix.neg_apply] at h00 h11
    exact ⟨by linear_combination (1 / 2 : ℂ) * h00, by linear_combination (1 / 2 : ℂ) * h11⟩
  · rintro ⟨h00, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]

/-- Pauli `σ_z` conjugation fixes a `2 × 2` matrix if and only if its off-diagonal entries
vanish. -/
theorem pauliZ_conj_pos_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZ ℂ * A * pauliZ ℂ = A ↔ HasZeroOffDiag A := by
  rw [hasZeroOffDiag_iff]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply_zero_zero, pauliZ_apply_zero_one,
      pauliZ_apply_one_zero, pauliZ_apply_one_one] at h01 h10
    exact ⟨by linear_combination -(1 / 2 : ℂ) * h01, by linear_combination -(1 / 2 : ℂ) * h10⟩
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- Block-involution characterization of `IsLayerType`: `Δ` has symmetry type `t` if and only
if `J_t Δ J_t = -Δ`. -/
theorem isLayerType_iff_blockSymmJ_conj (Δ : Matrix (Fin 4) (Fin 4) ℂ) (t : LayerSymmType) :
    IsLayerType Δ t ↔ blockSymmJ ℂ t * Δ * blockSymmJ ℂ t = -Δ := by
  have hconj : blockSymmJ ℂ t * Δ * blockSymmJ ℂ t =
      from2x2Blocks (pauliZ ℂ * block11 Δ * pauliZ ℂ)
        (t.sign ℂ • (pauliZ ℂ * block12 Δ * pauliZ ℂ))
        (t.sign ℂ • (pauliZ ℂ * block21 Δ * pauliZ ℂ))
        (pauliZ ℂ * block22 Δ * pauliZ ℂ) := by
    conv_lhs =>
      arg 1; arg 2; rw [eq_from2x2Blocks Δ]
    rw [blockSymmJ_def, from2x2Blocks_mul, from2x2Blocks_mul]
    simp only [zero_mul, mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, LayerSymmType.sign_sq, one_smul]
  have hneg : -Δ = from2x2Blocks (-block11 Δ) (-block12 Δ) (-block21 Δ) (-block22 Δ) := by
    conv_lhs => rw [eq_from2x2Blocks Δ, from2x2Blocks_neg]
  rw [hconj, hneg, from2x2Blocks_ext_iff]
  simp only [block11_from2x2Blocks, block12_from2x2Blocks, block21_from2x2Blocks,
    block22_from2x2Blocks]
  cases t
  · rw [isLayerType_typeI_iff, LayerSymmType.sign_typeI, one_smul, one_smul,
      pauliZ_conj_neg_iff, pauliZ_conj_neg_iff, pauliZ_conj_neg_iff, pauliZ_conj_neg_iff]
    tauto
  · rw [isLayerType_typeII_iff, LayerSymmType.sign_typeII, neg_one_smul, neg_one_smul,
      neg_inj, neg_inj, pauliZ_conj_neg_iff, pauliZ_conj_neg_iff, pauliZ_conj_pos_iff,
      pauliZ_conj_pos_iff]
    tauto

/-- Every Type I or Type II matrix `Δ` has `Δ.trace = 0`. -/
theorem IsLayerType.trace_zero {Δ : Matrix (Fin 4) (Fin 4) ℂ} {t : LayerSymmType}
    (h : IsLayerType Δ t) : Δ.trace = 0 := by
  have hc := (isLayerType_iff_blockSymmJ_conj Δ t).mp h
  have hunit : IsUnit (blockSymmJ ℂ t) :=
    ⟨⟨blockSymmJ ℂ t, blockSymmJ ℂ t, blockSymmJ_sq ℂ t, blockSymmJ_sq ℂ t⟩, rfl⟩
  have hinv : (blockSymmJ ℂ t)⁻¹ = blockSymmJ ℂ t := Matrix.inv_eq_right_inv (blockSymmJ_sq ℂ t)
  have htr : Δ.trace = -Δ.trace := by
    calc
      Δ.trace = ((blockSymmJ ℂ t)⁻¹ * Δ * blockSymmJ ℂ t).trace :=
        (Matrix.trace_conj' hunit Δ).symm
      _ = (blockSymmJ ℂ t * Δ * blockSymmJ ℂ t).trace := by rw [hinv]
      _ = (-Δ).trace := by rw [hc]
      _ = -Δ.trace := trace_neg Δ
  linear_combination (1 / 2 : ℂ) * htr

/-- Every Type I or Type II matrix `Δ` has `(Δ ^ 3).trace = 0`. -/
theorem IsLayerType.trace_cube_zero {Δ : Matrix (Fin 4) (Fin 4) ℂ} {t : LayerSymmType}
    (h : IsLayerType Δ t) : (Δ ^ 3).trace = 0 := by
  set J := blockSymmJ ℂ t
  have hc : J * Δ * J = -Δ := (isLayerType_iff_blockSymmJ_conj Δ t).mp h
  have hJsq : J * J = 1 := blockSymmJ_sq ℂ t
  have hunit : IsUnit J := ⟨⟨J, J, hJsq, hJsq⟩, rfl⟩
  have hinv : J⁻¹ = J := Matrix.inv_eq_right_inv hJsq
  have hcube : J * Δ ^ 3 * J = -(Δ ^ 3) := by
    calc
      J * Δ ^ 3 * J = J * (Δ * Δ * Δ) * J := by rw [pow_succ, sq, mul_assoc]
      _ = (J * Δ * J) * (J * Δ * J) * (J * Δ * J) := by
        simp only [mul_assoc]
        calc
          J * (Δ * (Δ * (Δ * J))) = J * (Δ * (1 * (Δ * (1 * (Δ * J))))) := by
            simp only [one_mul]
          _ = J * (Δ * ((J * J) * (Δ * ((J * J) * (Δ * J))))) := by rw [hJsq]
          _ = J * (Δ * (J * (J * (Δ * (J * (J * (Δ * J))))))) := by simp only [mul_assoc]
      _ = (-Δ) * (-Δ) * (-Δ) := by rw [hc]
      _ = -(Δ ^ 3) := by
        simp only [neg_mul, mul_neg, neg_neg]
        rw [← sq, ← pow_succ]
  have htr : (Δ ^ 3).trace = -(Δ ^ 3).trace := by
    calc
      (Δ ^ 3).trace = (J⁻¹ * Δ ^ 3 * J).trace := (Matrix.trace_conj' hunit (Δ ^ 3)).symm
      _ = (J * Δ ^ 3 * J).trace := by rw [hinv]
      _ = (-(Δ ^ 3)).trace := by rw [hcube]
      _ = -(Δ ^ 3).trace := trace_neg (Δ ^ 3)
  linear_combination (1 / 2 : ℂ) * htr

/-- If both off-diagonal blocks vanish and both diagonal blocks have zero diagonal, `Δ` has any
symmetry type `t` (Appendix A remark on decoupled layers). -/
theorem isLayerType_of_offDiag_zero {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    (h11 : HasZeroDiag (block11 Δ)) (h22 : HasZeroDiag (block22 Δ))
    (h12 : block12 Δ = 0) (h21 : block21 Δ = 0) (t : LayerSymmType) :
    IsLayerType Δ t := by
  cases t
  · rw [isLayerType_typeI_iff]
    refine ⟨h11, h22, ?_, ?_⟩ <;> simp [hasZeroDiag_iff, h12, h21]
  · rw [isLayerType_typeII_iff]
    refine ⟨h11, h22, ?_, ?_⟩ <;> simp [hasZeroOffDiag_iff, h12, h21]

/-- **Erratum counterexample for Appendix A** (`periodic-optic-rev2.tex:1041-1049`):
there exists a non-degenerate `4 × 4` matrix `Δ` with all four `2 × 2` blocks nonzero,
zero-diagonal blocks `Δ₁₁, Δ₂₂`, diagonal products `Δ₁₂ Δ₂₁` and `Δ₂₁ Δ₁₂`, and
`tr(Δ^3) = 0`, which is neither Type I nor Type II. -/
theorem erratum_appendixA_diag_product_converse_counterexample :
    ∃ Δ : Matrix (Fin 4) (Fin 4) ℂ,
      block11 Δ ≠ 0 ∧ block22 Δ ≠ 0 ∧ block12 Δ ≠ 0 ∧ block21 Δ ≠ 0 ∧
        HasZeroDiag (block11 Δ) ∧ HasZeroDiag (block22 Δ) ∧
        HasZeroOffDiag (block12 Δ * block21 Δ) ∧ HasZeroOffDiag (block21 Δ * block12 Δ) ∧
        (Δ ^ 3).trace = 0 ∧ Δ.det ≠ 0 ∧ ((Δ ^ 2).trace) ^ 2 ≠ 16 * Δ.det ∧
        ¬ IsLayerType Δ .typeI ∧ ¬ IsLayerType Δ .typeII := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, -1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 1, 0]
  let Δ : Matrix (Fin 4) (Fin 4) ℂ := from2x2Blocks A B C D
  have hb11 : block11 Δ = A := block11_from2x2Blocks A B C D
  have hb12 : block12 Δ = B := block12_from2x2Blocks A B C D
  have hb21 : block21 Δ = C := block21_from2x2Blocks A B C D
  have hb22 : block22 Δ = D := block22_from2x2Blocks A B C D
  have h11 : HasZeroDiag (block11 Δ) := by rw [hb11, hasZeroDiag_iff]; simp [A]
  have h22 : HasZeroDiag (block22 Δ) := by rw [hb22, hasZeroDiag_iff]; simp [D]
  have hBC : B * C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCB : C * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hoff1 : HasZeroOffDiag (block12 Δ * block21 Δ) := by
    rw [hb12, hb21, hBC, hasZeroOffDiag_iff]; simp
  have hoff2 : HasZeroOffDiag (block21 Δ * block12 Δ) := by
    rw [hb12, hb21, hCB, hasZeroOffDiag_iff]; simp
  have htr11 : (block11 Δ).trace = 0 := by rw [hb11, Matrix.trace_fin_two]; simp [A]
  have htr22 : (block22 Δ).trace = 0 := by rw [hb22, Matrix.trace_fin_two]; simp [D]
  have htr3 : (Δ ^ 3).trace = 0 := by
    have hAtr : A.trace = 0 := by rw [← hb11]; exact htr11
    have hDtr : D.trace = 0 := by rw [← hb22]; exact htr22
    rw [(trace_cube_of_block_trace_zero htr11 htr22).2, hb11, hb12, hb21, hb22,
      mul_assoc A B C, mul_assoc D C B, hBC, hCB, mul_one, mul_one, trace_add, hAtr, hDtr]
    norm_num
  have htr2 : (Δ ^ 2).trace = 10 := by
    rw [trace_sq_eq_block_traces, hb11, hb12, hb21, hb22, hBC, trace_one, Fintype.card_fin]
    have hA2 : (A ^ 2).trace = 2 := by
      simp [A, sq, Matrix.trace_fin_two]; norm_num
    have hD2 : (D ^ 2).trace = 4 := by
      simp [D, sq, Matrix.trace_fin_two]; norm_num
    rw [hA2, hD2]
    norm_num
  have hdet : Δ.det = 2 := by
    have hΔdef : Δ = Matrix.of ![
        ![(0 : ℂ), 1, 1, 1],
        ![1, 0, 1, 0],
        ![0, 1, 0, 2],
        ![1, -1, 1, 0]] := by
      rw [show Δ = from2x2Blocks A B C D from rfl, from2x2Blocks_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, D]
    rw [hΔdef, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
  have hnotI : ¬ IsLayerType Δ .typeI := by
    rw [isLayerType_typeI_iff, hb12]
    rintro ⟨_, _, hB, _⟩
    rw [hasZeroDiag_iff] at hB
    norm_num [B] at hB
  have hnotII : ¬ IsLayerType Δ .typeII := by
    rw [isLayerType_typeII_iff, hb12]
    rintro ⟨_, _, hB, _⟩
    rw [hasZeroOffDiag_iff] at hB
    norm_num [B] at hB
  have hnz11 : block11 Δ ≠ 0 := by
    rw [hb11]; intro h; have h01 := congrFun (congrFun h 0) 1; norm_num [A] at h01
  have hnz22 : block22 Δ ≠ 0 := by
    rw [hb22]; intro h; have h01 := congrFun (congrFun h 0) 1; norm_num [D] at h01
  have hnz12 : block12 Δ ≠ 0 := by
    rw [hb12]; intro h; have h00 := congrFun (congrFun h 0) 0; norm_num [B] at h00
  have hnz21 : block21 Δ ≠ 0 := by
    rw [hb21]; intro h; have h01 := congrFun (congrFun h 0) 1; norm_num [C] at h01
  refine ⟨Δ, hnz11, hnz22, hnz12, hnz21, h11, h22, hoff1, hoff2, htr3, ?_, ?_, hnotI, hnotII⟩
  · rw [hdet]; norm_num
  · rw [htr2, hdet]; norm_num

/-- **Block eigenvector equations** (Eqs. (61)-(64)): `Δ * V = V * diag(υ, -υ)` holds if and
only if the four `2 × 2` block equations hold. -/
theorem eigenBlock_eqs_of_diag (Δ V : Matrix (Fin 4) (Fin 4) ℂ) (υ : Matrix (Fin 2) (Fin 2) ℂ) :
    Δ * V = V * from2x2Blocks υ 0 0 (-υ) ↔
      block11 Δ * block11 V + block12 Δ * block21 V = block11 V * υ ∧
        block21 Δ * block11 V + block22 Δ * block21 V = block21 V * υ ∧
        block11 Δ * block12 V + block12 Δ * block22 V = -(block12 V * υ) ∧
        block21 Δ * block12 V + block22 Δ * block22 V = -(block22 V * υ) := by
  conv_lhs =>
    arg 1; rw [eq_from2x2Blocks Δ, eq_from2x2Blocks V, from2x2Blocks_mul]
  conv_lhs =>
    arg 2; arg 1; rw [eq_from2x2Blocks V]
  rw [from2x2Blocks_mul, from2x2Blocks_ext_iff]
  simp only [block11_from2x2Blocks, block12_from2x2Blocks, block21_from2x2Blocks,
    block22_from2x2Blocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg]
  tauto

/-- **Eigenvector matrix construction for Type I / Type II layers**
(Eqs. (69)-(70), (74), (78)): given the left column-block solution `(V₁₁, V₂₁)` for `υ`, setting
`V₁₂ = a σ_z V₁₁` and `V₂₂ = (a ι) σ_z V₂₁` yields a full solution of `Δ V = V diag(υ, -υ)`. -/
theorem eigenvectorBlock_eq {Δ : Matrix (Fin 4) (Fin 4) ℂ} {t : LayerSymmType}
    (ht : IsLayerType Δ t) {V₁₁ V₂₁ υ : Matrix (Fin 2) (Fin 2) ℂ} (a : ℂ)
    (h1 : block11 Δ * V₁₁ + block12 Δ * V₂₁ = V₁₁ * υ)
    (h2 : block21 Δ * V₁₁ + block22 Δ * V₂₁ = V₂₁ * υ) :
    let V := from2x2Blocks V₁₁ (a • (pauliZ ℂ * V₁₁)) V₂₁
      ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))
    Δ * V = V * from2x2Blocks υ 0 0 (-υ) := by
  dsimp only
  rw [eigenBlock_eqs_of_diag]
  simp only [block11_from2x2Blocks, block12_from2x2Blocks, block21_from2x2Blocks,
    block22_from2x2Blocks]
  have hc : blockSymmJ ℂ t * Δ * blockSymmJ ℂ t = -Δ :=
    (isLayerType_iff_blockSymmJ_conj Δ t).mp ht
  have hΔJ : Δ * blockSymmJ ℂ t = -(blockSymmJ ℂ t * Δ) := by
    calc
      Δ * blockSymmJ ℂ t = 1 * (Δ * blockSymmJ ℂ t) := (one_mul _).symm
      _ = (blockSymmJ ℂ t * blockSymmJ ℂ t) * (Δ * blockSymmJ ℂ t) := by rw [blockSymmJ_sq]
      _ = blockSymmJ ℂ t * (blockSymmJ ℂ t * Δ * blockSymmJ ℂ t) := by simp only [mul_assoc]
      _ = -(blockSymmJ ℂ t * Δ) := by rw [hc, Matrix.mul_neg]
  have hΔ := eq_from2x2Blocks Δ
  have hΔJ_blk := hΔJ
  conv_lhs at hΔJ_blk => arg 1; rw [hΔ]
  conv_rhs at hΔJ_blk => arg 1; arg 2; rw [hΔ]
  rw [blockSymmJ_def, from2x2Blocks_mul, from2x2Blocks_mul, from2x2Blocks_neg,
    from2x2Blocks_ext_iff] at hΔJ_blk
  simp only [block11_from2x2Blocks, block12_from2x2Blocks, block21_from2x2Blocks,
    block22_from2x2Blocks, Matrix.mul_zero, zero_mul, add_zero, zero_add] at hΔJ_blk
  rcases hΔJ_blk with ⟨h11, h12, h21, h22⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · calc
      block11 Δ * (a • (pauliZ ℂ * V₁₁)) +
          block12 Δ * ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))
          = a • ((block11 Δ * pauliZ ℂ) * V₁₁ +
              (block12 Δ * (t.sign ℂ • pauliZ ℂ)) * V₂₁) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, ← mul_assoc]
      _ = a • (-(pauliZ ℂ * block11 Δ) * V₁₁ + -(pauliZ ℂ * block12 Δ) * V₂₁) := by
        rw [h11, h12]
      _ = -(a • (pauliZ ℂ * (block11 Δ * V₁₁ + block12 Δ * V₂₁))) := by
        simp only [Matrix.neg_mul, Matrix.mul_add, mul_assoc, ← neg_add, smul_neg]
      _ = -(a • (pauliZ ℂ * V₁₁) * υ) := by
        rw [h1, Matrix.smul_mul, mul_assoc]
  · calc
      block21 Δ * (a • (pauliZ ℂ * V₁₁)) +
          block22 Δ * ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))
          = a • ((block21 Δ * pauliZ ℂ) * V₁₁ +
              (block22 Δ * (t.sign ℂ • pauliZ ℂ)) * V₂₁) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, ← mul_assoc]
      _ = a • (-((t.sign ℂ • pauliZ ℂ) * block21 Δ) * V₁₁ +
            -((t.sign ℂ • pauliZ ℂ) * block22 Δ) * V₂₁) := by
          rw [h21, h22]
      _ = -((a * t.sign ℂ) • (pauliZ ℂ * (block21 Δ * V₁₁ + block22 Δ * V₂₁))) := by
        simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.smul_mul, mul_assoc, ← neg_add,
          smul_neg]
        rw [← smul_add, smul_smul]
      _ = -((a * t.sign ℂ) • (pauliZ ℂ * V₂₁) * υ) := by
        rw [h2, Matrix.smul_mul, mul_assoc]

/-- **Inverse eigenvector block relations** (Eqs. (76)-(77), (79)): if `V` has the Type I /
Type II eigenvector block form with `a ≠ 0` and `U * V = 1`, then
`U₂₁ = a⁻¹ U₁₁ σ_z` and `U₂₂ = a⁻¹ ι U₁₂ σ_z`. -/
theorem invEigenvectorBlock_eq {V₁₁ V₂₁ : Matrix (Fin 2) (Fin 2) ℂ} {a : ℂ}
    (t : LayerSymmType) (ha : a ≠ 0) {U : Matrix (Fin 4) (Fin 4) ℂ}
    (hUV : U * from2x2Blocks V₁₁ (a • (pauliZ ℂ * V₁₁)) V₂₁
      ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁)) = 1) :
    block21 U = a⁻¹ • (block11 U * pauliZ ℂ) ∧
      block22 U = (a⁻¹ * t.sign ℂ) • (block12 U * pauliZ ℂ) := by
  set V := from2x2Blocks V₁₁ (a • (pauliZ ℂ * V₁₁)) V₂₁
    ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))
  have h11 : block11 U * V₁₁ + block12 U * V₂₁ = 1 := by
    have h := congrArg block11 hUV
    conv_lhs at h =>
      arg 1; rw [eq_from2x2Blocks U]
    simpa [V, from2x2Blocks_mul, from2x2Blocks_one] using h
  have h12 : block11 U * (a • (pauliZ ℂ * V₁₁)) +
      block12 U * ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁)) = 0 := by
    have h := congrArg block12 hUV
    conv_lhs at h =>
      arg 1; rw [eq_from2x2Blocks U]
    simpa [V, from2x2Blocks_mul, from2x2Blocks_one] using h
  have h12' : block11 U * pauliZ ℂ * V₁₁ + (t.sign ℂ • (block12 U * pauliZ ℂ)) * V₂₁ = 0 := by
    calc
      block11 U * pauliZ ℂ * V₁₁ + (t.sign ℂ • (block12 U * pauliZ ℂ)) * V₂₁
          = a⁻¹ • (block11 U * (a • (pauliZ ℂ * V₁₁)) +
              block12 U * ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))) := by
            simp only [smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_assoc,
              inv_mul_cancel₀ ha, one_mul, one_smul]
      _ = 0 := by rw [h12, smul_zero]
  let Uhat : Matrix (Fin 4) (Fin 4) ℂ :=
    from2x2Blocks (block11 U) (block12 U)
      (a⁻¹ • (block11 U * pauliZ ℂ)) ((a⁻¹ * t.sign ℂ) • (block12 U * pauliZ ℂ))
  have hUhatV : Uhat * V = 1 := by
    dsimp [Uhat, V]
    rw [from2x2Blocks_mul, from2x2Blocks_one, from2x2Blocks_ext_iff]
    simp only [block11_from2x2Blocks, block12_from2x2Blocks, block21_from2x2Blocks,
      block22_from2x2Blocks]
    refine ⟨h11, h12, ?_, ?_⟩
    · calc
        a⁻¹ • (block11 U * pauliZ ℂ) * V₁₁ +
            (a⁻¹ * t.sign ℂ) • (block12 U * pauliZ ℂ) * V₂₁
            = a⁻¹ • (block11 U * pauliZ ℂ * V₁₁ +
                (t.sign ℂ • (block12 U * pauliZ ℂ)) * V₂₁) := by
              simp only [Matrix.smul_mul, smul_add, smul_smul]
        _ = 0 := by rw [h12', smul_zero]
    · have hprod (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
          X * pauliZ ℂ * (pauliZ ℂ * Y) = X * Y := by
        rw [mul_assoc, ← mul_assoc (pauliZ ℂ) (pauliZ ℂ) Y, pauliZ_sq, one_mul]
      calc
        a⁻¹ • (block11 U * pauliZ ℂ) * (a • (pauliZ ℂ * V₁₁)) +
            (a⁻¹ * t.sign ℂ) • (block12 U * pauliZ ℂ) * ((a * t.sign ℂ) • (pauliZ ℂ * V₂₁))
            = (a⁻¹ * a) • (block11 U * V₁₁) +
                ((a⁻¹ * t.sign ℂ) * (a * t.sign ℂ)) • (block12 U * V₂₁) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]
              rw [mul_comm a a⁻¹, show a * t.sign ℂ * (a⁻¹ * t.sign ℂ) =
                a⁻¹ * t.sign ℂ * (a * t.sign ℂ) by ring]
        _ = block11 U * V₁₁ + block12 U * V₂₁ := by
          have hs1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
          have hs2 : (a⁻¹ * t.sign ℂ) * (a * t.sign ℂ) = 1 := by
            calc
              (a⁻¹ * t.sign ℂ) * (a * t.sign ℂ)
                  = (a⁻¹ * a) * (t.sign ℂ * t.sign ℂ) := by ring
              _ = 1 := by rw [hs1, LayerSymmType.sign_sq, mul_one]
          rw [hs1, hs2, one_smul, one_smul]
        _ = 1 := h11
  have hUeq : U = Uhat := by
    calc
      U = U * 1 := (Matrix.mul_one U).symm
      _ = U * (V * Uhat) := by
        have hVUhat : V * Uhat = 1 :=
          (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hUhatV
        rw [hVUhat]
      _ = (U * V) * Uhat := (mul_assoc U V Uhat).symm
      _ = Uhat := by rw [hUV, one_mul]
  refine ⟨?_, ?_⟩
  · have h := congrArg block21 hUeq
    simpa [Uhat] using h
  · have h := congrArg block22 hUeq
    simpa [Uhat] using h

end BlockLemmas

/-! ### 3. Appendix B: Layer Interchange Matrix `W = V₁⁻¹ V₂`, Trace Expansion, and `η = τ` -/

/-- Auxiliary `2 × 2` block `Ω = U₁₁ V₁₁'` appearing in `W = V₁⁻¹ V₂` (Eq. (81)). -/
def omegaBlock (U₁₁ V₁₁ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U₁₁ * V₁₁

/-- Definitional formula for `omegaBlock`. -/
theorem omegaBlock_def (U₁₁ V₁₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    omegaBlock U₁₁ V₁₁ = U₁₁ * V₁₁ := by rfl

/-- Auxiliary `2 × 2` block `Λ = U₁₂ V₂₁'` appearing in `W = V₁⁻¹ V₂` (Eq. (81)). -/
def lambdaBlock (U₁₂ V₂₁ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U₁₂ * V₂₁

/-- Definitional formula for `lambdaBlock`. -/
theorem lambdaBlock_def (U₁₂ V₂₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    lambdaBlock U₁₂ V₂₁ = U₁₂ * V₂₁ := by rfl

/-- Auxiliary `2 × 2` block `Γ = U₁₁ σ_z V₁₁'` appearing in `W = V₁⁻¹ V₂` (Eq. (81)). -/
def gammaBlock (U₁₁ V₁₁ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U₁₁ * pauliZ ℂ * V₁₁

/-- Definitional formula for `gammaBlock`. -/
theorem gammaBlock_def (U₁₁ V₁₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    gammaBlock U₁₁ V₁₁ = U₁₁ * pauliZ ℂ * V₁₁ := by rfl

/-- Auxiliary `2 × 2` block `Σ = U₁₂ σ_z V₂₁'` appearing in `W = V₁⁻¹ V₂` (Eq. (81)). -/
def sigmaBlock (U₁₂ V₂₁ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U₁₂ * pauliZ ℂ * V₂₁

/-- Definitional formula for `sigmaBlock`. -/
theorem sigmaBlock_def (U₁₂ V₂₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaBlock U₁₂ V₂₁ = U₁₂ * pauliZ ℂ * V₂₁ := by rfl

/-- Layer interchange matrix `W = U₁ V₂` (`V₁⁻¹ V₂`) between two unit-cell layers (Eq. (80)). -/
def layerInterchangeW (U₁ V₂ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  U₁ * V₂

/-- Definitional formula for `layerInterchangeW`. -/
theorem layerInterchangeW_def (U₁ V₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    layerInterchangeW U₁ V₂ = U₁ * V₂ := by rfl

/-- **Block decomposition of `W = V₁⁻¹ V₂`** (Eq. (80), `a = 1`): for Type `t₁, t₂` eigenvector
matrices `V₁, V₂` with `U₁ * V₁ = 1`, `W` equals
`[[Ω + Λ, Γ + ι₂ Σ], [Γ + ι₁ Σ, Ω + ι₁ ι₂ Λ]]`. -/
theorem layerInterchangeW_eq_from2x2Blocks
    {V₁₁₁ V₂₁₁ V₁₁₂ V₂₁₂ : Matrix (Fin 2) (Fin 2) ℂ} (t₁ t₂ : LayerSymmType)
    {U₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hU₁ : U₁ * from2x2Blocks V₁₁₁ (pauliZ ℂ * V₁₁₁) V₂₁₁
      (t₁.sign ℂ • (pauliZ ℂ * V₂₁₁)) = 1) :
    layerInterchangeW U₁ (from2x2Blocks V₁₁₂ (pauliZ ℂ * V₁₁₂) V₂₁₂
        (t₂.sign ℂ • (pauliZ ℂ * V₂₁₂))) =
      from2x2Blocks
        (omegaBlock (block11 U₁) V₁₁₂ + lambdaBlock (block12 U₁) V₂₁₂)
        (gammaBlock (block11 U₁) V₁₁₂ + t₂.sign ℂ • sigmaBlock (block12 U₁) V₂₁₂)
        (gammaBlock (block11 U₁) V₁₁₂ + t₁.sign ℂ • sigmaBlock (block12 U₁) V₂₁₂)
        (omegaBlock (block11 U₁) V₁₁₂ +
          (t₁.sign ℂ * t₂.sign ℂ) • lambdaBlock (block12 U₁) V₂₁₂) := by
  have hU₁' : U₁ * from2x2Blocks V₁₁₁ ((1 : ℂ) • (pauliZ ℂ * V₁₁₁)) V₂₁₁
      (((1 : ℂ) * t₁.sign ℂ) • (pauliZ ℂ * V₂₁₁)) = 1 := by
    simpa only [one_mul, one_smul] using hU₁
  obtain ⟨hb21, hb22⟩ := invEigenvectorBlock_eq t₁ one_ne_zero hU₁'
  simp only [inv_one, one_mul, one_smul] at hb21 hb22
  rw [layerInterchangeW_def]
  conv_lhs =>
    arg 1; rw [eq_from2x2Blocks U₁, hb21, hb22]
  rw [from2x2Blocks_mul, omegaBlock_def, lambdaBlock_def, gammaBlock_def, sigmaBlock_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [mul_comm (t₂.sign ℂ) (t₁.sign ℂ)]
  have hz (A B : Matrix (Fin 2) (Fin 2) ℂ) : A * pauliZ ℂ * (pauliZ ℂ * B) = A * B := by
    rw [mul_assoc, ← mul_assoc (pauliZ ℂ) (pauliZ ℂ) B, pauliZ_sq, one_mul]
  have h12a (A B : Matrix (Fin 2) (Fin 2) ℂ) : A * (pauliZ ℂ * B) = A * pauliZ ℂ * B :=
    (mul_assoc A (pauliZ ℂ) B).symm
  rw [h12a, h12a, hz, hz]

/-- **Symmetric block decomposition of `W' = V₂⁻¹ V₁`** (Eqs. (82)-(83), `a = 1`). -/
theorem layerInterchangeW_inv_eq_from2x2Blocks
    {V₁₁₁ V₂₁₁ V₁₁₂ V₂₁₂ : Matrix (Fin 2) (Fin 2) ℂ} (t₁ t₂ : LayerSymmType)
    {U₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hU₂ : U₂ * from2x2Blocks V₁₁₂ (pauliZ ℂ * V₁₁₂) V₂₁₂
      (t₂.sign ℂ • (pauliZ ℂ * V₂₁₂)) = 1) :
    layerInterchangeW U₂ (from2x2Blocks V₁₁₁ (pauliZ ℂ * V₁₁₁) V₂₁₁
        (t₁.sign ℂ • (pauliZ ℂ * V₂₁₁))) =
      from2x2Blocks
        (omegaBlock (block11 U₂) V₁₁₁ + lambdaBlock (block12 U₂) V₂₁₁)
        (gammaBlock (block11 U₂) V₁₁₁ + t₁.sign ℂ • sigmaBlock (block12 U₂) V₂₁₁)
        (gammaBlock (block11 U₂) V₁₁₁ + t₂.sign ℂ • sigmaBlock (block12 U₂) V₂₁₁)
        (omegaBlock (block11 U₂) V₁₁₁ +
          (t₁.sign ℂ * t₂.sign ℂ) • lambdaBlock (block12 U₂) V₂₁₁) := by
  simpa only [mul_comm (t₂.sign ℂ) (t₁.sign ℂ)] using
    layerInterchangeW_eq_from2x2Blocks t₂ t₁ hU₂

/-- **Four-term `2 × 2` block trace expansion for `Tr(T_c)`** (Eq. (86)). -/
theorem trace_block_interchange_eq
    (Ω Λ Γ S Ω' Λ' Γ' S' K₁ K₂ K₁inv K₂inv : Matrix (Fin 2) (Fin 2) ℂ) (ι₁ ι₂ : ℂ) :
    (from2x2Blocks (Ω + Λ) (Γ + ι₂ • S) (Γ + ι₁ • S) (Ω + (ι₁ * ι₂) • Λ) *
        from2x2Blocks K₂ 0 0 K₂inv *
        from2x2Blocks (Ω' + Λ') (Γ' + ι₁ • S') (Γ' + ι₂ • S') (Ω' + (ι₁ * ι₂) • Λ') *
        from2x2Blocks K₁ 0 0 K₁inv).trace =
      ((Ω + Λ) * K₂ * (Ω' + Λ') * K₁ +
        (Γ + ι₂ • S) * K₂inv * (Γ' + ι₂ • S') * K₁ +
        (Ω + (ι₁ * ι₂) • Λ) * K₂inv * (Ω' + (ι₁ * ι₂) • Λ') * K₁inv +
        (Γ + ι₁ • S) * K₂ * (Γ' + ι₁ • S') * K₁inv).trace := by
  simp only [from2x2Blocks_mul, mul_zero, add_zero, zero_add, add_mul, from2x2Blocks_trace,
    trace_add]
  ring

/-- **Four-term `2 × 2` block trace expansion for `Tr(T_c⁻¹)`** (Eq. (88)). -/
theorem trace_block_interchange_inv_eq
    (Ω Λ Γ S Ω' Λ' Γ' S' K₁ K₂ K₁inv K₂inv : Matrix (Fin 2) (Fin 2) ℂ) (ι₁ ι₂ : ℂ) :
    (from2x2Blocks (Ω + Λ) (Γ + ι₂ • S) (Γ + ι₁ • S) (Ω + (ι₁ * ι₂) • Λ) *
        from2x2Blocks K₂inv 0 0 K₂ *
        from2x2Blocks (Ω' + Λ') (Γ' + ι₁ • S') (Γ' + ι₂ • S') (Ω' + (ι₁ * ι₂) • Λ') *
        from2x2Blocks K₁inv 0 0 K₁).trace =
      ((Ω + Λ) * K₂inv * (Ω' + Λ') * K₁inv +
        (Γ + ι₂ • S) * K₂ * (Γ' + ι₂ • S') * K₁inv +
        (Ω + (ι₁ * ι₂) • Λ) * K₂ * (Ω' + (ι₁ * ι₂) • Λ') * K₁ +
        (Γ + ι₁ • S) * K₂inv * (Γ' + ι₁ • S') * K₁).trace :=
  trace_block_interchange_eq Ω Λ Γ S Ω' Λ' Γ' S' K₁inv K₂inv K₁ K₂ ι₁ ι₂

/-- When the two layers share the same symmetry type (`t₁ = t₂`), the four-term trace formulas
Eqs. (86) and (88) are identically equal term-by-term. -/
theorem trace_block_interchange_eq_inv_of_same_type
    (Ω Λ Γ S Ω' Λ' Γ' S' K₁ K₂ K₁inv K₂inv : Matrix (Fin 2) (Fin 2) ℂ)
    (t : LayerSymmType) :
    (from2x2Blocks (Ω + Λ) (Γ + t.sign ℂ • S) (Γ + t.sign ℂ • S)
          (Ω + (t.sign ℂ * t.sign ℂ) • Λ) *
        from2x2Blocks K₂ 0 0 K₂inv *
        from2x2Blocks (Ω' + Λ') (Γ' + t.sign ℂ • S') (Γ' + t.sign ℂ • S')
          (Ω' + (t.sign ℂ * t.sign ℂ) • Λ') *
        from2x2Blocks K₁ 0 0 K₁inv).trace =
      (from2x2Blocks (Ω + Λ) (Γ + t.sign ℂ • S) (Γ + t.sign ℂ • S)
            (Ω + (t.sign ℂ * t.sign ℂ) • Λ) *
          from2x2Blocks K₂inv 0 0 K₂ *
          from2x2Blocks (Ω' + Λ') (Γ' + t.sign ℂ • S') (Γ' + t.sign ℂ • S')
            (Ω' + (t.sign ℂ * t.sign ℂ) • Λ') *
          from2x2Blocks K₁inv 0 0 K₁).trace := by
  rw [trace_block_interchange_eq, trace_block_interchange_inv_eq]
  simp only [LayerSymmType.sign_sq, one_smul]
  congr 1
  abel

/-- Cyclic trace identification `Tr(T_c) = Tr(W Λ₂ W' Λ₁)` and
`Tr(T_c⁻¹) = Tr(W Λ₂⁻¹ W' Λ₁⁻¹)` (Eqs. (84), (87)). -/
theorem trace_unitCellTransfer_eq_block_interchange
    (ω ℓ₁ ℓ₂ : ℂ) (Δ₁ Δ₂ V₁ U₁ V₂ U₂ Λ₁ Λ₂ Λ₁inv Λ₂inv : Matrix (Fin 4) (Fin 4) ℂ)
    (hT₁ : layerTransfer ω Δ₁ ℓ₁ = V₁ * Λ₁ * U₁)
    (hT₂ : layerTransfer ω Δ₂ ℓ₂ = V₂ * Λ₂ * U₂)
    (hT₁inv : (layerTransfer ω Δ₁ ℓ₁)⁻¹ = V₁ * Λ₁inv * U₁)
    (hT₂inv : (layerTransfer ω Δ₂ ℓ₂)⁻¹ = V₂ * Λ₂inv * U₂) :
    (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).trace =
        (layerInterchangeW U₁ V₂ * Λ₂ * layerInterchangeW U₂ V₁ * Λ₁).trace ∧
      (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)⁻¹.trace =
        (layerInterchangeW U₁ V₂ * Λ₂inv * layerInterchangeW U₂ V₁ * Λ₁inv).trace := by
  refine ⟨?_, ?_⟩
  · rw [unitCellTransfer_def, hT₂, hT₁, layerInterchangeW_def]
    calc
      (V₂ * Λ₂ * U₂ * (V₁ * Λ₁ * U₁)).trace
          = (U₁ * (V₂ * Λ₂ * U₂ * (V₁ * Λ₁))).trace := by
            rw [← mul_assoc (V₂ * Λ₂ * U₂) (V₁ * Λ₁) U₁, Matrix.trace_mul_comm]
      _ = (U₁ * V₂ * Λ₂ * (U₂ * V₁) * Λ₁).trace := by
        simp only [mul_assoc]
  · rw [unitCellTransfer_def, Matrix.mul_inv_rev, hT₁inv, hT₂inv, layerInterchangeW_def]
    calc
      (V₁ * Λ₁inv * U₁ * (V₂ * Λ₂inv * U₂)).trace
          = (V₁ * (Λ₁inv * (U₁ * V₂ * Λ₂inv * U₂))).trace := by
            simp only [mul_assoc]
      _ = (Λ₁inv * (U₁ * V₂ * Λ₂inv * U₂) * V₁).trace := by rw [Matrix.trace_mul_comm]
      _ = (U₁ * V₂ * Λ₂inv * (U₂ * V₁) * Λ₁inv).trace := by
        rw [mul_assoc Λ₁inv (U₁ * V₂ * Λ₂inv * U₂) V₁, Matrix.trace_mul_comm]
        simp only [mul_assoc]

/-- **Layer transfer conjugation identity** for any Type I or Type II layer:
`J_t T(ℓ) J_t = T(ℓ)⁻¹`, unconditionally without diagonalizability or non-degeneracy. -/
theorem blockSymmJ_conj_layerTransfer (ω ℓ : ℂ) {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    {t : LayerSymmType} (hΔ : IsLayerType Δ t) :
    blockSymmJ ℂ t * layerTransfer ω Δ ℓ * blockSymmJ ℂ t = (layerTransfer ω Δ ℓ)⁻¹ := by
  have hc : blockSymmJ ℂ t * Δ * blockSymmJ ℂ t = -Δ :=
    (isLayerType_iff_blockSymmJ_conj Δ t).mp hΔ
  have hunit : IsUnit (blockSymmJ ℂ t) :=
    ⟨⟨blockSymmJ ℂ t, blockSymmJ ℂ t, blockSymmJ_sq ℂ t, blockSymmJ_sq ℂ t⟩, rfl⟩
  have hinv : (blockSymmJ ℂ t)⁻¹ = blockSymmJ ℂ t := Matrix.inv_eq_right_inv (blockSymmJ_sq ℂ t)
  have hsmul : blockSymmJ ℂ t * ((Complex.I * ω * ℓ) • Δ) * (blockSymmJ ℂ t)⁻¹ =
      -((Complex.I * ω * ℓ) • Δ) := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, hc, smul_neg]
  rw [layerTransfer_def]
  conv_lhs => arg 2; rw [← hinv]
  rw [← Matrix.exp_conj (blockSymmJ ℂ t) _ hunit, hsmul, Matrix.exp_neg]

/-- **Unit-cell transfer conjugation identity** when both layers share symmetry type `t`:
`J_t T_c J_t = T₂(ℓ₂)⁻¹ T₁(ℓ₁)⁻¹`. -/
theorem blockSymmJ_conj_unitCellTransfer (ω ℓ₁ ℓ₂ : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {t : LayerSymmType} (h₁ : IsLayerType Δ₁ t) (h₂ : IsLayerType Δ₂ t) :
    blockSymmJ ℂ t * unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ * blockSymmJ ℂ t =
      (layerTransfer ω Δ₂ ℓ₂)⁻¹ * (layerTransfer ω Δ₁ ℓ₁)⁻¹ := by
  rw [unitCellTransfer_def]
  calc
    blockSymmJ ℂ t * (layerTransfer ω Δ₂ ℓ₂ * layerTransfer ω Δ₁ ℓ₁) * blockSymmJ ℂ t
        = blockSymmJ ℂ t * (layerTransfer ω Δ₂ ℓ₂ * (1 * layerTransfer ω Δ₁ ℓ₁)) *
            blockSymmJ ℂ t := by rw [one_mul]
    _ = (blockSymmJ ℂ t * layerTransfer ω Δ₂ ℓ₂ * blockSymmJ ℂ t) *
          (blockSymmJ ℂ t * layerTransfer ω Δ₁ ℓ₁ * blockSymmJ ℂ t) := by
        rw [← blockSymmJ_sq ℂ t]
        simp only [mul_assoc]
    _ = (layerTransfer ω Δ₂ ℓ₂)⁻¹ * (layerTransfer ω Δ₁ ℓ₁)⁻¹ := by
      rw [blockSymmJ_conj_layerTransfer ω ℓ₂ h₂, blockSymmJ_conj_layerTransfer ω ℓ₁ h₁]

/-- **Unconditional trace symmetry** for any binary unit cell of two layers of the same type:
`Tr(T_c) = Tr(T_c⁻¹)`. -/
theorem same_type_unitCellTransfer_trace_inv (ω ℓ₁ ℓ₂ : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {t : LayerSymmType} (h₁ : IsLayerType Δ₁ t) (h₂ : IsLayerType Δ₂ t) :
    (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).trace = (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)⁻¹.trace := by
  have hunit : IsUnit (blockSymmJ ℂ t) :=
    ⟨⟨blockSymmJ ℂ t, blockSymmJ ℂ t, blockSymmJ_sq ℂ t, blockSymmJ_sq ℂ t⟩, rfl⟩
  have hinv : (blockSymmJ ℂ t)⁻¹ = blockSymmJ ℂ t := Matrix.inv_eq_right_inv (blockSymmJ_sq ℂ t)
  calc
    (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).trace
        = ((blockSymmJ ℂ t)⁻¹ * unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ * blockSymmJ ℂ t).trace :=
          (Matrix.trace_conj' hunit _).symm
    _ = (blockSymmJ ℂ t * unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂ * blockSymmJ ℂ t).trace := by
      rw [hinv]
    _ = ((layerTransfer ω Δ₂ ℓ₂)⁻¹ * (layerTransfer ω Δ₁ ℓ₁)⁻¹).trace := by
      rw [blockSymmJ_conj_unitCellTransfer ω ℓ₁ ℓ₂ h₁ h₂]
    _ = ((layerTransfer ω Δ₁ ℓ₁)⁻¹ * (layerTransfer ω Δ₂ ℓ₂)⁻¹).trace :=
      Matrix.trace_mul_comm _ _
    _ = (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)⁻¹.trace := by
      rw [unitCellTransfer_def, Matrix.mul_inv_rev]

/-- **Unconditional unimodularity** for any binary unit cell of two Type I/II layers:
`det(T_c) = 1`. -/
theorem same_type_unitCellTransfer_det (ω ℓ₁ ℓ₂ : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {t₁ t₂ : LayerSymmType} (h₁ : IsLayerType Δ₁ t₁) (h₂ : IsLayerType Δ₂ t₂) :
    (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).det = 1 :=
  det_unitCellTransfer_eq_one ω h₁.trace_zero h₂.trace_zero ℓ₁ ℓ₂

/-- **Unconditional symmetric quartic characteristic polynomial (`η = τ`)** for any binary unit
cell composed of two layers of the same symmetry type `t`. -/
theorem same_type_quarticEta_eq_tau (ω ℓ₁ ℓ₂ : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    {t : LayerSymmType} (h₁ : IsLayerType Δ₁ t) (h₂ : IsLayerType Δ₂ t) :
    Matrix.quarticEta (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) =
      Matrix.quarticTau (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) := by
  have hdet : (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).det = 1 :=
    same_type_unitCellTransfer_det ω ℓ₁ ℓ₂ h₁ h₂
  exact (Matrix.trace_eq_trace_inv_iff_quarticEta_eq_quarticTau hdet).mpr
    (same_type_unitCellTransfer_trace_inv ω ℓ₁ ℓ₂ h₁ h₂)

/-- **Inverse characteristic polynomial and Cayley–Hamilton identity for `T_c⁻¹`** (Eq. (89)):
for any two traceless layers `Δ₁, Δ₂`,
`(T_c⁻¹) ^ 4 - τ • (T_c⁻¹) ^ 3 + ζ • (T_c⁻¹) ^ 2 - η • T_c⁻¹ + 1 = 0`, and
`η = τ ↔ Tr(T_c) = Tr(T_c⁻¹)`. -/
theorem inv_unitCellTransfer_charpoly (ω ℓ₁ ℓ₂ : ℂ) {Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h₁ : Δ₁.trace = 0) (h₂ : Δ₂.trace = 0) :
    let Tc := unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂
    Tc⁻¹ ^ 4 - Matrix.quarticTau Tc • Tc⁻¹ ^ 3 + Matrix.quarticZeta Tc • Tc⁻¹ ^ 2 -
        Matrix.quarticEta Tc • Tc⁻¹ + (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 ∧
      Tc⁻¹.charpoly = X ^ 4 - C (Matrix.quarticTau Tc) * X ^ 3 +
        C (Matrix.quarticZeta Tc) * X ^ 2 - C (Matrix.quarticEta Tc) * X + 1 ∧
      (Matrix.quarticEta Tc = Matrix.quarticTau Tc ↔ Tc.trace = Tc⁻¹.trace) := by
  have hdet : (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).det = 1 :=
    det_unitCellTransfer_eq_one ω h₁ h₂ ℓ₁ ℓ₂
  exact ⟨Matrix.inv_charpoly_fin_four_of_det_eq_one hdet,
    Matrix.charpoly_inv_fin_four_of_det_eq_one hdet,
    Matrix.trace_eq_trace_inv_iff_quarticEta_eq_quarticTau hdet⟩

/-- **Erratum counterexample for Appendix B** (`periodic-optic-rev2.tex:1343-1347`):
there exist non-degenerate layers `Δ₁` (strictly Type I) and `Δ₂` (strictly Type II) and
positive thicknesses `ℓ₁ = ℓ₂ = π` at frequency `ω = 1` such that `Tr(T_c) = Tr(T_c⁻¹)` and
`η(T_c) = τ(T_c)` even though the layers have opposite symmetry types (`t₁ ≠ t₂`). -/
theorem erratum_appendixB_converse_counterexample :
    ∃ (ω ℓ₁ ℓ₂ : ℂ) (Δ₁ Δ₂ : Matrix (Fin 4) (Fin 4) ℂ),
      ω ≠ 0 ∧ ℓ₁ ≠ 0 ∧ ℓ₂ ≠ 0 ∧
      Δ₁.det ≠ 0 ∧ ((Δ₁ ^ 2).trace) ^ 2 ≠ 16 * Δ₁.det ∧
      Δ₂.det ≠ 0 ∧ ((Δ₂ ^ 2).trace) ^ 2 ≠ 16 * Δ₂.det ∧
      IsLayerType Δ₁ .typeI ∧ ¬ IsLayerType Δ₁ .typeII ∧
      IsLayerType Δ₂ .typeII ∧ ¬ IsLayerType Δ₂ .typeI ∧
      (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).trace = (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)⁻¹.trace ∧
      Matrix.quarticEta (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) =
        Matrix.quarticTau (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) := by
  let Δ₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    from2x2Blocks !![0, 1; 1, 0] !![0, 1; 1, 0] 0 !![0, 2; 2, 0]
  let Δ₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    from2x2Blocks !![0, 1; 1, 0] !![1, 0; 0, 1] 0 !![0, 2; 2, 0]
  let V₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![1, 1, 1, 1], ![1, 1, -1, -1], ![0, 1, 0, 1], ![0, 1, 0, -1]]
  let V₁inv : Matrix (Fin 4) (Fin 4) ℂ :=
    (1 / 2 : ℂ) •
      Matrix.of ![![1, 1, -1, -1], ![0, 0, 1, 1], ![1, -1, -1, 1], ![0, 0, 1, -1]]
  let V₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![1, 1, 1, 1], ![1, 1, -1, -1], ![0, 1, 0, -1], ![0, 1, 0, 1]]
  let V₂inv : Matrix (Fin 4) (Fin 4) ℂ :=
    (1 / 2 : ℂ) •
      Matrix.of ![![1, 1, -1, -1], ![0, 0, 1, 1], ![1, -1, 1, -1], ![0, 0, -1, 1]]
  have hV₁a : V₁ * V₁inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V₁, V₁inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hV₁b : V₁inv * V₁ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hV₁a
  have hV₂a : V₂ * V₂inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V₂, V₂inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hV₂b : V₂inv * V₂ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).mp hV₂a
  have hdiag₁ : Δ₁ = V₁ * diagonal ![1, 2, -1, -2] * V₁inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Δ₁, from2x2Blocks_def, V₁, V₁inv, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four] <;> norm_num
  have hdiag₂ : Δ₂ = V₂ * diagonal ![1, 2, -1, -2] * V₂inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Δ₂, from2x2Blocks_def, V₂, V₂inv, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four] <;> norm_num
  have ht₁ : IsLayerType Δ₁ .typeI := by
    rw [isLayerType_typeI_iff]; simp [Δ₁]
  have hnot₁ : ¬ IsLayerType Δ₁ .typeII := by
    rw [isLayerType_typeII_iff]
    rintro ⟨_, _, hB, _⟩
    simp only [Δ₁, block12_from2x2Blocks, hasZeroOffDiag_iff] at hB
    norm_num at hB
  have ht₂ : IsLayerType Δ₂ .typeII := by
    rw [isLayerType_typeII_iff]; simp [Δ₂]
  have hnot₂ : ¬ IsLayerType Δ₂ .typeI := by
    rw [isLayerType_typeI_iff]
    rintro ⟨_, _, hB, _⟩
    simp only [Δ₂, block12_from2x2Blocks, hasZeroDiag_iff] at hB
    norm_num at hB
  have htr11₁ : (block11 Δ₁).trace = 0 := by simp [Δ₁, Matrix.trace_fin_two]
  have htr22₁ : (block22 Δ₁).trace = 0 := by simp [Δ₁, Matrix.trace_fin_two]
  have hsq11₁ : ((block11 Δ₁) ^ 2).trace = 2 := by
    simp [Δ₁, sq, Matrix.trace_fin_two]; norm_num
  have hsq22₁ : ((block22 Δ₁) ^ 2).trace = 8 := by
    simp [Δ₁, sq, Matrix.trace_fin_two]; norm_num
  have hdet₁ : Δ₁.det = 4 := by
    rw [det_of_offDiagBlock_zero (Or.inr (block21_from2x2Blocks _ _ _ _)) htr11₁ htr22₁,
      hsq11₁, hsq22₁]
    norm_num
  have hnd₁ : ((Δ₁ ^ 2).trace) ^ 2 ≠ 16 * Δ₁.det := by
    rw [nondeg_of_offDiagBlock_zero_iff (Or.inr (block21_from2x2Blocks _ _ _ _)) htr11₁ htr22₁,
      hsq11₁, hsq22₁]
    norm_num
  have htr11₂ : (block11 Δ₂).trace = 0 := by simp [Δ₂, Matrix.trace_fin_two]
  have htr22₂ : (block22 Δ₂).trace = 0 := by simp [Δ₂, Matrix.trace_fin_two]
  have hsq11₂ : ((block11 Δ₂) ^ 2).trace = 2 := by
    simp [Δ₂, sq, Matrix.trace_fin_two]; norm_num
  have hsq22₂ : ((block22 Δ₂) ^ 2).trace = 8 := by
    simp [Δ₂, sq, Matrix.trace_fin_two]; norm_num
  have hdet₂ : Δ₂.det = 4 := by
    rw [det_of_offDiagBlock_zero (Or.inr (block21_from2x2Blocks _ _ _ _)) htr11₂ htr22₂,
      hsq11₂, hsq22₂]
    norm_num
  have hnd₂ : ((Δ₂ ^ 2).trace) ^ 2 ≠ 16 * Δ₂.det := by
    rw [nondeg_of_offDiagBlock_zero_iff (Or.inr (block21_from2x2Blocks _ _ _ _)) htr11₂ htr22₂,
      hsq11₂, hsq22₂]
    norm_num
  have hexp1 : Complex.exp (Complex.I * 1 * 1 * (Real.pi : ℂ)) = -1 := by
    rw [show Complex.I * 1 * 1 * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have hexpm1 : Complex.exp (-Complex.I * 1 * 1 * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * 1 * 1 * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hexp2 : Complex.exp (Complex.I * 1 * 2 * (Real.pi : ℂ)) = 1 := by
    rw [show Complex.I * 1 * 2 * (Real.pi : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hexpm2 : Complex.exp (-Complex.I * 1 * 2 * (Real.pi : ℂ)) = 1 := by
    rw [show -Complex.I * 1 * 2 * (Real.pi : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  let Dpi : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![-1, 1, -1, 1]
  have hDpi_sq : Dpi * Dpi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dpi]
  have hT₁eq : layerTransfer 1 Δ₁ (Real.pi : ℂ) = V₁ * Dpi * V₁inv := by
    rw [layerTransfer_eq_conj_diagonal 1 (Real.pi : ℂ) 1 2 hV₁a hV₁b hdiag₁,
      hexp1, hexp2, hexpm1, hexpm2]
  have hT₂eq : layerTransfer 1 Δ₂ (Real.pi : ℂ) = V₂ * Dpi * V₂inv := by
    rw [layerTransfer_eq_conj_diagonal 1 (Real.pi : ℂ) 1 2 hV₂a hV₂b hdiag₂,
      hexp1, hexp2, hexpm1, hexpm2]
  have hT₁inv : (layerTransfer 1 Δ₁ (Real.pi : ℂ))⁻¹ = layerTransfer 1 Δ₁ (Real.pi : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hT₁eq]
    calc
      V₁ * Dpi * V₁inv * (V₁ * Dpi * V₁inv)
          = V₁ * Dpi * (V₁inv * V₁) * Dpi * V₁inv := by simp only [mul_assoc]
      _ = V₁ * (Dpi * Dpi) * V₁inv := by rw [hV₁b, Matrix.mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hDpi_sq, Matrix.mul_one, hV₁a]
  have hT₂inv : (layerTransfer 1 Δ₂ (Real.pi : ℂ))⁻¹ = layerTransfer 1 Δ₂ (Real.pi : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hT₂eq]
    calc
      V₂ * Dpi * V₂inv * (V₂ * Dpi * V₂inv)
          = V₂ * Dpi * (V₂inv * V₂) * Dpi * V₂inv := by simp only [mul_assoc]
      _ = V₂ * (Dpi * Dpi) * V₂inv := by rw [hV₂b, Matrix.mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hDpi_sq, Matrix.mul_one, hV₂a]
  have htrTc : (unitCellTransfer 1 Δ₁ Δ₂ (Real.pi : ℂ) (Real.pi : ℂ)).trace =
      (unitCellTransfer 1 Δ₁ Δ₂ (Real.pi : ℂ) (Real.pi : ℂ))⁻¹.trace := by
    rw [unitCellTransfer_def, Matrix.mul_inv_rev, hT₁inv, hT₂inv]
    exact Matrix.trace_mul_comm _ _
  have hdetTc : (unitCellTransfer 1 Δ₁ Δ₂ (Real.pi : ℂ) (Real.pi : ℂ)).det = 1 :=
    same_type_unitCellTransfer_det 1 (Real.pi : ℂ) (Real.pi : ℂ) ht₁ ht₂
  have hητ : Matrix.quarticEta (unitCellTransfer 1 Δ₁ Δ₂ (Real.pi : ℂ) (Real.pi : ℂ)) =
      Matrix.quarticTau (unitCellTransfer 1 Δ₁ Δ₂ (Real.pi : ℂ) (Real.pi : ℂ)) :=
    (Matrix.trace_eq_trace_inv_iff_quarticEta_eq_quarticTau hdetTc).mpr htrTc
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨1, Real.pi, Real.pi, Δ₁, Δ₂, one_ne_zero, hpi_ne, hpi_ne, ?_, hnd₁, ?_, hnd₂,
    ht₁, hnot₁, ht₂, hnot₂, htrTc, hητ⟩
  · rw [hdet₁]; norm_num
  · rw [hdet₂]; norm_num

end Papers.arxiv_2403_00150
