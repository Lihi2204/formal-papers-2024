module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Anthony Hastir, Hiroya
   Nakao, "Stabilization of hyperbolic reaction-diffusion systems on directed networks through
   the generalized Routh-Hurwitz criterion for complex polynomials", arXiv:2404.16252,
   https://arxiv.org/abs/2404.16252, DOI: https://doi.org/10.23919/SICEISCS60954.2024.10505754.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexQuadratic
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Hyperbolic Reaction-Diffusion Systems on Directed Networks

Formalization of the network Laplacian spectral analysis, two-species hyperbolic reaction-diffusion
coupled ODE system, linearization, mode characteristic polynomial, and spectral mode reduction
theorem from Section 2 of Muolo, Hastir, and Nakao (arXiv:2404.16252), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Directed & symmetric network Laplacians**:
  - `networkLaplacian`, `digraphInLaplacian`, `outWeight_transpose_adjMatrix`,
    `digraphInLaplacian_apply`, `digraphInLaplacian_diag_of_isLoopless`,
    `networkLaplacian_mulVec_one`, `aeval_charpoly_iff_exists_mulVec_eq_smul`,
    `aeval_zero_charpoly_networkLaplacian`, `aeval_zero_charpoly_digraphInLaplacian`.
  - `re_le_zero_of_aeval_charpoly_networkLaplacian`,
    `re_lt_zero_of_ne_zero_of_aeval_charpoly_networkLaplacian`,
    `im_eq_zero_of_isSymm_networkLaplacian`,
    `re_le_zero_of_aeval_charpoly_digraphInLaplacian`,
    `re_lt_zero_of_ne_zero_of_aeval_charpoly_digraphInLaplacian`,
    `im_eq_zero_of_isSymmetric_digraphInLaplacian`.
- **Hyperbolic reaction-diffusion networked system**:
  - `rdState`, `rdState_def`, `hyperbolicRDVectorField`, `IsHyperbolicRDSol`,
    `isHyperbolicRDSol_iff_vectorField`, `isHyperbolicRDSol_of_hasDerivAt_vectorField`.
  - `homogEq`, `hyperbolicRDVectorField_homogEq`, `isolatedJacobian`,
    `isolatedJacobian_isHurwitzStable_iff`, `hyperbolicRDLinearization`,
    `hasFDerivAt_hyperbolicRDVectorField`.
- **Mode characteristic polynomial & spectral mode reduction**:
  - `modeDetMatrix`, `modeDetPoly`, `eval_modeDetPoly`, `coeffA1`–`coeffB4`,
    `coeffA1_def`–`coeffB4_def`, `modeMainPoly`, `det_modeDetMatrix_eq`,
    `modeMainPoly_eq_C_mul_modeDetPoly`.
  - `hyperbolicRDLinearization_eigenvalue_iff`, `isHurwitzStable_hyperbolicRDLinearization_iff`,
    `exists_ball_localExpDecay_hyperbolicRD`.

## Source correspondence

- Source file: `SICE_ISCS.tex` (Section 2):
  - Network Laplacian $L_{ij} = A_{ij} - \delta_{ij} k_i^{\mathrm{in}}$ and spectral bounds:
    `networkLaplacian`, `digraphInLaplacian`, `re_le_zero_of_aeval_charpoly_networkLaplacian`,
    `re_lt_zero_of_ne_zero_of_aeval_charpoly_networkLaplacian`,
    `im_eq_zero_of_isSymm_networkLaplacian`,
    `re_le_zero_of_aeval_charpoly_digraphInLaplacian`,
    `re_lt_zero_of_ne_zero_of_aeval_charpoly_digraphInLaplacian`,
    `im_eq_zero_of_isSymmetric_digraphInLaplacian`.
  - Hyperbolic reaction-diffusion networked system `\label{eq:hyp_sys3}`:
    `hyperbolicRDVectorField`, `IsHyperbolicRDSol`, `isHyperbolicRDSol_iff_vectorField`,
    `homogEq`, `isolatedJacobian`, `isolatedJacobian_isHurwitzStable_iff`,
    `hyperbolicRDLinearization`, `hasFDerivAt_hyperbolicRDVectorField`.
  - Mode determinant `\label{Det_Zero_J}` and characteristic polynomial `\label{Main_Poly}`:
    `modeDetMatrix`, `modeDetPoly`, `coeffA1`–`coeffB4`, `modeMainPoly`, `det_modeDetMatrix_eq`,
    `hyperbolicRDLinearization_eigenvalue_iff`, `isHurwitzStable_hyperbolicRDLinearization_iff`,
    `exists_ball_localExpDecay_hyperbolicRD`.

## Formalization Notes

- In `SICE_ISCS.tex`, Eq. `\label{Main_Poly}` omits two signs in
  `a_3` (`-g_v + f_u + (D_u + D_v) \Lambda_{\mathrm{Re}}^\alpha` instead of
  `-g_v - f_u - (D_u + D_v) \Lambda_{\mathrm{Re}}^\alpha`), uses a `+` sign before
  `(\Lambda_{\mathrm{Im}}^\alpha)^2` in `a_4`, and omits the factor `2` on
  `D_u D_v \Lambda_{\mathrm{Re}}^\alpha \Lambda_{\mathrm{Im}}^\alpha` in `b_4`. Here
  `coeffA3`, `coeffA4`, and `coeffB4` formalize the algebraically exact coefficients matching
  `\label{Det_Zero_J}` (`det_modeDetMatrix_eq`).
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace Papers.arxiv_2404_16252

/-! ### 1. Directed and Symmetric Network Laplacians -/

section NetworkLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reaction-diffusion network Laplacian `A - diagonal A.outWeight = -A.outLaplacian`,
having entries `L i j = A i j - δ_{ij} ∑_k A i k` (so `L_{ij} = A_{ij} - δ_{ij} k_i^{\mathrm{in}}`
when `A i j` represents the weight of incoming edge `j → i`). -/
def networkLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ := -A.outLaplacian

/-- Definitional unfolding of `networkLaplacian`. -/
theorem networkLaplacian_def (A : Matrix V V ℝ) : networkLaplacian A = -A.outLaplacian := rfl

/-- Entrywise formula for `networkLaplacian`. -/
@[simp, grind =]
theorem networkLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    networkLaplacian A i j = A i j - (if i = j then A.outWeight i else 0) := by
  simp [networkLaplacian_def, Matrix.outLaplacian_apply, sub_eq_neg_add, add_comm]

/-- Diagonal entry of `networkLaplacian A` expressed as negated off-diagonal row sum. -/
theorem networkLaplacian_diag (A : Matrix V V ℝ) (i : V) :
    networkLaplacian A i i = -∑ j ∈ Finset.univ.erase i, A i j := by
  rw [networkLaplacian_apply, ite_eq_left rfl, Matrix.outWeight_def]
  have hsum := Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)
  linarith

/-- Off-diagonal entry of `networkLaplacian A`. -/
theorem networkLaplacian_apply_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    networkLaplacian A i j = A i j := by
  simp [hij]

/-- Action of `networkLaplacian A` on a vector `x : V → ℝ`. -/
theorem networkLaplacian_mulVec_apply (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (networkLaplacian A *ᵥ x) i = ∑ j, A i j * (x j - x i) := by
  rw [networkLaplacian_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.outLaplacian_mulVec_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Constant vectors lie in the right kernel of `networkLaplacian A`. -/
theorem networkLaplacian_mulVec_const (A : Matrix V V ℝ) (c : ℝ) :
    networkLaplacian A *ᵥ (fun _ ↦ c) = 0 := by
  rw [networkLaplacian_def, Matrix.neg_mulVec, Matrix.outLaplacian_mulVec_const, neg_zero]

/-- The all-ones vector lies in the right kernel of `networkLaplacian A`. -/
theorem networkLaplacian_mulVec_one (A : Matrix V V ℝ) :
    networkLaplacian A *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
  networkLaplacian_mulVec_const A 1

/-- Symmetry of `networkLaplacian A` is equivalent to symmetry of `A`. -/
@[simp]
theorem isSymm_networkLaplacian_iff (A : Matrix V V ℝ) :
    (networkLaplacian A).IsSymm ↔ A.IsSymm := by
  rw [networkLaplacian_def, Matrix.IsSymm, Matrix.transpose_neg, neg_inj]
  exact Matrix.isSymm_outLaplacian_iff A

/-- Eigenvalue-eigenvector equivalence for complex roots of a real matrix's characteristic
polynomial. -/
theorem aeval_charpoly_iff_exists_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  have haeval : Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- On any nonempty finite vertex set, `0` is an eigenvalue of `networkLaplacian A`. -/
theorem aeval_zero_charpoly_networkLaplacian [Nonempty V] (A : Matrix V V ℝ) :
    Polynomial.aeval (0 : ℂ) (networkLaplacian A).charpoly = 0 := by
  rw [aeval_charpoly_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ (1 : ℂ), ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 (Classical.arbitrary V))
  · ext i
    have h1 := congrFun (networkLaplacian_mulVec_one A) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, mul_one,
      Pi.zero_apply, zero_smul] at h1 ⊢
    exact_mod_cast h1

omit [DecidableEq V] in
/-- The out-weight of vertex `i` in `(D.adjMatrix ℝ)ᵀ` equals the in-degree `(D.inDegree i : ℝ)`.
-/
theorem outWeight_transpose_adjMatrix (D : Digraph V) (i : V) :
    (D.adjMatrix ℝ)ᵀ.outWeight i = (D.inDegree i : ℝ) := by
  rw [Matrix.outWeight_transpose, Matrix.inWeight_def, Digraph.sum_adjMatrix_col]

omit [Fintype V] [DecidableEq V] in
/-- The transposed adjacency matrix `(D.adjMatrix ℝ)ᵀ` is a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_transpose_adjMatrix (D : Digraph V) :
    (D.adjMatrix ℝ)ᵀ.IsNonnegWeightMatrix := by
  classical
  intro i j
  simp only [Matrix.transpose_apply, Digraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- The directed in-Laplacian `L_{ij} = A_{ji} - δ_{ij} k_i^{\mathrm{in}}` of a digraph `D`,
where `(D.adjMatrix ℝ)ᵀ i j = 1` iff there is a directed arc `j → i`. -/
noncomputable def digraphInLaplacian (D : Digraph V) : Matrix V V ℝ :=
  networkLaplacian (D.adjMatrix ℝ)ᵀ

/-- Definitional unfolding of `digraphInLaplacian`. -/
theorem digraphInLaplacian_def (D : Digraph V) :
    digraphInLaplacian D = networkLaplacian (D.adjMatrix ℝ)ᵀ := rfl

/-- Entrywise evaluation of `digraphInLaplacian D`. -/
theorem digraphInLaplacian_apply (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    digraphInLaplacian D i j =
      (if D.Adj j i then (1 : ℝ) else 0) - (if i = j then (D.inDegree i : ℝ) else 0) := by
  rw [digraphInLaplacian_def, networkLaplacian_apply, outWeight_transpose_adjMatrix,
    Matrix.transpose_apply, Digraph.adjMatrix_apply]

/-- For a loopless digraph `D`, the `i`-th diagonal entry of `digraphInLaplacian D` is
`-(D.inDegree i : ℝ)`. -/
theorem digraphInLaplacian_diag_of_isLoopless {D : Digraph V} (hD : D.IsLoopless) (i : V) :
    digraphInLaplacian D i i = -(D.inDegree i : ℝ) := by
  rw [digraphInLaplacian_def, networkLaplacian_apply, ite_eq_left rfl,
    outWeight_transpose_adjMatrix, Matrix.transpose_apply,
    Digraph.adjMatrix_apply_of_not_adj (hD.not_adj_self i), zero_sub]

/-- Off-diagonal entry of `digraphInLaplacian D` for `i ≠ j`. -/
theorem digraphInLaplacian_apply_of_ne (D : Digraph V) [DecidableRel D.Adj] {i j : V}
    (hij : i ≠ j) :
    digraphInLaplacian D i j = if D.Adj j i then (1 : ℝ) else 0 := by
  simp [digraphInLaplacian_apply, hij]

/-- A symmetric digraph has a symmetric in-Laplacian. -/
theorem isSymm_digraphInLaplacian_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    (digraphInLaplacian D).IsSymm := by
  rw [digraphInLaplacian_def, isSymm_networkLaplacian_iff]
  ext i j
  simp only [Matrix.transpose_apply, Digraph.adjMatrix_transpose]
  congr 1
  exact Digraph.isSymmetric_iff_reverse_eq.mp hD

private lemma offDiagRowSum_networkLaplacian {A : Matrix V V ℝ} (hA : A.IsNonnegWeightMatrix)
    (i : V) :
    (networkLaplacian A).offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, A i j := by
  rw [Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [networkLaplacian_apply_of_ne A (Finset.mem_erase.mp hj).1.symm, Real.norm_of_nonneg (hA i j)]

/-- **Laplacian spectral abscissa bound**: for any nonnegative weight matrix `A`, every complex
eigenvalue `Λ` of `networkLaplacian A` satisfies `Λ.re ≤ 0`. -/
theorem re_le_zero_of_aeval_charpoly_networkLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {Λ : ℂ}
    (hΛ : Polynomial.aeval Λ (networkLaplacian A).charpoly = 0) : Λ.re ≤ 0 := by
  refine Matrix.re_le_of_aeval_charpoly_of_add_offDiagRowSum_le hΛ fun i ↦ ?_
  rw [networkLaplacian_diag A i, offDiagRowSum_networkLaplacian hA i, neg_add_cancel]

/-- **Strict negative real part for nonzero Laplacian eigenvalues**: for any nonnegative weight
matrix `A`, every nonzero complex eigenvalue `Λ ≠ 0` of `networkLaplacian A` satisfies `Λ.re < 0`.
-/
theorem re_lt_zero_of_ne_zero_of_aeval_charpoly_networkLaplacian {A : Matrix V V ℝ}
    (hA : A.IsNonnegWeightMatrix) {Λ : ℂ}
    (hΛ : Polynomial.aeval Λ (networkLaplacian A).charpoly = 0) (hΛ_ne : Λ ≠ 0) :
    Λ.re < 0 := by
  have hroot : ((networkLaplacian A).map (algebraMap ℝ ℂ)).charpoly.IsRoot Λ := by
    rw [Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    exact hΛ
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
  rw [Matrix.mem_gershgorinDisc_iff] at hi
  set d : ℝ := ∑ j ∈ Finset.univ.erase i, A i j
  have hd_nonneg : 0 ≤ d := Finset.sum_nonneg fun j _ ↦ hA i j
  have hdiag : ((networkLaplacian A).map (algebraMap ℝ ℂ)) i i = (-d : ℂ) := by
    rw [Matrix.map_apply, Complex.coe_algebraMap, networkLaplacian_diag A i]
    simp [d]
  have hoff : ((networkLaplacian A).map (algebraMap ℝ ℂ)).offDiagRowSum i = d := by
    rw [Matrix.offDiagRowSum_def]
    calc
      ∑ j ∈ Finset.univ.erase i, ‖((networkLaplacian A).map (algebraMap ℝ ℂ)) i j‖
          = ∑ j ∈ Finset.univ.erase i, ‖networkLaplacian A i j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real]
      _ = (networkLaplacian A).offDiagRowSum i := (Matrix.offDiagRowSum_def _ _).symm
      _ = d := offDiagRowSum_networkLaplacian hA i
  rw [hdiag, hoff, sub_neg_eq_add] at hi
  have hsq : ‖Λ + (d : ℂ)‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at hsq
  have hnorm_pos : 0 < Λ.re ^ 2 + Λ.im ^ 2 := by
    have := Complex.normSq_pos.mpr hΛ_ne
    rw [Complex.normSq_apply] at this
    nlinarith
  nlinarith

/-- For a symmetric matrix `A`, every eigenvalue `Λ` of `networkLaplacian A` is real (`Λ.im = 0`).
-/
theorem im_eq_zero_of_isSymm_networkLaplacian {A : Matrix V V ℝ} (hAsymm : A.IsSymm) {Λ : ℂ}
    (hΛ : Polynomial.aeval Λ (networkLaplacian A).charpoly = 0) : Λ.im = 0 := by
  obtain ⟨v, hv, hmv⟩ := (aeval_charpoly_iff_exists_mulVec_eq_smul (networkLaplacian A) Λ).mp hΛ
  have hL_symm : (networkLaplacian A).IsSymm := (isSymm_networkLaplacian_iff A).mpr hAsymm
  have hquad_conj :
      star (star v ⬝ᵥ ((networkLaplacian A).map (algebraMap ℝ ℂ) *ᵥ v)) =
        star v ⬝ᵥ ((networkLaplacian A).map (algebraMap ℝ ℂ) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap, Pi.star_apply,
      Complex.star_def, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    calc
      ∑ x : V, v x * ∑ x_1 : V, (networkLaplacian A x x_1 : ℂ) * (starRingEnd ℂ) (v x_1)
          = ∑ x : V, ∑ x_1 : V,
              v x * ((networkLaplacian A x x_1 : ℂ) * (starRingEnd ℂ) (v x_1)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x_1 : V, ∑ x : V,
            v x * ((networkLaplacian A x x_1 : ℂ) * (starRingEnd ℂ) (v x_1)) :=
        Finset.sum_comm
      _ = ∑ i : V, (starRingEnd ℂ) (v i) * ∑ i_1 : V, (networkLaplacian A i i_1 : ℂ) * v i_1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hL_symm.apply i j]
        ring
  have hquad_eval :
      star v ⬝ᵥ ((networkLaplacian A).map (algebraMap ℝ ℂ) *ᵥ v) =
        Λ * ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    rw [hmv]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  set r : ℝ := ∑ i, Complex.normSq (v i)
  have hr_pos : 0 < r := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  rw [hquad_eval] at hquad_conj
  have him := congrArg Complex.im hquad_conj
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero] at him
  nlinarith

/-- On any nonempty finite vertex set, `0` is an eigenvalue of `digraphInLaplacian D`. -/
theorem aeval_zero_charpoly_digraphInLaplacian [Nonempty V] (D : Digraph V) :
    Polynomial.aeval (0 : ℂ) (digraphInLaplacian D).charpoly = 0 := by
  rw [digraphInLaplacian_def]
  exact aeval_zero_charpoly_networkLaplacian (D.adjMatrix ℝ)ᵀ

/-- Every complex eigenvalue `Λ` of `digraphInLaplacian D` satisfies `Λ.re ≤ 0`. -/
theorem re_le_zero_of_aeval_charpoly_digraphInLaplacian (D : Digraph V) {Λ : ℂ}
    (hΛ : Polynomial.aeval Λ (digraphInLaplacian D).charpoly = 0) : Λ.re ≤ 0 := by
  rw [digraphInLaplacian_def] at hΛ
  exact re_le_zero_of_aeval_charpoly_networkLaplacian
    (isNonnegWeightMatrix_transpose_adjMatrix D) hΛ

/-- Every nonzero complex eigenvalue `Λ ≠ 0` of `digraphInLaplacian D` satisfies `Λ.re < 0`. -/
theorem re_lt_zero_of_ne_zero_of_aeval_charpoly_digraphInLaplacian (D : Digraph V) {Λ : ℂ}
    (hΛ : Polynomial.aeval Λ (digraphInLaplacian D).charpoly = 0) (hΛ_ne : Λ ≠ 0) :
    Λ.re < 0 := by
  rw [digraphInLaplacian_def] at hΛ
  exact re_lt_zero_of_ne_zero_of_aeval_charpoly_networkLaplacian
    (isNonnegWeightMatrix_transpose_adjMatrix D) hΛ hΛ_ne

/-- For a symmetric digraph `D`, every complex eigenvalue `Λ` of `digraphInLaplacian D` is real
(`Λ.im = 0`). -/
theorem im_eq_zero_of_isSymmetric_digraphInLaplacian {D : Digraph V} (hD : D.IsSymmetric)
    {Λ : ℂ} (hΛ : Polynomial.aeval Λ (digraphInLaplacian D).charpoly = 0) : Λ.im = 0 := by
  rw [digraphInLaplacian_def] at hΛ
  have hsym : (D.adjMatrix ℝ)ᵀ.IsSymm :=
    (isSymm_networkLaplacian_iff _).mp (isSymm_digraphInLaplacian_of_isSymmetric hD)
  exact im_eq_zero_of_isSymm_networkLaplacian hsym hΛ

end NetworkLaplacian

/-! ### 2. Hyperbolic Reaction-Diffusion Networked System -/

section HyperbolicRDSystem

/-- State constructor assembling `(u, u', v, v')` into a flat vector on `(V ⊕ V) ⊕ (V ⊕ V)`. -/
def rdState {V R : Type*} (u u' v v' : V → R) : (V ⊕ V) ⊕ (V ⊕ V) → R :=
  Sum.elim (Sum.elim u u') (Sum.elim v v')

/-- Definitional unfolding of `rdState`. -/
theorem rdState_def {V R : Type*} (u u' v v' : V → R) :
    rdState u u' v v' = Sum.elim (Sum.elim u u') (Sum.elim v v') := rfl

@[simp, grind =]
theorem rdState_inl_inl {V R : Type*} (u u' v v' : V → R) (i : V) :
    rdState u u' v v' (Sum.inl (Sum.inl i)) = u i := rfl

@[simp, grind =]
theorem rdState_inl_inr {V R : Type*} (u u' v v' : V → R) (i : V) :
    rdState u u' v v' (Sum.inl (Sum.inr i)) = u' i := rfl

@[simp, grind =]
theorem rdState_inr_inl {V R : Type*} (u u' v v' : V → R) (i : V) :
    rdState u u' v v' (Sum.inr (Sum.inl i)) = v i := rfl

@[simp, grind =]
theorem rdState_inr_inr {V R : Type*} (u u' v v' : V → R) (i : V) :
    rdState u u' v v' (Sum.inr (Sum.inr i)) = v' i := rfl

theorem rdState_eta {V R : Type*} (x : (V ⊕ V) ⊕ (V ⊕ V) → R) :
    rdState (fun i ↦ x (Sum.inl (Sum.inl i))) (fun i ↦ x (Sum.inl (Sum.inr i)))
      (fun i ↦ x (Sum.inr (Sum.inl i))) (fun i ↦ x (Sum.inr (Sum.inr i))) = x := by
  ext ((i | i) | (i | i)) <;> rfl

/-- First-order vector field of the two-species hyperbolic reaction-diffusion networked system on
state space `(V ⊕ V) ⊕ (V ⊕ V) → ℝ`, encoding `(u, u', v, v')` with inertia `τ_u, τ_v` and
diffusivities `D_u, D_v`. -/
noncomputable def hyperbolicRDVectorField {V : Type*} [Fintype V] [DecidableEq V]
    (f g : ℝ → ℝ → ℝ) (D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ) :
    ((V ⊕ V) ⊕ (V ⊕ V) → ℝ) → ((V ⊕ V) ⊕ (V ⊕ V) → ℝ) :=
  fun x ↦
    let u : V → ℝ := fun i ↦ x (Sum.inl (Sum.inl i))
    let u' : V → ℝ := fun i ↦ x (Sum.inl (Sum.inr i))
    let v : V → ℝ := fun i ↦ x (Sum.inr (Sum.inl i))
    let v' : V → ℝ := fun i ↦ x (Sum.inr (Sum.inr i))
    let L := networkLaplacian A
    rdState
      u'
      (fun i ↦ τ_u⁻¹ * (-u' i + f (u i) (v i) + D_u * (L *ᵥ u) i))
      v'
      (fun i ↦ τ_v⁻¹ * (-v' i + g (u i) (v i) + D_v * (L *ᵥ v) i))

theorem hyperbolicRDVectorField_def {V : Type*} [Fintype V] [DecidableEq V]
    (f g : ℝ → ℝ → ℝ) (D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ)
    (x : (V ⊕ V) ⊕ (V ⊕ V) → ℝ) :
    hyperbolicRDVectorField f g D_u D_v τ_u τ_v A x =
      rdState
        (fun i ↦ x (Sum.inl (Sum.inr i)))
        (fun i ↦ τ_u⁻¹ * (-x (Sum.inl (Sum.inr i)) +
          f (x (Sum.inl (Sum.inl i))) (x (Sum.inr (Sum.inl i))) +
          D_u * (networkLaplacian A *ᵥ (fun j ↦ x (Sum.inl (Sum.inl j)))) i))
        (fun i ↦ x (Sum.inr (Sum.inr i)))
        (fun i ↦ τ_v⁻¹ * (-x (Sum.inr (Sum.inr i)) +
          g (x (Sum.inl (Sum.inl i))) (x (Sum.inr (Sum.inl i))) +
          D_v * (networkLaplacian A *ᵥ (fun j ↦ x (Sum.inr (Sum.inl j)))) i)) :=
  rfl

/-- Classical twice-differentiable solution predicate for the second-order hyperbolic
reaction-diffusion system `τ_u u''_i + u'_i = f(u_i, v_i) + D_u (L u)_i`,
`τ_v v''_i + v'_i = g(u_i, v_i) + D_v (L v)_i` on `ℝ`. -/
def IsHyperbolicRDSol {V : Type*} [Fintype V] [DecidableEq V]
    (f g : ℝ → ℝ → ℝ) (D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ)
    (u v : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : V,
    DifferentiableAt ℝ (fun s ↦ u s i) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r i) s) t ∧
    DifferentiableAt ℝ (fun s ↦ v s i) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ v r i) s) t ∧
    τ_u * deriv (fun s ↦ deriv (fun r ↦ u r i) s) t + deriv (fun r ↦ u r i) t =
      f (u t i) (v t i) + D_u * (networkLaplacian A *ᵥ u t) i ∧
    τ_v * deriv (fun s ↦ deriv (fun r ↦ v r i) s) t + deriv (fun r ↦ v r i) t =
      g (u t i) (v t i) + D_v * (networkLaplacian A *ᵥ v t) i

theorem isHyperbolicRDSol_def {V : Type*} [Fintype V] [DecidableEq V]
    (f g : ℝ → ℝ → ℝ) (D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ)
    (u v : ℝ → V → ℝ) :
    IsHyperbolicRDSol f g D_u D_v τ_u τ_v A u v ↔
      ∀ t : ℝ, ∀ i : V,
        DifferentiableAt ℝ (fun s ↦ u s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r i) s) t ∧
        DifferentiableAt ℝ (fun s ↦ v s i) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ v r i) s) t ∧
        τ_u * deriv (fun s ↦ deriv (fun r ↦ u r i) s) t + deriv (fun r ↦ u r i) t =
          f (u t i) (v t i) + D_u * (networkLaplacian A *ᵥ u t) i ∧
        τ_v * deriv (fun s ↦ deriv (fun r ↦ v r i) s) t + deriv (fun r ↦ v r i) t =
          g (u t i) (v t i) + D_v * (networkLaplacian A *ᵥ v t) i :=
  Iff.rfl

/-- Equivalence between classical second-order solutions of the hyperbolic reaction-diffusion
system and first-order trajectories of `hyperbolicRDVectorField`. -/
theorem isHyperbolicRDSol_iff_vectorField {V : Type*} [Fintype V] [DecidableEq V]
    {f g : ℝ → ℝ → ℝ} {D_u D_v τ_u τ_v : ℝ} {A : Matrix V V ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (u v : ℝ → V → ℝ) :
    IsHyperbolicRDSol f g D_u D_v τ_u τ_v A u v ↔
      ∀ t : ℝ, HasDerivAt
        (fun s ↦ rdState (u s) (fun i ↦ deriv (fun r ↦ u r i) s)
          (v s) (fun i ↦ deriv (fun r ↦ v r i) s))
        (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A
          (rdState (u t) (fun i ↦ deriv (fun r ↦ u r i) t)
            (v t) (fun i ↦ deriv (fun r ↦ v r i) t))) t := by
  simp only [hasDerivAt_pi, hyperbolicRDVectorField_def, rdState_inl_inl, rdState_inl_inr,
    rdState_inr_inl, rdState_inr_inr]
  constructor
  · intro h t k
    rcases k with (i | i) | (i | i)
    · exact (h t i).1.hasDerivAt
    · obtain ⟨_, hdu', _, _, hequ, _⟩ := h t i
      refine hdu'.hasDerivAt.congr_deriv ?_
      change deriv (fun s ↦ deriv (fun r ↦ u r i) s) t =
        τ_u⁻¹ * (-deriv (fun r ↦ u r i) t + f (u t i) (v t i) +
          D_u * (networkLaplacian A *ᵥ u t) i)
      field_simp [hτu]
      linear_combination hequ
    · exact (h t i).2.2.1.hasDerivAt
    · obtain ⟨_, _, _, hdv', _, heqv⟩ := h t i
      refine hdv'.hasDerivAt.congr_deriv ?_
      change deriv (fun s ↦ deriv (fun r ↦ v r i) s) t =
        τ_v⁻¹ * (-deriv (fun r ↦ v r i) t + g (u t i) (v t i) +
          D_v * (networkLaplacian A *ᵥ v t) i)
      field_simp [hτv]
      linear_combination heqv
  · intro h t i
    have h1 := h t (Sum.inl (Sum.inl i))
    have h2 := h t (Sum.inl (Sum.inr i))
    have h3 := h t (Sum.inr (Sum.inl i))
    have h4 := h t (Sum.inr (Sum.inr i))
    have hd2 : deriv (fun s ↦ deriv (fun r ↦ u r i) s) t =
        τ_u⁻¹ * (-deriv (fun r ↦ u r i) t + f (u t i) (v t i) +
          D_u * (networkLaplacian A *ᵥ u t) i) := h2.deriv
    have hd4 : deriv (fun s ↦ deriv (fun r ↦ v r i) s) t =
        τ_v⁻¹ * (-deriv (fun r ↦ v r i) t + g (u t i) (v t i) +
          D_v * (networkLaplacian A *ᵥ v t) i) := h4.deriv
    refine ⟨h1.differentiableAt, h2.differentiableAt, h3.differentiableAt, h4.differentiableAt,
      ?_, ?_⟩
    · rw [hd2]
      field_simp [hτu]
      ring
    · rw [hd4]
      field_simp [hτv]
      ring

/-- Every first-order trajectory `x` of `hyperbolicRDVectorField` projects to a classical
second-order solution `(u, v)` with `x` reconstructed from `(u, u', v, v')`. -/
theorem isHyperbolicRDSol_of_hasDerivAt_vectorField {V : Type*} [Fintype V] [DecidableEq V]
    {f g : ℝ → ℝ → ℝ} {D_u D_v τ_u τ_v : ℝ} {A : Matrix V V ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) {x : ℝ → (V ⊕ V) ⊕ (V ⊕ V) → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A (x t)) t) :
    IsHyperbolicRDSol f g D_u D_v τ_u τ_v A
      (fun t i ↦ x t (Sum.inl (Sum.inl i))) (fun t i ↦ x t (Sum.inr (Sum.inl i))) ∧
      ∀ t : ℝ, x t = rdState
        (fun i ↦ x t (Sum.inl (Sum.inl i)))
        (fun i ↦ deriv (fun r ↦ x r (Sum.inl (Sum.inl i))) t)
        (fun i ↦ x t (Sum.inr (Sum.inl i)))
        (fun i ↦ deriv (fun r ↦ x r (Sum.inr (Sum.inl i))) t) := by
  have hx_pi : ∀ t, ∀ k, HasDerivAt (fun s ↦ x s k)
      (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A (x t) k) t :=
    fun t ↦ hasDerivAt_pi.mp (hx t)
  have hu' : ∀ t i, deriv (fun r ↦ x r (Sum.inl (Sum.inl i))) t = x t (Sum.inl (Sum.inr i)) :=
    fun t i ↦ (hx_pi t (Sum.inl (Sum.inl i))).deriv
  have hv' : ∀ t i, deriv (fun r ↦ x r (Sum.inr (Sum.inl i))) t = x t (Sum.inr (Sum.inr i)) :=
    fun t i ↦ (hx_pi t (Sum.inr (Sum.inl i))).deriv
  have hrecon : ∀ t : ℝ, x t = rdState
      (fun i ↦ x t (Sum.inl (Sum.inl i)))
      (fun i ↦ deriv (fun r ↦ x r (Sum.inl (Sum.inl i))) t)
      (fun i ↦ x t (Sum.inr (Sum.inl i)))
      (fun i ↦ deriv (fun r ↦ x r (Sum.inr (Sum.inl i))) t) := by
    intro t
    ext ((i | i) | (i | i)) <;> simp [hu', hv']
  refine ⟨(isHyperbolicRDSol_iff_vectorField hτu hτv _ _).mpr fun t ↦ ?_, hrecon⟩
  refine ((hx t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (hrecon s).symm)).congr_deriv ?_
  rw [← hrecon t]

/-- Homogeneous steady-state configuration `(u*, 0, v*, 0)` in `(V ⊕ V) ⊕ (V ⊕ V) → ℝ`. -/
def homogEq {V : Type*} (uStar vStar : ℝ) : (V ⊕ V) ⊕ (V ⊕ V) → ℝ :=
  rdState (fun _ ↦ uStar) (fun _ ↦ 0) (fun _ ↦ vStar) (fun _ ↦ 0)

theorem homogEq_def {V : Type*} (uStar vStar : ℝ) :
    homogEq (V := V) uStar vStar =
      rdState (fun _ ↦ uStar) (fun _ ↦ 0) (fun _ ↦ vStar) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem homogEq_inl_inl {V : Type*} (uStar vStar : ℝ) (i : V) :
    homogEq uStar vStar (Sum.inl (Sum.inl i)) = uStar := rfl

@[simp, grind =]
theorem homogEq_inl_inr {V : Type*} (uStar vStar : ℝ) (i : V) :
    homogEq uStar vStar (Sum.inl (Sum.inr i)) = 0 := rfl

@[simp, grind =]
theorem homogEq_inr_inl {V : Type*} (uStar vStar : ℝ) (i : V) :
    homogEq uStar vStar (Sum.inr (Sum.inl i)) = vStar := rfl

@[simp, grind =]
theorem homogEq_inr_inr {V : Type*} (uStar vStar : ℝ) (i : V) :
    homogEq uStar vStar (Sum.inr (Sum.inr i)) = 0 := rfl

/-- Any homogeneous equilibrium `(u*, v*)` solving `f u* v* = 0` and `g u* v* = 0` is a zero of
`hyperbolicRDVectorField`. -/
theorem hyperbolicRDVectorField_homogEq {V : Type*} [Fintype V] [DecidableEq V]
    {f g : ℝ → ℝ → ℝ} {uStar vStar : ℝ} (D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) :
    hyperbolicRDVectorField f g D_u D_v τ_u τ_v A (homogEq uStar vStar) = 0 := by
  ext ((i | i) | (i | i))
  · simp [hyperbolicRDVectorField_def]
  · have hL := congrFun (networkLaplacian_mulVec_const A uStar) i
    simp [hyperbolicRDVectorField_def, hf, hL]
  · simp [hyperbolicRDVectorField_def]
  · have hL := congrFun (networkLaplacian_mulVec_const A vStar) i
    simp [hyperbolicRDVectorField_def, hg, hL]

/-- The isolated `2 × 2` reaction Jacobian `[[f_u, f_v], [g_u, g_v]]` at a homogeneous equilibrium.
-/
def isolatedJacobian (f_u f_v g_u g_v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then f_u else f_v) else (if j = 0 then g_u else g_v)

theorem isolatedJacobian_def (f_u f_v g_u g_v : ℝ) :
    isolatedJacobian f_u f_v g_u g_v =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then f_u else f_v) else (if j = 0 then g_u else g_v) :=
  rfl

@[simp, grind =]
theorem isolatedJacobian_apply (f_u f_v g_u g_v : ℝ) (i j : Fin 2) :
    isolatedJacobian f_u f_v g_u g_v i j =
      if i = 0 then (if j = 0 then f_u else f_v) else (if j = 0 then g_u else g_v) :=
  rfl

/-- Hurwitz stability of the isolated `2 × 2` reaction Jacobian holds if and only if
`trace < 0` and `det > 0`, i.e., `f_u + g_v < 0 ∧ 0 < f_u * g_v - f_v * g_u`. -/
theorem isolatedJacobian_isHurwitzStable_iff (f_u f_v g_u g_v : ℝ) :
    (isolatedJacobian f_u f_v g_u g_v).IsHurwitzStable ↔
      f_u + g_v < 0 ∧ 0 < f_u * g_v - f_v * g_u := by
  have htr : (isolatedJacobian f_u f_v g_u g_v).trace = f_u + g_v := by
    simp [Matrix.trace_fin_two]
  have hdet : (isolatedJacobian f_u f_v g_u g_v).det = f_u * g_v - f_v * g_u := by
    simp [Matrix.det_fin_two]
  have hchar : ∀ z : ℂ,
      Polynomial.aeval z (isolatedJacobian f_u f_v g_u g_v).charpoly =
        ((isolatedJacobian f_u f_v g_u g_v).map Complex.ofReal).charpoly.eval z := fun z ↦ by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
    rfl
  simpa only [Matrix.isHurwitzStable_iff, hchar, htr, hdet] using
    ODE.forall_re_neg_of_charpoly_finTwo_iff (isolatedJacobian f_u f_v g_u g_v)

/-- Full `4|V| × 4|V|` linearization matrix of `hyperbolicRDVectorField` at a homogeneous
equilibrium with reaction partial derivatives `(f_u, f_v, g_u, g_v)`. -/
noncomputable def hyperbolicRDLinearization {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ) :
    Matrix ((V ⊕ V) ⊕ (V ⊕ V)) ((V ⊕ V) ⊕ (V ⊕ V)) ℝ :=
  let L := networkLaplacian A
  let b11 : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
    Matrix.fromBlocks 0 1 (τ_u⁻¹ • (f_u • 1 + D_u • L)) ((-τ_u⁻¹) • 1)
  let b12 : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
    Matrix.fromBlocks 0 0 ((τ_u⁻¹ * f_v) • 1) 0
  let b21 : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
    Matrix.fromBlocks 0 0 ((τ_v⁻¹ * g_u) • 1) 0
  let b22 : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
    Matrix.fromBlocks 0 1 (τ_v⁻¹ • (g_v • 1 + D_v • L)) ((-τ_v⁻¹) • 1)
  Matrix.fromBlocks b11 b12 b21 b22

theorem hyperbolicRDLinearization_def {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ) :
    hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 1 (τ_u⁻¹ • (f_u • 1 + D_u • networkLaplacian A)) ((-τ_u⁻¹) • 1))
        (Matrix.fromBlocks 0 0 ((τ_u⁻¹ * f_v) • 1) 0)
        (Matrix.fromBlocks 0 0 ((τ_v⁻¹ * g_u) • 1) 0)
        (Matrix.fromBlocks 0 1 (τ_v⁻¹ • (g_v • 1 + D_v • networkLaplacian A)) ((-τ_v⁻¹) • 1)) :=
  rfl

/-- Action of `hyperbolicRDLinearization` on a decomposed state `rdState u u' v v'`. -/
theorem hyperbolicRDLinearization_mulVec_rdState {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ) (u u' v v' : V → ℝ) :
    hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A *ᵥ rdState u u' v v' =
      rdState
        u'
        (fun i ↦ τ_u⁻¹ * (-u' i + f_u * u i + f_v * v i +
          D_u * (networkLaplacian A *ᵥ u) i))
        v'
        (fun i ↦ τ_v⁻¹ * (-v' i + g_u * u i + g_v * v i +
          D_v * (networkLaplacian A *ᵥ v) i)) := by
  ext ((i | i) | (i | i))
  · simp [hyperbolicRDLinearization_def, rdState, Matrix.fromBlocks_mulVec]
  · simp [hyperbolicRDLinearization_def, rdState, Matrix.fromBlocks_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec]
    ring
  · simp [hyperbolicRDLinearization_def, rdState, Matrix.fromBlocks_mulVec]
  · simp [hyperbolicRDLinearization_def, rdState, Matrix.fromBlocks_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec]
    ring

/-- **Fréchet differentiability of the hyperbolic reaction-diffusion vector field**: if `f` and `g`
are Fréchet differentiable at `(u*, v*)` with partial derivatives `(f_u, f_v)` and `(g_u, g_v)`,
then `hyperbolicRDVectorField` has Fréchet derivative `hyperbolicRDLinearization` at
`homogEq u* v*`. -/
theorem hasFDerivAt_hyperbolicRDVectorField {V : Type*} [Fintype V] [DecidableEq V]
    {f g : ℝ → ℝ → ℝ} {uStar vStar f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ} {A : Matrix V V ℝ}
    (hfderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (f_u • ContinuousLinearMap.fst ℝ ℝ ℝ + f_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar))
    (hgderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (g_u • ContinuousLinearMap.fst ℝ ℝ ℝ + g_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar)) :
    HasFDerivAt (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A)
      (LinearMap.toContinuousLinearMap
        (hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).mulVecLin)
      (homogEq uStar vStar) := by
  let S := (V ⊕ V) ⊕ (V ⊕ V) → ℝ
  let J := hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A
  let L := networkLaplacian A
  refine hasFDerivAt_pi'.mpr fun k ↦ ?_
  have hcomp_eq : ∀ (k : (V ⊕ V) ⊕ (V ⊕ V))
      (F' : S →L[ℝ] ℝ)
      (hF : HasFDerivAt (fun x : S ↦ hyperbolicRDVectorField f g D_u D_v τ_u τ_v A x k)
        F' (homogEq uStar vStar))
      (heq : ∀ h : S, F' h = (J *ᵥ h) k),
      HasFDerivAt (fun x : S ↦ hyperbolicRDVectorField f g D_u D_v τ_u τ_v A x k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ) k).comp
          (LinearMap.toContinuousLinearMap J.mulVecLin))
        (homogEq uStar vStar) := by
    intro k F' hF heq
    convert hF using 1
    ext h
    exact (heq h).symm
  rcases k with (i | i) | (i | i)
  · refine hcomp_eq _ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inl (Sum.inr i))) ?_ fun h ↦ ?_
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inl (Sum.inr i))).hasFDerivAt
    · have hmul := congrFun (hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v
        τ_u τ_v A (fun j ↦ h (Sum.inl (Sum.inl j))) (fun j ↦ h (Sum.inl (Sum.inr j)))
        (fun j ↦ h (Sum.inr (Sum.inl j))) (fun j ↦ h (Sum.inr (Sum.inr j))))
        (Sum.inl (Sum.inl i))
      rw [rdState_eta] at hmul
      change h (Sum.inl (Sum.inr i)) = (J *ᵥ h) (Sum.inl (Sum.inl i))
      exact hmul.symm
  · let P : S →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inl (Sum.inl i))).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inr (Sum.inl i)))
    have hP0 : P (homogEq uStar vStar) = (uStar, vStar) := rfl
    have hf_comp : HasFDerivAt
        (fun x : S ↦ f (x (Sum.inl (Sum.inl i))) (x (Sum.inr (Sum.inl i))))
        ((f_u • ContinuousLinearMap.fst ℝ ℝ ℝ + f_v • ContinuousLinearMap.snd ℝ ℝ ℝ).comp P)
        (homogEq uStar vStar) :=
      (hP0 ▸ hfderiv).comp (homogEq uStar vStar) P.hasFDerivAt
    have hu'_comp : HasFDerivAt (fun x : S ↦ -x (Sum.inl (Sum.inr i)))
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inl (Sum.inr i)))) (homogEq uStar vStar) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inl (Sum.inr i))).hasFDerivAt.neg
    let Lu_lin : S →L[ℝ] ℝ :=
      D_u • ∑ j : V, L i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inl (Sum.inl j))
    have hLu_comp : HasFDerivAt
        (fun x : S ↦ D_u * (L *ᵥ (fun j ↦ x (Sum.inl (Sum.inl j)))) i)
        Lu_lin (homogEq uStar vStar) := by
      have hfn : (fun x : S ↦ D_u * (L *ᵥ (fun j ↦ x (Sum.inl (Sum.inl j)))) i) = Lu_lin := by
        ext x
        simp [Lu_lin, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rfl
      rw [hfn]
      exact Lu_lin.hasFDerivAt
    have htot := ((hu'_comp.add hf_comp).add hLu_comp).const_mul τ_u⁻¹
    refine hcomp_eq _ _ htot fun h ↦ ?_
    have hmul := congrFun (hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v
      τ_u τ_v A (fun j ↦ h (Sum.inl (Sum.inl j))) (fun j ↦ h (Sum.inl (Sum.inr j)))
      (fun j ↦ h (Sum.inr (Sum.inl j))) (fun j ↦ h (Sum.inr (Sum.inr j))))
      (Sum.inl (Sum.inr i))
    rw [rdState_eta] at hmul
    change _ = (J *ᵥ h) (Sum.inl (Sum.inr i))
    rw [hmul]
    simp only [rdState_inl_inr, smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      sum_apply, smul_eq_mul, Lu_lin, P]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, L]
    change τ_u⁻¹ * (-h (Sum.inl (Sum.inr i)) + (f_u * h (Sum.inl (Sum.inl i)) +
        f_v * h (Sum.inr (Sum.inl i))) +
        ∑ x, D_u * (networkLaplacian A i x * h (Sum.inl (Sum.inl x)))) =
      τ_u⁻¹ * (-h (Sum.inl (Sum.inr i)) + f_u * h (Sum.inl (Sum.inl i)) +
        f_v * h (Sum.inr (Sum.inl i)) +
        ∑ x, D_u * (networkLaplacian A i x * h (Sum.inl (Sum.inl x))))
    ring
  · refine hcomp_eq _ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inr (Sum.inr i))) ?_ fun h ↦ ?_
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inr (Sum.inr i))).hasFDerivAt
    · have hmul := congrFun (hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v
        τ_u τ_v A (fun j ↦ h (Sum.inl (Sum.inl j))) (fun j ↦ h (Sum.inl (Sum.inr j)))
        (fun j ↦ h (Sum.inr (Sum.inl j))) (fun j ↦ h (Sum.inr (Sum.inr j))))
        (Sum.inr (Sum.inl i))
      rw [rdState_eta] at hmul
      change h (Sum.inr (Sum.inr i)) = (J *ᵥ h) (Sum.inr (Sum.inl i))
      exact hmul.symm
  · let P : S →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inl (Sum.inl i))).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inr (Sum.inl i)))
    have hP0 : P (homogEq uStar vStar) = (uStar, vStar) := rfl
    have hg_comp : HasFDerivAt
        (fun x : S ↦ g (x (Sum.inl (Sum.inl i))) (x (Sum.inr (Sum.inl i))))
        ((g_u • ContinuousLinearMap.fst ℝ ℝ ℝ + g_v • ContinuousLinearMap.snd ℝ ℝ ℝ).comp P)
        (homogEq uStar vStar) :=
      (hP0 ▸ hgderiv).comp (homogEq uStar vStar) P.hasFDerivAt
    have hv'_comp : HasFDerivAt (fun x : S ↦ -x (Sum.inr (Sum.inr i)))
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inr (Sum.inr i)))) (homogEq uStar vStar) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
        (Sum.inr (Sum.inr i))).hasFDerivAt.neg
    let Lv_lin : S →L[ℝ] ℝ :=
      D_v • ∑ j : V, L i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V ⊕ V) ⊕ (V ⊕ V) ↦ ℝ)
          (Sum.inr (Sum.inl j))
    have hLv_comp : HasFDerivAt
        (fun x : S ↦ D_v * (L *ᵥ (fun j ↦ x (Sum.inr (Sum.inl j)))) i)
        Lv_lin (homogEq uStar vStar) := by
      have hfn : (fun x : S ↦ D_v * (L *ᵥ (fun j ↦ x (Sum.inr (Sum.inl j)))) i) = Lv_lin := by
        ext x
        simp [Lv_lin, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rfl
      rw [hfn]
      exact Lv_lin.hasFDerivAt
    have htot := ((hv'_comp.add hg_comp).add hLv_comp).const_mul τ_v⁻¹
    refine hcomp_eq _ _ htot fun h ↦ ?_
    have hmul := congrFun (hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v
      τ_u τ_v A (fun j ↦ h (Sum.inl (Sum.inl j))) (fun j ↦ h (Sum.inl (Sum.inr j)))
      (fun j ↦ h (Sum.inr (Sum.inl j))) (fun j ↦ h (Sum.inr (Sum.inr j))))
      (Sum.inr (Sum.inr i))
    rw [rdState_eta] at hmul
    change _ = (J *ᵥ h) (Sum.inr (Sum.inr i))
    rw [hmul]
    simp only [rdState_inr_inr, smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      sum_apply, smul_eq_mul, Lv_lin, P]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, L]
    change τ_v⁻¹ * (-h (Sum.inr (Sum.inr i)) + (g_u * h (Sum.inl (Sum.inl i)) +
        g_v * h (Sum.inr (Sum.inl i))) +
        ∑ x, D_v * (networkLaplacian A i x * h (Sum.inr (Sum.inl x)))) =
      τ_v⁻¹ * (-h (Sum.inr (Sum.inr i)) + g_u * h (Sum.inl (Sum.inl i)) +
        g_v * h (Sum.inr (Sum.inl i)) +
        ∑ x, D_v * (networkLaplacian A i x * h (Sum.inr (Sum.inl x))))
    ring

end HyperbolicRDSystem

/-! ### 3. Mode Characteristic Polynomial and Spectral Mode Reduction -/

section ModeCharacteristicPolynomial

/-- Mode `2 × 2` dispersion-relation matrix associated to Laplacian eigenvalue `Λ` and growth
rate `μ`. -/
noncomputable def modeDetMatrix (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ μ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then (τ_u : ℂ) * μ ^ 2 + μ - (f_u : ℂ) - (D_u : ℂ) * Λ else -(f_v : ℂ))
    else
      (if j = 0 then -(g_u : ℂ) else (τ_v : ℂ) * μ ^ 2 + μ - (g_v : ℂ) - (D_v : ℂ) * Λ)

theorem modeDetMatrix_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ μ : ℂ) :
    modeDetMatrix f_u f_v g_u g_v D_u D_v τ_u τ_v Λ μ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then (τ_u : ℂ) * μ ^ 2 + μ - (f_u : ℂ) - (D_u : ℂ) * Λ else -(f_v : ℂ))
        else
          (if j = 0 then -(g_u : ℂ) else (τ_v : ℂ) * μ ^ 2 + μ - (g_v : ℂ) - (D_v : ℂ) * Λ) :=
  rfl

@[simp, grind =]
theorem modeDetMatrix_apply (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ μ : ℂ) (i j : Fin 2) :
    modeDetMatrix f_u f_v g_u g_v D_u D_v τ_u τ_v Λ μ i j =
      if i = 0 then
        (if j = 0 then (τ_u : ℂ) * μ ^ 2 + μ - (f_u : ℂ) - (D_u : ℂ) * Λ else -(f_v : ℂ))
      else
        (if j = 0 then -(g_u : ℂ) else (τ_v : ℂ) * μ ^ 2 + μ - (g_v : ℂ) - (D_v : ℂ) * Λ) :=
  rfl

/-- Unnormalized mode dispersion determinant polynomial in `λ`. -/
noncomputable def modeDetPoly (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℂ[X] :=
  (C (τ_u : ℂ) * X ^ 2 + X - C ((f_u : ℂ) + (D_u : ℂ) * Λ)) *
    (C (τ_v : ℂ) * X ^ 2 + X - C ((g_v : ℂ) + (D_v : ℂ) * Λ)) -
    C ((f_v : ℂ) * (g_u : ℂ))

theorem modeDetPoly_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeDetPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (C (τ_u : ℂ) * X ^ 2 + X - C ((f_u : ℂ) + (D_u : ℂ) * Λ)) *
        (C (τ_v : ℂ) * X ^ 2 + X - C ((g_v : ℂ) + (D_v : ℂ) * Λ)) -
        C ((f_v : ℂ) * (g_u : ℂ)) :=
  rfl

/-- Evaluating `modeDetPoly` at `μ` yields `(modeDetMatrix ... Λ μ).det`. -/
@[simp, grind =]
theorem eval_modeDetPoly (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ μ : ℂ) :
    (modeDetPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ =
      (modeDetMatrix f_u f_v g_u g_v D_u D_v τ_u τ_v Λ μ).det := by
  simp only [modeDetPoly_def, Matrix.det_fin_two, modeDetMatrix_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  ring

/-- Real part `a₁` of the `λ³` coefficient in the monic mode polynomial. -/
noncomputable def coeffA1 (τ_u τ_v : ℝ) : ℝ := (τ_u * τ_v)⁻¹ * (τ_u + τ_v)

/-- Imaginary part `b₁ = 0` of the `λ³` coefficient in the monic mode polynomial. -/
def coeffB1 : ℝ := 0

/-- Real part `a₂` of the `λ²` coefficient in the monic mode polynomial. -/
noncomputable def coeffA2 (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * (1 - g_v * τ_u - f_u * τ_v - (τ_u * D_v + τ_v * D_u) * Λ.re)

/-- Imaginary part `b₂` of the `λ²` coefficient in the monic mode polynomial. -/
noncomputable def coeffB2 (D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * (-Λ.im * (τ_u * D_v + τ_v * D_u))

/-- Repaired real part `a₃` of the `λ¹` coefficient in the monic mode polynomial. -/
noncomputable def coeffA3 (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * (-g_v - f_u - (D_u + D_v) * Λ.re)

/-- Imaginary part `b₃` of the `λ¹` coefficient in the monic mode polynomial. -/
noncomputable def coeffB3 (D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * (-Λ.im * (D_u + D_v))

/-- Repaired real part `a₄` of the constant term in the monic mode polynomial. -/
noncomputable def coeffA4 (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * ((f_u * D_v + g_v * D_u) * Λ.re + f_u * g_v - f_v * g_u +
    D_u * D_v * (Λ.re ^ 2 - Λ.im ^ 2))

/-- Repaired imaginary part `b₄` of the constant term in the monic mode polynomial. -/
noncomputable def coeffB4 (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℝ :=
  (τ_u * τ_v)⁻¹ * ((g_v * D_u + f_u * D_v) * Λ.im + 2 * D_u * D_v * Λ.re * Λ.im)

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (τ_u τ_v : ℝ) :
    coeffA1 τ_u τ_v = (τ_u * τ_v)⁻¹ * (τ_u + τ_v) := rfl

/-- Definitional unfolding of `coeffB1`. -/
theorem coeffB1_def : coeffB1 = 0 := rfl

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffA2 f_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * (1 - g_v * τ_u - f_u * τ_v - (τ_u * D_v + τ_v * D_u) * Λ.re) := rfl

/-- Definitional unfolding of `coeffB2`. -/
theorem coeffB2_def (D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffB2 D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * (-Λ.im * (τ_u * D_v + τ_v * D_u)) := rfl

/-- Definitional unfolding of `coeffA3`. -/
theorem coeffA3_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffA3 f_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * (-g_v - f_u - (D_u + D_v) * Λ.re) := rfl

/-- Definitional unfolding of `coeffB3`. -/
theorem coeffB3_def (D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffB3 D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * (-Λ.im * (D_u + D_v)) := rfl

/-- Definitional unfolding of `coeffA4`. -/
theorem coeffA4_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * ((f_u * D_v + g_v * D_u) * Λ.re + f_u * g_v - f_v * g_u +
        D_u * D_v * (Λ.re ^ 2 - Λ.im ^ 2)) := rfl

/-- Definitional unfolding of `coeffB4`. -/
theorem coeffB4_def (f_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    coeffB4 f_u g_v D_u D_v τ_u τ_v Λ =
      (τ_u * τ_v)⁻¹ * ((g_v * D_u + f_u * D_v) * Λ.im + 2 * D_u * D_v * Λ.re * Λ.im) := rfl

/-- Monic quartic complex mode characteristic polynomial
`λ⁴ + ∑_{j=1}^4 (a_j + i b_j) λ^{4 - j}` associated to Laplacian eigenvalue `Λ`. -/
noncomputable def modeMainPoly (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) : ℂ[X] :=
  X ^ 4 +
    C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
    C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
      Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
    C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
      Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
    C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
      Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ))

theorem modeMainPoly_def (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      X ^ 4 +
        C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
        C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
        C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
        C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ)) :=
  rfl

@[simp, grind =]
theorem eval_modeMainPoly (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ μ : ℂ) :
    (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ =
      μ ^ 4 +
        ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * μ ^ 3 +
        ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * μ ^ 2 +
        ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * μ +
        ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
          Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ)) := by
  simp [modeMainPoly_def]

/-- `modeMainPoly` has degree `4`. -/
theorem modeMainPoly_natDegree (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).natDegree = 4 := by
  have hlow : (C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
      C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
      C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
      C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ))).natDegree <
      (X ^ 4 : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    compute_degree!
  have hp : modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      X ^ 4 +
        (C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
          C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
          C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
          C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ))) := by
    rw [modeMainPoly_def]
    ring
  rw [hp, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- `modeMainPoly` is monic and hence nonzero. -/
theorem modeMainPoly_monic (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).Monic := by
  have hlow : (C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
      C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
      C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
      C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
        Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ))).degree <
      (X ^ 4 : ℂ[X]).degree := by
    rw [degree_X_pow]
    compute_degree!
  have hp : modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      (C ((coeffA1 τ_u τ_v : ℂ) + Complex.I * (coeffB1 : ℂ)) * X ^ 3 +
          C ((coeffA2 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB2 D_u D_v τ_u τ_v Λ : ℂ)) * X ^ 2 +
          C ((coeffA3 f_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB3 D_u D_v τ_u τ_v Λ : ℂ)) * X +
          C ((coeffA4 f_u f_v g_u g_v D_u D_v τ_u τ_v Λ : ℂ) +
            Complex.I * (coeffB4 f_u g_v D_u D_v τ_u τ_v Λ : ℂ))) + X ^ 4 := by
    rw [modeMainPoly_def]
    ring
  rw [hp]
  exact (monic_X_pow 4).add_of_right hlow

/-- `modeMainPoly` is nonzero. -/
theorem modeMainPoly_ne_zero (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (Λ : ℂ) :
    modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ ≠ 0 :=
  (modeMainPoly_monic f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).ne_zero

/-- **Exact dispersion-polynomial identity**: for `τ_u ≠ 0` and `τ_v ≠ 0`, normalizing the
determinant of `modeDetMatrix` by `(τ_u * τ_v)⁻¹` yields `(modeMainPoly ... Λ).eval μ`. -/
theorem det_modeDetMatrix_eq (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ μ : ℂ) :
    ((τ_u * τ_v : ℝ) : ℂ)⁻¹ * (modeDetMatrix f_u f_v g_u g_v D_u D_v τ_u τ_v Λ μ).det =
      (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ := by
  have hΛ : Λ = (Λ.re : ℂ) + (Λ.im : ℂ) * Complex.I := (Complex.re_add_im Λ).symm
  have hτuC : (τ_u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτu
  have hτvC : (τ_v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτv
  rw [eval_modeMainPoly, coeffA1_def, coeffB1_def, coeffA2_def, coeffB2_def, coeffA3_def,
    coeffB3_def, coeffA4_def, coeffB4_def]
  simp only [Matrix.det_fin_two, modeDetMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  conv_lhs => rw [hΛ]
  push_cast
  field_simp [hτuC, hτvC]
  linear_combination (D_u : ℂ) * (D_v : ℂ) * (Λ.im : ℂ) ^ 2 * Complex.I_sq

/-- Polynomial identity relating `modeMainPoly` and `modeDetPoly` when `τ_u ≠ 0` and `τ_v ≠ 0`.
-/
theorem modeMainPoly_eq_C_mul_modeDetPoly (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ : ℂ) :
    modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ =
      C (((τ_u * τ_v : ℝ) : ℂ)⁻¹) * modeDetPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ := by
  refine Polynomial.funext fun μ ↦ ?_
  rw [eval_mul, eval_C, eval_modeDetPoly, det_modeDetMatrix_eq f_u f_v g_u g_v D_u D_v hτu hτv]

/-- Root equivalence between `modeMainPoly` and `modeDetPoly` when `τ_u ≠ 0` and `τ_v ≠ 0`. -/
theorem eval_modeMainPoly_eq_zero_iff (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ}
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0) (Λ μ : ℂ) :
    (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ = 0 ↔
      (modeDetPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ = 0 := by
  rw [modeMainPoly_eq_C_mul_modeDetPoly f_u f_v g_u g_v D_u D_v hτu hτv Λ, eval_mul, eval_C,
    mul_eq_zero]
  have hinv : (((τ_u * τ_v : ℝ) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hτu hτv))
  simp only [hinv, false_or]

end ModeCharacteristicPolynomial

section SpectralModeReduction

private lemma hyperbolicRDLinearization_map_mulVec_rdState {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v τ_u τ_v : ℝ) (A : Matrix V V ℝ) (u u' v v' : V → ℂ) :
    ((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).map (algebraMap ℝ ℂ)) *ᵥ
        rdState u u' v v' =
      rdState
        u'
        (fun i ↦ (τ_u : ℂ)⁻¹ * (-u' i + (f_u : ℂ) * u i + (f_v : ℂ) * v i +
          (D_u : ℂ) * ((networkLaplacian A).map (algebraMap ℝ ℂ) *ᵥ u) i))
        v'
        (fun i ↦ (τ_v : ℂ)⁻¹ * (-v' i + (g_u : ℂ) * u i + (g_v : ℂ) * v i +
          (D_v : ℂ) * ((networkLaplacian A).map (algebraMap ℝ ℂ) *ᵥ v) i)) := by
  let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hreal : ∀ (x : (V ⊕ V) ⊕ (V ⊕ V) → ℂ) (k : (V ⊕ V) ⊕ (V ⊕ V)),
      ((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).map fC *ᵥ x) k =
        Complex.ofReal (((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A) *ᵥ
          fun j ↦ (x j).re) k) +
          Complex.I * Complex.ofReal
            (((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A) *ᵥ
              fun j ↦ (x j).im) k) := by
    intro x k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, fC, Complex.coe_algebraMap]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    · simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
  have hLreal : ∀ (w : V → ℂ) (i : V),
      ((networkLaplacian A).map fC *ᵥ w) i =
        Complex.ofReal ((networkLaplacian A *ᵥ fun j ↦ (w j).re) i) +
          Complex.I * Complex.ofReal ((networkLaplacian A *ᵥ fun j ↦ (w j).im) i) := by
    intro w i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, fC, Complex.coe_algebraMap]
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    · simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
  have hre : rdState (fun j ↦ (u j).re) (fun j ↦ (u' j).re) (fun j ↦ (v j).re)
      (fun j ↦ (v' j).re) = fun j ↦ (rdState u u' v v' j).re := by
    ext ((i | i) | (i | i)) <;> rfl
  have him : rdState (fun j ↦ (u j).im) (fun j ↦ (u' j).im) (fun j ↦ (v j).im)
      (fun j ↦ (v' j).im) = fun j ↦ (rdState u u' v v' j).im := by
    ext ((i | i) | (i | i)) <;> rfl
  have hmre := hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v τ_u τ_v A
    (fun j ↦ (u j).re) (fun j ↦ (u' j).re) (fun j ↦ (v j).re) (fun j ↦ (v' j).re)
  have hmim := hyperbolicRDLinearization_mulVec_rdState f_u f_v g_u g_v D_u D_v τ_u τ_v A
    (fun j ↦ (u j).im) (fun j ↦ (u' j).im) (fun j ↦ (v j).im) (fun j ↦ (v' j).im)
  rw [hre] at hmre
  rw [him] at hmim
  ext ((i | i) | (i | i))
  · rw [hreal, hmre, hmim]
    apply Complex.ext <;> simp
  · rw [hreal, hmre, hmim]
    change _ = (τ_u : ℂ)⁻¹ * (-u' i + (f_u : ℂ) * u i + (f_v : ℂ) * v i +
      (D_u : ℂ) * ((networkLaplacian A).map fC *ᵥ u) i)
    rw [hLreal u i]
    apply Complex.ext <;> simp
  · rw [hreal, hmre, hmim]
    apply Complex.ext <;> simp
  · rw [hreal, hmre, hmim]
    change _ = (τ_v : ℂ)⁻¹ * (-v' i + (g_u : ℂ) * u i + (g_v : ℂ) * v i +
      (D_v : ℂ) * ((networkLaplacian A).map fC *ᵥ v) i)
    rw [hLreal v i]
    apply Complex.ext <;> simp

private lemma exists_eigenvector_of_list_prod_mulVec_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℂ) :
    ∀ (s : List ℂ) (x : V → ℂ), x ≠ 0 →
      (s.map fun r ↦ M - r • (1 : Matrix V V ℂ)).prod *ᵥ x = 0 →
      ∃ r ∈ s, ∃ y : V → ℂ, y ≠ 0 ∧ M *ᵥ y = r • y := by
  intro s
  induction s with
  | nil =>
    intro x hx hprod
    simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec] at hprod
    exact (hx hprod).elim
  | cons r s ih =>
    intro x hx hprod
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec] at hprod
    set y : V → ℂ := (s.map fun a ↦ M - a • (1 : Matrix V V ℂ)).prod *ᵥ x
    by_cases hy : y = 0
    · obtain ⟨a, ha, z, hz, hmz⟩ := ih x hx hy
      exact ⟨a, List.mem_cons_of_mem r ha, z, hz, hmz⟩
    · refine ⟨r, List.mem_cons_self, y, hy, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hprod
      exact hprod

private lemma exists_root_and_eigenvalue_of_aeval_mulVec_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℂ) (P : ℂ[X]) {x : V → ℂ} (hx : x ≠ 0)
    (hPx : Polynomial.aeval M P *ᵥ x = 0) :
    ∃ Λ : ℂ, M.charpoly.eval Λ = 0 ∧ P.eval Λ = 0 := by
  by_cases hP0 : P = 0
  · obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
    have : Nonempty V := ⟨i₀⟩
    have hdeg : M.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim]
      exact_mod_cast Fintype.card_pos.ne'
    obtain ⟨Λ, hΛ⟩ := (IsAlgClosed.splits M.charpoly).exists_eval_eq_zero hdeg
    exact ⟨Λ, hΛ, by simp [hP0]⟩
  · have hprod := (IsAlgClosed.splits P).eq_prod_roots
    obtain ⟨L, hL⟩ := Quotient.exists_rep P.roots
    have hL_eq : P.roots = (L : Multiset ℂ) := hL.symm
    have hlist_aeval : ∀ l : List ℂ,
        Polynomial.aeval M (l.map fun a ↦ X - C a).prod =
          (l.map fun a ↦ M - a • (1 : Matrix V V ℂ)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.prod_cons, map_mul, Polynomial.aeval_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ihl]
    have hmap : Polynomial.aeval M P =
        P.leadingCoeff • (L.map fun a ↦ M - a • (1 : Matrix V V ℂ)).prod := by
      conv_lhs => rw [hprod, hL_eq]
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
        one_mul]
      congr 1
      change Polynomial.aeval M (Multiset.map (fun a ↦ X - C a) (L : Multiset ℂ)).prod = _
      rw [Multiset.map_coe, Multiset.prod_coe, hlist_aeval]
    rw [hmap, Matrix.smul_mulVec, smul_eq_zero] at hPx
    have hmul0 : (L.map fun a ↦ M - a • (1 : Matrix V V ℂ)).prod *ᵥ x = 0 :=
      hPx.resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    obtain ⟨Λ, hΛ_mem, y, hy, hMy⟩ := exists_eigenvector_of_list_prod_mulVec_eq_zero M L
      x hx hmul0
    have hchar : M.charpoly.eval Λ = 0 := by
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨y, hy, ?_⟩
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, hMy]
    have hΛ_roots : Λ ∈ P.roots := by
      rw [hL_eq]
      exact Multiset.mem_coe.mpr hΛ_mem
    exact ⟨Λ, hchar, Polynomial.isRoot_of_mem_roots hΛ_roots⟩

/-- **Exact Spectral Mode Reduction Theorem (eigenvalue equivalence)**: for `τ_u ≠ 0` and
`τ_v ≠ 0`, `μ : ℂ` is an eigenvalue of the `4|V| × 4|V|` linearization matrix
`hyperbolicRDLinearization` if and only if there exists a complex eigenvalue `Λ` of
`networkLaplacian A` such that `(modeMainPoly ... Λ).eval μ = 0`. -/
theorem hyperbolicRDLinearization_eigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ} (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0)
    (A : Matrix V V ℝ) (μ : ℂ) :
    (∃ w : (V ⊕ V) ⊕ (V ⊕ V) → ℂ, w ≠ 0 ∧
      ((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).map
        (algebraMap ℝ ℂ)) *ᵥ w = μ • w) ↔
      ∃ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 ∧
        (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ = 0 := by
  let L_C : Matrix V V ℂ := (networkLaplacian A).map (algebraMap ℝ ℂ)
  let p₁ : ℂ := (τ_u : ℂ) * μ ^ 2 + μ - (f_u : ℂ)
  let p₂ : ℂ := (τ_v : ℂ) * μ ^ 2 + μ - (g_v : ℂ)
  let A₁ : Matrix V V ℂ := p₁ • (1 : Matrix V V ℂ) - (D_u : ℂ) • L_C
  let A₂ : Matrix V V ℂ := p₂ • (1 : Matrix V V ℂ) - (D_v : ℂ) • L_C
  let P : ℂ[X] := (C p₁ - C (D_u : ℂ) * X) * (C p₂ - C (D_v : ℂ) * X) -
    C ((f_v : ℂ) * (g_u : ℂ))
  have hτuC : (τ_u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτu
  have hτvC : (τ_v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτv
  have hP_eval : ∀ Λ : ℂ, P.eval Λ = (modeDetPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).eval μ := by
    intro Λ
    simp only [P, p₁, p₂, modeDetPoly_def, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
    ring
  have hP_aeval : Polynomial.aeval L_C P =
      A₁ * A₂ - ((f_v : ℂ) * (g_u : ℂ)) • (1 : Matrix V V ℂ) := by
    simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, A₁, A₂]
    rw [smul_smul]
  have hcomm : A₁ * A₂ = A₂ * A₁ := by
    have h1 : A₁ = Polynomial.aeval L_C (C p₁ - C (D_u : ℂ) * X) := by
      simp [A₁, Algebra.algebraMap_eq_smul_one]
    have h2 : A₂ = Polynomial.aeval L_C (C p₂ - C (D_v : ℂ) * X) := by
      simp [A₂, Algebra.algebraMap_eq_smul_one]
    rw [h1, h2, ← map_mul, ← map_mul, mul_comm]
  have hsys_iff : ∀ (u v : V → ℂ),
      ((hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).map (algebraMap ℝ ℂ)) *ᵥ
          rdState u (μ • u) v (μ • v) = μ • rdState u (μ • u) v (μ • v) ↔
        A₁ *ᵥ u = (f_v : ℂ) • v ∧ A₂ *ᵥ v = (g_u : ℂ) • u := by
    intro u v
    rw [hyperbolicRDLinearization_map_mulVec_rdState]
    have hsmul_rd : μ • rdState u (μ • u) v (μ • v) =
        rdState (μ • u) (μ • (μ • u)) (μ • v) (μ • (μ • v)) := by
      ext ((i | i) | (i | i)) <;> rfl
    rw [hsmul_rd]
    constructor
    · intro h
      constructor
      · ext i
        have hi := congrFun h (Sum.inl (Sum.inr i))
        simp only [rdState_inl_inr, Pi.smul_apply, smul_eq_mul] at hi
        have hclear := congrArg ((τ_u : ℂ) * ·) hi
        simp only [← mul_assoc, mul_inv_cancel₀ hτuC, one_mul] at hclear
        simp only [A₁, p₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_C]
        linear_combination -hclear
      · ext i
        have hi := congrFun h (Sum.inr (Sum.inr i))
        simp only [rdState_inr_inr, Pi.smul_apply, smul_eq_mul] at hi
        have hclear := congrArg ((τ_v : ℂ) * ·) hi
        simp only [← mul_assoc, mul_inv_cancel₀ hτvC, one_mul] at hclear
        simp only [A₂, p₂, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_C]
        linear_combination -hclear
    · rintro ⟨h1, h2⟩
      ext ((i | i) | (i | i))
      · rfl
      · have hi := congrFun h1 i
        simp only [A₁, p₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_C] at hi
        simp only [rdState_inl_inr, Pi.smul_apply, smul_eq_mul]
        field_simp [hτuC]
        linear_combination -hi
      · rfl
      · have hi := congrFun h2 i
        simp only [A₂, p₂, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, L_C] at hi
        simp only [rdState_inr_inr, Pi.smul_apply, smul_eq_mul]
        field_simp [hτvC]
        linear_combination -hi
  constructor
  · rintro ⟨w, hw_ne, hw_eig⟩
    set u : V → ℂ := fun i ↦ w (Sum.inl (Sum.inl i))
    set u' : V → ℂ := fun i ↦ w (Sum.inl (Sum.inr i))
    set v : V → ℂ := fun i ↦ w (Sum.inr (Sum.inl i))
    set v' : V → ℂ := fun i ↦ w (Sum.inr (Sum.inr i))
    have hw_eig_rd := hw_eig
    rw [← rdState_eta w, hyperbolicRDLinearization_map_mulVec_rdState] at hw_eig_rd
    have hu'_eq : u' = μ • u := by
      ext i
      simpa [u, u'] using congrFun hw_eig_rd (Sum.inl (Sum.inl i))
    have hv'_eq : v' = μ • v := by
      ext i
      simpa [v, v'] using congrFun hw_eig_rd (Sum.inr (Sum.inl i))
    have hw_rd : w = rdState u (μ • u) v (μ • v) := by
      calc w = rdState u u' v v' := (rdState_eta w).symm
        _ = rdState u (μ • u) v (μ • v) := by rw [hu'_eq, hv'_eq]
    have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra huv
      push Not at huv
      apply hw_ne
      rw [hw_rd, huv.1, huv.2, smul_zero]
      ext ((i | i) | (i | i)) <;> rfl
    rw [hw_rd] at hw_eig
    obtain ⟨hA1u, hA2v⟩ := (hsys_iff u v).mp hw_eig
    have hPu : Polynomial.aeval L_C P *ᵥ u = 0 := by
      rw [hP_aeval, Matrix.sub_mulVec, hcomm, ← Matrix.mulVec_mulVec, hA1u,
        Matrix.mulVec_smul, hA2v, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
        mul_comm (f_v : ℂ) (g_u : ℂ), sub_self]
    have hPv : Polynomial.aeval L_C P *ᵥ v = 0 := by
      rw [hP_aeval, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hA2v,
        Matrix.mulVec_smul, hA1u, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
        mul_comm (g_u : ℂ) (f_v : ℂ), sub_self]
    have hex : ∃ x : V → ℂ, x ≠ 0 ∧ Polynomial.aeval L_C P *ᵥ x = 0 :=
      huv_ne.elim (fun hu ↦ ⟨u, hu, hPu⟩) (fun hv ↦ ⟨v, hv, hPv⟩)
    obtain ⟨x, hx_ne, hPx⟩ := hex
    obtain ⟨Λ, hΛ_char, hΛ_P⟩ := exists_root_and_eigenvalue_of_aeval_mulVec_eq_zero L_C P hx_ne hPx
    refine ⟨Λ, ?_, ?_⟩
    · rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact hΛ_char
    · rw [eval_modeMainPoly_eq_zero_iff f_u f_v g_u g_v D_u D_v hτu hτv, ← hP_eval]
      exact hΛ_P
  · rintro ⟨Λ, hΛ, hμ⟩
    rw [eval_modeMainPoly_eq_zero_iff f_u f_v g_u g_v D_u D_v hτu hτv, ← hP_eval] at hμ
    obtain ⟨φ, hφ_ne, hLφ⟩ :=
      (aeval_charpoly_iff_exists_mulVec_eq_smul (networkLaplacian A) Λ).mp hΛ
    let M2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then p₁ - (D_u : ℂ) * Λ else -(f_v : ℂ))
        else (if j = 0 then -(g_u : ℂ) else p₂ - (D_v : ℂ) * Λ)
    have hM2_det : M2.det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [M2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      simpa [P] using hμ
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM2_det
    let α : ℂ := c 0
    let β : ℂ := c 1
    have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      apply hc_ne
      ext i
      fin_cases i <;> simp [α, β, h.1, h.2]
    have hM0 : (p₁ - (D_u : ℂ) * Λ) * α = (f_v : ℂ) * β := by
      have h0 := congrFun hc_mul 0
      simp only [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, Pi.zero_apply] at h0
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h10, ↓reduceIte] at h0
      linear_combination h0
    have hM1 : (p₂ - (D_v : ℂ) * Λ) * β = (g_u : ℂ) * α := by
      have h1 := congrFun hc_mul 1
      simp only [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        one_ne_zero, ↓reduceIte, Pi.zero_apply] at h1
      linear_combination h1
    let u : V → ℂ := α • φ
    let v : V → ℂ := β • φ
    have hA1u : A₁ *ᵥ u = (f_v : ℂ) • v := by
      simp only [A₁, u, v, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, smul_smul]
      rw [hLφ]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (φ i) * hM0
    have hA2v : A₂ *ᵥ v = (g_u : ℂ) • u := by
      simp only [A₂, u, v, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, smul_smul]
      rw [hLφ]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (φ i) * hM1
    refine ⟨rdState u (μ • u) v (μ • v), ?_, (hsys_iff u v).mpr ⟨hA1u, hA2v⟩⟩
    intro h0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hφ_ne
    rcases hαβ_ne with hα | hβ
    · have h0u := congrFun h0 (Sum.inl (Sum.inl i₀))
      simp [u, α] at h0u
      exact h0u.elim (fun h ↦ hα h) (fun h ↦ hi₀ h)
    · have h0v := congrFun h0 (Sum.inr (Sum.inl i₀))
      simp [v, β] at h0v
      exact h0v.elim (fun h ↦ hβ h) (fun h ↦ hi₀ h)

/-- **Exact Spectral Mode Reduction Theorem (Hurwitz stability equivalence)**: for `τ_u ≠ 0`
and `τ_v ≠ 0`, the `4|V| × 4|V|` linearization matrix `hyperbolicRDLinearization` is Hurwitz
stable if and only if for every complex eigenvalue `Λ` of `networkLaplacian A`, the quartic mode
polynomial `modeMainPoly ... Λ` is complex Hurwitz stable. -/
theorem isHurwitzStable_hyperbolicRDLinearization_iff {V : Type*} [Fintype V] [DecidableEq V]
    (f_u f_v g_u g_v D_u D_v : ℝ) {τ_u τ_v : ℝ} (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0)
    (A : Matrix V V ℝ) :
    (hyperbolicRDLinearization f_u f_v g_u g_v D_u D_v τ_u τ_v A).IsHurwitzStable ↔
      ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 →
        (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).IsComplexHurwitz := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h Λ hΛ
    rw [Polynomial.isComplexHurwitz_iff]
    refine ⟨modeMainPoly_ne_zero f_u f_v g_u g_v D_u D_v τ_u τ_v Λ, fun μ hμ ↦ ?_⟩
    obtain ⟨w, hw_ne, hw_eig⟩ := (hyperbolicRDLinearization_eigenvalue_iff f_u f_v g_u g_v D_u D_v
      hτu hτv A μ).mpr ⟨Λ, hΛ, hμ⟩
    exact h μ w hw_ne hw_eig
  · intro h μ w hw_ne hw_eig
    obtain ⟨Λ, hΛ, hμ⟩ := (hyperbolicRDLinearization_eigenvalue_iff f_u f_v g_u g_v D_u D_v
      hτu hτv A μ).mp ⟨w, hw_ne, hw_eig⟩
    exact (h Λ hΛ).re_neg_of_isRoot hμ

/-- **Nonlinear local exponential stability for hyperbolic reaction-diffusion systems**: if
`(u*, v*)` is a homogeneous equilibrium (`f u* v* = 0`, `g u* v* = 0`) where `f` and `g` are
Fréchet differentiable with Jacobian `(f_u, f_v; g_u, g_v)`, `τ_u ≠ 0`, `τ_v ≠ 0`, and every
Laplacian mode polynomial `modeMainPoly ... Λ` is complex Hurwitz stable, then every solution of
the nonlinear system `hyperbolicRDVectorField` starting sufficiently close to `homogEq u* v*`
remains in the `r`-ball and decays exponentially to `homogEq u* v*`. -/
theorem exists_ball_localExpDecay_hyperbolicRD {V : Type*} [Fintype V] [DecidableEq V]
    {f g : ℝ → ℝ → ℝ} {uStar vStar f_u f_v g_u g_v D_u D_v τ_u τ_v r : ℝ}
    {A : Matrix V V ℝ} (hr : 0 < r) (hf0 : f uStar vStar = 0) (hg0 : g uStar vStar = 0)
    (hfderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (f_u • ContinuousLinearMap.fst ℝ ℝ ℝ + f_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar))
    (hgderiv : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (g_u • ContinuousLinearMap.fst ℝ ℝ ℝ + g_v • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (uStar, vStar))
    (hτu : τ_u ≠ 0) (hτv : τ_v ≠ 0)
    (hmodes : ∀ Λ : ℂ, Polynomial.aeval Λ (networkLaplacian A).charpoly = 0 →
      (modeMainPoly f_u f_v g_u g_v D_u D_v τ_u τ_v Λ).IsComplexHurwitz) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → (V ⊕ V) ⊕ (V ⊕ V) → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (hyperbolicRDVectorField f g D_u D_v τ_u τ_v A (x t)) (Set.Ici 0) t) →
        ‖x 0 - homogEq uStar vStar‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - homogEq uStar vStar‖ < r ∧
          ‖x t - homogEq uStar vStar‖ ≤ K * Real.exp (-α * t) * ‖x 0 - homogEq uStar vStar‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (hyperbolicRDVectorField_homogEq D_u D_v τ_u τ_v A hf0 hg0)
    (hasFDerivAt_hyperbolicRDVectorField hfderiv hgderiv)
    ((isHurwitzStable_hyperbolicRDLinearization_iff f_u f_v g_u g_v D_u D_v hτu hτv A).mpr
      hmodes)

end SpectralModeReduction

end Papers.arxiv_2404_16252

end
