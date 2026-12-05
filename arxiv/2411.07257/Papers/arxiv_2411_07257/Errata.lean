module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Macedo, "Advanced Algebraic
   Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
   Capacity Constraints", arXiv:2411.07257 (v1), https://arxiv.org/abs/2411.07257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07257/README.md.
-/

public import Papers.arxiv_2411_07257.ConstraintMatrix
public import Papers.arxiv_2411_07257.Convergence
public import Papers.arxiv_2411_07257.Defs
public import Papers.arxiv_2411_07257.FullQP
public import Papers.arxiv_2411_07257.ReducedSystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Intended-Domain Non-Vacuity Witnesses

Machine-checked counterexamples on genuine Euclidean clustering instances satisfying every standing
assumption of Roger Macêdo, *Advanced Algebraic Manipulation Techniques in Quadratic Programming
for Fuzzy Clustering with Generalized Capacity Constraints* (`arXiv:2411.07257v1`), together with
joint intended-domain non-vacuity and box-interior Schur-complement benchmark witnesses, proved
under standard Lean axioms.

## Main declarations

- `erratum_lemma2_1_proof_identity`: concrete instance with `g = 2, n = 2` refuting the
  intermediate identity pulling `z_j⁻¹` out of the sum over `j` in the proof of Lemma 2.1.
- `erratum_kronecker_rowMajor_mismatch`: concrete `2 × 2` membership matrix satisfying all column
  sum constraints for which `(I_2 ⊗ e_2ᵀ) v ≠ e_2` under row-major vectorization, whereas the
  corrected block `e_2ᵀ ⊗ I_2` recovers the column sums.
- `erratum_reduced_system_missing_neg_two`: concrete Euclidean instance showing both that
  eliminating `v*` from `2 Q v* + Hᵀ λ* = 0` and the unscaled system `H Q⁻¹ Hᵀ λ* = h` violates
  `H v* = h` (missing the factor `-2`) and that the full `(n + g) × (n + g)` matrix `H Q⁻¹ Hᵀ` is
  singular, while `reducedNormalMat` and `clusterSchurMat` are positive definite and invertible.
- `erratum_algorithm1_infeasible_and_nonmonotone`: exact rational 2D Euclidean instance (`g = 2`,
  `n = 3`) in which literal Algorithm 1 uniquely produces an infeasible membership matrix with a
  negative entry at step 1, collapses a centroid onto a data point, switches to the box-constrained
  QP at step 2, and strictly increases the objective (`40925 / 40804 < 5 / 4`).
- `erratum_algorithm1_infeasible_limit_point`: exact rational 1D Euclidean instance (`g = 2`,
  `n = 2`) providing a strictly-positive-distance fixed point `(U*, c*)` of literal Algorithm 1
  with `U* 0 0 = -1 < 0`, yielding a constant (hence convergent) literal iterate sequence whose
  limit is neither feasible nor jointly KKT stationary.
- `intended_domain_nonvacuity_witness`: non-degenerate 2D clustering instance with distinct
  non-collinear data points, non-uniform positive weights and capacities, and distinct centroids
  jointly inhabiting all standing hypotheses and main-theorem conclusions simultaneously.
- `schur_sol_box_feasible_benchmark`: concrete 1D clustering instance where the `(g - 1) × (g - 1)`
  Schur-complement solution lies strictly inside `(0, 1)^(g × n)` and coincides directly with the
  unique global minimizer of the full box-constrained quadratic program.

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 2.3, proof of Lemma 2.1, eq. (15) (line 183): `erratum_lemma2_1_proof_identity`.
- Section 3.4.1, eq. `\eqref{eq:H_and_h}` (lines 262–278): `erratum_kronecker_rowMajor_mismatch`.
- Section 3.4.4, Theorem 3.3 and eq. `\eqref{eq:reduced_system}` (lines 321–333):
  `erratum_reduced_system_missing_neg_two`.
- Section 3.5.2, Algorithm 1 and Section 4.1, Theorem 4.1 (lines 353–406):
  `erratum_algorithm1_infeasible_and_nonmonotone`.
- Section 3.5.2, Algorithm 1 and Section 4.2, Theorem 4.2 (lines 410–418):
  `erratum_algorithm1_infeasible_limit_point`.

## Formalization Notes

This module supplies compiling Lean 4 counterexamples on genuine carriers for all five statement
and proof discrepancies in `arXiv:2411.07257v1` documented in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2411_07257

/-! ### Local Euclidean Coordinate Helpers -/

section EuclideanHelpers

private lemma norm_sq_toLp1_sub (a b : ℝ) :
    ‖WithLp.toLp 2 ![a] - WithLp.toLp 2 ![b]‖ ^ 2 = (a - b) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_toLp1_sub (a b : ℝ) :
    ‖WithLp.toLp 2 ![a] - WithLp.toLp 2 ![b]‖ = |a - b| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp1_sub, Real.sqrt_sq_eq_abs]

private lemma norm_sq_toLp2_sub (a₁ a₂ b₁ b₂ : ℝ) :
    ‖WithLp.toLp 2 ![a₁, a₂] - WithLp.toLp 2 ![b₁, b₂]‖ ^ 2 =
      (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma distMat_pos_of_sq_pos {g n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin g → EuclideanSpace ℝ (Fin d)}
    {i : Fin g} {j : Fin n} (h : 0 < (distMat x c i j) ^ 2) :
    0 < distMat x c i j := by
  by_contra hle
  push Not at hle
  have hzero : distMat x c i j = 0 := le_antisymm hle (distMat_nonneg x c i j)
  rw [hzero] at h
  norm_num at h

private lemma rpow_two_eq_sq (t : ℝ) : t ^ (2 : ℝ) = t ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma fin2_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) k := fun k ↦ by
  fin_cases k
  · exact ha
  · exact hb

private lemma fin3_pos_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ k : Fin 3, 0 < (![a, b, c] : Fin 3 → ℝ) k := fun k ↦ by
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

end EuclideanHelpers

/-! ### Part 1: Source-Errata Counterexamples -/

section SourceErrata

/-- Concrete two-point, two-cluster instance satisfying strict positivity and capacity balance in
which `u_{ij} = (μ_i z_j⁻¹) / ∑_k μ_k z_j⁻¹` coincides with `proportionalMembership μ` and meets
all capacity constraints, yet the intermediate expression `μ_0 * 2 / ∑_k μ_k z_{j₀}⁻¹` fails to
equal `μ_0` for every index `j₀`. -/
theorem erratum_lemma2_1_proof_identity :
    let z : Fin 2 → ℝ := ![1, 3]
    let μ : Fin 2 → ℝ := ![2, 2]
    let u : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ (μ i * (z j)⁻¹) / ∑ k : Fin 2, μ k * (z j)⁻¹
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 2, z j) ∧
    u = proportionalMembership μ ∧
    (∀ i, ∑ j : Fin 2, u i j * z j = μ i) ∧
    (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 0)⁻¹) = 1 ∧
    (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 1)⁻¹) = 3 ∧
    (∀ j₀ : Fin 2, (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z j₀)⁻¹) ≠ μ 0) := by
  intro z μ u
  have hz : ∀ j : Fin 2, 0 < z j := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < μ i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, μ i = ∑ j : Fin 2, z j := by
    simp [Fin.sum_univ_two, z, μ]
    norm_num
  have hu : u = proportionalMembership μ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, proportionalMembership_apply, Fin.sum_univ_two, z, μ] <;> norm_num
  have hcap : ∀ i : Fin 2, ∑ j : Fin 2, u i j * z j = μ i := by
    intro i
    rw [hu]
    exact (isSimplifiedFeasible_iff.mp
      (isFeasible_iff.mp (isFeasible_proportionalMembership (fun k ↦ le_of_lt (hμ k))
        (by simp [Fin.sum_univ_two, μ]) hbal)).1).2 i
  have hval0 : (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 0)⁻¹) = 1 := by
    simp [Fin.sum_univ_two, z, μ]
    norm_num
  have hval1 : (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 1)⁻¹) = 3 := by
    simp [Fin.sum_univ_two, z, μ]
    norm_num
  refine ⟨hz, hμ, hbal, hu, hcap, hval0, hval1, fun j₀ ↦ ?_⟩
  fin_cases j₀
  · change (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 0)⁻¹) ≠ μ 0
    rw [hval0]
    norm_num [μ]
  · change (μ 0 * (2 : ℝ)) / (∑ k : Fin 2, μ k * (z 1)⁻¹) ≠ μ 0
    rw [hval1]
    norm_num [μ]

/-- Concrete `2 × 2` membership matrix whose columns sum to `1`, showing that under row-major
vectorization `vecRowFin U`, multiplying by the literal Kronecker block `I_2 ⊗ e_2ᵀ` produces
`![2, 0] ≠ ![1, 1]`, whereas the corrected block `membershipSumBlock 2 2` (`e_2ᵀ ⊗ I_2`) recovers
`![1, 1]`. -/
theorem erratum_kronecker_rowMajor_mismatch :
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let Hlit : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
      (Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 : ℝ))).submatrix
        (fun r ↦ (r, ())) finProdFinEquiv.symm
    (∀ j : Fin 2, ∑ i : Fin 2, U i j = 1) ∧
    (Hlit *ᵥ vecRowFin U) 0 = 2 ∧
    (Hlit *ᵥ vecRowFin U) 1 = 0 ∧
    Hlit *ᵥ vecRowFin U ≠ (fun _ : Fin 2 ↦ (1 : ℝ)) ∧
    membershipSumBlock 2 2 *ᵥ vecRow U = (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  intro U Hlit
  have hcol : ∀ j : Fin 2, ∑ i : Fin 2, U i j = 1 := by
    intro j
    fin_cases j <;> simp [Fin.sum_univ_two, U]
  have hmul : ∀ r : Fin 2,
      (Hlit *ᵥ vecRowFin U) r =
        ∑ p : Fin 2 × Fin 2, (if r = p.1 then (1 : ℝ) else 0) * U p.1 p.2 := by
    intro r
    rw [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    rw [vecRowFin_finProdFinEquiv]
    simp [Hlit, Matrix.one_apply]
  have h0 : (Hlit *ᵥ vecRowFin U) 0 = 2 := by
    rw [hmul 0, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, U]
    norm_num
  have h1 : (Hlit *ᵥ vecRowFin U) 1 = 0 := by
    rw [hmul 1, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, U]
  have hne : Hlit *ᵥ vecRowFin U ≠ (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    intro heq
    have hc := congr_fun heq 0
    rw [h0] at hc
    norm_num at hc
  have hcorr : membershipSumBlock 2 2 *ᵥ vecRow U = (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    funext j
    rw [membershipSumBlock_mulVec_vecRow, hcol j]
  exact ⟨hcol, h0, h1, hne, hcorr⟩

/-- Concrete 1D Euclidean instance (`g = 2, n = 2`) with all squared distances equal to `1`,
showing that the unscaled normal equation `normalMat d z *ᵥ lam = rhsVec 2 μ` is solvable yet
eliminating `v` via `2 Q v + Hᵀ lam = 0` yields `H v = -(1 / 2) • h ≠ h` (and flipping the sign
yields `(1 / 2) • h ≠ h`), and that `normalMat d z` is singular whereas `reducedNormalMat d z`
and `clusterSchurMat d z` are symmetric positive definite and invertible. -/
theorem erratum_reduced_system_missing_neg_two :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![0]]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
    let z : Fin 2 → ℝ := ![1, 1]
    let μ : Fin 2 → ℝ := ![1, 1]
    let d : Matrix (Fin 2) (Fin 2) ℝ := distMat x c
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 2, z j) ∧
    (∀ i j, 0 < (d i j) ^ 2) ∧
    (d = Matrix.of ![![1, 1], ![1, 1]]) ∧
    (∃ lam : Fin 2 ⊕ Fin 2 → ℝ, normalMat d z *ᵥ lam = rhsVec 2 μ) ∧
    (∀ lam : Fin 2 ⊕ Fin 2 → ℝ, normalMat d z *ᵥ lam = rhsVec 2 μ →
      let vNeg := (-(1 / 2 : ℝ)) • ((diagDistSq d)⁻¹ *ᵥ ((constraintMat 2 z)ᵀ *ᵥ lam))
      let vPos := (1 / 2 : ℝ) • ((diagDistSq d)⁻¹ *ᵥ ((constraintMat 2 z)ᵀ *ᵥ lam))
      constraintMat 2 z *ᵥ vNeg = (-(1 / 2 : ℝ)) • rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vNeg ≠ rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vPos = (1 / 2 : ℝ) • rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vPos ≠ rhsVec 2 μ) ∧
    ¬ IsUnit (normalMat d z) ∧
    (reducedNormalMat d z).PosDef ∧ IsUnit (reducedNormalMat d z) ∧
    (clusterSchurMat d z).PosDef ∧ IsUnit (clusterSchurMat d z) := by
  intro x c z μ d
  have hz : ∀ j : Fin 2, 0 < z j := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < μ i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, μ i = ∑ j : Fin 2, z j := by
    simp [Fin.sum_univ_two, z, μ]
  have hd_eq : d = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, distMat_apply, x, c, norm_toLp1_sub]
  have hd_sq : ∀ i j, 0 < (d i j) ^ 2 := by
    intro i j
    rw [hd_eq]
    fin_cases i <;> fin_cases j <;> norm_num
  have hdiag_inv : (diagDistSq d)⁻¹ = 1 := by
    rw [diagDistSq_inv_eq hd_sq, invDiagDistSq_def, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [hd_eq]
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num
  have hex_lam : ∃ lam : Fin 2 ⊕ Fin 2 → ℝ, normalMat d z *ᵥ lam = rhsVec 2 μ := by
    refine ⟨Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ)), ?_⟩
    rw [normalMat_def, hdiag_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have htr : (constraintMat 2 z)ᵀ *ᵥ Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ)) =
        vecRow (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) := by
      funext p
      rw [transpose_constraintMat_mulVec_apply]
      simp
    rw [htr]
    funext r
    cases r with
    | inl j =>
      rw [constraintMat_mulVec_vecRow_inl, rhsVec_inl]
      simp
    | inr i =>
      rw [constraintMat_mulVec_vecRow_inr, rhsVec_inr]
      fin_cases i <;> simp [Fin.sum_univ_two, z, μ] <;> norm_num
  have hscale : ∀ lam : Fin 2 ⊕ Fin 2 → ℝ, normalMat d z *ᵥ lam = rhsVec 2 μ →
      let vNeg := (-(1 / 2 : ℝ)) • ((diagDistSq d)⁻¹ *ᵥ ((constraintMat 2 z)ᵀ *ᵥ lam))
      let vPos := (1 / 2 : ℝ) • ((diagDistSq d)⁻¹ *ᵥ ((constraintMat 2 z)ᵀ *ᵥ lam))
      constraintMat 2 z *ᵥ vNeg = (-(1 / 2 : ℝ)) • rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vNeg ≠ rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vPos = (1 / 2 : ℝ) • rhsVec 2 μ ∧
      constraintMat 2 z *ᵥ vPos ≠ rhsVec 2 μ := by
    intro lam hlam vNeg vPos
    have hbase :
        constraintMat 2 z *ᵥ ((diagDistSq d)⁻¹ *ᵥ ((constraintMat 2 z)ᵀ *ᵥ lam)) = rhsVec 2 μ := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← normalMat_def, hlam]
    have hneg_eq : constraintMat 2 z *ᵥ vNeg = (-(1 / 2 : ℝ)) • rhsVec 2 μ := by
      simp only [vNeg, Matrix.mulVec_smul, hbase]
    have hneg_ne : constraintMat 2 z *ᵥ vNeg ≠ rhsVec 2 μ := by
      intro heq
      have h0 := congr_fun (hneg_eq.symm.trans heq) (Sum.inl 0)
      simp at h0
      norm_num at h0
    have hpos_eq : constraintMat 2 z *ᵥ vPos = (1 / 2 : ℝ) • rhsVec 2 μ := by
      simp only [vPos, Matrix.mulVec_smul, hbase]
    have hpos_ne : constraintMat 2 z *ᵥ vPos ≠ rhsVec 2 μ := by
      intro heq
      have h0 := congr_fun (hpos_eq.symm.trans heq) (Sum.inl 0)
      simp at h0
    exact ⟨hneg_eq, hneg_ne, hpos_eq, hpos_ne⟩
  have hz_ne : ∃ j₀ : Fin 2, z j₀ ≠ 0 := ⟨0, by simp [z]⟩
  exact ⟨hz, hμ, hbal, hd_sq, hd_eq, hex_lam, hscale, not_isUnit_normalMat d z,
    posDef_reducedNormalMat hd_sq hz_ne, isUnit_reducedNormalMat hd_sq hz_ne,
    posDef_clusterSchurMat hd_sq hz_ne, isUnit_clusterSchurMat hd_sq hz_ne⟩

/-! #### Helpers for the Infeasible Non-Monotone Two-Step Counterexample -/

private noncomputable def err4X : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]

private def err4Z : Fin 3 → ℝ := ![2, 20, 2]

private def err4Mu : Fin 2 → ℝ := ![23, 1]

private noncomputable def err4C0 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]

private noncomputable def err4U1 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![213 / 404, 211 / 202, 213 / 404], ![191 / 404, -9 / 202, 191 / 404]]

private noncomputable def err4C1 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0]]

private noncomputable def err4U2 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![3 / 4, 1, 3 / 4], ![1 / 4, 0, 1 / 4]]

private lemma err4_distSq_c0 (i : Fin 2) (j : Fin 3) :
    (distMat err4X err4C0 i j) ^ 2 = if j = 1 then 1 else 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [distMat_apply, err4X, err4C0, norm_sq_toLp2_sub] <;> norm_num

private lemma err4_distSq_c1 (i : Fin 2) (j : Fin 3) :
    (distMat err4X err4C1 i j) ^ 2 = if j = 1 then 0 else 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [distMat_apply, err4X, err4C1, norm_sq_toLp2_sub]

private lemma err4_centroid_symm (U : Matrix (Fin 2) (Fin 3) ℝ)
    (hsym : ∀ i : Fin 2, U i 0 = U i 2) :
    err4C1 = centroidUpdate err4X 2 U := by
  funext i
  apply PiLp.ext
  intro k
  rw [centroidUpdate_apply]
  have hsum : (∑ j : Fin 3, (U i j) ^ (2 : ℝ) • err4X j) = 0 := by
    apply PiLp.ext
    intro r
    rw [Fin.sum_univ_three]
    simp only [rpow_two_eq_sq, hsym i, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]
    fin_cases r <;> simp [err4X]
  rw [hsum, smul_zero]
  fin_cases i <;> fin_cases k <;> simp [err4C1]

private lemma err4_step1_opt :
    err4U1 ∈ simplifiedFeasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C0)) (simplifiedFeasibleSet err4Z err4Mu) err4U1 := by
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers, isSimplifiedFeasible_iff]
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ![-191 / 101, 9 / 101, -191 / 101], ![-11 / 101, 0],
    fun i j ↦ ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_two, err4U1] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three, err4U1, err4Z, err4Mu] <;> norm_num
  · rw [err4_distSq_c0]
    fin_cases i <;> fin_cases j <;> simp [err4U1, err4Z] <;> norm_num

private lemma err4_step2_opt :
    err4U2 ∈ feasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C1)) (feasibleSet err4Z err4Mu) err4U2 := by
  rw [isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT]
  refine ⟨![1 / 2, -5, 1 / 2], ![1 / 2, 0],
    Matrix.of ![![0, 0, 0], ![0, 5, 0]], Matrix.of ![![0, 5, 0], ![0, 0, 0]], ?_⟩
  rw [isFullQPKKT_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [err4_distSq_c1]
    fin_cases i <;> fin_cases j <;> simp [err4U2, err4Z] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_two, err4U2] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three, err4U2, err4Z, err4Mu] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [err4U2] <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [err4U2]

private lemma err4_step2_unique (U : Matrix (Fin 2) (Fin 3) ℝ)
    (hU : U ∈ feasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C1)) (feasibleSet err4Z err4Mu) U) :
    U = err4U2 := by
  have hfeas := isFeasible_iff.mp (mem_feasibleSet_iff.mp hU.1)
  have hcol := (isSimplifiedFeasible_iff.mp hfeas.1).1
  have hcap := (isSimplifiedFeasible_iff.mp hfeas.1).2
  have hbox := isBoxMembership_iff.mp hfeas.2
  have hle : quadObj (distMat err4X err4C1) U ≤ quadObj (distMat err4X err4C1) err4U2 :=
    hU.2 err4_step2_opt.1
  have hobjU : quadObj (distMat err4X err4C1) U =
      (U 0 0) ^ 2 + (U 0 2) ^ 2 + (U 1 0) ^ 2 + (U 1 2) ^ 2 := by
    rw [quadObj_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, err4_distSq_c1]
    norm_num
    ring
  have hobjU2 : quadObj (distMat err4X err4C1) err4U2 = 5 / 4 := by
    rw [quadObj_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, err4_distSq_c1, err4U2]
    norm_num
  have hc0 : U 0 0 + U 1 0 = 1 := by simpa [Fin.sum_univ_two] using hcol 0
  have hc1 : U 0 1 + U 1 1 = 1 := by simpa [Fin.sum_univ_two] using hcol 1
  have hc2 : U 0 2 + U 1 2 = 1 := by simpa [Fin.sum_univ_two] using hcol 2
  have hr0 : U 0 0 * 2 + U 0 1 * 20 + U 0 2 * 2 = 23 := by
    simpa [Fin.sum_univ_three, err4Z, err4Mu] using hcap 0
  have hb01 : U 0 1 ≤ 1 := (hbox 0 1).2
  have hsum_ge : 3 / 2 ≤ U 0 0 + U 0 2 := by linarith
  have hident : (U 0 0 - U 0 2) ^ 2 + (U 0 0 + U 0 2 - 1) ^ 2 ≤ 1 / 4 := by
    rw [hobjU, hobjU2] at hle
    have h10 : U 1 0 = 1 - U 0 0 := by linarith
    have h12 : U 1 2 = 1 - U 0 2 := by linarith
    rw [h10, h12] at hle
    linarith
  have hdiff0 : U 0 0 = U 0 2 := by nlinarith
  have hsum_eq : U 0 0 + U 0 2 = 3 / 2 := by nlinarith
  have h00 : U 0 0 = 3 / 4 := by linarith
  have h02 : U 0 2 = 3 / 4 := by linarith
  have h01 : U 0 1 = 1 := by linarith
  have h10 : U 1 0 = 1 / 4 := by linarith
  have h11 : U 1 1 = 0 := by linarith
  have h12 : U 1 2 = 1 / 4 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [err4U2, h00, h01, h02, h10, h11, h12]

/-- Exact rational 2D Euclidean instance (`g = 2, n = 3`) satisfying all standing assumptions
with distinct initial centroids and strictly positive initial distances, on which the literal
branching iteration uniquely produces an infeasible membership matrix `U₁` (`U₁ 1 1 < 0`),
collapses centroids onto a data point (`distMat x c₁ 0 1 = 0`), switches to the unique
box-constrained minimizer `U₂` at step 2, and strictly increases the quadratic objective
(`40925 / 40804 < 5 / 4`). -/
theorem erratum_algorithm1_infeasible_and_nonmonotone :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let z : Fin 3 → ℝ := ![2, 20, 2]
    let μ : Fin 2 → ℝ := ![23, 1]
    let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
    let U₁ : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of ![![213 / 404, 211 / 202, 213 / 404], ![191 / 404, -9 / 202, 191 / 404]]
    let c₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 0]]
    let U₂ : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of ![![3 / 4, 1, 3 / 4], ![1 / 4, 0, 1 / 4]]
    let c₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := c₁
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 3, z j) ∧
    c₀ 0 ≠ c₀ 1 ∧
    (∀ i j, 0 < distMat x c₀ i j) ∧
    IsLiteralAlg1Step x z μ c₀ U₁ c₁ ∧
    (∀ U, U ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c₀)) (simplifiedFeasibleSet z μ) U → U = U₁) ∧
    U₁ 1 1 < 0 ∧ ¬ IsFeasible z μ U₁ ∧
    distMat x c₁ 0 1 = 0 ∧
    IsLiteralAlg1Step x z μ c₁ U₂ c₂ ∧
    (∀ U, U ∈ feasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c₁)) (feasibleSet z μ) U → U = U₂) ∧
    fuzzyObj x 2 U₁ c₁ = 40925 / 40804 ∧
    fuzzyObj x 2 U₂ c₂ = 5 / 4 ∧
    fuzzyObj x 2 U₁ c₁ < fuzzyObj x 2 U₂ c₂ := by
  change
    (∀ j, 0 < err4Z j) ∧ (∀ i, 0 < err4Mu i) ∧
    (∑ i : Fin 2, err4Mu i = ∑ j : Fin 3, err4Z j) ∧
    err4C0 0 ≠ err4C0 1 ∧
    (∀ i j, 0 < distMat err4X err4C0 i j) ∧
    IsLiteralAlg1Step err4X err4Z err4Mu err4C0 err4U1 err4C1 ∧
    (∀ U, U ∈ simplifiedFeasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C0)) (simplifiedFeasibleSet err4Z err4Mu) U →
      U = err4U1) ∧
    err4U1 1 1 < 0 ∧ ¬ IsFeasible err4Z err4Mu err4U1 ∧
    distMat err4X err4C1 0 1 = 0 ∧
    IsLiteralAlg1Step err4X err4Z err4Mu err4C1 err4U2 err4C1 ∧
    (∀ U, U ∈ feasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C1)) (feasibleSet err4Z err4Mu) U → U = err4U2) ∧
    fuzzyObj err4X 2 err4U1 err4C1 = 40925 / 40804 ∧
    fuzzyObj err4X 2 err4U2 err4C1 = 5 / 4 ∧
    fuzzyObj err4X 2 err4U1 err4C1 < fuzzyObj err4X 2 err4U2 err4C1
  have hz : ∀ j : Fin 3, 0 < err4Z j :=
    fin3_pos_of_pos (by norm_num) (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < err4Mu i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, err4Mu i = ∑ j : Fin 3, err4Z j := by
    simp [Fin.sum_univ_two, Fin.sum_univ_three, err4Mu, err4Z]
    norm_num
  have hc0_ne : err4C0 0 ≠ err4C0 1 := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [err4C0] at h1
    norm_num at h1
  have hd0_sq : ∀ i j, 0 < (distMat err4X err4C0 i j) ^ 2 := fun i j ↦ by
    rw [err4_distSq_c0]
    split_ifs <;> norm_num
  have hd0_pos : ∀ i j, 0 < distMat err4X err4C0 i j := fun i j ↦
    distMat_pos_of_sq_pos (hd0_sq i j)
  have hc1_eq : err4C1 = centroidUpdate err4X 2 err4U1 :=
    err4_centroid_symm err4U1 (fun i ↦ by fin_cases i <;> simp [err4U1])
  have hstep1 : IsLiteralAlg1Step err4X err4Z err4Mu err4C0 err4U1 err4C1 :=
    isLiteralAlg1Step_iff.mpr ⟨fun _ ↦ err4_step1_opt, fun h ↦ absurd hd0_pos h, hc1_eq⟩
  have huniq1 : ∀ U, U ∈ simplifiedFeasibleSet err4Z err4Mu ∧
      IsMinOn (quadObj (distMat err4X err4C0)) (simplifiedFeasibleSet err4Z err4Mu) U →
      U = err4U1 := by
    obtain ⟨Ustar, _, huniq⟩ := existsUnique_isMinOn_quadObj_simplifiedFeasibleSet hd0_sq hμ hbal
    intro U hU
    exact (huniq U hU).trans (huniq err4U1 err4_step1_opt).symm
  have hneg : err4U1 1 1 < 0 := by
    simp [err4U1]
    norm_num
  have hinfeas : ¬ IsFeasible err4Z err4Mu err4U1 := by
    intro hfeas
    have hnn := (isBoxMembership_iff.mp (isFeasible_iff.mp hfeas).2 1 1).1
    linarith
  have hd1_zero : distMat err4X err4C1 0 1 = 0 := by
    have hsq : (distMat err4X err4C1 0 1) ^ 2 = 0 := by
      rw [err4_distSq_c1]
      simp
    exact sq_eq_zero_iff.mp hsq
  have hnot_pos1 : ¬ (∀ i j, 0 < distMat err4X err4C1 i j) := by
    intro hall
    have hpos := hall 0 1
    rw [hd1_zero] at hpos
    exact lt_irrefl 0 hpos
  have hc2_eq : err4C1 = centroidUpdate err4X 2 err4U2 :=
    err4_centroid_symm err4U2 (fun i ↦ by fin_cases i <;> simp [err4U2])
  have hstep2 : IsLiteralAlg1Step err4X err4Z err4Mu err4C1 err4U2 err4C1 :=
    isLiteralAlg1Step_iff.mpr ⟨fun h ↦ absurd h hnot_pos1, fun _ ↦ err4_step2_opt, hc2_eq⟩
  have hJ1 : fuzzyObj err4X 2 err4U1 err4C1 = 40925 / 40804 := by
    rw [fuzzyObj_two, quadObj_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, err4_distSq_c1, err4U1]
    norm_num
  have hJ2 : fuzzyObj err4X 2 err4U2 err4C1 = 5 / 4 := by
    rw [fuzzyObj_two, quadObj_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, err4_distSq_c1, err4U2]
    norm_num
  have hinc : fuzzyObj err4X 2 err4U1 err4C1 < fuzzyObj err4X 2 err4U2 err4C1 := by
    rw [hJ1, hJ2]
    norm_num
  exact ⟨hz, hμ, hbal, hc0_ne, hd0_pos, hstep1, huniq1, hneg, hinfeas, hd1_zero, hstep2,
    err4_step2_unique, hJ1, hJ2, hinc⟩

/-! #### Helpers for the Infeasible Fixed-Point Limit Counterexample -/

private noncomputable def err5X : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]

private def err5Z : Fin 2 → ℝ := ![113, 296]

private def err5Mu : Fin 2 → ℝ := ![35, 374]

private noncomputable def err5CStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![1 / 5], WithLp.toLp 2 ![1 / 17]]

private noncomputable def err5UStar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 1 / 2], ![2, 1 / 2]]

private lemma err5_distSq (i j : Fin 2) :
    (distMat err5X err5CStar i j) ^ 2 =
      match i, j with
      | 0, 0 => 1 / 25
      | 0, 1 => 16 / 25
      | 1, 0 => 1 / 289
      | 1, 1 => 256 / 289 := by
  fin_cases i <;> fin_cases j <;>
    simp [distMat_apply, err5X, err5CStar, norm_sq_toLp1_sub] <;> norm_num

private lemma err5_opt :
    err5UStar ∈ simplifiedFeasibleSet err5Z err5Mu ∧
      IsMinOn (quadObj (distMat err5X err5CStar)) (simplifiedFeasibleSet err5Z err5Mu)
        err5UStar := by
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers, isSimplifiedFeasible_iff]
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ![-4 / 289, -256 / 289], ![6 / 7225, 0], fun i j ↦ ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_two, err5UStar] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two, err5UStar, err5Z, err5Mu] <;> norm_num
  · rw [err5_distSq]
    fin_cases i <;> fin_cases j <;> simp [err5UStar, err5Z] <;> norm_num

private lemma err5_centroid : err5CStar = centroidUpdate err5X 2 err5UStar := by
  funext i
  apply PiLp.ext
  intro k
  rw [centroidUpdate_apply]
  fin_cases k
  fin_cases i
  · simp [Fin.sum_univ_two, err5X, err5CStar, err5UStar]
    norm_num
  · simp [Fin.sum_univ_two, err5X, err5CStar, err5UStar]
    norm_num

/-- Exact rational 1D Euclidean instance (`g = 2, n = 2`) satisfying all standing assumptions
with strictly positive distances everywhere, possessing a fixed point `(UStar, cStar)` of the
literal branching iteration (`UStar 0 0 = -1 < 0`) so that the constant iterate sequence converges
to `(UStar, cStar)`, which is neither feasible nor jointly KKT stationary. -/
theorem erratum_algorithm1_infeasible_limit_point :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let z : Fin 2 → ℝ := ![113, 296]
    let μ : Fin 2 → ℝ := ![35, 374]
    let cStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 5], WithLp.toLp 2 ![1 / 17]]
    let UStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1 / 2], ![2, 1 / 2]]
    let Useq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ UStar
    let cseq : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ cStar
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 2, z j) ∧
    (∀ i j, 0 < distMat x cStar i j) ∧
    IsLiteralAlg1Step x z μ cStar UStar cStar ∧
    (∀ U, U ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj (distMat x cStar)) (simplifiedFeasibleSet z μ) U → U = UStar) ∧
    (∀ k, IsLiteralAlg1Step x z μ (cseq k) (Useq (k + 1)) (cseq (k + 1))) ∧
    Filter.Tendsto (fun k ↦ (Useq k, cseq k)) Filter.atTop (𝓝 (UStar, cStar)) ∧
    UStar 0 0 < 0 ∧ ¬ IsFeasible z μ UStar ∧ ¬ IsJointStationary x z μ UStar cStar := by
  change
    (∀ j, 0 < err5Z j) ∧ (∀ i, 0 < err5Mu i) ∧
    (∑ i : Fin 2, err5Mu i = ∑ j : Fin 2, err5Z j) ∧
    (∀ i j, 0 < distMat err5X err5CStar i j) ∧
    IsLiteralAlg1Step err5X err5Z err5Mu err5CStar err5UStar err5CStar ∧
    (∀ U, U ∈ simplifiedFeasibleSet err5Z err5Mu ∧
      IsMinOn (quadObj (distMat err5X err5CStar)) (simplifiedFeasibleSet err5Z err5Mu) U →
      U = err5UStar) ∧
    (∀ _ : ℕ, IsLiteralAlg1Step err5X err5Z err5Mu err5CStar err5UStar err5CStar) ∧
    Filter.Tendsto (fun _ : ℕ ↦ (err5UStar, err5CStar)) Filter.atTop (𝓝 (err5UStar, err5CStar)) ∧
    err5UStar 0 0 < 0 ∧ ¬ IsFeasible err5Z err5Mu err5UStar ∧
    ¬ IsJointStationary err5X err5Z err5Mu err5UStar err5CStar
  have hz : ∀ j : Fin 2, 0 < err5Z j := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < err5Mu i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, err5Mu i = ∑ j : Fin 2, err5Z j := by
    simp [Fin.sum_univ_two, err5Mu, err5Z]
    norm_num
  have hd_sq : ∀ i j, 0 < (distMat err5X err5CStar i j) ^ 2 := fun i j ↦ by
    rw [err5_distSq]
    fin_cases i <;> fin_cases j <;> norm_num
  have hd_pos : ∀ i j, 0 < distMat err5X err5CStar i j := fun i j ↦
    distMat_pos_of_sq_pos (hd_sq i j)
  have hstep : IsLiteralAlg1Step err5X err5Z err5Mu err5CStar err5UStar err5CStar :=
    isLiteralAlg1Step_iff.mpr ⟨fun _ ↦ err5_opt, fun h ↦ absurd hd_pos h, err5_centroid⟩
  have huniq : ∀ U, U ∈ simplifiedFeasibleSet err5Z err5Mu ∧
      IsMinOn (quadObj (distMat err5X err5CStar)) (simplifiedFeasibleSet err5Z err5Mu) U →
      U = err5UStar := by
    obtain ⟨U0, _, hu⟩ := existsUnique_isMinOn_quadObj_simplifiedFeasibleSet hd_sq hμ hbal
    intro U hU
    exact (hu U hU).trans (hu err5UStar err5_opt).symm
  have hneg : err5UStar 0 0 < 0 := by
    simp [err5UStar]
  have hinfeas : ¬ IsFeasible err5Z err5Mu err5UStar := by
    intro hfeas
    have hnn := (isBoxMembership_iff.mp (isFeasible_iff.mp hfeas).2 0 0).1
    linarith
  have hnot_stat : ¬ IsJointStationary err5X err5Z err5Mu err5UStar err5CStar := by
    intro hstat
    rcases (isJointStationary_iff.mp hstat).1 with ⟨α, β, γ, δ, hkkt⟩
    exact hinfeas (isFeasible_of_isFullQPKKT hkkt)
  exact ⟨hz, hμ, hbal, hd_pos, hstep, huniq, fun _ ↦ hstep, tendsto_const_nhds,
    hneg, hinfeas, hnot_stat⟩

end SourceErrata

/-! ### Part 2: Intended-Domain Non-Vacuity and Positive Schur-Complement Benchmark -/

section NonVacuityAndBenchmark

/-- Joint intended-domain non-vacuity witness: a genuine non-degenerate 2D clustering instance
(`g = 2, n = 3, d = 2`) with distinct non-collinear data points, non-uniform positive weights and
capacities, and distinct initial centroids simultaneously satisfying all standing hypotheses,
non-emptiness of the feasible polytope, exact rank and nullity of `constraintMat`, positive
definiteness of `reducedNormalMat` and `clusterSchurMat`, and existence of a repaired alternating
minimization sequence with a joint KKT stationary cluster point. -/
theorem intended_domain_nonvacuity_witness :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 2]]
    let z : Fin 3 → ℝ := ![1, 2, 3]
    let μ : Fin 2 → ℝ := ![2, 4]
    let c₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![2, 1]]
    0 < (2 : ℕ) ∧ 0 < (3 : ℕ) ∧
    Function.Injective x ∧ c₀ 0 ≠ c₀ 1 ∧
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 3, z j) ∧
    (∀ i j, 0 < (distMat x c₀ i j) ^ 2) ∧
    (feasibleSet z μ).Nonempty ∧
    (constraintMat 2 z).rank = 4 ∧
    Module.finrank ℝ (LinearMap.ker (constraintMat 2 z).mulVecLin) = 2 ∧
    (reducedNormalMat (distMat x c₀) z).PosDef ∧
    (clusterSchurMat (distMat x c₀) z).PosDef ∧
    ∃ U c, c 0 = c₀ ∧ IsRepairedAMSeq x z μ U c ∧
      ∃ Ustar cstar, MapClusterPt (Ustar, cstar) Filter.atTop (fun k ↦ (U k, c k)) ∧
        IsJointStationary x z μ Ustar cstar := by
  intro x z μ c₀
  have hx_inj : Function.Injective x := by
    intro j₁ j₂ heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    fin_cases j₁ <;> fin_cases j₂ <;> simp [x] at h0 ⊢
  have hc₀_ne : c₀ 0 ≠ c₀ 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [c₀] at h0
  have hz : ∀ j : Fin 3, 0 < z j :=
    fin3_pos_of_pos (by norm_num) (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < μ i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, μ i = ∑ j : Fin 3, z j := by
    simp [Fin.sum_univ_two, Fin.sum_univ_three, μ, z]
    norm_num
  have hd_sq : ∀ i j, 0 < (distMat x c₀ i j) ^ 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [distMat_apply, x, c₀, norm_sq_toLp2_sub] <;> norm_num
  have hz_ne : ∃ j₀ : Fin 3, z j₀ ≠ 0 := ⟨0, by simp [z]⟩
  have hfeas : (feasibleSet z μ).Nonempty := feasibleSet_nonempty hμ hbal
  have hrank : (constraintMat 2 z).rank = 4 := by
    simpa using rank_constraintMat_of_pos hμ hbal
  have hnull : Module.finrank ℝ (LinearMap.ker (constraintMat 2 z).mulVecLin) = 2 := by
    simpa using finrank_ker_constraintMat_of_pos hμ hbal
  have hRN : (reducedNormalMat (distMat x c₀) z).PosDef :=
    posDef_reducedNormalMat hd_sq hz_ne
  have hS : (clusterSchurMat (distMat x c₀) z).PosDef :=
    posDef_clusterSchurMat hd_sq hz_ne
  obtain ⟨U, c, hc₀, hseq, hcp, _⟩ := exists_limit_point_isJointStationary x z μ hμ hbal c₀
  exact ⟨by decide, by decide, hx_inj, hc₀_ne, hz, hμ, hbal, hd_sq, hfeas, hrank, hnull, hRN, hS,
    ⟨U, c, hc₀, hseq, hcp⟩⟩

/-- Positive box-interior Schur-complement benchmark: on the 1D Euclidean instance
`x = ![0, 1]`, `z = ![1, 1]`, `μ = ![1, 1]`, `c = ![1 / 4, 3 / 4]`, the `(g - 1) × (g - 1)`
Schur-complement solver evaluates explicitly to `Matrix.of ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]`,
lies strictly inside the open box `(0, 1)^(2 × 2)`, and coincides directly with the unique global
minimizer of the full box-constrained quadratic membership subproblem. -/
theorem schur_sol_box_feasible_benchmark :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let z : Fin 2 → ℝ := ![1, 1]
    let μ : Fin 2 → ℝ := ![1, 1]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![3 / 4]]
    let Ustar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    (∀ j, 0 < z j) ∧ (∀ i, 0 < μ i) ∧ (∑ i : Fin 2, μ i = ∑ j : Fin 2, z j) ∧
    (∀ i j, 0 < (distMat x c i j) ^ 2) ∧
    schurSimplifiedSol (distMat x c) z μ = Ustar ∧
    (∀ i j, 0 < schurSimplifiedSol (distMat x c) z μ i j ∧
      schurSimplifiedSol (distMat x c) z μ i j < 1) ∧
    IsBoxMembership (schurSimplifiedSol (distMat x c) z μ) ∧
    (schurSimplifiedSol (distMat x c) z μ ∈ feasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c)) (feasibleSet z μ)
        (schurSimplifiedSol (distMat x c) z μ)) ∧
    (∀ V, V ∈ feasibleSet z μ ∧ IsMinOn (quadObj (distMat x c)) (feasibleSet z μ) V →
      V = schurSimplifiedSol (distMat x c) z μ) := by
  intro x z μ c Ustar
  have hz : ∀ j : Fin 2, 0 < z j := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hμ : ∀ i : Fin 2, 0 < μ i := fin2_pos_of_pos (by norm_num) (by norm_num)
  have hbal : ∑ i : Fin 2, μ i = ∑ j : Fin 2, z j := by
    simp [Fin.sum_univ_two, μ, z]
  have hd_val : ∀ i j : Fin 2,
      (distMat x c i j) ^ 2 = if i = j then 1 / 16 else 9 / 16 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [distMat_apply, x, c, norm_sq_toLp1_sub] <;> norm_num
  have hd_sq : ∀ i j, 0 < (distMat x c i j) ^ 2 := fun i j ↦ by
    rw [hd_val]
    split_ifs <;> norm_num
  have hz_ne : ∃ j₀ : Fin 2, z j₀ ≠ 0 := ⟨0, by simp [z]⟩
  have hsimp_opt : Ustar ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj (distMat x c)) (simplifiedFeasibleSet z μ) Ustar := by
    rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers, isSimplifiedFeasible_iff]
    refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ![-9 / 80, -9 / 80], ![0, 0], fun i j ↦ ?_⟩
    · fin_cases j <;> simp [Fin.sum_univ_two, Ustar] <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_two, Ustar, z, μ] <;> norm_num
    · rw [hd_val]
      fin_cases i <;> fin_cases j <;> simp [Ustar, z] <;> norm_num
  have hschur_eq : schurSimplifiedSol (distMat x c) z μ = Ustar :=
    ((isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_schurSimplifiedSol
      hd_sq hz_ne hbal Ustar).mp hsimp_opt).symm
  have hstrict : ∀ i j, 0 < schurSimplifiedSol (distMat x c) z μ i j ∧
      schurSimplifiedSol (distMat x c) z μ i j < 1 := by
    rw [hschur_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Ustar] <;> norm_num
  have hbox : IsBoxMembership (schurSimplifiedSol (distMat x c) z μ) :=
    isBoxMembership_iff.mpr fun i j ↦ ⟨le_of_lt (hstrict i j).1, le_of_lt (hstrict i j).2⟩
  have hfull := unique_isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet hd_sq
    (hschur_eq ▸ hsimp_opt.1) (hschur_eq ▸ hsimp_opt.2) hbox
  exact ⟨hz, hμ, hbal, hd_sq, hschur_eq, hstrict, hbox, hfull.1, hfull.2⟩

end NonVacuityAndBenchmark

end Papers.arxiv_2411_07257
