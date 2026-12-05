module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doulaye Dembele, "A Power Method for
   Computing Singular Value Decomposition", arXiv:2410.23999v3, https://arxiv.org/abs/2410.23999v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceIteration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 2 and Annexes of "A Power Method for Computing Singular Value Decomposition"

This module formalizes Section 2 ("Computing the SVD by using a power method") and the
Annexes (Algorithms 1–3) of Doulaye Dembélé, *A Power Method for Computing Singular Value
Decomposition* (`arXiv:2410.23999`), built on `PaperLib` and `TauCeti` in Lean with standard
axioms.

## Main declarations

- `jordanDeflate`: rank-one Jordan deflation `S - lam₀ v₀ v₀ᵀ`, exact deflated sum formula, and
  eigenvector action on the deflated matrix.
- `orthogonal_conj_diagonal_pow`, `antitone_pow_of_nonneg`: spectral power law `(V Λ Vᵀ)^q =
  V Λ^q Vᵀ` and normalized decay monotonicity `(λ_j / λ_0)^q ≤ λ_j / λ_0` for `1 ≤ q`.
- `svdTruncSum`, `frobenius_norm_sq_eq_sum_sq`: Frobenius norm identities, rank-`r` truncated
  SVD Pythagorean error formula, Eckart–Young optimality via `Matrix.truncatedSVD`, and exact
  projection identity `X - X W Wᵀ = 0 ↔ range Xᵀ ≤ range W`.
- `psvdObjective`, `psvdLagrangian`, `psvdObjectiveGrad`: optimization objective `J(W)`,
  Lagrangian `L(W, Υ)`, orthonormal-column trace identities, Eckart–Young lower bound, exact
  directional derivatives `HasDerivAt` for both `psvdObjective` and the trace surrogate,
  Riemannian Stiefel reduction `-(1 - W Wᵀ) (Xᵀ X) W` on `Wᵀ W = 1`, and pairing agreement with
  `-(Xᵀ X W)` on Stiefel tangents.
- `shiftedGram`, `psvdIterate`: shifted Gram operator `1 + η (Xᵀ X)^q`, eigenvalue
  correspondence, positive definiteness, Algorithm 1 (`psvdIterate`), Algorithm 2
  (`Matrix.powerIter`), Algorithm 3 (`mgs_thin_qr_correct` via `Matrix.mgsQRQ`, `Matrix.mgsQRR`),
  column orthonormality, monotonic trace ascent, invariant-subspace and fixed-point preservation,
  SVD factor recovery (`isCompactSVD_from_right_eigen_cols`), single-vector power iteration
  convergence rate, quantitative residual bound, and zero-residual stopping-criterion invariance.

## Source correspondence

- `psvd3.tex`, Section 2 (`Computing the SVD by using a power
  method`, lines 399–674) and Annexes (Algorithms 1–3, lines 1252–1307):
  - Jordan deflation (`psvd3.tex:401–407`): `jordanDeflate`, `jordanDeflate_sum_eq_sum_erase`,
    `jordanDeflate_mulVec_zero`, `jordanDeflate_mulVec_of_ne`,
    `jordanDeflate_mul_diagonal_mul_transpose_mulVec`.
  - Eq `(9)` (`eq-eigen3`, `psvd3.tex:411–415`): `orthogonal_conj_diagonal_pow`,
    `transpose_mul_self_pow_eq_of_compactSVD`, `antitone_pow_of_nonneg`.
  - Eq `(10)` (`eq-decay`, `psvd3.tex:420–428`): `antitone_div_head_of_antitone`,
    `pow_div_head_antitone_and_le_one`, `pow_div_head_le_div_head`.
  - Eqs `(11)–(12)` (`eq-Frobenius-norm`, `eq-rank-r-approx`, `psvd3.tex:430–445`):
    `frobenius_norm_sq_eq_trace`, `frobenius_norm_sq_eq_sum_sq`, `svdTruncSum`,
    `frobenius_norm_sub_svdTruncSum_sq`, `frobenius_norm_sub_truncatedSVD_sq_eq_tail`,
    `eckartYoung_frobenius_truncatedSVD`.
  - Eq `(13)` (`eq-x-xwwt`, `psvd3.tex:451–453`): `eq_mul_mul_transpose_of_compactSVD`,
    `sub_mul_mul_transpose_eq_zero_iff_range_le`.
  - §2.1 Optimization objective & Lagrangian (`psvd3.tex:471–559`, `590–598`): `psvdObjective`,
    `psvdObjective_eq_sum_sq`, `psvdLagrangian`,
    `frobenius_norm_sq_gram_sub_one_of_isOrthonormalCols`, `frobenius_norm_sq_sub_proj_eq_trace`,
    `trace_sub_proj_eq_sum_sq_of_orderedThinSVD`, `sum_sq_singularValues_le_trace_sub_proj`,
    `psvdObjectiveGrad`, `psvdObjectiveGrad_of_isOrthonormalCols`,
    `hasDerivAt_psvdObjective_add_smul`, `frobenius_inner_psvdObjectiveGrad_of_stiefelTangent`,
    `hasDerivAt_traceObjective_add_smul`.
  - §2.2–2.3 & Annexes Algorithms 1–3 (`psvd3.tex:560–674`, `1252–1307`): `shiftedGram`,
    `shiftedGram_eigenpair_iff`, `shiftedGram_eq_conj_diagonal`,
    `shiftedGram_eq_conj_diagonal_of_compactSVD`, `shiftedGram_eigenvalue_ge_one`,
    `shiftedGram_posDef`, `shiftedGram_isUnit`, `psvdIterate`, `mgs_thin_qr_correct`,
    `psvdIterate_isOrthonormalCols`, `trace_psvdIterate_step_le`, `trace_psvdIterate_mono`,
    `trace_psvdIterate_zero_le`, `psvdIterate_one_of_invariant`,
    `psvdIterate_one_of_transpose_mul_self_invariant`, `psvdIterate_eq_self_of_diagonal`,
    `isCompactSVD_from_right_eigen_cols`, `sin_vecAngle_powerIter_shiftedGram_le`,
    `tendsto_powerIter_shiftedGram_zero`, `tendsto_powerIter_shiftedGram_leading_zero`,
    `psvdIterate_step_residual_le`, `psvdIterate_invariant_of_step_diff_norm_sq_eq_zero`.

## Formalization notes

See `Papers/arxiv_2410_23999/Errata.lean` for formalized counterexamples and sharp repairs of the
Section 2 discrepancies in `psvd3.tex` (specifically `psvd3.tex:534–540`, where the tail sum
requires squared singular values `D.s j ^ 2`, and `psvd3.tex:549–553`, where the unconstrained
gradient of `psvdObjective` is `psvdObjectiveGrad` rather than `-Xᵀ * X * W`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_23999

/-! ### 1. Jordan Deflation, Spectral Powers, and Eigenvalue Decay (Eqs. (9)–(10)) -/

section DeflationAndPowers

/-- Rank-one Jordan deflation `S - lam₀ • v₀ v₀ᵀ` removing the eigencomponent `(lam₀, v₀)` from
a square matrix `S`. -/
def jordanDeflate {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ) (v₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  S - lam₀ • Matrix.vecMulVec v₀ v₀

/-- Definitional expansion of `jordanDeflate`. -/
theorem jordanDeflate_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ) (v₀ : Fin n → ℝ) :
    jordanDeflate S lam₀ v₀ = S - lam₀ • Matrix.vecMulVec v₀ v₀ := rfl

@[simp, grind =]
theorem jordanDeflate_apply {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (lam₀ : ℝ) (v₀ : Fin n → ℝ)
    (i j : Fin n) :
    jordanDeflate S lam₀ v₀ i j = S i j - lam₀ * (v₀ i * v₀ j) := rfl

/-- Jordan deflation removes the `j₀`-th rank-one summand from a spectral sum
`∑ j, lam j • v j v jᵀ`. -/
theorem jordanDeflate_sum_eq_sum_erase {n : ℕ} (lam : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (j₀ : Fin n) :
    jordanDeflate (∑ j : Fin n, lam j • Matrix.vecMulVec (v j) (v j)) (lam j₀) (v j₀) =
      ∑ j ∈ Finset.univ.erase j₀, lam j • Matrix.vecMulVec (v j) (v j) := by
  rw [jordanDeflate_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_sub_cancel_left]

/-- Rank-one sum representation of `V * diagonal lam * Vᵀ` in terms of columns `v j k := V k j`. -/
theorem mul_diagonal_mul_transpose_eq_sum_vecMulVec {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    V * Matrix.diagonal lam * Vᵀ =
      ∑ j : Fin n, lam j • Matrix.vecMulVec (fun i ↦ V i j) (fun k ↦ V k j) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma vecMulVec_mulVec_eq {n : ℕ} (u v x : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = dotProduct v x • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Deflating `S₁ = ∑ j, lam j • v_j v_jᵀ` along an orthonormal family `v` annihilates the `j₀`-th
eigenvector: `S₂ *ᵥ v j₀ = 0`. -/
theorem jordanDeflate_mulVec_zero {n : ℕ} (lam : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (hv : ∀ a b : Fin n, dotProduct (v a) (v b) = if a = b then 1 else 0) (j₀ : Fin n) :
    jordanDeflate (∑ j : Fin n, lam j • Matrix.vecMulVec (v j) (v j)) (lam j₀) (v j₀) *ᵥ
      v j₀ = 0 := by
  rw [jordanDeflate_sum_eq_sum_erase, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, hv j j₀, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    zero_smul, smul_zero]

/-- Deflating `S₁ = ∑ j, lam j • v_j v_jᵀ` along an orthonormal family `v` acts on every remaining
eigenvector `v j` (`j ≠ j₀`) as `S₂ *ᵥ v j = lam j • v j`. -/
theorem jordanDeflate_mulVec_of_ne {n : ℕ} (lam : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (hv : ∀ a b : Fin n, dotProduct (v a) (v b) = if a = b then 1 else 0) {j₀ j : Fin n}
    (hj : j ≠ j₀) :
    jordanDeflate (∑ j : Fin n, lam j • Matrix.vecMulVec (v j) (v j)) (lam j₀) (v j₀) *ᵥ v j =
      lam j • v j := by
  rw [jordanDeflate_sum_eq_sum_erase, Matrix.sum_mulVec]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, hv j j,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
  · intro k _ hkj
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, hv k j,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj, zero_smul, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem

/-- Eigenvector action of Jordan deflation for an orthogonal spectral factorization
`V * diagonal lam * Vᵀ`: deflating along column `j₀` annihilates column `j₀` and preserves
column `j ≠ j₀` with eigenvalue `lam j`. -/
theorem jordanDeflate_mul_diagonal_mul_transpose_mulVec {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (j₀ : Fin n) :
    let v := fun k i ↦ V i k
    let S₂ := jordanDeflate (V * Matrix.diagonal lam * Vᵀ) (lam j₀) (v j₀)
    S₂ *ᵥ v j₀ = 0 ∧ ∀ j ≠ j₀, S₂ *ᵥ v j = lam j • v j := by
  intro v S₂
  have hgram : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hv : ∀ a b : Fin n, dotProduct (v a) (v b) = if a = b then 1 else 0 := by
    intro a b
    have hent := congrFun (congrFun hgram a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, v] using
      hent
  have hsum : V * Matrix.diagonal lam * Vᵀ =
      ∑ j : Fin n, lam j • Matrix.vecMulVec (v j) (v j) :=
    mul_diagonal_mul_transpose_eq_sum_vecMulVec V lam
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simpa only [S₂, hsum] using jordanDeflate_mulVec_zero lam v hv j₀
  · simpa only [S₂, hsum] using jordanDeflate_mulVec_of_ne lam v hv hj

/-- Spectral power identity: for any orthogonal matrix `V ∈ orthogonalGroup (Fin n) ℝ` and
diagonal matrix `Λ`, `(V * diagonal Λ * Vᵀ) ^ q = V * diagonal (fun j ↦ Λ j ^ q) * Vᵀ` for all
`q : ℕ`. -/
theorem orthogonal_conj_diagonal_pow {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (Λ : Fin n → ℝ) (q : ℕ) :
    (V * Matrix.diagonal Λ * Vᵀ) ^ q = V * Matrix.diagonal (fun j ↦ Λ j ^ q) * Vᵀ := by
  have hV_left : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hV_right : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  induction q with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hV_right]
  | succ q ih =>
    rw [pow_succ, ih]
    calc
      V * Matrix.diagonal (fun j ↦ Λ j ^ q) * Vᵀ * (V * Matrix.diagonal Λ * Vᵀ)
          = V * Matrix.diagonal (fun j ↦ Λ j ^ q) * (Vᵀ * V) * Matrix.diagonal Λ * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun j ↦ Λ j ^ q) * Matrix.diagonal Λ) * Vᵀ := by
            rw [hV_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun j ↦ Λ j ^ (q + 1)) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]

/-- Nonnegative antitone spectra remain antitone under taking `q`-th powers. -/
theorem antitone_pow_of_nonneg {n : ℕ} {Λ : Fin n → ℝ} (hnn : ∀ j, 0 ≤ Λ j)
    (hanti : Antitone Λ) (q : ℕ) :
    Antitone (fun j ↦ Λ j ^ q) :=
  fun _ b hab ↦ pow_le_pow_left₀ (hnn b) (hanti hab) q

/-- Spectral power law for `Xᵀ * X` via a square compact SVD `D : CompactSVD m n n`
(such as a thin SVD when `n ≤ m`). -/
theorem transpose_mul_self_pow_eq_of_compactSVD {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) (q : ℕ) :
    (Xᵀ * X) ^ q = D.V * Matrix.diagonal (fun j ↦ (D.s j ^ 2) ^ q) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV_left : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hV_mem : D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hV_left
  have hgram : Xᵀ * X = D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc
      D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 3
            funext j
            exact (sq (D.s j)).symm
  rw [hgram]
  exact orthogonal_conj_diagonal_pow hV_mem (fun j ↦ D.s j ^ 2) q

/-- Normalized eigenvalues `j ↦ lam j / lam 0` of a nonnegative antitone spectrum are antitone
and lie in `[0, 1]`. -/
theorem antitone_div_head_of_antitone {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (h0 : 0 < lam ⟨0, hn⟩) (hnn : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) :
    Antitone (fun j ↦ lam j / lam ⟨0, hn⟩) ∧
      ∀ j : Fin n, 0 ≤ lam j / lam ⟨0, hn⟩ ∧ lam j / lam ⟨0, hn⟩ ≤ 1 := by
  refine ⟨fun a b hab ↦ div_le_div_of_nonneg_right (hanti hab) h0.le, fun j ↦ ?_⟩
  have hle : lam j ≤ lam ⟨0, hn⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  exact ⟨div_nonneg (hnn j) h0.le, (div_le_one h0).mpr hle⟩

/-- For `q : ℕ`, `j ↦ (lam j / lam 0) ^ q` is antitone and bounded in `[0, 1]`. -/
theorem pow_div_head_antitone_and_le_one {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (h0 : 0 < lam ⟨0, hn⟩) (hnn : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) (q : ℕ) :
    Antitone (fun j ↦ (lam j / lam ⟨0, hn⟩) ^ q) ∧
      ∀ j : Fin n, 0 ≤ (lam j / lam ⟨0, hn⟩) ^ q ∧ (lam j / lam ⟨0, hn⟩) ^ q ≤ 1 := by
  obtain ⟨hanti_div, hbounds⟩ := antitone_div_head_of_antitone hn h0 hnn hanti
  refine ⟨antitone_pow_of_nonneg (fun j ↦ (hbounds j).1) hanti_div q, fun j ↦ ?_⟩
  exact ⟨pow_nonneg (hbounds j).1 q, pow_le_one₀ (hbounds j).1 (hbounds j).2⟩

/-- For `1 ≤ q` and all `j : Fin n`, `(lam j / lam 0) ^ q ≤ lam j / lam 0`. -/
theorem pow_div_head_le_div_head {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (h0 : 0 < lam ⟨0, hn⟩) (hnn : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) {q : ℕ} (hq : 1 ≤ q)
    (j : Fin n) :
    (lam j / lam ⟨0, hn⟩) ^ q ≤ lam j / lam ⟨0, hn⟩ := by
  have hbounds := (antitone_div_head_of_antitone hn h0 hnn hanti).2 j
  exact pow_le_of_le_one hbounds.1 hbounds.2 (Nat.one_le_iff_ne_zero.mp hq)

end DeflationAndPowers

/-! ### 2. Frobenius Norm, Truncated SVD Error, and Projection Identity (Eqs. (11)–(13)) -/

section FrobeniusAndTruncation

open scoped Matrix.Norms.Frobenius

private lemma frobenius_real_inner_smul_right {m n : ℕ} (r : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- Squared Frobenius norm as sum of squared entries and Gram traces:
`‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 = (Xᵀ * X).trace = (X * Xᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 ∧
      ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 = (Xᵀ * X).trace ∧
      (Xᵀ * X).trace = (X * Xᵀ).trace := by
  have h1 : ‖X‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [← sq]
  have h2 : ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 = (Xᵀ * X).trace := by
    rw [Matrix.trace, Finset.sum_comm]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact ⟨h1, h2, Matrix.trace_mul_comm Xᵀ X⟩

/-- For any compact SVD `D.IsCompactSVD X`,
`‖X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 = (Xᵀ * X).trace = (X * Xᵀ).trace = ∑ j, D.s j ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq {m n p : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n p} (hD : D.IsCompactSVD X) :
    ‖X‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, X i j ^ 2 ∧
      ‖X‖ ^ 2 = (Xᵀ * X).trace ∧
      ‖X‖ ^ 2 = (X * Xᵀ).trace ∧
      ‖X‖ ^ 2 = ∑ j : Fin p, D.s j ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := frobenius_norm_sq_eq_trace X
  exact ⟨h1, h1.trans h2, h1.trans (h2.trans h3), h1.trans hD.sum_sq_eq_sum_sq_entries.symm⟩

/-- Rank-`r` truncated singular-value partial sum `∑_{j < r} s_j • u_j v_jᵀ` associated with a
compact SVD `D`. -/
noncomputable def svdTruncSum {m n p : ℕ} (D : Matrix.CompactSVD m n p) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < r),
    D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun k ↦ D.V k j)

/-- Definitional expansion of `svdTruncSum`. -/
theorem svdTruncSum_def {m n p : ℕ} (D : Matrix.CompactSVD m n p) (r : ℕ) :
    svdTruncSum D r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < r),
        D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun k ↦ D.V k j) := rfl

private lemma frobenius_inner_vecMulVec_of_compactSVD {m n p : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n p} (hD : D.IsCompactSVD X)
    (a b : Fin p) :
    ⟪Matrix.vecMulVec (fun i ↦ D.U i a) (fun k ↦ D.V k a),
      Matrix.vecMulVec (fun i ↦ D.U i b) (fun k ↦ D.V k b)⟫_ℝ =
      if a = b then 1 else 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hsep :
      ∑ i : Fin m, ∑ k : Fin n,
          Matrix.vecMulVec (fun i ↦ D.U i a) (fun k ↦ D.V k a) i k *
            Matrix.vecMulVec (fun i ↦ D.U i b) (fun k ↦ D.V k b) i k =
        (∑ i : Fin m, D.U i a * D.U i b) * (∑ k : Fin n, D.V k a * D.V k b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    ring
  rw [hsep]
  change dotProduct (fun i ↦ D.U i a) (fun i ↦ D.U i b) *
      dotProduct (fun k ↦ D.V k a) (fun k ↦ D.V k b) = if a = b then 1 else 0
  rw [hD.dotProduct_col_U a b, hD.dotProduct_col_V a b]
  split_ifs <;> norm_num

/-- Squared Frobenius error of the rank-`r` truncated SVD sum `svdTruncSum D r` equals the tail
sum `∑_{j ≥ r} D.s j ^ 2`. -/
theorem frobenius_norm_sub_svdTruncSum_sq {m n p : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n p} (hD : D.IsCompactSVD X) (r : ℕ) :
    ‖X - svdTruncSum D r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ)), D.s j ^ 2 := by
  let f : Fin p → Matrix (Fin m) (Fin n) ℝ :=
    fun j ↦ D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun k ↦ D.V k j)
  have hX : X = ∑ j : Fin p, f j := hD.eq_sum_smul_vecMulVec
  have hsplit : X = svdTruncSum D r +
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ)), f j := by
    rw [hX, svdTruncSum_def]
    have hnot : (Finset.univ.filter fun j : Fin p ↦ r ≤ (j : ℕ)) =
        Finset.univ.filter (fun j : Fin p ↦ ¬ (j : ℕ) < r) := by
      ext j; simp [not_lt]
    rw [hnot]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ (j : ℕ) < r) f).symm
  have hdiff : X - svdTruncSum D r =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ)), f j := by
    rw [hsplit, add_sub_cancel_left]
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [inner_sum, Finset.sum_eq_single a]
  · dsimp only [f]
    rw [Matrix.frobenius_inner_smul_left, frobenius_real_inner_smul_right,
      frobenius_inner_vecMulVec_of_compactSVD hD, conj_trivial,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sq]
  · intro b _ hba
    dsimp only [f]
    rw [Matrix.frobenius_inner_smul_left, frobenius_real_inner_smul_right,
      frobenius_inner_vecMulVec_of_compactSVD hD, conj_trivial,
      ite_eq_right_iff.mpr fun h ↦ absurd h hba.symm, mul_zero, mul_zero]
  · intro hna
    exact absurd ha hna

/-- Squared Frobenius error of `X.truncatedSVD r` equals the tail sum of squared operator
singular values. -/
theorem frobenius_norm_sub_truncatedSVD_sq_eq_tail {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) :
    ‖X - X.truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin X).singularValues j) ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq X r]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min n m := by
    rw [Fintype.card_fin, Fintype.card_fin]
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) ?_ ?_ ?_ ?_
  · intro j hj
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
  · intro a _ b _ hab
    exact (Fin.cast_injective hcard) hab
  · intro b hb
    refine ⟨Fin.cast hcard.symm b, ?_, by ext; rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hb
  · intro j _
    rfl

/-- Eckart–Young Frobenius optimality for `Matrix.truncatedSVD`: among all matrices `B` of rank
at most `r`, `X.truncatedSVD r` minimizes `‖X - B‖ ^ 2` and satisfies
`(X.truncatedSVD r).rank ≤ r`. -/
theorem eckartYoung_frobenius_truncatedSVD {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    (X.truncatedSVD r).rank ≤ r ∧
      ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ r →
        ‖X - X.truncatedSVD r‖ ^ 2 ≤ ‖X - B‖ ^ 2 := by
  refine ⟨Matrix.rank_truncatedSVD_le X r, fun B hB ↦ ?_⟩
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq X r]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X hB

/-- If `D : CompactSVD m n n` is a compact SVD of `X` with inner dimension `n`, then
`X = X * D.V * D.Vᵀ`. -/
theorem eq_mul_mul_transpose_of_compactSVD {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) :
    X = X * D.V * D.Vᵀ := by
  have hV_left : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hV_right : D.V * D.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hV_left)
  rw [Matrix.mul_assoc, hV_right, Matrix.mul_one]

/-- Subspace characterization of exact projection: for any `W : Matrix (Fin n) (Fin r) ℝ`
with orthonormal columns, `X - X * W * Wᵀ = 0` if and only if
`LinearMap.range Xᵀ.mulVecLin ≤ LinearMap.range W.mulVecLin`. -/
theorem sub_mul_mul_transpose_eq_zero_iff_range_le {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    X - X * W * Wᵀ = 0 ↔ LinearMap.range Xᵀ.mulVecLin ≤ LinearMap.range W.mulVecLin := by
  have hWtW : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have ht : X - X * W * Wᵀ = 0 ↔ Xᵀ - W * Wᵀ * Xᵀ = 0 := by
    have htr : (X - X * W * Wᵀ)ᵀ = Xᵀ - W * Wᵀ * Xᵀ := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    refine ⟨fun h ↦ by rw [← htr, h, Matrix.transpose_zero], fun h ↦ ?_⟩
    have h' : (Xᵀ - W * Wᵀ * Xᵀ)ᵀ = 0 := by rw [h, Matrix.transpose_zero]
    rwa [← htr, Matrix.transpose_transpose] at h'
  rw [ht]
  have hlin : Xᵀ - W * Wᵀ * Xᵀ = 0 ↔ (Xᵀ - W * Wᵀ * Xᵀ).mulVecLin = 0 := by
    refine ⟨fun h ↦ by rw [h, Matrix.mulVecLin_zero], fun h ↦ ?_⟩
    ext i j
    have hij : (Xᵀ - W * Wᵀ * Xᵀ).mulVecLin (Pi.single j 1) i = 0 := by
      rw [h]
      rfl
    change ((Xᵀ - W * Wᵀ * Xᵀ) *ᵥ Pi.single j 1) i = 0 at hij
    simpa using hij
  rw [hlin]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
  · rcases hv with ⟨y, rfl⟩
    have h0 := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) ↦ f y) h
    simp only [LinearMap.zero_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at h0
    refine ⟨Wᵀ *ᵥ (Xᵀ *ᵥ y), ?_⟩
    change W *ᵥ (Wᵀ *ᵥ (Xᵀ *ᵥ y)) = Xᵀ *ᵥ y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← h0]
  · refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.zero_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
    obtain ⟨z, hz⟩ := h ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hz
    have hinner : Wᵀ *ᵥ (W *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, hWtW, Matrix.one_mulVec]
    have hproj : W *ᵥ (Wᵀ *ᵥ (Xᵀ *ᵥ y)) = Xᵀ *ᵥ y := by
      rw [← hz, hinner]
    rw [← hproj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end FrobeniusAndTruncation

/-! ### 3. Optimization Objective, Lagrangian, Trace Identities, and Gradient (§2.1) -/

section Optimization

open scoped Matrix.Norms.Frobenius

/-- Unconstrained Frobenius projection objective
`J(W) = (1 / 2) * ‖X - X * W * Wᵀ‖_F ^ 2`. -/
noncomputable def psvdObjective {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - X * W * Wᵀ‖ ^ 2

/-- Definitional expansion of `psvdObjective`. -/
theorem psvdObjective_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    psvdObjective X W = (1 / 2 : ℝ) * ‖X - X * W * Wᵀ‖ ^ 2 := rfl

/-- Entrywise sum-of-squares formula for `psvdObjective`. -/
theorem psvdObjective_eq_sum_sq {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    psvdObjective X W = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n, (X - X * W * Wᵀ) i j ^ 2 := by
  rw [psvdObjective_def, (frobenius_norm_sq_eq_trace (X - X * W * Wᵀ)).1]

/-- Penalty Lagrangian `L(W, Υ) = J(W) - ‖Υ * (Wᵀ * W - 1)‖_F ^ 2` for the
orthogonality-constrained projection problem. -/
noncomputable def psvdLagrangian {m n r s : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (Υ : Matrix (Fin s) (Fin r) ℝ) : ℝ :=
  psvdObjective X W - ‖Υ * (Wᵀ * W - 1)‖ ^ 2

/-- Definitional expansion of `psvdLagrangian`. -/
theorem psvdLagrangian_def {m n r s : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) (Υ : Matrix (Fin s) (Fin r) ℝ) :
    psvdLagrangian X W Υ = psvdObjective X W - ‖Υ * (Wᵀ * W - 1)‖ ^ 2 := rfl

/-- When `W.IsOrthonormalCols`, the constraint penalty `‖Wᵀ * W - 1‖ ^ 2` vanishes and
`psvdLagrangian X W Υ = psvdObjective X W`. -/
theorem frobenius_norm_sq_gram_sub_one_of_isOrthonormalCols {m n r s : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols)
    (Υ : Matrix (Fin s) (Fin r) ℝ) :
    ‖Wᵀ * W - 1‖ ^ 2 = 0 ∧ psvdLagrangian X W Υ = psvdObjective X W := by
  have hgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  simp [psvdLagrangian_def, hgram]

/-- Orthonormal-column trace identities: for any `W.IsOrthonormalCols`, `‖X - X * W * Wᵀ‖ ^ 2`
equals `(X * Xᵀ - X * W * Wᵀ * Xᵀ).trace`, `(X * Xᵀ).trace - (X * W * (X * W)ᵀ).trace`, and
`‖X‖ ^ 2 - (Wᵀ * (Xᵀ * X) * W).trace`. -/
theorem frobenius_norm_sq_sub_proj_eq_trace {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    ‖X - X * W * Wᵀ‖ ^ 2 = (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace =
        (X * Xᵀ).trace - (X * W * (X * W)ᵀ).trace ∧
      (X * Xᵀ).trace - (X * W * (X * W)ᵀ).trace =
        ‖X‖ ^ 2 - (Wᵀ * (Xᵀ * X) * W).trace := by
  have hgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hprod : (X - X * W * Wᵀ) * (X - X * W * Wᵀ)ᵀ = X * Xᵀ - X * W * Wᵀ * Xᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      (X - X * W * Wᵀ) * (Xᵀ - W * (Wᵀ * Xᵀ))
          = X * Xᵀ - X * W * (Wᵀ * Xᵀ) - X * W * Wᵀ * Xᵀ +
              X * W * (Wᵀ * W) * (Wᵀ * Xᵀ) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = X * Xᵀ - X * W * Wᵀ * Xᵀ := by
            rw [hgram, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
            abel
  have h1 : ‖X - X * W * Wᵀ‖ ^ 2 = (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
    obtain ⟨ha, hb, hc⟩ := frobenius_norm_sq_eq_trace (X - X * W * Wᵀ)
    rw [ha, hb, hc, hprod]
  have h2 : (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace =
      (X * Xᵀ).trace - (X * W * (X * W)ᵀ).trace := by
    rw [Matrix.trace_sub, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hXnorm : (X * Xᵀ).trace = ‖X‖ ^ 2 := by
    obtain ⟨ha, hb, hc⟩ := frobenius_norm_sq_eq_trace X
    exact (ha.trans (hb.trans hc)).symm
  have htr_comm : (X * W * (X * W)ᵀ).trace = (Wᵀ * (Xᵀ * X) * W).trace := by
    rw [Matrix.transpose_mul, Matrix.trace_mul_comm (X * W) (Wᵀ * Xᵀ)]
    simp only [Matrix.mul_assoc]
  have h3 : (X * Xᵀ).trace - (X * W * (X * W)ᵀ).trace =
      ‖X‖ ^ 2 - (Wᵀ * (Xᵀ * X) * W).trace := by
    rw [hXnorm, htr_comm]
  exact ⟨h1, h2, h3⟩

/-- Top-`r` singular subspace attainment: if `D` is an ordered thin SVD of `X` and `W` consists
of the first `r` right singular vectors of `D` (`r ≤ min m n`), then `W.IsOrthonormalCols` and
`(X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = ∑_{j ≥ r} D.s j ^ 2`. -/
theorem trace_sub_proj_eq_sum_sq_of_orderedThinSVD {m n r : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD X) (hr : r ≤ min m n) :
    let W : Matrix (Fin n) (Fin r) ℝ := D.V.submatrix id (Fin.castLE hr)
    W.IsOrthonormalCols ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ r ≤ (j : ℕ)), D.s j ^ 2 := by
  intro W
  have hV_gram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun hV_gram (Fin.castLE hr a)) (Fin.castLE hr b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      (Fin.castLE_injective hr).eq_iff] at hab ⊢
    exact hab
  obtain ⟨_, h2, h3⟩ := frobenius_norm_sq_sub_proj_eq_trace X hW
  have hXnorm : ‖X‖ ^ 2 = ∑ j : Fin (min m n), D.s j ^ 2 :=
    (frobenius_norm_sq_eq_sum_sq hD.1).2.2.2
  have hdiag : Wᵀ * (Xᵀ * X) * W =
      Matrix.diagonal (fun a : Fin r ↦ D.s (Fin.castLE hr a) ^ 2) := by
    ext a b
    have hmulVec : (Xᵀ * X) *ᵥ (fun i ↦ W i b) =
        (D.s (Fin.castLE hr b) ^ 2) • (fun i ↦ W i b) := by
      simpa only [W, Matrix.submatrix_apply, id_eq] using
        hD.1.transpose_mul_self_mulVec_col_V (Fin.castLE hr b)
    have hdot : dotProduct (fun i ↦ W i a) (fun i ↦ W i b) = if a = b then 1 else 0 := by
      have hdotV := hD.1.dotProduct_col_V (Fin.castLE hr a) (Fin.castLE hr b)
      simpa only [W, Matrix.submatrix_apply, id_eq, (Fin.castLE_injective hr).eq_iff] using
        hdotV
    have hcol : (Wᵀ * (Xᵀ * X) * W) a b =
        dotProduct (fun i ↦ W i a) ((Xᵀ * X) *ᵥ (fun i ↦ W i b)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply]
      rfl
    rw [hcol, hmulVec, dotProduct_smul, smul_eq_mul, hdot, Matrix.diagonal_apply]
    split_ifs with hab
    · subst hab; ring
    · simp
  have hWtr : (Wᵀ * (Xᵀ * X) * W).trace =
      ∑ a : Fin r, D.s (Fin.castLE hr a) ^ 2 := by
    rw [hdiag, Matrix.trace_diagonal]
  have hsplit : ∑ j : Fin (min m n), D.s j ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < r), D.s j ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ r ≤ (j : ℕ)), D.s j ^ 2) := by
    have hnot : (Finset.univ.filter fun j : Fin (min m n) ↦ r ≤ (j : ℕ)) =
        Finset.univ.filter (fun j : Fin (min m n) ↦ ¬ (j : ℕ) < r) := by
      ext j; simp [not_lt]
    rw [hnot]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (min m n) ↦ (j : ℕ) < r) (fun j ↦ D.s j ^ 2)).symm
  have hhead : ∑ a : Fin r, D.s (Fin.castLE hr a) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < r), D.s j ^ 2 := by
    refine Finset.sum_bij (fun a _ ↦ Fin.castLE hr a) ?_ ?_ ?_ ?_
    · intro a _; simp [a.2]
    · intro a _ b _ hab; exact Fin.castLE_injective hr hab
    · intro j hj
      have hjr : (j : ℕ) < r := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j, hjr⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  refine ⟨hW, ?_⟩
  rw [h2, h3, hXnorm, hWtr, hsplit, hhead, add_sub_cancel_left]

/-- Eckart–Young lower bound for the constrained objective: for any
`W : Matrix (Fin n) (Fin r) ℝ` with orthonormal columns, the tail sum of squared singular values
bounds `(X * Xᵀ - X * W * Wᵀ * Xᵀ).trace` from below. -/
theorem sum_sq_singularValues_le_trace_sub_proj {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin X).singularValues j) ^ 2 ≤
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
  have hrank : (X * W * Wᵀ).rank ≤ r := by
    calc (X * W * Wᵀ).rank ≤ Wᵀ.rank := Matrix.rank_mul_le_right (X * W) Wᵀ
      _ ≤ r := by simpa only [Fintype.card_fin] using Wᵀ.rank_le_card_height
  have h1 := (frobenius_norm_sq_sub_proj_eq_trace X hW).1
  rw [← h1]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min n m := by
    rw [Fintype.card_fin, Fintype.card_fin]
  have hlow := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X hrank
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin X).singularValues j) ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ r ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin X).singularValues j) ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j) ?_ ?_ ?_ ?_
    · intro j hj; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hj
    · intro a _ b _ hab; exact Fin.cast_injective hcard.symm hab
    · intro b hb
      refine ⟨Fin.cast hcard b, ?_, by ext; rfl⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] using hb
    · intro _ _; rfl
  rw [hsum]
  exact hlow

/-- Exact unconstrained Frobenius gradient of `J(W) = (1 / 2) * ‖X - X * W * Wᵀ‖_F ^ 2`:
`∇J(W) = -2 • (Xᵀ * X * W) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W)`. -/
def psvdObjectiveGrad {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  -((2 : ℝ) • ((Xᵀ * X) * W)) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W)

/-- Definitional expansion of `psvdObjectiveGrad`. -/
theorem psvdObjectiveGrad_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    psvdObjectiveGrad X W =
      -((2 : ℝ) • ((Xᵀ * X) * W)) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W) := rfl

/-- On the Stiefel manifold `Wᵀ * W = 1`, `psvdObjectiveGrad X W` simplifies to the Riemannian
Stiefel gradient `-(1 - W * Wᵀ) * (Xᵀ * X) * W`. -/
theorem psvdObjectiveGrad_of_isOrthonormalCols {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    psvdObjectiveGrad X W = -(1 - W * Wᵀ) * (Xᵀ * X) * W := by
  have hgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  rw [psvdObjectiveGrad_def, hgram, Matrix.mul_one, two_smul]
  simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Exact directional derivative of `psvdObjective`: for all `X`, `W`, and perturbation `H`,
`t ↦ psvdObjective X (W + t • H)` has derivative `⟪psvdObjectiveGrad X W, H⟫_ℝ` at `t = 0`. -/
theorem hasDerivAt_psvdObjective_add_smul {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W H : Matrix (Fin n) (Fin r) ℝ) :
    HasDerivAt (fun t : ℝ ↦ psvdObjective X (W + t • H)) (⟪psvdObjectiveGrad X W, H⟫_ℝ) 0 := by
  let A : Matrix (Fin m) (Fin n) ℝ := X - X * W * Wᵀ
  let B : Matrix (Fin m) (Fin n) ℝ := -(X * W * Hᵀ + X * H * Wᵀ)
  let C : Matrix (Fin m) (Fin n) ℝ := -(X * H * Hᵀ)
  have hres : ∀ t : ℝ, X - X * (W + t • H) * (W + t • H)ᵀ = A + t • B + t ^ 2 • C := by
    intro t
    simp only [A, B, C, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hpoly : ∀ t : ℝ, psvdObjective X (W + t • H) =
      (1 / 2 : ℝ) * ⟪A, A⟫_ℝ +
        t * ⟪A, B⟫_ℝ +
        t ^ 2 * ((1 / 2 : ℝ) * ⟪B, B⟫_ℝ + ⟪A, C⟫_ℝ) +
        t ^ 3 * ⟪B, C⟫_ℝ +
        t ^ 4 * ((1 / 2 : ℝ) * ⟪C, C⟫_ℝ) := by
    intro t
    rw [psvdObjective_def, hres t, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, Matrix.frobenius_inner_smul_left,
      frobenius_real_inner_smul_right, conj_trivial]
    have hAB : ⟪B, A⟫_ℝ = ⟪A, B⟫_ℝ := real_inner_comm A B
    have hAC : ⟪C, A⟫_ℝ = ⟪A, C⟫_ℝ := real_inner_comm A C
    have hBC : ⟪C, B⟫_ℝ = ⟪B, C⟫_ℝ := real_inner_comm B C
    rw [hAB, hAC, hBC]
    ring
  have hinner_grad : ⟪A, B⟫_ℝ = ⟪psvdObjectiveGrad X W, H⟫_ℝ := by
    let S : Matrix (Fin n) (Fin n) ℝ := Xᵀ * X
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAt : Aᵀ = Xᵀ - W * Wᵀ * Xᵀ := by
      simp only [A, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have h1 : (Aᵀ * (X * W * Hᵀ)).trace =
        (Hᵀ * (S * W - W * (Wᵀ * S * W))).trace := by
      rw [Matrix.trace_mul_comm Aᵀ (X * W * Hᵀ)]
      rw [show (X * W * Hᵀ * Aᵀ).trace = (Hᵀ * (Aᵀ * (X * W))).trace by
          rw [Matrix.mul_assoc (X * W) Hᵀ Aᵀ, Matrix.trace_mul_comm (X * W) (Hᵀ * Aᵀ)]
          simp only [Matrix.mul_assoc]]
      congr 1
      rw [hAt, Matrix.sub_mul]
      simp only [S, Matrix.mul_assoc]
    have h2 : (Aᵀ * (X * H * Wᵀ)).trace =
        (Hᵀ * (S * W - S * W * (Wᵀ * W))).trace := by
      have hcomm1 : (Aᵀ * (X * H * Wᵀ)).trace = (Wᵀ * (Aᵀ * X) * H).trace := by
        rw [Matrix.mul_assoc X H Wᵀ, ← Matrix.mul_assoc Aᵀ X (H * Wᵀ),
          Matrix.trace_mul_comm (Aᵀ * X) (H * Wᵀ), Matrix.mul_assoc H Wᵀ (Aᵀ * X),
          Matrix.trace_mul_comm H (Wᵀ * (Aᵀ * X)), Matrix.mul_assoc]
      have hcomm2 : (Wᵀ * (Aᵀ * X) * H).trace = (Hᵀ * (Xᵀ * A * W)).trace := by
        have htr : ((Wᵀ * (Aᵀ * X) * H).trace) = ((Wᵀ * (Aᵀ * X) * H)ᵀ).trace :=
          (Matrix.trace_transpose _).symm
        rw [htr]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hcomm1, hcomm2]
      congr 2
      simp only [A, Matrix.mul_sub, Matrix.sub_mul, S, Matrix.mul_assoc]
    have hLHS : (Aᵀ * B).trace =
        (Hᵀ * (-((2 : ℝ) • (S * W)) + S * W * (Wᵀ * W) + W * (Wᵀ * S * W))).trace := by
      simp only [B, Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add, h1, h2,
        Matrix.mul_sub, Matrix.trace_sub, two_smul]
      abel
    have htr : (Hᵀ * psvdObjectiveGrad X W).trace =
        ((psvdObjectiveGrad X W)ᵀ * H).trace := by
      rw [← Matrix.trace_transpose (Hᵀ * psvdObjectiveGrad X W), Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hLHS, ← htr]
    rfl
  have hfun : (fun t : ℝ ↦ psvdObjective X (W + t • H)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ⟪A, A⟫_ℝ + t * ⟪psvdObjectiveGrad X W, H⟫_ℝ +
        t ^ 2 * ((1 / 2 : ℝ) * ⟪B, B⟫_ℝ + ⟪A, C⟫_ℝ) +
        t ^ 3 * ⟪B, C⟫_ℝ + t ^ 4 * ((1 / 2 : ℝ) * ⟪C, C⟫_ℝ) := by
    ext t
    rw [hpoly t, hinner_grad]
  rw [hfun]
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * ⟪A, A⟫_ℝ) 0 0 := hasDerivAt_const 0 _
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * ⟪psvdObjectiveGrad X W, H⟫_ℝ)
      (⟪psvdObjectiveGrad X W, H⟫_ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (⟪psvdObjectiveGrad X W, H⟫_ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((1 / 2 : ℝ) * ⟪B, B⟫_ℝ + ⟪A, C⟫_ℝ)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * ⟪B, C⟫_ℝ) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).mul_const _)
  have hd4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 * ((1 / 2 : ℝ) * ⟪C, C⟫_ℝ)) 0 0 := by
    simpa using ((hasDerivAt_pow 4 (0 : ℝ)).mul_const _)
  simpa using (((hd0.fun_add hd1).fun_add hd2).fun_add hd3).fun_add hd4

/-- On the Stiefel tangent space (`Wᵀ * W = 1` and `Wᵀ * H + Hᵀ * W = 0`), the exact Frobenius
gradient `psvdObjectiveGrad X W` pairs identically with the surrogate trace-objective gradient
`-(Xᵀ * X * W)`. -/
theorem frobenius_inner_psvdObjectiveGrad_of_stiefelTangent {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {W H : Matrix (Fin n) (Fin r) ℝ}
    (hW : W.IsOrthonormalCols) (hT : Wᵀ * H + Hᵀ * W = 0) :
    ⟪psvdObjectiveGrad X W, H⟫_ℝ = ⟪-(Xᵀ * X * W), H⟫_ℝ := by
  let S : Matrix (Fin n) (Fin n) ℝ := Xᵀ * X
  let M : Matrix (Fin r) (Fin r) ℝ := Wᵀ * S * W
  have hM : Mᵀ = M := by
    simp only [M, S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have horth : ⟪W * M, H⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hM,
      Matrix.mul_assoc]
    have htr_symm : (M * (Wᵀ * H)).trace = (M * (Hᵀ * W)).trace := by
      have h1 : (M * (Wᵀ * H)).trace = ((M * (Wᵀ * H))ᵀ).trace :=
        (Matrix.trace_transpose _).symm
      rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
        Matrix.trace_mul_comm (Hᵀ * W) M]
    have hzero : (M * (Wᵀ * H + Hᵀ * W)).trace = 0 := by
      rw [hT, Matrix.mul_zero, Matrix.trace_zero]
    have hsum : (M * (Wᵀ * H)).trace + (M * (Wᵀ * H)).trace = 0 := by
      rw [← hzero, Matrix.mul_add, Matrix.trace_add, htr_symm]
    linarith
  rw [psvdObjectiveGrad_of_isOrthonormalCols X hW]
  have hdecomp : -(1 - W * Wᵀ) * (Xᵀ * X) * W = -(Xᵀ * X * W) + W * M := by
    simp only [M, S, Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hdecomp, inner_add_left, horth, add_zero]

/-- Exact directional derivative of the trace surrogate objective
`W ↦ (1 / 2) * (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace` along `H`, yielding `⟪-(Xᵀ * X * W), H⟫_ℝ`. -/
theorem hasDerivAt_traceObjective_add_smul {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W H : Matrix (Fin n) (Fin r) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (X * Xᵀ - X * (W + t • H) * (W + t • H)ᵀ * Xᵀ).trace)
      ⟪-(Xᵀ * X * W), H⟫_ℝ 0 := by
  let c0 : ℝ := (1 / 2 : ℝ) * (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace
  let c2 : ℝ := -(1 / 2 : ℝ) * (X * H * Hᵀ * Xᵀ).trace
  have htr_cross : (X * W * Hᵀ * Xᵀ).trace = (X * H * Wᵀ * Xᵀ).trace := by
    rw [← Matrix.trace_transpose (X * W * Hᵀ * Xᵀ)]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hinner : -(X * W * Hᵀ * Xᵀ).trace = ⟪-(Xᵀ * X * W), H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc (X * W * Hᵀ * Xᵀ).trace
        = (Xᵀ * (X * W * Hᵀ)).trace := Matrix.trace_mul_comm (X * W * Hᵀ) Xᵀ
      _ = ((Xᵀ * X * W) * Hᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Hᵀ * (Xᵀ * X * W)).trace := Matrix.trace_mul_comm (Xᵀ * X * W) Hᵀ
      _ = ((Hᵀ * (Xᵀ * X * W))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Wᵀ * (Xᵀ * X) * H).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hpoly :
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (X * Xᵀ - X * (W + t • H) * (W + t • H)ᵀ * Xᵀ).trace) =
        fun t : ℝ ↦ c0 + t * ⟪-(Xᵀ * X * W), H⟫_ℝ + t ^ 2 * c2 := by
    ext t
    have hmat : X * Xᵀ - X * (W + t • H) * (W + t • H)ᵀ * Xᵀ =
        (X * Xᵀ - X * W * Wᵀ * Xᵀ) + t • (-(X * W * Hᵀ * Xᵀ + X * H * Wᵀ * Xᵀ)) +
          t ^ 2 • (-(X * H * Hᵀ * Xᵀ)) := by
      ext i j
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, sq]
      ring
    rw [hmat, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_add, ← htr_cross]
    dsimp only [c0, c2]
    rw [← hinner]
    simp only [smul_eq_mul]
    ring
  rw [hpoly]
  have hd0 : HasDerivAt (fun _ : ℝ ↦ c0) 0 0 := hasDerivAt_const 0 c0
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * ⟪-(Xᵀ * X * W), H⟫_ℝ) ⟪-(Xᵀ * X * W), H⟫_ℝ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪-(Xᵀ * X * W), H⟫_ℝ
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
  simpa using (hd0.fun_add hd1).fun_add hd2

end Optimization

/-! ### 4. Shifted Gram Operator, Algorithms 1–3, and Convergence Guarantees (§2.2–2.3, Annexes) -/

section AlgorithmsAndConvergence

open scoped Matrix.Norms.Frobenius

/-- Shifted power-Gram operator `G := 1 + η • (Xᵀ * X) ^ q`. -/
def shiftedGram {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + η • (Xᵀ * X) ^ q

/-- Definitional expansion of `shiftedGram`. -/
theorem shiftedGram_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ) :
    shiftedGram X q η = 1 + η • (Xᵀ * X) ^ q := rfl

/-- Shifted eigenpair correspondence: for `η ≠ 0`, `z` is an eigenvector of `1 + η • A` with
eigenvalue `γ` if and only if `z` is an eigenvector of `A` with eigenvalue `(γ - 1) / η`. -/
theorem shiftedGram_eigenpair_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {η : ℝ} (hη : η ≠ 0)
    (γ : ℝ) (z : Fin n → ℝ) :
    (1 + η • A) *ᵥ z = γ • z ↔ A *ᵥ z = ((γ - 1) / η) • z := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : η • (A *ᵥ z) = (γ - 1) • z := by
      calc η • (A *ᵥ z) = (z + η • (A *ᵥ z)) - z := (add_sub_cancel_left z _).symm
        _ = γ • z - z := by rw [h]
        _ = (γ - 1) • z := by rw [sub_smul, one_smul]
    calc A *ᵥ z = η⁻¹ • (η • (A *ᵥ z)) := (inv_smul_smul₀ hη _).symm
      _ = η⁻¹ • ((γ - 1) • z) := by rw [hsub]
      _ = ((γ - 1) / η) • z := by rw [smul_smul, div_eq_inv_mul]
  · calc z + η • (A *ᵥ z) = z + η • (((γ - 1) / η) • z) := by rw [h]
      _ = z + (γ - 1) • z := by rw [smul_smul, mul_div_cancel₀ _ hη]
      _ = γ • z := by rw [sub_smul, one_smul, add_sub_cancel]

/-- Spectral diagonalization of `shiftedGram X q η` from any orthogonal diagonalization of
`Xᵀ * X`. -/
theorem shiftedGram_eq_conj_diagonal {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (Λ : Fin n → ℝ)
    (hgram : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ) (q : ℕ) (η : ℝ) :
    shiftedGram X q η = V * Matrix.diagonal (fun j ↦ 1 + η * Λ j ^ q) * Vᵀ := by
  have hV_right : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ) =
      V * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hV_right]
  rw [shiftedGram_def, hgram, orthogonal_conj_diagonal_pow hV Λ q]
  calc 1 + η • (V * Matrix.diagonal (fun j ↦ Λ j ^ q) * Vᵀ)
      = V * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Vᵀ +
          V * (η • Matrix.diagonal (fun j ↦ Λ j ^ q)) * Vᵀ := by
        conv_lhs => enter [1]; rw [hid]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = V * (Matrix.diagonal (fun _ ↦ (1 : ℝ)) + η • Matrix.diagonal (fun j ↦ Λ j ^ q)) *
          Vᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul]
    _ = V * Matrix.diagonal (fun j ↦ 1 + η * Λ j ^ q) * Vᵀ := by
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij]

/-- Specialization of `shiftedGram_eq_conj_diagonal` to a square compact SVD
`D : CompactSVD m n n`. -/
theorem shiftedGram_eq_conj_diagonal_of_compactSVD {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) (q : ℕ) (η : ℝ) :
    shiftedGram X q η = D.V * Matrix.diagonal (fun j ↦ 1 + η * (D.s j ^ 2) ^ q) * D.Vᵀ := by
  have hV_left : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hV_mem : D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hV_left
  have hgram : Xᵀ * X = D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
    have hpow1 := transpose_mul_self_pow_eq_of_compactSVD hD 1
    simpa only [pow_one] using hpow1
  exact shiftedGram_eq_conj_diagonal X hV_mem (fun j ↦ D.s j ^ 2) hgram q η

/-- For `0 ≤ η` and `0 ≤ lam`, every shifted eigenvalue `1 + η * lam ^ q` satisfies
`1 ≤ 1 + η * lam ^ q` and hence is strictly positive. -/
theorem shiftedGram_eigenvalue_ge_one {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam) (q : ℕ) :
    1 ≤ 1 + η * lam ^ q ∧ 0 < 1 + η * lam ^ q := by
  have hnn : 0 ≤ η * lam ^ q := mul_nonneg hη (pow_nonneg hlam q)
  exact ⟨le_add_of_nonneg_right hnn, by linarith⟩

/-- For every `η > 0` and `q : ℕ`, `shiftedGram X q η` is symmetric positive definite, even when
`X` is rank-deficient. -/
theorem shiftedGram_posDef {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {η : ℝ} (hη : 0 < η)
    (q : ℕ) :
    (shiftedGram X q η).PosDef :=
  Matrix.posDef_one_add_smul_transpose_mul_self_pow X hη q

/-- For every `η > 0` and `q : ℕ`, `shiftedGram X q η` is invertible (`IsUnit`). -/
theorem shiftedGram_isUnit {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {η : ℝ} (hη : 0 < η)
    (q : ℕ) :
    IsUnit (shiftedGram X q η) :=
  (shiftedGram_posDef X hη q).isUnit

/-- Orthogonal subspace gradient-power iteration:
`W^(0) := W₀`, `W^(t+1) := mgsQRQ (shiftedGram X q η * W^(t))`. -/
noncomputable def psvdIterate {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    (W₀ : Matrix (Fin n) (Fin r) ℝ) : ℕ → Matrix (Fin n) (Fin r) ℝ :=
  Matrix.subspaceIter (shiftedGram X q η) W₀

/-- Definitional expansion of `psvdIterate`. -/
theorem psvdIterate_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    (W₀ : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    psvdIterate X q η W₀ t = Matrix.subspaceIter (shiftedGram X q η) W₀ t := rfl

@[simp, grind =]
theorem psvdIterate_zero {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    (W₀ : Matrix (Fin n) (Fin r) ℝ) :
    psvdIterate X q η W₀ 0 = W₀ :=
  Matrix.subspaceIter_zero (shiftedGram X q η) W₀

@[simp, grind =]
theorem psvdIterate_succ {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    (W₀ : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) :
    psvdIterate X q η W₀ (t + 1) =
      Matrix.mgsQRQ (shiftedGram X q η * psvdIterate X q η W₀ t) :=
  Matrix.subspaceIter_succ (shiftedGram X q η) W₀ t

/-- Modified Gram–Schmidt thin QR factorization:
`W = mgsQRQ W * mgsQRR W`, upper triangularity of `mgsQRR W`, column orthonormality
`(mgsQRQ W)ᵀ * mgsQRQ W = 1`, invertibility of `mgsQRR W`, and range preservation under full
column rank. -/
theorem mgs_thin_qr_correct {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : Function.Injective W.mulVec) :
    W = Matrix.mgsQRQ W * Matrix.mgsQRR W ∧
      (Matrix.mgsQRR W).IsUpperTriangular ∧
      (∀ j : Fin n, 0 < Matrix.mgsQRR W j j) ∧
      (Matrix.mgsQRQ W).IsOrthonormalCols ∧
      IsUnit (Matrix.mgsQRR W) ∧
      LinearMap.range (Matrix.mgsQRQ W).mulVecLin = LinearMap.range W.mulVecLin :=
  ⟨Matrix.mgsQR_eq_mul W, Matrix.isUpperTriangular_mgsQRR W, Matrix.mgsQRR_diag_pos hW,
    Matrix.mgsQRQ_isOrthonormalCols hW, Matrix.isUnit_mgsQRR hW, Matrix.range_mgsQRQ_eq hW⟩

/-- `psvdIterate` preserves column orthonormality at every iteration `t : ℕ` whenever `η > 0`
and `W₀.IsOrthonormalCols`. -/
theorem psvdIterate_isOrthonormalCols {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ)
    {η : ℝ} (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols)
    (t : ℕ) :
    (psvdIterate X q η W₀ t).IsOrthonormalCols :=
  Matrix.subspaceIter_isOrthonormalCols (shiftedGram_posDef X hη q) hW₀ t

/-- One-step monotonic Rayleigh trace ascent for `psvdIterate`: for `η > 0` and
`W₀.IsOrthonormalCols`,
`((W^(t))ᵀ * G * W^(t)).trace ≤ ((W^(t+1))ᵀ * G * W^(t+1)).trace`. -/
theorem trace_psvdIterate_step_le {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) {η : ℝ}
    (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols) (t : ℕ) :
    let G := shiftedGram X q η
    let Wt := psvdIterate X q η W₀ t
    let Wt1 := psvdIterate X q η W₀ (t + 1)
    (Wtᵀ * G * Wt).trace ≤ (Wt1ᵀ * G * Wt1).trace := by
  intro G Wt Wt1
  have hG : G.PosDef := shiftedGram_posDef X hη q
  have hWt : Wt.IsOrthonormalCols := psvdIterate_isOrthonormalCols X q hη hW₀ t
  have hGWt : Function.Injective (G * Wt).mulVec := hWt.mulVec_injective_of_posDef hG
  have hstep := Matrix.trace_subspaceIter_one_le hG.posSemidef hWt hGWt
  simpa only [Wt1, psvdIterate_succ, Matrix.subspaceIter_succ, Matrix.subspaceIter_zero] using
    hstep

/-- Monotonicity of the Rayleigh trace across arbitrary iteration counts `t₁ ≤ t₂`. -/
theorem trace_psvdIterate_mono {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) {η : ℝ}
    (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    let G := shiftedGram X q η
    ((psvdIterate X q η W₀ t₁)ᵀ * G * psvdIterate X q η W₀ t₁).trace ≤
      ((psvdIterate X q η W₀ t₂)ᵀ * G * psvdIterate X q η W₀ t₂).trace := by
  intro G
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    exact (ih (Nat.le_add_right t₁ d)).trans (trace_psvdIterate_step_le X q hη hW₀ (t₁ + d))

/-- Inductive Rayleigh trace ascent from iteration `0` to any iteration `t : ℕ`. -/
theorem trace_psvdIterate_zero_le {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) {η : ℝ}
    (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols) (t : ℕ) :
    let G := shiftedGram X q η
    (W₀ᵀ * G * W₀).trace ≤ ((psvdIterate X q η W₀ t)ᵀ * G * psvdIterate X q η W₀ t).trace := by
  simpa only [psvdIterate_zero] using trace_psvdIterate_mono X q hη hW₀ (Nat.zero_le t)

/-- Invariant-subspace preservation for one step of `psvdIterate`: if `W₀` spans a
`shiftedGram X q η`-invariant subspace (`G * W₀ = W₀ * B` with `IsUnit B`), then
`W^(1)` spans the same column space, preserves orthonormality, and attains the same trace. -/
theorem psvdIterate_one_of_invariant {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    {W₀ : Matrix (Fin n) (Fin r) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hW₀ : W₀.IsOrthonormalCols) (hB : IsUnit B) (hinv : shiftedGram X q η * W₀ = W₀ * B) :
    let G := shiftedGram X q η
    let W₁ := psvdIterate X q η W₀ 1
    let R := Matrix.mgsQRR (G * W₀)
    let U := B * R⁻¹
    W₁.IsOrthonormalCols ∧
      W₁ = W₀ * U ∧
      U ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      LinearMap.range W₁.mulVecLin = LinearMap.range W₀.mulVecLin ∧
      (W₁ᵀ * G * W₁).trace = (W₀ᵀ * G * W₀).trace :=
  Matrix.subspaceIter_one_eq_mul_of_invariant hW₀ hB hinv

/-- Invariant-subspace preservation for `(Xᵀ * X)`-invariant columns with positive semidefinite
representation matrix `B`: if `(Xᵀ * X) * W₀ = W₀ * B` and `B.PosSemidef`, then
`1 + η • B ^ q` is automatically invertible for `η > 0` and `W^(1)` preserves the column space
and trace. -/
theorem psvdIterate_one_of_transpose_mul_self_invariant {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) {η : ℝ} (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hW₀ : W₀.IsOrthonormalCols) (hB : B.PosSemidef) (hinv : (Xᵀ * X) * W₀ = W₀ * B) :
    let G := shiftedGram X q η
    let W₁ := psvdIterate X q η W₀ 1
    let B' := (1 : Matrix (Fin r) (Fin r) ℝ) + η • B ^ q
    let R := Matrix.mgsQRR (G * W₀)
    W₁.IsOrthonormalCols ∧
      W₁ = W₀ * (B' * R⁻¹) ∧
      (B' * R⁻¹) ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      LinearMap.range W₁.mulVecLin = LinearMap.range W₀.mulVecLin ∧
      (W₁ᵀ * G * W₁).trace = (W₀ᵀ * G * W₀).trace := by
  have hpow : ∀ k : ℕ, (Xᵀ * X) ^ k * W₀ = W₀ * B ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hinv, Matrix.mul_assoc, pow_succ']
  have hGinv : shiftedGram X q η * W₀ = W₀ * ((1 : Matrix (Fin r) (Fin r) ℝ) + η • B ^ q) := by
    rw [shiftedGram_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hpow q,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have hB'_pos : ((1 : Matrix (Fin r) (Fin r) ℝ) + η • B ^ q).PosDef :=
    Matrix.PosDef.one.add_posSemidef ((hB.pow q).smul hη.le)
  exact psvdIterate_one_of_invariant X q η hW₀ hB'_pos.isUnit hGinv

/-- Exact fixed-point preservation for `psvdIterate`: if `W₀.IsOrthonormalCols`, `η > 0`, and
`(Xᵀ * X) * W₀ = W₀ * Matrix.diagonal μ` with `∀ j, 0 ≤ μ j`, then `psvdIterate X q η W₀ t = W₀`
for every `t : ℕ`. -/
theorem psvdIterate_eq_self_of_diagonal {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ)
    {η : ℝ} (hη : 0 < η) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols)
    {μ : Fin r → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hdiag : (Xᵀ * X) * W₀ = W₀ * Matrix.diagonal μ) :
    ∀ t : ℕ, psvdIterate X q η W₀ t = W₀ := by
  have hpow : ∀ k : ℕ, (Xᵀ * X) ^ k * W₀ = W₀ * Matrix.diagonal (fun j ↦ μ j ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hdiag, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      simp [pow_succ']
  have hGdiag : shiftedGram X q η * W₀ = W₀ * Matrix.diagonal (fun j ↦ 1 + η * μ j ^ q) := by
    rw [shiftedGram_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hpow q,
      ← Matrix.mul_smul]
    conv_lhs => enter [1]; rw [← Matrix.mul_one W₀]
    rw [← Matrix.mul_add]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hγ : ∀ j, 0 < 1 + η * μ j ^ q := fun j ↦ (shiftedGram_eigenvalue_ge_one hη.le (hμ j) q).2
  exact Matrix.subspaceIter_one_eq_self_of_diagonal hW₀ hγ hGdiag

/-- Recovery of left singular vectors `U` and singular values `s` from orthonormal right singular
eigenvectors `W`: if `W.IsOrthonormalCols`, `(Xᵀ * X) * W = W * diagonal lam` with `∀ j, 0 < lam j`,
then `s j := √(lam j)` and `U := X * W * diagonal (fun j ↦ (s j)⁻¹)` satisfy
`U.IsOrthonormalCols`, `X * W = U * diagonal s`, and `⟨U, s, W⟩.IsCompactSVD X`. -/
theorem isCompactSVD_from_right_eigen_cols {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsOrthonormalCols) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hdiag : (Xᵀ * X) * W = W * Matrix.diagonal lam) :
    let s : Fin n → ℝ := fun j ↦ Real.sqrt (lam j)
    let U : Matrix (Fin m) (Fin n) ℝ := X * W * Matrix.diagonal (fun j ↦ (s j)⁻¹)
    U.IsOrthonormalCols ∧
      X * W = U * Matrix.diagonal s ∧
      Matrix.CompactSVD.IsCompactSVD ⟨U, s, W⟩ X := by
  intro s U
  have hs_pos : ∀ j, 0 < s j := fun j ↦ Real.sqrt_pos.mpr (hlam j)
  have hs_sq : ∀ j, s j * s j = lam j := fun j ↦ Real.mul_self_sqrt (hlam j).le
  have hW_gram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hW_mul : Wᵀ * (Xᵀ * X) * W = Matrix.diagonal lam := by
    rw [Matrix.mul_assoc, hdiag, ← Matrix.mul_assoc, hW_gram, Matrix.one_mul]
  have hDinv_mul_D : Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hs_pos i).ne']
    · simp [hij]
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    dsimp only [U]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      Matrix.diagonal (fun j ↦ (s j)⁻¹) * (Wᵀ * Xᵀ) * (X * W * Matrix.diagonal (fun j ↦ (s j)⁻¹))
          = Matrix.diagonal (fun j ↦ (s j)⁻¹) * (Wᵀ * (Xᵀ * X) * W) *
              Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal lam *
            Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
            rw [hW_mul]
      _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              have hne : s i ≠ 0 := (hs_pos i).ne'
              rw [← hs_sq i]
              field_simp [hne]
            · simp [hij]
  have hXW : X * W = U * Matrix.diagonal s := by
    dsimp only [U]
    rw [Matrix.mul_assoc, hDinv_mul_D, Matrix.mul_one]
  have hW_right : W * Wᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hW_gram)
  have hX : X = (⟨U, s, W⟩ : Matrix.CompactSVD m n n).eval := by
    rw [Matrix.CompactSVD.eval_def]
    calc X = (X * W) * Wᵀ := by rw [Matrix.mul_assoc, hW_right, Matrix.mul_one]
      _ = U * Matrix.diagonal s * Wᵀ := by rw [hXW]
  exact ⟨hU, hXW, hU, hW, fun j ↦ (hs_pos j).le, hX⟩

private lemma compactSVD_orthonormalBasis_V {m n : ℕ} [Nonempty (Fin n)]
    {X : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ k : Fin n, b k = WithLp.toLp 2 (fun j ↦ D.V j k) := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (fun j ↦ D.V j k)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hdot := hD.dotProduct_col_V k₁ k₂
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      using hdot
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  exact ⟨b, fun k ↦ by simp [b, hb0, v]⟩

private lemma shiftedGram_toEuclideanLin_basis {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) (q : ℕ) (η : ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : ∀ k : Fin n, b k = WithLp.toLp 2 (fun j ↦ D.V j k)) (k : Fin n) :
    (shiftedGram X q η).toEuclideanLin (b k) = (1 + η * (D.s k ^ 2) ^ q) • b k := by
  have hG : shiftedGram X q η =
      D.V * Matrix.diagonal (fun j ↦ 1 + η * (D.s j ^ 2) ^ q) * D.Vᵀ :=
    shiftedGram_eq_conj_diagonal_of_compactSVD hD q η
  have hmul : (shiftedGram X q η) *ᵥ (fun j ↦ D.V j k) =
      (1 + η * (D.s k ^ 2) ^ q) • (fun j ↦ D.V j k) := by
    have hVcol : D.Vᵀ *ᵥ (fun j ↦ D.V j k) = Pi.single k 1 := by
      ext l
      have hdot := hD.dotProduct_col_V l k
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, eq_comm]
        using hdot
    have hdiag : Matrix.diagonal (fun j ↦ 1 + η * (D.s j ^ 2) ^ q) *ᵥ Pi.single k (1 : ℝ) =
        (1 + η * (D.s k ^ 2) ^ q) • Pi.single k 1 := by
      ext l
      rw [Matrix.mulVec_diagonal]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [Pi.single_eq_of_ne hlk]
    rw [hG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVcol, hdiag, Matrix.mulVec_smul,
      Matrix.mulVec_single]
    ext i
    simp
  ext j
  have hmul_j := congrFun hmul j
  simpa only [hb k, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hmul_j

/-- Quantitative power-iteration angle bound on `shiftedGram X q η`: given a square compact SVD
`D` of `X`, `η > 0`, `q : ℕ`, a target index `i₀`, and `s_sub` bounding `D.s j ≤ s_sub` for
`j ≠ i₀`, the angle between `Matrix.powerIter (shiftedGram X q η) v₀ t` and the `i₀`-th right
singular vector decays geometrically with ratio
`(1 + η * (s_sub ^ 2) ^ q) / (1 + η * (D.s i₀ ^ 2) ^ q)`. -/
theorem sin_vecAngle_powerIter_shiftedGram_le {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) (q : ℕ) {η : ℝ} (hη : 0 < η)
    {v₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n} {s_sub : ℝ}
    (hsub : ∀ j ≠ i₀, D.s j ≤ s_sub)
    (hc₀ : ⟪WithLp.toLp 2 (fun j ↦ D.V j i₀), v₀⟫_ℝ ≠ 0) (t : ℕ) :
    let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j i₀)
    let γ₀ : ℝ := 1 + η * (D.s i₀ ^ 2) ^ q
    let γ_sub : ℝ := 1 + η * (s_sub ^ 2) ^ q
    Real.sin (Submodule.vecAngle ℝ (Matrix.powerIter (shiftedGram X q η) v₀ t) u₀) ≤
      (‖v₀‖ / ‖⟪u₀, v₀⟫_ℝ‖) * (γ_sub / γ₀) ^ t := by
  intro u₀ γ₀ γ_sub
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨b, hb⟩ := compactSVD_orthonormalBasis_V hD
  let γ : Fin n → ℝ := fun j ↦ 1 + η * (D.s j ^ 2) ^ q
  have hAb : ∀ j, (shiftedGram X q η).toEuclideanLin (b j) = γ j • b j :=
    shiftedGram_toEuclideanLin_basis hD q η b hb
  have hγ₀_pos : 0 < γ i₀ := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2
  have hγ_sub_nn : 0 ≤ γ_sub := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2.le
  have hsub_γ : ∀ j ≠ i₀, ‖γ j‖ ≤ γ_sub := by
    intro j hj
    have hγj_nn : 0 ≤ γ j := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2.le
    rw [Real.norm_eq_abs, abs_of_nonneg hγj_nn]
    have hpow : (D.s j ^ 2) ^ q ≤ (s_sub ^ 2) ^ q :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (hD.2.2.1 j) (hsub j hj) 2) q
    exact add_le_add_right (mul_le_mul_of_nonneg_left hpow hη.le) 1
  have hhc₀ : ⟪b i₀, v₀⟫_ℝ ≠ 0 := by simpa only [hb i₀] using hc₀
  have hbound := Matrix.sin_vecAngle_powerIter_le (shiftedGram X q η) b γ hAb hγ₀_pos.ne'
    hγ_sub_nn hsub_γ hhc₀ t
  have hnorm_γ₀ : ‖γ i₀‖ = γ₀ := by
    rw [Real.norm_eq_abs, abs_of_pos hγ₀_pos]
  dsimp only [u₀]
  rw [← hb i₀]
  simpa only [hnorm_γ₀] using hbound.1.trans hbound.2

/-- Power-iteration convergence on `shiftedGram X q η` under a spectral gap: if `1 ≤ q`, `0 < η`,
`0 ≤ s_sub < D.s i₀` bounds all remaining singular values `j ≠ i₀`, and `v₀` has nonzero
projection onto the `i₀`-th right singular vector `u₀`, then the phase-aligned power-iteration
error converges to `0`. -/
theorem tendsto_powerIter_shiftedGram_zero {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n n} (hD : D.IsCompactSVD X) {q : ℕ} (hq : 1 ≤ q) {η : ℝ}
    (hη : 0 < η) {v₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin n} {s_sub : ℝ} (hs_sub : 0 ≤ s_sub)
    (hgap : s_sub < D.s i₀) (hsub : ∀ j ≠ i₀, D.s j ≤ s_sub)
    (hc₀ : ⟪WithLp.toLp 2 (fun j ↦ D.V j i₀), v₀⟫_ℝ ≠ 0) :
    let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j i₀)
    Tendsto (fun t ↦
        ‖Matrix.powerIter (shiftedGram X q η) v₀ t -
          ((⟪u₀, Matrix.powerIter (shiftedGram X q η) v₀ t⟫_ℝ /
            ‖⟪u₀, Matrix.powerIter (shiftedGram X q η) v₀ t⟫_ℝ‖) • u₀)‖)
      atTop (𝓝 0) := by
  intro u₀
  let _ : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨b, hb⟩ := compactSVD_orthonormalBasis_V hD
  let γ : Fin n → ℝ := fun j ↦ 1 + η * (D.s j ^ 2) ^ q
  let γ_sub : ℝ := 1 + η * (s_sub ^ 2) ^ q
  have hAb : ∀ j, (shiftedGram X q η).toEuclideanLin (b j) = γ j • b j :=
    shiftedGram_toEuclideanLin_basis hD q η b hb
  have hγ₀_pos : 0 < γ i₀ := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2
  have hγ_sub_nn : 0 ≤ γ_sub := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2.le
  have hsq_lt : s_sub ^ 2 < D.s i₀ ^ 2 := pow_lt_pow_left₀ hgap hs_sub two_ne_zero
  have hpow_lt : (s_sub ^ 2) ^ q < (D.s i₀ ^ 2) ^ q :=
    pow_lt_pow_left₀ hsq_lt (sq_nonneg s_sub) (Nat.one_le_iff_ne_zero.mp hq)
  have hgap_γ : γ_sub < ‖γ i₀‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hγ₀_pos]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hpow_lt hη) 1
  have hsub_γ : ∀ j ≠ i₀, ‖γ j‖ ≤ γ_sub := by
    intro j hj
    have hγj_nn : 0 ≤ γ j := (shiftedGram_eigenvalue_ge_one hη.le (sq_nonneg _) q).2.le
    rw [Real.norm_eq_abs, abs_of_nonneg hγj_nn]
    have hpow : (D.s j ^ 2) ^ q ≤ (s_sub ^ 2) ^ q :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (hD.2.2.1 j) (hsub j hj) 2) q
    exact add_le_add_right (mul_le_mul_of_nonneg_left hpow hη.le) 1
  have hhc₀ : ⟪b i₀, v₀⟫_ℝ ≠ 0 := by simpa only [hb i₀] using hc₀
  dsimp only [u₀]
  rw [← hb i₀]
  exact Matrix.tendsto_powerIter_sub_phase_eigenvector_zero (shiftedGram X q η) b γ hAb
    hγ₀_pos.ne' hγ_sub_nn hgap_γ hsub_γ hhc₀

/-- Leading singular-vector convergence for `Matrix.powerIter (shiftedGram X q η)` when `n ≤ m`,
`2 ≤ n`, and `D.IsOrderedThinSVD X` has a strict leading gap `D.s 1 < D.s 0`. -/
theorem tendsto_powerIter_shiftedGram_leading_zero {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    {X : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD X) {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η)
    {v₀ : EuclideanSpace ℝ (Fin n)}
    (hc₀ : ⟪WithLp.toLp 2 (fun j ↦ D.V j ⟨0, by omega⟩), v₀⟫_ℝ ≠ 0)
    (hgap : D.s ⟨1, by omega⟩ < D.s ⟨0, by omega⟩) :
    let i₀ : Fin (min m n) := ⟨0, by omega⟩
    let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ D.V j i₀)
    Tendsto (fun t ↦
        ‖Matrix.powerIter (shiftedGram X q η) v₀ t -
          ((⟪u₀, Matrix.powerIter (shiftedGram X q η) v₀ t⟫_ℝ /
            ‖⟪u₀, Matrix.powerIter (shiftedGram X q η) v₀ t⟫_ℝ‖) • u₀)‖)
      atTop (𝓝 0) := by
  intro i₀ u₀
  let hmin : min m n = n := min_eq_right hnm
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD X := hD.1.castRank hmin
  let i₀' : Fin n := ⟨0, by omega⟩
  let i₁' : Fin n := ⟨1, by omega⟩
  have hsub : ∀ j ≠ i₀', D'.s j ≤ D'.s i₁' := by
    intro j hj
    have h1j : (1 : ℕ) ≤ (j : ℕ) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
      · exfalso; exact hj (Fin.ext h0)
      · exact hpos
    exact hD.2 (Fin.le_iff_val_le_val.mpr (by simpa [i₁'] using h1j))
  have hgap' : D'.s i₁' < D'.s i₀' := by simpa [D', i₁', i₀'] using hgap
  have hc₀' : ⟪WithLp.toLp 2 (fun j ↦ D'.V j i₀'), v₀⟫_ℝ ≠ 0 := by
    simpa [D', i₀'] using hc₀
  simpa [D', i₀', u₀, i₀] using tendsto_powerIter_shiftedGram_zero hD' hq hη (hD'.2.2.1 i₁')
    hgap' hsub hc₀'

private lemma frobenius_norm_mul_le {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [(frobenius_norm_sq_eq_trace (A * B)).1, (frobenius_norm_sq_eq_trace A).1,
    (frobenius_norm_sq_eq_trace B).1]
  calc ∑ i : Fin a, ∑ k : Fin c, (A * B) i k ^ 2
      = ∑ i : Fin a, ∑ k : Fin c, (∑ j : Fin b, A i j * B j k) ^ 2 := by
        simp only [Matrix.mul_apply]
    _ ≤ ∑ i : Fin a, ∑ k : Fin c, (∑ j : Fin b, A i j ^ 2) * (∑ j : Fin b, B j k ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : Fin a, ∑ j : Fin b, A i j ^ 2) * (∑ j : Fin b, ∑ k : Fin c, B j k ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm

/-- Quantitative stopping-criterion residual bound for `psvdIterate`: if the iterate step change
satisfies `‖W^(t+1) - W^(t)‖ ^ 2 ≤ ε`, then
`‖G * W^(t) - W^(t) * R_t‖ ^ 2 ≤ ε * ‖R_t‖ ^ 2`, where `R_t := Matrix.mgsQRR (G * W^(t))`. -/
theorem psvdIterate_step_residual_le {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) (η : ℝ)
    (W₀ : Matrix (Fin n) (Fin r) ℝ) (t : ℕ) {ε : ℝ}
    (hε : ‖psvdIterate X q η W₀ (t + 1) - psvdIterate X q η W₀ t‖ ^ 2 ≤ ε) :
    let G := shiftedGram X q η
    let Wt := psvdIterate X q η W₀ t
    let Rt := Matrix.mgsQRR (G * Wt)
    ‖G * Wt - Wt * Rt‖ ^ 2 ≤ ε * ‖Rt‖ ^ 2 := by
  intro G Wt Rt
  have hQR : G * Wt = psvdIterate X q η W₀ (t + 1) * Rt := by
    rw [psvdIterate_succ]
    exact Matrix.mgsQR_eq_mul (G * Wt)
  have hdiff : G * Wt - Wt * Rt = (psvdIterate X q η W₀ (t + 1) - Wt) * Rt := by
    rw [hQR, Matrix.sub_mul]
  rw [hdiff]
  exact (frobenius_norm_mul_le _ Rt).trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))

/-- Exact stopping-criterion invariance for `psvdIterate`: if `‖W^(t+1) - W^(t)‖ ^ 2 = 0`, then
`W^(t+1) = W^(t)`, `G * W^(t) = W^(t) * R_t`, `range W^(t)` is invariant under
`G = shiftedGram X q η`, and whenever `η ≠ 0`,
`(Xᵀ * X) ^ q * W^(t) = W^(t) * (η⁻¹ • (R_t - 1))` (with `range W^(t)` invariant under
`(Xᵀ * X) ^ q`). -/
theorem psvdIterate_invariant_of_step_diff_norm_sq_eq_zero {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) {η : ℝ} (hη : 0 < η)
    {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols) (t : ℕ)
    (hstop : ‖psvdIterate X q η W₀ (t + 1) - psvdIterate X q η W₀ t‖ ^ 2 = 0) :
    let G := shiftedGram X q η
    let Wt := psvdIterate X q η W₀ t
    let Rt := Matrix.mgsQRR (G * Wt)
    psvdIterate X q η W₀ (t + 1) = Wt ∧
      G * Wt = Wt * Rt ∧
      IsUnit Rt ∧
      LinearMap.range (G * Wt).mulVecLin = LinearMap.range Wt.mulVecLin ∧
      (Xᵀ * X) ^ q * Wt = Wt * (η⁻¹ • (Rt - 1)) ∧
      LinearMap.range (((Xᵀ * X) ^ q) * Wt).mulVecLin ≤ LinearMap.range Wt.mulVecLin := by
  intro G Wt Rt
  have hnorm0 : ‖psvdIterate X q η W₀ (t + 1) - Wt‖ = 0 := sq_eq_zero_iff.mp hstop
  have heq : psvdIterate X q η W₀ (t + 1) = Wt := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hQR : G * Wt = Wt * Rt := by
    have h1 := Matrix.mgsQR_eq_mul (G * Wt)
    rwa [← psvdIterate_succ, heq] at h1
  have hWt : Wt.IsOrthonormalCols := psvdIterate_isOrthonormalCols X q hη hW₀ t
  have hGWt : Function.Injective (G * Wt).mulVec :=
    hWt.mulVec_injective_of_posDef (shiftedGram_posDef X hη q)
  have hRt_unit : IsUnit Rt := Matrix.isUnit_mgsQRR hGWt
  have hrangeG : LinearMap.range (G * Wt).mulVecLin = LinearMap.range Wt.mulVecLin := by
    have hr1 := Matrix.range_mgsQRQ_eq hGWt
    rw [← psvdIterate_succ, heq] at hr1
    exact hr1.symm
  have hpow : (Xᵀ * X) ^ q * Wt = Wt * (η⁻¹ • (Rt - 1)) := by
    have hG_def : G * Wt = Wt + η • ((Xᵀ * X) ^ q * Wt) := by
      rw [show G = shiftedGram X q η from rfl, shiftedGram_def, Matrix.add_mul, Matrix.one_mul,
        Matrix.smul_mul]
    have hη_smul : η • ((Xᵀ * X) ^ q * Wt) = Wt * (Rt - 1) := by
      calc η • ((Xᵀ * X) ^ q * Wt) = (Wt + η • ((Xᵀ * X) ^ q * Wt)) - Wt :=
            (add_sub_cancel_left Wt _).symm
        _ = Wt * Rt - Wt * (1 : Matrix (Fin r) (Fin r) ℝ) := by
            rw [← hG_def, hQR, Matrix.mul_one]
        _ = Wt * (Rt - 1) := (Matrix.mul_sub Wt Rt 1).symm
    calc (Xᵀ * X) ^ q * Wt = η⁻¹ • (η • ((Xᵀ * X) ^ q * Wt)) :=
          (inv_smul_smul₀ hη.ne' _).symm
      _ = η⁻¹ • (Wt * (Rt - 1)) := by rw [hη_smul]
      _ = Wt * (η⁻¹ • (Rt - 1)) := (Matrix.mul_smul Wt _ _).symm
  have hrangePow :
      LinearMap.range (((Xᵀ * X) ^ q) * Wt).mulVecLin ≤ LinearMap.range Wt.mulVecLin := by
    rw [hpow, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  exact ⟨heq, hQR, hRt_unit, hrangeG, hpow, hrangePow⟩

end AlgorithmsAndConvergence

end Papers.arxiv_2410_23999
