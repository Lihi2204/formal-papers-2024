module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, "$A_\alpha$-energy
   of graphs formed by some unary operations", arXiv:2404.03905,
   https://arxiv.org/abs/2404.03905. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2404_03905.UnaryOps

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Determinant, Sylvester, Regular-Graph Spectral, and Quadratic Splitting Tools

This module provides block-matrix determinant identities (including Schur-complement expansions,
single-commutator block formulas, a non-commuting counterexample to the `det (P * S - Q * R)`
variant, division-free scalar-diagonal Schur identities, Sylvester's determinant theorem, and
symmetric `2 × 2` block factorizations), polynomial and rank-one all-ones determinant identities
for finite simple graphs, regular-graph and line-graph eigenvalue bounds, real quadratic splitting
and root-multiset formulas, and characteristic-polynomial-to-energy bridges.

## Main declarations

- **Block determinant identities and non-commutativity counterexample**:
  `Papers.arxiv_2404_03905.det_fromBlocks_of_invertible_topLeft`,
  `Papers.arxiv_2404_03905.det_fromBlocks_of_invertible_bottomRight`,
  `Papers.arxiv_2404_03905.det_fromBlocks_of_commute_left`,
  `Papers.arxiv_2404_03905.exists_det_fromBlocks_commute_left_ne_mul_sub`.
- **Division-free scalar-diagonal Schur identities, Sylvester's theorem, and symmetric blocks**:
  `Papers.arxiv_2404_03905.det_fromBlocks_smul_one_bottomRight`,
  `Papers.arxiv_2404_03905.det_fromBlocks_smul_one_topLeft`,
  `Papers.arxiv_2404_03905.det_sub_smul_one_mul_comm`,
  `Papers.arxiv_2404_03905.det_fromBlocks_symm_blocks`,
  `Papers.arxiv_2404_03905.charpoly_fromBlocks_eq`.
- **Polynomial matrix determinant diagonalization, rank-one all-ones updates, and regular spectra**:
  `Papers.arxiv_2404_03905.det_smul_one_add_smul_adjMatrix`,
  `Papers.arxiv_2404_03905.det_smul_one_add_smul_adjMatrix_sub_smul_vecMulVec_one`,
  `Papers.arxiv_2404_03905.det_poly₂_of_isHermitian`,
  `Papers.arxiv_2404_03905.det_poly_J_of_regular`,
  `Papers.arxiv_2404_03905.adjEigenvalues_zero_of_isRegularOfDegree`,
  `Papers.arxiv_2404_03905.prod_adjEigenvalues_eq_mul_subtype`,
  `Papers.arxiv_2404_03905.neg_le_adjEigenvalues_of_isRegularOfDegree`,
  `Papers.arxiv_2404_03905.exists_unit_eigenvector_of_isHermitian`,
  `Papers.arxiv_2404_03905.abs_eigenvalue_le_of_isRegular`,
  `Papers.arxiv_2404_03905.incMatrix_mul_transpose`,
  `Papers.arxiv_2404_03905.incMatrix_mul_transpose_of_regular`,
  `Papers.arxiv_2404_03905.transpose_mul_incMatrix`,
  `Papers.arxiv_2404_03905.lineGraph_charpoly_eq`,
  `Papers.arxiv_2404_03905.neg_two_le_adjEigenvalues_lineGraph`.
- **Real quadratic splitting, root-multiset, and energy bridges**:
  `Papers.arxiv_2404_03905.disc_nonneg_of_quadratic_dvd_splits`,
  `Papers.arxiv_2404_03905.roots_quadratic_of_disc_nonneg`,
  `Papers.arxiv_2404_03905.roots_prod_quadratic`,
  `Papers.arxiv_2404_03905.roots_X_sub_C_pow_mul_prod_quadratic_of_splits`,
  `Papers.arxiv_2404_03905.roots_prod_quadratic_of_splits`,
  `Papers.arxiv_2404_03905.quadratic_charpoly_factor`,
  `Papers.arxiv_2404_03905.convexAdjEnergy_eq_sum_of_charpoly`,
  `Papers.arxiv_2404_03905.energy_eq_sum_of_charpoly`,
  `Papers.arxiv_2404_03905.abs_add_abs_of_le`,
  `Papers.arxiv_2404_03905.abs_sub_add_abs_sub_eq_of_mul_nonpos`.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03905

/-! ### 1. Schur Complements, Commuting Left Blocks, and Non-Commutativity Counterexample -/

section BlockDeterminantLemmas

/-- Determinant of a `2 × 2` block matrix with an invertible top-left block `P`:
`det [P, Q; R, S] = det P * det (S - R * P⁻¹ * Q)`. -/
theorem det_fromBlocks_of_invertible_topLeft
    {m n T : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing T]
    (P : Matrix m m T) (Q : Matrix m n T) (R : Matrix n m T) (S : Matrix n n T)
    [Invertible P] :
    (Matrix.fromBlocks P Q R S).det = P.det * (S - R * ⅟P * Q).det :=
  Matrix.det_fromBlocks₁₁ P Q R S

/-- Determinant of a `2 × 2` block matrix with an invertible bottom-right block `S`:
`det [P, Q; R, S] = det S * det (P - Q * S⁻¹ * R)`. -/
theorem det_fromBlocks_of_invertible_bottomRight
    {m n T : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing T]
    (P : Matrix m m T) (Q : Matrix m n T) (R : Matrix n m T) (S : Matrix n n T)
    [Invertible S] :
    (Matrix.fromBlocks P Q R S).det = S.det * (P - Q * ⅟S * R).det :=
  Matrix.det_fromBlocks₂₂ P Q R S

/-- Determinant of a `2 × 2` block matrix of equal-size square blocks when the left-column blocks
`P` and `R` commute: `det [P, Q; R, S] = det (P * S - R * Q)`. -/
theorem det_fromBlocks_of_commute_left
    {n T : Type*} [Fintype n] [DecidableEq n] [CommRing T]
    {P Q R S : Matrix n n T} (hPR : Commute P R) :
    (Matrix.fromBlocks P Q R S).det = (P * S - R * Q).det :=
  Matrix.det_fromBlocks_of_commute_left hPR

/-- Counterexample showing that when `P` and `R` commute but `Q` and `R` do not commute,
`det [P, Q; R, S]` need not equal `det (P * S - Q * R)`: there exist `2 × 2` real matrices
`P, Q, R, S` with `Commute P R` and `det [P, Q; R, S] = 2 ≠ 10 = det (P * S - Q * R)`. -/
theorem exists_det_fromBlocks_commute_left_ne_mul_sub :
    ∃ P Q R S : Matrix (Fin 2) (Fin 2) ℝ,
      Commute P R ∧
        (Matrix.fromBlocks P Q R S).det = 2 ∧
        (P * S - Q * R).det = 10 ∧
        (Matrix.fromBlocks P Q R S).det ≠ (P * S - Q * R).det := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 9 else 1) else (if j = 0 then -2 else 1)
  have hPR : Commute P R := Commute.one_left R
  have hLHS : (Matrix.fromBlocks P Q R S).det = 2 := by
    rw [det_fromBlocks_of_commute_left hPR, Matrix.det_fin_two]
    simp [P, Q, R, S, Matrix.mul_apply]
  have hRHS : (P * S - Q * R).det = 10 := by
    rw [Matrix.det_fin_two]
    simp [P, Q, R, S, Matrix.mul_apply]
    norm_num
  refine ⟨P, Q, R, S, hPR, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end BlockDeterminantLemmas

/-! ### 2. Division-Free Scalar-Diagonal Schur Identities and Sylvester's Theorem -/

section DivisionFreeSchurAndSylvester

/-- Division-free Schur-complement determinant identity with a scalar diagonal bottom-right block
`s • 1`: over any commutative ring `T`,
`s ^ |n| * det [P, Q; R, s • 1] = s ^ |m| * det (s • P - Q * R)`. -/
theorem det_fromBlocks_smul_one_bottomRight
    {m n T : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing T]
    (s : T) (P : Matrix n n T) (Q : Matrix n m T) (R : Matrix m n T) :
    s ^ Fintype.card n * (Matrix.fromBlocks P Q R (s • (1 : Matrix m m T))).det =
      s ^ Fintype.card m * (s • P - Q * R).det := by
  have hmul :
      Matrix.fromBlocks (s • (1 : Matrix n n T)) (-Q) 0 (1 : Matrix m m T) *
          Matrix.fromBlocks P Q R (s • (1 : Matrix m m T)) =
        Matrix.fromBlocks (s • P - Q * R) 0 R (s • (1 : Matrix m m T)) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp [sub_eq_add_neg]
    · simp
    · simp
    · simp
  have hdet := congrArg Matrix.det hmul
  simpa [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    mul_comm] using hdet

/-- Division-free Schur-complement determinant identity with a scalar diagonal top-left block
`s • 1`: over any commutative ring `T`,
`s ^ |n| * det [s • 1, Q; R, S] = s ^ |m| * det (s • S - R * Q)`. -/
theorem det_fromBlocks_smul_one_topLeft
    {m n T : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing T]
    (s : T) (Q : Matrix m n T) (R : Matrix n m T) (S : Matrix n n T) :
    s ^ Fintype.card n * (Matrix.fromBlocks (s • (1 : Matrix m m T)) Q R S).det =
      s ^ Fintype.card m * (s • S - R * Q).det := by
  have hmul :
      Matrix.fromBlocks (s • (1 : Matrix m m T)) Q R S *
          Matrix.fromBlocks (1 : Matrix m m T) (-Q) 0 (s • (1 : Matrix n n T)) =
        Matrix.fromBlocks (s • (1 : Matrix m m T)) 0 R (s • S - R * Q) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · simp [sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hmul
  simpa [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    mul_comm] using hdet

/-- **Sylvester's determinant theorem** (homogeneous scalar-shift form) over any commutative ring
`T`: for `M : Matrix m n T`, `N : Matrix n m T`, and `t : T`,
`t ^ |n| * det (t • 1 - M * N) = t ^ |m| * det (t • 1 - N * M)`. -/
theorem det_sub_smul_one_mul_comm
    {m n T : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing T]
    (t : T) (M : Matrix m n T) (N : Matrix n m T) :
    t ^ Fintype.card n * (t • (1 : Matrix m m T) - M * N).det =
      t ^ Fintype.card m * (t • (1 : Matrix n n T) - N * M).det := by
  have h := det_fromBlocks_smul_one_topLeft t M N (1 : Matrix n n T)
  rwa [Matrix.det_fromBlocks_one₂₂] at h

/-- Determinant of a symmetric `2 × 2` block matrix `[A, B; B, A]` when `A` and `B` commute:
`det [A, B; B, A] = det (A + B) * det (A - B)`. -/
theorem det_fromBlocks_symm_blocks
    {n T : Type*} [Fintype n] [DecidableEq n] [CommRing T]
    {A B : Matrix n n T} (hAB : Commute A B) :
    (Matrix.fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  rw [det_fromBlocks_of_commute_left hAB]
  have hmul : A * A - B * B = (A + B) * (A - B) := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hAB.eq]
    abel
  rw [hmul, Matrix.det_mul]

end DivisionFreeSchurAndSylvester

/-! ### 3. Polynomial Matrix Diagonalization, Rank-One All-Ones Updates, and Regular Spectra -/

section GraphSpectralTools

/-- Diagonalization of `det (f • 1 + g • A(G))` in `ℝ[X]` in terms of the real adjacency
eigenvalues of `G`:
`det (f • 1 + g • A(G)) = ∏ i, (f + g * C (G.adjEigenvalues i))`. -/
theorem det_smul_one_add_smul_adjMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : ℝ[X]) :
    (f • (1 : Matrix V V ℝ[X]) + g • (G.adjMatrix ℝ).map Polynomial.C).det =
      ∏ i : Fin (Fintype.card V), (f + g * Polynomial.C (G.adjEigenvalues i)) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_prod]
  nth_rw 1 [← Polynomial.coe_evalRingHom]
  rw [RingHom.map_det]
  have hmat :
      (Polynomial.evalRingHom x).mapMatrix
          (f • (1 : Matrix V V ℝ[X]) + g • (G.adjMatrix ℝ).map Polynomial.C) =
        f.eval x • (1 : Matrix V V ℝ) + g.eval x • G.adjMatrix ℝ := by
    ext i j
    by_cases hij : i = j <;> simp [hij, apply_ite (Polynomial.eval x)]
  rw [hmat]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  set a : ℝ := f.eval x
  set b : ℝ := g.eval x
  by_cases hb : b = 0
  · rw [hb]
    simp
  · have hsub :
        a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ =
          b • (G.adjMatrix ℝ - (-(a / b)) • (1 : Matrix V V ℝ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_div_cancel₀ a hb]
      · simp [hij]
    rw [hsub, Matrix.det_smul, ← G.eval_signedAdjCharpoly ℝ (-(a / b)),
      G.signedAdjCharpoly_real_eq_prod, Polynomial.eval_prod]
    have hpow : b ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), b := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    ring

/-- Rank-one all-ones determinant formula for `r`-regular graphs over any commutative ring `T`:
`(u + v * r) * det (u • 1 + v • A(G) - w • J) = (u + v * r - |V| * w) * det (u • 1 + v • A(G))`. -/
theorem det_smul_one_add_smul_adjMatrix_sub_smul_vecMulVec_one
    {V T : Type*} [Fintype V] [DecidableEq V] [CommRing T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (u v w : T) :
    (u + v * (r : T)) *
        (u • (1 : Matrix V V T) + v • G.adjMatrix T -
          w • Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (u + v * (r : T) - (Fintype.card V : T) * w) *
        (u • (1 : Matrix V V T) + v • G.adjMatrix T).det := by
  let M : Matrix V V T := u • (1 : Matrix V V T) + v • G.adjMatrix T
  let j : V → T := fun _ ↦ 1
  have hw : w • Matrix.vecMulVec j j = Matrix.vecMulVec (w • j) j :=
    (Matrix.smul_vecMulVec w j j).symm
  have hdet_sub :
      (M - w • Matrix.vecMulVec j j).det = M.det - j ⬝ᵥ (M.adjugate *ᵥ (w • j)) := by
    rw [hw, Matrix.det_sub_vecMulVec_adjugate]
  have hMj : M *ᵥ j = (u + v * (r : T)) • j := by
    ext x
    have hdeg : (G.adjMatrix T *ᵥ j) x = (r : T) := by
      simpa [j, Function.const] using
        (G.adjMatrix_mulVec_const_apply_of_regular (α := T) (a := 1) hreg (v := x))
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hdeg, j]
    ring
  have hadj : M.adjugate *ᵥ ((u + v * (r : T)) • j) = M.det • j := by
    rw [← hMj, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdot :
      (u + v * (r : T)) * (j ⬝ᵥ (M.adjugate *ᵥ (w • j))) =
        (Fintype.card V : T) * w * M.det := by
    calc
      (u + v * (r : T)) * (j ⬝ᵥ (M.adjugate *ᵥ (w • j)))
          = w * (j ⬝ᵥ (M.adjugate *ᵥ ((u + v * (r : T)) • j))) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
                smul_eq_mul, smul_eq_mul]
              ring
      _ = w * (j ⬝ᵥ (M.det • j)) := by rw [hadj]
      _ = w * (M.det * (j ⬝ᵥ j)) := by rw [dotProduct_smul, smul_eq_mul]
      _ = (Fintype.card V : T) * w * M.det := by
            have hjj : j ⬝ᵥ j = (Fintype.card V : T) := by
              simp [j, dotProduct]
            rw [hjj]
            ring
  rw [show u • (1 : Matrix V V T) + v • G.adjMatrix T = M from rfl, hdet_sub, mul_sub, hdot]
  ring

/-- For any nonempty `r`-regular finite simple graph `G`, the largest real adjacency eigenvalue
`G.adjEigenvalues ⟨0, Fintype.card_pos⟩` equals `r`. -/
theorem adjEigenvalues_zero_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
  have hle : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ ≤ (r : ℝ) := by
    rw [← G.spectralRadius_eq_adjEigenvalues_zero]
    refine G.spectralRadius_le_sqrt_maxNeighborDegreeSum.trans ?_
    have hmax : G.maxNeighborDegreeSum ≤ r ^ 2 := by
      refine Finset.sup_le fun v _ ↦ ?_
      rw [SimpleGraph.neighborDegreeSum_def]
      simp [hreg _, sq]
    have hsqrt : Real.sqrt (G.maxNeighborDegreeSum : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hmax)
    simpa [Real.sqrt_sq (Nat.cast_nonneg r)] using hsqrt
  have hge : (r : ℝ) ≤ G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    let j : V → ℝ := fun _ ↦ 1
    have hj_ne : j ≠ 0 := fun h ↦ one_ne_zero (congr_fun h (Classical.arbitrary V))
    have hmul : (G.adjMatrix ℝ - (r : ℝ) • (1 : Matrix V V ℝ)) *ᵥ j = 0 := by
      ext v
      have hdeg : (G.adjMatrix ℝ *ᵥ j) v = (r : ℝ) := by
        simpa [j, Function.const] using
          (G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := v))
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hdeg, j]
    have hdet : (G.adjMatrix ℝ - (r : ℝ) • (1 : Matrix V V ℝ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨j, hj_ne, hmul⟩
    rw [← G.eval_signedAdjCharpoly ℝ (r : ℝ), G.signedAdjCharpoly_real_eq_prod,
      Polynomial.eval_prod] at hdet
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hdet
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hi
    rw [← hi]
    exact G.adjEigenvalues_antitone (Fin.zero_le i)
  exact le_antisymm hle hge

/-- Splits off the index `⟨0, Fintype.card_pos⟩` factor from a product over
`Fin (Fintype.card V)` for nonempty `V`. -/
theorem prod_adjEigenvalues_eq_mul_subtype
    {V M : Type*} [Fintype V] [Nonempty V] [CommMonoid M]
    (h : Fin (Fintype.card V) → M) :
    ∏ i : Fin (Fintype.card V), h i =
      h ⟨0, Fintype.card_pos⟩ *
        ∏ i : {j : Fin (Fintype.card V) // j ≠ ⟨0, Fintype.card_pos⟩}, h i := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i₀)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i₀)
    (fun x ↦ by rw [Finset.mem_erase, and_iff_left (Finset.mem_univ x)]) h

/-- For any `r`-regular finite simple graph `G`, every real adjacency eigenvalue satisfies
`-(r : ℝ) ≤ G.adjEigenvalues i`. -/
theorem neg_le_adjEigenvalues_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) :
    -(r : ℝ) ≤ G.adjEigenvalues i := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (Fin.pos i)
  have habs := abs_le.mp (G.abs_adjEigenvalues_le_spectralRadius i)
  rw [G.spectralRadius_eq_adjEigenvalues_zero,
    adjEigenvalues_zero_of_isRegularOfDegree hreg] at habs
  exact habs.1

end GraphSpectralTools

/-! ### 4. Real Quadratic Splitting and Root-Multiset Helpers -/

section QuadraticSplittingAndRoots

private lemma quadratic_degree (b c : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).degree = 2 := by
  simpa only [map_one, one_mul] using Polynomial.degree_quadratic (b := b) (c := c) one_ne_zero

/-- If a monic real quadratic polynomial `X ^ 2 + C b * X + C c` divides a nonzero split
polynomial `P : ℝ[X]`, then its discriminant `b ^ 2 - 4 * c` is nonnegative. -/
theorem disc_nonneg_of_quadratic_dvd_splits
    {P : ℝ[X]} (hP : P.Splits) (hP0 : P ≠ 0) {b c : ℝ}
    (hdvd : Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c ∣ P) :
    0 ≤ b ^ 2 - 4 * c := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).degree ≠ 0 := by
    rw [quadratic_degree]
    simp
  obtain ⟨x, hx⟩ := (hP.of_dvd hP0 hdvd).exists_eval_eq_zero hdeg
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C] at hx
  nlinarith [sq_nonneg (2 * x + b)]

/-- Explicit root multiset of a monic real quadratic `X ^ 2 + C b * X + C c` with nonnegative
discriminant `0 ≤ b ^ 2 - 4 * c`. -/
theorem roots_quadratic_of_disc_nonneg {b c : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).roots =
      {(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2} := by
  let r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  let r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
  have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
  have hsum : r₁ + r₂ = -b := by
    simp only [r₁, r₂]
    ring
  have hprod : r₁ * r₂ = c := by
    simp only [r₁, r₂]
    linear_combination -hsq / 4
  have hfac :
      Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    calc
      Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
          = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
              Polynomial.C (r₁ * r₂) := by rw [hsum, hprod, map_neg]; ring
      _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
            simp only [map_add, map_mul]
            ring
  rw [hfac, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Root multiset of a finite product of monic real quadratics with nonnegative discriminants. -/
theorem roots_prod_quadratic {ι : Type*} (s : Finset ι) (b c : ι → ℝ)
    (hdisc : ∀ i ∈ s, 0 ≤ b i ^ 2 - 4 * c i) :
    (∏ i ∈ s, (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i))).roots =
      s.val.bind fun i ↦
        {(-b i + Real.sqrt (b i ^ 2 - 4 * c i)) / 2,
          (-b i - Real.sqrt (b i ^ 2 - 4 * c i)) / 2} := by
  have hne :
      (∏ i ∈ s,
        (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.degree_ne_bot.mp ?_
    rw [quadratic_degree]
    simp
  rw [Polynomial.roots_prod _ s hne]
  refine Multiset.bind_congr fun i hi ↦ ?_
  exact roots_quadratic_of_disc_nonneg (hdisc i hi)

private lemma multiset_bind_pair {ι : Type*} (m : Multiset ι) (f g : ι → ℝ) :
    (m.bind fun i ↦ {f i, g i}) = m.map f + m.map g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.cons_bind, ih, Multiset.map_cons, Multiset.map_cons]
    rw [show ({f a, g a} : Multiset ℝ) = {f a} + {g a} from rfl]
    simp only [Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons]
    exact Multiset.cons_swap (f a) (g a) _

/-- Root multiset of a nonzero split real polynomial factored as
`(X - C a) ^ k * ∏ i ∈ s, (X ^ 2 + C (b i) * X + C (c i))`. -/
theorem roots_X_sub_C_pow_mul_prod_quadratic_of_splits
    {P : ℝ[X]} (hP : P.Splits) (hP0 : P ≠ 0) (a : ℝ) (k : ℕ)
    {ι : Type*} (s : Finset ι) (b c : ι → ℝ)
    (hfac : P = (Polynomial.X - Polynomial.C a) ^ k *
      ∏ i ∈ s, (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i))) :
    P.roots = Multiset.replicate k a +
      (s.val.map fun i ↦ (-b i + Real.sqrt (b i ^ 2 - 4 * c i)) / 2) +
      (s.val.map fun i ↦ (-b i - Real.sqrt (b i ^ 2 - 4 * c i)) / 2) := by
  have hdisc : ∀ i ∈ s, 0 ≤ b i ^ 2 - 4 * c i := fun i hi ↦ by
    refine disc_nonneg_of_quadratic_dvd_splits hP hP0 ?_
    rw [hfac]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  have hne1 : (Polynomial.X - Polynomial.C a) ^ k ≠ 0 :=
    pow_ne_zero k (Polynomial.X_sub_C_ne_zero a)
  have hne2 :
      (∏ i ∈ s,
        (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.degree_ne_bot.mp ?_
    rw [quadratic_degree]
    simp
  rw [hfac, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, roots_prod_quadratic s b c hdisc,
    multiset_bind_pair, add_assoc]

/-- Root multiset of a nonzero split real polynomial factored as a product of monic quadratics
`∏ i ∈ s, (X ^ 2 + C (b i) * X + C (c i))`. -/
theorem roots_prod_quadratic_of_splits
    {P : ℝ[X]} (hP : P.Splits) (hP0 : P ≠ 0)
    {ι : Type*} (s : Finset ι) (b c : ι → ℝ)
    (hfac : P = ∏ i ∈ s,
      (Polynomial.X ^ 2 + Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i))) :
    P.roots =
      (s.val.map fun i ↦ (-b i + Real.sqrt (b i ^ 2 - 4 * c i)) / 2) +
      (s.val.map fun i ↦ (-b i - Real.sqrt (b i ^ 2 - 4 * c i)) / 2) := by
  have h := roots_X_sub_C_pow_mul_prod_quadratic_of_splits hP hP0 0 0 s b c
    (by simpa using hfac)
  simpa using h

/-- Linear factorization `X^2 - C b * X + C c = (X - C x₁) * (X - C x₂)` when
`0 ≤ b ^ 2 - 4 * c`. -/
theorem quadratic_charpoly_factor {b c : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c) :
    Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c =
      (Polynomial.X - Polynomial.C ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2)) *
        (Polynomial.X - Polynomial.C ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) := by
  have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
  have hsum : (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 + (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 = b := by
    ring
  have hprod : ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2) * ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2) =
      c := by
    calc ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2) * ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)
        = (b ^ 2 - Real.sqrt (b ^ 2 - 4 * c) ^ 2) / 4 := by ring
      _ = (b ^ 2 - (b ^ 2 - 4 * c)) / 4 := by rw [hsq]
      _ = c := by ring
  calc Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c
      = Polynomial.X ^ 2 -
          Polynomial.C (((b + Real.sqrt (b ^ 2 - 4 * c)) / 2) +
            ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) * Polynomial.X +
          Polynomial.C (((b + Real.sqrt (b ^ 2 - 4 * c)) / 2) *
            ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) := by rw [hsum, hprod]
    _ = (Polynomial.X - Polynomial.C ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2)) *
          (Polynomial.X - Polynomial.C ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2)) := by
        simp only [map_add, map_mul]; ring

end QuadraticSplittingAndRoots

/-! ### 5. Characteristic Polynomials, Spectral Bridges, and Line-Graph Eigenvalue Bounds -/

section SpectralAndEnergyBridges

private lemma mapC_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, map_sum]

private lemma mapC_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Polynomial.C = (1 : Matrix n n ℝ[X]) := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma mapC_smul {m n : Type*} (c : ℝ) (M : Matrix m n ℝ) :
    (c • M).map Polynomial.C = Polynomial.C c • M.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

private lemma mapC_add {m n : Type*} (M N : Matrix m n ℝ) :
    (M + N).map Polynomial.C = M.map Polynomial.C + N.map Polynomial.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- Characteristic polynomial of a `2 × 2` block matrix over `ℝ` expressed as a polynomial block
determinant. -/
theorem charpoly_fromBlocks_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M₁₁ : Matrix m m ℝ) (M₁₂ : Matrix m n ℝ)
    (M₂₁ : Matrix n m ℝ) (M₂₂ : Matrix n n ℝ) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).charpoly =
      Matrix.det (Matrix.fromBlocks
        ((Polynomial.X : ℝ[X]) • (1 : Matrix m m ℝ[X]) - M₁₁.map Polynomial.C)
        (-(M₁₂.map Polynomial.C)) (-(M₂₁.map Polynomial.C))
        ((Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X]) - M₂₂.map Polynomial.C)) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  congr 1
  refine Matrix.ext fun x y ↦ ?_
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply]

/-- Determinant of a quadratic polynomial `p₀ I + p₁ A + p₂ A^2` for a real Hermitian matrix `A`
in terms of its sorted eigenvalues `hA.eigenvalues₀`. -/
theorem det_poly₂_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (p₀ p₁ p₂ : ℝ[X]) :
    Matrix.det (p₀ • (1 : Matrix V V ℝ[X]) + p₁ • A.map Polynomial.C +
        p₂ • (A * A).map Polynomial.C) =
      ∏ i : Fin (Fintype.card V),
        (p₀ + p₁ * Polynomial.C (hA.eigenvalues₀ i) +
          p₂ * Polynomial.C (hA.eigenvalues₀ i) ^ 2) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let U_X : Matrix V V ℝ[X] := U.map Polynomial.C
  let U_X' : Matrix V V ℝ[X] := (star U).map Polynomial.C
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hUX : U_X * U_X' = 1 := by
    rw [← mapC_mul, hUU', mapC_one]
  have hUX' : U_X' * U_X = 1 := by
    rw [← mapC_mul, Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop, mapC_one]
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, RCLike.ofReal_real_eq_id, Function.comp_def] using hA.spectral_theorem
  let d : V → ℝ[X] := fun i ↦ Polynomial.C (hA.eigenvalues i)
  have hdiag_map : (Matrix.diagonal hA.eigenvalues).map Polynomial.C = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij, d]
  have hAX : A.map Polynomial.C = U_X * Matrix.diagonal d * U_X' := by
    rw [hspec, mapC_mul, mapC_mul, hdiag_map]
  have hAAX : (A * A).map Polynomial.C = U_X * Matrix.diagonal (fun i ↦ d i ^ 2) * U_X' := by
    rw [mapC_mul, hAX]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_X' U_X, hUX', Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
    simp [sq]
  have hmat : p₀ • (1 : Matrix V V ℝ[X]) + p₁ • A.map Polynomial.C +
      p₂ • (A * A).map Polynomial.C =
      U_X * Matrix.diagonal (fun i ↦ p₀ + p₁ * d i + p₂ * d i ^ 2) * U_X' := by
    have hdiag_eq : p₀ • (1 : Matrix V V ℝ[X]) + p₁ • Matrix.diagonal d +
        p₂ • Matrix.diagonal (fun i ↦ d i ^ 2) =
        Matrix.diagonal (fun i ↦ p₀ + p₁ * d i + p₂ * d i ^ 2) := by
      ext i j; by_cases hij : i = j <;> simp [hij, add_assoc]
    rw [← hdiag_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUX,
      Matrix.mul_smul, Matrix.smul_mul, ← hAX,
      Matrix.mul_smul, Matrix.smul_mul, ← hAAX]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUX,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [d, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Determinant of `p₀ I + p₁ A(G) + q₀ J` in `ℝ[X]` for an `r`-regular graph `G` on a nonempty
vertex type `V`, provided `p₀ + p₁ * C r ≠ 0`. -/
theorem det_poly_J_of_regular {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (p₀ p₁ q₀ : ℝ[X]) (hs : p₀ + p₁ * Polynomial.C (r : ℝ) ≠ 0) :
    Matrix.det (p₀ • (1 : Matrix V V ℝ[X]) + p₁ • (G.adjMatrix ℝ).map Polynomial.C +
        q₀ • (Matrix.of fun _ _ : V ↦ (1 : ℝ)).map Polynomial.C) =
      (p₀ + p₁ * Polynomial.C (r : ℝ) + q₀ * Polynomial.C (Fintype.card V : ℝ)) *
        ((∏ i : Fin (Fintype.card V), (p₀ + p₁ * Polynomial.C (G.adjEigenvalues i))) /
          (p₀ + p₁ * Polynomial.C (r : ℝ))) := by
  let A_X : Matrix V V ℝ[X] := (G.adjMatrix ℝ).map Polynomial.C
  let M : Matrix V V ℝ[X] := p₀ • (1 : Matrix V V ℝ[X]) + p₁ • A_X
  let j : Matrix V (Fin 1) ℝ[X] := fun _ _ ↦ 1
  let s : ℝ[X] := p₀ + p₁ * Polynomial.C (r : ℝ)
  have hJ : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).map Polynomial.C = j * jᵀ := by
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.mul_apply]
    simp [j]
    rfl
  have hAj : A_X * j = Polynomial.C (r : ℝ) • j := by
    refine Matrix.ext fun u _ ↦ ?_
    have hdeg : (∑ x : V, G.adjMatrix ℝ u x) = (r : ℝ) := by
      have h := hreg u
      rw [← G.card_neighborFinset_eq_degree] at h
      have hflt : (Finset.univ.filter fun x : V ↦ G.Adj u x) = G.neighborFinset u := by
        ext x; simp
      simpa [adjMatrix_apply, Finset.sum_boole, hflt] using congrArg (Nat.cast (R := ℝ)) h
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [A_X, j, Matrix.map_apply, mul_one, ← map_sum, smul_eq_mul]
    rw [hdeg]
  have hMj : M * j = s • j := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hAj, smul_smul,
      ← add_smul]
  have hjM : jᵀ * M = s • jᵀ := by
    have hMsym : Mᵀ = M := by
      refine Matrix.ext fun u v ↦ ?_
      simp [M, A_X, adjMatrix_apply, G.adj_comm, Matrix.one_apply, eq_comm]
    rw [← Matrix.transpose_transpose M, hMsym, ← Matrix.transpose_mul, hMj, Matrix.transpose_smul]
  have hjj : jᵀ * j = (Fintype.card V : ℝ[X]) • (1 : Matrix (Fin 1) (Fin 1) ℝ[X]) := by
    refine Matrix.ext fun a b ↦ ?_
    obtain rfl : a = 0 := Fin.eq_zero a
    obtain rfl : b = 0 := Fin.eq_zero b
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    have h2 : ∀ x : V, j x 0 = 1 := fun _ ↦ rfl
    simp [h2]
  have hB1 : Matrix.fromBlocks 1 (q₀ • j) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ[X]) *
      Matrix.fromBlocks M (-q₀ • j) jᵀ 1 =
      Matrix.fromBlocks (M + q₀ • (j * jᵀ)) 0 jᵀ 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hB2 : Matrix.fromBlocks (1 : Matrix V V ℝ[X]) 0 (-jᵀ) (s • 1) *
      Matrix.fromBlocks M (-q₀ • j) jᵀ 1 =
      Matrix.fromBlocks M (-q₀ • j) 0 ((s + q₀ * (Fintype.card V : ℝ[X])) • 1) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero, Matrix.neg_mul,
      hjM, neg_add_cancel, Matrix.mul_smul, Matrix.smul_mul, hjj]
    congr 1
    rw [neg_smul_neg, smul_smul, ← add_smul, add_comm]
  have hd1 := congrArg Matrix.det hB1
  have hd2 := congrArg Matrix.det hB2
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one,
    one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hd1
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, pow_one, mul_one, mul_one] at hd2
  have hdetM : Matrix.det M =
      ∏ i : Fin (Fintype.card V), (p₀ + p₁ * Polynomial.C (G.adjEigenvalues i)) := by
    simpa [M, A_X, adjEigenvalues_def] using
      det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real p₀ p₁ 0
  rw [hJ, ← hd1]
  have hmul_eq : s * Matrix.det (Matrix.fromBlocks M (-q₀ • j) jᵀ 1) =
      Matrix.det M * (s + q₀ * Polynomial.C (Fintype.card V : ℝ)) := by
    simpa [map_natCast] using hd2
  have hex_eig : ∃ i₀ : Fin (Fintype.card V), G.adjEigenvalues i₀ = (r : ℝ) := by
    have hcp : (G.adjMatrix ℝ).charpoly.eval (r : ℝ) = 0 := by
      rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun _ ↦ (1 : ℝ), Function.ne_iff.mpr ⟨Classical.arbitrary V, one_ne_zero⟩, ?_⟩
      ext u
      have h := hreg u
      rw [← G.card_neighborFinset_eq_degree] at h
      have hflt : (Finset.univ.filter fun x : V ↦ G.Adj u x) = G.neighborFinset u := by
        ext x; simp
      have hdeg : (∑ x : V, G.adjMatrix ℝ u x) = (r : ℝ) := by
        simpa [adjMatrix_apply, Finset.sum_boole, hflt] using congrArg (Nat.cast (R := ℝ)) h
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
      rw [hdeg, sub_self]
    rw [G.charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod] at hcp
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hcp
    exact ⟨i₀, (sub_eq_zero.mp (by simpa using hi₀)).symm⟩
  obtain ⟨i₀, hi₀⟩ := hex_eig
  let P : ℝ[X] := ∏ i ∈ Finset.univ.erase i₀, (p₀ + p₁ * Polynomial.C (G.adjEigenvalues i))
  have hdetM_fac : Matrix.det M = s * P := by
    rw [hdetM, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
  have hres : Matrix.det (Matrix.fromBlocks M (-q₀ • j) jᵀ 1) =
      (s + q₀ * Polynomial.C (Fintype.card V : ℝ)) * P := by
    apply mul_left_cancel₀ hs
    rw [hmul_eq, hdetM_fac]; ring
  rw [hres, ← hdetM, hdetM_fac, mul_div_cancel_left₀ _ hs]

/-- Computing `convexAdjEnergy H α` directly from any linear factorization of
`H.convexAdjCharpoly α`. -/
theorem convexAdjEnergy_eq_sum_of_charpoly {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (α : ℝ) {ι : Type*} (s : Finset ι)
    (μ : ι → ℝ)
    (hcp : H.convexAdjCharpoly α = ∏ k ∈ s, (Polynomial.X - Polynomial.C (μ k))) :
    convexAdjEnergy H α =
      ∑ k ∈ s, |μ k - 2 * α * (H.edgeFinset.card : ℝ) / (Fintype.card W : ℝ)| := by
  have hroots : (H.convexAdjCharpoly α).roots = s.val.map μ := by
    rw [hcp, show (∏ k ∈ s, (Polynomial.X - Polynomial.C (μ k))) =
      ((s.val.map μ).map fun r ↦ Polynomial.X - Polynomial.C r).prod by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [convexAdjEnergy_def, convexAdjSpectrum_def, hroots, Multiset.map_map]
  rfl

/-- Computing `H.energy` directly from any linear factorization of `(H.adjMatrix ℝ).charpoly`. -/
theorem energy_eq_sum_of_charpoly {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    (hcp : (H.adjMatrix ℝ).charpoly = ∏ k ∈ s, (Polynomial.X - Polynomial.C (μ k))) :
    H.energy = ∑ k ∈ s, |μ k| := by
  have h := convexAdjEnergy_eq_sum_of_charpoly H 0 s μ
    (by simpa [convexAdjCharpoly_def, convexAdjMatrix_zero] using hcp)
  simpa [convexAdjEnergy_zero] using h

/-- For `|u| ≤ v`, `|u + v| + |u - v| = 2 * v`. -/
theorem abs_add_abs_of_le {u v : ℝ} (h : |u| ≤ v) :
    |u + v| + |u - v| = 2 * v := by
  have huv := abs_le.mp h
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- If `x₂ ≤ x₁` and `μ` lies between `x₂` and `x₁` in the product sense `(μ - x₁) * (μ - x₂) ≤ 0`,
then `|x₁ - μ| + |x₂ - μ| = x₁ - x₂`. -/
theorem abs_sub_add_abs_sub_eq_of_mul_nonpos {x₁ x₂ μ : ℝ} (h12 : x₂ ≤ x₁)
    (hmul : (μ - x₁) * (μ - x₂) ≤ 0) :
    |x₁ - μ| + |x₂ - μ| = x₁ - x₂ := by
  have hx₂ : x₂ ≤ μ := by
    by_contra hlt; push Not at hlt
    nlinarith
  have hx₁ : μ ≤ x₁ := by
    by_contra hlt; push Not at hlt
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hx₁), abs_of_nonpos (sub_nonpos.mpr hx₂)]
  ring

private lemma card_incidentEdges_eq_degree_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, eq_comm]
  refine Finset.card_bij
    (fun u hu ↦ ⟨s(v, u), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u).mp hu)⟩)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v u⟩)
    (fun _ _ _ _ h ↦ Sym2.congr_right.mp (Subtype.mk.inj h)) (fun ⟨e₀, he₀⟩ he ↦ ?_)
  rcases Sym2.exists.mp ⟨e₀, rfl⟩ with ⟨a, b, rfl⟩
  have hab : G.Adj a b := G.mem_edgeSet.mp he₀
  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he).2 with rfl | rfl
  · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, rfl⟩
  · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩

private lemma incMatrix_apply_of_mem_edgeSet {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.incMatrix ℝ u e = if u ∈ e then (1 : ℝ) else 0 := by
  by_cases hu : u ∈ e
  · have hmem : e ∈ G.incidenceSet u := ⟨he, hu⟩
    rw [G.incMatrix_apply, Set.indicator_of_mem hmem, Pi.one_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  · have hnmem : e ∉ G.incidenceSet u := fun h ↦ hu h.2
    rw [G.incMatrix_apply, Set.indicator_of_notMem hnmem,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- For any finite simple graph `G`, `R(G) * R(G)ᵀ = A(G) + D(G)`. -/
theorem incMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V) *
        ((G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V))ᵀ =
      G.adjMatrix ℝ + G.degMatrix ℝ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
    Matrix.add_apply]
  have hterm : ∀ e : G.edgeSet, G.incMatrix ℝ u e.1 * G.incMatrix ℝ v e.1 =
      if u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V) then (1 : ℝ) else 0 := by
    rintro ⟨e, he⟩
    rw [incMatrix_apply_of_mem_edgeSet G u he, incMatrix_apply_of_mem_edgeSet G v he]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_boole]
  by_cases huv : u = v
  · subst huv
    have hflt : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ u ∈ (e : Sym2 V)) =
        Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) := by
      ext e; simp
    rw [hflt, card_incidentEdges_eq_degree_aux]
    simp [adjMatrix_apply, SimpleGraph.degMatrix]
  · simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, add_zero, adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · have hflt : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) =
          {⟨s(u, v), G.mem_edgeSet.mpr hadj⟩} := by
        ext ⟨e, he⟩; rcases Sym2.exists.mp ⟨e, rfl⟩ with ⟨a, b, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.mk.injEq, Sym2.mem_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl huv
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl huv
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      rw [hflt, Finset.card_singleton, Nat.cast_one, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    · have hflt : (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) =
          ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨e, he⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases Sym2.exists.mp ⟨e, rfl⟩ with ⟨a, b, rfl⟩
        have hab : G.Adj a b := G.mem_edgeSet.mp he
        rcases Sym2.mem_iff.mp hmem.1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hmem.2 with rfl | rfl
        · exact huv rfl
        · exact hadj hab
        · exact hadj hab.symm
        · exact huv rfl
      rw [hflt, Finset.card_empty, Nat.cast_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)]

/-- For an `r`-regular graph `G`, `R(G) * R(G)ᵀ = A(G) + r • I`. -/
theorem incMatrix_mul_transpose_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V) *
        ((G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V))ᵀ =
      G.adjMatrix ℝ + (r : ℝ) • (1 : Matrix V V ℝ) := by
  rw [incMatrix_mul_transpose]
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.degMatrix, hreg u]
  · simp [SimpleGraph.degMatrix, huv]

/-- For any graph `G`, `R(G)ᵀ * R(G) = A(L(G)) + 2 • I`. -/
theorem transpose_mul_incMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V))ᵀ *
        (G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V) =
      G.lineGraph.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) := by
  ext ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
  rcases Sym2.exists.mp ⟨e₁, rfl⟩ with ⟨a, b, rfl⟩
  rcases Sym2.exists.mp ⟨e₂, rfl⟩ with ⟨c, d, rfl⟩
  have hab : G.Adj a b := G.mem_edgeSet.mp he₁
  have hne_ab : a ≠ b := G.ne_of_adj hab
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ u : V, G.incMatrix ℝ u s(a, b) * G.incMatrix ℝ u s(c, d) =
      if u ∈ s(a, b) ∧ u ∈ s(c, d) then (1 : ℝ) else 0 := fun u ↦ by
    rw [incMatrix_apply_of_mem_edgeSet G u he₁, incMatrix_apply_of_mem_edgeSet G u he₂]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_boole]
  by_cases heq : (⟨s(a, b), he₁⟩ : G.edgeSet) = ⟨s(c, d), he₂⟩
  · have hcd : s(c, d) = s(a, b) := (Subtype.mk.inj heq).symm
    have hflt : (Finset.univ.filter fun u : V ↦ u ∈ s(a, b) ∧ u ∈ s(c, d)) = {a, b} := by
      ext u; simp [hcd, Sym2.mem_iff]
    rw [heq, hflt, Finset.card_pair hne_ab]
    simp [adjMatrix_apply]
  · simp only [Matrix.one_apply_ne heq, mul_zero, add_zero, adjMatrix_apply,
      lineGraph_adj_iff_exists]
    split_ifs with hadj
    · obtain ⟨_, u, hu1, hu2⟩ := hadj
      have hflt : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ v ∈ s(c, d)) = {u} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun hvu ↦ hvu ▸ ⟨hu1, hu2⟩⟩
        rcases Sym2.mem_iff.mp hu1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
        · rfl
        · exfalso; apply heq; rw [Subtype.mk.injEq]
          rcases Sym2.mem_iff.mp hu2 with h1 | h1 <;> rcases Sym2.mem_iff.mp hv2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_ab
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hne_ab
        · exfalso; apply heq; rw [Subtype.mk.injEq]
          rcases Sym2.mem_iff.mp hu2 with h1 | h1 <;> rcases Sym2.mem_iff.mp hv2 with h2 | h2
          · exact absurd (h2.trans h1.symm) hne_ab
          · rw [h1, h2, Sym2.eq_swap]
          · rw [h1, h2]
          · exact absurd (h2.trans h1.symm) hne_ab
        · rfl
      have hcard : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ v ∈ s(c, d)).card =
          ({u} : Finset V).card :=
        congrArg Finset.card hflt
      rw [hcard, Finset.card_singleton, Nat.cast_one]
    · have hflt : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ v ∈ s(c, d)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hadj ⟨heq, v, hv⟩
      have hcard : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ v ∈ s(c, d)).card =
          (∅ : Finset V).card :=
        congrArg Finset.card hflt
      rw [hcard, Finset.card_empty, Nat.cast_zero]

/-- Characteristic polynomial identity for the line graph `G.lineGraph` of an `r`-regular graph `G`:
`(X + 2)^p * charpoly(A(L(G))) = (X + 2)^q * ∏ i, (X - C (λ_i + r - 2))`. -/
theorem lineGraph_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    (Polynomial.X + 2) ^ Fintype.card V * (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ G.edgeFinset.card *
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (G.adjEigenvalues i + r - 2)) := by
  let R : Matrix V G.edgeSet ℝ :=
    (G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V)
  let R_X : Matrix V G.edgeSet ℝ[X] := R.map Polynomial.C
  have hsylv := det_sub_smul_one_mul_comm (Polynomial.X + 2) R_Xᵀ R_X
  have hRT : R_Xᵀ = Rᵀ.map Polynomial.C := by ext _ _; rfl
  have hRTR : R_Xᵀ * R_X = (G.lineGraph.adjMatrix ℝ).map Polynomial.C +
      (2 : ℝ[X]) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) := by
    rw [hRT, ← mapC_mul, transpose_mul_incMatrix G, mapC_add, mapC_smul,
      mapC_one (n := G.edgeSet), map_ofNat]
  have hRRT : R_X * R_Xᵀ = (G.adjMatrix ℝ).map Polynomial.C +
      Polynomial.C (r : ℝ) • (1 : Matrix V V ℝ[X]) := by
    rw [hRT, ← mapC_mul, incMatrix_mul_transpose_of_regular G hreg, mapC_add, mapC_smul,
      mapC_one (n := V)]
  have hLHS : (Polynomial.X + 2 : ℝ[X]) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) - R_Xᵀ * R_X =
      (G.lineGraph.adjMatrix ℝ).charmatrix := by
    rw [hRTR, Matrix.charmatrix]
    refine Matrix.ext fun e₁ e₂ ↦ ?_
    by_cases he : e₁ = e₂ <;> simp [he, sub_eq_add_neg]
  have hRHS : (Polynomial.X + 2 : ℝ[X]) • (1 : Matrix V V ℝ[X]) - R_X * R_Xᵀ =
      (Polynomial.X + 2 - Polynomial.C (r : ℝ)) • (1 : Matrix V V ℝ[X]) +
        (-1 : ℝ[X]) • (G.adjMatrix ℝ).map Polynomial.C +
        (0 : ℝ[X]) • ((G.adjMatrix ℝ * G.adjMatrix ℝ).map Polynomial.C) := by
    rw [hRRT]
    refine Matrix.ext fun u v ↦ ?_
    by_cases hu : u = v <;> simp [hu]
  have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := G.card_edgeSet
  have hdetL : (G.lineGraph.adjMatrix ℝ).charpoly =
      Matrix.det ((Polynomial.X + 2 : ℝ[X]) •
        (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) - R_Xᵀ * R_X) := by
    rw [Matrix.charpoly, hLHS]
  rw [hdetL, hsylv, hcardE, hRHS,
    det_poly₂_of_isHermitian G.isHermitian_adjMatrix_real
      (Polynomial.X + 2 - Polynomial.C (r : ℝ)) (-1) 0]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [adjEigenvalues_def, zero_mul, add_zero, map_sub, map_add, map_ofNat]; ring

/-- Every real Hermitian matrix `A` admits a unit-norm eigenvector `v` (`v ⬝ᵥ v = 1`) for each
sorted eigenvalue `hA.eigenvalues₀ i`. -/
theorem exists_unit_eigenvector_of_isHermitian {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card W)) :
    ∃ v : W → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = hA.eigenvalues₀ i • v := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card W))
  let b := Matrix.IsHermitian.eigenvectorBasis hA
  let v : W → ℝ := ⇑(b (e i))
  refine ⟨v, ?_, ?_⟩
  · have hnorm : ‖b (e i)‖ = 1 := b.orthonormal.1 (e i)
    have hinner : inner ℝ (b (e i)) (b (e i)) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
  · have hmul := Matrix.IsHermitian.mulVec_eigenvectorBasis hA (e i)
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at hmul
    exact hmul

/-- For any `r`-regular finite simple graph `G`, `|G.adjEigenvalues i| ≤ r`. -/
theorem abs_eigenvalue_le_of_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) : |G.adjEigenvalues i| ≤ (r : ℝ) := by
  obtain ⟨v, hv_norm, heig⟩ := exists_unit_eigenvector_of_isHermitian G.isHermitian_adjMatrix_real i
  have hv_ne : v ≠ 0 := by
    intro h0; simp [h0] at hv_norm
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |v j|)
    ⟨(Fintype.equivFin V).symm i, Finset.mem_univ _⟩
  have hu_pos : 0 < |v u| := by
    by_contra hle; push Not at hle
    have h0 : v = 0 := funext fun j ↦ abs_eq_zero.mp
      (le_antisymm (le_trans (hu_max j (Finset.mem_univ j)) hle) (abs_nonneg _))
    exact hv_ne h0
  have heig_u : (G.adjMatrix ℝ *ᵥ v) u = G.adjEigenvalues i * v u := by
    simpa [adjEigenvalues_def] using congrFun heig u
  have hbound : |G.adjEigenvalues i| * |v u| ≤ (r : ℝ) * |v u| := by
    rw [← abs_mul, ← heig_u, Matrix.mulVec]
    calc |∑ w : V, G.adjMatrix ℝ u w * v w|
        ≤ ∑ w : V, |G.adjMatrix ℝ u w * v w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : V, (if G.Adj u w then (1 : ℝ) else 0) * |v u| := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hadj : G.Adj u w
          · simp [adjMatrix_apply, hadj, hu_max w (Finset.mem_univ w)]
          · simp [adjMatrix_apply, hadj]
      _ = (r : ℝ) * |v u| := by
          rw [← Finset.sum_mul]
          congr 1
          have hdeg : (∑ w : V, if G.Adj u w then (1 : ℝ) else 0) = (r : ℝ) := by
            have h := hreg u
            rw [← G.card_neighborFinset_eq_degree] at h
            have hflt : (Finset.univ.filter fun w : V ↦ G.Adj u w) = G.neighborFinset u := by
              ext w; simp
            rw [Finset.sum_boole, hflt, h]
          exact hdeg
  exact le_of_mul_le_mul_right hbound hu_pos

/-- Every real adjacency eigenvalue of a line graph `G.lineGraph` is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_lineGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card G.edgeSet)) :
    (-2 : ℝ) ≤ G.lineGraph.adjEigenvalues i := by
  let R : Matrix V G.edgeSet ℝ :=
    (G.incMatrix ℝ).submatrix (id : V → V) (Subtype.val : G.edgeSet → Sym2 V)
  obtain ⟨v, hv_norm, heig⟩ :=
    exists_unit_eigenvector_of_isHermitian G.lineGraph.isHermitian_adjMatrix_real i
  have hnonneg : 0 ≤ (R *ᵥ v) ⬝ᵥ (R *ᵥ v) :=
    Finset.sum_nonneg fun u _ ↦ mul_self_nonneg ((R *ᵥ v) u)
  have hquad : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = G.lineGraph.adjEigenvalues i + 2 := by
    calc (R *ᵥ v) ⬝ᵥ (R *ᵥ v)
        = (R *ᵥ v) ᵥ* R ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
      _ = (Rᵀ *ᵥ (R *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ v)) := dotProduct_comm _ _
      _ = v ⬝ᵥ ((Rᵀ * R) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ ((G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1) *ᵥ v) := by
            rw [transpose_mul_incMatrix G]
      _ = v ⬝ᵥ (G.lineGraph.adjEigenvalues i • v + (2 : ℝ) • v) := by
            rw [Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, adjEigenvalues_def]
      _ = G.lineGraph.adjEigenvalues i * (v ⬝ᵥ v) + 2 * (v ⬝ᵥ v) := by
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      _ = G.lineGraph.adjEigenvalues i + 2 := by rw [hv_norm, mul_one, mul_one]
  linarith

end SpectralAndEnergyBridges

end Papers.arxiv_2404_03905
