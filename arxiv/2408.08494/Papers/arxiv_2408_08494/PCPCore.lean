module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Projection-Cost Preserving Sketches: Core Theory (`arXiv:2408.08494`)

This module formalizes Definition 3.4 (column projection-cost preserving sketches),
Lemma 3.6 (`lem:one_side`), its literal counterexample and sharp repair, PCP composition
(`main.tex:500`), and the deterministic head–tail SVD criterion of Cohen–Elder–Musco–Musco–Persu
(2015, Theorem 12) for verifying `(ε, 0, k)`-column PCPs.

## Main definitions

* `Papers.arxiv_2408_08494.IsOrthProjRank`: orthogonal projection matrix of exact rank `k`.
* `Papers.arxiv_2408_08494.IsColumnPCP`: `(ε, c, k)`-column projection-cost preserving sketch
  (Definition 3.4).

## Main results

* `Papers.arxiv_2408_08494.exists_orthProjRank_residual_eq`: attainment of `‖A - A_k‖_F^2` by
  a rank-`k` orthogonal projection (`k ≤ d`).
* `Papers.arxiv_2408_08494.lem_one_side_literal_counterexample`: counterexample to the
  unscaled lower bound in `main.tex:508`.
* `Papers.arxiv_2408_08494.lem_one_side`: sharp repaired Lemma 3.6 (`(1 - ε)` lower bound).
* `Papers.arxiv_2408_08494.lem_one_side_rescaled`: rescaled one-sided guarantee used in
  Theorem 3.7.
* `Papers.arxiv_2408_08494.pcp_comp`: composition of `(ε, 0, k)`-column PCPs (`main.tex:500`).
* `Papers.arxiv_2408_08494.exists_headTail_split` &
  `Papers.arxiv_2408_08494.isColumnPCP_of_stableRank_and_tailFrob`: deterministic `[CEM+15]`
  Theorem 12 PCP criterion reduced to one stable-rank operator-norm bound and one scalar Frobenius
  tail bound.
-/

public section

namespace Papers.arxiv_2408_08494

open Real Matrix Matrix.OrderedSVD
open scoped BigOperators RealInnerProductSpace

/-! ### Definition 3.4: Orthogonal projections and column PCPs -/

/-- A `d × d` real matrix `P` is a rank-`k` orthogonal projection if `Pᵀ = P`, `P * P = P`,
and `P.rank = k`. -/
@[expose] def IsOrthProjRank {d : ℕ} (k : ℕ) (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.rank = k

open scoped Matrix.Norms.Frobenius in
/-- **Definition 3.4** (`[CEM+15]`): `S ∈ ℝ^{s × n}` is an `(ε, c, k)`-column projection-cost
preserving sketch of `A ∈ ℝ^{n × d}` if for every rank-`k` orthogonal projection matrix `P`,
`(1 - ε) ‖A (I - P)‖_F^2 ≤ ‖S A (I - P)‖_F^2 + c ≤ (1 + ε) ‖A (I - P)‖_F^2`. -/
@[expose] def IsColumnPCP {n d s : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε c : ℝ) (k : ℕ)
    (S : Matrix (Fin s) (Fin n) ℝ) : Prop :=
  ∀ P : Matrix (Fin d) (Fin d) ℝ, IsOrthProjRank k P →
    (1 - ε) * ‖A * (1 - P)‖ ^ 2 ≤ ‖S * A * (1 - P)‖ ^ 2 + c ∧
    ‖S * A * (1 - P)‖ ^ 2 + c ≤ (1 + ε) * ‖A * (1 - P)‖ ^ 2

/-! ### Elementary Frobenius, trace, and orthogonal projection helpers -/

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  have h1 := sum_sq_singVal_eq_frobenius_norm_sq A
  have h2 := sum_sq_singVal_eq_re_trace_conjTranspose_mul A
  simpa [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] using h1.symm.trans h2

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_sq_mul_unitary_left_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ) :
    ‖(U : Matrix (Fin m) (Fin m) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← sum_sq_singVal_eq_frobenius_norm_sq, ← sum_sq_singVal_eq_frobenius_norm_sq,
    singVal_unitary_mul_mul_unitary]

theorem isOrthProj_spectralOpNorm_le_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPT : Pᵀ = P) (hP2 : P * P = P) : spectralOpNorm P ≤ 1 := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  change ‖Matrix.toEuclideanLin P x‖ ≤ ‖x‖
  have hsq : ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ ‖x‖ * ‖Matrix.toEuclideanLin P x‖ := by
    have hinner : ‖Matrix.toEuclideanLin P x‖ ^ 2 = ⟪x, Matrix.toEuclideanLin P x⟫ := by
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin P (1 : Matrix (Fin d) (Fin d) ℝ) x
      have hone : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)
          (Matrix.toEuclideanLin P x) = Matrix.toEuclideanLin P x := by
        ext i; simp [Matrix.toEuclideanLin]
      simp only [hone, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hPT,
        hP2] at h1
      rw [← real_inner_self_eq_norm_sq, h1]
    rw [hinner]
    exact real_inner_le_norm x (Matrix.toEuclideanLin P x)
  by_cases h0 : ‖Matrix.toEuclideanLin P x‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖Matrix.toEuclideanLin P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem isOrthProj_one_sub {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hPT : Pᵀ = P) (hP2 : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  constructor
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hPT]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel

open scoped Matrix.Norms.Frobenius in
theorem abs_trace_transpose_mul_le_frobenius {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have h1 : (Aᵀ * B).trace = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [h1]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m × Fin n))
    (fun p ↦ |A p.1 p.2|) (fun p ↦ |B p.1 p.2|)
  have hA : ∑ p : Fin m × Fin n, |A p.1 p.2| ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
    simp [sq_abs]
  have hB : ∑ p : Fin m × Fin n, |B p.1 p.2| ^ 2 = ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type]
    simp [sq_abs]
  rw [hA, hB, Real.sqrt_sq (norm_nonneg A), Real.sqrt_sq (norm_nonneg B)] at hcs
  calc |∑ i : Fin m, ∑ j : Fin n, A i j * B i j|
      ≤ ∑ i : Fin m, |∑ j : Fin n, A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j * B i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : Fin m × Fin n, |A p.1 p.2| * |B p.1 p.2| := by
        rw [Fintype.sum_prod_type]; simp [abs_mul]
    _ ≤ ‖A‖ * ‖B‖ := hcs

open scoped Matrix.Norms.Frobenius in
theorem abs_trace_quad_le_spectralOpNorm_mul_frobSq {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin d) ℝ) :
    |(Bᵀ * M * B).trace| ≤ spectralOpNorm M * ‖B‖ ^ 2 := by
  have htr : (Bᵀ * M * B).trace = ∑ j : Fin d,
      ⟪WithLp.toLp 2 (fun i ↦ B i j),
        Matrix.toEuclideanLin M (WithLp.toLp 2 (fun i ↦ B i j))⟫ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [htr]
  calc |∑ j : Fin d, ⟪WithLp.toLp 2 (fun i ↦ B i j),
          Matrix.toEuclideanLin M (WithLp.toLp 2 (fun i ↦ B i j))⟫|
      ≤ ∑ j : Fin d, |⟪WithLp.toLp 2 (fun i ↦ B i j),
          Matrix.toEuclideanLin M (WithLp.toLp 2 (fun i ↦ B i j))⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, spectralOpNorm M * ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i ↦ B i j)
        calc |⟪x, Matrix.toEuclideanLin M x⟫|
            ≤ ‖x‖ * ‖Matrix.toEuclideanLin M x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (spectralOpNorm M * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralOpNorm_mul M x)
                (norm_nonneg x)
          _ = spectralOpNorm M * ‖x‖ ^ 2 := by ring
    _ = spectralOpNorm M * ∑ j : Fin d, ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = spectralOpNorm M * ‖B‖ ^ 2 := by
        congr 1
        rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_mul_le_mul_spectralOpNorm {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin d) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * spectralOpNorm B := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * spectralOpNorm B) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun l ↦ A i l)
    have hrow : ∑ j : Fin d, ((A * B) i j) ^ 2 = ‖Matrix.toEuclideanLin Bᵀ row‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, row, mul_comm]
    rw [hrow]
    have hle := norm_toEuclideanLin_le_spectralOpNorm_mul Bᵀ row
    rw [spectralOpNorm_transpose] at hle
    have hsq1 : ‖Matrix.toEuclideanLin Bᵀ row‖ ^ 2 ≤ (spectralOpNorm B * ‖row‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hrow_sq : ‖row‖ ^ 2 = ∑ l : Fin n, (A i l) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [row, Real.norm_eq_abs, sq_abs]
    linarith [show (spectralOpNorm B * ‖row‖) ^ 2 = (∑ l : Fin n, (A i l) ^ 2) *
      spectralOpNorm B ^ 2 by rw [mul_pow, hrow_sq]; ring]
  have hrhs_nn : 0 ≤ ‖A‖ * spectralOpNorm B := mul_nonneg (norm_nonneg A) (spectralOpNorm_nonneg B)
  nlinarith [norm_nonneg (A * B)]

open scoped Matrix.Norms.Frobenius in
theorem frobenius_norm_le_sqrt_rows_mul_spectralOpNorm {r d : ℕ}
    (M : Matrix (Fin r) (Fin d) ℝ) :
    ‖M‖ ≤ Real.sqrt r * spectralOpNorm M := by
  have hsq : ‖M‖ ^ 2 ≤ (Real.sqrt r * spectralOpNorm M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), frobenius_norm_sq_eq_sum_sq]
    calc ∑ i : Fin r, ∑ j : Fin d, (M i j) ^ 2
        ≤ ∑ _i : Fin r, spectralOpNorm M ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ∑ j : Fin d, (M i j) ^ 2 =
              ‖Matrix.toEuclideanLin Mᵀ (EuclideanSpace.single i 1)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          rw [h1]
          have hle := norm_toEuclideanLin_le_spectralOpNorm_mul Mᵀ (EuclideanSpace.single i 1)
          have hsing1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin r))‖ = 1 := by
            simp
          rw [spectralOpNorm_transpose, hsing1, mul_one] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (r : ℝ) * spectralOpNorm M ^ 2 := by simp
  have hrhs_nn : 0 ≤ Real.sqrt r * spectralOpNorm M :=
    mul_nonneg (Real.sqrt_nonneg r) (spectralOpNorm_nonneg M)
  nlinarith [norm_nonneg M]

/-! ### Attainment of `‖A - A_k‖_F^2` by a rank-`k` orthogonal projection -/

open scoped Matrix.Norms.Frobenius in
theorem rankKResidualSq_le_frobenius_mul_one_sub {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {k : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.rank ≤ k) :
    rankKResidualSq A k ≤ ‖A * (1 - P)‖ ^ 2 := by
  have hAP : (A * P).rank ≤ k := (Matrix.rank_mul_le_right A P).trans hP
  have hsub : A * (1 - P) = A - A * P := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hsub]
  exact (rankKResidualSq_isLeast A k).2 ⟨A * P, hAP, rfl⟩

open scoped Matrix.Norms.Frobenius in
theorem exists_orthProjRank_residual_eq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {k : ℕ} (hkd : k ≤ d) :
    ∃ P : Matrix (Fin d) (Fin d) ℝ,
      IsOrthProjRank k P ∧ ‖A * (1 - P)‖ ^ 2 = rankKResidualSq A k := by
  obtain ⟨U, V, hSVD⟩ := exists_svd_factorization A
  let Vm : Matrix (Fin d) (Fin d) ℝ := (V : Matrix (Fin d) (Fin d) ℝ)
  have hVh : ((V : Matrix (Fin d) (Fin d) ℝ))ᴴ = Vmᵀ := by
    simp [Vm, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hVVt : Vm * Vmᵀ = 1 := by
    have h := Unitary.coe_mul_star_self V
    simpa [Vm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hVtV : Vmᵀ * Vm = 1 := by
    have h := Unitary.coe_star_mul_self V
    simpa [Vm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun j : Fin d ↦ if (j : ℕ) < k then (1 : ℝ) else 0
  let P : Matrix (Fin d) (Fin d) ℝ := Vm * D * Vmᵀ
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, D,
      Matrix.mul_assoc]
  · have hDD : D * D = D := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp
    calc P * P = Vm * D * (Vmᵀ * Vm) * D * Vmᵀ := by simp only [P, Matrix.mul_assoc]
      _ = Vm * (D * D) * Vmᵀ := by rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hDD]
  · have hP_le : P.rank ≤ D.rank := by
      calc P.rank = (Vm * (D * Vmᵀ)).rank := by simp only [P, Matrix.mul_assoc]
        _ ≤ (D * Vmᵀ).rank := Matrix.rank_mul_le_right _ _
        _ ≤ D.rank := Matrix.rank_mul_le_left _ _
    have hD_le : D.rank ≤ P.rank := by
      have hD_eq : D = Vmᵀ * P * Vm := by
        calc D = (Vmᵀ * Vm) * D * (Vmᵀ * Vm) := by rw [hVtV, Matrix.one_mul, Matrix.mul_one]
          _ = Vmᵀ * P * Vm := by simp only [P, Matrix.mul_assoc]
      rw [hD_eq]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    have hD_rank : D.rank = k := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun j : Fin d ↦
          (if (j : ℕ) < k then (1 : ℝ) else 0) ≠ 0) =
          Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k := by
        ext j; simp
      rw [hfilt]
      have hbij : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
            Fin.ext rfl⟩
      simpa using hbij
    omega
  · have h1P : 1 - P = Vm * (1 - D) * Vmᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVt]
    let Smat : Matrix (Fin n) (Fin d) ℝ := rectDiag n d (fun i ↦ singVal A i)
    have hSVD' : A = (U : Matrix (Fin n) (Fin n) ℝ) * Smat * Vmᵀ := by
      simpa [Smat, hVh] using hSVD
    have hmul : A * (1 - P) =
        (U : Matrix (Fin n) (Fin n) ℝ) * (Smat * (1 - D)) *
          ((star V : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
      have hstarV : ((star V : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
        Vmᵀ := by
        simp [Vm, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hstarV]
      calc A * (1 - P)
          = (U : Matrix (Fin n) (Fin n) ℝ) * Smat * Vmᵀ * (Vm * (1 - D) * Vmᵀ) := by
              rw [h1P, hSVD']
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * Smat * (Vmᵀ * Vm) * (1 - D) * Vmᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * (Smat * (1 - D)) * Vmᵀ := by
              rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, frobenius_norm_sq_mul_unitary_left_right _ U (star V), frobenius_norm_sq_eq_sum_sq]
    have hentry : ∀ (i : Fin n) (j : Fin d),
        (Smat * (1 - D) : Matrix (Fin n) (Fin d) ℝ) i j =
          if h : (i : ℕ) = (j : ℕ) ∧ k ≤ (i : ℕ) then
            singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, h.1 ▸ j.isLt⟩⟩
          else 0 := by
      intro i j
      have h1 : (Smat * (1 - D) : Matrix (Fin n) (Fin d) ℝ) i j = Smat i j - (Smat * D) i j := by
        rw [Matrix.mul_sub Smat 1 D, Matrix.mul_one, Matrix.sub_apply]
      rw [h1, Matrix.mul_diagonal]
      simp only [Smat, rectDiag_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · by_cases hik : k ≤ (i : ℕ)
        · have hnot : ¬ (j : ℕ) < k := by omega
          simp [hij, hnot]
        · have hlt : (j : ℕ) < k := by omega
          simp [hij, hlt]
      · simp [hij]
    simp_rw [hentry]
    rw [rankKResidualSq_eq_sum]
    calc ∑ i : Fin n, ∑ j : Fin d,
          (if h : (i : ℕ) = (j : ℕ) ∧ k ≤ (i : ℕ) then
            singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, h.1 ▸ j.isLt⟩⟩ else 0) ^ 2
        = ∑ i : Fin n, if hi : (i : ℕ) < d then
            (if k ≤ (i : ℕ) then singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 else 0)
          else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : (i : ℕ) < d
          · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
            · by_cases hik : k ≤ (i : ℕ) <;> simp [hik]
            · intro j _ hne
              have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
              simp [hval]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [dite_eq_right hi]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hval : (i : ℕ) ≠ (j : ℕ) := by omega
            simp [hval]
      _ = ∑ i : Fin (min n d), if k ≤ (i : ℕ) then singVal A i ^ 2 else 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < d)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < d),
              (if hi : (i : ℕ) < d then
                (if k ≤ (i : ℕ) then singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 else 0)
              else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [hz, add_zero]
          refine Finset.sum_bij (fun i hi ↦ ⟨i.val, Nat.lt_min.mpr ⟨i.isLt,
              (Finset.mem_filter.mp hi).2⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun l _ ↦ ⟨⟨l.val, (Nat.lt_min.mp l.isLt).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp l.isLt).2⟩, Fin.ext rfl⟩)
            fun i hi ↦ by
              have hlt : (i : ℕ) < d := (Finset.mem_filter.mp hi).2
              simp [hlt]

/-! ### Lemma 3.6 (`lem:one_side`): Counterexample, sharp repair, rescaling, and composition -/

/-- **Counterexample to literal Lemma 3.6 (`main.tex:504–510`)**:
For any `0 < ε < 1`, taking `A = diag(2, 1) ∈ ℝ^{2 × 2}` and `S = √(1 - ε) • I_2` yields a valid
`(ε, 0, 1)`-column PCP of `A` (with `k = 1 ≤ d = 2`), yet
`‖S A - [S A]_1‖_F^2 + 0 = 1 - ε < 1 = ‖A - A_1‖_F^2`, refuting the unscaled lower bound
`‖A - A_k‖_F^2 ≤ ‖S A - [S A]_k‖_F^2 + c` on `main.tex:508`. -/
theorem lem_one_side_literal_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ),
      IsColumnPCP A ε 0 1 S ∧ rankKResidualSq (S * A) 1 + 0 < rankKResidualSq A 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    rectDiag 2 2 (fun i : Fin (min 2 2) ↦ if (i : ℕ) = 0 then (2 : ℝ) else 1)
  let α : ℝ := Real.sqrt (1 - ε)
  let S : Matrix (Fin 2) (Fin 2) ℝ := α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1ε : 0 < 1 - ε := by linarith
  have hα_sq : α ^ 2 = 1 - ε := Real.sq_sqrt h1ε.le
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  refine ⟨A, S, ?_, ?_⟩
  · open scoped Matrix.Norms.Frobenius in
    intro P _
    have hSA : S * A * (1 - P) = α • (A * (1 - P)) := by
      simp [S]
    rw [hSA, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow, hα_sq, add_zero]
    constructor
    · exact le_rfl
    · have hnn : 0 ≤ ‖A * (1 - P)‖ ^ 2 := sq_nonneg _
      nlinarith
  · have hanti : Antitone (fun i : Fin (min 2 2) ↦ if (i : ℕ) = 0 then (2 : ℝ) else 1) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hnn : ∀ i : Fin (min 2 2), 0 ≤ (if (i : ℕ) = 0 then (2 : ℝ) else 1) := by
      intro i; split_ifs <;> norm_num
    have hsingA : ∀ i : Fin (min 2 2),
        singVal A i = if (i : ℕ) = 0 then (2 : ℝ) else 1 := fun i ↦
      singVal_rectDiag 2 2 (𝕜 := ℝ) _ hnn hanti i
    have hSA : S * A = α • A := by simp [S]
    have hsingSA : ∀ i : Fin (min 2 2),
        singVal (S * A) i = α * singVal A i := fun i ↦ by
      rw [hSA, singVal_smul, Real.norm_of_nonneg hα_nn]
    have hRA : rankKResidualSq A 1 = 1 := by
      change (∑ i : Fin 2, if 1 ≤ (i : ℕ) then singVal A i ^ 2 else 0) = 1
      rw [Fin.sum_univ_two]
      simp [hsingA]
    have hRSA : rankKResidualSq (S * A) 1 = 1 - ε := by
      change (∑ i : Fin 2, if 1 ≤ (i : ℕ) then singVal (S * A) i ^ 2 else 0) = 1 - ε
      rw [Fin.sum_univ_two]
      simp [hsingSA, hsingA, hα_sq]
    linarith

/-- **Lemma 3.6** (`lem:one_side`, sharp repair of `main.tex:504–510`):
If `S` is an `(ε, c, k)`-column PCP of `A ∈ ℝ^{n × d}` with `0 ≤ c` and `k ≤ d`, then
`(1 - ε) ‖A - A_k‖_F^2 ≤ ‖S A - [S A]_k‖_F^2 + c ≤ (1 + ε) ‖A - A_k‖_F^2`. -/
theorem lem_one_side {n d s k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {S : Matrix (Fin s) (Fin n) ℝ} {ε c : ℝ} (hc : 0 ≤ c) (hkd : k ≤ d)
    (hpcp : IsColumnPCP A ε c k S) :
    (1 - ε) * rankKResidualSq A k ≤ rankKResidualSq (S * A) k + c ∧
    rankKResidualSq (S * A) k + c ≤ (1 + ε) * rankKResidualSq A k := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨P_opt, hP_opt, hP_opt_eq⟩ := exists_orthProjRank_residual_eq A hkd
  obtain ⟨P_sk, hP_sk, hP_sk_eq⟩ := exists_orthProjRank_residual_eq (S * A) hkd
  constructor
  · by_cases hε1 : ε ≤ 1
    · calc (1 - ε) * rankKResidualSq A k
          ≤ (1 - ε) * ‖A * (1 - P_sk)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (rankKResidualSq_le_frobenius_mul_one_sub A (le_of_eq hP_sk.2.2)) (by linarith)
        _ ≤ ‖S * A * (1 - P_sk)‖ ^ 2 + c := (hpcp P_sk hP_sk).1
        _ = rankKResidualSq (S * A) k + c := by rw [hP_sk_eq]
    · have hneg : (1 - ε) * rankKResidualSq A k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (rankKResidualSq_nonneg A k)
      linarith [rankKResidualSq_nonneg (S * A) k]
  · calc rankKResidualSq (S * A) k + c
        ≤ ‖S * A * (1 - P_opt)‖ ^ 2 + c :=
          add_le_add (rankKResidualSq_le_frobenius_mul_one_sub (S * A) (le_of_eq hP_opt.2.2)) le_rfl
      _ ≤ (1 + ε) * ‖A * (1 - P_opt)‖ ^ 2 := (hpcp P_opt hP_opt).2
      _ = (1 + ε) * rankKResidualSq A k := by rw [hP_opt_eq]

/-- Rescaled one-sided guarantee from Lemma 3.6: scaling an `(ε / 3, 0, k)`-column PCP by
`(1 - ε / 3)^{-1/2}` yields the exact unscaled lower bound of `eqn:SAT-approx` for `0 < ε ≤ 1`. -/
theorem lem_one_side_rescaled {n d s k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {S : Matrix (Fin s) (Fin n) ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hkd : k ≤ d)
    (hpcp : IsColumnPCP A (ε / 3) 0 k S) :
    let S' : Matrix (Fin s) (Fin n) ℝ := (Real.sqrt (1 - ε / 3))⁻¹ • S
    rankKResidualSq A k ≤ rankKResidualSq (S' * A) k ∧
    rankKResidualSq (S' * A) k ≤ (1 + ε) * rankKResidualSq A k := by
  intro S'
  have h1pos : 0 < 1 - ε / 3 := by linarith
  have hsq : ((Real.sqrt (1 - ε / 3))⁻¹) ^ 2 = (1 - ε / 3)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h1pos.le]
  have hscale : rankKResidualSq (S' * A) k = (1 - ε / 3)⁻¹ * rankKResidualSq (S * A) k := by
    have hmul : S' * A = (Real.sqrt (1 - ε / 3))⁻¹ • (S * A) := by
      simp [S', Matrix.smul_mul]
    rw [rankKResidualSq_eq_sum, rankKResidualSq_eq_sum]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [singVal_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, hsq]
    · simp
  obtain ⟨hlo, hhi⟩ := lem_one_side le_rfl hkd hpcp
  simp only [add_zero] at hlo hhi
  rw [hscale]
  constructor
  · rw [le_inv_mul_iff₀ h1pos]
    linarith
  · rw [inv_mul_le_iff₀ h1pos]
    have hnn := rankKResidualSq_nonneg A k
    have hfac : 1 + ε / 3 ≤ (1 - ε / 3) * (1 + ε) := by nlinarith
    calc rankKResidualSq (S * A) k
        ≤ (1 + ε / 3) * rankKResidualSq A k := hhi
      _ ≤ (1 - ε / 3) * (1 + ε) * rankKResidualSq A k :=
          mul_le_mul_of_nonneg_right hfac hnn
      _ = (1 - ε / 3) * ((1 + ε) * rankKResidualSq A k) := by ring

/-- **PCP composition** (`main.tex:500`): if `S₂` is an `(ε₂, 0, k)`-column PCP of `A` and
`S₁` is an `(ε₁, 0, k)`-column PCP of `S₂ * A`, then `S₁ * S₂` is an
`(ε₁ + ε₂ + ε₁ * ε₂, 0, k)`-column PCP of `A`. -/
theorem pcp_comp {n d s₁ s₂ k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {S₂ : Matrix (Fin s₂) (Fin n) ℝ} {S₁ : Matrix (Fin s₁) (Fin s₂) ℝ}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (h2 : IsColumnPCP A ε₂ 0 k S₂) (h1 : IsColumnPCP (S₂ * A) ε₁ 0 k S₁) :
    IsColumnPCP A (ε₁ + ε₂ + ε₁ * ε₂) 0 k (S₁ * S₂) := by
  open scoped Matrix.Norms.Frobenius in
  intro P hP
  obtain ⟨h2lo, h2hi⟩ := h2 P hP
  obtain ⟨h1lo, h1hi⟩ := h1 P hP
  simp only [add_zero] at h2lo h2hi h1lo h1hi ⊢
  rw [Matrix.mul_assoc S₁ S₂ A]
  have hnn : 0 ≤ ‖A * (1 - P)‖ ^ 2 := sq_nonneg _
  constructor
  · calc (1 - (ε₁ + ε₂ + ε₁ * ε₂)) * ‖A * (1 - P)‖ ^ 2
        ≤ (1 - ε₁) * ((1 - ε₂) * ‖A * (1 - P)‖ ^ 2) := by nlinarith
      _ ≤ (1 - ε₁) * ‖S₂ * A * (1 - P)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h2lo (by linarith)
      _ ≤ ‖S₁ * (S₂ * A) * (1 - P)‖ ^ 2 := h1lo
  · calc ‖S₁ * (S₂ * A) * (1 - P)‖ ^ 2
        ≤ (1 + ε₁) * ‖S₂ * A * (1 - P)‖ ^ 2 := h1hi
      _ ≤ (1 + ε₁) * ((1 + ε₂) * ‖A * (1 - P)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2hi (by linarith)
      _ = (1 + (ε₁ + ε₂ + ε₁ * ε₂)) * ‖A * (1 - P)‖ ^ 2 := by ring

/-! ### Deterministic `[CEM+15]` Theorem 12 PCP criterion -/

/-- Head–tail SVD decomposition of `A ∈ ℝ^{n × d}` at target rank `k` (`1 ≤ k`):
splits `A = A_H + A_T` where `A_H` lies in the column span of an orthonormal `n × h` matrix `U_H`
(`h ≤ 2 k`), `U_Hᵀ A_T = 0`, `‖A_T‖_F^2 ≤ R`, `‖A_T‖_op ≤ √(R / k)`, and the combined matrix
`Z = [U_H | √(k / R) A_T]` (with `0` in the right block if `R = 0`) satisfies `‖Z‖_op ≤ 1` and
`‖Z‖_F^2 ≤ 3 k`. -/
theorem exists_headTail_split {n d k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin d) ℝ) :
    let R := rankKResidualSq A k
    ∃ (h : ℕ) (U_H : Matrix (Fin n) (Fin h) ℝ)
      (A_H A_T : Matrix (Fin n) (Fin d) ℝ)
      (Z : Matrix (Fin n) (Fin (h + d)) ℝ),
      h ≤ 2 * k ∧
      A = A_H + A_T ∧
      U_Hᵀ * U_H = 1 ∧
      U_H * (U_Hᵀ * A_H) = A_H ∧
      U_Hᵀ * A_T = 0 ∧
      A_Hᵀ * A_T = 0 ∧
      (open scoped Matrix.Norms.Frobenius in ‖A_T‖ ^ 2 ≤ R) ∧
      spectralOpNorm A_T ≤ Real.sqrt (R / (k : ℝ)) ∧
      (R = 0 → A_T = 0) ∧
      spectralOpNorm Z ≤ 1 ∧
      (open scoped Matrix.Norms.Frobenius in ‖Z‖ ^ 2 ≤ 3 * (k : ℝ)) ∧
      (∀ i (j : Fin h), Z i ⟨j.val, by omega⟩ = U_H i j) ∧
      (∀ i (j : Fin d), Z i ⟨h + j.val, by omega⟩ =
        if R = 0 then 0 else Real.sqrt ((k : ℝ) / R) * A_T i j) := by
  intro R
  obtain ⟨U, V, hSVD⟩ := exists_svd_factorization A
  let Um : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)
  let Vstar : Matrix.unitaryGroup (Fin d) ℝ := star V
  let Vm : Matrix (Fin d) (Fin d) ℝ := (Vstar : Matrix (Fin d) (Fin d) ℝ)
  have hSVD' : A = Um * rectDiag n d (fun i ↦ singVal A i) * Vm := by
    simpa [Um, Vm, Vstar, Matrix.star_eq_conjTranspose] using hSVD
  have hUtU : Umᵀ * Um = 1 := by
    have h := Unitary.coe_star_mul_self U
    simpa [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hR_nn : 0 ≤ R := rankKResidualSq_nonneg A k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let H : Finset (Fin (min n d)) :=
    Finset.univ.filter fun i ↦ (i : ℕ) < k ∨ (0 < R ∧ R / (k : ℝ) ≤ singVal A i ^ 2)
  have hH_card : H.card ≤ 2 * k := by
    let H₁ : Finset (Fin (min n d)) := Finset.univ.filter fun i ↦ (i : ℕ) < k
    let H₂ : Finset (Fin (min n d)) :=
      Finset.univ.filter fun i ↦ k ≤ (i : ℕ) ∧ 0 < R ∧ R / (k : ℝ) ≤ singVal A i ^ 2
    have hsub : H ⊆ H₁ ∪ H₂ := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases hlt : (i : ℕ) < k
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · rcases hi' with hlt' | ⟨hRpos, hge⟩
        · exact (hlt hlt').elim
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hRpos, hge⟩)
    have hH1_card : H₁.card ≤ k := by
      have hle : H₁.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card_of_injOn (fun i ↦ if hi : (i : ℕ) < k then ⟨i.val, hi⟩ else ⟨0, hk⟩)
          (fun _ _ ↦ Finset.mem_univ _) fun i₁ hi₁ i₂ hi₂ h ↦ by
            have h1 : (i₁ : ℕ) < k := (Finset.mem_filter.mp hi₁).2
            have h2 : (i₂ : ℕ) < k := (Finset.mem_filter.mp hi₂).2
            simp only [h1, h2, ↓reduceDIte] at h
            exact Fin.ext (by simpa using congrArg Fin.val h)
      simpa using hle
    have hH2_card : H₂.card ≤ k := by
      by_cases hne : H₂.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hRpos : 0 < R := (Finset.mem_filter.mp hi₀).2.2.1
        have hsum : (H₂.card : ℝ) * (R / (k : ℝ)) ≤ R := by
          calc (H₂.card : ℝ) * (R / (k : ℝ))
              = ∑ _i ∈ H₂, R / (k : ℝ) := by simp
            _ ≤ ∑ i ∈ H₂, singVal A i ^ 2 :=
                Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.2.2
            _ ≤ ∑ i : Fin (min n d), if k ≤ (i : ℕ) then singVal A i ^ 2 else 0 := by
                calc ∑ i ∈ H₂, singVal A i ^ 2
                    = ∑ i ∈ H₂, if k ≤ (i : ℕ) then singVal A i ^ 2 else 0 :=
                      Finset.sum_congr rfl fun i hi ↦ by
                        simp [(Finset.mem_filter.mp hi).2.1]
                  _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
        have hle_real : (H₂.card : ℝ) ≤ (k : ℝ) := by
          have h1 : (H₂.card : ℝ) * R ≤ (k : ℝ) * R := by
            have := (mul_le_mul_iff_of_pos_right hk_pos).mpr hsum
            have heq : (H₂.card : ℝ) * (R / (k : ℝ)) * (k : ℝ) = (H₂.card : ℝ) * R := by
              rw [mul_assoc, div_mul_cancel₀ _ hk_pos.ne']
            linarith
          exact le_of_mul_le_mul_right h1 hRpos
        exact_mod_cast hle_real
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le k
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let h : ℕ := H.card
  let eH : Fin h ≃ { i : Fin (min n d) // i ∈ H } := H.equivFin.symm
  let U_H : Matrix (Fin n) (Fin h) ℝ :=
    Matrix.of fun r j ↦ Um r ⟨(eH j).1.val, (Nat.lt_min.mp (eH j).1.isLt).1⟩
  let diagH : Matrix (Fin n) (Fin d) ℝ :=
    rectDiag n d fun i ↦ if i ∈ H then singVal A i else 0
  let diagT : Matrix (Fin n) (Fin d) ℝ :=
    rectDiag n d fun i ↦ if i ∉ H then singVal A i else 0
  let A_H : Matrix (Fin n) (Fin d) ℝ := Um * diagH * Vm
  let A_T : Matrix (Fin n) (Fin d) ℝ := Um * diagT * Vm
  let W_T : Matrix (Fin n) (Fin d) ℝ :=
    if R = 0 then 0 else Real.sqrt ((k : ℝ) / R) • A_T
  let Z : Matrix (Fin n) (Fin (h + d)) ℝ :=
    Matrix.of fun i j ↦
      if hj : (j : ℕ) < h then U_H i ⟨j.val, hj⟩ else W_T i ⟨j.val - h, by omega⟩
  have hA_split : A = A_H + A_T := by
    have hdiag : rectDiag n d (fun i ↦ singVal A i) = diagH + diagT := by
      ext i j
      simp only [diagH, diagT, Matrix.add_apply, rectDiag_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dite_eq_left hij, dite_eq_left hij, dite_eq_left hij]
        by_cases hmem : (⟨i, Nat.lt_min.mpr ⟨i.isLt, hij ▸ j.isLt⟩⟩ : Fin (min n d)) ∈ H
        · simp [hmem]
        · simp [hmem]
      · simp [hij]
    rw [hSVD', hdiag, Matrix.mul_add, Matrix.add_mul]
  have hUH_orth : U_Hᵀ * U_H = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∑ r : Fin n, U_Hᵀ a r * U_H r b =
        (Umᵀ * Um) ⟨(eH a).1.val, (Nat.lt_min.mp (eH a).1.isLt).1⟩
          ⟨(eH b).1.val, (Nat.lt_min.mp (eH b).1.isLt).1⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ rfl
    rw [hcol, hUtU, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (eH a).1.val ≠ (eH b).1.val := fun hv ↦
        hab (eH.injective (Subtype.ext (Fin.ext hv)))
      simp [hab, Fin.ext_iff, hne]
  have hUt_SigmaH : ∀ (r : Fin n) (j : Fin d),
      (Umᵀ * A_H) r j = (diagH * Vm) r j := fun r j ↦ by
    have : Umᵀ * A_H = diagH * Vm := by
      calc Umᵀ * (Um * diagH * Vm) = (Umᵀ * Um) * (diagH * Vm) := by simp only [Matrix.mul_assoc]
        _ = diagH * Vm := by rw [hUtU, Matrix.one_mul]
    rw [this]
  have hUH_AH : U_H * (U_Hᵀ * A_H) = A_H := by
    have hleft : U_Hᵀ * A_H =
        Matrix.of fun a j ↦ (diagH * Vm) ⟨(eH a).1.val, (Nat.lt_min.mp (eH a).1.isLt).1⟩ j := by
      ext a j
      rw [Matrix.mul_apply, Matrix.of_apply, ← hUt_SigmaH]
      rw [Matrix.mul_apply]
      rfl
    ext i j
    rw [hleft, Matrix.mul_apply]
    have hAH_eq : A_H i j = ∑ r : Fin n, Um i r * (diagH * Vm) r j := by
      simp only [A_H, Matrix.mul_assoc, Matrix.mul_apply]
    rw [hAH_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin n ↦ ∃ a : Fin h, (eH a).1.val = (r : ℕ))]
    have hz : ∑ r ∈ Finset.univ.filter
        (fun r : Fin n ↦ ¬ ∃ a : Fin h, (eH a).1.val = (r : ℕ)),
        Um i r * (diagH * Vm) r j = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hnot := (Finset.mem_filter.mp hr).2
      have hrow0 : (diagH * Vm) r j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [diagH, rectDiag_apply]
        split_ifs with hrc hmem
        · exfalso
          let idx : Fin (min n d) := ⟨r, Nat.lt_min.mpr ⟨r.isLt, hrc ▸ c.isLt⟩⟩
          exact hnot ⟨eH.symm ⟨idx, hmem⟩, by simp [idx]⟩
        · simp
        · simp
      rw [hrow0, mul_zero]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun r hr ↦ Classical.choose (Finset.mem_filter.mp hr).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hr₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hr₂).2
        rw [hEq] at h1
        exact Fin.ext (h1.symm.trans h2))
      (fun a _ ↦ ⟨⟨(eH a).1.val, (Nat.lt_min.mp (eH a).1.isLt).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩, by
          have hspec := Classical.choose_spec (⟨a, rfl⟩ : ∃ b : Fin h, (eH b).1.val = (eH a).1.val)
          exact eH.injective (Subtype.ext (Fin.ext hspec))⟩)
      fun r hr ↦ by
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hr).2
        have hr_eq : (⟨(eH (Classical.choose (Finset.mem_filter.mp hr).2)).1.val,
            (Nat.lt_min.mp (eH (Classical.choose (Finset.mem_filter.mp hr).2)).1.isLt).1⟩ :
            Fin n) = r := Fin.ext hspec
        simp only [U_H, Matrix.of_apply, hr_eq]
  have hUH_AT : U_Hᵀ * A_T = 0 := by
    have hUt_AT : Umᵀ * A_T = diagT * Vm := by
      calc Umᵀ * (Um * diagT * Vm) = (Umᵀ * Um) * (diagT * Vm) := by simp only [Matrix.mul_assoc]
        _ = diagT * Vm := by rw [hUtU, Matrix.one_mul]
    ext a j
    have hval : (U_Hᵀ * A_T) a j = (Umᵀ * A_T)
        ⟨(eH a).1.val, (Nat.lt_min.mp (eH a).1.isLt).1⟩ j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
    rw [hval, hUt_AT, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [diagT, rectDiag_apply]
    by_cases hrc : ((⟨(eH a).1.val, (Nat.lt_min.mp (eH a).1.isLt).1⟩ : Fin n) : ℕ) = (c : ℕ)
    · rw [dite_eq_left hrc]
      have hidx : (⟨(eH a).1.val, Nat.lt_min.mpr ⟨(Nat.lt_min.mp (eH a).1.isLt).1,
          hrc ▸ c.isLt⟩⟩ : Fin (min n d)) = (eH a).1 := Fin.ext rfl
      have hmem : (⟨(eH a).1.val, Nat.lt_min.mpr ⟨(Nat.lt_min.mp (eH a).1.isLt).1,
          hrc ▸ c.isLt⟩⟩ : Fin (min n d)) ∈ H := hidx.symm ▸ (eH a).2
      simp [hmem]
    · rw [dite_eq_right hrc, zero_mul]
  have hAH_AT : A_Hᵀ * A_T = 0 := by
    calc A_Hᵀ * A_T = (U_H * (U_Hᵀ * A_H))ᵀ * A_T := by rw [hUH_AH]
      _ = (U_Hᵀ * A_H)ᵀ * (U_Hᵀ * A_T) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hUH_AT, Matrix.mul_zero]
  have hAT_frob : open scoped Matrix.Norms.Frobenius in ‖A_T‖ ^ 2 ≤ R := by
    open scoped Matrix.Norms.Frobenius in
    rw [show A_T = Um * diagT * Vm from rfl, frobenius_norm_sq_mul_unitary_left_right _ U Vstar,
      frobenius_norm_sq_eq_sum_sq]
    have hentry : ∀ (i : Fin n) (j : Fin d), (diagT i j) ^ 2 =
        if h : (i : ℕ) = (j : ℕ) then
          (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ : Fin (min n d)) ∉ H then
            singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ ^ 2 else 0)
        else 0 := fun i j ↦ by
      simp only [diagT, rectDiag_apply]
      split_ifs <;> simp
    simp_rw [hentry]
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin d,
        if h : (i : ℕ) = (j : ℕ) then
          (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ : Fin (min n d)) ∉ H then
            singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ ^ 2 else 0)
        else 0) =
        ∑ l : Fin (min n d), if l ∉ H then singVal A l ^ 2 else 0 := by
      calc _ = ∑ i : Fin n, if hi : (i : ℕ) < d then
              (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∉ H then
                singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 else 0)
            else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : (i : ℕ) < d
            · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
              · simp
              · intro j _ hne
                have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
                simp [hval]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · rw [dite_eq_right hi]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hval : (i : ℕ) ≠ (j : ℕ) := by omega
              simp [hval]
        _ = ∑ l : Fin (min n d), if l ∉ H then singVal A l ^ 2 else 0 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < d)]
            have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < d),
                (if hi : (i : ℕ) < d then
                  (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∉ H then
                    singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 else 0)
                else 0) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
            rw [hz, add_zero]
            refine Finset.sum_bij (fun i hi ↦ ⟨i.val, Nat.lt_min.mpr ⟨i.isLt,
                (Finset.mem_filter.mp hi).2⟩⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
              (fun l _ ↦ ⟨⟨l.val, (Nat.lt_min.mp l.isLt).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp l.isLt).2⟩, Fin.ext rfl⟩)
              fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hl : l ∉ H
    · have hge : k ≤ (l : ℕ) := by
        by_contra hlt
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩)
      simp [hl, hge]
    · simp only [hl, ↓reduceIte]
      split_ifs <;> positivity
  have hAT_zero : R = 0 → A_T = 0 := by
    intro hR0
    open scoped Matrix.Norms.Frobenius in
    have hle : ‖A_T‖ ^ 2 ≤ 0 := hR0 ▸ hAT_frob
    have h0 : ‖A_T‖ = 0 := by nlinarith [norm_nonneg A_T]
    exact norm_eq_zero.mp h0
  have hAT_op : spectralOpNorm A_T ≤ Real.sqrt (R / (k : ℝ)) := by
    rw [show A_T = Um * diagT * Vm from rfl, spectralOpNorm_unitary_mul_mul_unitary _ U Vstar,
      spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖Matrix.toEuclideanLin diagT x‖ ^ 2 ≤ (Real.sqrt (R / (k : ℝ)) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hR_nn hk_pos.le),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      calc ∑ i : Fin n, ‖(Matrix.toEuclideanLin diagT x) i‖ ^ 2
          = ∑ i : Fin n, if hi : (i : ℕ) < d then
              (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∉ H then
                singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 * (x ⟨i, hi⟩) ^ 2 else 0)
            else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec, dotProduct, diagT, rectDiag_apply]
            by_cases hi : (i : ℕ) < d
            · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
              · have hrefl : (i : ℕ) = ((⟨i, hi⟩ : Fin d) : ℕ) := rfl
                rw [dite_eq_left hrefl]
                by_cases hmem : (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∈ H
                · simp [hmem]
                · simp [hmem, mul_pow]
              · intro j _ hne
                have hval : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hne (Fin.ext h'.symm)
                simp [hval]
              · intro h'; exact (h' (Finset.mem_univ _)).elim
            · rw [dite_eq_right hi]
              have hz : ∑ j : Fin d, (if h' : (i : ℕ) = (j : ℕ) then
                  (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, h' ▸ j.isLt⟩⟩ : Fin (min n d)) ∉ H then
                    singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, h' ▸ j.isLt⟩⟩ else 0) else 0) * x j = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hval : (i : ℕ) ≠ (j : ℕ) := by omega
                  simp [hval]
              rw [hz, zero_pow two_ne_zero]
        _ ≤ ∑ j : Fin d, R / (k : ℝ) * ‖x j‖ ^ 2 := by
            have hstep : (∑ i : Fin n, if hi : (i : ℕ) < d then
                (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∉ H then
                  singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 * (x ⟨i, hi⟩) ^ 2 else 0)
                else 0) =
                ∑ j : Fin d, if hj : (j : ℕ) < n then
                  (if (⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ : Fin (min n d)) ∉ H then
                    singVal A ⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ ^ 2 * (x j) ^ 2 else 0)
                  else 0 := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < d)]
              have hz1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < d),
                  (if hi : (i : ℕ) < d then
                    (if (⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ : Fin (min n d)) ∉ H then
                      singVal A ⟨i, Nat.lt_min.mpr ⟨i.isLt, hi⟩⟩ ^ 2 * (x ⟨i, hi⟩) ^ 2 else 0)
                  else 0) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              rw [hz1, add_zero]
              symm
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ (j : ℕ) < n)]
              have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < n),
                  (if hj : (j : ℕ) < n then
                    (if (⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ : Fin (min n d)) ∉ H then
                      singVal A ⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ ^ 2 * (x j) ^ 2 else 0)
                  else 0) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
              rw [hz2, add_zero]
              refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
                (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
                fun j hj ↦ by
                  have hjlt : (j : ℕ) < n := (Finset.mem_filter.mp hj).2
                  simp [hjlt, j.isLt]
            rw [hstep]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : (j : ℕ) < n
            · rw [dite_eq_left hj]
              by_cases hmem : (⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ : Fin (min n d)) ∈ H
              · simp only [hmem, not_true_eq_false, ↓reduceIte]; positivity
              · simp only [hmem, not_false_eq_true, ↓reduceIte]
                have hle_sv : singVal A ⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ ^ 2 ≤ R / (k : ℝ) := by
                  by_cases hR0 : R = 0
                  · have hk_le : k ≤ (j : ℕ) := by
                      by_contra hlt
                      exact hmem (Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, Or.inl (by dsimp only; omega)⟩)
                    have hterm_le : singVal A ⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ ^ 2 ≤ R := by
                      have hle := Finset.single_le_sum
                        (f := fun l : Fin (min n d) ↦ if k ≤ (l : ℕ) then singVal A l ^ 2 else 0)
                        (fun _ _ ↦ by split_ifs <;> positivity)
                        (Finset.mem_univ (⟨j, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩ : Fin (min n d)))
                      simpa [R, rankKResidualSq_eq_sum, hk_le] using hle
                    rw [hR0, zero_div]
                    linarith
                  · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
                    by_contra hgt
                    push Not at hgt
                    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hRpos, hgt.le⟩⟩)
                simpa [Real.norm_eq_abs, sq_abs] using
                  mul_le_mul_of_nonneg_right hle_sv (sq_nonneg (x j))
            · rw [dite_eq_right hj]; positivity
    change ‖Matrix.toEuclideanLin diagT x‖ ≤ Real.sqrt (R / (k : ℝ)) * ‖x‖
    have hrhs_nn : 0 ≤ Real.sqrt (R / (k : ℝ)) * ‖x‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin diagT x)]
  have hWT_op : spectralOpNorm W_T ≤ 1 := by
    by_cases hR0 : R = 0
    · simp [W_T, hR0]
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      simp only [W_T, hR0, ↓reduceIte, spectralOpNorm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt ((k : ℝ) / R) * spectralOpNorm A_T
          ≤ Real.sqrt ((k : ℝ) / R) * Real.sqrt (R / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hAT_op (Real.sqrt_nonneg _)
        _ = Real.sqrt (((k : ℝ) / R) * (R / (k : ℝ))) :=
            (Real.sqrt_mul (div_nonneg hk_pos.le hR_nn) _).symm
        _ = Real.sqrt 1 := by
            congr 1; field_simp [hk_pos.ne', hRpos.ne']
        _ = 1 := Real.sqrt_one
  have hUH_WT : U_Hᵀ * W_T = 0 := by
    by_cases hR0 : R = 0
    · simp [W_T, hR0]
    · simp [W_T, hR0, Matrix.mul_smul, hUH_AT]
  have hZ_op : spectralOpNorm Z ≤ 1 := by
    rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    let x₁ : EuclideanSpace ℝ (Fin h) := WithLp.toLp 2 fun a ↦ x ⟨a.val, by omega⟩
    let x₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ x ⟨h + j.val, by omega⟩
    have hx_split : Matrix.toEuclideanLin Z x =
        Matrix.toEuclideanLin U_H x₁ + Matrix.toEuclideanLin W_T x₂ := by
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.add_apply, Z, Matrix.of_apply, x₁, x₂]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (h + d) ↦ (j : ℕ) < h)]
      congr 1
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
          (fun a _ ↦ ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
            Fin.ext rfl⟩)
          fun j hj ↦ by
            have hlt : (j : ℕ) < h := (Finset.mem_filter.mp hj).2
            simp [hlt]
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val - h, by
            have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h' ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.val - h = j₂.val - h := by simpa using congrArg Fin.val h'
            exact Fin.ext (by omega))
          (fun b _ ↦ ⟨⟨h + b.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          fun j hj ↦ by
            have hge : ¬ (j : ℕ) < h := (Finset.mem_filter.mp hj).2
            have heq : (⟨h + (j.val - h), by omega⟩ : Fin (h + d)) = j :=
              Fin.ext (by dsimp only; omega)
            simp [hge, heq]
    have hx_norm : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x₁, x₂]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (h + d) ↦ (j : ℕ) < h)]
      congr 1
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
          (fun a _ ↦ ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
            Fin.ext rfl⟩)
          fun j hj ↦ rfl
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val - h, by
            have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h' ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.val - h = j₂.val - h := by simpa using congrArg Fin.val h'
            exact Fin.ext (by omega))
          (fun b _ ↦ ⟨⟨h + b.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          fun j hj ↦ by
            have hge : ¬ (j : ℕ) < h := (Finset.mem_filter.mp hj).2
            have heq : (⟨h + (j.val - h), by omega⟩ : Fin (h + d)) = j :=
              Fin.ext (by dsimp only; omega)
            simp [heq]
    have horth : ⟪Matrix.toEuclideanLin U_H x₁, Matrix.toEuclideanLin W_T x₂⟫ = 0 := by
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint U_H
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
      rw [← LinearMap.adjoint_inner_right, ← hadj]
      have hcomp : Matrix.toEuclideanLin U_Hᵀ (Matrix.toEuclideanLin W_T x₂) =
          Matrix.toEuclideanLin (U_Hᵀ * W_T) x₂ := by
        ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hcomp, hUH_WT, map_zero, LinearMap.zero_apply, inner_zero_right]
    have hUHx1 : ‖Matrix.toEuclideanLin U_H x₁‖ ^ 2 = ‖x₁‖ ^ 2 := by
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin U_H (1 : Matrix (Fin n) (Fin n) ℝ) x₁
      have hone : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)
          (Matrix.toEuclideanLin U_H x₁) = Matrix.toEuclideanLin U_H x₁ := by
        ext i; simp [Matrix.toEuclideanLin]
      have honeh : Matrix.toEuclideanLin (1 : Matrix (Fin h) (Fin h) ℝ) x₁ = x₁ := by
        ext a; simp [Matrix.toEuclideanLin]
      simp only [hone, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hUH_orth,
        honeh] at h1
      rw [← real_inner_self_eq_norm_sq, h1, real_inner_self_eq_norm_sq]
    have hWTx2 : ‖Matrix.toEuclideanLin W_T x₂‖ ^ 2 ≤ ‖x₂‖ ^ 2 := by
      have h1 := norm_toEuclideanLin_le_spectralOpNorm_mul W_T x₂
      have h2 : ‖Matrix.toEuclideanLin W_T x₂‖ ≤ ‖x₂‖ :=
        h1.trans ((mul_le_mul_of_nonneg_right hWT_op (norm_nonneg x₂)).trans (by rw [one_mul]))
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hsq : ‖Matrix.toEuclideanLin Z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hx_split, norm_add_sq_real, horth, mul_zero, add_zero, hUHx1, hx_norm]
      linarith
    change ‖Matrix.toEuclideanLin Z x‖ ≤ ‖x‖
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Z x), norm_nonneg x]
  have hZ_frob : open scoped Matrix.Norms.Frobenius in ‖Z‖ ^ 2 ≤ 3 * (k : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    have hZ_split : ‖Z‖ ^ 2 = ‖U_H‖ ^ 2 + ‖W_T‖ ^ 2 := by
      simp only [frobenius_norm_sq_eq_sum_sq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (h + d) ↦ (j : ℕ) < h)]
      congr 1
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h' ↦ Fin.ext (by simpa using congrArg Fin.val h'))
          (fun a _ ↦ ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
            Fin.ext rfl⟩)
          fun j hj ↦ by simp [Z, (Finset.mem_filter.mp hj).2]
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val - h, by
            have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h' ↦ by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.val - h = j₂.val - h := by simpa using congrArg Fin.val h'
            exact Fin.ext (by omega))
          (fun b _ ↦ ⟨⟨h + b.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          fun j hj ↦ by simp [Z, (Finset.mem_filter.mp hj).2]
    have hUH_frob : ‖U_H‖ ^ 2 = (h : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, hUH_orth, Matrix.trace_one, Fintype.card_fin]
    have hWT_frob : ‖W_T‖ ^ 2 ≤ (k : ℝ) := by
      by_cases hR0 : R = 0
      · simp [W_T, hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
        simp only [W_T, hR0, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (div_nonneg hk_pos.le hR_nn)]
        calc ((k : ℝ) / R) * ‖A_T‖ ^ 2 ≤ ((k : ℝ) / R) * R :=
              mul_le_mul_of_nonneg_left hAT_frob (div_nonneg hk_pos.le hR_nn)
          _ = (k : ℝ) := div_mul_cancel₀ _ hRpos.ne'
    have hh_le : (h : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hH_card
    linarith
  refine ⟨h, U_H, A_H, A_T, Z, hH_card, hA_split, hUH_orth, hUH_AH, hUH_AT, hAH_AT,
    hAT_frob, hAT_op, hAT_zero, hZ_op, hZ_frob, ?_, ?_⟩
  · intro i j
    simp [Z, j.isLt]
  · intro i j
    have hge : ¬ (h + j.val) < h := by omega
    have hsub : h + j.val - h = j.val := by omega
    simp only [Z, Matrix.of_apply, hge, ↓reduceDIte, hsub]
    by_cases hR0 : R = 0
    · simp [W_T, hR0]
    · simp [W_T, hR0]

open scoped Matrix.Norms.Frobenius in
/-- **Deterministic `[CEM+15]` Theorem 12 PCP criterion**:
Given a head–tail split `A = A_H + A_T` with orthonormal `U_H` (`U_Hᵀ U_H = 1`,
`U_H (U_Hᵀ A_H) = A_H`, `U_Hᵀ A_T = 0`, `A_Hᵀ A_T = 0`), if `E = Sᵀ S - 1` satisfies the four
head/cross/tail bounds against `R = ‖A - A_k‖_F^2`, then `S` is an `(ε, 0, k)`-column PCP of `A`. -/
theorem isColumnPCP_of_headTail_bounds {n d s h k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {A A_H A_T : Matrix (Fin n) (Fin d) ℝ} {U_H : Matrix (Fin n) (Fin h) ℝ}
    {S : Matrix (Fin s) (Fin n) ℝ}
    (hA : A = A_H + A_T) (hUH_orth : U_Hᵀ * U_H = 1) (hUH_AH : U_H * (U_Hᵀ * A_H) = A_H)
    (hAH_AT : A_Hᵀ * A_T = 0)
    (h1 : spectralOpNorm (U_Hᵀ * (Sᵀ * S - 1) * U_H) ≤ ε / 4)
    (h2 : ‖U_Hᵀ * (Sᵀ * S - 1) * A_T‖ ≤ (ε / 8) * Real.sqrt (rankKResidualSq A k))
    (h3 : |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| ≤ (ε / 4) * rankKResidualSq A k)
    (h4 : spectralOpNorm (A_Tᵀ * (Sᵀ * S - 1) * A_T) ≤
      (ε / (4 * (k : ℝ))) * rankKResidualSq A k) :
    IsColumnPCP A ε 0 k S := by
  intro P hP
  let R := rankKResidualSq A k
  let Q := (1 : Matrix (Fin d) (Fin d) ℝ) - P
  let E := Sᵀ * S - (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQ_orth := isOrthProj_one_sub hP.1 hP.2.1
  have hQT : Qᵀ = Q := hQ_orth.1
  have hQ2 : Q * Q = Q := hQ_orth.2
  have hQ_op : spectralOpNorm Q ≤ 1 := isOrthProj_spectralOpNorm_le_one hQT hQ2
  have hP_op : spectralOpNorm P ≤ 1 := isOrthProj_spectralOpNorm_le_one hP.1 hP.2.1
  have hET : Eᵀ = E := by
    simp [E, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one]
  have hR_le : R ≤ ‖A * Q‖ ^ 2 := rankKResidualSq_le_frobenius_mul_one_sub A (le_of_eq hP.2.2)
  have hR_nn : 0 ≤ R := rankKResidualSq_nonneg A k
  -- Orthogonal decomposition `‖A Q‖_F^2 = ‖A_H Q‖_F^2 + ‖A_T Q‖_F^2`.
  have hAQ_split : ‖A * Q‖ ^ 2 = ‖A_H * Q‖ ^ 2 + ‖A_T * Q‖ ^ 2 := by
    rw [hA, Matrix.add_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
    have hAT_AH : A_Tᵀ * A_H = 0 := by
      have := congrArg Matrix.transpose hAH_AT
      simpa [Matrix.transpose_mul] using this
    have hexp : (A_H * Q + A_T * Q)ᵀ * (A_H * Q + A_T * Q) =
        (A_H * Q)ᵀ * (A_H * Q) + (A_T * Q)ᵀ * (A_T * Q) := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add]
      have h01 : Qᵀ * A_Hᵀ * (A_T * Q) = 0 := by
        calc Qᵀ * A_Hᵀ * (A_T * Q) = Qᵀ * (A_Hᵀ * A_T) * Q := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hAH_AT, Matrix.mul_zero, Matrix.zero_mul]
      have h02 : Qᵀ * A_Tᵀ * (A_H * Q) = 0 := by
        calc Qᵀ * A_Tᵀ * (A_H * Q) = Qᵀ * (A_Tᵀ * A_H) * Q := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hAT_AH, Matrix.mul_zero, Matrix.zero_mul]
      rw [h01, h02, add_zero, zero_add]
    rw [hexp, Matrix.trace_add]
  have hAHQ_le : ‖A_H * Q‖ ≤ ‖A * Q‖ := by
    nlinarith [sq_nonneg ‖A_T * Q‖, norm_nonneg (A_H * Q), norm_nonneg (A * Q)]
  -- Express `‖S A Q‖_F^2 - ‖A Q‖_F^2 = trace((A Q)ᵀ E (A Q))`.
  have hdiff_eq : ‖S * A * Q‖ ^ 2 - ‖A * Q‖ ^ 2 =
      ((A_H * Q)ᵀ * E * (A_H * Q)).trace +
      2 * ((A_H * Q)ᵀ * E * (A_T * Q)).trace +
      ((A_T * Q)ᵀ * E * (A_T * Q)).trace := by
    have htr_diff : ‖S * A * Q‖ ^ 2 - ‖A * Q‖ ^ 2 = ((A * Q)ᵀ * E * (A * Q)).trace := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
        ← Matrix.trace_sub]
      congr 1
      simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
        Matrix.mul_assoc]
    rw [htr_diff, hA, Matrix.add_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hsym : ((A_T * Q)ᵀ * E * (A_H * Q)).trace = ((A_H * Q)ᵀ * E * (A_T * Q)).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hET, Matrix.mul_assoc]
    linarith
  -- Term 1: `|trace((A_H Q)ᵀ E (A_H Q))| ≤ (ε / 4) ‖A Q‖_F^2`.
  have hT1 : |((A_H * Q)ᵀ * E * (A_H * Q)).trace| ≤ (ε / 4) * ‖A * Q‖ ^ 2 := by
    let B_H := U_Hᵀ * A_H * Q
    have hBH_eq : U_H * B_H = A_H * Q := by
      calc U_H * (U_Hᵀ * A_H * Q) = (U_H * (U_Hᵀ * A_H)) * Q := by simp only [Matrix.mul_assoc]
        _ = A_H * Q := by rw [hUH_AH]
    have hBH_frob : ‖B_H‖ ^ 2 = ‖A_H * Q‖ ^ 2 := by
      rw [← hBH_eq, frobenius_norm_sq_eq_trace_transpose_mul,
        frobenius_norm_sq_eq_trace_transpose_mul]
      congr 1
      symm
      calc (U_H * B_H)ᵀ * (U_H * B_H) = B_Hᵀ * (U_Hᵀ * U_H) * B_H := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = B_Hᵀ * B_H := by rw [hUH_orth, Matrix.mul_one]
    have hquad_eq : (A_H * Q)ᵀ * E * (A_H * Q) = B_Hᵀ * (U_Hᵀ * E * U_H) * B_H := by
      rw [← hBH_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hquad_eq]
    calc |(B_Hᵀ * (U_Hᵀ * E * U_H) * B_H).trace|
        ≤ spectralOpNorm (U_Hᵀ * E * U_H) * ‖B_H‖ ^ 2 :=
          abs_trace_quad_le_spectralOpNorm_mul_frobSq _ _
      _ ≤ (ε / 4) * ‖A_H * Q‖ ^ 2 := by
          rw [hBH_frob]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ (ε / 4) * ‖A * Q‖ ^ 2 := by
          have : ‖A_H * Q‖ ^ 2 ≤ ‖A * Q‖ ^ 2 := by linarith [sq_nonneg ‖A_T * Q‖]
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Term 2: `2 * |trace((A_H Q)ᵀ E (A_T Q))| ≤ (ε / 4) ‖A Q‖_F^2`.
  have hT2 : 2 * |((A_H * Q)ᵀ * E * (A_T * Q)).trace| ≤ (ε / 4) * ‖A * Q‖ ^ 2 := by
    let B_H := U_Hᵀ * A_H * Q
    have hBH_eq : U_H * B_H = A_H * Q := by
      calc U_H * (U_Hᵀ * A_H * Q) = (U_H * (U_Hᵀ * A_H)) * Q := by simp only [Matrix.mul_assoc]
        _ = A_H * Q := by rw [hUH_AH]
    have hBH_norm : ‖B_H‖ = ‖A_H * Q‖ := by
      have hsq : ‖B_H‖ ^ 2 = ‖A_H * Q‖ ^ 2 := by
        rw [← hBH_eq, frobenius_norm_sq_eq_trace_transpose_mul,
          frobenius_norm_sq_eq_trace_transpose_mul]
        congr 1
        symm
        calc (U_H * B_H)ᵀ * (U_H * B_H) = B_Hᵀ * (U_Hᵀ * U_H) * B_H := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = B_Hᵀ * B_H := by rw [hUH_orth, Matrix.mul_one]
      nlinarith [norm_nonneg B_H, norm_nonneg (A_H * Q)]
    have htr_eq : ((A_H * Q)ᵀ * E * (A_T * Q)).trace =
        (B_Hᵀ * ((U_Hᵀ * E * A_T) * Q)).trace := by
      rw [← hBH_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [htr_eq]
    have hcs : |(B_Hᵀ * ((U_Hᵀ * E * A_T) * Q)).trace| ≤ ‖B_H‖ * ‖(U_Hᵀ * E * A_T) * Q‖ :=
      abs_trace_transpose_mul_le_frobenius _ _
    have hQmul : ‖(U_Hᵀ * E * A_T) * Q‖ ≤ ‖U_Hᵀ * E * A_T‖ :=
      (frobenius_norm_mul_le_mul_spectralOpNorm _ Q).trans
        (by nlinarith [norm_nonneg (U_Hᵀ * E * A_T)])
    have hsqrtR_le : Real.sqrt R ≤ ‖A * Q‖ := by
      have hsq : Real.sqrt R ^ 2 ≤ ‖A * Q‖ ^ 2 := by rw [Real.sq_sqrt hR_nn]; exact hR_le
      nlinarith [Real.sqrt_nonneg R, norm_nonneg (A * Q)]
    calc 2 * |(B_Hᵀ * ((U_Hᵀ * E * A_T) * Q)).trace|
        ≤ 2 * (‖B_H‖ * ‖(U_Hᵀ * E * A_T) * Q‖) := by linarith
      _ ≤ 2 * (‖A * Q‖ * ((ε / 8) * Real.sqrt R)) := by
          have hBH_le : ‖B_H‖ ≤ ‖A * Q‖ := hBH_norm ▸ hAHQ_le
          have hprod : ‖B_H‖ * ‖(U_Hᵀ * E * A_T) * Q‖ ≤
              ‖A * Q‖ * ((ε / 8) * Real.sqrt R) :=
            mul_le_mul hBH_le (hQmul.trans h2) (norm_nonneg _) (norm_nonneg _)
          linarith
      _ = (ε / 4) * (‖A * Q‖ * Real.sqrt R) := by ring
      _ ≤ (ε / 4) * (‖A * Q‖ * ‖A * Q‖) := by
          gcongr
      _ = (ε / 4) * ‖A * Q‖ ^ 2 := by ring
  -- Term 3: `|trace((A_T Q)ᵀ E (A_T Q))| ≤ (ε / 2) ‖A Q‖_F^2`.
  have hT3 : |((A_T * Q)ᵀ * E * (A_T * Q)).trace| ≤ (ε / 2) * ‖A * Q‖ ^ 2 := by
    have hsplit : ((A_T * Q)ᵀ * E * (A_T * Q)).trace =
        (‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2) - (Pᵀ * (A_Tᵀ * E * A_T)).trace := by
      have hQ_cyc : ((A_T * Q)ᵀ * E * (A_T * Q)).trace =
          ((A_Tᵀ * E * A_T) * Q).trace := by
        calc ((A_T * Q)ᵀ * E * (A_T * Q)).trace
            = (Qᵀ * (A_Tᵀ * E * A_T * Q)).trace := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = ((A_Tᵀ * E * A_T * Q) * Qᵀ).trace := Matrix.trace_mul_comm _ _
          _ = ((A_Tᵀ * E * A_T) * Q).trace := by
                rw [hQT, Matrix.mul_assoc, hQ2]
      have hfull : (A_Tᵀ * E * A_T).trace = ‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
          ← Matrix.trace_sub]
        congr 1
        simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
          Matrix.mul_assoc]
      rw [hQ_cyc, show Q = 1 - P from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        hfull, Matrix.trace_mul_comm (A_Tᵀ * E * A_T) P, hP.1]
    have hP_term : |(Pᵀ * (A_Tᵀ * E * A_T)).trace| ≤ (ε / 4) * R := by
      have hvn := vonNeumann_abs_re_trace_le P (A_Tᵀ * E * A_T)
      simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] at hvn
      have hsum_le : ∑ i : Fin (min d d), singVal P i * singVal (A_Tᵀ * E * A_T) i ≤
          (k : ℝ) * spectralOpNorm (A_Tᵀ * E * A_T) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (min d d) ↦ (i : ℕ) < k)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin (min d d) ↦ ¬ (i : ℕ) < k),
            singVal P i * singVal (A_Tᵀ * E * A_T) i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hge : P.rank ≤ (i : ℕ) := by
            have := (Finset.mem_filter.mp hi).2; rw [hP.2.2]; omega
          rw [(singVal_eq_zero_iff_rank_le P i).mpr hge, zero_mul]
        rw [hz, add_zero]
        have hcard : (Finset.univ.filter (fun i : Fin (min d d) ↦ (i : ℕ) < k)).card ≤ k := by
          have hle : (Finset.univ.filter (fun i : Fin (min d d) ↦ (i : ℕ) < k)).card ≤
              (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn
              (fun i ↦ if hi : (i : ℕ) < k then ⟨i.val, hi⟩ else ⟨0, hk⟩)
              (fun _ _ ↦ Finset.mem_univ _) fun i₁ hi₁ i₂ hi₂ h' ↦ by
                have h1 : (i₁ : ℕ) < k := (Finset.mem_filter.mp hi₁).2
                have h2 : (i₂ : ℕ) < k := (Finset.mem_filter.mp hi₂).2
                simp only [h1, h2, ↓reduceDIte] at h'
                exact Fin.ext (by simpa using congrArg Fin.val h')
          simpa using hle
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin (min d d) ↦ (i : ℕ) < k),
              singVal P i * singVal (A_Tᵀ * E * A_T) i
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (min d d) ↦ (i : ℕ) < k),
                spectralOpNorm (A_Tᵀ * E * A_T) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hP1 : singVal P i ≤ 1 := (singVal_le_spectralOpNorm P i).trans hP_op
              have hM : singVal (A_Tᵀ * E * A_T) i ≤ spectralOpNorm (A_Tᵀ * E * A_T) :=
                singVal_le_spectralOpNorm _ i
              calc singVal P i * singVal (A_Tᵀ * E * A_T) i
                  ≤ 1 * spectralOpNorm (A_Tᵀ * E * A_T) :=
                    mul_le_mul hP1 hM (singVal_nonneg _ _) zero_le_one
                _ = spectralOpNorm (A_Tᵀ * E * A_T) := one_mul _
          _ = ((Finset.univ.filter (fun i : Fin (min d d) ↦ (i : ℕ) < k)).card : ℝ) *
                spectralOpNorm (A_Tᵀ * E * A_T) := by simp
          _ ≤ (k : ℝ) * spectralOpNorm (A_Tᵀ * E * A_T) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (spectralOpNorm_nonneg _)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      calc |(Pᵀ * (A_Tᵀ * E * A_T)).trace|
          ≤ (k : ℝ) * spectralOpNorm (A_Tᵀ * E * A_T) := hvn.trans hsum_le
        _ ≤ (k : ℝ) * ((ε / (4 * (k : ℝ))) * R) :=
            mul_le_mul_of_nonneg_left h4 hk_pos.le
        _ = (ε / 4) * R := by field_simp [hk_pos.ne']
    rw [hsplit]
    calc |(‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2) - (Pᵀ * (A_Tᵀ * E * A_T)).trace|
        ≤ |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| + |(Pᵀ * (A_Tᵀ * E * A_T)).trace| := abs_sub _ _
      _ ≤ (ε / 4) * R + (ε / 4) * R := add_le_add h3 hP_term
      _ = (ε / 2) * R := by ring
      _ ≤ (ε / 2) * ‖A * Q‖ ^ 2 := mul_le_mul_of_nonneg_left hR_le (by positivity)
  have htot : |‖S * A * Q‖ ^ 2 - ‖A * Q‖ ^ 2| ≤ ε * ‖A * Q‖ ^ 2 := by
    rw [hdiff_eq]
    calc |((A_H * Q)ᵀ * E * (A_H * Q)).trace +
            2 * ((A_H * Q)ᵀ * E * (A_T * Q)).trace +
            ((A_T * Q)ᵀ * E * (A_T * Q)).trace|
        ≤ |((A_H * Q)ᵀ * E * (A_H * Q)).trace +
            2 * ((A_H * Q)ᵀ * E * (A_T * Q)).trace| +
            |((A_T * Q)ᵀ * E * (A_T * Q)).trace| := abs_add_le _ _
      _ ≤ |((A_H * Q)ᵀ * E * (A_H * Q)).trace| +
            |2 * ((A_H * Q)ᵀ * E * (A_T * Q)).trace| +
            |((A_T * Q)ᵀ * E * (A_T * Q)).trace| := by
            linarith [abs_add_le ((A_H * Q)ᵀ * E * (A_H * Q)).trace
              (2 * ((A_H * Q)ᵀ * E * (A_T * Q)).trace)]
      _ = |((A_H * Q)ᵀ * E * (A_H * Q)).trace| +
            2 * |((A_H * Q)ᵀ * E * (A_T * Q)).trace| +
            |((A_T * Q)ᵀ * E * (A_T * Q)).trace| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (ε / 4) * ‖A * Q‖ ^ 2 + (ε / 4) * ‖A * Q‖ ^ 2 + (ε / 2) * ‖A * Q‖ ^ 2 := by
            linarith
      _ = ε * ‖A * Q‖ ^ 2 := by ring
  have habs := abs_le.mp htot
  simp only [add_zero]
  constructor <;> linarith

/-- Submatrix operator-norm bound: restricting rows and columns along injective embeddings
does not increase the spectral operator norm. -/
theorem spectralOpNorm_submatrix_le {m n m' n' : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (f : Fin m' ↪ Fin m) (g : Fin n' ↪ Fin n) :
    spectralOpNorm (M.submatrix f g) ≤ spectralOpNorm M := by
  rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ (spectralOpNorm_nonneg M) fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (M.submatrix f g) x‖ ≤ spectralOpNorm M * ‖x‖
  let x' : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦ ∑ a : Fin n', if g a = j then x a else 0
  have hx'_apply : ∀ a : Fin n', x' (g a) = x a := fun a ↦ by
    simp only [x']
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [g.injective.ne hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hx'_zero : ∀ j : Fin n, (∀ a : Fin n', g a ≠ j) → x' j = 0 := fun j hj ↦ by
    simp only [x']
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hj a]
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ ∃ a : Fin n', g a = j)]
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ ∃ a : Fin n', g a = j),
          ‖x' j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : ∀ a : Fin n', g a ≠ j := fun a ha ↦ (Finset.mem_filter.mp hj).2 ⟨a, ha⟩
          simp [hx'_zero j hnot]
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun a _ ↦ g a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩)
        (fun _ _ _ _ h ↦ g.injective h)
        (fun j hj ↦ ⟨Classical.choose (Finset.mem_filter.mp hj).2, Finset.mem_univ _,
          Classical.choose_spec (Finset.mem_filter.mp hj).2⟩)
        fun a _ ↦ by rw [hx'_apply]
    nlinarith [norm_nonneg x', norm_nonneg x]
  have hcoord : ∀ i : Fin m',
      (Matrix.toEuclideanLin (M.submatrix f g) x) i = (Matrix.toEuclideanLin M x') (f i) := by
    intro i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ ∃ a : Fin n', g a = j)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ ∃ a : Fin n', g a = j),
        M (f i) j * x' j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : ∀ a : Fin n', g a ≠ j := fun a ha ↦ (Finset.mem_filter.mp hj).2 ⟨a, ha⟩
        simp [hx'_zero j hnot]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun a _ ↦ g a)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩)
      (fun _ _ _ _ h ↦ g.injective h)
      (fun j hj ↦ ⟨Classical.choose (Finset.mem_filter.mp hj).2, Finset.mem_univ _,
        Classical.choose_spec (Finset.mem_filter.mp hj).2⟩)
      fun a _ ↦ by rw [hx'_apply]
  have hle : ‖Matrix.toEuclideanLin (M.submatrix f g) x‖ ≤ ‖Matrix.toEuclideanLin M x'‖ := by
    have hsq : ‖Matrix.toEuclideanLin (M.submatrix f g) x‖ ^ 2 ≤
        ‖Matrix.toEuclideanLin M x'‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, hcoord]
      rw [← Finset.sum_image (f := fun i : Fin m ↦ ‖(Matrix.toEuclideanLin M x') i‖ ^ 2)
        (g := f) (fun _ _ _ _ h ↦ f.injective h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (Matrix.toEuclideanLin M x'),
      norm_nonneg (Matrix.toEuclideanLin (M.submatrix f g) x)]
  calc ‖Matrix.toEuclideanLin (M.submatrix f g) x‖
      ≤ ‖Matrix.toEuclideanLin M x'‖ := hle
    _ ≤ spectralOpNorm M * ‖x'‖ := norm_toEuclideanLin_le_spectralOpNorm_mul M x'
    _ = spectralOpNorm M * ‖x‖ := by rw [hx'_norm]

/-- Submatrix operator-norm bound specialized to the three principal blocks of a 2×2 block
matrix. -/
theorem spectralOpNorm_subblock_le {m₁ m₂ n₁ n₂ : ℕ}
    (M : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ) :
    spectralOpNorm (Matrix.of fun (i : Fin m₁) (j : Fin n₁) ↦
        M ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) ≤ spectralOpNorm M ∧
    spectralOpNorm (Matrix.of fun (i : Fin m₁) (j : Fin n₂) ↦
        M ⟨i.val, by omega⟩ ⟨n₁ + j.val, by omega⟩) ≤ spectralOpNorm M ∧
    spectralOpNorm (Matrix.of fun (i : Fin m₂) (j : Fin n₂) ↦
        M ⟨m₁ + i.val, by omega⟩ ⟨n₁ + j.val, by omega⟩) ≤ spectralOpNorm M := by
  let f₁ : Fin m₁ ↪ Fin (m₁ + m₂) := ⟨fun i ↦ ⟨i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin m₂ ↪ Fin (m₁ + m₂) := ⟨fun i ↦ ⟨m₁ + i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let g₁ : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨fun j ↦ ⟨j.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let g₂ : Fin n₂ ↪ Fin (n₁ + n₂) := ⟨fun j ↦ ⟨n₁ + j.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  exact ⟨spectralOpNorm_submatrix_le M f₁ g₁, spectralOpNorm_submatrix_le M f₁ g₂,
    spectralOpNorm_submatrix_le M f₂ g₂⟩

/-- **Unified stable-rank PCP criterion**: using the combined matrix `Z = [U_H | √(k / R) A_T]`
from `exists_headTail_split` (which has `‖Z‖_op ≤ 1` and `‖Z‖_F^2 ≤ 3 k`), a sketch `S` is an
`(ε, 0, k)`-column PCP of `A` as soon as `‖Zᵀ (Sᵀ S - 1) Z‖_op ≤ ε / 12` and
`|‖S A_T‖_F^2 - ‖A_T‖_F^2| ≤ (ε / 4) R`. -/
theorem isColumnPCP_of_stableRank_and_tailFrob {n d s h k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {A A_H A_T : Matrix (Fin n) (Fin d) ℝ} {U_H : Matrix (Fin n) (Fin h) ℝ}
    {Z : Matrix (Fin n) (Fin (h + d)) ℝ} {S : Matrix (Fin s) (Fin n) ℝ}
    (hh : h ≤ 2 * k) (hA : A = A_H + A_T) (hUH_orth : U_Hᵀ * U_H = 1)
    (hUH_AH : U_H * (U_Hᵀ * A_H) = A_H) (hAH_AT : A_Hᵀ * A_T = 0)
    (hAT_zero : rankKResidualSq A k = 0 → A_T = 0)
    (hZ1 : ∀ i (j : Fin h), Z i ⟨j.val, by omega⟩ = U_H i j)
    (hZ2 : ∀ i (j : Fin d), Z i ⟨h + j.val, by omega⟩ =
      if rankKResidualSq A k = 0 then 0 else Real.sqrt ((k : ℝ) / rankKResidualSq A k) * A_T i j)
    (hZ_bound : spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z) ≤ ε / 12)
    (hTail_frob : open scoped Matrix.Norms.Frobenius in
      |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| ≤ (ε / 4) * rankKResidualSq A k) :
    IsColumnPCP A ε 0 k S := by
  let E := Sᵀ * S - (1 : Matrix (Fin n) (Fin n) ℝ)
  let R := rankKResidualSq A k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hR_nn : 0 ≤ R := rankKResidualSq_nonneg A k
  obtain ⟨hb1, hb2, hb3⟩ := spectralOpNorm_subblock_le (m₁ := h) (m₂ := d) (n₁ := h) (n₂ := d)
    (Zᵀ * E * Z)
  have hM11 : (Matrix.of fun (i : Fin h) (j : Fin h) ↦
      (Zᵀ * E * Z) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = U_Hᵀ * E * U_H := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hZ1]
  have h1 : spectralOpNorm (U_Hᵀ * E * U_H) ≤ ε / 4 := by
    rw [← hM11]; linarith
  have h2 : open scoped Matrix.Norms.Frobenius in
      ‖U_Hᵀ * E * A_T‖ ≤ (ε / 8) * Real.sqrt R := by
    open scoped Matrix.Norms.Frobenius in
    by_cases hR0 : R = 0
    · rw [hAT_zero hR0, Matrix.mul_zero, norm_zero, hR0, Real.sqrt_zero, mul_zero]
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      have hR0' : rankKResidualSq A k ≠ 0 := hR0
      have hM12 : (Matrix.of fun (i : Fin h) (j : Fin d) ↦
          (Zᵀ * E * Z) ⟨i.val, by omega⟩ ⟨h + j.val, by omega⟩) =
          Real.sqrt ((k : ℝ) / R) • (U_Hᵀ * E * A_T) := by
        ext a b
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, hZ1, hZ2, hR0', ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (∑ l : Fin n, U_H l a * E l r) * (Real.sqrt ((k : ℝ) / R) * A_T r b) =
          Real.sqrt ((k : ℝ) / R) * ((∑ l : Fin n, U_H l a * E l r) * A_T r b)
        ring
      have hop_scaled : Real.sqrt ((k : ℝ) / R) * spectralOpNorm (U_Hᵀ * E * A_T) ≤ ε / 12 := by
        have h' : spectralOpNorm (Real.sqrt ((k : ℝ) / R) • (U_Hᵀ * E * A_T)) ≤ ε / 12 := by
          rw [← hM12]; exact hb2.trans hZ_bound
        rwa [spectralOpNorm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h'
      have hfrob := frobenius_norm_le_sqrt_rows_mul_spectralOpNorm (U_Hᵀ * E * A_T)
      have hsqrt_h : Real.sqrt h ≤ Real.sqrt (2 * (k : ℝ)) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hh)
      have hsqrt_2 : Real.sqrt 2 ≤ 3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsqrt_R_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
      have hop_le : spectralOpNorm (U_Hᵀ * E * A_T) ≤
          (ε / 12) * Real.sqrt R / Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_div hk_pos.le] at hop_scaled
        rw [le_div_iff₀ hsqrt_k_pos]
        have := (mul_le_mul_iff_of_pos_right hsqrt_R_pos).mpr hop_scaled
        field_simp [hsqrt_R_pos.ne'] at this
        linarith
      calc ‖U_Hᵀ * E * A_T‖
          ≤ Real.sqrt h * spectralOpNorm (U_Hᵀ * E * A_T) := hfrob
        _ ≤ Real.sqrt (2 * (k : ℝ)) * ((ε / 12) * Real.sqrt R / Real.sqrt (k : ℝ)) :=
            mul_le_mul hsqrt_h hop_le (spectralOpNorm_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * (ε / 12)) * Real.sqrt R := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [hsqrt_k_pos.ne']
        _ ≤ ((3 / 2 : ℝ) * (ε / 12)) * Real.sqrt R := by gcongr
        _ = (ε / 8) * Real.sqrt R := by ring
  have h4 : spectralOpNorm (A_Tᵀ * E * A_T) ≤ (ε / (4 * (k : ℝ))) * R := by
    by_cases hR0 : R = 0
    · rw [hAT_zero hR0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul,
        spectralOpNorm_zero, hR0, mul_zero]
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      have hR0' : rankKResidualSq A k ≠ 0 := hR0
      have hM22 : (Matrix.of fun (i : Fin d) (j : Fin d) ↦
          (Zᵀ * E * Z) ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩) =
          ((k : ℝ) / R) • (A_Tᵀ * E * A_T) := by
        ext a b
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          smul_eq_mul, hZ2, hR0', ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (∑ l : Fin n, Real.sqrt ((k : ℝ) / R) * A_T l a * E l r) *
            (Real.sqrt ((k : ℝ) / R) * A_T r b) =
          (k : ℝ) / R * ((∑ l : Fin n, A_T l a * E l r) * A_T r b)
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsq : Real.sqrt ((k : ℝ) / R) * Real.sqrt ((k : ℝ) / R) = (k : ℝ) / R :=
          Real.mul_self_sqrt (div_nonneg hk_pos.le hR_nn)
        calc Real.sqrt ((k : ℝ) / R) * A_T l a * E l r * (Real.sqrt ((k : ℝ) / R) * A_T r b)
            = (Real.sqrt ((k : ℝ) / R) * Real.sqrt ((k : ℝ) / R)) *
                (A_T l a * E l r * A_T r b) := by ring
          _ = (k : ℝ) / R * (A_T l a * E l r * A_T r b) := by rw [hsq]
          _ = (k : ℝ) / R * (A_T l a * E l r * A_T r b) := rfl
      have hop_scaled : ((k : ℝ) / R) * spectralOpNorm (A_Tᵀ * E * A_T) ≤ ε / 12 := by
        have h' : spectralOpNorm (((k : ℝ) / R) • (A_Tᵀ * E * A_T)) ≤ ε / 12 := by
          rw [← hM22]; exact hb3.trans hZ_bound
        rwa [spectralOpNorm_smul, Real.norm_of_nonneg (div_nonneg hk_pos.le hR_nn)] at h'
      have hle : spectralOpNorm (A_Tᵀ * E * A_T) ≤ (ε / (12 * (k : ℝ))) * R := by
        have := (mul_le_mul_iff_of_pos_right hRpos).mpr hop_scaled
        field_simp [hRpos.ne'] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc spectralOpNorm (A_Tᵀ * E * A_T)
          ≤ (ε / (12 * (k : ℝ))) * R := hle
        _ ≤ (ε / (4 * (k : ℝ))) * R := by
            have h1 : ε / (12 * (k : ℝ)) ≤ ε / (4 * (k : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            exact mul_le_mul_of_nonneg_right h1 hR_nn
  exact isColumnPCP_of_headTail_bounds hk hε hA hUH_orth hUH_AH hAH_AT h1 h2 hTail_frob h4

end Papers.arxiv_2408_08494
