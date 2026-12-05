module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.EquivariantSection
public import Papers.arxiv_2402_06610.Equivariantization
public import Papers.arxiv_2402_06610.GenericCurves
public import Papers.arxiv_2402_06610.MuBasis
public import Papers.arxiv_2402_06610.SylvesterBezout

import Mathlib.Data.Finset.Card

/-!
# Minimal-Degree Matrix Completions, Quillen–Suslin Matrices, and Degree Preservation

Formalization of Section 4 (`thm-mc`, `rem-norm`, `cor-mmc`, `rem-qs`), Section 4.2
(`prop-min-deg-inv`, `thm-min-deg-inv`, `eq-deg-mc`), and Section 5 (`thm-mdeamf`) of Hong and
Kogan (`arXiv:2402.06610v2`), together with the free-basis characterization of the syzygy module
(`rem-mu`), under standard Lean axioms only.

## Main declarations

- `thm_mc`: minimal-degree matrix completion via a normalized Bézout vector `b` of `v` and a
  normalized `μ`-basis `u` of `b` (`thm-mc`).
- `scaleLastCol`, `rem_norm`: normalizing a non-unit constant determinant completion by scaling
  the last column (`rem-norm`).
- `cor_mmc`, `exists_minDegMatrixCompletion`: degree characterization `matDeg M = vecDeg v +
  minBezoutDeg v` for minimal-degree matrix completions (`cor-mmc`).
- `IsQuillenSuslinMatrix`, `invTranspose`,
  `isQuillenSuslinMatrix_iff_invTranspose_isMatrixCompletion`, `isQuillenSuslinMatrix_adjoinCol`:
  Quillen–Suslin duality via `Q.adjugateᵀ` (valid for unimodular matrices `det = 1`) and
  construction from a Bézout vector and `μ`-basis of `v` (`rem-qs`).
- `exists_linearComb_of_mem_syzSubmodule`, `syzSubmodule_eq_span_of_isMuBasis`: every `μ`-basis
  of `v` spans and freely generates `syzSubmodule v` (`rem-mu`).
- `rem_qs_colwise_optimal`: column-wise degree optimality of the Quillen–Suslin matrix built from
  a minimal-degree Bézout vector and degree-ordered `μ`-basis of `v` (`rem-qs`).
- `prop_min_deg_inv`, `thm_min_deg_inv`, `eq_deg_mc`, `thm_mdeamf`: preservation of minimal degree
  under group conjugation and equivariantization (`prop-min-deg-inv`, `thm-min-deg-inv`,
  `eq-deg-mc`), yielding equi-affine minimal-degree moving frame maps (`thm-mdeamf`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{rem-mu}`,
`\label{thm-mc}`, `\label{rem-norm}`, `\label{cor-mmc}`, `\label{rem-qs}`, `\label{QSm}`,
`\label{prop-min-deg-inv}`, `\label{thm-min-deg-inv}`, `\label{eq-deg-mc}`, and
`\label{thm-mdeamf}`.

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section MatrixCompletionConstruction

variable {K : Type*} [Field K]

private lemma adjoinCol_tail_eq {n : ℕ} [NeZero n] {v : Fin n → K[X]}
    {M : Matrix (Fin n) (Fin n) K[X]} (hcol : ∀ i : Fin n, M i 0 = v i) :
    adjoinCol v (fun (j : Fin (n - 1)) (i : Fin n) ↦
      M i ⟨j.1 + 1, by have := j.2; omega⟩) = M := by
  refine Matrix.ext fun i k ↦ ?_
  by_cases hk : k.1 = 0
  · have hk0 : k = 0 := Fin.ext hk
    rw [hk0, adjoinCol_zero, hcol i]
  · let j : Fin (n - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
    have hkj : k = ⟨j.1 + 1, by have := j.2; omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkj, adjoinCol_succ]

private lemma vecDot_smul_poly {n : ℕ} (v b : Fin n → K[X]) (c : K) :
    vecDot v (fun i ↦ C c * b i) = C c * vecDot v b := by
  simp only [vecDot_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma vecGcd_eq_one_of_isMatrixCompletion {n : ℕ} [NeZero n] {v : Fin n → K[X]}
    {M : Matrix (Fin n) (Fin n) K[X]} (hM : IsMatrixCompletion v M) :
    vecGcd v = 1 := by
  rw [isMatrixCompletion_def] at hM
  let w : Fin (n - 1) → Fin n → K[X] :=
    fun j i ↦ M i ⟨j.1 + 1, by have := j.2; omega⟩
  have hdot : vecDot v (outerProd w) = C (1 : K) := by
    rw [← det_adjoinCol_eq_vecDot_outerProd, adjoinCol_tail_eq hM.1, hM.2, C_1]
  exact (vecGcd_eq_one_of_vecDot_eq_C one_ne_zero hdot).1

private lemma le_matDeg_of_isMatrixCompletion {n : ℕ} [NeZero n] {v : Fin n → K[X]}
    {M : Matrix (Fin n) (Fin n) K[X]} (hM : IsMatrixCompletion v M) :
    vecDeg v + minBezoutDeg v ≤ matDeg M := by
  have hgcd : vecGcd v = 1 := vecGcd_eq_one_of_isMatrixCompletion hM
  rw [isMatrixCompletion_def] at hM
  let w : Fin (n - 1) → Fin n → K[X] :=
    fun j i ↦ M i ⟨j.1 + 1, by have := j.2; omega⟩
  have hadj : adjoinCol v w = M := adjoinCol_tail_eq hM.1
  have hdot : vecDot v (outerProd w) = 1 := by
    rw [← det_adjoinCol_eq_vecDot_outerProd, hadj, hM.2]
  have hbez : IsBezoutVector v (outerProd w) :=
    ((isNormalizedBezoutVector_of_vecGcd_eq_one hgcd).mpr hdot).isBezoutVector
  have hmin : minBezoutDeg v ≤ vecDeg (outerProd w) := minBezoutDeg_le hbez
  have hle_sum : vecDeg (outerProd w) ≤ ∑ j : Fin (n - 1), vecDeg (w j) :=
    vecDeg_outerProd_le w
  have hdegM : matDeg M = vecDeg v + ∑ j : Fin (n - 1), vecDeg (w j) := by
    rw [← hadj, matDeg_adjoinCol]
  omega

/-- Minimal-degree matrix-completion theorem (`thm-mc`): adjoining `v` to a normalized `μ`-basis
`u` of a normalized Bézout vector `b` of `v` produces a matrix completion of degree
`vecDeg v + vecDeg b`, which has minimal degree whenever `b` is a minimal-degree Bézout vector.
-/
theorem thm_mc {n : ℕ} [NeZero n] {v b : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hgcd : vecGcd v = 1)
    (hb : IsNormalizedBezoutVector v b) (hu : IsNormalizedMuBasis b u) :
    IsMatrixCompletion v (adjoinCol v u) ∧
    matDeg (adjoinCol v u) = vecDeg v + vecDeg b ∧
    (IsMinDegBezoutVector v b → IsMinDegMatrixCompletion v (adjoinCol v u)) := by
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one hgcd] at hb
  rw [isNormalizedMuBasis_def] at hu
  have hcomp : IsMatrixCompletion v (adjoinCol v u) := by
    rw [isMatrixCompletion_def]
    refine ⟨adjoinCol_zero v u, ?_⟩
    rw [det_adjoinCol_eq_vecDot_outerProd, hu.2.2.2, hb]
  have hdeg : matDeg (adjoinCol v u) = vecDeg v + vecDeg b := by
    rw [matDeg_adjoinCol, hu.2.2.1]
  refine ⟨hcomp, hdeg, fun hb_min ↦ ?_⟩
  rw [isMinDegMatrixCompletion_def]
  refine ⟨hcomp, fun Mtilde hMtilde ↦ ?_⟩
  have hle : vecDeg v + minBezoutDeg v ≤ matDeg Mtilde :=
    le_matDeg_of_isMatrixCompletion hMtilde
  rw [hdeg, hb_min.vecDeg_eq_minBezoutDeg]
  exact hle

/-- Scale the last column of a square polynomial matrix `M` by a constant `c : K`. -/
def scaleLastCol {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (c : K) :
    Matrix (Fin n) (Fin n) K[X] :=
  fun i j ↦ if j.1 + 1 = n then C c * M i j else M i j

theorem scaleLastCol_def {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (c : K) :
    scaleLastCol M c = fun i j ↦ if j.1 + 1 = n then C c * M i j else M i j := by
  unfold scaleLastCol
  rfl

@[simp]
lemma scaleLastCol_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (c : K) (i j : Fin n) :
    scaleLastCol M c i j = if j.1 + 1 = n then C c * M i j else M i j := by
  rw [scaleLastCol_def]

lemma scaleLastCol_col_zero {n : ℕ} [NeZero n] (hn : 1 < n) (M : Matrix (Fin n) (Fin n) K[X])
    (c : K) (i : Fin n) :
    scaleLastCol M c i 0 = M i 0 := by
  rw [scaleLastCol_apply, ite_eq_right_iff.mpr]
  intro h
  change (0 : ℕ) + 1 = n at h
  omega

lemma det_scaleLastCol {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) K[X]) (c : K) :
    (scaleLastCol M c).det = C c * M.det := by
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hmat : scaleLastCol M c = M.updateCol jlast (C c • fun i ↦ M i jlast) := by
    ext i j
    rw [scaleLastCol_apply, Matrix.updateCol_apply]
    by_cases hj : j = jlast
    · subst hj
      have hlast : jlast.1 + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
      rw [ite_eq_left hlast, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul]
    · have hne : j.1 + 1 ≠ n := fun h ↦ hj (Fin.ext (by dsimp [jlast]; omega))
      rw [ite_eq_right hne, ite_eq_right hj]
  rw [hmat, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

lemma matDeg_scaleLastCol {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) {c : K} (hc : c ≠ 0) :
    matDeg (scaleLastCol M c) = matDeg M := by
  simp only [matDeg_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 + 1 = n
  · have hcol : (fun i ↦ scaleLastCol M c i j) = c • (fun i ↦ M i j) := by
      ext i
      rw [scaleLastCol_apply, ite_eq_left hj, Pi.smul_apply, Polynomial.smul_eq_C_mul]
    rw [hcol, vecDeg_smul hc]
  · have hcol : (fun i ↦ scaleLastCol M c i j) = fun i ↦ M i j := by
      ext i
      rw [scaleLastCol_apply, ite_eq_right hj]
    rw [hcol]

/-- Normalization remark (`rem-norm`): for unnormalized `IsBezoutVector v b` and `IsMuBasis b u`,
`adjoinCol v u` has nonzero constant determinant `λ ∈ K`, and scaling its last column by `λ⁻¹`
produces a matrix completion of `v` of degree `vecDeg v + vecDeg b`, minimal when `b` is. -/
theorem rem_norm {n : ℕ} [NeZero n] {v b : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hgcd : vecGcd v = 1)
    (hb : IsBezoutVector v b) (hu : IsMuBasis b u) :
    (∃ lam : K, lam ≠ 0 ∧ (adjoinCol v u).det = C lam) ∧
    (let lam : K := ((adjoinCol v u).det).coeff 0
     let M : Matrix (Fin n) (Fin n) K[X] := scaleLastCol (adjoinCol v u) lam⁻¹
     lam ≠ 0 ∧ IsMatrixCompletion v M ∧ matDeg M = vecDeg v + vecDeg b ∧
       (IsMinDegBezoutVector v b → IsMinDegMatrixCompletion v M)) := by
  rcases (isBezoutVector_def v b).mp hb with ⟨lam₁, hlam₁, hdot_b⟩
  rw [hgcd, mul_one] at hdot_b
  rcases hu.exists_outerProd_eq with ⟨lam₂, hlam₂, houter⟩
  have hdet_eq : (adjoinCol v u).det = C (lam₂ * lam₁) := by
    rw [det_adjoinCol_eq_vecDot_outerProd, houter, vecDot_smul_poly, hdot_b, C_mul]
  have hlam_prod : lam₂ * lam₁ ≠ 0 := mul_ne_zero hlam₂ hlam₁
  have hcoeff0 : ((adjoinCol v u).det).coeff 0 = lam₂ * lam₁ := by
    rw [hdet_eq, coeff_C_zero]
  refine ⟨⟨lam₂ * lam₁, hlam_prod, hdet_eq⟩, ?_⟩
  dsimp only
  rw [hcoeff0]
  have hinv : (lam₂ * lam₁)⁻¹ ≠ 0 := inv_ne_zero hlam_prod
  have hcomp : IsMatrixCompletion v (scaleLastCol (adjoinCol v u) (lam₂ * lam₁)⁻¹) := by
    rw [isMatrixCompletion_def]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [scaleLastCol_col_zero hu.one_lt, adjoinCol_zero]
    · rw [det_scaleLastCol, hdet_eq, ← C_mul, inv_mul_cancel₀ hlam_prod, C_1]
  have hdeg : matDeg (scaleLastCol (adjoinCol v u) (lam₂ * lam₁)⁻¹) = vecDeg v + vecDeg b := by
    rw [matDeg_scaleLastCol _ hinv, matDeg_adjoinCol, hu.sum_vecDeg]
  refine ⟨hlam_prod, hcomp, hdeg, fun hb_min ↦ ?_⟩
  rw [isMinDegMatrixCompletion_def]
  refine ⟨hcomp, fun N hN ↦ ?_⟩
  have hle := le_matDeg_of_isMatrixCompletion hN
  rwa [hdeg, hb_min.vecDeg_eq_minBezoutDeg]

/-- Every polynomial vector `v` in dimension `n > 1` with `vecGcd v = 1` admits a
minimal-degree matrix completion. -/
theorem exists_minDegMatrixCompletion {n : ℕ} [NeZero n] (hn : 1 < n) {v : Fin n → K[X]}
    (hgcd : vecGcd v = 1) :
    ∃ M : Matrix (Fin n) (Fin n) K[X], IsMinDegMatrixCompletion v M := by
  obtain ⟨b, hb_norm, hb_min⟩ := exists_minDegBezoutVector hgcd
  have hgcd_b : vecGcd b = 1 :=
    vecGcd_eq_one_of_isBezoutVector hgcd ((isMinDegBezoutVector_def v b).mp hb_min).1
  obtain ⟨u, hu_norm, _⟩ := exists_normalized_muBasis hn hgcd_b
  exact ⟨adjoinCol v u, (thm_mc hgcd hb_norm hu_norm).2.2 hb_min⟩

/-- Every regular polynomial vector admits a minimal-degree matrix completion. -/
theorem exists_minDegMatrixCompletion_of_regular {n : ℕ} [NeZero n] (v : RegularPolyVec K n) :
    ∃ M : Matrix (Fin n) (Fin n) K[X], IsMinDegMatrixCompletion v.1 M :=
  exists_minDegMatrixCompletion (one_lt_of_regular v) ((isRegularPolyVec_def v.1).mp v.2).1

/-- Degree characterization of minimal-degree matrix completions (`cor-mmc`): a matrix
completion `M` of `v` has minimal degree if and only if `matDeg M = vecDeg v + minBezoutDeg v`.
-/
theorem cor_mmc {n : ℕ} [NeZero n] {v : Fin n → K[X]}
    {M : Matrix (Fin n) (Fin n) K[X]} (hM : IsMatrixCompletion v M) :
    IsMinDegMatrixCompletion v M ↔ matDeg M = vecDeg v + minBezoutDeg v := by
  constructor
  · intro hmin
    have hle : vecDeg v + minBezoutDeg v ≤ matDeg M := le_matDeg_of_isMatrixCompletion hM
    by_cases hn : 1 < n
    · have hgcd : vecGcd v = 1 := vecGcd_eq_one_of_isMatrixCompletion hM
      obtain ⟨b, hb_norm, hb_min, hb_deg⟩ := exists_isMinDegBezoutVector_vecDeg_eq v
      have hgcd_b : vecGcd b = 1 :=
        vecGcd_eq_one_of_isBezoutVector hgcd ((isMinDegBezoutVector_def v b).mp hb_min).1
      obtain ⟨u, hu_norm, _⟩ := exists_normalized_muBasis hn hgcd_b
      have hmc := thm_mc hgcd hb_norm hu_norm
      have hM_le := ((isMinDegMatrixCompletion_def v M).mp hmin).2 (adjoinCol v u) hmc.1
      rw [hmc.2.1, hb_deg] at hM_le
      exact le_antisymm hM_le hle
    · have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have hdegM : matDeg M = vecDeg v := by
        rw [matDeg_def, Fin.sum_univ_one]
        congr 1
        exact funext ((isMatrixCompletion_def v M).mp hM).1
      omega
  · intro hdeg
    rw [isMinDegMatrixCompletion_def]
    refine ⟨hM, fun N hN ↦ ?_⟩
    rw [hdeg]
    exact le_matDeg_of_isMatrixCompletion hN

end MatrixCompletionConstruction

section QuillenSuslinAndSyzygy

variable {K : Type*} [Field K]

/-- A matrix `Q ∈ K[t]^{n × n}` is a Quillen–Suslin matrix for `v` (`rem-qs`) if `det Q = 1`
and `vᵀ Q = [1, 0, ..., 0]`. -/
def IsQuillenSuslinMatrix {n : ℕ} (v : Fin n → K[X])
    (Q : Matrix (Fin n) (Fin n) K[X]) : Prop :=
  Q.det = 1 ∧ ∀ j : Fin n, vecDot v (fun i ↦ Q i j) = if j.1 = 0 then 1 else 0

theorem isQuillenSuslinMatrix_def {n : ℕ} (v : Fin n → K[X])
    (Q : Matrix (Fin n) (Fin n) K[X]) :
    IsQuillenSuslinMatrix v Q ↔
      Q.det = 1 ∧ ∀ j : Fin n, vecDot v (fun i ↦ Q i j) = if j.1 = 0 then 1 else 0 := by
  unfold IsQuillenSuslinMatrix
  rfl

/-- Unimodular inverse-transpose operation `M ↦ M.adjugateᵀ` (equals `M⁻¹ᵀ` when `M.det = 1`).
-/
def invTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) :
    Matrix (Fin n) (Fin n) K[X] :=
  M.adjugateᵀ

theorem invTranspose_def {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) :
    invTranspose M = M.adjugateᵀ := by
  unfold invTranspose
  rfl

@[simp]
lemma invTranspose_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (i j : Fin n) :
    invTranspose M i j = M.adjugate j i := by
  rw [invTranspose_def, Matrix.transpose_apply]

lemma det_invTranspose {n : ℕ} {M : Matrix (Fin n) (Fin n) K[X]} (hdet : M.det = 1) :
    (invTranspose M).det = 1 := by
  rw [invTranspose_def, Matrix.det_transpose, Matrix.det_adjugate, hdet, one_pow]

lemma invTranspose_invTranspose {n : ℕ} {M : Matrix (Fin n) (Fin n) K[X]} (hdet : M.det = 1) :
    invTranspose (invTranspose M) = M := by
  let A := invTranspose M
  have hAM : M.adjugate * M = 1 := by
    rw [Matrix.adjugate_mul, hdet, one_smul]
  have hTA : Mᵀ * A = 1 := by
    dsimp [A]
    rw [invTranspose_def, ← Matrix.transpose_mul, hAM, Matrix.transpose_one]
  have hAA : A * A.adjugate = 1 := by
    rw [Matrix.mul_adjugate, det_invTranspose hdet, one_smul]
  have hadj : A.adjugate = Mᵀ := by
    calc
      A.adjugate = 1 * A.adjugate := (Matrix.one_mul _).symm
      _ = (Mᵀ * A) * A.adjugate := by rw [hTA]
      _ = Mᵀ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
      _ = Mᵀ := by rw [hAA, Matrix.mul_one]
  rw [invTranspose_def, show invTranspose M = A from rfl, hadj, Matrix.transpose_transpose]

lemma IsQuillenSuslinMatrix.isMatrixCompletion_invTranspose {n : ℕ} [NeZero n]
    {v : Fin n → K[X]} {Q : Matrix (Fin n) (Fin n) K[X]}
    (hQ : IsQuillenSuslinMatrix v Q) :
    IsMatrixCompletion v (invTranspose Q) := by
  rw [isQuillenSuslinMatrix_def] at hQ
  rw [isMatrixCompletion_def]
  refine ⟨fun i ↦ ?_, det_invTranspose hQ.1⟩
  rw [invTranspose_apply]
  have hmul : Q * Q.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hQ.1, one_smul]
  calc
    Q.adjugate 0 i = ∑ j : Fin n, (if j.1 = 0 then (1 : K[X]) else 0) * Q.adjugate j i := by
          rw [Finset.sum_eq_single (0 : Fin n)]
          · simp
          · intro j _ hj
            have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [hj0]
          · intro h0
            exact absurd (Finset.mem_univ (0 : Fin n)) h0
    _ = ∑ j : Fin n, (∑ k : Fin n, v k * Q k j) * Q.adjugate j i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← vecDot_def, hQ.2 j]
    _ = ∑ k : Fin n, v k * ∑ j : Fin n, Q k j * Q.adjugate j i := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin n, v k * (1 : Matrix (Fin n) (Fin n) K[X]) k i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mul_apply, hmul]
    _ = v i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            simp [hki]
          · intro hi
            exact absurd (Finset.mem_univ i) hi

lemma IsMatrixCompletion.isQuillenSuslinMatrix_invTranspose {n : ℕ} [NeZero n]
    {v : Fin n → K[X]} {M : Matrix (Fin n) (Fin n) K[X]}
    (hM : IsMatrixCompletion v M) :
    IsQuillenSuslinMatrix v (invTranspose M) := by
  rw [isMatrixCompletion_def] at hM
  rw [isQuillenSuslinMatrix_def]
  refine ⟨det_invTranspose hM.2, fun j ↦ ?_⟩
  have hmul : Mᵀ * invTranspose M = 1 := by
    rw [invTranspose_def, ← Matrix.transpose_mul, Matrix.adjugate_mul, hM.2, one_smul,
      Matrix.transpose_one]
  calc
    vecDot v (fun i ↦ invTranspose M i j)
        = ∑ i : Fin n, M i 0 * invTranspose M i j := by
          rw [vecDot_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hM.1 i]
    _ = (Mᵀ * invTranspose M) 0 j := by
          rw [Matrix.mul_apply]
          rfl
    _ = (1 : Matrix (Fin n) (Fin n) K[X]) 0 j := by rw [hmul]
    _ = if j.1 = 0 then 1 else 0 := by
          rw [Matrix.one_apply]
          by_cases hj : j.1 = 0
          · have hj0 : (0 : Fin n) = j := Fin.ext hj.symm
            simp [hj, hj0]
          · have hj0 : (0 : Fin n) ≠ j := fun h ↦ hj (congrArg Fin.val h.symm)
            simp [hj, hj0]

/-- Quillen–Suslin duality (`rem-qs`): when `Q.det = 1`, `Q` is a Quillen–Suslin matrix for
`v` if and only if `invTranspose Q` is a matrix completion of `v`. -/
theorem isQuillenSuslinMatrix_iff_invTranspose_isMatrixCompletion {n : ℕ} [NeZero n]
    {v : Fin n → K[X]} {Q : Matrix (Fin n) (Fin n) K[X]} (hdet : Q.det = 1) :
    IsQuillenSuslinMatrix v Q ↔ IsMatrixCompletion v (invTranspose Q) := by
  constructor
  · exact IsQuillenSuslinMatrix.isMatrixCompletion_invTranspose
  · intro hM
    rw [← invTranspose_invTranspose hdet]
    exact hM.isQuillenSuslinMatrix_invTranspose

/-- Symmetric Quillen–Suslin duality (`rem-qs`): when `M.det = 1`, `M` is a matrix completion
of `v` if and only if `invTranspose M` is a Quillen–Suslin matrix for `v`. -/
theorem isMatrixCompletion_iff_invTranspose_isQuillenSuslinMatrix {n : ℕ} [NeZero n]
    {v : Fin n → K[X]} {M : Matrix (Fin n) (Fin n) K[X]} (hdet : M.det = 1) :
    IsMatrixCompletion v M ↔ IsQuillenSuslinMatrix v (invTranspose M) := by
  constructor
  · exact IsMatrixCompletion.isQuillenSuslinMatrix_invTranspose
  · intro hQ
    rw [← invTranspose_invTranspose hdet]
    exact hQ.isMatrixCompletion_invTranspose

theorem isQuillenSuslinMatrix_iff_det_and_invTranspose_isMatrixCompletion {n : ℕ} [NeZero n]
    (v : Fin n → K[X]) (Q : Matrix (Fin n) (Fin n) K[X]) :
    IsQuillenSuslinMatrix v Q ↔ Q.det = 1 ∧ IsMatrixCompletion v (invTranspose Q) :=
  ⟨fun h ↦ ⟨((isQuillenSuslinMatrix_def v Q).mp h).1, h.isMatrixCompletion_invTranspose⟩,
    fun ⟨hdet, hM⟩ ↦ (isQuillenSuslinMatrix_iff_invTranspose_isMatrixCompletion hdet).mpr hM⟩

theorem isMatrixCompletion_iff_det_and_invTranspose_isQuillenSuslinMatrix {n : ℕ} [NeZero n]
    (v : Fin n → K[X]) (M : Matrix (Fin n) (Fin n) K[X]) :
    IsMatrixCompletion v M ↔ M.det = 1 ∧ IsQuillenSuslinMatrix v (invTranspose M) :=
  ⟨fun h ↦ ⟨((isMatrixCompletion_def v M).mp h).2, h.isQuillenSuslinMatrix_invTranspose⟩,
    fun ⟨hdet, hQ⟩ ↦ (isMatrixCompletion_iff_invTranspose_isQuillenSuslinMatrix hdet).mpr hQ⟩

/-- Adjoining a normalized Bézout vector `b` of `v` with a normalized `μ`-basis `u` of `v`
yields a Quillen–Suslin matrix for `v` (`rem-qs`, `QSm`). -/
theorem isQuillenSuslinMatrix_adjoinCol {n : ℕ} [NeZero n] {v b : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hgcd : vecGcd v = 1)
    (hb : IsNormalizedBezoutVector v b) (hu : IsNormalizedMuBasis v u) :
    IsQuillenSuslinMatrix v (adjoinCol b u) := by
  have hu_mu : IsMuBasis v u := hu.isMuBasis
  rw [isNormalizedBezoutVector_of_vecGcd_eq_one hgcd] at hb
  rw [isNormalizedMuBasis_def] at hu
  rw [isQuillenSuslinMatrix_def]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [det_adjoinCol_eq_vecDot_outerProd, hu.2.2.2, vecDot_comm, hb]
  · by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj
      have hcol : (fun i ↦ adjoinCol b u i j) = b := by
        rw [hj0]
        exact adjoinCol_col_zero b u
      rw [ite_eq_left hj, hcol, hb]
    · let k : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
      have hjk : j = ⟨k.1 + 1, by have := k.2; omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hcol : (fun i ↦ adjoinCol b u i j) = u k := by
        rw [hjk]
        exact adjoinCol_col_succ b u k (by have := k.2; omega)
      rw [ite_eq_right hj, hcol]
      exact (mem_syzSubmodule v (u k)).mp (mem_syzSubmodule_of_isMuBasis hu_mu k)

/-- Every element of `syzSubmodule v` is a `K[t]`-linear combination of any `μ`-basis of `v`
(`rem-mu`). -/
theorem exists_linearComb_of_mem_syzSubmodule {n : ℕ} {v : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis v u) {w : Fin n → K[X]}
    (hw : w ∈ syzSubmodule v) :
    ∃ f : Fin (n - 1) → K[X], w = ∑ k : Fin (n - 1), f k • u k := by
  have hn : 1 < n := hu.one_lt
  have : NeZero n := ⟨by omega⟩
  have hgcd : vecGcd v = 1 := hu.vecGcd_eq_one
  let u₀ := normalizeMuBasis hu
  have hu₀ : IsNormalizedMuBasis v u₀ := isNormalizedMuBasis_normalizeMuBasis hu
  obtain ⟨b, hb⟩ := exists_isNormalizedBezoutVector v
  let Q := adjoinCol b u₀
  have hQ : IsQuillenSuslinMatrix v Q := isQuillenSuslinMatrix_adjoinCol hgcd hb hu₀
  have hQ_det : Q.det = 1 := ((isQuillenSuslinMatrix_def v Q).mp hQ).1
  have hQ_comp : IsMatrixCompletion v (invTranspose Q) := hQ.isMatrixCompletion_invTranspose
  have hmul : Q * Q.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hQ_det, one_smul]
  let y : Fin n → K[X] := Q.adjugate *ᵥ w
  have hy0 : y 0 = 0 := by
    have hrow : ∀ i : Fin n, Q.adjugate 0 i = v i := fun i ↦ by
      rw [← invTranspose_apply Q i 0]
      exact ((isMatrixCompletion_def v (invTranspose Q)).mp hQ_comp).1 i
    calc
      y 0 = ∑ i : Fin n, Q.adjugate 0 i * w i := rfl
      _ = ∑ i : Fin n, v i * w i := Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]
      _ = vecDot v w := (vecDot_def v w).symm
      _ = 0 := (mem_syzSubmodule v w).mp hw
  have hw_eq : w = ∑ k : Fin (n - 1), y ⟨k.1 + 1, by have := k.2; omega⟩ • u₀ k := by
    have hQy : w = Q *ᵥ y := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    funext i
    rw [hQy, Matrix.mulVec, dotProduct, Finset.sum_apply]
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he0 : e 0 = (0 : Fin n) := Fin.ext rfl
    rw [he0, hy0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_lt : k.1 + 1 < n := by have := k.2; omega
    have hek : e k.succ = ⟨k.1 + 1, hk_lt⟩ := Fin.ext rfl
    dsimp only [Q]
    rw [hek, adjoinCol_succ, Pi.smul_apply, smul_eq_mul, mul_comm]
  let lam : K := Classical.choose hu.exists_outerProd_eq
  let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
  refine ⟨fun k ↦ if k = klast then C lam⁻¹ * y ⟨k.1 + 1, by have := k.2; omega⟩
    else y ⟨k.1 + 1, by have := k.2; omega⟩, ?_⟩
  rw [hw_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = klast
  · subst hk
    have hu_last : u₀ klast = lam⁻¹ • u klast := by
      dsimp [u₀]
      rw [normalizeMuBasis_def]
      exact Function.update_self _ _ _
    dsimp only
    rw [ite_eq_left rfl, hu_last]
    funext i
    simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, smul_eq_mul]
    ring
  · have hu_ne : u₀ k = u k := by
      dsimp [u₀]
      rw [normalizeMuBasis_def]
      exact Function.update_of_ne hk _ _
    dsimp only
    rw [ite_eq_right hk, hu_ne]

/-- Every `μ`-basis of `v` spans `syzSubmodule v` over `K[t]` (`rem-mu`), and together with
`linearIndependent_of_isMuBasis` forms a free `K[t]`-basis of `syzSubmodule v`. -/
theorem syzSubmodule_eq_span_of_isMuBasis {n : ℕ} {v : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hu : IsMuBasis v u) :
    syzSubmodule v = Submodule.span K[X] (Set.range u) := by
  refine le_antisymm ?_ ?_
  · intro w hw
    obtain ⟨f, rfl⟩ := exists_linearComb_of_mem_syzSubmodule hu hw
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (f k) (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem_syzSubmodule_of_isMuBasis hu k

private lemma det_eq_submatrix_of_row_zero {n : ℕ} [NeZero n]
    (R : Matrix (Fin n) (Fin n) K[X]) (h00 : R 0 0 = 1)
    (h0k : ∀ k : Fin (n - 1), R 0 ⟨k.1 + 1, by have := k.2; omega⟩ = 0) :
    R.det = (Matrix.of fun m k : Fin (n - 1) ↦
      R ⟨m.1 + 1, by have := m.2; omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩).det := by
  let e : Fin (n - 1).succ ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  let R' : Matrix (Fin (n - 1).succ) (Fin (n - 1).succ) K[X] := R.submatrix e e
  have hdet : R.det = R'.det := (Matrix.det_submatrix_equiv_self e R).symm
  rw [hdet, Matrix.det_succ_row_zero R', Finset.sum_eq_single (0 : Fin (n - 1).succ)]
  · have hR'00 : R' 0 0 = 1 := by
      simp only [R', Matrix.submatrix_apply, show e 0 = (0 : Fin n) from Fin.ext rfl, h00]
    have hsub : R'.submatrix Fin.succ (0 : Fin (n - 1).succ).succAbove =
        Matrix.of fun m k : Fin (n - 1) ↦
          R ⟨m.1 + 1, by have := m.2; omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩ := by
      refine Matrix.ext fun m k ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, R', Matrix.of_apply]
      congr 1
    rw [Fin.val_zero, pow_zero, one_mul, hR'00, one_mul, hsub]
  · intro j _ hj0
    let k : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
    have hj_pos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj0
    have hej : e j = ⟨k.1 + 1, by have := k.2; omega⟩ :=
      Fin.ext (by change j.1 = j.1 - 1 + 1; omega)
    have hR'0j : R' 0 j = 0 := by
      simp only [R', Matrix.submatrix_apply, show e 0 = (0 : Fin n) from Fin.ext rfl, hej, h0k k]
    rw [hR'0j, mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin (n - 1).succ)) h0

private lemma perm_le_of_fin_pigeonhole {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    ∃ k : Fin m, k ≤ j ∧ j ≤ σ k := by
  by_contra hnot
  push Not at hnot
  let A : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k ≤ j
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩
  have him : A.image σ ⊆ A.erase j := by
    intro y hy
    obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hy
    have hkj : k ≤ j := (Finset.mem_filter.mp hkA).2
    have hlt : σ k < j := hnot k hkj
    exact Finset.mem_erase.mpr
      ⟨ne_of_lt hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt⟩⟩
  have hcard : A.card ≤ (A.erase j).card := by
    rw [← Finset.card_image_of_injective A σ.injective]
    exact Finset.card_le_card him
  rw [Finset.card_erase_of_mem hjA] at hcard
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨j, hjA⟩
  omega

/-- Column-wise degree optimality of the Quillen–Suslin matrix `Q = [b, u_0, ..., u_{n-2}]`
constructed from a minimal-degree Bézout vector `b` and degree-ordered normalized `μ`-basis `u`
of `v` (`rem-qs`). -/
theorem rem_qs_colwise_optimal {n : ℕ} [NeZero n] {v b : Fin n → K[X]}
    {u : Fin (n - 1) → Fin n → K[X]} (hgcd : vecGcd v = 1)
    (hb : IsNormalizedBezoutVector v b) (hb_min : IsMinDegBezoutVector v b)
    (hu : IsNormalizedMuBasis v u) (hu_mono : Monotone (fun j ↦ vecDeg (u j)))
    {P : Matrix (Fin n) (Fin n) K[X]} (hP : IsQuillenSuslinMatrix v P)
    (hP_mono : Monotone (fun j : Fin (n - 1) ↦
      vecDeg (fun i ↦ P i ⟨j.1 + 1, by have := j.2; omega⟩))) :
    vecDeg b ≤ vecDeg (fun i ↦ P i 0) ∧
    ∀ j : Fin (n - 1),
      vecDeg (u j) ≤ vecDeg (fun i ↦ P i ⟨j.1 + 1, by have := j.2; omega⟩) := by
  have hP_def := (isQuillenSuslinMatrix_def v P).mp hP
  refine ⟨?_, ?_⟩
  · have hP0 : IsBezoutVector v (fun i ↦ P i 0) := by
      refine ((isNormalizedBezoutVector_of_vecGcd_eq_one hgcd).mpr ?_).isBezoutVector
      simpa using hP_def.2 0
    exact ((isMinDegBezoutVector_def v b).mp hb_min).2 _ hP0
  · let Q := adjoinCol b u
    have hQ : IsQuillenSuslinMatrix v Q := isQuillenSuslinMatrix_adjoinCol hgcd hb hu
    have hQ_det : Q.det = 1 := ((isQuillenSuslinMatrix_def v Q).mp hQ).1
    have hQ_comp : IsMatrixCompletion v (invTranspose Q) := hQ.isMatrixCompletion_invTranspose
    have hQ_row0 : ∀ i : Fin n, Q.adjugate 0 i = v i := fun i ↦ by
      rw [← invTranspose_apply Q i 0]
      exact ((isMatrixCompletion_def v (invTranspose Q)).mp hQ_comp).1 i
    let R : Matrix (Fin n) (Fin n) K[X] := Q.adjugate * P
    have hR_det : R.det = 1 := by
      dsimp [R]
      rw [Matrix.det_mul, Matrix.det_adjugate, hQ_det, one_pow, hP_def.1, mul_one]
    have hR_row0 : ∀ col : Fin n, R 0 col = if col.1 = 0 then 1 else 0 := fun col ↦ by
      calc
        R 0 col = ∑ i : Fin n, Q.adjugate 0 i * P i col := by
              dsimp only [R]
              rw [Matrix.mul_apply]
        _ = ∑ i : Fin n, v i * P i col :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hQ_row0 i]
        _ = vecDot v (fun i ↦ P i col) := (vecDot_def v _).symm
        _ = if col.1 = 0 then 1 else 0 := hP_def.2 col
    let Cmat : Matrix (Fin (n - 1)) (Fin (n - 1)) K[X] :=
      Matrix.of fun m k ↦ R ⟨m.1 + 1, by have := m.2; omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩
    have hC_det : Cmat.det = 1 := by
      have h00 : R 0 0 = 1 := by simpa using hR_row0 0
      have h0k : ∀ k : Fin (n - 1), R 0 ⟨k.1 + 1, by have := k.2; omega⟩ = 0 := fun k ↦ by
        have h := hR_row0 ⟨k.1 + 1, by have := k.2; omega⟩
        simpa using h
      rw [show Cmat = Matrix.of fun m k : Fin (n - 1) ↦
          R ⟨m.1 + 1, by have := m.2; omega⟩ ⟨k.1 + 1, by have := k.2; omega⟩ from rfl,
        ← det_eq_submatrix_of_row_zero R h00 h0k, hR_det]
    have hP_eq_QR : P = Q * R := by
      dsimp [R]
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hQ_det, one_smul, Matrix.one_mul]
    have hP_col : ∀ k : Fin (n - 1),
        (fun i ↦ P i ⟨k.1 + 1, by have := k.2; omega⟩) =
          ∑ m : Fin (n - 1), Cmat m k • u m := by
      intro k
      funext i
      have hk_lt : k.1 + 1 < n := by have := k.2; omega
      have hk_idx : (⟨k.1 + 1, hk_lt⟩ : Fin n).1 ≠ 0 := Nat.succ_ne_zero k.1
      calc
        P i ⟨k.1 + 1, hk_lt⟩ = (Q * R) i ⟨k.1 + 1, hk_lt⟩ := by rw [← hP_eq_QR]
        _ = ∑ r : Fin n, Q i r * R r ⟨k.1 + 1, hk_lt⟩ := by rw [Matrix.mul_apply]
        _ = Q i 0 * R 0 ⟨k.1 + 1, hk_lt⟩ +
              ∑ m : Fin (n - 1), Q i ⟨m.1 + 1, by have := m.2; omega⟩ *
                R ⟨m.1 + 1, by have := m.2; omega⟩ ⟨k.1 + 1, hk_lt⟩ := by
              let e : Fin (n - 1).succ ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
              rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
              rfl
        _ = ∑ m : Fin (n - 1), Cmat m k * u m i := by
              rw [hR_row0 ⟨k.1 + 1, hk_lt⟩, ite_eq_right hk_idx, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              dsimp only [Q, Cmat]
              rw [adjoinCol_succ, Matrix.of_apply, mul_comm]
        _ = (∑ m : Fin (n - 1), Cmat m k • u m) i := by
              rw [Finset.sum_apply]
              rfl
    intro j
    by_contra hlt
    push Not at hlt
    have hC_zero : ∀ k m : Fin (n - 1), k ≤ j → j ≤ m → Cmat m k = 0 := by
      intro k m hkj hjm
      by_contra hnz
      have h1 : (Cmat m k).natDegree + vecDeg (u m) ≤
          vecDeg (∑ r : Fin (n - 1), Cmat r k • u r) :=
        le_vecDeg_linearComb_of_isMuBasis hu.isMuBasis (fun r ↦ Cmat r k) hnz
      rw [← hP_col k] at h1
      have h2 : vecDeg (u j) ≤ vecDeg (u m) := hu_mono hjm
      have h3 : vecDeg (fun i ↦ P i ⟨k.1 + 1, by have := k.2; omega⟩) ≤
          vecDeg (fun i ↦ P i ⟨j.1 + 1, by have := j.2; omega⟩) := hP_mono hkj
      omega
    have hdet0 : Cmat.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      obtain ⟨k, hkj, hjk⟩ := perm_le_of_fin_pigeonhole σ j
      have hprod0 : ∏ r : Fin (n - 1), Cmat (σ r) r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (hC_zero k (σ k) hkj hjk)
      rw [hprod0, smul_zero]
    rw [hdet0] at hC_det
    exact zero_ne_one hC_det

end QuillenSuslinAndSyzygy

section MinDegPreservationAndMovingFrames

variable {K : Type*} [Field K]

/-- Conjugating a minimal-degree matrix-completion map by `g ∈ SL_n(K) × K` produces a
minimal-degree matrix-completion map (`prop-min-deg-inv`, `act-mdmc`). -/
theorem prop_min_deg_inv {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMinDegMatrixCompletionMap M)
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K) :
    IsMinDegMatrixCompletionMap (fun v ↦ lsActMat g (M (lsActReg g⁻¹ v))) := by
  rw [isMinDegMatrixCompletionMap_def] at hM ⊢
  have hM_comp : IsMatrixCompletionMap M := by
    rw [isMatrixCompletionMap_def]
    intro v
    exact ((isMinDegMatrixCompletion_def v.1 (M v)).mp (hM v)).1
  have hconj_comp := lem_mc M hM_comp g
  rw [isMatrixCompletionMap_def] at hconj_comp
  intro v
  rw [cor_mmc (hconj_comp v), cor_deg_inv]
  have hgv_min := hM (lsActReg g⁻¹ v)
  have hgv_comp := ((isMinDegMatrixCompletion_def _ _).mp hgv_min).1
  rw [cor_mmc hgv_comp] at hgv_min
  have hgcd : vecGcd v.1 = 1 := ((isRegularPolyVec_def v.1).mp v.2).1
  rw [hgv_min, lsActReg_coe, lem_deg_inv, minBezoutDeg_lsActVec g⁻¹ hgcd]

/-- Equivariantization of any minimal-degree matrix-completion map along any equivariant section
yields an equivariant minimal-degree matrix-completion map (`thm-min-deg-inv`, `eqv-mc`). -/
theorem thm_min_deg_inv {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMinDegMatrixCompletionMap M)
    (ρ : RegularPolyVec K n → Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (hρ : IsEquivSection lsActReg ρ) :
    IsEquivariantMatrixCompletionMap (equivariantize lsActReg lsActMat ρ M) ∧
    IsMinDegMatrixCompletionMap (equivariantize lsActReg lsActMat ρ M) := by
  have hM_comp : IsMatrixCompletionMap M := by
    rw [isMatrixCompletionMap_def]
    intro v
    exact ((isMinDegMatrixCompletion_def v.1 (M v)).mp
      ((isMinDegMatrixCompletionMap_def M).mp hM v)).1
  refine ⟨(thm_eq_mc M hM_comp ρ hρ).1, ?_⟩
  rw [isMinDegMatrixCompletionMap_def]
  intro v
  rw [equivariantize_apply, canonMap_apply]
  exact (isMinDegMatrixCompletionMap_def _).mp (prop_min_deg_inv M hM (ρ v)) v

/-- Equivariantization of any minimal-degree matrix-completion map along any equivariant section
preserves matrix degree pointwise (`eq-deg-mc`). -/
theorem eq_deg_mc {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMinDegMatrixCompletionMap M)
    (ρ : RegularPolyVec K n → Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (hρ : IsEquivSection lsActReg ρ) (v : RegularPolyVec K n) :
    matDeg (equivariantize lsActReg lsActMat ρ M v) = matDeg (M v) := by
  have h1 := (isMinDegMatrixCompletionMap_def _).mp (thm_min_deg_inv M hM ρ hρ).2 v
  have h2 := (isMinDegMatrixCompletionMap_def M).mp hM v
  rw [cor_mmc ((isMinDegMatrixCompletion_def _ _).mp h1).1] at h1
  rw [cor_mmc ((isMinDegMatrixCompletion_def _ _).mp h2).1] at h2
  rw [h1, h2]

/-- Equi-affine minimal-degree moving frame theorem (`thm-mdeamf`, `eq-mdeamf`): composing an
equivariantized minimal-degree matrix-completion map with differentiation `c ↦ c'` yields an
equi-affine minimal-degree moving frame map. -/
theorem thm_mdeamf [CharZero K] {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMinDegMatrixCompletionMap M)
    (ρ : RegularPolyVec K n → Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (hρ : IsEquivSection lsActReg ρ) :
    IsEquiAffineMovingFrameMap
      (fun c : GenericCurve K n ↦ equivariantize lsActReg lsActMat ρ M (curveDeriv c)) ∧
    IsMinDegMovingFrameMap
      (fun c : GenericCurve K n ↦ equivariantize lsActReg lsActMat ρ M (curveDeriv c)) := by
  have hres := thm_min_deg_inv M hM ρ hρ
  have hmap := ((isEquivariantMatrixCompletionMap_def _).mp hres.1).1
  have htriv := thm_trivial (equivariantize lsActReg lsActMat ρ M) hmap
  exact ⟨htriv.2.2 hres.1, htriv.2.1 hres.2⟩

end MinDegPreservationAndMovingFrames

end

end Papers.arxiv_2402_06610
