module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven W. Su, "Special Stable Matrices and
   Their Non-square Counterpart", arXiv:2401.00367, https://arxiv.org/abs/2401.00367. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Definitions for Special Stable Matrices and Their Non-Square Counterparts

Core definitions and foundational API for Steven W. Su's preprint *Special Stable Matrices and
Their Non-square Counterpart* (`arXiv:2401.00367`):

1. **Square matrix stability and dominance classes**: positive stability (`IsPosStable`),
   D-stability (`IsDStable`), Volterra–Lyapunov stability (`IsVolterraLyapunovStable`), entrywise
   absolute value (`absEntrywise`), strictly column diagonally balanced dominance
   (`IsStrictlyColDiagBalancedDominant`), and positive diagonally balanced dominance
   (`IsPosDiagBalancedDominant`), together with principal submatrices (`principalSubmatrix`).
2. **Block-partitioned non-square structures and squared matrices**: the partition equivalence
   `blockEquiv`, block-diagonal feedback gain matrices (`IsBlockDiag`, `blockDiagMatrix`,
   `blockDiagOnes`), active-channel admissibility (`IsActiveChannels`), $m$-order squared matrices
   (`squaredMatrix`), non-square individual/simultaneous Volterra–Lyapunov stability
   (`IsIndividualVolterraLyapunovStable`, `IsSimultaneousVolterraLyapunovStable`), simultaneous
   positive diagonally balanced dominance (`IsSimultaneousPosDiagBalancedDominant`), and
   Conjecture 1 (`IndividualVolterraLyapunovConjecture`).
3. **Closed-loop state-space integral feedback objects**: steady-state gain `steadyStateGain` and
   closed-loop matrix `closedLoopPlant` for decentralized unconditional stabilization.

## Main declarations

* `Papers.«arxiv-2401.00367».IsPosStable`, `Papers.«arxiv-2401.00367».IsDStable`,
  `Papers.«arxiv-2401.00367».IsVolterraLyapunovStable`.
* `Papers.«arxiv-2401.00367».absEntrywise`,
  `Papers.«arxiv-2401.00367».IsStrictlyColDiagBalancedDominant`,
  `Papers.«arxiv-2401.00367».IsPosDiagBalancedDominant`.
* `Papers.«arxiv-2401.00367».principalSubmatrix`, `Papers.«arxiv-2401.00367».blockEquiv`,
  `Papers.«arxiv-2401.00367».IsBlockDiag`, `Papers.«arxiv-2401.00367».blockDiagMatrix`,
  `Papers.«arxiv-2401.00367».blockDiagOnes`, `Papers.«arxiv-2401.00367».IsActiveChannels`,
  `Papers.«arxiv-2401.00367».squaredMatrix`.
* `Papers.«arxiv-2401.00367».IsIndividualVolterraLyapunovStable`,
  `Papers.«arxiv-2401.00367».IsSimultaneousVolterraLyapunovStable`,
  `Papers.«arxiv-2401.00367».IsSimultaneousPosDiagBalancedDominant`,
  `Papers.«arxiv-2401.00367».IndividualVolterraLyapunovConjecture`.
* `Papers.«arxiv-2401.00367».steadyStateGain`, `Papers.«arxiv-2401.00367».closedLoopPlant`.

## Source correspondence

* `VO2.tex`: Equations `(2)`–`(4)`, Definitions `1`–`7` (`VO2.tex:212–271`), Theorem `1`
  (`VO2.tex:149–158`), and Conjecture `1` (`VO2.tex:459–468`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2401_00367

/-! ### 1. Square Matrix Stability Classes and Principal Submatrices -/

section SquareDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is **positive stable** if every complex root of its
characteristic polynomial has strictly positive real part. Equivalently, `-M` is Hurwitz stable. -/
@[expose] def IsPosStable (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re

/-- Definitional unfolding of `IsPosStable`. -/
theorem isPosStable_def (M : Matrix ι ι ℝ) :
    IsPosStable M = (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re) := rfl

/-- Characterization of `IsPosStable`. -/
@[simp, grind =]
theorem isPosStable_iff {M : Matrix ι ι ℝ} :
    IsPosStable M ↔ ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re := Iff.rfl

/-- Positive stability of `M` is equivalent to Hurwitz stability of `-M`. -/
theorem isPosStable_iff_isHurwitzStable_neg (M : Matrix ι ι ℝ) :
    IsPosStable M ↔ (-M).IsHurwitzStable := by
  have hmap : (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp
  have haeval (z : ℂ) :
      Polynomial.aeval z (-M).charpoly = 0 ↔
        ∃ v : ι → ℂ, v ≠ 0 ∧ ((-M).map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have hae :
        Polynomial.aeval z (-M).charpoly = ((-M).map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [hae, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  have haevalM (z : ℂ) :
      Polynomial.aeval z M.charpoly = 0 ↔
        ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have hae : Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [hae, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro hM z v hv hmv
    have hmv' : (M.map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      rw [hmap, Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hmv
      simpa using hmv
    have hre : 0 < (-z).re := hM (-z) ((haevalM (-z)).2 ⟨v, hv, hmv'⟩)
    simpa using hre
  · intro hH z hz
    obtain ⟨v, hv, hmv⟩ := (haevalM z).1 hz
    have hmv' : ((-M).map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      rw [hmap, Matrix.neg_mulVec, hmv, neg_smul]
    have hre : (-z).re < 0 := hH (-z) v hv hmv'
    simpa using hre

/-- Eigenvector characterization of `IsPosStable`: every complex eigenpair `(z, v)` with `v ≠ 0`
satisfies `0 < z.re`. -/
theorem isPosStable_iff_forall_eigenvector (M : Matrix ι ι ℝ) :
    IsPosStable M ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → 0 < z.re := by
  rw [isPosStable_iff_isHurwitzStable_neg, Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro hH z v hv hmv
    have hmv' : ((-M).map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      have hmap : (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by
        ext i j; simp
      rw [hmap, Matrix.neg_mulVec, hmv, neg_smul]
    have hre : (-z).re < 0 := hH (-z) v hv hmv'
    simpa using hre
  · intro hM z v hv hmv
    have hmv' : (M.map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      have hmap : (-M).map (algebraMap ℝ ℂ) = -(M.map (algebraMap ℝ ℂ)) := by
        ext i j; simp
      rw [hmap, Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hmv
      simpa using hmv
    have hre : 0 < (-z).re := hM (-z) v hv hmv'
    simpa using hre

/-- A positive-stable real matrix has `0` outside its spectrum and is therefore invertible. -/
theorem IsPosStable.det_ne_zero {M : Matrix ι ι ℝ} (hM : IsPosStable M) : M.det ≠ 0 := by
  intro hdet
  have hzero : Polynomial.aeval (0 : ℂ) M.charpoly = 0 := by
    have hae : Polynomial.aeval (0 : ℂ) M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    have hmap : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
    rw [hae, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hmap, hdet, map_zero,
      mul_zero]
  have hpos := hM 0 hzero
  simp at hpos

/-- Product commutation invariance of positive stability: `A * B` is positive stable iff `B * A`
is positive stable. -/
theorem isPosStable_mul_comm (A B : Matrix ι ι ℝ) :
    IsPosStable (A * B) ↔ IsPosStable (B * A) := by
  simp only [isPosStable_iff, Matrix.charpoly_mul_comm A B]

/-- Similarity along a permutation equivalence `e : ι' ≃ ι` preserves positive stability. -/
theorem isPosStable_submatrix_equiv_iff {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (M : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    IsPosStable (M.submatrix e e) ↔ IsPosStable M := by
  have hchar : (M.submatrix e e).charpoly = M.charpoly := by
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex e.symm M
  simp only [isPosStable_iff, hchar]

/-- A real square matrix `A` is **D-stable** if `diagonal d * A` is positive stable for every
strictly positive diagonal scaling `d : ι → ℝ`. -/
@[expose] def IsDStable (A : Matrix ι ι ℝ) : Prop :=
  ∀ d : ι → ℝ, (∀ i, 0 < d i) → IsPosStable (Matrix.diagonal d * A)

/-- Definitional unfolding of `IsDStable`. -/
theorem isDStable_def (A : Matrix ι ι ℝ) :
    IsDStable A = (∀ d : ι → ℝ, (∀ i, 0 < d i) → IsPosStable (Matrix.diagonal d * A)) := rfl

/-- Characterization of `IsDStable`. -/
@[simp, grind =]
theorem isDStable_iff {A : Matrix ι ι ℝ} :
    IsDStable A ↔ ∀ d : ι → ℝ, (∀ i, 0 < d i) → IsPosStable (Matrix.diagonal d * A) := Iff.rfl

/-- Every D-stable matrix is positive stable (taking `d = 1`). -/
theorem IsDStable.isPosStable {A : Matrix ι ι ℝ} (hA : IsDStable A) : IsPosStable A := by
  simpa [Matrix.diagonal_one, Matrix.one_mul] using hA (fun _ ↦ 1) (fun _ ↦ one_pos)

/-- Right diagonal scaling form of D-stability: `A * diagonal d` is positive stable for every
positive `d`. -/
theorem IsDStable.isPosStable_mul_diagonal {A : Matrix ι ι ℝ} (hA : IsDStable A)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : IsPosStable (A * Matrix.diagonal d) :=
  (isPosStable_mul_comm (Matrix.diagonal d) A).1 (hA d hd)

/-- A real square matrix `A` is **Volterra–Lyapunov stable** if there exists a strictly positive
diagonal matrix `diagonal d` (`∀ i, 0 < d i`) such that `A * diagonal d + diagonal d * Aᵀ` is
positive definite. -/
@[expose] def IsVolterraLyapunovStable (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).PosDef

/-- Definitional unfolding of `IsVolterraLyapunovStable`. -/
theorem isVolterraLyapunovStable_def (A : Matrix ι ι ℝ) :
    IsVolterraLyapunovStable A =
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).PosDef) :=
  rfl

/-- Characterization of `IsVolterraLyapunovStable`. -/
@[simp, grind =]
theorem isVolterraLyapunovStable_iff {A : Matrix ι ι ℝ} :
    IsVolterraLyapunovStable A ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ).PosDef :=
  Iff.rfl

/-- Entrywise absolute value of a real matrix `A : Matrix m n ℝ`. -/
@[expose] def absEntrywise {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ |A i j|

/-- Entrywise evaluation of `absEntrywise`. -/
@[simp, grind =]
theorem absEntrywise_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    absEntrywise A i j = |A i j| := rfl

/-- A real square matrix `A` is **strictly column diagonally balanced dominant** if there exists a
positive diagonal scaling `d` (`∀ i, 0 < d i`) such that
`absEntrywise (A * diagonal d) + absEntrywise (diagonal d * Aᵀ)` is strictly column diagonally
dominant. -/
@[expose] def IsStrictlyColDiagBalancedDominant (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
    (absEntrywise (A * Matrix.diagonal d) +
      absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant

/-- Definitional unfolding of `IsStrictlyColDiagBalancedDominant`. -/
theorem isStrictlyColDiagBalancedDominant_def (A : Matrix ι ι ℝ) :
    IsStrictlyColDiagBalancedDominant A =
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
        (absEntrywise (A * Matrix.diagonal d) +
          absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant) := rfl

/-- Characterization of `IsStrictlyColDiagBalancedDominant`. -/
@[simp, grind =]
theorem isStrictlyColDiagBalancedDominant_iff {A : Matrix ι ι ℝ} :
    IsStrictlyColDiagBalancedDominant A ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
        (absEntrywise (A * Matrix.diagonal d) +
          absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant := Iff.rfl

/-- A real square matrix `A` is **positive diagonally balanced dominant** if there exists a
positive diagonal scaling `d` (`∀ i, 0 < d i`) such that
`absEntrywise (A * diagonal d) + absEntrywise (diagonal d * Aᵀ)` is strictly column diagonally
dominant and every diagonal entry of `A * diagonal d + diagonal d * Aᵀ` is strictly positive. -/
@[expose] def IsPosDiagBalancedDominant (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
    (absEntrywise (A * Matrix.diagonal d) +
      absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant ∧
    ∀ i, 0 < (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ) i i

/-- Definitional unfolding of `IsPosDiagBalancedDominant`. -/
theorem isPosDiagBalancedDominant_def (A : Matrix ι ι ℝ) :
    IsPosDiagBalancedDominant A =
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
        (absEntrywise (A * Matrix.diagonal d) +
          absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant ∧
        ∀ i, 0 < (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ) i i) := rfl

/-- Characterization of `IsPosDiagBalancedDominant`. -/
@[simp, grind =]
theorem isPosDiagBalancedDominant_iff {A : Matrix ι ι ℝ} :
    IsPosDiagBalancedDominant A ↔
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
        (absEntrywise (A * Matrix.diagonal d) +
          absEntrywise (Matrix.diagonal d * Aᵀ)).IsStrictlyColDiagDominant ∧
        ∀ i, 0 < (A * Matrix.diagonal d + Matrix.diagonal d * Aᵀ) i i) := Iff.rfl

end SquareDefs

section PrincipalSubmatrix

variable {ι : Type*}

/-- The principal submatrix `[M]_J` indexed by `J : Finset ι`. -/
@[expose] def principalSubmatrix {R : Type*} (M : Matrix ι ι R) (J : Finset ι) : Matrix J J R :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `principalSubmatrix`. -/
theorem principalSubmatrix_def {R : Type*} (M : Matrix ι ι R) (J : Finset ι) :
    principalSubmatrix M J = M.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply {R : Type*} (M : Matrix ι ι R) (J : Finset ι) (i j : J) :
    principalSubmatrix M J i j = M i.1 j.1 := rfl

/-- Transposition commutes with `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_transpose {R : Type*} (M : Matrix ι ι R) (J : Finset ι) :
    (principalSubmatrix M J)ᵀ = principalSubmatrix Mᵀ J := rfl

/-- Addition commutes with `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_add {R : Type*} [Add R] (M N : Matrix ι ι R) (J : Finset ι) :
    principalSubmatrix (M + N) J = principalSubmatrix M J + principalSubmatrix N J := rfl

/-- Right multiplication by a diagonal matrix restricts cleanly to principal submatrices. -/
theorem principalSubmatrix_mul_diagonal [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (d : ι → R) (J : Finset ι) :
    principalSubmatrix (M * Matrix.diagonal d) J =
      principalSubmatrix M J * Matrix.diagonal (d ∘ Subtype.val) := by
  ext i j
  simp [principalSubmatrix]

/-- Left multiplication by a diagonal matrix restricts cleanly to principal submatrices. -/
theorem principalSubmatrix_diagonal_mul [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (d : ι → R) (M : Matrix ι ι R) (J : Finset ι) :
    principalSubmatrix (Matrix.diagonal d * M) J =
      Matrix.diagonal (d ∘ Subtype.val) * principalSubmatrix M J := by
  ext i j
  simp [principalSubmatrix]

end PrincipalSubmatrix

/-! ### 2. Non-Square Block Partition, Squared Matrices, and Stability Classes -/

section NonSquareDefs

/-- Canonical bijection identifying the dependent sum of `m` blocks of sizes `p i` (`∑ i, p i = n`)
with `Fin n`. -/
@[expose] def blockEquiv {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n) :
    (Σ i : Fin m, Fin (p i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hsum)

/-- Block-diagonal gain matrix `K : Matrix (Fin n) (Fin m) ℝ` determined by channel weights
`k i r` inside each input group `i : Fin m`, `r : Fin (p i)`. -/
@[expose] def blockDiagMatrix {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (k : ∀ i : Fin m, Fin (p i) → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun row col ↦
    let idx := (blockEquiv p hsum).symm row
    if idx.1 = col then k idx.1 idx.2 else 0

/-- Diagonal-block evaluation of `blockDiagMatrix`. -/
@[simp, grind =]
theorem blockDiagMatrix_apply_self {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (k : ∀ i : Fin m, Fin (p i) → ℝ) (i : Fin m) (r : Fin (p i)) :
    blockDiagMatrix p hsum k (blockEquiv p hsum ⟨i, r⟩) i = k i r := by
  dsimp [blockDiagMatrix]
  rw [Equiv.symm_apply_apply]
  simp

/-- Off-diagonal-block vanishing of `blockDiagMatrix`. -/
@[simp]
theorem blockDiagMatrix_apply_ne {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (k : ∀ i : Fin m, Fin (p i) → ℝ) {i c : Fin m} (r : Fin (p i)) (hic : i ≠ c) :
    blockDiagMatrix p hsum k (blockEquiv p hsum ⟨i, r⟩) c = 0 := by
  simp [blockDiagMatrix, hic]

/-- Predicate expressing that `K : Matrix (Fin n) (Fin m) ℝ` has the block-diagonal structure
associated with partition `p` (`∑ i, p i = n`), i.e., all entries outside the `i`-th row block
in column `i` vanish. -/
@[expose] def IsBlockDiag {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0

/-- Definitional unfolding of `IsBlockDiag`. -/
theorem isBlockDiag_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    IsBlockDiag p hsum K =
      (∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0) := rfl

/-- Characterization of `IsBlockDiag`. -/
@[simp, grind =]
theorem isBlockDiag_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (K : Matrix (Fin n) (Fin m) ℝ) :
    IsBlockDiag p hsum K ↔
      ∀ (i c : Fin m) (r : Fin (p i)), i ≠ c → K (blockEquiv p hsum ⟨i, r⟩) c = 0 := Iff.rfl

/-- Every `blockDiagMatrix` satisfies `IsBlockDiag`. -/
theorem isBlockDiag_blockDiagMatrix {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (k : ∀ i : Fin m, Fin (p i) → ℝ) : IsBlockDiag p hsum (blockDiagMatrix p hsum k) := by
  intro i c r hic
  simp [hic]

/-- Column expansion formula for `A * Matrix.diagonal E * blockDiagMatrix p hsum k`: column `c`
is the weighted sum `∑ r : Fin (p c), (E (blockEquiv p hsum ⟨c, r⟩) * k c r) * A _ ⟨c, r⟩`. -/
theorem mul_diagonal_mul_blockDiagMatrix_apply {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (k : ∀ i : Fin m, Fin (p i) → ℝ)
    (row col : Fin m) :
    (A * Matrix.diagonal E * blockDiagMatrix p hsum k) row col =
      ∑ r : Fin (p col),
        E (blockEquiv p hsum ⟨col, r⟩) * k col r * A row (blockEquiv p hsum ⟨col, r⟩) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (blockEquiv p hsum)]
  rw [Fintype.sum_sigma]
  have hterm (i : Fin m) :
      ∑ r : Fin (p i),
          A row (blockEquiv p hsum ⟨i, r⟩) *
            (Matrix.diagonal E * blockDiagMatrix p hsum k) (blockEquiv p hsum ⟨i, r⟩) col =
        if i = col then
          ∑ r : Fin (p col),
            E (blockEquiv p hsum ⟨col, r⟩) * k col r * A row (blockEquiv p hsum ⟨col, r⟩)
        else 0 := by
    split_ifs with h
    · subst h
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Matrix.diagonal_mul]
      ring
    · refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [Matrix.diagonal_mul, h]
  simp_rw [hterm]
  simp

/-- Uniform all-ones block-diagonal gain matrix `K` with `k i r = 1`. -/
@[expose] def blockDiagOnes {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n) :
    Matrix (Fin n) (Fin m) ℝ :=
  blockDiagMatrix p hsum fun _ _ ↦ 1

/-- `blockDiagOnes` satisfies `IsBlockDiag`. -/
theorem isBlockDiag_blockDiagOnes {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n) :
    IsBlockDiag p hsum (blockDiagOnes p hsum) :=
  isBlockDiag_blockDiagMatrix p hsum _

/-- `blockDiagOnes` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_blockDiagOnes {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n) :
    (blockDiagOnes p hsum).IsEntrywiseNonneg := by
  intro row col
  unfold blockDiagOnes blockDiagMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

/-- Column expansion for `A * Matrix.diagonal E * blockDiagOnes p hsum`. -/
theorem mul_diagonal_mul_blockDiagOnes_apply {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (row col : Fin m) :
    (A * Matrix.diagonal E * blockDiagOnes p hsum) row col =
      ∑ r : Fin (p col),
        E (blockEquiv p hsum ⟨col, r⟩) * A row (blockEquiv p hsum ⟨col, r⟩) := by
  simp [blockDiagOnes, mul_diagonal_mul_blockDiagMatrix_apply]

/-- Active-channel condition for a diagonal gain vector `E : Fin n → ℝ` and loop subset
`J : Finset (Fin m)`: `J` is nonempty, and every active output group `i ∈ J` has at least one
input channel `r : Fin (p i)` with strictly positive gain `0 < E (blockEquiv p hsum ⟨i, r⟩)`. -/
@[expose] def IsActiveChannels {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (E : Fin n → ℝ) (J : Finset (Fin m)) : Prop :=
  J.Nonempty ∧ ∀ i ∈ J, ∃ r : Fin (p i), 0 < E (blockEquiv p hsum ⟨i, r⟩)

/-- Definitional unfolding of `IsActiveChannels`. -/
theorem isActiveChannels_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (E : Fin n → ℝ) (J : Finset (Fin m)) :
    IsActiveChannels p hsum E J =
      (J.Nonempty ∧ ∀ i ∈ J, ∃ r : Fin (p i), 0 < E (blockEquiv p hsum ⟨i, r⟩)) := rfl

/-- Characterization of `IsActiveChannels`. -/
@[simp, grind =]
theorem isActiveChannels_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (E : Fin n → ℝ) (J : Finset (Fin m)) :
    IsActiveChannels p hsum E J ↔
      J.Nonempty ∧ ∀ i ∈ J, ∃ r : Fin (p i), 0 < E (blockEquiv p hsum ⟨i, r⟩) := Iff.rfl

/-- An $m$-order **squared matrix** `[A]^m_ζ` of `A : Matrix (Fin m) (Fin n) ℝ`, obtained by
selecting one column `ζ c : Fin (p c)` from each input group `c : Fin m`. -/
@[expose] def squaredMatrix {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (ζ : ∀ i : Fin m, Fin (p i)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun row col ↦ A row (blockEquiv p hsum ⟨col, ζ col⟩)

/-- Definitional unfolding of `squaredMatrix`. -/
theorem squaredMatrix_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (ζ : ∀ i : Fin m, Fin (p i)) :
    squaredMatrix p hsum A ζ =
      Matrix.of fun row col ↦ A row (blockEquiv p hsum ⟨col, ζ col⟩) := rfl

/-- Entrywise evaluation of `squaredMatrix`. -/
@[simp, grind =]
theorem squaredMatrix_apply {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (ζ : ∀ i : Fin m, Fin (p i)) (row col : Fin m) :
    squaredMatrix p hsum A ζ row col = A row (blockEquiv p hsum ⟨col, ζ col⟩) := rfl

/-- A real non-square matrix `A : Matrix (Fin m) (Fin n) ℝ` is **individual Volterra–Lyapunov
stable** if every $m$-order squared matrix `squaredMatrix p hsum A ζ` admits an individual
positive diagonal Lyapunov matrix `D_ζ > 0`. -/
@[expose] def IsIndividualVolterraLyapunovStable {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ ζ : ∀ i : Fin m, Fin (p i), IsVolterraLyapunovStable (squaredMatrix p hsum A ζ)

/-- Definitional unfolding of `IsIndividualVolterraLyapunovStable`. -/
theorem isIndividualVolterraLyapunovStable_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsIndividualVolterraLyapunovStable p hsum A =
      (∀ ζ : ∀ i : Fin m, Fin (p i), IsVolterraLyapunovStable (squaredMatrix p hsum A ζ)) := rfl

/-- Characterization of `IsIndividualVolterraLyapunovStable`. -/
@[simp, grind =]
theorem isIndividualVolterraLyapunovStable_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsIndividualVolterraLyapunovStable p hsum A ↔
      ∀ ζ : ∀ i : Fin m, Fin (p i), IsVolterraLyapunovStable (squaredMatrix p hsum A ζ) := Iff.rfl

/-- A real non-square matrix `A : Matrix (Fin m) (Fin n) ℝ` is **simultaneous Volterra–Lyapunov
stable** if a single positive diagonal matrix `diagonal d` (`∀ i, 0 < d i`) witnesses
Volterra–Lyapunov stability across all $m$-order squared matrices `squaredMatrix p hsum A ζ`. -/
@[expose]
def IsSimultaneousVolterraLyapunovStable {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
    ∀ ζ : ∀ i : Fin m, Fin (p i),
      (squaredMatrix p hsum A ζ * Matrix.diagonal d +
        Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ).PosDef

/-- Definitional unfolding of `IsSimultaneousVolterraLyapunovStable`. -/
theorem isSimultaneousVolterraLyapunovStable_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSimultaneousVolterraLyapunovStable p hsum A =
      (∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
        ∀ ζ : ∀ i : Fin m, Fin (p i),
          (squaredMatrix p hsum A ζ * Matrix.diagonal d +
            Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ).PosDef) := rfl

/-- Characterization of `IsSimultaneousVolterraLyapunovStable`. -/
@[simp, grind =]
theorem isSimultaneousVolterraLyapunovStable_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSimultaneousVolterraLyapunovStable p hsum A ↔
      ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
        ∀ ζ : ∀ i : Fin m, Fin (p i),
          (squaredMatrix p hsum A ζ * Matrix.diagonal d +
            Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ).PosDef := Iff.rfl

/-- Every simultaneous Volterra–Lyapunov stable non-square matrix is individual Volterra–Lyapunov
stable. -/
theorem IsSimultaneousVolterraLyapunovStable.isIndividualVolterraLyapunovStable
    {m n : ℕ} {p : Fin m → ℕ} {hsum : ∑ i, p i = n} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : IsSimultaneousVolterraLyapunovStable p hsum A) :
    IsIndividualVolterraLyapunovStable p hsum A := by
  obtain ⟨d, hd, hpos⟩ := h
  exact fun ζ ↦ ⟨d, hd, hpos ζ⟩

/-- A real non-square matrix `A : Matrix (Fin m) (Fin n) ℝ` is **simultaneous positive diagonally
balanced dominant** if there exists a common positive diagonal scaling `d : Fin m → ℝ` such that
every `squaredMatrix p hsum A ζ * diagonal d + diagonal d * (squaredMatrix p hsum A ζ)ᵀ` is strictly
column diagonally dominant with strictly positive diagonal entries. -/
@[expose]
def IsSimultaneousPosDiagBalancedDominant {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
    ∀ ζ : ∀ i : Fin m, Fin (p i),
      let S := squaredMatrix p hsum A ζ * Matrix.diagonal d +
        Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ
      S.IsStrictlyColDiagDominant ∧ ∀ i, 0 < S i i

/-- Definitional unfolding of `IsSimultaneousPosDiagBalancedDominant`. -/
theorem isSimultaneousPosDiagBalancedDominant_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSimultaneousPosDiagBalancedDominant p hsum A =
      (∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
        ∀ ζ : ∀ i : Fin m, Fin (p i),
          let S := squaredMatrix p hsum A ζ * Matrix.diagonal d +
            Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ
          S.IsStrictlyColDiagDominant ∧ ∀ i, 0 < S i i) := rfl

/-- Characterization of `IsSimultaneousPosDiagBalancedDominant`. -/
@[simp, grind =]
theorem isSimultaneousPosDiagBalancedDominant_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSimultaneousPosDiagBalancedDominant p hsum A ↔
      ∃ d : Fin m → ℝ, (∀ i, 0 < d i) ∧
        ∀ ζ : ∀ i : Fin m, Fin (p i),
          let S := squaredMatrix p hsum A ζ * Matrix.diagonal d +
            Matrix.diagonal d * (squaredMatrix p hsum A ζ)ᵀ
          S.IsStrictlyColDiagDominant ∧ ∀ i, 0 < S i i := Iff.rfl

/-- **Non-square D-stability-like condition** of a real matrix `A` with respect to block-diagonal
gain `K` (and partition `p`): for every nonnegative diagonal matrix `E` and every active nonempty
channel subset `J`, the principal submatrix `[A * diagonal E * K]_J` is positive stable. -/
@[expose] def IsNonSquareDStable {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsBlockDiag p hsum K ∧ K.IsEntrywiseNonneg ∧
    ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
      ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
        IsPosStable (principalSubmatrix (A * Matrix.diagonal E * K) J)

/-- Definitional unfolding of `IsNonSquareDStable`. -/
theorem isNonSquareDStable_def {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) :
    IsNonSquareDStable p hsum A K =
      (IsBlockDiag p hsum K ∧ K.IsEntrywiseNonneg ∧
        ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
          ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
            IsPosStable (principalSubmatrix (A * Matrix.diagonal E * K) J)) := rfl

/-- Characterization of `IsNonSquareDStable`. -/
@[simp, grind =]
theorem isNonSquareDStable_iff {m n : ℕ} (p : Fin m → ℕ) (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ) :
    IsNonSquareDStable p hsum A K ↔
      (IsBlockDiag p hsum K ∧ K.IsEntrywiseNonneg ∧
        ∀ (E : Fin n → ℝ), (∀ r, 0 ≤ E r) →
          ∀ (J : Finset (Fin m)), IsActiveChannels p hsum E J →
            IsPosStable (principalSubmatrix (A * Matrix.diagonal E * K) J)) := Iff.rfl

/-- **Conjecture 1** (`arXiv:2401.00367`): whether every individual Volterra–Lyapunov stable
non-square real matrix admits a block-diagonal gain matrix `K` satisfying the non-square
D-stability-like condition. -/
@[expose] def IndividualVolterraLyapunovConjecture : Prop :=
  ∀ {m n : ℕ} (p : Fin m → ℕ), (∀ i, 0 < p i) → ∀ (hsum : ∑ i, p i = n)
    (A : Matrix (Fin m) (Fin n) ℝ),
    IsIndividualVolterraLyapunovStable p hsum A →
      ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K

/-- Definitional unfolding of `IndividualVolterraLyapunovConjecture`. -/
theorem individualVolterraLyapunovConjecture_def :
    IndividualVolterraLyapunovConjecture =
      (∀ {m n : ℕ} (p : Fin m → ℕ), (∀ i, 0 < p i) → ∀ (hsum : ∑ i, p i = n)
        (A : Matrix (Fin m) (Fin n) ℝ),
        IsIndividualVolterraLyapunovStable p hsum A →
          ∃ K : Matrix (Fin n) (Fin m) ℝ, IsNonSquareDStable p hsum A K) := rfl

end NonSquareDefs

/-! ### 3. State-Space Transfer Gain and Integral-Feedback Closed-Loop Matrix -/

section StateSpaceDefs

/-- Steady-state transfer gain matrix `A = H(0) = D - C * F⁻¹ * G` of a proper finite-dimensional
linear time-invariant plant `(F, G, C, D)`. -/
@[expose] noncomputable def steadyStateGain {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  D - C * F⁻¹ * G

/-- Definitional unfolding of `steadyStateGain`. -/
theorem steadyStateGain_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    steadyStateGain F G C D = D - C * F⁻¹ * G := rfl

/-- Closed-loop state matrix `M(ε)` of the plant `(F, G, C, D)` coupled to distributed negative
integral feedback `z_J' = ε • y_J`, `u = -(E K)_J z_J` on active loop channels `J : Finset (Fin m)`
with scalar integral gain `ε : ℝ`. -/
@[expose] def closedLoopPlant {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (J : Finset (Fin m)) (ε : ℝ) : Matrix (ι ⊕ J) (ι ⊕ J) ℝ :=
  let ekJ : Matrix (Fin n) J ℝ := (Matrix.diagonal E * K).submatrix id Subtype.val
  let cJ : Matrix J ι ℝ := C.submatrix Subtype.val id
  let dJ : Matrix J (Fin n) ℝ := D.submatrix Subtype.val id
  Matrix.fromBlocks F (-(G * ekJ)) (ε • cJ) (-(ε • (dJ * ekJ)))

/-- Definitional unfolding of `closedLoopPlant`. -/
theorem closedLoopPlant_def {ι : Type*} {m n : ℕ}
    (F : Matrix ι ι ℝ) (G : Matrix ι (Fin n) ℝ) (C : Matrix (Fin m) ι ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) (E : Fin n → ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (J : Finset (Fin m)) (ε : ℝ) :
    closedLoopPlant F G C D E K J ε =
      Matrix.fromBlocks F (-(G * (Matrix.diagonal E * K).submatrix id Subtype.val))
        (ε • C.submatrix Subtype.val id)
        (-(ε • (D.submatrix Subtype.val id *
          (Matrix.diagonal E * K).submatrix id Subtype.val))) := rfl

end StateSpaceDefs

end Papers.arxiv_2401_00367
