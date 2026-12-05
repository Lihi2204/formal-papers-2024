module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17671.TypeOneAndShifts
public import Papers.arxiv_2411_17671.TypeTwoSwap

/-!
# Downward and Upward Pole-Chasing Cascades and Multishift Top Pole Insertion

This module formalizes under standard Lean axioms the downward and upward Type II pole-chasing
cascades, their induced cyclic pole permutations, the lower-right `m × m` corner subpencil for
multishift selection, and inductive multishift top pole insertion for the rational QR (RQR) and RQZ
algorithms of Camps, Mach, Vandebril, and Watkins (`arXiv:2411.17671`).

## Main declarations

* `Papers.arxiv_2411_17671.chasePolePerm`: cyclic permutation of `Fin (n + 1)` induced by `m ≤ n`
  adjacent pole swaps `0 ↔ 1`, `1 ↔ 2`, ..., `(m - 1) ↔ m`, together with explicit evaluation and
  inverse formulas (`0 ↦ Fin.last n` and `k.succ ↦ k.castSucc` at `m = n`).
* `Papers.arxiv_2411_17671.PoleChaseResult`, `Papers.arxiv_2411_17671.chasePoleSteps`,
  `Papers.arxiv_2411_17671.chasePoleDown`: multi-step downward Type II pole-chasing cascade over
  `m ≤ n` swaps and full top-to-bottom sweep `m = n` on `(n + 2) × (n + 2)` pencils
  `(A, U.toMatrix)`, with cumulative unitary multipliers `(Q, Z)`, unconditional unitary pencil
  equivalence and spectral conservation, invariance of `Pi.single 0 1` under `Q` and `Qᴴ`, upper
  Hessenberg and `IsUnitaryHessenbergPencil` preservation, and exact permutation of regular,
  homogeneous, projective, and finite subdiagonal poles along `chasePolePerm`.
* `Papers.arxiv_2411_17671.chasePoleUpSteps`: upward Type II pole-chasing cascade over `m ≤ n`
  adjacent swaps at `k = m - 1, ..., 0`, permuting subdiagonal regularity and projective/finite
  poles along `(chasePolePerm n m hm).symm`.
* `Papers.arxiv_2411_17671.botRightSubmatrix`, `Papers.arxiv_2411_17671.insertTopPoles`:
  lower-right `m × m` principal submatrix extraction (`m ≤ n`) for multishift subpencil selection,
  and inductive multishift top pole insertion placing `m ≤ n + 1` shifts `ρ : Fin m → 𝕜` as the
  first `m` projective and finite poles of any unreduced Hessenberg-triangular pencil via moves of
  Types I and II.

## Source correspondence

* `rqr.tex`, Section 3 (`\label{sec:rqr}`, lines 555–572):
  `chasePolePerm`, `PoleChaseResult`, `chasePoleSteps`, `chasePoleDown`, unitary equivalence,
  first-column invariance `Q e₁ = e₁`, Hessenberg preservation, and cyclic pole permutation.
* `rqr.tex`, Section 3 (lines 573–585):
  `botRightSubmatrix`, `chasePoleUpSteps`, `insertTopPoles`, and
  `insertTopPoles_hessenbergTriangular_spec` (lower-right `m × m` corner subpencil and multishift
  top pole insertion via moves of Types I and II).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Induced Pole-Chasing Permutations (`chasePolePerm`) -/

section PoleChasePerm

/-- Cyclic permutation of `Fin (n + 1)` induced by `m ≤ n` adjacent pole swaps
`0 ↔ 1`, `1 ↔ 2`, ..., `(m - 1) ↔ m`: after `m` swaps, position `⟨m, _⟩` holds the pole originally
at `0`, each position `p` with `(p : ℕ) < m` holds the pole originally at `⟨(p : ℕ) + 1, _⟩`, and
each position `p` with `m < (p : ℕ)` is unchanged. -/
def chasePolePerm (n : ℕ) : ∀ m : ℕ, m ≤ n → Equiv.Perm (Fin (n + 1))
  | 0, _ => Equiv.refl (Fin (n + 1))
  | m + 1, hm =>
    (Equiv.swap (⟨m, hm⟩ : Fin n).castSucc (⟨m, hm⟩ : Fin n).succ).trans
      (chasePolePerm n m (Nat.le_of_succ_le hm))

/-- At `m = 0`, `chasePolePerm` is the identity permutation. -/
@[simp, grind =]
theorem chasePolePerm_zero (n : ℕ) (h0 : 0 ≤ n) :
    chasePolePerm n 0 h0 = Equiv.refl (Fin (n + 1)) := rfl

/-- Step recursion for `chasePolePerm` at `m + 1`. -/
theorem chasePolePerm_succ (n m : ℕ) (hm : m + 1 ≤ n) :
    chasePolePerm n (m + 1) hm =
      (Equiv.swap (⟨m, hm⟩ : Fin n).castSucc (⟨m, hm⟩ : Fin n).succ).trans
        (chasePolePerm n m (Nat.le_of_succ_le hm)) := rfl

/-- For `m < (p : ℕ)`, `chasePolePerm n m hm` fixes `p`. -/
theorem chasePolePerm_apply_of_gt {n m : ℕ} (hm : m ≤ n) {p : Fin (n + 1)} (hp : m < (p : ℕ)) :
    chasePolePerm n m hm p = p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chasePolePerm_succ, Equiv.trans_apply]
    have hne1 : p ≠ (⟨m, hm⟩ : Fin n).castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne2 : p ≠ (⟨m, hm⟩ : Fin n).succ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact ih (Nat.le_of_succ_le hm) (Nat.lt_of_succ_lt hp)

/-- Position `⟨m, _⟩` after `m` swaps holds the pole originally at `0`. -/
theorem chasePolePerm_apply_eq (n m : ℕ) (hm : m ≤ n) :
    chasePolePerm n m hm ⟨m, Nat.lt_succ_of_le hm⟩ = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chasePolePerm_succ, Equiv.trans_apply]
    have hs : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = (⟨m, hm⟩ : Fin n).succ := rfl
    rw [hs, Equiv.swap_apply_right]
    exact ih (Nat.le_of_succ_le hm)

/-- Each position `p` with `(p : ℕ) < m` holds the pole originally at `⟨(p : ℕ) + 1, _⟩`. -/
theorem chasePolePerm_apply_of_lt {n m : ℕ} (hm : m ≤ n) {p : Fin (n + 1)} (hp : (p : ℕ) < m) :
    chasePolePerm n m hm p = ⟨(p : ℕ) + 1, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hpm : (p : ℕ) = m
    · have hp_eq : p = (⟨m, hm⟩ : Fin n).castSucc := Fin.ext hpm
      have hgt : m < ((⟨m, hm⟩ : Fin n).succ : ℕ) := by simp
      have hlhs : chasePolePerm n (m + 1) hm p = (⟨m, hm⟩ : Fin n).succ := by
        rw [chasePolePerm_succ, Equiv.trans_apply, hp_eq, Equiv.swap_apply_left,
          chasePolePerm_apply_of_gt (Nat.le_of_succ_le hm) hgt]
      rw [hlhs]
      ext
      simp [hpm]
    · have hlt : (p : ℕ) < m := by omega
      have hne1 : p ≠ (⟨m, hm⟩ : Fin n).castSucc := by
        intro h; exact hpm (congrArg Fin.val h)
      have hne2 : p ≠ (⟨m, hm⟩ : Fin n).succ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [chasePolePerm_succ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (Nat.le_of_succ_le hm) hlt

/-- `chasePolePerm n m hm` maps `{p | (p : ℕ) ≤ m}` into itself. -/
theorem chasePolePerm_val_le {n m : ℕ} (hm : m ≤ n) {p : Fin (n + 1)} (hp : (p : ℕ) ≤ m) :
    (chasePolePerm n m hm p : ℕ) ≤ m := by
  by_cases hlt : (p : ℕ) < m
  · rw [chasePolePerm_apply_of_lt hm hlt]
    exact Nat.succ_le_of_lt hlt
  · have hpm : (p : ℕ) = m := by omega
    have heq : p = ⟨m, Nat.lt_succ_of_le hm⟩ := Fin.ext hpm
    rw [heq, chasePolePerm_apply_eq]
    exact Nat.zero_le m

/-- After the full sweep `m = n`, each `k.castSucc` (`k : Fin n`) holds the pole originally at
`k.succ`. -/
@[simp, grind =]
theorem chasePolePerm_full_castSucc {n : ℕ} (k : Fin n) :
    chasePolePerm n n le_rfl k.castSucc = k.succ := by
  have hlt : (k.castSucc : ℕ) < n := by simp
  rw [chasePolePerm_apply_of_lt le_rfl hlt]
  ext; simp

/-- After the full sweep `m = n`, `Fin.last n` holds the pole originally at `0`. -/
@[simp, grind =]
theorem chasePolePerm_full_last (n : ℕ) :
    chasePolePerm n n le_rfl (Fin.last n) = 0 :=
  chasePolePerm_apply_eq n n le_rfl

/-- Inverse permutation `(chasePolePerm n m hm).symm` sends `0` to `⟨m, _⟩`. -/
@[simp, grind =]
theorem chasePolePerm_symm_zero (n m : ℕ) (hm : m ≤ n) :
    (chasePolePerm n m hm).symm 0 = ⟨m, Nat.lt_succ_of_le hm⟩ := by
  rw [Equiv.symm_apply_eq, chasePolePerm_apply_eq]

/-- Inverse permutation `(chasePolePerm n m hm).symm` sends `k.succ` (`(k : ℕ) < m`) to
`k.castSucc`. -/
theorem chasePolePerm_symm_succ_of_lt {n m : ℕ} (hm : m ≤ n) {k : Fin n} (hk : (k : ℕ) < m) :
    (chasePolePerm n m hm).symm k.succ = k.castSucc := by
  rw [Equiv.symm_apply_eq, chasePolePerm_apply_of_lt hm (by simpa using hk)]
  ext; simp

/-- Inverse permutation `(chasePolePerm n m hm).symm` fixes `p` when `m < (p : ℕ)`. -/
theorem chasePolePerm_symm_of_gt {n m : ℕ} (hm : m ≤ n) {p : Fin (n + 1)} (hp : m < (p : ℕ)) :
    (chasePolePerm n m hm).symm p = p := by
  rw [Equiv.symm_apply_eq, chasePolePerm_apply_of_gt hm hp]

/-- `(chasePolePerm n m hm).symm` maps `{p | (p : ℕ) ≤ m}` into itself. -/
theorem chasePolePerm_symm_val_le {n m : ℕ} (hm : m ≤ n) {p : Fin (n + 1)} (hp : (p : ℕ) ≤ m) :
    ((chasePolePerm n m hm).symm p : ℕ) ≤ m := by
  cases p using Fin.cases with
  | zero => rw [chasePolePerm_symm_zero]
  | succ k =>
    have hk : (k : ℕ) < m := by simp only [Fin.val_succ] at hp; omega
    rw [chasePolePerm_symm_succ_of_lt hm hk, Fin.val_castSucc]
    exact Nat.le_of_lt hk

end PoleChasePerm

/-! ### 2. Downward Pole-Chasing Cascade (`PoleChaseResult`, `chasePoleSteps`, `chasePoleDown`) -/

section PoleChaseCascade

/-- Output of a multi-step pole-chasing or multishift pole-insertion cascade on an
`(n + 2) × (n + 2)` pencil `(A, U.toMatrix)`, storing the updated matrix `A'`, updated descending
core chain `U'`, and cumulative unitary multipliers `Q` and `Z` such that `A' = Qᴴ * A * Z` and
`U'.toMatrix = Qᴴ * U.toMatrix * Z`. -/
@[ext]
structure PoleChaseResult (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] where
  /-- Updated left pencil matrix `Qᴴ * A * Z`. -/
  A' : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Updated descending core chain satisfying `U'.toMatrix = Qᴴ * U.toMatrix * Z`. -/
  U' : DescendingCores (n + 1) 𝕜
  /-- Cumulative left unitary transformation `Q`. -/
  Q : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜
  /-- Cumulative right unitary transformation `Z`. -/
  Z : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma isCoreAt_succ_mulVec_single_zero {k : Fin n}
    {G : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hG : IsCoreAt k.succ G) :
    G *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  have h01 : (0 : Fin (n + 2)) ≠ k.succ.castSucc := by
    rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm
  have h02 : (0 : Fin (n + 2)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
  ext i
  have hm : (G *ᵥ Pi.single 0 1) i = G i 0 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hm, hG i 0 (Or.inr ⟨h01, h02⟩), Pi.single_apply]

private lemma coreMatrix_succ_mulVec_single_zero (k : Fin n) (c s : 𝕜) :
    coreMatrix k.succ c s *ᵥ Pi.single 0 1 = Pi.single 0 1 :=
  isCoreAt_succ_mulVec_single_zero (isCoreAt_coreMatrix k.succ c s)

private lemma conjTranspose_coreMatrix_succ_mulVec_single_zero (k : Fin n) (c s : 𝕜) :
    (coreMatrix k.succ c s)ᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1 :=
  isCoreAt_succ_mulVec_single_zero (isCoreAt_coreMatrix k.succ c s).conjTranspose

/-- Inductive downward Type II pole-chasing cascade over the first `m ≤ n` swap positions
`k = 0, 1, ..., m - 1`, chasing the pole originally at subdiagonal position `0` down to position
`⟨m, _⟩`. -/
noncomputable def chasePoleSteps (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) : ∀ m : ℕ, m ≤ n → PoleChaseResult n 𝕜
  | 0, _ => { A' := A, U' := U, Q := 1, Z := 1 }
  | m + 1, hm =>
    let prev := chasePoleSteps A U m (Nat.le_of_succ_le hm)
    let k : Fin n := ⟨m, hm⟩
    let sw := typeTwoSwap prev.A' prev.U' k
    { A' := sw.A'
      U' := sw.U'
      Q := prev.Q * coreMatrix k.succ sw.cQ sw.sQ
      Z := prev.Z * coreMatrix k.castSucc sw.cZ sw.sZ }

/-- Full top-to-bottom Type II pole-chasing sweep (`m = n`), chasing the top pole at `0` down to
the bottom position `Fin.last n` while shifting every pole `k.succ` up to `k.castSucc`. -/
noncomputable def chasePoleDown (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) : PoleChaseResult n 𝕜 :=
  chasePoleSteps A U n le_rfl

/-- Base case `m = 0` of `chasePoleSteps`. -/
@[simp, grind =]
theorem chasePoleSteps_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (h0 : 0 ≤ n) :
    chasePoleSteps A U 0 h0 = { A' := A, U' := U, Q := 1, Z := 1 } := rfl

/-- Step recursion for `chasePoleSteps` at `m + 1`. -/
theorem chasePoleSteps_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m + 1 ≤ n) :
    chasePoleSteps A U (m + 1) hm =
      let prev := chasePoleSteps A U m (Nat.le_of_succ_le hm)
      let k : Fin n := ⟨m, hm⟩
      let sw := typeTwoSwap prev.A' prev.U' k
      { A' := sw.A'
        U' := sw.U'
        Q := prev.Q * coreMatrix k.succ sw.cQ sw.sQ
        Z := prev.Z * coreMatrix k.castSucc sw.cZ sw.sZ } := rfl

/-- Definitional unfolding of `chasePoleDown`. -/
theorem chasePoleDown_def (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    chasePoleDown A U = chasePoleSteps A U n le_rfl := rfl

/-- Cumulative left multiplier `Q` of `chasePoleSteps` is unconditionally unitary. -/
theorem chasePoleSteps_Q_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [chasePoleSteps_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm))
      (coreMatrix_mem_unitaryGroup _ (typeTwoSwap_unitaryQ _ _ _))

/-- Cumulative right multiplier `Z` of `chasePoleSteps` is unconditionally unitary. -/
theorem chasePoleSteps_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [chasePoleSteps_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm))
      (coreMatrix_mem_unitaryGroup _ (typeTwoSwap_unitaryZ _ _ _))

/-- Unconditional left-matrix transformation formula `res.A' = res.Qᴴ * A * res.Z` for
`chasePoleSteps`. -/
theorem chasePoleSteps_A' (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).A' =
      (chasePoleSteps A U m hm).Qᴴ * A * (chasePoleSteps A U m hm).Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [chasePoleSteps_succ]
    dsimp only
    rw [typeTwoSwap_A', ih (Nat.le_of_succ_le hm), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Unconditional right-matrix transformation formula
`res.U'.toMatrix = res.Qᴴ * U.toMatrix * res.Z` for `chasePoleSteps`. -/
theorem chasePoleSteps_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).U'.toMatrix =
      (chasePoleSteps A U m hm).Qᴴ * U.toMatrix * (chasePoleSteps A U m hm).Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [chasePoleSteps_succ]
    dsimp only
    rw [typeTwoSwap_toMatrix, ih (Nat.le_of_succ_le hm), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- `chasePoleSteps` unconditionally produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem chasePoleSteps_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    AreUnitarilyEquiv A U.toMatrix
      (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix := by
  rw [chasePoleSteps_A', chasePoleSteps_U'_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (chasePoleSteps_Q_mem_unitaryGroup A U m hm)
    (chasePoleSteps_Z_mem_unitaryGroup A U m hm)

/-- `chasePoleSteps` preserves finite generalized eigenvalues unconditionally. -/
theorem chasePoleSteps_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) {μ : 𝕜} :
    IsGenEigenvalue (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (chasePoleSteps_areUnitarilyEquiv A U m hm).symm.isGenEigenvalue_iff

/-- `chasePoleSteps` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem chasePoleSteps_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) {α β : 𝕜} :
    IsHomogEigenvalue (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix α β ↔
      IsHomogEigenvalue A U.toMatrix α β :=
  (chasePoleSteps_areUnitarilyEquiv A U m hm).symm.isHomogEigenvalue_iff

/-- Every left core in `chasePoleSteps` acts at `k.succ`, so the cumulative left unitary `res.Q`
fixes the first standard basis vector `Pi.single 0 1`. -/
@[grind =]
theorem chasePoleSteps_Q_mulVec_single_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).Q *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  induction m with
  | zero =>
    rw [chasePoleSteps_zero]
    exact Matrix.one_mulVec _
  | succ m ih =>
    rw [chasePoleSteps_succ]
    dsimp only
    rw [← Matrix.mulVec_mulVec, coreMatrix_succ_mulVec_single_zero, ih (Nat.le_of_succ_le hm)]

/-- The conjugate transpose `res.Qᴴ` of the cumulative left unitary in `chasePoleSteps` also fixes
`Pi.single 0 1`. -/
@[grind =]
theorem chasePoleSteps_conjTranspose_Q_mulVec_single_zero
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜)
    (m : ℕ) (hm : m ≤ n) :
    (chasePoleSteps A U m hm).Qᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  induction m with
  | zero =>
    rw [chasePoleSteps_zero, Matrix.conjTranspose_one]
    exact Matrix.one_mulVec _
  | succ m ih =>
    rw [chasePoleSteps_succ]
    dsimp only
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ih (Nat.le_of_succ_le hm),
      conjTranspose_coreMatrix_succ_mulVec_single_zero]

private lemma chasePoleSteps_invariant_bundle
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    let res := chasePoleSteps A U m hm
    res.A'.IsUpperHessenberg ∧
      (∀ p : Fin (n + 1),
        HasRegularSubdiag res.A' res.U'.toMatrix p ↔
          HasRegularSubdiag A U.toMatrix (chasePolePerm n m hm p)) ∧
      (∀ (p : Fin (n + 1)) (α β : 𝕜),
        HasHomogPole res.A' res.U'.toMatrix p α β ↔
          HasHomogPole A U.toMatrix (chasePolePerm n m hm p) α β) ∧
      (∀ p : Fin (n + 1),
        projPole res.A' res.U'.toMatrix p =
          projPole A U.toMatrix (chasePolePerm n m hm p)) ∧
      (∀ p : Fin (n + 1),
        subdiagPole res.A' res.U'.toMatrix p =
          subdiagPole A U.toMatrix (chasePolePerm n m hm p)) := by
  induction m with
  | zero =>
    exact ⟨hA, fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨hA_prev, hreg_prev, hhom_prev, hproj_prev, hsub_prev⟩ :=
      ih hm' (fun p hp ↦ hreg p (Nat.le_succ_of_le hp))
    let k : Fin n := ⟨m, hm⟩
    have hreg₁ : HasRegularSubdiag (chasePoleSteps A U m hm').A'
        (chasePoleSteps A U m hm').U'.toMatrix k.castSucc := by
      rw [hreg_prev k.castSucc]
      have h0 : chasePolePerm n m hm' k.castSucc = 0 := chasePolePerm_apply_eq n m hm'
      rw [h0]
      exact hreg 0 (Nat.zero_le _)
    have hreg₂ : HasRegularSubdiag (chasePoleSteps A U m hm').A'
        (chasePoleSteps A U m hm').U'.toMatrix k.succ := by
      rw [hreg_prev k.succ, chasePolePerm_apply_of_gt hm' (by simp [k])]
      exact hreg k.succ (by simp [k])
    rw [chasePoleSteps_succ]
    refine ⟨typeTwoSwap_isUpperHessenberg hA_prev _ k hreg₂,
      fun p ↦ ?_, fun p α β ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · rw [typeTwoSwap_hasRegularSubdiag_iff hA_prev _ k hreg₁ hreg₂ p, hreg_prev]
      rfl
    · rw [typeTwoSwap_hasHomogPole_iff hA_prev _ k hreg₁ hreg₂ p α β, hhom_prev]
      rfl
    · rw [typeTwoSwap_projPole hA_prev _ k hreg₁ hreg₂ p, hproj_prev]
      rfl
    · rw [typeTwoSwap_subdiagPole hA_prev _ k hreg₁ hreg₂ p, hsub_prev]
      rfl

/-- Upper Hessenberg preservation along `chasePoleSteps` when the first `m + 1` subdiagonal poles
are regular. -/
theorem chasePoleSteps_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    (chasePoleSteps A U m hm).A'.IsUpperHessenberg :=
  (chasePoleSteps_invariant_bundle hA U m hm hreg).1

/-- `chasePoleSteps` preserves `IsUnitaryHessenbergPencil` when the active prefix of poles is
regular. -/
theorem chasePoleSteps_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    IsUnitaryHessenbergPencil
      (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨chasePoleSteps_isUpperHessenberg hA U m hm hreg,
    (chasePoleSteps A U m hm).U'.isUpperHessenberg,
    (chasePoleSteps A U m hm).U'.mem_unitaryGroup⟩

/-- Exact subdiagonal-regularity permutation under `chasePoleSteps` along `chasePolePerm`. -/
theorem chasePoleSteps_hasRegularSubdiag_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    HasRegularSubdiag (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p ↔
      HasRegularSubdiag A U.toMatrix (chasePolePerm n m hm p) :=
  (chasePoleSteps_invariant_bundle hA U m hm hreg).2.1 p

/-- Every pole at `p` with `(p : ℕ) ≤ m` remains regular after `chasePoleSteps`. -/
theorem chasePoleSteps_hasRegularSubdiag_le
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    {p : Fin (n + 1)} (hp : (p : ℕ) ≤ m) :
    HasRegularSubdiag (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p := by
  rw [chasePoleSteps_hasRegularSubdiag_iff hA U m hm hreg]
  exact hreg _ (chasePolePerm_val_le hm hp)

/-- Homogeneous subdiagonal poles permute along `chasePolePerm` under `chasePoleSteps`. -/
theorem chasePoleSteps_hasHomogPole_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) (α β : 𝕜) :
    HasHomogPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p α β ↔
      HasHomogPole A U.toMatrix (chasePolePerm n m hm p) α β :=
  (chasePoleSteps_invariant_bundle hA U m hm hreg).2.2.1 p α β

/-- Projective subdiagonal poles permute along `chasePolePerm` under `chasePoleSteps`. -/
theorem chasePoleSteps_projPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    projPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p =
      projPole A U.toMatrix (chasePolePerm n m hm p) :=
  (chasePoleSteps_invariant_bundle hA U m hm hreg).2.2.2.1 p

/-- Finite subdiagonal ratios `subdiagPole` permute along `chasePolePerm` under `chasePoleSteps`. -/
theorem chasePoleSteps_subdiagPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    subdiagPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p =
      subdiagPole A U.toMatrix (chasePolePerm n m hm p) :=
  (chasePoleSteps_invariant_bundle hA U m hm hreg).2.2.2.2 p

/-- After `m` swaps, each position `p` with `(p : ℕ) < m` holds the projective pole originally at
`⟨(p : ℕ) + 1, _⟩`. -/
theorem chasePoleSteps_projPole_of_lt
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    {p : Fin (n + 1)} (hp : (p : ℕ) < m) :
    projPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p =
      projPole A U.toMatrix ⟨(p : ℕ) + 1, by omega⟩ := by
  rw [chasePoleSteps_projPole hA U m hm hreg, chasePolePerm_apply_of_lt hm hp]

/-- After `m` swaps, position `⟨m, _⟩` holds the projective pole originally at `0`. -/
theorem chasePoleSteps_projPole_eq
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    projPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix
        ⟨m, Nat.lt_succ_of_le hm⟩ =
      projPole A U.toMatrix 0 := by
  rw [chasePoleSteps_projPole hA U m hm hreg, chasePolePerm_apply_eq]

/-- After `m` swaps, each position `p` with `m < (p : ℕ)` retains its original projective pole. -/
theorem chasePoleSteps_projPole_of_gt
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    {p : Fin (n + 1)} (hp : m < (p : ℕ)) :
    projPole (chasePoleSteps A U m hm).A' (chasePoleSteps A U m hm).U'.toMatrix p =
      projPole A U.toMatrix p := by
  rw [chasePoleSteps_projPole hA U m hm hreg, chasePolePerm_apply_of_gt hm hp]

/-- Unitary group membership of `(chasePoleDown A U).Q`. -/
theorem chasePoleDown_Q_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  chasePoleSteps_Q_mem_unitaryGroup A U n le_rfl

/-- Unitary group membership of `(chasePoleDown A U).Z`. -/
theorem chasePoleDown_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 :=
  chasePoleSteps_Z_mem_unitaryGroup A U n le_rfl

/-- Left-matrix transformation formula `(chasePoleDown A U).A' = Qᴴ * A * Z`. -/
theorem chasePoleDown_A' (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).A' = (chasePoleDown A U).Qᴴ * A * (chasePoleDown A U).Z :=
  chasePoleSteps_A' A U n le_rfl

/-- Right-matrix transformation formula `(chasePoleDown A U).U'.toMatrix = Qᴴ * U.toMatrix * Z`. -/
theorem chasePoleDown_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).U'.toMatrix =
      (chasePoleDown A U).Qᴴ * U.toMatrix * (chasePoleDown A U).Z :=
  chasePoleSteps_U'_toMatrix A U n le_rfl

/-- `chasePoleDown` produces a unitarily equivalent pencil unconditionally. -/
theorem chasePoleDown_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    AreUnitarilyEquiv A U.toMatrix (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix :=
  chasePoleSteps_areUnitarilyEquiv A U n le_rfl

/-- `chasePoleDown` preserves finite generalized eigenvalues unconditionally. -/
theorem chasePoleDown_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  chasePoleSteps_isGenEigenvalue_iff A U n le_rfl

/-- `chasePoleDown` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem chasePoleDown_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) {α β : 𝕜} :
    IsHomogEigenvalue (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix α β ↔
      IsHomogEigenvalue A U.toMatrix α β :=
  chasePoleSteps_isHomogEigenvalue_iff A U n le_rfl

/-- `(chasePoleDown A U).Q` preserves the first standard basis vector `Pi.single 0 1`. -/
@[grind =]
theorem chasePoleDown_Q_mulVec_single_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).Q *ᵥ Pi.single 0 1 = Pi.single 0 1 :=
  chasePoleSteps_Q_mulVec_single_zero A U n le_rfl

/-- `(chasePoleDown A U).Qᴴ` preserves `Pi.single 0 1`. -/
@[grind =]
theorem chasePoleDown_conjTranspose_Q_mulVec_single_zero
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜) (U : DescendingCores (n + 1) 𝕜) :
    (chasePoleDown A U).Qᴴ *ᵥ Pi.single 0 1 = Pi.single 0 1 :=
  chasePoleSteps_conjTranspose_Q_mulVec_single_zero A U n le_rfl

/-- `chasePoleDown` preserves upper Hessenberg structure when all poles are regular. -/
theorem chasePoleDown_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) :
    (chasePoleDown A U).A'.IsUpperHessenberg :=
  chasePoleSteps_isUpperHessenberg hA U n le_rfl (fun p _ ↦ hreg p)

/-- `chasePoleDown` preserves `IsUnitaryHessenbergPencil` when all poles are regular. -/
theorem chasePoleDown_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) :
    IsUnitaryHessenbergPencil (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix :=
  chasePoleSteps_isUnitaryHessenbergPencil hA U n le_rfl (fun p _ ↦ hreg p)

/-- `chasePoleDown` preserves subdiagonal regularity at every position `p : Fin (n + 1)`. -/
theorem chasePoleDown_hasRegularSubdiag
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) (p : Fin (n + 1)) :
    HasRegularSubdiag (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix p :=
  chasePoleSteps_hasRegularSubdiag_le hA U n le_rfl (fun q _ ↦ hreg q) (Fin.is_le p)

/-- `chasePoleDown` shifts every projective pole at `k.succ` up to `k.castSucc`. -/
theorem chasePoleDown_projPole_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) (k : Fin n) :
    projPole (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix k.castSucc =
      projPole A U.toMatrix k.succ := by
  rw [chasePoleDown_def, chasePoleSteps_projPole hA U n le_rfl (fun q _ ↦ hreg q),
    chasePolePerm_full_castSucc]

/-- `chasePoleDown` shifts every finite subdiagonal ratio `subdiagPole` at `k.succ` up to
`k.castSucc`. -/
theorem chasePoleDown_subdiagPole_castSucc
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) (k : Fin n) :
    subdiagPole (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix k.castSucc =
      subdiagPole A U.toMatrix k.succ := by
  rw [chasePoleDown_def, chasePoleSteps_subdiagPole hA U n le_rfl (fun q _ ↦ hreg q),
    chasePolePerm_full_castSucc]

/-- `chasePoleDown` moves the top projective pole at `0` to the bottom position `Fin.last n`. -/
theorem chasePoleDown_projPole_last
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) :
    projPole (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix (Fin.last n) =
      projPole A U.toMatrix 0 := by
  rw [chasePoleDown_def, chasePoleSteps_projPole hA U n le_rfl (fun q _ ↦ hreg q),
    chasePolePerm_full_last]

/-- `chasePoleDown` moves the top finite subdiagonal ratio `subdiagPole` at `0` to `Fin.last n`. -/
theorem chasePoleDown_subdiagPole_last
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜)
    (hreg : ∀ p : Fin (n + 1), HasRegularSubdiag A U.toMatrix p) :
    subdiagPole (chasePoleDown A U).A' (chasePoleDown A U).U'.toMatrix (Fin.last n) =
      subdiagPole A U.toMatrix 0 := by
  rw [chasePoleDown_def, chasePoleSteps_subdiagPole hA U n le_rfl (fun q _ ↦ hreg q),
    chasePolePerm_full_last]

end PoleChaseCascade

/-! ### 3. Upward Pole-Chasing Cascade and Multishift Top Pole Insertion -/

section CornerMultishiftSubpencil

/-- Lower-right `m × m` principal submatrix of an `n × n` matrix `M` (`m ≤ n`), extracting rows and
columns `n - m, ..., n - 1` to form the lower-right `m × m` subpencil used for multishift
eigenvalue selection. -/
def botRightSubmatrix {n m : ℕ} {R : Type*} (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m) (Fin m) R :=
  M.submatrix (fun i : Fin m ↦ ⟨n - m + (i : ℕ), by omega⟩)
    (fun j : Fin m ↦ ⟨n - m + (j : ℕ), by omega⟩)

/-- Definitional formula for `botRightSubmatrix`. -/
theorem botRightSubmatrix_def {n m : ℕ} {R : Type*} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    botRightSubmatrix hm M =
      M.submatrix (fun i : Fin m ↦ ⟨n - m + (i : ℕ), by omega⟩)
        (fun j : Fin m ↦ ⟨n - m + (j : ℕ), by omega⟩) :=
  rfl

/-- Entrywise formula for `botRightSubmatrix`. -/
@[simp, grind =]
theorem botRightSubmatrix_apply {n m : ℕ} {R : Type*} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin m) :
    botRightSubmatrix hm M i j = M ⟨n - m + (i : ℕ), by omega⟩ ⟨n - m + (j : ℕ), by omega⟩ :=
  rfl

/-- `botRightSubmatrix` commutes with linear pencil evaluation `evalPencil`. -/
@[simp, grind =]
theorem botRightSubmatrix_evalPencil {n m : ℕ} {R : Type*} [Ring R] (hm : m ≤ n)
    (A B : Matrix (Fin n) (Fin n) R) (μ : R) :
    botRightSubmatrix hm (evalPencil A B μ) =
      evalPencil (botRightSubmatrix hm A) (botRightSubmatrix hm B) μ :=
  submatrix_evalPencil A B μ _ _

/-- `botRightSubmatrix` preserves the identity matrix `1`. -/
@[simp, grind =]
theorem botRightSubmatrix_one {n m : ℕ} {R : Type*} [Zero R] [One R] (hm : m ≤ n) :
    botRightSubmatrix hm (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp [botRightSubmatrix_apply, Matrix.one_apply, Fin.ext_iff]

/-- `botRightSubmatrix` preserves upper Hessenberg structure. -/
theorem botRightSubmatrix_isUpperHessenberg {n m : ℕ} {R : Type*} [Zero R] (hm : m ≤ n)
    {M : Matrix (Fin n) (Fin n) R} (hM : M.IsUpperHessenberg) :
    (botRightSubmatrix hm M).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hM ⊢
  intro i j hij
  exact hM ⟨n - m + (i : ℕ), by omega⟩ ⟨n - m + (j : ℕ), by omega⟩ (by simp; omega)

/-- For `m = 2` on an `(n + 2) × (n + 2)` matrix, `botRightSubmatrix` agrees with `botRight2x2`. -/
theorem botRightSubmatrix_two_eq_botRight2x2 {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    botRightSubmatrix (Nat.le_add_left 2 n) M = botRight2x2 M := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  ext i j
  rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl
  · simp only [botRightSubmatrix_apply, botRight2x2_apply_zero_zero]
    exact congrArg₂ M (Fin.ext (by simp)) (Fin.ext (by simp))
  · simp only [botRightSubmatrix_apply, botRight2x2_apply_zero_one]
    exact congrArg₂ M (Fin.ext (by simp)) (Fin.ext (by simp))
  · simp only [botRightSubmatrix_apply, botRight2x2_apply_one_zero]
    exact congrArg₂ M (Fin.ext (by simp)) (Fin.ext (by simp))
  · simp only [botRightSubmatrix_apply, botRight2x2_apply_one_one]
    exact congrArg₂ M (Fin.ext (by simp)) (Fin.ext (by simp))

end CornerMultishiftSubpencil

section MultishiftInsertion

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Inductive upward Type II pole-chasing cascade over `m ≤ n` adjacent swaps at
`k = m - 1, m - 2, ..., 0`, moving the pole at position `⟨m, _⟩` up to position `0` while shifting
positions `0, ..., m - 1` down to `1, ..., m`. -/
noncomputable def chasePoleUpSteps :
    Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜 → DescendingCores (n + 1) 𝕜 →
      ∀ m : ℕ, m ≤ n → PoleChaseResult n 𝕜
  | A, U, 0, _ => { A' := A, U' := U, Q := 1, Z := 1 }
  | A, U, m + 1, hm =>
    let k : Fin n := ⟨m, hm⟩
    let sw := typeTwoSwap A U k
    let rest := chasePoleUpSteps sw.A' sw.U' m (Nat.le_of_succ_le hm)
    { A' := rest.A'
      U' := rest.U'
      Q := coreMatrix k.succ sw.cQ sw.sQ * rest.Q
      Z := coreMatrix k.castSucc sw.cZ sw.sZ * rest.Z }

/-- Base case `m = 0` of `chasePoleUpSteps`. -/
@[simp, grind =]
theorem chasePoleUpSteps_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (h0 : 0 ≤ n) :
    chasePoleUpSteps A U 0 h0 = { A' := A, U' := U, Q := 1, Z := 1 } := rfl

/-- Step recursion `m + 1` of `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m + 1 ≤ n) :
    chasePoleUpSteps A U (m + 1) hm =
      let k : Fin n := ⟨m, hm⟩
      let sw := typeTwoSwap A U k
      let rest := chasePoleUpSteps sw.A' sw.U' m (Nat.le_of_succ_le hm)
      { A' := rest.A'
        U' := rest.U'
        Q := coreMatrix k.succ sw.cQ sw.sQ * rest.Q
        Z := coreMatrix k.castSucc sw.cZ sw.sZ * rest.Z } := rfl

/-- Unitary group membership of `(chasePoleUpSteps A U m hm).Q`. -/
theorem chasePoleUpSteps_Q_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleUpSteps A U m hm).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m generalizing A U with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [chasePoleUpSteps_succ]
    exact Submonoid.mul_mem _
      (coreMatrix_mem_unitaryGroup _ (typeTwoSwap_unitaryQ A U _))
      (ih _ _ (Nat.le_of_succ_le hm))

/-- Unitary group membership of `(chasePoleUpSteps A U m hm).Z`. -/
theorem chasePoleUpSteps_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleUpSteps A U m hm).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m generalizing A U with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [chasePoleUpSteps_succ]
    exact Submonoid.mul_mem _
      (coreMatrix_mem_unitaryGroup _ (typeTwoSwap_unitaryZ A U _))
      (ih _ _ (Nat.le_of_succ_le hm))

/-- Left-matrix transformation formula `res.A' = res.Qᴴ * A * res.Z` for `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_A' (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleUpSteps A U m hm).A' =
      (chasePoleUpSteps A U m hm).Qᴴ * A * (chasePoleUpSteps A U m hm).Z := by
  induction m generalizing A U with
  | zero => simp
  | succ m ih =>
    rw [chasePoleUpSteps_succ]
    dsimp only
    rw [ih _ _ (Nat.le_of_succ_le hm), typeTwoSwap_A', Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Right-matrix transformation formula `res.U'.toMatrix = res.Qᴴ * U.toMatrix * res.Z` for
`chasePoleUpSteps`. -/
theorem chasePoleUpSteps_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    (chasePoleUpSteps A U m hm).U'.toMatrix =
      (chasePoleUpSteps A U m hm).Qᴴ * U.toMatrix * (chasePoleUpSteps A U m hm).Z := by
  induction m generalizing A U with
  | zero => simp
  | succ m ih =>
    rw [chasePoleUpSteps_succ]
    dsimp only
    rw [ih _ _ (Nat.le_of_succ_le hm), typeTwoSwap_toMatrix, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- `chasePoleUpSteps` unconditionally preserves unitary pencil equivalence. -/
theorem chasePoleUpSteps_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) :
    AreUnitarilyEquiv A U.toMatrix
      (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix := by
  rw [chasePoleUpSteps_A', chasePoleUpSteps_U'_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (chasePoleUpSteps_Q_mem_unitaryGroup A U m hm)
    (chasePoleUpSteps_Z_mem_unitaryGroup A U m hm)

/-- `chasePoleUpSteps` preserves finite generalized eigenvalues unconditionally. -/
theorem chasePoleUpSteps_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) {μ : 𝕜} :
    IsGenEigenvalue (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (chasePoleUpSteps_areUnitarilyEquiv A U m hm).symm.isGenEigenvalue_iff

/-- `chasePoleUpSteps` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem chasePoleUpSteps_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n) {α β : 𝕜} :
    IsHomogEigenvalue (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix α β ↔
      IsHomogEigenvalue A U.toMatrix α β :=
  (chasePoleUpSteps_areUnitarilyEquiv A U m hm).symm.isHomogEigenvalue_iff

private lemma chasePoleUpSteps_invariant_bundle
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    let res := chasePoleUpSteps A U m hm
    res.A'.IsUpperHessenberg ∧
      (∀ p : Fin (n + 1),
        HasRegularSubdiag res.A' res.U'.toMatrix p ↔
          HasRegularSubdiag A U.toMatrix ((chasePolePerm n m hm).symm p)) ∧
      (∀ (p : Fin (n + 1)) (α β : 𝕜),
        HasHomogPole res.A' res.U'.toMatrix p α β ↔
          HasHomogPole A U.toMatrix ((chasePolePerm n m hm).symm p) α β) ∧
      (∀ p : Fin (n + 1),
        projPole res.A' res.U'.toMatrix p =
          projPole A U.toMatrix ((chasePolePerm n m hm).symm p)) ∧
      (∀ p : Fin (n + 1),
        subdiagPole res.A' res.U'.toMatrix p =
          subdiagPole A U.toMatrix ((chasePolePerm n m hm).symm p)) := by
  induction m generalizing A U with
  | zero =>
    exact ⟨hA, fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    let k : Fin n := ⟨m, hm⟩
    have hreg₁ : HasRegularSubdiag A U.toMatrix k.castSucc := hreg k.castSucc (by simp [k])
    have hreg₂ : HasRegularSubdiag A U.toMatrix k.succ := hreg k.succ (by simp [k])
    have hA_sw : (typeTwoSwap A U k).A'.IsUpperHessenberg :=
      typeTwoSwap_isUpperHessenberg hA U k hreg₂
    have hreg_sw : ∀ q : Fin (n + 1), (q : ℕ) ≤ m →
        HasRegularSubdiag (typeTwoSwap A U k).A' (typeTwoSwap A U k).U'.toMatrix q := by
      intro q hqm
      rw [typeTwoSwap_hasRegularSubdiag_iff hA U k hreg₁ hreg₂]
      refine hreg _ ?_
      by_cases hqk : q = k.castSucc
      · rw [hqk, Equiv.swap_apply_left]; simp [k]
      · have hq_ne2 : q ≠ k.succ := by
          intro h; have := congrArg Fin.val h; simp [k] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hqk hq_ne2]; omega
    obtain ⟨hA_rest, hreg_rest, hhom_rest, hproj_rest, hsub_rest⟩ := ih hA_sw _ hm' hreg_sw
    rw [chasePoleUpSteps_succ]
    refine ⟨hA_rest, fun p ↦ ?_, fun p α β ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · rw [hreg_rest p, typeTwoSwap_hasRegularSubdiag_iff hA U k hreg₁ hreg₂,
        chasePolePerm_succ, Equiv.symm_trans_apply, Equiv.symm_swap]
    · rw [hhom_rest p α β, typeTwoSwap_hasHomogPole_iff hA U k hreg₁ hreg₂,
        chasePolePerm_succ, Equiv.symm_trans_apply, Equiv.symm_swap]
    · rw [hproj_rest p, typeTwoSwap_projPole hA U k hreg₁ hreg₂,
        chasePolePerm_succ, Equiv.symm_trans_apply, Equiv.symm_swap]
    · rw [hsub_rest p, typeTwoSwap_subdiagPole hA U k hreg₁ hreg₂,
        chasePolePerm_succ, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- `chasePoleUpSteps` preserves upper Hessenberg structure when poles `0..m` are regular. -/
theorem chasePoleUpSteps_isUpperHessenberg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    (chasePoleUpSteps A U m hm).A'.IsUpperHessenberg :=
  (chasePoleUpSteps_invariant_bundle hA U m hm hreg).1

/-- `chasePoleUpSteps` preserves `IsUnitaryHessenbergPencil` when poles `0..m` are regular. -/
theorem chasePoleUpSteps_isUnitaryHessenbergPencil
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p) :
    IsUnitaryHessenbergPencil
      (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix := by
  rw [isUnitaryHessenbergPencil_iff]
  exact ⟨chasePoleUpSteps_isUpperHessenberg hA U m hm hreg,
    (chasePoleUpSteps A U m hm).U'.isUpperHessenberg,
    (chasePoleUpSteps A U m hm).U'.mem_unitaryGroup⟩

/-- Subdiagonal regularity permutes by `(chasePolePerm n m hm).symm` under `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_hasRegularSubdiag_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    HasRegularSubdiag (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix p ↔
      HasRegularSubdiag A U.toMatrix ((chasePolePerm n m hm).symm p) :=
  (chasePoleUpSteps_invariant_bundle hA U m hm hreg).2.1 p

/-- Every pole at `p` with `(p : ℕ) ≤ m` remains regular after `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_hasRegularSubdiag_le
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    {p : Fin (n + 1)} (hp : (p : ℕ) ≤ m) :
    HasRegularSubdiag (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix p := by
  rw [chasePoleUpSteps_hasRegularSubdiag_iff hA U m hm hreg]
  exact hreg _ (chasePolePerm_symm_val_le hm hp)

/-- Homogeneous poles permute by `(chasePolePerm n m hm).symm` under `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_hasHomogPole_iff
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) (α β : 𝕜) :
    HasHomogPole (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix p α β ↔
      HasHomogPole A U.toMatrix ((chasePolePerm n m hm).symm p) α β :=
  (chasePoleUpSteps_invariant_bundle hA U m hm hreg).2.2.1 p α β

/-- Projective poles permute by `(chasePolePerm n m hm).symm` under `chasePoleUpSteps`. -/
theorem chasePoleUpSteps_projPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    projPole (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix p =
      projPole A U.toMatrix ((chasePolePerm n m hm).symm p) :=
  (chasePoleUpSteps_invariant_bundle hA U m hm hreg).2.2.2.1 p

/-- Finite `subdiagPole` ratios permute by `(chasePolePerm n m hm).symm` under `chasePoleUpSteps`.
-/
theorem chasePoleUpSteps_subdiagPole
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n)
    (hreg : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag A U.toMatrix p)
    (p : Fin (n + 1)) :
    subdiagPole (chasePoleUpSteps A U m hm).A' (chasePoleUpSteps A U m hm).U'.toMatrix p =
      subdiagPole A U.toMatrix ((chasePolePerm n m hm).symm p) :=
  (chasePoleUpSteps_invariant_bundle hA U m hm hreg).2.2.2.2 p

/-- Inductive multishift top pole insertion placing `m ≤ n + 1` shifts `ρ : Fin m → 𝕜` as the first
`m` poles of `(A, U.toMatrix)` using only `typeOneTop` and `typeTwoSwap`: recursively inserts the
last `m - 1` shifts at positions `0..m - 2`, chases original pole `m - 1` up to position `0` via
`chasePoleUpSteps` (shifting `ρ_1..ρ_{m-1}` down to `1..m - 1`), and inserts `ρ_0` at position `0`
via `typeOneTop`. -/
noncomputable def insertTopPoles (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) :
    ∀ (m : ℕ), m ≤ n + 1 → (Fin m → 𝕜) → PoleChaseResult n 𝕜
  | 0, _, _ => { A' := A, U' := U, Q := 1, Z := 1 }
  | m + 1, hm, ρ =>
    have hm' : m ≤ n := Nat.le_of_succ_le_succ hm
    let prev := insertTopPoles A U m (Nat.le_of_succ_le hm) (fun i : Fin m ↦ ρ i.succ)
    let up := chasePoleUpSteps prev.A' prev.U' m hm'
    let top := typeOneTop up.A' up.U' (ρ 0)
    { A' := top.A'
      U' := top.U'
      Q := prev.Q * up.Q * coreMatrix 0 top.cQ top.sQ
      Z := prev.Z * up.Z }

/-- Base case `m = 0` of `insertTopPoles`. -/
@[simp, grind =]
theorem insertTopPoles_zero (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (h0 : 0 ≤ n + 1) (ρ : Fin 0 → 𝕜) :
    insertTopPoles A U 0 h0 ρ = { A' := A, U' := U, Q := 1, Z := 1 } := rfl

/-- Step recursion `m + 1` of `insertTopPoles`. -/
theorem insertTopPoles_succ (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m + 1 ≤ n + 1) (ρ : Fin (m + 1) → 𝕜) :
    insertTopPoles A U (m + 1) hm ρ =
      let prev := insertTopPoles A U m (Nat.le_of_succ_le hm) (fun i : Fin m ↦ ρ i.succ)
      let up := chasePoleUpSteps prev.A' prev.U' m (Nat.le_of_succ_le_succ hm)
      let top := typeOneTop up.A' up.U' (ρ 0)
      { A' := top.A'
        U' := top.U'
        Q := prev.Q * up.Q * coreMatrix 0 top.cQ top.sQ
        Z := prev.Z * up.Z } := rfl

/-- Unitary group membership of `(insertTopPoles A U m hm ρ).Q`. -/
theorem insertTopPoles_Q_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    (insertTopPoles A U m hm ρ).Q ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [insertTopPoles_succ]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm) _)
        (chasePoleUpSteps_Q_mem_unitaryGroup _ _ _ _))
      (typeOneTop_coreMatrix_mem_unitaryGroup _ _ _)

/-- Unitary group membership of `(insertTopPoles A U m hm ρ).Z`. -/
theorem insertTopPoles_Z_mem_unitaryGroup (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    (insertTopPoles A U m hm ρ).Z ∈ Matrix.unitaryGroup (Fin (n + 2)) 𝕜 := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [insertTopPoles_succ]
    exact Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm) _)
      (chasePoleUpSteps_Z_mem_unitaryGroup _ _ _ _)

/-- Unconditional left-matrix transformation formula `res.A' = res.Qᴴ * A * res.Z` for
`insertTopPoles`. -/
theorem insertTopPoles_A' (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    (insertTopPoles A U m hm ρ).A' =
      (insertTopPoles A U m hm ρ).Qᴴ * A * (insertTopPoles A U m hm ρ).Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [insertTopPoles_succ]
    dsimp only
    rw [typeOneTop_A', chasePoleUpSteps_A', ih (Nat.le_of_succ_le hm),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Unconditional right-matrix transformation formula `res.U'.toMatrix = res.Qᴴ * U.toMatrix * Z`
for `insertTopPoles`. -/
theorem insertTopPoles_U'_toMatrix (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    (insertTopPoles A U m hm ρ).U'.toMatrix =
      (insertTopPoles A U m hm ρ).Qᴴ * U.toMatrix * (insertTopPoles A U m hm ρ).Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [insertTopPoles_succ]
    dsimp only
    rw [typeOneTop_U'_toMatrix, chasePoleUpSteps_U'_toMatrix, ih (Nat.le_of_succ_le hm),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- `insertTopPoles` unconditionally produces a pencil unitarily equivalent to `(A, U.toMatrix)`. -/
theorem insertTopPoles_areUnitarilyEquiv (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    AreUnitarilyEquiv A U.toMatrix
      (insertTopPoles A U m hm ρ).A' (insertTopPoles A U m hm ρ).U'.toMatrix := by
  rw [insertTopPoles_A', insertTopPoles_U'_toMatrix]
  exact areUnitarilyEquiv_conjTranspose_mul_mul A U.toMatrix
    (insertTopPoles_Q_mem_unitaryGroup A U m hm ρ)
    (insertTopPoles_Z_mem_unitaryGroup A U m hm ρ)

/-- `insertTopPoles` preserves finite generalized eigenvalues unconditionally. -/
theorem insertTopPoles_isGenEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) {μ : 𝕜} :
    IsGenEigenvalue (insertTopPoles A U m hm ρ).A' (insertTopPoles A U m hm ρ).U'.toMatrix μ ↔
      IsGenEigenvalue A U.toMatrix μ :=
  (insertTopPoles_areUnitarilyEquiv A U m hm ρ).symm.isGenEigenvalue_iff

/-- `insertTopPoles` preserves homogeneous generalized eigenvalues unconditionally. -/
theorem insertTopPoles_isHomogEigenvalue_iff (A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜)
    (U : DescendingCores (n + 1) 𝕜) (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) {α β : 𝕜} :
    IsHomogEigenvalue (insertTopPoles A U m hm ρ).A' (insertTopPoles A U m hm ρ).U'.toMatrix α β ↔
      IsHomogEigenvalue A U.toMatrix α β :=
  (insertTopPoles_areUnitarilyEquiv A U m hm ρ).symm.isHomogEigenvalue_iff

private lemma top_indep_of_s_zero_and_reg
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {U : DescendingCores (n + 1) 𝕜}
    (hs0 : U.s 0 = 0) (hreg0 : HasRegularSubdiag A U.toMatrix 0) :
    A 0 0 * U.s 0 ≠ A 1 0 * U.c 0 := by
  rw [hasRegularSubdiag_iff, U.toMatrix_subdiag, hs0] at hreg0
  have hA10 : A 1 0 ≠ 0 := hreg0.resolve_right (not_not.mpr rfl)
  have hc_unit : U.c 0 * star (U.c 0) = 1 := by simpa [hs0] using U.unitary 0
  have hc0 : U.c 0 ≠ 0 := left_ne_zero_of_mul_eq_one hc_unit
  rw [hs0, mul_zero]
  exact (mul_ne_zero hA10 hc0).symm

/-- Master multishift top pole-insertion theorem on unreduced Hessenberg-triangular pencils
`(A, U.toMatrix)` (`∀ p, U.s p = 0` and `∀ p, A p.succ p.castSucc ≠ 0`): for every `m ≤ n + 1`
and any shifts `ρ : Fin m → 𝕜`, `insertTopPoles A U m hm ρ` produces a unitarily equivalent
`IsUnitaryHessenbergPencil` with regular subdiagonals whose first `m` projective (and finite) poles
equal `ρ 0, ..., ρ (m - 1)` and whose remaining `n + 1 - m` projective poles equal `⊤`. -/
theorem insertTopPoles_hessenbergTriangular_spec
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    {U : DescendingCores (n + 1) 𝕜} (hs : ∀ p : Fin (n + 1), U.s p = 0)
    (hsub : ∀ p : Fin (n + 1), A p.succ p.castSucc ≠ 0)
    (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    let res := insertTopPoles A U m hm ρ
    IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin (n + 1), HasRegularSubdiag res.A' res.U'.toMatrix p) ∧
      (∀ i : Fin m,
        projPole res.A' res.U'.toMatrix ⟨(i : ℕ), by omega⟩ = ↑(ρ i) ∧
          subdiagPole res.A' res.U'.toMatrix ⟨(i : ℕ), by omega⟩ = ρ i) ∧
      (∀ p : Fin (n + 1), m ≤ (p : ℕ) → projPole res.A' res.U'.toMatrix p = ⊤) := by
  induction m with
  | zero =>
    rw [insertTopPoles_zero]
    refine ⟨isUnitaryHessenbergPencil_iff.mpr ⟨hA, U.isUpperHessenberg, U.mem_unitaryGroup⟩,
      fun p ↦ hasRegularSubdiag_iff.mpr (Or.inl (hsub p)),
      fun i ↦ Fin.elim0 i, fun p _ ↦ ?_⟩
    rw [projPole_eq_top_iff, U.toMatrix_subdiag]
    exact hs p
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le_succ hm
    obtain ⟨hUHP_prev, hreg_prev, hlt_prev, hge_prev⟩ :=
      ih (Nat.le_of_succ_le hm) (fun i : Fin m ↦ ρ i.succ)
    have hA_prev : (insertTopPoles A U m (Nat.le_of_succ_le hm)
        (fun i : Fin m ↦ ρ i.succ)).A'.IsUpperHessenberg :=
      (isUnitaryHessenbergPencil_iff.mp hUHP_prev).1
    let prev := insertTopPoles A U m (Nat.le_of_succ_le hm) (fun i : Fin m ↦ ρ i.succ)
    let up := chasePoleUpSteps prev.A' prev.U' m hm'
    have hreg_p : ∀ p : Fin (n + 1), (p : ℕ) ≤ m → HasRegularSubdiag prev.A' prev.U'.toMatrix p :=
      fun p _ ↦ hreg_prev p
    have hA_up : up.A'.IsUpperHessenberg :=
      chasePoleUpSteps_isUpperHessenberg hA_prev prev.U' m hm' hreg_p
    have hreg_up : ∀ p : Fin (n + 1), HasRegularSubdiag up.A' up.U'.toMatrix p :=
      fun p ↦ (chasePoleUpSteps_hasRegularSubdiag_iff hA_prev prev.U' m hm' hreg_p p).mpr
        (hreg_prev _)
    have hp0_up : projPole up.A' up.U'.toMatrix 0 = ⊤ := by
      rw [chasePoleUpSteps_projPole hA_prev prev.U' m hm' hreg_p 0, chasePolePerm_symm_zero]
      exact hge_prev ⟨m, Nat.lt_succ_of_le hm'⟩ le_rfl
    have hs0_up : up.U'.s 0 = 0 := by
      rwa [projPole_eq_top_iff, up.U'.toMatrix_subdiag] at hp0_up
    have hnd_up : up.A' 0 0 * up.U'.s 0 ≠ up.A' 1 0 * up.U'.c 0 :=
      top_indep_of_s_zero_and_reg hs0_up (hreg_up 0)
    rw [insertTopPoles_succ]
    refine ⟨typeOneTop_isUnitaryHessenbergPencil hA_up up.U' (ρ 0),
      fun p ↦ Fin.cases (typeOneTop_hasRegularSubdiag_zero_of_indep hnd_up (ρ 0))
        (fun k ↦ (typeOneTop_hasRegularSubdiag_succ_iff up.A' up.U' (ρ 0) k).mpr
          (hreg_up k.succ)) p,
      fun i ↦ ?_, fun p hp ↦ ?_⟩
    · cases i using Fin.cases with
      | zero =>
        have h0 : (⟨((0 : Fin (m + 1)) : ℕ), by omega⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0]
        exact ⟨typeOneTop_projPole_zero_of_indep hnd_up (ρ 0),
          typeOneTop_subdiagPole_zero_of_indep hnd_up (ρ 0)⟩
      | succ j =>
        let k : Fin n := ⟨(j : ℕ), by omega⟩
        have hidx : (⟨(j.succ : ℕ), by omega⟩ : Fin (n + 1)) = k.succ := by ext; simp [k]
        have hk_lt : (k : ℕ) < m := j.isLt
        have hcs : k.castSucc = ⟨(j : ℕ), by omega⟩ := rfl
        rw [hidx, typeOneTop_projPole_succ, typeOneTop_subdiagPole_succ,
          chasePoleUpSteps_projPole hA_prev prev.U' m hm' hreg_p k.succ,
          chasePoleUpSteps_subdiagPole hA_prev prev.U' m hm' hreg_p k.succ,
          chasePolePerm_symm_succ_of_lt hm' hk_lt, hcs]
        exact hlt_prev j
    · cases p using Fin.cases with
      | zero => simp at hp
      | succ k =>
        have hk_gt : m < (k.succ : ℕ) := by omega
        rw [typeOneTop_projPole_succ,
          chasePoleUpSteps_projPole hA_prev prev.U' m hm' hreg_p k.succ,
          chasePolePerm_symm_of_gt hm' hk_gt]
        exact hge_prev k.succ (Nat.le_of_lt hk_gt)

/-- Specialization of `insertTopPoles_hessenbergTriangular_spec` to the standard initial pencil
`(A, DescendingCores.one (n + 1) 𝕜)` for any unreduced upper Hessenberg matrix `A`. -/
theorem insertTopPoles_one_spec
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} (hA : A.IsUpperHessenberg)
    (hsub : ∀ p : Fin (n + 1), A p.succ p.castSucc ≠ 0)
    (m : ℕ) (hm : m ≤ n + 1) (ρ : Fin m → 𝕜) :
    let res := insertTopPoles A (DescendingCores.one (n + 1) 𝕜) m hm ρ
    AreUnitarilyEquiv A 1 res.A' res.U'.toMatrix ∧
      IsUnitaryHessenbergPencil res.A' res.U'.toMatrix ∧
      (∀ p : Fin (n + 1), HasRegularSubdiag res.A' res.U'.toMatrix p) ∧
      (∀ i : Fin m,
        projPole res.A' res.U'.toMatrix ⟨(i : ℕ), by omega⟩ = ↑(ρ i) ∧
          subdiagPole res.A' res.U'.toMatrix ⟨(i : ℕ), by omega⟩ = ρ i) ∧
      (∀ p : Fin (n + 1), m ≤ (p : ℕ) → projPole res.A' res.U'.toMatrix p = ⊤) := by
  have hs : ∀ p : Fin (n + 1), (DescendingCores.one (n + 1) 𝕜).s p = 0 := fun p ↦ by
    rw [← (DescendingCores.one (n + 1) 𝕜).toMatrix_subdiag p, DescendingCores.one_toMatrix,
      Matrix.one_apply_ne Fin.castSucc_lt_succ.ne']
  have heq := insertTopPoles_areUnitarilyEquiv A (DescendingCores.one (n + 1) 𝕜) m hm ρ
  rw [DescendingCores.one_toMatrix] at heq
  obtain ⟨hUHP, hreg, hlt, hge⟩ :=
    insertTopPoles_hessenbergTriangular_spec hA hs hsub m hm ρ
  exact ⟨heq, hUHP, hreg, hlt, hge⟩

end MultishiftInsertion

end Papers.arxiv_2411_17671
