module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_02895.BorderedLU

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Constructive Exact-Zero-Pivot Bordered LU Algorithm (Section 4.1, Algorithm 1)

Formalizes Algorithm 1 (`\label{alg:LU-2}`, lines 1537--1588) of Meerbergen & Wang
(`arXiv:2411.02895`, Section 4.1) for `n × m` matrices with `m ≤ n` over any field `𝕜` with
`StarRing 𝕜`, proving full inductive step invariants, exact rank detection `r = m - A.rank`, and
the square-case bordered LU factorization `P * fromBlocks A W Vᴴ 0 * Q = L * U`.

## Main declarations

* `BorderedLUIter`, `borderedLUStep`, `borderedLULoop`, `borderedLUFactor`: constructive
  exact-zero-pivot Algorithm 1.
* `borderedLUFactor_correct`: complete inductive correctness and rank detection `A.rank = m - r`
  and `r = m - A.rank` for rectangular `m ≤ n` inputs.
* `borderedLUFactor_square`: specialization to square `n × n` matrices with `W = α • P₂₁ᴴ`,
  connecting Algorithm 1 directly to `borderedLU_PnLU` and `borderedLU_rank_eq` (`Theorem 4.3`).
* `borderedLUFactor_exists`: constructive existence of the full bordered LU factorization for any
  square matrix `A`.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 4.1,
  Algorithm 1 (`\label{alg:LU-2}`, lines 1529--1588).

## Formalization Notes

* Erratum 4 (`README.md#formalization-notes`): Algorithm 1 line 1578 prints
  `W = α P_{n+1:n_m, 1:n_m-n}^*`; when
  `m = n` the correct formula is `W = α • P_{n+1:n_m, 1:n}^* = α • P₂₁ᴴ` (used in
  `borderedLUFactor_square` and `borderedLU_choose_W`). See `RectangularPencils.lean` for
  the `m ≤ n` rectangular extension and `ExamplesAndErrata.lean` for the counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix

section Algorithm

/-- Iterate of constructive exact-zero-pivot Algorithm 1 on an `n × m`
matrix over `𝕜`. -/
structure BorderedLUIter (n m : ℕ) (𝕜 : Type*) where
  /-- Current border width `r`. -/
  r : ℕ
  /-- Row permutation on `Fin n ⊕ Fin r`. -/
  σP : Equiv.Perm (Fin n ⊕ Fin r)
  /-- Column permutation on `Fin m`. -/
  σQ : Equiv.Perm (Fin m)
  /-- Border matrix `V` of size `m × r`. -/
  V : Matrix (Fin m) (Fin r) 𝕜
  /-- Unit lower-triangular factor `L` of size `(n + r) × (n + r)`. -/
  L : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜
  /-- Working upper factor `U` of size `(n + r) × m`. -/
  U : Matrix (Fin n ⊕ Fin r) (Fin m) 𝕜

private lemma permMatrix_mul_apply {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (σ : Equiv.Perm α) (M : Matrix α β 𝕜) (i : α) (j : β) :
    (σ.permMatrix 𝕜 * M) i j = M (σ i) j := by
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_permMatrix_apply {α β 𝕜 : Type*} [Fintype β] [DecidableEq β] [Semiring 𝕜]
    (M : Matrix α β 𝕜) (σ : Equiv.Perm β) (i : α) (j : β) :
    (M * σ.permMatrix 𝕜) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro c _ hc
    have hne : σ c ≠ j := fun h ↦ hc (by rw [← h, Equiv.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma elim_mul_inv {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Ring 𝕜]
    (i₀ : α) (m : α → 𝕜) (hm₀ : m i₀ = 0) :
    (Matrix.of fun x y ↦ (if x = y then (1 : 𝕜) else 0) + (if y = i₀ then m x else 0)) *
      (Matrix.of fun x y ↦ (if x = y then 1 else 0) - (if y = i₀ then m x else 0)) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∀ k : α,
      ((if x = k then (1 : 𝕜) else 0) + (if k = i₀ then m x else 0)) *
        ((if k = y then 1 else 0) - (if y = i₀ then m k else 0)) =
      (if k = x then (if k = y then 1 else 0) else 0) -
        (if k = x then (if y = i₀ then m k else 0) else 0) +
      ((if k = i₀ then (if k = y then m x else 0) else 0) -
        (if k = i₀ then (if y = i₀ then m x * m k else 0) else 0)) := by
    intro k
    have h1 : (if x = k then (1 : 𝕜) else 0) * (if k = y then 1 else 0) =
        if k = x then (if k = y then 1 else 0) else 0 := by
      by_cases hkx : k = x
      · subst hkx; simp
      · simp [hkx, Ne.symm hkx]
    have h2 : (if x = k then (1 : 𝕜) else 0) * (if y = i₀ then m k else 0) =
        if k = x then (if y = i₀ then m k else 0) else 0 := by
      by_cases hkx : k = x
      · subst hkx; simp
      · simp [hkx, Ne.symm hkx]
    have h3 : (if k = i₀ then m x else 0) * (if k = y then 1 else 0) =
        if k = i₀ then (if k = y then m x else 0) else 0 := by
      by_cases h : k = i₀ <;> by_cases h' : k = y <;> simp [h, h']
    have h4 : (if k = i₀ then m x else 0) * (if y = i₀ then m k else 0) =
        if k = i₀ then (if y = i₀ then m x * m k else 0) else 0 := by
      by_cases h : k = i₀ <;> by_cases h' : y = i₀ <;> simp [h, h']
    rw [add_mul, mul_sub, mul_sub, h1, h2, h3, h4]
  simp only [Matrix.of_apply, hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm₀, mul_zero]
  by_cases hy : y = i₀
  · simp [hy]
  · simp [hy, Ne.symm hy]

private lemma swap_unitLowerTriangular_and_tail {n r k : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {M : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜}
    (hM : (M.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular)
    (hM_tail : ∀ x y : Fin n ⊕ Fin r, k ≤ (finSumFinEquiv y).val →
      M x y = if x = y then 1 else 0)
    {u v : Fin n ⊕ Fin r}
    (hu : k ≤ (finSumFinEquiv u).val) (hv : k ≤ (finSumFinEquiv v).val) :
    let Sw := Equiv.swap u v
    let M' := Sw.permMatrix 𝕜 * M * Sw.permMatrix 𝕜
    ((M'.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular) ∧
      (∀ x y : Fin n ⊕ Fin r, k ≤ (finSumFinEquiv y).val → M' x y = if x = y then 1 else 0) := by
  intro Sw M'
  have hM'_entry : ∀ x y, M' x y = M (Sw x) (Sw y) := fun x y ↦ by
    simp only [M', permMatrix_mul_apply, mul_permMatrix_apply]; rfl
  have hSw_ge : ∀ y, k ≤ (finSumFinEquiv y).val → k ≤ (finSumFinEquiv (Sw y)).val := by
    intro y hy
    by_cases hyu : y = u
    · subst hyu; simpa [Sw] using hv
    · by_cases hyv : y = v
      · subst hyv; simpa [Sw] using hu
      · simpa [Sw, Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
  have htail' : ∀ x y, k ≤ (finSumFinEquiv y).val → M' x y = if x = y then 1 else 0 := by
    intro x y hy
    rw [hM'_entry, hM_tail (Sw x) (Sw y) (hSw_ge y hy)]
    simp [Sw.injective.eq_iff]
  have hSw_lt : ∀ x, (finSumFinEquiv x).val < k → Sw x = x := fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)
  refine ⟨(Matrix.isUnitLowerTriangular_def _).mpr ⟨?_, ?_⟩, htail'⟩
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    let x := finSumFinEquiv.symm i; let y := finSumFinEquiv.symm j
    change M' x y = 0
    by_cases hky : k ≤ j.val
    · rw [htail' x y (by simpa [y] using hky)]
      simp [show x ≠ y from fun h ↦ ne_of_lt hij' (finSumFinEquiv.symm.injective h)]
    · have hjk : j.val < k := Nat.lt_of_not_le hky
      rw [hM'_entry, hSw_lt x (by simpa [x] using Nat.lt_trans (Fin.lt_def.mp hij') hjk),
        hSw_lt y (by simpa [y] using hjk)]
      exact hM.apply_of_lt hij'
  · intro i
    let x := finSumFinEquiv.symm i
    change M' x x = 1
    by_cases hki : k ≤ i.val
    · simp [htail' x x (by simpa [x] using hki)]
    · rw [hM'_entry, hSw_lt x (by simpa [x] using Nat.lt_of_not_le hki)]
      exact hM.apply_diag i

/-- Non-breakdown pivot/elimination step of Algorithm 1: swaps pivot
`(p_r, p_c)` into position `(k, k)` and eliminates below row `k` in column `k`. -/
def borderedLUStepPivot {n m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (hm : m ≤ n) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜)
    (p_r : Fin n ⊕ Fin s.r) (p_c : Fin m) : BorderedLUIter n m 𝕜 :=
  let i_row : Fin n ⊕ Fin s.r := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
  let i_col : Fin m := ⟨k, hk⟩
  let SwR := Equiv.swap i_row p_r
  let SwC := Equiv.swap i_col p_c
  let L_piv := SwR.permMatrix 𝕜 * s.L * SwR.permMatrix 𝕜
  let U_piv := SwR.permMatrix 𝕜 * s.U * SwC.permMatrix 𝕜
  let mVec : Fin n ⊕ Fin s.r → 𝕜 := fun x ↦
    if k < (finSumFinEquiv x).val then U_piv x i_col / U_piv i_row i_col else 0
  let E_elim : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
    Matrix.of fun x y ↦ (if x = y then 1 else 0) + (if y = i_row then mVec x else 0)
  let E_elim_inv : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
    Matrix.of fun x y ↦ (if x = y then 1 else 0) - (if y = i_row then mVec x else 0)
  { r := s.r, σP := s.σP * SwR, σQ := SwC * s.σQ, V := s.V,
    L := L_piv * E_elim, U := E_elim_inv * U_piv }

/-- Definitional expansion of `borderedLUStepPivot`. -/
theorem borderedLUStepPivot_def {n m : ℕ} {𝕜 : Type*} [Field 𝕜]
    (hm : m ≤ n) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜)
    (p_r : Fin n ⊕ Fin s.r) (p_c : Fin m) :
    borderedLUStepPivot hm k hk s p_r p_c =
      let i_row : Fin n ⊕ Fin s.r := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
      let i_col : Fin m := ⟨k, hk⟩
      let SwR := Equiv.swap i_row p_r
      let SwC := Equiv.swap i_col p_c
      let L_piv := SwR.permMatrix 𝕜 * s.L * SwR.permMatrix 𝕜
      let U_piv := SwR.permMatrix 𝕜 * s.U * SwC.permMatrix 𝕜
      let mVec : Fin n ⊕ Fin s.r → 𝕜 := fun x ↦
        if k < (finSumFinEquiv x).val then U_piv x i_col / U_piv i_row i_col else 0
      let E_elim : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
        Matrix.of fun x y ↦ (if x = y then 1 else 0) + (if y = i_row then mVec x else 0)
      let E_elim_inv : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
        Matrix.of fun x y ↦ (if x = y then 1 else 0) - (if y = i_row then mVec x else 0)
      { r := s.r, σP := s.σP * SwR, σQ := SwC * s.σQ, V := s.V,
        L := L_piv * E_elim, U := E_elim_inv * U_piv } :=
  rfl

/-- Breakdown border-extension step of Algorithm 1: appends row
`α • e_k^*` to `U` and column `star α • e_{σQ⁻¹ k}` to `V`, extends `σP` and `L`, and swaps
row `k` with the appended border row `Sum.inr (Fin.last s.r)`. -/
def borderedLUStepBreakdown {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (α : 𝕜) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜) :
    BorderedLUIter n m 𝕜 :=
  let r' := s.r + 1
  let i_row' : Fin n ⊕ Fin r' := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
  let i_last : Fin n ⊕ Fin r' := Sum.inr (Fin.last s.r)
  let i_col : Fin m := ⟨k, hk⟩
  let SwR := Equiv.swap i_row' i_last
  let V' : Matrix (Fin m) (Fin r') 𝕜 :=
    Matrix.of fun x b ↦ Fin.lastCases (if x = s.σQ.symm i_col then star α else 0) (s.V x) b
  let L_ext : Matrix (Fin n ⊕ Fin r') (Fin n ⊕ Fin r') 𝕜 :=
    (fromBlocks s.L 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)).reindex
      (borderExtEquiv n s.r) (borderExtEquiv n s.r)
  let U_ext : Matrix (Fin n ⊕ Fin r') (Fin m) 𝕜 :=
    (fromRows s.U (Matrix.of fun (_ : Fin 1) j ↦ if j = i_col then α else 0)).reindex
      (borderExtEquiv n s.r) (Equiv.refl (Fin m))
  { r := r', σP := extendBorderPerm s.σP * SwR, σQ := s.σQ, V := V',
    L := SwR.permMatrix 𝕜 * L_ext * SwR.permMatrix 𝕜, U := SwR.permMatrix 𝕜 * U_ext }

/-- Definitional expansion of `borderedLUStepBreakdown`. -/
theorem borderedLUStepBreakdown_def {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (α : 𝕜) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜) :
    borderedLUStepBreakdown hm α k hk s =
      let r' := s.r + 1
      let i_row' : Fin n ⊕ Fin r' := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
      let i_last : Fin n ⊕ Fin r' := Sum.inr (Fin.last s.r)
      let i_col : Fin m := ⟨k, hk⟩
      let SwR := Equiv.swap i_row' i_last
      let V' : Matrix (Fin m) (Fin r') 𝕜 :=
        Matrix.of fun x b ↦
          Fin.lastCases (if x = s.σQ.symm i_col then star α else 0) (s.V x) b
      let L_ext : Matrix (Fin n ⊕ Fin r') (Fin n ⊕ Fin r') 𝕜 :=
        (fromBlocks s.L 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)).reindex
          (borderExtEquiv n s.r) (borderExtEquiv n s.r)
      let U_ext : Matrix (Fin n ⊕ Fin r') (Fin m) 𝕜 :=
        (fromRows s.U (Matrix.of fun (_ : Fin 1) j ↦ if j = i_col then α else 0)).reindex
          (borderExtEquiv n s.r) (Equiv.refl (Fin m))
      { r := r', σP := extendBorderPerm s.σP * SwR, σQ := s.σQ, V := V',
        L := SwR.permMatrix 𝕜 * L_ext * SwR.permMatrix 𝕜,
        U := SwR.permMatrix 𝕜 * U_ext } :=
  rfl

/-- Image of the newly appended border row `Fin.last s.r` under `σP` after a breakdown step. -/
theorem borderedLUStepBreakdown_σP_inr_last {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (α : 𝕜) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜) :
    (borderedLUStepBreakdown hm α k hk s).σP (Sum.inr (Fin.last s.r)) =
      extendBorderPerm s.σP (Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩) := by
  change (extendBorderPerm s.σP *
      Equiv.swap (Sum.inl (⟨k, lt_of_lt_of_le hk hm⟩ : Fin n) : Fin n ⊕ Fin (s.r + 1))
        (Sum.inr (Fin.last s.r)))
    (Sum.inr (Fin.last s.r)) = _
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- One step (`k < m`) of exact-zero-pivot Algorithm 1: if the active
submatrix `{k..n+r-1} × {k..m-1}` has a nonzero pivot `(p_r, p_c)`, perform row/column swaps
and Gaussian elimination; otherwise append row `α • e_k^*` to `U` and column
`star α • e_{σQ⁻¹ k}` to `V`, extend `σP` and `L`, and swap row `k` with `Sum.inr (Fin.last r)`. -/
def borderedLUStep {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (α : 𝕜) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜) :
    BorderedLUIter n m 𝕜 :=
  if h : ∃ idx : Fin (n + s.r), k ≤ idx.val ∧
      ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0 then
    let rIdx := Fin.find (fun idx : Fin (n + s.r) ↦
      k ≤ idx.val ∧ ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0) h
    let p_r : Fin n ⊕ Fin s.r := finSumFinEquiv.symm rIdx
    let hc : ∃ c : Fin m, k ≤ c.val ∧ s.U p_r c ≠ 0 := (Fin.find_spec h).2
    let p_c : Fin m := Fin.find (fun c : Fin m ↦ k ≤ c.val ∧ s.U p_r c ≠ 0) hc
    borderedLUStepPivot hm k hk s p_r p_c
  else
    borderedLUStepBreakdown hm α k hk s

/-- Definitional expansion of `borderedLUStep`. -/
theorem borderedLUStep_def {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (α : 𝕜) (k : ℕ) (hk : k < m) (s : BorderedLUIter n m 𝕜) :
    borderedLUStep hm α k hk s =
      if h : ∃ idx : Fin (n + s.r), k ≤ idx.val ∧
          ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0 then
        let rIdx := Fin.find (fun idx : Fin (n + s.r) ↦
          k ≤ idx.val ∧ ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0) h
        let p_r : Fin n ⊕ Fin s.r := finSumFinEquiv.symm rIdx
        let hc : ∃ c : Fin m, k ≤ c.val ∧ s.U p_r c ≠ 0 := (Fin.find_spec h).2
        let p_c : Fin m := Fin.find (fun c : Fin m ↦ k ≤ c.val ∧ s.U p_r c ≠ 0) hc
        borderedLUStepPivot hm k hk s p_r p_c
      else
        borderedLUStepBreakdown hm α k hk s :=
  rfl

/-- Run `k` steps (`0 ≤ k ≤ m`) of exact-zero-pivot Algorithm 1. -/
def borderedLULoop {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (α : 𝕜) :
    (k : ℕ) → k ≤ m → BorderedLUIter n m 𝕜
  | 0, _ => { r := 0, σP := 1, σQ := 1, V := 0, L := 1, U := fromRows A 0 }
  | k + 1, hk => borderedLUStep hm α k hk (borderedLULoop hm A α k (Nat.le_of_succ_le hk))

/-- Run the full `m`-step exact-zero-pivot Algorithm 1 on `A`. -/
def borderedLUFactor {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (α : 𝕜) :
    BorderedLUIter n m 𝕜 :=
  borderedLULoop hm A α m (le_refl m)

private structure BorderedLUInv {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (k : ℕ) (hk : k ≤ m)
    (s : BorderedLUIter n m 𝕜) : Prop where
  hr : s.r ≤ k
  hfac : s.σP.permMatrix 𝕜 * fromRows A s.Vᴴ * s.σQ.permMatrix 𝕜 = s.L * s.U
  hperm : BorderedPermInvariant k s.σP
  hL_unit : (s.L.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular
  hL_tail : ∀ x y : Fin n ⊕ Fin s.r, k ≤ (finSumFinEquiv y).val →
    s.L x y = if x = y then 1 else 0
  hU_sub : ∀ (x : Fin n ⊕ Fin s.r) (j : Fin m), j.val < k → j.val < (finSumFinEquiv x).val →
    s.U x j = 0
  hU_diag : ∀ j : Fin m, (hj : j.val < k) →
    s.U (Sum.inl ⟨j.val, lt_of_lt_of_le (lt_of_lt_of_le hj hk) hm⟩) j ≠ 0
  hL_bd_row : ∀ (a : Fin n) (b : Fin s.r) (y : Fin n ⊕ Fin s.r),
    s.σP (Sum.inl a) = Sum.inr b → s.L (Sum.inl a) y = if Sum.inl a = y then 1 else 0
  hL_bd_col : ∀ (a : Fin n) (b : Fin s.r) (x : Fin n ⊕ Fin s.r),
    s.σP (Sum.inl a) = Sum.inr b → s.L x (Sum.inl a) = if x = Sum.inl a then 1 else 0

private lemma borderedLUInv_init {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (α : 𝕜) :
    BorderedLUInv hm A 0 (Nat.zero_le m) (borderedLULoop hm A α 0 (Nat.zero_le m)) := by
  change BorderedLUInv hm A 0 (Nat.zero_le m)
    { r := 0, σP := 1, σQ := 1, V := 0, L := 1, U := fromRows A 0 }
  refine ⟨le_rfl, ?_, borderedPermInvariant_one n, ?_, ?_,
    fun _ _ hj _ ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
    fun _ b ↦ b.elim0, fun _ b ↦ b.elim0⟩
  · rw [Matrix.permMatrix_one, Matrix.permMatrix_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.conjTranspose_zero]
  · have h1 : (1 : Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) 𝕜).reindex
        finSumFinEquiv finSumFinEquiv = 1 := by
      ext i j; simp [Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff]
    rw [h1]
    exact Matrix.isUnitLowerTriangular_one
  · intro x y _
    dsimp only
    rw [Matrix.one_apply]

private lemma borderedLUInv_step_pivot_aux {n m : ℕ} {𝕜 : Type*} [Field 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜)
    {k : ℕ} (hk : k < m) {s : BorderedLUIter n m 𝕜}
    (inv : BorderedLUInv hm A k (Nat.le_of_succ_le hk) s)
    (p_r : Fin n ⊕ Fin s.r) (p_c : Fin m)
    (hpr_ge : k ≤ (finSumFinEquiv p_r).val) (hpc_ge : k ≤ p_c.val) (hpiv : s.U p_r p_c ≠ 0) :
    BorderedLUInv hm A (k + 1) hk (borderedLUStepPivot hm k hk s p_r p_c) := by
  dsimp [borderedLUStepPivot]
  let i_row : Fin n ⊕ Fin s.r := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
  let i_col : Fin m := ⟨k, hk⟩
  let SwR := Equiv.swap i_row p_r
  let SwC := Equiv.swap i_col p_c
  let L_piv := SwR.permMatrix 𝕜 * s.L * SwR.permMatrix 𝕜
  let U_piv := SwR.permMatrix 𝕜 * s.U * SwC.permMatrix 𝕜
  let mVec : Fin n ⊕ Fin s.r → 𝕜 := fun x ↦
    if k < (finSumFinEquiv x).val then U_piv x i_col / U_piv i_row i_col else 0
  let E_elim : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
    Matrix.of fun x y ↦ (if x = y then 1 else 0) + (if y = i_row then mVec x else 0)
  let E_elim_inv : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜 :=
    Matrix.of fun x y ↦ (if x = y then 1 else 0) - (if y = i_row then mVec x else 0)
  have hir : (finSumFinEquiv i_row).val = k := rfl
  have hm₀ : mVec i_row = 0 := by simp [mVec, hir]
  have hL_piv := swap_unitLowerTriangular_and_tail inv.hL_unit inv.hL_tail
    (le_of_eq hir.symm) hpr_ge
  have hE_mul : E_elim * E_elim_inv = 1 := elim_mul_inv i_row mVec hm₀
  have hU_piv_entry : ∀ x j, U_piv x j = s.U (SwR x) (SwC j) := fun x j ↦ by
    simp only [U_piv, permMatrix_mul_apply, mul_permMatrix_apply]; rfl
  have hpiv_ne : U_piv i_row i_col ≠ 0 := by
    rw [hU_piv_entry]; simpa [SwR, SwC] using hpiv
  have hU'_entry : ∀ x j, (E_elim_inv * U_piv) x j = U_piv x j - mVec x * U_piv i_row j := by
    intro x j
    rw [Matrix.mul_apply]
    simp only [E_elim_inv, Matrix.of_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single i_row]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hSwC_lt : ∀ j : Fin m, j.val < k → SwC j = j := fun j hj ↦
    Equiv.swap_apply_of_ne_of_ne
      (fun h1 ↦ by have := congrArg Fin.val h1; dsimp [i_col] at this; omega)
      (fun h2 ↦ by subst h2; exact absurd hpc_ge (not_le_of_gt hj))
  have hSwR_lt : ∀ x, (finSumFinEquiv x).val < k → SwR x = x := fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h1 ↦ by subst h1; omega) (fun h2 ↦ by subst h2; omega)
  have hSwR_ge : ∀ x, k ≤ (finSumFinEquiv x).val → k ≤ (finSumFinEquiv (SwR x)).val := by
    intro x hx
    by_cases h1 : x = i_row
    · subst h1; simpa [SwR] using hpr_ge
    · by_cases h2 : x = p_r
      · subst h2; simp [SwR, hir]
      · simpa [SwR, Equiv.swap_apply_of_ne_of_ne h1 h2] using hx
  have hbd_fix : ∀ (a : Fin n) (b : Fin s.r), (s.σP * SwR) (Sum.inl a) = Sum.inr b →
      SwR (Sum.inl a) = Sum.inl a ∧ a.val < k ∧ s.σP (Sum.inl a) = Sum.inr b := by
    intro a b hσ
    rw [Equiv.Perm.mul_apply] at hσ
    have hne1 : SwR (Sum.inl a) ≠ i_row := fun heq ↦ by
      obtain ⟨a', ha'⟩ := inv.hperm.1 ⟨k, lt_of_lt_of_le hk hm⟩ le_rfl
      rw [heq, ha'] at hσ; exact Sum.inl_ne_inr hσ
    have hne2 : SwR (Sum.inl a) ≠ p_r := fun heq ↦ by
      have hp_inl : ∃ a', s.σP p_r = Sum.inl a' := by
        cases hp : p_r with
        | inl a0 => exact inv.hperm.1 a0 (by simpa [hp] using hpr_ge)
        | inr b0 => exact inv.hperm.2 b0
      obtain ⟨a', ha'⟩ := hp_inl; rw [heq, ha'] at hσ; exact Sum.inl_ne_inr hσ
    have hfix : SwR (Sum.inl a) = Sum.inl a := by
      by_cases hia : Sum.inl a = i_row
      · rw [hia] at hne2; exact (hne2 (by simp [SwR])).elim
      · by_cases hpa : Sum.inl a = p_r
        · rw [hpa] at hne1; exact (hne1 (by simp [SwR])).elim
        · exact Equiv.swap_apply_of_ne_of_ne hia hpa
    rw [hfix] at hσ
    have halt : a.val < k := by
      by_contra hge
      obtain ⟨a', ha'⟩ := inv.hperm.1 a (Nat.le_of_not_lt hge)
      rw [ha'] at hσ; exact Sum.inl_ne_inr hσ
    exact ⟨hfix, halt, hσ⟩
  refine ⟨le_trans inv.hr (Nat.le_succ k), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hSwR_sq : SwR.permMatrix 𝕜 * SwR.permMatrix 𝕜 = 1 := by
      rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
    calc (s.σP * SwR).permMatrix 𝕜 * fromRows A s.Vᴴ * (SwC * s.σQ).permMatrix 𝕜
        = (SwR.permMatrix 𝕜 * s.σP.permMatrix 𝕜) * fromRows A s.Vᴴ *
            (s.σQ.permMatrix 𝕜 * SwC.permMatrix 𝕜) := by
          simp only [Matrix.permMatrix_mul]
      _ = SwR.permMatrix 𝕜 * (s.σP.permMatrix 𝕜 * fromRows A s.Vᴴ * s.σQ.permMatrix 𝕜) *
            SwC.permMatrix 𝕜 := by simp only [Matrix.mul_assoc]
      _ = SwR.permMatrix 𝕜 * (s.L * s.U) * SwC.permMatrix 𝕜 := by rw [inv.hfac]
      _ = (SwR.permMatrix 𝕜 * s.L) *
            ((1 : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜) *
              (s.U * SwC.permMatrix 𝕜)) := by
          rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (SwR.permMatrix 𝕜 * s.L) * ((SwR.permMatrix 𝕜 * SwR.permMatrix 𝕜) *
            (s.U * SwC.permMatrix 𝕜)) := by rw [hSwR_sq]
      _ = L_piv * U_piv := by simp only [L_piv, U_piv, Matrix.mul_assoc]
      _ = (L_piv * E_elim) * (E_elim_inv * U_piv) := by
          calc L_piv * U_piv
              = L_piv * ((1 : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜) * U_piv) := by
                rw [Matrix.one_mul]
            _ = L_piv * ((E_elim * E_elim_inv) * U_piv) := by rw [hE_mul]
            _ = (L_piv * E_elim) * (E_elim_inv * U_piv) := by simp only [Matrix.mul_assoc]
  · refine borderedPermInvariant_swap (lt_of_lt_of_le hk hm) inv.hperm ?_
    cases hp : p_r with
    | inl a0 => exact Or.inl ⟨a0, rfl, by rw [hp] at hpr_ge; exact hpr_ge⟩
    | inr b0 => exact Or.inr ⟨b0, rfl⟩
  · have hE_unit : (E_elim.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular := by
      refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨?_, ?_⟩
      · intro i j hij
        have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
        change E_elim (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
        have hne : i ≠ j := ne_of_lt hij'
        by_cases hj : finSumFinEquiv.symm j = i_row
        · have hjv : j.val = k := by
            rw [← congrArg Fin.val (Equiv.apply_symm_apply finSumFinEquiv j), hj, hir]
          have hi_lt : ¬ k < i.val := not_lt_of_gt (lt_of_lt_of_eq hij' hjv)
          have hi_ne : finSumFinEquiv.symm i ≠ i_row := fun h ↦ by
            have hiv : i.val = k := by
              rw [← congrArg Fin.val (Equiv.apply_symm_apply finSumFinEquiv i), h, hir]
            omega
          change (if finSumFinEquiv.symm i = finSumFinEquiv.symm j then (1 : 𝕜) else 0) +
            (if finSumFinEquiv.symm j = i_row then mVec (finSumFinEquiv.symm i) else 0) = 0
          simp only [hj, hi_ne, ↓reduceIte, mVec, Equiv.apply_symm_apply, hi_lt, add_zero]
        · have hne' : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
            finSumFinEquiv.symm.injective.ne hne
          change (if finSumFinEquiv.symm i = finSumFinEquiv.symm j then (1 : 𝕜) else 0) +
            (if finSumFinEquiv.symm j = i_row then mVec (finSumFinEquiv.symm i) else 0) = 0
          simp only [hne', ↓reduceIte, hj, add_zero]
      · intro i
        change (if finSumFinEquiv.symm i = finSumFinEquiv.symm i then (1 : 𝕜) else 0) +
          (if finSumFinEquiv.symm i = i_row then mVec (finSumFinEquiv.symm i) else 0) = 1
        by_cases hi : finSumFinEquiv.symm i = i_row
        · simp [hi, hm₀]
        · simp [hi]
    have hre : (L_piv * E_elim).reindex finSumFinEquiv finSumFinEquiv =
        L_piv.reindex finSumFinEquiv finSumFinEquiv *
          E_elim.reindex finSumFinEquiv finSumFinEquiv := by
      simpa only [Matrix.reindex_apply] using
        (Matrix.submatrix_mul_equiv L_piv E_elim finSumFinEquiv.symm finSumFinEquiv.symm
          finSumFinEquiv.symm).symm
    rw [hre]; exact hL_piv.1.mul hE_unit
  · intro x y hy
    have hy_ne : y ≠ i_row := fun h ↦ by subst h; omega
    change (L_piv * E_elim) x y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · have hEy : E_elim y y = 1 := by
        change (if y = y then (1 : 𝕜) else 0) + (if y = i_row then mVec y else 0) = 1
        simp [hy_ne]
      rw [hEy, mul_one]
      exact hL_piv.2 x y (Nat.le_of_succ_le hy)
    · intro z _ hzy
      have hEzy : E_elim z y = 0 := by
        change (if z = y then (1 : 𝕜) else 0) + (if y = i_row then mVec z else 0) = 0
        simp [hzy, hy_ne]
      rw [hEzy, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x j hj hxj
    change (E_elim_inv * U_piv) x j = 0
    rw [hU'_entry]
    by_cases hjk : j.val < k
    · have hU1 : U_piv x j = 0 := by
        rw [hU_piv_entry, hSwC_lt j hjk]
        by_cases hxk : (finSumFinEquiv x).val < k
        · rw [hSwR_lt x hxk]; exact inv.hU_sub x j hjk hxj
        · exact inv.hU_sub (SwR x) j hjk
            (lt_of_lt_of_le hjk (hSwR_ge x (Nat.le_of_not_lt hxk)))
      have hU2 : U_piv i_row j = 0 := by
        rw [hU_piv_entry, hSwC_lt j hjk]
        exact inv.hU_sub (SwR i_row) j hjk
          (lt_of_lt_of_le hjk (hSwR_ge i_row (le_of_eq hir.symm)))
      rw [hU1, hU2, mul_zero, sub_zero]
    · have hjeq : j = i_col := Fin.ext (by dsimp [i_col]; omega)
      subst hjeq
      dsimp [i_col] at hxj
      have hm_val : mVec x = U_piv x i_col / U_piv i_row i_col := by simp [mVec, hxj]
      rw [hm_val, div_mul_cancel₀ _ hpiv_ne, sub_self]
  · intro j hj
    change (E_elim_inv * U_piv) _ j ≠ 0
    rw [hU'_entry]
    by_cases hjk : j.val < k
    · let x : Fin n ⊕ Fin s.r :=
        Sum.inl ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk) hm⟩
      have hxk : ¬ k < (finSumFinEquiv x).val := by simpa [x] using not_lt_of_gt hjk
      have hm0 : mVec x = 0 := by simp [mVec, hxk]
      rw [hm0, zero_mul, sub_zero, hU_piv_entry, hSwR_lt x (by simpa [x] using hjk),
        hSwC_lt j hjk]
      exact inv.hU_diag j hjk
    · have hjeq : j = i_col := Fin.ext (by dsimp [i_col]; omega)
      subst hjeq
      have hxeq : (Sum.inl ⟨i_col.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk)
          hm⟩ : Fin n ⊕ Fin s.r) = i_row := rfl
      rw [hxeq, hm₀, zero_mul, sub_zero]; exact hpiv_ne
  · intro a b y hσ
    change (s.σP * SwR) (Sum.inl a) = Sum.inr b at hσ
    obtain ⟨hfix, halt, hσ0⟩ := hbd_fix a b hσ
    have hLpiv_row : ∀ z, L_piv (Sum.inl a) z = if Sum.inl a = z then 1 else 0 := fun z ↦ by
      simp only [L_piv, permMatrix_mul_apply, mul_permMatrix_apply]
      change s.L (SwR (Sum.inl a)) (SwR z) = _
      rw [hfix, inv.hL_bd_row a b (SwR z) hσ0]
      by_cases hz : Sum.inl a = z
      · rw [← hz, hfix]
      · have hne : Sum.inl a ≠ SwR z := fun h ↦ hz (SwR.injective (hfix.trans h))
        simp [hz, hne]
    change (L_piv * E_elim) (Sum.inl a) y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl a)]
    · rw [hLpiv_row (Sum.inl a)]
      simp only [↓reduceIte, one_mul]
      change (if Sum.inl a = y then (1 : 𝕜) else 0) +
        (if y = i_row then mVec (Sum.inl a) else 0) = _
      by_cases hy : y = i_row
      · subst hy
        have hm_val : mVec (Sum.inl a) = 0 := by simp [mVec, not_lt_of_gt halt]
        simp [hm_val]
      · simp [hy]
    · intro z _ hza; rw [hLpiv_row z]; simp [hza.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a b x hσ
    change (s.σP * SwR) (Sum.inl a) = Sum.inr b at hσ
    obtain ⟨hfix, halt, hσ0⟩ := hbd_fix a b hσ
    have hne : (Sum.inl a : Fin n ⊕ Fin s.r) ≠ i_row := fun h ↦ by
      have hval := congrArg Fin.val (Sum.inl.inj h)
      dsimp [i_row] at hval
      omega
    change (L_piv * E_elim) x (Sum.inl a) = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl a)]
    · have hEaa : E_elim (Sum.inl a) (Sum.inl a) = 1 := by
        change (if (Sum.inl a : Fin n ⊕ Fin s.r) = Sum.inl a then (1 : 𝕜) else 0) +
          (if (Sum.inl a : Fin n ⊕ Fin s.r) = i_row then mVec (Sum.inl a) else 0) = 1
        simp [hne]
      rw [hEaa, mul_one]
      simp only [L_piv, permMatrix_mul_apply, mul_permMatrix_apply]
      have hsym : SwR.symm (Sum.inl a) = Sum.inl a := by
        simpa [SwR, Equiv.symm_swap] using hfix
      rw [hsym, inv.hL_bd_col a b (SwR x) hσ0]
      by_cases hx : x = Sum.inl a
      · rw [hx, hfix]
      · have hne' : SwR x ≠ Sum.inl a := fun h ↦ hx (SwR.injective (h.trans hfix.symm))
        simp [hx, hne']
    · intro z _ hza
      have hEza : E_elim z (Sum.inl a) = 0 := by
        change (if z = Sum.inl a then (1 : 𝕜) else 0) +
          (if (Sum.inl a : Fin n ⊕ Fin s.r) = i_row then mVec z else 0) = 0
        simp [hza, hne]
      rw [hEza, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma borderedLUInv_step_pivot {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (α : 𝕜)
    {k : ℕ} (hk : k < m) {s : BorderedLUIter n m 𝕜}
    (inv : BorderedLUInv hm A k (Nat.le_of_succ_le hk) s)
    (h : ∃ idx : Fin (n + s.r), k ≤ idx.val ∧
      ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0) :
    BorderedLUInv hm A (k + 1) hk (borderedLUStep hm α k hk s) := by
  dsimp [borderedLUStep]
  simp only [h]
  have hr_spec := Fin.find_spec h
  have hc_spec := Fin.find_spec hr_spec.2
  refine borderedLUInv_step_pivot_aux hm A hk inv _ _ ?_ hc_spec.1 hc_spec.2
  simpa using hr_spec.1

private lemma borderedLUInv_step_breakdown {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) {α : 𝕜} (hα : α ≠ 0)
    {k : ℕ} (hk : k < m) {s : BorderedLUIter n m 𝕜}
    (inv : BorderedLUInv hm A k (Nat.le_of_succ_le hk) s)
    (h : ¬ ∃ idx : Fin (n + s.r), k ≤ idx.val ∧
      ∃ c : Fin m, k ≤ c.val ∧ s.U (finSumFinEquiv.symm idx) c ≠ 0) :
    BorderedLUInv hm A (k + 1) hk (borderedLUStep hm α k hk s) := by
  dsimp [borderedLUStep, borderedLUStepBreakdown]
  simp only [h]
  have hU_zero : ∀ (x : Fin n ⊕ Fin s.r) (j : Fin m),
      k ≤ (finSumFinEquiv x).val → k ≤ j.val → s.U x j = 0 := fun x j hx hj ↦ by
    by_contra heq
    exact h ⟨finSumFinEquiv x, hx, j, hj, by simpa using heq⟩
  let r' := s.r + 1
  let e := borderExtEquiv n s.r
  let i_row' : Fin n ⊕ Fin r' := Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩
  let i_last : Fin n ⊕ Fin r' := Sum.inr (Fin.last s.r)
  let i_col : Fin m := ⟨k, hk⟩
  let SwR := Equiv.swap i_row' i_last
  let V' : Matrix (Fin m) (Fin r') 𝕜 :=
    Matrix.of fun x b ↦ Fin.lastCases (if x = s.σQ.symm i_col then star α else 0) (s.V x) b
  let L_ext : Matrix (Fin n ⊕ Fin r') (Fin n ⊕ Fin r') 𝕜 :=
    (fromBlocks s.L 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)).reindex e e
  let U_ext : Matrix (Fin n ⊕ Fin r') (Fin m) 𝕜 :=
    (fromRows s.U (Matrix.of fun (_ : Fin 1) j ↦ if j = i_col then α else 0)).reindex
      e (Equiv.refl (Fin m))
  have he_inl_val : ∀ x₀ : Fin n ⊕ Fin s.r,
      (finSumFinEquiv (e (Sum.inl x₀))).val = (finSumFinEquiv x₀).val := by
    intro x₀; cases x₀ <;> rfl
  have he_last : e (Sum.inr 0) = i_last := rfl
  have hilast_val : (finSumFinEquiv i_last).val = n + s.r := rfl
  have hir_val : (finSumFinEquiv i_row').val = k := rfl
  have he_lt_last : ∀ x₀ : Fin n ⊕ Fin s.r, (finSumFinEquiv (e (Sum.inl x₀))).val < n + s.r := by
    intro x₀; rw [he_inl_val]; exact (finSumFinEquiv x₀).isLt
  have hL_ext_eq : ∀ a b, L_ext (e a) (e b) = match a, b with
      | Sum.inl x₀, Sum.inl y₀ => s.L x₀ y₀
      | Sum.inr _, Sum.inr _ => 1
      | _, _ => 0 := by
    intro a b
    rcases a with x₀ | a₀ <;> rcases b with y₀ | b₀ <;>
      simp [L_ext, Matrix.reindex_apply, Fin.fin_one_eq_zero]
  have hL_ext_unit : (L_ext.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨?_, ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
      obtain ⟨a, ha⟩ := e.surjective (finSumFinEquiv.symm i)
      obtain ⟨b, hb⟩ := e.surjective (finSumFinEquiv.symm j)
      change L_ext (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
      rw [← ha, ← hb, hL_ext_eq]
      rcases a with x₀ | a₀ <;> rcases b with y₀ | b₀
      · have hxlt : finSumFinEquiv x₀ < finSumFinEquiv y₀ := by
          change (finSumFinEquiv x₀).val < (finSumFinEquiv y₀).val
          have ha' : (finSumFinEquiv (e (Sum.inl x₀))).val = i.val := by
            rw [ha]; simp
          have hb' : (finSumFinEquiv (e (Sum.inl y₀))).val = j.val := by
            rw [hb]; simp
          rw [← he_inl_val x₀, ← he_inl_val y₀, ha', hb']; exact hij'
        dsimp only
        simpa [Matrix.reindex_apply] using inv.hL_unit.apply_of_lt hxlt
      · rfl
      · exfalso
        have ha' : finSumFinEquiv (e (Sum.inr a₀)) = i := by rw [ha]; simp
        have hb' : finSumFinEquiv (e (Sum.inl y₀)) = j := by rw [hb]; simp
        have h1 : (finSumFinEquiv (e (Sum.inr a₀))).val = n + s.r := by
          rw [Fin.fin_one_eq_zero a₀, he_last, hilast_val]
        have hi_eq : i.val = n + s.r := by
          rw [← congrArg Fin.val ha', h1]
        have hj_lt : j.val < n + s.r := by
          rw [← congrArg Fin.val hb']; exact he_lt_last y₀
        exact absurd (lt_trans hij' hj_lt) (by rw [hi_eq]; exact lt_irrefl _)
      · rw [Fin.fin_one_eq_zero a₀] at ha
        rw [Fin.fin_one_eq_zero b₀] at hb
        exact absurd (ha.symm.trans hb) (finSumFinEquiv.symm.injective.ne (ne_of_lt hij'))
    · intro i
      obtain ⟨a, ha⟩ := e.surjective (finSumFinEquiv.symm i)
      change L_ext (finSumFinEquiv.symm i) (finSumFinEquiv.symm i) = 1
      rw [← ha, hL_ext_eq]
      rcases a with x₀ | a₀
      · dsimp only
        simpa [Matrix.reindex_apply] using inv.hL_unit.apply_diag (finSumFinEquiv x₀)
      · rfl
  have hL_ext_tail : ∀ x y : Fin n ⊕ Fin r', k ≤ (finSumFinEquiv y).val →
      L_ext x y = if x = y then 1 else 0 := by
    intro x y hy; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    rw [hL_ext_eq]; rcases a with x₀ | a₀ <;> rcases b with y₀ | b₀
    · rw [he_inl_val] at hy; simpa [e.injective.eq_iff] using inv.hL_tail x₀ y₀ hy
    · simp [e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · rw [Fin.fin_one_eq_zero a₀, Fin.fin_one_eq_zero b₀]; simp
  have hL_piv := swap_unitLowerTriangular_and_tail hL_ext_unit hL_ext_tail
    (le_of_eq hir_val.symm)
    (by rw [hilast_val]; exact le_trans (le_of_lt hk) (le_trans hm (Nat.le_add_right n s.r)))
  have hU_ext_inl : ∀ (x₀ : Fin n ⊕ Fin s.r) j, U_ext (e (Sum.inl x₀)) j = s.U x₀ j :=
    fun x₀ j ↦ by simp [U_ext]
  have hU_ext_last : ∀ j, U_ext i_last j = if j = i_col then α else 0 := fun j ↦ by
    rw [← he_last]; simp [U_ext]
  have hfac_ext : (extendBorderPerm s.σP).permMatrix 𝕜 * fromRows A V'ᴴ * s.σQ.permMatrix 𝕜 =
      L_ext * U_ext := by
    ext x j; rw [Matrix.mul_assoc, permMatrix_mul_apply, mul_permMatrix_apply]
    obtain ⟨z, rfl⟩ := e.surjective x
    have hV'_inl : ∀ y₀ c, (fromRows A V'ᴴ) (e (Sum.inl y₀)) c = (fromRows A s.Vᴴ) y₀ c :=
      fun y₀ c ↦ by cases y₀ with | inl a => rfl | inr b => simp [e, V']
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    rcases z with x₀ | z₀
    · have hex : extendBorderPerm s.σP (e (Sum.inl x₀)) = e (Sum.inl (s.σP x₀)) :=
        extendBorderPerm_apply_borderExtEquiv_inl s.σP x₀
      have hlhs : (fromRows A s.Vᴴ) (s.σP x₀) (s.σQ.symm j) = (s.L * s.U) x₀ j := by
        simpa [permMatrix_mul_apply, mul_permMatrix_apply] using congrFun (congrFun inv.hfac x₀) j
      rw [hex, hV'_inl, hlhs]
      simp only [hL_ext_eq, hU_ext_inl, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Matrix.mul_apply]
    · rw [Fin.fin_one_eq_zero z₀, he_last, extendBorderPerm_inr_last s.σP]
      have hlhs : (fromRows A V'ᴴ) i_last (s.σQ.symm j) = if j = i_col then α else 0 := by
        simp only [i_last, fromRows_apply_inr, Matrix.conjTranspose_apply, V', Matrix.of_apply,
          Fin.lastCases_last]
        by_cases hjc : j = i_col
        · subst hjc; simp
        · have hne : s.σQ.symm j ≠ s.σQ.symm i_col := fun h ↦ hjc (s.σQ.symm.injective h)
          simp [hjc, hne]
      have hU_last' : U_ext (e (Sum.inr 0)) j = if j = i_col then α else 0 := by
        rw [he_last]; exact hU_ext_last j
      rw [hlhs, ← he_last, Fin.sum_univ_one]
      simp only [hL_ext_eq, hU_last', zero_mul, Finset.sum_const_zero, zero_add, one_mul]
  refine ⟨Nat.succ_le_succ inv.hr, ?_, ?_, hL_piv.1,
    fun x y hy ↦ hL_piv.2 x y (Nat.le_of_succ_le hy), ?_, ?_, ?_, ?_⟩
  · have hSwR_sq : SwR.permMatrix 𝕜 * SwR.permMatrix 𝕜 = 1 := by
      rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
    calc (extendBorderPerm s.σP * SwR).permMatrix 𝕜 * fromRows A V'ᴴ * s.σQ.permMatrix 𝕜
        = SwR.permMatrix 𝕜 * ((extendBorderPerm s.σP).permMatrix 𝕜 * fromRows A V'ᴴ *
            s.σQ.permMatrix 𝕜) := by simp only [Matrix.permMatrix_mul, Matrix.mul_assoc]
      _ = SwR.permMatrix 𝕜 * (L_ext * U_ext) := by rw [hfac_ext]
      _ = SwR.permMatrix 𝕜 *
            (L_ext * ((1 : Matrix (Fin n ⊕ Fin r') (Fin n ⊕ Fin r') 𝕜) * U_ext)) := by
          rw [Matrix.one_mul]
      _ = SwR.permMatrix 𝕜 * (L_ext * ((SwR.permMatrix 𝕜 * SwR.permMatrix 𝕜) * U_ext)) := by
          rw [hSwR_sq]
      _ = (SwR.permMatrix 𝕜 * L_ext * SwR.permMatrix 𝕜) * (SwR.permMatrix 𝕜 * U_ext) := by
          simp only [Matrix.mul_assoc]
  · exact borderedPermInvariant_extend_swap (lt_of_lt_of_le hk hm) inv.hperm
  · intro x j hj hxj
    change (SwR.permMatrix 𝕜 * U_ext) x j = 0; rw [permMatrix_mul_apply]
    by_cases hxi : x = i_last
    · subst hxi; simp only [SwR, Equiv.swap_apply_right]
      have hU_inl : U_ext i_row' j = s.U (Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩) j :=
        hU_ext_inl (Sum.inl ⟨k, lt_of_lt_of_le hk hm⟩) j
      rw [hU_inl]
      by_cases hjk : j.val < k
      · exact inv.hU_sub _ j hjk (by simpa using hjk)
      · have hjeq : j = i_col := Fin.ext (by dsimp [i_col]; omega)
        subst hjeq; exact hU_zero _ _ (by simp) (le_refl k)
    · by_cases hxr : x = i_row'
      · subst hxr; simp only [SwR, Equiv.swap_apply_left, hU_ext_last]
        have hjk : j.val < k := by simpa [hir_val] using hxj
        have hjne : j ≠ i_col := fun hq ↦ by subst hq; exact absurd hjk (lt_irrefl _)
        simp [hjne]
      · rw [Equiv.swap_apply_of_ne_of_ne hxr hxi]
        obtain ⟨z, hz⟩ := e.surjective x
        rcases z with x₀ | z₀
        · rw [← hz, hU_ext_inl]
          have hx₀_val : j.val < (finSumFinEquiv x₀).val := by
            rw [← he_inl_val x₀, hz]; exact hxj
          by_cases hjk : j.val < k
          · exact inv.hU_sub x₀ j hjk hx₀_val
          · have hjeq : j = i_col := Fin.ext (by dsimp [i_col]; omega)
            subst hjeq; exact hU_zero x₀ i_col (le_of_lt hx₀_val) (le_refl k)
        · exact (hxi (by rw [← hz, Fin.fin_one_eq_zero z₀, he_last])).elim
  · intro j hj
    change (SwR.permMatrix 𝕜 * U_ext) _ j ≠ 0; rw [permMatrix_mul_apply]
    by_cases hjk : j.val < k
    · let x : Fin n ⊕ Fin r' :=
        Sum.inl ⟨j.val, lt_of_lt_of_le (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk) hm⟩
      have hx1 : x ≠ i_row' := fun h ↦ by
        have := congrArg Fin.val (Sum.inl.inj h); dsimp [x] at this; omega
      have hSw : SwR x = x := Equiv.swap_apply_of_ne_of_ne hx1 Sum.inl_ne_inr
      change U_ext (SwR x) j ≠ 0; rw [hSw]
      have hxe : x = e (Sum.inl (Sum.inl ⟨j.val, lt_of_lt_of_le (lt_trans hjk hk) hm⟩)) := rfl
      rw [hxe, hU_ext_inl]; exact inv.hU_diag j hjk
    · have hjeq : j = i_col := Fin.ext (by dsimp [i_col]; omega)
      subst hjeq
      change U_ext (SwR i_row') i_col ≠ 0
      simp only [SwR, Equiv.swap_apply_left, hU_ext_last, ↓reduceIte]
      exact hα
  · intro a b y hσ
    change (extendBorderPerm s.σP * SwR) (Sum.inl a) = Sum.inr b at hσ
    rw [Equiv.Perm.mul_apply] at hσ
    change (SwR.permMatrix 𝕜 * L_ext * SwR.permMatrix 𝕜) (Sum.inl a) y = _
    simp only [permMatrix_mul_apply, mul_permMatrix_apply]
    change L_ext (SwR (Sum.inl a)) (SwR y) = _
    by_cases hia : Sum.inl a = i_row'
    · rw [hia, Equiv.swap_apply_left, ← he_last]
      obtain ⟨bz, hbz⟩ := e.surjective (SwR y)
      rw [← hbz, hL_ext_eq]
      rcases bz with y₀ | bz₀
      · have hlhs : i_last ≠ e (Sum.inl y₀) := fun hq ↦ by
          rw [← he_last] at hq; exact Sum.inr_ne_inl (e.injective hq)
        have hne : i_row' ≠ y := fun h ↦ by
          rw [← h, Equiv.swap_apply_left] at hbz; exact hlhs hbz.symm
        dsimp only; simp [hne]
      · rw [Fin.fin_one_eq_zero bz₀] at hbz
        have hy : y = i_row' := SwR.injective (by rw [← hbz, he_last]; simp [SwR])
        dsimp only; simp [hy]
    · have hfix : SwR (Sum.inl a) = Sum.inl a := Equiv.swap_apply_of_ne_of_ne hia Sum.inl_ne_inr
      rw [hfix, extendBorderPerm_inl] at hσ
      cases hσ0 : s.σP (Sum.inl a) with
      | inl _ => simp [hσ0] at hσ
      | inr b₀ =>
        have hinl : e (Sum.inl (Sum.inl a)) = (Sum.inl a : Fin n ⊕ Fin r') := rfl
        obtain ⟨bz, hbz⟩ := e.surjective (SwR y)
        conv_lhs => rw [hfix, ← hinl, ← hbz]
        rw [hL_ext_eq]
        rcases bz with y₀ | bz₀
        · dsimp only; rw [inv.hL_bd_row a b₀ y₀ hσ0]
          by_cases heq : Sum.inl a = y₀
          · have hy : y = Sum.inl a := SwR.injective (by rw [← hbz, ← heq, hinl, hfix])
            simp [heq, hy]
          · have hy : Sum.inl a ≠ y := fun h ↦ by
              rw [← h, hfix, ← hinl] at hbz; exact heq (Sum.inl.inj (e.injective hbz)).symm
            simp [heq, hy]
        · rw [Fin.fin_one_eq_zero bz₀] at hbz
          have hne : Sum.inl a ≠ y := fun h ↦ by
            rw [← h, hfix, ← hinl] at hbz; exact Sum.inr_ne_inl (e.injective hbz)
          simp [hne]
  · intro a b x hσ
    change (extendBorderPerm s.σP * SwR) (Sum.inl a) = Sum.inr b at hσ
    rw [Equiv.Perm.mul_apply] at hσ
    change (SwR.permMatrix 𝕜 * L_ext * SwR.permMatrix 𝕜) x (Sum.inl a) = _
    simp only [permMatrix_mul_apply, mul_permMatrix_apply]
    rw [show SwR.symm = SwR from Equiv.symm_swap _ _]
    by_cases hia : Sum.inl a = i_row'
    · rw [hia, Equiv.swap_apply_left, ← he_last]
      obtain ⟨az, haz⟩ := e.surjective (SwR x)
      rw [← haz, hL_ext_eq]
      rcases az with x₀ | az₀
      · have hlhs : e (Sum.inl x₀) ≠ i_last := fun hq ↦ by
          rw [← he_last] at hq; exact Sum.inl_ne_inr (e.injective hq)
        have hne : x ≠ i_row' := fun h ↦ by
          rw [h, Equiv.swap_apply_left] at haz; exact hlhs haz
        dsimp only; simp [hne]
      · rw [Fin.fin_one_eq_zero az₀] at haz
        have hx : x = i_row' := SwR.injective (by rw [← haz, he_last]; simp [SwR])
        dsimp only; simp [hx]
    · have hfix : SwR (Sum.inl a) = Sum.inl a := Equiv.swap_apply_of_ne_of_ne hia Sum.inl_ne_inr
      rw [hfix, extendBorderPerm_inl] at hσ
      cases hσ0 : s.σP (Sum.inl a) with
      | inl _ => simp [hσ0] at hσ
      | inr b₀ =>
        have hinl : e (Sum.inl (Sum.inl a)) = (Sum.inl a : Fin n ⊕ Fin r') := rfl
        obtain ⟨az, haz⟩ := e.surjective (SwR x)
        conv_lhs => rw [hfix, ← hinl, ← haz]
        rw [hL_ext_eq]
        rcases az with x₀ | az₀
        · dsimp only; rw [inv.hL_bd_col a b₀ x₀ hσ0]
          by_cases heq : x₀ = Sum.inl a
          · have hx : x = Sum.inl a := SwR.injective (by rw [← haz, heq, hinl, hfix])
            simp [heq, hx]
          · have hx : x ≠ Sum.inl a := fun h ↦ by
              rw [h, hfix, ← hinl] at haz; exact heq (Sum.inl.inj (e.injective haz))
            simp [heq, hx]
        · rw [Fin.fin_one_eq_zero az₀] at haz
          have hne : x ≠ Sum.inl a := fun h ↦ by
            rw [h, hfix, ← hinl] at haz; exact Sum.inr_ne_inl (e.injective haz)
          simp [hne]

private lemma borderedLUInv_loop {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) {α : 𝕜} (hα : α ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ m), BorderedLUInv hm A k hk (borderedLULoop hm A α k hk)
  | 0, _ => borderedLUInv_init hm A α
  | k + 1, hk => by
    have inv := borderedLUInv_loop hm A hα k (Nat.le_of_succ_le hk)
    by_cases h : ∃ idx : Fin (n + (borderedLULoop hm A α k (Nat.le_of_succ_le hk)).r),
        k ≤ idx.val ∧ ∃ c : Fin m, k ≤ c.val ∧
          (borderedLULoop hm A α k (Nat.le_of_succ_le hk)).U (finSumFinEquiv.symm idx) c ≠ 0
    · exact borderedLUInv_step_pivot hm A α hk inv h
    · exact borderedLUInv_step_breakdown hm A hα hk inv h

private lemma isUnit_permMatrix {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Field 𝕜]
    [StarRing 𝕜] (σ : Equiv.Perm α) : IsUnit (σ.permMatrix 𝕜) :=
  ⟨⟨σ.permMatrix 𝕜, (σ.permMatrix 𝕜)ᴴ,
    by rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one],
    by rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]⟩, rfl⟩

private lemma rank_borderedLU_eq {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) (s : BorderedLUIter n m 𝕜)
    (inv : BorderedLUInv hm A m (le_refl m) s) :
    IsUnit (Matrix.of fun (i j : Fin m) ↦
        s.U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j) ∧
      A.rank = m - s.r ∧ s.r = m - A.rank := by
  classical
  let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ s.U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
  have hU₁₁_tri : U₁₁.IsUpperTriangular := fun i j hij ↦ by
    have hij' : j.val < i.val := hij
    exact inv.hU_sub (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j j.isLt hij'
  have hU₁₁_det : U₁₁.det ≠ 0 :=
    hU₁₁_tri.det_ne_zero_iff.mpr fun j ↦ inv.hU_diag j j.isLt
  have hU₁₁_unit : IsUnit U₁₁ := (Matrix.isUnit_iff_isUnit_det U₁₁).mpr hU₁₁_det.isUnit
  have hP_unit : IsUnit (s.σP.permMatrix 𝕜) := isUnit_permMatrix s.σP
  have hQ_unit : IsUnit (s.σQ.permMatrix 𝕜) := isUnit_permMatrix s.σQ
  have hL_det : s.L.det ≠ 0 := by
    have hre : (s.L.reindex finSumFinEquiv finSumFinEquiv).det = 1 :=
      Matrix.det_of_isUnitLowerTriangular inv.hL_unit
    rw [Matrix.det_reindex_self] at hre
    rw [hre]; exact one_ne_zero
  have hU_rank : s.U.rank = m := by
    refine le_antisymm (Matrix.rank_le_card_width s.U |>.trans_eq (Fintype.card_fin m)) ?_
    let rEmb : Fin m ↪ Fin n ⊕ Fin s.r :=
      ⟨fun i ↦ Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))⟩
    have hsub_eq : s.U.submatrix rEmb (Function.Embedding.refl (Fin m)) = U₁₁ := rfl
    refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨rEmb, Function.Embedding.refl (Fin m), ?_⟩
    rw [hsub_eq]; exact hU₁₁_det
  have hAV_rank : (fromRows A s.Vᴴ).rank = m := by
    have hfac := inv.hfac
    have hr1 : (fromRows A s.Vᴴ).rank =
        (s.σP.permMatrix 𝕜 * fromRows A s.Vᴴ * s.σQ.permMatrix 𝕜).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hQ_unit),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit)]
    rw [hr1, hfac, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL_det.isUnit, hU_rank]
  have hm_le : m ≤ A.rank + s.r := by
    have hsplit : fromRows A s.Vᴴ =
        fromRows A (0 : Matrix (Fin s.r) (Fin m) 𝕜) +
          fromRows (0 : Matrix (Fin n) (Fin m) 𝕜) s.Vᴴ := by
      ext x j; rcases x with i | b <;> simp
    have h1 : (fromRows A (0 : Matrix (Fin s.r) (Fin m) 𝕜)).rank ≤ A.rank := by
      have hmul : fromRows A (0 : Matrix (Fin s.r) (Fin m) 𝕜) =
          fromRows (1 : Matrix (Fin n) (Fin n) 𝕜) 0 * A := by
        ext x j; rcases x with i | b <;> simp [Matrix.mul_apply, Matrix.one_apply]
      rw [hmul]; exact Matrix.rank_mul_le_right _ A
    have h2 : (fromRows (0 : Matrix (Fin n) (Fin m) 𝕜) s.Vᴴ).rank ≤ s.r := by
      have hmul : fromRows (0 : Matrix (Fin n) (Fin m) 𝕜) s.Vᴴ =
          fromRows 0 (1 : Matrix (Fin s.r) (Fin s.r) 𝕜) * s.Vᴴ := by
        ext x j; rcases x with i | b <;> simp [Matrix.mul_apply, Matrix.one_apply]
      rw [hmul]
      exact (Matrix.rank_mul_le_right _ s.Vᴴ).trans
        (Matrix.rank_le_card_height s.Vᴴ |>.trans_eq (Fintype.card_fin s.r))
    calc m = (fromRows A s.Vᴴ).rank := hAV_rank.symm
      _ ≤ (fromRows A (0 : Matrix (Fin s.r) (Fin m) 𝕜)).rank +
            (fromRows (0 : Matrix (Fin n) (Fin m) 𝕜) s.Vᴴ).rank := by
          rw [hsplit]; exact Matrix.rank_add_le _ _
      _ ≤ A.rank + s.r := Nat.add_le_add h1 h2
  have hA_le : A.rank ≤ m - s.r := by
    let M_set : Finset (Fin n ⊕ Fin s.r) :=
      Finset.univ.filter fun x ↦ (finSumFinEquiv x).val < m
    let B_set : Finset (Fin n ⊕ Fin s.r) :=
      Finset.univ.image fun b : Fin s.r ↦ s.σP.symm (Sum.inr b)
    let S_set : Finset (Fin n ⊕ Fin s.r) :=
      M_set.filter fun x ↦ ¬ ∃ b : Fin s.r, s.σP x = Sum.inr b
    have hB_sub : B_set ⊆ M_set := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hx_eq : s.σP.symm (Sum.inr b) with
      | inl a =>
        by_contra hge
        obtain ⟨a', ha'⟩ := inv.hperm.1 a (Nat.le_of_not_lt (by simpa [hx_eq] using hge))
        have hbad : Sum.inr b = Sum.inl a' := by
          calc Sum.inr b = s.σP (s.σP.symm (Sum.inr b)) := (s.σP.apply_symm_apply _).symm
            _ = Sum.inl a' := by rw [hx_eq, ha']
        exact Sum.inr_ne_inl hbad
      | inr b' =>
        obtain ⟨a', ha'⟩ := inv.hperm.2 b'
        have hbad : Sum.inr b = Sum.inl a' := by
          calc Sum.inr b = s.σP (s.σP.symm (Sum.inr b)) := (s.σP.apply_symm_apply _).symm
            _ = Sum.inl a' := by rw [hx_eq, ha']
        exact absurd hbad Sum.inr_ne_inl
    have hM_card : M_set.card = m := by
      refine (Finset.card_bij
        (fun x hx ↦ (⟨(finSumFinEquiv x).val, (Finset.mem_filter.mp hx).2⟩ : Fin m))
        ?_ ?_ ?_).trans (Finset.card_fin m)
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ heq
        exact finSumFinEquiv.injective (Fin.ext (Fin.mk.inj heq))
      · intro j _
        refine ⟨finSumFinEquiv.symm ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_trans hm
          (Nat.le_add_right n s.r))⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · ext; simp
    have hB_card : B_set.card = s.r := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (s.σP.symm.injective h)),
        Finset.card_fin]
    have hS_eq : S_set = M_set \ B_set := by
      ext x
      simp only [S_set, B_set, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun ⟨b, hb⟩ ↦ hnot ⟨b, by rw [← hb, s.σP.apply_symm_apply]⟩⟩
      · rintro ⟨hx, hnot⟩
        exact ⟨hx, fun ⟨b, hb⟩ ↦ hnot ⟨b, by rw [← hb, s.σP.symm_apply_apply]⟩⟩
    have hS_card : S_set.card = m - s.r := by
      rw [hS_eq, Finset.card_sdiff_of_subset hB_sub, hM_card, hB_card]
    let eS : Fin (m - s.r) ≃ S_set :=
      (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    have hP_orth : (s.σP.permMatrix 𝕜)ᴴ * s.σP.permMatrix 𝕜 = 1 := by
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one]
    have hQ_orth : s.σQ.permMatrix 𝕜 * (s.σQ.permMatrix 𝕜)ᴴ = 1 := by
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    have hAV_eq : fromRows A s.Vᴴ =
        ((s.σP.permMatrix 𝕜)ᴴ * s.L) * (s.U * (s.σQ.permMatrix 𝕜)ᴴ) := by
      calc fromRows A s.Vᴴ
          = (1 : Matrix (Fin n ⊕ Fin s.r) (Fin n ⊕ Fin s.r) 𝕜) * fromRows A s.Vᴴ *
              (1 : Matrix (Fin m) (Fin m) 𝕜) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((s.σP.permMatrix 𝕜)ᴴ * s.σP.permMatrix 𝕜) * fromRows A s.Vᴴ *
              (s.σQ.permMatrix 𝕜 * (s.σQ.permMatrix 𝕜)ᴴ) := by rw [hP_orth, hQ_orth]
        _ = (s.σP.permMatrix 𝕜)ᴴ * (s.σP.permMatrix 𝕜 * fromRows A s.Vᴴ * s.σQ.permMatrix 𝕜) *
              (s.σQ.permMatrix 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (s.σP.permMatrix 𝕜)ᴴ * (s.L * s.U) * (s.σQ.permMatrix 𝕜)ᴴ := by rw [inv.hfac]
        _ = ((s.σP.permMatrix 𝕜)ᴴ * s.L) * (s.U * (s.σQ.permMatrix 𝕜)ᴴ) := by
            simp only [Matrix.mul_assoc]
    have hzero_term : ∀ (i : Fin n) (j : Fin m) (y : Fin n ⊕ Fin s.r), y ∉ S_set →
        ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) y * (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y j = 0 := by
      intro i j y hy
      by_cases hyM : (finSumFinEquiv y).val < m
      · have hyB : ∃ b : Fin s.r, s.σP y = Sum.inr b := by
          by_contra hnot
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyM⟩, hnot⟩)
        obtain ⟨b, hb⟩ := hyB
        have hy_inl : ∃ a : Fin n, y = Sum.inl a := by
          cases hyc : y with
          | inl a => exact ⟨a, rfl⟩
          | inr b' =>
            obtain ⟨a', ha'⟩ := inv.hperm.2 b'
            rw [hyc] at hb; exact absurd (hb.symm.trans ha') Sum.inr_ne_inl
        obtain ⟨a, rfl⟩ := hy_inl
        have hL0 : ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) (Sum.inl a) = 0 := by
          rw [Matrix.conjTranspose_permMatrix, permMatrix_mul_apply, Equiv.Perm.inv_def,
            inv.hL_bd_col a b (s.σP.symm (Sum.inl i)) hb]
          have hne : s.σP.symm (Sum.inl i) ≠ Sum.inl a := fun heq ↦ by
            have hbad : Sum.inl i = Sum.inr b := by
              calc Sum.inl i = s.σP (s.σP.symm (Sum.inl i)) := (s.σP.apply_symm_apply _).symm
                _ = Sum.inr b := by rw [heq, hb]
            exact Sum.inl_ne_inr hbad
          simp [hne]
        rw [hL0, zero_mul]
      · have hyU : (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y j = 0 := by
          rw [Matrix.conjTranspose_permMatrix, mul_permMatrix_apply]
          have hc_lt : ((s.σQ.symm)⁻¹ j).val < m := ((s.σQ.symm)⁻¹ j).isLt
          exact inv.hU_sub y _ hc_lt (lt_of_lt_of_le hc_lt (Nat.le_of_not_lt hyM))
        rw [hyU, mul_zero]
    let M_sub : Matrix (Fin n) (Fin (m - s.r)) 𝕜 :=
      Matrix.of fun i t ↦ ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) (eS t).1
    let N_sub : Matrix (Fin (m - s.r)) (Fin m) 𝕜 :=
      Matrix.of fun t j ↦ (s.U * (s.σQ.permMatrix 𝕜)ᴴ) (eS t).1 j
    have hA_fac : A = M_sub * N_sub := by
      ext i j
      have hij := congrFun (congrFun hAV_eq (Sum.inl i)) j
      change A i j = ∑ y : Fin n ⊕ Fin s.r,
        ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) y * (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y j at hij
      rw [hij, Matrix.mul_apply]
      calc ∑ y : Fin n ⊕ Fin s.r,
            ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) y * (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y j
          = ∑ y ∈ S_set, ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) y *
              (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y j := by
            rw [← Finset.sum_subset (Finset.subset_univ S_set)
              (fun y _ hy ↦ hzero_term i j y hy)]
        _ = ∑ y : S_set, ((s.σP.permMatrix 𝕜)ᴴ * s.L) (Sum.inl i) y.1 *
              (s.U * (s.σQ.permMatrix 𝕜)ᴴ) y.1 j := (Finset.sum_coe_sort S_set _).symm
        _ = ∑ t : Fin (m - s.r), M_sub i t * N_sub t j :=
            (Equiv.sum_comp eS _).symm
    exact (Matrix.rank_le_iff_exists_eq_mul A (m - s.r)).mpr ⟨M_sub, N_sub, hA_fac⟩
  have hr := inv.hr
  exact ⟨hU₁₁_unit, by omega, by omega⟩

/-- **Algorithm 1 correctness and rank detection**: for `m ≤ n`, `α ≠ 0`,
and `s := borderedLUFactor hm A α`, Algorithm 1 produces `s.r ≤ m` border columns such that
`P * [A; Vᴴ] * Q = L * U` with `P₂₂ = 0`, `L` unit lower triangular with identity columns `≥ m`,
`U` upper triangular on its top `m × m` block (`IsUnit U₁₁`) and zero below row `m`, and exact
rank detection `A.rank = m - s.r` (`s.r = m - A.rank`). -/
theorem borderedLUFactor_correct {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) {α : 𝕜} (hα : α ≠ 0) :
    let s := borderedLUFactor hm A α
    let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
      Matrix.of fun i j ↦ s.U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    s.r ≤ m ∧
      s.σP.permMatrix 𝕜 * fromRows A s.Vᴴ * s.σQ.permMatrix 𝕜 = s.L * s.U ∧
      (s.σP.permMatrix 𝕜).toBlocks₂₂ = 0 ∧
      (s.L.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular ∧
      (∀ x y : Fin n ⊕ Fin s.r, m ≤ (finSumFinEquiv y).val →
        s.L x y = if x = y then 1 else 0) ∧
      (∀ (x : Fin n ⊕ Fin s.r) (j : Fin m), j.val < (finSumFinEquiv x).val → s.U x j = 0) ∧
      (∀ j : Fin m, s.U (Sum.inl ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) j ≠ 0) ∧
      U₁₁.IsUpperTriangular ∧
      IsUnit U₁₁ ∧
      A.rank = m - s.r ∧
      s.r = m - A.rank := by
  dsimp only
  have inv := borderedLUInv_loop hm A hα m (le_refl m)
  obtain ⟨hU₁₁_unit, hrank1, hrank2⟩ := rank_borderedLU_eq hm A (borderedLUFactor hm A α) inv
  have hP₂₂ : ((borderedLUFactor hm A α).σP.permMatrix 𝕜).toBlocks₂₂ = 0 :=
    borderedPermInvariant_toBlocks₂₂_zero inv.hperm
  have hU₁₁_tri : (Matrix.of fun i j : Fin m ↦
      (borderedLUFactor hm A α).U
        (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j).IsUpperTriangular :=
    fun i j hij ↦ inv.hU_sub (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j j.isLt hij
  exact ⟨inv.hr, inv.hfac, hP₂₂, inv.hL_unit, inv.hL_tail,
    fun x j hj ↦ inv.hU_sub x j j.isLt hj, fun j ↦ inv.hU_diag j j.isLt,
    hU₁₁_tri, hU₁₁_unit, hrank1, hrank2⟩

/-- **Algorithm 1 permutation block invariant**: for `m ≤ n` and `α ≠ 0`, the row permutation
`(borderedLUFactor hm A α).σP` maps all original rows `≥ m` and all border rows into `Sum.inl`. -/
theorem borderedLUFactor_permInvariant {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A : Matrix (Fin n) (Fin m) 𝕜) {α : 𝕜} (hα : α ≠ 0) :
    BorderedPermInvariant m (borderedLUFactor hm A α).σP :=
  (borderedLUInv_loop hm A hα m (le_refl m)).hperm

/-- **Square-case Algorithm 1 factorization** (`\label{alg:LU-2}` + `\eqref{eq:PnLU}` +
Theorem `\label{th:rank AsigmaB}`): for `A : Matrix (Fin n) (Fin n) 𝕜` and `α ≠ 0`, setting
`W = α • P₂₁ᴴ` completes `borderedLUFactor (le_refl n) A α` into the invertible square
bordered LU factorization `P * fromBlocks A W Vᴴ 0 * Q = L * U` with `A.rank = n - s.r`. -/
theorem borderedLUFactor_square {n : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) {α : 𝕜} (hα : α ≠ 0) :
    let s := borderedLUFactor (le_refl n) A α
    let P := s.σP.permMatrix 𝕜
    let Qtilde := s.σQ.permMatrix 𝕜
    let L₁₁ := s.L.toBlocks₁₁
    let L₂₁ := s.L.toBlocks₂₁
    let U₁₁ : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ s.U (Sum.inl i) j
    let W := α • P.toBlocks₂₁ᴴ
    s.r ≤ n ∧
      P.toBlocks₂₂ = 0 ∧
      L₁₁.IsUnitLowerTriangular ∧
      U₁₁.IsUpperTriangular ∧
      IsUnit U₁₁ ∧
      s.L = fromBlocks L₁₁ 0 L₂₁ 1 ∧
      s.U = fromRows U₁₁ 0 ∧
      P * fromBlocks A W s.Vᴴ 0 * fromBlocks Qtilde 0 0 1 =
        fromBlocks L₁₁ 0 L₂₁ 1 * fromBlocks U₁₁ 0 0 (α • 1) ∧
      W.rank = s.r ∧
      IsUnit (fromBlocks A W s.Vᴴ 0) ∧
      A.rank = n - s.r ∧
      s.r = n - A.rank := by
  dsimp only
  set s := borderedLUFactor (le_refl n) A α
  set P := s.σP.permMatrix 𝕜
  set Qtilde := s.σQ.permMatrix 𝕜
  set L₁₁ := s.L.toBlocks₁₁
  set L₂₁ := s.L.toBlocks₂₁
  set U₁₁ : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ s.U (Sum.inl i) j
  set W := α • P.toBlocks₂₁ᴴ
  obtain ⟨hr, hfac, hP₂₂, hL_unit, hL_tail, hU_sub, _, hU₁₁_tri, hU₁₁_unit, hrank1, hrank2⟩ :=
    borderedLUFactor_correct (le_refl n) A hα
  have hL_eq : s.L = fromBlocks L₁₁ 0 L₂₁ 1 := by
    rw [← Matrix.fromBlocks_toBlocks s.L]
    congr 1
    · ext i b
      have hy : n ≤ (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin s.r)).val := by simp
      simpa [Matrix.toBlocks₁₂] using hL_tail (Sum.inl i) (Sum.inr b) hy
    · ext b₁ b₂
      have hy : n ≤ (finSumFinEquiv (Sum.inr b₂ : Fin n ⊕ Fin s.r)).val := by simp
      simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using hL_tail (Sum.inr b₁) (Sum.inr b₂) hy
  have hU_eq : s.U = fromRows U₁₁ 0 := by
    ext x j
    rcases x with i | b
    · rfl
    · simp only [fromRows_apply_inr, Matrix.zero_apply]
      exact hU_sub (Sum.inr b) j (lt_of_lt_of_le j.isLt (by simp))
  have hL₁₁_tri : L₁₁.IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij0 : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hij' : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin s.r) <
          finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin s.r) :=
        Fin.lt_def.mpr hij0
      have h0 := hL_unit.apply_of_lt hij'
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h0
      exact h0
    · have h0 := hL_unit.apply_diag (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin s.r))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h0
      exact h0
  have hP_mul : P * Pᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hleft : P * fromRows A s.Vᴴ * Qtilde =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin s.r) (Fin s.r) 𝕜) * fromRows U₁₁ 0 := by
    rw [hfac, hL_eq, hU_eq]
  have hPnLU : P * fromBlocks A W s.Vᴴ 0 * fromBlocks Qtilde 0 0 1 =
      fromBlocks L₁₁ 0 L₂₁ 1 * fromBlocks U₁₁ 0 0 (α • 1) :=
    borderedLU_PnLU hP_mul hP₂₂ α hleft
  have hW_rank : W.rank = s.r := by
    simpa [W] using borderedLU_W_full_rank hP_mul hP₂₂ hα
  have hAug_unit : IsUnit (fromBlocks A W s.Vᴴ 0) := by
    have hL_det1 : L₁₁.det = 1 := Matrix.det_of_isUnitLowerTriangular hL₁₁_tri
    have hL₁₁_unit : IsUnit L₁₁ :=
      (Matrix.isUnit_iff_isUnit_det L₁₁).mpr (by rw [hL_det1]; exact isUnit_one)
    have hL_blk : IsUnit (fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin s.r) (Fin s.r) 𝕜)) :=
      Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hL₁₁_unit, isUnit_one⟩
    have hα_unit : IsUnit (α • (1 : Matrix (Fin s.r) (Fin s.r) 𝕜)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (pow_ne_zero _ hα).isUnit
    have hU_blk : IsUnit (fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin s.r) (Fin s.r) 𝕜))) :=
      Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hU₁₁_unit, hα_unit⟩
    have hP_unit : IsUnit P := isUnit_permMatrix s.σP
    have hQ_blk : IsUnit (fromBlocks Qtilde 0 0 (1 : Matrix (Fin s.r) (Fin s.r) 𝕜)) :=
      Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_permMatrix s.σQ, isUnit_one⟩
    have hprod : IsUnit (P * fromBlocks A W s.Vᴴ 0 *
        fromBlocks Qtilde 0 0 (1 : Matrix (Fin s.r) (Fin s.r) 𝕜)) := by
      rw [hPnLU]; exact hL_blk.mul hU_blk
    obtain ⟨uP, huP⟩ := hP_unit
    obtain ⟨uQ, huQ⟩ := hQ_blk
    have hmid := ((Units.isUnit uP⁻¹).mul hprod).mul (Units.isUnit uQ⁻¹)
    simpa [← huP, ← huQ, mul_assoc] using hmid
  exact ⟨hr, hP₂₂, hL₁₁_tri, hU₁₁_tri, hU₁₁_unit, hL_eq, hU_eq, hPnLU, hW_rank, hAug_unit,
    hrank1, hrank2⟩

/-- **Existence of bordered LU factorization via Algorithm 1**: for every square matrix
`A : Matrix (Fin n) (Fin n) 𝕜` and scalar `α ≠ 0`, there exist `r = n - A.rank`, permutations
`σP`, `σQ`, borders `V`, `W`, unit lower triangular `L₁₁`, and invertible upper triangular `U₁₁`
satisfying `\eqref{eq:PnLU}` and `IsUnit (fromBlocks A W Vᴴ 0)`. -/
theorem borderedLUFactor_exists {n : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) {α : 𝕜} (hα : α ≠ 0) :
    ∃ (r : ℕ) (σP : Equiv.Perm (Fin n ⊕ Fin r)) (σQ : Equiv.Perm (Fin n))
      (V W : Matrix (Fin n) (Fin r) 𝕜)
      (L₁₁ : Matrix (Fin n) (Fin n) 𝕜) (L₂₁ : Matrix (Fin r) (Fin n) 𝕜)
      (U₁₁ : Matrix (Fin n) (Fin n) 𝕜),
      r = n - A.rank ∧
        L₁₁.IsUnitLowerTriangular ∧ U₁₁.IsUpperTriangular ∧ IsUnit U₁₁ ∧
        (σP.permMatrix 𝕜).toBlocks₂₂ = 0 ∧
        σP.permMatrix 𝕜 * fromBlocks A W Vᴴ 0 *
            fromBlocks (σQ.permMatrix 𝕜) 0 0 (1 : Matrix (Fin r) (Fin r) 𝕜) =
          fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin r) (Fin r) 𝕜) *
            fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin r) (Fin r) 𝕜)) ∧
        IsUnit (fromBlocks A W Vᴴ 0) := by
  classical
  obtain ⟨_, hP₂₂, hL₁₁_tri, hU₁₁_tri, hU₁₁_unit, _, _, hPnLU, _, hAug_unit, _, hrank2⟩ :=
    borderedLUFactor_square A hα
  exact ⟨_, _, _, _, _, _, _, _, hrank2, hL₁₁_tri, hU₁₁_tri, hU₁₁_unit, hP₂₂, hPnLU, hAug_unit⟩

end Algorithm

end Papers.arxiv_2411_02895
