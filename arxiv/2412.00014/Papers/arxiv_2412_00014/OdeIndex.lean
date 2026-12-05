module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lexicographic Tuple and Block Index Equivalences for Carleman Linearization

This module provides the index-arithmetic infrastructure for finite-dimensional Carleman
linearization following Section 2 of Tamás Á. Vaszary, *Carleman Linearization of Partial
Differential Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `finTupleEquiv`: recursive lexicographic equivalence `(Fin i → Fin n) ≃ Fin (n ^ i)` matching
  Mathlib's Kronecker product order `⊗ₖ`, together with coordinate and concatenation lemmas.
- `carlemanDim`: truncated state dimension $\Delta = \sum_{m=1}^N n^m$, with closed forms
  `carlemanDim_one_left` ($n = 1$) and `carlemanDim_eq_div` / `carlemanDim_cast_eq` ($n > 1$).
- `carlemanBlockEquiv`: block-index equivalence
  $(\Sigma\, m : \mathrm{Fin}\, N,\; \mathrm{Fin}(n^{m+1})) \simeq \mathrm{Fin}\,\Delta$.
- `packCarlemanVec`, `unpackCarlemanVec`, `packCarlemanMatrix`: flat-to-block packing and
  unpacking maps and blockwise matrix-vector multiplication compatibility.

## Source correspondence

- Lexicographic Kronecker ordering and truncated dimension $\Delta = n + n^2 + \cdots + n^N =
  \frac{n^{N+1} - n}{n - 1}$: Section 2 (`sec:formulation` and `sec:truncation_ODE`) of
  `arxiv.tex`.

## Formalization Notes

- For $n = 1$, the closed-form quotient $(n^{N+1} - n)/(n - 1)$ has denominator $0$; the
  summation definition gives $\Delta = N$ (`carlemanDim_one_left`).
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped Matrix

/-! ### Lexicographic tuple equivalences -/

@[simp]
private theorem val_finProdFinEquiv {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p : ℕ) = p.2.1 + n * p.1.1 := rfl

/-- Lexicographic equivalence `(Fin i → Fin n) ≃ Fin (n ^ i)` defined recursively via
`finProdFinEquiv` peeling off coordinate `0`, matching Mathlib's Kronecker product order. -/
def finTupleEquiv : (i n : ℕ) → (Fin i → Fin n) ≃ Fin (n ^ i)
  | 0, _ =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun x ↦ Fin.elim0 x
      right_inv := fun k ↦ Fin.ext (Nat.lt_one_iff.mp k.2).symm }
  | i + 1, n =>
    { toFun := fun α ↦ Fin.cast (Nat.pow_succ' (m := n) (n := i)).symm
        (finProdFinEquiv (α 0, finTupleEquiv i n (Fin.tail α)))
      invFun := fun k ↦
        let p := finProdFinEquiv.symm (Fin.cast (Nat.pow_succ' (m := n) (n := i)) k)
        Fin.cons p.1 ((finTupleEquiv i n).symm p.2)
      left_inv := fun _ ↦ by simp [Fin.cons_self_tail]
      right_inv := fun _ ↦ by ext; simp [Nat.mod_add_div] }

/-- Definitional equation for `finTupleEquiv` at length `0`. -/
theorem finTupleEquiv_zero_def (n : ℕ) (α : Fin 0 → Fin n) : finTupleEquiv 0 n α = 0 := rfl

/-- Definitional equation for `(finTupleEquiv 0 n).symm`. -/
theorem finTupleEquiv_symm_zero_def (n : ℕ) (k : Fin (n ^ 0)) :
    (finTupleEquiv 0 n).symm k = Fin.elim0 := rfl

/-- Definitional equation for `finTupleEquiv` at successor length `i + 1`. -/
theorem finTupleEquiv_succ_def (i n : ℕ) (α : Fin (i + 1) → Fin n) :
    finTupleEquiv (i + 1) n α = Fin.cast (Nat.pow_succ' (m := n) (n := i)).symm
      (finProdFinEquiv (α 0, finTupleEquiv i n (Fin.tail α))) := rfl

@[simp] theorem finTupleEquiv_succ (i n : ℕ) (α : Fin (i + 1) → Fin n) :
    finTupleEquiv (i + 1) n α = Fin.cast (Nat.pow_succ' (m := n) (n := i)).symm
      (finProdFinEquiv (α 0, finTupleEquiv i n (Fin.tail α))) := rfl

@[simp] theorem finTupleEquiv_symm_succ_zero (i n : ℕ) (k : Fin (n ^ (i + 1))) :
    (finTupleEquiv (i + 1) n).symm k 0 =
      (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ' (m := n) (n := i)) k)).1 := rfl

@[simp] theorem finTupleEquiv_symm_succ_tail (i n : ℕ) (k : Fin (n ^ (i + 1))) :
    Fin.tail ((finTupleEquiv (i + 1) n).symm k) =
      (finTupleEquiv i n).symm
        (finProdFinEquiv.symm (Fin.cast (Nat.pow_succ' (m := n) (n := i)) k)).2 := rfl

/-- Coordinate formula for `finTupleEquiv 2 n`. -/
theorem val_finTupleEquiv_two (n : ℕ) (α : Fin 2 → Fin n) :
    (finTupleEquiv 2 n α : ℕ) = (α 1 : ℕ) + n * (α 0 : ℕ) := by
  simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv, finTupleEquiv_zero_def,
    Fin.val_zero, Fin.tail]
  have h1 : α (Fin.succ 0) = α 1 := rfl
  rw [h1]; ring

/-- Casting the domain index length preserves the numeric value of `finTupleEquiv`. -/
theorem val_finTupleEquiv_cast_dom {m k n : ℕ} (hmk : m = k) (f : Fin k → Fin n) :
    (finTupleEquiv m n (fun i ↦ f (Fin.cast hmk i)) : ℕ) = (finTupleEquiv k n f : ℕ) := by
  subst hmk; rfl

/-- Splitting `(Fin (a + b) → Fin n)` into prefix `Fin a → Fin n` and suffix `Fin b → Fin n`
corresponds under `finTupleEquiv` to `finProdFinEquiv`. -/
theorem finTupleEquiv_add (a b n : ℕ) (γ : Fin (a + b) → Fin n) :
    finTupleEquiv (a + b) n γ = Fin.cast (pow_add n a b).symm (finProdFinEquiv
      (finTupleEquiv a n (fun k : Fin a ↦ γ (Fin.castAdd b k)),
       finTupleEquiv b n (fun k : Fin b ↦ γ (Fin.natAdd a k)))) := by
  induction a with
  | zero =>
    ext
    simp only [Fin.val_cast, val_finProdFinEquiv, finTupleEquiv_zero_def, Fin.val_zero,
      mul_zero, add_zero]
    have h1 : (fun k : Fin b ↦ γ (Fin.natAdd 0 k)) =
        fun k : Fin b ↦ γ (Fin.cast (zero_add b).symm k) := by ext k; congr 1; ext; simp
    rw [h1]; exact (val_finTupleEquiv_cast_dom (zero_add b).symm γ).symm
  | succ a ih =>
    ext; have h1 : (a + 1) + b = (a + b) + 1 := add_right_comm a 1 b
    rw [← val_finTupleEquiv_cast_dom h1.symm γ]
    simp only [finTupleEquiv_succ, Fin.val_cast, val_finProdFinEquiv]
    change (finTupleEquiv (a + b) n (fun i : Fin (a + b) ↦ γ (Fin.cast h1.symm i.succ)) : ℕ) +
        n ^ (a + b) * (γ (Fin.cast h1.symm 0) : ℕ) =
      (finTupleEquiv b n (fun k : Fin b ↦ γ (Fin.natAdd (a + 1) k)) : ℕ) +
        n ^ b * ((finTupleEquiv a n (fun k : Fin a ↦ γ (Fin.castAdd b k.succ)) : ℕ) +
          n ^ a * (γ (Fin.castAdd b 0) : ℕ))
    have hih := congr_arg Fin.val (ih (fun i : Fin (a + b) ↦ γ (Fin.cast h1.symm i.succ)))
    simp only [Fin.val_cast, val_finProdFinEquiv] at hih
    have h0 : γ (Fin.cast h1.symm 0) = γ (Fin.castAdd b 0) := congrArg γ (Fin.ext (by simp))
    have hsuf : (fun k : Fin b ↦ γ (Fin.cast h1.symm (Fin.natAdd a k).succ)) =
        fun k : Fin b ↦ γ (Fin.natAdd (a + 1) k) := by
      ext k; refine congrArg Fin.val (congrArg γ (Fin.ext ?_)); exact Nat.add_right_comm a k.1 1
    have hpre : (fun k : Fin a ↦ γ (Fin.cast h1.symm (Fin.castAdd b k).succ)) =
        fun k : Fin a ↦ γ (Fin.castAdd b k.succ) := rfl
    rw [hsuf, hpre] at hih; rw [hih, h0]
    have hpow : n ^ (a + b) = n ^ b * n ^ a := by rw [pow_add, mul_comm]
    rw [hpow]; ring

/-! ### Truncated Carleman state dimension and block packing -/

/-- Truncated Carleman state dimension $\Delta = \sum_{m=1}^N n^m$. -/
def carlemanDim (n N : ℕ) : ℕ := ∑ m : Fin N, n ^ (m.1 + 1)

/-- Definitional equation for `carlemanDim`. -/
theorem carlemanDim_def (n N : ℕ) : carlemanDim n N = ∑ m : Fin N, n ^ (m.1 + 1) := rfl

@[simp] theorem carlemanDim_zero (n : ℕ) : carlemanDim n 0 = 0 := by simp [carlemanDim]

@[simp] theorem carlemanDim_succ (n N : ℕ) :
    carlemanDim n (N + 1) = carlemanDim n N + n ^ (N + 1) := by
  simp [carlemanDim, Fin.sum_univ_castSucc]

/-- For scalar state dimension `n = 1`, `carlemanDim 1 N = N`. -/
@[simp] theorem carlemanDim_one_left (N : ℕ) : carlemanDim 1 N = N := by
  simp [carlemanDim]

/-- Geometric-series identity $(n - 1)\Delta = n^{N+1} - n$ for `1 ≤ n`. -/
theorem carlemanDim_mul_sub_one (n N : ℕ) (hn : 1 ≤ n) :
    (n - 1) * carlemanDim n N = n ^ (N + 1) - n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [carlemanDim_succ, mul_add, ih]
    have h1 : n ≤ n ^ (N + 1) := Nat.le_self_pow (Nat.succ_ne_zero N) n
    have h2 : n ^ (N + 1) ≤ n ^ (N + 2) := Nat.pow_le_pow_right hn (Nat.le_succ (N + 1))
    have h3 : n ≤ n ^ (N + 2) := h1.trans h2
    zify [hn, h1, h2, h3]; ring

/-- Closed-form natural-number division formula for `carlemanDim` when `1 < n`. -/
theorem carlemanDim_eq_div (n N : ℕ) (hn : 1 < n) :
    carlemanDim n N = (n ^ (N + 1) - n) / (n - 1) := by
  rw [← carlemanDim_mul_sub_one n N hn.le, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hn)]

/-- Closed-form real-valued geometric-series formula for `carlemanDim` when `1 < n`. -/
theorem carlemanDim_cast_eq (n N : ℕ) (hn : 1 < n) :
    (carlemanDim n N : ℝ) = ((n : ℝ) ^ (N + 1) - n) / (n - 1) := by
  have hnat := congr_arg (Nat.cast (R := ℝ)) (carlemanDim_mul_sub_one n N hn.le)
  have h1 : n ≤ n ^ (N + 1) := Nat.le_self_pow (Nat.succ_ne_zero N) n
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith
  rw [eq_div_iff hn1]; push_cast [hn.le, h1] at hnat; linarith

/-- Block-index equivalence `(Σ m : Fin N, Fin (n ^ (m.1 + 1))) ≃ Fin (carlemanDim n N)` built
recursively via `Fin.castAdd` and `Fin.natAdd`. -/
def carlemanBlockEquiv (n : ℕ) :
    (N : ℕ) → (Σ m : Fin N, Fin (n ^ (m.1 + 1))) ≃ Fin (carlemanDim n N)
  | 0 =>
    { toFun := fun p ↦ Fin.elim0 p.1
      invFun := fun k ↦ Fin.elim0 (Fin.cast (carlemanDim_zero n) k)
      left_inv := fun p ↦ Fin.elim0 p.1
      right_inv := fun k ↦ Fin.elim0 (Fin.cast (carlemanDim_zero n) k) }
  | N + 1 =>
    { toFun := fun p ↦
        Fin.cast (carlemanDim_succ n N).symm
          (Fin.lastCases
            (fun v ↦ Fin.natAdd (carlemanDim n N) v)
            (fun m v ↦ Fin.castAdd (n ^ (N + 1)) (carlemanBlockEquiv n N ⟨m, v⟩))
            p.1 p.2)
      invFun := fun k ↦
        Fin.addCases
          (fun idx ↦ let p := (carlemanBlockEquiv n N).symm idx; ⟨p.1.castSucc, p.2⟩)
          (fun v ↦ ⟨Fin.last N, v⟩)
          (Fin.cast (carlemanDim_succ n N) k)
      left_inv := fun ⟨m, v⟩ ↦ by
        induction m using Fin.lastCases with
        | last => simp
        | cast m =>
          simp only [Fin.lastCases_castSucc, Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_left]
          have h := (carlemanBlockEquiv n N).left_inv ⟨m, v⟩
          change (carlemanBlockEquiv n N).symm (carlemanBlockEquiv n N ⟨m, v⟩) = ⟨m, v⟩ at h
          rcases h1 : (carlemanBlockEquiv n N).symm (carlemanBlockEquiv n N ⟨m, v⟩) with
            ⟨m', v'⟩
          rw [h1] at h; cases h; rfl
      right_inv := fun k ↦ by
        generalize hk : Fin.cast (carlemanDim_succ n N) k = k'
        have hk' : k = Fin.cast (carlemanDim_succ n N).symm k' := by subst hk; ext; simp
        subst hk'
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        congr 1
        obtain ⟨idx | v, rfl⟩ := finSumFinEquiv.surjective k'
        · rw [finSumFinEquiv_apply_left, Fin.addCases_left idx, Fin.lastCases_castSucc]
          exact congrArg (Fin.castAdd (n ^ (N + 1))) ((carlemanBlockEquiv n N).apply_symm_apply idx)
        · rw [finSumFinEquiv_apply_right, Fin.addCases_right v, Fin.lastCases_last] }

/-- Definitional equation for `carlemanBlockEquiv` at truncation order `0`. -/
theorem carlemanBlockEquiv_zero_def (n : ℕ) (p : Σ m : Fin 0, Fin (n ^ (m.1 + 1))) :
    carlemanBlockEquiv n 0 p = Fin.elim0 p.1 := rfl

@[simp] theorem carlemanBlockEquiv_succ_castSucc (n N : ℕ) (m : Fin N) (v : Fin (n ^ (m.1 + 1))) :
    carlemanBlockEquiv n (N + 1) ⟨m.castSucc, v⟩ = Fin.cast (carlemanDim_succ n N).symm
      (Fin.castAdd (n ^ (N + 1)) (carlemanBlockEquiv n N ⟨m, v⟩)) := by
  dsimp [carlemanBlockEquiv]; rw [Fin.lastCases_castSucc]

@[simp] theorem carlemanBlockEquiv_succ_last (n N : ℕ) (v : Fin (n ^ (N + 1))) :
    carlemanBlockEquiv n (N + 1) ⟨Fin.last N, v⟩ =
      Fin.cast (carlemanDim_succ n N).symm (Fin.natAdd (carlemanDim n N) v) := by
  dsimp [carlemanBlockEquiv]; rw [Fin.lastCases_last]

/-- Pack block-indexed vectors `(m : Fin N) → Fin (n ^ (m.1 + 1)) → R` into a flat vector of
length `carlemanDim n N`. -/
def packCarlemanVec {R : Type*} (n N : ℕ)
    (z : ∀ m : Fin N, Fin (n ^ (m.1 + 1)) → R) : Fin (carlemanDim n N) → R :=
  fun idx ↦ let p := (carlemanBlockEquiv n N).symm idx; z p.1 p.2

/-- Definitional equation for `packCarlemanVec`. -/
theorem packCarlemanVec_def {R : Type*} (n N : ℕ)
    (z : ∀ m : Fin N, Fin (n ^ (m.1 + 1)) → R) (idx : Fin (carlemanDim n N)) :
    packCarlemanVec n N z idx =
      z ((carlemanBlockEquiv n N).symm idx).1 ((carlemanBlockEquiv n N).symm idx).2 := rfl

/-- Extract block `m : Fin N` from a flat Carleman vector of length `carlemanDim n N`. -/
def unpackCarlemanVec {R : Type*} (n N : ℕ)
    (z : Fin (carlemanDim n N) → R) (m : Fin N) : Fin (n ^ (m.1 + 1)) → R :=
  fun v ↦ z (carlemanBlockEquiv n N ⟨m, v⟩)

/-- Definitional equation for `unpackCarlemanVec`. -/
theorem unpackCarlemanVec_def {R : Type*} (n N : ℕ)
    (z : Fin (carlemanDim n N) → R) (m : Fin N) (v : Fin (n ^ (m.1 + 1))) :
    unpackCarlemanVec n N z m v = z (carlemanBlockEquiv n N ⟨m, v⟩) := rfl

@[simp] theorem packCarlemanVec_apply {R : Type*} (n N : ℕ)
    (z : ∀ m : Fin N, Fin (n ^ (m.1 + 1)) → R) (m : Fin N) (v : Fin (n ^ (m.1 + 1))) :
    packCarlemanVec n N z (carlemanBlockEquiv n N ⟨m, v⟩) = z m v := by
  dsimp [packCarlemanVec]; rw [Equiv.symm_apply_apply]

@[simp] theorem unpackCarlemanVec_apply {R : Type*} (n N : ℕ)
    (z : Fin (carlemanDim n N) → R) (m : Fin N) (v : Fin (n ^ (m.1 + 1))) :
    unpackCarlemanVec n N z m v = z (carlemanBlockEquiv n N ⟨m, v⟩) := rfl

@[simp] theorem unpackCarlemanVec_packCarlemanVec {R : Type*} (n N : ℕ)
    (z : ∀ m : Fin N, Fin (n ^ (m.1 + 1)) → R) :
    unpackCarlemanVec n N (packCarlemanVec n N z) = z := by ext m v; simp

@[simp] theorem packCarlemanVec_unpackCarlemanVec {R : Type*} (n N : ℕ)
    (z : Fin (carlemanDim n N) → R) :
    packCarlemanVec n N (unpackCarlemanVec n N z) = z := by
  ext idx; simp [packCarlemanVec, unpackCarlemanVec]

@[simp] theorem unpackCarlemanVec_add {R : Type*} [Add R] (n N : ℕ)
    (x y : Fin (carlemanDim n N) → R) (m : Fin N) :
    unpackCarlemanVec n N (x + y) m = unpackCarlemanVec n N x m + unpackCarlemanVec n N y m := rfl

@[simp]
theorem unpackCarlemanVec_zero {R : Type*} [Zero R] (n N : ℕ) (m : Fin N) :
    unpackCarlemanVec n N (0 : Fin (carlemanDim n N) → R) m = 0 := rfl

/-- Pack block-indexed matrices `M i j : Matrix (Fin (n ^ (i.1 + 1))) (Fin (n ^ (j.1 + 1))) R`
into a square matrix of size `carlemanDim n N`. -/
def packCarlemanMatrix {R : Type*} (n N : ℕ)
    (M : ∀ i j : Fin N, Matrix (Fin (n ^ (i.1 + 1))) (Fin (n ^ (j.1 + 1))) R) :
    Matrix (Fin (carlemanDim n N)) (Fin (carlemanDim n N)) R :=
  Matrix.of fun row col ↦
    let p := (carlemanBlockEquiv n N).symm row
    let q := (carlemanBlockEquiv n N).symm col
    M p.1 q.1 p.2 q.2

/-- Definitional equation for `packCarlemanMatrix`. -/
theorem packCarlemanMatrix_def {R : Type*} (n N : ℕ)
    (M : ∀ i j : Fin N, Matrix (Fin (n ^ (i.1 + 1))) (Fin (n ^ (j.1 + 1))) R)
    (row col : Fin (carlemanDim n N)) :
    packCarlemanMatrix n N M row col =
      M ((carlemanBlockEquiv n N).symm row).1 ((carlemanBlockEquiv n N).symm col).1
        ((carlemanBlockEquiv n N).symm row).2 ((carlemanBlockEquiv n N).symm col).2 := rfl

@[simp]
theorem packCarlemanMatrix_apply {R : Type*} (n N : ℕ)
    (M : ∀ i j : Fin N, Matrix (Fin (n ^ (i.1 + 1))) (Fin (n ^ (j.1 + 1))) R)
    (i j : Fin N) (u : Fin (n ^ (i.1 + 1))) (v : Fin (n ^ (j.1 + 1))) :
    packCarlemanMatrix n N M (carlemanBlockEquiv n N ⟨i, u⟩) (carlemanBlockEquiv n N ⟨j, v⟩) =
      M i j u v := by
  dsimp [packCarlemanMatrix, Matrix.of_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem unpackCarlemanVec_mulVec_packCarlemanMatrix {R : Type*} [CommRing R] (n N : ℕ)
    (M : ∀ i j : Fin N, Matrix (Fin (n ^ (i.1 + 1))) (Fin (n ^ (j.1 + 1))) R)
    (z : Fin (carlemanDim n N) → R) (i : Fin N) :
    unpackCarlemanVec n N (packCarlemanMatrix n N M *ᵥ z) i =
      ∑ j : Fin N, M i j *ᵥ unpackCarlemanVec n N z j := by
  ext u
  rw [unpackCarlemanVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_equiv (carlemanBlockEquiv n N).symm _
      (fun q ↦ packCarlemanMatrix n N M (carlemanBlockEquiv n N ⟨i, u⟩)
        (carlemanBlockEquiv n N q) * z (carlemanBlockEquiv n N q))
      (fun col ↦ by simp)]
  rw [Fintype.sum_sigma, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

end Papers.arxiv_2412_00014
