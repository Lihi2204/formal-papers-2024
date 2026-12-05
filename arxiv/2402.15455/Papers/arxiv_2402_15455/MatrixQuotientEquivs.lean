module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_15455.MatrixQuotientRings
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Matrix Quotient Equivalences: Lemma 5.1(1)–(2)

This module formalizes parts (1) and (2) of Lemma 5.1 in Section 5 of `arXiv:2402.15455v1`
(*Rings with $u - 1$ quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid
Hasanzadeh, and Ahmad Moussavi), proved under standard Lean axioms over arbitrary associative
unital rings `R`:

1. `commQuotRingAEquivBlockToeplitzT`: $A_{n,m}(R) \simeq T_{n,m}(R)$ for $n, m \ge 1$.
2. `noncommQuotRingBEquivOverlapToeplitzS`: the repaired isomorphism
   $B_{n,m}(R) \simeq S_{m,n}(R)$ for $n, m \ge 1$, together with the counterexample
   `not_nonempty_noncommQuotRingB_two_three_ringEquiv_overlapToeplitzS_two_three` showing
   $B_{2,3}(\mathbb{F}_2) \not\simeq S_{2,3}(\mathbb{F}_2)$ and degenerate index witnesses.

See `Papers.arxiv-2402.15455.PeriodicToeplitzEquiv` and `Papers.arxiv-2402.15455.SpecificUQClasses`
for Lemma 5.1(3), Example 5.2, Corollary 5.3, and Lemma 5.4.

## Source correspondence

- `main.tex` Section 5, Lemma 5.1 (`\label{section 3 lemma}`, lines 923–976, `arXiv:2402.15455v1`).

## Formalization Notes

- In `main.tex` Lemma 5.1(2) (lines 928, 957–975), $B_{n,m}(R) \simeq S_{m,n}(R)$ rather than
  $S_{n,m}(R)$ when $n \ne m$, and the nondegenerate matrix equivalences require $n, m \ge 1$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_15455

section MatrixHelpers

private lemma commute_diagonal_zero_one {N : ℕ} {R : Type*} [Ring R] (r : R)
    (M : Matrix (Fin N) (Fin N) R) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    Commute (Matrix.diagonal (fun _ : Fin N ↦ r)) M := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rcases h01 i j with h | h <;> simp [h]
  · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl.symm, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma diagonal_mul_matrix_apply {N : ℕ} {R : Type*} [Ring R] (r : R)
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (Matrix.diagonal (fun _ : Fin N ↦ r) * M) i j = r * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl.symm, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma diagonal_entry_const_toeplitz {N : ℕ} {R : Type*} [Ring R] (r : R)
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    Matrix.diagonal (fun _ : Fin N ↦ r) i j = Matrix.diagonal (fun _ : Fin N ↦ r) i' j' := by
  have hij' : i = j ↔ i' = j' := by
    simp only [Fin.ext_iff]
    have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'; omega
  by_cases h : i = j
  · rw [h, hij'.mp h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (mt hij'.mpr h)]

private def shiftBlock (N : ℕ) (R : Type*) [Ring R] (L U : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if L ≤ i.1 ∧ i.1 + 1 = j.1 ∧ j.1 < U then 1 else 0

@[simp]
private lemma shiftBlock_apply {N : ℕ} {R : Type*} [Ring R] (L U : ℕ) (i j : Fin N) :
    shiftBlock N R L U i j = if L ≤ i.1 ∧ i.1 + 1 = j.1 ∧ j.1 < U then 1 else 0 := rfl

private lemma shiftBlock_zero_or_one {N : ℕ} {R : Type*} [Ring R] (L U : ℕ) (i j : Fin N) :
    shiftBlock N R L U i j = 0 ∨ shiftBlock N R L U i j = 1 := by
  rw [shiftBlock_apply]; split_ifs <;> simp

private lemma shiftBlock_pow_succ_apply (N : ℕ) (R : Type*) [Ring R] (L U k : ℕ)
    (i j : Fin N) :
    (shiftBlock N R L U ^ (k + 1)) i j =
      if L ≤ i.1 ∧ i.1 + (k + 1) = j.1 ∧ j.1 < U then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : L ≤ i.1 ∧ i.1 + (k + 1 + 1) = j.1 ∧ j.1 < U
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      let l₀ : Fin N := ⟨i.1 + (k + 1), by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single l₀]
      · rw [ih i l₀, shiftBlock_apply]
        simp [l₀, h.1, show L ≤ i.1 + (k + 1) by omega, h.2.2,
          show i.1 + (k + 1) < U by omega, show i.1 + (k + 1) + 1 = j.1 by omega]
      · intro l _ hl
        rw [ih i l, shiftBlock_apply]
        split_ifs with h1 h2
        · exfalso; apply hl; ext; dsimp [l₀]; omega
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ih i l, shiftBlock_apply]
      split_ifs with h1 h2
      · exfalso; exact h ⟨h1.1, by omega, h2.2.2⟩
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

private lemma shiftBlock_mul_eq_zero {N : ℕ} {R : Type*} [Ring R]
    {L₁ U₁ L₂ U₂ : ℕ} (hUL : U₁ ≤ L₂ ∨ U₂ ≤ L₁ + 2) :
    shiftBlock N R L₁ U₁ * shiftBlock N R L₂ U₂ = 0 := by
  ext i j
  rw [Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [shiftBlock_apply, shiftBlock_apply]
  split_ifs with h1 h2
  · rcases hUL with h | h <;> omega
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

private lemma coe_finset_sum_subring {N : ℕ} {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R)) {ι : Type*} (s : Finset ι) (f : ι → K) :
    ((∑ x ∈ s, f x : K) : Matrix (Fin N) (Fin N) R) = ∑ x ∈ s, (f x : Matrix (Fin N) (Fin N) R) :=
  map_sum K.subtype f s

private lemma sum_fin_ite_eq_of_unique {N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → R) (k₀ : Fin N)
    (hk₀ : P k₀) (huniq : ∀ k, P k → k = k₀) :
    (∑ k : Fin N, if P k then f k else 0) = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · exact ite_eq_left_iff.mpr fun hn ↦ (hn hk₀).elim
  · intro k _ hk; exact ite_eq_right_iff.mpr fun hp ↦ (hk (huniq k hp)).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_fin_ite_eq_zero {N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → R) (hnone : ∀ k, ¬ P k) :
    (∑ k : Fin N, if P k then f k else 0) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hp ↦ (hnone k hp).elim

private lemma sum_fin_prod_ite_eq_of_unique {M N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin M → Fin N → Prop) [∀ i j, Decidable (P i j)] (f : Fin M → Fin N → R)
    (i₀ : Fin M) (j₀ : Fin N) (h0 : P i₀ j₀) (hu : ∀ i j, P i j → i = i₀ ∧ j = j₀) :
    (∑ i : Fin M, ∑ j : Fin N, if P i j then f i j else 0) = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀]
  · exact sum_fin_ite_eq_of_unique (P i₀) (f i₀) j₀ h0 (fun j hj ↦ (hu i₀ j hj).2)
  · intro i _ hi
    exact sum_fin_ite_eq_zero (P i) (f i) fun j hj ↦ hi (hu i j hj).1
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_fin_prod_ite_eq_zero {M N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin M → Fin N → Prop) [∀ i j, Decidable (P i j)] (f : Fin M → Fin N → R)
    (hnone : ∀ i j, ¬ P i j) :
    (∑ i : Fin M, ∑ j : Fin N, if P i j then f i j else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ sum_fin_ite_eq_zero (P i) (f i) (hnone i)

end MatrixHelpers

/-! ### Lemma 5.1(1): $A_{n,m}(R) \simeq T_{n,m}(R)$ -/

section Lemma51A

private def diagT (n m : ℕ) (R : Type*) [Ring R] : R →+* blockToeplitzSubringT n m R where
  toFun r := ⟨Matrix.diagonal (fun _ : Fin (n + m) ↦ r), by
    rw [mem_blockToeplitzSubringT]
    refine ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
      fun i j hi hj ↦ Matrix.diagonal_apply_ne _ (fun h ↦ by
        have := congrArg Fin.val h; omega),
      fun _ _ _ _ hij _ hi'j' _ hd ↦ diagonal_entry_const_toeplitz r hij hi'j' hd,
      fun _ _ _ _ _ hij _ hi'j' hd ↦ diagonal_entry_const_toeplitz r hij hi'j' hd⟩⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' _ _ := Subtype.ext (Matrix.diagonal_mul_diagonal _ _).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' _ _ := Subtype.ext (Matrix.diagonal_add _ _).symm

private def genXT (n m : ℕ) (R : Type*) [Ring R] : blockToeplitzSubringT n m R :=
  ⟨shiftBlock (n + m) R 0 n, by
    rw [mem_blockToeplitzSubringT]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j hi hj ↦ ?_,
      fun i j i' j' hij hjn hi'j' hj'n hd ↦ ?_,
      fun i j i' j' hni hij hni' hi'j' hd ↦ ?_⟩ <;>
    simp only [shiftBlock_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · split_ifs with h <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega⟩

private def genYT (n m : ℕ) (R : Type*) [Ring R] : blockToeplitzSubringT n m R :=
  ⟨shiftBlock (n + m) R n (n + m), by
    rw [mem_blockToeplitzSubringT]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j hi hj ↦ ?_,
      fun i j i' j' hij hjn hi'j' hj'n hd ↦ ?_,
      fun i j i' j' hni hij hni' hi'j' hd ↦ ?_⟩ <;>
    simp only [shiftBlock_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · split_ifs with h <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      have hj := j.isLt; have hj' := j'.isLt
      split_ifs with ha hb <;> first | rfl | omega⟩

private lemma genXT_pow_succ (n m : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin (n + m)) :
    ((genXT n m R ^ (k + 1) : blockToeplitzSubringT n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if i.1 + (k + 1) = j.1 ∧ j.1 < n then 1 else 0 := by
  rw [SubmonoidClass.coe_pow, genXT, shiftBlock_pow_succ_apply]
  simp

private lemma genYT_pow_succ (n m : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin (n + m)) :
    ((genYT n m R ^ (k + 1) : blockToeplitzSubringT n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if n ≤ i.1 ∧ i.1 + (k + 1) = j.1 then 1 else 0 := by
  rw [SubmonoidClass.coe_pow, genYT, shiftBlock_pow_succ_apply]
  simp [j.isLt]

private noncomputable def fwdA (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    CommQuotRingA n m R →+* blockToeplitzSubringT n m R :=
  liftA (diagT n m R) (genXT n m R) (genYT n m R)
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one r _ (shiftBlock_zero_or_one 0 n)))
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one r _ (shiftBlock_zero_or_one n (n + m))))
    (Subtype.ext (by
      change shiftBlock (n + m) R 0 n * shiftBlock (n + m) R n (n + m) =
        shiftBlock (n + m) R n (n + m) * shiftBlock (n + m) R 0 n
      rw [shiftBlock_mul_eq_zero (Or.inl le_rfl),
        shiftBlock_mul_eq_zero (Or.inr (Nat.le_add_right n 2))]))
    (by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      ext i j
      rw [congrArg (genXT n m R ^ ·) hk, genXT_pow_succ, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs with h <;> first | omega | rfl)
    (Subtype.ext (by
      change shiftBlock (n + m) R 0 n * shiftBlock (n + m) R n (n + m) = 0
      exact shiftBlock_mul_eq_zero (Or.inl le_rfl)))
    (by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
      ext i j
      rw [congrArg (genYT n m R ^ ·) hk, genYT_pow_succ, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs with h
      · exfalso; have := j.isLt; omega
      · rfl)

@[simp]
private lemma fwdA_coeffA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] (r : R) :
    fwdA n m R (coeffA n m R r) = diagT n m R r :=
  liftA_coeffA _ _ _ _ _ _ _ _ _ r

@[simp]
private lemma fwdA_genXA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    fwdA n m R (genXA n m R) = genXT n m R :=
  liftA_genXA _ _ _ _ _ _ _ _ _

@[simp]
private lemma fwdA_genYA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    fwdA n m R (genYA n m R) = genYT n m R :=
  liftA_genYA _ _ _ _ _ _ _ _ _

private noncomputable def invA (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    blockToeplitzSubringT n m R →+ CommQuotRingA n m R where
  toFun M :=
    coeffA n m R (M.1 ⟨0, by have := NeZero.pos n; omega⟩
      ⟨0, by have := NeZero.pos n; omega⟩) +
      (∑ k : Fin n, if 0 < k.1 then
        coeffA n m R (M.1 ⟨0, by have := NeZero.pos n; omega⟩
          ⟨k.1, by have := k.isLt; omega⟩) * genXA n m R ^ k.1 else 0) +
      (∑ l : Fin m, if 0 < l.1 then
        coeffA n m R (M.1 ⟨n, by have := NeZero.pos m; omega⟩
          ⟨n + l.1, by have := l.isLt; omega⟩) * genYA n m R ^ l.1 else 0)
  map_zero' := by simp
  map_add' A B := by
    have hsplit : ∀ {N : ℕ} (f g : Fin N → CommQuotRingA n m R),
        (∑ k : Fin N, if 0 < k.1 then f k + g k else 0) =
          (∑ k : Fin N, if 0 < k.1 then f k else 0) +
            (∑ k : Fin N, if 0 < k.1 then g k else 0) := fun f g ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    simp only [Subring.coe_add, Matrix.add_apply, map_add, add_mul, hsplit]
    abel

private lemma diagT_mul_genXT_pow {n m : ℕ} {R : Type*} [Ring R] (r : R) {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin (n + m)) :
    ((diagT n m R r * genXT n m R ^ k : blockToeplitzSubringT n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if i.1 + k = j.1 ∧ j.1 < n then r else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Subring.coe_mul, diagT, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    diagonal_mul_matrix_apply, genXT_pow_succ]
  split_ifs <;> simp

private lemma diagT_mul_genYT_pow {n m : ℕ} {R : Type*} [Ring R] (r : R) {l : ℕ} (hl : 1 ≤ l)
    (i j : Fin (n + m)) :
    ((diagT n m R r * genYT n m R ^ l : blockToeplitzSubringT n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if n ≤ i.1 ∧ i.1 + l = j.1 then r else 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Subring.coe_mul, diagT, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    diagonal_mul_matrix_apply, genYT_pow_succ]
  split_ifs <;> simp

private lemma fwdA_invA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (M : blockToeplitzSubringT n m R) : fwdA n m R (invA n m R M) = M := by
  have hM := mem_blockToeplitzSubringT.mp M.2
  have hn := NeZero.pos n; have hm := NeZero.pos m
  ext i j
  have hfwd : fwdA n m R (invA n m R M) =
      diagT n m R (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) +
      (∑ k : Fin n, if 0 < k.1 then
        diagT n m R (M.1 ⟨0, by omega⟩ ⟨k.1, by have := k.isLt; omega⟩) * genXT n m R ^ k.1
        else 0) +
      (∑ l : Fin m, if 0 < l.1 then
        diagT n m R (M.1 ⟨n, by omega⟩ ⟨n + l.1, by have := l.isLt; omega⟩) * genYT n m R ^ l.1
        else 0) := by
    simp only [invA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sum,
      apply_ite (fwdA n m R), map_zero, map_mul, map_pow, fwdA_coeffA, fwdA_genXA, fwdA_genYA]
  rw [hfwd]
  simp only [Subring.coe_add, coe_finset_sum_subring, Matrix.add_apply, Matrix.sum_apply]
  have hd0 : ((diagT n m R (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) : blockToeplitzSubringT n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if i = j then M.1 ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := by
    change Matrix.diagonal (fun _ ↦ _) i j = _; by_cases h : i = j <;> simp [h]
  have hXTerm : ∀ k : Fin n,
      ((if 0 < k.1 then
        diagT n m R (M.1 ⟨0, by omega⟩ ⟨k.1, by have := k.isLt; omega⟩) * genXT n m R ^ k.1
        else 0 : blockToeplitzSubringT n m R) : Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if 0 < k.1 ∧ i.1 + k.1 = j.1 ∧ j.1 < n then
        M.1 ⟨0, by omega⟩ ⟨k.1, by have := k.isLt; omega⟩ else 0 := fun k ↦ by
    by_cases hk : 0 < k.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), diagT_mul_genXT_pow _ hk]
      by_cases hc : i.1 + k.1 = j.1 ∧ j.1 < n <;> simp [hk, hc]
    · simp [hk]
  have hYTerm : ∀ l : Fin m,
      ((if 0 < l.1 then
        diagT n m R (M.1 ⟨n, by omega⟩ ⟨n + l.1, by have := l.isLt; omega⟩) * genYT n m R ^ l.1
        else 0 : blockToeplitzSubringT n m R) : Matrix (Fin (n + m)) (Fin (n + m)) R) i j =
      if 0 < l.1 ∧ n ≤ i.1 ∧ i.1 + l.1 = j.1 then
        M.1 ⟨n, by omega⟩ ⟨n + l.1, by have := l.isLt; omega⟩ else 0 := fun l ↦ by
    by_cases hl : 0 < l.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hl).elim), diagT_mul_genYT_pow _ hl]
      by_cases hc : n ≤ i.1 ∧ i.1 + l.1 = j.1 <;> simp [hl, hc]
    · simp [hl]
  simp_rw [hd0, hXTerm, hYTerm]
  have hXsum : (∑ k : Fin n, if 0 < k.1 ∧ i.1 + k.1 = j.1 ∧ j.1 < n then
      M.1 ⟨0, by omega⟩ ⟨k.1, by have := k.isLt; omega⟩ else 0) =
      if i < j ∧ j.1 < n then M.1 i j else 0 := by
    by_cases h : i < j ∧ j.1 < n
    · have hij := Fin.lt_def.mp h.1
      rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' h).elim)]
      let k₀ : Fin n := ⟨j.1 - i.1, by omega⟩
      rw [sum_fin_ite_eq_of_unique _ _ k₀ (by dsimp [k₀]; omega)
        (fun k hk ↦ Fin.ext (by dsimp [k₀]; omega))]
      exact hM.2.2.2.1 ⟨0, by omega⟩ ⟨k₀.1, by have := k₀.isLt; omega⟩ i j
        (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) k₀.isLt h.1.le h.2 rfl
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      exact sum_fin_ite_eq_zero _ _ fun k hk ↦ h ⟨Fin.lt_def.mpr (by omega), hk.2.2⟩
  have hYsum : (∑ l : Fin m, if 0 < l.1 ∧ n ≤ i.1 ∧ i.1 + l.1 = j.1 then
      M.1 ⟨n, by omega⟩ ⟨n + l.1, by have := l.isLt; omega⟩ else 0) =
      if n ≤ i.1 ∧ i < j then M.1 i j else 0 := by
    by_cases h : n ≤ i.1 ∧ i < j
    · have hij := Fin.lt_def.mp h.2; have hj := j.isLt
      rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' h).elim)]
      let l₀ : Fin m := ⟨j.1 - i.1, by omega⟩
      rw [sum_fin_ite_eq_of_unique _ _ l₀ (by dsimp [l₀]; omega)
        (fun l hl ↦ Fin.ext (by dsimp [l₀]; omega))]
      exact hM.2.2.2.2 ⟨n, by omega⟩ ⟨n + l₀.1, by have := l₀.isLt; omega⟩ i j
        le_rfl (Fin.le_iff_val_le_val.mpr (by dsimp [l₀]; omega)) h.1 h.2.le (by dsimp [l₀]; omega)
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      exact sum_fin_ite_eq_zero _ _ fun l hl ↦ h ⟨hl.2.1, Fin.lt_def.mpr (by omega)⟩
  rw [hXsum, hYsum]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij.ne h).elim), zero_add]
    by_cases hjn : j.1 < n
    · have hni : ¬ n ≤ i.1 := by have := Fin.lt_def.mp hij; omega
      simp [hij, hjn, hni]
    · by_cases hni : n ≤ i.1
      · simp [hij, hjn, hni]
      · simp only [hij, hjn, hni, and_false, and_true, ↓reduceIte, add_zero]
        exact (hM.2.2.1 i j (not_le.mp hni) (not_lt.mp hjn)).symm
  · simp only [↓reduceIte, lt_self_iff_false, false_and, and_false, add_zero]
    exact hM.2.1 ⟨0, by omega⟩ i
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hji.ne' h).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (hji.not_gt hc.1).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (hji.not_gt hc.2).elim), add_zero, add_zero]
    exact (hM.1 hji).symm

private lemma invA_fwdA {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (q : CommQuotRingA n m R) : invA n m R (fwdA n m R q) = q := by
  have hn := NeZero.pos n; have hm := NeZero.pos m
  let S : AddSubmonoid (CommQuotRingA n m R) :=
    { carrier := {x | invA n m R (fwdA n m R x) = x}
      add_mem' := fun {a b} ha hb ↦ by
        change invA n m R (fwdA n m R (a + b)) = a + b; rw [map_add, map_add, ha, hb]
      zero_mem' := by change invA n m R (fwdA n m R 0) = 0; simp }
  have hcoeffX : ∀ (r : R) (k : ℕ), coeffA n m R r * genXA n m R ^ k ∈ S := fun r k ↦ by
    rcases lt_or_ge k n with hkn | hkn
    · change invA n m R (fwdA n m R (coeffA n m R r * genXA n m R ^ k)) =
        coeffA n m R r * genXA n m R ^ k
      rcases eq_or_ne k 0 with rfl | hk0
      · have hdiag : ∀ a b : Fin (n + m),
            (fwdA n m R (coeffA n m R r * genXA n m R ^ 0)).1 a b = if a = b then r else 0 :=
          fun a b ↦ by
            rw [pow_zero, mul_one, fwdA_coeffA]
            change Matrix.diagonal (fun _ ↦ r) a b = _; by_cases h : a = b <;> simp [h]
        simp only [invA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hdiag, ↓reduceIte]
        have hX0 : (∑ x : Fin n, if 0 < x.1 then
            coeffA n m R (if (⟨0, by omega⟩ : Fin (n + m)) = ⟨x.1, by have := x.isLt; omega⟩
              then r else 0) * genXA n m R ^ x.1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx hne
            · exfalso; have := congrArg Fin.val hne; dsimp at this; omega
            · simp
            · rfl
        have hY0 : (∑ x : Fin m, if 0 < x.1 then
            coeffA n m R (if (⟨n, by omega⟩ : Fin (n + m)) = ⟨n + x.1, by have := x.isLt; omega⟩
              then r else 0) * genYA n m R ^ x.1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx hne
            · exfalso; have := congrArg Fin.val hne; dsimp at this; omega
            · simp
            · rfl
        rw [hX0, hY0, pow_zero, mul_one, add_zero, add_zero]
      · have hfwd : ∀ i j : Fin (n + m),
            (fwdA n m R (coeffA n m R r * genXA n m R ^ k)).1 i j =
              if i.1 + k = j.1 ∧ j.1 < n then r else 0 := fun i j ↦ by
          rw [map_mul, map_pow, fwdA_coeffA, fwdA_genXA]
          exact diagT_mul_genXT_pow r (Nat.pos_of_ne_zero hk0) i j
        simp only [invA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hfwd]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_add,
          show (∑ l : Fin m, if 0 < l.1 then
            coeffA n m R (if n + k = n + l.1 ∧ n + l.1 < n then r else 0) *
              genYA n m R ^ l.1 else 0) = 0 from
            Finset.sum_eq_zero fun l _ ↦ by split_ifs with h0 hc <;> first | rfl | omega | simp,
          add_zero, Finset.sum_eq_single ⟨k, hkn⟩]
        · simp [Nat.pos_of_ne_zero hk0, hkn]
        · intro k' _ hk'; split_ifs with h0 hc
          · exfalso; apply hk'; ext; dsimp; omega
          · simp
          · rfl
        · intro hm'; exact False.elim (hm' (Finset.mem_univ _))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [pow_add, genXA_pow, zero_mul, mul_zero]; exact S.zero_mem
  have hcoeffY : ∀ (r : R) (l : ℕ), 1 ≤ l → coeffA n m R r * genYA n m R ^ l ∈ S :=
    fun r l hl ↦ by
      rcases lt_or_ge l m with hlm | hlm
      · change invA n m R (fwdA n m R (coeffA n m R r * genYA n m R ^ l)) =
          coeffA n m R r * genYA n m R ^ l
        have hfwd : ∀ i j : Fin (n + m),
            (fwdA n m R (coeffA n m R r * genYA n m R ^ l)).1 i j =
              if n ≤ i.1 ∧ i.1 + l = j.1 then r else 0 := fun i j ↦ by
          rw [map_mul, map_pow, fwdA_coeffA, fwdA_genYA]
          exact diagT_mul_genYT_pow r hl i j
        simp only [invA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hfwd]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_add,
          show (∑ k : Fin n, if 0 < k.1 then
            coeffA n m R (if n ≤ 0 ∧ 0 + l = k.1 then r else 0) *
              genXA n m R ^ k.1 else 0) = 0 from
            Finset.sum_eq_zero fun k _ ↦ by split_ifs with h0 hc <;> first | rfl | omega | simp,
          zero_add, Finset.sum_eq_single ⟨l, hlm⟩]
        · simp [show 0 < l by omega]
        · intro l' _ hl'; split_ifs with h0 hc
          · exfalso; apply hl'; ext; dsimp; omega
          · simp
          · rfl
        · intro hm'; exact False.elim (hm' (Finset.mem_univ _))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
        rw [pow_add, genYA_pow, zero_mul, mul_zero]; exact S.zero_mem
  let Tset : AddSubmonoid (CommQuotRingA n m R) :=
    AddSubmonoid.closure
      ({x | ∃ r k, x = coeffA n m R r * genXA n m R ^ k} ∪
        {x | ∃ r l, 1 ≤ l ∧ x = coeffA n m R r * genYA n m R ^ l})
  suffices hmem : q ∈ Tset from
    AddSubmonoid.closure_le.mpr (fun x hx ↦ by
      rcases hx with ⟨r, k, rfl⟩ | ⟨r, l, hl, rfl⟩; exacts [hcoeffX r k, hcoeffY r l hl]) hmem
  · induction q using commQuotRingA_induction with
    | hcoeff r => exact AddSubmonoid.subset_closure (Or.inl ⟨r, 0, by simp⟩)
    | hadd a b ha hb => exact Tset.add_mem ha hb
    | hmulX a ha =>
      induction ha using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨r, k, rfl⟩ | ⟨r, l, hl, rfl⟩
        · rw [mul_assoc, ← pow_succ]; exact AddSubmonoid.subset_closure (Or.inl ⟨r, k + 1, rfl⟩)
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
          rw [pow_succ, mul_assoc, mul_assoc, genYA_mul_genXA, mul_zero, mul_zero]
          exact Tset.zero_mem
      | zero => rw [zero_mul]; exact Tset.zero_mem
      | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy
    | hmulY a ha =>
      induction ha using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨r, k, rfl⟩ | ⟨r, l, hl, rfl⟩
        · cases k with
          | zero =>
            rw [pow_zero, mul_one]
            exact AddSubmonoid.subset_closure (Or.inr ⟨r, 1, le_rfl, by rw [pow_one]⟩)
          | succ k =>
            rw [pow_succ, mul_assoc, mul_assoc, genXA_mul_genYA, mul_zero, mul_zero]
            exact Tset.zero_mem
        · rw [mul_assoc, ← pow_succ]
          exact AddSubmonoid.subset_closure (Or.inr ⟨r, l + 1, by omega, rfl⟩)
      | zero => rw [zero_mul]; exact Tset.zero_mem
      | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy

/-- **Lemma 5.1(1)**: for $n, m \ge 1$ and any ring $R$,
$A_{n,m}(R) \simeq T_{n,m}(R)$. -/
noncomputable def commQuotRingAEquivBlockToeplitzT {n m : ℕ} [NeZero n] [NeZero m]
    (R : Type*) [Ring R] : CommQuotRingA n m R ≃+* blockToeplitzSubringT n m R where
  toFun := fwdA n m R
  invFun := invA n m R
  left_inv := invA_fwdA
  right_inv := fwdA_invA
  map_mul' := (fwdA n m R).map_mul'
  map_add' := (fwdA n m R).map_add'

@[simp]
theorem commQuotRingAEquivBlockToeplitzT_coeffA {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] (r : R) :
    (commQuotRingAEquivBlockToeplitzT R (coeffA n m R r) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) = Matrix.diagonal (fun _ ↦ r) := by
  change (fwdA n m R (coeffA n m R r) : Matrix (Fin (n + m)) (Fin (n + m)) R) = _
  rw [fwdA_coeffA]; rfl

@[simp]
theorem commQuotRingAEquivBlockToeplitzT_genXA {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] :
    (commQuotRingAEquivBlockToeplitzT R (genXA n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) =
      Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∧ j.1 < n then 1 else 0 := by
  change (fwdA n m R (genXA n m R) : Matrix (Fin (n + m)) (Fin (n + m)) R) = _
  rw [fwdA_genXA]; ext i j; simp [genXT]

@[simp]
theorem commQuotRingAEquivBlockToeplitzT_genYA {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] :
    (commQuotRingAEquivBlockToeplitzT R (genYA n m R) :
      Matrix (Fin (n + m)) (Fin (n + m)) R) =
      Matrix.of fun i j ↦ if n ≤ i.1 ∧ i.1 + 1 = j.1 then 1 else 0 := by
  change (fwdA n m R (genYA n m R) : Matrix (Fin (n + m)) (Fin (n + m)) R) = _
  rw [fwdA_genYA]; ext i j; simp [genYT, j.isLt]

/-- Degenerate index witness for Lemma 5.1(1): $A_{0,1}(\mathbb{F}_2)$ is the zero ring
(since $x^0 = 1 = 0$), whereas $T_{0,1}(\mathbb{F}_2) \simeq \mathbb{F}_2$ is nontrivial. -/
theorem not_nonempty_commQuotRingA_zero_one_ringEquiv_blockToeplitzT_zero_one :
    ¬ Nonempty (CommQuotRingA 0 1 (ZMod 2) ≃+* blockToeplitzSubringT 0 1 (ZMod 2)) := by
  rintro ⟨e⟩
  have h10 : (1 : CommQuotRingA 0 1 (ZMod 2)) = 0 := by
    simpa [pow_zero] using (genXA_pow (n := 0) (m := 1) (R := ZMod 2))
  have he10 : (1 : blockToeplitzSubringT 0 1 (ZMod 2)) = 0 := by
    simpa using congrArg e h10
  exact zero_ne_one (congrFun (congrFun (congrArg Subtype.val he10) 0) 0).symm

end Lemma51A

/-! ### Lemma 5.1(2): repaired $B_{n,m}(R) \simeq S_{m,n}(R)$ and disproof -/

section Lemma51B

private def diagS (m n : ℕ) (R : Type*) [Ring R] : R →+* overlapToeplitzSubringS m n R where
  toFun r := ⟨Matrix.diagonal (fun _ : Fin (m + n - 1) ↦ r), by
    rw [mem_overlapToeplitzSubringS]
    refine ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
      fun _ _ _ _ hij _ hi'j' _ hd ↦ diagonal_entry_const_toeplitz r hij hi'j' hd,
      fun _ _ _ _ _ hij _ hi'j' hd ↦ diagonal_entry_const_toeplitz r hij hi'j' hd⟩⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' _ _ := Subtype.ext (Matrix.diagonal_mul_diagonal _ _).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' _ _ := Subtype.ext (Matrix.diagonal_add _ _).symm

private def genXS (m n : ℕ) [NeZero m] (R : Type*) [Ring R] :
    overlapToeplitzSubringS m n R :=
  ⟨shiftBlock (m + n - 1) R (m - 1) (m + n - 1), by
    rw [mem_overlapToeplitzSubringS]
    have hm := NeZero.pos m
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_,
      fun i j i' j' hij hjn hi'j' hj'n hd ↦ ?_,
      fun i j i' j' hni hij hni' hi'j' hd ↦ ?_⟩ <;>
    simp only [shiftBlock_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      have hj := j.isLt; have hj' := j'.isLt
      split_ifs with ha hb <;> first | rfl | omega⟩

private def genYS (m n : ℕ) (R : Type*) [Ring R] :
    overlapToeplitzSubringS m n R :=
  ⟨shiftBlock (m + n - 1) R 0 m, by
    rw [mem_overlapToeplitzSubringS]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_,
      fun i j i' j' hij hjn hi'j' hj'n hd ↦ ?_,
      fun i j i' j' hni hij hni' hi'j' hd ↦ ?_⟩ <;>
    simp only [shiftBlock_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega⟩

private lemma genXS_pow_succ (m n : ℕ) [NeZero m] (R : Type*) [Ring R] (k : ℕ)
    (i j : Fin (m + n - 1)) :
    ((genXS m n R ^ (k + 1) : overlapToeplitzSubringS m n R) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) i j =
      if m - 1 ≤ i.1 ∧ i.1 + (k + 1) = j.1 then 1 else 0 := by
  rw [SubmonoidClass.coe_pow, genXS, shiftBlock_pow_succ_apply]
  simp [j.isLt]

private lemma genYS_pow_succ (m n : ℕ) (R : Type*) [Ring R] (k : ℕ)
    (i j : Fin (m + n - 1)) :
    ((genYS m n R ^ (k + 1) : overlapToeplitzSubringS m n R) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) i j =
      if i.1 + (k + 1) = j.1 ∧ j.1 < m then 1 else 0 := by
  rw [SubmonoidClass.coe_pow, genYS, shiftBlock_pow_succ_apply]
  simp

private noncomputable def fwdB (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    NoncommQuotRingB n m R →+* overlapToeplitzSubringS m n R :=
  liftB (diagS m n R) (genXS m n R) (genYS m n R)
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one r _
      (shiftBlock_zero_or_one (m - 1) (m + n - 1))))
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one r _ (shiftBlock_zero_or_one 0 m)))
    (by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      have hm := NeZero.pos m
      ext i j
      rw [congrArg (genXS m n R ^ ·) hk, genXS_pow_succ, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs with h
      · exfalso; have := j.isLt; omega
      · rfl)
    (Subtype.ext (by have := NeZero.pos m; exact shiftBlock_mul_eq_zero (Or.inr (by omega))))
    (by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
      ext i j
      rw [congrArg (genYS m n R ^ ·) hk, genYS_pow_succ, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs with h <;> first | omega | rfl)

@[simp]
private lemma fwdB_coeffB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] (r : R) :
    fwdB n m R (coeffB n m R r) = diagS m n R r :=
  liftB_coeffB _ _ _ _ _ _ _ _ r

@[simp]
private lemma fwdB_genXB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    fwdB n m R (genXB n m R) = genXS m n R :=
  liftB_genXB _ _ _ _ _ _ _ _

@[simp]
private lemma fwdB_genYB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R] :
    fwdB n m R (genYB n m R) = genYS m n R :=
  liftB_genYB _ _ _ _ _ _ _ _

private lemma diagS_mul_genYS_pow_mul_genXS_pow {m n : ℕ} [NeZero m] [NeZero n] {R : Type*}
    [Ring R] (r : R) (i : Fin m) (j : Fin n) (a b : Fin (m + n - 1)) :
    ((diagS m n R r * genYS m n R ^ i.1 * genXS m n R ^ j.1 : overlapToeplitzSubringS m n R) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) a b =
      if (i.1 = 0 ∧ j.1 = 0 ∧ a = b) ∨
        (0 < i.1 ∧ j.1 = 0 ∧ a.1 + i.1 = b.1 ∧ b.1 < m) ∨
        (i.1 = 0 ∧ 0 < j.1 ∧ m - 1 ≤ a.1 ∧ a.1 + j.1 = b.1) ∨
        (0 < i.1 ∧ 0 < j.1 ∧ a.1 + i.1 = m - 1 ∧ m - 1 + j.1 = b.1)
      then r else 0 := by
  have hm := NeZero.pos m
  rw [mul_assoc, Subring.coe_mul, diagS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    diagonal_mul_matrix_apply]
  rcases eq_or_ne i.1 0 with hi0 | hi0 <;> rcases eq_or_ne j.1 0 with hj0 | hj0
  · rw [hi0, hj0, pow_zero, pow_zero, one_mul, Subring.coe_one, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    conv_lhs => rw [hi0, pow_zero, one_mul, congrArg (genXS m n R ^ ·) hj', genXS_pow_succ]
    by_cases h : m - 1 ≤ a.1 ∧ a.1 + (j' + 1) = b.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), mul_one,
        ite_eq_left_iff.mpr (fun hn ↦ (hn (Or.inr (Or.inr (Or.inl ⟨hi0,
          Nat.pos_of_ne_zero hj0, h.1, by omega⟩)))).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero,
        ite_eq_right_iff.mpr (fun hp ↦ by rcases hp with ⟨_, _⟩ | h1 | h1 | h1 <;> omega)]
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    conv_lhs => rw [hj0, pow_zero, mul_one, congrArg (genYS m n R ^ ·) hi', genYS_pow_succ]
    by_cases h : a.1 + (i' + 1) = b.1 ∧ b.1 < m
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), mul_one,
        ite_eq_left_iff.mpr (fun hn ↦ (hn (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hi0,
          hj0, by omega, h.2⟩))).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero,
        ite_eq_right_iff.mpr (fun hp ↦ by rcases hp with ⟨_, _⟩ | h1 | h1 | h1 <;> omega)]
  · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    conv_lhs => rw [Subring.coe_mul, Matrix.mul_apply, congrArg (genYS m n R ^ ·) hi',
      congrArg (genXS m n R ^ ·) hj']
    have hprod : ∀ k : Fin (m + n - 1),
        ((genYS m n R ^ (i' + 1) : overlapToeplitzSubringS m n R) :
          Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) a k *
        ((genXS m n R ^ (j' + 1) : overlapToeplitzSubringS m n R) :
          Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) k b =
        if k.1 = m - 1 ∧ a.1 + (i' + 1) = m - 1 ∧ m - 1 + (j' + 1) = b.1 then 1 else 0 :=
      fun k ↦ by
        rw [genYS_pow_succ, genXS_pow_succ]
        split_ifs with h1 h2 h3 <;> first | omega | simp
    simp_rw [hprod]
    by_cases h : a.1 + (i' + 1) = m - 1 ∧ m - 1 + (j' + 1) = b.1
    · let k₀ : Fin (m + n - 1) := ⟨m - 1, by have := NeZero.pos n; omega⟩
      rw [sum_fin_ite_eq_of_unique _ _ k₀ ⟨rfl, h⟩ (fun k hk ↦ Fin.ext hk.1), mul_one,
        ite_eq_left_iff.mpr (fun hn ↦ (hn (Or.inr (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hi0,
          Nat.pos_of_ne_zero hj0, by omega, by omega⟩)))).elim)]
    · rw [sum_fin_ite_eq_zero _ _ (fun k hk ↦ h hk.2), mul_zero,
        ite_eq_right_iff.mpr (fun hp ↦ by rcases hp with ⟨_, _⟩ | h1 | h1 | h1 <;> omega)]

private noncomputable def invB (n m : ℕ) [NeZero n] [NeZero m] (R : Type*) [Ring R] :
    overlapToeplitzSubringS m n R →+ NoncommQuotRingB n m R where
  toFun M := ∑ i : Fin m, ∑ j : Fin n,
    coeffB n m R (M.1 ⟨m - 1 - i.1, by have := NeZero.pos n; have := i.isLt; omega⟩
      ⟨m - 1 + j.1, by have := NeZero.pos m; have := j.isLt; omega⟩) *
      genYB n m R ^ i.1 * genXB n m R ^ j.1
  map_zero' := by simp
  map_add' A B := by
    simp only [Subring.coe_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma fwdB_invB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (M : overlapToeplitzSubringS m n R) : fwdB n m R (invB n m R M) = M := by
  have hM := mem_overlapToeplitzSubringS.mp M.2
  have hm := NeZero.pos m; have hn := NeZero.pos n
  ext a b
  have hfwd : fwdB n m R (invB n m R M) = ∑ i : Fin m, ∑ j : Fin n,
      diagS m n R (M.1 ⟨m - 1 - i.1, by have := i.isLt; omega⟩
        ⟨m - 1 + j.1, by have := j.isLt; omega⟩) *
        genYS m n R ^ i.1 * genXS m n R ^ j.1 := by
    simp only [invB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul, map_pow,
      fwdB_coeffB, fwdB_genYB, fwdB_genXB]
  rw [hfwd]
  simp only [coe_finset_sum_subring, Matrix.sum_apply, diagS_mul_genYS_pow_mul_genXS_pow]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hlt := Fin.lt_def.mp hab
    by_cases hbm : b.1 < m
    · let i₀ : Fin m := ⟨b.1 - a.1, by omega⟩
      rw [sum_fin_prod_ite_eq_of_unique _ _ i₀ ⟨0, hn⟩ (Or.inr (Or.inl ⟨by dsimp [i₀]; omega, rfl,
        by dsimp [i₀]; omega, hbm⟩)) (fun i j hc ↦ by
        rcases hc with ⟨_, _, rfl⟩ | h2 | h3 | h4 <;>
          exact ⟨Fin.ext (by dsimp [i₀]; omega), Fin.ext (by dsimp; omega)⟩)]
      exact hM.2.2.1 ⟨m - 1 - i₀.1, by omega⟩ ⟨m - 1, by omega⟩ a b
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega)) (by dsimp; omega)
        hab.le hbm (by dsimp [i₀]; omega)
    · by_cases ham : m - 1 ≤ a.1
      · let j₀ : Fin n := ⟨b.1 - a.1, by have := b.isLt; omega⟩
        rw [sum_fin_prod_ite_eq_of_unique _ _ ⟨0, hm⟩ j₀ (Or.inr (Or.inr (Or.inl ⟨rfl,
          by dsimp [j₀]; omega, ham, by dsimp [j₀]; omega⟩))) (fun i j hc ↦ by
          rcases hc with ⟨_, _, rfl⟩ | h2 | h3 | h4 <;>
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp [j₀]; omega)⟩)]
        exact hM.2.2.2 ⟨m - 1, by omega⟩ ⟨m - 1 + j₀.1, by dsimp [j₀]; have := b.isLt; omega⟩
          a b le_rfl (Fin.le_iff_val_le_val.mpr (by dsimp [j₀]; omega)) ham hab.le
          (by dsimp [j₀]; omega)
      · let i₀ : Fin m := ⟨m - 1 - a.1, by omega⟩
        let j₀ : Fin n := ⟨b.1 - (m - 1), by have := b.isLt; omega⟩
        rw [sum_fin_prod_ite_eq_of_unique _ _ i₀ j₀ (Or.inr (Or.inr (Or.inr ⟨by dsimp [i₀]; omega,
          by dsimp [j₀]; omega, by dsimp [i₀]; omega, by dsimp [j₀]; omega⟩))) (fun i j hc ↦ by
          rcases hc with ⟨_, _, rfl⟩ | h2 | h3 | h4 <;>
            exact ⟨Fin.ext (by dsimp [i₀]; omega), Fin.ext (by dsimp [j₀]; omega)⟩)]
        rw [show (⟨m - 1 - i₀.1, by omega⟩ : Fin (m + n - 1)) = a from
            Fin.ext (by dsimp [i₀]; omega),
          show (⟨m - 1 + j₀.1, by have := b.isLt; omega⟩ : Fin (m + n - 1)) = b from
            Fin.ext (by dsimp [j₀]; omega)]
  · rw [sum_fin_prod_ite_eq_of_unique _ _ ⟨0, hm⟩ ⟨0, hn⟩ (Or.inl ⟨rfl, rfl, rfl⟩)
      (fun i j hc ↦ by
        rcases hc with ⟨h1, h2, _⟩ | h2 | h3 | h4 <;>
          exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)]
    exact hM.2.1 ⟨m - 1, by omega⟩ a
  · rw [hM.1 hba]
    exact sum_fin_prod_ite_eq_zero _ _ fun i j hc ↦ by
      have hlt := Fin.lt_def.mp hba
      rcases hc with ⟨_, _, rfl⟩ | h2 | h3 | h4 <;> omega

private lemma invB_fwdB {n m : ℕ} [NeZero n] [NeZero m] {R : Type*} [Ring R]
    (q : NoncommQuotRingB n m R) : invB n m R (fwdB n m R q) = q := by
  let S : AddSubmonoid (NoncommQuotRingB n m R) :=
    { carrier := {x | invB n m R (fwdB n m R x) = x}
      add_mem' := fun {a b} ha hb ↦ by
        change invB n m R (fwdB n m R (a + b)) = a + b; rw [map_add, map_add, ha, hb]
      zero_mem' := by change invB n m R (fwdB n m R 0) = 0; simp }
  have hgen : ∀ (r : R) (i : Fin m) (j : Fin n),
      coeffB n m R r * genYB n m R ^ i.1 * genXB n m R ^ j.1 ∈ S := fun r i j ↦ by
    change invB n m R (fwdB n m R (coeffB n m R r * genYB n m R ^ i.1 * genXB n m R ^ j.1)) =
      coeffB n m R r * genYB n m R ^ i.1 * genXB n m R ^ j.1
    have hfwd : ∀ (i' : Fin m) (j' : Fin n),
        coeffB n m R ((fwdB n m R (coeffB n m R r * genYB n m R ^ i.1 * genXB n m R ^ j.1)).1
          ⟨m - 1 - i'.1, by have := NeZero.pos n; have := i'.isLt; omega⟩
          ⟨m - 1 + j'.1, by have := NeZero.pos m; have := j'.isLt; omega⟩) *
          genYB n m R ^ i'.1 * genXB n m R ^ j'.1 =
        if i' = i ∧ j' = j then coeffB n m R r * genYB n m R ^ i'.1 * genXB n m R ^ j'.1 else 0 :=
      fun i' j' ↦ by
        rw [map_mul, map_mul, map_pow, map_pow, fwdB_coeffB, fwdB_genYB, fwdB_genXB,
          diagS_mul_genYS_pow_mul_genXS_pow]
        have hm := NeZero.pos m; have hi' := i'.isLt; have hj' := j'.isLt
        have hi := i.isLt; have hj := j.isLt
        by_cases h2 : i' = i ∧ j' = j
        · rcases h2 with ⟨rfl, rfl⟩
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (by
            rcases eq_or_ne i'.1 0 with h1 | h1 <;> rcases eq_or_ne j'.1 0 with h2 | h2
            · exact Or.inl ⟨h1, h2, by ext; simp [h1, h2]⟩
            · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega, by dsimp; omega, by dsimp; omega⟩))
            · exact Or.inr (Or.inl ⟨by omega, h2, by dsimp; omega, by dsimp; omega⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by dsimp; omega, rfl⟩)))).elim),
            ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨rfl, rfl⟩).elim)]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ (h2 (by
            rcases hp with ⟨_, _, h13⟩ | h2' | h3' | h4'
            · have hv := congrArg Fin.val h13; dsimp at hv
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · dsimp at h2'; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · dsimp at h3'; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · dsimp at h4'; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)).elim),
            map_zero, zero_mul, zero_mul, ite_eq_right_iff.mpr (fun hp ↦ (h2 hp).elim)]
    simp only [invB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hfwd]
    exact sum_fin_prod_ite_eq_of_unique _ _ i j ⟨rfl, rfl⟩ (fun _ _ h ↦ h)
  let Tset : AddSubmonoid (NoncommQuotRingB n m R) :=
    AddSubmonoid.closure {x | ∃ (r : R) (i : Fin m) (j : Fin n),
      x = coeffB n m R r * genYB n m R ^ i.1 * genXB n m R ^ j.1}
  suffices hmem : q ∈ Tset from
    (AddSubmonoid.closure_le (M := NoncommQuotRingB n m R)).mpr
      (by rintro x ⟨r, i, j, rfl⟩; exact hgen r i j) hmem
  induction q using noncommQuotRingB_induction with
  | hcoeff r =>
    exact AddSubmonoid.subset_closure ⟨r, ⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos n⟩, by simp⟩
  | hadd a b ha hb => exact Tset.add_mem ha hb
  | hmulX a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨r, i, j, rfl⟩
      rw [mul_assoc, ← pow_succ]
      by_cases hj : j.1 + 1 < n
      · exact AddSubmonoid.subset_closure ⟨r, i, ⟨j.1 + 1, hj⟩, rfl⟩
      · have hjn : j.1 + 1 = n := by have := j.isLt; omega
        rw [congrArg (genXB n m R ^ ·) hjn, genXB_pow, mul_zero]; exact Tset.zero_mem
    | zero => rw [zero_mul]; exact Tset.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy
  | hmulY a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨r, i, j, rfl⟩
      rcases eq_or_ne j.1 0 with hj0 | hj0
      · rw [hj0, pow_zero, mul_one, mul_assoc, ← pow_succ]
        by_cases hi : i.1 + 1 < m
        · exact AddSubmonoid.subset_closure ⟨r, ⟨i.1 + 1, hi⟩, ⟨0, NeZero.pos n⟩, by simp⟩
        · have him : i.1 + 1 = m := by have := i.isLt; omega
          rw [congrArg (genYB n m R ^ ·) him, genYB_pow, mul_zero]; exact Tset.zero_mem
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hj', pow_succ, mul_assoc, mul_assoc, mul_assoc (genXB n m R ^ j'),
          genXB_mul_genYB, mul_zero, mul_zero, mul_zero]
        exact Tset.zero_mem
    | zero => rw [zero_mul]; exact Tset.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy

/-- **Lemma 5.1(2) (repaired)**: for $n, m \ge 1$ and any ring $R$,
$B_{n,m}(R) \simeq S_{m,n}(R)$ (with swapped indices relative to `main.tex` lines 928, 957–975). -/
noncomputable def noncommQuotRingBEquivOverlapToeplitzS {n m : ℕ} [NeZero n] [NeZero m]
    (R : Type*) [Ring R] : NoncommQuotRingB n m R ≃+* overlapToeplitzSubringS m n R where
  toFun := fwdB n m R
  invFun := invB n m R
  left_inv := invB_fwdB
  right_inv := fwdB_invB
  map_mul' := (fwdB n m R).map_mul'
  map_add' := (fwdB n m R).map_add'

@[simp]
theorem noncommQuotRingBEquivOverlapToeplitzS_coeffB {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] (r : R) :
    (noncommQuotRingBEquivOverlapToeplitzS R (coeffB n m R r) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) = Matrix.diagonal (fun _ ↦ r) := by
  change (fwdB n m R (coeffB n m R r) : Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) = _
  rw [fwdB_coeffB]; rfl

@[simp]
theorem noncommQuotRingBEquivOverlapToeplitzS_genXB {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] :
    (noncommQuotRingBEquivOverlapToeplitzS R (genXB n m R) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) =
      Matrix.of fun i j ↦ if m - 1 ≤ i.1 ∧ i.1 + 1 = j.1 then 1 else 0 := by
  change (fwdB n m R (genXB n m R) : Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) = _
  rw [fwdB_genXB]; ext i j; simp [genXS, j.isLt]

@[simp]
theorem noncommQuotRingBEquivOverlapToeplitzS_genYB {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [Ring R] :
    (noncommQuotRingBEquivOverlapToeplitzS R (genYB n m R) :
      Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) =
      Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∧ j.1 < m then 1 else 0 := by
  change (fwdB n m R (genYB n m R) : Matrix (Fin (m + n - 1)) (Fin (m + n - 1)) R) = _
  rw [fwdB_genYB]; ext i j; simp [genYS]

private lemma not_isUnit_overlapS_iff_zero {m n : ℕ} [NeZero m] [NeZero n]
    {M : overlapToeplitzSubringS m n (ZMod 2)} :
    ¬ IsUnit M ↔ M.1 ⟨0, by have := NeZero.pos m; have := NeZero.pos n; omega⟩
      ⟨0, by have := NeZero.pos m; have := NeZero.pos n; omega⟩ = 0 := by
  rw [isUnit_overlapToeplitzSubringS_iff]
  generalize M.1 _ _ = a
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> simp

private def lastColOverlap (m n : ℕ) [NeZero m] [NeZero n] (hm : m < m + n - 1)
    (v : Fin m → ZMod 2) :
    {M : overlapToeplitzSubringS m n (ZMod 2) //
      ¬ IsUnit M ∧ ∀ Z : overlapToeplitzSubringS m n (ZMod 2), ¬ IsUnit Z → M * Z = 0} :=
  let k := m + n - 2
  have hk : k + 1 = m + n - 1 := by have := NeZero.pos m; have := NeZero.pos n; omega
  ⟨⟨Matrix.of fun i j : Fin (m + n - 1) ↦
      if h : j.1 = k ∧ i.1 < m then v ⟨i.1, h.2⟩ else 0, by
    rw [mem_overlapToeplitzSubringS]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_,
      fun i j i' j' hij hjn hi'j' hj'n _ ↦ ?_,
      fun i j i' j' hni hij hni' hi'j' hdiff ↦ ?_⟩ <;>
    simp only [Matrix.of_apply]
    · have hlt : j.1 < i.1 := hji; dsimp only [k]; split_ifs with h <;> first | omega | rfl
    · dsimp only [k]; split_ifs with hi hj <;> first | omega | rfl
    · dsimp only [k]; split_ifs with h1 h2 <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      have hj1 := j.isLt; have hj'1 := j'.isLt; dsimp only [k]
      split_ifs with ha hb
      · congr 1; ext; dsimp; omega
      · exfalso; apply hb; omega
      · exfalso; apply ha; omega
      · rfl⟩,
  ⟨not_isUnit_overlapS_iff_zero.mpr (by
      have := NeZero.pos m; simp [Matrix.of_apply, show 0 ≠ k by omega]),
    fun Z hZ ↦ by
      have hZ0 := not_isUnit_overlapS_iff_zero.mp hZ
      have hZm := mem_overlapToeplitzSubringS.mp Z.2
      have hZk : ∀ j : Fin (m + n - 1), Z.1 ⟨k, by omega⟩ j = 0 := fun j ↦ by
        rcases eq_or_ne j ⟨k, by omega⟩ with rfl | hj
        · exact (hZm.2.1 ⟨0, by omega⟩ ⟨k, by omega⟩).symm.trans hZ0
        · exact hZm.1 (show j < ⟨k, by omega⟩ from Fin.lt_def.mpr (by
            have := j.isLt; have := Fin.val_ne_of_ne hj; dsimp at *; omega))
      ext a b
      rw [Subring.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rcases eq_or_ne r ⟨k, by omega⟩ with rfl | hr
      · rw [hZk b, mul_zero]
      · have hr' : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
        simp [Matrix.of_apply, hr']⟩⟩

private def leftAnnRadS32 :
    (Fin 3 → ZMod 2) ≃
      {M : overlapToeplitzSubringS 3 2 (ZMod 2) //
        ¬ IsUnit M ∧ ∀ Z : overlapToeplitzSubringS 3 2 (ZMod 2), ¬ IsUnit Z → M * Z = 0} where
  toFun := lastColOverlap 3 2 (by decide)
  invFun M i := M.1.1 ⟨i.1, by omega⟩ 3
  left_inv v := by
    ext i
    change (if h : 3 = 3 ∧ i.1 < 3 then v ⟨i.1, h.2⟩ else 0) = v i
    split_ifs with h
    · rfl
    · exact absurd ⟨rfl, i.isLt⟩ h
  right_inv M := by
    obtain ⟨M, hMu, hMZ⟩ := M
    have hM0 := not_isUnit_overlapS_iff_zero.mp hMu
    have hMm := mem_overlapToeplitzSubringS.mp M.2
    have hdiag : ∀ k : Fin 4, M.1 k k = 0 := fun k ↦ (hMm.2.1 k 0).trans hM0
    have hX : ¬ IsUnit (genXS 3 2 (ZMod 2)) :=
      not_isUnit_overlapS_iff_zero.mpr (by simp [genXS, shiftBlock_apply])
    have hMX := congrArg Subtype.val (hMZ _ hX)
    have hM02 : M.1 0 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, genXS, shiftBlock_apply] using
        congrFun (congrFun hMX 0) 3
    have hM12 : M.1 1 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, genXS, shiftBlock_apply] using
        congrFun (congrFun hMX 1) 3
    have hM01 : M.1 0 1 = 0 :=
      (hMm.2.2.1 0 1 1 2 (by decide) (by decide) (by decide) (by decide) rfl).trans hM12
    apply Subtype.ext; apply Subtype.ext; ext a b
    dsimp only [lastColOverlap, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;>
      simp [hdiag, hM01, hM02, hM12, show M.1 1 0 = 0 from hMm.1 (by decide),
        show M.1 2 0 = 0 from hMm.1 (by decide), show M.1 2 1 = 0 from hMm.1 (by decide),
        show M.1 3 0 = 0 from hMm.1 (by decide), show M.1 3 1 = 0 from hMm.1 (by decide),
        show M.1 3 2 = 0 from hMm.1 (by decide)]

private def leftAnnRadS23 :
    (Fin 2 → ZMod 2) ≃
      {M : overlapToeplitzSubringS 2 3 (ZMod 2) //
        ¬ IsUnit M ∧ ∀ Z : overlapToeplitzSubringS 2 3 (ZMod 2), ¬ IsUnit Z → M * Z = 0} where
  toFun := lastColOverlap 2 3 (by decide)
  invFun M i := M.1.1 ⟨i.1, by omega⟩ 3
  left_inv v := by
    ext i
    change (if h : 3 = 3 ∧ i.1 < 2 then v ⟨i.1, h.2⟩ else 0) = v i
    split_ifs with h
    · rfl
    · exact absurd ⟨rfl, i.isLt⟩ h
  right_inv M := by
    obtain ⟨M, hMu, hMZ⟩ := M
    have hM0 := not_isUnit_overlapS_iff_zero.mp hMu
    have hMm := mem_overlapToeplitzSubringS.mp M.2
    have hdiag : ∀ k : Fin 4, M.1 k k = 0 := fun k ↦ (hMm.2.1 k 0).trans hM0
    have hX : ¬ IsUnit (genXS 2 3 (ZMod 2)) :=
      not_isUnit_overlapS_iff_zero.mpr (by simp [genXS, shiftBlock_apply])
    have hMX := congrArg Subtype.val (hMZ _ hX)
    have hM01 : M.1 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, genXS, shiftBlock_apply] using
        congrFun (congrFun hMX 0) 2
    have hM02 : M.1 0 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, genXS, shiftBlock_apply, hM01] using
        congrFun (congrFun hMX 0) 3
    have hM12 : M.1 1 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, genXS, shiftBlock_apply, hM0] using
        congrFun (congrFun hMX 1) 3
    have hM23 : M.1 2 3 = 0 :=
      (hMm.2.2.2 2 3 1 2 (by decide) (by decide) (by decide) (by decide) rfl).trans hM12
    apply Subtype.ext; apply Subtype.ext; ext a b
    dsimp only [lastColOverlap, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;>
      simp [hdiag, hM01, hM02, hM12, hM23, show M.1 1 0 = 0 from hMm.1 (by decide),
        show M.1 2 0 = 0 from hMm.1 (by decide), show M.1 2 1 = 0 from hMm.1 (by decide),
        show M.1 3 0 = 0 from hMm.1 (by decide), show M.1 3 1 = 0 from hMm.1 (by decide),
        show M.1 3 2 = 0 from hMm.1 (by decide)]

/-- **Erratum disproof for Lemma 5.1(2)**: the unswapped statement $B_{n,m}(R) \simeq S_{n,m}(R)$
in `main.tex` lines 928 and 957–975 fails for $(n, m, R) = (2, 3, \mathbb{F}_2)$, because the left
annihilator of the non-unit ideal has cardinality $8$ in $B_{2,3}(\mathbb{F}_2) \simeq
S_{3,2}(\mathbb{F}_2)$ and cardinality $4$ in $S_{2,3}(\mathbb{F}_2)$. -/
theorem not_nonempty_noncommQuotRingB_two_three_ringEquiv_overlapToeplitzS_two_three :
    ¬ Nonempty (NoncommQuotRingB 2 3 (ZMod 2) ≃+* overlapToeplitzSubringS 2 3 (ZMod 2)) := by
  rintro ⟨e⟩
  let f : overlapToeplitzSubringS 3 2 (ZMod 2) ≃+* overlapToeplitzSubringS 2 3 (ZMod 2) :=
    (noncommQuotRingBEquivOverlapToeplitzS (ZMod 2)).symm.trans e
  let eAnn :
      {M : overlapToeplitzSubringS 3 2 (ZMod 2) //
        ¬ IsUnit M ∧ ∀ Z : overlapToeplitzSubringS 3 2 (ZMod 2), ¬ IsUnit Z → M * Z = 0} ≃
      {N : overlapToeplitzSubringS 2 3 (ZMod 2) //
        ¬ IsUnit N ∧ ∀ W : overlapToeplitzSubringS 2 3 (ZMod 2), ¬ IsUnit W → N * W = 0} :=
    { toFun := fun M ↦ ⟨f M.1,
        mt (fun h ↦ by simpa using h.map f.symm) M.2.1,
        fun W hW ↦ by
          have hW' : ¬ IsUnit (f.symm W) := mt (fun h ↦ by simpa using h.map f) hW
          have h0 := congrArg f (M.2.2 (f.symm W) hW')
          simpa [map_mul, map_zero] using h0⟩
      invFun := fun N ↦ ⟨f.symm N.1,
        mt (fun h ↦ by simpa using h.map f) N.2.1,
        fun Z hZ ↦ by
          have hZ' : ¬ IsUnit (f Z) := mt (fun h ↦ by simpa using h.map f.symm) hZ
          have h0 := congrArg f.symm (N.2.2 (f Z) hZ')
          simpa [map_mul, map_zero] using h0⟩
      left_inv := fun M ↦ Subtype.ext (f.symm_apply_apply M.1)
      right_inv := fun N ↦ Subtype.ext (f.apply_symm_apply N.1) }
  have hcard : Fintype.card (Fin 3 → ZMod 2) = Fintype.card (Fin 2 → ZMod 2) :=
    Fintype.card_congr ((Equiv.trans leftAnnRadS32 eAnn).trans leftAnnRadS23.symm)
  simp at hcard

/-- Degenerate index witness for Lemma 5.1(2): $B_{0,2}(\mathbb{F}_2)$ is the zero ring
(since $x^0 = 1 = 0$), whereas $S_{2,0}(\mathbb{F}_2) \simeq \mathbb{F}_2$ is nontrivial. -/
theorem not_nonempty_noncommQuotRingB_zero_two_ringEquiv_overlapToeplitzS_two_zero :
    ¬ Nonempty (NoncommQuotRingB 0 2 (ZMod 2) ≃+* overlapToeplitzSubringS 2 0 (ZMod 2)) := by
  rintro ⟨e⟩
  have h10 : (1 : NoncommQuotRingB 0 2 (ZMod 2)) = 0 := by
    simpa [pow_zero] using (genXB_pow (n := 0) (m := 2) (R := ZMod 2))
  have he10 : (1 : overlapToeplitzSubringS 2 0 (ZMod 2)) = 0 := by
    simpa using congrArg e h10
  exact zero_ne_one (congrFun (congrFun (congrArg Subtype.val he10) 0) 0).symm

end Lemma51B

end Papers.arxiv_2402_15455

end
