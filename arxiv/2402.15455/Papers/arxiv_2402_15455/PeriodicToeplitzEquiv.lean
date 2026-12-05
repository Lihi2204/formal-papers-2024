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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_15455.MatrixQuotientRings
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Parity-Periodic Toeplitz Equivalence: Lemma 5.1(3)

This module formalizes Lemma 5.1(3) in Section 5 of `arXiv:2402.15455v1` (*Rings with $u - 1$
quasinilpotent for each unit $u$*, by Peter Danchev, Arash Javan, Omid Hasanzadeh, and Ahmad
Moussavi), proved under standard Lean axioms over arbitrary associative unital rings `R`:

- `altQuotRingCEquivPeriodicToeplitzU`: $C_n(R) \simeq U_n(R)$ for every $n \ge 2$.
- `not_nonempty_altQuotRingC_one_ringEquiv_periodicToeplitzU_one`: sharpness witness showing that
  at $n = 1$, $C_1(\mathbb{F}_2)$ is the zero ring while $U_1(\mathbb{F}_2) \simeq \mathbb{F}_2$.

## Source correspondence

- `main.tex` Section 5, Lemma 5.1(3) (`\label{section 3 lemma}`, lines 930, 978–991,
  `arXiv:2402.15455v1`).

## Formalization Notes

- In `main.tex` line 981, the codomain of $\phi : C_n(R) \to U_n(R)$ is misprinted as
  $S_{n,m}(R)$, and the isomorphism requires $n \ge 2$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_15455

section Lemma51C

private lemma commute_diagonal_zero_one_U {N : ℕ} {R : Type*} [Ring R] (r : R)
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

private lemma diagonal_mul_matrix_apply_U {N : ℕ} {R : Type*} [Ring R] (r : R)
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (Matrix.diagonal (fun _ : Fin N ↦ r) * M) i j = r * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl.symm, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma diagonal_entry_const_toeplitz_U {N : ℕ} {R : Type*} [Ring R] (r : R)
    {i j i' j' : Fin N} (hij : i ≤ j) (hi'j' : i' ≤ j') (hdiff : j.1 - i.1 = j'.1 - i'.1) :
    Matrix.diagonal (fun _ : Fin N ↦ r) i j = Matrix.diagonal (fun _ : Fin N ↦ r) i' j' := by
  have hij' : i = j ↔ i' = j' := by
    simp only [Fin.ext_iff]
    have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'; omega
  by_cases h : i = j
  · rw [h, hij'.mp h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (mt hij'.mpr h)]

private lemma coe_finset_sum_subring_U {N : ℕ} {R : Type*} [Ring R]
    (K : Subring (Matrix (Fin N) (Fin N) R)) {ι : Type*} (s : Finset ι) (f : ι → K) :
    ((∑ x ∈ s, f x : K) : Matrix (Fin N) (Fin N) R) = ∑ x ∈ s, (f x : Matrix (Fin N) (Fin N) R) :=
  map_sum K.subtype f s

private lemma sum_fin_ite_eq_of_unique_U {N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → R) (k₀ : Fin N)
    (hk₀ : P k₀) (huniq : ∀ k, P k → k = k₀) :
    (∑ k : Fin N, if P k then f k else 0) = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · exact ite_eq_left_iff.mpr fun hn ↦ (hn hk₀).elim
  · intro k _ hk; exact ite_eq_right_iff.mpr fun hp ↦ (hk (huniq k hp)).elim
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma sum_fin_ite_eq_zero_U {N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : Fin N → Prop) [DecidablePred P] (f : Fin N → R) (hnone : ∀ k, ¬ P k) :
    (∑ k : Fin N, if P k then f k else 0) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hp ↦ (hnone k hp).elim

private def diagU (n : ℕ) (R : Type*) [Ring R] : R →+* periodicToeplitzSubringU n R where
  toFun r := ⟨Matrix.diagonal (fun _ : Fin n ↦ r), by
    rw [mem_periodicToeplitzSubringU]
    refine ⟨Matrix.blockTriangular_diagonal _, fun _ _ ↦ by simp,
      fun _ _ _ _ hij hi'j' hd _ ↦ diagonal_entry_const_toeplitz_U r hij hi'j' hd⟩⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' _ _ := Subtype.ext (Matrix.diagonal_mul_diagonal _ _).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' _ _ := Subtype.ext (Matrix.diagonal_add _ _).symm

private def genXU (n : ℕ) (R : Type*) [Ring R] : periodicToeplitzSubringU n R :=
  ⟨Matrix.of fun i j ↦ if i.1 % 2 = 1 ∧ i.1 + 1 = j.1 then 1 else 0, by
    rw [mem_periodicToeplitzSubringU]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j i' j' hij hi'j' hd hmod ↦ ?_⟩ <;>
    simp only [Matrix.of_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega⟩

private def genYU (n : ℕ) (R : Type*) [Ring R] : periodicToeplitzSubringU n R :=
  ⟨Matrix.of fun i j ↦ if i.1 % 2 = 0 ∧ i.1 + 1 = j.1 then 1 else 0, by
    rw [mem_periodicToeplitzSubringU]
    refine ⟨fun i j hji ↦ ?_, fun i j ↦ ?_, fun i j i' j' hij hi'j' hd hmod ↦ ?_⟩ <;>
    simp only [Matrix.of_apply]
    · have hlt : j.1 < i.1 := hji; split_ifs with h <;> first | omega | rfl
    · split_ifs with h1 h2 <;> first | omega | rfl
    · have h1 : i.1 ≤ j.1 := hij; have h2 : i'.1 ≤ j'.1 := hi'j'
      split_ifs with ha hb <;> first | rfl | omega⟩

private lemma genXU_zero_or_one (n : ℕ) (R : Type*) [Ring R] (i j : Fin n) :
    (genXU n R).1 i j = 0 ∨ (genXU n R).1 i j = 1 :=
  show (if i.1 % 2 = 1 ∧ i.1 + 1 = j.1 then (1 : R) else 0) = 0 ∨
      (if i.1 % 2 = 1 ∧ i.1 + 1 = j.1 then (1 : R) else 0) = 1 from by
    split_ifs <;> simp

private lemma genYU_zero_or_one (n : ℕ) (R : Type*) [Ring R] (i j : Fin n) :
    (genYU n R).1 i j = 0 ∨ (genYU n R).1 i j = 1 :=
  show (if i.1 % 2 = 0 ∧ i.1 + 1 = j.1 then (1 : R) else 0) = 0 ∨
      (if i.1 % 2 = 0 ∧ i.1 + 1 = j.1 then (1 : R) else 0) = 1 from by
    split_ifs <;> simp

private lemma genXU_sq (n : ℕ) (R : Type*) [Ring R] : genXU n R ^ 2 = 0 := by
  ext i j
  rw [sq, Subring.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change (if i.1 % 2 = 1 ∧ i.1 + 1 = l.1 then (1 : R) else 0) *
      (if l.1 % 2 = 1 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
  split_ifs with h1 h2 <;> first | omega | simp

private lemma genYU_sq (n : ℕ) (R : Type*) [Ring R] : genYU n R ^ 2 = 0 := by
  ext i j
  rw [sq, Subring.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change (if i.1 % 2 = 0 ∧ i.1 + 1 = l.1 then (1 : R) else 0) *
      (if l.1 % 2 = 0 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
  split_ifs with h1 h2 <;> first | omega | simp

private lemma altProd_genXU_genYU_succ (n : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin n) :
    ((altProd (genXU n R) (genYU n R) (k + 1) : periodicToeplitzSubringU n R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i.1 % 2 = 1 ∧ i.1 + (k + 1) = j.1 then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [altProd_succ, altProd_zero, ite_eq_left_iff.mpr (fun hn ↦ (hn Even.zero).elim), one_mul]
    rfl
  | succ k ih =>
    rw [altProd_succ, Subring.coe_mul, Matrix.mul_apply]
    by_cases h : i.1 % 2 = 1 ∧ i.1 + (k + 1 + 1) = j.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      let l₀ : Fin n := ⟨i.1 + (k + 1), by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single l₀]
      · rw [ih i l₀]
        have hl₀ : i.1 % 2 = 1 ∧ i.1 + (k + 1) = l₀.1 := ⟨h.1, rfl⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hl₀).elim), one_mul]
        by_cases hk : Even (k + 1)
        · have hkmod : (k + 1) % 2 = 0 := Nat.even_iff.mp hk
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
          change (if l₀.1 % 2 = 1 ∧ l₀.1 + 1 = j.1 then (1 : R) else 0) = 1
          exact ite_eq_left_iff.mpr fun hn ↦
            (hn ⟨by dsimp [l₀]; omega, by dsimp [l₀]; omega⟩).elim
        · have hkmod : (k + 1) % 2 = 1 := Nat.not_even_iff.mp hk
          rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
          change (if l₀.1 % 2 = 0 ∧ l₀.1 + 1 = j.1 then (1 : R) else 0) = 1
          exact ite_eq_left_iff.mpr fun hn ↦
            (hn ⟨by dsimp [l₀]; omega, by dsimp [l₀]; omega⟩).elim
      · intro l _ hl
        rw [ih i l]
        by_cases hk : Even (k + 1)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
          change (if i.1 % 2 = 1 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
              (if l.1 % 2 = 1 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
          split_ifs with h1 h2
          · exfalso; apply hl; ext; dsimp [l₀]; omega
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
          change (if i.1 % 2 = 1 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
              (if l.1 % 2 = 0 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
          split_ifs with h1 h2
          · exfalso; apply hl; ext; dsimp [l₀]; omega
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ih i l]
      by_cases hk : Even (k + 1)
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
        change (if i.1 % 2 = 1 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
            (if l.1 % 2 = 1 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
        split_ifs with h1 h2 <;> first | (exfalso; exact h ⟨h1.1, by omega⟩) | simp
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
        change (if i.1 % 2 = 1 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
            (if l.1 % 2 = 0 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
        split_ifs with h1 h2 <;> first | (exfalso; exact h ⟨h1.1, by omega⟩) | simp

private lemma altProdY_genXU_genYU_succ (n : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin n) :
    ((altProdY (genXU n R) (genYU n R) (k + 1) : periodicToeplitzSubringU n R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i.1 % 2 = 0 ∧ i.1 + (k + 1) = j.1 then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [altProdY_succ, altProdY_zero, ite_eq_left_iff.mpr (fun hn ↦ (hn Even.zero).elim), one_mul]
    rfl
  | succ k ih =>
    rw [altProdY_succ, Subring.coe_mul, Matrix.mul_apply]
    by_cases h : i.1 % 2 = 0 ∧ i.1 + (k + 1 + 1) = j.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      let l₀ : Fin n := ⟨i.1 + (k + 1), by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single l₀]
      · rw [ih i l₀]
        have hl₀ : i.1 % 2 = 0 ∧ i.1 + (k + 1) = l₀.1 := ⟨h.1, rfl⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hl₀).elim), one_mul]
        by_cases hk : Even (k + 1)
        · have hkmod : (k + 1) % 2 = 0 := Nat.even_iff.mp hk
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
          change (if l₀.1 % 2 = 0 ∧ l₀.1 + 1 = j.1 then (1 : R) else 0) = 1
          exact ite_eq_left_iff.mpr fun hn ↦
            (hn ⟨by dsimp [l₀]; omega, by dsimp [l₀]; omega⟩).elim
        · have hkmod : (k + 1) % 2 = 1 := Nat.not_even_iff.mp hk
          rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
          change (if l₀.1 % 2 = 1 ∧ l₀.1 + 1 = j.1 then (1 : R) else 0) = 1
          exact ite_eq_left_iff.mpr fun hn ↦
            (hn ⟨by dsimp [l₀]; omega, by dsimp [l₀]; omega⟩).elim
      · intro l _ hl
        rw [ih i l]
        by_cases hk : Even (k + 1)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
          change (if i.1 % 2 = 0 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
              (if l.1 % 2 = 0 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
          split_ifs with h1 h2
          · exfalso; apply hl; ext; dsimp [l₀]; omega
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
          change (if i.1 % 2 = 0 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
              (if l.1 % 2 = 1 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
          split_ifs with h1 h2
          · exfalso; apply hl; ext; dsimp [l₀]; omega
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ih i l]
      by_cases hk : Even (k + 1)
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
        change (if i.1 % 2 = 0 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
            (if l.1 % 2 = 0 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
        split_ifs with h1 h2 <;> first | (exfalso; exact h ⟨h1.1, by omega⟩) | simp
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim)]
        change (if i.1 % 2 = 0 ∧ i.1 + (k + 1) = l.1 then (1 : R) else 0) *
            (if l.1 % 2 = 1 ∧ l.1 + 1 = j.1 then 1 else 0) = 0
        split_ifs with h1 h2 <;> first | (exfalso; exact h ⟨h1.1, by omega⟩) | simp

private lemma altProd_genXU_genYU_pred_of_two_le {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    altProd (genXU n R) (genYU n R) (n - 1) = 0 := by
  have hpred : n - 1 = (n - 2) + 1 := by omega
  ext i j
  rw [hpred, altProd_genXU_genYU_succ, ZeroMemClass.coe_zero, Matrix.zero_apply]
  split_ifs with h
  · exfalso; have := j.isLt; omega
  · rfl

private noncomputable def fwdU {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    AltQuotRingC n R →+* periodicToeplitzSubringU n R :=
  liftC (diagU n R) (genXU n R) (genYU n R)
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one_U r _ (genXU_zero_or_one n R)))
    (fun r ↦ Subtype.ext (commute_diagonal_zero_one_U r _ (genYU_zero_or_one n R)))
    (genXU_sq n R) (altProd_genXU_genYU_pred_of_two_le hn R) (genYU_sq n R)

@[simp]
private lemma fwdU_coeffC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] (r : R) :
    fwdU hn R (coeffC n R r) = diagU n R r :=
  liftC_coeffC _ _ _ _ _ _ _ _ r

@[simp]
private lemma fwdU_genXC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    fwdU hn R (genXC n R) = genXU n R :=
  liftC_genXC _ _ _ _ _ _ _ _

@[simp]
private lemma fwdU_genYC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    fwdU hn R (genYC n R) = genYU n R :=
  liftC_genYC _ _ _ _ _ _ _ _

private lemma diagU_mul_altProd {n : ℕ} {R : Type*} [Ring R] (r : R) {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin n) :
    ((diagU n R r * altProd (genXU n R) (genYU n R) k : periodicToeplitzSubringU n R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i.1 % 2 = 1 ∧ i.1 + k = j.1 then r else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Subring.coe_mul, diagU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    diagonal_mul_matrix_apply_U, altProd_genXU_genYU_succ]
  split_ifs <;> simp

private lemma diagU_mul_altProdY {n : ℕ} {R : Type*} [Ring R] (r : R) {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin n) :
    ((diagU n R r * altProdY (genXU n R) (genYU n R) k : periodicToeplitzSubringU n R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i.1 % 2 = 0 ∧ i.1 + k = j.1 then r else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Subring.coe_mul, diagU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    diagonal_mul_matrix_apply_U, altProdY_genXU_genYU_succ]
  split_ifs <;> simp

private def oddEntryU {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (M : periodicToeplitzSubringU n R) (k : ℕ) : R :=
  if h : k + 1 < n then M.1 ⟨1, by omega⟩ ⟨k + 1, h⟩ else 0

private lemma oddEntryU_zero {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] (k : ℕ) :
    oddEntryU hn (0 : periodicToeplitzSubringU n R) k = 0 := by
  dsimp [oddEntryU]; split_ifs <;> rfl

private lemma oddEntryU_add {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (A B : periodicToeplitzSubringU n R) (k : ℕ) :
    oddEntryU hn (A + B) k = oddEntryU hn A k + oddEntryU hn B k := by
  dsimp [oddEntryU]
  split_ifs
  · rfl
  · simp

private lemma oddEntryU_of_lt {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (M : periodicToeplitzSubringU n R) {k : ℕ} (hk : k + 1 < n) :
    oddEntryU hn M k = M.1 ⟨1, by omega⟩ ⟨k + 1, hk⟩ := by
  dsimp [oddEntryU]
  split_ifs
  rfl

private noncomputable def invU {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    periodicToeplitzSubringU n R →+ AltQuotRingC n R where
  toFun M :=
    coeffC n R (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) +
      (∑ k : Fin n, if 0 < k.1 then
        coeffC n R (M.1 ⟨0, by omega⟩ ⟨k.1, k.isLt⟩) *
          altProdY (genXC n R) (genYC n R) k.1 else 0) +
      (∑ k : Fin n, if 0 < k.1 ∧ k.1 + 1 < n then
        coeffC n R (oddEntryU hn M k.1) *
          altProd (genXC n R) (genYC n R) k.1 else 0)
  map_zero' := by simp [oddEntryU_zero]
  map_add' A B := by
    have hsplit : ∀ (P : Fin n → Prop) [DecidablePred P] (f g : Fin n → AltQuotRingC n R),
        (∑ k : Fin n, if P k then f k + g k else 0) =
          (∑ k : Fin n, if P k then f k else 0) +
            (∑ k : Fin n, if P k then g k else 0) := fun P _ f g ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    simp only [Subring.coe_add, Matrix.add_apply, oddEntryU_add, map_add, add_mul, hsplit]
    abel

private lemma fwdU_invU {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (M : periodicToeplitzSubringU n R) : fwdU hn R (invU hn R M) = M := by
  have hM := mem_periodicToeplitzSubringU.mp M.2
  ext i j
  have hfwd : fwdU hn R (invU hn R M) =
      diagU n R (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) +
      (∑ k : Fin n, if 0 < k.1 then
        diagU n R (M.1 ⟨0, by omega⟩ ⟨k.1, k.isLt⟩) *
          altProdY (genXU n R) (genYU n R) k.1 else 0) +
      (∑ k : Fin n, if 0 < k.1 ∧ k.1 + 1 < n then
        diagU n R (oddEntryU hn M k.1) *
          altProd (genXU n R) (genYU n R) k.1 else 0) := by
    simp only [invU, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_sum,
      apply_ite (fwdU hn R), map_zero, map_mul, fwdU_coeffC, map_altProdY, map_altProd,
      fwdU_genXC, fwdU_genYC]
  rw [hfwd]
  simp only [Subring.coe_add, coe_finset_sum_subring_U, Matrix.add_apply, Matrix.sum_apply]
  have hd0 : ((diagU n R (M.1 ⟨0, by omega⟩ ⟨0, by omega⟩) : periodicToeplitzSubringU n R) :
      Matrix (Fin n) (Fin n) R) i j =
      if i = j then M.1 ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := by
    change Matrix.diagonal (fun _ ↦ _) i j = _; by_cases h : i = j <;> simp [h]
  have hEvenTerm : ∀ k : Fin n,
      ((if 0 < k.1 then
        diagU n R (M.1 ⟨0, by omega⟩ ⟨k.1, k.isLt⟩) *
          altProdY (genXU n R) (genYU n R) k.1 else 0 : periodicToeplitzSubringU n R) :
        Matrix (Fin n) (Fin n) R) i j =
      if 0 < k.1 ∧ i.1 % 2 = 0 ∧ i.1 + k.1 = j.1 then
        M.1 ⟨0, by omega⟩ ⟨k.1, k.isLt⟩ else 0 := fun k ↦ by
    by_cases hk : 0 < k.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), diagU_mul_altProdY _ hk]
      by_cases hc : i.1 % 2 = 0 ∧ i.1 + k.1 = j.1 <;> simp [hk, hc]
    · simp [hk]
  have hOddTerm : ∀ k : Fin n,
      ((if 0 < k.1 ∧ k.1 + 1 < n then
        diagU n R (oddEntryU hn M k.1) *
          altProd (genXU n R) (genYU n R) k.1 else 0 : periodicToeplitzSubringU n R) :
        Matrix (Fin n) (Fin n) R) i j =
      if 0 < k.1 ∧ k.1 + 1 < n ∧ i.1 % 2 = 1 ∧ i.1 + k.1 = j.1 then
        oddEntryU hn M k.1 else 0 := fun k ↦ by
    by_cases hk : 0 < k.1 ∧ k.1 + 1 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), diagU_mul_altProd _ hk.1]
      by_cases hc : i.1 % 2 = 1 ∧ i.1 + k.1 = j.1 <;> simp [hk.1, hk.2, hc]
    · have hk' : ¬ (0 < k.1 ∧ k.1 + 1 < n ∧ i.1 % 2 = 1 ∧ i.1 + k.1 = j.1) :=
        fun h ↦ hk ⟨h.1, h.2.1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hk' h).elim), ZeroMemClass.coe_zero, Matrix.zero_apply]
  simp_rw [hd0, hEvenTerm, hOddTerm]
  have hEvenSum : (∑ k : Fin n, if 0 < k.1 ∧ i.1 % 2 = 0 ∧ i.1 + k.1 = j.1 then
      M.1 ⟨0, by omega⟩ ⟨k.1, k.isLt⟩ else 0) =
      if i < j ∧ i.1 % 2 = 0 then M.1 i j else 0 := by
    by_cases h : i < j ∧ i.1 % 2 = 0
    · have hij := Fin.lt_def.mp h.1
      rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' h).elim)]
      let k₀ : Fin n := ⟨j.1 - i.1, by omega⟩
      rw [sum_fin_ite_eq_of_unique_U _ _ k₀ ⟨by dsimp [k₀]; omega, h.2, by dsimp [k₀]; omega⟩
        (fun k hk ↦ Fin.ext (by dsimp [k₀]; omega))]
      exact hM.2.2 ⟨0, by omega⟩ ⟨k₀.1, k₀.isLt⟩ i j
        (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) h.1.le (by dsimp [k₀]) h.2.symm
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      exact sum_fin_ite_eq_zero_U _ _ fun k hk ↦ h ⟨Fin.lt_def.mpr (by omega), hk.2.1⟩
  have hOddSum : (∑ k : Fin n, if 0 < k.1 ∧ k.1 + 1 < n ∧ i.1 % 2 = 1 ∧ i.1 + k.1 = j.1 then
      oddEntryU hn M k.1 else 0) =
      if i < j ∧ i.1 % 2 = 1 then M.1 i j else 0 := by
    by_cases h : i < j ∧ i.1 % 2 = 1
    · have hij := Fin.lt_def.mp h.1
      have hi1 : 1 ≤ i.1 := by omega
      have hj := j.isLt
      rw [ite_eq_left_iff.mpr (fun hn' ↦ (hn' h).elim)]
      let k₀ : Fin n := ⟨j.1 - i.1, by omega⟩
      have hk₀ : 0 < k₀.1 ∧ k₀.1 + 1 < n ∧ i.1 % 2 = 1 ∧ i.1 + k₀.1 = j.1 :=
        ⟨by dsimp [k₀]; omega, by dsimp [k₀]; omega, h.2, by dsimp [k₀]; omega⟩
      rw [sum_fin_ite_eq_of_unique_U _ _ k₀ hk₀ (fun k hk ↦ Fin.ext (by dsimp [k₀]; omega)),
        oddEntryU_of_lt hn M hk₀.2.1]
      exact hM.2.2 ⟨1, by omega⟩ ⟨k₀.1 + 1, hk₀.2.1⟩ i j
        (Fin.le_iff_val_le_val.mpr (by dsimp [k₀]; omega)) h.1.le
        (by dsimp [k₀]) h.2.symm
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
      exact sum_fin_ite_eq_zero_U _ _ fun k hk ↦ h ⟨Fin.lt_def.mpr (by omega), hk.2.2.1⟩
  rw [hEvenSum, hOddSum]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij.ne h).elim), zero_add]
    rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
    · simp [hij, h0]
    · simp [hij, h1]
  · simp only [↓reduceIte, lt_self_iff_false, false_and, add_zero]
    exact hM.2.1 ⟨0, by omega⟩ i
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hji.ne' h).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (hji.not_gt hc.1).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (hji.not_gt hc.1).elim), add_zero, add_zero]
    exact (hM.1 hji).symm

private lemma altProd_genXC_genYC_eq_zero_of_le {n : ℕ} {R : Type*} [Ring R] {k : ℕ}
    (hk : n - 1 ≤ k) : altProd (genXC n R) (genYC n R) k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact altProd_genXC_genYC_pred
  | succ d ih => rw [← add_assoc, altProd_succ, ih, zero_mul]

private lemma altProdY_genXC_genYC_eq_zero_of_le {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    {k : ℕ} (hk : n ≤ k) : altProdY (genXC n R) (genYC n R) k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    have h1 : altProdY (genXC n R) (genYC n R) n =
        altProdY (genXC n R) (genYC n R) ((n - 1) + 1) :=
      congrArg (altProdY (genXC n R) (genYC n R)) (by omega)
    rw [add_zero, h1, ← mul_altProd, altProd_genXC_genYC_pred, mul_zero]
  | succ d ih => rw [← add_assoc, altProdY_succ, ih, zero_mul]

private lemma altProd_genXC_mul_genXC {n : ℕ} {R : Type*} [Ring R] :
    ∀ k : ℕ, altProd (genXC n R) (genYC n R) k * genXC n R = 0 ∨
      altProd (genXC n R) (genYC n R) k * genXC n R =
        altProd (genXC n R) (genYC n R) (k + 1)
  | 0 => Or.inr (by simp)
  | k + 1 => by
    by_cases hk : Even k
    · left
      rw [altProd_succ, ite_eq_left_iff.mpr (fun hn' ↦ (hn' hk).elim), mul_assoc, ← sq,
        genXC_sq, mul_zero]
    · right
      have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
      rw [altProd_succ (k := k + 1), ite_eq_left_iff.mpr (fun hn' ↦ (hn' hk1).elim)]

private lemma altProd_genXC_mul_genYC {n : ℕ} {R : Type*} [Ring R] :
    ∀ k : ℕ, (k = 0 ∧ altProd (genXC n R) (genYC n R) k * genYC n R =
        altProdY (genXC n R) (genYC n R) 1) ∨
      altProd (genXC n R) (genYC n R) k * genYC n R = 0 ∨
      altProd (genXC n R) (genYC n R) k * genYC n R =
        altProd (genXC n R) (genYC n R) (k + 1)
  | 0 => Or.inl ⟨rfl, by simp⟩
  | k + 1 => by
    right
    by_cases hk : Even k
    · right
      have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      rw [altProd_succ (k := k + 1), ite_eq_right_iff.mpr (fun hp ↦ (hk1 hp).elim)]
    · left
      rw [altProd_succ, ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim), mul_assoc, ← sq,
        genYC_sq, mul_zero]

private lemma altProdY_genXC_mul_genXC {n : ℕ} {R : Type*} [Ring R] (k : ℕ) :
    altProdY (genXC n R) (genYC n R) (k + 1) * genXC n R = 0 ∨
      altProdY (genXC n R) (genYC n R) (k + 1) * genXC n R =
        altProdY (genXC n R) (genYC n R) (k + 2) := by
  by_cases hk : Even k
  · right
    have hk1 : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
    rw [altProdY_succ (k := k + 1), ite_eq_right_iff.mpr (fun hp ↦ (hk1 hp).elim)]
  · left
    rw [altProdY_succ, ite_eq_right_iff.mpr (fun hp ↦ (hk hp).elim), mul_assoc, ← sq,
      genXC_sq, mul_zero]

private lemma altProdY_genXC_mul_genYC {n : ℕ} {R : Type*} [Ring R] (k : ℕ) :
    altProdY (genXC n R) (genYC n R) (k + 1) * genYC n R = 0 ∨
      altProdY (genXC n R) (genYC n R) (k + 1) * genYC n R =
        altProdY (genXC n R) (genYC n R) (k + 2) := by
  by_cases hk : Even k
  · left
    rw [altProdY_succ, ite_eq_left_iff.mpr (fun hn' ↦ (hn' hk).elim), mul_assoc, ← sq,
      genYC_sq, mul_zero]
  · right
    have hk1 : Even (k + 1) := by simp [Nat.even_add_one, hk]
    rw [altProdY_succ (k := k + 1), ite_eq_left_iff.mpr (fun hn' ↦ (hn' hk1).elim)]

private lemma invU_fwdU {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] (q : AltQuotRingC n R) :
    invU hn R (fwdU hn R q) = q := by
  let S : AddSubmonoid (AltQuotRingC n R) :=
    { carrier := {x | invU hn R (fwdU hn R x) = x}
      add_mem' := fun {a b} ha hb ↦ by
        change invU hn R (fwdU hn R (a + b)) = a + b; rw [map_add, map_add, ha, hb]
      zero_mem' := by change invU hn R (fwdU hn R 0) = 0; simp }
  have hcoeff_alt : ∀ (r : R) (k : ℕ),
      coeffC n R r * altProd (genXC n R) (genYC n R) k ∈ S := fun r k ↦ by
    rcases lt_or_ge k (n - 1) with hkn | hkn
    · change invU hn R (fwdU hn R (coeffC n R r * altProd (genXC n R) (genYC n R) k)) =
        coeffC n R r * altProd (genXC n R) (genYC n R) k
      rcases eq_or_ne k 0 with rfl | hk0
      · have hdiag : ∀ a b : Fin n,
            (fwdU hn R (coeffC n R r * altProd (genXC n R) (genYC n R) 0)).1 a b =
              if a = b then r else 0 := fun a b ↦ by
          rw [altProd_zero, mul_one, fwdU_coeffC]
          change Matrix.diagonal (fun _ ↦ r) a b = _; by_cases h : a = b <;> simp [h]
        have hOdd0 : (∑ x : Fin n, if 0 < x.1 ∧ x.1 + 1 < n then
            coeffC n R (oddEntryU hn
              (fwdU hn R (coeffC n R r * altProd (genXC n R) (genYC n R) 0)) x.1) *
              altProd (genXC n R) (genYC n R) x.1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases h : 0 < x.1 ∧ x.1 + 1 < n
            · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), oddEntryU_of_lt hn _ h.2,
                hdiag, ite_eq_right_iff.mpr (fun heq ↦ by
                  have := congrArg Fin.val heq; dsimp at this; omega),
                map_zero, zero_mul]
            · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
        simp only [invU, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hOdd0, add_zero]
        simp_rw [hdiag]
        simp only [↓reduceIte]
        have hEven0 : (∑ x : Fin n, if 0 < x.1 then
            coeffC n R (if (⟨0, by omega⟩ : Fin n) = ⟨x.1, x.isLt⟩ then r else 0) *
              altProdY (genXC n R) (genYC n R) x.1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx hne
            · exfalso; have := congrArg Fin.val hne; dsimp at this; omega
            · simp
            · rfl
        rw [hEven0, add_zero, altProd_zero, mul_one]
      · have hfwd : ∀ i j : Fin n,
            (fwdU hn R (coeffC n R r * altProd (genXC n R) (genYC n R) k)).1 i j =
              if i.1 % 2 = 1 ∧ i.1 + k = j.1 then r else 0 := fun i j ↦ by
          rw [map_mul, fwdU_coeffC, map_altProd, fwdU_genXC, fwdU_genYC]
          exact diagU_mul_altProd r (Nat.pos_of_ne_zero hk0) i j
        have hOdd : (∑ l : Fin n, if 0 < l.1 ∧ l.1 + 1 < n then
            coeffC n R (oddEntryU hn
              (fwdU hn R (coeffC n R r * altProd (genXC n R) (genYC n R) k)) l.1) *
              altProd (genXC n R) (genYC n R) l.1 else 0) =
            coeffC n R r * altProd (genXC n R) (genYC n R) k := by
          rw [Finset.sum_eq_single ⟨k, by omega⟩]
          · have hkcond : 0 < (⟨k, by omega⟩ : Fin n).1 ∧
                (⟨k, by omega⟩ : Fin n).1 + 1 < n := by
              dsimp; exact ⟨Nat.pos_of_ne_zero hk0, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hkcond).elim),
              oddEntryU_of_lt hn _ hkcond.2, hfwd,
              ite_eq_left_iff.mpr (fun hn' ↦ (hn' ⟨rfl, by dsimp; omega⟩).elim)]
          · intro l _ hl
            by_cases hlh : 0 < l.1 ∧ l.1 + 1 < n
            · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hlh).elim), oddEntryU_of_lt hn _ hlh.2, hfwd,
                ite_eq_right_iff.mpr (fun hp ↦ by
                  exfalso; apply hl; ext; dsimp at hp ⊢; omega),
                map_zero, zero_mul]
            · rw [ite_eq_right_iff.mpr (fun h' ↦ (hlh h').elim)]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        simp only [invU, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hOdd]
        simp_rw [hfwd]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_add,
          show (∑ l : Fin n, if 0 < l.1 then
            coeffC n R (if (⟨0, by omega⟩ : Fin n).1 % 2 = 1 ∧ 0 + k = l.1 then r else 0) *
              altProdY (genXC n R) (genYC n R) l.1 else 0) = 0 from
            Finset.sum_eq_zero fun l _ ↦ by
              split_ifs with h0 hc <;> first | rfl | (exfalso; dsimp at hc; omega) | simp,
          zero_add]
    · rw [altProd_genXC_genYC_eq_zero_of_le hkn, mul_zero]; exact S.zero_mem
  have hcoeff_altY : ∀ (r : R) (k : ℕ), 1 ≤ k →
      coeffC n R r * altProdY (genXC n R) (genYC n R) k ∈ S := fun r k hk ↦ by
    rcases lt_or_ge k n with hkn | hkn
    · change invU hn R (fwdU hn R (coeffC n R r * altProdY (genXC n R) (genYC n R) k)) =
        coeffC n R r * altProdY (genXC n R) (genYC n R) k
      have hfwd : ∀ i j : Fin n,
          (fwdU hn R (coeffC n R r * altProdY (genXC n R) (genYC n R) k)).1 i j =
            if i.1 % 2 = 0 ∧ i.1 + k = j.1 then r else 0 := fun i j ↦ by
        rw [map_mul, fwdU_coeffC, map_altProdY, fwdU_genXC, fwdU_genYC]
        exact diagU_mul_altProdY r hk i j
      have hOdd0 : (∑ l : Fin n, if 0 < l.1 ∧ l.1 + 1 < n then
          coeffC n R (oddEntryU hn
            (fwdU hn R (coeffC n R r * altProdY (genXC n R) (genYC n R) k)) l.1) *
            altProd (genXC n R) (genYC n R) l.1 else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hlh : 0 < l.1 ∧ l.1 + 1 < n
          · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hlh).elim), oddEntryU_of_lt hn _ hlh.2, hfwd,
              ite_eq_right_iff.mpr (fun hp ↦ by exfalso; dsimp at hp; omega), map_zero, zero_mul]
          · rw [ite_eq_right_iff.mpr (fun h' ↦ (hlh h').elim)]
      simp only [invU, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hOdd0, add_zero]
      simp_rw [hfwd]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_add,
        Finset.sum_eq_single ⟨k, hkn⟩]
      · dsimp; simp [show 0 < k by omega]
      · intro l _ hl
        by_cases hl0 : 0 < l.1
        · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' hl0).elim),
            ite_eq_right_iff.mpr (fun hp ↦ by exfalso; apply hl; ext; dsimp at hp ⊢; omega),
            map_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr (fun h' ↦ (hl0 h').elim)]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    · rw [altProdY_genXC_genYC_eq_zero_of_le hn hkn, mul_zero]; exact S.zero_mem
  let Tset : AddSubmonoid (AltQuotRingC n R) :=
    AddSubmonoid.closure
      ({x | ∃ r k, x = coeffC n R r * altProd (genXC n R) (genYC n R) k} ∪
        {x | ∃ r k, 1 ≤ k ∧ x = coeffC n R r * altProdY (genXC n R) (genYC n R) k})
  suffices hmem : q ∈ Tset from
    (AddSubmonoid.closure_le (M := AltQuotRingC n R)).mpr (fun x hx ↦ by
      rcases hx with ⟨r, k, rfl⟩ | ⟨r, k, hk, rfl⟩
      · exact hcoeff_alt r k
      · exact hcoeff_altY r k hk) hmem
  induction q using altQuotRingC_induction with
  | hcoeff r => exact AddSubmonoid.subset_closure (Or.inl ⟨r, 0, by simp⟩)
  | hadd a b ha hb => exact Tset.add_mem ha hb
  | hmulX a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨r, k, rfl⟩ | ⟨r, k, hk, rfl⟩
      · rw [mul_assoc]
        rcases altProd_genXC_mul_genXC (n := n) (R := R) k with h0 | h1
        · rw [h0, mul_zero]; exact Tset.zero_mem
        · rw [h1]; exact AddSubmonoid.subset_closure (Or.inl ⟨r, k + 1, rfl⟩)
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [mul_assoc]
        rcases altProdY_genXC_mul_genXC (n := n) (R := R) k' with h0 | h1
        · rw [h0, mul_zero]; exact Tset.zero_mem
        · rw [h1]; exact AddSubmonoid.subset_closure (Or.inr ⟨r, k' + 2, by omega, rfl⟩)
    | zero => rw [zero_mul]; exact Tset.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy
  | hmulY a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨r, k, rfl⟩ | ⟨r, k, hk, rfl⟩
      · rw [mul_assoc]
        rcases altProd_genXC_mul_genYC (n := n) (R := R) k with ⟨rfl, h1⟩ | h0 | h1
        · rw [h1]; exact AddSubmonoid.subset_closure (Or.inr ⟨r, 1, le_rfl, rfl⟩)
        · rw [h0, mul_zero]; exact Tset.zero_mem
        · rw [h1]; exact AddSubmonoid.subset_closure (Or.inl ⟨r, k + 1, rfl⟩)
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [mul_assoc]
        rcases altProdY_genXC_mul_genYC (n := n) (R := R) k' with h0 | h1
        · rw [h0, mul_zero]; exact Tset.zero_mem
        · rw [h1]; exact AddSubmonoid.subset_closure (Or.inr ⟨r, k' + 2, by omega, rfl⟩)
    | zero => rw [zero_mul]; exact Tset.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact Tset.add_mem hx hy

/-- **Lemma 5.1(3)**: for $n \ge 2$ and any ring $R$,
$C_n(R) \simeq U_n(R)$. -/
noncomputable def altQuotRingCEquivPeriodicToeplitzU {n : ℕ} (hn : 2 ≤ n) (R : Type*) [Ring R] :
    AltQuotRingC n R ≃+* periodicToeplitzSubringU n R where
  toFun := fwdU hn R
  invFun := invU hn R
  left_inv := invU_fwdU hn
  right_inv := fwdU_invU hn
  map_mul' := (fwdU hn R).map_mul'
  map_add' := (fwdU hn R).map_add'

@[simp]
theorem altQuotRingCEquivPeriodicToeplitzU_coeffC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R]
    (r : R) :
    (altQuotRingCEquivPeriodicToeplitzU hn R (coeffC n R r) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal (fun _ ↦ r) := by
  change (fwdU hn R (coeffC n R r) : Matrix (Fin n) (Fin n) R) = _
  rw [fwdU_coeffC]; rfl

@[simp]
theorem altQuotRingCEquivPeriodicToeplitzU_genXC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    (altQuotRingCEquivPeriodicToeplitzU hn R (genXC n R) : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦ if i.1 % 2 = 1 ∧ i.1 + 1 = j.1 then 1 else 0 := by
  change (fwdU hn R (genXC n R) : Matrix (Fin n) (Fin n) R) = _
  rw [fwdU_genXC]; rfl

@[simp]
theorem altQuotRingCEquivPeriodicToeplitzU_genYC {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Ring R] :
    (altQuotRingCEquivPeriodicToeplitzU hn R (genYC n R) : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦ if i.1 % 2 = 0 ∧ i.1 + 1 = j.1 then 1 else 0 := by
  change (fwdU hn R (genYC n R) : Matrix (Fin n) (Fin n) R) = _
  rw [fwdU_genYC]; rfl

/-- Degenerate index witness for Lemma 5.1(3): $C_1(\mathbb{F}_2)$ is the zero ring (since the
length-$0$ alternating product is $1 = 0$), whereas $U_1(\mathbb{F}_2) \simeq \mathbb{F}_2$ is
nontrivial. -/
theorem not_nonempty_altQuotRingC_one_ringEquiv_periodicToeplitzU_one :
    ¬ Nonempty (AltQuotRingC 1 (ZMod 2) ≃+* periodicToeplitzSubringU 1 (ZMod 2)) := by
  rintro ⟨e⟩
  have h10 : (1 : AltQuotRingC 1 (ZMod 2)) = 0 := by
    simpa using (altProd_genXC_genYC_pred (n := 1) (R := ZMod 2))
  have he10 : (1 : periodicToeplitzSubringU 1 (ZMod 2)) = 0 := by
    simpa using congrArg e h10
  exact zero_ne_one (congrFun (congrFun (congrArg Subtype.val he10) 0) 0).symm

end Lemma51C

end Papers.arxiv_2402_15455

end
