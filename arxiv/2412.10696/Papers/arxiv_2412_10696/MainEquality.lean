module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruddarraju Amrutha, Pratyusha
   Chattopadhyay, "Equality of elementary symplectic group and symplectic group",
   arXiv:2412.10696, https://arxiv.org/abs/2412.10696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10696.ElementarySymplectic
public import PaperLib.LinearAlgebra.SymplecticGroup.EuclideanGeneration
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Equality of Symplectic and Elementary Symplectic Groups over Euclidean Domains

Formalization of Section 4 (Lemmas 4.1–4.3 and Theorem 4.4) of Amrutha–Chattopadhyay
(`arXiv:2412.10696`), together with standing-hypothesis non-vacuity over `Polynomial ℚ`:

1. `lemma_kopeiko_equality` (Lemma 4.1): `SpStd n R = ESpStd n R` over any Euclidean domain `R`.
2. `lemma_um_e1` (Lemma 4.2): every unimodular vector in `Um n R` (`2 ≤ n`) reduces to `e₁`
   under `E n R`.
3. `lemma_phi_psi` (Lemma 4.3): over any Euclidean domain `R`, every `2n × 2n` alternating matrix
   `φ` (`1 ≤ n`) with `Pf(φ) = 1` is congruent to `ψ_n` via `1 ⊥ ε` for some `ε ∈ E (2n - 1) R`.
4. `thm_equality` and `thm_equality_of_transpose_eq_neg` (Theorem 4.4): for `n ≥ 2` and a
   Euclidean domain `R` with `R = 2R`, `Sp_φ(R) = ESp_φ(R)` for every alternating (or
   skew-symmetric) `2n × 2n` matrix `φ` of Pfaffian `1`.
5. `main_equality_standing_hypotheses_nonvacuous`: nontrivial witness over `Polynomial ℚ` with
   `φ ≠ psiMatrix 2 (Polynomial ℚ)`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_10696

open Matrix Matrix.GeneralLinearGroup

/-! ## 1. Private block-diagonal and transvection helpers -/

section Helpers

private theorem fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun h ↦ hab (congrArg Fin.val h)

private theorem sum_fin_two_mul_succ {k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * (k + 1)) → M) :
    ∑ p : Fin (2 * (k + 1)), f p =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ p : Fin (2 * k), f ⟨p.val + 2, by omega⟩ := by
  have h1 : ∑ p : Fin (2 * (k + 1)), f p =
      f ⟨0, by omega⟩ + ∑ p : Fin (2 * k + 1), f ⟨p.val + 1, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr (by omega) : Fin (2 * k + 1 + 1) ≃ Fin (2 * (k + 1))) f,
      Fin.sum_univ_succ]
    congr 1
  have h2 : ∑ p : Fin (2 * k + 1), f ⟨p.val + 1, by omega⟩ =
      f ⟨1, by omega⟩ + ∑ p : Fin (2 * k), f ⟨p.val + 2, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    congr 1
  rw [h1, h2, add_assoc]

private theorem fin_two_mul_succ_cases {k : ℕ} (P : Fin (2 * (k + 1)) → Prop)
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩)
    (h2 : ∀ i : Fin (2 * k), P ⟨i.val + 2, by omega⟩) (p : Fin (2 * (k + 1))) : P p := by
  by_cases hp0 : p.val = 0
  · convert h0 using 1; exact Fin.ext hp0
  · by_cases hp1 : p.val = 1
    · convert h1 using 1; exact Fin.ext hp1
    · convert h2 ⟨p.val - 2, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)

private def blockDiag2 {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < 2 then
      if hj : (j : ℕ) < 2 then M₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : (j : ℕ) < 2 then 0
      else M₂ ⟨(i : ℕ) - 2, by omega⟩ ⟨(j : ℕ) - 2, by omega⟩

private theorem blockDiag2_lt_lt {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * (m + 1))} (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 2) :
    blockDiag2 M₁ M₂ i j = M₁ ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [blockDiag2, Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hi),
    dite_eq_left_of_eq_true (eq_true hj)]

private theorem blockDiag2_lt_ge {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * (m + 1))} (hi : (i : ℕ) < 2) (hj : ¬ (j : ℕ) < 2) :
    blockDiag2 M₁ M₂ i j = 0 := by
  rw [blockDiag2, Matrix.of_apply, dite_eq_left_of_eq_true (eq_true hi),
    dite_eq_right_of_eq_false (eq_false hj)]

private theorem blockDiag2_ge_lt {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * (m + 1))} (hi : ¬ (i : ℕ) < 2) (hj : (j : ℕ) < 2) :
    blockDiag2 M₁ M₂ i j = 0 := by
  rw [blockDiag2, Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hi),
    dite_eq_left_of_eq_true (eq_true hj)]

private theorem blockDiag2_ge_ge {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    {i j : Fin (2 * (m + 1))} (hi : ¬ (i : ℕ) < 2) (hj : ¬ (j : ℕ) < 2) :
    blockDiag2 M₁ M₂ i j = M₂ ⟨(i : ℕ) - 2, by omega⟩ ⟨(j : ℕ) - 2, by omega⟩ := by
  rw [blockDiag2, Matrix.of_apply, dite_eq_right_of_eq_false (eq_false hi),
    dite_eq_right_of_eq_false (eq_false hj)]

private theorem blockDiag2_zero_zero {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blockDiag2 M₁ M₂ ⟨0, by omega⟩ ⟨0, by omega⟩ = M₁ 0 0 :=
  (blockDiag2_lt_lt M₁ M₂ (by change 0 < 2; omega) (by change 0 < 2; omega)).trans
    (congrArg₂ M₁ (Fin.ext rfl) (Fin.ext rfl))

private theorem blockDiag2_zero_one {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blockDiag2 M₁ M₂ ⟨0, by omega⟩ ⟨1, by omega⟩ = M₁ 0 1 :=
  (blockDiag2_lt_lt M₁ M₂ (by change 0 < 2; omega) (by change 1 < 2; omega)).trans
    (congrArg₂ M₁ (Fin.ext rfl) (Fin.ext rfl))

private theorem blockDiag2_one_zero {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blockDiag2 M₁ M₂ ⟨1, by omega⟩ ⟨0, by omega⟩ = M₁ 1 0 :=
  (blockDiag2_lt_lt M₁ M₂ (by change 1 < 2; omega) (by change 0 < 2; omega)).trans
    (congrArg₂ M₁ (Fin.ext rfl) (Fin.ext rfl))

private theorem blockDiag2_one_one {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blockDiag2 M₁ M₂ ⟨1, by omega⟩ ⟨1, by omega⟩ = M₁ 1 1 :=
  (blockDiag2_lt_lt M₁ M₂ (by change 1 < 2; omega) (by change 1 < 2; omega)).trans
    (congrArg₂ M₁ (Fin.ext rfl) (Fin.ext rfl))

private theorem blockDiag2_zero_succ {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (j : Fin (2 * m)) :
    blockDiag2 M₁ M₂ ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩ = 0 :=
  blockDiag2_lt_ge M₁ M₂ (by change 0 < 2; omega) (by change ¬(j.val + 2 < 2); omega)

private theorem blockDiag2_one_succ {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (j : Fin (2 * m)) :
    blockDiag2 M₁ M₂ ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩ = 0 :=
  blockDiag2_lt_ge M₁ M₂ (by change 1 < 2; omega) (by change ¬(j.val + 2 < 2); omega)

private theorem blockDiag2_succ_zero {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i : Fin (2 * m)) :
    blockDiag2 M₁ M₂ ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩ = 0 :=
  blockDiag2_ge_lt M₁ M₂ (by change ¬(i.val + 2 < 2); omega) (by change 0 < 2; omega)

private theorem blockDiag2_succ_one {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i : Fin (2 * m)) :
    blockDiag2 M₁ M₂ ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩ = 0 :=
  blockDiag2_ge_lt M₁ M₂ (by change ¬(i.val + 2 < 2); omega) (by change 1 < 2; omega)

private theorem blockDiag2_succ_succ {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin (2 * m)) :
    blockDiag2 M₁ M₂ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ = M₂ i j :=
  (blockDiag2_ge_ge M₁ M₂ (by change ¬(i.val + 2 < 2); omega)
    (by change ¬(j.val + 2 < 2); omega)).trans
    (congrArg₂ M₂ (Fin.ext (by change i.val + 2 - 2 = i.val; omega))
      (Fin.ext (by change j.val + 2 - 2 = j.val; omega)))

private theorem blockDiag2_transpose {m : ℕ} {R : Type*} [Zero R]
    (M₁ : Matrix (Fin 2) (Fin 2) R) (M₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (blockDiag2 M₁ M₂)ᵀ = blockDiag2 M₁ᵀ M₂ᵀ := by
  ext p q
  rw [Matrix.transpose_apply]
  induction p using fin_two_mul_succ_cases <;> induction q using fin_two_mul_succ_cases <;>
    simp only [blockDiag2_zero_zero, blockDiag2_zero_one, blockDiag2_one_zero, blockDiag2_one_one,
      blockDiag2_zero_succ, blockDiag2_one_succ, blockDiag2_succ_zero, blockDiag2_succ_one,
      blockDiag2_succ_succ, Matrix.transpose_apply]

private theorem blockDiag2_mul {m : ℕ} {R : Type*} [CommRing R]
    (A₁ B₁ : Matrix (Fin 2) (Fin 2) R)
    (A₂ B₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    blockDiag2 A₁ A₂ * blockDiag2 B₁ B₂ = blockDiag2 (A₁ * B₁) (A₂ * B₂) := by
  ext p q
  rw [Matrix.mul_apply, sum_fin_two_mul_succ]
  induction p using fin_two_mul_succ_cases <;> induction q using fin_two_mul_succ_cases <;>
    simp only [blockDiag2_zero_zero, blockDiag2_zero_one, blockDiag2_one_zero, blockDiag2_one_one,
      blockDiag2_zero_succ, blockDiag2_one_succ, blockDiag2_succ_zero, blockDiag2_succ_one,
      blockDiag2_succ_succ, Matrix.mul_apply, Fin.sum_univ_two, zero_mul, mul_zero, add_zero,
      zero_add, Finset.sum_const_zero]

private theorem psiMatrix_succ_eq_blockDiag2 (m : ℕ) (R : Type*) [CommRing R] :
    psiMatrix (m + 1) R = blockDiag2 (psiMatrix 1 R) (psiMatrix m R) := by
  ext i j
  rw [psiMatrix_apply, symplecticBlockDiag_apply]
  induction i using fin_two_mul_succ_cases <;> induction j using fin_two_mul_succ_cases
  · rw [blockDiag2_zero_zero, psiMatrix_apply, symplecticBlockDiag_apply]
    simp only [Fin.val_zero]
  · rw [blockDiag2_zero_one, psiMatrix_apply, symplecticBlockDiag_apply]
    simp only [Fin.val_zero, Fin.val_one]
  · rw [blockDiag2_zero_succ]
    rw [ite_eq_right_iff.mpr (by intro h; dsimp only at h; omega)]
  · rw [blockDiag2_one_zero, psiMatrix_apply, symplecticBlockDiag_apply]
    simp only [Fin.val_zero, Fin.val_one]
  · rw [blockDiag2_one_one, psiMatrix_apply, symplecticBlockDiag_apply]
    simp only [Fin.val_one]
  · rw [blockDiag2_one_succ]
    rw [ite_eq_right_iff.mpr (by intro h; dsimp only at h; omega)]
  · rw [blockDiag2_succ_zero]
    rw [ite_eq_right_iff.mpr (by intro h; dsimp only at h; omega)]
  · rw [blockDiag2_succ_one]
    rw [ite_eq_right_iff.mpr (by intro h; dsimp only at h; omega)]
  · rename_i a b
    rw [blockDiag2_succ_succ, psiMatrix_apply, symplecticBlockDiag_apply]
    dsimp only
    rw [show ((a : ℕ) + 2) / 2 = (a : ℕ) / 2 + 1 by omega,
      show ((b : ℕ) + 2) / 2 = (b : ℕ) / 2 + 1 by omega,
      show ((a : ℕ) + 2) % 2 = (a : ℕ) % 2 by omega,
      show ((b : ℕ) + 2) % 2 = (b : ℕ) % 2 by omega]
    simp only [Nat.add_right_cancel_iff]

private def transvectionColProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (k : ℕ) → k ≤ n → GL (Fin (n + 1)) R
  | 0, _ => 1
  | k + 1, hk =>
    transvectionColProd x k (Nat.le_of_succ_le hk) *
      TauCeti.transvectionUnit
        (show (⟨k + 1, by omega⟩ : Fin (n + 1)) ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff])
        (x ⟨k, hk⟩)

private theorem transvectionColProd_mem_E {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k ≤ n), transvectionColProd x k hk ∈ E (n + 1) R
  | 0, _ => Subgroup.one_mem _
  | k + 1, hk => by
    refine mul_mem (transvectionColProd_mem_E x k (Nat.le_of_succ_le hk)) ?_
    rw [mem_E_iff]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup _ _

private theorem coe_transvectionColProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ((transvectionColProd x k hk : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
        1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          Matrix.single (⟨i.val + 1, by omega⟩ : Fin (n + 1)) (⟨0, by omega⟩ : Fin (n + 1))
            (x i)
  | 0, _ => by simp [transvectionColProd]
  | k + 1, hk => by
    rw [transvectionColProd, Units.val_mul, coe_transvectionColProd x k (Nat.le_of_succ_le hk),
      TauCeti.coe_transvectionUnit_eq_one_add_single]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Finset.sum_mul]
    have hcross : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
        Matrix.single (⟨i.val + 1, by omega⟩ : Fin (n + 1)) (⟨0, by omega⟩ : Fin (n + 1)) (x i) *
          Matrix.single (⟨k + 1, by omega⟩ : Fin (n + 1)) (⟨0, by omega⟩ : Fin (n + 1))
            (x ⟨k, hk⟩)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact Matrix.single_mul_single_of_ne _ _ _ _ (fin_mk_ne (by omega)) _
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotin : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
      simp
    rw [hcross, add_zero, hfilt, Finset.sum_insert hnotin]
    dsimp only
    abel

private theorem coe_transvectionColProd_self {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ((transvectionColProd x n le_rfl : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      1 + ∑ i : Fin n,
        Matrix.single (⟨i.val + 1, by omega⟩ : Fin (n + 1)) (⟨0, by omega⟩ : Fin (n + 1))
          (x i) := by
  rw [coe_transvectionColProd]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

private theorem single_apply_eq_zero_of_row_ne {m n α : Type*} [DecidableEq m] [DecidableEq n]
    [Zero α] {a r : m} {b s : n} (v : α) (ha : a ≠ r) : Matrix.single a b v r s = 0 := by
  rw [Matrix.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha

private theorem single_apply_eq_zero_of_col_ne {m n α : Type*} [DecidableEq m] [DecidableEq n]
    [Zero α] {a r : m} {b s : n} (v : α) (hb : b ≠ s) : Matrix.single a b v r s = 0 := by
  rw [Matrix.single_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hb

private def shearOneMat {m : ℕ} {R : Type*} [CommRing R] (x : Fin (2 * (m + 1)) → R) :
    Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R :=
  (1 : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) +
    ∑ i : Fin (2 * (m + 1)),
      Matrix.single (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 2)))
        (⟨1, by omega⟩ : Fin (2 * (m + 2))) (x i)

private theorem onePerp_one_add_sum_single {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin (2 * (m + 1)) → R) :
    onePerp (by omega : 1 ≤ m + 2)
        ((1 : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R) +
          ∑ i : Fin (2 * (m + 1)),
            Matrix.single (⟨i.val + 1, by omega⟩ : Fin (2 * (m + 2) - 1))
              (⟨0, by omega⟩ : Fin (2 * (m + 2) - 1)) (x i)) =
      shearOneMat x := by
  let hn : 1 ≤ m + 2 := by omega
  let M : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R :=
    1 + ∑ i : Fin (2 * (m + 1)),
      Matrix.single (⟨i.val + 1, by omega⟩ : Fin (2 * (m + 2) - 1))
        (⟨0, by omega⟩ : Fin (2 * (m + 2) - 1)) (x i)
  change onePerp hn M = shearOneMat x
  ext p q
  induction p using fin_two_mul_succ_cases <;> induction q using fin_two_mul_succ_cases
  · rw [onePerp_zero_zero hn M, shearOneMat, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.sum_apply, Finset.sum_eq_zero, add_zero]
    intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
  · rw [onePerp_zero_succ hn M ⟨0, by omega⟩, shearOneMat, Matrix.add_apply,
      Matrix.one_apply_ne (fin_mk_ne (by omega)), zero_add, Matrix.sum_apply, Finset.sum_eq_zero]
    intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
  · rename_i j
    rw [onePerp_zero_succ hn M ⟨j.val + 1, by omega⟩, shearOneMat, Matrix.add_apply,
      Matrix.one_apply_ne (fin_mk_ne (by omega)), zero_add, Matrix.sum_apply, Finset.sum_eq_zero]
    intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
  · rw [onePerp_succ_zero hn M ⟨0, by omega⟩, shearOneMat, Matrix.add_apply,
      Matrix.one_apply_ne (fin_mk_ne (by omega)), zero_add, Matrix.sum_apply, Finset.sum_eq_zero]
    intro k _; exact single_apply_eq_zero_of_col_ne _ (fin_mk_ne (by omega))
  · rw [onePerp_succ_succ hn M ⟨0, by omega⟩ ⟨0, by omega⟩]
    simp only [M, shearOneMat, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
    · intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
  · rename_i j
    rw [onePerp_succ_succ hn M ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩]
    simp only [M, shearOneMat, Matrix.add_apply, Matrix.sum_apply]
    rw [Matrix.one_apply_ne (fin_mk_ne (by omega)), Matrix.one_apply_ne (fin_mk_ne (by omega)),
      Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
    · intro k _; exact single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))
  · rename_i i
    rw [onePerp_succ_zero hn M ⟨i.val + 1, by omega⟩, shearOneMat, Matrix.add_apply,
      Matrix.one_apply_ne (fin_mk_ne (by omega)), zero_add, Matrix.sum_apply, Finset.sum_eq_zero]
    intro k _; exact single_apply_eq_zero_of_col_ne _ (fin_mk_ne (by omega))
  · rename_i i
    rw [onePerp_succ_succ hn M ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩]
    simp only [M, shearOneMat, Matrix.add_apply, Matrix.sum_apply]
    rw [Matrix.one_apply_ne (fin_mk_ne (by omega)), Matrix.one_apply_ne (fin_mk_ne (by omega)),
      zero_add, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      rw [Matrix.single_apply_same, Matrix.single_apply_same]
    · have hkval : k.val ≠ i.val := fun h ↦ hk (Fin.ext h)
      rw [single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega)),
        single_apply_eq_zero_of_row_ne _ (fin_mk_ne (by omega))]
  · rename_i i j
    rw [onePerp_succ_succ hn M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩]
    simp only [M, shearOneMat, Matrix.add_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, add_zero]
    · by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have hijval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        rw [Matrix.one_apply_ne (fin_mk_ne (by omega)),
          Matrix.one_apply_ne (fin_mk_ne (by omega))]
    · intro k _; exact single_apply_eq_zero_of_col_ne _ (fin_mk_ne (by omega))
    · intro k _; exact single_apply_eq_zero_of_col_ne _ (fin_mk_ne (by omega))

private theorem mul_shearOneMat_apply {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (r q : Fin (2 * (m + 2))) :
    (M * shearOneMat x) r q =
      M r q +
        if q = ⟨1, by omega⟩ then
          ∑ i : Fin (2 * (m + 1)), M r ⟨i.val + 2, by omega⟩ * x i
        else 0 := by
  rw [shearOneMat, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_sum,
    Matrix.sum_apply]
  congr 1
  by_cases hq : q = ⟨1, by omega⟩
  · subst hq
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 2)))]
    · rw [Matrix.single_apply_same]
    · intro k _ hk; rw [single_apply_eq_zero_of_row_ne _ hk.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [single_apply_eq_zero_of_col_ne _ (fun h ↦ hq h.symm), mul_zero]

private theorem mul_shearOneMat_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (r : Fin (2 * (m + 2))) :
    (M * shearOneMat x) r ⟨0, by omega⟩ = M r ⟨0, by omega⟩ := by
  rw [mul_shearOneMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_mk_ne (by omega))),
    add_zero]

private theorem mul_shearOneMat_one {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (r : Fin (2 * (m + 2))) :
    (M * shearOneMat x) r ⟨1, by omega⟩ =
      M r ⟨1, by omega⟩ + ∑ i : Fin (2 * (m + 1)), M r ⟨i.val + 2, by omega⟩ * x i := by
  rw [mul_shearOneMat_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private theorem mul_shearOneMat_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (r : Fin (2 * (m + 2))) (j : Fin (2 * (m + 1))) :
    (M * shearOneMat x) r ⟨j.val + 2, by omega⟩ = M r ⟨j.val + 2, by omega⟩ := by
  rw [mul_shearOneMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_mk_ne (by omega))),
    add_zero]

private theorem transpose_shearOneMat_mul_apply {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (p s : Fin (2 * (m + 2))) :
    ((shearOneMat x)ᵀ * M) p s =
      M p s +
        if p = ⟨1, by omega⟩ then
          ∑ i : Fin (2 * (m + 1)), x i * M ⟨i.val + 2, by omega⟩ s
        else 0 := by
  have htr : ((shearOneMat x)ᵀ * M) p s = (Mᵀ * shearOneMat x) s p := by
    rw [← Matrix.transpose_apply (Mᵀ * shearOneMat x) p s, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [htr, mul_shearOneMat_apply Mᵀ x s p]
  simp only [Matrix.transpose_apply]
  congr 1
  split_ifs
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rfl

private theorem transpose_shearOneMat_mul_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (s : Fin (2 * (m + 2))) :
    ((shearOneMat x)ᵀ * M) ⟨0, by omega⟩ s = M ⟨0, by omega⟩ s := by
  rw [transpose_shearOneMat_mul_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_mk_ne (by omega))), add_zero]

private theorem transpose_shearOneMat_mul_one {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (s : Fin (2 * (m + 2))) :
    ((shearOneMat x)ᵀ * M) ⟨1, by omega⟩ s =
      M ⟨1, by omega⟩ s + ∑ i : Fin (2 * (m + 1)), x i * M ⟨i.val + 2, by omega⟩ s := by
  rw [transpose_shearOneMat_mul_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private theorem transpose_shearOneMat_mul_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (x : Fin (2 * (m + 1)) → R)
    (i : Fin (2 * (m + 1))) (s : Fin (2 * (m + 2))) :
    ((shearOneMat x)ᵀ * M) ⟨i.val + 2, by omega⟩ s = M ⟨i.val + 2, by omega⟩ s := by
  rw [transpose_shearOneMat_mul_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (fin_mk_ne (by omega))), add_zero]

private theorem shearOne_congr_eq_blockDiag2 {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R) (hM : M.IsAlternating)
    (h01 : M ⟨0, by omega⟩ ⟨1, by omega⟩ = 1)
    (h0s : ∀ j : Fin (2 * (m + 1)), M ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩ = 0)
    (x : Fin (2 * (m + 1)) → R)
    (hx1 : M.submatrix (fun i : Fin (2 * (m + 1)) ↦ (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 2))))
      (fun j : Fin (2 * (m + 1)) ↦ (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 2)))) *ᵥ x =
      fun i ↦ M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩)
    (hx2 : vecMul x (M.submatrix
      (fun i : Fin (2 * (m + 1)) ↦ (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 2))))
      (fun j : Fin (2 * (m + 1)) ↦ (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 2))))) =
      -(fun i ↦ M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩))
    (hx3 : x ⬝ᵥ (fun i ↦ M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩) = 0) :
    (shearOneMat x)ᵀ * M * shearOneMat x =
      blockDiag2 (psiMatrix 1 R)
        (M.submatrix (fun i : Fin (2 * (m + 1)) ↦ (⟨i.val + 2, by omega⟩ : Fin (2 * (m + 2))))
          (fun j : Fin (2 * (m + 1)) ↦ (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 2))))) := by
  rw [Matrix.mul_assoc]
  ext p q
  induction p using fin_two_mul_succ_cases <;> induction q using fin_two_mul_succ_cases
  · rw [transpose_shearOneMat_mul_zero, mul_shearOneMat_zero, hM.diag_eq_zero, blockDiag2_zero_zero,
      psiMatrix_apply, symplecticBlockDiag_apply]
    simp
  · rw [transpose_shearOneMat_mul_zero, mul_shearOneMat_one, h01]
    have hsum0 : (∑ i : Fin (2 * (m + 1)), M ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ * x i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [h0s i, zero_mul]
    rw [hsum0, add_zero, blockDiag2_zero_one, psiMatrix_apply, symplecticBlockDiag_apply]
    simp
  · rename_i j
    rw [transpose_shearOneMat_mul_zero, mul_shearOneMat_succ, h0s j, blockDiag2_zero_succ]
  · rw [transpose_shearOneMat_mul_one]
    simp_rw [mul_shearOneMat_zero]
    rw [hM.apply_symm ⟨0, by omega⟩ ⟨1, by omega⟩, h01]
    have hsum0 : (∑ i : Fin (2 * (m + 1)), x i * M ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hM.apply_symm ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩, h0s i, neg_zero, mul_zero]
    rw [hsum0, add_zero, blockDiag2_one_zero, psiMatrix_apply, symplecticBlockDiag_apply]
    simp
  · rw [transpose_shearOneMat_mul_one]
    simp_rw [mul_shearOneMat_one]
    rw [hM.diag_eq_zero, zero_add]
    have hinner : ∀ i : Fin (2 * (m + 1)),
        M ⟨i.val + 2, by have := i.isLt; omega⟩ ⟨1, by omega⟩ +
          ∑ j : Fin (2 * (m + 1)),
            M ⟨i.val + 2, by have := i.isLt; omega⟩
              ⟨j.val + 2, by have := j.isLt; omega⟩ * x j = 0 := by
      intro i
      have h1 : (∑ j : Fin (2 * (m + 1)), M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ * x j) =
          M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ := congrFun hx1 i
      rw [h1, hM.apply_symm ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩, neg_add_cancel]
    simp_rw [hinner, mul_zero, Finset.sum_const_zero, add_zero]
    have hxd : (∑ i : Fin (2 * (m + 1)), M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ * x i) = 0 := by
      simpa [dotProduct, mul_comm] using hx3
    rw [hxd, blockDiag2_one_one, psiMatrix_apply, symplecticBlockDiag_apply]
    simp
  · rename_i j
    rw [transpose_shearOneMat_mul_one]
    simp_rw [mul_shearOneMat_succ]
    rw [show (∑ i : Fin (2 * (m + 1)), x i * M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) =
        -M ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩ from congrFun hx2 j, add_neg_cancel,
      blockDiag2_one_succ]
  · rename_i i
    rw [transpose_shearOneMat_mul_succ, mul_shearOneMat_zero,
      hM.apply_symm ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩, h0s i, neg_zero, blockDiag2_succ_zero]
  · rename_i i
    rw [transpose_shearOneMat_mul_succ, mul_shearOneMat_one,
      hM.apply_symm ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩,
      show (∑ j : Fin (2 * (m + 1)), M ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ * x j) =
        M ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ from congrFun hx1 i,
      neg_add_cancel, blockDiag2_succ_one]
  · rename_i i j
    rw [transpose_shearOneMat_mul_succ, mul_shearOneMat_succ, blockDiag2_succ_succ]
    rfl

private theorem onePerp_tau_eq_blockDiag2 {m : ℕ} {R : Type*} [CommRing R]
    (γ : GL (Fin (2 * (m + 1) - 1)) R) :
    onePerp (by omega : 1 ≤ m + 2)
        ((Equiv.reindexGL (finCongr (by omega) : Fin (2 * (m + 1) + 1) ≃ Fin (2 * (m + 2) - 1)) R
          (blockOneLeftGL (2 * (m + 1)) (onePerpGL (by omega : 1 ≤ m + 1) γ)) :
          Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R)) =
      blockDiag2 (1 : Matrix (Fin 2) (Fin 2) R)
        (onePerp (by omega : 1 ≤ m + 1)
          (γ : Matrix (Fin (2 * (m + 1) - 1)) (Fin (2 * (m + 1) - 1)) R)) := by
  let hn : 1 ≤ m + 2 := by omega
  let hn1 : 1 ≤ m + 1 := by omega
  let e₂ : Fin (2 * (m + 1) + 1) ≃ Fin (2 * (m + 2) - 1) := finCongr (by omega)
  let g₁ : GL (Fin (2 * (m + 1))) R := onePerpGL hn1 γ
  let τ : GL (Fin (2 * (m + 2) - 1)) R := Equiv.reindexGL e₂ R (blockOneLeftGL (2 * (m + 1)) g₁)
  change onePerp hn (τ : Matrix _ _ R) =
    blockDiag2 1 (onePerp hn1 (γ : Matrix (Fin (2 * (m + 1) - 1)) (Fin (2 * (m + 1) - 1)) R))
  have he0 : e₂.symm ⟨0, by omega⟩ = 0 := Fin.ext (by simp [e₂]; rfl)
  have hei (i : Fin (2 * (m + 1))) : e₂.symm ⟨i.val + 1, by omega⟩ = i.succ :=
    Fin.ext (by simp [e₂]; rfl)
  ext p q
  induction p using fin_two_mul_succ_cases <;> induction q using fin_two_mul_succ_cases
  · rw [onePerp_zero_zero hn, blockDiag2_zero_zero, Matrix.one_apply_eq]
  · rw [onePerp_zero_succ hn _ ⟨0, by omega⟩, blockDiag2_zero_one, Matrix.one_apply_ne (by decide)]
  · rename_i j
    rw [onePerp_zero_succ hn _ ⟨j.val + 1, by omega⟩, blockDiag2_zero_succ]
  · rw [onePerp_succ_zero hn _ ⟨0, by omega⟩, blockDiag2_one_zero, Matrix.one_apply_ne (by decide)]
  · rw [onePerp_succ_succ hn _ ⟨0, by omega⟩ ⟨0, by omega⟩, blockDiag2_one_one,
      Matrix.one_apply_eq]
    simp only [τ, Equiv.coe_reindexGL, Matrix.submatrix_apply, he0, coe_blockOneLeftGL,
      Matrix.blockOneLeft_zero_zero]
  · rename_i j
    rw [onePerp_succ_succ hn _ ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩, blockDiag2_one_succ]
    simp only [τ, Equiv.coe_reindexGL, Matrix.submatrix_apply, he0, hei j, coe_blockOneLeftGL,
      Matrix.blockOneLeft_zero_succ]
  · rename_i i
    rw [onePerp_succ_zero hn _ ⟨i.val + 1, by omega⟩, blockDiag2_succ_zero]
  · rename_i i
    rw [onePerp_succ_succ hn _ ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩, blockDiag2_succ_one]
    simp only [τ, Equiv.coe_reindexGL, Matrix.submatrix_apply, hei i, he0, coe_blockOneLeftGL,
      Matrix.blockOneLeft_succ_zero]
  · rename_i i j
    rw [onePerp_succ_succ hn _ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩, blockDiag2_succ_succ]
    simp only [τ, Equiv.coe_reindexGL, Matrix.submatrix_apply, hei i, hei j, coe_blockOneLeftGL,
      Matrix.blockOneLeft_succ_succ, g₁, coe_onePerpGL]

end Helpers

/-! ## 2. Main Section 4 results (Lemmas 4.1–4.3 and Theorem 4.4) -/

section MainEquality

/-- Kopeiko's equality over Euclidean domains: `SpStd n R = ESpStd n R`. -/
theorem lemma_kopeiko_equality (n : ℕ) (R : Type*) [EuclideanDomain R] :
    SpStd n R = ESpStd n R := by
  rw [SpStd_def, ESpStd_def]
  exact stdSymplecticSubgroup_eq_symplecticElemSubgroup_of_euclideanDomain n R

/-- Over a Euclidean domain `R`, for `2 ≤ n`, every unimodular vector `a ∈ Um n R` can be
reduced to the first standard basis vector `Pi.single ⟨0, _⟩ 1` by some `β ∈ E n R`. -/
theorem lemma_um_e1 {n : ℕ} {R : Type*} [EuclideanDomain R] (hn : 2 ≤ n) {a : Fin n → R}
    (ha : a ∈ Um n R) :
    ∃ β ∈ E n R,
      vecMul a (β : Matrix (Fin n) (Fin n) R) = Pi.single ⟨0, by omega⟩ 1 := by
  rw [Um_def, Set.mem_ofPred_eq] at ha
  simpa [E_def] using Matrix.exists_elementary_vecMul_eq_single_of_euclideanDomain hn ha

private theorem phi_submatrix_pfaffian_eq_one {m : ℕ} {R : Type*} [CommRing R]
    {φ₁ : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R} (hφ₁ : φ₁.IsAlternating)
    (hpf₁ : hφ₁.pfaffian = 1)
    (hφ₁_col : phiCol (by omega : 1 ≤ m + 2) φ₁ = -Pi.single ⟨0, by omega⟩ 1) :
    φ₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 ∧
      (∀ j : Fin (2 * (m + 1)),
        φ₁ ⟨0, by omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩ = 0) ∧
      (hφ₁.submatrix (fun i : Fin (2 * (m + 1)) ↦
        (⟨i.val + 2, by have := i.isLt; omega⟩ : Fin (2 * (m + 2))))).pfaffian = 1 := by
  let hn : 1 ≤ m + 2 := by omega
  let φStar : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
    φ₁.submatrix (fun i : Fin (2 * (m + 1)) ↦ ⟨i.val + 2, by have := i.isLt; omega⟩)
      (fun j : Fin (2 * (m + 1)) ↦ ⟨j.val + 2, by have := j.isLt; omega⟩)
  have hφStar : φStar.IsAlternating := hφ₁.submatrix _
  have hφ₁_row0 (k : Fin (2 * (m + 2) - 1)) :
      φ₁ ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩ =
        Pi.single (M := fun _ ↦ R) (⟨0, by omega⟩ : Fin (2 * (m + 2) - 1)) 1 k := by
    have hk := congrFun hφ₁_col k
    rw [phiCol_apply, hφ₁.apply_symm ⟨0, by omega⟩ ⟨k.val + 1, by omega⟩, Pi.neg_apply] at hk
    exact neg_inj.mp hk
  have h01_eq : φ₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    have hk0 := hφ₁_row0 ⟨0, by omega⟩
    rw [Pi.single_eq_same] at hk0
    exact hk0
  have h0s_eq : ∀ j : Fin (2 * (m + 1)),
      φ₁ ⟨0, by omega⟩ ⟨j.val + 2, by have := j.isLt; omega⟩ = 0 := by
    intro j
    have hk := hφ₁_row0 ⟨j.val + 1, by omega⟩
    rw [Pi.single_eq_of_ne (fin_mk_ne (by omega))] at hk
    exact hk
  have hpfStar : hφStar.pfaffian = 1 := by
    have hsucc := hφ₁.pfaffian_succ
    rw [hpf₁, Finset.sum_eq_single (0 : Fin (2 * (m + 1) + 1))] at hsucc
    · simp only [Fin.val_zero, pow_zero, one_mul] at hsucc
      have h01 : φ₁ 0 (Fin.cast (by omega) (0 : Fin (2 * (m + 1) + 1)).succ) = 1 :=
        (congrArg₂ φ₁ (Fin.ext (by simp))
          (Fin.ext (by rw [Fin.val_cast, Fin.val_succ, Fin.val_zero]))).trans h01_eq
      have hsub : (hφ₁.submatrix (fun j : Fin (2 * (m + 1)) ↦
          Fin.cast (by omega) ((0 : Fin (2 * (m + 1) + 1)).succAbove j).succ)).pfaffian =
          hφStar.pfaffian := by
        refine IsAlternating.pfaffian_eq_of_eq _ hφStar rfl fun a b ↦ ?_
        simp only [φStar, Matrix.submatrix_apply, Fin.succAbove_zero]
        exact congrArg₂ φ₁ (Fin.ext (by simp)) (Fin.ext (by simp))
      rw [h01, one_mul, hsub] at hsucc
      exact hsucc.symm
    · intro k _ hk0
      have hkval : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have h0k : φ₁ 0 (Fin.cast (by omega) k.succ) = 0 := by
        have hk' := hφ₁_row0 ⟨k.val, by omega⟩
        rw [Pi.single_eq_of_ne (fin_mk_ne hkval)] at hk'
        exact (congrArg₂ φ₁ (Fin.ext (by simp)) (Fin.ext (by simp))).trans hk'
      rw [h0k, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨h01_eq, h0s_eq, hpfStar⟩

private theorem exists_E_congr_blockDiag2 {m : ℕ} {R : Type*} [EuclideanDomain R]
    {φ : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R} (hφ : φ.IsAlternating)
    (hpf : hφ.pfaffian = 1) :
    ∃ (δ : GL (Fin (2 * (m + 2) - 1)) R)
      (φStar : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)
      (hφStar : φStar.IsAlternating),
      δ ∈ E (2 * (m + 2) - 1) R ∧ hφStar.pfaffian = 1 ∧
        (onePerp (by omega : 1 ≤ m + 2) (δ : Matrix _ _ R))ᵀ * φ *
          onePerp (by omega : 1 ≤ m + 2) (δ : Matrix _ _ R) =
          blockDiag2 (psiMatrix 1 R) φStar := by
  let hn : 1 ≤ m + 2 := by omega
  have hdet : IsUnit φ.det := by
    rw [← hφ.pfaffian_sq_eq_det, hpf, one_pow]
    exact isUnit_one
  have hum : -phiCol hn φ ∈ Um (2 * (m + 2) - 1) R := by
    rw [mem_Um_iff]
    refine ⟨-invPhiCol hn φ, ?_⟩
    rw [neg_dotProduct, dotProduct_neg, neg_neg, phiCol_dotProduct_invPhiCol hn hφ hdet]
  obtain ⟨β, hβ_mem, hβ_vec⟩ := lemma_um_e1 (by omega : 2 ≤ 2 * (m + 2) - 1) hum
  have hβ_col : vecMul (phiCol hn φ) (β : Matrix (Fin (2 * (m + 2) - 1))
      (Fin (2 * (m + 2) - 1)) R) = -Pi.single ⟨0, by omega⟩ 1 := by
    rw [← neg_neg (vecMul (phiCol hn φ) _), ← Matrix.neg_vecMul, hβ_vec]
  let φ₁ : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R :=
    (onePerp hn (β : Matrix _ _ R))ᵀ * φ * onePerp hn (β : Matrix _ _ R)
  have hφ₁ : φ₁.IsAlternating := hφ.congr (onePerp hn (β : Matrix _ _ R))
  have hφ₁_col : phiCol hn φ₁ = -Pi.single ⟨0, by omega⟩ 1 := by
    rw [phiCol_congr_onePerp hn β (rfl : φ₁ = (onePerp hn (β : Matrix _ _ R))ᵀ * φ *
      onePerp hn (β : Matrix _ _ R)), hβ_col]
  have hβ_det : (β : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R).det = 1 := by
    simpa [val_det_apply] using
      congrArg Units.val (mem_elementarySubgroup_det_eq_one (mem_E_iff.mp hβ_mem))
  have hpf₁ : hφ₁.pfaffian = 1 := by
    change (hφ.congr (onePerp hn (β : Matrix _ _ R))).pfaffian = 1
    rw [hφ.pfaffian_congr (onePerp hn _), det_onePerp, hβ_det, one_mul, hpf]
  let φStar : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
    φ₁.submatrix (fun i : Fin (2 * (m + 1)) ↦ ⟨i.val + 2, by have := i.isLt; omega⟩)
      (fun j : Fin (2 * (m + 1)) ↦ ⟨j.val + 2, by have := j.isLt; omega⟩)
  have hφStar : φStar.IsAlternating := hφ₁.submatrix _
  obtain ⟨h01_eq, h0s_eq, hpfStar⟩ := phi_submatrix_pfaffian_eq_one hφ₁ hpf₁ hφ₁_col
  have hdetStar : IsUnit φStar.det := by
    rw [← hφStar.pfaffian_sq_eq_det, hpfStar, one_pow]
    exact isUnit_one
  let d : Fin (2 * (m + 1)) → R := fun i ↦ φ₁ ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩
  let x : Fin (2 * (m + 1)) → R := φStar⁻¹ *ᵥ d
  have hφStar_x : φStar *ᵥ x = d := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv φStar hdetStar, Matrix.one_mulVec]
  have hx_φStar : vecMul x φStar = -d := by
    rw [← Matrix.mulVec_transpose, hφStar.transpose_eq_neg, Matrix.neg_mulVec, hφStar_x]
  have hx_alt : x ⬝ᵥ d = 0 := by
    have h := hφStar.isAlt_toBilin' x
    rw [Matrix.toBilin'_apply', hφStar_x] at h
    exact h
  let σ : GL (Fin (2 * (m + 2) - 1)) R := transvectionColProd x (2 * (m + 1)) le_rfl
  have hσ_mem : σ ∈ E (2 * (m + 2) - 1) R := transvectionColProd_mem_E x _ le_rfl
  have hS_mat : onePerp hn (σ : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R) =
      shearOneMat x := by
    rw [coe_transvectionColProd_self x]
    exact onePerp_one_add_sum_single x
  have hσ_congr :
      (onePerp hn (σ : Matrix _ _ R))ᵀ * φ₁ * onePerp hn (σ : Matrix _ _ R) =
        blockDiag2 (psiMatrix 1 R) φStar := by
    rw [hS_mat]
    exact shearOne_congr_eq_blockDiag2 φ₁ hφ₁ h01_eq h0s_eq x hφStar_x hx_φStar hx_alt
  refine ⟨β * σ, φStar, hφStar, mul_mem hβ_mem hσ_mem, hpfStar, ?_⟩
  rw [Units.val_mul, onePerp_mul, Matrix.transpose_mul]
  have hassoc :
      ((onePerp hn (σ : Matrix _ _ R))ᵀ * (onePerp hn (β : Matrix _ _ R))ᵀ) * φ *
          (onePerp hn (β : Matrix _ _ R) * onePerp hn (σ : Matrix _ _ R)) =
        (onePerp hn (σ : Matrix _ _ R))ᵀ * φ₁ * onePerp hn (σ : Matrix _ _ R) := by
    dsimp only [φ₁]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hσ_congr]

private theorem lemma_phi_psi_succ (m : ℕ) {R : Type*} [EuclideanDomain R]
    {φ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hφ : φ.IsAlternating)
    (hpf : hφ.pfaffian = 1) :
    ∃ ε ∈ E (2 * (m + 1) - 1) R,
      φ = (onePerp (by omega : 1 ≤ m + 1)
          (ε : Matrix (Fin (2 * (m + 1) - 1)) (Fin (2 * (m + 1) - 1)) R))ᵀ *
        psiMatrix (m + 1) R *
        onePerp (by omega : 1 ≤ m + 1)
          (ε : Matrix (Fin (2 * (m + 1) - 1)) (Fin (2 * (m + 1) - 1)) R) := by
  induction m with
  | zero =>
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    simp only [Units.val_one, onePerp_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h01 : φ 0 1 = 1 := hφ.pfaffian_one.symm.trans hpf
    have h10 : φ 1 0 = -1 := by rw [hφ.apply_symm 0 1, h01]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hφ.diag_eq_zero, h01, h10, psiMatrix_apply, symplecticBlockDiag_apply]
  | succ m ih =>
    let hn : 1 ≤ m + 2 := by omega
    obtain ⟨δ, φStar, hφStar, hδ_mem, hpfStar, hδ_congr⟩ := exists_E_congr_blockDiag2 hφ hpf
    obtain ⟨γ, hγ_mem, hγ_eq⟩ := ih hφStar hpfStar
    let g₁ : GL (Fin (2 * (m + 1))) R := onePerpGL (Nat.succ_le_succ (Nat.zero_le m)) γ
    have hg₁_mem : g₁ ∈ E (2 * (m + 1)) R :=
      onePerpGL_mem_E (Nat.succ_le_succ (Nat.zero_le m)) hγ_mem
    let e₂ : Fin (2 * (m + 1) + 1) ≃ Fin (2 * (m + 2) - 1) := finCongr (by omega)
    let τ : GL (Fin (2 * (m + 2) - 1)) R :=
      Equiv.reindexGL e₂ R (blockOneLeftGL (2 * (m + 1)) g₁)
    have hτ_mem : τ ∈ E (2 * (m + 2) - 1) R := by
      rw [mem_E_iff, ← Equiv.map_reindexGL_elementarySubgroup (A := R) e₂]
      exact Subgroup.mem_map_of_mem _ (blockOneLeftGL_mem_elementarySubgroup (mem_E_iff.mp hg₁_mem))
    have hτ_blk : onePerp hn (τ : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) R) =
        blockDiag2 (1 : Matrix (Fin 2) (Fin 2) R)
          (onePerp (Nat.succ_le_succ (Nat.zero_le m))
            (γ : Matrix (Fin (2 * (m + 1) - 1)) (Fin (2 * (m + 1) - 1)) R)) :=
      onePerp_tau_eq_blockDiag2 γ
    have hτ_congr :
        (onePerp hn (τ : Matrix _ _ R))ᵀ * psiMatrix (m + 2) R * onePerp hn (τ : Matrix _ _ R) =
          blockDiag2 (psiMatrix 1 R) φStar := by
      rw [hτ_blk, psiMatrix_succ_eq_blockDiag2 (m + 1) R, blockDiag2_transpose,
        Matrix.transpose_one, blockDiag2_mul, blockDiag2_mul, Matrix.one_mul, Matrix.mul_one,
        ← hγ_eq]
    have hφ_inv := congr_onePerp_inv hn δ hδ_congr.symm
    refine ⟨τ * δ⁻¹, mul_mem hτ_mem (inv_mem hδ_mem), ?_⟩
    rw [Units.val_mul, onePerp_mul, Matrix.transpose_mul]
    have hcalc :
        φ = (onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R))ᵀ *
            (onePerp hn (τ : Matrix _ _ R))ᵀ * psiMatrix (m + 2) R *
            (onePerp hn (τ : Matrix _ _ R) *
              onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R)) := by
      calc
        φ = (onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R))ᵀ *
              blockDiag2 (psiMatrix 1 R) φStar *
              onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R) := hφ_inv
        _ = (onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R))ᵀ *
              ((onePerp hn (τ : Matrix _ _ R))ᵀ * psiMatrix (m + 2) R *
                onePerp hn (τ : Matrix _ _ R)) *
              onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R) := by
            rw [hτ_congr]
        _ = (onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R))ᵀ *
              (onePerp hn (τ : Matrix _ _ R))ᵀ * psiMatrix (m + 2) R *
              (onePerp hn (τ : Matrix _ _ R) *
                onePerp hn ((δ⁻¹ : GL (Fin (2 * (m + 2) - 1)) R) : Matrix _ _ R)) := by
            simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using hcalc

/-- Over a Euclidean domain `R`, every `2n × 2n` alternating matrix `φ` (`1 ≤ n`) with
Pfaffian `1` is congruent to `psiMatrix n R` via `1 ⊥ ε` for some `ε ∈ E (2 * n - 1) R`. -/
theorem lemma_phi_psi {n : ℕ} (hn : 1 ≤ n) {R : Type*} [EuclideanDomain R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hpf : hφ.pfaffian = 1) :
    ∃ ε ∈ E (2 * n - 1) R,
      φ = (onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R))ᵀ *
        psiMatrix n R * onePerp hn (ε : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) R) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  exact lemma_phi_psi_succ m hφ hpf

/-- Any `2n × 2n` alternating matrix over a commutative ring with Pfaffian `1` has unit
determinant. -/
theorem isUnit_det_of_pfaffian_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hφ : φ.IsAlternating)
    (hpf : hφ.pfaffian = 1) : IsUnit φ.det := by
  rw [← hφ.pfaffian_sq_eq_det, hpf, one_pow]
  exact isUnit_one

/-- Main equality theorem: for `2 ≤ n` and a Euclidean domain `R` with `2 * R = R`, if `φ` is a
`2n × 2n` alternating matrix with Pfaffian `1`, then `SpPhi n R φ = ESpPhi _ hφ _`. -/
theorem thm_equality {n : ℕ} (hn : 2 ≤ n) {R : Type*} [EuclideanDomain R]
    (h2 : TwoMulSurjective R) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hφ : φ.IsAlternating) (hpf : hφ.pfaffian = 1) :
    SpPhi n R φ = ESpPhi (by omega : 1 ≤ n) hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ε, _, hcongr⟩ := lemma_phi_psi hn1 hφ hpf
  have hSp : SpPhi n R φ =
      (SpPhi n R (psiMatrix n R)).comap (MulAut.conj (onePerpGL hn1 ε)).toMonoidHom :=
    lemma_phi_phi_star_SpPhi hn1 ε hcongr
  have hESp : ESpPhi hn1 hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) =
      (ESpPhi hn1 (isAlternating_psiMatrix n R) (isUnit_det_psiMatrix n R)).comap
        (MulAut.conj (onePerpGL hn1 ε)).toMonoidHom :=
    lemma_phi_phi_star_ESpPhi hn1 hφ (isUnit_det_of_pfaffian_eq_one hφ hpf)
      (isAlternating_psiMatrix n R) (isUnit_det_psiMatrix n R) ε hcongr
  have hSpPsi : SpPhi n R (psiMatrix n R) = SpStd n R := by
    rw [SpPhi_def, psiMatrix_def, ← stdSymplecticSubgroup_def, ← SpStd_def]
  rw [hSp, hESp, hSpPsi, lemma_psi_2n hn h2 (isUnit_det_psiMatrix n R), lemma_kopeiko_equality n R]

/-- Over a commutative ring `R` satisfying `TwoMulSurjective R`, every skew-symmetric matrix
`Mᵀ = -M` is alternating. -/
theorem isAlternating_of_transpose_eq_neg {ι R : Type*} [CommRing R]
    (h2 : TwoMulSurjective R) {M : Matrix ι ι R} (hskew : Mᵀ = -M) : M.IsAlternating := by
  refine (Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ ?_) M).mpr hskew
  rw [twoMulSurjective_def] at h2
  obtain ⟨b, hb⟩ := h2 1
  calc
    x = (2 * b) * x := by rw [hb, one_mul]
    _ = b * (x + x) := by rw [two_mul]; ring
    _ = 0 := by rw [hx, mul_zero]

/-- Skew-symmetric formulation of the main equality theorem when `TwoMulSurjective R` holds. -/
theorem thm_equality_of_transpose_eq_neg {n : ℕ} (hn : 2 ≤ n) {R : Type*} [EuclideanDomain R]
    (h2 : TwoMulSurjective R) {φ : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hskew : φᵀ = -φ)
    (hpf : (isAlternating_of_transpose_eq_neg h2 hskew).pfaffian = 1) :
    SpPhi n R φ =
      ESpPhi (by omega : 1 ≤ n) (isAlternating_of_transpose_eq_neg h2 hskew)
        (isUnit_det_of_pfaffian_eq_one (isAlternating_of_transpose_eq_neg h2 hskew) hpf) :=
  thm_equality hn h2 (isAlternating_of_transpose_eq_neg h2 hskew) hpf

end MainEquality

/-! ## 3. Standing-hypothesis non-vacuity witness -/

section NonVacuity

/-- Standing-hypothesis non-vacuity witness over `Polynomial ℚ`: `TwoMulSurjective (Polynomial ℚ)`
holds, and for `n = 2` there exists an alternating `4 × 4` matrix `φ ≠ psiMatrix 2 (Polynomial ℚ)`
of Pfaffian `1` with `SpPhi 2 (Polynomial ℚ) φ = ESpPhi _ hφ _` containing a nontrivial element
`g ≠ 1`. -/
theorem main_equality_standing_hypotheses_nonvacuous :
    TwoMulSurjective (Polynomial ℚ) ∧
    ∃ (φ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ)) (hφ : φ.IsAlternating)
      (hpf : hφ.pfaffian = 1),
      φ ≠ psiMatrix 2 (Polynomial ℚ) ∧
      SpPhi 2 (Polynomial ℚ) φ =
        ESpPhi (by decide : 1 ≤ 2) hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) ∧
      ∃ g : GL (Fin (2 * 2)) (Polynomial ℚ),
        g ∈ SpPhi 2 (Polynomial ℚ) φ ∧
        g ∈ ESpPhi (by decide : 1 ≤ 2) hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) ∧
        g ≠ 1 := by
  have h2 : TwoMulSurjective (Polynomial ℚ) := by
    rw [twoMulSurjective_iff_isUnit, ← map_ofNat Polynomial.C 2, Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let h01 : (0 : Fin 3) ≠ 1 := by decide
  let ε : GL (Fin (2 * 2 - 1)) (Polynomial ℚ) := TauCeti.transvectionUnit h01 Polynomial.X
  let Pgl : GL (Fin (2 * 2)) (Polynomial ℚ) := onePerpGL (by decide : 1 ≤ 2) ε
  let P : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ) :=
    onePerp (by decide : 1 ≤ 2) (ε : Matrix (Fin 3) (Fin 3) (Polynomial ℚ))
  let φ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ) :=
    Pᵀ * psiMatrix 2 (Polynomial ℚ) * P
  have hφ : φ.IsAlternating := (isAlternating_psiMatrix 2 (Polynomial ℚ)).congr P
  have hpf_psi : (isAlternating_psiMatrix 2 (Polynomial ℚ)).pfaffian = 1 := by
    refine (IsAlternating.pfaffian_eq_of_eq (isAlternating_psiMatrix 2 (Polynomial ℚ))
      (isAlternating_symplecticBlockDiag 2 (Polynomial ℚ)) rfl fun i j ↦ ?_).trans
      (pfaffian_symplecticBlockDiag 2 (Polynomial ℚ))
    simp [psiMatrix_apply]
  have hε_det : (ε : Matrix (Fin 3) (Fin 3) (Polynomial ℚ)).det = 1 := by
    rw [← val_det_apply, TauCeti.det_transvectionUnit, Units.val_one]
  have hpf : hφ.pfaffian = 1 := by
    change ((isAlternating_psiMatrix 2 (Polynomial ℚ)).congr P).pfaffian = 1
    rw [(isAlternating_psiMatrix 2 (Polynomial ℚ)).pfaffian_congr P,
      det_onePerp (by decide : 1 ≤ 2), hε_det, one_mul, hpf_psi]
  have hφ_ne : φ ≠ psiMatrix 2 (Polynomial ℚ) := by
    intro heq
    have h02 := congrArg (fun M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ) ↦ M 0 2) heq
    have hLHS : φ 0 2 = Polynomial.X := by
      have hP0 (k : Fin 4) : P k 0 = if k = 0 then 1 else 0 := by
        fin_cases k
        · exact onePerp_zero_zero (by decide) _
        · simpa using onePerp_succ_zero (by decide : 1 ≤ 2) _ ⟨0, by decide⟩
        · simpa using onePerp_succ_zero (by decide : 1 ≤ 2) _ ⟨1, by decide⟩
        · simpa using onePerp_succ_zero (by decide : 1 ≤ 2) _ ⟨2, by decide⟩
      have hP2 (k : Fin 4) : P k 2 = if k = 1 then Polynomial.X else if k = 2 then 1 else 0 := by
        fin_cases k
        · simpa using onePerp_zero_succ (by decide : 1 ≤ 2) _ ⟨1, by decide⟩
        · have h12 : P 1 2 = (ε : Matrix (Fin 3) (Fin 3) (Polynomial ℚ)) 0 1 :=
            onePerp_succ_succ (by decide : 1 ≤ 2) _ ⟨0, by decide⟩ ⟨1, by decide⟩
          simp [h12, ε, TauCeti.coe_transvectionUnit_eq_one_add_single]
        · have h22 : P 2 2 = (ε : Matrix (Fin 3) (Fin 3) (Polynomial ℚ)) 1 1 :=
            onePerp_succ_succ (by decide : 1 ≤ 2) _ ⟨1, by decide⟩ ⟨1, by decide⟩
          simp [h22, ε, TauCeti.coe_transvectionUnit_eq_one_add_single]
        · have h32 : P 3 2 = (ε : Matrix (Fin 3) (Fin 3) (Polynomial ℚ)) 2 1 :=
            onePerp_succ_succ (by decide : 1 ≤ 2) _ ⟨2, by decide⟩ ⟨1, by decide⟩
          simp [h32, ε, TauCeti.coe_transvectionUnit_eq_one_add_single]
      rw [show φ 0 2 = (Pᵀ * psiMatrix 2 (Polynomial ℚ) * P) 0 2 from rfl,
        Matrix.mul_apply, Fin.sum_univ_four]
      have hL (k : Fin 4) : (Pᵀ * psiMatrix 2 (Polynomial ℚ)) 0 k =
          psiMatrix 2 (Polynomial ℚ) 0 k := by
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        simp [hP0]
      simp_rw [hL, hP2]
      simp [psiMatrix_apply, symplecticBlockDiag_apply]
    have hRHS : psiMatrix 2 (Polynomial ℚ) 0 2 = 0 := by
      simp [psiMatrix_apply, symplecticBlockDiag_apply]
    rw [hLHS, hRHS] at h02
    exact Polynomial.X_ne_zero h02
  have heq : SpPhi 2 (Polynomial ℚ) φ =
      ESpPhi (by decide : 1 ≤ 2) hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) :=
    thm_equality (by decide : 2 ≤ 2) h2 hφ hpf
  let gStd : GL (Fin (2 * 2)) (Polynomial ℚ) := seUnit (by decide : (0 : Fin 4) ≠ 1) Polynomial.X
  have hgStd_mem : gStd ∈ SpPhi 2 (Polynomial ℚ) (psiMatrix 2 (Polynomial ℚ)) := by
    have hsymp : gStd ∈ stdSymplecticSubgroup 2 (Polynomial ℚ) := by
      dsimp only [gStd]
      rw [seUnit_def]
      exact symplecticElemUnit_mem_stdSymplecticSubgroup _ _
    simpa [SpPhi_def, psiMatrix_def, stdSymplecticSubgroup_def] using hsymp
  let g : GL (Fin (2 * 2)) (Polynomial ℚ) := Pgl⁻¹ * gStd * Pgl
  have hg_sp : g ∈ SpPhi 2 (Polynomial ℚ) φ := by
    rw [lemma_phi_phi_star_SpPhi (by decide : 1 ≤ 2) ε rfl, Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simpa [g, Pgl, mul_assoc] using hgStd_mem
  have hg_esp : g ∈ ESpPhi (by decide : 1 ≤ 2) hφ (isUnit_det_of_pfaffian_eq_one hφ hpf) := by
    rw [← heq]
    exact hg_sp
  have hg_ne : g ≠ 1 := by
    intro hg1
    have hstd1 : gStd = 1 := by
      have hconj := congrArg (fun u ↦ Pgl * u * Pgl⁻¹) hg1
      simpa [g, mul_assoc] using hconj
    have h01' := congrArg (fun M : GL (Fin (2 * 2)) (Polynomial ℚ) ↦
      (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (Polynomial ℚ)) 0 1) hstd1
    simp [gStd, coe_seUnit, symplecticElemMatrix_apply, symplecticPairFlip_def] at h01'
  exact ⟨h2, φ, hφ, hpf, hφ_ne, heq, g, hg_sp, hg_esp, hg_ne⟩

end NonVacuity

end Papers.arxiv_2412_10696
