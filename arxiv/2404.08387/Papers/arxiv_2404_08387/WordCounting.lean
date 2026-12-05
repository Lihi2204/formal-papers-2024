
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.BetaExpansion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Word Counting and Spectral Asymptotics of $\Omega_{m,r}$

This module formalizes Section 4 of `arXiv:2404.08387`: the counts
$N_r(m) = \#\Omega_{m,r}$ of admissible words of length $m$ ending with $r$ consecutive $1$'s, the
companion-type transition matrix $M$, its characteristic polynomial
$\det(xI - M) = x^n - (1 + x + \cdots + x^{n-1})$, its Perron–Frobenius right and left
eigenvectors $u$ and $v$, Lemma 4.1 ($\langle v, w \rangle = \beta^{n-1}$), and the spectral
asymptotic expansion of Lemma 4.2 for $N_r(m)$ with explicit $O(|\lambda_2|^m)$ error bound.

## Main declarations

* `Papers.arxiv_2404_08387.wordCount`: $N_r(m) = \#\{J \in \Omega_m \mid r(J) = r\}$.
* `Papers.arxiv_2404_08387.transitionMatrix`: the $n \times n$ transition matrix $M$ of `(4.1)`.
* `Papers.arxiv_2404_08387.rightEigenvec` and `Papers.arxiv_2404_08387.leftEigenvec`: the
  eigenvectors $u$ and $v$ of $M$ and $M^T$ for eigenvalue $\beta$.
* `Papers.arxiv_2404_08387.initWordCountVec`: the initial count vector
  $w = (N_0(n-1), \dots, N_{n-1}(n-1))^T$.
* `Papers.arxiv_2404_08387.leftEigenvec_dot_initWordCountVec`: Lemma 4.1,
  $\langle v, w \rangle = \beta^{n-1}$.
* `Papers.arxiv_2404_08387.wordCount_asymptotic`: Lemma 4.2,
  $N_r(m) = \beta^{m + n - 1 - r} \langle v, u \rangle^{-1} + O(|\lambda_2|^m)$.

## Source correspondence

* Equations `(4.1)`–`(4.5)` (`\eqref{Mdef}`, `\eqref{findingN_s}`, `\eqref{eq:eigen}`, `\eqref{v}`):
  `wordCountVec_succ`, `wordCountVec_eq_pow_mul`, `charpoly_transitionMatrix`,
  `transitionMatrix_mulVec_rightEigenvec`, `transpose_transitionMatrix_mulVec_leftEigenvec`
* Lemma 4.1: `leftEigenvec_dot_initWordCountVec`
* Lemma 4.2: `wordCount_asymptotic`

## Formalization Notes

* In Lemma 4.2, the displayed formula prints $\langle v, w \rangle^{-1}$ instead
  of $\langle v, u \rangle^{-1}$, whereas the proof and Proposition 5.2 use
  $\langle v, u \rangle^{-1}$ (see `README.md#formalization-notes`). `wordCount_asymptotic`
  states and proves the sharp formula with `(innerVU n)⁻¹`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_08387

/-- The cardinality $N_r(m) = \#\Omega_{m,r}$ of admissible words of length $m$ having $r$
trailing $1$'s. -/
noncomputable def wordCount (n m r : ℕ) : ℕ :=
  Fintype.card { J : AdmissibleWord n m // trailingOnes J = r }

lemma wordCount_def (n m r : ℕ) :
    wordCount n m r = Fintype.card { J : AdmissibleWord n m // trailingOnes J = r } := rfl

lemma card_admissibleWord_eq_sum {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Fintype.card (AdmissibleWord n m) = ∑ r ∈ Finset.range n, wordCount n m r := by
  have heq : Fintype.card (Σ r : Fin n, { J : AdmissibleWord n m // trailingOnes J = r.1 }) =
      Fintype.card (AdmissibleWord n m) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨_, J, _⟩ ↦ J
        invFun := fun J ↦ ⟨⟨trailingOnes J, trailingOnes_lt_n hn J⟩, J, rfl⟩
        left_inv := fun ⟨r, J, hJ⟩ ↦ by
          rcases r with ⟨r, hr⟩
          dsimp at hJ
          subst hJ
          rfl
        right_inv := fun _ ↦ rfl }
  rw [← heq, Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun r ↦ Fintype.card { J : AdmissibleWord n m // trailingOnes J = r })]
  rfl

private def snocZero {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) : AdmissibleWord n (m + 1) :=
  ⟨Fin.snoc J.1 0, by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp
      · simpa using J.2.1 i
    · have hk_lt : k.1 < m + 1 + 1 - n := k.2
      by_cases hkm : k.1 + n ≤ m
      · obtain ⟨i, hi0⟩ := J.2.2 ⟨k.1, by omega⟩
        refine ⟨i, ?_⟩
        have hlt : k.1 + i.1 < m := by omega
        have hcast : (⟨k.1 + i.1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + i.1, hlt⟩ : Fin m).castSucc := rfl
        rw [hcast]
        simp only [Fin.snoc_castSucc]
        exact hi0
      · refine ⟨⟨n - 1, by omega⟩, ?_⟩
        have hlast : (⟨k.1 + (n - 1), by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; dsimp; omega
        rw [hlast]
        simp⟩

private lemma trailingOnes_snocZero {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    trailingOnes (snocZero hn J) = 0 := by
  rw [trailingOnes_def, trailingOnesAux_succ]
  dsimp [snocZero]
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast]
  simp

private def initAdmissible {n m : ℕ} (J' : AdmissibleWord n (m + 1)) : AdmissibleWord n m :=
  ⟨fun i : Fin m ↦ J'.1 i.castSucc, by
    refine ⟨fun i ↦ J'.2.1 i.castSucc, fun k ↦ ?_⟩
    obtain ⟨i, hi0⟩ := J'.2.2 ⟨k.1, by omega⟩
    exact ⟨i, hi0⟩⟩

lemma wordCount_succ_zero {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    wordCount n (m + 1) 0 = ∑ r ∈ Finset.range n, wordCount n m r := by
  rw [← card_admissibleWord_eq_sum hn m, wordCount]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨J', _⟩ ↦ initAdmissible J'
      invFun := fun J ↦ ⟨snocZero hn J, trailingOnes_snocZero hn J⟩
      left_inv := fun ⟨J', htr0⟩ ↦ ?_
      right_inv := fun J ↦ ?_ }
  · ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp [snocZero, initAdmissible]
      simp only [Fin.snoc_last]
      have hlt2 := J'.2.1 (Fin.last m)
      by_contra hne0
      have h1 : J'.1 (Fin.last m) = 1 := by omega
      rw [trailingOnes_def, trailingOnesAux_succ] at htr0
      simp only [Fin.last] at h1
      split_ifs at htr0
    · dsimp [snocZero, initAdmissible]
      simp only [Fin.snoc_castSucc]
  · ext i
    dsimp [snocZero, initAdmissible]
    simp only [Fin.snoc_castSucc]

private def snocOne {n m : ℕ} (J : AdmissibleWord n m)
    (htr : trailingOnes J + 1 < n) : AdmissibleWord n (m + 1) :=
  ⟨Fin.snoc J.1 1, by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp
      · simpa using J.2.1 i
    · have hk_lt : k.1 < m + 1 + 1 - n := k.2
      by_cases hkm : k.1 + n ≤ m
      · obtain ⟨i, hi0⟩ := J.2.2 ⟨k.1, by omega⟩
        refine ⟨i, ?_⟩
        have hlt : k.1 + i.1 < m := by omega
        have hcast : (⟨k.1 + i.1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + i.1, hlt⟩ : Fin m).castSucc := rfl
        rw [hcast]
        simp only [Fin.snoc_castSucc]
        exact hi0
      · have hlen := trailingOnes_le_len J
        have htr_lt_m : trailingOnes J < m := by omega
        have hstop := trailingOnesAux_stop_ne_one J.1 htr_lt_m
        have hlt2 := J.2.1 ⟨m - 1 - trailingOnes J, by omega⟩
        refine ⟨⟨m - 1 - trailingOnes J - k.1, by omega⟩, ?_⟩
        have hlt_m : k.1 + (m - 1 - trailingOnes J - k.1) < m := by omega
        have hcast : (⟨k.1 + (m - 1 - trailingOnes J - k.1), by omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - trailingOnes J, by omega⟩ : Fin m).castSucc := by
          ext; dsimp; omega
        rw [hcast]
        simp only [Fin.snoc_castSucc]
        change J.1 ⟨m - 1 - trailingOnes J, by omega⟩ ≠ 1 at hstop
        omega⟩

private lemma trailingOnes_snocOne {n m : ℕ} (J : AdmissibleWord n m)
    (htr : trailingOnes J + 1 < n) :
    trailingOnes (snocOne J htr) = trailingOnes J + 1 := by
  rw [trailingOnes_def, trailingOnes_def, trailingOnesAux_succ]
  dsimp [snocOne]
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast]
  simp only [Fin.snoc_last, ↓reduceIte]
  congr 2
  ext i
  simp only [Fin.snoc_castSucc]

lemma wordCount_succ_succ {n : ℕ} (hn : 2 ≤ n) (m r : ℕ) (hr : r + 1 < n) :
    wordCount n (m + 1) (r + 1) = wordCount n m r := by
  have _ := hn
  rw [wordCount, wordCount]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨J', htr'⟩ ↦ ⟨initAdmissible J', ?_⟩
      invFun := fun ⟨J, htr⟩ ↦
        ⟨snocOne J (by omega), (trailingOnes_snocOne J (by omega)).trans (by omega)⟩
      left_inv := fun ⟨J', htr'⟩ ↦ ?_
      right_inv := fun ⟨J, htr⟩ ↦ ?_ }
  · rw [trailingOnes_def, trailingOnesAux_succ] at htr'
    split_ifs at htr' with hlast
    change trailingOnes (initAdmissible J') + 1 = r + 1 at htr'
    omega
  · ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp [snocOne, initAdmissible]
      simp only [Fin.snoc_last]
      rw [trailingOnes_def, trailingOnesAux_succ] at htr'
      split_ifs at htr' with hlast
      exact hlast.symm
    · dsimp [snocOne, initAdmissible]
      simp only [Fin.snoc_castSucc]
  · ext i
    dsimp [snocOne, initAdmissible]
    simp only [Fin.snoc_castSucc]

lemma wordCount_zero_eq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    wordCount n 0 r = if r = 0 then 1 else 0 := by
  split_ifs with hr
  · subst hr
    rw [wordCount, Fintype.card_eq_one_iff]
    let d0 : AdmissibleWord n 0 :=
      ⟨fun i ↦ Fin.elim0 i,
        ⟨fun i ↦ Fin.elim0 i, fun k ↦ by have hk : k.1 < 0 + 1 - n := k.2; omega⟩⟩
    exact ⟨⟨d0, rfl⟩, fun ⟨J, _⟩ ↦ Subtype.ext (by ext i; exact Fin.elim0 i)⟩
  · rw [wordCount]
    have : IsEmpty { J : AdmissibleWord n 0 // trailingOnes J = r } :=
      ⟨fun ⟨J, hJ⟩ ↦ by
        rw [trailingOnes_def, trailingOnesAux_zero] at hJ
        omega⟩
    exact Fintype.card_eq_zero

lemma wordCount_eq_zero_of_lt {n m r : ℕ} (hmr : m < r) :
    wordCount n m r = 0 := by
  rw [wordCount]
  have : IsEmpty { J : AdmissibleWord n m // trailingOnes J = r } :=
    ⟨fun ⟨J, hJ⟩ ↦ by
      have hle := trailingOnes_le_len J
      omega⟩
  exact Fintype.card_eq_zero

private lemma sum_range_two_pow : ∀ m : ℕ,
    (∑ r ∈ Finset.range m, 2 ^ (m - 1 - r)) + 1 = 2 ^ m
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range k, 2 ^ (k + 1 - 1 - (i + 1)) =
        ∑ i ∈ Finset.range k, 2 ^ (k - 1 - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; omega
    rw [hshift, add_right_comm, sum_range_two_pow k]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

lemma wordCount_small_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ m ≤ n - 1, ∀ r ≤ m,
      wordCount n m r = if r = m then 1 else 2 ^ (m - 1 - r)
  | 0, _, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp [wordCount_zero_eq hn]
  | m + 1, hm, 0, _ => by
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [wordCount_succ_zero hn m]
    have hsplit : ∑ r ∈ Finset.range n, wordCount n m r =
        ∑ r ∈ Finset.range (m + 1), wordCount n m r := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_).symm
      rw [Finset.mem_range] at hnot
      exact wordCount_eq_zero_of_lt (by omega)
    rw [hsplit, Finset.sum_range_succ]
    have hm_last : wordCount n m m = 1 := by
      rw [wordCount_small_eq hn m (by omega) m le_rfl]
      simp
    rw [hm_last]
    have hsum_pow : ∑ r ∈ Finset.range m, wordCount n m r =
        ∑ r ∈ Finset.range m, 2 ^ (m - 1 - r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [wordCount_small_eq hn m (by omega) r (by omega), ite_eq_right (by omega)]
    rw [hsum_pow, sum_range_two_pow m]
    simp
  | m + 1, hm, r + 1, hr => by
    rw [wordCount_succ_succ hn m r (by omega), wordCount_small_eq hn m (by omega) r (by omega)]
    by_cases hrm : r = m
    · simp [hrm]
    · have hne : r + 1 ≠ m + 1 := by omega
      simp only [hrm, hne, ↓reduceIte]
      congr 1
      omega

/-- The $n \times n$ companion-type transition matrix $M$ of `(4.1)` (`\eqref{Mdef}`). -/
def transitionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if i.1 = 0 then 1 else if i.1 = j.1 + 1 then 1 else 0

/-- Equation `(4.1)` (`\eqref{Mdef}`): the word-count vector at length $m + 1$ equals $M$ times
the word-count vector at length $m$. -/
theorem wordCountVec_succ {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (fun i : Fin n ↦ (wordCount n (m + 1) i.1 : ℝ)) =
      (transitionMatrix n).mulVec (fun j : Fin n ↦ (wordCount n m j.1 : ℝ)) := by
  ext i
  dsimp [Matrix.mulVec, dotProduct, transitionMatrix]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp only [hi0, ↓reduceIte, one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (wordCount n m j : ℝ)),
      wordCount_succ_zero hn m, Nat.cast_sum]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hne0 : i.1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [hr, wordCount_succ_succ hn m r (by omega)]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · simp
    · intro j _ hjne
      have hjr : r + 1 ≠ j.1 + 1 := by
        intro heq
        apply hjne
        ext
        dsimp
        omega
      rw [ite_eq_right hjr, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-- The initial word-count vector $w = (N_0(n-1), \dots, N_{n-1}(n-1))^T$ of `(4.2)`
(`\eqref{findingN_s}`). -/
noncomputable def initWordCountVec (n : ℕ) (r : Fin n) : ℝ :=
  if r.1 = n - 1 then 1 else (2 : ℝ) ^ (n - 2 - r.1)

lemma wordCountVec_pred_eq_init {n : ℕ} (hn : 2 ≤ n) :
    (fun i : Fin n ↦ (wordCount n (n - 1) i.1 : ℝ)) = initWordCountVec n := by
  ext i
  rw [wordCount_small_eq hn (n - 1) le_rfl i.1 (by omega), initWordCountVec]
  split_ifs with h
  · simp
  · push_cast
    rfl

/-- Equation `(4.2)` (`\eqref{findingN_s}`): for $m \ge n - 1$, the word-count vector at length
$m$ equals $M^{m - (n - 1)} w$. -/
theorem wordCountVec_eq_pow_mul {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : n - 1 ≤ m) :
    (fun i : Fin n ↦ (wordCount n m i.1 : ℝ)) =
      ((transitionMatrix n) ^ (m - (n - 1))).mulVec (initWordCountVec n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero =>
    simp [wordCountVec_pred_eq_init hn]
  | succ k ih =>
    rw [← Nat.add_assoc, wordCountVec_succ hn (n - 1 + k), ih (by omega), pow_succ',
      Matrix.mulVec_mulVec]

private lemma charpoly_transitionMatrix_succ (m : ℕ) (hm : 1 ≤ m) :
    (transitionMatrix (m + 1)).charpoly =
      Polynomial.X * (transitionMatrix m).charpoly - 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_succ_column _ (Fin.last (d + 1))]
  rw [Fin.sum_univ_succ]
  have htail_split := Fin.sum_univ_succAbove
    (fun i : Fin (d + 1) ↦
      (-1 : Polynomial ℝ) ^ ((i.succ).1 + (Fin.last (d + 1)).1) *
        (transitionMatrix (d + 2)).charmatrix i.succ (Fin.last (d + 1)) *
        ((transitionMatrix (d + 2)).charmatrix.submatrix
          i.succ.succAbove (Fin.last (d + 1)).succAbove).det)
    (Fin.last d)
  rw [htail_split]
  have hmid :
      ∑ i : Fin d,
        (-1 : Polynomial ℝ) ^ (((Fin.last d).succAbove i).succ.1 + (Fin.last (d + 1)).1) *
          (transitionMatrix (d + 2)).charmatrix ((Fin.last d).succAbove i).succ
            (Fin.last (d + 1)) *
          ((transitionMatrix (d + 2)).charmatrix.submatrix
            ((Fin.last d).succAbove i).succ.succAbove (Fin.last (d + 1)).succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i.1 < d := i.2
    have h0 : (transitionMatrix (d + 2)).charmatrix
        ((Fin.last d).succAbove i).succ (Fin.last (d + 1)) = 0 := by
      have hne_diag : ((Fin.last d).succAbove i).succ ≠ Fin.last (d + 1) := by
        intro heq
        have hv := Fin.ext_iff.mp heq
        simp only [Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
        omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne_diag]
      dsimp [transitionMatrix]
      simp only [Fin.succAbove_last, Fin.val_castSucc]
      split_ifs <;> simp; omega
    rw [h0, mul_zero, zero_mul]
  have hlast_idx : (Fin.last d).succ = Fin.last (d + 1) := rfl
  have hfirst :
      (-1 : Polynomial ℝ) ^ ((0 : Fin (d + 2)).1 + (Fin.last (d + 1)).1) *
        (transitionMatrix (d + 2)).charmatrix 0 (Fin.last (d + 1)) *
        ((transitionMatrix (d + 2)).charmatrix.submatrix
          (0 : Fin (d + 2)).succAbove (Fin.last (d + 1)).succAbove).det = -1 := by
    have hent : (transitionMatrix (d + 2)).charmatrix 0 (Fin.last (d + 1)) = -1 := by
      have hne_diag : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
        intro heq
        have hv := Fin.ext_iff.mp heq
        dsimp at hv
        omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne_diag]
      dsimp [transitionMatrix]
      simp
    have hsub_det :
        ((transitionMatrix (d + 2)).charmatrix.submatrix
          (0 : Fin (d + 2)).succAbove (Fin.last (d + 1)).succAbove).det =
        (-1 : Polynomial ℝ) ^ (d + 1) := by
      have htri : Matrix.BlockTriangular
          ((transitionMatrix (d + 2)).charmatrix.submatrix
            (0 : Fin (d + 2)).succAbove (Fin.last (d + 1)).succAbove) id := by
        intro r c hrc
        have hcr : c.1 < r.1 := hrc
        dsimp [Matrix.submatrix_apply]
        have hne_diag : r.succ ≠ (Fin.last (d + 1)).succAbove c := by
          intro heq
          have hv := Fin.ext_iff.mp heq
          simp only [Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc] at hv
          omega
        rw [Matrix.charmatrix_apply_ne _ _ _ hne_diag]
        dsimp [transitionMatrix]
        simp only [Fin.succAbove_last, Fin.val_castSucc]
        split_ifs <;> simp; omega
      rw [Matrix.det_of_isUpperTriangular htri]
      have hdiag : ∀ r : Fin (d + 1),
          ((transitionMatrix (d + 2)).charmatrix.submatrix
            (0 : Fin (d + 2)).succAbove (Fin.last (d + 1)).succAbove) r r = -1 := by
        intro r
        dsimp [Matrix.submatrix_apply]
        have hne_diag : r.succ ≠ (Fin.last (d + 1)).succAbove r := by
          intro heq
          have hv := Fin.ext_iff.mp heq
          simp only [Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc] at hv
          omega
        rw [Matrix.charmatrix_apply_ne _ _ _ hne_diag]
        dsimp [transitionMatrix]
        simp only [Fin.succAbove_last, Fin.val_castSucc, ↓reduceIte, map_one]
      simp only [Fin.succAbove_zero, Fin.succAbove_last, Matrix.submatrix_apply] at hdiag
      simp [hdiag]
    rw [hent, hsub_det]
    simp only [Fin.val_zero, zero_add, Fin.val_last]
    calc (-1 : Polynomial ℝ) ^ (d + 1) * -1 * (-1 : Polynomial ℝ) ^ (d + 1)
        = -(((-1 : Polynomial ℝ) * (-1 : Polynomial ℝ)) ^ (d + 1)) := by
          rw [mul_pow]; ring
      _ = -1 := by norm_num
  have hlast_term :
      (-1 : Polynomial ℝ) ^ ((Fin.last (d + 1)).1 + (Fin.last (d + 1)).1) *
        (transitionMatrix (d + 2)).charmatrix (Fin.last (d + 1)) (Fin.last (d + 1)) *
        ((transitionMatrix (d + 2)).charmatrix.submatrix
          (Fin.last (d + 1)).succAbove (Fin.last (d + 1)).succAbove).det =
      Polynomial.X *
        (Matrix.charmatrix fun i j : Fin (d + 1) ↦ transitionMatrix (d + 1) i j).det := by
    have hent : (transitionMatrix (d + 2)).charmatrix (Fin.last (d + 1)) (Fin.last (d + 1)) =
        Polynomial.X := by
      rw [Matrix.charmatrix_apply_eq]
      dsimp [transitionMatrix]
      simp
    have hsub :
        (transitionMatrix (d + 2)).charmatrix.submatrix
          (Fin.last (d + 1)).succAbove (Fin.last (d + 1)).succAbove =
        Matrix.charmatrix (transitionMatrix (d + 1)) := by
      ext r c : 2
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      by_cases hrc : r = c
      · subst hrc
        rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
        dsimp [transitionMatrix]
      · have hne : r.castSucc ≠ c.castSucc := fun h ↦ hrc (Fin.castSucc_inj.mp h)
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.charmatrix_apply_ne _ _ _ hrc]
        dsimp [transitionMatrix]
    rw [hent, hsub]
    have heven : (-1 : Polynomial ℝ) ^ ((Fin.last (d + 1)).1 + (Fin.last (d + 1)).1) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [heven, one_mul]
  rw [hfirst, hlast_idx, hmid, hlast_term]
  ring

/-- Equation `(4.3)` (`\eqref{eq:eigen}`): the characteristic polynomial of $M$ is
$\det(xI - M) = x^n - (1 + x + \cdots + x^{n-1})$. -/
theorem charpoly_transitionMatrix {n : ℕ} (hn : 2 ≤ n) :
    (transitionMatrix n).charpoly = pseudoGoldenPoly n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [charpoly_transitionMatrix_succ 1 le_rfl]
    have h1 : (transitionMatrix 1).charpoly = Polynomial.X - 1 := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [Matrix.charmatrix, transitionMatrix]
    rw [h1, pseudoGoldenPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  | succ m hm ih =>
    rw [charpoly_transitionMatrix_succ m (by omega), ih, pseudoGoldenPoly_def,
      pseudoGoldenPoly_def, Finset.sum_range_succ']
    simp only [pow_zero]
    rw [pow_succ', mul_sub]
    simp only [Finset.mul_sum, ← pow_succ']
    ring

/-- The right eigenvector $u = (\beta^{n-1}, \beta^{n-2}, \dots, 1)^T$ of $M$ for eigenvalue
$\beta$ from `(4.4)`. -/
noncomputable def rightEigenvec (n : ℕ) (r : Fin n) : ℝ :=
  pseudoGoldenMean n ^ (n - 1 - r.1)

/-- The left eigenvector $v = (1, \beta - 1, \beta^2 - \beta - 1, \dots)^T$ of $M$ (eigenvector of
$M^T$ for eigenvalue $\beta$) from `(4.5)` (`\eqref{v}`). -/
noncomputable def leftEigenvec (n : ℕ) (r : Fin n) : ℝ :=
  pseudoGoldenMean n ^ r.1 - ∑ k ∈ Finset.range r.1, pseudoGoldenMean n ^ k

theorem transitionMatrix_mulVec_rightEigenvec {n : ℕ} (hn : 2 ≤ n) :
    (transitionMatrix n).mulVec (rightEigenvec n) =
      pseudoGoldenMean n • rightEigenvec n := by
  ext i
  dsimp [Matrix.mulVec, dotProduct, transitionMatrix, rightEigenvec]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp only [hi0, ↓reduceIte, one_mul, Nat.sub_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ pseudoGoldenMean n ^ (n - 1 - j)),
      Finset.sum_range_reflect (fun k ↦ pseudoGoldenMean n ^ k) n]
    have hexp : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc ∑ j ∈ Finset.range n, pseudoGoldenMean n ^ j
        = pseudoGoldenMean n ^ n := (pseudoGoldenMean_pow_eq hn).symm
      _ = pseudoGoldenMean n ^ (n - 1 + 1) := by rw [hexp]
      _ = pseudoGoldenMean n * pseudoGoldenMean n ^ (n - 1) := pow_succ' _ _
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hne0 : i.1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [hr, Finset.sum_eq_single ⟨r, by omega⟩]
    · simp only [↓reduceIte, one_mul]
      have hexp : n - 1 - r = (n - 1 - (r + 1)) + 1 := by omega
      rw [hexp, pow_succ']
    · intro j _ hjne
      have hjr : r + 1 ≠ j.1 + 1 := by
        intro heq
        apply hjne
        ext
        dsimp
        omega
      rw [ite_eq_right hjr, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

theorem transpose_transitionMatrix_mulVec_leftEigenvec {n : ℕ} (hn : 2 ≤ n) :
    (transitionMatrix n)ᵀ.mulVec (leftEigenvec n) =
      pseudoGoldenMean n • leftEigenvec n := by
  ext j
  dsimp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, transitionMatrix, leftEigenvec]
  by_cases hj_last : j.1 = n - 1
  · have hsum :
        ∑ i : Fin n,
          (if i.1 = 0 then (1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
            (pseudoGoldenMean n ^ i.1 - ∑ k ∈ Finset.range i.1, pseudoGoldenMean n ^ k) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro i _ hine
        have hi0 : i.1 ≠ 0 := fun h ↦ hine (Fin.ext h)
        have hne_succ : i.1 ≠ j.1 + 1 := by omega
        simp [hi0, hne_succ]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum, hj_last]
    have hpow := pseudoGoldenMean_pow_eq hn
    have hsplit : ∑ k ∈ Finset.range n, pseudoGoldenMean n ^ k =
        (∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ k) + pseudoGoldenMean n ^ (n - 1) := by
      have h := Finset.sum_range_succ (fun k ↦ pseudoGoldenMean n ^ k) (n - 1)
      rwa [Nat.sub_add_cancel (by omega)] at h
    rw [hsplit] at hpow
    have hmul : pseudoGoldenMean n *
        (pseudoGoldenMean n ^ (n - 1) - ∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ k) =
        pseudoGoldenMean n ^ n -
          pseudoGoldenMean n * ∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ k := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hshift :
        pseudoGoldenMean n * ∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ k =
          ∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    have hrange :
        ∑ k ∈ Finset.range n, pseudoGoldenMean n ^ k =
          1 + ∑ k ∈ Finset.range (n - 1), pseudoGoldenMean n ^ (k + 1) := by
      have h := Finset.sum_range_succ' (fun k ↦ pseudoGoldenMean n ^ k) (n - 1)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h, pow_zero, add_comm]
    linarith [pseudoGoldenMean_pow_eq hn]
  · have hsum :
        ∑ i : Fin n,
          (if i.1 = 0 then (1 : ℝ) else if i.1 = j.1 + 1 then 1 else 0) *
            (pseudoGoldenMean n ^ i.1 - ∑ k ∈ Finset.range i.1, pseudoGoldenMean n ^ k) =
          1 + (pseudoGoldenMean n ^ (j.1 + 1) -
            ∑ k ∈ Finset.range (j.1 + 1), pseudoGoldenMean n ^ k) := by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := by
        intro h
        have hv := Fin.ext_iff.mp h
        dsimp at hv
        omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (⟨j.1 + 1, by omega⟩ : Fin n)⟩)]
      have h0 :
          (if (0 : ℕ) = 0 then (1 : ℝ) else if (0 : ℕ) = j.1 + 1 then 1 else 0) *
            (pseudoGoldenMean n ^ (0 : ℕ) - ∑ k ∈ Finset.range 0, pseudoGoldenMean n ^ k) = 1 := by
        simp
      have hj1 :
          (if j.1 + 1 = 0 then (1 : ℝ) else if j.1 + 1 = j.1 + 1 then 1 else 0) *
            (pseudoGoldenMean n ^ (j.1 + 1) -
              ∑ k ∈ Finset.range (j.1 + 1), pseudoGoldenMean n ^ k) =
          pseudoGoldenMean n ^ (j.1 + 1) -
            ∑ k ∈ Finset.range (j.1 + 1), pseudoGoldenMean n ^ k := by
        simp
      have hrest :
          ∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨j.1 + 1, by omega⟩,
            (if x.1 = 0 then (1 : ℝ) else if x.1 = j.1 + 1 then 1 else 0) *
              (pseudoGoldenMean n ^ x.1 - ∑ k ∈ Finset.range x.1, pseudoGoldenMean n ^ k) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_erase] at hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [Finset.mem_erase] at hx2
        have hx0 : x.1 ≠ 0 := fun h ↦ hx2.1 (Fin.ext h)
        have hxj : x.1 ≠ j.1 + 1 := fun h ↦ hx1 (Fin.ext h)
        simp [hx0, hxj]
      rw [h0, hj1, hrest, add_zero]
    rw [hsum, Finset.sum_range_succ', pow_zero]
    have hshift :
        pseudoGoldenMean n * ∑ k ∈ Finset.range j.1, pseudoGoldenMean n ^ k =
          ∑ k ∈ Finset.range j.1, pseudoGoldenMean n ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [mul_sub, ← pow_succ', hshift]
    ring

lemma leftEigenvec_dot_rightEigenvec (n : ℕ) :
    leftEigenvec n ⬝ᵥ rightEigenvec n = innerVU n := by
  dsimp [dotProduct, leftEigenvec, rightEigenvec]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    (pseudoGoldenMean n ^ r - ∑ k ∈ Finset.range r, pseudoGoldenMean n ^ k) *
      pseudoGoldenMean n ^ (n - 1 - r)), innerVU_def]

private lemma poly_inner_init_eq_pow (x : ℝ) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range (m + 1),
        (x ^ r - ∑ k ∈ Finset.range r, x ^ k) * (if r = m then 1 else (2 : ℝ) ^ (m - 1 - r)) =
      x ^ m
  | 0, hm => by omega
  | 1, _ => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  | m + 2, _ => by
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, mul_one]
    have hhead :
        ∑ r ∈ Finset.range (m + 2),
          (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
            (if r = m + 2 then (1 : ℝ) else 2 ^ (m + 2 - 1 - r)) =
        2 * ∑ r ∈ Finset.range (m + 2),
          (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
            (if r = m + 1 then (1 : ℝ) else 2 ^ (m + 1 - 1 - r)) -
          (x ^ (m + 1) - ∑ k ∈ Finset.range (m + 1), x ^ k) := by
      rw [Finset.sum_range_succ (fun r ↦
          (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
            (if r = m + 2 then (1 : ℝ) else 2 ^ (m + 2 - 1 - r))) (m + 1),
        Finset.sum_range_succ (fun r ↦
          (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
            (if r = m + 1 then (1 : ℝ) else 2 ^ (m + 1 - 1 - r))) (m + 1)]
      simp only [↓reduceIte, mul_one]
      have hne_last : m + 1 ≠ m + 2 := by omega
      rw [ite_eq_right hne_last]
      have hprefix :
          ∑ r ∈ Finset.range (m + 1),
            (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
              (if r = m + 2 then (1 : ℝ) else 2 ^ (m + 2 - 1 - r)) =
          2 * ∑ r ∈ Finset.range (m + 1),
            (x ^ r - ∑ k ∈ Finset.range r, x ^ k) *
              (if r = m + 1 then (1 : ℝ) else 2 ^ (m + 1 - 1 - r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hne2 : r ≠ m + 2 := by omega
        have hne1 : r ≠ m + 1 := by omega
        simp only [hne2, hne1, ↓reduceIte]
        have hexp : m + 2 - 1 - r = (m + 1 - 1 - r) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have hlast_term :
          (x ^ (m + 1) - ∑ k ∈ Finset.range (m + 1), x ^ k) *
            (2 : ℝ) ^ (m + 2 - 1 - (m + 1)) =
          (x ^ (m + 1) - ∑ k ∈ Finset.range (m + 1), x ^ k) := by
        have h0 : m + 2 - 1 - (m + 1) = 0 := by omega
        rw [h0, pow_zero, mul_one]
      rw [hprefix, hlast_term]
      ring
    rw [hhead, poly_inner_init_eq_pow x (m + 1) (by omega),
      Finset.sum_range_succ (fun k ↦ x ^ k) (m + 1)]
    ring

/-- Lemma 4.1: $\langle v, w \rangle = \beta^{n-1}$. -/
theorem leftEigenvec_dot_initWordCountVec {n : ℕ} (hn : 2 ≤ n) :
    leftEigenvec n ⬝ᵥ initWordCountVec n = pseudoGoldenMean n ^ (n - 1) := by
  dsimp [dotProduct, leftEigenvec, initWordCountVec]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    (pseudoGoldenMean n ^ r - ∑ k ∈ Finset.range r, pseudoGoldenMean n ^ k) *
      (if r = n - 1 then 1 else (2 : ℝ) ^ (n - 2 - r)))]
  have h := poly_inner_init_eq_pow (pseudoGoldenMean n) (n - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- Complex right eigenvector $u(z) = (z^{n-1}, \dots, 1)^T$ of $M$ for root $z$. -/
noncomputable def rightEigenvecC (n : ℕ) (z : ℂ) (r : Fin n) : ℂ :=
  z ^ (n - 1 - r.1)

/-- Complex left eigenvector $v(z) = (1, z - 1, \dots)^T$ of $M$ for root $z$. -/
noncomputable def leftEigenvecC (n : ℕ) (z : ℂ) (r : Fin n) : ℂ :=
  z ^ r.1 - ∑ k ∈ Finset.range r.1, z ^ k

private noncomputable def transitionMatrixC (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (transitionMatrix n).map Complex.ofReal

private lemma transitionMatrixC_mulVec_right {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (pseudoGoldenPolyC n).eval z = 0) :
    (transitionMatrixC n).mulVec (rightEigenvecC n z) = z • rightEigenvecC n z := by
  ext i
  dsimp [Matrix.mulVec, dotProduct, transitionMatrixC, transitionMatrix, rightEigenvecC]
  have hz_pow : z ^ n = ∑ k ∈ Finset.range n, z ^ k := by
    rw [eval_pseudoGoldenPolyC] at hz
    exact sub_eq_zero.mp hz
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · simp only [hi0, ↓reduceIte, Complex.ofReal_one, one_mul, Nat.sub_zero]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ (n - 1 - j)),
      Finset.sum_range_reflect (fun k ↦ z ^ k) n]
    have hexp : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc ∑ j ∈ Finset.range n, z ^ j
        = z ^ n := hz_pow.symm
      _ = z ^ (n - 1 + 1) := by rw [hexp]
      _ = z * z ^ (n - 1) := pow_succ' _ _
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hne0 : i.1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [hr, Finset.sum_eq_single ⟨r, by omega⟩]
    · simp only [↓reduceIte, Complex.ofReal_one, one_mul]
      have hexp : n - 1 - r = (n - 1 - (r + 1)) + 1 := by omega
      rw [hexp, pow_succ']
    · intro j _ hjne
      have hjr : r + 1 ≠ j.1 + 1 := by
        intro heq
        apply hjne
        ext
        dsimp
        omega
      rw [ite_eq_right hjr, Complex.ofReal_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

private lemma transpose_transitionMatrixC_mulVec_left {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (pseudoGoldenPolyC n).eval z = 0) :
    (transitionMatrixC n)ᵀ.mulVec (leftEigenvecC n z) = z • leftEigenvecC n z := by
  ext j
  dsimp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, transitionMatrixC, transitionMatrix,
    leftEigenvecC]
  have hz_pow : z ^ n = ∑ k ∈ Finset.range n, z ^ k := by
    rw [eval_pseudoGoldenPolyC] at hz
    exact sub_eq_zero.mp hz
  by_cases hj_last : j.1 = n - 1
  · have hsum :
        ∑ i : Fin n,
          Complex.ofReal (if i.1 = 0 then 1 else if i.1 = j.1 + 1 then 1 else 0) *
            (z ^ i.1 - ∑ k ∈ Finset.range i.1, z ^ k) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro i _ hine
        have hi0 : i.1 ≠ 0 := fun h ↦ hine (Fin.ext h)
        have hne_succ : i.1 ≠ j.1 + 1 := by omega
        simp [hi0, hne_succ]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum, hj_last]
    have hmul : z * (z ^ (n - 1) - ∑ k ∈ Finset.range (n - 1), z ^ k) =
        z ^ n - z * ∑ k ∈ Finset.range (n - 1), z ^ k := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hshift : z * ∑ k ∈ Finset.range (n - 1), z ^ k =
        ∑ k ∈ Finset.range (n - 1), z ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    have hrange : ∑ k ∈ Finset.range n, z ^ k =
        1 + ∑ k ∈ Finset.range (n - 1), z ^ (k + 1) := by
      have h := Finset.sum_range_succ' (fun k ↦ z ^ k) (n - 1)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h, pow_zero, add_comm]
    calc (1 : ℂ)
        = (1 + ∑ k ∈ Finset.range (n - 1), z ^ (k + 1)) -
            ∑ k ∈ Finset.range (n - 1), z ^ (k + 1) := by ring
      _ = ∑ k ∈ Finset.range n, z ^ k -
            z * ∑ k ∈ Finset.range (n - 1), z ^ k := by rw [← hrange, ← hshift]
      _ = z ^ n - z * ∑ k ∈ Finset.range (n - 1), z ^ k := by rw [← hz_pow]
      _ = z * (z ^ (n - 1) - ∑ k ∈ Finset.range (n - 1), z ^ k) := hmul.symm
  · have hsum :
        ∑ i : Fin n,
          Complex.ofReal (if i.1 = 0 then 1 else if i.1 = j.1 + 1 then 1 else 0) *
            (z ^ i.1 - ∑ k ∈ Finset.range i.1, z ^ k) =
          1 + (z ^ (j.1 + 1) - ∑ k ∈ Finset.range (j.1 + 1), z ^ k) := by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
        have hv := Fin.ext_iff.mp h
        dsimp at hv
        omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (⟨j.1 + 1, by omega⟩ : Fin n)⟩)]
      have h0 :
          Complex.ofReal (if (0 : ℕ) = 0 then 1 else if (0 : ℕ) = j.1 + 1 then 1 else 0) *
            (z ^ (0 : ℕ) - ∑ k ∈ Finset.range 0, z ^ k) = 1 := by
        simp
      have hj1 :
          Complex.ofReal (if j.1 + 1 = 0 then 1 else if j.1 + 1 = j.1 + 1 then 1 else 0) *
            (z ^ (j.1 + 1) - ∑ k ∈ Finset.range (j.1 + 1), z ^ k) =
          z ^ (j.1 + 1) - ∑ k ∈ Finset.range (j.1 + 1), z ^ k := by
        simp
      have hrest :
          ∑ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨j.1 + 1, by omega⟩,
            Complex.ofReal (if x.1 = 0 then 1 else if x.1 = j.1 + 1 then 1 else 0) *
              (z ^ x.1 - ∑ k ∈ Finset.range x.1, z ^ k) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_erase] at hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [Finset.mem_erase] at hx2
        have hx0 : x.1 ≠ 0 := fun h ↦ hx2.1 (Fin.ext h)
        have hxj : x.1 ≠ j.1 + 1 := fun h ↦ hx1 (Fin.ext h)
        simp [hx0, hxj]
      rw [h0, hj1, hrest, add_zero]
    rw [hsum, Finset.sum_range_succ', pow_zero]
    have hshift : z * ∑ k ∈ Finset.range j.1, z ^ k =
        ∑ k ∈ Finset.range j.1, z ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [mul_sub, ← pow_succ', hshift]
    ring

private lemma leftEigenvecC_dot_rightEigenvecC_eq_zero {n : ℕ} (hn : 2 ≤ n) {w z : ℂ}
    (hw : (pseudoGoldenPolyC n).eval w = 0) (hz : (pseudoGoldenPolyC n).eval z = 0)
    (hne : w ≠ z) :
    leftEigenvecC n w ⬝ᵥ rightEigenvecC n z = 0 := by
  have h1 : leftEigenvecC n w ⬝ᵥ (transitionMatrixC n).mulVec (rightEigenvecC n z) =
      z * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z) := by
    rw [transitionMatrixC_mulVec_right hn hz, dotProduct_smul, smul_eq_mul]
  have h2 : (transitionMatrixC n)ᵀ.mulVec (leftEigenvecC n w) ⬝ᵥ rightEigenvecC n z =
      w * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z) := by
    rw [transpose_transitionMatrixC_mulVec_left hn hw, smul_dotProduct, smul_eq_mul]
  have hadj : leftEigenvecC n w ⬝ᵥ (transitionMatrixC n).mulVec (rightEigenvecC n z) =
      (transitionMatrixC n)ᵀ.mulVec (leftEigenvecC n w) ⬝ᵥ rightEigenvecC n z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdiff : (w - z) * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z) = 0 := by
    calc (w - z) * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z)
        = w * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z) -
            z * (leftEigenvecC n w ⬝ᵥ rightEigenvecC n z) := by ring
      _ = (transitionMatrixC n)ᵀ.mulVec (leftEigenvecC n w) ⬝ᵥ rightEigenvecC n z -
            leftEigenvecC n w ⬝ᵥ (transitionMatrixC n).mulVec (rightEigenvecC n z) := by
          rw [h2, h1]
      _ = 0 := sub_eq_zero.mpr hadj.symm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma leftEigenvecC_dot_rightEigenvecC_self (n : ℕ) (z : ℂ) :
    leftEigenvecC n z ⬝ᵥ rightEigenvecC n z =
      (Polynomial.derivative (pseudoGoldenPolyC n)).eval z := by
  dsimp [dotProduct, leftEigenvecC, rightEigenvecC]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    (z ^ r - ∑ k ∈ Finset.range r, z ^ k) * z ^ (n - 1 - r))]
  simp_rw [sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib]
  have hfirst : ∑ r ∈ Finset.range n, z ^ r * z ^ (n - 1 - r) = (n : ℂ) * z ^ (n - 1) := by
    have hterm : ∀ r ∈ Finset.range n, z ^ r * z ^ (n - 1 - r) = z ^ (n - 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← pow_add, show r + (n - 1 - r) = n - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsecond :
      ∑ r ∈ Finset.range n, ∑ k ∈ Finset.range r, z ^ k * z ^ (n - 1 - r) =
        ∑ m ∈ Finset.range (n - 1), ((m + 1 : ℕ) : ℂ) * z ^ m := by
    clear hfirst
    induction n with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ
        (fun r ↦ ∑ k ∈ Finset.range r, z ^ k * z ^ (d + 1 - 1 - r)) d, Nat.add_sub_cancel]
      have hprev :
          ∑ r ∈ Finset.range d, ∑ k ∈ Finset.range r, z ^ k * z ^ (d - r) =
            z * ∑ r ∈ Finset.range d, ∑ k ∈ Finset.range r, z ^ k * z ^ (d - 1 - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : d - r = (d - 1 - r) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hprev, ih, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hshift :
          ∑ m ∈ Finset.range (d - 1), z * (((m + 1 : ℕ) : ℂ) * z ^ m) =
            ∑ m ∈ Finset.range (d - 1), (((m + 1 : ℕ) : ℂ) * z ^ (m + 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hshift]
      rcases d with _ | d'
      · simp
      · simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ' (fun k ↦ z ^ k) d',
          Finset.sum_range_succ' (fun m ↦ ((m + 1 : ℕ) : ℂ) * z ^ m) d',
          pow_zero, Nat.cast_one, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        push_cast
        ring
  rw [hfirst, hsecond]
  rw [pseudoGoldenPolyC_def, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_sum]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X_pow]
  congr 1
  · simp
  · have heval_sum :
        Polynomial.eval z (∑ b ∈ Finset.range n, Polynomial.derivative (Polynomial.X ^ b)) =
          ∑ b ∈ Finset.range n, Polynomial.eval z (Polynomial.derivative (Polynomial.X ^ b)) :=
      map_sum (Polynomial.evalRingHom z) _ _
    rw [heval_sum]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ'
        (fun k ↦ Polynomial.eval z (Polynomial.derivative (Polynomial.X ^ k))) m]
      simp only [pow_zero, Polynomial.derivative_one, Polynomial.eval_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_X_pow]
      simp

private lemma eval_derivative_orderedRoots_ne_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j) ≠ 0 := by
  have hsep := pseudoGoldenPolyC_separable hn
  have hroot := eval_pseudoGoldenPolyC_orderedRoots hn j
  intro hderiv
  obtain ⟨a, b, hab⟩ := hsep
  have heval := congrArg (Polynomial.eval (orderedRoots hn j)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hroot, hderiv,
    mul_zero, add_zero] at heval
  exact zero_ne_one heval

private noncomputable def eigenRightMatrix {n : ℕ} (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ rightEigenvecC n (orderedRoots hn j) i

private noncomputable def eigenLeftInvMatrix {n : ℕ} (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  fun j i ↦ leftEigenvecC n (orderedRoots hn j) i /
    (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)

private lemma eigenLeftInvMatrix_mul_eigenRightMatrix {n : ℕ} (hn : 2 ≤ n) :
    eigenLeftInvMatrix hn * eigenRightMatrix hn = 1 := by
  ext j k
  dsimp [Matrix.mul_apply, eigenLeftInvMatrix, eigenRightMatrix]
  have hsum :
      ∑ i : Fin n,
        leftEigenvecC n (orderedRoots hn j) i /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j) *
        rightEigenvecC n (orderedRoots hn k) i =
      (leftEigenvecC n (orderedRoots hn j) ⬝ᵥ rightEigenvecC n (orderedRoots hn k)) /
        (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  rw [hsum]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.one_apply_eq, leftEigenvecC_dot_rightEigenvecC_self,
      div_self (eval_derivative_orderedRoots_ne_zero hn j)]
  · rw [Matrix.one_apply_ne hjk]
    have hne_root : orderedRoots hn j ≠ orderedRoots hn k :=
      fun h ↦ hjk (orderedRoots_injective hn h)
    rw [leftEigenvecC_dot_rightEigenvecC_eq_zero hn
      (eval_pseudoGoldenPolyC_orderedRoots hn j)
      (eval_pseudoGoldenPolyC_orderedRoots hn k) hne_root, zero_div]

private lemma eigenRightMatrix_mul_eigenLeftInvMatrix {n : ℕ} (hn : 2 ≤ n) :
    eigenRightMatrix hn * eigenLeftInvMatrix hn = 1 :=
  mul_eq_one_comm.mp (eigenLeftInvMatrix_mul_eigenRightMatrix hn)

private lemma transitionMatrixC_pow_mulVec_right {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (pseudoGoldenPolyC n).eval z = 0) (k : ℕ) :
    ((transitionMatrixC n) ^ k).mulVec (rightEigenvecC n z) =
      (z ^ k) • rightEigenvecC n z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      transitionMatrixC_mulVec_right hn hz, smul_smul, ← pow_succ]

private lemma spectral_wordCount_formula {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : n - 1 ≤ m)
    (r : Fin n) :
    ((wordCount n m r.1 : ℝ) : ℂ) =
      ((pseudoGoldenMean n ^ (m + n - 1 - r.1) * (innerVU n)⁻¹ : ℝ) : ℂ) +
      ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        ((leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
            fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)) *
        (orderedRoots hn j) ^ (m - (n - 1)) *
        rightEigenvecC n (orderedRoots hn j) r := by
  have hvec := wordCountVec_eq_pow_mul hn hm
  have hval : (wordCount n m r.1 : ℝ) =
      (((transitionMatrix n) ^ (m - (n - 1))).mulVec (initWordCountVec n)) r :=
    congrFun hvec r
  let wC : Fin n → ℂ := fun i ↦ (initWordCountVec n i : ℂ)
  have hpowC : (((transitionMatrix n) ^ (m - (n - 1))).map Complex.ofReal) =
      (transitionMatrixC n) ^ (m - (n - 1)) := by
    dsimp [transitionMatrixC]
    exact Matrix.map_pow (transitionMatrix n) (algebraMap ℝ ℂ) (m - (n - 1))
  have hvalC : ((wordCount n m r.1 : ℝ) : ℂ) =
      (((transitionMatrixC n) ^ (m - (n - 1))).mulVec wC) r := by
    rw [hval, ← hpowC]
    simp [Matrix.mulVec, dotProduct, wC]
  have hw_decomp : wC =
      ∑ j : Fin n,
        ((leftEigenvecC n (orderedRoots hn j) ⬝ᵥ wC) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)) •
        rightEigenvecC n (orderedRoots hn j) := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.mulVec wC)
      (eigenRightMatrix_mul_eigenLeftInvMatrix hn)
    rw [Matrix.one_mulVec] at h1
    ext i
    have hi := congrFun h1 i
    rw [← hi]
    dsimp [Matrix.mulVec, dotProduct, eigenRightMatrix, eigenLeftInvMatrix, Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot :
        ∑ x : Fin n,
          leftEigenvecC n (orderedRoots hn j) x /
            (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j) * wC x =
        (leftEigenvecC n (orderedRoots hn j) ⬝ᵥ wC) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j) := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rfl
    dsimp [dotProduct] at hdot
    rw [← hdot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hvalC, hw_decomp, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hterm_eq : ∀ j : Fin n,
      ((leftEigenvecC n (orderedRoots hn j) ⬝ᵥ wC) /
        (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)) *
        (((transitionMatrixC n) ^ (m - (n - 1))).mulVec
          (rightEigenvecC n (orderedRoots hn j))) r =
      ((leftEigenvecC n (orderedRoots hn j) ⬝ᵥ wC) /
        (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)) *
        (orderedRoots hn j) ^ (m - (n - 1)) *
        rightEigenvecC n (orderedRoots hn j) r := by
    intro j
    rw [transitionMatrixC_pow_mulVec_right hn (eval_pseudoGoldenPolyC_orderedRoots hn j)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  congr 1
  have h0 : orderedRoots hn ⟨0, by omega⟩ = (pseudoGoldenMean n : ℂ) := orderedRoots_zero_eq hn
  rw [h0]
  have hleft0 : leftEigenvecC n (pseudoGoldenMean n : ℂ) ⬝ᵥ wC =
      ((leftEigenvec n ⬝ᵥ initWordCountVec n : ℝ) : ℂ) := by
    dsimp [dotProduct, leftEigenvecC, leftEigenvec, wC]
    push_cast
    rfl
  have hderiv0 :
      (Polynomial.derivative (pseudoGoldenPolyC n)).eval (pseudoGoldenMean n : ℂ) =
        ((innerVU n : ℝ) : ℂ) := by
    rw [← leftEigenvecC_dot_rightEigenvecC_self, ← leftEigenvec_dot_rightEigenvec]
    dsimp [dotProduct, leftEigenvecC, rightEigenvecC, leftEigenvec, rightEigenvec]
    push_cast
    rfl
  rw [hleft0, leftEigenvec_dot_initWordCountVec hn, hderiv0]
  dsimp [rightEigenvecC]
  push_cast
  have hexp : n - 1 + (m - (n - 1)) + (n - 1 - r.1) = m + n - 1 - r.1 := by omega
  calc ((pseudoGoldenMean n : ℂ) ^ (n - 1) / (innerVU n : ℂ)) *
        (pseudoGoldenMean n : ℂ) ^ (m - (n - 1)) *
        (pseudoGoldenMean n : ℂ) ^ (n - 1 - r.1)
      = ((pseudoGoldenMean n : ℂ) ^ (n - 1) * (pseudoGoldenMean n : ℂ) ^ (m - (n - 1)) *
          (pseudoGoldenMean n : ℂ) ^ (n - 1 - r.1)) * ((innerVU n : ℂ))⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ = (pseudoGoldenMean n : ℂ) ^ (n - 1 + (m - (n - 1)) + (n - 1 - r.1)) *
          ((innerVU n : ℂ))⁻¹ := by
        rw [← pow_add, ← pow_add]
    _ = (pseudoGoldenMean n : ℂ) ^ (m + n - 1 - r.1) * ((innerVU n : ℂ))⁻¹ := by
        rw [hexp]

/-- Uniform error constant $C_n \ge 0$ for the spectral asymptotic of $N_r(m)$ in Lemma 4.2. -/
noncomputable def wordCountErrorConst {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
    ‖(leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
        fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
      (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)‖ *
    (secondRootModulus hn)⁻¹ ^ (n - 1)

lemma wordCountErrorConst_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ wordCountErrorConst hn :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _)
      (pow_nonneg (inv_nonneg.mpr (secondRootModulus_pos hn).le) _)

/-- Lemma 4.2: for all $m \ge n - 1$ and $0 \le r < n$,
$|N_r(m) - \beta^{m + n - 1 - r} \langle v, u \rangle^{-1}| \le C_n |\lambda_2|^m$, where
$C_n = \mathrm{wordCountErrorConst}\ hn$ is independent of $m$ and $r$. -/
theorem wordCount_asymptotic {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : n - 1 ≤ m) (r : Fin n) :
    |(wordCount n m r.1 : ℝ) - pseudoGoldenMean n ^ (m + n - 1 - r.1) * (innerVU n)⁻¹| ≤
      wordCountErrorConst hn * secondRootModulus hn ^ m := by
  have hsp := spectral_wordCount_formula hn hm r
  have hdiff :
      (((wordCount n m r.1 : ℝ) - pseudoGoldenMean n ^ (m + n - 1 - r.1) * (innerVU n)⁻¹ : ℝ) : ℂ) =
      ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
        ((leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
            fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)) *
        (orderedRoots hn j) ^ (m - (n - 1)) *
        rightEigenvecC n (orderedRoots hn j) r := by
    rw [Complex.ofReal_sub, hsp]
    ring
  have hnorm_eq :
      |(wordCount n m r.1 : ℝ) - pseudoGoldenMean n ^ (m + n - 1 - r.1) * (innerVU n)⁻¹| =
      ‖(((wordCount n m r.1 : ℝ) -
          pseudoGoldenMean n ^ (m + n - 1 - r.1) * (innerVU n)⁻¹ : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hdiff]
  refine (norm_sum_le _ _).trans ?_
  rw [wordCountErrorConst, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_erase] at hj
  have hj_ge1 : (⟨1, hn⟩ : Fin n) ≤ j := by
    rw [Fin.le_def]
    have hne0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    dsimp
    omega
  have hnorm_le_l2 : ‖orderedRoots hn j‖ ≤ secondRootModulus hn :=
    orderedRoots_norm_anti hn hj_ge1
  have hnorm_lt1 : ‖orderedRoots hn j‖ < 1 := orderedRoots_norm_lt_one hn hj.1
  have hl2_pos : 0 < secondRootModulus hn := secondRootModulus_pos hn
  have hright_le1 : ‖rightEigenvecC n (orderedRoots hn j) r‖ ≤ 1 := by
    dsimp [rightEigenvecC]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hnorm_lt1.le
  have hpow_le : ‖orderedRoots hn j‖ ^ (m - (n - 1)) ≤
      (secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ m := by
    calc ‖orderedRoots hn j‖ ^ (m - (n - 1))
        ≤ secondRootModulus hn ^ (m - (n - 1)) :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le_l2 _
      _ = (secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ m := by
          have hsub : m - (n - 1) + (n - 1) = m := Nat.sub_add_cancel hm
          calc secondRootModulus hn ^ (m - (n - 1))
              = ((secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ (n - 1)) *
                  secondRootModulus hn ^ (m - (n - 1)) := by
                rw [← mul_pow, inv_mul_cancel₀ hl2_pos.ne', one_pow, one_mul]
            _ = (secondRootModulus hn)⁻¹ ^ (n - 1) *
                  secondRootModulus hn ^ (m - (n - 1) + (n - 1)) := by
                rw [pow_add]; ring
            _ = (secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ m := by
                rw [hsub]
  simp only [norm_mul, norm_pow]
  calc ‖(leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
          fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
        (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)‖ *
        ‖orderedRoots hn j‖ ^ (m - (n - 1)) *
        ‖rightEigenvecC n (orderedRoots hn j) r‖
      ≤ ‖(leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
            fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)‖ *
        ((secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ m) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)) hright_le1
          (norm_nonneg _) (mul_nonneg (norm_nonneg _)
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hl2_pos.le) _) (pow_nonneg hl2_pos.le _)))
    _ = ‖(leftEigenvecC n (orderedRoots hn j) ⬝ᵥ
            fun i : Fin n ↦ (initWordCountVec n i : ℂ)) /
          (Polynomial.derivative (pseudoGoldenPolyC n)).eval (orderedRoots hn j)‖ *
        (secondRootModulus hn)⁻¹ ^ (n - 1) * secondRootModulus hn ^ m := by ring

end Papers.arxiv_2404_08387
