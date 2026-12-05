module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v1),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.RGFDecomposition
public import Papers.arxiv_2401_01687.WordPeakSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Non-Symmetric-Peak Set-Partition Generating Series, Lemma 2, and Corollary 2

Formalizes Section 3.1 of Walaa Asakly and Noor Kezil, *Counting symmetric and non-symmetric peaks
in a set partition* (`arXiv:2401.01687v1`, `main.tex`, lines 195–262):

- **Exact generating series $\mathrm{NSP}_k(x, q)$**: `nonSymPeakPartitionSeries`, last-letter
  refinement `nonSymPeakPartitionLastSeries`, initial values $\mathrm{NSP}_0 = 1$,
  $\mathrm{NSP}_1 = x / (1 - x)$, $\mathrm{NSP}_2 = x^2 / ((1 - x)(1 - 2 x))$, and the exact
  rational last-letter and summed recurrences (`nonSymPeakPartitionLastSeries_succ`,
  `nonSymPeakPartitionSeries_succ`) repairing Theorem 2 for all $q$.
- **Paper's formula and first-order agreement**: `paperNonSymPeakPartitionSeries`, exact
  $k \in \{0, 1, 2\}$ agreement, shared $q = 1$ specialization $\mathrm{NSP}_k(x, 1) =
  \sum_{n \ge k} S_{n, k} x^n$, and exact agreement of $\frac{\partial}{\partial q}\big|_{q = 1}$
  for all $k$.
- **Lemma 2 and Corollary 2**: proved unconditionally for all
  $n, k \in \mathbb{N}$ over arbitrary commutative rings and specialized to fields and `ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset PowerSeries

private lemma smul_eq_C_mul_nsp {A : Type*} [CommRing A] (r : A) (φ : A⟦X⟧) :
    r • φ = C r * φ := by
  ext n
  simp [coeff_C_mul]

private lemma invOfUnit_sq_mul_invOfUnit_invOfUnit_nsp {A : Type*} [CommRing A] {u : A⟦X⟧}
    (hu : constantCoeff u = 1) :
    invOfUnit u 1 ^ 2 * invOfUnit (invOfUnit u 1) 1 = invOfUnit u 1 := by
  have hu' : constantCoeff u = (1 : Aˣ) := by simpa using hu
  have hiu : constantCoeff (invOfUnit u 1) = (1 : Aˣ) := by simp
  have h2 : invOfUnit u 1 * invOfUnit (invOfUnit u 1) 1 = 1 := mul_invOfUnit _ 1 hiu
  calc invOfUnit u 1 ^ 2 * invOfUnit (invOfUnit u 1) 1
      = invOfUnit u 1 * (invOfUnit u 1 * invOfUnit (invOfUnit u 1) 1) := by ring
    _ = invOfUnit u 1 := by rw [h2, mul_one]

private lemma sum_Icc_three_sub_two (k : ℕ) :
    (∑ m ∈ Icc 3 k, (m - 2)) = (k - 1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · simp
      · simp
    · have hsplit : Icc 3 (k + 1) = insert (k + 1) (Icc 3 k) := by
        ext m
        simp only [mem_Icc, mem_insert]
        omega
      have hnotmem : k + 1 ∉ Icc 3 k := by
        simp only [mem_Icc]
        omega
      have hsub1 : k + 1 - 2 = k - 1 := by omega
      have hsub2 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsplit, sum_insert hnotmem, ih, hsub1, hsub2, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]

/-! ### 1. Exact $\mathrm{NSP}_k(x, q)$, last-letter refinement, and paper's formula -/

section SeriesDefs
variable (R : Type*) [CommRing R]

/-- Ordinary generating function $\mathrm{NSP}_k(X, q) = \sum_{n \ge k} X^n
\sum_{\pi \in P_{n, k}} q^{\mathrm{nsp}(\pi)}$ (`main.tex`, line 201). -/
noncomputable def nonSymPeakPartitionSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ nonSymPeakCount P

/-- Definitional unfolding of `nonSymPeakPartitionSeries`. -/
theorem nonSymPeakPartitionSeries_def (k : ℕ) :
    nonSymPeakPartitionSeries R k =
      mk fun n ↦ ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ nonSymPeakCount P :=
  rfl

@[simp, grind =] theorem coeff_nonSymPeakPartitionSeries (k n : ℕ) :
    coeff n (nonSymPeakPartitionSeries R k) =
      ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ nonSymPeakCount P := by
  rw [nonSymPeakPartitionSeries_def, coeff_mk]

/-- Equivalent RGF formulation of `nonSymPeakPartitionSeries`. -/
theorem nonSymPeakPartitionSeries_eq_mk_rgfFinset (k : ℕ) :
    nonSymPeakPartitionSeries R k =
      mk fun n ↦ ∑ w ∈ rgfFinset n k, (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_nonSymPeakPartitionSeries, coeff_mk]
  exact sum_setPartitionsIcc_nonSymPeakCount n k (fun s ↦ (Polynomial.X : Polynomial R) ^ s)

/-- Coefficients `[X^n] NSP_k(X, q)` vanish for `n < k`, matching $\sum_{n \ge k}$
(`main.tex:201`). -/
theorem coeff_nonSymPeakPartitionSeries_of_lt {k n : ℕ} (hnk : n < k) :
    coeff n (nonSymPeakPartitionSeries R k) = 0 := by
  rw [coeff_nonSymPeakPartitionSeries]
  have hemp : setPartitionsIcc n k = ∅ := by
    rw [← card_eq_zero, card_setPartitionsIcc]
    exact Nat.stirlingSecond_eq_zero_of_lt hnk
  simp [hemp]

/-- Last-letter-refined generating series of RGFs in `rgfFinset n k` ending with letter `a`,
weighted by non-symmetric peaks. -/
noncomputable def nonSymPeakPartitionLastSeries (k : ℕ) (a : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ (rgfFinset n k).filter (fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩ = a),
        (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w
    else 0

/-- Summing `nonSymPeakPartitionLastSeries R k a` over `a` recovers
`nonSymPeakPartitionSeries R k` whenever `1 ≤ k`. -/
theorem sum_nonSymPeakPartitionLastSeries (k : ℕ) (hk : 1 ≤ k) :
    (∑ a : Fin k, nonSymPeakPartitionLastSeries R k a) = nonSymPeakPartitionSeries R k := by
  rw [nonSymPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sum, coeff_mk]
  simp only [nonSymPeakPartitionLastSeries, coeff_mk]
  split_ifs with hn
  · exact sum_fiberwise_of_maps_to
      (s := rgfFinset n k)
      (g := fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩) (t := univ) (fun _ _ ↦ mem_univ _)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w)
  · have hemp : rgfFinset n k = ∅ := by
      ext w
      simp only [mem_rgfFinset, notMem_empty, iff_false]
      intro hw
      exact hn (one_le_length_of_isRestrictedGrowth hw hk)
    simp [hemp]

/-- The paper's Theorem 2 generating series
$X^k (\prod_{i = 1}^k \widetilde{W}_i(X, q)) \prod_{j = 3}^k ((j - 2) X q + 1 - (j - 2) X)$
(`main.tex`, lines 206–207). -/
noncomputable def paperNonSymPeakPartitionSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  X ^ k * (∏ i ∈ Icc 1 k, paperWordNonSymPeakSeries R i) *
    ∏ j ∈ Icc 3 k, (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
      ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)

/-- Definitional unfolding of `paperNonSymPeakPartitionSeries`. -/
theorem paperNonSymPeakPartitionSeries_def (k : ℕ) :
    paperNonSymPeakPartitionSeries R k =
      X ^ k * (∏ i ∈ Icc 1 k, paperWordNonSymPeakSeries R i) *
        ∏ j ∈ Icc 3 k, (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
          ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X) := rfl

/-- Step recurrence for `paperNonSymPeakPartitionSeries` when `2 ≤ k` (`main.tex`, line 226). -/
theorem paperNonSymPeakPartitionSeries_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    paperNonSymPeakPartitionSeries R (k + 1) =
      X * paperNonSymPeakPartitionSeries R k * paperWordNonSymPeakSeries R (k + 1) *
        (((k - 1 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
          ((k - 1 : ℕ) : (Polynomial R)⟦X⟧) * X) := by
  rw [paperNonSymPeakPartitionSeries_def, paperNonSymPeakPartitionSeries_def]
  have hprod1 : (∏ i ∈ Icc 1 (k + 1), paperWordNonSymPeakSeries R i) =
      (∏ i ∈ Icc 1 k, paperWordNonSymPeakSeries R i) * paperWordNonSymPeakSeries R (k + 1) := by
    have hset1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset1, prod_insert (by simp), mul_comm]
  have hprod2 : (∏ j ∈ Icc 3 (k + 1), (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
        ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)) =
      (∏ j ∈ Icc 3 k, (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
        ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)) *
        (((k - 1 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
          ((k - 1 : ℕ) : (Polynomial R)⟦X⟧) * X) := by
    have hset2 : Icc 3 (k + 1) = insert (k + 1) (Icc 3 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hsub : k + 1 - 2 = k - 1 := by omega
    rw [hset2, prod_insert (by simp), mul_comm, hsub]
  rw [pow_succ, hprod1, hprod2]
  ring

/-! ### 2. Initial conditions ($k \le 2$) and Sharp Repaired Theorem 2 -/

/-- Initial condition $\mathrm{NSP}_0(X, q) = 1$ (`main.tex`, line 228). -/
@[simp, grind =] theorem nonSymPeakPartitionSeries_zero : nonSymPeakPartitionSeries R 0 = 1 := by
  rw [nonSymPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mk]
  cases n with
  | zero =>
    have hrgf : rgfFinset 0 0 = univ := by
      ext w
      simp only [mem_rgfFinset, mem_univ, iff_true, isRestrictedGrowth_iff]
      exact ⟨fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩
    have h0 : ∀ w : Fin 0 → Fin 0, wordNonSymPeakCount w = 0 :=
      fun _ ↦ by simp [wordNonSymPeakCount_def]
    simp [hrgf, h0]
  | succ m =>
    have hemp : IsEmpty (Fin (m + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp [rgfFinset_def]

@[simp, grind =] theorem paperNonSymPeakPartitionSeries_zero :
    paperNonSymPeakPartitionSeries R 0 = 1 := by
  simp [paperNonSymPeakPartitionSeries_def]

/-- Exact agreement of Theorem 2 at $k = 0$. -/
theorem paperNonSymPeakPartitionSeries_zero_eq :
    paperNonSymPeakPartitionSeries R 0 = nonSymPeakPartitionSeries R 0 := by simp

/-- Initial condition $\mathrm{NSP}_1(X, q) = X (1 - X)^{-1}$ (`main.tex`, line 228). -/
theorem nonSymPeakPartitionSeries_one :
    nonSymPeakPartitionSeries R 1 = X * invOfUnit (1 - X) 1 := by
  rw [nonSymPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mk]
  cases n with
  | zero =>
    have hemp : rgfFinset 0 1 = ∅ := by
      ext w
      simp only [mem_rgfFinset, notMem_empty, iff_false]
      intro hw
      exact Nat.not_succ_le_zero 0 (one_le_length_of_isRestrictedGrowth hw le_rfl)
    simp [hemp]
  | succ m =>
    rw [coeff_succ_X_mul, show (1 : (Polynomial R)⟦X⟧) - X = 1 - C 1 * X by simp,
      coeff_invOfUnit_one_sub_C_mul_X, one_pow]
    have hrgf : rgfFinset (m + 1) 1 = univ := by
      ext w
      simp only [mem_rgfFinset, mem_univ, iff_true, isRestrictedGrowth_iff]
      refine ⟨fun a ↦ ⟨0, Subsingleton.elim _ _⟩, fun i a ha ↦ ?_⟩
      exact absurd (Subsingleton.elim a (w i)) ha.ne
    have h0 : ∀ w : Fin (m + 1) → Fin 1, wordNonSymPeakCount w = 0 := fun w ↦ by
      rw [wordNonSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
      rintro i _ ⟨hi, hlt, -⟩
      exact absurd (Subsingleton.elim (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩)) hlt.ne
    simp [hrgf, h0]

/-- Exact agreement of Theorem 2 at $k = 1$. -/
theorem paperNonSymPeakPartitionSeries_one_eq :
    paperNonSymPeakPartitionSeries R 1 = nonSymPeakPartitionSeries R 1 := by
  rw [paperNonSymPeakPartitionSeries_def, nonSymPeakPartitionSeries_one]
  simp [paperWordNonSymPeakSeries_one]

/-- Initial condition $\mathrm{NSP}_2(X, q) = X^2 (1 - X)^{-1} (1 - 2 X)^{-1}$
(`main.tex`, line 228). -/
theorem nonSymPeakPartitionSeries_two :
    nonSymPeakPartitionSeries R 2 = X ^ 2 * invOfUnit (1 - X) 1 * invOfUnit (1 - 2 * X) 1 := by
  have h0_peaks : ∀ (n : ℕ) (w : Fin n → Fin 2), wordNonSymPeakCount w = 0 := fun n w ↦ by
    rw [wordNonSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨hi, h1, h2, hne⟩
    have hv1 : (w ⟨i, by omega⟩).val < (w ⟨i + 1, by omega⟩).val := h1
    have hv2 : (w ⟨i + 2, hi⟩).val < (w ⟨i + 1, by omega⟩).val := h2
    have hb : (w ⟨i + 1, by omega⟩).val < 2 := (w ⟨i + 1, by omega⟩).isLt
    exact hne (Fin.ext (by omega))
  have hstirl := stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit (Polynomial R) 2
  have hprod2 : (∏ j ∈ Icc (1 : ℕ) 2, invOfUnit (1 - C (j : Polynomial R) * X) 1) =
      invOfUnit (1 - X) 1 * invOfUnit (1 - 2 * X) 1 := by
    rw [show Icc (1 : ℕ) 2 = {1, 2} by decide, prod_pair (by decide)]
    simp [map_ofNat]
  rw [hprod2, ← mul_assoc] at hstirl
  rw [← hstirl, nonSymPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mk, coeff_stirlingSecondSeries]
  simp [h0_peaks, card_rgfFinset]

/-- Exact agreement of Theorem 2 at $k = 2$. -/
theorem paperNonSymPeakPartitionSeries_two_eq :
    paperNonSymPeakPartitionSeries R 2 = nonSymPeakPartitionSeries R 2 := by
  rw [paperNonSymPeakPartitionSeries_def, nonSymPeakPartitionSeries_two]
  have hempty : Icc 3 2 = ∅ := by decide
  have hpair : Icc 1 2 = {1, 2} := by decide
  rw [hempty, prod_empty, mul_one, hpair, prod_pair (by decide),
    paperWordNonSymPeakSeries_one, paperWordNonSymPeakSeries_two, mul_assoc]

private lemma sum_concatRGF_nonSym_zero {N d k : ℕ} (hd : d = 0) (c : Fin (k + 1)) :
    (∑ w' ∈ rgfFinset N k, ∑ ω : Fin d → Fin (k + 1),
      if concatRGF w' ω (⟨N, by omega⟩ : Fin (N + 1 + d)) = c then
        (Polynomial.X : Polynomial R) ^
          wordNonSymPeakCount (fun i : Fin (N + 1) ↦ concatRGF w' ω (i.cast (by omega)))
      else 0) =
    if c = Fin.last k then
      ∑ w' ∈ rgfFinset N k, (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w'
    else 0 := by
  subst hd
  simp only [concatRGF_mid, wordNonSymPeakCount_comp_cast, wordNonSymPeakCount_concatRGF_empty]
  by_cases hc : c = Fin.last k
  · subst hc
    simp only [↓reduceIte]
    refine sum_congr rfl fun w' _ ↦ ?_
    simp
  · have hne : Fin.last k ≠ c := Ne.symm hc
    simp [hc, hne]

/-- Exact rational recurrence for the last-letter-refined non-symmetric-peak series when `1 ≤ k`
(repaired form of Theorem 2 at the last-letter level). -/
theorem nonSymPeakPartitionLastSeries_succ (k : ℕ) (hk : 1 ≤ k) (c : Fin (k + 1)) :
    nonSymPeakPartitionLastSeries R (k + 1) c =
      (if c = Fin.last k then X * nonSymPeakPartitionSeries R k else 0) +
        X * ∑ a : Fin k, nonSymPeakPartitionLastSeries R k a *
          ((∑ b : Fin (k + 1), wordNonSymPeakSeriesFromTo R (k + 1) b c) +
            (qVar R - 1) *
              ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFromTo R (k + 1) b'.castSucc c) := by
  have hlin : ∀ a : Fin k,
      (∑ b : Fin (k + 1), wordNonSymPeakSeriesFromTo R (k + 1) b c) +
          (qVar R - 1) *
            ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFromTo R (k + 1) b'.castSucc c =
        ∑ b : Fin (k + 1),
          C (if b < Fin.last k ∧ b ≠ a.castSucc then Polynomial.X else 1) *
            wordNonSymPeakSeriesFromTo R (k + 1) b c := fun a ↦ by
    have herase : (∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFromTo R (k + 1) b'.castSucc c) =
        ∑ b : Fin (k + 1),
          if b < Fin.last k ∧ b ≠ a.castSucc then
            wordNonSymPeakSeriesFromTo R (k + 1) b c
          else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [lt_irrefl, false_and, ↓reduceIte, add_zero, Fin.castSucc_lt_last, true_and,
        ne_eq, Fin.castSucc_inj]
      rw [← sum_filter]
      congr 1
      ext b'
      simp
    rw [herase, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with hcond
    · rw [qVar_def]
      ring
    · simp
  simp_rw [hlin]
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp only [nonSymPeakPartitionLastSeries, coeff_mk, show ¬ 1 ≤ 0 by omega, ↓reduceDIte,
      map_add, coeff_zero_X_mul, add_zero]
    split_ifs
    · simp
    · rw [map_zero]
  | succ N =>
    have hn : 1 ≤ N + 1 := Nat.succ_pos N
    rw [map_add, coeff_succ_X_mul, map_sum]
    have hterm1 : coeff (N + 1) (if c = Fin.last k then X * nonSymPeakPartitionSeries R k else 0) =
        if c = Fin.last k then ∑ w' ∈ rgfFinset N k, (Polynomial.X : Polynomial R) ^
          wordNonSymPeakCount w' else 0 := by
      split_ifs with hc
      · rw [coeff_succ_X_mul, nonSymPeakPartitionSeries_eq_mk_rgfFinset, coeff_mk]
      · rw [map_zero]
    rw [hterm1]
    conv_lhs =>
      simp only [nonSymPeakPartitionLastSeries, coeff_mk, hn, ↓reduceDIte, Nat.add_sub_cancel]
    have hfilter_sum :
        (∑ w ∈ (rgfFinset (N + 1) (k + 1)).filter (fun w ↦ w ⟨N, by omega⟩ = c),
          (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w) =
        ∑ w ∈ rgfFinset (N + 1) (k + 1),
          if w ⟨N, by omega⟩ = c then
            (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w
          else 0 :=
      by rw [← sum_filter]
    rw [hfilter_sum, sum_rgfFinset_succ (N + 1) k, Fin.sum_univ_castSucc,
      add_comm (∑ i : Fin N, _)]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.cast_mk]
    rw [sum_concatRGF_nonSym_zero R (by omega : N + 1 - 1 - N = 0) c]
    congr 1
    have hconv : (∑ a : Fin k, coeff N (nonSymPeakPartitionLastSeries R k a *
          ∑ b : Fin (k + 1),
            C (if b < Fin.last k ∧ b ≠ a.castSucc then Polynomial.X else 1) *
              wordNonSymPeakSeriesFromTo R (k + 1) b c)) =
        ∑ m : Fin N, ∑ a : Fin k,
          coeff m.val (nonSymPeakPartitionLastSeries R k a) *
            coeff (N - m.val) (∑ b : Fin (k + 1),
              C (if b < Fin.last k ∧ b ≠ a.castSucc then Polynomial.X else 1) *
                wordNonSymPeakSeriesFromTo R (k + 1) b c) := by
      simp_rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [sum_comm]
      simp_rw [Finset.sum_range_succ]
      have hlast0 : ∀ a : Fin k,
          coeff 0 (∑ b : Fin (k + 1),
            C (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
              wordNonSymPeakSeriesFromTo R (k + 1) b c) = 0 := fun a ↦ by
        rw [map_sum]
        refine sum_eq_zero fun b _ ↦ ?_
        rw [coeff_C_mul, wordNonSymPeakSeriesFromTo_def, coeff_mk]
        simp
      simp only [Nat.sub_self, hlast0, mul_zero, sum_const_zero, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hconv]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hm0 : m.val = 0
    · have hemp : rgfFinset m.val k = ∅ := by
        ext w'
        simp only [mem_rgfFinset, notMem_empty, iff_false]
        intro hw'
        have := one_le_length_of_isRestrictedGrowth hw' hk
        omega
      simp [hemp, nonSymPeakPartitionLastSeries, hm0]
    · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
      have hr1 : 1 ≤ N - m.val := by
        have := m.isLt
        omega
      simp only [nonSymPeakPartitionLastSeries, coeff_mk, hm1, ↓reduceDIte, map_sum, coeff_C_mul,
        wordNonSymPeakSeriesFromTo_def, hr1]
      have hdist_b : ∀ (a : Fin k) (b : Fin (k + 1)),
          (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
            (∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω) =
          ∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
              ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
            (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
              (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω := fun _ _ ↦ mul_sum _ _ _
      simp_rw [hdist_b]
      have hcollapse_b : ∀ a : Fin k,
          (∑ b : Fin (k + 1),
            ∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω) =
          ∑ ω : Fin (N - m.val) → Fin (k + 1),
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (Polynomial.X : Polynomial R) ^
                (wordNonSymPeakCount ω +
                  if ω ⟨0, hr1⟩ < Fin.last k ∧ ω ⟨0, hr1⟩ ≠ a.castSucc then 1 else 0)
            else 0 := fun a ↦ by
        have hfb : ∀ b : Fin (k + 1),
            (∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω) =
            ∑ ω : Fin (N - m.val) → Fin (k + 1),
              if ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c then
                (if b < Fin.last k ∧ b ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                  (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω
              else 0 := fun _ ↦ by rw [← sum_filter]
        simp_rw [hfb]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ ↦ ?_
        have hsingle : (∑ x : Fin (k + 1),
            if ω ⟨0, hr1⟩ = x ∧ ω ⟨N - m.val - 1, by omega⟩ = c then
              (if x < Fin.last k ∧ x ≠ a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω
            else 0) =
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (if ω ⟨0, hr1⟩ < Fin.last k ∧ ω ⟨0, hr1⟩ ≠ a.castSucc then
                (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount ω
            else 0 := by
          rw [sum_eq_single (ω ⟨0, hr1⟩)]
          · simp
          · intro b _ hb
            simp [hb.symm]
          · simp
        rw [hsingle]
        split_ifs with hc hba
        · rw [pow_add, pow_one, mul_comm]
        · rw [add_zero, one_mul]
        · rfl
      simp_rw [hcollapse_b, sum_mul]
      have hfilter_a : ∀ a : Fin k,
          (∑ w' ∈ (rgfFinset m.val k).filter (fun w' ↦ w' ⟨m.val - 1, by omega⟩ = a),
            (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w' *
              ∑ ω : Fin (N - m.val) → Fin (k + 1),
                if ω ⟨N - m.val - 1, by omega⟩ = c then
                  (Polynomial.X : Polynomial R) ^
                    (wordNonSymPeakCount ω +
                      if ω ⟨0, hr1⟩ < Fin.last k ∧ ω ⟨0, hr1⟩ ≠ a.castSucc then 1 else 0)
                else 0) =
          ∑ w' ∈ rgfFinset m.val k,
            if w' ⟨m.val - 1, by omega⟩ = a then
              (Polynomial.X : Polynomial R) ^ wordNonSymPeakCount w' *
                ∑ ω : Fin (N - m.val) → Fin (k + 1),
                  if ω ⟨N - m.val - 1, by omega⟩ = c then
                    (Polynomial.X : Polynomial R) ^
                      (wordNonSymPeakCount ω +
                        if ω ⟨0, hr1⟩ < Fin.last k ∧ ω ⟨0, hr1⟩ ≠ a.castSucc then 1 else 0)
                  else 0
            else 0 := fun a ↦ by
          set Sω := ∑ ω : Fin (N - m.val) → Fin (k + 1),
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (Polynomial.X : Polynomial R) ^
                (wordNonSymPeakCount ω +
                  if ω ⟨0, hr1⟩ < Fin.last k ∧ ω ⟨0, hr1⟩ ≠ a.castSucc then 1 else 0)
            else 0
          rw [← sum_filter]
      simp_rw [hfilter_a]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun w' _ ↦ ?_
      rw [sum_eq_single (w' ⟨m.val - 1, by omega⟩)
        (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      simp only [↓reduceIte, mul_sum, mul_ite, mul_zero]
      refine sum_congr rfl fun ω _ ↦ ?_
      have hlast_eq : concatRGF w' ω (⟨N, by omega⟩ : Fin (m.val + 1 + (N - m.val))) =
          ω ⟨N - m.val - 1, by omega⟩ := by
        rw [concatRGF_of_gt w' ω (show m.val < N by exact m.isLt)]
        rfl
      rw [hlast_eq, wordNonSymPeakCount_comp_cast, wordNonSymPeakCount_concatRGF]
      have hr1' : 1 ≤ N + 1 - 1 - m.val := hr1
      simp only [hm1, hr1', and_self, ↓reduceDIte]
      by_cases hc : ω ⟨N - m.val - 1, by omega⟩ = c
      · simp only [hc, ↓reduceIte, ← pow_add, add_assoc]
      · simp only [hc, ↓reduceIte]

/-- Exact summed recurrence for $\mathrm{NSP}_{k + 1}(X, q)$ when `1 ≤ k` (Sharp Repaired
Theorem 2). -/
theorem nonSymPeakPartitionSeries_succ (k : ℕ) (hk : 1 ≤ k) :
    nonSymPeakPartitionSeries R (k + 1) =
      X * ∑ a : Fin k, nonSymPeakPartitionLastSeries R k a *
        (wordNonSymPeakSeries R (k + 1) +
          (qVar R - 1) * ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFrom R (k + 1) b'.castSucc) := by
  rw [← sum_nonSymPeakPartitionLastSeries R (k + 1) (by omega)]
  simp_rw [nonSymPeakPartitionLastSeries_succ R k hk, sum_add_distrib, sum_ite_eq', ← mul_sum]
  simp only [mem_univ, ↓reduceIte]
  rw [← sum_nonSymPeakPartitionLastSeries R k hk]
  have hswap : (∑ c : Fin (k + 1), ∑ a : Fin k, nonSymPeakPartitionLastSeries R k a *
        ((∑ b : Fin (k + 1), wordNonSymPeakSeriesFromTo R (k + 1) b c) +
          (qVar R - 1) *
            ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFromTo R (k + 1) b'.castSucc c)) =
      ∑ a : Fin k, nonSymPeakPartitionLastSeries R k a *
        ((∑ b : Fin (k + 1), wordNonSymPeakSeriesFrom R (k + 1) b) +
          (qVar R - 1) * ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFrom R (k + 1) b'.castSucc) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    congr 2
    · rw [sum_comm]
      simp_rw [sum_wordNonSymPeakSeriesFromTo]
    · rw [sum_comm]
      simp_rw [sum_wordNonSymPeakSeriesFromTo]
  rw [hswap, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← one_add_sum_wordNonSymPeakSeriesFrom R (k + 1)]
  ring

/-! ### 3. $q = 1$ specialization, derivative agreement, Lemma 2, and Corollary 2 -/

/-- Specializing $\mathrm{NSP}_k(X, q)$ at $q = 1$ yields `stirlingSecondSeries R k`
(`main.tex`, line 232). -/
@[simp, grind =] theorem evalQOne_nonSymPeakPartitionSeries (k : ℕ) :
    evalQOne (nonSymPeakPartitionSeries R k) = stirlingSecondSeries R k := by
  ext n
  rw [nonSymPeakPartitionSeries_def,
    coeff_evalQOne_mk_sum_X_pow (fun m ↦ setPartitionsIcc m k) (fun _ P ↦ nonSymPeakCount P) n,
    card_setPartitionsIcc, coeff_stirlingSecondSeries]

/-- Specializing `paperNonSymPeakPartitionSeries` at $q = 1$ also yields `stirlingSecondSeries R k`
(`main.tex`, line 232). -/
@[simp, grind =] theorem evalQOne_paperNonSymPeakPartitionSeries (k : ℕ) :
    evalQOne (paperNonSymPeakPartitionSeries R k) = stirlingSecondSeries R k := by
  rw [paperNonSymPeakPartitionSeries_def, map_mul, map_mul, map_pow, evalQOne_X, map_prod, map_prod]
  have h1 : (∏ j ∈ Icc 3 k, evalQOne (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
      ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)) = 1 :=
    prod_eq_one fun j _ ↦ by simp
  rw [h1, mul_one, stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]
  congr 1
  exact prod_congr rfl fun i _ ↦ evalQOne_paperWordNonSymPeakSeries R i

/-- Rational-product form $\mathrm{NSP}_k(X, 1) = X^k \prod_{j = 1}^k (1 - j X)^{-1}$
(`main.tex`, line 232). -/
theorem evalQOne_nonSymPeakPartitionSeries_eq_prod_invOfUnit (k : ℕ) :
    evalQOne (nonSymPeakPartitionSeries R k) =
      X ^ k * ∏ j ∈ Icc 1 k, invOfUnit (1 - C (j : R) * X) 1 := by
  rw [evalQOne_nonSymPeakPartitionSeries, stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]

/-- Exact agreement of $\frac{\partial}{\partial q}\big|_{q = 1}$ between the true generating series
$\mathrm{NSP}_k(X, q)$ and `paperNonSymPeakPartitionSeries` for every $k \in \mathbb{N}$. -/
theorem partialDerivQAtOne_nonSymPeakPartitionSeries_eq_paper (k : ℕ) :
    partialDerivQAtOne (nonSymPeakPartitionSeries R k) =
      partialDerivQAtOne (paperNonSymPeakPartitionSeries R k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | k'
    · rw [paperNonSymPeakPartitionSeries_one_eq]
    · rw [paperNonSymPeakPartitionSeries_two_eq]
    · have hk1 : 1 ≤ k' + 2 := by omega
      have hk2 : 2 ≤ k' + 2 := by omega
      have hexact : nonSymPeakPartitionSeries R (k' + 3) =
          X * nonSymPeakPartitionSeries R (k' + 2) * wordNonSymPeakSeries R (k' + 3) +
            (qVar R - 1) * (X * ∑ a : Fin (k' + 2),
              nonSymPeakPartitionLastSeries R (k' + 2) a *
                ∑ b' ∈ univ.erase a, wordNonSymPeakSeriesFrom R (k' + 3) b'.castSucc) := by
        rw [nonSymPeakPartitionSeries_succ R (k' + 2) hk1,
          ← sum_nonSymPeakPartitionLastSeries R _ hk1]
        simp_rw [mul_add]
        rw [sum_add_distrib, mul_add, ← sum_mul]
        refine congrArg₂ (· + ·) (by ring) ?_
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hpaper : paperNonSymPeakPartitionSeries R (k' + 3) =
          X * paperNonSymPeakPartitionSeries R (k' + 2) * paperWordNonSymPeakSeries R (k' + 3) +
            (qVar R - 1) * (((k' + 1 : ℕ) : (Polynomial R)⟦X⟧) * X ^ 2 *
              paperNonSymPeakPartitionSeries R (k' + 2) *
                paperWordNonSymPeakSeries R (k' + 3)) := by
        rw [paperNonSymPeakPartitionSeries_succ_of_two_le R hk2]
        have hsub : k' + 2 - 1 = k' + 1 := by omega
        rw [hsub]
        ring
      rw [hexact, hpaper, partialDerivQAtOne_add, partialDerivQAtOne_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [partialDerivQAtOne_mul, partialDerivQAtOne_X, zero_mul, zero_add, evalQOne_X,
          ih, map_mul, evalQOne_nonSymPeakPartitionSeries, evalQOne_paperNonSymPeakPartitionSeries,
          evalQOne_wordNonSymPeakSeries, evalQOne_paperWordNonSymPeakSeries,
          partialDerivQAtOne_wordNonSymPeakSeries, partialDerivQAtOne_paperWordNonSymPeakSeries]
      · have hq0 : evalQOne (qVar R - 1) = 0 := by simp
        have hq1 : partialDerivQAtOne (qVar R - 1) = 1 := by simp
        have herase_card : ∀ a : Fin (k' + 2), #(univ.erase a) = k' + 1 := fun a ↦ by
          rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
          omega
        simp only [partialDerivQAtOne_mul, hq0, hq1, zero_mul, add_zero, one_mul, map_mul,
          evalQOne_X, map_sum, evalQOne_wordNonSymPeakSeriesFrom, sum_const, herase_card,
          nsmul_eq_mul, ← sum_mul, ← map_sum evalQOne,
          sum_nonSymPeakPartitionLastSeries R (k' + 2) hk1, evalQOne_nonSymPeakPartitionSeries,
          map_natCast, map_pow, evalQOne_paperNonSymPeakPartitionSeries,
          evalQOne_paperWordNonSymPeakSeries]
        ring

/-- **Lemma 2** (`\label{lem2}`, `main.tex`, lines 236–240) for `paperNonSymPeakPartitionSeries`:
$$\frac{\partial}{\partial q} \mathrm{NSP}_k(X, q)\big|_{q = 1}
= \binom{k - 1}{2} X \mathrm{NSP}_k(X, 1) + \mathrm{NSP}_k(X, 1) \sum_{m = 3}^k 2 \binom{m}{3}
\frac{X^3}{1 - m X}$$
unconditionally for all $k \in \mathbb{N}$ over any commutative ring `R`. -/
theorem partialDerivQAtOne_paperNonSymPeakPartitionSeries (k : ℕ) :
    partialDerivQAtOne (paperNonSymPeakPartitionSeries R k) =
      ((k - 1).choose 2 : R) • (X * evalQOne (paperNonSymPeakPartitionSeries R k)) +
        evalQOne (paperNonSymPeakPartitionSeries R k) *
          ∑ m ∈ Icc 3 k, (2 * m.choose 3 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
  rw [evalQOne_paperNonSymPeakPartitionSeries, paperNonSymPeakPartitionSeries_def,
    partialDerivQAtOne_mul, partialDerivQAtOne_mul, partialDerivQAtOne_pow X, partialDerivQAtOne_X,
    mul_zero, smul_zero, zero_mul, zero_add]
  have hprod2_eval : evalQOne (∏ j ∈ Icc 3 k,
      (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
        ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)) = 1 := by
    rw [map_prod]
    exact prod_eq_one fun _ _ ↦ by simp
  have hprod2_deriv : partialDerivQAtOne (∏ j ∈ Icc 3 k,
      (((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
        ((j - 2 : ℕ) : (Polynomial R)⟦X⟧) * X)) =
      ((k - 1).choose 2 : R) • X := by
    rw [partialDerivQAtOne_prod_of_evalQOne_eq_one (Icc 3 k) _ (fun _ _ ↦ by simp)]
    have hterm : ∀ m ∈ Icc 3 k, partialDerivQAtOne
        (((m - 2 : ℕ) : (Polynomial R)⟦X⟧) * X * qVar R + 1 -
          ((m - 2 : ℕ) : (Polynomial R)⟦X⟧) * X) = ((m - 2 : ℕ) : R) • X := fun m _ ↦ by
      simp [partialDerivQAtOne_mul, smul_eq_C_mul_nsp]
    rw [sum_congr rfl hterm, ← sum_smul, ← Nat.cast_sum, sum_Icc_three_sub_two]
  rw [hprod2_eval, mul_one, hprod2_deriv, map_pow, evalQOne_X,
    partialDerivQAtOne_prod (Icc 1 k) (paperWordNonSymPeakSeries R)
      (fun i _ ↦ by rw [evalQOne_paperWordNonSymPeakSeries]; simp),
    map_mul, map_pow, evalQOne_X, map_prod]
  simp_rw [evalQOne_paperWordNonSymPeakSeries]
  rw [← mul_assoc (X ^ k), ← stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit, add_comm]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) rfl ?_)
  · simp_rw [smul_eq_C_mul_nsp]
    ring
  · have hterm : ∀ m : ℕ,
        partialDerivQAtOne (paperWordNonSymPeakSeries R m) *
          invOfUnit (invOfUnit (1 - C (m : R) * X) 1) 1 =
        (2 * m.choose 3 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := fun m ↦ by
      rw [partialDerivQAtOne_paperWordNonSymPeakSeries]
      simp_rw [smul_eq_C_mul_nsp]
      calc C ((2 : R) * (m.choose 3 : R)) * (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1 ^ 2) *
            invOfUnit (invOfUnit (1 - C (m : R) * X) 1) 1
          = C ((2 : R) * (m.choose 3 : R)) * (X ^ 3 * (invOfUnit (1 - C (m : R) * X) 1 ^ 2 *
              invOfUnit (invOfUnit (1 - C (m : R) * X) 1) 1)) := by ring
        _ = C ((2 : R) * (m.choose 3 : R)) * (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
            rw [invOfUnit_sq_mul_invOfUnit_invOfUnit_nsp (by simp)]
    simp_rw [hterm]
    symm
    refine sum_subset (Icc_subset_Icc_left (by omega : 1 ≤ 3)) fun m hm hnm ↦ ?_
    rw [mem_Icc] at hm hnm
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · simp [show Nat.choose 1 3 = 0 by decide]
    · simp

/-- **Lemma 2** (`\label{lem2}`, `main.tex`, lines 236–240) for the exact combinatorial generating
series $\mathrm{NSP}_k(X, q)$ (`nonSymPeakPartitionSeries`), valid unconditionally for all
$k \in \mathbb{N}$ over any commutative ring `R`. -/
theorem partialDerivQAtOne_nonSymPeakPartitionSeries (k : ℕ) :
    partialDerivQAtOne (nonSymPeakPartitionSeries R k) =
      ((k - 1).choose 2 : R) • (X * evalQOne (nonSymPeakPartitionSeries R k)) +
        evalQOne (nonSymPeakPartitionSeries R k) *
          ∑ m ∈ Icc 3 k, (2 * m.choose 3 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
  rw [partialDerivQAtOne_nonSymPeakPartitionSeries_eq_paper,
    partialDerivQAtOne_paperNonSymPeakPartitionSeries, evalQOne_nonSymPeakPartitionSeries,
    evalQOne_paperNonSymPeakPartitionSeries]

end SeriesDefs

section FieldSpecialization
variable (K : Type*) [Field K]

/-- Field-inverse formulation of **Lemma 2** (`\label{lem2}`, `main.tex`, line 239) with
`(1 - m X)⁻¹`. -/
theorem partialDerivQAtOne_nonSymPeakPartitionSeries_field (k : ℕ) :
    partialDerivQAtOne (nonSymPeakPartitionSeries K k) =
      ((k - 1).choose 2 : K) • (X * evalQOne (nonSymPeakPartitionSeries K k)) +
        evalQOne (nonSymPeakPartitionSeries K k) *
          ∑ m ∈ Icc 3 k, (2 * m.choose 3 : K) • (X ^ 3 * (1 - C (m : K) * X)⁻¹) := by
  rw [partialDerivQAtOne_nonSymPeakPartitionSeries K k]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine sum_congr rfl fun m _ ↦ ?_
  rw [invOfUnit_eq' _ 1 (by simp)]

end FieldSpecialization

/-- **Corollary 2** (`\label{cor2}`, `main.tex`, lines 254–259): the total number of non-symmetric
peaks across all partitions of $[n]$ into $k$ blocks is
$$\binom{k - 1}{2} S_{n - 1, k} + 2 \sum_{j = 3}^k \binom{j}{3} \sum_{i = 3}^{n - k} j^{i - 3}
S_{n - i, k},$$
proved unconditionally for all `n k : ℕ` via generating functions. -/
theorem sum_nonSymPeakCount_setPartitionsIcc (n k : ℕ) :
    (∑ P ∈ setPartitionsIcc n k, nonSymPeakCount P) =
      (k - 1).choose 2 * (n - 1).stirlingSecond k +
        2 * ∑ j ∈ Icc 3 k, j.choose 3 *
          ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  have hZ := congrArg (coeff n) (partialDerivQAtOne_nonSymPeakPartitionSeries ℤ k)
  simp_rw [smul_eq_C_mul_nsp] at hZ
  rw [evalQOne_nonSymPeakPartitionSeries, nonSymPeakPartitionSeries_def,
    coeff_partialDerivQAtOne_mk_sum_X_pow (fun m ↦ setPartitionsIcc m k)
      (fun _ P ↦ nonSymPeakCount P) n,
    map_add, coeff_C_mul, coeff_X_mul_stirlingSecondSeries, mul_sum, map_sum] at hZ
  have hfirst : ((k - 1).choose 2 : ℤ) *
      (if n = 0 then (0 : ℤ) else ((n - 1).stirlingSecond k : ℤ)) =
      (((k - 1).choose 2 * (n - 1).stirlingSecond k : ℕ) : ℤ) := by
    split_ifs with hn0
    · subst hn0
      rcases k with _ | _ | k'
      · simp
      · simp
      · simp
    · simp [Nat.cast_mul]
  have hsum_eq : (∑ m ∈ Icc 3 k,
        coeff n (stirlingSecondSeries ℤ k *
          (C ((2 : ℤ) * (m.choose 3 : ℤ)) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)))) =
      ((2 * ∑ j ∈ Icc 3 k, j.choose 3 *
        ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : ℤ) := by
    have hpull : ∀ m : ℕ,
        coeff n (stirlingSecondSeries ℤ k *
          (C ((2 : ℤ) * (m.choose 3 : ℤ)) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1))) =
        (((2 * m.choose 3) *
          ∑ i ∈ Icc 3 (n - k), m ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : ℤ) := fun m ↦ by
      have hcomm : stirlingSecondSeries ℤ k *
          (C ((2 : ℤ) * (m.choose 3 : ℤ)) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)) =
          C ((2 : ℤ) * (m.choose 3 : ℤ)) *
            (stirlingSecondSeries ℤ k * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)) := by ring
      rw [hcomm, coeff_C_mul, coeff_stirlingSecondSeries_mul_X_cube_mul_invOfUnit]
      push_cast
      ring
    simp_rw [hpull]
    rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  rw [hfirst, hsum_eq, ← Nat.cast_add] at hZ
  exact Int.ofNat.inj hZ

end Papers.arxiv_2401_01687
