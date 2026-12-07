module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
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
# Symmetric-Peak Set-Partition Generating Series, Lemma 1, and Corollary 1

Formalizes Section 2.1 of Walaa Asakly and Noor Kezil, *Counting symmetric and non-symmetric peaks
in a set partition* (`arXiv:2401.01687v3`, `main.tex`, lines 90–182):

- **Exact generating series $\mathrm{SP}_k(x, q)$**: `symPeakPartitionSeries`, last-letter
  refinement `symPeakPartitionLastSeries`, initial values $\mathrm{SP}_0 = 1$ and
  $\mathrm{SP}_1 = x / (1 - x)$, and the exact rational last-letter and summed recurrences
  (`symPeakPartitionLastSeries_succ`, `symPeakPartitionSeries_succ`) repairing Theorem 1 for
  all $q$.
- **Paper's formula and first-order agreement**: `paperSymPeakPartitionSeries`, exact $k = 0, 1$
  agreement, shared $q = 1$ specialization $\mathrm{SP}_k(x, 1) = \sum_{n \ge k} S_{n, k} x^n
  = x^k \prod_{j = 1}^k (1 - j x)^{-1}$, and exact agreement of
  $\frac{\partial}{\partial q}\big|_{q = 1}$ for all $k$.
- **Lemma 1 and Corollary 1**:
  proved over arbitrary commutative rings and specialized to fields and natural numbers.
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open Finset PowerSeries

private lemma smul_eq_C_mul_sp {A : Type*} [CommRing A] (r : A) (φ : A⟦X⟧) :
    r • φ = C r * φ := by
  ext n
  simp [coeff_C_mul]

private lemma invOfUnit_sq_mul_invOfUnit_invOfUnit {A : Type*} [CommRing A] {u : A⟦X⟧}
    (hu : constantCoeff u = 1) :
    invOfUnit u 1 ^ 2 * invOfUnit (invOfUnit u 1) 1 = invOfUnit u 1 := by
  have hu' : constantCoeff u = (1 : Aˣ) := by simpa using hu
  have hiu : constantCoeff (invOfUnit u 1) = (1 : Aˣ) := by simp
  have h1 : invOfUnit u 1 * u = 1 := invOfUnit_mul u 1 hu'
  have h2 : invOfUnit u 1 * invOfUnit (invOfUnit u 1) 1 = 1 := mul_invOfUnit _ 1 hiu
  calc invOfUnit u 1 ^ 2 * invOfUnit (invOfUnit u 1) 1
      = invOfUnit u 1 * (invOfUnit u 1 * invOfUnit (invOfUnit u 1) 1) := by ring
    _ = invOfUnit u 1 := by rw [h2, mul_one]

/-! ### 1. Exact $\mathrm{SP}_k(x, q)$, last-letter refinement, and paper's formula -/

section SeriesDefs
variable (R : Type*) [CommRing R]

/-- Ordinary generating function $\mathrm{SP}_k(X, q) = \sum_{n \ge k} X^n
\sum_{\pi \in P_{n, k}} q^{\mathrm{sp}(\pi)}$ (`main.tex`, line 96). -/
noncomputable def symPeakPartitionSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ symPeakCount P

/-- Definitional unfolding of `symPeakPartitionSeries`. -/
theorem symPeakPartitionSeries_def (k : ℕ) :
    symPeakPartitionSeries R k =
      mk fun n ↦ ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ symPeakCount P := rfl

@[simp, grind =] theorem coeff_symPeakPartitionSeries (k n : ℕ) :
    coeff n (symPeakPartitionSeries R k) =
      ∑ P ∈ setPartitionsIcc n k, (Polynomial.X : Polynomial R) ^ symPeakCount P := by
  rw [symPeakPartitionSeries_def, coeff_mk]

/-- Equivalent RGF formulation of `symPeakPartitionSeries`. -/
theorem symPeakPartitionSeries_eq_mk_rgfFinset (k : ℕ) :
    symPeakPartitionSeries R k =
      mk fun n ↦ ∑ w ∈ rgfFinset n k, (Polynomial.X : Polynomial R) ^ wordSymPeakCount w := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_symPeakPartitionSeries, coeff_mk]
  exact sum_setPartitionsIcc_symPeakCount n k (fun s ↦ (Polynomial.X : Polynomial R) ^ s)

/-- Coefficients `[X^n] SP_k(X, q)` vanish for `n < k`, matching $\sum_{n \ge k}$
(`main.tex:96`). -/
theorem coeff_symPeakPartitionSeries_of_lt {k n : ℕ} (hnk : n < k) :
    coeff n (symPeakPartitionSeries R k) = 0 := by
  rw [coeff_symPeakPartitionSeries]
  have hemp : setPartitionsIcc n k = ∅ := by
    rw [← card_eq_zero, card_setPartitionsIcc]
    exact Nat.stirlingSecond_eq_zero_of_lt hnk
  simp [hemp]

/-- Last-letter-refined generating series of RGFs in `rgfFinset n k` ending with letter `a`. -/
noncomputable def symPeakPartitionLastSeries (k : ℕ) (a : Fin k) : (Polynomial R)⟦X⟧ :=
  mk fun n ↦
    if hn : 1 ≤ n then
      ∑ w ∈ (rgfFinset n k).filter (fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩ = a),
        (Polynomial.X : Polynomial R) ^ wordSymPeakCount w
    else 0

/-- Summing `symPeakPartitionLastSeries R k a` over `a` recovers `symPeakPartitionSeries R k`
whenever `1 ≤ k`. -/
theorem sum_symPeakPartitionLastSeries (k : ℕ) (hk : 1 ≤ k) :
    (∑ a : Fin k, symPeakPartitionLastSeries R k a) = symPeakPartitionSeries R k := by
  rw [symPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_sum, coeff_mk]
  simp only [symPeakPartitionLastSeries, coeff_mk]
  split_ifs with hn
  · exact sum_fiberwise_of_maps_to
      (s := rgfFinset n k)
      (g := fun w : Fin n → Fin k ↦ w ⟨n - 1, by omega⟩) (t := univ) (fun _ _ ↦ mem_univ _)
      (f := fun w ↦ (Polynomial.X : Polynomial R) ^ wordSymPeakCount w)
  · have hemp : rgfFinset n k = ∅ := by
      ext w
      simp only [mem_rgfFinset, notMem_empty, iff_false]
      intro hw
      exact hn (one_le_length_of_isRestrictedGrowth hw hk)
    simp [hemp]

/-- The paper's Theorem 1 generating series $X^k (X q + 1 - X)^{k - 1} \prod_{j = 1}^k W_j(X, q)$
(`main.tex`, line 101). -/
noncomputable def paperSymPeakPartitionSeries (k : ℕ) : (Polynomial R)⟦X⟧ :=
  X ^ k * (X * qVar R + 1 - X) ^ (k - 1) * ∏ j ∈ Icc 1 k, paperWordSymPeakSeries R j

/-- Definitional unfolding of `paperSymPeakPartitionSeries`. -/
theorem paperSymPeakPartitionSeries_def (k : ℕ) :
    paperSymPeakPartitionSeries R k =
      X ^ k * (X * qVar R + 1 - X) ^ (k - 1) * ∏ j ∈ Icc 1 k, paperWordSymPeakSeries R j := rfl

/-- Step recurrence for `paperSymPeakPartitionSeries` when `1 ≤ k` (`main.tex`, line 120). -/
theorem paperSymPeakPartitionSeries_succ_of_pos {k : ℕ} (hk : 1 ≤ k) :
    paperSymPeakPartitionSeries R (k + 1) =
      X * paperSymPeakPartitionSeries R k * paperWordSymPeakSeries R (k + 1) *
        (X * qVar R + 1 - X) := by
  rw [paperSymPeakPartitionSeries_def, paperSymPeakPartitionSeries_def]
  have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
  have hprod : (∏ j ∈ Icc 1 (k + 1), paperWordSymPeakSeries R j) =
      (∏ j ∈ Icc 1 k, paperWordSymPeakSeries R j) * paperWordSymPeakSeries R (k + 1) := by
    have hset : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, prod_insert (by simp), mul_comm]
  rw [hsub, pow_succ, pow_succ, hprod]
  ring

/-! ### 2. Initial conditions and Sharp Repaired Theorem 1 -/

/-- Initial condition $\mathrm{SP}_0(X, q) = 1$ (`main.tex`, line 122). -/
@[simp, grind =] theorem symPeakPartitionSeries_zero : symPeakPartitionSeries R 0 = 1 := by
  rw [symPeakPartitionSeries_eq_mk_rgfFinset]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mk]
  cases n with
  | zero =>
    have hrgf : rgfFinset 0 0 = univ := by
      ext w
      simp only [mem_rgfFinset, mem_univ, iff_true, isRestrictedGrowth_iff]
      exact ⟨fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩
    have h0 : ∀ w : Fin 0 → Fin 0, wordSymPeakCount w = 0 := fun _ ↦ by simp [wordSymPeakCount_def]
    simp [hrgf, h0]
  | succ m =>
    have hemp : IsEmpty (Fin (m + 1) → Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
    simp [rgfFinset_def]

@[simp, grind =] theorem paperSymPeakPartitionSeries_zero :
    paperSymPeakPartitionSeries R 0 = 1 := by
  simp [paperSymPeakPartitionSeries_def]

/-- Initial condition $\mathrm{SP}_1(X, q) = X (1 - X)^{-1}$ (`main.tex`, line 122). -/
theorem symPeakPartitionSeries_one : symPeakPartitionSeries R 1 = X * invOfUnit (1 - X) 1 := by
  rw [symPeakPartitionSeries_eq_mk_rgfFinset]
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
    have h0 : ∀ w : Fin (m + 1) → Fin 1, wordSymPeakCount w = 0 := fun w ↦ by
      rw [wordSymPeakCount_def, card_eq_zero, filter_eq_empty_iff]
      rintro i _ ⟨hi, hlt, -⟩
      exact absurd (Subsingleton.elim (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩)) hlt.ne
    simp [hrgf, h0]

/-- Exact agreement of Theorem 1 at $k = 1$: $\mathrm{paperSymPeakPartitionSeries}_1 =
\mathrm{SP}_1$. -/
theorem paperSymPeakPartitionSeries_one_eq :
    paperSymPeakPartitionSeries R 1 = symPeakPartitionSeries R 1 := by
  rw [paperSymPeakPartitionSeries_def, symPeakPartitionSeries_one]
  simp [paperWordSymPeakSeries_one]

private lemma sum_concatRGF_sym_zero {N d k : ℕ} (hd : d = 0) (c : Fin (k + 1)) :
    (∑ w' ∈ rgfFinset N k, ∑ ω : Fin d → Fin (k + 1),
      if concatRGF w' ω (⟨N, by omega⟩ : Fin (N + 1 + d)) = c then
        (Polynomial.X : Polynomial R) ^
          wordSymPeakCount (fun i : Fin (N + 1) ↦ concatRGF w' ω (i.cast (by omega)))
      else 0) =
    if c = Fin.last k then
      ∑ w' ∈ rgfFinset N k, (Polynomial.X : Polynomial R) ^ wordSymPeakCount w'
    else 0 := by
  subst hd
  simp only [concatRGF_mid, wordSymPeakCount_comp_cast, wordSymPeakCount_concatRGF_empty]
  by_cases hc : c = Fin.last k
  · subst hc
    simp only [↓reduceIte]
    refine sum_congr rfl fun w' _ ↦ ?_
    simp
  · have hne : Fin.last k ≠ c := Ne.symm hc
    simp [hc, hne]

/-- Exact rational recurrence for the last-letter-refined symmetric-peak series when `1 ≤ k`
(repaired form of Theorem 1 at the last-letter level). -/
theorem symPeakPartitionLastSeries_succ (k : ℕ) (hk : 1 ≤ k) (c : Fin (k + 1)) :
    symPeakPartitionLastSeries R (k + 1) c =
      (if c = Fin.last k then X * symPeakPartitionSeries R k else 0) +
        X * ∑ a : Fin k, symPeakPartitionLastSeries R k a *
          ((∑ b : Fin (k + 1), wordSymPeakSeriesFromTo R (k + 1) b c) +
            (qVar R - 1) * wordSymPeakSeriesFromTo R (k + 1) a.castSucc c) := by
  have hlin : ∀ a : Fin k,
      (∑ b : Fin (k + 1), wordSymPeakSeriesFromTo R (k + 1) b c) +
          (qVar R - 1) * wordSymPeakSeriesFromTo R (k + 1) a.castSucc c =
        ∑ b : Fin (k + 1), C (if b = a.castSucc then Polynomial.X else 1) *
          wordSymPeakSeriesFromTo R (k + 1) b c := fun a ↦ by
    have hsplit : ∀ b : Fin (k + 1),
        C (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
          wordSymPeakSeriesFromTo R (k + 1) b c =
        wordSymPeakSeriesFromTo R (k + 1) b c +
          if b = a.castSucc then (qVar R - 1) * wordSymPeakSeriesFromTo R (k + 1) b c else 0 := by
      intro b
      by_cases hba : b = a.castSucc
      · subst hba
        simp only [↓reduceIte, qVar_def]
        ring
      · simp [hba]
    simp_rw [hsplit, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
  simp_rw [hlin]
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp only [symPeakPartitionLastSeries, coeff_mk, show ¬ 1 ≤ 0 by omega, ↓reduceDIte, map_add,
      coeff_zero_X_mul, add_zero]
    split_ifs
    · simp
    · rw [map_zero]
  | succ N =>
    have hn : 1 ≤ N + 1 := Nat.succ_pos N
    rw [map_add, coeff_succ_X_mul, map_sum]
    have hterm1 : coeff (N + 1) (if c = Fin.last k then X * symPeakPartitionSeries R k else 0) =
        if c = Fin.last k then ∑ w' ∈ rgfFinset N k, (Polynomial.X : Polynomial R) ^
          wordSymPeakCount w' else 0 := by
      split_ifs with hc
      · rw [coeff_succ_X_mul, symPeakPartitionSeries_eq_mk_rgfFinset, coeff_mk]
      · rw [map_zero]
    rw [hterm1]
    conv_lhs =>
      simp only [symPeakPartitionLastSeries, coeff_mk, hn, ↓reduceDIte, Nat.add_sub_cancel]
    have hfilter_sum :
        (∑ w ∈ (rgfFinset (N + 1) (k + 1)).filter (fun w ↦ w ⟨N, by omega⟩ = c),
          (Polynomial.X : Polynomial R) ^ wordSymPeakCount w) =
        ∑ w ∈ rgfFinset (N + 1) (k + 1),
          if w ⟨N, by omega⟩ = c then (Polynomial.X : Polynomial R) ^ wordSymPeakCount w else 0 :=
      by rw [← sum_filter]
    rw [hfilter_sum, sum_rgfFinset_succ (N + 1) k, Fin.sum_univ_castSucc,
      add_comm (∑ i : Fin N, _)]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.cast_mk]
    rw [sum_concatRGF_sym_zero R (by omega : N + 1 - 1 - N = 0) c]
    congr 1
    have hconv : (∑ a : Fin k, coeff N (symPeakPartitionLastSeries R k a *
          ∑ b : Fin (k + 1), C (if b = a.castSucc then Polynomial.X else 1) *
            wordSymPeakSeriesFromTo R (k + 1) b c)) =
        ∑ m : Fin N, ∑ a : Fin k,
          coeff m.val (symPeakPartitionLastSeries R k a) *
            coeff (N - m.val) (∑ b : Fin (k + 1), C (if b = a.castSucc then Polynomial.X else 1) *
              wordSymPeakSeriesFromTo R (k + 1) b c) := by
      simp_rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [sum_comm]
      simp_rw [Finset.sum_range_succ]
      have hlast0 : ∀ a : Fin k,
          coeff 0 (∑ b : Fin (k + 1),
            C (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
              wordSymPeakSeriesFromTo R (k + 1) b c) = 0 := fun a ↦ by
        rw [map_sum]
        refine sum_eq_zero fun b _ ↦ ?_
        rw [coeff_C_mul, wordSymPeakSeriesFromTo_def, coeff_mk]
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
      simp [hemp, symPeakPartitionLastSeries, hm0]
    · have hm1 : 1 ≤ m.val := Nat.pos_of_ne_zero hm0
      have hr1 : 1 ≤ N - m.val := by
        have := m.isLt
        omega
      simp only [symPeakPartitionLastSeries, coeff_mk, hm1, ↓reduceDIte, map_sum, coeff_C_mul,
        wordSymPeakSeriesFromTo_def, hr1]
      have hdist_b : ∀ (a : Fin k) (b : Fin (k + 1)),
          (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
            (∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω) =
          ∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
              ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
            (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
              (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω := fun _ _ ↦ mul_sum _ _ _
      simp_rw [hdist_b]
      have hcollapse_b : ∀ a : Fin k,
          (∑ b : Fin (k + 1),
            ∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω) =
          ∑ ω : Fin (N - m.val) → Fin (k + 1),
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (Polynomial.X : Polynomial R) ^
                (wordSymPeakCount ω + if ω ⟨0, hr1⟩ = a.castSucc then 1 else 0)
            else 0 := fun a ↦ by
        have hfb : ∀ b : Fin (k + 1),
            (∑ ω ∈ univ.filter (fun ω : Fin (N - m.val) → Fin (k + 1) ↦
                ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c),
              (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω) =
            ∑ ω : Fin (N - m.val) → Fin (k + 1),
              if ω ⟨0, hr1⟩ = b ∧ ω ⟨N - m.val - 1, by omega⟩ = c then
                (if b = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                  (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω
              else 0 := fun _ ↦ by rw [← sum_filter]
        simp_rw [hfb]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ ↦ ?_
        have hsingle : (∑ x : Fin (k + 1),
            if ω ⟨0, hr1⟩ = x ∧ ω ⟨N - m.val - 1, by omega⟩ = c then
              (if x = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω
            else 0) =
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (if ω ⟨0, hr1⟩ = a.castSucc then (Polynomial.X : Polynomial R) else 1) *
                (Polynomial.X : Polynomial R) ^ wordSymPeakCount ω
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
            (Polynomial.X : Polynomial R) ^ wordSymPeakCount w' *
              ∑ ω : Fin (N - m.val) → Fin (k + 1),
                if ω ⟨N - m.val - 1, by omega⟩ = c then
                  (Polynomial.X : Polynomial R) ^
                    (wordSymPeakCount ω + if ω ⟨0, hr1⟩ = a.castSucc then 1 else 0)
                else 0) =
          ∑ w' ∈ rgfFinset m.val k,
            if w' ⟨m.val - 1, by omega⟩ = a then
              (Polynomial.X : Polynomial R) ^ wordSymPeakCount w' *
                ∑ ω : Fin (N - m.val) → Fin (k + 1),
                  if ω ⟨N - m.val - 1, by omega⟩ = c then
                    (Polynomial.X : Polynomial R) ^
                      (wordSymPeakCount ω + if ω ⟨0, hr1⟩ = a.castSucc then 1 else 0)
                  else 0
            else 0 := fun a ↦ by
          set Sω := ∑ ω : Fin (N - m.val) → Fin (k + 1),
            if ω ⟨N - m.val - 1, by omega⟩ = c then
              (Polynomial.X : Polynomial R) ^
                (wordSymPeakCount ω + if ω ⟨0, hr1⟩ = a.castSucc then 1 else 0)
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
      rw [hlast_eq, wordSymPeakCount_comp_cast, wordSymPeakCount_concatRGF]
      have hr1' : 1 ≤ N + 1 - 1 - m.val := hr1
      simp only [hm1, hr1', and_self, ↓reduceDIte]
      by_cases hc : ω ⟨N - m.val - 1, by omega⟩ = c
      · simp only [hc, ↓reduceIte, ← pow_add, add_assoc]
      · simp only [hc, ↓reduceIte]

/-- Exact summed recurrence for $\mathrm{SP}_{k + 1}(X, q)$ when `1 ≤ k` (Sharp Repaired
Theorem 1). -/
theorem symPeakPartitionSeries_succ (k : ℕ) (hk : 1 ≤ k) :
    symPeakPartitionSeries R (k + 1) =
      X * ∑ a : Fin k, symPeakPartitionLastSeries R k a *
        (wordSymPeakSeries R (k + 1) +
          (qVar R - 1) * wordSymPeakSeriesFrom R (k + 1) a.castSucc) := by
  rw [← sum_symPeakPartitionLastSeries R (k + 1) (by omega)]
  simp_rw [symPeakPartitionLastSeries_succ R k hk, sum_add_distrib, sum_ite_eq', ← mul_sum]
  simp only [mem_univ, ↓reduceIte]
  rw [← sum_symPeakPartitionLastSeries R k hk]
  have hswap : (∑ c : Fin (k + 1), ∑ a : Fin k, symPeakPartitionLastSeries R k a *
        ((∑ b : Fin (k + 1), wordSymPeakSeriesFromTo R (k + 1) b c) +
          (qVar R - 1) * wordSymPeakSeriesFromTo R (k + 1) a.castSucc c)) =
      ∑ a : Fin k, symPeakPartitionLastSeries R k a *
        ((∑ b : Fin (k + 1), wordSymPeakSeriesFrom R (k + 1) b) +
          (qVar R - 1) * wordSymPeakSeriesFrom R (k + 1) a.castSucc) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_wordSymPeakSeriesFromTo, sum_comm]
    simp_rw [sum_wordSymPeakSeriesFromTo]
  rw [hswap, ← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← one_add_sum_wordSymPeakSeriesFrom R (k + 1)]
  ring

/-- Explicit rational formula for $\mathrm{SP}_2(X, q)$ (`k = 2` specialization of Sharp Repaired
Theorem 1). -/
theorem symPeakPartitionSeries_two :
    symPeakPartitionSeries R 2 =
      X ^ 2 * invOfUnit (1 - X) 1 *
        (wordSymPeakSeries R 2 + (qVar R - 1) * wordSymPeakSeriesFrom R 2 0) := by
  rw [symPeakPartitionSeries_succ R 1 le_rfl, Fin.sum_univ_one]
  have hlast1 : symPeakPartitionLastSeries R 1 0 = X * invOfUnit (1 - X) 1 := by
    rw [← symPeakPartitionSeries_one, ← sum_symPeakPartitionLastSeries R 1 le_rfl,
      Fin.sum_univ_one]
  rw [hlast1]
  change X * (X * invOfUnit (1 - X) 1 *
    (wordSymPeakSeries R 2 + (qVar R - 1) * wordSymPeakSeriesFrom R 2 0)) = _
  ring

/-! ### 3. $q = 1$ specialization, derivative agreement, Lemma 1, and Corollary 1 -/

/-- Specializing $\mathrm{SP}_k(X, q)$ at $q = 1$ yields the Stirling generating series
(`main.tex`, lines 126, 159, 179). -/
@[simp, grind =] theorem evalQOne_symPeakPartitionSeries (k : ℕ) :
    evalQOne (symPeakPartitionSeries R k) = stirlingSecondSeries R k := by
  ext n
  rw [symPeakPartitionSeries_def,
    coeff_evalQOne_mk_sum_X_pow (fun m ↦ setPartitionsIcc m k) (fun _ P ↦ symPeakCount P) n,
    card_setPartitionsIcc, coeff_stirlingSecondSeries]

/-- Specializing `paperSymPeakPartitionSeries` at $q = 1$ also yields `stirlingSecondSeries R k`
(`main.tex`, line 126). -/
@[simp, grind =] theorem evalQOne_paperSymPeakPartitionSeries (k : ℕ) :
    evalQOne (paperSymPeakPartitionSeries R k) = stirlingSecondSeries R k := by
  rw [paperSymPeakPartitionSeries_def, map_mul, map_mul, map_pow, evalQOne_X, map_pow,
    show evalQOne (X * qVar R + 1 - X) = (1 : R⟦X⟧) by simp, one_pow, mul_one, map_prod,
    stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]
  congr 1
  exact prod_congr rfl fun j _ ↦ evalQOne_paperWordSymPeakSeries R j

/-- Rational-product form $\mathrm{SP}_k(X, 1) = X^k \prod_{j = 1}^k (1 - j X)^{-1}$
(`main.tex`, lines 126, 159, 179). -/
theorem evalQOne_symPeakPartitionSeries_eq_prod_invOfUnit (k : ℕ) :
    evalQOne (symPeakPartitionSeries R k) =
      X ^ k * ∏ j ∈ Icc 1 k, invOfUnit (1 - C (j : R) * X) 1 := by
  rw [evalQOne_symPeakPartitionSeries, stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]

/-- Exact agreement of $\frac{\partial}{\partial q}\big|_{q = 1}$ between the true generating series
$\mathrm{SP}_k(X, q)$ and `paperSymPeakPartitionSeries` for every $k \in \mathbb{N}$. -/
theorem partialDerivQAtOne_symPeakPartitionSeries_eq_paper (k : ℕ) :
    partialDerivQAtOne (symPeakPartitionSeries R k) =
      partialDerivQAtOne (paperSymPeakPartitionSeries R k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => rw [paperSymPeakPartitionSeries_one_eq]
    | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hexact : symPeakPartitionSeries R (k' + 2) =
          X * symPeakPartitionSeries R (k' + 1) * wordSymPeakSeries R (k' + 2) +
            (qVar R - 1) * (X * ∑ a : Fin (k' + 1),
              symPeakPartitionLastSeries R (k' + 1) a *
                wordSymPeakSeriesFrom R (k' + 2) a.castSucc) := by
        rw [symPeakPartitionSeries_succ R (k' + 1) hk, ← sum_symPeakPartitionLastSeries R _ hk]
        simp_rw [mul_add]
        rw [sum_add_distrib, mul_add, ← sum_mul]
        refine congrArg₂ (· + ·) (by ring) ?_
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hpaper : paperSymPeakPartitionSeries R (k' + 2) =
          X * paperSymPeakPartitionSeries R (k' + 1) * paperWordSymPeakSeries R (k' + 2) +
            (qVar R - 1) *
              (X ^ 2 * paperSymPeakPartitionSeries R (k' + 1) *
                paperWordSymPeakSeries R (k' + 2)) := by
        rw [paperSymPeakPartitionSeries_succ_of_pos R hk]
        ring
      rw [hexact, hpaper, partialDerivQAtOne_add, partialDerivQAtOne_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [partialDerivQAtOne_mul, partialDerivQAtOne_X, zero_mul, zero_add, evalQOne_X,
          ih, map_mul, evalQOne_symPeakPartitionSeries, evalQOne_paperSymPeakPartitionSeries,
          evalQOne_wordSymPeakSeries, evalQOne_paperWordSymPeakSeries,
          partialDerivQAtOne_wordSymPeakSeries, partialDerivQAtOne_paperWordSymPeakSeries]
      · have hq0 : evalQOne (qVar R - 1) = 0 := by simp
        have hq1 : partialDerivQAtOne (qVar R - 1) = 1 := by simp
        simp only [partialDerivQAtOne_mul, hq0, hq1, zero_mul, add_zero, one_mul, map_mul,
          evalQOne_X, map_sum, evalQOne_wordSymPeakSeriesFrom, ← sum_mul, ← map_sum evalQOne,
          sum_symPeakPartitionLastSeries R (k' + 1) hk, evalQOne_symPeakPartitionSeries,
          map_pow, evalQOne_paperSymPeakPartitionSeries, evalQOne_paperWordSymPeakSeries]
        ring

/-- Equation (2) (`\label{eq2}`, `main.tex`, line 155) for `paperSymPeakPartitionSeries`. -/
theorem partialDerivQAtOne_paperSymPeakPartitionSeries_eq2 (k : ℕ) :
    partialDerivQAtOne (paperSymPeakPartitionSeries R k) =
      ((k - 1 : ℕ) : R) • (X ^ (k + 1) * ∏ j ∈ Icc 1 k, evalQOne (paperWordSymPeakSeries R j)) +
        X ^ k * ((∏ j ∈ Icc 1 k, evalQOne (paperWordSymPeakSeries R j)) *
          ∑ m ∈ Icc 1 k, partialDerivQAtOne (paperWordSymPeakSeries R m) *
            invOfUnit (evalQOne (paperWordSymPeakSeries R m)) 1) := by
  rw [paperSymPeakPartitionSeries_def, partialDerivQAtOne_mul, partialDerivQAtOne_mul,
    partialDerivQAtOne_pow X, partialDerivQAtOne_X, mul_zero, smul_zero, zero_mul, zero_add,
    map_pow, evalQOne_X, partialDerivQAtOne_pow (X * qVar R + 1 - X),
    show evalQOne (X * qVar R + 1 - X) = (1 : R⟦X⟧) by simp, one_pow, one_mul,
    show partialDerivQAtOne (X * qVar R + 1 - X) = X by simp [partialDerivQAtOne_mul],
    map_mul, map_pow, evalQOne_X, map_pow,
    show evalQOne (X * qVar R + 1 - X) = (1 : R⟦X⟧) by simp, one_pow, mul_one, map_prod,
    partialDerivQAtOne_prod (Icc 1 k) (paperWordSymPeakSeries R)
      (fun j _ ↦ by rw [evalQOne_paperWordSymPeakSeries]; simp)]
  simp_rw [smul_eq_C_mul_sp]
  rw [pow_succ]
  ring

/-- **Lemma 1** (`\label{lem1}`, `main.tex`, lines 138–142) for
`paperSymPeakPartitionSeries`:
$$\frac{\partial}{\partial q} \mathrm{SP}_k(X, q)\big|_{q = 1}
= (k - 1) X \mathrm{SP}_k(X, 1) + \mathrm{SP}_k(X, 1) \sum_{m = 1}^k \binom{m}{2} \frac{X^3}{1-mX}$$
over any commutative ring `R`. -/
theorem partialDerivQAtOne_paperSymPeakPartitionSeries (k : ℕ) :
    partialDerivQAtOne (paperSymPeakPartitionSeries R k) =
      ((k - 1 : ℕ) : R) • (X * evalQOne (paperSymPeakPartitionSeries R k)) +
        evalQOne (paperSymPeakPartitionSeries R k) *
          ∑ m ∈ Icc 1 k, (m.choose 2 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
  rw [partialDerivQAtOne_paperSymPeakPartitionSeries_eq2, evalQOne_paperSymPeakPartitionSeries]
  simp_rw [evalQOne_paperWordSymPeakSeries]
  have h1 : X ^ (k + 1) * (∏ j ∈ Icc 1 k, invOfUnit (1 - C (j : R) * X) 1) =
      X * stirlingSecondSeries R k := by
    rw [stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit, pow_succ]
    ring
  rw [h1, ← mul_assoc (X ^ k), ← stirlingSecondSeries_eq_X_pow_mul_prod_invOfUnit]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine sum_congr rfl fun m _ ↦ ?_
  rw [partialDerivQAtOne_paperWordSymPeakSeries]
  simp_rw [smul_eq_C_mul_sp]
  calc C (m.choose 2 : R) * (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1 ^ 2) *
        invOfUnit (invOfUnit (1 - C (m : R) * X) 1) 1
      = C (m.choose 2 : R) * (X ^ 3 * (invOfUnit (1 - C (m : R) * X) 1 ^ 2 *
          invOfUnit (invOfUnit (1 - C (m : R) * X) 1) 1)) := by ring
    _ = C (m.choose 2 : R) * (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
        rw [invOfUnit_sq_mul_invOfUnit_invOfUnit (by simp)]

/-- **Lemma 1** (`\label{lem1}`, `main.tex`, lines 138–142) for the exact
combinatorial generating series $\mathrm{SP}_k(X, q)$ (`symPeakPartitionSeries`), valid for all
$k \in \mathbb{N}$ over any commutative ring `R`. -/
theorem partialDerivQAtOne_symPeakPartitionSeries (k : ℕ) :
    partialDerivQAtOne (symPeakPartitionSeries R k) =
      ((k - 1 : ℕ) : R) • (X * evalQOne (symPeakPartitionSeries R k)) +
        evalQOne (symPeakPartitionSeries R k) *
          ∑ m ∈ Icc 1 k, (m.choose 2 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
  rw [partialDerivQAtOne_symPeakPartitionSeries_eq_paper,
    partialDerivQAtOne_paperSymPeakPartitionSeries, evalQOne_symPeakPartitionSeries,
    evalQOne_paperSymPeakPartitionSeries]

/-- Signed-scalar form of Lemma 1 with `((k : R) - 1)` for `1 ≤ k`. -/
theorem partialDerivQAtOne_symPeakPartitionSeries_signed {k : ℕ} (hk : 1 ≤ k) :
    partialDerivQAtOne (symPeakPartitionSeries R k) =
      ((k : R) - 1) • (X * evalQOne (symPeakPartitionSeries R k)) +
        evalQOne (symPeakPartitionSeries R k) *
          ∑ m ∈ Icc 1 k, (m.choose 2 : R) • (X ^ 3 * invOfUnit (1 - C (m : R) * X) 1) := by
  rw [partialDerivQAtOne_symPeakPartitionSeries, Nat.cast_sub hk, Nat.cast_one]

end SeriesDefs

/-- Sharpness of the domain guard `1 ≤ k` on `partialDerivQAtOne_symPeakPartitionSeries_signed`:
at `k = 0`, signed subtraction `((0 : ℤ) - 1)` produces `-X` instead of `0`. -/
theorem partialDerivQAtOne_symPeakPartitionSeries_signed_zero_ne :
    partialDerivQAtOne (symPeakPartitionSeries ℤ 0) ≠
      (((0 : ℕ) : ℤ) - 1) • (X * evalQOne (symPeakPartitionSeries ℤ 0)) +
        evalQOne (symPeakPartitionSeries ℤ 0) *
          ∑ m ∈ Icc (1 : ℕ) 0, (m.choose 2 : ℤ) • (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1) := by
  intro heq
  have hc1 := congrArg (coeff 1) heq
  have hemp : Icc (1 : ℕ) 0 = ∅ := by decide
  rw [hemp, sum_empty, mul_zero, add_zero] at hc1
  simp only [symPeakPartitionSeries_zero, partialDerivQAtOne_one, map_zero, map_one, mul_one,
    Nat.cast_zero, zero_sub, neg_smul, one_smul, map_neg, coeff_X, ↓reduceIte] at hc1
  omega

section FieldSpecialization
variable (K : Type*) [Field K]

/-- Field-inverse formulation of **Lemma 1** (`\label{lem1}`, `main.tex`, line 141) with `(1-mX)⁻¹`
and signed scalar `(k : K) - 1` for `1 ≤ k`. -/
theorem partialDerivQAtOne_symPeakPartitionSeries_field {k : ℕ} (hk : 1 ≤ k) :
    partialDerivQAtOne (symPeakPartitionSeries K k) =
      ((k : K) - 1) • (X * evalQOne (symPeakPartitionSeries K k)) +
        evalQOne (symPeakPartitionSeries K k) *
          ∑ m ∈ Icc 1 k, (m.choose 2 : K) • (X ^ 3 * (1 - C (m : K) * X)⁻¹) := by
  rw [partialDerivQAtOne_symPeakPartitionSeries_signed K hk]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine sum_congr rfl fun m _ ↦ ?_
  rw [invOfUnit_eq' _ 1 (by simp)]

end FieldSpecialization

/-- **Corollary 1** (`\label{cor1}`, `main.tex`, lines 168–173): the total number of symmetric peaks
across all partitions of $[n]$ into $k$ blocks is
$$(k - 1) S_{n - 1, k} + \sum_{j = 2}^k \binom{j}{2} \sum_{i = 3}^{n - k} j^{i - 3} S_{n - i, k},$$
proved unconditionally for all `n k : ℕ` via generating functions. -/
theorem sum_symPeakCount_setPartitionsIcc (n k : ℕ) :
    (∑ P ∈ setPartitionsIcc n k, symPeakCount P) =
      (k - 1) * (n - 1).stirlingSecond k +
        ∑ j ∈ Icc 2 k, j.choose 2 *
          ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k := by
  have hZ := congrArg (coeff n) (partialDerivQAtOne_symPeakPartitionSeries ℤ k)
  simp_rw [smul_eq_C_mul_sp] at hZ
  rw [evalQOne_symPeakPartitionSeries, symPeakPartitionSeries_def,
    coeff_partialDerivQAtOne_mk_sum_X_pow (fun m ↦ setPartitionsIcc m k)
      (fun _ P ↦ symPeakCount P) n,
    map_add, coeff_C_mul, coeff_X_mul_stirlingSecondSeries, mul_sum, map_sum] at hZ
  have hfirst : ((k - 1 : ℕ) : ℤ) *
      (if n = 0 then (0 : ℤ) else ((n - 1).stirlingSecond k : ℤ)) =
      (((k - 1) * (n - 1).stirlingSecond k : ℕ) : ℤ) := by
    split_ifs with hn0
    · subst hn0
      rcases k with _ | k'
      · simp
      · simp
    · simp [Nat.cast_mul]
  have hsum_eq : (∑ m ∈ Icc 1 k,
        coeff n (stirlingSecondSeries ℤ k *
          (C (m.choose 2 : ℤ) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)))) =
      ∑ j ∈ Icc 2 k, ((j.choose 2 *
        ∑ i ∈ Icc 3 (n - k), j ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : ℤ) := by
    have hpull : ∀ m : ℕ,
        coeff n (stirlingSecondSeries ℤ k *
          (C (m.choose 2 : ℤ) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1))) =
        ((m.choose 2 *
          ∑ i ∈ Icc 3 (n - k), m ^ (i - 3) * (n - i).stirlingSecond k : ℕ) : ℤ) := fun m ↦ by
      have hcomm : stirlingSecondSeries ℤ k *
          (C (m.choose 2 : ℤ) * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)) =
          C (m.choose 2 : ℤ) *
            (stirlingSecondSeries ℤ k * (X ^ 3 * invOfUnit (1 - C (m : ℤ) * X) 1)) := by ring
      rw [hcomm, coeff_C_mul, coeff_stirlingSecondSeries_mul_X_cube_mul_invOfUnit,
        Nat.cast_mul, Nat.cast_sum]
    simp_rw [hpull]
    symm
    refine sum_subset (Icc_subset_Icc_left (by omega : 1 ≤ 2)) fun m hm hnm ↦ ?_
    have hm1 : m = 1 := by
      rw [mem_Icc] at hm hnm
      omega
    subst hm1
    simp
  rw [hfirst, hsum_eq, ← Nat.cast_sum, ← Nat.cast_add] at hZ
  exact Int.ofNat.inj hZ

end Papers.arxiv_2401_01687
