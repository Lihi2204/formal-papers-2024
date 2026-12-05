module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Bufetov and Kailun Chen, "Local central limit theorem for Mallows measure",
arXiv:2409.10415 (v1), https://arxiv.org/abs/2409.10415. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Sum
public import TauCeti.Data.Finset.Inversions

import PaperLib.GroupTheory.Perm.LehmerCode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Mallows Measure, $q$-Exchangeability, and the Finite $q$-Shuffle Algorithm

This module formalizes Section 2.1 and Section 2.2 of Alexey Bufetov and Kailun Chen,
*Local central limit theorem for Mallows measure* (`arXiv:2409.10415v1`).

## Main declarations

* `Papers.arxiv_2409_10415.invCount`, `invCount_one`, `invCount_inv`,
  `invCount_mul_swap_adj_lt`, `invCount_mul_swap_adj_gt`, `invCount_swap_adj_mul_lt`,
  `invCount_swap_adj_mul_gt`: inversion count of a permutation on `Fin N` and its behavior under
  inversion and adjacent transpositions.
* `Papers.arxiv_2409_10415.mallowsNorm`, `mallowsWeight`, `sum_pow_invCount_eq_prod`,
  `sum_pow_invCount_eq_qFactorial`, `sum_mallowsWeight`, `mallowsMeasure`,
  `isProbabilityMeasure_mallowsMeasure`, `mallowsMeasure_singleton`,
  `mallowsMeasure_real_singleton`, `mallowsMeasure_real_set`, `mallowsMeasure_map_inv`:
  normalization constant $Y_N = \prod_{j=1}^N (1 - q)/(1 - q^j)$, permutation weights, partition
  function $\sum_{w \in S_N} q^{\mathrm{inv}(w)} = [N]_q!$, the probability measure
  $\mathcal{M}_N^q$, and its invariance under permutation inversion.
* `Papers.arxiv_2409_10415.mallowsWeight_mul_swap_adj_lt`, `mallowsWeight_mul_swap_adj_gt`,
  `mallowsWeight_unique_of_qExchangeable`, `mallowsMeasure_eq_iff_qExchangeable`,
  `existsUnique_mallowsMeasure_of_qExchangeable`: $q$-exchangeability equations and full `↔` and
  `∃!` characterizations of the Mallows probability measure.
* `Papers.arxiv_2409_10415.truncGeomWeight`, `truncGeomMeasure`,
  `isProbabilityMeasure_truncGeomMeasure`, `qShuffleEquiv`, `qShuffleRemaining`,
  `qShuffleStepChoice`, `qShuffleRemaining_eq_remainingVals`,
  `qShuffleStepChoice_eq_qShuffleEquiv`, `invCount_qShuffleEquiv`,
  `prod_truncGeomWeight_eq_mallowsWeight`, `map_qShuffleEquiv_pi_truncGeomMeasure`,
  `mallowsMeasure_nonvacuous_three`: truncated geometric probability measures $G_{n, q}$, the
  operational forward word-deletion $q$-shuffle construction and its agreement with `qShuffleEquiv`,
  product-measure pushforward to $\mathcal{M}_N^q$, and a concrete non-vacuity witness on `Fin 3`.

## Source correspondence

* `\label{ssec:MalDef}`: `invCount`, `mallowsNorm`, `mallowsWeight`,
  `sum_pow_invCount_eq_qFactorial`, `sum_mallowsWeight`, `mallowsMeasure`,
  `isProbabilityMeasure_mallowsMeasure`, `mallowsMeasure_map_inv`,
  `mallowsWeight_mul_swap_adj_lt`, `mallowsWeight_mul_swap_adj_gt`,
  `mallowsWeight_unique_of_qExchangeable`, `mallowsMeasure_eq_iff_qExchangeable`,
  `existsUnique_mallowsMeasure_of_qExchangeable`.
* `\label{ssec:q-shuffle}`: `truncGeomWeight`, `truncGeomMeasure`,
  `isProbabilityMeasure_truncGeomMeasure`, `qShuffleEquiv`, `qShuffleRemaining`,
  `qShuffleStepChoice`, `qShuffleRemaining_eq_remainingVals`,
  `qShuffleStepChoice_eq_qShuffleEquiv`, `invCount_qShuffleEquiv`,
  `prod_truncGeomWeight_eq_mallowsWeight`, `map_qShuffleEquiv_pi_truncGeomMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2409_10415

open scoped BigOperators
open MeasureTheory TauCeti TauCeti.BraidGroup

/-- Discrete measurable space on permutations of `Fin N`. -/
scoped instance instMeasurableSpacePermFin (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- Singleton measurability on permutations of `Fin N` with the discrete measurable space. -/
scoped instance instMeasurableSingletonClassPermFin (N : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩

/-! ### Section 2.1: Inversions and adjacent transpositions -/

section Inversions

/-- The number of inversions of a permutation `w` on `Fin N`, i.e., pairs `(i, j)` with
`i < j` and `w j < w i`. -/
def invCount {N : ℕ} (w : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.inversions w).card

/-- Definitional unfolding of `invCount`. -/
theorem invCount_def {N : ℕ} (w : Equiv.Perm (Fin N)) :
    invCount w = (Finset.univ.inversions w).card := rfl

/-- The identity permutation has zero inversions. -/
@[simp, grind =]
theorem invCount_one (N : ℕ) : invCount (1 : Equiv.Perm (Fin N)) = 0 := by
  have h : (1 : Equiv.Perm (Fin N)) = Equiv.refl (Fin N) := rfl
  simp [invCount_def, h]

/-- Inversion count is invariant under taking the inverse permutation. -/
@[simp, grind =]
theorem invCount_inv {N : ℕ} (w : Equiv.Perm (Fin N)) : invCount w⁻¹ = invCount w :=
  PaperLib.Equiv.Perm.card_inversions_inv w

/-- Right-multiplying `w` by an adjacent transposition `(i, j)` with `j = i + 1` and `w i < w j`
increases the inversion count by `1`. -/
theorem invCount_mul_swap_adj_lt {N : ℕ} (w : Equiv.Perm (Fin N)) {i j : Fin N}
    (hadj : j.val = i.val + 1) (hlt : w i < w j) :
    invCount (w * Equiv.swap i j) = invCount w + 1 := by
  have hk_lt : i.val < N - 1 := by omega
  let k : Fin (N - 1) := ⟨i.val, hk_lt⟩
  have hsk : strand k = i := Fin.ext (val_strand k)
  have hsks : strandSucc k = j := Fin.ext ((val_strandSucc k).trans hadj.symm)
  have hswap : Equiv.swap i j = (permCoxeterSystem N).simple k := by
    rw [permCoxeterSystem_simple, transposition_eq_swap, hsk, hsks]
  have hlt' : w (strand k) < w (strandSucc k) := by simpa [hsk, hsks] using hlt
  rw [invCount_def, ← Equiv.Perm.sum_lehmerCode_eq_card_inversions,
    invCount_def, ← Equiv.Perm.sum_lehmerCode_eq_card_inversions, hswap]
  simp_rw [Equiv.Perm.lehmerCode_mul_simple_of_lt hlt']
  calc
    ∑ x : Fin N,
        (if x = strand k then w.lehmerCode (strandSucc k) + 1
          else if x = strandSucc k then w.lehmerCode (strand k)
          else w.lehmerCode x)
      = ∑ x : Fin N,
          ((if x = strand k then 1 else 0) +
            (if x = strand k then w.lehmerCode (strandSucc k)
              else if x = strandSucc k then w.lehmerCode (strand k)
              else w.lehmerCode x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> omega
    _ = (∑ x : Fin N, if x = strand k then 1 else 0) +
          ∑ x : Fin N,
            (if x = strand k then w.lehmerCode (strandSucc k)
              else if x = strandSucc k then w.lehmerCode (strand k)
              else w.lehmerCode x) := Finset.sum_add_distrib
    _ = 1 + ∑ x : Fin N, w.lehmerCode x := by
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim,
          ← Equiv.sum_comp (Equiv.swap (strand k) (strandSucc k)) w.lehmerCode]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx1 : x = strand k
        · subst hx1; simp
        · by_cases hx2 : x = strandSucc k
          · subst hx2; simp [hx1]
          · simp [hx1, hx2, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    _ = (∑ x : Fin N, w.lehmerCode x) + 1 := Nat.add_comm 1 _

/-- Right-multiplying `w` by an adjacent transposition `(i, j)` with `j = i + 1` and `w j < w i`
decreases the inversion count by `1`. -/
theorem invCount_mul_swap_adj_gt {N : ℕ} (w : Equiv.Perm (Fin N)) {i j : Fin N}
    (hadj : j.val = i.val + 1) (hgt : w j < w i) :
    invCount (w * Equiv.swap i j) + 1 = invCount w := by
  have h1 := invCount_mul_swap_adj_lt (w * Equiv.swap i j) hadj (by simpa using hgt)
  simpa [mul_assoc] using h1.symm

/-- Left-multiplying `w` by an adjacent value transposition `(a, b)` with `b = a + 1` and
`w.symm a < w.symm b` increases the inversion count by `1`. -/
theorem invCount_swap_adj_mul_lt {N : ℕ} (w : Equiv.Perm (Fin N)) {a b : Fin N}
    (hadj : b.val = a.val + 1) (hlt : w.symm a < w.symm b) :
    invCount (Equiv.swap a b * w) = invCount w + 1 := by
  rw [← invCount_inv (Equiv.swap a b * w), mul_inv_rev, Equiv.swap_inv,
    invCount_mul_swap_adj_lt w⁻¹ hadj hlt, invCount_inv]

/-- Left-multiplying `w` by an adjacent value transposition `(a, b)` with `b = a + 1` and
`w.symm b < w.symm a` decreases the inversion count by `1`. -/
theorem invCount_swap_adj_mul_gt {N : ℕ} (w : Equiv.Perm (Fin N)) {a b : Fin N}
    (hadj : b.val = a.val + 1) (hgt : w.symm b < w.symm a) :
    invCount (Equiv.swap a b * w) + 1 = invCount w := by
  rw [← invCount_inv (Equiv.swap a b * w), ← invCount_inv w, mul_inv_rev, Equiv.swap_inv]
  exact invCount_mul_swap_adj_gt w⁻¹ hadj hgt

end Inversions

/-! ### Section 2.1: Mallows measure and $q$-exchangeability -/

section MallowsMeasure

private lemma tauCeti_qPochhammer_self_eq (q : ℝ) (N : ℕ) :
    qPochhammer q q N = (1 - q) ^ N * QAnalogue.qFactorial q N :=
  QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial q N

/-- The Mallows normalization constant $Y_N = \prod_{j=1}^{N} \frac{1 - q}{1 - q^j}$. -/
noncomputable def mallowsNorm (q : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N, (1 - q) / (1 - q ^ (j + 1))

/-- Definitional unfolding of `mallowsNorm`. -/
theorem mallowsNorm_def (q : ℝ) (N : ℕ) :
    mallowsNorm q N = ∏ j ∈ Finset.range N, (1 - q) / (1 - q ^ (j + 1)) := rfl

/-- Normalization constant for `N = 0`. -/
@[simp, grind =]
theorem mallowsNorm_zero (q : ℝ) : mallowsNorm q 0 = 1 := by simp [mallowsNorm_def]

/-- Step recurrence for `mallowsNorm`. -/
theorem mallowsNorm_succ (q : ℝ) (N : ℕ) :
    mallowsNorm q (N + 1) = mallowsNorm q N * ((1 - q) / (1 - q ^ (N + 1))) :=
  Finset.prod_range_succ (fun j ↦ (1 - q) / (1 - q ^ (j + 1))) N

/-- Relation between `mallowsNorm` and the finite $q$-Pochhammer symbol $(q; q)_N$. -/
theorem mallowsNorm_eq_one_sub_pow_div_qPochhammer (q : ℝ) (N : ℕ) :
    mallowsNorm q N = (1 - q) ^ N / qPochhammer q q N := by
  rw [mallowsNorm_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    qPochhammer_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pow_succ']

/-- For `0 ≤ q < 1`, the normalization constant `mallowsNorm q N` is strictly positive. -/
theorem mallowsNorm_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    0 < mallowsNorm q N := by
  rw [mallowsNorm_def]
  refine Finset.prod_pos fun j _ ↦ div_pos (sub_pos.mpr hq1) (sub_pos.mpr ?_)
  exact pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero j)

/-- For `0 ≤ q`, the normalization constant `mallowsNorm q N` is nonnegative. -/
theorem mallowsNorm_nonneg {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ) : 0 ≤ mallowsNorm q N := by
  rw [mallowsNorm_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  · rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (pow_le_one₀ hq0 hlt.le))
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr hgt.le) (sub_nonpos.mpr (one_le_pow₀ hgt.le))

/-- The Mallows weight $q^{\mathrm{inv}(w)} Y_N$ assigned to a permutation `w` on `Fin N`. -/
noncomputable def mallowsWeight (q : ℝ) {N : ℕ} (w : Equiv.Perm (Fin N)) : ℝ :=
  q ^ invCount w * mallowsNorm q N

/-- Definitional unfolding of `mallowsWeight`. -/
theorem mallowsWeight_def (q : ℝ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    mallowsWeight q w = q ^ invCount w * mallowsNorm q N := rfl

/-- For `0 ≤ q`, `mallowsWeight q w` is nonnegative. -/
theorem mallowsWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    0 ≤ mallowsWeight q w :=
  mul_nonneg (pow_nonneg hq0 _) (mallowsNorm_nonneg hq0 N)

/-- Taking the inverse permutation preserves `mallowsWeight`. -/
@[simp, grind =]
theorem mallowsWeight_inv (q : ℝ) {N : ℕ} (w : Equiv.Perm (Fin N)) :
    mallowsWeight q w⁻¹ = mallowsWeight q w := by
  simp [mallowsWeight_def]

/-- Partition function factorization $\sum_{w \in S_N} q^{\mathrm{inv}(w)} =
\prod_{i=0}^{N-1} \sum_{k=0}^{i} q^k$ via the inversion vector bijection. -/
theorem sum_pow_invCount_eq_prod (q : ℝ) (N : ℕ) :
    (∑ w : Equiv.Perm (Fin N), q ^ invCount w) =
      ∏ i ∈ Finset.range N, ∑ k ∈ Finset.range (i + 1), q ^ k := by
  have h1 : (∑ w : Equiv.Perm (Fin N), q ^ invCount w) =
      ∑ x : ∀ i : Fin (N - 1), Fin (i.val + 2),
        q ^ (∑ i : Fin (N - 1), (x i).val) := by
    rw [← Equiv.sum_comp (PaperLib.Equiv.Perm.inversionVecEquiv N).symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [invCount_def, ← PaperLib.Equiv.Perm.sum_inversionVec_eq_card_inversions,
      PaperLib.Equiv.Perm.inversionVec_inversionVecEquiv_symm]
  have h2 : (∑ x : ∀ i : Fin (N - 1), Fin (i.val + 2),
      q ^ (∑ i : Fin (N - 1), (x i).val)) =
      ∏ i : Fin (N - 1), ∑ k ∈ Finset.range (i.val + 2), q ^ k := by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Fintype.prod_sum (fun (i : Fin (N - 1)) (k : Fin (i.val + 2)) ↦ q ^ k.val)]
    exact Finset.prod_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun k ↦ q ^ k) (i.val + 2)
  rw [h1, h2]
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.prod_range_succ', Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.add_sub_cancel]
    exact Fin.prod_univ_eq_prod_range
      (fun i ↦ ∑ k ∈ Finset.range (i + 2), q ^ k) m

/-- Partition function identity $\sum_{w \in S_N} q^{\mathrm{inv}(w)} = [N]_q!$. -/
theorem sum_pow_invCount_eq_qFactorial (q : ℝ) (N : ℕ) :
    (∑ w : Equiv.Perm (Fin N), q ^ invCount w) = QAnalogue.qFactorial q N := by
  rw [sum_pow_invCount_eq_prod, QAnalogue.qFactorial_def]
  rfl

/-- For `0 ≤ q < 1`, the normalization constant equals the reciprocal of $[N]_q!$. -/
theorem mallowsNorm_eq_inv_qFactorial {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    mallowsNorm q N = (QAnalogue.qFactorial q N)⁻¹ := by
  have hpos : 0 < qPochhammer q q N := qPochhammer_pos hq1 hq0 hq1.le N
  rw [mallowsNorm_eq_one_sub_pow_div_qPochhammer, tauCeti_qPochhammer_self_eq]
  have hq_ne : (1 - q) ^ N ≠ 0 := pow_ne_zero N (sub_ne_zero.mpr hq1.ne')
  have hfac_ne : QAnalogue.qFactorial q N ≠ 0 := by
    intro h0
    rw [tauCeti_qPochhammer_self_eq, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  field_simp [hq_ne, hfac_ne]

/-- The Mallows weights sum to `1` for `0 ≤ q < 1`. -/
theorem sum_mallowsWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ w : Equiv.Perm (Fin N), mallowsWeight q w) = 1 := by
  simp_rw [mallowsWeight_def]
  rw [← Finset.sum_mul, sum_pow_invCount_eq_qFactorial,
    mallowsNorm_eq_inv_qFactorial hq0 hq1 N]
  have hne : QAnalogue.qFactorial q N ≠ 0 := by
    intro h0
    have hpos : 0 < qPochhammer q q N := qPochhammer_pos hq1 hq0 hq1.le N
    rw [tauCeti_qPochhammer_self_eq, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact mul_inv_cancel₀ hne

/-- The Mallows measure $\mathcal{M}_N^q$ on `Equiv.Perm (Fin N)` as a finite weighted sum of
Dirac point masses. -/
noncomputable def mallowsMeasure (q : ℝ) (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  ∑ w : Equiv.Perm (Fin N), ENNReal.ofReal (mallowsWeight q w) • Measure.dirac w

/-- For `0 ≤ q < 1`, `mallowsMeasure q N` is a probability measure on `Equiv.Perm (Fin N)`. -/
theorem isProbabilityMeasure_mallowsMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    IsProbabilityMeasure (mallowsMeasure q N) := by
  refine ⟨?_⟩
  rw [mallowsMeasure]
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ mallowsWeight_nonneg hq0 w),
    sum_mallowsWeight hq0 hq1 N, ENNReal.ofReal_one]

/-- The real measure of a singleton `{w}` under `mallowsMeasure q N` equals `mallowsWeight q w`. -/
theorem mallowsMeasure_real_singleton {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ) (w : Equiv.Perm (Fin N)) :
    (mallowsMeasure q N).real {w} = mallowsWeight q w := by
  rw [Measure.real, mallowsMeasure]
  simp only [sum_apply, smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
    Set.indicator_singleton, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · simp [ENNReal.toReal_ofReal (mallowsWeight_nonneg hq0 w)]
  · intro u _ hu
    simp [Pi.single_eq_of_ne hu]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

/-- The real measure of a decidable subset `S` under `mallowsMeasure q N` is the sum of
`mallowsWeight q w` over `w ∈ S`. -/
theorem mallowsMeasure_real_set {q : ℝ} (hq0 : 0 ≤ q) (N : ℕ)
    (S : Set (Equiv.Perm (Fin N))) [DecidablePred (· ∈ S)] :
    (mallowsMeasure q N).real S = ∑ w ∈ Finset.univ.filter (· ∈ S), mallowsWeight q w := by
  have hmeas : MeasurableSet S := trivial
  rw [Measure.real, mallowsMeasure]
  simp only [sum_apply, smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
    smul_eq_mul]
  rw [ENNReal.toReal_sum (fun w _ ↦ by by_cases hw : w ∈ S <;> simp [hw]), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ S
  · simp [hw, ENNReal.toReal_ofReal (mallowsWeight_nonneg hq0 w)]
  · simp [hw]

/-- First $q$-exchangeability identity: swapping adjacent positions `i < j = i + 1` with `w i < w j`
multiplies `mallowsWeight q` by `q`. -/
theorem mallowsWeight_mul_swap_adj_lt (q : ℝ) {N : ℕ} (w : Equiv.Perm (Fin N)) {i j : Fin N}
    (hadj : j.val = i.val + 1) (hlt : w i < w j) :
    mallowsWeight q (w * Equiv.swap i j) = q * mallowsWeight q w := by
  rw [mallowsWeight_def, mallowsWeight_def, invCount_mul_swap_adj_lt w hadj hlt,
    pow_succ', mul_assoc]

/-- Second $q$-exchangeability identity: swapping adjacent positions `i < j = i + 1` with
`w j < w i` satisfies `mallowsWeight q w = q * mallowsWeight q (w * Equiv.swap i j)`. -/
theorem mallowsWeight_mul_swap_adj_gt (q : ℝ) {N : ℕ} (w : Equiv.Perm (Fin N)) {i j : Fin N}
    (hadj : j.val = i.val + 1) (hgt : w j < w i) :
    mallowsWeight q w = q * mallowsWeight q (w * Equiv.swap i j) := by
  have h1 := mallowsWeight_mul_swap_adj_lt q (w * Equiv.swap i j) hadj (by simpa using hgt)
  simpa [mul_assoc] using h1

private lemma exists_adj_descent_of_ne_one {N : ℕ} {w : Equiv.Perm (Fin N)} (hw : w ≠ 1) :
    ∃ i : Fin N, ∃ h : i.val + 1 < N, w ⟨i.val + 1, h⟩ < w i := by
  by_contra hno
  push Not at hno
  have hmono : Monotone w := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have hb1 : a.val + d < N := by omega
      let b' : Fin N := ⟨a.val + d, hb1⟩
      have hb'_val : b'.val = a.val + d := rfl
      have hb_eq : b = ⟨b'.val + 1, by omega⟩ := Fin.ext (by omega)
      have h1 : w a ≤ w b' := ih (b := b') (Fin.le_def.mpr (by omega)) hb'_val
      have h2 : w b' ≤ w b := by
        rw [hb_eq]
        exact hno b' (by omega)
      exact h1.trans h2
  have hinv0 : invCount w = 0 := by
    rw [invCount_def, Finset.inversions_eq_empty_of_monotone hmono, Finset.card_empty]
  have hleh0 : ∀ i : Fin N, w.lehmerCode i = 0 := by
    have hsum := w.sum_lehmerCode_eq_card_inversions
    rw [← invCount_def, hinv0, Finset.sum_eq_zero_iff] at hsum
    exact fun i ↦ hsum i (Finset.mem_univ i)
  exact hw (Equiv.Perm.lehmerCode_eq_zero_iff.mp hleh0)

/-- Uniqueness of the Mallows probability weights under $q$-exchangeability. -/
theorem mallowsWeight_unique_of_qExchangeable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N : ℕ}
    (p : Equiv.Perm (Fin N) → ℝ) (hsum : (∑ w : Equiv.Perm (Fin N), p w) = 1)
    (hexch : ∀ (w : Equiv.Perm (Fin N)) (i j : Fin N),
      j.val = i.val + 1 → w i < w j → p (w * Equiv.swap i j) = q * p w) :
    p = mallowsWeight q := by
  have hpow : ∀ (k : ℕ) (w : Equiv.Perm (Fin N)), invCount w = k → p w = q ^ k * p 1 := by
    intro k
    induction k with
    | zero =>
      intro w hk
      have hleh0 : ∀ i : Fin N, w.lehmerCode i = 0 := by
        have hs := w.sum_lehmerCode_eq_card_inversions
        rw [← invCount_def, hk, Finset.sum_eq_zero_iff] at hs
        exact fun i ↦ hs i (Finset.mem_univ i)
      obtain rfl : w = 1 := Equiv.Perm.lehmerCode_eq_zero_iff.mp hleh0
      simp
    | succ k ih =>
      intro w hk
      have hw1 : w ≠ 1 := by
        rintro rfl
        rw [invCount_one] at hk
        omega
      obtain ⟨i, hi, hgt⟩ := exists_adj_descent_of_ne_one hw1
      let j : Fin N := ⟨i.val + 1, hi⟩
      let w' : Equiv.Perm (Fin N) := w * Equiv.swap i j
      have hinv' : invCount w' = k := by
        have h1 : invCount w' + 1 = invCount w := invCount_mul_swap_adj_gt w (j := j) rfl hgt
        omega
      have hlt' : w' i < w' j := by
        simpa [w'] using hgt
      have hstep := hexch w' i j rfl hlt'
      have hw_eq : w' * Equiv.swap i j = w := by simp [w', mul_assoc]
      rw [hw_eq, ih w' hinv'] at hstep
      rw [hstep, pow_succ', mul_assoc]
  have hp1 : p 1 = mallowsNorm q N := by
    have h1 : (∑ w : Equiv.Perm (Fin N), p w) =
        (∑ w : Equiv.Perm (Fin N), q ^ invCount w) * p 1 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ ↦ hpow (invCount w) w rfl
    rw [hsum, sum_pow_invCount_eq_qFactorial] at h1
    have hfac_ne : QAnalogue.qFactorial q N ≠ 0 := by
      intro h0
      have hpos : 0 < qPochhammer q q N := qPochhammer_pos hq1 hq0 hq1.le N
      rw [tauCeti_qPochhammer_self_eq, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [mallowsNorm_eq_inv_qFactorial hq0 hq1 N]
    exact eq_inv_of_mul_eq_one_right h1.symm
  funext w
  rw [hpow (invCount w) w rfl, hp1, mallowsWeight_def]

private lemma measure_perm_ext {N : ℕ} {μ ν : Measure (Equiv.Perm (Fin N))}
    (h : ∀ w : Equiv.Perm (Fin N), μ {w} = ν {w}) : μ = ν := by
  ext S _
  classical
  let F : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ w ∈ F, ({w} : Set (Equiv.Perm (Fin N))) := by
    ext w
    simp [F]
  have hdisj : (F : Set (Equiv.Perm (Fin N))).PairwiseDisjoint
      (fun w : Equiv.Perm (Fin N) ↦ ({w} : Set (Equiv.Perm (Fin N)))) := by
    intro u _ v _ huv
    exact Set.disjoint_singleton.mpr huv
  rw [hS, measure_biUnion_finset hdisj (fun _ _ ↦ trivial),
    measure_biUnion_finset hdisj (fun _ _ ↦ trivial)]
  exact Finset.sum_congr rfl fun w _ ↦ h w

/-- The `ENNReal` measure of a singleton `{w}` under `mallowsMeasure q N`. -/
theorem mallowsMeasure_singleton (q : ℝ) (N : ℕ) (w : Equiv.Perm (Fin N)) :
    mallowsMeasure q N {w} = ENNReal.ofReal (mallowsWeight q w) := by
  rw [mallowsMeasure]
  simp only [sum_apply, smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
    Set.indicator_singleton, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ hu
    simp [Pi.single_eq_of_ne hu]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

/-- Invariance of the Mallows measure $\mathcal{M}_N^q$ under permutation inversion
$\omega \mapsto \omega^{-1}$. -/
theorem mallowsMeasure_map_inv (q : ℝ) (N : ℕ) :
    Measure.map Inv.inv (mallowsMeasure q N) = mallowsMeasure q N := by
  refine measure_perm_ext fun w ↦ ?_
  have hmeas : Measurable (Inv.inv : Equiv.Perm (Fin N) → Equiv.Perm (Fin N)) :=
    fun _ _ ↦ trivial
  have hpre : (Inv.inv : Equiv.Perm (Fin N) → Equiv.Perm (Fin N)) ⁻¹' {w} = {w⁻¹} := by
    ext u
    simp
  rw [Measure.map_apply hmeas trivial, hpre, mallowsMeasure_singleton, mallowsMeasure_singleton,
    mallowsWeight_inv]

/-- Measure-level $q$-exchangeability characterization: for `0 ≤ q < 1`, a measure `μ` on
`Equiv.Perm (Fin N)` equals `mallowsMeasure q N` if and only if `μ` is a probability measure
satisfying the adjacent-transposition $q$-exchangeability relation. -/
theorem mallowsMeasure_eq_iff_qExchangeable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N : ℕ}
    (μ : Measure (Equiv.Perm (Fin N))) :
    μ = mallowsMeasure q N ↔
      IsProbabilityMeasure μ ∧
        ∀ (w : Equiv.Perm (Fin N)) (i j : Fin N),
          j.val = i.val + 1 → w i < w j →
            μ.real {w * Equiv.swap i j} = q * μ.real {w} := by
  constructor
  · rintro rfl
    refine ⟨isProbabilityMeasure_mallowsMeasure hq0 hq1 N, ?_⟩
    intro w i j hadj hlt
    rw [mallowsMeasure_real_singleton hq0 N (w * Equiv.swap i j),
      mallowsMeasure_real_singleton hq0 N w]
    exact mallowsWeight_mul_swap_adj_lt q w hadj hlt
  · rintro ⟨hprob, hexch⟩
    have hsum : (∑ w : Equiv.Perm (Fin N), μ.real {w}) = 1 := by
      have huniv : (Set.univ : Set (Equiv.Perm (Fin N))) =
          ⋃ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
            ({w} : Set (Equiv.Perm (Fin N))) := by
        ext w
        simp
      have hdisj : ((Finset.univ : Finset (Equiv.Perm (Fin N))) :
          Set (Equiv.Perm (Fin N))).PairwiseDisjoint
          (fun w : Equiv.Perm (Fin N) ↦ ({w} : Set (Equiv.Perm (Fin N)))) := by
        intro u _ v _ huv
        exact Set.disjoint_singleton.mpr huv
      have htop : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), μ {w} ≠ ⊤ :=
        fun w _ ↦ measure_ne_top μ {w}
      have h1 : μ Set.univ = ∑ w : Equiv.Perm (Fin N), μ {w} := by
        rw [huniv, measure_biUnion_finset hdisj (fun _ _ ↦ trivial)]
      have h2 := congrArg ENNReal.toReal h1
      rw [hprob.measure_univ, ENNReal.toReal_one, ENNReal.toReal_sum htop] at h2
      exact h2.symm
    have hp : (fun w : Equiv.Perm (Fin N) ↦ μ.real {w}) = mallowsWeight q :=
      mallowsWeight_unique_of_qExchangeable hq0 hq1 (fun w ↦ μ.real {w}) hsum hexch
    refine measure_perm_ext fun w ↦ ?_
    rw [mallowsMeasure_singleton, ← congrFun hp w, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ {w})]

/-- Existence and uniqueness (`∃!`) of the Mallows probability measure under
$q$-exchangeability for `0 ≤ q < 1`. -/
theorem existsUnique_mallowsMeasure_of_qExchangeable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    ∃! μ : Measure (Equiv.Perm (Fin N)),
      IsProbabilityMeasure μ ∧
        ∀ (w : Equiv.Perm (Fin N)) (i j : Fin N),
          j.val = i.val + 1 → w i < w j →
            μ.real {w * Equiv.swap i j} = q * μ.real {w} := by
  refine ⟨mallowsMeasure q N, (mallowsMeasure_eq_iff_qExchangeable hq0 hq1 _).mp rfl, ?_⟩
  intro μ hμ
  exact (mallowsMeasure_eq_iff_qExchangeable hq0 hq1 μ).mpr hμ

end MallowsMeasure

/-! ### Section 2.2: The finite $q$-shuffle algorithm -/

section QShuffle

/-- The truncated geometric probability mass $G_{n, q}(k) = \frac{q^k (1 - q)}{1 - q^n}$ on
`Fin n` (0-indexed). -/
noncomputable def truncGeomWeight (q : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  q ^ k.val * (1 - q) / (1 - q ^ n)

/-- Definitional unfolding of `truncGeomWeight`. -/
theorem truncGeomWeight_def (q : ℝ) (n : ℕ) (k : Fin n) :
    truncGeomWeight q n k = q ^ k.val * (1 - q) / (1 - q ^ n) := rfl

/-- For `0 ≤ q < 1`, every truncated geometric weight `truncGeomWeight q n k` is nonnegative. -/
theorem truncGeomWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n : ℕ} (k : Fin n) :
    0 ≤ truncGeomWeight q n k := by
  rw [truncGeomWeight_def]
  have hn : 0 < n := k.pos
  have hden : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ hq0 hq1 hn.ne')
  exact div_nonneg (mul_nonneg (pow_nonneg hq0 k.val) (sub_nonneg.mpr hq1.le)) hden.le

/-- For `0 ≤ q < 1` and `0 < n`, the truncated geometric weights on `Fin n` sum to `1`. -/
theorem sum_truncGeomWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n : ℕ} (hn : 0 < n) :
    (∑ k : Fin n, truncGeomWeight q n k) = 1 := by
  simp_rw [truncGeomWeight_def, ← Finset.sum_div, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
  change QAnalogue.qInt q n * (1 - q) / (1 - q ^ n) = 1
  rw [mul_comm, QAnalogue.one_sub_mul_qInt]
  exact div_self (sub_ne_zero.mpr (pow_lt_one₀ hq0 hq1 hn.ne').ne')

/-- The truncated geometric measure $G_{n, q}$ on `Fin n` as a weighted sum of Dirac point
masses. -/
noncomputable def truncGeomMeasure (q : ℝ) (n : ℕ) : Measure (Fin n) :=
  ∑ k : Fin n, ENNReal.ofReal (truncGeomWeight q n k) • Measure.dirac k

/-- Singleton evaluation of `truncGeomMeasure q n`. -/
theorem truncGeomMeasure_singleton (q : ℝ) {n : ℕ} (k : Fin n) :
    truncGeomMeasure q n {k} = ENNReal.ofReal (truncGeomWeight q n k) := by
  rw [truncGeomMeasure]
  simp only [sum_apply, smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
    Set.indicator_singleton, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- For `0 ≤ q < 1` and `0 < n`, `truncGeomMeasure q n` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_truncGeomMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n : ℕ}
    (hn : 0 < n) : IsProbabilityMeasure (truncGeomMeasure q n) := by
  refine ⟨?_⟩
  rw [truncGeomMeasure]
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ truncGeomWeight_nonneg hq0 hq1 k),
    sum_truncGeomWeight hq0 hq1 hn, ENNReal.ofReal_one]

/-- The finite $q$-shuffle bijection mapping a tuple of step choices
`ξ : ∀ k : Fin N, Fin (N - k.val)` to the permutation in `Equiv.Perm (Fin N)` whose Lehmer code
equals `ξ`. -/
noncomputable def qShuffleEquiv (N : ℕ) :
    (∀ k : Fin N, Fin (N - k.val)) ≃ Equiv.Perm (Fin N) where
  toFun ξ := (Equiv.Perm.lehmerCodeEquiv N).symm ⟨fun k ↦ (ξ k).val, fun k ↦ (ξ k).isLt⟩
  invFun w k := ⟨w.lehmerCode k, w.lehmerCode_lt k⟩
  left_inv ξ := funext fun k ↦ Fin.ext <|
    congrFun (Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm
      ⟨fun k ↦ (ξ k).val, fun k ↦ (ξ k).isLt⟩) k
  right_inv w := (Equiv.Perm.lehmerCodeEquiv N).symm_apply_apply w

/-- The Lehmer code of `qShuffleEquiv N ξ` recovers `ξ`. -/
@[simp, grind =]
theorem lehmerCode_qShuffleEquiv {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) (k : Fin N) :
    (qShuffleEquiv N ξ).lehmerCode k = (ξ k).val :=
  congrFun (Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm
    ⟨fun k ↦ (ξ k).val, fun k ↦ (ξ k).isLt⟩) k

/-- Recursive forward state of the finite $q$-shuffle word-deletion algorithm: starting from
`Finset.univ : Finset (Fin N)` in increasing order, step `m` selects the `(ξ m)`-th smallest
remaining element and removes it from the remaining pool. -/
def qShuffleRemainingAux (N : ℕ) (ξ : ∀ k : Fin N, Fin (N - k.val)) :
    ∀ m : ℕ, m ≤ N → {s : Finset (Fin N) // s.card = N - m}
  | 0, _ => ⟨Finset.univ, by simp⟩
  | m + 1, hm1 =>
    let prev := qShuffleRemainingAux N ξ m (Nat.le_of_succ_le hm1)
    let chosen := prev.1.orderEmbOfFin prev.2 (ξ ⟨m, hm1⟩)
    ⟨prev.1.erase chosen, by
      have hmem : chosen ∈ prev.1 := Finset.orderEmbOfFin_mem prev.1 prev.2 (ξ ⟨m, hm1⟩)
      rw [Finset.card_erase_of_mem hmem, prev.2]
      omega⟩

/-- The finset of remaining elements after `m` deletions in the operational finite $q$-shuffle
algorithm on `Fin N`. -/
def qShuffleRemaining {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) {m : ℕ} (hm : m ≤ N) :
    Finset (Fin N) :=
  (qShuffleRemainingAux N ξ m hm).1

/-- The element selected at step `k : Fin N` by the operational finite $q$-shuffle word-deletion
algorithm: the `(ξ k)`-th element from the left among `qShuffleRemaining ξ k.isLt.le`. -/
def qShuffleStepChoice {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) (k : Fin N) : Fin N :=
  let rem := qShuffleRemainingAux N ξ k.val k.isLt.le
  rem.1.orderEmbOfFin rem.2 (ξ k)

/-- Initial pool of `qShuffleRemaining` at `m = 0`. -/
@[simp, grind =]
theorem qShuffleRemaining_zero {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) :
    qShuffleRemaining ξ (Nat.zero_le N) = Finset.univ := rfl

/-- Step-by-step word-deletion transition of `qShuffleRemaining`: after step `k`, the remaining
pool is obtained by erasing `qShuffleStepChoice ξ k`. -/
theorem qShuffleRemaining_succ {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) (k : Fin N) :
    qShuffleRemaining ξ (Nat.succ_le_of_lt k.isLt) =
      (qShuffleRemaining ξ k.isLt.le).erase (qShuffleStepChoice ξ k) := rfl

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} (hst : s = t)
    {n : ℕ} (hs : s.card = n) (ht : t.card = n) (i : Fin n) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst
  rfl

/-- At every step `m ≤ N`, the operational $q$-shuffle pool `qShuffleRemaining ξ hm` coincides
with the remaining-value finset `(qShuffleEquiv N ξ).remainingVals m`. -/
theorem qShuffleRemaining_eq_remainingVals {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) :
    ∀ (m : ℕ) (hm : m ≤ N), qShuffleRemaining ξ hm = (qShuffleEquiv N ξ).remainingVals m
  | 0, _ => ((qShuffleEquiv N ξ).remainingVals_zero).symm
  | m + 1, hm1 => by
    set w : Equiv.Perm (Fin N) := qShuffleEquiv N ξ
    let k : Fin N := ⟨m, hm1⟩
    have hm : m ≤ N := Nat.le_of_succ_le hm1
    have ih : qShuffleRemaining ξ hm = w.remainingVals m :=
      qShuffleRemaining_eq_remainingVals ξ m hm
    have hchoice : qShuffleStepChoice ξ k = w k := by
      have hemb : (qShuffleRemainingAux N ξ m hm).1.orderEmbOfFin
            (qShuffleRemainingAux N ξ m hm).2 (ξ k) =
          w.remainingVal hm (ξ k) :=
        orderEmbOfFin_congr ih (qShuffleRemainingAux N ξ m hm).2 (w.card_remainingVals hm) (ξ k)
      change (qShuffleRemainingAux N ξ m hm).1.orderEmbOfFin
        (qShuffleRemainingAux N ξ m hm).2 (ξ k) = w k
      rw [hemb]
      have hwk_mem : w k ∈ (w.remainingVals m : Set (Fin N)) := by
        exact Finset.mem_coe.mpr ((w.apply_mem_remainingVals_iff m k).mpr le_rfl)
      rw [← w.range_remainingVal hm] at hwk_mem
      obtain ⟨j, hj⟩ := hwk_mem
      have hj_val : j.val = (ξ k).val := by
        rw [← w.card_filter_lt_remainingVal hm j, hj]
        change ((w.remainingVals k.val).filter fun x ↦ x < w k).card = (ξ k).val
        rw [← w.lehmerCode_eq_card_lt_remainingVals k, lehmerCode_qShuffleEquiv ξ k]
      have hj_eq : j = ξ k := Fin.ext hj_val
      rw [← hj_eq, hj]
    change (qShuffleRemaining ξ hm).erase (qShuffleStepChoice ξ k) = w.remainingVals (m + 1)
    rw [ih, hchoice]
    ext x
    simp only [Finset.mem_erase, Equiv.Perm.mem_remainingVals_iff]
    constructor
    · rintro ⟨hne, hle⟩
      have hne_idx : (w.symm x).val ≠ m := by
        intro heq
        apply hne
        have hsymm : w.symm x = k := Fin.ext heq
        rw [← hsymm, w.apply_symm_apply]
      omega
    · intro hle1
      refine ⟨?_, by omega⟩
      rintro rfl
      have hsymm : (w.symm (w k)).val = m := by
        rw [w.symm_apply_apply]
      omega

/-- The operational word-deletion step choice `qShuffleStepChoice ξ k` agrees with
`qShuffleEquiv N ξ k` for every `k : Fin N`. -/
theorem qShuffleStepChoice_eq_qShuffleEquiv {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val))
    (k : Fin N) :
    qShuffleStepChoice ξ k = qShuffleEquiv N ξ k := by
  set w : Equiv.Perm (Fin N) := qShuffleEquiv N ξ
  have hm : k.val ≤ N := k.isLt.le
  have hrem : qShuffleRemaining ξ hm = w.remainingVals k.val :=
    qShuffleRemaining_eq_remainingVals ξ k.val hm
  have hemb : qShuffleStepChoice ξ k = w.remainingVal hm (ξ k) :=
    orderEmbOfFin_congr hrem (qShuffleRemainingAux N ξ k.val hm).2
      (w.card_remainingVals hm) (ξ k)
  rw [hemb]
  have hwk_mem : w k ∈ (w.remainingVals k.val : Set (Fin N)) :=
    Finset.mem_coe.mpr ((w.apply_mem_remainingVals_iff k.val k).mpr le_rfl)
  rw [← w.range_remainingVal hm] at hwk_mem
  obtain ⟨j, hj⟩ := hwk_mem
  have hj_val : j.val = (ξ k).val := by
    rw [← w.card_filter_lt_remainingVal hm j, hj, ← w.lehmerCode_eq_card_lt_remainingVals k,
      lehmerCode_qShuffleEquiv ξ k]
  have hj_eq : j = ξ k := Fin.ext hj_val
  rw [← hj_eq, hj]

/-- The inversion count of `qShuffleEquiv N ξ` equals the sum of the step choices
`∑ k, (ξ k).val`. -/
theorem invCount_qShuffleEquiv {N : ℕ} (ξ : ∀ k : Fin N, Fin (N - k.val)) :
    invCount (qShuffleEquiv N ξ) = ∑ k : Fin N, (ξ k).val := by
  rw [invCount_def, ← Equiv.Perm.sum_lehmerCode_eq_card_inversions]
  exact Finset.sum_congr rfl fun k _ ↦ lehmerCode_qShuffleEquiv ξ k

/-- The product of independent truncated geometric weights under `qShuffleEquiv N` equals the
Mallows weight of the resulting permutation. -/
theorem prod_truncGeomWeight_eq_mallowsWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ)
    (ξ : ∀ k : Fin N, Fin (N - k.val)) :
    (∏ k : Fin N, truncGeomWeight q (N - k.val) (ξ k)) =
      mallowsWeight q (qShuffleEquiv N ξ) := by
  have hpos := mallowsNorm_pos hq0 hq1 N
  simp_rw [truncGeomWeight_def, mul_div_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← invCount_qShuffleEquiv ξ,
    mallowsWeight_def]
  congr 1
  rw [mallowsNorm_def, Fin.prod_univ_eq_prod_range
    (fun k ↦ (1 - q) / (1 - q ^ (N - k))) N]
  refine Finset.prod_bij (fun k _ ↦ N - 1 - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_range.mp hk₁
      have := Finset.mem_range.mp hk₂
      omega)
    (fun j hj ↦ ⟨N - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
      have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ ?_)
  have := Finset.mem_range.mp hk
  congr 3
  omega

/-- Measure-level exact sampling theorem for the finite $q$-shuffle algorithm: for `0 ≤ q < 1`,
pushing forward the product measure $\bigotimes_{k=0}^{N-1} G_{N-k, q}$ along `qShuffleEquiv N`
yields `mallowsMeasure q N`. -/
theorem map_qShuffleEquiv_pi_truncGeomMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    Measure.map (qShuffleEquiv N)
      (Measure.pi fun k : Fin N ↦ truncGeomMeasure q (N - k.val)) =
    mallowsMeasure q N := by
  have hprob : ∀ k : Fin N, IsProbabilityMeasure (truncGeomMeasure q (N - k.val)) :=
    fun k ↦ isProbabilityMeasure_truncGeomMeasure hq0 hq1 (Nat.sub_pos_of_lt k.isLt)
  have hmeas : Measurable (qShuffleEquiv N) := Measurable.of_discrete
  refine measure_perm_ext fun w ↦ ?_
  have hpre : (qShuffleEquiv N) ⁻¹' ({w} : Set (Equiv.Perm (Fin N))) =
      {(qShuffleEquiv N).symm w} := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← Equiv.eq_symm_apply]
  rw [Measure.map_apply hmeas trivial, hpre, Measure.pi_singleton, mallowsMeasure_singleton]
  simp_rw [truncGeomMeasure_singleton q]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ truncGeomWeight_nonneg hq0 hq1 _),
    prod_truncGeomWeight_eq_mallowsWeight hq0 hq1 N ((qShuffleEquiv N).symm w),
    Equiv.apply_symm_apply]

/-- Concrete non-vacuity witness on `Fin 3` at $q = 1 / 2$: `mallowsMeasure (1 / 2) 3` is a
probability measure assigning strictly positive distinct weights to `1` and `Equiv.swap 0 2`,
pushing forward the truncated geometric product measure yields `mallowsMeasure (1 / 2) 3`, and
the operational $q$-shuffle on maximal step choices reverses `(0, 1, 2)` to `(2, 1, 0)`. -/
theorem mallowsMeasure_nonvacuous_three :
    IsProbabilityMeasure (mallowsMeasure (1 / 2) 3) ∧
      0 < (mallowsMeasure (1 / 2) 3).real {Equiv.swap (0 : Fin 3) 2} ∧
      (mallowsMeasure (1 / 2) 3).real {Equiv.swap (0 : Fin 3) 2} <
        (mallowsMeasure (1 / 2) 3).real {(1 : Equiv.Perm (Fin 3))} ∧
      Measure.map (qShuffleEquiv 3)
        (Measure.pi fun k : Fin 3 ↦ truncGeomMeasure (1 / 2) (3 - k.val)) =
        mallowsMeasure (1 / 2) 3 ∧
      (∀ k : Fin 3,
        (qShuffleStepChoice (fun j : Fin 3 ↦ (⟨2 - j.val, by omega⟩ : Fin (3 - j.val))) k).val =
          2 - k.val) := by
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hnorm_pos : 0 < mallowsNorm (1 / 2) 3 := mallowsNorm_pos hq0 hq1 3
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hinv_pos : 0 < invCount σ := by
    rw [invCount_def, ← σ.sum_lehmerCode_eq_card_inversions]
    decide
  have hpow_lt : (1 / 2 : ℝ) ^ invCount σ < 1 :=
    pow_lt_one₀ hq0 hq1 hinv_pos.ne'
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ invCount σ :=
    pow_pos (by norm_num) (invCount σ)
  refine ⟨isProbabilityMeasure_mallowsMeasure hq0 hq1 3, ?_, ?_,
    map_qShuffleEquiv_pi_truncGeomMeasure hq0 hq1 3, ?_⟩
  · rw [mallowsMeasure_real_singleton hq0 3 σ, mallowsWeight_def]
    exact mul_pos hpow_pos hnorm_pos
  · rw [mallowsMeasure_real_singleton hq0 3 σ, mallowsMeasure_real_singleton hq0 3 1,
      mallowsWeight_def, mallowsWeight_def, invCount_one, pow_zero, one_mul]
    exact mul_lt_of_lt_one_left hnorm_pos hpow_lt
  · intro k
    let ξ : ∀ j : Fin 3, Fin (3 - j.val) := fun j ↦ ⟨2 - j.val, by omega⟩
    have hξ : ξ = (qShuffleEquiv 3).symm σ := by
      funext j
      apply Fin.ext
      change 2 - j.val = σ.lehmerCode j
      revert j
      decide
    change (qShuffleStepChoice ξ k).val = 2 - k.val
    rw [qShuffleStepChoice_eq_qShuffleEquiv, hξ, Equiv.apply_symm_apply]
    revert k
    decide

end QShuffle

end Papers.arxiv_2409_10415
