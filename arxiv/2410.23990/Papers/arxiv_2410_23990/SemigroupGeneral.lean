module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefan Kuhlmann, Timm Oertel, and Robert Weismantel, "Sparse Approximation in Lattices and
Semigroups", arXiv:2410.23990, https://arxiv.org/abs/2410.23990v3 (Mathematical Programming,
DOI: 10.1007/s10107-026-02340-6). Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2410_23990.Defs

import PaperLib.LinearAlgebra.Matrix.IntegerLattice
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_23990.Combinatorics

/-!
# General Simplicial Semigroup Sparse Approximation Bounds

Formalizes Sections 4 and 5 of Kuhlmann, Oertel, and Weismantel, *Sparse Approximation in
Lattices and Semigroups* (`arXiv:2410.23990`), establishing exponential sparsity bounds for
integer semigroups generated inside a pointed simplicial cone spanned by an invertible integer
basis $B = (a_1, \dots, a_m)$. Example 3 (`ex3Matrix`, `ex3Target`, `ex3_lower_bound`,
`ex3_bound_le_appBasis`) and `semigroup_general_joint_witness` live in
`SemigroupGeneralExamples.lean`.

## Main declarations

* `smallSemigroupSet`: the finite set $S$ of small non-basis combinations with coefficient sum at
  most $|\det B|$.
* `lemma_general_semigroup_small_vectors`: reduction of `appBasis` to `smallSemigroupSet`.
* `thm_semigroup_approx_n_sub_one`: single-step pigeonhole and antichain bound on `appSemigroup`
  and `appBasis` for $k = n - 1$.
* `thm_semigroup_general_bound`: iterated exponential decay bound for all $m \le k \le n$.
* `two_div_two_rpow_inv_sub_one_le`, `two_div_two_rpow_inv_sub_one_isBigO`:
  $2 / (2^{1/m} - 1) \le (2 / \log 2) m = \mathcal{O}(m)$.
* `cor_semigroup_approx_to_exact`, `cor_semigroup_approx_to_exact_literal_counterexample`:
  exactness threshold $\mathrm{app}_{n-1}(A) = 0$ when
  $n \ge m + m \log_2(2 \mu^{(m-1)/m} |\det B|^{(2m-1)/m})$ under the simplicial cone
  hypothesis, together with the counterexample refuting the literal `.tex:427` wording.
* Note: Example 3 (`ex3Matrix`, `ex3Target`, `ex3_lower_bound`, `ex3_bound_le_appBasis`) and
  `semigroup_general_joint_witness` live in `SemigroupGeneralExamples.lean`.

## Source correspondence

From `sparse_approximation2.tex`:
* Section 4 (`\label{thm_semigroup_approx_n-1}`, lines 372–449; Example 3 on lines 450–472 is
  formalized in `SemigroupGeneralExamples.lean`).
* Section 5 (`\label{lemma_general_semigroup_small_vectors}`, proofs of Theorems 5 and 6,
  lines 473–583).

## Formalization Notes

* `sparse_approximation2.tex:427`: the literal cone
  hypothesis is printed as `\ba_i \in \pos\{\ba_1, \ldots, \ba_n\}` for all `i \in [n]`, which
  holds tautologically and is disproved by `cor_semigroup_approx_to_exact_literal_counterexample`.
  Per `.tex:448`, `cor_semigroup_approx_to_exact` uses the intended simplicial hypothesis
  `\ba_i \in \pos\{\ba_1, \ldots, \ba_m\}`.
* `sparse_approximation2.tex:435, 441` (proof of Corollary 2): `\cap \Z^n` should be `\cap \Z^m`.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2410_23990

/-! ### 1. Matrix, cone, and support-cardinality helpers -/

section Helpers

private lemma inv_mulVec_mulVec {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : IsUnit B.det) (v : Fin m → ℝ) : B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]

private lemma intMatCast_det_ne_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.det ≠ 0) : (intMatCast B).det ≠ 0 := by rw [intMatCast_det]; exact_mod_cast hB

/-- Coordinates of a vector in `PointedCone.hull ℝ (Set.range B.col)` with respect to `B` are
nonnegative. -/
lemma inv_mulVec_nonneg_of_mem_cone {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.det ≠ 0) {v : Fin m → ℝ}
    (hv : v ∈ PointedCone.hull ℝ (Set.range B.col)) : ∀ i : Fin m, 0 ≤ (B⁻¹ *ᵥ v) i := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  obtain ⟨c, hc_supp, hc_nonneg, hsum⟩ := (PointedCone.mem_hull_set).mp hv
  rw [← hsum, Finsupp.sum, Matrix.mulVec_sum]; intro i; rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun w hw ↦ ?_
  obtain ⟨j, rfl⟩ := hc_supp (Finset.mem_coe.mp hw)
  have hcol : (B⁻¹ *ᵥ B.col j) i = if i = j then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.nonsing_inv_mul B hunit) i) j
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcol]
  split_ifs
  · linarith [hc_nonneg (B.col j)]
  · simp

private lemma mul_adjugate_intMatCast {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hB : B.det ≠ 0)
    (v : Fin m → ℤ) :
    (B.det : ℝ) • ((intMatCast B)⁻¹ *ᵥ intVecCast v) = intVecCast (B.adjugate *ᵥ v) := by
  have hunit : IsUnit (intMatCast B).det := isUnit_iff_ne_zero.mpr (intMatCast_det_ne_zero hB)
  have hadj : intMatCast B * intMatCast B.adjugate =
      (B.det : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; have hij := congr_fun (congr_fun (Matrix.mul_adjugate B) i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      intMatCast_apply] at hij ⊢; exact_mod_cast hij
  calc (B.det : ℝ) • ((intMatCast B)⁻¹ *ᵥ intVecCast v)
      = (intMatCast B)⁻¹ *ᵥ ((B.det : ℝ) • intVecCast v) := by rw [← Matrix.mulVec_smul]
    _ = (intMatCast B)⁻¹ *ᵥ ((intMatCast B * intMatCast B.adjugate) *ᵥ intVecCast v) := by
        rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = intVecCast (B.adjugate *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, inv_mulVec_mulVec hunit, intMatCast_mulVec_intVecCast]

private lemma mulVec_leadingPart {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (u : Fin m → ℕ) :
    intMatCast A *ᵥ natVecCast (fun i : Fin n ↦ if h : i.val < m then u ⟨i.val, h⟩ else 0) =
      intMatCast (leadingSubmatrix hmn A) *ᵥ natVecCast u := by
  ext i; simp only [Matrix.mulVec, dotProduct, intMatCast_apply, natVecCast_apply,
    leadingSubmatrix_apply]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hmn)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hmn h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  · intro j _ hj; simp [show ¬ j.val < m from
      fun h ↦ hj (Finset.mem_image.mpr ⟨⟨j.val, h⟩, Finset.mem_univ _, rfl⟩)]

private lemma appBasisAt_add_basis_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (u : Fin m → ℕ) :
    appBasisAt hmn k A (b + intMatCast (leadingSubmatrix hmn A) *ᵥ natVecCast u) ≤
      appBasisAt hmn k A b := by
  rw [appBasisAt_def, appBasisAt_def]
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ parallelepipedNorm_nonneg _ _⟩
    ⟨_, ⟨0, by simp, rfl⟩⟩ ?_
  rintro r ⟨x', hx', rfl⟩
  let x : Fin n → ℕ := fun i ↦ if h : i.val < m then x' i + u ⟨i.val, h⟩ else x' i
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x' i ≠ 0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
    exact and_congr_right fun hi ↦ by simp [Nat.not_lt.mpr hi]
  have hnat : natVecCast x = natVecCast x' +
      natVecCast (fun i : Fin n ↦ if h : i.val < m then u ⟨i.val, h⟩ else 0) := by
    ext i; simp only [natVecCast_apply, Pi.add_apply, x]; split_ifs <;> simp [Nat.cast_add]
  refine ⟨x, hfilt ▸ hx', ?_⟩; rw [hnat, Matrix.mulVec_add, mulVec_leadingPart hmn A u]; ring_nf

private lemma appBasis_bddAbove {m n : ℕ} (hmn : m ≤ n) (k : ℕ) {A : Matrix (Fin m) (Fin n) ℤ}
    (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    BddAbove {r : ℝ | ∃ b ∈ intSemigroup A, r = appBasisAt hmn k A b} :=
  ⟨1 / 2, fun _ ⟨_, hb, hr⟩ ↦ hr ▸ appBasisAt_le_half hmn hB hcone hb⟩

private lemma card_filter_ge_eq {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val).card = n - m := by
  symm
  rw [← Fintype.card_fin (n - m), ← Finset.card_univ]
  refine Finset.card_nbij (fun r : Fin (n - m) ↦ (⟨m + r.val, by omega⟩ : Fin n))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right m r.val⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by
      have hval := congrArg Fin.val h
      simpa using hval))
    fun i hi ↦
      have him : m ≤ i.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      ⟨⟨i.val - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext (by simpa using Nat.add_sub_of_le him)⟩

end Helpers

/-! ### 2. Small vector set and Lemma `lemma_general_semigroup_small_vectors` -/

section SmallVectors

/-- The finite set $S$ of small non-basis semigroup combinations with total coefficient sum at
most $|\det B|$. -/
def smallSemigroupSet {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    Set (Fin m → ℝ) :=
  {b | ∃ lam : Fin n → ℕ, (∀ i : Fin n, i.val < m → lam i = 0) ∧
    (∑ i : Fin n, lam i) ≤ (leadingSubmatrix hmn A).det.natAbs ∧
    intMatCast A *ᵥ natVecCast lam = b}

lemma smallSemigroupSet_def {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    smallSemigroupSet hmn A =
      {b | ∃ lam : Fin n → ℕ, (∀ i : Fin n, i.val < m → lam i = 0) ∧
        (∑ i : Fin n, lam i) ≤ (leadingSubmatrix hmn A).det.natAbs ∧
        intMatCast A *ᵥ natVecCast lam = b} := Eq.refl _

@[simp] lemma mem_smallSemigroupSet {m n : ℕ} {hmn : m ≤ n} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℝ} : b ∈ smallSemigroupSet hmn A ↔
      ∃ lam : Fin n → ℕ, (∀ i : Fin n, i.val < m → lam i = 0) ∧
        (∑ i : Fin n, lam i) ≤ (leadingSubmatrix hmn A).det.natAbs ∧
        intMatCast A *ᵥ natVecCast lam = b := Iff.rfl

/-- `0` belongs to `smallSemigroupSet hmn A`. -/
lemma zero_mem_smallSemigroupSet {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    (0 : Fin m → ℝ) ∈ smallSemigroupSet hmn A := ⟨0, fun _ _ ↦ rfl, by simp, by simp⟩

/-- `smallSemigroupSet hmn A` is always nonempty. -/
lemma smallSemigroupSet_nonempty {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    (smallSemigroupSet hmn A).Nonempty := ⟨0, zero_mem_smallSemigroupSet hmn A⟩

/-- Every vector in `smallSemigroupSet hmn A` lies in `intSemigroup A`. -/
lemma smallSemigroupSet_subset_intSemigroup {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) :
    smallSemigroupSet hmn A ⊆ intSemigroup A := fun _ ⟨lam, _, _, hb⟩ ↦ ⟨lam, hb⟩

/-- `smallSemigroupSet hmn A` is finite. -/
lemma smallSemigroupSet_finite {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ) :
    (smallSemigroupSet hmn A).Finite := by
  let box : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Iic (leadingSubmatrix hmn A).det.natAbs
  refine (box.finite_toSet.image
    (fun lam : Fin n → ℕ ↦ intMatCast A *ᵥ natVecCast lam)).subset ?_
  rintro b ⟨lam, _, hsum, rfl⟩
  refine ⟨lam, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr
    ((Finset.single_le_sum (f := lam) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      hsum)), rfl⟩

private lemma exists_list_of_counts {n : ℕ} (lam : Fin n → ℕ) :
    ∃ L : List (Fin n), L.length = ∑ j : Fin n, lam j ∧ ∀ j : Fin n, L.count j = lam j := by
  classical
  have hrec : ∀ s : Finset (Fin n), ∃ L : List (Fin n),
      L.length = ∑ j ∈ s, lam j ∧ ∀ j : Fin n, L.count j = if j ∈ s then lam j else 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨L, hlen, hcnt⟩ := ih
      refine ⟨List.replicate (lam a) a ++ L,
        by rw [List.length_append, List.length_replicate, hlen, Finset.sum_insert ha], fun j ↦ ?_⟩
      rw [List.count_append, List.count_replicate, hcnt j]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [Finset.mem_insert, hja, Ne.symm hja]
  obtain ⟨L, hlen, hcnt⟩ := hrec Finset.univ; exact ⟨L, hlen, fun j ↦ by simpa using hcnt j⟩

private lemma list_sum_map_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M)
    (xs : List (Fin n)) : (xs.map f).sum = ∑ j : Fin n, xs.count j • f j := by
  classical
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (a :: tl).count j • f j) (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ tl.count j • f j) (Finset.mem_univ a),
      List.count_cons_self, add_nsmul, one_nsmul, add_comm (tl.count a • f a) (f a), add_assoc]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      by rw [List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hj).1)]

private lemma reduce_tail_to_small {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    ∀ N : ℕ, ∀ lam : Fin n → ℕ, ∑ i : Fin n, lam i = N →
      (∀ i : Fin n, i.val < m → lam i = 0) →
      ∃ lam' : Fin n → ℕ, ∃ u : Fin m → ℕ, (∀ i : Fin n, i.val < m → lam' i = 0) ∧
        (∑ i : Fin n, lam' i) ≤ (leadingSubmatrix hmn A).det.natAbs ∧
        intMatCast A *ᵥ natVecCast lam = intMatCast A *ᵥ natVecCast lam' +
          intMatCast (leadingSubmatrix hmn A) *ᵥ natVecCast u := by
  classical
  let B := leadingSubmatrix hmn A
  let B_real := intMatCast B
  have hB_real : B_real.det ≠ 0 := intMatCast_det_ne_zero hB
  have hunit : IsUnit B_real.det := isUnit_iff_ne_zero.mpr hB_real
  have : Finite ((Fin m → ℤ) ⧸ Matrix.intLatticeSubgroup B) :=
    Matrix.finite_quotient_intLatticeSubgroup hB
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro lam hsum hzero
    by_cases hle : ∑ i : Fin n, lam i ≤ B.det.natAbs
    · exact ⟨lam, 0, hzero, hle, by simp⟩
    · obtain ⟨L, hL_len, hcnt⟩ := exists_list_of_counts lam
      have hlen : L.length = N := hL_len.trans hsum
      let y : Fin (L.length + 1) → (Fin m → ℤ) := fun t ↦ ((L.take t.val).map fun j ↦ A.col j).sum
      let q : Fin (L.length + 1) → ((Fin m → ℤ) ⧸ Matrix.intLatticeSubgroup B) :=
        fun t ↦ QuotientAddGroup.mk (y t)
      have hcard : @Fintype.card ((Fin m → ℤ) ⧸ Matrix.intLatticeSubgroup B) (Fintype.ofFinite _) <
          Fintype.card (Fin (L.length + 1)) := by
        rw [Fintype.card_fin, ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _),
          Matrix.natCard_quotient_intLatticeSubgroup hB]
        change B.det.natAbs < L.length + 1; omega
      obtain ⟨t₁, t₂, hne, hq⟩ :=
        @Fintype.exists_ne_map_eq_of_card_lt _ _ _ (Fintype.ofFinite _) q hcard
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ t₁ hne.symm hq.symm ((lt_or_gt_of_ne hne).resolve_left hlt)
      obtain ⟨v, hv⟩ := Matrix.mem_intLatticeSubgroup_iff.mp (by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
        change q t₂ - q t₁ = 0; rw [hq, sub_self] : y t₂ - y t₁ ∈ Matrix.intLatticeSubgroup B)
      let mid : List (Fin n) := (L.take t₂.val).drop t₁.val
      have htake₂ : L.take t₁.val ++ mid = L.take t₂.val := by
        rw [← show (L.take t₂.val).take t₁.val = L.take t₁.val by
          rw [List.take_take, Nat.min_eq_left hlt.le], List.take_append_drop]
      have hdiff_eq : y t₂ - y t₁ = (mid.map fun j ↦ A.col j).sum := by
        change ((L.take t₂.val).map fun j ↦ A.col j).sum -
          ((L.take t₁.val).map fun j ↦ A.col j).sum = _
        rw [← htake₂, List.map_append, List.sum_append, add_sub_cancel_left]
      have hsum_cast : ∀ f : Fin n → ℕ,
          intVecCast (∑ j : Fin n, f j • A.col j) = intMatCast A *ᵥ natVecCast f := fun f ↦ by
        rw [intMatCast_mulVec_eq_sum_realCol]
        ext i; simp [intVecCast_apply, Finset.sum_apply, smul_eq_mul]
      have hcone_mid : intVecCast (mid.map fun j ↦ A.col j).sum ∈
          PointedCone.hull ℝ (Set.range B_real.col) := by
        rw [list_sum_map_eq A.col mid, hsum_cast, intMatCast_mulVec_eq_sum_realCol]
        exact Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg _) (hcone j)
      have hv_nonneg : ∀ c : Fin m, 0 ≤ v c := fun c ↦ by
        have h := inv_mulVec_nonneg_of_mem_cone hB_real (hdiff_eq ▸ hcone_mid) c
        rw [← show B_real *ᵥ intVecCast v = intVecCast (y t₂ - y t₁) by
          rw [intMatCast_mulVec_intVecCast, hv], inv_mulVec_mulVec hunit, intVecCast_apply] at h
        exact_mod_cast h
      let u₀ : Fin m → ℕ := fun c ↦ (v c).toNat
      let L' : List (Fin n) := L.take t₁.val ++ L.drop t₂.val
      let lam₁ : Fin n → ℕ := fun j ↦ L'.count j
      have hlam_cnt : ∀ j : Fin n, lam j = lam₁ j + mid.count j := fun j ↦ by
        rw [← hcnt j]; conv_lhs => rw [← List.take_append_drop t₂.val L, ← htake₂]
        simp only [lam₁, L', List.count_append]; omega
      have hL'_lt : L'.length < N := by
        rw [← hlen]; simp only [L', List.length_append, List.length_take, List.length_drop]; omega
      obtain ⟨lam', u₁, hzero', hle', heq'⟩ := ih L'.length hL'_lt lam₁
        (by simpa [lam₁] using (list_sum_map_eq (fun _ : Fin n ↦ (1 : ℕ)) L').symm)
        fun j hj ↦ by have := hlam_cnt j; have := hzero j hj; omega
      have hAx : intMatCast A *ᵥ natVecCast lam =
          intMatCast A *ᵥ natVecCast lam₁ + B_real *ᵥ natVecCast u₀ := by
        have hZ : ∑ j : Fin n, lam j • A.col j =
            (∑ j : Fin n, lam₁ j • A.col j) + (y t₂ - y t₁) := by
          rw [hdiff_eq, list_sum_map_eq A.col mid, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hlam_cnt j, add_nsmul]
        have hR := congrArg (intVecCast (n := m)) hZ
        have hadd : intVecCast ((∑ j : Fin n, lam₁ j • A.col j) + (y t₂ - y t₁)) =
            intVecCast (∑ j : Fin n, lam₁ j • A.col j) + intVecCast (y t₂ - y t₁) := by
          ext r; simp [intVecCast_apply]
        rwa [hsum_cast lam, hadd, hsum_cast lam₁,
          show intVecCast (y t₂ - y t₁) = B_real *ᵥ natVecCast u₀ by
            rw [← hv, ← funext fun c ↦ Int.toNat_of_nonneg (hv_nonneg c),
              intMatCast_mulVec_natVecCast]] at hR
      refine ⟨lam', u₀ + u₁, hzero', hle', ?_⟩
      rw [hAx, heq', show natVecCast (u₀ + u₁) = natVecCast u₀ + natVecCast u₁ by
        ext c; simp [natVecCast_apply], Matrix.mulVec_add]; abel

/-- For every target $b \in A \cdot \mathbb{Z}_{\ge 0}^n$, there exists $b' \in S$ with
$\mathrm{app}_{B,k}(A, b) \le \mathrm{app}_{B,k}(A, b')$. Consequently,
$\mathrm{app}_{B,k}(A) = \sup_{b' \in S} \mathrm{app}_{B,k}(A, b')$. -/
theorem lemma_general_semigroup_small_vectors {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    appBasis hmn k A = sSup ((appBasisAt hmn k A) '' smallSemigroupSet hmn A) := by
  have hBdd_small : BddAbove ((appBasisAt hmn k A) '' smallSemigroupSet hmn A) :=
    ((smallSemigroupSet_finite hmn A).image (appBasisAt hmn k A)).bddAbove
  refine le_antisymm ?_ ?_
  · refine appBasis_le_of_forall fun b hb ↦ ?_
    obtain ⟨lam₀, rfl⟩ := mem_intSemigroup.mp hb
    let lam_head : Fin m → ℕ := fun j ↦ lam₀ (Fin.castLE hmn j)
    let lam_tail : Fin n → ℕ := fun i ↦ if i.val < m then 0 else lam₀ i
    have hsplit : intMatCast A *ᵥ natVecCast lam₀ = intMatCast A *ᵥ natVecCast lam_tail +
        intMatCast (leadingSubmatrix hmn A) *ᵥ natVecCast lam_head := by
      rw [← mulVec_leadingPart hmn A lam_head, ← Matrix.mulVec_add]; congr 1; ext i
      simp only [natVecCast_apply, Pi.add_apply, lam_tail, lam_head]
      split_ifs with hi <;> simp [Fin.castLE]
    obtain ⟨lam', u', hzero', hle', heq'⟩ := reduce_tail_to_small hmn A hB hcone
      (∑ i : Fin n, lam_tail i) lam_tail rfl (fun i hi ↦ by simp [lam_tail, hi])
    have hbd : intMatCast A *ᵥ natVecCast lam₀ = intMatCast A *ᵥ natVecCast lam' +
        intMatCast (leadingSubmatrix hmn A) *ᵥ natVecCast (u' + lam_head) := by
      rw [hsplit, heq', show natVecCast (u' + lam_head) = natVecCast u' + natVecCast lam_head by
        ext c; simp [natVecCast_apply], Matrix.mulVec_add]; abel
    exact hbd ▸ (appBasisAt_add_basis_le hmn k A _ (u' + lam_head)).trans
      (le_csSup hBdd_small ⟨_, ⟨lam', hzero', hle', rfl⟩, rfl⟩)
  · refine csSup_le ⟨appBasisAt hmn k A 0, 0, zero_mem_smallSemigroupSet hmn A, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩; rw [appBasis_def]
    exact le_csSup (appBasis_bddAbove hmn k hB hcone)
      ⟨b, smallSemigroupSet_subset_intSemigroup hmn A hb, rfl⟩

/-- Since `smallSemigroupSet hmn A` is finite and nonempty, the supremum `appBasis hmn k A` is
attained as a maximum at some vector `b ∈ smallSemigroupSet hmn A`. -/
theorem exists_mem_smallSemigroupSet_appBasisAt_eq {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    ∃ b ∈ smallSemigroupSet hmn A, appBasis hmn k A = appBasisAt hmn k A b := by
  let hfin := smallSemigroupSet_finite hmn A
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image hfin.toFinset (appBasisAt hmn k A)
    ⟨0, hfin.mem_toFinset.mpr (zero_mem_smallSemigroupSet hmn A)⟩
  have hb : b ∈ smallSemigroupSet hmn A := hfin.mem_toFinset.mp hb_mem
  refine ⟨b, hb, ?_⟩
  rw [lemma_general_semigroup_small_vectors hmn k hB hcone]
  refine le_antisymm ?_ (le_csSup (hfin.image (appBasisAt hmn k A)).bddAbove ⟨b, hb, rfl⟩)
  refine csSup_le ⟨appBasisAt hmn k A 0, 0, zero_mem_smallSemigroupSet hmn A, rfl⟩ ?_
  rintro _ ⟨b', hb', rfl⟩
  exact hb_max b' (hfin.mem_toFinset.mpr hb')

end SmallVectors

/-! ### 3. Core pigeonhole bound and Theorem `thm_semigroup_approx_n_sub_one` -/

section Theorem5

private lemma exists_nat_eq_colMaxNorm_mul_natAbs_det {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col)) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) = colMaxNorm hmn A * ((leadingSubmatrix hmn A).det.natAbs : ℝ) := by
  let B := leadingSubmatrix hmn A
  let B_real := intMatCast B
  have hB_real : B_real.det ≠ 0 := intMatCast_det_ne_zero hB
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j ↦ parallelepipedNorm B_real (realCol A j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun c ↦ |(B_real⁻¹ *ᵥ realCol A j₀) c|) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hnn : 0 ≤ (B_real⁻¹ *ᵥ realCol A j₀) c₀ :=
    inv_mulVec_nonneg_of_mem_cone hB_real (hcone j₀) c₀
  have hnorm_eq : colMaxNorm hmn A = (B_real⁻¹ *ᵥ realCol A j₀) c₀ := by
    have hcol := le_antisymm (colMaxNorm_le_of_forall hmn A (parallelepipedNorm_nonneg _ _) fun j ↦
      hj₀ j (Finset.mem_univ j)) (parallelepipedNorm_col_le_colMaxNorm hmn A j₀)
    have hv : ‖B_real⁻¹ *ᵥ realCol A j₀‖ = |(B_real⁻¹ *ᵥ realCol A j₀) c₀| :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun c ↦ by
        simpa [Real.norm_eq_abs] using hc₀ c (Finset.mem_univ c))
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (B_real⁻¹ *ᵥ realCol A j₀) c₀)
    rw [hcol, parallelepipedNorm_eq_norm_inv_mulVec hB_real, hv, abs_of_nonneg hnn]
  let z : ℤ := (B.adjugate *ᵥ A.col j₀) c₀
  have heq : (z.natAbs : ℝ) = colMaxNorm hmn A * (B.det.natAbs : ℝ) := by
    have hadj := congr_fun (mul_adjugate_intMatCast B hB (A.col j₀)) c₀
    rw [← show realCol A j₀ = intVecCast (A.col j₀) from by
        ext r; simp [realCol_apply, intVecCast_apply],
      Pi.smul_apply, smul_eq_mul, intVecCast_apply] at hadj
    rw [show (z.natAbs : ℝ) = |(z : ℝ)| by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
      ← hadj, abs_mul, show |(B.det : ℝ)| = (B.det.natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
      abs_of_nonneg hnn, ← hnorm_eq, mul_comm]
  have hμ := one_le_colMaxNorm hmn (by omega) hB
  have hD : (1 : ℝ) ≤ (B.det.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hB
  exact ⟨z.natAbs, by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (z.natAbs : ℝ)), heq⟩

private noncomputable def quantQ (M : ℕ) (x : ℝ) : ℕ := min (Nat.floor x) (M - 1)
private noncomputable def tileIdx (l : ℕ) (hl : 1 ≤ l) (y : ℝ) : Fin l :=
  ⟨min (Nat.floor ((l : ℝ) * y)) (l - 1), by omega⟩

private lemma sub_quantQ_mem_Icc {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ (M : ℝ)) :
    0 ≤ x - (quantQ M x : ℝ) ∧ x - (quantQ M x : ℝ) ≤ 1 := by
  by_cases hlt : x < (M : ℝ)
  · have hfl_lt : Nat.floor x < M := (Nat.floor_lt hx0).mpr hlt
    rw [show quantQ M x = Nat.floor x from min_eq_left (by omega)]
    exact ⟨sub_nonneg.mpr (Nat.floor_le hx0), by linarith [Nat.lt_floor_add_one x]⟩
  · have hx_eq : x = (M : ℝ) := le_antisymm hxM (not_lt.mp hlt)
    subst hx_eq; rw [show quantQ M (M : ℝ) = M - 1 by simp [quantQ, Nat.floor_natCast],
      Nat.cast_sub hM]; norm_num

private lemma abs_sub_le_inv_of_tileIdx_eq {l : ℕ} (hl : 1 ≤ l) {y₁ y₂ : ℝ}
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1)
    (heq : tileIdx l hl y₁ = tileIdx l hl y₂) : |y₁ - y₂| ≤ 1 / (l : ℝ) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hbound : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ((tileIdx l hl y).val : ℝ) / (l : ℝ) ≤ y ∧
      y ≤ (((tileIdx l hl y).val : ℝ) + 1) / (l : ℝ) := fun y hy0 hy1 ↦ by
    refine ⟨(div_le_iff₀ hl_pos).mpr
      (((by exact_mod_cast min_le_left _ _ :
          ((tileIdx l hl y).val : ℝ) ≤ (Nat.floor ((l : ℝ) * y) : ℝ)).trans
        (Nat.floor_le (mul_nonneg hl_pos.le hy0))).trans_eq (mul_comm _ _)),
      (le_div_iff₀ hl_pos).mpr ?_⟩
    by_cases hfl : Nat.floor ((l : ℝ) * y) ≤ l - 1
    · rw [show (tileIdx l hl y).val = Nat.floor ((l : ℝ) * y) from min_eq_left hfl]
      linarith [Nat.lt_floor_add_one ((l : ℝ) * y)]
    · rw [show (tileIdx l hl y).val = l - 1 from min_eq_right (by omega), Nat.cast_sub hl,
        Nat.cast_one]; linarith [mul_le_mul_of_nonneg_right hy1 hl_pos.le]
  obtain ⟨h1l, h1u⟩ := hbound y₁ hy₁0 hy₁1; obtain ⟨h2l, h2u⟩ := hbound y₂ hy₂0 hy₂1
  rw [heq] at h1l h1u; rw [abs_sub_le_iff]
  constructor <;> linarith [show (((tileIdx l hl y₂).val : ℝ) + 1) / (l : ℝ) -
    ((tileIdx l hl y₂).val : ℝ) / (l : ℝ) = 1 / (l : ℝ) by ring]

private lemma filter_nonbasis_card_le_of_zero {m n : ℕ} (hmn : m ≤ n) {j₀ : Fin n}
    (hj₀ : m ≤ j₀.val) (x : Fin n → ℕ) (hx0 : x j₀ = 0) :
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ n - 1 - m := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val).erase j₀ := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.mem_erase]; exact ⟨fun h ↦ hi.2 (h ▸ hx0), by simp [hi.1]⟩
  calc (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card
      ≤ ((Finset.univ.filter fun i : Fin n ↦ m ≤ i.val).erase j₀).card := Finset.card_le_card hsub
    _ = n - 1 - m := by
        rw [Finset.card_erase_of_mem (by simp [hj₀]), card_filter_ge_eq hmn]; omega

private lemma appBasis_n_sub_one_le_inv_of_lt {m n M l : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (hM : 1 ≤ M) (hl : 1 ≤ l)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix (by omega : m ≤ n) A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix (by omega : m ≤ n) A)).col))
    (hM_eq : (M : ℝ) = colMaxNorm (by omega : m ≤ n) A *
      ((leadingSubmatrix (by omega : m ≤ n) A).det.natAbs : ℝ))
    (hpig : M ^ (m - 1) * l ^ m < 2 ^ (n - m)) :
    appBasis (by omega : m ≤ n) (n - 1) A ≤ 1 / (l : ℝ) := by
  classical
  let hmn' : m ≤ n := by omega
  let B := leadingSubmatrix hmn' A
  let B_real := intMatCast B
  have hB_real : B_real.det ≠ 0 := intMatCast_det_ne_zero hB
  rw [lemma_general_semigroup_small_vectors hmn' (n - 1) hB hcone]
  refine csSup_le ⟨appBasisAt hmn' (n - 1) A 0, 0, zero_mem_smallSemigroupSet hmn' A, rfl⟩ ?_
  rintro _ ⟨b, ⟨lam, hlam_zero, hlam_sum, rfl⟩, rfl⟩
  let idx : Fin (n - m) → Fin n := fun r ↦ ⟨m + r.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [idx] at this; omega)
  by_cases hzero : ∃ j₀ : Fin n, m ≤ j₀.val ∧ lam j₀ = 0
  · obtain ⟨j₀, hj₀, hlam0⟩ := hzero
    refine appBasisAt_le_of_exists ⟨lam, filter_nonbasis_card_le_of_zero hmn' hj₀ lam hlam0, ?_⟩
    rw [sub_self, parallelepipedNorm_zero]; positivity
  · let w : Finset (Fin (n - m)) → (Fin m → ℝ) :=
      fun I ↦ ∑ r ∈ I, (lam (idx r) : ℝ) • realCol A (idx r)
    let u : Finset (Fin (n - m)) → (Fin m → ℝ) := fun I ↦ B_real⁻¹ *ᵥ w I
    have hu_nn : ∀ I c, 0 ≤ u I c := fun I c ↦ inv_mulVec_nonneg_of_mem_cone hB_real
      (Submodule.sum_mem _ fun r _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg _) (hcone (idx r))) c
    have hu_coord : ∀ I c,
        u I c = ∑ r ∈ I, (lam (idx r) : ℝ) * (B_real⁻¹ *ᵥ realCol A (idx r)) c := fun I c ↦ by
      simp only [u, w, Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
    have hu_le_M : ∀ I c, u I c ≤ (M : ℝ) := fun I c ↦ by
      rw [hu_coord, hM_eq]
      have hterm : ∀ r ∈ I, (lam (idx r) : ℝ) * (B_real⁻¹ *ᵥ realCol A (idx r)) c ≤
          (lam (idx r) : ℝ) * colMaxNorm hmn' A := fun r _ ↦ mul_le_mul_of_nonneg_left (by
        have h1 : (B_real⁻¹ *ᵥ realCol A (idx r)) c ≤ ‖B_real⁻¹ *ᵥ realCol A (idx r)‖ :=
          (le_abs_self _).trans (by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (B_real⁻¹ *ᵥ realCol A (idx r)) c)
        rw [← parallelepipedNorm_eq_norm_inv_mulVec hB_real] at h1
        exact h1.trans (parallelepipedNorm_col_le_colMaxNorm hmn' A (idx r))) (Nat.cast_nonneg _)
      have hsub : (∑ r ∈ I, lam (idx r)) ≤ B.det.natAbs :=
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
          (Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)).symm).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hlam_sum)
      calc ∑ r ∈ I, (lam (idx r) : ℝ) * (B_real⁻¹ *ᵥ realCol A (idx r)) c
          ≤ ∑ r ∈ I, (lam (idx r) : ℝ) * colMaxNorm hmn' A := Finset.sum_le_sum hterm
        _ = (∑ r ∈ I, (lam (idx r) : ℝ)) * colMaxNorm hmn' A :=
            (Finset.sum_mul I (fun r ↦ (lam (idx r) : ℝ)) (colMaxNorm hmn' A)).symm
        _ = colMaxNorm hmn' A * ∑ r ∈ I, (lam (idx r) : ℝ) := mul_comm _ _
        _ ≤ colMaxNorm hmn' A * (B.det.natAbs : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hsub) (colMaxNorm_nonneg hmn' A)
    have hu_mono : ∀ {I J : Finset (Fin (n - m))}, J ⊆ I → ∀ c, u J c ≤ u I c := fun hJI c ↦ by
      rw [hu_coord _ c, hu_coord _ c]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJI fun r _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (inv_mulVec_nonneg_of_mem_cone hB_real (hcone (idx r)) c)
    let q : Finset (Fin (n - m)) → (Fin m → ℕ) := fun I c ↦ quantQ M (u I c)
    let tile : Finset (Fin (n - m)) → (Fin m → Fin l) :=
      fun I c ↦ tileIdx l hl (u I c - (q I c : ℝ))
    let U : Finset (Finset (Fin (n - m))) := Finset.univ
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin m → Fin l, M ^ (m - 1) < (U.filter fun I ↦ tile I = t₀).card := by
      by_contra hno; push Not at hno
      have hle_sum : U.card ≤ ∑ _t : Fin m → Fin l, M ^ (m - 1) :=
        (Finset.card_eq_sum_card_fiberwise (f := tile) (s := U) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)).trans_le (Finset.sum_le_sum fun t _ ↦ hno t)
      rw [show U.card = 2 ^ (n - m) by simp [U], Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm] at hle_sum
      omega
    let S : Finset (Finset (Fin (n - m))) := U.filter fun I ↦ tile I = t₀
    obtain ⟨I₀, hI₀, J₀, hJ₀, hIJ_ne, hq_le⟩ : ∃ I ∈ S, ∃ J ∈ S, I ≠ J ∧ q I ≤ q J := by
      by_cases hinj : Set.InjOn q (S : Set (Finset (Fin (n - m))))
      · have hQ_sub : S.image q ⊆ gridPosetNat m (M - 1) := fun v hv ↦ by
          obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hv
          exact mem_gridPosetNat_iff.mpr fun _ ↦ min_le_right _ _
        obtain ⟨x, hx, y, hy, hxy_ne, hxy_le⟩ := exists_comparable_of_card_gt_pow hm hQ_sub
          (by rw [show (M - 1) + 1 = M by omega, Finset.card_image_of_injOn hinj]; exact ht₀)
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨I, hI, J, hJ, fun h ↦ hxy_ne (congrArg q h), hxy_le⟩
      · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
        obtain ⟨I, hI, J, hJ, hq_eq, hIJ_ne⟩ := hinj; exact ⟨I, hI, J, hJ, hIJ_ne, hq_eq.le⟩
    obtain ⟨I, hI, J, hJ, ⟨rStar, hrJ, hrI⟩, hq_le'⟩ :
        ∃ I ∈ S, ∃ J ∈ S, (∃ rStar ∈ J, rStar ∉ I) ∧ q I ≤ q J := by
      by_cases hsub : J₀ ⊆ I₀
      · obtain ⟨rStar, hrI, hrJ⟩ : ∃ rStar ∈ I₀, rStar ∉ J₀ := by
          by_contra hno; push Not at hno; exact hIJ_ne (Finset.Subset.antisymm hno hsub)
        exact ⟨J₀, hJ₀, I₀, hI₀, ⟨rStar, hrI, hrJ⟩,
          fun c ↦ min_le_min_right (M - 1) (Nat.floor_mono (hu_mono hsub c))⟩
      · rw [Finset.not_subset] at hsub; exact ⟨I₀, hI₀, J₀, hJ₀, hsub, hq_le⟩
    have htile_eq : tile I = tile J :=
      (Finset.mem_filter.mp hI).2.trans (Finset.mem_filter.mp hJ).2.symm
    let δ : Fin m → ℕ := fun c ↦ q J c - q I c
    let x : Fin n → ℕ := fun i ↦ if h : i.val < m then δ ⟨i.val, h⟩ else
      let r : Fin (n - m) := ⟨i.val - m, by omega⟩
      if r ∈ J then (if r ∈ I then lam i else 0) else (if r ∈ I then 2 * lam i else lam i)
    have hjStar_ge : m ≤ (idx rStar).val := by dsimp [idx]; omega
    have hx_jStar : x (idx rStar) = 0 := by
      simp [x, Nat.not_lt.mpr hjStar_ge,
        show (⟨(idx rStar).val - m, by omega⟩ : Fin (n - m)) = rStar from
          Fin.ext (by dsimp [idx]; omega), hrJ, hrI]
    refine appBasisAt_le_of_exists
      ⟨x, filter_nonbasis_card_le_of_zero hmn' hjStar_ge x hx_jStar, ?_⟩
    have hAx_sub : intMatCast A *ᵥ natVecCast x - intMatCast A *ᵥ natVecCast lam =
        B_real *ᵥ natVecCast δ + w I - w J := by
      let kvec : Finset (Fin (n - m)) → Fin n → ℝ := fun K i ↦ if h : i.val < m then 0 else
        if (⟨i.val - m, by omega⟩ : Fin (n - m)) ∈ K then (lam i : ℝ) else 0
      have hvec : natVecCast x - natVecCast lam =
          natVecCast (fun i : Fin n ↦ if h : i.val < m then δ ⟨i.val, h⟩ else 0) +
            kvec I - kvec J := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, natVecCast_apply, kvec, x]
        by_cases h : i.val < m
        · simp [h, hlam_zero i h]
        · simp only [h, ↓reduceDIte]; split_ifs <;> push_cast <;> ring
      have hw_mul : ∀ K : Finset (Fin (n - m)), intMatCast A *ᵥ kvec K = w K := fun K ↦ by
        rw [intMatCast_mulVec_eq_sum_realCol, ← Finset.sum_subset (s₁ := Finset.univ.image idx)
          (Finset.subset_univ _)]
        · rw [Finset.sum_image fun _ _ _ _ h ↦ hidx_inj h]
          have hterm : ∀ r : Fin (n - m), kvec K (idx r) • realCol A (idx r) =
              if r ∈ K then (lam (idx r) : ℝ) • realCol A (idx r) else 0 := fun r ↦ by
            have hnot : ¬ (idx r).val < m := by dsimp [idx]; omega
            simp only [kvec, hnot, ↓reduceDIte,
              show (⟨(idx r).val - m, by omega⟩ : Fin (n - m)) = r from
                Fin.ext (by dsimp [idx]; omega)]; split_ifs <;> simp
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]; rfl
        · intro i _ hi; by_cases hm_lt : i.val < m
          · simp [kvec, hm_lt]
          · exact absurd (Finset.mem_image.mpr ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp [idx]; omega)⟩) hi
      rw [← Matrix.mulVec_sub, hvec, Matrix.mulVec_sub, Matrix.mulVec_add,
        mulVec_leadingPart hmn' A δ, hw_mul I, hw_mul J]
    rw [hAx_sub, parallelepipedNorm_eq_norm_inv_mulVec hB_real, Matrix.mulVec_sub,
      Matrix.mulVec_add, inv_mulVec_mulVec (isUnit_iff_ne_zero.mpr hB_real),
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro c; rw [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
    have hδ_cast : (natVecCast δ c : ℝ) = (q J c : ℝ) - (q I c : ℝ) := by
      simp only [natVecCast_apply, δ]; exact_mod_cast Nat.cast_sub (hq_le' c)
    rw [show natVecCast δ c + u I c - u J c = (u I c - (q I c : ℝ)) - (u J c - (q J c : ℝ)) by
      rw [hδ_cast]; ring]
    exact abs_sub_le_inv_of_tileIdx_eq hl
      (sub_quantQ_mem_Icc hM (hu_nn I c) (hu_le_M I c)).1
      (sub_quantQ_mem_Icc hM (hu_nn I c) (hu_le_M I c)).2
      (sub_quantQ_mem_Icc hM (hu_nn J c) (hu_le_M J c)).1
      (sub_quantQ_mem_Icc hM (hu_nn J c) (hu_le_M J c)).2 (congr_fun htile_eq c)

private lemma l_pow_m_lt_pow_two {m n M l : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M)
    (hlt : (l : ℝ) < (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) /
      (M : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ))) :
    M ^ (m - 1) * l ^ m < 2 ^ (n - m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hpow_lt := pow_lt_pow_left₀ hlt (Nat.cast_nonneg l) (by omega : m ≠ 0)
  have hR_pow : ((2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) /
      (M : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ))) ^ m = (2 : ℝ) ^ (n - m) / (M : ℝ) ^ (m - 1) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hM_pos.le, div_mul_cancel₀ _ hm_pos.ne', div_mul_cancel₀ _ hm_pos.ne',
      Real.rpow_natCast, Real.rpow_natCast]
  have hpig_real : ((M ^ (m - 1) * l ^ m : ℕ) : ℝ) < ((2 ^ (n - m) : ℕ) : ℝ) := by
    push_cast; have hMpow : (0 : ℝ) < (M : ℝ) ^ (m - 1) := by positivity
    calc (M : ℝ) ^ (m - 1) * (l : ℝ) ^ m
        < (M : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (n - m) / (M : ℝ) ^ (m - 1)) := by
          rw [← hR_pow]; exact mul_lt_mul_of_pos_left hpow_lt hMpow
      _ = (2 : ℝ) ^ (n - m) := mul_div_cancel₀ _ hMpow.ne'
  exact_mod_cast hpig_real

/-- Under the simplicial cone assumption $a_i \in \mathrm{pos}\{a_1, \dots, a_m\}$ and
invertibility of $B = (a_1, \dots, a_m)$ with $1 \le m$ and $m + 1 \le n$,
$$
\mathrm{app}_{n-1}(A) \le \mathrm{app}_{B, n-1}(A) \le
  \frac{2}{2^{(n-m)/m}} \mu^{(m-1)/m} |\det B|^{(m-1)/m}.
$$ -/
theorem thm_semigroup_approx_n_sub_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hB : (leadingSubmatrix (by omega : m ≤ n) A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix (by omega : m ≤ n) A)).col)) :
    appSemigroup (by omega) (n - 1) A ≤ appBasis (by omega) (n - 1) A ∧
      appBasis (by omega) (n - 1) A ≤
        (2 / (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ))) *
          (colMaxNorm (by omega) A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((leadingSubmatrix (by omega) A).det.natAbs : ℕ) : ℝ) ^
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
  have hmn' : m ≤ n := by omega
  refine ⟨appSemigroup_le_appBasis hmn' (by omega) hB hcone, ?_⟩
  obtain ⟨M, hM, hM_eq⟩ := exists_nat_eq_colMaxNorm_mul_natAbs_det hm hmn' hB hcone
  let exp : ℝ := ((m - 1 : ℕ) : ℝ) / (m : ℝ)
  let L_real : ℝ := (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) / (M : ℝ) ^ exp
  have hRHS_eq : (2 / (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ))) *
      (colMaxNorm hmn' A) ^ exp * ((leadingSubmatrix hmn' A).det.natAbs : ℝ) ^ exp =
      2 / L_real := by
    have hmul_pow : (M : ℝ) ^ exp =
        (colMaxNorm hmn' A) ^ exp * ((leadingSubmatrix hmn' A).det.natAbs : ℝ) ^ exp := by
      rw [hM_eq]; exact Real.mul_rpow (colMaxNorm_nonneg hmn' A) (Nat.cast_nonneg _)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) := by positivity
    have hMexp : (0 : ℝ) < (M : ℝ) ^ exp := by positivity
    rw [mul_assoc, ← hmul_pow]; dsimp [L_real]; field_simp
  rw [hRHS_eq]
  by_cases hL : L_real < 4
  · have hL_pos : 0 < L_real := by dsimp [L_real]; positivity
    exact (appBasis_le_of_forall fun _ hb ↦ appBasisAt_le_half hmn' hB hcone hb).trans
      (by rw [lt_div_iff₀ hL_pos]; linarith : (1 : ℝ) / 2 < 2 / L_real).le
  · have hL4 : 4 ≤ L_real := not_lt.mp hL
    let l : ℕ := Nat.ceil (L_real / 2)
    have hl_ge : L_real / 2 ≤ (l : ℝ) := Nat.le_ceil _
    have hl_lt : (l : ℝ) < L_real / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hl_pos_nat : 1 ≤ l := by
      have : 2 ≤ l := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (l : ℝ))
      omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
    exact (appBasis_n_sub_one_le_inv_of_lt hm hmn hM hl_pos_nat hB hcone hM_eq
      (l_pow_m_lt_pow_two hm hM (by linarith : (l : ℝ) < L_real))).trans
      (by rw [div_le_div_iff₀ hl_pos (by linarith : 0 < L_real)]; linarith)

end Theorem5

/-! ### 4. Theorem `thm_semigroup_general_bound` and Corollary `cor_semigroup_approx_to_exact` -/

section Theorem6AndCorollary2

private lemma leadingSubmatrix_submatrix_succAbove {m n : ℕ} (hmn : m ≤ n + 1)
    (A : Matrix (Fin m) (Fin (n + 1)) ℤ) {j₀ : Fin (n + 1)} (hj₀ : m ≤ j₀.val) :
    leadingSubmatrix (by omega : m ≤ n) (A.submatrix id j₀.succAbove) =
      leadingSubmatrix hmn A := by
  ext i c; simp only [leadingSubmatrix_apply, Matrix.submatrix_apply, id_eq]
  rw [j₀.succAbove_of_castSucc_lt _ (by
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castLE]; exact lt_of_lt_of_le c.isLt hj₀)]; rfl

private lemma colMaxNorm_submatrix_succAbove_le {m n : ℕ} (hmn : m ≤ n + 1)
    (A : Matrix (Fin m) (Fin (n + 1)) ℤ) {j₀ : Fin (n + 1)} (hj₀ : m ≤ j₀.val) :
    colMaxNorm (by omega : m ≤ n) (A.submatrix id j₀.succAbove) ≤ colMaxNorm hmn A :=
  colMaxNorm_le_of_forall _ _ (colMaxNorm_nonneg hmn A) fun i ↦ by
    rw [leadingSubmatrix_submatrix_succAbove hmn A hj₀]
    exact parallelepipedNorm_col_le_colMaxNorm hmn A (j₀.succAbove i)

private lemma mulVec_submatrix_succAbove {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℤ)
    (j₀ : Fin (n + 1)) (x : Fin (n + 1) → ℕ) (hx0 : x j₀ = 0) :
    intMatCast (A.submatrix id j₀.succAbove) *ᵥ natVecCast (x ∘ j₀.succAbove) =
      intMatCast A *ᵥ natVecCast x := by
  ext i; simp only [Matrix.mulVec, dotProduct, intMatCast_apply, Matrix.submatrix_apply, id_eq,
    natVecCast_apply, Function.comp_apply]
  rw [Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ (A i j : ℝ) * (x j : ℝ)) j₀]; simp [hx0]

private lemma card_filter_extend_succAbove {m n : ℕ} (j₀ : Fin (n + 1)) (hj₀ : m ≤ j₀.val)
    (y : Fin n → ℕ) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
      m ≤ j.val ∧ Function.extend j₀.succAbove y (0 : Fin (n + 1) → ℕ) j ≠ 0).card =
      (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ y i ≠ 0).card := by
  classical
  symm
  refine Finset.card_bij (fun i _ ↦ j₀.succAbove i) ?_ (fun _ _ _ _ h ↦
    j₀.succAbove_right_injective h) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [j₀.succAbove_right_injective.extend_apply]; refine ⟨?_, hi.2⟩
    by_cases hlt : i.castSucc < j₀
    · simpa [j₀.succAbove_of_castSucc_lt _ hlt] using hi.1
    · rw [j₀.succAbove_of_le_castSucc _ (not_lt.mp hlt), Fin.val_succ]; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : j ≠ j₀ := fun h ↦ by
      rw [h] at hj
      exact hj.2 (Function.extend_apply' _ _ j₀ (fun ⟨i, hi⟩ ↦ j₀.succAbove_ne i hi))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    refine ⟨i, ?_, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hi, j₀.succAbove_right_injective.extend_apply] at hj; refine ⟨?_, hj.2⟩
    by_cases hlt : i.castSucc < j₀
    · simpa [j₀.succAbove_of_castSucc_lt _ hlt] using hj.1
    · have hge' : j₀.val ≤ i.val := Fin.le_def.mp (not_lt.mp hlt); omega

private lemma appBasisAt_lt_add_pos {m n k : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℕ, (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
      parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
        (intMatCast A *ᵥ natVecCast x - b) < appBasisAt hmn k A b + ε := by
  let S : Set ℝ := {r : ℝ | ∃ x : Fin n → ℕ,
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
      r = parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
        (intMatCast A *ᵥ natVecCast x - b)}
  have hne : S.Nonempty := ⟨parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
    (intMatCast A *ᵥ natVecCast (0 : Fin n → ℕ) - b), 0, by simp, rfl⟩
  obtain ⟨r, ⟨x, hx, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hne hε
  rw [appBasisAt_def]; exact ⟨x, hx, hr⟩

private lemma exists_zero_nonbasis_of_card_le {m n : ℕ} (hmn : m ≤ n) {x : Fin (n + 1) → ℕ}
    (hx : (Finset.univ.filter fun i : Fin (n + 1) ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ n - m) :
    ∃ j₀ : Fin (n + 1), m ≤ j₀.val ∧ x j₀ = 0 := by
  by_contra hno; push Not at hno
  have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ m ≤ i.val) ⊆
      (Finset.univ.filter fun i : Fin (n + 1) ↦ m ≤ i.val ∧ x i ≠ 0) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨hi, hno i hi⟩
  have hle := (Finset.card_le_card hsub).trans hx
  rw [card_filter_ge_eq (by omega : m ≤ n + 1)] at hle; omega

private lemma geom_sum_step {m k n' : ℕ} (hm : 1 ≤ m) (hmn' : m ≤ n') :
    (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
        (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
          1 / (2 : ℝ) ^ (((n' - m : ℕ) : ℝ) / (m : ℝ))) +
        2 / (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ)) =
      (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
        (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
          1 / (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ))) := by
  let a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  let p : ℝ := (2 : ℝ) ^ (((n' - m : ℕ) : ℝ) / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ha_pos : 0 < a := by positivity
  have hp_pos : 0 < p := by positivity
  have ha1 : a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))).ne'
  have hq_eq : (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ)) = p * a := by
    have hexp : (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ)) =
        (((n' - m : ℕ) : ℝ) / (m : ℝ)) + (1 : ℝ) / (m : ℝ) := by
      rw [show n' + 1 - m = (n' - m) + 1 by omega, Nat.cast_add, Nat.cast_one, add_div]
    rw [hexp, Real.rpow_add zero_lt_two]
  change (2 / (a - 1)) * (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) - 1 / p) +
    2 / (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ)) =
    (2 / (a - 1)) * (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
      1 / (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ)))
  rw [hq_eq]; field_simp; ring

private lemma thm_semigroup_general_bound_aux (m : ℕ) (hm : 1 ≤ m) :
    ∀ d n k : ℕ, n - k = d → ∀ (hmk : m ≤ k) (hkn : k ≤ n) (A : Matrix (Fin m) (Fin n) ℤ),
      (leadingSubmatrix (by omega : m ≤ n) A).det ≠ 0 →
      (∀ j : Fin n, realCol A j ∈
        PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix (by omega : m ≤ n) A)).col)) →
      appBasis (by omega : m ≤ n) k A ≤
        (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
          (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
            1 / (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ))) *
          (colMaxNorm (by omega : m ≤ n) A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((leadingSubmatrix (by omega : m ≤ n) A).det.natAbs : ℕ) : ℝ) ^
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
  intro d; induction d with
  | zero =>
    intro n k hd hmk hkn A _ _; obtain rfl : n = k := by omega
    have h0 : appBasis (by omega : m ≤ n) n A ≤ 0 := appBasis_le_of_forall fun b hb ↦ by
      obtain ⟨x, rfl⟩ := mem_intSemigroup.mp hb
      refine appBasisAt_le_of_exists ⟨x, ?_, by simp⟩
      have hsub : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0) ⊆
          (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) := fun i hi ↦ by simp_all
      exact (Finset.card_le_card hsub).trans_eq (card_filter_ge_eq hmk)
    simpa [sub_self] using h0
  | succ d ih =>
    intro n k hd hmk hkn A hB hcone
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmn : m ≤ n' + 1 := by omega
    have hstep := (thm_semigroup_approx_n_sub_one hm (by omega : m + 1 ≤ n' + 1) A hB hcone).2
    have hstep' : appBasis hmn n' A ≤ (2 / (2 : ℝ) ^ (((n' + 1 - m : ℕ) : ℝ) / (m : ℝ))) *
        (colMaxNorm hmn A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
        (((leadingSubmatrix hmn A).det.natAbs : ℕ) : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := hstep
    refine appBasis_le_of_forall fun b hb ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨x₁, hx₁_card, hx₁_err⟩ := appBasisAt_lt_add_pos hmn A b (by linarith : 0 < ε / 2)
    obtain ⟨j₀, hj₀, hx₁_zero⟩ :=
      exists_zero_nonbasis_of_card_le (by omega : m ≤ n') (by simpa using hx₁_card)
    let A' : Matrix (Fin m) (Fin n') ℤ := A.submatrix id j₀.succAbove
    have hB' : (leadingSubmatrix (by omega : m ≤ n') A').det ≠ 0 := by
      rwa [leadingSubmatrix_submatrix_succAbove hmn A hj₀]
    have hcone' : ∀ i : Fin n', realCol A' i ∈
        PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix (by omega : m ≤ n') A')).col) :=
      fun i ↦ by rw [leadingSubmatrix_submatrix_succAbove hmn A hj₀]; exact hcone (j₀.succAbove i)
    let b₁ : Fin m → ℝ := intMatCast A *ᵥ natVecCast x₁
    have hb₁ : b₁ ∈ intSemigroup A' :=
      ⟨x₁ ∘ j₀.succAbove, mulVec_submatrix_succAbove A j₀ x₁ hx₁_zero⟩
    have hIH := ih n' k (by omega) hmk (by omega) A' hB' hcone'
    obtain ⟨x₂', hx₂'_card, hx₂'_err⟩ :=
      appBasisAt_lt_add_pos (by omega : m ≤ n') A' b₁ (by linarith : 0 < ε / 2)
    let x₂ : Fin (n' + 1) → ℕ := Function.extend j₀.succAbove x₂' (0 : Fin (n' + 1) → ℕ)
    have hx₂_card :
        (Finset.univ.filter fun i : Fin (n' + 1) ↦ m ≤ i.val ∧ x₂ i ≠ 0).card ≤ k - m := by
      rwa [card_filter_extend_succAbove j₀ hj₀ x₂']
    have hx₂_eq : intMatCast A *ᵥ natVecCast x₂ = intMatCast A' *ᵥ natVecCast x₂' := by
      have hx0 : x₂ j₀ = 0 := Function.extend_apply' _ _ j₀ (fun ⟨i, hi⟩ ↦ j₀.succAbove_ne i hi)
      rw [← mulVec_submatrix_succAbove A j₀ x₂ hx0,
        show x₂ ∘ j₀.succAbove = x₂' from
          funext fun i ↦ j₀.succAbove_right_injective.extend_apply x₂' 0 i]
    have hx₂_b₁ : parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
          (intMatCast A *ᵥ natVecCast x₂ - b₁) =
        parallelepipedNorm (intMatCast (leadingSubmatrix (by omega : m ≤ n') A'))
          (intMatCast A' *ᵥ natVecCast x₂' - b₁) := by
      rw [leadingSubmatrix_submatrix_succAbove hmn A hj₀, hx₂_eq]
    have htri : appBasisAt hmn k A b ≤
        parallelepipedNorm (intMatCast (leadingSubmatrix hmn A))
          (intMatCast A *ᵥ natVecCast x₂ - b₁) +
          parallelepipedNorm (intMatCast (leadingSubmatrix hmn A)) (b₁ - b) := by
      refine (appBasisAt_le_of_exists ⟨x₂, hx₂_card, le_rfl⟩).trans ?_
      rw [show intMatCast A *ᵥ natVecCast x₂ - b = (intMatCast A *ᵥ natVecCast x₂ - b₁) + (b₁ - b)
        by ring]
      exact parallelepipedNorm_add_le (intMatCast_det_ne_zero hB) _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hden_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
    have hRHS_nonneg : 0 ≤ (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
        (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
          1 / (2 : ℝ) ^ (((n' - m : ℕ) : ℝ) / (m : ℝ))) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hm_pos.le))))
    have hcol_le : (colMaxNorm (by omega : m ≤ n') A') ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        (colMaxNorm hmn A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
      Real.rpow_le_rpow (colMaxNorm_nonneg _ _) (colMaxNorm_submatrix_succAbove_le hmn A hj₀)
        (by positivity)
    have hIH_A : appBasis (by omega : m ≤ n') k A' ≤
        (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
          (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
            1 / (2 : ℝ) ^ (((n' - m : ℕ) : ℝ) / (m : ℝ))) *
          (colMaxNorm hmn A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((leadingSubmatrix hmn A).det.natAbs : ℕ) : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      refine hIH.trans ?_; rw [leadingSubmatrix_submatrix_succAbove hmn A hj₀]; gcongr
    have hb₁_app_step : appBasisAt hmn n' A b ≤ appBasis hmn n' A := by
      rw [appBasis_def]; exact le_csSup (appBasis_bddAbove hmn n' hB hcone) ⟨b, hb, rfl⟩
    have hb₁_app : appBasisAt (by omega : m ≤ n') k A' b₁ ≤ appBasis (by omega : m ≤ n') k A' := by
      rw [appBasis_def]; exact le_csSup (appBasis_bddAbove (by omega) k hB' hcone') ⟨b₁, hb₁, rfl⟩
    have halg := congrArg (· * (colMaxNorm hmn A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
      (((leadingSubmatrix hmn A).det.natAbs : ℕ) : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)))
      (geom_sum_step (k := k) hm (by omega : m ≤ n'))
    simp only [add_mul] at halg; rw [hx₂_b₁] at htri
    linarith [htri, hx₁_err, hx₂'_err, hb₁_app_step, hstep', hb₁_app, hIH_A, halg]

/-- Under the simplicial cone assumption $a_i \in \mathrm{pos}\{a_1, \dots, a_m\}$ and
invertibility of $B = (a_1, \dots, a_m)$ with $1 \le m \le k \le n$,
$$
\mathrm{app}_k(A) \le \mathrm{app}_{B, k}(A) \le
  \frac{2}{2^{1/m} - 1} \left(\frac{1}{2^{(k-m)/m}} - \frac{1}{2^{(n-m)/m}}\right)
  \mu^{(m-1)/m} |\det B|^{(m-1)/m}.
$$ -/
theorem thm_semigroup_general_bound {m n k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hB : (leadingSubmatrix (by omega : m ≤ n) A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix (by omega : m ≤ n) A)).col)) :
    appSemigroup (by omega) k A ≤ appBasis (by omega) k A ∧
      appBasis (by omega) k A ≤
        (2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) *
          (1 / (2 : ℝ) ^ (((k - m : ℕ) : ℝ) / (m : ℝ)) -
            1 / (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ))) *
          (colMaxNorm (by omega) A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((leadingSubmatrix (by omega) A).det.natAbs : ℕ) : ℝ) ^
            (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
  ⟨appSemigroup_le_appBasis (by omega) hmk hB hcone,
    thm_semigroup_general_bound_aux m hm (n - k) n k rfl hmk hkn A hB hcone⟩

/-- For $m \ge 1$, $2 / (2^{1/m} - 1) \le (2 / \log 2) m$. -/
theorem two_div_two_rpow_inv_sub_one_le {m : ℕ} (hm : 1 ≤ m) :
    2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1) ≤ (2 / Real.log 2) * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.log 2 / (m : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_one_div]
    linarith [Real.add_one_le_exp (Real.log 2 / (m : ℝ))]
  have hx_pos : 0 < Real.log 2 / (m : ℝ) := div_pos hlog2 hm_pos
  have hinv := one_div_le_one_div_of_le hx_pos hexp
  calc 2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)
      = 2 * (1 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) := by rw [mul_one_div]
    _ ≤ 2 * (1 / (Real.log 2 / (m : ℝ))) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = (2 / Real.log 2) * (m : ℝ) := by field_simp

/-- Asymptotic growth $2 / (2^{1/m} - 1) = \mathcal{O}(m)$ as $m \to \infty$ (Section 4). -/
theorem two_div_two_rpow_inv_sub_one_isBigO :
    (fun m : ℕ ↦ 2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1)) =O[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / Real.log 2, Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  have hden_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hnn : 0 ≤ 2 / ((2 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) - 1) := div_nonneg (by norm_num) hden_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
  exact two_div_two_rpow_inv_sub_one_le hm

private lemma appBasisAt_eq_zero_of_lt_inv_det {m n k : ℕ} (hmn : m ≤ n)
    {A : Matrix (Fin m) (Fin n) ℤ} (hB : (leadingSubmatrix hmn A).det ≠ 0)
    {y : Fin m → ℤ} (hlt : appBasisAt hmn k A (intVecCast y) <
      1 / ((leadingSubmatrix hmn A).det.natAbs : ℝ)) :
    appBasisAt hmn k A (intVecCast y) = 0 := by
  let B := leadingSubmatrix hmn A; let B_real := intMatCast B
  have hB_real : B_real.det ≠ 0 := intMatCast_det_ne_zero hB
  let S : Set ℝ := {r : ℝ | ∃ x : Fin n → ℕ,
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0).card ≤ k - m ∧
      r = parallelepipedNorm B_real (intMatCast A *ᵥ natVecCast x - intVecCast y)}
  have hne : S.Nonempty := ⟨parallelepipedNorm B_real (intMatCast A *ᵥ natVecCast (0 : Fin n → ℕ) -
    intVecCast y), 0, by simp, rfl⟩
  rw [appBasisAt_def] at hlt; obtain ⟨r, ⟨x, hx, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  let v_int : Fin m → ℤ := (A *ᵥ fun j ↦ (x j : ℤ)) - y
  have hv_cast : intVecCast v_int = intMatCast A *ᵥ natVecCast x - intVecCast y := by
    ext i; simp [v_int, intVecCast_apply, intMatCast_mulVec_natVecCast]
  have hD_pos : (0 : ℝ) < (B.det.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hB
  have hnorm_lt : ‖B_real⁻¹ *ᵥ intVecCast v_int‖ < 1 / (B.det.natAbs : ℝ) := by
    rwa [hv_cast, ← parallelepipedNorm_eq_norm_inv_mulVec hB_real]
  have hadj_zero : B.adjugate *ᵥ v_int = 0 := by
    ext c
    have hc_le : |(B_real⁻¹ *ᵥ intVecCast v_int) c| ≤ ‖B_real⁻¹ *ᵥ intVecCast v_int‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (B_real⁻¹ *ᵥ intVecCast v_int) c
    have hadj_c := congr_fun (mul_adjugate_intMatCast B hB v_int) c
    rw [Pi.smul_apply, smul_eq_mul, intVecCast_apply] at hadj_c
    have habs_det : |(B.det : ℝ)| = (B.det.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hlt1 : |((B.adjugate *ᵥ v_int) c : ℝ)| < 1 := calc
      |((B.adjugate *ᵥ v_int) c : ℝ)|
          = (B.det.natAbs : ℝ) * |(B_real⁻¹ *ᵥ intVecCast v_int) c| := by
            rw [← hadj_c, abs_mul, habs_det]
        _ ≤ (B.det.natAbs : ℝ) * ‖B_real⁻¹ *ᵥ intVecCast v_int‖ :=
            mul_le_mul_of_nonneg_left hc_le hD_pos.le
        _ < (B.det.natAbs : ℝ) * (1 / (B.det.natAbs : ℝ)) :=
            mul_lt_mul_of_pos_left hnorm_lt hD_pos
        _ = 1 := mul_one_div_cancel hD_pos.ne'
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
  have hv_zero : v_int = 0 := by
    have hmul : B *ᵥ (B.adjugate *ᵥ v_int) = 0 := by rw [hadj_zero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    ext c; exact (smul_eq_zero.mp (congr_fun hmul c)).resolve_left hB
  exact le_antisymm (appBasisAt_le_of_exists ⟨x, hx, by
    rw [← hv_cast, hv_zero, intVecCast_zero, parallelepipedNorm_zero]⟩)
    (appBasisAt_nonneg hmn k A (intVecCast y))

/-- When $B = (a_1, \dots, a_m)$ is invertible, $a_i \in \mathrm{pos}\{a_1, \dots, a_m\}$ for
all $i$, and $n \ge m + m \log_2(2 \mu^{(m-1)/m} |\det B|^{(2m-1)/m})$, every semigroup
element admits an exact $(n - 1)$-sparse representation, so $\mathrm{app}_{n-1}(A) = 0$. -/
theorem cor_semigroup_approx_to_exact {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hB : (leadingSubmatrix hmn A).det ≠ 0)
    (hcone : ∀ j : Fin n, realCol A j ∈
      PointedCone.hull ℝ (Set.range (intMatCast (leadingSubmatrix hmn A)).col))
    (hn : (m : ℝ) + (m : ℝ) * Real.logb 2
      (2 * (colMaxNorm hmn A) ^ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
        (((leadingSubmatrix hmn A).det.natAbs : ℕ) : ℝ) ^
          (((2 * m - 1 : ℕ) : ℝ) / (m : ℝ))) ≤ (n : ℝ)) :
    appSemigroup hmn (n - 1) A = 0 := by
  let B := leadingSubmatrix hmn A; let B_real := intMatCast B
  have hB_real : B_real.det ≠ 0 := intMatCast_det_ne_zero hB
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let exp₁ : ℝ := ((m - 1 : ℕ) : ℝ) / (m : ℝ); let exp₂ : ℝ := ((2 * m - 1 : ℕ) : ℝ) / (m : ℝ)
  let C : ℝ := 2 * (colMaxNorm hmn A) ^ exp₁ * (B.det.natAbs : ℝ) ^ exp₂
  have hC2 : 2 ≤ C := by
    have hμ : 1 ≤ (colMaxNorm hmn A) ^ exp₁ :=
      Real.one_le_rpow (one_le_colMaxNorm hmn (by omega) hB) (by dsimp [exp₁]; positivity)
    have hD : 1 ≤ (B.det.natAbs : ℝ) ^ exp₂ :=
      Real.one_le_rpow (by exact_mod_cast Int.natAbs_pos.mpr hB) (by dsimp [exp₂]; positivity)
    dsimp [C]; nlinarith
  have hlog1 : 1 ≤ Real.logb 2 C := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hC2
  have hn_ge : m + 1 ≤ n := by
    have : m + m ≤ n := by exact_mod_cast (by nlinarith : (m : ℝ) + (m : ℝ) ≤ (n : ℝ))
    omega
  have hbasis_zero : appBasis hmn (n - 1) A = 0 := by
    by_cases hD1 : B.det.natAbs = 1
    · refine le_antisymm (appBasis_le_of_forall fun b hb ↦ ?_) (appBasis_nonneg hmn (n - 1) A)
      obtain ⟨y, rfl⟩ := mem_intSemigroup.mp hb
      let v_int : Fin m → ℤ := A *ᵥ fun j ↦ (y j : ℤ)
      let u_int : Fin m → ℤ := B.det • (B.adjugate *ᵥ v_int)
      have hdet_sq : B.det * B.det = 1 := by
        rcases Int.natAbs_eq_iff.mp hD1 with h | h <;> rw [h] <;> norm_num
      have hBu : B *ᵥ u_int = v_int := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, hdet_sq, one_smul]
      have hb_cone : intVecCast v_int ∈ PointedCone.hull ℝ (Set.range B_real.col) := by
        rw [← intMatCast_mulVec_natVecCast, intMatCast_mulVec_eq_sum_realCol]
        exact Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _ (Nat.cast_nonneg _) (hcone j)
      have hu_nn : ∀ c : Fin m, 0 ≤ u_int c := fun c ↦ by
        have h := inv_mulVec_nonneg_of_mem_cone hB_real hb_cone c
        rw [← show B_real *ᵥ intVecCast u_int = intVecCast v_int by
          rw [intMatCast_mulVec_intVecCast, hBu], inv_mulVec_mulVec hB_real.isUnit,
          intVecCast_apply] at h; exact_mod_cast h
      let q : Fin m → ℕ := fun c ↦ (u_int c).toNat
      have hq : (fun c ↦ (q c : ℤ)) = u_int := funext fun c ↦ Int.toNat_of_nonneg (hu_nn c)
      let x : Fin n → ℕ := fun i ↦ if h : i.val < m then q ⟨i.val, h⟩ else 0
      refine appBasisAt_le_of_exists ⟨x, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ x i ≠ 0) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hi; simp [x, Nat.not_lt.mpr hi]
        simp [hfilt]
      · have hAx : intMatCast A *ᵥ natVecCast x = intMatCast A *ᵥ natVecCast y := by
          calc intMatCast A *ᵥ natVecCast x = B_real *ᵥ natVecCast q := mulVec_leadingPart hmn A q
            _ = intVecCast (B *ᵥ u_int) := by rw [← hq, intMatCast_mulVec_natVecCast]
            _ = intMatCast A *ᵥ natVecCast y := by rw [hBu, intMatCast_mulVec_natVecCast]
        rw [hAx, sub_self, parallelepipedNorm_zero]
    · have hB_pos : 0 < B.det.natAbs := Int.natAbs_pos.mpr hB
      have hD2 : 2 ≤ B.det.natAbs := by omega
      obtain ⟨M, hM, hM_eq⟩ := exists_nat_eq_colMaxNorm_mul_natAbs_det hm hmn hB hcone
      have hC_le : C ≤ (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) := by
        have hlog_le : Real.logb 2 C ≤ ((n - m : ℕ) : ℝ) / (m : ℝ) := by
          rw [Nat.cast_sub hmn, le_div_iff₀ hm_pos]; linarith
        calc C = (2 : ℝ) ^ Real.logb 2 C :=
              (Real.rpow_logb zero_lt_two (by norm_num) (by linarith)).symm
          _ ≤ (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
      let L_real : ℝ := (2 : ℝ) ^ (((n - m : ℕ) : ℝ) / (m : ℝ)) / (M : ℝ) ^ exp₁
      have hL_ge : 2 * (B.det.natAbs : ℝ) ≤ L_real := by
        have hM_pow : (M : ℝ) ^ exp₁ = (colMaxNorm hmn A) ^ exp₁ * (B.det.natAbs : ℝ) ^ exp₁ := by
          rw [hM_eq]; exact Real.mul_rpow (colMaxNorm_nonneg hmn A) (Nat.cast_nonneg _)
        have hD_pow : (B.det.natAbs : ℝ) ^ exp₂ =
            (B.det.natAbs : ℝ) * (B.det.natAbs : ℝ) ^ exp₁ := by
          have hexp : exp₂ = 1 + exp₁ := by
            dsimp [exp₂, exp₁]
            rw [show 2 * m - 1 = m + (m - 1) by omega, Nat.cast_add, add_div, div_self hm_pos.ne']
          rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
        have hC_eq : C = 2 * (B.det.natAbs : ℝ) * (M : ℝ) ^ exp₁ := by
          dsimp [C]; rw [hM_pow, hD_pow]; ring
        rw [le_div_iff₀ (by positivity), ← hC_eq]; exact hC_le
      let l : ℕ := B.det.natAbs + 1
      have hl_lt : (l : ℝ) < L_real := by
        have hD_real : (2 : ℝ) ≤ (B.det.natAbs : ℝ) := by exact_mod_cast hD2
        have hl_eq : (l : ℝ) = (B.det.natAbs : ℝ) + 1 := by simp [l]
        linarith
      have hle_inv := appBasis_n_sub_one_le_inv_of_lt hm hn_ge hM (by omega) hB hcone hM_eq
        (l_pow_m_lt_pow_two hm hM hl_lt)
      have hlt_inv : appBasis hmn (n - 1) A < 1 / (B.det.natAbs : ℝ) :=
        hle_inv.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by simp [l]))
      refine le_antisymm (appBasis_le_of_forall fun b hb ↦ ?_) (appBasis_nonneg hmn (n - 1) A)
      obtain ⟨y, rfl⟩ := mem_intSemigroup.mp hb
      have hpt : appBasisAt hmn (n - 1) A (intMatCast A *ᵥ natVecCast y) <
          1 / (B.det.natAbs : ℝ) := by
        have hle_sup : appBasisAt hmn (n - 1) A (intMatCast A *ᵥ natVecCast y) ≤
            appBasis hmn (n - 1) A := by
          rw [appBasis_def]
          exact le_csSup (appBasis_bddAbove hmn (n - 1) hB hcone) ⟨_, ⟨y, rfl⟩, rfl⟩
        exact hle_sup.trans_lt hlt_inv
      rw [intMatCast_mulVec_natVecCast] at hpt ⊢
      exact (appBasisAt_eq_zero_of_lt_inv_det hmn hB hpt).le
  exact le_antisymm ((appSemigroup_le_appBasis hmn (by omega) hB hcone).trans_eq hbasis_zero)
    (appSemigroup_nonneg hmn (n - 1) A)

/-- Counterexample refuting the literal hypothesis `a_i ∈ pos{a_1, ..., a_n}` in Corollary 2
(`sparse_approximation2.tex:427`): for `m = 1`, `n = 2`, and `A = (1, -2)`, `A` has full row rank,
`B = (1)` is invertible, every column belongs to `pos{a_1, a_2}`, and
`1 + 1 * log_2(2 * μ^0 * |det B|^1) ≤ 2`, yet `appSemigroup _ 1 A = 1 ≠ 0`. -/
theorem cor_semigroup_approx_to_exact_literal_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => -2
    HasFullRowRank A ∧
      (leadingSubmatrix (by decide : 1 ≤ 2) A).det ≠ 0 ∧
      (∀ j : Fin 2, realCol A j ∈ PointedCone.hull ℝ (Set.range (realCol A))) ∧
      (1 : ℝ) + (1 : ℝ) * Real.logb 2
        (2 * (colMaxNorm (by decide : 1 ≤ 2) A) ^ (((1 - 1 : ℕ) : ℝ) / (1 : ℝ)) *
          (((leadingSubmatrix (by decide : 1 ≤ 2) A).det.natAbs : ℕ) : ℝ) ^
            (((2 * 1 - 1 : ℕ) : ℝ) / (1 : ℝ))) ≤ (2 : ℝ) ∧
      appSemigroup (by decide : 1 ≤ 2) (2 - 1) A = 1 ∧
      appSemigroup (by decide : 1 ≤ 2) (2 - 1) A ≠ 0 := by
  intro A
  have hB_eq : leadingSubmatrix (by decide : 1 ≤ 2) A = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j; fin_cases i; fin_cases j; simp [leadingSubmatrix_apply, A]
  have hB_det : (leadingSubmatrix (by decide : 1 ≤ 2) A).det = 1 := by
    rw [hB_eq, Matrix.det_one]
  have hB_ne : (leadingSubmatrix (by decide : 1 ≤ 2) A).det ≠ 0 := by rw [hB_det]; norm_num
  have hfull : HasFullRowRank A :=
    (hasFullRowRank_iff_exists_det_ne_zero A).mpr
      ⟨⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩, by simpa using hB_ne⟩
  have hB_real : intMatCast (leadingSubmatrix (by decide : 1 ≤ 2) A) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hB_eq]; ext i j; fin_cases i; fin_cases j; simp
  have hnorm : ∀ v : Fin 1 → ℝ,
      parallelepipedNorm (intMatCast (leadingSubmatrix (by decide : 1 ≤ 2) A)) v = |v 0| := by
    intro v; rw [hB_real, parallelepipedNorm_one]
    refine le_antisymm ?_ (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0)
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  have hmul : ∀ x : Fin 2 → ℕ,
      (intMatCast A *ᵥ natVecCast x) 0 = (((x 0 : ℤ) - 2 * (x 1 : ℤ) : ℤ) : ℝ) := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, intMatCast_apply, natVecCast_apply, A,
      Matrix.of_apply]
    push_cast; norm_num; ring
  have h_le_one : ∀ b ∈ intSemigroup A,
      appSemigroupAt (by decide : 1 ≤ 2) (2 - 1) A b ≤ 1 := by
    rintro _ ⟨y, rfl⟩
    let s : ℤ := (y 0 : ℤ) - 2 * (y 1 : ℤ)
    by_cases hs : 0 ≤ s
    · refine appSemigroupAt_le_of_exists ⟨![s.toNat, 0], ?_, ?_⟩
      · have hsub : (Finset.univ.filter fun i : Fin 2 ↦ ![s.toNat, 0] i ≠ 0) ⊆ {0} := by
          intro i hi; fin_cases i <;> simp_all
        rw [supportCard_def]
        exact (Finset.card_le_card hsub).trans (by decide)
      · rw [hnorm, Pi.sub_apply, hmul, hmul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]
        have hzero : (((s.toNat : ℕ) : ℤ) - 2 * 0 : ℤ) = s := by
          have : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
          omega
        rw [hzero, sub_self, abs_zero]; norm_num
    · have hs_neg : 0 ≤ -s := by omega
      let t : ℕ := (-s).toNat
      refine appSemigroupAt_le_of_exists ⟨![0, t / 2], ?_, ?_⟩
      · have hsub : (Finset.univ.filter fun i : Fin 2 ↦ ![0, t / 2] i ≠ 0) ⊆ {1} := by
          intro i hi; fin_cases i <;> simp_all
        rw [supportCard_def]
        exact (Finset.card_le_card hsub).trans (by decide)
      · rw [hnorm, Pi.sub_apply, hmul, hmul]
        have ht : (t : ℤ) = -s := Int.toNat_of_nonneg hs_neg
        have hmod : (0 : ℤ) - 2 * ((t / 2 : ℕ) : ℤ) - s = ((t % 2 : ℕ) : ℤ) := by
          have hdiv := Nat.div_add_mod t 2; omega
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]
        dsimp only [s] at hmod
        rw [← Int.cast_sub, hmod, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (show t % 2 ≤ 1 by omega)
  have hbdd : BddAbove {r : ℝ | ∃ b ∈ intSemigroup A,
      r = appSemigroupAt (by decide : 1 ≤ 2) (2 - 1) A b} :=
    ⟨1, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ h_le_one b hb⟩
  have happ_le : appSemigroup (by decide : 1 ≤ 2) (2 - 1) A ≤ 1 := by
    rw [appSemigroup_def]
    exact csSup_le ⟨appSemigroupAt _ _ A 0, 0, zero_mem_intSemigroup A, rfl⟩
      fun _ ⟨b, hb, hr⟩ ↦ hr ▸ h_le_one b hb
  have happ_ge : 1 ≤ appSemigroup (by decide : 1 ≤ 2) (2 - 1) A := by
    let b₀ : Fin 1 → ℝ := intMatCast A *ᵥ natVecCast ![1, 1]
    refine le_appSemigroup_of_exists hbdd ⟨b₀, ⟨![1, 1], rfl⟩, ?_⟩
    rw [appSemigroupAt_def]
    refine le_csInf ⟨_, 0, by simp, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hnorm, Pi.sub_apply, hmul]
    dsimp only [b₀]; rw [hmul]
    have hzero : x 0 = 0 ∨ x 1 = 0 := by
      by_contra hno; push Not at hno
      have hcard : 2 ≤ supportCard x := by
        rw [supportCard_def]
        refine le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 2)).card) (Finset.card_le_card ?_)
        intro i hi; fin_cases i <;> simp [hno]
      omega
    let d : ℤ := (x 0 : ℤ) - 2 * (x 1 : ℤ) - ((1 : ℤ) - 2 * (1 : ℤ))
    have hd_abs : (1 : ℤ) ≤ |d| := by
      by_cases hd0 : 0 ≤ d
      · rw [abs_of_nonneg hd0]; rcases hzero with hx0 | hx1 <;> dsimp only [d] <;> omega
      · rw [abs_of_neg (by omega)]; rcases hzero with hx0 | hx1 <;> dsimp only [d] <;> omega
    have hrew : ((((x 0 : ℤ) - 2 * (x 1 : ℤ) : ℤ) : ℝ) -
        ((((![1, 1] 0 : ℕ) : ℤ) - 2 * ((![1, 1] 1 : ℕ) : ℤ) : ℤ) : ℝ)) = (d : ℝ) := by
      simp [d]
    rw [hrew]; exact_mod_cast hd_abs
  have happ_eq : appSemigroup (by decide : 1 ≤ 2) (2 - 1) A = 1 := le_antisymm happ_le happ_ge
  refine ⟨hfull, hB_ne, fun j ↦ PointedCone.subset_hull ⟨j, rfl⟩, ?_, happ_eq, ?_⟩
  · rw [hB_det]; simp; norm_num [Real.logb_self_eq_one one_lt_two]
  · rw [happ_eq]; exact one_ne_zero

end Theorem6AndCorollary2

end Papers.arxiv_2410_23990

end
