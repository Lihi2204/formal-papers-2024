module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. K. Kozlov, "A note on Jordan-Kronecker
   invariants of semi-direct sums of sl(n) with a commutative ideal", arXiv:2409.04454v1,
   https://arxiv.org/abs/2409.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2409_04454.VorontsovInvariance

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Algebraic Independence of Kozlov's $k$-Element Coadjoint Invariant Family

This module constructs the $k$-element family `kozlovInvariants` of homogeneous Vorontsov
determinants for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$ when $0 < k < n$, $n = kd + r$, and
$r \in \{1, k - 1\}$, inherits their homogeneity and coadjoint invariance from
`CoadjointInvariants` and `VorontsovInvariance`, and proves their algebraic independence over
any field $K$ of characteristic zero.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_04454.kozlovColumnChoice`,
  `Papers.arxiv_2409_04454.kozlovInvariants`: the $k$-element family of Vorontsov
  determinants $f_0, \dots, f_{k-1}$ for $r = 1$ or $r = k - 1$.
* `Papers.arxiv_2409_04454.kozlovInvariants_mem_homogeneousSubmodule`,
  `Papers.arxiv_2409_04454.kozlovInvariants_mem_lieInvariants`: homogeneity of degree
  $\frac{(d + 1)(n + r)}{2}$ and coadjoint invariance of each $f_i$.
* `Papers.arxiv_2409_04454.algebraicIndependent_kozlovInvariants`: algebraic independence of
  `kozlovInvariants K hk hn hr` over $K$ in characteristic zero.

## Source correspondence

* Proof of Theorem 1.1 (`main.tex`, line 80, sentences 5–6):
  - Choice of $k$ invariants $f_1, \dots, f_k$ of degree $\frac{(d + 1)(n + r)}{2}$ for $r = 1$
    or $r = k - 1$: `kozlovColumnChoice`, `kozlovInvariants`,
    `kozlovInvariants_mem_homogeneousSubmodule`, `kozlovInvariants_mem_lieInvariants`.
  - Algebraic independence of $f_1, \dots, f_k$ for $0 < k < n$, $n = kd + r$, and
    $r \in \{1, k - 1\}$: `algebraicIndependent_kozlovInvariants`.
-/

public section

namespace Papers.arxiv_2409_04454

open LieAlgebra LieAlgebra.SpecialLinearSemidirect Matrix

/-! ### 5. The $k$-Element Kozlov Family and Algebraic Independence -/

/-- Choice of the $r$ right-hand columns from `Fin k` for the $i$-th invariant
($i \in \mathrm{Fin}\,k$) when $r = 1$ or $r = k - 1$:
* for $r = 1$, the single column is $i$;
* for $r \neq 1$ (so $r = k - 1$), the $k - 1$ columns list $\mathrm{Fin}\,k \setminus \{i\}$ in
  increasing order via `Fin.succAbove`. -/
def kozlovColumnChoice {k r : ℕ} (hk : 0 < k) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    Fin r → Fin k :=
  if hr1 : r = 1 then
    fun _ ↦ i
  else
    fun t ↦
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have htr : r = k - 1 := hr.resolve_left hr1
      Fin.cast hk1 ((Fin.cast hk1.symm i).succAbove (Fin.cast htr t))

/-- Unapplied definition of `kozlovColumnChoice`. -/
theorem kozlovColumnChoice_def {k r : ℕ} (hk : 0 < k) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    kozlovColumnChoice hk hr i =
      if hr1 : r = 1 then
        fun _ ↦ i
      else
        fun t ↦
          Fin.cast (Nat.sub_add_cancel hk)
            ((Fin.cast (Nat.sub_add_cancel hk).symm i).succAbove
              (Fin.cast (hr.resolve_left hr1) t)) := by
  rfl

/-- Column choice when $r = 1$. -/
@[simp]
theorem kozlovColumnChoice_of_eq_one {k r : ℕ} (hk : 0 < k) (hr : r = 1 ∨ r = k - 1)
    (hr1 : r = 1) (i : Fin k) (t : Fin r) :
    kozlovColumnChoice hk hr i t = i := by
  simp [kozlovColumnChoice, hr1]

/-- Column value formula when $r \neq 1$ (so $r = k - 1$). -/
theorem kozlovColumnChoice_val_of_ne_one {k r : ℕ} (hk : 0 < k) (hr : r = 1 ∨ r = k - 1)
    (hr1 : r ≠ 1) (i : Fin k) (t : Fin r) :
    (kozlovColumnChoice hk hr i t).1 = if t.1 < i.1 then t.1 else t.1 + 1 := by
  simp only [kozlovColumnChoice, dite_eq_right hr1, Fin.val_cast, Fin.succAbove]
  split_ifs with hlt hti <;> simp_all [Fin.lt_def]

/-- The $k$-element family of coadjoint polynomial invariants $f_0, \dots, f_{k-1}$ in
$S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$ for $n = kd + r$ and $r \in \{1, k - 1\}$. -/
noncomputable def kozlovInvariants (K : Type*) [Field K] {n k d r : ℕ} (hk : 0 < k)
    (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  vorontsovDet K d hn (kozlovColumnChoice hk hr i)

/-- Unapplied definition of `kozlovInvariants`. -/
theorem kozlovInvariants_def (K : Type*) [Field K] {n k d r : ℕ} (hk : 0 < k)
    (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    kozlovInvariants K hk hn hr =
      fun i ↦ vorontsovDet K d hn (kozlovColumnChoice hk hr i) := by
  rfl

/-- Pointwise evaluation of `kozlovInvariants` in terms of `vorontsovDet`. -/
@[simp, grind =]
theorem kozlovInvariants_apply (K : Type*) [Field K] {n k d r : ℕ} (hk : 0 < k)
    (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    kozlovInvariants K hk hn hr i = vorontsovDet K d hn (kozlovColumnChoice hk hr i) := by
  rfl

/-- Each `kozlovInvariants K hk hn hr i` is homogeneous of degree $\frac{(d + 1)(n + r)}{2}$. -/
theorem kozlovInvariants_mem_homogeneousSubmodule (K : Type*) [Field K] {n k d r : ℕ}
    (hk : 0 < k) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    kozlovInvariants K hk hn hr i ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (SpecialLinearSemidirect (Fin n) (Fin k) K) ((d + 1) * (n + r) / 2) :=
  vorontsovDet_mem_homogeneousSubmodule K d hn (kozlovColumnChoice hk hr i)

/-- Each `kozlovInvariants K hk hn hr i` is a coadjoint invariant in characteristic zero. -/
theorem kozlovInvariants_mem_lieInvariants (K : Type*) [Field K] [CharZero K] {n k d r : ℕ}
    (hk : 0 < k) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) (i : Fin k) :
    kozlovInvariants K hk hn hr i ∈
      TauCeti.SymmetricAlgebra.lieInvariants K
        (SpecialLinearSemidirect (Fin n) (Fin k) K)
        (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  vorontsovDet_mem_lieInvariants K d hn (kozlovColumnChoice hk hr i)

private theorem algebraicIndependent_signed_monomial {K ι : Type*} [Field K]
    (s : ι → K) (hs : ∀ i, s i ≠ 0) (e : ι → (ι →₀ ℕ))
    (he : Function.Injective (Finsupp.linearCombination ℕ e)) :
    AlgebraicIndependent K
      (fun i : ι ↦ MvPolynomial.monomial (e i) (s i) : ι → MvPolynomial ι K) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  ext α
  change p.coeff α = 0
  let g : (ι →₀ ℕ) →ₗ[ℕ] (ι →₀ ℕ) := Finsupp.linearCombination ℕ e
  have hprod : ∀ β : ι →₀ ℕ,
      ∏ i ∈ β.support, (MvPolynomial.monomial (e i) (s i) : MvPolynomial ι K) ^ (β i) =
        MvPolynomial.monomial (g β) (∏ i ∈ β.support, (s i) ^ (β i)) := by
    intro β
    have hpow : ∀ i ∈ β.support,
        (MvPolynomial.monomial (e i) (s i) : MvPolynomial ι K) ^ (β i) =
          MvPolynomial.monomial (β i • e i) ((s i) ^ (β i)) := by
      intro i _
      rw [MvPolynomial.monomial_pow]
    rw [Finset.prod_congr rfl hpow]
    have hfin : ∀ (S : Finset ι),
        ∏ i ∈ S, (MvPolynomial.monomial (β i • e i) ((s i) ^ (β i)) : MvPolynomial ι K) =
          MvPolynomial.monomial (∑ i ∈ S, β i • e i) (∏ i ∈ S, (s i) ^ (β i)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S haS ih =>
        rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih,
          MvPolynomial.monomial_mul_monomial]
    rw [hfin β.support]
    rfl
  have haeval : MvPolynomial.aeval (fun i ↦ MvPolynomial.monomial (e i) (s i)) p =
      ∑ β ∈ p.support,
        MvPolynomial.monomial (g β) (p.coeff β * ∏ i ∈ β.support, (s i) ^ (β i)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod, hprod β,
      MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial]
  have hcoeff := congrArg (fun q : MvPolynomial ι K ↦ q.coeff (g α)) hp
  rw [haeval, MvPolynomial.coeff_sum] at hcoeff
  change ∑ x ∈ p.support, (MvPolynomial.monomial (g x) _).coeff (g α) = 0 at hcoeff
  by_cases hα : α ∈ p.support
  · rw [Finset.sum_eq_single α] at hcoeff
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
      have hnz : ∏ i ∈ α.support, (s i) ^ (α i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hs i)
      exact (mul_eq_zero.mp hcoeff).resolve_right hnz
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h ↦ hβα (he h))]
    · intro hnot; exact (hnot hα).elim
  · exact MvPolynomial.notMem_support_iff.mp hα

private def shiftKrylovL (R : Type*) [One R] [Zero R] (n k : ℕ) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun a j ↦ if a.1 = j.1 then 1 else 0

private def shiftKrylovZ {R : Type*} [One R] [Zero R] {n k d r : ℕ}
    (hd : 1 ≤ d) (hn : n = k * d + r) (B : Matrix (Fin r) (Fin k) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦
    have : k * d = k * (d - 1) + k := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, mul_add, mul_one]
    if b.1 < k * (d - 1) ∧ a.1 = b.1 + k then 1
    else if h : (k * (d - 1) ≤ b.1 ∧ b.1 < k * d) ∧ k * d ≤ a.1 then
      B ⟨a.1 - k * d, by omega⟩ ⟨b.1 - k * (d - 1), by omega⟩
    else 0

private theorem shiftKrylov_pow_lt {R : Type*} [CommRing R] {n k d r : ℕ}
    (hk : 0 < k) (hd : 1 ≤ d) (hn : n = k * d + r) (B : Matrix (Fin r) (Fin k) R)
    {m : ℕ} (hm : m < d) (i : Fin n) (j : Fin k) :
    ((shiftKrylovZ hd hn B ^ m) * shiftKrylovL R n k) i j =
      if i.1 = m * k + j.1 then 1 else 0 := by
  have hkd : k * d = k * (d - 1) + k := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, mul_add, mul_one]
  induction m generalizing i j with
  | zero =>
    simp [shiftKrylovL]
  | succ m ih =>
    have hm_lt : m < d := Nat.lt_of_succ_lt hm
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [ih hm_lt]
    have hb_lt : m * k + j.1 < k * (d - 1) := by
      have hj := j.2
      have hmd : m + 1 ≤ d - 1 := by omega
      have h1 : m * k + j.1 < (m + 1) * k := by nlinarith
      have h2 : (m + 1) * k ≤ (d - 1) * k := Nat.mul_le_mul_right k hmd
      linarith [mul_comm k (d - 1)]
    have hle_kd : k * (d - 1) ≤ k * d := Nat.mul_le_mul_left k (Nat.sub_le d 1)
    have hb_fin : m * k + j.1 < n := by omega
    have hmk_eq : (m + 1) * k = m * k + k := by ring
    rw [Finset.sum_eq_single ⟨m * k + j.1, hb_fin⟩]
    · simp only [shiftKrylovZ, Matrix.of_apply, ↓reduceIte, mul_one]
      by_cases hi : i.1 = (m + 1) * k + j.1
      · have hcond1 : m * k + j.1 < k * (d - 1) ∧ i.1 = m * k + j.1 + k :=
          ⟨hb_lt, by omega⟩
        rw [ite_eq_left hcond1, ite_eq_left hi]
      · have hcond1 : ¬ (m * k + j.1 < k * (d - 1) ∧ i.1 = m * k + j.1 + k) := by
          intro hc; apply hi; omega
        have hcond2 : ¬ ((k * (d - 1) ≤ m * k + j.1 ∧ m * k + j.1 < k * d) ∧ k * d ≤ i.1) := by
          intro hc; exact absurd hc.1.1 (by omega)
        rw [ite_eq_right hcond1, dite_eq_right hcond2, ite_eq_right hi]
    · intro c _ hc
      have hval : c.1 ≠ m * k + j.1 := fun h ↦ hc (Fin.ext h)
      rw [ite_eq_right hval, mul_zero]
    · intro hc; exact (hc (Finset.mem_univ _)).elim

private theorem shiftKrylov_det_eq_minor {R : Type*} [CommRing R] {n k d r : ℕ}
    (hk : 0 < k) (hd : 1 ≤ d) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (B : Matrix (Fin r) (Fin k) R) :
    (shiftKrylovZ hd hn B).trace = 0 ∧
      (krylovColumnMatrix d hn cols (shiftKrylovZ hd hn B) (shiftKrylovL R n k)).det =
        (B.submatrix id cols).det := by
  have hkd : k * d = k * (d - 1) + k := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, mul_add, mul_one]
  let L := shiftKrylovL R n k
  let Z := shiftKrylovZ hd hn B
  change Z.trace = 0 ∧ (krylovColumnMatrix d hn cols Z L).det = (B.submatrix id cols).det
  have hZ_tr : Z.trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    dsimp only [Matrix.diag, Z, shiftKrylovZ, Matrix.of_apply]
    split_ifs with h1 h2
    · omega
    · omega
    · rfl
  refine ⟨hZ_tr, ?_⟩
  have hpow_lt : ∀ {m : ℕ}, m < d → ∀ (i : Fin n) (j : Fin k),
      ((Z ^ m) * L) i j = if i.1 = m * k + j.1 then 1 else 0 :=
    fun hm i j ↦ shiftKrylov_pow_lt hk hd hn B hm i j
  have hpow_d : ∀ (i : Fin n) (j : Fin k),
      ((Z ^ d) * L) i j =
        if hi : k * d ≤ i.1 then B ⟨i.1 - k * d, by omega⟩ j else 0 := by
    intro i j
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ', Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    have hd1 : d - 1 < d := by omega
    simp_rw [hpow_lt hd1]
    have hdmul : (d - 1) * k = k * (d - 1) := by ring
    have hb_lt_kd : k * (d - 1) + j.1 < k * d := by have := j.2; omega
    have hb_fin : (d - 1) * k + j.1 < n := by omega
    rw [Finset.sum_eq_single ⟨(d - 1) * k + j.1, hb_fin⟩]
    · simp only [Z, shiftKrylovZ, Matrix.of_apply, ↓reduceIte, mul_one]
      have hnot1 : ¬ ((d - 1) * k + j.1 < k * (d - 1) ∧ i.1 = (d - 1) * k + j.1 + k) := by
        rintro ⟨hlt, _⟩; omega
      rw [ite_eq_right hnot1]
      by_cases hi : k * d ≤ i.1
      · have hcond2 : (k * (d - 1) ≤ (d - 1) * k + j.1 ∧
            (d - 1) * k + j.1 < k * d) ∧ k * d ≤ i.1 :=
          ⟨⟨by omega, by omega⟩, hi⟩
        rw [dite_eq_left hcond2, dite_eq_left hi]
        refine congrArg (B ⟨i.1 - k * d, by omega⟩) ?_
        ext; dsimp only; rw [hdmul]; omega
      · have hnot2 : ¬ ((k * (d - 1) ≤ (d - 1) * k + j.1 ∧
            (d - 1) * k + j.1 < k * d) ∧ k * d ≤ i.1) := fun h ↦ hi h.2
        rw [dite_eq_right hnot2, dite_eq_right hi]
    · intro c _ hc
      have hval : c.1 ≠ (d - 1) * k + j.1 := fun h ↦ hc (Fin.ext h)
      rw [ite_eq_right hval, mul_zero]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  let e : Fin (k * d) ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  have he_inl (x : Fin (k * d)) : (e (Sum.inl x)).1 = x.1 := by simp [e]
  have he_inr (x : Fin r) : (e (Sum.inr x)).1 = k * d + x.1 := by simp [e]
  rw [← Matrix.det_reindex_self e.symm (krylovColumnMatrix d hn cols Z L)]
  have hblocks : Matrix.reindex e.symm e.symm (krylovColumnMatrix d hn cols Z L) =
      Matrix.fromBlocks (1 : Matrix (Fin (k * d)) (Fin (k * d)) R) 0 0 (B.submatrix id cols) := by
    ext x y
    rcases x with p | p <;> rcases y with q | q
    · have hq_lt : (e (Sum.inl q)).1 < k * d := by rw [he_inl]; exact q.2
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, krylovColumnMatrix_apply]
      rw [dite_eq_left hq_lt]
      simp only [he_inl]
      have hq_div : q.1 / k < d :=
        (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm d k]; exact q.2)
      rw [hpow_lt hq_div, he_inl]
      have hq_eq : (q.1 / k) * k + q.1 % k = q.1 := by
        have := Nat.div_add_mod q.1 k; linarith
      simp [hq_eq, Matrix.one_apply, Fin.ext_iff]
    · have hnot : ¬ (e (Sum.inr q)).1 < k * d := by rw [he_inr]; omega
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, krylovColumnMatrix_apply,
        dite_eq_right hnot, hpow_d]
      rw [dite_eq_right (by rw [he_inl]; omega)]
    · have hq_lt : (e (Sum.inl q)).1 < k * d := by rw [he_inl]; exact q.2
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, krylovColumnMatrix_apply]
      rw [dite_eq_left hq_lt]
      simp only [he_inl]
      have hq_div : q.1 / k < d :=
        (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm d k]; exact q.2)
      rw [hpow_lt hq_div, he_inr]
      have hq_eq : (q.1 / k) * k + q.1 % k = q.1 := by
        have := Nat.div_add_mod q.1 k; linarith
      rw [hq_eq, ite_eq_right (by omega)]
    · have hnot : ¬ (e (Sum.inr q)).1 < k * d := by rw [he_inr]; omega
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂, krylovColumnMatrix_apply, dite_eq_right hnot, hpow_d, id_eq]
      rw [dite_eq_left (by rw [he_inr]; omega)]
      congr 1
      · ext; simp [he_inr]
      · exact congrArg cols (by ext; simp [he_inr])
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private def cycleLastPerm {r : ℕ} (hr2 : 2 ≤ r) (i : Fin r) : Equiv.Perm (Fin r) where
  toFun t :=
    if t.1 < i.1 then t
    else if h : t.1 < r - 1 then ⟨t.1 + 1, by omega⟩
    else i
  invFun s :=
    if s.1 < i.1 then s
    else if s.1 = i.1 then ⟨r - 1, by omega⟩
    else ⟨s.1 - 1, by omega⟩
  left_inv t := by
    have hi := i.2; have ht := t.2
    dsimp only
    by_cases h1 : t.1 < i.1
    · simp [h1]
    · by_cases h2 : t.1 < r - 1
      · have h3 : ¬ (t.1 + 1 < i.1) := by omega
        have h4 : ¬ (t.1 + 1 = i.1) := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2, Fin.ext_iff]; omega
  right_inv s := by
    have hi := i.2; have hs := s.2
    dsimp only
    by_cases h1 : s.1 < i.1
    · simp [h1]
    · by_cases h2 : s.1 = i.1
      · have h3 : ¬ (r - 1 < i.1) := by omega
        simp [h2, h3, Fin.ext_iff]
      · have h3 : ¬ (s.1 - 1 < i.1) := by omega
        have h4 : s.1 - 1 < r - 1 := by omega
        simp [h1, h2, h3, h4, Fin.ext_iff]; omega

/-- For $0 < k < n$, $n = kd + r$, and $r \in \{1, k - 1\}$, the $k$ homogeneous coadjoint
invariants `kozlovInvariants K hk hn hr` are algebraically independent over any field $K$ of
characteristic zero. -/
theorem algebraicIndependent_kozlovInvariants (K : Type*) [Field K] [CharZero K] {n k d r : ℕ}
    (hk : 0 < k) (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    AlgebraicIndependent K (kozlovInvariants K hk hn hr) := by
  let R := MvPolynomial (Fin k) K
  by_cases hr1 : r = 1
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
      simp [h0, hr1] at hn; omega
    let B : Matrix (Fin r) (Fin k) R := Matrix.of fun _ j ↦ MvPolynomial.X j
    let L := shiftKrylovL R n k
    let Z := shiftKrylovZ hd hn B
    have hcomp : (SymmetricAlgebra.lift (evalPairLinear Z L)) ∘ (kozlovInvariants K hk hn hr) =
        MvPolynomial.X := by
      funext i
      obtain ⟨hZ_tr, hdet⟩ := shiftKrylov_det_eq_minor hk hd hn
        (kozlovColumnChoice hk hr i) B
      rw [Function.comp_apply, kozlovInvariants_apply,
        lift_evalPairLinear_vorontsovDet d hn _ Z hZ_tr L, hdet]
      subst hr1
      simp [B, Matrix.det_unique]
    refine AlgebraicIndependent.of_comp (SymmetricAlgebra.lift (evalPairLinear Z L)) ?_
    rw [hcomp]
    exact MvPolynomial.algebraicIndependent_X (Fin k) K
  · have htr : r = k - 1 := hr.resolve_left hr1
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hk_eq1 : k = 1 := by omega
      subst hk_eq1 hr0
      have hn_ge2 : 2 ≤ n := by omega
      let L : Matrix (Fin n) (Fin 1) R := Matrix.of fun a _ ↦ if a.1 = 0 then 1 else 0
      let Z : Matrix (Fin n) (Fin n) R := Matrix.of fun a b ↦
        if b.1 + 1 < n - 1 ∧ a.1 = b.1 + 1 then 1
        else if b.1 = n - 2 ∧ a.1 = n - 1 then MvPolynomial.X 0
        else 0
      have hZ_tr : Z.trace = 0 := by
        rw [Matrix.trace]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        dsimp only [Matrix.diag, Z, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso; exact absurd h1.2 (by omega)
        · exfalso; omega
        · rfl
      have hpow : ∀ {m : ℕ}, m < d → ∀ i : Fin n,
          ((Z ^ m) * L) i 0 =
            if m < n - 1 then (if i.1 = m then 1 else 0)
            else (if i.1 = n - 1 then MvPolynomial.X 0 else 0) := by
        intro m hm
        induction m with
        | zero =>
          intro i
          rw [ite_eq_left (by omega)]
          simp [L]
        | succ m ih =>
          intro i
          have hm_lt : m < d := Nat.lt_of_succ_lt hm
          rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
          have hmn1 : m < n - 1 := by omega
          have ih' : ∀ c : Fin n, ((Z ^ m) * L) c 0 = if c.1 = m then 1 else 0 := by
            intro c; rw [ih hm_lt, ite_eq_left hmn1]
          simp_rw [ih']
          rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp only [Z, Matrix.of_apply, ↓reduceIte, mul_one]
            by_cases hm1 : m + 1 < n - 1
            · rw [ite_eq_left hm1]
              by_cases hi : i.1 = m + 1
              · rw [ite_eq_left ⟨hm1, hi⟩, ite_eq_left hi]
              · have hc1 : ¬ (m + 1 < n - 1 ∧ i.1 = m + 1) := fun hc ↦ hi hc.2
                have hc2 : ¬ (m = n - 2 ∧ i.1 = n - 1) := fun hc ↦ by omega
                rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hi]
            · have hm_eq : m = n - 2 := by omega
              rw [ite_eq_right hm1]
              have hc1 : ¬ (m + 1 < n - 1 ∧ i.1 = m + 1) := fun hc ↦ hm1 hc.1
              rw [ite_eq_right hc1]
              by_cases hi : i.1 = n - 1
              · rw [ite_eq_left ⟨hm_eq, hi⟩, ite_eq_left hi]
              · have hc2 : ¬ (m = n - 2 ∧ i.1 = n - 1) := fun hc ↦ hi hc.2
                rw [ite_eq_right hc2, ite_eq_right hi]
          · intro c _ hc
            have hval : c.1 ≠ m := fun h ↦ hc (Fin.ext h)
            rw [ite_eq_right hval, mul_zero]
          · intro hc; exact (hc (Finset.mem_univ _)).elim
      have hcomp : (SymmetricAlgebra.lift (evalPairLinear Z L)) ∘ (kozlovInvariants K hk hn hr) =
          MvPolynomial.X := by
        funext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [Function.comp_apply, kozlovInvariants_apply,
          lift_evalPairLinear_vorontsovDet d hn _ Z hZ_tr L]
        have hdiag_mat : krylovColumnMatrix d hn (kozlovColumnChoice hk hr 0) Z L =
            Matrix.diagonal (fun q : Fin n ↦
              if q.1 < n - 1 then (1 : R) else MvPolynomial.X 0) := by
          ext p q
          have hq_lt : q.1 < 1 * d := by omega
          rw [krylovColumnMatrix_apply, dite_eq_left hq_lt]
          dsimp only
          have hq_div : q.1 / 1 = q.1 := Nat.div_one q.1
          have hfin0 : ∀ h : q.1 % 1 < 1, (⟨q.1 % 1, h⟩ : Fin 1) = 0 :=
            fun _ ↦ Subsingleton.elim _ _
          rw [hq_div, hfin0, hpow (by omega : q.1 < d)]
          by_cases hqn : q.1 < n - 1
          · rw [ite_eq_left hqn]
            by_cases hpq : p = q
            · subst hpq; simp [hqn]
            · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
              simp [Matrix.diagonal, hpq, hpq']
          · have hq_eq : q.1 = n - 1 := by omega
            rw [ite_eq_right hqn]
            by_cases hpq : p = q
            · subst hpq; simp [hq_eq]
            · have hpq' : p.1 ≠ n - 1 := fun h ↦ hpq (Fin.ext (h.trans hq_eq.symm))
              simp [Matrix.diagonal, hpq, hpq']
        rw [hdiag_mat, Matrix.det_diagonal,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
        have herase : ∏ x ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
            (if x.1 < n - 1 then (1 : R) else MvPolynomial.X 0) = 1 := by
          refine Finset.prod_eq_one fun x hx ↦ ?_
          have hne : x.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have hlt : x.1 < n - 1 := by have := x.2; omega
          rw [ite_eq_left hlt]
        rw [herase, mul_one]
        simp
      refine AlgebraicIndependent.of_comp (SymmetricAlgebra.lift (evalPairLinear Z L)) ?_
      rw [hcomp]
      exact MvPolynomial.algebraicIndependent_X (Fin 1) K
    · have hr2 : 2 ≤ r := by omega
      have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn; omega
      let kLast : Fin k := ⟨r, by omega⟩
      let B : Matrix (Fin r) (Fin k) R := Matrix.of fun t j ↦
        if j.1 < r then
          if t.1 = j.1 then MvPolynomial.X kLast else 0
        else
          MvPolynomial.X ⟨t.1, by omega⟩
      let L := shiftKrylovL R n k
      let Z := shiftKrylovZ hd hn B
      let sCoeff : Fin k → K := fun i ↦
        if hi : i.1 < r then ((Equiv.Perm.sign (cycleLastPerm hr2 ⟨i.1, hi⟩) : ℤ) : K) else 1
      let expMap : Fin k → (Fin k →₀ ℕ) := fun i ↦
        if i.1 < r then Finsupp.single i 1 + Finsupp.single kLast (r - 1)
        else Finsupp.single kLast r
      have hs_nz : ∀ i : Fin k, sCoeff i ≠ 0 := by
        intro i
        dsimp only [sCoeff]
        split_ifs with hi
        · rcases Int.units_eq_one_or (Equiv.Perm.sign (cycleLastPerm hr2 ⟨i.1, hi⟩)) with h1 | h1
          · rw [h1]; simp
          · rw [h1]; simp
        · exact one_ne_zero
      have hexp_inj : Function.Injective (Finsupp.linearCombination ℕ expMap) := by
        intro α β hαβ
        have hcoord_lt : ∀ i : Fin k, i.1 < r → α i = β i := by
          intro i hi
          have h := DFunLike.congr_fun hαβ i
          have hik : i ≠ kLast := fun hEq ↦ by
            have := congrArg Fin.val hEq; dsimp [kLast] at this; omega
          have eval_eq : ∀ γ : Fin k →₀ ℕ,
              (Finsupp.linearCombination ℕ expMap γ) i = γ i := by
            intro γ
            rw [Finsupp.linearCombination_apply, Finsupp.sum_apply,
              Finsupp.sum_fintype _ _ (by simp)]
            rw [Finset.sum_eq_single i]
            · simp [expMap, ite_eq_left hi, hik]
            · intro j _ hji
              simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, expMap]
              split_ifs with hj
              · simp [hji.symm, hik]
              · simp [hik]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          rwa [eval_eq α, eval_eq β] at h
        have hlast := DFunLike.congr_fun hαβ kLast
        have eval_last : ∀ γ : Fin k →₀ ℕ,
            (Finsupp.linearCombination ℕ expMap γ) kLast =
              (∑ j : Fin k, if j.1 < r then γ j * (r - 1) else 0) + γ kLast * r := by
          intro γ
          rw [Finsupp.linearCombination_apply, Finsupp.sum_apply,
            Finsupp.sum_fintype _ _ (by simp)]
          have hsplit : ∀ j : Fin k,
              (γ j • expMap j) kLast =
                (if j.1 < r then γ j * (r - 1) else 0) +
                  (if j = kLast then γ kLast * r else 0) := by
            intro j
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, expMap]
            by_cases hj : j.1 < r <;> by_cases hjk : j = kLast
            · exfalso; subst hjk; dsimp [kLast] at hj; omega
            · simp [hj, hjk]
            · subst hjk; simp [hj]
            · exfalso; have := j.2; apply hjk; ext; dsimp [kLast]; omega
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single kLast]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [eval_last α, eval_last β] at hlast
        have hsum_eq : (∑ j : Fin k, if j.1 < r then α j * (r - 1) else 0) =
            (∑ j : Fin k, if j.1 < r then β j * (r - 1) else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · rw [hcoord_lt j hj]
          · rfl
        rw [hsum_eq, add_left_cancel_iff] at hlast
        have hlast_eq : α kLast = β kLast := Nat.eq_of_mul_eq_mul_right hr_pos hlast
        ext j
        by_cases hj : j.1 < r
        · exact hcoord_lt j hj
        · have hjk : j = kLast := by ext; dsimp [kLast]; omega
          subst hjk; exact hlast_eq
      have hcomp : (SymmetricAlgebra.lift (evalPairLinear Z L)) ∘ (kozlovInvariants K hk hn hr) =
          fun i : Fin k ↦ MvPolynomial.monomial (expMap i) (sCoeff i) := by
        funext i
        obtain ⟨hZ_tr, hdet⟩ := shiftKrylov_det_eq_minor hk hd hn (kozlovColumnChoice hk hr i) B
        rw [Function.comp_apply, kozlovInvariants_apply,
          lift_evalPairLinear_vorontsovDet d hn _ Z hZ_tr L, hdet]
        by_cases hi : i.1 < r
        · let τ : Equiv.Perm (Fin r) := cycleLastPerm hr2 ⟨i.1, hi⟩
          let Dmat := B.submatrix id (kozlovColumnChoice hk hr i)
          have hentry_lt : ∀ (s t : Fin r), t.1 < r - 1 →
              Dmat s t = if s = τ t then MvPolynomial.X kLast else 0 := by
            intro s t ht
            dsimp only [Dmat, Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]
            have hcol := kozlovColumnChoice_val_of_ne_one hk hr hr1 i t
            by_cases hti : t.1 < i.1
            · rw [ite_eq_left hti] at hcol
              have hcol_lt : (kozlovColumnChoice hk hr i t).1 < r := by omega
              have hτ : τ t = t := by simp [τ, cycleLastPerm, hti]
              rw [ite_eq_left hcol_lt, hcol, hτ]
              simp [Fin.ext_iff]
            · rw [ite_eq_right hti] at hcol
              have hcol_lt : (kozlovColumnChoice hk hr i t).1 < r := by omega
              have hτ : (τ t).1 = t.1 + 1 := by simp [τ, cycleLastPerm, hti, ht]
              rw [ite_eq_left hcol_lt, hcol]
              by_cases hsτ : s = τ t
              · subst hsτ; rw [ite_eq_left hτ, ite_eq_left rfl]
              · have hsne : s.1 ≠ t.1 + 1 := fun h ↦ hsτ (Fin.ext (h.trans hτ.symm))
                rw [ite_eq_right hsne, ite_eq_right hsτ]
          let tLast : Fin r := ⟨r - 1, by omega⟩
          have hentry_last : ∀ s : Fin r,
              Dmat s tLast = MvPolynomial.X ⟨s.1, by omega⟩ := by
            intro s
            dsimp only [Dmat, Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]
            have hcol := kozlovColumnChoice_val_of_ne_one hk hr hr1 i tLast
            have hnot : ¬ (tLast.1 < i.1) := by dsimp [tLast]; omega
            rw [ite_eq_right hnot] at hcol
            have hnot_lt : ¬ ((kozlovColumnChoice hk hr i tLast).1 < r) := by
              rw [hcol]; dsimp [tLast]; omega
            rw [ite_eq_right hnot_lt]
          change Dmat.det = _
          rw [Matrix.det_apply, Finset.sum_eq_single τ]
          · rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ Dmat (τ t) t)
              (Finset.mem_univ tLast)]
            have hτ_last : τ tLast = ⟨i.1, hi⟩ := by
              ext
              dsimp only [τ, cycleLastPerm, tLast, Equiv.coe_fn_mk]
              have hnot1 : ¬ (r - 1 < i.1) := by omega
              have hnot2 : ¬ (r - 1 < r - 1) := lt_irrefl _
              rw [ite_eq_right hnot1, dite_eq_right hnot2]
            have hhead : Dmat (τ tLast) tLast = MvPolynomial.X i := by
              rw [hτ_last, hentry_last]
            have htail : ∏ x ∈ Finset.univ.erase tLast, Dmat (τ x) x =
                (MvPolynomial.X kLast) ^ (r - 1) := by
              have hcongr : ∀ x ∈ Finset.univ.erase tLast,
                  Dmat (τ x) x = MvPolynomial.X kLast := by
                intro x hx
                have hxne : x.1 ≠ r - 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
                have hxlt : x.1 < r - 1 := by have := x.2; omega
                rw [hentry_lt (τ x) x hxlt, ite_eq_left rfl]
              rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
                Finset.card_erase_of_mem (Finset.mem_univ tLast), Finset.card_univ,
                Fintype.card_fin]
            rw [hhead, htail]
            dsimp only [expMap, sCoeff]
            rw [ite_eq_left hi, dite_eq_left hi, MvPolynomial.X, MvPolynomial.X,
              MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, one_mul,
              Finsupp.smul_single, smul_eq_mul, mul_one, Units.smul_def, zsmul_eq_mul,
              ← map_intCast (MvPolynomial.C (R := K) (σ := Fin k)),
              MvPolynomial.C_mul_monomial, mul_one]
          · intro σ _ hστ
            have hex_lt : ∃ t : Fin r, t.1 < r - 1 ∧ σ t ≠ τ t := by
              by_contra! hall
              apply hστ
              refine Equiv.ext fun t ↦ ?_
              by_cases ht : t.1 < r - 1
              · exact hall t ht
              · have ht_eq : t = tLast := Fin.ext (by dsimp [tLast]; omega)
                subst ht_eq
                obtain ⟨u, hu⟩ := τ.surjective (σ tLast)
                by_cases hul : u.1 < r - 1
                · have hsu := hall u hul
                  have : σ u = σ tLast := hsu.trans hu
                  have := σ.injective this
                  subst this; dsimp [tLast] at hul; omega
                · have hu_eq : u = tLast := Fin.ext (by dsimp [tLast]; omega)
                  subst hu_eq; exact hu.symm
            obtain ⟨t₀, ht₀, hne⟩ := hex_lt
            have hzero : ∏ t : Fin r, Dmat (σ t) t = 0 := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
                hentry_lt (σ t₀) t₀ ht₀, ite_eq_right hne, zero_mul]
            rw [hzero, smul_zero]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have hi_eq : i = kLast := by ext; dsimp [kLast]; omega
          have hdiag : B.submatrix id (kozlovColumnChoice hk hr i) =
              Matrix.diagonal (fun _ : Fin r ↦ MvPolynomial.X kLast) := by
            ext s t
            dsimp only [Matrix.submatrix_apply, id_eq, B, Matrix.of_apply]
            have hcol := kozlovColumnChoice_val_of_ne_one hk hr hr1 i t
            have hti : t.1 < i.1 := by subst hi_eq; dsimp [kLast]; exact t.2
            rw [ite_eq_left hti] at hcol
            have hcol_lt : (kozlovColumnChoice hk hr i t).1 < r := by omega
            rw [ite_eq_left hcol_lt, hcol]
            simp [Matrix.diagonal, Fin.ext_iff]
          rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          dsimp only [expMap, sCoeff]
          rw [ite_eq_right hi, dite_eq_right hi, MvPolynomial.X, MvPolynomial.monomial_pow,
            one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      refine AlgebraicIndependent.of_comp (SymmetricAlgebra.lift (evalPairLinear Z L)) ?_
      rw [hcomp]
      exact algebraicIndependent_signed_monomial sCoeff hs_nz expMap hexp_inj

end Papers.arxiv_2409_04454
