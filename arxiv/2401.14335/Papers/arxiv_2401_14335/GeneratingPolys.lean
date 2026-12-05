module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Bračič, Bojan Kuzma, "On the diameter
   of a super-order-commuting graph", arXiv:2401.14335, https://arxiv.org/abs/2401.14335v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114385. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Generating Polynomials and Completeness Criterion

This module formalizes Erdős–Lewin `d`-completeness and Subsection 2.1 (*Generating polynomials*)
of Janko Bračič and Bojan Kuzma, *"On the diameter of a super-order-commuting graph"*
(`arXiv:2401.14335v1`), proved under standard Lean axioms.

## Main declarations

* `IsDCompleteSeq`: Erdős–Lewin `d`-complete sequences of natural numbers, together with threshold
  and value-set characterizations and the bridge to `Nat.IsCompleteSeq`.
* `partialSum`, `genPoly`, `genCoeff`: partial sums $S_n = \sum_{i < n} q_i$, generating
  polynomials $f_n(X) = \prod_{i < n} (1 + X^{q_i}) \in \mathbb{N}[X]$ of degree $S_n$, and their
  coefficients $\gamma_m(n)$, together with subset-sum counting and the recurrence (2.1).
* `maxGenCoeff`: the stabilized coefficient $\Gamma_m = \max_n \gamma_m(n)$ for strictly
  increasing sequences and its positivity characterization via nonempty distinct subset sums.
* `genCoeff_pos_of_ge`, `exists_finset_sum_eq_of_genCoeff_pos`,
  `mem_subsetSums_of_ge_of_genCoeff_pos`, `isCompleteSeq_of_genCoeff_pos`: generating-polynomial
  completeness criterion.
* `two_mul_add_le_partialSum`, `partialSum_sub_ge_two_mul`: partial-sum lower bound under
  sub-doubling growth, together with `add_le_partialSum_of_le_two_mul_from`.

## Source correspondence

`main.tex` (Section 1, lines 132–145; Subsection 2.1, lines
155–242):
* Lines 132–145 ($d$-complete sequences): `IsDCompleteSeq`, `isDCompleteSeq_iff`,
  `isDCompleteSeq_iff_finset_subset_range`, `IsDCompleteSeq.isCompleteSeq`,
  `IsDCompleteSeq.of_isCompleteSeq_of_prime`.
* `\label{eq01}` (lines 156–194): `partialSum`, `genPoly`, `genCoeff`,
  `genCoeff_succ_piecewise`, `maxGenCoeff`, `maxGenCoeff_pos_iff_exists_finset`.
* `\label{theo02}` (Theorem 2.1, lines 195–219): `genCoeff_pos_of_ge`, `one_le_maxGenCoeff_of_ge`,
  `exists_finset_sum_eq_of_genCoeff_pos`, `mem_subsetSums_of_ge_of_genCoeff_pos`,
  `isCompleteSeq_of_genCoeff_pos`.
* `\label{lem03}` (Lemma 2.2, lines 224–242): `add_le_partialSum_add_zero`,
  `add_le_partialSum_of_le_two_mul_from`, `two_mul_add_le_partialSum`, `partialSum_sub_ge_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14335

open Finset Polynomial PaperLib

/-! ### 1. Erdős–Lewin `d`-Completeness -/

/-- A sequence `a : ℕ → ℕ` is *d-complete* in the sense of Erdős and Lewin if every sufficiently
large natural number is a sum of terms of `a` over a finite index set whose values are pairwise
non-dividing (and hence pairwise distinct). -/
def IsDCompleteSeq (a : ℕ → ℕ) : Prop :=
  ∀ᶠ m in Filter.atTop, ∃ F : Finset ℕ,
    (F : Set ℕ).Pairwise (fun i j ↦ ¬ a i ∣ a j) ∧ ∑ i ∈ F, a i = m

/-- Definitional equality for `IsDCompleteSeq`. -/
theorem isDCompleteSeq_def (a : ℕ → ℕ) :
    IsDCompleteSeq a = (∀ᶠ m in Filter.atTop, ∃ F : Finset ℕ,
      (F : Set ℕ).Pairwise (fun i j ↦ ¬ a i ∣ a j) ∧ ∑ i ∈ F, a i = m) :=
  rfl

/-- Explicit threshold characterization of `IsDCompleteSeq`. -/
@[simp, grind =]
theorem isDCompleteSeq_iff {a : ℕ → ℕ} :
    IsDCompleteSeq a ↔ ∃ N, ∀ m ≥ N, ∃ F : Finset ℕ,
      (F : Set ℕ).Pairwise (fun i j ↦ ¬ a i ∣ a j) ∧ ∑ i ∈ F, a i = m :=
  Filter.eventually_atTop

private lemma exists_index_finset_of_subset_range {a : ℕ → ℕ} {S : Finset ℕ}
    (hrange : (S : Set ℕ) ⊆ Set.range a) :
    ∃ F : Finset ℕ, F.image a = S ∧ Set.InjOn a (F : Set ℕ) ∧ ∑ i ∈ F, a i = ∑ x ∈ S, x := by
  classical
  let idx : ℕ → ℕ := fun x ↦ if hx : x ∈ Set.range a then hx.choose else 0
  have hidx : ∀ x ∈ S, a (idx x) = x := fun x hx ↦ by
    have hx' : x ∈ Set.range a := hrange hx
    dsimp only [idx]; split_ifs; exact hx'.choose_spec
  have hinj_idx : Set.InjOn idx (S : Set ℕ) := fun x hx y hy hxy ↦ by
    rw [← hidx x hx, ← hidx y hy, hxy]
  refine ⟨S.image idx, ?_, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hidx x hx]
      exact hx
    · intro hy
      exact ⟨idx y, ⟨y, hy, rfl⟩, hidx y hy⟩
  · intro i hi j hj hij
    rw [Finset.coe_image] at hi hj
    rcases hi with ⟨x, hx, rfl⟩; rcases hj with ⟨y, hy, rfl⟩
    rw [hidx x hx, hidx y hy] at hij; subst hij; rfl
  · rw [Finset.sum_image hinj_idx]
    exact Finset.sum_congr rfl fun x hx ↦ hidx x hx

/-- Characterization of `IsDCompleteSeq` via nonempty finite subsets of `Set.range a` whose
elements are pairwise non-dividing. -/
theorem isDCompleteSeq_iff_finset_subset_range {a : ℕ → ℕ} :
    IsDCompleteSeq a ↔ ∃ N, ∀ m ≥ N, ∃ S : Finset ℕ,
      S.Nonempty ∧ (S : Set ℕ) ⊆ Set.range a ∧
        (S : Set ℕ).Pairwise (fun x y ↦ ¬ x ∣ y) ∧ ∑ x ∈ S, x = m := by
  classical
  rw [isDCompleteSeq_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨max N 1, fun m hm ↦ ?_⟩
    obtain ⟨F, hpair, hsum⟩ := hN m ((le_max_left N 1).trans hm)
    have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hsum; omega
    have hinj : Set.InjOn a (F : Set ℕ) := fun i hi j hj hij ↦
      by_contra fun hne ↦ hpair hi hj hne (hij ▸ dvd_rfl)
    refine ⟨F.image a, hFne.image a, ?_, ?_, (Finset.sum_image hinj).trans hsum⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Set.mem_range_self i
    · intro x hx y hy hxy
      rw [Finset.coe_image] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
      exact hpair hi hj fun hij ↦ hxy (congrArg a hij)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨S, _, hrange, hpair, hsum⟩ := hN m hm
    obtain ⟨F, hFS, hinj, hFsum⟩ := exists_index_finset_of_subset_range hrange
    refine ⟨F, fun i hi j hj hij ↦ ?_, hFsum.trans hsum⟩
    have hai : a i ∈ (S : Set ℕ) := hFS ▸ Finset.mem_image_of_mem a hi
    have haj : a j ∈ (S : Set ℕ) := hFS ▸ Finset.mem_image_of_mem a hj
    exact hpair hai haj fun heq ↦ hij (hinj hi hj heq)

/-- Every `d`-complete sequence is complete. -/
theorem IsDCompleteSeq.isCompleteSeq {a : ℕ → ℕ} (h : IsDCompleteSeq a) :
    Nat.IsCompleteSeq a := by
  rw [Nat.isCompleteSeq_def]
  exact h.mono fun _ ⟨F, _, hsum⟩ ↦ ⟨F, hsum⟩

/-- A complete sequence whose distinct indices yield pairwise non-dividing terms is
`d`-complete. -/
theorem IsDCompleteSeq.of_isCompleteSeq_of_pairwise_not_dvd {a : ℕ → ℕ}
    (hc : Nat.IsCompleteSeq a) (hdvd : Pairwise fun i j ↦ ¬ a i ∣ a j) :
    IsDCompleteSeq a := by
  rw [Nat.isCompleteSeq_def] at hc
  exact hc.mono fun _ ⟨F, hsum⟩ ↦ ⟨F, fun _ _ _ _ hij ↦ hdvd hij, hsum⟩

/-- An injective complete sequence of prime numbers is `d`-complete. -/
theorem IsDCompleteSeq.of_isCompleteSeq_of_prime {a : ℕ → ℕ}
    (hc : Nat.IsCompleteSeq a) (hinj : Function.Injective a) (hp : ∀ i, (a i).Prime) :
    IsDCompleteSeq a := by
  refine IsDCompleteSeq.of_isCompleteSeq_of_pairwise_not_dvd hc (fun i j hij hdvd ↦ hij ?_)
  rcases (hp j).eq_one_or_self_of_dvd (a i) hdvd with h1 | heq
  · exact absurd h1 (hp i).ne_one
  · exact hinj heq

/-! ### 2. Partial Sums and Generating Polynomials -/

/-- The `n`-th partial sum `∑_{i < n} q_i` of a sequence `q : ℕ → ℕ`. -/
def partialSum (q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, q i

/-- Definitional equality for `partialSum`. -/
theorem partialSum_def (q : ℕ → ℕ) (n : ℕ) :
    partialSum q n = ∑ i ∈ range n, q i :=
  rfl

/-- The `0`-th partial sum is `0`. -/
@[simp]
theorem partialSum_zero (q : ℕ → ℕ) : partialSum q 0 = 0 := by
  simp [partialSum_def]

/-- Recurrence for the `(n + 1)`-th partial sum. -/
theorem partialSum_succ (q : ℕ → ℕ) (n : ℕ) :
    partialSum q (n + 1) = partialSum q n + q n :=
  Finset.sum_range_succ q n

/-- Partial sums of a natural-number sequence are monotone in the prefix length. -/
theorem partialSum_mono (q : ℕ → ℕ) : Monotone (partialSum q) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- Each term `q i` with `i < n` is bounded above by `partialSum q n`. -/
theorem le_partialSum_of_lt {q : ℕ → ℕ} {i n : ℕ} (hi : i < n) :
    q i ≤ partialSum q n :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)

/-- If every term is positive, `n ≤ partialSum q n`. -/
theorem le_partialSum_of_one_le {q : ℕ → ℕ} {n : ℕ} (hq : ∀ i < n, 1 ≤ q i) :
    n ≤ partialSum q n := by
  calc
    n = ∑ _i ∈ range n, 1 := by simp
    _ ≤ ∑ i ∈ range n, q i := Finset.sum_le_sum fun i hi ↦ hq i (Finset.mem_range.mp hi)

/-- The generating polynomial `∏_{i < n} (1 + X^{q_i})` in `ℕ[X]`. -/
noncomputable def genPoly (q : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∏ i ∈ range n, (1 + X ^ q i)

/-- Definitional equality for `genPoly`. -/
theorem genPoly_def (q : ℕ → ℕ) (n : ℕ) :
    genPoly q n = ∏ i ∈ range n, (1 + X ^ q i) :=
  rfl

/-- The `0`-th generating polynomial is `1`. -/
@[simp]
theorem genPoly_zero (q : ℕ → ℕ) : genPoly q 0 = 1 := by
  simp [genPoly_def]

/-- Multiplicative step for `genPoly`. -/
theorem genPoly_succ (q : ℕ → ℕ) (n : ℕ) :
    genPoly q (n + 1) = genPoly q n * (1 + X ^ q n) :=
  Finset.prod_range_succ (fun i ↦ (1 + X ^ q i : ℕ[X])) n

private lemma coeff_one_add_X_pow_self {d : ℕ} (hd : 1 ≤ d) :
    (1 + X ^ d : ℕ[X]).coeff d = 1 := by
  have hne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hne]

private lemma natDegree_one_add_X_pow {d : ℕ} (hd : 1 ≤ d) :
    (1 + X ^ d : ℕ[X]).natDegree = d := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_add_le 1 (X ^ d)).trans (by simp)) ?_
  rw [coeff_one_add_X_pow_self hd]
  exact one_ne_zero

private lemma monic_one_add_X_pow {d : ℕ} (hd : 1 ≤ d) : (1 + X ^ d : ℕ[X]).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_one_add_X_pow hd]
  exact coeff_one_add_X_pow_self hd

/-- The degree of `genPoly q n` is bounded above by `partialSum q n`. -/
theorem natDegree_genPoly_le (q : ℕ → ℕ) (n : ℕ) :
    (genPoly q n).natDegree ≤ partialSum q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genPoly_succ, partialSum_succ]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add ih ((Polynomial.natDegree_add_le 1 (X ^ q n)).trans (by simp)))

/-- When the first `n` exponents are positive, `genPoly q n` is monic. -/
theorem monic_genPoly {q : ℕ → ℕ} {n : ℕ} (hq : ∀ i < n, 1 ≤ q i) :
    (genPoly q n).Monic := by
  induction n with
  | zero => rw [genPoly_zero]; exact Polynomial.monic_one
  | succ n ih =>
    rw [genPoly_succ]
    exact (ih fun i hi ↦ hq i (Nat.lt_succ_of_lt hi)).mul
      (monic_one_add_X_pow (hq n (Nat.lt_succ_self n)))

/-- When the first `n` exponents are positive, `genPoly q n` has degree `partialSum q n`. -/
theorem natDegree_genPoly {q : ℕ → ℕ} {n : ℕ} (hq : ∀ i < n, 1 ≤ q i) :
    (genPoly q n).natDegree = partialSum q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hqn : 1 ≤ q n := hq n (Nat.lt_succ_self n)
    have hprev : ∀ i < n, 1 ≤ q i := fun i hi ↦ hq i (Nat.lt_succ_of_lt hi)
    rw [genPoly_succ, partialSum_succ,
      (monic_genPoly hprev).natDegree_mul (monic_one_add_X_pow hqn),
      ih hprev, natDegree_one_add_X_pow hqn]

/-! ### 3. Generating Coefficients and Recurrence -/

/-- The coefficient `γ_m(n)` of `X^m` in `genPoly q n`. -/
noncomputable def genCoeff (q : ℕ → ℕ) (n m : ℕ) : ℕ :=
  (genPoly q n).coeff m

/-- Definitional equality for `genCoeff`. -/
theorem genCoeff_def (q : ℕ → ℕ) (n m : ℕ) :
    genCoeff q n m = (genPoly q n).coeff m :=
  rfl

/-- Coefficients of `genPoly q 0 = 1`. -/
@[simp]
theorem genCoeff_zero (q : ℕ → ℕ) (m : ℕ) :
    genCoeff q 0 m = if m = 0 then 1 else 0 := by
  simp [genCoeff_def, Polynomial.coeff_one]

/-- Vanishing of `genCoeff q n m` above `partialSum q n`. -/
theorem genCoeff_eq_zero_of_gt {q : ℕ → ℕ} {n m : ℕ} (hm : partialSum q n < m) :
    genCoeff q n m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_genPoly_le q n).trans_lt hm)

/-- Expansion `f_n(X) = ∑_{m = 0}^{S_n} γ_m(n) X^m`. -/
theorem genPoly_eq_sum_genCoeff (q : ℕ → ℕ) (n : ℕ) :
    genPoly q n = ∑ m ∈ Icc 0 (partialSum q n), C (genCoeff q n m) * X ^ m := by
  have hrange : Icc 0 (partialSum q n) = range (partialSum q n + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hrange]
  simp_rw [Polynomial.C_mul_X_pow_eq_monomial, genCoeff_def]
  exact Polynomial.as_sum_range' (genPoly q n) (partialSum q n + 1)
    (Nat.lt_succ_of_le (natDegree_genPoly_le q n))

/-- Combinatorial formula: `genCoeff q n m` counts subsets `F ⊆ range n` whose `q`-sum is `m`. -/
theorem genCoeff_eq_card_powerset_filter (q : ℕ → ℕ) (n m : ℕ) :
    genCoeff q n m = #{F ∈ (range n).powerset | ∑ i ∈ F, q i = m} := by
  rw [genCoeff_def, genPoly_def, Finset.prod_one_add]
  have hprod : ∀ F : Finset ℕ, ∏ i ∈ F, (X ^ q i : ℕ[X]) = X ^ (∑ i ∈ F, q i) := fun F ↦
    Finset.prod_pow_eq_pow_sum F q (X : ℕ[X])
  simp_rw [hprod]
  rw [← Polynomial.lcoeff_apply (R := ℕ) m, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1; ext F; simp [eq_comm]

/-- Positivity of `genCoeff q n m` is equivalent to `m` being a subset sum of the first `n`
elements of `q`. -/
theorem one_le_genCoeff_iff {q : ℕ → ℕ} {n m : ℕ} :
    1 ≤ genCoeff q n m ↔ ∃ F ⊆ range n, ∑ i ∈ F, q i = m := by
  rw [genCoeff_eq_card_powerset_filter, Nat.one_le_iff_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff]
  simp

/-- Positivity of `genCoeff q n m` is equivalent to membership in `Nat.prefixSubsetSums q n`. -/
theorem one_le_genCoeff_iff_mem_prefixSubsetSums {q : ℕ → ℕ} {n m : ℕ} :
    1 ≤ genCoeff q n m ↔ m ∈ Nat.prefixSubsetSums q n := by
  rw [one_le_genCoeff_iff, Nat.mem_prefixSubsetSums_iff]

/-- Unconditional recurrence for `genCoeff q (n + 1) m`. -/
theorem genCoeff_succ (q : ℕ → ℕ) (n m : ℕ) :
    genCoeff q (n + 1) m =
      genCoeff q n m + if q n ≤ m then genCoeff q n (m - q n) else 0 := by
  simp only [genCoeff_def, genPoly_succ, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_pow']

/-- First branch of the coefficient recurrence: for `m < q n`, `γ_m(n + 1) = γ_m(n)`. -/
theorem genCoeff_succ_of_lt {q : ℕ → ℕ} {n m : ℕ} (hm : m < q n) :
    genCoeff q (n + 1) m = genCoeff q n m := by
  rw [genCoeff_succ, ite_eq_right_iff.mpr (fun hle ↦ absurd hm (not_lt_of_ge hle)), add_zero]

/-- Second branch of the coefficient recurrence: for `q n ≤ m`,
`γ_m(n + 1) = γ_m(n) + γ_{m - q n}(n)`. -/
theorem genCoeff_succ_of_ge {q : ℕ → ℕ} {n m : ℕ} (hm : q n ≤ m) :
    genCoeff q (n + 1) m = genCoeff q n m + genCoeff q n (m - q n) := by
  rw [genCoeff_succ, ite_eq_left_iff.mpr (fun hnot ↦ absurd hm hnot)]

/-- Third branch of the coefficient recurrence: for `partialSum q n < m` and `q n ≤ m`,
`γ_m(n + 1) = γ_{m - q n}(n)`. -/
theorem genCoeff_succ_of_gt_partialSum {q : ℕ → ℕ} {n m : ℕ}
    (hm₁ : partialSum q n < m) (hm₂ : q n ≤ m) :
    genCoeff q (n + 1) m = genCoeff q n (m - q n) := by
  rw [genCoeff_succ_of_ge hm₂, genCoeff_eq_zero_of_gt hm₁, zero_add]

/-- Three-branch piecewise recurrence for `genCoeff q (n + 1) m`. -/
theorem genCoeff_succ_piecewise (q : ℕ → ℕ) (n m : ℕ) :
    genCoeff q (n + 1) m =
      if m < q n then genCoeff q n m
      else if m ≤ partialSum q n then genCoeff q n m + genCoeff q n (m - q n)
      else genCoeff q n (m - q n) := by
  split_ifs with h₁ h₂
  · exact genCoeff_succ_of_lt h₁
  · exact genCoeff_succ_of_ge (not_lt.mp h₁)
  · exact genCoeff_succ_of_gt_partialSum (not_le.mp h₂) (not_lt.mp h₁)

/-! ### 4. Monotonicity, Stabilization, and `maxGenCoeff` -/

/-- Stepwise monotonicity `γ_m(n) ≤ γ_m(n + 1)`. -/
theorem genCoeff_le_succ (q : ℕ → ℕ) (n m : ℕ) :
    genCoeff q n m ≤ genCoeff q (n + 1) m := by
  rw [genCoeff_succ]; exact Nat.le_add_right _ _

/-- For fixed `m`, `n ↦ genCoeff q n m` is monotone. -/
theorem genCoeff_mono_left (q : ℕ → ℕ) (m : ℕ) :
    Monotone (fun n ↦ genCoeff q n m) :=
  monotone_nat_of_le_succ fun n ↦ genCoeff_le_succ q n m

/-- Monotonicity `γ_m(n) ≤ γ_m(k)` for `n ≤ k`. -/
theorem genCoeff_le_of_le {q : ℕ → ℕ} {n k m : ℕ} (hnk : n ≤ k) :
    genCoeff q n m ≤ genCoeff q k m :=
  genCoeff_mono_left q m hnk

/-- Stabilization of `genCoeff`: if `q` is strictly increasing and `m < q n`, then
`genCoeff q k m = genCoeff q n m` for all `k ≥ n`. -/
theorem genCoeff_eq_of_lt {q : ℕ → ℕ} (hmono : StrictMono q) {n k m : ℕ}
    (hm : m < q n) (hnk : n ≤ k) :
    genCoeff q k m = genCoeff q n m := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih => rw [genCoeff_succ_of_lt (hm.trans_le (hmono.monotone hnk)), ih]

/-- For strictly increasing `q` and `m < q n`, `genCoeff q n m` is the greatest value of
`k ↦ genCoeff q k m`. -/
theorem isGreatest_range_genCoeff_of_lt {q : ℕ → ℕ} (hmono : StrictMono q) {n m : ℕ}
    (hm : m < q n) :
    IsGreatest (Set.range fun k ↦ genCoeff q k m) (genCoeff q n m) := by
  refine ⟨⟨n, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_total k n with hkn | hnk
  · exact genCoeff_le_of_le hkn
  · exact (genCoeff_eq_of_lt hmono hm hnk).le

/-- For strictly increasing `q`, the set `{genCoeff q n m | n : ℕ}` is bounded above. -/
theorem bddAbove_range_genCoeff {q : ℕ → ℕ} (hmono : StrictMono q) (m : ℕ) :
    BddAbove (Set.range fun n ↦ genCoeff q n m) :=
  (isGreatest_range_genCoeff_of_lt hmono
    ((Nat.lt_succ_self m).trans_le (hmono.id_le (m + 1)))).bddAbove

/-- The stabilized coefficient `Γ_m = sup_n γ_m(n)`. -/
noncomputable def maxGenCoeff (q : ℕ → ℕ) (m : ℕ) : ℕ :=
  sSup (Set.range fun n ↦ genCoeff q n m)

/-- Definitional equality for `maxGenCoeff`. -/
theorem maxGenCoeff_def (q : ℕ → ℕ) (m : ℕ) :
    maxGenCoeff q m = sSup (Set.range fun n ↦ genCoeff q n m) :=
  rfl

/-- Whenever `m < q n` and `q` is strictly increasing, `maxGenCoeff q m = genCoeff q n m`. -/
theorem maxGenCoeff_eq_of_lt {q : ℕ → ℕ} (hmono : StrictMono q) {n m : ℕ} (hm : m < q n) :
    maxGenCoeff q m = genCoeff q n m :=
  (isGreatest_range_genCoeff_of_lt hmono hm).csSup_eq

/-- Explicit stabilized formula `maxGenCoeff q m = genCoeff q (m + 1) m` for strictly increasing
`q`. -/
theorem maxGenCoeff_eq_genCoeff_succ {q : ℕ → ℕ} (hmono : StrictMono q) (m : ℕ) :
    maxGenCoeff q m = genCoeff q (m + 1) m :=
  maxGenCoeff_eq_of_lt hmono ((Nat.lt_succ_self m).trans_le (hmono.id_le (m + 1)))

/-- `maxGenCoeff q m` is the maximum of `{genCoeff q n m | n : ℕ}`. -/
theorem isGreatest_range_genCoeff {q : ℕ → ℕ} (hmono : StrictMono q) (m : ℕ) :
    IsGreatest (Set.range fun n ↦ genCoeff q n m) (maxGenCoeff q m) := by
  rw [maxGenCoeff_eq_genCoeff_succ hmono m]
  exact isGreatest_range_genCoeff_of_lt hmono
    ((Nat.lt_succ_self m).trans_le (hmono.id_le (m + 1)))

/-- Every finite-prefix coefficient is bounded above by `maxGenCoeff q m`. -/
theorem genCoeff_le_maxGenCoeff {q : ℕ → ℕ} (hmono : StrictMono q) (n m : ℕ) :
    genCoeff q n m ≤ maxGenCoeff q m :=
  (isGreatest_range_genCoeff hmono m).2 ⟨n, rfl⟩

/-- Positivity of `maxGenCoeff q m` is equivalent to `0 < genCoeff q n m` for some `n`. -/
theorem maxGenCoeff_pos_iff {q : ℕ → ℕ} (hmono : StrictMono q) {m : ℕ} :
    0 < maxGenCoeff q m ↔ ∃ n, 0 < genCoeff q n m := by
  refine ⟨fun hpos ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_le (genCoeff_le_maxGenCoeff hmono n m)⟩
  rcases (isGreatest_range_genCoeff hmono m).1 with ⟨n, hn⟩
  dsimp only at hn; rw [← hn] at hpos; exact ⟨n, hpos⟩

/-- Positivity of `maxGenCoeff q m` is equivalent to `m ∈ Nat.subsetSums q`. -/
theorem maxGenCoeff_pos_iff_mem_subsetSums {q : ℕ → ℕ} (hmono : StrictMono q) {m : ℕ} :
    0 < maxGenCoeff q m ↔ m ∈ Nat.subsetSums q := by
  rw [maxGenCoeff_pos_iff hmono, Nat.mem_subsetSums_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨F, _, hsum⟩ := one_le_genCoeff_iff.mp hn
    exact ⟨F, hsum⟩
  · rintro ⟨F, hsum⟩
    classical
    let n := if hF : F.Nonempty then F.max' hF + 1 else 0
    have hsub : F ⊆ range n := fun i hi ↦ by
      have hF : F.Nonempty := ⟨i, hi⟩
      have hn_eq : n = F.max' hF + 1 := dite_eq_left_of_eq_true (eq_true hF)
      rw [hn_eq, Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' F i hi)
    exact ⟨n, one_le_genCoeff_iff.mpr ⟨F, hsub, hsum⟩⟩

/-- For `m ≥ 1` and strictly increasing `q`, `0 < maxGenCoeff q m` if and only if `m` is the sum
of a nonempty finite set of distinct members of `Set.range q`. -/
theorem maxGenCoeff_pos_iff_exists_finset {q : ℕ → ℕ} (hmono : StrictMono q) {m : ℕ}
    (hm : 1 ≤ m) :
    0 < maxGenCoeff q m ↔
      ∃ S : Finset ℕ, S.Nonempty ∧ (S : Set ℕ) ⊆ Set.range q ∧ ∑ x ∈ S, x = m := by
  classical
  rw [maxGenCoeff_pos_iff_mem_subsetSums hmono, Nat.mem_subsetSums_iff]
  constructor
  · rintro ⟨F, hsum⟩
    have hF : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hsum; omega
    refine ⟨F.image q, hF.image q, ?_, (Finset.sum_image hmono.injective.injOn).trans hsum⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Set.mem_range_self i
  · rintro ⟨S, _, hrange, hsum⟩
    obtain ⟨F, _, _, hFsum⟩ := exists_index_finset_of_subset_range hrange
    exact ⟨F, hFsum.trans hsum⟩

/-! ### 5. Sufficient Criterion for Completeness via Generating Polynomials -/

/-- Inductive interval propagation of `1 ≤ genCoeff q n m`: if `2 * k₀ + q n ≤ partialSum q n`
for all `n ≥ n₀` and `1 ≤ genCoeff q n₀ m` on `[k₀, partialSum q n₀ - k₀]`, then
`1 ≤ genCoeff q n m` on `[k₀, partialSum q n - k₀]` for every `n ≥ n₀`. -/
theorem genCoeff_pos_of_ge {q : ℕ → ℕ} {k₀ n₀ : ℕ}
    (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m)
    {n m : ℕ} (hn : n₀ ≤ n) (hm₁ : k₀ ≤ m) (hm₂ : m ≤ partialSum q n - k₀) :
    1 ≤ genCoeff q n m := by
  induction n, hn using Nat.le_induction generalizing m with
  | base => exact hbase m hm₁ hm₂
  | succ n hn ih =>
    have hSn : 2 * k₀ + q n ≤ partialSum q n := hstep n hn
    by_cases hle : m ≤ partialSum q n - k₀
    · exact (ih hm₁ hle).trans (genCoeff_le_succ q n m)
    · rw [partialSum_succ] at hm₂
      have hqm : q n ≤ m := by omega
      have hpos : 1 ≤ genCoeff q n (m - q n) := ih (by omega) (by omega)
      rw [genCoeff_succ_of_ge hqm]; omega

/-- Under the hypotheses of the generating-polynomial completeness criterion, every `m ≥ k₀`
satisfies `1 ≤ maxGenCoeff q m`. -/
theorem one_le_maxGenCoeff_of_ge {q : ℕ → ℕ} (hq₀ : 1 ≤ q 0) (hmono : StrictMono q)
    {k₀ n₀ : ℕ} (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m)
    {m : ℕ} (hm : k₀ ≤ m) :
    1 ≤ maxGenCoeff q m := by
  let n := max n₀ (m + k₀)
  have hqn : ∀ i < n, 1 ≤ q i := fun i _ ↦ hq₀.trans (hmono.monotone (Nat.zero_le i))
  have hm₂ : m ≤ partialSum q n - k₀ :=
    Nat.le_sub_of_add_le ((le_max_right n₀ (m + k₀)).trans (le_partialSum_of_one_le hqn))
  exact (genCoeff_pos_of_ge hstep hbase (le_max_left _ _) hm hm₂).trans
    (genCoeff_le_maxGenCoeff hmono n m)

/-- Generating-polynomial criterion for subset-sum representation by nonempty subsets of distinct
sequence members: if `1 ≤ q 0`, `q` is strictly increasing, `1 ≤ k₀`,
`2 * k₀ + q n ≤ partialSum q n` for all `n ≥ n₀`, and `1 ≤ genCoeff q n₀ m` for all
`k₀ ≤ m ≤ partialSum q n₀ - k₀`, then every `m ≥ k₀` is a sum of one or more distinct members of
`Set.range q`. -/
theorem exists_finset_sum_eq_of_genCoeff_pos {q : ℕ → ℕ} (hq₀ : 1 ≤ q 0) (hmono : StrictMono q)
    {k₀ n₀ : ℕ} (hk₀ : 1 ≤ k₀) (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m)
    {m : ℕ} (hm : k₀ ≤ m) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (S : Set ℕ) ⊆ Set.range q ∧ ∑ x ∈ S, x = m :=
  (maxGenCoeff_pos_iff_exists_finset hmono (hk₀.trans hm)).mp
    (one_le_maxGenCoeff_of_ge hq₀ hmono hstep hbase hm)

/-- Index-set form of `exists_finset_sum_eq_of_genCoeff_pos`: every `m ≥ k₀` is a sum over a
nonempty `F : Finset ℕ`. -/
theorem exists_nonempty_index_finset_sum_eq_of_genCoeff_pos {q : ℕ → ℕ} (hq₀ : 1 ≤ q 0)
    (hmono : StrictMono q) {k₀ n₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m)
    {m : ℕ} (hm : k₀ ≤ m) :
    ∃ F : Finset ℕ, F.Nonempty ∧ ∑ i ∈ F, q i = m := by
  obtain ⟨F, hsum⟩ := Nat.mem_subsetSums_iff.mp
    ((maxGenCoeff_pos_iff_mem_subsetSums hmono).mp
      (one_le_maxGenCoeff_of_ge hq₀ hmono hstep hbase hm))
  exact ⟨F, Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hsum; omega, hsum⟩

/-- Membership in `Nat.subsetSums q` for every `m ≥ k₀` under the generating-polynomial
criterion. -/
theorem mem_subsetSums_of_ge_of_genCoeff_pos {q : ℕ → ℕ} (hq₀ : 1 ≤ q 0) (hmono : StrictMono q)
    {k₀ n₀ : ℕ} (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m)
    {m : ℕ} (hm : k₀ ≤ m) :
    m ∈ Nat.subsetSums q :=
  (maxGenCoeff_pos_iff_mem_subsetSums hmono).mp
    (one_le_maxGenCoeff_of_ge hq₀ hmono hstep hbase hm)

/-- Completeness corollary `Nat.IsCompleteSeq q` from the generating-polynomial criterion. -/
theorem isCompleteSeq_of_genCoeff_pos {q : ℕ → ℕ} (hq₀ : 1 ≤ q 0) (hmono : StrictMono q)
    {k₀ n₀ : ℕ} (hstep : ∀ n ≥ n₀, 2 * k₀ + q n ≤ partialSum q n)
    (hbase : ∀ m, k₀ ≤ m → m ≤ partialSum q n₀ - k₀ → 1 ≤ genCoeff q n₀ m) :
    Nat.IsCompleteSeq q :=
  Nat.isCompleteSeq_iff.mpr
    ⟨k₀, fun _ hm ↦ mem_subsetSums_of_ge_of_genCoeff_pos hq₀ hmono hstep hbase hm⟩

/-! ### 6. Partial-Sum Lower Bound Under Sub-Doubling Growth -/

/-- Backward telescoping bound: if `q (i + 1) < 2 * q i` for all `i`, then
`i + q i ≤ partialSum q i + q 0` for every `i : ℕ`. -/
theorem add_le_partialSum_add_zero {q : ℕ → ℕ} (hdouble : ∀ i, q (i + 1) < 2 * q i) (i : ℕ) :
    i + q i ≤ partialSum q i + q 0 := by
  induction i with
  | zero => simp
  | succ i ih => have := hdouble i; rw [partialSum_succ]; omega

/-- Forward inductive propagation of `c + q n ≤ partialSum q n` once `q (n + 1) ≤ 2 * q n` holds
for all `n ≥ n₀`. -/
theorem add_le_partialSum_of_le_two_mul_from {q : ℕ → ℕ} {c n₀ : ℕ}
    (hbase : c + q n₀ ≤ partialSum q n₀) (hdouble : ∀ n ≥ n₀, q (n + 1) ≤ 2 * q n)
    {n : ℕ} (hn : n₀ ≤ n) :
    c + q n ≤ partialSum q n := by
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih => have := hdouble n hn; rw [partialSum_succ]; omega

/-- Sub-doubling partial-sum bound: if `q (n + 1) < 2 * q n` for every `n`, then for any `k₀ : ℕ`
and every `n ≥ q 0 + 2 * k₀ + 1`, `2 * k₀ + q n ≤ partialSum q n`. -/
theorem two_mul_add_le_partialSum {q : ℕ → ℕ} (hdouble : ∀ n, q (n + 1) < 2 * q n) (k₀ : ℕ)
    {n : ℕ} (hn : q 0 + 2 * k₀ + 1 ≤ n) :
    2 * k₀ + q n ≤ partialSum q n := by
  have hbase : 2 * k₀ + q (q 0 + 2 * k₀ + 1) ≤ partialSum q (q 0 + 2 * k₀ + 1) := by
    have := add_le_partialSum_add_zero hdouble (q 0 + 2 * k₀ + 1)
    omega
  exact add_le_partialSum_of_le_two_mul_from hbase (fun i _ ↦ (hdouble i).le) hn

/-- Integer subtraction form of `two_mul_add_le_partialSum`: for every `n ≥ q 0 + 2 * k₀ + 1`,
`2 * k₀ ≤ partialSum q n - q n` in `ℤ`. -/
theorem partialSum_sub_ge_two_mul {q : ℕ → ℕ} (hdouble : ∀ n, q (n + 1) < 2 * q n) (k₀ : ℕ)
    {n : ℕ} (hn : q 0 + 2 * k₀ + 1 ≤ n) :
    (2 * k₀ : ℤ) ≤ (partialSum q n : ℤ) - (q n : ℤ) := by
  have := two_mul_add_le_partialSum hdouble k₀ hn
  omega

/-! ### 7. Concrete Non-Vacuity Witness -/

/-- Concrete verification of the generating-polynomial completeness hypotheses on `q i = i + 2`
(`2, 3, 4, 5, ...`) at `(k₀, n₀) = (2, 3)`: every integer `m ≥ 2` is a sum of one or more
distinct integers `≥ 2`. -/
theorem exists_finset_sum_add_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : Finset ℕ, S.Nonempty ∧
      (S : Set ℕ) ⊆ Set.range (fun i ↦ i + 2) ∧ ∑ x ∈ S, x = m := by
  let q : ℕ → ℕ := fun i ↦ i + 2
  have hstep : ∀ n ≥ 3, 2 * 2 + q n ≤ partialSum q n :=
    fun n hn ↦ add_le_partialSum_of_le_two_mul_from (by decide) (fun i _ ↦ by dsimp [q]; omega) hn
  have hbase : ∀ r, 2 ≤ r → r ≤ partialSum q 3 - 2 → 1 ≤ genCoeff q 3 r := by
    intro r hr₁ hr₂
    rw [genCoeff_eq_card_powerset_filter]
    have hp : partialSum q 3 = 9 := by decide
    have hr : r ∈ Icc 2 7 := Finset.mem_Icc.mpr ⟨hr₁, by omega⟩
    revert hr r; decide
  exact exists_finset_sum_eq_of_genCoeff_pos (by decide)
    (fun _ _ h ↦ Nat.add_lt_add_right h 2) (by decide) hstep hbase hm

end Papers.arxiv_2401_14335
