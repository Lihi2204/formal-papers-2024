module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Iterated Binomial Identities for Hamming Graph Bootstrap Percolation

This module formalizes the combinatorial binomial identities from Section 3 of
Miralaei--Mohammadian--Tayfeh-Rezaie (`arXiv:2403.05927`):

- `Papers.arxiv_2403_05927.chainBinom`: the chained binomial product
  $\binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{k-1}}{i_k}$.
- `Papers.arxiv_2403_05927.iteratedSumIcc` and `Papers.arxiv_2403_05927.simplexSum`:
  nested cube sums and simplex sums matching the paper's iterated summations.
- `Papers.arxiv_2403_05927.sum_chainBinom_simplex_eq_choose` (Proposition `\ref{unknown}`):
  the $(m, k)$ iterated Chu--Vandermonde identity evaluating to $\binom{m+k}{m}$.
- `Papers.arxiv_2403_05927.sum_weighted_chainBinom_eq` and
  `Papers.arxiv_2403_05927.sum_tail_weighted_chainBinom_eq` (Lemma `\ref{lem:frac}`,
  equations `\eqref{frac}` and `\eqref{binom}`).

## Source correspondence

Corresponds to `main.tex`:
- `\label{unknown}`: `sum_chainBinom_simplex_eq_choose`.
- `\label{lem:frac}`:
  `sum_weighted_chainBinom_eq`, `sum_tail_weighted_chainBinom_eq`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2403_05927

/-- The chained binomial product $\binom{d}{i_0}\binom{i_0}{i_1}\cdots\binom{i_{k-2}}{i_{k-1}}$
indexed by `x : Fin k → ℕ`. -/
def chainBinom (d : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, x => d.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ)

@[simp] lemma chainBinom_zero (d : ℕ) (x : Fin 0 → ℕ) : chainBinom d x = 1 := by rfl
@[simp] lemma chainBinom_succ (d k : ℕ) (x : Fin (k + 1) → ℕ) :
    chainBinom d x = d.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) := by rfl

/-- Nested summation $\sum_{i_0=0}^d \cdots \sum_{i_{k-1}=0}^d f(i_0, \dots, i_{k-1})$ in
`ℤ`. -/
def iteratedSumIcc (d : ℕ) : ∀ k : ℕ, ((Fin k → ℕ) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | k + 1, f => ∑ i ∈ Finset.Icc 0 d, iteratedSumIcc d k (fun g ↦ f (Fin.cons i g))

@[simp] lemma iteratedSumIcc_zero (d : ℕ) (f : (Fin 0 → ℕ) → ℤ) :
    iteratedSumIcc d 0 f = f Fin.elim0 := by rfl
@[simp] lemma iteratedSumIcc_succ (d k : ℕ) (f : (Fin (k + 1) → ℕ) → ℤ) :
    iteratedSumIcc d (k + 1) f =
      ∑ i ∈ Finset.Icc 0 d, iteratedSumIcc d k (fun g ↦ f (Fin.cons i g)) := by rfl

/-- Nested simplex summation
$\sum_{i_0=0}^{r-1} \sum_{i_1=0}^{r-i_0-1} \cdots \sum_{i_{k-1}=0}^{r-i_0-\cdots-i_{k-2}-1} f(i)$
in `ℤ`. -/
def simplexSum (r : ℕ) : ∀ k : ℕ, ((Fin k → ℕ) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | k + 1, f => ∑ i ∈ Finset.range r, simplexSum (r - i) k (fun g ↦ f (Fin.cons i g))

@[simp] lemma simplexSum_zero (r : ℕ) (f : (Fin 0 → ℕ) → ℤ) :
    simplexSum r 0 f = f Fin.elim0 := by rfl
@[simp] lemma simplexSum_succ (r k : ℕ) (f : (Fin (k + 1) → ℕ) → ℤ) :
    simplexSum r (k + 1) f =
      ∑ i ∈ Finset.range r, simplexSum (r - i) k (fun g ↦ f (Fin.cons i g)) := by rfl

/-- Nested simplex summation in `ℕ` for nonnegative expressions. -/
def simplexSumNat (r : ℕ) : ∀ k : ℕ, ((Fin k → ℕ) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | k + 1, f => ∑ i ∈ Finset.range r, simplexSumNat (r - i) k (fun g ↦ f (Fin.cons i g))

@[simp] lemma simplexSumNat_zero (r : ℕ) (f : (Fin 0 → ℕ) → ℕ) :
    simplexSumNat r 0 f = f Fin.elim0 := by rfl
@[simp] lemma simplexSumNat_succ (r k : ℕ) (f : (Fin (k + 1) → ℕ) → ℕ) :
    simplexSumNat r (k + 1) f =
      ∑ i ∈ Finset.range r, simplexSumNat (r - i) k (fun g ↦ f (Fin.cons i g)) := by rfl

/-- Equivalence between `iteratedSumIcc` and summing over `Fintype.piFinset`. -/
lemma iteratedSumIcc_eq_sum_piFinset (d k : ℕ) (f : (Fin k → ℕ) → ℤ) :
    iteratedSumIcc d k f =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d), f x := by
  induction k with
  | zero =>
    simp only [iteratedSumIcc_zero, Fintype.piFinset_of_isEmpty, Finset.univ_unique,
      Finset.sum_singleton]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [iteratedSumIcc_succ]
    simp_rw [ih]
    let e : (i : ℕ) × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ ⟨x 0, fun j ↦ x j.succ⟩
        left_inv := fun ⟨i, g⟩ ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    have hsig :
        ∑ i ∈ Finset.Icc 0 d,
          ∑ g ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d), f (Fin.cons i g) =
        ∑ p ∈ (Finset.Icc 0 d).sigma (fun _ ↦ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d)),
          f (Fin.cons p.1 p.2) :=
      Finset.sum_sigma' (Finset.Icc 0 d)
        (fun _ ↦ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d))
        (fun i g ↦ f (Fin.cons i g))
    rw [hsig]
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨i, g⟩ hp
      rw [Finset.mem_sigma] at hp
      rw [Fintype.mem_piFinset] at hp ⊢
      intro j
      refine Fin.cases ?_ ?_ j
      · exact hp.1
      · intro j'; exact hp.2 j'
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨⟨x 0, fun j ↦ x j.succ⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Fintype.mem_piFinset]
        exact ⟨hx 0, fun j ↦ hx j.succ⟩
      · exact Fin.cons_self_tail x
    · intro ⟨i, g⟩ _; rfl

/-- Casting `simplexSumNat` to `ℤ` equals `simplexSum` applied to the cast function. -/
lemma natCast_simplexSumNat (r k : ℕ) (f : (Fin k → ℕ) → ℕ) :
    (simplexSumNat r k f : ℤ) = simplexSum r k (fun x ↦ (f x : ℤ)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    simp only [simplexSumNat_succ, simplexSum_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ih (r - i) _

/-- Equivalence between `simplexSumNat` and summing over tuples `x : Fin k → ℕ` with
`∑ j, x j < r` (for `1 ≤ k`). -/
lemma simplexSumNat_eq_sum_filter {r k : ℕ} (hk : 1 ≤ k) (f : (Fin k → ℕ) → ℕ) :
    simplexSumNat r k f =
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.range r)).filter (fun x ↦ ∑ j, x j < r),
        f x := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [simplexSumNat_succ]
      simp only [simplexSumNat_zero]
      refine Finset.sum_bij (fun i _ ↦ fun _ ↦ i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        simp [Fintype.mem_piFinset, hi]
      · intro a _ b _ hab
        exact congrFun hab 0
      · intro x hx
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx
        exact ⟨x 0, Finset.mem_range.mpr (hx.1 0), funext fun j ↦ by rw [Fin.eq_zero j]⟩
      · intro i _
        congr 1
        ext j
        rw [Fin.eq_zero j]
        rfl
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [simplexSumNat_succ]
      simp_rw [ih hk1]
      let e : (i : ℕ) × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun x ↦ ⟨x 0, fun j ↦ x j.succ⟩
          left_inv := fun ⟨i, g⟩ ↦ by simp
          right_inv := fun x ↦ Fin.cons_self_tail x }
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro ⟨i, g⟩ hp
        rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hp
        have hi : i < r := Finset.mem_range.mp hp.1
        have hgsum : ∑ j, g j < r - i := hp.2.2
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        dsimp only
        refine ⟨fun j ↦ ?_, ?_⟩
        · refine Fin.cases (Finset.mem_range.mpr hi) (fun j' ↦ ?_) j
          have hj' : g j' < r - i := Finset.mem_range.mp (hp.2.1 j')
          simpa [Fin.cons_succ] using Finset.mem_range.mpr (by omega : g j' < r)
        · rw [Fin.sum_univ_succ]
          change i + ∑ j, g j < r
          omega
      · intro p₁ _ p₂ _ h
        exact e.injective h
      · intro x hx
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
        have hsum : x 0 + ∑ j : Fin k, x j.succ < r := by
          simpa [Fin.sum_univ_succ] using hx.2
        refine ⟨⟨x 0, fun j ↦ x j.succ⟩, ?_, Fin.cons_self_tail x⟩
        rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset]
        dsimp only
        refine ⟨Finset.mem_range.mpr (by omega), fun j ↦ ?_, by omega⟩
        have hxj : x j.succ ≤ ∑ l : Fin k, x l.succ :=
          Finset.single_le_sum (f := fun l ↦ x l.succ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact Finset.mem_range.mpr (by omega)
      · intro ⟨i, g⟩ _; rfl

/-- Linearity of `iteratedSumIcc`. -/
lemma iteratedSumIcc_add (d k : ℕ) (f g : (Fin k → ℕ) → ℤ) :
    iteratedSumIcc d k (fun x ↦ f x + g x) = iteratedSumIcc d k f + iteratedSumIcc d k g := by
  simp only [iteratedSumIcc_eq_sum_piFinset, Finset.sum_add_distrib]

/-- Subtraction linearity of `iteratedSumIcc`. -/
lemma iteratedSumIcc_sub (d k : ℕ) (f g : (Fin k → ℕ) → ℤ) :
    iteratedSumIcc d k (fun x ↦ f x - g x) = iteratedSumIcc d k f - iteratedSumIcc d k g := by
  simp only [iteratedSumIcc_eq_sum_piFinset, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `iteratedSumIcc`. -/
lemma iteratedSumIcc_const_mul (d k : ℕ) (c : ℤ) (f : (Fin k → ℕ) → ℤ) :
    iteratedSumIcc d k (fun x ↦ c * f x) = c * iteratedSumIcc d k f := by
  simp only [iteratedSumIcc_eq_sum_piFinset, Finset.mul_sum]

private lemma choose_compl_mul_choose (d a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    d.choose (d - a) * (d - a).choose (d - b) = d.choose b * b.choose a := by
  by_cases hab : a ≤ b
  · have hdb : d - b ≤ d - a := Nat.sub_le_sub_left hab d
    rw [Nat.choose_mul (n := d) hdb, Nat.choose_symm hb]
    congr 1
    have h1 : d - (d - b) = b := Nat.sub_sub_self hb
    have h2 : d - a - (d - b) = b - a := by omega
    rw [h1, h2, Nat.choose_symm hab]
  · have hba : b < a := Nat.lt_of_not_ge hab
    have hlt : d - a < d - b := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hba, mul_zero, mul_zero]

private lemma chainBinom_snoc (d : ℕ) :
    ∀ {k : ℕ} (x : Fin (k + 1) → ℕ) (b : ℕ),
      chainBinom d (Fin.snoc x b) = chainBinom d x * (x (Fin.last k)).choose b
  | 0, x, b => by
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) x b 0 = x 0 := rfl
    have h1 : (fun j : Fin 1 ↦ Fin.snoc (α := fun _ ↦ ℕ) x b j.succ) = fun _ ↦ b := by
      ext j
      rw [Fin.eq_zero j]
      rfl
    rw [chainBinom_succ, h0, h1, chainBinom_succ, chainBinom_zero, mul_one,
      chainBinom_succ, chainBinom_zero, mul_one]
    rfl
  | k + 1, x, b => by
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) x b 0 = x 0 := by simp [Fin.snoc]
    have htail : (fun j : Fin (k + 2) ↦ Fin.snoc (α := fun _ ↦ ℕ) x b j.succ) =
        Fin.snoc (fun j : Fin (k + 1) ↦ x j.succ) b := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc]
      · intro j'
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [chainBinom_succ, h0, htail, chainBinom_snoc (x 0) (fun j : Fin (k + 1) ↦ x j.succ) b,
      ← mul_assoc]
    rfl

private lemma chainBinom_cons (d : ℕ) {k : ℕ} (a : ℕ) (x : Fin k → ℕ) :
    chainBinom d (Fin.cons a x) = d.choose a * chainBinom a x := by rfl

private lemma chainBinom_cast_succ (d : ℕ) {k k' : ℕ} (hk : k = k' + 1) (x : Fin k → ℕ)
    (g : Fin k' → ℕ) (b : ℕ)
    (h : Fin.snoc g b = fun l : Fin (k' + 1) ↦ x ⟨l.1, lt_of_lt_of_eq l.isLt hk.symm⟩) :
    chainBinom d x = chainBinom d (Fin.snoc g b) := by
  subst hk
  rw [h]

/-- Pointwise reversal identity for chained binomials when all entries are at most `d`. -/
lemma chainBinom_compl_eq_rev (d : ℕ) :
    ∀ {k : ℕ} (x : Fin k → ℕ), (∀ j, x j ≤ d) →
      chainBinom d (fun j ↦ d - x j) = chainBinom d (fun j ↦ x j.rev)
  | 0, _, _ => rfl
  | 1, x, hx => by
    simp [chainBinom, Nat.choose_symm (hx 0)]
  | k + 2, x, hx => by
    let y : Fin (k + 1) → ℕ := fun j ↦ x j.castSucc
    let z : ℕ := x (Fin.last (k + 1))
    have hy : ∀ j, y j ≤ d := fun j ↦ hx j.castSucc
    have hz : z ≤ d := hx (Fin.last (k + 1))
    have hx_snoc : x = Fin.snoc y z := by
      ext j
      refine Fin.lastCases ?_ ?_ j <;> simp [y, z]
    have hLHS : (fun j ↦ d - x j) = Fin.snoc (fun j ↦ d - y j) (d - z) := by
      ext j
      refine Fin.lastCases ?_ ?_ j <;> simp [y, z]
    have hRHS : (fun j ↦ x j.rev) = Fin.cons z (fun j ↦ y j.rev) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [z]
      · intro j'
        simp [y, Fin.rev_succ]
    have ih := chainBinom_compl_eq_rev d y hy
    let u : ℕ := y (Fin.last k)
    have hu : u ≤ d := hy (Fin.last k)
    have hrev_y : (fun j ↦ y j.rev) = Fin.cons u (fun j ↦ y j.rev.castSucc) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [u]
      · intro j'
        simp [Fin.rev_succ]
    rw [hLHS, chainBinom_snoc, ih, hrev_y, chainBinom_cons, hRHS, chainBinom_cons]
    calc d.choose u * chainBinom u (fun j ↦ y j.rev.castSucc) * (d - u).choose (d - z)
        = (d.choose u * (d - u).choose (d - z)) * chainBinom u (fun j ↦ y j.rev.castSucc) := by
          ring
      _ = (d.choose (d - u) * (d - u).choose (d - z)) *
            chainBinom u (fun j ↦ y j.rev.castSucc) := by
          rw [Nat.choose_symm hu]
      _ = (d.choose z * z.choose u) * chainBinom u (fun j ↦ y j.rev.castSucc) := by
          rw [choose_compl_mul_choose d u z hu hz]
      _ = d.choose z * (z.choose u * chainBinom u (fun j ↦ y j.rev.castSucc)) := by ring
      _ = d.choose z * chainBinom z (Fin.cons u (fun j ↦ y j.rev.castSucc)) := by
          rw [← chainBinom_cons]
      _ = d.choose z * chainBinom z (fun j ↦ y j.rev) := by rw [← hrev_y]

/-! ### Proposition `\ref{unknown}`: iterated Chu--Vandermonde identity -/

private lemma sum_chu_vandermonde_step (a u : ℕ) :
    ∑ i ∈ Finset.range (u + 1), a.choose i * u.choose (u - i) = (a + u).choose u := by
  have h := Nat.add_choose_eq a u u
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a.choose x * u.choose y)] at h
  exact h.symm

private lemma sum_chainBinom_with_tail (m s : ℕ) :
    ∀ k : ℕ,
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (s + 1))).filter
        (fun x ↦ ∑ j, x j ≤ s),
        m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) *
          (s - ∑ j : Fin k, x j.castSucc).choose (s - ∑ j, x j) =
      (m + s).choose s
  | 0 => by
    have hsum :
        ∑ x ∈ (Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (s + 1))).filter
          (fun x ↦ ∑ j, x j ≤ s),
          m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) *
            (s - ∑ j : Fin 0, x j.castSucc).choose (s - ∑ j, x j) =
        ∑ i ∈ Finset.range (s + 1), m.choose i * s.choose (s - i) := by
      refine Finset.sum_bij (fun x _ ↦ x 0) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
        exact hx.1 0
      · intro x₁ _ x₂ _ heq
        ext j
        rw [Fin.eq_zero j]
        exact heq
      · intro i hi
        refine ⟨fun _ ↦ i, ?_, rfl⟩
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun _ ↦ hi, by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩
      · intro x _
        simp
    rw [hsum, sum_chu_vandermonde_step]
  | k + 1 => by
    have ih := sum_chainBinom_with_tail m s k
    have hsplit :
        ∑ x ∈ (Fintype.piFinset (fun _ : Fin (k + 2) ↦ Finset.range (s + 1))).filter
          (fun x ↦ ∑ j, x j ≤ s),
          m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) *
            (s - ∑ j : Fin (k + 1), x j.castSucc).choose (s - ∑ j, x j) =
        ∑ y ∈ (Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (s + 1))).filter
          (fun y ↦ ∑ j, y j ≤ s),
          ∑ b ∈ Finset.range (s - ∑ j, y j + 1),
            m.choose (y 0) * chainBinom (y 0) (fun j ↦ y j.succ) *
              (y (Fin.last k)).choose b *
              (s - ∑ j, y j).choose ((s - ∑ j, y j) - b) := by
      have hsig :
          ∑ y ∈ (Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (s + 1))).filter
            (fun y ↦ ∑ j, y j ≤ s),
            ∑ b ∈ Finset.range (s - ∑ j, y j + 1),
              m.choose (y 0) * chainBinom (y 0) (fun j ↦ y j.succ) *
                (y (Fin.last k)).choose b *
                (s - ∑ j, y j).choose ((s - ∑ j, y j) - b) =
          ∑ p ∈ ((Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (s + 1))).filter
              (fun y ↦ ∑ j, y j ≤ s)).sigma (fun y ↦ Finset.range (s - ∑ j, y j + 1)),
              m.choose (p.1 0) * chainBinom (p.1 0) (fun j ↦ p.1 j.succ) *
                (p.1 (Fin.last k)).choose p.2 *
                (s - ∑ j, p.1 j).choose ((s - ∑ j, p.1 j) - p.2) :=
        Finset.sum_sigma'
          ((Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.range (s + 1))).filter
            (fun y ↦ ∑ j, y j ≤ s))
          (fun y ↦ Finset.range (s - ∑ j, y j + 1))
          (fun y b ↦ m.choose (y 0) * chainBinom (y 0) (fun j ↦ y j.succ) *
            (y (Fin.last k)).choose b * (s - ∑ j, y j).choose ((s - ∑ j, y j) - b))
      rw [hsig]
      refine Finset.sum_bij (fun x _ ↦ ⟨fun j ↦ x j.castSucc, x (Fin.last (k + 1))⟩)
        ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
        have hsum_cast : (∑ j : Fin (k + 1), x j.castSucc) + x (Fin.last (k + 1)) ≤ s := by
          simpa [Fin.sum_univ_castSucc] using hx.2
        rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        dsimp only
        exact ⟨⟨fun j ↦ hx.1 j.castSucc, by omega⟩, by omega⟩
      · intro x₁ _ x₂ _ h
        have h1 : (fun j : Fin (k + 1) ↦ x₁ j.castSucc) =
            fun j : Fin (k + 1) ↦ x₂ j.castSucc := congrArg Sigma.fst h
        have h2 : x₁ (Fin.last (k + 1)) = x₂ (Fin.last (k + 1)) := by
          simpa using congrArg Sigma.snd h
        ext j
        refine Fin.lastCases h2 (fun j' ↦ congrFun h1 j') j
      · intro ⟨y, b⟩ hyb
        rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hyb
        dsimp only at hyb
        refine ⟨Fin.snoc y b, ?_, ?_⟩
        · rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun j ↦ ?_, ?_⟩
          · refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last, Finset.mem_range]
              omega
            · intro j'
              simpa [Fin.snoc_castSucc] using hyb.1.1 j'
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
        · ext
          · simp
          · simp
      · intro x _
        have htail_eq : chainBinom (x 0) (fun j : Fin (k + 1) ↦ x j.succ) =
            chainBinom (x 0) (fun j : Fin k ↦ x j.castSucc.succ) *
              (x (Fin.castSucc (Fin.last k))).choose (x (Fin.last (k + 1))) := by
          rcases k with _ | k'
          · simp [chainBinom, Fin.succ]
          · have hsub : (fun j : Fin (k' + 2) ↦ x j.succ) =
                Fin.snoc (fun j : Fin (k' + 1) ↦ x j.castSucc.succ) (x (Fin.last (k' + 2))) := by
              ext j
              refine Fin.lastCases ?_ ?_ j <;> simp
            rw [hsub, chainBinom_snoc]
            rfl
        have hsum2 : s - ∑ j : Fin (k + 2), x j =
            (s - ∑ j : Fin (k + 1), x j.castSucc) - x (Fin.last (k + 1)) := by
          rw [Fin.sum_univ_castSucc]
          omega
        have h0 : x (Fin.castSucc 0) = x 0 := congrArg x Fin.castSucc_zero
        have hsuc : (fun j : Fin k ↦ x j.succ.castSucc) =
            (fun j : Fin k ↦ x j.castSucc.succ) :=
          funext fun j ↦ congrArg x (Fin.castSucc_succ j)
        dsimp only
        rw [h0, hsuc, htail_eq, hsum2]
        ring
    rw [hsplit]
    rw [← ih]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.mem_filter] at hy
    simp_rw [mul_assoc (m.choose (y 0) * chainBinom (y 0) (fun j ↦ y j.succ))]
    rw [← Finset.mul_sum, sum_chu_vandermonde_step]
    have hsum_add : y (Fin.last k) + (s - ∑ j, y j) = s - ∑ j : Fin k, y j.castSucc := by
      have h1 : ∑ j : Fin (k + 1), y j = (∑ j : Fin k, y j.castSucc) + y (Fin.last k) :=
        Fin.sum_univ_castSucc y
      omega
    rw [hsum_add]

private lemma chainBinom_pos_mono {d : ℕ} :
    ∀ {k : ℕ} {x : Fin k → ℕ}, chainBinom d x ≠ 0 →
      (∀ j : Fin k, x j ≤ d) ∧ (∀ j₁ j₂ : Fin k, j₁ ≤ j₂ → x j₂ ≤ x j₁)
  | 0, _, _ => ⟨fun j ↦ j.elim0, fun j₁ ↦ j₁.elim0⟩
  | k + 1, x, hx => by
    rw [chainBinom_succ, mul_ne_zero_iff] at hx
    have h0 : x 0 ≤ d := by
      by_contra hlt
      exact hx.1 (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
    have hih := chainBinom_pos_mono hx.2
    refine ⟨fun j ↦ Fin.cases h0 (fun j' ↦ (hih.1 j').trans h0) j, fun j₁ j₂ hle ↦ ?_⟩
    revert hle
    refine Fin.cases ?_ ?_ j₁
    · intro _
      refine Fin.cases le_rfl (fun j₂' ↦ hih.1 j₂') j₂
    · intro j₁'
      revert j₂
      refine Fin.cases (fun hbad ↦ by simp at hbad)
        (fun j₂' hle'' ↦ hih.2 j₁' j₂' (Fin.succ_le_succ_iff.mp hle''))

/-- Iterated Chu--Vandermonde identity: for every `m ≥ 0` and `k ≥ 1`,
$$\sum_{i_1=0}^{k}\cdots\sum_{i_{k-1}=0}^{k}\sum_{i_k=0}^{k-i_1-\cdots-i_{k-1}}
  \binom{m}{i_k}\binom{i_k}{i_{k-1}}\cdots\binom{i_2}{i_1} = \binom{m+k}{m}.$$ -/
theorem sum_chainBinom_simplex_eq_choose (m k : ℕ) (hk : 1 ≤ k) :
    iteratedSumIcc k (k - 1) (fun g ↦
      ∑ i_last ∈ Finset.range (k + 1 - ∑ j, g j),
        ((m.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ)) =
      (((m + k).choose m : ℕ) : ℤ) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have ht_sub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
  rw [ht_sub]
  have hmain := sum_chainBinom_with_tail m (t + 1) t
  have hchoose_eq : (m + (t + 1)).choose (t + 1) = (m + (t + 1)).choose m := by
    rw [← Nat.choose_symm (Nat.le_add_left (t + 1) m), Nat.add_sub_cancel]
  rw [hchoose_eq] at hmain
  have hdrop :
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin (t + 1) ↦ Finset.range (t + 2))).filter
        (fun x ↦ ∑ j, x j ≤ t + 1),
        m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) *
          (t + 1 - ∑ j : Fin t, x j.castSucc).choose (t + 1 - ∑ j, x j) =
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin (t + 1) ↦ Finset.range (t + 2))).filter
        (fun x ↦ ∑ j, x j ≤ t + 1),
        m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    by_cases hzero : m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) = 0
    · simp [hzero]
    · have hcb : chainBinom (x 0) (fun j ↦ x j.succ) ≠ 0 := right_ne_zero_of_mul hzero
      obtain ⟨h_le, h_anti⟩ := chainBinom_pos_mono hcb
      have h_all_anti : ∀ j₁ j₂ : Fin (t + 1), j₁ ≤ j₂ → x j₂ ≤ x j₁ := by
        intro j₁ j₂ hle
        revert hle
        refine Fin.cases ?_ ?_ j₁
        · intro _
          refine Fin.cases le_rfl (fun j₂' ↦ h_le j₂') j₂
        · intro j₁'
          revert j₂
          refine Fin.cases (fun hbad ↦ by simp at hbad)
            (fun j₂' hle'' ↦ h_anti j₁' j₂' (Fin.succ_le_succ_iff.mp hle''))
      let lastIdx : Fin (t + 1) := Fin.last t
      have hlast_le : (t + 1) * x lastIdx ≤ ∑ j : Fin (t + 1), x j := by
        have hconst : (t + 1) * x lastIdx = ∑ _j : Fin (t + 1), x lastIdx := by
          simp [Finset.sum_const]
        rw [hconst]
        refine Finset.sum_le_sum fun j _ ↦ h_all_anti j lastIdx (Fin.le_last j)
      have hlast_le_one : x lastIdx ≤ 1 := by
        have hle_k : (t + 1) * x lastIdx ≤ (t + 1) * 1 := by omega
        exact Nat.le_of_mul_le_mul_left hle_k (Nat.succ_pos t)
      have htail_one :
          (t + 1 - ∑ j : Fin t, x j.castSucc).choose (t + 1 - ∑ j, x j) = 1 := by
        have hsplit_sum : ∑ j : Fin (t + 1), x j =
            (∑ j : Fin t, x j.castSucc) + x lastIdx :=
          Fin.sum_univ_castSucc x
        rcases eq_or_lt_of_le hlast_le_one with h1 | h0
        · have h_all_one : ∀ j : Fin (t + 1), 1 ≤ x j := fun j ↦
            h1 ▸ h_all_anti j lastIdx (Fin.le_last j)
          have h_sum_ge : t + 1 ≤ ∑ j : Fin (t + 1), x j := by
            have := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
              h_all_one j
            simpa using this
          have hsum_eq : ∑ j : Fin (t + 1), x j = t + 1 := le_antisymm hx.2 h_sum_ge
          have hprev : ∑ j : Fin t, x j.castSucc = t := by omega
          rw [hprev, hsum_eq, Nat.sub_self, Nat.add_sub_cancel_left, Nat.choose_zero_right]
        · have h0' : x lastIdx = 0 := by omega
          rw [hsplit_sum, h0', add_zero, Nat.choose_self]
      rw [htail_one, mul_one]
  rw [hdrop] at hmain
  have hcast :
      (∑ x ∈ (Fintype.piFinset (fun _ : Fin (t + 1) ↦ Finset.range (t + 2))).filter
        (fun x ↦ ∑ j, x j ≤ t + 1),
        ((m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) : ℕ) : ℤ)) =
      (((m + (t + 1)).choose m : ℕ) : ℤ) := by
    exact_mod_cast hmain
  rw [← hcast, iteratedSumIcc_eq_sum_piFinset]
  have hrw :
      ∑ g ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 0 (t + 1)),
        ∑ i_last ∈ Finset.range (t + 2 - ∑ j, g j),
          ((m.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ) =
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin (t + 1) ↦ Finset.range (t + 2))).filter
        (fun x ↦ ∑ j, x j ≤ t + 1),
        ((m.choose (x 0) * chainBinom (x 0) (fun j ↦ x j.succ) : ℕ) : ℤ) := by
    have hsig :
        ∑ g ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 0 (t + 1)),
          ∑ i_last ∈ Finset.range (t + 2 - ∑ j, g j),
            ((m.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ) =
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 0 (t + 1))).sigma
            (fun g ↦ Finset.range (t + 2 - ∑ j, g j)),
            ((m.choose p.2 * chainBinom p.2 (fun j ↦ p.1 j.rev) : ℕ) : ℤ) :=
      Finset.sum_sigma' (Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 0 (t + 1)))
        (fun g ↦ Finset.range (t + 2 - ∑ j, g j))
        (fun g i_last ↦ ((m.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ))
    rw [hsig]
    refine Finset.sum_bij
      (fun p _ ↦ Fin.cons p.2 (fun j : Fin t ↦ p.1 j.rev)) ?_ ?_ ?_ ?_
    · intro ⟨g, i_last⟩ hp
      rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range] at hp
      dsimp only at hp ⊢
      have h1 : i_last < t + 2 - ∑ j, g j := hp.2
      have hsum_g_le : ∑ j, g j ≤ t + 1 := by omega
      have hi_le : i_last + ∑ j, g j ≤ t + 1 := by omega
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]
          exact Finset.mem_range.mpr (by omega)
        · intro l
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hp.1 l.rev)).2)
      · have hsum_rev : ∑ l : Fin t, g l.rev = ∑ l : Fin t, g l :=
          Fintype.sum_equiv (Equiv.ofBijective (Fin.rev (n := t))
            Fin.rev_injective.bijective_of_finite) _ _ fun _ ↦ rfl
        rw [Fin.sum_univ_succ]
        change i_last + ∑ l : Fin t, g l.rev ≤ t + 1
        omega
    · intro ⟨g₁, i₁⟩ _ ⟨g₂, i₂⟩ _ h
      have hi : i₁ = i₂ := by
        have := congrArg (fun f ↦ f 0) h
        simpa using this
      subst hi
      congr 1
      ext l
      have := congrArg (fun f ↦ f l.rev.succ) h
      simpa [Fin.cons_succ] using this
    · intro x hx
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      let g : Fin t → ℕ := fun l ↦ x l.rev.succ
      have hsum_g : ∑ l : Fin t, g l = ∑ l : Fin t, x l.succ :=
        Fintype.sum_equiv (Equiv.ofBijective (Fin.rev (n := t))
          Fin.rev_injective.bijective_of_finite)
          (fun l ↦ g l) (fun l ↦ x l.succ) fun l ↦ by simp [g]
      have hsum_x : ∑ j : Fin (t + 1), x j = x 0 + ∑ l : Fin t, x l.succ :=
        Fin.sum_univ_succ x
      refine ⟨⟨g, x 0⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range]
        dsimp only
        refine ⟨fun l ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
        · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hx.1 _))
        · omega
      · ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro l; simp [g]
    · intro ⟨g, i_last⟩ _
      rfl
  simpa [Nat.add_assoc] using hrw

/-! ### Lemma `\ref{lem:frac}`: weighted and tail binomial sums -/

private lemma iteratedSumIcc_chainBinom_le (d i k : ℕ) (hi : i ≤ d) :
    iteratedSumIcc d k (fun g ↦ (chainBinom i g : ℤ)) =
      iteratedSumIcc i k (fun g ↦ (chainBinom i g : ℤ)) := by
  rw [iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro g hg
    rw [Fintype.mem_piFinset] at hg ⊢
    intro j
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp (hg j)).2.trans hi⟩
  · intro g _ hnot
    rw [Fintype.mem_piFinset] at hnot
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    rw [Finset.mem_Icc] at hj
    have hlt : i < g j := by omega
    by_cases hcb : chainBinom i g = 0
    · simp [hcb]
    · exact ((hlt.not_ge ((chainBinom_pos_mono hcb).1 j))).elim

/-- Total sum of `chainBinom d x` over `0 ≤ x j ≤ d` (`j : Fin k`) equals `(k + 1) ^ d`. -/
lemma sum_chainBinom_icc (d k : ℕ) :
    iteratedSumIcc d k (fun x ↦ (chainBinom d x : ℤ)) = ((k + 1 : ℤ) ^ d) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [iteratedSumIcc_succ]
    simp_rw [chainBinom_cons, Nat.cast_mul]
    have hcongr : ∀ i ∈ Finset.Icc 0 d,
        iteratedSumIcc d k (fun g ↦ (d.choose i : ℤ) * (chainBinom i g : ℤ)) =
          (d.choose i : ℤ) * ((k + 1 : ℤ) ^ i) := by
      intro i hi
      rw [iteratedSumIcc_const_mul, iteratedSumIcc_chainBinom_le d i k (Finset.mem_Icc.mp hi).2,
        ih i]
    rw [Finset.sum_congr rfl hcongr]
    have hIcc : Finset.Icc 0 d = Finset.range (d + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    have hbin :
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℤ) * ((k + 1 : ℤ) ^ i) * (1 : ℤ) ^ (d - i) =
          (((k + 1 : ℤ) + 1) ^ d) := by
      rw [add_pow (k + 1 : ℤ) 1 d]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hIcc]
    simpa [Nat.add_assoc] using hbin

/-- Cube weighted chain-binomial identity over `ℤ` (doubled to avoid half-integers):
$$\sum_{i_1=0}^d \cdots \sum_{i_{n-1}=0}^d (r - i_1 - \cdots - i_{n-1})
  \binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}
  = \left(r - \frac{(n-1)d}{2}\right) n^d.$$ -/
theorem two_mul_sum_weighted_chainBinom_eq (n d r : ℕ) (hn : 2 ≤ n) :
    2 * iteratedSumIcc d (n - 1)
      (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) =
      (2 * (r : ℤ) - ((n : ℤ) - 1) * d) * (n : ℤ) ^ d := by
  let A := iteratedSumIcc d (n - 1) (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ))
  have hrev_sum :
      A = iteratedSumIcc d (n - 1)
        (fun x ↦ ((r : ℤ) - ((n : ℤ) - 1) * d + ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) := by
    dsimp only [A]
    rw [iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
    calc ∑ x ∈ Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.Icc 0 d),
          ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)
        = ∑ x ∈ Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.Icc 0 d),
            ((r : ℤ) - ∑ j, ((d - x j : ℕ) : ℤ)) * (chainBinom d (fun j ↦ d - x j) : ℤ) := by
          refine Finset.sum_bij (fun x _ ↦ fun j ↦ d - x j) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Fintype.mem_piFinset] at hx ⊢
            intro j
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le d (x j)⟩
          · intro x₁ hx₁ x₂ hx₂ h
            rw [Fintype.mem_piFinset] at hx₁ hx₂
            ext j
            have h1 := (Finset.mem_Icc.mp (hx₁ j)).2
            have h2 := (Finset.mem_Icc.mp (hx₂ j)).2
            have hj := congrFun h j
            omega
          · intro y hy
            rw [Fintype.mem_piFinset] at hy
            refine ⟨fun j ↦ d - y j, ?_, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro j
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le d (y j)⟩
            · ext j
              have hle := (Finset.mem_Icc.mp (hy j)).2
              dsimp only
              omega
          · intro x hx
            rw [Fintype.mem_piFinset] at hx
            have hrev : ∀ j, d - (d - x j) = x j := fun j ↦
              Nat.sub_sub_self (Finset.mem_Icc.mp (hx j)).2
            dsimp only
            simp_rw [hrev]
      _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.Icc 0 d),
            ((r : ℤ) - ((n : ℤ) - 1) * d + ∑ j, (x j : ℤ)) *
              (chainBinom d (fun j ↦ x j.rev) : ℤ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Fintype.mem_piFinset] at hx
          have hle : ∀ j, x j ≤ d := fun j ↦ (Finset.mem_Icc.mp (hx j)).2
          rw [chainBinom_compl_eq_rev d x hle]
          congr 1
          have hsum_cast : ∑ j : Fin (n - 1), ((d - x j : ℕ) : ℤ) =
              ((n : ℤ) - 1) * d - ∑ j : Fin (n - 1), (x j : ℤ) := by
            have hterm : ∀ j : Fin (n - 1), ((d - x j : ℕ) : ℤ) = (d : ℤ) - (x j : ℤ) :=
              fun j ↦ by exact_mod_cast Int.ofNat_sub (hle j)
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            congr 1
            have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [this]
          rw [hsum_cast]
          ring
      _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.Icc 0 d),
            ((r : ℤ) - ((n : ℤ) - 1) * d + ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ) := by
          refine Finset.sum_bij (fun x _ ↦ fun j ↦ x j.rev) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Fintype.mem_piFinset] at hx ⊢
            intro j
            exact hx j.rev
          · intro x₁ _ x₂ _ h
            ext j
            simpa using congrFun h j.rev
          · intro y hy
            rw [Fintype.mem_piFinset] at hy
            refine ⟨fun j ↦ y j.rev, ?_, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro j; exact hy j.rev
            · ext j; simp
          · intro x _
            congr 2
            let e_rev := Equiv.ofBijective (Fin.rev (n := n - 1))
              Fin.rev_injective.bijective_of_finite
            exact Fintype.sum_equiv e_rev _ _ fun _ ↦ by simp [e_rev]
  have h2A :
      2 * A = (2 * (r : ℤ) - ((n : ℤ) - 1) * d) *
        iteratedSumIcc d (n - 1) (fun x ↦ (chainBinom d x : ℤ)) := by
    have hsum_add :
        A + A = iteratedSumIcc d (n - 1) (fun x ↦
          (2 * (r : ℤ) - ((n : ℤ) - 1) * d) * (chainBinom d x : ℤ)) := by
      conv_lhs => lhs; rw [hrev_sum]
      rw [← iteratedSumIcc_add]
      simp only [iteratedSumIcc_eq_sum_piFinset]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [two_mul, hsum_add, iteratedSumIcc_const_mul]
  have htot := sum_chainBinom_icc d (n - 1)
  have hn1 : ((n - 1 : ℕ) + 1 : ℤ) = n := by omega
  rw [hn1] at htot
  rw [h2A, htot]

/-- Real-valued cube weighted chain-binomial identity:
$$\sum_{i_1=0}^d \cdots \sum_{i_{n-1}=0}^d (r - i_1 - \cdots - i_{n-1})
  \binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}
  = \left(r - \frac{(n-1)d}{2}\right) n^d.$$ -/
theorem sum_weighted_chainBinom_eq (n d r : ℕ) (hn : 2 ≤ n) :
    (iteratedSumIcc d (n - 1)
      (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) : ℝ) =
      ((r : ℝ) - ((n : ℝ) - 1) * d / 2) * (n : ℝ) ^ d := by
  have h2 := congrArg (Int.cast : ℤ → ℝ) (two_mul_sum_weighted_chainBinom_eq n d r hn)
  push_cast at h2
  linarith

/-- Tail weighted chain-binomial sum with last index starting at `r - ∑ j, g j`:
$$\sum_{i_1=0}^d \cdots \sum_{i_{n-2}=0}^d \sum_{i_{n-1}=r-i_1-\cdots-i_{n-2}}^d
  (r - i_1 - \cdots - i_{n-1})\binom{d}{i_1}\binom{i_1}{i_2}\cdots\binom{i_{n-2}}{i_{n-1}}.$$ -/
def tailWeightedChainBinom (n d r : ℕ) : ℤ :=
  iteratedSumIcc d (n - 2) (fun g ↦
    ∑ i_last ∈ Finset.Icc (r - ∑ j, g j) d,
      ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
        (chainBinom d (Fin.snoc g i_last) : ℤ))

private lemma chainBinom_snoc_zero (d : ℕ) (x : Fin 0 → ℕ) (b : ℕ) :
    chainBinom d (Fin.snoc x b) = d.choose b := by
  have hx : Fin.snoc (α := fun _ ↦ ℕ) x b = fun _ : Fin 1 ↦ b := by
    ext j
    rw [Fin.eq_zero j]
    rfl
  rw [hx, chainBinom_succ, chainBinom_zero, mul_one]

private lemma chainBinom_snoc_cons (d : ℕ) {k : ℕ} (a : ℕ) (g : Fin k → ℕ) (b : ℕ) :
    chainBinom d (Fin.snoc (Fin.cons a g) b) = d.choose a * chainBinom a (Fin.snoc g b) := by
  have hcons : Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons a g) b = Fin.cons a (Fin.snoc g b) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc]
    · intro j'
      refine Fin.cases ?_ ?_ j'
      · simp [Fin.snoc]
      · intro i
        rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ,
          Fin.snoc_castSucc]
  rw [hcons, chainBinom_cons]

private lemma sum_icc_tail_shift_zero (M d : ℕ) (c : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc M d, ((M : ℤ) - (i : ℤ)) * c i =
      ∑ i ∈ Finset.Icc (M + 1) d, ((M : ℤ) - (i : ℤ)) * c i := by
  by_cases hM : M ≤ d
  · have hsplit : Finset.Icc M d = insert M (Finset.Icc (M + 1) d) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  · have h1 : Finset.Icc M d = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (M + 1) d = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2]

private lemma sum_tail_chainBinom_drop_first (d k M : ℕ) (hd : 1 ≤ d) (hdM : d ≤ M)
    (hM : (k + 2) * (d - 1) + 1 ≤ M) (w : ℤ → ℤ) :
    iteratedSumIcc d (k + 1) (fun g ↦
      ∑ i_last ∈ Finset.Icc (M - ∑ j, g j) d,
        w ((M : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
          (chainBinom d (Fin.snoc g i_last) : ℤ)) =
    iteratedSumIcc d k (fun g' ↦
      ∑ i_last ∈ Finset.Icc (M - d - ∑ j, g' j) d,
        w (((M - d : ℕ) : ℤ) - ∑ j, (g' j : ℤ) - (i_last : ℤ)) *
          (chainBinom d (Fin.snoc g' i_last) : ℤ)) := by
  rw [iteratedSumIcc_succ]
  have hsplit := Finset.sum_Ico_succ_top (a := 0) (b := d) (by omega)
    (fun i ↦ iteratedSumIcc d k (fun g' ↦
      ∑ i_last ∈ Finset.Icc (M - ∑ j, Fin.cons i g' j) d,
        w ((M : ℤ) - ∑ j, ((Fin.cons (α := fun _ ↦ ℕ) i g' j : ℕ) : ℤ) - (i_last : ℤ)) *
          (chainBinom d (Fin.snoc (Fin.cons i g') i_last) : ℤ)))
  change ∑ i ∈ Finset.Ico 0 (d + 1), _ = _
  rw [hsplit]
  have hzero :
      ∑ i ∈ Finset.Ico 0 d, iteratedSumIcc d k (fun g' ↦
        ∑ i_last ∈ Finset.Icc (M - ∑ j, Fin.cons i g' j) d,
          w ((M : ℤ) - ∑ j, ((Fin.cons (α := fun _ ↦ ℕ) i g' j : ℕ) : ℤ) - (i_last : ℤ)) *
            (chainBinom d (Fin.snoc (Fin.cons i g') i_last) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i ≤ d - 1 := by
      rw [Finset.mem_Ico] at hi
      omega
    rw [iteratedSumIcc_eq_sum_piFinset]
    refine Finset.sum_eq_zero fun g' _ ↦ Finset.sum_eq_zero fun i_last hi_last ↦ ?_
    rw [Finset.mem_Icc] at hi_last
    by_cases hcb : chainBinom d (Fin.snoc (Fin.cons i g') i_last) = 0
    · simp only [hcb, Nat.cast_zero, mul_zero]
    · exfalso
      obtain ⟨h_le, h_anti⟩ := chainBinom_pos_mono hcb
      have h0_eq : Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons (α := fun _ ↦ ℕ) i g') i_last 0 = i := by
        simp [Fin.snoc]
      have hlast_le : i_last ≤ d - 1 := by
        have h0_le_last := h_anti 0 (Fin.last (k + 1)) (Fin.zero_le _)
        have hlast_eq : Fin.snoc (α := fun _ ↦ ℕ)
            (Fin.cons (α := fun _ ↦ ℕ) i g') i_last (Fin.last (k + 1)) = i_last := by
          simp [Fin.snoc]
        rw [h0_eq, hlast_eq] at h0_le_last
        omega
      have hsum_le : ∑ j, Fin.cons i g' j ≤ (k + 1) * (d - 1) := by
        rw [Fin.sum_univ_succ]
        have hg'_le : ∀ j : Fin k, g' j ≤ d - 1 := fun j ↦ by
          have h0_le_j := h_anti 0 j.castSucc.succ (Fin.zero_le _)
          have hj_eq : Fin.snoc (α := fun _ ↦ ℕ)
              (Fin.cons (α := fun _ ↦ ℕ) i g') i_last j.castSucc.succ = g' j := by
            rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]
          rw [h0_eq, hj_eq] at h0_le_j
          omega
        have hsum_g' : ∑ j : Fin k, g' j ≤ k * (d - 1) := by
          calc ∑ j : Fin k, g' j ≤ ∑ _j : Fin k, (d - 1) := Finset.sum_le_sum fun j _ ↦ hg'_le j
            _ = k * (d - 1) := by simp [Finset.sum_const]
        simp only [Fin.cons_zero, Fin.cons_succ]
        nlinarith
      have hk2_eq : (k + 2) * (d - 1) = (k + 1) * (d - 1) + (d - 1) := by ring
      have hcontra : d ≤ i_last := by
        have := hi_last.1
        omega
      omega
  rw [hzero, zero_add, iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
  refine Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr ?_ fun i_last _ ↦ ?_
  · have hsum_cons : ∑ j, Fin.cons d g' j = d + ∑ j, g' j := by
      simp [Fin.sum_univ_succ]
    rw [hsum_cons, Nat.sub_add_eq]
  · have hsum_cons_int : ∑ j, ((Fin.cons (α := fun _ ↦ ℕ) d g' j : ℕ) : ℤ) =
        (d : ℤ) + ∑ j, (g' j : ℤ) := by
      simp [Fin.sum_univ_succ]
    have hMd : ((M - d : ℕ) : ℤ) = (M : ℤ) - (d : ℤ) := by exact_mod_cast Int.ofNat_sub hdM
    rw [hsum_cons_int, hMd, chainBinom_snoc_cons, Nat.choose_self, one_mul]
    ring_nf

private lemma sum_tail_chainBinom_compl (k d : ℕ) (hd : 1 ≤ d) :
    iteratedSumIcc d k (fun g ↦
      ∑ i_last ∈ Finset.Icc ((k + 1) * (d - 1) - ∑ j, g j) d,
        (chainBinom d (Fin.snoc g i_last) : ℤ)) =
      (((d + k + 1).choose d : ℕ) : ℤ) := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hprop := sum_chainBinom_simplex_eq_choose d (k + 1) hk1
  have hk_sub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
  rw [hk_sub, ← add_assoc] at hprop
  rw [← hprop, iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
  have hLHS :
      ∑ g ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
        ∑ i_last ∈ Finset.Icc ((k + 1) * (d - 1) - ∑ j, g j) d,
          (chainBinom d (Fin.snoc g i_last) : ℤ) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
        ∑ j_last ∈ (Finset.Icc 0 d).filter (fun j_last ↦ j_last < k + 2 - ∑ j, y j),
          ((d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) : ℕ) : ℤ) := by
    calc ∑ g ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
          ∑ i_last ∈ Finset.Icc ((k + 1) * (d - 1) - ∑ j, g j) d,
            (chainBinom d (Fin.snoc g i_last) : ℤ)
        = ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
            ∑ i_last ∈ Finset.Icc ((k + 1) * (d - 1) - ∑ j, (d - y j)) d,
              (chainBinom d (Fin.snoc (fun j ↦ d - y j) i_last) : ℤ) := by
          refine Finset.sum_bij (fun g _ j ↦ d - g j) ?_ ?_ ?_ ?_
          · intro g hg
            rw [Fintype.mem_piFinset] at hg ⊢
            intro j
            exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le d (g j)⟩
          · intro g₁ hg₁ g₂ hg₂ h
            rw [Fintype.mem_piFinset] at hg₁ hg₂
            ext j
            have h1 := (Finset.mem_Icc.mp (hg₁ j)).2
            have h2 := (Finset.mem_Icc.mp (hg₂ j)).2
            have hj := congrFun h j
            omega
          · intro y hy
            rw [Fintype.mem_piFinset] at hy
            refine ⟨fun j ↦ d - y j, ?_, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro j; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le d (y j)⟩
            · ext j
              have hj := (Finset.mem_Icc.mp (hy j)).2
              dsimp only
              omega
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            have hrev : (fun j ↦ d - (d - g j)) = g := funext fun j ↦ by
              have hj := (Finset.mem_Icc.mp (hg j)).2
              omega
            rw [hrev]
      _ = ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
            ∑ j_last ∈ (Finset.Icc 0 d).filter (fun j_last ↦ j_last < k + 2 - ∑ j, y j),
              ((d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [Fintype.mem_piFinset] at hy
          have hy_le : ∀ j : Fin k, y j ≤ d := fun j ↦ (Finset.mem_Icc.mp (hy j)).2
          have hsum_compl : ∑ j : Fin k, (d - y j) = k * d - ∑ j : Fin k, y j := by
            have hterm : ∑ j : Fin k, ((d - y j) + y j) = ∑ _j : Fin k, d :=
              Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hy_le j)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hterm
            omega
          have hsum_y_le : ∑ j : Fin k, y j ≤ k * d := by
            calc ∑ j : Fin k, y j ≤ ∑ _j : Fin k, d := Finset.sum_le_sum fun j _ ↦ hy_le j
              _ = k * d := by simp [Finset.sum_const]
          have h1d : (k + 1) * (d - 1) + (k + 1) = (k + 1) * d := by
            have := Nat.sub_add_cancel hd
            nlinarith
          have hmul_kd : (k + 1) * d = k * d + d := by ring
          refine Finset.sum_bij (fun i _ ↦ d - i) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.zero_le _, Nat.sub_le d i⟩, ?_⟩
            have hi1 := hi.1
            have hi2 := hi.2
            omega
          · intro i₁ hi₁ i₂ hi₂ h
            rw [Finset.mem_Icc] at hi₁ hi₂
            omega
          · intro j hj
            rw [Finset.mem_filter, Finset.mem_Icc] at hj
            have hj_le : j ≤ d := hj.1.2
            have hj_lt : j < k + 2 - ∑ j', y j' := hj.2
            refine ⟨d - j, Finset.mem_Icc.mpr ⟨?_, Nat.sub_le d j⟩, by omega⟩
            omega
          · intro i hi
            rw [Finset.mem_Icc] at hi
            let x : Fin (k + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) y (d - i)
            have hx_snoc : Fin.snoc (fun j ↦ d - y j) i = fun l ↦ d - x l := by
              ext l
              refine Fin.lastCases ?_ ?_ l
              · simp [x, Nat.sub_sub_self hi.2]
              · intro j'; simp [x]
            have hx_le : ∀ l, x l ≤ d := fun l ↦ by
              dsimp only [x]
              refine Fin.lastCases ?_ ?_ l
              · simp
              · intro j'; simp [hy_le j']
            have hx_rev : (fun l ↦ x l.rev) = Fin.cons (d - i) (fun l ↦ y l.rev) := by
              ext l
              refine Fin.cases ?_ ?_ l
              · simp [x]
              · intro l'; simp [x, Fin.rev_succ]
            rw [hx_snoc, chainBinom_compl_eq_rev d x hx_le, hx_rev, chainBinom_cons,
              Nat.choose_symm hi.2]
  rw [hLHS]
  have hsig1 :
      ∑ y ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d),
        ∑ j_last ∈ (Finset.Icc 0 d).filter (fun j_last ↦ j_last < k + 2 - ∑ j, y j),
          ((d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) : ℕ) : ℤ) =
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d)).sigma
          (fun y ↦ (Finset.Icc 0 d).filter (fun j_last ↦ j_last < k + 2 - ∑ j, y j)),
          ((d.choose p.2 * chainBinom p.2 (fun l ↦ p.1 l.rev) : ℕ) : ℤ) :=
    Finset.sum_sigma' (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 d))
      (fun y ↦ (Finset.Icc 0 d).filter (fun j_last ↦ j_last < k + 2 - ∑ j, y j))
      (fun y j_last ↦ ((d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) : ℕ) : ℤ))
  have hsig2 :
      ∑ g ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (k + 1)),
        ∑ i_last ∈ Finset.range (k + 2 - ∑ j, g j),
          ((d.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ) =
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (k + 1))).sigma
          (fun g ↦ Finset.range (k + 2 - ∑ j, g j)),
          ((d.choose p.2 * chainBinom p.2 (fun j ↦ p.1 j.rev) : ℕ) : ℤ) :=
    Finset.sum_sigma' (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (k + 1)))
      (fun g ↦ Finset.range (k + 2 - ∑ j, g j))
      (fun g i_last ↦ ((d.choose i_last * chainBinom i_last (fun j ↦ g j.rev) : ℕ) : ℤ))
  rw [hsig1, hsig2]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨y, j_last⟩ hp hnz
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range]
    dsimp only at hp ⊢
    have hp_nz : d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) ≠ 0 := by
      exact_mod_cast hnz
    have hy_le_j : ∀ l : Fin k, y l ≤ j_last := fun l ↦ by
      have hcb := (chainBinom_pos_mono (right_ne_zero_of_mul hp_nz)).1 l.rev
      simpa using hcb
    have hlt_j : j_last < k + 2 - ∑ j, y j := hp.2.2
    have hsum_le : ∑ l : Fin k, y l ≤ k + 1 := by omega
    refine ⟨fun l ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hlt_j⟩
    have hle_sum : y l ≤ ∑ j, y j :=
      Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
    omega
  · rintro ⟨y₁, j₁⟩ _ _ ⟨y₂, j₂⟩ _ _ h
    exact h
  · rintro ⟨y, j_last⟩ hp hnz
    rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range] at hp
    have hp_nz : d.choose j_last * chainBinom j_last (fun l ↦ y l.rev) ≠ 0 := by
      exact_mod_cast hnz
    have hj_le_d : j_last ≤ d := by
      by_contra hlt
      exact (left_ne_zero_of_mul hp_nz) (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
    have hy_le_j : ∀ l : Fin k, y l ≤ j_last := fun l ↦ by
      have hcb := (chainBinom_pos_mono (right_ne_zero_of_mul hp_nz)).1 l.rev
      simpa using hcb
    refine ⟨⟨y, j_last⟩, ?_, hnz, rfl⟩
    rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun l ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hy_le_j l).trans hj_le_d⟩,
      ⟨⟨Nat.zero_le _, hj_le_d⟩, hp.2⟩⟩
  · intro _ _ _; rfl

private lemma sum_tail_chainBinom_step (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    iteratedSumIcc d (n - 2) (fun g ↦
      ∑ i_last ∈ Finset.Icc ((n - 1) * (d - 1) + 1 - ∑ j, g j) d,
        (chainBinom d (Fin.snoc g i_last) : ℤ)) =
      (((d + n - 2).choose d : ℕ) : ℤ) := by
  rcases eq_or_ne n 2 with rfl | hn2
  · have h_sub : (2 - 2 : ℕ) = 0 := by omega
    have hd_eq : (2 - 1) * (d - 1) + 1 = d := by omega
    have h_lhs :
        iteratedSumIcc d (2 - 2) (fun g ↦
          ∑ i_last ∈ Finset.Icc ((2 - 1) * (d - 1) + 1 - ∑ j, g j) d,
            (chainBinom d (Fin.snoc g i_last) : ℤ)) =
          (d.choose d : ℤ) := by
      rw [h_sub, iteratedSumIcc_zero]
      simp only [Fintype.sum_empty, tsub_zero, hd_eq, Finset.Icc_self,
        Finset.sum_singleton, chainBinom_snoc_zero]
    have h2 : d + 2 - 2 = d := by omega
    rw [h_lhs, h2, Nat.choose_self]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hk2 : k + 3 - 2 = k + 1 := by omega
    have hk1 : k + 3 - 1 = k + 2 := by omega
    rw [hk2, hk1]
    have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hdrop := sum_tail_chainBinom_drop_first d k ((k + 2) * (d - 1) + 1) hd (by nlinarith)
      le_rfl (fun _ ↦ 1)
    simp only [one_mul] at hdrop
    rw [hdrop]
    have hsub : (k + 2) * (d - 1) + 1 - d = (k + 1) * (d - 1) := by
      have : (k + 2) * (d - 1) + 1 = (k + 1) * (d - 1) + d := by nlinarith
      omega
    have hk3 : d + (k + 3) - 2 = d + k + 1 := by omega
    rw [hsub, sum_tail_chainBinom_compl k d hd, hk3]

/-- Closed form for the tail weighted chain-binomial sum: for $n \ge 2$ and
$(n-1)(d-1)+1 \le r \le (n-1)d$,
`tailWeightedChainBinom n d r = -((n * d - r).choose (d + 1))`. -/
theorem sum_tail_weighted_chainBinom_eq (n d r : ℕ) (hn : 2 ≤ n)
    (hlo : ((n : ℤ) - 1) * ((d : ℤ) - 1) + 1 ≤ (r : ℤ)) (hhi : r ≤ (n - 1) * d) :
    tailWeightedChainBinom n d r = -(((n * d - r).choose (d + 1) : ℕ) : ℤ) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hr0 : r = 0 := by omega
    subst hr0
    simp [tailWeightedChainBinom, iteratedSumIcc_eq_sum_piFinset]
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · have hlo' : (d : ℤ) ≤ r := by norm_num at hlo; linarith
      have hhi' : r ≤ d := by simpa using hhi
      have hr_eq : r = d := by omega
      rw [hr_eq]
      have h2d : (1 + 1) * d - d = d := by omega
      rw [h2d, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d)]
      simp [tailWeightedChainBinom]
    · have hn2 : 2 ≤ n := by omega
      have hn_sub : (n - 1) + 1 = n := by omega
      have hlo_nat : n * (d - 1) + 1 ≤ r := by
        have hcast_d : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        have hlo_int : ((n * (d - 1) + 1 : ℕ) : ℤ) ≤ (r : ℤ) := by
          push_cast
          rw [hcast_d]
          push_cast at hlo
          linarith
        exact_mod_cast hlo_int
      have hd_le_r : d ≤ r := by nlinarith
      have hkey : tailWeightedChainBinom (n + 1) d r = tailWeightedChainBinom n d (r - d) := by
        unfold tailWeightedChainBinom
        have hm1 : n + 1 - 2 = (n - 2) + 1 := by omega
        have hm2 : (n - 2) + 2 = n := by omega
        rw [hm1]
        exact sum_tail_chainBinom_drop_first d (n - 2) r hd hd_le_r
          (by rw [hm2]; exact hlo_nat) id
      rw [hkey]
      have hmul_nd : (n + 1 - 1) * d = (n - 1) * d + d := by
        rw [Nat.add_sub_cancel]
        zify [show 1 ≤ n by omega]
        ring
      have hmul_nd1 : n * (d - 1) = (n - 1) * (d - 1) + (d - 1) := by
        zify [show 1 ≤ n by omega, hd]
        ring
      by_cases hgt : (n - 1) * (d - 1) + 1 ≤ r - d
      · have ih_val := ih (r - d) hn2 (by
          have hcast_n : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          have hcast_d : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [← hcast_n, ← hcast_d]
          exact_mod_cast hgt) (by omega)
        rw [ih_val]
        have hnd : (n + 1) * d - r = n * d - (r - d) := by
          have : (n + 1) * d = n * d + d := by ring
          omega
        rw [hnd]
      · have hsplit_mul : n * (d - 1) + 1 = (n - 1) * (d - 1) + d := by
          zify [show 1 ≤ n by omega, hd]; ring
        have hr_eq : r = n * (d - 1) + 1 := by omega
        have hrd_eq : r - d = (n - 1) * (d - 1) := by omega
        rw [hrd_eq]
        let r' := (n - 1) * (d - 1)
        have hshift :
            tailWeightedChainBinom n d r' =
              tailWeightedChainBinom n d (r' + 1) -
                iteratedSumIcc d (n - 2) (fun g ↦
                  ∑ i_last ∈ Finset.Icc (r' + 1 - ∑ j, g j) d,
                    (chainBinom d (Fin.snoc g i_last) : ℤ)) := by
          unfold tailWeightedChainBinom
          rw [← iteratedSumIcc_sub]
          rw [iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          by_cases hle : ∑ j, g j ≤ r'
          · have hsub1 : r' + 1 - ∑ j, g j = (r' - ∑ j, g j) + 1 := by omega
            have hcoef :
                ∑ i_last ∈ Finset.Icc (r' - ∑ j, g j) d,
                  ((r' : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
                    (chainBinom d (Fin.snoc g i_last) : ℤ) =
                ∑ i_last ∈ Finset.Icc (r' + 1 - ∑ j, g j) d,
                  ((r' : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
                    (chainBinom d (Fin.snoc g i_last) : ℤ) := by
              rw [hsub1]
              have hM_cast : ((r' - ∑ j, g j : ℕ) : ℤ) = (r' : ℤ) - ∑ j, (g j : ℤ) := by
                have := Int.ofNat_sub hle
                push_cast [Nat.cast_sum] at this
                exact this
              simpa [hM_cast] using sum_icc_tail_shift_zero (r' - ∑ j, g j) d
                (fun i ↦ (chainBinom d (Fin.snoc g i) : ℤ))
            rw [hcoef, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i_last _ ↦ ?_
            push_cast
            ring
          · have hz1 : r' - ∑ j, g j = 0 := by omega
            have hz2 : r' + 1 - ∑ j, g j = 0 := by omega
            rw [hz1, hz2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i_last _ ↦ ?_
            push_cast
            ring
        rw [hshift]
        have hlo' : ((n : ℤ) - 1) * ((d : ℤ) - 1) + 1 ≤ ((r' + 1 : ℕ) : ℤ) := by
          have hcast_n : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
          have hcast_d : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [← hcast_n, ← hcast_d]
          exact_mod_cast le_refl (r' + 1)
        have hhi' : r' + 1 ≤ (n - 1) * d := by
          have h1 : 1 ≤ n - 1 := by omega
          have hmul : (n - 1) * d = (n - 1) * (d - 1) + (n - 1) := by
            zify [show 1 ≤ n by omega, hd]; ring
          dsimp [r']
          omega
        have ih_val := ih (r' + 1) hn2 hlo' hhi'
        have hstep := sum_tail_chainBinom_step n d hn2 hd
        rw [ih_val]
        change -(((n * d - (r' + 1)).choose (d + 1) : ℕ) : ℤ) -
            iteratedSumIcc d (n - 2) (fun g ↦
              ∑ i_last ∈ Finset.Icc ((n - 1) * (d - 1) + 1 - ∑ j, g j) d,
                (chainBinom d (Fin.snoc g i_last) : ℤ)) =
          -((((n + 1) * d - r).choose (d + 1) : ℕ) : ℤ)
        rw [hstep]
        have hm1 : n * d - (r' + 1) = d + n - 2 := by
          have hnd_eq : n * d = r' + (d + n - 1) := by
            dsimp [r']
            zify [show 1 ≤ n by omega, hd, show 1 ≤ d + n by omega]; ring
          omega
        have hm2 : (n + 1) * d - r = d + n - 1 := by
          have hnd_eq : (n + 1) * d = r + (d + n - 1) := by
            rw [hr_eq]
            zify [show 1 ≤ n by omega, hd, show 1 ≤ d + n by omega]; ring
          omega
        have hm3 : d + n - 1 = (d + n - 2) + 1 := by omega
        rw [hm1, hm2, hm3, Nat.choose_succ_succ (d + n - 2) d]
        push_cast
        ring

/-- Exact decomposition of the simplex weighted binomial sum as the difference between the full
cube weighted sum and the tail weighted sum. -/
theorem simplex_weighted_chainBinom_eq_sub (n d r : ℕ) (hn : 2 ≤ n) :
    (simplexSumNat r (n - 1) (fun x ↦ (r - ∑ j, x j) * chainBinom d x) : ℤ) =
      iteratedSumIcc d (n - 1) (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) -
        tailWeightedChainBinom n d r := by
  have h1 : 1 ≤ n - 1 := by omega
  have hn_cast : n - 1 = (n - 2) + 1 := by omega
  rw [simplexSumNat_eq_sum_filter h1]
  unfold tailWeightedChainBinom
  rw [eq_sub_iff_add_eq]
  have hcube :
      iteratedSumIcc d (n - 1) (fun x ↦ ((r : ℤ) - ∑ j, (x j : ℤ)) * (chainBinom d x : ℤ)) =
      iteratedSumIcc d (n - 2) (fun g ↦
        ∑ i_last ∈ Finset.Icc 0 d,
          ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
            (chainBinom d (Fin.snoc g i_last) : ℤ)) := by
    rw [iteratedSumIcc_eq_sum_piFinset, iteratedSumIcc_eq_sum_piFinset]
    have hsig :
        ∑ g ∈ Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d),
          ∑ i_last ∈ Finset.Icc 0 d,
            ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
              (chainBinom d (Fin.snoc g i_last) : ℤ) =
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d)).sigma
            (fun _ ↦ Finset.Icc 0 d),
            ((r : ℤ) - ∑ j, (p.1 j : ℤ) - (p.2 : ℤ)) *
              (chainBinom d (Fin.snoc p.1 p.2) : ℤ) :=
      Finset.sum_sigma' (Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d))
        (fun _ ↦ Finset.Icc 0 d)
        (fun g i_last ↦ ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
          (chainBinom d (Fin.snoc g i_last) : ℤ))
    rw [hsig]
    refine Finset.sum_bij (fun x _ ↦ ⟨fun j ↦ x ⟨j.1, by omega⟩, x ⟨n - 2, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      rw [Finset.mem_sigma, Fintype.mem_piFinset]
      exact ⟨fun j ↦ hx _, hx _⟩
    · intro x₁ _ x₂ _ h
      have h1' : (fun j : Fin (n - 2) ↦ x₁ ⟨j.1, by omega⟩) =
          fun j : Fin (n - 2) ↦ x₂ ⟨j.1, by omega⟩ := congrArg Sigma.fst h
      have h2' : x₁ ⟨n - 2, by omega⟩ = x₂ ⟨n - 2, by omega⟩ := by
        simpa using congrArg Sigma.snd h
      ext l
      have hl_lt : (l : ℕ) < n - 1 := l.isLt
      by_cases hl : l.1 < n - 2
      · exact congrFun h1' ⟨l.1, hl⟩
      · have hln : ¬ (l : ℕ) < n - 2 := hl
        have hl_eq : l = ⟨n - 2, by omega⟩ := Fin.ext (show (l : ℕ) = n - 2 by omega)
        exact hl_eq ▸ h2'
    · intro ⟨g, i_last⟩ hp
      rw [Finset.mem_sigma, Fintype.mem_piFinset] at hp
      refine ⟨fun l ↦ Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩,
        ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro l
        have hl_lt : (l : ℕ) < n - 1 := l.isLt
        by_cases hl : l.1 < n - 2
        · simpa [Fin.snoc, hl] using hp.1 ⟨l.1, hl⟩
        · have hln : ¬ (l : ℕ) < n - 2 := hl
          have hll : (⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩ : Fin ((n - 2) + 1)) =
              Fin.last (n - 2) :=
            Fin.ext (show (l : ℕ) = (Fin.last (n - 2) : ℕ) by rw [Fin.val_last]; omega)
          simp [hll, hp.2]
      · ext
        · simp [Fin.snoc]
        · simp [Fin.snoc]
    · intro x _
      have hsnoc : Fin.snoc (fun j : Fin (n - 2) ↦ x ⟨j.1, by omega⟩) (x ⟨n - 2, by omega⟩) =
          fun l : Fin ((n - 2) + 1) ↦ x ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast.symm⟩ := by
        ext l
        refine Fin.lastCases ?_ ?_ l <;> simp [Fin.snoc]
      have hsum : ∑ j : Fin (n - 1), (x j : ℤ) =
          (∑ j : Fin (n - 2), (x ⟨j.1, by omega⟩ : ℤ)) + (x ⟨n - 2, by omega⟩ : ℤ) := by
        have h' : (∑ j : Fin (n - 1), (x j : ℤ)) =
            ∑ l : Fin ((n - 2) + 1), (x ⟨l.1, by omega⟩ : ℤ) := by
          refine Fintype.sum_equiv (finCongr hn_cast) _ _ fun j ↦ rfl
        rw [h', Fin.sum_univ_castSucc]
        rfl
      have hcb : (chainBinom d x : ℤ) =
          (chainBinom d (Fin.snoc (fun j : Fin (n - 2) ↦ x ⟨j.1, by omega⟩)
            (x ⟨n - 2, by omega⟩)) : ℤ) := by
        congr 1
        exact chainBinom_cast_succ d hn_cast x _ _ hsnoc
      rw [hsum, hcb]
      ring
  rw [hcube]
  have hlhs_eq :
      (∑ x ∈ (Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.range r)).filter
        (fun x ↦ ∑ j, x j < r), (((r - ∑ j, x j) * chainBinom d x : ℕ) : ℤ)) =
      iteratedSumIcc d (n - 2) (fun g ↦
        ∑ i_last ∈ (Finset.Icc 0 d).filter (fun i_last ↦ i_last < r - ∑ j, g j),
          ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
            (chainBinom d (Fin.snoc g i_last) : ℤ)) := by
    rw [iteratedSumIcc_eq_sum_piFinset]
    have hsig :
        ∑ g ∈ Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d),
          ∑ i_last ∈ (Finset.Icc 0 d).filter (fun i_last ↦ i_last < r - ∑ j, g j),
            ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
              (chainBinom d (Fin.snoc g i_last) : ℤ) =
        ∑ p ∈ (Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d)).sigma
            (fun g ↦ (Finset.Icc 0 d).filter (fun i_last ↦ i_last < r - ∑ j, g j)),
            ((r : ℤ) - ∑ j, (p.1 j : ℤ) - (p.2 : ℤ)) *
              (chainBinom d (Fin.snoc p.1 p.2) : ℤ) :=
      Finset.sum_sigma' (Fintype.piFinset (fun _ : Fin (n - 2) ↦ Finset.Icc 0 d))
        (fun g ↦ (Finset.Icc 0 d).filter (fun i_last ↦ i_last < r - ∑ j, g j))
        (fun g i_last ↦ ((r : ℤ) - ∑ j, (g j : ℤ) - (i_last : ℤ)) *
          (chainBinom d (Fin.snoc g i_last) : ℤ))
    rw [hsig]
    refine Finset.sum_bij_ne_zero
      (fun x _ _ ↦ ⟨fun j ↦ x ⟨j.1, by omega⟩, x ⟨n - 2, by omega⟩⟩) ?_ ?_ ?_ ?_
    · intro x hx hnz
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
      have hx_nz : (r - ∑ j, x j) * chainBinom d x ≠ 0 := by exact_mod_cast hnz
      have hx_le := (chainBinom_pos_mono (right_ne_zero_of_mul hx_nz)).1
      have hsum_x : ∑ j : Fin (n - 1), x j =
          (∑ j : Fin (n - 2), x ⟨j.1, by omega⟩) + x ⟨n - 2, by omega⟩ := by
        have h' : (∑ j : Fin (n - 1), x j) = ∑ l : Fin ((n - 2) + 1), x ⟨l.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hn_cast) _ _ fun _ ↦ rfl
        rw [h', Fin.sum_univ_castSucc]
        rfl
      have hlt_x : ∑ j, x j < r := hx.2
      dsimp only
      refine ⟨fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hx_le _⟩,
        ⟨⟨Nat.zero_le _, hx_le _⟩, ?_⟩⟩
      omega
    · intro x₁ _ _ x₂ _ _ h
      have h1' : (fun j : Fin (n - 2) ↦ x₁ ⟨j.1, by omega⟩) =
          fun j : Fin (n - 2) ↦ x₂ ⟨j.1, by omega⟩ := congrArg Sigma.fst h
      have h2' : x₁ ⟨n - 2, by omega⟩ = x₂ ⟨n - 2, by omega⟩ := by
        simpa using congrArg Sigma.snd h
      ext l
      have hl_lt : (l : ℕ) < n - 1 := l.isLt
      by_cases hl : l.1 < n - 2
      · exact congrFun h1' ⟨l.1, hl⟩
      · have hln : ¬ (l : ℕ) < n - 2 := hl
        have hl_eq : l = ⟨n - 2, by omega⟩ := Fin.ext (show (l : ℕ) = n - 2 by omega)
        exact hl_eq ▸ h2'
    · rintro ⟨g, i_last⟩ hp hnz
      rw [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc] at hp
      dsimp only at hp hnz
      have hlt : i_last < r - ∑ j, g j := hp.2.2
      refine ⟨fun l ↦ Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩,
        ?_, ?_, ?_⟩
      · rw [Finset.mem_filter, Fintype.mem_piFinset]
        have hsum_snoc : ∑ l : Fin (n - 1),
              Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩ =
            (∑ j : Fin (n - 2), g j) + i_last := by
          have h' : (∑ l : Fin (n - 1),
                Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩) =
              ∑ l : Fin ((n - 2) + 1), Fin.snoc g i_last l :=
            Fintype.sum_equiv (finCongr hn_cast) _ _ fun _ ↦ rfl
          rw [h', Fin.sum_univ_castSucc]; simp [Fin.snoc]
        refine ⟨fun l ↦ Finset.mem_range.mpr ?_, by rw [hsum_snoc]; omega⟩
        have hl_lt : (l : ℕ) < n - 1 := l.isLt
        by_cases hl : l.1 < n - 2
        · have hgl : g ⟨l.1, hl⟩ ≤ ∑ j, g j :=
            Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (⟨l.1, hl⟩ : Fin (n - 2)))
          simpa [Fin.snoc, hl] using show g ⟨l.1, hl⟩ < r by omega
        · have hln : ¬ (l : ℕ) < n - 2 := hl
          have hll : (⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩ : Fin ((n - 2) + 1)) =
              Fin.last (n - 2) :=
            Fin.ext (show (l : ℕ) = (Fin.last (n - 2) : ℕ) by rw [Fin.val_last]; omega)
          simp [hll]; omega
      · intro hbad
        apply hnz
        have hcb_z : ((r - (∑ j, g j + i_last)) * chainBinom d (Fin.snoc g i_last)) = 0 := by
          have h0 : ((r - ∑ l : Fin (n - 1),
                Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩) *
              chainBinom d (fun l ↦
                Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩)) = 0 := by
            exact_mod_cast hbad
          have hsum_snoc : ∑ l : Fin (n - 1),
                Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩ =
              (∑ j : Fin (n - 2), g j) + i_last := by
            have h' : (∑ l : Fin (n - 1),
                  Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩) =
                ∑ l : Fin ((n - 2) + 1), Fin.snoc g i_last l :=
              Fintype.sum_equiv (finCongr hn_cast) _ _ fun _ ↦ rfl
            rw [h', Fin.sum_univ_castSucc]; simp [Fin.snoc]
          have hcb_eq : chainBinom d (fun l : Fin (n - 1) ↦
                Fin.snoc (α := fun _ ↦ ℕ) g i_last ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast⟩) =
              chainBinom d (Fin.snoc g i_last) :=
            chainBinom_cast_succ d hn_cast _ g i_last (funext fun l ↦ rfl)
          rwa [hsum_snoc, hcb_eq] at h0
        have hpos : r - (∑ j, g j + i_last) ≠ 0 := by omega
        have hcb0 : chainBinom d (Fin.snoc g i_last) = 0 :=
          (mul_eq_zero.mp hcb_z).resolve_left hpos
        rw [hcb0]; simp
      · ext
        · simp [Fin.snoc]
        · simp [Fin.snoc]
    · intro x hx _
      rw [Finset.mem_filter] at hx
      have hsum_x : ∑ j : Fin (n - 1), x j =
          (∑ j : Fin (n - 2), x ⟨j.1, by omega⟩) + x ⟨n - 2, by omega⟩ := by
        have h' : (∑ j : Fin (n - 1), x j) = ∑ l : Fin ((n - 2) + 1), x ⟨l.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr hn_cast) _ _ fun _ ↦ rfl
        rw [h', Fin.sum_univ_castSucc]
        rfl
      have hsub_cast : ((r - ∑ j, x j : ℕ) : ℤ) =
          (r : ℤ) - ∑ j : Fin (n - 2), (x ⟨j.1, by omega⟩ : ℤ) - (x ⟨n - 2, by omega⟩ : ℤ) := by
        rw [Int.ofNat_sub hx.2.le, hsum_x]
        push_cast [Nat.cast_sum]
        ring
      have hsnoc : Fin.snoc (fun j : Fin (n - 2) ↦ x ⟨j.1, by omega⟩) (x ⟨n - 2, by omega⟩) =
          fun l : Fin ((n - 2) + 1) ↦ x ⟨l.1, lt_of_lt_of_eq l.isLt hn_cast.symm⟩ := by
        ext l
        refine Fin.lastCases ?_ ?_ l <;> simp [Fin.snoc]
      have hcb : (chainBinom d x : ℤ) =
          (chainBinom d (Fin.snoc (fun j : Fin (n - 2) ↦ x ⟨j.1, by omega⟩)
            (x ⟨n - 2, by omega⟩)) : ℤ) := by
        congr 1
        exact chainBinom_cast_succ d hn_cast x _ _ hsnoc
      push_cast
      rw [hsub_cast, hcb]
  rw [Nat.cast_sum, hlhs_eq, ← iteratedSumIcc_add, iteratedSumIcc_eq_sum_piFinset,
    iteratedSumIcc_eq_sum_piFinset]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter, Finset.mem_Icc] at hi1
    rw [Finset.mem_Icc] at hi2
    omega

end Papers.arxiv_2403_05927
