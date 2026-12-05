module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "A refinement of the
   multinomial distribution with application", arXiv:2409.05788,
   https://arxiv.org/abs/2409.05788, DOI: https://doi.org/10.1007/978-3-031-69706-7_9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak Compositions, $q$-Multinomial Coefficients, and Farsi's Noncommutative Theorem

This module formalizes the combinatorial and $q$-algebraic foundations of Andrew V. Sills,
*A Refinement of the Multinomial Distribution with Application* (`arXiv:2409.05788`), covering
Section 1 (weak $k$-compositions of $n$, the inversion bound $\sum_{i < j} y_i y_j$, and the
Gaussian $q$-multinomial coefficient) and Section 2.3 (Farsi's noncommutative $q$-multinomial
theorem).

## Main declarations

* `Papers.arxiv_2409_05788.weakCompFinset`: the finset $\mathscr{C}_k(n)$ of weak
  $k$-compositions of $n$ on `Fin k → ℕ`.
* `Papers.arxiv_2409_05788.card_weakCompFinset`: cardinality
  $\#\mathscr{C}_k(n) = \binom{n + k - 1}{k - 1}$ for $k \ge 1$.
* `Papers.arxiv_2409_05788.maxInversions`: the maximum inversion count
  $\sum_{1 \le i < j \le k} y_i y_j$ for a composition $y$.
* `Papers.arxiv_2409_05788.maxInversions_le_mul_sq_div`: uniform upper bound
  $\sum_{i < j} y_i y_j \le \lfloor (k - 1) n^2 / (2 k) \rfloor$.
* `Papers.arxiv_2409_05788.qMultinomial`: the Gaussian $q$-multinomial coefficient over a
  commutative semiring.
* `Papers.arxiv_2409_05788.qMultinomial_mul_prod_qPochhammer`: the $q$-Pochhammer product
  identity $\binom{n}{y_1,\dots,y_k}_q \prod_r (q;q)_{y_r} = (q;q)_n$.
* `Papers.arxiv_2409_05788.polyQMultinomial`: the polynomial $q$-multinomial coefficient in
  $R[X]$, with monicity and degree $\sum_{i < j} y_i y_j$.
* `Papers.arxiv_2409_05788.farsi_qMultinomial_pow`: Farsi's noncommutative $q$-multinomial
  theorem $(x_1 + \cdots + x_k)^n = \sum_{y \in \mathscr{C}_k(n)} \binom{n}{y}_q
  x_1^{y_1} \cdots x_k^{y_k}$.

## Source correspondence

* Section 1, weak composition count (line 115): `card_weakCompFinset`,
  `card_weakCompFinset_three_three`.
* Section 1, Eq. `\eqref{qmc}` and degree bound (lines 126–133): `qMultinomial`,
  `qMultinomial_mul_prod_qPochhammer`, `qMultinomial_eq_div_qPochhammer`, `qMultinomial_one`,
  `polyQMultinomial`, `monic_polyQMultinomial`, `natDegree_polyQMultinomial`.
* Section 2, Remark 2.1 (lines 240–247): `maxInversions_le_mul_sq_div`.
* Section 2.3, Eqs. `\eqref{qcommute}` and `\eqref{qMT}` (lines 321–327):
  `farsi_qMultinomial_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_05788

open scoped Finset Polynomial

section Compositions

/-- The finset of weak $k$-compositions of $n$, consisting of $k$-tuples of natural numbers
summing to $n$. -/
def weakCompFinset (k n : ℕ) : Finset (Fin k → ℕ) :=
  Finset.piAntidiag Finset.univ n

/-- Definitional expansion of `weakCompFinset k n`. -/
theorem weakCompFinset_def (k n : ℕ) :
    weakCompFinset k n = Finset.piAntidiag Finset.univ n := rfl

/-- Membership characterization of `weakCompFinset k n`. -/
@[simp, grind =]
theorem mem_weakCompFinset_iff {k n : ℕ} {y : Fin k → ℕ} :
    y ∈ weakCompFinset k n ↔ ∑ i : Fin k, y i = n := by
  simp [weakCompFinset, Finset.mem_piAntidiag]

/-- Weak $k$-compositions of $0$ consist solely of the zero tuple. -/
@[simp]
theorem weakCompFinset_zero_right (k : ℕ) : weakCompFinset k 0 = {0} := by
  simp [weakCompFinset]

private def insertZeroHead {m : ℕ} (g : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cases 0 g

/-- The number of weak $k$-compositions of $n$ is $\binom{n + k - 1}{k - 1}$ for every
$k \ge 1$. -/
theorem card_weakCompFinset {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    #(weakCompFinset k n) = (n + k - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction m generalizing n with
  | zero =>
    have hsingle : weakCompFinset 1 n = {fun _ : Fin 1 ↦ n} := by
      ext y
      simp only [mem_weakCompFinset_iff, Fin.sum_univ_one, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
      rw [Subsingleton.elim i 0, h]
    rw [hsingle, Finset.card_singleton]
    simp
  | succ m ih =>
    have h0 : (0 : Fin (m + 2)) ∉ (Finset.univ.erase (0 : Fin (m + 2))) :=
      Finset.notMem_erase 0 Finset.univ
    have huniv : (Finset.univ.erase (0 : Fin (m + 2))).cons 0 h0 = Finset.univ := by
      ext i; simp
    have hcard : #(weakCompFinset (m + 2) n) =
        ∑ p ∈ Finset.antidiagonal n, #(weakCompFinset (m + 1) p.2) := by
      rw [weakCompFinset, ← huniv, Finset.piAntidiag_cons, Finset.card_disjiUnion]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.card_map]
      let emb : (Fin (m + 1) → ℕ) ↪ (Fin (m + 2) → ℕ) :=
        ⟨insertZeroHead, fun g₁ g₂ hg ↦ funext fun j ↦ congrFun hg j.succ⟩
      have heq : Finset.piAntidiag (Finset.univ.erase (0 : Fin (m + 2))) p.2 =
          (weakCompFinset (m + 1) p.2).map emb := by
        ext f
        simp only [Finset.mem_piAntidiag, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
          Finset.mem_map, weakCompFinset]
        constructor
        · rintro ⟨hsum, hsupp⟩
          have hf0 : f 0 = 0 := by
            by_contra hne0
            exact hsupp 0 hne0 rfl
          refine ⟨fun j ↦ f j.succ, ?_, ?_⟩
          · refine ⟨?_, fun _ _ ↦ trivial⟩
            have hcons := Finset.sum_cons (f := f) h0
            rw [huniv, Fin.sum_univ_succ, hf0, zero_add, hsum, zero_add] at hcons
            exact hcons
          · ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact hf0.symm
            · rfl
        · rintro ⟨g, hsum, rfl⟩
          refine ⟨?_, fun i hi ↦ ?_⟩
          · have hcons := Finset.sum_cons (f := insertZeroHead g) h0
            rw [huniv, Fin.sum_univ_succ] at hcons
            have h0' : insertZeroHead g 0 = 0 := rfl
            have hs' : (∑ i : Fin (m + 1), insertZeroHead g i.succ) = p.2 := hsum.1
            rw [h0', hs', zero_add, zero_add] at hcons
            exact hcons.symm
          · by_cases hi0 : i = 0
            · subst hi0; exact absurd rfl hi
            · exact hi0
      rw [heq, Finset.card_map]
    rw [hcard, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦ #(weakCompFinset (m + 1) b)]
    simp_rw [ih]
    simp only [Nat.succ_sub_one, Nat.add_succ_sub_one]
    have hflip : ∑ k ∈ Finset.range (n + 1), (n - k + m).choose m =
        ∑ i ∈ Finset.range (n + 1), (i + m).choose m := by
      rw [← Finset.sum_range_reflect (fun k ↦ (k + m).choose m) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp
    rw [hflip, Nat.sum_range_add_choose, Nat.add_assoc]

/-- There are $10$ weak $3$-compositions of $3$. -/
theorem card_weakCompFinset_three_three : #(weakCompFinset 3 3) = 10 := by
  rw [card_weakCompFinset (by decide)]
  decide

/-- The set of strictly ordered index pairs `(i, j)` in `Fin k × Fin k` with `i < j`. -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2

/-- Membership characterization for `orderedPairs k`. -/
@[simp, grind =]
theorem mem_orderedPairs {k : ℕ} {p : Fin k × Fin k} :
    p ∈ orderedPairs k ↔ p.1 < p.2 := by
  simp [orderedPairs]

/-- The maximum number of inversions $\sum_{1 \le i < j \le k} y_i y_j$ among permutations of the
multiset $\{1^{y_1} 2^{y_2} \cdots k^{y_k}\}$. -/
def maxInversions {k : ℕ} (y : Fin k → ℕ) : ℕ :=
  ∑ p ∈ orderedPairs k, y p.1 * y p.2

/-- Explicit sum definition of `maxInversions`. -/
theorem maxInversions_def {k : ℕ} (y : Fin k → ℕ) :
    maxInversions y = ∑ p ∈ orderedPairs k, y p.1 * y p.2 := rfl

/-- Twice the maximum inversion count plus the sum of squared multiplicities equals the square
of the total length: $2 \sum_{i < j} y_i y_j + \sum_i y_i^2 = (\sum_i y_i)^2$. -/
theorem two_mul_maxInversions_add_sum_sq {k : ℕ} (y : Fin k → ℕ) :
    2 * maxInversions y + ∑ i : Fin k, y i ^ 2 = (∑ i : Fin k, y i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hsplit : (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)) =
      orderedPairs k ∪
        ((Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1) ∪
        ((Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 = p.2) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_orderedPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨fun _ ↦ Or.inl (Or.inl h), fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ Or.inl (Or.inr h), fun _ ↦ trivial⟩
  have hdisj₁ : Disjoint (orderedPairs k)
      ((Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h₁ h₂
    simp only [mem_orderedPairs] at h₁
    simp only [Finset.mem_filter] at h₂
    exact lt_asymm h₁ h₂.2
  have hdisj₂ : Disjoint
      (orderedPairs k ∪ ((Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 < p.1))
      ((Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h₁ h₂
    simp only [Finset.mem_filter] at h₂
    rcases Finset.mem_union.mp h₁ with h | h
    · simp only [mem_orderedPairs] at h; omega
    · simp only [Finset.mem_filter] at h; omega
  rw [hsplit, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
  have hswap : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.2 < p.1,
      y p.1 * y p.2) = maxInversions y := by
    rw [maxInversions_def]
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
      simp [h]
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_coe, mem_orderedPairs] at h
      exact ⟨(j, i), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), rfl⟩
    · intro ⟨i, j⟩ _
      rw [Prod.swap_prod_mk, mul_comm]
  have hdiag : (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 = p.2,
      y p.1 * y p.2) = ∑ i : Fin k, y i ^ 2 := by
    refine Finset.sum_nbij
      (s := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k ↦ p.1 = p.2)
      (t := Finset.univ) (fun p : Fin k × Fin k ↦ p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at h₁ h₂
      dsimp only at h
      subst h h₁ h₂
      rfl
    · intro i _
      exact ⟨(i, i), by simp, rfl⟩
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h
      dsimp only
      rw [h, sq]
  rw [hswap, hdiag, maxInversions_def]
  omega

/-- Remark 2.1: For any weak $k$-composition $y$ of $n$ ($k \ge 1$), the maximum number of
inversions satisfies $\sum_{1 \le i < j \le k} y_i y_j \le \lfloor (k - 1) n^2 / (2 k) \rfloor$. -/
theorem maxInversions_le_mul_sq_div {k : ℕ} (hk : 1 ≤ k) (y : Fin k → ℕ) :
    maxInversions y ≤ (k - 1) * (∑ i : Fin k, y i) ^ 2 / (2 * k) := by
  have hcs : (∑ i : Fin k, y i) ^ 2 ≤ k * ∑ i : Fin k, y i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := y)
  have h2 := two_mul_maxInversions_add_sum_sq y
  have hmul : 2 * k * maxInversions y ≤ (k - 1) * (∑ i : Fin k, y i) ^ 2 := by
    have hk_eq : (k - 1) * (∑ i : Fin k, y i) ^ 2 + (∑ i : Fin k, y i) ^ 2 =
        k * (∑ i : Fin k, y i) ^ 2 := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    nlinarith
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)

/-- Decrementing a positive coordinate `y r` decreases `maxInversions y` by the sum of all
other coordinates $\sum_{j \ne r} y_j$. -/
theorem maxInversions_eq_update_add {k : ℕ} (y : Fin k → ℕ) {r : Fin k} (hr : 0 < y r) :
    maxInversions y =
      maxInversions (Function.update y r (y r - 1)) +
        ∑ j ∈ Finset.univ.erase r, y j := by
  have hdecomp : maxInversions y =
      maxInversions (Function.update y r (y r - 1)) +
        (∑ j ∈ Finset.univ with j < r, y j) +
        (∑ j ∈ Finset.univ with r < j, y j) := by
    simp only [maxInversions_def]
    have hlt_sum : (∑ j ∈ Finset.univ with j < r, y j) =
        ∑ p ∈ orderedPairs k, if p.2 = r then y p.1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (s := Finset.univ.filter fun j : Fin k ↦ j < r)
        (fun j : Fin k ↦ (j, r)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs] at hab
        obtain ⟨hab', rfl⟩ := hab
        exact ⟨a, by simp [hab'], rfl⟩
      · intro j _; rfl
    have hgt_sum : (∑ j ∈ Finset.univ with r < j, y j) =
        ∑ p ∈ orderedPairs k, if p.1 = r then y p.2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (s := Finset.univ.filter fun j : Fin k ↦ r < j)
        (fun j : Fin k ↦ (r, j)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [hj]
      · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).2
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs] at hab
        obtain ⟨hab', rfl⟩ := hab
        exact ⟨b, by simp [hab'], rfl⟩
      · intro j _; rfl
    rw [hlt_sum, hgt_sum, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    simp only [mem_orderedPairs] at hab
    have hab_ne : a ≠ b := ne_of_lt hab
    by_cases ha : a = r
    · subst ha
      simp only [Function.update_self, ↓reduceIte, hab_ne.symm, zero_add]
      rw [Function.update_of_ne hab_ne.symm]
      cases hya : y a with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    · by_cases hb : b = r
      · subst hb
        simp only [Function.update_of_ne ha, Function.update_self, ha, ↓reduceIte, add_zero]
        cases hyb : y b with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      · simp [ha, hb]
  have herase : (∑ j ∈ Finset.univ.erase r, y j) =
      (∑ j ∈ Finset.univ with j < r, y j) + (∑ j ∈ Finset.univ with r < j, y j) := by
    have hpart : Finset.univ.erase r =
        (Finset.univ.filter fun j ↦ j < r) ∪ (Finset.univ.filter fun j ↦ r < j) := by
      ext j
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin k ↦ j < r)
        (Finset.univ.filter fun j : Fin k ↦ r < j) := by
      rw [Finset.disjoint_left]
      intro j h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact lt_asymm h₁.2 h₂.2
    rw [hpart, Finset.sum_union hdisj]
  omega

end Compositions

section QMultinomial

/-- The Gaussian $q$-multinomial coefficient $\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q$ over
a commutative semiring `R`, defined recursively via `QAnalogue.qBinom`. -/
def qMultinomial {R : Type*} [CommSemiring R] (q : R) : {k : ℕ} → (Fin k → ℕ) → R
  | 0, _ => 1
  | _ + 1, y =>
    QAnalogue.qBinom q (∑ i, y i) (y 0) * qMultinomial q (fun i ↦ y i.succ)

/-- Base case of `qMultinomial` on `Fin 0`. -/
@[simp, grind =]
theorem qMultinomial_zero_len {R : Type*} [CommSemiring R] (q : R) (y : Fin 0 → ℕ) :
    qMultinomial q y = 1 := rfl

/-- Recursive step of `qMultinomial` on `Fin (k + 1)`. -/
theorem qMultinomial_succ_len {R : Type*} [CommSemiring R] (q : R) {k : ℕ}
    (y : Fin (k + 1) → ℕ) :
    qMultinomial q y =
      QAnalogue.qBinom q (∑ i, y i) (y 0) * qMultinomial q (fun i ↦ y i.succ) := rfl

/-- Evaluating `qMultinomial` at the zero multiplicity vector yields `1`. -/
@[simp, grind =]
theorem qMultinomial_zero {R : Type*} [CommSemiring R] (q : R) (k : ℕ) :
    qMultinomial q (0 : Fin k → ℕ) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : (fun i : Fin k ↦ (0 : Fin (k + 1) → ℕ) i.succ) = 0 := rfl
    rw [qMultinomial_succ_len, h0, ih]
    simp

/-- Ring homomorphisms commute with `qMultinomial`. -/
theorem map_qMultinomial {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : R) {k : ℕ} (y : Fin k → ℕ) :
    f (qMultinomial q y) = qMultinomial (f q) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [qMultinomial_succ_len, QAnalogue.map_qBinom, ih]

/-- Denominator-cleared $q$-factorial identity in any commutative semiring `R`:
$\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q \prod_{r=1}^k [y_r]_q! = [y_1 + \cdots + y_k]_q!$. -/
theorem qMultinomial_mul_prod_qFactorial {R : Type*} [CommSemiring R] (q : R)
    {k : ℕ} (y : Fin k → ℕ) :
    qMultinomial q y * ∏ i : Fin k, QAnalogue.qFactorial q (y i) =
      QAnalogue.qFactorial q (∑ i : Fin k, y i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qMultinomial_succ_len, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hle : y 0 ≤ y 0 + ∑ i : Fin k, y i.succ := Nat.le_add_right _ _
    have hsub : (y 0 + ∑ i : Fin k, y i.succ) - y 0 = ∑ i : Fin k, y i.succ :=
      Nat.add_sub_cancel_left _ _
    calc
      (QAnalogue.qBinom q (y 0 + ∑ i : Fin k, y i.succ) (y 0) *
          qMultinomial q (fun i ↦ y i.succ)) *
        (QAnalogue.qFactorial q (y 0) * ∏ i : Fin k, QAnalogue.qFactorial q (y i.succ))
        = (QAnalogue.qBinom q (y 0 + ∑ i : Fin k, y i.succ) (y 0) *
            (QAnalogue.qFactorial q (y 0) *
              QAnalogue.qFactorial q ((y 0 + ∑ i : Fin k, y i.succ) - y 0))) := by
          rw [hsub, ← ih (fun i ↦ y i.succ)]
          ring
      _ = QAnalogue.qFactorial q (y 0 + ∑ i : Fin k, y i.succ) :=
          QAnalogue.qBinom_mul_qFactorial q hle

/-- Denominator-cleared $q$-Pochhammer identity (Eq. `\eqref{qmc}`) in any commutative ring `R`:
$\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q \prod_{r=1}^k (q; q)_{y_r} =
(q; q)_{y_1 + \cdots + y_k}$. -/
theorem qMultinomial_mul_prod_qPochhammer {R : Type*} [CommRing R] (q : R)
    {k : ℕ} (y : Fin k → ℕ) :
    qMultinomial q y * ∏ i : Fin k, QAnalogue.qPochhammer q q (y i) =
      QAnalogue.qPochhammer q q (∑ i : Fin k, y i) := by
  simp_rw [QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    qMultinomial q y * ((1 - q) ^ (∑ i : Fin k, y i) * ∏ i : Fin k, QAnalogue.qFactorial q (y i))
      = (1 - q) ^ (∑ i : Fin k, y i) *
          (qMultinomial q y * ∏ i : Fin k, QAnalogue.qFactorial q (y i)) := by ring
    _ = (1 - q) ^ (∑ i : Fin k, y i) * QAnalogue.qFactorial q (∑ i : Fin k, y i) := by
        rw [qMultinomial_mul_prod_qFactorial]

/-- Ratio formula (Eq. `\eqref{qmc}`) over a field `K` when the denominator $q$-Pochhammer
symbols are nonzero:
$\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_q =
\frac{(q; q)_{y_1 + \cdots + y_k}}{\prod_{r=1}^k (q; q)_{y_r}}$. -/
theorem qMultinomial_eq_div_qPochhammer {K : Type*} [Field K] {q : K} {k : ℕ} (y : Fin k → ℕ)
    (hne : ∀ i : Fin k, QAnalogue.qPochhammer q q (y i) ≠ 0) :
    qMultinomial q y =
      QAnalogue.qPochhammer q q (∑ i : Fin k, y i) /
        ∏ i : Fin k, QAnalogue.qPochhammer q q (y i) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)]
  exact qMultinomial_mul_prod_qPochhammer q y

/-- At $q = 1$, `qMultinomial` specializes to the ordinary multinomial coefficient. -/
@[simp, grind =]
theorem qMultinomial_one {R : Type*} [CommSemiring R] {k : ℕ} (y : Fin k → ℕ) :
    qMultinomial (1 : R) y = (Nat.multinomial Finset.univ y : R) := by
  induction k with
  | zero => simp [Nat.multinomial_empty]
  | succ k ih =>
    rw [qMultinomial_succ_len, QAnalogue.qBinom_one_left, ih]
    have h0 : (0 : Fin (k + 1)) ∉ (Finset.univ.erase (0 : Fin (k + 1))) :=
      Finset.notMem_erase 0 Finset.univ
    have huniv : (Finset.univ.erase (0 : Fin (k + 1))).cons 0 h0 = Finset.univ := by
      ext i; simp
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), y i = ∑ i : Fin k, y i.succ := by
      have h1 := congrArg (Finset.sum · y) huniv
      rw [Finset.sum_cons, Fin.sum_univ_succ] at h1
      omega
    have hmult : Nat.multinomial (Finset.univ.erase (0 : Fin (k + 1))) y =
        Nat.multinomial Finset.univ (fun i : Fin k ↦ y i.succ) := by
      rw [Nat.multinomial, Nat.multinomial, hsum]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ j.pred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h' := congrArg Fin.succ h
        rwa [Fin.succ_pred, Fin.succ_pred] at h'
      · intro i _
        exact ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩,
          Fin.pred_succ i⟩
      · intro j hj
        rw [Fin.succ_pred]
    have htop : Nat.multinomial Finset.univ y =
        (y 0 + ∑ i : Fin k, y i.succ).choose (y 0) *
          Nat.multinomial Finset.univ (fun i : Fin k ↦ y i.succ) := by
      conv_lhs => rw [← huniv, Nat.multinomial_cons]
      rw [hsum, hmult]
    rw [Fin.sum_univ_succ, htop, Nat.cast_mul]

/-- The $q$-Pascal recurrence for `qMultinomial`: when $\sum_i y_i > 0$,
$\binom{n}{y}_q = \sum_{r : y_r > 0} q^{\sum_{j < r} y_j} \binom{n - 1}{y - e_r}_q$. -/
theorem qMultinomial_pascal {R : Type*} [CommSemiring R] (q : R) {k : ℕ} (y : Fin k → ℕ)
    (hne : 0 < ∑ i : Fin k, y i) :
    qMultinomial q y =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ 0 < y r),
        q ^ (∑ j ∈ Finset.univ with j < r, y j) *
          qMultinomial q (Function.update y r (y r - 1)) := by
  induction k with
  | zero => simp at hne
  | succ k ih =>
    let y' : Fin k → ℕ := fun i ↦ y i.succ
    have hsum_succ : ∑ i : Fin (k + 1), y i = y 0 + ∑ i : Fin k, y' i :=
      Fin.sum_univ_succ y
    cases hy0 : y 0 with
    | zero =>
      have hne' : 0 < ∑ i : Fin k, y' i := by rw [hsum_succ, hy0, zero_add] at hne; exact hne
      rw [qMultinomial_succ_len, hy0, QAnalogue.qBinom_zero_right, one_mul, ih y' hne']
      refine Finset.sum_nbij (s := Finset.univ.filter fun s : Fin k ↦ 0 < y' s) Fin.succ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hs
      · intro s₁ _ s₂ _ h; exact Fin.succ_injective k h
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hr0 : r ≠ 0 := fun h ↦ by subst h; omega
        exact ⟨r.pred hr0, by simp [y', hr], Fin.succ_pred r hr0⟩
      · intro s hs
        have hlt_eq : (∑ j ∈ Finset.univ with j < s.succ, y j) =
            ∑ j ∈ Finset.univ with j < s, y' j := by
          have hset : (Finset.univ.filter fun j : Fin (k + 1) ↦ j < s.succ) =
              insert 0 ((Finset.univ.filter fun j : Fin k ↦ j < s).image Fin.succ) := by
            ext j
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
            · simp [Fin.succ_pos]
            · simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
          rw [hset, Finset.sum_insert (by simp [Fin.succ_ne_zero]),
            Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.succ_injective k h), hy0, zero_add]
        have htail_upd : (fun i : Fin k ↦ Function.update y s.succ (y s.succ - 1) i.succ) =
            Function.update y' s (y' s - 1) := by
          ext j
          by_cases hjs : j = s <;> simp [hjs, y']
        have hhead0 : Function.update y s.succ (y s.succ - 1) 0 = 0 := by
          rw [Function.update_of_ne (Fin.succ_ne_zero s).symm, hy0]
        rw [hlt_eq, qMultinomial_succ_len, hhead0, QAnalogue.qBinom_zero_right, one_mul, htail_upd]
    | succ b =>
      have hsplit_filter : (Finset.univ.filter fun r : Fin (k + 1) ↦ 0 < y r) =
          insert 0 ((Finset.univ.filter fun s : Fin k ↦ 0 < y' s).image Fin.succ) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
        · simp [hy0]
        · simp [y', Fin.succ_ne_zero]
      have hnotmem : (0 : Fin (k + 1)) ∉
          (Finset.univ.filter fun s : Fin k ↦ 0 < y' s).image Fin.succ := by
        simp [Fin.succ_ne_zero]
      rw [hsplit_filter, Finset.sum_insert hnotmem,
        Finset.sum_image (fun s₁ _ s₂ _ h ↦ Fin.succ_injective k h)]
      have hterm0 : q ^ (∑ j ∈ Finset.univ with j < (0 : Fin (k + 1)), y j) *
          qMultinomial q (Function.update y 0 (y 0 - 1)) =
          QAnalogue.qBinom q (b + ∑ i : Fin k, y' i) b * qMultinomial q y' := by
        have hlt0 : (∑ j ∈ Finset.univ with j < (0 : Fin (k + 1)), y j) = 0 := by simp
        have hsum_upd0 : ∑ i : Fin (k + 1), Function.update y 0 (y 0 - 1) i =
            b + ∑ i : Fin k, y' i := by
          rw [Fin.sum_univ_succ]
          simp [hy0, y', Fin.succ_ne_zero]
        have htail0 : (fun i : Fin k ↦ Function.update y 0 (y 0 - 1) i.succ) = y' := by
          ext j; simp [y', Fin.succ_ne_zero]
        rw [hlt0, pow_zero, one_mul, qMultinomial_succ_len, hsum_upd0, htail0]
        simp [hy0]
      rw [hterm0, qMultinomial_succ_len, hsum_succ, hy0, Nat.succ_add,
        QAnalogue.qBinom_succ_succ, add_mul, add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos (∑ i : Fin k, y' i) with hS0 | hSpos
      · have hemp : (Finset.univ.filter fun s : Fin k ↦ 0 < y' s) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_lt, Nat.le_zero]
          exact Finset.sum_eq_zero_iff.mp hS0 s (Finset.mem_univ s)
        have hlt_binom : b + ∑ i : Fin k, y' i < b + 1 := by omega
        rw [hemp, Finset.sum_empty, QAnalogue.qBinom_eq_zero_of_lt q hlt_binom, mul_zero,
          zero_mul]
      · rw [ih y' hSpos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hlt_eq : (∑ j ∈ Finset.univ with j < s.succ, y j) =
            (b + 1) + ∑ j ∈ Finset.univ with j < s, y' j := by
          have hset : (Finset.univ.filter fun j : Fin (k + 1) ↦ j < s.succ) =
              insert 0 ((Finset.univ.filter fun j : Fin k ↦ j < s).image Fin.succ) := by
            ext j
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
            · simp [Fin.succ_pos]
            · simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
          rw [hset, Finset.sum_insert (by simp [Fin.succ_ne_zero]),
            Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.succ_injective k h), hy0]
        have hsum_upd : ∑ i : Fin (k + 1), Function.update y s.succ (y s.succ - 1) i =
            b + ∑ i : Fin k, y' i := by
          rw [Fin.sum_univ_succ]
          simp only [Function.update_of_ne (Fin.succ_ne_zero s).symm, hy0]
          have htail_sum : ∑ i : Fin k, Function.update y s.succ (y s.succ - 1) i.succ =
              (∑ i : Fin k, y' i) - 1 := by
            have h1 : (fun i : Fin k ↦ Function.update y s.succ (y s.succ - 1) i.succ) =
                Function.update y' s (y' s - 1) := by
              ext j; by_cases hjs : j = s <;> simp [hjs, y']
            rw [h1, Finset.sum_update_of_mem (Finset.mem_univ s), ← Finset.erase_eq]
            have hsplit_s := Finset.add_sum_erase Finset.univ y' (Finset.mem_univ s)
            omega
          rw [htail_sum]
          omega
        have htail_upd : (fun i : Fin k ↦ Function.update y s.succ (y s.succ - 1) i.succ) =
            Function.update y' s (y' s - 1) := by
          ext j; by_cases hjs : j = s <;> simp [hjs, y']
        rw [hlt_eq, pow_add, qMultinomial_succ_len,
          Function.update_of_ne (Fin.succ_ne_zero s).symm, hy0, hsum_upd, htail_upd]
        ring

/-- The polynomial $q$-multinomial coefficient
$\binom{y_1 + \cdots + y_k}{y_1, \dots, y_k}_X \in R[X]$ over a commutative ring `R`. -/
noncomputable def polyQMultinomial (R : Type*) [CommRing R] {k : ℕ} (y : Fin k → ℕ) : R[X] :=
  qMultinomial (Polynomial.X : R[X]) y

/-- Evaluating `polyQMultinomial R y` at `q : R` yields `qMultinomial q y`. -/
@[simp, grind =]
theorem eval_polyQMultinomial {R : Type*} [CommRing R] (q : R) {k : ℕ} (y : Fin k → ℕ) :
    (polyQMultinomial R y).eval q = qMultinomial q y := by
  simpa [polyQMultinomial] using map_qMultinomial (Polynomial.evalRingHom q) Polynomial.X y

/-- Denominator-cleared polynomial $q$-factorial identity in $R[X]$. -/
theorem polyQMultinomial_mul_prod_polyQFactorial (R : Type*) [CommRing R]
    {k : ℕ} (y : Fin k → ℕ) :
    polyQMultinomial R y * ∏ i : Fin k, QAnalogue.polyQFactorial R (y i) =
      QAnalogue.polyQFactorial R (∑ i : Fin k, y i) := by
  simpa [polyQMultinomial, QAnalogue.polyQFactorial_def] using
    qMultinomial_mul_prod_qFactorial (Polynomial.X : R[X]) y

private lemma monic_prod_polyQFactorial (R : Type*) [CommRing R] {k : ℕ}
    (s : Finset (Fin k)) (y : Fin k → ℕ) :
    (∏ i ∈ s, QAnalogue.polyQFactorial R (y i)).Monic := by
  induction s using Finset.cons_induction with
  | empty => exact Polynomial.monic_one
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact Polynomial.Monic.mul (QAnalogue.monic_polyQFactorial R (y a)) ih

/-- Over any commutative ring `R`, `polyQMultinomial R y` is monic. -/
theorem monic_polyQMultinomial (R : Type*) [CommRing R] {k : ℕ} (y : Fin k → ℕ) :
    (polyQMultinomial R y).Monic := by
  have hprod_monic := monic_prod_polyQFactorial R Finset.univ y
  have hfull_monic := QAnalogue.monic_polyQFactorial R (∑ i : Fin k, y i)
  rw [← polyQMultinomial_mul_prod_polyQFactorial R y] at hfull_monic
  exact Polynomial.Monic.of_mul_monic_right hprod_monic hfull_monic

/-- Over any nontrivial commutative ring `R`, the polynomial $q$-multinomial coefficient has
exact degree $\sum_{1 \le i < j \le k} y_i y_j$. -/
theorem natDegree_polyQMultinomial (R : Type*) [CommRing R] [Nontrivial R]
    {k : ℕ} (y : Fin k → ℕ) :
    (polyQMultinomial R y).natDegree = maxInversions y := by
  have hprod_monic := monic_prod_polyQFactorial R Finset.univ y
  have hdeg_mul := Polynomial.Monic.natDegree_mul (monic_polyQMultinomial R y) hprod_monic
  rw [polyQMultinomial_mul_prod_polyQFactorial, QAnalogue.natDegree_polyQFactorial] at hdeg_mul
  have hdeg_prod : (∏ i : Fin k, QAnalogue.polyQFactorial R (y i)).natDegree =
      ∑ i : Fin k, (y i).choose 2 := by
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons,
        Polynomial.Monic.natDegree_mul (QAnalogue.monic_polyQFactorial R (y a))
          (monic_prod_polyQFactorial R s y),
        QAnalogue.natDegree_polyQFactorial, ih]
  rw [hdeg_prod] at hdeg_mul
  have hchoose_sum : 2 * (∑ i : Fin k, y i).choose 2 + ∑ i : Fin k, y i =
      (∑ i : Fin k, y i) ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    cases hS : ∑ i : Fin k, y i with
    | zero => simp
    | succ m =>
      have : (m + 1) * m + (m + 1) = (m + 1) ^ 2 := by ring
      exact this
  have hchoose_each : 2 * (∑ i : Fin k, (y i).choose 2) + ∑ i : Fin k, y i =
      ∑ i : Fin k, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    cases hy : y i with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have h2 := two_mul_maxInversions_add_sum_sq y
  omega

end QMultinomial

section FarsiNoncommutative

/-- The ordered noncommutative monomial $x_1^{y_1} x_2^{y_2} \cdots x_k^{y_k}$ in a monoid `A`. -/
def orderedMonomial {A : Type*} [Monoid A] : {k : ℕ} → (Fin k → A) → (Fin k → ℕ) → A
  | 0, _, _ => 1
  | _ + 1, x, y => x 0 ^ y 0 * orderedMonomial (fun i ↦ x i.succ) (fun i ↦ y i.succ)

/-- Evaluating `orderedMonomial` at the zero exponent vector gives `1`. -/
@[simp, grind =]
theorem orderedMonomial_zero {A : Type*} [Monoid A] {k : ℕ} (x : Fin k → A) :
    orderedMonomial x (0 : Fin k → ℕ) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : (fun i : Fin k ↦ (0 : Fin (k + 1) → ℕ) i.succ) = 0 := rfl
    rw [orderedMonomial, h0, ih]
    simp

/-- Commuting $x_r$ past $x_1^{y_1} \cdots x_{r-1}^{y_{r-1}}$ under $x_j x_i = q \cdot x_i x_j$
($i < j$) pulls out $q^{\sum_{j < r} y_j}$. -/
private lemma mul_orderedMonomial {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {k : ℕ} (q : R) (x : Fin k → A)
    (hx : ∀ i j : Fin k, i < j → x j * x i = q • (x i * x j))
    (r : Fin k) (y : Fin k → ℕ) :
    x r * orderedMonomial x y =
      q ^ (∑ j ∈ Finset.univ with j < r, y j) •
        orderedMonomial x (Function.update y r (y r + 1)) := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
    · have hlt0 : (∑ j ∈ Finset.univ with j < (0 : Fin (k + 1)), y j) = 0 := by simp
      have htail0 : (fun i : Fin k ↦ Function.update y 0 (y 0 + 1) i.succ) =
          fun i : Fin k ↦ y i.succ := by
        ext j; simp [Fin.succ_ne_zero]
      rw [hlt0, pow_zero, one_smul, orderedMonomial, orderedMonomial, Function.update_self,
        htail0, ← mul_assoc, ← pow_succ']
    · have hpow_comm : ∀ m : ℕ, x s.succ * x 0 ^ m = q ^ m • (x 0 ^ m * x s.succ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          calc
            x s.succ * x 0 ^ (m + 1) = (x s.succ * x 0 ^ m) * x 0 := by rw [pow_succ, mul_assoc]
            _ = (q ^ m • (x 0 ^ m * x s.succ)) * x 0 := by rw [ihm]
            _ = q ^ m • (x 0 ^ m * (x s.succ * x 0)) := by rw [smul_mul_assoc, mul_assoc]
            _ = q ^ m • (x 0 ^ m * (q • (x 0 * x s.succ))) := by
                rw [hx 0 s.succ (Fin.succ_pos s)]
            _ = q ^ (m + 1) • (x 0 ^ (m + 1) * x s.succ) := by
                rw [mul_smul_comm, smul_smul, pow_succ, pow_succ, mul_assoc]
      have hlt_succ : (∑ j ∈ Finset.univ with j < s.succ, y j) =
          y 0 + ∑ j ∈ Finset.univ with j < s, y j.succ := by
        have hset : (Finset.univ.filter fun j : Fin (k + 1) ↦ j < s.succ) =
            insert 0 ((Finset.univ.filter fun j : Fin k ↦ j < s).image Fin.succ) := by
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp [Fin.succ_pos]
          · simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
        rw [hset, Finset.sum_insert (by simp [Fin.succ_ne_zero]),
          Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.succ_injective k h)]
      have htail_upd : (fun i : Fin k ↦ Function.update y s.succ (y s.succ + 1) i.succ) =
          Function.update (fun i : Fin k ↦ y i.succ) s (y s.succ + 1) := by
        ext j; by_cases hjs : j = s <;> simp [hjs]
      rw [orderedMonomial, orderedMonomial, Function.update_of_ne (Fin.succ_ne_zero s).symm,
        hlt_succ, pow_add, ← mul_assoc, hpow_comm (y 0), smul_mul_assoc, mul_assoc,
        ih (fun i ↦ x i.succ) (fun i j hij ↦ hx i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
          s (fun i ↦ y i.succ),
        mul_smul_comm, smul_smul, htail_upd]

/-- Farsi's noncommutative $q$-multinomial theorem (Section 2.3, Eq. `\eqref{qMT}`): if
$x_j x_i = q x_i x_j$ whenever $i < j$, then $(x_1 + \cdots + x_k)^n =
\sum_{y \in \mathscr{C}_k(n)} \binom{y_1 + \cdots + y_k}{y_1,\dots,y_k}_q
x_1^{y_1} \cdots x_k^{y_k}$. -/
theorem farsi_qMultinomial_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {k : ℕ} (q : R) (x : Fin k → A)
    (hx : ∀ i j : Fin k, i < j → x j * x i = q • (x i * x j)) (n : ℕ) :
    (∑ i : Fin k, x i) ^ n =
      ∑ y ∈ weakCompFinset k n, qMultinomial q y • orderedMonomial x y := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_smul_comm, mul_orderedMonomial q x hx, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    have hreindex : (∑ p ∈ (weakCompFinset k n) ×ˢ (Finset.univ : Finset (Fin k)),
          (qMultinomial q p.1 * q ^ ∑ j ∈ Finset.univ with j < p.2, p.1 j) •
            orderedMonomial x (Function.update p.1 p.2 (p.1 p.2 + 1))) =
        ∑ q_pair ∈ (weakCompFinset k (n + 1)).sigma
          (fun y ↦ Finset.univ.filter (fun r : Fin k ↦ 0 < y r)),
            (q ^ (∑ j ∈ Finset.univ with j < q_pair.2, q_pair.1 j) *
              qMultinomial q (Function.update q_pair.1 q_pair.2 (q_pair.1 q_pair.2 - 1))) •
              orderedMonomial x q_pair.1 := by
      refine Finset.sum_nbij'
        (fun p : (Fin k → ℕ) × Fin k ↦ ⟨Function.update p.1 p.2 (p.1 p.2 + 1), p.2⟩)
        (fun q_pair : Σ _ : Fin k → ℕ, Fin k ↦
          (Function.update q_pair.1 q_pair.2 (q_pair.1 q_pair.2 - 1), q_pair.2))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨y', r⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, mem_weakCompFinset_iff, and_true] at hp
        simp only [Finset.mem_sigma, mem_weakCompFinset_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.update_self]
        refine ⟨?_, Nat.succ_pos _⟩
        rw [Finset.sum_update_of_mem (Finset.mem_univ r), ← Finset.erase_eq]
        have hsplit := Finset.add_sum_erase Finset.univ y' (Finset.mem_univ r)
        omega
      · rintro ⟨y, r⟩ hq
        simp only [Finset.mem_sigma, mem_weakCompFinset_iff, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        simp only [Finset.mem_product, Finset.mem_univ, mem_weakCompFinset_iff, and_true]
        rw [Finset.sum_update_of_mem (Finset.mem_univ r), ← Finset.erase_eq]
        have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ r)
        omega
      · rintro ⟨y', r⟩ _
        ext j
        · by_cases hjr : j = r <;> simp [hjr]
        · rfl
      · rintro ⟨y, r⟩ hq
        simp only [Finset.mem_sigma, mem_weakCompFinset_iff, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        refine Sigma.ext ?_ (heq_of_eq rfl)
        ext j
        by_cases hjr : j = r
        · subst hjr; simp [Nat.sub_add_cancel hq.2]
        · simp [hjr]
      · rintro ⟨y', r⟩ _
        have hupd_back : Function.update (Function.update y' r (y' r + 1)) r
            (Function.update y' r (y' r + 1) r - 1) = y' := by
          ext j; by_cases hjr : j = r <;> simp [hjr]
        have hlt_same : (∑ j ∈ Finset.univ with j < r, Function.update y' r (y' r + 1) j) =
            ∑ j ∈ Finset.univ with j < r, y' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j ≠ r := ne_of_lt (Finset.mem_filter.mp hj).2
          simp [Function.update_of_ne hjr]
        rw [hupd_back, hlt_same, mul_comm]
    rw [hreindex, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    dsimp only
    rw [← Finset.sum_smul, ← qMultinomial_pascal]
    have hsum : ∑ i : Fin k, y i = n + 1 := mem_weakCompFinset_iff.mp hy
    omega

end FarsiNoncommutative

end Papers.arxiv_2409_05788
