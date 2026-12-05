module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07993.Grouping
public import Papers.arxiv_2410_07993.PartialOrder

import Papers.arxiv_2410_07993.ConeEngine
import Mathlib.Tactic.FinCases

/-!
# Real Linear Approximation of the Colour-Pair Partial Order

Formalization of Hollom (`arXiv:2410.07993`, `subsec:approximation-by-reals`, `main.tex:325-379`):
existence of strictly decreasing real weights `a : Fin P.t → ℝ` collapsing every
`PairEquiv`-class to equal pairwise sums and preserving `PairGt` weakly, together with bucket
monotonicity corollaries, nonvacuity witnesses, and shared-carrier counterexamples (including an
explicit graph-level realization on a colour-balanced `5`-colouring and perfect matching of
`K_{2kn}` with discrepancy `> 4 ^ (k ^ 2)`) showing that both the literal `↔` direction in
`main.tex:329-332` and strict `<` order preservation along `PairGt` fail in general. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.exists_approx_weights`: existence of strictly decreasing real weights
  `a : Fin P.t → ℝ` respecting `PairEquiv` (with `=`) and `PairGt` (with `≤`).
- `Papers.arxiv_2410_07993.bucketOf_eq_add_eq`: pairs in the same bucket have equal weight sums.
- `Papers.arxiv_2410_07993.bucketOf_le_add_ge`: earlier buckets have at least as large weight
  sums.
- `Papers.arxiv_2410_07993.exists_colorBalanced_perfectMatching_with_counts`: realization of any
  admissible colour-count profile by a colour-balanced `k`-edge-colouring and perfect matching of
  `K_{2kn}`.
- `Papers.arxiv_2410_07993.approxObstructionCounts`, `approxObstructionPartition`: 5-colour
  obstruction base profile `[4233, 3200, 2067, 1030, 0]` and discrete partition.
- `Papers.arxiv_2410_07993.counterexample_literal_approx_iff_false`,
  `Papers.arxiv_2410_07993.counterexample_literal_approx_iff_graph`: verified shared-carrier
  refutations of the literal biconditional `a i + a j = a i' + a j' ↔ (i, j) ≃ (i', j')` and of
  strict `<` preservation along `PairGt`.
- `Papers.arxiv_2410_07993.nonvacuity_exists_approx_weights`: joint-hypothesis nonvacuity witness
  with `k = 5, t = 4`, positive total group width, and `≥ 7` buckets.

## Source correspondence

- `subsec:approximation-by-reals` (`main.tex:L329-332`): repaired weak-order statement
  `exists_approx_weights`, bucket corollaries `bucketOf_eq_add_eq`, `bucketOf_le_add_ge`, and
  shared-carrier counterexamples `counterexample_literal_approx_iff_false`,
  `counterexample_literal_approx_iff_graph`.

## Formalization Notes

- In `subsec:approximation-by-reals` (`main.tex:L329-332`), the paper claims
  `a_i + a_j = a_{i'} + a_{j'}` holds if and only if `(i, j) ≃ (i', j')`. While the "if" (`←`)
  direction and weak monotonicity along `≻` (`PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2`)
  hold (and suffice for `subsec:contradiction`), the "only if" (`→`) direction fails even on a
  colour-balanced `5`-colouring and perfect matching of `K_{2kn}` with `f(M) > 4 ^ (k ^ 2)` and
  discrete greedy-stable groups: the forced relations `(0, 4) ≃ (1, 3)` and `(1, 2) ≃ (0, 3)` imply
  `a 2 + a 4 = a 3 + a 3`, whereas `(2, 4) ≻ (3, 3)` and `(2, 4) ≄ (3, 3)`
  (`counterexample_literal_approx_iff_false`, `counterexample_literal_approx_iff_graph`). This same
  obstruction proves that weak `≤` along `PairGt` is sharp. See `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_07993

open Finset SimpleGraph
open scoped SimpleGraph.EdgeLabeling

/-! ### 1. Geometric and Cramer–Hadamard Arithmetic Bounds -/

private lemma four_add_two_mul_sum_succ_le (k ℓ : ℕ) (hk : 1 ≤ k) :
    4 + 2 * ∑ j ∈ Finset.Icc 1 (ℓ + 1), 4 ^ (j * k) ≤ 3 * 4 ^ ((ℓ + 1) * k) := by
  have h4k : 4 ≤ 4 ^ k := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
  induction ℓ with
  | zero =>
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, one_mul]
    omega
  | succ ℓ ih =>
    have hIcc : Finset.Icc 1 (ℓ + 2) = insert (ℓ + 2) (Finset.Icc 1 (ℓ + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : ℓ + 2 ∉ Finset.Icc 1 (ℓ + 1) := by simp [Finset.mem_Icc]
    have hsum : ∑ j ∈ Finset.Icc 1 (ℓ + 1 + 1), 4 ^ (j * k) =
        4 ^ ((ℓ + 2) * k) + ∑ j ∈ Finset.Icc 1 (ℓ + 1), 4 ^ (j * k) := by
      rw [show ℓ + 1 + 1 = ℓ + 2 from rfl, hIcc, Finset.sum_insert hnot]
    have hpow : 4 ^ ((ℓ + 2) * k) = 4 ^ k * 4 ^ ((ℓ + 1) * k) := by
      rw [show (ℓ + 2) * k = k + (ℓ + 1) * k by ring, pow_add]
    have hstep : 4 * 4 ^ ((ℓ + 1) * k) ≤ 4 ^ ((ℓ + 2) * k) := by
      rw [hpow]
      exact Nat.mul_le_mul_right _ h4k
    have heq : 4 ^ ((ℓ + 1 + 1) * k) = 4 ^ ((ℓ + 2) * k) := rfl
    rw [hsum, heq]
    omega

private lemma four_add_two_mul_sum_le (k ℓ : ℕ) (hk : 1 ≤ k) :
    4 + 2 * ∑ j ∈ Finset.Icc 1 ℓ, 4 ^ (j * k) ≤ 4 * 4 ^ (ℓ * k) := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    have h := four_add_two_mul_sum_succ_le k ℓ hk
    omega

private lemma nat_cramer_growth_ge_three (k : ℕ) (hk : 3 ≤ k) :
    (k - 1) ^ 2 * 16 * 6 ^ (k - 1) ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk' ih =>
    have hquad : 6 * k ^ 2 ≤ 16 * (k - 1) ^ 2 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hkm1 : 2 ≤ k - 1 := by omega
      rw [hk_eq]
      simp only [Nat.add_sub_cancel]
      nlinarith
    have hpow6 : 6 ^ (k + 1 - 1) = 6 * 6 ^ (k - 1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
    calc
      (k + 1 - 1) ^ 2 * 16 * 6 ^ (k + 1 - 1)
          = (6 * k ^ 2) * 16 * 6 ^ (k - 1) := by
            rw [hpow6]
            simp only [Nat.add_sub_cancel]
            ring
      _ ≤ (16 * (k - 1) ^ 2) * 16 * 6 ^ (k - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hquad)
      _ = 16 * ((k - 1) ^ 2 * 16 * 6 ^ (k - 1)) := by ring
      _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (k + 1) := by rw [pow_succ']

private lemma nat_cramer_growth (k : ℕ) (hk : 2 ≤ k) :
    (k - 1) ^ 2 * 16 * 6 ^ (k - 1) ≤ 16 ^ k := by
  by_cases hk2 : k = 2
  · subst hk2
    norm_num
  · exact nat_cramer_growth_ge_three k (by omega)

private lemma cramer_gap_ineq (k t : ℕ) (hk : 2 ≤ k) (ht : 2 ≤ t) (htk : t ≤ k) :
    ((t - 1 : ℕ) : ℝ) ^ 2 * (4 * (4 ^ ((k - t) * k) : ℝ)) ^ 2 * (6 : ℝ) ^ (t - 1) ≤
      ((4 ^ ((k - t + 1) * k) : ℕ) : ℝ) ^ 2 := by
  have h1 : (t - 1) ^ 2 * 16 * 6 ^ (t - 1) ≤ (k - 1) ^ 2 * 16 * 6 ^ (k - 1) := by
    have htm : t - 1 ≤ k - 1 := Nat.sub_le_sub_right htk 1
    have hsq : (t - 1) ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left htm 2
    have hpow : 6 ^ (t - 1) ≤ 6 ^ (k - 1) := Nat.pow_le_pow_right (by omega) htm
    exact Nat.mul_le_mul (Nat.mul_le_mul_right 16 hsq) hpow
  have h2 : (t - 1) ^ 2 * 16 * 6 ^ (t - 1) ≤ 16 ^ k := h1.trans (nat_cramer_growth k hk)
  have hnat :
      (t - 1) ^ 2 * 16 * 6 ^ (t - 1) * (4 ^ ((k - t) * k)) ^ 2 ≤
        (4 ^ ((k - t + 1) * k)) ^ 2 := by
    have h16 : 16 ^ k = (4 ^ k) ^ 2 := by
      calc
        16 ^ k = (4 ^ 2) ^ k := by norm_num
        _ = 4 ^ (2 * k) := (pow_mul 4 2 k).symm
        _ = 4 ^ (k * 2) := by rw [mul_comm]
        _ = (4 ^ k) ^ 2 := pow_mul 4 k 2
    have hB : 4 ^ ((k - t + 1) * k) = 4 ^ k * 4 ^ ((k - t) * k) := by
      rw [show (k - t + 1) * k = k + (k - t) * k by ring, pow_add]
    rw [hB, mul_pow, ← h16]
    exact Nat.mul_le_mul_right _ h2
  have hreal :
      (((t - 1) ^ 2 * 16 * 6 ^ (t - 1) * (4 ^ ((k - t) * k)) ^ 2 : ℕ) : ℝ) ≤
        (((4 ^ ((k - t + 1) * k)) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have _ := ht
  push_cast at hreal
  calc
    ((t - 1 : ℕ) : ℝ) ^ 2 * (4 * (4 ^ ((k - t) * k) : ℝ)) ^ 2 * (6 : ℝ) ^ (t - 1)
        = ((t - 1 : ℕ) : ℝ) ^ 2 * 16 * (6 : ℝ) ^ (t - 1) *
            ((4 ^ ((k - t) * k) : ℝ)) ^ 2 := by ring
    _ ≤ ((4 : ℝ) ^ ((k - t + 1) * k)) ^ 2 := by simpa using hreal
    _ = ((4 ^ ((k - t + 1) * k) : ℕ) : ℝ) ^ 2 := by push_cast; rfl

/-! ### 2. Constraint Rows for Integer Feasibility -/

private inductive ApproxRow (t : ℕ) where
  | gap (i : Fin (t - 1))
  | incompFwd (p q : Fin t × Fin t)
  | incompBwd (p q : Fin t × Fin t)
  | gtOrder (p q : Fin t × Fin t)
  deriving Fintype, DecidableEq

private def gapRow (t : ℕ) (i : Fin (t - 1)) (j : Fin t) : ℤ :=
  (if j = ⟨i.1 + 1, by have := i.isLt; omega⟩ then 1 else 0) -
    (if j = ⟨i.1, by have := i.isLt; omega⟩ then 1 else 0)

private lemma sum_gapRow (t : ℕ) (i : Fin (t - 1)) : ∑ j : Fin t, gapRow t i j = 0 := by
  simp only [gapRow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sub_self]

private lemma sum_sq_gapRow (t : ℕ) (i : Fin (t - 1)) :
    ∑ j : Fin t, (gapRow t i j : ℝ) ^ 2 = 2 := by
  let i₁ : Fin t := ⟨i.1 + 1, by have := i.isLt; omega⟩
  let i₀ : Fin t := ⟨i.1, by have := i.isLt; omega⟩
  have hne : i₁ ≠ i₀ := by
    intro h
    have := congrArg Fin.val h
    change i.1 + 1 = i.1 at this
    omega
  have hterm : ∀ j : Fin t,
      (gapRow t i j : ℝ) ^ 2 = (if j = i₁ then (1 : ℝ) else 0) + (if j = i₀ then 1 else 0) := by
    intro j
    by_cases h1 : j = i₁ <;> by_cases h0 : j = i₀
    · exact absurd (h1.symm.trans h0) hne
    · simp [gapRow, i₁, i₀, h1]
    · simp [gapRow, i₁, i₀, h0]
    · simp [gapRow, i₁, i₀, h1, h0]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma dot_gapRow (t : ℕ) (i : Fin (t - 1)) (x : Fin t → ℝ) :
    ∑ j : Fin t, (gapRow t i j : ℝ) * x j =
      x ⟨i.1 + 1, by have := i.isLt; omega⟩ - x ⟨i.1, by have := i.isLt; omega⟩ := by
  simp only [gapRow, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def pairRow (t : ℕ) (p q : Fin t × Fin t) (j : Fin t) : ℤ :=
  (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0) -
    (if j = q.1 then 1 else 0) - (if j = q.2 then 1 else 0)

private lemma sum_pairRow (t : ℕ) (p q : Fin t × Fin t) :
    ∑ j : Fin t, pairRow t p q j = 0 := by
  simp only [pairRow, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma dot_pairRow (t : ℕ) (p q : Fin t × Fin t) (x : Fin t → ℝ) :
    ∑ j : Fin t, (pairRow t p q j : ℝ) * x j = x p.1 + x p.2 - x q.1 - x q.2 := by
  simp only [pairRow, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_sq_add_ite (t : ℕ) (a b : Fin t) :
    ∑ j : Fin t, ((if j = a then (1 : ℝ) else 0) + (if j = b then 1 else 0)) ^ 2 =
      if a = b then 4 else 2 := by
  by_cases hab : a = b
  · subst hab
    have h : ∀ j : Fin t,
        ((if j = a then (1 : ℝ) else 0) + (if j = a then 1 else 0)) ^ 2 =
          if j = a then 4 else 0 := by
      intro j
      split_ifs <;> norm_num
    simp [h]
  · have h : ∀ j : Fin t,
        ((if j = a then (1 : ℝ) else 0) + (if j = b then 1 else 0)) ^ 2 =
          (if j = a then (1 : ℝ) else 0) + (if j = b then 1 else 0) := by
      intro j
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hab
      · norm_num
      · norm_num
      · norm_num
    simp only [hab, ↓reduceIte, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    norm_num

private lemma sum_sq_pairRow_le (t : ℕ) {p q : Fin t × Fin t}
    (hnot : ¬ (p.1 = p.2 ∧ q.1 = q.2)) :
    ∑ j : Fin t, (pairRow t p q j : ℝ) ^ 2 ≤ 6 := by
  let u : Fin t → ℝ := fun j ↦ (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)
  let v : Fin t → ℝ := fun j ↦ (if j = q.1 then 1 else 0) + (if j = q.2 then 1 else 0)
  have hle : ∀ j : Fin t, (pairRow t p q j : ℝ) ^ 2 ≤ u j ^ 2 + v j ^ 2 := by
    intro j
    have hu : 0 ≤ u j := by positivity
    have hv : 0 ≤ v j := by positivity
    have heq : (pairRow t p q j : ℝ) = u j - v j := by
      simp only [pairRow, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        u, v]
      ring
    rw [heq]
    nlinarith
  calc
    ∑ j : Fin t, (pairRow t p q j : ℝ) ^ 2
        ≤ ∑ j : Fin t, (u j ^ 2 + v j ^ 2) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = (∑ j : Fin t, u j ^ 2) + ∑ j : Fin t, v j ^ 2 := Finset.sum_add_distrib
    _ = (if p.1 = p.2 then 4 else 2) + (if q.1 = q.2 then 4 else 2) := by
          rw [sum_sq_add_ite t p.1 p.2, sum_sq_add_ite t q.1 q.2]
    _ ≤ 6 := by
          by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
          · exact absurd ⟨hp, hq⟩ hnot
          · simp [hp, hq]; norm_num
          · simp [hp, hq]; norm_num
          · simp [hp, hq]; norm_num

private def condPairRow (t : ℕ) (c : Prop) [Decidable c] (p q : Fin t × Fin t)
    (j : Fin t) : ℤ :=
  if c then pairRow t p q j else 0

private lemma sum_condPairRow (t : ℕ) (c : Prop) [Decidable c] (p q : Fin t × Fin t) :
    ∑ j : Fin t, condPairRow t c p q j = 0 := by
  by_cases hc : c
  · simp only [condPairRow, hc, ↓reduceIte, sum_pairRow]
  · simp only [condPairRow, hc, ↓reduceIte, Finset.sum_const_zero]

private lemma sum_sq_condPairRow_le (t : ℕ) {c : Prop} [Decidable c] {p q : Fin t × Fin t}
    (hnot : c → ¬ (p.1 = p.2 ∧ q.1 = q.2)) :
    ∑ j : Fin t, (condPairRow t c p q j : ℝ) ^ 2 ≤ 6 := by
  by_cases hc : c
  · simp only [condPairRow, hc, ↓reduceIte]
    exact sum_sq_pairRow_le t (hnot hc)
  · simp only [condPairRow, hc, ↓reduceIte, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    norm_num

private lemma dot_condPairRow_of_pos (t : ℕ) {c : Prop} [Decidable c] (hc : c)
    (p q : Fin t × Fin t) (x : Fin t → ℝ) :
    ∑ j : Fin t, (condPairRow t c p q j : ℝ) * x j = x p.1 + x p.2 - x q.1 - x q.2 := by
  simp only [condPairRow, hc, ↓reduceIte, dot_pairRow]

private lemma dot_condPairRow_le (t : ℕ) {c : Prop} [Decidable c] {p q : Fin t × Fin t}
    {x : Fin t → ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hle : c → x p.1 + x p.2 - x q.1 - x q.2 ≤ E) :
    ∑ j : Fin t, (condPairRow t c p q j : ℝ) * x j ≤ E := by
  by_cases hc : c
  · rw [dot_condPairRow_of_pos t hc]
    exact hle hc
  · simp only [condPairRow, hc, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, hE]

/-! ### 3. Real Linear Approximation Theorem and Bucket Corollaries -/

private lemma pairEquiv_preserve {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {Q : Fin P.t × Fin P.t → Prop}
    (hstep : ∀ u v, PairIncomp P m u v → (Q u ↔ Q v))
    {p q : Fin P.t × Fin P.t} (hpq : PairEquiv P m p q) : Q p ↔ Q q := by
  obtain ⟨r, c, hc0, hcl, hc⟩ := (pairEquiv_iff_exists_chain p q).mp hpq
  have hall : ∀ j : Fin (r + 1), Q (c 0) ↔ Q (c j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih => exact ih.trans (hstep _ _ (hc i))
  simpa [hc0, hcl] using hall (Fin.last r)

private lemma pairEquiv_eq_of_pairIncomp {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {f : Fin P.t × Fin P.t → ℝ}
    (hstep : ∀ u v, PairIncomp P m u v → f u = f v)
    {p q : Fin P.t × Fin P.t} (hpq : PairEquiv P m p q) : f p = f q := by
  obtain ⟨r, c, hc0, hcl, hc⟩ := (pairEquiv_iff_exists_chain p q).mp hpq
  have hall : ∀ j : Fin (r + 1), f (c 0) = f (c j) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (hstep _ _ (hc i))
  simpa [hc0, hcl] using hall (Fin.last r)

private lemma groupMin_sub_le_four_mul {k : ℕ} (hk : 1 ≤ k) {P : ColorPartition k}
    {m : Fin k → ℕ} (hm : Antitone m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k))
    {u v : Fin P.t × Fin P.t} (huv : PairIncomp P m u v) :
    (P.groupMin m u.1 : ℝ) + (P.groupMin m u.2 : ℝ) -
        (P.groupMin m v.1 : ℝ) - (P.groupMin m v.2 : ℝ) ≤
      4 * (4 ^ ((k - P.t) * k) : ℝ) := by
  have hsub := groupMin_sub_le_of_pairIncomp hm huv
  have hw1 : P.groupWidth m v.1 ≤ ∑ i : Fin P.t, P.groupWidth m i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v.1)
  have hw2 : P.groupWidth m v.2 ≤ ∑ i : Fin P.t, P.groupWidth m i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v.2)
  have hgeo := four_add_two_mul_sum_le k (k - P.t) hk
  have hint : (4 : ℤ) + P.groupWidth m v.1 + P.groupWidth m v.2 ≤
      ((4 * 4 ^ ((k - P.t) * k) : ℕ) : ℤ) := by
    exact_mod_cast (show 4 + P.groupWidth m v.1 + P.groupWidth m v.2 ≤
      4 * 4 ^ ((k - P.t) * k) by omega)
  have hle : ((P.groupMin m u.1 : ℤ) + P.groupMin m u.2 -
      (P.groupMin m v.1 + P.groupMin m v.2) : ℤ) ≤
      ((4 * 4 ^ ((k - P.t) * k) : ℕ) : ℤ) := hsub.trans hint
  have hreal : (((P.groupMin m u.1 : ℤ) + P.groupMin m u.2 -
      (P.groupMin m v.1 + P.groupMin m v.2) : ℤ) : ℝ) ≤ 4 * (4 ^ ((k - P.t) * k) : ℝ) := by
    have hcast : (((P.groupMin m u.1 : ℤ) + P.groupMin m u.2 -
        (P.groupMin m v.1 + P.groupMin m v.2) : ℤ) : ℝ) ≤
        (((4 * 4 ^ ((k - P.t) * k) : ℕ) : ℤ) : ℝ) := by exact_mod_cast hle
    simpa using hcast
  push_cast at hreal
  linarith

/-- Repaired real linear approximation lemma (`main.tex:L329-332`): under greedy stability and
the greedy total-width bound, there exist strictly decreasing real weights `a : Fin P.t → ℝ`
that equate sums on every `PairEquiv` class and preserve `PairGt` weakly
(`PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2`). -/
theorem exists_approx_weights {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} (ht : 2 ≤ P.t)
    {m : Fin k → ℕ} (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    ∃ a : Fin P.t → ℝ,
      StrictAnti a ∧
      (∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2) ∧
      (∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2) := by
  classical
  let b : Fin P.t → ℤ := fun i ↦ (P.groupMin m i : ℤ)
  let E : ℝ := 4 * (4 ^ ((k - P.t) * k) : ℝ)
  let B : ℝ := ((4 ^ ((k - P.t + 1) * k) : ℕ) : ℝ)
  let D : Matrix (ApproxRow P.t) (Fin P.t) ℤ := Matrix.of fun r j ↦
    match r with
    | .gap i => gapRow P.t i j
    | .incompFwd p q => condPairRow P.t (PairIncomp P m p q ∧ ¬ (p.1 = p.2 ∧ q.1 = q.2)) p q j
    | .incompBwd p q => condPairRow P.t (PairIncomp P m p q ∧ ¬ (p.1 = p.2 ∧ q.1 = q.2)) q p j
    | .gtOrder p q => condPairRow P.t (PairGt P m p q ∧ ¬ (p.1 = p.2 ∧ q.1 = q.2)) q p j
  let d : ApproxRow P.t → ℤ := fun r ↦
    match r with | .gap _ => -1 | .incompFwd _ _ => 0 | .incompBwd _ _ => 0 | .gtOrder _ _ => 0
  have hrow_sum : ∀ r : ApproxRow P.t, ∑ j : Fin P.t, D r j = 0 := fun r ↦ by
    cases r with
    | gap i => exact sum_gapRow P.t i
    | incompFwd p q => exact sum_condPairRow P.t _ p q
    | incompBwd p q => exact sum_condPairRow P.t _ q p
    | gtOrder p q => exact sum_condPairRow P.t _ q p
  have hrow_sq : ∀ r : ApproxRow P.t, ∑ j : Fin P.t, (D r j : ℝ) ^ 2 ≤ (6 : ℝ) := fun r ↦ by
    cases r with
    | gap i => dsimp [D]; rw [sum_sq_gapRow P.t i]; norm_num
    | incompFwd p q => exact sum_sq_condPairRow_le P.t fun h ↦ h.2
    | incompBwd p q => exact sum_sq_condPairRow_le P.t fun h h' ↦ h.2 ⟨h'.2, h'.1⟩
    | gtOrder p q => exact sum_sq_condPairRow_le P.t fun h h' ↦ h.2 ⟨h'.2, h'.1⟩
  have hneg : ∀ r : ApproxRow P.t, d r < 0 →
      (∑ j : Fin P.t, (D r j : ℝ) * (b j : ℝ)) < -B := fun r hr ↦ by
    cases r with
    | gap i =>
      dsimp [D]
      rw [dot_gapRow P.t i (fun j ↦ (b j : ℝ))]
      have hgap := gap_gt_of_lt hstable hm
        (show (⟨i.1, by have := i.isLt; omega⟩ : Fin P.t) <
          ⟨i.1 + 1, by have := i.isLt; omega⟩ from Nat.lt_succ_self i.1)
      have hmin := P.groupMin_le_groupMax hm ⟨i.1 + 1, by have := i.isLt; omega⟩
      have hsub := Nat.add_lt_of_lt_sub hgap
      rw [add_comm] at hsub
      have hcast : ((P.groupMin m ⟨i.1 + 1, by have := i.isLt; omega⟩ +
          4 ^ ((k - P.t + 1) * k) : ℕ) : ℝ) <
          (P.groupMin m ⟨i.1, by have := i.isLt; omega⟩ : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right hmin _) hsub
      dsimp [b, B]; push_cast at hcast ⊢; linarith
    | incompFwd _ _ => exact absurd hr (by simp [d])
    | incompBwd _ _ => exact absurd hr (by simp [d])
    | gtOrder _ _ => exact absurd hr (by simp [d])
  have herr : ∀ r : ApproxRow P.t, d r = 0 →
      (∑ j : Fin P.t, (D r j : ℝ) * (b j : ℝ)) ≤ E := fun r hr ↦ by
    have hE : 0 ≤ E := by positivity
    cases r with
    | gap _ => exact absurd hr (by simp [d])
    | incompFwd p q =>
      refine dot_condPairRow_le P.t hE fun h ↦ ?_
      dsimp [b, E]; push_cast
      exact groupMin_sub_le_four_mul (by omega) hm hwidth h.1
    | incompBwd p q =>
      refine dot_condPairRow_le P.t hE fun h ↦ ?_
      dsimp [b, E]; push_cast
      exact groupMin_sub_le_four_mul (by omega) hm hwidth (pairIncomp_symm h.1)
    | gtOrder p q =>
      refine dot_condPairRow_le P.t hE fun h ↦ ?_
      have hgt := (pairGt_iff_endpoints hm p q).mp h.1
      have h1 := P.groupMin_le_groupMax hm q.1
      have h2 := P.groupMin_le_groupMax hm q.2
      have hreal : ((P.groupMin m q.1 + P.groupMin m q.2 : ℕ) : ℝ) ≤
          ((P.groupMin m p.1 + P.groupMin m p.2 : ℕ) : ℝ) := by
        exact_mod_cast (show P.groupMin m q.1 + P.groupMin m q.2 ≤
          P.groupMin m p.1 + P.groupMin m p.2 by omega)
      dsimp [b]; push_cast at hreal ⊢; linarith
  obtain ⟨a, ha⟩ := exists_mulVec_le_of_intWitness ht D d b (C := 6) (B := B) (E := E)
    (by norm_num) (by positivity) (by positivity)
    hrow_sum hrow_sq (fun r ↦ by cases r <;> simp [d]) hneg herr
    (cramer_gap_ineq k P.t hk ht P.htk)
  have hanti : StrictAnti a := by
    have hpt : P.t = (P.t - 1) + 1 := by omega
    have hsub : StrictAnti (fun j : Fin ((P.t - 1) + 1) ↦ a (j.cast hpt.symm)) := by
      refine Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_
      have hrow := ha (ApproxRow.gap i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, D, d] at hrow
      rw [dot_gapRow P.t i a] at hrow
      have hs : i.succ.cast hpt.symm = (⟨i.1 + 1, by have := i.isLt; omega⟩ : Fin P.t) := rfl
      have hc : i.castSucc.cast hpt.symm = (⟨i.1, by have := i.isLt; omega⟩ : Fin P.t) := rfl
      rw [hs, hc]; push_cast at hrow; linarith
    exact fun x y hxy ↦ hsub (show x.cast hpt < y.cast hpt from hxy)
  have hincomp_le : ∀ p q : Fin P.t × Fin P.t, PairIncomp P m p q →
      a p.1 + a p.2 ≤ a q.1 + a q.2 := fun p q hpq ↦ by
    by_cases hdiag : p.1 = p.2 ∧ q.1 = q.2
    · have hpq' := (pairIncomp_iff P m p q).mp hpq
      have hpq1 : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
        · refine absurd (pairGt_of_le_le_ne hk hm hstable hwidth hlt.le ?_ ?_) hpq'.1
          · rw [← hdiag.1, ← hdiag.2]; exact hlt.le
          · intro h; exact hlt.ne (congrArg Prod.fst h)
        · exact heq
        · refine absurd (pairGt_of_le_le_ne hk hm hstable hwidth hgt.le ?_ ?_) hpq'.2
          · rw [← hdiag.1, ← hdiag.2]; exact hgt.le
          · intro h; exact hgt.ne (congrArg Prod.fst h)
      rw [← hdiag.1, ← hdiag.2, hpq1]
    · have hrow := ha (ApproxRow.incompFwd p q)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, D, d,
        Int.cast_zero] at hrow
      rw [dot_condPairRow_of_pos P.t ⟨hpq, hdiag⟩ p q a] at hrow
      linarith
  have heqv : ∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q →
      a p.1 + a p.2 = a q.1 + a q.2 := fun p q h ↦
    pairEquiv_eq_of_pairIncomp (f := fun u ↦ a u.1 + a u.2)
      (fun u v huv ↦ le_antisymm (hincomp_le u v huv) (hincomp_le v u (pairIncomp_symm huv))) h
  have hgt_le : ∀ p q : Fin P.t × Fin P.t, PairGt P m p q →
      a q.1 + a q.2 ≤ a p.1 + a p.2 := fun p q hpq ↦ by
    by_cases hdiag : p.1 = p.2 ∧ q.1 = q.2
    · have hend := (pairGt_iff_endpoints hm p q).mp hpq
      have hmax : P.groupMax m q.1 < P.groupMin m p.1 := by
        rw [← hdiag.1, ← hdiag.2] at hend; omega
      have hlt : p.1 < q.1 := by
        by_contra hnot
        have h1 := P.groupMin_le_groupMax hm p.1
        have h2 := P.groupMax_antitone hm (not_lt.mp hnot)
        omega
      have hlt_a : a q.1 < a p.1 := hanti hlt
      rw [← hdiag.1, ← hdiag.2]; linarith
    · have hrow := ha (ApproxRow.gtOrder p q)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, D, d,
        Int.cast_zero] at hrow
      rw [dot_condPairRow_of_pos P.t ⟨hpq, hdiag⟩ q p a] at hrow
      linarith
  exact ⟨a, hanti, heqv, hgt_le⟩

/-- Two pairs in the same bucket receive equal sums under `a`. -/
theorem bucketOf_eq_add_eq {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {a : Fin P.t → ℝ}
    (heq : ∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2)
    {p q : Fin P.t × Fin P.t} (hb : bucketOf P m p = bucketOf P m q) :
    a p.1 + a p.2 = a q.1 + a q.2 :=
  heq p q ((bucketOf_eq_iff p q).mp hb)

/-- Earlier buckets receive at least as large sums under `a` as later buckets. -/
theorem bucketOf_le_add_ge {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {a : Fin P.t → ℝ}
    (heq : ∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2)
    (hgt : ∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2)
    {p q : Fin P.t × Fin P.t} (hb : bucketOf P m p ≤ bucketOf P m q) :
    a q.1 + a q.2 ≤ a p.1 + a p.2 := by
  rcases lt_or_eq_of_le hb with hlt | heqb
  · exact hgt p q (pairGt_of_bucketOf_lt hlt)
  · exact le_of_eq (bucketOf_eq_add_eq heq heqb).symm

/-! ### 4. Counterexample to the Literal Biconditional Claim -/

private lemma discreteColorPartition_groupSize_eq_one (k : ℕ) (hk : 1 ≤ k)
    (i₀ : Fin (discreteColorPartition k hk).t) :
    (discreteColorPartition k hk).groupSize i₀ = 1 := by
  let P := discreteColorPartition k hk
  have ht : P.t = k := discreteColorPartition_t k hk
  have hsum : ∑ i : Fin P.t, P.groupSize i = k := P.sum_groupSize_eq
  have hpos : 0 < P.groupSize i₀ := P.groupSize_pos i₀
  have hsplit : ∑ i : Fin P.t, P.groupSize i =
      P.groupSize i₀ + ∑ i ∈ Finset.univ.erase i₀, P.groupSize i :=
    (Finset.add_sum_erase Finset.univ P.groupSize (Finset.mem_univ i₀)).symm
  rw [hsum] at hsplit
  have herase_ge : k - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, P.groupSize i := by
    have hcard : #(Finset.univ.erase i₀) = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin, ht]
    calc
      k - 1 = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp [hcard]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, P.groupSize i :=
          Finset.sum_le_sum fun i _ ↦ P.groupSize_pos i
  change P.groupSize i₀ = 1
  omega

private lemma discreteColorPartition_bd (k : ℕ) (hk : 1 ≤ k)
    (j : Fin ((discreteColorPartition k hk).t + 1)) :
    (discreteColorPartition k hk).bd j = j.1 := by
  let P := discreteColorPartition k hk
  induction j using Fin.induction with
  | zero => exact P.hbd0
  | succ i ih =>
    have hsz : P.groupSize i = 1 := discreteColorPartition_groupSize_eq_one k hk i
    have hsub := P.groupSize_eq_bd_sub i
    have hlt := P.bd_castSucc_lt_bd_succ i
    change P.bd i.castSucc = i.1 at ih
    change P.bd i.succ = i.1 + 1
    omega

private lemma discreteColorPartition_groupMin (k : ℕ) (hk : 1 ≤ k) (m : Fin k → ℕ)
    (i : Fin (discreteColorPartition k hk).t) :
    (discreteColorPartition k hk).groupMin m i =
      m (i.cast (discreteColorPartition_t k hk)) := by
  let P := discreteColorPartition k hk
  rw [P.groupMin_def]
  congr 1
  ext
  change P.bd i.succ - 1 = i.1
  rw [discreteColorPartition_bd k hk i.succ]
  simp

private lemma discreteColorPartition_groupMax (k : ℕ) (hk : 1 ≤ k) (m : Fin k → ℕ)
    (i : Fin (discreteColorPartition k hk).t) :
    (discreteColorPartition k hk).groupMax m i =
      m (i.cast (discreteColorPartition_t k hk)) := by
  let P := discreteColorPartition k hk
  rw [P.groupMax_def]
  congr 1
  ext
  change P.bd i.castSucc = i.1
  exact discreteColorPartition_bd k hk i.castSucc

private lemma exists_color_fn_succ {α : Type*} :
    ∀ (k : ℕ) (S : Finset α) (w : Fin (k + 1) → ℕ), ∑ i : Fin (k + 1), w i = #S →
      ∃ f : α → Fin (k + 1), ∀ i : Fin (k + 1), #{x ∈ S | f x = i} = w i
  | 0, S, w, hw => by
    refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    rw [Fin.sum_univ_one] at hw
    simp [hw]
  | k + 1, S, w, hw => by
    classical
    rw [Fin.sum_univ_succ] at hw
    have hw0 : w 0 ≤ #S := by omega
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hw0
    have hcard_add : #(S \ A) + #A = #S := Finset.card_sdiff_add_card_eq_card hAS
    have hw_rest : ∑ j : Fin (k + 1), w j.succ = #(S \ A) := by omega
    obtain ⟨g, hg⟩ := exists_color_fn_succ k (S \ A) (fun j ↦ w j.succ) hw_rest
    refine ⟨fun x ↦ if x ∈ A then 0 else (g x).succ, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hset :
          S.filter (fun x ↦ (if x ∈ A then (0 : Fin (k + 2)) else (g x).succ) = 0) = A := by
        ext x
        simp only [Finset.mem_filter]
        by_cases hxA : x ∈ A
        · simp [hxA, hAS hxA]
        · simp [hxA, Fin.succ_ne_zero]
      rw [hset, hAcard]
    · have hset :
          S.filter (fun x ↦ (if x ∈ A then (0 : Fin (k + 2)) else (g x).succ) = j.succ) =
            (S \ A).filter (fun x ↦ g x = j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        by_cases hxA : x ∈ A
        · simp [hxA, (Fin.succ_ne_zero j).symm]
        · simp [hxA, Fin.succ_inj]
      rw [hset, hg j]

/-- Realization of any admissible colour-count profile `m : Fin k → ℕ` (`∑ i, m i = k * n` and
`∀ i, m i ≤ n * (2 * n * k - 1)`) as the matching edge counts of a perfect matching `M` in a
colour-balanced `k`-edge-colouring `c` of `K_{2kn}`. -/
theorem exists_colorBalanced_perfectMatching_with_counts {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (m : Fin k → ℕ) (hsum : ∑ i : Fin k, m i = k * n)
    (hle : ∀ i : Fin k, m i ≤ n * (2 * n * k - 1)) :
    ∃ (c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k))
      (M : (⊤ : SimpleGraph (Fin (2 * k * n))).Subgraph),
      c.IsColorBalanced ∧ M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj] (i : Fin k), c.subgraphEdgeCount M i = m i := by
  classical
  let V := Fin (2 * k * n)
  have hV : Fintype.card V = 2 * k * n := Fintype.card_fin _
  let c₀ : TopEdgeLabeling V (Fin 1) := fun _ ↦ 0
  obtain ⟨M, hM, -, -⟩ := exists_min_weightSqSum_perfectMatching hn hk hV c₀
  let E₁ : Finset (⊤ : SimpleGraph V).edgeSet :=
    Finset.univ.filter fun e ↦ (e : Sym2 V) ∈ M.edgeSet
  let E₂ : Finset (⊤ : SimpleGraph V).edgeSet :=
    Finset.univ.filter fun e ↦ (e : Sym2 V) ∉ M.edgeSet
  have hE₁_card : #E₁ = k * n := by
    have h1 := c₀.subgraphEdgeCount_eq_card_filter_edgeSet M 0
    have h2 := c₀.sum_subgraphEdgeCount_eq_card_edgeFinset M
    rw [Fin.sum_univ_one] at h2
    have h3 : 2 * #M.spanningCoe.edgeFinset = 2 * (k * n) := by
      rw [SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM, hV, mul_assoc]
    have hfilt : #{e : (⊤ : SimpleGraph V).edgeSet | (e : Sym2 V) ∈ M.edgeSet ∧ c₀ e = 0} = #E₁ :=
      congrArg Finset.card (by ext e; simp [E₁, c₀])
    omega
  have hpart : #E₁ + #E₂ = #(⊤ : SimpleGraph V).edgeFinset := by
    dsimp only [E₁, E₂]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, SimpleGraph.edgeFinset_card]
  have htop : #(⊤ : SimpleGraph V).edgeFinset = k * n * (2 * n * k - 1) := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV, Nat.choose_two_right,
      show 2 * k * n - 1 = 2 * n * k - 1 by congr 1; ring,
      show 2 * k * n * (2 * n * k - 1) = 2 * (k * n * (2 * n * k - 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  have hsum₂ : ∑ i : Fin k, (n * (2 * n * k - 1) - m i) = #E₂ := by
    have hadd :
        (∑ i : Fin k, (n * (2 * n * k - 1) - m i)) + ∑ i : Fin k, m i =
          ∑ _i : Fin k, n * (2 * n * k - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      show k * (n * (2 * n * k - 1)) = k * n * (2 * n * k - 1) by ring] at hadd
    omega
  have hk_eq : (k - 1) + 1 = k := by omega
  let eFin : Fin ((k - 1) + 1) ≃ Fin k := (Fin.castOrderIso hk_eq).toEquiv
  obtain ⟨f₁, hf₁⟩ := exists_color_fn_succ (k - 1) E₁ (fun j ↦ m (eFin j)) (by
    rw [Equiv.sum_comp eFin m, hsum, hE₁_card])
  obtain ⟨f₂, hf₂⟩ := exists_color_fn_succ (k - 1) E₂
    (fun j ↦ n * (2 * n * k - 1) - m (eFin j)) (by
      rw [Equiv.sum_comp eFin (fun i ↦ n * (2 * n * k - 1) - m i), hsum₂])
  let c : TopEdgeLabeling V (Fin k) := fun e ↦
    if (e : Sym2 V) ∈ M.edgeSet then eFin (f₁ e) else eFin (f₂ e)
  have hsub : ∀ i : Fin k, c.subgraphEdgeCount M i = m i := fun i ↦ by
    rw [c.subgraphEdgeCount_eq_card_filter_edgeSet M i]
    have hset : (Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦
          (e : Sym2 V) ∈ M.edgeSet ∧ c e = i) =
        E₁.filter (fun e ↦ f₁ e = eFin.symm i) := by
      ext e
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hce⟩
        refine ⟨hm, ?_⟩
        change (if (e : Sym2 V) ∈ M.edgeSet then eFin (f₁ e) else eFin (f₂ e)) = i at hce
        simp only [hm, ↓reduceIte] at hce
        exact eFin.eq_symm_apply.mpr hce
      · rintro ⟨hm, hf⟩
        refine ⟨hm, ?_⟩
        change (if (e : Sym2 V) ∈ M.edgeSet then eFin (f₁ e) else eFin (f₂ e)) = i
        simp only [hm, ↓reduceIte, hf, eFin.apply_symm_apply]
    rw [hset, hf₁ (eFin.symm i), eFin.apply_symm_apply]
  have hedge : ∀ i : Fin k, c.edgeCount i = n * (2 * n * k - 1) := fun i ↦ by
    rw [c.edgeCount_eq_subgraphEdgeCount_add_card_filter M i, hsub i]
    have hset : (Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦
          (e : Sym2 V) ∉ M.edgeSet ∧ c e = i) =
        E₂.filter (fun e ↦ f₂ e = eFin.symm i) := by
      ext e
      simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hce⟩
        refine ⟨hm, ?_⟩
        change (if (e : Sym2 V) ∈ M.edgeSet then eFin (f₁ e) else eFin (f₂ e)) = i at hce
        simp only [hm, ↓reduceIte] at hce
        exact eFin.eq_symm_apply.mpr hce
      · rintro ⟨hm, hf⟩
        refine ⟨hm, ?_⟩
        change (if (e : Sym2 V) ∈ M.edgeSet then eFin (f₁ e) else eFin (f₂ e)) = i
        simp only [hm, ↓reduceIte, hf, eFin.apply_symm_apply]
    rw [hset, hf₂ (eFin.symm i), eFin.apply_symm_apply, Nat.add_sub_of_le (hle i)]
  have hc_bal : c.IsColorBalanced :=
    (TopEdgeLabeling.isColorBalanced_iff_forall_edgeCount_eq c
      (by rw [hV]; ring) (Fintype.card_fin k) hk).mpr hedge
  refine ⟨c, M, hc_bal, hM, fun [dM : DecidableRel M.Adj] i ↦ ?_⟩
  rw [c.subgraphEdgeCount_congr_decidable M dM _ i]
  exact hsub i

/-- Base five-colour count sequence `[4233, 3200, 2067, 1030, 0]` (`∑ = 10530 = 5 * 2106`)
witnessing failure of the literal biconditional and strict `PairGt` preservation in the real linear
approximation lemma (`main.tex:L329-332`). -/
def approxObstructionCounts : Fin 5 → ℕ :=
  ![4233, 3200, 2067, 1030, 0]

/-- Value of `approxObstructionCounts` at colour `0`. -/
@[simp] theorem approxObstructionCounts_zero : approxObstructionCounts 0 = 4233 := by rfl

/-- Value of `approxObstructionCounts` at colour `1`. -/
@[simp] theorem approxObstructionCounts_one : approxObstructionCounts 1 = 3200 := by rfl

/-- Value of `approxObstructionCounts` at colour `2`. -/
@[simp] theorem approxObstructionCounts_two : approxObstructionCounts 2 = 2067 := by rfl

/-- Value of `approxObstructionCounts` at colour `3`. -/
@[simp] theorem approxObstructionCounts_three : approxObstructionCounts 3 = 1030 := by rfl

/-- Value of `approxObstructionCounts` at colour `4`. -/
@[simp] theorem approxObstructionCounts_four : approxObstructionCounts 4 = 0 := by rfl

/-- Discrete five-colour partition used in `counterexample_literal_approx_iff_false`. -/
abbrev approxObstructionPartition : ColorPartition 5 :=
  discreteColorPartition 5 (by decide)

private abbrev approxObstructionShifted (D : ℕ) (x : Fin 5) : ℕ :=
  approxObstructionCounts x + (4 - x.1) * D

private lemma approxObstructionShifted_obstruction (D : ℕ) :
    Antitone (approxObstructionShifted D) ∧
      approxObstructionPartition.IsGreedyStable (approxObstructionShifted D) ∧
      (∑ i : Fin approxObstructionPartition.t,
        approxObstructionPartition.groupWidth (approxObstructionShifted D) i ≤
          ∑ j ∈ Finset.Icc 1 (5 - approxObstructionPartition.t), 4 ^ (j * 5)) ∧
      (¬ ∃ a : Fin approxObstructionPartition.t → ℝ,
        ∀ p q : Fin approxObstructionPartition.t × Fin approxObstructionPartition.t,
          a p.1 + a p.2 = a q.1 + a q.2 ↔
            PairEquiv approxObstructionPartition (approxObstructionShifted D) p q) ∧
      (¬ ∃ a : Fin approxObstructionPartition.t → ℝ,
        (∀ p q : Fin approxObstructionPartition.t × Fin approxObstructionPartition.t,
          PairEquiv approxObstructionPartition (approxObstructionShifted D) p q →
            a p.1 + a p.2 = a q.1 + a q.2) ∧
        (∀ p q : Fin approxObstructionPartition.t × Fin approxObstructionPartition.t,
          PairGt approxObstructionPartition (approxObstructionShifted D) p q →
            a q.1 + a q.2 < a p.1 + a p.2)) := by
  let P := discreteColorPartition 5 (by decide)
  let m : Fin 5 → ℕ := fun x ↦ approxObstructionCounts x + (4 - x.1) * D
  have ht5 : P.t = 5 := discreteColorPartition_t 5 (by decide)
  have hm_anti : Antitone m := by
    intro i j hij
    have h0 : approxObstructionCounts j ≤ approxObstructionCounts i := by
      fin_cases i
      all_goals fin_cases j
      all_goals simp_all [approxObstructionCounts]
    have h1 : (4 - j.1) * D ≤ (4 - i.1) * D :=
      Nat.mul_le_mul_right D (by have := i.isLt; have := j.isLt; omega)
    dsimp only [m]
    omega
  have hgap5 : ∀ j : Fin 4,
      4 ^ 5 < m ⟨j.1, by omega⟩ - m ⟨j.1 + 1, by omega⟩ := by
    intro j
    have hbase : 4 ^ 5 < approxObstructionCounts ⟨j.1, by omega⟩ -
        approxObstructionCounts ⟨j.1 + 1, by omega⟩ := by
      fin_cases j <;> decide
    have hjlt : j.1 < 4 := j.isLt
    have hmul : (4 - j.1) * D = (4 - (j.1 + 1)) * D + D := by
      rw [show 4 - j.1 = (4 - (j.1 + 1)) + 1 by omega, add_mul, one_mul]
    dsimp only [m]
    change 4 ^ 5 < (approxObstructionCounts ⟨j.1, by omega⟩ + (4 - j.1) * D) -
      (approxObstructionCounts ⟨j.1 + 1, by omega⟩ + (4 - (j.1 + 1)) * D)
    rw [hmul]
    omega
  have hstable : P.IsGreedyStable m := by
    rw [ColorPartition.isGreedyStable_iff]
    right
    intro i hi
    have hexp : (5 - P.t + 1) * 5 = 5 := by rw [ht5]
    dsimp only [P]
    rw [hexp, discreteColorPartition_groupMin, discreteColorPartition_groupMax]
    have hi0 : (i.cast ht5).1 + 1 < 5 := by simpa [ht5] using hi
    have hcast : (⟨i.1 + 1, hi⟩ : Fin P.t).cast ht5 = ⟨(i.cast ht5).1 + 1, hi0⟩ := rfl
    rw [hcast]
    exact hgap5 ⟨(i.cast ht5).1, by omega⟩
  have hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤
      ∑ j ∈ Finset.Icc 1 (5 - P.t), 4 ^ (j * 5) := by
    have hzero : ∑ i : Fin P.t, P.groupWidth m i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ groupWidth_discreteColorPartition 5 (by decide) m i
    rw [hzero]
    exact Nat.zero_le _
  let e : Fin 5 → Fin P.t := fun i ↦ i.cast ht5.symm
  have he_cast : ∀ x : Fin 5, (e x).cast ht5 = x := fun x ↦ Fin.ext rfl
  have hincomp_cast : ∀ p q : Fin 5 × Fin 5,
      m p.1 + m p.2 ≤ m q.1 + m q.2 + 4 → m q.1 + m q.2 ≤ m p.1 + m p.2 + 4 →
      PairIncomp P m (e p.1, e p.2) (e q.1, e q.2) := by
    intro p q h1 h2
    rw [pairIncomp_iff_interval_overlap hm_anti]
    dsimp only [P]
    simp_rw [discreteColorPartition_groupMin, discreteColorPartition_groupMax, he_cast]
    exact ⟨h1, h2⟩
  have heqv1 : PairEquiv P m (e 0, e 4) (e 1, e 3) := by
    refine pairEquiv_of_pairIncomp (hincomp_cast (0, 4) (1, 3) ?_ ?_)
    · simp only [m, approxObstructionCounts_zero, approxObstructionCounts_four,
        approxObstructionCounts_one, approxObstructionCounts_three]
      change (4233 + 4 * D) + (0 + 0 * D) ≤ (3200 + 3 * D) + (1030 + 1 * D) + 4
      omega
    · simp only [m, approxObstructionCounts_zero, approxObstructionCounts_four,
        approxObstructionCounts_one, approxObstructionCounts_three]
      change (3200 + 3 * D) + (1030 + 1 * D) ≤ (4233 + 4 * D) + (0 + 0 * D) + 4
      omega
  have heqv2 : PairEquiv P m (e 1, e 2) (e 0, e 3) := by
    refine pairEquiv_of_pairIncomp (hincomp_cast (1, 2) (0, 3) ?_ ?_)
    · simp only [m, approxObstructionCounts_one, approxObstructionCounts_two,
        approxObstructionCounts_zero, approxObstructionCounts_three]
      change (3200 + 3 * D) + (2067 + 2 * D) ≤ (4233 + 4 * D) + (1030 + 1 * D) + 4
      omega
    · simp only [m, approxObstructionCounts_one, approxObstructionCounts_two,
        approxObstructionCounts_zero, approxObstructionCounts_three]
      change (4233 + 4 * D) + (1030 + 1 * D) ≤ (3200 + 3 * D) + (2067 + 2 * D) + 4
      omega
  have hgt24_33 : PairGt P m (e 2, e 4) (e 3, e 3) := by
    rw [pairGt_iff_endpoints hm_anti]
    dsimp only [P]
    simp_rw [discreteColorPartition_groupMin, discreteColorPartition_groupMax, he_cast]
    simp only [m, approxObstructionCounts_two, approxObstructionCounts_four,
      approxObstructionCounts_three]
    change (1030 + 1 * D) + (1030 + 1 * D) + 4 < (2067 + 2 * D) + (0 + 0 * D)
    omega
  have hnot_eqv24_33 : ¬ PairEquiv P m (e 2, e 4) (e 3, e 3) := by
    intro heqv3
    have hgap_all : ∀ x y : Fin 5, 2067 + 2 * D ≤ m x + m y ∨ m x + m y ≤ 2060 + 2 * D := by
      have hm2 : m 2 = 2067 + 2 * D := rfl
      have hm3 : m 3 = 1030 + 1 * D := rfl
      intro x y
      by_cases hx2 : x ≤ 2
      · left
        have hmx : m 2 ≤ m x := hm_anti hx2
        omega
      · by_cases hy2 : y ≤ 2
        · left
          have hmy : m 2 ≤ m y := hm_anti hy2
          omega
        · right
          have hx3 : (3 : Fin 5) ≤ x := Fin.le_def.mpr (by
            have hx' : ¬ x.1 ≤ 2 := hx2
            omega)
          have hy3 : (3 : Fin 5) ≤ y := Fin.le_def.mpr (by
            have hy' : ¬ y.1 ≤ 2 := hy2
            omega)
          have hmx : m x ≤ m 3 := hm_anti hx3
          have hmy : m y ≤ m 3 := hm_anti hy3
          omega
    have hincomp_pres : ∀ p q : Fin P.t × Fin P.t, PairIncomp P m p q →
        (2067 + 2 * D ≤ m (p.1.cast ht5) + m (p.2.cast ht5) ↔
          2067 + 2 * D ≤ m (q.1.cast ht5) + m (q.2.cast ht5)) := by
      intro p q hpq
      have hov := (pairIncomp_iff_interval_overlap hm_anti p q).mp hpq
      dsimp only [P] at hov
      simp_rw [discreteColorPartition_groupMin, discreteColorPartition_groupMax] at hov
      have hp := hgap_all (p.1.cast ht5) (p.2.cast ht5)
      have hq := hgap_all (q.1.cast ht5) (q.2.cast ht5)
      omega
    have hcontra := pairEquiv_preserve hincomp_pres heqv3
    have hL : 2067 + 2 * D ≤ m ((e 2).cast ht5) + m ((e 4).cast ht5) := by
      rw [he_cast, he_cast]
      simp only [m, approxObstructionCounts_two, approxObstructionCounts_four]
      change 2067 + 2 * D ≤ (2067 + 2 * D) + (0 + 0 * D)
      omega
    have hR : ¬ 2067 + 2 * D ≤ m ((e 3).cast ht5) + m ((e 3).cast ht5) := by
      rw [he_cast]
      simp only [m, approxObstructionCounts_three]
      change ¬ 2067 + 2 * D ≤ (1030 + 1 * D) + (1030 + 1 * D)
      omega
    exact hR (hcontra.mp hL)
  refine ⟨hm_anti, hstable, hwidth, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have hsum1 : a (e 0) + a (e 4) = a (e 1) + a (e 3) := (ha (e 0, e 4) (e 1, e 3)).mpr heqv1
    have hsum2 : a (e 1) + a (e 2) = a (e 0) + a (e 3) := (ha (e 1, e 2) (e 0, e 3)).mpr heqv2
    have hsum3 : a (e 2) + a (e 4) = a (e 3) + a (e 3) := by linarith
    exact hnot_eqv24_33 ((ha (e 2, e 4) (e 3, e 3)).mp hsum3)
  · rintro ⟨a, heq, hstrict⟩
    have hsum1 : a (e 0) + a (e 4) = a (e 1) + a (e 3) := heq (e 0, e 4) (e 1, e 3) heqv1
    have hsum2 : a (e 1) + a (e 2) = a (e 0) + a (e 3) := heq (e 1, e 2) (e 0, e 3) heqv2
    have hlt := hstrict (e 2, e 4) (e 3, e 3) hgt24_33
    linarith

/-- Shared-carrier counterexample to the literal biconditional and strict order preservation in the
real linear approximation lemma (`main.tex:L329-332`): under `k = 5`, discrete partition
`approxObstructionPartition`, antitone `m = approxObstructionCounts`, greedy stability, and zero
total width, no `a : Fin 5 → ℝ` satisfies `a i + a j = a i' + a j' ↔ (i, j) ≃ (i', j')`, and no
`PairEquiv`-respecting `a` strictly preserves `PairGt`. -/
theorem counterexample_literal_approx_iff_false :
    let P := approxObstructionPartition
    let m : Fin 5 → ℕ := approxObstructionCounts
    4 ≤ 5 ∧ 2 ≤ P.t ∧ Antitone m ∧ P.IsGreedyStable m ∧
      (∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (5 - P.t), 4 ^ (j * 5)) ∧
      (¬ ∃ a : Fin P.t → ℝ,
        ∀ p q : Fin P.t × Fin P.t, a p.1 + a p.2 = a q.1 + a q.2 ↔ PairEquiv P m p q) ∧
      (¬ ∃ a : Fin P.t → ℝ,
        (∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2) ∧
        (∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 < a p.1 + a p.2)) := by
  have h0 := approxObstructionShifted_obstruction 0
  have hm0 : approxObstructionShifted 0 = approxObstructionCounts := by
    ext x
    simp [approxObstructionShifted]
  rw [hm0] at h0
  exact ⟨by decide, by rw [discreteColorPartition_t]; decide, h0.1, h0.2.1, h0.2.2.1,
    h0.2.2.2.1, h0.2.2.2.2⟩

/-- Full graph-carrier counterexample to the literal biconditional in
`subsec:approximation-by-reals` (`main.tex:L329-332`): there exist `k = 5`, `n ≥ 1`, a
colour-balanced `5`-edge-colouring `c` of `K_{2kn}`, and a perfect matching `M` of `K_{2kn}` with
`4 ^ (k ^ 2) < c.matchingDiscrepancy M n`, antitone matching colour counts, and a greedy-stable
partition `P` with `2 ≤ P.t` and zero total width for which no `a : Fin P.t → ℝ` satisfies
`a i + a j = a i' + a j' ↔ (i, j) ≃ (i', j')` and no `PairEquiv`-respecting `a` strictly
preserves `PairGt`. -/
theorem counterexample_literal_approx_iff_graph :
    ∃ (k n : ℕ) (c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k))
      (M : (⊤ : SimpleGraph (Fin (2 * k * n))).Subgraph) (P : ColorPartition k),
      4 ≤ k ∧ 1 ≤ n ∧ 2 ≤ P.t ∧ c.IsColorBalanced ∧ M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          let m : Fin k → ℕ := fun j ↦ c.subgraphEdgeCount M j
          4 ^ (k ^ 2) < c.matchingDiscrepancy M n ∧
          Antitone m ∧ P.IsGreedyStable m ∧
          (∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) ∧
          (¬ ∃ a : Fin P.t → ℝ,
            ∀ p q : Fin P.t × Fin P.t, a p.1 + a p.2 = a q.1 + a q.2 ↔ PairEquiv P m p q) ∧
          (¬ ∃ a : Fin P.t → ℝ,
            (∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2) ∧
            (∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 < a p.1 + a p.2)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 4 ^ (5 ^ 2) ≤ D := ⟨4 ^ (5 ^ 2), le_rfl⟩
  let n : ℕ := 2106 + 2 * D
  let m₀ : Fin 5 → ℕ := approxObstructionShifted D
  have hobs := approxObstructionShifted_obstruction D
  have hm_vals : m₀ 0 = 4233 + 4 * D ∧ m₀ 1 = 3200 + 3 * D ∧ m₀ 2 = 2067 + 2 * D ∧
      m₀ 3 = 1030 + 1 * D ∧ m₀ 4 = 0 + 0 * D := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases hm_vals with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hsum : ∑ x : Fin 5, m₀ x = 5 * n := by
    rw [Fin.sum_univ_five, hm0, hm1, hm2, hm3, hm4]
    dsimp [n]
    omega
  have hle : ∀ x : Fin 5, m₀ x ≤ n * (2 * n * 5 - 1) := by
    intro x
    have hx : m₀ x ≤ 4233 + 4 * D := hm0 ▸ hobs.1 (Fin.zero_le x)
    have hn_bound : 4233 + 4 * D ≤ n * (2 * n * 5 - 1) := by
      have h10 : 10 ≤ 2 * n * 5 - 1 := by dsimp [n]; omega
      have hmul : n * 10 ≤ n * (2 * n * 5 - 1) := Nat.mul_le_mul_left n h10
      dsimp [n] at hmul ⊢
      omega
    exact hx.trans hn_bound
  obtain ⟨c, M, hc, hM, hcnt⟩ :=
    exists_colorBalanced_perfectMatching_with_counts (by decide) hn1 m₀ hsum hle
  let P : ColorPartition 5 := approxObstructionPartition
  refine ⟨5, n, c, M, P, by decide, hn1, by rw [discreteColorPartition_t]; decide, hc, hM,
    fun [DecidableRel M.Adj] ↦ ?_⟩
  have hm_eq : (fun j : Fin 5 ↦ c.subgraphEdgeCount M j) = m₀ := funext fun j ↦ hcnt j
  have hdisc : 4 ^ (5 ^ 2) < c.matchingDiscrepancy M n := by
    rw [c.matchingDiscrepancy_def M n]
    simp_rw [hcnt]
    rw [Fin.sum_univ_five, hm0, hm1, hm2, hm3, hm4]
    dsimp [n]
    omega
  dsimp only
  rw [hm_eq]
  exact ⟨hdisc, hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2⟩

/-- Concrete joint-hypothesis nonvacuity witness for `exists_approx_weights` and `lem_s_is_big_card`
with `k = 5, t = 4` (`P.t < k`), strictly positive total group width (`0 < ∑ groupWidth`), and at
least `7` equivalence-class buckets. -/
theorem nonvacuity_exists_approx_weights :
    let bd : Fin 5 → ℕ := ![0, 2, 3, 4, 5]
    let P : ColorPartition 5 :=
      ⟨4, by decide, by decide, bd, rfl, rfl, fun i j hij ↦ by revert i j hij; decide⟩
    let m : Fin 5 → ℕ := ![5000010, 5000000, 3500000, 2000000, 0]
    2 ≤ P.t ∧ P.t < 5 ∧ Antitone m ∧ P.IsGreedyStable m ∧
      0 < ∑ i : Fin P.t, P.groupWidth m i ∧
      (∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (5 - P.t), 4 ^ (j * 5)) ∧
      7 ≤ bucketCount P m ∧
      ∃ a : Fin P.t → ℝ,
        StrictAnti a ∧
        (∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2) ∧
        (∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2) := by
  intro bd P m
  have hm : Antitone m := fun i j hij ↦ by
    revert i j hij
    decide
  have hstable : P.IsGreedyStable m := by
    rw [ColorPartition.isGreedyStable_iff]
    right
    intro i hi
    rcases i with ⟨idx, _⟩
    have hlt4 : idx + 1 < 4 := hi
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨0, by decide⟩ - P.groupMax m ⟨1, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨1, by decide⟩ - P.groupMax m ⟨2, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨2, by decide⟩ - P.groupMax m ⟨3, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
  have hwidth_eq : ∑ i : Fin P.t, P.groupWidth m i = 10 := by
    change (∑ i : Fin 4, P.groupWidth m i) = 10
    simp only [Fin.sum_univ_four, P.groupWidth_def, P.groupMax_def, P.groupMin_def]
    decide
  have hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤
      ∑ j ∈ Finset.Icc 1 (5 - P.t), 4 ^ (j * 5) := by
    rw [hwidth_eq]
    decide
  have hs7 : 7 ≤ bucketCount P m :=
    lem_s_is_big_card (by decide) hm hstable hwidth
  exact ⟨by decide, by decide, hm, hstable, by rw [hwidth_eq]; decide, hwidth, hs7,
    exists_approx_weights (by decide) (by decide) hm hstable hwidth⟩

end Papers.arxiv_2410_07993
