module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "A combinatorial proof of
   Cramer's Rule", arXiv:2408.10282, https://arxiv.org/abs/2408.10282. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10282.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Field.Rat

import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Proof of Cramer's Rule: Involution, Cancellation, and Main Theorems

This module completes the formalization of Doron Zeilberger's combinatorial proof of Cramer's Rule
(`arXiv:2408.10282`) under standard Lean axioms, proving the good-guy summation identity,
Zeilberger's sign-reversing involution on bad guys, pair cancellation, the cleared and divided
forms of Cramer's Rule over commutative rings and fields, the unconditional symbolic formulation
for $n^2 + n$ commuting indeterminates, the bridge to Mathlib's `Matrix.mulVec_cramer`, and
concrete benchmark witnesses.

## Main declarations

* **Good-guy evaluation**:
  `Papers.arxiv_2408_10282.pairWeight_of_mem_goodGuys`,
  `Papers.arxiv_2408_10282.sum_pairWeight_goodGuys`: on $i$-good guys $[j, \pi]$ (where
  $\pi(j) = i$), the row-weighted functional simplifies to $b_i w_0(\pi)$, and summing over all
  $i$-good guys yields $b_i X_0$.
* **Sign-reversing involution and bad-guy cancellation**:
  `Papers.arxiv_2408_10282.badGuyInvolution`, `Papers.arxiv_2408_10282.badGuyInvolution_def`,
  `Papers.arxiv_2408_10282.badGuyInvolution_fst`,
  `Papers.arxiv_2408_10282.badGuyInvolution_snd`,
  `Papers.arxiv_2408_10282.badGuyInvolution_snd_old`,
  `Papers.arxiv_2408_10282.badGuyInvolution_snd_fst`,
  `Papers.arxiv_2408_10282.badGuyInvolution_snd_of_ne`,
  `Papers.arxiv_2408_10282.badGuyInvolution_involutive`,
  `Papers.arxiv_2408_10282.badGuyInvolution_mem_badGuys`,
  `Papers.arxiv_2408_10282.badGuyInvolution_ne_self_of_mem_badGuys`,
  `Papers.arxiv_2408_10282.neg_one_pow_invCount_badGuyInvolution`,
  `Papers.arxiv_2408_10282.odd_natAbs_sub_invCount_badGuyInvolution`,
  `Papers.arxiv_2408_10282.pairWeight_add_badGuyInvolution`,
  `Papers.arxiv_2408_10282.sum_pairWeight_badGuys`: Zeilberger's involution
  $T_i([j, \pi]) = [\pi^{-1}(i), \pi \circ (j \; \pi^{-1}(i))]$ preserves $i$-bad guys without
  fixed points, reverses the sign $(-1)^{\mathrm{inv}(\pi)}$, and cancels pairs of weights so
  that the bad-guy weight sum vanishes.
* **Cramer's Rule and Mathlib bridge**:
  `Papers.arxiv_2408_10282.cramer_cleared`,
  `Papers.arxiv_2408_10282.cramer_cleared_weightSum`,
  `Papers.arxiv_2408_10282.cramer_rule_of_isUnit`,
  `Papers.arxiv_2408_10282.cramer_rule`,
  `Papers.arxiv_2408_10282.CramerSymbol`,
  `Papers.arxiv_2408_10282.symbMatrix`,
  `Papers.arxiv_2408_10282.symbVec`,
  `Papers.arxiv_2408_10282.detWeightSum_symbMatrix_ne_zero`,
  `Papers.arxiv_2408_10282.cramer_rule_symbols`,
  `Papers.arxiv_2408_10282.mulVec_cramer_combinatorial`: the cleared identity
  $\sum_j A_{i, j} X_j = b_i X_0$ over any commutative ring, division when $X_0$ is a unit or
  nonzero in a field, the unconditional symbolic identity over
  `FractionRing (MvPolynomial (CramerSymbol n) ℤ)`, and the deduction of
  `A *ᵥ Matrix.cramer A b = A.det • b`.
* **Concrete benchmarks**:
  `Papers.arxiv_2408_10282.zeilberger_perm_51423_invCount`,
  `Papers.arxiv_2408_10282.cramer_witness_fin_two`,
  `Papers.arxiv_2408_10282.cramer_witness_fin_three`: verification of the paper's $5$-permutation
  inversion count example and explicit non-degenerate $2 \times 2$ and $3 \times 3$ rational
  linear systems.

## Source correspondence

* `main.tex` (`arXiv:2408.10282`, Doron Zeilberger, *A combinatorial
  proof of Cramer's Rule*):
  * **Definitions**: the concrete $5$-permutation inversion example `51423` corresponds to
    `zeilberger_perm_51423_invCount`.
  * **Theorem (Cramer)**: the symbolic formulation over $n^2 + n$ commuting symbols corresponds to
    `CramerSymbol`, `symbMatrix`, `symbVec`, `detWeightSum_symbMatrix_ne_zero`, and
    `cramer_rule_symbols`, while the field and unit-determinant versions correspond to
    `cramer_rule` and `cramer_rule_of_isUnit`.
  * **Combinatorial Proof**: the cleared identity corresponds to `cramer_cleared` and
    `cramer_cleared_weightSum`; Fact 1 corresponds to `pairWeight_of_mem_goodGuys` and
    `sum_pairWeight_goodGuys`; the involution $T_i$, parity reversal, and Fact 2 correspond to
    `badGuyInvolution` through `sum_pairWeight_badGuys`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_10282

open PaperLib.Equiv.Perm (invCount)

/-! ### Good-guy evaluation -/

section GoodGuys

variable {n : ℕ} {R : Type*} [CommRing R]

/-- On an $i$-good guy $p = (j, \pi) \in G_{n, i}$ (so $\pi(j) = i$), the row-weighted functional
`pairWeight A b i p` simplifies to `b i * weightZero A p.2`. -/
theorem pairWeight_of_mem_goodGuys (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    {i : Fin n} {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ goodGuys n i) :
    pairWeight A b i p = b i * weightZero A p.2 := by
  have hpi : p.2 p.1 = i := mem_goodGuys.mp hp
  rw [pairWeight_def, weightCol_def, weightZero_def, hpi]
  have hprod : A (p.2 p.1) p.1 * ∏ k ∈ Finset.univ.erase p.1, A (p.2 k) k =
      ∏ k : Fin n, A (p.2 k) k :=
    Finset.mul_prod_erase Finset.univ (fun k ↦ A (p.2 k) k) (Finset.mem_univ p.1)
  rw [hpi] at hprod
  calc A i p.1 * ((-1 : R) ^ invCount p.2 * b i * ∏ k ∈ Finset.univ.erase p.1, A (p.2 k) k)
      = b i * ((-1 : R) ^ invCount p.2 *
          (A i p.1 * ∏ k ∈ Finset.univ.erase p.1, A (p.2 k) k)) := by ring
    _ = b i * ((-1 : R) ^ invCount p.2 * ∏ k : Fin n, A (p.2 k) k) := by rw [hprod]

/-- Summing `pairWeight A b i` over the $i$-good guys `goodGuys n i` yields
`b i * detWeightSum A`. -/
theorem sum_pairWeight_goodGuys (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) :
    ∑ p ∈ goodGuys n i, pairWeight A b i p = b i * detWeightSum A := by
  have hcongr : ∑ p ∈ goodGuys n i, pairWeight A b i p =
      ∑ p ∈ goodGuys n i, b i * weightZero A p.2 :=
    Finset.sum_congr rfl fun _ hp ↦ pairWeight_of_mem_goodGuys A b hp
  have hbij : ∑ p ∈ goodGuys n i, b i * weightZero A p.2 =
      ∑ π : Equiv.Perm (Fin n), b i * weightZero A π := by
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro p₁ hp₁ p₂ hp₂ hπ
      have h1 : p₁.2 p₁.1 = i := mem_goodGuys.mp hp₁
      have h2 : p₂.2 p₂.1 = i := mem_goodGuys.mp hp₂
      rw [hπ] at h1
      exact Prod.ext (p₂.2.injective (h1.trans h2.symm)) hπ
    · intro π _
      refine ⟨(π.symm i, π), mem_goodGuys.mpr (π.apply_symm_apply i), rfl⟩
  rw [hcongr, hbij, ← Finset.mul_sum, ← detWeightSum_def]

end GoodGuys

/-! ### Zeilberger's sign-reversing involution and bad-guy cancellation -/

section BadGuys

/-- Zeilberger's sign-reversing involution $T_i$ on marked permutations
$\mathrm{Fin}\ n \times S_n$, sending $(j, \pi)$ to
$(\pi^{-1}(i), \pi \circ (j \; \pi^{-1}(i)))$. -/
def badGuyInvolution {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    Fin n × Equiv.Perm (Fin n) :=
  (p.2.symm i, p.2 * Equiv.swap p.1 (p.2.symm i))

/-- Definitional expansion of `badGuyInvolution`. -/
theorem badGuyInvolution_def {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    badGuyInvolution i p = (p.2.symm i, p.2 * Equiv.swap p.1 (p.2.symm i)) := rfl

/-- First coordinate of `badGuyInvolution i p`. -/
@[simp, grind =]
theorem badGuyInvolution_fst {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    (badGuyInvolution i p).1 = p.2.symm i := rfl

/-- Second coordinate of `badGuyInvolution i p`. -/
@[simp, grind =]
theorem badGuyInvolution_snd {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    (badGuyInvolution i p).2 = p.2 * Equiv.swap p.1 (p.2.symm i) := rfl

/-- Evaluating the transposed permutation `(badGuyInvolution i p).2` at the old index `p.1`
yields `i`. -/
theorem badGuyInvolution_snd_old {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    (badGuyInvolution i p).2 p.1 = i := by
  rw [badGuyInvolution_snd, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- Evaluating the transposed permutation `(badGuyInvolution i p).2` at the new index
`(badGuyInvolution i p).1` recovers `p.2 p.1`. -/
theorem badGuyInvolution_snd_fst {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n)) :
    (badGuyInvolution i p).2 (badGuyInvolution i p).1 = p.2 p.1 := by
  rw [badGuyInvolution_snd, badGuyInvolution_fst, Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- Outside `p.1` and `p.2.symm i`, the transposed permutation `(badGuyInvolution i p).2` agrees
with `p.2`. -/
theorem badGuyInvolution_snd_of_ne {n : ℕ} (i : Fin n) (p : Fin n × Equiv.Perm (Fin n))
    {k : Fin n} (hk1 : k ≠ p.1) (hk2 : k ≠ p.2.symm i) :
    (badGuyInvolution i p).2 k = p.2 k := by
  rw [badGuyInvolution_snd, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Zeilberger's map `badGuyInvolution i` is an involution on `Fin n × Equiv.Perm (Fin n)`. -/
theorem badGuyInvolution_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (badGuyInvolution i) := by
  intro p
  have hfst : (badGuyInvolution i (badGuyInvolution i p)).1 = p.1 := by
    rw [badGuyInvolution_fst]
    exact (badGuyInvolution i p).2.symm_apply_eq.mpr (badGuyInvolution_snd_old i p).symm
  have hsnd : (badGuyInvolution i (badGuyInvolution i p)).2 = p.2 := by
    rw [badGuyInvolution_snd, ← badGuyInvolution_fst, hfst, badGuyInvolution_snd,
      badGuyInvolution_fst, Equiv.swap_comm (p.2.symm i) p.1, mul_assoc, Equiv.swap_mul_self,
      mul_one]
  exact Prod.ext hfst hsnd

/-- Zeilberger's involution `badGuyInvolution i` maps `badGuys n i` into `badGuys n i`. -/
theorem badGuyInvolution_mem_badGuys {n : ℕ} {i : Fin n} {p : Fin n × Equiv.Perm (Fin n)}
    (hp : p ∈ badGuys n i) : badGuyInvolution i p ∈ badGuys n i := by
  rw [mem_badGuys, badGuyInvolution_snd_fst]
  exact mem_badGuys.mp hp

/-- Zeilberger's involution `badGuyInvolution i` has no fixed points in `badGuys n i`. -/
theorem badGuyInvolution_ne_self_of_mem_badGuys {n : ℕ} {i : Fin n}
    {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ badGuys n i) :
    badGuyInvolution i p ≠ p := by
  intro heq
  have h : (badGuyInvolution i p).2 p.1 = p.2 p.1 := congrArg (fun q ↦ q.2 p.1) heq
  rw [badGuyInvolution_snd_old] at h
  exact mem_badGuys.mp hp h.symm

private lemma neg_one_pow_invCount_badGuyInvolution_int {n : ℕ} {i : Fin n}
    {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ badGuys n i) :
    (-1 : ℤ) ^ invCount (badGuyInvolution i p).2 = - ((-1 : ℤ) ^ invCount p.2) := by
  have hne : p.1 ≠ p.2.symm i := fun h ↦
    mem_badGuys.mp hp (by rw [h, Equiv.apply_symm_apply])
  have hsign : Equiv.Perm.sign (badGuyInvolution i p).2 = - Equiv.Perm.sign p.2 := by
    rw [badGuyInvolution_snd, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, TauCeti.sign_eq_neg_one_pow_card_inversion,
    ← PaperLib.Equiv.Perm.invCount_def, ← PaperLib.Equiv.Perm.invCount_def] at hsign
  have hval := congrArg (Units.val : ℤˣ → ℤ) hsign
  simpa using hval

/-- Applying `badGuyInvolution i` to an $i$-bad guy negates the inversion sign
`(-1) ^ π.invCount` in any commutative ring `R`. -/
theorem neg_one_pow_invCount_badGuyInvolution {n : ℕ} {R : Type*} [CommRing R] {i : Fin n}
    {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ badGuys n i) :
    (-1 : R) ^ invCount (badGuyInvolution i p).2 = - ((-1 : R) ^ invCount p.2) := by
  have hcast := congrArg (Int.cast : ℤ → R) (neg_one_pow_invCount_badGuyInvolution_int hp)
  simpa using hcast

/-- The inversion counts of `p.2` and `(badGuyInvolution i p).2` differ by an odd integer for
every $i$-bad guy `p`. -/
theorem odd_natAbs_sub_invCount_badGuyInvolution {n : ℕ} {i : Fin n}
    {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ badGuys n i) :
    Odd (Int.natAbs ((invCount p.2 : ℤ) - (invCount (badGuyInvolution i p).2 : ℤ))) := by
  have hz := neg_one_pow_invCount_badGuyInvolution_int hp
  set a : ℕ := invCount p.2
  set b : ℕ := invCount (badGuyInvolution i p).2
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow] at hz
    omega
  · rw [Nat.even_iff] at ha
    rw [Nat.odd_iff] at hb ⊢
    omega
  · rw [Nat.odd_iff] at ha
    rw [Nat.even_iff] at hb
    rw [Nat.odd_iff]
    omega
  · rw [ha.neg_one_pow, hb.neg_one_pow] at hz
    omega

/-- For every $i$-bad guy `p`, the weights of `p` and `badGuyInvolution i p` cancel:
`pairWeight A b i p + pairWeight A b i (badGuyInvolution i p) = 0`. -/
theorem pairWeight_add_badGuyInvolution {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) {i : Fin n}
    {p : Fin n × Equiv.Perm (Fin n)} (hp : p ∈ badGuys n i) :
    pairWeight A b i p + pairWeight A b i (badGuyInvolution i p) = 0 := by
  let j : Fin n := p.1
  let π : Equiv.Perm (Fin n) := p.2
  let j' : Fin n := π.symm i
  let σ : Equiv.Perm (Fin n) := (badGuyInvolution i p).2
  have hne : j ≠ j' := by
    intro h
    have hp1 : p.1 = p.2.symm i := h
    exact mem_badGuys.mp hp (by rw [hp1, Equiv.apply_symm_apply])
  have hj'mem : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j'⟩
  have hjmem : j ∈ Finset.univ.erase j' := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
  have hprod1 : ∏ k ∈ Finset.univ.erase j, A (π k) k =
      A i j' * ∏ k ∈ (Finset.univ.erase j).erase j', A (π k) k := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k ↦ A (π k) k) hj'mem,
      π.apply_symm_apply]
  have hprod2 : ∏ k ∈ Finset.univ.erase j', A (σ k) k =
      A i j * ∏ k ∈ (Finset.univ.erase j).erase j', A (π k) k := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase j') (fun k ↦ A (σ k) k) hjmem,
      badGuyInvolution_snd_old]
    have herase : (Finset.univ.erase j').erase j = (Finset.univ.erase j).erase j' := by
      ext k
      simp [and_comm]
    rw [herase]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [badGuyInvolution_snd_of_ne i p hk.2.1 hk.1]
  have hw1 : pairWeight A b i p = (-1 : R) ^ invCount π *
      (A i j * A i j' * b (π j) * ∏ k ∈ (Finset.univ.erase j).erase j', A (π k) k) := by
    rw [pairWeight_def, weightCol_def]
    change A i j * ((-1 : R) ^ invCount π * b (π j) * ∏ k ∈ Finset.univ.erase j, A (π k) k) = _
    rw [hprod1]
    ring
  have hw2 : pairWeight A b i (badGuyInvolution i p) = - ((-1 : R) ^ invCount π) *
      (A i j * A i j' * b (π j) * ∏ k ∈ (Finset.univ.erase j).erase j', A (π k) k) := by
    rw [pairWeight_def, weightCol_def, badGuyInvolution_fst]
    change A i j' * ((-1 : R) ^ invCount σ * b (σ j') *
      ∏ k ∈ Finset.univ.erase j', A (σ k) k) = _
    have hσj' : σ j' = π j := badGuyInvolution_snd_fst i p
    rw [hσj', hprod2, neg_one_pow_invCount_badGuyInvolution hp]
    ring
  rw [hw1, hw2]
  ring

/-- The sum of `pairWeight A b i` over the $i$-bad guys `badGuys n i` vanishes. -/
theorem sum_pairWeight_badGuys {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) :
    ∑ p ∈ badGuys n i, pairWeight A b i p = 0 := by
  refine Finset.sum_involution (fun p _ ↦ badGuyInvolution i p)
    (fun _ hp ↦ pairWeight_add_badGuyInvolution A b hp)
    (fun _ hp _ ↦ badGuyInvolution_ne_self_of_mem_badGuys hp)
    (fun _ hp ↦ badGuyInvolution_mem_badGuys hp)
    (fun p _ ↦ badGuyInvolution_involutive i p)

end BadGuys

/-! ### Cramer's Rule and Mathlib bridge -/

section CramerRule

open scoped Matrix

/-- Cleared-denominator form of Cramer's Rule over any commutative ring `R`:
$\sum_{j} A_{i, j} X_j = b_i X_0$. -/
theorem cramer_cleared {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (b : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, A i j * colWeightSum A b j = b i * detWeightSum A := by
  rw [← sum_pairWeight_univ, sum_pairWeight_eq_goodGuys_add_badGuys,
    sum_pairWeight_goodGuys, sum_pairWeight_badGuys, add_zero]

/-- Unified `weightSum` form of the cleared Cramer identity:
$\sum_{j} A_{i, j} X_{j + 1} = b_i X_0$. -/
theorem cramer_cleared_weightSum {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (b : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, A i j * weightSum A b j.succ = b i * weightSum A b 0 := by
  simp only [weightSum_succ, weightSum_zero]
  exact cramer_cleared A b i

/-- Cramer's Rule over a commutative ring `R` whenever `detWeightSum A` is a unit. -/
theorem cramer_rule_of_isUnit {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (b : Fin n → R) (hX0 : IsUnit (detWeightSum A)) (i : Fin n) :
    ∑ j : Fin n, A i j * (colWeightSum A b j * (↑hX0.unit⁻¹ : R)) = b i := by
  calc ∑ j : Fin n, A i j * (colWeightSum A b j * (↑hX0.unit⁻¹ : R))
      = ∑ j : Fin n, (A i j * colWeightSum A b j) * (↑hX0.unit⁻¹ : R) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ j : Fin n, A i j * colWeightSum A b j) * (↑hX0.unit⁻¹ : R) :=
        (Finset.sum_mul Finset.univ _ _).symm
    _ = b i * (detWeightSum A * (↑hX0.unit⁻¹ : R)) := by
        rw [cramer_cleared, mul_assoc]
    _ = b i := by
        rw [hX0.mul_val_inv, mul_one]

/-- Cramer's Rule over any field `F` when `detWeightSum A ≠ 0`: `cramerSol A b` satisfies
$\sum_{j} A_{i, j} x_j = b_i$. -/
theorem cramer_rule {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F)
    (b : Fin n → F) (hX0 : detWeightSum A ≠ 0) (i : Fin n) :
    ∑ j : Fin n, A i j * cramerSol A b j = b i := by
  simp_rw [cramerSol_def, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, cramer_cleared,
    mul_assoc, mul_inv_cancel₀ hX0, mul_one]

/-- The indexing type of the $n^2 + n$ commuting indeterminates $a_{i, j}$ and $b_i$ in the
symbolic formulation of Cramer's Rule. -/
abbrev CramerSymbol (n : ℕ) : Type := Fin n × Fin n ⊕ Fin n

/-- The $n \times n$ matrix of commuting indeterminates over
`FractionRing (MvPolynomial (CramerSymbol n) ℤ)`. -/
noncomputable def symbMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (CramerSymbol n) ℤ)) :=
  Matrix.of fun i j ↦
    algebraMap (MvPolynomial (CramerSymbol n) ℤ)
      (FractionRing (MvPolynomial (CramerSymbol n) ℤ)) (MvPolynomial.X (Sum.inl (i, j)))

/-- Pointwise evaluation of `symbMatrix`. -/
@[simp, grind =]
theorem symbMatrix_apply (n : ℕ) (i j : Fin n) :
    symbMatrix n i j = algebraMap (MvPolynomial (CramerSymbol n) ℤ)
      (FractionRing (MvPolynomial (CramerSymbol n) ℤ)) (MvPolynomial.X (Sum.inl (i, j))) := rfl

/-- The $n$-vector of commuting indeterminates over
`FractionRing (MvPolynomial (CramerSymbol n) ℤ)`. -/
noncomputable def symbVec (n : ℕ) :
    Fin n → FractionRing (MvPolynomial (CramerSymbol n) ℤ) :=
  fun i ↦
    algebraMap (MvPolynomial (CramerSymbol n) ℤ)
      (FractionRing (MvPolynomial (CramerSymbol n) ℤ)) (MvPolynomial.X (Sum.inr i))

/-- Pointwise evaluation of `symbVec`. -/
@[simp, grind =]
theorem symbVec_apply (n : ℕ) (i : Fin n) :
    symbVec n i = algebraMap (MvPolynomial (CramerSymbol n) ℤ)
      (FractionRing (MvPolynomial (CramerSymbol n) ℤ)) (MvPolynomial.X (Sum.inr i)) := rfl

/-- The universal symbolic determinant weight sum `detWeightSum (symbMatrix n)` is nonzero in
`FractionRing (MvPolynomial (CramerSymbol n) ℤ)`. -/
theorem detWeightSum_symbMatrix_ne_zero (n : ℕ) :
    detWeightSum (symbMatrix n) ≠ 0 := by
  let R₀ := MvPolynomial (CramerSymbol n) ℤ
  let K := FractionRing R₀
  let A₀ : Matrix (Fin n) (Fin n) R₀ :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  have hmap : symbMatrix n = (algebraMap R₀ K).mapMatrix A₀ := by
    ext i j
    rfl
  rw [detWeightSum_eq_det, hmap, ← RingHom.map_det]
  intro hzero
  have hdet0 : A₀.det = 0 :=
    (map_eq_zero_iff (algebraMap R₀ K) (IsFractionRing.injective R₀ K)).mp hzero
  let φ : CramerSymbol n → ℤ := Sum.elim (fun p ↦ if p.1 = p.2 then 1 else 0) (fun _ ↦ 0)
  have heval1 : (MvPolynomial.eval φ).mapMatrix A₀ = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp [A₀, φ, Matrix.one_apply]
  have h10 : (1 : ℤ) = 0 := by
    rw [← Matrix.det_one (n := Fin n) (R := ℤ), ← heval1, ← RingHom.map_det, hdet0, map_zero]
  exact one_ne_zero h10

/-- Unconditional symbolic Cramer's Rule for $n^2 + n$ commuting indeterminates over
`FractionRing (MvPolynomial (CramerSymbol n) ℤ)`. -/
theorem cramer_rule_symbols (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, symbMatrix n i j * cramerSol (symbMatrix n) (symbVec n) j = symbVec n i :=
  cramer_rule (symbMatrix n) (symbVec n) (detWeightSum_symbMatrix_ne_zero n) i

/-- Combinatorial derivation of Mathlib's `Matrix.mulVec_cramer`:
`A *ᵥ Matrix.cramer A b = A.det • b` over any commutative ring `R`. -/
theorem mulVec_cramer_combinatorial {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    A *ᵥ Matrix.cramer A b = A.det • b := by
  ext i
  rw [Matrix.mulVec_apply, dotProduct]
  simp_rw [Matrix.row_apply, ← colWeightSum_eq_cramer]
  rw [cramer_cleared, detWeightSum_eq_det, Pi.smul_apply, smul_eq_mul, mul_comm]

end CramerRule

/-! ### Concrete paper benchmarks and intended-domain witnesses -/

section Witnesses

/-- The $5$-permutation corresponding to `51423` (sending
`0 ↦ 4, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1, 4 ↦ 2`) has `6` inversions. -/
theorem zeilberger_perm_51423_invCount :
    invCount (Equiv.swap (0 : Fin 5) 4 * Equiv.swap 4 2 *
      Equiv.swap 2 3 * Equiv.swap 3 1) = 6 := by
  rw [PaperLib.Equiv.Perm.invCount_eq_card_filter]
  decide

/-- Non-degenerate $2 \times 2$ rational linear system witness with `detWeightSum A ≠ 0`, exact
`cramerSol` evaluations, and verified linear equations. -/
theorem cramer_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (b : Fin 2 → ℚ),
      detWeightSum A ≠ 0 ∧
      cramerSol A b 0 = 11 / 5 ∧
      cramerSol A b 1 = 6 / 5 ∧
      ∀ i : Fin 2, ∑ j : Fin 2, A i j * cramerSol A b j = b i := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2
      | 0, 1 => 3
      | 1, 0 => 1
      | 1, 1 => 4
  let b : Fin 2 → ℚ := fun i ↦ match i with
    | 0 => 8
    | 1 => 7
  have hdet : detWeightSum A = 5 := by
    rw [detWeightSum_eq_det, Matrix.det_fin_two]
    norm_num [A]
  have hX0 : detWeightSum A ≠ 0 := by
    rw [hdet]
    norm_num
  refine ⟨A, b, hX0, ?_, ?_, cramer_rule A b hX0⟩
  · rw [cramerSol_def, hdet, colWeightSum_eq_cramer, Matrix.cramer_apply, Matrix.det_fin_two]
    norm_num [A, b]
  · rw [cramerSol_def, hdet, colWeightSum_eq_cramer, Matrix.cramer_apply, Matrix.det_fin_two]
    norm_num [A, b]

/-- Non-degenerate $3 \times 3$ rational linear system witness with `detWeightSum A ≠ 0`, exact
`cramerSol` evaluations, and verified linear equations. -/
theorem cramer_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (b : Fin 3 → ℚ),
      detWeightSum A ≠ 0 ∧
      cramerSol A b 0 = 8 / 9 ∧
      cramerSol A b 1 = 5 / 3 ∧
      cramerSol A b 2 = 14 / 9 ∧
      ∀ i : Fin 3, ∑ j : Fin 3, A i j * cramerSol A b j = b i := by
  let A : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 0, 2 => 1
      | 1, 0 => 1
      | 1, 1 => 3
      | 1, 2 => 2
      | 2, 0 => 1
      | 2, 1 => 0
      | 2, 2 => 2
  let b : Fin 3 → ℚ := fun i ↦ match i with
    | 0 => 5
    | 1 => 9
    | 2 => 4
  have hdet : detWeightSum A = 9 := by
    rw [detWeightSum_eq_det, Matrix.det_fin_three]
    norm_num [A]
  have hX0 : detWeightSum A ≠ 0 := by
    rw [hdet]
    norm_num
  refine ⟨A, b, hX0, ?_, ?_, ?_, cramer_rule A b hX0⟩
  · rw [cramerSol_def, hdet, colWeightSum_eq_cramer, Matrix.cramer_apply, Matrix.det_fin_three]
    norm_num [A, b]
  · rw [cramerSol_def, hdet, colWeightSum_eq_cramer, Matrix.cramer_apply, Matrix.det_fin_three]
    norm_num [A, b]
  · rw [cramerSol_def, hdet, colWeightSum_eq_cramer, Matrix.cramer_apply, Matrix.det_fin_three]
    norm_num [A, b]

end Witnesses

end Papers.arxiv_2408_10282
