module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.Ring

/-!
# Involutions and the Deodhar–Srinivasan Identity

This module formalizes the Galois numbers, the Goldman–Rota recurrence, involutions with the
Deodhar–Srinivasan crossing/span weight statistic, and the Deodhar–Srinivasan identity from
Section 2 of Jonathan D. Farley and Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"*
(`arXiv:2407.06559`):

1. **Galois numbers and the Goldman–Rota recurrence**: `galoisNumber`, base evaluations, the
   three-term `q`-binomial recurrence `qBinom_succ_succ_rec`, `galoisNumber_succ_succ` over an
   arbitrary commutative ring (and over `ℕ` for `1 ≤ q`), and identification with
   `Fintype.card (Submodule F (Fin n → F))` over a finite division ring or field `F`.
2. **Involutions and the Deodhar–Srinivasan statistic**: `involutionSet n`, 2-cycles
   `twoCycleFinset`, `arcSpan`, `invNumCycles`, crossings (`IsCrossing`, `crossingFinset`,
   `crossingNumber`), the bound `crossingNumber_le_sum_arcSpan`, the weight `invWeight`, and the
   concrete nine-element benchmark `[0,7][1,5][2,8][3,6]` of weight `13`.
3. **Point-deletion and pair-insertion API on involutions**: `insertFixed`, `restrictFixed`,
   `insertPair`, and `restrictPair`, together with cycle-count and weight formulas used both for
   the Deodhar–Srinivasan recurrence and for Biane's map to Motzkin paths.
4. **Deodhar–Srinivasan identity**: `qBinom_eq_sum_involution`, the Galois number expansion
   `galoisNumber_eq_sum_involution`, and the explicit `n = 5` polynomial expansion `qBinom_five_eq`.

## Main declarations

- `galoisNumber`, `galoisNumber_zero`, `galoisNumber_one`, `galoisNumber_two`,
  `qBinom_succ_succ_rec`, `galoisNumber_succ_succ`, `galoisNumber_succ_succ_nat`,
  `galoisNumber_card_eq_card_submodule`.
- `involutionSet`, `twoCycleFinset`, `arcSpan`, `invNumCycles`, `IsCrossing`, `crossingFinset`,
  `crossingNumber`, `crossingNumber_le_sum_arcSpan`, `invWeight`, `exampleInv9`,
  `invWeight_exampleInv9`.
- `insertFixed`, `restrictFixed`, `invWeight_insertFixed`, `insertPair`, `restrictPair`,
  `invWeight_insertPair`.
- `qBinom_eq_sum_involution`, `galoisNumber_eq_sum_involution`, `qBinom_five_eq`.

## Source correspondence

- `bp.tex`, Section 2 (Goldman–Rota recurrence `\label{gr}`,
  Deodhar–Srinivasan statistic, nine-element crossing benchmark, Theorem 2.2 / `\label{ds}` /
  `\label{mkst}`, and the `n = 5` polynomial expansion).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Finset

/-! ### Galois numbers and the Goldman–Rota recurrence -/

section GaloisNumbers

/-- The Galois number `G_q(n) = ∑_{k=0}^n \binom{n}{k}_q`, counting all subspaces of `F_q^n`
when `q = |F_q|`. -/
def galoisNumber {R : Type*} [Semiring R] (q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), qBinom q n k

/-- Definitional expansion of `galoisNumber`. -/
theorem galoisNumber_def {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    galoisNumber q n = ∑ k ∈ Finset.range (n + 1), qBinom q n k := by unfold galoisNumber; rfl

@[simp, grind =]
theorem galoisNumber_zero {R : Type*} [Semiring R] (q : R) : galoisNumber q 0 = 1 := by
  simp [galoisNumber_def]

@[simp, grind =]
theorem galoisNumber_one {R : Type*} [Semiring R] (q : R) : galoisNumber q 1 = 2 := by
  simp only [galoisNumber_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, qBinom_zero_right, qBinom_self]; norm_num

/-- Evaluation `G_q(2) = 3 + q` over any semiring. -/
theorem galoisNumber_two {R : Type*} [Semiring R] (q : R) : galoisNumber q 2 = 3 + q := by
  simp only [galoisNumber_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, qBinom_zero_right, qBinom_one_right, qBinom_self, pow_zero, pow_one]
  calc (1 : R) + (1 + q) + 1 = (1 + 1 + 1) + q := by ac_rfl
    _ = 3 + q := by norm_num

/-- Evaluation `G_q(2) = 2^2 + (q - 1) 2^0` over any commutative ring. -/
theorem galoisNumber_two_ring {R : Type*} [CommRing R] (q : R) :
    galoisNumber q 2 = 2 ^ 2 + (q - 1) * 2 ^ 0 := by rw [galoisNumber_two]; ring

/-- Evaluation `G_q(3) = 2^3 + (q - 1 + q^2 - 1) 2^1` over any commutative ring. -/
theorem galoisNumber_three_ring {R : Type*} [CommRing R] (q : R) :
    galoisNumber q 3 = 2 ^ 3 + (q - 1 + q ^ 2 - 1) * 2 ^ 1 := by
  simp only [galoisNumber_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, qBinom_zero_right, qBinom_self]
  have h32 : qBinom q 3 2 = qBinom q 3 1 := by simpa using qBinom_symm q (by decide : 1 ≤ 3)
  rw [h32, qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Semiring homomorphisms commute with `galoisNumber`. -/
theorem RingHom.map_galoisNumber {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (q : R) (n : ℕ) : f (galoisNumber q n) = galoisNumber (f q) n := by
  simp only [galoisNumber_def, map_sum, RingHom.map_qBinom]

/-- Three-term recurrence for Gaussian `q`-binomial coefficients over a commutative ring:
`\binom{n+2}{k+1}_q = \binom{n+1}{k+1}_q + \binom{n+1}{k}_q + (q^{n+1} - 1) \binom{n}{k}_q`. -/
theorem qBinom_succ_succ_rec {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinom q (n + 2) (k + 1) =
      qBinom q (n + 1) (k + 1) + qBinom q (n + 1) k + (q ^ (n + 1) - 1) * qBinom q n k := by
  cases k with
  | zero =>
    rw [qBinom_succ_succ_dual q (n + 1) 0, Nat.sub_zero, qBinom_zero_right, qBinom_zero_right,
      mul_one]; ring
  | succ k =>
    rcases lt_or_ge n (k + 1) with hlt | hle
    · rw [qBinom_eq_zero_of_lt q hlt, mul_zero, add_zero]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt2
      · rw [qBinom_self, qBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1)), qBinom_self, zero_add]
      · rw [qBinom_eq_zero_of_lt q (by omega : n + 2 < k + 2),
          qBinom_eq_zero_of_lt q (by omega : n + 1 < k + 2),
          qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt2), add_zero]
    · have h1 := qBinom_succ_succ q n k; have h2 := qBinom_succ_succ_dual q n k
      have h3 := qBinom_succ_succ_dual q (n + 1) (k + 1)
      rw [show n + 1 - (k + 1) = n - k by omega] at h3
      have hpow : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      calc qBinom q (n + 2) (k + 2)
          = q ^ (n - k) * q ^ (k + 1) * qBinom q n (k + 1) +
              q ^ (n - k) * qBinom q n k + qBinom q (n + 1) (k + 2) := by rw [h3, h1]; ring
        _ = qBinom q (n + 1) (k + 2) + qBinom q (n + 1) (k + 1) +
              (q ^ (n + 1) - 1) * qBinom q n (k + 1) := by rw [hpow, h2]; ring

/-- **Goldman–Rota recurrence** over an arbitrary commutative ring:
`G_q(n + 2) = 2 G_q(n + 1) + (q^{n+1} - 1) G_q(n)`. -/
theorem galoisNumber_succ_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    galoisNumber q (n + 2) =
      2 * galoisNumber q (n + 1) + (q ^ (n + 1) - 1) * galoisNumber q n := by
  rw [galoisNumber_def, Finset.sum_range_succ', qBinom_zero_right]
  simp_rw [qBinom_succ_succ_rec q n]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (n + 2), qBinom q (n + 1) (k + 1)) + 1 =
      galoisNumber q (n + 1) := by
    rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1)), add_zero,
      ← qBinom_zero_right q (n + 1), ← Finset.sum_range_succ', galoisNumber_def]
  have h3 : ∑ k ∈ Finset.range (n + 2), qBinom q n k = galoisNumber q n := by
    rw [galoisNumber_def, Finset.sum_range_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
      add_zero]
  rw [← h3, two_mul]; conv_rhs => lhs; lhs; rw [← h1]
  rw [galoisNumber_def]; ring

/-- Goldman–Rota recurrence over `ℕ` for `1 ≤ q`. -/
theorem galoisNumber_succ_succ_nat {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    galoisNumber q (n + 2) =
      2 * galoisNumber q (n + 1) + (q ^ (n + 1) - 1) * galoisNumber q n := by
  apply Int.natCast_inj.mp
  have hcast (m : ℕ) : ((galoisNumber q m : ℕ) : ℤ) = galoisNumber (q : ℤ) m := by
    simpa using RingHom.map_galoisNumber (Nat.castRingHom ℤ) q m
  have hpow : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q hq
  push_cast [hpow]; rw [hcast, hcast, hcast]; exact galoisNumber_succ_succ (q : ℤ) n

/-- Over a finite division ring (in particular a finite field) `F`,
`galoisNumber (Fintype.card F) n` equals the total number of subspaces of `Fin n → F`. -/
theorem galoisNumber_card_eq_card_submodule {F : Type*} [DivisionRing F] [Fintype F] (n : ℕ) :
    galoisNumber (Fintype.card F) n = Fintype.card (Submodule F (Fin n → F)) := by
  classical
  symm; rw [galoisNumber_def, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun b : Submodule F (Fin n → F) ↦ Module.finrank F b) (t := Finset.range (n + 1))
    (fun b _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le b))))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Submodule.card_finrank_eq, Module.finrank_fin_fun]

end GaloisNumbers

/-! ### Involutions and the Deodhar–Srinivasan statistic -/

section Involutions

/-- The finset `ℐ(n)` of all involutions in `S_n` (`Equiv.Perm (Fin n)`). -/
def involutionSet (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun δ : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, δ (δ i) = i

/-- Definitional characterization of `involutionSet`. -/
theorem involutionSet_def (n : ℕ) :
    involutionSet n = Finset.univ.filter fun δ : Equiv.Perm (Fin n) ↦
      ∀ i : Fin n, δ (δ i) = i := by unfold involutionSet; rfl

@[simp, grind =]
theorem mem_involutionSet_iff {n : ℕ} {δ : Equiv.Perm (Fin n)} :
    δ ∈ involutionSet n ↔ ∀ i : Fin n, δ (δ i) = i := by simp [involutionSet]

/-- Membership in `involutionSet n` is equivalent to `Function.Involutive δ`. -/
theorem mem_involutionSet_iff_involutive {n : ℕ} {δ : Equiv.Perm (Fin n)} :
    δ ∈ involutionSet n ↔ Function.Involutive δ := mem_involutionSet_iff

/-- Every involution `δ ∈ involutionSet n` equals its own inverse `δ.symm`. -/
theorem symm_eq_of_mem_involutionSet {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n) :
    δ.symm = δ :=
  Equiv.ext fun i ↦ δ.symm_apply_eq.mpr ((mem_involutionSet_iff.mp hδ i).symm)

/-- For an involution `δ ∈ involutionSet n`, `δ i = j` holds if and only if `δ j = i`. -/
theorem apply_eq_iff_of_mem_involutionSet {n : ℕ} {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ involutionSet n) (i j : Fin n) : δ i = j ↔ δ j = i := by
  constructor <;> rintro rfl <;> exact mem_involutionSet_iff.mp hδ _

/-- The identity permutation lies in `involutionSet n`. -/
theorem one_mem_involutionSet (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ involutionSet n := by simp

/-- The finset of 2-cycles `[i, j]` (`i < j` with `δ i = j`) of a permutation `δ`. -/
def twoCycleFinset {n : ℕ} (δ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ δ p.1 = p.2

/-- Definitional characterization of `twoCycleFinset`. -/
theorem twoCycleFinset_def {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    twoCycleFinset δ = Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ δ p.1 = p.2 := by unfold twoCycleFinset; rfl

@[simp, grind =]
theorem mem_twoCycleFinset_iff {n : ℕ} {δ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ twoCycleFinset δ ↔ p.1 < p.2 ∧ δ p.1 = p.2 := by simp [twoCycleFinset]

/-- Two 2-cycles in `twoCycleFinset δ` with the same initial point coincide. -/
theorem twoCycleFinset_fst_inj {n : ℕ} (δ : Equiv.Perm (Fin n)) {p q : Fin n × Fin n}
    (hp : p ∈ twoCycleFinset δ) (hq : q ∈ twoCycleFinset δ) (h : p.1 = q.1) : p = q := by
  rw [mem_twoCycleFinset_iff] at hp hq
  exact Prod.ext h (hp.2.symm.trans (congrArg δ h |>.trans hq.2))

/-- Distinct 2-cycles of an involution `δ ∈ involutionSet n` have pairwise disjoint endpoints. -/
theorem twoCycleFinset_disjoint_endpoints {n : ℕ} {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ involutionSet n) {p q : Fin n × Fin n} (hp : p ∈ twoCycleFinset δ)
    (hq : q ∈ twoCycleFinset δ) (hpq : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rw [mem_twoCycleFinset_iff] at hp hq
  have hp2 : δ p.2 = p.1 := (apply_eq_iff_of_mem_involutionSet hδ _ _).mp hp.2
  have hq2 : δ q.2 = q.1 := (apply_eq_iff_of_mem_involutionSet hδ _ _).mp hq.2
  have hpv : p.1.val < p.2.val := hp.1; have hqv : q.1.val < q.2.val := hq.1
  refine ⟨fun h ↦ hpq (twoCycleFinset_fst_inj δ (mem_twoCycleFinset_iff.mpr hp)
    (mem_twoCycleFinset_iff.mpr hq) h), fun h ↦ ?_, fun h ↦ ?_, fun h ↦
      hpq (Prod.ext (hp2.symm.trans (congrArg δ h |>.trans hq2)) h)⟩
  · have h' := hp.2.symm.trans (congrArg δ h |>.trans hq2)
    exact absurd (h ▸ hp.1) (not_lt_of_gt (h' ▸ hq.1))
  · have h' := hq.2.symm.trans (congrArg δ h.symm |>.trans hp2)
    exact absurd (h ▸ hp.1) (not_lt_of_gt (h' ▸ hq.1))

/-- The span of a 2-cycle `[i, j]` (`i < j`): `j - i - 1`. -/
def arcSpan {n : ℕ} (i j : Fin n) : ℕ := j.val - i.val - 1

/-- Definitional formula for `arcSpan`. -/
theorem arcSpan_def {n : ℕ} (i j : Fin n) : arcSpan i j = j.val - i.val - 1 := by
  unfold arcSpan; rfl

/-- When `i < j`, `arcSpan i j` counts the elements strictly between `i` and `j`. -/
theorem arcSpan_eq_card_Ioo {n : ℕ} {i j : Fin n} (hij : i < j) :
    arcSpan i j = #(Finset.univ.filter fun k : Fin n ↦ i < k ∧ k < j) := by
  rw [arcSpan_def, ← Finset.card_range (j.val - i.val - 1)]; symm
  refine Finset.card_bij (fun (k : Fin n) _ ↦ k.val - i.val - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_filter] at hk; have : i.val < k.val := hk.2.1; have : k.val < j.val := hk.2.2
      omega))
    (fun _ h₁ _ h₂ heq ↦ Fin.ext (by
      rw [Finset.mem_filter] at h₁ h₂; have : i.val < _ := h₁.2.1; have : i.val < _ := h₂.2.1
      omega))
    (fun r hr ↦ have : r < j.val - i.val - 1 := Finset.mem_range.mp hr
      have : i.val < j.val := hij; have := j.isLt
      ⟨⟨i.val + 1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩,
        by dsimp only; omega⟩)

/-- Number of 2-cycles `|δ|` of an involution `δ`. -/
def invNumCycles {n : ℕ} (δ : Equiv.Perm (Fin n)) : ℕ := #(twoCycleFinset δ)

/-- Definitional formula for `invNumCycles`. -/
theorem invNumCycles_def {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    invNumCycles δ = #(twoCycleFinset δ) := by unfold invNumCycles; rfl

/-- The number of 2-cycles of an involution `δ ∈ involutionSet n` satisfies `2 * |δ| ≤ n`. -/
theorem two_mul_invNumCycles_le {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n) :
    2 * invNumCycles δ ≤ n := by
  let f : Fin n × Fin n ⊕ Fin n × Fin n → Fin n := Sum.elim Prod.fst Prod.snd
  have hinj : Set.InjOn f ↑((twoCycleFinset δ).disjSum (twoCycleFinset δ)) := by
    intro x hx y hy hxy
    rcases x with a | a <;> rcases y with b | b <;>
      simp only [Finset.mem_coe, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hx hy
    · exact congrArg Sum.inl (twoCycleFinset_fst_inj δ hx hy hxy)
    · by_cases h : a = b
      · subst h; exact absurd hxy (Fin.ne_of_lt (mem_twoCycleFinset_iff.mp hx).1)
      · exact absurd hxy (twoCycleFinset_disjoint_endpoints hδ hx hy h).2.1
    · by_cases h : a = b
      · subst h; exact absurd hxy.symm (Fin.ne_of_lt (mem_twoCycleFinset_iff.mp hx).1)
      · exact absurd hxy (twoCycleFinset_disjoint_endpoints hδ hx hy h).2.2.1
    · by_cases h : a = b
      · rw [h]
      · exact absurd hxy (twoCycleFinset_disjoint_endpoints hδ hx hy h).2.2.2
  have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, ← two_mul] at hle; exact hle

/-- Two 2-cycles `a = [i, j]` and `b = [k, l]` form a crossing iff `i < k < j < l` or
`k < i < l < j`. -/
def IsCrossing {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)

/-- Decidability instance for `IsCrossing`. -/
instance instDecidableIsCrossing {n : ℕ} (a b : Fin n × Fin n) : Decidable (IsCrossing a b) :=
  inferInstanceAs (Decidable ((a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨
    (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)))

/-- Definitional formula for `IsCrossing`. -/
theorem isCrossing_def {n : ℕ} (a b : Fin n × Fin n) :
    IsCrossing a b = ((a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨
      (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)) := by unfold IsCrossing; rfl

@[simp, grind =]
theorem isCrossing_iff {n : ℕ} {a b : Fin n × Fin n} :
    IsCrossing a b ↔ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨
      (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2) := by rw [isCrossing_def]

/-- `IsCrossing` is symmetric in its two 2-cycle arguments. -/
theorem isCrossing_symm {n : ℕ} {a b : Fin n × Fin n} : IsCrossing a b ↔ IsCrossing b a := by
  simp [isCrossing_iff, or_comm]

/-- Canonical ordered pairs `(a, b)` of crossing 2-cycles in `δ` with `a.1 < b.1`. -/
def crossingFinset {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (twoCycleFinset δ ×ˢ twoCycleFinset δ).filter fun ab ↦
    ab.1.1 < ab.2.1 ∧ ab.2.1 < ab.1.2 ∧ ab.1.2 < ab.2.2

/-- Definitional characterization of `crossingFinset`. -/
theorem crossingFinset_def {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    crossingFinset δ = (twoCycleFinset δ ×ˢ twoCycleFinset δ).filter fun ab ↦
      ab.1.1 < ab.2.1 ∧ ab.2.1 < ab.1.2 ∧ ab.1.2 < ab.2.2 := by unfold crossingFinset; rfl

@[simp, grind =]
theorem mem_crossingFinset_iff {n : ℕ} {δ : Equiv.Perm (Fin n)}
    {ab : (Fin n × Fin n) × (Fin n × Fin n)} :
    ab ∈ crossingFinset δ ↔
      (ab.1 ∈ twoCycleFinset δ ∧ ab.2 ∈ twoCycleFinset δ) ∧
        ab.1.1 < ab.2.1 ∧ ab.2.1 < ab.1.2 ∧ ab.1.2 < ab.2.2 := by simp [crossingFinset]

/-- The crossing number `c(δ)` of an involution `δ`. -/
def crossingNumber {n : ℕ} (δ : Equiv.Perm (Fin n)) : ℕ := #(crossingFinset δ)

/-- Definitional formula for `crossingNumber`. -/
theorem crossingNumber_def {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    crossingNumber δ = #(crossingFinset δ) := by unfold crossingNumber; rfl

/-- `crossingNumber δ` equals the number of unordered 2-element sets `{a, b}` of 2-cycles of `δ`
that satisfy `IsCrossing a b`. -/
theorem crossingNumber_eq_card_powersetCard {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    crossingNumber δ =
      #((twoCycleFinset δ).powersetCard 2 |>.filter fun s ↦
        ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ IsCrossing a b) := by
  rw [crossingNumber_def]
  refine Finset.card_bij (fun ab _ ↦ ({ab.1, ab.2} : Finset (Fin n × Fin n)))
    (fun ⟨a, b⟩ hab ↦ by
      rw [mem_crossingFinset_iff] at hab
      have hne : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab.2.1
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hab.1.1, Finset.singleton_subset_iff.mpr hab.1.2⟩,
        Finset.card_pair hne⟩, a, Finset.mem_insert_self _ _, b,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, Or.inl hab.2⟩)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
      rw [mem_crossingFinset_iff] at h₁ h₂
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset _) := heq ▸ Finset.mem_insert_self _ _
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset _) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
        first | rfl | exact absurd h₁.2.1 (lt_irrefl _) |
          exact absurd (h₁.2.1.trans h₂.2.1) (lt_irrefl _))
    (fun s hs ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rcases hs with ⟨⟨hsub, _⟩, a, ha, b, hb, hne, hcross⟩
      have hs_eq : s = {a, b} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
        (by rw [Finset.card_pair hne]; omega)).symm
      rcases hcross with h1 | h2
      · exact ⟨(a, b), by simp [hsub ha, hsub hb, h1], hs_eq.symm⟩
      · exact ⟨(b, a), by simp [hsub hb, hsub ha, h2], by rw [hs_eq, Finset.pair_comm]⟩)

/-- For every permutation `δ`,
`crossingNumber δ ≤ ∑ p ∈ twoCycleFinset δ, arcSpan p.1 p.2`. -/
theorem crossingNumber_le_sum_arcSpan {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    crossingNumber δ ≤ ∑ p ∈ twoCycleFinset δ, arcSpan p.1 p.2 := by
  rw [crossingNumber_def, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := twoCycleFinset δ) (fun _ h ↦ Finset.mem_coe.mpr (mem_crossingFinset_iff.mp h).1.1)]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [arcSpan_eq_card_Ioo (mem_twoCycleFinset_iff.mp ha).1]
  refine Finset.card_le_card_of_injOn (fun ab ↦ ab.2.1) (fun ab hab ↦ ?_) (fun _ h₁ _ h₂ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_crossingFinset_iff] at hab ⊢
    exact ⟨Finset.mem_univ _, hab.2 ▸ hab.1.2.1, hab.2 ▸ hab.1.2.2.1⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_crossingFinset_iff] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) (twoCycleFinset_fst_inj δ h₁.1.1.2 h₂.1.1.2 h)

/-- The Deodhar–Srinivasan weight `w(δ) = (∑_{[i,j]} span([i,j])) - c(δ)` of `δ`. -/
def invWeight {n : ℕ} (δ : Equiv.Perm (Fin n)) : ℕ :=
  (∑ p ∈ twoCycleFinset δ, arcSpan p.1 p.2) - crossingNumber δ

/-- Definitional formula for `invWeight`. -/
theorem invWeight_def {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    invWeight δ = (∑ p ∈ twoCycleFinset δ, arcSpan p.1 p.2) - crossingNumber δ := by
  unfold invWeight; rfl

private lemma twoCycleFinset_one (n : ℕ) : twoCycleFinset (1 : Equiv.Perm (Fin n)) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.1.ne h.2

@[simp, grind =]
theorem invNumCycles_one (n : ℕ) : invNumCycles (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [invNumCycles_def, twoCycleFinset_one]

@[simp, grind =]
theorem crossingNumber_one (n : ℕ) : crossingNumber (1 : Equiv.Perm (Fin n)) = 0 := by
  have h := crossingNumber_le_sum_arcSpan (1 : Equiv.Perm (Fin n))
  rw [twoCycleFinset_one, Finset.sum_empty] at h; omega

@[simp, grind =]
theorem invWeight_one (n : ℕ) : invWeight (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [invWeight_def, twoCycleFinset_one]

/-- An involution `δ ∈ involutionSet n` with no 2-cycles is the identity permutation. -/
theorem eq_one_of_invNumCycles_eq_zero {n : ℕ} {δ : Equiv.Perm (Fin n)}
    (hδ : δ ∈ involutionSet n) (h0 : invNumCycles δ = 0) : δ = 1 := by
  simp only [invNumCycles_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_twoCycleFinset_iff] at h0
  ext i; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h0 (δ i, i) ⟨hlt, (apply_eq_iff_of_mem_involutionSet hδ _ _).mp rfl⟩
  · exact h0 (i, δ i) ⟨hgt, rfl⟩

/-- Benchmark involution `[1,8][2,6][3,9][4,7] ∈ ℐ(9)`
(0-indexed `[0,7][1,5][2,8][3,6]`). -/
def exampleInv9 : Equiv.Perm (Fin 9) :=
  Equiv.swap 0 7 * Equiv.swap 1 5 * Equiv.swap 2 8 * Equiv.swap 3 6

/-- `exampleInv9` is an involution on `Fin 9`. -/
theorem exampleInv9_mem : exampleInv9 ∈ involutionSet 9 := by rw [mem_involutionSet_iff]; decide

/-- `exampleInv9` has `4` two-cycles. -/
theorem invNumCycles_exampleInv9 : invNumCycles exampleInv9 = 4 := by decide

/-- `exampleInv9` has `3` crossings. -/
theorem crossingNumber_exampleInv9 : crossingNumber exampleInv9 = 3 := by decide

/-- The Deodhar–Srinivasan weight of `exampleInv9` equals `13`. -/
theorem invWeight_exampleInv9 : invWeight exampleInv9 = 13 := by decide

end Involutions

/-! ### Restricting and extending involutions along point deletions -/

section InvolutionRestriction

/-- Extend a permutation `δ' : Equiv.Perm (Fin m)` to `Fin (m + 1)` by fixing `x₀`. -/
def insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.permCongr (finSuccEquiv' x₀).symm (Equiv.optionCongr δ')

/-- Definitional characterization of `insertFixed`. -/
theorem insertFixed_def {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    insertFixed x₀ δ' = Equiv.permCongr (finSuccEquiv' x₀).symm (Equiv.optionCongr δ') := by
  unfold insertFixed; rfl

@[simp]
theorem insertFixed_apply_self {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    insertFixed x₀ δ' x₀ = x₀ := by simp [insertFixed, Equiv.permCongr_apply]

@[simp]
theorem insertFixed_apply_succAbove {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m))
    (i : Fin m) : insertFixed x₀ δ' (x₀.succAbove i) = x₀.succAbove (δ' i) := by
  simp [insertFixed, Equiv.permCongr_apply]

/-- `insertFixed x₀` is injective on permutations of `Fin m`. -/
theorem insertFixed_injective {m : ℕ} (x₀ : Fin (m + 1)) :
    Function.Injective (insertFixed x₀ : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1))) :=
  fun _ _ hab ↦
    Equiv.optionCongr_injective ((Equiv.permCongr (finSuccEquiv' x₀).symm).injective hab)

theorem insertFixed_mem_involutionSet_iff {m : ℕ} (x₀ : Fin (m + 1))
    (δ' : Equiv.Perm (Fin m)) :
    insertFixed x₀ δ' ∈ involutionSet (m + 1) ↔ δ' ∈ involutionSet m := by
  simp only [mem_involutionSet_iff]
  refine ⟨fun h i ↦ Fin.succAbove_right_injective (p := x₀) ?_, fun h x ↦ ?_⟩
  · simpa [insertFixed_apply_succAbove] using h (x₀.succAbove i)
  · rcases eq_or_ne x x₀ with rfl | hx
    · simp [insertFixed_apply_self]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx; simp [insertFixed_apply_succAbove, h i]

/-- Restrict a permutation `δ : Equiv.Perm (Fin (m + 1))` by removing the point `x₀`. -/
def restrictFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) :=
  Equiv.removeNone (Equiv.permCongr (finSuccEquiv' x₀) δ)

/-- Definitional characterization of `restrictFixed`. -/
theorem restrictFixed_def {m : ℕ} (x₀ : Fin (m + 1)) (δ : Equiv.Perm (Fin (m + 1))) :
    restrictFixed x₀ δ = Equiv.removeNone (Equiv.permCongr (finSuccEquiv' x₀) δ) := by
  unfold restrictFixed; rfl

/-- When `δ x₀ = x₀`, extending `restrictFixed x₀ δ` at `x₀` recovers `δ`. -/
theorem insertFixed_restrictFixed {m : ℕ} {x₀ : Fin (m + 1)}
    {δ : Equiv.Perm (Fin (m + 1))} (hx : δ x₀ = x₀) :
    insertFixed x₀ (restrictFixed x₀ δ) = δ := by
  rw [insertFixed, restrictFixed]
  let σ : Equiv.Perm (Option (Fin m)) := Equiv.permCongr (finSuccEquiv' x₀) δ
  have hnone : σ none = none := by simp [σ, Equiv.permCongr_apply, hx]
  have hmap := map_equiv_removeNone σ; rw [hnone, Equiv.swap_self] at hmap
  change (Equiv.removeNone σ).optionCongr = 1 * σ at hmap
  rw [one_mul] at hmap; rw [hmap]; ext x; simp [σ, Equiv.permCongr_apply]

/-- Restricting `insertFixed x₀ δ'` at `x₀` recovers `δ'`. -/
theorem restrictFixed_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    restrictFixed x₀ (insertFixed x₀ δ') = δ' :=
  insertFixed_injective x₀ (insertFixed_restrictFixed (insertFixed_apply_self x₀ δ'))

private def prodSuccAboveEmb {m : ℕ} (x₀ : Fin (m + 1)) :
    (Fin m × Fin m) ↪ (Fin (m + 1) × Fin (m + 1)) :=
  ⟨Prod.map x₀.succAbove x₀.succAbove, fun _ _ h ↦ Prod.ext
    (Fin.succAbove_right_injective (congrArg Prod.fst h))
    (Fin.succAbove_right_injective (congrArg Prod.snd h))⟩

private lemma prodSuccAboveEmb_apply {m : ℕ} (x₀ : Fin (m + 1)) (p : Fin m × Fin m) :
    prodSuccAboveEmb x₀ p = (x₀.succAbove p.1, x₀.succAbove p.2) := rfl

private lemma twoCycleFinset_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    twoCycleFinset (insertFixed x₀ δ') = (twoCycleFinset δ').map (prodSuccAboveEmb x₀) := by
  ext ⟨u, v⟩
  simp only [mem_twoCycleFinset_iff, Finset.mem_map, prodSuccAboveEmb_apply, Prod.exists]
  constructor
  · rintro ⟨huv, hδ⟩
    rcases eq_or_ne u x₀ with rfl | hu
    · rw [insertFixed_apply_self] at hδ; exact absurd (hδ ▸ huv) (lt_irrefl _)
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hu; rcases eq_or_ne v x₀ with rfl | hv
      · rw [insertFixed_apply_succAbove] at hδ; exact absurd hδ (Fin.succAbove_ne _ (δ' a))
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hv; rw [insertFixed_apply_succAbove] at hδ
        exact ⟨a, b, ⟨(Fin.strictMono_succAbove x₀).lt_iff_lt.mp huv,
          Fin.succAbove_right_injective hδ⟩, rfl⟩
  · rintro ⟨a, b, ⟨hab, hδ'⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact ⟨(Fin.strictMono_succAbove x₀) hab, by rw [insertFixed_apply_succAbove, hδ']⟩

/-- Inserting a fixed point preserves `invNumCycles`. -/
theorem invNumCycles_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    invNumCycles (insertFixed x₀ δ') = invNumCycles δ' := by
  rw [invNumCycles_def, twoCycleFinset_insertFixed, Finset.card_map, invNumCycles_def]

/-- Inserting a fixed point preserves `crossingNumber`. -/
theorem crossingNumber_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    crossingNumber (insertFixed x₀ δ') = crossingNumber δ' := by
  rw [crossingNumber_def, crossingNumber_def, crossingFinset, crossingFinset,
    twoCycleFinset_insertFixed]; symm
  refine Finset.card_bij
    (fun ab _ ↦ (prodSuccAboveEmb x₀ ab.1, prodSuccAboveEmb x₀ ab.2))
    (fun ab h ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      have hs := Fin.strictMono_succAbove x₀
      exact ⟨⟨Finset.mem_map.mpr ⟨ab.1, h.1.1, rfl⟩, Finset.mem_map.mpr ⟨ab.2, h.1.2, rfl⟩⟩,
        hs h.2.1, hs h.2.2.1, hs h.2.2.2⟩)
    (fun _ _ _ _ heq ↦ Prod.ext ((prodSuccAboveEmb x₀).injective (congrArg Prod.fst heq))
      ((prodSuccAboveEmb x₀).injective (congrArg Prod.snd heq)))
    (fun ⟨u, v⟩ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at h
      rcases Finset.mem_map.mp h.1.1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp h.1.2 with ⟨b, hb, rfl⟩; have hs := Fin.strictMono_succAbove x₀
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
        hs.lt_iff_lt.mp h.2.1, hs.lt_iff_lt.mp h.2.2.1, hs.lt_iff_lt.mp h.2.2.2⟩, rfl⟩)

private lemma arcSpan_succAbove {m : ℕ} (x₀ : Fin (m + 1)) {a b : Fin m} (hab : a < b) :
    arcSpan (x₀.succAbove a) (x₀.succAbove b) =
      arcSpan a b + if x₀.succAbove a < x₀ ∧ x₀ < x₀.succAbove b then 1 else 0 := by
  by_cases ha : a.castSucc < x₀
  · rw [Fin.succAbove_of_castSucc_lt _ _ ha]
    by_cases hb : b.castSucc < x₀
    · rw [Fin.succAbove_of_castSucc_lt _ _ hb]; split_ifs with h
      · exact absurd (lt_trans h.2 hb) (lt_irrefl _)
      · simp [arcSpan_def]
    · have hb' := not_lt.mp hb; rw [Fin.succAbove_of_le_castSucc _ _ hb']; split_ifs with h
      · simp only [arcSpan_def, Fin.val_castSucc, Fin.val_succ]; omega
      · exact absurd ⟨ha, lt_of_le_of_lt hb' Fin.castSucc_lt_succ⟩ h
  · have hb' := le_trans (not_lt.mp ha) (Fin.castSucc_le_castSucc_iff.mpr hab.le)
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp ha), Fin.succAbove_of_le_castSucc _ _ hb']
    split_ifs with h
    · exact absurd (lt_trans Fin.castSucc_lt_succ h.1) ha
    · simp only [arcSpan_def, Fin.val_succ]; omega

private lemma sum_arcSpan_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    (∑ p ∈ twoCycleFinset (insertFixed x₀ δ'), arcSpan p.1 p.2) =
      (∑ p ∈ twoCycleFinset δ', arcSpan p.1 p.2) +
        ∑ p ∈ twoCycleFinset (insertFixed x₀ δ'), if p.1 < x₀ ∧ x₀ < p.2 then 1 else 0 := by
  rw [twoCycleFinset_insertFixed, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [prodSuccAboveEmb_apply]; exact arcSpan_succAbove x₀ (mem_twoCycleFinset_iff.mp hp).1

/-- Weight change under inserting a fixed point at `x₀`: `w(insertFixed x₀ δ')` equals `w(δ')`
plus the number of 2-cycles of `insertFixed x₀ δ'` straddling `x₀`. -/
theorem invWeight_insertFixed {m : ℕ} (x₀ : Fin (m + 1)) (δ' : Equiv.Perm (Fin m)) :
    invWeight (insertFixed x₀ δ') =
      invWeight δ' +
        #((twoCycleFinset δ').filter fun p ↦ x₀.succAbove p.1 < x₀ ∧ x₀ < x₀.succAbove p.2) := by
  rw [invWeight_def, invWeight_def, crossingNumber_insertFixed, sum_arcSpan_insertFixed,
    twoCycleFinset_insertFixed, Finset.sum_map, Finset.card_filter,
    Nat.sub_add_comm (crossingNumber_le_sum_arcSpan δ')]; simp_rw [prodSuccAboveEmb_apply]; rfl

private lemma lt_succ_of_lt {m : ℕ} {u v : Fin (m + 2)} (huv : u < v) : u.val < m + 1 := by
  have : u.val < v.val := huv; have := v.isLt; omega

/-- Extend `δ' : Equiv.Perm (Fin m)` to `Fin (m + 2)` by inserting the 2-cycle `[u, v]`. -/
def insertPair {m : ℕ} (u v : Fin (m + 2)) (huv : u < v) (δ' : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap u v * insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ')

/-- Definitional formula for `insertPair`. -/
theorem insertPair_def {m : ℕ} (u v : Fin (m + 2)) (huv : u < v) (δ' : Equiv.Perm (Fin m)) :
    insertPair u v huv δ' =
      Equiv.swap u v * insertFixed v
        (insertFixed ⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩ δ') := by
  unfold insertPair; rfl

private lemma succAbove_cast_val {m : ℕ} {u v : Fin (m + 2)} (huv : u < v) :
    v.succAbove ⟨u.val, lt_succ_of_lt huv⟩ = u := by
  rw [Fin.succAbove_of_castSucc_lt _ _ huv]; rfl

private lemma insertPair_base_apply_u {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) :
    insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ') u = u := by
  have hu := succAbove_cast_val huv; conv_lhs => arg 2; rw [← hu]
  rw [insertFixed_apply_succAbove, insertFixed_apply_self, hu]

private lemma insertPair_base_apply_v {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) :
    insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ') v = v :=
  insertFixed_apply_self v _

@[simp]
theorem insertPair_apply_u {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) : insertPair u v huv δ' u = v := by
  simp [insertPair, Equiv.Perm.mul_apply, insertPair_base_apply_u huv]

@[simp]
theorem insertPair_apply_v {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) : insertPair u v huv δ' v = u := by
  simp [insertPair, Equiv.Perm.mul_apply, insertPair_base_apply_v huv]

/-- Image under `insertPair u v huv δ'` of an embedded index from `Fin m`. -/
theorem insertPair_apply_emb {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) (i : Fin m) :
    insertPair u v huv δ'
        (v.succAbove ((⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩ :
          Fin (m + 1)).succAbove i)) =
      v.succAbove ((⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩ :
        Fin (m + 1)).succAbove (δ' i)) := by
  rw [insertPair, Equiv.Perm.mul_apply, insertFixed_apply_succAbove, insertFixed_apply_succAbove,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ Fin.succAbove_ne _ (δ' i)
      (Fin.succAbove_right_injective (h.trans (succAbove_cast_val huv).symm)))
      (Fin.succAbove_ne v _)]

/-- Away from `u` and `v`, `insertPair u v huv δ'` agrees with
`insertFixed v (insertFixed ⟨u.val, ...⟩ δ')`. -/
theorem insertPair_apply_of_ne {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) {x : Fin (m + 2)} (hxu : x ≠ u) (hxv : x ≠ v) :
    insertPair u v huv δ' x =
      insertFixed v
        (insertFixed ⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩ δ') x := by
  let τ := insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ')
  have hτu : τ x ≠ u := fun h ↦ hxu (τ.injective (h.trans (insertPair_base_apply_u huv δ').symm))
  have hτv : τ x ≠ v := fun h ↦ hxv (τ.injective (h.trans (insertPair_base_apply_v huv δ').symm))
  rw [insertPair, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτu hτv]

/-- `insertPair u v huv` is injective on permutations of `Fin m`. -/
theorem insertPair_injective {m : ℕ} {u v : Fin (m + 2)} (huv : u < v) :
    Function.Injective (insertPair u v huv : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2))) :=
  fun _ _ hab ↦ insertFixed_injective _ (insertFixed_injective _ (mul_left_cancel hab))

theorem insertPair_mem_involutionSet_iff {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) :
    insertPair u v huv δ' ∈ involutionSet (m + 2) ↔ δ' ∈ involutionSet m := by
  have hcomm : Commute (Equiv.swap u v)
      (insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ')) := by
    ext x; simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne x u with rfl | hxu
    · rw [insertPair_base_apply_u huv, Equiv.swap_apply_left, insertPair_base_apply_v huv]
    · rcases eq_or_ne x v with rfl | hxv
      · rw [insertPair_base_apply_v huv, Equiv.swap_apply_right, insertPair_base_apply_u huv]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        have hp := insertPair_apply_of_ne huv δ' hxu hxv
        rw [insertPair, Equiv.Perm.mul_apply] at hp; rw [hp]
  constructor
  · intro h; rw [mem_involutionSet_iff] at h ⊢; intro i
    have h1 := h (v.succAbove ((⟨u.val, lt_succ_of_lt huv⟩ : Fin (m + 1)).succAbove i))
    rw [insertPair_apply_emb huv, insertPair_apply_emb huv] at h1
    exact Fin.succAbove_right_injective (Fin.succAbove_right_injective h1)
  · intro h; rw [mem_involutionSet_iff]; intro x
    change (insertPair u v huv δ' * insertPair u v huv δ') x = x
    rw [insertPair, mul_assoc, ← mul_assoc (insertFixed _ _), ← hcomm.eq, mul_assoc,
      ← mul_assoc (Equiv.swap u v), Equiv.swap_mul_self, one_mul, Equiv.Perm.mul_apply]
    exact mem_involutionSet_iff.mp ((insertFixed_mem_involutionSet_iff v _).mpr
      ((insertFixed_mem_involutionSet_iff ⟨u.val, lt_succ_of_lt huv⟩ δ').mpr h)) x

/-- Restrict a permutation `δ : Equiv.Perm (Fin (m + 2))` by deleting the 2-cycle `[u, v]`. -/
def restrictPair {m : ℕ} (u v : Fin (m + 2)) (huv : u < v)
    (δ : Equiv.Perm (Fin (m + 2))) : Equiv.Perm (Fin m) :=
  restrictFixed ⟨u.val, lt_succ_of_lt huv⟩ (restrictFixed v (Equiv.swap u v * δ))

/-- Definitional formula for `restrictPair`. -/
theorem restrictPair_def {m : ℕ} (u v : Fin (m + 2)) (huv : u < v)
    (δ : Equiv.Perm (Fin (m + 2))) :
    restrictPair u v huv δ =
      restrictFixed ⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩
        (restrictFixed v (Equiv.swap u v * δ)) := by unfold restrictPair; rfl

/-- Congruence of `restrictPair` in the smaller endpoint `u`. -/
theorem restrictPair_congr {m : ℕ} {u₁ u₂ v : Fin (m + 2)} (h₁ : u₁ < v) (h₂ : u₂ < v)
    (hu : u₁ = u₂) (δ : Equiv.Perm (Fin (m + 2))) :
    restrictPair u₁ v h₁ δ = restrictPair u₂ v h₂ δ := by subst hu; rfl

/-- When `δ u = v` and `δ v = u`, extending `restrictPair u v huv δ` by `[u, v]` recovers `δ`. -/
theorem insertPair_restrictPair {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    {δ : Equiv.Perm (Fin (m + 2))} (hvu : δ v = u) (huv_eq : δ u = v) :
    insertPair u v huv (restrictPair u v huv δ) = δ := by
  let τ := Equiv.swap u v * δ; have hu := succAbove_cast_val huv
  have hτv : τ v = v := by simp [τ, Equiv.Perm.mul_apply, hvu]
  have hτu : τ u = u := by simp [τ, Equiv.Perm.mul_apply, huv_eq]
  have hrf_u : restrictFixed v τ ⟨u.val, lt_succ_of_lt huv⟩ = ⟨u.val, lt_succ_of_lt huv⟩ := by
    apply Fin.succAbove_right_injective (p := v)
    have h1 := congrFun (congrArg (⇑) (insertFixed_restrictFixed hτv)) u
    have h2 := insertFixed_apply_succAbove v (restrictFixed v τ) ⟨u.val, lt_succ_of_lt huv⟩
    rw [hu] at h2; exact (h2.symm.trans h1).trans (hτu.trans hu.symm)
  rw [insertPair, restrictPair, insertFixed_restrictFixed hrf_u, insertFixed_restrictFixed hτv]
  simp [τ, ← mul_assoc]

private lemma twoCycleFinset_insertPair {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) :
    let τ := insertFixed v (insertFixed ⟨u.val, lt_succ_of_lt huv⟩ δ')
    twoCycleFinset (insertPair u v huv δ') = insert (u, v) (twoCycleFinset τ) ∧
      (u, v) ∉ twoCycleFinset τ := by
  intro τ
  have huv_not : (u, v) ∉ twoCycleFinset τ := fun h ↦ by
    rw [mem_twoCycleFinset_iff, insertPair_base_apply_u huv] at h; exact absurd h.2 huv.ne
  refine ⟨?_, huv_not⟩; ext ⟨a, b⟩
  simp only [Finset.mem_insert, Prod.mk.injEq, mem_twoCycleFinset_iff]; constructor
  · rintro ⟨hab, hδ⟩; rcases eq_or_ne a u with rfl | hau
    · left; exact ⟨rfl, hδ.symm.trans (insertPair_apply_u huv δ')⟩
    · rcases eq_or_ne a v with rfl | hav
      · rw [insertPair_apply_v huv] at hδ; subst hδ; exact absurd (lt_trans huv hab) (lt_irrefl _)
      · right; exact ⟨hab, (insertPair_apply_of_ne huv δ' hau hav).symm.trans hδ⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hab, hτ⟩)
    · exact ⟨huv, insertPair_apply_u huv δ'⟩
    · have hau : a ≠ u := fun h ↦ by
        subst h; rw [insertPair_base_apply_u huv] at hτ; exact absurd (hτ ▸ hab) (lt_irrefl _)
      have hav : a ≠ v := fun h ↦ by
        subst h; rw [insertPair_base_apply_v huv] at hτ; exact absurd (hτ ▸ hab) (lt_irrefl _)
      exact ⟨hab, (insertPair_apply_of_ne huv δ' hau hav).trans hτ⟩

/-- Inserting a 2-cycle `[u, v]` increases `invNumCycles` by `1`. -/
theorem invNumCycles_insertPair {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) : invNumCycles (insertPair u v huv δ') = invNumCycles δ' + 1 := by
  have ⟨hset, hnot⟩ := twoCycleFinset_insertPair huv δ'
  rw [invNumCycles_def, hset, Finset.card_insert_of_notMem hnot,
    ← invNumCycles_def, invNumCycles_insertFixed, invNumCycles_insertFixed]

/-- Weight change under inserting a 2-cycle `[u, v]`: `w(insertPair u v huv δ')` equals
`w(δ') + arcSpan u v + 2 * #{p ∈ twoCycleFinset τ | p.1 < u ∧ v < p.2}`. -/
theorem invWeight_insertPair {m : ℕ} {u v : Fin (m + 2)} (huv : u < v)
    (δ' : Equiv.Perm (Fin m)) :
    let τ := insertFixed v
      (insertFixed ⟨u.val, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.isLt)⟩ δ')
    invWeight (insertPair u v huv δ') =
      invWeight δ' + arcSpan u v +
        2 * #((twoCycleFinset τ).filter fun p ↦ p.1 < u ∧ v < p.2) := by
  intro τ; set δ := insertPair u v huv δ'
  set u' : Fin (m + 1) := ⟨u.val, lt_succ_of_lt huv⟩; set τ₀ := insertFixed u' δ'
  obtain ⟨h2cyc, hnot⟩ := twoCycleFinset_insertPair huv δ'
  have hSδ : (∑ p ∈ twoCycleFinset δ, arcSpan p.1 p.2) =
      arcSpan u v + ∑ p ∈ twoCycleFinset τ, arcSpan p.1 p.2 := by rw [h2cyc, Finset.sum_insert hnot]
  have hτ_ep : ∀ p ∈ twoCycleFinset τ, p.1 < p.2 ∧ p.1 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ u ∧ p.2 ≠ v := by
    intro p hp; rw [mem_twoCycleFinset_iff] at hp
    refine ⟨hp.1, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h; rw [insertPair_base_apply_u huv] at hp; exact absurd hp.2 (Fin.ne_of_lt hp.1)
    · subst h; rw [insertPair_base_apply_v huv] at hp; exact absurd hp.2 (Fin.ne_of_lt hp.1)
    · have h' := τ.injective ((hp.2.trans h).trans (insertPair_base_apply_u huv δ').symm)
      rw [h', insertPair_base_apply_u huv] at hp; exact absurd hp.2 (Fin.ne_of_lt hp.1)
    · have h' := τ.injective ((hp.2.trans h).trans (insertPair_base_apply_v huv δ').symm)
      rw [h', insertPair_base_apply_v huv] at hp; exact absurd hp.2 (Fin.ne_of_lt hp.1)
  have hmap : (∑ p ∈ twoCycleFinset τ, if p.1 < u ∧ u < p.2 then 1 else 0) =
      ∑ p ∈ twoCycleFinset τ₀, if p.1 < u' ∧ u' < p.2 then 1 else 0 := by
    change (∑ p ∈ twoCycleFinset (insertFixed v τ₀), _) = _
    rw [twoCycleFinset_insertFixed, Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [prodSuccAboveEmb_apply]; dsimp only; conv_lhs => rw [← succAbove_cast_val huv]
    simp only [(Fin.strictMono_succAbove v).lt_iff_lt]; rfl
  have hSτ : (∑ p ∈ twoCycleFinset τ, arcSpan p.1 p.2) =
      (∑ p ∈ twoCycleFinset δ', arcSpan p.1 p.2) + ∑ p ∈ twoCycleFinset τ,
        ((if p.1 < u ∧ u < p.2 then 1 else 0) + (if p.1 < v ∧ v < p.2 then 1 else 0)) := by
    change (∑ p ∈ twoCycleFinset (insertFixed v τ₀), arcSpan p.1 p.2) = _
    rw [sum_arcSpan_insertFixed v τ₀, sum_arcSpan_insertFixed u' δ', ← hmap]
    change _ + _ + ∑ p ∈ twoCycleFinset τ, _ = _; rw [add_assoc, ← Finset.sum_add_distrib]
  let Pc := fun p : Fin (m + 2) × Fin (m + 2) ↦
    (p.1 < u ∧ u < p.2 ∧ p.2 < v) ∨ (u < p.1 ∧ p.1 < v ∧ v < p.2)
  have hCδ : crossingNumber δ =
      crossingNumber δ' + ∑ p ∈ twoCycleFinset τ, (if Pc p then 1 else 0) := by
    let S1 := ((twoCycleFinset τ).filter fun p ↦ p.1 < u ∧ u < p.2 ∧ p.2 < v).map
      ⟨fun p ↦ (p, (u, v)), fun _ _ h ↦ congrArg Prod.fst h⟩
    let S2 := ((twoCycleFinset τ).filter fun p ↦ u < p.1 ∧ p.1 < v ∧ v < p.2).map
      ⟨fun p ↦ ((u, v), p), fun _ _ h ↦ congrArg Prod.snd h⟩
    have hsplit : crossingFinset δ = crossingFinset τ ∪ (S1 ∪ S2) := by
      ext ⟨a, b⟩; simp only [crossingFinset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_union, Finset.mem_map, S1, S2]; rw [h2cyc]; constructor
      · rintro ⟨⟨ha, hb⟩, h⟩
        rcases Finset.mem_insert.mp ha with rfl | haτ <;>
          rcases Finset.mem_insert.mp hb with rfl | hbτ
        · exact absurd h.1 (lt_irrefl _)
        · exact Or.inr (Or.inr ⟨b, ⟨hbτ, h⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨a, ⟨haτ, h⟩, rfl⟩)
        · exact Or.inl ⟨⟨haτ, hbτ⟩, h⟩
      · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨p, ⟨hp, h⟩, heq⟩ | ⟨p, ⟨hp, h⟩, heq⟩)
        · exact ⟨⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩, h⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          exact ⟨⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_self _ _⟩, h⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          exact ⟨⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hp⟩, h⟩
    have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [S1, S2, Finset.mem_map, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨p, hp, rfl⟩; rcases h2 with ⟨q, _, hqeq⟩
      exact (hτ_ep p hp.1).2.1 (congrArg (fun z ↦ z.1.1) hqeq.symm)
    have hdisj0 : Disjoint (crossingFinset τ) (S1 ∪ S2) :=
        Finset.disjoint_left.mpr fun _ h0 h12 ↦ by
      simp only [crossingFinset, Finset.mem_filter, Finset.mem_product] at h0
      rcases Finset.mem_union.mp h12 with h1 | h1 <;>
        simp only [S1, S2, Finset.mem_map, Finset.mem_filter] at h1
      · rcases h1 with ⟨_, _, rfl⟩; exact hnot h0.1.2
      · rcases h1 with ⟨_, _, rfl⟩; exact hnot h0.1.1
    have hCτ : #(crossingFinset τ) = crossingNumber δ' := by
      change crossingNumber (insertFixed v (insertFixed u' δ')) = crossingNumber δ'
      rw [crossingNumber_insertFixed, crossingNumber_insertFixed]
    rw [crossingNumber_def, hsplit, Finset.card_union_of_disjoint hdisj0,
      Finset.card_union_of_disjoint hdisj12, hCτ, Finset.card_map, Finset.card_map,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p.1 < u ∧ u < p.2 ∧ p.2 < v <;> by_cases h2 : u < p.1 ∧ p.1 < v ∧ v < p.2
    · exact absurd (lt_trans h2.1 h1.1) (lt_irrefl _)
    all_goals simp [Pc, h1, h2]
  have hpt :
      (∑ p ∈ twoCycleFinset τ,
        ((if p.1 < u ∧ u < p.2 then 1 else 0) + (if p.1 < v ∧ v < p.2 then 1 else 0))) =
      (∑ p ∈ twoCycleFinset τ, if Pc p then 1 else 0) +
        2 * #((twoCycleFinset τ).filter fun p ↦ p.1 < u ∧ v < p.2) := by
    rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp12, hp1u, hp1v, hp2u, hp2v⟩ := hτ_ep p hp
    have := Fin.val_injective.ne hp1u; have := Fin.val_injective.ne hp1v
    have := Fin.val_injective.ne hp2u; have := Fin.val_injective.ne hp2v
    have : u.val < v.val := huv; have : p.1.val < p.2.val := hp12
    simp only [Pc, Fin.lt_def]; split_ifs <;> omega
  have hleδ := crossingNumber_le_sum_arcSpan δ; have hleδ' := crossingNumber_le_sum_arcSpan δ'
  rw [invWeight_def, invWeight_def]; omega

end InvolutionRestriction

/-! ### Deodhar–Srinivasan identity -/

section DeodharSrinivasan

private def dsTerm {R : Type*} [CommRing R] (q : R) (n k : ℕ) (δ : Equiv.Perm (Fin n)) : R :=
  (q - 1) ^ invNumCycles δ * q ^ invWeight δ *
    if invNumCycles δ ≤ k then ((n - 2 * invNumCycles δ).choose (k - invNumCycles δ) : R) else 0

private lemma invWeight_insertFixed_last {m : ℕ} (δ' : Equiv.Perm (Fin m)) :
    invWeight (insertFixed (Fin.last m) δ') = invWeight δ' := by
  rw [invWeight_insertFixed, Finset.filter_eq_empty_iff.mpr
    fun _ _ h ↦ absurd h.2 (not_lt.mpr (Fin.le_last _)), Finset.card_empty, add_zero]

private lemma invWeight_insertPair_last {n : ℕ} (i : Fin (n + 1)) (δ' : Equiv.Perm (Fin n)) :
    invWeight (insertPair i.castSucc (Fin.last (n + 1)) (Fin.castSucc_lt_last i) δ') =
      invWeight δ' + (n - i.val) := by
  rw [invWeight_insertPair, Finset.filter_eq_empty_iff.mpr
    fun _ _ h ↦ absurd h.2 (not_lt.mpr (Fin.le_last _)), Finset.card_empty, mul_zero,
    add_zero, arcSpan_def, Fin.val_last, Fin.val_castSucc]; omega

/-- Deodhar–Srinivasan involution expansion of the Gaussian `q`-binomial coefficient over an
arbitrary commutative ring `R`. -/
theorem qBinom_eq_sum_involution {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinom q n k =
      ∑ δ ∈ involutionSet n, (q - 1) ^ invNumCycles δ * q ^ invWeight δ *
        (if invNumCycles δ ≤ k then ((n - 2 * invNumCycles δ).choose (k - invNumCycles δ) : R)
        else 0) := by
  change qBinom q n k = ∑ δ ∈ involutionSet n, dsTerm q n k δ
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [show involutionSet 0 = {1} by ext δ; simp [Subsingleton.elim δ 1], Finset.sum_singleton]
      cases k <;> simp [dsTerm]
    · rw [show involutionSet 1 = {1} by ext δ; simp [Subsingleton.elim δ 1], Finset.sum_singleton]
      rcases k with _ | _ | k
      · simp [dsTerm]
      · simp [dsTerm, qBinom_self]
      · rw [qBinom_eq_zero_of_lt q (by omega : 1 < k + 2)]
        simp [dsTerm, Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
    · cases k with
      | zero =>
        rw [qBinom_zero_right, Finset.sum_eq_single (1 : Equiv.Perm (Fin (n + 2)))]
        · simp [dsTerm]
        · intro δ hδ hne; simp [dsTerm, mt (eq_one_of_invNumCycles_eq_zero hδ) hne]
        · exact fun hnot ↦ absurd (one_mem_involutionSet (n + 2)) hnot
      | succ k =>
        rw [qBinom_succ_succ_rec q n k, ih (n + 1) (by omega) (k + 1),
          ih (n + 1) (by omega) k, ih n (by omega) k,
          ← Finset.sum_fiberwise_of_maps_to
            (g := fun δ : Equiv.Perm (Fin (n + 2)) ↦ δ (Fin.last (n + 1)))
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_castSucc]
        have hfixed :
            ∑ δ ∈ (involutionSet (n + 2)).filter
              (fun δ ↦ δ (Fin.last (n + 1)) = Fin.last (n + 1)), dsTerm q (n + 2) (k + 1) δ =
            (∑ δ' ∈ involutionSet (n + 1), dsTerm q (n + 1) (k + 1) δ') +
              ∑ δ' ∈ involutionSet (n + 1), dsTerm q (n + 1) k δ' := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_bij' (fun δ _ ↦ restrictFixed (Fin.last (n + 1)) δ)
            (fun δ' _ ↦ insertFixed (Fin.last (n + 1)) δ')
            (fun δ hδ ↦ (insertFixed_mem_involutionSet_iff (Fin.last (n + 1)) _).mp
              ((insertFixed_restrictFixed (Finset.mem_filter.mp hδ).2).symm ▸
                (Finset.mem_filter.mp hδ).1))
            (fun δ' hδ' ↦ Finset.mem_filter.mpr
              ⟨(insertFixed_mem_involutionSet_iff (Fin.last (n + 1)) δ').mpr hδ',
                insertFixed_apply_self (Fin.last (n + 1)) δ'⟩)
            (fun δ hδ ↦ insertFixed_restrictFixed (Finset.mem_filter.mp hδ).2)
            (fun δ' _ ↦ restrictFixed_insertFixed (Fin.last (n + 1)) δ')
            (fun δ hδ ↦ by
              rw [Finset.mem_filter] at hδ; set δ' := restrictFixed (Fin.last (n + 1)) δ
              have hδ_eq : insertFixed (Fin.last (n + 1)) δ' = δ := insertFixed_restrictFixed hδ.2
              have h2m := two_mul_invNumCycles_le
                ((insertFixed_mem_involutionSet_iff (Fin.last (n + 1)) δ').mp (hδ_eq ▸ hδ.1))
              simp only [dsTerm]; rw [← hδ_eq, invNumCycles_insertFixed,
                invWeight_insertFixed_last, ← mul_add]
              congr 1; set m := invNumCycles δ'
              rcases lt_trichotomy m (k + 1) with hlt | heq | hgt
              · simp only [hlt.le, Nat.lt_succ_iff.mp hlt, ↓reduceIte]
                rw [show n + 2 - 2 * m = (n + 1 - 2 * m) + 1 by omega,
                  show k + 1 - m = (k - m) + 1 by omega, Nat.choose_succ_succ', Nat.cast_add,
                  add_comm]
              · rw [heq]; simp
              · simp [not_le.mpr hgt, not_le.mpr (Nat.lt_of_succ_lt hgt)])
        have hpaired :
            ∑ i : Fin (n + 1), ∑ δ ∈ (involutionSet (n + 2)).filter
              (fun δ ↦ δ (Fin.last (n + 1)) = i.castSucc), dsTerm q (n + 2) (k + 1) δ =
            (q ^ (n + 1) - 1) * ∑ δ' ∈ involutionSet n, dsTerm q n k δ' := by
          have hper_i : ∀ i : Fin (n + 1),
              (∑ δ ∈ (involutionSet (n + 2)).filter
                (fun δ ↦ δ (Fin.last (n + 1)) = i.castSucc), dsTerm q (n + 2) (k + 1) δ) =
              ((q - 1) * q ^ (n - i.val)) * ∑ δ' ∈ involutionSet n, dsTerm q n k δ' := by
            intro i; let hi := Fin.castSucc_lt_last i; rw [Finset.mul_sum]; symm
            refine Finset.sum_bij' (fun δ' _ ↦ insertPair i.castSucc (Fin.last (n + 1)) hi δ')
              (fun δ _ ↦ restrictPair i.castSucc (Fin.last (n + 1)) hi δ)
              (fun δ' hδ' ↦ Finset.mem_filter.mpr
                ⟨(insertPair_mem_involutionSet_iff hi δ').mpr hδ', insertPair_apply_v hi δ'⟩)
              (fun δ hδ ↦ have hδ := Finset.mem_filter.mp hδ
                (insertPair_mem_involutionSet_iff hi _).mp ((insertPair_restrictPair hi hδ.2
                  ((apply_eq_iff_of_mem_involutionSet hδ.1 _ _).mp hδ.2)).symm ▸ hδ.1))
              (fun δ' _ ↦ insertPair_injective hi (insertPair_restrictPair hi
                (insertPair_apply_v hi _) (insertPair_apply_u hi _)))
              (fun δ hδ ↦ insertPair_restrictPair hi (Finset.mem_filter.mp hδ).2
                ((apply_eq_iff_of_mem_involutionSet (Finset.mem_filter.mp hδ).1 _ _).mp
                  (Finset.mem_filter.mp hδ).2))
              (fun δ' _ ↦ by
                simp only [dsTerm]
                rw [invNumCycles_insertPair, invWeight_insertPair_last, pow_succ, pow_add]
                simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub,
                  show n + 2 - 2 * (invNumCycles δ' + 1) = n - 2 * invNumCycles δ' by omega]
                ring)
          simp_rw [hper_i, ← Finset.sum_mul]; congr 1
          have hgeom : (∑ i : Fin (n + 1), q ^ (n - i.val)) =
              ∑ r ∈ Finset.range (n + 1), q ^ r := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ q ^ (n - i))]
            simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun r ↦ q ^ r) (n + 1)
          rw [← Finset.mul_sum, hgeom, mul_geom_sum]
        rw [hpaired, hfixed]; ring

/-- Involution expansion of the Galois number:
`G_q(n) = ∑_{δ ∈ ℐ(n)} (q - 1)^{|δ|} q^{w(δ)} 2^{n - 2|δ|}`. -/
theorem galoisNumber_eq_sum_involution {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    galoisNumber q n =
      ∑ δ ∈ involutionSet n,
        (q - 1) ^ invNumCycles δ * q ^ invWeight δ * (2 : R) ^ (n - 2 * invNumCycles δ) := by
  rw [galoisNumber_def]; simp_rw [qBinom_eq_sum_involution q n]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  set m := invNumCycles δ; have h2m : 2 * m ≤ n := two_mul_invNumCycles_le hδ
  rw [← Finset.sum_filter (p := fun k ↦ m ≤ k)]
  have hsum : (∑ k ∈ (Finset.range (n + 1)).filter fun k ↦ m ≤ k,
        ((n - 2 * m).choose (k - m) : R)) =
      ∑ j ∈ Finset.range (n - 2 * m + 1), ((n - 2 * m).choose j : R) := by
    symm; refine Finset.sum_bij_ne_zero (fun j _ _ ↦ m + j)
      (fun j hj _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega), Nat.le_add_right m j⟩)
      (fun _ _ _ _ _ _ h ↦ by omega)
      (fun k hk hne ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have hle : k - m ≤ n - 2 * m := not_lt.mp fun hlt ↦ hne <| by
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
        exact ⟨k - m, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hne, Nat.add_sub_of_le hk.2⟩)
      (fun j _ _ ↦ by simp)
  rw [hsum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- Explicit polynomial expansion of `\binom{5}{k}_q` over any commutative ring. -/
theorem qBinom_five_eq {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    qBinom q 5 k =
      ((5 : ℕ).choose k : R) +
        (q - 1) * (4 + 3 * q + 2 * q ^ 2 + q ^ 3) *
          (if 1 ≤ k then ((3 : ℕ).choose (k - 1) : R) else 0) +
        (q - 1) ^ 2 * (3 + 4 * q + 4 * q ^ 2 + 3 * q ^ 3 + q ^ 4) *
          (if 2 ≤ k then ((1 : ℕ).choose (k - 2) : R) else 0) := by
  have h51 : qBinom q 5 1 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    rw [qBinom_one_right]; simp [Finset.sum_range_succ]
  have h54 : qBinom q 5 4 = qBinom q 5 1 := by simpa using qBinom_symm q (by decide : 1 ≤ 5)
  have h52 : qBinom q 5 2 = 1 + q + 2 * q ^ 2 + 2 * q ^ 3 + 2 * q ^ 4 + q ^ 5 + q ^ 6 := by
    have h41 : qBinom q 4 1 = 1 + q + q ^ 2 + q ^ 3 := by
      rw [qBinom_one_right]; simp [Finset.sum_range_succ]
    have h42 : qBinom q 4 2 = 1 + q + 2 * q ^ 2 + q ^ 3 + q ^ 4 := by
      have h32 : qBinom q 3 2 = qBinom q 3 1 := by simpa using qBinom_symm q (by decide : 1 ≤ 3)
      rw [qBinom_succ_succ q 3 1, h32, qBinom_one_right]; simp [Finset.sum_range_succ]; ring
    rw [qBinom_succ_succ q 4 1, h42, h41]; ring
  have h53 : qBinom q 5 3 = qBinom q 5 2 := by simpa using qBinom_symm q (by decide : 2 ≤ 5)
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp
  · simp [h51]; ring
  · simp [h52, show (5 : ℕ).choose 2 = 10 by decide, show (3 : ℕ).choose 1 = 3 by decide]; ring
  · simp [h53, h52, show (5 : ℕ).choose 3 = 10 by decide]; ring
  · simp [h54, h51]; ring
  · simp [qBinom_self, show (1 : ℕ).choose 3 = 0 by decide]
  · rw [qBinom_eq_zero_of_lt q (by omega : 5 < k + 6),
      Nat.choose_eq_zero_of_lt (by omega : 5 < k + 6), ite_eq_left (Nat.le_add_left 1 _),
      ite_eq_left (by omega : 2 ≤ k + 6), Nat.choose_eq_zero_of_lt (by omega : 3 < k + 6 - 1),
      Nat.choose_eq_zero_of_lt (by omega : 1 < k + 6 - 2)]; simp

end DeodharSrinivasan

end Papers.arxiv_2407_06559
