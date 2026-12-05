module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Linear Diophantine Solvability, Denumerants, and Frobenius Numbers

This module establishes the foundational definitions and basic structural theorems for linear
Diophantine equations of the form $\sum_{i=1}^n a_i x_i = b$ in non-negative integer unknowns
$x_i \in \mathbb{N}$ with natural-number coefficients $a_i$ (where the source paper uses the
term "natural number" for positive integers $a_i \ge 1$).

Specifically, we define the non-negative solution set `Papers.«arxiv-2408.17266».solutionSet`,
the solvability predicate `Papers.«arxiv-2408.17266».IsSolvable`, Sylvester's denumerant
`Papers.«arxiv-2408.17266».denumerant`, the tuple greatest common divisor and least common multiple
`Papers.«arxiv-2408.17266».tupleGcd` and `Papers.«arxiv-2408.17266».tupleLcm`, and the
integer-valued Frobenius number `Papers.«arxiv-2408.17266».frobeniusNumber` (via
`AddSubmonoid.numericalFrobenius`, taking value $-1$ when $1$ belongs to the coefficient range).

## Main declarations

- `Papers.«arxiv-2408.17266».solutionSet`, `Papers.«arxiv-2408.17266».IsSolvable`,
  `Papers.«arxiv-2408.17266».denumerant`: the set of non-negative integer solutions to
  $\sum_i a_i x_i = b$, its nonemptiness predicate, and its cardinality (Sylvester's denumerant
  $P(b)$), together with finiteness and positivity equivalences when all $a_i > 0$.
- `Papers.«arxiv-2408.17266».tupleGcd`, `Papers.«arxiv-2408.17266».tupleLcm`: tuple greatest
  common divisor and least common multiple of `a : Fin n → ℕ`, divisibility criteria, and the
  numerical semigroup characterization
  `(AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup ↔ tupleGcd a = 1`.
- `Papers.«arxiv-2408.17266».frobeniusNumber`: the Frobenius number
  $g(a_1, \dots, a_n) \in \mathbb{Z}$,
  characterized for `tupleGcd a = 1` as the greatest integer `b` for which `¬ IsSolvable a b`
  (`isGreatest_not_isSolvable_frobeniusNumber`), with order/characterization lemmas and a bridge
  to Mathlib's `FrobeniusNumber` predicate when `∀ i, 1 < a i`.

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Sections 1–2):

- Equations `(1.1)` (`\label{1.1.1}`) / `(2.1)` (`\label{2.2}`) and Sylvester's denumerant $P(b)$:
  `solutionSet`, `IsSolvable`, `denumerant`.
- Definition of the Frobenius number $g(a_1, \dots, a_n)$ (Section 2):
  `frobeniusNumber`, `isGreatest_not_isSolvable_frobeniusNumber`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-! ### 1. Core equation, solution set, solvability, and Sylvester's denumerant -/

/-- The set of non-negative integer tuple solutions `x : Fin n → ℕ` to the linear Diophantine
equation `∑ i, (a i : ℤ) * (x i : ℤ) = b`. -/
def solutionSet {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : Set (Fin n → ℕ) :=
  {x | (∑ i, (a i : ℤ) * (x i : ℤ)) = b}

/-- Definitional expansion of `solutionSet`. -/
theorem solutionSet_def {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    solutionSet a b = {x | (∑ i, (a i : ℤ) * (x i : ℤ)) = b} :=
  rfl

/-- Membership in `solutionSet a b` is equivalent to satisfying the linear equation
`∑ i, (a i : ℤ) * (x i : ℤ) = b`. -/
@[simp, grind =]
theorem mem_solutionSet_iff {n : ℕ} {a : Fin n → ℕ} {b : ℤ} {x : Fin n → ℕ} :
    x ∈ solutionSet a b ↔ (∑ i, (a i : ℤ) * (x i : ℤ)) = b :=
  Iff.rfl

/-- For `b < 0`, the non-negative integer solution set `solutionSet a b` is empty because every
summand `(a i : ℤ) * (x i : ℤ)` is non-negative. -/
theorem solutionSet_of_neg {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (hb : b < 0) :
    solutionSet a b = ∅ := by
  ext x
  simp only [mem_solutionSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hsum
  have hnonneg : (0 : ℤ) ≤ ∑ i, (a i : ℤ) * (x i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  omega

/-- When all coefficients `a i` are positive, the zero vector is the unique non-negative integer
solution to `∑ i, a i * x i = 0`. -/
theorem solutionSet_zero_of_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    solutionSet a 0 = {0} := by
  ext x
  simp only [mem_solutionSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hsum
    have hsum_nat : ∑ i, a i * x i = 0 := by exact_mod_cast hsum
    ext i
    have hzero : a i * x i = 0 := (Finset.sum_eq_zero_iff.mp hsum_nat) i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hzero with hai | hxi
    · exact absurd hai (ha i).ne'
    · exact hxi
  · rintro rfl
    simp

/-- When all coefficients `a i` are positive, `solutionSet a b` is finite for every `b : ℤ`. -/
theorem finite_solutionSet {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {b : ℤ} :
    (solutionSet a b).Finite := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [solutionSet_of_neg hb]
    exact Set.finite_empty
  · let B : Fin n → Finset ℕ := fun _ ↦ Finset.Iic b.toNat
    refine (Fintype.piFinset B).finite_toSet.subset ?_
    intro x hx
    rw [mem_solutionSet_iff] at hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Iic]
    have hle_sum : a i * x i ≤ ∑ j, a j * x j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
    have hxi_le : x i ≤ a i * x i := Nat.le_mul_of_pos_left (x i) (ha i)
    have hsum_eq : ∑ j, a j * x j = b.toNat := by
      have hb_eq : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
      exact_mod_cast hx.trans hb_eq.symm
    omega

/-- Solvability of the linear Diophantine equation `∑ i, (a i : ℤ) * (x i : ℤ) = b` in
non-negative integers `x : Fin n → ℕ`. -/
def IsSolvable {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : Prop :=
  (solutionSet a b).Nonempty

/-- Definitional expansion of `IsSolvable` as nonemptiness of `solutionSet a b`. -/
theorem isSolvable_def {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    IsSolvable a b ↔ (solutionSet a b).Nonempty :=
  Iff.rfl

/-- Explicit existential characterization of `IsSolvable a b`. -/
@[simp low, grind =]
theorem isSolvable_iff {n : ℕ} {a : Fin n → ℕ} {b : ℤ} :
    IsSolvable a b ↔ ∃ x : Fin n → ℕ, (∑ i, (a i : ℤ) * (x i : ℤ)) = b :=
  Iff.rfl

/-- For a natural-number right-hand side `b : ℕ`, solvability over `ℤ` is equivalent to the
natural-number equation `∑ i, a i * x i = b`. -/
theorem isSolvable_natCast_iff_exists_nat {n : ℕ} {a : Fin n → ℕ} {b : ℕ} :
    IsSolvable a (b : ℤ) ↔ ∃ x : Fin n → ℕ, ∑ i, a i * x i = b := by
  rw [isSolvable_iff]
  refine exists_congr fun x ↦ ?_
  exact_mod_cast Iff.rfl

/-- No negative integer `b < 0` is solvable as a non-negative linear combination of natural
numbers. -/
theorem not_isSolvable_of_neg {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (hb : b < 0) :
    ¬ IsSolvable a b := by
  rw [isSolvable_def, solutionSet_of_neg hb]
  exact Set.not_nonempty_empty

/-- Zero is always solvable via the zero solution vector `0`. -/
@[simp]
theorem isSolvable_zero {n : ℕ} (a : Fin n → ℕ) : IsSolvable a 0 :=
  ⟨0, by simp⟩

/-- A natural number `m : ℕ` is solvable with respect to `a : Fin n → ℕ` if and only if `m`
belongs to the additive submonoid `AddSubmonoid.closure (Set.range a)`. -/
theorem isSolvable_natCast_iff_mem_closure {n : ℕ} (a : Fin n → ℕ) (m : ℕ) :
    IsSolvable a (m : ℤ) ↔ m ∈ AddSubmonoid.closure (Set.range a) := by
  constructor
  · rw [isSolvable_natCast_iff_exists_nat]
    rintro ⟨x, rfl⟩
    refine sum_mem fun i _ ↦ ?_
    have hmem : a i ∈ AddSubmonoid.closure (Set.range a) :=
      AddSubmonoid.subset_closure (Set.mem_range_self i)
    simpa only [smul_eq_mul, mul_comm] using nsmul_mem hmem (x i)
  · intro hm
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      classical
      rw [isSolvable_natCast_iff_exists_nat]
      refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
      simp
    · exact isSolvable_zero a
    · intro u v _ _ hu hv
      rcases hu with ⟨x, hx⟩
      rcases hv with ⟨y, hy⟩
      rw [isSolvable_iff]
      refine ⟨fun i ↦ x i + y i, ?_⟩
      rw [mem_solutionSet_iff] at hx hy
      push_cast [← hx, ← hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

/-- Every coefficient `a i` is itself solvable (using the standard basis vector at `i`). -/
theorem isSolvable_of_mem_range {n : ℕ} {a : Fin n → ℕ} {i : Fin n} :
    IsSolvable a (a i : ℤ) := by
  rw [isSolvable_natCast_iff_mem_closure]
  exact AddSubmonoid.subset_closure ⟨i, rfl⟩

/-- Every natural number `m ∈ Set.range a` is solvable. -/
theorem isSolvable_of_mem_range_set {n : ℕ} {a : Fin n → ℕ} {m : ℕ} (hm : m ∈ Set.range a) :
    IsSolvable a (m : ℤ) := by
  rcases hm with ⟨i, rfl⟩
  exact isSolvable_of_mem_range

/-- Solvability is closed under addition of right-hand sides. -/
theorem IsSolvable.add {n : ℕ} {a : Fin n → ℕ} {b₁ b₂ : ℤ}
    (h₁ : IsSolvable a b₁) (h₂ : IsSolvable a b₂) :
    IsSolvable a (b₁ + b₂) := by
  rcases h₁ with ⟨x, rfl⟩
  rcases h₂ with ⟨y, rfl⟩
  refine ⟨fun i ↦ x i + y i, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- Solvability is closed under natural-number scalar multiples `k • b = k * b`. -/
theorem IsSolvable.nsmul {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (h : IsSolvable a b) (k : ℕ) :
    IsSolvable a (k • b) := by
  rcases h with ⟨x, rfl⟩
  refine ⟨fun i ↦ k * x i, ?_⟩
  rw [nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- Solvability is closed under non-negative integer scalar multiples `k • b = k * b`. -/
theorem IsSolvable.zsmul_nonneg {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (h : IsSolvable a b)
    {k : ℤ} (hk : 0 ≤ k) :
    IsSolvable a (k • b) := by
  lift k to ℕ using hk
  simpa using h.nsmul k

/-- Monotonicity of solvability with respect to inclusion of the coefficient ranges. -/
theorem IsSolvable.mono_range {n m : ℕ} {a : Fin n → ℕ} {a' : Fin m → ℕ}
    (h : Set.range a ⊆ Set.range a') {b : ℤ} (hb : IsSolvable a b) :
    IsSolvable a' b := by
  rcases lt_or_ge b 0 with hneg | hnonneg
  · exact absurd hb (not_isSolvable_of_neg hneg)
  · lift b to ℕ using hnonneg
    rw [isSolvable_natCast_iff_mem_closure] at hb ⊢
    exact AddSubmonoid.closure_mono h hb

/-- Solvability depends only on `Set.range a`. -/
theorem isSolvable_iff_of_range_eq {n m : ℕ} {a : Fin n → ℕ} {a' : Fin m → ℕ}
    (h : Set.range a = Set.range a') {b : ℤ} :
    IsSolvable a b ↔ IsSolvable a' b :=
  ⟨fun hb ↦ hb.mono_range h.le, fun hb ↦ hb.mono_range h.ge⟩

/-- Solvability is invariant under permuting or reindexing variables along an equivalence. -/
theorem isSolvable_comp_equiv {n m : ℕ} (a : Fin m → ℕ) (e : Fin n ≃ Fin m) (b : ℤ) :
    IsSolvable (a ∘ e) b ↔ IsSolvable a b := by
  apply isSolvable_iff_of_range_eq
  ext k
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩

/-- **Sylvester's denumerant** $P(b)$: the number of non-negative integer tuple solutions
`x : Fin n → ℕ` to `∑ i, (a i : ℤ) * (x i : ℤ) = b`. -/
noncomputable def denumerant {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : ℕ :=
  (solutionSet a b).ncard

/-- Definitional expansion of `denumerant`. -/
theorem denumerant_def {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    denumerant a b = (solutionSet a b).ncard :=
  rfl

/-- For `b < 0`, Sylvester's denumerant `denumerant a b` vanishes. -/
theorem denumerant_of_neg {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (hb : b < 0) :
    denumerant a b = 0 := by
  rw [denumerant_def, solutionSet_of_neg hb, Set.ncard_empty]

/-- When all coefficients `a i` are positive, `denumerant a 0 = 1`. -/
theorem denumerant_zero_of_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    denumerant a 0 = 1 := by
  rw [denumerant_def, solutionSet_zero_of_pos ha, Set.ncard_singleton]

/-- When all coefficients `a i` are positive, `denumerant a b ≠ 0` if and only if the equation is
solvable. -/
theorem denumerant_ne_zero_iff_isSolvable {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {b : ℤ} :
    denumerant a b ≠ 0 ↔ IsSolvable a b := by
  rw [denumerant_def, isSolvable_def, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (finite_solutionSet ha)]

/-- When all coefficients `a i` are positive, `0 < denumerant a b` if and only if the equation is
solvable. -/
theorem denumerant_pos_iff_isSolvable {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {b : ℤ} :
    0 < denumerant a b ↔ IsSolvable a b := by
  rw [Nat.pos_iff_ne_zero, denumerant_ne_zero_iff_isSolvable ha]

/-- When all coefficients `a i` are positive, `denumerant a b = 0` if and only if the equation has
no non-negative integer solution. -/
theorem denumerant_eq_zero_iff_not_isSolvable {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℤ} :
    denumerant a b = 0 ↔ ¬ IsSolvable a b := by
  rw [← denumerant_ne_zero_iff_isSolvable ha, not_not]

/-! ### 2. Tuple GCD, tuple LCM, and the numerical semigroup bridge -/

/-- The greatest common divisor `(a₁, …, aₙ)` of a tuple `a : Fin n → ℕ`. -/
def tupleGcd {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  Finset.univ.gcd a

/-- Definitional expansion of `tupleGcd`. -/
theorem tupleGcd_def {n : ℕ} (a : Fin n → ℕ) :
    tupleGcd a = Finset.univ.gcd a :=
  rfl

/-- `tupleGcd a` divides every entry `a i`. -/
theorem tupleGcd_dvd {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    tupleGcd a ∣ a i :=
  Finset.gcd_dvd (Finset.mem_univ i)

/-- A natural number `d` divides `tupleGcd a` if and only if `d` divides every entry `a i`. -/
theorem dvd_tupleGcd_iff {n : ℕ} {a : Fin n → ℕ} {d : ℕ} :
    d ∣ tupleGcd a ↔ ∀ i, d ∣ a i := by
  rw [tupleGcd_def, Finset.dvd_gcd_iff]
  simp

/-- `tupleGcd a` agrees with `Nat.setGcd (Set.range a)`. -/
theorem tupleGcd_eq_setGcd_range {n : ℕ} (a : Fin n → ℕ) :
    tupleGcd a = Nat.setGcd (Set.range a) := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_setGcd_iff]
    rintro _ ⟨i, rfl⟩
    exact tupleGcd_dvd a i
  · rw [dvd_tupleGcd_iff]
    intro i
    exact Nat.setGcd_dvd_of_mem ⟨i, rfl⟩

/-- Every solvable right-hand side `b : ℤ` is divisible by `(tupleGcd a : ℤ)`. -/
theorem tupleGcd_dvd_of_isSolvable {n : ℕ} {a : Fin n → ℕ} {b : ℤ} (h : IsSolvable a b) :
    (tupleGcd a : ℤ) ∣ b := by
  rcases h with ⟨x, rfl⟩
  refine Finset.dvd_sum fun i _ ↦ ?_
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (tupleGcd_dvd a i)) (x i : ℤ)

/-- The additive submonoid generated by `Set.range a` is a numerical semigroup if and only if
`tupleGcd a = 1`. -/
theorem isNumericalSemigroup_closure_range_iff {n : ℕ} (a : Fin n → ℕ) :
    (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup ↔ tupleGcd a = 1 := by
  rw [AddSubmonoid.isNumericalSemigroup_closure_iff, ← tupleGcd_eq_setGcd_range]

/-- The tuple greatest common divisor of a two-element vector `![x, y]` is `Nat.gcd x y`. -/
@[simp]
theorem tupleGcd_pair (x y : ℕ) : tupleGcd ![x, y] = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (tupleGcd_dvd ![x, y] 0) (tupleGcd_dvd ![x, y] 1)
  · rw [dvd_tupleGcd_iff, Fin.forall_fin_two]
    exact ⟨Nat.gcd_dvd_left x y, Nat.gcd_dvd_right x y⟩

/-- The least common multiple `M = lcm(a₁, …, aₙ)` of a tuple `a : Fin n → ℕ`. -/
def tupleLcm {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  Finset.univ.lcm a

/-- Definitional expansion of `tupleLcm`. -/
theorem tupleLcm_def {n : ℕ} (a : Fin n → ℕ) :
    tupleLcm a = Finset.univ.lcm a :=
  rfl

/-- Every entry `a i` divides `tupleLcm a`. -/
theorem dvd_tupleLcm {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    a i ∣ tupleLcm a :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- `tupleLcm a` divides `m` if and only if every entry `a i` divides `m`. -/
theorem tupleLcm_dvd_iff {n : ℕ} {a : Fin n → ℕ} {m : ℕ} :
    tupleLcm a ∣ m ↔ ∀ i, a i ∣ m := by
  rw [tupleLcm_def, Finset.lcm_dvd_iff]
  simp

/-- When all entries `a i` are positive, `tupleLcm a` is positive (including `n = 0`, where the
empty lcm is `1`). -/
theorem tupleLcm_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    0 < tupleLcm a := by
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [tupleLcm_def, Finset.lcm_eq_zero_iff] at hzero
  rcases hzero with ⟨i, _, hai⟩
  exact (ha i).ne' hai

/-- The tuple least common multiple of a two-element vector `![x, y]` is `Nat.lcm x y`. -/
@[simp]
theorem tupleLcm_pair (x y : ℕ) : tupleLcm ![x, y] = Nat.lcm x y := by
  apply Nat.dvd_antisymm
  · rw [tupleLcm_dvd_iff, Fin.forall_fin_two]
    exact ⟨Nat.dvd_lcm_left x y, Nat.dvd_lcm_right x y⟩
  · exact Nat.lcm_dvd (dvd_tupleLcm ![x, y] 0) (dvd_tupleLcm ![x, y] 1)

/-! ### 3. Frobenius number via `AddSubmonoid.numericalFrobenius` -/

/-- The integer-valued **Frobenius number** $g(a_1, \dots, a_n)$ of a coefficient tuple
`a : Fin n → ℕ`, defined as `(AddSubmonoid.closure (Set.range a)).numericalFrobenius`.
When `tupleGcd a = 1`, this is the greatest integer `b : ℤ` such that `∑ i, a i * x i = b` has no
non-negative integer solution (taking value `-1` when `1 ∈ Set.range a`). -/
noncomputable def frobeniusNumber {n : ℕ} (a : Fin n → ℕ) : ℤ :=
  (AddSubmonoid.closure (Set.range a)).numericalFrobenius

/-- Definitional expansion of `frobeniusNumber`. -/
theorem frobeniusNumber_def {n : ℕ} (a : Fin n → ℕ) :
    frobeniusNumber a = (AddSubmonoid.closure (Set.range a)).numericalFrobenius :=
  rfl

/-- `frobeniusNumber a` depends only on `Set.range a`. -/
theorem frobeniusNumber_eq_of_range_eq {n m : ℕ} {a : Fin n → ℕ} {a' : Fin m → ℕ}
    (h : Set.range a = Set.range a') :
    frobeniusNumber a = frobeniusNumber a' := by
  rw [frobeniusNumber_def, frobeniusNumber_def, h]

/-- If `tupleGcd a = 1` and `Set.range a ⊆ Set.range a'`, then `tupleGcd a' = 1`. -/
theorem tupleGcd_eq_one_of_range_subset {n m : ℕ} {a : Fin n → ℕ} {a' : Fin m → ℕ}
    (hcop : tupleGcd a = 1) (hsub : Set.range a ⊆ Set.range a') :
    tupleGcd a' = 1 := by
  apply Nat.dvd_one.mp
  rw [← hcop, tupleGcd_eq_setGcd_range, tupleGcd_eq_setGcd_range]
  exact Nat.setGcd_mono hsub

/-- When `tupleGcd a = 1`, the equation `∑ i, a i * x i = frobeniusNumber a` has no non-negative
integer solution (including when `1 ∈ Set.range a` and `frobeniusNumber a = -1`). -/
theorem not_isSolvable_frobeniusNumber {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1) :
    ¬ IsSolvable a (frobeniusNumber a) := by
  have hnum : (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_range_iff a).mpr hcop
  by_cases htop : AddSubmonoid.closure (Set.range a) = ⊤
  · have hneg : frobeniusNumber a = -1 := by
      rw [frobeniusNumber_def, htop, AddSubmonoid.numericalFrobenius_top]
    rw [hneg]
    exact not_isSolvable_of_neg (by omega)
  · have hnonneg : 0 ≤ frobeniusNumber a := by
      rw [frobeniusNumber_def]
      exact AddSubmonoid.numericalFrobenius_nonneg hnum htop
    have hcast : ((frobeniusNumber a).toNat : ℤ) = frobeniusNumber a :=
      Int.toNat_of_nonneg hnonneg
    rw [← hcast, isSolvable_natCast_iff_mem_closure, frobeniusNumber_def]
    exact AddSubmonoid.numericalFrobenius_toNat_notMem hnum htop

/-- When `tupleGcd a = 1`, every integer `b > frobeniusNumber a` is solvable in non-negative
integers. -/
theorem isSolvable_of_frobeniusNumber_lt {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1)
    {b : ℤ} (hb : frobeniusNumber a < b) :
    IsSolvable a b := by
  have hnum : (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_range_iff a).mpr hcop
  have hb_nonneg : 0 ≤ b := by
    have hge_neg_one : -1 ≤ frobeniusNumber a := by
      have hcond := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure (Set.range a))
      rw [← frobeniusNumber_def] at hcond
      omega
    omega
  lift b to ℕ using hb_nonneg
  rw [isSolvable_natCast_iff_mem_closure]
  rw [frobeniusNumber_def] at hb
  exact AddSubmonoid.mem_of_numericalFrobenius_lt hnum hb

/-- When `tupleGcd a = 1`, `frobeniusNumber a` is the greatest integer `b : ℤ` for which the
equation `∑ i, a i * x i = b` has no solution in non-negative integers. -/
theorem isGreatest_not_isSolvable_frobeniusNumber {n : ℕ} {a : Fin n → ℕ}
    (hcop : tupleGcd a = 1) :
    IsGreatest {b : ℤ | ¬ IsSolvable a b} (frobeniusNumber a) := by
  refine ⟨not_isSolvable_frobeniusNumber hcop, ?_⟩
  intro b hb
  by_contra hlt
  exact hb (isSolvable_of_frobeniusNumber_lt hcop (lt_of_not_ge hlt))

/-- Unique characterization of `frobeniusNumber a` when `tupleGcd a = 1`: an integer `g` equals
`frobeniusNumber a` if and only if `g` is unsolvable and every `b > g` is solvable. -/
theorem frobeniusNumber_eq_iff {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1) {g : ℤ} :
    frobeniusNumber a = g ↔ ¬ IsSolvable a g ∧ ∀ b : ℤ, g < b → IsSolvable a b := by
  constructor
  · rintro rfl
    exact ⟨not_isSolvable_frobeniusNumber hcop, fun _ hb ↦ isSolvable_of_frobeniusNumber_lt hcop hb⟩
  · rintro ⟨hnot, hall⟩
    apply le_antisymm
    · by_contra hlt
      exact (not_isSolvable_frobeniusNumber hcop) (hall _ (lt_of_not_ge hlt))
    · exact (isGreatest_not_isSolvable_frobeniusNumber hcop).2 hnot

/-- Upper-bound characterization of `frobeniusNumber a` when `tupleGcd a = 1`:
`frobeniusNumber a ≤ g` if and only if every integer `b > g` is solvable. -/
theorem frobeniusNumber_le_iff {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1) {g : ℤ} :
    frobeniusNumber a ≤ g ↔ ∀ b : ℤ, g < b → IsSolvable a b := by
  constructor
  · intro hle b hb
    exact isSolvable_of_frobeniusNumber_lt hcop (hle.trans_lt hb)
  · intro hall
    by_contra hlt
    exact (not_isSolvable_frobeniusNumber hcop) (hall _ (lt_of_not_ge hlt))

/-- Lower-bound characterization of `frobeniusNumber a` when `tupleGcd a = 1`:
`g < frobeniusNumber a` if and only if there exists an unsolvable integer `b > g`. -/
theorem lt_frobeniusNumber_iff {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1) {g : ℤ} :
    g < frobeniusNumber a ↔ ∃ b : ℤ, g < b ∧ ¬ IsSolvable a b := by
  rw [← not_le, frobeniusNumber_le_iff hcop]
  push Not
  rfl

/-- Antitonicity of `frobeniusNumber` under range inclusion for coprime tuples: enlarging the
generator set can only decrease or preserve the Frobenius number. -/
theorem frobeniusNumber_anti_range {n m : ℕ} {a : Fin n → ℕ} {a' : Fin m → ℕ}
    (hcop : tupleGcd a = 1) (hsub : Set.range a ⊆ Set.range a') :
    frobeniusNumber a' ≤ frobeniusNumber a := by
  have hcop' : tupleGcd a' = 1 := tupleGcd_eq_one_of_range_subset hcop hsub
  rw [frobeniusNumber_le_iff hcop']
  intro b hb
  exact (isSolvable_of_frobeniusNumber_lt hcop hb).mono_range hsub

/-- When `tupleGcd a = 1` and all entries `a i` are positive, `frobeniusNumber a = -1` if and only
if `1` occurs among the coefficients `a i`. -/
theorem frobeniusNumber_eq_neg_one_iff {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1)
    (ha : ∀ i, 0 < a i) :
    frobeniusNumber a = -1 ↔ 1 ∈ Set.range a := by
  have hnum : (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_range_iff a).mpr hcop
  rw [frobeniusNumber_def, AddSubmonoid.numericalFrobenius_eq_neg_one_iff hnum]
  constructor
  · intro htop
    have h1 : (1 : ℕ) ∈ AddSubmonoid.closure (Set.range a) := by simp [htop]
    rw [← isSolvable_natCast_iff_mem_closure, isSolvable_natCast_iff_exists_nat] at h1
    rcases h1 with ⟨x, hx⟩
    have hex : ∃ i, a i * x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i, a i * x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    rcases hex with ⟨i, hne⟩
    have hle : a i * x i ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
    have hxi_pos : 0 < x i := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    have hai_le : a i ≤ a i * x i := Nat.le_mul_of_pos_right (a i) hxi_pos
    have hai_pos : 0 < a i := ha i
    have hai_eq : a i = 1 := by omega
    exact ⟨i, hai_eq⟩
  · intro h1
    rw [eq_top_iff]
    intro m _
    simpa only [smul_eq_mul, mul_one] using nsmul_mem (AddSubmonoid.subset_closure h1) m

/-- When `tupleGcd a = 1` and every entry satisfies `1 < a i`, `frobeniusNumber a` is
non-negative. -/
theorem frobeniusNumber_nonneg_of_one_lt {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1)
    (ha : ∀ i, 1 < a i) :
    0 ≤ frobeniusNumber a := by
  have h1_not_solv : ¬ IsSolvable a 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, isSolvable_natCast_iff_exists_nat]
    rintro ⟨x, hx⟩
    have hex : ∃ i, a i * x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i, a i * x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    rcases hex with ⟨i, hne⟩
    have hle : a i * x i ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j * x j)) (Finset.mem_univ i)
    have hxi_pos : 0 < x i := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    have hai_le : a i ≤ a i * x i := Nat.le_mul_of_pos_right (a i) hxi_pos
    have hai_gt : 1 < a i := ha i
    omega
  have hle : (1 : ℤ) ≤ frobeniusNumber a :=
    (isGreatest_not_isSolvable_frobeniusNumber hcop).2 h1_not_solv
  omega

/-- Bridge to Mathlib's `FrobeniusNumber` predicate when `tupleGcd a = 1` and `∀ i, 1 < a i`. -/
theorem mathlib_frobeniusNumber_toNat {n : ℕ} {a : Fin n → ℕ} (hcop : tupleGcd a = 1)
    (ha : ∀ i, 1 < a i) :
    FrobeniusNumber (frobeniusNumber a).toNat (Set.range a) := by
  have hnum : (AddSubmonoid.closure (Set.range a)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_range_iff a).mpr hcop
  have htop : AddSubmonoid.closure (Set.range a) ≠ ⊤ := by
    intro h_eq
    have hneg : frobeniusNumber a = -1 := by
      rw [frobeniusNumber_def, h_eq, AddSubmonoid.numericalFrobenius_top]
    have hnonneg := frobeniusNumber_nonneg_of_one_lt hcop ha
    omega
  rw [frobeniusNumber_def]
  exact AddSubmonoid.frobeniusNumber_numericalFrobenius hnum htop

end Papers.arxiv_2408_17266
