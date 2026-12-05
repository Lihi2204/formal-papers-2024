module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Data.PNat.Prime
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENat

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Practical Sets, Quasi-Practical Numbers, and Foundations of $A$-Practical Numbers

This module formalizes Sections 1 and 2 of Andrzej Kukla and Piotr Miska,
*"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`), together with the core
carriers for $A$-practical numbers and the partial order $\prec$ used across Sections 3 and 4.

Positive integers are modeled on `ℕ+` (`PNat`) and nonnegative integers on `ℕ`. For `A : Set ℕ+`,
its element sum $S_A$ is modeled in `ℕ∞` as `setSum A := ∑' a : A, ((a : ℕ) : ℕ∞)`, taking `0`
on `∅`, the finite sum on finite sets, and `⊤` on infinite sets.

## Main declarations

- **Divisors, proper divisors, aliquot sum, and $\sigma_1$ on `ℕ+`**:
  `divisors`, `divisorsSet`, `properDivisors`, `properDivisorsSet`,
  `aliquotSum`, `sigmaOne`, `divisorsSet_inter_divisorsSet_eq_gcd`,
  `sigmaOne_eq_aliquotSum_add`, `sigmaOne_two_pow`, `sigmaOne_mul_of_coprime`.
- **Set sum $S_A$, subset sums, and practical sets**:
  `setSum`, `setSum_eq_top_iff`, `IsSubsetSum`, `IsPracticalSet`,
  `isPracticalSet_finite_iff`, `isPracticalSet_infinite_iff`.
- **Practical numbers, quasi-practical numbers, $A$-practical numbers, and $\prec$**:
  `IsPractical`, `isPractical_iff_isPracticalSet_divisorsSet`,
  `isPractical_iff_stewart`, `isPractical_iff_stewart_prod`,
  `IsQuasiPractical`, `IsAPractical`, `practicalOf`, `PracticalLe` (`≺ₚ`).
- **Extension, characterizations, initial segments, and canonical families**:
  `isPracticalSet_empty`, `IsPracticalSet.one_mem_of_nonempty`,
  `IsPracticalSet.two_mem_of_two_le_encard`, `IsPracticalSet.mono_of_infinite`,
  `isPracticalSet_union_singleton_iff`, `isPracticalSet_range_fin_iff`,
  `isPracticalSet_range_nat_iff`, `IsPracticalSet.sdiff_max`,
  `IsPracticalSet.inter_Iic`, `IsPracticalSet.inter_Iio`,
  `isPracticalSet_Icc_one`, `isPracticalSet_univ`, `fibPNat`,
  `isPracticalSet_fib_Icc`, `isPracticalSet_fib_all`, `nthPractical`,
  `isPracticalSet_first_practical`, `isPracticalSet_all_practical`.
- **Quasi-practical numbers, predecessor/maximum criteria, and multiplicative closure**:
  `isQuasiPractical_iff_isPractical_or_prime`,
  `isPracticalSet_iff_forall_pred_isSubsetSum`, `isPracticalSet_iff_forall_lt_max`,
  `forall_lt_isSubsetSum_divisors_iff_forall_lt_sigmaOne`,
  `isPracticalSet_mul_insert_one_range_fin_iff`,
  `isPracticalSet_mul_insert_one_range_nat_iff`,
  `IsPracticalSet.mul_of_union`, `IsPracticalSet.mul_of_subset`,
  `IsPracticalSet.mul`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 1:
  `isPractical_iff_stewart`, `isPractical_iff_stewart_prod`, `setSum`,
  `IsSubsetSum`, `IsPracticalSet`, `isPractical_iff_isPracticalSet_divisorsSet`,
  `IsAPractical`, `practicalOf`.
- `arXiv:2405.18225v1`, Section 2:
  - Elementary observations: `isPracticalSet_empty`,
    `IsPracticalSet.one_mem_of_nonempty`, `IsPracticalSet.one_mem_of_one_le_encard`,
    `isPracticalSet_singleton_iff`, `IsPracticalSet.two_mem_of_nontrivial`,
    `IsPracticalSet.two_mem_of_two_le_encard`, `IsPracticalSet.mono_of_infinite`.
  - `\label{3: extension lemma}`: `isPracticalSet_union_singleton_iff`,
    `isPracticalSet_insert_iff`.
  - `\label{3: practical sets characterization}` and infinite-set remark:
    `isPracticalSet_range_fin_iff`, `isPracticalSet_finite_nonempty_iff_orderEmbOfFin`,
    `isPracticalSet_range_nat_iff`.
  - `\label{3: remove max from practical set}`: `IsPracticalSet.sdiff_max`,
    `IsPracticalSet.inter_Iio`, `IsPracticalSet.inter_Iic`.
  - Examples: `isPracticalSet_Icc_one`, `isPracticalSet_univ`,
    `isPracticalSet_fib_Icc`, `isPracticalSet_fib_Icc_image`,
    `isPracticalSet_fib_all`, `isPracticalSet_fib_all_nat`,
    `isPracticalSet_first_practical`, `isPracticalSet_all_practical`.
  - `\label{3: quasi-practical = prime + practical}`: `IsQuasiPractical`,
    `isQuasiPractical_iff_isPractical_or_prime`.
  - Predecessor criterion and `\label{3: equivalence of set practicality}`:
    `isPracticalSet_iff_forall_pred_isSubsetSum`, `isPracticalSet_iff_forall_lt_max`,
    `forall_lt_isSubsetSum_divisors_iff_forall_lt_sigmaOne`.
  - `\label{3: second extension lemma}`, infinite-set remark, and
    `\label{3: product of sets theorem - special case with A cup B}`:
    `isPracticalSet_mul_insert_one_range_fin_iff`,
    `isPracticalSet_mul_insert_one_range_fin_iff_or_empty`,
    `isPracticalSet_mul_insert_one_range_nat_iff`,
    `isPracticalSet_mul_insert_one_range_nat_iff_or_empty`,
    `IsPracticalSet.mul_of_union`, `IsPracticalSet.mul_of_subset`,
    `IsPracticalSet.mul`.
- `arXiv:2405.18225v1`, Section 3: `PracticalLe` (`≺ₚ`).

## Formalization Notes

- In `arXiv:2405.18225v1`, the Second Extension Lemma and its
  infinite-set remark state $A B$ is practical if and only if $b_r \le S_{A B_{r-1}} + 1$ for all
  $r$, assuming only that $A \subset \mathbb{N}$ is practical and $B = \{1, b_1, \dots, b_m\}$ with
  $1 < b_1 < \dots < b_m$. When $A = \emptyset$ (practical by Section 2) and $m \ge 1$,
  $A B = \emptyset$ is practical while $S_{A B_{r-1}} + 1 = 1 < b_r$ since $b_r \ge 2$. Requiring
  `A.Nonempty` (`isPracticalSet_mul_insert_one_range_fin_iff`,
  `isPracticalSet_mul_insert_one_range_nat_iff`) or disjoining `A = ∅`
  (`isPracticalSet_mul_insert_one_range_fin_iff_or_empty`,
  `isPracticalSet_mul_insert_one_range_nat_iff_or_empty`) gives the exact characterization; all
  downstream product corollaries hold unconditionally including `A = ∅`.
-/

@[expose] public section

namespace Papers.arxiv_2405_18225

open scoped Pointwise ArithmeticFunction.sigma

/-! ### Divisors, Proper Divisors, Aliquot Sum, and $\sigma_1$ on `ℕ+` -/

section Divisors

/-- The finset of positive divisors of `n : ℕ+`. -/
def divisors (n : ℕ+) : Finset ℕ+ := (n : ℕ).divisors.subtype (0 < ·)

theorem divisors_def (n : ℕ+) : divisors n = (n : ℕ).divisors.subtype (0 < ·) := rfl

@[simp, grind =]
theorem mem_divisors {d n : ℕ+} : d ∈ divisors n ↔ d ∣ n := by
  change (⟨d.1, d.2⟩ : {x : ℕ // 0 < x}) ∈ (n : ℕ).divisors.subtype (0 < ·) ↔ _
  rw [Finset.mem_subtype, PNat.dvd_iff]
  exact Nat.mem_divisors.trans (and_iff_left n.ne_zero)

/-- `1` belongs to `divisors n` for every `n : ℕ+`. -/
theorem one_mem_divisors (n : ℕ+) : 1 ∈ divisors n := mem_divisors.mpr (one_dvd n)

/-- `n` belongs to `divisors n` for every `n : ℕ+`. -/
theorem self_mem_divisors (n : ℕ+) : n ∈ divisors n := mem_divisors.mpr dvd_rfl

/-- Every divisor of `n : ℕ+` is at most `n`. -/
theorem le_of_mem_divisors {d n : ℕ+} (h : d ∈ divisors n) : d ≤ n :=
  PNat.le_of_dvd (mem_divisors.mp h)

/-- Coercing `divisors n` into `ℕ` via `Finset.image` recovers `(n : ℕ).divisors`. -/
theorem image_coe_divisors (n : ℕ+) : (divisors n).image ((↑) : ℕ+ → ℕ) = (n : ℕ).divisors := by
  ext x
  simp only [Finset.mem_image, mem_divisors, PNat.dvd_iff, Nat.mem_divisors, ne_eq,
    PNat.ne_zero, not_false_eq_true, and_true]
  exact ⟨fun ⟨d, hd, hdx⟩ ↦ hdx ▸ hd, fun hx ↦ ⟨⟨x, Nat.pos_of_dvd_of_pos hx n.pos⟩, hx, rfl⟩⟩

/-- The set $D(n)$ of positive divisors of `n : ℕ+`. -/
def divisorsSet (n : ℕ+) : Set ℕ+ := (divisors n : Set ℕ+)
theorem divisorsSet_def (n : ℕ+) : divisorsSet n = (divisors n : Set ℕ+) := rfl
@[simp, grind =] theorem mem_divisorsSet {d n : ℕ+} : d ∈ divisorsSet n ↔ d ∣ n := by
  simp [divisorsSet]

/-- The divisor set $D(n)$ is finite. -/
theorem finite_divisorsSet (n : ℕ+) : (divisorsSet n).Finite := (divisors n).finite_toSet
/-- `1` belongs to $D(n)$ for every `n : ℕ+`. -/
theorem one_mem_divisorsSet (n : ℕ+) : 1 ∈ divisorsSet n := mem_divisorsSet.mpr (one_dvd n)
/-- `n` belongs to $D(n)$ for every `n : ℕ+`. -/
theorem self_mem_divisorsSet (n : ℕ+) : n ∈ divisorsSet n := mem_divisorsSet.mpr dvd_rfl
@[simp] theorem divisorsSet_one : divisorsSet 1 = {1} := by ext d; simp [PNat.dvd_iff]

/-- For a prime `p : ℕ+`, $D(p) = \{1, p\}$. -/
theorem divisorsSet_prime {p : ℕ+} (hp : p.Prime) : divisorsSet p = {1, p} := by
  ext d; simp [PNat.dvd_prime hp]

/-- Every element of $D(n)$ lies in `Set.Iic n`. -/
theorem divisorsSet_subset_Iic (n : ℕ+) : divisorsSet n ⊆ Set.Iic n :=
  fun _ hd ↦ PNat.le_of_dvd (mem_divisorsSet.mp hd)

/-- Divisibility implies inclusion of divisor sets. -/
theorem divisorsSet_mono_of_dvd {m n : ℕ+} (h : m ∣ n) : divisorsSet m ⊆ divisorsSet n :=
  fun _ hd ↦ mem_divisorsSet.mpr (dvd_trans (mem_divisorsSet.mp hd) h)

/-- The intersection of $D(n)$ and $D(m)$ is $D(\gcd(n, m))$. -/
theorem divisorsSet_inter_divisorsSet_eq_gcd (n m : ℕ+) :
    divisorsSet n ∩ divisorsSet m = divisorsSet (PNat.gcd n m) := by
  ext d; simp only [Set.mem_inter_iff, mem_divisorsSet]
  exact ⟨fun ⟨hn, hm⟩ ↦ PNat.dvd_gcd hn hm,
    fun h ↦ ⟨dvd_trans h (PNat.gcd_dvd_left n m), dvd_trans h (PNat.gcd_dvd_right n m)⟩⟩

/-- The finset of proper positive divisors of `n : ℕ+`. -/
def properDivisors (n : ℕ+) : Finset ℕ+ := (n : ℕ).properDivisors.subtype (0 < ·)
theorem properDivisors_def (n : ℕ+) :
    properDivisors n = (n : ℕ).properDivisors.subtype (0 < ·) := rfl

@[simp, grind =]
theorem mem_properDivisors {d n : ℕ+} : d ∈ properDivisors n ↔ d ∣ n ∧ d < n := by
  change (⟨d.1, d.2⟩ : {x : ℕ // 0 < x}) ∈ (n : ℕ).properDivisors.subtype (0 < ·) ↔ _
  rw [Finset.mem_subtype, PNat.dvd_iff, ← PNat.coe_lt_coe]
  exact Nat.mem_properDivisors

/-- The set $S(n)$ of proper positive divisors of `n : ℕ+`. -/
def properDivisorsSet (n : ℕ+) : Set ℕ+ := (properDivisors n : Set ℕ+)
theorem properDivisorsSet_def (n : ℕ+) : properDivisorsSet n = (properDivisors n : Set ℕ+) := rfl
@[simp, grind =]
theorem mem_properDivisorsSet {d n : ℕ+} : d ∈ properDivisorsSet n ↔ d ∣ n ∧ d < n := by
  simp [properDivisorsSet]

/-- The proper divisor set $S(n)$ is finite. -/
theorem finite_properDivisorsSet (n : ℕ+) : (properDivisorsSet n).Finite :=
  (properDivisors n).finite_toSet

@[simp]
theorem properDivisorsSet_one : properDivisorsSet 1 = ∅ := by
  ext d
  simp only [mem_properDivisorsSet, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ hlt ↦ not_lt_of_ge one_le hlt

/-- For a prime `p : ℕ+`, $S(p) = \{1\}$. -/
theorem properDivisorsSet_prime {p : ℕ+} (hp : p.Prime) : properDivisorsSet p = {1} := by
  ext d
  simp only [mem_properDivisorsSet, PNat.dvd_prime hp, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hlt⟩ ↦ h.resolve_right hlt.ne, fun h ↦ ⟨Or.inl h, h ▸ hp.one_lt⟩⟩

/-- Decomposing $D(n)$ as $S(n) \cup \{n\}$. -/
theorem divisorsSet_eq_properDivisorsSet_union_singleton (n : ℕ+) :
    divisorsSet n = properDivisorsSet n ∪ {n} := by
  ext d
  simp only [mem_divisorsSet, Set.mem_union, mem_properDivisorsSet, Set.mem_singleton_iff]
  refine ⟨fun hd ↦ ?_, fun h ↦ h.elim And.left (fun heq ↦ heq ▸ dvd_rfl)⟩
  exact (lt_or_eq_of_le (PNat.le_of_dvd hd)).imp (fun hlt ↦ ⟨hd, hlt⟩) id

/-- `n` does not belong to $S(n)$. -/
theorem notMem_properDivisorsSet_self (n : ℕ+) : n ∉ properDivisorsSet n := by simp

/-- Every proper divisor of `n` is a divisor of `n`. -/
theorem properDivisorsSet_subset_divisorsSet (n : ℕ+) : properDivisorsSet n ⊆ divisorsSet n :=
  fun _ hd ↦ mem_divisorsSet.mpr (mem_properDivisorsSet.mp hd).1

/-- Every proper divisor of `n` is strictly less than `n`. -/
theorem properDivisorsSet_subset_Iio (n : ℕ+) : properDivisorsSet n ⊆ Set.Iio n :=
  fun _ hd ↦ (mem_properDivisorsSet.mp hd).2

/-- The aliquot sum $s(n) = \sum_{d \in S(n)} d$ of a positive integer `n : ℕ+`. -/
def aliquotSum (n : ℕ+) : ℕ := ∑ d ∈ properDivisors n, (d : ℕ)
theorem aliquotSum_def (n : ℕ+) : aliquotSum n = ∑ d ∈ properDivisors n, (d : ℕ) := rfl

/-- The sum-of-divisors function $\sigma(n) = \sigma_1(n)$ on `ℕ+`. -/
def sigmaOne (n : ℕ+) : ℕ := σ 1 (n : ℕ)
theorem sigmaOne_def (n : ℕ+) : sigmaOne n = σ 1 (n : ℕ) := rfl

/-- Expressing `sigmaOne n` as the sum over `divisors n`. -/
theorem sigmaOne_eq_sum_divisors (n : ℕ+) : sigmaOne n = ∑ d ∈ divisors n, (d : ℕ) := by
  rw [sigmaOne_def, ArithmeticFunction.sigma_one_apply, ← image_coe_divisors,
    Finset.sum_image (fun _ _ _ _ h ↦ PNat.coe_injective h)]

/-- Relating $\sigma(n)$ and the aliquot sum $s(n)$: $\sigma(n) = s(n) + n$. -/
theorem sigmaOne_eq_aliquotSum_add (n : ℕ+) : sigmaOne n = aliquotSum n + (n : ℕ) := by
  have hins : divisors n = insert n (properDivisors n) := by
    ext d; simp only [mem_divisors, Finset.mem_insert, mem_properDivisors]
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim (fun heq ↦ heq ▸ dvd_rfl) And.left⟩
    exact (lt_or_eq_of_le (PNat.le_of_dvd hd)).elim (fun hlt ↦ Or.inr ⟨hd, hlt⟩) Or.inl
  rw [sigmaOne_eq_sum_divisors, hins, Finset.sum_insert (by simp), aliquotSum_def, add_comm]

@[simp] theorem aliquotSum_one : aliquotSum 1 = 0 := by
  have hempty : properDivisors (1 : ℕ+) = ∅ := by
    ext d; simp only [mem_properDivisors, Finset.notMem_empty, iff_false, not_and]
    exact fun _ hlt ↦ not_lt_of_ge one_le hlt
  simp [aliquotSum_def, hempty]

@[simp] theorem sigmaOne_one : sigmaOne 1 = 1 := by simp [sigmaOne_eq_aliquotSum_add]

/-- For a prime `p : ℕ+`, the aliquot sum $s(p)$ equals `1`. -/
theorem aliquotSum_prime {p : ℕ+} (hp : p.Prime) : aliquotSum p = 1 := by
  have hp_fin : properDivisors p = {1} := by
    rw [← Finset.coe_inj, ← properDivisorsSet_def, properDivisorsSet_prime hp, Finset.coe_singleton]
  simp [aliquotSum_def, hp_fin]

/-- For a prime `p : ℕ+`, $\sigma(p) = p + 1$. -/
theorem sigmaOne_prime {p : ℕ+} (hp : p.Prime) : sigmaOne p = (p : ℕ) + 1 := by
  rw [sigmaOne_eq_aliquotSum_add, aliquotSum_prime hp, add_comm]

/-- For every `k : ℕ`, $\sigma(2^k) = 2^{k+1} - 1$. -/
theorem sigmaOne_two_pow (k : ℕ) : sigmaOne ((2 : ℕ+) ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigmaOne_def, PNat.pow_coe, PNat.val_ofNat,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (k + 1)
  norm_num at h; omega

/-- Multiplicativity of $\sigma$ on coprime positive integers. -/
theorem sigmaOne_mul_of_coprime {m n : ℕ+} (h : m.Coprime n) :
    sigmaOne (m * n) = sigmaOne m * sigmaOne n := by
  rw [sigmaOne_def, sigmaOne_def, sigmaOne_def, PNat.mul_coe]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (PNat.coprime_coe.mpr h)

end Divisors

/-! ### Set Sum $S_A$, Subset Sums, and Practical Sets -/

section PracticalSetsDefs

/-- The extended-natural sum $S_A = \sum_{a \in A} a \in \mathbb{N}_\infty$ of `A : Set ℕ+`. -/
noncomputable def setSum (A : Set ℕ+) : ℕ∞ := ∑' a : A, ((a : ℕ) : ℕ∞)
theorem setSum_def (A : Set ℕ+) : setSum A = ∑' a : A, ((a : ℕ) : ℕ∞) := rfl
@[simp] theorem setSum_empty : setSum ∅ = 0 := by simp [setSum]
@[simp] theorem setSum_singleton (a : ℕ+) : setSum {a} = (a : ℕ) := by simp [setSum]

/-- On the coercion of a finset `F : Finset ℕ+`, `setSum` agrees with the finite sum. -/
theorem setSum_coe_finset (F : Finset ℕ+) : setSum (F : Set ℕ+) = ∑ a ∈ F, ((a : ℕ) : ℕ∞) :=
  Finset.tsum_subtype F fun a : ℕ+ ↦ ((a : ℕ) : ℕ∞)

/-- On a finite set `A : Set ℕ+`, `setSum A` equals the sum over `hA.toFinset`. -/
theorem setSum_finite {A : Set ℕ+} (hA : A.Finite) :
    setSum A = ∑ a ∈ hA.toFinset, ((a : ℕ) : ℕ∞) := by
  rw [← setSum_coe_finset hA.toFinset, Set.Finite.coe_toFinset]

/-- Monotonicity of `setSum` with respect to set inclusion. -/
theorem setSum_mono {A B : Set ℕ+} (h : A ⊆ B) : setSum A ≤ setSum B :=
  tsum_le_of_subset (f := fun a : ℕ+ ↦ ((a : ℕ) : ℕ∞)) h

/-- Every element of `A` is bounded above by `setSum A` in `ℕ∞`. -/
theorem le_setSum_of_mem {A : Set ℕ+} {a : ℕ+} (ha : a ∈ A) : ((a : ℕ) : ℕ∞) ≤ setSum A := by
  simpa using setSum_mono (Set.singleton_subset_iff.mpr ha)

/-- Inserting a fresh element `a ∉ A` adds `(a : ℕ)` to `setSum A`. -/
theorem setSum_insert_of_notMem {a : ℕ+} {A : Set ℕ+} (ha : a ∉ A) :
    setSum (insert a A) = (a : ℕ) + setSum A :=
  tsum_insert (f := fun x : ℕ+ ↦ ((x : ℕ) : ℕ∞)) ha

/-- Additivity of `setSum` on disjoint unions. -/
theorem setSum_union_disjoint {A B : Set ℕ+} (h : Disjoint A B) :
    setSum (A ∪ B) = setSum A + setSum B :=
  tsum_union_of_disjoint (f := fun x : ℕ+ ↦ ((x : ℕ) : ℕ∞)) h

/-- The sum $S_A$ equals `⊤` if and only if `A` is infinite. -/
theorem setSum_eq_top_iff {A : Set ℕ+} : setSum A = ⊤ ↔ A.Infinite := by
  constructor
  · intro htop hfin
    rw [setSum_finite hfin] at htop
    exact (ENat.sum_ne_top (f := fun a : ℕ+ ↦ ((a : ℕ) : ℕ∞))).mpr
      (fun a _ ↦ ENat.natCast_ne_top (a : ℕ)) htop
  · intro hinf
    by_contra hne
    lift setSum A to ℕ using hne with S hS
    rcases hinf.exists_subset_card_eq (S + 1) with ⟨F, hFA, hcard⟩
    have hcard_le : ((S + 1 : ℕ) : ℕ∞) ≤ setSum (F : Set ℕ+) := by
      rw [setSum_coe_finset, ← Nat.cast_sum, Nat.cast_le, ← hcard, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a _ ↦ a.pos
    have hle : ((S + 1 : ℕ) : ℕ∞) ≤ (S : ℕ∞) :=
      hcard_le.trans ((setSum_mono hFA).trans hS.symm.le)
    exact Nat.not_succ_le_self S (Nat.cast_le.mp hle)

/-- The sum $S_A$ is finite (`≠ ⊤`) if and only if `A` is finite. -/
theorem setSum_ne_top_iff {A : Set ℕ+} : setSum A ≠ ⊤ ↔ A.Finite := by
  rw [ne_eq, setSum_eq_top_iff, Set.not_infinite]

@[simp] theorem setSum_divisorsSet (n : ℕ+) : setSum (divisorsSet n) = sigmaOne n := by
  rw [divisorsSet_def, setSum_coe_finset, sigmaOne_eq_sum_divisors, Nat.cast_sum]

@[simp]
theorem setSum_properDivisorsSet (n : ℕ+) : setSum (properDivisorsSet n) = aliquotSum n := by
  rw [properDivisorsSet_def, setSum_coe_finset, aliquotSum_def, Nat.cast_sum]

/-- `IsSubsetSum A k` asserts that `k : ℕ` is the sum of some finite subset of `A : Set ℕ+`. -/
def IsSubsetSum (A : Set ℕ+) (k : ℕ) : Prop :=
  ∃ D : Finset ℕ+, (D : Set ℕ+) ⊆ A ∧ ∑ d ∈ D, (d : ℕ) = k
theorem isSubsetSum_def (A : Set ℕ+) (k : ℕ) :
    IsSubsetSum A k = ∃ D : Finset ℕ+, (D : Set ℕ+) ⊆ A ∧ ∑ d ∈ D, (d : ℕ) = k := rfl
@[simp, grind =] theorem isSubsetSum_iff {A : Set ℕ+} {k : ℕ} :
    IsSubsetSum A k ↔ ∃ D : Finset ℕ+, (D : Set ℕ+) ⊆ A ∧ ∑ d ∈ D, (d : ℕ) = k := Iff.rfl
@[simp high] theorem isSubsetSum_zero (A : Set ℕ+) : IsSubsetSum A 0 := ⟨∅, by simp, by simp⟩

/-- Monotonicity of `IsSubsetSum` in the ambient set. -/
theorem IsSubsetSum.mono {A B : Set ℕ+} {k : ℕ} (hAB : A ⊆ B) :
    IsSubsetSum A k → IsSubsetSum B k := fun ⟨D, hDA, hsum⟩ ↦ ⟨D, hDA.trans hAB, hsum⟩

/-- Bridging `IsSubsetSum` on a coerced finset with `Nat.SubsetSum`. -/
theorem isSubsetSum_coe_finset_iff_natSubsetSum (F : Finset ℕ+) (k : ℕ) :
    IsSubsetSum (F : Set ℕ+) k ↔ Nat.SubsetSum (F.image ((↑) : ℕ+ → ℕ)) k := by
  classical
  rw [isSubsetSum_iff, Nat.subsetSum_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hDF, rfl⟩
    exact ⟨D.image ((↑) : ℕ+ → ℕ), Finset.image_subset_image (Finset.coe_subset.mp hDF),
      Finset.sum_image fun _ _ _ _ h ↦ PNat.coe_injective h⟩
  · rintro ⟨S, hSF, rfl⟩
    let D : Finset ℕ+ := F.filter fun a ↦ (a : ℕ) ∈ S
    have hD_img : D.image ((↑) : ℕ+ → ℕ) = S := by
      ext x; simp only [D, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨a, ⟨_, haS⟩, hax⟩ ↦ hax ▸ haS, fun hxS ↦ ?_⟩
      rcases Finset.mem_image.mp (hSF hxS) with ⟨a, haF, rfl⟩
      exact ⟨a, ⟨haF, hxS⟩, rfl⟩
    exact ⟨D, Finset.coe_subset.mpr (Finset.filter_subset _ F), by
      rw [← hD_img, Finset.sum_image (fun _ _ _ _ h ↦ PNat.coe_injective h)]⟩

/-- A set `A : Set ℕ+` is *practical* if every `k : ℕ` with `(k : ℕ∞) ≤ setSum A` is a finite
subset sum of elements of `A`. -/
def IsPracticalSet (A : Set ℕ+) : Prop := ∀ k : ℕ, (k : ℕ∞) ≤ setSum A → IsSubsetSum A k
theorem isPracticalSet_def (A : Set ℕ+) :
    IsPracticalSet A = ∀ k : ℕ, (k : ℕ∞) ≤ setSum A → IsSubsetSum A k := rfl
theorem isPracticalSet_iff {A : Set ℕ+} :
    IsPracticalSet A ↔ ∀ k : ℕ, (k : ℕ∞) ≤ setSum A → IsSubsetSum A k := Iff.rfl

/-- Characterization of `IsPracticalSet` on a finite set `A`. -/
theorem isPracticalSet_finite_iff {A : Set ℕ+} (hA : A.Finite) :
    IsPracticalSet A ↔ ∀ k : ℕ, k ≤ ∑ a ∈ hA.toFinset, (a : ℕ) → IsSubsetSum A k := by
  simp only [isPracticalSet_iff, setSum_finite hA, ← Nat.cast_sum, Nat.cast_le]

/-- Characterization of `IsPracticalSet` on an infinite set `A`: every natural number is a finite
subset sum of `A`. -/
theorem isPracticalSet_infinite_iff {A : Set ℕ+} (hA : A.Infinite) :
    IsPracticalSet A ↔ ∀ k : ℕ, IsSubsetSum A k := by
  rw [isPracticalSet_iff, setSum_eq_top_iff.mpr hA]; simp

end PracticalSetsDefs

/-! ### Elementary Observations on Practical Sets -/

section ElementaryObservations

/-- The empty set is practical. -/
@[simp]
theorem isPracticalSet_empty : IsPracticalSet ∅ := by
  intro k hk
  rw [setSum_empty] at hk
  obtain rfl : k = 0 := by simpa using hk
  exact isSubsetSum_zero ∅

/-- Every nonempty practical set contains `1`. -/
theorem IsPracticalSet.one_mem_of_nonempty {A : Set ℕ+} (hA : IsPracticalSet A)
    (hne : A.Nonempty) : (1 : ℕ+) ∈ A := by
  rcases hne with ⟨x, hx⟩
  rcases hA 1 ((Nat.cast_le.mpr x.pos).trans (le_setSum_of_mem hx)) with ⟨D, hDA, hsum⟩
  have hDne : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hsum; simp at hsum
  rcases hDne with ⟨d, hd⟩
  have hd_le : (d : ℕ) ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
  have hd_eq : d = 1 := PNat.eq (by rw [PNat.one_coe]; have := d.pos; omega)
  exact hd_eq ▸ hDA hd

/-- If `1 ≤ A.encard` and `A` is practical, then `1 ∈ A`. -/
theorem IsPracticalSet.one_mem_of_one_le_encard {A : Set ℕ+} (h1 : 1 ≤ A.encard)
    (hA : IsPracticalSet A) : (1 : ℕ+) ∈ A :=
  hA.one_mem_of_nonempty (Set.one_le_encard_iff_nonempty.mp h1)

/-- A singleton `{a}` is practical if and only if `a = 1`. -/
@[simp]
theorem isPracticalSet_singleton_iff {a : ℕ+} : IsPracticalSet {a} ↔ a = 1 := by
  constructor
  · exact fun h ↦ (Set.mem_singleton_iff.mp (h.one_mem_of_nonempty (Set.singleton_nonempty a))).symm
  · rintro rfl k hk
    rw [setSum_singleton, PNat.one_coe, Nat.cast_one] at hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · exact isSubsetSum_zero {1}
    · exact ⟨{1}, by simp, by simp⟩

/-- Every practical set with at least two distinct elements contains `2`. -/
theorem IsPracticalSet.two_mem_of_nontrivial {A : Set ℕ+} (hA : IsPracticalSet A)
    (hnt : A.Nontrivial) : (2 : ℕ+) ∈ A := by
  rcases hnt.exists_ne 1 with ⟨x, hxA, hx1⟩
  have hx2 : 2 ≤ (x : ℕ) := by
    have hx_ne : (x : ℕ) ≠ 1 := fun h ↦ hx1 (PNat.eq h)
    have := x.pos; omega
  rcases hA 2 ((Nat.cast_le.mpr hx2).trans (le_setSum_of_mem hxA)) with ⟨D, hDA, hsum⟩
  by_contra h2A
  have hD_sub : D ⊆ {1} := fun d hd ↦ by
    have hd_le : (d : ℕ) ≤ 2 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
    have := d.pos
    rcases (by omega : (d : ℕ) = 1 ∨ (d : ℕ) = 2) with hd1 | hd2
    · exact Finset.mem_singleton.mpr (PNat.eq hd1)
    · have hd2' : d = 2 := PNat.eq (hd2.trans (PNat.val_ofNat 2).symm)
      exact absurd (hd2' ▸ hDA hd) h2A
  have hle1 := Finset.sum_le_sum_of_subset (f := fun d : ℕ+ ↦ (d : ℕ)) hD_sub
  simp only [Finset.sum_singleton, PNat.one_coe] at hle1
  omega

/-- If `2 ≤ A.encard` and `A` is practical, then `2 ∈ A`. -/
theorem IsPracticalSet.two_mem_of_two_le_encard {A : Set ℕ+} (h2 : 2 ≤ A.encard)
    (hA : IsPracticalSet A) : (2 : ℕ+) ∈ A :=
  hA.two_mem_of_nontrivial
    (Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) h2))

/-- Any superset of an infinite practical set is practical. -/
theorem IsPracticalSet.mono_of_infinite {A B : Set ℕ+} (hinf : A.Infinite)
    (hA : IsPracticalSet A) (hAB : A ⊆ B) : IsPracticalSet B :=
  fun k _ ↦ ((isPracticalSet_infinite_iff hinf).mp hA k).mono hAB

end ElementaryObservations

/-! ### Practical Numbers, Quasi-Practical Numbers, $A$-Practical Numbers, and $\prec$ -/

section PracticalCarriers

/-- A positive integer `n : ℕ+` is *practical* if `(n : ℕ)` is practical. -/
def IsPractical (n : ℕ+) : Prop := PaperLib.Nat.IsPractical (n : ℕ)
theorem isPractical_def (n : ℕ+) :
    IsPractical n = PaperLib.Nat.IsPractical (n : ℕ) := rfl
@[simp, grind =] theorem isPractical_iff_coe {n : ℕ+} :
    IsPractical n ↔ PaperLib.Nat.IsPractical (n : ℕ) :=
  Iff.rfl
@[simp high, grind .] theorem isPractical_one : IsPractical (1 : ℕ+) :=
  PaperLib.Nat.isPractical_one
@[simp high, grind .] theorem isPractical_two : IsPractical (2 : ℕ+) :=
  PaperLib.Nat.isPractical_two

/-- Closure of `IsPractical` under left multiplication by `2`. -/
theorem IsPractical.two_mul {n : ℕ+} (h : IsPractical n) : IsPractical (2 * n) :=
  isPractical_iff_coe.mpr (PaperLib.Nat.IsPractical.two_mul (isPractical_iff_coe.mp h))

/-- Closure of `IsPractical` under right multiplication by `2`. -/
theorem IsPractical.mul_two {n : ℕ+} (h : IsPractical n) : IsPractical (n * 2) :=
  isPractical_iff_coe.mpr (PaperLib.Nat.IsPractical.mul_two (isPractical_iff_coe.mp h))

/-- Every power of `2` in `ℕ+` is practical. -/
theorem IsPractical.two_pow (k : ℕ) : IsPractical ((2 : ℕ+) ^ k) := by
  rw [isPractical_iff_coe, PNat.pow_coe, PNat.val_ofNat]
  exact PaperLib.Nat.IsPractical.two_pow k

/-- A positive integer `n : ℕ+` is practical if and only if its divisor set $D(n)$ is practical. -/
theorem isPractical_iff_isPracticalSet_divisorsSet {n : ℕ+} :
    IsPractical n ↔ IsPracticalSet (divisorsSet n) := by
  rw [isPractical_iff_coe, PaperLib.Nat.isPractical_iff_forall_le_sigma, isPracticalSet_iff,
    setSum_divisorsSet, sigmaOne_def]
  simp only [n.pos, true_and, Nat.cast_le]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  rw [divisorsSet_def, isSubsetSum_coe_finset_iff_natSubsetSum, image_coe_divisors]

/-- Stewart's criterion for `n : ℕ+` with `2 ≤ n`. -/
theorem isPractical_iff_stewart {n : ℕ+} (hn : 2 ≤ n) :
    IsPractical n ↔ PaperLib.Nat.IsStewartPractical (n : ℕ) :=
  PaperLib.Nat.isPractical_iff_stewart hn

/-- Ordered prime-power factorization form of Stewart's criterion on `ℕ+`: writing
`n = ∏ i : Fin k, p i ^ α i` with `0 < k`, strictly increasing primes `p`, and `1 ≤ α i`, `n` is
practical if and only if `p 0 = 2` and `p j ≤ sigmaOne (∏ i < j, p i ^ α i) + 1` for all `0 < j`. -/
theorem isPractical_iff_stewart_prod {n : ℕ+} {k : ℕ} {p : Fin k → ℕ+} {α : Fin k → ℕ}
    (hk : 0 < k) (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn : n = ∏ i : Fin k, p i ^ α i) :
    IsPractical n ↔
      p ⟨0, hk⟩ = 2 ∧
        ∀ j : Fin k, 0 < (j : ℕ) →
          (p j : ℕ) ≤ sigmaOne (∏ i ∈ Finset.univ.filter (· < j), p i ^ α i) + 1 := by
  have hmono_nat : StrictMono (fun i : Fin k ↦ (p i : ℕ)) := fun _ _ hlt ↦ hmono hlt
  have hn_nat : (n : ℕ) = ∏ i : Fin k, (p i : ℕ) ^ α i := by
    rw [hn]; rw [← PNat.coe_coeMonoidHom, map_prod]; simp
  rw [isPractical_iff_coe,
    PaperLib.Nat.isPractical_iff_stewart_prod hk hmono_nat (fun i ↦ hp i) hα hn_nat]
  refine and_congr (by simp [← PNat.coe_inj]) (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
  have hprod_coe : ((∏ i ∈ Finset.univ.filter (· < j), p i ^ α i : ℕ+) : ℕ) =
      ∏ i ∈ Finset.univ.filter (· < j), (p i : ℕ) ^ α i := by
    rw [← PNat.coe_coeMonoidHom, map_prod]; simp
  rw [sigmaOne_def, hprod_coe, add_comm 1]

/-- A positive integer `n : ℕ+` is *quasi-practical* if its proper divisor set $S(n)$ is
practical. -/
def IsQuasiPractical (n : ℕ+) : Prop := IsPracticalSet (properDivisorsSet n)
theorem isQuasiPractical_def (n : ℕ+) :
    IsQuasiPractical n = IsPracticalSet (properDivisorsSet n) := rfl
theorem isQuasiPractical_iff {n : ℕ+} :
    IsQuasiPractical n ↔ IsPracticalSet (properDivisorsSet n) := Iff.rfl

/-- `n : ℕ+` is quasi-practical if and only if every `k ≤ aliquotSum n` is a subset sum of
$S(n)$. -/
theorem isQuasiPractical_iff_forall_le_aliquotSum {n : ℕ+} :
    IsQuasiPractical n ↔ ∀ k : ℕ, k ≤ aliquotSum n → IsSubsetSum (properDivisorsSet n) k := by
  simp only [isQuasiPractical_iff, isPracticalSet_iff, setSum_properDivisorsSet, Nat.cast_le]

/-- A positive integer `n : ℕ+` is *$A$-practical* for `A : Set ℕ+` if $D(n) \cap A$ is a
practical set. -/
def IsAPractical (A : Set ℕ+) (n : ℕ+) : Prop := IsPracticalSet (divisorsSet n ∩ A)
theorem isAPractical_def (A : Set ℕ+) (n : ℕ+) :
    IsAPractical A n = IsPracticalSet (divisorsSet n ∩ A) := rfl
theorem isAPractical_iff {A : Set ℕ+} {n : ℕ+} :
    IsAPractical A n ↔ IsPracticalSet (divisorsSet n ∩ A) := Iff.rfl

/-- The set $\Pr(A)$ of all $A$-practical positive integers (and, as `Set ℕ+ → Set ℕ+`, the
mapping $\mathcal{PR}$). -/
def practicalOf (A : Set ℕ+) : Set ℕ+ := {n : ℕ+ | IsAPractical A n}
theorem practicalOf_def (A : Set ℕ+) : practicalOf A = {n : ℕ+ | IsAPractical A n} := rfl
@[simp, grind =] theorem mem_practicalOf {A : Set ℕ+} {n : ℕ+} :
    n ∈ practicalOf A ↔ IsAPractical A n := Iff.rfl

@[simp] theorem isAPractical_one (A : Set ℕ+) : IsAPractical A 1 := by
  rw [isAPractical_iff, divisorsSet_one]
  by_cases h1 : (1 : ℕ+) ∈ A
  · rw [Set.singleton_inter_of_mem h1]; simp
  · rw [Set.singleton_inter_of_notMem h1]; exact isPracticalSet_empty

/-- `1` is $A$-practical for every set `A : Set ℕ+`. -/
theorem one_mem_practicalOf (A : Set ℕ+) : (1 : ℕ+) ∈ practicalOf A := isAPractical_one A
@[simp] theorem practicalOf_empty : practicalOf ∅ = Set.univ := by ext n; simp [isAPractical_iff]
@[simp] theorem practicalOf_singleton_one : practicalOf {1} = Set.univ := by
  ext n; simp [isAPractical_iff]

/-- A positive integer `n` is `Set.univ`-practical if and only if `n` is practical. -/
@[simp] theorem isAPractical_univ_iff {n : ℕ+} : IsAPractical Set.univ n ↔ IsPractical n := by
  rw [isAPractical_iff, Set.inter_univ, isPractical_iff_isPracticalSet_divisorsSet]

/-- For `A = Set.univ`, $\Pr(\mathbb{N}^+)$ is the set of practical numbers. -/
theorem practicalOf_univ : practicalOf Set.univ = {n : ℕ+ | IsPractical n} := by
  ext n; rw [mem_practicalOf, Set.mem_ofPred_eq, isAPractical_univ_iff]

/-- The partial order $A \prec A'$ on `Set ℕ+`, given by `A ⊆ A'` and
`practicalOf A ⊆ practicalOf A'`. -/
def PracticalLe (A A' : Set ℕ+) : Prop := A ⊆ A' ∧ practicalOf A ⊆ practicalOf A'
/-- Scoped infix notation `≺ₚ` for `PracticalLe`. -/
scoped infixl:50 " ≺ₚ " => Papers.arxiv_2405_18225.PracticalLe
theorem practicalLe_def (A A' : Set ℕ+) :
    (A ≺ₚ A') = (A ⊆ A' ∧ practicalOf A ⊆ practicalOf A') := rfl
@[simp, grind =] theorem practicalLe_iff {A A' : Set ℕ+} :
    A ≺ₚ A' ↔ A ⊆ A' ∧ practicalOf A ⊆ practicalOf A' := Iff.rfl
/-- Reflexivity of `≺ₚ`. -/
theorem practicalLe_refl (A : Set ℕ+) : A ≺ₚ A := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
/-- Transitivity of `≺ₚ`. -/
theorem PracticalLe.trans {A B C : Set ℕ+} (hAB : A ≺ₚ B) (hBC : B ≺ₚ C) : A ≺ₚ C :=
  ⟨hAB.1.trans hBC.1, hAB.2.trans hBC.2⟩
/-- Antisymmetry of `≺ₚ`. -/
theorem PracticalLe.antisymm {A B : Set ℕ+} (hAB : A ≺ₚ B) (hBA : B ≺ₚ A) : A = B :=
  Set.Subset.antisymm hAB.1 hBA.1
/-- First projection of `A ≺ₚ A'`: `A ⊆ A'`. -/
theorem PracticalLe.subset {A A' : Set ℕ+} (h : A ≺ₚ A') : A ⊆ A' := h.1
/-- Second projection of `A ≺ₚ A'`: `practicalOf A ⊆ practicalOf A'`. -/
theorem PracticalLe.practicalOf_subset {A A' : Set ℕ+} (h : A ≺ₚ A') :
    practicalOf A ⊆ practicalOf A' := h.2

end PracticalCarriers

/-! ### First Extension Lemma, Characterization Theorem, and Initial Segments -/

section ExtensionAndCharacterization

private lemma sum_fin_filter_le_eq_sum_range {m : ℕ} (f : ℕ → ℕ) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), f (j : ℕ) = ∑ j ∈ Finset.range ((i : ℕ) + 1), f j := by
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2))
  · exact fun _ _ _ _ heq ↦ Fin.ext heq
  · intro n hn
    have hn_le : n ≤ (i : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact ⟨⟨n, lt_of_le_of_lt hn_le i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr hn_le⟩, rfl⟩

/-- First Extension Lemma (insert form): for a practical set `A` and `n : ℕ+`, `insert n A` is
practical if and only if `(n : ℕ) ≤ setSum A + 1` in `ℕ∞`. -/
theorem isPracticalSet_insert_iff {A : Set ℕ+} (hA : IsPracticalSet A) (n : ℕ+) :
    IsPracticalSet (insert n A) ↔ ((n : ℕ) : ℕ∞) ≤ setSum A + 1 := by
  by_cases hnA : n ∈ A
  · rw [Set.insert_eq_of_mem hnA]
    exact ⟨fun _ ↦ (le_setSum_of_mem hnA).trans le_self_add, fun _ ↦ hA⟩
  by_cases hinf : A.Infinite
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hA.mono_of_infinite hinf (Set.subset_insert n A)⟩
    rw [setSum_eq_top_iff.mpr hinf]; exact le_top
  have hfin : A.Finite := Set.not_infinite.mp hinf
  set S : ℕ := ∑ a ∈ hfin.toFinset, (a : ℕ)
  have hSA : setSum A = (S : ℕ∞) := by rw [setSum_finite hfin, Nat.cast_sum]
  have hSins : setSum (insert n A) = (((n : ℕ) + S : ℕ) : ℕ∞) := by
    rw [setSum_insert_of_notMem hnA, hSA, Nat.cast_add]
  rw [hSA, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le]
  constructor
  · intro hins
    by_contra hgt
    push Not at hgt
    rcases hins (S + 1) (by rw [hSins, Nat.cast_le]; omega) with ⟨D, hD, hDsum⟩
    have hnD : n ∉ D := fun hn_mem ↦ by
      have := hDsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn_mem; omega
    have hDA : D ⊆ hfin.toFinset := fun d hd ↦
      hfin.mem_toFinset.mpr ((Set.mem_insert_iff.mp (hD hd)).resolve_left fun heq ↦ hnD (heq ▸ hd))
    have := hDsum ▸ Finset.sum_le_sum_of_subset (f := fun a : ℕ+ ↦ (a : ℕ)) hDA
    omega
  · intro hle k hk
    rw [hSins, Nat.cast_le] at hk
    by_cases hkS : k ≤ S
    · exact (hA k (by rw [hSA, Nat.cast_le]; exact hkS)).mono (Set.subset_insert n A)
    · rcases hA (k - (n : ℕ)) (by rw [hSA, Nat.cast_le]; omega) with ⟨D, hDA, hDsum⟩
      have hnD : n ∉ D := fun hn_mem ↦ hnA (hDA hn_mem)
      exact ⟨insert n D, Finset.coe_insert n D ▸ Set.insert_subset_insert hDA,
        by rw [Finset.sum_insert hnD, hDsum]; omega⟩

/-- First Extension Lemma: for a practical set `A` and `n : ℕ+`, `A ∪ {n}` is practical if and
only if `(n : ℕ) ≤ setSum A + 1` in `ℕ∞`. -/
theorem isPracticalSet_union_singleton_iff {A : Set ℕ+} (hA : IsPracticalSet A) (n : ℕ+) :
    IsPracticalSet (A ∪ {n}) ↔ ((n : ℕ) : ℕ∞) ≤ setSum A + 1 := by
  rw [Set.union_singleton, isPracticalSet_insert_iff hA n]

/-- Every element `x` of a practical set `A` satisfies `x ≤ setSum (A ∩ Set.Iio x) + 1`. -/
theorem IsPracticalSet.le_setSum_inter_Iio_add_one {A : Set ℕ+} (hA : IsPracticalSet A)
    {x : ℕ+} (hx : x ∈ A) : ((x : ℕ) : ℕ∞) ≤ setSum (A ∩ Set.Iio x) + 1 := by
  rcases hA ((x : ℕ) - 1) ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (le_setSum_of_mem hx)) with
    ⟨D, hDA, hDsum⟩
  have hD_sub : (D : Set ℕ+) ⊆ A ∩ Set.Iio x := fun d hd ↦ by
    refine ⟨hDA hd, ?_⟩
    rw [Set.mem_Iio, ← PNat.coe_lt_coe]
    have := hDsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
    have := x.pos; omega
  have hsum_le : (((x : ℕ) - 1 : ℕ) : ℕ∞) ≤ setSum (A ∩ Set.Iio x) := by
    calc (((x : ℕ) - 1 : ℕ) : ℕ∞)
      _ = ∑ d ∈ D, ((d : ℕ) : ℕ∞) := by rw [← hDsum, Nat.cast_sum]
      _ = setSum (D : Set ℕ+) := (setSum_coe_finset D).symm
      _ ≤ setSum (A ∩ Set.Iio x) := setSum_mono hD_sub
  have hx_eq : ((x : ℕ) : ℕ∞) = (((x : ℕ) - 1 : ℕ) : ℕ∞) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel x.pos).symm
  rw [hx_eq]; gcongr

/-- Every practical number `n : ℕ+` satisfies `(n : ℕ) ≤ aliquotSum n + 1`. -/
theorem IsPractical.le_aliquotSum_add_one {n : ℕ+} (h : IsPractical n) :
    (n : ℕ) ≤ aliquotSum n + 1 := by
  have hp : IsPracticalSet (divisorsSet n) := isPractical_iff_isPracticalSet_divisorsSet.mp h
  have hinter : divisorsSet n ∩ Set.Iio n = properDivisorsSet n := by ext d; simp
  have hle := hp.le_setSum_inter_Iio_add_one (self_mem_divisorsSet n)
  rw [hinter, setSum_properDivisorsSet] at hle
  exact_mod_cast hle

/-- Every practical number `n : ℕ+` satisfies `2 * n ≤ sigmaOne n + 1`. -/
theorem IsPractical.two_mul_le_sigmaOne_add_one {n : ℕ+} (h : IsPractical n) :
    2 * (n : ℕ) ≤ sigmaOne n + 1 := by
  have hle := h.le_aliquotSum_add_one
  have hσ := sigmaOne_eq_aliquotSum_add n
  omega

/-- Iterative finite union extension: if `A` is practical, `B` is finite, and every `b ∈ B`
satisfies `(b : ℕ) ≤ setSum A + 1`, then `A ∪ B` is practical. -/
theorem IsPracticalSet.union_of_forall_le_setSum_add_one {A B : Set ℕ+} (hA : IsPracticalSet A)
    (hB : B.Finite) (hle : ∀ b ∈ B, ((b : ℕ) : ℕ∞) ≤ setSum A + 1) :
    IsPracticalSet (A ∪ B) := by
  classical
  have hmain : ∀ F : Finset ℕ+, (∀ b ∈ F, ((b : ℕ) : ℕ∞) ≤ setSum A + 1) →
      IsPracticalSet (A ∪ (F : Set ℕ+)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hA
    | @insert x s hx ih =>
      intro hF
      have hs := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
      have hmono : setSum A + 1 ≤ setSum (A ∪ (s : Set ℕ+)) + 1 := by
        have := setSum_mono (Set.subset_union_left (s := A) (t := (s : Set ℕ+))); gcongr
      have hins := (isPracticalSet_insert_iff hs x).mpr
        ((hF x (Finset.mem_insert_self x s)).trans hmono)
      simpa [Finset.coe_insert, Set.union_insert] using hins
  simpa [Set.Finite.coe_toFinset] using
    hmain hB.toFinset (fun b hb ↦ hle b (hB.mem_toFinset.mp hb))

/-- Characterization of finite nonempty practical sets: for a strictly increasing sequence
`a : Fin m → ℕ+` (`m > 0`), `Set.range a` is practical if and only if `a 0 = 1` and
`a (i + 1) ≤ (∑ j ≤ i, a j) + 1` for every `i` with `i + 1 < m`. -/
theorem isPracticalSet_range_fin_iff {m : ℕ} [NeZero m] {a : Fin m → ℕ+} (ha : StrictMono a) :
    IsPracticalSet (Set.range a) ↔
      a ⟨0, NeZero.pos m⟩ = 1 ∧
        ∀ i : Fin m, ∀ h : (i : ℕ) + 1 < m,
          (a ⟨(i : ℕ) + 1, h⟩ : ℕ) ≤ (∑ j ∈ Finset.univ.filter (· ≤ i), (a j : ℕ)) + 1 := by
  have hm : 0 < m := NeZero.pos m
  have hprefix_sum : ∀ i : Fin m,
      setSum (a '' {j : Fin m | j ≤ i}) =
        ((∑ j ∈ Finset.univ.filter (· ≤ i), (a j : ℕ) : ℕ) : ℕ∞) := fun i ↦ by
    classical
    have hset : a '' {j : Fin m | j ≤ i} = ((Finset.univ.filter (· ≤ i)).image a : Set ℕ+) := by
      ext x; simp
    rw [hset, setSum_coe_finset, Finset.sum_image (fun _ _ _ _ h ↦ ha.injective h), Nat.cast_sum]
  constructor
  · intro hp
    rcases hp.one_mem_of_nonempty ⟨a ⟨0, hm⟩, ⟨0, hm⟩, rfl⟩ with ⟨i0, hi0⟩
    have ha0 : a ⟨0, hm⟩ = 1 := le_antisymm (hi0 ▸ ha.monotone (Fin.zero_le i0)) one_le
    refine ⟨ha0, fun i hi ↦ ?_⟩
    have hinter : Set.range a ∩ Set.Iio (a ⟨(i : ℕ) + 1, hi⟩) = a '' {j : Fin m | j ≤ i} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩
        exact ⟨j, Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (ha.lt_iff_lt.mp hlt)), rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨⟨j, rfl⟩, ha (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hji))⟩
    have hle := hp.le_setSum_inter_Iio_add_one ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩
    rw [hinter, hprefix_sum i] at hle
    exact_mod_cast hle
  · rintro ⟨ha0, hstep⟩
    have hpref : ∀ k : ℕ, (hk : k < m) → IsPracticalSet (a '' {j : Fin m | j ≤ ⟨k, hk⟩}) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hset0 : a '' {j : Fin m | j ≤ ⟨0, hk⟩} = {1} := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact le_antisymm hj (Fin.zero_le j) ▸ ha0
          · rintro rfl
            exact ⟨⟨0, hk⟩, le_rfl, ha0⟩
        rw [hset0]; simp
      | succ k ih =>
        intro hk
        have hk' : k < m := Nat.lt_of_succ_lt hk
        have hset_succ : a '' {j : Fin m | j ≤ ⟨k + 1, hk⟩} =
            insert (a ⟨k + 1, hk⟩) (a '' {j : Fin m | j ≤ ⟨k, hk'⟩}) := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact (eq_or_lt_of_le hj).imp (fun heq ↦ congrArg a heq)
              fun hlt ↦ ⟨j, Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt), rfl⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨⟨k + 1, hk⟩, le_rfl, rfl⟩
            · exact ⟨j, le_trans hj (Fin.le_iff_val_le_val.mpr (Nat.le_succ k)), rfl⟩
        rw [hset_succ, isPracticalSet_insert_iff (ih hk'), hprefix_sum ⟨k, hk'⟩]
        exact_mod_cast hstep ⟨k, hk'⟩ hk
    have hlast_lt : m - 1 < m := Nat.sub_lt hm zero_lt_one
    have huniv : a '' {j : Fin m | j ≤ ⟨m - 1, hlast_lt⟩} = Set.range a := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨j, _, hx⟩ ↦ ⟨j, hx⟩,
        fun ⟨j, hx⟩ ↦ ⟨j, Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.2), hx⟩⟩
    rw [← huniv]
    exact hpref (m - 1) hlast_lt

/-- Order-embedding characterization of arbitrary finite nonempty practical sets via
`Finset.orderEmbOfFin`. -/
theorem isPracticalSet_finite_nonempty_iff_orderEmbOfFin {A : Set ℕ+} (hA : A.Finite)
    (hne : A.Nonempty) :
    IsPracticalSet A ↔
      hA.toFinset.orderEmbOfFin rfl
          ⟨0, Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne)⟩ = 1 ∧
        ∀ (i : Fin hA.toFinset.card) (h : (i : ℕ) + 1 < hA.toFinset.card),
          (hA.toFinset.orderEmbOfFin rfl ⟨(i : ℕ) + 1, h⟩ : ℕ) ≤
            (∑ j ∈ Finset.univ.filter (· ≤ i), (hA.toFinset.orderEmbOfFin rfl j : ℕ)) + 1 := by
  have hm : 0 < hA.toFinset.card := Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne)
  have : NeZero hA.toFinset.card := ⟨hm.ne'⟩
  have hrange : Set.range (hA.toFinset.orderEmbOfFin rfl) = A := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  have hiff := isPracticalSet_range_fin_iff (hA.toFinset.orderEmbOfFin rfl).strictMono
  rwa [hrange] at hiff

/-- Characterization of countably infinite practical sets: for a strictly increasing sequence
`a : ℕ → ℕ+`, `Set.range a` is practical if and only if `a 0 = 1` and
`a (i + 1) ≤ (∑ j ∈ Finset.range (i + 1), a j) + 1` for every `i : ℕ`. -/
theorem isPracticalSet_range_nat_iff {a : ℕ → ℕ+} (ha : StrictMono a) :
    IsPracticalSet (Set.range a) ↔
      a 0 = 1 ∧ ∀ i : ℕ, (a (i + 1) : ℕ) ≤ (∑ j ∈ Finset.range (i + 1), (a j : ℕ)) + 1 := by
  constructor
  · intro hp
    rcases hp.one_mem_of_nonempty ⟨a 0, 0, rfl⟩ with ⟨i0, hi0⟩
    have ha0 : a 0 = 1 := le_antisymm (hi0 ▸ ha.monotone (Nat.zero_le i0)) one_le
    refine ⟨ha0, fun i ↦ ?_⟩
    have hinter : Set.range a ∩ Set.Iio (a (i + 1)) =
        ((Finset.range (i + 1)).image a : Set ℕ+) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Finset.coe_image, Finset.coe_range,
        Set.mem_image]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, ha.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, ha hj⟩
    have hle := hp.le_setSum_inter_Iio_add_one ⟨i + 1, rfl⟩
    rw [hinter, setSum_coe_finset, Finset.sum_image (fun _ _ _ _ h ↦ ha.injective h),
      ← Nat.cast_sum] at hle
    exact_mod_cast hle
  · rintro ⟨ha0, hstep⟩
    rw [isPracticalSet_infinite_iff (Set.infinite_range_of_injective ha.injective)]
    intro k
    let g : Fin (k + 1) → ℕ+ := fun j ↦ a j
    have hg_mono : StrictMono g := fun _ _ hlt ↦ ha hlt
    have hg_prac : IsPracticalSet (Set.range g) := by
      rw [isPracticalSet_range_fin_iff hg_mono]
      refine ⟨ha0, fun i _ ↦ ?_⟩
      rw [sum_fin_filter_le_eq_sum_range (fun n ↦ (a n : ℕ)) i]
      exact hstep i
    have hk_le : (k : ℕ∞) ≤ setSum (Set.range g) := by
      have hg_fin : Set.range g = ((Finset.univ.image g : Finset ℕ+) : Set ℕ+) := by simp
      rw [hg_fin, setSum_coe_finset, Finset.sum_image (fun _ _ _ _ h ↦ hg_mono.injective h),
        ← Nat.cast_sum, Nat.cast_le]
      calc k ≤ k + 1 := Nat.le_succ k
        _ = ∑ _j : Fin (k + 1), 1 := by simp
        _ ≤ ∑ j : Fin (k + 1), (g j : ℕ) := Finset.sum_le_sum fun j _ ↦ (g j).pos
    exact (hg_prac k hk_le).mono (Set.range_comp_subset_range Fin.val a)

/-- Predecessor subset-sum characterization of finite practical sets: a finite set `A : Set ℕ+` is
practical if and only if `(a : ℕ) - 1` is a subset sum of `A` for every `a ∈ A`. -/
theorem isPracticalSet_iff_forall_pred_isSubsetSum {A : Set ℕ+} (hA : A.Finite) :
    IsPracticalSet A ↔ ∀ a ∈ A, IsSubsetSum A ((a : ℕ) - 1) := by
  constructor
  · exact fun hp a ha ↦
      hp ((a : ℕ) - 1) ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (le_setSum_of_mem ha))
  · intro hpred
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact isPracticalSet_empty
    · rw [isPracticalSet_finite_nonempty_iff_orderEmbOfFin hA hne]
      set e := hA.toFinset.orderEmbOfFin rfl
      have hm : 0 < hA.toFinset.card := Finset.card_pos.mpr (hA.toFinset_nonempty.mpr hne)
      have hrange : Set.range e = A := by
        rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
      rcases hpred (e ⟨0, hm⟩) (hrange.subset ⟨⟨0, hm⟩, rfl⟩) with ⟨D₀, hD₀A, hD₀sum⟩
      have hD₀_empty : D₀ = ∅ := by
        by_contra hD₀_ne
        rcases Finset.nonempty_iff_ne_empty.mpr hD₀_ne with ⟨d, hd⟩
        rcases hrange.symm.subset (hD₀A hd) with ⟨j, rfl⟩
        have he0_le : (e ⟨0, hm⟩ : ℕ) ≤ (e j : ℕ) :=
          e.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
        have hej_le : (e j : ℕ) ≤ (e ⟨0, hm⟩ : ℕ) - 1 :=
          hD₀sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
        have := (e ⟨0, hm⟩).pos; omega
      have he0 : e ⟨0, hm⟩ = 1 := by
        rw [hD₀_empty, Finset.sum_empty] at hD₀sum
        have := (e ⟨0, hm⟩).pos
        exact PNat.eq (by rw [PNat.one_coe]; omega)
      refine ⟨he0, fun i hi ↦ ?_⟩
      set a' := e ⟨(i : ℕ) + 1, hi⟩
      rcases hpred a' (hrange.subset ⟨⟨(i : ℕ) + 1, hi⟩, rfl⟩) with ⟨D, hDA, hDsum⟩
      have hD_sub : D ⊆ (Finset.univ.filter (· ≤ i)).image e := fun d hd ↦ by
        rcases hrange.symm.subset (hDA hd) with ⟨j, rfl⟩
        have hj_lt : (e j : ℕ) < (a' : ℕ) := by
          have := hDsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
          have := a'.pos; omega
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (e.strictMono.lt_iff_lt.mp hj_lt))⟩, rfl⟩
      have hsum_le : (a' : ℕ) - 1 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), (e j : ℕ) := by
        calc (a' : ℕ) - 1 = ∑ d ∈ D, (d : ℕ) := hDsum.symm
          _ ≤ ∑ d ∈ (Finset.univ.filter (· ≤ i)).image e, (d : ℕ) :=
            Finset.sum_le_sum_of_subset hD_sub
          _ = ∑ j ∈ Finset.univ.filter (· ≤ i), (e j : ℕ) :=
            Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)
      have := a'.pos; omega

/-- Every open initial segment `A ∩ Set.Iio N` of a practical set `A` is practical. -/
theorem IsPracticalSet.inter_Iio {A : Set ℕ+} (hp : IsPracticalSet A) (N : ℕ+) :
    IsPracticalSet (A ∩ Set.Iio N) := by
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  rw [isPracticalSet_iff_forall_pred_isSubsetSum hfin]
  rintro a ⟨haA, haN⟩
  rcases hp ((a : ℕ) - 1) ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (le_setSum_of_mem haA)) with
    ⟨D, hDA, hDsum⟩
  refine ⟨D, fun d hd ↦ ⟨hDA hd, ?_⟩, hDsum⟩
  have hd_le : (d : ℕ) ≤ (a : ℕ) - 1 :=
    hDsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd
  have hlt : d < a := by rw [← PNat.coe_lt_coe]; have := a.pos; omega
  exact lt_trans hlt haN

/-- Every closed initial segment `A ∩ Set.Iic N` of a practical set `A` is practical. -/
theorem IsPracticalSet.inter_Iic {A : Set ℕ+} (hp : IsPracticalSet A) (N : ℕ+) :
    IsPracticalSet (A ∩ Set.Iic N) := by
  have heq : A ∩ Set.Iic N = A ∩ Set.Iio (N + 1) := by ext x; simp [PNat.lt_add_one_iff]
  rw [heq]
  exact hp.inter_Iio (N + 1)

/-- Removing the maximum element from a finite nonempty practical set yields a practical set. -/
theorem IsPracticalSet.sdiff_max {A : Set ℕ+} (hA : A.Finite) (hne : A.Nonempty)
    (hp : IsPracticalSet A) :
    IsPracticalSet (A \ {hA.toFinset.max' (hA.toFinset_nonempty.mpr hne)}) := by
  set M := hA.toFinset.max' (hA.toFinset_nonempty.mpr hne)
  have heq : A \ {M} = A ∩ Set.Iio M := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hxA, hxM⟩ ↦ ⟨hxA, lt_of_le_of_ne
        (Finset.le_max' hA.toFinset x (hA.mem_toFinset.mpr hxA)) hxM⟩,
      fun ⟨hxA, hlt⟩ ↦ ⟨hxA, hlt.ne⟩⟩
  rw [heq]
  exact hp.inter_Iio M

end ExtensionAndCharacterization

/-! ### Examples of Practical Sets: Intervals, Fibonacci Numbers, and Practical Numbers -/

section Examples

/-- Every closed interval `{1, 2, ..., m}` in `ℕ+` is a practical set. -/
theorem isPracticalSet_Icc_one (m : ℕ+) : IsPracticalSet (Set.Icc 1 m) := by
  induction m using PNat.recOn with
  | one => rw [Set.Icc_self (1 : ℕ+)]; simp
  | succ m ih =>
    have hunion : Set.Icc 1 (m + 1) = Set.Icc 1 m ∪ {m + 1} := by
      ext x
      simp only [Set.mem_Icc, one_le, true_and, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun h ↦ (lt_or_eq_of_le h).imp PNat.lt_add_one_iff.mp id, ?_⟩
      rintro (hm | rfl)
      · exact hm.trans (PNat.lt_add_right m 1).le
      · exact le_rfl
    rw [hunion, isPracticalSet_union_singleton_iff ih]
    have hm_le : ((m : ℕ) : ℕ∞) ≤ setSum (Set.Icc 1 m) := le_setSum_of_mem ⟨one_le, le_rfl⟩
    have hcoe : (((m + 1 : ℕ+) : ℕ) : ℕ∞) = ((m : ℕ) : ℕ∞) + 1 := by
      rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
    rw [hcoe]; gcongr

/-- The full set `Set.univ : Set ℕ+` of positive integers is practical. -/
@[simp] theorem isPracticalSet_univ : IsPracticalSet (Set.univ : Set ℕ+) := by
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isSubsetSum_zero Set.univ
  · let x : ℕ+ := ⟨k, hk⟩; exact ⟨{x}, Set.subset_univ _, Finset.sum_singleton PNat.val x⟩

/-- The `n`-th Fibonacci number ($n \ge 1$) packaged as a positive integer `ℕ+`. -/
def fibPNat (n : ℕ) (hn : 1 ≤ n) : ℕ+ := ⟨Nat.fib n, Nat.fib_pos.mpr hn⟩
theorem fibPNat_def (n : ℕ) (hn : 1 ≤ n) : fibPNat n hn = ⟨Nat.fib n, Nat.fib_pos.mpr hn⟩ := rfl
@[simp] theorem coe_fibPNat (n : ℕ) (hn : 1 ≤ n) : (fibPNat n hn : ℕ) = Nat.fib n := rfl

private lemma fib_shift_strictMono : StrictMono (fun i : ℕ ↦ fibPNat (i + 2) (by omega)) :=
  fun _ _ hlt ↦ Nat.fib_add_two_strictMono hlt

private lemma fib_shift_step (i : ℕ) :
    (fibPNat (i + 1 + 2) (by omega) : ℕ) ≤
      (∑ j ∈ Finset.range (i + 1), (fibPNat (j + 2) (by omega) : ℕ)) + 1 := by
  simp only [coe_fibPNat]; rw [show i + 1 + 2 = i + 3 by omega]
  have hsum : ∑ k ∈ Finset.range (i + 3), Nat.fib k =
      1 + ∑ j ∈ Finset.range (i + 1), Nat.fib (j + 2) := by
    have h1 := Finset.sum_range_add Nat.fib 2 (i + 1)
    rw [show 2 + (i + 1) = i + 3 by omega] at h1
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.fib_zero, Nat.fib_one, zero_add]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 2 j])
  have := Nat.fib_succ_eq_succ_sum (i + 3)
  have : Nat.fib (i + 3 + 1) = Nat.fib (i + 2) + Nat.fib (i + 3) := Nat.fib_add_two
  have : 1 ≤ Nat.fib (i + 2) := Nat.fib_pos.mpr (by omega)
  omega

/-- For every `m ≥ 2`, the finite Fibonacci set `{F_2, F_3, ..., F_m}` is practical. -/
theorem isPracticalSet_fib_Icc {m : ℕ} (hm : 2 ≤ m) :
    IsPracticalSet {x : ℕ+ | ∃ k ∈ Set.Icc 2 m, (x : ℕ) = Nat.fib k} := by
  have hpos : 0 < m - 1 := by omega
  have : NeZero (m - 1) := ⟨hpos.ne'⟩
  let g : Fin (m - 1) → ℕ+ := fun j ↦ fibPNat ((j : ℕ) + 2) (by omega)
  have hg_mono : StrictMono g := fun _ _ hlt ↦ fib_shift_strictMono hlt
  have hrange : Set.range g = {x : ℕ+ | ∃ k ∈ Set.Icc 2 m, (x : ℕ) = Nat.fib k} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, Set.mem_Icc, g, ← PNat.coe_inj, coe_fibPNat]
    exact ⟨fun ⟨j, hxj⟩ ↦ ⟨(j : ℕ) + 2, ⟨by omega, by omega⟩, hxj.symm⟩,
      fun ⟨k, ⟨hk2, hkm⟩, hxk⟩ ↦ ⟨⟨k - 2, by omega⟩, by rw [Nat.sub_add_cancel hk2, hxk]⟩⟩
  rw [← hrange, isPracticalSet_range_fin_iff hg_mono]
  refine ⟨PNat.eq (by simp [g]), fun i _ ↦ ?_⟩
  rw [sum_fin_filter_le_eq_sum_range (fun n ↦ (fibPNat (n + 2) (by omega) : ℕ)) i]
  exact fib_shift_step i

/-- Finset-image formulation of practicality of `{F_2, F_3, ..., F_m}` for `m ≥ 2`. -/
theorem isPracticalSet_fib_Icc_image {m : ℕ} (hm : 2 ≤ m) :
    IsPracticalSet (((Finset.Icc 2 m).attach.image
      fun k ↦ fibPNat k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)) : Set ℕ+) := by
  have heq : (((Finset.Icc 2 m).attach.image
      fun k ↦ fibPNat k.1 (by have := (Finset.mem_Icc.mp k.2).1; omega)) : Set ℕ+) =
      {x : ℕ+ | ∃ k ∈ Set.Icc 2 m, (x : ℕ) = Nat.fib k} := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_Icc, ← PNat.coe_inj, coe_fibPNat]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩, fun ⟨k, hk, hxk⟩ ↦ ⟨k, hk, hxk.symm⟩⟩
  rw [heq]; exact isPracticalSet_fib_Icc hm

/-- The set of all Fibonacci numbers `{F_n : n ≥ 2}` in `ℕ+` is practical. -/
theorem isPracticalSet_fib_all :
    IsPracticalSet {x : ℕ+ | ∃ n ≥ 2, (x : ℕ) = Nat.fib n} := by
  have hrange : Set.range (fun i : ℕ ↦ fibPNat (i + 2) (by omega)) =
      {x : ℕ+ | ∃ n ≥ 2, (x : ℕ) = Nat.fib n} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, ← PNat.coe_inj, coe_fibPNat]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 2, by omega, hi.symm⟩,
      fun ⟨n, hn2, hxn⟩ ↦ ⟨n - 2, by rw [Nat.sub_add_cancel hn2, hxn]⟩⟩
  rw [← hrange, isPracticalSet_range_nat_iff fib_shift_strictMono]
  exact ⟨PNat.eq (by simp), fib_shift_step⟩

/-- The set of all positive Fibonacci numbers `{x : ℕ+ | ∃ n, (x : ℕ) = Nat.fib n}` is
practical. -/
theorem isPracticalSet_fib_all_nat :
    IsPracticalSet {x : ℕ+ | ∃ n : ℕ, (x : ℕ) = Nat.fib n} := by
  have heq : {x : ℕ+ | ∃ n : ℕ, (x : ℕ) = Nat.fib n} =
      {x : ℕ+ | ∃ n ≥ 2, (x : ℕ) = Nat.fib n} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
    rintro ⟨(_ | _ | n), hn⟩
    · exact absurd hn x.ne_zero
    · exact ⟨2, le_rfl, hn⟩
    · exact ⟨n + 2, by omega, hn⟩
  rw [heq]; exact isPracticalSet_fib_all

/-- There are infinitely many practical natural numbers. -/
theorem infinite_setOf_isPractical : {n : ℕ | PaperLib.Nat.IsPractical n}.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by omega : 2 ≤ 2))
    fun k ↦ PaperLib.Nat.IsPractical.two_pow k

/-- The `k`-th practical number (0-indexed, starting at `nthPractical 0 = 1`) as an element of
`ℕ+`. -/
noncomputable def nthPractical (k : ℕ) : ℕ+ :=
  ⟨Nat.nth PaperLib.Nat.IsPractical k,
    (Nat.nth_mem_of_infinite infinite_setOf_isPractical k).pos⟩
theorem nthPractical_def (k : ℕ) :
    nthPractical k =
      ⟨Nat.nth PaperLib.Nat.IsPractical k,
        (Nat.nth_mem_of_infinite infinite_setOf_isPractical k).pos⟩ := rfl
@[simp] theorem coe_nthPractical (k : ℕ) :
    (nthPractical k : ℕ) = Nat.nth PaperLib.Nat.IsPractical k := rfl

/-- Every `nthPractical k` is a practical number. -/
theorem isPractical_nthPractical (k : ℕ) : IsPractical (nthPractical k) :=
  Nat.nth_mem_of_infinite infinite_setOf_isPractical k

/-- `nthPractical` is strictly increasing. -/
theorem strictMono_nthPractical : StrictMono nthPractical :=
  fun _ _ hlt ↦ Nat.nth_strictMono infinite_setOf_isPractical hlt

@[simp]
theorem nthPractical_zero : nthPractical 0 = 1 := by
  apply PNat.eq
  rw [coe_nthPractical, PNat.one_coe]
  have hleast := Nat.isLeast_nth_of_infinite infinite_setOf_isPractical 0
  have hle1 : Nat.nth PaperLib.Nat.IsPractical 0 ≤ 1 :=
    hleast.2 ⟨PaperLib.Nat.isPractical_one, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  have hpos : 0 < Nat.nth PaperLib.Nat.IsPractical 0 :=
    (Nat.nth_mem_of_infinite infinite_setOf_isPractical 0).pos
  omega

private lemma nthPractical_succ_le_two_mul (k : ℕ) :
    (nthPractical (k + 1) : ℕ) ≤ 2 * (nthPractical k : ℕ) := by
  simp only [coe_nthPractical]
  refine (Nat.isLeast_nth_of_infinite infinite_setOf_isPractical (k + 1)).2
    ⟨(Nat.nth_mem_of_infinite infinite_setOf_isPractical k).two_mul, fun j hj ↦ ?_⟩
  have hj_le : Nat.nth PaperLib.Nat.IsPractical j ≤ Nat.nth PaperLib.Nat.IsPractical k :=
    (Nat.nth_le_nth infinite_setOf_isPractical).mpr (Nat.lt_succ_iff.mp hj)
  have hpos : 0 < Nat.nth PaperLib.Nat.IsPractical k :=
    (Nat.nth_mem_of_infinite infinite_setOf_isPractical k).pos
  exact lt_of_le_of_lt hj_le (by omega)

private lemma nthPractical_le_sum_range_add_one (k : ℕ) :
    (nthPractical k : ℕ) ≤ (∑ i ∈ Finset.range k, (nthPractical i : ℕ)) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := nthPractical_succ_le_two_mul k
    rw [Finset.sum_range_succ]; omega

/-- For every `n : ℕ`, the set of the first `n` practical numbers `{nthPractical k | k < n}` is
practical. -/
theorem isPracticalSet_first_practical (n : ℕ) :
    IsPracticalSet {x : ℕ+ | ∃ k < n, nthPractical k = x} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {x : ℕ+ | ∃ k < 0, nthPractical k = x} = ∅ := by ext x; simp
    rw [hempty]; exact isPracticalSet_empty
  · have : NeZero n := ⟨hn.ne'⟩
    let g : Fin n → ℕ+ := fun j ↦ nthPractical j
    have hg_mono : StrictMono g := fun _ _ hlt ↦ strictMono_nthPractical hlt
    have hrange : Set.range g = {x : ℕ+ | ∃ k < n, nthPractical k = x} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq, g]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, hkx⟩⟩
    rw [← hrange, isPracticalSet_range_fin_iff hg_mono]
    refine ⟨nthPractical_zero, fun i _ ↦ ?_⟩
    rw [sum_fin_filter_le_eq_sum_range (fun k ↦ (nthPractical k : ℕ)) i]
    exact nthPractical_le_sum_range_add_one ((i : ℕ) + 1)

/-- The set of all practical numbers `{m : ℕ+ | IsPractical m}` is a practical set. -/
theorem isPracticalSet_all_practical : IsPracticalSet {m : ℕ+ | IsPractical m} := by
  have hrange : Set.range nthPractical = {m : ℕ+ | IsPractical m} := by
    ext m
    simp only [Set.mem_range, Set.mem_ofPred_eq, isPractical_iff_coe]
    constructor
    · rintro ⟨k, rfl⟩
      exact Nat.nth_mem_of_infinite infinite_setOf_isPractical k
    · intro hm
      have hmem : (m : ℕ) ∈ Set.range (Nat.nth PaperLib.Nat.IsPractical) := by
        rw [Nat.range_nth_of_infinite infinite_setOf_isPractical]; exact hm
      rcases hmem with ⟨k, hk⟩
      exact ⟨k, PNat.eq hk⟩
  rw [← hrange, isPracticalSet_range_nat_iff strictMono_nthPractical]
  exact ⟨nthPractical_zero, fun i ↦ nthPractical_le_sum_range_add_one (i + 1)⟩

end Examples

/-! ### Quasi-Practical Numbers, Maximum Criterion, and Product Extension -/

section QuasiPracticalAndProducts

/-- A positive integer `n : ℕ+` is quasi-practical if and only if `n` is practical or prime. -/
theorem isQuasiPractical_iff_isPractical_or_prime {n : ℕ+} :
    IsQuasiPractical n ↔ IsPractical n ∨ n.Prime := by
  constructor
  · intro hq
    rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ n) with h1eq | hn1
    · exact Or.inl (h1eq ▸ isPractical_one)
    by_cases hp : n.Prime
    · exact Or.inr hp
    left
    have hn1_nat : 1 < (n : ℕ) := hn1
    set p : ℕ := (n : ℕ).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hn1_nat.ne'
    have hp_lt : p < (n : ℕ) :=
      (lt_or_eq_of_le (Nat.minFac_le n.pos)).resolve_right fun heq ↦
        hp (show (n : ℕ).Prime from heq ▸ hp_prime)
    let p' : ℕ+ := ⟨p, hp_prime.pos⟩
    have hnt : (properDivisorsSet n).Nontrivial :=
      ⟨1, mem_properDivisorsSet.mpr ⟨one_dvd n, hn1⟩,
        p', mem_properDivisorsSet.mpr ⟨PNat.dvd_iff.mpr (Nat.minFac_dvd _), hp_lt⟩,
        fun h ↦ hp_prime.ne_one (congrArg PNat.val h).symm⟩
    rcases mem_properDivisorsSet.mp ((isQuasiPractical_iff.mp hq).two_mem_of_nontrivial hnt) with
      ⟨h2_dvd_pnat, h2_lt_pnat⟩
    have h2_dvd : 2 ∣ (n : ℕ) := PNat.dvd_iff.mp h2_dvd_pnat
    have h2_lt : 2 < (n : ℕ) := h2_lt_pnat
    let m : ℕ+ := ⟨(n : ℕ) / 2, by omega⟩
    have hm_mem : m ∈ properDivisorsSet n := by
      rw [mem_properDivisorsSet, PNat.dvd_iff, ← PNat.coe_lt_coe]
      exact ⟨Nat.div_dvd_of_dvd h2_dvd, by dsimp [m]; omega⟩
    have hm_fin : m ∈ properDivisors n := by simpa [properDivisorsSet_def] using hm_mem
    have hpred_le : (n : ℕ) / 2 - 1 ≤ aliquotSum n := by
      have hm_le : (m : ℕ) ≤ aliquotSum n :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm_fin
      dsimp [m] at hm_le; omega
    rcases (isQuasiPractical_iff_forall_le_aliquotSum.mp hq) ((n : ℕ) / 2 - 1) hpred_le with
      ⟨D, hDS, hDsum⟩
    have hm_notMem : m ∉ D := fun hmD ↦ by
      have hle : (m : ℕ) ≤ (n : ℕ) / 2 - 1 :=
        hDsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmD
      dsimp [m] at hle; omega
    have hsum_le : (m : ℕ) + ((n : ℕ) / 2 - 1) ≤ aliquotSum n := by
      calc (m : ℕ) + ((n : ℕ) / 2 - 1)
        _ = ∑ d ∈ insert m D, (d : ℕ) := by rw [Finset.sum_insert hm_notMem, hDsum]
        _ ≤ ∑ d ∈ properDivisors n, (d : ℕ) := Finset.sum_le_sum_of_subset
          (Finset.insert_subset_iff.mpr ⟨hm_fin, Finset.coe_subset.mp hDS⟩)
        _ = aliquotSum n := rfl
    rw [isPractical_iff_isPracticalSet_divisorsSet,
      divisorsSet_eq_properDivisorsSet_union_singleton,
      isPracticalSet_union_singleton_iff (isQuasiPractical_iff.mp hq), setSum_properDivisorsSet]
    exact_mod_cast (show (n : ℕ) ≤ aliquotSum n + 1 by dsimp [m] at hsum_le; omega)
  · rintro (hprac | hp)
    · rw [isQuasiPractical_iff]
      have hinter : divisorsSet n ∩ Set.Iio n = properDivisorsSet n := by ext d; simp
      rw [← hinter]
      exact (isPractical_iff_isPracticalSet_divisorsSet.mp hprac).inter_Iio n
    · rw [isQuasiPractical_iff, properDivisorsSet_prime hp]; simp

/-- Maximum-element characterization of finite nonempty practical sets: `A` is practical if and
only if every `k < max A` is a subset sum of `A`. -/
theorem isPracticalSet_iff_forall_lt_max {A : Set ℕ+} (hA : A.Finite) (hne : A.Nonempty) :
    IsPracticalSet A ↔
      ∀ k : ℕ, k < (hA.toFinset.max' (hA.toFinset_nonempty.mpr hne) : ℕ) → IsSubsetSum A k := by
  set M := hA.toFinset.max' (hA.toFinset_nonempty.mpr hne)
  have hM_mem : M ∈ A := hA.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨fun hp k hk ↦ hp k ((Nat.cast_le.mpr hk.le).trans (le_setSum_of_mem hM_mem)),
    fun hlt ↦ (isPracticalSet_iff_forall_pred_isSubsetSum hA).mpr fun a ha ↦ ?_⟩
  have ha_le : (a : ℕ) ≤ (M : ℕ) := Finset.le_max' hA.toFinset a (hA.mem_toFinset.mpr ha)
  have := a.pos
  exact hlt ((a : ℕ) - 1) (by omega)

/-- Every natural number strictly less than `n` is a divisor subset sum of `n` if and only if
every natural number strictly less than `sigmaOne n` is a divisor subset sum of `n`. -/
theorem forall_lt_isSubsetSum_divisors_iff_forall_lt_sigmaOne (n : ℕ+) :
    (∀ k : ℕ, k < (n : ℕ) → IsSubsetSum (divisorsSet n) k) ↔
      (∀ k : ℕ, k < sigmaOne n → IsSubsetSum (divisorsSet n) k) := by
  have hfin : (divisorsSet n).Finite := finite_divisorsSet n
  have hne : (divisorsSet n).Nonempty := ⟨n, self_mem_divisorsSet n⟩
  have hmax : hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) = n :=
    le_antisymm
      (Finset.max'_le _ _ _ fun _ hd ↦
        PNat.le_of_dvd (mem_divisorsSet.mp (hfin.mem_toFinset.mp hd)))
      (Finset.le_max' _ n (hfin.mem_toFinset.mpr (self_mem_divisorsSet n)))
  refine ⟨fun hlt k hk ↦ ?_, fun hlt k hk ↦ hlt k (by rw [sigmaOne_eq_aliquotSum_add]; omega)⟩
  have hp : IsPracticalSet (divisorsSet n) := by
    rw [isPracticalSet_iff_forall_lt_max hfin hne, hmax]; exact hlt
  exact hp k (by rw [setSum_divisorsSet, Nat.cast_le]; exact hk.le)

private lemma second_extension_forward {ι : Type*} [LinearOrder ι] {A : Set ℕ+}
    (h1A : (1 : ℕ+) ∈ A) {b : ι → ℕ+} (hb : StrictMono b)
    (hp : IsPracticalSet (A * insert 1 (Set.range b))) (r : ι) :
    ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : ι | i < r})) + 1 := by
  set B_r : Set ℕ+ := insert 1 (b '' {i : ι | i < r})
  by_contra hgt
  push Not at hgt
  have hne_top : setSum (A * B_r) ≠ ⊤ := fun htop ↦ by rw [htop] at hgt; exact not_top_lt hgt
  lift setSum (A * B_r) to ℕ using hne_top with S hS
  have hgt_nat : S + 1 < (b r : ℕ) := by exact_mod_cast hgt
  have hbr_mem : b r ∈ A * insert 1 (Set.range b) :=
    ⟨1, h1A, b r, Set.mem_insert_of_mem _ ⟨r, rfl⟩, one_mul (b r)⟩
  rcases hp (S + 1) ((Nat.cast_le.mpr hgt_nat.le).trans (le_setSum_of_mem hbr_mem)) with
    ⟨D, hD, hDsum⟩
  have hD_sub : (D : Set ℕ+) ⊆ A * B_r := fun d hd ↦ by
    rcases hD hd with ⟨a, haA, x, hxB, rfl⟩
    have hax_le : ((a * x : ℕ+) : ℕ) ≤ S + 1 :=
      hDsum ▸ Finset.single_le_sum (f := fun z : ℕ+ ↦ (z : ℕ)) (fun _ _ ↦ Nat.zero_le _) hd
    have hx_le : (x : ℕ) ≤ S + 1 :=
      (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ a.pos : (x : ℕ) ≤ _).trans hax_le
    rcases Set.mem_insert_iff.mp hxB with rfl | ⟨i, rfl⟩
    · exact ⟨a, haA, 1, Set.mem_insert 1 _, rfl⟩
    · have hi_lt : i < r :=
        hb.lt_iff_lt.mp ((PNat.coe_lt_coe _ _).mp (lt_of_le_of_lt hx_le hgt_nat))
      exact ⟨a, haA, b i, Set.mem_insert_of_mem 1 ⟨i, hi_lt, rfl⟩, rfl⟩
  have hcontra : ((S + 1 : ℕ) : ℕ∞) ≤ (S : ℕ∞) := by
    calc ((S + 1 : ℕ) : ℕ∞) = ∑ d ∈ D, ((d : ℕ) : ℕ∞) := by rw [← hDsum, Nat.cast_sum]
      _ = setSum (D : Set ℕ+) := (setSum_coe_finset D).symm
      _ ≤ setSum (A * B_r) := setSum_mono hD_sub
      _ = (S : ℕ∞) := hS.symm
  exact Nat.not_succ_le_self S (Nat.cast_le.mp hcontra)

/-- Second Extension Lemma for finite multiplier sets: for a nonempty practical set `A : Set ℕ+`
and strictly increasing `b : Fin m → ℕ+` with `1 < b i`, `A * insert 1 (Set.range b)` is practical
if and only if `(b r : ℕ) ≤ setSum (A * insert 1 (b '' {i | i < r})) + 1` for every `r : Fin m`. -/
theorem isPracticalSet_mul_insert_one_range_fin_iff {A : Set ℕ+} (hA : IsPracticalSet A)
    (hne : A.Nonempty) {m : ℕ} {b : Fin m → ℕ+} (hb : StrictMono b) (hb1 : ∀ i, 1 < b i) :
    IsPracticalSet (A * insert 1 (Set.range b)) ↔
      ∀ r : Fin m,
        ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : Fin m | i < r})) + 1 := by
  have h1A : (1 : ℕ+) ∈ A := hA.one_mem_of_nonempty hne
  refine ⟨fun hp r ↦ second_extension_forward h1A hb hp r, fun hstep ↦ ?_⟩
  by_cases hinf : A.Infinite
  · exact hA.mono_of_infinite hinf fun a ha ↦ ⟨a, ha, 1, Set.mem_insert 1 _, mul_one a⟩
  have hfin : A.Finite := Set.not_infinite.mp hinf
  set mA : ℕ+ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hmA_mem : mA ∈ A := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hmA_ge : ∀ a ∈ A, a ≤ mA :=
    fun a ha ↦ Finset.le_max' hfin.toFinset a (hfin.mem_toFinset.mpr ha)
  have hpref : ∀ n : ℕ, n ≤ m →
      IsPracticalSet (A * insert 1 (b '' {i : Fin m | (i : ℕ) < n})) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : insert (1 : ℕ+) (b '' {i : Fin m | (i : ℕ) < 0}) = {1} := by ext x; simp
      simpa [h0] using hA
    | succ n ih =>
      intro hnm
      have hn_lt : n < m := Nat.lt_of_succ_le hnm
      let r : Fin m := ⟨n, hn_lt⟩
      set B_n : Set ℕ+ := insert 1 (b '' {i : Fin m | (i : ℕ) < n})
      set B_succ : Set ℕ+ := insert 1 (b '' {i : Fin m | (i : ℕ) < n + 1})
      have hih : IsPracticalSet (A * B_n) := ih hn_lt.le
      have hprod_fin : (A * B_succ).Finite :=
        hfin.mul (((Set.toFinite {i : Fin m | (i : ℕ) < n + 1}).image b).insert 1)
      have hbr_mem_Bsucc : b r ∈ B_succ := Set.mem_insert_of_mem 1 ⟨r, Nat.lt_succ_self n, rfl⟩
      have hmAbr_mem : mA * b r ∈ A * B_succ := ⟨mA, hmA_mem, b r, hbr_mem_Bsucc, rfl⟩
      have hprod_ne : (A * B_succ).Nonempty := ⟨mA * b r, hmAbr_mem⟩
      have hmax_eq :
          hprod_fin.toFinset.max' (hprod_fin.toFinset_nonempty.mpr hprod_ne) = mA * b r := by
        refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
          (Finset.le_max' _ _ (hprod_fin.mem_toFinset.mpr hmAbr_mem))
        rcases hprod_fin.mem_toFinset.mp hz with ⟨a, haA, x, hxB, rfl⟩
        have hx_le : x ≤ b r := by
          rcases Set.mem_insert_iff.mp hxB with rfl | ⟨i, hi, rfl⟩
          · exact (hb1 r).le
          · exact hb.monotone (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hi))
        exact mul_le_mul' (hmA_ge a haA) hx_le
      rw [isPracticalSet_iff_forall_lt_max hprod_fin hprod_ne, hmax_eq]
      intro k hk
      rw [PNat.mul_coe] at hk
      set q : ℕ := k / (b r : ℕ)
      set t : ℕ := k % (b r : ℕ)
      have ht_lt : t < (b r : ℕ) := Nat.mod_lt k (b r).pos
      have hq_lt : q < (mA : ℕ) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have ht_le_sum : (t : ℕ∞) ≤ setSum (A * B_n) := by
        have hbr_step : ((b r : ℕ) : ℕ∞) ≤ setSum (A * B_n) + 1 := hstep r
        rcases eq_or_ne (setSum (A * B_n)) ⊤ with htop | hntop
        · rw [htop]; exact le_top
        · lift setSum (A * B_n) to ℕ using hntop with S hS
          have hbr_nat : (b r : ℕ) ≤ S + 1 := by exact_mod_cast hbr_step
          exact Nat.cast_le.mpr (by omega)
      rcases hih t ht_le_sum with ⟨Dt, hDt, hDt_sum⟩
      rcases hA q ((Nat.cast_le.mpr hq_lt.le).trans (le_setSum_of_mem hmA_mem)) with
        ⟨Dq, hDq, hDq_sum⟩
      classical
      let Dq' : Finset ℕ+ := Dq.image (· * b r)
      have hDq'_sum : ∑ y ∈ Dq', (y : ℕ) = q * (b r : ℕ) := by
        rw [Finset.sum_image (fun _ _ _ _ heq ↦ mul_right_cancel heq)]
        simp only [PNat.mul_coe, ← Finset.sum_mul, hDq_sum]
      have hdisj : Disjoint Dq' Dt := by
        rw [Finset.disjoint_left]
        intro y hyq hyt
        rcases Finset.mem_image.mp hyq with ⟨d, _, rfl⟩
        have hy_ge : (b r : ℕ) ≤ ((d * b r : ℕ+) : ℕ) := by
          rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ d.pos
        have hy_le : ((d * b r : ℕ+) : ℕ) ≤ t :=
          hDt_sum ▸ Finset.single_le_sum (f := fun x : ℕ+ ↦ (x : ℕ)) (fun _ _ ↦ Nat.zero_le _) hyt
        omega
      have hBn_sub_Bsucc : B_n ⊆ B_succ :=
        Set.insert_subset_insert (Set.image_mono fun _ hi ↦ Nat.lt_succ_of_lt hi)
      refine ⟨Dq' ∪ Dt, ?_, ?_⟩
      · rw [Finset.coe_union]
        refine Set.union_subset ?_ (hDt.trans (Set.mul_subset_mul_left hBn_sub_Bsucc))
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        exact ⟨d, hDq hd, b r, hbr_mem_Bsucc, rfl⟩
      · rw [Finset.sum_union hdisj, hDq'_sum, hDt_sum]
        exact Nat.div_add_mod' k (b r : ℕ)
  have hall : {i : Fin m | (i : ℕ) < m} = Set.univ := by ext i; simp
  simpa [hall] using hpref m le_rfl

/-- Unconditional Second Extension Lemma for finite multiplier sets (accounting for `A = ∅`). -/
theorem isPracticalSet_mul_insert_one_range_fin_iff_or_empty {A : Set ℕ+} (hA : IsPracticalSet A)
    {m : ℕ} {b : Fin m → ℕ+} (hb : StrictMono b) (hb1 : ∀ i, 1 < b i) :
    IsPracticalSet (A * insert 1 (Set.range b)) ↔
      A = ∅ ∨ ∀ r : Fin m,
        ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : Fin m | i < r})) + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [hne.ne_empty, isPracticalSet_mul_insert_one_range_fin_iff hA hne hb hb1]

/-- Second Extension Lemma for countably infinite multiplier sets: for a nonempty practical set
`A : Set ℕ+` and strictly increasing `b : ℕ → ℕ+` with `1 < b i`, `A * insert 1 (Set.range b)` is
practical if and only if `(b r : ℕ) ≤ setSum (A * insert 1 (b '' {i | i < r})) + 1` for all
`r : ℕ`. -/
theorem isPracticalSet_mul_insert_one_range_nat_iff {A : Set ℕ+} (hA : IsPracticalSet A)
    (hne : A.Nonempty) {b : ℕ → ℕ+} (hb : StrictMono b) (hb1 : ∀ i, 1 < b i) :
    IsPracticalSet (A * insert 1 (Set.range b)) ↔
      ∀ r : ℕ, ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : ℕ | i < r})) + 1 := by
  have h1A : (1 : ℕ+) ∈ A := hA.one_mem_of_nonempty hne
  refine ⟨fun hp r ↦ second_extension_forward h1A hb hp r, fun hstep ↦ ?_⟩
  have hprod_inf : (A * insert 1 (Set.range b)).Infinite := by
    refine (Set.infinite_range_of_injective hb.injective).mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨1, h1A, b i, Set.mem_insert_of_mem 1 ⟨i, rfl⟩, one_mul (b i)⟩
  rw [isPracticalSet_infinite_iff hprod_inf]
  intro k
  let g : Fin (k + 1) → ℕ+ := fun j ↦ b j
  have hg_mono : StrictMono g := fun _ _ hlt ↦ hb hlt
  have hg_prac : IsPracticalSet (A * insert 1 (Set.range g)) := by
    rw [isPracticalSet_mul_insert_one_range_fin_iff hA hne hg_mono fun j ↦ hb1 j]
    intro r
    have himg : g '' {i : Fin (k + 1) | i < r} = b '' {i : ℕ | i < (r : ℕ)} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, g]
      exact ⟨fun ⟨i, hir, hxi⟩ ↦ ⟨i, hir, hxi⟩,
        fun ⟨n, hnr, hxn⟩ ↦ ⟨⟨n, lt_trans hnr r.2⟩, hnr, hxn⟩⟩
    rw [himg]; exact hstep r
  have hbk_ge : k ≤ (b k : ℕ) :=
    (show StrictMono (fun n : ℕ ↦ (b n : ℕ)) from fun _ _ hlt ↦ hb hlt).id_le k
  have hbk_mem : b k ∈ A * insert 1 (Set.range g) :=
    ⟨1, h1A, g ⟨k, Nat.lt_succ_self k⟩,
      Set.mem_insert_of_mem 1 ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩, one_mul (b k)⟩
  refine (hg_prac k ((Nat.cast_le.mpr hbk_ge).trans (le_setSum_of_mem hbk_mem))).mono
    (Set.mul_subset_mul_left (Set.insert_subset_insert (Set.range_comp_subset_range Fin.val b)))

/-- Unconditional Second Extension Lemma for countably infinite multiplier sets (accounting for
`A = ∅`). -/
theorem isPracticalSet_mul_insert_one_range_nat_iff_or_empty {A : Set ℕ+} (hA : IsPracticalSet A)
    {b : ℕ → ℕ+} (hb : StrictMono b) (hb1 : ∀ i, 1 < b i) :
    IsPracticalSet (A * insert 1 (Set.range b)) ↔
      A = ∅ ∨ ∀ r : ℕ, ((b r : ℕ) : ℕ∞) ≤ setSum (A * insert 1 (b '' {i : ℕ | i < r})) + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [hne.ne_empty, isPracticalSet_mul_insert_one_range_nat_iff hA hne hb hb1]

/-- If `A` is practical, `B` is finite with `1 ∈ B`, and `A ∪ B` is practical, then `A * B` is
practical. -/
theorem IsPracticalSet.mul_of_union {A B : Set ℕ+} (hA : IsPracticalSet A)
    (h1 : (1 : ℕ+) ∈ B) (hB : B.Finite) (hAB : IsPracticalSet (A ∪ B)) :
    IsPracticalSet (A * B) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1A : (1 : ℕ+) ∈ A := hA.one_mem_of_nonempty hne
  set B' : Set ℕ+ := B \ {1}
  have hB'fin : B'.Finite := hB.sdiff
  let b : Fin hB'fin.toFinset.card → ℕ+ := hB'fin.toFinset.orderEmbOfFin rfl
  have hb_mono : StrictMono b := (hB'fin.toFinset.orderEmbOfFin rfl).strictMono
  have hrange_b : Set.range b = B' := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  have hb1 : ∀ i, 1 < b i := fun i ↦
    lt_of_le_of_ne one_le (Ne.symm (hrange_b.subset ⟨i, rfl⟩).2)
  have hB_eq : B = insert 1 (Set.range b) := by
    rw [hrange_b, Set.insert_sdiff_self_of_mem h1]
  rw [hB_eq, isPracticalSet_mul_insert_one_range_fin_iff hA hne hb_mono hb1]
  intro r
  have hbr_mem : b r ∈ A ∪ B := Or.inr (hrange_b.subset ⟨r, rfl⟩).1
  refine (hAB.le_setSum_inter_Iio_add_one hbr_mem).trans ?_
  have hsub : (A ∪ B) ∩ Set.Iio (b r) ⊆ A * insert 1 (b '' {i | i < r}) := by
    rintro z ⟨hzA | hzB, hzlt⟩
    · exact ⟨z, hzA, 1, Set.mem_insert 1 _, mul_one z⟩
    · rw [hB_eq] at hzB
      rcases Set.mem_insert_iff.mp hzB with rfl | ⟨i, rfl⟩
      · exact ⟨1, h1A, 1, Set.mem_insert 1 _, mul_one 1⟩
      · exact ⟨1, h1A, b i, Set.mem_insert_of_mem 1 ⟨i, hb_mono.lt_iff_lt.mp hzlt, rfl⟩,
          one_mul (b i)⟩
  have := setSum_mono hsub; gcongr

/-- If `A` is practical and `B ⊆ A` with `1 ∈ B`, then `A * B` is practical. -/
theorem IsPracticalSet.mul_of_subset {A B : Set ℕ+} (hA : IsPracticalSet A)
    (h1 : (1 : ℕ+) ∈ B) (hBA : B ⊆ A) : IsPracticalSet (A * B) := by
  by_cases hBfin : B.Finite
  · exact hA.mul_of_union h1 hBfin (by rwa [Set.union_eq_self_of_subset_right hBA])
  · exact hA.mono_of_infinite ((Set.not_finite.mp hBfin).mono hBA)
      fun a ha ↦ ⟨a, ha, 1, h1, mul_one a⟩

/-- The pointwise product `A * B` of any two practical sets `A, B : Set ℕ+` is practical. -/
theorem IsPracticalSet.mul {A B : Set ℕ+} (hA : IsPracticalSet A) (hB : IsPracticalSet B) :
    IsPracticalSet (A * B) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne; · simp
  rcases B.eq_empty_or_nonempty with rfl | hBne; · simp
  have h1A : (1 : ℕ+) ∈ A := hA.one_mem_of_nonempty hAne
  have h1B : (1 : ℕ+) ∈ B := hB.one_mem_of_nonempty hBne
  by_cases hAinf : A.Infinite
  · exact hA.mono_of_infinite hAinf fun a ha ↦ ⟨a, ha, 1, h1B, mul_one a⟩
  by_cases hBinf : B.Infinite
  · exact hB.mono_of_infinite hBinf fun b hb ↦ ⟨1, h1A, b, hb, one_mul b⟩
  have hAfin : A.Finite := Set.not_infinite.mp hAinf
  have hBfin : B.Finite := Set.not_infinite.mp hBinf
  have hstep : ∀ {X Y : Set ℕ+} (hXp : IsPracticalSet X) (hXf : X.Finite) (hXne : X.Nonempty)
      (hYf : Y.Finite) (hYne : Y.Nonempty) (h1Y : (1 : ℕ+) ∈ Y),
      hYf.toFinset.max' (hYf.toFinset_nonempty.mpr hYne) ≤
        hXf.toFinset.max' (hXf.toFinset_nonempty.mpr hXne) →
      IsPracticalSet (X * Y) := fun {X Y} hXp hXf hXne hYf hYne h1Y hmax ↦ by
    have hmX : hXf.toFinset.max' (hXf.toFinset_nonempty.mpr hXne) ∈ X :=
      hXf.mem_toFinset.mp (Finset.max'_mem _ _)
    refine hXp.mul_of_union h1Y hYf (hXp.union_of_forall_le_setSum_add_one hYf fun y hy ↦ ?_)
    have hy_le := (Finset.le_max' hYf.toFinset y (hYf.mem_toFinset.mpr hy)).trans hmax
    exact ((Nat.cast_le.mpr hy_le).trans (le_setSum_of_mem hmX)).trans le_self_add
  rcases le_total
      (hBfin.toFinset.max' (hBfin.toFinset_nonempty.mpr hBne))
      (hAfin.toFinset.max' (hAfin.toFinset_nonempty.mpr hAne)) with hmBA | hmAB
  · exact hstep hA hAfin hAne hBfin hBne h1B hmBA
  · rw [mul_comm]; exact hstep hB hBfin hBne hAfin hAne h1A hmAB

end QuasiPracticalAndProducts

end Papers.arxiv_2405_18225
