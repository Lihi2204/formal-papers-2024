module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Inequalities for $k$-regular partitions", arXiv:2406.10987,
   https://arxiv.org/abs/2406.10987v1, DOI: https://doi.org/10.1007/s40993-025-00684-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# $k$-Regular Partitions, Generating Functions, and Bessenrodt--Ono Exception Sets

Core definitions, combinatorial equivalences, generating series, divisor-difference recurrences,
and explicit Bessenrodt--Ono exception tables for $k$-regular integer partitions $p_k(n)$ and
ordinary integer partitions $p(n) = p_\infty(n)$, proved under standard Lean axioms.

## Main declarations
- General Bessenrodt--Ono framework: `bessenrodtOnoDiscr`, `SatisfiesBessenrodtOno`,
  `bessenrodtOnoEqSet`, `bessenrodtOnoLtSet`, `disjoint_bessenrodtOnoEqSet_bessenrodtOnoLtSet`,
  `satisfiesBessenrodtOno_iff_notMem`, `satisfiesBessenrodtOno_or_mem_eqSet_or_mem_ltSet`.
- Ordinary and $k$-regular partition counts: `partitionCount`, `regularCount`, `regularWeight`,
  `coloredPartitionRegularEquiv`, `regularCount_eq_weightedPartitionCount`,
  `regularCount_eq_weightedPartitionCountOn`, `regularCount_eq_weightedPartitionCompute`,
  `regularCount_eq_card_countRestricted`, `regularCount_two_eq_card_odds`,
  `regularCount_two_eq_card_distincts`, `regularCount_eq_partitionCount_of_lt`,
  `regularBessenrodtOnoDiscr`, `regularEqSet`, `regularLtSet`, `partitionBessenrodtOnoDiscr`,
  `partitionEqSet`, `partitionLtSet`.
- Generating series, $g_k(n)$, and Euler recurrence: `regularPartitionSeries`,
  `hasProd_regularPartitionSeries`, `regularPartitionSeries_eq_tprod`,
  `hasProd_regularPartitionSeries_two`, `regularPartitionSeries_two_eq_tprod`,
  `tprod_regularPartitionSeries_two_eq_tprod_odd`, `regularDivisorSum`,
  `regularDivisorSum_eq_sum_filter`, `regularDivisorSum_eq_weightedDivisorSum`,
  `regularPartitionSeries_eq_exp_subst`, `logOf_regularPartitionSeries`,
  `mul_regularCount_eq_sum_Icc`.
- Explicit exception tables and thresholds: `partitionEqTable`, `partitionLtTable`,
  `regularEqTable`, `regularLtTable`, `beckwithBessenrodtN`, `beckwithBessenrodtM`.

## Source correspondence
- Source file: `main.tex`, `arXiv:2406.10987v1`, Sections 1--2
  (`\label{regular}`, lines 165--495):
  - Equation `\label{BO}` (lines 177--189, 316--323): `bessenrodtOnoDiscr`,
    `SatisfiesBessenrodtOno`, `bessenrodtOnoEqSet`, `bessenrodtOnoLtSet`,
    `regularBessenrodtOnoDiscr`, `regularEqSet`, `regularLtSet`, `partitionBessenrodtOnoDiscr`,
    `partitionEqSet`, `partitionLtSet`.
  - Partition counts and Glaisher / Euler bridges (lines 193--204, 291--293): `partitionCount`,
    `regularCount`, `regularWeight`, `coloredPartitionRegularEquiv`,
    `regularCount_eq_card_countRestricted`, `regularCount_two_eq_card_odds`,
    `regularCount_two_eq_card_distincts`, `regularCount_eq_partitionCount_of_lt`.
  - Generating products, $g_k(n)$, exponential series, and Equation `\label{recurrence}`
    (lines 282--307): `regularPartitionSeries`, `hasProd_regularPartitionSeries`,
    `hasProd_regularPartitionSeries_two`, `regularDivisorSum`,
    `regularPartitionSeries_eq_exp_subst`, `mul_regularCount_eq_sum_Icc`.
  - Exception tables (lines 215--218, Table `\label{ausnahmetabelle}`, lines 416--423,
    Table `\label{ausnahmetabelle7-10}`): `partitionEqTable`, `partitionLtTable`,
    `regularEqTable`, `regularLtTable`, `beckwithBessenrodtN`, `beckwithBessenrodtM`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_10987

open Combinatorics Nat.Partition
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### General Bessenrodt--Ono discriminant and exception sets -/

/-- The **Bessenrodt--Ono discriminant**
$\Delta_\alpha(a, b) := \alpha(a)\,\alpha(b) - \alpha(a + b)$. -/
def bessenrodtOnoDiscr (α : ℕ → ℕ) (a b : ℕ) : ℤ := (α a : ℤ) * (α b : ℤ) - (α (a + b) : ℤ)
/-- Definitional unfolding of `bessenrodtOnoDiscr`. -/
theorem bessenrodtOnoDiscr_def (α : ℕ → ℕ) (a b : ℕ) :
    bessenrodtOnoDiscr α a b = (α a : ℤ) * (α b : ℤ) - (α (a + b) : ℤ) := by rfl
/-- Symmetry of `bessenrodtOnoDiscr` in `(a, b)`. -/
theorem bessenrodtOnoDiscr_comm (α : ℕ → ℕ) (a b : ℕ) :
    bessenrodtOnoDiscr α a b = bessenrodtOnoDiscr α b a := by
  rw [bessenrodtOnoDiscr_def, bessenrodtOnoDiscr_def, mul_comm, add_comm]
/-- Real cast of `bessenrodtOnoDiscr`. -/
theorem realCast_bessenrodtOnoDiscr (α : ℕ → ℕ) (a b : ℕ) :
    (bessenrodtOnoDiscr α a b : ℝ) = (α a : ℝ) * (α b : ℝ) - (α (a + b) : ℝ) := by
  rw [bessenrodtOnoDiscr_def]; push_cast; rfl
@[simp, grind =] theorem bessenrodtOnoDiscr_pos_iff {α : ℕ → ℕ} {a b : ℕ} :
    0 < bessenrodtOnoDiscr α a b ↔ α (a + b) < α a * α b := by
  rw [bessenrodtOnoDiscr_def, sub_pos, ← Nat.cast_mul, Nat.cast_lt]
@[simp, grind =] theorem bessenrodtOnoDiscr_eq_zero_iff {α : ℕ → ℕ} {a b : ℕ} :
    bessenrodtOnoDiscr α a b = 0 ↔ α a * α b = α (a + b) := by
  rw [bessenrodtOnoDiscr_def, sub_eq_zero, ← Nat.cast_mul, Nat.cast_inj]
@[simp, grind =] theorem bessenrodtOnoDiscr_neg_iff {α : ℕ → ℕ} {a b : ℕ} :
    bessenrodtOnoDiscr α a b < 0 ↔ α a * α b < α (a + b) := by
  rw [bessenrodtOnoDiscr_def, sub_neg, ← Nat.cast_mul, Nat.cast_lt]

/-- A sequence $\alpha : \mathbb{N} \to \mathbb{N}$ **satisfies the Bessenrodt--Ono inequality**
at $(a, b)$ if $\alpha(a + b) < \alpha(a)\,\alpha(b)$. -/
def SatisfiesBessenrodtOno (α : ℕ → ℕ) (a b : ℕ) : Prop := α (a + b) < α a * α b
/-- Definitional unfolding of `SatisfiesBessenrodtOno`. -/
theorem satisfiesBessenrodtOno_def (α : ℕ → ℕ) (a b : ℕ) :
    SatisfiesBessenrodtOno α a b = (α (a + b) < α a * α b) := by rfl
@[simp, grind =] theorem satisfiesBessenrodtOno_iff {α : ℕ → ℕ} {a b : ℕ} :
    SatisfiesBessenrodtOno α a b ↔ α (a + b) < α a * α b := Iff.rfl
/-- `SatisfiesBessenrodtOno α a b` holds if and only if `0 < bessenrodtOnoDiscr α a b`. -/
theorem satisfiesBessenrodtOno_iff_discr_pos {α : ℕ → ℕ} {a b : ℕ} :
    SatisfiesBessenrodtOno α a b ↔ 0 < bessenrodtOnoDiscr α a b := bessenrodtOnoDiscr_pos_iff.symm
/-- Symmetry of `SatisfiesBessenrodtOno`. -/
theorem SatisfiesBessenrodtOno.symm {α : ℕ → ℕ} {a b : ℕ} (h : SatisfiesBessenrodtOno α a b) :
    SatisfiesBessenrodtOno α b a := by
  rw [satisfiesBessenrodtOno_iff] at h ⊢; rwa [add_comm, mul_comm]
/-- Commutativity equivalence for `SatisfiesBessenrodtOno`. -/
theorem satisfiesBessenrodtOno_comm {α : ℕ → ℕ} {a b : ℕ} :
    SatisfiesBessenrodtOno α a b ↔ SatisfiesBessenrodtOno α b a :=
  ⟨SatisfiesBessenrodtOno.symm, SatisfiesBessenrodtOno.symm⟩
/-- Decidability of `SatisfiesBessenrodtOno`. -/
instance instDecidableSatisfiesBessenrodtOno (α : ℕ → ℕ) (a b : ℕ) :
    Decidable (SatisfiesBessenrodtOno α a b) := inferInstanceAs (Decidable (α (a + b) < α a * α b))

/-- The **Bessenrodt--Ono equality exception set**
$E_\alpha := \{(a, b) \in \mathbb{N}^2 : 1 < a \le b,\ \alpha(a)\,\alpha(b) = \alpha(a + b)\}$. -/
def bessenrodtOnoEqSet (α : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {p | 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 = α (p.1 + p.2)}
/-- Definitional unfolding of `bessenrodtOnoEqSet`. -/
theorem bessenrodtOnoEqSet_def (α : ℕ → ℕ) :
    bessenrodtOnoEqSet α = {p | 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 = α (p.1 + p.2)} := by rfl
/-- The **Bessenrodt--Ono strict-reverse exception set**
$F_\alpha := \{(a, b) \in \mathbb{N}^2 : 1 < a \le b,\ \alpha(a)\,\alpha(b) < \alpha(a + b)\}$. -/
def bessenrodtOnoLtSet (α : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {p | 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 < α (p.1 + p.2)}
/-- Definitional unfolding of `bessenrodtOnoLtSet`. -/
theorem bessenrodtOnoLtSet_def (α : ℕ → ℕ) :
    bessenrodtOnoLtSet α = {p | 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 < α (p.1 + p.2)} := by rfl
@[simp, grind =] theorem mem_bessenrodtOnoEqSet {α : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ bessenrodtOnoEqSet α ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 = α (p.1 + p.2) := Iff.rfl
@[simp, grind =] theorem mem_bessenrodtOnoLtSet {α : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ bessenrodtOnoLtSet α ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ α p.1 * α p.2 < α (p.1 + p.2) := Iff.rfl
/-- Discriminant characterization of membership in `bessenrodtOnoEqSet α`. -/
theorem mem_bessenrodtOnoEqSet_iff_discr {α : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ bessenrodtOnoEqSet α ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ bessenrodtOnoDiscr α p.1 p.2 = 0 := by
  rw [mem_bessenrodtOnoEqSet, bessenrodtOnoDiscr_eq_zero_iff]
/-- Discriminant characterization of membership in `bessenrodtOnoLtSet α`. -/
theorem mem_bessenrodtOnoLtSet_iff_discr {α : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ bessenrodtOnoLtSet α ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ bessenrodtOnoDiscr α p.1 p.2 < 0 := by
  rw [mem_bessenrodtOnoLtSet, bessenrodtOnoDiscr_neg_iff]
/-- Disjointness of `bessenrodtOnoEqSet α` and `bessenrodtOnoLtSet α`. -/
theorem disjoint_bessenrodtOnoEqSet_bessenrodtOnoLtSet (α : ℕ → ℕ) :
    Disjoint (bessenrodtOnoEqSet α) (bessenrodtOnoLtSet α) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  rw [mem_bessenrodtOnoEqSet] at hp₁; rw [mem_bessenrodtOnoLtSet] at hp₂; omega
/-- For $1 < a \le b$, `SatisfiesBessenrodtOno α a b` holds iff $(a, b) \notin E_\alpha$ and
$(a, b) \notin F_\alpha$. -/
theorem satisfiesBessenrodtOno_iff_notMem {α : ℕ → ℕ} {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    SatisfiesBessenrodtOno α a b ↔
      (a, b) ∉ bessenrodtOnoEqSet α ∧ (a, b) ∉ bessenrodtOnoLtSet α := by
  simp only [satisfiesBessenrodtOno_iff, mem_bessenrodtOnoEqSet, mem_bessenrodtOnoLtSet, ha, hab,
    true_and]; omega
/-- Trichotomy for $1 < a \le b$: `SatisfiesBessenrodtOno α a b`, $(a, b) \in E_\alpha$, or
$(a, b) \in F_\alpha$. -/
theorem satisfiesBessenrodtOno_or_mem_eqSet_or_mem_ltSet (α : ℕ → ℕ) {a b : ℕ}
    (ha : 1 < a) (hab : a ≤ b) :
    SatisfiesBessenrodtOno α a b ∨
      (a, b) ∈ bessenrodtOnoEqSet α ∨ (a, b) ∈ bessenrodtOnoLtSet α := by
  simp only [satisfiesBessenrodtOno_iff, mem_bessenrodtOnoEqSet, mem_bessenrodtOnoLtSet, ha, hab,
    true_and]; omega

/-! ### Ordinary and $k$-regular partition counts -/

/-- The **ordinary integer partition function** $p(n) = p_\infty(n)$. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card n.Partition
/-- Definitional unfolding of `partitionCount`. -/
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := by rfl
@[simp, grind =] theorem partitionCount_zero : partitionCount 0 = 1 := Fintype.card_unique
@[simp, grind =] theorem partitionCount_one : partitionCount 1 = 1 := Fintype.card_unique
/-- Bridge from `partitionCount` to `Combinatorics.weightedPartitionCount (fun _ ↦ 1)`. -/
theorem partitionCount_eq_weightedPartitionCount (n : ℕ) :
    partitionCount n = Combinatorics.weightedPartitionCount (fun _ ↦ 1) n :=
  (Combinatorics.weightedPartitionCount_const_one n).symm
/-- Bridge from `partitionCount` to `Combinatorics.weightedPartitionCompute (fun _ ↦ 1)`. -/
theorem partitionCount_eq_weightedPartitionCompute (n : ℕ) :
    partitionCount n = Combinatorics.weightedPartitionCompute (fun _ ↦ 1) n := by
  rw [partitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCompute_eq]
/-- At `n = 2`, `partitionCount 2 = 2`. -/
theorem partitionCount_two : partitionCount 2 = 2 := by
  rw [partitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_const_one_two]
/-- Monotonicity of `partitionCount`. -/
theorem monotone_partitionCount : Monotone partitionCount := fun _ _ hmn ↦ by
  rw [partitionCount_eq_weightedPartitionCount, partitionCount_eq_weightedPartitionCount]
  exact Combinatorics.monotone_weightedPartitionCount_of_one_le le_rfl hmn
/-- Strict positivity of `partitionCount n`. -/
theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := by
  rw [partitionCount_eq_weightedPartitionCount]
  exact Combinatorics.weightedPartitionCount_pos le_rfl n

/-- The **$k$-regular partition count** $p_k(n)$, counting partitions of $n$ with no part divisible
by $k$. -/
def regularCount (k n : ℕ) : ℕ := #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))
/-- Definitional unfolding of `regularCount`. -/
theorem regularCount_def (k n : ℕ) :
    regularCount k n = #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m)) := by rfl
/-- Computable indicator weight sequence for $k$-regular partitions (`0` if `k ∣ m`, `1` else). -/
@[expose] def regularWeight (k m : ℕ) : ℕ := if k ∣ m then 0 else 1
/-- Definitional unfolding of `regularWeight`. -/
theorem regularWeight_def (k m : ℕ) : regularWeight k m = if k ∣ m then 0 else 1 := rfl
/-- When `k ∣ m`, `regularWeight k m = 0`. -/
theorem regularWeight_of_dvd {k m : ℕ} (h : k ∣ m) : regularWeight k m = 0 := ite_eq_left h
/-- When `¬ k ∣ m`, `regularWeight k m = 1`. -/
theorem regularWeight_of_not_dvd {k m : ℕ} (h : ¬ k ∣ m) : regularWeight k m = 1 := ite_eq_right h
@[simp, grind =] theorem regularWeight_zero_right (k : ℕ) : regularWeight k 0 = 0 :=
  ite_eq_left (dvd_zero k)
/-- For $k \ge 2$, `regularWeight k 1 = 1`. -/
theorem regularWeight_one {k : ℕ} (hk : 2 ≤ k) : regularWeight k 1 = 1 :=
  regularWeight_of_not_dvd (Nat.not_dvd_of_pos_of_lt zero_lt_one (by omega))
/-- Every value of `regularWeight k m` is at most `1`. -/
theorem regularWeight_le_one (k m : ℕ) : regularWeight k m ≤ 1 := by
  rw [regularWeight_def]; split_ifs <;> omega

/-- Explicit bijection between `regularWeight k`-colored partitions of `n` and $k$-regular
partitions `Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m)`. -/
def coloredPartitionRegularEquiv (k n : ℕ) :
    Combinatorics.ColoredPartition (regularWeight k) n ≃
      ↥(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m)) where
  toFun Λ :=
    ⟨{ parts := Λ.parts.map Prod.fst
       parts_pos hm := by obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm; exact Λ.parts_pos hp
       parts_sum := Λ.parts_sum },
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm hdvd ↦ by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm
        have hc := Λ.parts_color hq; rw [regularWeight_of_dvd hdvd] at hc
        exact Nat.not_lt_zero _ hc⟩⟩
  invFun p :=
    { parts := p.1.parts.map (·, 0)
      parts_pos hm := by obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm; exact p.1.parts_pos hp
      parts_color hq := by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hq
        rw [regularWeight_of_not_dvd ((Finset.mem_filter.mp p.2).2 m hm)]; exact zero_lt_one
      parts_sum := by simp [p.1.parts_sum] }
  left_inv Λ := by
    ext1; change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    exact Multiset.map_congr rfl fun q hq ↦ Prod.ext rfl
      (Nat.lt_one_iff.mp ((Λ.parts_color hq).trans_le (regularWeight_le_one k q.1))).symm
  right_inv p := by
    ext1; ext1; change (p.1.parts.map (·, 0)).map Prod.fst = p.1.parts; rw [Multiset.map_map]; simp
@[simp] theorem coloredPartitionRegularEquiv_apply_parts (k n : ℕ)
    (Λ : Combinatorics.ColoredPartition (regularWeight k) n) :
    (coloredPartitionRegularEquiv k n Λ).1.parts = Λ.parts.map Prod.fst := by rfl
@[simp] theorem coloredPartitionRegularEquiv_symm_apply_parts (k n : ℕ)
    (p : ↥(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) :
    ((coloredPartitionRegularEquiv k n).symm p).parts = p.1.parts.map (·, 0) := by rfl

/-- Bridge from `regularCount k n` to `Combinatorics.weightedPartitionCount (regularWeight k) n`. -/
theorem regularCount_eq_weightedPartitionCount (k n : ℕ) :
    regularCount k n = Combinatorics.weightedPartitionCount (regularWeight k) n := by
  rw [regularCount_def, ← Fintype.card_coe,
    ← Fintype.card_congr (coloredPartitionRegularEquiv k n), Combinatorics.card_coloredPartition]
/-- Bridge from `regularCount k n` to `Combinatorics.weightedPartitionCountOn`. -/
theorem regularCount_eq_weightedPartitionCountOn (k n : ℕ) :
    regularCount k n = Combinatorics.weightedPartitionCountOn {m | ¬ k ∣ m} (fun _ ↦ 1) n := by
  classical
  rw [regularCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCountOn_def]
  refine Combinatorics.weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hd : k ∣ m
  · rw [regularWeight_of_dvd hd, Set.indicator_of_notMem (by simp [hd])]
  · rw [regularWeight_of_not_dvd hd, Set.indicator_of_mem (by simp [hd])]
/-- Bridge from `regularCount k n` to `Combinatorics.weightedPartitionCompute`. -/
theorem regularCount_eq_weightedPartitionCompute (k n : ℕ) :
    regularCount k n = Combinatorics.weightedPartitionCompute (regularWeight k) n := by
  rw [regularCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCompute_eq]
@[simp, grind =] theorem regularCount_zero (k : ℕ) : regularCount k 0 = 1 := by
  rw [regularCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]
/-- For $k \ge 2$, `regularCount k 1 = 1`. -/
theorem regularCount_one {k : ℕ} (hk : 2 ≤ k) : regularCount k 1 = 1 := by
  rw [regularCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_one,
    regularWeight_one hk]
/-- For $k \ge 2$, `regularCount k 2` equals `1` if `k = 2` and `2` if `k ≥ 3`. -/
theorem regularCount_two {k : ℕ} (hk : 2 ≤ k) :
    regularCount k 2 = if k = 2 then 1 else 2 := by
  rw [regularCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_two,
    regularWeight_one hk, show Nat.choose (1 + 1) 2 = 1 by decide]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [regularWeight_of_dvd (dvd_refl 2)]
  · rw [ite_eq_right (by omega : k ≠ 2),
      regularWeight_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hlt)]
/-- For $k \ge 2$, `regularCount k` is monotone in $n$. -/
theorem monotone_regularCount {k : ℕ} (hk : 2 ≤ k) : Monotone (regularCount k) := fun _ _ hmn ↦ by
  rw [regularCount_eq_weightedPartitionCount, regularCount_eq_weightedPartitionCount]
  exact Combinatorics.monotone_weightedPartitionCount_of_one_le (by rw [regularWeight_one hk]) hmn
/-- For $k \ge 2$ and every $n \in \mathbb{N}$, `0 < regularCount k n`. -/
theorem regularCount_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 0 < regularCount k n := by
  rw [regularCount_eq_weightedPartitionCount]
  exact Combinatorics.weightedPartitionCount_pos (by rw [regularWeight_one hk]) n
/-- Upper bound $p_k(n) \le p(n)$ for all $k, n \in \mathbb{N}$. -/
theorem regularCount_le_partitionCount (k n : ℕ) : regularCount k n ≤ partitionCount n := by
  rw [regularCount_def, partitionCount_def]; exact Finset.card_le_univ _
/-- **Glaisher's theorem**: for $k \ge 1$, $p_k(n) = \#(\mathrm{countRestricted}\ n\ k)$. -/
theorem regularCount_eq_card_countRestricted {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    regularCount k n = #(Nat.Partition.countRestricted n k) :=
  Nat.Partition.card_restricted_eq_card_countRestricted n hk
/-- Monotonicity of `regularCount k n` in the modulus $k \ge 1$. -/
theorem regularCount_mono_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (n : ℕ) :
    regularCount k₁ n ≤ regularCount k₂ n := by
  rw [regularCount_eq_card_countRestricted hk₁,
    regularCount_eq_card_countRestricted (hk₁.trans hk)]
  exact Finset.card_le_card fun p hp ↦ by
    rw [countRestricted, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, fun i hi ↦ (hp.2 i hi).trans_le hk⟩
/-- At $k = 2$, `regularCount 2 n` equals `#(Nat.Partition.odds n)`. -/
theorem regularCount_two_eq_card_odds (n : ℕ) : regularCount 2 n = #(Nat.Partition.odds n) := by
  rw [regularCount_def, odds]; congr 1
  exact Finset.filter_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ not_congr even_iff_two_dvd.symm
/-- **Euler's partition identity**: `regularCount 2 n` equals `#(Nat.Partition.distincts n)`. -/
theorem regularCount_two_eq_card_distincts (n : ℕ) :
    regularCount 2 n = #(Nat.Partition.distincts n) := by
  rw [regularCount_two_eq_card_odds, card_odds_eq_card_distincts]
/-- **Stabilization**: whenever $n < k$, $p_k(n) = p(n)$. -/
theorem regularCount_eq_partitionCount_of_lt {k n : ℕ} (hnk : n < k) :
    regularCount k n = partitionCount n := by
  rw [regularCount_def, partitionCount_def, ← Finset.card_univ]; congr 1
  rw [restricted, Finset.filter_eq_self]
  exact fun p _ m hm ↦
    Nat.not_dvd_of_pos_of_lt (p.parts_pos hm) ((p.le_of_mem_parts hm).trans_lt hnk)

/-! ### Specialized Bessenrodt--Ono discriminants and exception sets -/

/-- The **$k$-regular Bessenrodt--Ono discriminant**
$\Delta_k(a, b) := p_k(a)\,p_k(b) - p_k(a + b)$. -/
def regularBessenrodtOnoDiscr (k a b : ℕ) : ℤ :=
  bessenrodtOnoDiscr (regularCount k) a b
/-- Definitional unfolding of `regularBessenrodtOnoDiscr`. -/
theorem regularBessenrodtOnoDiscr_def (k a b : ℕ) :
    regularBessenrodtOnoDiscr k a b = bessenrodtOnoDiscr (regularCount k) a b := by rfl
/-- Explicit difference expansion of `regularBessenrodtOnoDiscr k a b` in `ℤ`. -/
theorem regularBessenrodtOnoDiscr_eq_sub (k a b : ℕ) :
    regularBessenrodtOnoDiscr k a b =
      (regularCount k a : ℤ) * (regularCount k b : ℤ) - (regularCount k (a + b) : ℤ) := by rfl
/-- Symmetry of `regularBessenrodtOnoDiscr k a b` in `(a, b)`. -/
theorem regularBessenrodtOnoDiscr_comm (k a b : ℕ) :
    regularBessenrodtOnoDiscr k a b = regularBessenrodtOnoDiscr k b a :=
  bessenrodtOnoDiscr_comm (regularCount k) a b
/-- Real cast of `regularBessenrodtOnoDiscr k a b`. -/
theorem realCast_regularBessenrodtOnoDiscr (k a b : ℕ) :
    (regularBessenrodtOnoDiscr k a b : ℝ) =
      (regularCount k a : ℝ) * (regularCount k b : ℝ) - (regularCount k (a + b) : ℝ) :=
  realCast_bessenrodtOnoDiscr (regularCount k) a b
@[simp, grind =] theorem regularBessenrodtOnoDiscr_pos_iff {k a b : ℕ} :
    0 < regularBessenrodtOnoDiscr k a b ↔
      regularCount k (a + b) < regularCount k a * regularCount k b :=
  bessenrodtOnoDiscr_pos_iff
@[simp, grind =] theorem regularBessenrodtOnoDiscr_eq_zero_iff {k a b : ℕ} :
    regularBessenrodtOnoDiscr k a b = 0 ↔
      regularCount k a * regularCount k b = regularCount k (a + b) :=
  bessenrodtOnoDiscr_eq_zero_iff
@[simp, grind =] theorem regularBessenrodtOnoDiscr_neg_iff {k a b : ℕ} :
    regularBessenrodtOnoDiscr k a b < 0 ↔
      regularCount k a * regularCount k b < regularCount k (a + b) :=
  bessenrodtOnoDiscr_neg_iff

/-- The **$k$-regular equality exception set** $E_k$. -/
def regularEqSet (k : ℕ) : Set (ℕ × ℕ) := bessenrodtOnoEqSet (regularCount k)
/-- Definitional unfolding of `regularEqSet`. -/
theorem regularEqSet_def (k : ℕ) :
    regularEqSet k = bessenrodtOnoEqSet (regularCount k) := by rfl
/-- The **$k$-regular strict-reverse exception set** $F_k$. -/
def regularLtSet (k : ℕ) : Set (ℕ × ℕ) := bessenrodtOnoLtSet (regularCount k)
/-- Definitional unfolding of `regularLtSet`. -/
theorem regularLtSet_def (k : ℕ) :
    regularLtSet k = bessenrodtOnoLtSet (regularCount k) := by rfl
@[simp, grind =] theorem mem_regularEqSet {k : ℕ} {p : ℕ × ℕ} :
    p ∈ regularEqSet k ↔
      1 < p.1 ∧ p.1 ≤ p.2 ∧ regularCount k p.1 * regularCount k p.2 = regularCount k (p.1 + p.2) :=
  Iff.rfl
@[simp, grind =] theorem mem_regularLtSet {k : ℕ} {p : ℕ × ℕ} :
    p ∈ regularLtSet k ↔
      1 < p.1 ∧ p.1 ≤ p.2 ∧ regularCount k p.1 * regularCount k p.2 < regularCount k (p.1 + p.2) :=
  Iff.rfl
/-- Discriminant characterization of membership in `regularEqSet k`. -/
theorem mem_regularEqSet_iff_discr {k : ℕ} {p : ℕ × ℕ} :
    p ∈ regularEqSet k ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ regularBessenrodtOnoDiscr k p.1 p.2 = 0 :=
  mem_bessenrodtOnoEqSet_iff_discr
/-- Discriminant characterization of membership in `regularLtSet k`. -/
theorem mem_regularLtSet_iff_discr {k : ℕ} {p : ℕ × ℕ} :
    p ∈ regularLtSet k ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ regularBessenrodtOnoDiscr k p.1 p.2 < 0 :=
  mem_bessenrodtOnoLtSet_iff_discr
/-- Disjointness of `regularEqSet k` and `regularLtSet k`. -/
theorem disjoint_regularEqSet_regularLtSet (k : ℕ) : Disjoint (regularEqSet k) (regularLtSet k) :=
  disjoint_bessenrodtOnoEqSet_bessenrodtOnoLtSet (regularCount k)

/-- The **ordinary partition Bessenrodt--Ono discriminant**
$\Delta_\infty(a, b) := p(a)\,p(b) - p(a + b)$. -/
def partitionBessenrodtOnoDiscr (a b : ℕ) : ℤ :=
  bessenrodtOnoDiscr partitionCount a b
/-- Definitional unfolding of `partitionBessenrodtOnoDiscr`. -/
theorem partitionBessenrodtOnoDiscr_def (a b : ℕ) :
    partitionBessenrodtOnoDiscr a b = bessenrodtOnoDiscr partitionCount a b := by rfl
/-- Explicit difference expansion of `partitionBessenrodtOnoDiscr a b` in `ℤ`. -/
theorem partitionBessenrodtOnoDiscr_eq_sub (a b : ℕ) :
    partitionBessenrodtOnoDiscr a b =
      (partitionCount a : ℤ) * (partitionCount b : ℤ) - (partitionCount (a + b) : ℤ) := by rfl
/-- Symmetry of `partitionBessenrodtOnoDiscr a b` in `(a, b)`. -/
theorem partitionBessenrodtOnoDiscr_comm (a b : ℕ) :
    partitionBessenrodtOnoDiscr a b = partitionBessenrodtOnoDiscr b a :=
  bessenrodtOnoDiscr_comm partitionCount a b
/-- Real cast of `partitionBessenrodtOnoDiscr a b`. -/
theorem realCast_partitionBessenrodtOnoDiscr (a b : ℕ) :
    (partitionBessenrodtOnoDiscr a b : ℝ) =
      (partitionCount a : ℝ) * (partitionCount b : ℝ) - (partitionCount (a + b) : ℝ) :=
  realCast_bessenrodtOnoDiscr partitionCount a b
@[simp, grind =] theorem partitionBessenrodtOnoDiscr_pos_iff {a b : ℕ} :
    0 < partitionBessenrodtOnoDiscr a b ↔
      partitionCount (a + b) < partitionCount a * partitionCount b :=
  bessenrodtOnoDiscr_pos_iff
@[simp, grind =] theorem partitionBessenrodtOnoDiscr_eq_zero_iff {a b : ℕ} :
    partitionBessenrodtOnoDiscr a b = 0 ↔
      partitionCount a * partitionCount b = partitionCount (a + b) :=
  bessenrodtOnoDiscr_eq_zero_iff
@[simp, grind =] theorem partitionBessenrodtOnoDiscr_neg_iff {a b : ℕ} :
    partitionBessenrodtOnoDiscr a b < 0 ↔
      partitionCount a * partitionCount b < partitionCount (a + b) :=
  bessenrodtOnoDiscr_neg_iff
/-- Whenever $a + b < k$, $\Delta_k(a, b) = \Delta_\infty(a, b)$. -/
theorem regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt {k a b : ℕ}
    (h : a + b < k) : regularBessenrodtOnoDiscr k a b = partitionBessenrodtOnoDiscr a b := by
  rw [regularBessenrodtOnoDiscr_eq_sub, partitionBessenrodtOnoDiscr_eq_sub,
    regularCount_eq_partitionCount_of_lt (by omega : a < k),
    regularCount_eq_partitionCount_of_lt (by omega : b < k),
    regularCount_eq_partitionCount_of_lt h]

/-- The **ordinary partition equality exception set** $E_\infty$. -/
def partitionEqSet : Set (ℕ × ℕ) := bessenrodtOnoEqSet partitionCount
/-- Definitional unfolding of `partitionEqSet`. -/
theorem partitionEqSet_def : partitionEqSet = bessenrodtOnoEqSet partitionCount := by rfl
/-- The **ordinary partition strict-reverse exception set** $F_\infty$. -/
def partitionLtSet : Set (ℕ × ℕ) := bessenrodtOnoLtSet partitionCount
/-- Definitional unfolding of `partitionLtSet`. -/
theorem partitionLtSet_def :
    partitionLtSet = bessenrodtOnoLtSet partitionCount := by rfl
@[simp, grind =] theorem mem_partitionEqSet {p : ℕ × ℕ} :
    p ∈ partitionEqSet ↔
      1 < p.1 ∧ p.1 ≤ p.2 ∧
        partitionCount p.1 * partitionCount p.2 = partitionCount (p.1 + p.2) := Iff.rfl
@[simp, grind =] theorem mem_partitionLtSet {p : ℕ × ℕ} :
    p ∈ partitionLtSet ↔
      1 < p.1 ∧ p.1 ≤ p.2 ∧
        partitionCount p.1 * partitionCount p.2 < partitionCount (p.1 + p.2) := Iff.rfl
/-- Discriminant characterization of membership in `partitionEqSet`. -/
theorem mem_partitionEqSet_iff_discr {p : ℕ × ℕ} :
    p ∈ partitionEqSet ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ partitionBessenrodtOnoDiscr p.1 p.2 = 0 :=
  mem_bessenrodtOnoEqSet_iff_discr
/-- Discriminant characterization of membership in `partitionLtSet`. -/
theorem mem_partitionLtSet_iff_discr {p : ℕ × ℕ} :
    p ∈ partitionLtSet ↔ 1 < p.1 ∧ p.1 ≤ p.2 ∧ partitionBessenrodtOnoDiscr p.1 p.2 < 0 :=
  mem_bessenrodtOnoLtSet_iff_discr
/-- Disjointness of `partitionEqSet` and `partitionLtSet`. -/
theorem disjoint_partitionEqSet_partitionLtSet : Disjoint partitionEqSet partitionLtSet :=
  disjoint_bessenrodtOnoEqSet_bessenrodtOnoLtSet partitionCount

/-! ### Generating series, $g_k(n)$, exponential identity, and Euler's recurrence -/

section GeneratingSeries
open PowerSeries

/-- Formal generating series $\sum_{n = 0}^\infty p_k(n)\,X^n \in R\llbracket X \rrbracket$ of
$k$-regular partitions over any semiring $R$. -/
noncomputable def regularPartitionSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (regularCount k n : R)
/-- Definitional unfolding of `regularPartitionSeries`. -/
theorem regularPartitionSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    regularPartitionSeries R k = PowerSeries.mk fun n ↦ (regularCount k n : R) := by rfl
@[simp, grind =] theorem coeff_regularPartitionSeries (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (regularPartitionSeries R k) = (regularCount k n : R) := coeff_mk n _
@[simp, grind =] theorem constantCoeff_regularPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    constantCoeff (regularPartitionSeries R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_regularPartitionSeries, regularCount_zero,
    Nat.cast_one]
@[simp] theorem map_regularPartitionSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (k : ℕ) :
    map f (regularPartitionSeries R k) = regularPartitionSeries S k := by ext n; simp
/-- `regularPartitionSeries R k` equals `weightedPartitionSeries R (regularWeight k)`. -/
theorem regularPartitionSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    regularPartitionSeries R k = weightedPartitionSeries R (regularWeight k) := by
  ext n; simp [regularCount_eq_weightedPartitionCount]

private lemma X_pow_dvd_prod_sub_one {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R⟦X⟧)
    (N : ℕ) (h : ∀ i ∈ s, (X : R⟦X⟧) ^ N ∣ f i - 1) : (X : R⟦X⟧) ^ N ∣ (∏ i ∈ s, f i) - 1 := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show f a * (∏ i ∈ s, f i) - 1 =
      (f a - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Euler infinite product for $k$-regular partitions (`HasProd` form)**: for $k \ge 1$ over any
topological commutative ring $R$,
$\prod_{m = 0}^\infty (1 - X^{k(m + 1)})(1 - X^{m + 1})^{-1} = \sum_{n = 0}^\infty p_k(n)\,X^n$. -/
theorem hasProd_regularPartitionSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 1 ≤ k) :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (k * (m + 1))) *
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (regularPartitionSeries R k) := by
  let g : ℕ → R⟦X⟧ := fun m ↦ (1 - (X : R⟦X⟧) ^ (k * (m + 1))) *
    (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := g) Finset.range fun n m hm ↦ by
    rw [Finset.mem_range] at hm
    have hle2 := (by omega : n + 1 ≤ 1 * (m + 1)).trans (Nat.mul_le_mul_right (m + 1) hk)
    have hdvd_u : (X : R⟦X⟧) ^ (n + 1) ∣ (1 - (X : R⟦X⟧) ^ (k * (m + 1))) - 1 := by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ hle2)
    have hv := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (m + 1) m.succ_ne_zero 1
    rw [zpow_one] at hv
    have hdvd_v := (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ m + 1)).trans hv
    have hid : g m - 1 = ((1 - (X : R⟦X⟧) ^ (k * (m + 1))) - 1) *
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) +
        ((((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) - 1) := by
      change (1 - (X : R⟦X⟧) ^ (k * (m + 1))) * _ - 1 = _; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_left hdvd_u _) hdvd_v
  have heq : (PowerSeries.mk fun n ↦ coeff n (∏ m ∈ Finset.range n, g m)) =
      regularPartitionSeries R k := by
    ext n; rw [coeff_mk, regularPartitionSeries_eq_weightedPartitionSeries,
      coeff_weightedPartitionSeries_eq_coeff_prod (regularWeight k) le_rfl]
    let S := (Finset.range n).filter fun m ↦ k * (m + 1) ≤ n
    let S' := (Finset.range n).filter fun m ↦ ¬ k * (m + 1) ≤ n
    let T := (Finset.range n).filter fun j ↦ k ∣ j + 1
    have hsplit_num : (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) =
        (∏ m ∈ S', (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) *
          (∏ m ∈ S, (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) := by
      rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hbij : (∏ m ∈ S, (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) =
        ∏ j ∈ T, ((oneSubXPowUnit R (j + 1) j.succ_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) := by
      refine Finset.prod_bij (fun m _ ↦ k * (m + 1) - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [S, T, Finset.mem_filter, Finset.mem_range] at hm ⊢
        have hpos : 1 ≤ k * (m + 1) := Nat.mul_pos hk (Nat.succ_pos m)
        exact ⟨by omega, by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right k (m + 1)⟩
      · intro m₁ _ m₂ _ h
        have hp₁ : 1 ≤ k * (m₁ + 1) := Nat.mul_pos hk (Nat.succ_pos m₁)
        have hp₂ : 1 ≤ k * (m₂ + 1) := Nat.mul_pos hk (Nat.succ_pos m₂)
        have hsucc := Nat.eq_of_mul_eq_mul_left hk (by omega : k * (m₁ + 1) = k * (m₂ + 1)); omega
      · intro j hj; simp only [S, T, Finset.mem_filter, Finset.mem_range] at hj ⊢
        obtain ⟨q, hq⟩ := hj.2
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq
        have hle : q ≤ k * q := Nat.le_mul_of_pos_left q hk
        exact ⟨q - 1, ⟨by omega, by rw [Nat.sub_add_cancel hq_pos, ← hq]; omega⟩,
          by rw [Nat.sub_add_cancel hq_pos, ← hq]; omega⟩
      · intro m _; rw [val_oneSubXPowUnit, Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos m))]
    have hcancel : (∏ m ∈ S, (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) *
        (∏ j ∈ Finset.range n, (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
        ∏ j ∈ Finset.range n,
          (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^ regularWeight k (j + 1) : R⟦X⟧ˣ) :
            R⟦X⟧) := by
      rw [hbij, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j ↦ k ∣ j + 1)
        (fun j ↦ (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)), ← mul_assoc]
      have hT_one : (∏ j ∈ T, ((oneSubXPowUnit R (j + 1) j.succ_ne_zero : R⟦X⟧ˣ) : R⟦X⟧)) *
          (∏ j ∈ T, (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦ Units.mul_inv _
      rw [hT_one, one_mul,
        ← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j ↦ k ∣ j + 1)
          (fun j ↦ (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^
            regularWeight k (j + 1) : R⟦X⟧ˣ) : R⟦X⟧))]
      have hT_wt : (∏ j ∈ T, (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^
          regularWeight k (j + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [regularWeight_of_dvd (Finset.mem_filter.mp hj).2, pow_zero, Units.val_one]
      rw [hT_wt, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [regularWeight_of_not_dvd (Finset.mem_filter.mp hj).2, pow_one]
    have hprod_eq : (∏ m ∈ Finset.range n, g m) = (∏ m ∈ S', (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) *
        (∏ j ∈ Finset.range n,
          (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^ regularWeight k (j + 1) : R⟦X⟧ˣ) :
            R⟦X⟧)) := by
      change (∏ m ∈ Finset.range n, (1 - (X : R⟦X⟧) ^ (k * (m + 1))) *
        (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) = _
      rw [Finset.prod_mul_distrib, hsplit_num, mul_assoc, hcancel]
    rw [hprod_eq]
    have hQ_dvd : (X : R⟦X⟧) ^ (n + 1) ∣ (∏ m ∈ S', (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) - 1 :=
      X_pow_dvd_prod_sub_one S' _ (n + 1) fun m hm ↦ by
        have hgt : ¬ k * (m + 1) ≤ n := (Finset.mem_filter.mp hm).2
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
    have hdiff : (X : R⟦X⟧) ^ (n + 1) ∣ (∏ m ∈ S', (1 - (X : R⟦X⟧) ^ (k * (m + 1)))) *
        (∏ j ∈ Finset.range n,
          (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^ regularWeight k (j + 1) : R⟦X⟧ˣ) :
            R⟦X⟧)) -
        (∏ j ∈ Finset.range n,
          (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^ regularWeight k (j + 1) : R⟦X⟧ˣ) :
            R⟦X⟧)) := by rw [← sub_one_mul]; exact dvd_mul_of_dvd_left hQ_dvd _
    exact sub_eq_zero.mp
      (by simpa only [map_sub] using X_pow_dvd_iff.mp hdiff n (Nat.lt_succ_self n))
  rwa [heq] at hprod

/-- **Euler infinite product for $k$-regular partitions (`tprod` form)** over any `T2Space R` and
$k \ge 1$. -/
theorem regularPartitionSeries_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    regularPartitionSeries R k = ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (k * (m + 1))) *
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_regularPartitionSeries hk).tprod_eq.symm

/-- **Odd-parts Euler product at $k = 2$ (`HasProd` form)**:
$\prod_{m = 0}^\infty (1 - X^{2m + 1})^{-1} = \sum_{n = 0}^\infty p_2(n)\,X^n$. -/
theorem hasProd_regularPartitionSeries_two {R : Type*} [CommRing R] [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (regularPartitionSeries R 2) := by
  let h : ℕ → R⟦X⟧ := fun m ↦ (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (g := h) Finset.range fun n m hm ↦ by
    rw [Finset.mem_range] at hm
    have hv := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (2 * m + 1) (by omega) 1
    rw [zpow_one] at hv; exact (pow_dvd_pow _ (by omega : n + 1 ≤ 2 * m + 1)).trans hv
  have heq : (PowerSeries.mk fun n ↦ coeff n (∏ m ∈ Finset.range n, h m)) =
      regularPartitionSeries R 2 := by
    ext n; rw [coeff_mk, regularPartitionSeries_eq_weightedPartitionSeries,
      coeff_weightedPartitionSeries_eq_coeff_prod (regularWeight 2) le_rfl]
    let S₂ := (Finset.range n).filter fun m ↦ 2 * m + 1 ≤ n
    have hcut : coeff n (∏ m ∈ Finset.range n, h m) = coeff n (∏ m ∈ S₂, h m) :=
      coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.filter_subset _ _) fun m hm ↦ by
        have hnot : m ∉ S₂ := (Finset.mem_sdiff.mp hm).2
        have hmem : m ∈ Finset.range n := (Finset.mem_sdiff.mp hm).1
        have hgt : ¬ 2 * m + 1 ≤ n := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hmem, hle⟩)
        have hv := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (2 * m + 1) (by omega) 1
        rw [zpow_one] at hv; exact (pow_dvd_pow _ (by omega : n + 1 ≤ 2 * m + 1)).trans hv
    rw [hcut]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j ↦ 2 ∣ j + 1)
      (fun j ↦ (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^
        regularWeight 2 (j + 1) : R⟦X⟧ˣ) : R⟦X⟧))]
    have heven : (∏ j ∈ (Finset.range n).filter (fun j ↦ 2 ∣ j + 1),
        (((oneSubXPowUnit R (j + 1) j.succ_ne_zero)⁻¹ ^
          regularWeight 2 (j + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [regularWeight_of_dvd (Finset.mem_filter.mp hj).2, pow_zero, Units.val_one]
    rw [heven, one_mul]
    refine Finset.prod_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ hmul; omega
    · intro j hj; simp only [S₂, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨j / 2, ⟨by omega, by omega⟩, by omega⟩
    · intro m _; rw [regularWeight_of_not_dvd (by omega : ¬ 2 ∣ 2 * m + 1), pow_one]
  rwa [heq] at hprod

/-- **Odd-parts Euler product at $k = 2$ (`tprod` form)** over any `T2Space R`. -/
theorem regularPartitionSeries_two_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    regularPartitionSeries R 2 =
      ∏' m : ℕ, (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  hasProd_regularPartitionSeries_two.tprod_eq.symm
/-- Infinite-product identity $\prod_{n=1}^\infty \frac{1 - X^{2n}}{1 - X^n} =
\prod_{n=1}^\infty (1 - X^{2n - 1})^{-1}$ over any `T2Space R`. -/
theorem tprod_regularPartitionSeries_two_eq_tprod_odd {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' m : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (m + 1))) *
      (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
      ∏' m : ℕ, (((oneSubXPowUnit R (2 * m + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← regularPartitionSeries_eq_tprod (by decide : 1 ≤ 2), regularPartitionSeries_two_eq_tprod]

end GeneratingSeries

/-- The **$k$-regular divisor-sum difference**
$g_k(n) := \sigma(n) - \mathbf{1}_{k \mid n}\,k\,\sigma(n / k)$. -/
def regularDivisorSum (k n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 n - if k ∣ n then k * ArithmeticFunction.sigma 1 (n / k) else 0
/-- Definitional unfolding of `regularDivisorSum`. -/
theorem regularDivisorSum_def (k n : ℕ) :
    regularDivisorSum k n =
      ArithmeticFunction.sigma 1 n -
        if k ∣ n then k * ArithmeticFunction.sigma 1 (n / k) else 0 := by rfl
@[simp, grind =] theorem regularDivisorSum_zero (k : ℕ) : regularDivisorSum k 0 = 0 := by
  simp [regularDivisorSum_def]
/-- For $k \ge 2$, `regularDivisorSum k 1 = 1`. -/
theorem regularDivisorSum_one {k : ℕ} (hk : 2 ≤ k) : regularDivisorSum k 1 = 1 := by
  rw [regularDivisorSum_def, ite_eq_right (Nat.not_dvd_of_pos_of_lt zero_lt_one (by omega)),
    Nat.sub_zero, ArithmeticFunction.sigma_one_apply]; simp

private lemma sum_divisors_filter_dvd {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ d ∈ n.divisors with k ∣ d, d) =
      if k ∣ n then k * ArithmeticFunction.sigma 1 (n / k) else 0 := by
  by_cases hdvd : k ∣ n
  · rw [ite_eq_left hdvd, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun q _ ↦ k * q) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro q hq; rw [Nat.mem_divisors] at hq; rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, fun hn0 ↦ by subst hn0; simp at hq⟩, dvd_mul_right k q⟩
      obtain ⟨r, hr⟩ := hq.1; exact ⟨r, by rw [← Nat.mul_div_cancel' hdvd, hr, mul_assoc]⟩
    · exact fun _ _ _ _ hmul ↦ Nat.eq_of_mul_eq_mul_left hk hmul
    · intro d hd; rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdn, hn0⟩, ⟨q, rfl⟩⟩ := hd
      refine ⟨q, Nat.mem_divisors.mpr ⟨?_, fun hnk ↦ hn0 ?_⟩, rfl⟩
      · rw [← Nat.mul_div_cancel' hdvd] at hdn
        exact (mul_dvd_mul_iff_left (by omega : k ≠ 0)).mp hdn
      · rw [← Nat.mul_div_cancel' hdvd, hnk, mul_zero]
  · rw [ite_eq_right hdvd]; refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hd; exact absurd (hd.2.trans hd.1.1) hdvd

/-- Whenever $1 \le k$ and $k \mid n$, $k\,\sigma(n / k) \le \sigma(n)$. -/
theorem mul_sigma_div_le_sigma {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hdvd : k ∣ n) :
    k * ArithmeticFunction.sigma 1 (n / k) ≤ ArithmeticFunction.sigma 1 n := by
  have h := sum_divisors_filter_dvd hk n; rw [ite_eq_left hdvd] at h
  rw [← h, ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
/-- Integer-cast difference formula for `regularDivisorSum k n` when $1 \le k$. -/
theorem intCast_regularDivisorSum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (regularDivisorSum k n : ℤ) =
      (ArithmeticFunction.sigma 1 n : ℤ) -
        if k ∣ n then (k : ℤ) * (ArithmeticFunction.sigma 1 (n / k) : ℤ) else 0 := by
  rw [regularDivisorSum_def]; by_cases hdvd : k ∣ n
  · rw [ite_eq_left hdvd, ite_eq_left hdvd, Nat.cast_sub (mul_sigma_div_le_sigma hk hdvd),
      Nat.cast_mul]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, Nat.sub_zero, sub_zero]
/-- Real-cast difference formula for `regularDivisorSum k n` when $1 \le k$. -/
theorem realCast_regularDivisorSum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (regularDivisorSum k n : ℝ) =
      (ArithmeticFunction.sigma 1 n : ℝ) -
        if k ∣ n then (k : ℝ) * (ArithmeticFunction.sigma 1 (n / k) : ℝ) else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (intCast_regularDivisorSum hk n)
  simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast (R := ℝ)),
    Int.cast_zero] using h
/-- For $1 \le k$, $g_k(n) = \sum_{d \mid n,\, k \nmid d} d$. -/
theorem regularDivisorSum_eq_sum_filter {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    regularDivisorSum k n = ∑ d ∈ n.divisors with ¬ k ∣ d, d := by
  rw [regularDivisorSum_def, ← sum_divisors_filter_dvd hk n, ArithmeticFunction.sigma_one_apply,
    ← Finset.sum_filter_add_sum_filter_not n.divisors (k ∣ ·), Nat.add_sub_cancel_left]
/-- For $1 \le k$, `regularDivisorSum k n` equals `weightedDivisorSum (regularWeight k) n`. -/
theorem regularDivisorSum_eq_weightedDivisorSum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    regularDivisorSum k n = Combinatorics.weightedDivisorSum (regularWeight k) n := by
  rw [regularDivisorSum_eq_sum_filter hk, Combinatorics.weightedDivisorSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [regularWeight_def]; split_ifs <;> simp
/-- For $k \ge 2$ and $n \ge 1$, $1 \le g_k(n)$. -/
theorem one_le_regularDivisorSum {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    1 ≤ regularDivisorSum k n := by
  rw [regularDivisorSum_eq_sum_filter (by omega)]
  exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega),
      Nat.not_dvd_of_pos_of_lt zero_lt_one (by omega)⟩)
/-- Upper bound $g_k(n) \le \sigma(n)$ for all $k, n \in \mathbb{N}$. -/
theorem regularDivisorSum_le_sigma (k n : ℕ) :
    regularDivisorSum k n ≤ ArithmeticFunction.sigma 1 n := Nat.sub_le _ _
/-- When $k \nmid n$, $g_k(n) = \sigma(n)$. -/
theorem regularDivisorSum_of_not_dvd {k n : ℕ} (h : ¬ k ∣ n) :
    regularDivisorSum k n = ArithmeticFunction.sigma 1 n := by
  rw [regularDivisorSum_def, ite_eq_right h, Nat.sub_zero]
/-- When $n \ge 2$ and $k \nmid n$, $n + 1 \le g_k(n)$. -/
theorem add_one_le_regularDivisorSum_of_not_dvd {k n : ℕ} (hn : 2 ≤ n) (h : ¬ k ∣ n) :
    n + 1 ≤ regularDivisorSum k n := by
  rw [regularDivisorSum_of_not_dvd h, ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rw [Finset.mem_singleton.mp hd']; exact Nat.mem_divisors_self n (by omega)
  calc n + 1 = ∑ d ∈ ({1, n} : Finset ℕ), d := by
        rw [Finset.sum_pair (by omega : 1 ≠ n), add_comm]
    _ ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub
/-- When $k \nmid n$, $n \le g_k(n)$. -/
theorem le_regularDivisorSum_of_not_dvd {k n : ℕ} (h : ¬ k ∣ n) :
    n ≤ regularDivisorSum k n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Nat.zero_le _
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [regularDivisorSum_of_not_dvd h, ArithmeticFunction.sigma_one_apply]; simp
    · exact (Nat.le_succ n).trans (add_one_le_regularDivisorSum_of_not_dvd (by omega) h)

/-- **Exponential generating function for $k$-regular partitions** ($k \ge 1$):
$\sum_{n = 0}^\infty p_k(n)\,X^n = \exp(\sum_{n = 1}^\infty g_k(n)\,X^n / n)$. -/
theorem regularPartitionSeries_eq_exp_subst (A : Type*) [CommRing A] [Algebra ℚ A]
    {k : ℕ} (hk : 1 ≤ k) :
    regularPartitionSeries A k =
      PowerSeries.subst
        (PowerSeries.mk fun n ↦
          if n = 0 then (0 : A) else (n : ℚ)⁻¹ • (regularDivisorSum k n : A))
        (PowerSeries.exp A) := by
  rw [regularPartitionSeries_eq_weightedPartitionSeries,
    PowerSeries.weightedPartitionSeries_eq_plethysticExp, PowerSeries.plethysticExp_def,
    PowerSeries.divisorTransform_mk_natCast]
  refine congrArg (fun f ↦ PowerSeries.subst f (PowerSeries.exp A)) ?_
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, regularDivisorSum_eq_weightedDivisorSum hk n]
/-- Formal logarithm of `regularPartitionSeries A k` ($k \ge 1$). -/
theorem logOf_regularPartitionSeries (A : Type*) [CommRing A] [Algebra ℚ A]
    {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.logOf (regularPartitionSeries A k) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (regularDivisorSum k n : A) := by
  rw [regularPartitionSeries_eq_weightedPartitionSeries, PowerSeries.logOf_weightedPartitionSeries]
  ext n; simp [regularDivisorSum_eq_weightedDivisorSum hk n]
/-- Coefficient formula for `logOf (regularPartitionSeries A k)` at $n \neq 0$ ($k \ge 1$). -/
theorem coeff_logOf_regularPartitionSeries (A : Type*) [CommRing A] [Algebra ℚ A]
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (PowerSeries.logOf (regularPartitionSeries A k)) =
      algebraMap ℚ A ((regularDivisorSum k n : ℚ) / (n : ℚ)) := by
  rw [regularPartitionSeries_eq_weightedPartitionSeries,
    PowerSeries.coeff_logOf_weightedPartitionSeries A (regularWeight k) hn,
    regularDivisorSum_eq_weightedDivisorSum hk n]
/-- **Euler's recurrence for $k$-regular partitions**: for $k \ge 1$,
$n\,p_k(n) = \sum_{\ell = 1}^n g_k(\ell)\,p_k(n - \ell)$. -/
theorem mul_regularCount_eq_sum_Icc {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    n * regularCount k n =
      ∑ l ∈ Finset.Icc 1 n, regularDivisorSum k l * regularCount k (n - l) := by
  simp_rw [regularCount_eq_weightedPartitionCount]
  rw [Combinatorics.mul_weightedPartitionCount_eq_sum_Icc]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [regularDivisorSum_eq_weightedDivisorSum hk l]

/-! ### Explicit Bessenrodt--Ono exception tables and thresholds -/

/-- Explicit Bessenrodt--Ono equality exception table for ordinary partitions:
$\{(2, 6), (2, 7), (3, 4)\}$. -/
def partitionEqTable : Set (ℕ × ℕ) := {(2, 6), (2, 7), (3, 4)}
/-- Definitional unfolding of `partitionEqTable`. -/
theorem partitionEqTable_def : partitionEqTable = {(2, 6), (2, 7), (3, 4)} := by rfl
@[simp, grind =] theorem mem_partitionEqTable {p : ℕ × ℕ} :
    p ∈ partitionEqTable ↔ p = (2, 6) ∨ p = (2, 7) ∨ p = (3, 4) := by simp [partitionEqTable_def]

/-- Explicit Bessenrodt--Ono strict-reverse exception table for ordinary partitions:
$\{(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)\}$. -/
def partitionLtTable : Set (ℕ × ℕ) := {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)}
/-- Definitional unfolding of `partitionLtTable`. -/
theorem partitionLtTable_def :
    partitionLtTable = {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)} := by rfl
@[simp, grind =] theorem mem_partitionLtTable {p : ℕ × ℕ} :
    p ∈ partitionLtTable ↔
      p = (2, 2) ∨ p = (2, 3) ∨ p = (2, 4) ∨ p = (2, 5) ∨ p = (3, 3) ∨ p = (3, 5) := by
  simp [partitionLtTable_def]

/-- Explicit equality exception set catalog $E_k^{\mathrm{tab}}$ for $k$-regular partitions
(explicit finite sets for $2 \le k \le 9$, `partitionEqTable` for $k \ge 10$, and $\emptyset$ for
$k < 2$). -/
def regularEqTable : ℕ → Set (ℕ × ℕ)
  | 0 => ∅
  | 1 => ∅
  | 2 =>
    {(3, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 15), (4, 16), (4, 17), (5, 6), (5, 7), (5, 8)}
  | 3 => {(2, 2), (3, 10)}
  | 4 => {(2, 2), (2, 3), (2, 5), (3, 3), (3, 4), (4, 4)}
  | 5 => {(2, 3), (2, 4)}
  | 6 => {(2, 4), (2, 5), (2, 6)}
  | 7 => {(2, 5), (2, 7), (3, 5)}
  | 8 => {(3, 4), (3, 5)}
  | 9 => {(2, 6), (3, 4)}
  | _ + 10 => partitionEqTable
@[simp, grind =] theorem regularEqTable_zero : regularEqTable 0 = ∅ := by rfl
@[simp, grind =] theorem regularEqTable_one : regularEqTable 1 = ∅ := by rfl
@[simp, grind =] theorem regularEqTable_two :
    regularEqTable 2 =
      {(3, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 15), (4, 16), (4, 17), (5, 6), (5, 7),
        (5, 8)} := by rfl
@[simp, grind =] theorem regularEqTable_three : regularEqTable 3 = {(2, 2), (3, 10)} := by rfl
@[simp, grind =] theorem regularEqTable_four :
    regularEqTable 4 = {(2, 2), (2, 3), (2, 5), (3, 3), (3, 4), (4, 4)} := by rfl
@[simp, grind =] theorem regularEqTable_five : regularEqTable 5 = {(2, 3), (2, 4)} := by rfl
@[simp, grind =] theorem regularEqTable_six :
    regularEqTable 6 = {(2, 4), (2, 5), (2, 6)} := by rfl
@[simp, grind =] theorem regularEqTable_seven :
    regularEqTable 7 = {(2, 5), (2, 7), (3, 5)} := by rfl
@[simp, grind =] theorem regularEqTable_eight : regularEqTable 8 = {(3, 4), (3, 5)} := by rfl
@[simp, grind =] theorem regularEqTable_nine : regularEqTable 9 = {(2, 6), (3, 4)} := by rfl
/-- At `k = 10`, `regularEqTable 10 = partitionEqTable`. -/
theorem regularEqTable_ten : regularEqTable 10 = partitionEqTable := by rfl
/-- For every $k \ge 10$, `regularEqTable k = partitionEqTable`. -/
@[simp, grind =] theorem regularEqTable_of_ge_ten {k : ℕ} (hk : 10 ≤ k) :
    regularEqTable k = partitionEqTable := by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Explicit strict-reverse exception set catalog $F_k^{\mathrm{tab}}$ for $k$-regular partitions
(explicit sets for $2 \le k \le 9$, `partitionLtTable` for $k \ge 10$, and $\emptyset$ for
$k < 2$). -/
def regularLtTable : ℕ → Set (ℕ × ℕ)
  | 0 => ∅
  | 1 => ∅
  | 2 =>
    {p : ℕ × ℕ | p.1 = 2 ∧ 2 ≤ p.2} ∪
      {(3, 4), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12),
        (4, 13), (4, 14), (5, 5)}
  | 3 => {(2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (3, 13)}
  | 4 => {(2, 4)}
  | 5 => {(2, 2), (2, 5), (3, 3), (3, 5)}
  | 6 => {(2, 2), (2, 3), (3, 3)}
  | 7 => {(2, 2), (2, 3), (2, 4), (3, 3)}
  | 8 => {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)}
  | 9 => {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)}
  | _ + 10 => partitionLtTable
@[simp, grind =] theorem regularLtTable_zero : regularLtTable 0 = ∅ := by rfl
@[simp, grind =] theorem regularLtTable_one : regularLtTable 1 = ∅ := by rfl
@[simp, grind =] theorem regularLtTable_two :
    regularLtTable 2 =
      {p : ℕ × ℕ | p.1 = 2 ∧ 2 ≤ p.2} ∪
        {(3, 4), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12),
          (4, 13), (4, 14), (5, 5)} := by rfl
@[simp, grind =] theorem regularLtTable_three :
    regularLtTable 3 =
      {(2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (3, 13)} := by rfl
@[simp, grind =] theorem regularLtTable_four : regularLtTable 4 = {(2, 4)} := by rfl
@[simp, grind =] theorem regularLtTable_five :
    regularLtTable 5 = {(2, 2), (2, 5), (3, 3), (3, 5)} := by rfl
@[simp, grind =] theorem regularLtTable_six :
    regularLtTable 6 = {(2, 2), (2, 3), (3, 3)} := by rfl
@[simp, grind =] theorem regularLtTable_seven :
    regularLtTable 7 = {(2, 2), (2, 3), (2, 4), (3, 3)} := by rfl
@[simp, grind =] theorem regularLtTable_eight :
    regularLtTable 8 = {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)} := by rfl
@[simp, grind =] theorem regularLtTable_nine :
    regularLtTable 9 = {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)} := by rfl
/-- At `k = 9`, `regularLtTable 9` already coincides with `partitionLtTable`. -/
theorem regularLtTable_nine_eq_partitionLtTable : regularLtTable 9 = partitionLtTable := by rfl
/-- At `k = 10`, `regularLtTable 10 = partitionLtTable`. -/
theorem regularLtTable_ten : regularLtTable 10 = partitionLtTable := by rfl
/-- For every $k \ge 10$, `regularLtTable k = partitionLtTable`. -/
@[simp, grind =] theorem regularLtTable_of_ge_ten {k : ℕ} (hk : 10 ≤ k) :
    regularLtTable k = partitionLtTable := by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Beckwith--Bessenrodt lower part-size threshold $n_k$ ($3$ at $k = 2$, $2$ otherwise). -/
def beckwithBessenrodtN (k : ℕ) : ℕ := if k = 2 then 3 else 2
/-- Definitional unfolding of `beckwithBessenrodtN`. -/
theorem beckwithBessenrodtN_def (k : ℕ) : beckwithBessenrodtN k = if k = 2 then 3 else 2 := by rfl
@[simp, grind =] theorem beckwithBessenrodtN_two : beckwithBessenrodtN 2 = 3 := by rfl
@[simp, grind =] theorem beckwithBessenrodtN_three : beckwithBessenrodtN 3 = 2 := by rfl
@[simp, grind =] theorem beckwithBessenrodtN_four : beckwithBessenrodtN 4 = 2 := by rfl
@[simp, grind =] theorem beckwithBessenrodtN_five : beckwithBessenrodtN 5 = 2 := by rfl
@[simp, grind =] theorem beckwithBessenrodtN_six : beckwithBessenrodtN 6 = 2 := by rfl
/-- For every $k \neq 2$, `beckwithBessenrodtN k = 2`. -/
theorem beckwithBessenrodtN_of_ne_two {k : ℕ} (hk : k ≠ 2) : beckwithBessenrodtN k = 2 :=
  ite_eq_right hk

/-- Beckwith--Bessenrodt sum threshold $m_k$ ($22$ at $k = 2$, $17$ at $k = 3$, $9$ otherwise). -/
def beckwithBessenrodtM (k : ℕ) : ℕ := match k with | 2 => 22 | 3 => 17 | _ => 9
/-- Definitional unfolding of `beckwithBessenrodtM`. -/
theorem beckwithBessenrodtM_def (k : ℕ) :
    beckwithBessenrodtM k = match k with | 2 => 22 | 3 => 17 | _ => 9 := by rfl
@[simp, grind =] theorem beckwithBessenrodtM_two : beckwithBessenrodtM 2 = 22 := by rfl
@[simp, grind =] theorem beckwithBessenrodtM_three : beckwithBessenrodtM 3 = 17 := by rfl
@[simp, grind =] theorem beckwithBessenrodtM_four : beckwithBessenrodtM 4 = 9 := by rfl
@[simp, grind =] theorem beckwithBessenrodtM_five : beckwithBessenrodtM 5 = 9 := by rfl
@[simp, grind =] theorem beckwithBessenrodtM_six : beckwithBessenrodtM 6 = 9 := by rfl
/-- For every $k \ge 4$, `beckwithBessenrodtM k = 9`. -/
theorem beckwithBessenrodtM_of_ge_four {k : ℕ} (hk : 4 ≤ k) : beckwithBessenrodtM k = 9 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

end Papers.arxiv_2406_10987
