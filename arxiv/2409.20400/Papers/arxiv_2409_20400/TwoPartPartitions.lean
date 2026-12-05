module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.Defs

import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Combinatorial Two-Part Partition Theory and $U_2(1, q)$

Combinatorial theory of two-part integer partitions modulo $3$ on `Nat.Partition n` and the
combinatorial proof of the identity
$$U_2(1, q) = \sum_{n \ge 1} \frac{q^{3n}}{(1 - q^{3n})^2}.$$

## Main declarations

- `IsTwoPart`, `IsTwoPartSameModThree`,
  `IsTwoPartDiffModThree`: predicates on `p : Nat.Partition n` cutting out partitions
  with two distinct parts and multiplicities indivisible by $3$ that are congruent or incongruent
  modulo $3$.
- `twoPartSameModThreeFinset`, `twoPartSameModThreeCount`,
  `twoPartDiffModThreeFinset`, `twoPartDiffModThreeCount`: finite sets
  and enumerative counts $P_0(n)$ and $P_1(n)$.
- `twoPartMk`, `twoPartEquiv`: canonical constructor and bundled
  bijection between ordered parameter quadruples $(n_1, n_2, f_1, f_2)$ with $n_1 > n_2 > 0$,
  $f_1, f_2 > 0$, $f_1 n_1 + f_2 n_2 = n$ and `{p : Nat.Partition n // IsTwoPart p}`.
- `twoPartModThreeInj`, `twoPartModThreeRev`,
  `twoPartModThreeInj_injective`: explicit combinatorial injection
  $n_1^{f_1} n_2^{f_2} \mapsto (n_1 + n_2)^{f_1} n_2^{f_2 - f_1}$ ($f_1 < f_2$) from $P_1(n)$ into
  $P_0(n)$ and its left inverse $m_1^{g_1} m_2^{g_2} \mapsto (m_1 - m_2)^{g_1} m_2^{g_1 + g_2}$.
- `mem_sdiff_image_twoPartModThreeInj_iff`,
  `twoPartModThreeInj_bijective_of_not_dvd`,
  `twoPartExceptionalEquivDivisorChoice`,
  `twoPartSameModThreeCount_sub_diff`: characterization of unassigned $P_0(n)$
  partitions as $(2d)^{f_1} d^{f_2}$, bijectivity for $3 \nmid n$, divisor-choice bijection of
  cardinality $\sigma_1(\nu)$ for $n = 3\nu$, and the closed form for $P_0(n) - P_1(n)$.
- `twoPartDiffModThreeCount_nine`, `twoPartSameModThreeCount_nine`,
  `twoPartSameModThreeCount_sub_diff_nine`: concrete benchmark evaluations at
  $n = 9$ ($P_1(9) = 4$, $P_0(9) = 8$, $P_0(9) - P_1(9) = 4 = \sigma_1(3)$).
- `macMahonFactorSeries_one_eq_mk`,
  `macMahonCoeff_one_two_eq_twoPartCount_sub`, `macMahonCoeff_one_two`,
  `macMahonPowerSeries_one_two`,
  `hasSum_twoPartSameModThreeCount_sub_diff`, `macMahonSeries_one_two`:
  modulo-$3$ formal expansion of $Q_m(1, X)$, combinatorial evaluation of $\mathrm{MO}(1, 2; n)$,
  and analytic generating-series proof of $U_2(1, q) = \sum_{m \ge 1} q^{3m} / (1 - q^{3m})^2$ on
  $\|q\| < 1$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Introduction (`\label{ThmU2(1,q)}`, lines 116–120) and Section 4
    (lines 275–279, 306–308): `macMahonCoeff_one_two`,
    `macMahonPowerSeries_one_two`,
    `hasSum_twoPartSameModThreeCount_sub_diff`, `macMahonSeries_one_two`,
    `macMahonUpper_one_two`.
  - Section 4 definitions (lines 281–296): `IsTwoPart`,
    `IsTwoPartSameModThree`, `IsTwoPartDiffModThree`,
    `twoPartSameModThreeFinset`, `twoPartSameModThreeCount`,
    `twoPartDiffModThreeFinset`, `twoPartDiffModThreeCount`,
    `twoPartMk`, `twoPartEquiv`.
  - Section 4 combinatorial proof (`\label{PoP1}`, lines 299–349):
    `twoPartModThreeInj`, `twoPartModThreeRev`,
    `twoPartModThreeInj_injective`,
    `mem_sdiff_image_twoPartModThreeInj_iff`,
    `twoPartModThreeInj_bijective_of_not_dvd`,
    `twoPartExceptionalEquivDivisorChoice`,
    `twoPartSameModThreeCount_sub_diff`.
  - Section 4 benchmark example (lines 351–358): `twoPartDiffModThreeCount_nine`,
    `twoPartSameModThreeCount_nine`,
    `twoPartSameModThreeCount_sub_diff_nine`,
    `twoPartModThreeInj_nine_examples`.

## Formalization Notes

None in the theorem statements of Section 1 or Section 4 (prose typos in the proof body of
Section 4 write $P_2$ for $P_0$ on lines 312 and 317, $f_1 \not\equiv f_2 \pmod{3}$ for
$f_1 \equiv f_2 \pmod{3}$ on line 325, and $P_0$ for $P_1$ on line 327).
-/

public section

open UpperHalfPlane hiding I

namespace Papers.arxiv_2409_20400

open Nat.Partition ModularForm

section PredicatesAndCounts

/-- A partition `p : Nat.Partition n` has two distinct parts if `p.parts.toFinset.card = 2`. -/
def IsTwoPart {n : ℕ} (p : Nat.Partition n) : Prop := p.parts.toFinset.card = 2

/-- Explicit definition of `IsTwoPart`. -/
theorem isTwoPart_def {n : ℕ} (p : Nat.Partition n) :
    IsTwoPart p = (p.parts.toFinset.card = 2) := (rfl)

@[simp, grind =] theorem isTwoPart_iff {n : ℕ} {p : Nat.Partition n} :
    IsTwoPart p ↔ p.parts.toFinset.card = 2 := Iff.rfl

/-- Decidability of `IsTwoPart`. -/
instance instDecidablePredIsTwoPart (n : ℕ) : DecidablePred (IsTwoPart (n := n)) :=
  fun p ↦ inferInstanceAs (Decidable (p.parts.toFinset.card = 2))

/-- A partition `p : Nat.Partition n` belongs to the $P_0(n)$ class if it has two distinct parts,
neither multiplicity is divisible by $3$, and the two multiplicities are congruent modulo $3$. -/
def IsTwoPartSameModThree {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.toFinset.card = 2 ∧ (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
    (∀ x ∈ p.parts.toFinset, ∀ y ∈ p.parts.toFinset, p.parts.count x % 3 = p.parts.count y % 3)

/-- Explicit definition of `IsTwoPartSameModThree`. -/
theorem isTwoPartSameModThree_def {n : ℕ} (p : Nat.Partition n) :
    IsTwoPartSameModThree p = (p.parts.toFinset.card = 2 ∧
      (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
      (∀ x ∈ p.parts.toFinset, ∀ y ∈ p.parts.toFinset,
        p.parts.count x % 3 = p.parts.count y % 3)) := (rfl)

@[simp, grind =] theorem isTwoPartSameModThree_iff {n : ℕ} {p : Nat.Partition n} :
    IsTwoPartSameModThree p ↔ p.parts.toFinset.card = 2 ∧
      (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
      (∀ x ∈ p.parts.toFinset, ∀ y ∈ p.parts.toFinset,
        p.parts.count x % 3 = p.parts.count y % 3) := Iff.rfl

/-- Decidability of `IsTwoPartSameModThree`. -/
instance instDecidablePredIsTwoPartSameModThree (n : ℕ) :
    DecidablePred (IsTwoPartSameModThree (n := n)) :=
  fun p ↦ by rw [isTwoPartSameModThree_iff]; infer_instance

/-- Every partition satisfying `IsTwoPartSameModThree` has two distinct parts. -/
theorem IsTwoPartSameModThree.isTwoPart {n : ℕ} {p : Nat.Partition n}
    (hp : IsTwoPartSameModThree p) : IsTwoPart p := hp.1

/-- A partition `p : Nat.Partition n` belongs to the $P_1(n)$ class if it has two distinct parts,
neither multiplicity is divisible by $3$, and the two multiplicities are incongruent modulo $3$. -/
def IsTwoPartDiffModThree {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.toFinset.card = 2 ∧ (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
    (∃ x ∈ p.parts.toFinset, ∃ y ∈ p.parts.toFinset, p.parts.count x % 3 ≠ p.parts.count y % 3)

/-- Explicit definition of `IsTwoPartDiffModThree`. -/
theorem isTwoPartDiffModThree_def {n : ℕ} (p : Nat.Partition n) :
    IsTwoPartDiffModThree p = (p.parts.toFinset.card = 2 ∧
      (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
      (∃ x ∈ p.parts.toFinset, ∃ y ∈ p.parts.toFinset,
        p.parts.count x % 3 ≠ p.parts.count y % 3)) := (rfl)

@[simp, grind =] theorem isTwoPartDiffModThree_iff {n : ℕ} {p : Nat.Partition n} :
    IsTwoPartDiffModThree p ↔ p.parts.toFinset.card = 2 ∧
      (∀ x ∈ p.parts.toFinset, ¬ 3 ∣ p.parts.count x) ∧
      (∃ x ∈ p.parts.toFinset, ∃ y ∈ p.parts.toFinset,
        p.parts.count x % 3 ≠ p.parts.count y % 3) := Iff.rfl

/-- Decidability of `IsTwoPartDiffModThree`. -/
instance instDecidablePredIsTwoPartDiffModThree (n : ℕ) :
    DecidablePred (IsTwoPartDiffModThree (n := n)) :=
  fun p ↦ by rw [isTwoPartDiffModThree_iff]; infer_instance

/-- Every partition satisfying `IsTwoPartDiffModThree` has two distinct parts. -/
theorem IsTwoPartDiffModThree.isTwoPart {n : ℕ} {p : Nat.Partition n}
    (hp : IsTwoPartDiffModThree p) : IsTwoPart p := hp.1

/-- The predicates `IsTwoPartSameModThree` and `IsTwoPartDiffModThree` are mutually exclusive. -/
theorem not_isTwoPartSameModThree_and_diff {n : ℕ} (p : Nat.Partition n) :
    ¬ (IsTwoPartSameModThree p ∧ IsTwoPartDiffModThree p) := by
  rintro ⟨⟨_, _, hsame⟩, ⟨_, _, x, hx, y, hy, hdiff⟩⟩; exact hdiff (hsame x hx y hy)

/-- The finite set of $P_0(n)$ partitions of $n$. -/
def twoPartSameModThreeFinset (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsTwoPartSameModThree

/-- Explicit definition of `twoPartSameModThreeFinset`. -/
theorem twoPartSameModThreeFinset_def (n : ℕ) :
    twoPartSameModThreeFinset n = Finset.univ.filter IsTwoPartSameModThree := (rfl)

@[simp, grind =] theorem mem_twoPartSameModThreeFinset {n : ℕ} {p : Nat.Partition n} :
    p ∈ twoPartSameModThreeFinset n ↔ IsTwoPartSameModThree p := by
  simp [twoPartSameModThreeFinset]

/-- The count $P_0(n)$ of partitions in `twoPartSameModThreeFinset n`. -/
def twoPartSameModThreeCount (n : ℕ) : ℕ := (twoPartSameModThreeFinset n).card

/-- Explicit definition of `twoPartSameModThreeCount`. -/
theorem twoPartSameModThreeCount_def (n : ℕ) :
    twoPartSameModThreeCount n = (twoPartSameModThreeFinset n).card := (rfl)

/-- The finite set of $P_1(n)$ partitions of $n$. -/
def twoPartDiffModThreeFinset (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsTwoPartDiffModThree

/-- Explicit definition of `twoPartDiffModThreeFinset`. -/
theorem twoPartDiffModThreeFinset_def (n : ℕ) :
    twoPartDiffModThreeFinset n = Finset.univ.filter IsTwoPartDiffModThree := (rfl)

@[simp, grind =] theorem mem_twoPartDiffModThreeFinset {n : ℕ} {p : Nat.Partition n} :
    p ∈ twoPartDiffModThreeFinset n ↔ IsTwoPartDiffModThree p := by
  simp [twoPartDiffModThreeFinset]

/-- The count $P_1(n)$ of partitions in `twoPartDiffModThreeFinset n`. -/
def twoPartDiffModThreeCount (n : ℕ) : ℕ := (twoPartDiffModThreeFinset n).card

/-- Explicit definition of `twoPartDiffModThreeCount`. -/
theorem twoPartDiffModThreeCount_def (n : ℕ) :
    twoPartDiffModThreeCount n = (twoPartDiffModThreeFinset n).card := (rfl)

/-- Disjointness of `twoPartSameModThreeFinset n` and `twoPartDiffModThreeFinset n`. -/
theorem disjoint_twoPartSameModThreeFinset_diff (n : ℕ) :
    Disjoint (twoPartSameModThreeFinset n) (twoPartDiffModThreeFinset n) :=
  Finset.disjoint_left.mpr fun p hs hd ↦ not_isTwoPartSameModThree_and_diff p
    ⟨mem_twoPartSameModThreeFinset.mp hs, mem_twoPartDiffModThreeFinset.mp hd⟩

private def twoPartMax {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPart p) : ℕ :=
  p.parts.toFinset.max' (Finset.card_pos.mp (by rw [hp]; decide))

private def twoPartMin {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPart p) : ℕ :=
  p.parts.toFinset.min' (Finset.card_pos.mp (by rw [hp]; decide))

private lemma twoPartMin_lt_max {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPart p) :
    0 < twoPartMin p hp ∧ twoPartMin p hp < twoPartMax p hp ∧
      p.parts.toFinset = {twoPartMax p hp, twoPartMin p hp} := by
  set hne : p.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [hp]; decide)
  have hpos : 0 < twoPartMin p hp := p.parts_pos (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne))
  have hle : twoPartMin p hp ≤ twoPartMax p hp := Finset.min'_le _ _ (Finset.max'_mem _ hne)
  have hne_mm : twoPartMin p hp ≠ twoPartMax p hp := fun heq ↦ by
    have hsub : p.parts.toFinset ⊆ {twoPartMax p hp} := fun x hx ↦
      Finset.mem_singleton.mpr (le_antisymm (Finset.le_max' _ x hx) (heq ▸ Finset.min'_le _ x hx))
    have hcard : p.parts.toFinset.card ≤ 1 := by simpa using Finset.card_le_card hsub
    rw [isTwoPart_iff.mp hp] at hcard; omega
  have hsub : {twoPartMax p hp, twoPartMin p hp} ⊆ p.parts.toFinset := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.max'_mem _ hne
    · exact Finset.mem_singleton.mp hx' ▸ Finset.min'_mem _ hne
  refine ⟨hpos, lt_of_le_of_ne hle hne_mm, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [hp, Finset.card_pair hne_mm.symm]

/-- Any two-part partition of $n$ satisfies $3 \le n$. -/
theorem three_le_of_isTwoPart {n : ℕ} {p : Nat.Partition n} (hp : IsTwoPart p) : 3 ≤ n := by
  obtain ⟨hpos, hlt, _⟩ := twoPartMin_lt_max p hp
  set hne : p.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [hp]; decide)
  have hmem₁ : twoPartMax p hp ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hmem₂ : twoPartMin p hp ∈ p.parts.erase (twoPartMax p hp) :=
    (Multiset.mem_erase_of_ne (ne_of_lt hlt)).mpr (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne))
  have hs₁ : twoPartMax p hp + (p.parts.erase (twoPartMax p hp)).sum = n := by
    simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem₁)
  have hs₂ : twoPartMin p hp + ((p.parts.erase (twoPartMax p hp)).erase (twoPartMin p hp)).sum =
      (p.parts.erase (twoPartMax p hp)).sum := by
    simpa using congrArg Multiset.sum (Multiset.cons_erase hmem₂)
  omega

/-- For $n < 3$, no partition of $n$ has two distinct parts. -/
theorem not_isTwoPart_of_lt_three {n : ℕ} (hn : n < 3) (p : Nat.Partition n) : ¬ IsTwoPart p :=
  fun hp ↦ absurd (three_le_of_isTwoPart hp) (by omega)

@[simp] theorem twoPartSameModThreeFinset_of_lt_three {n : ℕ} (hn : n < 3) :
    twoPartSameModThreeFinset n = ∅ := by
  ext p; simp only [mem_twoPartSameModThreeFinset, Finset.notMem_empty, iff_false]
  exact fun hp ↦ not_isTwoPart_of_lt_three hn p hp.isTwoPart

@[simp] theorem twoPartDiffModThreeFinset_of_lt_three {n : ℕ} (hn : n < 3) :
    twoPartDiffModThreeFinset n = ∅ := by
  ext p; simp only [mem_twoPartDiffModThreeFinset, Finset.notMem_empty, iff_false]
  exact fun hp ↦ not_isTwoPart_of_lt_three hn p hp.isTwoPart

@[simp] theorem twoPartSameModThreeCount_zero : twoPartSameModThreeCount 0 = 0 := by
  simp [twoPartSameModThreeCount]

@[simp] theorem twoPartDiffModThreeCount_zero : twoPartDiffModThreeCount 0 = 0 := by
  simp [twoPartDiffModThreeCount]

end PredicatesAndCounts

section TwoPartConstructor

/-- Construct the partition $n_1^{f_1} n_2^{f_2}$ of $n$ with parts multiset
`Multiset.replicate f₁ n₁ + Multiset.replicate f₂ n₂` from $n_1, n_2 > 0$ and
$f_1 n_1 + f_2 n_2 = n$. -/
def twoPartMk {n : ℕ} (n₁ n₂ f₁ f₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) : Nat.Partition n where
  parts := Multiset.replicate f₁ n₁ + Multiset.replicate f₂ n₂
  parts_pos hi := (Multiset.mem_add.mp hi).elim
    (fun h ↦ (Multiset.eq_of_mem_replicate h).symm ▸ hn₁)
    (fun h ↦ (Multiset.eq_of_mem_replicate h).symm ▸ hn₂)
  parts_sum := by simp [hsum]

/-- Explicit definition of `twoPartMk`. -/
theorem twoPartMk_def {n : ℕ} (n₁ n₂ f₁ f₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts =
      Multiset.replicate f₁ n₁ + Multiset.replicate f₂ n₂ := (rfl)

@[simp, grind =] theorem twoPartMk_parts {n : ℕ} (n₁ n₂ f₁ f₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts =
      Multiset.replicate f₁ n₁ + Multiset.replicate f₂ n₂ := (rfl)

/-- Swapping $(n_1, f_1)$ and $(n_2, f_2)$ leaves `twoPartMk` unchanged. -/
theorem twoPartMk_comm {n : ℕ} (n₁ n₂ f₁ f₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum = twoPartMk n₂ n₁ f₂ f₁ hn₂ hn₁ (by omega) :=
  Nat.Partition.ext (add_comm _ _)

/-- Support finset of `twoPartMk` when both multiplicities are positive. -/
theorem toFinset_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.toFinset = {n₁, n₂} := by
  ext x; simp [hf₁.ne', hf₂.ne']

/-- Multiplicity formula for `twoPartMk` when $n_1 \neq n_2$. -/
theorem count_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) (x : ℕ) :
    (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count x =
      if x = n₁ then f₁ else if x = n₂ then f₂ else 0 := by
  rw [twoPartMk_parts, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hx₁ : x = n₁
  · subst hx₁; rw [ite_eq_left rfl, ite_eq_right hne.symm, add_zero, ite_eq_left rfl]
  · by_cases hx₂ : x = n₂
    · subst hx₂
      rw [ite_eq_right hne, ite_eq_left rfl, zero_add, ite_eq_right hx₁]
    · rw [ite_eq_right (Ne.symm hx₁), ite_eq_right (Ne.symm hx₂), ite_eq_right hx₁,
        ite_eq_right hx₂]

/-- When $n_1 \neq n_2$ and $f_1, f_2 > 0$, `twoPartMk n₁ n₂ f₁ f₂` is a two-part partition. -/
theorem isTwoPart_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    IsTwoPart (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum) := by
  rw [isTwoPart_iff, toFinset_twoPartMk hn₁ hn₂ hf₁ hf₂ hsum, Finset.card_pair hne]

private lemma twoPartMax_min_twoPartMk {n m₁ m₂ g₁ g₂ : ℕ}
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hsum : g₁ * m₁ + g₂ * m₂ = n) :
    let q := twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum
    let hq := isTwoPart_twoPartMk (ne_of_gt hm) (lt_trans hm₂ hm) hm₂ hg₁ hg₂ hsum
    twoPartMax q hq = m₁ ∧ twoPartMin q hq = m₂ := by
  set q := twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum
  set hq := isTwoPart_twoPartMk (ne_of_gt hm) (lt_trans hm₂ hm) hm₂ hg₁ hg₂ hsum
  have hfin : q.parts.toFinset = {m₁, m₂} := toFinset_twoPartMk (lt_trans hm₂ hm) hm₂ hg₁ hg₂ hsum
  refine ⟨le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (Finset.le_max' _ m₁ (hfin ▸ Finset.mem_insert_self m₁ {m₂})),
    le_antisymm
      (Finset.min'_le _ m₂ (hfin ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)⟩
  · rw [hfin] at hx
    exact (Finset.mem_insert.mp hx).elim Eq.le fun hx' ↦ Finset.mem_singleton.mp hx' ▸ le_of_lt hm
  · rw [hfin] at hx
    exact (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_of_lt hm)
      fun hx' ↦ (Finset.mem_singleton.mp hx').ge

/-- Characterization of `IsTwoPartSameModThree` on `twoPartMk` for distinct parts and positive
multiplicities. -/
theorem isTwoPartSameModThree_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    IsTwoPartSameModThree (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum) ↔
      ¬ 3 ∣ f₁ ∧ ¬ 3 ∣ f₂ ∧ f₁ % 3 = f₂ % 3 := by
  have hc₁ : (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count n₁ = f₁ := by
    rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_left rfl]
  have hc₂ : (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count n₂ = f₂ := by
    rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_right hne.symm, ite_eq_left rfl]
  rw [isTwoPartSameModThree_iff, toFinset_twoPartMk hn₁ hn₂ hf₁ hf₂ hsum, Finset.card_pair hne]
  refine ⟨fun ⟨_, hnd, hsame⟩ ↦ ⟨by rw [← hc₁]; exact hnd n₁ (by simp),
    by rw [← hc₂]; exact hnd n₂ (by simp),
    by have hm := hsame n₁ (by simp) n₂ (by simp); rwa [hc₁, hc₂] at hm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨rfl, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · exact (Finset.mem_insert.mp hx).elim (fun h ↦ h.symm ▸ hc₁.symm ▸ h1)
      fun hx' ↦ (Finset.mem_singleton.mp hx').symm ▸ hc₂.symm ▸ h2
  · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · rfl
    · rw [Finset.mem_singleton.mp hy', hc₁, hc₂, h3]
    · rw [Finset.mem_singleton.mp hx', hc₁, hc₂, h3]
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']

/-- Characterization of `IsTwoPartDiffModThree` on `twoPartMk` for distinct parts and positive
multiplicities. -/
theorem isTwoPartDiffModThree_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hsum : f₁ * n₁ + f₂ * n₂ = n) :
    IsTwoPartDiffModThree (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum) ↔
      ¬ 3 ∣ f₁ ∧ ¬ 3 ∣ f₂ ∧ f₁ % 3 ≠ f₂ % 3 := by
  set p := twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum
  have hc₁ : p.parts.count n₁ = f₁ := by rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_left rfl]
  have hc₂ : p.parts.count n₂ = f₂ := by
    rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_right hne.symm, ite_eq_left rfl]
  rw [isTwoPartDiffModThree_iff, toFinset_twoPartMk hn₁ hn₂ hf₁ hf₂ hsum, Finset.card_pair hne]
  simp only [true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, hc₁, hc₂, ne_self_iff_false, false_or, or_false]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3.elim id Ne.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, Or.inl h3⟩⟩

/-- Injectivity of `twoPartMk` on canonically ordered parameters $n_1 > n_2 > 0$ and
$f_1, f_2 > 0$. -/
theorem twoPartMk_inj {n n₁ n₂ f₁ f₂ m₁ m₂ g₁ g₂ : ℕ}
    (hn₂ : 0 < n₂) (hn : n₂ < n₁) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hsum : f₁ * n₁ + f₂ * n₂ = n)
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hsum' : g₁ * m₁ + g₂ * m₂ = n)
    (heq : twoPartMk n₁ n₂ f₁ f₂ (lt_trans hn₂ hn) hn₂ hsum =
      twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum') :
    n₁ = m₁ ∧ n₂ = m₂ ∧ f₁ = g₁ ∧ f₂ = g₂ := by
  obtain ⟨hmax₁, hmin₁⟩ := twoPartMax_min_twoPartMk hn₂ hn hf₁ hf₂ hsum
  obtain ⟨hmax₂, hmin₂⟩ := twoPartMax_min_twoPartMk hm₂ hm hg₁ hg₂ hsum'
  have hnm₁ : n₁ = m₁ := by rw [← hmax₁, ← hmax₂]; congr 1
  have hnm₂ : n₂ = m₂ := by rw [← hmin₁, ← hmin₂]; congr 1
  subst hnm₁ hnm₂
  have hc₁ := congrArg (fun p : Nat.Partition n ↦ p.parts.count n₁) heq
  have hc₂ := congrArg (fun p : Nat.Partition n ↦ p.parts.count n₂) heq
  simp only [count_twoPartMk (ne_of_gt hn), ↓reduceIte, ne_of_lt hn] at hc₁ hc₂
  exact ⟨rfl, rfl, hc₁, hc₂⟩

private lemma parts_eq_replicate_add_of_toFinset_pair {n n₁ n₂ : ℕ} (p : Nat.Partition n)
    (hne : n₁ ≠ n₂) (hfin : p.parts.toFinset = {n₁, n₂}) :
    p.parts = Multiset.replicate (p.parts.count n₁) n₁ +
        Multiset.replicate (p.parts.count n₂) n₂ ∧
      p.parts.count n₁ * n₁ + p.parts.count n₂ * n₂ = n := by
  have hparts : p.parts =
      Multiset.replicate (p.parts.count n₁) n₁ + Multiset.replicate (p.parts.count n₂) n₂ := by
    rw [Multiset.ext]; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx₁ : x = n₁
    · subst hx₁; simp [hne.symm]
    · by_cases hx₂ : x = n₂
      · subst hx₂; simp [hne]
      · rw [ite_eq_right (Ne.symm hx₁), ite_eq_right (Ne.symm hx₂), add_zero]
        exact Multiset.count_eq_zero_of_notMem fun hx ↦ by
          have hx' : x ∈ ({n₁, n₂} : Finset ℕ) := hfin ▸ Multiset.mem_toFinset.mpr hx
          simp [hx₁, hx₂] at hx'
  exact ⟨hparts, by simpa [p.parts_sum] using (congrArg Multiset.sum hparts).symm⟩

/-- Every two-part partition `p : Nat.Partition n` is of the form `twoPartMk n₁ n₂ f₁ f₂` with
$n_1 > n_2 > 0$ and $f_1, f_2 > 0$. -/
theorem exists_twoPartMk_of_isTwoPart {n : ℕ} {p : Nat.Partition n} (hp : IsTwoPart p) :
    ∃ n₁ n₂ f₁ f₂ : ℕ, 0 < n₂ ∧ n₂ < n₁ ∧ 0 < f₁ ∧ 0 < f₂ ∧
      ∃ (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hsum : f₁ * n₁ + f₂ * n₂ = n),
        p = twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum := by
  obtain ⟨hn₂, hlt, hpair⟩ := twoPartMin_lt_max p hp
  set hne : p.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [hp]; decide)
  obtain ⟨hparts, hsum⟩ := parts_eq_replicate_add_of_toFinset_pair p (ne_of_gt hlt) hpair
  exact ⟨twoPartMax p hp, twoPartMin p hp, p.parts.count (twoPartMax p hp),
    p.parts.count (twoPartMin p hp), hn₂, hlt,
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)),
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)),
    lt_trans hn₂ hlt, hn₂, hsum, Nat.Partition.ext hparts⟩

/-- Bundled equivalence between ordered two-part parameter quadruples $(n_1, n_2, f_1, f_2)$
satisfying $0 < n_2 < n_1$, $0 < f_1$, $0 < f_2$, and $f_1 n_1 + f_2 n_2 = n$ and
`{p : Nat.Partition n // IsTwoPart p}`. -/
def twoPartEquiv (n : ℕ) :
    {q : ℕ × ℕ × ℕ × ℕ //
      0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
        q.2.2.1 * q.1 + q.2.2.2 * q.2.1 = n} ≃
      {p : Nat.Partition n // IsTwoPart p} where
  toFun q := ⟨twoPartMk q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      (lt_trans q.2.1 q.2.2.1) q.2.1 q.2.2.2.2.2,
    isTwoPart_twoPartMk (ne_of_gt q.2.2.1) (lt_trans q.2.1 q.2.2.1) q.2.1
      q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2⟩
  invFun p :=
    let hmm := twoPartMin_lt_max p.1 p.2
    let hne : p.1.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [p.2]; decide)
    ⟨(twoPartMax p.1 p.2, twoPartMin p.1 p.2,
      p.1.parts.count (twoPartMax p.1 p.2), p.1.parts.count (twoPartMin p.1 p.2)),
      hmm.1, hmm.2.1,
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)),
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)),
      (parts_eq_replicate_add_of_toFinset_pair p.1 (ne_of_gt hmm.2.1) hmm.2.2).2⟩
  left_inv q := by
    apply Subtype.ext; rcases q with ⟨⟨n₁, n₂, f₁, f₂⟩, hn₂, hlt, hf₁, hf₂, hsum⟩
    obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk hn₂ hlt hf₁ hf₂ hsum
    have hc₁ : (twoPartMk n₁ n₂ f₁ f₂ (lt_trans hn₂ hlt) hn₂ hsum).parts.count n₁ = f₁ := by
      rw [count_twoPartMk (ne_of_gt hlt), ite_eq_left rfl]
    have hc₂ : (twoPartMk n₁ n₂ f₁ f₂ (lt_trans hn₂ hlt) hn₂ hsum).parts.count n₂ = f₂ := by
      rw [count_twoPartMk (ne_of_gt hlt), ite_eq_right (ne_of_lt hlt), ite_eq_left rfl]
    dsimp only at hmax hmin ⊢
    exact Prod.ext hmax (Prod.ext hmin (Prod.ext (hmax.symm ▸ hc₁) (hmin.symm ▸ hc₂)))
  right_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    have hmm := twoPartMin_lt_max p.1 p.2
    exact (parts_eq_replicate_add_of_toFinset_pair p.1 (ne_of_gt hmm.2.1) hmm.2.2).1.symm

@[simp] theorem twoPartEquiv_apply (n : ℕ)
    (q : {q : ℕ × ℕ × ℕ × ℕ //
      0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
        q.2.2.1 * q.1 + q.2.2.2 * q.2.1 = n}) :
    (twoPartEquiv n q).1 = twoPartMk q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      (lt_trans q.2.1 q.2.2.1) q.2.1 q.2.2.2.2.2 := (rfl)

end TwoPartConstructor

section CombinatorialInjection

private def diffMinorPart {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPartDiffModThree p) : ℕ :=
  if p.parts.count (twoPartMax p hp.1) < p.parts.count (twoPartMin p hp.1) then
    twoPartMax p hp.1 else twoPartMin p hp.1

private def diffMajorPart {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPartDiffModThree p) : ℕ :=
  if p.parts.count (twoPartMax p hp.1) < p.parts.count (twoPartMin p hp.1) then
    twoPartMin p hp.1 else twoPartMax p hp.1

private lemma diffMinorMajor_spec {n : ℕ} (p : Nat.Partition n) (hp : IsTwoPartDiffModThree p) :
    diffMinorPart p hp ≠ diffMajorPart p hp ∧
      0 < diffMinorPart p hp ∧ 0 < diffMajorPart p hp ∧
      0 < p.parts.count (diffMinorPart p hp) ∧
      p.parts.count (diffMinorPart p hp) < p.parts.count (diffMajorPart p hp) ∧
      ¬ 3 ∣ p.parts.count (diffMinorPart p hp) ∧ ¬ 3 ∣ p.parts.count (diffMajorPart p hp) ∧
      p.parts.count (diffMinorPart p hp) % 3 ≠ p.parts.count (diffMajorPart p hp) % 3 ∧
      p.parts = Multiset.replicate (p.parts.count (diffMinorPart p hp)) (diffMinorPart p hp) +
        Multiset.replicate (p.parts.count (diffMajorPart p hp)) (diffMajorPart p hp) ∧
      p.parts.count (diffMinorPart p hp) * diffMinorPart p hp +
        p.parts.count (diffMajorPart p hp) * diffMajorPart p hp = n := by
  obtain ⟨hlo_pos, hlt, hpair⟩ := twoPartMin_lt_max p hp.1
  set hne : p.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [hp.1]; decide)
  have hhi_mem : twoPartMax p hp.1 ∈ p.parts.toFinset := Finset.max'_mem _ hne
  have hlo_mem : twoPartMin p hp.1 ∈ p.parts.toFinset := Finset.min'_mem _ hne
  obtain ⟨_, hndvd, x, hx, y, hy, hxy⟩ := isTwoPartDiffModThree_iff.mp hp
  rw [hpair] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hmod_ne : p.parts.count (twoPartMax p hp.1) % 3 ≠
      p.parts.count (twoPartMin p hp.1) % 3 := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx ▸ hy ▸ rfl) hxy
    · exact hx ▸ hy ▸ hxy
    · exact hx ▸ hy ▸ hxy.symm
    · exact absurd (hx ▸ hy ▸ rfl) hxy
  have hcnt_ne : p.parts.count (twoPartMax p hp.1) ≠ p.parts.count (twoPartMin p hp.1) :=
    fun h ↦ hmod_ne (congrArg (· % 3) h)
  obtain ⟨hparts, hsum⟩ := parts_eq_replicate_add_of_toFinset_pair p (ne_of_gt hlt) hpair
  dsimp only [diffMinorPart, diffMajorPart]
  by_cases hcmp : p.parts.count (twoPartMax p hp.1) < p.parts.count (twoPartMin p hp.1)
  · rw [ite_eq_left hcmp, ite_eq_left hcmp]
    exact ⟨ne_of_gt hlt, lt_trans hlo_pos hlt, hlo_pos,
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hhi_mem), hcmp,
      hndvd _ hhi_mem, hndvd _ hlo_mem, hmod_ne, hparts, hsum⟩
  · have hcmp' : p.parts.count (twoPartMin p hp.1) < p.parts.count (twoPartMax p hp.1) :=
      lt_of_le_of_ne (Nat.not_lt.mp hcmp) hcnt_ne.symm
    rw [ite_eq_right hcmp, ite_eq_right hcmp]
    exact ⟨ne_of_lt hlt, hlo_pos, lt_trans hlo_pos hlt,
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hlo_mem), hcmp',
      hndvd _ hlo_mem, hndvd _ hhi_mem, hmod_ne.symm, hparts.trans (add_comm _ _),
      (add_comm _ _).trans hsum⟩

/-- The explicit combinatorial map $\{p : \mathrm{Partition}\,n \mid p \in P_1(n)\} \to
\{q : \mathrm{Partition}\,n \mid q \in P_0(n)\}$ sending $n_1^{f_1} n_2^{f_2}$ (uniquely ordered
by multiplicity $f_1 < f_2$) to $(n_1 + n_2)^{f_1} n_2^{f_2 - f_1}$. -/
def twoPartModThreeInj (n : ℕ)
    (p : {p : Nat.Partition n // IsTwoPartDiffModThree p}) :
    {q : Nat.Partition n // IsTwoPartSameModThree q} :=
  have hd := diffMinorMajor_spec p.1 p.2
  have hn₁ := hd.2.1; have hn₂ := hd.2.2.1; have hf₁ := hd.2.2.2.1; have hflt := hd.2.2.2.2.1
  have hsum' : p.1.parts.count (diffMinorPart p.1 p.2) *
      (diffMinorPart p.1 p.2 + diffMajorPart p.1 p.2) +
      (p.1.parts.count (diffMajorPart p.1 p.2) - p.1.parts.count (diffMinorPart p.1 p.2)) *
        diffMajorPart p.1 p.2 = n := by
    calc _ = p.1.parts.count (diffMinorPart p.1 p.2) * diffMinorPart p.1 p.2 +
          (p.1.parts.count (diffMinorPart p.1 p.2) +
            (p.1.parts.count (diffMajorPart p.1 p.2) -
              p.1.parts.count (diffMinorPart p.1 p.2))) * diffMajorPart p.1 p.2 := by
            rw [mul_add, add_mul, add_assoc]
      _ = n := by rw [Nat.add_sub_of_le (le_of_lt hflt), hd.2.2.2.2.2.2.2.2.2]
  ⟨twoPartMk (diffMinorPart p.1 p.2 + diffMajorPart p.1 p.2) (diffMajorPart p.1 p.2)
      (p.1.parts.count (diffMinorPart p.1 p.2))
      (p.1.parts.count (diffMajorPart p.1 p.2) - p.1.parts.count (diffMinorPart p.1 p.2))
      (Nat.add_pos_left hn₁ _) hn₂ hsum', by
    rw [isTwoPartSameModThree_twoPartMk (by omega) (Nat.add_pos_left hn₁ _) hn₂ hf₁
      (Nat.sub_pos_of_lt hflt) hsum']
    have h2 := hd.2.2.2.2.2.1; have h3 := hd.2.2.2.2.2.2.1; have h4 := hd.2.2.2.2.2.2.2.1
    omega⟩

/-- Explicit definition of `twoPartModThreeInj`. -/
theorem twoPartModThreeInj_def (n : ℕ)
    (p : {p : Nat.Partition n // IsTwoPartDiffModThree p}) :
    (twoPartModThreeInj n p).1.parts =
      let hne : p.1.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [p.2.1]; decide)
      let hi := p.1.parts.toFinset.max' hne
      let lo := p.1.parts.toFinset.min' hne
      let n₁ := if p.1.parts.count hi < p.1.parts.count lo then hi else lo
      let n₂ := if p.1.parts.count hi < p.1.parts.count lo then lo else hi
      Multiset.replicate (p.1.parts.count n₁) (n₁ + n₂) +
        Multiset.replicate (p.1.parts.count n₂ - p.1.parts.count n₁) n₂ := (rfl)

private lemma diffMinorMajor_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hf₁ : 0 < f₁) (hf : f₁ < f₂) (hsum : f₁ * n₁ + f₂ * n₂ = n)
    (hp : IsTwoPartDiffModThree (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum)) :
    diffMinorPart (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum) hp = n₁ ∧
      diffMajorPart (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum) hp = n₂ := by
  set p₀ := twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum
  have hc₁ : p₀.parts.count n₁ = f₁ := by rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_left rfl]
  have hc₂ : p₀.parts.count n₂ = f₂ := by
    rw [count_twoPartMk hne hn₁ hn₂ hsum, ite_eq_right hne.symm, ite_eq_left rfl]
  dsimp only [diffMinorPart, diffMajorPart]
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hcomm : p₀ = twoPartMk n₂ n₁ f₂ f₁ hn₂ hn₁ (by omega) :=
      twoPartMk_comm n₁ n₂ f₁ f₂ hn₁ hn₂ hsum
    obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk (n := n) hn₁ hlt (lt_trans hf₁ hf) hf₁
      (by omega)
    have hmax' : twoPartMax p₀ hp.1 = n₂ := by simpa [← hcomm] using hmax
    have hmin' : twoPartMin p₀ hp.1 = n₁ := by simpa [← hcomm] using hmin
    rw [hmax', hmin', hc₂, hc₁, ite_eq_right (not_lt_of_gt hf), ite_eq_right (not_lt_of_gt hf)]
    exact ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk hn₂ hgt hf₁ (lt_trans hf₁ hf) hsum
    have hmax' : twoPartMax p₀ hp.1 = n₁ := hmax
    have hmin' : twoPartMin p₀ hp.1 = n₂ := hmin
    rw [hmax', hmin', hc₁, hc₂, ite_eq_left hf, ite_eq_left hf]
    exact ⟨rfl, rfl⟩

/-- Action of `twoPartModThreeInj` on `twoPartMk n₁ n₂ f₁ f₂` ordered by multiplicity $f_1 < f_2$:
$n_1^{f_1} n_2^{f_2} \mapsto (n_1 + n_2)^{f_1} n_2^{f_2 - f_1}$. -/
theorem twoPartModThreeInj_twoPartMk {n n₁ n₂ f₁ f₂ : ℕ} (hne : n₁ ≠ n₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hf₁ : 0 < f₁) (hf : f₁ < f₂) (hsum : f₁ * n₁ + f₂ * n₂ = n)
    (hp : IsTwoPartDiffModThree (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum)) :
    (twoPartModThreeInj n ⟨twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum, hp⟩).1 =
      twoPartMk (n₁ + n₂) n₂ f₁ (f₂ - f₁) (by omega) hn₂ (by
        calc f₁ * (n₁ + n₂) + (f₂ - f₁) * n₂
            = f₁ * n₁ + (f₁ + (f₂ - f₁)) * n₂ := by rw [mul_add, add_mul, add_assoc]
          _ = n := by rw [Nat.add_sub_of_le (le_of_lt hf), hsum]) := by
  apply Nat.Partition.ext
  obtain ⟨hmin_p, hmaj_p⟩ := diffMinorMajor_twoPartMk hne hn₁ hn₂ hf₁ hf hsum hp
  change Multiset.replicate ((twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count
      (diffMinorPart _ hp)) (diffMinorPart _ hp + diffMajorPart _ hp) +
    Multiset.replicate ((twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count (diffMajorPart _ hp) -
      (twoPartMk n₁ n₂ f₁ f₂ hn₁ hn₂ hsum).parts.count (diffMinorPart _ hp))
      (diffMajorPart _ hp) = _
  rw [hmin_p, hmaj_p, count_twoPartMk hne hn₁ hn₂ hsum, count_twoPartMk hne hn₁ hn₂ hsum,
    ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl, twoPartMk_parts]

/-- The reverse combinatorial mapping on $P_0(n)$ partitions sending $m_1^{g_1} m_2^{g_2}$
($m_1 > m_2 > 0$) to $(m_1 - m_2)^{g_1} m_2^{g_1 + g_2}$ as a partition of $n$. -/
def twoPartModThreeRev (n : ℕ)
    (q : {q : Nat.Partition n // IsTwoPartSameModThree q}) : Nat.Partition n :=
  have hmm := twoPartMin_lt_max q.1 q.2.1
  have hsum_q := (parts_eq_replicate_add_of_toFinset_pair q.1 (ne_of_gt hmm.2.1) hmm.2.2).2
  have hsum_rev : q.1.parts.count (twoPartMax q.1 q.2.1) *
      (twoPartMax q.1 q.2.1 - twoPartMin q.1 q.2.1) +
      (q.1.parts.count (twoPartMax q.1 q.2.1) + q.1.parts.count (twoPartMin q.1 q.2.1)) *
        twoPartMin q.1 q.2.1 = n := by
    calc _ = q.1.parts.count (twoPartMax q.1 q.2.1) *
          (twoPartMax q.1 q.2.1 - twoPartMin q.1 q.2.1 + twoPartMin q.1 q.2.1) +
          q.1.parts.count (twoPartMin q.1 q.2.1) * twoPartMin q.1 q.2.1 := by
            rw [add_mul, ← add_assoc, ← mul_add]
      _ = n := by rw [Nat.sub_add_cancel (le_of_lt hmm.2.1), hsum_q]
  twoPartMk (twoPartMax q.1 q.2.1 - twoPartMin q.1 q.2.1) (twoPartMin q.1 q.2.1)
    (q.1.parts.count (twoPartMax q.1 q.2.1))
    (q.1.parts.count (twoPartMax q.1 q.2.1) + q.1.parts.count (twoPartMin q.1 q.2.1))
    (Nat.sub_pos_of_lt hmm.2.1) hmm.1 hsum_rev

/-- Explicit definition of `twoPartModThreeRev`. -/
theorem twoPartModThreeRev_def (n : ℕ)
    (q : {q : Nat.Partition n // IsTwoPartSameModThree q}) :
    (twoPartModThreeRev n q).parts =
      let hne : q.1.parts.toFinset.Nonempty := Finset.card_pos.mp (by rw [q.2.1]; decide)
      let m₁ := q.1.parts.toFinset.max' hne
      let m₂ := q.1.parts.toFinset.min' hne
      Multiset.replicate (q.1.parts.count m₁) (m₁ - m₂) +
        Multiset.replicate (q.1.parts.count m₁ + q.1.parts.count m₂) m₂ := (rfl)

/-- Action of `twoPartModThreeRev` on size-ordered `twoPartMk m₁ m₂ g₁ g₂` ($m_1 > m_2 > 0$). -/
theorem twoPartModThreeRev_twoPartMk {n m₁ m₂ g₁ g₂ : ℕ}
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hsum : g₁ * m₁ + g₂ * m₂ = n)
    (hq : IsTwoPartSameModThree (twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum)) :
    twoPartModThreeRev n ⟨twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum, hq⟩ =
      twoPartMk (m₁ - m₂) m₂ g₁ (g₁ + g₂) (Nat.sub_pos_of_lt hm) hm₂ (by
        calc g₁ * (m₁ - m₂) + (g₁ + g₂) * m₂
            = g₁ * (m₁ - m₂ + m₂) + g₂ * m₂ := by rw [add_mul, ← add_assoc, ← mul_add]
          _ = n := by rw [Nat.sub_add_cancel (le_of_lt hm), hsum]) := by
  apply Nat.Partition.ext
  obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk hm₂ hm hg₁ hg₂ hsum
  set q₀ := twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum
  have hmax' : twoPartMax q₀ hq.1 = m₁ := hmax
  have hmin' : twoPartMin q₀ hq.1 = m₂ := hmin
  change Multiset.replicate (q₀.parts.count (twoPartMax q₀ hq.1))
      (twoPartMax q₀ hq.1 - twoPartMin q₀ hq.1) +
    Multiset.replicate (q₀.parts.count (twoPartMax q₀ hq.1) +
      q₀.parts.count (twoPartMin q₀ hq.1)) (twoPartMin q₀ hq.1) = _
  rw [hmax', hmin', count_twoPartMk (ne_of_gt hm), count_twoPartMk (ne_of_gt hm),
    ite_eq_left rfl, ite_eq_right (ne_of_lt hm), ite_eq_left rfl, twoPartMk_parts]

private lemma twoPartModThreeInj_eq_mk {n : ℕ}
    (p : {p : Nat.Partition n // IsTwoPartDiffModThree p}) :
    ∃ hsum', (twoPartModThreeInj n p).1 =
      twoPartMk (diffMinorPart p.1 p.2 + diffMajorPart p.1 p.2) (diffMajorPart p.1 p.2)
        (p.1.parts.count (diffMinorPart p.1 p.2))
        (p.1.parts.count (diffMajorPart p.1 p.2) - p.1.parts.count (diffMinorPart p.1 p.2))
        (Nat.add_pos_left (diffMinorMajor_spec p.1 p.2).2.1 _)
        (diffMinorMajor_spec p.1 p.2).2.2.1 hsum' := by
  dsimp only [twoPartModThreeInj]; exact ⟨_, rfl⟩

/-- Left-inverse identity: applying `twoPartModThreeRev` after `twoPartModThreeInj` recovers the
original $P_1(n)$ partition. -/
@[simp] theorem twoPartModThreeRev_twoPartModThreeInj (n : ℕ)
    (p : {p : Nat.Partition n // IsTwoPartDiffModThree p}) :
    twoPartModThreeRev n (twoPartModThreeInj n p) = p.1 := by
  obtain ⟨_, hn₁, hn₂, hf₁, hf_lt, _, _, _, hparts, _⟩ := diffMinorMajor_spec p.1 p.2
  obtain ⟨hsum', hinj⟩ := twoPartModThreeInj_eq_mk p
  have hq := hinj ▸ (twoPartModThreeInj n p).2
  rw [(Subtype.ext hinj : twoPartModThreeInj n p = ⟨_, hq⟩),
    twoPartModThreeRev_twoPartMk hn₂ (Nat.lt_add_of_pos_left hn₁) hf₁
      (Nat.sub_pos_of_lt hf_lt) hsum' hq]
  exact Nat.Partition.ext (by simp [Nat.add_sub_of_le (le_of_lt hf_lt), ← hparts])

/-- The combinatorial map `twoPartModThreeInj n` is injective for every
$n \in \mathbb{N}$. -/
theorem twoPartModThreeInj_injective (n : ℕ) :
    Function.Injective (twoPartModThreeInj n) := fun p₁ p₂ h ↦ Subtype.ext <| by
  rw [← twoPartModThreeRev_twoPartModThreeInj n p₁, h, twoPartModThreeRev_twoPartModThreeInj n p₂]

private lemma twoPartMax_ne_two_mul_min_of_inj {n : ℕ}
    (p : {p : Nat.Partition n // IsTwoPartDiffModThree p}) :
    twoPartMax (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 ≠
      2 * twoPartMin (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 := by
  obtain ⟨_, hn₁, hn₂, hf₁, hf_lt, _⟩ := diffMinorMajor_spec p.1 p.2
  obtain ⟨hsum', hinj⟩ := twoPartModThreeInj_eq_mk p
  obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk hn₂ (Nat.lt_add_of_pos_left hn₁) hf₁
    (Nat.sub_pos_of_lt hf_lt) hsum'
  have hmax' : twoPartMax (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 =
      diffMinorPart p.1 p.2 + diffMajorPart p.1 p.2 := by simpa [← hinj] using hmax
  have hmin' : twoPartMin (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 =
      diffMajorPart p.1 p.2 := by simpa [← hinj] using hmin
  rw [hmax', hmin']; omega

/-- Every $P_0(n)$ partition $q = m_1^{g_1} m_2^{g_2}$ ($m_1 > m_2 > 0$) satisfying $m_1 \neq 2 m_2$
lies in the range of `twoPartModThreeInj n`, with preimage `twoPartModThreeRev n q`. -/
theorem exists_twoPartModThreeInj_of_ne_two_mul {n m₁ m₂ g₁ g₂ : ℕ}
    (hm₂ : 0 < m₂) (hm : m₂ < m₁) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hne2 : m₁ ≠ 2 * m₂)
    (hsum : g₁ * m₁ + g₂ * m₂ = n)
    (hq : IsTwoPartSameModThree (twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum)) :
    ∃ p : {p : Nat.Partition n // IsTwoPartDiffModThree p},
      (twoPartModThreeInj n p).1 = twoPartMk m₁ m₂ g₁ g₂ (lt_trans hm₂ hm) hm₂ hsum := by
  have hmod := (isTwoPartSameModThree_twoPartMk (ne_of_gt hm) (lt_trans hm₂ hm) hm₂ hg₁ hg₂
    hsum).mp hq
  have hne_sub : m₁ - m₂ ≠ m₂ := by omega
  have hsum_p : g₁ * (m₁ - m₂) + (g₁ + g₂) * m₂ = n := by
    calc g₁ * (m₁ - m₂) + (g₁ + g₂) * m₂
        = g₁ * (m₁ - m₂ + m₂) + g₂ * m₂ := by rw [add_mul, ← add_assoc, ← mul_add]
      _ = n := by rw [Nat.sub_add_cancel (le_of_lt hm), hsum]
  have hp : IsTwoPartDiffModThree (twoPartMk (m₁ - m₂) m₂ g₁ (g₁ + g₂)
      (Nat.sub_pos_of_lt hm) hm₂ hsum_p) := by
    rw [isTwoPartDiffModThree_twoPartMk hne_sub (Nat.sub_pos_of_lt hm) hm₂ hg₁ (by omega) hsum_p]
    omega
  refine ⟨⟨twoPartMk (m₁ - m₂) m₂ g₁ (g₁ + g₂) (Nat.sub_pos_of_lt hm) hm₂ hsum_p, hp⟩, ?_⟩
  rw [twoPartModThreeInj_twoPartMk hne_sub (Nat.sub_pos_of_lt hm) hm₂ hg₁ (by omega) hsum_p hp]
  exact Nat.Partition.ext (by simp [Nat.sub_add_cancel (le_of_lt hm)])

/-- Exact characterization of the unassigned $P_0(n)$ complement
`twoPartSameModThreeFinset n \ Finset.univ.image (fun p ↦ (twoPartModThreeInj n p).1)`:
it consists precisely of the partitions $(2d)^{f_1} d^{f_2}$ with $1 \le d$, $3 \nmid f_1$,
$3 \nmid f_2$, $f_1 \equiv f_2 \pmod{3}$, and $d(2 f_1 + f_2) = n$. -/
theorem mem_sdiff_image_twoPartModThreeInj_iff {n : ℕ} {q : Nat.Partition n} :
    q ∈ twoPartSameModThreeFinset n \
        Finset.univ.image
          (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦
            (twoPartModThreeInj n p).1) ↔
      ∃ d f₁ f₂ : ℕ, 1 ≤ d ∧ ¬ 3 ∣ f₁ ∧ ¬ 3 ∣ f₂ ∧ f₁ % 3 = f₂ % 3 ∧
        d * (2 * f₁ + f₂) = n ∧
        ∃ (hd2 : 0 < 2 * d) (hd : 0 < d) (hsum : f₁ * (2 * d) + f₂ * d = n),
          q = twoPartMk (2 * d) d f₁ f₂ hd2 hd hsum := by
  simp only [Finset.mem_sdiff, mem_twoPartSameModThreeFinset, Finset.mem_image, Finset.mem_univ,
    true_and, not_exists]
  refine ⟨fun ⟨hq, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨m₁, m₂, g₁, g₂, hm₂, hm, hg₁, hg₂, hm₁, _, hsum, rfl⟩ :=
      exists_twoPartMk_of_isTwoPart hq.isTwoPart
    have hmod := (isTwoPartSameModThree_twoPartMk (ne_of_gt hm) hm₁ hm₂ hg₁ hg₂ hsum).mp hq
    have hm_eq : m₁ = 2 * m₂ := by
      by_contra hne2
      obtain ⟨p, hp⟩ := exists_twoPartModThreeInj_of_ne_two_mul hm₂ hm hg₁ hg₂ hne2 hsum hq
      exact hnot p hp
    subst hm_eq
    exact ⟨m₂, g₁, g₂, hm₂, hmod.1, hmod.2.1, hmod.2.2, by linear_combination hsum,
      hm₁, hm₂, hsum, rfl⟩
  · rintro ⟨d, f₁, f₂, _, hf₁_ndvd, hf₂_ndvd, hmod, _, hd2, hd, hsum, rfl⟩
    have hf₁_pos : 0 < f₁ := Nat.pos_of_ne_zero fun h0 ↦ hf₁_ndvd (h0 ▸ dvd_zero 3)
    have hf₂_pos : 0 < f₂ := Nat.pos_of_ne_zero fun h0 ↦ hf₂_ndvd (h0 ▸ dvd_zero 3)
    have hlt : d < 2 * d := by omega
    refine ⟨(isTwoPartSameModThree_twoPartMk (ne_of_gt hlt) hd2 hd hf₁_pos hf₂_pos hsum).mpr
      ⟨hf₁_ndvd, hf₂_ndvd, hmod⟩, fun p hp ↦ ?_⟩
    obtain ⟨hmax, hmin⟩ := twoPartMax_min_twoPartMk hd hlt hf₁_pos hf₂_pos hsum
    have hmax' : twoPartMax (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 = 2 * d := by
      simpa [hp] using hmax
    have hmin' : twoPartMin (twoPartModThreeInj n p).1 (twoPartModThreeInj n p).2.1 = d := by
      simpa [hp] using hmin
    exact twoPartMax_ne_two_mul_min_of_inj p (by rw [hmax', hmin'])

private lemma image_twoPartModThreeInj_subset_and_card (n : ℕ) :
    Finset.univ.image
        (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦ (twoPartModThreeInj n p).1) ⊆
      twoPartSameModThreeFinset n ∧
    (Finset.univ.image
        (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦
          (twoPartModThreeInj n p).1)).card = twoPartDiffModThreeCount n := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq
    exact mem_twoPartSameModThreeFinset.mpr (twoPartModThreeInj n p).2
  · have hf : Function.Injective
        (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦ (twoPartModThreeInj n p).1) :=
      fun _ _ h ↦ twoPartModThreeInj_injective n (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, twoPartDiffModThreeCount_def,
      twoPartDiffModThreeFinset_def, Fintype.card_subtype]

/-- Unconditional bound $P_1(n) \le P_0(n)$ for all $n \in \mathbb{N}$. -/
theorem twoPartDiffModThreeCount_le_same (n : ℕ) :
    twoPartDiffModThreeCount n ≤ twoPartSameModThreeCount n := by
  obtain ⟨hsub, hcard⟩ := image_twoPartModThreeInj_subset_and_card n
  exact hcard ▸ Finset.card_le_card hsub

/-- Exact cardinality of the unassigned $P_0(n)$ complement as $P_0(n) - P_1(n)$. -/
theorem card_sdiff_image_twoPartModThreeInj (n : ℕ) :
    (twoPartSameModThreeFinset n \
      Finset.univ.image
        (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦
          (twoPartModThreeInj n p).1)).card =
      twoPartSameModThreeCount n - twoPartDiffModThreeCount n := by
  obtain ⟨hsub, hcard⟩ := image_twoPartModThreeInj_subset_and_card n
  rw [Finset.card_sdiff_of_subset hsub, hcard, twoPartSameModThreeCount_def]

/-- When $3 \nmid n$, `twoPartModThreeInj n` is a bijection between $P_1(n)$ partitions and
$P_0(n)$ partitions. -/
theorem twoPartModThreeInj_bijective_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n) :
    Function.Bijective (twoPartModThreeInj n) := by
  refine ⟨twoPartModThreeInj_injective n, fun q ↦ ?_⟩
  by_contra hnot
  have hmem : q.1 ∈ twoPartSameModThreeFinset n \
      Finset.univ.image
        (fun p : {p : Nat.Partition n // IsTwoPartDiffModThree p} ↦
          (twoPartModThreeInj n p).1) := by
    simp only [Finset.mem_sdiff, mem_twoPartSameModThreeFinset, Finset.mem_image, Finset.mem_univ,
      true_and, not_exists]
    exact ⟨q.2, fun p hp ↦ hnot ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨d, f₁, f₂, _, _, _, hmod, hd_sum, _⟩ :=
    mem_sdiff_image_twoPartModThreeInj_iff.mp hmem
  have h3 : 3 ∣ 2 * f₁ + f₂ := by omega
  exact hn (hd_sum ▸ dvd_mul_of_dvd_right h3 d)

/-- When $3 \nmid n$, $P_0(n) = P_1(n)$. -/
theorem twoPartSameModThreeCount_eq_of_not_dvd {n : ℕ} (hn : ¬ 3 ∣ n) :
    twoPartSameModThreeCount n = twoPartDiffModThreeCount n := by
  rw [twoPartSameModThreeCount_def, twoPartDiffModThreeCount_def,
    twoPartSameModThreeFinset_def, twoPartDiffModThreeFinset_def,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_of_bijective (twoPartModThreeInj_bijective_of_not_dvd hn)).symm

/-- The finite set $\{(d, k) \in \mathbb{N}^2 \mid d \in \mathrm{divisors}(\nu),\, k < \nu / d\}$
indexing the $\nu / d$ parity-compatible choices of multiplicity $f_2$ for each divisor
$d \mid \nu$. -/
def twoPartDivisorChoiceFinset (ν : ℕ) : Finset (ℕ × ℕ) :=
  (ν.divisors ×ˢ Finset.range ν).filter (fun dk ↦ dk.2 < ν / dk.1)

/-- Explicit definition of `twoPartDivisorChoiceFinset`. -/
theorem twoPartDivisorChoiceFinset_def (ν : ℕ) :
    twoPartDivisorChoiceFinset ν =
      (ν.divisors ×ˢ Finset.range ν).filter (fun dk ↦ dk.2 < ν / dk.1) := (rfl)

@[simp, grind =] theorem mem_twoPartDivisorChoiceFinset {ν : ℕ} {dk : ℕ × ℕ} :
    dk ∈ twoPartDivisorChoiceFinset ν ↔ dk.1 ∈ ν.divisors ∧ dk.2 < ν / dk.1 := by
  simp only [twoPartDivisorChoiceFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨hd, _⟩, hk⟩ ↦ ⟨hd, hk⟩,
    fun ⟨hd, hk⟩ ↦ ⟨⟨hd, lt_of_lt_of_le hk (Nat.div_le_self ν dk.1)⟩, hk⟩⟩

/-- Cardinality of `twoPartDivisorChoiceFinset ν` equals $\sigma_1(\nu) = \sum_{d \mid \nu} d$. -/
@[simp] theorem card_twoPartDivisorChoiceFinset (ν : ℕ) :
    (twoPartDivisorChoiceFinset ν).card = ArithmeticFunction.sigma 1 ν := by
  have hcard : (twoPartDivisorChoiceFinset ν).card =
      (ν.divisors.sigma (fun d ↦ Finset.range (ν / d))).card :=
    Finset.card_bij (fun dk _ ↦ (⟨dk.1, dk.2⟩ : Σ _ : ℕ, ℕ))
      (fun dk hdk ↦ by simpa using mem_twoPartDivisorChoiceFinset.mp hdk)
      (fun a _ b _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      (fun s hs ↦ ⟨(s.1, s.2), mem_twoPartDivisorChoiceFinset.mpr (by simpa using hs), rfl⟩)
  rw [hcard, Finset.card_sigma, ArithmeticFunction.sigma_eq_sum_div]
  exact Finset.sum_congr rfl fun d _ ↦ by simp

/-- Explicit bijection between `twoPartDivisorChoiceFinset ν` and the unassigned $P_0(3\nu)$
partitions, sending $(d, k)$ with $d \mid \nu$ and $0 \le k < \nu / d$ to $(2d)^{f_1} d^{f_2}$
where $f_2 \in \{3k + 1, 3k + 2\}$ is selected by parity so that $2 f_1 + f_2 = 3 (\nu / d)$. -/
def twoPartExceptionalEquivDivisorChoice (ν : ℕ) :
    {dk : ℕ × ℕ // dk ∈ twoPartDivisorChoiceFinset ν} ≃
      {q : Nat.Partition (3 * ν) //
        q ∈ twoPartSameModThreeFinset (3 * ν) \
          Finset.univ.image
            (fun p : {p : Nat.Partition (3 * ν) // IsTwoPartDiffModThree p} ↦
              (twoPartModThreeInj (3 * ν) p).1)} where
  toFun dk :=
    let d := dk.1.1; let k := dk.1.2
    have hmem := mem_twoPartDivisorChoiceFinset.mp dk.2
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hmem.1
    let m := ν / d
    have hdm : d * m = ν := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem.1)
    have hk_lt : k < m := hmem.2
    let f₂ := if (m + k) % 2 = 1 then 3 * k + 1 else 3 * k + 2
    let f₁ := (3 * m - f₂) / 2
    have harith : 0 < f₁ ∧ ¬ 3 ∣ f₁ ∧ ¬ 3 ∣ f₂ ∧ f₁ % 3 = f₂ % 3 ∧ 2 * f₁ + f₂ = 3 * m := by
      dsimp only [f₁, f₂]; split_ifs <;> omega
    have hsum : f₁ * (2 * d) + f₂ * d = 3 * ν := by
      calc f₁ * (2 * d) + f₂ * d = d * (2 * f₁ + f₂) := by ring
        _ = d * (3 * m) := by rw [harith.2.2.2.2]
        _ = 3 * ν := by linear_combination 3 * hdm
    ⟨twoPartMk (2 * d) d f₁ f₂ (by omega) hd_pos hsum,
      mem_sdiff_image_twoPartModThreeInj_iff.mpr
        ⟨d, f₁, f₂, hd_pos, harith.2.1, harith.2.2.1, harith.2.2.2.1,
          by linear_combination hsum, by omega, hd_pos, hsum, rfl⟩⟩
  invFun q :=
    have hq_same : IsTwoPartSameModThree q.1 :=
      mem_twoPartSameModThreeFinset.mp (Finset.mem_sdiff.mp q.2).1
    let d := twoPartMin q.1 hq_same.1
    ⟨(d, q.1.parts.count d / 3), by
      obtain ⟨d₀, f₁, f₂, _, hf₁_ndvd, hf₂_ndvd, hmod, hd_sum, hd2, hd, hsum, hq_eq⟩ :=
        mem_sdiff_image_twoPartModThreeInj_iff.mp q.2
      have hf₁_pos : 0 < f₁ := Nat.pos_of_ne_zero fun h0 ↦ hf₁_ndvd (h0 ▸ dvd_zero 3)
      have hf₂_pos : 0 < f₂ := Nat.pos_of_ne_zero fun h0 ↦ hf₂_ndvd (h0 ▸ dvd_zero 3)
      have hd_eq : d = d₀ := by
        simpa [d, hq_eq] using (twoPartMax_min_twoPartMk hd (by omega) hf₁_pos hf₂_pos hsum).2
      have hcnt : q.1.parts.count d = f₂ := by
        rw [hd_eq, hq_eq, count_twoPartMk (by omega) hd2 hd hsum,
          ite_eq_right (by omega), ite_eq_left rfl]
      set m := (2 * f₁ + f₂) / 3
      have hm_eq : 2 * f₁ + f₂ = 3 * m := by dsimp [m]; omega
      have hdm : d₀ * m = ν := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        (by linear_combination hd_sum - d₀ * hm_eq)
      have hν_ne : ν ≠ 0 := (Nat.mul_pos hd (show 0 < m by omega)).ne' ∘ hdm.trans
      rw [mem_twoPartDivisorChoiceFinset]; dsimp only
      rw [hcnt, hd_eq, Nat.mem_divisors]
      refine ⟨⟨⟨m, hdm.symm⟩, hν_ne⟩, ?_⟩
      rw [← hdm, Nat.mul_div_cancel_left m hd]; omega⟩
  left_inv dk := by
    apply Subtype.ext; rcases dk with ⟨⟨d, k⟩, hdk⟩
    obtain ⟨hd_mem, hk_lt⟩ := mem_twoPartDivisorChoiceFinset.mp hdk
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    set m := ν / d
    set f₂ := if (m + k) % 2 = 1 then 3 * k + 1 else 3 * k + 2
    set f₁ := (3 * m - f₂) / 2
    have harith : 0 < f₁ ∧ 0 < f₂ ∧ f₂ / 3 = k ∧ 2 * f₁ + f₂ = 3 * m := by
      dsimp only [f₁, f₂]; split_ifs <;> omega
    have hsum : f₁ * (2 * d) + f₂ * d = 3 * ν := by
      have hdm : d * m = ν := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_mem)
      calc f₁ * (2 * d) + f₂ * d = d * (2 * f₁ + f₂) := by ring
        _ = d * (3 * m) := by rw [harith.2.2.2]
        _ = 3 * ν := by linear_combination 3 * hdm
    obtain ⟨_, hmin⟩ := twoPartMax_min_twoPartMk hd_pos (by omega) harith.1 harith.2.1 hsum
    have hcnt : (twoPartMk (2 * d) d f₁ f₂ (by omega) hd_pos hsum).parts.count d = f₂ := by
      rw [count_twoPartMk (by omega) (by omega) hd_pos hsum,
        ite_eq_right (by omega), ite_eq_left rfl]
    dsimp only at hmin ⊢
    exact Prod.ext hmin (by rw [hmin, hcnt, harith.2.2.1])
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext
    obtain ⟨d₀, f₁, f₂, _, hf₁_ndvd, hf₂_ndvd, hmod, hd_sum, hd2, hd, hsum, hq_eq⟩ :=
      mem_sdiff_image_twoPartModThreeInj_iff.mp q.2
    have hf₁_pos : 0 < f₁ := Nat.pos_of_ne_zero fun h0 ↦ hf₁_ndvd (h0 ▸ dvd_zero 3)
    have hf₂_pos : 0 < f₂ := Nat.pos_of_ne_zero fun h0 ↦ hf₂_ndvd (h0 ▸ dvd_zero 3)
    have hq_same : IsTwoPartSameModThree q.1 :=
      mem_twoPartSameModThreeFinset.mp (Finset.mem_sdiff.mp q.2).1
    have hmin : twoPartMin q.1 hq_same.1 = d₀ := by
      simpa [hq_eq] using (twoPartMax_min_twoPartMk hd (by omega) hf₁_pos hf₂_pos hsum).2
    have hcnt : q.1.parts.count d₀ = f₂ := by
      rw [hq_eq, count_twoPartMk (by omega) hd2 hd hsum, ite_eq_right (by omega), ite_eq_left rfl]
    set m := (2 * f₁ + f₂) / 3
    have hm_eq : 2 * f₁ + f₂ = 3 * m := by dsimp [m]; omega
    have hdm : d₀ * m = ν := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (by linear_combination hd_sum - d₀ * hm_eq)
    have hm_div : ν / d₀ = m := by rw [← hdm, Nat.mul_div_cancel_left m hd]
    set k := f₂ / 3
    have hf₂_rec : (if (m + k) % 2 = 1 then 3 * k + 1 else 3 * k + 2) = f₂ := by
      dsimp only [k]; split_ifs <;> omega
    have hf₁_rec : (3 * m - f₂) / 2 = f₁ := by omega
    dsimp only; simp only [hmin, hcnt, hm_div]
    change Multiset.replicate ((3 * m - (if (m + k) % 2 = 1 then 3 * k + 1 else 3 * k + 2)) / 2)
        (2 * d₀) +
      Multiset.replicate (if (m + k) % 2 = 1 then 3 * k + 1 else 3 * k + 2) d₀ = q.1.parts
    rw [hf₂_rec, hf₁_rec, hq_eq, twoPartMk_parts]

/-- For every $\nu \in \mathbb{N}$, $P_0(3\nu) - P_1(3\nu) = \sigma_1(\nu)$ in $\mathbb{N}$. -/
theorem twoPartSameModThreeCount_sub_diff_mul_three (ν : ℕ) :
    twoPartSameModThreeCount (3 * ν) - twoPartDiffModThreeCount (3 * ν) =
      ArithmeticFunction.sigma 1 ν := by
  rw [← card_sdiff_image_twoPartModThreeInj (3 * ν), ← Finset.card_attach]
  change Fintype.card _ = _
  rw [← Fintype.card_congr (twoPartExceptionalEquivDivisorChoice ν),
    Fintype.card_coe, card_twoPartDivisorChoiceFinset]

/-- Combinatorial identity for two-part partitions modulo $3$: for every $n \in \mathbb{N}$,
$P_0(n) - P_1(n) = \sigma_1(n / 3)$ if $3 \mid n$, and $0$ otherwise. -/
theorem twoPartSameModThreeCount_sub_diff (n : ℕ) :
    (twoPartSameModThreeCount n : ℤ) - (twoPartDiffModThreeCount n : ℤ) =
      if 3 ∣ n then (ArithmeticFunction.sigma 1 (n / 3) : ℤ) else 0 := by
  by_cases h3 : 3 ∣ n
  · rw [ite_eq_left h3, ← Int.ofNat_sub (twoPartDiffModThreeCount_le_same n)]
    obtain ⟨ν, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left ν (by decide : 0 < 3),
      twoPartSameModThreeCount_sub_diff_mul_three ν]
  · rw [ite_eq_right h3, twoPartSameModThreeCount_eq_of_not_dvd h3, sub_self]

end CombinatorialInjection

section ExampleNine

private def twoPartParamFinset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n).biUnion fun n₂ ↦
    (Finset.Icc (n₂ + 1) n).biUnion fun n₁ ↦
      (Finset.Icc 1 (n / n₁)).biUnion fun f₁ ↦
        if f₁ * n₁ < n ∧ (n - f₁ * n₁) % n₂ = 0 then {(n₁, n₂, f₁, (n - f₁ * n₁) / n₂)} else ∅

private lemma mem_twoPartParamFinset {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ twoPartParamFinset n ↔
      0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
        q.2.2.1 * q.1 + q.2.2.2 * q.2.1 = n := by
  rcases q with ⟨n₁, n₂, f₁, f₂⟩
  simp only [twoPartParamFinset, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ⟨ha1, _⟩, b, ⟨hb1, _⟩, c, ⟨hc1, _⟩, hmem⟩
    by_cases hcond : c * b < n ∧ (n - c * b) % a = 0
    · rw [ite_eq_left hcond, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩
      have hlt_mul : f₁ * n₁ < n := hcond.1
      have hmul : (n - f₁ * n₁) / n₂ * n₂ = n - f₁ * n₁ :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcond.2)
      have hf₂_pos : 0 < (n - f₁ * n₁) / n₂ :=
        Nat.pos_of_ne_zero fun h0' ↦ by rw [h0', zero_mul] at hmul; omega
      exact ⟨by omega, by omega, by omega, hf₂_pos, by rw [hmul]; omega⟩
    · rw [ite_eq_right hcond] at hmem; simp at hmem
  · rintro ⟨hn₂, hlt, hf₁, hf₂, hsum⟩
    have hf₁_mul : f₁ * n₁ < n := by have := Nat.mul_pos hf₂ hn₂; omega
    have hn₁_le : n₁ ≤ n := by have := Nat.le_mul_of_pos_left n₁ hf₁; omega
    have hf₁_le : f₁ ≤ n / n₁ := (Nat.le_div_iff_mul_le (lt_trans hn₂ hlt)).mpr (le_of_lt hf₁_mul)
    have hsub : n - f₁ * n₁ = f₂ * n₂ := by omega
    refine ⟨n₂, ⟨hn₂, le_of_lt (lt_of_lt_of_le hlt hn₁_le)⟩,
      n₁, ⟨hlt, hn₁_le⟩, f₁, ⟨hf₁, hf₁_le⟩, ?_⟩
    rw [ite_eq_left ⟨hf₁_mul, by rw [hsub, Nat.mul_mod_left]⟩,
      show (n - f₁ * n₁) / n₂ = f₂ by rw [hsub, Nat.mul_div_cancel _ hn₂], Finset.mem_singleton]

private lemma twoPartDiffModThreeCount_eq_card_param (n : ℕ) :
    twoPartDiffModThreeCount n =
      ((twoPartParamFinset n).filter
        (fun q ↦ ¬ 3 ∣ q.2.2.1 ∧ ¬ 3 ∣ q.2.2.2 ∧ q.2.2.1 % 3 ≠ q.2.2.2 % 3)).card := by
  rw [twoPartDiffModThreeCount_def]
  apply Finset.card_bij
    (fun p hp ↦ ((twoPartEquiv n).symm ⟨p, (mem_twoPartDiffModThreeFinset.mp hp).isTwoPart⟩).1)
  · intro p hp
    have hp' := mem_twoPartDiffModThreeFinset.mp hp
    set q := (twoPartEquiv n).symm ⟨p, hp'.isTwoPart⟩
    have hq_eq : (twoPartEquiv n q).1 = p :=
      congrArg Subtype.val ((twoPartEquiv n).apply_symm_apply _)
    rw [Finset.mem_filter, mem_twoPartParamFinset]
    have hp_mk : IsTwoPartDiffModThree (twoPartEquiv n q).1 := hq_eq.symm ▸ hp'
    rw [twoPartEquiv_apply, isTwoPartDiffModThree_twoPartMk (ne_of_gt q.2.2.1)
      (lt_trans q.2.1 q.2.2.1) q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2] at hp_mk
    exact ⟨q.2, hp_mk⟩
  · exact fun _ _ _ _ h ↦ congrArg Subtype.val ((twoPartEquiv n).symm.injective (Subtype.ext h))
  · intro q hq
    obtain ⟨hq_mem, hmod⟩ := Finset.mem_filter.mp hq
    have hq_prop := mem_twoPartParamFinset.mp hq_mem
    let q_sub : {q : ℕ × ℕ × ℕ × ℕ //
        0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2 ∧
          q.2.2.1 * q.1 + q.2.2.2 * q.2.1 = n} := ⟨q, hq_prop⟩
    refine ⟨(twoPartEquiv n q_sub).1, mem_twoPartDiffModThreeFinset.mpr ?_,
      congrArg (·.1) ((twoPartEquiv n).symm_apply_apply q_sub)⟩
    rwa [twoPartEquiv_apply, isTwoPartDiffModThree_twoPartMk (ne_of_gt hq_prop.2.1)
      (lt_trans hq_prop.1 hq_prop.2.1) hq_prop.1 hq_prop.2.2.1 hq_prop.2.2.2.1 hq_prop.2.2.2.2]

/-- Benchmark evaluation at $n = 9$: $P_1(9) = 4$ ($7^1 1^2$, $5^1 2^2$, $4^2 1^1$, $4^1 1^5$). -/
theorem twoPartDiffModThreeCount_nine : twoPartDiffModThreeCount 9 = 4 := by
  rw [twoPartDiffModThreeCount_eq_card_param]; decide

/-- Benchmark difference at $n = 9$: $P_0(9) - P_1(9) = 4 = \sigma_1(3)$. -/
theorem twoPartSameModThreeCount_sub_diff_nine :
    (twoPartSameModThreeCount 9 : ℤ) - (twoPartDiffModThreeCount 9 : ℤ) = 4 := by
  rw [twoPartSameModThreeCount_sub_diff, ite_eq_left (by decide : 3 ∣ 9)]
  decide

/-- Benchmark evaluation at $n = 9$: $P_0(9) = 8$ ($8^1 1^1$, $7^1 2^1$, $5^1 4^1$, $5^1 1^4$,
$6^1 3^1$, $2^4 1^1$, $2^2 1^5$, $2^1 1^7$). -/
theorem twoPartSameModThreeCount_nine : twoPartSameModThreeCount 9 = 8 := by
  have h := twoPartSameModThreeCount_sub_diff_nine
  rw [twoPartDiffModThreeCount_nine] at h; omega

/-- Concrete action of `twoPartModThreeInj 9` on the four partitions of $P_1(9)$:
$7^1 1^2 \mapsto 8^1 1^1$, $5^1 2^2 \mapsto 7^1 2^1$, $4^2 1^1 \mapsto 5^1 4^1$, and
$4^1 1^5 \mapsto 5^1 1^4$. -/
theorem twoPartModThreeInj_nine_examples :
    (twoPartModThreeInj 9 ⟨twoPartMk 7 1 1 2 (by decide) (by decide) (by decide), by decide⟩).1 =
      twoPartMk 8 1 1 1 (by decide) (by decide) (by decide) ∧
    (twoPartModThreeInj 9 ⟨twoPartMk 5 2 1 2 (by decide) (by decide) (by decide), by decide⟩).1 =
      twoPartMk 7 2 1 1 (by decide) (by decide) (by decide) ∧
    (twoPartModThreeInj 9 ⟨twoPartMk 4 1 2 1 (by decide) (by decide) (by decide), by decide⟩).1 =
      twoPartMk 5 4 1 1 (by decide) (by decide) (by decide) ∧
    (twoPartModThreeInj 9 ⟨twoPartMk 4 1 1 5 (by decide) (by decide) (by decide), by decide⟩).1 =
      twoPartMk 5 1 1 4 (by decide) (by decide) (by decide) := by
  refine ⟨twoPartModThreeInj_twoPartMk (by decide) (by decide) (by decide) (by decide)
      (by decide) _ _,
    twoPartModThreeInj_twoPartMk (by decide) (by decide) (by decide) (by decide) (by decide) _ _,
    ?_,
    twoPartModThreeInj_twoPartMk (by decide) (by decide) (by decide) (by decide) (by decide) _ _⟩
  have hsub : (⟨twoPartMk 4 1 2 1 (by decide) (by decide) (by decide), by decide⟩ :
      {p : Nat.Partition 9 // IsTwoPartDiffModThree p}) =
      ⟨twoPartMk 1 4 1 2 (by decide) (by decide) (by decide), by decide⟩ :=
    Subtype.ext (twoPartMk_comm 4 1 2 1 (by decide) (by decide) (by decide))
  rw [hsub]
  exact twoPartModThreeInj_twoPartMk (by decide) (by decide) (by decide) (by decide)
    (by decide) _ _

end ExampleNine


section FormalFactorAndCoeffBridge

/-- The primitive modulo-$3$ Dirichlet character $\chi_3 : \mathbb{N} \to \mathbb{Z}$, equal to $1$
for $f \equiv 1 \pmod{3}$, $-1$ for $f \equiv 2 \pmod{3}$, and $0$ for $3 \mid f$. -/
def modThreeSign (f : ℕ) : ℤ :=
  if f % 3 = 1 then 1 else if f % 3 = 2 then -1 else 0

/-- Explicit definition of `modThreeSign`. -/
theorem modThreeSign_def (f : ℕ) :
    modThreeSign f = if f % 3 = 1 then 1 else if f % 3 = 2 then -1 else 0 := (rfl)

@[simp, grind =] theorem modThreeSign_zero : modThreeSign 0 = 0 := (rfl)
@[simp, grind =] theorem modThreeSign_one : modThreeSign 1 = 1 := (rfl)
@[simp, grind =] theorem modThreeSign_two : modThreeSign 2 = -1 := (rfl)

@[simp] theorem modThreeSign_eq_zero_iff {f : ℕ} : modThreeSign f = 0 ↔ 3 ∣ f := by
  rw [modThreeSign_def]; omega

/-- Product rule for `modThreeSign` on integers indivisible by $3$:
$\chi_3(f_1) \chi_3(f_2) = 1$ if $f_1 \equiv f_2 \pmod{3}$ and $-1$ otherwise. -/
theorem modThreeSign_mul_of_not_dvd {f₁ f₂ : ℕ} (hf₁ : ¬ 3 ∣ f₁) (hf₂ : ¬ 3 ∣ f₂) :
    modThreeSign f₁ * modThreeSign f₂ = if f₁ % 3 = f₂ % 3 then 1 else -1 := by
  rw [modThreeSign_def, modThreeSign_def]
  have h1 : f₁ % 3 = 1 ∨ f₁ % 3 = 2 := by omega
  have h2 : f₂ % 3 = 1 ∨ f₂ % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

private lemma eq_of_one_sub_X_pow_mul_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    {P Q : PowerSeries R}
    (h : (1 - PowerSeries.X ^ k) * P = (1 - PowerSeries.X ^ k) * Q) : P = Q := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrArg (PowerSeries.coeff n) h
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at hn
    by_cases hkn : k ≤ n
    · simp only [ite_eq_left hkn] at hn
      rw [ih (n - k) (by omega)] at hn
      exact sub_left_inj.mp hn
    · simpa [ite_eq_right hkn] using hn

/-- Cyclotomic numerator-denominator relation
$(1 - X^{3m}) Q_m(1, X) = X^m (1 - X^m)$ in $R\llbracket X \rrbracket$ for $m \ge 1$. -/
theorem one_sub_X_pow_three_mul_macMahonFactorSeries_one (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    (1 - PowerSeries.X ^ (3 * m)) * macMahonFactorSeries R 1 m =
      PowerSeries.X ^ m * (1 - PowerSeries.X ^ m) := by
  have hcyc : (1 - PowerSeries.X ^ (3 * m) : PowerSeries R) =
      (1 - PowerSeries.X ^ m) *
        (1 + PowerSeries.C (1 : R) * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) := by
    rw [map_one, one_mul, show 2 * m = m + m by omega, show 3 * m = m + m + m by omega,
      pow_add, pow_add]
    ring
  rw [hcyc, mul_assoc, mul_macMahonFactorSeries R 1 hm, mul_comm]

/-- Formal power-series expansion of `macMahonFactorSeries ℤ 1 m` for $m \ge 1$:
$$Q_m(1, X) = \frac{X^m}{1 + X^m + X^{2m}} = \frac{X^m (1 - X^m)}{1 - X^{3m}}
  = \sum_{f \ge 1} \chi_3(f) X^{f m}.$$ -/
theorem macMahonFactorSeries_one_eq_mk {m : ℕ} (hm : 1 ≤ m) :
    macMahonFactorSeries ℤ 1 m =
      PowerSeries.mk fun k ↦ if m ∣ k then modThreeSign (k / m) else 0 := by
  set S : PowerSeries ℤ := PowerSeries.mk fun k ↦ if m ∣ k then modThreeSign (k / m) else 0
  refine eq_of_one_sub_X_pow_mul_eq (k := 3 * m) (by omega) ?_
  rw [one_sub_X_pow_three_mul_macMahonFactorSeries_one ℤ hm]
  ext k
  have hlhs : ((PowerSeries.X ^ m * (1 - PowerSeries.X ^ m) : PowerSeries ℤ)).coeff k =
      (if k = m then 1 else 0) - (if k = 2 * m then 1 else 0) := by
    rw [mul_sub, mul_one, map_sub, ← pow_add, show m + m = 2 * m by omega,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hrhs : (((1 - PowerSeries.X ^ (3 * m)) * S).coeff k) =
      (if m ∣ k then modThreeSign (k / m) else 0) -
        (if 3 * m ≤ k then if m ∣ k - 3 * m then modThreeSign ((k - 3 * m) / m) else 0 else 0) := by
    simp [sub_mul, one_mul, PowerSeries.coeff_X_pow_mul', S]
  rw [hrhs, hlhs]
  by_cases hmk : m ∣ k
  · obtain ⟨f, rfl⟩ := hmk
    rw [ite_eq_left (dvd_mul_right m f), Nat.mul_div_cancel_left f hm]
    by_cases h3f : 3 ≤ f
    · have hle : 3 * m ≤ m * f := by rw [mul_comm 3 m]; exact Nat.mul_le_mul_left m h3f
      have hsub : m * f - 3 * m = m * (f - 3) := by
        rw [mul_comm 3 m, ← Nat.mul_sub_left_distrib]
      rw [ite_eq_left hle, hsub, ite_eq_left (dvd_mul_right m (f - 3)),
        Nat.mul_div_cancel_left _ hm, ite_eq_right (by omega), ite_eq_right (by omega),
        modThreeSign_def, modThreeSign_def]
      omega
    · rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl
      · rw [mul_zero, modThreeSign_zero, ite_eq_right (show ¬ 3 * m ≤ 0 by omega),
          ite_eq_right (show 0 ≠ m by omega), ite_eq_right (show 0 ≠ 2 * m by omega)]
      · rw [mul_one, modThreeSign_one, ite_eq_right (show ¬ 3 * m ≤ m by omega),
          ite_eq_left (rfl : m = m), ite_eq_right (show m ≠ 2 * m by omega)]
      · rw [mul_comm m 2, modThreeSign_two, ite_eq_right (show ¬ 3 * m ≤ 2 * m by omega),
          ite_eq_right (show 2 * m ≠ m by omega), ite_eq_left (rfl : 2 * m = 2 * m)]; rfl
  · have hne₁ : k ≠ m := fun h ↦ hmk (h ▸ dvd_rfl)
    have hne₂ : k ≠ 2 * m := fun h ↦ hmk (h ▸ ⟨2, mul_comm 2 m⟩)
    rw [ite_eq_right hmk, ite_eq_right hne₁, ite_eq_right hne₂]
    by_cases hle : 3 * m ≤ k
    · have hmk' : ¬ m ∣ k - 3 * m := fun hd ↦
        hmk (Nat.sub_add_cancel hle ▸ dvd_add hd ⟨3, mul_comm 3 m⟩)
      rw [ite_eq_left hle, ite_eq_right hmk']
    · rw [ite_eq_right hle]

/-- Degree-$k$ coefficient of `macMahonFactorSeries ℤ 1 m` for $m \ge 1$. -/
@[simp] theorem coeff_macMahonFactorSeries_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (macMahonFactorSeries ℤ 1 m).coeff k = if m ∣ k then modThreeSign (k / m) else 0 := by
  rw [macMahonFactorSeries_one_eq_mk hm, PowerSeries.coeff_mk]

/-- Combinatorial bridge identifying $\mathrm{MO}(1, 2; n) = [X^n] U_2(1, X)$ with the signed
two-part partition count $P_0(n) - P_1(n)$ for every $n \in \mathbb{N}$. -/
theorem macMahonCoeff_one_two_eq_twoPartCount_sub (n : ℕ) :
    macMahonCoeff 1 2 n =
      (twoPartSameModThreeCount n : ℤ) -
        (twoPartDiffModThreeCount n : ℤ) := by
  rw [macMahonCoeff_def, coeff_macMahonPowerSeries]
  simp_rw [Fin.prod_univ_two, PowerSeries.coeff_mul]
  set univSigma := (StrictPosTuple.boundedFinset 2 n).sigma (fun _ ↦ Finset.antidiagonal n)
  rw [(Finset.sum_sigma (StrictPosTuple.boundedFinset 2 n) (fun _ ↦ Finset.antidiagonal n)
      (fun skl ↦ (macMahonFactorSeries ℤ 1 (skl.1 0)).coeff skl.2.1 *
        (macMahonFactorSeries ℤ 1 (skl.1 1)).coeff skl.2.2)).symm]
  set active := univSigma.filter
    (fun skl ↦ skl.1 0 ∣ skl.2.1 ∧ skl.1 1 ∣ skl.2.2 ∧
      ¬ 3 ∣ (skl.2.1 / skl.1 0) ∧ ¬ 3 ∣ (skl.2.2 / skl.1 1))
  have hfilter : ∑ skl ∈ univSigma,
      (macMahonFactorSeries ℤ 1 (skl.1 0)).coeff skl.2.1 *
        (macMahonFactorSeries ℤ 1 (skl.1 1)).coeff skl.2.2 =
      ∑ skl ∈ active,
        modThreeSign (skl.2.1 / skl.1 0) * modThreeSign (skl.2.2 / skl.1 1) := by
    rw [← Finset.sum_filter_of_ne (p := fun skl ↦
      skl.1 0 ∣ skl.2.1 ∧ skl.1 1 ∣ skl.2.2 ∧
        ¬ 3 ∣ (skl.2.1 / skl.1 0) ∧ ¬ 3 ∣ (skl.2.2 / skl.1 1))]
    · refine Finset.sum_congr rfl fun skl hskl ↦ ?_
      obtain ⟨_, hd₀, hd₁, _, _⟩ := Finset.mem_filter.mp hskl
      rw [coeff_macMahonFactorSeries_one (skl.1.one_le 0),
        coeff_macMahonFactorSeries_one (skl.1.one_le 1), ite_eq_left hd₀, ite_eq_left hd₁]
    · intro skl _ hne
      rw [coeff_macMahonFactorSeries_one (skl.1.one_le 0),
        coeff_macMahonFactorSeries_one (skl.1.one_le 1)] at hne
      by_contra hnot; push Not at hnot
      by_cases hd₀ : skl.1 0 ∣ skl.2.1
      · by_cases hd₁ : skl.1 1 ∣ skl.2.2
        · by_cases h3₀ : 3 ∣ skl.2.1 / skl.1 0
          · rw [ite_eq_left hd₀, modThreeSign_eq_zero_iff.mpr h3₀, zero_mul] at hne
            exact hne rfl
          · rw [ite_eq_left hd₁, modThreeSign_eq_zero_iff.mpr (hnot hd₀ hd₁ h3₀), mul_zero] at hne
            exact hne rfl
        · rw [ite_eq_right hd₁, mul_zero] at hne; exact hne rfl
      · rw [ite_eq_right hd₀, zero_mul] at hne; exact hne rfl
  rw [hfilter]
  set partActive := twoPartSameModThreeFinset n ∪
    twoPartDiffModThreeFinset n
  have hbij : ∑ skl ∈ active,
      modThreeSign (skl.2.1 / skl.1 0) * modThreeSign (skl.2.2 / skl.1 1) =
      ∑ p ∈ partActive,
        (if p ∈ twoPartSameModThreeFinset n then (1 : ℤ) else -1) := by
    refine Finset.sum_bij (fun skl hskl ↦ ?_) (fun skl hskl ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun p hp ↦ ?_) (fun skl hskl ↦ ?_)
    · obtain ⟨hsigma, hd₀, hd₁, _, _⟩ := Finset.mem_filter.mp hskl
      have hanti := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hsigma).2
      exact twoPartMk (skl.1 1) (skl.1 0) (skl.2.2 / skl.1 1) (skl.2.1 / skl.1 0)
        (skl.1.one_le 1) (skl.1.one_le 0)
        (by rw [Nat.div_mul_cancel hd₁, Nat.div_mul_cancel hd₀, add_comm, hanti])
    · obtain ⟨_, _, _, h3₀, h3₁⟩ := Finset.mem_filter.mp hskl
      have hlt : skl.1 0 < skl.1 1 := skl.1.strictMono (by decide : (0 : Fin 2) < 1)
      have hf₁ : 0 < skl.2.2 / skl.1 1 :=
        Nat.pos_of_ne_zero fun h : skl.2.2 / skl.1 1 = 0 ↦ h3₁ (h ▸ dvd_zero 3)
      have hf₂ : 0 < skl.2.1 / skl.1 0 :=
        Nat.pos_of_ne_zero fun h : skl.2.1 / skl.1 0 = 0 ↦ h3₀ (h ▸ dvd_zero 3)
      rw [Finset.mem_union, mem_twoPartSameModThreeFinset,
        mem_twoPartDiffModThreeFinset,
        isTwoPartSameModThree_twoPartMk (ne_of_gt hlt) (skl.1.one_le 1)
          (skl.1.one_le 0) hf₁ hf₂ _,
        isTwoPartDiffModThree_twoPartMk (ne_of_gt hlt) (skl.1.one_le 1)
          (skl.1.one_le 0) hf₁ hf₂ _]
      by_cases hmod : (skl.2.2 / skl.1 1) % 3 = (skl.2.1 / skl.1 0) % 3
      · exact Or.inl ⟨h3₁, h3₀, hmod⟩
      · exact Or.inr ⟨h3₁, h3₀, hmod⟩
    · obtain ⟨_, had₀, had₁, ha3₀, ha3₁⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hbd₀, hbd₁, hb3₀, hb3₁⟩ := Finset.mem_filter.mp hb
      obtain ⟨h1, h0, hq1, hq0⟩ := twoPartMk_inj
        (a.1.one_le 0) (a.1.strictMono (by decide : (0 : Fin 2) < 1))
        (Nat.pos_of_ne_zero fun h : a.2.2 / a.1 1 = 0 ↦ ha3₁ (h ▸ dvd_zero 3))
        (Nat.pos_of_ne_zero fun h : a.2.1 / a.1 0 = 0 ↦ ha3₀ (h ▸ dvd_zero 3)) _
        (b.1.one_le 0) (b.1.strictMono (by decide : (0 : Fin 2) < 1))
        (Nat.pos_of_ne_zero fun h : b.2.2 / b.1 1 = 0 ↦ hb3₁ (h ▸ dvd_zero 3))
        (Nat.pos_of_ne_zero fun h : b.2.1 / b.1 0 = 0 ↦ hb3₀ (h ▸ dvd_zero 3)) _ heq
      have hs_eq : a.1 = b.1 := StrictPosTuple.ext fun i ↦ by fin_cases i <;> assumption
      have hk₀ : a.2.1 = b.2.1 := by
        rw [← Nat.div_mul_cancel had₀, hq0, h0, Nat.div_mul_cancel hbd₀]
      have hk₁ : a.2.2 = b.2.2 := by
        rw [← Nat.div_mul_cancel had₁, hq1, h1, Nat.div_mul_cancel hbd₁]
      rcases a with ⟨sa, ka₀, ka₁⟩; rcases b with ⟨sb, kb₀, kb₁⟩
      dsimp only at hs_eq hk₀ hk₁; subst hs_eq hk₀ hk₁; rfl
    · have hp_two : IsTwoPart p := (Finset.mem_union.mp hp).elim
        (fun hs ↦ (mem_twoPartSameModThreeFinset.mp hs).isTwoPart)
        (fun hd ↦ (mem_twoPartDiffModThreeFinset.mp hd).isTwoPart)
      obtain ⟨n₁, n₂, f₁, f₂, hn₂, hlt, hf₁, hf₂, hn₁, _, hsum, rfl⟩ :=
        exists_twoPartMk_of_isTwoPart hp_two
      have hndvd : ¬ 3 ∣ f₁ ∧ ¬ 3 ∣ f₂ := by
        rcases Finset.mem_union.mp hp with hs | hd
        · have h := (isTwoPartSameModThree_twoPartMk (ne_of_gt hlt) hn₁ hn₂ hf₁ hf₂
            hsum).mp (mem_twoPartSameModThreeFinset.mp hs)
          exact ⟨h.1, h.2.1⟩
        · have h := (isTwoPartDiffModThree_twoPartMk (ne_of_gt hlt) hn₁ hn₂ hf₁ hf₂
            hsum).mp (mem_twoPartDiffModThreeFinset.mp hd)
          exact ⟨h.1, h.2.1⟩
      let s : StrictPosTuple 2 := StrictPosTuple.equivTwo.symm ⟨(n₂, n₁), hn₂, hlt⟩
      have hs0 : s 0 = n₂ := StrictPosTuple.equivTwo_symm_apply_zero _
      have hs1 : s 1 = n₁ := StrictPosTuple.equivTwo_symm_apply_one _
      have hn₁_le : n₁ ≤ n := by have := Nat.le_mul_of_pos_left n₁ hf₁; omega
      have hs_mem : s ∈ StrictPosTuple.boundedFinset 2 n := by
        rw [StrictPosTuple.mem_boundedFinset, Fin.forall_fin_two]
        exact ⟨hs0 ▸ le_trans (le_of_lt hlt) hn₁_le, hs1 ▸ hn₁_le⟩
      refine ⟨⟨s, (f₂ * n₂, f₁ * n₁)⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal]
        simp only [hs0, hs1, Nat.mul_div_cancel _ hn₂, Nat.mul_div_cancel _ hn₁]
        exact ⟨⟨hs_mem, by omega⟩, dvd_mul_left n₂ f₂, dvd_mul_left n₁ f₁, hndvd.2, hndvd.1⟩
      · apply Nat.Partition.ext
        simp [hs0, hs1, Nat.mul_div_cancel _ hn₁, Nat.mul_div_cancel _ hn₂]
    · obtain ⟨_, _, _, h3₀, h3₁⟩ := Finset.mem_filter.mp hskl
      have hlt : skl.1 0 < skl.1 1 := skl.1.strictMono (by decide : (0 : Fin 2) < 1)
      have hf₁ : 0 < skl.2.2 / skl.1 1 :=
        Nat.pos_of_ne_zero fun h : skl.2.2 / skl.1 1 = 0 ↦ h3₁ (h ▸ dvd_zero 3)
      have hf₂ : 0 < skl.2.1 / skl.1 0 :=
        Nat.pos_of_ne_zero fun h : skl.2.1 / skl.1 0 = 0 ↦ h3₀ (h ▸ dvd_zero 3)
      rw [modThreeSign_mul_of_not_dvd h3₀ h3₁]
      simp only [mem_twoPartSameModThreeFinset,
        isTwoPartSameModThree_twoPartMk (ne_of_gt hlt) (skl.1.one_le 1)
          (skl.1.one_le 0) hf₁ hf₂]
      by_cases hmod : (skl.2.1 / skl.1 0) % 3 = (skl.2.2 / skl.1 1) % 3
      · simp [hmod, h3₁, h3₀]
      · simp [hmod, Ne.symm hmod]
  rw [hbij, Finset.sum_union (disjoint_twoPartSameModThreeFinset_diff n)]
  have hs₁ : ∑ p ∈ twoPartSameModThreeFinset n,
      (if p ∈ twoPartSameModThreeFinset n then (1 : ℤ) else -1) =
      (twoPartSameModThreeCount n : ℤ) := by
    rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp]
    simp [twoPartSameModThreeCount_def]
  have hs₂ : ∑ p ∈ twoPartDiffModThreeFinset n,
      (if p ∈ twoPartSameModThreeFinset n then (1 : ℤ) else -1) =
      -(twoPartDiffModThreeCount n : ℤ) := by
    have hdisj := Finset.disjoint_left.mp (disjoint_twoPartSameModThreeFinset_diff n)
    rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_right fun hs ↦ hdisj hs hp]
    simp [twoPartDiffModThreeCount_def]
  rw [hs₁, hs₂, sub_eq_add_neg]

/-- Closed-form evaluation of $\mathrm{MO}(1, 2; n)$ for every $n \in \mathbb{N}$:
$\mathrm{MO}(1, 2; n) = \sigma_1(n / 3)$ if $3 \mid n$, and $0$ otherwise. -/
theorem macMahonCoeff_one_two (n : ℕ) :
    macMahonCoeff 1 2 n =
      if 3 ∣ n then (ArithmeticFunction.sigma 1 (n / 3) : ℤ) else 0 := by
  rw [macMahonCoeff_one_two_eq_twoPartCount_sub, twoPartSameModThreeCount_sub_diff]

/-- Formal power-series identity for $U_2(1, X) \in R\llbracket X \rrbracket$ over any commutative
ring $R$:
$$U_2(1, X) = \sum_{k \ge 1} \sigma_1(k)\, X^{3k}.$$ -/
theorem macMahonPowerSeries_one_two (R : Type*) [CommRing R] :
    macMahonPowerSeries R 1 2 =
      PowerSeries.mk fun n ↦
        if 3 ∣ n then (ArithmeticFunction.sigma 1 (n / 3) : R) else 0 := by
  ext n
  have hcast := coeff_macMahonPowerSeries_intCast R 1 2 n
  rw [Int.cast_one] at hcast
  rw [hcast, macMahonCoeff_one_two, PowerSeries.coeff_mk]
  split_ifs <;> simp

end FormalFactorAndCoeffBridge

section AnalyticGeneratingSeries

/-- On the open unit disk $\|q\| < 1$, the rational series
$\sum_{m=0}^\infty q^{3(m+1)} / (1 - q^{3(m+1)})^2$ converges absolutely. -/
theorem summable_pow_three_div_one_sub_sq {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ q ^ (3 * (m + 1)) / (1 - q ^ (3 * (m + 1))) ^ 2) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  refine (summable_macMahonTerm (-2 : ℂ) hq3).congr fun m ↦ ?_
  rw [macMahonTerm_def, ← pow_mul, ← pow_mul]; congr 1
  rw [show 3 * (2 * (m + 1)) = 2 * (3 * (m + 1)) by ring, mul_comm 2 (3 * (m + 1)), pow_mul]
  ring

private lemma hasSum_sigma_pow_three {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (ArithmeticFunction.sigma 1 (k + 1) : ℂ) * q ^ (3 * (k + 1)))
      (∑' m : ℕ, q ^ (3 * (m + 1)) / (1 - q ^ (3 * (m + 1))) ^ 2) := by
  set r : ℂ := q ^ 3
  have hr : ‖r‖ < 1 := by
    dsimp [r]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hlambert := TauCeti.hasSum_lambert (K := ℂ) (q := r) (w := 1) hr (by simpa using hr)
  simp only [mul_one, one_pow] at hlambert
  have hsigma_eq := tsum_pow_div_one_sub_eq_tsum_sigma hr 1
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (n : ℂ) ^ 1 * r ^ n / (1 - r ^ n)),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ (ArithmeticFunction.sigma 1 n : ℂ) * r ^ n)] at hsigma_eq
  simp only [pow_one, Nat.cast_add, Nat.cast_one] at hsigma_eq
  have hsum_sigma :
      Summable (fun k : ℕ ↦ (ArithmeticFunction.sigma 1 (k + 1) : ℂ) * r ^ (k + 1)) := by
    have hmaj : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * ‖r‖ ^ (k + 1)) := by
      have hs := (summable_nat_add_iff 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one 2 (r := ‖r‖)
          (by rwa [Real.norm_of_nonneg (norm_nonneg r)]))
      exact hs.congr fun k ↦ by push_cast; rfl
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]; gcongr
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 (k + 1)
  have hrhs : (∑' m : ℕ, q ^ (3 * (m + 1)) / (1 - q ^ (3 * (m + 1))) ^ 2) =
      ∑' k : ℕ, (ArithmeticFunction.sigma 1 (k + 1) : ℂ) * r ^ (k + 1) := by
    simp_rw [fun m : ℕ ↦ pow_mul q 3 (m + 1)]
    rw [← hlambert.tsum_eq]
    simpa [Nat.cast_add, Nat.cast_one] using hsigma_eq
  rw [hrhs]
  exact hsum_sigma.hasSum.congr_fun fun k ↦ by dsimp [r]; rw [← pow_mul]

/-- Analytic generating-series form of $P_0(n) - P_1(n)$ on the open unit disk $\|q\| < 1$:
$$\sum_{n=1}^\infty (P_0(n) - P_1(n))\, q^n = \sum_{m=1}^\infty \frac{q^{3m}}{(1 - q^{3m})^2}.$$ -/
theorem hasSum_twoPartSameModThreeCount_sub_diff {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
        ((twoPartSameModThreeCount (n + 1) : ℂ) -
          (twoPartDiffModThreeCount (n + 1) : ℂ)) * q ^ (n + 1))
      (∑' m : ℕ, q ^ (3 * (m + 1)) / (1 - q ^ (3 * (m + 1))) ^ 2) := by
  let emb : ℕ → ℕ := fun k ↦ 3 * k + 2
  have hemb : Function.Injective emb := fun i j h ↦ by dsimp [emb] at h; omega
  have hsupp : ∀ n ∉ Set.range emb,
      ((twoPartSameModThreeCount (n + 1) : ℂ) -
        (twoPartDiffModThreeCount (n + 1) : ℂ)) * q ^ (n + 1) = 0 := by
    intro n hn
    have hndvd : ¬ 3 ∣ (n + 1) := fun ⟨m, hm⟩ ↦ hn ⟨m - 1, by dsimp [emb]; omega⟩
    have hdiff := congrArg (Int.cast : ℤ → ℂ)
      (twoPartSameModThreeCount_sub_diff (n + 1))
    simp only [Int.cast_sub, Int.cast_natCast, ite_eq_right hndvd, Int.cast_zero] at hdiff
    rw [hdiff, zero_mul]
  rw [← hemb.hasSum_iff hsupp]
  refine (hasSum_sigma_pow_three hq).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, emb]
  rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega]
  have hdiff := congrArg (Int.cast : ℤ → ℂ)
    (twoPartSameModThreeCount_sub_diff (3 * (k + 1)))
  simp only [Int.cast_sub, Int.cast_natCast, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at hdiff
  rw [hdiff]

/-- Analytic evaluation of $U_2(1, q)$ on the open unit disk $\|q\| < 1$:
$$U_2(1, q) = \sum_{m=1}^\infty \frac{q^{3m}}{(1 - q^{3m})^2}.$$ -/
theorem macMahonSeries_one_two {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 1 2 q = ∑' m : ℕ, q ^ (3 * (m + 1)) / (1 - q ^ (3 * (m + 1))) ^ 2 := by
  have hmo := hasSum_macMahonCoeff (a := 1) (by simp) 2 hq
  rw [Int.cast_one] at hmo
  have hshift := (hasSum_nat_add_iff' 1).mpr hmo
  simp only [Finset.sum_range_one, macMahonCoeff_of_lt (by decide : 0 < 2), Int.cast_zero,
    zero_mul, sub_zero] at hshift
  have hpart := (hasSum_twoPartSameModThreeCount_sub_diff hq).congr_fun fun n ↦ by
    have hc := congrArg (Int.cast : ℤ → ℂ) (macMahonCoeff_one_two_eq_twoPartCount_sub (n + 1))
    simp only [Int.cast_sub, Int.cast_natCast] at hc
    rw [← hc]
  exact hshift.unique hpart

/-- Upper half-plane evaluation $U_2(1, e^{2\pi i \tau}) = \sum_{m=1}^\infty
q(\tau)^{3m} / (1 - q(\tau)^{3m})^2$ for every $\tau \in \mathbb{H}$. -/
theorem macMahonUpper_one_two (τ : ℍ) :
    macMahonUpper 1 2 τ =
      ∑' m : ℕ,
        Function.Periodic.qParam 1 τ ^ (3 * (m + 1)) /
          (1 - Function.Periodic.qParam 1 τ ^ (3 * (m + 1))) ^ 2 := by
  rw [macMahonUpper_apply]
  exact macMahonSeries_one_two (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

end AnalyticGeneratingSeries

end Papers.arxiv_2409_20400

end
