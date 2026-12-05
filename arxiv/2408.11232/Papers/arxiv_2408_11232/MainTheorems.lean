module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v1),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11232.HierarchyDefs

import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2408_11232.ElevenCosineBound
import Papers.arxiv_2408_11232.FiberUniformity
import Papers.arxiv_2408_11232.FirstSteps
import Papers.arxiv_2408_11232.SparseSupport
import Papers.arxiv_2408_11232.SumFreeFourier

/-!
# Main Classification Theorems and Higher-Order Evaluations in Prime Vector Spaces

This module completes the formalization of Christian Reiher and Sofia Zotova, *Large sum-free
sets in finite vector spaces I* (`arXiv:2408.11232v1`), proving the main classification theorems
(Section 1 and Section 5) and the level-two evaluations for primes $p = 6m - 1 \ge 11$
(Section 6.3):

1. **Structural dichotomy for large sum-free subsets (`\label{thm:2}`, Theorem 1.5)**:
   For any prime $p \ge 11$ with $p \equiv 2 \pmod{3}$ ($p = 6m - 1$, $m \ge 2$) and any
   dimension $n \ge 1$, every sum-free subset $A \subseteq \mathbb{F}_p^n$ of cardinality
   $|A| \ge \frac{1}{3}(p - 2)p^{n-1} = (2m - 1)p^{n-1}$ is either isomorphic up to
   automorphisms to a subset of the middle-third cuboid
   $\bigl[\frac{p+1}{3}, \frac{2p-1}{3}\bigr] \times \mathbb{F}_p^{n-1}$ or structured.
2. **Exact value of $\mathrm{sf}_1(\mathbb{F}_p^n)$ and characterization of
   $\widetilde{\mathrm{SF}}_1(\mathbb{F}_p^n)$ (`\label{thm:SF1}`, Theorem 1.4)**:
   For prime $p \ge 11$ with $p \equiv 2 \pmod{3}$ and $n \ge 1$,
   $\mathrm{sf}_1(\mathbb{F}_p^n) = \frac{p - 2}{3} p^{n-1}$ and
   $\widetilde{\mathrm{SF}}_1(\mathbb{F}_p^n)$ consists precisely of all structured subsets of
   $\mathbb{F}_p^n$.
3. **Second-level hierarchy values for $p = 6m - 1 \ge 11$ (Section 6.3)**:
   We prove $\mathrm{sf}_2(\mathbb{F}_{11}) = 0$,
   $\mathrm{sf}_2(\mathbb{F}_p) = \frac{p - 5}{3} = 2m - 2$ for prime $p = 6m - 1 \ge 17$, and
   $\mathrm{sf}_2(\mathbb{F}_p^n) = \frac{p - 2}{3} p^{n-1} - 1 = (2m - 1)p^{n-1} - 1$ for
   prime $p = 6m - 1 \ge 11$ and $n \ge 2$.

## Main declarations

- `Set.isAddAutSubiso_middleCuboid_or_isStructured_of_eq_six_mul_sub_one` and
  `Set.isAddAutSubiso_middleCuboid_or_isStructured`: Theorem 1.5.
- `ZMod.sumFreeHierarchyCard_one_fin_zmod_of_eq_six_mul_sub_one`,
  `ZMod.sumFreeHierarchyCard_one_fin_zmod`, and
  `Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff`: Theorem 1.4.
- `ZMod.sumFreeHierarchyCard_two_fin_one_eleven`,
  `ZMod.sumFreeHierarchyCard_two_fin_one_of_seventeen_le`, and
  `ZMod.sumFreeHierarchyCard_two_fin_zmod_of_two_le`: Section 6.3 evaluations of
  $\mathrm{sf}_2(\mathbb{F}_p^n)$.
- `ZMod.exists_nonCuboid_level_one_extremal_fin_two_zmod_eleven` and
  `ZMod.exists_level_two_sumFree_fin_two_zmod_eleven`: concrete non-vacuity witnesses in
  `Fin 2 → ZMod 11`.

## Source correspondence

Formalizes Theorem 1.4, Theorem 1.5, their Section 5
proof (`\label{sec:2}`, pp. 13–14), and Subsection 6.3 (`\label{sec:final}`, p. 15) of
`main.tex` (`arXiv:2408.11232v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open scoped BigOperators Finset Pointwise

/-! ### 1. Main Structural Dichotomy (Theorem 1.5) -/

namespace Set

section MainDichotomy

/-- **Theorem 1.5 (`\label{thm:2}`, `p = 6 * m - 1`, `2 ≤ m` form)**:
if `p = 6 * m - 1` (`2 ≤ m`) is prime, `1 ≤ n`, and `A : Set (Fin n → ZMod p)` is sum-free of size
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard`, then either `A` is isomorphic up to automorphisms to a
subset of `ZMod.middleCuboid p n` or `A` is structured. -/
theorem isAddAutSubiso_middleCuboid_or_isStructured_of_eq_six_mul_sub_one {p m n : ℕ}
    (hp : p.Prime) (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA_sf : A.IsSumFree)
    (hA_card : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard) :
    IsAddAutSubiso A (ZMod.middleCuboid p n) ∨ IsStructured A := by
  classical
  have hp11 : 11 ≤ p := by omega
  have hmod : p % 3 = 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hnot_sub, hnot_struct⟩ := hneither
  have hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
    (mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn).mpr ⟨hA_sf, hnot_sub⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt2
    have hn1_eq : n = 1 := by omega
    subst hn1_eq
    simp only [Nat.sub_self, pow_zero, mul_one] at hA_card
    rcases isAddAutSubiso_middleCuboid_or_isStructured_fin_one_of_eq_six_mul_sub_one hp hm hp_eq
        hA_sf (by
          have hle : A.ncard ≤ (p + 1) / 3 * p ^ (1 - 1) - 1 := by
            by_contra hge
            exact hnot_sub (IsAddAutIso.isAddAutSubiso
              (isAddAutIso_middleCuboid_of_isSumFree hp hmod le_rfl hA_sf (by omega)))
          have hdiv : (p + 1) / 3 = 2 * m := by omega
          simp only [Nat.sub_self, pow_zero, mul_one, hdiv] at hle
          omega) with hsub | hst
    · exact hnot_sub hsub
    · exact hnot_struct hst
  obtain ⟨φ, hφ_cos⟩ := ZMod.exists_linearEquiv_sum_fiber_cos_le hn hA_sf
  let e : (Fin n → ZMod p) ≃+ (Fin n → ZMod p) := φ.toAddEquiv
  let A' : Set (Fin n → ZMod p) := φ '' A
  have hAA' : IsAddAutIso A A' := ⟨e, rfl⟩
  have hA'_sf1 : A' ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
    (AddEquiv.mem_sumFreeHierarchy_image_iff (k := 1) e).mpr hA_sf1
  have hA'_sf : A'.IsSumFree := (IsAddAutIso.isSumFree_iff hAA').mp hA_sf
  have hA'_card_eq : A'.ncard = A.ncard := (IsAddAutIso.ncard_eq hAA').symm
  have hA'_card : (2 * m - 1) * p ^ (n - 1) ≤ A'.ncard := hA'_card_eq ▸ hA_card
  have hA'_not_struct : ¬ IsStructured A' := fun h ↦
    hnot_struct ((IsAddAutIso.isStructured_iff hAA').mpr h)
  have hempty_le : {k : ZMod p | ZMod.coordSlice hn A' k = ∅}.ncard ≤ 2 := by
    by_contra hgt2
    let E : Set (ZMod p) := {k : ZMod p | ZMod.coordSlice hn A' k = ∅}
    let I : Set (ZMod p) := {k : ZMod p | (ZMod.coordSlice hn A' k).Nonempty}
    have hE_compl : Eᶜ = I := by
      ext k
      exact Set.nonempty_iff_ne_empty.symm
    have hI_card : I.ncard ≤ p - 3 := by
      rw [← hE_compl, Set.ncard_compl E, Nat.card_zmod]
      change p - {k : ZMod p | ZMod.coordSlice hn A' k = ∅}.ncard ≤ p - 3
      omega
    have hIA' : ∀ x ∈ A', x ⟨0, hn⟩ ∈ I := fun x hx ↦
      (ZMod.nonempty_coordSlice_iff hn).mpr ⟨x, hx, rfl⟩
    exact hA'_not_struct
      (isStructured_of_mem_sumFreeHierarchy_one_of_support_le_of_eq_six_mul_sub_one hp hm hp_eq
        hn2 hA'_sf1 hA'_card hIA' hI_card)
  have hA'_lt_pow : A'.ncard < p ^ n := by
    have hlt := IsSumFree.ncard_lt_fintypeCard hA'_sf
    rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hlt
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · have hp11_eq : p = 11 := by omega
    subst hp11_eq
    let a : ZMod 11 → ℕ := fun k ↦ {x ∈ A' | x ⟨0, hn⟩ = k}.ncard
    have hS_sum : A'.ncard = ∑ k : ZMod 11, a k :=
      (ZMod.sum_ncard_fiber_eq_ncard hn A').symm
    have hfour11 :
        ∑ k : ZMod 11, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / 11) ≤
          -((A'.ncard : ℝ) ^ 2) / ((11 : ℝ) ^ n - (A'.ncard : ℝ)) := by
      rw [← hA'_card_eq] at hφ_cos
      simpa [A', a] using hφ_cos
    have hge11 := ZMod.eleven_mul_div_eight_le_sum_one_sub_cos hn hS_sum
      (by simpa using hA'_card) hA'_lt_pow hfour11
    have hempty11 : {k : ZMod 11 | {x ∈ A' | x ⟨0, Nat.zero_lt_of_lt hn2⟩ = k} = ∅}.ncard ≤ 2 := by
      have hset : {k : ZMod 11 | {x ∈ A' | x ⟨0, Nat.zero_lt_of_lt hn2⟩ = k} = ∅} =
          {k : ZMod 11 | ZMod.coordSlice hn A' k = ∅} := by
        ext k
        exact (ZMod.coordSlice_eq_empty_iff hn (A := A') (k := k)).symm
      rwa [hset]
    have hlt11 := ZMod.sum_Icc_one_sub_cos_mul_ncard_lt_eleven_div_eight hn2 hempty11 hA'_sf
      (by simpa using hA'_card)
    linarith
  · have hempty_p :
        {k : ZMod p | {x ∈ A' | x ⟨0, Nat.zero_lt_of_lt hn2⟩ = k} = ∅}.ncard ≤ 2 := by
      have hset : {k : ZMod p | {x ∈ A' | x ⟨0, Nat.zero_lt_of_lt hn2⟩ = k} = ∅} =
          {k : ZMod p | ZMod.coordSlice hn A' k = ∅} := by
        ext k
        exact (ZMod.coordSlice_eq_empty_iff hn (A := A') (k := k)).symm
      rwa [hset]
    obtain ⟨U, hU⟩ := ZMod.exists_sum_abs_ncard_fiber_sub_le hm hp_eq hp hn2 hA'_sf hA'_card
      hempty_p
    let a : ZMod p → ℕ := fun k ↦ {x ∈ A' | x ⟨0, hn⟩ = k}.ncard
    have hfour_p :
        ∑ k : ZMod p, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / (p : ℝ)) ≤
          -((A'.ncard : ℝ) ^ 2) / ((p : ℝ) ^ n - (A'.ncard : ℝ)) := by
      rw [← hA'_card_eq] at hφ_cos
      simpa [A', a] using hφ_cos
    exact ZMod.false_of_sum_cos_le_of_sum_abs_sub_le hm3 hp_eq hn hA'_card hA'_lt_pow hfour_p hU

/-- **Theorem 1.5 (`\label{thm:2}`, parameter-free `p ≥ 11`, `p % 3 = 2` form)**:
if `p ≥ 11` is prime with `p % 3 = 2` and `1 ≤ n`, then every sum-free subset
`A : Set (Fin n → ZMod p)` of cardinality `(p - 2) / 3 * p ^ (n - 1) ≤ A.ncard` is either
isomorphic up to automorphisms to a subset of `ZMod.middleCuboid p n` or structured. -/
theorem isAddAutSubiso_middleCuboid_or_isStructured {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} (hA_sf : A.IsSumFree)
    (hA_card : (p - 2) / 3 * p ^ (n - 1) ≤ A.ncard) :
    IsAddAutSubiso A (ZMod.middleCuboid p n) ∨ IsStructured A := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
  rw [hlo] at hA_card
  exact isAddAutSubiso_middleCuboid_or_isStructured_of_eq_six_mul_sub_one hp hm hp_eq hn hA_sf
    hA_card

end MainDichotomy

end Set

/-! ### 2. Level-One Sum-Free Number and Extremal Classification (Theorem 1.4) -/

namespace ZMod

/-- **Theorem 1.4 (`\label{thm:SF1}`, part 1, `p = 6 * m - 1`, `2 ≤ m` form)**:
for a prime `p = 6 * m - 1` (`2 ≤ m`) and `1 ≤ n`,
`sumFreeHierarchyCard (Fin n → ZMod p) 1 = (2 * m - 1) * p ^ (n - 1)`. -/
theorem sumFreeHierarchyCard_one_fin_zmod_of_eq_six_mul_sub_one {p m n : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hn : 1 ≤ n) :
    sumFreeHierarchyCard (Fin n → ZMod p) 1 = (2 * m - 1) * p ^ (n - 1) := by
  have hp11 : 11 ≤ p := by omega
  have hmod : p % 3 = 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · refine sumFreeHierarchyCard_le_of_forall fun A hA ↦ ?_
    by_contra hgt
    have hge : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard := by omega
    obtain ⟨hA_sf, hA_not_sub⟩ := (mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn).mp hA
    rcases Set.isAddAutSubiso_middleCuboid_or_isStructured_of_eq_six_mul_sub_one hp hm hp_eq hn
        hA_sf hge with hsub | hstruct
    · exact hA_not_sub hsub
    · have hcard_eq := Set.IsStructured.ncard_eq_of_eq_six_mul_sub_one hm hp_eq hstruct
      omega
  · let A₀ := canonicalVeryStructured p n ∅
    have hA₀_struct : Set.IsStructured A₀ :=
      Set.IsVeryStructured.isStructured (Set.isVeryStructured_canonicalVeryStructured hn (by simp))
    have hA₀_sf1 : A₀ ∈ sumFreeHierarchy (Fin n → ZMod p) 1 :=
      Set.IsStructured.mem_sumFreeHierarchy_one hp hp11 hmod hA₀_struct
    have hA₀_card : A₀.ncard = (2 * m - 1) * p ^ (n - 1) :=
      Set.IsStructured.ncard_eq_of_eq_six_mul_sub_one hm hp_eq hA₀_struct
    exact hA₀_card ▸ le_sumFreeHierarchyCard hA₀_sf1

/-- **Theorem 1.4 (`\label{thm:SF1}`, part 1, parameter-free form)**:
for a prime `p ≥ 11` with `p % 3 = 2` and `1 ≤ n`,
`sumFreeHierarchyCard (Fin n → ZMod p) 1 = (p - 2) / 3 * p ^ (n - 1)`. -/
theorem sumFreeHierarchyCard_one_fin_zmod {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 1 ≤ n) :
    sumFreeHierarchyCard (Fin n → ZMod p) 1 = (p - 2) / 3 * p ^ (n - 1) := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
  rw [hlo]
  exact sumFreeHierarchyCard_one_fin_zmod_of_eq_six_mul_sub_one hp hm hp_eq hn

end ZMod

namespace Set

/-- **Theorem 1.4 (`\label{thm:SF1}`, part 2)**:
for a prime `p ≥ 11` with `p % 3 = 2` and `1 ≤ n`, the collection
`extremalSumFreeHierarchy (Fin n → ZMod p) 1` consists precisely of all structured subsets of
`Fin n → ZMod p`. -/
theorem mem_extremalSumFreeHierarchy_one_fin_zmod_iff {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} :
    A ∈ extremalSumFreeHierarchy (Fin n → ZMod p) 1 ↔ IsStructured A := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hA
    obtain ⟨hA_sf1, hA_card⟩ := hA
    rw [ZMod.sumFreeHierarchyCard_one_fin_zmod hp hp11 hmod hn] at hA_card
    obtain ⟨hA_sf, hA_not_sub⟩ := (mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn).mp hA_sf1
    rcases isAddAutSubiso_middleCuboid_or_isStructured hp hp11 hmod hn hA_sf (by omega) with
      hsub | hstruct
    · exact False.elim (hA_not_sub hsub)
    · exact hstruct
  · intro hstruct
    refine ⟨IsStructured.mem_sumFreeHierarchy_one hp hp11 hmod hstruct, ?_⟩
    rw [IsStructured.ncard_eq hp hp11 hmod hstruct,
      ZMod.sumFreeHierarchyCard_one_fin_zmod hp hp11 hmod hn]

end Set

/-! ### 3. Level-Two Sum-Free Numbers for `p = 6 * m - 1 ≥ 11` (Section 6.3) -/

namespace ZMod

section SectionSixThree

private lemma zmod11_one_ne_zero : (1 : ZMod 11) ≠ 0 := by decide

private lemma zmod11_four_ne_zero : (4 : ZMod 11) ≠ 0 := by decide

private lemma zmod11_four_mem : (4 : ZMod 11) ∈ ({4, 5, 6, 7} : Finset (ZMod 11)) := by decide

private lemma zmod11_six_add_six : (6 : ZMod 11) + 6 = 1 := by decide

private lemma zmod11_pair_multiplier :
    ∀ c : ZMod 11, c ≠ 0 → c ≠ 1 → c ≠ 2 → c ≠ 6 →
      ∃ v : ZMod 11, v ≠ 0 ∧
        ((v ∈ ({4, 5, 6, 7} : Finset (ZMod 11)) ∧ v * c ∈ ({4, 5, 6, 7} : Finset (ZMod 11))) ∨
         (v ∈ ({3, 4, 5} : Finset (ZMod 11)) ∧ v * c ∈ ({3, 4, 5} : Finset (ZMod 11)))) := by
  decide

private lemma sumFree_zmod_eleven_card_le_two_covered {A : Set (ZMod 11)} (hA : A.IsSumFree)
    (hcard : A.ncard ≤ 2) :
    Set.IsAddAutSubiso A (iccSet 11 4 7) ∨ Set.IsAddAutSubiso A (iccSet 11 3 5) := by
  classical
  have hp11 : Nat.Prime 11 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  have hfin : A.toFinset.card ≤ 2 := by simpa [Set.ncard_eq_toFinset_card'] using hcard
  have hsf_fin : ∀ x ∈ A.toFinset, ∀ y ∈ A.toFinset, x + y ∉ A.toFinset := by
    intro x hx y hy hxy
    exact hA (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp hxy)
  have hcov : ∃ u : ZMod 11, u ≠ 0 ∧
      ((∀ x ∈ A.toFinset, u * x ∈ ({4, 5, 6, 7} : Finset (ZMod 11))) ∨
       (∀ x ∈ A.toFinset, u * x ∈ ({3, 4, 5} : Finset (ZMod 11)))) := by
    revert hfin hsf_fin
    generalize A.toFinset = S
    intro hfin hsf_fin
    rcases le_iff_lt_or_eq.mp hfin with hlt2 | heq2
    · obtain ⟨a, ha_sub⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨1, zmod11_one_ne_zero, Or.inl fun x hx ↦ ?_⟩
        have hx0 : x = 0 := Finset.mem_singleton.mp (ha_sub hx)
        rw [hx0] at hx
        exact False.elim (hsf_fin 0 hx 0 hx (by simpa using hx))
      · refine ⟨4 * a⁻¹, mul_ne_zero zmod11_four_ne_zero (inv_ne_zero ha0), Or.inl fun x hx ↦ ?_⟩
        have hxa : x = a := Finset.mem_singleton.mp (ha_sub hx)
        rw [hxa]
        have hmul : (4 : ZMod 11) * a⁻¹ * a = 4 := by
          rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
        rw [hmul]
        exact zmod11_four_mem
    · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp heq2
      have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; exact hsf_fin 0 (by simp) 0 (by simp) (by simp)
      have hb0 : b ≠ 0 := fun h0 ↦ by subst h0; exact hsf_fin 0 (by simp) 0 (by simp) (by simp)
      have hab1 : a + a ≠ b := fun h ↦ hsf_fin a (by simp) a (by simp) (by simp [h])
      have hab2 : b + b ≠ a := fun h ↦ hsf_fin b (by simp) b (by simp) (by simp [h])
      let c : ZMod 11 := a⁻¹ * b
      have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero ha0) hb0
      have hc1 : c ≠ 1 := fun h1 ↦ by
        have hb_eq : b = a := by
          calc b = (a * a⁻¹) * b := by rw [mul_inv_cancel₀ ha0, one_mul]
            _ = a * c := by simp [c, mul_assoc]
            _ = a * 1 := by rw [h1]
            _ = a := mul_one a
        exact hab_ne hb_eq.symm
      have hc2 : c ≠ 2 := fun h2 ↦ by
        have hb_eq : b = a + a := by
          have := congrArg (a * ·) h2
          simp only [c, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at this
          rw [this, mul_two]
        exact hab1 hb_eq.symm
      have hc6 : c ≠ 6 := fun h6 ↦ by
        have h2c : c + c = 1 := by rw [h6]; exact zmod11_six_add_six
        have := congrArg (a * ·) h2c
        simp only [mul_add, c, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, mul_one] at this
        exact hab2 this
      obtain ⟨v, hv0, hv_cases⟩ := zmod11_pair_multiplier c hc0 hc1 hc2 hc6
      refine ⟨v * a⁻¹, mul_ne_zero hv0 (inv_ne_zero ha0), ?_⟩
      have hmul_a : v * a⁻¹ * a = v := by
        rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      have hmul_b : v * a⁻¹ * b = v * c := by
        simp [c, mul_assoc]
      rcases hv_cases with ⟨hva, hvb⟩ | ⟨hva, hvb⟩
      · left
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rwa [hmul_a]
        · rwa [hmul_b]
      · right
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rwa [hmul_a]
        · rwa [hmul_b]
  obtain ⟨u, hu0, hu_mem⟩ := hcov
  rcases hu_mem with h47 | h35
  · left
    rw [isAddAutSubiso_iff_exists_mul_image hp11]
    refine ⟨u, hu0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx' := h47 x (Set.mem_toFinset.mpr hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h | h | h | h <;> rw [h]
    · exact natCast_mem_iccSet (a := 4) (b := 7) (by decide) (by decide)
    · exact natCast_mem_iccSet (a := 4) (b := 7) (by decide) (by decide)
    · exact natCast_mem_iccSet (a := 4) (b := 7) (by decide) (by decide)
    · exact natCast_mem_iccSet (a := 4) (b := 7) (by decide) (by decide)
  · right
    rw [isAddAutSubiso_iff_exists_mul_image hp11]
    refine ⟨u, hu0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx' := h35 x (Set.mem_toFinset.mpr hx)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h | h | h <;> rw [h]
    · exact natCast_mem_iccSet (a := 3) (b := 5) (by decide) (by decide)
    · exact natCast_mem_iccSet (a := 3) (b := 5) (by decide) (by decide)
    · exact natCast_mem_iccSet (a := 3) (b := 5) (by decide) (by decide)

/-- **Section 6.3 (`p = 11`, `n = 1`)**: `sumFreeHierarchyCard (Fin 1 → ZMod 11) 2 = 0`. -/
theorem sumFreeHierarchyCard_two_fin_one_eleven :
    sumFreeHierarchyCard (Fin 1 → ZMod 11) 2 = 0 := by
  have hp11 : Nat.Prime 11 := by decide
  rw [sumFreeHierarchyCard_eq_zero_iff_eq_empty (by decide : (1 : ℕ) ≤ 2)]
  ext A
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hA2
  have hA1 : A ∈ sumFreeHierarchy (Fin 1 → ZMod 11) 1 := hA2.1
  have hA_not1 : ¬ ∃ B ∈ extremalSumFreeHierarchy (Fin 1 → ZMod 11) 1, A ⊆ B := hA2.2
  obtain ⟨hA_sf, hA_not0⟩ := (mem_sumFreeHierarchy_one_fin_zmod_iff hp11 (by decide) le_rfl).mp hA1
  have hle : A.ncard ≤ sumFreeHierarchyCard (Fin 1 → ZMod 11) 1 := le_sumFreeHierarchyCard hA1
  rw [sumFreeHierarchyCard_one_fin_zmod hp11 (by decide) (by decide) le_rfl] at hle
  let ev : (Fin 1 → ZMod 11) ≃+ ZMod 11 :=
    { toFun := fun x ↦ x 0
      invFun := fun c _ ↦ c
      left_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hA₀_sf : (ev '' A).IsSumFree := ev.isSumFree_image_iff.mpr hA_sf
  have hA_ne3 : A.ncard ≠ sumFreeHierarchyCard (Fin 1 → ZMod 11) 1 := fun h_eq ↦
    hA_not1 ⟨A, ⟨hA1, h_eq⟩, Set.Subset.rfl⟩
  rw [sumFreeHierarchyCard_one_fin_zmod hp11 (by decide) (by decide) le_rfl] at hA_ne3
  have hle3 : (11 - 2) / 3 * 11 ^ (1 - 1) = 3 := by decide
  rw [hle3] at hle hA_ne3
  have hA₀_card : (ev '' A).ncard ≤ 2 := by
    rw [Set.ncard_image_of_injective A ev.injective]
    omega
  rcases sumFree_zmod_eleven_card_le_two_covered hA₀_sf hA₀_card with ⟨e₀, he47⟩ | ⟨e₀, he35⟩
  · apply hA_not0
    refine ⟨(ev.trans e₀).trans ev.symm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_middleCuboid_iff_of_one_le le_rfl]
    exact he47 ⟨x 0, ⟨x, hx, rfl⟩, rfl⟩
  · apply hA_not1
    have hsub35 : Set.IsAddAutSubiso A {x : Fin 1 → ZMod 11 | x 0 ∈ iccSet 11 3 5} := by
      refine ⟨(ev.trans e₀).trans ev.symm, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact he35 ⟨x 0, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨B, hB_iso, hAB⟩ := Set.isAddAutSubiso_iff_exists_superset.mp hsub35
    have hB_struct : Set.IsStructured B :=
      (Set.isStructured_fin_one_iff hp11 (by decide) (by decide)).mpr hB_iso
    exact ⟨B, (Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff hp11 (by decide) (by decide)
      le_rfl).mpr hB_struct, hAB⟩

private lemma mul_iccSet_step_dichotomy {p m : ℕ} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1)
    {u : ZMod p} {x y : ℕ} (hx1 : 2 * m - 1 ≤ x) (hx2 : x ≤ 4 * m - 1)
    (hy1 : 2 * m - 1 ≤ y) (hy2 : y ≤ 4 * m - 1) (hxy : (y : ZMod p) = (x : ZMod p) + u) :
    (u.val ≤ 2 * m ∧ y = x + u.val) ∨ (4 * m - 1 ≤ u.val ∧ x = y + (p - u.val)) := by
  have : NeZero p := ⟨by omega⟩
  have hv := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt (by omega : y < p), ZMod.val_add,
    ZMod.val_natCast_of_lt (by omega : x < p)] at hv
  have hult : u.val < p := ZMod.val_lt u
  by_cases hlt : x + u.val < p
  · rw [Nat.mod_eq_of_lt hlt] at hv
    left; exact ⟨by omega, hv⟩
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x + u.val),
      Nat.mod_eq_of_lt (by omega : x + u.val - p < p)] at hv
    right; exact ⟨by omega, by omega⟩

private lemma mul_iccSet_step_chain_bounds {p m a b lo L : ℕ} (hm : 2 ≤ m)
    (hp_eq : p = 6 * m - 1) (ha : 2 * m - 1 ≤ a) (hb : b ≤ 4 * m - 1) (hL : 1 ≤ L)
    {u : ZMod p} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hun1 : u ≠ -1)
    (hmem : ∀ i ≤ L, u * ((lo + i : ℕ) : ZMod p) ∈ iccSet p a b) :
    (u.val ≤ 2 * m ∧ 2 ≤ u.val ∧ L * u.val ≤ 2 * m) ∨
      (4 * m - 1 ≤ u.val ∧ 2 ≤ p - u.val ∧ L * (p - u.val) ≤ 2 * m) := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 < p := by omega
  have hval_ne0 : u.val ≠ 0 := fun hv ↦ hu0 ((ZMod.val_eq_zero u).mp hv)
  have hval_ne1 : u.val ≠ 1 := fun hv ↦ hu1 ((ZMod.val_eq_one h1p u).mp hv)
  have hval_nep1 : u.val ≠ p - 1 := fun hv ↦ hun1 <| by
    have hcast : ((u.val : ℕ) : ZMod p) = -1 := by
      rw [hv, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rwa [ZMod.natCast_zmod_val] at hcast
  have hult : u.val < p := ZMod.val_lt u
  let y : ℕ → ℕ := fun i ↦ (u * ((lo + i : ℕ) : ZMod p)).val
  have hy_bounds : ∀ i ≤ L, a ≤ y i ∧ y i ≤ b := fun i hi ↦
    (mem_iccSet_iff_val (by omega : b < p)).mp (hmem i hi)
  have hy_step : ∀ i < L,
      (u.val ≤ 2 * m ∧ y (i + 1) = y i + u.val) ∨
        (4 * m - 1 ≤ u.val ∧ y i = y (i + 1) + (p - u.val)) := by
    intro i hi
    have hbi := hy_bounds i (by omega)
    have hbi1 := hy_bounds (i + 1) (by omega)
    have hxy : ((y (i + 1) : ℕ) : ZMod p) = ((y i : ℕ) : ZMod p) + u := by
      dsimp only [y]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show lo + (i + 1) = (lo + i) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact mul_iccSet_step_dichotomy hm hp_eq (by omega) (by omega) (by omega) (by omega) hxy
  rcases hy_step 0 hL with ⟨hu_lo, _⟩ | ⟨hu_hi, _⟩
  · left
    have hchain : ∀ i ≤ L, y i = y 0 + i * u.val := by
      intro i hi
      induction i with
      | zero => simp
      | succ k ih =>
        have hsk := hy_step k (by omega)
        have hstep_k : y (k + 1) = y k + u.val := by
          rcases hsk with ⟨_, h⟩ | ⟨hhi, _⟩
          · exact h
          · omega
        rw [hstep_k, ih (by omega), Nat.add_mul, Nat.one_mul, add_assoc]
    have h0 := hy_bounds 0 (Nat.zero_le L)
    have hL_b := hy_bounds L le_rfl
    have hL_eq := hchain L le_rfl
    exact ⟨hu_lo, by omega, by omega⟩
  · right
    have hchain : ∀ i ≤ L, y 0 = y i + i * (p - u.val) := by
      intro i hi
      induction i with
      | zero => simp
      | succ k ih =>
        have hsk := hy_step k (by omega)
        have hstep_k : y k = y (k + 1) + (p - u.val) := by
          rcases hsk with ⟨hlo, _⟩ | ⟨_, h⟩
          · omega
          · exact h
        have ihk := ih (by omega)
        rw [Nat.add_mul, Nat.one_mul]
        omega
    have h0 := hy_bounds 0 (Nat.zero_le L)
    have hL_b := hy_bounds L le_rfl
    have hL_eq := hchain L le_rfl
    exact ⟨hu_hi, by omega, by omega⟩

private lemma not_mul_image_subset_iccSet_of_sub_two {p m : ℕ} (_hp : p.Prime) (hm : 3 ≤ m)
    (hp_eq : p = 6 * m - 1) {a b : ℕ} (ha : 2 * m - 1 ≤ a) (hb : b ≤ 4 * m - 1) :
    ∀ u : ZMod p, u ≠ 0 →
      ¬ ((u * ·) '' iccSet p (2 * m - 2) (4 * m - 5) ⊆ iccSet p a b) := by
  have : NeZero p := ⟨by omega⟩
  intro u hu hsub
  have hu0_mem : u * ((2 * m - 2 : ℕ) : ZMod p) ∈ iccSet p a b :=
    hsub ⟨((2 * m - 2 : ℕ) : ZMod p),
      natCast_mem_iccSet (a := 2 * m - 2) (b := 4 * m - 5) (le_refl _) (by omega), rfl⟩
  have h_u_cases : u = 1 ∨ u = -1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hu_ne1, hu_nen1⟩ := hnot
    have hmem : ∀ i ≤ 2 * m - 3, u * ((2 * m - 2 + i : ℕ) : ZMod p) ∈ iccSet p a b :=
      fun i hi ↦ hsub ⟨((2 * m - 2 + i : ℕ) : ZMod p),
        natCast_mem_iccSet (a := 2 * m - 2) (b := 4 * m - 5) (by omega) (by omega), rfl⟩
    rcases mul_iccSet_step_chain_bounds (by omega) hp_eq ha hb (by omega : 1 ≤ 2 * m - 3)
        hu hu_ne1 hu_nen1 hmem with ⟨_, hu2, hmul⟩ | ⟨_, hw2, hmul⟩
    · have h2L : (2 * m - 3) * 2 ≤ (2 * m - 3) * u.val := Nat.mul_le_mul_left _ hu2
      by_cases hm4 : 4 ≤ m
      · omega
      · have hm3 : m = 3 := by omega
        subst hm3
        have hp17 : p = 17 := by omega
        subst hp17
        have hu_val2 : u.val = 2 := by omega
        have hu_eq2 : u = 2 := by rw [← ZMod.natCast_zmod_val u, hu_val2]; norm_num
        have h7_mem : u * ((7 : ℕ) : ZMod 17) ∈ iccSet 17 a b :=
          hsub ⟨((7 : ℕ) : ZMod 17),
            natCast_mem_iccSet (a := 2 * 3 - 2) (b := 4 * 3 - 5) (by omega) (by omega), rfl⟩
        rw [hu_eq2] at h7_mem
        obtain ⟨hb_lo, hb_hi⟩ := (mem_iccSet_iff_val (by omega : b < 17)).mp h7_mem
        have hv14 : ((2 : ZMod 17) * ((7 : ℕ) : ZMod 17)).val = 14 := by decide
        rw [hv14] at hb_hi
        omega
    · have h2L : (2 * m - 3) * 2 ≤ (2 * m - 3) * (p - u.val) := Nat.mul_le_mul_left _ hw2
      by_cases hm4 : 4 ≤ m
      · omega
      · have hm3 : m = 3 := by omega
        subst hm3
        have hp17 : p = 17 := by omega
        subst hp17
        have hu_val15 : u.val = 15 := by omega
        have hu_eq15 : u = 15 := by rw [← ZMod.natCast_zmod_val u, hu_val15]; norm_num
        have h7_mem : u * ((7 : ℕ) : ZMod 17) ∈ iccSet 17 a b :=
          hsub ⟨((7 : ℕ) : ZMod 17),
            natCast_mem_iccSet (a := 2 * 3 - 2) (b := 4 * 3 - 5) (by omega) (by omega), rfl⟩
        rw [hu_eq15] at h7_mem
        obtain ⟨hb_lo, hb_hi⟩ := (mem_iccSet_iff_val (by omega : b < 17)).mp h7_mem
        have hv3 : ((15 : ZMod 17) * ((7 : ℕ) : ZMod 17)).val = 3 := by decide
        rw [hv3] at hb_lo
        omega
  rcases h_u_cases with rfl | rfl
  · obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp (by simpa using hu0_mem)
    have hval := congrArg ZMod.val hk
    rw [ZMod.val_natCast_of_lt (by omega : 2 * m - 2 < p),
      ZMod.val_natCast_of_lt (by omega : k < p)] at hval
    omega
  · have htop : (-1 : ZMod p) * ((2 * m - 2 : ℕ) : ZMod p) ∈ iccSet p a b := hu0_mem
    have hneg_val : (-1 : ZMod p) * ((2 * m - 2 : ℕ) : ZMod p) = ((4 * m + 1 : ℕ) : ZMod p) := by
      rw [neg_one_mul, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
        show 2 * m - 2 + (4 * m + 1) = p by omega, ZMod.natCast_self]
    rw [hneg_val] at htop
    obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp htop
    have hval := congrArg ZMod.val hk
    rw [ZMod.val_natCast_of_lt (by omega : 4 * m + 1 < p),
      ZMod.val_natCast_of_lt (by omega : k < p)] at hval
    omega

/-- **Section 6.3 (`p = 6 * m - 1 ≥ 17`, `n = 1`)**:
for a prime `p ≥ 17` with `p % 3 = 2`,
`sumFreeHierarchyCard (Fin 1 → ZMod p) 2 = (p - 5) / 3`. -/
theorem sumFreeHierarchyCard_two_fin_one_of_seventeen_le {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (hmod : p % 3 = 2) :
    sumFreeHierarchyCard (Fin 1 → ZMod p) 2 = (p - 5) / 3 := by
  obtain ⟨m, hm3, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp (by omega) hmod
  have hm : 3 ≤ m := by omega
  have hp11 : 11 ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · have hlt := sumFreeHierarchyCard_lt_pred (G := Fin 1 → ZMod p) (k := 2) (by decide)
    rw [sumFreeHierarchyCard_one_fin_zmod hp hp11 hmod le_rfl] at hlt
    by_cases hne2 : (sumFreeHierarchy (Fin 1 → ZMod p) 2).Nonempty
    · have h1 := hlt hne2
      simp only [Nat.sub_self, pow_zero, mul_one] at h1
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne2
      rw [(sumFreeHierarchyCard_eq_zero_iff_eq_empty (by decide : (1 : ℕ) ≤ 2)).mpr hne2]
      exact Nat.zero_le _
  · let J := iccSet p (2 * m - 2) (4 * m - 5)
    let A : Set (Fin 1 → ZMod p) := {x | x 0 ∈ J}
    let ev : (Fin 1 → ZMod p) ≃+ ZMod p :=
      { toFun := fun x ↦ x 0
        invFun := fun c _ ↦ c
        left_inv := fun x ↦ by ext i; rw [Subsingleton.elim i 0]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hA_img : ev '' A = J := by
      ext z
      refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨fun _ ↦ z, hz, rfl⟩⟩
    have hJ_sf : J.IsSumFree := isSumFree_iccSet_of_bounds (by omega) (by omega) (by omega)
    have hA_sf : A.IsSumFree := ev.isSumFree_image_iff.mp (hA_img ▸ hJ_sf)
    have hA_card : A.ncard = (p - 5) / 3 := by
      rw [← Set.ncard_image_of_injective A ev.injective, hA_img, ncard_iccSet (by omega) (by omega)]
      omega
    have hnot_sub_icc : ∀ a b : ℕ, 2 * m - 1 ≤ a → b ≤ 4 * m - 1 →
        ¬ Set.IsAddAutSubiso A {x : Fin 1 → ZMod p | x 0 ∈ iccSet p a b} := by
      intro a b ha hb ⟨e, he⟩
      let e₀ : ZMod p ≃+ ZMod p := (ev.symm.trans e).trans ev
      have he₀_sub : e₀ '' J ⊆ iccSet p a b := by
        rintro _ ⟨z, hz, rfl⟩
        exact he ⟨fun _ ↦ z, hz, rfl⟩
      have hsub_iso : Set.IsAddAutSubiso J (iccSet p a b) := ⟨e₀, he₀_sub⟩
      obtain ⟨u, hu, hu_sub⟩ := (isAddAutSubiso_iff_exists_mul_image hp).mp hsub_iso
      exact not_mul_image_subset_iccSet_of_sub_two hp hm hp_eq ha hb u hu hu_sub
    have hA_sf1 : A ∈ sumFreeHierarchy (Fin 1 → ZMod p) 1 := by
      rw [mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod le_rfl]
      refine ⟨hA_sf, ?_⟩
      have hmid_lo : (p + 1) / 3 = 2 * m := by omega
      have hmid_hi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
      have hcub : middleCuboid p 1 = {x : Fin 1 → ZMod p | x 0 ∈ iccSet p (2 * m) (4 * m - 1)} := by
        ext x
        rw [mem_middleCuboid_iff_of_one_le le_rfl, hmid_lo, hmid_hi]
        rfl
      rw [hcub]
      exact hnot_sub_icc (2 * m) (4 * m - 1) (by omega) (le_refl _)
    have hA_sf2 : A ∈ sumFreeHierarchy (Fin 1 → ZMod p) 2 := by
      refine ⟨hA_sf1, ?_⟩
      rintro ⟨B, hB_ext, hAB⟩
      have hB_struct : Set.IsStructured B :=
        (Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff hp hp11 hmod le_rfl).mp hB_ext
      have hB_iso := (Set.isStructured_fin_one_iff hp hp11 hmod).mp hB_struct
      have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
      have hhi : (2 * p - 7) / 3 = 4 * m - 3 := by omega
      rw [hlo, hhi] at hB_iso
      exact hnot_sub_icc (2 * m - 1) (4 * m - 3) (le_refl _) (by omega)
        (Set.IsAddAutSubiso.trans (Set.IsAddAutSubiso.of_subset hAB)
          (Set.IsAddAutIso.isAddAutSubiso hB_iso))
    exact hA_card ▸ le_sumFreeHierarchyCard hA_sf2

/-- **Section 6.3 (`p = 6 * m - 1 ≥ 11`, `n ≥ 2`)**:
for a prime `p ≥ 11` with `p % 3 = 2` and `2 ≤ n`,
`sumFreeHierarchyCard (Fin n → ZMod p) 2 = (p - 2) / 3 * p ^ (n - 1) - 1`. -/
theorem sumFreeHierarchyCard_two_fin_zmod_of_two_le {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 2 ≤ n) :
    sumFreeHierarchyCard (Fin n → ZMod p) 2 = (p - 2) / 3 * p ^ (n - 1) - 1 := by
  classical
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hn1 : 1 ≤ n := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · have hlt := sumFreeHierarchyCard_lt_pred (G := Fin n → ZMod p) (k := 2) (by decide)
    rw [sumFreeHierarchyCard_one_fin_zmod hp hp11 hmod hn1] at hlt
    by_cases hne2 : (sumFreeHierarchy (Fin n → ZMod p) 2).Nonempty
    · have h1 := hlt hne2
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne2
      rw [(sumFreeHierarchyCard_eq_zero_iff_eq_empty (by decide : (1 : ℕ) ≤ 2)).mpr hne2]
      exact Nat.zero_le _
  · let W := Fin (n - 1) → ZMod p
    let x₀ : W := Pi.single ⟨0, by omega⟩ 1
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h1 : x₀ ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
      simp [x₀] at h1
    have h2x₀_ne : (2 : ZMod p) • x₀ ≠ 0 := by
      intro h0
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have h20' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h20
        have hval := congrArg ZMod.val h20'
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      exact hx₀_ne ((smul_eq_zero.mp h0).resolve_left h2_ne)
    have h2x₀_ne_x₀ : (2 : ZMod p) • x₀ ≠ x₀ := by
      intro h
      have hsub : (2 : ZMod p) • x₀ - x₀ = 0 := sub_eq_zero.mpr h
      have hone : (1 : ZMod p) • x₀ = 0 := by
        calc (1 : ZMod p) • x₀ = ((2 : ZMod p) - 1) • x₀ := by norm_num
          _ = (2 : ZMod p) • x₀ - (1 : ZMod p) • x₀ := sub_smul _ _ _
          _ = (2 : ZMod p) • x₀ - x₀ := by rw [one_smul]
          _ = 0 := hsub
      rw [one_smul] at hone
      exact hx₀_ne hone
    let F : ZMod p → Set W := fun k ↦
      if k = ((2 * m - 1 : ℕ) : ZMod p) then {0, x₀}
      else if k ∈ iccSet p (2 * m) (4 * m - 3) then Set.univ
      else if k = ((4 * m - 2 : ℕ) : ZMod p) then ({0, x₀, (2 : ZMod p) • x₀} : Set W)ᶜ
      else ∅
    let A : Set (Fin n → ZMod p) := fiberUnion hn1 F
    have hc_disj1 : ((2 * m - 1 : ℕ) : ZMod p) ∉ iccSet p (2 * m) (4 * m - 3) := by
      intro h
      obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := mem_iccSet_iff.mp h
      have hval := congrArg ZMod.val hr
      rw [ZMod.val_natCast_of_lt (by omega : r < p),
        ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p)] at hval
      omega
    have hc_disj2 : ((4 * m - 2 : ℕ) : ZMod p) ∉ iccSet p (2 * m) (4 * m - 3) := by
      intro h
      obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := mem_iccSet_iff.mp h
      have hval := congrArg ZMod.val hr
      rw [ZMod.val_natCast_of_lt (by omega : r < p),
        ZMod.val_natCast_of_lt (by omega : 4 * m - 2 < p)] at hval
      omega
    have hc_disj3 : ((4 * m - 2 : ℕ) : ZMod p) ≠ ((2 * m - 1 : ℕ) : ZMod p) := by
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : 4 * m - 2 < p),
        ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p)] at hval
      omega
    have hF_supp : ∀ k : ZMod p, F k ≠ ∅ → k ∈ iccSet p (2 * m - 1) (4 * m - 2) := by
      intro k hk
      dsimp only [F] at hk
      split_ifs at hk with h1 h2 h3
      · rw [h1]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 2) (le_refl _) (by omega)
      · exact iccSet_mono (by omega) (by omega) h2
      · rw [h3]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 2) (by omega) (le_refl _)
      · exact False.elim (hk rfl)
    have hA_sf : A.IsSumFree := by
      intro x hx y hy hxy
      have hxF : (headTailLinearEquiv p hn1 x).2 ∈ F (x ⟨0, hn1⟩) := by
        simpa [headTailLinearEquiv_apply] using (mem_fiberUnion_iff.mp hx)
      have hyF : (headTailLinearEquiv p hn1 y).2 ∈ F (y ⟨0, hn1⟩) := by
        simpa [headTailLinearEquiv_apply] using (mem_fiberUnion_iff.mp hy)
      have hxyF : (headTailLinearEquiv p hn1 (x + y)).2 ∈ F ((x + y) ⟨0, hn1⟩) := by
        simpa [headTailLinearEquiv_apply] using (mem_fiberUnion_iff.mp hxy)
      have hx_ne : F (x ⟨0, hn1⟩) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_, hxF⟩
      have hy_ne : F (y ⟨0, hn1⟩) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_, hyF⟩
      have hxy_ne : F ((x + y) ⟨0, hn1⟩) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨_, hxyF⟩
      obtain ⟨r₁, ⟨hr₁1, hr₁2⟩, hr₁⟩ := mem_iccSet_iff.mp (hF_supp _ hx_ne)
      obtain ⟨r₂, ⟨hr₂1, hr₂2⟩, hr₂⟩ := mem_iccSet_iff.mp (hF_supp _ hy_ne)
      obtain ⟨r₃, ⟨hr₃1, hr₃2⟩, hr₃⟩ := mem_iccSet_iff.mp (hF_supp _ hxy_ne)
      have hsum_cast : ((r₁ + r₂ : ℕ) : ZMod p) = (r₃ : ZMod p) := by
        rw [Nat.cast_add, hr₁, hr₂, hr₃, Pi.add_apply]
      have hval : r₁ + r₂ = r₃ := by
        have hv := congrArg ZMod.val hsum_cast
        rw [ZMod.val_natCast_of_lt (by omega : r₃ < p)] at hv
        by_cases hlt : r₁ + r₂ < p
        · rw [ZMod.val_natCast_of_lt hlt] at hv
          exact hv
        · exfalso
          have hmod_eq : ((r₁ + r₂ : ℕ) : ZMod p).val = r₁ + r₂ - p := by
            rw [ZMod.val_natCast, Nat.mod_eq_sub_mod (by omega : p ≤ r₁ + r₂)]
            exact Nat.mod_eq_of_lt (by omega : r₁ + r₂ - p < p)
          rw [hmod_eq] at hv
          omega
      have hr₁_eq : r₁ = 2 * m - 1 := by omega
      have hr₂_eq : r₂ = 2 * m - 1 := by omega
      have hr₃_eq : r₃ = 4 * m - 2 := by omega
      have hx0 : x ⟨0, hn1⟩ = ((2 * m - 1 : ℕ) : ZMod p) := hr₁_eq ▸ hr₁.symm
      have hy0 : y ⟨0, hn1⟩ = ((2 * m - 1 : ℕ) : ZMod p) := hr₂_eq ▸ hr₂.symm
      have hxy0 : (x + y) ⟨0, hn1⟩ = ((4 * m - 2 : ℕ) : ZMod p) := hr₃_eq ▸ hr₃.symm
      rw [hx0] at hxF
      rw [hy0] at hyF
      rw [hxy0] at hxyF
      have hFx : F ((2 * m - 1 : ℕ) : ZMod p) = {0, x₀} := by simp [F]
      have hFxy : F ((4 * m - 2 : ℕ) : ZMod p) = ({0, x₀, (2 : ZMod p) • x₀} : Set W)ᶜ := by
        dsimp only [F]
        rw [ite_eq_right hc_disj3, ite_eq_right hc_disj2, ite_eq_left rfl]
      rw [hFx] at hxF hyF
      rw [hFxy, Set.mem_compl_iff] at hxyF
      have htail_add : (headTailLinearEquiv p hn1 (x + y)).2 =
          (headTailLinearEquiv p hn1 x).2 + (headTailLinearEquiv p hn1 y).2 :=
        map_add (LinearMap.snd (ZMod p) (ZMod p) W ∘ₗ (headTailLinearEquiv p hn1).toLinearMap) x y
      rw [htail_add] at hxyF
      apply hxyF
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxF hyF ⊢
      rcases hxF with h1 | h1 <;> rcases hyF with h2 | h2 <;> rw [h1, h2]
      · left; exact add_zero 0
      · right; left; exact zero_add x₀
      · right; left; exact add_zero x₀
      · right; right; exact (two_smul (ZMod p) x₀).symm
    have hW_card : Nat.card W = p ^ (n - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card]
    let c1 : ZMod p := ((2 * m - 1 : ℕ) : ZMod p)
    let c2 : ZMod p := ((4 * m - 2 : ℕ) : ZMod p)
    have hFc1 : (F c1).ncard = 2 := by
      have : F c1 = {0, x₀} := by simp [F, c1]
      rw [this, Set.ncard_pair hx₀_ne.symm]
    have hFc2 : (F c2).ncard = p ^ (n - 1) - 3 := by
      have h1 : F c2 = ({0, x₀, (2 : ZMod p) • x₀} : Set W)ᶜ := by
        dsimp only [F, c2]
        rw [ite_eq_right hc_disj3, ite_eq_right hc_disj2, ite_eq_left rfl]
      rw [h1, Set.ncard_compl, hW_card,
        Set.ncard_insert_of_notMem (by simp [hx₀_ne.symm, h2x₀_ne.symm]),
        Set.ncard_pair h2x₀_ne_x₀.symm]
    have hA_card : A.ncard = (p - 2) / 3 * p ^ (n - 1) - 1 := by
      rw [ncard_fiberUnion]
      let M : Finset (ZMod p) := (iccSet p (2 * m) (4 * m - 3)).toFinset
      have hM_card : M.card = 2 * m - 2 := by
        dsimp only [M]
        rw [← Set.ncard_eq_toFinset_card', ncard_iccSet (by omega) (by omega)]
        omega
      have hc1_not_M : c1 ∉ M := by simpa [M, c1] using hc_disj1
      have hc2_not_M : c2 ∉ M := by simpa [M, c2] using hc_disj2
      have hc12_ne : c1 ≠ c2 := hc_disj3.symm
      have hsum_out : ∑ k ∈ (Finset.univ : Finset (ZMod p)) \ (insert c1 (insert c2 M)),
          (F k).ncard = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, M,
          not_or, true_and] at hk
        obtain ⟨hk1, hk2, hkM⟩ := hk
        rw [Set.mem_toFinset] at hkM
        have hFk : F k = ∅ := by
          dsimp only [F]
          rw [ite_eq_right hk1, ite_eq_right hkM, ite_eq_right hk2]
        rw [hFk, Set.ncard_empty]
      have hsub_univ : insert c1 (insert c2 M) ⊆ (Finset.univ : Finset (ZMod p)) :=
        Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub_univ, hsum_out, zero_add,
        Finset.sum_insert (by simp [hc12_ne, hc1_not_M]),
        Finset.sum_insert (by simp [hc2_not_M])]
      have hFM : ∑ k ∈ M, (F k).ncard = (2 * m - 2) * p ^ (n - 1) := by
        have hterm : ∀ k ∈ M, (F k).ncard = p ^ (n - 1) := by
          intro k hk
          have hkI : k ∈ iccSet p (2 * m) (4 * m - 3) := by
            dsimp only [M] at hk
            exact Set.mem_toFinset.mp hk
          have hne1 : k ≠ c1 := fun h ↦ hc1_not_M (h ▸ hk)
          have hFk : F k = Set.univ := by
            dsimp only [F]
            rw [ite_eq_right hne1, ite_eq_left hkI]
          rw [hFk, Set.ncard_univ, hW_card]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hM_card, smul_eq_mul]
      rw [hFc1, hFc2, hFM]
      have hpow_ge : 3 ≤ p ^ (n - 1) := by
        calc 3 ≤ p := by omega
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      have hlo : (p - 2) / 3 = 2 * m - 1 := by omega
      rw [hlo]
      have hmul_split : (2 * m - 1) * p ^ (n - 1) = (2 * m - 2) * p ^ (n - 1) + p ^ (n - 1) := by
        rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, add_mul, one_mul]
      omega
    have hlin_icc : ∀ a b : ℕ, 2 * m - 1 ≤ a → b ≤ 4 * m - 1 →
        ∀ e : (Fin n → ZMod p) ≃+ (Fin n → ZMod p),
          e '' A ⊆ {x : Fin n → ZMod p | x ⟨0, hn1⟩ ∈ iccSet p a b} →
          (∀ z : Fin n → ZMod p, (e z) ⟨0, hn1⟩ = z ⟨0, hn1⟩) ∧
            iccSet p (2 * m - 1) (4 * m - 2) ⊆ iccSet p a b := by
      intro a b ha hb e he
      let f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
        LinearMap.proj ⟨0, hn1⟩ ∘ₗ (AddEquiv.toZModLinearEquiv p e).toLinearMap
      have hf_mem : ∀ z ∈ A, f z ∈ iccSet p a b := fun z hz ↦ he ⟨z, hz, rfl⟩
      let eb : Fin n → (Fin n → ZMod p) := fun j ↦ Pi.single j 1
      have hfe_zero : ∀ j : Fin n, j ≠ ⟨0, hn1⟩ → f (eb j) = 0 := by
        intro j hj
        let c_mid : ZMod p := ((2 * m : ℕ) : ZMod p)
        have hF_mid : F c_mid = Set.univ := by
          dsimp only [F]
          have hmem_mid : c_mid ∈ iccSet p (2 * m) (4 * m - 3) :=
            natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 3) (le_refl _) (by omega)
          have hne_c1 : c_mid ≠ ((2 * m - 1 : ℕ) : ZMod p) := fun h ↦
            hc_disj1 (h ▸ hmem_mid)
          rw [ite_eq_right hne_c1, ite_eq_left hmem_mid]
        let base := (headTailLinearEquiv p hn1).symm (c_mid, 0)
        have hline_mem : ∀ t : ZMod p, base + t • eb j ∈ A := by
          intro t
          rw [mem_fiberUnion_iff, headTailLinearEquiv_apply]
          have h0_eq : (base + t • eb j) ⟨0, hn1⟩ = c_mid := by
            dsimp only [base, eb]
            rw [Pi.add_apply, headTailLinearEquiv_symm_apply_zero, Pi.smul_apply,
              Pi.single_eq_of_ne hj.symm, smul_zero, add_zero]
          rw [h0_eq, hF_mid]
          exact Set.mem_univ _
        have hline_img : (fun t : ZMod p ↦ f base + t * f (eb j)) '' Set.univ ⊆ iccSet p a b := by
          rintro _ ⟨t, _, rfl⟩
          have hval : f (base + t • eb j) = f base + t * f (eb j) := by
            rw [map_add, map_smul, smul_eq_mul]
          change f base + t * f (eb j) ∈ iccSet p a b
          rw [← hval]
          exact hf_mem _ (hline_mem t)
        by_contra hfe_ne
        have hinj : Function.Injective (fun t : ZMod p ↦ f base + t * f (eb j)) := by
          intro t₁ t₂ h
          have hmul : t₁ * f (eb j) = t₂ * f (eb j) := add_left_cancel h
          exact mul_right_cancel₀ hfe_ne hmul
        obtain ⟨k_b, ⟨hk_ba, hk_bb⟩, _⟩ := mem_iccSet_iff.mp (hf_mem _ (hline_mem 0))
        have hab_le : a ≤ b := hk_ba.trans hk_bb
        have hncard_icc : (iccSet p a b).ncard = b + 1 - a :=
          ncard_iccSet hab_le (by omega : b < p)
        have hle : p ≤ b + 1 - a := by
          rw [Set.image_univ] at hline_img
          have hle0 := Set.ncard_le_ncard hline_img (Set.toFinite _)
          rwa [Set.ncard_range_of_injective hinj, Nat.card_zmod, hncard_icc] at hle0
        omega
      let μ : ZMod p := f (eb ⟨0, hn1⟩)
      have hfx_eq : ∀ z : Fin n → ZMod p, f z = μ * z ⟨0, hn1⟩ := by
        intro z
        have hz_sum : z = ∑ j : Fin n, z j • eb j := by
          ext k; simp [eb, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz_sum]
        rw [map_sum, Finset.sum_eq_single ⟨0, hn1⟩
          (fun j _ hj ↦ by rw [map_smul, hfe_zero j hj, smul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim), map_smul, smul_eq_mul, mul_comm]
      have hμ_ne : μ ≠ 0 := by
        intro hμ0
        have h1 : f (e.symm (eb ⟨0, hn1⟩)) = 1 := by simp [f, eb]
        rw [hfx_eq, hμ0, zero_mul] at h1
        exact zero_ne_one h1
      have hmul_sub : (μ * ·) '' iccSet p (2 * m - 1) (4 * m - 2) ⊆ iccSet p a b := by
        rintro _ ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, rfl⟩
        have hFk_ne : (F (k : ZMod p)).Nonempty := by
          dsimp only [F]
          split_ifs with h1 h2 h3
          · exact ⟨0, by simp⟩
          · exact ⟨0, Set.mem_univ _⟩
          · refine Set.nonempty_iff_ne_empty.mpr fun hcompl ↦ ?_
            have h3_card := congrArg Set.ncard hcompl
            rw [Set.ncard_compl, hW_card, Set.ncard_empty] at h3_card
            have hle3 : ({0, x₀, (2 : ZMod p) • x₀} : Set W).ncard ≤ 3 :=
              (Set.ncard_insert_le _ _).trans
                (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
            have hpow_gt : 3 < p ^ (n - 1) := by
              calc 3 < p := by omega
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
            omega
          · exfalso
            by_cases hk_1 : k = 2 * m - 1
            · exact h1 (by rw [hk_1])
            · by_cases hk_2 : k = 4 * m - 2
              · exact h3 (by rw [hk_2])
              · exact h2 (natCast_mem_iccSet (a := 2 * m) (b := 4 * m - 3)
                  (by omega) (by omega))
        obtain ⟨y, hy⟩ := hFk_ne
        let z := (headTailLinearEquiv p hn1).symm ((k : ZMod p), y)
        have hzA : z ∈ A := by
          rw [mem_fiberUnion_iff, LinearEquiv.apply_symm_apply]
          exact hy
        have hz0 : z ⟨0, hn1⟩ = (k : ZMod p) := headTailLinearEquiv_symm_apply_zero p hn1 _
        have hval : f z = μ * (k : ZMod p) := by rw [hfx_eq, hz0]
        change μ * (k : ZMod p) ∈ iccSet p a b
        rw [← hval]
        exact hf_mem z hzA
      have h_u_cases : μ = 1 ∨ μ = -1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨hμ1, hμn1⟩ := hnot
        have hmem : ∀ i ≤ 2 * m - 1, μ * ((2 * m - 1 + i : ℕ) : ZMod p) ∈ iccSet p a b :=
          fun i hi ↦ hmul_sub ⟨((2 * m - 1 + i : ℕ) : ZMod p),
            natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 2) (by omega) (by omega), rfl⟩
        rcases mul_iccSet_step_chain_bounds hm hp_eq ha hb (by omega : 1 ≤ 2 * m - 1)
            hμ_ne hμ1 hμn1 hmem with ⟨_, hu2, hmul⟩ | ⟨_, hw2, hmul⟩
        · have h2L : (2 * m - 1) * 2 ≤ (2 * m - 1) * μ.val := Nat.mul_le_mul_left _ hu2
          omega
        · have h2L : (2 * m - 1) * 2 ≤ (2 * m - 1) * (p - μ.val) := Nat.mul_le_mul_left _ hw2
          omega
      rcases h_u_cases with hμ_eq1 | hμ_eqn1
      · refine ⟨fun z ↦ ?_, fun x hx ↦ ?_⟩
        · have hfz := hfx_eq z
          rw [hμ_eq1, one_mul] at hfz
          exact hfz
        · have hmem1 : μ * x ∈ iccSet p a b := hmul_sub ⟨x, hx, rfl⟩
          rwa [hμ_eq1, one_mul] at hmem1
      · exfalso
        have hbot : (-1 : ZMod p) * ((2 * m - 1 : ℕ) : ZMod p) ∈ iccSet p a b := by
          have h1 := hmul_sub ⟨((2 * m - 1 : ℕ) : ZMod p),
            natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 2) (le_refl _) (by omega), rfl⟩
          rwa [hμ_eqn1] at h1
        have hneg_val : (-1 : ZMod p) * ((2 * m - 1 : ℕ) : ZMod p) = ((4 * m : ℕ) : ZMod p) := by
          rw [neg_one_mul, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
            show 2 * m - 1 + 4 * m = p by omega, ZMod.natCast_self]
        rw [hneg_val] at hbot
        obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp hbot
        have hval := congrArg ZMod.val hk
        rw [ZMod.val_natCast_of_lt (by omega : 4 * m < p),
          ZMod.val_natCast_of_lt (by omega : k < p)] at hval
        omega
    have hA_sf1 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 1 := by
      rw [mem_sumFreeHierarchy_one_fin_zmod_iff hp hmod hn1]
      refine ⟨hA_sf, ?_⟩
      have hmid_lo : (p + 1) / 3 = 2 * m := by omega
      have hmid_hi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
      have hcub : middleCuboid p n =
          {x : Fin n → ZMod p | x ⟨0, hn1⟩ ∈ iccSet p (2 * m) (4 * m - 1)} := by
        ext x
        rw [mem_middleCuboid_iff_of_one_le hn1, hmid_lo, hmid_hi]
        rfl
      rw [hcub]
      rintro ⟨e, he⟩
      have hsub_icc := (hlin_icc (2 * m) (4 * m - 1) (by omega) (le_refl _) e he).2
      have hmem_2m1 : ((2 * m - 1 : ℕ) : ZMod p) ∈ iccSet p (2 * m) (4 * m - 1) :=
        hsub_icc (natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 2) (le_refl _) (by omega))
      obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp hmem_2m1
      have hval := congrArg ZMod.val hk
      rw [ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p),
        ZMod.val_natCast_of_lt (by omega : k < p)] at hval
      omega
    have hA_sf2 : A ∈ sumFreeHierarchy (Fin n → ZMod p) 2 := by
      refine ⟨hA_sf1, ?_⟩
      rintro ⟨B, hB_ext, hAB⟩
      have hB_struct : Set.IsStructured B :=
        (Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff hp hp11 hmod hn1).mp hB_ext
      rw [Set.isStructured_iff_exists_prod_univ] at hB_struct
      obtain ⟨ℓ, h1ℓ, hℓn, C, hC_vs, eB, heB⟩ := hB_struct
      obtain ⟨_, P, -, eC, heC⟩ := hC_vs
      let s := splitFinLinearEquiv p hℓn
      let ψ : ((Fin ℓ → ZMod p) × (Fin (n - ℓ) → ZMod p)) ≃+ (Fin n → ZMod p) :=
        (AddEquiv.prodCongr eC (AddEquiv.refl _)).trans s.symm.toAddEquiv
      let φ : (Fin n → ZMod p) ≃+ (Fin n → ZMod p) := eB.toAddEquiv.trans ψ
      let Vℓ : Set (Fin ℓ → ZMod p) := canonicalVeryStructured p ℓ P
      let B' : Set (Fin n → ZMod p) := s.symm '' (Vℓ ×ˢ Set.univ)
      have hφB : φ '' B = B' := by
        ext w
        simp only [φ, ψ, B', Vℓ, Set.mem_image, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hpair : eB b ∈ C ×ˢ (Set.univ : Set (Fin (n - ℓ) → ZMod p)) := by
            rw [← heB]; exact ⟨b, hb, rfl⟩
          have hv : eC (eB b).1 ∈ Vℓ := by
            dsimp only [Vℓ]; rw [← heC]; exact ⟨(eB b).1, hpair.1, rfl⟩
          exact ⟨(eC (eB b).1, (eB b).2), ⟨hv, Set.mem_univ _⟩, rfl⟩
        · rintro ⟨⟨v, y⟩, ⟨hv, -⟩, rfl⟩
          have hv' : v ∈ eC '' C := by dsimp only [Vℓ] at hv; rw [heC]; exact hv
          obtain ⟨v₀, hv₀C, hv₀⟩ := hv'
          have hpair : (v₀, y) ∈ eB '' B := by rw [heB]; exact ⟨hv₀C, Set.mem_univ _⟩
          obtain ⟨b, hb, hbe⟩ := hpair
          refine ⟨b, hb, ?_⟩
          change s.symm (eC (eB b).1, (eB b).2) = s.symm (v, y)
          rw [hbe, hv₀]
      have hφA_sub : φ '' A ⊆ B' := hφB ▸ Set.image_mono hAB
      have hm_div : (p + 1) / 6 = m := by omega
      have hB'_icc : ∀ x ∈ B', x ⟨0, hn1⟩ ∈ iccSet p (2 * m - 1) (4 * m - 1) := by
        rintro _ ⟨⟨v, y⟩, ⟨hv, -⟩, rfl⟩
        have h0_eq : (s.symm (v, y)) ⟨0, hn1⟩ = v ⟨0, h1ℓ⟩ := by
          dsimp only [s]
          rw [splitFinLinearEquiv_symm_apply]
          have h0ℓ : (0 : ℕ) < ℓ := by omega
          simp [h0ℓ]
        rw [h0_eq]
        change (headTailLinearEquiv p h1ℓ v).1 ∈ iccSet p (2 * m - 1) (4 * m - 1)
        have hv' := (mem_canonicalVeryStructured_iff_of_one_le h1ℓ).mp hv
        dsimp only at hv'
        rw [hm_div] at hv'
        rcases hv' with ⟨h0, _⟩ | ⟨h0, _⟩ | hmid | ⟨h0, _⟩ | ⟨h0, _⟩
        · rw [h0]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 1) (le_refl _) (by omega)
        · rw [h0]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 1) (by omega) (by omega)
        · exact iccSet_mono (by omega) (by omega) hmid
        · rw [h0]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 1) (by omega) (by omega)
        · rw [h0]; exact natCast_mem_iccSet (a := 2 * m - 1) (b := 4 * m - 1) (by omega) (le_refl _)
      have hφ_sub : φ '' A ⊆
          {x : Fin n → ZMod p | x ⟨0, hn1⟩ ∈ iccSet p (2 * m - 1) (4 * m - 1)} :=
        fun _ hx ↦ hB'_icc _ (hφA_sub hx)
      have hφ_fst : ∀ z : Fin n → ZMod p, (φ z) ⟨0, hn1⟩ = z ⟨0, hn1⟩ :=
        (hlin_icc (2 * m - 1) (4 * m - 1) le_rfl (by omega) φ hφ_sub).1
      have hnl_ge2 : 2 ≤ p ^ (n - ℓ) := by
        let v₀ : Fin ℓ → ZMod p := (headTailLinearEquiv p h1ℓ).symm (c1, 0)
        let K₀ : Set (Fin n → ZMod p) := s.symm '' ({v₀} ×ˢ Set.univ)
        have hK₀_card : K₀.ncard = p ^ (n - ℓ) := by
          dsimp only [K₀]
          rw [Set.ncard_image_of_injective _ s.symm.injective, Set.ncard_prod,
            Set.ncard_singleton, one_mul, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        have hfibA_sub : φ '' {z ∈ A | z ⟨0, hn1⟩ = c1} ⊆ K₀ := by
          rintro _ ⟨z, ⟨hzA, hz0⟩, rfl⟩
          obtain ⟨⟨v, y⟩, ⟨hv, -⟩, hvy⟩ := hφA_sub ⟨z, hzA, rfl⟩
          have h0_eq : (s.symm (v, y)) ⟨0, hn1⟩ = v ⟨0, h1ℓ⟩ := by
            dsimp only [s]
            rw [splitFinLinearEquiv_symm_apply]
            have h0ℓ : (0 : ℕ) < ℓ := by omega
            simp [h0ℓ]
          have hvc1 : (headTailLinearEquiv p h1ℓ v).1 = c1 := by
            change v ⟨0, h1ℓ⟩ = c1
            rw [← h0_eq, hvy, hφ_fst z, hz0]
          have hv' := (mem_canonicalVeryStructured_iff_of_one_le h1ℓ).mp hv
          dsimp only at hv'
          rw [hm_div] at hv'
          have hvy0 : (headTailLinearEquiv p h1ℓ v).2 = 0 := by
            rcases hv' with ⟨_, hy0⟩ | ⟨h2m, _⟩ | hmid | ⟨h4m2, _⟩ | ⟨h4m1, _⟩
            · exact hy0
            · exfalso
              have hval := congrArg ZMod.val (hvc1.symm.trans h2m)
              rw [ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p),
                ZMod.val_natCast_of_lt (by omega : 2 * m < p)] at hval
              omega
            · exfalso
              obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp (hvc1 ▸ hmid)
              have hval := congrArg ZMod.val hk
              rw [ZMod.val_natCast_of_lt (by omega : k < p),
                ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p)] at hval
              omega
            · exact False.elim (hc_disj3 (hvc1.symm.trans h4m2).symm)
            · exfalso
              have hval := congrArg ZMod.val (hvc1.symm.trans h4m1)
              rw [ZMod.val_natCast_of_lt (by omega : 2 * m - 1 < p),
                ZMod.val_natCast_of_lt (by omega : 4 * m - 1 < p)] at hval
              omega
          have hv_eq : v = v₀ := by
            apply (headTailLinearEquiv p h1ℓ).injective
            rw [(headTailLinearEquiv p h1ℓ).apply_symm_apply]
            exact Prod.ext hvc1 hvy0
          exact ⟨(v₀, y), ⟨rfl, Set.mem_univ _⟩, by rw [← hv_eq, hvy]⟩
        have hcard_le := Set.ncard_le_ncard hfibA_sub (Set.toFinite K₀)
        rw [Set.ncard_image_of_injective _ φ.injective, ncard_fiber_fiberUnion hn1 F c1, hFc1,
          hK₀_card] at hcard_le
        exact hcard_le
      have hnl_le3 : p ^ (n - ℓ) ≤ 3 := by
        let v₁ : Fin ℓ → ZMod p := (headTailLinearEquiv p h1ℓ).symm (c2, 0)
        let K₁ : Set (Fin n → ZMod p) := s.symm '' ({v₁} ×ˢ Set.univ)
        let H : Set (Fin n → ZMod p) := {x : Fin n → ZMod p | x ⟨0, hn1⟩ = c2}
        have hK₁_card : K₁.ncard = p ^ (n - ℓ) := by
          dsimp only [K₁]
          rw [Set.ncard_image_of_injective _ s.symm.injective, Set.ncard_prod,
            Set.ncard_singleton, one_mul, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        have hH_card : H.ncard = p ^ (n - 1) := by
          dsimp only [H]
          have himg : (headTailLinearEquiv p hn1) '' H = {c2} ×ˢ (Set.univ : Set W) := by
            ext ⟨c, y⟩
            simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff,
              Set.mem_univ, and_true]
            constructor
            · rintro ⟨x, hx0, hxy⟩
              exact (congrArg Prod.fst hxy).symm.trans hx0
            · rintro rfl
              exact ⟨(headTailLinearEquiv p hn1).symm (c2, y),
                headTailLinearEquiv_symm_apply_zero p hn1 _,
                (headTailLinearEquiv p hn1).apply_symm_apply _⟩
          rw [← Set.ncard_image_of_injective H (headTailLinearEquiv p hn1).injective, himg,
            Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_univ, hW_card]
        have hK₁_sub : K₁ ⊆ H := by
          rintro _ ⟨⟨v, y⟩, ⟨rfl, -⟩, rfl⟩
          change (s.symm (v₁, y)) ⟨0, hn1⟩ = c2
          dsimp only [s]
          rw [splitFinLinearEquiv_symm_apply]
          have h0ℓ : (0 : ℕ) < ℓ := by omega
          simp only [h0ℓ, ↓reduceDIte]
          exact headTailLinearEquiv_symm_apply_zero p h1ℓ (c2, 0)
        have hv₁_notMem : v₁ ∉ Vℓ := by
          intro hv₁
          have hv' := (mem_canonicalVeryStructured_iff_of_one_le h1ℓ).mp hv₁
          dsimp only at hv'
          rw [hm_div, (headTailLinearEquiv p h1ℓ).apply_symm_apply] at hv'
          rcases hv' with ⟨h1, _⟩ | ⟨h2, _⟩ | hmid | ⟨_, hne0⟩ | ⟨h4, _⟩
          · exact hc_disj3 h1
          · have hval := congrArg ZMod.val h2
            rw [ZMod.val_natCast_of_lt (by omega : 4 * m - 2 < p),
              ZMod.val_natCast_of_lt (by omega : 2 * m < p)] at hval
            omega
          · obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := mem_iccSet_iff.mp hmid
            have hval := congrArg ZMod.val hk
            rw [ZMod.val_natCast_of_lt (by omega : k < p),
              ZMod.val_natCast_of_lt (by omega : 4 * m - 2 < p)] at hval
            omega
          · exact hne0 rfl
          · have hval := congrArg ZMod.val h4
            rw [ZMod.val_natCast_of_lt (by omega : 4 * m - 2 < p),
              ZMod.val_natCast_of_lt (by omega : 4 * m - 1 < p)] at hval
            omega
        have hfibA_sub : φ '' {z ∈ A | z ⟨0, hn1⟩ = c2} ⊆ H \ K₁ := by
          rintro _ ⟨z, ⟨hzA, hz0⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · change (φ z) ⟨0, hn1⟩ = c2
            rw [hφ_fst z, hz0]
          · rintro ⟨⟨v, y⟩, ⟨rfl, -⟩, hvy⟩
            obtain ⟨⟨v', y'⟩, ⟨hv', -⟩, hvy'⟩ := hφA_sub ⟨z, hzA, rfl⟩
            have heq_p : (v', y') = (v₁, y) := s.symm.injective (hvy'.trans hvy.symm)
            have hv_eq : v' = v₁ := congrArg Prod.fst heq_p
            exact hv₁_notMem (hv_eq ▸ hv')
        have hcard_le := Set.ncard_le_ncard hfibA_sub (Set.toFinite (H \ K₁))
        rw [Set.ncard_image_of_injective _ φ.injective, ncard_fiber_fiberUnion hn1 F c2, hFc2,
          Set.ncard_sdiff hK₁_sub, hH_card, hK₁_card] at hcard_le
        have hpow_le : p ^ (n - ℓ) ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
        have hpow_gt : 3 < p ^ (n - 1) := by
          calc 3 < p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      by_cases hnl0 : n - ℓ = 0
      · rw [hnl0, pow_zero] at hnl_ge2
        omega
      · have h1nl : 1 ≤ n - ℓ := Nat.one_le_iff_ne_zero.mpr hnl0
        have hpow_ge11 : 11 ≤ p ^ (n - ℓ) := by
          calc 11 ≤ p := hp11
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (n - ℓ) := Nat.pow_le_pow_right hp.pos h1nl
        omega
    exact hA_card ▸ le_sumFreeHierarchyCard hA_sf2

end SectionSixThree

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness in `Fin 2 → ZMod 11`: `canonicalVeryStructured 11 2 ∅` is a
non-cuboid extremal member of `extremalSumFreeHierarchy (Fin 2 → ZMod 11) 1` of size `33`. -/
theorem exists_nonCuboid_level_one_extremal_fin_two_zmod_eleven :
    ∃ A : Set (Fin 2 → ZMod 11),
      A.IsSumFree ∧
      ¬ Set.IsAddAutSubiso A (middleCuboid 11 2) ∧
      Set.IsStructured A ∧
      A ∈ extremalSumFreeHierarchy (Fin 2 → ZMod 11) 1 ∧
      A.ncard = 33 := by
  let A := canonicalVeryStructured 11 2 ∅
  have hp11 : Nat.Prime 11 := by decide
  have hstruct : Set.IsStructured A :=
    Set.IsVeryStructured.isStructured
      (Set.isVeryStructured_canonicalVeryStructured (by decide) (by simp))
  have hsf1 : A ∈ sumFreeHierarchy (Fin 2 → ZMod 11) 1 :=
    Set.IsStructured.mem_sumFreeHierarchy_one hp11 (by decide) (by decide) hstruct
  obtain ⟨hsf, hnot_sub⟩ :=
    (mem_sumFreeHierarchy_one_fin_zmod_iff hp11 (by decide) (by decide)).mp hsf1
  have hext : A ∈ extremalSumFreeHierarchy (Fin 2 → ZMod 11) 1 :=
    (Set.mem_extremalSumFreeHierarchy_one_fin_zmod_iff hp11 (by decide) (by decide) (by decide)).mpr
      hstruct
  have hcard : A.ncard = 33 := Set.IsStructured.ncard_eq hp11 (by decide) (by decide) hstruct
  exact ⟨A, hsf, hnot_sub, hstruct, hext, hcard⟩

/-- Concrete intended-domain witness in `Fin 2 → ZMod 11`: existence of an extremal level-two
sum-free subset `A ∈ extremalSumFreeHierarchy (Fin 2 → ZMod 11) 2` of cardinality `32`. -/
theorem exists_level_two_sumFree_fin_two_zmod_eleven :
    ∃ A : Set (Fin 2 → ZMod 11),
      A ∈ extremalSumFreeHierarchy (Fin 2 → ZMod 11) 2 ∧
      A.ncard = 32 := by
  have hcard2 : sumFreeHierarchyCard (Fin 2 → ZMod 11) 2 = 32 :=
    sumFreeHierarchyCard_two_fin_zmod_of_two_le (by decide) (by decide) (by decide) (by decide)
  obtain ⟨A, hA⟩ := exists_mem_extremalSumFreeHierarchy (G := Fin 2 → ZMod 11) (k := 2) (by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have hc0 := (sumFreeHierarchyCard_eq_zero_iff_eq_empty (by decide : (1 : ℕ) ≤ 2)).mpr h0
    omega)
  exact ⟨A, hA.1, hA.2.trans hcard2⟩

end ZMod

end Papers.arxiv_2408_11232

end
