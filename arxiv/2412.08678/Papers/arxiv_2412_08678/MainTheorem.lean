

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "A Picard
   little theorem for entire functions of matrices", arXiv:2412.08678,
   https://arxiv.org/abs/2412.08678, DOI: https://doi.org/10.4171/EM/562. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.EntireCalculusComposition
public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import Papers.arxiv_2412_08678.Auxiliary

import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Picard's Little Theorem for Entire Functions of Matrices (Theorem 1)

This module formalizes Section 3 (Theorem 1 `\label{rv}`) of Oleg Mushkarov and Nikolai Nikolov,
*"A Picard little theorem for entire functions of matrices"* (`Elem. Math.` 81 (2026), 34–39,
`arXiv:2412.08678`, DOI `10.4171/EM/562`) under standard Lean axioms:

1. **Exceptional Jordan locus (`S^f_a`)**: `exceptionalJordanSet n f a` is defined as
   `nonTrivialJordanSet n a \ Set.range (Matrix.entireEval f)`.
2. **Theorem 1 (`\label{rv}`, `main.tex:102-122`)**: complete four-case classification of
   `Set.range (Matrix.entireEval f)` for non-constant entire `f : ℂ → ℂ`:
   * (i) `theorem1_part1_omits`: if `f` omits `a`, `range (entireEval f) = (E_a)ᶜ`.
   * (ii) `theorem1_part2_surjective`: if `f` is surjective with no attained totally ramified
     values, `range (entireEval f) = Set.univ`.
   * (iii) `theorem1_part3_one_ramified` (unconditional for all `n : ℕ`),
     `theorem1_part3_nonempty` (`n ≥ 2`), `theorem1_part3_dim_one_empty_counterexample` (`n = 1`
     errata witness), and `theorem1_part3_dim_two` (`n = 2`).
   * (iv) `theorem1_part4_two_ramified` (for all `n : ℕ`), `theorem1_part4_ge_three` (`n ≥ 3`),
     and `theorem1_part4_dim_two` (`n = 2`).
3. **Joint non-vacuity**: `theorem1_joint_nonvacuity` (`Complex.exp`, `id`, `fun z ↦ z ^ 2` for
   `n = 2` and `n = 3`, and `Complex.sin` for `n = 2` and `n = 3`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.08678`):
* Section 1 (`main.tex:102-122`) & Section 3 (`main.tex:271-305`).

## Formalization Notes

See `README.md#formalization-notes` (#1–#4).
-/

public section

namespace Papers.arxiv_2412_08678

/-! ### Section 1 & 3: The Exceptional Jordan Locus `S^f_a` and Theorem 1 -/

section TheoremOne

/-- The exceptional Jordan locus `S^f_a` of `n × n` complex matrices in `nonTrivialJordanSet n a`
(`S_a`) omitted by `Matrix.entireEval f`. -/
noncomputable def exceptionalJordanSet (n : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  nonTrivialJordanSet n a \ Set.range (Matrix.entireEval f)

/-- Definitional expansion of `exceptionalJordanSet`. -/
theorem exceptionalJordanSet_def (n : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    exceptionalJordanSet n f a =
      nonTrivialJordanSet n a \ Set.range (Matrix.entireEval f) := by
  rfl

/-- Membership characterization for `exceptionalJordanSet`. -/
@[simp, grind =]
theorem mem_exceptionalJordanSet_iff {n : ℕ} {f : ℂ → ℂ} {a : ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ exceptionalJordanSet n f a ↔
      A ∈ nonTrivialJordanSet n a ∧ A ∉ Set.range (Matrix.entireEval f) := by
  rfl

private lemma exists_ne_of_not_const {f : ℂ → ℂ} (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) :
    ∃ z w : ℂ, f z ≠ f w := by
  by_contra! h
  exact hnc ⟨f 0, fun w ↦ (h 0 w).symm⟩

private lemma surjective_of_attainedTotallyRamifiedValues_nonempty {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ}
    (ha : Complex.IsAttainedTotallyRamified f a) : Function.Surjective f := by
  intro μ
  by_contra! hno
  exact fact7_not_isAttainedTotallyRamified_of_omits hf hnc hno a ha

private lemma exists_deriv_ne_zero_of_not_attainedTotallyRamified {f : ℂ → ℂ} {μ : ℂ}
    (hAtt : ∃ z : ℂ, f z = μ) (hNot : ¬ Complex.IsAttainedTotallyRamified f μ) :
    ∃ z : ℂ, f z = μ ∧ deriv f z ≠ 0 := by
  rw [Complex.isAttainedTotallyRamified_iff] at hNot
  push Not at hNot
  exact hNot hAtt

private lemma ne_const_of_not_const {f : ℂ → ℂ} (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) (a : ℂ) :
    f ≠ fun _ ↦ a :=
  fun heq ↦ hnc ⟨a, fun z ↦ congrFun heq z⟩

/-- **Theorem 1 (i) (`main.tex:105-106`)**: if a non-constant entire function `f : ℂ → ℂ` omits
`a : ℂ`, then `Set.range (Matrix.entireEval f) = (eigenvalueMatrixSet n a)ᶜ`. -/
theorem theorem1_part1_omits {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ} (ha : ∀ z, f z ≠ a) :
    Set.range (Matrix.entireEval f :
        Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      (eigenvalueMatrixSet n a)ᶜ := by
  ext A
  simp only [Set.mem_range, Set.mem_compl_iff]
  refine ⟨?_, fun hnotEig ↦ ?_⟩
  · rintro ⟨X, rfl⟩
    exact not_mem_eigenvalueMatrixSet_entireEval_of_omits hf ha X
  · refine exists_entireEval_eq_of_jordanBlock_hyp hf A fun μ hμ ↦ Or.inl ?_
    have hne_a : μ ≠ a := by
      rintro rfl
      exact hnotEig hμ
    have hsub :=
      Complex.subsingleton_compl_range_of_differentiable hf (exists_ne_of_not_const hnc)
    have ha_not : a ∈ (Set.range f)ᶜ := by
      rintro ⟨z, hz⟩
      exact ha z hz
    have hμ_mem : μ ∈ Set.range f := by
      by_contra hμ_not
      exact hne_a (hsub hμ_not ha_not)
    exact exists_deriv_ne_zero_of_not_attainedTotallyRamified hμ_mem
      (fact7_not_isAttainedTotallyRamified_of_omits hf hnc ha μ)

/-- **Theorem 1 (ii) (`main.tex:108-109`)**: if an entire function `f : ℂ → ℂ` is surjective and
has no attained totally ramified values, then `Set.range (Matrix.entireEval f) = Set.univ`. -/
theorem theorem1_part2_surjective {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsurj : Function.Surjective f) (hno : Complex.attainedTotallyRamifiedValues f = ∅) :
    Set.range (Matrix.entireEval f :
        Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      Set.univ := by
  ext A
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine exists_entireEval_eq_of_jordanBlock_hyp hf A fun μ _ ↦ Or.inl ?_
  have hnot_ram : ¬ Complex.IsAttainedTotallyRamified f μ := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hno]
    exact Set.notMem_empty μ
  exact exists_deriv_ne_zero_of_not_attainedTotallyRamified (hsurj μ) hnot_ram

/-- **Theorem 1 (iii), unconditional claims for all `n : ℕ` (`main.tex:111-115`)**: if a
non-constant entire function `f : ℂ → ℂ` has a single attained totally ramified value `a`, then:
* `Set.range (Matrix.entireEval f) = (exceptionalJordanSet n f a)ᶜ`;
* `exceptionalJordanSet n f a ⊆ nonTrivialJordanSet n a`;
* `exceptionalJordanSet n f a = nonTrivialJordanSet n a` if and only if every root of
  `f(z) = a` has zero multiplicity at least `n`.
(Non-emptiness `∅ ≠ S^f_a` requires `2 ≤ n`, isolated in `theorem1_part3_nonempty` and
counterexampled at `n = 1` in `theorem1_part3_dim_one_empty_counterexample`.) -/
theorem theorem1_part3_one_ramified {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ}
    (hrv : Complex.attainedTotallyRamifiedValues f = {a}) :
    Set.range (Matrix.entireEval f :
          Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
        (exceptionalJordanSet n f a)ᶜ ∧
      exceptionalJordanSet n f a ⊆ nonTrivialJordanSet n a ∧
      (exceptionalJordanSet n f a = nonTrivialJordanSet n a ↔
        ∀ z : ℂ, f z = a → n ≤ ValueDistribution.zeroMultiplicity (fun w ↦ f w - a) z) := by
  have ha_ram : Complex.IsAttainedTotallyRamified f a := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hrv]
    exact Set.mem_singleton a
  have hsurj : Function.Surjective f :=
    surjective_of_attainedTotallyRamifiedValues_nonempty hf hnc ha_ram
  have hne_a : f ≠ fun _ ↦ a := ne_const_of_not_const hnc a
  refine ⟨?_, Set.sdiff_subset, ?_⟩
  · ext A
    simp only [Set.mem_compl_iff, mem_exceptionalJordanSet_iff, not_and, not_not]
    refine ⟨fun hA _ ↦ hA, fun hnotS ↦ ?_⟩
    by_cases hA_S : A ∈ nonTrivialJordanSet n a
    · exact hnotS hA_S
    · refine exists_entireEval_eq_of_jordanBlock_hyp hf A fun μ _ ↦ ?_
      by_cases hμa : μ = a
      · subst hμa
        exact Or.inr ⟨hsurj μ, hA_S⟩
      · refine Or.inl (exists_deriv_ne_zero_of_not_attainedTotallyRamified (hsurj μ) ?_)
        rw [← Complex.mem_attainedTotallyRamifiedValues, hrv, Set.mem_singleton_iff]
        exact hμa
  · refine ⟨fun heq z hfz ↦ ?_, fun hge ↦ ?_⟩
    · by_contra! hlt
      have hmemS :=
        entireEval_upperJordanBlock_mem_nonTrivialJordanSet_of_mult_lt hf hne_a hfz hlt
      rw [← heq, mem_exceptionalJordanSet_iff] at hmemS
      exact hmemS.2 ⟨Matrix.upperJordanBlock n z, rfl⟩
    · ext A
      rw [mem_exceptionalJordanSet_iff]
      refine ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, ?_⟩⟩
      rintro ⟨X, rfl⟩
      exact not_mem_nonTrivialJordanSet_entireEval_of_forall_mult_ge hf hne_a hge X hA

/-- **Theorem 1 (iii), non-emptiness for `n ≥ 2` (`main.tex:112-113`)**: when `n ≥ 2`,
`Matrix.upperJordanBlock n a ∈ exceptionalJordanSet n f a`, so `exceptionalJordanSet n f a` is
non-empty. -/
theorem theorem1_part3_nonempty {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a : ℂ} (ha : Complex.IsAttainedTotallyRamified f a) :
    (exceptionalJordanSet n f a).Nonempty := by
  refine ⟨Matrix.upperJordanBlock n a, ?_⟩
  rw [mem_exceptionalJordanSet_iff]
  exact ⟨(upperJordanBlock_mem_nonTrivialJordanSet_iff a a n).mpr ⟨rfl, hn⟩,
    entireEval_upperJordanBlock_notMem_range hn hf ha⟩

/-- Counterexample falsifying `∅ ≠ S^f_a` in Theorem 1 (iii) (`main.tex:113`) at `n = 1`:
for `f(z) = z ^ 2`, `attainedTotallyRamifiedValues f = {0}`, yet for `n = 1` the image of
`Matrix.entireEval f` is all of `M_1(ℂ)` and `exceptionalJordanSet 1 f 0 = ∅`
(`README.md#formalization-notes` #4). -/
theorem theorem1_part3_dim_one_empty_counterexample :
    let f : ℂ → ℂ := fun z ↦ z ^ 2
    Differentiable ℂ f ∧
      (¬ ∃ c : ℂ, ∀ z, f z = c) ∧
      Complex.attainedTotallyRamifiedValues f = {0} ∧
      Set.range (Matrix.entireEval f :
        Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = Set.univ ∧
      exceptionalJordanSet 1 f 0 = ∅ := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  have hf : Differentiable ℂ f := differentiable_pow 2
  have hnc : ¬ ∃ c : ℂ, ∀ z, f z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    norm_num [f] at h0 h1
    exact (by norm_num : (0 : ℂ) ≠ 1) (h0.trans h1.symm)
  have hrv : Complex.attainedTotallyRamifiedValues f = {0} := by
    ext a
    rw [Complex.mem_attainedTotallyRamifiedValues, Complex.isAttainedTotallyRamified_iff,
      Set.mem_singleton_iff]
    have hderiv (z : ℂ) : deriv f z = 2 * z := by simp [f]
    simp_rw [hderiv]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, rfl⟩, hd⟩
      have h0 := hd z rfl
      have hz0 : z = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      simp [f, hz0]
    · rintro rfl
      refine ⟨⟨0, by norm_num [f]⟩, fun z hz ↦ ?_⟩
      have hz0 : z = 0 := sq_eq_zero_iff.mp hz
      simp [hz0]
  have hp3 := theorem1_part3_one_ramified (n := 1) hf hnc hrv
  have hemp : exceptionalJordanSet 1 f 0 = ∅ :=
    Set.eq_empty_of_subset_empty (hp3.2.1.trans (nonTrivialJordanSet_one 0).le)
  have hrange : Set.range (Matrix.entireEval f :
      Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) = Set.univ := by
    rw [hp3.1, hemp, Set.compl_empty]
  exact ⟨hf, hnc, hrv, hrange, hemp⟩

/-- **Theorem 1 (iii), dimension `n = 2` (`main.tex:115`)**: for `n = 2` and a single attained
totally ramified value `a`, `exceptionalJordanSet 2 f a = nonTrivialJordanSet 2 a`. -/
theorem theorem1_part3_dim_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) {a : ℂ}
    (hrv : Complex.attainedTotallyRamifiedValues f = {a}) :
    exceptionalJordanSet 2 f a = nonTrivialJordanSet 2 a := by
  have ha_ram : Complex.IsAttainedTotallyRamified f a := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hrv]
    exact Set.mem_singleton a
  have hmult := ((Complex.isAttainedTotallyRamified_iff_zeroMultiplicity hf
    (ne_const_of_not_const hnc a)).mp ha_ram).2
  exact (theorem1_part3_one_ramified (n := 2) hf hnc hrv).2.2.mpr hmult

private lemma ramified_pair_of_attained_eq {f : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (hrv : Complex.attainedTotallyRamifiedValues f = {a, b}) :
    Complex.IsAttainedTotallyRamified f a ∧
      Complex.IsAttainedTotallyRamified f b ∧
      ¬ ∃ c : ℂ, ∀ z, f z = c := by
  have ha_ram : Complex.IsAttainedTotallyRamified f a := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hrv]
    exact Set.mem_insert a {b}
  have hb_ram : Complex.IsAttainedTotallyRamified f b := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hrv]
    exact Set.mem_insert_of_mem a (Set.mem_singleton b)
  exact ⟨ha_ram, hb_ram, Complex.nonconst_of_two_attainedTotallyRamified hab ha_ram hb_ram⟩

/-- **Theorem 1 (iv) (`main.tex:117-119`)**: if an entire function `f : ℂ → ℂ` has two distinct
attained totally ramified values `a ≠ b`, then `Set.range (Matrix.entireEval f)` equals
`(exceptionalJordanSet n f a ∪ exceptionalJordanSet n f b)ᶜ` (for `n ≤ 1`,
`nonTrivialJordanSet n _ = ∅`, so the image is `Set.univ`). -/
theorem theorem1_part4_two_ramified {n : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (hrv : Complex.attainedTotallyRamifiedValues f = {a, b}) :
    Set.range (Matrix.entireEval f :
        Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) =
      (exceptionalJordanSet n f a ∪ exceptionalJordanSet n f b)ᶜ := by
  obtain ⟨ha_ram, _, hnc⟩ := ramified_pair_of_attained_eq hab hrv
  have hsurj : Function.Surjective f :=
    surjective_of_attainedTotallyRamifiedValues_nonempty hf hnc ha_ram
  ext A
  simp only [Set.mem_compl_iff, Set.mem_union, mem_exceptionalJordanSet_iff, not_or, not_and,
    not_not]
  refine ⟨fun hA ↦ ⟨fun _ ↦ hA, fun _ ↦ hA⟩, fun ⟨hnotA, hnotB⟩ ↦ ?_⟩
  by_cases hA_Sa : A ∈ nonTrivialJordanSet n a
  · exact hnotA hA_Sa
  · by_cases hA_Sb : A ∈ nonTrivialJordanSet n b
    · exact hnotB hA_Sb
    · refine exists_entireEval_eq_of_jordanBlock_hyp hf A fun μ _ ↦ ?_
      by_cases hμa : μ = a
      · subst hμa
        exact Or.inr ⟨hsurj μ, hA_Sa⟩
      · by_cases hμb : μ = b
        · subst hμb
          exact Or.inr ⟨hsurj μ, hA_Sb⟩
        · refine Or.inl (exists_deriv_ne_zero_of_not_attainedTotallyRamified (hsurj μ) ?_)
          rw [← Complex.mem_attainedTotallyRamifiedValues, hrv, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact not_or.mpr ⟨hμa, hμb⟩

/-- **Theorem 1 (iv), dimensions `n ≥ 3` (`main.tex:119-120`)**: for `n ≥ 3` and two distinct
attained totally ramified values `a ≠ b`, both `exceptionalJordanSet n f a` and
`exceptionalJordanSet n f b` are non-empty proper subsets of `nonTrivialJordanSet n a`
and `nonTrivialJordanSet n b`. -/
theorem theorem1_part4_ge_three {n : ℕ} (hn : 3 ≤ n) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b : ℂ} (hab : a ≠ b) (hrv : Complex.attainedTotallyRamifiedValues f = {a, b}) :
    (exceptionalJordanSet n f a).Nonempty ∧
      exceptionalJordanSet n f a ⊂ nonTrivialJordanSet n a ∧
      (exceptionalJordanSet n f b).Nonempty ∧
      exceptionalJordanSet n f b ⊂ nonTrivialJordanSet n b := by
  obtain ⟨ha_ram, hb_ram, hnc⟩ := ramified_pair_of_attained_eq hab hrv
  have hn2 : 2 ≤ n := by omega
  obtain ⟨⟨za, hza, hma⟩, ⟨zb, hzb, hmb⟩⟩ :=
    fact6_exists_zeroMultiplicity_eq_two hf hab ha_ram hb_ram
  have hne_a : f ≠ fun _ ↦ a := ne_const_of_not_const hnc a
  have hne_b : f ≠ fun _ ↦ b := ne_const_of_not_const hnc b
  refine ⟨theorem1_part3_nonempty hn2 hf ha_ram, ?_,
    theorem1_part3_nonempty hn2 hf hb_ram, ?_⟩
  · refine ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩
    have hmem := hsub (entireEval_upperJordanBlock_mem_nonTrivialJordanSet_of_mult_lt hf hne_a hza
      (by omega))
    rw [mem_exceptionalJordanSet_iff] at hmem
    exact hmem.2 ⟨Matrix.upperJordanBlock n za, rfl⟩
  · refine ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩
    have hmem := hsub (entireEval_upperJordanBlock_mem_nonTrivialJordanSet_of_mult_lt hf hne_b hzb
      (by omega))
    rw [mem_exceptionalJordanSet_iff] at hmem
    exact hmem.2 ⟨Matrix.upperJordanBlock n zb, rfl⟩

/-- **Theorem 1 (iv), dimension `n = 2` (`main.tex:120-121`)**: for `n = 2` and two distinct
attained totally ramified values `a ≠ b`,
`exceptionalJordanSet 2 f a = nonTrivialJordanSet 2 a` and
`exceptionalJordanSet 2 f b = nonTrivialJordanSet 2 b`. -/
theorem theorem1_part4_dim_two {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b)
    (hrv : Complex.attainedTotallyRamifiedValues f = {a, b}) :
    exceptionalJordanSet 2 f a = nonTrivialJordanSet 2 a ∧
      exceptionalJordanSet 2 f b = nonTrivialJordanSet 2 b := by
  obtain ⟨ha_ram, hb_ram, hnc⟩ := ramified_pair_of_attained_eq hab hrv
  have hsingle (c : ℂ) (hc : Complex.IsAttainedTotallyRamified f c) :
      exceptionalJordanSet 2 f c = nonTrivialJordanSet 2 c := by
    have hne_c : f ≠ fun _ ↦ c := ne_const_of_not_const hnc c
    have hmult_c := ((Complex.isAttainedTotallyRamified_iff_zeroMultiplicity hf hne_c).mp hc).2
    ext A
    rw [mem_exceptionalJordanSet_iff]
    refine ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, ?_⟩⟩
    rintro ⟨X, rfl⟩
    exact not_mem_nonTrivialJordanSet_entireEval_of_forall_mult_ge hf hne_c hmult_c X hA
  exact ⟨hsingle a ha_ram, hsingle b hb_ram⟩

/-- **Joint non-vacuity for Theorem 1**: instantiates all four parts (i)–(iv) on genuine concrete
entire functions (`Complex.exp`, `id`, `fun z ↦ z ^ 2` for `n = 2` and `n = 3`, and `Complex.sin`
for `n = 2` and `n = 3`). -/
theorem theorem1_joint_nonvacuity :
    -- (i) `Complex.exp` omits `0`
    (Set.range (Matrix.entireEval Complex.exp :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
      (eigenvalueMatrixSet 2 0)ᶜ) ∧
    -- (ii) `id` is surjective with no attained totally ramified values
    (Set.range (Matrix.entireEval (id : ℂ → ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) = Set.univ) ∧
    -- (iii) `fun z ↦ z ^ 2` has single attained totally ramified value `0` (`n = 2` & `n = 3`)
    (Set.range (Matrix.entireEval (fun z : ℂ ↦ z ^ 2) :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
      (exceptionalJordanSet 2 (fun z ↦ z ^ 2) 0)ᶜ ∧
      exceptionalJordanSet 2 (fun z ↦ z ^ 2) 0 = nonTrivialJordanSet 2 0 ∧
      Set.range (Matrix.entireEval (fun z : ℂ ↦ z ^ 2) :
          Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) =
        (exceptionalJordanSet 3 (fun z ↦ z ^ 2) 0)ᶜ ∧
      (exceptionalJordanSet 3 (fun z ↦ z ^ 2) 0).Nonempty ∧
      exceptionalJordanSet 3 (fun z ↦ z ^ 2) 0 ⊂ nonTrivialJordanSet 3 0) ∧
    -- (iv) `Complex.sin` has ramified values `1` and `-1` (`n = 2` & `n = 3`)
    (Set.range (Matrix.entireEval Complex.sin :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
      (exceptionalJordanSet 2 Complex.sin 1 ∪ exceptionalJordanSet 2 Complex.sin (-1))ᶜ ∧
      exceptionalJordanSet 2 Complex.sin 1 = nonTrivialJordanSet 2 1 ∧
      exceptionalJordanSet 2 Complex.sin (-1) = nonTrivialJordanSet 2 (-1) ∧
      Set.range (Matrix.entireEval Complex.sin :
          Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ) =
        (exceptionalJordanSet 3 Complex.sin 1 ∪ exceptionalJordanSet 3 Complex.sin (-1))ᶜ ∧
      (exceptionalJordanSet 3 Complex.sin 1).Nonempty ∧
      exceptionalJordanSet 3 Complex.sin 1 ⊂ nonTrivialJordanSet 3 1 ∧
      (exceptionalJordanSet 3 Complex.sin (-1)).Nonempty ∧
      exceptionalJordanSet 3 Complex.sin (-1) ⊂ nonTrivialJordanSet 3 (-1)) := by
  have hexp_nc : ¬ ∃ c : ℂ, ∀ z, Complex.exp z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (Real.pi * Complex.I)
    rw [Complex.exp_zero] at h0
    rw [Complex.exp_pi_mul_I] at h1
    exact (by norm_num : (1 : ℂ) ≠ -1) (h0.trans h1.symm)
  have hid_no : Complex.attainedTotallyRamifiedValues (id : ℂ → ℂ) = ∅ := by
    ext a
    simp only [Complex.mem_attainedTotallyRamifiedValues, Complex.isAttainedTotallyRamified_iff,
      id_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hderiv := h.2 a rfl
    simp at hderiv
  have hsq_diff : Differentiable ℂ (fun z : ℂ ↦ z ^ 2) := differentiable_pow 2
  have hsq_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, z ^ 2 = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    norm_num at h0 h1
    exact (by norm_num : (0 : ℂ) ≠ 1) (h0.trans h1.symm)
  have hsq_rv : Complex.attainedTotallyRamifiedValues (fun z : ℂ ↦ z ^ 2) = {0} := by
    ext a
    rw [Complex.mem_attainedTotallyRamifiedValues, Complex.isAttainedTotallyRamified_iff,
      Set.mem_singleton_iff]
    have hderiv (z : ℂ) : deriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := by simp
    simp_rw [hderiv]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, rfl⟩, hd⟩
      have h0 := hd z rfl
      have hz0 : z = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      simp [hz0]
    · rintro rfl
      refine ⟨⟨0, by norm_num⟩, fun z hz ↦ ?_⟩
      have hz0 : z = 0 := sq_eq_zero_iff.mp hz
      simp [hz0]
  have hsq_ram0 : Complex.IsAttainedTotallyRamified (fun z : ℂ ↦ z ^ 2) 0 := by
    rw [← Complex.mem_attainedTotallyRamifiedValues, hsq_rv]
    exact Set.mem_singleton 0
  have hsq_p3_2 := theorem1_part3_one_ramified (n := 2) hsq_diff hsq_nc hsq_rv
  have hsq_p3_3 := theorem1_part3_one_ramified (n := 3) hsq_diff hsq_nc hsq_rv
  have hsq_ne_3 := theorem1_part3_nonempty (by decide : 2 ≤ 3) hsq_diff hsq_ram0
  have hsq_lt3 : exceptionalJordanSet 3 (fun z ↦ z ^ 2) 0 ⊂ nonTrivialJordanSet 3 0 := by
    refine ⟨hsq_p3_3.2.1, fun heq ↦ ?_⟩
    have hmult3 := hsq_p3_3.2.2.mp (Set.Subset.antisymm hsq_p3_3.2.1 heq) 0 (by norm_num)
    have hord : analyticOrderAt (fun w : ℂ ↦ w ^ 2 - 0) 0 =
        (ValueDistribution.zeroMultiplicity (fun w : ℂ ↦ w ^ 2 - 0) 0 : ENat) :=
      analyticOrderAt_sub_eq_zeroMultiplicity hsq_diff (ne_const_of_not_const hsq_nc 0) 0
    have hpow : analyticOrderAt (fun w : ℂ ↦ w ^ 2 - 0) 0 = (2 : ENat) := by
      have hfun : (fun w : ℂ ↦ w ^ 2 - 0) = fun w : ℂ ↦ (w - 0) ^ 2 := by ext w; ring
      rw [hfun, ValueDistribution.analyticOrderAt_sub_const_pow 0 2]
      rfl
    rw [hpow] at hord
    have hzm2 : ValueDistribution.zeroMultiplicity (fun w : ℂ ↦ w ^ 2 - 0) 0 = 2 := by
      exact_mod_cast hord.symm
    omega
  have hsin_1n1 : (1 : ℂ) ≠ -1 := by norm_num
  have hsin_p4_2 := theorem1_part4_two_ramified (n := 2) Complex.differentiable_sin
    hsin_1n1 Complex.attainedTotallyRamifiedValues_sin
  have hsin_d2 := theorem1_part4_dim_two Complex.differentiable_sin hsin_1n1
    Complex.attainedTotallyRamifiedValues_sin
  have hsin_p4_3 := theorem1_part4_two_ramified (n := 3) Complex.differentiable_sin
    hsin_1n1 Complex.attainedTotallyRamifiedValues_sin
  have hsin_g3 := theorem1_part4_ge_three (by decide : 3 ≤ 3) Complex.differentiable_sin
    hsin_1n1 Complex.attainedTotallyRamifiedValues_sin
  refine ⟨theorem1_part1_omits Complex.differentiable_exp hexp_nc Complex.exp_ne_zero,
    theorem1_part2_surjective differentiable_id Function.surjective_id hid_no,
    ⟨hsq_p3_2.1, theorem1_part3_dim_two hsq_diff hsq_nc hsq_rv,
      hsq_p3_3.1, hsq_ne_3, hsq_lt3⟩,
    ⟨hsin_p4_2, hsin_d2.1, hsin_d2.2, hsin_p4_3, hsin_g3.1, hsin_g3.2.1, hsin_g3.2.2.1,
      hsin_g3.2.2.2⟩⟩

end TheoremOne

end Papers.arxiv_2412_08678
