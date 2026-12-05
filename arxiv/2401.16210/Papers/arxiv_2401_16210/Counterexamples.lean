module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2401_16210.AdjacentPairs
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.NcpdConjecture
public import Papers.arxiv_2401_16210.UnionLattice

import Mathlib.Tactic.FinCases

/-!
# Example `expl:0111001001110010` and Counterexamples to Dropped Hypotheses

This module formalizes Example `expl:0111001001110010` (`alt.tex`, `fig:0111001001110010`) and the
three compiled-source hypothesis-necessity counterexamples for `arXiv:2401.16210`:

1. `Papers.arxiv_2401_16210.example_0111001001110010`: explicit verification of all 16 values of
   $\hat{\mu}_{\mathbb{B}_4, \mathcal{C}}$ in `figures/0111001001110010.tex`, showing $\mathcal{C}$
   is not a downset yet belongs to $\bullet(\mathrm{NCPD}_{\mathbb{B}_4}(\mathcal{C}))$.
2. `Papers.arxiv_2401_16210.exists_not_memDotAlgebra_ncpd`: explicit non-downset
   $\mathcal{C} \subseteq \mathbb{B}_4$ (`alt.tex` lines 106–110, `final.tex` lines 113–117) such
   that $\mathcal{C} \notin \bullet(\mathrm{NCPD}_{\mathbb{B}_4}(\mathcal{C}))$, proving that
   the downset assumption in `conj:ncpd` is necessary.
3. `Papers.arxiv_2401_16210.not_memDotAlgebra_ncu_sUnion_fin3`: explicit co-non-trivial family
   $\mathcal{F} = \{\{0,1\}, \{1\}, \{2\}\}$ on `Fin 3` (`conj.tex` Appendix A `\label{apx:conj}`)
   where $\hat{1}_{\mathbb{U}_{\mathcal{F}}} = \mathrm{dual}_{\mathcal{F}}(\emptyset) \notin
   \bullet(\mathrm{NCU}(\mathbb{U}_{\mathcal{F}}))$, witnessing failure of the Appendix A reverse
   inductive invariant at the empty set.
4. `Papers.arxiv_2401_16210.exists_fetch_disconnected_counterexample`: explicit disconnected
   subset $\mathcal{G} = \{\emptyset, \{0,1,2\}\} \subseteq \mathbb{B}_3$ (`partial.tex`
   `\label{lem:fetch}`) satisfying $|\mathcal{C}| \neq |\mathsf{e}(\mathcal{C})|$ yet admitting no
   path in $G_3$ inside $\mathcal{G}$, showing the connectedness hypothesis in
   `Papers.arxiv_2401_16210.exists_fetch_path` is necessary.

## Formalization Notes

See `README.md#formalization-notes`, `UnionLattice`, and `AdjacentPairs` for details on items
(3) and (4).
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Example `expl:0111001001110010` (`alt.tex`, `fig:0111001001110010`) -/

/-- **Example `expl:0111001001110010`** (`alt.tex`, `fig:0111001001110010`): for
$\mathcal{C} = \{\{0\}, \{1\}, \{0,1\}, \{0,3\}, \{1,2\}, \{1,3\}, \{0,1,3\}, \{1,2,3\}\}$ on
`Fin 4`, all 16 generalized Möbius values $\hat{\mu}_{\mathbb{B}_4, \mathcal{C}}(X)$ match Figure
`fig:0111001001110010`, $\mathcal{C}$ is not a downset, and
$\mathcal{C} \in \bullet(\mathrm{NCPD}_{\mathbb{B}_4}(\mathcal{C}))$. -/
theorem example_0111001001110010 :
    let C : Finset (Finset (Fin 4)) :=
      {{0}, {1}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {0, 1, 3}, {1, 2, 3}}
    ¬ IsLowerSet (C : Set (Finset (Fin 4))) ∧
      muHat C ∅ = 0 ∧ muHat C {0} = 0 ∧ muHat C {1} = 0 ∧ muHat C {2} = 0 ∧ muHat C {3} = 0 ∧
      muHat C {0, 1} = 0 ∧ muHat C {0, 2} = 0 ∧ muHat C {0, 3} = 0 ∧
      muHat C {1, 2} = 0 ∧ muHat C {1, 3} = -1 ∧ muHat C {2, 3} = -1 ∧
      muHat C {0, 1, 2} = 0 ∧ muHat C {0, 1, 3} = 1 ∧ muHat C {0, 2, 3} = 0 ∧
      muHat C {1, 2, 3} = 1 ∧ muHat C {0, 1, 2, 3} = 0 ∧
      MemDotAlgebra (ncpd C) (C : Set (Finset (Fin 4))) := by
  intro C
  have hnotLower : ¬ IsLowerSet (C : Set (Finset (Fin 4))) := by
    intro hL
    have h0 : ({0} : Finset (Fin 4)) ∈ C := by simp [C]
    have hemp : (∅ : Finset (Fin 4)) ∈ C := hL (Finset.empty_subset {0}) h0
    revert hemp
    decide
  have hmu : ∀ X : Finset (Fin 4),
      muHat C X = (-1 : ℤ) ^ X.card * eulerChar (C.filter (X ⊆ ·)) :=
    fun X ↦ muHat_eq_neg_one_pow_mul_eulerChar C X
  have h_0123 : muHat C {0, 1, 2, 3} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_012 : muHat C {0, 1, 2} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_013 : muHat C {0, 1, 3} = 1 := by
    rw [hmu, eulerChar_def]; decide
  have h_023 : muHat C {0, 2, 3} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_123 : muHat C {1, 2, 3} = 1 := by
    rw [hmu, eulerChar_def]; decide
  have h_01 : muHat C {0, 1} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_02 : muHat C {0, 2} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_03 : muHat C {0, 3} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_12 : muHat C {1, 2} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_13 : muHat C {1, 3} = -1 := by
    rw [hmu, eulerChar_def]; decide
  have h_23 : muHat C {2, 3} = -1 := by
    rw [hmu, eulerChar_def]; decide
  have h_0 : muHat C {0} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_1 : muHat C {1} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_2 : muHat C {2} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_3 : muHat C {3} = 0 := by
    rw [hmu, eulerChar_def]; decide
  have h_emp : muHat C ∅ = 0 := by
    rw [hmu, eulerChar_def]; decide
  have hmem : MemDotAlgebra (ncpd C) (C : Set (Finset (Fin 4))) := by
    have hm013 : (Set.Iic ({0, 1, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ∈ ncpd C :=
      mem_ncpd_of_muHat_ne_zero (by rw [h_013]; decide)
    have hm13 : (Set.Iic ({1, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ∈ ncpd C :=
      mem_ncpd_of_muHat_ne_zero (by rw [h_13]; decide)
    have hm123 : (Set.Iic ({1, 2, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ∈ ncpd C :=
      mem_ncpd_of_muHat_ne_zero (by rw [h_123]; decide)
    have hm23 : (Set.Iic ({2, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ∈ ncpd C :=
      mem_ncpd_of_muHat_ne_zero (by rw [h_23]; decide)
    have hsub1 : (Set.Iic ({1, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ⊆
        Set.Iic ({0, 1, 3} : Finset (Fin 4)) :=
      Set.Iic_subset_Iic.2 (by decide)
    have hdisj : Disjoint
        (Set.Iic ({0, 1, 3} : Finset (Fin 4)) \ Set.Iic ({1, 3} : Finset (Fin 4)))
        (Set.Iic ({1, 2, 3} : Finset (Fin 4))) := by
      rw [Set.disjoint_left]
      intro X h1 h2
      simp only [Set.mem_sdiff, Set.mem_Iic] at h1 h2
      have h0in : (0 : Fin 4) ∈ X := by
        by_contra h0
        apply h1.2
        intro a ha
        have ha' : a ∈ ({0, 1, 3} : Finset (Fin 4)) := h1.1 ha
        fin_cases a <;> simp_all
      have : (0 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := h2 h0in
      revert this; decide
    have hsub2 : (Set.Iic ({2, 3} : Finset (Fin 4)) : Set (Finset (Fin 4))) ⊆
        (Set.Iic ({0, 1, 3} : Finset (Fin 4)) \ Set.Iic ({1, 3} : Finset (Fin 4))) ∪
          Set.Iic ({1, 2, 3} : Finset (Fin 4)) := by
      intro X hX
      right
      exact (Set.mem_Iic.1 hX).trans (by decide)
    have heq : (((Set.Iic ({0, 1, 3} : Finset (Fin 4)) \ Set.Iic ({1, 3} : Finset (Fin 4))) ∪
        Set.Iic ({1, 2, 3} : Finset (Fin 4))) \ Set.Iic ({2, 3} : Finset (Fin 4))) =
        (C : Set (Finset (Fin 4))) := by
      ext X
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Iic, Finset.mem_coe]
      revert X; decide
    rw [← heq]
    exact .sdiff (.disjUnion (.sdiff (.mem hm013) (.mem hm13) hsub1) (.mem hm123) hdisj)
      (.mem hm23) hsub2
  exact ⟨hnotLower, h_emp, h_0, h_1, h_2, h_3, h_01, h_02, h_03, h_12, h_13, h_23,
    h_012, h_013, h_023, h_123, h_0123, hmem⟩

/-! ### 2. Non-downset counterexample to `conj:ncpd` (`alt.tex` / `final.tex`) -/

private def fin4ToMask (X : Finset (Fin 4)) : ℕ :=
  ∑ i : Fin 4, if i ∈ X then 2 ^ i.1 else 0

private lemma fin4ToMask_lt (X : Finset (Fin 4)) : fin4ToMask X < 16 := by
  revert X; decide

private def closedMasks (i : Fin 19) : ℕ :=
  match i.1 with
  | 0 => 0
  | 1 => 15
  | 2 => 85
  | 3 => 771
  | 4 => 4369
  | 5 => 8738
  | 6 => 8823
  | 7 => 12336
  | 8 => 12351
  | 9 => 13107
  | 10 => 17476
  | 11 => 18247
  | 12 => 21760
  | 13 => 21775
  | 14 => 21845
  | 15 => 26214
  | 16 => 29812
  | 17 => 30498
  | 18 => 30583
  | _ => 0

private def maskToConfig (m : ℕ) : Set (Finset (Fin 4)) :=
  {X : Finset (Fin 4) | m.testBit (fin4ToMask X) = true}

private theorem closedMasks_disjUnion :
    ∀ i j : Fin 19, (closedMasks i &&& closedMasks j = 0) →
      ∃ k : Fin 19, closedMasks k = (closedMasks i ||| closedMasks j) := by
  have h : (List.finRange 19).all (fun i ↦ (List.finRange 19).all fun j ↦
      !(closedMasks i &&& closedMasks j == 0) ||
        (List.finRange 19).any fun k ↦ closedMasks k == (closedMasks i ||| closedMasks j)) =
      true := by
    rw [List.all_eq_true]
    intro i _
    fin_cases i <;> decide
  intro i j hij
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hj
  rcases hj with hne | hex
  · exact absurd hij hne
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.1 hex
    exact ⟨k, eq_of_beq hk⟩

private theorem closedMasks_sdiff :
    ∀ i j : Fin 19, (closedMasks i &&& closedMasks j = closedMasks j) →
      ∃ k : Fin 19, closedMasks k = (closedMasks i ^^^ closedMasks j) := by
  have h : (List.finRange 19).all (fun i ↦ (List.finRange 19).all fun j ↦
      !(closedMasks i &&& closedMasks j == closedMasks j) ||
        (List.finRange 19).any fun k ↦ closedMasks k == (closedMasks i ^^^ closedMasks j)) =
      true := by
    rw [List.all_eq_true]
    intro i _
    fin_cases i <;> decide
  intro i j hij
  have hi := List.all_eq_true.1 h i (List.mem_finRange i)
  have hj := List.all_eq_true.1 hi j (List.mem_finRange j)
  rw [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hj
  rcases hj with hne | hex
  · exact absurd hij hne
  · obtain ⟨k, _, hk⟩ := List.any_eq_true.1 hex
    exact ⟨k, eq_of_beq hk⟩

private lemma fin4ToMask_surj : ∀ t < 16, ∃ X : Finset (Fin 4), fin4ToMask X = t := by
  have h16 : ∀ f : Fin 16, ∃ X : Finset (Fin 4), fin4ToMask X = f.1 := by
    intro f
    fin_cases f
    · exact ⟨∅, by decide⟩
    · exact ⟨{0}, by decide⟩
    · exact ⟨{1}, by decide⟩
    · exact ⟨{0, 1}, by decide⟩
    · exact ⟨{2}, by decide⟩
    · exact ⟨{0, 2}, by decide⟩
    · exact ⟨{1, 2}, by decide⟩
    · exact ⟨{0, 1, 2}, by decide⟩
    · exact ⟨{3}, by decide⟩
    · exact ⟨{0, 3}, by decide⟩
    · exact ⟨{1, 3}, by decide⟩
    · exact ⟨{0, 1, 3}, by decide⟩
    · exact ⟨{2, 3}, by decide⟩
    · exact ⟨{0, 2, 3}, by decide⟩
    · exact ⟨{1, 2, 3}, by decide⟩
    · exact ⟨{0, 1, 2, 3}, by decide⟩
  exact fun t ht ↦ h16 ⟨t, ht⟩

private lemma mask_sub_of_and {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (hsub : maskToConfig b ⊆ maskToConfig a) : a &&& b = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · obtain ⟨X, rfl⟩ := fin4ToMask_surj j hj
    simp only [Nat.testBit_and]
    by_cases hbj : b.testBit (fin4ToMask X) = true
    · have haj : a.testBit (fin4ToMask X) = true := hsub hbj
      simp [hbj, haj]
    · simp [Bool.eq_false_iff.mpr hbj]
  · have ha0 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    have hb0 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    simp [Nat.testBit_and, ha0, hb0]

private lemma mask_and_zero_of_disjoint {a b : ℕ} (ha : a < 2 ^ 16)
    (hdisj : Disjoint (maskToConfig a) (maskToConfig b)) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.zero_testBit, Nat.testBit_and]
  by_cases hj : j < 16
  · obtain ⟨X, rfl⟩ := fin4ToMask_surj j hj
    by_cases haj : a.testBit (fin4ToMask X) = true
    · have hbj : b.testBit (fin4ToMask X) = false :=
        Bool.eq_false_iff.mpr fun hb' ↦ Set.disjoint_left.mp hdisj haj hb'
      simp [haj, hbj]
    · simp [Bool.eq_false_iff.mpr haj]
  · have ha0 := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    simp [ha0]

private lemma maskToConfig_eq_iff {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    maskToConfig a = maskToConfig b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := mask_sub_of_and ha hb h.symm.subset
  have h2 := mask_sub_of_and hb ha h.subset
  calc a = b &&& a := h2.symm
    _ = a &&& b := Nat.and_comm b a
    _ = b := h1

private lemma closedMasks_lt : ∀ i : Fin 19, closedMasks i < 2 ^ 16 := by
  intro i; fin_cases i <;> decide

private lemma maskToConfig_or {a b : ℕ} :
    maskToConfig (a ||| b) = maskToConfig a ∪ maskToConfig b := by
  ext X
  simp [maskToConfig, Nat.testBit_or]

private lemma maskToConfig_xor_of_and {a b : ℕ} (h : a &&& b = b) :
    maskToConfig (a ^^^ b) = maskToConfig a \ maskToConfig b := by
  ext X
  have hbit := congrArg (fun n ↦ n.testBit (fin4ToMask X)) h
  simp only [Nat.testBit_and, maskToConfig, Set.mem_ofPred_eq, Set.mem_sdiff, Nat.testBit_xor]
    at hbit ⊢
  cases ha : a.testBit (fin4ToMask X) <;> cases hb : b.testBit (fin4ToMask X) <;> simp_all

/-- **Necessity of the downset assumption in `conj:ncpd`** (`alt.tex` lines 106–110,
`final.tex` lines 113–117): on `Fin 4`, the configuration
$\mathcal{C} = \{\{0\}, \{1\}, \{0,1\}, \{0,2\}, \{1,3\}, \{2,3\}, \{0,2,3\}, \{1,2,3\}\}$ is not
a downset and satisfies $\mathcal{C} \notin \bullet(\mathrm{NCPD}_{\mathbb{B}_4}(\mathcal{C}))$.
-/
theorem exists_not_memDotAlgebra_ncpd :
    ∃ (S : Type) (_ : Fintype S) (C : Finset (Finset S)),
      ¬ IsLowerSet (C : Set (Finset S)) ∧ ¬ MemDotAlgebra (ncpd C) (C : Set (Finset S)) := by
  let C : Finset (Finset (Fin 4)) :=
    {{0}, {1}, {0, 1}, {0, 2}, {1, 3}, {2, 3}, {0, 2, 3}, {1, 2, 3}}
  refine ⟨Fin 4, inferInstance, C, ?_, ?_⟩
  · intro hL
    have h0 : ({0} : Finset (Fin 4)) ∈ C := by simp [C]
    have hemp : (∅ : Finset (Fin 4)) ∈ C := hL (Finset.empty_subset {0}) h0
    revert hemp; decide
  · have hmu_eq : ∀ X : Finset (Fin 4),
        muHat C X = (-1 : ℤ) ^ X.card * eulerChar (C.filter (X ⊆ ·)) :=
      fun X ↦ muHat_eq_neg_one_pow_mul_eulerChar C X
    have hmu_zero : ∀ X : Finset (Fin 4),
        X ≠ {0, 1} → X ≠ {1, 2} → X ≠ {0, 3} → X ≠ {2, 3} →
          X ≠ {0, 2, 3} → X ≠ {1, 2, 3} → muHat C X = 0 := by
      intro X h1 h2 h3 h4 h5 h6
      rw [hmu_eq, eulerChar_def]
      fin_cases X
      all_goals
        first
        | exact absurd (by decide) h1
        | exact absurd (by decide) h2
        | exact absurd (by decide) h3
        | exact absurd (by decide) h4
        | exact absurd (by decide) h5
        | exact absurd (by decide) h6
        | decide
    have hgen_closed : ∀ U ∈ ncpd C, ∃ i : Fin 19, maskToConfig (closedMasks i) = U := by
      intro U hU
      rw [mem_ncpd_iff] at hU
      rcases hU with ⟨X, hmu, rfl⟩
      by_cases h1 : X = {0, 1}
      · subst h1; refine ⟨1, ?_⟩
        ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
        fin_cases Y <;> decide
      · by_cases h2 : X = {1, 2}
        · subst h2; refine ⟨2, ?_⟩
          ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
          fin_cases Y <;> decide
        · by_cases h3 : X = {0, 3}
          · subst h3; refine ⟨3, ?_⟩
            ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
            fin_cases Y <;> decide
          · by_cases h4 : X = {2, 3}
            · subst h4; refine ⟨4, ?_⟩
              ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
              fin_cases Y <;> decide
            · by_cases h5 : X = {0, 2, 3}
              · subst h5; refine ⟨9, ?_⟩
                ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
                fin_cases Y <;> decide
              · by_cases h6 : X = {1, 2, 3}
                · subst h6; refine ⟨14, ?_⟩
                  ext Y; simp only [maskToConfig, closedMasks, Set.mem_ofPred_eq, Set.mem_Iic]
                  fin_cases Y <;> decide
                · exact absurd (hmu_zero X h1 h2 h3 h4 h5 h6) hmu
    have hclosed : ∀ U : Set (Finset (Fin 4)), MemDotAlgebra (ncpd C) U →
        ∃ i : Fin 19, maskToConfig (closedMasks i) = U := by
      intro U hU
      induction hU with
      | empty =>
          refine ⟨0, ?_⟩
          ext Y; simp [maskToConfig, closedMasks]
      | mem h => exact hgen_closed _ h
      | disjUnion _ _ hdisj ih₁ ih₂ =>
          obtain ⟨i, rfl⟩ := ih₁
          obtain ⟨j, rfl⟩ := ih₂
          have hand := mask_and_zero_of_disjoint (closedMasks_lt i) hdisj
          obtain ⟨k, hk⟩ := closedMasks_disjUnion i j hand
          exact ⟨k, by rw [hk, maskToConfig_or]⟩
      | sdiff _ _ hsub ih₁ ih₂ =>
          obtain ⟨i, rfl⟩ := ih₁
          obtain ⟨j, rfl⟩ := ih₂
          have hand := mask_sub_of_and (closedMasks_lt i) (closedMasks_lt j) hsub
          obtain ⟨k, hk⟩ := closedMasks_sdiff i j hand
          exact ⟨k, by rw [hk, maskToConfig_xor_of_and hand]⟩
    have hCmask : maskToConfig 29742 = (C : Set (Finset (Fin 4))) := by
      ext X
      simp only [maskToConfig, Set.mem_ofPred_eq, Finset.mem_coe]
      fin_cases X <;> decide
    intro hmemC
    obtain ⟨i, hi⟩ := hclosed (C : Set (Finset (Fin 4))) hmemC
    rw [← hCmask, maskToConfig_eq_iff (closedMasks_lt i) (by norm_num)] at hi
    fin_cases i <;> revert hi <;> decide

/-! ### 3. Counterexample to Appendix A (`apx:conj`) empty-set invariant -/

/-- **Counterexample to the Appendix A invariant (`apx:conj`)**: for the co-non-trivial family
$\mathcal{F} = \{\{0, 1\}, \{1\}, \{2\}\}$ on `Fin 3`,
$\hat{1}_{\mathbb{U}_{\mathcal{F}}} = \mathrm{dual}_{\mathcal{F}}(\emptyset) = \{0, 1, 2\} \notin
\bullet(\mathrm{NCU}(\mathbb{U}_{\mathcal{F}}))$,
because $\{0, 1\} \in \mathbb{U}_{\mathcal{F}}$ cancels ($\mu(\hat{0}, \{0, 1\}) = 0$) and
$\hat{1} = \{0, 1, 2\}$ also cancels ($\mu(\hat{0}, \{0, 1, 2\}) = 0$), leaving all generators
contained in $\{1, 2\}$. -/
theorem not_memDotAlgebra_ncu_sUnion_fin3 :
    let F : Finset (Set (Fin 3)) := {{0, 1}, {1}, {2}}
    IsCoNonTrivialFamily F ∧
      ¬ MemDotAlgebra (ncu F : Set (Set (Fin 3))) (⋃₀ (F : Set (Set (Fin 3)))) := by
  classical
  intro F
  have hUeq : ⋃₀ (F : Set (Set (Fin 3))) = Set.univ := by
    ext x; fin_cases x <;> simp [F]
  have hIeq : ⋂₀ (F : Set (Set (Fin 3))) = ∅ := by
    ext x; fin_cases x <;> simp [F]
  have hFcnt : IsCoNonTrivialFamily F := by
    refine isCoNonTrivialFamily_iff.2 ⟨⟨{0, 1}, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hIeq] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := heq ▸ by simp
      exact this
    · have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := heq ▸ by simp
      exact this
    · have : (2 : Fin 3) ∈ (∅ : Set (Fin 3)) := heq ▸ by simp
      exact this
  have h01c : ({0, 1} : Set (Fin 3)) ∈ unionLatticeCarrier F :=
    mem_unionLatticeCarrier_of_mem (by simp [F])
  have h1c : ({1} : Set (Fin 3)) ∈ unionLatticeCarrier F :=
    mem_unionLatticeCarrier_of_mem (by simp [F])
  have h2c : ({2} : Set (Fin 3)) ∈ unionLatticeCarrier F :=
    mem_unionLatticeCarrier_of_mem (by simp [F])
  have hmem_U : ∀ U ∈ unionLatticeCarrier F,
      U = ∅ ∨ U = {1} ∨ U = {2} ∨ U = {0, 1} ∨ U = {1, 2} ∨ U = Set.univ := by
    intro U hU
    obtain ⟨T, hTF, rfl⟩ := mem_unionLatticeCarrier.1 hU
    by_cases hTe : T = ∅
    · subst hTe; left; rw [familyUnion_empty, hIeq]
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
      rw [familyUnion_of_nonempty _ hTne]
      by_cases h01 : ({0, 1} : Set (Fin 3)) ∈ T <;>
      by_cases h1 : ({1} : Set (Fin 3)) ∈ T <;>
      by_cases h2 : ({2} : Set (Fin 3)) ∈ T
      · right; right; right; right; right
        ext x; simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_univ, iff_true]
        fin_cases x
        · exact ⟨{0, 1}, h01, by simp⟩
        · exact ⟨{1}, h1, by simp⟩
        · exact ⟨{2}, h2, by simp⟩
      · right; right; right; left
        ext x
        simp only [Set.mem_sUnion, Finset.mem_coe]
        constructor
        · rintro ⟨X, hXT, hxX⟩
          rcases by simpa [F] using hTF hXT with rfl | rfl | rfl
          · exact hxX
          · simp_all
          · exact absurd hXT h2
        · intro hx
          exact ⟨{0, 1}, h01, hx⟩
      · right; right; right; right; right
        ext x; simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_univ, iff_true]
        fin_cases x
        · exact ⟨{0, 1}, h01, by simp⟩
        · exact ⟨{0, 1}, h01, by simp⟩
        · exact ⟨{2}, h2, by simp⟩
      · right; right; right; left
        ext x
        simp only [Set.mem_sUnion, Finset.mem_coe]
        constructor
        · rintro ⟨X, hXT, hxX⟩
          rcases by simpa [F] using hTF hXT with rfl | rfl | rfl
          · exact hxX
          · exact absurd hXT h1
          · exact absurd hXT h2
        · intro hx
          exact ⟨{0, 1}, h01, hx⟩
      · right; right; right; right; left
        ext x
        simp only [Set.mem_sUnion, Finset.mem_coe]
        constructor
        · rintro ⟨X, hXT, hxX⟩
          rcases by simpa [F] using hTF hXT with rfl | rfl | rfl
          · exact absurd hXT h01
          · simp_all
          · simp_all
        · intro hx
          fin_cases x
          · exact absurd hx (by simp)
          · exact ⟨{1}, h1, by simp⟩
          · exact ⟨{2}, h2, by simp⟩
      · right; left
        ext x
        simp only [Set.mem_sUnion, Finset.mem_coe]
        constructor
        · rintro ⟨X, hXT, hxX⟩
          rcases by simpa [F] using hTF hXT with rfl | rfl | rfl
          · exact absurd hXT h01
          · exact hxX
          · exact absurd hXT h2
        · intro hx
          exact ⟨{1}, h1, hx⟩
      · right; right; left
        ext x
        simp only [Set.mem_sUnion, Finset.mem_coe]
        constructor
        · rintro ⟨X, hXT, hxX⟩
          rcases by simpa [F] using hTF hXT with rfl | rfl | rfl
          · exact absurd hXT h01
          · exact absurd hXT h1
          · exact hxX
        · intro hx
          exact ⟨{2}, h2, hx⟩
      · exfalso
        obtain ⟨X, hXT⟩ := hTne
        rcases by simpa [F] using hTF hXT with rfl | rfl | rfl <;> contradiction
  have hbot : (⊥ : UnionLattice F).1 = ∅ := by rw [UnionLattice.bot_val, hIeq]
  have h1ne : (⟨{1}, h1c⟩ : UnionLattice F) ≠ ⊥ := fun h ↦ by
    have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := hbot ▸ (congrArg Subtype.val h).symm ▸ by simp
    exact this
  have h2ne : (⟨{2}, h2c⟩ : UnionLattice F) ≠ ⊥ := fun h ↦ by
    have : (2 : Fin 3) ∈ (∅ : Set (Fin 3)) := hbot ▸ (congrArg Subtype.val h).symm ▸ by simp
    exact this
  have h01ne : (⟨{0, 1}, h01c⟩ : UnionLattice F) ≠ ⊥ := fun h ↦ by
    have : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := hbot ▸ (congrArg Subtype.val h).symm ▸ by simp
    exact this
  have hmu1 : posetMu ⊥ (⟨{1}, h1c⟩ : UnionLattice F) = -1 := by
    rw [posetMu_eq_neg_sum_Ico_of_ne h1ne.symm]
    have hIco : Finset.Ico ⊥ (⟨{1}, h1c⟩ : UnionLattice F) = {⊥} := by
      ext V
      simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_U V.1 V.2 with h | h | h | h | h | h
        · exact Subtype.ext (h.trans hbot.symm)
        · exfalso; exact hlt.ne (Subtype.ext h)
        · exfalso; have hle : V.1 ⊆ ({1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hle (by simp); revert h2; decide
        · exfalso; have hle : V.1 ⊆ ({1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hle (by simp); revert h0; decide
        · exfalso; have hle : V.1 ⊆ ({1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hle (by simp); revert h2; decide
        · exfalso; have hle : V.1 ⊆ ({1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hle (Set.mem_univ _); revert h0; decide
      · rintro rfl; exact lt_of_le_of_ne bot_le h1ne.symm
    rw [hIco, Finset.sum_singleton, posetMu_self]
  have hmu2 : posetMu ⊥ (⟨{2}, h2c⟩ : UnionLattice F) = -1 := by
    rw [posetMu_eq_neg_sum_Ico_of_ne h2ne.symm]
    have hIco : Finset.Ico ⊥ (⟨{2}, h2c⟩ : UnionLattice F) = {⊥} := by
      ext V
      simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_U V.1 V.2 with h | h | h | h | h | h
        · exact Subtype.ext (h.trans hbot.symm)
        · exfalso; have hle : V.1 ⊆ ({2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hle (by simp); revert h1; decide
        · exfalso; exact hlt.ne (Subtype.ext h)
        · exfalso; have hle : V.1 ⊆ ({2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hle (by simp); revert h0; decide
        · exfalso; have hle : V.1 ⊆ ({2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hle (by simp); revert h1; decide
        · exfalso; have hle : V.1 ⊆ ({2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hle (Set.mem_univ _); revert h0; decide
      · rintro rfl; exact lt_of_le_of_ne bot_le h2ne.symm
    rw [hIco, Finset.sum_singleton, posetMu_self]
  have hmu01 : posetMu ⊥ (⟨{0, 1}, h01c⟩ : UnionLattice F) = 0 := by
    rw [posetMu_eq_neg_sum_Ico_of_ne h01ne.symm]
    have hIco : Finset.Ico ⊥ (⟨{0, 1}, h01c⟩ : UnionLattice F) = {⊥, ⟨{1}, h1c⟩} := by
      ext V
      simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_U V.1 V.2 with h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hbot.symm))
        · exact Or.inr (Subtype.ext h)
        · exfalso; have hle : V.1 ⊆ ({0, 1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hle (by simp); revert h2; decide
        · exfalso; exact hlt.ne (Subtype.ext h)
        · exfalso; have hle : V.1 ⊆ ({0, 1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hle (by simp); revert h2; decide
        · exfalso; have hle : V.1 ⊆ ({0, 1} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hle (Set.mem_univ _); revert h2; decide
      · rintro (rfl | rfl)
        · exact lt_of_le_of_ne bot_le h01ne.symm
        · exact lt_of_le_of_ne (by intro x hx; simp_all) fun h ↦ by
            have hv : ({1} : Set (Fin 3)) = {0, 1} := congrArg Subtype.val h
            have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hv ▸ by simp
            revert h0; decide
    rw [hIco, Finset.sum_pair h1ne.symm, posetMu_self, hmu1]
    norm_num
  have h12c : ({1, 2} : Set (Fin 3)) ∈ unionLatticeCarrier F := by
    have heq : ({1} : Set (Fin 3)) ∪ {2} = {1, 2} := by ext x; fin_cases x <;> decide
    rw [← heq]
    exact union_mem_unionLatticeCarrier h1c h2c
  have h12ne : (⟨{1, 2}, h12c⟩ : UnionLattice F) ≠ ⊥ := fun h ↦ by
    have : (1 : Fin 3) ∈ (∅ : Set (Fin 3)) := hbot ▸ (congrArg Subtype.val h).symm ▸ by simp
    exact this
  have hmu12 : posetMu ⊥ (⟨{1, 2}, h12c⟩ : UnionLattice F) = 1 := by
    rw [posetMu_eq_neg_sum_Ico_of_ne h12ne.symm]
    have hIco : Finset.Ico ⊥ (⟨{1, 2}, h12c⟩ : UnionLattice F) =
        {⊥, ⟨{1}, h1c⟩, ⟨{2}, h2c⟩} := by
      ext V
      simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_U V.1 V.2 with h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hbot.symm))
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exfalso; have hle : V.1 ⊆ ({1, 2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hle (by simp); revert h0; decide
        · exfalso; exact hlt.ne (Subtype.ext h)
        · exfalso; have hle : V.1 ⊆ ({1, 2} : Set (Fin 3)) := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hle (Set.mem_univ _); revert h0; decide
      · rintro (rfl | rfl | rfl)
        · exact lt_of_le_of_ne bot_le h12ne.symm
        · exact lt_of_le_of_ne (by intro x hx; simp_all) fun h ↦ by
            have hv : ({1} : Set (Fin 3)) = {1, 2} := congrArg Subtype.val h
            have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hv ▸ by simp
            revert h2; decide
        · exact lt_of_le_of_ne (by intro x hx; simp_all) fun h ↦ by
            have hv : ({2} : Set (Fin 3)) = {1, 2} := congrArg Subtype.val h
            have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hv ▸ by simp
            revert h1; decide
    have h12 : (⟨{1}, h1c⟩ : UnionLattice F) ≠ ⟨{2}, h2c⟩ := fun h ↦ by
      have hv : ({1} : Set (Fin 3)) = {2} := congrArg Subtype.val h
      have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hv ▸ by simp
      revert h1; decide
    rw [hIco, Finset.sum_insert (by simp [h1ne.symm, h2ne.symm]), Finset.sum_pair h12,
      posetMu_self, hmu1, hmu2]
    norm_num
  have htop_val : (⊤ : UnionLattice F).1 = Set.univ := by
    rw [UnionLattice.top_val, familyUnion_of_nonempty F hFcnt.nonempty, hUeq]
  have htop_ne : (⊤ : UnionLattice F) ≠ ⊥ :=
    UnionLattice.bot_ne_top_of_isCoNonTrivial hFcnt |>.symm
  have hmu_top : posetMu (⊥ : UnionLattice F) ⊤ = 0 := by
    rw [posetMu_eq_neg_sum_Ico_of_ne htop_ne.symm]
    have hIco : Finset.Ico (⊥ : UnionLattice F) ⊤ =
        {⊥, ⟨{1}, h1c⟩, ⟨{2}, h2c⟩, ⟨{0, 1}, h01c⟩, ⟨{1, 2}, h12c⟩} := by
      ext V
      simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_U V.1 V.2 with h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hbot.symm))
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))
        · exact absurd (Subtype.ext (h.trans htop_val.symm)) hlt.ne
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact lt_of_le_of_ne bot_le htop_ne.symm
        · exact lt_of_le_of_ne le_top fun h ↦ by
            have hv : ({1} : Set (Fin 3)) = Set.univ := by
              simpa [htop_val] using congrArg Subtype.val h
            have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hv ▸ Set.mem_univ 0
            revert h0; decide
        · exact lt_of_le_of_ne le_top fun h ↦ by
            have hv : ({2} : Set (Fin 3)) = Set.univ := by
              simpa [htop_val] using congrArg Subtype.val h
            have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hv ▸ Set.mem_univ 0
            revert h0; decide
        · exact lt_of_le_of_ne le_top fun h ↦ by
            have hv : ({0, 1} : Set (Fin 3)) = Set.univ := by
              simpa [htop_val] using congrArg Subtype.val h
            have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hv ▸ Set.mem_univ 2
            revert h2; decide
        · exact lt_of_le_of_ne le_top fun h ↦ by
            have hv : ({1, 2} : Set (Fin 3)) = Set.univ := by
              simpa [htop_val] using congrArg Subtype.val h
            have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hv ▸ Set.mem_univ 0
            revert h0; decide
    have hbot1 : (⊥ : UnionLattice F) ≠ ⟨{1}, h1c⟩ := h1ne.symm
    have hbot2 : (⊥ : UnionLattice F) ≠ ⟨{2}, h2c⟩ := h2ne.symm
    have hbot01 : (⊥ : UnionLattice F) ≠ ⟨{0, 1}, h01c⟩ := h01ne.symm
    have hbot12 : (⊥ : UnionLattice F) ≠ ⟨{1, 2}, h12c⟩ := h12ne.symm
    have h12' : (⟨{1}, h1c⟩ : UnionLattice F) ≠ ⟨{2}, h2c⟩ := fun h ↦ by
      have hv : ({1} : Set (Fin 3)) = {2} := congrArg Subtype.val h
      have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hv ▸ by simp
      revert h1; decide
    have h1_01 : (⟨{1}, h1c⟩ : UnionLattice F) ≠ ⟨{0, 1}, h01c⟩ := fun h ↦ by
      have hv : ({1} : Set (Fin 3)) = {0, 1} := congrArg Subtype.val h
      have h0 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hv ▸ by simp
      revert h0; decide
    have h1_12 : (⟨{1}, h1c⟩ : UnionLattice F) ≠ ⟨{1, 2}, h12c⟩ := fun h ↦ by
      have hv : ({1} : Set (Fin 3)) = {1, 2} := congrArg Subtype.val h
      have h2 : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := hv ▸ by simp
      revert h2; decide
    have h2_01 : (⟨{2}, h2c⟩ : UnionLattice F) ≠ ⟨{0, 1}, h01c⟩ := fun h ↦ by
      have hv : ({2} : Set (Fin 3)) = {0, 1} := congrArg Subtype.val h
      have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hv ▸ by simp
      revert h2; decide
    have h2_12 : (⟨{2}, h2c⟩ : UnionLattice F) ≠ ⟨{1, 2}, h12c⟩ := fun h ↦ by
      have hv : ({2} : Set (Fin 3)) = {1, 2} := congrArg Subtype.val h
      have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := hv ▸ by simp
      revert h1; decide
    have h01_12 : (⟨{0, 1}, h01c⟩ : UnionLattice F) ≠ ⟨{1, 2}, h12c⟩ := fun h ↦ by
      have hv : ({0, 1} : Set (Fin 3)) = {1, 2} := congrArg Subtype.val h
      have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hv ▸ by simp
      revert h0; decide
    rw [hIco, Finset.sum_insert (by simp [hbot1, hbot2, hbot01, hbot12]),
      Finset.sum_insert (by simp [h12', h1_01, h1_12]),
      Finset.sum_insert (by simp [h2_01, h2_12]),
      Finset.sum_pair h01_12, posetMu_self, hmu1, hmu2, hmu01, hmu12]
    norm_num
  refine ⟨hFcnt, fun hmem ↦ ?_⟩
  have hsub : ⋃₀ (F : Set (Set (Fin 3))) ⊆ ⋃₀ (ncu F : Set (Set (Fin 3))) :=
    hmem.subset_sUnion
  have h0in : (0 : Fin 3) ∈ ⋃₀ (F : Set (Set (Fin 3))) := by
    rw [hUeq]; exact Set.mem_univ 0
  obtain ⟨U, hUncu, h0U⟩ := Set.mem_sUnion.1 (hsub h0in)
  obtain ⟨hUcar, hUne, hUmu⟩ := mem_ncu_iff.1 (Finset.mem_coe.1 hUncu)
  rcases hmem_U U hUcar with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hUne hIeq.symm
  · revert h0U; decide
  · revert h0U; decide
  · exact hUmu hmu01
  · revert h0U; decide
  · exact hUmu (by
      have htop_eq : (⟨Set.univ, hUcar⟩ : UnionLattice F) = ⊤ := Subtype.ext htop_val.symm
      simpa only [htop_eq] using hmu_top)

/-! ### 4. Disconnected counterexample to unqualified `lem:fetch` (`partial.tex`) -/

/-- **Necessity of the connectedness assumption in `lem:fetch`** (`partial.tex`): on `Fin 3`,
the disconnected subset $\mathcal{G} = \{\emptyset, \{0, 1, 2\}\} \subseteq \mathbb{B}_3$ and
configuration $\mathcal{C} = \mathcal{G}$ satisfy $|\mathcal{C}| = 2 \neq 0 =
|\mathsf{e}(\mathcal{C})|$, yet there is no path in $G_3$ inside $\mathcal{G}$ connecting two
vertices of $\mathcal{C}$ of opposite parity. -/
theorem exists_fetch_disconnected_counterexample :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (G C : Finset (Finset S)),
      C ⊆ G ∧ C.card ≠ (eulerChar C).natAbs ∧
        ¬ ∃ X ∈ C, ∃ X' ∈ C, ∃ p : (hypercubeGraph S).Walk X X',
          (-1 : ℤ) ^ X.card ≠ (-1 : ℤ) ^ X'.card ∧ p.IsPath ∧
            (∀ V ∈ p.support, V ∈ G) := by
  let G : Finset (Finset (Fin 3)) := {∅, Finset.univ}
  refine ⟨Fin 3, inferInstance, inferInstance, G, G, Finset.Subset.rfl, ?_, ?_⟩
  · rw [eulerChar_def]
    decide
  · rintro ⟨X, hXC, X', hX'C, p, hpar, _, hsupp⟩
    have hne : X ≠ X' := fun heq ↦ hpar (by rw [heq])
    cases p with
    | nil => exact hne rfl
    | @cons _ Y _ hadj q =>
        have hYG : Y ∈ G := hsupp Y (by simp [SimpleGraph.Walk.support_cons])
        have hcard_adj : Y.card = X.card + 1 ∨ X.card = Y.card + 1 := by
          rw [hypercubeGraph_adj_iff_isAdjacentPair, isAdjacentPair_iff_exists_erase] at hadj
          rcases hadj with ⟨Z, z, hzZ, hpair⟩
          have hmem : X ∈ ({Z, Z.erase z} : Finset (Finset (Fin 3))) ∧
              Y ∈ ({Z, Z.erase z} : Finset (Finset (Fin 3))) :=
            ⟨hpair ▸ Finset.mem_insert_self X {Y},
              hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)⟩
          have hXY_ne : X ≠ Y := fun heq ↦ by
            subst heq
            have hcard1 : ({X} : Finset (Finset (Fin 3))).card = 2 := by
              have hadj' : IsAdjacentPair ({X, X} : Finset (Finset (Fin 3))) :=
                isAdjacentPair_iff_exists_erase.2 ⟨Z, z, hzZ, hpair⟩
              simpa using hadj'.card_eq_two
            simp at hcard1
          have hz_erase : (Z.erase z).card + 1 = Z.card :=
            Finset.card_erase_add_one hzZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with rfl | rfl
          · exact absurd rfl hXY_ne
          · right; omega
          · left; omega
          · exact absurd rfl hXY_ne
        have hX03 : X.card = 0 ∨ X.card = 3 := by
          simp only [G, Finset.mem_insert, Finset.mem_singleton] at hXC
          rcases hXC with rfl | rfl <;> simp
        have hY03 : Y.card = 0 ∨ Y.card = 3 := by
          simp only [G, Finset.mem_insert, Finset.mem_singleton] at hYG
          rcases hYG with rfl | rfl <;> simp
        omega

end

end Papers.arxiv_2401_16210
