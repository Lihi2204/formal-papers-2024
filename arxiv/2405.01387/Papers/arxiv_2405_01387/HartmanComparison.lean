module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01387.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Comparison with Hartman et al. (2023)

Formalization of Appendix C (`sec:hartman`, `paper.tex:1475-1488`) of Abernethy, Schapire, and
Syed, *Lexicographic Optimization: Algorithms and Stability* (`arXiv:2405.01387`), showing the
incompatibility between `lexDistort` and the `ε`-dominance approximation notion of Hartman et al.
(2023) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_01387.HartmanEpsDominates`,
  `Papers.arxiv_2405_01387.IsHartmanLexApprox`: the `y ≻_ε x` dominance relation and
  `ε`-approximate lexicographic maximum notion from `paper.tex:1479-1483`.
- `Papers.arxiv_2405_01387.hartmanSet`, `Papers.arxiv_2405_01387.lexmaxSet_hartmanSet`,
  `Papers.arxiv_2405_01387.lexDistort_hartmanSet_le_iff`,
  `Papers.arxiv_2405_01387.isHartmanLexApprox_hartmanSet_iff`,
  `Papers.arxiv_2405_01387.exists_hartman_lexDistort_separation`: three-point separation
  for `0 < ε < 5`, where `![10 - ε, 1 - ε, 1 - ε]` satisfies `lexDistort ≤ ε` but not
  `IsHartmanLexApprox`, while `![5, 5, 1 - ε]` satisfies `IsHartmanLexApprox` but not
  `lexDistort ≤ ε`.
-/

public section

namespace Papers.arxiv_2405_01387

section HartmanComparison

variable {n : ℕ}

/-- Hartman et al. (2023) `ε`-dominance relation `y ≻_ε x` (`paper.tex:1479-1482`). -/
def HartmanEpsDominates (x y : Fin n → ℝ) (ε : ℝ) : Prop :=
  ∃ k : Fin n,
    (∀ i : Fin n, i < k → Multiobjective.sortedCoord x i ≤ Multiobjective.sortedCoord y i) ∧
      Multiobjective.sortedCoord x k + ε < Multiobjective.sortedCoord y k

theorem hartmanEpsDominates_def (x y : Fin n → ℝ) (ε : ℝ) :
    HartmanEpsDominates x y ε =
      (∃ k : Fin n,
        (∀ i : Fin n, i < k → Multiobjective.sortedCoord x i ≤ Multiobjective.sortedCoord y i) ∧
          Multiobjective.sortedCoord x k + ε < Multiobjective.sortedCoord y k) := by rfl

@[simp]
theorem hartmanEpsDominates_iff {x y : Fin n → ℝ} {ε : ℝ} :
    HartmanEpsDominates x y ε ↔
      ∃ k : Fin n,
        (∀ i : Fin n, i < k → Multiobjective.sortedCoord x i ≤ Multiobjective.sortedCoord y i) ∧
          Multiobjective.sortedCoord x k + ε < Multiobjective.sortedCoord y k := by rfl

/-- Hartman et al. (2023) `ε`-approximate lexicographic maximum predicate (`paper.tex:1483`). -/
def IsHartmanLexApprox (X : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ X ∧ ¬ ∃ y ∈ X, HartmanEpsDominates x y ε

theorem isHartmanLexApprox_def (X : Set (Fin n → ℝ)) (ε : ℝ) (x : Fin n → ℝ) :
    IsHartmanLexApprox X ε x = (x ∈ X ∧ ¬ ∃ y ∈ X, HartmanEpsDominates x y ε) := by rfl

@[simp]
theorem isHartmanLexApprox_iff {X : Set (Fin n → ℝ)} {ε : ℝ} {x : Fin n → ℝ} :
    IsHartmanLexApprox X ε x ↔ x ∈ X ∧ ¬ ∃ y ∈ X, HartmanEpsDominates x y ε := by rfl

/-- Three-point separating set from Appendix C (`paper.tex:1484-1486`). -/
def hartmanSet (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {![10, 1, 1], ![10 - ε, 1 - ε, 1 - ε], ![5, 5, 1 - ε]}

theorem hartmanSet_def (ε : ℝ) :
    hartmanSet ε = {![10, 1, 1], ![10 - ε, 1 - ε, 1 - ε], ![5, 5, 1 - ε]} := by rfl

@[simp]
theorem mem_hartmanSet_iff {ε : ℝ} {x : Fin 3 → ℝ} :
    x ∈ hartmanSet ε ↔
      x = ![10, 1, 1] ∨ x = ![10 - ε, 1 - ε, 1 - ε] ∨ x = ![5, 5, 1 - ε] := by
  rw [hartmanSet_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma sortedCoord_swap02_eq {x : Fin 3 → ℝ} (hx : x 2 ≤ x 1 ∧ x 1 ≤ x 0) :
    Multiobjective.sortedCoord x = ![x 2, x 1, x 0] := by
  have hmono : Monotone (x ∘ Equiv.swap (0 : Fin 3) 2) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def] at hab ⊢ <;> linarith
  ext i; rw [Multiobjective.sortedCoord_eq_of_monotone hmono i]
  fin_cases i <;> simp [Equiv.swap_apply_def]

private lemma hartman_sorted_x1 :
    Multiobjective.sortedCoord (![10, 1, 1] : Fin 3 → ℝ) = ![1, 1, 10] :=
  sortedCoord_swap02_eq ⟨by simp, by simp⟩

private lemma hartman_sorted_x2 (ε : ℝ) :
    Multiobjective.sortedCoord (![10 - ε, 1 - ε, 1 - ε] : Fin 3 → ℝ) =
      ![1 - ε, 1 - ε, 10 - ε] :=
  sortedCoord_swap02_eq ⟨by simp, by simp⟩

private lemma hartman_sorted_x3 {ε : ℝ} (hε0 : 0 < ε) :
    Multiobjective.sortedCoord (![5, 5, 1 - ε] : Fin 3 → ℝ) = ![1 - ε, 5, 5] :=
  sortedCoord_swap02_eq ⟨by simp; linarith, by simp⟩

private lemma hartman_not_dom_self {x : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ¬ HartmanEpsDominates x x ε := fun ⟨_, _, hlt⟩ ↦ by linarith

private lemma hartman_not_dom_of_s0_gt {x y : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h0 : Multiobjective.sortedCoord y 0 < Multiobjective.sortedCoord x 0) :
    ¬ HartmanEpsDominates x y ε := by
  rintro ⟨k, hpre, hlt⟩
  rcases eq_or_ne k 0 with rfl | hk <;> [linarith; linarith [hpre 0 (Fin.pos_iff_ne_zero.mpr hk)]]

private lemma hartman_not_dom_of_s1_gt {x y : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h0 : Multiobjective.sortedCoord y 0 ≤ Multiobjective.sortedCoord x 0 + ε)
    (h1 : Multiobjective.sortedCoord y 1 < Multiobjective.sortedCoord x 1) :
    ¬ HartmanEpsDominates x y ε := by
  rintro ⟨k, hpre, hlt⟩
  rcases lt_trichotomy k 1 with hk0 | rfl | hk1
  · have hk' : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk0); subst hk'; linarith
  · linarith
  · linarith [hpre 1 hk1]

/-- `![10, 1, 1]` is the unique lexicographic maximum of `hartmanSet ε` for `0 < ε`. -/
theorem lexmaxSet_hartmanSet {ε : ℝ} (hε0 : 0 < ε) :
    Multiobjective.lexmaxSet (hartmanSet ε) = {![10, 1, 1]} := by
  have hnot_le : ∀ {x : Fin 3 → ℝ}, Multiobjective.sortedCoord x 0 < 1 →
      ¬ Multiobjective.lexSortedLe ![10, 1, 1] x := fun hx h ↦ by
    rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt, hartman_sorted_x1] at h
    rcases h with heq | ⟨j, hpre, hjlt⟩
    · have h0 := heq 0; simp only [Fin.isValue, Matrix.cons_val_zero] at h0; linarith
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [Multiobjective.sortedCoord_apply] at hx; norm_num at hjlt; linarith
      · have h0 := hpre 0 (Fin.pos_iff_ne_zero.mpr hj)
        simp only [Fin.isValue, Matrix.cons_val_zero] at h0; linarith
  ext x; rw [Set.mem_singleton_iff, Multiobjective.mem_lexmaxSet_iff, mem_hartmanSet_iff]
  constructor
  · rintro ⟨hx, hmax⟩
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact absurd (hmax ![10, 1, 1] (mem_hartmanSet_iff.mpr (Or.inl rfl)))
        (hnot_le (by rw [hartman_sorted_x2]; norm_num; linarith))
    · exact absurd (hmax ![10, 1, 1] (mem_hartmanSet_iff.mpr (Or.inl rfl)))
        (hnot_le (by rw [hartman_sorted_x3 hε0]; norm_num; linarith))
  · rintro rfl
    refine ⟨Or.inl rfl, fun y hy ↦ ?_⟩
    rw [mem_hartmanSet_iff] at hy
    rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt, hartman_sorted_x1]
    rcases hy with rfl | rfl | rfl
    · exact Or.inl fun i ↦ congr_fun hartman_sorted_x1 i
    · rw [hartman_sorted_x2]
      exact Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by norm_num; linarith⟩
    · rw [hartman_sorted_x3 hε0]
      exact Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by norm_num; linarith⟩

/-- Under `lexDistort`, only `![10, 1, 1]` and `![10 - ε, 1 - ε, 1 - ε]` in `hartmanSet ε` are
within distortion `ε` when `0 < ε < 5`. -/
theorem lexDistort_hartmanSet_le_iff {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε < 5)
    {x : Fin 3 → ℝ} (hx : x ∈ hartmanSet ε) :
    Multiobjective.lexDistort Set.univ ![10, 1, 1] x ≤ ε ↔
      x = ![10, 1, 1] ∨ x = ![10 - ε, 1 - ε, 1 - ε] := by
  rw [Multiobjective.lexDistort_le_iff hε0.le]
  rw [mem_hartmanSet_iff] at hx
  rcases hx with rfl | rfl | rfl
  · simp [sub_self, hε0.le]
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ k _ ↦ ?_⟩
    rw [hartman_sorted_x1, hartman_sorted_x2]; fin_cases k <;> norm_num
  · constructor
    · intro h
      have h2 := h 2 (Set.mem_univ 2)
      rw [hartman_sorted_x1, hartman_sorted_x3 hε0] at h2; norm_num at h2; linarith
    · rintro (heq | heq)
      · have := congr_fun heq 0; norm_num at this
      · have := congr_fun heq 1; norm_num at this; linarith

/-- Under `IsHartmanLexApprox`, only `![10, 1, 1]` and `![5, 5, 1 - ε]` are `ε`-approximately
lexicographically maximal in `hartmanSet ε` for `0 < ε`. -/
theorem isHartmanLexApprox_hartmanSet_iff {ε : ℝ} (hε0 : 0 < ε) (x : Fin 3 → ℝ) :
    IsHartmanLexApprox (hartmanSet ε) ε x ↔ x = ![10, 1, 1] ∨ x = ![5, 5, 1 - ε] := by
  rw [isHartmanLexApprox_iff, mem_hartmanSet_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; apply hnot
      refine ⟨![5, 5, 1 - ε], mem_hartmanSet_iff.mpr (Or.inr (Or.inr rfl)), 1, fun i hi ↦ ?_, ?_⟩
      · fin_cases i
        · rw [hartman_sorted_x2, hartman_sorted_x3 hε0]; norm_num
        · exact absurd hi (lt_irrefl _)
        · exact absurd hi (by decide)
      · rw [hartman_sorted_x2, hartman_sorted_x3 hε0]; norm_num
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun ⟨y, hy, hdom⟩ ↦ ?_⟩
      rw [mem_hartmanSet_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hartman_not_dom_self hε0 hdom
      · exact hartman_not_dom_of_s0_gt hε0
          (by rw [hartman_sorted_x2, hartman_sorted_x1]; norm_num; linarith) hdom
      · exact hartman_not_dom_of_s0_gt hε0
          (by rw [hartman_sorted_x3 hε0, hartman_sorted_x1]; norm_num; linarith) hdom
    · refine ⟨Or.inr (Or.inr rfl), fun ⟨y, hy, hdom⟩ ↦ ?_⟩
      rw [mem_hartmanSet_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hartman_not_dom_of_s1_gt hε0
          (by rw [hartman_sorted_x1, hartman_sorted_x3 hε0]; norm_num)
          (by rw [hartman_sorted_x1, hartman_sorted_x3 hε0]; norm_num) hdom
      · exact hartman_not_dom_of_s1_gt hε0
          (by rw [hartman_sorted_x2, hartman_sorted_x3 hε0]; norm_num; linarith)
          (by rw [hartman_sorted_x2, hartman_sorted_x3 hε0]; norm_num; linarith) hdom
      · exact hartman_not_dom_self hε0 hdom

/-- Summary incompatibility theorem (`paper.tex:1484-1487`): for every `0 < ε < 5`, on
`hartmanSet ε` the point `![10 - ε, 1 - ε, 1 - ε]` has `lexDistort ≤ ε` yet fails
`IsHartmanLexApprox`, whereas `![5, 5, 1 - ε]` satisfies `IsHartmanLexApprox` yet has
`ε < lexDistort`. -/
theorem exists_hartman_lexDistort_separation {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε < 5) :
    Multiobjective.lexmaxSet (hartmanSet ε) = {![10, 1, 1]} ∧
      Multiobjective.lexDistort Set.univ ![10, 1, 1] ![10 - ε, 1 - ε, 1 - ε] ≤ ε ∧
      ¬ IsHartmanLexApprox (hartmanSet ε) ε ![10 - ε, 1 - ε, 1 - ε] ∧
      IsHartmanLexApprox (hartmanSet ε) ε ![5, 5, 1 - ε] ∧
      ε < Multiobjective.lexDistort Set.univ ![10, 1, 1] ![5, 5, 1 - ε] := by
  have hx2_mem : (![10 - ε, 1 - ε, 1 - ε] : Fin 3 → ℝ) ∈ hartmanSet ε :=
    mem_hartmanSet_iff.mpr (Or.inr (Or.inl rfl))
  have hx3_mem : (![5, 5, 1 - ε] : Fin 3 → ℝ) ∈ hartmanSet ε :=
    mem_hartmanSet_iff.mpr (Or.inr (Or.inr rfl))
  refine ⟨lexmaxSet_hartmanSet hε0,
    (lexDistort_hartmanSet_le_iff hε0 hε5 hx2_mem).mpr (Or.inr rfl), ?_,
    (isHartmanLexApprox_hartmanSet_iff hε0 _).mpr (Or.inr rfl), ?_⟩
  · rw [isHartmanLexApprox_hartmanSet_iff hε0]
    rintro (h | h)
    · have := congr_fun h 1; norm_num at this; linarith
    · have := congr_fun h 1; norm_num at this; linarith
  · by_contra! hle
    rcases (lexDistort_hartmanSet_le_iff hε0 hε5 hx3_mem).mp hle with h | h
    · have := congr_fun h 0; norm_num at this
    · have := congr_fun h 1; norm_num at this; linarith

end HartmanComparison

end Papers.arxiv_2405_01387
