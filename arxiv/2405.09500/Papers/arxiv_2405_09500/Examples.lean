module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Larry G. Epstein and Kaushil Patel,
   "Identifying Heterogeneous Decision Rules From Choices When Menus Are Unobserved",
   arXiv:2405.09500 (v1), https://arxiv.org/abs/2405.09500. Original paper copyright (c) 2024
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09500.MainTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singleton Menus, Preference Maximization, and Menu Homogeneity

This module formalizes the choice-rule specializations and illustrative examples at the end of
Section 2.3 (lines 823–940) of Larry G. Epstein and Kaushil Patel, *"Identifying Heterogeneous
Decision Rules From Choices When Menus Are Unobserved"* (`arXiv:2405.09500v1`):

1. **Choice functions and complete singleton collections**:
   - `IsChoiceFunction`: requirement $d(A) \in A$ for all menus $A \in \mathcal{A}$.
   - `choiceSet_eq_univ_of_singleton_mem`: if $\mathcal{A}$ contains all
     singletons $\{x\}$, then $C_d = X$.
   - `rationalizes_ignorance_of_all_singletons`: when $\mathcal{A}$ includes all
     singletons and there is complete ignorance about menus, every $Q \in \Delta(\mathcal{D})$
     rationalizes (and menu-rationalizes) every $\lambda \in \Delta(X)$.
2. **Preference maximization and Example 1 (singleton menus)**:
   - `prefChoice`: choice function induced by maximizing a strict preference order
     $\sigma : \mathrm{Fin}\,|X| \simeq X$ over nonempty menus.
   - `ex1Order`: the six strict preference orders on
     $\{a, b, c\} \simeq \mathrm{Fin}\,3$.
   - `ex1_rationalizes_iff` and `ex1_removed_rationalizes_iff`: exact
     reduced inequality characterizations with and without the singleton menu $\{a\}$.
   - `ex1_numerical_witness`: concrete numerical witness
     $\lambda = (1/2, 1/4, 1/4)$ and $Q = (1/4, 0, 1/4, 1/4, 0, 1/4)$ rationalizable with $\{a\}$
     present but not when $\{a\}$ is removed.
3. **Menu homogeneity and Example 2 (menu homogeneity)**:
   - `MenuHomogeneousRationalizes`: menu-rationalizability under a common menu
     distribution $\pi_d = \pi$ across all decision rules $d$.
   - `ex2_heterogeneous_witness`, `ex2_not_menuHomogeneous`, and
     `ex2_menuHomogeneous_unique`: proof that $Q = (2/3, 1/3)$ menu-rationalizes
     the uniform distribution $\lambda = (1/3, 1/3, 1/3)$ with rule-dependent menus, fails under
     menu-homogeneity, and that $(1/2, 1/2)$ is the unique menu-homogeneous rationalizing measure.

## Main declarations

- `IsChoiceFunction`
- `choiceSet_eq_univ_of_singleton_mem`
- `rationalizes_ignorance_of_all_singletons`
- `prefChoice`, `prefChoice_mem`, `prefChoice_eq_iff`
- `ex1Order`, `ex1Menus`, `ex1MenusRemoved`
- `ex1_rationalizes_iff`, `ex1_removed_rationalizes_iff`
- `ex1_numerical_witness`
- `MenuHomogeneousRationalizes`
- `MenuHomogeneousRationalizes.menuRationalizes`
- `ex2Menus`, `ex2_heterogeneous_witness`
- `ex2_not_menuHomogeneous`, `ex2_menuHomogeneous_unique`

## Source correspondence

- Section 2.3, all-singletons observation (lines 828–830):
  `IsChoiceFunction`, `choiceSet_eq_univ_of_singleton_mem`,
  `rationalizes_ignorance_of_all_singletons`.
- Section 2.3, Example 1 (singleton menus, lines 835–883):
  `prefChoice`, `ex1Order`, `ex1Menus`,
  `ex1MenusRemoved`, `ex1_rationalizes_iff`,
  `ex1_removed_rationalizes_iff`, `ex1_numerical_witness`.
- Section 2.3, Example 2 (menu homogeneity, lines 886–940):
  `MenuHomogeneousRationalizes`,
  `MenuHomogeneousRationalizes.menuRationalizes`,
  `ex2Menus`, `ex2_heterogeneous_witness`,
  `ex2_not_menuHomogeneous`, `ex2_menuHomogeneous_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory
open PaperLib.ProbabilityTheory

namespace Papers.arxiv_2405_09500

/-! ### 1. Choice functions and complete singleton collections -/

section AllSingletons

/-- A decision rule `d : ↥𝒜 → X` is a choice function if `d A ∈ A.1` for every menu `A : ↥𝒜`. -/
def IsChoiceFunction {X : Type*} (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) : Prop :=
  ∀ A : ↥𝒜, d A ∈ A.1

/-- Definitional unfolding of `IsChoiceFunction`. -/
theorem IsChoiceFunction_def {X : Type*} (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) :
    IsChoiceFunction 𝒜 d = ∀ A : ↥𝒜, d A ∈ A.1 :=
  rfl

/-- Characterization of `IsChoiceFunction`. -/
@[simp, grind =]
theorem isChoiceFunction_iff {X : Type*} (𝒜 : Finset (Finset X)) (d : ↥𝒜 → X) :
    IsChoiceFunction 𝒜 d ↔ ∀ A : ↥𝒜, d A ∈ A.1 :=
  Iff.rfl

/-- If `𝒜` contains all singleton menus `{x}` (`x : X`) and `d` is a choice function, then
`choiceSet 𝒜 d = Finset.univ`. -/
theorem choiceSet_eq_univ_of_singleton_mem {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} (hsingle : ∀ x : X, {x} ∈ 𝒜)
    {d : ↥𝒜 → X} (hd : IsChoiceFunction 𝒜 d) :
    choiceSet 𝒜 d = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_choiceSet_iff]
  refine ⟨⟨{x}, hsingle x⟩, ?_⟩
  exact Finset.mem_singleton.mp (hd ⟨{x}, hsingle x⟩)

/-- When `𝒜` includes all singletons and there is complete ignorance about menus, every
probability distribution `Q` over choice functions rationalizes (and menu-rationalizes) every
empirical probability distribution `emp` (Section 2.3, lines 828–830). -/
theorem rationalizes_ignorance_of_all_singletons {X D : Type*} [Fintype X] [Fintype D]
    [DecidableEq X] {𝒜 : Finset (Finset X)} (hsingle : ∀ x : X, {x} ∈ 𝒜)
    {d : D → ↥𝒜 → X} (hd : ∀ i, IsChoiceFunction 𝒜 (d i))
    {emp : X → ℝ} (hemp : IsProbDist emp) {Q : D → ℝ} (hQ : IsProbDist Q) :
    Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q ∧
      MenuRationalizes 𝒜 d (fun _ ↦ ignoranceSet ↥𝒜) emp Q := by
  obtain ⟨x₀⟩ := hemp.nonempty
  have h𝒜 : 𝒜.Nonempty := ⟨{x₀}, hsingle x₀⟩
  have hC : ∀ i : D, choiceSet 𝒜 (d i) = Finset.univ :=
    fun i ↦ choiceSet_eq_univ_of_singleton_mem hsingle (hd i)
  have hRat : Rationalizes 𝒜 d (fun i ↦ ignoranceSet ↥(choiceSet 𝒜 (d i))) emp Q := by
    rw [rationalizes_ignorance_iff_forall_filter_le h𝒜 d hemp Q]
    refine ⟨hQ, fun K ↦ ?_⟩
    simp_rw [hC]
    by_cases hK : Finset.univ ⊆ K
    · have hKuniv : K = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hK (Finset.mem_univ x)
      rw [hKuniv, hemp.sum_eq_one]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hQ.nonneg i).trans_eq hQ.sum_eq_one
    · have hemp_filt :
          (Finset.univ : Finset D).filter (fun _ ↦ Finset.univ ⊆ K) = ∅ := by
        ext i
        simp [hK]
      rw [hemp_filt, Finset.sum_empty]
      exact Finset.sum_nonneg fun x _ ↦ hemp.nonneg x
  exact ⟨hRat, (menuRationalizes_ignorance_iff_rationalizes_ignorance 𝒜 d emp Q).mpr hRat⟩

end AllSingletons

/-! ### 2. Preference maximization and Example 1 (singleton menus) -/

section PreferenceMaximization

/-- The choice function induced by maximizing a strict preference order
`σ : Fin (Fintype.card X) ≃ X` (where smaller index means strictly more preferred) over nonempty
menus in `𝒜`. -/
def prefChoice {X : Type*} [Fintype X]
    (𝒜 : Finset (Finset X)) (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty)
    (σ : Fin (Fintype.card X) ≃ X) (A : ↥𝒜) : X :=
  σ ((A.1.image σ.symm).min' ((h𝒜 A.1 A.2).image σ.symm))

/-- `prefChoice` always selects an alternative belonging to the menu `A`. -/
theorem prefChoice_mem {X : Type*} [Fintype X]
    (𝒜 : Finset (Finset X)) (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty)
    (σ : Fin (Fintype.card X) ≃ X) :
    IsChoiceFunction 𝒜 (prefChoice 𝒜 h𝒜 σ) := by
  intro A
  have hmem := Finset.min'_mem (A.1.image σ.symm) ((h𝒜 A.1 A.2).image σ.symm)
  rw [Finset.mem_image] at hmem
  obtain ⟨x, hxA, hxEq⟩ := hmem
  dsimp only [prefChoice]
  rw [← hxEq, σ.apply_symm_apply]
  exact hxA

/-- Characterization of `prefChoice 𝒜 h𝒜 σ A = x` as `x ∈ A` having minimal rank `σ.symm x`. -/
theorem prefChoice_eq_iff {X : Type*} [Fintype X]
    (𝒜 : Finset (Finset X)) (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty)
    (σ : Fin (Fintype.card X) ≃ X) (A : ↥𝒜) (x : X) :
    prefChoice 𝒜 h𝒜 σ A = x ↔ x ∈ A.1 ∧ ∀ y ∈ A.1, σ.symm x ≤ σ.symm y := by
  dsimp only [prefChoice]
  refine ⟨fun h ↦ ?_, fun ⟨hxA, hmin⟩ ↦ ?_⟩
  · have hidx : (A.1.image σ.symm).min' ((h𝒜 A.1 A.2).image σ.symm) = σ.symm x := by
      rw [← h, σ.symm_apply_apply]
    have hmem : σ.symm x ∈ A.1.image σ.symm := by
      rw [← hidx]
      exact Finset.min'_mem _ _
    rw [Finset.mem_image] at hmem
    obtain ⟨z, hzA, hzEq⟩ := hmem
    have hzx : z = x := σ.symm.injective hzEq
    subst hzx
    refine ⟨hzA, fun y hyA ↦ ?_⟩
    rw [← hidx]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ.symm hyA)
  · have hidx : (A.1.image σ.symm).min' ((h𝒜 A.1 A.2).image σ.symm) = σ.symm x := by
      refine le_antisymm
        (Finset.min'_le _ (σ.symm x) (Finset.mem_image_of_mem σ.symm hxA))
        (Finset.le_min' (A.1.image σ.symm) ((h𝒜 A.1 A.2).image σ.symm) (σ.symm x) fun k hk ↦ ?_)
      rw [Finset.mem_image] at hk
      obtain ⟨y, hyA, rfl⟩ := hk
      exact hmin y hyA
    rw [hidx, σ.apply_symm_apply]

/-- Sufficient condition for `prefChoice 𝒜 h𝒜 σ A = x` via strict rank dominance. -/
theorem prefChoice_eq_of_lt {X : Type*} [Fintype X]
    (𝒜 : Finset (Finset X)) (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty)
    (σ : Fin (Fintype.card X) ≃ X) (A : ↥𝒜) (x : X)
    (hxA : x ∈ A.1) (hlt : ∀ y ∈ A.1, y ≠ x → σ.symm x < σ.symm y) :
    prefChoice 𝒜 h𝒜 σ A = x := by
  rw [prefChoice_eq_iff]
  refine ⟨hxA, fun y hyA ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx
    exact le_rfl
  · exact (hlt y hyA hyx).le

end PreferenceMaximization

section Example1

/-- Helper constructor building a permutation on `Fin 3` from explicit forward and inverse
maps. -/
def perm3 (f g : Fin 3 → Fin 3) (hfg : ∀ i : Fin 3, g (f i) = i)
    (hgf : ∀ i : Fin 3, f (g i) = i) : Fin 3 ≃ Fin 3 where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

/-- The six strict preference orders on `Fin 3` (`0 = a, 1 = b, 2 = c`) in Example 1:
`0: a ≻ b ≻ c`, `1: a ≻ c ≻ b`, `2: b ≻ a ≻ c`, `3: b ≻ c ≻ a`, `4: c ≻ a ≻ b`, `5: c ≻ b ≻ a`. -/
def ex1Order (i : Fin 6) : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
  match i with
  | ⟨0, _⟩ => perm3 ![0, 1, 2] ![0, 1, 2] (by decide) (by decide)
  | ⟨1, _⟩ => perm3 ![0, 2, 1] ![0, 2, 1] (by decide) (by decide)
  | ⟨2, _⟩ => perm3 ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)
  | ⟨3, _⟩ => perm3 ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)
  | ⟨4, _⟩ => perm3 ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)
  | ⟨5, _⟩ => perm3 ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)

/-- The nested menu collection `𝒜 = {{a}, {a, b}, {a, b, c}}` (`0 = a, 1 = b, 2 = c`) in
Example 1. -/
def ex1Menus : Finset (Finset (Fin 3)) :=
  {{0}, {0, 1}, {0, 1, 2}}

/-- The reduced menu collection `𝒜' = {{a, b}, {a, b, c}}` obtained by removing `{a}` in
Example 1. -/
def ex1MenusRemoved : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 1, 2}}

/-- Every menu in `ex1Menus` is nonempty. -/
theorem ex1Menus_nonempty_mem : ∀ A ∈ ex1Menus, A.Nonempty := by
  decide

/-- Every menu in `ex1MenusRemoved` is nonempty. -/
theorem ex1MenusRemoved_nonempty_mem : ∀ A ∈ ex1MenusRemoved, A.Nonempty := by
  decide

private lemma choiceSet_fin3_eq {𝒜 : Finset (Finset (Fin 3))}
    (d : ↥𝒜 → Fin 3) (S : Finset (Fin 3))
    (h1 : ∀ A : ↥𝒜, d A ∈ S)
    (h2 : ∀ x ∈ S, ∃ A : ↥𝒜, d A = x) :
    choiceSet 𝒜 d = S := by
  ext x
  rw [mem_choiceSet_iff]
  exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ h1 A, h2 x⟩

private lemma prefChoice_ex1Order_eval {𝒜 : Finset (Finset (Fin 3))}
    (h𝒜 : ∀ A ∈ 𝒜, A.Nonempty) (i : Fin 6) (A : ↥𝒜) (x : Fin 3)
    (h : x ∈ A.1 ∧ ∀ y ∈ A.1, y ≠ x → (ex1Order i).symm x < (ex1Order i).symm y) :
    prefChoice 𝒜 h𝒜 (ex1Order i) A = x :=
  prefChoice_eq_of_lt 𝒜 h𝒜 (ex1Order i) A x h.1 h.2

/-- Explicit choice sets `C_i` (`i : Fin 6`) for the six preference orders on `ex1Menus`. -/
theorem ex1_choiceSet_eq (i : Fin 6) :
    choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) =
      match i with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {0}
      | ⟨2, _⟩ => {0, 1}
      | ⟨3, _⟩ => {0, 1}
      | ⟨4, _⟩ => {0, 2}
      | ⟨5, _⟩ => {0, 1, 2} := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine choiceSet_fin3_eq _ {0} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h0 : prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order 0) ⟨A, hA⟩ = 0 :=
        prefChoice_ex1Order_eval ex1Menus_nonempty_mem 0 ⟨A, hA⟩ 0 (by revert A hA; decide)
      rw [h0]
      decide
    · obtain rfl : x = 0 := by revert x hx; decide
      exact ⟨⟨{0}, by decide⟩,
        prefChoice_ex1Order_eval ex1Menus_nonempty_mem 0 ⟨{0}, by decide⟩ 0 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h0 : prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order 1) ⟨A, hA⟩ = 0 :=
        prefChoice_ex1Order_eval ex1Menus_nonempty_mem 1 ⟨A, hA⟩ 0 (by revert A hA; decide)
      rw [h0]
      decide
    · obtain rfl : x = 0 := by revert x hx; decide
      exact ⟨⟨{0}, by decide⟩,
        prefChoice_ex1Order_eval ex1Menus_nonempty_mem 1 ⟨{0}, by decide⟩ 0 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0, 1} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0} ∨ A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 2 ⟨{0}, by decide⟩ 0 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 2 ⟨{0, 1}, by decide⟩ 1 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 2 ⟨{0, 1, 2}, by decide⟩ 1 (by decide)]
        decide
    · have hx_cases : x = 0 ∨ x = 1 := by revert x hx; decide
      rcases hx_cases with rfl | rfl
      · exact ⟨⟨{0}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 2 ⟨{0}, by decide⟩ 0 (by decide)⟩
      · exact ⟨⟨{0, 1}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 2 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0, 1} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0} ∨ A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 3 ⟨{0}, by decide⟩ 0 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 3 ⟨{0, 1}, by decide⟩ 1 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 3 ⟨{0, 1, 2}, by decide⟩ 1 (by decide)]
        decide
    · have hx_cases : x = 0 ∨ x = 1 := by revert x hx; decide
      rcases hx_cases with rfl | rfl
      · exact ⟨⟨{0}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 3 ⟨{0}, by decide⟩ 0 (by decide)⟩
      · exact ⟨⟨{0, 1}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 3 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0, 2} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0} ∨ A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 4 ⟨{0}, by decide⟩ 0 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 4 ⟨{0, 1}, by decide⟩ 0 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 4 ⟨{0, 1, 2}, by decide⟩ 2 (by decide)]
        decide
    · have hx_cases : x = 0 ∨ x = 2 := by revert x hx; decide
      rcases hx_cases with rfl | rfl
      · exact ⟨⟨{0}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 4 ⟨{0}, by decide⟩ 0 (by decide)⟩
      · exact ⟨⟨{0, 1, 2}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 4 ⟨{0, 1, 2}, by decide⟩ 2 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0, 1, 2} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0} ∨ A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0}, by decide⟩ 0 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0, 1}, by decide⟩ 1 (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0, 1, 2}, by decide⟩ 2 (by decide)]
        decide
    · have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 := by revert x hx; decide
      rcases hx_cases with rfl | rfl | rfl
      · exact ⟨⟨{0}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0}, by decide⟩ 0 (by decide)⟩
      · exact ⟨⟨{0, 1}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
      · exact ⟨⟨{0, 1, 2}, by decide⟩,
          prefChoice_ex1Order_eval ex1Menus_nonempty_mem 5 ⟨{0, 1, 2}, by decide⟩ 2 (by decide)⟩

/-- Explicit choice sets `C'_i` (`i : Fin 6`) when `{a}` is deleted (`ex1MenusRemoved`). -/
theorem ex1_removed_choiceSet_eq (i : Fin 6) :
    choiceSet ex1MenusRemoved
        (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) =
      match i with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => {0}
      | ⟨2, _⟩ => {1}
      | ⟨3, _⟩ => {1}
      | ⟨4, _⟩ => {0, 2}
      | ⟨5, _⟩ => {1, 2} := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine choiceSet_fin3_eq _ {0} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h0 : prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order 0) ⟨A, hA⟩ = 0 :=
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 0 ⟨A, hA⟩ 0 (by revert A hA; decide)
      rw [h0]
      decide
    · obtain rfl : x = 0 := by revert x hx; decide
      exact ⟨⟨{0, 1}, by decide⟩,
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 0 ⟨{0, 1}, by decide⟩ 0 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h0 : prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order 1) ⟨A, hA⟩ = 0 :=
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 1 ⟨A, hA⟩ 0 (by revert A hA; decide)
      rw [h0]
      decide
    · obtain rfl : x = 0 := by revert x hx; decide
      exact ⟨⟨{0, 1}, by decide⟩,
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 1 ⟨{0, 1}, by decide⟩ 0 (by decide)⟩
  · refine choiceSet_fin3_eq _ {1} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order 2) ⟨A, hA⟩ = 1 :=
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 2 ⟨A, hA⟩ 1 (by revert A hA; decide)
      rw [h1]
      decide
    · obtain rfl : x = 1 := by revert x hx; decide
      exact ⟨⟨{0, 1}, by decide⟩,
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 2 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
  · refine choiceSet_fin3_eq _ {1} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order 3) ⟨A, hA⟩ = 1 :=
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 3 ⟨A, hA⟩ 1 (by revert A hA; decide)
      rw [h1]
      decide
    · obtain rfl : x = 1 := by revert x hx; decide
      exact ⟨⟨{0, 1}, by decide⟩,
        prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 3 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
  · refine choiceSet_fin3_eq _ {0, 2} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 4 ⟨{0, 1}, by decide⟩ 0
          (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 4 ⟨{0, 1, 2}, by decide⟩ 2
          (by decide)]
        decide
    · have hx_cases : x = 0 ∨ x = 2 := by revert x hx; decide
      rcases hx_cases with rfl | rfl
      · exact ⟨⟨{0, 1}, by decide⟩,
          prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 4 ⟨{0, 1}, by decide⟩ 0 (by decide)⟩
      · exact ⟨⟨{0, 1, 2}, by decide⟩,
          prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 4 ⟨{0, 1, 2}, by decide⟩ 2
            (by decide)⟩
  · refine choiceSet_fin3_eq _ {1, 2} (fun ⟨A, hA⟩ ↦ ?_) (fun x hx ↦ ?_)
    · have hA_cases : A = {0, 1} ∨ A = {0, 1, 2} := by revert A hA; decide
      rcases hA_cases with rfl | rfl
      · rw [prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 5 ⟨{0, 1}, by decide⟩ 1
          (by decide)]
        decide
      · rw [prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 5 ⟨{0, 1, 2}, by decide⟩ 2
          (by decide)]
        decide
    · have hx_cases : x = 1 ∨ x = 2 := by revert x hx; decide
      rcases hx_cases with rfl | rfl
      · exact ⟨⟨{0, 1}, by decide⟩,
          prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 5 ⟨{0, 1}, by decide⟩ 1 (by decide)⟩
      · exact ⟨⟨{0, 1, 2}, by decide⟩,
          prefChoice_ex1Order_eval ex1MenusRemoved_nonempty_mem 5 ⟨{0, 1, 2}, by decide⟩ 2
            (by decide)⟩

private lemma filter_fin6_eq {p : Fin 6 → Prop} [DecidablePred p] (S : Finset (Fin 6))
    (h : ∀ i : Fin 6, p i ↔ i ∈ S) :
    (Finset.univ : Finset (Fin 6)).filter p = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h i]

/-- Reduced three-inequality characterization of rationalizability under complete ignorance for
Example 1 (`ex1Menus = {{a}, {a, b}, {a, b, c}}`). -/
theorem ex1_rationalizes_iff {emp : Fin 3 → ℝ} (hemp : IsProbDist emp) (Q : Fin 6 → ℝ) :
    Rationalizes ex1Menus (fun i ↦ prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i))
        (fun _ ↦ ignoranceSet ↥(choiceSet ex1Menus _)) emp Q ↔
      IsProbDist Q ∧
        Q 0 + Q 1 ≤ emp 0 ∧
        Q 0 + Q 1 + Q 2 + Q 3 ≤ emp 0 + emp 1 ∧
        Q 0 + Q 1 + Q 4 ≤ emp 0 + emp 2 := by
  have h𝒜 : ex1Menus.Nonempty := ⟨{0}, by decide⟩
  rw [rationalizes_ignorance_iff_forall_filter_le h𝒜 _ hemp Q]
  refine and_congr_right fun hQ ↦ ⟨fun hK ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ K ↦ ?_⟩
  · have hspec := hK {0}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
              ({0} : Finset (Fin 3)))) =
          ({0, 1} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_singleton] at hspec
    rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    exact hspec
  · have hspec := hK {0, 1}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
              ({0, 1} : Finset (Fin 3)))) =
          ({0, 1, 2, 3} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1, 2, 3} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
    rw [hf] at hspec
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    linarith
  · have hspec := hK {0, 2}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
              ({0, 2} : Finset (Fin 3)))) =
          ({0, 1, 4} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1, 4} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
    rw [hf] at hspec
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    linarith
  · have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {2} ∨
        K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} ∨ K = {0, 1, 2} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                (∅ : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty, Finset.sum_empty]
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({0} : Finset (Fin 3)))) = {0, 1} :=
        filter_fin6_eq {0, 1} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
      exact h1
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({1} : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty, Finset.sum_singleton]
      exact hemp.nonneg 1
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({2} : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty, Finset.sum_singleton]
      exact hemp.nonneg 2
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({0, 1} : Finset (Fin 3)))) = {0, 1, 2, 3} :=
        filter_fin6_eq {0, 1, 2, 3} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({0, 2} : Finset (Fin 3)))) = {0, 1, 4} :=
        filter_fin6_eq {0, 1, 4} fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1Menus (prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i)) ⊆
                ({1, 2} : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty]
      exact Finset.sum_nonneg fun x _ ↦ hemp.nonneg x
    · have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, hemp.sum_eq_one]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hQ.nonneg i).trans_eq hQ.sum_eq_one

/-- Reduced five-inequality characterization of rationalizability when `{a}` is removed
(`ex1MenusRemoved = {{a, b}, {a, b, c}}`), adding `Q 2 + Q 3 ≤ emp 1` and
`Q 2 + Q 3 + Q 5 ≤ emp 1 + emp 2`. -/
theorem ex1_removed_rationalizes_iff {emp : Fin 3 → ℝ} (hemp : IsProbDist emp) (Q : Fin 6 → ℝ) :
    Rationalizes ex1MenusRemoved
        (fun i ↦ prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i))
        (fun _ ↦ ignoranceSet ↥(choiceSet ex1MenusRemoved _)) emp Q ↔
      IsProbDist Q ∧
        Q 0 + Q 1 ≤ emp 0 ∧
        Q 0 + Q 1 + Q 2 + Q 3 ≤ emp 0 + emp 1 ∧
        Q 0 + Q 1 + Q 4 ≤ emp 0 + emp 2 ∧
        Q 2 + Q 3 ≤ emp 1 ∧
        Q 2 + Q 3 + Q 5 ≤ emp 1 + emp 2 := by
  have h𝒜 : ex1MenusRemoved.Nonempty := ⟨{0, 1}, by decide⟩
  rw [rationalizes_ignorance_iff_forall_filter_le h𝒜 _ hemp Q]
  refine and_congr_right fun hQ ↦ ⟨fun hK ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4, h5⟩ K ↦ ?_⟩
  · have hspec := hK {0}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1MenusRemoved
                (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
              ({0} : Finset (Fin 3)))) =
          ({0, 1} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    exact hspec
  · have hspec := hK {0, 1}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1MenusRemoved
                (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
              ({0, 1} : Finset (Fin 3)))) =
          ({0, 1, 2, 3} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1, 2, 3} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    linarith
  · have hspec := hK {0, 2}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1MenusRemoved
                (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
              ({0, 2} : Finset (Fin 3)))) =
          ({0, 1, 4} : Finset (Fin 6)) :=
      filter_fin6_eq {0, 1, 4} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    linarith
  · have hspec := hK {1}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1MenusRemoved
                (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
              ({1} : Finset (Fin 3)))) =
          ({2, 3} : Finset (Fin 6)) :=
      filter_fin6_eq {2, 3} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    exact hspec
  · have hspec := hK {1, 2}
    have hf :
        (Finset.univ.filter (fun i : Fin 6 ↦
            choiceSet ex1MenusRemoved
                (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
              ({1, 2} : Finset (Fin 3)))) =
          ({2, 3, 5} : Finset (Fin 6)) :=
      filter_fin6_eq {2, 3, 5} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton] at hspec
    linarith
  · have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {2} ∨
        K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} ∨ K = {0, 1, 2} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                (∅ : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty, Finset.sum_empty]
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({0} : Finset (Fin 3)))) = {0, 1} :=
        filter_fin6_eq {0, 1} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
      exact h1
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({1} : Finset (Fin 3)))) = {2, 3} :=
        filter_fin6_eq {2, 3} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
      exact h4
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({2} : Finset (Fin 3)))) = ∅ :=
        filter_fin6_eq ∅ fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_empty, Finset.sum_singleton]
      exact hemp.nonneg 2
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({0, 1} : Finset (Fin 3)))) = {0, 1, 2, 3} :=
        filter_fin6_eq {0, 1, 2, 3} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({0, 2} : Finset (Fin 3)))) = {0, 1, 4} :=
        filter_fin6_eq {0, 1, 4} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · have hf :
          (Finset.univ.filter (fun i : Fin 6 ↦
              choiceSet ex1MenusRemoved
                  (prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i)) ⊆
                ({1, 2} : Finset (Fin 3)))) = {2, 3, 5} :=
        filter_fin6_eq {2, 3, 5} fun i ↦ by rw [ex1_removed_choiceSet_eq i]; revert i; decide
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      linarith
    · have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, hemp.sum_eq_one]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ ↦ hQ.nonneg i).trans_eq hQ.sum_eq_one

/-- Numerical witness for Example 1: for `emp = ![1/2, 1/4, 1/4]`, the distribution
`Q = ![1/4, 0, 1/4, 1/4, 0, 1/4]` rationalizes `emp` when `{a}` is included (`ex1Menus`),
but fails to rationalize `emp` when `{a}` is removed (`ex1MenusRemoved`). -/
theorem ex1_numerical_witness :
    let emp : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let Q : Fin 6 → ℝ := ![1 / 4, 0, 1 / 4, 1 / 4, 0, 1 / 4]
    IsProbDist emp ∧ IsProbDist Q ∧
      Rationalizes ex1Menus (fun i ↦ prefChoice ex1Menus ex1Menus_nonempty_mem (ex1Order i))
        (fun _ ↦ ignoranceSet ↥(choiceSet ex1Menus _)) emp Q ∧
      ¬ Rationalizes ex1MenusRemoved
        (fun i ↦ prefChoice ex1MenusRemoved ex1MenusRemoved_nonempty_mem (ex1Order i))
        (fun _ ↦ ignoranceSet ↥(choiceSet ex1MenusRemoved _)) emp Q := by
  intro emp Q
  have hemp : IsProbDist emp := by
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · fin_cases x <;> norm_num [emp]
    · rw [Fin.sum_univ_three]
      norm_num [emp]
  have hQ : IsProbDist Q := by
    refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [Q]
    · rw [Fin.sum_univ_six]
      norm_num [Q]
  refine ⟨hemp, hQ, ?_, ?_⟩
  · rw [ex1_rationalizes_iff hemp Q]
    refine ⟨hQ, ?_, ?_, ?_⟩ <;> norm_num [emp, Q]
  · rw [ex1_removed_rationalizes_iff hemp Q]
    rintro ⟨_, _, _, _, h4, _⟩
    norm_num [emp, Q] at h4

end Example1

/-! ### 3. Menu homogeneity and Example 2 (menu homogeneity) -/

section MenuHomogeneity

/-- Menu-homogeneous rationalization (Section 2.3, Example 2, lines 889–890): a distribution
`Q : D → ℝ` menu-rationalizes `emp : X → ℝ` with homogeneous menu distribution `π ∈ Pi` if
`Q` is a probability distribution and `emp a = ∑ i, Q i * inducedChoiceDist 𝒜 (d i) π a`
for every `a : X`. -/
def MenuHomogeneousRationalizes {X D : Type*} [Fintype D] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X) (Pi : Set (↥𝒜 → ℝ))
    (emp : X → ℝ) (Q : D → ℝ) : Prop :=
  IsProbDist Q ∧
    ∃ π ∈ Pi, ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) π a

/-- Definitional unfolding of `MenuHomogeneousRationalizes`. -/
theorem MenuHomogeneousRationalizes_def {X D : Type*} [Fintype D] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X) (Pi : Set (↥𝒜 → ℝ))
    (emp : X → ℝ) (Q : D → ℝ) :
    MenuHomogeneousRationalizes 𝒜 d Pi emp Q =
      (IsProbDist Q ∧
        ∃ π ∈ Pi, ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) π a) :=
  rfl

/-- Characterization of `MenuHomogeneousRationalizes`. -/
@[simp, grind =]
theorem menuHomogeneousRationalizes_iff {X D : Type*} [Fintype D] [DecidableEq X]
    (𝒜 : Finset (Finset X)) (d : D → ↥𝒜 → X) (Pi : Set (↥𝒜 → ℝ))
    (emp : X → ℝ) (Q : D → ℝ) :
    MenuHomogeneousRationalizes 𝒜 d Pi emp Q ↔
      IsProbDist Q ∧
        ∃ π ∈ Pi, ∀ a : X, emp a = ∑ i : D, Q i * inducedChoiceDist 𝒜 (d i) π a :=
  Iff.rfl

/-- Every menu-homogeneous rationalization is a menu-rationalization with constant menu credal set
`fun _ ↦ Pi`. -/
theorem MenuHomogeneousRationalizes.menuRationalizes {X D : Type*} [Fintype D] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {d : D → ↥𝒜 → X} {Pi : Set (↥𝒜 → ℝ)}
    {emp : X → ℝ} {Q : D → ℝ} (h : MenuHomogeneousRationalizes 𝒜 d Pi emp Q) :
    MenuRationalizes 𝒜 d (fun _ ↦ Pi) emp Q := by
  obtain ⟨hQ, π, hπ, hlam⟩ := h
  exact ⟨hQ, fun _ ↦ π, fun _ ↦ hπ, hlam⟩

/-- The menu collection `𝒜 = {{a, b}, {a, c}, {b, c}, {a, b, c}}` (`0 = a, 1 = b, 2 = c`) in
Example 2. -/
def ex2Menus : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}

/-- Every menu in `ex2Menus` is nonempty. -/
theorem ex2Menus_nonempty_mem : ∀ A ∈ ex2Menus, A.Nonempty := by
  decide

private lemma ex2_d0_eval (A : ↥ex2Menus) :
    prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) A =
      if A.1 = {1, 2} then 1 else 0 := by
  rcases A with ⟨A, hA⟩
  have hcases : A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by
    revert A hA
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 0 ⟨{0, 1}, by decide⟩ 0 (by decide)
  · rw [ite_eq_right (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 0 ⟨{0, 2}, by decide⟩ 0 (by decide)
  · rw [ite_eq_left rfl]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 0 ⟨{1, 2}, by decide⟩ 1 (by decide)
  · rw [ite_eq_right (by decide : ({0, 1, 2} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 0 ⟨{0, 1, 2}, by decide⟩ 0 (by decide)

private lemma ex2_d1_eval (A : ↥ex2Menus) :
    prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) A =
      if A.1 = {1, 2} then 2 else 0 := by
  rcases A with ⟨A, hA⟩
  have hcases : A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by
    revert A hA
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [ite_eq_right (by decide : ({0, 1} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 1 ⟨{0, 1}, by decide⟩ 0 (by decide)
  · rw [ite_eq_right (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 1 ⟨{0, 2}, by decide⟩ 0 (by decide)
  · rw [ite_eq_left rfl]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 1 ⟨{1, 2}, by decide⟩ 2 (by decide)
  · rw [ite_eq_right (by decide : ({0, 1, 2} : Finset (Fin 3)) ≠ {1, 2})]
    exact prefChoice_ex1Order_eval ex2Menus_nonempty_mem 1 ⟨{0, 1, 2}, by decide⟩ 0 (by decide)

private lemma ex2_induced_one (π : ↥ex2Menus → ℝ) :
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0)) π 1 =
      π ⟨{1, 2}, by decide⟩ ∧
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1)) π 1 = 0 := by
  rw [inducedChoiceDist_apply, inducedChoiceDist_apply]
  have hf0 :
      (Finset.univ.filter fun A : ↥ex2Menus ↦
          prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) A = 1) =
        ({⟨{1, 2}, by decide⟩} : Finset ↥ex2Menus) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ex2_d0_eval A]
    split_ifs with h
    · simp [Subtype.ext_iff, h]
    · simp [Subtype.ext_iff, h]
  have hf1 :
      (Finset.univ.filter fun A : ↥ex2Menus ↦
          prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) A = 1) = ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, ex2_d1_eval A]
    split_ifs <;> simp
  rw [hf0, Finset.sum_singleton, hf1, Finset.sum_empty]
  exact ⟨rfl, rfl⟩

private lemma ex2_induced_two (π : ↥ex2Menus → ℝ) :
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0)) π 2 = 0 ∧
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1)) π 2 =
      π ⟨{1, 2}, by decide⟩ := by
  rw [inducedChoiceDist_apply, inducedChoiceDist_apply]
  have hf0 :
      (Finset.univ.filter fun A : ↥ex2Menus ↦
          prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) A = 2) = ∅ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, ex2_d0_eval A]
    split_ifs <;> simp
  have hf1 :
      (Finset.univ.filter fun A : ↥ex2Menus ↦
          prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) A = 2) =
        ({⟨{1, 2}, by decide⟩} : Finset ↥ex2Menus) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ex2_d1_eval A]
    split_ifs with h
    · simp [Subtype.ext_iff, h]
    · simp [Subtype.ext_iff, h]
  rw [hf0, Finset.sum_empty, hf1, Finset.sum_singleton]
  exact ⟨rfl, rfl⟩

private lemma sum_ex2Menus (f : ↥ex2Menus → ℝ) :
    ∑ A : ↥ex2Menus, f A =
      f ⟨{0, 1}, by decide⟩ + f ⟨{0, 2}, by decide⟩ +
        f ⟨{1, 2}, by decide⟩ + f ⟨{0, 1, 2}, by decide⟩ := by
  have huniv : (Finset.univ : Finset ↥ex2Menus) =
      {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩,
        ⟨{1, 2}, by decide⟩, ⟨{0, 1, 2}, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma ex2_induced_zero {π : ↥ex2Menus → ℝ} (hπ : IsProbDist π) :
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0)) π 0 =
      1 - π ⟨{1, 2}, by decide⟩ ∧
    inducedChoiceDist ex2Menus
        (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1)) π 0 =
      1 - π ⟨{1, 2}, by decide⟩ := by
  have hsum0 :
      (∑ a : Fin 3, inducedChoiceDist ex2Menus
          (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0)) π a) = 1 :=
    (isProbDist_inducedChoiceDist ex2Menus _ hπ).sum_eq_one
  have hsum1 :
      (∑ a : Fin 3, inducedChoiceDist ex2Menus
          (prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1)) π a) = 1 :=
    (isProbDist_inducedChoiceDist ex2Menus _ hπ).sum_eq_one
  rw [Fin.sum_univ_three, (ex2_induced_one π).1, (ex2_induced_two π).1] at hsum0
  rw [Fin.sum_univ_three, (ex2_induced_one π).2, (ex2_induced_two π).2] at hsum1
  exact ⟨by linarith, by linarith⟩

/-- In Example 2, with preference orders `ex1Order 0` (`a ≻ b ≻ c`) and `ex1Order 1` (`a ≻ c ≻ b`)
and uniform empirical distribution `emp = fun _ ↦ 1/3`, the heterogeneous preference distribution
`QHat = ![2/3, 1/3]` menu-rationalizes `emp` under complete ignorance over `ex2Menus`. -/
theorem ex2_heterogeneous_witness :
    let d : Fin 2 → ↥ex2Menus → Fin 3 :=
      fun i ↦ prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order (i.castAdd 4))
    let emp : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let QHat : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    MenuRationalizes ex2Menus d (fun _ ↦ ignoranceSet ↥ex2Menus) emp QHat := by
  intro d emp QHat
  have hQ : IsProbDist QHat := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [QHat], by
    rw [Fin.sum_univ_two]
    norm_num [QHat]⟩
  let π₀ : ↥ex2Menus → ℝ := fun A ↦
    if A.1 = {1, 2} then 1 / 2 else if A.1 = {0, 1} then 1 / 2 else 0
  let π₁ : ↥ex2Menus → ℝ := fun A ↦ if A.1 = {1, 2} then 1 else 0
  have hπ₀ : IsProbDist π₀ := isProbDist_iff.mpr ⟨fun A ↦ by
    dsimp only [π₀]
    split_ifs <;> norm_num, by
    rw [sum_ex2Menus]
    dsimp only [π₀]
    rw [ite_eq_right (by decide), ite_eq_left rfl,
      ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl,
      ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num⟩
  have hπ₁ : IsProbDist π₁ := isProbDist_iff.mpr ⟨fun A ↦ by
    dsimp only [π₁]
    split_ifs <;> norm_num, by
    rw [sum_ex2Menus]
    dsimp only [π₁]
    rw [ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, ite_eq_right (by decide)]
    norm_num⟩
  refine ⟨hQ, fun i ↦ if i = 0 then π₀ else π₁, fun i ↦ by
    fin_cases i
    · exact mem_ignoranceSet_iff.mpr hπ₀
    · exact mem_ignoranceSet_iff.mpr hπ₁, fun a ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hd0 : d 0 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) := rfl
  have hd1 : d 1 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) := rfl
  simp only [↓reduceIte, one_ne_zero, hd0, hd1]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    revert a
    decide
  rcases ha with rfl | rfl | rfl
  · rw [(ex2_induced_zero hπ₀).1, (ex2_induced_zero hπ₁).2]
    dsimp only [emp, QHat, π₀, π₁]
    rw [ite_eq_left rfl]
    norm_num
  · rw [(ex2_induced_one π₀).1, (ex2_induced_one π₁).2]
    dsimp only [emp, QHat, π₀, π₁]
    rw [ite_eq_left rfl]
    norm_num
  · rw [(ex2_induced_two π₀).1, (ex2_induced_two π₁).2]
    dsimp only [emp, QHat, π₁]
    rw [ite_eq_left rfl]
    norm_num

/-- In Example 2, `QHat = ![2/3, 1/3]` cannot menu-rationalize `emp = fun _ ↦ 1/3` under
menu-homogeneity. -/
theorem ex2_not_menuHomogeneous :
    let d : Fin 2 → ↥ex2Menus → Fin 3 :=
      fun i ↦ prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order (i.castAdd 4))
    let emp : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let QHat : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    ¬ MenuHomogeneousRationalizes ex2Menus d (ignoranceSet ↥ex2Menus) emp QHat := by
  intro d emp QHat ⟨_, π, _, hlam⟩
  have h1 := hlam 1
  have h2 := hlam 2
  rw [Fin.sum_univ_two] at h1 h2
  have hd0 : d 0 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) := rfl
  have hd1 : d 1 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) := rfl
  rw [hd0, hd1, (ex2_induced_one π).1, (ex2_induced_one π).2] at h1
  rw [hd0, hd1, (ex2_induced_two π).1, (ex2_induced_two π).2] at h2
  dsimp only [emp, QHat] at h1 h2
  norm_num at h1 h2
  linarith

/-- In Example 2, under menu-homogeneity, the sharp identified set for `emp = fun _ ↦ 1/3` is
nonempty and consists solely of the uniform preference distribution `fun _ ↦ 1 / 2`. -/
theorem ex2_menuHomogeneous_unique :
    let d : Fin 2 → ↥ex2Menus → Fin 3 :=
      fun i ↦ prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order (i.castAdd 4))
    let emp : Fin 3 → ℝ := fun _ ↦ 1 / 3
    ∀ Q : Fin 2 → ℝ,
      MenuHomogeneousRationalizes ex2Menus d (ignoranceSet ↥ex2Menus) emp Q ↔
        Q = fun _ ↦ 1 / 2 := by
  intro d emp Q
  have hd0 : d 0 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 0) := rfl
  have hd1 : d 1 = prefChoice ex2Menus ex2Menus_nonempty_mem (ex1Order 1) := rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨hQ, π, _, hlam⟩
    have h1 := hlam 1
    have h2 := hlam 2
    rw [Fin.sum_univ_two, hd0, hd1, (ex2_induced_one π).1, (ex2_induced_one π).2] at h1
    rw [Fin.sum_univ_two, hd0, hd1, (ex2_induced_two π).1, (ex2_induced_two π).2] at h2
    dsimp only [emp] at h1 h2
    have hpi_ne : π ⟨{1, 2}, by decide⟩ ≠ 0 := by
      intro hzero
      rw [hzero] at h1
      norm_num at h1
    have hq_eq : Q 0 = Q 1 := by
      have hmul : Q 0 * π ⟨{1, 2}, by decide⟩ = Q 1 * π ⟨{1, 2}, by decide⟩ := by linarith
      exact mul_right_cancel₀ hpi_ne hmul
    have hsumQ := hQ.sum_eq_one
    rw [Fin.sum_univ_two, ← hq_eq] at hsumQ
    have hq0 : Q 0 = 1 / 2 := by linarith
    have hq1 : Q 1 = 1 / 2 := by linarith
    ext i
    fin_cases i
    · exact hq0
    · exact hq1
  · rintro rfl
    have hQ : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
      isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
    let π : ↥ex2Menus → ℝ := fun A ↦
      if A.1 = {1, 2} then 2 / 3 else if A.1 = {0, 1} then 1 / 3 else 0
    have hπ : IsProbDist π := isProbDist_iff.mpr ⟨fun A ↦ by
      dsimp only [π]
      split_ifs <;> norm_num, by
      rw [sum_ex2Menus]
      dsimp only [π]
      rw [ite_eq_right (by decide), ite_eq_left rfl,
        ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl,
        ite_eq_right (by decide), ite_eq_right (by decide)]
      norm_num⟩
    refine ⟨hQ, π, mem_ignoranceSet_iff.mpr hπ, fun a ↦ ?_⟩
    rw [Fin.sum_univ_two, hd0, hd1]
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
      revert a
      decide
    rcases ha with rfl | rfl | rfl
    · rw [(ex2_induced_zero hπ).1, (ex2_induced_zero hπ).2]
      dsimp only [emp, π]
      rw [ite_eq_left rfl]
      norm_num
    · rw [(ex2_induced_one π).1, (ex2_induced_one π).2]
      dsimp only [emp, π]
      rw [ite_eq_left rfl]
      norm_num
    · rw [(ex2_induced_two π).1, (ex2_induced_two π).2]
      dsimp only [emp, π]
      rw [ite_eq_left rfl]
      norm_num

end MenuHomogeneity

end Papers.arxiv_2405_09500
