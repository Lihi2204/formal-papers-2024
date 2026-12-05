module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.FourCubeBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Explicit Rainbow-Free 23-Coloring of `[3]^4` and Corollary 4.10

This module formalizes the explicit rainbow-free 23-coloring of `[3]^4` (Figure 14) and
Corollary 4.10 (`24 ≤ ah(3, 4) ≤ 27`) of Section 4 of Michael Zheng's preprint
*"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`).

## Main declarations

- `Papers.arxiv_2410_12192.rf23Excluded`: the five excluded vertices
  `{(1,1,1,1), (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)}` of `[3]^4`.
- `Papers.arxiv_2410_12192.rf23Set`: the 22 singleton vertices of `[3]^4` with coordinate sum
  `≡ 1 (mod 3)` outside `rf23Excluded`.
- `Papers.arxiv_2410_12192.rf23Coloring`: the explicit rainbow-free 23-coloring of `[3]^4`.
- `Papers.arxiv_2410_12192.rf23Coloring_image_card` and
  `Papers.arxiv_2410_12192.rf23Coloring_isRainbowFree`: verification that `rf23Coloring` uses
  23 colors and admits no rainbow combinatorial line.
- `Papers.arxiv_2410_12192.corollary_4_10_four_cube_range`: Corollary 4.10, `24 ≤ ah(3, 4) ≤ 27`.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Corollary 4.10 (`Anti_Hales_Jewett_Hypercubes.tex:254-263`, Figure 14):
  `rf23Excluded`, `rf23Set`, `rf23Coloring`, `corollary_4_10_four_cube_range`.

## Formalization Notes

None in this module (`Anti_Hales_Jewett_Hypercubes.tex:254-263`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-- The 5 vertices with coordinate sum `≡ 1 (mod 3)` omitted from the singleton set of the
rainbow-free 23-coloring of `[3]^4`. -/
def rf23Excluded : Finset (Fin 4 → Fin 3) :=
  {vec4 1 1 1 1, vec4 1 0 0 0, vec4 0 1 0 0, vec4 0 0 1 0, vec4 0 0 0 1}

/-- Definitional equality for `rf23Excluded`. -/
theorem rf23Excluded_def :
    rf23Excluded = {vec4 1 1 1 1, vec4 1 0 0 0, vec4 0 1 0 0, vec4 0 0 1 0, vec4 0 0 0 1} := by
  unfold rf23Excluded; rfl

/-- The 22 singleton vertices of the rainbow-free 23-coloring of `[3]^4`: points with coordinate
sum `≡ 1 (mod 3)` outside `rf23Excluded`. -/
def rf23Set : Finset (Fin 4 → Fin 3) :=
  (Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1)) \ rf23Excluded

/-- Definitional equality for `rf23Set`. -/
theorem rf23Set_def :
    rf23Set =
      (Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1)) \
        rf23Excluded := by
  unfold rf23Set; rfl

@[simp]
theorem mem_rf23Set {v : Fin 4 → Fin 3} :
    v ∈ rf23Set ↔ ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1 ∧ v ∉ rf23Excluded := by
  rw [rf23Set_def, Finset.mem_sdiff, Finset.mem_filter]
  simp

/-- Explicit rainbow-free 23-coloring of `[3]^4` (Figure 14): each vertex in `rf23Set` receives its
own singleton color `some v`, and the remaining 59 vertices receive the dominant color `none`. -/
def rf23Coloring (v : Fin 4 → Fin 3) : Option (Fin 4 → Fin 3) :=
  if v ∈ rf23Set then some v else none

/-- Definitional equality for `rf23Coloring`. -/
theorem rf23Coloring_def (v : Fin 4 → Fin 3) :
    rf23Coloring v = if v ∈ rf23Set then some v else none := by
  unfold rf23Coloring; rfl

private lemma rf23Excluded_card : rf23Excluded.card = 5 := by
  rw [rf23Excluded_def]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by simp)]

private lemma rf23Excluded_subset :
    rf23Excluded ⊆
      Finset.univ.filter (fun v : Fin 4 → Fin 3 ↦
        ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1) := by
  intro v hv
  rw [rf23Excluded_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at hv
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ v, ?_⟩
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma fourCube_sum_mod3_one_card :
    (Finset.univ.filter (fun v : Fin 4 → Fin 3 ↦
      ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1)).card = 27 := by
  have hbij :
      (Finset.univ.filter (fun v : Fin 4 → Fin 3 ↦
        ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) % 3 = 1)).card =
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).card := by
    refine Finset.card_bij (fun v _ ↦ (v 0, v 1, v 2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      have h0 : v₁ 0 = v₂ 0 := congrArg Prod.fst heq
      have h1 : v₁ 1 = v₂ 1 := congrArg (fun p ↦ p.2.1) heq
      have h2 : v₁ 2 = v₂ 2 := congrArg (fun p ↦ p.2.2) heq
      have hm1 := (Finset.mem_filter.mp hv₁).2
      have hm2 := (Finset.mem_filter.mp hv₂).2
      have h3v : (v₁ 3).1 = (v₂ 3).1 := by
        have := (v₁ 3).2; have := (v₂ 3).2
        rw [h0, h1, h2] at hm1
        omega
      funext i
      fin_cases i <;> dsimp
      · exact h0
      · exact h1
      · exact h2
      · exact Fin.ext h3v
    · rintro ⟨a, b, c⟩ _
      let d : Fin 3 := ⟨(1 + 9 - a.1 - b.1 - c.1) % 3, Nat.mod_lt _ (by omega)⟩
      refine ⟨vec4 a b c d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have ha := a.2; have hb := b.2; have hc := c.2
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
      dsimp [d]
      omega
  simpa using hbij

theorem rf23Set_card : rf23Set.card = 22 := by
  rw [rf23Set_def, Finset.card_sdiff_of_subset rf23Excluded_subset,
    fourCube_sum_mod3_one_card, rf23Excluded_card]

theorem rf23Coloring_image_card : (Finset.univ.image rf23Coloring).card = 23 := by
  have himg : Finset.univ.image rf23Coloring = insert none (rf23Set.image some) := by
    ext y
    cases y with
    | none =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        rf23Coloring_def, ite_eq_right_iff, Option.some_ne_none, imp_false]
      exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ ⟨vec4 0 0 0 0, by simp⟩⟩
    | some v =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        reduceCtorEq, false_or, rf23Coloring_def, Option.some.injEq]
      constructor
      · rintro ⟨w, hw⟩
        split_ifs at hw with hmem
        exact ⟨w, hmem, Option.some.inj hw⟩
      · rintro ⟨w, hmem, rfl⟩
        exact ⟨w, by simp [hmem]⟩
  have hnotMem : (none : Option (Fin 4 → Fin 3)) ∉ rf23Set.image some := by
    simp
  rw [himg, Finset.card_insert_of_notMem hnotMem,
    Finset.card_image_of_injective _ (Option.some_injective _), rf23Set_card]

theorem rf23Coloring_isRainbowFree : IsRainbowFree rf23Coloring := by
  have huniq : ∀ c : Option (Fin 4 → Fin 3), c ≠ none → ∀ v₁ v₂ : Fin 4 → Fin 3,
      rf23Coloring v₁ = c → rf23Coloring v₂ = c → v₁ = v₂ := by
    intro c hc v₁ v₂ h1 h2
    rw [rf23Coloring_def] at h1 h2
    split_ifs at h1 h2 with hm1 hm2
    · exact Option.some.inj (h1.trans h2.symm)
    · exact absurd h2.symm hc
    · exact absurd h1.symm hc
    · exact absurd h1.symm hc
  rw [isRainbowFree_iff_no_two_nonDom_on_line huniq]
  intro l x₁ x₂ hne hx₁
  by_contra hx₂
  have hm₁ : l x₁ ∈ rf23Set := by
    by_contra h
    exact hx₁ (by rw [rf23Coloring_def]; split_ifs; rfl)
  have hm₂ : l x₂ ∈ rf23Set := by
    by_contra h
    exact hx₂ (by rw [rf23Coloring_def]; split_ifs; rfl)
  obtain ⟨h1, h4, _⟩ := line_coord_sum_Fin3 l
  set W := Finset.univ.filter (fun i : Fin 4 ↦ l.idxFun i = none)
  by_cases hW3 : W.card = 3
  · have hcompl_card : (Finset.univ \ W).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin,
        hW3]
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hj_notW : j ∉ W := by
      have hj_in : j ∈ Finset.univ \ W := hj_eq ▸ Finset.mem_singleton_self j
      exact (Finset.mem_sdiff.mp hj_in).2
    have hi_inW : ∀ i : Fin 4, i ≠ j → i ∈ W := by
      intro i hij
      by_contra hnot
      have hi_in : i ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hj_eq, Finset.mem_singleton] at hi_in
      exact hij hi_in
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, l.idxFun j = some a := by
      cases h : l.idxFun j with
      | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hj_notW
      | some a => exact ⟨a, rfl⟩
    have hi_none : ∀ i : Fin 4, i ≠ j → l.idxFun i = none := fun i hij ↦
      (Finset.mem_filter.mp (hi_inW i hij)).2
    have hcoord : ∀ x : Fin 3, ∀ i : Fin 4, l x i = if i = j then a else x := by
      intro x i
      by_cases hij : i = j
      · subst hij; rw [l.apply_some ha]; simp
      · rw [l.apply_none x i (hi_none i hij)]; simp [hij]
    have ha1 : a = 1 := by
      have hs1 := (mem_rf23Set.mp hm₁).1
      rw [hcoord x₁ 0, hcoord x₁ 1, hcoord x₁ 2, hcoord x₁ 3] at hs1
      have ha_lt := a.2; have hx_lt := x₁.2
      fin_cases j <;> simp at hs1 <;> exact Fin.ext (by omega)
    subst ha1
    have hl0_excl : l 0 ∈ rf23Excluded := by
      have hvec : l 0 = vec4 (if (0 : Fin 4) = j then 1 else 0)
          (if (1 : Fin 4) = j then 1 else 0) (if (2 : Fin 4) = j then 1 else 0)
          (if (3 : Fin 4) = j then 1 else 0) := by
        funext i; rw [hcoord]; fin_cases i <;> simp
      rw [hvec, rf23Excluded_def]
      fin_cases j <;> simp
    have hl1_excl : l 1 ∈ rf23Excluded := by
      have hvec : l 1 = vec4 1 1 1 1 := by
        funext i; rw [hcoord]; fin_cases i <;> simp
      rw [hvec, rf23Excluded_def]
      simp
    have hx_eq2 : ∀ x : Fin 3, l x ∈ rf23Set → x = 2 := by
      intro x hx
      fin_cases x
      · exact absurd hl0_excl (mem_rf23Set.mp hx).2
      · exact absurd hl1_excl (mem_rf23Set.mp hx).2
      · rfl
    exact hne ((hx_eq2 x₁ hm₁).trans (hx_eq2 x₂ hm₂).symm)
  · have hndvd : W.card % 3 ≠ 0 := by omega
    have hs1 := (mem_rf23Set.mp hm₁).1
    have hs2 := (mem_rf23Set.mp hm₂).1
    have hsum1 : ∑ i : Fin 4, (l x₁ i).1 = (l x₁ 0).1 + (l x₁ 1).1 + (l x₁ 2).1 + (l x₁ 3).1 := by
      rw [Fin.sum_univ_four, add_assoc, add_assoc]
    have hsum2 : ∑ i : Fin 4, (l x₂ i).1 = (l x₂ 0).1 + (l x₂ 1).1 + (l x₂ 2).1 + (l x₂ 3).1 := by
      rw [Fin.sum_univ_four, add_assoc, add_assoc]
    exact hne (line_coord_sum_mod_three_inj l hndvd x₁ x₂ (by rw [hsum1, hsum2, hs1, hs2]))

theorem not_isAntiHalesJewett_three_four_twentyThree : ¬ IsAntiHalesJewett 3 4 23 := fun h ↦
  let ⟨l, hl⟩ := h.exists_isRainbow_of_range_card rf23Coloring_image_card
  rf23Coloring_isRainbowFree l hl

/-- Corollary 4.10: `24 ≤ ah(3, 4) ≤ 27`. -/
theorem corollary_4_10_four_cube_range :
    24 ≤ antiHalesJewett 3 4 ∧ antiHalesJewett 3 4 ≤ 27 := by
  have hgt : 23 < antiHalesJewett 3 4 :=
    (lt_antiHalesJewett_iff (by omega)).mpr not_isAntiHalesJewett_three_four_twentyThree
  exact ⟨by omega, theorem_4_9_bounds.1⟩

end Papers.arxiv_2410_12192
