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

public import Papers.arxiv_2410_12192.ThreeCubeLayers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Classification of Minimal 4-Colorings of `[3]^2` and 10-Colorings of `[3]^3`

This module formalizes Lemmas 4.3, 4.4, and 4.5 of Section 4 of Michael Zheng's preprint
*"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`), classifying all minimal
rainbow-free 4-colorings of `[3]^2` into `S_1 ∪ S_2`, proving every `[3]^2`-layer of a
rainbow-free 10-coloring of `[3]^3` belongs to `S_2`, and showing that every rainbow-free
10-coloring of `[3]^3` is supported on `rf10Pattern1Set` or `rf10Pattern2Set`.

## Main declarations

- `Papers.arxiv_2410_12192.twoCubeCycle1`, `Papers.arxiv_2410_12192.twoCubeCycle2`,
  `Papers.arxiv_2410_12192.twoCubeClassS1`, `Papers.arxiv_2410_12192.twoCubeSwap0`,
  `Papers.arxiv_2410_12192.twoCubeSwap1`, `Papers.arxiv_2410_12192.twoCubeSwap2`,
  `Papers.arxiv_2410_12192.twoCubeClassS2`: the 2 patterns in `S_1` and 3 patterns in `S_2`.
- `Papers.arxiv_2410_12192.lemma_4_3_two_cube_classification_mp`,
  `Papers.arxiv_2410_12192.lemma_4_3_two_cube_classification_mpr`, and
  `Papers.arxiv_2410_12192.lemma_4_3_two_cube_classification`: Lemma 4.3.
- `Papers.arxiv_2410_12192.lemma_4_4_three_cube_layers_in_S2`: Lemma 4.4.
- `Papers.arxiv_2410_12192.lemma_4_5_three_cube_classification`: Lemma 4.5.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Lemma 4.3 (`Anti_Hales_Jewett_Hypercubes.tex:164-195`, Figures 3--6):
  `lemma_4_3_two_cube_classification`.
- Lemma 4.4 (`Anti_Hales_Jewett_Hypercubes.tex:196-201`): `lemma_4_4_three_cube_layers_in_S2`.
- Lemma 4.5 (`Anti_Hales_Jewett_Hypercubes.tex:202-218`, Figures 7--8):
  `lemma_4_5_three_cube_classification`.

## Formalization Notes

None in the theorem statements (`Anti_Hales_Jewett_Hypercubes.tex:164-218`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-! ### 1. Lemma 4.3: Patterns `S_1` and `S_2` in `[3]^2` -/

/-- First 3-cycle pattern in `S_1`: `{(0,1), (1,2), (2,0)}`. -/
def twoCubeCycle1 : Finset (Fin 2 → Fin 3) := {vec2 0 1, vec2 1 2, vec2 2 0}

/-- Second 3-cycle pattern in `S_1`: `{(0,2), (1,0), (2,1)}`. -/
def twoCubeCycle2 : Finset (Fin 2 → Fin 3) := {vec2 0 2, vec2 1 0, vec2 2 1}

/-- Class `S_1` of minimal rainbow-free 4-colorings of `[3]^2`. -/
def twoCubeClassS1 : Finset (Finset (Fin 2 → Fin 3)) := {twoCubeCycle1, twoCubeCycle2}

/-- First transposition pattern in `S_2` (`s_1`): `{(0,0), (1,2), (2,1)}`. -/
def twoCubeSwap0 : Finset (Fin 2 → Fin 3) := {vec2 0 0, vec2 1 2, vec2 2 1}

/-- Second transposition pattern in `S_2` (`s_2`): `{(0,2), (1,1), (2,0)}`. -/
def twoCubeSwap1 : Finset (Fin 2 → Fin 3) := {vec2 0 2, vec2 1 1, vec2 2 0}

/-- Third transposition pattern in `S_2` (`s_3`): `{(0,1), (1,0), (2,2)}`. -/
def twoCubeSwap2 : Finset (Fin 2 → Fin 3) := {vec2 0 1, vec2 1 0, vec2 2 2}

/-- Class `S_2` of minimal rainbow-free 4-colorings of `[3]^2`. -/
def twoCubeClassS2 : Finset (Finset (Fin 2 → Fin 3)) :=
  {twoCubeSwap0, twoCubeSwap1, twoCubeSwap2}

theorem twoCubeClassS1_def : twoCubeClassS1 = {twoCubeCycle1, twoCubeCycle2} := by
  unfold twoCubeClassS1; rfl

theorem twoCubeClassS2_def :
    twoCubeClassS2 = {twoCubeSwap0, twoCubeSwap1, twoCubeSwap2} := by
  unfold twoCubeClassS2; rfl

theorem twoCubeCycle1_def : twoCubeCycle1 = {vec2 0 1, vec2 1 2, vec2 2 0} := by
  unfold twoCubeCycle1; rfl

theorem twoCubeCycle2_def : twoCubeCycle2 = {vec2 0 2, vec2 1 0, vec2 2 1} := by
  unfold twoCubeCycle2; rfl

theorem twoCubeSwap0_def : twoCubeSwap0 = {vec2 0 0, vec2 1 2, vec2 2 1} := by
  unfold twoCubeSwap0; rfl

theorem twoCubeSwap1_def : twoCubeSwap1 = {vec2 0 2, vec2 1 1, vec2 2 0} := by
  unfold twoCubeSwap1; rfl

theorem twoCubeSwap2_def : twoCubeSwap2 = {vec2 0 1, vec2 1 0, vec2 2 2} := by
  unfold twoCubeSwap2; rfl

private lemma twoCube_pattern_line_indep (P : Finset (Fin 2 → Fin 3))
    (hP : P ∈ twoCubeClassS1 ∪ twoCubeClassS2) :
    ∀ l : Line (Fin 3) (Fin 2), ∀ x₁ x₂ : Fin 3, x₁ ≠ x₂ → l x₁ ∈ P → l x₂ ∉ P := by
  intro l x₁ x₂ hne hx₁ hx₂
  have hl0 : l.idxFun 0 = none ∨ ∃ a : Fin 3, l.idxFun 0 = some a := by
    cases h : l.idxFun 0 with | none => exact Or.inl rfl | some a => exact Or.inr ⟨a, rfl⟩
  have hl1 : l.idxFun 1 = none ∨ ∃ b : Fin 3, l.idxFun 1 = some b := by
    cases h : l.idxFun 1 with | none => exact Or.inl rfl | some b => exact Or.inr ⟨b, rfl⟩
  have hvec : ∀ x : Fin 3, l x = vec2 (l x 0) (l x 1) := fun x ↦ (vec2_eta (l x)).symm
  simp only [Finset.mem_union, twoCubeClassS1_def, twoCubeClassS2_def, Finset.mem_insert,
    Finset.mem_singleton, twoCubeCycle1_def, twoCubeCycle2_def, twoCubeSwap0_def,
    twoCubeSwap1_def, twoCubeSwap2_def] at hP hx₁ hx₂
  rw [hvec x₁] at hx₁; rw [hvec x₂] at hx₂
  rcases hl0 with h0 | ⟨a, h0⟩ <;> rcases hl1 with h1 | ⟨b, h1⟩
  · rw [l.apply_none x₁ 0 h0, l.apply_none x₁ 1 h1] at hx₁
    rw [l.apply_none x₂ 0 h0, l.apply_none x₂ 1 h1] at hx₂
    rcases hP with (rfl | rfl) | (rfl | rfl | rfl) <;>
      · fin_cases x₁ <;> fin_cases x₂ <;> simp at hne hx₁ hx₂ ⊢
  · rw [l.apply_none x₁ 0 h0, l.apply_some h1] at hx₁
    rw [l.apply_none x₂ 0 h0, l.apply_some h1] at hx₂
    rcases hP with (rfl | rfl) | (rfl | rfl | rfl) <;>
      · fin_cases b <;> fin_cases x₁ <;> fin_cases x₂ <;> simp at hne hx₁ hx₂ ⊢
  · rw [l.apply_some h0, l.apply_none x₁ 1 h1] at hx₁
    rw [l.apply_some h0, l.apply_none x₂ 1 h1] at hx₂
    rcases hP with (rfl | rfl) | (rfl | rfl | rfl) <;>
      · fin_cases a <;> fin_cases x₁ <;> fin_cases x₂ <;> simp at hne hx₁ hx₂ ⊢
  · obtain ⟨j, hj⟩ := l.proper
    rcases j with ⟨_ | _ | _, _⟩
    · exact absurd (h0.symm.trans hj) (by simp)
    · exact absurd (h1.symm.trans hj) (by simp)
    · omega

/-- Forward direction of Lemma 4.3: every minimal rainbow-free 4-coloring of `[3]^2` has
non-dominant singleton support in `S_1 ∪ S_2`. -/
theorem lemma_4_3_two_cube_classification_mp {κ : Type*} [DecidableEq κ] {C : (Fin 2 → Fin 3) → κ}
    (himg : (Finset.univ.image C).card = 4) (hmin : IsMinimalColoring C)
    (hCrf : IsRainbowFree C) :
    ∃ dom : κ, (∀ c : κ, c ≠ dom → ∀ v₁ v₂, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
      Finset.univ.filter (fun v ↦ C v ≠ dom) ∈ twoCubeClassS1 ∪ twoCubeClassS2 := by
  obtain ⟨dom, huniq, u₁, u₂, _, hu₁, _⟩ := hmin
  let S : Finset (Fin 2 → Fin 3) := Finset.univ.filter (fun v ↦ C v ≠ dom)
  have hdom_mem : dom ∈ Finset.univ.image C := Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, hu₁⟩
  have hS_inj : Set.InjOn C S := fun v₁ hv₁ v₂ hv₂ heq ↦
    huniq (C v₁) (Finset.mem_filter.mp hv₁).2 v₁ v₂ rfl heq.symm
  have hS_img : S.image C = (Finset.univ.image C).erase dom := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v, rfl⟩
    · rintro ⟨hc, v, rfl⟩; exact ⟨v, hc, rfl⟩
  have hS_card : S.card = 3 := by
    have h := (Finset.card_image_iff.mpr hS_inj).symm
    rw [hS_img, Finset.card_erase_of_mem hdom_mem, himg] at h
    exact h
  have hnoTwo := (isRainbowFree_iff_no_two_nonDom_on_line huniq).mp hCrf
  have hrow_le : ∀ x : Fin 3, (Finset.univ.filter (fun y : Fin 3 ↦ vec2 x y ∈ S)).card ≤ 1 := by
    intro x
    by_contra hgt
    obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter (fun y : Fin 3 ↦ vec2 x y ∈ S)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy₁ hy₂
    let l : Line (Fin 3) (Fin 2) := ⟨fun i ↦ if i = 0 then some x else none, ⟨1, rfl⟩⟩
    have hl1 : l y₁ = vec2 x y₁ := by ext i; fin_cases i <;> simp [l]
    have hl2 : l y₂ = vec2 x y₂ := by ext i; fin_cases i <;> simp [l]
    exact hy₂ (hl2 ▸ hnoTwo l y₁ y₂ hyne (hl1 ▸ hy₁))
  have hrow_sum : ∑ x : Fin 3, (Finset.univ.filter (fun y : Fin 3 ↦ vec2 x y ∈ S)).card = 3 := by
    have hf := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 2 → Fin 3 ↦ v 0)
      (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hS_card] at hf
    conv_rhs => rw [hf]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.card_bij (fun y _ ↦ vec2 x y) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, vec2_zero x y⟩
    · intro a _ b _ h; simpa using congrFun h 1
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨v 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← hv.2, vec2_eta]; exact hv.1
      · rw [← hv.2, vec2_eta]
  have hrow_eq : ∀ x : Fin 3, (Finset.univ.filter (fun y : Fin 3 ↦ vec2 x y ∈ S)).card = 1 := by
    have h0 := hrow_le 0; have h1 := hrow_le 1; have h2 := hrow_le 2
    have hsum : (Finset.univ.filter (fun y : Fin 3 ↦ vec2 0 y ∈ S)).card +
        (Finset.univ.filter (fun y : Fin 3 ↦ vec2 1 y ∈ S)).card +
        (Finset.univ.filter (fun y : Fin 3 ↦ vec2 2 y ∈ S)).card = 3 := by
      rw [Fin.sum_univ_three] at hrow_sum
      exact hrow_sum
    have e0 : (Finset.univ.filter (fun y : Fin 3 ↦ vec2 0 y ∈ S)).card = 1 := by omega
    have e1 : (Finset.univ.filter (fun y : Fin 3 ↦ vec2 1 y ∈ S)).card = 1 := by omega
    have e2 : (Finset.univ.filter (fun y : Fin 3 ↦ vec2 2 y ∈ S)).card = 1 := by omega
    intro x
    rcases x with ⟨_ | _ | _ | _, _⟩
    · exact e0
    · exact e1
    · exact e2
    · omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp (hrow_eq 0)
  obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.mp (hrow_eq 1)
  obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.mp (hrow_eq 2)
  have hm0 : vec2 0 y₀ ∈ S :=
    (Finset.mem_filter.mp (show y₀ ∈ Finset.univ.filter (fun y : Fin 3 ↦ vec2 0 y ∈ S) from
      by rw [hy₀]; exact Finset.mem_singleton_self y₀)).2
  have hm1 : vec2 1 y₁ ∈ S :=
    (Finset.mem_filter.mp (show y₁ ∈ Finset.univ.filter (fun y : Fin 3 ↦ vec2 1 y ∈ S) from
      by rw [hy₁]; exact Finset.mem_singleton_self y₁)).2
  have hm2 : vec2 2 y₂ ∈ S :=
    (Finset.mem_filter.mp (show y₂ ∈ Finset.univ.filter (fun y : Fin 3 ↦ vec2 2 y ∈ S) from
      by rw [hy₂]; exact Finset.mem_singleton_self y₂)).2
  have hrow_uniq : ∀ (x y₀' : Fin 3),
      Finset.univ.filter (fun y : Fin 3 ↦ vec2 x y ∈ S) = {y₀'} →
      ∀ y : Fin 3, vec2 x y ∈ S → y = y₀' := fun x y₀' heq y hy ↦
    Finset.mem_singleton.mp (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hS_set : S = {vec2 0 y₀, vec2 1 y₁, vec2 2 y₂} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      have hv' : vec2 (v 0) (v 1) ∈ S := by simpa using hv
      have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
      rcases hv0 with h0 | h0 | h0
      · rw [h0] at hv'; exact Or.inl (by rw [← vec2_eta v, h0, hrow_uniq 0 y₀ hy₀ _ hv'])
      · rw [h0] at hv'; exact Or.inr (Or.inl (by rw [← vec2_eta v, h0, hrow_uniq 1 y₁ hy₁ _ hv']))
      · rw [h0] at hv'; exact Or.inr (Or.inr (by rw [← vec2_eta v, h0, hrow_uniq 2 y₂ hy₂ _ hv']))
    · rintro (rfl | rfl | rfl) <;> assumption
  have hcol : ∀ (a b c : Fin 3), a ≠ b → vec2 a c ∈ S → vec2 b c ∈ S → False := by
    intro a b c hab ha hb
    let l : Line (Fin 3) (Fin 2) := ⟨fun i ↦ if i = 0 then none else some c, ⟨0, rfl⟩⟩
    have hla : l a = vec2 a c := by ext i; fin_cases i <;> simp [l]
    have hlb : l b = vec2 b c := by ext i; fin_cases i <;> simp [l]
    exact (Finset.mem_filter.mp hb).2 (hlb ▸ hnoTwo l a b hab (hla ▸ (Finset.mem_filter.mp ha).2))
  have h01 : y₀ ≠ y₁ := fun h ↦ hcol 0 1 y₀ (by decide) hm0 (h ▸ hm1)
  have h02 : y₀ ≠ y₂ := fun h ↦ hcol 0 2 y₀ (by decide) hm0 (h ▸ hm2)
  have h12 : y₁ ≠ y₂ := fun h ↦ hcol 1 2 y₁ (by decide) hm1 (h ▸ hm2)
  have hdiag : ∀ a b : Fin 3, a ≠ b → vec2 a a ∈ S → vec2 b b ∈ S → False := by
    intro a b hab ha hb
    let l : Line (Fin 3) (Fin 2) := Line.diagonal (Fin 3) (Fin 2)
    have hla : l a = vec2 a a := by ext i; fin_cases i <;> simp [l, Line.diagonal]
    have hlb : l b = vec2 b b := by ext i; fin_cases i <;> simp [l, Line.diagonal]
    exact (Finset.mem_filter.mp hb).2 (hlb ▸ hnoTwo l a b hab (hla ▸ (Finset.mem_filter.mp ha).2))
  refine ⟨dom, huniq, ?_⟩
  change S ∈ twoCubeClassS1 ∪ twoCubeClassS2
  rw [hS_set]
  simp only [Finset.mem_union, twoCubeClassS1_def, twoCubeClassS2_def, Finset.mem_insert,
    Finset.mem_singleton, twoCubeCycle1_def, twoCubeCycle2_def, twoCubeSwap0_def,
    twoCubeSwap1_def, twoCubeSwap2_def]
  fin_cases y₀ <;> fin_cases y₁ <;> fin_cases y₂
  all_goals
    first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 |
      exact absurd (hdiag 0 1 (by decide) hm0 hm1) id | simp

/-- Converse direction of Lemma 4.3: every pattern in `S_1 ∪ S_2` yields a minimal rainbow-free
4-coloring of `[3]^2`. -/
theorem lemma_4_3_two_cube_classification_mpr {P : Finset (Fin 2 → Fin 3)}
    (hP : P ∈ twoCubeClassS1 ∪ twoCubeClassS2) {κ : Type*} [DecidableEq κ]
    {C : (Fin 2 → Fin 3) → κ} {dom : κ}
    (hsupp : ∀ v, C v ≠ dom ↔ v ∈ P) (hP_inj : ∀ v₁ ∈ P, ∀ v₂ ∈ P, C v₁ = C v₂ → v₁ = v₂) :
    (Finset.univ.image C).card = 4 ∧ IsMinimalColoring C ∧ IsRainbowFree C := by
  have hP_card : P.card = 3 := by
    simp only [Finset.mem_union, twoCubeClassS1_def, twoCubeClassS2_def, Finset.mem_insert,
      Finset.mem_singleton, twoCubeCycle1_def, twoCubeCycle2_def, twoCubeSwap0_def,
      twoCubeSwap1_def, twoCubeSwap2_def] at hP
    rcases hP with (rfl | rfl) | (rfl | rfl | rfl) <;>
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have huniq : ∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 2 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂ := by
    intro c hc v₁ v₂ hv₁ hv₂
    exact hP_inj v₁ ((hsupp v₁).mp (hv₁ ▸ hc)) v₂ ((hsupp v₂).mp (hv₂ ▸ hc)) (hv₁.trans hv₂.symm)
  have hCrf : IsRainbowFree C := by
    rw [isRainbowFree_iff_no_two_nonDom_on_line huniq]
    intro l x₁ x₂ hne hx₁
    by_contra hx₂
    exact twoCube_pattern_line_indep P hP l x₁ x₂ hne ((hsupp _).mp hx₁) ((hsupp _).mp hx₂)
  have hdom_card : (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C v = dom)).card = 6 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 2 → Fin 3))) (p := fun v ↦ C v = dom)
    have hPeq : Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ ¬ C v = dom) = P := by
      ext v; simp [hsupp v]
    have huniv9 : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by simp
    rw [hPeq, hP_card] at hpart; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C v = dom)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
  have himg_card : (Finset.univ.image C).card = 4 := by
    have hdom_in : dom ∈ Finset.univ.image C := Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, hu₁⟩
    have herase : (Finset.univ.image C).erase dom = P.image C := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc, v, rfl⟩; exact ⟨v, (hsupp v).mp hc, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨(hsupp v).mpr hv, v, rfl⟩
    have hPimg_card : (P.image C).card = 3 := by
      rw [Finset.card_image_iff.mpr fun a ha b hb hab ↦ hP_inj a ha b hb hab, hP_card]
    have hc := Finset.card_erase_add_one hdom_in
    rw [herase, hPimg_card] at hc; omega
  exact ⟨himg_card, ⟨dom, huniq, u₁, u₂, hune, hu₁, hu₂⟩, hCrf⟩

/-- Lemma 4.3: Complete classification of minimal rainbow-free 4-colorings of `[3]^2` into
`S_1 ∪ S_2`. -/
theorem lemma_4_3_two_cube_classification :
    (∀ {κ : Type*} [DecidableEq κ] {C : (Fin 2 → Fin 3) → κ},
      (Finset.univ.image C).card = 4 → IsMinimalColoring C → IsRainbowFree C →
      ∃ dom : κ, (∀ c : κ, c ≠ dom → ∀ v₁ v₂, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
        Finset.univ.filter (fun v ↦ C v ≠ dom) ∈ twoCubeClassS1 ∪ twoCubeClassS2) ∧
    (∀ P ∈ twoCubeClassS1 ∪ twoCubeClassS2, ∀ {κ : Type*} [DecidableEq κ] {C : (Fin 2 → Fin 3) → κ}
      {dom : κ}, (∀ v, C v ≠ dom ↔ v ∈ P) →
      (∀ v₁ ∈ P, ∀ v₂ ∈ P, C v₁ = C v₂ → v₁ = v₂) →
      (Finset.univ.image C).card = 4 ∧ IsMinimalColoring C ∧ IsRainbowFree C) :=
  ⟨fun himg hmin hCrf ↦ lemma_4_3_two_cube_classification_mp himg hmin hCrf,
    fun _ hP _ _ _ _ hsupp hP_inj ↦ lemma_4_3_two_cube_classification_mpr hP hsupp hP_inj⟩

/-! ### 2. Lemmas 4.4 and 4.5: Unique Classification of `[3]^3` 10-Colorings -/

private lemma twoCubeClassS1_inter_nonempty {P Q : Finset (Fin 2 → Fin 3)}
    (hP : P ∈ twoCubeClassS1) (hQ : Q ∈ twoCubeClassS2) : (P ∩ Q).Nonempty := by
  simp only [twoCubeClassS1_def, twoCubeClassS2_def, Finset.mem_insert, Finset.mem_singleton,
    twoCubeCycle1_def, twoCubeCycle2_def, twoCubeSwap0_def, twoCubeSwap1_def,
    twoCubeSwap2_def] at hP hQ
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl | rfl
  · exact ⟨vec2 1 2, by simp⟩
  · exact ⟨vec2 2 0, by simp⟩
  · exact ⟨vec2 0 1, by simp⟩
  · exact ⟨vec2 2 1, by simp⟩
  · exact ⟨vec2 0 2, by simp⟩
  · exact ⟨vec2 1 0, by simp⟩

/-- Lemma 4.4: For any rainbow-free 10-coloring of `[3]^3` and any coordinate partition `t`,
each layer slice has non-dominant singleton set belonging to `S_2`. -/
theorem lemma_4_4_three_cube_layers_in_S2 {κ : Type*} [DecidableEq κ] {C : (Fin 3 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 10) (hCrf : IsRainbowFree C) :
    ∃ dom : κ,
      (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
      ∀ t i : Fin 3,
        Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t i v) ≠ dom) ∈
          twoCubeClassS2 := by
  obtain ⟨_, dom, huniq, _, _, hlayers⟩ := lemma_4_2_minimal_coloring hCimg hCrf
  refine ⟨dom, huniq, fun t i ↦ ?_⟩
  let S : Fin 3 → Finset (Fin 2 → Fin 3) :=
    fun j ↦ Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth t j v) ≠ dom)
  obtain ⟨_, hCardt, _, _, _, _⟩ := lemma_4_1_layer_structure hCimg hCrf t
  have hS_in : ∀ j : Fin 3, S j ∈ twoCubeClassS1 ∪ twoCubeClassS2 := by
    intro j
    have ⟨_, hminj, hSj_card, _⟩ := hlayers t j
    have himgj : (Finset.univ.image (layerSlice C t j)).card = 4 := by
      rw [← layerColors_def]; exact hCardt j
    obtain ⟨domj, huniqj, hmemj⟩ := lemma_4_3_two_cube_classification_mp himgj hminj
      (isRainbowFree_layerSlice hCrf t j)
    have hj_dom : ∃ v₁ v₂ : Fin 2 → Fin 3, v₁ ≠ v₂ ∧
        layerSlice C t j v₁ = dom ∧ layerSlice C t j v₂ = dom := by
      have hdom_card :
          (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ layerSlice C t j v = dom)).card = 6 := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 2 → Fin 3))) (p := fun v ↦ layerSlice C t j v = dom)
        have hSj : (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ ¬ layerSlice C t j v = dom)).card =
            3 := by simpa [layerSlice_apply] using hSj_card
        have huniv9 : (Finset.univ : Finset (Fin 2 → Fin 3)).card = 9 := by simp
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ layerSlice C t j v = dom)).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact ⟨u₁, u₂, hune, hu₁, hu₂⟩
    have hdom_eq : domj = dom := IsMinimalColoring.dominant_unique huniqj hj_dom
    rw [hdom_eq] at hmemj
    simpa [S, layerSlice_apply] using hmemj
  have hS_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) :=
    fun j₁ j₂ hne ↦ (hlayers t j₁).2.2.2 j₂ hne.symm
  by_contra hnot
  have hSi_S1 : S i ∈ twoCubeClassS1 := (Finset.mem_union.mp (hS_in i)).resolve_right hnot
  have hother_S1 : ∀ j : Fin 3, j ≠ i → S j ∈ twoCubeClassS1 := by
    intro j hj
    rcases Finset.mem_union.mp (hS_in j) with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨v, hv⟩ := twoCubeClassS1_inter_nonempty hSi_S1 h2
      rw [Finset.mem_inter] at hv
      exact (Finset.disjoint_left.mp (hS_disj i j hj.symm)) hv.1 hv.2
  have hS1_mem : ∀ j : Fin 3, S j ∈ twoCubeClassS1 := fun j ↦
    if hj : j = i then hj ▸ hSi_S1 else hother_S1 j hj
  have h0 := hS1_mem 0; have h1 := hS1_mem 1; have h2 := hS1_mem 2
  rw [twoCubeClassS1_def, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  have hS1_nonempty : ∀ P ∈ twoCubeClassS1, (P : Finset (Fin 2 → Fin 3)).Nonempty := by
    intro P hP
    rw [twoCubeClassS1_def, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp [twoCubeCycle1_def, twoCubeCycle2_def]
  have hne : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → S j₁ ≠ S j₂ := by
    intro j₁ j₂ hij h
    have hdis := hS_disj j₁ j₂ hij
    rw [h] at hdis
    obtain ⟨v, hv⟩ := hS1_nonempty (S j₂) (hS1_mem j₂)
    exact (Finset.disjoint_left.mp hdis) hv hv
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne 0 1 (by decide) (h0.trans h1.symm)
  · exact hne 0 1 (by decide) (h0.trans h1.symm)
  · exact hne 0 2 (by decide) (h0.trans h2.symm)
  · exact hne 1 2 (by decide) (h1.trans h2.symm)
  · exact hne 1 2 (by decide) (h1.trans h2.symm)
  · exact hne 0 2 (by decide) (h0.trans h2.symm)
  · exact hne 0 1 (by decide) (h0.trans h1.symm)
  · exact hne 0 1 (by decide) (h0.trans h1.symm)

private lemma twoCubeSwap_ne_disjoint (P Q : Finset (Fin 2 → Fin 3))
    (hP : P ∈ twoCubeClassS2) (hdisj : Disjoint P Q) : P ≠ Q := by
  rintro rfl
  have hpos : 0 < P.card := by
    rw [twoCubeClassS2_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact Finset.card_pos.mpr ⟨vec2 0 0, by simp [twoCubeSwap0_def]⟩
    · exact Finset.card_pos.mpr ⟨vec2 0 2, by simp [twoCubeSwap1_def]⟩
    · exact Finset.card_pos.mpr ⟨vec2 0 1, by simp [twoCubeSwap2_def]⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact (Finset.disjoint_left.mp hdisj) hv hv

private lemma vec3_mem_rf10_pattern1_iff {S : Fin 3 → Finset (Fin 2 → Fin 3)}
    (hS0 : S 0 = twoCubeSwap1) (hS1 : S 1 = twoCubeSwap2) (hS2 : S 2 = twoCubeSwap0)
    (w : Fin 3 → Fin 3) :
    Fin.removeNth 0 w ∈ S (w 0) ↔ w ∈ rf10Pattern1Set := by
  have hrem : Fin.removeNth 0 w = vec2 (w 1) (w 2) := by
    ext i; fin_cases i <;> simp [Fin.removeNth]
  rw [hrem, mem_rf10Pattern1Set]
  have hw0 : w 0 = 0 ∨ w 0 = 1 ∨ w 0 = 2 := by omega
  have hw1 : w 1 = 0 ∨ w 1 = 1 ∨ w 1 = 2 := by omega
  have hw2 : w 2 = 0 ∨ w 2 = 1 ∨ w 2 = 2 := by omega
  rcases hw0 with h0 | h0 | h0
  · rw [h0, hS0, twoCubeSwap1_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]
  · rw [h0, hS1, twoCubeSwap2_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]
  · rw [h0, hS2, twoCubeSwap0_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]

private lemma vec3_mem_rf10_pattern2_iff {S : Fin 3 → Finset (Fin 2 → Fin 3)}
    (hS0 : S 0 = twoCubeSwap2) (hS1 : S 1 = twoCubeSwap0) (hS2 : S 2 = twoCubeSwap1)
    (w : Fin 3 → Fin 3) :
    Fin.removeNth 0 w ∈ S (w 0) ↔ w ∈ rf10Pattern2Set := by
  have hrem : Fin.removeNth 0 w = vec2 (w 1) (w 2) := by
    ext i; fin_cases i <;> simp [Fin.removeNth]
  rw [hrem, mem_rf10Pattern2Set]
  have hw0 : w 0 = 0 ∨ w 0 = 1 ∨ w 0 = 2 := by omega
  have hw1 : w 1 = 0 ∨ w 1 = 1 ∨ w 1 = 2 := by omega
  have hw2 : w 2 = 0 ∨ w 2 = 1 ∨ w 2 = 2 := by omega
  rcases hw0 with h0 | h0 | h0
  · rw [h0, hS0, twoCubeSwap2_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]
  · rw [h0, hS1, twoCubeSwap0_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]
  · rw [h0, hS2, twoCubeSwap1_def]
    rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2 <;> simp [h1, h2]

/-- Lemma 4.5: Every rainbow-free 10-coloring `C` of `[3]^3` has non-dominant singleton set equal
to either `rf10Pattern1Set` (`x₀ + x₁ + x₂ ≡ 2 [MOD 3]`) or `rf10Pattern2Set`
(`x₀ + x₁ + x₂ ≡ 1 [MOD 3]`). -/
theorem lemma_4_5_three_cube_classification {κ : Type*} [DecidableEq κ] {C : (Fin 3 → Fin 3) → κ}
    (hCimg : (Finset.univ.image C).card = 10) (hCrf : IsRainbowFree C) :
    ∃ dom : κ,
      (∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂) ∧
      (Finset.univ.filter (fun w ↦ C w ≠ dom) = rf10Pattern1Set ∨
        Finset.univ.filter (fun w ↦ C w ≠ dom) = rf10Pattern2Set) := by
  obtain ⟨_, dom, huniq, hdom18, _, hlayers⟩ := lemma_4_2_minimal_coloring hCimg hCrf
  obtain ⟨dom', huniq', hS2⟩ := lemma_4_4_three_cube_layers_in_S2 hCimg hCrf
  have hdom_eq : dom' = dom := by
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega :
      1 < (Finset.univ.filter (fun w ↦ C w = dom)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact IsMinimalColoring.dominant_unique huniq' ⟨w₁, w₂, hwne, hw₁, hw₂⟩
  rw [hdom_eq] at hS2
  let S : Fin 3 → Finset (Fin 2 → Fin 3) :=
    fun i ↦ Finset.univ.filter (fun v : Fin 2 → Fin 3 ↦ C (Fin.insertNth 0 i v) ≠ dom)
  have hS_in : ∀ i : Fin 3, S i ∈ twoCubeClassS2 := fun i ↦ hS2 0 i
  have hne01 : S 0 ≠ S 1 := twoCubeSwap_ne_disjoint (S 0) (S 1) (hS_in 0)
    ((hlayers 0 0).2.2.2 1 (by decide))
  have hne02 : S 0 ≠ S 2 := twoCubeSwap_ne_disjoint (S 0) (S 2) (hS_in 0)
    ((hlayers 0 0).2.2.2 2 (by decide))
  have hne12 : S 1 ≠ S 2 := twoCubeSwap_ne_disjoint (S 1) (S 2) (hS_in 1)
    ((hlayers 0 1).2.2.2 2 (by decide))
  have hnoTwo := (isRainbowFree_iff_no_two_nonDom_on_line huniq).mp hCrf
  have hmemS : ∀ i a b : Fin 3, vec2 a b ∈ S i → C (vec3 i a b) ≠ dom := by
    intro i a b hmem
    have hmem' : C (Fin.insertNth 0 i (vec2 a b)) ≠ dom := (Finset.mem_filter.mp hmem).2
    rwa [insertNth_zero_vec2] at hmem'
  have h0 : S 0 = twoCubeSwap0 ∨ S 0 = twoCubeSwap1 ∨ S 0 = twoCubeSwap2 := by
    simpa [twoCubeClassS2_def] using hS_in 0
  have h1 : S 1 = twoCubeSwap0 ∨ S 1 = twoCubeSwap1 ∨ S 1 = twoCubeSwap2 := by
    simpa [twoCubeClassS2_def] using hS_in 1
  have h2 : S 2 = twoCubeSwap0 ∨ S 2 = twoCubeSwap1 ∨ S 2 = twoCubeSwap2 := by
    simpa [twoCubeClassS2_def] using hS_in 2
  have hglobal1 : (∀ w : Fin 3 → Fin 3, Fin.removeNth 0 w ∈ S (w 0) ↔ w ∈ rf10Pattern1Set) →
      Finset.univ.filter (fun w ↦ C w ≠ dom) = rf10Pattern1Set := by
    intro hchk
    ext w
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ w), ← hchk w]
    simp [S]
  have hglobal2 : (∀ w : Fin 3 → Fin 3, Fin.removeNth 0 w ∈ S (w 0) ↔ w ∈ rf10Pattern2Set) →
      Finset.univ.filter (fun w ↦ C w ≠ dom) = rf10Pattern2Set := by
    intro hchk
    ext w
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ w), ← hchk w]
    simp [S]
  refine ⟨dom, huniq, ?_⟩
  rcases h0 with h0 | h0 | h0
  · rcases h1 with h1 | h1 | h1
    · exact absurd (h0.trans h1.symm) hne01
    · exfalso
      let l : Line (Fin 3) (Fin 3) := Line.diagonal (Fin 3) (Fin 3)
      have hl0 : l 0 = vec3 0 0 0 := by ext j; fin_cases j <;> simp [l, Line.diagonal]
      have hl1 : l 1 = vec3 1 1 1 := by ext j; fin_cases j <;> simp [l, Line.diagonal]
      have hc0 : C (l 0) ≠ dom := hl0 ▸ hmemS 0 0 0 (by rw [h0, twoCubeSwap0_def]; simp)
      have hc1 : C (l 1) ≠ dom := hl1 ▸ hmemS 1 1 1 (by rw [h1, twoCubeSwap1_def]; simp)
      exact hc1 (hnoTwo l 0 1 (by decide) hc0)
    · exfalso
      let l : Line (Fin 3) (Fin 3) :=
        ⟨fun j ↦ if j = 2 then some 0 else none, ⟨0, rfl⟩⟩
      have hl0 : l 0 = vec3 0 0 0 := by ext j; fin_cases j <;> simp [l]
      have hl1 : l 1 = vec3 1 1 0 := by ext j; fin_cases j <;> simp [l]
      have hc0 : C (l 0) ≠ dom := hl0 ▸ hmemS 0 0 0 (by rw [h0, twoCubeSwap0_def]; simp)
      have hc1 : C (l 1) ≠ dom := hl1 ▸ hmemS 1 1 0 (by rw [h1, twoCubeSwap2_def]; simp)
      exact hc1 (hnoTwo l 0 1 (by decide) hc0)
  · rcases h1 with h1 | h1 | h1
    · exfalso
      let l : Line (Fin 3) (Fin 3) :=
        ⟨fun j ↦ if j = 1 then some 2 else none, ⟨0, rfl⟩⟩
      have hl0 : l 0 = vec3 0 2 0 := by ext j; fin_cases j <;> simp [l]
      have hl1 : l 1 = vec3 1 2 1 := by ext j; fin_cases j <;> simp [l]
      have hc0 : C (l 0) ≠ dom := hl0 ▸ hmemS 0 2 0 (by rw [h0, twoCubeSwap1_def]; simp)
      have hc1 : C (l 1) ≠ dom := hl1 ▸ hmemS 1 2 1 (by rw [h1, twoCubeSwap0_def]; simp)
      exact hc1 (hnoTwo l 0 1 (by decide) hc0)
    · exact absurd (h0.trans h1.symm) hne01
    · rcases h2 with h2 | h2 | h2
      · exact Or.inl (hglobal1 (vec3_mem_rf10_pattern1_iff h0 h1 h2))
      · exact absurd (h0.trans h2.symm) hne02
      · exact absurd (h1.trans h2.symm) hne12
  · rcases h1 with h1 | h1 | h1
    · rcases h2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne12
      · exact Or.inr (hglobal2 (vec3_mem_rf10_pattern2_iff h0 h1 h2))
      · exact absurd (h0.trans h2.symm) hne02
    · exfalso
      let l : Line (Fin 3) (Fin 3) :=
        ⟨fun j ↦ if j = 1 then some 1 else none, ⟨0, rfl⟩⟩
      have hl0 : l 0 = vec3 0 1 0 := by ext j; fin_cases j <;> simp [l]
      have hl1 : l 1 = vec3 1 1 1 := by ext j; fin_cases j <;> simp [l]
      have hc0 : C (l 0) ≠ dom := hl0 ▸ hmemS 0 1 0 (by rw [h0, twoCubeSwap2_def]; simp)
      have hc1 : C (l 1) ≠ dom := hl1 ▸ hmemS 1 1 1 (by rw [h1, twoCubeSwap1_def]; simp)
      exact hc1 (hnoTwo l 0 1 (by decide) hc0)
    · exact absurd (h0.trans h1.symm) hne01

end Papers.arxiv_2410_12192
