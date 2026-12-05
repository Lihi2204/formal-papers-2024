module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.CycleColoringsBasic

import Mathlib.Data.Fin.VecNotation

/-!
# Cycle Colorings: Figures 4–5 and Cases 2–5 (`n ∈ {8, 9, 10, 11, 12, 13, 15}`)

Formalizes Cases 2–5 of Theorem `thm1` and Figures 4–5 (`advance.tex:141-190`, `\label{fig4}`,
`\label{fig5}`) of Bustan, Salman, and Putri (`arXiv:2403.06004v1`).
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

private def cycleReflect (n : ℕ) [NeZero n] : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.neg (Fin n)
  map_rel_iff' {a b} := by
    simp only [Equiv.neg_apply, cycleGraph_adj', neg_sub_neg]
    exact or_comm

private def cycleShift (n : ℕ) [NeZero n] (k : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addRight k
  map_rel_iff' {a b} := by simp [cycleGraph_adj']

private def cycleReflectAt (n : ℕ) [NeZero n] (s : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv :=
    { toFun := fun x ↦ s - x
      invFun := fun x ↦ s - x
      left_inv := fun x ↦ sub_sub_cancel s x
      right_inv := fun x ↦ sub_sub_cancel s x }
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj', sub_sub_sub_cancel_left]
    exact or_comm

/-- Locating rainbow `4`-coloring of `C₈` from Figure 4(a). -/
def fig4a_C8 : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 3, 1, 2]
/-- Definitional expansion of `fig4a_C8`. -/
theorem fig4a_C8_def : fig4a_C8 = (![0, 1, 2, 3, 0, 3, 1, 2] : Fin 8 → Fin 4) := by
  unfold fig4a_C8; rfl
/-- Pointwise evaluation of `fig4a_C8`. -/
@[simp] theorem fig4a_C8_apply (i : Fin 8) :
    fig4a_C8 i = (![0, 1, 2, 3, 0, 3, 1, 2] : Fin 8 → Fin 4) i := by rw [fig4a_C8_def]

/-- Locating rainbow `4`-coloring of `C₉` from Figure 4(b). -/
def fig4b_C9 : Fin 9 → Fin 4 := ![0, 1, 2, 3, 1, 0, 2, 1, 3]
/-- Definitional expansion of `fig4b_C9`. -/
theorem fig4b_C9_def : fig4b_C9 = (![0, 1, 2, 3, 1, 0, 2, 1, 3] : Fin 9 → Fin 4) := by
  unfold fig4b_C9; rfl
/-- Pointwise evaluation of `fig4b_C9`. -/
@[simp] theorem fig4b_C9_apply (i : Fin 9) :
    fig4b_C9 i = (![0, 1, 2, 3, 1, 0, 2, 1, 3] : Fin 9 → Fin 4) i := by rw [fig4b_C9_def]

/-- Locating rainbow `5`-coloring of `C₁₀` from Figure 4(c). -/
def fig4c_C10 : Fin 10 → Fin 5 := ![0, 1, 2, 3, 4, 0, 2, 1, 4, 3]
/-- Definitional expansion of `fig4c_C10`. -/
theorem fig4c_C10_def : fig4c_C10 = (![0, 1, 2, 3, 4, 0, 2, 1, 4, 3] : Fin 10 → Fin 5) := by
  unfold fig4c_C10; rfl
/-- Pointwise evaluation of `fig4c_C10`. -/
@[simp] theorem fig4c_C10_apply (i : Fin 10) :
    fig4c_C10 i = (![0, 1, 2, 3, 4, 0, 2, 1, 4, 3] : Fin 10 → Fin 5) i := by
  rw [fig4c_C10_def]

/-- Locating rainbow `5`-coloring of `C₁₁` from Figure 5(a). -/
def fig5a_C11 : Fin 11 → Fin 5 := ![0, 1, 2, 0, 3, 4, 1, 0, 2, 3, 4]
/-- Definitional expansion of `fig5a_C11`. -/
theorem fig5a_C11_def : fig5a_C11 = (![0, 1, 2, 0, 3, 4, 1, 0, 2, 3, 4] : Fin 11 → Fin 5) := by
  unfold fig5a_C11; rfl
/-- Pointwise evaluation of `fig5a_C11`. -/
@[simp] theorem fig5a_C11_apply (i : Fin 11) :
    fig5a_C11 i = (![0, 1, 2, 0, 3, 4, 1, 0, 2, 3, 4] : Fin 11 → Fin 5) i := by
  rw [fig5a_C11_def]

/-- Locating rainbow `5`-coloring of `C₁₂` from Figure 5(b). -/
def fig5b_C12 : Fin 12 → Fin 5 := ![4, 0, 1, 2, 3, 0, 1, 4, 2, 0, 1, 3]
/-- Definitional expansion of `fig5b_C12`. -/
theorem fig5b_C12_def : fig5b_C12 = (![4, 0, 1, 2, 3, 0, 1, 4, 2, 0, 1, 3] : Fin 12 → Fin 5) := by
  unfold fig5b_C12; rfl
/-- Pointwise evaluation of `fig5b_C12`. -/
@[simp] theorem fig5b_C12_apply (i : Fin 12) :
    fig5b_C12 i = (![4, 0, 1, 2, 3, 0, 1, 4, 2, 0, 1, 3] : Fin 12 → Fin 5) i := by
  rw [fig5b_C12_def]

/-- Locating rainbow `6`-coloring of `C₁₃` from Figure 5(c). -/
def fig5c_C13 : Fin 13 → Fin 6 := ![5, 0, 1, 2, 3, 0, 4, 5, 1, 2, 0, 3, 4]
/-- Definitional expansion of `fig5c_C13`. -/
theorem fig5c_C13_def :
    fig5c_C13 = (![5, 0, 1, 2, 3, 0, 4, 5, 1, 2, 0, 3, 4] : Fin 13 → Fin 6) := by
  unfold fig5c_C13; rfl
/-- Pointwise evaluation of `fig5c_C13`. -/
@[simp] theorem fig5c_C13_apply (i : Fin 13) :
    fig5c_C13 i = (![5, 0, 1, 2, 3, 0, 4, 5, 1, 2, 0, 3, 4] : Fin 13 → Fin 6) i := by
  rw [fig5c_C13_def]

/-- Locating rainbow `7`-coloring of `C₁₅` from Figure 5(d). -/
def fig5d_C15 : Fin 15 → Fin 7 := ![0, 1, 2, 3, 4, 0, 5, 6, 1, 2, 0, 3, 4, 5, 6]
/-- Definitional expansion of `fig5d_C15`. -/
theorem fig5d_C15_def :
    fig5d_C15 = (![0, 1, 2, 3, 4, 0, 5, 6, 1, 2, 0, 3, 4, 5, 6] : Fin 15 → Fin 7) := by
  unfold fig5d_C15; rfl
/-- Pointwise evaluation of `fig5d_C15`. -/
@[simp] theorem fig5d_C15_apply (i : Fin 15) :
    fig5d_C15 i = (![0, 1, 2, 3, 4, 0, 5, 6, 1, 2, 0, 3, 4, 5, 6] : Fin 15 → Fin 7) i := by
  rw [fig5d_C15_def]

/-- **Figure 4** (`advance.tex:173-179`, `\label{fig4}`, `Figure/c8c9c10.png`):
explicit locating rainbow colorings for `C₈` (`4` colors), `C₉` (`4` colors), and `C₁₀` (`5`
colors). -/
theorem fig4 :
    (cycleGraph 8).IsLocatingRainbowColoring fig4a_C8 ∧
      (cycleGraph 9).IsLocatingRainbowColoring fig4b_C9 ∧
      (cycleGraph 10).IsLocatingRainbowColoring fig4c_C10 :=
  ⟨(isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide)⟩

/-- **Figure 5** (`advance.tex:184-189`, `\label{fig5}`, `Figure/capture1111.png`):
explicit locating rainbow colorings for `C₁₁`, `C₁₂`, `C₁₃`, and `C₁₅`. -/
theorem fig5 :
    (cycleGraph 11).IsLocatingRainbowColoring fig5a_C11 ∧
      (cycleGraph 12).IsLocatingRainbowColoring fig5b_C12 ∧
      (cycleGraph 13).IsLocatingRainbowColoring fig5c_C13 ∧
      (cycleGraph 15).IsLocatingRainbowColoring fig5d_C15 :=
  ⟨(isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide),
    (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) _).mpr (by decide)⟩

private lemma range_three_map_nodup {α : Type*} (f : ℕ → α) :
    ((List.range 3).map f).Nodup ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  rw [show List.range 3 = [0, 1, 2] by decide]
  simp [List.nodup_cons, and_assoc]

private lemma range_four_map_nodup {α : Type*} (f : ℕ → α) :
    ((List.range 4).map f).Nodup ↔
      f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  rw [show List.range 4 = [0, 1, 2, 3] by decide]
  simp [List.nodup_cons, and_assoc]

private lemma c8_dec_elim :
    ∀ x₀ x₄ x₅ x₆ x₇ : Fin 3,
      ((2 : Fin 3) ≠ x₄ ∧ (2 : Fin 3) ≠ x₅ ∧ x₄ ≠ x₅ ∨
        x₇ ≠ x₀ ∧ x₇ ≠ 0 ∧ x₀ ≠ 0) →
      ((1 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ x₄ ∧ (2 : Fin 3) ≠ x₄ ∨
        x₆ ≠ x₇ ∧ x₆ ≠ x₀ ∧ x₇ ≠ x₀) →
      ¬ ((∀ u v : Fin 8, u < v →
            ((List.range ((v - u).val - 1)).map fun t ↦
              (![x₀, 0, 1, 2, x₄, x₅, x₆, x₇] : Fin 8 → Fin 3)
                (u + Fin.ofNat 8 (t + 1))).Nodup ∨
            ((List.range ((u - v).val - 1)).map fun t ↦
              (![x₀, 0, 1, 2, x₄, x₅, x₆, x₇] : Fin 8 → Fin 3)
                (v + Fin.ofNat 8 (t + 1))).Nodup) ∧
          (∀ u v : Fin 8, u < v →
            ∃ a : Fin 3,
              finCycleColorDist 8 3 ![x₀, 0, 1, 2, x₄, x₅, x₆, x₇] u a ≠
              finCycleColorDist 8 3 ![x₀, 0, 1, 2, x₄, x₅, x₆, x₇] v a)) := by
  decide

private lemma not_isLocatingRainbowColored_C8_aux {c : Fin 8 → Fin 3}
    (hc : (cycleGraph 8).IsLocatingRainbowColoring c)
    (h12 : c 1 ≠ c 2) (h13 : c 1 ≠ c 3) (h23 : c 2 ≠ c 3) : False := by
  let f : Fin 3 → Fin 3 := ![c 1, c 2, c 3]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      (first | rfl | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
        exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23)
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ : Equiv.Perm (Fin 3) := e.symm
  let c₁ : Fin 8 → Fin 3 := σ ∘ c
  have hc₁ : (cycleGraph 8).IsLocatingRainbowColoring c₁ := hc.comp_injective σ.injective
  have h1 : c₁ 1 = 0 := e.symm_apply_apply 0
  have h2 : c₁ 2 = 1 := e.symm_apply_apply 1
  have h3 : c₁ 3 = 2 := e.symm_apply_apply 2
  have h26 := cycleGraph_arc_nodup_of_isRainbowVertexColoring (by omega)
    hc₁.isRainbowVertexColoring (by decide : (2 : Fin 8) ≠ 6)
  have h15 := cycleGraph_arc_nodup_of_isRainbowVertexColoring (by omega)
    hc₁.isRainbowVertexColoring (by decide : (1 : Fin 8) ≠ 5)
  rw [show ((6 : Fin 8) - 2).val - 1 = 3 by decide,
    show ((2 : Fin 8) - 6).val - 1 = 3 by decide,
    range_three_map_nodup, range_three_map_nodup] at h26
  rw [show ((5 : Fin 8) - 1).val - 1 = 3 by decide,
    show ((1 : Fin 8) - 5).val - 1 = 3 by decide,
    range_three_map_nodup, range_three_map_nodup] at h15
  have hchk := (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) c₁).mp hc₁
  have hc_vec : c₁ = ![c₁ 0, 0, 1, 2, c₁ 4, c₁ 5, c₁ 6, c₁ 7] := by
    funext i
    fin_cases i <;> simp [h1, h2, h3]
  rw [hc_vec] at h26 h15 hchk
  exact c8_dec_elim (c₁ 0) (c₁ 4) (c₁ 5) (c₁ 6) (c₁ 7) h26 h15 hchk

/-- `cycleGraph 8` admits no locating rainbow `3`-coloring. -/
theorem not_isKLocatingRainbowColored_cycleGraph_eight_three :
    ¬ (cycleGraph 8).IsKLocatingRainbowColored 3 := by
  intro hcol
  obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hcol
  have h04 := cycleGraph_arc_nodup_of_isRainbowVertexColoring (by omega)
    hc.isRainbowVertexColoring (by decide : (0 : Fin 8) ≠ 4)
  rw [show ((4 : Fin 8) - 0).val - 1 = 3 by decide,
    show ((0 : Fin 8) - 4).val - 1 = 3 by decide,
    range_three_map_nodup, range_three_map_nodup] at h04
  rcases h04 with ⟨h12, h13, h23⟩ | ⟨h56, h57, h67⟩
  · exact not_isLocatingRainbowColored_C8_aux hc h12 h13 h23
  · let c' : Fin 8 → Fin 3 := c ∘ cycleReflect 8
    have hc' : (cycleGraph 8).IsLocatingRainbowColoring c' :=
      ((cycleReflect 8).isLocatingRainbowColoring_comp_iff c).mpr hc
    have h12' : c' 1 ≠ c' 2 := fun h ↦ h67 h.symm
    have h13' : c' 1 ≠ c' 3 := fun h ↦ h57 h.symm
    have h23' : c' 2 ≠ c' 3 := fun h ↦ h56 h.symm
    exact not_isLocatingRainbowColored_C8_aux hc' h12' h13' h23'

/-- **Case 2 (`n = 8`)**: `(cycleGraph 8).locatingRainbowConnectionNumber = 4`. -/
theorem thm1_case2 : (cycleGraph 8).locatingRainbowConnectionNumber = 4 := by
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by rfl,
    locatingRainbowConnectionNumber_eq_add_one_iff]
  exact ⟨fig4.1.isKLocatingRainbowColored, not_isKLocatingRainbowColored_cycleGraph_eight_three⟩

private lemma fin3_eq_of_ne_ne {x y a b : Fin 3} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> simp_all

/-- `cycleGraph 9` admits no locating rainbow `3`-coloring (periodicity forces a `colorCode`
collision at distance `3`). -/
theorem not_isKLocatingRainbowColored_cycleGraph_nine_three :
    ¬ (cycleGraph 9).IsKLocatingRainbowColored 3 := by
  intro hcol
  obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hcol
  have harc : ∀ i : Fin 9, c (i + 1) ≠ c (i + 2) ∧ c (i + 1) ≠ c (i + 3) ∧
      c (i + 2) ≠ c (i + 3) := fun i ↦ by
    have hnd := cycleGraph_forward_arc_nodup_of_lt (by omega) hc.isRainbowVertexColoring
      (show i ≠ i + 4 by
        intro h
        have h0 : (4 : Fin 9) = 0 := (add_left_cancel (a := i) (b := 0) (c := 4)
          (by rw [add_zero]; exact h)).symm
        exact absurd h0 (by decide))
      (by
        have hsub : i - (i + 4) = 5 := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub]
          decide
        rw [hsub]
        decide)
    have hsub2 : (i + 4 - i).val - 1 = 3 := by
      rw [add_sub_cancel_left]
      decide
    rw [hsub2, range_three_map_nodup] at hnd
    exact hnd
  have hper : ∀ j : Fin 9, c (j + 3) = c j := fun j ↦ by
    have h1 := harc (j - 1)
    have h2 := harc j
    have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
    have hj2 : j - 1 + 2 = j + 1 := by
      rw [sub_eq_add_neg, add_assoc, show (-1 + 2 : Fin 9) = 1 by decide]
    have hj3 : j - 1 + 3 = j + 2 := by
      rw [sub_eq_add_neg, add_assoc, show (-1 + 3 : Fin 9) = 2 by decide]
    rw [hj1, hj2, hj3] at h1
    exact fin3_eq_of_ne_ne h2.1 h2.2.1.symm h2.2.2.symm h1.1 h1.2.1
  have hcomp : c ∘ cycleShift 9 3 = c := funext hper
  have hcode : (cycleGraph 9).colorCode c 0 = (cycleGraph 9).colorCode c 3 := by
    calc (cycleGraph 9).colorCode c 0
        = (cycleGraph 9).colorCode (c ∘ cycleShift 9 3) 0 := by rw [hcomp]
      _ = (cycleGraph 9).colorCode c (cycleShift 9 3 0) := (cycleShift 9 3).colorCode_comp c 0
      _ = (cycleGraph 9).colorCode c 3 := by simp [cycleShift]
  exact absurd (hc.injective_colorCode hcode) (by decide)

/-- **Case 3 (`n = 9`)**: `(cycleGraph 9).locatingRainbowConnectionNumber = 4`. -/
theorem thm1_case3 : (cycleGraph 9).locatingRainbowConnectionNumber = 4 := by
  rw [show (4 : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 by rfl,
    locatingRainbowConnectionNumber_eq_add_one_iff]
  exact ⟨fig4.2.1.isKLocatingRainbowColored, not_isKLocatingRainbowColored_cycleGraph_nine_three⟩

private lemma c10_step_of {d : Fin 10 → Fin 4} (hd : (cycleGraph 10).IsLocatingRainbowColoring d) :
    ∀ x : Fin 10, d x ≠ d (x + 1) ∧ d x ≠ d (x + 2) := fun x ↦ by
  have hnd := cycleGraph_forward_arc_nodup_of_lt (by omega) hd.isRainbowVertexColoring
    (show x - 1 ≠ (x - 1) + 4 by
      intro h
      have h0 : (4 : Fin 10) = 0 := (add_left_cancel (a := x - 1) (b := 0) (c := 4)
        (by rw [add_zero]; exact h)).symm
      exact absurd h0 (by decide))
    (by
      have hsub : (x - 1) - ((x - 1) + 4) = (6 : Fin 10) := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub]
        decide
      rw [hsub]
      decide)
  have hsub4 : (((x - 1) + 4) - (x - 1)).val - 1 = 3 := by
    rw [add_sub_cancel_left]
    decide
  rw [hsub4, range_three_map_nodup] at hnd
  have hx0 : (x - 1) + Fin.ofNat 10 (0 + 1) = x := by
    rw [show Fin.ofNat 10 (0 + 1) = 1 by decide, sub_add_cancel]
  have hx1 : (x - 1) + Fin.ofNat 10 (1 + 1) = x + 1 := by
    rw [sub_eq_add_neg, add_assoc, show (-1 + Fin.ofNat 10 (1 + 1) : Fin 10) = 1 by decide]
  have hx2 : (x - 1) + Fin.ofNat 10 (2 + 1) = x + 2 := by
    rw [sub_eq_add_neg, add_assoc, show (-1 + Fin.ofNat 10 (2 + 1) : Fin 10) = 2 by decide]
  rw [hx0, hx1, hx2] at hnd
  exact ⟨hnd.1, hnd.2.1⟩

private abbrev c10Check (v : Fin 10 → Fin 4) : Prop :=
  (∀ x : Fin 10, v x ≠ v (x + 1) ∧ v x ≠ v (x + 2)) →
  ¬ ((∀ u w : Fin 10, u < w →
      ((List.range ((w - u).val - 1)).map fun t ↦ v (u + Fin.ofNat 10 (t + 1))).Nodup ∨
      ((List.range ((u - w).val - 1)).map fun t ↦ v (w + Fin.ofNat 10 (t + 1))).Nodup) ∧
    (∀ u w : Fin 10, u < w →
      ∃ a : Fin 4, finCycleColorDist 10 4 v u a ≠ finCycleColorDist 10 4 v w a))

private lemma c10_dec_50_80 :
    ∀ x₀ x₆ x₇ x₉ : Fin 4, c10Check ![x₀, 0, 1, 2, 3, 0, x₆, x₇, 0, x₉] := by
  intro x₀
  fin_cases x₀ <;> decide

private lemma c10_dec_51_81 :
    ∀ x₀ x₆ x₇ x₉ : Fin 4, c10Check ![x₀, 0, 1, 2, 3, 1, x₆, x₇, 1, x₉] := by
  intro x₀
  fin_cases x₀ <;> decide

private lemma c10_dec_51_91 :
    ∀ x₀ x₆ x₇ x₈ : Fin 4, c10Check ![x₀, 0, 1, 2, 3, 1, x₆, x₇, x₈, 1] := by
  intro x₀
  fin_cases x₀ <;> decide

private lemma c10_dec_61_91 :
    ∀ x₀ x₅ x₇ x₈ : Fin 4, c10Check ![x₀, 0, 1, 2, 3, x₅, 1, x₇, x₈, 1] := by
  intro x₀
  fin_cases x₀ <;> decide

private lemma c10_extract_a0 {d : Fin 10 → Fin 4}
    (hd_st : ∀ x : Fin 10, d x ≠ d (x + 1) ∧ d x ≠ d (x + 2))
    (hd1 : d 1 = 0) (hd2 : d 2 = 1) (hd3 : d 3 = 2) (hd4 : d 4 = 3)
    (hcard : 3 ≤ (Finset.univ.filter fun x : Fin 10 ↦ d x = 0).card) :
    d 5 = 0 ∧ d 8 = 0 := by
  let S := Finset.univ.filter fun x : Fin 10 ↦ d x = 0
  have hm1 : (1 : Fin 10) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
  have he : 1 < (S.erase 1).card := by
    rw [Finset.card_erase_of_mem hm1]
    have hSc : 3 ≤ S.card := hcard
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp he
  have hap : a ≠ 1 ∧ d a = 0 := by
    rw [Finset.mem_erase, Finset.mem_filter] at ha
    exact ⟨ha.1, ha.2.2⟩
  have hbp : b ≠ 1 ∧ d b = 0 := by
    rw [Finset.mem_erase, Finset.mem_filter] at hb
    exact ⟨hb.1, hb.2.2⟩
  have hne0 : d 0 ≠ 0 := by
    have := (hd_st 0).1
    rwa [show (0 : Fin 10) + 1 = 1 by decide, hd1] at this
  have hne9 : d 9 ≠ 0 := by
    have := (hd_st 9).2
    rwa [show (9 : Fin 10) + 2 = 1 by decide, hd1] at this
  have hloc : ∀ z : Fin 10, z ≠ 1 → d z = 0 →
      z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 := by
    intro z hz1 hdz
    fin_cases z <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact absurd hdz hne0
      | exact absurd rfl hz1
      | exact absurd (hd2.symm.trans hdz) (by decide)
      | exact absurd (hd3.symm.trans hdz) (by decide)
      | exact absurd (hd4.symm.trans hdz) (by decide)
      | exact absurd hdz hne9
  have hpair_lt : ∀ x y : Fin 10, x < y → x ≠ 1 → y ≠ 1 → d x = 0 → d y = 0 →
      d 5 = 0 ∧ d 8 = 0 := by
    intro x y hxy hx1 hy1 hdx hdy
    have hx := hloc x hx1 hdx
    have hy := hloc y hy1 hdy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨hdx, hdy⟩
      | exact absurd hxy (by decide)
      | exact absurd (hdx.trans hdy.symm) (hd_st 5).1
      | exact absurd (hdx.trans hdy.symm) (hd_st 5).2
      | exact absurd (hdx.trans hdy.symm) (hd_st 6).1
      | exact absurd (hdx.trans hdy.symm) (hd_st 6).2
      | exact absurd (hdx.trans hdy.symm) (hd_st 7).1
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hpair_lt a b hlt hap.1 hbp.1 hap.2 hbp.2
  · exact hpair_lt b a hgt hbp.1 hap.1 hbp.2 hap.2

private lemma c10_extract_a1 {d : Fin 10 → Fin 4}
    (hd_st : ∀ x : Fin 10, d x ≠ d (x + 1) ∧ d x ≠ d (x + 2))
    (hd1 : d 1 = 0) (hd2 : d 2 = 1) (hd3 : d 3 = 2) (hd4 : d 4 = 3)
    (hcard : 3 ≤ (Finset.univ.filter fun x : Fin 10 ↦ d x = 1).card) :
    (d 5 = 1 ∧ d 8 = 1) ∨ (d 5 = 1 ∧ d 9 = 1) ∨ (d 6 = 1 ∧ d 9 = 1) := by
  let S := Finset.univ.filter fun x : Fin 10 ↦ d x = 1
  have hm2 : (2 : Fin 10) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
  have he : 1 < (S.erase 2).card := by
    rw [Finset.card_erase_of_mem hm2]
    have hSc : 3 ≤ S.card := hcard
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp he
  have hap : a ≠ 2 ∧ d a = 1 := by
    rw [Finset.mem_erase, Finset.mem_filter] at ha
    exact ⟨ha.1, ha.2.2⟩
  have hbp : b ≠ 2 ∧ d b = 1 := by
    rw [Finset.mem_erase, Finset.mem_filter] at hb
    exact ⟨hb.1, hb.2.2⟩
  have hne0 : d 0 ≠ 1 := by
    have := (hd_st 0).2
    rwa [show (0 : Fin 10) + 2 = 2 by decide, hd2] at this
  have hloc : ∀ z : Fin 10, z ≠ 2 → d z = 1 →
      z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 := by
    intro z hz2 hdz
    fin_cases z <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | exact absurd hdz hne0
      | exact absurd (hd1.symm.trans hdz) (by decide)
      | exact absurd rfl hz2
      | exact absurd (hd3.symm.trans hdz) (by decide)
      | exact absurd (hd4.symm.trans hdz) (by decide)
  have hpair_lt : ∀ x y : Fin 10, x < y → x ≠ 2 → y ≠ 2 → d x = 1 → d y = 1 →
      (d 5 = 1 ∧ d 8 = 1) ∨ (d 5 = 1 ∧ d 9 = 1) ∨ (d 6 = 1 ∧ d 9 = 1) := by
    intro x y hxy hx2 hy2 hdx hdy
    have hx := hloc x hx2 hdx
    have hy := hloc y hy2 hdy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl ⟨hdx, hdy⟩
      | exact Or.inr (Or.inl ⟨hdx, hdy⟩)
      | exact Or.inr (Or.inr ⟨hdx, hdy⟩)
      | exact absurd hxy (by decide)
      | exact absurd (hdx.trans hdy.symm) (hd_st 5).1
      | exact absurd (hdx.trans hdy.symm) (hd_st 5).2
      | exact absurd (hdx.trans hdy.symm) (hd_st 6).1
      | exact absurd (hdx.trans hdy.symm) (hd_st 6).2
      | exact absurd (hdx.trans hdy.symm) (hd_st 7).1
      | exact absurd (hdx.trans hdy.symm) (hd_st 7).2
      | exact absurd (hdx.trans hdy.symm) (hd_st 8).1
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hpair_lt a b hlt hap.1 hbp.1 hap.2 hbp.2
  · exact hpair_lt b a hgt hbp.1 hap.1 hbp.2 hap.2

private lemma c10_close_a0_or_a1 {d : Fin 10 → Fin 4}
    (hd : (cycleGraph 10).IsLocatingRainbowColoring d)
    (hd1 : d 1 = 0) (hd2 : d 2 = 1) (hd3 : d 3 = 2) (hd4 : d 4 = 3)
    (hpair : (d 5 = 0 ∧ d 8 = 0) ∨
      ((d 5 = 1 ∧ d 8 = 1) ∨ (d 5 = 1 ∧ d 9 = 1) ∨ (d 6 = 1 ∧ d 9 = 1))) : False := by
  have hd_step := c10_step_of hd
  have hchk := (isLocatingRainbowColoring_cycleGraph_iff_check (by omega) d).mp hd
  have hd_vec : d = ![d 0, 0, 1, 2, 3, d 5, d 6, d 7, d 8, d 9] := by
    funext i; fin_cases i <;> simp [hd1, hd2, hd3, hd4]
  rw [hd_vec] at hd_step hchk
  rcases hpair with ⟨h50, h80⟩ | ⟨h51, h81⟩ | ⟨h51, h91⟩ | ⟨h61, h91⟩
  · rw [h50, h80] at hd_step hchk
    exact c10_dec_50_80 (d 0) (d 6) (d 7) (d 9) hd_step hchk
  · rw [h51, h81] at hd_step hchk
    exact c10_dec_51_81 (d 0) (d 6) (d 7) (d 9) hd_step hchk
  · rw [h51, h91] at hd_step hchk
    exact c10_dec_51_91 (d 0) (d 6) (d 7) (d 8) hd_step hchk
  · rw [h61, h91] at hd_step hchk
    exact c10_dec_61_91 (d 0) (d 5) (d 7) (d 8) hd_step hchk

private lemma not_isLocatingRainbowColored_C10_aux {c : Fin 10 → Fin 4}
    (hc : (cycleGraph 10).IsLocatingRainbowColoring c)
    (h12 : c 1 ≠ c 2) (h13 : c 1 ≠ c 3) (h14 : c 1 ≠ c 4)
    (h23 : c 2 ≠ c 3) (h24 : c 2 ≠ c 4) (h34 : c 3 ≠ c 4) : False := by
  let f : Fin 4 → Fin 4 := ![c 1, c 2, c 3, c 4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      (first | rfl | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14 |
        exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34 |
        exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h14 |
        exact absurd hij.symm h23 | exact absurd hij.symm h24 | exact absurd hij.symm h34)
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ : Equiv.Perm (Fin 4) := e.symm
  let c₁ : Fin 10 → Fin 4 := σ ∘ c
  have hc₁ : (cycleGraph 10).IsLocatingRainbowColoring c₁ := hc.comp_injective σ.injective
  have h1 : c₁ 1 = 0 := e.symm_apply_apply 0
  have h2 : c₁ 2 = 1 := e.symm_apply_apply 1
  have h3 : c₁ 3 = 2 := e.symm_apply_apply 2
  have h4 : c₁ 4 = 3 := e.symm_apply_apply 3
  have htriple : ∃ a : Fin 4, 3 ≤ (Finset.univ.filter fun x : Fin 10 ↦ c₁ x = a).card := by
    by_contra hlt
    push Not at hlt
    have hsum : 10 ≤ ∑ _a : Fin 4, 2 := by
      calc 10 = (Finset.univ : Finset (Fin 10)).card := (Finset.card_fin 10).symm
        _ = ∑ a : Fin 4, (Finset.univ.filter fun x : Fin 10 ↦ c₁ x = a).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := c₁) (t := Finset.univ) fun _ _ ↦
            Finset.mem_univ _]
        _ ≤ ∑ _a : Fin 4, 2 := Finset.sum_le_sum fun a _ ↦ Nat.lt_succ_iff.mp (hlt a)
    simp at hsum
  obtain ⟨a, ha⟩ := htriple
  let flipCol : Fin 4 → Fin 4 := fun k ↦ 3 - k
  have hflip_inj : Function.Injective flipCol := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [flipCol]
  let c₂ : Fin 10 → Fin 4 := flipCol ∘ c₁ ∘ cycleReflectAt 10 5
  have hc₂ : (cycleGraph 10).IsLocatingRainbowColoring c₂ :=
    (((cycleReflectAt 10 5).isLocatingRainbowColoring_comp_iff c₁).mpr hc₁).comp_injective
      hflip_inj
  have hc₂1 : c₂ 1 = 0 := by simp [c₂, cycleReflectAt, flipCol, h4]
  have hc₂2 : c₂ 2 = 1 := by simp [c₂, cycleReflectAt, flipCol, h3]
  have hc₂3 : c₂ 3 = 2 := by simp [c₂, cycleReflectAt, flipCol, h2]
  have hc₂4 : c₂ 4 = 3 := by simp [c₂, cycleReflectAt, flipCol, h1]
  have hc₂_card : ∀ a' : Fin 4,
      (Finset.univ.filter fun x : Fin 10 ↦ c₂ x = flipCol a').card =
      (Finset.univ.filter fun x : Fin 10 ↦ c₁ x = a').card := fun a' ↦ by
    refine Finset.card_bij (fun x _ ↦ (cycleReflectAt 10 5) x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hflip_inj hx
    · intro x₁ _ x₂ _ heq
      exact (cycleReflectAt 10 5).injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(cycleReflectAt 10 5).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change flipCol (c₁ ((cycleReflectAt 10 5) ((cycleReflectAt 10 5).symm y))) = flipCol a'
        simp [hy]
      · simp
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  rcases ha_cases with rfl | rfl | rfl | rfl
  · exact c10_close_a0_or_a1 hc₁ h1 h2 h3 h4
      (Or.inl (c10_extract_a0 (c10_step_of hc₁) h1 h2 h3 h4 ha))
  · exact c10_close_a0_or_a1 hc₁ h1 h2 h3 h4
      (Or.inr (c10_extract_a1 (c10_step_of hc₁) h1 h2 h3 h4 ha))
  · have ha' : 3 ≤ (Finset.univ.filter fun x : Fin 10 ↦ c₂ x = 1).card := by
      have := hc₂_card 2
      have hf2 : flipCol 2 = 1 := by decide
      rw [hf2] at this
      omega
    exact c10_close_a0_or_a1 hc₂ hc₂1 hc₂2 hc₂3 hc₂4
      (Or.inr (c10_extract_a1 (c10_step_of hc₂) hc₂1 hc₂2 hc₂3 hc₂4 ha'))
  · have ha' : 3 ≤ (Finset.univ.filter fun x : Fin 10 ↦ c₂ x = 0).card := by
      have := hc₂_card 3
      have hf3 : flipCol 3 = 0 := by decide
      rw [hf3] at this
      omega
    exact c10_close_a0_or_a1 hc₂ hc₂1 hc₂2 hc₂3 hc₂4
      (Or.inl (c10_extract_a0 (c10_step_of hc₂) hc₂1 hc₂2 hc₂3 hc₂4 ha'))

/-- `cycleGraph 10` admits no locating rainbow `4`-coloring. -/
theorem not_isKLocatingRainbowColored_cycleGraph_ten_four :
    ¬ (cycleGraph 10).IsKLocatingRainbowColored 4 := by
  intro hcol
  obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hcol
  have h05 := cycleGraph_arc_nodup_of_isRainbowVertexColoring (by omega)
    hc.isRainbowVertexColoring (by decide : (0 : Fin 10) ≠ 5)
  rw [show ((5 : Fin 10) - 0).val - 1 = 4 by decide,
    show ((0 : Fin 10) - 5).val - 1 = 4 by decide,
    range_four_map_nodup, range_four_map_nodup] at h05
  rcases h05 with ⟨h12, h13, h14, h23, h24, h34⟩ | ⟨h67, h68, h69, h78, h79, h89⟩
  · exact not_isLocatingRainbowColored_C10_aux hc h12 h13 h14 h23 h24 h34
  · let c' : Fin 10 → Fin 4 := c ∘ cycleReflect 10
    have hc' : (cycleGraph 10).IsLocatingRainbowColoring c' :=
      ((cycleReflect 10).isLocatingRainbowColoring_comp_iff c).mpr hc
    have h12' : c' 1 ≠ c' 2 := fun h ↦ h89 h.symm
    have h13' : c' 1 ≠ c' 3 := fun h ↦ h79 h.symm
    have h14' : c' 1 ≠ c' 4 := fun h ↦ h69 h.symm
    have h23' : c' 2 ≠ c' 3 := fun h ↦ h78 h.symm
    have h24' : c' 2 ≠ c' 4 := fun h ↦ h68 h.symm
    have h34' : c' 3 ≠ c' 4 := fun h ↦ h67 h.symm
    exact not_isLocatingRainbowColored_C10_aux hc' h12' h13' h14' h23' h24' h34'

/-- **Case 4 (`n = 10`)**: `(cycleGraph 10).locatingRainbowConnectionNumber = 5`. -/
theorem thm1_case4 : (cycleGraph 10).locatingRainbowConnectionNumber = 5 := by
  rw [show (5 : ℕ∞) = ((4 : ℕ) : ℕ∞) + 1 by rfl,
    locatingRainbowConnectionNumber_eq_add_one_iff]
  exact ⟨fig4.2.2.isKLocatingRainbowColored, not_isKLocatingRainbowColored_cycleGraph_ten_four⟩

/-- **Case 5 (`n ∈ {11, 12, 13, 15}`)**:
`(cycleGraph n).locatingRainbowConnectionNumber = (n + 1) / 2 - 1`. -/
theorem thm1_case5 {n : ℕ} (hn : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15) :
    (cycleGraph n).locatingRainbowConnectionNumber = ↑((n + 1) / 2 - 1) := by
  have hlo : (((n + 1) / 2 - 1 : ℕ) : ℕ∞) ≤ (cycleGraph n).locatingRainbowConnectionNumber := by
    have hcn := cn1_repaired (n := n) (by omega)
    have h1 := eq1 (cycleGraph n)
    rcases hn with rfl | rfl | rfl | rfl <;> simp_all
  have hup : (cycleGraph n).locatingRainbowConnectionNumber ≤ ↑((n + 1) / 2 - 1) := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact fig5.1.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le
    · exact fig5.2.1.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le
    · exact fig5.2.2.1.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le
    · exact fig5.2.2.2.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le
  exact le_antisymm hup hlo

end Papers.arxiv_2403_06004
