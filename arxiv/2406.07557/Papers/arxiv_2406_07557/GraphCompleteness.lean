module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.Classification
public import Papers.arxiv_2406_07557.NonDegenerations
public import Papers.arxiv_2406_07557.PrimaryGraph
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Completeness of the Figure 1 Primary Degeneration Digraph

This module proves completeness (`graphReachable_of_degeneratesTo`) of the Figure 1 primary
degeneration digraph `PrimaryDegEdge` / `GraphReachable` on canonical five-dimensional complex
noncommutative Heisenberg models `Option Heisenberg5Model` by combining derivation-algebra
dimension strictness (`Classification` and `ModelDerivDim`) with the non-degeneration obstructions
from `NonDegenerations`, from Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative
Heisenberg algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`). Every theorem is
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.graphReachable_of_degeneratesTo`: completeness of Figure 1 graph
  reachability for Zariski degenerations between canonical models `Option Heisenberg5Model`.

## Source correspondence

* `main.tex`, lines 486–990 (completeness direction of Theorem 4
  and Figure 1).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Non-Degeneration Obstruction Helpers and Cone Reductions -/

section Completeness

private abbrev r1 {u v : Option Heisenberg5Model} (e : PrimaryDegEdge u v) : GraphReachable u v :=
  Relation.ReflTransGen.single e

private lemma one_ne_neg_one_c : (1 : ℂ) ≠ -1 := by norm_num
private lemma neg_one_ne_one_c : (-1 : ℂ) ≠ 1 := by norm_num
private lemma neg_one_ne_zero_c : (-1 : ℂ) ≠ 0 := by norm_num

private lemma not_deg_neg1 {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} {r₁ r₂ : ℕ}
    (h₁ : (M₁ᵀ - (-1 : ℂ) • M₁).rank = r₁) (h₂ : (M₂ᵀ - (-1 : ℂ) • M₂).rank = r₂)
    (hlt : r₁ < r₂) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) :=
  not_degeneratesTo_of_pencilMat_rank_lt (-1) (by rw [h₁, h₂]; exact hlt)

private lemma not_deg_one {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} {r₁ r₂ : ℕ}
    (h₁ : (M₁ᵀ - (1 : ℂ) • M₁).rank = r₁) (h₂ : (M₂ᵀ - (1 : ℂ) • M₂).rank = r₂)
    (hlt : r₁ < r₂) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) :=
  not_degeneratesTo_of_pencilMat_rank_lt 1 (by rw [h₁, h₂]; exact hlt)

private lemma not_deg_rank0 {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ} {r₁ r₂ : ℕ}
    (h₁ : M₁.rank = r₁) (h₂ : M₂.rank = r₂) (hlt : r₁ < r₂) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix M₂) :=
  not_degeneratesTo_of_rank_lt (by rw [h₁, h₂]; exact hlt)

private lemma rk_m1_h13_11 :
    ((matH13 1 1)ᵀ - (-1 : ℂ) • matH13 1 1).rank = 4 :=
  pencilMat_rank_neg_one_h13_of_ne one_ne_neg_one_c one_ne_neg_one_c

private lemma rk_1_h13_mm :
    ((matH13 (-1) (-1))ᵀ - (1 : ℂ) • matH13 (-1) (-1)).rank = 4 :=
  pencilMat_rank_one_h13_of_ne neg_one_ne_one_c neg_one_ne_one_c

private lemma rk_1_h14_m1 :
    ((matH14 (-1))ᵀ - (1 : ℂ) • matH14 (-1)).rank = 4 :=
  pencilMat_rank_one_h14_of_ne neg_one_ne_one_c

private lemma rk_m1_h09_1 :
    ((matH09 1)ᵀ - (-1 : ℂ) • matH09 1).rank = 4 :=
  pencilMat_rank_neg_one_h09_of_ne one_ne_neg_one_c

private lemma not_deg_borel_h12 {α β : ℂ} (hα : inClosedUnitHalfDisk α)
    (hβ : inClosedUnitHalfDisk β) {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (hne : α ≠ -1 ∨ β ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix matH12) := fun hdeg ↦
  not_congruenceDegeneratesTo_of_pencilPair_matH12 hα hβ hM₁ hne
    ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp hdeg)

private lemma not_deg_borel_h14_neg1 {α β : ℂ} (hα : inClosedUnitHalfDisk α)
    (hβ : inClosedUnitHalfDisk β) {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (hne : α ≠ -1 ∨ β ≠ -1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix (matH14 (-1))) :=
  fun hdeg ↦
    not_congruenceDegeneratesTo_of_pencilPair_matH14 hα hβ hM₁ inClosedUnitHalfDisk_neg_one
      (fun h ↦ hne.elim (fun ha ↦ h.elim (fun p ↦ ha p.1.symm) (fun p ↦ ha p.2.symm))
        (fun hb ↦ h.elim (fun p ↦ hb p.2.symm) (fun p ↦ hb p.1.symm)))
      ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp hdeg)

private lemma not_deg_borel_h09_one {α β : ℂ} (hα : inClosedUnitHalfDisk α)
    (hβ : inClosedUnitHalfDisk β) {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    (hne : α ≠ 1 ∨ β ≠ 1) :
    ¬ DegeneratesTo (heisenbergStructOfMatrix M₁) (heisenbergStructOfMatrix (matH09 1)) :=
  fun hdeg ↦
    not_congruenceDegeneratesTo_of_pencilPair_matH09 hα hβ hM₁ inClosedUnitHalfDisk_one hne
      ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp hdeg)

private lemma h13_canonical_cases {a b : ℂ} (h : (Heisenberg5Model.h13 a b).IsCanonical) :
    (a = -1 ∧ b = -1 ∧ (Heisenberg5Model.h13 a b).derivationDim = 15) ∨
    (a = 1 ∧ b = 1 ∧ (Heisenberg5Model.h13 a b).derivationDim = 11) ∨
    (a ≠ -1 ∧ b = -1 ∧ (Heisenberg5Model.h13 a b).derivationDim = 9) ∨
    (a = b ∧ a ≠ -1 ∧ a ≠ 1 ∧ (Heisenberg5Model.h13 a b).derivationDim = 9) ∨
    (a ≠ -1 ∧ b ≠ -1 ∧ b ≠ a ∧ (Heisenberg5Model.h13 a b).derivationDim = 7) := by
  rw [Heisenberg5Model.isCanonical_h13] at h
  by_cases ha : a = -1
  · subst ha
    have hb : b = -1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane h.2.1 h.2.2
    subst hb; exact Or.inl ⟨rfl, rfl, Heisenberg5Model.derivationDim_h13_neg_one_neg_one⟩
  · by_cases hb : b = -1
    · subst hb
      exact Or.inr (Or.inr (Or.inl ⟨ha, rfl, Heisenberg5Model.derivationDim_h13_neg_one_right ha⟩))
    · by_cases heq : b = a
      · subst heq
        by_cases h1 : b = 1
        · subst h1; exact Or.inr (Or.inl ⟨rfl, rfl, Heisenberg5Model.derivationDim_h13_one_one⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha, h1,
            Heisenberg5Model.derivationDim_h13_diag ha h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, heq,
          Heisenberg5Model.derivationDim_h13_generic ha hb heq⟩)))

private lemma reach_from_dim_ge_11 {m₁ m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (h11 : 11 ≤ m₁.derivationDim) (hdim : m₁.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix m₂.toMatrix))
    (h01 : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix matH01) → GraphReachable (.some m₁) (.some .h01))
    (h02 : m₁.derivationDim < 14 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix matH02) → GraphReachable (.some m₁) (.some .h02))
    (h03 : ∀ mu : ℂ, inClosedUnitHalfDisk mu →
      m₁.derivationDim < (Heisenberg5Model.h03 mu).derivationDim →
      DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
        (heisenbergStructOfMatrix (matH03 mu)) → GraphReachable (.some m₁) (.some (.h03 mu)))
    (h05_1 : m₁.derivationDim < 12 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH05 1)) → GraphReachable (.some m₁) (.some (.h05 1)))
    (h05_m1 : m₁.derivationDim < 12 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH05 (-1))) → GraphReachable (.some m₁) (.some (.h05 (-1))))
    (h13_mm : m₁.derivationDim < 15 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH13 (-1) (-1))) →
      GraphReachable (.some m₁) (.some (.h13 (-1) (-1)))) :
    GraphReachable (.some m₁) (.some m₂) := by
  cases m₂ with
  | h01 => exact h01 hdeg
  | h02 => exact h02 (by rw [← Heisenberg5Model.derivationDim_h02]; exact hdim) hdeg
  | h03 mu => exact h03 mu hm₂ hdim hdeg
  | h04 => rw [Heisenberg5Model.derivationDim_h04] at hdim; omega
  | h06 => rw [Heisenberg5Model.derivationDim_h06] at hdim; omega
  | h07 => rw [Heisenberg5Model.derivationDim_h07] at hdim; omega
  | h08 => rw [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h10 => rw [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => rw [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => rw [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h15 => rw [Heisenberg5Model.derivationDim_h15] at hdim; omega
  | h05 lam =>
    by_cases h1 : lam = 1
    · subst h1; exact h05_1 (by rw [← Heisenberg5Model.derivationDim_h05_one]; exact hdim) hdeg
    · by_cases hm1 : lam = -1
      · subst hm1
        exact h05_m1 (by rw [← Heisenberg5Model.derivationDim_h05_neg_one]; exact hdim) hdeg
      · rw [Heisenberg5Model.derivationDim_h05_of_ne h1 hm1] at hdim; omega
  | h09 lam =>
    by_cases h1 : lam = 1
    · subst h1; rw [Heisenberg5Model.derivationDim_h09_one] at hdim; omega
    · rw [Heisenberg5Model.derivationDim_h09_of_ne h1] at hdim; omega
  | h14 lam =>
    by_cases hm1 : lam = -1
    · subst hm1; rw [Heisenberg5Model.derivationDim_h14_neg_one] at hdim; omega
    · rw [Heisenberg5Model.derivationDim_h14_of_ne hm1] at hdim; omega
  | h13 a b =>
    rcases h13_canonical_cases hm₂ with
      ⟨rfl, rfl, h15⟩ | ⟨rfl, rfl, h11'⟩ | ⟨_, rfl, h9⟩ | ⟨rfl, _, _, h9⟩ | ⟨_, _, _, h7⟩
    · exact h13_mm (by rw [← h15]; exact hdim) hdeg
    · rw [h11'] at hdim; omega
    · rw [h9] at hdim; omega
    · rw [h9] at hdim; omega
    · rw [h7] at hdim; omega

private lemma reach_from_h06_of_obstructions {m₁ m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (h9 : 9 ≤ m₁.derivationDim) (h06_edge : GraphReachable (.some m₁) (.some .h06))
    (hdim : m₁.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix m₂.toMatrix))
    (h04_ok : m₁.derivationDim < 10 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix matH04) → GraphReachable (.some m₁) (.some .h04))
    (h05_ok : ∀ lam : ℂ, inClosedUnitHalfDisk lam →
      m₁.derivationDim < (Heisenberg5Model.h05 lam).derivationDim →
      DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
        (heisenbergStructOfMatrix (matH05 lam)) → GraphReachable (.some m₁) (.some (.h05 lam)))
    (h07_ok : m₁.derivationDim < 10 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix matH07) → GraphReachable (.some m₁) (.some .h07))
    (h13_11_ok : m₁.derivationDim < 11 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH13 1 1)) → GraphReachable (.some m₁) (.some (.h13 1 1)))
    (h13_mm_ok : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH13 (-1) (-1))) →
      GraphReachable (.some m₁) (.some (.h13 (-1) (-1))))
    (h14_m1_ok : m₁.derivationDim < 11 → DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH14 (-1))) → GraphReachable (.some m₁) (.some (.h14 (-1)))) :
    GraphReachable (.some m₁) (.some m₂) := by
  cases m₂ with
  | h01 => exact h06_edge.trans graphReachable_h06_h01
  | h02 => exact h06_edge.trans (r1 .h06_h02)
  | h03 mu => exact h06_edge.trans (graphReachable_h06_h03 hm₂)
  | h06 => exact h06_edge
  | h04 => exact h04_ok (by rw [← Heisenberg5Model.derivationDim_h04]; exact hdim) hdeg
  | h05 lam => exact h05_ok lam hm₂ hdim hdeg
  | h07 => exact h07_ok (by rw [← Heisenberg5Model.derivationDim_h07]; exact hdim) hdeg
  | h08 => rw [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h10 => rw [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => rw [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => rw [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h15 => rw [Heisenberg5Model.derivationDim_h15] at hdim; omega
  | h09 lam =>
    by_cases h1 : lam = 1
    · subst h1; rw [Heisenberg5Model.derivationDim_h09_one] at hdim; omega
    · rw [Heisenberg5Model.derivationDim_h09_of_ne h1] at hdim; omega
  | h14 lam =>
    by_cases hm1 : lam = -1
    · subst hm1
      exact h14_m1_ok (by rw [← Heisenberg5Model.derivationDim_h14_neg_one]; exact hdim) hdeg
    · rw [Heisenberg5Model.derivationDim_h14_of_ne hm1] at hdim; omega
  | h13 a b =>
    rcases h13_canonical_cases hm₂ with
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, h11'⟩ | ⟨_, rfl, h9'⟩ | ⟨rfl, _, _, h9'⟩ | ⟨_, _, _, h7⟩
    · exact h13_mm_ok hdeg
    · exact h13_11_ok (by rw [← h11']; exact hdim) hdeg
    · rw [h9'] at hdim; omega
    · rw [h9'] at hdim; omega
    · rw [h7] at hdim; omega

private lemma reach_from_h10_of_obstructions {m₁ m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (h10_edge : GraphReachable (.some m₁) (.some .h10))
    (hdim : m₁.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix m₂.toMatrix))
    (h09_ok : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH09 1)) → GraphReachable (.some m₁) (.some (.h09 1)))
    (h12_ok : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix matH12) → GraphReachable (.some m₁) (.some .h12))
    (h14_ok : DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
      (heisenbergStructOfMatrix (matH14 (-1))) → GraphReachable (.some m₁) (.some (.h14 (-1))))
    (h13_ok : ∀ a b : ℂ, (Heisenberg5Model.h13 a b).IsCanonical →
      m₁.derivationDim < (Heisenberg5Model.h13 a b).derivationDim →
      DegeneratesTo (heisenbergStructOfMatrix m₁.toMatrix)
        (heisenbergStructOfMatrix (matH13 a b)) → GraphReachable (.some m₁) (.some (.h13 a b))) :
    GraphReachable (.some m₁) (.some m₂) := by
  have hb := Heisenberg5Model.derivationDim_bounds m₁
  cases m₂ with
  | h01 => exact h10_edge.trans graphReachable_h10_h01
  | h02 => exact h10_edge.trans (graphReachable_h10_h06.trans (r1 .h06_h02))
  | h03 mu => exact h10_edge.trans (graphReachable_h10_h06.trans (graphReachable_h06_h03 hm₂))
  | h04 => exact h10_edge.trans (r1 .h10_h04)
  | h05 mu => exact h10_edge.trans (graphReachable_h10_h05 hm₂)
  | h06 => exact h10_edge.trans graphReachable_h10_h06
  | h07 => exact h10_edge.trans (r1 .h10_h07)
  | h10 => exact h10_edge
  | h08 => rw [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h11 => rw [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h15 => rw [Heisenberg5Model.derivationDim_h15] at hdim; omega
  | h09 lam =>
    by_cases h1 : lam = 1
    · subst h1; exact h09_ok hdeg
    · rw [Heisenberg5Model.derivationDim_h09_of_ne h1] at hdim; omega
  | h12 => exact h12_ok hdeg
  | h14 lam =>
    by_cases hm1 : lam = -1
    · subst hm1; exact h14_ok hdeg
    · rw [Heisenberg5Model.derivationDim_h14_of_ne hm1] at hdim; omega
  | h13 a b => exact h13_ok a b hm₂ hdim hdeg

/-! ### Per-Model Completeness Cases ($\mathfrak{H}_{02}$–$\mathfrak{H}_{15}$) -/

private lemma reach_of_deg_h02 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h02.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH02)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h02) (.some m₂) :=
  reach_from_dim_ge_11 hm₂ (by simp) hdim hdeg (fun _ ↦ graphReachable_h02_h01)
    (fun hd _ ↦ by simp at hd)
    (fun mu _ hd _ ↦ by
      by_cases hmu : mu = -1
      · subst hmu; exact r1 .h02_h03_neg_one
      · simp [hmu] at hd)
    (fun hd _ ↦ by simp at hd) (fun hd _ ↦ by simp at hd)
    (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h02 rk_1_h13_mm (by decide)))

private lemma reach_of_deg_h03 {lam : ℂ} (hm₁ : inClosedUnitHalfDisk lam) {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical) (hdim : (Heisenberg5Model.h03 lam).derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix (matH03 lam))
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some (.h03 lam)) (.some m₂) := by
  by_cases hl : lam = -1
  · subst hl
    refine reach_from_dim_ge_11 hm₂ (by simp) hdim hdeg
      (fun h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h03_neg_one
        pencilMat_rank_neg_one_h01 (by decide)))
      (fun hd _ ↦ by simp at hd)
      (fun mu _ hd _ ↦ by by_cases hmu : mu = -1 <;> simp [hmu] at hd)
      (fun hd _ ↦ by simp at hd) (fun hd _ ↦ by simp at hd) (fun hd _ ↦ by simp at hd)
  · refine reach_from_dim_ge_11 hm₂ (by simp [hl]) hdim hdeg
      (fun _ ↦ r1 (.h03_h01 hm₁ hl)) (fun hd _ ↦ by simp [hl] at hd)
      (fun mu _ hd h ↦ by
        by_cases hmu : mu = -1
        · subst hmu; exact absurd h (not_degeneratesTo_h03_h03_neg_one hl)
        · simp [hl, hmu] at hd)
      (fun hd _ ↦ by simp [hl] at hd) (fun hd _ ↦ by simp [hl] at hd)
      (fun _ h ↦ by
        have hrk : ((matH03 lam)ᵀ - (1 : ℂ) • matH03 lam).rank ≤ 2 := by
          by_cases h1 : lam = 1
          · subst h1; rw [pencilMat_rank_one_h03_one]; exact Nat.zero_le 2
          · rw [pencilMat_rank_one_h03_of_ne h1]
        exact absurd h (not_degeneratesTo_of_pencilMat_rank_lt 1 (by
          change ((matH03 lam)ᵀ - (1 : ℂ) • matH03 lam).rank <
            ((matH13 (-1) (-1))ᵀ - (1 : ℂ) • matH13 (-1) (-1)).rank
          rw [rk_1_h13_mm]; omega)))

private lemma reach_of_deg_h04 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h04.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH04)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h04) (.some m₂) :=
  reach_from_h06_of_obstructions hm₂ (by simp) (r1 .h04_h06) hdim hdeg
    (fun hd _ ↦ by simp at hd)
    (fun lam _ hd h ↦ by
      by_cases h1 : lam = 1
      · subst h1; exact absurd h (not_deg_neg1 pencilMat_rank_neg_one_h04
          (pencilMat_rank_neg_one_h05_of_ne one_ne_neg_one_c) (by decide))
      · by_cases hm1 : lam = -1
        · subst hm1; exact r1 .h04_h05_neg_one
        · simp [h1, hm1] at hd)
    (fun hd _ ↦ by simp at hd)
    (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h04 rk_m1_h13_11 (by decide)))
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h04 rk_1_h13_mm (by decide)))
    (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h04 rk_1_h14_m1 (by decide)))

private lemma reach_of_deg_h05 {lam : ℂ} (hm₁ : inClosedUnitHalfDisk lam) {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical) (hdim : (Heisenberg5Model.h05 lam).derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix (matH05 lam))
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some (.h05 lam)) (.some m₂) := by
  by_cases h1 : lam = 1
  · subst h1
    refine reach_from_dim_ge_11 hm₂ (by simp [one_ne_neg_one_c]) hdim hdeg
      (fun _ ↦ graphReachable_h05_h01 hm₁)
      (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h05_one pencilMat_rank_one_h02
        (by decide)))
      (fun mu _ _ h ↦ by
        by_cases hmu : mu = 1
        · subst hmu; exact r1 .h05_one_h03_one
        · exact absurd h (not_deg_one pencilMat_rank_one_h05_one
            (pencilMat_rank_one_h03_of_ne hmu) (by decide)))
      (fun hd _ ↦ by simp [one_ne_neg_one_c] at hd)
      (fun hd _ ↦ by simp [one_ne_neg_one_c] at hd)
      (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h05_one rk_1_h13_mm (by decide)))
  · by_cases hm1 : lam = -1
    · subst hm1
      refine reach_from_dim_ge_11 hm₂ (by simp [neg_one_ne_one_c]) hdim hdeg
        (fun _ ↦ graphReachable_h05_h01 hm₁) (fun _ _ ↦ r1 .h05_neg_one_h02)
        (fun mu _ _ h ↦ by
          by_cases hmu : mu = -1
          · subst hmu; exact (r1 .h05_neg_one_h02).trans (r1 .h02_h03_neg_one)
          · exact absurd h (not_deg_neg1 pencilMat_rank_neg_one_h05_neg_one
              (pencilMat_rank_neg_one_h03_of_ne hmu) (by decide)))
        (fun hd _ ↦ by simp [neg_one_ne_one_c] at hd)
        (fun hd _ ↦ by simp [neg_one_ne_one_c] at hd)
        (fun _ h ↦ absurd h (not_deg_one (pencilMat_rank_one_h05_of_ne neg_one_ne_one_c)
          rk_1_h13_mm (by decide)))
    · refine reach_from_h06_of_obstructions hm₂ (by simp [h1, hm1]) (r1 (.h05_h06 hm₁ h1 hm1))
        hdim hdeg (fun hd _ ↦ by simp [h1, hm1] at hd)
        (fun mu hmu _ h ↦ by
          by_cases hne : mu = lam
          · subst hne; exact Relation.ReflTransGen.refl
          · exact absurd h (not_degeneratesTo_h05_h05_of_ne hm₁ hmu h1 hne))
        (fun hd _ ↦ by simp [h1, hm1] at hd)
        (fun _ h ↦ absurd h (not_deg_neg1 (pencilMat_rank_neg_one_h05_of_ne hm1)
          rk_m1_h13_11 (by decide)))
        (fun h ↦ absurd h (not_deg_one (pencilMat_rank_one_h05_of_ne h1) rk_1_h13_mm (by decide)))
        (fun _ h ↦ absurd h (not_deg_one (pencilMat_rank_one_h05_of_ne h1)
          rk_1_h14_m1 (by decide)))

private lemma reach_of_deg_h06 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h06.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH06)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h06) (.some m₂) :=
  reach_from_dim_ge_11 hm₂ (by simp) hdim hdeg (fun _ ↦ graphReachable_h06_h01)
    (fun _ _ ↦ r1 .h06_h02) (fun mu hmu _ _ ↦ graphReachable_h06_h03 hmu)
    (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h06
      (pencilMat_rank_neg_one_h05_of_ne one_ne_neg_one_c) (by decide)))
    (fun _ h ↦ absurd h (not_deg_rank0 rank_matH06 (rank_matH05_of_ne neg_one_ne_zero_c)
      (by decide)))
    (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h06 rk_1_h13_mm (by decide)))

private lemma reach_of_deg_h07 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h07.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH07)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h07) (.some m₂) :=
  reach_from_h06_of_obstructions hm₂ (by simp) (r1 .h07_h06) hdim hdeg
    (fun hd _ ↦ by simp at hd)
    (fun lam _ hd h ↦ by
      by_cases h1 : lam = 1
      · subst h1; exact r1 .h07_h05_one
      · by_cases hm1 : lam = -1
        · subst hm1
          exact absurd ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
            not_congruenceDegeneratesTo_h07_h05_neg_one
        · simp [h1, hm1] at hd)
    (fun hd _ ↦ by simp at hd)
    (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h07 rk_m1_h13_11 (by decide)))
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h07 rk_1_h13_mm (by decide)))
    (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h07 rk_1_h14_m1 (by decide)))

private lemma reach_of_deg_h08 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h08.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH08)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h08) (.some m₂) :=
  reach_from_h10_of_obstructions hm₂ (r1 .h08_h10) hdim hdeg
    (fun h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h08 rk_m1_h09_1 (by decide)))
    (fun _ ↦ r1 .h08_h12) (fun _ ↦ (r1 .h08_h12).trans (r1 .h12_h14_neg_one))
    (fun a b hab hd h ↦ by
      rcases h13_canonical_cases hab with
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨ha, rfl, _⟩ | ⟨rfl, ha, _, _⟩ | ⟨_, _, _, h7⟩
      · exact (r1 .h08_h12).trans ((r1 .h12_h14_neg_one).trans
          (r1 .h14_neg_one_h13_neg_one_neg_one))
      · exact absurd h (not_congruenceDegeneratesTo_h08_h13_diag inClosedUnitHalfDisk_one
          one_ne_neg_one_c ∘ (degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp)
      · exact absurd h (not_congruenceDegeneratesTo_h08_h13_neg_one
          (Heisenberg5Model.isCanonical_h13 a (-1) |>.mp hab).1 ha ∘
            (degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp)
      · exact absurd h (not_congruenceDegeneratesTo_h08_h13_diag
          (Heisenberg5Model.isCanonical_h13 a a |>.mp hab).1 ha ∘
            (degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp)
      · rw [Heisenberg5Model.derivationDim_h08, h7] at hd; omega)

private lemma reach_of_deg_h09 {lam : ℂ} (hm₁ : (Heisenberg5Model.h09 lam).IsCanonical)
    {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h09 lam).derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix (matH09 lam))
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some (.h09 lam)) (.some m₂) := by
  rw [Heisenberg5Model.isCanonical_h09] at hm₁
  by_cases h1 : lam = 1
  · subst h1
    refine reach_from_h06_of_obstructions hm₂ (by simp)
      ((r1 .h09_one_h07).trans (r1 .h07_h06)) hdim hdeg
      (fun _ h ↦ absurd ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
        not_congruenceDegeneratesTo_h09_one_h04)
      (fun mu _ _ h ↦ by
        by_cases hmu : mu = 1
        · subst hmu; exact (r1 .h09_one_h07).trans (r1 .h07_h05_one)
        · exact absurd ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
            (not_congruenceDegeneratesTo_h09_one_h05 hmu))
      (fun _ _ ↦ r1 .h09_one_h07) (fun _ _ ↦ r1 .h09_one_h13_one_one)
      (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h09_one rk_1_h13_mm (by decide)))
      (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h09_one rk_1_h14_m1 (by decide)))
  · refine reach_from_h10_of_obstructions hm₂ (r1 (.h09_h10 hm₁.1 hm₁.2.1 hm₁.2.2 h1)) hdim hdeg
      (fun h ↦ absurd h (not_degeneratesTo_h09_h09_one h1))
      (fun h ↦ absurd h (not_deg_borel_h12 hm₁.1 hm₁.1 (exists_gl_matH09_mem_pencilPairSet lam)
        (Or.inl hm₁.2.1)))
      (fun h ↦ absurd h (not_deg_borel_h14_neg1 hm₁.1 hm₁.1 (exists_gl_matH09_mem_pencilPairSet lam)
        (Or.inl hm₁.2.1)))
      (fun a b hab _ h ↦ by
        have hcan := (Heisenberg5Model.isCanonical_h13 a b).mp hab
        obtain ⟨rfl, rfl⟩ := eq_of_congruenceDegeneratesTo_h09_h13 hm₁.1 hcan.1 hcan.2.1
          ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
        exact r1 (.h09_h13_diag hm₁.1 hm₁.2.1 hm₁.2.2 h1))

private lemma reach_of_deg_h10 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h10.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH10)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h10) (.some m₂) :=
  reach_from_h10_of_obstructions hm₂ Relation.ReflTransGen.refl hdim hdeg
    (fun h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h10 rk_m1_h09_1 (by decide)))
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h10 pencilMat_rank_one_h12 (by decide)))
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h10 rk_1_h14_m1 (by decide)))
    (fun a b hab hd h ↦ by
      rcases h13_canonical_cases hab with
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨ha, rfl, _⟩ | ⟨rfl, _, ha1, _⟩ | ⟨_, _, _, h7⟩
      · exact absurd h (not_deg_one pencilMat_rank_one_h10 rk_1_h13_mm (by decide))
      · exact absurd h (not_deg_neg1 pencilMat_rank_neg_one_h10 rk_m1_h13_11 (by decide))
      · by_cases ha1 : a = 1
        · subst ha1; exact absurd h (not_deg_rank0 rank_matH10
            (rank_matH13_of_ne one_ne_zero neg_one_ne_zero_c) (by decide))
        · exact absurd h (not_deg_one pencilMat_rank_one_h10
            (pencilMat_rank_one_h13_of_ne ha1 neg_one_ne_one_c) (by decide))
      · exact absurd h (not_deg_one pencilMat_rank_one_h10
          (pencilMat_rank_one_h13_of_ne ha1 ha1) (by decide))
      · rw [Heisenberg5Model.derivationDim_h10, h7] at hd; omega)

private lemma reach_of_deg_h11 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h11.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH11)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h11) (.some m₂) :=
  reach_from_h10_of_obstructions hm₂ (r1 .h11_h10) hdim hdeg (fun _ ↦ r1 .h11_h09_one)
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h11 pencilMat_rank_one_h12 (by decide)))
    (fun h ↦ absurd h (not_deg_one pencilMat_rank_one_h11 rk_1_h14_m1 (by decide)))
    (fun a b hab _ h ↦ by
      have hcan := (Heisenberg5Model.isCanonical_h13 a b).mp hab
      obtain ⟨rfl, rfl⟩ := eq_one_of_congruenceDegeneratesTo_h11_h13 hcan.1 hcan.2.1
        ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
      exact (r1 .h11_h09_one).trans (r1 .h09_one_h13_one_one))

private lemma reach_of_deg_h12 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h12.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH12)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h12) (.some m₂) :=
  reach_from_h06_of_obstructions hm₂ (by simp)
    ((r1 .h12_h04).trans (r1 .h04_h06)) hdim hdeg (fun _ _ ↦ r1 .h12_h04)
    (fun mu _ _ h ↦ by
      by_cases hmu : mu = -1
      · subst hmu; exact (r1 .h12_h04).trans (r1 .h04_h05_neg_one)
      · exact absurd h (not_degeneratesTo_h12_h05 hmu))
    (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h12 pencilMat_rank_neg_one_h07
      (by decide)))
    (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h12 rk_m1_h13_11 (by decide)))
    (fun _ ↦ (r1 .h12_h14_neg_one).trans (r1 .h14_neg_one_h13_neg_one_neg_one))
    (fun _ _ ↦ r1 .h12_h14_neg_one)

private lemma reach_of_deg_h13 {lam mu : ℂ} (hm₁ : (Heisenberg5Model.h13 lam mu).IsCanonical)
    {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h13 lam mu).derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix (matH13 lam mu))
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some (.h13 lam mu)) (.some m₂) := by
  rcases h13_canonical_cases hm₁ with
    ⟨rfl, rfl, h15⟩ | ⟨rfl, rfl, h11'⟩ | ⟨hl, rfl, h9⟩ | ⟨rfl, hl, h1, h9⟩ | ⟨hl, hm, hne, _⟩
  · refine reach_from_dim_ge_11 hm₂ (by rw [h15]; decide) hdim hdeg
      (fun h ↦ absurd h not_degeneratesTo_h13_neg_one_neg_one_h01) (fun hd _ ↦ by simp at hd)
      (fun nu _ hd _ ↦ by
        by_cases hnu : nu = -1
        · subst hnu; exact r1 .h13_neg_one_neg_one_h03_neg_one
        · simp [hnu] at hd)
      (fun hd _ ↦ by simp at hd) (fun hd _ ↦ by simp at hd) (fun hd _ ↦ by simp at hd)
  · refine reach_from_dim_ge_11 hm₂ (by rw [h11']) hdim hdeg
      (fun _ ↦ graphReachable_h13_one_one_h01)
      (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h13_one_one pencilMat_rank_one_h02
        (by decide)))
      (fun nu _ _ h ↦ by
        by_cases hnu : nu = 1
        · subst hnu; exact (r1 .h13_one_one_h05_one).trans (r1 .h05_one_h03_one)
        · exact absurd h (not_degeneratesTo_h13_one_one_h03 hnu))
      (fun _ _ ↦ r1 .h13_one_one_h05_one)
      (fun _ h ↦ absurd h (not_degeneratesTo_h13_one_one_h05 neg_one_ne_one_c))
      (fun _ h ↦ absurd h (not_deg_one pencilMat_rank_one_h13_one_one rk_1_h13_mm (by decide)))
  · have hm_d := (Heisenberg5Model.isCanonical_h13 lam (-1)).mp hm₁
    refine reach_from_h06_of_obstructions hm₂ (by rw [h9])
      ((r1 (.h13_neg_one_right_h04 hm_d.1 hl)).trans (r1 .h04_h06)) hdim hdeg
      (fun _ _ ↦ r1 (.h13_neg_one_right_h04 hm_d.1 hl))
      (fun nu _ _ h ↦ by
        by_cases hnu : nu = -1
        · subst hnu; exact (r1 (.h13_neg_one_right_h04 hm_d.1 hl)).trans (r1 .h04_h05_neg_one)
        · exact absurd h (not_degeneratesTo_h13_neg_one_right_h05 hnu))
      (fun _ h ↦ absurd h (not_deg_neg1 (pencilMat_rank_neg_one_h13_right_neg_one hl)
        pencilMat_rank_neg_one_h07 (by decide)))
      (fun _ h ↦ absurd h (not_deg_neg1 (pencilMat_rank_neg_one_h13_right_neg_one hl)
        rk_m1_h13_11 (by decide)))
      (fun h ↦ absurd h (not_degeneratesTo_h13_neg_one_right_h13_neg_one_neg_one hl))
      (fun _ h ↦ absurd h (not_degeneratesTo_of_pencilMat_rank_lt lam
        (lt_of_le_of_lt (pencilMat_rank_matH13_left_self_le lam (-1))
          (by rw [pencilMat_rank_matH14_neg_one hl]; norm_num))))
  · have hm_d := (Heisenberg5Model.isCanonical_h13 lam lam).mp hm₁
    refine reach_from_h06_of_obstructions hm₂ (by rw [h9])
      ((r1 (.h13_diag_h05 hm_d.1 hl h1)).trans (r1 (.h05_h06 hm_d.1 h1 hl))) hdim hdeg
      (fun _ h ↦ absurd h (not_degeneratesTo_h13_diag_h04 hl))
      (fun nu hnu _ h ↦ by
        by_cases hne : nu = lam
        · subst hne; exact r1 (.h13_diag_h05 hm_d.1 hl h1)
        · exact absurd h (not_degeneratesTo_h13_diag_h05 hm_d.1 hnu h1 hne))
      (fun _ h ↦ absurd h (not_degeneratesTo_h13_diag_h07 h1))
      (fun _ h ↦ absurd h (not_degeneratesTo_h13_diag_h13_one_one h1))
      (fun h ↦ absurd h (not_degeneratesTo_h13_diag_h13_neg_one_neg_one hl))
      (fun _ h ↦ absurd h (not_degeneratesTo_of_pencilMat_rank_lt lam
        (lt_of_le_of_lt (pencilMat_rank_matH13_diag_self_le lam)
          (by rw [pencilMat_rank_matH14_neg_one hl]; norm_num))))
  · have hm_d := (Heisenberg5Model.isCanonical_h13 lam mu).mp hm₁
    have h1_disj : lam ≠ 1 ∨ mu ≠ 1 := by_contra fun h ↦ by
      push Not at h; exact hne (h.2.trans h.1.symm)
    refine reach_from_h10_of_obstructions hm₂
      (r1 (.h13_generic_h10 hm_d.1 hm_d.2.1 hm_d.2.2 hl hm hne)) hdim hdeg
      (fun h ↦ absurd h (not_deg_borel_h09_one hm_d.1 hm_d.2.1
        (exists_gl_matH13_mem_pencilPairSet lam mu) h1_disj))
      (fun h ↦ absurd h (not_deg_borel_h12 hm_d.1 hm_d.2.1
        (exists_gl_matH13_mem_pencilPairSet lam mu) (Or.inl hl)))
      (fun h ↦ absurd h (not_deg_borel_h14_neg1 hm_d.1 hm_d.2.1
        (exists_gl_matH13_mem_pencilPairSet lam mu) (Or.inl hl)))
      (fun a b hab hd h ↦ by
        have hcan := (Heisenberg5Model.isCanonical_h13 a b).mp hab
        rcases not_congruenceDegeneratesTo_h13_generic_h13 hm_d.1 hm_d.2.1 hcan.1 hcan.2.1
          ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Heisenberg5Model.derivationDim_h13, thetaParam_generic hl hm hne] at hd
          omega
        · exact absurd (eq_of_inRightHalfPlane_sub_and_symm hm_d.2.2 hcan.2.2).symm hne)

private lemma reach_of_deg_h14 {lam : ℂ} (hm₁ : inClosedUnitHalfDisk lam) {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical) (hdim : (Heisenberg5Model.h14 lam).derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix (matH14 lam))
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some (.h14 lam)) (.some m₂) := by
  by_cases hl : lam = -1
  · subst hl
    refine reach_from_dim_ge_11 hm₂ (by simp) hdim hdeg
      (fun _ ↦ graphReachable_h14_neg_one_h02.trans graphReachable_h02_h01)
      (fun _ _ ↦ graphReachable_h14_neg_one_h02)
      (fun mu _ _ h ↦ by
        by_cases hmu : mu = -1
        · subst hmu; exact graphReachable_h14_neg_one_h03_neg_one
        · exact absurd h (not_degeneratesTo_h14_neg_one_h03 hmu))
      (fun _ h ↦ absurd h (not_deg_neg1 pencilMat_rank_neg_one_h14_neg_one
        (pencilMat_rank_neg_one_h05_of_ne one_ne_neg_one_c) (by decide)))
      (fun _ _ ↦ r1 .h14_neg_one_h05_neg_one)
      (fun _ _ ↦ r1 .h14_neg_one_h13_neg_one_neg_one)
  · refine reach_from_h10_of_obstructions hm₂ (r1 (.h14_h10 hm₁ hl)) hdim hdeg
      (fun h ↦ absurd h (not_deg_neg1 (pencilMat_rank_neg_one_h14_of_ne hl) rk_m1_h09_1
        (by decide)))
      (fun h ↦ absurd h (not_deg_borel_h12 hm₁ inClosedUnitHalfDisk_neg_one
        (exists_gl_matH14_mem_pencilPairSet lam) (Or.inl hl)))
      (fun h ↦ absurd h (not_degeneratesTo_h14_h14_neg_one hl))
      (fun a b hab _ h ↦ by
        have hcan := (Heisenberg5Model.isCanonical_h13 a b).mp hab
        obtain ⟨rfl, rfl⟩ := eq_of_congruenceDegeneratesTo_h14_h13_canonical hm₁ hl hcan.1
          hcan.2.1 hcan.2.2 ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
        exact r1 (.h14_h13_neg_one_right hm₁ hl))

private lemma reach_of_deg_h15 {m₂ : Heisenberg5Model} (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h15.derivationDim < m₂.derivationDim)
    (hdeg : DegeneratesTo (heisenbergStructOfMatrix matH15)
      (heisenbergStructOfMatrix m₂.toMatrix)) :
    GraphReachable (.some .h15) (.some m₂) :=
  reach_from_h10_of_obstructions hm₂ (r1 .h15_h10) hdim hdeg
    (fun h ↦ absurd h (not_deg_rank0 rank_matH15 (rank_matH09_of_ne one_ne_zero) (by decide)))
    (fun h ↦ absurd h (not_deg_borel_h12 inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
      exists_gl_matH15_mem_pencilPairSet (Or.inl (by norm_num))))
    (fun h ↦ absurd h (not_deg_borel_h14_neg1 inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
      exists_gl_matH15_mem_pencilPairSet (Or.inl (by norm_num))))
    (fun a b hab _ h ↦ by
      have hcan := (Heisenberg5Model.isCanonical_h13 a b).mp hab
      obtain ⟨rfl, rfl⟩ := eq_zero_of_congruenceDegeneratesTo_h15_h13 hcan.1 hcan.2.1
        ((degeneratesTo_heisenbergStructOfMatrix_iff _ _).mp h)
      exact r1 .h15_h13_zero_zero)

/-- Completeness of the Figure 1 degeneration graph on canonical models `Option Heisenberg5Model`.
-/
theorem graphReachable_of_degeneratesTo {u v : Option Heisenberg5Model} (hu : modelIsCanonical u)
    (hv : modelIsCanonical v) (hdeg : DegeneratesTo (modelStruct u) (modelStruct v)) :
    GraphReachable u v := by
  rcases u with _ | m₁
  · rcases v with _ | m₂
    · exact Relation.ReflTransGen.refl
    · simp only [modelStruct_none, modelStruct_some, zero_degeneratesTo_iff] at hdeg
      exact absurd (heisenbergStructOfMatrix_injective
        (hdeg.trans (heisenbergStructOfMatrix_zero 4).symm)) m₂.toMatrix_ne_zero
  · rcases v with _ | m₂
    · exact graphReachable_none_of_isCanonical hu
    · by_cases heq : m₁ = m₂
      · subst heq; exact Relation.ReflTransGen.refl
      · have hniso : ¬ Isomorphic (modelStruct (.some m₁)) (modelStruct (.some m₂)) :=
          fun h ↦ heq ((isomorphic_model_iff hu hv).mp h)
        have hdim : m₁.derivationDim < m₂.derivationDim := by
          rw [← finrank_derivationLieAlgebra_model hu, ← finrank_derivationLieAlgebra_model hv]
          exact finrank_derivationLieAlgebra_lt_of_mem_zariskiClosure_orbit hdeg hniso
        cases m₁ with
        | h01 =>
          have hb := Heisenberg5Model.derivationDim_bounds m₂
          rw [Heisenberg5Model.derivationDim_h01] at hdim; omega
        | h02 => exact reach_of_deg_h02 hv hdim hdeg
        | h03 lam => exact reach_of_deg_h03 hu hv hdim hdeg
        | h04 => exact reach_of_deg_h04 hv hdim hdeg
        | h05 lam => exact reach_of_deg_h05 hu hv hdim hdeg
        | h06 => exact reach_of_deg_h06 hv hdim hdeg
        | h07 => exact reach_of_deg_h07 hv hdim hdeg
        | h08 => exact reach_of_deg_h08 hv hdim hdeg
        | h09 lam => exact reach_of_deg_h09 hu hv hdim hdeg
        | h10 => exact reach_of_deg_h10 hv hdim hdeg
        | h11 => exact reach_of_deg_h11 hv hdim hdeg
        | h12 => exact reach_of_deg_h12 hv hdim hdeg
        | h13 lam mu => exact reach_of_deg_h13 hu hv hdim hdeg
        | h14 lam => exact reach_of_deg_h14 hu hv hdim hdeg
        | h15 => exact reach_of_deg_h15 hv hdim hdeg

end Completeness

end Papers.arxiv_2406_07557
