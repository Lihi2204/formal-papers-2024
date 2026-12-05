module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Sophie Hume, "New results
   on non-disjoint and classical strong external difference families", arXiv:2403.16284v1,
   https://arxiv.org/abs/2403.16284v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16284.Structural

/-!
# Section 6: New Families of Classical SEDFs and GSEDFs

This file formalizes Section 6 (`main.tex:855-964`) of Huczynska and Hume (`arXiv:2403.16284`):

- `thm_classical_gsedf` (`\label{GSEDF}`, `main.tex:864-935`): for positive naturals
  `h₁, h₂, h₃, h₄`, the explicit sets `A` and `B` form a classical
  `(h₁ * h₂ * h₃ * h₄ + 1, 2; h₁ * h₃, h₂ * h₄; 1, 1)`-GSEDF in `ZMod (h₁ * h₂ * h₃ * h₄ + 1)`,
  proved via the mixed-radix bijection `(Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁) ≃ {δ // δ ≠ 0}`.
- `thm_classical_gsedf_seqCrossCorr`: sequence cross-correlation reformulation (`0` at `δ = 0` and
  `1` at all `δ ≠ 0`).
- `thm_classical_gsedf_luNiuCao_sets` and `thm_classical_gsedf_luNiuCao` (`main.tex:939-944`):
  specialization `h₁ = k₁, h₂ = k₂, h₃ = 1, h₄ = 1` recovering the Lu–Niu–Cao
  `(k₁ * k₂ + 1, 2; k₁, k₂; 1, 1)`-GSEDF.
- `thm_classical_sedf_hucJefNep_sets` and `thm_classical_sedf_hucJefNep` (`main.tex:949-954`):
  specialization `h₁ = a, h₂ = 2, h₃ = 2, h₄ = a` with explicit set equalities recovering the
  Huczynska–Jefferson–Nepšinská `(4 * a ^ 2 + 1, 2, 2 * a, 1)`-SEDF.
- `cor_classical_sedf` (`\label{SEDF}`, `main.tex:959-961`): general balanced specialization
  `h₁ * h₃ = h₂ * h₄` yielding a classical `((h₁ * h₃) ^ 2 + 1, 2, h₁ * h₃, 1)`-SEDF.
-/

namespace Papers.arxiv_2403_16284

open Finset

section PrivateHelpers

private lemma finTwo_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private abbrev natA (h₁ h₂ i α : ℕ) : ℕ :=
  i * h₁ * h₂ + α

private abbrev natB (h₁ h₂ h₃ j β : ℕ) : ℕ :=
  j * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁

private lemma natA_lt_natB {h₁ h₂ h₃ i α j β : ℕ}
    (hi : i < h₃) (hα : α < h₁) (hβ : 1 ≤ β) :
    natA h₁ h₂ i α < natB h₁ h₂ h₃ j β := by
  have hi_le : i * (h₁ * h₂) ≤ (h₃ - 1) * (h₁ * h₂) :=
    Nat.mul_le_mul_right (h₁ * h₂) (Nat.le_pred_of_lt hi)
  have hβ_le : h₁ ≤ β * h₁ := Nat.le_mul_of_pos_left h₁ hβ
  have hA : natA h₁ h₂ i α = i * (h₁ * h₂) + α := by dsimp [natA]; ring
  have hB : natB h₁ h₂ h₃ j β = j * h₁ * h₂ * h₃ + (h₃ - 1) * (h₁ * h₂) + β * h₁ := by
    dsimp [natB]; ring
  omega

private lemma natB_lt {h₁ h₂ h₃ h₄ j β : ℕ}
    (hh₃ : 1 ≤ h₃) (hj : j < h₄) (hβ : β ≤ h₂) :
    natB h₁ h₂ h₃ j β < h₁ * h₂ * h₃ * h₄ + 1 := by
  have h1 : β * h₁ ≤ h₂ * h₁ := Nat.mul_le_mul_right h₁ hβ
  have h2 : h₁ * h₂ * (h₃ - 1) + h₂ * h₁ = h₁ * h₂ * h₃ := by
    calc h₁ * h₂ * (h₃ - 1) + h₂ * h₁
        = h₁ * h₂ * (h₃ - 1) + h₁ * h₂ * 1 := by ring
      _ = h₁ * h₂ * ((h₃ - 1) + 1) := by rw [← Nat.mul_add]
      _ = h₁ * h₂ * h₃ := by rw [Nat.sub_add_cancel hh₃]
  have h3 : j * (h₁ * h₂ * h₃) + h₁ * h₂ * h₃ ≤ h₄ * (h₁ * h₂ * h₃) := by
    have := Nat.mul_le_mul_right (h₁ * h₂ * h₃) hj
    simpa [Nat.succ_mul] using this
  have hB : natB h₁ h₂ h₃ j β = j * (h₁ * h₂ * h₃) + h₁ * h₂ * (h₃ - 1) + β * h₁ := by
    dsimp [natB]; ring
  have hrhs : h₄ * (h₁ * h₂ * h₃) = h₁ * h₂ * h₃ * h₄ := by ring
  omega

private lemma natA_lt {h₁ h₂ h₃ h₄ i α : ℕ}
    (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄)
    (hi : i < h₃) (hα : α < h₁) :
    natA h₁ h₂ i α < h₁ * h₂ * h₃ * h₄ + 1 :=
  lt_trans (natA_lt_natB hi hα (by omega : 1 ≤ 1)) (natB_lt hh₃ hh₄ hh₂)

private lemma natCast_zmod_inj {v x y : ℕ} (hx : x < v) (hy : y < v)
    (heq : ((x : ℕ) : ZMod v) = ((y : ℕ) : ZMod v)) : x = y := by
  have hz := congrArg ZMod.val heq
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hz

private lemma natA_inj {h₁ h₂ i₁ α₁ i₂ α₂ : ℕ}
    (hh₂ : 1 ≤ h₂) (hα₁ : α₁ < h₁) (hα₂ : α₂ < h₁)
    (heq : natA h₁ h₂ i₁ α₁ = natA h₁ h₂ i₂ α₂) :
    i₁ = i₂ ∧ α₁ = α₂ := by
  have hM : 0 < h₁ * h₂ := Nat.mul_pos (by omega) hh₂
  have hα₁' : α₁ < h₁ * h₂ := lt_of_lt_of_le hα₁ (Nat.le_mul_of_pos_right h₁ hh₂)
  have hα₂' : α₂ < h₁ * h₂ := lt_of_lt_of_le hα₂ (Nat.le_mul_of_pos_right h₁ hh₂)
  have heq' : (h₁ * h₂) * i₁ + α₁ = (h₁ * h₂) * i₂ + α₂ := by
    dsimp [natA] at heq
    linear_combination heq
  have hdiv : ((h₁ * h₂) * i₁ + α₁) / (h₁ * h₂) = ((h₁ * h₂) * i₂ + α₂) / (h₁ * h₂) :=
    congrArg (· / (h₁ * h₂)) heq'
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt hα₁',
    Nat.div_eq_of_lt hα₂', add_zero, add_zero] at hdiv
  refine ⟨hdiv, ?_⟩
  subst hdiv
  omega

private lemma natB_inj {h₁ h₂ h₃ j₁ β₁ j₂ β₂ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₃ : 1 ≤ h₃) (hβ₁_ge : 1 ≤ β₁) (hβ₁_le : β₁ ≤ h₂)
    (hβ₂_ge : 1 ≤ β₂) (hβ₂_le : β₂ ≤ h₂)
    (heq : natB h₁ h₂ h₃ j₁ β₁ = natB h₁ h₂ h₃ j₂ β₂) :
    j₁ = j₂ ∧ β₁ = β₂ := by
  have hh₂ : 1 ≤ h₂ := le_trans hβ₁_ge hβ₁_le
  have hM : 0 < h₁ * h₂ * h₃ := Nat.mul_pos (Nat.mul_pos hh₁ hh₂) hh₃
  let r₁ := h₁ * h₂ * (h₃ - 1) + (β₁ - 1) * h₁
  let r₂ := h₁ * h₂ * (h₃ - 1) + (β₂ - 1) * h₁
  have hr₁_lt : r₁ < h₁ * h₂ * h₃ := by
    have hb : (β₁ - 1) * h₁ ≤ (h₂ - 1) * h₁ :=
      Nat.mul_le_mul_right h₁ (Nat.sub_le_sub_right hβ₁_le 1)
    have hsum : h₁ * h₂ * (h₃ - 1) + (h₂ - 1) * h₁ + h₁ = h₁ * h₂ * h₃ := by
      zify [hh₁, hh₂, hh₃]; ring
    omega
  have hr₂_lt : r₂ < h₁ * h₂ * h₃ := by
    have hb : (β₂ - 1) * h₁ ≤ (h₂ - 1) * h₁ :=
      Nat.mul_le_mul_right h₁ (Nat.sub_le_sub_right hβ₂_le 1)
    have hsum : h₁ * h₂ * (h₃ - 1) + (h₂ - 1) * h₁ + h₁ = h₁ * h₂ * h₃ := by
      zify [hh₁, hh₂, hh₃]; ring
    omega
  have hB₁ : natB h₁ h₂ h₃ j₁ β₁ = (h₁ * h₂ * h₃) * j₁ + r₁ + h₁ := by
    dsimp [natB, r₁]; zify [hβ₁_ge]; ring
  have hB₂ : natB h₁ h₂ h₃ j₂ β₂ = (h₁ * h₂ * h₃) * j₂ + r₂ + h₁ := by
    dsimp [natB, r₂]; zify [hβ₂_ge]; ring
  have hmain : (h₁ * h₂ * h₃) * j₁ + r₁ = (h₁ * h₂ * h₃) * j₂ + r₂ := by omega
  have hdiv : ((h₁ * h₂ * h₃) * j₁ + r₁) / (h₁ * h₂ * h₃) =
      ((h₁ * h₂ * h₃) * j₂ + r₂) / (h₁ * h₂ * h₃) := congrArg (· / (h₁ * h₂ * h₃)) hmain
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt hr₁_lt,
    Nat.div_eq_of_lt hr₂_lt, add_zero, add_zero] at hdiv
  refine ⟨hdiv, ?_⟩
  subst hdiv
  have hmul : β₁ * h₁ = β₂ * h₁ := by
    dsimp [natB] at heq
    omega
  exact Nat.eq_of_mul_eq_mul_right hh₁ hmul

private abbrev classicalA (h₁ h₂ h₃ h₄ : ℕ) : Finset (ZMod (h₁ * h₂ * h₃ * h₄ + 1)) :=
  (Finset.range h₃).biUnion fun i ↦
    (Finset.range h₁).image fun α ↦ ((natA h₁ h₂ i α : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))

private abbrev classicalB (h₁ h₂ h₃ h₄ : ℕ) : Finset (ZMod (h₁ * h₂ * h₃ * h₄ + 1)) :=
  (Finset.range h₄).biUnion fun j ↦
    (Finset.Icc 1 h₂).image fun β ↦ ((natB h₁ h₂ h₃ j β : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))

private lemma card_classicalA {h₁ h₂ h₃ h₄ : ℕ}
    (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    #(classicalA h₁ h₂ h₃ h₄) = h₁ * h₃ := by
  rw [classicalA, Finset.card_biUnion]
  · have hterm : ∀ i ∈ Finset.range h₃,
        #((Finset.range h₁).image fun α ↦
          ((natA h₁ h₂ i α : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))) = h₁ := by
      intro i hi
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range h₁
      · intro α₁ hα₁ α₂ hα₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hα₁ hα₂
        have hnat := natCast_zmod_inj
          (natA_lt hh₂ hh₃ hh₄ (Finset.mem_range.mp hi) hα₁)
          (natA_lt hh₂ hh₃ hh₄ (Finset.mem_range.mp hi) hα₂) heq
        exact (natA_inj hh₂ hα₁ hα₂ hnat).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro z hz₁ hz₂
    obtain ⟨α₁, hα₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨α₂, hα₂, heq⟩ := Finset.mem_image.mp hz₂
    simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    rw [Finset.mem_range] at hα₁ hα₂
    have hnat := natCast_zmod_inj (natA_lt hh₂ hh₃ hh₄ hi₂ hα₂)
      (natA_lt hh₂ hh₃ hh₄ hi₁ hα₁) heq
    exact hne (natA_inj hh₂ hα₂ hα₁ hnat).1.symm

private lemma card_classicalB {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₃ : 1 ≤ h₃) :
    #(classicalB h₁ h₂ h₃ h₄) = h₂ * h₄ := by
  rw [classicalB, Finset.card_biUnion]
  · have hterm : ∀ j ∈ Finset.range h₄,
        #((Finset.Icc 1 h₂).image fun β ↦
          ((natB h₁ h₂ h₃ j β : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))) = h₂ := by
      intro j hj
      rw [Finset.card_image_of_injOn]
      · simp
      · intro β₁ hβ₁ β₂ hβ₂ heq
        rw [Finset.coe_Icc, Set.mem_Icc] at hβ₁ hβ₂
        have hnat := natCast_zmod_inj
          (natB_lt hh₃ (Finset.mem_range.mp hj) hβ₁.2)
          (natB_lt hh₃ (Finset.mem_range.mp hj) hβ₂.2) heq
        exact (natB_inj hh₁ hh₃ hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2 hnat).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro z hz₁ hz₂
    obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨β₂, hβ₂, heq⟩ := Finset.mem_image.mp hz₂
    simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    rw [Finset.mem_Icc] at hβ₁ hβ₂
    have hnat := natCast_zmod_inj (natB_lt hh₃ hj₂ hβ₂.2) (natB_lt hh₃ hj₁ hβ₁.2) heq
    exact hne (natB_inj hh₁ hh₃ hβ₂.1 hβ₂.2 hβ₁.1 hβ₁.2 hnat).1.symm

private lemma disjoint_classicalA_classicalB {h₁ h₂ h₃ h₄ : ℕ}
    (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    Disjoint (classicalA h₁ h₂ h₃ h₄) (classicalB h₁ h₂ h₃ h₄) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  obtain ⟨i, hi, hzA'⟩ := Finset.mem_biUnion.mp hzA
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hzA'
  obtain ⟨j, hj, hzB'⟩ := Finset.mem_biUnion.mp hzB
  obtain ⟨β, hβ, heq⟩ := Finset.mem_image.mp hzB'
  rw [Finset.mem_range] at hi hj hα
  rw [Finset.mem_Icc] at hβ
  have hnat := natCast_zmod_inj (natB_lt hh₃ hj hβ.2) (natA_lt hh₂ hh₃ hh₄ hi hα) heq
  have hlt := natA_lt_natB hi hα hβ.1 (j := j) (h₂ := h₂)
  omega

private def mixedRadixVal (h₁ h₂ h₃ : ℕ) {h₄ : ℕ}
    (p : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁) : ℕ :=
  p.1.1 * (h₁ * h₂ * h₃) + p.2.1.1 * (h₁ * h₂) + p.2.2.1.1 * h₁ + p.2.2.2.1

private lemma mixedRadixVal_lt {h₁ h₂ h₃ h₄ : ℕ}
    (p : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁) :
    mixedRadixVal h₁ h₂ h₃ p < h₁ * h₂ * h₃ * h₄ := by
  have h21 : p.2.2.1.1 * h₁ + p.2.2.2.1 < h₂ * h₁ := by
    have h1 : p.2.2.1.1 * h₁ + p.2.2.2.1 < (p.2.2.1.1 + 1) * h₁ := by
      have := p.2.2.2.2
      rw [Nat.add_mul, one_mul]
      omega
    have h2 : (p.2.2.1.1 + 1) * h₁ ≤ h₂ * h₁ := Nat.mul_le_mul_right h₁ p.2.2.1.2
    exact lt_of_lt_of_le h1 h2
  have h321 : p.2.1.1 * (h₁ * h₂) + (p.2.2.1.1 * h₁ + p.2.2.2.1) < h₃ * (h₁ * h₂) := by
    have h1 : p.2.1.1 * (h₁ * h₂) + (p.2.2.1.1 * h₁ + p.2.2.2.1) <
        (p.2.1.1 + 1) * (h₁ * h₂) := by
      rw [Nat.add_mul, one_mul, mul_comm h₁ h₂] at *
      omega
    have h2 : (p.2.1.1 + 1) * (h₁ * h₂) ≤ h₃ * (h₁ * h₂) :=
      Nat.mul_le_mul_right (h₁ * h₂) p.2.1.2
    exact lt_of_lt_of_le h1 h2
  have h4321 : p.1.1 * (h₁ * h₂ * h₃) +
      (p.2.1.1 * (h₁ * h₂) + (p.2.2.1.1 * h₁ + p.2.2.2.1)) < h₄ * (h₁ * h₂ * h₃) := by
    have h1 : p.1.1 * (h₁ * h₂ * h₃) +
        (p.2.1.1 * (h₁ * h₂) + (p.2.2.1.1 * h₁ + p.2.2.2.1)) <
        (p.1.1 + 1) * (h₁ * h₂ * h₃) := by
      rw [Nat.add_mul, one_mul, mul_comm h₃ (h₁ * h₂), mul_assoc] at *
      omega
    have h2 : (p.1.1 + 1) * (h₁ * h₂ * h₃) ≤ h₄ * (h₁ * h₂ * h₃) :=
      Nat.mul_le_mul_right (h₁ * h₂ * h₃) p.1.2
    exact lt_of_lt_of_le h1 h2
  have hval : mixedRadixVal h₁ h₂ h₃ p =
      p.1.1 * (h₁ * h₂ * h₃) + (p.2.1.1 * (h₁ * h₂) + (p.2.2.1.1 * h₁ + p.2.2.2.1)) := by
    dsimp [mixedRadixVal]; ring
  have hrhs : h₄ * (h₁ * h₂ * h₃) = h₁ * h₂ * h₃ * h₄ := by ring
  omega

private lemma mixedRadixVal_inj {h₁ h₂ h₃ h₄ : ℕ} :
    Function.Injective (mixedRadixVal h₁ h₂ h₃ (h₄ := h₄)) := by
  intro p q heq
  have hh₁ : 0 < h₁ := p.2.2.2.pos
  have hh₂ : 0 < h₂ := p.2.2.1.pos
  have hh₃ : 0 < h₃ := p.2.1.pos
  have hdecomp1 : ∀ r : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁,
      mixedRadixVal h₁ h₂ h₃ r =
        h₁ * (r.1.1 * (h₂ * h₃) + r.2.1.1 * h₂ + r.2.2.1.1) + r.2.2.2.1 := fun r ↦ by
    dsimp [mixedRadixVal]; ring
  rw [hdecomp1 p, hdecomp1 q] at heq
  have hα : p.2.2.2 = q.2.2.2 := by
    have hm := congrArg (· % h₁) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2.2.2,
      Nat.mod_eq_of_lt q.2.2.2.2] at hm
    exact Fin.ext hm
  have hq1 : p.1.1 * (h₂ * h₃) + p.2.1.1 * h₂ + p.2.2.1.1 =
      q.1.1 * (h₂ * h₃) + q.2.1.1 * h₂ + q.2.2.1.1 := by
    have hd := congrArg (· / h₁) heq
    rwa [Nat.mul_add_div hh₁, Nat.mul_add_div hh₁, Nat.div_eq_of_lt p.2.2.2.2,
      Nat.div_eq_of_lt q.2.2.2.2, add_zero, add_zero] at hd
  have hdecomp2 : ∀ r : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁,
      r.1.1 * (h₂ * h₃) + r.2.1.1 * h₂ + r.2.2.1.1 =
        h₂ * (r.1.1 * h₃ + r.2.1.1) + r.2.2.1.1 := fun r ↦ by ring
  rw [hdecomp2 p, hdecomp2 q] at hq1
  have hβ : p.2.2.1 = q.2.2.1 := by
    have hm := congrArg (· % h₂) hq1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2.1.2,
      Nat.mod_eq_of_lt q.2.2.1.2] at hm
    exact Fin.ext hm
  have hq2 : p.1.1 * h₃ + p.2.1.1 = q.1.1 * h₃ + q.2.1.1 := by
    have hd := congrArg (· / h₂) hq1
    rwa [Nat.mul_add_div hh₂, Nat.mul_add_div hh₂, Nat.div_eq_of_lt p.2.2.1.2,
      Nat.div_eq_of_lt q.2.2.1.2, add_zero, add_zero] at hd
  have hdecomp3 : ∀ r : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁,
      r.1.1 * h₃ + r.2.1.1 = h₃ * r.1.1 + r.2.1.1 := fun r ↦ by ring
  rw [hdecomp3 p, hdecomp3 q] at hq2
  have hi : p.2.1 = q.2.1 := by
    have hm := congrArg (· % h₃) hq2
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.1.2,
      Nat.mod_eq_of_lt q.2.1.2] at hm
    exact Fin.ext hm
  have hj : p.1 = q.1 := by
    have hd := congrArg (· / h₃) hq2
    rw [Nat.mul_add_div hh₃, Nat.mul_add_div hh₃, Nat.div_eq_of_lt p.2.1.2,
      Nat.div_eq_of_lt q.2.1.2, add_zero, add_zero] at hd
    exact Fin.ext hd
  exact Prod.ext hj (Prod.ext hi (Prod.ext hβ hα))

private def mixedRadixDecode {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃)
    (N : ℕ) (hN : N < h₁ * h₂ * h₃ * h₄) :
    Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁ :=
  let h123 : 0 < h₁ * h₂ * h₃ := Nat.mul_pos (Nat.mul_pos hh₁ hh₂) hh₃
  (⟨N / (h₁ * h₂ * h₃), (Nat.div_lt_iff_lt_mul h123).mpr (by
      have hcomm : h₄ * (h₁ * h₂ * h₃) = h₁ * h₂ * h₃ * h₄ := by ring
      omega)⟩,
   ⟨(N / (h₁ * h₂)) % h₃, Nat.mod_lt _ hh₃⟩,
   ⟨(N / h₁) % h₂, Nat.mod_lt _ hh₂⟩,
   ⟨N % h₁, Nat.mod_lt _ hh₁⟩)

private lemma mixedRadixVal_decode {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃)
    (N : ℕ) (hN : N < h₁ * h₂ * h₃ * h₄) :
    mixedRadixVal h₁ h₂ h₃ (mixedRadixDecode hh₁ hh₂ hh₃ N hN) = N := by
  dsimp [mixedRadixVal, mixedRadixDecode]
  have d3 : (N / (h₁ * h₂ * h₃)) * h₃ + (N / (h₁ * h₂)) % h₃ = N / (h₁ * h₂) := by
    rw [← Nat.div_div_eq_div_mul, mul_comm, Nat.div_add_mod]
  have d2 : (N / (h₁ * h₂)) * h₂ + (N / h₁) % h₂ = N / h₁ := by
    rw [← Nat.div_div_eq_div_mul, mul_comm, Nat.div_add_mod]
  have d1 : (N / h₁) * h₁ + N % h₁ = N := by
    rw [mul_comm, Nat.div_add_mod]
  calc (N / (h₁ * h₂ * h₃)) * (h₁ * h₂ * h₃) + ((N / (h₁ * h₂)) % h₃) * (h₁ * h₂) +
        ((N / h₁) % h₂) * h₁ + N % h₁
      = ((N / (h₁ * h₂ * h₃)) * h₃ + (N / (h₁ * h₂)) % h₃) * (h₁ * h₂) +
          ((N / h₁) % h₂) * h₁ + N % h₁ := by ring
    _ = ((N / (h₁ * h₂)) * h₂ + (N / h₁) % h₂) * h₁ + N % h₁ := by rw [d3]; ring
    _ = (N / h₁) * h₁ + N % h₁ := by rw [d2]
    _ = N := d1

private def classicalMixedRadixEquiv {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) :
    (Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁) ≃
      {δ : ZMod (h₁ * h₂ * h₃ * h₄ + 1) // δ ≠ 0} where
  toFun p := ⟨((mixedRadixVal h₁ h₂ h₃ p + 1 : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1)), by
    intro h0
    have hz := congrArg ZMod.val h0
    have hlt : mixedRadixVal h₁ h₂ h₃ p + 1 < h₁ * h₂ * h₃ * h₄ + 1 :=
      Nat.succ_lt_succ (mixedRadixVal_lt p)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hz
    omega⟩
  invFun δ :=
    have hpos : 1 ≤ δ.1.val := Nat.pos_of_ne_zero fun h0 ↦ δ.2 (by
      rw [← ZMod.natCast_zmod_val δ.1, h0, Nat.cast_zero])
    have hlt : δ.1.val - 1 < h₁ * h₂ * h₃ * h₄ := by
      have hdv := ZMod.val_lt δ.1
      omega
    mixedRadixDecode hh₁ hh₂ hh₃ (δ.1.val - 1) hlt
  left_inv p := by
    apply mixedRadixVal_inj
    have hlt : mixedRadixVal h₁ h₂ h₃ p + 1 < h₁ * h₂ * h₃ * h₄ + 1 :=
      Nat.succ_lt_succ (mixedRadixVal_lt p)
    rw [mixedRadixVal_decode]
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel]
  right_inv δ := by
    ext
    dsimp only
    have hpos : 1 ≤ δ.1.val := Nat.pos_of_ne_zero fun h0 ↦ δ.2 (by
      rw [← ZMod.natCast_zmod_val δ.1, h0, Nat.cast_zero])
    rw [mixedRadixVal_decode, Nat.sub_add_cancel hpos, ZMod.natCast_zmod_val]

private lemma natB_sub_natA {h₁ h₂ h₃ i α j β : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₃ : 1 ≤ h₃) (hi : i < h₃) (hα : α < h₁) (hβ : 1 ≤ β) :
    natB h₁ h₂ h₃ j β - natA h₁ h₂ i α =
      j * (h₁ * h₂ * h₃) + (h₃ - 1 - i) * (h₁ * h₂) + (β - 1) * h₁ + (h₁ - 1 - α) + 1 := by
  have hi' : i ≤ h₃ - 1 := Nat.le_pred_of_lt hi
  have hα' : α ≤ h₁ - 1 := Nat.le_pred_of_lt hα
  have hlt := natA_lt_natB (h₂ := h₂) (j := j) hi hα hβ
  zify [le_of_lt hlt, hi', hα', hβ, hh₁, hh₃]
  ring

private lemma addDiffCount_classicalB_classicalA {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃)
    (δ : ZMod (h₁ * h₂ * h₃ * h₄ + 1)) (hδ : δ ≠ 0) :
    Finset.addDiffCount (classicalB h₁ h₂ h₃ h₄) (classicalA h₁ h₂ h₃ h₄) δ = 1 := by
  let v := h₁ * h₂ * h₃ * h₄ + 1
  let e := classicalMixedRadixEquiv (h₄ := h₄) hh₁ hh₂ hh₃
  let p := e.symm ⟨δ, hδ⟩
  have hp : e p = ⟨δ, hδ⟩ := e.apply_symm_apply ⟨δ, hδ⟩
  have hδ_eq : ((mixedRadixVal h₁ h₂ h₃ p + 1 : ℕ) : ZMod v) = δ := congrArg Subtype.val hp
  let j₀ := p.1.1
  let i₀ := h₃ - 1 - p.2.1.1
  let β₀ := p.2.2.1.1 + 1
  let α₀ := h₁ - 1 - p.2.2.2.1
  have hi₀ : i₀ < h₃ := by omega
  have hα₀ : α₀ < h₁ := by omega
  have hβ₀ : β₀ ∈ Finset.Icc 1 h₂ := Finset.mem_Icc.mpr ⟨by omega, p.2.2.1.2⟩
  let b₀ : ZMod v := ((natB h₁ h₂ h₃ j₀ β₀ : ℕ) : ZMod v)
  let a₀ : ZMod v := ((natA h₁ h₂ i₀ α₀ : ℕ) : ZMod v)
  have hb₀_mem : b₀ ∈ classicalB h₁ h₂ h₃ h₄ :=
    Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_range.mpr p.1.2, Finset.mem_image_of_mem _ hβ₀⟩
  have ha₀_mem : a₀ ∈ classicalA h₁ h₂ h₃ h₄ :=
    Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_range.mpr hi₀,
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hα₀)⟩
  have hdiff_eq : b₀ - a₀ = δ := by
    have hle : natA h₁ h₂ i₀ α₀ ≤ natB h₁ h₂ h₃ j₀ β₀ :=
      le_of_lt (natA_lt_natB hi₀ hα₀ (by omega : 1 ≤ β₀))
    have hsub := natB_sub_natA (h₂ := h₂) (j := j₀) hh₁ hh₃ hi₀ hα₀ (by omega : 1 ≤ β₀)
    have hnat : natB h₁ h₂ h₃ j₀ β₀ - natA h₁ h₂ i₀ α₀ = mixedRadixVal h₁ h₂ h₃ p + 1 := by
      have hi'_eq : h₃ - 1 - i₀ = p.2.1.1 := by have := p.2.1.2; omega
      have hα'_eq : h₁ - 1 - α₀ = p.2.2.2.1 := by have := p.2.2.2.2; omega
      have hβ'_eq : β₀ - 1 = p.2.2.1.1 := by omega
      rw [hsub, hi'_eq, hα'_eq, hβ'_eq]
      rfl
    rw [← hδ_eq, ← hnat, Nat.cast_sub hle]
  rw [Finset.addDiffCount_eq_card_filter_sub, Finset.card_eq_one]
  refine ⟨(b₀, a₀), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨j₁, hj₁, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨β₁, hβ₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨i₁, hi₁, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨α₁, hα₁, rfl⟩ := Finset.mem_image.mp hy'
    rw [Finset.mem_range] at hj₁ hi₁ hα₁
    rw [Finset.mem_Icc] at hβ₁
    have hle₁ : natA h₁ h₂ i₁ α₁ ≤ natB h₁ h₂ h₃ j₁ β₁ :=
      le_of_lt (natA_lt_natB hi₁ hα₁ hβ₁.1)
    have hcast : ((natB h₁ h₂ h₃ j₁ β₁ - natA h₁ h₂ i₁ α₁ : ℕ) : ZMod v) =
        ((mixedRadixVal h₁ h₂ h₃ p + 1 : ℕ) : ZMod v) := by
      rw [Nat.cast_sub hle₁, hxy, hδ_eq]
    have hlt₁ : natB h₁ h₂ h₃ j₁ β₁ - natA h₁ h₂ i₁ α₁ < v :=
      lt_of_le_of_lt (Nat.sub_le _ _) (natB_lt hh₃ hj₁ hβ₁.2)
    have hlt_p : mixedRadixVal h₁ h₂ h₃ p + 1 < v := Nat.succ_lt_succ (mixedRadixVal_lt p)
    have hnat_eq : natB h₁ h₂ h₃ j₁ β₁ - natA h₁ h₂ i₁ α₁ = mixedRadixVal h₁ h₂ h₃ p + 1 :=
      natCast_zmod_inj hlt₁ hlt_p hcast
    let q : Fin h₄ × Fin h₃ × Fin h₂ × Fin h₁ :=
      (⟨j₁, hj₁⟩, ⟨h₃ - 1 - i₁, by omega⟩, ⟨β₁ - 1, by omega⟩, ⟨h₁ - 1 - α₁, by omega⟩)
    have hq_val : mixedRadixVal h₁ h₂ h₃ q + 1 = mixedRadixVal h₁ h₂ h₃ p + 1 := by
      have hsub := natB_sub_natA (h₂ := h₂) (j := j₁) hh₁ hh₃ hi₁ hα₁ hβ₁.1
      rw [← hnat_eq, hsub]
      rfl
    have hqp : q = p := mixedRadixVal_inj (by omega)
    have hj_eq : j₁ = j₀ := congrArg (fun t ↦ t.1.1) hqp
    have hi_eq : i₁ = i₀ := by
      have h := congrArg (fun t ↦ t.2.1.1) hqp
      dsimp [q] at h
      have := p.2.1.2
      dsimp [i₀]
      omega
    have hβ_eq : β₁ = β₀ := by
      have h := congrArg (fun t ↦ t.2.2.1.1) hqp
      dsimp [q] at h
      have := hβ₁.1
      dsimp [β₀]
      omega
    have hα_eq : α₁ = α₀ := by
      have h := congrArg (fun t ↦ t.2.2.2.1) hqp
      dsimp [q] at h
      have := p.2.2.2.2
      dsimp [α₀]
      omega
    subst hj_eq; subst hi_eq; subst hβ_eq; subst hα_eq
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨hb₀_mem, ha₀_mem⟩, hdiff_eq⟩

private lemma thm_classical_gsedf_core {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    IsGeneralizedStrongEDF (h₁ * h₂ * h₃ * h₄ + 1) 2 ![h₁ * h₃, h₂ * h₄] ![1, 1]
      ![classicalA h₁ h₂ h₃ h₄, classicalB h₁ h₂ h₃ h₄] := by
  rw [Finset.isGeneralizedStrongEDF_iff, ZMod.card, Fintype.card_fin]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    rcases finTwo_eq i with rfl | rfl
    · exact card_classicalA hh₂ hh₃ hh₄
    · exact card_classicalB hh₁ hh₃
  · intro i j hij
    rcases finTwo_eq i with rfl | rfl <;> rcases finTwo_eq j with rfl | rfl
    · exact absurd rfl hij
    · exact disjoint_classicalA_classicalB hh₂ hh₃ hh₄
    · exact (disjoint_classicalA_classicalB hh₂ hh₃ hh₄).symm
    · exact absurd rfl hij
  · intro i g hg
    have h0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    rcases finTwo_eq i with rfl | rfl
    · rw [h0, Finset.sum_singleton]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← neg_neg g, Finset.addDiffCount_neg_comm]
      exact addDiffCount_classicalB_classicalA hh₁ hh₂ hh₃ (-g) (neg_ne_zero.mpr hg)
    · rw [h1, Finset.sum_singleton]
      exact addDiffCount_classicalB_classicalA hh₁ hh₂ hh₃ g hg

private def zmodAddEquiv {v w : ℕ} (h : v = w) : ZMod v ≃+ ZMod w where
  toFun := cast (congrArg ZMod h)
  invFun := cast (congrArg ZMod h.symm)
  left_inv := fun x ↦ by subst h; rfl
  right_inv := fun x ↦ by subst h; rfl
  map_add' := fun x y ↦ by subst h; rfl

private lemma zmodAddEquiv_natCast {v w : ℕ} (h : v = w) (n : ℕ) :
    zmodAddEquiv h ((n : ℕ) : ZMod v) = ((n : ℕ) : ZMod w) := by
  subst h; rfl

private lemma addEquiv_isGeneralizedStrongEDF_map_iff
    {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : G ≃+ H) {v m : ℕ} {k lam : ι → ℕ} {F : ι → Finset G} :
    IsGeneralizedStrongEDF v m k lam (fun i ↦ (F i).map e.toEmbedding) ↔
      IsGeneralizedStrongEDF v m k lam F := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  have hdisj : Pairwise (fun i j ↦ Disjoint ((F i).map e.toEmbedding) ((F j).map e.toEmbedding)) ↔
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by simp only [Pairwise, Finset.disjoint_map]
  simp only [Finset.isGeneralizedStrongEDF_iff, hcard, Finset.card_map, hdisj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h i g hg
    have hstep := h i (e g) (by simpa using hg)
    simpa only [Finset.addDiffCount_map_addEquiv] using hstep
  · intro h i g' hg'
    have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    have h1 := h i (e.symm g') (by simpa using hg')
    simpa only [← Finset.addDiffCount_map_addEquiv e, ← heq] using h1

private lemma thm_classical_gsedf_of_eq {v h₁ h₂ h₃ h₄ : ℕ} [NeZero v]
    (hv : v = h₁ * h₂ * h₃ * h₄ + 1)
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    let A : Finset (ZMod v) := (Finset.range h₃).biUnion fun i ↦
      (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod v)
    let B : Finset (ZMod v) := (Finset.range h₄).biUnion fun i ↦
      (Finset.Icc 1 h₂).image fun β ↦
        ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod v)
    IsGeneralizedStrongEDF v 2 ![h₁ * h₃, h₂ * h₄] ![1, 1] ![A, B] := by
  intro A B
  let e : ZMod (h₁ * h₂ * h₃ * h₄ + 1) ≃+ ZMod v := zmodAddEquiv hv.symm
  have hgs := (addEquiv_isGeneralizedStrongEDF_map_iff e).mpr
    (thm_classical_gsedf_core hh₁ hh₂ hh₃ hh₄)
  have he_nat : ∀ n : ℕ, e.toEmbedding ((n : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1)) =
      ((n : ℕ) : ZMod v) := zmodAddEquiv_natCast hv.symm
  have hA_eq : (classicalA h₁ h₂ h₃ h₄).map e.toEmbedding = A := by
    ext x
    simp only [classicalA, A, Finset.mem_map, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, α, hα, rfl⟩, rfl⟩
      exact ⟨i, hi, α, hα, (he_nat _).symm⟩
    · rintro ⟨i, hi, α, hα, rfl⟩
      exact ⟨_, ⟨i, hi, α, hα, rfl⟩, he_nat _⟩
  have hB_eq : (classicalB h₁ h₂ h₃ h₄).map e.toEmbedding = B := by
    ext x
    simp only [classicalB, B, Finset.mem_map, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, β, hβ, rfl⟩, rfl⟩
      exact ⟨j, hj, β, hβ, (he_nat _).symm⟩
    · rintro ⟨j, hj, β, hβ, rfl⟩
      exact ⟨_, ⟨j, hj, β, hβ, rfl⟩, he_nat _⟩
  have hF_eq : (fun i : Fin 2 ↦
      (![classicalA h₁ h₂ h₃ h₄, classicalB h₁ h₂ h₃ h₄] i).map e.toEmbedding) = ![A, B] := by
    funext i
    rcases finTwo_eq i with rfl | rfl
    · exact hA_eq
    · exact hB_eq
  rw [hF_eq, ← hv] at hgs
  exact hgs

private lemma isStrongEDF_of_isGeneralizedStrongEDF_two {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k lam : ℕ} {F : Fin 2 → Finset G}
    (hF : IsGeneralizedStrongEDF v 2 ![k, k] ![lam, lam] F) :
    IsStrongEDF v 2 k lam F := by
  rw [Finset.isGeneralizedStrongEDF_iff] at hF
  rw [Finset.isStrongEDF_iff]
  refine ⟨hF.1, hF.2.1, fun i ↦ ?_, hF.2.2.2.1, fun i g hg ↦ ?_⟩
  · rcases finTwo_eq i with rfl | rfl
    · exact hF.2.2.1 0
    · exact hF.2.2.1 1
  · rcases finTwo_eq i with rfl | rfl
    · exact hF.2.2.2.2 0 g hg
    · exact hF.2.2.2.2 1 g hg

end PrivateHelpers

public section

/-! ### Classical Two-Set GSEDF and SEDF Constructions (`main.tex:864-961`) -/

/-- First block family `A` in `ZMod (h₁ * h₂ * h₃ * h₄ + 1)` from `\label{GSEDF}` (`main.tex:865`).
-/
def classicalGSEDFSetA (h₁ h₂ h₃ h₄ : ℕ) : Finset (ZMod (h₁ * h₂ * h₃ * h₄ + 1)) :=
  (Finset.range h₃).biUnion fun i ↦
    (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))

theorem classicalGSEDFSetA_def (h₁ h₂ h₃ h₄ : ℕ) :
    classicalGSEDFSetA h₁ h₂ h₃ h₄ = (Finset.range h₃).biUnion fun i ↦
      (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1)) := by
  rfl

/-- Second block family `B` in `ZMod (h₁ * h₂ * h₃ * h₄ + 1)` from `\label{GSEDF}`
(`main.tex:867`). -/
def classicalGSEDFSetB (h₁ h₂ h₃ h₄ : ℕ) : Finset (ZMod (h₁ * h₂ * h₃ * h₄ + 1)) :=
  (Finset.range h₄).biUnion fun i ↦
    (Finset.Icc 1 h₂).image fun β ↦
      ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1))

theorem classicalGSEDFSetB_def (h₁ h₂ h₃ h₄ : ℕ) :
    classicalGSEDFSetB h₁ h₂ h₃ h₄ = (Finset.range h₄).biUnion fun i ↦
      (Finset.Icc 1 h₂).image fun β ↦
        ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod (h₁ * h₂ * h₃ * h₄ + 1)) := by
  rfl

/-- Theorem (`\label{GSEDF}`, `main.tex:864-935`): for positive naturals `h₁, h₂, h₃, h₄`, the
sets `A` and `B` form a classical `(h₁ * h₂ * h₃ * h₄ + 1, 2; h₁ * h₃, h₂ * h₄; 1, 1)`-GSEDF in
`ZMod (h₁ * h₂ * h₃ * h₄ + 1)`. -/
theorem thm_classical_gsedf {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    let v := h₁ * h₂ * h₃ * h₄ + 1
    let A : Finset (ZMod v) := (Finset.range h₃).biUnion fun i ↦
      (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod v)
    let B : Finset (ZMod v) := (Finset.range h₄).biUnion fun i ↦
      (Finset.Icc 1 h₂).image fun β ↦
        ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod v)
    IsGeneralizedStrongEDF v 2 ![h₁ * h₃, h₂ * h₄] ![1, 1] ![A, B] :=
  thm_classical_gsedf_core hh₁ hh₂ hh₃ hh₄

/-- Sequence cross-correlation counterpart of `\label{GSEDF}` (`main.tex:870-935`): the binary
indicator sequences `seqOfFinset A` and `seqOfFinset B` have periodic cross-correlation `0` at
`δ = 0` and `1` at every nonzero `δ` in `ZMod (h₁ * h₂ * h₃ * h₄ + 1)`. -/
theorem thm_classical_gsedf_seqCrossCorr {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄) :
    let v := h₁ * h₂ * h₃ * h₄ + 1
    let A : Finset (ZMod v) := classicalGSEDFSetA h₁ h₂ h₃ h₄
    let B : Finset (ZMod v) := classicalGSEDFSetB h₁ h₂ h₃ h₄
    seqWeight (seqOfFinset A) = h₁ * h₃ ∧
      seqWeight (seqOfFinset B) = h₂ * h₄ ∧
      seqCrossCorr (seqOfFinset A) (seqOfFinset B) 0 = 0 ∧
      (∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (seqOfFinset A) (seqOfFinset B) δ = 1) ∧
      (∀ δ : ZMod v, δ ≠ 0 → seqCrossCorr (seqOfFinset B) (seqOfFinset A) δ = 1) := by
  intro v A B
  have hA : A = (Finset.range h₃).biUnion fun i ↦
      (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod v) :=
    classicalGSEDFSetA_def h₁ h₂ h₃ h₄
  have hB : B = (Finset.range h₄).biUnion fun i ↦
      (Finset.Icc 1 h₂).image fun β ↦
        ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod v) :=
    classicalGSEDFSetB_def h₁ h₂ h₃ h₄
  have hgs0 : IsGeneralizedStrongEDF v 2 ![h₁ * h₃, h₂ * h₄] ![1, 1] ![A, B] := by
    rw [hA, hB]
    exact thm_classical_gsedf hh₁ hh₂ hh₃ hh₄
  have hgs := (Finset.isGeneralizedStrongEDF_iff).mp hgs0
  have hdisj : Disjoint A B := hgs.2.2.2.1 Fin.zero_ne_one
  have hBA : ∀ δ : ZMod v, δ ≠ 0 → Finset.addDiffCount B A δ = 1 := fun δ hδ ↦ by
    have h1 : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
    have h := hgs.2.2.2.2 1 δ hδ
    rw [h1, Finset.sum_singleton] at h
    exact h
  have hAB : ∀ δ : ZMod v, δ ≠ 0 → Finset.addDiffCount A B δ = 1 := fun δ hδ ↦ by
    have h0 : ((Finset.univ : Finset (Fin 2)).erase 0) = {1} := by decide
    have h := hgs.2.2.2.2 0 δ hδ
    rw [h0, Finset.sum_singleton] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [seqWeight_seqOfFinset]; exact hgs.2.2.1 0
  · rw [seqWeight_seqOfFinset]; exact hgs.2.2.1 1
  · rw [seqCrossCorr_seqOfFinset, Finset.addDiffCount_zero_eq_zero_of_disjoint hdisj.symm]
  · intro δ hδ; rw [seqCrossCorr_seqOfFinset]; exact hBA δ hδ
  · intro δ hδ; rw [seqCrossCorr_seqOfFinset]; exact hAB δ hδ

/-- Explicit set identification for the `h₃ = h₄ = 1` specialization (`main.tex:939-944`). -/
theorem thm_classical_gsedf_luNiuCao_sets (k₁ k₂ : ℕ) :
    let v := k₁ * k₂ + 1
    ((Finset.range 1).biUnion fun i ↦
        (Finset.range k₁).image fun α ↦ ((i * k₁ * k₂ + α : ℕ) : ZMod v)) =
      (Finset.range k₁).image (Nat.cast : ℕ → ZMod v) ∧
    ((Finset.range 1).biUnion fun i ↦
        (Finset.Icc 1 k₂).image fun β ↦
          ((i * k₁ * k₂ * 1 + k₁ * k₂ * (1 - 1) + β * k₁ : ℕ) : ZMod v)) =
      (Finset.Icc 1 k₂).image fun β ↦ ((β * k₁ : ℕ) : ZMod v) := by
  simp

/-- Lu–Niu–Cao specialization (`main.tex:939-944`): taking `h₁ = k₁, h₂ = k₂, h₃ = 1, h₄ = 1` in
`thm_classical_gsedf` yields `{0, ..., k₁ - 1}` and `{k₁, 2k₁, ..., k₁ k₂}` as a classical
`(k₁ * k₂ + 1, 2; k₁, k₂; 1, 1)`-GSEDF in `ZMod (k₁ * k₂ + 1)`. -/
theorem thm_classical_gsedf_luNiuCao {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    let v := k₁ * k₂ + 1
    let A : Finset (ZMod v) := (Finset.range k₁).image (Nat.cast : ℕ → ZMod v)
    let B : Finset (ZMod v) := (Finset.Icc 1 k₂).image fun β ↦ ((β * k₁ : ℕ) : ZMod v)
    IsGeneralizedStrongEDF v 2 ![k₁, k₂] ![1, 1] ![A, B] := by
  intro v A B
  have hv : v = k₁ * k₂ * 1 * 1 + 1 := by dsimp [v]; ring
  have hgs := thm_classical_gsedf_of_eq hv hk₁ hk₂ (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
  obtain ⟨hA, hB⟩ := thm_classical_gsedf_luNiuCao_sets k₁ k₂
  have hA' : ((Finset.range 1).biUnion fun i ↦
      (Finset.range k₁).image fun α ↦ ((i * k₁ * k₂ + α : ℕ) : ZMod v)) = A := hA
  have hB' : ((Finset.range 1).biUnion fun i ↦
      (Finset.Icc 1 k₂).image fun β ↦
        ((i * k₁ * k₂ * 1 + k₁ * k₂ * (1 - 1) + β * k₁ : ℕ) : ZMod v)) = B := hB
  have hk : ![k₁ * 1, k₂ * 1] = ![k₁, k₂] := by simp
  rwa [hA', hB', hk] at hgs

/-- Explicit set identification for the `h₁ = a, h₂ = 2, h₃ = 2, h₄ = a` specialization
(`main.tex:949-954`). -/
theorem thm_classical_sedf_hucJefNep_sets (a : ℕ) :
    let v := 4 * a ^ 2 + 1
    ((Finset.range 2).biUnion fun i ↦
        (Finset.range a).image fun α ↦ ((i * a * 2 + α : ℕ) : ZMod v)) =
      ((Finset.range a).image (Nat.cast : ℕ → ZMod v)) ∪
        ((Finset.Ico (2 * a) (3 * a)).image (Nat.cast : ℕ → ZMod v)) ∧
    ((Finset.range a).biUnion fun i ↦
        (Finset.Icc 1 2).image fun β ↦
          ((i * a * 2 * 2 + a * 2 * (2 - 1) + β * a : ℕ) : ZMod v)) =
      (Finset.Icc 1 a).biUnion fun i ↦
        {(((4 * i - 1) * a : ℕ) : ZMod v), ((4 * i * a : ℕ) : ZMod v)} := by
  intro v
  constructor
  · have hrange2 : Finset.range 2 = {0, 1} := by decide
    rw [hrange2, Finset.biUnion_insert, Finset.singleton_biUnion]
    have h0 : ((Finset.range a).image fun α ↦ ((0 * a * 2 + α : ℕ) : ZMod v)) =
        (Finset.range a).image (Nat.cast : ℕ → ZMod v) := by
      simp
    have h1 : ((Finset.range a).image fun α ↦ ((1 * a * 2 + α : ℕ) : ZMod v)) =
        (Finset.Ico (2 * a) (3 * a)).image (Nat.cast : ℕ → ZMod v) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact ⟨2 * a + α, ⟨by omega, by omega⟩, by congr 1; ring⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y - 2 * a, by omega, by congr 1; omega⟩
    rw [h0, h1]
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, β, hβ, rfl⟩
      refine ⟨i + 1, ⟨by omega, hi⟩, ?_⟩
      have hβ_cases : β = 1 ∨ β = 2 := by omega
      rcases hβ_cases with rfl | rfl
      · left
        congr 1
        zify [show 1 ≤ 4 * (i + 1) by omega]
        ring
      · right
        congr 1
        ring
    · rintro ⟨j, hj, rfl | rfl⟩
      · refine ⟨j - 1, by omega, 1, ⟨by omega, by omega⟩, ?_⟩
        congr 1
        zify [show 1 ≤ j from hj.1, show 1 ≤ 4 * j by omega]
        ring
      · refine ⟨j - 1, by omega, 2, ⟨by omega, by omega⟩, ?_⟩
        congr 1
        zify [show 1 ≤ j from hj.1]
        ring

/-- Huczynska–Jefferson–Nepšinská specialization (`main.tex:949-954`): taking
`h₁ = a, h₂ = 2, h₃ = 2, h₄ = a` in `thm_classical_gsedf` yields
`A = {0, ..., a - 1} ∪ {2a, ..., 3a - 1}` and `B = ⋃_{i=1}^a {(4i - 1)a, 4ia}` as a classical
`(4 * a ^ 2 + 1, 2, 2 * a, 1)`-SEDF in `ZMod (4 * a ^ 2 + 1)`. -/
theorem thm_classical_sedf_hucJefNep {a : ℕ} (ha : 1 ≤ a) :
    let v := 4 * a ^ 2 + 1
    let A : Finset (ZMod v) :=
      ((Finset.range a).image (Nat.cast : ℕ → ZMod v)) ∪
        ((Finset.Ico (2 * a) (3 * a)).image (Nat.cast : ℕ → ZMod v))
    let B : Finset (ZMod v) := (Finset.Icc 1 a).biUnion fun i ↦
      {(((4 * i - 1) * a : ℕ) : ZMod v), ((4 * i * a : ℕ) : ZMod v)}
    IsStrongEDF v 2 (2 * a) 1 ![A, B] := by
  intro v A B
  have hv : v = a * 2 * 2 * a + 1 := by dsimp [v]; ring
  have hgs := thm_classical_gsedf_of_eq hv ha (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) ha
  obtain ⟨hA, hB⟩ := thm_classical_sedf_hucJefNep_sets a
  have hA' : ((Finset.range 2).biUnion fun i ↦
      (Finset.range a).image fun α ↦ ((i * a * 2 + α : ℕ) : ZMod v)) = A := hA
  have hB' : ((Finset.range a).biUnion fun i ↦
      (Finset.Icc 1 2).image fun β ↦
        ((i * a * 2 * 2 + a * 2 * (2 - 1) + β * a : ℕ) : ZMod v)) = B := hB
  have hk : ![a * 2, 2 * a] = ![2 * a, 2 * a] := by
    ext i; rcases finTwo_eq i with rfl | rfl <;> simp [Nat.mul_comm]
  rw [hA', hB', hk] at hgs
  exact isStrongEDF_of_isGeneralizedStrongEDF_two hgs

/-- Corollary (`\label{SEDF}`, `main.tex:959-961`): whenever `h₁ * h₃ = h₂ * h₄`, the sets `A`
and `B` of `thm_classical_gsedf` form a classical `((h₁ * h₃) ^ 2 + 1, 2, h₁ * h₃, 1)`-SEDF in
`ZMod ((h₁ * h₃) ^ 2 + 1)`. -/
theorem cor_classical_sedf {h₁ h₂ h₃ h₄ : ℕ}
    (hh₁ : 1 ≤ h₁) (hh₂ : 1 ≤ h₂) (hh₃ : 1 ≤ h₃) (hh₄ : 1 ≤ h₄)
    (heq : h₁ * h₃ = h₂ * h₄) :
    let v := (h₁ * h₃) ^ 2 + 1
    let A : Finset (ZMod v) := (Finset.range h₃).biUnion fun i ↦
      (Finset.range h₁).image fun α ↦ ((i * h₁ * h₂ + α : ℕ) : ZMod v)
    let B : Finset (ZMod v) := (Finset.range h₄).biUnion fun i ↦
      (Finset.Icc 1 h₂).image fun β ↦
        ((i * h₁ * h₂ * h₃ + h₁ * h₂ * (h₃ - 1) + β * h₁ : ℕ) : ZMod v)
    IsStrongEDF v 2 (h₁ * h₃) 1 ![A, B] := by
  intro v A B
  have hv : v = h₁ * h₂ * h₃ * h₄ + 1 := by
    dsimp [v]
    calc (h₁ * h₃) ^ 2 + 1 = (h₁ * h₃) * (h₁ * h₃) + 1 := by ring
      _ = (h₁ * h₃) * (h₂ * h₄) + 1 := by rw [heq]
      _ = h₁ * h₂ * h₃ * h₄ + 1 := by ring
  have hgs := thm_classical_gsedf_of_eq hv hh₁ hh₂ hh₃ hh₄
  have hk : ![h₁ * h₃, h₂ * h₄] = ![h₁ * h₃, h₁ * h₃] := by
    ext i; rcases finTwo_eq i with rfl | rfl <;> simp [heq]
  rw [hk] at hgs
  exact isStrongEDF_of_isGeneralizedStrongEDF_two hgs

end

end Papers.arxiv_2403_16284
