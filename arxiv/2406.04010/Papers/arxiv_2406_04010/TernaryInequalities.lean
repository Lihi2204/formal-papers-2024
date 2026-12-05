module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of
   fourth order three dimensional symmetric tensors", arXiv:2406.04010,
   https://arxiv.org/abs/2406.04010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04010.TernarySymmetric

/-!
# Ternary Quartic Homogeneous Polynomial Inequalities

Formalization of the four algebraic decompositions of signed fourth-order three-dimensional
symmetric tensor forms and all ternary quartic homogeneous polynomial inequalities of Corollaries
3.2 and 3.3 of Yisheng Song, *Positive definiteness of fourth order three dimensional symmetric
tensors* (`arXiv:2406.04010`), derived directly from the tensor positivity criteria in
`Papers.arxiv_2406_04010.TernarySymmetric`.

## Main declarations

* Algebraic decompositions for signed ternary quartic forms:
  - General-sign identities for any `IsSignedTernaryQuartic` tensor:
    `homogForm_eq_add_add_add_of_isSignedTernaryQuartic`,
    `homogForm_eq_add_add_sub_of_isSignedTernaryQuartic`,
    `homogForm_eq_add_sub_add_of_isSignedTernaryQuartic`,
    `homogForm_eq_neg_add_add_of_isSignedTernaryQuartic`.
  - Fixed-sign expansions around `(x₁ ± x₂ ± x₃)^4`:
    `homogForm_eq_add_add_add_of_signs`, `homogForm_eq_add_add_sub_of_signs`,
    `homogForm_eq_add_sub_add_of_neg_signs`, `homogForm_eq_add_sub_add_of_signs`,
    `homogForm_eq_neg_add_add_of_signs`.
* Sharp inequalities with equality characterization and simultaneous exchangeability:
  `ternary_quartic_five_ge_and_eq_iff`, `ternary_quartic_five_ge`, `ternary_quartic_five_eq_iff`,
  `ternary_quartic_five_exch_ge`, `ternary_quartic_five_exch_eq_iff`, `ternary_quartic_six_gt`,
  `ternary_quartic_six_gt_base`, `ternary_quartic_six_exch_gt`, and `Fin 3 → ℝ` vector forms.
* Strict inequalities with independent and combined monomer exchanges:
  `ternary_quartic_nine_pos_gt_family`, `ternary_quartic_ten_pos_gt_family`,
  `ternary_quartic_ten_neg_gt_family`, `ternary_quartic_nine_neg_gt_family`, base inequalities,
  single-pair exchange corollaries, and `Fin 3 → ℝ` vector forms.

## Source correspondence

* `main.tex`, Section 3 (lines 259–268):
  - Algebraic decompositions around `(x₁ + x₂ + x₃)^4`, `(x₁ + x₂ - x₃)^4`, `(x₁ - x₂ + x₃)^4`,
    and `(x₂ + x₃ - x₁)^4` -> `homogForm_eq_add_add_add_of_signs`,
    `homogForm_eq_add_add_sub_of_signs`, `homogForm_eq_add_sub_add_of_neg_signs`,
    `homogForm_eq_add_sub_add_of_signs`, `homogForm_eq_neg_add_add_of_signs`, and general-sign
    counterparts.
* `main.tex`, Section 3 (Corollary 3.2, lines 387–394):
  - Part (i) and equality characterization -> `ternary_quartic_five_ge`,
    `ternary_quartic_five_eq_iff`.
  - Part (ii) -> `ternary_quartic_six_gt_base`.
  - Simultaneous exchangeability of `x₁^3 x₂ ↔ x₁ x₂^3`, `x₁^3 x₃ ↔ x₁ x₃^3`,
    `x₂ x₃^3 ↔ x₂^3 x₃` -> `ternary_quartic_five_exch_ge`, `ternary_quartic_five_exch_eq_iff`,
    `ternary_quartic_six_exch_gt`, `ternary_quartic_five_ge_and_eq_iff`,
    `ternary_quartic_six_gt`, and vector forms.
* `main.tex`, Section 3 (Corollary 3.3, lines 396–405):
  - Parts (i)–(iv) -> `ternary_quartic_nine_pos_gt`, `ternary_quartic_ten_pos_gt`,
    `ternary_quartic_ten_neg_gt`, `ternary_quartic_nine_neg_gt`.
  - All independent and combined monomer exchanges (`Bool³`) ->
    `ternary_quartic_nine_pos_gt_family`, `ternary_quartic_ten_pos_gt_family`,
    `ternary_quartic_ten_neg_gt_family`, `ternary_quartic_nine_neg_gt_family`, single-exchange
    corollaries (`*_exch12`, `*_exch13`, `*_exch23`), and vector forms.
-/

@[expose] public section

namespace Papers.arxiv_2406_04010

/-! ### Private constructor, vector, and tensor positivity helpers -/

private lemma mkSignedTernaryQuartic_iijj_eq
    (s₁₂ s₁₃ s₂₃ c u₁ u₂ u₃ : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c c c u₁ u₂ u₃ ![i, i, j, j] = c := by
  have hsym := isSymmetric_mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ c c c u₁ u₂ u₃
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · exact mkSignedTernaryQuartic_0011 _ _ _ _ _ _ _ _ _
  · exact mkSignedTernaryQuartic_0022 _ _ _ _ _ _ _ _ _
  · have hp : (![1, 1, 0, 0] : Fin 4 → Fin 3) =
        ![0, 0, 1, 1] ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      ext k; fin_cases k <;> rfl
    rw [hp, hsym _ _]; exact mkSignedTernaryQuartic_0011 _ _ _ _ _ _ _ _ _
  · exact absurd rfl hij
  · exact mkSignedTernaryQuartic_1122 _ _ _ _ _ _ _ _ _
  · have hp : (![2, 2, 0, 0] : Fin 4 → Fin 3) =
        ![0, 0, 2, 2] ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      ext k; fin_cases k <;> rfl
    rw [hp, hsym _ _]; exact mkSignedTernaryQuartic_0022 _ _ _ _ _ _ _ _ _
  · have hp : (![2, 2, 1, 1] : Fin 4 → Fin 3) =
        ![1, 1, 2, 2] ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      ext k; fin_cases k <;> rfl
    rw [hp, hsym _ _]; exact mkSignedTernaryQuartic_1122 _ _ _ _ _ _ _ _ _
  · exact absurd rfl hij

private lemma vec3_ne_zero_of_tuple_ne {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    ![x₁, x₂, x₃] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
  exact hx (by simp only [Prod.mk.injEq]; exact ⟨h0, h1, h2⟩)

private lemma tuple_ne_of_vec3_ne {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (x 0, x 1, x 2) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])

private lemma homogForm_bool_signs_eval (e₁₂ e₁₃ e₂₃ : Bool) (c u₁ u₂ u₃ x₁ x₂ x₃ : ℝ) :
    (mkSignedTernaryQuartic (if e₁₂ then 1 else -1) (if e₁₃ then -1 else 1)
        (if e₂₃ then 1 else -1) c c c u₁ u₂ u₃).homogForm ![x₁, x₂, x₃] =
      x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 +
        4 * (if e₁₂ then (1 : ℝ) else -1) * (x₁ ^ 3 * x₂ - x₁ * x₂ ^ 3) +
        4 * (if e₁₃ then (-1 : ℝ) else 1) * (x₁ ^ 3 * x₃ - x₁ * x₃ ^ 3) +
        4 * (if e₂₃ then (1 : ℝ) else -1) * (x₂ ^ 3 * x₃ - x₂ * x₃ ^ 3) +
        6 * c * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) +
        12 * (u₁ * x₁ ^ 2 * x₂ * x₃ + u₂ * x₁ * x₂ ^ 2 * x₃ + u₃ * x₁ * x₂ * x₃ ^ 2) := by
  rw [homogForm_mkSignedTernaryQuartic]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma isSignedTernaryQuartic_bools (e₁₂ e₁₃ e₂₃ : Bool) (c u₁ u₂ u₃ : ℝ)
    (hu1 : |u₁| = 1) (hu2 : |u₂| = 1) (hu3 : |u₃| = 1) :
    IsSignedTernaryQuartic (mkSignedTernaryQuartic (if e₁₂ then 1 else -1)
      (if e₁₃ then -1 else 1) (if e₂₃ then 1 else -1) c c c u₁ u₂ u₃) := by
  rw [isSignedTernaryQuartic_mkSignedTernaryQuartic_iff]
  exact ⟨by cases e₁₂ <;> norm_num, by cases e₁₃ <;> norm_num, by cases e₂₃ <;> norm_num,
    hu1, hu2, hu3⟩

private lemma homogForm_five_halves_pos_of_bools (e₁₂ e₁₃ e₂₃ : Bool) (u₁ u₂ u₃ : ℝ)
    (hu : (u₁ = 1 ∧ u₂ = 1 ∧ u₃ = 1) ∨ (u₁ = -1 ∧ u₂ = -1 ∧ u₃ = 1))
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < (mkSignedTernaryQuartic (if e₁₂ then 1 else -1) (if e₁₃ then -1 else 1)
      (if e₂₃ then 1 else -1) (5 / 2) (5 / 2) (5 / 2) u₁ u₂ u₃).homogForm x := by
  have hu_abs : |u₁| = 1 ∧ |u₂| = 1 ∧ |u₃| = 1 := by
    rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hT := isSignedTernaryQuartic_bools e₁₂ e₁₃ e₂₃ (5 / 2) u₁ u₂ u₃
    hu_abs.1 hu_abs.2.1 hu_abs.2.2
  have hc : ∀ i j : Fin 3, i ≠ j →
      (mkSignedTernaryQuartic (if e₁₂ then 1 else -1) (if e₁₃ then -1 else 1)
        (if e₂₃ then 1 else -1) (5 / 2) (5 / 2) (5 / 2) u₁ u₂ u₃) ![i, i, j, j] = 5 / 2 :=
    fun i j hij ↦ mkSignedTernaryQuartic_iijj_eq _ _ _ _ _ _ _ hij
  have hcfg : IsPaperFiveHalvesConfig
      (mkSignedTernaryQuartic (if e₁₂ then 1 else -1) (if e₁₃ then -1 else 1)
        (if e₂₃ then 1 else -1) (5 / 2) (5 / 2) (5 / 2) u₁ u₂ u₃) := by
    rw [isPaperFiveHalvesConfig_iff]
    rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; simp
    · right; right; left; simp
  exact isPosDef_five_halves_of_isPaperFiveHalvesConfig hT hc hcfg x hx

private lemma homogForm_eight_thirds_pos_of_bools (e₁₂ e₁₃ e₂₃ : Bool) (u₁ u₂ u₃ : ℝ)
    (hu1 : |u₁| = 1) (hu2 : |u₂| = 1) (hu3 : |u₃| = 1)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < (mkSignedTernaryQuartic (if e₁₂ then 1 else -1) (if e₁₃ then -1 else 1)
      (if e₂₃ then 1 else -1) (8 / 3) (8 / 3) (8 / 3) u₁ u₂ u₃).homogForm x :=
  isPosDef_of_eight_thirds_le
    (isSignedTernaryQuartic_bools e₁₂ e₁₃ e₂₃ (8 / 3) u₁ u₂ u₃ hu1 hu2 hu3)
    (fun _ _ hij ↦ (mkSignedTernaryQuartic_iijj_eq _ _ _ _ _ _ _ hij).ge) x hx

/-! ### Section 1: Algebraic decompositions of signed ternary quartic forms -/

/-- General algebraic expansion of the homogeneous quartic form of any tensor satisfying
`IsSignedTernaryQuartic` around `(x 0 + x 1 + x 2) ^ 4`. -/
theorem homogForm_eq_add_add_add_of_isSignedTernaryQuartic {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 + x 1 + x 2) ^ 4 +
        4 * ((T ![0, 0, 0, 1] - 1) * x 0 ^ 3 * x 1 -
          (T ![0, 0, 0, 1] + 1) * x 0 * x 1 ^ 3) +
        4 * ((T ![0, 0, 0, 2] - 1) * x 0 ^ 3 * x 2 -
          (T ![0, 0, 0, 2] + 1) * x 0 * x 2 ^ 3) +
        4 * ((T ![1, 1, 1, 2] - 1) * x 1 ^ 3 * x 2 -
          (T ![1, 1, 1, 2] + 1) * x 1 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] - 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] - 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] - 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_of_isSignedTernaryQuartic hT]; ring

/-- General algebraic expansion of the homogeneous quartic form of any tensor satisfying
`IsSignedTernaryQuartic` around `(x 0 + x 1 - x 2) ^ 4`. -/
theorem homogForm_eq_add_add_sub_of_isSignedTernaryQuartic {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 + x 1 - x 2) ^ 4 +
        4 * ((T ![0, 0, 0, 1] - 1) * x 0 ^ 3 * x 1 -
          (T ![0, 0, 0, 1] + 1) * x 0 * x 1 ^ 3) +
        4 * ((T ![0, 0, 0, 2] + 1) * x 0 ^ 3 * x 2 -
          (T ![0, 0, 0, 2] - 1) * x 0 * x 2 ^ 3) +
        4 * ((T ![1, 1, 1, 2] + 1) * x 1 ^ 3 * x 2 -
          (T ![1, 1, 1, 2] - 1) * x 1 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] - 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_of_isSignedTernaryQuartic hT]; ring

/-- General algebraic expansion of the homogeneous quartic form of any tensor satisfying
`IsSignedTernaryQuartic` around `(x 0 - x 1 + x 2) ^ 4`. -/
theorem homogForm_eq_add_sub_add_of_isSignedTernaryQuartic {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 - x 1 + x 2) ^ 4 +
        4 * ((T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 -
          (T ![0, 0, 0, 1] - 1) * x 0 * x 1 ^ 3) +
        4 * ((T ![0, 0, 0, 2] - 1) * x 0 ^ 3 * x 2 -
          (T ![0, 0, 0, 2] + 1) * x 0 * x 2 ^ 3) +
        4 * ((T ![1, 1, 1, 2] + 1) * x 1 ^ 3 * x 2 -
          (T ![1, 1, 1, 2] - 1) * x 1 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] - 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_of_isSignedTernaryQuartic hT]; ring

/-- General algebraic expansion of the homogeneous quartic form of any tensor satisfying
`IsSignedTernaryQuartic` around `(x 1 + x 2 - x 0) ^ 4`. -/
theorem homogForm_eq_neg_add_add_of_isSignedTernaryQuartic {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 1 + x 2 - x 0) ^ 4 +
        4 * ((T ![0, 0, 0, 1] + 1) * x 0 ^ 3 * x 1 -
          (T ![0, 0, 0, 1] - 1) * x 0 * x 1 ^ 3) +
        4 * ((T ![0, 0, 0, 2] + 1) * x 0 ^ 3 * x 2 -
          (T ![0, 0, 0, 2] - 1) * x 0 * x 2 ^ 3) +
        4 * ((T ![1, 1, 1, 2] - 1) * x 1 ^ 3 * x 2 -
          (T ![1, 1, 1, 2] + 1) * x 1 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] - 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_of_isSignedTernaryQuartic hT]; ring

/-- Expansion around `(x 0 + x 1 + x 2) ^ 4` for a signed ternary quartic tensor with
`(3, 1)` signs `(-1, 1, -1)`. -/
theorem homogForm_eq_add_add_add_of_signs {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hs12 : T ![0, 0, 0, 1] = -1)
    (hs13 : T ![0, 0, 0, 2] = 1) (hs23 : T ![1, 1, 1, 2] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 + x 1 + x 2) ^ 4 - 8 * (x 0 ^ 3 * x 1 + x 0 * x 2 ^ 3 + x 1 ^ 3 * x 2) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] - 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] - 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] - 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_add_add_add_of_isSignedTernaryQuartic hT x, hs12, hs13, hs23]; ring

/-- Expansion around `(x 0 + x 1 - x 2) ^ 4` for a signed ternary quartic tensor with
`(3, 1)` signs `(-1, 1, -1)`. -/
theorem homogForm_eq_add_add_sub_of_signs {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hs12 : T ![0, 0, 0, 1] = -1)
    (hs13 : T ![0, 0, 0, 2] = 1) (hs23 : T ![1, 1, 1, 2] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 + x 1 - x 2) ^ 4 + 8 * (x 0 ^ 3 * x 2 + x 1 * x 2 ^ 3 - x 0 ^ 3 * x 1) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] - 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_add_add_sub_of_isSignedTernaryQuartic hT x, hs12, hs13, hs23]; ring

/-- Expansion around `(x 0 - x 1 + x 2) ^ 4` for a signed ternary quartic tensor with
`(3, 1)` signs `(-1, -1, -1)`. -/
theorem homogForm_eq_add_sub_add_of_neg_signs {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hs12 : T ![0, 0, 0, 1] = -1)
    (hs13 : T ![0, 0, 0, 2] = -1) (hs23 : T ![1, 1, 1, 2] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 - x 1 + x 2) ^ 4 + 8 * (x 0 * x 1 ^ 3 + x 1 * x 2 ^ 3 - x 0 ^ 3 * x 2) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] - 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_add_sub_add_of_isSignedTernaryQuartic hT x, hs12, hs13, hs23]; ring

/-- Expansion around `(x 0 - x 1 + x 2) ^ 4` for a signed ternary quartic tensor with
`(3, 1)` signs `(-1, 1, -1)`. -/
theorem homogForm_eq_add_sub_add_of_signs {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hs12 : T ![0, 0, 0, 1] = -1)
    (hs13 : T ![0, 0, 0, 2] = 1) (hs23 : T ![1, 1, 1, 2] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 0 - x 1 + x 2) ^ 4 + 8 * (x 0 * x 1 ^ 3 + x 1 * x 2 ^ 3 - x 0 * x 2 ^ 3) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] + 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] - 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_add_sub_add_of_isSignedTernaryQuartic hT x, hs12, hs13, hs23]; ring

/-- Expansion around `(x 1 + x 2 - x 0) ^ 4` for a signed ternary quartic tensor with
`(3, 1)` signs `(-1, 1, -1)`. -/
theorem homogForm_eq_neg_add_add_of_signs {T : CubicTensor 4 3 ℝ}
    (hT : IsSignedTernaryQuartic T) (hs12 : T ![0, 0, 0, 1] = -1)
    (hs13 : T ![0, 0, 0, 2] = 1) (hs23 : T ![1, 1, 1, 2] = -1) (x : Fin 3 → ℝ) :
    T.homogForm x =
      (x 1 + x 2 - x 0) ^ 4 + 8 * (x 0 ^ 3 * x 2 + x 0 * x 1 ^ 3 - x 1 ^ 3 * x 2) +
        6 * (T ![0, 0, 1, 1] - 1) * x 0 ^ 2 * x 1 ^ 2 +
        6 * (T ![0, 0, 2, 2] - 1) * x 0 ^ 2 * x 2 ^ 2 +
        6 * (T ![1, 1, 2, 2] - 1) * x 1 ^ 2 * x 2 ^ 2 +
        12 * (T ![0, 0, 1, 2] - 1) * x 0 ^ 2 * x 1 * x 2 +
        12 * (T ![0, 1, 1, 2] + 1) * x 0 * x 1 ^ 2 * x 2 +
        12 * (T ![0, 1, 2, 2] + 1) * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_eq_neg_add_add_of_isSignedTernaryQuartic hT x, hs12, hs13, hs23]; ring

/-! ### Section 2: Sharp ternary quartic inequalities and simultaneous exchangeability -/

/-- Unified `Bool`-indexed sharp ternary quartic inequality and equality characterization over all
real triples (`b = false` gives the original form and `b = true` simultaneously exchanges
`x₁ ^ 3 * x₂` with `x₁ * x₂ ^ 3`, `x₁ ^ 3 * x₃` with `x₁ * x₃ ^ 3`, and `x₂ * x₃ ^ 3` with
`x₂ ^ 3 * x₃`). -/
theorem ternary_quartic_five_ge_and_eq_iff (b : Bool) (x₁ x₂ x₃ : ℝ) :
    (8 * (if b then x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃
          else x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 ≤
        (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2)) ∧
      ((x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) =
          8 * (if b then x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃
              else x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 ↔
        x₁ = x₂ ∧ x₂ = x₃) := by
  let s₁₂ : ℝ := if b then 1 else -1
  let s₁₃ : ℝ := if b then -1 else 1
  let s₂₃ : ℝ := if b then 1 else -1
  let T := mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ (11 / 6) (11 / 6) (11 / 6) (-1) (-1) (-1)
  have hT : IsSignedTernaryQuartic T := by
    rw [isSignedTernaryQuartic_mkSignedTernaryQuartic_iff]
    cases b <;> norm_num [s₁₂, s₁₃, s₂₃]
  have hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 11 / 6 :=
    fun i j hij ↦ mkSignedTernaryQuartic_iijj_eq _ _ _ _ _ _ _ hij
  have hcfg : IsPaperCyclicNegConfig T := by
    rw [isPaperCyclicNegConfig_iff]
    cases b <;> simp [T, s₁₂, s₁₃, s₂₃]
  have hid :
      T.homogForm ![x₁, x₂, x₃] =
        (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) -
          (8 * (if b then x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃
              else x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2) := by
    rw [homogForm_mkSignedTernaryQuartic]
    cases b <;>
      simp only [s₁₂, s₁₃, s₂₃, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  have hpsd := isPosSemidef_eleven_sixths_of_isPaperCyclicNegConfig hT hc hcfg ![x₁, x₂, x₃]
  have heq := homogForm_eleven_sixths_eq_zero_iff hT hc hcfg ![x₁, x₂, x₃]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
  rw [hid] at hpsd heq
  exact ⟨by linarith, by rw [← sub_eq_zero]; exact heq⟩

/-- Sharp ternary quartic inequality with `(2, 2)` coefficient `5` over all real triples. -/
theorem ternary_quartic_five_ge (x₁ x₂ x₃ : ℝ) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 ≤
      (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  (ternary_quartic_five_ge_and_eq_iff false x₁ x₂ x₃).1

/-- Equality characterization for the sharp ternary quartic inequality with `(2, 2)`
coefficient `5`. -/
theorem ternary_quartic_five_eq_iff (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) =
        8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 ↔
      x₁ = x₂ ∧ x₂ = x₃ :=
  (ternary_quartic_five_ge_and_eq_iff false x₁ x₂ x₃).2

/-- Simultaneously exchanged sharp ternary quartic inequality with `(2, 2)` coefficient `5`. -/
theorem ternary_quartic_five_exch_ge (x₁ x₂ x₃ : ℝ) :
    8 * (x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 ≤
      (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  (ternary_quartic_five_ge_and_eq_iff true x₁ x₂ x₃).1

/-- Equality characterization for the simultaneously exchanged sharp ternary quartic inequality with
`(2, 2)` coefficient `5`. -/
theorem ternary_quartic_five_exch_eq_iff (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ - x₃) ^ 4 + 5 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) =
        8 * (x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 ↔
      x₁ = x₂ ∧ x₂ = x₃ :=
  (ternary_quartic_five_ge_and_eq_iff true x₁ x₂ x₃).2

/-- Unified `Bool`-indexed strict ternary quartic inequality with `(2, 2)` coefficient `6` for
`(x₁, x₂, x₃) ≠ (0, 0, 0)` (`b = false` gives the original form and `b = true` applies the
simultaneous monomial exchange). -/
theorem ternary_quartic_six_gt (b : Bool) {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (if b then x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃
        else x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 6 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) := by
  let s₁₂ : ℝ := if b then 1 else -1
  let s₁₃ : ℝ := if b then -1 else 1
  let s₂₃ : ℝ := if b then 1 else -1
  let T := mkSignedTernaryQuartic s₁₂ s₁₃ s₂₃ 2 2 2 (-1) (-1) (-1)
  have hT : IsSignedTernaryQuartic T := by
    rw [isSignedTernaryQuartic_mkSignedTernaryQuartic_iff]
    cases b <;> norm_num [s₁₂, s₁₃, s₂₃]
  have hc : ∀ i j : Fin 3, i ≠ j → T ![i, i, j, j] = 2 :=
    fun i j hij ↦ mkSignedTernaryQuartic_iijj_eq _ _ _ _ _ _ _ hij
  have hcfg : IsPaperCyclicNegConfig T := by
    rw [isPaperCyclicNegConfig_iff]
    cases b <;> simp [T, s₁₂, s₁₃, s₂₃]
  have hpd := isPosDef_two_of_isPaperCyclicNegConfig hT hc hcfg ![x₁, x₂, x₃]
    (vec3_ne_zero_of_tuple_ne hx)
  have hid :
      T.homogForm ![x₁, x₂, x₃] =
        (x₁ + x₂ - x₃) ^ 4 + 6 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) -
          (8 * (if b then x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃
              else x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2) := by
    rw [homogForm_mkSignedTernaryQuartic]
    cases b <;>
      simp only [s₁₂, s₁₃, s₂₃, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  rw [hid] at hpd
  linarith

/-- Base strict ternary quartic inequality with `(2, 2)` coefficient `6` for
`(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_six_gt_base {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 6 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_six_gt false hx

/-- Simultaneously exchanged strict ternary quartic inequality with `(2, 2)` coefficient `6` for
`(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_six_exch_gt {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₂ ^ 3 - x₁ * x₃ ^ 3 - x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 6 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_six_gt true hx

/-- Vector `Fin 3 → ℝ` form of the sharp ternary quartic inequality and equality characterization
with `(2, 2)` coefficient `5` (including simultaneous exchangeability). -/
theorem ternary_quartic_five_ge_and_eq_iff_vec (b : Bool) (x : Fin 3 → ℝ) :
    (8 * (if b then x 0 * x 1 ^ 3 - x 0 * x 2 ^ 3 - x 1 ^ 3 * x 2
          else x 0 ^ 3 * x 1 - x 0 ^ 3 * x 2 - x 1 * x 2 ^ 3) + 24 * x 0 * x 1 * x 2 ^ 2 ≤
        (x 0 + x 1 - x 2) ^ 4 +
          5 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2)) ∧
      ((x 0 + x 1 - x 2) ^ 4 +
            5 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) =
          8 * (if b then x 0 * x 1 ^ 3 - x 0 * x 2 ^ 3 - x 1 ^ 3 * x 2
              else x 0 ^ 3 * x 1 - x 0 ^ 3 * x 2 - x 1 * x 2 ^ 3) + 24 * x 0 * x 1 * x 2 ^ 2 ↔
        x 0 = x 1 ∧ x 1 = x 2) :=
  ternary_quartic_five_ge_and_eq_iff b (x 0) (x 1) (x 2)

/-- Vector `Fin 3 → ℝ` form of the strict ternary quartic inequality with `(2, 2)` coefficient `6`
for `x ≠ 0` (including simultaneous exchangeability). -/
theorem ternary_quartic_six_gt_vec (b : Bool) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    8 * (if b then x 0 * x 1 ^ 3 - x 0 * x 2 ^ 3 - x 1 ^ 3 * x 2
        else x 0 ^ 3 * x 1 - x 0 ^ 3 * x 2 - x 1 * x 2 ^ 3) + 24 * x 0 * x 1 * x 2 ^ 2 <
      (x 0 + x 1 - x 2) ^ 4 +
        6 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) :=
  ternary_quartic_six_gt b (tuple_ne_of_vec3_ne hx)

/-! ### Section 3: Strict ternary quartic inequalities and independent monomer exchanges -/

/-- Full `2 ^ 3 = 8` exchange family for `(x₁ + x₂ + x₃) ^ 4` with `(2, 2)` coefficient `9` on
`(x₁, x₂, x₃) ≠ (0, 0, 0)`, covering every independent and combined exchange of `x₁ ^ 3 * x₂ ↔
x₁ * x₂ ^ 3`, `x₁ * x₃ ^ 3 ↔ x₁ ^ 3 * x₃`, and `x₂ ^ 3 * x₃ ↔ x₂ * x₃ ^ 3`. -/
theorem ternary_quartic_nine_pos_gt_family (e₁₂ e₁₃ e₂₃ : Bool)
    {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * ((if e₁₃ then x₁ ^ 3 * x₃ else x₁ * x₃ ^ 3) +
        (if e₁₂ then x₁ * x₂ ^ 3 else x₁ ^ 3 * x₂) +
        (if e₂₃ then x₂ * x₃ ^ 3 else x₂ ^ 3 * x₃)) <
      (x₁ + x₂ + x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) := by
  have hpos := homogForm_five_halves_pos_of_bools e₁₂ e₁₃ e₂₃ 1 1 1
    (Or.inl ⟨rfl, rfl, rfl⟩) (vec3_ne_zero_of_tuple_ne hx)
  rw [homogForm_bool_signs_eval] at hpos
  refine sub_pos.mp (lt_of_lt_of_eq hpos ?_)
  cases e₁₂ <;> cases e₁₃ <;> cases e₂₃ <;> norm_num <;> ring

/-- Full `2 ^ 3 = 8` exchange family for `(x₁ + x₂ + x₃) ^ 4` with `(2, 2)` coefficient `10` and
`24 * x₁ * x₂ * x₃ ^ 2` on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_ten_pos_gt_family (e₁₂ e₁₃ e₂₃ : Bool)
    {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * ((if e₁₃ then x₁ ^ 3 * x₃ else x₁ * x₃ ^ 3) +
        (if e₁₂ then x₁ * x₂ ^ 3 else x₁ ^ 3 * x₂) +
        (if e₂₃ then x₂ * x₃ ^ 3 else x₂ ^ 3 * x₃)) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) := by
  have hpos := homogForm_eight_thirds_pos_of_bools e₁₂ e₁₃ e₂₃ 1 1 (-1)
    (by norm_num) (by norm_num) (by norm_num) (vec3_ne_zero_of_tuple_ne hx)
  rw [homogForm_bool_signs_eval] at hpos
  refine sub_pos.mp (lt_of_lt_of_eq hpos ?_)
  cases e₁₂ <;> cases e₁₃ <;> cases e₂₃ <;> norm_num <;> ring

/-- Full `2 ^ 3 = 8` exchange family for `(x₁ + x₂ - x₃) ^ 4` with `(2, 2)` coefficient `10` and
`24 * x₁ * x₂ * x₃ ^ 2` on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_ten_neg_gt_family (e₁₂ e₁₃ e₂₃ : Bool)
    {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * ((if e₁₂ then x₁ * x₂ ^ 3 else x₁ ^ 3 * x₂) -
        (if e₁₃ then x₁ * x₃ ^ 3 else x₁ ^ 3 * x₃) -
        (if e₂₃ then x₂ ^ 3 * x₃ else x₂ * x₃ ^ 3)) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) := by
  have hpos := homogForm_eight_thirds_pos_of_bools e₁₂ e₁₃ e₂₃ (-1) (-1) (-1)
    (by norm_num) (by norm_num) (by norm_num) (vec3_ne_zero_of_tuple_ne hx)
  rw [homogForm_bool_signs_eval] at hpos
  refine sub_pos.mp (lt_of_lt_of_eq hpos ?_)
  cases e₁₂ <;> cases e₁₃ <;> cases e₂₃ <;> norm_num <;> ring

/-- Full `2 ^ 3 = 8` exchange family for `(x₁ + x₂ - x₃) ^ 4` with `(2, 2)` coefficient `9` on
`(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_nine_neg_gt_family (e₁₂ e₁₃ e₂₃ : Bool)
    {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * ((if e₁₂ then x₁ * x₂ ^ 3 else x₁ ^ 3 * x₂) -
        (if e₁₃ then x₁ * x₃ ^ 3 else x₁ ^ 3 * x₃) -
        (if e₂₃ then x₂ ^ 3 * x₃ else x₂ * x₃ ^ 3)) <
      (x₁ + x₂ - x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) := by
  have hpos := homogForm_five_halves_pos_of_bools e₁₂ e₁₃ e₂₃ (-1) (-1) 1
    (Or.inr ⟨rfl, rfl, rfl⟩) (vec3_ne_zero_of_tuple_ne hx)
  rw [homogForm_bool_signs_eval] at hpos
  refine sub_pos.mp (lt_of_lt_of_eq hpos ?_)
  cases e₁₂ <;> cases e₁₃ <;> cases e₂₃ <;> norm_num <;> ring

/-- Base strict ternary quartic inequality for `(x₁ + x₂ + x₃) ^ 4` with `(2, 2)` coefficient `9`
on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_nine_pos_gt {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ ^ 3 * x₂ + x₂ ^ 3 * x₃) <
      (x₁ + x₂ + x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_pos_gt_family false false false hx

/-- Single exchange of `x₁ ^ 3 * x₂` and `x₁ * x₂ ^ 3` in `ternary_quartic_nine_pos_gt`. -/
theorem ternary_quartic_nine_pos_gt_exch12 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ * x₂ ^ 3 + x₂ ^ 3 * x₃) <
      (x₁ + x₂ + x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_pos_gt_family true false false hx

/-- Single exchange of `x₁ * x₃ ^ 3` and `x₁ ^ 3 * x₃` in `ternary_quartic_nine_pos_gt`. -/
theorem ternary_quartic_nine_pos_gt_exch13 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₃ + x₁ ^ 3 * x₂ + x₂ ^ 3 * x₃) <
      (x₁ + x₂ + x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_pos_gt_family false true false hx

/-- Single exchange of `x₂ ^ 3 * x₃` and `x₂ * x₃ ^ 3` in `ternary_quartic_nine_pos_gt`. -/
theorem ternary_quartic_nine_pos_gt_exch23 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ ^ 3 * x₂ + x₂ * x₃ ^ 3) <
      (x₁ + x₂ + x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_pos_gt_family false false true hx

/-- Base strict ternary quartic inequality for `(x₁ + x₂ + x₃) ^ 4` with `(2, 2)` coefficient
`10` and `24 * x₁ * x₂ * x₃ ^ 2` on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_ten_pos_gt {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ ^ 3 * x₂ + x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_pos_gt_family false false false hx

/-- Single exchange of `x₁ ^ 3 * x₂` and `x₁ * x₂ ^ 3` in `ternary_quartic_ten_pos_gt`. -/
theorem ternary_quartic_ten_pos_gt_exch12 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ * x₂ ^ 3 + x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_pos_gt_family true false false hx

/-- Single exchange of `x₁ * x₃ ^ 3` and `x₁ ^ 3 * x₃` in `ternary_quartic_ten_pos_gt`. -/
theorem ternary_quartic_ten_pos_gt_exch13 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₃ + x₁ ^ 3 * x₂ + x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_pos_gt_family false true false hx

/-- Single exchange of `x₂ ^ 3 * x₃` and `x₂ * x₃ ^ 3` in `ternary_quartic_ten_pos_gt`. -/
theorem ternary_quartic_ten_pos_gt_exch23 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₃ ^ 3 + x₁ ^ 3 * x₂ + x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ + x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_pos_gt_family false false true hx

/-- Base strict ternary quartic inequality for `(x₁ + x₂ - x₃) ^ 4` with `(2, 2)` coefficient
`10` and `24 * x₁ * x₂ * x₃ ^ 2` on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_ten_neg_gt {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_neg_gt_family false false false hx

/-- Single exchange of `x₁ ^ 3 * x₂` and `x₁ * x₂ ^ 3` in `ternary_quartic_ten_neg_gt`. -/
theorem ternary_quartic_ten_neg_gt_exch12 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₂ ^ 3 - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_neg_gt_family true false false hx

/-- Single exchange of `x₁ ^ 3 * x₃` and `x₁ * x₃ ^ 3` in `ternary_quartic_ten_neg_gt`. -/
theorem ternary_quartic_ten_neg_gt_exch13 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ * x₃ ^ 3 - x₂ * x₃ ^ 3) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_neg_gt_family false true false hx

/-- Single exchange of `x₂ * x₃ ^ 3` and `x₂ ^ 3 * x₃` in `ternary_quartic_ten_neg_gt`. -/
theorem ternary_quartic_ten_neg_gt_exch23 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ ^ 3 * x₃) + 24 * x₁ * x₂ * x₃ ^ 2 <
      (x₁ + x₂ - x₃) ^ 4 + 10 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_ten_neg_gt_family false false true hx

/-- Base strict ternary quartic inequality for `(x₁ + x₂ - x₃) ^ 4` with `(2, 2)` coefficient `9`
on `(x₁, x₂, x₃) ≠ (0, 0, 0)`. -/
theorem ternary_quartic_nine_neg_gt {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) <
      (x₁ + x₂ - x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_neg_gt_family false false false hx

/-- Single exchange of `x₁ ^ 3 * x₂` and `x₁ * x₂ ^ 3` in `ternary_quartic_nine_neg_gt`. -/
theorem ternary_quartic_nine_neg_gt_exch12 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ * x₂ ^ 3 - x₁ ^ 3 * x₃ - x₂ * x₃ ^ 3) <
      (x₁ + x₂ - x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_neg_gt_family true false false hx

/-- Single exchange of `x₁ ^ 3 * x₃` and `x₁ * x₃ ^ 3` in `ternary_quartic_nine_neg_gt`. -/
theorem ternary_quartic_nine_neg_gt_exch13 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ * x₃ ^ 3 - x₂ * x₃ ^ 3) <
      (x₁ + x₂ - x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_neg_gt_family false true false hx

/-- Single exchange of `x₂ * x₃ ^ 3` and `x₂ ^ 3 * x₃` in `ternary_quartic_nine_neg_gt`. -/
theorem ternary_quartic_nine_neg_gt_exch23 {x₁ x₂ x₃ : ℝ} (hx : (x₁, x₂, x₃) ≠ (0, 0, 0)) :
    8 * (x₁ ^ 3 * x₂ - x₁ ^ 3 * x₃ - x₂ ^ 3 * x₃) <
      (x₁ + x₂ - x₃) ^ 4 + 9 * (x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) :=
  ternary_quartic_nine_neg_gt_family false false true hx

/-- Vector `Fin 3 → ℝ` form of `ternary_quartic_nine_pos_gt_family`. -/
theorem ternary_quartic_nine_pos_gt_family_vec (e₁₂ e₁₃ e₂₃ : Bool)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    8 * ((if e₁₃ then x 0 ^ 3 * x 2 else x 0 * x 2 ^ 3) +
        (if e₁₂ then x 0 * x 1 ^ 3 else x 0 ^ 3 * x 1) +
        (if e₂₃ then x 1 * x 2 ^ 3 else x 1 ^ 3 * x 2)) <
      (x 0 + x 1 + x 2) ^ 4 + 9 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) :=
  ternary_quartic_nine_pos_gt_family e₁₂ e₁₃ e₂₃ (tuple_ne_of_vec3_ne hx)

/-- Vector `Fin 3 → ℝ` form of `ternary_quartic_ten_pos_gt_family`. -/
theorem ternary_quartic_ten_pos_gt_family_vec (e₁₂ e₁₃ e₂₃ : Bool)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    8 * ((if e₁₃ then x 0 ^ 3 * x 2 else x 0 * x 2 ^ 3) +
        (if e₁₂ then x 0 * x 1 ^ 3 else x 0 ^ 3 * x 1) +
        (if e₂₃ then x 1 * x 2 ^ 3 else x 1 ^ 3 * x 2)) + 24 * x 0 * x 1 * x 2 ^ 2 <
      (x 0 + x 1 + x 2) ^ 4 + 10 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) :=
  ternary_quartic_ten_pos_gt_family e₁₂ e₁₃ e₂₃ (tuple_ne_of_vec3_ne hx)

/-- Vector `Fin 3 → ℝ` form of `ternary_quartic_ten_neg_gt_family`. -/
theorem ternary_quartic_ten_neg_gt_family_vec (e₁₂ e₁₃ e₂₃ : Bool)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    8 * ((if e₁₂ then x 0 * x 1 ^ 3 else x 0 ^ 3 * x 1) -
        (if e₁₃ then x 0 * x 2 ^ 3 else x 0 ^ 3 * x 2) -
        (if e₂₃ then x 1 ^ 3 * x 2 else x 1 * x 2 ^ 3)) + 24 * x 0 * x 1 * x 2 ^ 2 <
      (x 0 + x 1 - x 2) ^ 4 + 10 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) :=
  ternary_quartic_ten_neg_gt_family e₁₂ e₁₃ e₂₃ (tuple_ne_of_vec3_ne hx)

/-- Vector `Fin 3 → ℝ` form of `ternary_quartic_nine_neg_gt_family`. -/
theorem ternary_quartic_nine_neg_gt_family_vec (e₁₂ e₁₃ e₂₃ : Bool)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    8 * ((if e₁₂ then x 0 * x 1 ^ 3 else x 0 ^ 3 * x 1) -
        (if e₁₃ then x 0 * x 2 ^ 3 else x 0 ^ 3 * x 2) -
        (if e₂₃ then x 1 ^ 3 * x 2 else x 1 * x 2 ^ 3)) <
      (x 0 + x 1 - x 2) ^ 4 + 9 * (x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2) :=
  ternary_quartic_nine_neg_gt_family e₁₂ e₁₃ e₂₃ (tuple_ne_of_vec3_ne hx)

end Papers.arxiv_2406_04010
