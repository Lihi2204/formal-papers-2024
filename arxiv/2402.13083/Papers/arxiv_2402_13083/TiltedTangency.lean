module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregor Dolinar, Dijana Ilišević, Bojan
   Kuzma, Janko Marovt, "Bi-monotone maps on the set of all variance-covariance matrices with
   respect to minus partial order", arXiv:2402.13083 (v1), https://arxiv.org/abs/2402.13083,
   DOI: https://doi.org/10.1016/j.laa.2024.10.025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2402_13083.ConcentricEllipses

/-!
# Tilted Tangency and Circle-Image Formulas (`arXiv:2402.13083v1`, Section 3 Part 2a)

This module builds on `Papers.arxiv_2402_13083.ConcentricEllipses` to formalize the first half
of Section 3 Part 2 (lines 674–1006) of G. Dolinar, D. Ilišević, B. Kuzma, and J. Marovt,
*"Bi-monotone maps on the set of all variance-covariance matrices with respect to minus partial
order"* (`arXiv:2402.13083v1`, `MPO-PSD1.tex`): vertical and
horizontal intersections of symmetrically tilted unit-touching ellipses (Steps 4–9), the
four-ellipse parameter determination lemma (Lemma 3.6), and circle-image and axis-preservation
properties for `0 < ρ < 1` (Steps 1–9). All results in this module are proved under standard Lean
axioms.

## Main declarations

- **Vertical and horizontal tilted-ellipse intersections (Steps 4–9)**:
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_inter_vertical`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_inter_horizontal`,
  `Papers.arxiv_2402_13083.tiltedTouchParam_diagonal_neg`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_inter_vertical`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_inter_horizontal`.
- **Four-ellipse parameter determination (Lemma 3.6)**:
  `Papers.arxiv_2402_13083.existsUnique_tiltedUnitEllipse_inter_axis`,
  `Papers.arxiv_2402_13083.div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches`,
  `Papers.arxiv_2402_13083.eq_params_of_touches_tiltedUnitEllipses`,
  `Papers.arxiv_2402_13083.exists_touches_tiltedUnitEllipses_pi_div_four_ne_params`.
- **Circle-image and axis-preservation lemmas (Steps 1–9)**:
  `Papers.arxiv_2402_13083.posDef_two_iff`,
  `Papers.arxiv_2402_13083.preserves_containment_of_unitCircle_int_eq`,
  `Papers.arxiv_2402_13083.image_inner_tilted_of_unit_action`,
  `Papers.arxiv_2402_13083.circle_image_standard_and_axis_invariant`,
  `Papers.arxiv_2402_13083.unitCircle_diag_angle_image`,
  `Papers.arxiv_2402_13083.tilted_touches_circle_and_unit`.

## Source correspondence

- Steps 4–9, `\label{eq:phi}` (lines 694–947):
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_inter_vertical`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_inter_horizontal`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_inter_vertical`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_inter_horizontal`.
- `\label{lem:ellipse}`, `\label{eq:ab}` (lines 950–987):
  `Papers.arxiv_2402_13083.existsUnique_tiltedUnitEllipse_inter_axis`,
  `Papers.arxiv_2402_13083.div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches`,
  `Papers.arxiv_2402_13083.eq_params_of_touches_tiltedUnitEllipses`,
  `Papers.arxiv_2402_13083.exists_touches_tiltedUnitEllipses_pi_div_four_ne_params`.
- Steps 1–3 (lines 674–693):
  `Papers.arxiv_2402_13083.preserves_containment_of_unitCircle_int_eq`,
  `Papers.arxiv_2402_13083.circle_image_standard_and_axis_invariant`.

## Formalization Notes

- Note 3 (`README.md#formalization-notes` Erratum 3; closing remark `\label{eq:ab}` in the proof of
  Lemma 3.6, lines
  981–986 of `arXiv:2402.13083v1`): canceling `1 - tan² φ` at a single angle `φ ∈ (0, π / 2)` to
  conclude `a = a₀ (1 + t²) - t²` and `b = b₀ (1 + t²) - t²` requires `φ ≠ π / 4`
  (`Papers.arxiv_2402_13083.eq_params_of_touches_tiltedUnitEllipses`), because at `φ = π / 4` the
  four tilted ellipses coincide in pairs and admit non-circular touching standard ellipses such as
  `4 x² + (5 / 2) y² = 1` for `a₀ = b₀ = 2, γ = 1`
  (`Papers.arxiv_2402_13083.exists_touches_tiltedUnitEllipses_pi_div_four_ne_params`). The main
  statement of Lemma 3.6
  (`Papers.arxiv_2402_13083.div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches`) holds
  as stated.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix Set
open scoped Matrix

/-! ### 1. Vertical and horizontal intersections of symmetrically tilted ellipses -/

private lemma vec2_ext_iff {x y : Fin 2 → ℝ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma dotProduct_of_symm_mulVec (a b c : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Matrix.of ![![a, b], ![b, c]] *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, cons_val_zero, cons_val_one]
  ring

private lemma dotProduct_diagonal_mulVec (a b : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero, cons_val_one]
  ring

private lemma posDef_diagonal_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> assumption

private lemma norm_toLp_two_sq (x : Fin 2 → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, dotProduct, sq]

private lemma planarEllipse_diagonal_subset_int_one {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    planarEllipse (Matrix.diagonal ![a, b]) ⊆ planarEllipseInt 1 := by
  have hQ := posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb)
  rw [planarEllipse_subset_int_one_iff_sub_one_posDef hQ]
  have hd : Matrix.diagonal ![a, b] - 1 = Matrix.diagonal ![a - 1, b - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd]; exact posDef_diagonal_two (sub_pos.mpr ha) (sub_pos.mpr hb)

private lemma planarEllipse_inter_vertical_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h11 : 0 < M 1 1) :
    let y := 1 / Real.sqrt (M 1 1)
    planarEllipse M ∩ {x | x 0 = 0} = {![0, y], ![0, -y]} := by
  intro y
  have hy2 : M 1 1 * y ^ 2 = 1 := by
    dsimp [y]; rw [div_pow, one_pow, Real.sq_sqrt h11.le, mul_one_div_cancel h11.ne']
  ext x; simp only [Set.mem_inter_iff, mem_planarEllipse_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, vec2_ext_iff, cons_val_zero, cons_val_one]
  refine ⟨fun ⟨hm, hx0⟩ ↦ ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, mulVec, hx0, mul_zero, zero_mul, zero_add] at hm
    have hsq : x 1 ^ 2 = y ^ 2 := by
      apply mul_left_cancel₀ h11.ne'
      calc M 1 1 * x 1 ^ 2 = x 1 * (M 1 1 * x 1) := by ring
        _ = M 1 1 * y ^ 2 := hm.trans hy2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · exact Or.inl ⟨hx0, h1⟩
    · exact Or.inr ⟨hx0, h1⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩) <;> refine ⟨?_, hx0⟩ <;>
      simp only [dotProduct, Fin.sum_univ_two, mulVec, hx0, hx1, mul_zero, zero_mul, zero_add]
    · linear_combination hy2
    · linear_combination hy2

private lemma planarEllipse_inter_horizontal_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 < M 0 0) :
    let h := 1 / Real.sqrt (M 0 0)
    planarEllipse M ∩ {x | x 1 = 0} = {![h, 0], ![-h, 0]} := by
  intro h
  have hh2 : M 0 0 * h ^ 2 = 1 := by
    dsimp [h]; rw [div_pow, one_pow, Real.sq_sqrt h00.le, mul_one_div_cancel h00.ne']
  ext x; simp only [Set.mem_inter_iff, mem_planarEllipse_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, vec2_ext_iff, cons_val_zero, cons_val_one]
  refine ⟨fun ⟨hm, hx1⟩ ↦ ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, mulVec, hx1, mul_zero, zero_mul, add_zero] at hm
    have hsq : x 0 ^ 2 = h ^ 2 := by
      apply mul_left_cancel₀ h00.ne'
      calc M 0 0 * x 0 ^ 2 = x 0 * (M 0 0 * x 0) := by ring
        _ = M 0 0 * h ^ 2 := hm.trans hh2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
    · exact Or.inl ⟨h0, hx1⟩
    · exact Or.inr ⟨h0, hx1⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩) <;> refine ⟨?_, hx1⟩ <;>
      simp only [dotProduct, Fin.sum_univ_two, mulVec, hx0, hx1, mul_zero, zero_mul, add_zero]
    · linear_combination hh2
    · linear_combination hh2

private lemma inter_axis_of_both_eq {E₁ E₂ A S : Set (Fin 2 → ℝ)}
    (h₁ : E₁ ∩ A = S) (h₂ : E₂ ∩ A = S) : E₁ ∩ E₂ ∩ A = S := by
  ext x; simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨⟨hx1, _⟩, hxA⟩ ↦ h₁ ▸ ⟨hx1, hxA⟩,
    fun hxS ↦ ⟨⟨(h₁ ▸ hxS).1, (h₂ ▸ hxS).1⟩, (h₁ ▸ hxS).2⟩⟩

private lemma tilted_diag_pos_one_one {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    0 < r * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
  rcases eq_or_ne (Real.cos φ) 0 with hc | hc
  · have hs : Real.sin φ ^ 2 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq φ - Real.cos φ * hc
    rw [hc, sq, mul_zero, mul_zero, zero_add, hs]; exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero hc)) (sq_nonneg _)

private lemma tilted_diag_pos_zero_zero {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    0 < r * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by
  rcases eq_or_ne (Real.sin φ) 0 with hs | hs
  · have hc : Real.cos φ ^ 2 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq φ - Real.sin φ * hs
    rw [hs, sq, mul_zero, mul_zero, zero_add, hc]; exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg (mul_pos hr (sq_pos_of_ne_zero hs)) (sq_nonneg _)

/-- Vertical-axis intersection of the symmetrically tilted ellipses
`tiltedUnitEllipseMatrix (±φ) r` for `0 < r`. -/
theorem tiltedUnitEllipseMatrix_inter_vertical {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    let y := 1 / Real.sqrt (r * Real.cos φ ^ 2 + Real.sin φ ^ 2)
    planarEllipse (tiltedUnitEllipseMatrix φ r) ∩
      planarEllipse (tiltedUnitEllipseMatrix (-φ) r) ∩ {x | x 0 = 0} =
      {![0, y], ![0, -y]} := by
  have h11 : ∀ θ : ℝ, tiltedUnitEllipseMatrix θ r 1 1 = r * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
    fun θ ↦ by
      rw [tiltedUnitEllipseMatrix_eq_of]
      simp only [of_apply, cons_val_one, cons_val_zero]
      linear_combination -Real.sin_sq_add_cos_sq θ
  have hneg : r * Real.cos (-φ) ^ 2 + Real.sin (-φ) ^ 2 =
      r * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by rw [Real.cos_neg, Real.sin_neg, neg_sq]
  have hp := tilted_diag_pos_one_one hr φ
  have h_pos := planarEllipse_inter_vertical_of_pos (M := tiltedUnitEllipseMatrix φ r) (h11 φ ▸ hp)
  have h_neg := planarEllipse_inter_vertical_of_pos (M := tiltedUnitEllipseMatrix (-φ) r)
    (by rw [h11 (-φ), hneg]; exact hp)
  dsimp only at h_pos h_neg ⊢
  rw [h11 φ] at h_pos; rw [h11 (-φ), hneg] at h_neg
  exact inter_axis_of_both_eq h_pos h_neg

/-- Horizontal-axis intersection of the symmetrically tilted ellipses
`tiltedUnitEllipseMatrix (±ψ) r` for `0 < r`. -/
theorem tiltedUnitEllipseMatrix_inter_horizontal {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    let h := 1 / Real.sqrt (r * Real.sin ψ ^ 2 + Real.cos ψ ^ 2)
    planarEllipse (tiltedUnitEllipseMatrix ψ r) ∩
      planarEllipse (tiltedUnitEllipseMatrix (-ψ) r) ∩ {x | x 1 = 0} =
      {![h, 0], ![-h, 0]} := by
  have h00 : ∀ θ : ℝ, tiltedUnitEllipseMatrix θ r 0 0 = r * Real.sin θ ^ 2 + Real.cos θ ^ 2 :=
    fun θ ↦ by
      rw [tiltedUnitEllipseMatrix_eq_of]
      simp only [of_apply, cons_val_zero]
      linear_combination -Real.sin_sq_add_cos_sq θ
  have hneg : r * Real.sin (-ψ) ^ 2 + Real.cos (-ψ) ^ 2 =
      r * Real.sin ψ ^ 2 + Real.cos ψ ^ 2 := by rw [Real.sin_neg, Real.cos_neg, neg_sq]
  have hp := tilted_diag_pos_zero_zero hr ψ
  have h_pos := planarEllipse_inter_horizontal_of_pos (M := tiltedUnitEllipseMatrix ψ r)
    (h00 ψ ▸ hp)
  have h_neg := planarEllipse_inter_horizontal_of_pos (M := tiltedUnitEllipseMatrix (-ψ) r)
    (by rw [h00 (-ψ), hneg]; exact hp)
  dsimp only at h_pos h_neg ⊢
  rw [h00 ψ] at h_pos; rw [h00 (-ψ), hneg] at h_neg
  exact inter_axis_of_both_eq h_pos h_neg

/-- For any positive-definite diagonal matrix `Q = diag(a, b)`, the touching parameter
`tiltedTouchParam hQ` is even in the angle `φ`. -/
theorem tiltedTouchParam_diagonal_neg {a b : ℝ} (hQ : (Matrix.diagonal ![a, b]).PosDef) (φ : ℝ) :
    tiltedTouchParam hQ (-φ) = tiltedTouchParam hQ φ := by
  rw [tiltedTouchParam_def, tiltedTouchParam_def]
  have h00 : ∀ θ : ℝ, ((rot2 θ)ᵀ * Matrix.diagonal ![a, b] * rot2 θ) 0 0 =
      a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 := fun θ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h11 : ∀ θ : ℝ, ((rot2 θ)ᵀ * Matrix.diagonal ![a, b] * rot2 θ) 1 1 =
      a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2 := fun θ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have h01 : ∀ θ : ℝ, ((rot2 θ)ᵀ * Matrix.diagonal ![a, b] * rot2 θ) 0 1 *
      ((rot2 θ)ᵀ * Matrix.diagonal ![a, b] * rot2 θ) 1 0 =
      (a - b) ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := fun θ ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [h00, h11, h01, h00, h11, h01, Real.sin_neg, Real.cos_neg, neg_sq]

/-- Vertical-axis intersection of the symmetrically tilted unit-touching ellipses at angles
`± arctan(γ tan φ)` touching `planarEllipse (diag(a, b))` (`1 < a`, `1 < b`, `0 < γ`,
`φ ∈ (0, π / 2)`). -/
theorem tiltedUnitEllipseMatrix_tiltedTouchParam_inter_vertical
    {a b γ : ℝ} (ha : 1 < a) (hb : 1 < b) (hQ : (Matrix.diagonal ![a, b]).PosDef) (hγ : 0 < γ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let ψ₁ := Real.arctan (γ * Real.tan φ)
    let r₁ := tiltedTouchParam hQ ψ₁
    let v := Real.sqrt ((a - 1) + (b - 1) * γ ^ 2 * Real.tan φ ^ 2) /
      Real.sqrt ((a - 1) * b + (b - 1) * γ ^ 2 * Real.tan φ ^ 2)
    planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁) ∩
      planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁) ∩ {x | x 0 = 0} =
      {![0, v], ![0, -v]} := by
  intro ψ₁ r₁ v
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hψ₁ : ψ₁ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (mul_pos hγ htan), Real.arctan_lt_pi_div_two _⟩
  have hr₁_gt : 1 < r₁ :=
    (existsUnique_tiltedUnitEllipse_touching hQ (planarEllipse_diagonal_subset_int_one ha hb)
      ψ₁).2.1
  have hmat := tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal ha hb hQ hψ₁
  have h11_lhs : tiltedUnitEllipseMatrix ψ₁ r₁ 1 1 =
      r₁ * Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2 := by
    rw [tiltedUnitEllipseMatrix_eq_of]; simp only [of_apply, cons_val_one, cons_val_zero]
    linear_combination -Real.sin_sq_add_cos_sq ψ₁
  have hnum : 0 < (a - 1) * b + (b - 1) * γ ^ 2 * Real.tan φ ^ 2 :=
    add_pos (mul_pos (sub_pos.mpr ha) (zero_lt_one.trans hb)) (by positivity)
  have h11_rhs : tiltedUnitEllipseMatrix ψ₁ r₁ 1 1 =
      ((a - 1) * b + (b - 1) * γ ^ 2 * Real.tan φ ^ 2) /
        ((a - 1) + (b - 1) * γ ^ 2 * Real.tan φ ^ 2) := by
    change tiltedUnitEllipseMatrix ψ₁ (tiltedTouchParam hQ ψ₁) 1 1 = _
    rw [hmat]
    simp only [Matrix.smul_apply, of_apply, cons_val_one, cons_val_zero,
      smul_eq_mul, ψ₁, Real.tan_arctan]
    ring
  have hval : 1 / Real.sqrt (r₁ * Real.cos ψ₁ ^ 2 + Real.sin ψ₁ ^ 2) = v := by
    rw [← h11_lhs, h11_rhs, Real.sqrt_div hnum.le, one_div_div]
  simpa only [hval] using tiltedUnitEllipseMatrix_inter_vertical (zero_lt_one.trans hr₁_gt) ψ₁

/-- Horizontal-axis intersection of the symmetrically tilted unit-touching ellipses at angles
`± arctan(γ (tan φ)⁻¹)` touching `planarEllipse (diag(a, b))` (`1 < a`, `1 < b`, `0 < γ`,
`φ ∈ (0, π / 2)`). -/
theorem tiltedUnitEllipseMatrix_tiltedTouchParam_inter_horizontal
    {a b γ : ℝ} (ha : 1 < a) (hb : 1 < b) (hQ : (Matrix.diagonal ![a, b]).PosDef) (hγ : 0 < γ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
    let r₂ := tiltedTouchParam hQ ψ₂
    let h := Real.sqrt ((a - 1) + (b - 1) * γ ^ 2 * (Real.tan φ)⁻¹ ^ 2) /
      Real.sqrt ((a - 1) + a * (b - 1) * γ ^ 2 * (Real.tan φ)⁻¹ ^ 2)
    planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂) ∩
      planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂) ∩ {x | x 1 = 0} =
      {![h, 0], ![-h, 0]} := by
  intro ψ₂ r₂ h
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hψ₂ : ψ₂ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (mul_pos hγ (inv_pos.mpr htan)), Real.arctan_lt_pi_div_two _⟩
  have hr₂_gt : 1 < r₂ :=
    (existsUnique_tiltedUnitEllipse_touching hQ (planarEllipse_diagonal_subset_int_one ha hb)
      ψ₂).2.1
  have hmat := tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal ha hb hQ hψ₂
  have h00_lhs : tiltedUnitEllipseMatrix ψ₂ r₂ 0 0 =
      r₂ * Real.sin ψ₂ ^ 2 + Real.cos ψ₂ ^ 2 := by
    rw [tiltedUnitEllipseMatrix_eq_of]; simp only [of_apply, cons_val_zero]
    linear_combination -Real.sin_sq_add_cos_sq ψ₂
  have hnum : 0 < (a - 1) + a * (b - 1) * γ ^ 2 * (Real.tan φ)⁻¹ ^ 2 :=
    add_pos (sub_pos.mpr ha) (by
      have ha' : 0 < a := zero_lt_one.trans ha
      have hb' : 0 < b - 1 := sub_pos.mpr hb
      positivity)
  have h00_rhs : tiltedUnitEllipseMatrix ψ₂ r₂ 0 0 =
      ((a - 1) + a * (b - 1) * γ ^ 2 * (Real.tan φ)⁻¹ ^ 2) /
        ((a - 1) + (b - 1) * γ ^ 2 * (Real.tan φ)⁻¹ ^ 2) := by
    change tiltedUnitEllipseMatrix ψ₂ (tiltedTouchParam hQ ψ₂) 0 0 = _
    rw [hmat]
    simp only [Matrix.smul_apply, of_apply, cons_val_zero,
      smul_eq_mul, ψ₂, Real.tan_arctan]
    ring
  have hval : 1 / Real.sqrt (r₂ * Real.sin ψ₂ ^ 2 + Real.cos ψ₂ ^ 2) = h := by
    rw [← h00_lhs, h00_rhs, Real.sqrt_div hnum.le, one_div_div]
  simpa only [hval] using tiltedUnitEllipseMatrix_inter_horizontal (zero_lt_one.trans hr₂_gt) ψ₂

/-! ### 2. Four-ellipse parameter determination -/

private lemma tilted_vertical_param_iff {b₀ ψ r : ℝ} (hb₀ : 1 < b₀)
    (hcos : Real.cos ψ ≠ 0) :
    ![0, 1 / Real.sqrt b₀] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ r) ↔
      r = 1 + (b₀ - 1) / Real.cos ψ ^ 2 := by
  have hb₀_pos : 0 < b₀ := zero_lt_one.trans hb₀
  have hc2 : Real.cos ψ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [mem_planarEllipse_iff, tiltedUnitEllipseMatrix_eq_of, dotProduct_of_symm_mulVec]
  simp only [cons_val_zero, cons_val_one, sq (0 : ℝ), mul_zero, zero_mul, zero_add]
  rw [div_pow, one_pow, Real.sq_sqrt hb₀_pos.le]
  constructor
  · intro h
    field_simp [hb₀_pos.ne'] at h
    have hsub : r - 1 = (b₀ - 1) / Real.cos ψ ^ 2 := (eq_div_iff hc2).mpr (by linarith)
    linarith
  · rintro rfl; field_simp [hc2, hb₀_pos.ne']; ring

private lemma tilted_horizontal_param_iff {a₀ ψ r : ℝ} (ha₀ : 1 < a₀)
    (hsin : Real.sin ψ ≠ 0) :
    ![1 / Real.sqrt a₀, 0] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ r) ↔
      r = 1 + (a₀ - 1) / Real.sin ψ ^ 2 := by
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀
  have hs2 : Real.sin ψ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [mem_planarEllipse_iff, tiltedUnitEllipseMatrix_eq_of, dotProduct_of_symm_mulVec]
  simp only [cons_val_zero, cons_val_one, sq (0 : ℝ), mul_zero, add_zero]
  rw [div_pow, one_pow, Real.sq_sqrt ha₀_pos.le]
  constructor
  · intro h
    field_simp [ha₀_pos.ne'] at h
    have hsub : r - 1 = (a₀ - 1) / Real.sin ψ ^ 2 := (eq_div_iff hs2).mpr (by linarith)
    linarith
  · rintro rfl; field_simp [hs2, ha₀_pos.ne']; ring

/-- For `1 < a₀`, `1 < b₀`, `0 < γ`, and `φ ∈ (0, π / 2)`, with
`E₀ = planarEllipse (diag(a₀, b₀))`, `ψ₁ = arctan(γ tan φ)`, and `ψ₂ = arctan(γ (tan φ)⁻¹)`, there
exist unique parameters `r₁ > 1` and `r₂ > 1` whose symmetrically tilted unit-touching ellipses
`tiltedUnitEllipseMatrix (±ψ₁) r₁` and `tiltedUnitEllipseMatrix (±ψ₂) r₂` contain
`E₀ ∩ {x | x 0 = 0}` and `E₀ ∩ {x | x 1 = 0}` respectively. -/
theorem existsUnique_tiltedUnitEllipse_inter_axis {a₀ b₀ γ : ℝ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀)
    (hγ : 0 < γ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let E₀ := planarEllipse (Matrix.diagonal ![a₀, b₀])
    let ψ₁ := Real.arctan (γ * Real.tan φ)
    let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
    E₀ ∩ {x | x 0 = 0} = {![0, 1 / Real.sqrt b₀], ![0, -1 / Real.sqrt b₀]} ∧
      E₀ ∩ {x | x 1 = 0} = {![1 / Real.sqrt a₀, 0], ![-1 / Real.sqrt a₀, 0]} ∧
      (∃! r₁ : ℝ, 1 < r₁ ∧ E₀ ∩ {x | x 0 = 0} ⊆
        planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁)) ∧
      (∃! r₂ : ℝ, 1 < r₂ ∧ E₀ ∩ {x | x 1 = 0} ⊆
        planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂)) := by
  intro E₀ ψ₁ ψ₂
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀
  have hb₀_pos : 0 < b₀ := zero_lt_one.trans hb₀
  have htan : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hcos₁ : 0 < Real.cos ψ₁ := Real.cos_arctan_pos _
  have hsin₂ : 0 < Real.sin ψ₂ := Real.sin_arctan_pos.mpr (mul_pos hγ (inv_pos.mpr htan))
  have hE₀_y : E₀ ∩ {x | x 0 = 0} = {![0, 1 / Real.sqrt b₀], ![0, -1 / Real.sqrt b₀]} := by
    simpa [E₀, neg_div] using
      planarEllipse_inter_vertical_of_pos (M := Matrix.diagonal ![a₀, b₀]) hb₀_pos
  have hE₀_x : E₀ ∩ {x | x 1 = 0} = {![1 / Real.sqrt a₀, 0], ![-1 / Real.sqrt a₀, 0]} := by
    simpa [E₀, neg_div] using
      planarEllipse_inter_horizontal_of_pos (M := Matrix.diagonal ![a₀, b₀]) ha₀_pos
  refine ⟨hE₀_y, hE₀_x, ?_, ?_⟩
  · refine ⟨1 + (b₀ - 1) / Real.cos ψ₁ ^ 2, ?_, fun r₁ ⟨_, hsub⟩ ↦ ?_⟩
    · refine ⟨by linarith [div_pos (sub_pos.mpr hb₀) (sq_pos_of_pos hcos₁)], ?_⟩
      rw [hE₀_y]
      have hm_pos := (tilted_vertical_param_iff hb₀ hcos₁.ne').mpr rfl
      have hm_neg := (tilted_vertical_param_iff (ψ := -ψ₁) hb₀
        (by rw [Real.cos_neg]; exact hcos₁.ne')).mpr (by rw [Real.cos_neg])
      have hneg_pt : ![0, -1 / Real.sqrt b₀] = -![0, 1 / Real.sqrt b₀] := by
        ext i; fin_cases i <;> simp [neg_div]
      rintro x (rfl | rfl)
      · exact ⟨hm_pos, hm_neg⟩
      · rw [hneg_pt]
        exact ⟨neg_mem_planarEllipse_iff.mpr hm_pos, neg_mem_planarEllipse_iff.mpr hm_neg⟩
    · rw [hE₀_y] at hsub
      exact (tilted_vertical_param_iff hb₀ hcos₁.ne').mp (hsub (Or.inl rfl)).1
  · refine ⟨1 + (a₀ - 1) / Real.sin ψ₂ ^ 2, ?_, fun r₂ ⟨_, hsub⟩ ↦ ?_⟩
    · refine ⟨by linarith [div_pos (sub_pos.mpr ha₀) (sq_pos_of_pos hsin₂)], ?_⟩
      rw [hE₀_x]
      have hm_pos := (tilted_horizontal_param_iff ha₀ hsin₂.ne').mpr rfl
      have hm_neg := (tilted_horizontal_param_iff (ψ := -ψ₂) ha₀
        (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin₂.ne')).mpr
        (by rw [Real.sin_neg, neg_sq])
      have hneg_pt : ![-1 / Real.sqrt a₀, 0] = -![1 / Real.sqrt a₀, 0] := by
        ext i; fin_cases i <;> simp [neg_div]
      rintro x (rfl | rfl)
      · exact ⟨hm_pos, hm_neg⟩
      · rw [hneg_pt]
        exact ⟨neg_mem_planarEllipse_iff.mpr hm_pos, neg_mem_planarEllipse_iff.mpr hm_neg⟩
    · rw [hE₀_x] at hsub
      exact (tilted_horizontal_param_iff ha₀ hsin₂.ne').mp (hsub (Or.inl rfl)).1

private lemma single_angle_equations_of_touches_tilted
    {a₀ b₀ γ a b r₁ r₂ φ : ℝ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀) (hγ : 0 < γ)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hr₁ : 1 < r₁) (hr₂ : 1 < r₂)
    (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2))
    (hy : ![0, 1 / Real.sqrt b₀] ∈
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-Real.arctan (γ * Real.tan φ)) r₁))
    (hx : ![1 / Real.sqrt a₀, 0] ∈
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * (Real.tan φ)⁻¹)) r₂) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-Real.arctan (γ * (Real.tan φ)⁻¹)) r₂))
    (hsub₁ : planarEllipse (Matrix.diagonal ![a, b]) ⊆
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁) ∪
        ellipseInt (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁)))
    (ht₁ : TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b]))
      (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁)))
    (ht₃ : TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b]))
      (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * (Real.tan φ)⁻¹)) r₂))) :
    1 < a ∧ 1 < b ∧
      (a₀ - 1) * ((a - 1) * Real.tan φ ^ 2 + (b - 1) * γ ^ 2) =
        (a - 1) * (b - 1) * γ ^ 2 ∧
      (b₀ - 1) * ((a - 1) + (b - 1) * γ ^ 2 * Real.tan φ ^ 2) =
        (a - 1) * (b - 1) := by
  let ψ₁ := Real.arctan (γ * Real.tan φ)
  let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
  let t := Real.tan φ
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have hQ := posDef_diagonal_two ha_pos hb_pos
  have hM₁ := posDef_tiltedUnitEllipseMatrix_iff (φ := ψ₁).mpr (zero_lt_one.trans hr₁)
  rw [ellipseInt_planarEllipse hM₁,
    planarEllipse_subset_union_planarEllipseInt_iff hQ hM₁.isHermitian] at hsub₁
  have hsin₁ : 0 < Real.sin ψ₁ := Real.sin_arctan_pos.mpr (mul_pos hγ ht_pos)
  have hcos₁ : 0 < Real.cos ψ₁ := Real.cos_arctan_pos _
  have ha_gt : 1 < a := by
    have hd0 := hsub₁.diag_nonneg (i := 0)
    have hm00 : (Matrix.diagonal ![a, b] - tiltedUnitEllipseMatrix ψ₁ r₁) 0 0 =
        a - ((r₁ - 1) * Real.sin ψ₁ ^ 2 + 1) := by
      rw [tiltedUnitEllipseMatrix_eq_of]; rfl
    rw [hm00] at hd0
    linarith [mul_pos (sub_pos.mpr hr₁) (sq_pos_of_pos hsin₁)]
  have hb_gt : 1 < b := by
    have hd1 := hsub₁.diag_nonneg (i := 1)
    have hm11 : (Matrix.diagonal ![a, b] - tiltedUnitEllipseMatrix ψ₁ r₁) 1 1 =
        b - ((r₁ - 1) * Real.cos ψ₁ ^ 2 + 1) := by
      rw [tiltedUnitEllipseMatrix_eq_of]; rfl
    rw [hm11] at hd1
    linarith [mul_pos (sub_pos.mpr hr₁) (sq_pos_of_pos hcos₁)]
  have hInt := planarEllipse_diagonal_subset_int_one ha_gt hb_gt
  have hr₁_eq : r₁ = tiltedTouchParam hQ ψ₁ :=
    ((existsUnique_tiltedUnitEllipse_touching hQ hInt ψ₁).2.2.2.2 r₁
      (zero_lt_one.trans hr₁)).mp ht₁.symm
  have hr₂_eq : r₂ = tiltedTouchParam hQ ψ₂ :=
    ((existsUnique_tiltedUnitEllipse_touching hQ hInt ψ₂).2.2.2.2 r₂
      (zero_lt_one.trans hr₂)).mp ht₃.symm
  have hv_mem : ![0, 1 / Real.sqrt b₀] ∈
      planarEllipse (tiltedUnitEllipseMatrix ψ₁ (tiltedTouchParam hQ ψ₁)) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) (tiltedTouchParam hQ ψ₁)) ∩
        {x | x 0 = 0} := ⟨hr₁_eq ▸ hy, rfl⟩
  rw [tiltedUnitEllipseMatrix_tiltedTouchParam_inter_vertical ha_gt hb_gt hQ hγ hφ] at hv_mem
  have hh_mem : ![1 / Real.sqrt a₀, 0] ∈
      planarEllipse (tiltedUnitEllipseMatrix ψ₂ (tiltedTouchParam hQ ψ₂)) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) (tiltedTouchParam hQ ψ₂)) ∩
        {x | x 1 = 0} := ⟨hr₂_eq ▸ hx, rfl⟩
  rw [tiltedUnitEllipseMatrix_tiltedTouchParam_inter_horizontal ha_gt hb_gt hQ hγ hφ] at hh_mem
  have hb₀_pos : 0 < b₀ := zero_lt_one.trans hb₀
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀
  have hv_num : 0 < (a - 1) + (b - 1) * γ ^ 2 * t ^ 2 :=
    add_pos (sub_pos.mpr ha_gt) (by positivity)
  have hv_den : 0 < (a - 1) * b + (b - 1) * γ ^ 2 * t ^ 2 :=
    add_pos (mul_pos (sub_pos.mpr ha_gt) (zero_lt_one.trans hb_gt)) (by positivity)
  have hh_num : 0 < (a - 1) + (b - 1) * γ ^ 2 * t⁻¹ ^ 2 :=
    add_pos (sub_pos.mpr ha_gt) (by positivity)
  have hh_den : 0 < (a - 1) + a * (b - 1) * γ ^ 2 * t⁻¹ ^ 2 :=
    add_pos (sub_pos.mpr ha_gt) (by
      have ha' : 0 < a := zero_lt_one.trans ha_gt
      have hb' : 0 < b - 1 := sub_pos.mpr hb_gt
      positivity)
  have hv_sq : (1 / Real.sqrt b₀) ^ 2 =
      (Real.sqrt ((a - 1) + (b - 1) * γ ^ 2 * t ^ 2) /
        Real.sqrt ((a - 1) * b + (b - 1) * γ ^ 2 * t ^ 2)) ^ 2 := by
    rcases hv_mem with hv_eq | hv_eq
    · exact congrArg (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) hv_eq
    · have h1 := congrArg (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) hv_eq
      simpa only [Fin.mk_one, cons_val_one, cons_val_zero, neg_sq, t] using h1
  rw [div_pow, one_pow, Real.sq_sqrt hb₀_pos.le, div_pow, Real.sq_sqrt hv_num.le,
    Real.sq_sqrt hv_den.le] at hv_sq
  have hh_sq : (1 / Real.sqrt a₀) ^ 2 =
      (Real.sqrt ((a - 1) + (b - 1) * γ ^ 2 * t⁻¹ ^ 2) /
        Real.sqrt ((a - 1) + a * (b - 1) * γ ^ 2 * t⁻¹ ^ 2)) ^ 2 := by
    rcases hh_mem with hh_eq | hh_eq
    · exact congrArg (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) hh_eq
    · have h0 := congrArg (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) hh_eq
      simpa only [Fin.zero_eta, cons_val_zero, neg_sq, t] using h0
  rw [div_pow, one_pow, Real.sq_sqrt ha₀_pos.le, div_pow, Real.sq_sqrt hh_num.le,
    Real.sq_sqrt hh_den.le] at hh_sq
  refine ⟨ha_gt, hb_gt, ?_, ?_⟩
  · field_simp [ha₀_pos.ne', hh_den.ne', ht_pos.ne'] at hh_sq
    dsimp only [t] at hh_sq
    linear_combination -hh_sq
  · field_simp [hb₀_pos.ne', hv_den.ne'] at hv_sq
    dsimp only [t] at hv_sq
    linear_combination -hv_sq

/-- Four-ellipse parameter determination: if `0 < γ`, `1 < a₀`, `1 < b₀`, and for every
`φ ∈ (0, π / 2)` the uniquely determined four unit-touching tilted ellipses `Ê₁, Ê₂` (at angles
`± arctan(γ tan φ)` meeting `Ê₀ = planarEllipse (diag(a₀, b₀))` on the `y`-axis) and `Ê₃, Ê₄`
(at angles `± arctan(γ (tan φ)⁻¹)` meeting `Ê₀` on the `x`-axis) admit an inscribed standard
ellipse touching all four of them, then `(a₀ - 1) / (b₀ - 1) = γ ^ 2`. -/
theorem div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches
    {a₀ b₀ γ : ℝ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀) (hγ : 0 < γ)
    (h : ∀ φ ∈ Set.Ioo 0 (Real.pi / 2),
      let E₀ := planarEllipse (Matrix.diagonal ![a₀, b₀])
      let ψ₁ := Real.arctan (γ * Real.tan φ)
      let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
      ∃ r₁ > 1, ∃ r₂ > 1,
        let E₁ := planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁)
        let E₂ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁)
        let E₃ := planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂)
        let E₄ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂)
        E₀ ∩ {x | x 0 = 0} ⊆ E₁ ∩ E₂ ∧ E₀ ∩ {x | x 1 = 0} ⊆ E₃ ∩ E₄ ∧
          ∃ E : Set (Fin 2 → ℝ), IsStandardEllipse E ∧
            E ⊆ E₁ ∪ ellipseInt E₁ ∧ E ⊆ E₂ ∪ ellipseInt E₂ ∧
            E ⊆ E₃ ∪ ellipseInt E₃ ∧ E ⊆ E₄ ∪ ellipseInt E₄ ∧
            TouchesEllipse E E₁ ∧ TouchesEllipse E E₂ ∧
            TouchesEllipse E E₃ ∧ TouchesEllipse E E₄) :
    (a₀ - 1) / (b₀ - 1) = γ ^ 2 := by
  have hpi4 : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hE₀_y, hE₀_x, _, _⟩ :=
    existsUnique_tiltedUnitEllipse_inter_axis ha₀ hb₀ hγ hpi4
  rcases h (Real.pi / 4) hpi4 with
    ⟨r₁, hr₁, r₂, hr₂, hy_sub, hx_sub, _, ⟨a, b, ha, hb, rfl⟩,
      hsub₁, _, _, _, ht₁, _, ht₃, _⟩
  obtain ⟨ha_gt, hb_gt, hA, hB⟩ := single_angle_equations_of_touches_tilted ha₀ hb₀ hγ ha hb
    hr₁ hr₂ hpi4 (hy_sub (hE₀_y ▸ Or.inl rfl)) (hx_sub (hE₀_x ▸ Or.inl rfl)) hsub₁ ht₁ ht₃
  rw [Real.tan_pi_div_four, one_pow, mul_one] at hA hB
  have hv_pos : 0 < b - 1 := sub_pos.mpr hb_gt
  have hu_pos : 0 < a - 1 := sub_pos.mpr ha_gt
  have hsum_pos : 0 < (a - 1) + (b - 1) * γ ^ 2 := add_pos hu_pos (by positivity)
  have heq : ((a₀ - 1) - (b₀ - 1) * γ ^ 2) * ((a - 1) + (b - 1) * γ ^ 2) = 0 := by
    linear_combination hA - γ ^ 2 * hB
  have h0 : a₀ - 1 = (b₀ - 1) * γ ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hsum_pos.ne')
  exact (div_eq_iff (sub_pos.mpr hb₀).ne').mpr (by linarith)

/-- Explicit parameters `a = a₀ (1 + tan² φ) - tan² φ` and `b = b₀ (1 + tan² φ) - tan² φ` of any
standard ellipse `planarEllipse (diag(a, b))` (`0 < a`, `0 < b`) inscribed in and touching the four
tilted ellipses at angle `φ ∈ (0, π / 2)` with `φ ≠ π / 4` when `(a₀ - 1) / (b₀ - 1) = γ ^ 2`. -/
theorem eq_params_of_touches_tiltedUnitEllipses
    {a₀ b₀ γ a b r₁ r₂ φ : ℝ} (ha₀ : 1 < a₀) (hb₀ : 1 < b₀) (hγ : 0 < γ)
    (hγ_eq : (a₀ - 1) / (b₀ - 1) = γ ^ 2) (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) (hφ_ne : φ ≠ Real.pi / 4)
    (hy : planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 0 = 0} ⊆
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-Real.arctan (γ * Real.tan φ)) r₁))
    (hx : planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 1 = 0} ⊆
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * (Real.tan φ)⁻¹)) r₂) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-Real.arctan (γ * (Real.tan φ)⁻¹)) r₂))
    (hsub₁ : planarEllipse (Matrix.diagonal ![a, b]) ⊆
      planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁) ∪
        ellipseInt (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁)))
    (ht₁ : TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b]))
      (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan φ)) r₁)))
    (ht₃ : TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b]))
      (planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * (Real.tan φ)⁻¹)) r₂))) :
    a = a₀ * (1 + Real.tan φ ^ 2) - Real.tan φ ^ 2 ∧
      b = b₀ * (1 + Real.tan φ ^ 2) - Real.tan φ ^ 2 := by
  obtain ⟨hE₀_y, hE₀_x, _, _⟩ :=
    existsUnique_tiltedUnitEllipse_inter_axis ha₀ hb₀ hγ hφ
  obtain ⟨ha_gt, hb_gt, hA, hB⟩ := single_angle_equations_of_touches_tilted ha₀ hb₀ hγ ha_pos
    hb_pos hr₁ hr₂ hφ (hy (hE₀_y ▸ Or.inl rfl)) (hx (hE₀_x ▸ Or.inl rfl)) hsub₁ ht₁ ht₃
  let t := Real.tan φ
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
  have ht_ne1 : t ≠ 1 := fun ht1 ↦ hφ_ne <|
    Real.tan_inj_of_lt_of_lt_pi_div_two (by linarith [hφ.1, Real.pi_pos]) hφ.2
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (ht1.trans Real.tan_pi_div_four.symm)
  have ht2_ne : 1 - t ^ 2 ≠ 0 := fun h0 ↦ ht_ne1 <|
    (sq_eq_one_iff.mp (by linarith)).resolve_right (by linarith)
  have hv₀ : b₀ - 1 ≠ 0 := (sub_pos.mpr hb₀).ne'
  have hu₀_eq : a₀ - 1 = (b₀ - 1) * γ ^ 2 :=
    (div_eq_iff hv₀).mp hγ_eq |>.trans (mul_comm _ _)
  have hv_ne : b - 1 ≠ 0 := (sub_pos.mpr hb_gt).ne'
  have hpoly : (b - 1) * γ ^ 2 * (b₀ - 1) * γ ^ 2 * (1 - t ^ 2) *
      ((b - 1) - (b₀ - 1) * (1 + t ^ 2)) = 0 := by
    rw [hu₀_eq] at hA
    linear_combination ((b - 1) - (b₀ - 1)) * hA -
      ((b - 1) * γ ^ 2 - (b₀ - 1) * γ ^ 2 * t ^ 2) * hB
  have hb_sub : b - 1 = (b₀ - 1) * (1 + t ^ 2) := by
    have hnz : (b - 1) * γ ^ 2 * (b₀ - 1) * γ ^ 2 * (1 - t ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv_ne (pow_ne_zero 2 hγ.ne')) hv₀)
        (pow_ne_zero 2 hγ.ne')) ht2_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hnz)
  have ha_sub : a - 1 = (a₀ - 1) * (1 + t ^ 2) := by
    have hB' := hB; rw [hb_sub] at hB'
    have hu_eq : (b₀ - 1) * t ^ 2 * ((a - 1) - (b₀ - 1) * γ ^ 2 * (1 + t ^ 2)) = 0 := by
      linear_combination -hB'
    have hnz : (b₀ - 1) * t ^ 2 ≠ 0 := mul_ne_zero hv₀ (pow_ne_zero 2 ht_pos.ne')
    rw [hu₀_eq]; exact sub_eq_zero.mp ((mul_eq_zero.mp hu_eq).resolve_left hnz)
  exact ⟨by dsimp [t] at ha_sub; linear_combination ha_sub,
    by dsimp [t] at hb_sub; linear_combination hb_sub⟩

/-- Sharpness of `φ ≠ π / 4` in the single-angle parameter formula: at `γ = 1`, `a₀ = b₀ = 2`, and
`φ = π / 4`, the four tilted ellipses collapse to `Ê₁ = Ê₃` and `Ê₂ = Ê₄`, and the non-circular
standard ellipse `planarEllipse (diag(4, 5 / 2))` lies inside and touches all four of them despite
`4 ≠ 2 * (1 + tan²(π / 4)) - tan²(π / 4) = 3`. -/
theorem exists_touches_tiltedUnitEllipses_pi_div_four_ne_params :
    let a₀ : ℝ := 2
    let b₀ : ℝ := 2
    let γ : ℝ := 1
    let φ : ℝ := Real.pi / 4
    let E₀ := planarEllipse (Matrix.diagonal ![a₀, b₀])
    let ψ₁ := Real.arctan (γ * Real.tan φ)
    let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
    let r : ℝ := 3
    let E₁ := planarEllipse (tiltedUnitEllipseMatrix ψ₁ r)
    let E₂ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r)
    let E₃ := planarEllipse (tiltedUnitEllipseMatrix ψ₂ r)
    let E₄ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r)
    let E := planarEllipse (Matrix.diagonal ![4, (5 : ℝ) / 2])
    (a₀ - 1) / (b₀ - 1) = γ ^ 2 ∧
      E₀ ∩ {x | x 0 = 0} ⊆ E₁ ∩ E₂ ∧ E₀ ∩ {x | x 1 = 0} ⊆ E₃ ∩ E₄ ∧
      E ⊆ E₁ ∪ ellipseInt E₁ ∧ E ⊆ E₂ ∪ ellipseInt E₂ ∧
      E ⊆ E₃ ∪ ellipseInt E₃ ∧ E ⊆ E₄ ∪ ellipseInt E₄ ∧
      TouchesEllipse E E₁ ∧ TouchesEllipse E E₂ ∧
      TouchesEllipse E E₃ ∧ TouchesEllipse E E₄ ∧
      (4 : ℝ) ≠ a₀ * (1 + Real.tan φ ^ 2) - Real.tan φ ^ 2 := by
  intro a₀ b₀ γ φ E₀ ψ₁ ψ₂ r E₁ E₂ E₃ E₄ E
  have hψ₁ : ψ₁ = Real.pi / 4 := by
    simp [ψ₁, γ, φ, Real.tan_pi_div_four, Real.arctan_one]
  have hψ₂ : ψ₂ = Real.pi / 4 := by
    simp [ψ₂, γ, φ, Real.tan_pi_div_four, Real.arctan_one]
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = (1 : ℝ) / 2 := hsin ▸ hsq2
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = (1 : ℝ) / 2 := hcos ▸ hsq2
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = (1 : ℝ) / 2 := by
    rw [hsin, hcos, ← sq]; exact hsq2
  have hM_pos : tiltedUnitEllipseMatrix (Real.pi / 4) 3 = Matrix.of ![![2, -1], ![-1, 2]] := by
    rw [tiltedUnitEllipseMatrix_eq_of, hsin_sq, hcos_sq, mul_assoc, hsc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [of_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one] <;> norm_num
  have hM_neg : tiltedUnitEllipseMatrix (-(Real.pi / 4)) 3 = Matrix.of ![![2, 1], ![1, 2]] := by
    rw [tiltedUnitEllipseMatrix_eq_of, Real.sin_neg, Real.cos_neg, neg_sq, hsin_sq, hcos_sq]
    have hsc' : -(3 - 1) * -Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
      linear_combination 2 * hsc
    rw [hsc']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [of_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one] <;> norm_num
  have hQ : (Matrix.diagonal ![4, (5 : ℝ) / 2]).PosDef :=
    posDef_diagonal_two (by norm_num) (by norm_num)
  have hP_pos : (tiltedUnitEllipseMatrix (Real.pi / 4) 3).PosDef :=
    posDef_tiltedUnitEllipseMatrix_iff.mpr (by norm_num)
  have hP_neg : (tiltedUnitEllipseMatrix (-(Real.pi / 4)) 3).PosDef :=
    posDef_tiltedUnitEllipseMatrix_iff.mpr (by norm_num)
  have hpsd_of : ∀ s : ℝ, s ^ 2 = 1 →
      (Matrix.diagonal ![4, (5 : ℝ) / 2] - Matrix.of ![![2, s], ![s, 2]]).PosSemidef :=
    fun s hs ↦ by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp only [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_diagonal_mulVec,
          dotProduct_of_symm_mulVec]
        have hsq : 4 * x 0 ^ 2 + 5 / 2 * x 1 ^ 2 -
            (2 * x 0 ^ 2 + 2 * s * x 0 * x 1 + 2 * x 1 ^ 2) =
            2 * (x 0 - s / 2 * x 1) ^ 2 := by linear_combination -x 1 ^ 2 / 2 * hs
        rw [hsq]; positivity
  have hsub_pos : E ⊆ planarEllipse (tiltedUnitEllipseMatrix (Real.pi / 4) 3) ∪
      ellipseInt (planarEllipse (tiltedUnitEllipseMatrix (Real.pi / 4) 3)) := by
    rw [ellipseInt_planarEllipse hP_pos,
      planarEllipse_subset_union_planarEllipseInt_iff hQ hP_pos.isHermitian, hM_pos]
    exact hpsd_of (-1) (by norm_num)
  have hsub_neg : E ⊆ planarEllipse (tiltedUnitEllipseMatrix (-(Real.pi / 4)) 3) ∪
      ellipseInt (planarEllipse (tiltedUnitEllipseMatrix (-(Real.pi / 4)) 3)) := by
    rw [ellipseInt_planarEllipse hP_neg,
      planarEllipse_subset_union_planarEllipseInt_iff hQ hP_neg.isHermitian, hM_neg]
    exact hpsd_of 1 (by norm_num)
  have hdet_sub : ∀ s : ℝ, s ^ 2 = 1 →
      (Matrix.diagonal ![4, (5 : ℝ) / 2] - Matrix.of ![![2, s], ![s, 2]]).det = 0 := fun s hs ↦ by
    rw [Matrix.det_fin_two]
    have h00 : (Matrix.diagonal ![4, (5 : ℝ) / 2] -
        Matrix.of ![![2, s], ![s, 2]]) 0 0 = 4 - 2 := rfl
    have h01 : (Matrix.diagonal ![4, (5 : ℝ) / 2] -
        Matrix.of ![![2, s], ![s, 2]]) 0 1 = 0 - s := rfl
    have h10 : (Matrix.diagonal ![4, (5 : ℝ) / 2] -
        Matrix.of ![![2, s], ![s, 2]]) 1 0 = 0 - s := rfl
    have h11 : (Matrix.diagonal ![4, (5 : ℝ) / 2] -
        Matrix.of ![![2, s], ![s, 2]]) 1 1 = (5 : ℝ) / 2 - 2 := rfl
    rw [h00, h01, h10, h11]; linear_combination -hs
  have ht_pos : TouchesEllipse E (planarEllipse (tiltedUnitEllipseMatrix (Real.pi / 4) 3)) := by
    rw [touchesEllipse_planarEllipse_iff hQ hP_pos, hM_pos]
    exact ⟨fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num at this,
      hdet_sub (-1) (by norm_num)⟩
  have ht_neg :
      TouchesEllipse E (planarEllipse (tiltedUnitEllipseMatrix (-(Real.pi / 4)) 3)) := by
    rw [touchesEllipse_planarEllipse_iff hQ hP_neg, hM_neg]
    exact ⟨fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num at this,
      hdet_sub 1 (by norm_num)⟩
  have hy_sub : E₀ ∩ {x | x 0 = 0} ⊆ E₁ ∩ E₂ := by
    rintro x ⟨hxE, hx0⟩
    simp only [E₁, E₂, hψ₁, r, mem_planarEllipse_iff, hM_pos, hM_neg, dotProduct_of_symm_mulVec,
      Set.mem_inter_iff]
    simp only [E₀, a₀, b₀, mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hxE
    simp only [Set.mem_ofPred_eq] at hx0
    exact ⟨by linear_combination hxE - 2 * x 1 * hx0, by linear_combination hxE + 2 * x 1 * hx0⟩
  have hx_sub : E₀ ∩ {x | x 1 = 0} ⊆ E₃ ∩ E₄ := by
    rintro x ⟨hxE, hx1⟩
    simp only [E₃, E₄, hψ₂, r, mem_planarEllipse_iff, hM_pos, hM_neg, dotProduct_of_symm_mulVec,
      Set.mem_inter_iff]
    simp only [E₀, a₀, b₀, mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hxE
    simp only [Set.mem_ofPred_eq] at hx1
    exact ⟨by linear_combination hxE - 2 * x 0 * hx1, by linear_combination hxE + 2 * x 0 * hx1⟩
  refine ⟨by norm_num [a₀, b₀, γ], hy_sub, hx_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [E₁, hψ₁, r] using hsub_pos
  · simpa only [E₂, hψ₁, r] using hsub_neg
  · simpa only [E₃, hψ₂, r] using hsub_pos
  · simpa only [E₄, hψ₂, r] using hsub_neg
  · simpa only [E₁, hψ₁, r] using ht_pos
  · simpa only [E₂, hψ₁, r] using ht_neg
  · simpa only [E₃, hψ₂, r] using ht_pos
  · simpa only [E₄, hψ₂, r] using ht_neg
  · simp only [a₀, φ, Real.tan_pi_div_four]; norm_num

/-! ### 3. Circle-image and axis-preservation infrastructure -/

/-- Positive-definiteness criterion for real symmetric `2 × 2` matrices. -/
theorem posDef_two_iff (a b c : ℝ) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef ↔ 0 < a ∧ 0 < a * c - b ^ 2 := by
  have hH : (Matrix.of ![![a, b], ![b, c]]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  constructor
  · intro h
    refine ⟨h.diag_pos (i := 0), ?_⟩
    have hd := h.det_pos
    rw [Matrix.det_fin_two] at hd
    simp only [of_apply, cons_val_zero, cons_val_one] at hd
    linear_combination hd
  · rintro ⟨ha, hdet⟩
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    simp only [star_trivial, dotProduct_of_symm_mulVec]
    have hid : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
    refine pos_of_mul_pos_right ?_ ha.le
    rw [hid]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [hx1, mul_zero, add_zero, sq (0 : ℝ), mul_zero]
      have hsq : 0 < (a * x 0) ^ 2 + (a * c - b ^ 2) * (0 : ℝ) := by
        rw [mul_zero, add_zero]; exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
      simpa using hsq
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hx1))

private lemma std_inner_of_touches_e0 {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (he0 : ![1, 0] ∈ planarEllipse P) (hne : P ≠ 1) (hpsd : (P - 1).PosSemidef) :
    ∃ β : ℝ, 1 < β ∧ P = Matrix.diagonal ![1, β] := by
  have hP00 : P 0 0 = 1 := by
    simpa [mem_planarEllipse_iff, mulVec, dotProduct, Fin.sum_univ_two] using he0
  have hsymm : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP.isHermitian 0) 1
  have hP01 : P 0 1 = 0 := by
    by_contra h01
    let t : ℝ := -(P 1 1 + 1) / (2 * P 0 1)
    have hnn := hpsd.dotProduct_mulVec_nonneg ![t, 1]
    have h00 : (P - 1) 0 0 = 0 := by change P 0 0 - 1 = 0; linarith
    have h01' : (P - 1) 0 1 = P 0 1 := by simp
    have h10' : (P - 1) 1 0 = P 0 1 := by rw [← hsymm]; simp
    have h11' : (P - 1) 1 1 = P 1 1 - 1 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
      h00, h01', h10', h11'] at hnn
    have hcalc : t * (0 * t + P 0 1 * 1) + 1 * (P 0 1 * t + (P 1 1 - 1) * 1) = -2 := by
      dsimp [t]; field_simp [h01]; ring
    linarith
  have hP11_ge : 1 ≤ P 1 1 := by
    have := hpsd.diag_nonneg (i := 1); change 0 ≤ P 1 1 - 1 at this; linarith
  have hdiag : P = Matrix.diagonal ![1, P 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hP00, hP01, hsymm]
  have hP11_ne : P 1 1 ≠ 1 := fun h1 ↦ hne <| hdiag.trans <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1]
  exact ⟨P 1 1, lt_of_le_of_ne hP11_ge hP11_ne.symm, hdiag⟩

private lemma inner_touches_unit_at_angle {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (hne : P ≠ 1) (hpsd : (P - 1).PosSemidef) {ψ : ℝ}
    (hu : ![Real.cos ψ, Real.sin ψ] ∈ planarEllipse P) :
    ∃ r : ℝ, 1 < r ∧ P = tiltedUnitEllipseMatrix ψ r := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (rot2 ψ)ᵀ * P * rot2 ψ
  have hRt : IsUnit (rot2 ψ)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose, det_rot2]; exact isUnit_one)
  have hM_pos : M.PosDef := by
    simpa [M, Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hRt).mpr hP
  have hM_psd : (M - 1).PosSemidef := by
    have heq : M - 1 = (rot2 ψ)ᵀ * (P - 1) * ((rot2 ψ)ᵀ)ᵀ := by
      rw [transpose_transpose, mul_sub, sub_mul, mul_one, transpose_mul_rot2]
    rw [heq]
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hRt).mpr hpsd
  have hRe0 : rot2 ψ *ᵥ ![1, 0] = ![Real.cos ψ, Real.sin ψ] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have he0_M : ![1, 0] ∈ planarEllipse M := by
    rw [mem_planarEllipse_iff]
    calc ![1, 0] ⬝ᵥ (M *ᵥ ![1, 0])
        = (rot2 ψ *ᵥ ![1, 0]) ⬝ᵥ (P *ᵥ (rot2 ψ *ᵥ ![1, 0])) := by
          simp only [M, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      _ = 1 := hRe0 ▸ mem_planarEllipse_iff.mp hu
  have hM_ne : M ≠ 1 := fun h1 ↦ hne <| by
    calc P = rot2 ψ * M * (rot2 ψ)ᵀ := by
          simp only [M, Matrix.mul_assoc, rot2_mul_transpose, mul_one]
          rw [← Matrix.mul_assoc, rot2_mul_transpose, one_mul]
      _ = 1 := by rw [h1, mul_one, rot2_mul_transpose]
  obtain ⟨r, hr, hM_eq⟩ := std_inner_of_touches_e0 hM_pos he0_M hM_ne hM_psd
  refine ⟨r, hr, ?_⟩
  rw [tiltedUnitEllipseMatrix_def, ← hM_eq]
  simp only [M, Matrix.mul_assoc, rot2_mul_transpose, mul_one]
  rw [← Matrix.mul_assoc, rot2_mul_transpose, one_mul]

/-- If `Φ` preserves `unitCircle2D` and `planarEllipseInt 1` setwise, then `Φ` uniformly preserves
strict containment of concentric ellipses. -/
theorem preserves_containment_of_unitCircle_int_eq {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hK : Φ '' unitCircle2D = unitCircle2D) (hInt : Φ '' planarEllipseInt 1 = planarEllipseInt 1) :
    ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)) := by
  rcases hΦ.preserves_or_reverses_containment hbij with hpres | hrev
  · exact hpres
  · exfalso
    have hK_img := hΦ.isConcentricEllipse_image hbij isConcentricEllipse_unitCircle2D
    have hK_mat : hK_img.matrix = 1 := hK_img.matrix_eq_of_planarEllipse_eq PosDef.one hK
    have h1 := hΦ.image_ellipseInt_diff_zero_eq_of_reverses hbij hrev
      isConcentricEllipse_unitCircle2D
    have hK_int : ellipseInt unitCircle2D = planarEllipseInt 1 :=
      unitCircle2D_def ▸ ellipseInt_planarEllipse PosDef.one
    rw [hK_int, hK_mat] at h1
    have hp : ![(1 : ℝ) / 2, 0] ∈ planarEllipseInt 1 \ {0} := by
      refine ⟨?_, fun h0 ↦ by have := congrFun h0 0; norm_num at this⟩
      simp [mem_planarEllipseInt_iff, dotProduct, Fin.sum_univ_two]; norm_num
    have h_ext : Φ ![(1 : ℝ) / 2, 0] ∈ planarEllipseExt 1 := h1 ▸ ⟨_, hp, rfl⟩
    have h_int : Φ ![(1 : ℝ) / 2, 0] ∈ planarEllipseInt 1 := hInt ▸ ⟨_, hp.1, rfl⟩
    exact absurd (mem_planarEllipseExt_iff.mp h_ext)
      (not_lt_of_gt (mem_planarEllipseInt_iff.mp h_int))

private lemma image_subset_union_int_of_preserves {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)))
    {E₁ E₂ : Set (Fin 2 → ℝ)} (_h₁ : IsConcentricEllipse E₁) (h₂ : IsConcentricEllipse E₂)
    (hsub : E₁ ⊆ E₂ ∪ ellipseInt E₂) :
    Φ '' E₁ ⊆ Φ '' E₂ ∪ ellipseInt (Φ '' E₂) := by
  rw [← hΦ.image_ellipseInt_eq_of_preserves hbij hpres h₂, ← Set.image_union]
  exact Set.image_mono hsub

/-- Image of a unit-touching inner ellipse `planarEllipse Q` whose tangency point `p` maps to
`(cos ψ, sin ψ)`. -/
theorem image_inner_tilted_of_unit_action {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hK : Φ '' unitCircle2D = unitCircle2D)
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)))
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (hne : Q ≠ 1)
    (hdet : (Q - 1).det = 0) (hpsd : (Q - 1).PosSemidef)
    {p : Fin 2 → ℝ} (hp : p ∈ planarEllipse Q) {ψ : ℝ} (hΦp : Φ p = ![Real.cos ψ, Real.sin ψ]) :
    ∃ r : ℝ, 1 < r ∧ Φ '' planarEllipse Q = planarEllipse (tiltedUnitEllipseMatrix ψ r) := by
  have hImg := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)
  have ht : TouchesEllipse (planarEllipse hImg.matrix) unitCircle2D := by
    rw [hImg.planarEllipse_matrix, ← hK]
    exact (hΦ.touchesEllipse_iff hbij (isConcentricEllipse_planarEllipse hQ)
      isConcentricEllipse_unitCircle2D).mp ((touchesEllipse_planarEllipse_iff hQ PosDef.one).mpr
      ⟨hne, hdet⟩)
  obtain ⟨hne', _⟩ := (touchesEllipse_planarEllipse_iff hImg.posDef_matrix PosDef.one).mp ht
  have hsub1 : planarEllipse Q ⊆ unitCircle2D ∪ ellipseInt unitCircle2D := by
    rw [unitCircle2D_def, ellipseInt_planarEllipse PosDef.one,
      planarEllipse_subset_union_planarEllipseInt_iff hQ isHermitian_one]
    exact hpsd
  have hsub2 := image_subset_union_int_of_preserves hbij hΦ hpres
    (isConcentricEllipse_planarEllipse hQ) isConcentricEllipse_unitCircle2D hsub1
  rw [← hImg.planarEllipse_matrix, hK, unitCircle2D_def, ellipseInt_planarEllipse PosDef.one,
    planarEllipse_subset_union_planarEllipseInt_iff hImg.posDef_matrix isHermitian_one] at hsub2
  have hu : ![Real.cos ψ, Real.sin ψ] ∈ planarEllipse hImg.matrix := by
    rw [hImg.planarEllipse_matrix, ← hΦp]; exact ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hmat⟩ := inner_touches_unit_at_angle hImg.posDef_matrix hne' hsub2 hu
  exact ⟨r, hr, by rw [← hImg.planarEllipse_matrix, hmat]⟩

/-- Every concentric circle `K_ρ` (`0 < ρ < 1`) maps onto a standard ellipse inside
`planarEllipseInt 1`, and interior points on the coordinate axes remain on those coordinate axes. -/
theorem circle_image_standard_and_axis_invariant {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hK : Φ '' unitCircle2D = unitCircle2D)
    (he0 : Φ ![1, 0] = ![1, 0]) (he1 : Φ ![0, 1] = ![0, 1])
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂))) :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ a b : ℝ, 1 < a ∧ 1 < b ∧
        Φ '' planarCircle ρ = planarEllipse (Matrix.diagonal ![a, b])) ∧
    (∀ x ∈ planarEllipseInt 1, (x 1 = 0 → (Φ x) 1 = 0) ∧ (x 0 = 0 → (Φ x) 0 = 0)) := by
  have hK_std : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ a b : ℝ, 1 < a ∧ 1 < b ∧
        Φ '' planarCircle ρ = planarEllipse (Matrix.diagonal ![a, b]) := by
    intro ρ hρ0 hρ1
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
    have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
    let c : ℝ := 2 / ρ ^ 2 - 1
    have hc1 : 1 < c := lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hρ2).mpr (by linarith))
    have hQ1 := posDef_diagonal_two (zero_lt_one.trans hc1) zero_lt_one
    have hQ2 := posDef_diagonal_two zero_lt_one (zero_lt_one.trans hc1)
    have hpsd1 : (Matrix.diagonal ![c, 1] - 1).PosSemidef := by
      have hd : Matrix.diagonal ![c, 1] - 1 = Matrix.diagonal ![c - 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, posSemidef_diagonal_iff]; intro i; fin_cases i
      · exact sub_nonneg.mpr hc1.le
      · exact le_rfl
    have hpsd2 : (Matrix.diagonal ![1, c] - 1).PosSemidef := by
      have hd : Matrix.diagonal ![1, c] - 1 = Matrix.diagonal ![0, c - 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, posSemidef_diagonal_iff]; intro i; fin_cases i
      · exact le_rfl
      · exact sub_nonneg.mpr hc1.le
    obtain ⟨α, hα, hE1_eq⟩ := image_inner_tilted_of_unit_action hbij hΦ hK hpres hQ1
      (fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this; linarith)
      (by rw [Matrix.det_fin_two]; simp) hpsd1
      (p := ![0, 1]) (by rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec]; norm_num)
      (ψ := Real.pi / 2) (by rw [he1, Real.cos_pi_div_two, Real.sin_pi_div_two])
    obtain ⟨β, hβ, hE2_eq⟩ := image_inner_tilted_of_unit_action hbij hΦ hK hpres hQ2
      (fun h ↦ by have := congrFun (congrFun h 1) 1; simp at this; linarith)
      (by rw [Matrix.det_fin_two]; simp) hpsd2
      (p := ![1, 0]) (by rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec]; norm_num)
      (ψ := 0) (by rw [he0, Real.cos_zero, Real.sin_zero])
    have hM1 : tiltedUnitEllipseMatrix (Real.pi / 2) α = Matrix.diagonal ![α, 1] := by
      rw [tiltedUnitEllipseMatrix_eq_of, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hM2 : tiltedUnitEllipseMatrix 0 β = Matrix.diagonal ![1, β] := by
      rw [tiltedUnitEllipseMatrix_eq_of, Real.sin_zero, Real.cos_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM1] at hE1_eq; rw [hM2] at hE2_eq
    have hImgρ := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle hρ0)
    set Q := hImgρ.matrix
    have hQ := hImgρ.posDef_matrix
    have hEqρ : Φ '' planarCircle ρ = planarEllipse Q := hImgρ.planarEllipse_matrix.symm
    have hsub_K : planarEllipse Q ⊆ planarEllipseInt 1 := by
      have hK_sub : planarCircle ρ ⊆ ellipseInt unitCircle2D := by
        rw [planarCircle_eq_planarEllipse hρ0, unitCircle2D_def,
          ellipseInt_planarEllipse PosDef.one,
          planarEllipse_subset_planarEllipseInt_iff (PosDef.one.smul (inv_pos.mpr hρ2))
            isHermitian_one]
        have heq : (ρ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = ((ρ ^ 2)⁻¹ - 1) • 1 := by
          rw [sub_smul, one_smul]
        exact heq ▸ PosDef.one.smul (sub_pos.mpr (one_lt_inv_iff₀.mpr ⟨hρ2, hρ2_lt⟩))
      have h' := (hpres _ _ (isConcentricEllipse_planarCircle hρ0)
        isConcentricEllipse_unitCircle2D).mp hK_sub
      rwa [hEqρ, hK, unitCircle2D_def, ellipseInt_planarEllipse PosDef.one] at h'
    have hinter_sub : planarEllipse (Matrix.diagonal ![c, 1]) ∩
        planarEllipse (Matrix.diagonal ![1, c]) ⊆ planarCircle ρ := by
      rintro x ⟨hx1, hx2⟩
      rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hx1 hx2
      have hsum : (c + 1) * (x 0 ^ 2 + x 1 ^ 2) = 2 := by linear_combination hx1 + hx2
      have hc_add : c + 1 = 2 / ρ ^ 2 := by dsimp [c]; ring
      rw [hc_add] at hsum
      have hx_sq : x 0 ^ 2 + x 1 ^ 2 = ρ ^ 2 := by field_simp [hρ2.ne'] at hsum ⊢; linarith
      rw [mem_planarCircle_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) hρ0.le).mp ?_
      rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two]; linear_combination hx_sq
    have hP_sub : planarEllipse (Matrix.diagonal ![α, 1]) ∩
        planarEllipse (Matrix.diagonal ![1, β]) ⊆ planarEllipse Q := by
      rw [← hE1_eq, ← hE2_eq, ← Set.image_inter hbij.injective, ← hEqρ]
      exact Set.image_mono hinter_sub
    have hden : 0 < α * β - 1 := by nlinarith
    let u := Real.sqrt ((β - 1) / (α * β - 1)); let v := Real.sqrt ((α - 1) / (α * β - 1))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hβ) hden)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hα) hden)
    have hu2 : u ^ 2 = (β - 1) / (α * β - 1) := Real.sq_sqrt (div_nonneg (by linarith) hden.le)
    have hv2 : v ^ 2 = (α - 1) / (α * β - 1) := Real.sq_sqrt (div_nonneg (by linarith) hden.le)
    have huv_mem : ∀ sv : ℝ, sv ^ 2 = v ^ 2 → ![u, sv] ∈ planarEllipse Q := fun sv hsv ↦ by
      apply hP_sub; refine ⟨?_, ?_⟩ <;>
        rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec] <;>
        simp only [cons_val_zero, cons_val_one]
      · rw [hu2, hsv, hv2]; field_simp [hden.ne']; ring
      · rw [hu2, hsv, hv2]; field_simp [hden.ne']
        have hcalc : β - 1 + β * (α - 1) = β * α - 1 := by ring
        rw [hcalc, div_self (by linarith : β * α - 1 ≠ 0)]
    have hp1 := mem_planarEllipse_iff.mp (huv_mem v rfl)
    have hp2 := mem_planarEllipse_iff.mp (huv_mem (-v) (neg_sq v))
    have hQ_symm : Q 1 0 = Q 0 1 := by simpa using congrFun (congrFun hQ.isHermitian 0) 1
    simp only [dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
      hQ_symm] at hp1 hp2
    have hQ01 : Q 0 1 = 0 := by
      have h4 : 4 * u * v * Q 0 1 = 0 := by linear_combination hp1 - hp2
      exact (mul_eq_zero.mp h4).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hu_pos.ne') hv_pos.ne')
    have hQ_diag : Q = Matrix.diagonal ![Q 0 0, Q 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hQ01, hQ_symm]
    have hsub_pos := (planarEllipse_subset_int_one_iff_sub_one_posDef hQ).mp hsub_K
    have ha1 : 1 < Q 0 0 := by
      have := hsub_pos.diag_pos (i := 0); change 0 < Q 0 0 - 1 at this; linarith
    have hb1 : 1 < Q 1 1 := by
      have := hsub_pos.diag_pos (i := 1); change 0 < Q 1 1 - 1 at this; linarith
    exact ⟨Q 0 0, Q 1 1, ha1, hb1, hEqρ.trans (congrArg planarEllipse hQ_diag)⟩
  refine ⟨hK_std, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, hΦ.map_zero hbij]; simp
  · have hρ0 : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦ hx0 (congrArg WithLp.ofLp h)
    have hρ1 : ‖WithLp.toLp 2 x‖ < 1 := by
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 < 1 := by
        rw [norm_toLp_two_sq]; simpa [mem_planarEllipseInt_iff] using hx
      nlinarith
    set ρ := ‖WithLp.toLp 2 x‖
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
    have hρ2_inv : 1 < (ρ ^ 2)⁻¹ := one_lt_inv_iff₀.mpr ⟨hρ2, by nlinarith⟩
    obtain ⟨a, b, ha, hb, hKρ⟩ := hK_std ρ hρ0 hρ1
    have hx_K : x ∈ planarCircle ρ := rfl
    have hΦx_K : Φ x ∈ planarEllipse (Matrix.diagonal ![a, b]) := hKρ ▸ ⟨x, hx_K, rfl⟩
    refine ⟨fun hx1 ↦ ?_, fun hx0_coord ↦ ?_⟩
    · have hE1 := posDef_diagonal_two (zero_lt_one.trans hρ2_inv) zero_lt_one
      have hpsd1 : (Matrix.diagonal ![(ρ ^ 2)⁻¹, 1] - 1).PosSemidef := by
        have hd : Matrix.diagonal ![(ρ ^ 2)⁻¹, 1] - 1 = Matrix.diagonal ![(ρ ^ 2)⁻¹ - 1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hd, posSemidef_diagonal_iff]; intro i; fin_cases i
        · exact sub_nonneg.mpr hρ2_inv.le
        · exact le_rfl
      obtain ⟨α, hα, hE1_img⟩ := image_inner_tilted_of_unit_action hbij hΦ hK hpres hE1
        (fun h ↦ by
          have h00 := congrFun (congrFun h 0) 0
          change (ρ ^ 2)⁻¹ = 1 at h00; linarith)
        (by rw [Matrix.det_fin_two]; simp) hpsd1
        (p := ![0, 1]) (by rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec]; norm_num)
        (ψ := Real.pi / 2) (by rw [he1, Real.cos_pi_div_two, Real.sin_pi_div_two])
      have hM1 : tiltedUnitEllipseMatrix (Real.pi / 2) α = Matrix.diagonal ![α, 1] := by
        rw [tiltedUnitEllipseMatrix_eq_of, Real.sin_pi_div_two, Real.cos_pi_div_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM1] at hE1_img
      have hx_E1 : x ∈ planarEllipse (Matrix.diagonal ![(ρ ^ 2)⁻¹, 1]) := by
        rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec, hx1]
        have hx0_sq : x 0 ^ 2 = ρ ^ 2 := by
          have := norm_toLp_two_sq x
          simp only [dotProduct, Fin.sum_univ_two, hx1, mul_zero, add_zero] at this
          linear_combination -this
        rw [hx0_sq, sq (0 : ℝ), mul_zero, one_mul, add_zero, inv_mul_cancel₀ hρ2.ne']
      have ht_pre :
          TouchesEllipse (planarCircle ρ) (planarEllipse (Matrix.diagonal ![(ρ ^ 2)⁻¹, 1])) := by
        rw [planarCircle_eq_planarEllipse hρ0,
          touchesEllipse_planarEllipse_iff (PosDef.one.smul (inv_pos.mpr hρ2)) hE1]
        refine ⟨fun h ↦ by
            have h11 := congrFun (congrFun h 1) 1
            change (ρ ^ 2)⁻¹ * 1 = 1 at h11; linarith, ?_⟩
        rw [Matrix.det_fin_two]
        have h00 : ((ρ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            Matrix.diagonal ![(ρ ^ 2)⁻¹, 1]) 0 0 = 0 := by simp
        have h01 : ((ρ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            Matrix.diagonal ![(ρ ^ 2)⁻¹, 1]) 0 1 = 0 := by simp
        rw [h00, h01]; ring
      have ht_img := (hΦ.touchesEllipse_iff hbij (isConcentricEllipse_planarCircle hρ0)
        (isConcentricEllipse_planarEllipse hE1)).mp ht_pre
      rw [hKρ, hE1_img] at ht_img
      have htouch_iff := touchesEllipse_planarEllipse_iff
        (posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb))
        (posDef_diagonal_two (zero_lt_one.trans hα) zero_lt_one)
      have hdet0 := (htouch_iff.mp ht_img).2
      rw [Matrix.det_fin_two] at hdet0
      have hd00 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![α, 1]) 0 0 = a - α := rfl
      have hd01 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![α, 1]) 0 1 = 0 := by simp
      have hd11 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![α, 1]) 1 1 = b - 1 := rfl
      rw [hd00, hd01, hd11, zero_mul, sub_zero] at hdet0
      have ha_eq : a = α :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_right (sub_pos.mpr hb).ne')
      have hΦx_E1 : Φ x ∈ planarEllipse (Matrix.diagonal ![α, 1]) := hE1_img ▸ ⟨x, hx_E1, rfl⟩
      rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hΦx_K hΦx_E1
      have hdiff : (b - 1) * (Φ x 1) ^ 2 = 0 := by
        rw [ha_eq] at hΦx_K; linear_combination hΦx_K - hΦx_E1
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr hb).ne')
    · have hE2 := posDef_diagonal_two zero_lt_one (zero_lt_one.trans hρ2_inv)
      have hpsd2 : (Matrix.diagonal ![1, (ρ ^ 2)⁻¹] - 1).PosSemidef := by
        have hd : Matrix.diagonal ![1, (ρ ^ 2)⁻¹] - 1 = Matrix.diagonal ![0, (ρ ^ 2)⁻¹ - 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hd, posSemidef_diagonal_iff]; intro i; fin_cases i
        · exact le_rfl
        · exact sub_nonneg.mpr hρ2_inv.le
      obtain ⟨β, hβ, hE2_img⟩ := image_inner_tilted_of_unit_action hbij hΦ hK hpres hE2
        (fun h ↦ by
          have h11 := congrFun (congrFun h 1) 1
          change (ρ ^ 2)⁻¹ = 1 at h11; linarith)
        (by rw [Matrix.det_fin_two]; simp) hpsd2
        (p := ![1, 0]) (by rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec]; norm_num)
        (ψ := 0) (by rw [he0, Real.cos_zero, Real.sin_zero])
      have hM2 : tiltedUnitEllipseMatrix 0 β = Matrix.diagonal ![1, β] := by
        rw [tiltedUnitEllipseMatrix_eq_of, Real.sin_zero, Real.cos_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hM2] at hE2_img
      have hx_E2 : x ∈ planarEllipse (Matrix.diagonal ![1, (ρ ^ 2)⁻¹]) := by
        rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec, hx0_coord]
        have hx1_sq : x 1 ^ 2 = ρ ^ 2 := by
          have := norm_toLp_two_sq x
          simp only [dotProduct, Fin.sum_univ_two, hx0_coord, mul_zero, zero_add] at this
          linear_combination -this
        rw [hx1_sq, sq (0 : ℝ), mul_zero, one_mul, zero_add, inv_mul_cancel₀ hρ2.ne']
      have ht_pre :
          TouchesEllipse (planarCircle ρ) (planarEllipse (Matrix.diagonal ![1, (ρ ^ 2)⁻¹])) := by
        rw [planarCircle_eq_planarEllipse hρ0,
          touchesEllipse_planarEllipse_iff (PosDef.one.smul (inv_pos.mpr hρ2)) hE2]
        refine ⟨fun h ↦ by
            have h00 := congrFun (congrFun h 0) 0
            change (ρ ^ 2)⁻¹ * 1 = 1 at h00; linarith, ?_⟩
        rw [Matrix.det_fin_two]
        have h10 : ((ρ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            Matrix.diagonal ![1, (ρ ^ 2)⁻¹]) 1 0 = 0 := by simp
        have h11 : ((ρ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            Matrix.diagonal ![1, (ρ ^ 2)⁻¹]) 1 1 = 0 := by simp
        rw [h10, h11]; ring
      have ht_img := (hΦ.touchesEllipse_iff hbij (isConcentricEllipse_planarCircle hρ0)
        (isConcentricEllipse_planarEllipse hE2)).mp ht_pre
      rw [hKρ, hE2_img] at ht_img
      have htouch_iff := touchesEllipse_planarEllipse_iff
        (posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb))
        (posDef_diagonal_two zero_lt_one (zero_lt_one.trans hβ))
      have hdet0 := (htouch_iff.mp ht_img).2
      rw [Matrix.det_fin_two] at hdet0
      have hd00 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![1, β]) 0 0 = a - 1 := rfl
      have hd01 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![1, β]) 0 1 = 0 := by simp
      have hd11 : (Matrix.diagonal ![a, b] - Matrix.diagonal ![1, β]) 1 1 = b - β := rfl
      rw [hd00, hd01, hd11, zero_mul, sub_zero] at hdet0
      have hb_eq : b = β :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left (sub_pos.mpr ha).ne')
      have hΦx_E2 : Φ x ∈ planarEllipse (Matrix.diagonal ![1, β]) := hE2_img ▸ ⟨x, hx_E2, rfl⟩
      rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hΦx_K hΦx_E2
      have hdiff : (a - 1) * (Φ x 0) ^ 2 = 0 := by
        rw [hb_eq] at hΦx_K; linear_combination hΦx_K - hΦx_E2
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr ha).ne')

/-- Polar-angle action on the right half of the unit circle `unitCircle2D` (`cos θ > 0`). -/
theorem unitCircle_diag_angle_image {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {μ lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam)
    (hK_act : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x))
    {θ : ℝ} (hcos : 0 < Real.cos θ) :
    Φ ![Real.cos θ, Real.sin θ] =
      ![Real.cos (Real.arctan (lam / μ * Real.tan θ)),
        Real.sin (Real.arctan (lam / μ * Real.tan θ))] := by
  have hm : ![Real.cos θ, Real.sin θ] ∈ unitCircle2D := by
    rw [mem_unitCircle2D_iff]; simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    linear_combination Real.sin_sq_add_cos_sq θ
  rw [hK_act _ hm]
  have hTv : Matrix.diagonal ![μ, lam] *ᵥ ![Real.cos θ, Real.sin θ] =
      ![μ * Real.cos θ, lam * Real.sin θ] := by
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  rw [hTv]
  set t := lam / μ * Real.tan θ
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hnorm : ‖WithLp.toLp 2 ![μ * Real.cos θ, lam * Real.sin θ]‖ =
      μ * Real.cos θ * Real.sqrt (1 + t ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_toLp_two_sq, mul_pow, Real.sq_sqrt h1t.le]
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, t,
      Real.tan_eq_sin_div_cos]
    field_simp [hμ.ne', hcos.ne']
  rw [hnorm, Real.cos_arctan, Real.sin_arctan]
  ext i; fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]
    change (μ * Real.cos θ * Real.sqrt (1 + t ^ 2))⁻¹ * (μ * Real.cos θ) =
      1 / Real.sqrt (1 + t ^ 2)
    field_simp [hμ.ne', hcos.ne', (Real.sqrt_pos.mpr h1t).ne']
  · simp only [Pi.smul_apply, smul_eq_mul]
    change (μ * Real.cos θ * Real.sqrt (1 + t ^ 2))⁻¹ * (lam * Real.sin θ) =
      t / Real.sqrt (1 + t ^ 2)
    dsimp [t]; rw [Real.tan_eq_sin_div_cos]
    field_simp [hμ.ne', hcos.ne', (Real.sqrt_pos.mpr h1t).ne']

/-- Tangency and containment properties of `tiltedUnitEllipseMatrix θ r` (`r > 1`) against
`unitCircle2D` and `planarEllipse (r • 1)`. -/
theorem tilted_touches_circle_and_unit {θ r : ℝ} (hr : 1 < r) :
    let Q := tiltedUnitEllipseMatrix θ r
    let C := (r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Q.PosDef ∧ Q ≠ 1 ∧ (Q - 1).det = 0 ∧ (Q - 1).PosSemidef ∧
      ![Real.cos θ, Real.sin θ] ∈ planarEllipse Q ∧
      planarEllipse C ⊆ planarEllipse Q ∪ ellipseInt (planarEllipse Q) ∧
      TouchesEllipse (planarEllipse C) (planarEllipse Q) := by
  intro Q C
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hQ : Q.PosDef := posDef_tiltedUnitEllipseMatrix_iff.mpr hr0
  have hC : C.PosDef := PosDef.one.smul hr0
  have hsub1 : Q - 1 = rot2 θ * Matrix.diagonal ![0, r - 1] * (rot2 θ)ᵀ := by
    have hd : Matrix.diagonal ![1, r] - 1 = Matrix.diagonal ![0, r - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    dsimp only [Q]
    rw [tiltedUnitEllipseMatrix_def, ← hd, mul_sub, sub_mul, mul_one, rot2_mul_transpose]
  have hne : Q ≠ 1 := fun h ↦ by
    have h0 : (rot2 θ)ᵀ * (Q - 1) * rot2 θ = 0 := by rw [h, sub_self, mul_zero, zero_mul]
    rw [hsub1] at h0
    have hsimp : (rot2 θ)ᵀ * (rot2 θ * Matrix.diagonal ![0, r - 1] * (rot2 θ)ᵀ) * rot2 θ =
        Matrix.diagonal ![0, r - 1] := by
      simp only [Matrix.mul_assoc, transpose_mul_rot2, mul_one]
      rw [← Matrix.mul_assoc, transpose_mul_rot2, one_mul]
    rw [hsimp] at h0
    have := congrFun (congrFun h0 1) 1; simp at this; linarith
  have hdet1 : (Q - 1).det = 0 := by
    rw [hsub1, det_mul, det_mul, det_diagonal, Fin.prod_univ_two]; simp
  have hpsd1 : (Q - 1).PosSemidef := by
    rw [hsub1]
    have hD : (Matrix.diagonal ![0, r - 1]).PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by
      fin_cases i
      · exact le_rfl
      · exact sub_nonneg.mpr hr.le
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (isUnit_rot2 θ)).mpr hD
  have hpt : ![Real.cos θ, Real.sin θ] ∈ planarEllipse Q := by
    have hRe0 : rot2 θ *ᵥ ![1, 0] = ![Real.cos θ, Real.sin θ] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [← hRe0, mem_planarEllipse_iff]
    change (rot2 θ *ᵥ ![1, 0]) ⬝ᵥ (tiltedUnitEllipseMatrix θ r *ᵥ (rot2 θ *ᵥ ![1, 0])) = 1
    rw [tiltedUnitEllipseMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, transpose_mul_rot2, one_mulVec, dotProduct_diagonal_mulVec]
    norm_num
  have hsubC : C - Q = rot2 θ * Matrix.diagonal ![r - 1, 0] * (rot2 θ)ᵀ := by
    have hd : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![1, r] =
        Matrix.diagonal ![r - 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    dsimp only [C, Q]
    rw [tiltedUnitEllipseMatrix_def, ← hd, mul_sub, sub_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_one, rot2_mul_transpose]
  have hpsdC : (C - Q).PosSemidef := by
    rw [hsubC]
    have hD : (Matrix.diagonal ![r - 1, 0]).PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by
      fin_cases i
      · exact sub_nonneg.mpr hr.le
      · exact le_rfl
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (isUnit_rot2 θ)).mpr hD
  have hneC : C ≠ Q := fun h ↦ by
    have h0 : (rot2 θ)ᵀ * (C - Q) * rot2 θ = 0 := by rw [h, sub_self, mul_zero, zero_mul]
    rw [hsubC] at h0
    have hsimp : (rot2 θ)ᵀ * (rot2 θ * Matrix.diagonal ![r - 1, 0] * (rot2 θ)ᵀ) * rot2 θ =
        Matrix.diagonal ![r - 1, 0] := by
      simp only [Matrix.mul_assoc, transpose_mul_rot2, mul_one]
      rw [← Matrix.mul_assoc, transpose_mul_rot2, one_mul]
    rw [hsimp] at h0
    have := congrFun (congrFun h0 0) 0; simp at this; linarith
  have hdetC : (C - Q).det = 0 := by
    rw [hsubC, det_mul, det_mul, det_diagonal, Fin.prod_univ_two]; simp
  refine ⟨hQ, hne, hdet1, hpsd1, hpt, ?_, ?_⟩
  · rw [ellipseInt_planarEllipse hQ,
      planarEllipse_subset_union_planarEllipseInt_iff hC hQ.isHermitian]
    exact hpsdC
  · exact (touchesEllipse_planarEllipse_iff hC hQ).mpr ⟨hneC, hdetC⟩

end Papers.arxiv_2402_13083
