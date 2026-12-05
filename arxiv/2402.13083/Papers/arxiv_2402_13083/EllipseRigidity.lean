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

public import Papers.arxiv_2402_13083.TiltedTangency
import Mathlib.Data.Set.Card

/-!
# Planar Concentric Ellipse Rigidity (`arXiv:2402.13083v1`, Section 3 Part 2b)

This module completes Section 3 (lines 664–670 and 993–1101) of G. Dolinar, D. Ilišević,
B. Kuzma, and J. Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with
respect to minus partial order"* (`arXiv:2402.13083v1`,
`MPO-PSD1.tex`), building on
`Papers.arxiv_2402_13083.TiltedTangency`: Step 10's circle-image formula for `r > 4`, Steps
11–14's rational quadric extension, the antipodal sign counterexample off the unit circle, and
Step 15's planar concentric ellipse rigidity theorem. All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Antipodal sign counterexample off the unit circle**:
  `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id`.
- **Planar concentric ellipse rigidity (Steps 1–15)**:
  `Papers.arxiv_2402_13083.eq_and_apply_eq_or_neg_of_mapsConcentricEllipses`,
  `Papers.arxiv_2402_13083.eq_on_unitCircle2D_of_mapsConcentricEllipses`.

## Source correspondence

- Step 10 (`\label{eq:new-ab}`, lines 993–1006), Step 11 (`\label{eq:Phi(x+iy)}`,
  lines 1008–1037), Step 12 (`\label{eq:ABC}`, lines 1040–1052),
  Step 13 (`\label{eq:surject}`, lines 1054–1070), Step 14 (`\label{eq:Phi(z)}`, lines 1071–1078),
  and Step 15 (lines 1080–1099):
  `Papers.arxiv_2402_13083.eq_and_apply_eq_or_neg_of_mapsConcentricEllipses`,
  `Papers.arxiv_2402_13083.eq_on_unitCircle2D_of_mapsConcentricEllipses`,
  `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id`.

## Formalization Notes

- Note 4 (`README.md#formalization-notes` Erratum 4; Section 3 narrative claim in lines 665–670 and
  Step 15 conclusion
  in line 1099 of `arXiv:2402.13083v1`): every concentric ellipse `E_Q` is centrally symmetric
  (`-x ∈ E_Q ↔ x ∈ E_Q`), so Step 11 determines `Φ(z)` up to a pointwise
  sign `±` off the unit circle, as witnessed by flipping the circle `‖x‖ = 1 / 2` to `-x` while
  fixing all other points
  (`Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id`). The
  repaired theorem `Papers.arxiv_2402_13083.eq_and_apply_eq_or_neg_of_mapsConcentricEllipses`
  establishes `λ = μ` and `∀ x, Φ x = x ∨ Φ x = -x` (with `Φ x = x` on the unit circle via
  `Papers.arxiv_2402_13083.eq_on_unitCircle2D_of_mapsConcentricEllipses`), which suffices for
  Section 4 Step 6 since `x ⊗ xᵀ = (-x) ⊗ (-x)ᵀ`.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix Set
open scoped Matrix

/-! ### 1. Pointwise antipodal sign counterexample off the unit circle -/

private lemma norm_toLp_two_sq (x : Fin 2 → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, dotProduct, sq]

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

private lemma planarEllipse_diagonal_subset_int_one {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    planarEllipse (Matrix.diagonal ![a, b]) ⊆ planarEllipseInt 1 := by
  have hQ := posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb)
  rw [planarEllipse_subset_int_one_iff_sub_one_posDef hQ]
  have hd : Matrix.diagonal ![a, b] - 1 = Matrix.diagonal ![a - 1, b - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd]; exact posDef_diagonal_two (sub_pos.mpr ha) (sub_pos.mpr hb)

/-- Counterexample to pointwise identity off the unit circle: the involution `Φ x = -x` on the
circle `x ⬝ᵥ x = 1 / 4` and `Φ x = x` elsewhere is a bijection of `ℝ²` fixing every concentric
ellipse and `planarEllipseInt 1` setwise and acting as `x ↦ T x / ‖T x‖` on `unitCircle2D`
(`T = diag(1, 1)`), yet `Φ ![1 / 2, 0] ≠ ![1 / 2, 0]`. -/
theorem exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id :
    ∃ (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (μ lam : ℝ),
      let T := Matrix.diagonal ![μ, lam]
      0 < μ ∧ 0 < lam ∧ Function.Bijective Φ ∧ MapsConcentricEllipsesInto Φ ∧
        (∀ E : Set (Fin 2 → ℝ), IsConcentricEllipse E → Φ '' E = E) ∧
        Φ '' planarEllipseInt 1 = planarEllipseInt 1 ∧
        (∀ x ∈ unitCircle2D, Φ x = (‖WithLp.toLp 2 (T *ᵥ x)‖)⁻¹ • (T *ᵥ x)) ∧
        Φ ![(1 : ℝ) / 2, 0] ≠ ![(1 : ℝ) / 2, 0] ∧ Φ ≠ id := by
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ if x ⬝ᵥ x = (1 : ℝ) / 4 then -x else x
  have hinv : Function.Involutive Φ := fun x ↦ by
    dsimp only [Φ]
    split_ifs with hx hnx
    · exact neg_neg x
    · exfalso; apply hnx; simpa using hx
    · rfl
  have hbij : Function.Bijective Φ := hinv.bijective
  have hfixE : ∀ E : Set (Fin 2 → ℝ), IsConcentricEllipse E → Φ '' E = E := by
    rintro _ ⟨Q, _, rfl⟩
    have hmem : ∀ x, Φ x ∈ planarEllipse Q ↔ x ∈ planarEllipse Q := fun x ↦ by
      dsimp only [Φ]; split_ifs
      · exact neg_mem_planarEllipse_iff
      · rfl
    ext y; refine ⟨?_, fun hy ↦ ⟨Φ y, (hmem y).mpr hy, hinv y⟩⟩
    rintro ⟨x, hx, rfl⟩; exact (hmem x).mpr hx
  have hInt : Φ '' planarEllipseInt 1 = planarEllipseInt 1 := by
    have hmem : ∀ x, Φ x ∈ planarEllipseInt 1 ↔ x ∈ planarEllipseInt 1 := fun x ↦ by
      dsimp only [Φ]; split_ifs <;> simp [mem_planarEllipseInt_iff]
    ext y; refine ⟨?_, fun hy ↦ ⟨Φ y, (hmem y).mpr hy, hinv y⟩⟩
    rintro ⟨x, hx, rfl⟩; exact (hmem x).mpr hx
  have hne : Φ ![(1 : ℝ) / 2, 0] ≠ ![(1 : ℝ) / 2, 0] := by
    have hd : (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) ⬝ᵥ ![(1 : ℝ) / 2, 0] = (1 : ℝ) / 4 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    dsimp only [Φ]; split_ifs with hcond
    · intro h; have h0 := congrFun h 0; norm_num at h0
    · exact absurd hd hcond
  refine ⟨Φ, 1, 1, zero_lt_one, zero_lt_one, hbij,
    fun E hE ↦ ⟨E, hE, (hfixE E hE).subset⟩, hfixE, hInt, ?_, hne,
    fun hid ↦ hne (congrFun hid _)⟩
  intro x hx
  have hx1 : x ⬝ᵥ x = 1 := mem_unitCircle2D_iff.mp hx
  have hx4 : x ⬝ᵥ x ≠ (1 : ℝ) / 4 := by linarith
  have hTx : Matrix.diagonal ![(1 : ℝ), 1] *ᵥ x = x := by
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hnorm : ‖WithLp.toLp 2 x‖ = 1 :=
    mem_planarCircle_iff.mp (unitCircle2D_eq_planarCircle_one ▸ hx)
  dsimp only [Φ]; split_ifs with hcond
  · exact absurd hcond hx4
  · rw [hTx, hnorm, inv_one, one_smul]

/-! ### 2. Inner circle-image formula -/

private lemma inner_circle_image_formula {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hK : Φ '' unitCircle2D = unitCircle2D)
    (hK_act : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x))
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)))
    (hK_std : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∃ a b : ℝ, 1 < a ∧ 1 < b ∧
        Φ '' planarCircle ρ = planarEllipse (Matrix.diagonal ![a, b]))
    (haxis : ∀ x ∈ planarEllipseInt 1, (x 1 = 0 → (Φ x) 1 = 0) ∧ (x 0 = 0 → (Φ x) 0 = 0)) :
    let γ := lam / μ
    ∃ a₀ : ℝ, 1 < a₀ ∧
      ∀ r : ℝ, 4 < r →
        Φ '' planarCircle (1 / Real.sqrt r) =
          planarEllipse (Matrix.diagonal ![(a₀ - 1) * (r - 1) / 3 + 1,
            (a₀ - 1) * (r - 1) / (3 * γ ^ 2) + 1]) := by
  intro γ
  have hγ : 0 < γ := div_pos hlam hμ
  obtain ⟨a₀, b₀, ha₀, hb₀, hKhalf⟩ := hK_std (1 / 2) (by norm_num) (by norm_num)
  have hfour : ∀ φ ∈ Set.Ioo 0 (Real.pi / 2),
      let r := 1 + 3 / Real.cos φ ^ 2
      let ψ₁ := Real.arctan (γ * Real.tan φ)
      let ψ₂ := Real.arctan (γ * (Real.tan φ)⁻¹)
      4 < r ∧ ∃ r₁ > 1, ∃ r₂ > 1,
        let E₁ := planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁)
        let E₂ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁)
        let E₃ := planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂)
        let E₄ := planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂)
        planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 0 = 0} ⊆ E₁ ∩ E₂ ∧
        planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 1 = 0} ⊆ E₃ ∩ E₄ ∧
        ∃ a b : ℝ, 1 < a ∧ 1 < b ∧
          Φ '' planarCircle (1 / Real.sqrt r) = planarEllipse (Matrix.diagonal ![a, b]) ∧
          planarEllipse (Matrix.diagonal ![a, b]) ⊆ E₁ ∪ ellipseInt E₁ ∧
          planarEllipse (Matrix.diagonal ![a, b]) ⊆ E₂ ∪ ellipseInt E₂ ∧
          planarEllipse (Matrix.diagonal ![a, b]) ⊆ E₃ ∪ ellipseInt E₃ ∧
          planarEllipse (Matrix.diagonal ![a, b]) ⊆ E₄ ∪ ellipseInt E₄ ∧
          TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b])) E₁ ∧
          TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b])) E₂ ∧
          TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b])) E₃ ∧
          TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b])) E₄ := by
    intro φ hφ r ψ₁ ψ₂
    have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hsin : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hcos_lt : Real.cos φ ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq φ
      nlinarith [sq_pos_of_pos hsin]
    have hr4 : 4 < r := by
      have : 3 < 3 / Real.cos φ ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hcos)]; nlinarith
      dsimp [r]; linarith
    have hr1 : 1 < r := by linarith
    have hr0 : 0 < r := by linarith
    have hρ0 : 0 < 1 / Real.sqrt r := div_pos zero_lt_one (Real.sqrt_pos.mpr hr0)
    have hρ1 : 1 / Real.sqrt r < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr hr0), Real.lt_sqrt zero_le_one]; linarith
    have hCr : planarCircle (1 / Real.sqrt r) = planarEllipse (r • 1) := by
      rw [planarCircle_eq_planarEllipse hρ0]
      congr 1; rw [div_pow, one_pow, Real.sq_sqrt hr0.le, one_div, inv_inv]
    have hval4 : r * Real.cos φ ^ 2 + Real.sin φ ^ 2 = 4 := by
      have h1 : (r - 1) * Real.cos φ ^ 2 = 3 := by
        dsimp [r]; field_simp [hcos.ne']; ring
      linear_combination h1 + Real.sin_sq_add_cos_sq φ
    have hval4_inv :
        r * Real.sin (Real.pi / 2 - φ) ^ 2 + Real.cos (Real.pi / 2 - φ) ^ 2 = 4 := by
      rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; exact hval4
    have hmk : ∀ θ : ℝ, Real.cos θ > 0 →
        ∃ r' > 1, Φ '' planarEllipse (tiltedUnitEllipseMatrix θ r) =
          planarEllipse (tiltedUnitEllipseMatrix (Real.arctan (γ * Real.tan θ)) r') := by
      intro θ hcosθ
      obtain ⟨hQ, hne, hdet, hpsd, hpt, _, _⟩ := tilted_touches_circle_and_unit (θ := θ) hr1
      exact image_inner_tilted_of_unit_action hbij hΦ hK hpres hQ hne hdet hpsd hpt
        (unitCircle_diag_angle_image hμ hlam hK_act hcosθ)
    have hcos_neg : 0 < Real.cos (-φ) := by rw [Real.cos_neg]; exact hcos
    have hcos_c : 0 < Real.cos (Real.pi / 2 - φ) := by rw [Real.cos_pi_div_two_sub]; exact hsin
    have hcos_nc : 0 < Real.cos (-(Real.pi / 2 - φ)) := by
      rw [Real.cos_neg, Real.cos_pi_div_two_sub]; exact hsin
    obtain ⟨r₁, hr₁, hE1⟩ := hmk φ hcos
    obtain ⟨r₁', hr₁', hE2⟩ := hmk (-φ) hcos_neg
    obtain ⟨r₂, hr₂, hE3⟩ := hmk (Real.pi / 2 - φ) hcos_c
    obtain ⟨r₂', hr₂', hE4⟩ := hmk (-(Real.pi / 2 - φ)) hcos_nc
    have hψ₁_neg : Real.arctan (γ * Real.tan (-φ)) = -ψ₁ := by
      rw [Real.tan_neg, mul_neg, Real.arctan_neg]
    have htan_sub : Real.tan (Real.pi / 2 - φ) = (Real.tan φ)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        Real.tan_eq_sin_div_cos, inv_div]
    have hψ₂_pos : Real.arctan (γ * Real.tan (Real.pi / 2 - φ)) = ψ₂ := by
      rw [htan_sub]
    have hψ₂_neg : Real.arctan (γ * Real.tan (-(Real.pi / 2 - φ))) = -ψ₂ := by
      rw [Real.tan_neg, htan_sub, mul_neg, Real.arctan_neg]
    rw [hψ₁_neg] at hE2; rw [hψ₂_pos] at hE3; rw [hψ₂_neg] at hE4
    have hy_orig : ![0, (1 : ℝ) / 2] ∈
        planarEllipse (tiltedUnitEllipseMatrix φ r) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-φ) r) := by
      have h := tiltedUnitEllipseMatrix_inter_vertical hr0 φ
      dsimp only at h
      rw [hval4, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
      exact (h ▸ Or.inl rfl : ![0, (1 : ℝ) / 2] ∈ _ ∩ {x | x 0 = 0}).1
    have hx_orig : ![(1 : ℝ) / 2, 0] ∈
        planarEllipse (tiltedUnitEllipseMatrix (Real.pi / 2 - φ) r) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-(Real.pi / 2 - φ)) r) := by
      have h := tiltedUnitEllipseMatrix_inter_horizontal hr0 (Real.pi / 2 - φ)
      dsimp only at h
      rw [hval4_inv, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
      exact (h ▸ Or.inl rfl : ![(1 : ℝ) / 2, 0] ∈ _ ∩ {x | x 1 = 0}).1
    have hy_int : ![0, (1 : ℝ) / 2] ∈ planarEllipseInt 1 := by
      simp [mem_planarEllipseInt_iff, dotProduct, Fin.sum_univ_two]; norm_num
    have hx_int : ![(1 : ℝ) / 2, 0] ∈ planarEllipseInt 1 := by
      simp [mem_planarEllipseInt_iff, dotProduct, Fin.sum_univ_two]; norm_num
    have hy_Khalf : ![0, (1 : ℝ) / 2] ∈ planarCircle (1 / 2) := by
      rw [mem_planarCircle_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_toLp_two_sq]; simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hx_Khalf : ![(1 : ℝ) / 2, 0] ∈ planarCircle (1 / 2) := by
      rw [mem_planarCircle_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [norm_toLp_two_sq]; simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hΦy_axis : (Φ ![0, (1 : ℝ) / 2]) 0 = 0 := (haxis _ hy_int).2 rfl
    have hΦx_axis : (Φ ![(1 : ℝ) / 2, 0]) 1 = 0 := (haxis _ hx_int).1 rfl
    have hΦy_E0 :
        Φ ![0, (1 : ℝ) / 2] ∈ planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 0 = 0} :=
      ⟨hKhalf ▸ ⟨_, hy_Khalf, rfl⟩, hΦy_axis⟩
    have hΦx_E0 :
        Φ ![(1 : ℝ) / 2, 0] ∈ planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 1 = 0} :=
      ⟨hKhalf ▸ ⟨_, hx_Khalf, rfl⟩, hΦx_axis⟩
    obtain ⟨hE0_y, hE0_x, _, _⟩ := existsUnique_tiltedUnitEllipse_inter_axis ha₀ hb₀ hγ hφ
    have hΦy_in : Φ ![0, (1 : ℝ) / 2] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁') :=
      ⟨hE1 ▸ ⟨_, hy_orig.1, rfl⟩, hE2 ▸ ⟨_, hy_orig.2, rfl⟩⟩
    have hΦx_in : Φ ![(1 : ℝ) / 2, 0] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂) ∩
        planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂') :=
      ⟨hE3 ▸ ⟨_, hx_orig.1, rfl⟩, hE4 ▸ ⟨_, hx_orig.2, rfl⟩⟩
    have hy_both : ![0, 1 / Real.sqrt b₀] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁) ∧
        ![0, 1 / Real.sqrt b₀] ∈ planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁') := by
      rw [hE0_y] at hΦy_E0
      have hneg_pt : ![0, -1 / Real.sqrt b₀] = -![0, 1 / Real.sqrt b₀] := by
        ext i; fin_cases i <;> simp [neg_div]
      rcases hΦy_E0 with h | h
      · exact h ▸ hΦy_in
      · rw [h, hneg_pt] at hΦy_in
        exact ⟨neg_mem_planarEllipse_iff.mp hΦy_in.1, neg_mem_planarEllipse_iff.mp hΦy_in.2⟩
    have hx_both : ![1 / Real.sqrt a₀, 0] ∈ planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂) ∧
        ![1 / Real.sqrt a₀, 0] ∈ planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂') := by
      rw [hE0_x] at hΦx_E0
      have hneg_pt : ![-1 / Real.sqrt a₀, 0] = -![1 / Real.sqrt a₀, 0] := by
        ext i; fin_cases i <;> simp [neg_div]
      rcases hΦx_E0 with h | h
      · exact h ▸ hΦx_in
      · rw [h, hneg_pt] at hΦx_in
        exact ⟨neg_mem_planarEllipse_iff.mp hΦx_in.1, neg_mem_planarEllipse_iff.mp hΦx_in.2⟩
    have hcos₁ : 0 < Real.cos ψ₁ := Real.cos_arctan_pos _
    have htanφ : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
    have hsin₂ : 0 < Real.sin ψ₂ := Real.sin_arctan_pos.mpr (mul_pos hγ (inv_pos.mpr htanφ))
    have hmat_eval : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ} {p : Fin 2 → ℝ},
        p ∈ planarEllipse M → p ⬝ᵥ (M *ᵥ p) = 1 := fun hm ↦ hm
    have hr₁_eq : r₁ = r₁' := by
      have hm1 := hmat_eval hy_both.1
      have hm2 := hmat_eval hy_both.2
      rw [tiltedUnitEllipseMatrix_eq_of] at hm1 hm2
      simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, cons_val_zero, cons_val_one,
        mul_zero, zero_mul, zero_add] at hm1 hm2
      rw [Real.cos_neg] at hm2
      have hdiff : (r₁ - r₁') * Real.cos ψ₁ ^ 2 * (1 / Real.sqrt b₀) ^ 2 = 0 := by
        linear_combination hm1 - hm2
      have hnz1 : Real.cos ψ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hcos₁.ne'
      have hnz2 : (1 / Real.sqrt b₀) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans hb₀)).ne')
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
        hnz2)).resolve_right hnz1)
    have hr₂_eq : r₂ = r₂' := by
      have hm1 := hmat_eval hx_both.1
      have hm2 := hmat_eval hx_both.2
      rw [tiltedUnitEllipseMatrix_eq_of] at hm1 hm2
      simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, cons_val_zero, cons_val_one,
        mul_zero, zero_mul, add_zero] at hm1 hm2
      rw [Real.sin_neg, neg_sq] at hm2
      have hdiff : (r₂ - r₂') * Real.sin ψ₂ ^ 2 * (1 / Real.sqrt a₀) ^ 2 = 0 := by
        linear_combination hm1 - hm2
      have hnz1 : Real.sin ψ₂ ^ 2 ≠ 0 := pow_ne_zero 2 hsin₂.ne'
      have hnz2 : (1 / Real.sqrt a₀) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (zero_lt_one.trans ha₀)).ne')
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
        hnz2)).resolve_right hnz1)
    subst hr₁_eq; subst hr₂_eq
    have hy_sub : planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 0 = 0} ⊆
        planarEllipse (tiltedUnitEllipseMatrix ψ₁ r₁) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-ψ₁) r₁) := by
      rw [hE0_y]
      have hneg_pt : ![0, -1 / Real.sqrt b₀] = -![0, 1 / Real.sqrt b₀] := by
        ext i; fin_cases i <;> simp [neg_div]
      rintro x (rfl | rfl)
      · exact hy_both
      · rw [hneg_pt]; exact ⟨neg_mem_planarEllipse_iff.mpr hy_both.1,
          neg_mem_planarEllipse_iff.mpr hy_both.2⟩
    have hx_sub : planarEllipse (Matrix.diagonal ![a₀, b₀]) ∩ {x | x 1 = 0} ⊆
        planarEllipse (tiltedUnitEllipseMatrix ψ₂ r₂) ∩
          planarEllipse (tiltedUnitEllipseMatrix (-ψ₂) r₂) := by
      rw [hE0_x]
      have hneg_pt : ![-1 / Real.sqrt a₀, 0] = -![1 / Real.sqrt a₀, 0] := by
        ext i; fin_cases i <;> simp [neg_div]
      rintro x (rfl | rfl)
      · exact hx_both
      · rw [hneg_pt]; exact ⟨neg_mem_planarEllipse_iff.mpr hx_both.1,
          neg_mem_planarEllipse_iff.mpr hx_both.2⟩
    obtain ⟨a, b, ha, hb, hKr⟩ := hK_std (1 / Real.sqrt r) hρ0 hρ1
    have htr : ∀ {θ ψ' r' : ℝ},
        Φ '' planarEllipse (tiltedUnitEllipseMatrix θ r) =
          planarEllipse (tiltedUnitEllipseMatrix ψ' r') →
        planarEllipse (Matrix.diagonal ![a, b]) ⊆
          planarEllipse (tiltedUnitEllipseMatrix ψ' r') ∪
            ellipseInt (planarEllipse (tiltedUnitEllipseMatrix ψ' r')) ∧
        TouchesEllipse (planarEllipse (Matrix.diagonal ![a, b]))
          (planarEllipse (tiltedUnitEllipseMatrix ψ' r')) := by
      intro θ ψ' r' hE_img
      obtain ⟨hQ, _, _, _, _, hsubC, htC⟩ := tilted_touches_circle_and_unit (θ := θ) hr1
      have hsub_img : Φ '' planarEllipse (r • 1) ⊆
          Φ '' planarEllipse (tiltedUnitEllipseMatrix θ r) ∪
            ellipseInt (Φ '' planarEllipse (tiltedUnitEllipseMatrix θ r)) := by
        rw [← hΦ.image_ellipseInt_eq_of_preserves hbij hpres
          (isConcentricEllipse_planarEllipse hQ), ← Set.image_union]
        exact Set.image_mono hsubC
      have ht_img := (hΦ.touchesEllipse_iff hbij
        (isConcentricEllipse_planarEllipse (PosDef.one.smul hr0))
        (isConcentricEllipse_planarEllipse hQ)).mp htC
      rw [← hCr, hKr, hE_img] at hsub_img ht_img
      exact ⟨hsub_img, ht_img⟩
    obtain ⟨hs1, ht1⟩ := htr hE1; obtain ⟨hs2, ht2⟩ := htr hE2
    obtain ⟨hs3, ht3⟩ := htr hE3; obtain ⟨hs4, ht4⟩ := htr hE4
    exact ⟨hr4, r₁, hr₁, r₂, hr₂, hy_sub, hx_sub, a, b, ha, hb, hKr,
      hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4⟩
  have hγ_eq : (a₀ - 1) / (b₀ - 1) = γ ^ 2 := by
    refine div_sub_one_eq_sq_of_forall_exists_standardEllipse_touches ha₀ hb₀ hγ fun φ hφ ↦ ?_
    obtain ⟨_, r₁, hr₁, r₂, hr₂, hy, hx, a, b, ha, hb, _, hs1, hs2, hs3, hs4,
      ht1, ht2, ht3, ht4⟩ := hfour φ hφ
    exact ⟨r₁, hr₁, r₂, hr₂, hy, hx, planarEllipse (Matrix.diagonal ![a, b]),
      ⟨a, b, zero_lt_one.trans ha, zero_lt_one.trans hb, rfl⟩,
      hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4⟩
  have hb₀_sub : b₀ - 1 = (a₀ - 1) / γ ^ 2 := by
    have h1 : a₀ - 1 = γ ^ 2 * (b₀ - 1) := (div_eq_iff (sub_pos.mpr hb₀).ne').mp hγ_eq
    exact (eq_div_iff (pow_ne_zero 2 hγ.ne')).mpr (by linarith)
  have hfor_ne7 : ∀ r : ℝ, 4 < r → r ≠ 7 →
      Φ '' planarCircle (1 / Real.sqrt r) =
        planarEllipse (Matrix.diagonal ![(a₀ - 1) * (r - 1) / 3 + 1,
          (a₀ - 1) * (r - 1) / (3 * γ ^ 2) + 1]) := by
    intro r hr4 hr7
    have ht_pos : 0 < Real.sqrt ((r - 4) / 3) :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))
    let φ := Real.arctan (Real.sqrt ((r - 4) / 3))
    have hφ : φ ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.mpr ht_pos, Real.arctan_lt_pi_div_two _⟩
    have htan_sq : Real.tan φ ^ 2 = (r - 4) / 3 := by
      dsimp [φ]; rw [Real.tan_arctan, Real.sq_sqrt (by linarith)]
    have hφ_ne : φ ≠ Real.pi / 4 := fun h ↦ hr7 <| by
      have h1 : Real.tan φ ^ 2 = 1 := by rw [h, Real.tan_pi_div_four, one_pow]
      linarith
    have hcos_sq : Real.cos φ ^ 2 = 3 / (r - 1) := by
      dsimp [φ]; rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by linarith)]
      field_simp [(by linarith : r - 1 ≠ 0)]; ring
    have hr_eq : 1 + 3 / Real.cos φ ^ 2 = r := by
      rw [hcos_sq]; field_simp [(by linarith : r - 1 ≠ 0)]; ring
    obtain ⟨_, r₁, hr₁, r₂, hr₂, hy, hx, a, b, ha, hb, hKr, hs1, _, _, _, ht1, _, ht3, _⟩ :=
      hfour φ hφ
    obtain ⟨ha_eq, hb_eq⟩ := eq_params_of_touches_tiltedUnitEllipses ha₀ hb₀ hγ hγ_eq
      (zero_lt_one.trans ha) (zero_lt_one.trans hb) hr₁ hr₂ hφ hφ_ne hy hx hs1 ht1 ht3
    rw [hr_eq] at hKr
    rw [hKr]; congr 2; ext i; fin_cases i
    · change a = (a₀ - 1) * (r - 1) / 3 + 1
      rw [ha_eq, htan_sq]; ring
    · change b = (a₀ - 1) * (r - 1) / (3 * γ ^ 2) + 1
      rw [hb_eq, htan_sq]
      have hb₀_eq : b₀ = (a₀ - 1) / γ ^ 2 + 1 := by linarith
      rw [hb₀_eq]; field_simp [hγ.ne']; ring
  refine ⟨a₀, ha₀, fun r hr4 ↦ ?_⟩
  by_cases hr7 : r = 7
  · subst hr7
    obtain ⟨a, b, ha, hb, hK7⟩ := hK_std (1 / Real.sqrt 7) (by positivity)
      (by rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt zero_le_one]; norm_num)
    have hmono : ∀ r' : ℝ, 4 < r' → r' ≠ 7 →
        (r' < 7 → (a₀ - 1) * (r' - 1) / 3 + 1 < a ∧
          (a₀ - 1) * (r' - 1) / (3 * γ ^ 2) + 1 < b) ∧
        (7 < r' → a < (a₀ - 1) * (r' - 1) / 3 + 1 ∧
          b < (a₀ - 1) * (r' - 1) / (3 * γ ^ 2) + 1) := by
      intro r' hr'4 hr'7
      have hr'0 : 0 < r' := by linarith
      have hCr' : planarCircle (1 / Real.sqrt r') = planarEllipse (r' • 1) := by
        rw [planarCircle_eq_planarEllipse (by positivity)]
        congr 1; rw [div_pow, one_pow, Real.sq_sqrt hr'0.le, one_div, inv_inv]
      have hC7 : planarCircle (1 / Real.sqrt 7) = planarEllipse ((7 : ℝ) • 1) := by
        rw [planarCircle_eq_planarEllipse (by positivity)]
        congr 1; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div, inv_inv]
      have hKr' := hfor_ne7 r' hr'4 hr'7
      have hA' : 0 < (a₀ - 1) * (r' - 1) / 3 + 1 := by
        have : 0 < (a₀ - 1) * (r' - 1) := mul_pos (sub_pos.mpr ha₀) (by linarith)
        linarith
      have hB' : 0 < (a₀ - 1) * (r' - 1) / (3 * γ ^ 2) + 1 := by
        have : 0 < (a₀ - 1) * (r' - 1) / (3 * γ ^ 2) :=
          div_pos (mul_pos (sub_pos.mpr ha₀) (by linarith)) (by positivity)
        linarith
      constructor
      · intro hlt
        have hsub :
            planarCircle (1 / Real.sqrt 7) ⊆ ellipseInt (planarCircle (1 / Real.sqrt r')) := by
          rw [hC7, hCr', ellipseInt_planarEllipse (PosDef.one.smul hr'0),
            planarEllipse_subset_planarEllipseInt_iff (PosDef.one.smul (by norm_num : (0 : ℝ) < 7))
              (PosDef.one.smul hr'0).isHermitian]
          have hd : (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - r' • 1 = (7 - r') • 1 := by
            rw [sub_smul]
          exact hd ▸ PosDef.one.smul (by linarith)
        have himg := (hpres _ _ (isConcentricEllipse_planarCircle (by positivity))
          (isConcentricEllipse_planarCircle (by positivity))).mp hsub
        rw [hK7, hKr', ellipseInt_planarEllipse (posDef_diagonal_two hA' hB')] at himg
        have himg' := (planarEllipse_subset_planarEllipseInt_iff
          (posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb))
          (posDef_diagonal_two hA' hB').isHermitian).mp himg
        have d0 := himg'.diag_pos (i := 0); have d1 := himg'.diag_pos (i := 1)
        change 0 < a - ((a₀ - 1) * (r' - 1) / 3 + 1) at d0
        change 0 < b - ((a₀ - 1) * (r' - 1) / (3 * γ ^ 2) + 1) at d1
        exact ⟨by linarith, by linarith⟩
      · intro hgt
        have hsub :
            planarCircle (1 / Real.sqrt r') ⊆ ellipseInt (planarCircle (1 / Real.sqrt 7)) := by
          rw [hC7, hCr', ellipseInt_planarEllipse (PosDef.one.smul (by norm_num : (0 : ℝ) < 7)),
            planarEllipse_subset_planarEllipseInt_iff (PosDef.one.smul hr'0)
              (PosDef.one.smul (by norm_num : (0 : ℝ) < 7)).isHermitian]
          have hd : r' • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (7 : ℝ) • 1 = (r' - 7) • 1 := by
            rw [sub_smul]
          exact hd ▸ PosDef.one.smul (by linarith)
        have himg := (hpres _ _ (isConcentricEllipse_planarCircle (by positivity))
          (isConcentricEllipse_planarCircle (by positivity))).mp hsub
        rw [hK7, hKr', ellipseInt_planarEllipse (posDef_diagonal_two (zero_lt_one.trans ha)
          (zero_lt_one.trans hb))] at himg
        have himg' := (planarEllipse_subset_planarEllipseInt_iff (posDef_diagonal_two hA' hB')
          (posDef_diagonal_two (zero_lt_one.trans ha) (zero_lt_one.trans hb)).isHermitian).mp
          himg
        have d0 := himg'.diag_pos (i := 0); have d1 := himg'.diag_pos (i := 1)
        change 0 < ((a₀ - 1) * (r' - 1) / 3 + 1) - a at d0
        change 0 < ((a₀ - 1) * (r' - 1) / (3 * γ ^ 2) + 1) - b at d1
        exact ⟨by linarith, by linarith⟩
    have ha7 : a = (a₀ - 1) * (7 - 1) / 3 + 1 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        set δ := min 1 (3 * (a - ((a₀ - 1) * (7 - 1) / 3 + 1)) / (2 * (a₀ - 1)))
        have hδ : 0 < δ := lt_min zero_lt_one
          (div_pos (by linarith) (mul_pos two_pos (sub_pos.mpr ha₀)))
        have hle : δ ≤ 3 * (a - ((a₀ - 1) * (7 - 1) / 3 + 1)) / (2 * (a₀ - 1)) := min_le_right _ _
        have hbound := (hmono (7 + δ) (by linarith) (by linarith)).2 (by linarith) |>.1
        have hmul : δ * (2 * (a₀ - 1)) ≤ 3 * (a - ((a₀ - 1) * (7 - 1) / 3 + 1)) :=
          (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr ha₀))).mp hle
        linarith
      · by_contra hlt; push Not at hlt
        set δ := min 1 (3 * (((a₀ - 1) * (7 - 1) / 3 + 1) - a) / (2 * (a₀ - 1)))
        have hδ : 0 < δ := lt_min zero_lt_one
          (div_pos (by linarith) (mul_pos two_pos (sub_pos.mpr ha₀)))
        have hle1 : δ ≤ 1 := min_le_left _ _
        have hle2 : δ ≤ 3 * (((a₀ - 1) * (7 - 1) / 3 + 1) - a) / (2 * (a₀ - 1)) :=
          min_le_right _ _
        have hbound := (hmono (7 - δ) (by linarith) (by linarith)).1 (by linarith) |>.1
        have hmul : δ * (2 * (a₀ - 1)) ≤ 3 * (((a₀ - 1) * (7 - 1) / 3 + 1) - a) :=
          (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr ha₀))).mp hle2
        linarith
    have hb7 : b = (a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1 := by
      have h3g : 0 < 3 * γ ^ 2 := by positivity
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        set δ := min 1 (3 * γ ^ 2 * (b - ((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1)) /
          (2 * (a₀ - 1)))
        have hδ : 0 < δ := lt_min zero_lt_one
          (div_pos (mul_pos h3g (by linarith)) (mul_pos two_pos (sub_pos.mpr ha₀)))
        have hle : δ ≤ 3 * γ ^ 2 * (b - ((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1)) /
            (2 * (a₀ - 1)) := min_le_right _ _
        have hbound := (hmono (7 + δ) (by linarith) (by linarith)).2 (by linarith) |>.2
        have hmul : δ * (2 * (a₀ - 1)) ≤
            3 * γ ^ 2 * (b - ((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1)) :=
          (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr ha₀))).mp hle
        have hbd : (a₀ - 1) * (7 + δ - 1) / (3 * γ ^ 2) - (a₀ - 1) * (7 - 1) / (3 * γ ^ 2) =
            δ * (a₀ - 1) / (3 * γ ^ 2) := by ring
        have h1 : δ * (a₀ - 1) / (3 * γ ^ 2) ≤
            (b - ((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1)) / 2 := by
          rw [div_le_div_iff₀ h3g two_pos]; linarith
        linarith
      · by_contra hlt; push Not at hlt
        set δ := min 1 (3 * γ ^ 2 * (((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1) - b) /
          (2 * (a₀ - 1)))
        have hδ : 0 < δ := lt_min zero_lt_one
          (div_pos (mul_pos h3g (by linarith)) (mul_pos two_pos (sub_pos.mpr ha₀)))
        have hle1 : δ ≤ 1 := min_le_left _ _
        have hle2 : δ ≤ 3 * γ ^ 2 * (((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1) - b) /
            (2 * (a₀ - 1)) := min_le_right _ _
        have hbound := (hmono (7 - δ) (by linarith) (by linarith)).1 (by linarith) |>.2
        have hmul : δ * (2 * (a₀ - 1)) ≤
            3 * γ ^ 2 * (((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1) - b) :=
          (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr ha₀))).mp hle2
        have hbd : (a₀ - 1) * (7 - 1) / (3 * γ ^ 2) - (a₀ - 1) * (7 - δ - 1) / (3 * γ ^ 2) =
            δ * (a₀ - 1) / (3 * γ ^ 2) := by ring
        have h1 : δ * (a₀ - 1) / (3 * γ ^ 2) ≤
            (((a₀ - 1) * (7 - 1) / (3 * γ ^ 2) + 1) - b) / 2 := by
          rw [div_le_div_iff₀ h3g two_pos]; linarith
        linarith
    rw [hK7, ha7, hb7]
  · exact hfor_ne7 r hr4 hr7

/-! ### 3. Inner rational formula, quadric transformation, and global extension -/

private noncomputable def phiHat (a₀ γ : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let d := (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)
  (Real.sqrt 3 / Real.sqrt d) • ![z 0, γ * z 1]

private lemma phiHat_denom_pos_of_small {a₀ γ : ℝ} (ha₀ : 1 < a₀) {z : Fin 2 → ℝ}
    (hz : z ⬝ᵥ z < 1 / 4) :
    0 < (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1) := by
  have hz' : z 0 ^ 2 + z 1 ^ 2 < 1 / 4 := by
    simp only [dotProduct, Fin.sum_univ_two] at hz; linear_combination hz
  have heq : (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1) =
      (a₀ - 1) * (1 - z 0 ^ 2 - z 1 ^ 2) + 3 * (z 0 ^ 2 + γ ^ 2 * z 1 ^ 2) := by ring
  rw [heq]; nlinarith [sq_nonneg (z 0), sq_nonneg (γ * z 1)]

private lemma small_norm_image_eq_or_neg {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {μ lam a₀ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (ha₀ : 1 < a₀)
    (hK : Φ '' unitCircle2D = unitCircle2D)
    (hK_act : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x))
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)))
    (haxis : ∀ x ∈ planarEllipseInt 1, (x 1 = 0 → (Φ x) 1 = 0) ∧ (x 0 = 0 → (Φ x) 0 = 0))
    (hcirc : ∀ r : ℝ, 4 < r →
      Φ '' planarCircle (1 / Real.sqrt r) =
        planarEllipse (Matrix.diagonal ![(a₀ - 1) * (r - 1) / 3 + 1,
          (a₀ - 1) * (r - 1) / (3 * (lam / μ) ^ 2) + 1]))
    {z : Fin 2 → ℝ} (hz : z ⬝ᵥ z < 1 / 4) :
    Φ z = phiHat a₀ (lam / μ) z ∨ Φ z = -phiHat a₀ (lam / μ) z := by
  set γ := lam / μ
  have hγ : 0 < γ := div_pos hlam hμ
  by_cases hz0 : z = 0
  · left; subst hz0; rw [hΦ.map_zero hbij]; simp only [phiHat, Pi.zero_apply, mul_zero]
    ext i; fin_cases i <;> simp
  · have hzz : 0 < z ⬝ᵥ z := by
      simpa using PosDef.one.dotProduct_mulVec_pos hz0
    set r := (z ⬝ᵥ z)⁻¹
    have hr4 : 4 < r := by
      dsimp [r]; rw [lt_inv_comm₀ (by norm_num) hzz]; linarith
    have hr0 : 0 < r := by linarith
    have hz_K : z ∈ planarCircle (1 / Real.sqrt r) := by
      rw [mem_planarCircle_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_toLp_two_sq, div_pow, one_pow, Real.sq_sqrt hr0.le, one_div, inv_inv]
    set a := (a₀ - 1) * (r - 1) / 3 + 1
    set b := (a₀ - 1) * (r - 1) / (3 * γ ^ 2) + 1
    have hΦz_K : Φ z ∈ planarEllipse (Matrix.diagonal ![a, b]) := hcirc r hr4 ▸ ⟨z, hz_K, rfl⟩
    rw [mem_planarEllipse_iff, dotProduct_diagonal_mulVec] at hΦz_K
    have hperp : Φ z 0 * (γ * z 1) = Φ z 1 * z 0 := by
      by_cases hx0 : z 0 = 0
      · have h0 :=
          (haxis z (by simpa [mem_planarEllipseInt_iff] using hz.trans (by norm_num))).2 hx0
        rw [h0, hx0, zero_mul, mul_zero]
      · by_cases hy0 : z 1 = 0
        · have h1 :=
            (haxis z (by simpa [mem_planarEllipseInt_iff] using hz.trans (by norm_num))).1 hy0
          rw [h1, hy0, mul_zero, mul_zero, zero_mul]
        · have hnorm_z : 0 < Real.sqrt (z ⬝ᵥ z) := Real.sqrt_pos.mpr hzz
          let s := if 0 < z 0 then (1 : ℝ) else -1
          have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
          have hsz0 : 0 < s * z 0 := by
            dsimp [s]; split_ifs with hp
            · linarith
            · have : z 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hx0
              linarith
          let θ := Real.arctan (z 1 / z 0)
          have hcosθ : 0 < Real.cos θ := Real.cos_arctan_pos _
          have htanθ : Real.tan θ = z 1 / z 0 := Real.tan_arctan _
          have hpt_z : ![Real.cos θ, Real.sin θ] = (s / Real.sqrt (z ⬝ᵥ z)) • z := by
            have h1t : 1 + (z 1 / z 0) ^ 2 = (z ⬝ᵥ z) / z 0 ^ 2 := by
              simp only [dotProduct, Fin.sum_univ_two]; field_simp [hx0]
            have hsq : Real.sqrt (1 + (z 1 / z 0) ^ 2) = Real.sqrt (z ⬝ᵥ z) / (s * z 0) := by
              rw [h1t, Real.sqrt_div hzz.le, Real.sqrt_sq_eq_abs]
              have habs : |z 0| = s * z 0 := by
                dsimp [s]; split_ifs with hp
                · rw [abs_of_pos hp, one_mul]
                · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hx0)]; ring
              rw [habs]
            rw [Real.cos_arctan, Real.sin_arctan, hsq]
            ext i; fin_cases i
            · simp only [Pi.smul_apply, smul_eq_mul]
              change 1 / (Real.sqrt (z ⬝ᵥ z) / (s * z 0)) = (s / Real.sqrt (z ⬝ᵥ z)) * z 0
              field_simp [hnorm_z.ne', hx0, hsz0.ne']
            · simp only [Pi.smul_apply, smul_eq_mul]
              change (z 1 / z 0) / (Real.sqrt (z ⬝ᵥ z) / (s * z 0)) =
                (s / Real.sqrt (z ⬝ᵥ z)) * z 1
              field_simp [hnorm_z.ne', hx0, hsz0.ne']
          let ψ := Real.arctan (γ * Real.tan θ)
          have hΦu := unitCircle_diag_angle_image hμ hlam hK_act hcosθ
          have hcosψ : 0 < Real.cos ψ := Real.cos_arctan_pos _
          have hbound : ∀ R : ℝ, r < R →
              (Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ) ^ 2 ≤
                1 / ((a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1) := by
            intro R hR
            have hR4 : 4 < R := hr4.trans hR
            have hR1 : 1 < R := by linarith
            have hR0 : 0 < R := by linarith
            let R1 := R + 1
            have hQ_in : (rot2 θ * Matrix.diagonal ![r, R1] * (rot2 θ)ᵀ).PosDef := by
              simpa [Matrix.star_eq_conjTranspose] using
                (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_rot2 θ)).mpr
                  (posDef_diagonal_two hr0 (by linarith))
            have hQ_out := tilted_touches_circle_and_unit (θ := θ) hR1
            have hsub_in : planarEllipse (rot2 θ * Matrix.diagonal ![r, R1] * (rot2 θ)ᵀ) ⊆
                ellipseInt (planarEllipse (tiltedUnitEllipseMatrix θ R)) := by
              rw [ellipseInt_planarEllipse hQ_out.1,
                planarEllipse_subset_planarEllipseInt_iff hQ_in hQ_out.1.isHermitian]
              have hd : rot2 θ * Matrix.diagonal ![r, R1] * (rot2 θ)ᵀ -
                  tiltedUnitEllipseMatrix θ R =
                  rot2 θ * Matrix.diagonal ![r - 1, 1] * (rot2 θ)ᵀ := by
                have hdd : Matrix.diagonal ![r, R1] - Matrix.diagonal ![1, R] =
                    Matrix.diagonal ![r - 1, 1] := by
                  ext i j; fin_cases i <;> fin_cases j <;> simp [R1]
                rw [tiltedUnitEllipseMatrix_def, ← sub_mul, ← mul_sub, hdd]
              rw [hd]
              simpa [Matrix.star_eq_conjTranspose] using
                (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_rot2 θ)).mpr
                  (posDef_diagonal_two (by linarith) zero_lt_one)
            have hz_in : z ∈ planarEllipse (rot2 θ * Matrix.diagonal ![r, R1] * (rot2 θ)ᵀ) := by
              have hz_rot : (rot2 θ)ᵀ *ᵥ z = ![s * Real.sqrt (z ⬝ᵥ z), 0] := by
                have hRe0 : rot2 θ *ᵥ ![1, 0] = ![Real.cos θ, Real.sin θ] := by
                  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
                have hz_eq : z = (s * Real.sqrt (z ⬝ᵥ z)) • (rot2 θ *ᵥ ![1, 0]) := by
                  rw [hRe0, hpt_z, smul_smul]
                  have h1 : s * Real.sqrt (z ⬝ᵥ z) * (s / Real.sqrt (z ⬝ᵥ z)) = 1 := by
                    field_simp [hnorm_z.ne']; linear_combination hs2
                  rw [h1, one_smul]
                calc (rot2 θ)ᵀ *ᵥ z
                    = (rot2 θ)ᵀ *ᵥ ((s * Real.sqrt (z ⬝ᵥ z)) • (rot2 θ *ᵥ ![1, 0])) := by
                      rw [← hz_eq]
                  _ = (s * Real.sqrt (z ⬝ᵥ z)) • (((rot2 θ)ᵀ * rot2 θ) *ᵥ ![1, 0]) := by
                      rw [mulVec_smul, mulVec_mulVec]
                  _ = ![s * Real.sqrt (z ⬝ᵥ z), 0] := by
                      rw [transpose_mul_rot2, one_mulVec]
                      ext i; fin_cases i <;> simp
              rw [mem_planarEllipse_iff, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
                ← mulVec_transpose, hz_rot, dotProduct_diagonal_mulVec]
              simp only [cons_val_zero, cons_val_one, sq (0 : ℝ), mul_zero, add_zero, mul_pow,
                hs2, one_mul, Real.sq_sqrt hzz.le, r]
              exact inv_mul_cancel₀ hzz.ne'
            obtain ⟨r_hat, hr_hat, hEout_img⟩ := image_inner_tilted_of_unit_action hbij hΦ hK
              hpres hQ_out.1 hQ_out.2.1 hQ_out.2.2.1 hQ_out.2.2.2.1 hQ_out.2.2.2.2.1 hΦu
            have hΦz_int : Φ z ∈ planarEllipseInt (tiltedUnitEllipseMatrix ψ r_hat) := by
              have h1 := (hpres _ _ (isConcentricEllipse_planarEllipse hQ_in)
                (isConcentricEllipse_planarEllipse hQ_out.1)).mp hsub_in
              rw [hEout_img, ellipseInt_planarEllipse
                (posDef_tiltedUnitEllipseMatrix_iff.mpr (zero_lt_one.trans hr_hat))] at h1
              exact h1 ⟨z, hz_in, rfl⟩
            have hCR : planarCircle (1 / Real.sqrt R) = planarEllipse (R • 1) := by
              rw [planarCircle_eq_planarEllipse (by positivity)]
              congr 1; rw [div_pow, one_pow, Real.sq_sqrt hR0.le, one_div, inv_inv]
            have ht_img := (hΦ.touchesEllipse_iff hbij
              (isConcentricEllipse_planarEllipse (PosDef.one.smul hR0))
              (isConcentricEllipse_planarEllipse hQ_out.1)).mp hQ_out.2.2.2.2.2.2
            rw [← hCR, hcirc R hR4, hEout_img] at ht_img
            set aR := (a₀ - 1) * (R - 1) / 3 + 1
            set bR := (a₀ - 1) * (R - 1) / (3 * γ ^ 2) + 1
            have haR : 1 < aR := by
              dsimp [aR]; linarith [mul_pos (sub_pos.mpr ha₀) (by linarith : 0 < R - 1)]
            have hbR : 1 < bR := by
              dsimp [bR]
              linarith [div_pos (mul_pos (sub_pos.mpr ha₀) (by linarith : 0 < R - 1))
                (by positivity : 0 < 3 * γ ^ 2)]
            have hQR := posDef_diagonal_two (zero_lt_one.trans haR) (zero_lt_one.trans hbR)
            have hr_hat_eq : r_hat = tiltedTouchParam hQR ψ :=
              ((existsUnique_tiltedUnitEllipse_touching hQR
                (planarEllipse_diagonal_subset_int_one haR hbR) ψ).2.2.2.2 r_hat
                (zero_lt_one.trans hr_hat)).mp ht_img.symm
            have hr_hat_ge : (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1 ≤ r_hat := by
              rw [hr_hat_eq]
              have hsub := tiltedTouchParam_diagonal_sub_one haR hbR hQR ψ
              have hmin : min (aR - 1) (bR - 1) = (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) := by
                have hnum : 0 < (a₀ - 1) * (R - 1) := mul_pos (sub_pos.mpr ha₀) (by linarith)
                rcases le_total 1 (γ ^ 2) with h1g | hg1
                · rw [max_eq_right h1g, min_eq_right]
                  · dsimp [bR]; ring
                  · dsimp [aR, bR]; rw [add_sub_cancel_right, add_sub_cancel_right]
                    exact div_le_div_of_nonneg_left hnum.le (by norm_num) (by nlinarith)
                · rw [max_eq_left hg1, mul_one, min_eq_left]
                  · dsimp [aR]; ring
                  · dsimp [aR, bR]; rw [add_sub_cancel_right, add_sub_cancel_right]
                    exact div_le_div_of_nonneg_left hnum.le (by positivity) (by nlinarith)
              have hden_le : (aR - 1) * Real.cos ψ ^ 2 + (bR - 1) * Real.sin ψ ^ 2 ≤
                  max (aR - 1) (bR - 1) := by
                calc (aR - 1) * Real.cos ψ ^ 2 + (bR - 1) * Real.sin ψ ^ 2
                    ≤ max (aR - 1) (bR - 1) * Real.cos ψ ^ 2 +
                        max (aR - 1) (bR - 1) * Real.sin ψ ^ 2 := by
                      gcongr
                      · exact le_max_left _ _
                      · exact le_max_right _ _
                  _ = max (aR - 1) (bR - 1) := by
                      linear_combination max (aR - 1) (bR - 1) * Real.sin_sq_add_cos_sq ψ
              have hden_pos : 0 < (aR - 1) * Real.cos ψ ^ 2 + (bR - 1) * Real.sin ψ ^ 2 :=
                add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr haR) (sq_pos_of_pos hcosψ))
                  (mul_nonneg (sub_pos.mpr hbR).le (sq_nonneg _))
              have hprod : (aR - 1) * (bR - 1) =
                  min (aR - 1) (bR - 1) * max (aR - 1) (bR - 1) := (min_mul_max _ _).symm
              have hge : min (aR - 1) (bR - 1) ≤ tiltedTouchParam hQR ψ - 1 := by
                rw [hsub, hprod, le_div_iff₀ hden_pos]
                exact mul_le_mul_of_nonneg_left hden_le
                  (le_min (sub_pos.mpr haR).le (sub_pos.mpr hbR).le)
              linarith
            have hquad : Φ z ⬝ᵥ (tiltedUnitEllipseMatrix ψ r_hat *ᵥ Φ z) < 1 := hΦz_int
            rw [tiltedUnitEllipseMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
              ← mulVec_transpose, dotProduct_diagonal_mulVec] at hquad
            have hcomp1 : ((rot2 ψ)ᵀ *ᵥ Φ z) 1 = Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ := by
              simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
            rw [hcomp1] at hquad
            have hr_sq : r_hat * (Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ) ^ 2 < 1 := by
              nlinarith [sq_nonneg (((rot2 ψ)ᵀ *ᵥ Φ z) 0)]
            have hM_pos : 0 < (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1 := by
              have : 0 < (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) :=
                div_pos (mul_pos (sub_pos.mpr ha₀) (by linarith)) (by positivity)
              linarith
            rw [le_div_iff₀ hM_pos]
            calc (Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ) ^ 2 *
                  ((a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1)
                ≤ (Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ) ^ 2 * r_hat :=
                  mul_le_mul_of_nonneg_left hr_hat_ge (sq_nonneg _)
              _ ≤ 1 := by linarith
          have hzero : Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ = 0 := by
            by_contra hne
            set ε := (Φ z 1 * Real.cos ψ - Φ z 0 * Real.sin ψ) ^ 2
            have hε : 0 < ε := sq_pos_of_ne_zero hne
            let R := max (r + 1) (1 + 6 * max 1 (γ ^ 2) / ((a₀ - 1) * ε))
            have hR_gt : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            have hbd := hbound R hR_gt
            have hM_pos : 0 < (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1 := by
              have : 0 < (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) :=
                div_pos (mul_pos (sub_pos.mpr ha₀) (by linarith)) (by positivity)
              linarith
            have hge2 : 2 / ε ≤ (a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) := by
              have hR2 : 6 * max 1 (γ ^ 2) / ((a₀ - 1) * ε) ≤ R - 1 := by
                have := le_max_right (r + 1) (1 + 6 * max 1 (γ ^ 2) / ((a₀ - 1) * ε))
                linarith
              rw [div_le_div_iff₀ hε (by positivity : 0 < 3 * max 1 (γ ^ 2))]
              have := (div_le_iff₀ (mul_pos (sub_pos.mpr ha₀) hε)).mp hR2
              linarith
            have hbd2 : ε * ((a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2)) + 1) ≤ 1 :=
              (le_div_iff₀ hM_pos).mp hbd
            have h2 : 2 ≤ ε * ((a₀ - 1) * (R - 1) / (3 * max 1 (γ ^ 2))) := by
              have := mul_le_mul_of_nonneg_left hge2 hε.le
              rwa [mul_div_cancel₀ _ hε.ne'] at this
            linarith
          have htanψ : Real.tan ψ = γ * (z 1 / z 0) := by
            dsimp [ψ]; rw [Real.tan_arctan, htanθ]
          rw [Real.tan_eq_sin_div_cos] at htanψ
          have hsinψ : Real.sin ψ = γ * (z 1 / z 0) * Real.cos ψ :=
            (div_eq_iff hcosψ.ne').mp htanψ
          rw [hsinψ] at hzero
          have h1 : (Φ z 1 - Φ z 0 * (γ * (z 1 / z 0))) * Real.cos ψ = 0 := by
            linear_combination hzero
          have h2 : Φ z 1 = Φ z 0 * (γ * (z 1 / z 0)) :=
            sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcosψ.ne')
          field_simp [hx0] at h2; linear_combination -h2
    have hd_pos := phiHat_denom_pos_of_small (γ := γ) ha₀ hz
    set d := (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)
    have hab_d : a * z 0 ^ 2 + b * (γ * z 1) ^ 2 = d / 3 := by
      have hz_sq : z 0 ^ 2 + z 1 ^ 2 = z ⬝ᵥ z := by
        simp only [dotProduct, Fin.sum_univ_two]; ring
      have h1 : a * z 0 ^ 2 + b * (γ * z 1) ^ 2 =
          ((a₀ - 1) * (r - 1) * (z 0 ^ 2 + z 1 ^ 2) + 3 * (z 0 ^ 2 + γ ^ 2 * z 1 ^ 2)) / 3 := by
        dsimp [a, b]; field_simp [hγ.ne']; ring
      rw [h1, hz_sq]
      have hrz : (r - 1) * (z ⬝ᵥ z) = 1 - z ⬝ᵥ z := by
        dsimp [r]; rw [sub_mul, inv_mul_cancel₀ hzz.ne', one_mul]
      rw [mul_assoc, hrz, ← hz_sq]
      dsimp [d]; ring
    have hcoeff : ∃ c : ℝ, Φ z = c • ![z 0, γ * z 1] := by
      by_cases hx0 : z 0 = 0
      · have hy0 : z 1 ≠ 0 := fun h1 ↦ hz0 (by ext i; fin_cases i <;> assumption)
        refine ⟨Φ z 1 / (γ * z 1), ?_⟩
        ext i; fin_cases i
        · simp only [Pi.smul_apply, smul_eq_mul]
          change Φ z 0 = Φ z 1 / (γ * z 1) * z 0
          have h0 : Φ z 0 * (γ * z 1) = 0 := by rw [hperp, hx0, mul_zero]
          rw [hx0, mul_zero]; exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hγ.ne' hy0)
        · simp only [Pi.smul_apply, smul_eq_mul]
          change Φ z 1 = Φ z 1 / (γ * z 1) * (γ * z 1)
          exact (div_mul_cancel₀ _ (mul_ne_zero hγ.ne' hy0)).symm
      · refine ⟨Φ z 0 / z 0, ?_⟩
        ext i; fin_cases i
        · simp only [Pi.smul_apply, smul_eq_mul]
          change Φ z 0 = Φ z 0 / z 0 * z 0
          exact (div_mul_cancel₀ _ hx0).symm
        · simp only [Pi.smul_apply, smul_eq_mul]
          change Φ z 1 = Φ z 0 / z 0 * (γ * z 1)
          rw [div_mul_eq_mul_div, eq_div_iff hx0]; exact hperp.symm
    rcases hcoeff with ⟨c, hc⟩
    have hc_sq : c ^ 2 = 3 / d := by
      rw [hc] at hΦz_K
      simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul] at hΦz_K
      have h1 : c ^ 2 * (a * z 0 ^ 2 + b * (γ * z 1) ^ 2) = 1 := by linear_combination hΦz_K
      rw [hab_d] at h1
      field_simp [hd_pos.ne'] at h1 ⊢; linarith
    have hsq3d : (Real.sqrt 3 / Real.sqrt d) ^ 2 = 3 / d := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd_pos.le]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans hsq3d.symm) with rfl | rfl
    · exact Or.inl hc
    · right; rw [hc, neg_smul]; rfl

private lemma phiHat_quadric_eq_one {a₀ γ a b c : ℝ} (hγ : 0 < γ)
    {z : Fin 2 → ℝ}
    (hd : 0 < (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1))
    (hz : a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2 = 1) :
    let A := (a * (a₀ - 1) - a₀ + 4) / 3
    let B := (a₀ - 1) * b / (3 * γ)
    let C := (a₀ - 1) * (c - 1) / (3 * γ ^ 2) + 1
    let w := phiHat a₀ γ z
    A * w 0 ^ 2 + 2 * B * w 0 * w 1 + C * w 1 ^ 2 = 1 := by
  intro A B C w
  set d := (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)
  have hsq : (Real.sqrt 3 / Real.sqrt d) ^ 2 = 3 / d := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hd.le]
  have hw0 : w 0 = (Real.sqrt 3 / Real.sqrt d) * z 0 := rfl
  have hw1 : w 1 = (Real.sqrt 3 / Real.sqrt d) * (γ * z 1) := rfl
  rw [hw0, hw1]
  have hfac : A * ((Real.sqrt 3 / Real.sqrt d) * z 0) ^ 2 +
      2 * B * ((Real.sqrt 3 / Real.sqrt d) * z 0) * ((Real.sqrt 3 / Real.sqrt d) * (γ * z 1)) +
      C * ((Real.sqrt 3 / Real.sqrt d) * (γ * z 1)) ^ 2 =
      (Real.sqrt 3 / Real.sqrt d) ^ 2 *
        (A * z 0 ^ 2 + 2 * B * γ * z 0 * z 1 + C * γ ^ 2 * z 1 ^ 2) := by ring
  rw [hfac, hsq]
  have hnum : 3 * (A * z 0 ^ 2 + 2 * B * γ * z 0 * z 1 + C * γ ^ 2 * z 1 ^ 2) =
      (a₀ - 1) * (a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2) +
        (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 := by
    dsimp [A, B, C]; field_simp [hγ.ne']; ring
  have hnum' : 3 * (A * z 0 ^ 2 + 2 * B * γ * z 0 * z 1 + C * γ ^ 2 * z 1 ^ 2) = d := by
    rw [hnum, hz, mul_one]; dsimp [d]; ring
  calc 3 / d * (A * z 0 ^ 2 + 2 * B * γ * z 0 * z 1 + C * γ ^ 2 * z 1 ^ 2)
      = (3 * (A * z 0 ^ 2 + 2 * B * γ * z 0 * z 1 + C * γ ^ 2 * z 1 ^ 2)) / d := by ring
    _ = 1 := by rw [hnum', div_self hd.ne']

private lemma eq_quadric_of_infinite_small {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {a₀ γ a b c : ℝ} (ha₀ : 1 < a₀) (hγ : 0 < γ)
    (hinner : ∀ z : Fin 2 → ℝ, z ⬝ᵥ z < 1 / 4 →
      Φ z = phiHat a₀ γ z ∨ Φ z = -phiHat a₀ γ z)
    (hQ : (Matrix.of ![![a, b], ![b, c]]).PosDef)
    (hinf : (planarEllipse (Matrix.of ![![a, b], ![b, c]]) ∩ {z | z ⬝ᵥ z < 1 / 4}).Infinite) :
    let Q' := Matrix.of
      ![![(a * (a₀ - 1) - a₀ + 4) / 3, (a₀ - 1) * b / (3 * γ)],
        ![(a₀ - 1) * b / (3 * γ), (a₀ - 1) * (c - 1) / (3 * γ ^ 2) + 1]]
    Q'.PosDef ∧ Φ '' planarEllipse (Matrix.of ![![a, b], ![b, c]]) = planarEllipse Q' := by
  intro Q'
  set Q := Matrix.of ![![a, b], ![b, c]]
  have hImg := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)
  set P := hImg.matrix
  have hP := hImg.posDef_matrix
  have hEqP : Φ '' planarEllipse Q = planarEllipse P := hImg.planarEllipse_matrix.symm
  have hP_symm : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP.isHermitian 0) 1
  have hsub_zero : ∀ w ∈ Φ '' (planarEllipse Q ∩ {z | z ⬝ᵥ z < 1 / 4}),
      w ⬝ᵥ ((P - Q') *ᵥ w) = 0 := by
    rintro _ ⟨z, ⟨hzQ, hz_sm⟩, rfl⟩
    have hmemP : Φ z ∈ planarEllipse P := hEqP ▸ ⟨z, hzQ, rfl⟩
    have hmemQ' : Φ z ∈ planarEllipse Q' := by
      have hd := phiHat_denom_pos_of_small (γ := γ) ha₀ hz_sm
      have h1 := phiHat_quadric_eq_one hγ hd (by
        rw [mem_planarEllipse_iff, dotProduct_of_symm_mulVec] at hzQ; exact hzQ)
      rcases hinner z hz_sm with h | h <;> rw [h]
      · rw [mem_planarEllipse_iff]; change phiHat a₀ γ z ⬝ᵥ (Q' *ᵥ phiHat a₀ γ z) = 1
        rw [dotProduct_of_symm_mulVec]; exact h1
      · rw [neg_mem_planarEllipse_iff, mem_planarEllipse_iff]
        change phiHat a₀ γ z ⬝ᵥ (Q' *ᵥ phiHat a₀ γ z) = 1
        rw [dotProduct_of_symm_mulVec]; exact h1
    rw [sub_mulVec, dotProduct_sub, mem_planarEllipse_iff.mp hmemP,
      mem_planarEllipse_iff.mp hmemQ', sub_self]
  have hPQ' : P = Q' := by
    by_contra hne
    set D := P - Q'
    have hD_symm : D 1 0 = D 0 1 := by
      change P 1 0 - Q' 1 0 = P 0 1 - Q' 0 1; rw [hP_symm]; rfl
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_fin : (planarEllipse P ∩ {w | w ⬝ᵥ (D *ᵥ w) = 0}).Finite := by
      have hquad : ∀ w : Fin 2 → ℝ, w ⬝ᵥ (D *ᵥ w) =
          D 0 0 * w 0 ^ 2 + 2 * D 0 1 * w 0 * w 1 + D 1 1 * w 1 ^ 2 := fun w ↦ by
        simp only [dotProduct, Fin.sum_univ_two, mulVec, hD_symm]; ring
      have hzero_le2 : ∀ (α β δ : ℝ), (α ≠ 0 ∨ β ≠ 0 ∨ δ ≠ 0) →
          ({t : ℝ | α * t ^ 2 + β * t + δ = 0}).Finite := by
        intro α β δ hnz
        by_cases hα : α = 0
        · by_cases hβ : β = 0
          · have hδ : δ ≠ 0 := (hnz.resolve_left (not_not.mpr hα)).resolve_left (not_not.mpr hβ)
            have hemp : {t : ℝ | α * t ^ 2 + β * t + δ = 0} = ∅ := by
              ext t; simp [hα, hβ, hδ]
            rw [hemp]; exact Set.finite_empty
          · refine (Set.finite_singleton (-δ / β)).subset fun t ht ↦ ?_
            simp only [Set.mem_ofPred_eq, hα, zero_mul, zero_add] at ht
            simp only [Set.mem_singleton_iff]
            exact (eq_div_iff hβ).mpr (by linarith)
        · refine Set.Finite.subset (s := {t : ℝ | (2 * α * t + β) ^ 2 = β ^ 2 - 4 * α * δ}) ?_
            (fun t ht ↦ by
              simp only [Set.mem_ofPred_eq] at ht ⊢; linear_combination 4 * α * ht)
          refine ((Set.finite_singleton ((Real.sqrt (β ^ 2 - 4 * α * δ) - β) / (2 * α))).union
            (Set.finite_singleton ((-Real.sqrt (β ^ 2 - 4 * α * δ) - β) / (2 * α)))).subset
            fun t ht ↦ ?_
          simp only [Set.mem_ofPred_eq] at ht
          have hnn : 0 ≤ β ^ 2 - 4 * α * δ := ht ▸ sq_nonneg _
          have hsq : (2 * α * t + β) ^ 2 = Real.sqrt (β ^ 2 - 4 * α * δ) ^ 2 := by
            rw [Real.sq_sqrt hnn]; exact ht
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
          · left; simp only [Set.mem_singleton_iff]
            exact (eq_div_iff (mul_ne_zero two_ne_zero hα)).mpr (by linarith)
          · right; simp only [Set.mem_singleton_iff]
            exact (eq_div_iff (mul_ne_zero two_ne_zero hα)).mpr (by linarith)
      have hnz : D 0 0 ≠ 0 ∨ 2 * D 0 1 ≠ 0 ∨ D 1 1 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hD_ne; ext i j; fin_cases i <;> fin_cases j
        · exact hall.1
        · change D 0 1 = 0; linarith [hall.2.1]
        · change D 1 0 = 0; rw [hD_symm]; linarith [hall.2.1]
        · exact hall.2.2
      have hT_fin : ({t : ℝ | D 0 0 * t ^ 2 + 2 * D 0 1 * t + D 1 1 = 0}).Finite :=
        hzero_le2 (D 0 0) (2 * D 0 1) (D 1 1) hnz
      have hA_fin : (planarEllipse P ∩ {w | w 1 = 0}).Finite := by
        have hp : 0 < P 0 0 := hP.diag_pos (i := 0)
        have hh2 : P 0 0 * (1 / Real.sqrt (P 0 0)) ^ 2 = 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt hp.le, mul_one_div_cancel hp.ne']
        refine ((Set.finite_singleton ![1 / Real.sqrt (P 0 0), 0]).insert
          ![-(1 / Real.sqrt (P 0 0)), 0]).subset ?_
        rintro w ⟨hwP, hw1⟩
        rw [mem_planarEllipse_iff] at hwP
        simp only [Set.mem_ofPred_eq] at hw1
        simp only [dotProduct, Fin.sum_univ_two, mulVec, hw1, mul_zero, add_zero] at hwP
        have hsq : w 0 ^ 2 = (1 / Real.sqrt (P 0 0)) ^ 2 := by
          apply mul_left_cancel₀ hp.ne'
          calc P 0 0 * w 0 ^ 2 = w 0 * (P 0 0 * w 0) := by ring
            _ = w 0 * (P 0 0 * w 0) + 0 * (P 1 0 * w 0) := by ring
            _ = P 0 0 * (1 / Real.sqrt (P 0 0)) ^ 2 := hwP.trans hh2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
        · right; simp only [Set.mem_singleton_iff]; ext i; fin_cases i <;> assumption
        · left; ext i; fin_cases i <;> assumption
      have hB_fin : (planarEllipse P ∩ {w | w 1 ≠ 0 ∧ w ⬝ᵥ (D *ᵥ w) = 0}).Finite := by
        let pt : ℝ → Fin 2 → ℝ := fun t ↦
          ((Real.sqrt (![t, 1] ⬝ᵥ (P *ᵥ ![t, 1])))⁻¹) • ![t, 1]
        refine (hT_fin.biUnion fun t _ ↦
          (Set.finite_singleton (pt t)).insert (-(pt t))).subset ?_
        rintro w ⟨hwP, hw1, hwD⟩
        rw [hquad] at hwD
        have ht : w 0 / w 1 ∈ {t : ℝ | D 0 0 * t ^ 2 + 2 * D 0 1 * t + D 1 1 = 0} := by
          simp only [Set.mem_ofPred_eq]
          have h1 : (D 0 0 * (w 0 / w 1) ^ 2 + 2 * D 0 1 * (w 0 / w 1) + D 1 1) * w 1 ^ 2 = 0 := by
            field_simp [hw1]; linear_combination hwD
          exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hw1)
        refine Set.mem_biUnion ht ?_
        have hw_eq : w = w 1 • ![w 0 / w 1, 1] := by
          ext i; fin_cases i
          · simp only [Pi.smul_apply, smul_eq_mul]
            exact (mul_div_cancel₀ _ hw1).symm
          · simp
        have hpos : 0 < ![w 0 / w 1, 1] ⬝ᵥ (P *ᵥ ![w 0 / w 1, 1]) :=
          hP.dotProduct_mulVec_pos (fun h0 ↦ one_ne_zero (congrFun h0 1))
        have hsq : w 1 ^ 2 = (![w 0 / w 1, 1] ⬝ᵥ (P *ᵥ ![w 0 / w 1, 1]))⁻¹ := by
          have hm := mem_planarEllipse_iff.mp hwP
          rw [hw_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hm
          field_simp [hpos.ne']; linear_combination hm
        have hsq' : w 1 ^ 2 =
            ((Real.sqrt (![w 0 / w 1, 1] ⬝ᵥ (P *ᵥ ![w 0 / w 1, 1])))⁻¹) ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hpos.le]; exact hsq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
        · right; simp only [Set.mem_singleton_iff]; dsimp only [pt]; rw [← h1]; exact hw_eq
        · left; dsimp only [pt]; rw [← neg_smul, ← h1]; exact hw_eq
      refine (hA_fin.union hB_fin).subset ?_
      rintro w ⟨hwP, hwD⟩
      by_cases hw1 : w 1 = 0
      · exact Or.inl ⟨hwP, hw1⟩
      · exact Or.inr ⟨hwP, hw1, hwD⟩
    have hinf_img : (Φ '' (planarEllipse Q ∩ {z | z ⬝ᵥ z < 1 / 4})).Infinite :=
      hinf.image hbij.injective.injOn
    refine hinf_img (hD_fin.subset fun w hw ↦ ⟨?_, hsub_zero w hw⟩)
    rcases hw with ⟨z, ⟨hzQ, _⟩, rfl⟩
    exact hEqP ▸ ⟨z, hzQ, rfl⟩
  exact ⟨hPQ' ▸ hP, hPQ' ▸ hEqP⟩

private lemma infinite_inter_small_of_posDef_at_unit {a b c : ℝ}
    (hQ : (Matrix.of ![![a, b], ![b, c]]).PosDef)
    {p : Fin 2 → ℝ} (hp : p ∈ planarEllipse (Matrix.of ![![a, b], ![b, c]]))
    (hp_sm : p ⬝ᵥ p < 1 / 4) :
    (planarEllipse (Matrix.of ![![a, b], ![b, c]]) ∩ {z | z ⬝ᵥ z < 1 / 4}).Infinite := by
  set Q := Matrix.of ![![a, b], ![b, c]]
  have hQ_pos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v) := fun _ hv ↦ hQ.dotProduct_mulVec_pos hv
  let u : Fin 2 → ℝ := ![-p 1, p 0]
  have hp0 : p ≠ 0 := fun h ↦ zero_notMem_planarEllipse Q (h ▸ hp)
  have hpp : 0 < p ⬝ᵥ p := by simpa using PosDef.one.dotProduct_mulVec_pos hp0
  have hp_Q : p ⬝ᵥ (Q *ᵥ p) = 1 := mem_planarEllipse_iff.mp hp
  let f : ℝ → Fin 2 → ℝ := fun t ↦
    let v := p + t • u
    (Real.sqrt (v ⬝ᵥ (Q *ᵥ v)))⁻¹ • v
  have hv_ne : ∀ t : ℝ, p + t • u ≠ 0 := fun t h0 ↦ by
    have hdot : p ⬝ᵥ (p + t • u) = p ⬝ᵥ p := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hpu : p ⬝ᵥ u = 0 := by simp [u, dotProduct, Fin.sum_univ_two]; ring
      rw [hpu, mul_zero, add_zero]
    rw [h0, dotProduct_zero] at hdot; linarith
  have hf_mem : ∀ t : ℝ, f t ∈ planarEllipse Q := fun t ↦ by
    have hs := hQ_pos _ (hv_ne t)
    rw [mem_planarEllipse_iff]; dsimp only [f]
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have h1 := hQ_pos _ (hv_ne t₁)
    set s₁ := (Real.sqrt ((p + t₁ • u) ⬝ᵥ (Q *ᵥ (p + t₁ • u))))⁻¹
    set s₂ := (Real.sqrt ((p + t₂ • u) ⬝ᵥ (Q *ᵥ (p + t₂ • u))))⁻¹
    have hs₁ : 0 < s₁ := inv_pos.mpr (Real.sqrt_pos.mpr h1)
    have hpu : p ⬝ᵥ u = 0 := by simp [u, dotProduct, Fin.sum_univ_two]; ring
    have huu : u ⬝ᵥ u = p ⬝ᵥ p := by simp [u, dotProduct, Fin.sum_univ_two]; ring
    have hp_eq : s₁ * (p ⬝ᵥ p) = s₂ * (p ⬝ᵥ p) := by
      have h1 := congrArg (p ⬝ᵥ ·) h
      simpa only [f, dotProduct_smul, smul_eq_mul, dotProduct_add, hpu, mul_zero,
        add_zero] using h1
    have hs_eq : s₁ = s₂ := mul_right_cancel₀ hpp.ne' hp_eq
    have hu_eq : s₁ * (t₁ * (u ⬝ᵥ u)) = s₂ * (t₂ * (u ⬝ᵥ u)) := by
      have := congrArg (u ⬝ᵥ ·) h
      have hup : u ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpu
      simpa only [f, dotProduct_smul, smul_eq_mul, dotProduct_add, hup, zero_add] using this
    rw [hs_eq] at hu_eq
    exact mul_right_cancel₀ (huu ▸ hpp.ne') (mul_left_cancel₀ (hs_eq ▸ hs₁.ne') hu_eq)
  have hcont_q : Continuous (fun t : ℝ ↦ (p + t • u) ⬝ᵥ (Q *ᵥ (p + t • u))) := by
    have h1 : ∀ t : ℝ, (p + t • u) ⬝ᵥ (Q *ᵥ (p + t • u)) =
        p ⬝ᵥ (Q *ᵥ p) + t * (p ⬝ᵥ (Q *ᵥ u) + u ⬝ᵥ (Q *ᵥ p)) + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := fun t ↦ by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]; ring
    simp_rw [h1]; fun_prop
  have hcont_norm : Continuous (fun t : ℝ ↦ (f t) ⬝ᵥ (f t)) := by
    have h1 : ∀ t : ℝ, (f t) ⬝ᵥ (f t) =
        ((p + t • u) ⬝ᵥ (p + t • u)) / ((p + t • u) ⬝ᵥ (Q *ᵥ (p + t • u))) := fun t ↦ by
      have hs := hQ_pos _ (hv_ne t)
      dsimp only [f]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        inv_pow, Real.sq_sqrt hs.le, div_eq_inv_mul]
    simp_rw [h1]
    have hnum : Continuous (fun t : ℝ ↦ (p + t • u) ⬝ᵥ (p + t • u)) := by
      have h2 : ∀ t : ℝ, (p + t • u) ⬝ᵥ (p + t • u) =
          p ⬝ᵥ p + t ^ 2 * (u ⬝ᵥ u) := fun t ↦ by
        have hpu : p ⬝ᵥ u = 0 := by simp [u, dotProduct, Fin.sum_univ_two]; ring
        have hup : u ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpu
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, hpu, hup]; ring
      simp_rw [h2]; fun_prop
    exact hnum.div hcont_q fun t ↦ (hQ_pos _ (hv_ne t)).ne'
  have h0 : (f 0) ⬝ᵥ (f 0) < 1 / 4 := by
    have hf0 : f 0 = p := by
      dsimp [f]; rw [zero_smul, add_zero, hp_Q, Real.sqrt_one, inv_one, one_smul]
    rwa [hf0]
  have hev : ∀ᶠ t in nhds (0 : ℝ), (f t) ⬝ᵥ (f t) < 1 / 4 :=
    hcont_norm.continuousAt.eventually (Iio_mem_nhds h0)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, _, hball⟩
  refine Set.Infinite.mono (s := f '' Set.Ioo (-ε) ε) ?_
    ((Set.Ioo_infinite (by linarith : -ε < ε)).image hf_inj.injOn)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hf_mem t, hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)⟩

private lemma bounds_and_global_image_eq_or_neg {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {a₀ γ : ℝ} (ha₀ : 1 < a₀) (hγ : 0 < γ)
    (hinner : ∀ z : Fin 2 → ℝ, z ⬝ᵥ z < 1 / 4 →
      Φ z = phiHat a₀ γ z ∨ Φ z = -phiHat a₀ γ z) :
    a₀ ≤ 4 ∧ a₀ ≤ 1 + 3 * γ ^ 2 ∧
      ∀ z : Fin 2 → ℝ, Φ z = phiHat a₀ γ z ∨ Φ z = -phiHat a₀ γ z := by
  have ha₀_le4 : a₀ ≤ 4 := by
    by_contra hgt; push Not at hgt
    let α : ℝ := Real.sqrt (2 * (a₀ - 1) / (a₀ - 4))
    have hα2 : α ^ 2 = 2 * (a₀ - 1) / (a₀ - 4) := Real.sq_sqrt (by
      exact div_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith))
    have hα2_pos : 0 < α ^ 2 := by rw [hα2]; exact div_pos (by linarith) (by linarith)
    have hQ : (Matrix.of ![![(α ^ 2)⁻¹, (0 : ℝ)], ![0, 9]]).PosDef := by
      rw [posDef_two_iff]
      refine ⟨inv_pos.mpr hα2_pos, ?_⟩
      simpa using mul_pos (inv_pos.mpr hα2_pos) (by norm_num : (0 : ℝ) < 9)
    have hp : ![0, (1 : ℝ) / 3] ∈
        planarEllipse (Matrix.of ![![(α ^ 2)⁻¹, (0 : ℝ)], ![0, 9]]) := by
      rw [mem_planarEllipse_iff, dotProduct_of_symm_mulVec]; simp; norm_num
    have hp_sm : (![0, (1 : ℝ) / 3] : Fin 2 → ℝ) ⬝ᵥ ![0, (1 : ℝ) / 3] < 1 / 4 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hQ' := (eq_quadric_of_infinite_small hbij hΦ ha₀ hγ hinner hQ
      (infinite_inter_small_of_posDef_at_unit hQ hp hp_sm)).1
    have h00 := hQ'.diag_pos (i := 0)
    change 0 < ((α ^ 2)⁻¹ * (a₀ - 1) - a₀ + 4) / 3 at h00
    rw [hα2] at h00
    have hval : ((2 * (a₀ - 1) / (a₀ - 4))⁻¹ * (a₀ - 1) - a₀ + 4) / 3 = -(a₀ - 4) / 6 := by
      field_simp [(by linarith : a₀ - 1 ≠ 0), (by linarith : a₀ - 4 ≠ 0)]; ring
    linarith
  have ha₀_leγ : a₀ ≤ 1 + 3 * γ ^ 2 := by
    by_contra hgt; push Not at hgt
    let β : ℝ := Real.sqrt (2 * (a₀ - 1) / (a₀ - 1 - 3 * γ ^ 2))
    have hβ2 : β ^ 2 = 2 * (a₀ - 1) / (a₀ - 1 - 3 * γ ^ 2) := Real.sq_sqrt (by
      exact div_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith))
    have hβ2_pos : 0 < β ^ 2 := by rw [hβ2]; exact div_pos (by linarith) (by linarith)
    have hQ : (Matrix.of ![![(9 : ℝ), 0], ![0, (β ^ 2)⁻¹]]).PosDef := by
      rw [posDef_two_iff]
      refine ⟨by norm_num, ?_⟩
      simpa using mul_pos (by norm_num : (0 : ℝ) < 9) (inv_pos.mpr hβ2_pos)
    have hp : ![(1 : ℝ) / 3, 0] ∈
        planarEllipse (Matrix.of ![![(9 : ℝ), 0], ![0, (β ^ 2)⁻¹]]) := by
      rw [mem_planarEllipse_iff, dotProduct_of_symm_mulVec]; simp; norm_num
    have hp_sm : (![(1 : ℝ) / 3, 0] : Fin 2 → ℝ) ⬝ᵥ ![(1 : ℝ) / 3, 0] < 1 / 4 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hQ' := (eq_quadric_of_infinite_small hbij hΦ ha₀ hγ hinner hQ
      (infinite_inter_small_of_posDef_at_unit hQ hp hp_sm)).1
    have h11 := hQ'.diag_pos (i := 1)
    change 0 < (a₀ - 1) * ((β ^ 2)⁻¹ - 1) / (3 * γ ^ 2) + 1 at h11
    rw [hβ2] at h11
    have hval : (a₀ - 1) * ((2 * (a₀ - 1) / (a₀ - 1 - 3 * γ ^ 2))⁻¹ - 1) / (3 * γ ^ 2) + 1 =
        -(a₀ - 1 - 3 * γ ^ 2) / (6 * γ ^ 2) := by
      field_simp [(by linarith : a₀ - 1 ≠ 0), (by linarith : a₀ - 1 - 3 * γ ^ 2 ≠ 0), hγ.ne']; ring
    have hneg : -(a₀ - 1 - 3 * γ ^ 2) / (6 * γ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  refine ⟨ha₀_le4, ha₀_leγ, fun z ↦ ?_⟩
  by_cases hz0 : z = 0
  · left; subst hz0; rw [hΦ.map_zero hbij]
    simp only [phiHat, Pi.zero_apply, mul_zero]
    ext i; fin_cases i <;> simp
  · have hzz : 0 < z ⬝ᵥ z := by simpa using PosDef.one.dotProduct_mulVec_pos hz0
    have hnorm : 0 < Real.sqrt (z ⬝ᵥ z) := Real.sqrt_pos.mpr hzz
    let v : Fin 2 → ℝ := (Real.sqrt (z ⬝ᵥ z))⁻¹ • ![-z 1, z 0]
    have hvv : v ⬝ᵥ v = 1 := by
      simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hz_sq : ![-z 1, z 0] ⬝ᵥ ![-z 1, z 0] = z ⬝ᵥ z := by
        simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]; ring
      rw [hz_sq, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hzz.le, inv_mul_cancel₀ hzz.ne']
    have hzv : z ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_smul, smul_eq_mul]
      have hdot : z ⬝ᵥ ![-z 1, z 0] = 0 := by
        simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]; ring
      rw [hdot, mul_zero]
    have hquad_pair : ∀ m : ℝ, 4 < m →
        let a := (z 0 ^ 2 / (z ⬝ᵥ z) ^ 2 + m * v 0 ^ 2)
        let b := (z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + m * v 0 * v 1)
        let c := (z 1 ^ 2 / (z ⬝ᵥ z) ^ 2 + m * v 1 ^ 2)
        let Q := Matrix.of ![![a, b], ![b, c]]
        let Q' := Matrix.of
          ![![(a * (a₀ - 1) - a₀ + 4) / 3, (a₀ - 1) * b / (3 * γ)],
            ![(a₀ - 1) * b / (3 * γ), (a₀ - 1) * (c - 1) / (3 * γ ^ 2) + 1]]
        Q.PosDef ∧ Q'.PosDef ∧ z ∈ planarEllipse Q ∧
          Φ '' planarEllipse Q = planarEllipse Q' ∧
          phiHat a₀ γ z ∈ planarEllipse Q' := by
      intro m hm a b c Q Q'
      have hm0 : 0 < m := by linarith
      have hquad_val : ∀ x : Fin 2 → ℝ,
          x ⬝ᵥ (Q *ᵥ x) = (z ⬝ᵥ x) ^ 2 / (z ⬝ᵥ z) ^ 2 + m * (v ⬝ᵥ x) ^ 2 := fun x ↦ by
        rw [dotProduct_of_symm_mulVec]
        simp only [a, b, c, dotProduct, Fin.sum_univ_two]; ring
      have hQ : Q.PosDef := by
        refine PosDef.of_dotProduct_mulVec_pos
          (by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]) fun x hx ↦ ?_
        simp only [star_trivial, hquad_val]
        by_cases hzx : z ⬝ᵥ x = 0
        · have hvx : v ⬝ᵥ x ≠ 0 := fun hvx0 ↦ hx <| by
            have h1 : z 0 * x 0 + z 1 * x 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hzx
            have h2 : -z 1 * x 0 + z 0 * x 1 = 0 := by
              rw [smul_dotProduct, smul_eq_mul] at hvx0
              have hv' := (mul_eq_zero.mp hvx0).resolve_left (inv_ne_zero hnorm.ne')
              simpa [dotProduct, Fin.sum_univ_two] using hv'
            have hdet : z 0 ^ 2 + z 1 ^ 2 = z ⬝ᵥ z := by simp [dotProduct, Fin.sum_univ_two]; ring
            have hx0 : x 0 * (z ⬝ᵥ z) = 0 := by rw [← hdet]; linear_combination z 0 * h1 - z 1 * h2
            have hx1 : x 1 * (z ⬝ᵥ z) = 0 := by rw [← hdet]; linear_combination z 1 * h1 + z 0 * h2
            ext i; fin_cases i <;> exact (mul_eq_zero.mp ‹_›).resolve_right hzz.ne'
          exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hm0 (sq_pos_of_ne_zero hvx))
        · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hzx) (by positivity))
            (by positivity)
      have hzQ : z ∈ planarEllipse Q := by
        rw [mem_planarEllipse_iff, hquad_val, dotProduct_comm v z, hzv]
        have hzz' : (z ⬝ᵥ z) ^ 2 ≠ 0 := pow_ne_zero 2 hzz.ne'
        rw [sq (0 : ℝ), mul_zero, mul_zero, div_self hzz', add_zero]
      have hp : ((Real.sqrt m)⁻¹ • v) ∈ planarEllipse Q := by
        rw [mem_planarEllipse_iff, hquad_val, dotProduct_smul, smul_eq_mul, hzv, mul_zero,
          zero_pow two_ne_zero, zero_div, zero_add, dotProduct_smul, smul_eq_mul, hvv, mul_one,
          inv_pow, Real.sq_sqrt hm0.le, mul_inv_cancel₀ hm0.ne']
      have hp_sm : ((Real.sqrt m)⁻¹ • v) ⬝ᵥ ((Real.sqrt m)⁻¹ • v) < 1 / 4 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvv, mul_one, ← sq,
          inv_pow, Real.sq_sqrt hm0.le]
        rw [inv_lt_comm₀ hm0 (by norm_num)]; linarith
      obtain ⟨hQ', hEq⟩ := eq_quadric_of_infinite_small hbij hΦ ha₀ hγ hinner hQ
        (infinite_inter_small_of_posDef_at_unit hQ hp hp_sm)
      have hd_pos : 0 < (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1) := by
        nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      have hhat : phiHat a₀ γ z ∈ planarEllipse Q' := by
        have h1 := phiHat_quadric_eq_one hγ hd_pos (by
          have hzQ' := hzQ
          rw [mem_planarEllipse_iff, dotProduct_of_symm_mulVec] at hzQ'; exact hzQ')
        rw [mem_planarEllipse_iff]; change phiHat a₀ γ z ⬝ᵥ (Q' *ᵥ phiHat a₀ γ z) = 1
        rw [dotProduct_of_symm_mulVec]; exact h1
      exact ⟨hQ, hQ', hzQ, hEq, hhat⟩
    obtain ⟨hQ9, _, hz9, hEq9, hhat9⟩ := hquad_pair 9 (by norm_num)
    obtain ⟨hQ16, _, hz16, hEq16, hhat16⟩ := hquad_pair 16 (by norm_num)
    set Q9 := Matrix.of ![![z 0 ^ 2 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 ^ 2,
      z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 * v 1],
      ![z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 * v 1, z 1 ^ 2 / (z ⬝ᵥ z) ^ 2 + 9 * v 1 ^ 2]]
    set Q16 := Matrix.of ![![z 0 ^ 2 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 ^ 2,
      z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 * v 1],
      ![z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 * v 1, z 1 ^ 2 / (z ⬝ᵥ z) ^ 2 + 16 * v 1 ^ 2]]
    have hdiff_sub : Q16 - Q9 = Matrix.of ![![7 * v 0 ^ 2, 7 * v 0 * v 1],
        ![7 * v 0 * v 1, 7 * v 1 ^ 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q16, Q9] <;> ring
    have hdet0 : (Q16 - Q9).det = 0 := by
      rw [hdiff_sub, Matrix.det_fin_two]; simp; ring
    have hne : Q16 ≠ Q9 := fun h ↦ by
      have h0 : (Q16 - Q9) = 0 := sub_eq_zero.mpr h
      rw [hdiff_sub] at h0
      have h00 : 7 * v 0 ^ 2 = 0 := by simpa using congrFun (congrFun h0 0) 0
      have h11 : 7 * v 1 ^ 2 = 0 := by simpa using congrFun (congrFun h0 1) 1
      have hsum : 7 * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linarith
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hvv
      linarith
    have htouch := (touchesEllipse_planarEllipse_iff hQ16 hQ9).mpr ⟨hne, hdet0⟩
    have htouch' := (hΦ.touchesEllipse_iff hbij (isConcentricEllipse_planarEllipse hQ16)
      (isConcentricEllipse_planarEllipse hQ9)).mp htouch
    have hcard2 : (Φ '' planarEllipse Q16 ∩ Φ '' planarEllipse Q9).encard = 2 := htouch'.2.2
    rw [hEq16, hEq9] at hcard2
    have hhat_ne : phiHat a₀ γ z ≠ -phiHat a₀ γ z := by
      intro heq
      have h0 : phiHat a₀ γ z = 0 := by
        ext i
        have hi := congrFun heq i
        change phiHat a₀ γ z i = -phiHat a₀ γ z i at hi
        change phiHat a₀ γ z i = 0
        linarith
      exact zero_notMem_planarEllipse _ (h0 ▸ hhat9)
    set Q9' := Matrix.of
      ![![((z 0 ^ 2 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 ^ 2) * (a₀ - 1) - a₀ + 4) / 3,
          (a₀ - 1) * (z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 * v 1) / (3 * γ)],
        ![(a₀ - 1) * (z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 9 * v 0 * v 1) / (3 * γ),
          (a₀ - 1) * (z 1 ^ 2 / (z ⬝ᵥ z) ^ 2 + 9 * v 1 ^ 2 - 1) / (3 * γ ^ 2) + 1]]
    set Q16' := Matrix.of
      ![![((z 0 ^ 2 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 ^ 2) * (a₀ - 1) - a₀ + 4) / 3,
          (a₀ - 1) * (z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 * v 1) / (3 * γ)],
        ![(a₀ - 1) * (z 0 * z 1 / (z ⬝ᵥ z) ^ 2 + 16 * v 0 * v 1) / (3 * γ),
          (a₀ - 1) * (z 1 ^ 2 / (z ⬝ᵥ z) ^ 2 + 16 * v 1 ^ 2 - 1) / (3 * γ ^ 2) + 1]]
    have hsub_pair : ({phiHat a₀ γ z, -phiHat a₀ γ z} : Set (Fin 2 → ℝ)) ⊆
        planarEllipse Q16' ∩ planarEllipse Q9' := by
      rintro w (rfl | rfl)
      · exact ⟨hhat16, hhat9⟩
      · exact ⟨neg_mem_planarEllipse_iff.mpr hhat16, neg_mem_planarEllipse_iff.mpr hhat9⟩
    have hfin : (planarEllipse Q16' ∩ planarEllipse Q9').Finite :=
      Set.encard_ne_top_iff.mp (by rw [hcard2]; decide)
    have hEq_pair : ({phiHat a₀ γ z, -phiHat a₀ γ z} : Set (Fin 2 → ℝ)) =
        planarEllipse Q16' ∩ planarEllipse Q9' :=
      hfin.eq_of_subset_of_encard_le' hsub_pair (by rw [hcard2, Set.encard_pair hhat_ne])
    have hΦz_mem : Φ z ∈ ({phiHat a₀ γ z, -phiHat a₀ γ z} : Set (Fin 2 → ℝ)) := by
      rw [hEq_pair, ← hEq16, ← hEq9]
      exact ⟨⟨z, hz16, rfl⟩, ⟨z, hz9, rfl⟩⟩
    exact hΦz_mem

/-! ### 4. Planar concentric ellipse rigidity and unit-circle corollary -/

/-- Planar concentric ellipse rigidity: if `Φ : ℝ² → ℝ²` is a bijection mapping concentric
ellipses into concentric ellipses whose restriction to the unit circle `unitCircle2D` is
`x ↦ T x / ‖T x‖` for a positive diagonal matrix `T = diag(μ, lam)` (`0 < μ`, `0 < lam`), then
`lam = μ` and `Φ x = x ∨ Φ x = -x` for every `x ∈ ℝ²`. -/
theorem eq_and_apply_eq_or_neg_of_mapsConcentricEllipses
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hK_act : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x)) :
    lam = μ ∧ ∀ x : Fin 2 → ℝ, Φ x = x ∨ Φ x = -x := by
  obtain ⟨hK, he0, _, he1, _, hInt⟩ :=
    mapsConcentricEllipses_unitCircle_pos_diag hμ hlam hbij hΦ hK_act
  have hpres := preserves_containment_of_unitCircle_int_eq hbij hΦ hK hInt
  obtain ⟨hK_std, haxis⟩ := circle_image_standard_and_axis_invariant hbij hΦ hK he0 he1 hpres
  obtain ⟨a₀, ha₀, hcirc⟩ :=
    inner_circle_image_formula hbij hΦ hμ hlam hK hK_act hpres hK_std haxis
  set γ := lam / μ
  have hγ : 0 < γ := div_pos hlam hμ
  have hinner : ∀ z : Fin 2 → ℝ, z ⬝ᵥ z < 1 / 4 →
      Φ z = phiHat a₀ γ z ∨ Φ z = -phiHat a₀ γ z := fun z hz ↦
    small_norm_image_eq_or_neg hbij hΦ hμ hlam ha₀ hK hK_act hpres haxis hcirc hz
  obtain ⟨ha₀_le4, ha₀_leγ, hall⟩ := bounds_and_global_image_eq_or_neg hbij hΦ ha₀ hγ hinner
  have ha₀_eq4 : a₀ = 4 := by
    apply le_antisymm ha₀_le4
    by_contra hlt; push Not at hlt
    let u : ℝ := Real.sqrt (4 / (4 - a₀))
    have hu2 : u ^ 2 = 4 / (4 - a₀) := Real.sq_sqrt (div_nonneg (by norm_num) (by linarith))
    rcases hbij.surjective ![u, 0] with ⟨z, hz⟩
    have hd_pos : 0 < (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1) := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h0_sq : u ^ 2 = 3 * z 0 ^ 2 /
        ((4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)) := by
      have h1 : (Φ z 0) ^ 2 = (phiHat a₀ γ z 0) ^ 2 := by
        rcases hall z with h | h <;> rw [h]
        simp only [Pi.neg_apply, neg_sq]
      rw [hz] at h1
      simp only [cons_val_zero, phiHat, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hd_pos.le] at h1
      rw [h1]; ring
    have hbd : 3 * z 0 ^ 2 /
        ((4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)) < 4 / (4 - a₀) := by
      rw [div_lt_div_iff₀ hd_pos (by linarith)]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    linarith
  have hγ_eq1 : γ = 1 := by
    have hγ_ge1 : 1 ≤ γ ^ 2 := by linarith
    have hγ_le1 : γ ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      let v : ℝ := Real.sqrt (4 * γ ^ 2 / (3 * γ ^ 2 - 3))
      have hv2 : v ^ 2 = 4 * γ ^ 2 / (3 * γ ^ 2 - 3) :=
        Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
      rcases hbij.surjective ![0, v] with ⟨z, hz⟩
      have hd_pos : 0 < (4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1) := by
        nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
      have h1_sq : v ^ 2 = 3 * γ ^ 2 * z 1 ^ 2 /
          ((4 - a₀) * z 0 ^ 2 + (1 - a₀ + 3 * γ ^ 2) * z 1 ^ 2 + (a₀ - 1)) := by
        have h1 : (Φ z 1) ^ 2 = (phiHat a₀ γ z 1) ^ 2 := by
          rcases hall z with h | h <;> rw [h]
          simp only [Pi.neg_apply, neg_sq]
        rw [hz] at h1
        change v ^ 2 = (Real.sqrt 3 / Real.sqrt _ * (γ * z 1)) ^ 2 at h1
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt hd_pos.le] at h1
        rw [h1]; ring
      rw [ha₀_eq4] at h1_sq hd_pos
      have hbd : 3 * γ ^ 2 * z 1 ^ 2 /
          ((4 - 4) * z 0 ^ 2 + (1 - 4 + 3 * γ ^ 2) * z 1 ^ 2 + (4 - 1)) <
          4 * γ ^ 2 / (3 * γ ^ 2 - 3) := by
        rw [div_lt_div_iff₀ hd_pos (by linarith)]
        nlinarith [sq_nonneg (z 1), sq_pos_of_pos hγ]
      linarith
    exact (sq_eq_one_iff.mp (le_antisymm hγ_le1 hγ_ge1)).resolve_right (by linarith)
  have hlam_eq : lam = μ := by
    have := (div_eq_iff hμ.ne').mp hγ_eq1; linarith
  refine ⟨hlam_eq, fun z ↦ ?_⟩
  have hhat_id : phiHat a₀ γ z = z := by
    dsimp [phiHat]; rw [ha₀_eq4, hγ_eq1]
    have hd3 : (4 - 4) * z 0 ^ 2 + (1 - 4 + 3 * 1 ^ 2) * z 1 ^ 2 + (4 - 1) = (3 : ℝ) := by ring
    rw [hd3, div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', one_smul]
    ext i; fin_cases i <;> simp
  simpa only [hhat_id] using hall z

/-- If `Φ : ℝ² → ℝ²` is a bijection mapping concentric ellipses into concentric ellipses whose
restriction to `unitCircle2D` is `x ↦ T x / ‖T x‖` for `T = diag(μ, lam)` with `0 < μ` and
`0 < lam`, then `Φ` fixes every point of `unitCircle2D` pointwise. -/
theorem eq_on_unitCircle2D_of_mapsConcentricEllipses
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hK_act : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x)) :
    ∀ x ∈ unitCircle2D, Φ x = x := by
  obtain ⟨hlam_eq, _⟩ := eq_and_apply_eq_or_neg_of_mapsConcentricEllipses hbij hΦ hμ hlam hK_act
  subst hlam_eq
  intro x hx
  rw [hK_act x hx]
  have hTx : Matrix.diagonal ![lam, lam] *ᵥ x = lam • x := by
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hnorm : ‖WithLp.toLp 2 (lam • x)‖ = lam := by
    have h1 : ‖WithLp.toLp 2 x‖ = 1 :=
      mem_planarCircle_iff.mp (unitCircle2D_eq_planarCircle_one ▸ hx)
    have hsmul : WithLp.toLp 2 (lam • x) = lam • WithLp.toLp 2 x := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg hlam.le, h1, mul_one]
  rw [hTx, hnorm, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

end Papers.arxiv_2402_13083
