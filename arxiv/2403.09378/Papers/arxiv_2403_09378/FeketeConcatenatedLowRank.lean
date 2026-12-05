module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09378.FeketeConcatenated

/-!
# Explicit Normalized Concatenated Fekete Solutions for Low Rank

Formalizes the explicit normalized concatenated Fekete maximizer characterizations for
`r = 1, 2, 3, 4, 5` from Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental
polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.concatFekete_r_one`: constant normalized Vandermonde determinant at
  `r = 1`.
* `Papers.arxiv_2403_09378.concatFekete_r_two_iff`: characterization `ξ 0 = -1 ∧ ξ 2 = 1` at
  `r = 2`.
* `Papers.arxiv_2403_09378.concatFekete_r_three_iff`: unique maximizer `(-1, -1, 1, 1)` at
  `r = 3`.
* `Papers.arxiv_2403_09378.concatFekete_r_four_iff`: unique maximizer `(-1, -1, 0, 1, 1)` at
  `r = 4`.
* `Papers.arxiv_2403_09378.concatFekete_r_five_iff`: unique maximizer
  `(-1, -1, -1/3, 1/3, 1, 1)` at `r = 5`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Tabulated explicit normalized concatenated Fekete solutions (`\label{tab:averagedFekete}`,
  `main.tex:643-659`, cases `r = 1..5`): `concatFekete_r_one`, `concatFekete_r_two_iff`,
  `concatFekete_r_three_iff`, `concatFekete_r_four_iff`, `concatFekete_r_five_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-- Monotone concatenated configurations for `r = 1` all have normalized Vandermonde determinant
equal to `1`. -/
theorem concatFekete_r_one
    (B : Module.Basis (Fin 1) ℝ (Polynomial.degreeLE ℝ (1 - 1 : ℕ)))
    (ξ : Fin 2 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    |(vandermondeSupport B (concatSupports ξ hmem hmono)).det| =
      |(vandermondeSupport B (concatSupports ![(-1 : ℝ), 1]
        (fun k ↦ by fin_cases k <;> simp)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all))).det| := by
  have hconst : ∀ (η : Fin 2 → ℝ) (hm : ∀ k, η k ∈ Set.Icc (-1 : ℝ) 1) (hmo : Monotone η),
      (vandermondeSupport (monomialBasis (by decide : 1 ≤ 1))
        (concatSupports η hm hmo)).det = 1 := fun η hm hmo ↦ by
    rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 1) η hm hmo]
    have hP : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1.1 + 1 < p.2.1) = ∅ := by
      decide
    rw [hP, Finset.prod_empty]
    norm_num
  let η₀ : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hm₀ : ∀ k, η₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by fin_cases k <;> simp [η₀]
  have hmo₀ : Monotone η₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [η₀]
  rw [vandermondeSupport_basis_change (monomialBasis (by decide : 1 ≤ 1)) B
      (concatSupports ξ hmem hmono),
    vandermondeSupport_basis_change (monomialBasis (by decide : 1 ≤ 1)) B
      (concatSupports η₀ hm₀ hmo₀),
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, hconst ξ hmem hmono, hconst η₀ hm₀ hmo₀]

private lemma det_concat_r_two
    (ξ : Fin 3 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (vandermondeSupport (monomialBasis (by decide : 1 ≤ 2))
      (concatSupports ξ hmem hmono)).det = (ξ 2 - ξ 0) / 2 := by
  rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 2) ξ hmem hmono]
  have hP : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1.1 + 1 < p.2.1) = {(0, 2)} := by
    decide
  rw [hP, Finset.prod_singleton]
  norm_num
  ring

/-- Global maximizers among monotone `3`-tuples in `[-1, 1]` for `r = 2` are precisely `(-1, c, 1)`
for arbitrary `c ∈ [-1, 1]`. -/
theorem concatFekete_r_two_iff
    (B : Module.Basis (Fin 2) ℝ (Polynomial.degreeLE ℝ (2 - 1 : ℕ)))
    (ξ : Fin 3 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (∀ (ξ' : Fin 3 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ↔
      ξ 0 = -1 ∧ ξ 2 = 1 := by
  let ξ₀ : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
  have hmem₀ : ∀ k, ξ₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by fin_cases k <;> simp [ξ₀]
  have hmono₀ : Monotone ξ₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [ξ₀]
  constructor
  · intro hmax
    have hle := hmax ξ₀ hmem₀ hmono₀
    rw [← abs_det_vandermondeSupport_le_iff_of_basis
      (monomialBasis (by decide : 1 ≤ 2)) B] at hle
    rw [det_concat_r_two ξ₀ hmem₀ hmono₀, det_concat_r_two ξ hmem hmono] at hle
    have hval : ξ₀ 2 - ξ₀ 0 = 2 := by simp [ξ₀]; norm_num
    have h02 : 0 ≤ ξ 2 - ξ 0 := sub_nonneg.mpr (hmono (by decide : (0 : Fin 3) ≤ 2))
    rw [hval, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hle
    exact ⟨by linarith [(hmem 0).1, (hmem 2).2], by linarith [(hmem 0).1, (hmem 2).2]⟩
  · rintro ⟨h0, h2⟩ ξ' hmem' hmono'
    rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 2)) B,
      det_concat_r_two ξ' hmem' hmono', det_concat_r_two ξ hmem hmono]
    have h02' : 0 ≤ ξ' 2 - ξ' 0 := sub_nonneg.mpr (hmono' (by decide : (0 : Fin 3) ≤ 2))
    rw [h0, h2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [(hmem' 0).1, (hmem' 2).2]

/-- Unique global maximizer among monotone `4`-tuples in `[-1, 1]` for `r = 3` is
`(-1, -1, 1, 1)`. -/
theorem concatFekete_r_three_iff
    (B : Module.Basis (Fin 3) ℝ (Polynomial.degreeLE ℝ (3 - 1 : ℕ)))
    (ξ : Fin 4 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (∀ (ξ' : Fin 4 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ↔
      ξ = ![(-1 : ℝ), -1, 1, 1] := by
  constructor
  · intro hmax
    obtain ⟨h0, h1, h2, h3⟩ :=
      concatSupports_fekete_endpoints_collapse (by decide) B hmem hmono hmax
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro rfl ξ' hmem' hmono'
    rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 3)) B,
      det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 3) ξ' hmem' hmono',
      det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 3) _ hmem hmono]
    have hP : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1.1 + 1 < p.2.1) =
        {(0, 2), (0, 3), (1, 3)} := by
      decide
    rw [hP, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only
    have d02 : 0 ≤ ξ' 2 - ξ' 0 := sub_nonneg.mpr (hmono' (by decide : (0 : Fin 4) ≤ 2))
    have d03 : 0 ≤ ξ' 3 - ξ' 0 := sub_nonneg.mpr (hmono' (by decide : (0 : Fin 4) ≤ 3))
    have d13 : 0 ≤ ξ' 3 - ξ' 1 := sub_nonneg.mpr (hmono' (by decide : (1 : Fin 4) ≤ 3))
    have b02 : ξ' 2 - ξ' 0 ≤ 2 := by linarith [(hmem' 0).1, (hmem' 2).2]
    have b03 : ξ' 3 - ξ' 0 ≤ 2 := by linarith [(hmem' 0).1, (hmem' 3).2]
    have b13 : ξ' 3 - ξ' 1 ≤ 2 := by linarith [(hmem' 1).1, (hmem' 3).2]
    have lhs_nn : 0 ≤ (ξ' 2 - ξ' 0) * ((ξ' 3 - ξ' 0) * (ξ' 3 - ξ' 1)) := by positivity
    rw [abs_of_nonneg lhs_nn]
    have hm1 : (ξ' 3 - ξ' 0) * (ξ' 3 - ξ' 1) ≤ 2 * 2 :=
      mul_le_mul b03 b13 d13 (by norm_num)
    have hm2 : (ξ' 2 - ξ' 0) * ((ξ' 3 - ξ' 0) * (ξ' 3 - ξ' 1)) ≤ 2 * (2 * 2) :=
      mul_le_mul b02 hm1 (mul_nonneg d03 d13) (by norm_num)
    have hrhs :
        |(![(-1 : ℝ), -1, 1, 1] 2 - ![(-1 : ℝ), -1, 1, 1] 0) *
          ((![(-1 : ℝ), -1, 1, 1] 3 - ![(-1 : ℝ), -1, 1, 1] 0) *
            (![(-1 : ℝ), -1, 1, 1] 3 - ![(-1 : ℝ), -1, 1, 1] 1))| = 8 := by
      norm_num
    rw [hrhs]
    linarith

private lemma det_concat_r_four (ξ : Fin 5 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ)
    (h0 : ξ 0 = -1) (h1 : ξ 1 = -1) (h3 : ξ 3 = 1) (h4 : ξ 4 = 1) :
    (vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
      (concatSupports ξ hmem hmono)).det = (2 / 3 : ℝ) * (1 - ξ 2 ^ 2) := by
  rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 4) ξ hmem hmono]
  have hP : Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1.1 + 1 < p.2.1) =
      {(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4)} := by
    decide
  rw [hP, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  dsimp only
  rw [h0, h1, h3, h4]
  have hfac : ((Nat.factorial 4 : ℝ))⁻¹ = 1 / 24 := by norm_num
  rw [hfac]
  ring

private lemma prod_pos_filter_r_four (ξ : Fin 5 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) :
    |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
      (concatSupports ξ hmem hmono)).det| ≤ (2 / 3 : ℝ) := by
  refine abs_det_vandermondeSupport_clamp_le (by decide : 3 ≤ 4) ξ hmem hmono _
    fun η hm hmo h0 h1 h3 h4 ↦ ?_
  rw [det_concat_r_four η hm hmo h0 h1 h3 h4]
  have hsq : 0 ≤ 1 - η 2 ^ 2 := by
    have h2m := hm 2
    nlinarith [h2m.1, h2m.2]
  have hnn : 0 ≤ (2 / 3 : ℝ) * (1 - η 2 ^ 2) := mul_nonneg (by norm_num) hsq
  rw [abs_of_nonneg hnn]
  have hle1 : 1 - η 2 ^ 2 ≤ 1 := by linarith [sq_nonneg (η 2)]
  linarith

/-- Unique global maximizer among monotone `5`-tuples in `[-1, 1]` for `r = 4` is
`(-1, -1, 0, 1, 1)`. -/
theorem concatFekete_r_four_iff
    (B : Module.Basis (Fin 4) ℝ (Polynomial.degreeLE ℝ (4 - 1 : ℕ)))
    (ξ : Fin 5 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (∀ (ξ' : Fin 5 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ↔
      ξ = ![(-1 : ℝ), -1, 0, 1, 1] := by
  let ξ₀ : Fin 5 → ℝ := ![(-1 : ℝ), -1, 0, 1, 1]
  have hmem₀ : ∀ k, ξ₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by fin_cases k <;> simp [ξ₀]
  have hmono₀ : Monotone ξ₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [ξ₀]
  have hdet₀ : (vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
      (concatSupports ξ₀ hmem₀ hmono₀)).det = 2 / 3 := by
    rw [det_concat_r_four ξ₀ hmem₀ hmono₀ rfl rfl rfl rfl]
    simp [ξ₀]
  constructor
  · intro hmax
    obtain ⟨h0, h1, h3, h4⟩ :=
      concatSupports_fekete_endpoints_collapse (by decide) B hmem hmono hmax
    have hle := hmax ξ₀ hmem₀ hmono₀
    rw [← abs_det_vandermondeSupport_le_iff_of_basis
      (monomialBasis (by decide : 1 ≤ 4)) B] at hle
    have hnonneg : 0 ≤ 1 - ξ 2 ^ 2 := by nlinarith [(hmem 2).1, (hmem 2).2]
    rw [hdet₀, det_concat_r_four ξ hmem hmono h0 h1 h3 h4, abs_of_nonneg (by norm_num),
      abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)] at hle
    have hsq0 : ξ 2 ^ 2 = 0 := by nlinarith [sq_nonneg (ξ 2)]
    have h2 : ξ 2 = 0 := sq_eq_zero_iff.mp hsq0
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rintro rfl ξ' hmem' hmono'
    rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 4)) B]
    have hval : |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
        (concatSupports ξ₀ hmem₀ hmono₀)).det| = (2 / 3 : ℝ) := by
      rw [hdet₀, abs_of_nonneg (by norm_num)]
    change |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
        (concatSupports ξ' hmem' hmono')).det| ≤
      |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 4))
        (concatSupports ξ₀ hmem₀ hmono₀)).det|
    rw [hval]
    exact prod_pos_filter_r_four ξ' hmem' hmono'

private lemma det_concat_r_five (ξ : Fin 6 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ)
    (h0 : ξ 0 = -1) (h1 : ξ 1 = -1) (h4 : ξ 4 = 1) (h5 : ξ 5 = 1) :
    (vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
      (concatSupports ξ hmem hmono)).det =
      (2 / 15 : ℝ) * ((1 + ξ 2) * (1 - ξ 2) ^ 2) * ((1 + ξ 3) ^ 2 * (1 - ξ 3)) := by
  rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 5) ξ hmem hmono]
  have hP : Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1.1 + 1 < p.2.1) =
      {(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)} := by
    decide
  rw [hP, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  dsimp only
  rw [h0, h1, h4, h5]
  have hfac : ((Nat.factorial 5 : ℝ))⁻¹ = 1 / 120 := by norm_num
  rw [hfac]
  ring

private lemma cubic_left_le {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + x) * (1 - x) ^ 2 ≤ 32 / 27 := by
  have h : 32 / 27 - (1 + x) * (1 - x) ^ 2 = (x + 1 / 3) ^ 2 * (5 / 3 - x) := by ring
  have h5 : 0 ≤ 5 / 3 - x := by linarith [hx.2]
  have hnn : 0 ≤ (x + 1 / 3) ^ 2 * (5 / 3 - x) := mul_nonneg (sq_nonneg _) h5
  linarith

private lemma cubic_right_le {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + y) ^ 2 * (1 - y) ≤ 32 / 27 := by
  have h : 32 / 27 - (1 + y) ^ 2 * (1 - y) = (y - 1 / 3) ^ 2 * (y + 5 / 3) := by ring
  have h5 : 0 ≤ y + 5 / 3 := by linarith [hy.1]
  have hnn : 0 ≤ (y - 1 / 3) ^ 2 * (y + 5 / 3) := mul_nonneg (sq_nonneg _) h5
  linarith

private lemma det_concat_r_five_le (ξ : Fin 6 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1)
    (hmono : Monotone ξ) :
    |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
      (concatSupports ξ hmem hmono)).det| ≤ 2048 / 10935 := by
  refine abs_det_vandermondeSupport_clamp_le (by decide : 3 ≤ 5) ξ hmem hmono _
    fun η hm hmo h0 h1 h4 h5 ↦ ?_
  rw [det_concat_r_five η hm hmo h0 h1 h4 h5]
  have h2_nn : 0 ≤ (1 + η 2) * (1 - η 2) ^ 2 := by
    have := hm 2
    exact mul_nonneg (by linarith [this.1]) (sq_nonneg _)
  have h3_nn : 0 ≤ (1 + η 3) ^ 2 * (1 - η 3) := by
    have := hm 3
    exact mul_nonneg (sq_nonneg _) (by linarith [this.2])
  have hprod_bound :
      ((1 + η 2) * (1 - η 2) ^ 2) * ((1 + η 3) ^ 2 * (1 - η 3)) ≤ (32 / 27) * (32 / 27) :=
    mul_le_mul (cubic_left_le (hm 2)) (cubic_right_le (hm 3)) h3_nn (by norm_num)
  have hnn :
      0 ≤ (2 / 15 : ℝ) * ((1 + η 2) * (1 - η 2) ^ 2) * ((1 + η 3) ^ 2 * (1 - η 3)) := by
    have := mul_nonneg h2_nn h3_nn
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 15) this]
  rw [abs_of_nonneg hnn]
  linarith

/-- Unique global maximizer among monotone `6`-tuples in `[-1, 1]` for `r = 5` is
`(-1, -1, -1/3, 1/3, 1, 1)`. -/
theorem concatFekete_r_five_iff
    (B : Module.Basis (Fin 5) ℝ (Polynomial.degreeLE ℝ (5 - 1 : ℕ)))
    (ξ : Fin 6 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (∀ (ξ' : Fin 6 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ↔
      ξ = ![(-1 : ℝ), -1, -1 / 3, 1 / 3, 1, 1] := by
  let ξ₀ : Fin 6 → ℝ := ![(-1 : ℝ), -1, -1 / 3, 1 / 3, 1, 1]
  have hmem₀ : ∀ k, ξ₀ k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> simp [ξ₀] <;> norm_num
  have hmono₀ : Monotone ξ₀ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [ξ₀] <;> norm_num
  have hdet₀ : (vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
      (concatSupports ξ₀ hmem₀ hmono₀)).det = 2048 / 10935 := by
    rw [det_concat_r_five ξ₀ hmem₀ hmono₀ rfl rfl rfl rfl]
    simp [ξ₀]
    norm_num
  constructor
  · intro hmax
    obtain ⟨h0, h1, h4, h5⟩ :=
      concatSupports_fekete_endpoints_collapse (by decide) B hmem hmono hmax
    have hle := hmax ξ₀ hmem₀ hmono₀
    rw [← abs_det_vandermondeSupport_le_iff_of_basis
      (monomialBasis (by decide : 1 ≤ 5)) B] at hle
    rw [hdet₀, det_concat_r_five ξ hmem hmono h0 h1 h4 h5, abs_of_nonneg (by norm_num)] at hle
    have h2_nn : 0 ≤ (1 + ξ 2) * (1 - ξ 2) ^ 2 :=
      mul_nonneg (by linarith [(hmem 2).1]) (sq_nonneg _)
    have h3_nn : 0 ≤ (1 + ξ 3) ^ 2 * (1 - ξ 3) :=
      mul_nonneg (sq_nonneg _) (by linarith [(hmem 3).2])
    rw [abs_of_nonneg (by positivity)] at hle
    have hge_eq : ((1 + ξ 2) * (1 - ξ 2) ^ 2) * ((1 + ξ 3) ^ 2 * (1 - ξ 3)) =
        (32 / 27) * (32 / 27) := by
      have hup : ((1 + ξ 2) * (1 - ξ 2) ^ 2) * ((1 + ξ 3) ^ 2 * (1 - ξ 3)) ≤
          (32 / 27) * (32 / 27) :=
        mul_le_mul (cubic_left_le (hmem 2)) (cubic_right_le (hmem 3)) h3_nn (by norm_num)
      linarith
    have h3_pos : 0 < (1 + ξ 3) ^ 2 * (1 - ξ 3) := by
      by_contra hle0
      have h0' : (1 + ξ 3) ^ 2 * (1 - ξ 3) = 0 := le_antisymm (not_lt.mp hle0) h3_nn
      rw [h0', mul_zero] at hge_eq
      norm_num at hge_eq
    have hleft_eq : (1 + ξ 2) * (1 - ξ 2) ^ 2 = 32 / 27 := by
      by_contra hne
      have hlt : (1 + ξ 2) * (1 - ξ 2) ^ 2 < 32 / 27 :=
        lt_of_le_of_ne (cubic_left_le (hmem 2)) hne
      have hprod_lt :
          ((1 + ξ 2) * (1 - ξ 2) ^ 2) * ((1 + ξ 3) ^ 2 * (1 - ξ 3)) < (32 / 27) * (32 / 27) :=
        mul_lt_mul hlt (cubic_right_le (hmem 3)) h3_pos (by norm_num)
      linarith
    have hright_eq : (1 + ξ 3) ^ 2 * (1 - ξ 3) = 32 / 27 := by
      rw [hleft_eq] at hge_eq
      linarith
    have h2 : ξ 2 = -1 / 3 := by
      have hfac : (ξ 2 + 1 / 3) ^ 2 * (5 / 3 - ξ 2) = 0 := by
        have hid : 32 / 27 - (1 + ξ 2) * (1 - ξ 2) ^ 2 = (ξ 2 + 1 / 3) ^ 2 * (5 / 3 - ξ 2) := by
          ring
        linarith
      have h5 : (5 / 3 - ξ 2 : ℝ) ≠ 0 := by linarith [(hmem 2).2]
      have hsq : (ξ 2 + 1 / 3) ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_right h5
      linarith [sq_eq_zero_iff.mp hsq]
    have h3 : ξ 3 = 1 / 3 := by
      have hfac : (ξ 3 - 1 / 3) ^ 2 * (ξ 3 + 5 / 3) = 0 := by
        have hid : 32 / 27 - (1 + ξ 3) ^ 2 * (1 - ξ 3) = (ξ 3 - 1 / 3) ^ 2 * (ξ 3 + 5 / 3) := by
          ring
        linarith
      have h5 : (ξ 3 + 5 / 3 : ℝ) ≠ 0 := by linarith [(hmem 3).1]
      have hsq : (ξ 3 - 1 / 3) ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_right h5
      linarith [sq_eq_zero_iff.mp hsq]
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · rintro rfl ξ' hmem' hmono'
    rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 5)) B]
    have hval : |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
        (concatSupports ξ₀ hmem₀ hmono₀)).det| = 2048 / 10935 := by
      rw [hdet₀, abs_of_nonneg (by norm_num)]
    change |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
        (concatSupports ξ' hmem' hmono')).det| ≤
      |(vandermondeSupport (monomialBasis (by decide : 1 ≤ 5))
        (concatSupports ξ₀ hmem₀ hmono₀)).det|
    rw [hval]
    exact det_concat_r_five_le ξ' hmem' hmono'

end Papers.arxiv_2403_09378
