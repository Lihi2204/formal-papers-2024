module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Rudenko, "Joseph Wolstenholme and
   the Trigonometry of Tetrahedra", arXiv:2401.13188 (v1), https://arxiv.org/abs/2401.13188v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.CrossRatio
public import PaperLib.Geometry.Euclidean.TetrahedronTrigonometry.SolidAngle
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cross-Ratio Conventions and Rudenko's Tetrahedral Identities

This module formalizes Rudenko's cross-ratio conventions `[a, b, c, d]` and `[a, b, c, ∞]`,
the algebraic cross-ratio identities used to translate Wolstenholme's theorem into cross-ratios,
the equivalence between Wolstenholme's cross-ratio identity `(2)` and Rudenko's tetrahedral
cross-ratio identity `(1)`, Rudenko's general one-parameter Möbius cross-ratio identity
(`[Rud22, Theorem 1.1]`), the pointed corollary at `(1, 0)`, and homothety invariance of `(1)`.

## Main declarations

* `Papers.arxiv_2401_13188.paperCrossRatio`,
  `Papers.arxiv_2401_13188.paperCrossRatio_def`,
  `Papers.arxiv_2401_13188.paperCrossRatio_eq_neg_field_crossRatio`,
  `Papers.arxiv_2401_13188.paperCrossRatio_moebius`,
  `Papers.arxiv_2401_13188.paperCrossRatio_affine`.
* `Papers.arxiv_2401_13188.paperCrossRatioInf`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_def`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_affine`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_of_collinear`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_eq_iff_collinear`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_eq_iff_div_collinear`.
* `Papers.arxiv_2401_13188.paperCrossRatioInf_half_add_inv_eq`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_sq_eq`.
* `Papers.arxiv_2401_13188.paperCrossRatioInf_cos_sub_eq_exp_solidAngle`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_sub_dist_sq_eq_facePerimeter`,
  `Papers.arxiv_2401_13188.paperCrossRatioInf_sub_dist_sq_eq_facePerimeter_complex`.
* `Papers.arxiv_2401_13188.formulaCrossRatios`,
  `Papers.arxiv_2401_13188.formulaCrossRatiosW_iff_formulaCrossRatios`,
  `Papers.arxiv_2401_13188.formulaCrossRatiosW`,
  `Papers.arxiv_2401_13188.formulaCrossRatiosW_of_wolstenholme`,
  `Papers.arxiv_2401_13188.rudenko_mobius_crossRatio`,
  `Papers.arxiv_2401_13188.formulaCrossRatiosOne`,
  `Papers.arxiv_2401_13188.formulaCrossRatiosOne_of_rudenko_mobius`,
  `Papers.arxiv_2401_13188.formulaCrossRatios_smul`.

## Source correspondence

- Source file: `Version1.tex` (`arXiv:2401.13188v1`).
- Line 91 (`[a, b, c, d]`): `paperCrossRatio`, `paperCrossRatio_def`,
  `paperCrossRatio_eq_neg_field_crossRatio`, `paperCrossRatio_moebius`,
  `paperCrossRatio_affine`.
- Line 173 (`[a, b, c, ∞]`): `paperCrossRatioInf`, `paperCrossRatioInf_def`,
  `paperCrossRatioInf_affine`, `paperCrossRatioInf_of_collinear`,
  `paperCrossRatioInf_eq_iff_collinear`, `paperCrossRatioInf_eq_iff_div_collinear`.
- Lines 177 and 185: `paperCrossRatioInf_half_add_inv_eq`, `paperCrossRatioInf_sq_eq`.
- Lines 181 and 189: `paperCrossRatioInf_cos_sub_eq_exp_solidAngle`,
  `paperCrossRatioInf_sub_dist_sq_eq_facePerimeter`,
  `paperCrossRatioInf_sub_dist_sq_eq_facePerimeter_complex`.
- Line 89: `formulaCrossRatios`.
- Lines 171–191:
  `formulaCrossRatiosW_iff_formulaCrossRatios`, `formulaCrossRatiosW`,
  `formulaCrossRatiosW_of_wolstenholme`.
- Lines 193–197 (`[Rud22, Theorem 1.1]` and pointed corollary at `w = 0`):
  `rudenko_mobius_crossRatio`, `formulaCrossRatiosOne`,
  `formulaCrossRatiosOne_of_rudenko_mobius`.
- Line 197: `formulaCrossRatios_smul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13188

open scoped RealInnerProductSpace

/-! ### 1. Paper cross-ratio conventions and Möbius / affine invariance -/

section CrossRatioConventions

variable {K : Type*} [Field K]

/-- Rudenko's cross-ratio convention `[a, b, c, d] = (a - b) * (c - d) / ((a - c) * (d - b))`
over a field `K`. -/
def paperCrossRatio (a b c d : K) : K :=
  (a - b) * (c - d) / ((a - c) * (d - b))

/-- Explicit defining formula for `paperCrossRatio`. -/
theorem paperCrossRatio_def (a b c d : K) :
    paperCrossRatio a b c d = (a - b) * (c - d) / ((a - c) * (d - b)) := by
  rw [paperCrossRatio]

/-- Translation between Rudenko's cross-ratio `[a, b, c, d]` and `Field.crossRatio`:
`paperCrossRatio a b c d = -Field.crossRatio c a b d`. -/
theorem paperCrossRatio_eq_neg_field_crossRatio (a b c d : K) :
    paperCrossRatio a b c d = -Field.crossRatio c a b d := by
  rw [paperCrossRatio_def, Field.crossRatio_def, ← neg_div]
  congr 1 <;> ring

/-- **Möbius invariance** of `paperCrossRatio`: a linear fractional transformation
`t ↦ (α * t + β) / (γ * t + δ)` with `α * δ - β * γ ≠ 0` preserves `paperCrossRatio` whenever
all four denominators are nonzero. -/
theorem paperCrossRatio_moebius {α β γ δ a b c d : K} (hdet : α * δ - β * γ ≠ 0)
    (ha : γ * a + δ ≠ 0) (hb : γ * b + δ ≠ 0) (hc : γ * c + δ ≠ 0) (hd : γ * d + δ ≠ 0) :
    paperCrossRatio ((α * a + β) / (γ * a + δ)) ((α * b + β) / (γ * b + δ))
        ((α * c + β) / (γ * c + δ)) ((α * d + β) / (γ * d + δ)) =
      paperCrossRatio a b c d := by
  rw [paperCrossRatio_eq_neg_field_crossRatio, paperCrossRatio_eq_neg_field_crossRatio,
    Field.crossRatio_moebius hdet hc ha hb hd]

/-- **Affine invariance** of `paperCrossRatio`: scaling by `α ≠ 0` and translating by `β`
preserves `paperCrossRatio`. -/
theorem paperCrossRatio_affine {α : K} (hα : α ≠ 0) (β a b c d : K) :
    paperCrossRatio (α * a + β) (α * b + β) (α * c + β) (α * d + β) =
      paperCrossRatio a b c d := by
  have hdet : α * (1 : K) - β * 0 ≠ 0 := by simpa using hα
  have h0 : ∀ x : K, (0 : K) * x + 1 ≠ 0 := fun _ ↦ by simp
  simpa using paperCrossRatio_moebius (α := α) (β := β) (γ := 0) (δ := 1) (a := a) (b := b)
    (c := c) (d := d) hdet (h0 a) (h0 b) (h0 c) (h0 d)

/-- Rudenko's cross-ratio with infinity `[a, b, c, ∞] = (b - a) / (a - c)` over a field `K`. -/
def paperCrossRatioInf (a b c : K) : K :=
  (b - a) / (a - c)

/-- Explicit defining formula for `paperCrossRatioInf`. -/
theorem paperCrossRatioInf_def (a b c : K) :
    paperCrossRatioInf a b c = (b - a) / (a - c) := by
  rw [paperCrossRatioInf]

/-- **Affine invariance** of `paperCrossRatioInf`: scaling by `α ≠ 0` and translating by `β`
preserves `[a, b, c, ∞]`. -/
theorem paperCrossRatioInf_affine {α : K} (hα : α ≠ 0) (β a b c : K) :
    paperCrossRatioInf (α * a + β) (α * b + β) (α * c + β) = paperCrossRatioInf a b c := by
  rw [paperCrossRatioInf_def, paperCrossRatioInf_def,
    show (α * b + β) - (α * a + β) = α * (b - a) by ring,
    show (α * a + β) - (α * c + β) = α * (a - c) by ring,
    mul_div_mul_left _ _ hα]

/-- Affine collinearity `y_i = c * (x_i + lam)` (`c ≠ 0`) preserves `paperCrossRatioInf`. -/
theorem paperCrossRatioInf_of_collinear {c lam x₁ x₂ x₃ y₁ y₂ y₃ : K} (hc : c ≠ 0)
    (h₁ : y₁ = c * (x₁ + lam)) (h₂ : y₂ = c * (x₂ + lam)) (h₃ : y₃ = c * (x₃ + lam)) :
    paperCrossRatioInf y₁ y₂ y₃ = paperCrossRatioInf x₁ x₂ x₃ := by
  subst h₁; subst h₂; subst h₃
  simpa only [mul_add] using paperCrossRatioInf_affine hc (c * lam) x₁ x₂ x₃

/-- When `x₁ ≠ x₃` and `y₁ ≠ y₃`, equality `[y₁, y₂, y₃, ∞] = [x₁, x₂, x₃, ∞]` holds if and
only if `(y₁, y₂, y₃)` is obtained from `(x₁, x₂, x₃)` by translation and nonzero scaling. -/
theorem paperCrossRatioInf_eq_iff_collinear {x₁ x₂ x₃ y₁ y₂ y₃ : K} (hx : x₁ ≠ x₃)
    (hy : y₁ ≠ y₃) :
    paperCrossRatioInf y₁ y₂ y₃ = paperCrossRatioInf x₁ x₂ x₃ ↔
      ∃ lam c : K, c ≠ 0 ∧
        y₁ = c * (x₁ + lam) ∧ y₂ = c * (x₂ + lam) ∧ y₃ = c * (x₃ + lam) := by
  constructor
  · intro hcr
    have hx_sub : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr hx
    have hy_sub : y₁ - y₃ ≠ 0 := sub_ne_zero.mpr hy
    let c : K := (y₁ - y₃) / (x₁ - x₃)
    have hc : c ≠ 0 := div_ne_zero hy_sub hx_sub
    let lam : K := y₁ / c - x₁
    refine ⟨lam, c, hc, ?_, ?_, ?_⟩
    · dsimp [lam]
      field_simp [hc]
      ring
    · rw [paperCrossRatioInf_def, paperCrossRatioInf_def] at hcr
      have hdiff : y₂ - y₁ = c * (x₂ - x₁) := by
        have hmul := congrArg (· * (y₁ - y₃)) hcr
        dsimp [c]
        rw [div_mul_cancel₀ _ hy_sub] at hmul
        rw [hmul]
        ring
      dsimp [lam]
      calc
        y₂ = (y₂ - y₁) + y₁ := by ring
        _ = c * (x₂ - x₁) + y₁ := by rw [hdiff]
        _ = c * (x₂ + (y₁ / c - x₁)) := by field_simp [hc]; ring
    · dsimp [c, lam]
      field_simp [hc, hy_sub, hx_sub]
      ring
  · rintro ⟨lam, c, hc, h₁, h₂, h₃⟩
    exact paperCrossRatioInf_of_collinear hc h₁ h₂ h₃

/-- Fraction-form collinearity criterion: when `x₁ ≠ x₃`, `y₁ ≠ y₃`, and `y₁, y₂, y₃ ≠ 0`,
`[y₁, y₂, y₃, ∞] = [x₁, x₂, x₃, ∞]` holds if and only if there exists `lam` such that the three
ratios `yᵢ / (xᵢ + lam)` are defined and equal. -/
theorem paperCrossRatioInf_eq_iff_div_collinear {x₁ x₂ x₃ y₁ y₂ y₃ : K} (hx : x₁ ≠ x₃)
    (hy : y₁ ≠ y₃) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) :
    paperCrossRatioInf y₁ y₂ y₃ = paperCrossRatioInf x₁ x₂ x₃ ↔
      ∃ lam : K, x₁ + lam ≠ 0 ∧ x₂ + lam ≠ 0 ∧ x₃ + lam ≠ 0 ∧
        y₁ / (x₁ + lam) = y₂ / (x₂ + lam) ∧ y₂ / (x₂ + lam) = y₃ / (x₃ + lam) := by
  rw [paperCrossRatioInf_eq_iff_collinear hx hy]
  constructor
  · rintro ⟨lam, c, hc, h₁, h₂, h₃⟩
    have hx₁ : x₁ + lam ≠ 0 := by
      intro h0
      apply hy₁
      rw [h₁, h0, mul_zero]
    have hx₂ : x₂ + lam ≠ 0 := by
      intro h0
      apply hy₂
      rw [h₂, h0, mul_zero]
    have hx₃ : x₃ + lam ≠ 0 := by
      intro h0
      apply hy₃
      rw [h₃, h0, mul_zero]
    refine ⟨lam, hx₁, hx₂, hx₃, ?_, ?_⟩
    · rw [h₁, h₂, mul_div_cancel_right₀ _ hx₁, mul_div_cancel_right₀ _ hx₂]
    · rw [h₂, h₃, mul_div_cancel_right₀ _ hx₂, mul_div_cancel_right₀ _ hx₃]
  · rintro ⟨lam, hx₁, hx₂, hx₃, h₁₂, h₂₃⟩
    let c : K := y₁ / (x₁ + lam)
    have hc : c ≠ 0 := div_ne_zero hy₁ hx₁
    refine ⟨lam, c, hc, ?_, ?_, ?_⟩
    · dsimp [c]
      exact (div_mul_cancel₀ _ hx₁).symm
    · dsimp [c]
      rw [h₁₂]
      exact (div_mul_cancel₀ _ hx₂).symm
    · dsimp [c]
      rw [h₁₂, h₂₃]
      exact (div_mul_cancel₀ _ hx₃).symm

end CrossRatioConventions

/-! ### 2. Algebraic cross-ratio identities -/

section AlgebraicIdentities

variable {K : Type*} [Field K]

/-- Over any field of characteristic not `2`, for nonzero `a, b, c`,
`[(a + a⁻¹)/2, (b + b⁻¹)/2, (c + c⁻¹)/2, ∞] = [1, a * b, a * c, b * c]`. -/
theorem paperCrossRatioInf_half_add_inv_eq (h2 : (2 : K) ≠ 0) {a b c : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    paperCrossRatioInf ((a + a⁻¹) / 2) ((b + b⁻¹) / 2) ((c + c⁻¹) / 2) =
      paperCrossRatio 1 (a * b) (a * c) (b * c) := by
  rw [paperCrossRatioInf_def, paperCrossRatio_def]
  have hscale : 2 * a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha) hb) hc
  have hnum :
      (1 - a * b) * (a * c - b * c) =
        (2 * a * b * c) * ((b + b⁻¹) / 2 - (a + a⁻¹) / 2) := by
    field_simp [h2, ha, hb]
    ring
  have hden :
      (1 - a * c) * (b * c - a * b) =
        (2 * a * b * c) * ((a + a⁻¹) / 2 - (c + c⁻¹) / 2) := by
    field_simp [h2, ha, hc]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hscale]

/-- Over any field, `[a^2, b^2, c^2, ∞] = [0, a + b, a + c, b + c]`. -/
theorem paperCrossRatioInf_sq_eq (a b c : K) :
    paperCrossRatioInf (a ^ 2) (b ^ 2) (c ^ 2) =
      paperCrossRatio 0 (a + b) (a + c) (b + c) := by
  rw [paperCrossRatioInf_def, paperCrossRatio_def]
  congr 1 <;> ring

end AlgebraicIdentities

/-! ### 3. Tetrahedral cross-ratio identities, equivalence, and homothety invariance -/

section TetrahedralCrossRatios

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma ofReal_cos_eq_half_exp_add_inv (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (Complex.exp (-Complex.I * (θ : ℂ)) + (Complex.exp (-Complex.I * (θ : ℂ)))⁻¹) / 2 := by
  rw [← Complex.exp_neg, neg_mul, neg_neg, Complex.ofReal_cos]
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.cos θ + Complex.sin θ * Complex.I :=
    Complex.exp_mul_I θ
  have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.cos θ - Complex.sin θ * Complex.I := by
    simpa [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg, neg_mul] using
      Complex.exp_mul_I (-(θ : ℂ))
  rw [show -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, h1, h2]
  ring

private lemma solidAngle_zero_expand (T : Affine.Simplex ℝ P 3) :
    T.solidAngle 0 =
      T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 0 2 +
        T.edgeDihedralAngle 0 3 - Real.pi := by
  rw [Affine.Simplex.solidAngle_def,
    T.vertexDihedralSum_eq_add (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]

private lemma solidAngle_one_expand (T : Affine.Simplex ℝ P 3) :
    T.solidAngle 1 =
      T.edgeDihedralAngle 0 1 + T.edgeDihedralAngle 1 2 +
        T.edgeDihedralAngle 1 3 - Real.pi := by
  rw [Affine.Simplex.solidAngle_def,
    T.vertexDihedralSum_eq_add (i := 1) (j := 0) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    T.edgeDihedralAngle_comm 1 0]

private lemma solidAngle_two_expand (T : Affine.Simplex ℝ P 3) :
    T.solidAngle 2 =
      T.edgeDihedralAngle 0 2 + T.edgeDihedralAngle 1 2 +
        T.edgeDihedralAngle 2 3 - Real.pi := by
  rw [Affine.Simplex.solidAngle_def,
    T.vertexDihedralSum_eq_add (i := 2) (j := 0) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    T.edgeDihedralAngle_comm 2 0, T.edgeDihedralAngle_comm 2 1]

private lemma solidAngle_three_expand (T : Affine.Simplex ℝ P 3) :
    T.solidAngle 3 =
      T.edgeDihedralAngle 0 3 + T.edgeDihedralAngle 1 3 +
        T.edgeDihedralAngle 2 3 - Real.pi := by
  rw [Affine.Simplex.solidAngle_def,
    T.vertexDihedralSum_eq_add (i := 3) (j := 0) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    T.edgeDihedralAngle_comm 3 0, T.edgeDihedralAngle_comm 3 1, T.edgeDihedralAngle_comm 3 2]

/-- Cross-ratio translation of the dihedral cosine differences to solid-angle exponentials:
`[cos(α₀₃ - α₁₂), cos(α₀₂ - α₁₃), cos(α₀₁ - α₂₃), ∞] =`
`[exp(i Ω₀), exp(i Ω₁), exp(i Ω₂), exp(i Ω₃)]`. -/
theorem paperCrossRatioInf_cos_sub_eq_exp_solidAngle (T : Affine.Simplex ℝ P 3) :
    paperCrossRatioInf
        (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) : ℂ)
        (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) : ℂ)
        (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) : ℂ) =
      paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 3 : ℂ))) := by
  let θ₁ : ℝ := T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2
  let θ₂ : ℝ := T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3
  let θ₃ : ℝ := T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3
  let a : ℂ := Complex.exp (-Complex.I * (θ₁ : ℂ))
  let b : ℂ := Complex.exp (-Complex.I * (θ₂ : ℂ))
  let c : ℂ := Complex.exp (-Complex.I * (θ₃ : ℂ))
  let s : ℂ := Complex.exp (Complex.I * (T.solidAngle 0 : ℂ))
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hs : s ≠ 0 := Complex.exp_ne_zero _
  rw [ofReal_cos_eq_half_exp_add_inv θ₁, ofReal_cos_eq_half_exp_add_inv θ₂,
    ofReal_cos_eq_half_exp_add_inv θ₃]
  change paperCrossRatioInf ((a + a⁻¹) / 2) ((b + b⁻¹) / 2) ((c + c⁻¹) / 2) = _
  rw [paperCrossRatioInf_half_add_inv_eq (by norm_num) ha hb hc,
    ← paperCrossRatio_affine hs 0 1 (a * b) (a * c) (b * c)]
  have h1 : s * (a * b) + 0 = Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)) := by
    dsimp only [s, a, b, θ₁, θ₂]
    rw [add_zero, ← Complex.exp_add, ← Complex.exp_add, solidAngle_zero_expand T,
      solidAngle_one_expand T]
    congr 1
    push_cast
    ring
  have h2 : s * (a * c) + 0 = Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)) := by
    dsimp only [s, a, c, θ₁, θ₃]
    rw [add_zero, ← Complex.exp_add, ← Complex.exp_add, solidAngle_zero_expand T,
      solidAngle_two_expand T]
    congr 1
    push_cast
    ring
  have h3 : s * (b * c) + 0 = Complex.exp (Complex.I * (T.solidAngle 3 : ℂ)) := by
    dsimp only [s, b, c, θ₂, θ₃]
    rw [add_zero, ← Complex.exp_add, ← Complex.exp_add, solidAngle_zero_expand T,
      solidAngle_three_expand T]
    congr 1
    push_cast
    ring
  rw [mul_one, add_zero, h1, h2, h3]

/-- Cross-ratio translation of the squared edge-length differences to face perimeters (over `ℝ`):
`[(l₀₃ - l₁₂)², (l₀₂ - l₁₃)², (l₀₁ - l₂₃)², ∞] = [P₀, P₁, P₂, P₃]`. -/
theorem paperCrossRatioInf_sub_dist_sq_eq_facePerimeter (T : Affine.Simplex ℝ P 3) :
    paperCrossRatioInf
        ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2)
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2)
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2) =
      paperCrossRatio (T.facePerimeter 0) (T.facePerimeter 1)
        (T.facePerimeter 2) (T.facePerimeter 3) := by
  let a : ℝ := dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)
  let b : ℝ := dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)
  let c : ℝ := dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)
  rw [paperCrossRatioInf_sq_eq a b c,
    ← paperCrossRatio_affine (one_ne_zero : (1 : ℝ) ≠ 0) (T.facePerimeter 0)
      0 (a + b) (a + c) (b + c)]
  have hP0 : T.facePerimeter 0 = dist (T.points 1) (T.points 2) +
      dist (T.points 1) (T.points 3) + dist (T.points 2) (T.points 3) :=
    T.facePerimeter_eq_add (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP1 : T.facePerimeter 1 = dist (T.points 0) (T.points 2) +
      dist (T.points 0) (T.points 3) + dist (T.points 2) (T.points 3) :=
    T.facePerimeter_eq_add (i := 1) (j := 0) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP2 : T.facePerimeter 2 = dist (T.points 0) (T.points 1) +
      dist (T.points 0) (T.points 3) + dist (T.points 1) (T.points 3) :=
    T.facePerimeter_eq_add (i := 2) (j := 0) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP3 : T.facePerimeter 3 = dist (T.points 0) (T.points 1) +
      dist (T.points 0) (T.points 2) + dist (T.points 1) (T.points 2) :=
    T.facePerimeter_eq_add (i := 3) (j := 0) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 : 1 * 0 + T.facePerimeter 0 = T.facePerimeter 0 := by ring
  have h1 : 1 * (a + b) + T.facePerimeter 0 = T.facePerimeter 1 := by
    dsimp only [a, b]; rw [hP0, hP1]; ring
  have h2 : 1 * (a + c) + T.facePerimeter 0 = T.facePerimeter 2 := by
    dsimp only [a, c]; rw [hP0, hP2]; ring
  have h3 : 1 * (b + c) + T.facePerimeter 0 = T.facePerimeter 3 := by
    dsimp only [b, c]; rw [hP0, hP3]; ring
  rw [h0, h1, h2, h3]

/-- Complex-cast version of `paperCrossRatioInf_sub_dist_sq_eq_facePerimeter`:
`[((l₀₃ - l₁₂)² : ℂ), ((l₀₂ - l₁₃)² : ℂ), ((l₀₁ - l₂₃)² : ℂ), ∞] = [P₀, P₁, P₂, P₃]`. -/
theorem paperCrossRatioInf_sub_dist_sq_eq_facePerimeter_complex (T : Affine.Simplex ℝ P 3) :
    paperCrossRatioInf
        (((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 : ℝ) : ℂ)
        (((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 : ℝ) : ℂ)
        (((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 : ℝ) : ℂ) =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) (T.facePerimeter 3 : ℂ) := by
  have h := paperCrossRatioInf_sub_dist_sq_eq_facePerimeter T
  rw [paperCrossRatioInf_def, paperCrossRatio_def] at h ⊢
  exact_mod_cast h

/-- **Rudenko's cross-ratio identity** (`FormulaCrossRatios`):
`[exp(i Ω₀), exp(i Ω₁), exp(i Ω₂), exp(i Ω₃)] = [P₀, P₁, P₂, P₃]`. -/
theorem formulaCrossRatios (T : Affine.Simplex ℝ P 3) :
    paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 3 : ℂ))) =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) (T.facePerimeter 3 : ℂ) := by
  rw [paperCrossRatio_eq_neg_field_crossRatio, paperCrossRatio_eq_neg_field_crossRatio,
    T.crossRatio_exp_I_mul_solidAngle_eq_crossRatio_facePerimeter 2 0 1 3]

/-- **Equivalence between Wolstenholme's and Rudenko's cross-ratio identities**:
`[cos(α₀₃ - α₁₂), cos(α₀₂ - α₁₃), cos(α₀₁ - α₂₃), ∞] =`
`[(l₀₃ - l₁₂)², (l₀₂ - l₁₃)², (l₀₁ - l₂₃)², ∞]` holds if and only if
`[exp(i Ω₀), exp(i Ω₁), exp(i Ω₂), exp(i Ω₃)] = [P₀, P₁, P₂, P₃]`. -/
theorem formulaCrossRatiosW_iff_formulaCrossRatios (T : Affine.Simplex ℝ P 3) :
    (paperCrossRatioInf
        (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2))
        (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3))
        (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3)) =
      paperCrossRatioInf
        ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2)
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2)
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2)) ↔
      (paperCrossRatio
          (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
          (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
          (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
          (Complex.exp (Complex.I * (T.solidAngle 3 : ℂ))) =
        paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
          (T.facePerimeter 2 : ℂ) (T.facePerimeter 3 : ℂ)) := by
  rw [← Complex.ofReal_inj]
  have hlhs :
      ((paperCrossRatioInf
          (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2))
          (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3))
          (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3)) : ℝ) : ℂ) =
        paperCrossRatioInf
          (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2) : ℂ)
          (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3) : ℂ)
          (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3) : ℂ) := by
    rw [paperCrossRatioInf_def, paperCrossRatioInf_def]
    push_cast
    rfl
  have hrhs :
      ((paperCrossRatioInf
          ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2)
          ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2)
          ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2) : ℝ) : ℂ) =
        paperCrossRatioInf
          (((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2 : ℝ) : ℂ)
          (((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2 : ℝ) : ℂ)
          (((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2 : ℝ) : ℂ) := by
    rw [paperCrossRatioInf_def, paperCrossRatioInf_def]
    push_cast
    rfl
  rw [hlhs, hrhs, paperCrossRatioInf_cos_sub_eq_exp_solidAngle,
    paperCrossRatioInf_sub_dist_sq_eq_facePerimeter_complex]

/-- **Wolstenholme's cross-ratio identity** (`FormulaCrossRatiosW`), deduced from
`formulaCrossRatios` via `formulaCrossRatiosW_iff_formulaCrossRatios`. -/
theorem formulaCrossRatiosW (T : Affine.Simplex ℝ P 3) :
    paperCrossRatioInf
        (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2))
        (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3))
        (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3)) =
      paperCrossRatioInf
        ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2)
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2)
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2) :=
  (formulaCrossRatiosW_iff_formulaCrossRatios T).mpr (formulaCrossRatios T)

/-- Independent derivation of `formulaCrossRatiosW` directly from Wolstenholme's minus-pair
cosine difference identity (`Affine.Simplex.cos_edgeDihedralAngle_sub_eq`) and affine
collinearity. -/
theorem formulaCrossRatiosW_of_wolstenholme (T : Affine.Simplex ℝ P 3) :
    paperCrossRatioInf
        (Real.cos (T.edgeDihedralAngle 0 3 - T.edgeDihedralAngle 1 2))
        (Real.cos (T.edgeDihedralAngle 0 2 - T.edgeDihedralAngle 1 3))
        (Real.cos (T.edgeDihedralAngle 0 1 - T.edgeDihedralAngle 2 3)) =
      paperCrossRatioInf
        ((dist (T.points 0) (T.points 3) - dist (T.points 1) (T.points 2)) ^ 2)
        ((dist (T.points 0) (T.points 2) - dist (T.points 1) (T.points 3)) ^ 2)
        ((dist (T.points 0) (T.points 1) - dist (T.points 2) (T.points 3)) ^ 2) := by
  have hu : T.wolstenholmeScale ≠ 0 := T.wolstenholmeScale_pos.ne'
  let c : ℝ := -(2 / T.wolstenholmeScale)
  have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero hu)
  let lam : ℝ := T.wolstenholmeShift - T.wolstenholmeScale / 2
  have hpair :
      ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        Real.cos (T.edgeDihedralAngle i j - T.edgeDihedralAngle k l) =
          c * ((dist (T.points i) (T.points j) - dist (T.points k) (T.points l)) ^ 2 + lam) := by
    intro i j k l hij hik hil hjk hjl hkl
    have hw := T.cos_edgeDihedralAngle_sub_eq hij hik hil hjk hjl hkl
    dsimp [c, lam]
    field_simp [hu]
    linarith
  exact paperCrossRatioInf_of_collinear hc
    (hpair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- **Rudenko's general Möbius cross-ratio identity**: for any real parameter `w`, the
Euler–Oosterhout Möbius image `z` of `w` satisfies
`[exp(i Ω₀), exp(i Ω₁), exp(i Ω₂), z] = [P₀, P₁, P₂, w]`. -/
theorem rudenko_mobius_crossRatio (T : Affine.Simplex ℝ P 3) (w : ℝ) :
    let z : ℂ :=
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)) * (w : ℂ)) /
      ((T.facePerimeterProd : ℂ) +
        (-(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)) * (w : ℂ))
    paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        z =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) (w : ℂ) := by
  intro z
  let α : ℂ := -(T.eulerOosterhoutDenom : ℂ) + 12 * Complex.I * (T.volume : ℂ)
  let β : ℂ := (T.facePerimeterProd : ℂ)
  let γ : ℂ := -(T.eulerOosterhoutDenom : ℂ) - 12 * Complex.I * (T.volume : ℂ)
  let δ : ℂ := (T.facePerimeterProd : ℂ)
  have hdet : α * δ - β * γ ≠ 0 := by
    rw [show α * δ - β * γ = 24 * Complex.I * (T.volume : ℂ) * (T.facePerimeterProd : ℂ) by
      dsimp [α, β, γ, δ]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr T.volume_pos.ne'))
      (Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne')
  have hden (x : ℝ) : γ * (x : ℂ) + δ ≠ 0 := by
    rw [add_comm]; exact T.eulerOosterhout_moebius_denom_ne_zero x
  have hval (m : Fin 4) :
      Complex.exp (Complex.I * (T.solidAngle m : ℂ)) =
        (α * (T.facePerimeter m : ℂ) + β) / (γ * (T.facePerimeter m : ℂ) + δ) := by
    rw [T.exp_I_mul_solidAngle_eq m]; simp [α, β, γ, δ, add_comm]
  have hz : z = (α * (w : ℂ) + β) / (γ * (w : ℂ) + δ) := by simp [z, α, β, γ, δ, add_comm]
  rw [hval 0, hval 1, hval 2, hz]
  exact paperCrossRatio_moebius hdet (hden (T.facePerimeter 0)) (hden (T.facePerimeter 1))
    (hden (T.facePerimeter 2)) (hden w)

/-- **Rudenko's pointed cross-ratio identity**:
`[exp(i Ω₀), exp(i Ω₁), exp(i Ω₂), 1] = [P₀, P₁, P₂, 0]`. -/
theorem formulaCrossRatiosOne (T : Affine.Simplex ℝ P 3) :
    paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        1 =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) 0 := by
  rw [paperCrossRatio_eq_neg_field_crossRatio, paperCrossRatio_eq_neg_field_crossRatio,
    T.crossRatio_exp_I_mul_solidAngle_one_eq_crossRatio_facePerimeter_zero 2 0 1]

/-- Deduction of `formulaCrossRatiosOne` at `w = 0` from `rudenko_mobius_crossRatio`. -/
theorem formulaCrossRatiosOne_of_rudenko_mobius (T : Affine.Simplex ℝ P 3) :
    paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        1 =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) 0 := by
  have hQ : (T.facePerimeterProd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.facePerimeterProd_pos.ne'
  simpa [div_self hQ] using rudenko_mobius_crossRatio T 0

private lemma homothetyEquiv_vsub (p₀ : P) {c : ℝ} (hc : c ≠ 0) (x y : P) :
    AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) x -ᵥ
        AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) y =
      c • (x -ᵥ y) := by
  have h1 :
      AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) x =
        AffineMap.homothety p₀ c x := by
    simp [AffineEquiv.coe_homothetyUnitsMulHom_apply]
  have h2 :
      AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) y =
        AffineMap.homothety p₀ c y := by
    simp [AffineEquiv.coe_homothetyUnitsMulHom_apply]
  rw [h1, h2]
  simp only [AffineMap.homothety_apply, vadd_vsub_vadd_cancel_right, ← smul_sub,
    vsub_sub_vsub_cancel_right]

private lemma dist_homothetyEquiv (p₀ : P) {c : ℝ} (hc : c ≠ 0) (x y : P) :
    dist (AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) x)
        (AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc) y) =
      |c| * dist x y := by
  rw [dist_eq_norm_vsub V, homothetyEquiv_vsub, norm_smul, Real.norm_eq_abs,
    ← dist_eq_norm_vsub V]

private lemma barycentricGrad_homothety {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (p₀ : P) {c : ℝ} (hc : c ≠ 0) (i : Fin (n + 1)) :
    let f := AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc)
    (s.map f.toAffineMap f.injective).barycentricGrad i = c⁻¹ • s.barycentricGrad i := by
  intro f
  let s' := s.map f.toAffineMap f.injective
  refine (s'.barycentricGrad_eq_of_inner_vsub i ?_ ?_).symm
  · have hmem := s.barycentricGrad_mem_vectorSpan i
    rw [← Affine.Simplex.span_edgeVecs_eq_vectorSpan] at hmem
    have hinv : c⁻¹ • s.barycentricGrad i ∈
        Submodule.span ℝ (Set.range (fun j : Fin n ↦ s'.points j.succ -ᵥ s'.points 0)) := by
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
        (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) hmem
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hvec : s.points j.succ -ᵥ s.points 0 = c⁻¹ • (s'.points j.succ -ᵥ s'.points 0) := by
        change s.points j.succ -ᵥ s.points 0 =
          c⁻¹ • (f (s.points j.succ) -ᵥ f (s.points 0))
        rw [homothetyEquiv_vsub p₀ hc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [Affine.Simplex.span_edgeVecs_eq_vectorSpan] at hinv
  · intro j k
    change ⟪c⁻¹ • s.barycentricGrad i, f (s.points j) -ᵥ f (s.points k)⟫ = _
    rw [homothetyEquiv_vsub p₀ hc, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul, s.inner_barycentricGrad_vsub_points]

private lemma dihedralAngle_homothety {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n)
    (p₀ : P) {c : ℝ} (hc : c ≠ 0) (k l : Fin (n + 1)) :
    let f := AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc)
    (s.map f.toAffineMap f.injective).dihedralAngle k l = s.dihedralAngle k l := by
  intro f
  rw [Affine.Simplex.dihedralAngle_def, Affine.Simplex.dihedralAngle_def,
    barycentricGrad_homothety s p₀ hc k, barycentricGrad_homothety s p₀ hc l, ← smul_neg]
  exact InnerProductGeometry.angle_smul_smul (inv_ne_zero hc) _ _

private lemma solidAngle_homothety (T : Affine.Simplex ℝ P 3) (p₀ : P) {c : ℝ} (hc : c ≠ 0)
    (i : Fin 4) :
    let f := AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc)
    (T.map f.toAffineMap f.injective).solidAngle i = T.solidAngle i := by
  simp only [Affine.Simplex.solidAngle_def, Affine.Simplex.vertexDihedralSum_def,
    Affine.Simplex.edgeDihedralAngle_def, dihedralAngle_homothety T p₀ hc]

private lemma facePerimeter_homothety (T : Affine.Simplex ℝ P 3) (p₀ : P) {c : ℝ} (hc : c ≠ 0)
    (i : Fin 4) :
    let f := AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc)
    (T.map f.toAffineMap f.injective).facePerimeter i = |c| * T.facePerimeter i := by
  intro f
  rw [Affine.Simplex.facePerimeter_def, Affine.Simplex.facePerimeter_def]
  have hdist : ∀ j k : Fin 4,
      dist ((T.map f.toAffineMap f.injective).points j)
          ((T.map f.toAffineMap f.injective).points k) =
        |c| * dist (T.points j) (T.points k) := by
    intro j k
    change dist (f (T.points j)) (f (T.points k)) = |c| * dist (T.points j) (T.points k)
    exact dist_homothetyEquiv p₀ hc (T.points j) (T.points k)
  simp_rw [hdist, ← Finset.mul_sum]
  ring

/-- **Homothety invariance of `(1)`**: scaling a tetrahedron by `c ≠ 0` around `p₀` (in
particular, `x ↦ c • x` when `P = V` and `p₀ = 0`) preserves every solid angle `Ω_m` and scales
every face perimeter `P_m` by `|c|`, leaving both cross-ratios `[exp(i Ω₀), ..., exp(i Ω₃)]` and
`[P₀, P₁, P₂, P₃]` unchanged. -/
theorem formulaCrossRatios_smul (T : Affine.Simplex ℝ P 3) (p₀ : P) {c : ℝ} (hc : c ≠ 0) :
    let f := AffineEquiv.homothetyUnitsMulHom p₀ (Units.mk0 c hc)
    let T' := T.map f.toAffineMap f.injective
    paperCrossRatio
        (Complex.exp (Complex.I * (T'.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T'.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T'.solidAngle 2 : ℂ)))
        (Complex.exp (Complex.I * (T'.solidAngle 3 : ℂ))) =
      paperCrossRatio
        (Complex.exp (Complex.I * (T.solidAngle 0 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 1 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 2 : ℂ)))
        (Complex.exp (Complex.I * (T.solidAngle 3 : ℂ))) ∧
    paperCrossRatio (T'.facePerimeter 0 : ℂ) (T'.facePerimeter 1 : ℂ)
        (T'.facePerimeter 2 : ℂ) (T'.facePerimeter 3 : ℂ) =
      paperCrossRatio (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
        (T.facePerimeter 2 : ℂ) (T.facePerimeter 3 : ℂ) := by
  intro f T'
  have hs : ∀ i : Fin 4, T'.solidAngle i = T.solidAngle i := fun i ↦
    solidAngle_homothety T p₀ hc i
  have hp : ∀ i : Fin 4, T'.facePerimeter i = |c| * T.facePerimeter i := fun i ↦
    facePerimeter_homothety T p₀ hc i
  constructor
  · rw [hs 0, hs 1, hs 2, hs 3]
  · rw [hp 0, hp 1, hp 2, hp 3]
    simp only [Complex.ofReal_mul]
    have hα : ((|c| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hc)
    simpa using paperCrossRatio_affine hα (0 : ℂ)
      (T.facePerimeter 0 : ℂ) (T.facePerimeter 1 : ℂ)
      (T.facePerimeter 2 : ℂ) (T.facePerimeter 3 : ℂ)

end TetrahedralCrossRatios

end Papers.arxiv_2401_13188

end
