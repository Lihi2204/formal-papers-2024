module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space", arXiv:2403.06721,
   https://arxiv.org/abs/2403.06721, DOI: https://doi.org/10.7546/CRABS.2024.02.01. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06721.SurfaceReconstruction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


/-!
# Fundamental Theorem for Timelike Surfaces of First Type in Minkowski 4-Space

Formalization of Case I ($\mu_1 \neq 0$ and $\mu_2 \neq 0$) for timelike surfaces in the
four-dimensional Minkowski space $\mathbb{R}^4_1$, proved under standard Lean axioms:

1. Definition of timelike surfaces of first type (`IsFirstTypeTimelikeSurface`), the
   algebraically determined normal connection coefficients `firstTypeBeta1` and
   `firstTypeBeta2`, and the four compatibility equations `FirstTypeConds`.
2. Proof that for a first-type surface, `invBeta1` and `invBeta2` equal `firstTypeBeta1` and
   `firstTypeBeta2` (`firstType_beta_eq_of_geomFrame`), that `IntegrabilityConds6` is
   algebraically equivalent to `FirstTypeConds` (`integrabilityConds6_iff_firstTypeConds`), and
   that every first-type surface satisfies `FirstTypeConds` (`firstTypeConds_of_geomFrame`).
3. The Fundamental Bonnet-type theorem for timelike surfaces of first type
   (`fundamental_theorem_firstType`), together with ball uniqueness
   (`fundamental_theorem_firstType_unique`) and affine Lorentz rigidity
   (`fundamental_theorem_firstType_rigid`).
4. A concrete smooth non-minimal, non-parallel-mean-curvature intended-domain witness
   (`firstType_intended_domain_witness`) inhabiting every hypothesis of the fundamental theorem.

## Main declarations

- `Papers.arxiv_2403_06721.IsFirstTypeTimelikeSurface`,
  `Papers.arxiv_2403_06721.isFirstTypeTimelikeSurface_def`,
  `Papers.arxiv_2403_06721.firstTypeBeta1`,
  `Papers.arxiv_2403_06721.firstTypeBeta2`,
  `Papers.arxiv_2403_06721.FirstTypeConds`.
- `Papers.arxiv_2403_06721.firstType_beta_eq_of_geomFrame`,
  `Papers.arxiv_2403_06721.integrabilityConds6_iff_firstTypeConds`,
  `Papers.arxiv_2403_06721.firstTypeConds_of_geomFrame`.
- `Papers.arxiv_2403_06721.fundamental_theorem_firstType_unique`,
  `Papers.arxiv_2403_06721.fundamental_theorem_firstType_rigid`,
  `Papers.arxiv_2403_06721.fundamental_theorem_firstType`.
- `Papers.arxiv_2403_06721.firstType_intended_domain_witness`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 3, Case I
  ($\mu_1 \neq 0$ and $\mu_2 \neq 0$), Theorem `\ref{Th:FundTh6f}` (Theorem 3.2).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Definitions for Timelike Surfaces of First Type -/

section FirstTypeDefs

/-- A smooth non-minimal timelike surface `(D, z)` in `ℝ⁴₁` parametrized by isotropic parameters
with conformal factor `f` and geometric frame `(n₁, n₂)` (`H = ‖H‖ • n₁ ≠ 0`) is of first type if
both normal curvature invariants `μ₁` and `μ₂` are nonvanishing throughout `D`. -/
def IsFirstTypeTimelikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) : Prop :=
  IsIsotropicTimelikeParam D z f ∧
  IsGeomFrame D z f n₁ n₂ ∧
  ∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p ≠ 0

/-- Definitional unfolding of `IsFirstTypeTimelikeSurface`. -/
theorem isFirstTypeTimelikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) :
    IsFirstTypeTimelikeSurface D z f n₁ n₂ =
      (IsIsotropicTimelikeParam D z f ∧
        IsGeomFrame D z f n₁ n₂ ∧
        ∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p ≠ 0) :=
  rfl

/-- Normal connection coefficient `β₁` determined algebraically from `(f, ν, λ₂, μ₂)` for a
timelike surface of first type. -/
noncomputable def firstTypeBeta1 (f ν lam₂ μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) / (f p * μ₂ p)

/-- Definitional unfolding of `firstTypeBeta1`. -/
theorem firstTypeBeta1_def (f ν lam₂ μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    firstTypeBeta1 f ν lam₂ μ₂ p =
      (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) / (f p * μ₂ p) :=
  rfl

/-- Normal connection coefficient `β₂` determined algebraically from `(f, ν, λ₁, μ₁)` for a
timelike surface of first type. -/
noncomputable def firstTypeBeta2 (f ν lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) / (f p * μ₁ p)

/-- Definitional unfolding of `firstTypeBeta2`. -/
theorem firstTypeBeta2_def (f ν lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    firstTypeBeta2 f ν lam₁ μ₁ p =
      (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) / (f p * μ₁ p) :=
  rfl

/-- The four compatibility differential equations characterizing six smooth functions
`(f, ν, λ₁, λ₂, μ₁, μ₂)` with `f > 0` and `μ₁ μ₂ ≠ 0` that arise from a timelike surface of
first type in `ℝ⁴₁`. -/
def FirstTypeConds (f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  (du (fun q ↦ lam₂ q ^ 2 + μ₂ q ^ 2) p +
      du (fun q ↦ Real.log (f q ^ 4)) p * (lam₂ p ^ 2 + μ₂ p ^ 2) +
      2 * lam₂ p * dv ν p +
      (2 * ν p * μ₂ p / μ₁ p) *
        (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) = 0) ∧
  (dv (fun q ↦ lam₁ q ^ 2 + μ₁ q ^ 2) p +
      dv (fun q ↦ Real.log (f q ^ 4)) p * (lam₁ p ^ 2 + μ₁ p ^ 2) +
      2 * lam₁ p * du ν p +
      (2 * ν p * μ₁ p / μ₂ p) *
        (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) = 0) ∧
  ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 +
      lam₁ p * lam₂ p + μ₁ p * μ₂ p - ν p ^ 2 = 0) ∧
  ((μ₁ p * lam₂ p - μ₂ p * lam₁ p) *
      (f p ^ 2 * μ₁ p * μ₂ p - du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
      du (du ν) p * μ₂ p - dv (dv ν) p * μ₁ p +
      du (dv lam₁) p * μ₂ p - du (dv lam₂) p * μ₁ p +
      μ₂ p * du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p -
      μ₁ p * dv lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p -
      (μ₂ p * du μ₁ p / μ₁ p) *
        (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) +
      (μ₁ p * dv μ₂ p / μ₂ p) *
        (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) = 0)

/-- Definitional unfolding of `FirstTypeConds`. -/
theorem firstTypeConds_def (f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    FirstTypeConds f ν lam₁ lam₂ μ₁ μ₂ p =
      ((du (fun q ↦ lam₂ q ^ 2 + μ₂ q ^ 2) p +
          du (fun q ↦ Real.log (f q ^ 4)) p * (lam₂ p ^ 2 + μ₂ p ^ 2) +
          2 * lam₂ p * dv ν p +
          (2 * ν p * μ₂ p / μ₁ p) *
            (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) = 0) ∧
        (dv (fun q ↦ lam₁ q ^ 2 + μ₁ q ^ 2) p +
          dv (fun q ↦ Real.log (f q ^ 4)) p * (lam₁ p ^ 2 + μ₁ p ^ 2) +
          2 * lam₁ p * du ν p +
          (2 * ν p * μ₁ p / μ₂ p) *
            (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) = 0) ∧
        ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 +
          lam₁ p * lam₂ p + μ₁ p * μ₂ p - ν p ^ 2 = 0) ∧
        ((μ₁ p * lam₂ p - μ₂ p * lam₁ p) *
          (f p ^ 2 * μ₁ p * μ₂ p - du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          du (du ν) p * μ₂ p - dv (dv ν) p * μ₁ p +
          du (dv lam₁) p * μ₂ p - du (dv lam₂) p * μ₁ p +
          μ₂ p * du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p -
          μ₁ p * dv lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p -
          (μ₂ p * du μ₁ p / μ₁ p) *
            (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) +
          (μ₁ p * dv μ₂ p / μ₂ p) *
            (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) = 0)) :=
  rfl

end FirstTypeDefs

/-! ### 2. Algebraic Equivalence and Necessity -/

section FirstTypeEquiv

private lemma contDiffOn_firstTypeBeta1 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₂ μ₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₂ : ContDiffOn ℝ (⊤ : ℕ∞) μ₂ D) (hμ₂_ne : ∀ p ∈ D, μ₂ p ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (firstTypeBeta1 f ν lam₂ μ₂) D := by
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D :=
    contDiffOn_log_sq hf hfne
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q ↦ du lam₂ q + dv ν q + lam₂ q * du (fun r ↦ Real.log (f r ^ 2)) q) D :=
    ((ContDiffOn.du (n := ⊤) hD hlam₂).add (ContDiffOn.dv (n := ⊤) hD hν)).add
      (hlam₂.mul (ContDiffOn.du (n := ⊤) hD hlog))
  exact hnum.div (hf.mul hμ₂) fun p hp ↦ mul_ne_zero (hfne p hp) (hμ₂_ne p hp)

private lemma contDiffOn_firstTypeBeta2 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ μ₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hμ₁_ne : ∀ p ∈ D, μ₁ p ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (firstTypeBeta2 f ν lam₁ μ₁) D := by
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D :=
    contDiffOn_log_sq hf hfne
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q ↦ du ν q + dv lam₁ q + lam₁ q * dv (fun r ↦ Real.log (f r ^ 2)) q) D :=
    ((ContDiffOn.du (n := ⊤) hD hν).add (ContDiffOn.dv (n := ⊤) hD hlam₁)).add
      (hlam₁.mul (ContDiffOn.dv (n := ⊤) hD hlog))
  exact hnum.div (hf.mul hμ₁) fun p hp ↦ mul_ne_zero (hfne p hp) (hμ₁_ne p hp)

/-- For a timelike surface of first type on an open domain `D`, the normal connection
invariants `β₁` and `β₂` are uniquely determined by `(f, ν, λ₁, λ₂, μ₁, μ₂)` via
`firstTypeBeta1` and `firstTypeBeta2`. -/
theorem firstType_beta_eq_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hft : IsFirstTypeTimelikeSurface D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    invBeta1 f n₁ n₂ p =
      firstTypeBeta1 f (invNu z f n₁) (invLambda2 z f n₁) (invMu2 z f n₂) p ∧
    invBeta2 f n₁ n₂ p =
      firstTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) p := by
  rcases hft with ⟨hiso, hfr, hμne⟩
  have h6 := integrabilityConds6_of_geomFrame hD hiso hfr.1 hp
  rw [integrabilityConds6_def] at h6
  rcases h6 with ⟨heq1, heq2, _, _, _, _⟩
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfp : DifferentiableAt ℝ f p :=
    (hiso.2.1.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  obtain ⟨hμ₁ne, hμ₂ne⟩ := hμne p hp
  rw [firstTypeBeta1_def, firstTypeBeta2_def, du_log_sq hfp hfne, dv_log_sq hfp hfne]
  rw [invGamma1_def] at heq1
  rw [invGamma2_def] at heq2
  constructor
  · field_simp [hfne, hμ₂ne] at heq1 ⊢
    linarith
  · field_simp [hfne, hμ₁ne] at heq2 ⊢
    linarith

/-- On an open set `D`, for smooth functions `(f, ν, λ₁, λ₂, μ₁, μ₂)` with `f > 0` and
`μ₁ μ₂ ≠ 0`, the six Gauss--Codazzi--Ricci integrability equations evaluated at
`(firstTypeBeta1, firstTypeBeta2)` are equivalent to the four first-type compatibility
equations `FirstTypeConds`. -/
theorem integrabilityConds6_iff_firstTypeConds {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ q ∈ D, 0 < f q)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D)
    (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hμ₂ : ContDiffOn ℝ (⊤ : ℕ∞) μ₂ D)
    (hμ_ne : ∀ q ∈ D, μ₁ q * μ₂ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    IntegrabilityConds6 f ν lam₁ lam₂ μ₁ μ₂
      (firstTypeBeta1 f ν lam₂ μ₂) (firstTypeBeta2 f ν lam₁ μ₁) p ↔
      FirstTypeConds f ν lam₁ lam₂ μ₁ μ₂ p := by
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hμ₁ne : ∀ q ∈ D, μ₁ q ≠ 0 := fun q hq ↦ (mul_ne_zero_iff.mp (hμ_ne q hq)).1
  have hμ₂ne : ∀ q ∈ D, μ₂ q ≠ 0 := fun q hq ↦ (mul_ne_zero_iff.mp (hμ_ne q hq)).2
  have diffAt : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g D → DifferentiableAt ℝ g p :=
    fun hg ↦ (hg.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hfp : DifferentiableAt ℝ f p := diffAt hf
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D :=
    contDiffOn_log_sq hf hfne
  let β₁ := firstTypeBeta1 f ν lam₂ μ₂
  let β₂ := firstTypeBeta2 f ν lam₁ μ₁
  have hβ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) β₁ D :=
    contDiffOn_firstTypeBeta1 hD hf hf_pos hν hlam₂ hμ₂ hμ₂ne
  have hβ₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) β₂ D :=
    contDiffOn_firstTypeBeta2 hD hf hf_pos hν hlam₁ hμ₁ hμ₁ne
  have heq1 : du lam₂ p / f p + dv ν p / f p + 2 * invGamma1 f p * lam₂ p - μ₂ p * β₁ p = 0 := by
    dsimp only [β₁]
    rw [invGamma1_def, firstTypeBeta1_def, du_log_sq hfp (hfne p hp)]
    field_simp [hfne p hp, hμ₂ne p hp]
    ring
  have heq2 : du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p - μ₁ p * β₂ p = 0 := by
    dsimp only [β₂]
    rw [invGamma2_def, firstTypeBeta2_def, dv_log_sq hfp (hfne p hp)]
    field_simp [hfne p hp, hμ₁ne p hp]
    ring
  have hscale3 :
      du (fun q ↦ lam₂ q ^ 2 + μ₂ q ^ 2) p +
        du (fun q ↦ Real.log (f q ^ 4)) p * (lam₂ p ^ 2 + μ₂ p ^ 2) +
        2 * lam₂ p * dv ν p +
        (2 * ν p * μ₂ p / μ₁ p) *
          (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) =
      2 * f p * μ₂ p *
        (du μ₂ p / f p + 2 * invGamma1 f p * μ₂ p + ν p * β₂ p + lam₂ p * β₁ p) := by
    have hdu_sq : du (fun q ↦ lam₂ q ^ 2 + μ₂ q ^ 2) p =
        2 * lam₂ p * du lam₂ p + 2 * μ₂ p * du μ₂ p := by
      rw [du_add ((diffAt hlam₂).fun_pow 2) ((diffAt hμ₂).fun_pow 2),
        du_pow (diffAt hlam₂) 2, du_pow (diffAt hμ₂) 2]
      norm_num
    dsimp only [β₁, β₂]
    rw [hdu_sq, du_log_pow4 hfp (hfne p hp), invGamma1_def, firstTypeBeta1_def,
      firstTypeBeta2_def, du_log_sq hfp (hfne p hp), dv_log_sq hfp (hfne p hp)]
    field_simp [hfne p hp, hμ₁ne p hp, hμ₂ne p hp]
    ring
  have hscale4 :
      dv (fun q ↦ lam₁ q ^ 2 + μ₁ q ^ 2) p +
        dv (fun q ↦ Real.log (f q ^ 4)) p * (lam₁ p ^ 2 + μ₁ p ^ 2) +
        2 * lam₁ p * du ν p +
        (2 * ν p * μ₁ p / μ₂ p) *
          (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) =
      2 * f p * μ₁ p *
        (dv μ₁ p / f p + 2 * invGamma2 f p * μ₁ p + ν p * β₁ p + lam₁ p * β₂ p) := by
    have hdv_sq : dv (fun q ↦ lam₁ q ^ 2 + μ₁ q ^ 2) p =
        2 * lam₁ p * dv lam₁ p + 2 * μ₁ p * dv μ₁ p := by
      rw [dv_add ((diffAt hlam₁).fun_pow 2) ((diffAt hμ₁).fun_pow 2),
        dv_pow (diffAt hlam₁) 2, dv_pow (diffAt hμ₁) 2]
      norm_num
    dsimp only [β₁, β₂]
    rw [hdv_sq, dv_log_pow4 hfp (hfne p hp), invGamma2_def, firstTypeBeta1_def,
      firstTypeBeta2_def, du_log_sq hfp (hfne p hp), dv_log_sq hfp (hfne p hp)]
    field_simp [hfne p hp, hμ₁ne p hp, hμ₂ne p hp]
    ring
  have hEq5 :
      du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
        2 * invGamma1 f p * invGamma2 f p - ν p ^ 2 + lam₁ p * lam₂ p + μ₁ p * μ₂ p =
      (2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 +
        lam₁ p * lam₂ p + μ₁ p * μ₂ p - ν p ^ 2 := by
    rw [invGamma_second_deriv_eq hD (hf.of_le (by simp)) hp (hfne p hp)]
    ring
  have hscale6 :
      (μ₁ p * lam₂ p - μ₂ p * lam₁ p) *
          (f p ^ 2 * μ₁ p * μ₂ p - du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
        du (du ν) p * μ₂ p - dv (dv ν) p * μ₁ p +
        du (dv lam₁) p * μ₂ p - du (dv lam₂) p * μ₁ p +
        μ₂ p * du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p -
        μ₁ p * dv lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p -
        (μ₂ p * du μ₁ p / μ₁ p) *
          (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) +
        (μ₁ p * dv μ₂ p / μ₂ p) *
          (du lam₂ p + dv ν p + lam₂ p * du (fun q ↦ Real.log (f q ^ 2)) p) =
      f p ^ 2 * μ₁ p * μ₂ p *
        (du β₂ p / f p - dv β₁ p / f p + μ₁ p * lam₂ p - lam₁ p * μ₂ p +
          invGamma1 f p * β₂ p - invGamma2 f p * β₁ p) := by
    let L : ℝ × ℝ → ℝ := fun q ↦ Real.log (f q ^ 2)
    let P₁ : ℝ × ℝ → ℝ := fun q ↦ du lam₂ q + dv ν q + lam₂ q * du L q
    let P₂ : ℝ × ℝ → ℝ := fun q ↦ du ν q + dv lam₁ q + lam₁ q * dv L q
    have hdu_fβ₂ : du (fun q ↦ f q * β₂ q) p = (du P₂ p * μ₁ p - P₂ p * du μ₁ p) / μ₁ p ^ 2 := by
      have hev : (fun q ↦ f q * β₂ q) =ᶠ[𝓝 p] fun q ↦ P₂ q / μ₁ q := by
        filter_upwards [hD.mem_nhds hp] with q hq
        dsimp only [β₂, P₂, L]
        rw [firstTypeBeta2_def]
        field_simp [hfne q hq, hμ₁ne q hq]
      have hP₂_diff : DifferentiableAt ℝ P₂ p :=
        ((diffAt (ContDiffOn.du (n := ⊤) hD hν)).fun_add
          (diffAt (ContDiffOn.dv (n := ⊤) hD hlam₁))).fun_add
          ((diffAt hlam₁).fun_mul (diffAt (ContDiffOn.dv (n := ⊤) hD hlog_sm)))
      exact (du_congr_of_eventuallyEq hev).trans (du_div hP₂_diff (diffAt hμ₁) (hμ₁ne p hp))
    have hdv_fβ₁ : dv (fun q ↦ f q * β₁ q) p = (dv P₁ p * μ₂ p - P₁ p * dv μ₂ p) / μ₂ p ^ 2 := by
      have hev : (fun q ↦ f q * β₁ q) =ᶠ[𝓝 p] fun q ↦ P₁ q / μ₂ q := by
        filter_upwards [hD.mem_nhds hp] with q hq
        dsimp only [β₁, P₁, L]
        rw [firstTypeBeta1_def]
        field_simp [hfne q hq, hμ₂ne q hq]
      have hP₁_diff : DifferentiableAt ℝ P₁ p :=
        ((diffAt (ContDiffOn.du (n := ⊤) hD hlam₂)).fun_add
          (diffAt (ContDiffOn.dv (n := ⊤) hD hν))).fun_add
          ((diffAt hlam₂).fun_mul (diffAt (ContDiffOn.du (n := ⊤) hD hlog_sm)))
      exact (dv_congr_of_eventuallyEq hev).trans (dv_div hP₁_diff (diffAt hμ₂) (hμ₂ne p hp))
    have hdu_P₂ : du P₂ p =
        du (du ν) p + du (dv lam₁) p + du lam₁ p * dv L p + lam₁ p * du (dv L) p := by
      have h1 := diffAt (ContDiffOn.du (n := ⊤) hD hν)
      have h2 := diffAt (ContDiffOn.dv (n := ⊤) hD hlam₁)
      have h3 := diffAt hlam₁
      have h4 := diffAt (ContDiffOn.dv (n := ⊤) hD hlog_sm)
      dsimp only [P₂]
      rw [du_add (h1.fun_add h2) (h3.fun_mul h4), du_add h1 h2, du_mul h3 h4]
      ring
    have hdv_P₁ : dv P₁ p =
        du (dv lam₂) p + dv (dv ν) p + dv lam₂ p * du L p + lam₂ p * du (dv L) p := by
      have h1 := diffAt (ContDiffOn.du (n := ⊤) hD hlam₂)
      have h2 := diffAt (ContDiffOn.dv (n := ⊤) hD hν)
      have h3 := diffAt hlam₂
      have h4 := diffAt (ContDiffOn.du (n := ⊤) hD hlog_sm)
      have hsch_lam₂ : dv (du lam₂) p = du (dv lam₂) p :=
        (du_dv_eq_dv_du hD hlam₂ (by simp) hp).symm
      have hsch_L : dv (du L) p = du (dv L) p :=
        (du_dv_eq_dv_du hD hlog_sm (by simp) hp).symm
      dsimp only [P₁]
      rw [dv_add (h1.fun_add h2) (h3.fun_mul h4), dv_add h1 h2, dv_mul h3 h4, hsch_lam₂, hsch_L]
      ring
    have h6_comb :
        du β₂ p / f p - dv β₁ p / f p + μ₁ p * lam₂ p - lam₁ p * μ₂ p +
          invGamma1 f p * β₂ p - invGamma2 f p * β₁ p =
        (du (fun q ↦ f q * β₂ q) p - dv (fun q ↦ f q * β₁ q) p) / f p ^ 2 +
          μ₁ p * lam₂ p - lam₁ p * μ₂ p := by
      rw [du_mul hfp (diffAt hβ₂_sm), dv_mul hfp (diffAt hβ₁_sm), invGamma1_def, invGamma2_def]
      field_simp [hfne p hp]
      ring
    rw [h6_comb, hdu_fβ₂, hdv_fβ₁, hdu_P₂, hdv_P₁]
    dsimp only [P₁, P₂, L]
    field_simp [hfne p hp, hμ₁ne p hp, hμ₂ne p hp]
    ring
  have hc3 : 2 * f p * μ₂ p ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hfne p hp)) (hμ₂ne p hp)
  have hc4 : 2 * f p * μ₁ p ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (hfne p hp)) (hμ₁ne p hp)
  have hc6 : f p ^ 2 * μ₁ p * μ₂ p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hfne p hp)) (hμ₁ne p hp)) (hμ₂ne p hp)
  rw [integrabilityConds6_def, firstTypeConds_def]
  constructor
  · rintro ⟨_, _, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hscale3, h3, mul_zero]
    · rw [hscale4, h4, mul_zero]
    · rwa [← hEq5]
    · rw [hscale6, h6, mul_zero]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨heq1, heq2, ?_, ?_, ?_, ?_⟩
    · rw [hscale3] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc3
    · rw [hscale4] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc4
    · rwa [hEq5]
    · rw [hscale6] at h4
      exact (mul_eq_zero.mp h4).resolve_left hc6

/-- Every smooth timelike surface of first type on an open domain `D` satisfies the four
first-type compatibility conditions `FirstTypeConds` at every point of `D`. -/
theorem firstTypeConds_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hft : IsFirstTypeTimelikeSurface D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    FirstTypeConds f (invNu z f n₁) (invLambda1 z f n₁) (invLambda2 z f n₁)
      (invMu1 z f n₂) (invMu2 z f n₂) p := by
  have hft' := hft
  rcases hft with ⟨hiso, hfr, hμne⟩
  obtain ⟨hν, hlam₁, hμ₁, hlam₂, hμ₂, _, _, _, _⟩ := contDiffOn_invariants hD hiso hfr.1
  have h6 := integrabilityConds6_of_geomFrame hD hiso hfr.1 hp
  have hev1 : invBeta1 f n₁ n₂ =ᶠ[𝓝 p]
      firstTypeBeta1 f (invNu z f n₁) (invLambda2 z f n₁) (invMu2 z f n₂) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦
      (firstType_beta_eq_of_geomFrame hD hft' hq).1
  have hev2 : invBeta2 f n₁ n₂ =ᶠ[𝓝 p]
      firstTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦
      (firstType_beta_eq_of_geomFrame hD hft' hq).2
  have hβ₁p := (firstType_beta_eq_of_geomFrame hD hft' hp).1
  have hβ₂p := (firstType_beta_eq_of_geomFrame hD hft' hp).2
  have hdvβ₁ := dv_congr_of_eventuallyEq hev1
  have hduβ₂ := du_congr_of_eventuallyEq hev2
  have h6' : IntegrabilityConds6 f (invNu z f n₁) (invLambda1 z f n₁) (invLambda2 z f n₁)
      (invMu1 z f n₂) (invMu2 z f n₂)
      (firstTypeBeta1 f (invNu z f n₁) (invLambda2 z f n₁) (invMu2 z f n₂))
      (firstTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)) p := by
    rw [integrabilityConds6_def] at h6 ⊢
    rwa [← hβ₁p, ← hβ₂p, ← hdvβ₁, ← hduβ₂]
  exact (integrabilityConds6_iff_firstTypeConds hD hiso.2.1 hiso.2.2.1
    hν hlam₁ hlam₂ hμ₁ hμ₂ (fun q hq ↦ mul_ne_zero (hμne q hq).1 (hμne q hq).2) hp).mp h6'

end FirstTypeEquiv

/-! ### 3. Fundamental Theorem, Uniqueness, and Lorentz Rigidity -/

section FirstTypeFundamentalTheorem

private lemma firstType_beta_eq_given {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z n₁ n₂ : ℝ × ℝ → R41} {f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hft : IsFirstTypeTimelikeSurface D z f n₁ n₂)
    (hinv : ∀ p ∈ D,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = μ₂ p) :
    ∀ p ∈ D,
      invBeta1 f n₁ n₂ p = firstTypeBeta1 f ν lam₂ μ₂ p ∧
      invBeta2 f n₁ n₂ p = firstTypeBeta2 f ν lam₁ μ₁ p := by
  intro p hp
  obtain ⟨hb1, hb2⟩ := firstType_beta_eq_of_geomFrame hD hft hp
  have hevν : invNu z f n₁ =ᶠ[𝓝 p] ν :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hinv q hq).1
  have hevlam₁ : invLambda1 z f n₁ =ᶠ[𝓝 p] lam₁ :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hinv q hq).2.1
  have hevlam₂ : invLambda2 z f n₁ =ᶠ[𝓝 p] lam₂ :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hinv q hq).2.2.1
  obtain ⟨_, hlam₁p, hlam₂p, hμ₁p, hμ₂p⟩ := hinv p hp
  constructor
  · rw [hb1, firstTypeBeta1_def, firstTypeBeta1_def, du_congr_of_eventuallyEq hevlam₂,
      dv_congr_of_eventuallyEq hevν, hlam₂p, hμ₂p]
  · rw [hb2, firstTypeBeta2_def, firstTypeBeta2_def, du_congr_of_eventuallyEq hevν,
      dv_congr_of_eventuallyEq hevlam₁, hlam₁p, hμ₁p]

/-- Uniqueness for timelike surfaces of first type on an open ball: two first-type surfaces
sharing the conformal factor `f` and the five invariants `(ν, λ₁, λ₂, μ₁, μ₂)` with matching
initial point and geometric frame at `p₀` coincide identically on `Metric.ball p₀ r`. -/
theorem fundamental_theorem_firstType_unique {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hft : IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (hft' : IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = μ₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invLambda2 z' f n₁' p = lam₂ p ∧ invMu1 z' f n₂' p = μ₁ p ∧
      invMu2 z' f n₂' p = μ₂ p)
    (hz0 : z' p₀ = z p₀)
    (hx0 : isotropicUnitX z' f p₀ = isotropicUnitX z f p₀)
    (hy0 : isotropicUnitY z' f p₀ = isotropicUnitY z f p₀)
    (hn10 : n₁' p₀ = n₁ p₀) (hn20 : n₂' p₀ = n₂ p₀) :
    ∀ p ∈ Metric.ball p₀ r, z' p = z p := by
  have hβ := firstType_beta_eq_given Metric.isOpen_ball hft hinv
  have hβ' := firstType_beta_eq_given Metric.isOpen_ball hft' hinv'
  exact timelikeSurface_unique_on_ball hft.1 hft'.1 hft.2.1.1 hft'.2.1.1
    (fun p hp ↦ ⟨(hinv p hp).1, (hinv p hp).2.1, (hinv p hp).2.2.1,
      (hinv p hp).2.2.2.1, (hinv p hp).2.2.2.2, (hβ p hp).1, (hβ p hp).2⟩)
    (fun p hp ↦ ⟨(hinv' p hp).1, (hinv' p hp).2.1, (hinv' p hp).2.2.1,
      (hinv' p hp).2.2.2.1, (hinv' p hp).2.2.2.2, (hβ' p hp).1, (hβ' p hp).2⟩)
    hz0 hx0 hy0 hn10 hn20

/-- Lorentz rigidity for timelike surfaces of first type on an open ball: any two first-type
surfaces on `Metric.ball p₀ r` sharing `(f, ν, λ₁, λ₂, μ₁, μ₂)` differ by a global affine
Lorentz transformation `z' p = L (z p) + c` on `Metric.ball p₀ r`. -/
theorem fundamental_theorem_firstType_rigid {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hft : IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (hft' : IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = μ₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invLambda2 z' f n₁' p = lam₂ p ∧ invMu1 z' f n₂' p = μ₁ p ∧
      invMu2 z' f n₂' p = μ₂ p) :
    ∃ (L : R41 →ₗ[ℝ] R41) (c : R41),
      PseudoEuclidean.IsLorentz31Transformation L ∧
      ∀ p ∈ Metric.ball p₀ r, z' p = L (z p) + c := by
  have hβ := firstType_beta_eq_given Metric.isOpen_ball hft hinv
  have hβ' := firstType_beta_eq_given Metric.isOpen_ball hft' hinv'
  exact timelikeSurface_lorentz_rigid_on_ball hft.1 hft'.1 hft.2.1.1 hft'.2.1.1
    (fun p hp ↦ ⟨(hinv p hp).1, (hinv p hp).2.1, (hinv p hp).2.2.1,
      (hinv p hp).2.2.2.1, (hinv p hp).2.2.2.2, (hβ p hp).1, (hβ p hp).2⟩)
    (fun p hp ↦ ⟨(hinv' p hp).1, (hinv' p hp).2.1, (hinv' p hp).2.2.1,
      (hinv' p hp).2.2.2.1, (hinv' p hp).2.2.2.2, (hβ' p hp).1, (hβ' p hp).2⟩)

/-- Fundamental Bonnet-type theorem for timelike surfaces of first type in Minkowski 4-space:
given six smooth functions `(f, ν, λ₁, λ₂, μ₁, μ₂)` on an open domain `D` with `f > 0`, `ν > 0`,
and `μ₁ μ₂ ≠ 0` satisfying `FirstTypeConds`, together with an initial point `z₀ ∈ ℝ⁴₁` and a
pseudo-orthonormal geometric frame `{x₀, y₀, (n₁)₀, (n₂)₀}`, there exist an open ball
`Metric.ball p₀ r ⊆ D` (`r > 0`) and a unique smooth non-minimal timelike surface of first type
realizing all prescribed invariants and initial geometric frame (`H = ‖H‖ • n₁ ≠ 0`). -/
theorem fundamental_theorem_firstType {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {f ν lam₁ lam₂ μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hν_pos : ∀ p ∈ D, 0 < ν p)
    (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hμ₂ : ContDiffOn ℝ (⊤ : ℕ∞) μ₂ D)
    (hμ_ne : ∀ p ∈ D, μ₁ p * μ₂ p ≠ 0)
    (hcond : ∀ p ∈ D, FirstTypeConds f ν lam₁ lam₂ μ₁ μ₂ p)
    (z₀ x₀ y₀ n₁₀ n₂₀ : R41) (hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ ∧
        IsTimelikeSurface (Metric.ball p₀ r) z ∧
        z p₀ = z₀ ∧
        isotropicUnitX z f p₀ = x₀ ∧
        isotropicUnitY z f p₀ = y₀ ∧
        n₁ p₀ = n₁₀ ∧
        n₂ p₀ = n₂₀ ∧
        (∀ p ∈ Metric.ball p₀ r,
          meanCurvVec z f p ≠ 0 ∧
          invNu z f n₁ p = minkowskiNorm (meanCurvVec z f p) ∧
          meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p ∧
          meanCurvVec z f p = ν p • n₁ p) ∧
        (∀ p ∈ Metric.ball p₀ r,
          invNu z f n₁ p = ν p ∧
          invLambda1 z f n₁ p = lam₁ p ∧
          invLambda2 z f n₁ p = lam₂ p ∧
          invMu1 z f n₂ p = μ₁ p ∧
          invMu2 z f n₂ p = μ₂ p ∧
          invBeta1 f n₁ n₂ p = firstTypeBeta1 f ν lam₂ μ₂ p ∧
          invBeta2 f n₁ n₂ p = firstTypeBeta2 f ν lam₁ μ₁ p) ∧
        (∀ z' n₁' n₂',
          IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂' →
          (∀ p ∈ Metric.ball p₀ r,
            invNu z' f n₁' p = ν p ∧
            invLambda1 z' f n₁' p = lam₁ p ∧
            invLambda2 z' f n₁' p = lam₂ p ∧
            invMu1 z' f n₂' p = μ₁ p ∧
            invMu2 z' f n₂' p = μ₂ p) →
          z' p₀ = z₀ →
          isotropicUnitX z' f p₀ = x₀ →
          isotropicUnitY z' f p₀ = y₀ →
          n₁' p₀ = n₁₀ →
          n₂' p₀ = n₂₀ →
          ∀ p ∈ Metric.ball p₀ r, z' p = z p) := by
  have hμ₁ne : ∀ p ∈ D, μ₁ p ≠ 0 := fun p hp ↦ (mul_ne_zero_iff.mp (hμ_ne p hp)).1
  have hμ₂ne : ∀ p ∈ D, μ₂ p ≠ 0 := fun p hp ↦ (mul_ne_zero_iff.mp (hμ_ne p hp)).2
  have hβ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (firstTypeBeta1 f ν lam₂ μ₂) D :=
    contDiffOn_firstTypeBeta1 hD hf hf_pos hν hlam₂ hμ₂ hμ₂ne
  have hβ₂ : ContDiffOn ℝ (⊤ : ℕ∞) (firstTypeBeta2 f ν lam₁ μ₁) D :=
    contDiffOn_firstTypeBeta2 hD hf hf_pos hν hlam₁ hμ₁ hμ₁ne
  have hcomp : ∀ p ∈ D, IntegrabilityConds6 f ν lam₁ lam₂ μ₁ μ₂
      (firstTypeBeta1 f ν lam₂ μ₂) (firstTypeBeta2 f ν lam₁ μ₁) p := fun p hp ↦
    (integrabilityConds6_iff_firstTypeConds hD hf hf_pos hν hlam₁ hlam₂ hμ₁ hμ₂
      hμ_ne hp).mpr (hcond p hp)
  obtain ⟨r, hr, hrD, z, n₁, n₂, hiso, htl, hfr, hz0, hx0, hy0, hn10, hn20, hH, hinv⟩ :=
    exists_timelikeSurface_of_integrabilityConds6 hD hp₀ hf hf_pos hν hlam₁ hlam₂ hμ₁ hμ₂
      hβ₁ hβ₂ hcomp z₀ x₀ y₀ n₁₀ n₂₀ hfr₀
  have hgf : IsGeomFrame (Metric.ball p₀ r) z f n₁ n₂ :=
    ⟨hfr, fun p hp ↦ by rw [(hinv p hp).1]; exact hν_pos p (hrD hp)⟩
  have hft : IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ :=
    ⟨hiso, hgf, fun p hp ↦
      ⟨by rw [(hinv p hp).2.2.2.1]; exact hμ₁ne p (hrD hp),
       by rw [(hinv p hp).2.2.2.2.1]; exact hμ₂ne p (hrD hp)⟩⟩
  refine ⟨r, hr, hrD, z, n₁, n₂, hft, htl, hz0, hx0, hy0, hn10, hn20, fun p hp ↦ ?_, hinv, ?_⟩
  · obtain ⟨hHne, hνn, hHn⟩ :=
      invNu_eq_minkowskiNorm_meanCurvVec Metric.isOpen_ball hiso hgf hp
    exact ⟨hHne, hνn, hHn, hH p hp⟩
  · intro z' n₁' n₂' hft' hinv' hz'0 hx'0 hy'0 hn1'0 hn2'0
    exact fundamental_theorem_firstType_unique hft hft'
      (fun p hp ↦ ⟨(hinv p hp).1, (hinv p hp).2.1, (hinv p hp).2.2.1,
        (hinv p hp).2.2.2.1, (hinv p hp).2.2.2.2.1⟩)
      hinv' (hz'0.trans hz0.symm) (hx'0.trans hx0.symm) (hy'0.trans hy0.symm)
      (hn1'0.trans hn10.symm) (hn2'0.trans hn20.symm)

end FirstTypeFundamentalTheorem

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma du_comp_add {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ}
    (hg : HasDerivAt g g' (p.1 + p.2)) :
    du (fun q : ℝ × ℝ ↦ g (q.1 + q.2)) p = g' := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g (q.1 + q.2)) p :=
    hg.differentiableAt.comp p (differentiableAt_fst.add differentiableAt_snd)
  have h1 : HasDerivAt (fun s : ℝ ↦ g (s + p.2)) (g' * 1) p.1 :=
    hg.comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  simpa using (du_eq_deriv hdiff).trans h1.deriv

private lemma dv_comp_add {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ}
    (hg : HasDerivAt g g' (p.1 + p.2)) :
    dv (fun q : ℝ × ℝ ↦ g (q.1 + q.2)) p = g' := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g (q.1 + q.2)) p :=
    hg.differentiableAt.comp p (differentiableAt_fst.add differentiableAt_snd)
  have h1 : HasDerivAt (fun t : ℝ ↦ g (p.1 + t)) (g' * 1) p.2 :=
    hg.comp p.2 ((hasDerivAt_id p.2).const_add p.1)
  simpa using (dv_eq_deriv hdiff).trans h1.deriv

/-- Concrete intended-domain non-vacuity witness for the fundamental theorem of timelike
surfaces of first type: on the open strip `0 < u + v < π / 2` around `(π / 8, π / 8)`, the
smooth functions `f = 1`, `ν = (cos (u + v))⁻¹`, `λ₁ = λ₂ = 2 cos (u + v) - (cos (u + v))⁻¹`,
and `μ₁ = μ₂ = 2 sin (u + v)` satisfy every hypothesis of `fundamental_theorem_firstType` with
strictly positive `ν` and constant nonzero normal connection invariants `β₁ = β₂ = -1`
(`β₁² + β₂² ≠ 0`), yielding a genuine non-minimal timelike surface of first type in `ℝ⁴₁`. -/
theorem firstType_intended_domain_witness :
    let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 + p.2 ∧ p.1 + p.2 < Real.pi / 2}
    let p₀ : ℝ × ℝ := (Real.pi / 8, Real.pi / 8)
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    let ν : ℝ × ℝ → ℝ := fun p ↦ (Real.cos (p.1 + p.2))⁻¹
    let lam : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.cos (p.1 + p.2) - (Real.cos (p.1 + p.2))⁻¹
    let μ : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.sin (p.1 + p.2)
    IsOpen D ∧ p₀ ∈ D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f D ∧
    (∀ p ∈ D, 0 < f p) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) ν D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) μ D ∧
    (∀ p ∈ D, μ p * μ p ≠ 0) ∧
    (∀ p ∈ D, FirstTypeConds f ν lam lam μ μ p) ∧
    (∀ p ∈ D, 0 < ν p) ∧
    (∀ p ∈ D, firstTypeBeta1 f ν lam μ p = -1 ∧ firstTypeBeta2 f ν lam μ p = -1) ∧
    (∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsFirstTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ ∧
        IsTimelikeSurface (Metric.ball p₀ r) z ∧
        (∀ p ∈ Metric.ball p₀ r, meanCurvVec z f p = ν p • n₁ p ∧ meanCurvVec z f p ≠ 0) ∧
        (∀ p ∈ Metric.ball p₀ r,
          invNu z f n₁ p = ν p ∧
          invLambda1 z f n₁ p = lam p ∧
          invLambda2 z f n₁ p = lam p ∧
          invMu1 z f n₂ p = μ p ∧
          invMu2 z f n₂ p = μ p ∧
          invBeta1 f n₁ n₂ p = -1 ∧
          invBeta2 f n₁ n₂ p = -1 ∧
          invBeta1 f n₁ n₂ p ^ 2 + invBeta2 f n₁ n₂ p ^ 2 ≠ 0)) := by
  intro D p₀ f ν lam μ
  have hD : IsOpen D :=
    (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
  have hp₀ : p₀ ∈ D := by
    refine ⟨?_, ?_⟩ <;> dsimp only [p₀] <;> linarith [Real.pi_pos]
  have hcos_pos : ∀ p ∈ D, 0 < Real.cos (p.1 + p.2) := fun p hp ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_pos], hp.2⟩
  have hsin_pos : ∀ p ∈ D, 0 < Real.sin (p.1 + p.2) := fun p hp ↦
    Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2, Real.pi_pos])
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f D := contDiffOn_const
  have hf_pos : ∀ p ∈ D, 0 < f p := fun _ _ ↦ zero_lt_one
  have hsum_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 + p.2) D :=
    contDiffOn_fst.add contDiffOn_snd
  have hcos_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.cos (p.1 + p.2)) D :=
    Real.contDiff_cos.comp_contDiffOn hsum_sm
  have hsin_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.sin (p.1 + p.2)) D :=
    Real.contDiff_sin.comp_contDiffOn hsum_sm
  have hν_sm : ContDiffOn ℝ (⊤ : ℕ∞) ν D :=
    hcos_sm.inv fun p hp ↦ ne_of_gt (hcos_pos p hp)
  have hlam_sm : ContDiffOn ℝ (⊤ : ℕ∞) lam D :=
    (contDiffOn_const.mul hcos_sm).sub hν_sm
  have hμ_sm : ContDiffOn ℝ (⊤ : ℕ∞) μ D :=
    contDiffOn_const.mul hsin_sm
  have hν_pos : ∀ p ∈ D, 0 < ν p := fun p hp ↦ inv_pos.mpr (hcos_pos p hp)
  have hμ_ne : ∀ p ∈ D, μ p * μ p ≠ 0 := fun p hp ↦ by
    have hμpos : 0 < μ p := mul_pos two_pos (hsin_pos p hp)
    exact mul_ne_zero (ne_of_gt hμpos) (ne_of_gt hμpos)
  have hderiv_inv_cos : ∀ p ∈ D, HasDerivAt (fun t ↦ (Real.cos t)⁻¹)
      (Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2) (p.1 + p.2) := fun p hp ↦ by
    have h1 : HasDerivAt (fun t ↦ (Real.cos t)⁻¹)
        (-(-Real.sin (p.1 + p.2)) / Real.cos (p.1 + p.2) ^ 2) (p.1 + p.2) :=
      (Real.hasDerivAt_cos (p.1 + p.2)).inv (ne_of_gt (hcos_pos p hp))
    simpa [neg_neg] using h1
  have hderiv_ν : ∀ p ∈ D,
      du ν p = Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2 ∧
      dv ν p = Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2 := fun p hp ↦
    ⟨du_comp_add (hderiv_inv_cos p hp), dv_comp_add (hderiv_inv_cos p hp)⟩
  have hderiv_lam : ∀ p ∈ D,
      du lam p = -2 * Real.sin (p.1 + p.2) - Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2 ∧
      dv lam p = -2 * Real.sin (p.1 + p.2) - Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2 := by
    intro p hp
    have h1 : HasDerivAt (fun t ↦ 2 * Real.cos t) (2 * -Real.sin (p.1 + p.2)) (p.1 + p.2) :=
      (Real.hasDerivAt_cos (p.1 + p.2)).const_mul 2
    have h3 : HasDerivAt (fun t ↦ 2 * Real.cos t - (Real.cos t)⁻¹)
        (-2 * Real.sin (p.1 + p.2) - Real.sin (p.1 + p.2) / Real.cos (p.1 + p.2) ^ 2)
        (p.1 + p.2) := by
      convert h1.sub (hderiv_inv_cos p hp) using 1
      ring
    exact ⟨du_comp_add h3, dv_comp_add h3⟩
  have hderiv_μ : ∀ p ∈ D,
      du μ p = 2 * Real.cos (p.1 + p.2) ∧ dv μ p = 2 * Real.cos (p.1 + p.2) := fun p _ ↦ by
    have h1 : HasDerivAt (fun t ↦ 2 * Real.sin t) (2 * Real.cos (p.1 + p.2)) (p.1 + p.2) :=
      (Real.hasDerivAt_sin (p.1 + p.2)).const_mul 2
    exact ⟨du_comp_add h1, dv_comp_add h1⟩
  have hβ_eq : ∀ p ∈ D, firstTypeBeta1 f ν lam μ p = -1 ∧ firstTypeBeta2 f ν lam μ p = -1 := by
    intro p hp
    have hlog_u : du (fun q ↦ Real.log (f q ^ 2)) p = 0 := by simp [f]
    have hlog_v : dv (fun q ↦ Real.log (f q ^ 2)) p = 0 := by simp [f]
    have hsin_ne : Real.sin (p.1 + p.2) ≠ 0 := ne_of_gt (hsin_pos p hp)
    rw [firstTypeBeta1_def, firstTypeBeta2_def, hlog_u, hlog_v, (hderiv_ν p hp).1,
      (hderiv_ν p hp).2, (hderiv_lam p hp).1, (hderiv_lam p hp).2]
    dsimp only [f, μ]
    constructor <;> (field_simp [hsin_ne]; ring)
  have hcond : ∀ p ∈ D, FirstTypeConds f ν lam lam μ μ p := by
    intro p hp
    refine (integrabilityConds6_iff_firstTypeConds hD hf_sm hf_pos hν_sm hlam_sm hlam_sm
      hμ_sm hμ_sm hμ_ne hp).mp ?_
    have hev1 : firstTypeBeta1 f ν lam μ =ᶠ[𝓝 p] fun _ ↦ (-1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hβ_eq q hq).1
    have hev2 : firstTypeBeta2 f ν lam μ =ᶠ[𝓝 p] fun _ ↦ (-1 : ℝ) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hβ_eq q hq).2
    have hdvβ₁ : dv (firstTypeBeta1 f ν lam μ) p = 0 :=
      (dv_congr_of_eventuallyEq hev1).trans (dv_const (-1 : ℝ) p)
    have hduβ₂ : du (firstTypeBeta2 f ν lam μ) p = 0 :=
      (du_congr_of_eventuallyEq hev2).trans (du_const (-1 : ℝ) p)
    have hγ₁ : invGamma1 f = fun _ ↦ (0 : ℝ) := by
      ext q; rw [invGamma1_def]; dsimp only [f]; rw [du_const, zero_div]
    have hγ₂ : invGamma2 f = fun _ ↦ (0 : ℝ) := by
      ext q; rw [invGamma2_def]; dsimp only [f]; rw [dv_const, zero_div]
    have hcos_ne : Real.cos (p.1 + p.2) ≠ 0 := ne_of_gt (hcos_pos p hp)
    have hsc : Real.sin (p.1 + p.2) ^ 2 + Real.cos (p.1 + p.2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (p.1 + p.2)
    rw [integrabilityConds6_def, (hβ_eq p hp).1, (hβ_eq p hp).2, hdvβ₁, hduβ₂, hγ₁, hγ₂,
      du_const, dv_const, (hderiv_ν p hp).1, (hderiv_ν p hp).2,
      (hderiv_lam p hp).1, (hderiv_lam p hp).2, (hderiv_μ p hp).1, (hderiv_μ p hp).2]
    dsimp only [f, ν, lam, μ]
    refine ⟨by ring, by ring, by ring, by ring, ?_, by ring⟩
    field_simp [hcos_ne]
    nlinarith [hsc]
  let x₀ : R41 := ![1, 0, 0, 1]
  let y₀ : R41 := ![-(1 / 2 : ℝ), 0, 0, 1 / 2]
  let n₁₀ : R41 := ![0, 1, 0, 0]
  let n₂₀ : R41 := ![0, 0, 1, 0]
  have hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀ := by
    rw [isMinkowskiGeomFrame_iff]
    simp [x₀, y₀, n₁₀, n₂₀]
    norm_num
  obtain ⟨r, hr, hrD, z, n₁, n₂, hft, htl, _, _, _, _, _, hH, hinv, _⟩ :=
    fundamental_theorem_firstType hD hp₀ hf_sm hf_pos hν_sm hν_pos hlam_sm hlam_sm hμ_sm hμ_sm
      hμ_ne hcond 0 x₀ y₀ n₁₀ n₂₀ hfr₀
  refine ⟨hD, hp₀, hf_sm, hf_pos, hν_sm, hlam_sm, hμ_sm, hμ_ne, hcond, hν_pos, hβ_eq,
    r, hr, hrD, z, n₁, n₂, hft, htl, fun p hp ↦ ⟨(hH p hp).2.2.2, (hH p hp).1⟩, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv p hp
    rw [(hβ_eq p (hrD hp)).1] at h6
    rw [(hβ_eq p (hrD hp)).2] at h7
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [h6, h7]
    norm_num

end IntendedDomainWitness

end Papers.arxiv_2403_06721
