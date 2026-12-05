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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Basic


/-!
# Fundamental Theorem for Timelike Surfaces of Second Type in Minkowski 4-Space

Formalization of Subcase II(a) (timelike surfaces of second type: $\mu_1 \neq 0$, $\mu_2 = 0$,
$\lambda_2 \neq 0$) of timelike surfaces in Minkowski 4-space $\mathbb{R}^4_1$, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_06721.IsSecondTypeTimelikeSurface`,
  `Papers.arxiv_2403_06721.isSecondTypeTimelikeSurface_def`.
- `Papers.arxiv_2403_06721.secondTypeBeta2`, `Papers.arxiv_2403_06721.secondTypeBeta2_def`,
  `Papers.arxiv_2403_06721.secondTypeBeta1`, `Papers.arxiv_2403_06721.secondTypeBeta1_def`.
- `Papers.arxiv_2403_06721.SecondTypeConds`, `Papers.arxiv_2403_06721.secondTypeConds_def`,
  `Papers.arxiv_2403_06721.SecondTypePrintedConds`,
  `Papers.arxiv_2403_06721.secondTypePrintedConds_def`.
- `Papers.arxiv_2403_06721.secondType_beta_eq_of_geomFrame`,
  `Papers.arxiv_2403_06721.integrabilityConds6_iff_secondTypeConds`,
  `Papers.arxiv_2403_06721.secondTypeConds_of_geomFrame`.
- `Papers.arxiv_2403_06721.fundamental_theorem_secondType_unique`,
  `Papers.arxiv_2403_06721.fundamental_theorem_secondType_rigid`,
  `Papers.arxiv_2403_06721.fundamental_theorem_secondType`.
- `Papers.arxiv_2403_06721.secondType_printed_counterexample`,
  `Papers.arxiv_2403_06721.secondType_intended_domain_witness`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 3, Subcase II(a)
  (lines 473–609), expressions for $\beta_1, \beta_2$, reduced integrability system, and
  `Theorem \ref{Th:FundTh6f3}` (Fundamental Theorem for timelike surfaces of second type).

## Formalization Notes

In `main.tex` (`arXiv:2403.06721`, lines 500 and 526,
equation `(iv)` of Subcase II(a) and `Theorem \ref{Th:FundTh6f3}`), when factoring a minus sign
out of $(-\lambda_2 (\ln|\mu_1|)_u + \nu_v - \nu (\ln|\mu_1|)_v - \nu (\ln|\lambda_2|)_v)
(\nu_u + (\lambda_1)_v + \lambda_1 (\ln f^2)_v)$, the printed formula retains
$+\nu_v - \nu (\ln|\mu_1|)_v - \nu (\ln|\lambda_2|)_v$ inside the negated factor instead of
$-\nu_v + \nu (\ln|\mu_1|)_v + \nu (\ln|\lambda_2|)_v$. Both the repaired condition
(`SecondTypeConds`) and the verbatim printed condition (`SecondTypePrintedConds`) are formalized
here, together with `secondType_printed_counterexample` (a smooth quintuple satisfying
`SecondTypePrintedConds` on $\mathbb{R}^2$ that admits no realizing timelike surface of second
type on any nonempty open subset) and `secondType_intended_domain_witness` (a genuine non-minimal,
non-PMC timelike surface of second type in $\mathbb{R}^4_1$ violating `SecondTypePrintedConds`).
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Definitions for Timelike Surfaces of Second Type -/

section Definitions

/-- A smooth non-minimal timelike surface `(D, z, f)` with geometric frame `(n₁, n₂)`
(`H = ‖H‖ • n₁ ≠ 0`) is of second type if `μ₁ ≠ 0`, `μ₂ = 0`, and `λ₂ ≠ 0` everywhere on `D`. -/
def IsSecondTypeTimelikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) : Prop :=
  IsIsotropicTimelikeParam D z f ∧
  IsGeomFrame D z f n₁ n₂ ∧
  ∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p = 0 ∧ invLambda2 z f n₁ p ≠ 0

/-- Definitional unfolding of `IsSecondTypeTimelikeSurface`. -/
theorem isSecondTypeTimelikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) :
    IsSecondTypeTimelikeSurface D z f n₁ n₂ =
      (IsIsotropicTimelikeParam D z f ∧
        IsGeomFrame D z f n₁ n₂ ∧
        ∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p = 0 ∧ invLambda2 z f n₁ p ≠ 0) :=
  rfl

/-- The normal connection coefficient `β₂` expressed in terms of `(f, ν, λ₁, μ₁)` for timelike
surfaces of second type. -/
noncomputable def secondTypeBeta2 (f ν lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) / (f p * μ₁ p)

/-- Definitional unfolding of `secondTypeBeta2`. -/
theorem secondTypeBeta2_def (f ν lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    secondTypeBeta2 f ν lam₁ μ₁ p =
      (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) / (f p * μ₁ p) :=
  rfl

/-- The normal connection coefficient `β₁` expressed in terms of `(f, ν, λ₁, μ₁, λ₂)` for
timelike surfaces of second type. -/
noncomputable def secondTypeBeta1 (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(ν p / (f p * μ₁ p * lam₂ p)) *
    (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p)

/-- Definitional unfolding of `secondTypeBeta1`. -/
theorem secondTypeBeta1_def (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    secondTypeBeta1 f ν lam₁ μ₁ lam₂ p =
      -(ν p / (f p * μ₁ p * lam₂ p)) *
        (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) :=
  rfl

/-- The four repaired Gauss--Codazzi--Ricci integrability equations for timelike surfaces of
second type in terms of the five invariants `(f, ν, λ₁, μ₁, λ₂)`. -/
def SecondTypeConds (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  (du lam₂ p + dv ν p + du (fun q ↦ Real.log (f q ^ 2)) p * lam₂ p = 0) ∧
  (dv μ₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * μ₁ p -
    ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
      (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) = 0) ∧
  ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 -
    (ν p ^ 2 - lam₁ p * lam₂ p) = 0) ∧
  (lam₂ p * (du (du ν) p + du (dv lam₁) p +
      du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
      lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
    ν p * (du (dv ν) p + dv (dv lam₁) p +
      dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
      lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
    f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
    (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
      (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p - dv ν p +
        ν p * dv (fun q ↦ Real.log |μ₁ q|) p +
        ν p * dv (fun q ↦ Real.log |lam₂ q|) p) = 0)

/-- Definitional unfolding of `SecondTypeConds`. -/
theorem secondTypeConds_def (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    SecondTypeConds f ν lam₁ μ₁ lam₂ p =
      ((du lam₂ p + dv ν p + du (fun q ↦ Real.log (f q ^ 2)) p * lam₂ p = 0) ∧
        (dv μ₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * μ₁ p -
          ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
            (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) = 0) ∧
        ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 -
          (ν p ^ 2 - lam₁ p * lam₂ p) = 0) ∧
        (lam₂ p * (du (du ν) p + du (dv lam₁) p +
            du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          ν p * (du (dv ν) p + dv (dv lam₁) p +
            dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
          (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
            (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p - dv ν p +
              ν p * dv (fun q ↦ Real.log |μ₁ q|) p +
              ν p * dv (fun q ↦ Real.log |lam₂ q|) p) = 0)) :=
  rfl

/-- The verbatim printed system of four equations in the source paper for timelike surfaces of
second type, differing from `SecondTypeConds` by signs on three terms in the final factor of the
fourth equation. -/
def SecondTypePrintedConds (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  (du lam₂ p + dv ν p + du (fun q ↦ Real.log (f q ^ 2)) p * lam₂ p = 0) ∧
  (dv μ₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * μ₁ p -
    ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
      (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) = 0) ∧
  ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 -
    (ν p ^ 2 - lam₁ p * lam₂ p) = 0) ∧
  (lam₂ p * (du (du ν) p + du (dv lam₁) p +
      du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
      lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
    ν p * (du (dv ν) p + dv (dv lam₁) p +
      dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
      lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
    f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
    (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
      (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p + dv ν p -
        ν p * dv (fun q ↦ Real.log |μ₁ q|) p -
        ν p * dv (fun q ↦ Real.log |lam₂ q|) p) = 0)

/-- Definitional unfolding of `SecondTypePrintedConds`. -/
theorem secondTypePrintedConds_def (f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p =
      ((du lam₂ p + dv ν p + du (fun q ↦ Real.log (f q ^ 2)) p * lam₂ p = 0) ∧
        (dv μ₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * μ₁ p -
          ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
            (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) = 0) ∧
        ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 -
          (ν p ^ 2 - lam₁ p * lam₂ p) = 0) ∧
        (lam₂ p * (du (du ν) p + du (dv lam₁) p +
            du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          ν p * (du (dv ν) p + dv (dv lam₁) p +
            dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
          (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
            (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p + dv ν p -
              ν p * dv (fun q ↦ Real.log |μ₁ q|) p -
              ν p * dv (fun q ↦ Real.log |lam₂ q|) p) = 0)) :=
  rfl

end Definitions

/-! ### 2. Algebraic Equivalence and Necessity -/

section Equivalence

private lemma contDiffOn_secondTypeP {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ q ∈ D, f q ≠ 0)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q ↦ du ν q + dv lam₁ q + dv (fun r ↦ Real.log (f r ^ 2)) q * lam₁ q) D := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ Real.log (f r ^ 2)) D := contDiffOn_log_sq hf hf0
  exact ((ContDiffOn.du (n := ⊤) hD hν).add (ContDiffOn.dv (n := ⊤) hD hlam₁)).add
    ((ContDiffOn.dv (n := ⊤) hD hlog).mul hlam₁)

private lemma contDiffOn_secondTypeBeta2 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ μ₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ q ∈ D, f q ≠ 0)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hμ₁0 : ∀ q ∈ D, μ₁ q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (secondTypeBeta2 f ν lam₁ μ₁) D := by
  have hP := contDiffOn_secondTypeP hD hf hf0 hν hlam₁
  have hden : ∀ q ∈ D, f q * μ₁ q ≠ 0 := fun q hq ↦ mul_ne_zero (hf0 q hq) (hμ₁0 q hq)
  exact (hP.div (hf.mul hμ₁) hden).congr fun q _ ↦ secondTypeBeta2_def f ν lam₁ μ₁ q

private lemma contDiffOn_secondTypeBeta1 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf0 : ∀ q ∈ D, f q ≠ 0)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁0 : ∀ q ∈ D, μ₁ q ≠ 0) (hlam₂0 : ∀ q ∈ D, lam₂ q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (secondTypeBeta1 f ν lam₁ μ₁ lam₂) D := by
  have hP := contDiffOn_secondTypeP hD hf hf0 hν hlam₁
  have hden : ∀ q ∈ D, f q * μ₁ q * lam₂ q ≠ 0 := fun q hq ↦
    mul_ne_zero (mul_ne_zero (hf0 q hq) (hμ₁0 q hq)) (hlam₂0 q hq)
  have hquot : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ -(ν q / (f q * μ₁ q * lam₂ q))) D :=
    (hν.div ((hf.mul hμ₁).mul hlam₂) hden).neg
  exact (hquot.mul hP).congr fun q _ ↦ secondTypeBeta1_def f ν lam₁ μ₁ lam₂ q

/-- On any smooth timelike surface of second type, the normal connection coefficients `β₁` and
`β₂` are uniquely determined by `(f, ν, λ₁, μ₁, λ₂)` via `secondTypeBeta1` and
`secondTypeBeta2`. -/
theorem secondType_beta_eq_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hst : IsSecondTypeTimelikeSurface D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    invBeta1 f n₁ n₂ p =
        secondTypeBeta1 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
          (invLambda2 z f n₁) p ∧
      invBeta2 f n₁ n₂ p =
        secondTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) p := by
  rw [isSecondTypeTimelikeSurface_def] at hst
  rcases hst with ⟨hiso, hfr, hcond⟩
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfp : DifferentiableAt ℝ f p :=
    (hiso.2.1.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  obtain ⟨hμ₁ne, hμ₂eq, hlam₂ne⟩ := hcond p hp
  have h6 := integrabilityConds6_of_geomFrame hD hiso hfr.1 hp
  rw [integrabilityConds6_def] at h6
  obtain ⟨_, heq2, heq3, _, _, _⟩ := h6
  have hevμ₂ : invMu2 z f n₂ =ᶠ[𝓝 p] fun _ ↦ 0 :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hcond q hq).2.1
  have hduμ₂ : du (invMu2 z f n₂) p = 0 :=
    (du_congr_of_eventuallyEq hevμ₂).trans (du_const 0 p)
  have hdvlog : dv (fun q ↦ Real.log (f q ^ 2)) p = 2 * dv f p / f p := dv_log_sq hfp hfne
  have hβ₂ : invBeta2 f n₁ n₂ p =
      secondTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) p := by
    rw [invGamma2_def] at heq2
    rw [secondTypeBeta2_def, hdvlog]
    field_simp [hfne, hμ₁ne] at heq2 ⊢
    linarith
  have hβ₁ : invBeta1 f n₁ n₂ p =
      secondTypeBeta1 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
        (invLambda2 z f n₁) p := by
    rw [hduμ₂, hμ₂eq, hβ₂, secondTypeBeta2_def] at heq3
    rw [secondTypeBeta1_def]
    field_simp [hfne, hμ₁ne, hlam₂ne] at heq3 ⊢
    linarith
  exact ⟨hβ₁, hβ₂⟩

/-- Equivalence between the full six-equation Gauss--Codazzi--Ricci system (with `μ₂ = 0` and
`β₁, β₂` eliminated via `secondTypeBeta1`, `secondTypeBeta2`) and the reduced four-equation
repaired system `SecondTypeConds`. -/
theorem integrabilityConds6_iff_secondTypeConds {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ q ∈ D, 0 < f q)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁0 : ∀ q ∈ D, μ₁ q ≠ 0) (hlam₂0 : ∀ q ∈ D, lam₂ q ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IntegrabilityConds6 f ν lam₁ lam₂ μ₁ (fun _ ↦ 0)
        (secondTypeBeta1 f ν lam₁ μ₁ lam₂) (secondTypeBeta2 f ν lam₁ μ₁) p ↔
      SecondTypeConds f ν lam₁ μ₁ lam₂ p := by
  have hfne_all : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hfne : f p ≠ 0 := hfne_all p hp
  have hμ₁p0 : μ₁ p ≠ 0 := hμ₁0 p hp
  have hlam₂p0 : lam₂ p ≠ 0 := hlam₂0 p hp
  have hfp : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hνp : DifferentiableAt ℝ ν p :=
    (hν.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hlam₁p : DifferentiableAt ℝ lam₁ p :=
    (hlam₁.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hμ₁p : DifferentiableAt ℝ μ₁ p :=
    (hμ₁.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hlam₂p : DifferentiableAt ℝ lam₂ p :=
    (hlam₂.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hlogf2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun r ↦ Real.log (f r ^ 2)) D :=
    contDiffOn_log_sq hf hfne_all
  have hdvlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) (dv (fun r ↦ Real.log (f r ^ 2))) D :=
    ContDiffOn.dv (n := ⊤) hD hlogf2
  have hduν_sm : ContDiffOn ℝ (⊤ : ℕ∞) (du ν) D := ContDiffOn.du (n := ⊤) hD hν
  have hdvlam₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (dv lam₁) D := ContDiffOn.dv (n := ⊤) hD hlam₁
  have hduνp : DifferentiableAt ℝ (du ν) p :=
    (hduν_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hdvlam₁p : DifferentiableAt ℝ (dv lam₁) p :=
    (hdvlam₁_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hdvlogp : DifferentiableAt ℝ (dv (fun r ↦ Real.log (f r ^ 2))) p :=
    (hdvlog_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  let P : ℝ × ℝ → ℝ :=
    fun q ↦ du ν q + dv lam₁ q + dv (fun r ↦ Real.log (f r ^ 2)) q * lam₁ q
  have hP_sm : ContDiffOn ℝ (⊤ : ℕ∞) P D := contDiffOn_secondTypeP hD hf hfne_all hν hlam₁
  have hPp : DifferentiableAt ℝ P p :=
    (hP_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hβ₁_sm := contDiffOn_secondTypeBeta1 hD hf hfne_all hν hlam₁ hμ₁ hlam₂ hμ₁0 hlam₂0
  have hβ₂_sm := contDiffOn_secondTypeBeta2 hD hf hfne_all hν hlam₁ hμ₁ hμ₁0
  have hβ₁p : DifferentiableAt ℝ (secondTypeBeta1 f ν lam₁ μ₁ lam₂) p :=
    (hβ₁_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hβ₂p : DifferentiableAt ℝ (secondTypeBeta2 f ν lam₁ μ₁) p :=
    (hβ₂_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hduP : du P p = du (du ν) p + du (dv lam₁) p +
      du lam₁ p * dv (fun r ↦ Real.log (f r ^ 2)) p +
      lam₁ p * du (dv (fun r ↦ Real.log (f r ^ 2))) p := by
    have h1 := du_add (hduνp.add hdvlam₁p) (hdvlogp.mul hlam₁p)
    have h2 := du_add hduνp hdvlam₁p
    have h3 := du_mul hdvlogp hlam₁p
    change du P p = du (fun q ↦ du ν q + dv lam₁ q) p +
      du (fun q ↦ dv (fun r ↦ Real.log (f r ^ 2)) q * lam₁ q) p at h1
    rw [h1, h2, h3]
    ring
  have hdvP : dv P p = du (dv ν) p + dv (dv lam₁) p +
      dv lam₁ p * dv (fun r ↦ Real.log (f r ^ 2)) p +
      lam₁ p * dv (dv (fun r ↦ Real.log (f r ^ 2))) p := by
    have h1 := dv_add (hduνp.add hdvlam₁p) (hdvlogp.mul hlam₁p)
    have h2 := dv_add hduνp hdvlam₁p
    have h3 := dv_mul hdvlogp hlam₁p
    have hsch : dv (du ν) p = du (dv ν) p := (du_dv_eq_dv_du hD hν (by simp) hp).symm
    change dv P p = dv (fun q ↦ du ν q + dv lam₁ q) p +
      dv (fun q ↦ dv (fun r ↦ Real.log (f r ^ 2)) q * lam₁ q) p at h1
    rw [h1, h2, h3, hsch]
    ring
  have hdu_fβ₂ : du (fun q ↦ f q * secondTypeBeta2 f ν lam₁ μ₁ q) p =
      (du P p * μ₁ p - P p * du μ₁ p) / μ₁ p ^ 2 := by
    have hev : (fun q ↦ f q * secondTypeBeta2 f ν lam₁ μ₁ q) =ᶠ[𝓝 p] fun q ↦ P q / μ₁ q := by
      filter_upwards [hD.mem_nhds hp] with q hq
      rw [secondTypeBeta2_def]
      dsimp only [P]
      field_simp [hfne_all q hq, hμ₁0 q hq]
    exact (du_congr_of_eventuallyEq hev).trans (du_div hPp hμ₁p hμ₁p0)
  have hdv_fβ₁ : dv (fun q ↦ f q * secondTypeBeta1 f ν lam₁ μ₁ lam₂ q) p =
      (-(dv ν p * P p + ν p * dv P p) * (μ₁ p * lam₂ p) -
        -(ν p * P p) * (dv μ₁ p * lam₂ p + μ₁ p * dv lam₂ p)) / (μ₁ p * lam₂ p) ^ 2 := by
    have hev : (fun q ↦ f q * secondTypeBeta1 f ν lam₁ μ₁ lam₂ q) =ᶠ[𝓝 p]
        fun q ↦ -(ν q * P q) / (μ₁ q * lam₂ q) := by
      filter_upwards [hD.mem_nhds hp] with q hq
      rw [secondTypeBeta1_def]
      dsimp only [P]
      field_simp [hfne_all q hq, hμ₁0 q hq, hlam₂0 q hq]
    have hnum_diff : DifferentiableAt ℝ (fun q ↦ -(ν q * P q)) p := (hνp.mul hPp).neg
    have hden_diff : DifferentiableAt ℝ (fun q ↦ μ₁ q * lam₂ q) p := hμ₁p.mul hlam₂p
    have hdiv := dv_div hnum_diff hden_diff (mul_ne_zero hμ₁p0 hlam₂p0)
    have hnum : dv (fun q ↦ -(ν q * P q)) p = -(dv ν p * P p + ν p * dv P p) := by
      rw [dv_neg, dv_mul hνp hPp]
    have hden : dv (fun q ↦ μ₁ q * lam₂ q) p = dv μ₁ p * lam₂ p + μ₁ p * dv lam₂ p :=
      dv_mul hμ₁p hlam₂p
    rw [dv_congr_of_eventuallyEq hev, hdiv, hnum, hden]
  have hdulogf : du (fun q ↦ Real.log (f q ^ 2)) p = 2 * du f p / f p := du_log_sq hfp hfne
  have hdvlogf : dv (fun q ↦ Real.log (f q ^ 2)) p = 2 * dv f p / f p := dv_log_sq hfp hfne
  have hdu_logμ₁ : du (fun q ↦ Real.log |μ₁ q|) p = du μ₁ p / μ₁ p :=
    du_log_abs hD hμ₁.continuousOn hμ₁0 hp hμ₁p
  have hdv_logμ₁ : dv (fun q ↦ Real.log |μ₁ q|) p = dv μ₁ p / μ₁ p :=
    dv_log_abs hD hμ₁.continuousOn hμ₁0 hp hμ₁p
  have hdv_loglam₂ : dv (fun q ↦ Real.log |lam₂ q|) p = dv lam₂ p / lam₂ p :=
    dv_log_abs hD hlam₂.continuousOn hlam₂0 hp hlam₂p
  have hgauss : du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
      2 * invGamma1 f p * invGamma2 f p =
      (2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 :=
    invGamma_second_deriv_eq hD (hf.of_le (by simp)) hp hfne
  have h1_iff :
      (du lam₂ p / f p + dv ν p / f p + 2 * invGamma1 f p * lam₂ p -
        0 * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p = 0) ↔
      (du lam₂ p + dv ν p + du (fun q ↦ Real.log (f q ^ 2)) p * lam₂ p = 0) := by
    rw [invGamma1_def, hdulogf]
    have h : du lam₂ p / f p + dv ν p / f p + 2 * (du f p / f p ^ 2) * lam₂ p -
        0 * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p =
        (du lam₂ p + dv ν p + 2 * du f p / f p * lam₂ p) / f p := by
      field_simp [hfne]
      ring
    rw [h, div_eq_zero_iff]
    exact ⟨fun h0 ↦ h0.resolve_right hfne, Or.inl⟩
  have h2_eq : du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p -
      μ₁ p * secondTypeBeta2 f ν lam₁ μ₁ p = 0 := by
    rw [invGamma2_def, secondTypeBeta2_def, hdvlogf]
    field_simp [hfne, hμ₁p0]
    ring
  have h3_eq : du (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p / f p + 2 * invGamma1 f p * 0 +
      ν p * secondTypeBeta2 f ν lam₁ μ₁ p +
      lam₂ p * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p = 0 := by
    rw [du_const, secondTypeBeta1_def, secondTypeBeta2_def]
    field_simp [hfne, hμ₁p0, hlam₂p0]
    ring
  have h4_iff :
      (dv μ₁ p / f p + 2 * invGamma2 f p * μ₁ p +
        ν p * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p +
        lam₁ p * secondTypeBeta2 f ν lam₁ μ₁ p = 0) ↔
      (dv μ₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * μ₁ p -
        ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
          (du ν p + dv lam₁ p + dv (fun q ↦ Real.log (f q ^ 2)) p * lam₁ p) = 0) := by
    rw [invGamma2_def, secondTypeBeta1_def, secondTypeBeta2_def, hdvlogf]
    have h : dv μ₁ p / f p + 2 * (dv f p / f p ^ 2) * μ₁ p +
        ν p * (-(ν p / (f p * μ₁ p * lam₂ p)) *
          (du ν p + dv lam₁ p + 2 * dv f p / f p * lam₁ p)) +
        lam₁ p * ((du ν p + dv lam₁ p + 2 * dv f p / f p * lam₁ p) / (f p * μ₁ p)) =
        (dv μ₁ p + 2 * dv f p / f p * μ₁ p -
          ((ν p ^ 2 - lam₁ p * lam₂ p) / (lam₂ p * μ₁ p)) *
            (du ν p + dv lam₁ p + 2 * dv f p / f p * lam₁ p)) / f p := by
      field_simp [hfne, hμ₁p0, hlam₂p0]
      ring
    rw [h, div_eq_zero_iff]
    exact ⟨fun h0 ↦ h0.resolve_right hfne, Or.inl⟩
  have h5_iff :
      (du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
        2 * invGamma1 f p * invGamma2 f p - ν p ^ 2 + lam₁ p * lam₂ p + μ₁ p * 0 = 0) ↔
      ((2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 -
        (ν p ^ 2 - lam₁ p * lam₂ p) = 0) := by
    rw [hgauss]
    constructor <;> intro h <;> linarith
  have h6_iff :
      (du (secondTypeBeta2 f ν lam₁ μ₁) p / f p -
        dv (secondTypeBeta1 f ν lam₁ μ₁ lam₂) p / f p +
        μ₁ p * lam₂ p - lam₁ p * 0 +
        invGamma1 f p * secondTypeBeta2 f ν lam₁ μ₁ p -
        invGamma2 f p * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p = 0) ↔
      (lam₂ p * (du (du ν) p + du (dv lam₁) p +
          du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
          lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
        ν p * (du (dv ν) p + dv (dv lam₁) p +
          dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
          lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
        f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
        (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
          (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p - dv ν p +
            ν p * dv (fun q ↦ Real.log |μ₁ q|) p +
            ν p * dv (fun q ↦ Real.log |lam₂ q|) p) = 0) := by
    have hprod2 : du (fun q ↦ f q * secondTypeBeta2 f ν lam₁ μ₁ q) p =
        du f p * secondTypeBeta2 f ν lam₁ μ₁ p + f p * du (secondTypeBeta2 f ν lam₁ μ₁) p :=
      du_mul hfp hβ₂p
    have hprod1 : dv (fun q ↦ f q * secondTypeBeta1 f ν lam₁ μ₁ lam₂ q) p =
        dv f p * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p +
          f p * dv (secondTypeBeta1 f ν lam₁ μ₁ lam₂) p :=
      dv_mul hfp hβ₁p
    have hcomb : du (secondTypeBeta2 f ν lam₁ μ₁) p / f p -
        dv (secondTypeBeta1 f ν lam₁ μ₁ lam₂) p / f p +
        μ₁ p * lam₂ p - lam₁ p * 0 +
        invGamma1 f p * secondTypeBeta2 f ν lam₁ μ₁ p -
        invGamma2 f p * secondTypeBeta1 f ν lam₁ μ₁ lam₂ p =
        (du (fun q ↦ f q * secondTypeBeta2 f ν lam₁ μ₁ q) p -
          dv (fun q ↦ f q * secondTypeBeta1 f ν lam₁ μ₁ lam₂ q) p) / f p ^ 2 +
          μ₁ p * lam₂ p := by
      rw [hprod2, hprod1, invGamma1_def, invGamma2_def]
      field_simp [hfne]
      ring
    have hden_ne : f p ^ 2 * μ₁ p * lam₂ p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hfne) hμ₁p0) hlam₂p0
    have hrat :
        (du (fun q ↦ f q * secondTypeBeta2 f ν lam₁ μ₁ q) p -
          dv (fun q ↦ f q * secondTypeBeta1 f ν lam₁ μ₁ lam₂ q) p) / f p ^ 2 +
          μ₁ p * lam₂ p =
        (lam₂ p * (du (du ν) p + du (dv lam₁) p +
            du lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * du (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          ν p * (du (dv ν) p + dv (dv lam₁) p +
            dv lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
            lam₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p) +
          f p ^ 2 * μ₁ p ^ 2 * lam₂ p ^ 2 -
          (du ν p + dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) *
            (lam₂ p * du (fun q ↦ Real.log |μ₁ q|) p - dv ν p +
              ν p * dv (fun q ↦ Real.log |μ₁ q|) p +
              ν p * dv (fun q ↦ Real.log |lam₂ q|) p)) /
          (f p ^ 2 * μ₁ p * lam₂ p) := by
      rw [hdu_fβ₂, hdv_fβ₁, hduP, hdvP, hdu_logμ₁, hdv_logμ₁, hdv_loglam₂]
      dsimp only [P]
      field_simp [hfne, hμ₁p0, hlam₂p0]
      ring
    rw [hcomb, hrat, div_eq_zero_iff]
    exact ⟨fun h0 ↦ h0.resolve_right hden_ne, Or.inl⟩
  rw [integrabilityConds6_def, secondTypeConds_def]
  exact ⟨fun ⟨a1, _, _, a4, a5, a6⟩ ↦
      ⟨h1_iff.mp a1, h4_iff.mp a4, h5_iff.mp a5, h6_iff.mp a6⟩,
    fun ⟨b1, b2, b3, b4⟩ ↦
      ⟨h1_iff.mpr b1, h2_eq, h3_eq, h4_iff.mpr b2, h5_iff.mpr b3, h6_iff.mpr b4⟩⟩

/-- Necessity: every smooth timelike surface of second type satisfies the four repaired
integrability equations `SecondTypeConds`. -/
theorem secondTypeConds_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hst : IsSecondTypeTimelikeSurface D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    SecondTypeConds f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
      (invLambda2 z f n₁) p := by
  have hst' := hst
  rw [isSecondTypeTimelikeSurface_def] at hst'
  rcases hst' with ⟨hiso, hfr, hcond⟩
  obtain ⟨hν, hlam₁, hμ₁, hlam₂, _, _, _, _, _⟩ := contDiffOn_invariants hD hiso hfr.1
  rw [← integrabilityConds6_iff_secondTypeConds hD hiso.2.1 hiso.2.2.1 hν hlam₁ hμ₁ hlam₂
    (fun q hq ↦ (hcond q hq).1) (fun q hq ↦ (hcond q hq).2.2) hp]
  have h6 := integrabilityConds6_of_geomFrame hD hiso hfr.1 hp
  have hevμ₂ : invMu2 z f n₂ =ᶠ[𝓝 p] fun _ ↦ 0 :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hcond q hq).2.1
  have hevβ₁ : invBeta1 f n₁ n₂ =ᶠ[𝓝 p]
      secondTypeBeta1 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
        (invLambda2 z f n₁) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦
      (secondType_beta_eq_of_geomFrame hD hst hq).1
  have hevβ₂ : invBeta2 f n₁ n₂ =ᶠ[𝓝 p]
      secondTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦
      (secondType_beta_eq_of_geomFrame hD hst hq).2
  have hμ₂p : invMu2 z f n₂ p = 0 := (hcond p hp).2.1
  have hduμ₂ : du (invMu2 z f n₂) p = du (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p :=
    du_congr_of_eventuallyEq hevμ₂
  have hβ₁p : invBeta1 f n₁ n₂ p =
      secondTypeBeta1 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
        (invLambda2 z f n₁) p := hevβ₁.self_of_nhds
  have hβ₂p : invBeta2 f n₁ n₂ p =
      secondTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) p :=
    hevβ₂.self_of_nhds
  have hdvβ₁ : dv (invBeta1 f n₁ n₂) p =
      dv (secondTypeBeta1 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)
        (invLambda2 z f n₁)) p := dv_congr_of_eventuallyEq hevβ₁
  have hduβ₂ : du (invBeta2 f n₁ n₂) p =
      du (secondTypeBeta2 f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂)) p :=
    du_congr_of_eventuallyEq hevβ₂
  rw [integrabilityConds6_def] at h6 ⊢
  rwa [hμ₂p, hduμ₂, hβ₁p, hβ₂p, hdvβ₁, hduβ₂] at h6

end Equivalence

/-! ### 3. Repaired Fundamental Theorem, Uniqueness, and Lorentz Rigidity -/

section FundamentalTheorem

private lemma fullInvariants_of_secondType {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z n₁ n₂ : ℝ × ℝ → R41} {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hst : IsSecondTypeTimelikeSurface D z f n₁ n₂)
    (hinv : ∀ p ∈ D,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invMu1 z f n₂ p = μ₁ p ∧ invLambda2 z f n₁ p = lam₂ p) :
    ∀ p ∈ D,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = 0 ∧
      invBeta1 f n₁ n₂ p = secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ∧
      invBeta2 f n₁ n₂ p = secondTypeBeta2 f ν lam₁ μ₁ p := by
  intro p hp
  have hst' := hst
  rw [isSecondTypeTimelikeSurface_def] at hst'
  obtain ⟨hνp, hlam₁p, hμ₁p, hlam₂p⟩ := hinv p hp
  obtain ⟨hβ₁, hβ₂⟩ := secondType_beta_eq_of_geomFrame hD hst hp
  have hevν : invNu z f n₁ =ᶠ[𝓝 p] ν :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hinv q hq).1
  have hevlam₁ : invLambda1 z f n₁ =ᶠ[𝓝 p] lam₁ :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hinv q hq).2.1
  have hduν : du (invNu z f n₁) p = du ν p := du_congr_of_eventuallyEq hevν
  have hdvlam₁ : dv (invLambda1 z f n₁) p = dv lam₁ p := dv_congr_of_eventuallyEq hevlam₁
  refine ⟨hνp, hlam₁p, hlam₂p, hμ₁p, (hst'.2.2 p hp).2.1, ?_, ?_⟩
  · rw [hβ₁, secondTypeBeta1_def, secondTypeBeta1_def, hνp, hlam₁p, hμ₁p, hlam₂p, hduν, hdvlam₁]
  · rw [hβ₂, secondTypeBeta2_def, secondTypeBeta2_def, hlam₁p, hμ₁p, hduν, hdvlam₁]

/-- Uniqueness on an open ball for timelike surfaces of second type: two smooth timelike surfaces
of second type sharing the five invariants `(f, ν, λ₁, μ₁, λ₂)` and matching initial point and
geometric frame at `p₀` coincide identically on `Metric.ball p₀ r`. -/
theorem fundamental_theorem_secondType_unique {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hst : IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (hst' : IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invMu1 z f n₂ p = μ₁ p ∧ invLambda2 z f n₁ p = lam₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invMu1 z' f n₂' p = μ₁ p ∧ invLambda2 z' f n₁' p = lam₂ p)
    (hz0 : z' p₀ = z p₀)
    (hx0 : isotropicUnitX z' f p₀ = isotropicUnitX z f p₀)
    (hy0 : isotropicUnitY z' f p₀ = isotropicUnitY z f p₀)
    (hn10 : n₁' p₀ = n₁ p₀) (hn20 : n₂' p₀ = n₂ p₀) :
    ∀ p ∈ Metric.ball p₀ r, z' p = z p := by
  have hfull := fullInvariants_of_secondType Metric.isOpen_ball hst hinv
  have hfull' := fullInvariants_of_secondType Metric.isOpen_ball hst' hinv'
  rw [isSecondTypeTimelikeSurface_def] at hst hst'
  exact timelikeSurface_unique_on_ball hst.1 hst'.1 hst.2.1.1 hst'.2.1.1 hfull hfull'
    hz0 hx0 hy0 hn10 hn20

/-- Lorentz rigidity on an open ball for timelike surfaces of second type: two smooth timelike
surfaces of second type with the same five invariants `(f, ν, λ₁, μ₁, λ₂)` on `Metric.ball p₀ r`
differ by a global affine Lorentz transformation `z' p = L (z p) + c`. -/
theorem fundamental_theorem_secondType_rigid {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hst : IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (hst' : IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invMu1 z f n₂ p = μ₁ p ∧ invLambda2 z f n₁ p = lam₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invMu1 z' f n₂' p = μ₁ p ∧ invLambda2 z' f n₁' p = lam₂ p) :
    ∃ (L : R41 →ₗ[ℝ] R41) (c : R41),
      PseudoEuclidean.IsLorentz31Transformation L ∧
      ∀ p ∈ Metric.ball p₀ r, z' p = L (z p) + c := by
  have hfull := fullInvariants_of_secondType Metric.isOpen_ball hst hinv
  have hfull' := fullInvariants_of_secondType Metric.isOpen_ball hst' hinv'
  rw [isSecondTypeTimelikeSurface_def] at hst hst'
  exact timelikeSurface_lorentz_rigid_on_ball hst.1 hst'.1 hst.2.1.1 hst'.2.1.1 hfull hfull'

/-- Repaired fundamental theorem for timelike surfaces of second type in Minkowski 4-space:
given five smooth functions `(f, ν, λ₁, μ₁, λ₂)` on an open domain `D ⊆ ℝ²` with `f > 0`,
`ν > 0`, `μ₁ ≠ 0`, `λ₂ ≠ 0`, satisfying the four repaired integrability equations
`SecondTypeConds`, and initial point `z₀ ∈ ℝ⁴₁` with geometric frame `{x₀, y₀, n₁₀, n₂₀}`, there
exist an open ball `Metric.ball p₀ r ⊆ D` (`r > 0`) and a unique smooth non-minimal timelike
surface of second type realizing the prescribed invariants and initial geometric frame
(`H = ‖H‖ • n₁ ≠ 0`). -/
theorem fundamental_theorem_secondType {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {f ν lam₁ μ₁ lam₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D) (hν_pos : ∀ p ∈ D, 0 < ν p)
    (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁0 : ∀ p ∈ D, μ₁ p ≠ 0) (hlam₂0 : ∀ p ∈ D, lam₂ p ≠ 0)
    (hcond : ∀ p ∈ D, SecondTypeConds f ν lam₁ μ₁ lam₂ p)
    (z₀ x₀ y₀ n₁₀ n₂₀ : R41) (hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ ∧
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
          invMu2 z f n₂ p = 0 ∧
          invBeta1 f n₁ n₂ p = secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ∧
          invBeta2 f n₁ n₂ p = secondTypeBeta2 f ν lam₁ μ₁ p) ∧
        (∀ z' n₁' n₂' : ℝ × ℝ → R41,
          IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂' →
          (∀ p ∈ Metric.ball p₀ r,
            invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
            invMu1 z' f n₂' p = μ₁ p ∧ invLambda2 z' f n₁' p = lam₂ p) →
          z' p₀ = z₀ →
          isotropicUnitX z' f p₀ = x₀ →
          isotropicUnitY z' f p₀ = y₀ →
          n₁' p₀ = n₁₀ →
          n₂' p₀ = n₂₀ →
          ∀ p ∈ Metric.ball p₀ r, z' p = z p) := by
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hβ₁ := contDiffOn_secondTypeBeta1 hD hf hfne hν hlam₁ hμ₁ hlam₂ hμ₁0 hlam₂0
  have hβ₂ := contDiffOn_secondTypeBeta2 hD hf hfne hν hlam₁ hμ₁ hμ₁0
  have hcomp : ∀ p ∈ D, IntegrabilityConds6 f ν lam₁ lam₂ μ₁ (fun _ ↦ 0)
      (secondTypeBeta1 f ν lam₁ μ₁ lam₂) (secondTypeBeta2 f ν lam₁ μ₁) p := fun p hp ↦
    (integrabilityConds6_iff_secondTypeConds hD hf hf_pos hν hlam₁ hμ₁ hlam₂
      hμ₁0 hlam₂0 hp).mpr (hcond p hp)
  obtain ⟨r, hr, hrD, z, n₁, n₂, hiso, htl, hfr, hz0, hx0, hy0, hn10, hn20, hH, hinv⟩ :=
    exists_timelikeSurface_of_integrabilityConds6 hD hp₀ hf hf_pos hν hlam₁ hlam₂ hμ₁
      contDiffOn_const hβ₁ hβ₂ hcomp z₀ x₀ y₀ n₁₀ n₂₀ hfr₀
  have hgf : IsGeomFrame (Metric.ball p₀ r) z f n₁ n₂ :=
    ⟨hfr, fun p hp ↦ by rw [(hinv p hp).1]; exact hν_pos p (hrD hp)⟩
  have hst : IsSecondTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ := by
    rw [isSecondTypeTimelikeSurface_def]
    refine ⟨hiso, hgf, fun p hp ↦ ?_⟩
    obtain ⟨_, _, hlam₂p, hμ₁p, hμ₂p, _, _⟩ := hinv p hp
    exact ⟨hμ₁p ▸ hμ₁0 p (hrD hp), hμ₂p, hlam₂p ▸ hlam₂0 p (hrD hp)⟩
  refine ⟨r, hr, hrD, z, n₁, n₂, hst, htl, hz0, hx0, hy0, hn10, hn20, fun p hp ↦ ?_, hinv, ?_⟩
  · obtain ⟨hHne, hνn, hHn⟩ :=
      invNu_eq_minkowskiNorm_meanCurvVec Metric.isOpen_ball hiso hgf hp
    exact ⟨hHne, hνn, hHn, hH p hp⟩
  · intro z' n₁' n₂' hst' hinv' hz0' hx0' hy0' hn10' hn20'
    exact fundamental_theorem_secondType_unique hst hst'
      (fun p hp ↦ by
        obtain ⟨a1, a2, a3, a4, _, _, _⟩ := hinv p hp
        exact ⟨a1, a2, a4, a3⟩)
      hinv' (hz0'.trans hz0.symm) (hx0'.trans hx0.symm) (hy0'.trans hy0.symm)
      (hn10'.trans hn10.symm) (hn20'.trans hn20.symm)

end FundamentalTheorem

/-! ### 4. Counterexample to Printed Equation (iv) and Intended-Domain Witness -/

section CounterexampleAndWitness

private lemma contDiffOn_mul_exp_snd (c a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ c * Real.exp (a * p.2)) Set.univ :=
  contDiffOn_const.mul ((contDiffOn_const.mul contDiff_snd.contDiffOn).exp)

private lemma contDiffOn_exp_snd (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.exp (a * p.2)) Set.univ :=
  (contDiffOn_const.mul contDiff_snd.contDiffOn).exp

private lemma du_mul_exp_snd (c a : ℝ) (p : ℝ × ℝ) :
    du (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p :=
    ((contDiffOn_mul_exp_snd c a).differentiableOn (by simp) p (Set.mem_univ p)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ p))
  exact (du_eq_deriv hdiff).trans (hasDerivAt_const p.1 (c * Real.exp (a * p.2))).deriv

private lemma du_exp_snd (a : ℝ) (p : ℝ × ℝ) :
    du (fun q : ℝ × ℝ ↦ Real.exp (a * q.2)) p = 0 := by
  have h := du_mul_exp_snd 1 a p
  simpa only [one_mul] using h

private lemma dv_mul_exp_snd (c a : ℝ) (p : ℝ × ℝ) :
    dv (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p = (c * a) * Real.exp (a * p.2) := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p :=
    ((contDiffOn_mul_exp_snd c a).differentiableOn (by simp) p (Set.mem_univ p)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ p))
  have hd : HasDerivAt (fun t : ℝ ↦ c * Real.exp (a * t))
      (c * (Real.exp (a * p.2) * (a * 1))) p.2 :=
    ((hasDerivAt_id p.2).const_mul a).exp.const_mul c
  rw [(dv_eq_deriv hdiff).trans hd.deriv]
  ring

private lemma dv_exp_snd (a : ℝ) (p : ℝ × ℝ) :
    dv (fun q : ℝ × ℝ ↦ Real.exp (a * q.2)) p = a * Real.exp (a * p.2) := by
  have h := dv_mul_exp_snd 1 a p
  simpa only [one_mul] using h

private lemma log_exp_three_snd_sq :
    (fun q : ℝ × ℝ ↦ Real.log (Real.exp (3 * q.2) ^ 2)) = fun q : ℝ × ℝ ↦ 6 * q.2 := by
  ext q
  rw [Real.log_pow, Real.log_exp]
  ring

private lemma du_six_snd (p : ℝ × ℝ) : du (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.2) p = 0 := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.2) p :=
    (differentiableAt_const (6 : ℝ)).mul differentiableAt_snd
  exact (du_eq_deriv hdiff).trans (hasDerivAt_const p.1 (6 * p.2)).deriv

private lemma dv_six_snd (p : ℝ × ℝ) : dv (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.2) p = 6 := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.2) p :=
    (differentiableAt_const (6 : ℝ)).mul differentiableAt_snd
  have hd : HasDerivAt (fun t : ℝ ↦ (6 : ℝ) * t) (6 * 1) p.2 :=
    (hasDerivAt_id p.2).const_mul 6
  rw [(dv_eq_deriv hdiff).trans hd.deriv, mul_one]

private lemma du_log_abs_mul_exp_snd {c : ℝ} (hc : c ≠ 0) (a : ℝ) (p : ℝ × ℝ) :
    du (fun q : ℝ × ℝ ↦ Real.log |c * Real.exp (a * q.2)|) p = 0 := by
  have hsm := contDiffOn_mul_exp_snd c a
  have hne : ∀ q ∈ (Set.univ : Set (ℝ × ℝ)), c * Real.exp (a * q.2) ≠ 0 :=
    fun q _ ↦ mul_ne_zero hc (Real.exp_ne_zero _)
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p :=
    (hsm.differentiableOn (by simp) p (Set.mem_univ p)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ p))
  rw [du_log_abs isOpen_univ hsm.continuousOn hne (Set.mem_univ p) hdiff,
    du_mul_exp_snd, zero_div]

private lemma dv_log_abs_mul_exp_snd {c : ℝ} (hc : c ≠ 0) (a : ℝ) (p : ℝ × ℝ) :
    dv (fun q : ℝ × ℝ ↦ Real.log |c * Real.exp (a * q.2)|) p = a := by
  have hsm := contDiffOn_mul_exp_snd c a
  have hne : ∀ q ∈ (Set.univ : Set (ℝ × ℝ)), c * Real.exp (a * q.2) ≠ 0 :=
    fun q _ ↦ mul_ne_zero hc (Real.exp_ne_zero _)
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * Real.exp (a * q.2)) p :=
    (hsm.differentiableOn (by simp) p (Set.mem_univ p)).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ p))
  rw [dv_log_abs isOpen_univ hsm.continuousOn hne (Set.mem_univ p) hdiff, dv_mul_exp_snd]
  have hne' : c * Real.exp (a * p.2) ≠ 0 := hne p (Set.mem_univ p)
  field_simp [hc, Real.exp_ne_zero (a * p.2)]

private lemma exp_sq_triple (v : ℝ) :
    Real.exp (3 * v) ^ 2 * Real.exp (-6 * v) ^ 2 * Real.exp (2 * v) ^ 2 = Real.exp (-2 * v) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; norm_num; ring

private lemma exp_beta2_id (v : ℝ) :
    Real.exp v * Real.exp (3 * v) * Real.exp (-6 * v) = Real.exp (-2 * v) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma secondTypeConds_both_congr_of_eventuallyEq
    {f ν ν' lam₁ lam₁' μ₁ μ₁' lam₂ lam₂' : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hν : ν =ᶠ[𝓝 p] ν') (hlam₁ : lam₁ =ᶠ[𝓝 p] lam₁')
    (hμ₁ : μ₁ =ᶠ[𝓝 p] μ₁') (hlam₂ : lam₂ =ᶠ[𝓝 p] lam₂') :
    (SecondTypeConds f ν lam₁ μ₁ lam₂ p ↔ SecondTypeConds f ν' lam₁' μ₁' lam₂' p) ∧
    (SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p ↔
      SecondTypePrintedConds f ν' lam₁' μ₁' lam₂' p) := by
  have hduν_ev : du ν =ᶠ[𝓝 p] du ν' :=
    hν.eventually_nhds.mono fun _ hq ↦ du_congr_of_eventuallyEq hq
  have hdvν_ev : dv ν =ᶠ[𝓝 p] dv ν' :=
    hν.eventually_nhds.mono fun _ hq ↦ dv_congr_of_eventuallyEq hq
  have hdvlam₁_ev : dv lam₁ =ᶠ[𝓝 p] dv lam₁' :=
    hlam₁.eventually_nhds.mono fun _ hq ↦ dv_congr_of_eventuallyEq hq
  have hlogμ₁_ev : (fun q ↦ Real.log |μ₁ q|) =ᶠ[𝓝 p] fun q ↦ Real.log |μ₁' q| :=
    hμ₁.mono fun _ hq ↦ congrArg (fun x ↦ Real.log |x|) hq
  have hloglam₂_ev : (fun q ↦ Real.log |lam₂ q|) =ᶠ[𝓝 p] fun q ↦ Real.log |lam₂' q| :=
    hlam₂.mono fun _ hq ↦ congrArg (fun x ↦ Real.log |x|) hq
  constructor <;>
    (try rw [secondTypeConds_def, secondTypeConds_def]) <;>
    (try rw [secondTypePrintedConds_def, secondTypePrintedConds_def])
  all_goals
    rw [hν.self_of_nhds, hlam₁.self_of_nhds, hμ₁.self_of_nhds, hlam₂.self_of_nhds,
      du_congr_of_eventuallyEq hν, dv_congr_of_eventuallyEq hν,
      du_congr_of_eventuallyEq hlam₁, dv_congr_of_eventuallyEq hlam₁,
      dv_congr_of_eventuallyEq hμ₁, du_congr_of_eventuallyEq hlam₂,
      du_congr_of_eventuallyEq hduν_ev, du_congr_of_eventuallyEq hdvν_ev,
      du_congr_of_eventuallyEq hdvlam₁_ev, dv_congr_of_eventuallyEq hdvlam₁_ev,
      du_congr_of_eventuallyEq hlogμ₁_ev, dv_congr_of_eventuallyEq hlogμ₁_ev,
      dv_congr_of_eventuallyEq hloglam₂_ev]

private lemma expAnsatz_secondTypeBeta2 {c₀ c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0) (p : ℝ × ℝ) :
    secondTypeBeta2 (fun q ↦ Real.exp (3 * q.2)) (fun _ ↦ c₀)
      (fun q ↦ c₁ * Real.exp (-2 * q.2)) (fun q ↦ c₂ * Real.exp (-6 * q.2)) p =
      (4 * c₁ / c₂) * Real.exp p.2 := by
  rw [secondTypeBeta2_def, du_const, dv_mul_exp_snd, log_exp_three_snd_sq, dv_six_snd]
  have hden : Real.exp (3 * p.2) * (c₂ * Real.exp (-6 * p.2)) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (mul_ne_zero hc₂ (Real.exp_ne_zero _))
  rw [div_eq_iff hden]
  have h : (4 * c₁ / c₂) * Real.exp p.2 * (Real.exp (3 * p.2) * (c₂ * Real.exp (-6 * p.2))) =
      (4 * c₁) * (Real.exp p.2 * Real.exp (3 * p.2) * Real.exp (-6 * p.2)) := by
    field_simp [hc₂]
  rw [h, exp_beta2_id]
  ring

private lemma expAnsatz_conds_iff {c₀ c₁ c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hprod : c₁ * c₃ = c₀ ^ 2) (p : ℝ × ℝ) :
    (SecondTypeConds (fun q ↦ Real.exp (3 * q.2)) (fun _ ↦ c₀)
        (fun q ↦ c₁ * Real.exp (-2 * q.2)) (fun q ↦ c₂ * Real.exp (-6 * q.2))
        (fun q ↦ c₃ * Real.exp (2 * q.2)) p ↔
      8 * c₀ * c₁ + c₂ ^ 2 * c₃ ^ 2 = 0) ∧
    (SecondTypePrintedConds (fun q ↦ Real.exp (3 * q.2)) (fun _ ↦ c₀)
        (fun q ↦ c₁ * Real.exp (-2 * q.2)) (fun q ↦ c₂ * Real.exp (-6 * q.2))
        (fun q ↦ c₃ * Real.exp (2 * q.2)) p ↔
      c₂ ^ 2 * c₃ ^ 2 - 24 * c₀ * c₁ = 0) := by
  have hdvf : dv (fun q : ℝ × ℝ ↦ Real.exp (3 * q.2)) = fun q ↦ 3 * Real.exp (3 * q.2) := by
    ext q; exact dv_exp_snd 3 q
  have hdvlam₁ : dv (fun q : ℝ × ℝ ↦ c₁ * Real.exp (-2 * q.2)) =
      fun q ↦ (c₁ * -2) * Real.exp (-2 * q.2) := by
    ext q; exact dv_mul_exp_snd c₁ (-2) q
  have hduν : du (fun _ : ℝ × ℝ ↦ c₀) = fun _ ↦ (0 : ℝ) := by ext q; exact du_const c₀ q
  have hdvν : dv (fun _ : ℝ × ℝ ↦ c₀) = fun _ ↦ (0 : ℝ) := by ext q; exact dv_const c₀ q
  have hdvlog : dv (fun q : ℝ × ℝ ↦ (6 : ℝ) * q.2) = fun _ ↦ (6 : ℝ) := by
    ext q; exact dv_six_snd q
  have hprod_p : (c₁ * Real.exp (-2 * p.2)) * (c₃ * Real.exp (2 * p.2)) = c₀ ^ 2 := by
    calc (c₁ * Real.exp (-2 * p.2)) * (c₃ * Real.exp (2 * p.2))
        = (c₁ * c₃) * (Real.exp (-2 * p.2) * Real.exp (2 * p.2)) := by ring
      _ = c₀ ^ 2 * Real.exp (-2 * p.2 + 2 * p.2) := by rw [hprod, ← Real.exp_add]
      _ = c₀ ^ 2 := by simp
  have hexp_sq : Real.exp (3 * p.2) ^ 2 * (c₂ * Real.exp (-6 * p.2)) ^ 2 *
      (c₃ * Real.exp (2 * p.2)) ^ 2 = c₂ ^ 2 * c₃ ^ 2 * Real.exp (-2 * p.2) := by
    calc Real.exp (3 * p.2) ^ 2 * (c₂ * Real.exp (-6 * p.2)) ^ 2 *
          (c₃ * Real.exp (2 * p.2)) ^ 2
        = c₂ ^ 2 * c₃ ^ 2 * (Real.exp (3 * p.2) ^ 2 * Real.exp (-6 * p.2) ^ 2 *
            Real.exp (2 * p.2) ^ 2) := by ring
      _ = c₂ ^ 2 * c₃ ^ 2 * Real.exp (-2 * p.2) := by rw [exp_sq_triple]
  have h1 : du (fun q : ℝ × ℝ ↦ c₃ * Real.exp (2 * q.2)) p + dv (fun _ : ℝ × ℝ ↦ c₀) p +
      du (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p * (c₃ * Real.exp (2 * p.2)) = 0 := by
    rw [log_exp_three_snd_sq, du_mul_exp_snd, dv_const, du_six_snd]; ring
  have h2 : dv (fun q : ℝ × ℝ ↦ c₂ * Real.exp (-6 * q.2)) p +
      dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p * (c₂ * Real.exp (-6 * p.2)) -
      ((c₀ ^ 2 - (c₁ * Real.exp (-2 * p.2)) * (c₃ * Real.exp (2 * p.2))) /
        ((c₃ * Real.exp (2 * p.2)) * (c₂ * Real.exp (-6 * p.2)))) *
        (du (fun _ : ℝ × ℝ ↦ c₀) p + dv (fun q ↦ c₁ * Real.exp (-2 * q.2)) p +
          dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p *
            (c₁ * Real.exp (-2 * p.2))) = 0 := by
    rw [log_exp_three_snd_sq, dv_mul_exp_snd, hdvlog, hprod_p]; ring
  have h3 : (2 * Real.exp (3 * p.2) * du (dv (fun q : ℝ × ℝ ↦ Real.exp (3 * q.2))) p -
      2 * du (fun q : ℝ × ℝ ↦ Real.exp (3 * q.2)) p *
        dv (fun q : ℝ × ℝ ↦ Real.exp (3 * q.2)) p) / Real.exp (3 * p.2) ^ 4 -
      (c₀ ^ 2 - (c₁ * Real.exp (-2 * p.2)) * (c₃ * Real.exp (2 * p.2))) = 0 := by
    rw [hdvf, du_mul_exp_snd, du_exp_snd, hprod_p]; ring
  have hne : Real.exp (-2 * p.2) ≠ 0 := Real.exp_ne_zero _
  constructor
  · rw [secondTypeConds_def]
    have heval :
        (c₃ * Real.exp (2 * p.2)) *
            (du (du (fun _ : ℝ × ℝ ↦ c₀)) p +
              du (dv (fun q ↦ c₁ * Real.exp (-2 * q.2))) p +
              du (fun q ↦ c₁ * Real.exp (-2 * q.2)) p *
                dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p +
              (c₁ * Real.exp (-2 * p.2)) *
                du (dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2))) p) +
          c₀ *
            (du (dv (fun _ : ℝ × ℝ ↦ c₀)) p +
              dv (dv (fun q ↦ c₁ * Real.exp (-2 * q.2))) p +
              dv (fun q ↦ c₁ * Real.exp (-2 * q.2)) p *
                dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p +
              (c₁ * Real.exp (-2 * p.2)) *
                dv (dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2))) p) +
          Real.exp (3 * p.2) ^ 2 * (c₂ * Real.exp (-6 * p.2)) ^ 2 *
            (c₃ * Real.exp (2 * p.2)) ^ 2 -
          (du (fun _ : ℝ × ℝ ↦ c₀) p + dv (fun q ↦ c₁ * Real.exp (-2 * q.2)) p +
              (c₁ * Real.exp (-2 * p.2)) * dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p) *
            ((c₃ * Real.exp (2 * p.2)) *
                du (fun q ↦ Real.log |c₂ * Real.exp (-6 * q.2)|) p -
              dv (fun _ : ℝ × ℝ ↦ c₀) p +
              c₀ * dv (fun q ↦ Real.log |c₂ * Real.exp (-6 * q.2)|) p +
              c₀ * dv (fun q ↦ Real.log |c₃ * Real.exp (2 * q.2)|) p) =
          (8 * c₀ * c₁ + c₂ ^ 2 * c₃ ^ 2) * Real.exp (-2 * p.2) := by
      rw [log_exp_three_snd_sq, hduν, hdvν, hdvlam₁, hdvlog, du_const, du_const, dv_const,
        du_mul_exp_snd, du_mul_exp_snd, dv_mul_exp_snd,
        du_log_abs_mul_exp_snd hc₂, dv_log_abs_mul_exp_snd hc₂, dv_log_abs_mul_exp_snd hc₃,
        hexp_sq]
      ring
    rw [heval, mul_eq_zero]
    exact ⟨fun h ↦ h.2.2.2.resolve_right hne, fun h ↦ ⟨h1, h2, h3, Or.inl h⟩⟩
  · rw [secondTypePrintedConds_def]
    have heval :
        (c₃ * Real.exp (2 * p.2)) *
            (du (du (fun _ : ℝ × ℝ ↦ c₀)) p +
              du (dv (fun q ↦ c₁ * Real.exp (-2 * q.2))) p +
              du (fun q ↦ c₁ * Real.exp (-2 * q.2)) p *
                dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p +
              (c₁ * Real.exp (-2 * p.2)) *
                du (dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2))) p) +
          c₀ *
            (du (dv (fun _ : ℝ × ℝ ↦ c₀)) p +
              dv (dv (fun q ↦ c₁ * Real.exp (-2 * q.2))) p +
              dv (fun q ↦ c₁ * Real.exp (-2 * q.2)) p *
                dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p +
              (c₁ * Real.exp (-2 * p.2)) *
                dv (dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2))) p) +
          Real.exp (3 * p.2) ^ 2 * (c₂ * Real.exp (-6 * p.2)) ^ 2 *
            (c₃ * Real.exp (2 * p.2)) ^ 2 -
          (du (fun _ : ℝ × ℝ ↦ c₀) p + dv (fun q ↦ c₁ * Real.exp (-2 * q.2)) p +
              (c₁ * Real.exp (-2 * p.2)) * dv (fun q ↦ Real.log (Real.exp (3 * q.2) ^ 2)) p) *
            ((c₃ * Real.exp (2 * p.2)) *
                du (fun q ↦ Real.log |c₂ * Real.exp (-6 * q.2)|) p +
              dv (fun _ : ℝ × ℝ ↦ c₀) p -
              c₀ * dv (fun q ↦ Real.log |c₂ * Real.exp (-6 * q.2)|) p -
              c₀ * dv (fun q ↦ Real.log |c₃ * Real.exp (2 * q.2)|) p) =
          (c₂ ^ 2 * c₃ ^ 2 - 24 * c₀ * c₁) * Real.exp (-2 * p.2) := by
      rw [log_exp_three_snd_sq, hduν, hdvν, hdvlam₁, hdvlog, du_const, du_const, dv_const,
        du_mul_exp_snd, du_mul_exp_snd, dv_mul_exp_snd,
        du_log_abs_mul_exp_snd hc₂, dv_log_abs_mul_exp_snd hc₂, dv_log_abs_mul_exp_snd hc₃,
        hexp_sq]
      ring
    rw [heval, mul_eq_zero]
    exact ⟨fun h ↦ h.2.2.2.resolve_right hne, fun h ↦ ⟨h1, h2, h3, Or.inl h⟩⟩

/-- Counterexample to the verbatim printed fourth equation in the source paper for timelike
surfaces of second type: the smooth quintuple `(f, ν, λ₁, μ₁, λ₂)` defined on `ℝ²` by
`f(u, v) = exp(3v)`, `ν(u, v) = 6`, `λ₁(u, v) = 36 exp(-2v)`, `μ₁(u, v) = 72 exp(-6v)`, and
`λ₂(u, v) = exp(2v)` satisfies `f > 0`, `ν > 0`, `μ₁ ≠ 0`, `λ₂ ≠ 0`, `β₁² + β₂² > 0`, and
`SecondTypePrintedConds` everywhere on `ℝ²`, yet fails `SecondTypeConds` at every point and
admits no realizing timelike surface of second type on any nonempty open set `D₀ ⊆ ℝ²`. -/
theorem secondType_printed_counterexample :
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (3 * p.2)
    let ν : ℝ × ℝ → ℝ := fun _ ↦ 6
    let lam₁ : ℝ × ℝ → ℝ := fun p ↦ 36 * Real.exp (-2 * p.2)
    let μ₁ : ℝ × ℝ → ℝ := fun p ↦ 72 * Real.exp (-6 * p.2)
    let lam₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (2 * p.2)
    ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) ν Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam₁ Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) μ₁ Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam₂ Set.univ ∧
    (∀ p : ℝ × ℝ, 0 < f p ∧ 0 < ν p ∧ μ₁ p ≠ 0 ∧ lam₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ,
      secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ^ 2 + secondTypeBeta2 f ν lam₁ μ₁ p ^ 2 > 0) ∧
    (∀ p : ℝ × ℝ, SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p) ∧
    (∀ p : ℝ × ℝ, ¬ SecondTypeConds f ν lam₁ μ₁ lam₂ p) ∧
    (∀ D₀ : Set (ℝ × ℝ), IsOpen D₀ → D₀.Nonempty →
      ¬ ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsSecondTypeTimelikeSurface D₀ z f n₁ n₂ ∧
        ∀ p ∈ D₀,
          invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
          invMu1 z f n₂ p = μ₁ p ∧ invLambda2 z f n₁ p = lam₂ p) := by
  intro f ν lam₁ μ₁ lam₂
  have hlam₂_eq : lam₂ = fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (2 * p.2) := by
    ext q; simp [lam₂]
  have hiff : ∀ p, (SecondTypeConds f ν lam₁ μ₁ lam₂ p ↔
        8 * (6 : ℝ) * 36 + 72 ^ 2 * 1 ^ 2 = 0) ∧
      (SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p ↔
        72 ^ 2 * 1 ^ 2 - 24 * (6 : ℝ) * 36 = 0) := fun p ↦ by
    rw [hlam₂_eq]
    exact expAnsatz_conds_iff (by norm_num) (by norm_num) (by norm_num) p
  have hnot : ∀ p : ℝ × ℝ, ¬ SecondTypeConds f ν lam₁ μ₁ lam₂ p := fun p h ↦ by
    have h0 := (hiff p).1.mp h
    norm_num at h0
  refine ⟨contDiffOn_exp_snd 3, contDiffOn_const, contDiffOn_mul_exp_snd 36 (-2),
    contDiffOn_mul_exp_snd 72 (-6), contDiffOn_exp_snd 2, ?_, ?_, ?_, hnot, ?_⟩
  · intro p
    exact ⟨Real.exp_pos _, by norm_num, mul_ne_zero (by norm_num) (Real.exp_ne_zero _),
      Real.exp_ne_zero _⟩
  · intro p
    have hβ₂ : secondTypeBeta2 f ν lam₁ μ₁ p = 2 * Real.exp p.2 := by
      simpa only [show (4 * (36 : ℝ) / 72) = 2 by norm_num] using
        expAnsatz_secondTypeBeta2 (c₀ := 6) (c₁ := 36) (by norm_num : (72 : ℝ) ≠ 0) p
    rw [hβ₂]
    have hsq : 0 < (2 * Real.exp p.2) ^ 2 := sq_pos_of_pos (mul_pos two_pos (Real.exp_pos _))
    linarith [sq_nonneg (secondTypeBeta1 f ν lam₁ μ₁ lam₂ p)]
  · intro p
    exact (hiff p).2.mpr (by norm_num)
  · rintro D₀ hD₀ ⟨p, hp⟩ ⟨z, n₁, n₂, hst, hinv⟩
    have hsc := secondTypeConds_of_geomFrame hD₀ hst hp
    have hevν : invNu z f n₁ =ᶠ[𝓝 p] ν :=
      Filter.eventuallyEq_of_mem (hD₀.mem_nhds hp) fun q hq ↦ (hinv q hq).1
    have hevlam₁ : invLambda1 z f n₁ =ᶠ[𝓝 p] lam₁ :=
      Filter.eventuallyEq_of_mem (hD₀.mem_nhds hp) fun q hq ↦ (hinv q hq).2.1
    have hevμ₁ : invMu1 z f n₂ =ᶠ[𝓝 p] μ₁ :=
      Filter.eventuallyEq_of_mem (hD₀.mem_nhds hp) fun q hq ↦ (hinv q hq).2.2.1
    have hevlam₂ : invLambda2 z f n₁ =ᶠ[𝓝 p] lam₂ :=
      Filter.eventuallyEq_of_mem (hD₀.mem_nhds hp) fun q hq ↦ (hinv q hq).2.2.2
    exact hnot p
      ((secondTypeConds_both_congr_of_eventuallyEq hevν hevlam₁ hevμ₁ hevlam₂).1.mp hsc)

private lemma standard_geomFrame :
    IsMinkowskiGeomFrame (![1, 0, 0, 1] : R41) (![-(1 / 2 : ℝ), 0, 0, 1 / 2] : R41)
      (![0, 1, 0, 0] : R41) (![0, 0, 1, 0] : R41) := by
  rw [isMinkowskiGeomFrame_iff]
  simp only [minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Intended-domain witness for the repaired fundamental theorem: the smooth quintuple
`f(u, v) = exp(3v)`, `ν(u, v) = 1`, `λ₁(u, v) = -(1/2) exp(-2v)`, `μ₁(u, v) = exp(-6v)`, and
`λ₂(u, v) = -2 exp(2v)` satisfies all hypotheses of `fundamental_theorem_secondType` on `ℝ²`
with `ν > 0` and `β₁² + β₂² > 0`, fails `SecondTypePrintedConds` everywhere, and integrates via
`fundamental_theorem_secondType` at `(0, 0)` to a genuine non-minimal, non-PMC timelike surface
of second type in `ℝ⁴₁` whose realized invariants violate `SecondTypePrintedConds`. -/
theorem secondType_intended_domain_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (3 * p.2)
    let ν : ℝ × ℝ → ℝ := fun _ ↦ 1
    let lam₁ : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * Real.exp (-2 * p.2)
    let μ₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-6 * p.2)
    let lam₂ : ℝ × ℝ → ℝ := fun p ↦ -2 * Real.exp (2 * p.2)
    ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) ν Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam₁ Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) μ₁ Set.univ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam₂ Set.univ ∧
    (∀ p : ℝ × ℝ, 0 < f p ∧ 0 < ν p ∧ μ₁ p ≠ 0 ∧ lam₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ,
      secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ^ 2 + secondTypeBeta2 f ν lam₁ μ₁ p ^ 2 > 0) ∧
    (∀ p : ℝ × ℝ, SecondTypeConds f ν lam₁ μ₁ lam₂ p) ∧
    (∀ p : ℝ × ℝ, ¬ SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p) ∧
    (∃ r > 0, ∃ z n₁ n₂ : ℝ × ℝ → R41,
      IsSecondTypeTimelikeSurface (Metric.ball (0, 0) r) z f n₁ n₂ ∧
      IsTimelikeSurface (Metric.ball (0, 0) r) z ∧
      (∀ p ∈ Metric.ball (0, 0) r, meanCurvVec z f p ≠ 0) ∧
      ¬ HasParallelMeanCurvVec (Metric.ball (0, 0) r) z f (meanCurvVec z f) ∧
      (∀ p ∈ Metric.ball (0, 0) r,
        ¬ SecondTypePrintedConds f (invNu z f n₁) (invLambda1 z f n₁)
            (invMu1 z f n₂) (invLambda2 z f n₁) p) ∧
      (∀ p ∈ Metric.ball (0, 0) r,
        invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
        invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
        invMu2 z f n₂ p = 0 ∧
        invBeta1 f n₁ n₂ p = secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ∧
        invBeta2 f n₁ n₂ p = secondTypeBeta2 f ν lam₁ μ₁ p)) := by
  intro f ν lam₁ μ₁ lam₂
  have hf_sm := contDiffOn_exp_snd 3
  have hν_sm : ContDiffOn ℝ (⊤ : ℕ∞) ν Set.univ := contDiffOn_const
  have hlam₁_sm := contDiffOn_mul_exp_snd (-(1 / 2 : ℝ)) (-2)
  have hμ₁_sm := contDiffOn_exp_snd (-6)
  have hlam₂_sm := contDiffOn_mul_exp_snd (-2) 2
  have hpos : ∀ p : ℝ × ℝ, 0 < f p ∧ 0 < ν p ∧ μ₁ p ≠ 0 ∧ lam₂ p ≠ 0 := fun p ↦
    ⟨Real.exp_pos _, by norm_num, Real.exp_ne_zero _,
      mul_ne_zero (by norm_num) (Real.exp_ne_zero _)⟩
  have hμ₁_eq : μ₁ = fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-6 * p.2) := by
    ext q; simp [μ₁]
  have hiff : ∀ p, (SecondTypeConds f ν lam₁ μ₁ lam₂ p ↔
        8 * (1 : ℝ) * -(1 / 2 : ℝ) + 1 ^ 2 * (-2) ^ 2 = 0) ∧
      (SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p ↔
        1 ^ 2 * (-2) ^ 2 - 24 * (1 : ℝ) * -(1 / 2 : ℝ) = 0) := fun p ↦ by
    rw [hμ₁_eq]
    exact expAnsatz_conds_iff (by norm_num) (by norm_num) (by norm_num) p
  have hβ_pos : ∀ p : ℝ × ℝ,
      secondTypeBeta1 f ν lam₁ μ₁ lam₂ p ^ 2 + secondTypeBeta2 f ν lam₁ μ₁ p ^ 2 > 0 := by
    intro p
    have hβ₂ : secondTypeBeta2 f ν lam₁ μ₁ p = -2 * Real.exp p.2 := by
      rw [hμ₁_eq]
      simpa only [show (4 * (-(1 / 2 : ℝ)) / 1) = -2 by norm_num] using
        expAnsatz_secondTypeBeta2 (c₀ := 1) (c₁ := -(1 / 2 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0) p
    rw [hβ₂]
    have hsq : 0 < (-2 * Real.exp p.2) ^ 2 := by
      have : (-2 * Real.exp p.2) ^ 2 = (2 * Real.exp p.2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_pos (mul_pos two_pos (Real.exp_pos _))
    linarith [sq_nonneg (secondTypeBeta1 f ν lam₁ μ₁ lam₂ p)]
  have hcond : ∀ p : ℝ × ℝ, SecondTypeConds f ν lam₁ μ₁ lam₂ p :=
    fun p ↦ (hiff p).1.mpr (by norm_num)
  have hnot_printed : ∀ p : ℝ × ℝ, ¬ SecondTypePrintedConds f ν lam₁ μ₁ lam₂ p := fun p h ↦ by
    have h0 := (hiff p).2.mp h
    norm_num at h0
  obtain ⟨r, hr, _, z, n₁, n₂, hst, htl, _, _, _, _, _, hH, hinv, _⟩ :=
    fundamental_theorem_secondType isOpen_univ (Set.mem_univ (0, 0))
      hf_sm (fun p _ ↦ (hpos p).1) hν_sm (fun p _ ↦ (hpos p).2.1) hlam₁_sm hμ₁_sm hlam₂_sm
      (fun p _ ↦ (hpos p).2.2.1) (fun p _ ↦ (hpos p).2.2.2)
      (fun p _ ↦ hcond p)
      0 ![1, 0, 0, 1] ![-(1 / 2 : ℝ), 0, 0, 1 / 2] ![0, 1, 0, 0] ![0, 0, 1, 0]
      standard_geomFrame
  have hnonmin : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r, meanCurvVec z f p ≠ 0 :=
    fun p hp ↦ (hH p hp).1
  have hnot_pmc : ¬ HasParallelMeanCurvVec (Metric.ball ((0 : ℝ), (0 : ℝ)) r) z f
      (meanCurvVec z f) := by
    intro hpmc
    have hst' := hst
    rw [isSecondTypeTimelikeSurface_def] at hst'
    have hpar := (hasParallelMeanCurvVec_iff Metric.isOpen_ball
      (convex_ball ((0 : ℝ), (0 : ℝ)) r).isPreconnected hst'.1 hst'.2.1.1 hnonmin).mp hpmc
    have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := Metric.mem_ball_self hr
    obtain ⟨hβ10, hβ20⟩ := hpar.1 (0, 0) hp0
    obtain ⟨_, _, _, _, _, hβ1eq, hβ2eq⟩ := hinv (0, 0) hp0
    have hpos0 := hβ_pos (0, 0)
    rw [← hβ1eq, ← hβ2eq, hβ10, hβ20] at hpos0
    norm_num at hpos0
  have hsurf_not_printed : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r,
      ¬ SecondTypePrintedConds f (invNu z f n₁) (invLambda1 z f n₁)
          (invMu1 z f n₂) (invLambda2 z f n₁) p := by
    intro p hp hpr
    have hevν : invNu z f n₁ =ᶠ[𝓝 p] ν :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hinv q hq).1
    have hevlam₁ : invLambda1 z f n₁ =ᶠ[𝓝 p] lam₁ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hinv q hq).2.1
    have hevμ₁ : invMu1 z f n₂ =ᶠ[𝓝 p] μ₁ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hinv q hq).2.2.2.1
    have hevlam₂ : invLambda2 z f n₁ =ᶠ[𝓝 p] lam₂ :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) fun q hq ↦ (hinv q hq).2.2.1
    exact hnot_printed p
      ((secondTypeConds_both_congr_of_eventuallyEq hevν hevlam₁ hevμ₁ hevlam₂).2.mp hpr)
  exact ⟨hf_sm, hν_sm, hlam₁_sm, hμ₁_sm, hlam₂_sm, hpos, hβ_pos, hcond, hnot_printed,
    ⟨r, hr, z, n₁, n₂, hst, htl, hnonmin, hnot_pmc, hsurf_not_printed, hinv⟩⟩

end CounterexampleAndWitness

end Papers.arxiv_2403_06721
