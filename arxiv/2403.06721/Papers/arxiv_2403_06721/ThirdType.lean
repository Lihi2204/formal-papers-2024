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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-!
# Fundamental Theorem for Timelike Surfaces of Third Type in `ℝ⁴₁`

Formalization of Subcase II(b) (`μ₂ = 0` and `λ₂ = 0`, timelike surfaces of third type) from
Section 3 of Bencheva--Milousheva (`arXiv:2403.06721`):

1. Definition of timelike surfaces of third type (`IsThirdTypeTimelikeSurface`), the induced
   invariants `thirdTypeNu` ($\nu = f^{-1} \sqrt{(\ln f^2)_{uv}}$) and `thirdTypeBeta1`
   ($\beta_1 = -((\ln f^2)_{uv})^{-1/2}((\mu_1)_v + \mu_1 (\ln f^2)_v)$), and the three reduced
   integrability equations `ThirdTypeConds`.
2. Equivalence `integrabilityConds6_iff_thirdTypeConds` between the six Gauss--Codazzi--Ricci
   equations `IntegrabilityConds6` (with `λ₂ = μ₂ = β₂ = 0`) and `ThirdTypeConds`, together with
   necessity `thirdType_invariants_of_geomFrame` for every non-minimal (`ν > 0`) third-type
   timelike surface.
3. Fundamental existence and uniqueness theorem `fundamental_theorem_thirdType`, ball uniqueness
   `fundamental_theorem_thirdType_unique`, and Lorentz motion rigidity
   `fundamental_theorem_thirdType_rigid` in $\mathbb{R}^4_1$.
4. Intended-domain non-vacuity witness `thirdType_intended_domain_witness` constructing a genuine
   non-minimal, non-inflection, non-parallel mean curvature timelike surface of third type in
   $\mathbb{R}^4_1$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_06721.IsThirdTypeTimelikeSurface`,
  `Papers.arxiv_2403_06721.isThirdTypeTimelikeSurface_def`,
  `Papers.arxiv_2403_06721.thirdTypeNu`,
  `Papers.arxiv_2403_06721.thirdTypeNu_def`,
  `Papers.arxiv_2403_06721.thirdTypeBeta1`,
  `Papers.arxiv_2403_06721.thirdTypeBeta1_def`,
  `Papers.arxiv_2403_06721.ThirdTypeConds`,
  `Papers.arxiv_2403_06721.thirdTypeConds_def`,
  `Papers.arxiv_2403_06721.thirdTypeConds_iff_explicit`.
- `Papers.arxiv_2403_06721.integrabilityConds6_iff_thirdTypeConds`,
  `Papers.arxiv_2403_06721.thirdType_invariants_of_geomFrame`.
- `Papers.arxiv_2403_06721.fundamental_theorem_thirdType_unique`,
  `Papers.arxiv_2403_06721.fundamental_theorem_thirdType_rigid`,
  `Papers.arxiv_2403_06721.fundamental_theorem_thirdType`.
- `Papers.arxiv_2403_06721.thirdType_intended_domain_witness`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 3, Subcase II(b)
  (`Theorem \ref{Th:FundTh6f2}`, lines 613--692).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Third-Type Timelike Surfaces, Reduced Invariants, and Integrability Equations -/

section Definitions

/-- A smooth non-minimal isotropic timelike surface `(D, z, f)` with geometric frame `(n₁, n₂)`
(`H = ‖H‖ • n₁ ≠ 0`) is of third type if `μ₁ ≠ 0`, `μ₂ = 0`, and `λ₂ = 0` everywhere on `D`. -/
def IsThirdTypeTimelikeSurface (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) : Prop :=
  IsIsotropicTimelikeParam D z f ∧
  IsGeomFrame D z f n₁ n₂ ∧
  (∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p = 0 ∧ invLambda2 z f n₁ p = 0)

/-- Definitional unfolding of `IsThirdTypeTimelikeSurface`. -/
theorem isThirdTypeTimelikeSurface_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) :
    IsThirdTypeTimelikeSurface D z f n₁ n₂ =
      (IsIsotropicTimelikeParam D z f ∧
        IsGeomFrame D z f n₁ n₂ ∧
        (∀ p ∈ D, invMu1 z f n₂ p ≠ 0 ∧ invMu2 z f n₂ p = 0 ∧ invLambda2 z f n₁ p = 0)) :=
  rfl

/-- Mean curvature invariant `ν = f⁻¹ √((ln f²)_{uv})` determined by `f` on a third-type timelike
surface. -/
noncomputable def thirdTypeNu (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p)

/-- Definitional unfolding of `thirdTypeNu`. -/
theorem thirdTypeNu_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    thirdTypeNu f p = (f p)⁻¹ * Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p) :=
  rfl

/-- First normal connection invariant
`β₁ = -(√((ln f²)_{uv}))⁻¹ ((μ₁)_v + μ₁ (ln f²)_v)` on a third-type timelike surface. -/
noncomputable def thirdTypeBeta1 (f μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p))⁻¹ *
    (dv μ₁ p + μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p)

/-- Definitional unfolding of `thirdTypeBeta1`. -/
theorem thirdTypeBeta1_def (f μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    thirdTypeBeta1 f μ₁ p =
      -(Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p))⁻¹ *
        (dv μ₁ p + μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p) :=
  rfl

/-- The three partial differential integrability conditions characterizing timelike surfaces of
third type in terms of `(f, λ₁, μ₁)`. -/
def ThirdTypeConds (f lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  dv (fun q ↦ (f q ^ 2)⁻¹ * du (dv (fun r ↦ Real.log (f r ^ 2))) q) p = 0 ∧
  dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p + du (thirdTypeNu f) p = 0 ∧
  dv (dv μ₁) p + dv μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
    μ₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p = 0

/-- Definitional unfolding of `ThirdTypeConds`. -/
theorem thirdTypeConds_def (f lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ThirdTypeConds f lam₁ μ₁ p =
      (dv (fun q ↦ (f q ^ 2)⁻¹ * du (dv (fun r ↦ Real.log (f r ^ 2))) q) p = 0 ∧
        dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p + du (thirdTypeNu f) p = 0 ∧
        dv (dv μ₁) p + dv μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
          μ₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p = 0) :=
  rfl

/-- Explicit unfolding of `ThirdTypeConds` expanding `thirdTypeNu` inline. -/
theorem thirdTypeConds_iff_explicit (f lam₁ μ₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ThirdTypeConds f lam₁ μ₁ p ↔
      dv (fun q ↦ (f q ^ 2)⁻¹ * du (dv (fun r ↦ Real.log (f r ^ 2))) q) p = 0 ∧
      dv lam₁ p + lam₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
        du (fun q ↦ (f q)⁻¹ * Real.sqrt (du (dv (fun r ↦ Real.log (f r ^ 2))) q)) p = 0 ∧
      dv (dv μ₁) p + dv μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p +
        μ₁ p * dv (dv (fun q ↦ Real.log (f q ^ 2))) p = 0 :=
  Iff.rfl

/-- Positivity of `thirdTypeNu f p` when `f p > 0` and `(ln f²)_{uv}(p) > 0`. -/
lemma thirdTypeNu_pos {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : 0 < f p)
    (hlog : 0 < du (dv (fun q ↦ Real.log (f q ^ 2))) p) :
    0 < thirdTypeNu f p := by
  rw [thirdTypeNu_def]
  exact mul_pos (inv_pos.mpr hf) (Real.sqrt_pos.mpr hlog)

/-- Square identity `thirdTypeNu f p ^ 2 = f(p)⁻² (ln f²)_{uv}(p)` when `(ln f²)_{uv}(p) ≥ 0`. -/
lemma thirdTypeNu_sq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hlog : 0 ≤ du (dv (fun q ↦ Real.log (f q ^ 2))) p) :
    thirdTypeNu f p ^ 2 = (f p ^ 2)⁻¹ * du (dv (fun q ↦ Real.log (f q ^ 2))) p := by
  rw [thirdTypeNu_def, mul_pow, inv_pow, Real.sq_sqrt hlog]

private lemma contDiffOn_sqrt_of_pos {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g D) (hg_pos : ∀ q ∈ D, 0 < g q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.sqrt (g q)) D := by
  have hrpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ g q ^ (1 / 2 : ℝ)) D :=
    hg.rpow_const_of_ne fun q hq ↦ ne_of_gt (hg_pos q hq)
  exact hrpow.congr fun q _ ↦ Real.sqrt_eq_rpow (g q)

/-- Smoothness of `thirdTypeNu f` on an open set `D` where `f > 0` and `(ln f²)_{uv} > 0`. -/
lemma contDiffOn_thirdTypeNu {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ q ∈ D, 0 < f q)
    (hlog_pos : ∀ q ∈ D, 0 < du (dv (fun r ↦ Real.log (f r ^ 2))) q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (thirdTypeNu f) D := by
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D := contDiffOn_log_sq hf hfne
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (du (dv (fun q ↦ Real.log (f q ^ 2)))) D :=
    ContDiffOn.du (n := ⊤) hD (ContDiffOn.dv (n := ⊤) hD hL)
  exact (hf.inv hfne).mul (contDiffOn_sqrt_of_pos hS hlog_pos)

/-- Smoothness of `thirdTypeBeta1 f μ₁` on an open set `D` where `f > 0` and `(ln f²)_{uv} > 0`. -/
lemma contDiffOn_thirdTypeBeta1 {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f μ₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D)
    (hf_pos : ∀ q ∈ D, 0 < f q)
    (hlog_pos : ∀ q ∈ D, 0 < du (dv (fun r ↦ Real.log (f r ^ 2))) q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (thirdTypeBeta1 f μ₁) D := by
  have hfne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D := contDiffOn_log_sq hf hfne
  have hdvL : ContDiffOn ℝ (⊤ : ℕ∞) (dv (fun q ↦ Real.log (f q ^ 2))) D :=
    ContDiffOn.dv (n := ⊤) hD hL
  have hS : ContDiffOn ℝ (⊤ : ℕ∞) (du (dv (fun q ↦ Real.log (f q ^ 2)))) D :=
    ContDiffOn.du (n := ⊤) hD hdvL
  have hsqrtS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q ↦ Real.sqrt (du (dv (fun r ↦ Real.log (f r ^ 2))) q)) D :=
    contDiffOn_sqrt_of_pos hS hlog_pos
  have hsqrtS_ne : ∀ q ∈ D, Real.sqrt (du (dv (fun r ↦ Real.log (f r ^ 2))) q) ≠ 0 :=
    fun q hq ↦ ne_of_gt (Real.sqrt_pos.mpr (hlog_pos q hq))
  exact (hsqrtS.inv hsqrtS_ne).neg.mul ((ContDiffOn.dv (n := ⊤) hD hμ₁).add (hμ₁.mul hdvL))

end Definitions

/-! ### 2. Algebraic Equivalence with `IntegrabilityConds6` and Necessity -/

section EquivalenceAndNecessity

/-- On an open set `D` with smooth `f, μ₁`, `f > 0`, and `(ln f²)_{uv} > 0`, the six
Gauss--Codazzi--Ricci equations with `ν = thirdTypeNu f`, `λ₂ = μ₂ = β₂ = 0`, and
`β₁ = thirdTypeBeta1 f μ₁` are equivalent at each point `p ∈ D` to `ThirdTypeConds f λ₁ μ₁ p`. -/
theorem integrabilityConds6_iff_thirdTypeConds {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f lam₁ μ₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ q ∈ D, 0 < f q)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D)
    (hlog_pos : ∀ q ∈ D, 0 < du (dv (fun r ↦ Real.log (f r ^ 2))) q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IntegrabilityConds6 f (thirdTypeNu f) lam₁ (fun _ ↦ 0) μ₁ (fun _ ↦ 0)
      (thirdTypeBeta1 f μ₁) (fun _ ↦ 0) p ↔ ThirdTypeConds f lam₁ μ₁ p := by
  let L : ℝ × ℝ → ℝ := fun q ↦ Real.log (f q ^ 2)
  let S : ℝ × ℝ → ℝ := du (dv L)
  let ν : ℝ × ℝ → ℝ := thirdTypeNu f
  let β₁ : ℝ × ℝ → ℝ := thirdTypeBeta1 f μ₁
  let M : ℝ × ℝ → ℝ := fun q ↦ dv μ₁ q + μ₁ q * dv L q
  have hfne_all : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  have hfne : f p ≠ 0 := hfne_all p hp
  have hf2ne : f p ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have hsqrtS_ne : Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hlog_pos p hp))
  have hνp_pos : 0 < ν p := thirdTypeNu_pos (hf_pos p hp) (hlog_pos p hp)
  have hνp_ne : ν p ≠ 0 := ne_of_gt hνp_pos
  have hdvL_sm : ContDiffOn ℝ (⊤ : ℕ∞) (dv L) D :=
    ContDiffOn.dv (n := ⊤) hD (contDiffOn_log_sq hf hfne_all)
  have hν_sm : ContDiffOn ℝ (⊤ : ℕ∞) ν D := contDiffOn_thirdTypeNu hD hf hf_pos hlog_pos
  have hβ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) β₁ D :=
    contDiffOn_thirdTypeBeta1 hD hf hμ₁ hf_pos hlog_pos
  have hdvμ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (dv μ₁) D := ContDiffOn.dv (n := ⊤) hD hμ₁
  have hfp_diff : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hν_diff : DifferentiableAt ℝ ν p :=
    (hν_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hβ₁_diff : DifferentiableAt ℝ β₁ p :=
    (hβ₁_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hμ₁_diff : DifferentiableAt ℝ μ₁ p :=
    (hμ₁.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hdvμ₁_diff : DifferentiableAt ℝ (dv μ₁) p :=
    (hdvμ₁_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hdvL_diff : DifferentiableAt ℝ (dv L) p :=
    (hdvL_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hM_diff : DifferentiableAt ℝ M p := hdvμ₁_diff.fun_add (hμ₁_diff.fun_mul hdvL_diff)
  have hdv_sq : dv (fun q ↦ (f q ^ 2)⁻¹ * S q) p = 2 * ν p * dv ν p := by
    have hev : (fun q ↦ (f q ^ 2)⁻¹ * S q) =ᶠ[𝓝 p] fun q ↦ ν q ^ 2 := by
      filter_upwards [hD.mem_nhds hp] with q hq
      exact (thirdTypeNu_sq (le_of_lt (hlog_pos q hq))).symm
    rw [dv_congr_of_eventuallyEq hev, dv_pow hν_diff 2]
    norm_num
  have hCond1_iff : dv (fun q ↦ (f q ^ 2)⁻¹ * S q) p = 0 ↔ dv ν p = 0 := by
    rw [hdv_sq]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hνp_ne),
      fun h ↦ by rw [h, mul_zero]⟩
  have hEq1_iff :
      (du (fun _ ↦ (0 : ℝ)) p / f p + dv ν p / f p +
          2 * invGamma1 f p * 0 - 0 * β₁ p = 0) ↔ dv ν p = 0 := by
    rw [du_const]; simp [hfne]
  have hEq2_iff :
      (du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p - μ₁ p * 0 = 0) ↔
        dv lam₁ p + lam₁ p * dv L p + du ν p = 0 := by
    have hcalc : du ν p / f p + dv lam₁ p / f p + 2 * invGamma2 f p * lam₁ p - μ₁ p * 0 =
        (dv lam₁ p + lam₁ p * dv L p + du ν p) / f p := by
      rw [invGamma2_def, dv_log_sq hfp_diff hfne]; field_simp [hfne]; ring
    rw [hcalc, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hfne, Or.inl⟩
  have hEq3 : du (fun _ ↦ (0 : ℝ)) p / f p + 2 * invGamma1 f p * 0 + ν p * 0 + 0 * β₁ p = 0 := by
    rw [du_const]; ring
  have hEq4 : dv μ₁ p / f p + 2 * invGamma2 f p * μ₁ p + ν p * β₁ p + lam₁ p * 0 = 0 := by
    rw [invGamma2_def]
    change dv μ₁ p / f p + 2 * (dv f p / f p ^ 2) * μ₁ p +
        thirdTypeNu f p * thirdTypeBeta1 f μ₁ p + lam₁ p * 0 = 0
    rw [thirdTypeNu_def, thirdTypeBeta1_def, dv_log_sq hfp_diff hfne]
    field_simp [hfne, hsqrtS_ne]
    ring
  have hEq5 : du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p +
      2 * invGamma1 f p * invGamma2 f p - ν p ^ 2 + lam₁ p * 0 + μ₁ p * 0 = 0 := by
    rw [invGamma_second_deriv_eq_log_sq hD (hf.of_le (by simp)) hfne_all hp,
      thirdTypeNu_sq (le_of_lt (hlog_pos p hp))]
    ring
  have hEq6_iff : dv ν p = 0 →
      ((du (fun _ ↦ (0 : ℝ)) p / f p - dv β₁ p / f p + μ₁ p * 0 - lam₁ p * 0 +
          invGamma1 f p * 0 - invGamma2 f p * β₁ p = 0) ↔
        dv (dv μ₁) p + dv μ₁ p * dv L p + μ₁ p * dv (dv L) p = 0) := by
    intro hdvν
    have hfb : (fun q ↦ f q * β₁ q) =ᶠ[𝓝 p] fun q ↦ -((ν q)⁻¹ * M q) := by
      filter_upwards [hD.mem_nhds hp] with q hq
      have hfq : f q ≠ 0 := hfne_all q hq
      have hsq : Real.sqrt (du (dv (fun r ↦ Real.log (f r ^ 2))) q) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (hlog_pos q hq))
      change f q * thirdTypeBeta1 f μ₁ q = -((thirdTypeNu f q)⁻¹ * M q)
      rw [thirdTypeBeta1_def, thirdTypeNu_def]
      dsimp only [M, L]
      field_simp [hfq, hsq]
    have hdv_fb : dv f p * β₁ p + f p * dv β₁ p =
        -(ν p)⁻¹ * (dv (dv μ₁) p + dv μ₁ p * dv L p + μ₁ p * dv (dv L) p) := by
      have h1 : dv (fun q ↦ f q * β₁ q) p = dv (fun q ↦ -((ν q)⁻¹ * M q)) p :=
        dv_congr_of_eventuallyEq hfb
      rw [dv_mul hfp_diff hβ₁_diff, dv_neg, dv_mul (hν_diff.fun_inv hνp_ne) hM_diff,
        dv_inv hν_diff hνp_ne, hdvν] at h1
      have hdvM : dv M p = dv (dv μ₁) p + dv μ₁ p * dv L p + μ₁ p * dv (dv L) p := by
        change dv (fun q ↦ dv μ₁ q + μ₁ q * dv L q) p = _
        rw [dv_add hdvμ₁_diff (hμ₁_diff.fun_mul hdvL_diff), dv_mul hμ₁_diff hdvL_diff]
        ring
      rw [hdvM, neg_zero, zero_div, zero_mul, zero_add] at h1
      linarith
    have hcalc : du (fun _ ↦ (0 : ℝ)) p / f p - dv β₁ p / f p + μ₁ p * 0 - lam₁ p * 0 +
        invGamma1 f p * 0 - invGamma2 f p * β₁ p =
        (ν p)⁻¹ * (dv (dv μ₁) p + dv μ₁ p * dv L p + μ₁ p * dv (dv L) p) / f p ^ 2 := by
      rw [du_const, invGamma2_def]
      have hsub : 0 / f p - dv β₁ p / f p + μ₁ p * 0 - lam₁ p * 0 +
          invGamma1 f p * 0 - dv f p / f p ^ 2 * β₁ p =
          -(dv f p * β₁ p + f p * dv β₁ p) / f p ^ 2 := by
        field_simp [hfne]; ring
      rw [hsub, hdv_fb]; ring
    rw [hcalc, div_eq_zero_iff]
    exact ⟨fun h ↦ (mul_eq_zero.mp (h.resolve_right hf2ne)).resolve_left (inv_ne_zero hνp_ne),
      fun h ↦ Or.inl (by rw [h, mul_zero])⟩
  rw [integrabilityConds6_def, thirdTypeConds_def]
  constructor
  · rintro ⟨he1, he2, -, -, -, he6⟩
    have hdvν : dv ν p = 0 := hEq1_iff.mp he1
    exact ⟨hCond1_iff.mpr hdvν, hEq2_iff.mp he2, (hEq6_iff hdvν).mp he6⟩
  · rintro ⟨hc1, hc2, hc3⟩
    have hdvν : dv ν p = 0 := hCond1_iff.mp hc1
    exact ⟨hEq1_iff.mpr hdvν, hEq2_iff.mpr hc2, hEq3, hEq4, hEq5, (hEq6_iff hdvν).mpr hc3⟩

/-- Necessity for every timelike surface of third type on an open domain `D`:
`(ln f²)_{uv} > 0`, `ν = thirdTypeNu f`, `β₂ = 0`, `β₁ = thirdTypeBeta1 f μ₁`, and the three
reduced integrability equations `ThirdTypeConds f λ₁ μ₁` hold at every `p ∈ D`. -/
theorem thirdType_invariants_of_geomFrame {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (h3 : IsThirdTypeTimelikeSurface D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    0 < du (dv (fun q ↦ Real.log (f q ^ 2))) p ∧
    invNu z f n₁ p = thirdTypeNu f p ∧
    invBeta2 f n₁ n₂ p = 0 ∧
    invBeta1 f n₁ n₂ p = thirdTypeBeta1 f (invMu1 z f n₂) p ∧
    ThirdTypeConds f (invLambda1 z f n₁) (invMu1 z f n₂) p := by
  rw [isThirdTypeTimelikeSurface_def] at h3
  rcases h3 with ⟨hiso, hfr, hμlam⟩
  have hν_pos : ∀ q ∈ D, 0 < invNu z f n₁ q := hfr.2
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f D := hiso.2.1
  have hf_pos : ∀ q ∈ D, 0 < f q := hiso.2.2.1
  have hf_ne : ∀ q ∈ D, f q ≠ 0 := fun q hq ↦ ne_of_gt (hf_pos q hq)
  obtain ⟨_, _, hμ₁_sm, _, _, _, _, _, _⟩ := contDiffOn_invariants hD hiso hfr.1
  have hall : ∀ q ∈ D,
      0 < du (dv (fun r ↦ Real.log (f r ^ 2))) q ∧
      invNu z f n₁ q = thirdTypeNu f q ∧
      invBeta2 f n₁ n₂ q = 0 ∧
      invBeta1 f n₁ n₂ q = thirdTypeBeta1 f (invMu1 z f n₂) q := by
    intro q hq
    have hic := integrabilityConds6_of_geomFrame hD hiso hfr.1 hq
    rw [integrabilityConds6_def] at hic
    obtain ⟨_, _, he3, he4, he5, _⟩ := hic
    have hμ₂q : invMu2 z f n₂ q = 0 := (hμlam q hq).2.1
    have hlam₂q : invLambda2 z f n₁ q = 0 := (hμlam q hq).2.2
    have hduμ₂ : du (invMu2 z f n₂) q = 0 := by
      have hev : invMu2 z f n₂ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hD.mem_nhds hq) fun r hr ↦ (hμlam r hr).2.1
      exact (du_congr_of_eventuallyEq hev).trans (du_const 0 q)
    rw [invGamma_second_deriv_eq_log_sq hD (hf_sm.of_le (by simp)) hf_ne hq,
      hlam₂q, hμ₂q] at he5
    have hS_eq : du (dv (fun r ↦ Real.log (f r ^ 2))) q = (f q * invNu z f n₁ q) ^ 2 := by
      have h1 : (f q ^ 2)⁻¹ * du (dv (fun r ↦ Real.log (f r ^ 2))) q = invNu z f n₁ q ^ 2 := by
        linarith
      have h2 := congrArg (fun t ↦ f q ^ 2 * t) h1
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hf_ne q hq)), one_mul] at h2
      rw [h2]; ring
    have hS_pos : 0 < du (dv (fun r ↦ Real.log (f r ^ 2))) q := by
      rw [hS_eq]; exact sq_pos_of_pos (mul_pos (hf_pos q hq) (hν_pos q hq))
    have hsqrt_eq : Real.sqrt (du (dv (fun r ↦ Real.log (f r ^ 2))) q) =
        f q * invNu z f n₁ q := by
      rw [hS_eq, Real.sqrt_sq (le_of_lt (mul_pos (hf_pos q hq) (hν_pos q hq)))]
    have hν_eq : invNu z f n₁ q = thirdTypeNu f q := by
      rw [thirdTypeNu_def, hsqrt_eq]; field_simp [hf_ne q hq]
    have hβ₂_eq : invBeta2 f n₁ n₂ q = 0 := by
      rw [hduμ₂, hμ₂q, hlam₂q] at he3
      simp only [zero_div, mul_zero, zero_mul, zero_add, add_zero] at he3
      exact (mul_eq_zero.mp he3).resolve_left (ne_of_gt (hν_pos q hq))
    have hβ₁_eq : invBeta1 f n₁ n₂ q = thirdTypeBeta1 f (invMu1 z f n₂) q := by
      have hfq_diff : DifferentiableAt ℝ f q :=
        (hf_sm.differentiableOn (by simp) q hq).differentiableAt (hD.mem_nhds hq)
      rw [hβ₂_eq, invGamma2_def] at he4
      rw [thirdTypeBeta1_def, hsqrt_eq, dv_log_sq hfq_diff (hf_ne q hq)]
      have hνq_ne : invNu z f n₁ q ≠ 0 := ne_of_gt (hν_pos q hq)
      field_simp [hf_ne q hq, hνq_ne] at he4 ⊢
      linarith
    exact ⟨hS_pos, hν_eq, hβ₂_eq, hβ₁_eq⟩
  obtain ⟨hSp, hνp, hβ₂p, hβ₁p⟩ := hall p hp
  refine ⟨hSp, hνp, hβ₂p, hβ₁p, ?_⟩
  have hev_ν : invNu z f n₁ =ᶠ[𝓝 p] thirdTypeNu f :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hall q hq).2.1
  have hev_lam₂ : invLambda2 z f n₁ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hμlam q hq).2.2
  have hev_μ₂ : invMu2 z f n₂ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hμlam q hq).2.1
  have hev_β₁ : invBeta1 f n₁ n₂ =ᶠ[𝓝 p] thirdTypeBeta1 f (invMu1 z f n₂) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hall q hq).2.2.2
  have hev_β₂ : invBeta2 f n₁ n₂ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hall q hq).2.2.1
  have hic := integrabilityConds6_of_geomFrame hD hiso hfr.1 hp
  have hic' : IntegrabilityConds6 f (thirdTypeNu f) (invLambda1 z f n₁) (fun _ ↦ 0)
      (invMu1 z f n₂) (fun _ ↦ 0) (thirdTypeBeta1 f (invMu1 z f n₂)) (fun _ ↦ 0) p := by
    rw [integrabilityConds6_def] at hic ⊢
    rwa [du_congr_of_eventuallyEq hev_lam₂, dv_congr_of_eventuallyEq hev_ν,
      du_congr_of_eventuallyEq hev_ν, du_congr_of_eventuallyEq hev_μ₂,
      du_congr_of_eventuallyEq hev_β₂, dv_congr_of_eventuallyEq hev_β₁,
      hνp, (hμlam p hp).2.2, (hμlam p hp).2.1, hβ₁p, hβ₂p] at hic
  exact (integrabilityConds6_iff_thirdTypeConds hD hf_sm hf_pos hμ₁_sm
    (fun q hq ↦ (hall q hq).1) hp).mp hic'

end EquivalenceAndNecessity

/-! ### 3. Fundamental Theorem, Uniqueness, and Lorentz Rigidity for Third-Type Surfaces -/

section FundamentalTheorem

private lemma all_invariants_of_thirdType {p₀ : ℝ × ℝ} {r : ℝ}
    {z n₁ n₂ : ℝ × ℝ → R41} {f lam₁ μ₁ : ℝ × ℝ → ℝ}
    (h3 : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (hlam₁ : ∀ p ∈ Metric.ball p₀ r, invLambda1 z f n₁ p = lam₁ p)
    (hμ₁ : ∀ p ∈ Metric.ball p₀ r, invMu1 z f n₂ p = μ₁ p) :
    ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = thirdTypeNu f p ∧
      invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = 0 ∧
      invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = 0 ∧
      invBeta1 f n₁ n₂ p = thirdTypeBeta1 f μ₁ p ∧
      invBeta2 f n₁ n₂ p = 0 := by
  intro p hp
  obtain ⟨_, hνp, hβ₂p, hβ₁p, _⟩ :=
    thirdType_invariants_of_geomFrame Metric.isOpen_ball h3 hp
  have hdv_μ₁ : dv (invMu1 z f n₂) p = dv μ₁ p :=
    dv_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) hμ₁)
  have hβ₁_eq : thirdTypeBeta1 f (invMu1 z f n₂) p = thirdTypeBeta1 f μ₁ p := by
    rw [thirdTypeBeta1_def, thirdTypeBeta1_def, hdv_μ₁, hμ₁ p hp]
  rw [isThirdTypeTimelikeSurface_def] at h3
  exact ⟨hνp, hlam₁ p hp, (h3.2.2 p hp).2.2, hμ₁ p hp, (h3.2.2 p hp).2.1,
    hβ₁p.trans hβ₁_eq, hβ₂p⟩

/-- Uniqueness on an open ball for timelike surfaces of third type: two third-type surfaces on
`Metric.ball p₀ r` sharing `(f, λ₁, μ₁)` and initial position and geometric frame at `p₀` coincide
identically on `Metric.ball p₀ r`. -/
theorem fundamental_theorem_thirdType_unique {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41} {f lam₁ μ₁ : ℝ × ℝ → ℝ}
    (h3 : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (h3' : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hlam₁ : ∀ p ∈ Metric.ball p₀ r, invLambda1 z f n₁ p = lam₁ p)
    (hlam₁' : ∀ p ∈ Metric.ball p₀ r, invLambda1 z' f n₁' p = lam₁ p)
    (hμ₁ : ∀ p ∈ Metric.ball p₀ r, invMu1 z f n₂ p = μ₁ p)
    (hμ₁' : ∀ p ∈ Metric.ball p₀ r, invMu1 z' f n₂' p = μ₁ p)
    (hz0 : z' p₀ = z p₀)
    (hx0 : isotropicUnitX z' f p₀ = isotropicUnitX z f p₀)
    (hy0 : isotropicUnitY z' f p₀ = isotropicUnitY z f p₀)
    (hn10 : n₁' p₀ = n₁ p₀) (hn20 : n₂' p₀ = n₂ p₀) :
    ∀ p ∈ Metric.ball p₀ r, z' p = z p :=
  timelikeSurface_unique_on_ball h3.1 h3'.1 h3.2.1.1 h3'.2.1.1
    (all_invariants_of_thirdType h3 hlam₁ hμ₁)
    (all_invariants_of_thirdType h3' hlam₁' hμ₁')
    hz0 hx0 hy0 hn10 hn20

/-- Lorentz rigidity for timelike surfaces of third type on an open ball: two third-type surfaces
on `Metric.ball p₀ r` sharing `(f, λ₁, μ₁)` differ by a global affine Lorentz transformation
`z' p = L (z p) + c` in `ℝ⁴₁`. -/
theorem fundamental_theorem_thirdType_rigid {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41} {f lam₁ μ₁ : ℝ × ℝ → ℝ}
    (h3 : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂)
    (h3' : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂')
    (hlam₁ : ∀ p ∈ Metric.ball p₀ r, invLambda1 z f n₁ p = lam₁ p)
    (hlam₁' : ∀ p ∈ Metric.ball p₀ r, invLambda1 z' f n₁' p = lam₁ p)
    (hμ₁ : ∀ p ∈ Metric.ball p₀ r, invMu1 z f n₂ p = μ₁ p)
    (hμ₁' : ∀ p ∈ Metric.ball p₀ r, invMu1 z' f n₂' p = μ₁ p) :
    ∃ (L : R41 →ₗ[ℝ] R41) (c : R41),
      PseudoEuclidean.IsLorentz31Transformation L ∧
      ∀ p ∈ Metric.ball p₀ r, z' p = L (z p) + c :=
  timelikeSurface_lorentz_rigid_on_ball h3.1 h3'.1 h3.2.1.1 h3'.2.1.1
    (all_invariants_of_thirdType h3 hlam₁ hμ₁)
    (all_invariants_of_thirdType h3' hlam₁' hμ₁')

/-- Fundamental existence and uniqueness theorem for timelike surfaces of third type in `ℝ⁴₁`:
given smooth functions `f > 0`, `λ₁`, and `μ₁ ≠ 0` on an open domain `D ⊂ ℝ²` satisfying
`(ln f²)_{uv} > 0` and the three third-type integrability equations `ThirdTypeConds f λ₁ μ₁`,
together with an initial point `z₀ ∈ ℝ⁴₁` and pseudo-orthonormal geometric frame
`{x₀, y₀, (n₁)₀, (n₂)₀}`, there exists a unique non-minimal inflection-free timelike surface of
third type on an open ball `Metric.ball p₀ r ⊆ D` realizing `(f, λ₁, μ₁)` and the prescribed
initial data. -/
theorem fundamental_theorem_thirdType {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) {f lam₁ μ₁ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D)
    (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D)
    (hf_pos : ∀ p ∈ D, 0 < f p)
    (hμ₁_ne : ∀ p ∈ D, μ₁ p ≠ 0)
    (hlog_pos : ∀ p ∈ D, 0 < du (dv (fun q ↦ Real.log (f q ^ 2))) p)
    (hcond : ∀ p ∈ D, ThirdTypeConds f lam₁ μ₁ p)
    (z₀ x₀ y₀ n₁₀ n₂₀ : R41) (hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ ∧
        IsTimelikeSurface (Metric.ball p₀ r) z ∧
        z p₀ = z₀ ∧
        isotropicUnitX z f p₀ = x₀ ∧
        isotropicUnitY z f p₀ = y₀ ∧
        n₁ p₀ = n₁₀ ∧
        n₂ p₀ = n₂₀ ∧
        (∀ p ∈ Metric.ball p₀ r,
          0 < invNu z f n₁ p ∧
          meanCurvVec z f p ≠ 0 ∧
          invNu z f n₁ p = minkowskiNorm (meanCurvVec z f p) ∧
          meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p ∧
          meanCurvVec z f p = thirdTypeNu f p • n₁ p) ∧
        (∀ p ∈ Metric.ball p₀ r,
          invNu z f n₁ p = thirdTypeNu f p ∧
          invLambda1 z f n₁ p = lam₁ p ∧
          invLambda2 z f n₁ p = 0 ∧
          invMu1 z f n₂ p = μ₁ p ∧
          invMu2 z f n₂ p = 0 ∧
          invBeta1 f n₁ n₂ p = thirdTypeBeta1 f μ₁ p ∧
          invBeta2 f n₁ n₂ p = 0) ∧
        (∀ z' n₁' n₂' : ℝ × ℝ → R41,
          IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z' f n₁' n₂' →
          (∀ p ∈ Metric.ball p₀ r, invLambda1 z' f n₁' p = lam₁ p) →
          (∀ p ∈ Metric.ball p₀ r, invMu1 z' f n₂' p = μ₁ p) →
          z' p₀ = z₀ →
          isotropicUnitX z' f p₀ = x₀ →
          isotropicUnitY z' f p₀ = y₀ →
          n₁' p₀ = n₁₀ →
          n₂' p₀ = n₂₀ →
          ∀ p ∈ Metric.ball p₀ r, z' p = z p) := by
  have hν_sm : ContDiffOn ℝ (⊤ : ℕ∞) (thirdTypeNu f) D :=
    contDiffOn_thirdTypeNu hD hf hf_pos hlog_pos
  have hβ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (thirdTypeBeta1 f μ₁) D :=
    contDiffOn_thirdTypeBeta1 hD hf hμ₁ hf_pos hlog_pos
  have hcomp : ∀ p ∈ D,
      IntegrabilityConds6 f (thirdTypeNu f) lam₁ (fun _ ↦ 0) μ₁ (fun _ ↦ 0)
        (thirdTypeBeta1 f μ₁) (fun _ ↦ 0) p :=
    fun p hp ↦ (integrabilityConds6_iff_thirdTypeConds hD hf hf_pos hμ₁ hlog_pos hp).mpr
      (hcond p hp)
  obtain ⟨r, hr, hrD, z, n₁, n₂, hiso, htl, hfr, hz0, hx0, hy0, hn10, hn20, hH, hinv⟩ :=
    exists_timelikeSurface_of_integrabilityConds6 hD hp₀ hf hf_pos hν_sm hlam₁ contDiffOn_const
      hμ₁ contDiffOn_const hβ₁_sm contDiffOn_const hcomp z₀ x₀ y₀ n₁₀ n₂₀ hfr₀
  have hν_pos : ∀ p ∈ Metric.ball p₀ r, 0 < invNu z f n₁ p := fun p hp ↦ by
    rw [(hinv p hp).1]
    exact thirdTypeNu_pos (hf_pos p (hrD hp)) (hlog_pos p (hrD hp))
  have hgf : IsGeomFrame (Metric.ball p₀ r) z f n₁ n₂ := ⟨hfr, hν_pos⟩
  have h3 : IsThirdTypeTimelikeSurface (Metric.ball p₀ r) z f n₁ n₂ :=
    ⟨hiso, hgf, fun p hp ↦
      ⟨by rw [(hinv p hp).2.2.2.1]; exact hμ₁_ne p (hrD hp),
       (hinv p hp).2.2.2.2.1, (hinv p hp).2.2.1⟩⟩
  refine ⟨r, hr, hrD, z, n₁, n₂, h3, htl, hz0, hx0, hy0, hn10, hn20, fun p hp ↦ ?_, hinv, ?_⟩
  · obtain ⟨hH_ne, hνn, hHn⟩ :=
      invNu_eq_minkowskiNorm_meanCurvVec Metric.isOpen_ball hiso hgf hp
    exact ⟨hν_pos p hp, hH_ne, hνn, hHn, hH p hp⟩
  · intro z' n₁' n₂' h3' hlam₁' hμ₁' hz'0 hx'0 hy'0 hn1'0 hn2'0
    exact fundamental_theorem_thirdType_unique h3 h3'
      (fun p hp ↦ (hinv p hp).2.1) hlam₁' (fun p hp ↦ (hinv p hp).2.2.2.1) hμ₁'
      (hz'0.trans hz0.symm) (hx'0.trans hx0.symm) (hy'0.trans hy0.symm)
      (hn1'0.trans hn10.symm) (hn2'0.trans hn20.symm)

end FundamentalTheorem

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

private lemma du_fst (p : ℝ × ℝ) : du (fun q : ℝ × ℝ ↦ q.1) p = 1 := by
  rw [du_def, hasFDerivAt_fst.fderiv]
  rfl

private lemma dv_fst (p : ℝ × ℝ) : dv (fun q : ℝ × ℝ ↦ q.1) p = 0 := by
  rw [dv_def, hasFDerivAt_fst.fderiv]
  rfl

private lemma du_snd (p : ℝ × ℝ) : du (fun q : ℝ × ℝ ↦ q.2) p = 0 := by
  rw [du_def, hasFDerivAt_snd.fderiv]
  rfl

private lemma dv_snd (p : ℝ × ℝ) : dv (fun q : ℝ × ℝ ↦ q.2) p = 1 := by
  rw [dv_def, hasFDerivAt_snd.fderiv]
  rfl

/-- Intended-domain non-vacuity witness for timelike surfaces of third type: on the open domain
`D = {p : ℝ × ℝ | p.1 * p.2 < 1 ∧ 0 < p.2 + 1 - p.1 * p.2}` around `(0, 0)`, the smooth data
`f(u, v) = (1 - u v)⁻¹`, `λ₁(u, v) = (1 - u v)²`, `μ₁(u, v) = (1 - u v)(v + 1 - u v)` satisfy
every hypothesis of `fundamental_theorem_thirdType` with `ν = √2 > 0`, `μ₁ ≠ 0`, and
`β₁ = -(1 - u v) / √2 ≠ 0`, yielding a genuine non-minimal, non-inflection, non-parallel mean
curvature timelike surface of third type in `ℝ⁴₁`. -/
theorem thirdType_intended_domain_witness :
    let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 < 1 ∧ 0 < p.2 + 1 - p.1 * p.2}
    let f : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1 * p.2)⁻¹
    let lam₁ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1 * p.2) ^ 2
    let μ₁ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1 * p.2) * (p.2 + 1 - p.1 * p.2)
    IsOpen D ∧ (0, 0) ∈ D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D ∧
    ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D ∧
    (∀ p ∈ D, 0 < f p) ∧
    (∀ p ∈ D, du (dv (fun q ↦ Real.log (f q ^ 2))) p = 2 * (1 - p.1 * p.2)⁻¹ ^ 2) ∧
    (∀ p ∈ D, 0 < du (dv (fun q ↦ Real.log (f q ^ 2))) p) ∧
    (∀ p ∈ D, thirdTypeNu f p = Real.sqrt 2) ∧
    (∀ p ∈ D, μ₁ p ≠ 0) ∧
    (∀ p ∈ D, thirdTypeBeta1 f μ₁ p = -(1 - p.1 * p.2) / Real.sqrt 2) ∧
    (∀ p ∈ D, thirdTypeBeta1 f μ₁ p ≠ 0) ∧
    (∀ p ∈ D, ThirdTypeConds f lam₁ μ₁ p) ∧
    ∃ r > 0, Metric.ball (0, 0) r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsThirdTypeTimelikeSurface (Metric.ball (0, 0) r) z f n₁ n₂ ∧
        IsTimelikeSurface (Metric.ball (0, 0) r) z ∧
        (∀ p ∈ Metric.ball (0, 0) r,
          0 < invNu z f n₁ p ∧
          meanCurvVec z f p ≠ 0 ∧
          invNu z f n₁ p = Real.sqrt 2 ∧
          invMu1 z f n₂ p ≠ 0 ∧
          invBeta1 f n₁ n₂ p ≠ 0 ∧
          invBeta2 f n₁ n₂ p = 0 ∧
          Module.finrank ℝ (firstNormalSpace z f p) = 2) ∧
        ¬ HasParallelMeanCurvVec (Metric.ball (0, 0) r) z f (meanCurvVec z f) ∧
        ¬ HasParallelNormalizedMeanCurvVec (Metric.ball (0, 0) r) z f n₁ := by
  intro D f lam₁ μ₁
  let w : ℝ × ℝ → ℝ := fun p ↦ 1 - p.1 * p.2
  have hD : IsOpen D := by
    have h1 : IsOpen {p : ℝ × ℝ | p.1 * p.2 < 1} :=
      isOpen_lt (continuous_fst.mul continuous_snd) continuous_const
    have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2 + 1 - p.1 * p.2} :=
      isOpen_lt continuous_const
        ((continuous_snd.add continuous_const).sub (continuous_fst.mul continuous_snd))
    exact h1.inter h2
  have hp₀ : ((0 : ℝ), (0 : ℝ)) ∈ D := by
    change (0 : ℝ) * 0 < 1 ∧ 0 < 0 + 1 - 0 * 0
    norm_num
  have hw_pos : ∀ p ∈ D, 0 < w p := fun p hp ↦ sub_pos.mpr hp.1
  have hw_ne : ∀ p ∈ D, w p ≠ 0 := fun p hp ↦ ne_of_gt (hw_pos p hp)
  have hw_sm : ContDiff ℝ (⊤ : ℕ∞) w :=
    contDiff_const.sub (contDiff_fst.mul contDiff_snd)
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f D := hw_sm.contDiffOn.inv hw_ne
  have hlam₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D := (hw_sm.pow 2).contDiffOn
  have hμ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D :=
    (hw_sm.mul ((contDiff_snd.add contDiff_const).sub
      (contDiff_fst.mul contDiff_snd))).contDiffOn
  have hf_pos : ∀ p ∈ D, 0 < f p := fun p hp ↦ inv_pos.mpr (hw_pos p hp)
  have hf_ne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hdu_w : ∀ p : ℝ × ℝ, du w p = -p.2 := fun p ↦ by
    change du (fun q : ℝ × ℝ ↦ (1 : ℝ) - q.1 * q.2) p = -p.2
    rw [du_sub (differentiableAt_const 1) (differentiableAt_fst.fun_mul differentiableAt_snd),
      du_const, du_mul differentiableAt_fst differentiableAt_snd, du_fst, du_snd]; ring
  have hdv_w : ∀ p : ℝ × ℝ, dv w p = -p.1 := fun p ↦ by
    change dv (fun q : ℝ × ℝ ↦ (1 : ℝ) - q.1 * q.2) p = -p.1
    rw [dv_sub (differentiableAt_const 1) (differentiableAt_fst.fun_mul differentiableAt_snd),
      dv_const, dv_mul differentiableAt_fst differentiableAt_snd, dv_fst, dv_snd]; ring
  have hdv_log : ∀ p ∈ D, dv (fun q ↦ Real.log (f q ^ 2)) p = 2 * p.1 / w p := fun p hp ↦ by
    have hfp_diff : DifferentiableAt ℝ f p :=
      (hf_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
    have hwp_diff : DifferentiableAt ℝ w p := hw_sm.differentiable (by simp) p
    have hdvf : dv f p = p.1 / w p ^ 2 := by
      change dv (fun q ↦ (w q)⁻¹) p = p.1 / w p ^ 2
      rw [dv_inv hwp_diff (hw_ne p hp), hdv_w p]; ring
    rw [dv_log_sq hfp_diff (hf_ne p hp), hdvf]
    change 2 * (p.1 / w p ^ 2) / (w p)⁻¹ = 2 * p.1 / w p
    field_simp [hw_ne p hp]
  have hdu_dv_log : ∀ p ∈ D,
      du (dv (fun q ↦ Real.log (f q ^ 2))) p = 2 * (1 - p.1 * p.2)⁻¹ ^ 2 := fun p hp ↦ by
    have hev : dv (fun q ↦ Real.log (f q ^ 2)) =ᶠ[𝓝 p] fun q ↦ 2 * q.1 / w q :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) hdv_log
    have hwp_diff : DifferentiableAt ℝ w p := hw_sm.differentiable (by simp) p
    have hnum_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 2 * q.1) p :=
      (differentiableAt_const (2 : ℝ)).fun_mul differentiableAt_fst
    have hdu_num : du (fun q : ℝ × ℝ ↦ 2 * q.1) p = 2 := by
      rw [du_mul (differentiableAt_const (2 : ℝ)) differentiableAt_fst, du_const, du_fst]; ring
    rw [du_congr_of_eventuallyEq hev, du_div hnum_diff hwp_diff (hw_ne p hp), hdu_num, hdu_w p]
    change (2 * (1 - p.1 * p.2) - 2 * p.1 * -p.2) / (1 - p.1 * p.2) ^ 2 =
      2 * (1 - p.1 * p.2)⁻¹ ^ 2
    field_simp [hw_ne p hp]; ring
  have hlog_pos : ∀ p ∈ D, 0 < du (dv (fun q ↦ Real.log (f q ^ 2))) p := fun p hp ↦ by
    rw [hdu_dv_log p hp]
    exact mul_pos two_pos (sq_pos_of_pos (inv_pos.mpr (hw_pos p hp)))
  have hsqrt_log : ∀ p ∈ D,
      Real.sqrt (du (dv (fun q ↦ Real.log (f q ^ 2))) p) = Real.sqrt 2 * (w p)⁻¹ := fun p hp ↦ by
    rw [hdu_dv_log p hp, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (le_of_lt (inv_pos.mpr (hw_pos p hp)))]
  have hν_eq : ∀ p ∈ D, thirdTypeNu f p = Real.sqrt 2 := fun p hp ↦ by
    rw [thirdTypeNu_def, hsqrt_log p hp]
    change ((w p)⁻¹)⁻¹ * (Real.sqrt 2 * (w p)⁻¹) = Real.sqrt 2
    rw [inv_inv]; field_simp [hw_ne p hp]
  have hμ₁_ne : ∀ p ∈ D, μ₁ p ≠ 0 := fun p hp ↦
    mul_ne_zero (hw_ne p hp) (ne_of_gt hp.2)
  have hM_eq : ∀ p ∈ D, dv μ₁ p + μ₁ p * dv (fun q ↦ Real.log (f q ^ 2)) p = 1 := fun p hp ↦ by
    have hwp_diff : DifferentiableAt ℝ w p := hw_sm.differentiable (by simp) p
    have hfac_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 + 1 - q.1 * q.2) p :=
      (differentiableAt_snd.fun_add (differentiableAt_const 1)).fun_sub
        (differentiableAt_fst.fun_mul differentiableAt_snd)
    have hdv_fac : dv (fun q : ℝ × ℝ ↦ q.2 + 1 - q.1 * q.2) p = 1 - p.1 := by
      rw [dv_sub (differentiableAt_snd.fun_add (differentiableAt_const 1))
          (differentiableAt_fst.fun_mul differentiableAt_snd),
        dv_add differentiableAt_snd (differentiableAt_const 1),
        dv_mul differentiableAt_fst differentiableAt_snd, dv_snd, dv_const, dv_fst]; ring
    have hdv_μ₁ : dv μ₁ p = -p.1 * (p.2 + 1 - p.1 * p.2) + w p * (1 - p.1) := by
      change dv (fun q ↦ w q * (q.2 + 1 - q.1 * q.2)) p = _
      rw [dv_mul hwp_diff hfac_diff, hdv_w p, hdv_fac]
    rw [hdv_μ₁, hdv_log p hp]
    change -p.1 * (p.2 + 1 - p.1 * p.2) + w p * (1 - p.1) +
      w p * (p.2 + 1 - p.1 * p.2) * (2 * p.1 / w p) = 1
    have hw_def : w p = 1 - p.1 * p.2 := rfl
    field_simp [hw_ne p hp]; rw [hw_def]; ring
  have hβ₁_eq : ∀ p ∈ D, thirdTypeBeta1 f μ₁ p = -(1 - p.1 * p.2) / Real.sqrt 2 := fun p hp ↦ by
    rw [thirdTypeBeta1_def, hsqrt_log p hp, hM_eq p hp, mul_one]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    change -(Real.sqrt 2 * (w p)⁻¹)⁻¹ = -w p / Real.sqrt 2
    field_simp [hw_ne p hp, hs2]
  have hβ₁_ne : ∀ p ∈ D, thirdTypeBeta1 f μ₁ p ≠ 0 := fun p hp ↦ by
    rw [hβ₁_eq p hp]
    exact div_ne_zero (neg_ne_zero.mpr (hw_ne p hp)) (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hcond : ∀ p ∈ D, ThirdTypeConds f lam₁ μ₁ p := fun p hp ↦ by
    rw [thirdTypeConds_def]
    refine ⟨?_, ?_, ?_⟩
    · have hev : (fun q ↦ (f q ^ 2)⁻¹ * du (dv (fun r ↦ Real.log (f r ^ 2))) q) =ᶠ[𝓝 p]
          fun _ ↦ (2 : ℝ) := by
        filter_upwards [hD.mem_nhds hp] with q hq
        rw [hdu_dv_log q hq]
        change ((w q)⁻¹ ^ 2)⁻¹ * (2 * (w q)⁻¹ ^ 2) = 2
        field_simp [hw_ne q hq]
      exact (dv_congr_of_eventuallyEq hev).trans (dv_const 2 p)
    · have hwp_diff : DifferentiableAt ℝ w p := hw_sm.differentiable (by simp) p
      have hdv_lam₁ : dv lam₁ p = -2 * p.1 * w p := by
        change dv (fun q ↦ w q ^ 2) p = _
        rw [dv_pow hwp_diff 2, hdv_w p]; norm_num; ring
      have hdu_ν : du (thirdTypeNu f) p = 0 := by
        have hev : thirdTypeNu f =ᶠ[𝓝 p] fun _ ↦ Real.sqrt 2 :=
          Filter.eventuallyEq_of_mem (hD.mem_nhds hp) hν_eq
        exact (du_congr_of_eventuallyEq hev).trans (du_const (Real.sqrt 2) p)
      rw [hdv_lam₁, hdv_log p hp, hdu_ν]
      change -2 * p.1 * w p + w p ^ 2 * (2 * p.1 / w p) + 0 = 0
      field_simp [hw_ne p hp]; ring
    · have hL_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ Real.log (f q ^ 2)) D :=
        contDiffOn_log_sq hf_sm hf_ne
      have hdvL_diff : DifferentiableAt ℝ (dv (fun q ↦ Real.log (f q ^ 2))) p :=
        ((ContDiffOn.dv (n := ⊤) hD hL_sm).differentiableOn (by simp) p hp).differentiableAt
          (hD.mem_nhds hp)
      have hdvμ₁_diff : DifferentiableAt ℝ (dv μ₁) p :=
        ((ContDiffOn.dv (n := ⊤) hD hμ₁_sm).differentiableOn (by simp) p hp).differentiableAt
          (hD.mem_nhds hp)
      have hμ₁_diff : DifferentiableAt ℝ μ₁ p :=
        (hμ₁_sm.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
      have hev : (fun q ↦ dv μ₁ q + μ₁ q * dv (fun r ↦ Real.log (f r ^ 2)) q) =ᶠ[𝓝 p]
          fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (hD.mem_nhds hp) hM_eq
      have h0 : dv (fun q ↦ dv μ₁ q + μ₁ q * dv (fun r ↦ Real.log (f r ^ 2)) q) p = 0 :=
        (dv_congr_of_eventuallyEq hev).trans (dv_const 1 p)
      rw [dv_add hdvμ₁_diff (hμ₁_diff.fun_mul hdvL_diff), dv_mul hμ₁_diff hdvL_diff] at h0
      linarith
  let x₀ : R41 := ![1, 0, 0, 1]
  let y₀ : R41 := ![-(1 / 2 : ℝ), 0, 0, 1 / 2]
  let n₁₀ : R41 := ![0, 1, 0, 0]
  let n₂₀ : R41 := ![0, 0, 1, 0]
  have hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀ := by
    rw [isMinkowskiGeomFrame_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [minkowskiInner_apply, x₀, y₀, n₁₀, n₂₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  obtain ⟨r, hr, hrD, z, n₁, n₂, h3, htl, _, _, _, _, _, hnonmin, hinv, _⟩ :=
    fundamental_theorem_thirdType hD hp₀ hf_sm hlam₁_sm hμ₁_sm hf_pos hμ₁_ne hlog_pos hcond
      0 x₀ y₀ n₁₀ n₂₀ hfr₀
  have hβ₁_surf_ne : ∀ p ∈ Metric.ball (0, 0) r, invBeta1 f n₁ n₂ p ≠ 0 := fun p hp ↦ by
    rw [(hinv p hp).2.2.2.2.2.1]
    exact hβ₁_ne p (hrD hp)
  have hconn : IsPreconnected (Metric.ball ((0 : ℝ), (0 : ℝ)) r) :=
    (convex_ball _ _).isPreconnected
  have hnot_pmc : ¬ HasParallelMeanCurvVec (Metric.ball (0, 0) r) z f (meanCurvVec z f) := by
    rw [hasParallelMeanCurvVec_iff Metric.isOpen_ball hconn h3.1 h3.2.1.1
      (fun p hp ↦ (hnonmin p hp).2.1)]
    rintro ⟨hβ, _⟩
    exact hβ₁_surf_ne (0, 0) (Metric.mem_ball_self hr) (hβ (0, 0) (Metric.mem_ball_self hr)).1
  have hnot_pnmc : ¬ HasParallelNormalizedMeanCurvVec (Metric.ball (0, 0) r) z f n₁ := by
    rw [hasParallelNormalizedMeanCurvVec_iff Metric.isOpen_ball hconn h3.1 h3.2.1.1
      (fun p hp ↦ (hnonmin p hp).2.1)]
    rintro ⟨hβ, _⟩
    exact hβ₁_surf_ne (0, 0) (Metric.mem_ball_self hr) (hβ (0, 0) (Metric.mem_ball_self hr)).1
  refine ⟨hD, hp₀, hf_sm, hlam₁_sm, hμ₁_sm, hf_pos, hdu_dv_log, hlog_pos, hν_eq, hμ₁_ne,
    hβ₁_eq, hβ₁_ne, hcond, r, hr, hrD, z, n₁, n₂, h3, htl, fun p hp ↦ ?_, hnot_pmc, hnot_pnmc⟩
  have hν_val : invNu z f n₁ p = Real.sqrt 2 := (hinv p hp).1.trans (hν_eq p (hrD hp))
  have hμ₁_val_ne : invMu1 z f n₂ p ≠ 0 := by
    rw [(hinv p hp).2.2.2.1]
    exact hμ₁_ne p (hrD hp)
  have hdim2 : Module.finrank ℝ (firstNormalSpace z f p) = 2 :=
    (firstNormalSpace_eq_span_n1_n2 Metric.isOpen_ball h3.1 h3.2.1.1 hp
      (ne_of_gt (hnonmin p hp).1) (Or.inl hμ₁_val_ne)).2
  exact ⟨(hnonmin p hp).1, (hnonmin p hp).2.1, hν_val, hμ₁_val_ne, hβ₁_surf_ne p hp,
    (hinv p hp).2.2.2.2.2.2, hdim2⟩

end IntendedDomainWitness

end Papers.arxiv_2403_06721
