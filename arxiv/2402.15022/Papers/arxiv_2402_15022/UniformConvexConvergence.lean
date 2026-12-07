module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2402_15022.ConvexConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Uniform Convex Linear and Superlinear Convergence Rates for Moving Taylor Approximations

Formalizes Section 5.1, Theorem 5.2 (lines 1044–1130) of Yassine Nabou and Ion
Necoara, *Moving higher-order Taylor approximations method for smooth constrained minimization
problems* (`arXiv:2402.15022`, `ex_article_rev2.tex`), establishing
global linear convergence when `θ = min(p + 1, q + 1)` and global superlinear convergence when
`θ < min(p + 1, q + 1)` for uniformly convex composite objectives over convex smooth constraints,
together with genuine-carrier counterexamples documenting the two formula repairs in Theorem 5.2.

## Main declarations

- `Papers.arxiv_2402_15022.mtaUnifConvexU`, `Papers.arxiv_2402_15022.mtaUnifConvexUBar`
- `Papers.arxiv_2402_15022.mta_uniform_convex_growth_at_minimizer`,
  `Papers.arxiv_2402_15022.mta_uniform_convex_factorial_growth_at_minimizer`,
  `Papers.arxiv_2402_15022.mta_uniform_convex_norm_rpow_le`
- `Papers.arxiv_2402_15022.mta_uniform_convex_one_step_alpha_bound`,
  `Papers.arxiv_2402_15022.mta_uniform_convex_linear_rate_large_U`,
  `Papers.arxiv_2402_15022.mta_uniform_convex_linear_rate`
- `Papers.arxiv_2402_15022.mta_uniform_convex_superlinear_rate`,
  `Papers.arxiv_2402_15022.mta_uniform_convex_convergence`
- `Papers.arxiv_2402_15022.counterexample_theorem5_3_part1_small_U`,
  `Papers.arxiv_2402_15022.counterexample_theorem5_3_part2_missing_two`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 5.1, Theorem 5.2 (lines 1044–1130): `mtaUnifConvexU`,
  `mtaUnifConvexUBar`, `mta_uniform_convex_growth_at_minimizer`,
  `mta_uniform_convex_factorial_growth_at_minimizer`, `mta_uniform_convex_one_step_alpha_bound`,
  `mta_uniform_convex_linear_rate_large_U`, `mta_uniform_convex_linear_rate`,
  `mta_uniform_convex_superlinear_rate`, `mta_uniform_convex_convergence`.

## Formalization Notes

See `README.md#formalization-notes`:
1. In Theorem 5.2(i) (line 1082), `α = 1 / ((q + 1)^{1/q} U^{1/q}) ≤ 1` requires `(q + 1) U ≥ 1`
   (and `(p + 1) UBar ≥ 1`); for smaller `U, UBar`, the unguarded contraction factor can become
   negative (`counterexample_theorem5_3_part1_small_U`). Clamping `U, UBar` to `1 / (q + 1)` and
   `1 / (p + 1)` restores global linear convergence for all `U, UBar > 0`
   (`mta_uniform_convex_linear_rate`).
2. In Theorem 5.2(ii) (lines 1056 & 1111), bounding `‖x_k - x^*‖ ≤ ‖x_k‖ + ‖x^*‖ ≤ 2 D` requires
   `(2 D)^{p - q}` and `(2 D)^{q - p}` (matching line 1046) rather than `D^{p - q}` and
   `D^{q - p}` (`counterexample_theorem5_3_part2_missing_two`).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Uniform Convexity Constants and Growth Bounds at the Minimizer -/

section ConstantsAndGrowth

/-- Uniformly convex rate constant `U = ((D₁ * (2 * D)^(p - q) + D₂) * (q + 1)!) / σ`. -/
noncomputable def mtaUnifConvexU (p q : ℕ) (D₁ D₂ D σ : ℝ) : ℝ :=
  ((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * ((q + 1).factorial : ℝ)) / σ

theorem mtaUnifConvexU_def (p q : ℕ) (D₁ D₂ D σ : ℝ) :
    mtaUnifConvexU p q D₁ D₂ D σ =
      ((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * ((q + 1).factorial : ℝ)) / σ := by rfl

@[simp, grind =]
theorem mtaUnifConvexU_apply (p q : ℕ) (D₁ D₂ D σ : ℝ) :
    mtaUnifConvexU p q D₁ D₂ D σ =
      ((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * ((q + 1).factorial : ℝ)) / σ := by rfl

/-- Nonnegativity of `mtaUnifConvexU` for nonnegative parameters. -/
theorem mtaUnifConvexU_nonneg {p q : ℕ} {D₁ D₂ D σ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD : 0 ≤ D) (hσ : 0 ≤ σ) :
    0 ≤ mtaUnifConvexU p q D₁ D₂ D σ := by
  rw [mtaUnifConvexU_def]
  have : 0 ≤ (2 * D) ^ ((p : ℤ) - (q : ℤ)) := zpow_nonneg (by positivity) _
  positivity

/-- Strict positivity of `mtaUnifConvexU` when `0 < D₁`, `0 ≤ D₂`, `0 < D`, and `0 < σ`. -/
theorem mtaUnifConvexU_pos {p q : ℕ} {D₁ D₂ D σ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 ≤ D₂) (hD : 0 < D) (hσ : 0 < σ) :
    0 < mtaUnifConvexU p q D₁ D₂ D σ := by
  rw [mtaUnifConvexU_def]
  have : 0 < (2 * D) ^ ((p : ℤ) - (q : ℤ)) := zpow_pos (by positivity) _
  positivity

/-- Uniformly convex rate constant `UBar = ((D₁ + D₂ * (2 * D)^(q - p)) * (p + 1)!) / σ`. -/
noncomputable def mtaUnifConvexUBar (p q : ℕ) (D₁ D₂ D σ : ℝ) : ℝ :=
  ((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * ((p + 1).factorial : ℝ)) / σ

theorem mtaUnifConvexUBar_def (p q : ℕ) (D₁ D₂ D σ : ℝ) :
    mtaUnifConvexUBar p q D₁ D₂ D σ =
      ((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * ((p + 1).factorial : ℝ)) / σ := by rfl

@[simp, grind =]
theorem mtaUnifConvexUBar_apply (p q : ℕ) (D₁ D₂ D σ : ℝ) :
    mtaUnifConvexUBar p q D₁ D₂ D σ =
      ((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * ((p + 1).factorial : ℝ)) / σ := by rfl

/-- Nonnegativity of `mtaUnifConvexUBar` for nonnegative parameters. -/
theorem mtaUnifConvexUBar_nonneg {p q : ℕ} {D₁ D₂ D σ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD : 0 ≤ D) (hσ : 0 ≤ σ) :
    0 ≤ mtaUnifConvexUBar p q D₁ D₂ D σ := by
  rw [mtaUnifConvexUBar_def]
  have : 0 ≤ (2 * D) ^ ((q : ℤ) - (p : ℤ)) := zpow_nonneg (by positivity) _
  positivity

/-- Strict positivity of `mtaUnifConvexUBar` when `0 < D₁`, `0 ≤ D₂`, `0 < D`, and `0 < σ`. -/
theorem mtaUnifConvexUBar_pos {p q : ℕ} {D₁ D₂ D σ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 ≤ D₂) (hD : 0 < D) (hσ : 0 < σ) :
    0 < mtaUnifConvexUBar p q D₁ D₂ D σ := by
  rw [mtaUnifConvexUBar_def]
  have : 0 ≤ (2 * D) ^ ((q : ℤ) - (p : ℤ)) := zpow_nonneg (by positivity) _
  positivity

section GrowthBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Growth bound at a first-order optimal point `xStar` under composite uniform
convexity of order `(θ, σ)`. -/
theorem mta_uniform_convex_growth_at_minimizer {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {θ σ : ℝ} {xStar ΛStar : E}
    (hunif : IsUniformlyConvexComposite F₀ h θ σ) (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    {y : E} (hy : y ∈ feasibleSet F) :
    compositeObj F₀ h xStar + (σ / θ) * ‖y - xStar‖ ^ θ ≤ compositeObj F₀ h y := by
  linarith [(isUniformlyConvexComposite_iff.mp hunif).2.2.1 xStar y ΛStar hΛ, hfo y hy]

/-- Integer-order (`θ = r + 1`) and factorial-relaxed (`σ / (r + 1)! ≤ σ / (r + 1)`) uniform
convexity growth bounds at `xStar`. -/
theorem mta_uniform_convex_factorial_growth_at_minimizer {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {r : ℕ} {σ : ℝ} {xStar ΛStar : E}
    (hunif : IsUniformlyConvexComposite F₀ h ((r + 1 : ℕ) : ℝ) σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    {y : E} (hy : y ∈ feasibleSet F) :
    compositeObj F₀ h xStar + (σ / ((r + 1 : ℕ) : ℝ)) * ‖y - xStar‖ ^ (r + 1) ≤
      compositeObj F₀ h y ∧
    compositeObj F₀ h xStar + (σ / ((r + 1).factorial : ℝ)) * ‖y - xStar‖ ^ (r + 1) ≤
      compositeObj F₀ h y := by
  have hg := mta_uniform_convex_growth_at_minimizer hunif hΛ hfo hy
  rw [Real.rpow_natCast] at hg
  have hσ : 0 < σ := (isUniformlyConvexComposite_iff.mp hunif).2.1
  have hfac : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (r + 1)
  have hdiv : σ / ((r + 1).factorial : ℝ) ≤ σ / ((r + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hσ.le (by positivity) hfac
  have hmul : (σ / ((r + 1).factorial : ℝ)) * ‖y - xStar‖ ^ (r + 1) ≤
      (σ / ((r + 1 : ℕ) : ℝ)) * ‖y - xStar‖ ^ (r + 1) :=
    mul_le_mul_of_nonneg_right hdiv (pow_nonneg (norm_nonneg (y - xStar)) (r + 1))
  exact ⟨hg, by linarith⟩

/-- Distance-power bound `‖y - xStar‖ ^ s ≤ (θ ^ (s / θ) / σ ^ (s / θ)) * (F(y) - F(xStar)) ^ (s/θ)`
derived from `mta_uniform_convex_growth_at_minimizer` for `s > 0`. -/
theorem mta_uniform_convex_norm_rpow_le {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {θ σ : ℝ} {xStar ΛStar : E}
    (hunif : IsUniformlyConvexComposite F₀ h θ σ) (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    {y : E} (hy : y ∈ feasibleSet F) {s : ℝ} (hs : 0 < s) :
    ‖y - xStar‖ ^ s ≤
      (θ ^ (s / θ) / σ ^ (s / θ)) *
        (compositeObj F₀ h y - compositeObj F₀ h xStar) ^ (s / θ) := by
  rcases isUniformlyConvexComposite_iff.mp hunif with ⟨hθ, hσ, _⟩
  have hg := mta_uniform_convex_growth_at_minimizer hunif hΛ hfo hy
  have hΔ_nn : 0 ≤ compositeObj F₀ h y - compositeObj F₀ h xStar := by
    have : 0 ≤ (σ / θ) * ‖y - xStar‖ ^ θ :=
      mul_nonneg (div_nonneg hσ.le hθ.le) (Real.rpow_nonneg (norm_nonneg _) θ)
    linarith
  have hrpow_le :
      ‖y - xStar‖ ^ θ ≤ (θ / σ) * (compositeObj F₀ h y - compositeObj F₀ h xStar) := by
    have hsub :
        (σ / θ) * ‖y - xStar‖ ^ θ ≤ compositeObj F₀ h y - compositeObj F₀ h xStar := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (div_pos hθ hσ).le
    have hinv : (θ / σ) * ((σ / θ) * ‖y - xStar‖ ^ θ) = ‖y - xStar‖ ^ θ := by
      field_simp [hθ.ne', hσ.ne']
    exact (le_of_eq hinv.symm).trans hmul
  calc ‖y - xStar‖ ^ s
      = (‖y - xStar‖ ^ θ) ^ (s / θ) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ s hθ.ne']
    _ ≤ ((θ / σ) * (compositeObj F₀ h y - compositeObj F₀ h xStar)) ^ (s / θ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) θ) hrpow_le (div_pos hs hθ).le
    _ = (θ ^ (s / θ) / σ ^ (s / θ)) *
          (compositeObj F₀ h y - compositeObj F₀ h xStar) ^ (s / θ) := by
        rw [Real.mul_rpow (div_nonneg hθ.le hσ.le) hΔ_nn, Real.div_rpow hθ.le hσ.le]

end GrowthBounds

end ConstantsAndGrowth

/-! ### 2. Linear and Superlinear Convergence Rates (Theorem 5.2) -/

section LinearAndSuperlinearRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma pow_succ_le_zpow_mul_pow_succ {a D : ℝ} {p q : ℕ}
    (ha : 0 ≤ a) (hle : a ≤ 2 * D) (hqp : q ≤ p) :
    a ^ (p + 1) ≤ (2 * D) ^ ((p : ℤ) - (q : ℤ)) * a ^ (q + 1) := by
  have hsplit : p + 1 = (p - q) + (q + 1) := by omega
  rw [hsplit, pow_add, (Int.ofNat_sub hqp).symm, zpow_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hle (p - q)) (pow_nonneg ha (q + 1))

private lemma alpha_step_qp {p q : ℕ} {D₁ D₂ D σ a Δ_curr Δ_next α : ℝ}
    (hqp : q ≤ p) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD : 0 < D) (hσ : 0 < σ)
    (ha : 0 ≤ a) (hdist : a ≤ 2 * D) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hgrowth : (σ / ((q + 1).factorial : ℝ)) * a ^ (q + 1) ≤ Δ_curr)
    (hone : Δ_next ≤ (1 - α) * Δ_curr + α ^ (p + 1) * D₁ * a ^ (p + 1) +
      α ^ (q + 1) * D₂ * a ^ (q + 1)) :
    Δ_next ≤ (1 - α + α ^ (q + 1) * mtaUnifConvexU p q D₁ D₂ D σ) * Δ_curr := by
  have hz_nn : 0 ≤ (2 * D) ^ ((p : ℤ) - (q : ℤ)) := zpow_nonneg (by positivity) _
  have hp_bound := pow_succ_le_zpow_mul_pow_succ ha hdist hqp
  have hα_le : α ^ (p + 1) ≤ α ^ (q + 1) :=
    pow_le_pow_of_le_one hα.1 hα.2 (Nat.add_le_add_right hqp 1)
  have ht1 : α ^ (p + 1) * D₁ * a ^ (p + 1) ≤
      α ^ (q + 1) * (D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) * a ^ (q + 1) := by
    calc α ^ (p + 1) * D₁ * a ^ (p + 1)
        = α ^ (p + 1) * (D₁ * a ^ (p + 1)) := by ring
      _ ≤ α ^ (q + 1) * (D₁ * ((2 * D) ^ ((p : ℤ) - (q : ℤ)) * a ^ (q + 1))) :=
          mul_le_mul hα_le (mul_le_mul_of_nonneg_left hp_bound hD₁)
            (mul_nonneg hD₁ (pow_nonneg ha (p + 1))) (pow_nonneg hα.1 (q + 1))
      _ = α ^ (q + 1) * (D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ))) * a ^ (q + 1) := by ring
  have hpow_le : a ^ (q + 1) ≤ (((q + 1).factorial : ℝ) / σ) * Δ_curr := by
    have hfac_pos : (0 : ℝ) < ((q + 1).factorial : ℝ) := by positivity
    have hmul0 := mul_le_mul_of_nonneg_left hgrowth (div_pos hfac_pos hσ).le
    have hinv : (((q + 1).factorial : ℝ) / σ) *
        ((σ / ((q + 1).factorial : ℝ)) * a ^ (q + 1)) = a ^ (q + 1) := by
      field_simp [hfac_pos.ne', hσ.ne']
    exact (le_of_eq hinv.symm).trans hmul0
  have hmul := mul_le_mul_of_nonneg_left hpow_le
    (show 0 ≤ α ^ (q + 1) * (D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) by
      have := hα.1; positivity)
  rw [mtaUnifConvexU_def]
  linarith [hone, ht1, hmul, show α ^ (q + 1) * (D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) *
      ((((q + 1).factorial : ℝ) / σ) * Δ_curr) =
    α ^ (q + 1) * (((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * ((q + 1).factorial : ℝ)) / σ) *
      Δ_curr by ring]

/-- One-step `α`-interpolation residual contraction under `θ = min(p + 1, q + 1)`. -/
theorem mta_uniform_convex_one_step_alpha_bound {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u D σ : ℝ} {L_q M_q : Fin m → ℝ}
    {x_curr x_next xStar ΛStar : E} {u_next : Fin m → ℝ}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ i, 0 ≤ u_next i) (hCu : ∀ i, u_next i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD : 0 < D) (hx_curr_D : ‖x_curr‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hx_curr : x_curr ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hcomp : ∀ i, u_next i * mtaConModel (F i) q (M_q i) x_next x_curr = 0)
    (hlag_min : ∀ y : E, subproblemLagrangian F₀ h F p q M_p M M_q x_next x_curr u_next ≤
      subproblemLagrangian F₀ h F p q M_p M M_q y x_curr u_next)
    (hunif : IsUniformlyConvexComposite F₀ h ((min (p + 1) (q + 1) : ℕ) : ℝ) σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let D₁ := mtaConvexD1 p L_p M_p
    let D₂ := mtaConvexD2 q M C_u L_q M_q
    (q ≤ p → compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
      (1 - α + α ^ (q + 1) * mtaUnifConvexU p q D₁ D₂ D σ) *
        (compositeObj F₀ h x_curr - compositeObj F₀ h xStar)) ∧
    (p ≤ q → compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
      (1 - α + α ^ (p + 1) * mtaUnifConvexUBar p q D₁ D₂ D σ) *
        (compositeObj F₀ h x_curr - compositeObj F₀ h xStar)) := by
  dsimp only
  have hdist : ‖x_curr - xStar‖ ≤ 2 * D :=
    (norm_sub_le _ _).trans ((add_le_add hx_curr_D hxStar_D).trans_eq (by ring))
  have hLp_pos := (hasSmoothData_iff.mp hsmooth).2.2.1
  have hLq_pos := (hasSmoothData_iff.mp hsmooth).2.2.2.1
  have hD₁ := mtaConvexD1_nonneg (p := p) hLp_pos.le (hLp_pos.le.trans hMp)
  have hD₂ := mtaConvexD2_nonneg (q := q) hM hCu_nn (fun i ↦ (hLq_pos i).le) hMq
  have hσ : 0 < σ := (isUniformlyConvexComposite_iff.mp hunif).2.1
  have hone0 := mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp hM hMq hu_nn hCu hx_curr
    hxStar hcomp hlag_min hα
  constructor
  · intro hqp
    have hunif_q : IsUniformlyConvexComposite F₀ h ((q + 1 : ℕ) : ℝ) σ :=
      (Nat.min_eq_right (Nat.add_le_add_right hqp 1)) ▸ hunif
    have hg := (mta_uniform_convex_factorial_growth_at_minimizer hunif_q hΛ hfo hx_curr).2
    exact alpha_step_qp hqp hD₁ hD₂ hD hσ (norm_nonneg _) hdist hα (by linarith) (by linarith)
  · intro hpq
    have hunif_p : IsUniformlyConvexComposite F₀ h ((p + 1 : ℕ) : ℝ) σ :=
      (Nat.min_eq_left (Nat.add_le_add_right hpq 1)) ▸ hunif
    have hg := (mta_uniform_convex_factorial_growth_at_minimizer hunif_p hΛ hfo hx_curr).2
    have hgrowth' :
        (σ / ((p + 1).factorial : ℝ)) * ‖x_curr - xStar‖ ^ (p + 1) ≤
          compositeObj F₀ h x_curr - compositeObj F₀ h xStar := by linarith
    have hone' :
        compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
          (1 - α) * (compositeObj F₀ h x_curr - compositeObj F₀ h xStar) +
            α ^ (q + 1) * mtaConvexD2 q M C_u L_q M_q * ‖x_curr - xStar‖ ^ (q + 1) +
            α ^ (p + 1) * mtaConvexD1 p L_p M_p * ‖x_curr - xStar‖ ^ (p + 1) := by linarith
    have hstep := alpha_step_qp hpq hD₂ hD₁ hD hσ (norm_nonneg _) hdist hα hgrowth' hone'
    simpa only [mtaUnifConvexU_def, mtaUnifConvexUBar_def, add_comm] using hstep

private lemma alpha_opt_contraction {r : ℕ} (hr : 1 ≤ r) {V : ℝ}
    (hV : 1 ≤ ((r + 1 : ℕ) : ℝ) * V) :
    let γ := 1 - (r : ℝ) / (V ^ ((1 : ℝ) / (r : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (r : ℝ)))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ α ∈ Set.Icc (0 : ℝ) 1, 1 - α + α ^ (r + 1) * V = γ := by
  intro γ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hV_pos : 0 < V := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hV) hr1_pos.le
  set W : ℝ := ((r + 1 : ℕ) : ℝ) * V
  have hW_ge1 : 1 ≤ W ^ ((1 : ℝ) / (r : ℝ)) := Real.one_le_rpow hV (by positivity)
  have hW_pos : 0 < W ^ ((1 : ℝ) / (r : ℝ)) := lt_of_lt_of_le zero_lt_one hW_ge1
  let α : ℝ := 1 / W ^ ((1 : ℝ) / (r : ℝ))
  have hα_pos : 0 < α := div_pos zero_lt_one hW_pos
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ hW_ge1 hW_pos.le
  have hα_pow_r : α ^ r = 1 / W := by
    rw [one_div_pow, ← Real.rpow_natCast (W ^ _), ← Real.rpow_mul (by linarith : 0 ≤ W),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hterm : α ^ (r + 1) * V = α / ((r + 1 : ℕ) : ℝ) := by
    rw [pow_succ, hα_pow_r]; dsimp only [W]; field_simp [hr1_pos.ne', hV_pos.ne']
  have hW_denom : W ^ ((1 : ℝ) / (r : ℝ)) * ((r + 1 : ℕ) : ℝ) =
      V ^ ((1 : ℝ) / (r : ℝ)) * ((r + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (r : ℝ)) := by
    dsimp only [W]; rw [Real.mul_rpow hr1_pos.le hV_pos.le, Real.rpow_add hr1_pos, Real.rpow_one]
    ring
  have h1 : 1 - α + α / ((r + 1 : ℕ) : ℝ) = 1 - ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * α := by
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast]; field_simp [show (r : ℝ) + 1 ≠ 0 by linarith]; ring
  have hval : 1 - α + α ^ (r + 1) * V = γ := by
    rw [hterm, h1]; dsimp only [α, γ]; rw [← hW_denom]; field_simp [hr1_pos.ne', hW_pos.ne']
  have hfrac_lt1 : (r : ℝ) / ((r + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hr1_pos]; exact_mod_cast Nat.lt_succ_self r
  have hmul_lt1 : ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * α < 1 :=
    (mul_le_of_le_one_right (by positivity) hα_le1).trans_lt hfrac_lt1
  have hγ_pos : 0 < γ := by rw [← hval, hterm, h1]; linarith
  have hγ_lt1 : γ < 1 := by
    rw [← hval, hterm, h1]; linarith [mul_pos (div_pos hr_pos hr1_pos) hα_pos]
  exact ⟨⟨hγ_pos, hγ_lt1⟩, α, ⟨hα_pos.le, hα_le1⟩, hval⟩

private lemma geom_decay_of_step (Δ : ℕ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hstep : ∀ k, Δ (k + 1) ≤ γ * Δ k) : ∀ k, Δ k ≤ γ ^ k * Δ 0 := fun k ↦ by
  induction k with
  | zero => simp
  | succ t ih => exact (hstep t).trans ((mul_le_mul_of_nonneg_left ih hγ).trans_eq
      (by rw [pow_succ']; ring))

private lemma linear_rate_from_alpha_bounds {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {D₁ D₂ D σ V₁ V₂ : ℝ} {x : ℕ → E} {xStar ΛStar : E}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD_pos : 0 < D)
    (hD : ∀ k, ‖x k‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F)
    (hxStar_min : ∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y)
    (hunif : IsUniformlyConvexComposite F₀ h ((min (p + 1) (q + 1) : ℕ) : ℝ) σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    (hone_step : ∀ k, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      compositeObj F₀ h (x (k + 1)) ≤
        α * compositeObj F₀ h xStar + (1 - α) * compositeObj F₀ h (x k) +
          α ^ (p + 1) * D₁ * ‖x k - xStar‖ ^ (p + 1) +
          α ^ (q + 1) * D₂ * ‖x k - xStar‖ ^ (q + 1))
    (hU_le : mtaUnifConvexU p q D₁ D₂ D σ ≤ V₁)
    (hUBar_le : mtaUnifConvexUBar p q D₁ D₂ D σ ≤ V₂)
    (hV₁ : 1 ≤ ((q + 1 : ℕ) : ℝ) * V₁) (hV₂ : 1 ≤ ((p + 1 : ℕ) : ℝ) * V₂) :
    let γ := max
      (1 - (q : ℝ) / (V₁ ^ ((1 : ℝ) / (q : ℝ)) * ((q + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (q : ℝ))))
      (1 - (p : ℝ) / (V₂ ^ ((1 : ℝ) / (p : ℝ)) * ((p + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (p : ℝ))))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
      γ * (compositeObj F₀ h (x k) - compositeObj F₀ h xStar)) ∧
    (∀ k, compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
      γ ^ k * (compositeObj F₀ h (x 0) - compositeObj F₀ h xStar)) ∧
    Optimization.ConvergesRLinearlyTo
      (fun k ↦ compositeObj F₀ h (x k)) (compositeObj F₀ h xStar) ∧
    Optimization.ConvergesRLinearlyTo x xStar := by
  intro γ
  rcases isUniformlyConvexComposite_iff.mp hunif with ⟨hθ, hσ, _⟩
  obtain ⟨hγ₁, α₁, hα₁, hval₁⟩ := alpha_opt_contraction hq hV₁
  obtain ⟨hγ₂, α₂, hα₂, hval₂⟩ := alpha_opt_contraction hp hV₂
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hγ₁.1 (le_max_left _ _), max_lt hγ₁.2 hγ₂.2⟩
  let Δ : ℕ → ℝ := fun k ↦ compositeObj F₀ h (x k) - compositeObj F₀ h xStar
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ sub_nonneg.mpr (hxStar_min (x k) (hfeas k))
  have hstep : ∀ k, Δ (k + 1) ≤ γ * Δ k := fun k ↦ by
    have hdist : ‖x k - xStar‖ ≤ 2 * D :=
      (norm_sub_le _ _).trans ((add_le_add (hD k) hxStar_D).trans_eq (by ring))
    rcases le_total q p with hqp | hpq
    · have hunif_q : IsUniformlyConvexComposite F₀ h ((q + 1 : ℕ) : ℝ) σ :=
        (Nat.min_eq_right (Nat.add_le_add_right hqp 1)) ▸ hunif
      have hg := (mta_uniform_convex_factorial_growth_at_minimizer hunif_q hΛ hfo (hfeas k)).2
      have hg' : (σ / ((q + 1).factorial : ℝ)) * ‖x k - xStar‖ ^ (q + 1) ≤ Δ k := by
        dsimp only [Δ]; linarith
      have hone' : Δ (k + 1) ≤ (1 - α₁) * Δ k + α₁ ^ (p + 1) * D₁ * ‖x k - xStar‖ ^ (p + 1) +
          α₁ ^ (q + 1) * D₂ * ‖x k - xStar‖ ^ (q + 1) := by
        dsimp only [Δ]; linarith [hone_step k α₁ hα₁]
      have hb := alpha_step_qp hqp hD₁ hD₂ hD_pos hσ (norm_nonneg _) hdist hα₁ hg' hone'
      have hle_V : 1 - α₁ + α₁ ^ (q + 1) * mtaUnifConvexU p q D₁ D₂ D σ ≤
          1 - α₁ + α₁ ^ (q + 1) * V₁ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hU_le (pow_nonneg hα₁.1 (q + 1)))
      exact (hb.trans (mul_le_mul_of_nonneg_right hle_V (hΔ_nn k))).trans
        (hval₁ ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (hΔ_nn k))
    · have hunif_p : IsUniformlyConvexComposite F₀ h ((p + 1 : ℕ) : ℝ) σ :=
        (Nat.min_eq_left (Nat.add_le_add_right hpq 1)) ▸ hunif
      have hg := (mta_uniform_convex_factorial_growth_at_minimizer hunif_p hΛ hfo (hfeas k)).2
      have hg' : (σ / ((p + 1).factorial : ℝ)) * ‖x k - xStar‖ ^ (p + 1) ≤ Δ k := by
        dsimp only [Δ]; linarith
      have hone' : Δ (k + 1) ≤ (1 - α₂) * Δ k + α₂ ^ (q + 1) * D₂ * ‖x k - xStar‖ ^ (q + 1) +
          α₂ ^ (p + 1) * D₁ * ‖x k - xStar‖ ^ (p + 1) := by
        dsimp only [Δ]; linarith [hone_step k α₂ hα₂]
      have hb0 := alpha_step_qp hpq hD₂ hD₁ hD_pos hσ (norm_nonneg _) hdist hα₂ hg' hone'
      have hb : Δ (k + 1) ≤ (1 - α₂ + α₂ ^ (p + 1) * mtaUnifConvexUBar p q D₁ D₂ D σ) * Δ k := by
        simpa only [mtaUnifConvexU_def, mtaUnifConvexUBar_def, add_comm] using hb0
      have hle_V : 1 - α₂ + α₂ ^ (p + 1) * mtaUnifConvexUBar p q D₁ D₂ D σ ≤
          1 - α₂ + α₂ ^ (p + 1) * V₂ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hUBar_le (pow_nonneg hα₂.1 (p + 1)))
      exact (hb.trans (mul_le_mul_of_nonneg_right hle_V (hΔ_nn k))).trans
        (hval₂ ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (hΔ_nn k))
  have hgeom := geom_decay_of_step Δ hγ_mem.1.le hstep
  have hf_rlin : Optimization.ConvergesRLinearlyTo
      (fun k ↦ compositeObj F₀ h (x k)) (compositeObj F₀ h xStar) :=
    Optimization.convergesRLinearlyTo_of_eventually_le hγ_mem.1 hγ_mem.2
      (eventually_atTop.mpr ⟨0, fun k _ ↦ by
        rw [Real.dist_eq, abs_of_nonneg (hΔ_nn k), mul_comm]; exact hgeom k⟩)
  set θ : ℝ := ((min (p + 1) (q + 1) : ℕ) : ℝ)
  have hx_rlin : Optimization.ConvergesRLinearlyTo x xStar := by
    let C : ℝ := θ ^ ((1 : ℝ) / θ) / σ ^ ((1 : ℝ) / θ) * Δ 0 ^ ((1 : ℝ) / θ)
    have hbound : ∀ k, dist (x k) xStar ≤ C * (γ ^ ((1 : ℝ) / θ)) ^ k := fun k ↦ by
      rw [dist_eq_norm]
      have hnorm := mta_uniform_convex_norm_rpow_le hunif hΛ hfo (hfeas k) zero_lt_one
      rw [Real.rpow_one] at hnorm
      have hrpow_geom :
          Δ k ^ ((1 : ℝ) / θ) ≤ Δ 0 ^ ((1 : ℝ) / θ) * (γ ^ ((1 : ℝ) / θ)) ^ k := by
        calc Δ k ^ ((1 : ℝ) / θ)
            ≤ (γ ^ k * Δ 0) ^ ((1 : ℝ) / θ) :=
              Real.rpow_le_rpow (hΔ_nn k) (hgeom k) (by positivity)
          _ = (γ ^ k) ^ ((1 : ℝ) / θ) * Δ 0 ^ ((1 : ℝ) / θ) :=
              Real.mul_rpow (pow_nonneg hγ_mem.1.le k) (hΔ_nn 0)
          _ = Δ 0 ^ ((1 : ℝ) / θ) * (γ ^ ((1 : ℝ) / θ)) ^ k := by
              rw [← Real.rpow_natCast γ k, ← Real.rpow_mul hγ_mem.1.le, mul_comm (k : ℝ),
                Real.rpow_mul hγ_mem.1.le, Real.rpow_natCast, mul_comm]
      exact (hnorm.trans (mul_le_mul_of_nonneg_left hrpow_geom (by positivity))).trans_eq
        (by dsimp only [C]; ring)
    exact Optimization.convergesRLinearlyTo_of_eventually_le
      (Real.rpow_pos_of_pos hγ_mem.1 ((1 : ℝ) / θ))
      (Real.rpow_lt_one hγ_mem.1.le hγ_mem.2 (by positivity))
      (eventually_atTop.mpr ⟨0, fun k _ ↦ hbound k⟩)
  exact ⟨hγ_mem, hstep, hgeom, hf_rlin, hx_rlin⟩

/-- Theorem 5.2(i) with the paper's verbatim `(U, UBar)` contraction factor under the large-`U`
domain condition `1 ≤ (q + 1) * U` and `1 ≤ (p + 1) * UBar`. -/
theorem mta_uniform_convex_linear_rate_large_U {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u D σ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {xStar ΛStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ k i, 0 ≤ u (k + 1) i) (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hxStar_min : ∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y)
    (hcomp : ∀ k i, u (k + 1) i * mtaConModel (F i) q (M_q i) (x (k + 1)) (x k) = 0)
    (hlag_min : ∀ k y,
      subproblemLagrangian F₀ h F p q M_p M M_q (x (k + 1)) (x k) (u (k + 1)) ≤
        subproblemLagrangian F₀ h F p q M_p M M_q y (x k) (u (k + 1)))
    (hunif : IsUniformlyConvexComposite F₀ h ((min (p + 1) (q + 1) : ℕ) : ℝ) σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    (hU_ge : 1 ≤ ((q + 1 : ℕ) : ℝ) *
      mtaUnifConvexU p q (mtaConvexD1 p L_p M_p) (mtaConvexD2 q M C_u L_q M_q) D σ)
    (hUBar_ge : 1 ≤ ((p + 1 : ℕ) : ℝ) *
      mtaUnifConvexUBar p q (mtaConvexD1 p L_p M_p) (mtaConvexD2 q M C_u L_q M_q) D σ) :
    let D₁ := mtaConvexD1 p L_p M_p
    let D₂ := mtaConvexD2 q M C_u L_q M_q
    let U := mtaUnifConvexU p q D₁ D₂ D σ
    let UBar := mtaUnifConvexUBar p q D₁ D₂ D σ
    let γ := max
      (1 - (q : ℝ) / (U ^ ((1 : ℝ) / (q : ℝ)) * ((q + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (q : ℝ))))
      (1 - (p : ℝ) / (UBar ^ ((1 : ℝ) / (p : ℝ)) * ((p + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (p : ℝ))))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
      γ * (compositeObj F₀ h (x k) - compositeObj F₀ h xStar)) ∧
    (∀ k, compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
      γ ^ k * (compositeObj F₀ h (x 0) - compositeObj F₀ h xStar)) := by
  dsimp only
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, _, _, _, _, _, _⟩
  obtain ⟨hγ, hst, hgeom, _, _⟩ := linear_rate_from_alpha_bounds hp hq
    (mtaConvexD1_nonneg hLp_pos.le (hLp_pos.le.trans hMp))
    (mtaConvexD2_nonneg hM hCu_nn (fun i ↦ (hLq_pos i).le) hMq)
    hD_pos hD hxStar_D hfeas hxStar_min hunif hΛ hfo
    (fun k α hα ↦ mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp hM hMq
      (hu_nn k) (hCu k) (hfeas k) hxStar (hcomp k) (hlag_min k) hα)
    le_rfl le_rfl hU_ge hUBar_ge
  exact ⟨hγ, hst, hgeom⟩

/-- Unconditional global linear convergence rate for all `U, UBar > 0` under `θ = min(p + 1, q + 1)`
by clamping `U_eff = max U (1 / (q + 1))` and `UBar_eff = max UBar (1 / (p + 1))`. -/
theorem mta_uniform_convex_linear_rate {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u D σ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {xStar ΛStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ k i, 0 ≤ u (k + 1) i) (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hxStar_min : ∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y)
    (hcomp : ∀ k i, u (k + 1) i * mtaConModel (F i) q (M_q i) (x (k + 1)) (x k) = 0)
    (hlag_min : ∀ k y,
      subproblemLagrangian F₀ h F p q M_p M M_q (x (k + 1)) (x k) (u (k + 1)) ≤
        subproblemLagrangian F₀ h F p q M_p M M_q y (x k) (u (k + 1)))
    (hunif : IsUniformlyConvexComposite F₀ h ((min (p + 1) (q + 1) : ℕ) : ℝ) σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫) :
    let D₁ := mtaConvexD1 p L_p M_p
    let D₂ := mtaConvexD2 q M C_u L_q M_q
    let U_eff := max (mtaUnifConvexU p q D₁ D₂ D σ) (1 / ((q + 1 : ℕ) : ℝ))
    let UBar_eff := max (mtaUnifConvexUBar p q D₁ D₂ D σ) (1 / ((p + 1 : ℕ) : ℝ))
    let γ := max
      (1 - (q : ℝ) / (U_eff ^ ((1 : ℝ) / (q : ℝ)) *
        ((q + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (q : ℝ))))
      (1 - (p : ℝ) / (UBar_eff ^ ((1 : ℝ) / (p : ℝ)) *
        ((p + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (p : ℝ))))
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
      γ * (compositeObj F₀ h (x k) - compositeObj F₀ h xStar)) ∧
    (∀ k, compositeObj F₀ h (x k) - compositeObj F₀ h xStar ≤
      γ ^ k * (compositeObj F₀ h (x 0) - compositeObj F₀ h xStar)) ∧
    Optimization.ConvergesRLinearlyTo
      (fun k ↦ compositeObj F₀ h (x k)) (compositeObj F₀ h xStar) ∧
    Optimization.ConvergesRLinearlyTo x xStar := by
  dsimp only
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, _, _, _, _, _, _⟩
  have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  exact linear_rate_from_alpha_bounds hp hq
    (mtaConvexD1_nonneg hLp_pos.le (hLp_pos.le.trans hMp))
    (mtaConvexD2_nonneg hM hCu_nn (fun i ↦ (hLq_pos i).le) hMq)
    hD_pos hD hxStar_D hfeas hxStar_min hunif hΛ hfo
    (fun k α hα ↦ mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp hM hMq
      (hu_nn k) (hCu k) (hfeas k) hxStar (hcomp k) (hlag_min k) hα)
    (le_max_left _ _) (le_max_left _ _)
    (by calc (1 : ℝ) = ((q + 1 : ℕ) : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) := by field_simp [hq1_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hq1_pos.le)
    (by calc (1 : ℝ) = ((p + 1 : ℕ) : ℝ) * (1 / ((p + 1 : ℕ) : ℝ)) := by field_simp [hp1_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp1_pos.le)

private lemma superlinear_step_from_one_step {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {D₁ D₂ D θ σ : ℝ} {x_curr x_next xStar ΛStar : E}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD_pos : 0 < D) (hdist : ‖x_curr - xStar‖ ≤ 2 * D)
    (hx_curr : x_curr ∈ feasibleSet F)
    (hunif : IsUniformlyConvexComposite F₀ h θ σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    (hone1 : compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
      D₁ * ‖x_curr - xStar‖ ^ (p + 1) + D₂ * ‖x_curr - xStar‖ ^ (q + 1)) :
    compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
      max
        (((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * θ ^ (((q : ℝ) + 1) / θ)) /
          σ ^ (((q : ℝ) + 1) / θ))
        (((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * θ ^ (((p : ℝ) + 1) / θ)) /
          σ ^ (((p : ℝ) + 1) / θ)) *
      (compositeObj F₀ h x_curr - compositeObj F₀ h xStar) ^
        (((min (p + 1) (q + 1) : ℕ) : ℝ) / θ) := by
  rcases isUniformlyConvexComposite_iff.mp hunif with ⟨hθ, hσ, _⟩
  have hΔ_nn : 0 ≤ compositeObj F₀ h x_curr - compositeObj F₀ h xStar := by
    have hg := mta_uniform_convex_growth_at_minimizer hunif hΛ hfo hx_curr
    have : 0 ≤ (σ / θ) * ‖x_curr - xStar‖ ^ θ :=
      mul_nonneg (div_nonneg hσ.le hθ.le) (Real.rpow_nonneg (norm_nonneg _) θ)
    linarith
  have hbranch : ∀ {r s : ℕ} {c₁ c₂ : ℝ}, s ≤ r → 0 ≤ c₁ → 0 ≤ c₂ →
      compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
        c₁ * ‖x_curr - xStar‖ ^ (r + 1) + c₂ * ‖x_curr - xStar‖ ^ (s + 1) →
      compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
        (((c₁ * (2 * D) ^ ((r : ℤ) - (s : ℤ)) + c₂) * θ ^ (((s : ℝ) + 1) / θ)) /
          σ ^ (((s : ℝ) + 1) / θ)) *
          (compositeObj F₀ h x_curr - compositeObj F₀ h xStar) ^ (((s : ℝ) + 1) / θ) := by
    intro r s c₁ c₂ hrs hc₁ hc₂ hstep0
    have hr_bound := pow_succ_le_zpow_mul_pow_succ (norm_nonneg _) hdist hrs
    have hstep1 : compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
        (c₁ * (2 * D) ^ ((r : ℤ) - (s : ℤ)) + c₂) * ‖x_curr - xStar‖ ^ (s + 1) := by
      linarith [hstep0, mul_le_mul_of_nonneg_left hr_bound hc₁]
    have hnorm_s := mta_uniform_convex_norm_rpow_le hunif hΛ hfo hx_curr
      (show (0 : ℝ) < (s : ℝ) + 1 by positivity)
    rw [show (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 by push_cast; ring] at hnorm_s
    have hz : 0 ≤ (2 * D) ^ ((r : ℤ) - (s : ℤ)) := zpow_nonneg (by positivity) _
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hnorm_s (by positivity))).trans_eq (by ring)
  rcases le_total q p with hqp | hpq
  · have hmin_eq : ((min (p + 1) (q + 1) : ℕ) : ℝ) = (q : ℝ) + 1 := by
      rw [Nat.min_eq_right (Nat.add_le_add_right hqp 1)]; push_cast; ring
    rw [hmin_eq]
    exact (hbranch hqp hD₁ hD₂ hone1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hΔ_nn _))
  · have hmin_eq : ((min (p + 1) (q + 1) : ℕ) : ℝ) = (p : ℝ) + 1 := by
      rw [Nat.min_eq_left (Nat.add_le_add_right hpq 1)]; push_cast; ring
    rw [hmin_eq]
    have hone1' : compositeObj F₀ h x_next - compositeObj F₀ h xStar ≤
        D₂ * ‖x_curr - xStar‖ ^ (q + 1) + D₁ * ‖x_curr - xStar‖ ^ (p + 1) := by linarith
    have hb0 := hbranch hpq hD₂ hD₁ hone1'
    rw [add_comm (D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) D₁] at hb0
    exact hb0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hΔ_nn _))

/-- Repaired superlinear one-step recurrence for `θ < min(p + 1, q + 1)` (Theorem 5.2(ii)) with
diameter factors `(2 * D)^(p - q)` and `(2 * D)^(q - p)`. -/
theorem mta_uniform_convex_superlinear_rate {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {L_p M_p M C_u D θ σ : ℝ} {L_q M_q : Fin m → ℝ}
    {x : ℕ → E} {u : ℕ → Fin m → ℝ} {xStar ΛStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hMp : L_p ≤ M_p) (hM : 0 ≤ M) (hMq : ∀ i, 0 ≤ M_q i)
    (hu_nn : ∀ k i, 0 ≤ u (k + 1) i) (hCu : ∀ k i, u (k + 1) i ≤ C_u) (hCu_nn : 0 ≤ C_u)
    (hD_pos : 0 < D) (hD : ∀ k, ‖x k‖ ≤ D) (hxStar_D : ‖xStar‖ ≤ D)
    (hfeas : ∀ k, x k ∈ feasibleSet F) (hxStar : xStar ∈ feasibleSet F)
    (hcomp : ∀ k i, u (k + 1) i * mtaConModel (F i) q (M_q i) (x (k + 1)) (x k) = 0)
    (hlag_min : ∀ k y,
      subproblemLagrangian F₀ h F p q M_p M M_q (x (k + 1)) (x k) (u (k + 1)) ≤
        subproblemLagrangian F₀ h F p q M_p M M_q y (x k) (u (k + 1)))
    (hunif : IsUniformlyConvexComposite F₀ h θ σ)
    (hΛ : ΛStar ∈ convexSubdiff h xStar)
    (hfo : ∀ y ∈ feasibleSet F, 0 ≤ ⟪∇ F₀ xStar + ΛStar, y - xStar⟫)
    (hθ_lt : θ < ((min (p + 1) (q + 1) : ℕ) : ℝ)) :
    let D₁ := mtaConvexD1 p L_p M_p
    let D₂ := mtaConvexD2 q M C_u L_q M_q
    1 < ((min (p + 1) (q + 1) : ℕ) : ℝ) / θ ∧
    ∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
      max
        (((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * θ ^ (((q : ℝ) + 1) / θ)) /
          σ ^ (((q : ℝ) + 1) / θ))
        (((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * θ ^ (((p : ℝ) + 1) / θ)) /
          σ ^ (((p : ℝ) + 1) / θ)) *
      (compositeObj F₀ h (x k) - compositeObj F₀ h xStar) ^
        (((min (p + 1) (q + 1) : ℕ) : ℝ) / θ) := by
  dsimp only
  have hθ : 0 < θ := (isUniformlyConvexComposite_iff.mp hunif).1
  have hLp_pos := (hasSmoothData_iff.mp hsmooth).2.2.1
  have hLq_pos := (hasSmoothData_iff.mp hsmooth).2.2.2.1
  refine ⟨(one_lt_div hθ).mpr hθ_lt, fun k ↦ ?_⟩
  have hone := mta_convex_one_step_bound hsmooth hF₀_conv hF_conv hMp hM hMq
    (hu_nn k) (hCu k) (hfeas k) hxStar (hcomp k) (hlag_min k)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul, sub_self, zero_mul, add_zero, one_pow] at hone
  exact superlinear_step_from_one_step
    (mtaConvexD1_nonneg hLp_pos.le (hLp_pos.le.trans hMp))
    (mtaConvexD2_nonneg hM hCu_nn (fun i ↦ (hLq_pos i).le) hMq)
    hD_pos ((norm_sub_le _ _).trans ((add_le_add (hD k) hxStar_D).trans_eq (by ring)))
    (hfeas k) hunif hΛ hfo (by linarith)

/-- End-to-end Theorem 5.2 on a finite-dimensional real inner product space under the standing
convex MTA hypotheses and `IsUniformlyConvexComposite F₀ h θ σ`. -/
theorem mta_uniform_convex_convergence [FiniteDimensional ℝ E] {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {p q : ℕ} {L_p M_p M θ σ : ℝ} {L_q M_q : Fin m → ℝ} {x : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hmfcq : HasMFCQ F)
    (hF₀_conv : ConvexOn ℝ Set.univ F₀) (hF_conv : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hx0 : x 0 ∈ feasibleSet F)
    (hMp : (p : ℝ) * L_p ≤ M_p) (hM : 0 < M) (hMq : ∀ i, (q : ℝ) * L_q i ≤ M_q i)
    (hx_sub_feas : ∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F q M_q (x k))
    (hx_sub_min : ∀ k, ∀ y ∈ mtaSubproblemFeasibleSet F q M_q (x k),
      mtaObjModel F₀ p q M_p M (x (k + 1)) (x k) + h (x (k + 1)) ≤
        mtaObjModel F₀ p q M_p M y (x k) + h y)
    (hunif : IsUniformlyConvexComposite F₀ h θ σ) :
    ∃ (xStar : E) (D C_u : ℝ),
      xStar ∈ feasibleSet F ∧
      (∀ y ∈ feasibleSet F, compositeObj F₀ h xStar ≤ compositeObj F₀ h y) ∧
      (∀ y ∈ feasibleSet F, compositeObj F₀ h y ≤ compositeObj F₀ h xStar → y = xStar) ∧
      0 < D ∧ 0 < C_u ∧
      (∀ k, x k ∈ feasibleSet F) ∧ (∀ k, ‖x k‖ ≤ D) ∧ ‖xStar‖ ≤ D ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (θ = ((min (p + 1) (q + 1) : ℕ) : ℝ) →
        let D₁ := mtaConvexD1 p L_p M_p
        let D₂ := mtaConvexD2 q M C_u L_q M_q
        let U_eff := max (mtaUnifConvexU p q D₁ D₂ D σ) (1 / ((q + 1 : ℕ) : ℝ))
        let UBar_eff := max (mtaUnifConvexUBar p q D₁ D₂ D σ) (1 / ((p + 1 : ℕ) : ℝ))
        let γ := max
          (1 - (q : ℝ) / (U_eff ^ ((1 : ℝ) / (q : ℝ)) *
            ((q + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (q : ℝ))))
          (1 - (p : ℝ) / (UBar_eff ^ ((1 : ℝ) / (p : ℝ)) *
            ((p + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (p : ℝ))))
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
          γ * (compositeObj F₀ h (x k) - compositeObj F₀ h xStar)) ∧
        Optimization.ConvergesRLinearlyTo
          (fun k ↦ compositeObj F₀ h (x k)) (compositeObj F₀ h xStar) ∧
        Optimization.ConvergesRLinearlyTo x xStar) ∧
      (θ < ((min (p + 1) (q + 1) : ℕ) : ℝ) →
        let D₁ := mtaConvexD1 p L_p M_p
        let D₂ := mtaConvexD2 q M C_u L_q M_q
        1 < ((min (p + 1) (q + 1) : ℕ) : ℝ) / θ ∧
        ∀ k, compositeObj F₀ h (x (k + 1)) - compositeObj F₀ h xStar ≤
          max
            (((D₁ * (2 * D) ^ ((p : ℤ) - (q : ℤ)) + D₂) * θ ^ (((q : ℝ) + 1) / θ)) /
              σ ^ (((q : ℝ) + 1) / θ))
            (((D₁ + D₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * θ ^ (((p : ℝ) + 1) / θ)) /
              σ ^ (((p : ℝ) + 1) / θ)) *
          (compositeObj F₀ h (x k) - compositeObj F₀ h xStar) ^
            (((min (p + 1) (q + 1) : ℕ) : ℝ) / θ)) := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, hLp_pos, hLq_pos, _, _, _, _, _, _⟩
  rcases isUniformlyConvexComposite_iff.mp hunif with ⟨hθ, hσ, _⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hMp_le : L_p ≤ M_p := by nlinarith
  have hMq_nn : ∀ i, 0 ≤ M_q i := fun i ↦ by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [hLq_pos i, hMq i]
  obtain ⟨xStar, D, C_u, hxStar_feas, hxStar_min, ⟨ΛStar, hΛStar, hfo⟩, hD_pos, hCu_pos, hfeas,
    hD_iter, hxStar_D, hone_step, hsub_rate⟩ := mta_convex_sublinear_rate hsmooth hsub hmfcq
      hF₀_conv hF_conv hx0 hMp hM hMq hx_sub_feas hx_sub_min
  have hD₁_nn := mtaConvexD1_nonneg (p := p) hLp_pos.le (hLp_pos.le.trans hMp_le)
  have hD₂_nn := mtaConvexD2_nonneg (q := q) hM.le hCu_pos.le (fun i ↦ (hLq_pos i).le) hMq_nn
  have hxStar_uniq : ∀ y ∈ feasibleSet F,
      compositeObj F₀ h y ≤ compositeObj F₀ h xStar → y = xStar := fun y hy hle ↦ by
    have hg := mta_uniform_convex_growth_at_minimizer hunif hΛStar hfo hy
    have hrpow_nonpos : ‖y - xStar‖ ^ θ ≤ 0 := by
      have hc : 0 < σ / θ := div_pos hσ hθ
      nlinarith
    by_contra hne
    linarith [Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) θ]
  have hΔ_tendsto : Tendsto (fun k ↦ compositeObj F₀ h (x k) - compositeObj F₀ h xStar)
      atTop (𝓝 0) := by
    let C_sub : ℝ := ((min p q + 1 : ℕ) : ℝ) ^ (min p q + 1) *
      (mtaConvexD1 p L_p M_p * (2 * D) ^ (p + 1) + mtaConvexD2 q M C_u L_q M_q * (2 * D) ^ (q + 1))
    have hmin_pos : 0 < min p q := Nat.lt_min.mpr ⟨hp, hq⟩
    have hinv_zero : Tendsto (fun k : ℕ ↦ C_sub / ((k + 1 : ℕ) : ℝ) ^ min p q) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ min p q)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.ne_of_gt hmin_pos)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa [div_eq_mul_inv] using h1.const_mul C_sub
    exact (tendsto_add_atTop_iff_nat 1).mp <|
      squeeze_zero (fun k ↦ sub_nonneg.mpr (hxStar_min (x (k + 1)) (hfeas (k + 1))))
        (fun k ↦ (hsub_rate (k + 1) (Nat.succ_pos k)).1) hinv_zero
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ t ^ ((1 : ℝ) / θ)) :=
      Real.continuous_rpow_const (by positivity)
    have h1 := hcont.tendsto 0; rw [Real.zero_rpow (by positivity)] at h1
    have hrpow_zero := (h1.comp hΔ_tendsto).const_mul (θ ^ ((1 : ℝ) / θ) / σ ^ ((1 : ℝ) / θ))
    rw [mul_zero] at hrpow_zero
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa only [Function.comp_apply, Real.rpow_one] using
        mta_uniform_convex_norm_rpow_le hunif hΛStar hfo (hfeas k) zero_lt_one) hrpow_zero
  refine ⟨xStar, D, C_u, hxStar_feas, hxStar_min, hxStar_uniq, hD_pos, hCu_pos, hfeas, hD_iter,
    hxStar_D, hx_tendsto, fun hθ_eq ↦ ?_, fun hθ_lt ↦ ?_⟩
  · have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨hγ, hst, _, hf_r, hx_r⟩ := linear_rate_from_alpha_bounds hp hq hD₁_nn hD₂_nn
      hD_pos hD_iter hxStar_D hfeas hxStar_min (hθ_eq ▸ hunif) hΛStar hfo hone_step
      (le_max_left _ _) (le_max_left _ _)
      (by calc (1 : ℝ) = ((q + 1 : ℕ) : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) := by field_simp [hq1_pos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hq1_pos.le)
      (by calc (1 : ℝ) = ((p + 1 : ℕ) : ℝ) * (1 / ((p + 1 : ℕ) : ℝ)) := by field_simp [hp1_pos.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hp1_pos.le)
    exact ⟨hγ, hst, hf_r, hx_r⟩
  · refine ⟨(one_lt_div hθ).mpr hθ_lt, fun k ↦ ?_⟩
    have hone1 := hone_step k 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, sub_self, zero_mul, add_zero, one_pow] at hone1
    exact superlinear_step_from_one_step hD₁_nn hD₂_nn hD_pos
      ((norm_sub_le _ _).trans ((add_le_add (hD_iter k) hxStar_D).trans_eq (by ring)))
      (hfeas k) hunif hΛStar hfo (by linarith)

end LinearAndSuperlinearRates

/-! ### 3. Genuine-Carrier Errata Counterexamples for Theorem 5.2(i) and Theorem 5.2(ii) -/

section ErrataCounterexamples

private noncomputable def e1Unit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e1Unit : ‖e1Unit‖ = 1 := by simp [e1Unit]

private lemma quad_contDiff (a b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) (p : ℕ) :
    ContDiff ℝ p (fun x : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖x - z‖ ^ 2) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

private lemma quad_hasGradientAt (a b : ℝ) (z x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖y - z‖ ^ 2)
      ((2 * a) • (x - z)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasFDerivAt_const b x).add (((hasFDerivAt_id x).sub_const z).norm_sq.const_mul a)
  have hclm : 0 + a • ((2 : ℕ) • (innerSL ℝ (id x - z)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((2 * a) • (x - z)) := by
    ext v; simp; ring
  exact hclm ▸ h1

private lemma quad_convexOn {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖x - z‖ ^ 2) := by
  have hreg := convexOn_regPowerTerm (E := EuclideanSpace ℝ (Fin 1)) (k := 1) le_rfl (c := 2 * a)
    (by positivity) z
  refine ((convexOn_const b convex_univ).add hreg).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat]; ring

private lemma quad_lip_ge_two {a b L : ℝ} (hL : 0 ≤ L) (z : EuclideanSpace ℝ (Fin 1)) {p : ℕ}
    (hp : 2 ≤ p) :
    Optimization.HasLipschitzIteratedFDeriv
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖x - z‖ ^ 2) p L := by
  have hc : Optimization.HasLipschitzIteratedFDeriv
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ b) p L :=
    ⟨hL, fun x y ↦ by
      rw [iteratedFDeriv_const_of_ne (by omega : p ≠ 0)]
      simp only [Pi.zero_apply, sub_self, norm_zero]
      positivity⟩
  exact hc.add_quad hp contDiff_const a z

private lemma quad_lip_one {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    Optimization.HasLipschitzIteratedFDeriv
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖x - z‖ ^ 2) 1 (2 * a) := by
  refine Optimization.HasLipschitzIteratedDeriv.hasLipschitzIteratedFDeriv ?_
    (quad_contDiff a b z 1)
  refine ⟨by positivity, fun x y v hv ↦ ?_⟩
  rw [Optimization.iteratedDirectionalDeriv_one, Optimization.iteratedDirectionalDeriv_one,
    (quad_hasGradientAt a b z x).hasFDerivAt.fderiv,
    (quad_hasGradientAt a b z y).hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    ← inner_sub_left, ← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm (x - y) v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    (by positivity)

private lemma highOrderTaylorPoly_quad_eq_self (a b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) {p : ℕ}
    (hp : 2 ≤ p) (x y : EuclideanSpace ℝ (Fin 1)) :
    Optimization.highOrderTaylorPoly (fun w : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖w - z‖ ^ 2)
        p x y = b + a * ‖y - z‖ ^ 2 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Optimization.highOrderTaylorPoly_succ _ 1 x y,
      Optimization.highOrderTaylorPoly_succ _ 0 x y,
      Optimization.highOrderTaylorPoly_zero, Optimization.iteratedDirectionalDeriv_one,
      (quad_hasGradientAt a b z x).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
      Optimization.iteratedDirectionalDeriv_two_add_quad contDiffAt_const a z (y - x),
      Optimization.iteratedDirectionalDeriv_const_of_ne_zero b two_ne_zero, zero_add,
      real_inner_smul_left, show y - z = (x - z) + (y - x) by abel, norm_add_sq_real]
    norm_num; ring
  | succ k _ ih =>
    rw [Optimization.highOrderTaylorPoly_succ _ k x y, ih,
      Optimization.iteratedDirectionalDeriv_of_gt_two_add_quad (by omega : 2 < k + 1)
        contDiffAt_const a z (y - x),
      Optimization.iteratedDirectionalDeriv_const_of_ne_zero b (by omega : k + 1 ≠ 0), mul_zero,
      add_zero]

private lemma quad_uniform_convex (a b : ℝ) (z : EuclideanSpace ℝ (Fin 1)) (ha : 0 < a) :
    IsUniformlyConvexOfOrder
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ b + a * ‖x - z‖ ^ 2) 2 (2 * a) := by
  rw [isUniformlyConvexOfOrder_iff]
  refine ⟨by norm_num, by positivity, fun x y ↦ ?_,
    fun x ↦ (quad_hasGradientAt a b z x).differentiableAt⟩
  rw [(quad_hasGradientAt a b z x).gradient, Real.rpow_two, real_inner_smul_left,
    show y - z = (x - z) + (y - x) by abel, norm_add_sq_real]
  ring_nf; linarith

private lemma ball_constraint_props (F₀ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (-2 / 25 : ℝ) + (1 / 200 : ℝ) * ‖x - 0‖ ^ 2
    (∀ x, x ∈ feasibleSet F ↔ ‖x‖ ≤ 4) ∧
    HasFeasibleBoundedSublevels F₀ (fun _ ↦ 0) F ∧ HasMFCQ F ∧
    (∀ i, ConvexOn ℝ Set.univ (F i)) := by
  intro F
  have hfeas : ∀ x, x ∈ feasibleSet F ↔ ‖x‖ ≤ 4 := fun x ↦ by
    rw [mem_feasibleSet_iff]
    refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
    · have h0 := h 0; dsimp only [F] at h0; rw [sub_zero] at h0; nlinarith [norm_nonneg x]
    · fin_cases i; dsimp only [F]; rw [sub_zero]; nlinarith [norm_nonneg x]
  refine ⟨hfeas, ?_, ?_, fun i ↦ by fin_cases i; exact quad_convexOn (by norm_num) _ 0⟩
  · rw [hasFeasibleBoundedSublevels_iff]
    refine ⟨⟨0, (hfeas 0).mpr (by simp)⟩, fun x₀ _ ↦ ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨4, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hfeas x).mp (mem_sublevelSet_iff.mp hx).1⟩
  · rw [hasMFCQ_iff]; intro x _
    by_cases hx0 : x = 0
    · refine ⟨0, fun i hi ↦ ?_⟩; fin_cases i; simp [mem_activeSet_iff, F, hx0] at hi
    · refine ⟨-x, fun i _ ↦ ?_⟩; fin_cases i
      rw [(quad_hasGradientAt (1 / 200) (-2 / 25) 0 x).gradient, sub_zero, inner_neg_right,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith [pow_pos (norm_pos_iff.mpr hx0) 2]

private lemma exists_quad_mtaObjModel_min {a : ℝ} (ha : 0 < a) (z₀ : EuclideanSpace ℝ (Fin 1))
    {p q : ℕ} (hp : 2 ≤ p) {M_p M : ℝ} (hMp : 0 ≤ M_p) (hM : 0 ≤ M)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∃ yStar : EuclideanSpace ℝ (Fin 1), ∀ y : EuclideanSpace ℝ (Fin 1),
      mtaObjModel (fun w ↦ 0 + a * ‖w - z₀‖ ^ 2) p q M_p M yStar z ≤
        mtaObjModel (fun w ↦ 0 + a * ‖w - z₀‖ ^ 2) p q M_p M y z := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ mtaObjModel (fun w ↦ 0 + a * ‖w - z₀‖ ^ 2) p q M_p M y z
  have hg_eq : ∀ y, g y = a * ‖y - z₀‖ ^ 2 +
      (M_p / ((p + 1).factorial : ℝ)) * ‖y - z‖ ^ (p + 1) +
      (M / ((q + 1).factorial : ℝ)) * ‖y - z‖ ^ (q + 1) := fun y ↦ by
    dsimp only [g]; rw [mtaObjModel_def, highOrderTaylorPoly_quad_eq_self a 0 z₀ hp z y, zero_add]
  have hg_cont : Continuous g := by
    rw [funext hg_eq]
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow (p + 1)))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow (q + 1)))
  have hS_bdd : Bornology.IsBounded {y | g y ≤ g z} := by
    rw [Metric.isBounded_iff_subset_closedBall z₀]
    refine ⟨‖z - z₀‖, fun y hy ↦ ?_⟩
    change g y ≤ g z at hy
    rw [hg_eq y, hg_eq z, sub_self, norm_zero, zero_pow (by omega), zero_pow (by omega),
      mul_zero, mul_zero, add_zero, add_zero] at hy
    have h1 : 0 ≤ (M_p / ((p + 1).factorial : ℝ)) * ‖y - z‖ ^ (p + 1) := by positivity
    have h2 : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖y - z‖ ^ (q + 1) := by positivity
    have hsq : ‖y - z₀‖ ^ 2 ≤ ‖z - z₀‖ ^ 2 := le_of_mul_le_mul_left (by linarith) ha
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [norm_nonneg (y - z₀), norm_nonneg (z - z₀)]
  obtain ⟨yStar, hyStar_S, hyStar_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded (isClosed_le hg_cont continuous_const)
      hS_bdd).exists_isMinOn ⟨z, le_rfl⟩ hg_cont.continuousOn
  exact ⟨yStar, fun y ↦
    if hy : g y ≤ g z then hyStar_min hy else le_trans hyStar_S (not_le.mp hy).le⟩

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`m = 1`, `p = 2`, `q = 1`,
`θ = min(3, 2) = 2`, `h = 0`) showing that when `(q + 1) * U < 1` and `(p + 1) * UBar < 1`, the
unguarded contraction factor in Theorem 5.2(i) is strictly negative and violates the claimed bound
at `k = 0` under all standing assumptions of Theorems 5.1 and 5.2. -/
theorem counterexample_theorem5_3_part1_small_U :
    ∃ (F₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_p M_p M D C_u σ : ℝ) (L_q M_q : Fin 1 → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (xStar : EuclideanSpace ℝ (Fin 1)),
      HasSmoothData F₀ (fun _ ↦ 0) F 2 1 L_p L_q ∧
      HasFeasibleBoundedSublevels F₀ (fun _ ↦ 0) F ∧ HasMFCQ F ∧
      ConvexOn ℝ Set.univ F₀ ∧ (∀ i, ConvexOn ℝ Set.univ (F i)) ∧
      IsUniformlyConvexOfOrder F₀ ((min (2 + 1) (1 + 1) : ℕ) : ℝ) σ ∧
      (2 : ℝ) * L_p ≤ M_p ∧ 0 < M ∧ (∀ i, (1 : ℝ) * L_q i ≤ M_q i) ∧ 0 < D ∧ 0 < C_u ∧
      x 0 ∈ feasibleSet F ∧ xStar ∈ feasibleSet F ∧
      (∀ y ∈ feasibleSet F, compositeObj F₀ (fun _ ↦ 0) xStar ≤ compositeObj F₀ (fun _ ↦ 0) y) ∧
      (∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 1 M_q (x k)) ∧
      (∀ k, ∀ y ∈ mtaSubproblemFeasibleSet F 1 M_q (x k),
        mtaObjModel F₀ 2 1 M_p M (x (k + 1)) (x k) ≤ mtaObjModel F₀ 2 1 M_p M y (x k)) ∧
      (∀ k, ‖x k‖ ≤ D) ∧ ‖xStar‖ ≤ D ∧
      (∀ k y, subproblemLagrangian F₀ (fun _ ↦ 0) F 2 1 M_p M M_q (x (k + 1)) (x k) 0 ≤
        subproblemLagrangian F₀ (fun _ ↦ 0) F 2 1 M_p M M_q y (x k) 0) ∧
      ¬ (let D₁ := mtaConvexD1 2 L_p M_p; let D₂ := mtaConvexD2 1 M C_u L_q M_q
         let U := mtaUnifConvexU 2 1 D₁ D₂ D σ; let UBar := mtaUnifConvexUBar 2 1 D₁ D₂ D σ
         compositeObj F₀ (fun _ ↦ 0) (x 1) - compositeObj F₀ (fun _ ↦ 0) xStar ≤
           max (1 - (1 : ℝ) / (U ^ ((1 : ℝ) / (1 : ℝ)) *
                 ((1 + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (1 : ℝ))))
               (1 - (2 : ℝ) / (UBar ^ ((1 : ℝ) / (2 : ℝ)) *
                 ((2 + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ)))) *
           (compositeObj F₀ (fun _ ↦ 0) (x 0) - compositeObj F₀ (fun _ ↦ 0) xStar)) := by
  let F₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 0 + 50 * ‖w - 0‖ ^ 2
  let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ w ↦ (-2 / 25 : ℝ) + (1 / 200 : ℝ) * ‖w - 0‖ ^ 2
  obtain ⟨hfeas_iff, hsub, hmfcq, hF_conv⟩ := ball_constraint_props F₀
  have hex_min := fun z ↦ exists_quad_mtaObjModel_min (by norm_num : (0 : ℝ) < 50) 0
    (by decide : 2 ≤ 2) (q := 1) (by norm_num : (0 : ℝ) ≤ 2 / 100)
    (by norm_num : (0 : ℝ) ≤ 1 / 100) z
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := Nat.rec e1Unit (fun _ z ↦ Classical.choose (hex_min z))
  have hx_min : ∀ k y, mtaObjModel F₀ 2 1 (2 / 100) (1 / 100) (x (k + 1)) (x k) ≤
      mtaObjModel F₀ 2 1 (2 / 100) (1 / 100) y (x k) :=
    fun k ↦ Classical.choose_spec (hex_min (x k))
  have hx_norm : ∀ k, ‖x k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact norm_e1Unit.le
    | succ t ih =>
      have hle := hx_min t (x t)
      rw [mtaObjModel_self, mtaObjModel_def,
        highOrderTaylorPoly_quad_eq_self 50 0 0 (by decide : 2 ≤ 2)] at hle
      dsimp only [F₀] at hle; rw [sub_zero, sub_zero, zero_add, zero_add] at hle
      have : 0 ≤ ((2 / 100 : ℝ) / ((2 + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ 3 := by positivity
      have : 0 ≤ ((1 / 100 : ℝ) / ((1 + 1).factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (x (t + 1)), norm_nonneg (x t)]
  have hx_sub_feas : ∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 1 (fun _ ↦ 2 / 100) (x k) := by
    intro k; rw [mem_mtaSubproblemFeasibleSet_iff]; intro i; fin_cases i
    rw [mtaConModel_def, Optimization.highOrderTaylorPoly_succ _ 0,
      Optimization.highOrderTaylorPoly_zero, Optimization.iteratedDirectionalDeriv_one,
      (quad_hasGradientAt (1 / 200) (-2 / 25) 0 (x k)).hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    have hdist : ‖x (k + 1) - x k‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (hx_norm (k + 1)) (hx_norm k)).trans_eq (by norm_num))
    have hin : ⟪x k, x (k + 1) - x k⟫ ≤ ‖x k‖ * ‖x (k + 1) - x k‖ :=
      real_inner_le_norm (x k) (x (k + 1) - x k)
    dsimp only [F]; rw [sub_zero]
    have hf1 : ((0 + 1).factorial : ℝ) = 1 := by norm_num
    have hf2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num
    rw [hf1, hf2, show 1 + 1 = 2 from rfl]
    nlinarith [hx_norm k, hdist, hin, norm_nonneg (x k), norm_nonneg (x (k + 1) - x k)]
  have huc : IsUniformlyConvexOfOrder F₀ ((min (2 + 1) (1 + 1) : ℕ) : ℝ) 100 := by
    have h1 := quad_uniform_convex 50 0 0 (by norm_num)
    have hmin : ((min (2 + 1) (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin, show (100 : ℝ) = 2 * 50 by norm_num]; exact h1
  refine ⟨F₀, F, 1 / 100, 2 / 100, 1 / 100, 1, 1, 100, fun _ ↦ 1 / 100, fun _ ↦ 2 / 100,
    x, 0, ?_, hsub, hmfcq, quad_convexOn (by norm_num) 0 0, hF_conv, huc,
    by norm_num, by norm_num, fun _ ↦ by norm_num, zero_lt_one, zero_lt_one,
    (hfeas_iff _).mpr ((hx_norm 0).trans (by norm_num)), (hfeas_iff 0).mpr (by simp),
    fun y _ ↦ by
      simp only [compositeObj_apply, F₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
      positivity,
    hx_sub_feas, fun k y _ ↦ hx_min k y, hx_norm, by simp,
    fun k y ↦ by
      rw [subproblemLagrangian_apply, subproblemLagrangian_apply]
      simpa using hx_min k y,
    ?_⟩
  · rw [hasSmoothData_iff]
    refine ⟨by decide, by decide, by norm_num, fun _ ↦ by norm_num, quad_contDiff 50 0 0 2,
      quad_lip_ge_two (by norm_num) 0 (by decide),
      fun i ↦ by fin_cases i; exact quad_contDiff _ _ 0 1,
      fun i ↦ by
        fin_cases i
        have h1 := quad_lip_one (a := 1 / 200) (by norm_num) (-2 / 25) 0
        rw [show (2 : ℝ) * (1 / 200) = 1 / 100 by norm_num] at h1; exact h1,
      convexOn_const 0 convex_univ, continuous_const⟩
  · dsimp only
    have hU : mtaUnifConvexU 2 1 (mtaConvexD1 2 (1 / 100) (2 / 100))
        (mtaConvexD2 1 (1 / 100) 1 (fun _ : Fin 1 ↦ 1 / 100) (fun _ : Fin 1 ↦ 2 / 100))
        1 100 = 3 / 5000 := by
      simp only [mtaUnifConvexU_def, mtaConvexD1_def, mtaConvexD2_def, Fin.sum_univ_one]; norm_num
    have hUBar : mtaUnifConvexUBar 2 1 (mtaConvexD1 2 (1 / 100) (2 / 100))
        (mtaConvexD2 1 (1 / 100) 1 (fun _ : Fin 1 ↦ 1 / 100) (fun _ : Fin 1 ↦ 2 / 100))
        1 100 = (3 / 100 : ℝ) ^ (2 : ℝ) := by
      simp only [mtaUnifConvexUBar_def, mtaConvexD1_def, mtaConvexD2_def, Fin.sum_univ_one]
      norm_num
    rw [hU, hUBar, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 100)]
    have ht1_neg : 1 - (1 : ℝ) / ((3 / 5000 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) *
        ((1 + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (1 : ℝ))) < 0 := by norm_num
    have h3_eq : ((2 + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ)) = (3 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    have h3_le : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 9 := by
      calc (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 9 := by norm_num
    have h3_pos : 0 < (3 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have ht2_neg : 1 - (2 : ℝ) / (((3 / 100 : ℝ) ^ (2 * ((1 : ℝ) / (2 : ℝ)))) *
        ((2 + 1 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ))) < 0 := by
      rw [h3_eq, show (3 / 100 : ℝ) ^ (2 * ((1 : ℝ) / (2 : ℝ))) = 3 / 100 by norm_num]
      have hdiv_ge := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
        (mul_pos (by norm_num) h3_pos) (show (3 / 100 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 27 / 100 by
          nlinarith)
      norm_num at hdiv_ge ⊢; linarith
    have hx0_val : compositeObj F₀ (fun _ ↦ 0) (x 0) - compositeObj F₀ (fun _ ↦ 0) 0 = 50 := by
      simp [compositeObj_apply, F₀, x, norm_e1Unit]
    have hx1_nn : 0 ≤ compositeObj F₀ (fun _ ↦ 0) (x 1) - compositeObj F₀ (fun _ ↦ 0) 0 := by
      simp only [compositeObj_apply, F₀, sub_zero, zero_add, add_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    rw [hx0_val]; intro hcontra
    linarith [mul_neg_of_neg_of_pos (max_lt ht1_neg ht2_neg) (by norm_num : (0 : ℝ) < 50)]

private lemma part2_step0_global_min (y : EuclideanSpace ℝ (Fin 1)) :
    mtaObjModel (fun w ↦ 0 + 50 * ‖w - (-3 / 4 : ℝ) • e1Unit‖ ^ 2) 7 2 (1720320 / 243) (8 / 9)
        ((-1 / 2 : ℝ) • e1Unit) e1Unit ≤
      mtaObjModel (fun w ↦ 0 + 50 * ‖w - (-3 / 4 : ℝ) • e1Unit‖ ^ 2) 7 2 (1720320 / 243) (8 / 9)
        y e1Unit := by
  let z₀ : EuclideanSpace ℝ (Fin 1) := (-3 / 4 : ℝ) • e1Unit
  let x₁ : EuclideanSpace ℝ (Fin 1) := (-1 / 2 : ℝ) • e1Unit
  rw [mtaObjModel_def, mtaObjModel_def,
    highOrderTaylorPoly_quad_eq_self 50 0 z₀ (by decide : 2 ≤ 7),
    highOrderTaylorPoly_quad_eq_self 50 0 z₀ (by decide : 2 ≤ 7)]
  have hx1_z0 : ‖x₁ - z₀‖ = 1 / 4 := by
    rw [show x₁ - z₀ = (1 / 4 : ℝ) • e1Unit by dsimp [x₁, z₀]; module, norm_smul, norm_e1Unit]
    norm_num
  have hx1_x0 : ‖x₁ - e1Unit‖ = 3 / 2 := by
    rw [show x₁ - e1Unit = (-3 / 2 : ℝ) • e1Unit by dsimp [x₁]; module, norm_smul, norm_e1Unit]
    norm_num
  set r : ℝ := ‖y - e1Unit‖
  have hr : 0 ≤ r := norm_nonneg _
  have hy_sq : 1 / 16 - (1 / 2) * (r - 3 / 2) ≤ ‖y - z₀‖ ^ 2 := by
    rw [show y - z₀ = (1 / 4 : ℝ) • e1Unit + (y - x₁) by dsimp [x₁, z₀]; module,
      norm_add_sq_real, norm_smul, norm_e1Unit, real_inner_smul_left]
    have hcs : ⟪-e1Unit, y - e1Unit⟫ ≤ r :=
      (real_inner_le_norm _ _).trans_eq (by rw [norm_neg, norm_e1Unit, one_mul])
    have h2 : ⟪-e1Unit, y - e1Unit⟫ = 3 / 2 - ⟪e1Unit, y - x₁⟫ := by
      rw [show y - e1Unit = (y - x₁) - (3 / 2 : ℝ) • e1Unit by dsimp [x₁]; module,
        inner_neg_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_e1Unit]; ring
    have : 0 ≤ ‖y - x₁‖ ^ 2 := sq_nonneg _
    norm_num; linarith
  have hr8 : (3 / 2 : ℝ) ^ 8 + 8 * (3 / 2 : ℝ) ^ 7 * (r - 3 / 2) ≤ r ^ 8 := by
    let P : ℝ := r ^ 6 + 3 * r ^ 5 + (27 / 4) * r ^ 4 + (27 / 2) * r ^ 3 +
      (405 / 16) * r ^ 2 + (729 / 16) * r + 5103 / 64
    have h := show r ^ 8 - ((3 / 2 : ℝ) ^ 8 + 8 * (3 / 2 : ℝ) ^ 7 * (r - 3 / 2)) =
      (r - 3 / 2) ^ 2 * P by dsimp [P]; ring
    have : 0 ≤ (r - 3 / 2) ^ 2 * P := by dsimp [P]; positivity
    linarith
  have hr3 : (3 / 2 : ℝ) ^ 3 + 3 * (3 / 2 : ℝ) ^ 2 * (r - 3 / 2) ≤ r ^ 3 := by
    have h := show r ^ 3 - ((3 / 2 : ℝ) ^ 3 + 3 * (3 / 2 : ℝ) ^ 2 * (r - 3 / 2)) =
      (r - 3 / 2) ^ 2 * (r + 3) by ring
    have : 0 ≤ (r - 3 / 2) ^ 2 * (r + 3) := by positivity
    linarith
  have hf7 : ((7 + 1).factorial : ℝ) = 40320 := by norm_num
  have hf2 : ((2 + 1).factorial : ℝ) = 6 := by norm_num
  rw [hx1_z0, hx1_x0, hf7, hf2]
  linarith [mul_le_mul_of_nonneg_left hy_sq (by norm_num : (0 : ℝ) ≤ 50),
    mul_le_mul_of_nonneg_left hr8 (by norm_num : (0 : ℝ) ≤ (1720320 / 243 : ℝ) / 40320),
    mul_le_mul_of_nonneg_left hr3 (by norm_num : (0 : ℝ) ≤ (8 / 9 : ℝ) / 6)]

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`m = 1`, `p = 7`, `q = 2`,
`θ = 2 < 3 = min(8, 3)`, `h = 0`) showing that omitting the factor of `2` in `(2 * D)^(p - q)` and
`(2 * D)^(q - p)` in Theorem 5.2(ii) makes the claimed bound strictly false at `k = 0` under all
standing assumptions of Theorems 5.1 and 5.2. -/
theorem counterexample_theorem5_3_part2_missing_two :
    ∃ (F₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (L_p M_p M D C_u θ σ : ℝ) (L_q M_q : Fin 1 → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (xStar : EuclideanSpace ℝ (Fin 1)),
      HasSmoothData F₀ (fun _ ↦ 0) F 7 2 L_p L_q ∧
      HasFeasibleBoundedSublevels F₀ (fun _ ↦ 0) F ∧ HasMFCQ F ∧
      ConvexOn ℝ Set.univ F₀ ∧ (∀ i, ConvexOn ℝ Set.univ (F i)) ∧
      IsUniformlyConvexOfOrder F₀ θ σ ∧ θ < ((min (7 + 1) (2 + 1) : ℕ) : ℝ) ∧
      (7 : ℝ) * L_p ≤ M_p ∧ 0 < M ∧ (∀ i, (2 : ℝ) * L_q i ≤ M_q i) ∧ 0 < D ∧ 0 < C_u ∧
      x 0 ∈ feasibleSet F ∧ xStar ∈ feasibleSet F ∧
      (∀ y ∈ feasibleSet F, compositeObj F₀ (fun _ ↦ 0) xStar ≤ compositeObj F₀ (fun _ ↦ 0) y) ∧
      (∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 2 M_q (x k)) ∧
      (∀ k, ∀ y ∈ mtaSubproblemFeasibleSet F 2 M_q (x k),
        mtaObjModel F₀ 7 2 M_p M (x (k + 1)) (x k) ≤ mtaObjModel F₀ 7 2 M_p M y (x k)) ∧
      (∀ k, ‖x k‖ ≤ D) ∧ ‖xStar‖ ≤ D ∧
      (∀ k y, subproblemLagrangian F₀ (fun _ ↦ 0) F 7 2 M_p M M_q (x (k + 1)) (x k) 0 ≤
        subproblemLagrangian F₀ (fun _ ↦ 0) F 7 2 M_p M M_q y (x k) 0) ∧
      ¬ (let D₁ := mtaConvexD1 7 L_p M_p; let D₂ := mtaConvexD2 2 M C_u L_q M_q
         compositeObj F₀ (fun _ ↦ 0) (x 1) - compositeObj F₀ (fun _ ↦ 0) xStar ≤
           max (((D₁ * D ^ ((7 : ℤ) - (2 : ℤ)) + D₂) * θ ^ (((2 : ℝ) + 1) / θ)) /
                 σ ^ (((2 : ℝ) + 1) / θ))
               (((D₁ + D₂ * D ^ ((2 : ℤ) - (7 : ℤ))) * θ ^ (((7 : ℝ) + 1) / θ)) /
                 σ ^ (((7 : ℝ) + 1) / θ)) *
           (compositeObj F₀ (fun _ ↦ 0) (x 0) - compositeObj F₀ (fun _ ↦ 0) xStar) ^
             (((min (7 + 1) (2 + 1) : ℕ) : ℝ) / θ)) := by
  let z₀ : EuclideanSpace ℝ (Fin 1) := (-3 / 4 : ℝ) • e1Unit
  let F₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 0 + 50 * ‖w - z₀‖ ^ 2
  let F : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ w ↦ (-2 / 25 : ℝ) + (1 / 200 : ℝ) * ‖w - 0‖ ^ 2
  obtain ⟨hfeas_iff, hsub, hmfcq, hF_conv⟩ := ball_constraint_props F₀
  have hex_min := fun z ↦ exists_quad_mtaObjModel_min (by norm_num : (0 : ℝ) < 50) z₀
    (by decide : 2 ≤ 7) (q := 2) (by norm_num : (0 : ℝ) ≤ 1720320 / 243)
    (by norm_num : (0 : ℝ) ≤ 8 / 9) z
  let tailSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec ((-1 / 2 : ℝ) • e1Unit) (fun _ z ↦ Classical.choose (hex_min z))
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ match k with | 0 => e1Unit | t + 1 => tailSeq t
  have hx_min : ∀ k y, mtaObjModel F₀ 7 2 (1720320 / 243) (8 / 9) (x (k + 1)) (x k) ≤
      mtaObjModel F₀ 7 2 (1720320 / 243) (8 / 9) y (x k) := fun k y ↦ by
    cases k with
    | zero => exact part2_step0_global_min y
    | succ t => exact Classical.choose_spec (hex_min (tailSeq t)) y
  have htail_dist : ∀ t, ‖tailSeq t - z₀‖ ≤ 1 / 4 := fun t ↦ by
    induction t with
    | zero =>
      change ‖((-1 / 2 : ℝ) • e1Unit) - z₀‖ ≤ 1 / 4
      rw [show ((-1 / 2 : ℝ) • e1Unit) - z₀ = (1 / 4 : ℝ) • e1Unit by dsimp [z₀]; module,
        norm_smul, norm_e1Unit]; norm_num
    | succ s ih =>
      have hle := Classical.choose_spec (hex_min (tailSeq s)) (tailSeq s)
      change mtaObjModel F₀ 7 2 (1720320 / 243) (8 / 9) (tailSeq (s + 1)) (tailSeq s) ≤ _ at hle
      rw [mtaObjModel_self, mtaObjModel_def,
        highOrderTaylorPoly_quad_eq_self 50 0 z₀ (by decide : 2 ≤ 7)] at hle
      have : 0 ≤ ((1720320 / 243 : ℝ) / ((7 + 1).factorial : ℝ)) *
        ‖tailSeq (s + 1) - tailSeq s‖ ^ 8 := by positivity
      have : 0 ≤ ((8 / 9 : ℝ) / ((2 + 1).factorial : ℝ)) *
        ‖tailSeq (s + 1) - tailSeq s‖ ^ 3 := by positivity
      nlinarith [ih, norm_nonneg (tailSeq (s + 1) - z₀), norm_nonneg (tailSeq s - z₀)]
  have hz0_norm : ‖z₀‖ = 3 / 4 := by dsimp [z₀]; rw [norm_smul, norm_e1Unit]; norm_num
  have hx_norm : ∀ k, ‖x k‖ ≤ 1 := fun k ↦ by
    cases k with
    | zero => exact norm_e1Unit.le
    | succ t =>
      calc ‖tailSeq t‖ = ‖(tailSeq t - z₀) + z₀‖ := by abel_nf
        _ ≤ ‖tailSeq t - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 3 / 4 := add_le_add (htail_dist t) hz0_norm.le
        _ = 1 := by norm_num
  have hx_sub_feas :
      ∀ k, x (k + 1) ∈ mtaSubproblemFeasibleSet F 2 (fun _ ↦ 2 / 10000) (x k) := by
    intro k; rw [mem_mtaSubproblemFeasibleSet_iff]; intro i; fin_cases i
    have hf2 : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [mtaConModel_def,
      highOrderTaylorPoly_quad_eq_self (1 / 200) (-2 / 25) 0 (by decide : 2 ≤ 2),
      sub_zero, hf2]
    have hdist : ‖x (k + 1) - x k‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (hx_norm (k + 1)) (hx_norm k)).trans_eq (by norm_num))
    have hd3 : ‖x (k + 1) - x k‖ ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ (norm_nonneg _) hdist 3).trans_eq (by norm_num)
    nlinarith [hx_norm (k + 1), norm_nonneg (x (k + 1))]
  have huc : IsUniformlyConvexOfOrder F₀ 2 100 := by
    have h1 := quad_uniform_convex 50 0 z₀ (by norm_num)
    rw [show (100 : ℝ) = 2 * 50 by norm_num]; exact h1
  refine ⟨F₀, F, 1, 1720320 / 243, 8 / 9, 1, 1, 2, 100, fun _ ↦ 1 / 10000, fun _ ↦ 2 / 10000,
    x, z₀, ?_, hsub, hmfcq, quad_convexOn (by norm_num) 0 z₀, hF_conv, huc,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, zero_lt_one, zero_lt_one,
    (hfeas_iff _).mpr ((hx_norm 0).trans (by norm_num)),
    (hfeas_iff _).mpr (hz0_norm.le.trans (by norm_num)),
    fun y _ ↦ by
      simp only [compositeObj_apply, F₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
      positivity,
    hx_sub_feas, fun k y _ ↦ hx_min k y, hx_norm, hz0_norm.le.trans (by norm_num),
    fun k y ↦ by
      rw [subproblemLagrangian_apply, subproblemLagrangian_apply]
      simpa using hx_min k y,
    ?_⟩
  · rw [hasSmoothData_iff]
    refine ⟨by decide, by decide, zero_lt_one, fun _ ↦ by norm_num,
      quad_contDiff 50 0 z₀ 7, quad_lip_ge_two zero_le_one z₀ (by decide),
      fun i ↦ by fin_cases i; exact quad_contDiff _ _ 0 2,
      fun i ↦ by fin_cases i; exact quad_lip_ge_two (by norm_num) 0 (by decide),
      convexOn_const 0 convex_univ, continuous_const⟩
  · dsimp only
    have hx1_gap :
        compositeObj F₀ (fun _ ↦ 0) (x 1) - compositeObj F₀ (fun _ ↦ 0) z₀ = 25 / 8 := by
      have hx1 : x 1 = (-1 / 2 : ℝ) • e1Unit := rfl
      have hd : ((-1 / 2 : ℝ) • e1Unit) - z₀ = (1 / 4 : ℝ) • e1Unit := by dsimp [z₀]; module
      simp only [compositeObj_apply, F₀, hx1, hd, sub_self, norm_zero, norm_smul, norm_e1Unit]
      norm_num
    have hx0_gap :
        compositeObj F₀ (fun _ ↦ 0) (x 0) - compositeObj F₀ (fun _ ↦ 0) z₀ = 1225 / 8 := by
      have hx0 : x 0 = e1Unit := rfl
      have hd : e1Unit - z₀ = (7 / 4 : ℝ) • e1Unit := by dsimp [z₀]; module
      simp only [compositeObj_apply, F₀, hx0, hd, sub_self, norm_zero, norm_smul, norm_e1Unit]
      norm_num
    rw [hx1_gap, hx0_gap, show (((min (7 + 1) (2 + 1) : ℕ) : ℝ) / 2) = 3 / 2 by norm_num,
      one_zpow, one_zpow, mul_one, mul_one]
    set S := mtaConvexD1 7 1 (1720320 / 243) +
      mtaConvexD2 2 (8 / 9) 1 (fun _ : Fin 1 ↦ 1 / 10000) (fun _ : Fin 1 ↦ 2 / 10000)
    have hS_lt : S < 7 / 20 := by
      dsimp [S]; simp only [mtaConvexD1_def, mtaConvexD2_def, Fin.sum_univ_one]; norm_num
    have hS_pos : 0 < S := by
      dsimp [S]; simp only [mtaConvexD1_def, mtaConvexD2_def, Fin.sum_univ_one]; norm_num
    have ht1 : ((S * (2 : ℝ) ^ (((2 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((2 : ℝ) + 1) / 2)) *
        (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) < 2 := by
      rw [show ((2 : ℝ) + 1) / 2 = (3 / 2 : ℝ) by norm_num, mul_div_assoc,
        ← Real.div_rpow (by norm_num) (by norm_num), mul_assoc,
        ← Real.mul_rpow (by norm_num) (by norm_num),
        show (2 / 100 : ℝ) * (1225 / 8) = (7 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (7 / 4 : ℝ) ^ (2 * (3 / 2) : ℝ) = 343 / 64 by norm_num]
      linarith
    have hgap_le : (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) ≤ 4096 := by
      calc (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) ≤ ((16 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 4096 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have ht2 : ((S * (2 : ℝ) ^ (((7 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((7 : ℝ) + 1) / 2)) *
        (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) < 2 := by
      rw [mul_div_assoc, show (2 : ℝ) ^ (((7 : ℝ) + 1) / 2) / (100 : ℝ) ^ (((7 : ℝ) + 1) / 2) =
        16 / 100000000 by norm_num]
      have : (0 : ℝ) ≤ (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    have hmax_lt : max
        ((S * (2 : ℝ) ^ (((2 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((2 : ℝ) + 1) / 2))
        ((S * (2 : ℝ) ^ (((7 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((7 : ℝ) + 1) / 2)) *
        (1225 / 8 : ℝ) ^ (3 / 2 : ℝ) < 2 := by
      rcases max_choice
        ((S * (2 : ℝ) ^ (((2 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((2 : ℝ) + 1) / 2))
        ((S * (2 : ℝ) ^ (((7 : ℝ) + 1) / 2)) / (100 : ℝ) ^ (((7 : ℝ) + 1) / 2)) with h | h <;>
        rw [h]
      · exact ht1
      · exact ht2
    linarith

end ErrataCounterexamples

end Papers.arxiv_2402_15022
