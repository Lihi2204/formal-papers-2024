module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metin Gürses, Asli Pekcan, "Moving null
   curves and integrability", arXiv:2401.12841 (v1), https://arxiv.org/abs/2401.12841v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12841.MkdvSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MKdV Two-Soliton Surfaces, Example 2, and Global Smoothness (Section 6.2)

Formalization of the MKdV two-soliton surfaces, Example 2, and Erratum #11 (lines 471–499) of
Gürses and Pekcan, *Moving null curves and integrability* (`arXiv:2401.12841v1`), under standard
Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **Two-soliton & Example 2**: `mkdvTwoSolitonP`, `mkdvTwoSolitonA`, `mkdvTwoSolitonR`,
  `mkdvTwoSolitonKappa`, `hirotaBilinear_mkdvTwoSoliton`, `mkdvTwoSoliton_solves_mkdv`,
  `mkdvTwoSolitonKappa_eq`, `erratum_sec6_twoSoliton_global_smooth`, `mkdvExample2_props`,
  `erratum_sec6_example2_no_singularities`.

## Formalization Notes

- **Erratum #11 (line 499)**: Line 499 asserts two-soliton `κ` and Example 2 `H, K` have
  finite-`t` singularities. In fact `p² + r² ≥ (e^{θ₁} + e^{θ₂})² > 0` holds globally
  (`erratum_sec6_twoSoliton_global_smooth`), and in Example 2 `κ > 0`, `C > 0`, `κ² + 2 α₀ > 0`
  hold everywhere on `ℝ²`, so `κ, C, H, K` are globally `ContDiff ℝ ⊤`
  (`erratum_sec6_example2_no_singularities`).
-/

public section

open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_2401_12841

/-! ### 1. Two-Soliton Surfaces, Example 2, and Erratum #11 (Lines 471–499) -/

section TwoSoliton

/-- Two-soliton numerator `p(s, t) = e^{θ₁} + e^{θ₂}` with `θ_j = k_j s + k_j³ t + δ_j`. -/
noncomputable def mkdvTwoSolitonP (k₁ k₂ δ₁ δ₂ s t : ℝ) : ℝ :=
  Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) + Real.exp (k₂ * s + k₂ ^ 3 * t + δ₂)

/-- Definitional unfolding of `mkdvTwoSolitonP`. -/
theorem mkdvTwoSolitonP_def (k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ = fun s t ↦
      Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) + Real.exp (k₂ * s + k₂ ^ 3 * t + δ₂) := by rfl

/-- Pointwise evaluation of `mkdvTwoSolitonP`. -/
@[simp, grind =] theorem mkdvTwoSolitonP_apply (k₁ k₂ δ₁ δ₂ s t : ℝ) :
    mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ s t =
      Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) + Real.exp (k₂ * s + k₂ ^ 3 * t + δ₂) := by rfl

/-- Two-soliton phase-shift coefficient `A₁₂ = -(k₁ - k₂)² / (k₁ + k₂)²` (line 472). -/
noncomputable def mkdvTwoSolitonA (k₁ k₂ : ℝ) : ℝ := -((k₁ - k₂) ^ 2 / (k₁ + k₂) ^ 2)

/-- Definitional unfolding of `mkdvTwoSolitonA`. -/
theorem mkdvTwoSolitonA_def :
    mkdvTwoSolitonA = fun k₁ k₂ ↦ -((k₁ - k₂) ^ 2 / (k₁ + k₂) ^ 2) := by rfl

/-- Pointwise evaluation of `mkdvTwoSolitonA`. -/
@[simp, grind =] theorem mkdvTwoSolitonA_apply (k₁ k₂ : ℝ) :
    mkdvTwoSolitonA k₁ k₂ = -((k₁ - k₂) ^ 2 / (k₁ + k₂) ^ 2) := by rfl

/-- Two-soliton denominator `r(s, t) = 1 + A₁₂ e^{θ₁ + θ₂}` (line 471). -/
noncomputable def mkdvTwoSolitonR (k₁ k₂ δ₁ δ₂ s t : ℝ) : ℝ :=
  1 + mkdvTwoSolitonA k₁ k₂ *
    Real.exp ((k₁ * s + k₁ ^ 3 * t + δ₁) + (k₂ * s + k₂ ^ 3 * t + δ₂))

/-- Definitional unfolding of `mkdvTwoSolitonR`. -/
theorem mkdvTwoSolitonR_def (k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ = fun s t ↦
      1 + mkdvTwoSolitonA k₁ k₂ *
        Real.exp ((k₁ * s + k₁ ^ 3 * t + δ₁) + (k₂ * s + k₂ ^ 3 * t + δ₂)) := by rfl

/-- Pointwise evaluation of `mkdvTwoSolitonR`. -/
@[simp, grind =] theorem mkdvTwoSolitonR_apply (k₁ k₂ δ₁ δ₂ s t : ℝ) :
    mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ s t =
      1 + mkdvTwoSolitonA k₁ k₂ *
        Real.exp ((k₁ * s + k₁ ^ 3 * t + δ₁) + (k₂ * s + k₂ ^ 3 * t + δ₂)) := by rfl

/-- Two-soliton MKdV curvature `κ = Hirota.mkdvRatioPotential p r` (eq. (474)). -/
noncomputable def mkdvTwoSolitonKappa (k₁ k₂ δ₁ δ₂ s t : ℝ) : ℝ :=
  Hirota.mkdvRatioPotential (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂) (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) s t

/-- Definitional unfolding of `mkdvTwoSolitonKappa`. -/
theorem mkdvTwoSolitonKappa_def (k₁ k₂ δ₁ δ₂ : ℝ) :
    mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂ = Hirota.mkdvRatioPotential
      (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂) (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) := by rfl

/-- Pointwise evaluation of `mkdvTwoSolitonKappa`. -/
@[simp, grind =] theorem mkdvTwoSolitonKappa_apply (k₁ k₂ δ₁ δ₂ s t : ℝ) :
    mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂ s t = Hirota.mkdvRatioPotential
      (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂) (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) s t := by rfl

private lemma exp_two_mul (θ : ℝ) : Real.exp (2 * θ) = Real.exp θ ^ 2 := by
  rw [← Real.exp_nat_mul]; norm_num

/-- **Two-soliton Hirota bilinear identities (eqs. (428)–(429))**: Whenever `k₁ + k₂ ≠ 0`,
`(D_s³ - D_t){p · r} = 0` and `D_s²{p · p} + D_s²{r · r} = 0` everywhere on `ℝ²`. -/
theorem hirotaBilinear_mkdvTwoSoliton {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (δ₁ δ₂ s t : ℝ) :
    let p := mkdvTwoSolitonP k₁ k₂ δ₁ δ₂
    let r := mkdvTwoSolitonR k₁ k₂ δ₁ δ₂
    Hirota.hirotaD2 3 0 p r s t = Hirota.hirotaD2 0 1 p r s t ∧
      Hirota.hirotaD2 2 0 p p s t + Hirota.hirotaD2 2 0 r r s t = 0 := by
  intro p r
  let e₁ : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (k₁ * u + k₁ ^ 3 * v + δ₁)
  let e₂ : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (k₂ * u + k₂ ^ 3 * v + δ₂)
  let e₀ : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (0 * u + 0 * v + 0)
  let e₁₂ : ℝ → ℝ → ℝ :=
    fun u v ↦ Real.exp ((k₁ + k₂) * u + (k₁ ^ 3 + k₂ ^ 3) * v + (δ₁ + δ₂))
  have hcd : ∀ a b c : ℝ,
      ContDiffAt ℝ 3 (Function.uncurry fun u v ↦ Real.exp (a * u + b * v + c)) (s, t) :=
    fun a b c ↦ ContDiff.contDiffAt (by
      change ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c))
      fun_prop)
  have he₁ := hcd k₁ (k₁ ^ 3) δ₁
  have he₂ := hcd k₂ (k₂ ^ 3) δ₂
  have he₀ := hcd 0 0 0
  have he₁₂ := hcd (k₁ + k₂) (k₁ ^ 3 + k₂ ^ 3) (δ₁ + δ₂)
  have hpeq : p = fun u v ↦ e₁ u v + e₂ u v := rfl
  have hreq : r = fun u v ↦ e₀ u v + mkdvTwoSolitonA k₁ k₂ * e₁₂ u v := by
    funext u v; simp only [r, mkdvTwoSolitonR_apply, e₀, e₁₂, zero_mul, add_zero, Real.exp_zero]
    rw [show (k₁ * u + k₁ ^ 3 * v + δ₁) + (k₂ * u + k₂ ^ 3 * v + δ₂) =
      (k₁ + k₂) * u + (k₁ ^ 3 + k₂ ^ 3) * v + (δ₁ + δ₂) by ring]
  have hexp1 : ∀ m n : ℕ, m + n ≤ 3 → Hirota.hirotaD2 m n p r s t =
      Hirota.hirotaD2 m n e₁ e₀ s t + mkdvTwoSolitonA k₁ k₂ * Hirota.hirotaD2 m n e₁ e₁₂ s t +
      Hirota.hirotaD2 m n e₂ e₀ s t +
      mkdvTwoSolitonA k₁ k₂ * Hirota.hirotaD2 m n e₂ e₁₂ s t := by
    intro m n hmn
    have hle : ((m + n : ℕ) : ℕ∞ω) ≤ (3 : ℕ∞ω) := by exact_mod_cast hmn
    rw [hpeq, hreq, Hirota.hirotaD2_add_left (he₁.of_le hle) (he₂.of_le hle),
      Hirota.hirotaD2_add_right (he₀.of_le hle) ((contDiffAt_const.mul he₁₂).of_le hle),
      Hirota.hirotaD2_add_right (he₀.of_le hle) ((contDiffAt_const.mul he₁₂).of_le hle),
      Hirota.hirotaD2_const_mul_right _ (he₁₂.of_le hle),
      Hirota.hirotaD2_const_mul_right _ (he₁₂.of_le hle)]; ring
  refine ⟨?_, ?_⟩
  · rw [hexp1 3 0 (by norm_num), hexp1 0 1 (by norm_num)]
    dsimp only [e₁, e₂, e₀, e₁₂]; simp only [Hirota.hirotaD2_exp_linear]; ring_nf
  · have hle : ((2 + 0 : ℕ) : ℕ∞ω) ≤ (3 : ℕ∞ω) := by norm_num
    have hpp : Hirota.hirotaD2 2 0 p p s t = Hirota.hirotaD2 2 0 e₁ e₁ s t +
        Hirota.hirotaD2 2 0 e₁ e₂ s t + Hirota.hirotaD2 2 0 e₂ e₁ s t +
        Hirota.hirotaD2 2 0 e₂ e₂ s t := by
      rw [hpeq, Hirota.hirotaD2_add_left (he₁.of_le hle) (he₂.of_le hle),
        Hirota.hirotaD2_add_right (he₁.of_le hle) (he₂.of_le hle),
        Hirota.hirotaD2_add_right (he₁.of_le hle) (he₂.of_le hle)]; ring
    have hrr : Hirota.hirotaD2 2 0 r r s t = Hirota.hirotaD2 2 0 e₀ e₀ s t +
        mkdvTwoSolitonA k₁ k₂ * Hirota.hirotaD2 2 0 e₀ e₁₂ s t +
        mkdvTwoSolitonA k₁ k₂ * Hirota.hirotaD2 2 0 e₁₂ e₀ s t +
        mkdvTwoSolitonA k₁ k₂ ^ 2 * Hirota.hirotaD2 2 0 e₁₂ e₁₂ s t := by
      rw [hreq, Hirota.hirotaD2_add_left (he₀.of_le hle) ((contDiffAt_const.mul he₁₂).of_le hle),
        Hirota.hirotaD2_add_right (he₀.of_le hle) ((contDiffAt_const.mul he₁₂).of_le hle),
        Hirota.hirotaD2_add_right (he₀.of_le hle) ((contDiffAt_const.mul he₁₂).of_le hle),
        Hirota.hirotaD2_const_mul_right (f := e₀) _ (he₁₂.of_le hle),
        Hirota.hirotaD2_const_mul_left (g := e₀) _ (he₁₂.of_le hle),
        Hirota.hirotaD2_const_mul_left (g := fun u v ↦ mkdvTwoSolitonA k₁ k₂ * e₁₂ u v) _
          (he₁₂.of_le hle),
        Hirota.hirotaD2_const_mul_right (f := e₁₂) _ (he₁₂.of_le hle)]; ring
    rw [hpp, hrr]; dsimp only [e₁, e₂, e₀, e₁₂]; simp only [Hirota.hirotaD2_exp_linear]
    have h1 : Real.exp ((k₂ + k₁) * s + (k₂ ^ 3 + k₁ ^ 3) * t + (δ₂ + δ₁)) =
        Real.exp ((k₁ + k₂) * s + (k₁ ^ 3 + k₂ ^ 3) * t + (δ₁ + δ₂)) := by congr 1; ring
    have h2 : Real.exp ((0 + (k₁ + k₂)) * s + (0 + (k₁ ^ 3 + k₂ ^ 3)) * t + (0 + (δ₁ + δ₂))) =
        Real.exp ((k₁ + k₂) * s + (k₁ ^ 3 + k₂ ^ 3) * t + (δ₁ + δ₂)) := by congr 1; ring
    have h3 : Real.exp (((k₁ + k₂) + 0) * s + ((k₁ ^ 3 + k₂ ^ 3) + 0) * t + ((δ₁ + δ₂) + 0)) =
        Real.exp ((k₁ + k₂) * s + (k₁ ^ 3 + k₂ ^ 3) * t + (δ₁ + δ₂)) := by congr 1; ring
    rw [h1, h2, h3]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
      mul_one, zero_mul, zero_add, add_zero, zero_sub, neg_sq]
    dsimp only [mkdvTwoSolitonA]; field_simp [hk]; ring

/-- **Two-soliton MKdV solution**: Whenever `k₁ + k₂ ≠ 0`, `mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂`
solves the `k₀ = -8` MKdV PDE and zero-curvature condition everywhere on `ℝ²`. -/
theorem mkdvTwoSoliton_solves_mkdv {k₁ k₂ : ℝ} (hk : k₁ + k₂ ≠ 0) (δ₁ δ₂ s t : ℝ) :
    let κ := mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂
    (deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
      3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0) ∧
    Matrix.IsZeroCurvatureAt (fun y q ↦ darbouxLambda3 (κ y q) (-8 * κ y q))
      (fun y q ↦ movingTimeMat 0
        (iteratedDeriv 2 (fun z ↦ κ z q) y - (-8 : ℝ) * κ y q ^ 3)
        (-8 * (iteratedDeriv 2 (fun z ↦ κ z q) y - (-8 : ℝ) * κ y q ^ 3))) s t := by
  intro κ
  have hp : ContDiffAt ℝ 4 (Function.uncurry (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂)) (s, t) := by
    change ContDiffAt ℝ 4 (fun q : ℝ × ℝ ↦ Real.exp (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) +
      Real.exp (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂)) (s, t); fun_prop
  have hr : ContDiffAt ℝ 4 (Function.uncurry (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂)) (s, t) := by
    change ContDiffAt ℝ 4 (fun q : ℝ × ℝ ↦ 1 + mkdvTwoSolitonA k₁ k₂ *
      Real.exp ((k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) + (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂))) (s, t)
    fun_prop
  have hΔ : mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ s t ^ 2 + mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ s t ^ 2 ≠ 0 := by
    have hp_pos : 0 < mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ s t := by dsimp [mkdvTwoSolitonP]; positivity
    positivity
  have h1 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 3 0 (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂)
      (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) u t =
      Hirota.hirotaD2 0 1 (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂) (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) u t :=
    Filter.Eventually.of_forall fun u ↦ (hirotaBilinear_mkdvTwoSoliton hk δ₁ δ₂ u t).1
  have h2 : ∀ᶠ u in 𝓝 s, Hirota.hirotaD2 2 0 (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂)
      (mkdvTwoSolitonP k₁ k₂ δ₁ δ₂) u t +
      Hirota.hirotaD2 2 0 (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂) u t = 0 :=
    Filter.Eventually.of_forall fun u ↦ (hirotaBilinear_mkdvTwoSoliton hk δ₁ δ₂ u t).2
  exact ⟨mkdv_hirota_eq_pde hp hr hΔ h1 h2, mkdv_hirota_zeroCurvature hp hr hΔ h1 h2⟩

/-- Explicit two-soliton curvature formula (eq. (474)). -/
theorem mkdvTwoSolitonKappa_eq (k₁ k₂ δ₁ δ₂ s t : ℝ) :
    let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
    let θ₂ := k₂ * s + k₂ ^ 3 * t + δ₂
    let A₁₂ := mkdvTwoSolitonA k₁ k₂
    mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂ s t =
      (k₁ * Real.exp θ₁ + k₂ * Real.exp θ₂ -
        A₁₂ * Real.exp (θ₁ + θ₂) * (k₁ * Real.exp θ₂ + k₂ * Real.exp θ₁)) /
        (1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
          2 * Real.exp (θ₁ + θ₂) * (1 + A₁₂) + A₁₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂)) := by
  intro θ₁ θ₂ A₁₂
  set u := Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁)
  set v := Real.exp (k₂ * s + k₂ ^ 3 * t + δ₂)
  have hp_drv : HasDerivAt (fun y ↦ mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ y t) (k₁ * u + k₂ * v) s := by
    have h1 := ((((hasDerivAt_id' s).const_mul k₁).add_const (k₁ ^ 3 * t)).add_const δ₁).exp
    have h2 := ((((hasDerivAt_id' s).const_mul k₂).add_const (k₂ ^ 3 * t)).add_const δ₂).exp
    simp_rw [mkdvTwoSolitonP_apply]; exact (h1.fun_add h2).congr_deriv (by ring)
  have hr_drv : HasDerivAt (fun y ↦ mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ y t)
      (A₁₂ * (k₁ + k₂) * Real.exp (θ₁ + θ₂)) s := by
    have h1 := (((hasDerivAt_id' s).const_mul k₁).add_const (k₁ ^ 3 * t)).add_const δ₁
    have h2 := (((hasDerivAt_id' s).const_mul k₂).add_const (k₂ ^ 3 * t)).add_const δ₂
    simp_rw [mkdvTwoSolitonR_apply]
    exact ((hasDerivAt_const s 1).fun_add (((h1.fun_add h2).exp).const_mul A₁₂)).congr_deriv
      (by dsimp only [A₁₂, θ₁, θ₂]; ring)
  rw [mkdvTwoSolitonKappa_apply, Hirota.mkdvRatioPotential_apply, hp_drv.deriv, hr_drv.deriv]
  simp only [mkdvTwoSolitonP_apply, mkdvTwoSolitonR_apply]
  dsimp only [θ₁, θ₂]
  have huv : Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁ + (k₂ * s + k₂ ^ 3 * t + δ₂)) = u * v :=
    Real.exp_add _ _
  have h2uv : Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁) + 2 * (k₂ * s + k₂ ^ 3 * t + δ₂)) =
      u ^ 2 * v ^ 2 := by rw [Real.exp_add, exp_two_mul, exp_two_mul]
  rw [huv, exp_two_mul, exp_two_mul, h2uv]
  change ((k₁ * u + k₂ * v) * (1 + A₁₂ * (u * v)) -
      (u + v) * (A₁₂ * (k₁ + k₂) * (u * v))) / ((u + v) ^ 2 + (1 + A₁₂ * (u * v)) ^ 2) = _
  have hden : (u + v) ^ 2 + (1 + A₁₂ * (u * v)) ^ 2 =
      1 + u ^ 2 + v ^ 2 + 2 * (u * v) * (1 + A₁₂) + A₁₂ ^ 2 * (u ^ 2 * v ^ 2) := by ring
  have hnum : (k₁ * u + k₂ * v) * (1 + A₁₂ * (u * v)) - (u + v) * (A₁₂ * (k₁ + k₂) * (u * v)) =
      k₁ * u + k₂ * v - A₁₂ * (u * v) * (k₁ * v + k₂ * u) := by ring
  rw [hden, hnum]

/-- **Erratum #11a (Sec. 6.2, line 499)**: For ALL `k₁, k₂, δ₁, δ₂, s, t ∈ ℝ`,
`p² + r² ≥ (e^{θ₁} + e^{θ₂})² > 0`, the denominator of (474) is strictly positive everywhere,
and `mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂` is globally `ContDiff ℝ ⊤` on `ℝ²`. -/
theorem erratum_sec6_twoSoliton_global_smooth (k₁ k₂ δ₁ δ₂ : ℝ) :
    (∀ s t : ℝ,
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      let θ₂ := k₂ * s + k₂ ^ 3 * t + δ₂
      let A₁₂ := mkdvTwoSolitonA k₁ k₂
      (0 : ℝ) < (Real.exp θ₁ + Real.exp θ₂) ^ 2 ∧
      (Real.exp θ₁ + Real.exp θ₂) ^ 2 ≤
        mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ s t ^ 2 + mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ s t ^ 2 ∧
      0 < 1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) +
        2 * Real.exp (θ₁ + θ₂) * (1 + A₁₂) + A₁₂ ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂)) := by
  have hden_eq (s t : ℝ) :
      mkdvTwoSolitonP k₁ k₂ δ₁ δ₂ s t ^ 2 + mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ s t ^ 2 =
        1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁)) +
          Real.exp (2 * (k₂ * s + k₂ ^ 3 * t + δ₂)) +
          2 * Real.exp ((k₁ * s + k₁ ^ 3 * t + δ₁) + (k₂ * s + k₂ ^ 3 * t + δ₂)) *
            (1 + mkdvTwoSolitonA k₁ k₂) +
          mkdvTwoSolitonA k₁ k₂ ^ 2 *
            Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁) + 2 * (k₂ * s + k₂ ^ 3 * t + δ₂)) := by
    dsimp only [mkdvTwoSolitonP, mkdvTwoSolitonR]
    rw [Real.exp_add (k₁ * s + k₁ ^ 3 * t + δ₁), Real.exp_add (2 * _), exp_two_mul, exp_two_mul]
    ring
  have hden_pos (s t : ℝ) : 0 < 1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁)) +
      Real.exp (2 * (k₂ * s + k₂ ^ 3 * t + δ₂)) +
      2 * Real.exp ((k₁ * s + k₁ ^ 3 * t + δ₁) + (k₂ * s + k₂ ^ 3 * t + δ₂)) *
        (1 + mkdvTwoSolitonA k₁ k₂) +
      mkdvTwoSolitonA k₁ k₂ ^ 2 *
        Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁) + 2 * (k₂ * s + k₂ ^ 3 * t + δ₂)) := by
    rw [← hden_eq s t]; dsimp [mkdvTwoSolitonP]; positivity
  refine ⟨fun s t ↦ ⟨by positivity, ?_, hden_pos s t⟩, ?_⟩
  · dsimp [mkdvTwoSolitonP]; linarith [sq_nonneg (mkdvTwoSolitonR k₁ k₂ δ₁ δ₂ s t)]
  · have hfun : Function.uncurry (mkdvTwoSolitonKappa k₁ k₂ δ₁ δ₂) = fun q : ℝ × ℝ ↦
        (k₁ * Real.exp (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) +
          k₂ * Real.exp (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂) -
          mkdvTwoSolitonA k₁ k₂ *
            Real.exp ((k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) + (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂)) *
            (k₁ * Real.exp (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂) +
              k₂ * Real.exp (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁))) /
          (1 + Real.exp (2 * (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁)) +
            Real.exp (2 * (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂)) +
            2 * Real.exp ((k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) +
              (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂)) * (1 + mkdvTwoSolitonA k₁ k₂) +
            mkdvTwoSolitonA k₁ k₂ ^ 2 * Real.exp (2 * (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁) +
              2 * (k₂ * q.1 + k₂ ^ 3 * q.2 + δ₂))) :=
      funext fun q ↦ mkdvTwoSolitonKappa_eq k₁ k₂ δ₁ δ₂ q.1 q.2
    rw [hfun]; exact ContDiff.div (by fun_prop) (by fun_prop) fun q ↦ (hden_pos q.1 q.2).ne'

private noncomputable def expSum4 (c₀ : ℝ) (c a b : Fin 4 → ℝ) (s t : ℝ) : ℝ :=
  c₀ + ∑ i : Fin 4, c i * Real.exp (a i * s + b i * t)

private lemma hasDerivAt_expSum4_s (c₀ : ℝ) (c a b : Fin 4 → ℝ) (s t : ℝ) :
    HasDerivAt (fun y ↦ expSum4 c₀ c a b y t) (expSum4 0 (fun i ↦ c i * a i) a b s t) s := by
  have hs : ∀ i : Fin 4, HasDerivAt (fun y ↦ c i * Real.exp (a i * y + b i * t))
      (c i * a i * Real.exp (a i * s + b i * t)) s := fun i ↦
    ((((hasDerivAt_id' s).const_mul (a i)).add_const (b i * t)).exp.const_mul
      (c i)).congr_deriv (by ring)
  exact ((hasDerivAt_const s c₀).fun_add (HasDerivAt.fun_sum fun i _ ↦ hs i)).congr_deriv
    (by simp [expSum4])

private lemma hasDerivAt_expSum4_t (c₀ : ℝ) (c a b : Fin 4 → ℝ) (s t : ℝ) :
    HasDerivAt (fun r ↦ expSum4 c₀ c a b s r) (expSum4 0 (fun i ↦ c i * b i) a b s t) t := by
  have ht : ∀ i : Fin 4, HasDerivAt (fun r ↦ c i * Real.exp (a i * s + b i * r))
      (c i * b i * Real.exp (a i * s + b i * t)) t := fun i ↦
    ((((hasDerivAt_id' t).const_mul (b i)).const_add (a i * s)).exp.const_mul
      (c i)).congr_deriv (by ring)
  exact ((hasDerivAt_const t c₀).fun_add (HasDerivAt.fun_sum fun i _ ↦ ht i)).congr_deriv
    (by simp [expSum4])

private noncomputable def ex2Nc : Fin 4 → ℝ := ![1 / 4, 2, 49 / 324, 98 / 81]
private noncomputable def ex2Na : Fin 4 → ℝ := ![1 / 4, 2, 17 / 4, 5 / 2]
private noncomputable def ex2Nb : Fin 4 → ℝ := ![1 / 64, 8, 1025 / 64, 257 / 32]
private noncomputable def ex2Dc : Fin 4 → ℝ := ![1, 1, 64 / 81, 2401 / 6561]
private noncomputable def ex2Da : Fin 4 → ℝ := ![1 / 2, 4, 9 / 4, 9 / 2]
private noncomputable def ex2Db : Fin 4 → ℝ := ![1 / 32, 16, 513 / 64, 513 / 32]

private lemma ex2_kappa_eq (s t : ℝ) :
    mkdvTwoSolitonKappa (1 / 4) 2 0 0 s t =
      expSum4 0 ex2Nc ex2Na ex2Nb s t / expSum4 1 ex2Dc ex2Da ex2Db s t := by
  rw [mkdvTwoSolitonKappa_eq, show mkdvTwoSolitonA (1 / 4) 2 = -49 / 81 by
    rw [mkdvTwoSolitonA_apply]; norm_num]
  set θ₁ := (1 / 4 : ℝ) * s + (1 / 4) ^ 3 * t + 0
  set θ₂ := (2 : ℝ) * s + (2 : ℝ) ^ 3 * t + 0
  have hθ₁ : θ₁ = (1 / 4 : ℝ) * s + (1 / 64) * t := by dsimp [θ₁]; ring
  have hθ₂ : θ₂ = 2 * s + 8 * t := by dsimp [θ₂]; ring
  have he1 : Real.exp (θ₁ + θ₂) * Real.exp θ₂ = Real.exp ((17 / 4) * s + (1025 / 64) * t) := by
    rw [← Real.exp_add, hθ₁, hθ₂]; congr 1; ring
  have he2 : Real.exp (θ₁ + θ₂) * Real.exp θ₁ = Real.exp ((5 / 2) * s + (257 / 32) * t) := by
    rw [← Real.exp_add, hθ₁, hθ₂]; congr 1; ring
  have hd1 : Real.exp (2 * θ₁) = Real.exp ((1 / 2) * s + (1 / 32) * t) := by
    rw [hθ₁]; congr 1; ring
  have hd2 : Real.exp (2 * θ₂) = Real.exp (4 * s + 16 * t) := by rw [hθ₂]; congr 1; ring
  have hd3 : Real.exp (θ₁ + θ₂) = Real.exp ((9 / 4) * s + (513 / 64) * t) := by
    rw [hθ₁, hθ₂]; congr 1; ring
  have hd4 : Real.exp (2 * θ₁ + 2 * θ₂) = Real.exp ((9 / 2) * s + (513 / 32) * t) := by
    rw [hθ₁, hθ₂]; congr 1; ring
  have hN_exp : expSum4 0 ex2Nc ex2Na ex2Nb s t =
      (1 / 4 : ℝ) * Real.exp ((1 / 4) * s + (1 / 64) * t) + 2 * Real.exp (2 * s + 8 * t) +
        (49 / 324 : ℝ) * Real.exp ((17 / 4) * s + (1025 / 64) * t) +
        (98 / 81 : ℝ) * Real.exp ((5 / 2) * s + (257 / 32) * t) := by
    simp [expSum4, Fin.sum_univ_four, ex2Nc, ex2Na, ex2Nb]
  have hD_exp : expSum4 1 ex2Dc ex2Da ex2Db s t =
      1 + Real.exp ((1 / 2) * s + (1 / 32) * t) + Real.exp (4 * s + 16 * t) +
        (64 / 81 : ℝ) * Real.exp ((9 / 4) * s + (513 / 64) * t) +
        (2401 / 6561 : ℝ) * Real.exp ((9 / 2) * s + (513 / 32) * t) := by
    simp [expSum4, Fin.sum_univ_four, ex2Dc, ex2Da, ex2Db]; ring
  have hnum : (1 / 4 : ℝ) * Real.exp θ₁ + 2 * Real.exp θ₂ -
      -49 / 81 * Real.exp (θ₁ + θ₂) * ((1 / 4) * Real.exp θ₂ + 2 * Real.exp θ₁) =
      expSum4 0 ex2Nc ex2Na ex2Nb s t := by
    rw [hN_exp, ← he1, ← he2, hθ₁, hθ₂]; ring
  have hden : 1 + Real.exp (2 * θ₁) + Real.exp (2 * θ₂) + 2 * Real.exp (θ₁ + θ₂) * (1 + -49 / 81) +
      (-49 / 81) ^ 2 * Real.exp (2 * θ₁ + 2 * θ₂) = expSum4 1 ex2Dc ex2Da ex2Db s t := by
    rw [hD_exp, hd1, hd2, hd3, hd4]; ring
  rw [hnum, hden]

private lemma ex2_derivs_at_zero :
    let κ := mkdvTwoSolitonKappa (1 / 4) 2 0 0
    κ 0 0 = 47385 / 54536 ∧ deriv (fun y ↦ κ y 0) 0 = 18885393 / 92942978 ∧
    iteratedDeriv 2 (fun y ↦ κ y 0) 0 = -87273767726145 / 40549905985664 ∧
    deriv (fun r ↦ κ 0 r) 0 = 1292920785 / 1487087648 ∧
    deriv (fun r ↦ deriv (fun y ↦ κ y r) 0) 0 = -5772976833270465 / 648798495770624 := by
  intro κ
  let N := expSum4 0 ex2Nc ex2Na ex2Nb; let D := expSum4 1 ex2Dc ex2Da ex2Db
  let Ns := expSum4 0 (fun i ↦ ex2Nc i * ex2Na i) ex2Na ex2Nb
  let Nt := expSum4 0 (fun i ↦ ex2Nc i * ex2Nb i) ex2Na ex2Nb
  let Ds := expSum4 0 (fun i ↦ ex2Dc i * ex2Da i) ex2Da ex2Db
  let Dt := expSum4 0 (fun i ↦ ex2Dc i * ex2Db i) ex2Da ex2Db
  have hκ_eq : κ = fun s t ↦ N s t / D s t := funext₂ ex2_kappa_eq
  have hD_ne : ∀ s t, D s t ≠ 0 := fun s t ↦ by
    have hi : ∀ i : Fin 4, 0 ≤ ex2Dc i * Real.exp (ex2Da i * s + ex2Db i * t) := fun i ↦ by
      fin_cases i <;> dsimp [ex2Dc] <;> positivity
    dsimp [D, expSum4]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hi i]
  have hκs_all : ∀ s t, deriv (fun y ↦ κ y t) s =
      (Ns s t * D s t - N s t * Ds s t) / D s t ^ 2 := fun s t ↦ by
    rw [hκ_eq]
    exact ((hasDerivAt_expSum4_s 0 ex2Nc ex2Na ex2Nb s t).fun_div
      (hasDerivAt_expSum4_s 1 ex2Dc ex2Da ex2Db s t) (hD_ne s t)).deriv
  have hκt_all : ∀ s t, deriv (fun r ↦ κ s r) t =
      (Nt s t * D s t - N s t * Dt s t) / D s t ^ 2 := fun s t ↦ by
    rw [hκ_eq]
    exact ((hasDerivAt_expSum4_t 0 ex2Nc ex2Na ex2Nb s t).fun_div
      (hasDerivAt_expSum4_t 1 ex2Dc ex2Da ex2Db s t) (hD_ne s t)).deriv
  have hκss_0 := (((hasDerivAt_expSum4_s 0 (fun i ↦ ex2Nc i * ex2Na i) ex2Na ex2Nb 0 0).fun_mul
      (hasDerivAt_expSum4_s 1 ex2Dc ex2Da ex2Db 0 0)).fun_sub
      ((hasDerivAt_expSum4_s 0 ex2Nc ex2Na ex2Nb 0 0).fun_mul
      (hasDerivAt_expSum4_s 0 (fun i ↦ ex2Dc i * ex2Da i) ex2Da ex2Db 0 0))).fun_div
      ((hasDerivAt_expSum4_s 1 ex2Dc ex2Da ex2Db 0 0).fun_pow 2) (pow_ne_zero 2 (hD_ne 0 0))
  have hκst_0 := (((hasDerivAt_expSum4_t 0 (fun i ↦ ex2Nc i * ex2Na i) ex2Na ex2Nb 0 0).fun_mul
      (hasDerivAt_expSum4_t 1 ex2Dc ex2Da ex2Db 0 0)).fun_sub
      ((hasDerivAt_expSum4_t 0 ex2Nc ex2Na ex2Nb 0 0).fun_mul
      (hasDerivAt_expSum4_t 0 (fun i ↦ ex2Dc i * ex2Da i) ex2Da ex2Db 0 0))).fun_div
      ((hasDerivAt_expSum4_t 1 ex2Dc ex2Da ex2Db 0 0).fun_pow 2) (pow_ne_zero 2 (hD_ne 0 0))
  rw [show (fun y ↦ (Ns y 0 * D y 0 - N y 0 * Ds y 0) / D y 0 ^ 2) =
    fun y ↦ deriv (fun z ↦ κ z 0) y from funext fun y ↦ (hκs_all y 0).symm] at hκss_0
  rw [show (fun r ↦ (Ns 0 r * D 0 r - N 0 r * Ds 0 r) / D 0 r ^ 2) =
    fun r ↦ deriv (fun y ↦ κ y r) 0 from funext fun r ↦ (hκs_all 0 r).symm] at hκst_0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hκ_eq]; simp [N, D, expSum4, Fin.sum_univ_four, ex2Nc, ex2Dc]; norm_num
  · rw [hκs_all]; simp [N, D, Ns, Ds, expSum4, Fin.sum_univ_four, ex2Nc, ex2Na, ex2Dc, ex2Da]
    norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hκss_0.deriv]
    simp [expSum4, Fin.sum_univ_four, ex2Nc, ex2Na, ex2Dc, ex2Da]; norm_num
  · rw [hκt_all]; simp [N, D, Nt, Dt, expSum4, Fin.sum_univ_four, ex2Nc, ex2Nb, ex2Dc, ex2Db]
    norm_num
  · rw [hκst_0.deriv]
    simp [expSum4, Fin.sum_univ_four, ex2Nc, ex2Na, ex2Nb, ex2Dc, ex2Da, ex2Db]; norm_num

/-- **Example 2 (lines 478–498) & Erratum #11b (line 499)**: With `α₀ = 0, ε = 1, k₁ = 1/4,
k₂ = 2, δ₁ = δ₂ = 0`, `A₁₂ = -49/81`, `κ` solves MKdV everywhere, `κ > 0` globally on `ℝ²`
(so `C > 0` and `κ² + 2 α₀ > 0`), all of `κ, C, H, K` are globally `ContDiff ℝ ⊤`, and at
`(0, 0)` both `H` and `K` are explicitly nonzero. -/
theorem mkdvExample2_props :
    let α₀ : ℝ → ℝ := fun _ ↦ 0
    let κ := mkdvTwoSolitonKappa (1 / 4) 2 0 0
    mkdvTwoSolitonA (1 / 4) 2 = -49 / 81 ∧
    (∀ s t : ℝ,
      deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
        3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0) ∧
    (∀ s t : ℝ, 0 < κ s t ∧ 0 < κ s t ^ 2 / 2 + α₀ t ∧ 0 < κ s t ^ 2 + 2 * α₀ t) ∧
    ContDiff ℝ ⊤ (Function.uncurry κ) ∧
    ContDiff ℝ ⊤ (Function.uncurry (fun s t ↦ κ s t ^ 2 / 2 + α₀ t)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvMeanCurvature 1 (-8) κ α₀)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvGaussCurvature (-8) κ α₀)) ∧
    mkdvMeanCurvature 1 (-8) κ α₀ 0 0 = 18216823688 / 16216331625 ∧
    mkdvMeanCurvature 1 (-8) κ α₀ 0 0 ≠ 0 ∧
    mkdvGaussCurvature (-8) κ α₀ 0 0 = 6085020266973704 / 768410874050625 ∧
    mkdvGaussCurvature (-8) κ α₀ 0 0 ≠ 0 := by
  intro α₀ κ
  have hκ_pos : ∀ s t : ℝ, 0 < κ s t := fun s t ↦ by
    rw [show κ s t = expSum4 0 ex2Nc ex2Na ex2Nb s t / expSum4 1 ex2Dc ex2Da ex2Db s t from
      ex2_kappa_eq s t]
    have hN : 0 < expSum4 0 ex2Nc ex2Na ex2Nb s t := by
      have hi : ∀ i : Fin 4, 0 < ex2Nc i * Real.exp (ex2Na i * s + ex2Nb i * t) := fun i ↦ by
        fin_cases i <;> dsimp [ex2Nc] <;> positivity
      dsimp [expSum4]; linarith [Finset.sum_pos (fun i _ ↦ hi i) Finset.univ_nonempty]
    have hD : 0 < expSum4 1 ex2Dc ex2Da ex2Db s t := by
      have hi : ∀ i : Fin 4, 0 ≤ ex2Dc i * Real.exp (ex2Da i * s + ex2Db i * t) := fun i ↦ by
        fin_cases i <;> dsimp [ex2Dc] <;> positivity
      dsimp [expSum4]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hi i]
    exact div_pos hN hD
  have hκ_cd := (erratum_sec6_twoSoliton_global_smooth (1 / 4) 2 0 0).2
  have hC_cd : ContDiff ℝ ⊤ (Function.uncurry (fun s t ↦ κ s t ^ 2 / 2 + α₀ t)) := by
    change ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Function.uncurry κ q ^ 2 / 2 + 0)
    exact ((hκ_cd.pow 2).div_const 2).add contDiff_const
  have ⟨hH_cd, hK_cd⟩ := mkdvCurvatures_contDiff (ε := 1) (k₀ := -8) (α₀ := α₀) hκ_cd
    contDiff_const fun s t ↦ by
      dsimp [α₀]; rw [mul_zero, add_zero]; exact (pow_pos (hκ_pos s t) 2).ne'
  have ⟨hv0, hv1, hv2, hv3, hv4⟩ := ex2_derivs_at_zero
  have hH0 : mkdvMeanCurvature 1 (-8) κ α₀ 0 0 = 18216823688 / 16216331625 := by
    rw [mkdvMeanCurvature_apply]; dsimp only [κ, α₀]; rw [hv0, hv1, hv2]; norm_num
  have hK0 : mkdvGaussCurvature (-8) κ α₀ 0 0 = 6085020266973704 / 768410874050625 := by
    rw [mkdvGaussCurvature_apply]; dsimp only [κ, α₀]; rw [hv0, hv1, hv2, hv3, hv4]; simp; norm_num
  refine ⟨by rw [mkdvTwoSolitonA_apply]; norm_num,
    fun s t ↦ (mkdvTwoSoliton_solves_mkdv (by norm_num) 0 0 s t).1,
    fun s t ↦ ⟨hκ_pos s t, by dsimp [α₀]; have := hκ_pos s t; positivity,
      by dsimp [α₀]; have := hκ_pos s t; positivity⟩,
    hκ_cd, hC_cd, hH_cd, hK_cd, hH0, by rw [hH0]; norm_num, hK0, by rw [hK0]; norm_num⟩

/-- **Erratum #11b (Sec. 6.2, line 499)**: Refutes the claim that Example 2 curvatures `H, K`
develop singularities for finite `t`: `κ, C, H, K` are all globally smooth (`ContDiff ℝ ⊤`)
with `κ > 0`, `C > 0`, and `κ² + 2 α₀ > 0` everywhere on `ℝ²`. -/
theorem erratum_sec6_example2_no_singularities :
    let α₀ : ℝ → ℝ := fun _ ↦ 0
    let κ := mkdvTwoSolitonKappa (1 / 4) 2 0 0
    (∀ s t : ℝ, 0 < κ s t ∧ 0 < κ s t ^ 2 / 2 + α₀ t ∧ 0 < κ s t ^ 2 + 2 * α₀ t) ∧
    ContDiff ℝ ⊤ (Function.uncurry κ) ∧
    ContDiff ℝ ⊤ (Function.uncurry (fun s t ↦ κ s t ^ 2 / 2 + α₀ t)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvMeanCurvature 1 (-8) κ α₀)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvGaussCurvature (-8) κ α₀)) :=
  let ⟨_, _, hpos, h1, h2, h3, h4, _⟩ := mkdvExample2_props
  ⟨hpos, h1, h2, h3, h4⟩

end TwoSoliton

end Papers.arxiv_2401_12841
