module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v1), https://arxiv.org/abs/2409.15593v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2409_15593.Basic
public import Papers.arxiv_2409_15593.ConservationLawsBase

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Conservation Law (Law 5) and Closed-Form Flux Derivations

Formalization of Conservation Law 5 in Section 6.2 and its three flux derivations and closed-form
specializations in Section 6.4 for the constitutive stress-displacement PDE system
`σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (β + σ²)^n`, proved under standard Lean axioms.

## Main declarations

- `ordinaryHypergeometricPfaff_succ_ode_identity`: universal first-order identity
  `(x / a) F'(x) + F(x) = (1 - x)^(-b)` for `F = Real.ordinaryHypergeometricPfaff a b (a + 1)` on
  `x < 1 / 2` with `a > 0`.
- `hasDerivAt_sigma_mul_pfaff_half`, `hasDerivAt_sigma_cube_mul_pfaff_three_halves`: global real
  antiderivative formulas for `(β + s²)^m` and `s² (β + s²)^m` via
  `Real.ordinaryHypergeometricPfaff` at `-s² / β` (`β > 0`).
- `consLaw5Hypergeom`, `consLaw5Density`, `consLaw5Flux`, `consLaw5Hypergeom_ode`,
  `consLaw5_isConservationLawOn`, `consLaw5_rankUniform`: Conservation Law 5, its first-order
  hypergeometric ODE, conservation-law proof on `C² × C³` solutions, and rank uniformity.
- `consLaw5FluxForm1`, `consLaw5_divergence_form1`, `consLaw5_form1_general_sol_ode`,
  `consLaw5FluxForm2`, `consLaw5_divergence_form2`, `consLaw5_form2_sol_ode`,
  `consLaw5FluxForm3`, `consLaw5_divergence_form3`, `consLaw5_form3_sol_iff`: the three flux
  derivations in Section 6.4.
- `consLaw5Flux_n1_eq`, `consLaw5Flux_n2_eq`, `consLaw5Flux_n3_eq`, `consLaw5Flux_half_eq`,
  `consLaw5Flux_quarter_eq`, `consLaw5Hypergeom_third_eq`, and `consLaw5_linearStress_witness`:
  closed-form specializations for `n = 1, 2, 3, 1 / 2, 1 / 4`, parameter symmetry for `n = 1 / 3`,
  and a non-degenerate witness on `linearStressSol`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`):
- Section 6.2: `\label{magan-sys1-conslaw5}`, and rank
  relations `\label{rank-flux}`–`\label{rank-conslaw}` for rank `3n + 3`.
- Section 6.4: `\label{Tyn1rank6}`–`\label{Ttn1rank15}`,
  `\label{Tyn-rank3nplus3}`–`\label{solHsigma}`, and the `n = 1 / 3` symmetry identity.

## Formalization Notes

None for Conservation Law 5 in Section 6.2 or Section 6.4.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Universal First-Order Hypergeometric Identity and Antiderivatives -/

/-- Universal first-order differential identity for the Pfaff hypergeometric continuation with
lower parameter `a + 1`: for `0 < a` and `x < 1 / 2`,
`(x / a) * deriv F x + F x = (1 - x) ^ (-b)` where `F = Real.ordinaryHypergeometricPfaff a b (a+1)`.
-/
theorem ordinaryHypergeometricPfaff_succ_ode_identity {a b x : ℝ} (ha : 0 < a) (hx : x < 1 / 2) :
    (x / a) * deriv (Real.ordinaryHypergeometricPfaff a b (a + 1)) x +
      Real.ordinaryHypergeometricPfaff a b (a + 1) x = (1 - x) ^ (-b) := by
  let F : ℝ → ℝ := Real.ordinaryHypergeometricPfaff a b (a + 1)
  let W : ℝ → ℝ := fun z ↦ (z / a) * deriv F z + F z
  let Q : ℝ → ℝ := fun z ↦ (1 - z) ^ b * W z
  have hc : ∀ k : ℕ, (a + 1) + k ≠ 0 := fun k ↦ by positivity
  have hc1 : ∀ k : ℕ, (a + 1 + 1) + k ≠ 0 := fun k ↦ by positivity
  have hF_deriv : ∀ {z : ℝ}, z < 1 / 2 → HasDerivAt F (deriv F z) z := fun hz ↦ by
    rw [Real.deriv_ordinaryHypergeometricPfaff a b hc hz]
    exact Real.hasDerivAt_ordinaryHypergeometricPfaff a b hc hz
  have hF2_deriv : ∀ {z : ℝ}, z < 1 / 2 → HasDerivAt (deriv F) (deriv (deriv F) z) z :=
    fun {z} hz ↦ by
      have hev : deriv F =ᶠ[nhds z] fun w ↦
          a * b / (a + 1) * Real.ordinaryHypergeometricPfaff (a + 1) (b + 1) (a + 1 + 1) w := by
        filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
        exact Real.deriv_ordinaryHypergeometricPfaff a b hc hw
      have hd := ((Real.hasDerivAt_ordinaryHypergeometricPfaff (a + 1) (b + 1) hc1 hz).const_mul
        (a * b / (a + 1))).congr_of_eventuallyEq hev
      rwa [← hd.deriv] at hd
  have hQ_hasDeriv : ∀ z ∈ Iio (1 / 2 : ℝ), HasDerivAt Q 0 z := fun z hz ↦ by
    have hz_lt : z < 1 / 2 := hz
    have h1z_pos : 0 < 1 - z := by linarith
    let D : ℝ := (1 / a) * (z * deriv (deriv F) z + (a + 1) * deriv F z)
    have hW_hd : HasDerivAt W D z := by
      have hza : HasDerivAt (fun w : ℝ ↦ w / a) (1 / a) z := by
        simpa [one_div] using (hasDerivAt_id' z).div_const a
      refine ((hza.mul (hF2_deriv hz_lt)).add (hF_deriv hz_lt)).congr_deriv ?_
      dsimp only [D]; field_simp [ha.ne']; ring
    have hW_ode : (1 - z) * D = b * W z := by
      have ha_mul : a * ((1 - z) * D - b * W z) = 0 := by
        have hlin : a * ((1 - z) * D - b * W z) = z * (1 - z) * deriv (deriv F) z +
            ((a + 1) - (a + b + 1) * z) * deriv F z - a * b * F z := by
          dsimp only [D, W, F]; field_simp [ha.ne']; ring
        rw [hlin]; exact Real.ordinaryHypergeometricPfaff_ode a b hc hz_lt
      linarith [(mul_eq_zero.mp ha_mul).resolve_left ha.ne']
    have hpow_hd : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ b) (-b * (1 - z) ^ (b - 1)) z := by
      have hsub_hd : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub (1 : ℝ)
      exact ((Real.hasDerivAt_rpow_const (x := 1 - z) (p := b)
        (Or.inl h1z_pos.ne')).comp z hsub_hd).congr_deriv (by ring)
    refine (hpow_hd.mul hW_hd).congr_deriv ?_
    calc -b * (1 - z) ^ (b - 1) * W z + (1 - z) ^ b * D
        = -(1 - z) ^ b * (1 - z)⁻¹ * (b * W z) + (1 - z) ^ b * D := by
          rw [Real.rpow_sub_one h1z_pos.ne' b]; ring
      _ = -(1 - z) ^ b * ((1 - z)⁻¹ * (1 - z)) * D + (1 - z) ^ b * D := by rw [← hW_ode]; ring
      _ = 0 := by rw [inv_mul_cancel₀ h1z_pos.ne']; ring
  have hQ_eq : Q x = Q 0 :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Iio (convex_Iio (1 / 2 : ℝ)).isPreconnected
      (fun z hz ↦ (hQ_hasDeriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hQ_hasDeriv z hz).deriv) hx (by norm_num : (0 : ℝ) ∈ Iio (1 / 2))
  have h1x_pos : 0 < 1 - x := by linarith
  have hmul : (1 - x) ^ (-b) * Q x = W x := by
    dsimp only [Q]; rw [← mul_assoc, ← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero]
    exact one_mul _
  change W x = (1 - x) ^ (-b)
  rw [← hmul, hQ_eq, show Q 0 = 1 by simp [Q, W, F], mul_one]

private lemma neg_sq_div_lt_half {β : ℝ} (hβ : 0 < β) (s : ℝ) : -s ^ 2 / β < 1 / 2 := by
  have hle : -s ^ 2 / β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) hβ.le
  linarith

private lemma hasDerivAt_pfaff_comp_neg_sq_div (a b c : ℝ) {β : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hβ : 0 < β) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-x ^ 2 / β))
      (deriv (Real.ordinaryHypergeometricPfaff a b c) (-s ^ 2 / β) * (-2 * s / β)) s := by
  have hlt := neg_sq_div_lt_half hβ s
  have harg_hd : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / β) (-2 * s / β) s :=
    (((hasDerivAt_pow 2 s).neg).div_const β).congr_deriv (by push_cast; ring)
  have hF_hd : HasDerivAt (Real.ordinaryHypergeometricPfaff a b c)
      (deriv (Real.ordinaryHypergeometricPfaff a b c) (-s ^ 2 / β)) (-s ^ 2 / β) := by
    rw [Real.deriv_ordinaryHypergeometricPfaff a b hc hlt]
    exact Real.hasDerivAt_ordinaryHypergeometricPfaff a b hc hlt
  exact hF_hd.comp s harg_hd

/-- Unscaled antiderivative identity for `(1 + s² / β)^m` (`0 < β`) via `₂F₁(1/2, -m; 3/2; ·)`. -/
theorem hasDerivAt_sigma_mul_pfaff_half_unscaled {β : ℝ} (hβ : 0 < β) (m s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ x * Real.ordinaryHypergeometricPfaff (1 / 2) (-m) (3 / 2) (-x ^ 2 / β))
      ((1 + s ^ 2 / β) ^ m) s := by
  have hcomp := hasDerivAt_pfaff_comp_neg_sq_div (1 / 2) (-m) (3 / 2) (fun k ↦ by positivity) hβ s
  refine ((hasDerivAt_id' s).mul hcomp).congr_deriv ?_
  have hode := ordinaryHypergeometricPfaff_succ_ode_identity
    (a := 1 / 2) (b := -m) (x := -s ^ 2 / β) (by norm_num) (neg_sq_div_lt_half hβ s)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, neg_neg,
    show 1 - -s ^ 2 / β = 1 + s ^ 2 / β by ring] at hode
  linear_combination hode

/-- Global antiderivative identity for `(β + s²)^m` (`0 < β`) via `₂F₁(1/2, -m; 3/2; ·)`. -/
theorem hasDerivAt_sigma_mul_pfaff_half {β : ℝ} (hβ : 0 < β) (m s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ β ^ m * x * Real.ordinaryHypergeometricPfaff (1 / 2) (-m) (3 / 2) (-x ^ 2 / β))
      ((β + s ^ 2) ^ m) s := by
  have hd := (hasDerivAt_sigma_mul_pfaff_half_unscaled hβ m s).const_mul (β ^ m)
  have hfun : (fun x : ℝ ↦ β ^ m *
      (x * Real.ordinaryHypergeometricPfaff (1 / 2) (-m) (3 / 2) (-x ^ 2 / β))) =
      fun x ↦ β ^ m * x * Real.ordinaryHypergeometricPfaff (1 / 2) (-m) (3 / 2) (-x ^ 2 / β) := by
    ext x; ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [show 1 + s ^ 2 / β = (β + s ^ 2) / β by field_simp [hβ.ne'],
    Real.div_rpow (by positivity) hβ.le m, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ m).ne']

/-- Unscaled antiderivative identity for `s² (1 + s² / β)^m` (`0 < β`) via `₂F₁(3/2, -m; 5/2; ·)`.
-/
theorem hasDerivAt_sigma_cube_mul_pfaff_three_halves_unscaled {β : ℝ} (hβ : 0 < β) (m s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 3) * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-m) (5 / 2) (-x ^ 2 / β))
      (s ^ 2 * (1 + s ^ 2 / β) ^ m) s := by
  have hcomp := hasDerivAt_pfaff_comp_neg_sq_div (3 / 2) (-m) (5 / 2) (fun k ↦ by positivity) hβ s
  have hcube : HasDerivAt (fun x : ℝ ↦ (1 / 3 : ℝ) * x ^ 3) (s ^ 2) s :=
    ((hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ)).congr_deriv (by push_cast; ring)
  refine (hcube.mul hcomp).congr_deriv ?_
  have hode := ordinaryHypergeometricPfaff_succ_ode_identity
    (a := 3 / 2) (b := -m) (x := -s ^ 2 / β) (by norm_num) (neg_sq_div_lt_half hβ s)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, neg_neg,
    show 1 - -s ^ 2 / β = 1 + s ^ 2 / β by ring] at hode
  linear_combination s ^ 2 * hode

/-- Global antiderivative identity for `s² (β + s²)^m` (`0 < β`) via `₂F₁(3/2, -m; 5/2; ·)`. -/
theorem hasDerivAt_sigma_cube_mul_pfaff_three_halves {β : ℝ} (hβ : 0 < β) (m s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 3) * β ^ m * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-m) (5 / 2) (-x ^ 2 / β))
      (s ^ 2 * (β + s ^ 2) ^ m) s := by
  have hd := (hasDerivAt_sigma_cube_mul_pfaff_three_halves_unscaled hβ m s).const_mul (β ^ m)
  have hfun : (fun x : ℝ ↦ β ^ m *
      ((1 / 3) * x ^ 3 * Real.ordinaryHypergeometricPfaff (3 / 2) (-m) (5 / 2) (-x ^ 2 / β))) =
      fun x ↦ (1 / 3) * β ^ m * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-m) (5 / 2) (-x ^ 2 / β) := by ext x; ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [show 1 + s ^ 2 / β = (β + s ^ 2) / β by field_simp [hβ.ne'],
    Real.div_rpow (by positivity) hβ.le m, mul_left_comm,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ m).ne']

/-- When `0 < β` and `s ^ 2 < β`, `Real.ordinaryHypergeometricPfaff` at `-s ^ 2 / β` agrees with
`ordinaryHypergeometric`. -/
theorem ordinaryHypergeometricPfaff_neg_sq_div_eq_of_sq_lt (a b : ℝ) {c β s : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hβ : 0 < β) (hs : s ^ 2 < β) :
    Real.ordinaryHypergeometricPfaff a b c (-s ^ 2 / β) =
      ordinaryHypergeometric a b c (-s ^ 2 / β) :=
  Real.ordinaryHypergeometricPfaff_eq_of_Ioo a b hc
    ((lt_div_iff₀ hβ).mpr (by linarith)) (neg_sq_div_lt_half hβ s)

/-! ### 2. Conservation Law 5, Hypergeometric ODE, and Rank Uniformity -/

/-- Hypergeometric factor `f(t; y) = ₂F₁(3 / 2, -2n; 5 / 2; -σ(y, t)² / β)` in Law 5. -/
noncomputable def consLaw5Hypergeom (β n : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-σ p ^ 2 / β)

/-- Function-level definition of `consLaw5Hypergeom`. -/
theorem consLaw5Hypergeom_def (β n : ℝ) (σ : ℝ × ℝ → ℝ) :
    consLaw5Hypergeom β n σ =
      fun p ↦ Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-σ p ^ 2 / β) := by rfl

/-- Pointwise evaluation of `consLaw5Hypergeom`. -/
@[simp] theorem consLaw5Hypergeom_apply (β n : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Hypergeom β n σ p =
      Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-σ p ^ 2 / β) := by rfl

/-- On `σ(p)² < β` (`0 < β`), `consLaw5Hypergeom` agrees with `ordinaryHypergeometric`. -/
theorem consLaw5Hypergeom_eq_ordinaryHypergeometric_of_sq_lt {β n : ℝ} (hβ : 0 < β)
    (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hσ : σ p ^ 2 < β) :
    consLaw5Hypergeom β n σ p =
      ordinaryHypergeometric (3 / 2) (-2 * n) (5 / 2) (-σ p ^ 2 / β) :=
  ordinaryHypergeometricPfaff_neg_sq_div_eq_of_sq_lt (3 / 2) (-2 * n)
    (fun k ↦ by positivity) hβ hσ

/-- Conserved density `T^y = σ u (β + σ²)^n σ_t - (1 / 6) δ² u_t³` of Conservation Law 5. -/
noncomputable def consLaw5Density (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  σ p * u p * (β + σ p ^ 2) ^ n * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3

/-- Function-level definition of `consLaw5Density`. -/
theorem consLaw5Density_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw5Density δ β n σ u = fun p ↦
      σ p * u p * (β + σ p ^ 2) ^ n * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rfl

/-- Pointwise evaluation of `consLaw5Density`. -/
@[simp] theorem consLaw5Density_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β n σ u p =
      σ p * u p * (β + σ p ^ 2) ^ n * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rfl

/-- Conserved flux
`T^t = -(1 / (3 δ)) β^(2n) σ³ f(t; y) + (1 / 2) δ σ (β + σ²)^n (u_t² - 2 u u_{tt})` of Law 5. -/
noncomputable def consLaw5Flux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * consLaw5Hypergeom β n σ p +
    (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)

/-- Function-level definition of `consLaw5Flux`. -/
theorem consLaw5Flux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw5Flux δ β n σ u = fun p ↦
      -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * consLaw5Hypergeom β n σ p +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Pointwise evaluation of `consLaw5Flux`. -/
@[simp] theorem consLaw5Flux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β n σ u p =
      -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * consLaw5Hypergeom β n σ p +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

private lemma partialFst_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
  simpa only [smul_eq_mul] using partialFst_const_smul c F p

private lemma partialSnd_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
  simpa only [smul_eq_mul] using partialSnd_const_smul c F p

private lemma contDiff_pfaff_neg_sq_div {a b c β : ℝ} (hβ : 0 < β) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun s : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-s ^ 2 / β)) := by
  have harg : ContDiff ℝ k (fun s : ℝ ↦ -s ^ 2 / β) := ((contDiff_id.pow 2).neg).div_const β
  exact contDiffOn_univ.mp ((Real.contDiffOn_ordinaryHypergeometricPfaff a b c).comp
    harg.contDiffOn fun s _ ↦ neg_sq_div_lt_half hβ s)

/-- First-order non-homogeneous ODE in `t` satisfied by `f(t; y) = consLaw5Hypergeom β n σ`:
`σ f_t + 3 σ_t f = 3 (1 + σ² / β)^(2n) σ_t`. -/
theorem consLaw5Hypergeom_ode {β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hβ : 0 < β) (hΩ : IsOpen Ω) (hσ : ContDiffOn ℝ 1 σ Ω) (hp : p ∈ Ω) :
    σ p * partialSnd (consLaw5Hypergeom β n σ) p +
      3 * partialSnd σ p * consLaw5Hypergeom β n σ p =
        3 * (1 + σ p ^ 2 / β) ^ (2 * n) * partialSnd σ p := by
  have hg_hd :=
    hasDerivAt_pfaff_comp_neg_sq_div (3 / 2) (-2 * n) (5 / 2) (fun k ↦ by positivity) hβ (σ p)
  have hsnd : partialSnd (consLaw5Hypergeom β n σ) p =
      (deriv (Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2)) (-σ p ^ 2 / β) *
        (-2 * σ p / β)) * partialSnd σ p := by
    rw [consLaw5Hypergeom_def, ← hg_hd.deriv]
    exact partialSnd_comp_scalar hg_hd.differentiableAt (hσ.differentiableAt_snd hΩ le_rfl hp)
  rw [hsnd, consLaw5Hypergeom_apply]
  have hode := ordinaryHypergeometricPfaff_succ_ode_identity
    (a := 3 / 2) (b := -2 * n) (x := -σ p ^ 2 / β) (by norm_num) (neg_sq_div_lt_half hβ (σ p))
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, show -(-2 * n) = 2 * n by ring,
    show 1 - -σ p ^ 2 / β = 1 + σ p ^ 2 / β by ring] at hode
  linear_combination 3 * partialSnd σ p * hode

private noncomputable def stressPowerTerm (β n s : ℝ) : ℝ := s * (β + s ^ 2) ^ n

private noncomputable def stressPowerDeriv (β n s : ℝ) : ℝ :=
  (β + s ^ 2) ^ n + 2 * n * s ^ 2 * (β + s ^ 2) ^ (n - 1)

private lemma contDiff_stressPowerTerm {β n : ℝ} (hβ : 0 < β) {k : WithTop ℕ∞} :
    ContDiff ℝ k (stressPowerTerm β n) :=
  contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ by positivity)

private lemma hasDerivAt_stressPowerTerm {β n : ℝ} (hβ : 0 < β) (s : ℝ) :
    HasDerivAt (stressPowerTerm β n) (stressPowerDeriv β n s) s := by
  have hbase : HasDerivAt (fun x : ℝ ↦ β + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add β
  have hrpow := (Real.hasDerivAt_rpow_const (x := β + s ^ 2) (p := n)
    (Or.inl (by positivity))).comp s hbase
  exact ((hasDerivAt_id' s).mul hrpow).congr_deriv (by
    dsimp only [Function.comp_def, stressPowerDeriv]; ring)

private noncomputable def consLaw5BaseFlux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
    (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)

private lemma contDiffOn_consLaw5BaseFlux {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hβ : 0 < β) (hΩ : IsOpen Ω) (hσ1 : ContDiffOn ℝ 1 σ Ω) (hu : ContDiffOn ℝ 3 u Ω) :
    ContDiffOn ℝ 1 (consLaw5BaseFlux δ β n σ u) Ω := by
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hut2 : ContDiffOn ℝ 2 (partialSnd u) Ω := hu.partialSnd (n := 2) hΩ
  have hP_cd : ContDiffOn ℝ 1 (fun q ↦ stressPowerTerm β n (σ q)) Ω :=
    (contDiff_stressPowerTerm hβ).comp_contDiffOn hσ1
  have hq_cd : ContDiffOn ℝ 1
      (fun q ↦ partialSnd u q ^ 2 - 2 * u q * partialSnd (partialSnd u) q) Ω :=
    ((hut2.of_le (by norm_num)).pow 2).sub ((contDiffOn_const.mul hu1).mul
      (hut2.partialSnd (n := 1) hΩ))
  have heq : consLaw5BaseFlux δ β n σ u = fun q ↦
      (1 / 2 * δ) * stressPowerTerm β n (σ q) *
        (partialSnd u q ^ 2 - 2 * u q * partialSnd (partialSnd u) q) := by
    ext q; simp only [consLaw5BaseFlux, stressPowerTerm]; ring
  rw [heq]; exact (contDiffOn_const.mul hP_cd).mul hq_cd

private lemma consLaw5_base_divergence_on_sol {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw5Density δ β n σ u) p + partialSnd (consLaw5BaseFlux δ β n σ u) p =
      (1 / δ) * σ p ^ 2 * (β + σ p ^ 2) ^ (2 * n) * partialSnd σ p := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ1, hu2, heq⟩
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hσt : ContDiffOn ℝ 1 (partialSnd σ) Ω := hσ.partialSnd (n := 1) hΩ
  have hut2 : ContDiffOn ℝ 2 (partialSnd u) Ω := hu.partialSnd (n := 2) hΩ
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := hut2.of_le (by norm_num)
  have hutt1 : ContDiffOn ℝ 1 (partialSnd (partialSnd u)) Ω := hut2.partialSnd (n := 1) hΩ
  let P : ℝ × ℝ → ℝ := fun q ↦ stressPowerTerm β n (σ q)
  have hP_cd : ContDiffOn ℝ 1 P Ω := (contDiff_stressPowerTerm hβ).comp_contDiffOn hσ1
  have hP_fst : partialFst P p = stressPowerDeriv β n (σ p) * partialFst σ p := by
    have hd := hasDerivAt_stressPowerTerm (n := n) hβ (σ p)
    rw [← hd.deriv]
    exact partialFst_comp_scalar hd.differentiableAt (hσ1.differentiableAt_fst hΩ le_rfl hp)
  have hP_snd : partialSnd P p = stressPowerDeriv β n (σ p) * partialSnd σ p := by
    have hd := hasDerivAt_stressPowerTerm (n := n) hβ (σ p)
    rw [← hd.deriv]
    exact partialSnd_comp_scalar hd.differentiableAt (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hTy_eq : consLaw5Density δ β n σ u =
      fun q ↦ (P q * u q) * partialSnd σ q - (1 / 6 * δ ^ 2) * partialSnd u q ^ 3 := by
    ext q; simp only [consLaw5Density_apply, P, stressPowerTerm]; ring
  have hTy : partialFst (consLaw5Density δ β n σ u) p =
      (stressPowerDeriv β n (σ p) * partialFst σ p * u p + P p * partialFst u p) * partialSnd σ p +
        P p * u p * partialFst (partialSnd σ) p -
        (1 / 2) * δ ^ 2 * partialSnd u p ^ 2 * partialFst (partialSnd u) p := by
    rw [hTy_eq,
      ((hP_cd.mul hu1).mul hσt).partialFst_sub (contDiffOn_const.mul (hut1.pow 3)) hΩ hp,
      (hP_cd.mul hu1).partialFst_mul hσt hΩ hp, hP_cd.partialFst_mul hu1 hΩ hp, hP_fst,
      partialFst_const_mul_eq, partialFst_pow 3 (hut1.differentiableAt_fst hΩ le_rfl hp)]
    push_cast; ring
  have hR_eq : consLaw5BaseFlux δ β n σ u = fun q ↦
      (1 / 2 * δ) * (P q * (partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q))) := by
    ext q; simp only [consLaw5BaseFlux, P, stressPowerTerm]; ring
  have hquad_cd : ContDiffOn ℝ 1
      (fun q ↦ partialSnd u q ^ 2 - 2 * (u q * partialSnd (partialSnd u) q)) Ω :=
    (hut1.pow 2).sub (contDiffOn_const.mul (hu1.mul hutt1))
  have hR : partialSnd (consLaw5BaseFlux δ β n σ u) p =
      (1 / 2) * δ * (stressPowerDeriv β n (σ p) * partialSnd σ p *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) -
        2 * P p * u p * partialSnd (partialSnd (partialSnd u)) p) := by
    rw [hR_eq, partialSnd_const_mul_eq, hP_cd.partialSnd_mul hquad_cd hΩ hp, hP_snd,
      (hut1.pow 2).partialSnd_sub (contDiffOn_const.mul (hu1.mul hutt1)) hΩ hp,
      partialSnd_pow 2 (hut1.differentiableAt_snd hΩ le_rfl hp),
      partialSnd_const_mul_eq, hu1.partialSnd_mul hutt1 hΩ hp]
    push_cast; ring
  have hσ_ty : partialFst (partialSnd σ) p = δ * partialSnd (partialSnd (partialSnd u)) p := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp,
      partialSnd_congrOn hΩ hp (fun q hq ↦ (heq q hq).1), partialSnd_const_mul_eq]
  have hu_ty : partialFst (partialSnd u) p = (1 / δ) * partialSnd P p := by
    have he2 : Set.EqOn (partialFst u) (fun q ↦ (1 / δ) * P q) Ω := fun q hq ↦ by
      dsimp only [P, stressPowerTerm]; rw [(heq q hq).2]; ring
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu2 hp,
      partialSnd_congrOn hΩ hp he2, partialSnd_const_mul_eq]
  rw [hTy, hR, hσ_ty, hu_ty, hP_snd, (heq p hp).1, (heq p hp).2]
  have hP2 : P p * ((1 / δ) * σ p * (β + σ p ^ 2) ^ n) =
      (1 / δ) * σ p ^ 2 * (β + σ p ^ 2) ^ (2 * n) := by
    dsimp only [P, stressPowerTerm]
    have hrpow : (β + σ p ^ 2) ^ n * (β + σ p ^ 2) ^ n = (β + σ p ^ 2) ^ (2 * n) := by
      rw [← Real.rpow_add (by positivity), ← two_mul]
    linear_combination (1 / δ) * σ p ^ 2 * hrpow
  have hδ_cancel : (1 / 2) * δ ^ 2 * (1 / δ) = (1 / 2) * δ := by field_simp [hδ]
  linear_combination partialSnd σ p * hP2 -
    partialSnd u p ^ 2 * stressPowerDeriv β n (σ p) * partialSnd σ p * hδ_cancel

private lemma hasDerivAt_consLaw5_antideriv {δ β n : ℝ} (hβ : 0 < β) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ -(1 / (3 * δ)) * β ^ (2 * n) * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-x ^ 2 / β))
      (-(1 / δ) * (s ^ 2 * (β + s ^ 2) ^ (2 * n))) s := by
  have hfun : (fun x : ℝ ↦ -(1 / (3 * δ)) * β ^ (2 * n) * x ^ 3 *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-x ^ 2 / β)) =
      fun x ↦ -(1 / δ) * ((1 / 3) * β ^ (2 * n) * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-(2 * n)) (5 / 2) (-x ^ 2 / β)) := by
    ext x
    rw [← one_div_mul_one_div_rev δ 3, show (-2 * n : ℝ) = -(2 * n) by ring]
    ring_nf
  rw [hfun]
  exact (hasDerivAt_sigma_cube_mul_pfaff_three_halves hβ (2 * n) s).const_mul (-(1 / δ))

private lemma partialSnd_flux_hypergeom_term {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hβ : 0 < β) (hΩ : IsOpen Ω) (hσ : ContDiffOn ℝ 1 σ Ω) (hp : p ∈ Ω) :
    partialSnd
      (fun q ↦ -(1 / (3 * δ)) * β ^ (2 * n) * σ q ^ 3 * consLaw5Hypergeom β n σ q) p =
      -(1 / δ) * σ p ^ 2 * (β + σ p ^ 2) ^ (2 * n) * partialSnd σ p := by
  have hK_hd := hasDerivAt_consLaw5_antideriv (δ := δ) (n := n) hβ (σ p)
  have hfun : (fun q ↦ -(1 / (3 * δ)) * β ^ (2 * n) * σ q ^ 3 * consLaw5Hypergeom β n σ q) =
      fun q ↦ (fun x ↦ -(1 / (3 * δ)) * β ^ (2 * n) * x ^ 3 *
        Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-x ^ 2 / β)) (σ q) := by rfl
  rw [hfun, partialSnd_comp_scalar hK_hd.differentiableAt (hσ.differentiableAt_snd hΩ le_rfl hp),
    hK_hd.deriv]
  ring

/-- Conservation Law 5 holds on all `C² × C³` solutions of the constitutive PDE system on any open
planar set `Ω` when `0 < β`. -/
theorem consLaw5_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β n Ω (consLaw5Density δ β n) (consLaw5Flux δ β n) := by
  rw [isConservationLawOn_iff]
  intro σ u hsol hσ hu p hp
  have hσ1 : ContDiffOn ℝ 1 σ Ω := hσ.of_le (by norm_num)
  have hK_cd : ContDiffOn ℝ 1
      (fun q ↦ -(1 / (3 * δ)) * β ^ (2 * n) * σ q ^ 3 * consLaw5Hypergeom β n σ q) Ω :=
    (contDiffOn_const.mul (hσ1.pow 3)).mul ((contDiff_pfaff_neg_sq_div hβ).comp_contDiffOn hσ1)
  have hR_cd := contDiffOn_consLaw5BaseFlux (δ := δ) (n := n) hβ hΩ hσ1 hu
  have hflux_split : consLaw5Flux δ β n σ u = fun q ↦
      (-(1 / (3 * δ)) * β ^ (2 * n) * σ q ^ 3 * consLaw5Hypergeom β n σ q) +
        consLaw5BaseFlux δ β n σ u q := by rfl
  rw [hflux_split, hK_cd.partialSnd_add hR_cd hΩ hp,
    partialSnd_flux_hypergeom_term hβ hΩ hσ1 hp]
  linarith [consLaw5_base_divergence_on_sol hβ hsol hσ hu hp]

/-- Conservation Law 5 is uniform in rank with density rank `3n + 3`, flux rank `4n + 3`, and
total conservation-law rank `4n + 4` under the minimal weights `(1, n)`. -/
theorem consLaw5_rankUniform (n : ℝ) :
    IsConservationLawRankUniform n (n + 1) 1 1 n 2 (3 * n + 3) (4 * n + 3) (4 * n + 4) := by
  rw [rank_flux_conslaw_minimal_iff]; exact ⟨by ring, by ring, by ring⟩

/-! ### 3. Three Flux Derivations of Section 6.4 -/

/-- First flux ansatz
`T^t = -(1 / (3 δ)) β^(2n) σ³ F(y, t) + (1 / 2) δ σ (β + σ²)^n (u_t² - 2 u u_{tt})`. -/
noncomputable def consLaw5FluxForm1 (δ β n : ℝ) (F σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * F p +
    (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)

/-- Function-level definition of `consLaw5FluxForm1`. -/
theorem consLaw5FluxForm1_def (δ β n : ℝ) (F σ u : ℝ × ℝ → ℝ) :
    consLaw5FluxForm1 δ β n F σ u = fun p ↦
      -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * F p +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Pointwise evaluation of `consLaw5FluxForm1`. -/
@[simp] theorem consLaw5FluxForm1_apply (δ β n : ℝ) (F σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5FluxForm1 δ β n F σ u p =
      -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 3 * F p +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Substituting `consLaw5Density` and `consLaw5FluxForm1` into `D_y T^y + D_t T^t` on a `C² × C³`
solution reduces the conservation condition to `σ F_t + 3 σ_t F = 3 (1 + σ² / β)^(2n) σ_t`. -/
theorem consLaw5_divergence_form1 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {F σ u : ℝ × ℝ → ℝ}
    (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hF : ContDiffOn ℝ 1 F Ω) (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw5Density δ β n σ u) p + partialSnd (consLaw5FluxForm1 δ β n F σ u) p =
      -(1 / (3 * δ)) * β ^ (2 * n) * σ p ^ 2 *
        (σ p * partialSnd F p + 3 * partialSnd σ p * F p -
          3 * (1 + σ p ^ 2 / β) ^ (2 * n) * partialSnd σ p) := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ1, -, -⟩
  have h1_cd : ContDiffOn ℝ 1 (fun q ↦ (-(1 / (3 * δ)) * β ^ (2 * n)) * (σ q ^ 3 * F q)) Ω :=
    contDiffOn_const.mul ((hσ1.pow 3).mul hF)
  have hR_cd := contDiffOn_consLaw5BaseFlux (δ := δ) (n := n) hβ hΩ hσ1 hu
  have hsplit : consLaw5FluxForm1 δ β n F σ u = fun q ↦
      (-(1 / (3 * δ)) * β ^ (2 * n)) * (σ q ^ 3 * F q) + consLaw5BaseFlux δ β n σ u q := by
    ext q; simp only [consLaw5FluxForm1_apply, consLaw5BaseFlux]; ring
  rw [hsplit, h1_cd.partialSnd_add hR_cd hΩ hp, partialSnd_const_mul_eq,
    (hσ1.pow 3).partialSnd_mul hF hΩ hp, partialSnd_pow 3 (hσ1.differentiableAt_snd hΩ le_rfl hp)]
  have hbase := consLaw5_base_divergence_on_sol hβ hsol hσ hu hp
  have hrpow : β ^ (2 * n) * (1 + σ p ^ 2 / β) ^ (2 * n) = (β + σ p ^ 2) ^ (2 * n) := by
    rw [show 1 + σ p ^ 2 / β = (β + σ p ^ 2) / β by field_simp [hβ.ne'],
      Real.div_rpow (by positivity) hβ.le (2 * n),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ (2 * n)).ne']
  have h3δ : (1 / (3 * δ)) * 3 = 1 / δ := by field_simp [hδ]
  push_cast
  linear_combination hbase - (1 / δ) * σ p ^ 2 * partialSnd σ p * hrpow +
    β ^ (2 * n) * σ p ^ 2 * (1 + σ p ^ 2 / β) ^ (2 * n) * partialSnd σ p * h3δ

/-- General solution `F(y, t) = consLaw5Hypergeom β n σ (y, t) + c(y) / σ(y, t)³` satisfies
`σ F_t + 3 σ_t F = 3 (1 + σ² / β)^(2n) σ_t` wherever `σ(p) ≠ 0`, and `c = 0` gives `consLaw5Flux`.
-/
theorem consLaw5_form1_general_sol_ode {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    {c : ℝ → ℝ} {p : ℝ × ℝ} (hβ : 0 < β) (hΩ : IsOpen Ω) (hσ : ContDiffOn ℝ 1 σ Ω)
    (hp : p ∈ Ω) (hσp : σ p ≠ 0) :
    let F : ℝ × ℝ → ℝ := fun q ↦ consLaw5Hypergeom β n σ q + c q.1 / σ q ^ 3
    (σ p * partialSnd F p + 3 * partialSnd σ p * F p =
      3 * (1 + σ p ^ 2 / β) ^ (2 * n) * partialSnd σ p) ∧
      consLaw5FluxForm1 δ β n (consLaw5Hypergeom β n σ) σ u p = consLaw5Flux δ β n σ u p := by
  refine ⟨?_, by rfl⟩
  have hσ_diff : DifferentiableAt ℝ (fun t ↦ σ (p.1, t)) p.2 :=
    hσ.differentiableAt_snd hΩ le_rfl hp
  have hf_diff : DifferentiableAt ℝ (fun t ↦ consLaw5Hypergeom β n σ (p.1, t)) p.2 :=
    ((contDiff_pfaff_neg_sq_div hβ).comp_contDiffOn hσ).differentiableAt_snd hΩ le_rfl hp
  have hpow_ne : σ p ^ 3 ≠ 0 := pow_ne_zero 3 hσp
  have hc_diff : DifferentiableAt ℝ (fun t ↦ c p.1 / σ (p.1, t) ^ 3) p.2 :=
    (differentiableAt_const (c p.1)).div (hσ_diff.pow 3) hpow_ne
  rw [partialSnd_add hf_diff hc_diff,
    partialSnd_div (differentiableAt_const (c p.1)) (hσ_diff.pow 3) hpow_ne,
    partialSnd_comp_fst, partialSnd_pow 3 hσ_diff]
  have hode := consLaw5Hypergeom_ode (n := n) hβ hΩ hσ hp
  have hc_cancel : σ p *
      ((0 * σ p ^ 3 - c p.1 * ((3 : ℕ) * σ p ^ (3 - 1) * partialSnd σ p)) / (σ p ^ 3) ^ 2) +
      3 * partialSnd σ p * (c p.1 / σ p ^ 3) = 0 := by push_cast; field_simp [hσp]; ring
  linear_combination hode + hc_cancel

/-- Second flux ansatz `T^t = G(y, t) + (1 / 2) δ σ (β + σ²)^n (u_t² - 2 u u_{tt})`. -/
noncomputable def consLaw5FluxForm2 (δ β n : ℝ) (G σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  G p + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
    (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)

/-- Function-level definition of `consLaw5FluxForm2`. -/
theorem consLaw5FluxForm2_def (δ β n : ℝ) (G σ u : ℝ × ℝ → ℝ) :
    consLaw5FluxForm2 δ β n G σ u = fun p ↦ G p + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Pointwise evaluation of `consLaw5FluxForm2`. -/
@[simp] theorem consLaw5FluxForm2_apply (δ β n : ℝ) (G σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5FluxForm2 δ β n G σ u p = G p + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Substituting `consLaw5Density` and `consLaw5FluxForm2` into `D_y T^y + D_t T^t` on a `C² × C³`
solution yields `G_t + (1 / δ) (β + σ²)^(2n) σ² σ_t`. -/
theorem consLaw5_divergence_form2 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {G σ u : ℝ × ℝ → ℝ}
    (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hG : ContDiffOn ℝ 1 G Ω) (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw5Density δ β n σ u) p + partialSnd (consLaw5FluxForm2 δ β n G σ u) p =
      partialSnd G p + (1 / δ) * (β + σ p ^ 2) ^ (2 * n) * σ p ^ 2 * partialSnd σ p := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, -, hσ1, -, -⟩
  have hR_cd := contDiffOn_consLaw5BaseFlux (δ := δ) (n := n) hβ hΩ hσ1 hu
  have hsplit : consLaw5FluxForm2 δ β n G σ u = fun q ↦ G q + consLaw5BaseFlux δ β n σ u q := by
    rfl
  rw [hsplit, hG.partialSnd_add hR_cd hΩ hp]
  linear_combination consLaw5_base_divergence_on_sol hβ hsol hσ hu hp

/-- The integrated flux term `G = -(1 / (3 δ)) β^(2n) σ³ consLaw5Hypergeom β n σ` satisfies
`G_t + (1 / δ) (β + σ²)^(2n) σ² σ_t = 0` and recovers `consLaw5Flux`. -/
theorem consLaw5_form2_sol_ode {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hβ : 0 < β) (hΩ : IsOpen Ω) (hσ : ContDiffOn ℝ 1 σ Ω) (hp : p ∈ Ω) :
    let G : ℝ × ℝ → ℝ :=
      fun q ↦ -(1 / (3 * δ)) * β ^ (2 * n) * σ q ^ 3 * consLaw5Hypergeom β n σ q
    partialSnd G p + (1 / δ) * (β + σ p ^ 2) ^ (2 * n) * σ p ^ 2 * partialSnd σ p = 0 ∧
      consLaw5FluxForm2 δ β n G σ u p = consLaw5Flux δ β n σ u p := by
  refine ⟨?_, by rfl⟩
  rw [partialSnd_flux_hypergeom_term hβ hΩ hσ hp]; ring

/-- Third flux ansatz `T^t = H(σ) + (1 / 2) δ σ (β + σ²)^n (u_t² - 2 u u_{tt})`. -/
noncomputable def consLaw5FluxForm3 (δ β n : ℝ) (H : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  H (σ p) + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
    (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)

/-- Function-level definition of `consLaw5FluxForm3`. -/
theorem consLaw5FluxForm3_def (δ β n : ℝ) (H : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw5FluxForm3 δ β n H σ u = fun p ↦ H (σ p) + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Pointwise evaluation of `consLaw5FluxForm3`. -/
@[simp] theorem consLaw5FluxForm3_apply (δ β n : ℝ) (H : ℝ → ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5FluxForm3 δ β n H σ u p = H (σ p) + (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ n *
      (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by rfl

/-- Substituting `consLaw5Density` and `consLaw5FluxForm3` into `D_y T^y + D_t T^t` on a `C² × C³`
solution reduces the conservation condition to `(H'(σ) + (1 / δ) (σ (β + σ²)^n)²) σ_t = 0`. -/
theorem consLaw5_divergence_form3 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {H : ℝ → ℝ}
    {σ u : ℝ × ℝ → ℝ} (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hH : ContDiff ℝ 1 H) (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (consLaw5Density δ β n σ u) p + partialSnd (consLaw5FluxForm3 δ β n H σ u) p =
      (deriv H (σ p) + (1 / δ) * (σ p * (β + σ p ^ 2) ^ n) ^ 2) * partialSnd σ p := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, -, hσ1, -, -⟩
  have hdiv := consLaw5_divergence_form2 (G := fun q ↦ H (σ q)) hβ hsol
    (hH.comp_contDiffOn hσ1) hσ hu hp
  have hsnd : partialSnd (fun q ↦ H (σ q)) p = deriv H (σ p) * partialSnd σ p :=
    partialSnd_comp_scalar (hH.differentiable one_ne_zero (σ p))
      (hσ1.differentiableAt_snd hΩ le_rfl hp)
  have hsq : (σ p * (β + σ p ^ 2) ^ n) ^ 2 = σ p ^ 2 * (β + σ p ^ 2) ^ (2 * n) := by
    rw [mul_pow, ← Real.rpow_natCast ((β + σ p ^ 2) ^ n) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ β + σ p ^ 2)]
    congr 1; ring
  have heq : consLaw5FluxForm3 δ β n H σ u = consLaw5FluxForm2 δ β n (fun q ↦ H (σ q)) σ u := by
    rfl
  rw [heq, hdiv, hsnd, hsq]; ring

private lemma eq_of_hasDerivAt_and_zero {f g f' : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (f' x) x) (s : ℝ) :
    f s = g s := by
  have hd : ∀ x : ℝ, HasDerivAt (f - g) 0 x := fun x ↦
    ((hf x).sub (hg x)).congr_deriv (sub_self _)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) s 0
  simp only [Pi.sub_apply, hf0, hg0, sub_self] at hconst
  exact sub_eq_zero.mp hconst

/-- Complete solution characterization for the scalar ODE
`H'(s) = -(1 / δ) (s (β + s²)^n)²` on `ℝ` (`0 < β`). -/
theorem consLaw5_form3_sol_iff {δ β n : ℝ} (hβ : 0 < β) {H : ℝ → ℝ} :
    (Differentiable ℝ H ∧ ∀ s : ℝ, deriv H s = -(1 / δ) * (s * (β + s ^ 2) ^ n) ^ 2) ↔
      ∃ c : ℝ, ∀ s : ℝ, H s =
        -(1 / (3 * δ)) * β ^ (2 * n) * s ^ 3 *
          Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-s ^ 2 / β) + c := by
  let K : ℝ → ℝ := fun s ↦ -(1 / (3 * δ)) * β ^ (2 * n) * s ^ 3 *
    Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-s ^ 2 / β)
  have hK_hd : ∀ s : ℝ, HasDerivAt K (-(1 / δ) * (s * (β + s ^ 2) ^ n) ^ 2) s := fun s ↦ by
    have hsq : (s * (β + s ^ 2) ^ n) ^ 2 = s ^ 2 * (β + s ^ 2) ^ (2 * n) := by
      rw [mul_pow, ← Real.rpow_natCast ((β + s ^ 2) ^ n) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ β + s ^ 2)]
      congr 1; ring
    rw [hsq]; exact hasDerivAt_consLaw5_antideriv hβ s
  constructor
  · rintro ⟨hH_diff, hH_deriv⟩
    refine ⟨H 0, fun s ↦ ?_⟩
    have hH_sub_hd : ∀ x : ℝ,
        HasDerivAt (fun t ↦ H t - H 0) (-(1 / δ) * (x * (β + x ^ 2) ^ n) ^ 2) x := fun x ↦ by
      rw [← hH_deriv x]; exact (hH_diff x).hasDerivAt.sub_const (H 0)
    linarith [eq_of_hasDerivAt_and_zero (sub_self (H 0)) (by simp [K]) hH_sub_hd hK_hd s]
  · rintro ⟨c, hHc⟩
    have hfun : H = fun s ↦ K s + c := funext hHc
    rw [hfun]
    exact ⟨fun s ↦ ((hK_hd s).add_const c).differentiableAt,
      fun s ↦ ((hK_hd s).add_const c).deriv⟩

/-! ### 4. Closed-Form Specializations in Section 6.4 and Non-Degenerate Witness -/

private lemma consLaw5_flux_first_term_eq {δ β n : ℝ} (hβ : 0 < β) {P : ℝ → ℝ} (hP0 : P 0 = 0)
    (hP_hd : ∀ s : ℝ, HasDerivAt P (-(1 / δ) * (s ^ 2 * (β + s ^ 2) ^ (2 * n))) s) (s : ℝ) :
    -(1 / (3 * δ)) * β ^ (2 * n) * s ^ 3 *
      Real.ordinaryHypergeometricPfaff (3 / 2) (-2 * n) (5 / 2) (-s ^ 2 / β) = P s :=
  eq_of_hasDerivAt_and_zero (by simp) hP0 (hasDerivAt_consLaw5_antideriv hβ) hP_hd s

/-- Polynomial specialization of `consLaw5Density` for `n = 1` (rank `6`). -/
theorem consLaw5Density_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β 1 σ u p =
      σ p * u p * (β + σ p ^ 2) * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rw [consLaw5Density_apply, Real.rpow_one]

/-- Polynomial specialization of `consLaw5Flux` for `n = 1` (rank `7`, `0 < β`). -/
theorem consLaw5Flux_n1_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β 1 σ u p =
      -(1 / δ) * ((1 / 3) * β ^ 2 * σ p ^ 3 + (2 / 5) * β * σ p ^ 5 + (1 / 7) * σ p ^ 7) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  have hfirst := consLaw5_flux_first_term_eq (δ := δ) (n := 1) hβ
    (P := fun s ↦ -(1 / δ) * ((1 / 3) * β ^ 2 * s ^ 3 + (2 / 5) * β * s ^ 5 + (1 / 7) * s ^ 7))
    (by ring) (fun s ↦ ((((hasDerivAt_pow 3 s).const_mul ((1 / 3) * β ^ 2)).add
      ((hasDerivAt_pow 5 s).const_mul ((2 / 5) * β))).add
      ((hasDerivAt_pow 7 s).const_mul (1 / 7 : ℝ)) |>.const_mul (-(1 / δ))).congr_deriv (by
        rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring)) (σ p)
  rw [consLaw5Flux_apply, consLaw5Hypergeom_apply, hfirst, Real.rpow_one]

/-- Conservation Law 5 specialized to `n = 1` in explicit polynomial form. -/
theorem consLaw5_n1_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)} (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β 1 Ω
      (fun σ u p ↦
        σ p * u p * (β + σ p ^ 2) * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3)
      (fun σ u p ↦
        -(1 / δ) * ((1 / 3) * β ^ 2 * σ p ^ 3 + (2 / 5) * β * σ p ^ 5 + (1 / 7) * σ p ^ 7) +
          (1 / 2) * δ * σ p * (β + σ p ^ 2) *
            (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by
  simpa only [← consLaw5Density_n1_eq, ← consLaw5Flux_n1_eq δ hβ] using
    consLaw5_isConservationLawOn (δ := δ) (n := 1) hβ hΩ

/-- Polynomial specialization of `consLaw5Density` for `n = 2` (rank `9`). -/
theorem consLaw5Density_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β 2 σ u p =
      σ p * u p * (β + σ p ^ 2) ^ 2 * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rw [consLaw5Density_apply, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Polynomial specialization of `consLaw5Flux` for `n = 2` (rank `11`, `0 < β`). -/
theorem consLaw5Flux_n2_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β 2 σ u p =
      -(1 / δ) * ((1 / 3) * β ^ 4 * σ p ^ 3 + (4 / 5) * β ^ 3 * σ p ^ 5 +
          (6 / 7) * β ^ 2 * σ p ^ 7 + (4 / 9) * β * σ p ^ 9 + (1 / 11) * σ p ^ 11) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ 2 *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  have hfirst := consLaw5_flux_first_term_eq (δ := δ) (n := 2) hβ
    (P := fun s ↦ -(1 / δ) * ((1 / 3) * β ^ 4 * s ^ 3 + (4 / 5) * β ^ 3 * s ^ 5 +
      (6 / 7) * β ^ 2 * s ^ 7 + (4 / 9) * β * s ^ 9 + (1 / 11) * s ^ 11))
    (by ring) (fun s ↦ ((((((hasDerivAt_pow 3 s).const_mul ((1 / 3) * β ^ 4)).add
      ((hasDerivAt_pow 5 s).const_mul ((4 / 5) * β ^ 3))).add
      ((hasDerivAt_pow 7 s).const_mul ((6 / 7) * β ^ 2))).add
      ((hasDerivAt_pow 9 s).const_mul ((4 / 9) * β))).add
      ((hasDerivAt_pow 11 s).const_mul (1 / 11 : ℝ)) |>.const_mul (-(1 / δ))).congr_deriv (by
        rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring)) (σ p)
  rw [consLaw5Flux_apply, consLaw5Hypergeom_apply, hfirst,
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Conservation Law 5 specialized to `n = 2` in explicit polynomial form. -/
theorem consLaw5_n2_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)} (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β 2 Ω
      (fun σ u p ↦
        σ p * u p * (β + σ p ^ 2) ^ 2 * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3)
      (fun σ u p ↦
        -(1 / δ) * ((1 / 3) * β ^ 4 * σ p ^ 3 + (4 / 5) * β ^ 3 * σ p ^ 5 +
            (6 / 7) * β ^ 2 * σ p ^ 7 + (4 / 9) * β * σ p ^ 9 + (1 / 11) * σ p ^ 11) +
          (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ 2 *
            (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by
  simpa only [← consLaw5Density_n2_eq, ← consLaw5Flux_n2_eq δ hβ] using
    consLaw5_isConservationLawOn (δ := δ) (n := 2) hβ hΩ

/-- Polynomial specialization of `consLaw5Density` for `n = 3` (rank `12`). -/
theorem consLaw5Density_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β 3 σ u p =
      σ p * u p * (β + σ p ^ 2) ^ 3 * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rw [consLaw5Density_apply, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

/-- Polynomial specialization of `consLaw5Flux` for `n = 3` (rank `15`, `0 < β`). -/
theorem consLaw5Flux_n3_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β 3 σ u p =
      -(1 / δ) * ((1 / 3) * β ^ 6 * σ p ^ 3 + (6 / 5) * β ^ 5 * σ p ^ 5 +
          (15 / 7) * β ^ 4 * σ p ^ 7 + (20 / 9) * β ^ 3 * σ p ^ 9 +
          (15 / 11) * β ^ 2 * σ p ^ 11 + (6 / 13) * β * σ p ^ 13 + (1 / 15) * σ p ^ 15) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ 3 *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  have hfirst := consLaw5_flux_first_term_eq (δ := δ) (n := 3) hβ
    (P := fun s ↦ -(1 / δ) * ((1 / 3) * β ^ 6 * s ^ 3 + (6 / 5) * β ^ 5 * s ^ 5 +
      (15 / 7) * β ^ 4 * s ^ 7 + (20 / 9) * β ^ 3 * s ^ 9 +
      (15 / 11) * β ^ 2 * s ^ 11 + (6 / 13) * β * s ^ 13 + (1 / 15) * s ^ 15))
    (by ring) (fun s ↦ ((((((((hasDerivAt_pow 3 s).const_mul ((1 / 3) * β ^ 6)).add
      ((hasDerivAt_pow 5 s).const_mul ((6 / 5) * β ^ 5))).add
      ((hasDerivAt_pow 7 s).const_mul ((15 / 7) * β ^ 4))).add
      ((hasDerivAt_pow 9 s).const_mul ((20 / 9) * β ^ 3))).add
      ((hasDerivAt_pow 11 s).const_mul ((15 / 11) * β ^ 2))).add
      ((hasDerivAt_pow 13 s).const_mul ((6 / 13) * β))).add
      ((hasDerivAt_pow 15 s).const_mul (1 / 15 : ℝ)) |>.const_mul (-(1 / δ))).congr_deriv (by
        rw [show (2 : ℝ) * 3 = (6 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring)) (σ p)
  rw [consLaw5Flux_apply, consLaw5Hypergeom_apply, hfirst,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

/-- Conservation Law 5 specialized to `n = 3` in explicit polynomial form. -/
theorem consLaw5_n3_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)} (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β 3 Ω
      (fun σ u p ↦
        σ p * u p * (β + σ p ^ 2) ^ 3 * partialSnd σ p - (1 / 6) * δ ^ 2 * partialSnd u p ^ 3)
      (fun σ u p ↦
        -(1 / δ) * ((1 / 3) * β ^ 6 * σ p ^ 3 + (6 / 5) * β ^ 5 * σ p ^ 5 +
            (15 / 7) * β ^ 4 * σ p ^ 7 + (20 / 9) * β ^ 3 * σ p ^ 9 +
            (15 / 11) * β ^ 2 * σ p ^ 11 + (6 / 13) * β * σ p ^ 13 + (1 / 15) * σ p ^ 15) +
          (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ 3 *
            (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by
  simpa only [← consLaw5Density_n3_eq, ← consLaw5Flux_n3_eq δ hβ] using
    consLaw5_isConservationLawOn (δ := δ) (n := 3) hβ hΩ

/-- Radical specialization of `consLaw5Density` for `n = 1 / 2`. -/
theorem consLaw5Density_half_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β (1 / 2) σ u p =
      σ p * u p * Real.sqrt (β + σ p ^ 2) * partialSnd σ p -
        (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by
  rw [consLaw5Density_apply, ← Real.sqrt_eq_rpow]

/-- Radical specialization of `consLaw5Flux` for `n = 1 / 2` (`0 < β`). -/
theorem consLaw5Flux_half_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β (1 / 2) σ u p =
      -(1 / δ) * ((1 / 3) * β * σ p ^ 3 + (1 / 5) * σ p ^ 5) +
        (1 / 2) * δ * σ p * Real.sqrt (β + σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  have hfirst := consLaw5_flux_first_term_eq (δ := δ) (n := 1 / 2) hβ
    (P := fun s ↦ -(1 / δ) * ((1 / 3) * β * s ^ 3 + (1 / 5) * s ^ 5))
    (by ring) (fun s ↦ (((hasDerivAt_pow 3 s).const_mul ((1 / 3) * β)).add
      ((hasDerivAt_pow 5 s).const_mul (1 / 5 : ℝ)) |>.const_mul (-(1 / δ))).congr_deriv (by
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]; push_cast; ring)) (σ p)
  rw [consLaw5Flux_apply, consLaw5Hypergeom_apply, hfirst, ← Real.sqrt_eq_rpow]

/-- Conservation Law 5 specialized to `n = 1 / 2` in explicit square-root form. -/
theorem consLaw5_half_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β (1 / 2) Ω
      (fun σ u p ↦ σ p * u p * Real.sqrt (β + σ p ^ 2) * partialSnd σ p -
        (1 / 6) * δ ^ 2 * partialSnd u p ^ 3)
      (fun σ u p ↦ -(1 / δ) * ((1 / 3) * β * σ p ^ 3 + (1 / 5) * σ p ^ 5) +
        (1 / 2) * δ * σ p * Real.sqrt (β + σ p ^ 2) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by
  simpa only [← consLaw5Density_half_eq, ← consLaw5Flux_half_eq δ hβ] using
    consLaw5_isConservationLawOn (δ := δ) (n := 1 / 2) hβ hΩ

/-- Fourth-root specialization of `consLaw5Density` for `n = 1 / 4`. -/
theorem consLaw5Density_quarter_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Density δ β (1 / 4) σ u p =
      σ p * u p * (β + σ p ^ 2) ^ (1 / 4 : ℝ) * partialSnd σ p -
        (1 / 6) * δ ^ 2 * partialSnd u p ^ 3 := by rfl

/-- Inverse-hyperbolic-sine and radical specialization of `consLaw5Flux` for `n = 1 / 4` (`0 < β`).
-/
theorem consLaw5Flux_quarter_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β (1 / 4) σ u p =
      (1 / (8 * δ)) * (β ^ 2 * Real.arsinh (σ p / Real.sqrt β) -
          σ p * (β + 2 * σ p ^ 2) * Real.sqrt (β + σ p ^ 2)) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ (1 / 4 : ℝ) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  have hfirst := consLaw5_flux_first_term_eq (δ := δ) (n := 1 / 4) hβ
    (P := fun s ↦ (1 / (8 * δ)) *
      (β ^ 2 * Real.arsinh (s / Real.sqrt β) - s * (β + 2 * s ^ 2) * Real.sqrt (β + s ^ 2)))
    (by simp [Real.arsinh_zero]) (fun s ↦ by
      have hpos : 0 < β + s ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (β + s ^ 2) := Real.sqrt_pos.mpr hpos
      have hlin : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt β) (1 / Real.sqrt β) s := by
        simpa [one_div] using (hasDerivAt_id' s).div_const (Real.sqrt β)
      have hars : HasDerivAt (fun x : ℝ ↦ β ^ 2 * Real.arsinh (x / Real.sqrt β))
          (β ^ 2 / Real.sqrt (β + s ^ 2)) s := by
        refine (hlin.arsinh.const_mul (β ^ 2)).congr_deriv ?_
        have hsq : 1 + (s / Real.sqrt β) ^ 2 = (β + s ^ 2) / β := by
          rw [div_pow, Real.sq_sqrt hβ.le]; field_simp [hβ.ne']
        have hroot : Real.sqrt (1 + (s / Real.sqrt β) ^ 2) * Real.sqrt β =
            Real.sqrt (β + s ^ 2) := by
          rw [hsq, ← Real.sqrt_mul (by positivity) β, div_mul_cancel₀ _ hβ.ne']
        simp only [smul_eq_mul]; rw [one_div, ← mul_inv, hroot, div_eq_mul_inv]
      have hpoly : HasDerivAt (fun x : ℝ ↦ x * (β + 2 * x ^ 2)) (β + 6 * s ^ 2) s := by
        have hq : HasDerivAt (fun x : ℝ ↦ β + 2 * x ^ 2) (4 * s) s :=
          (((hasDerivAt_pow 2 s).const_mul 2).const_add β).congr_deriv (by push_cast; ring)
        exact ((hasDerivAt_id' s).mul hq).congr_deriv (by ring)
      have hrad : HasDerivAt (fun x : ℝ ↦ Real.sqrt (β + x ^ 2))
          (s / Real.sqrt (β + s ^ 2)) s := by
        have hbase : HasDerivAt (fun x : ℝ ↦ β + x ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).const_add β
        exact ((Real.hasDerivAt_sqrt hpos.ne').comp s hbase).congr_deriv
          (by field_simp [hsqrt_pos.ne'])
      refine ((hars.sub (hpoly.mul hrad)).const_mul (1 / (8 * δ))).congr_deriv ?_
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have h8δ : (1 / (8 * δ)) * (-8) = -(1 / δ) := by
        rw [← one_div_mul_one_div_rev δ 8]; ring_nf
      have hnum : β ^ 2 / Real.sqrt (β + s ^ 2) -
          ((β + 6 * s ^ 2) * Real.sqrt (β + s ^ 2) +
            s * (β + 2 * s ^ 2) * (s / Real.sqrt (β + s ^ 2))) =
          (-8) * (s ^ 2 * Real.sqrt (β + s ^ 2)) := by
        field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
      rw [hnum]; linear_combination (s ^ 2 * Real.sqrt (β + s ^ 2)) * h8δ) (σ p)
  rw [consLaw5Flux_apply, consLaw5Hypergeom_apply, hfirst]

/-- Conservation Law 5 specialized to `n = 1 / 4` in inverse-hyperbolic-sine and radical form. -/
theorem consLaw5_quarter_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β (1 / 4) Ω
      (fun σ u p ↦ σ p * u p * (β + σ p ^ 2) ^ (1 / 4 : ℝ) * partialSnd σ p -
        (1 / 6) * δ ^ 2 * partialSnd u p ^ 3)
      (fun σ u p ↦ (1 / (8 * δ)) * (β ^ 2 * Real.arsinh (σ p / Real.sqrt β) -
          σ p * (β + 2 * σ p ^ 2) * Real.sqrt (β + σ p ^ 2)) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ (1 / 4 : ℝ) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by
  simpa only [← consLaw5Density_quarter_eq, ← consLaw5Flux_quarter_eq δ hβ] using
    consLaw5_isConservationLawOn (δ := δ) (n := 1 / 4) hβ hΩ

/-- Upper-parameter symmetry for `n = 1 / 3` (`0 < β`): `consLaw5Hypergeom β (1 / 3) σ p` equals
`Real.ordinaryHypergeometricPfaff (-2 / 3) (3 / 2) (5 / 2) (-σ p ^ 2 / β)`. -/
theorem consLaw5Hypergeom_third_eq {β : ℝ} (hβ : 0 < β) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Hypergeom β (1 / 3) σ p =
      Real.ordinaryHypergeometricPfaff (-2 / 3) (3 / 2) (5 / 2) (-σ p ^ 2 / β) := by
  rw [consLaw5Hypergeom_apply, show (-2 : ℝ) * (1 / 3) = -2 / 3 by norm_num]
  exact Real.ordinaryHypergeometricPfaff_symm (3 / 2) (-2 / 3)
    (fun k ↦ by positivity) (neg_sq_div_lt_half hβ (σ p))

/-- Flux rewrite for `n = 1 / 3` (`0 < β`) swapping upper parameters `(3/2, -2/3)` to `(-2/3, 3/2)`.
-/
theorem consLaw5Flux_third_eq {β : ℝ} (δ : ℝ) (hβ : 0 < β) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw5Flux δ β (1 / 3) σ u p =
      -(1 / (3 * δ)) * β ^ (2 / 3 : ℝ) * σ p ^ 3 *
          Real.ordinaryHypergeometricPfaff (-2 / 3) (3 / 2) (5 / 2) (-σ p ^ 2 / β) +
        (1 / 2) * δ * σ p * (β + σ p ^ 2) ^ (1 / 3 : ℝ) *
          (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p) := by
  rw [consLaw5Flux_apply, consLaw5Hypergeom_third_eq hβ, show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num]

/-- Conservation Law 5 specialized to `n = 1 / 3`. -/
theorem consLaw5_third_isConservationLawOn {δ β : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β) (hΩ : IsOpen Ω) :
    IsConservationLawOn 2 3 δ β (1 / 3) Ω
      (consLaw5Density δ β (1 / 3)) (consLaw5Flux δ β (1 / 3)) :=
  consLaw5_isConservationLawOn hβ hΩ

/-- Explicit non-degenerate witness evaluating Conservation Law 5 on `linearStressSol`: the
conserved density is non-zero at `(0, 1)` and `D_y T^y + D_t T^t = 0` holds globally on `ℝ × ℝ`. -/
theorem consLaw5_linearStress_witness {δ β n C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hβ : 0 < β)
    (hn : n + 1 ≠ 0) :
    let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
    consLaw5Density δ β n σ u (0, 1) = -(1 / 6) * δ ^ 2 ∧
      consLaw5Density δ β n σ u (0, 1) ≠ 0 ∧
      ∀ p : ℝ × ℝ,
        partialFst (consLaw5Density δ β n σ u) p + partialSnd (consLaw5Flux δ β n σ u) p = 0 := by
  dsimp only
  let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
  let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
    (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈
  have hsol : IsConstitutiveSolOn δ β n univ σ u := linearStressSol_isConstitutiveSolOn hδ hβ hn
  have hσ_cd : ContDiff ℝ 2 σ := (contDiff_const.mul contDiff_fst).add contDiff_const
  have hu_cd : ContDiff ℝ 3 u := by
    refine (((contDiff_snd.pow 2).div_const 2).add (contDiff_const.mul ?_)).add contDiff_const
    refine ContDiff.rpow_const_of_ne
      (contDiff_const.add (((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2))
      fun _ ↦ by positivity
  have hσ_t : partialSnd σ (0, 1) = 0 := partialSnd_comp_fst (fun x ↦ δ * x + C₇) (0, 1)
  have hu_t : partialSnd u (0, 1) = 1 := by
    rw [partialSnd_def]; dsimp only [u]
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 1 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
    exact ((ht.add_const _).add_const C₈).deriv
  have hval : consLaw5Density δ β n σ u (0, 1) = -(1 / 6) * δ ^ 2 := by
    rw [consLaw5Density_apply, hσ_t, hu_t]; ring
  refine ⟨hval, ?_, fun p ↦ ?_⟩
  · rw [hval]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
  · exact (isConservationLawOn_iff.mp (consLaw5_isConservationLawOn hβ isOpen_univ))
      σ u hsol hσ_cd.contDiffOn hu_cd.contDiffOn p trivial

end Papers.arxiv_2409_15593
