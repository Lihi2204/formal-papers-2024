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
# MKdV One-Soliton Surfaces, Example 1, and Concrete Witness (Section 6.2)

Formalization of the MKdV one-soliton surfaces, Example 1, and Erratum #10 (lines 431–467) of
Gürses and Pekcan, *Moving null curves and integrability* (`arXiv:2401.12841v1`), together with an
explicit regular moving null-surface witness in `M_3`, under standard Lean axioms.

## Main declarations (all in `namespace Papers.arxiv_2401_12841`)

- **One-soliton & Example 1**: `mkdvOneSolitonKappa`, `hirotaBilinear_mkdvOneSoliton_iff`,
  `mkdv_mkdvOneSoliton_dispersion`, `mkdvRatioPotential_oneSoliton_eq`,
  `mkdvOneSolitonKappa_solves_mkdv`, `mkdvOneSoliton_ABC`, `mkdvOneSoliton_curvatures`,
  `mkdvOneSoliton_dichotomy`, `mkdvExample1_props`, `erratum_sec6_oneSoliton_A_C_misprints`.
- **Concrete witness**: `exists_regular_mkdv_nullSurface_witness`.

## Formalization Notes

- **Erratum #10 (eqs. (438) & (440))**: Eq. (438) omits `^2` on `(1 + e^{2θ₁})` in `A`, and
  eq. (440) omits `e^{2θ₁}` multiplying `(k₁² + 4 α₀(t))` in `C`
  (`erratum_sec6_oneSoliton_A_C_misprints`).
-/

public section

open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_2401_12841

/-! ### 1. One-Soliton Surfaces, Example 1, and Erratum #10 (Lines 431–467) -/

section OneSoliton

/-- Explicit one-soliton MKdV curvature `κ = k₁ e^{θ₁} / (1 + e^{2θ₁})` (eq. (434)), where
`θ₁ = k₁ s + k₁³ t + δ₁`. -/
noncomputable def mkdvOneSolitonKappa (k₁ δ₁ s t : ℝ) : ℝ :=
  k₁ * Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) / (1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁)))

/-- Definitional unfolding of `mkdvOneSolitonKappa`. -/
theorem mkdvOneSolitonKappa_def (k₁ δ₁ : ℝ) :
    mkdvOneSolitonKappa k₁ δ₁ = fun s t ↦ k₁ * Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) /
      (1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁))) := by rfl

/-- Pointwise evaluation of `mkdvOneSolitonKappa`. -/
@[simp, grind =] theorem mkdvOneSolitonKappa_apply (k₁ δ₁ s t : ℝ) :
    mkdvOneSolitonKappa k₁ δ₁ s t = k₁ * Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁) /
      (1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁))) := by rfl

private lemma exp_two_mul (θ : ℝ) : Real.exp (2 * θ) = Real.exp θ ^ 2 := by
  rw [← Real.exp_nat_mul]; norm_num
private lemma exp_four_mul (θ : ℝ) : Real.exp (4 * θ) = Real.exp θ ^ 4 := by
  rw [← Real.exp_nat_mul]; norm_num
private lemma exp_six_mul (θ : ℝ) : Real.exp (6 * θ) = Real.exp θ ^ 6 := by
  rw [← Real.exp_nat_mul]; norm_num
private lemma exp_eight_mul (θ : ℝ) : Real.exp (8 * θ) = Real.exp θ ^ 8 := by
  rw [← Real.exp_nat_mul]; norm_num

/-- **One-soliton Hirota dispersion relation**: For `p = e^{k₁ s + ω₁ t + δ₁}` and `r = 1`,
`D_s²{p·p} + D_s²{1·1} = 0` holds unconditionally, and `(D_s³ - D_t){p·1} = 0` iff `ω₁ = k₁³`. -/
theorem hirotaBilinear_mkdvOneSoliton_iff (k₁ ω₁ δ₁ s t : ℝ) :
    let p := Hirota.mkdvOneSolitonP k₁ ω₁ δ₁
    let r : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    Hirota.hirotaD2 2 0 p p s t + Hirota.hirotaD2 2 0 r r s t = 0 ∧
      (Hirota.hirotaD2 3 0 p r s t = Hirota.hirotaD2 0 1 p r s t ↔ ω₁ = k₁ ^ 3) := by
  intro p r
  have hone : r = fun u v ↦ Real.exp (0 * u + 0 * v + 0) := by ext; simp [r]
  have hp : p = fun u v ↦ Real.exp (k₁ * u + ω₁ * v + δ₁) :=
    funext₂ fun u v ↦ Hirota.mkdvOneSolitonP_apply k₁ ω₁ δ₁ u v
  rw [hp, hone, Hirota.hirotaD2_exp_linear, Hirota.hirotaD2_exp_linear,
    Hirota.hirotaD2_exp_linear, Hirota.hirotaD2_exp_linear]
  refine ⟨by ring, ?_⟩
  simp only [sub_zero, add_zero, pow_zero, mul_one, pow_one]
  constructor
  · intro h
    have h0 : (k₁ ^ 3 - ω₁) * Real.exp (k₁ * s + ω₁ * t + δ₁) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h0).elim (fun h1 ↦ by linarith)
      (fun h2 ↦ absurd h2 (Real.exp_ne_zero _))
  · intro h; subst h; ring

private lemma mkdvRatioPotential_oneSoliton_gen (k₁ ω₁ δ₁ s t : ℝ) :
    Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁) (fun _ _ ↦ 1) s t =
      k₁ * Real.exp (k₁ * s + ω₁ * t + δ₁) / (1 + Real.exp (2 * (k₁ * s + ω₁ * t + δ₁))) := by
  have hd : HasDerivAt (fun y ↦ Hirota.mkdvOneSolitonP k₁ ω₁ δ₁ y t)
      (k₁ * Real.exp (k₁ * s + ω₁ * t + δ₁)) s := by
    simp_rw [Hirota.mkdvOneSolitonP_apply]
    exact ((((hasDerivAt_id' s).const_mul k₁).add_const (ω₁ * t)).add_const δ₁).exp.congr_deriv
      (by ring)
  rw [Hirota.mkdvRatioPotential_apply, Hirota.mkdvOneSolitonP_apply, hd.deriv, deriv_const,
    exp_two_mul]; ring

/-- One-soliton formula (434): `Hirota.mkdvRatioPotential (mkdvOneSolitonP k₁ (k₁³) δ₁) 1 =
mkdvOneSolitonKappa k₁ δ₁`. -/
theorem mkdvRatioPotential_oneSoliton_eq (k₁ δ₁ s t : ℝ) :
    Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) s t =
      mkdvOneSolitonKappa k₁ δ₁ s t :=
  mkdvRatioPotential_oneSoliton_gen k₁ (k₁ ^ 3) δ₁ s t

private lemma hasDerivAt_oneSol_profile (k c b x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (k * y + b) / (1 + Real.exp (k * y + b) ^ 2))
      (c * k * Real.exp (k * x + b) * (1 - Real.exp (k * x + b) ^ 2) /
        (1 + Real.exp (k * x + b) ^ 2) ^ 2) x := by
  set E := Real.exp (k * x + b)
  have hE : HasDerivAt (fun y ↦ Real.exp (k * y + b)) (E * k) x :=
    ((((hasDerivAt_id' x).const_mul k).add_const b).exp).congr_deriv (by ring)
  have hden : 1 + E ^ 2 ≠ 0 := by positivity
  exact ((hE.const_mul c).fun_div ((hasDerivAt_const x 1).fun_add (hE.fun_pow 2))
    hden).congr_deriv (by field_simp [hden]; ring)

private lemma hasDerivAt_oneSol_derivProfile (k c b x : ℝ) :
    HasDerivAt (fun y ↦ c * Real.exp (k * y + b) * (1 - Real.exp (k * y + b) ^ 2) /
        (1 + Real.exp (k * y + b) ^ 2) ^ 2)
      (c * k * Real.exp (k * x + b) *
        (1 - 6 * Real.exp (k * x + b) ^ 2 + Real.exp (k * x + b) ^ 4) /
        (1 + Real.exp (k * x + b) ^ 2) ^ 3) x := by
  set E := Real.exp (k * x + b)
  have hE : HasDerivAt (fun y ↦ Real.exp (k * y + b)) (E * k) x :=
    ((((hasDerivAt_id' x).const_mul k).add_const b).exp).congr_deriv (by ring)
  have hden : (1 + E ^ 2) ^ 2 ≠ 0 := by positivity
  have h1E : 1 + E ^ 2 ≠ 0 := by positivity
  exact (((hE.const_mul c).fun_mul ((hasDerivAt_const x 1).fun_sub (hE.fun_pow 2))).fun_div
    (((hasDerivAt_const x 1).fun_add (hE.fun_pow 2)).fun_pow 2) hden).congr_deriv
    (by field_simp [hden, h1E]; ring)

private lemma oneSoliton_deriv_s_gen (k₁ ω₁ δ₁ s t : ℝ) :
    deriv (fun y ↦ Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁)
        (fun _ _ ↦ 1) y t) s =
      k₁ ^ 2 * Real.exp (k₁ * s + ω₁ * t + δ₁) * (1 - Real.exp (2 * (k₁ * s + ω₁ * t + δ₁))) /
        (1 + Real.exp (2 * (k₁ * s + ω₁ * t + δ₁))) ^ 2 := by
  have heq : (fun y ↦ Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁)
      (fun _ _ ↦ 1) y t) = fun y ↦ k₁ * Real.exp (k₁ * y + (ω₁ * t + δ₁)) /
        (1 + Real.exp (k₁ * y + (ω₁ * t + δ₁)) ^ 2) := by
    funext y; rw [mkdvRatioPotential_oneSoliton_gen, exp_two_mul]; ring_nf
  rw [heq, (hasDerivAt_oneSol_profile k₁ k₁ (ω₁ * t + δ₁) s).deriv, exp_two_mul]; ring_nf

private lemma oneSoliton_deriv_t_gen (k₁ ω₁ δ₁ s t : ℝ) :
    deriv (fun r ↦ Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁)
        (fun _ _ ↦ 1) s r) t =
      k₁ * ω₁ * Real.exp (k₁ * s + ω₁ * t + δ₁) *
        (1 - Real.exp (2 * (k₁ * s + ω₁ * t + δ₁))) /
        (1 + Real.exp (2 * (k₁ * s + ω₁ * t + δ₁))) ^ 2 := by
  have heq : (fun r ↦ Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁)
      (fun _ _ ↦ 1) s r) = fun r ↦ k₁ * Real.exp (ω₁ * r + (k₁ * s + δ₁)) /
        (1 + Real.exp (ω₁ * r + (k₁ * s + δ₁)) ^ 2) := by
    funext r; rw [mkdvRatioPotential_oneSoliton_gen, exp_two_mul]; ring_nf
  rw [heq, (hasDerivAt_oneSol_profile ω₁ k₁ (k₁ * s + δ₁) t).deriv, exp_two_mul]; ring_nf

/-- **One-soliton MKdV PDE dispersion equivalence**: When `k₁ ≠ 0`, `κ` solves the MKdV PDE
everywhere iff `ω₁ = k₁³`. -/
theorem mkdv_mkdvOneSoliton_dispersion {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (ω₁ δ₁ : ℝ) :
    let κ := Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ ω₁ δ₁) (fun _ _ ↦ 1)
    (∀ s t : ℝ, deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
      3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0) ↔ ω₁ = k₁ ^ 3 := by
  intro κ; constructor
  · intro hpde
    let s₀ : ℝ := (1 - δ₁) / k₁
    have hpde0 := hpde s₀ 0
    have hsol0 := Hirota.mkdv_mkdvOneSoliton k₁ δ₁ s₀ 0
    have hs_eq : (fun u ↦ κ u 0) = fun u ↦ Hirota.mkdvRatioPotential
        (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) u 0 := funext fun u ↦ by
      dsimp only [κ]; rw [mkdvRatioPotential_oneSoliton_gen, mkdvRatioPotential_oneSoliton_gen]
      simp
    have hκ0 : κ s₀ 0 = Hirota.mkdvRatioPotential
        (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) s₀ 0 := by
      dsimp only [κ]; rw [mkdvRatioPotential_oneSoliton_gen, mkdvRatioPotential_oneSoliton_gen]
      simp
    have hdt_eq : deriv (fun v ↦ κ s₀ v) 0 - deriv (fun v ↦ Hirota.mkdvRatioPotential
        (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) s₀ v) 0 = 0 := by
      have h2 : iteratedDeriv 3 (fun u ↦ κ u 0) s₀ = iteratedDeriv 3 (fun u ↦
          Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁)
            (fun _ _ ↦ 1) u 0) s₀ := by rw [hs_eq]
      have h3 : deriv (fun u ↦ κ u 0) s₀ = deriv (fun u ↦ Hirota.mkdvRatioPotential
          (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) u 0) s₀ := by rw [hs_eq]
      rw [h2, h3, hκ0] at hpde0; dsimp only at hsol0; linarith
    dsimp only [κ] at hdt_eq
    rw [oneSoliton_deriv_t_gen, oneSoliton_deriv_t_gen,
      show k₁ * s₀ + ω₁ * 0 + δ₁ = 1 by dsimp [s₀]; field_simp [hk₁]; ring,
      show k₁ * s₀ + k₁ ^ 3 * 0 + δ₁ = 1 by dsimp [s₀]; field_simp [hk₁]; ring] at hdt_eq
    have hexp2 : 1 - Real.exp 2 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
    have hden : (1 + Real.exp 2) ^ 2 ≠ 0 := by positivity
    have hnum : k₁ * (ω₁ - k₁ ^ 3) * Real.exp 1 * (1 - Real.exp 2) = 0 := by
      have hmul := congrArg (· * (1 + Real.exp (2 * 1)) ^ 2) hdt_eq
      simp only [mul_one, zero_mul] at hmul; field_simp [hden] at hmul; linear_combination hmul
    simp only [mul_eq_zero, hk₁, false_or, Real.exp_ne_zero, or_false, hexp2] at hnum; linarith
  · intro hω s t; subst hω; have h := Hirota.mkdv_mkdvOneSoliton k₁ δ₁ s t; linarith

/-- The one-soliton curvature `mkdvOneSolitonKappa` solves the `k₀ = -8` MKdV PDE everywhere. -/
theorem mkdvOneSolitonKappa_solves_mkdv (k₁ δ₁ s t : ℝ) :
    let κ := mkdvOneSolitonKappa k₁ δ₁
    deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
      3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0 := by
  intro κ
  have hfun : κ = Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁)
      (fun _ _ ↦ 1) := funext₂ fun u v ↦ (mkdvRatioPotential_oneSoliton_eq k₁ δ₁ u v).symm
  rw [hfun]; have h := Hirota.mkdv_mkdvOneSoliton k₁ δ₁ s t; linarith

private lemma oneSoliton_κs (k₁ δ₁ s t : ℝ) :
    deriv (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y t) s =
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      k₁ ^ 2 * Real.exp θ₁ * (1 - Real.exp (2 * θ₁)) / (1 + Real.exp (2 * θ₁)) ^ 2 := by
  have heq : (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y t) = fun y ↦
      Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) y t :=
    funext fun y ↦ (mkdvRatioPotential_oneSoliton_eq k₁ δ₁ y t).symm
  rw [heq]; exact oneSoliton_deriv_s_gen k₁ (k₁ ^ 3) δ₁ s t

private lemma oneSoliton_κt (k₁ δ₁ s t : ℝ) :
    deriv (fun r ↦ mkdvOneSolitonKappa k₁ δ₁ s r) t =
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      k₁ ^ 4 * Real.exp θ₁ * (1 - Real.exp (2 * θ₁)) / (1 + Real.exp (2 * θ₁)) ^ 2 := by
  have heq : (fun r ↦ mkdvOneSolitonKappa k₁ δ₁ s r) = fun r ↦
      Hirota.mkdvRatioPotential (Hirota.mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ 1) s r :=
    funext fun r ↦ (mkdvRatioPotential_oneSoliton_eq k₁ δ₁ s r).symm
  rw [heq]; convert oneSoliton_deriv_t_gen k₁ (k₁ ^ 3) δ₁ s t using 3; ring

private lemma oneSoliton_κss (k₁ δ₁ s t : ℝ) :
    iteratedDeriv 2 (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y t) s =
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      k₁ ^ 3 * Real.exp θ₁ * (1 - 6 * Real.exp (2 * θ₁) + Real.exp (4 * θ₁)) /
        (1 + Real.exp (2 * θ₁)) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y t) =
      fun y ↦ k₁ ^ 2 * Real.exp (k₁ * y + (k₁ ^ 3 * t + δ₁)) *
        (1 - Real.exp (k₁ * y + (k₁ ^ 3 * t + δ₁)) ^ 2) /
        (1 + Real.exp (k₁ * y + (k₁ ^ 3 * t + δ₁)) ^ 2) ^ 2 := by
    funext y; rw [oneSoliton_κs]; dsimp only; rw [exp_two_mul]; ring_nf
  rw [heq, (hasDerivAt_oneSol_derivProfile k₁ (k₁ ^ 2) (k₁ ^ 3 * t + δ₁) s).deriv]
  dsimp only; rw [exp_two_mul, exp_four_mul]; ring_nf

private lemma oneSoliton_κst (k₁ δ₁ s t : ℝ) :
    deriv (fun r ↦ deriv (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y r) s) t =
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      k₁ ^ 5 * Real.exp θ₁ * (1 - 6 * Real.exp (2 * θ₁) + Real.exp (4 * θ₁)) /
        (1 + Real.exp (2 * θ₁)) ^ 3 := by
  have heq : (fun r ↦ deriv (fun y ↦ mkdvOneSolitonKappa k₁ δ₁ y r) s) =
      fun r ↦ k₁ ^ 2 * Real.exp (k₁ ^ 3 * r + (k₁ * s + δ₁)) *
        (1 - Real.exp (k₁ ^ 3 * r + (k₁ * s + δ₁)) ^ 2) /
        (1 + Real.exp (k₁ ^ 3 * r + (k₁ * s + δ₁)) ^ 2) ^ 2 := by
    funext r; rw [oneSoliton_κs]; dsimp only; rw [exp_two_mul]; ring_nf
  rw [heq, (hasDerivAt_oneSol_derivProfile (k₁ ^ 3) (k₁ ^ 2) (k₁ * s + δ₁) t).deriv]
  dsimp only; rw [exp_two_mul, exp_four_mul]; ring_nf

/-- Repaired one-soliton moving-surface coefficients `A, B, C` (eqs. (438)–(440)). -/
theorem mkdvOneSoliton_ABC (k₁ δ₁ : ℝ) (α₀ : ℝ → ℝ) (s t : ℝ) :
    let κ := mkdvOneSolitonKappa k₁ δ₁
    let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
    (-8 : ℝ) * (-κ s t ^ 2 / 2 + α₀ t) =
        4 * k₁ ^ 2 * Real.exp (2 * θ₁) / (1 + Real.exp (2 * θ₁)) ^ 2 - 8 * α₀ t ∧
      deriv (fun y ↦ κ y t) s =
        k₁ ^ 2 * Real.exp θ₁ * (1 - Real.exp (2 * θ₁)) / (1 + Real.exp (2 * θ₁)) ^ 2 ∧
      κ s t ^ 2 / 2 + α₀ t =
        ((k₁ ^ 2 + 4 * α₀ t) * Real.exp (2 * θ₁) + 2 * α₀ t * (1 + Real.exp (4 * θ₁))) /
          (2 * (1 + Real.exp (2 * θ₁)) ^ 2) := by
  intro κ θ₁
  have h1E : 1 + Real.exp θ₁ ^ 2 ≠ 0 := by positivity
  refine ⟨?_, oneSoliton_κs k₁ δ₁ s t, ?_⟩
  · dsimp [κ, mkdvOneSolitonKappa, θ₁]; rw [exp_two_mul]; field_simp [h1E]; ring
  · dsimp [κ, mkdvOneSolitonKappa, θ₁]; rw [exp_two_mul, exp_four_mul]; field_simp [h1E]; ring

private lemma oneSoliton_denom_eq (k₁ δ₁ : ℝ) (α₀ : ℝ → ℝ) (s t : ℝ) :
    let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
    mkdvOneSolitonKappa k₁ δ₁ s t ^ 2 + 2 * α₀ t =
      ((k₁ ^ 2 + 4 * α₀ t) * Real.exp (2 * θ₁) + 2 * α₀ t * (1 + Real.exp (4 * θ₁))) /
        (1 + Real.exp (2 * θ₁)) ^ 2 := by
  have hden : 1 + Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁)) ≠ 0 := by positivity
  rw [show mkdvOneSolitonKappa k₁ δ₁ s t ^ 2 + 2 * α₀ t =
      2 * (mkdvOneSolitonKappa k₁ δ₁ s t ^ 2 / 2 + α₀ t) by ring,
    (mkdvOneSoliton_ABC k₁ δ₁ α₀ s t).2.2]
  dsimp only; field_simp [hden]

/-- **One-soliton mean and Gauss curvature formulas (eqs. (444)–(445))** when the common
denominator `((k₁² + 4 α₀(t)) e^{2θ₁} + 2 α₀(t) (1 + e^{4θ₁})) ≠ 0`. -/
theorem mkdvOneSoliton_curvatures (ε k₁ δ₁ : ℝ) (α₀ : ℝ → ℝ) {s t : ℝ}
    (hP : let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      (k₁ ^ 2 + 4 * α₀ t) * Real.exp (2 * θ₁) + 2 * α₀ t * (1 + Real.exp (4 * θ₁)) ≠ 0) :
    let κ := mkdvOneSolitonKappa k₁ δ₁
    let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
    let P := (k₁ ^ 2 + 4 * α₀ t) * Real.exp (2 * θ₁) + 2 * α₀ t * (1 + Real.exp (4 * θ₁))
    mkdvMeanCurvature ε (-8) κ α₀ s t =
        4 * ε * k₁ * α₀ t * (k₁ ^ 2 + 8 * α₀ t) * Real.exp θ₁ *
          (1 + Real.exp (2 * θ₁)) ^ 3 / P ^ 2 ∧
      mkdvGaussCurvature (-8) κ α₀ s t =
        8 * k₁ ^ 3 * Real.exp (2 * θ₁) * deriv α₀ t *
          (1 + 2 * Real.exp (2 * θ₁) - 2 * Real.exp (6 * θ₁) - Real.exp (8 * θ₁)) / P ^ 3 := by
  intro κ θ₁ P
  set E := Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁)
  have h1E : 1 + E ^ 2 ≠ 0 := by positivity
  have hκ : κ s t = k₁ * E / (1 + E ^ 2) := by
    dsimp [κ]; rw [mkdvOneSolitonKappa_apply, exp_two_mul]
  have hκs : deriv (fun y ↦ κ y t) s = k₁ ^ 2 * E * (1 - E ^ 2) / (1 + E ^ 2) ^ 2 := by
    dsimp [κ]; rw [oneSoliton_κs]; dsimp only; rw [exp_two_mul]
  have hκss : iteratedDeriv 2 (fun y ↦ κ y t) s =
      k₁ ^ 3 * E * (1 - 6 * E ^ 2 + E ^ 4) / (1 + E ^ 2) ^ 3 := by
    dsimp [κ]; rw [oneSoliton_κss]; dsimp only; rw [exp_two_mul, exp_four_mul]
  have hκt : deriv (fun r ↦ κ s r) t = k₁ ^ 2 * deriv (fun y ↦ κ y t) s := by
    dsimp [κ]; rw [oneSoliton_κt, hκs]; dsimp only; rw [exp_two_mul]; ring
  have hκst : deriv (fun r ↦ deriv (fun y ↦ κ y r) s) t =
      k₁ ^ 2 * iteratedDeriv 2 (fun y ↦ κ y t) s := by
    dsimp [κ]; rw [oneSoliton_κst, hκss]; dsimp only; rw [exp_two_mul, exp_four_mul]; ring
  have hid1 : iteratedDeriv 2 (fun y ↦ κ y t) s + 8 * κ s t ^ 3 = k₁ ^ 2 * κ s t := by
    rw [hκ, hκss]; field_simp [h1E]; ring
  have hid2 : κ s t * iteratedDeriv 2 (fun y ↦ κ y t) s -
      deriv (fun y ↦ κ y t) s ^ 2 + 4 * κ s t ^ 4 = 0 := by
    rw [hκ, hκs, hκss]; field_simp [h1E]; ring
  have hD_eq : κ s t ^ 2 + 2 * α₀ t = P / (1 + E ^ 2) ^ 2 := by
    dsimp [κ, P, θ₁]; rw [oneSoliton_denom_eq, exp_two_mul, exp_four_mul]
  have hP' : P ≠ 0 := hP
  refine ⟨?_, ?_⟩
  · rw [mkdvMeanCurvature_apply]
    have hnum : 2 * iteratedDeriv 2 (fun y ↦ κ y t) s * (κ s t ^ 2 + 2 * α₀ t) -
          2 * κ s t * deriv (fun y ↦ κ y t) s ^ 2 -
          (-8 : ℝ) * κ s t * (κ s t ^ 2 + 2 * α₀ t) ^ 2 =
        4 * α₀ t * (k₁ ^ 2 + 8 * α₀ t) * κ s t := by
      linear_combination 2 * κ s t * hid2 + 4 * α₀ t * hid1
    rw [hnum, hD_eq, hκ]; dsimp only [θ₁]; rw [exp_two_mul]
    dsimp only [E]; field_simp [hP', h1E]
  · rw [mkdvGaussCurvature_apply, hκt, hκst]
    have hnum : (κ s t ^ 2 + 2 * α₀ t) * iteratedDeriv 2 (fun y ↦ κ y t) s ^ 2 -
          2 * κ s t * deriv (fun y ↦ κ y t) s ^ 2 * iteratedDeriv 2 (fun y ↦ κ y t) s -
          (-8 : ℝ) * κ s t ^ 3 * (κ s t ^ 2 + 2 * α₀ t) *
            iteratedDeriv 2 (fun y ↦ κ y t) s -
          κ s t * (κ s t ^ 2 + 2 * α₀ t) * (k₁ ^ 2 * iteratedDeriv 2 (fun y ↦ κ y t) s) +
          2 * (-8 : ℝ) * κ s t ^ 4 * deriv (fun y ↦ κ y t) s ^ 2 +
          2 * κ s t ^ 2 * deriv (fun y ↦ κ y t) s * (k₁ ^ 2 * deriv (fun y ↦ κ y t) s) +
          2 * κ s t * deriv (fun y ↦ κ y t) s * deriv α₀ t =
        2 * κ s t * deriv (fun y ↦ κ y t) s * deriv α₀ t := by
      linear_combination ((κ s t ^ 2 + 2 * α₀ t) * iteratedDeriv 2 (fun y ↦ κ y t) s -
        2 * κ s t * deriv (fun y ↦ κ y t) s ^ 2) * hid1
    rw [hnum, hD_eq, hκ, hκs]; dsimp only [θ₁]
    rw [exp_two_mul, exp_six_mul, exp_eight_mul]; dsimp only [E]; field_simp [hP', h1E]; ring

/-- **One-soliton curvature dichotomy (line 447)**:
`α₀ = 0 ⟹ H = K = 0`; `α₀ = c ≠ 0 ⟹ K = 0` wherever `κ² + 2 c ≠ 0` and `H ≠ 0` for
`ε² = 1, k₁ ≠ 0, k₁² + 8 c ≠ 0`; at `k₁² + 8 c = 0`, `κ² + 2 c = 0 ↔ θ₁ = 0` and `H = 0` away
from it. -/
theorem mkdvOneSoliton_dichotomy (ε k₁ δ₁ : ℝ) :
    (k₁ ≠ 0 → ∀ s t : ℝ,
      0 < mkdvOneSolitonKappa k₁ δ₁ s t ^ 2 / 2 + (fun _ ↦ (0 : ℝ)) t ∧
      mkdvMeanCurvature ε (-8) (mkdvOneSolitonKappa k₁ δ₁) (fun _ ↦ 0) s t = 0 ∧
      mkdvGaussCurvature (-8) (mkdvOneSolitonKappa k₁ δ₁) (fun _ ↦ 0) s t = 0) ∧
    (∀ c s t : ℝ,
      let κ := mkdvOneSolitonKappa k₁ δ₁
      let θ₁ := k₁ * s + k₁ ^ 3 * t + δ₁
      (0 < c → 0 < κ s t ^ 2 + 2 * c) ∧
      (κ s t ^ 2 + 2 * c ≠ 0 → mkdvGaussCurvature (-8) κ (fun _ ↦ c) s t = 0) ∧
      (κ s t ^ 2 + 2 * c ≠ 0 → ε ^ 2 = 1 → c ≠ 0 → k₁ ≠ 0 → k₁ ^ 2 + 8 * c ≠ 0 →
        mkdvMeanCurvature ε (-8) κ (fun _ ↦ c) s t ≠ 0) ∧
      (k₁ ≠ 0 → k₁ ^ 2 + 8 * c = 0 →
        ((κ s t ^ 2 + 2 * c = 0 ↔ θ₁ = 0) ∧
          (κ s t ^ 2 + 2 * c ≠ 0 → mkdvMeanCurvature ε (-8) κ (fun _ ↦ c) s t = 0)))) := by
  refine ⟨?_, ?_⟩
  · intro hk₁ s t
    have hκ0 : mkdvOneSolitonKappa k₁ δ₁ s t ≠ 0 := by
      rw [mkdvOneSolitonKappa_apply]
      exact div_ne_zero (mul_ne_zero hk₁ (Real.exp_ne_zero _)) (by positivity)
    have hP0 : (k₁ ^ 2 + 4 * (0 : ℝ)) * Real.exp (2 * (k₁ * s + k₁ ^ 3 * t + δ₁)) +
        2 * (0 : ℝ) * (1 + Real.exp (4 * (k₁ * s + k₁ ^ 3 * t + δ₁))) ≠ 0 := by
      simp only [mul_zero, add_zero, zero_mul]
      exact mul_ne_zero (pow_ne_zero 2 hk₁) (Real.exp_ne_zero _)
    have ⟨hH, hK⟩ := mkdvOneSoliton_curvatures ε k₁ δ₁ (fun _ ↦ 0) hP0
    simp only [mul_zero, zero_mul, zero_div, deriv_const] at hH hK
    exact ⟨by positivity, hH, hK⟩
  · intro c s t κ θ₁
    have h1E : 1 + Real.exp (2 * θ₁) ≠ 0 := by positivity
    have hP_iff : κ s t ^ 2 + 2 * c ≠ 0 ↔
        (k₁ ^ 2 + 4 * c) * Real.exp (2 * θ₁) + 2 * c * (1 + Real.exp (4 * θ₁)) ≠ 0 := by
      rw [oneSoliton_denom_eq k₁ δ₁ (fun _ ↦ c) s t]
      exact div_ne_zero_iff.trans (and_iff_left (pow_ne_zero 2 h1E))
    refine ⟨fun hc ↦ by positivity, fun hD ↦ ?_, fun hD hε hc hk₁ hk8 ↦ ?_, fun hk₁ hk8 ↦ ?_⟩
    · have ⟨_, hK⟩ := mkdvOneSoliton_curvatures ε k₁ δ₁ (fun _ ↦ c) (hP_iff.mp hD)
      rw [hK, deriv_const]; simp
    · have hP := hP_iff.mp hD
      have ⟨hH, _⟩ := mkdvOneSoliton_curvatures ε k₁ δ₁ (fun _ ↦ c) hP
      have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε; norm_num at hε
      have hpos : (0 : ℝ) < (1 + Real.exp (2 * θ₁)) ^ 3 := by positivity
      rw [hH]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hε0) hk₁) hc) hk8) (Real.exp_ne_zero _)) hpos.ne')
        (pow_ne_zero 2 hP)
    · have hc_val : c = -k₁ ^ 2 / 8 := by linarith
      have hden_fac : κ s t ^ 2 + 2 * c =
          -(k₁ ^ 2 / 4) * (1 - Real.exp (2 * θ₁)) ^ 2 / (1 + Real.exp (2 * θ₁)) ^ 2 := by
        rw [oneSoliton_denom_eq k₁ δ₁ (fun _ ↦ c) s t, hc_val, exp_two_mul, exp_four_mul]
        field_simp [h1E]; ring
      refine ⟨?_, fun hD ↦ ?_⟩
      · rw [hden_fac]
        have hk4 : -(k₁ ^ 2 / 4) ≠ 0 := fun h ↦ hk₁ (by nlinarith)
        constructor
        · intro h0
          have hnum := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 h1E)
          have hsq := (mul_eq_zero.mp hnum).resolve_left hk4
          have hexp : Real.exp (2 * θ₁) = 1 := by linarith [sq_eq_zero_iff.mp hsq]
          linarith [Real.exp_injective (hexp.trans Real.exp_zero.symm)]
        · intro hθ; rw [hθ]; simp
      · have ⟨hH, _⟩ := mkdvOneSoliton_curvatures ε k₁ δ₁ (fun _ ↦ c) (hP_iff.mp hD)
        rw [hH, hk8]; simp

/-- **Example 1 (eq. (451), lines 449–467)**: With `α₀ = 1, ε = 1, k₁ = 3/2, δ₁ = 0`, `K = 0`,
exact formula (451) holds for `H`, the denominator and `H` are strictly positive everywhere on
`ℝ²`, and `H` is globally `ContDiff ℝ ⊤`. -/
theorem mkdvExample1_props :
    let α₀ : ℝ → ℝ := fun _ ↦ 1
    let κ := mkdvOneSolitonKappa (3 / 2) 0
    (∀ s t : ℝ,
      0 < (25 / 4 : ℝ) * Real.exp (3 * s + (27 / 4) * t) + 2 +
        2 * Real.exp (6 * s + (27 / 2) * t) ∧
      0 < κ s t ^ 2 / 2 + α₀ t ∧
      mkdvGaussCurvature (-8) κ α₀ s t = 0 ∧
      mkdvMeanCurvature 1 (-8) κ α₀ s t =
        (123 / 2 : ℝ) * (Real.exp ((3 / 2) * s + (27 / 8) * t) *
          (1 + Real.exp (3 * s + (27 / 4) * t)) ^ 3) /
          ((25 / 4 : ℝ) * Real.exp (3 * s + (27 / 4) * t) + 2 +
            2 * Real.exp (6 * s + (27 / 2) * t)) ^ 2 ∧
      0 < mkdvMeanCurvature 1 (-8) κ α₀ s t) ∧
    ContDiff ℝ ⊤ (Function.uncurry (mkdvMeanCurvature 1 (-8) κ α₀)) := by
  intro α₀ κ
  refine ⟨fun s t ↦ ?_, ?_⟩
  · have hP0 : ((3 / 2 : ℝ) ^ 2 + 4 * α₀ t) * Real.exp (2 * ((3 / 2) * s + (3 / 2) ^ 3 * t + 0)) +
        2 * α₀ t * (1 + Real.exp (4 * ((3 / 2) * s + (3 / 2) ^ 3 * t + 0))) ≠ 0 := by
      dsimp [α₀]; positivity
    have ⟨hH, hK⟩ := mkdvOneSoliton_curvatures 1 (3 / 2) 0 α₀ hP0
    have he1 : 2 * ((3 / 2 : ℝ) * s + (3 / 2) ^ 3 * t + 0) = 3 * s + (27 / 4) * t := by ring
    have he2 : 4 * ((3 / 2 : ℝ) * s + (3 / 2) ^ 3 * t + 0) = 6 * s + (27 / 2) * t := by ring
    have he3 : (3 / 2 : ℝ) * s + (3 / 2) ^ 3 * t + 0 = (3 / 2) * s + (27 / 8) * t := by ring
    have hH_eq : mkdvMeanCurvature 1 (-8) κ α₀ s t =
        (123 / 2 : ℝ) * (Real.exp ((3 / 2) * s + (27 / 8) * t) *
          (1 + Real.exp (3 * s + (27 / 4) * t)) ^ 3) /
          ((25 / 4 : ℝ) * Real.exp (3 * s + (27 / 4) * t) + 2 +
            2 * Real.exp (6 * s + (27 / 2) * t)) ^ 2 := by
      rw [hH, he1, he2, he3]; dsimp [α₀]; ring_nf
    exact ⟨by positivity, by dsimp [α₀]; positivity, by rw [hK]; simp [α₀], hH_eq,
      by rw [hH_eq]; positivity⟩
  · have hκ_cd : ContDiff ℝ ⊤ (Function.uncurry κ) := by
      change ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ (3 / 2 : ℝ) * Real.exp ((3 / 2) * q.1 +
        (3 / 2) ^ 3 * q.2 + 0) / (1 + Real.exp (2 * ((3 / 2) * q.1 + (3 / 2) ^ 3 * q.2 + 0))))
      exact ContDiff.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
    exact (mkdvCurvatures_contDiff hκ_cd contDiff_const fun _ _ ↦ by dsimp [α₀]; positivity).1

/-- **Erratum #10 (Sec. 6.2, eqs. (438) & (440))**: On Example 1 parameters
(`k₁ = 3/2, α₀ = 1, δ₁ = 0`), eq. (438) omits `^2` on `(1 + e^{2θ₁})` in `A`
(refuted at `(0, 0)`: `-23/4 ≠ -7/2`), and eq. (440) omits `e^{2θ₁}` multiplying `(k₁² + 4 α₀(t))`
in `C` (refuted at `(1, 0)`, since `e³ > 1`). -/
theorem erratum_sec6_oneSoliton_A_C_misprints :
    let α₀ : ℝ → ℝ := fun _ ↦ 1
    let k₁ : ℝ := 3 / 2
    let θ₁ : ℝ → ℝ → ℝ := fun s t ↦ k₁ * s + k₁ ^ 3 * t + 0
    let κ := mkdvOneSolitonKappa k₁ 0
    let A_true := (-8 : ℝ) * (-κ 0 0 ^ 2 / 2 + α₀ 0)
    let A_misprint := 4 * k₁ ^ 2 * Real.exp (2 * θ₁ 0 0) / (1 + Real.exp (2 * θ₁ 0 0)) -
      8 * α₀ 0
    let C_true := κ 1 0 ^ 2 / 2 + α₀ 0
    let C_misprint := ((k₁ ^ 2 + 4 * α₀ 0) + 2 * α₀ 0 * (1 + Real.exp (4 * θ₁ 1 0))) /
      (2 * (1 + Real.exp (2 * θ₁ 1 0)) ^ 2)
    A_true = -23 / 4 ∧ A_misprint = -7 / 2 ∧ A_true ≠ A_misprint ∧ C_true ≠ C_misprint := by
  intro α₀ k₁ θ₁ κ A_true A_misprint C_true C_misprint
  have hABC0 := mkdvOneSoliton_ABC k₁ 0 α₀ 0 0
  have hABC1 := mkdvOneSoliton_ABC k₁ 0 α₀ 1 0
  have hA_true : A_true = -23 / 4 := by
    dsimp [A_true]; rw [hABC0.1]; simp [α₀, k₁]; norm_num
  have hA_mis : A_misprint = -7 / 2 := by
    dsimp [A_misprint, θ₁, α₀, k₁]; simp; norm_num
  refine ⟨hA_true, hA_mis, by rw [hA_true, hA_mis]; norm_num, fun heq ↦ ?_⟩
  dsimp only [C_true, C_misprint] at heq; rw [hABC1.2.2] at heq
  have hden : 2 * (1 + Real.exp (2 * θ₁ 1 0)) ^ 2 ≠ 0 := by positivity
  have hdiff : (k₁ ^ 2 + 4 * α₀ 0) * (Real.exp (2 * θ₁ 1 0) - 1) = 0 := by
    linear_combination mul_right_cancel₀ hden ((div_eq_div_iff hden hden).mp heq)
  have hexp : 1 < Real.exp (2 * θ₁ 1 0) :=
    Real.one_lt_exp_iff.mpr (by dsimp [θ₁, k₁]; norm_num)
  rcases mul_eq_zero.mp hdiff with h | h <;> [norm_num [k₁, α₀] at h; linarith]

end OneSoliton

private lemma contDiff_deriv_s_uncurry {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f y q.2) q.1) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f y q.2) q.1) =
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (1, 0) := by
    funext q
    have h : HasDerivAt (fun y ↦ f y q.2) (fderiv ℝ (Function.uncurry f) q (1, 0)) q.1 := by
      change HasDerivAt (Function.uncurry f ∘ fun y ↦ (y, q.2)) _ q.1
      exact ((hf.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact h.deriv
  rw [heq]; exact (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const

private lemma diffAt_s_of_contDiff {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ⊤ (Function.uncurry f))
    (s t : ℝ) : DifferentiableAt ℝ (fun y ↦ f y t) s := by
  change DifferentiableAt ℝ (Function.uncurry f ∘ fun y ↦ (y, t)) s
  exact ((hf.differentiable (by simp)) (s, t)).comp s
    (differentiableAt_id.prodMk (differentiableAt_const t))

private lemma diffAt_t_of_contDiff {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ⊤ (Function.uncurry f))
    (s t : ℝ) : DifferentiableAt ℝ (fun r ↦ f s r) t := by
  change DifferentiableAt ℝ (Function.uncurry f ∘ fun r ↦ (s, r)) t
  exact ((hf.differentiable (by simp)) (s, t)).comp t
    ((differentiableAt_const s).prodMk differentiableAt_id)


/-! ### 2. Concrete Regular `IsMovingNullSurfaceAt` Witness Solving MKdV -/

section Witness

private lemma antiDiagContBilin3_isSymm :
    (PseudoEuclidean.antiDiagContBilin 3).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simpa [PseudoEuclidean.antiDiagContBilin_toBilinForm] using
      (PseudoEuclidean.isSymm_antiDiagBilin 3).eq u v⟩

private noncomputable def c4 (u : ℝ) : ℝ := (1 - 6 * u ^ 2 + u ^ 4) / (1 + u ^ 2) ^ 2
private noncomputable def s4 (u : ℝ) : ℝ := 4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2

private lemma c4_sq_add_s4_sq (u : ℝ) : c4 u ^ 2 + s4 u ^ 2 = 1 := by
  have h : 1 + u ^ 2 ≠ 0 := by positivity
  dsimp [c4, s4]; field_simp [h]; ring

private lemma hasDerivAt_c4_s4 (k₁ s t : ℝ) :
    let u := Real.exp (k₁ * s + k₁ ^ 3 * t)
    let κ := mkdvOneSolitonKappa k₁ 0 s t
    HasDerivAt (fun y ↦ c4 (Real.exp (k₁ * y + k₁ ^ 3 * t))) (-4 * κ * s4 u) s ∧
    HasDerivAt (fun y ↦ s4 (Real.exp (k₁ * y + k₁ ^ 3 * t))) (4 * κ * c4 u) s := by
  intro u κ
  have h1 : 1 + u ^ 2 ≠ 0 := by positivity
  have hκ : κ = k₁ * u / (1 + u ^ 2) := by
    dsimp [κ, mkdvOneSolitonKappa]; rw [exp_two_mul]; simp [u]
  have hu : HasDerivAt (fun y ↦ Real.exp (k₁ * y + k₁ ^ 3 * t)) (u * k₁) s :=
    ((((hasDerivAt_id' s).const_mul k₁).add_const (k₁ ^ 3 * t)).exp).congr_deriv (by ring)
  have hden := ((hasDerivAt_const s 1).fun_add (hu.fun_pow 2)).fun_pow 2
  refine ⟨?_, ?_⟩
  · have hnum := ((hasDerivAt_const s 1).fun_sub ((hu.fun_pow 2).const_mul 6)).fun_add
      (hu.fun_pow 4)
    exact (hnum.fun_div hden (pow_ne_zero 2 h1)).congr_deriv
      (by rw [hκ]; dsimp [s4]; simp only [u]; field_simp [h1]; ring)
  · have hnum := (hu.const_mul 4).fun_mul ((hasDerivAt_const s 1).fun_sub (hu.fun_pow 2))
    exact (hnum.fun_div hden (pow_ne_zero 2 h1)).congr_deriv
      (by rw [hκ]; dsimp [c4]; simp only [u]; field_simp [h1]; ring)

private lemma hasDerivAt_inv1pExpSq (a b r : ℝ) :
    let E := Real.exp (a * r + b)
    HasDerivAt (fun y ↦ 4 / (1 + Real.exp (a * y + b) ^ 2))
      (-(8 * a * E ^ 2) / (1 + E ^ 2) ^ 2) r := by
  intro E
  have h1 : 1 + E ^ 2 ≠ 0 := by positivity
  have hE : HasDerivAt (fun y ↦ Real.exp (a * y + b)) (E * a) r :=
    ((((hasDerivAt_id' r).const_mul a).add_const b).exp).congr_deriv (by ring)
  exact ((hasDerivAt_const r (4 : ℝ)).fun_div
    ((hasDerivAt_const r 1).fun_add (hE.fun_pow 2)) h1).congr_deriv
    (by dsimp only [E]; field_simp [h1]; ring)

private lemma hasDerivAt_negExpDiv (k₁ a b r : ℝ) (hk₁ : k₁ ≠ 0) :
    let E := Real.exp (a * r + b)
    HasDerivAt (fun y ↦ -Real.exp (a * y + b) / (k₁ * (1 + Real.exp (a * y + b) ^ 2)))
      (-a * E * (1 - E ^ 2) / (k₁ * (1 + E ^ 2) ^ 2)) r := by
  intro E
  have h1 : 1 + E ^ 2 ≠ 0 := by positivity
  have hE : HasDerivAt (fun y ↦ Real.exp (a * y + b)) (E * a) r :=
    ((((hasDerivAt_id' r).const_mul a).add_const b).exp).congr_deriv (by ring)
  exact (hE.neg.fun_div (((hasDerivAt_const r 1).fun_add (hE.fun_pow 2)).const_mul k₁)
    (mul_ne_zero hk₁ h1)).congr_deriv
    (by dsimp only [Pi.neg_apply, E]; field_simp [hk₁, h1]; ring)

private noncomputable def oneSolLorentzX (k₁ c s t : ℝ) : Fin 3 → ℝ :=
  let u := Real.exp (k₁ * s + k₁ ^ 3 * t)
  ![(k₁ * s + 4 / (1 + u ^ 2)) / (4 * k₁), -u / (k₁ * (1 + u ^ 2)), s / 4 - 4 * c * t]

private noncomputable def oneSolLorentzT (k₁ s t : ℝ) : Fin 3 → ℝ :=
  let u := Real.exp (k₁ * s + k₁ ^ 3 * t)
  ![(1 / 4 : ℝ) * c4 u, -(1 / 4 : ℝ) * s4 u, 1 / 4]

private noncomputable def oneSolLorentzN (k₁ s t : ℝ) : Fin 3 → ℝ :=
  let u := Real.exp (k₁ * s + k₁ ^ 3 * t)
  ![-s4 u, -c4 u, 0]

private noncomputable def oneSolLorentzB (k₁ s t : ℝ) : Fin 3 → ℝ :=
  let u := Real.exp (k₁ * s + k₁ ^ 3 * t)
  ![2 * c4 u, -2 * s4 u, -2]

private lemma contDiff_antiDiagSymm {n : ℕ∞ω} {f : ℝ × ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (f p)) := by
  have heq : (fun p ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (f p)) =
      fun p ↦ ![(f p 0 - f p 2) / Real.sqrt 2, f p 1, (f p 0 + f p 2) / Real.sqrt 2] :=
    funext fun p ↦ by simp [PseudoEuclidean.antiDiag3IsoLorentz_symm_apply]
  rw [heq]; refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i
  · exact ((contDiff_pi.mp hf 0).sub (contDiff_pi.mp hf 2)).div_const _
  · exact contDiff_pi.mp hf 1
  · exact ((contDiff_pi.mp hf 0).add (contDiff_pi.mp hf 2)).div_const _

private lemma hasDerivAt_antiDiagSymm {v : ℝ → Fin 3 → ℝ} {v' : Fin 3 → ℝ} {r : ℝ}
    (hv : HasDerivAt v v' r) :
    HasDerivAt (fun y ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (v y))
      (PseudoEuclidean.antiDiag3IsoLorentz.symm v') r := by
  have heq : (fun y ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (v y)) =
      fun y ↦ ![(v y 0 - v y 2) / Real.sqrt 2, v y 1, (v y 0 + v y 2) / Real.sqrt 2] :=
    funext fun y ↦ by simp [PseudoEuclidean.antiDiag3IsoLorentz_symm_apply]
  rw [heq, PseudoEuclidean.antiDiag3IsoLorentz_symm_apply]; refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (((hasDerivAt_pi.mp hv) 0).sub ((hasDerivAt_pi.mp hv) 2)).div_const _
  · exact (hasDerivAt_pi.mp hv) 1
  · exact (((hasDerivAt_pi.mp hv) 0).add ((hasDerivAt_pi.mp hv) 2)).div_const _

private lemma oneSol_isMoving (k₁ c : ℝ) (hk₁ : k₁ ≠ 0) (s0 t0 : ℝ) :
    let x := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzX k₁ c s t)
    let tVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzT k₁ s t)
    let nVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzN k₁ s t)
    let bVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzB k₁ s t)
    let κ := mkdvOneSolitonKappa k₁ 0
    let τ := fun y r ↦ (-8 : ℝ) * κ y r
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g := fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - (-8 : ℝ) * κ y r ^ 3
    let h := fun y r ↦ (-8 : ℝ) * g y r
    let A := fun y r ↦ (-8 : ℝ) * (-κ y r ^ 2 / 2 + c)
    let B := fun y r ↦ deriv (fun z ↦ κ z r) y
    let C := fun y r ↦ κ y r ^ 2 / 2 + c
    IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s0 t0 := by
  intro x tVec nVec bVec κ τ f g h A B C
  have hU_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2)) := by fun_prop
  have hc4_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ c4 (Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2))) := by
    dsimp [c4]
    exact ContDiff.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hs4_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ s4 (Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2))) := by
    dsimp [s4]
    exact ContDiff.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hden_ne : ∀ p : ℝ × ℝ, 1 + Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2) ^ 2 ≠ 0 :=
    fun _ ↦ by positivity
  have hx_cd : ContDiffAt ℝ 2 (Function.uncurry x) (s0, t0) := by
    refine (contDiff_antiDiagSymm (contDiff_pi.mpr fun i ↦ ?_)).contDiffAt
    fin_cases i
    · exact ((contDiff_const.mul contDiff_fst).add
        (contDiff_const.div (contDiff_const.add (hU_cd.pow 2)) hden_ne)).div_const _
    · exact (hU_cd.neg).div (contDiff_const.mul (contDiff_const.add (hU_cd.pow 2)))
        fun p ↦ mul_ne_zero hk₁ (hden_ne p)
    · exact (contDiff_fst.div_const 4).sub (contDiff_const.mul contDiff_snd)
  have ht_diff : DifferentiableAt ℝ (Function.uncurry tVec) (s0, t0) := by
    refine ((contDiff_antiDiagSymm (contDiff_pi.mpr fun i ↦ ?_)).differentiable one_ne_zero) _
    fin_cases i <;> [exact contDiff_const.mul hc4_cd; exact contDiff_const.mul hs4_cd;
      exact contDiff_const]
  have hn_diff : DifferentiableAt ℝ (Function.uncurry nVec) (s0, t0) := by
    refine ((contDiff_antiDiagSymm (contDiff_pi.mpr fun i ↦ ?_)).differentiable one_ne_zero) _
    fin_cases i <;> [exact hs4_cd.neg; exact hc4_cd.neg; exact contDiff_const]
  have hκ_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ κ p.1 p.2) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ k₁ * Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2 + 0) /
      (1 + Real.exp (2 * (k₁ * p.1 + k₁ ^ 3 * p.2 + 0))))
    exact ContDiff.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hB_cd : ContDiffAt ℝ 1 (Function.uncurry B) (s0, t0) := by
    have heq : Function.uncurry B = fun p : ℝ × ℝ ↦ k₁ ^ 2 * Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2) *
        (1 - Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2) ^ 2) /
        (1 + Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2) ^ 2) ^ 2 := funext fun p ↦ by
      dsimp [B, Function.uncurry]; rw [oneSoliton_κs]; dsimp only; rw [exp_two_mul]; simp
    rw [heq]; exact (ContDiff.div (by fun_prop) (by fun_prop)
      fun p ↦ pow_ne_zero 2 (hden_ne p)).contDiffAt
  have hA_cd : ContDiffAt ℝ 1 (Function.uncurry A) (s0, t0) :=
    (contDiff_const.mul (((hκ_cd.pow 2).neg.div_const 2).add contDiff_const)).contDiffAt
  have hC_cd : ContDiffAt ℝ 1 (Function.uncurry C) (s0, t0) :=
    (((hκ_cd.pow 2).div_const 2).add contDiff_const).contDiffAt
  have hg_eq (s t : ℝ) : g s t = k₁ ^ 2 * κ s t := by
    dsimp [g, κ]; rw [oneSoliton_κss, mkdvOneSolitonKappa_apply]; dsimp only
    rw [exp_two_mul, exp_four_mul]; simp only [add_zero]
    have h1 : 1 + Real.exp (k₁ * s + k₁ ^ 3 * t) ^ 2 ≠ 0 := by positivity
    field_simp [h1]; ring
  have htL_s (s t : ℝ) : HasDerivAt (fun y ↦ oneSolLorentzT k₁ y t)
      (κ s t • oneSolLorentzN k₁ s t) s := by
    have ⟨hc, hs⟩ := hasDerivAt_c4_s4 k₁ s t
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (hc.const_mul _).congr_deriv (by dsimp [oneSolLorentzN]; ring)
    · exact (hs.const_mul _).congr_deriv (by dsimp [oneSolLorentzN]; ring)
    · exact (hasDerivAt_const s (1 / 4 : ℝ)).congr_deriv (by simp [oneSolLorentzN])
  have hnL_s (s t : ℝ) : HasDerivAt (fun y ↦ oneSolLorentzN k₁ y t)
      (τ s t • oneSolLorentzT k₁ s t - κ s t • oneSolLorentzB k₁ s t) s := by
    have ⟨hc, hs⟩ := hasDerivAt_c4_s4 k₁ s t
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hs.neg.congr_deriv (by dsimp [τ, oneSolLorentzT, oneSolLorentzB]; ring)
    · exact hc.neg.congr_deriv (by dsimp [τ, oneSolLorentzT, oneSolLorentzB]; ring)
    · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv
        (by dsimp [τ, oneSolLorentzT, oneSolLorentzB]; ring)
  have hbL_s (s t : ℝ) : HasDerivAt (fun y ↦ oneSolLorentzB k₁ y t)
      (-(τ s t • oneSolLorentzN k₁ s t)) s := by
    have ⟨hc, hs⟩ := hasDerivAt_c4_s4 k₁ s t
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact (hc.const_mul 2).congr_deriv (by dsimp [τ, oneSolLorentzN]; ring)
    · exact (hs.const_mul (-2)).congr_deriv (by dsimp [τ, oneSolLorentzN]; ring)
    · exact (hasDerivAt_const s (-2 : ℝ)).congr_deriv (by simp [oneSolLorentzN])
  have hshift (F F' : ℝ → ℝ → Fin 3 → ℝ) (hsh : ∀ s t, F s t = F (s + k₁ ^ 2 * t) 0)
      (hds : ∀ s t, HasDerivAt (fun y ↦ F y t) (F' s t) s) (s t : ℝ) :
      HasDerivAt (fun r ↦ F s r) (k₁ ^ 2 • F' (s + k₁ ^ 2 * t) 0) t := by
    have hlin : HasDerivAt (fun r ↦ s + k₁ ^ 2 * r) (k₁ ^ 2) t :=
      (((hasDerivAt_id' t).const_mul (k₁ ^ 2)).const_add s).congr_deriv (by ring)
    rw [show (fun r ↦ F s r) = fun r ↦ F (s + k₁ ^ 2 * r) 0 from funext fun r ↦ hsh s r]
    exact (hds (s + k₁ ^ 2 * t) 0).scomp t hlin
  have hexp_sh (s t : ℝ) : k₁ * s + k₁ ^ 3 * t = k₁ * (s + k₁ ^ 2 * t) + k₁ ^ 3 * 0 := by ring
  have htsh (s t : ℝ) : oneSolLorentzT k₁ s t = oneSolLorentzT k₁ (s + k₁ ^ 2 * t) 0 := by
    dsimp [oneSolLorentzT]; rw [hexp_sh]
  have hnsh (s t : ℝ) : oneSolLorentzN k₁ s t = oneSolLorentzN k₁ (s + k₁ ^ 2 * t) 0 := by
    dsimp [oneSolLorentzN]; rw [hexp_sh]
  have hbsh (s t : ℝ) : oneSolLorentzB k₁ s t = oneSolLorentzB k₁ (s + k₁ ^ 2 * t) 0 := by
    dsimp [oneSolLorentzB]; rw [hexp_sh]
  have hκsh (s t : ℝ) : κ (s + k₁ ^ 2 * t) 0 = κ s t := by
    dsimp [κ, mkdvOneSolitonKappa]; rw [← hexp_sh]
  have hτsh (s t : ℝ) : τ (s + k₁ ^ 2 * t) 0 = τ s t := by dsimp [τ]; rw [hκsh]
  rw [isMovingNullSurfaceAt_iff]
  refine ⟨hx_cd, ht_diff, hn_diff, hA_cd, hB_cd, hC_cd, ?_, ?_, ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [isAntiDiagFrame_darbouxFrame3_iff (fun a b ↦ antiDiagContBilin3_isSymm.eq a b)]
    have hcs := c4_sq_add_s4_sq (Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      dsimp [tVec, nVec, bVec]
      rw [← PseudoEuclidean.antiDiagInner_def,
        PseudoEuclidean.antiDiagInner_antiDiag3IsoLorentz_symm,
        PseudoEuclidean.pseudoEuclideanSign_three_one, PseudoEuclidean.signedInner_apply,
        Fin.sum_univ_three]
      simp [oneSolLorentzT, oneSolLorentzN, oneSolLorentzB]; nlinarith)
  · refine Filter.Eventually.of_forall fun p ↦ hasDerivAt_antiDiagSymm ?_
    set u := Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2)
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact ((((hasDerivAt_id' p.1).const_mul k₁).fun_add
        (hasDerivAt_inv1pExpSq k₁ (k₁ ^ 3 * p.2) p.1)).div_const (4 * k₁)).congr_deriv
        (by dsimp [oneSolLorentzT, c4, u]; field_simp [hk₁, h1]; ring)
    · exact (hasDerivAt_negExpDiv k₁ k₁ (k₁ ^ 3 * p.2) p.1 hk₁).congr_deriv
        (by dsimp [oneSolLorentzT, s4, u]; field_simp [hk₁, h1])
    · exact (((hasDerivAt_id' p.1).div_const 4).sub_const (4 * c * p.2)).congr_deriv
        (by simp [oneSolLorentzT])
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hlin_vec : A p.1 p.2 • tVec p.1 p.2 + B p.1 p.2 • nVec p.1 p.2 +
        C p.1 p.2 • bVec p.1 p.2 = PseudoEuclidean.antiDiag3IsoLorentz.symm
        (A p.1 p.2 • oneSolLorentzT k₁ p.1 p.2 + B p.1 p.2 • oneSolLorentzN k₁ p.1 p.2 +
          C p.1 p.2 • oneSolLorentzB k₁ p.1 p.2) := by
      dsimp [tVec, nVec, bVec]; simp only [map_add, map_smul]
    rw [hlin_vec]; refine hasDerivAt_antiDiagSymm (hasDerivAt_pi.mpr fun i ↦ ?_)
    set u := Real.exp (k₁ * p.1 + k₁ ^ 3 * p.2)
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have hκp : κ p.1 p.2 = k₁ * u / (1 + u ^ 2) := by
      dsimp [κ, mkdvOneSolitonKappa]; rw [exp_two_mul]; simp [u]
    have hBp : B p.1 p.2 = k₁ ^ 2 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
      dsimp [B]; rw [oneSoliton_κs]; dsimp only; rw [exp_two_mul]; simp [u]
    fin_cases i
    · dsimp [oneSolLorentzX]
      rw [show (fun r ↦ (k₁ * p.1 + 4 / (1 + Real.exp (k₁ * p.1 + k₁ ^ 3 * r) ^ 2)) / (4 * k₁))
          = fun r ↦ (k₁ * p.1 + 4 / (1 + Real.exp (k₁ ^ 3 * r + k₁ * p.1) ^ 2)) / (4 * k₁) from
          funext fun r ↦ by rw [add_comm (k₁ * p.1) (k₁ ^ 3 * r)]]
      exact (((hasDerivAt_inv1pExpSq (k₁ ^ 3) (k₁ * p.1) p.2).const_add (k₁ * p.1)).div_const
        (4 * k₁)).congr_deriv (by
          dsimp [A, C, oneSolLorentzT, oneSolLorentzN, oneSolLorentzB, c4, s4]
          rw [hκp, hBp, add_comm (k₁ ^ 3 * p.2)]; dsimp only [u]; field_simp [hk₁, h1]; ring)
    · dsimp [oneSolLorentzX]; simp_rw [add_comm (k₁ * p.1)]
      exact (hasDerivAt_negExpDiv k₁ (k₁ ^ 3) (k₁ * p.1) p.2 hk₁).congr_deriv (by
        dsimp [A, C, oneSolLorentzT, oneSolLorentzN, oneSolLorentzB, c4, s4]
        rw [hκp, hBp, add_comm (k₁ ^ 3 * p.2)]; dsimp only [u]; field_simp [hk₁, h1]; ring)
    · exact (((hasDerivAt_id' p.2).const_mul (4 * c)).const_sub (p.1 / 4)).congr_deriv (by
        dsimp [A, C, oneSolLorentzT, oneSolLorentzN, oneSolLorentzB]
        rw [hκp, hBp]; field_simp [h1]; ring)
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hasDerivAt_darbouxFrame3_frenet_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact (hasDerivAt_antiDiagSymm (htL_s p.1 p.2)).congr_deriv
        (by dsimp [tVec, nVec]; rw [map_smul])
    · exact (hasDerivAt_antiDiagSymm (hnL_s p.1 p.2)).congr_deriv
        (by dsimp [tVec, nVec, bVec]; rw [map_sub, map_smul, map_smul])
    · exact (hasDerivAt_antiDiagSymm (hbL_s p.1 p.2)).congr_deriv
        (by dsimp [nVec, bVec]; rw [map_neg, map_smul])
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [hasDerivAt_darbouxFrame3_movingTime_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine (hasDerivAt_antiDiagSymm (hshift (oneSolLorentzT k₁)
        (fun s t ↦ κ s t • oneSolLorentzN k₁ s t) htsh htL_s p.1 p.2)).congr_deriv ?_
      dsimp [tVec, nVec, f]; rw [smul_smul, ← map_smul, hκsh, ← hnsh, hg_eq]; simp
    · refine (hasDerivAt_antiDiagSymm (hshift (oneSolLorentzN k₁)
        (fun s t ↦ τ s t • oneSolLorentzT k₁ s t - κ s t • oneSolLorentzB k₁ s t) hnsh hnL_s
        p.1 p.2)).congr_deriv ?_
      dsimp [tVec, nVec, bVec, h]
      rw [smul_sub, smul_smul, smul_smul, ← map_smul, ← map_smul, ← map_sub, hτsh, hκsh,
        ← htsh, ← hbsh, hg_eq]; dsimp only [τ]; congr 1; ring_nf
    · refine (hasDerivAt_antiDiagSymm (hshift (oneSolLorentzB k₁)
        (fun s t ↦ -(τ s t • oneSolLorentzN k₁ s t)) hbsh hbL_s p.1 p.2)).congr_deriv ?_
      dsimp [nVec, bVec, f, h]; rw [zero_smul, sub_zero, smul_neg, smul_smul, ← map_smul,
        ← map_neg, hτsh, ← hnsh, hg_eq]; dsimp only [τ]; congr 1; ring_nf

/-- **Concrete regular MKdV moving-null-surface witness**: Realizes Example 1
(`k₀ = -8, k₁ = 3/2, α₀ = 1, δ₁ = 0, ε = 1`) as a genuine regular `IsMovingNullSurfaceAt`
surface in `M_3 = (Fin 3 → ℝ, antiDiagContBilin 3)` everywhere on `ℝ²`, satisfying
`Matrix.IsZeroCurvatureAt`, the MKdV PDE, `IsBilinSurfaceRegularAt`, `IsBilinUnitNormalAt`,
`bilinGaussCurvature = 0`, and `-bilinMeanCurvature = H_451 > 0` everywhere on `ℝ²`. -/
theorem exists_regular_mkdv_nullSurface_witness :
    ∃ (x tVec nVec bVec : ℝ → ℝ → Fin 3 → ℝ) (κ τ f g h A B C : ℝ → ℝ → ℝ),
      κ = mkdvOneSolitonKappa (3 / 2) 0 ∧
      (∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
        x tVec nVec bVec κ τ f g h A B C s t) ∧
      (∀ s t : ℝ, Matrix.IsZeroCurvatureAt (fun y q ↦ darbouxLambda3 (κ y q) (τ y q))
        (fun y q ↦ movingTimeMat (f y q) (g y q) (h y q)) s t) ∧
      (∀ s t : ℝ, deriv (fun r ↦ κ s r) t - iteratedDeriv 3 (fun y ↦ κ y t) s +
        3 * (-8 : ℝ) * κ s t ^ 2 * deriv (fun y ↦ κ y t) s = 0) ∧
      (∀ s t : ℝ, C s t ≠ 0 ∧
        PseudoEuclidean.IsBilinSurfaceRegularAt (PseudoEuclidean.antiDiagContBilin 3) x s t ∧
        PseudoEuclidean.IsBilinUnitNormalAt (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t ∧
        PseudoEuclidean.bilinGaussCurvature (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t = 0 ∧
        0 < -PseudoEuclidean.bilinMeanCurvature (PseudoEuclidean.antiDiagContBilin 3) x
          (nullSurfaceNormal 1 B C tVec nVec) s t) := by
  let x := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzX (3 / 2) 1 s t)
  let tVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzT (3 / 2) s t)
  let nVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzN (3 / 2) s t)
  let bVec := fun s t ↦ PseudoEuclidean.antiDiag3IsoLorentz.symm (oneSolLorentzB (3 / 2) s t)
  let κ := mkdvOneSolitonKappa (3 / 2) 0
  let τ : ℝ → ℝ → ℝ := fun y r ↦ (-8 : ℝ) * κ y r
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g : ℝ → ℝ → ℝ := fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y - (-8 : ℝ) * κ y r ^ 3
  let h : ℝ → ℝ → ℝ := fun y r ↦ (-8 : ℝ) * g y r
  let A : ℝ → ℝ → ℝ := fun y r ↦ (-8 : ℝ) * (-κ y r ^ 2 / 2 + 1)
  let B : ℝ → ℝ → ℝ := fun y r ↦ deriv (fun z ↦ κ z r) y
  let C : ℝ → ℝ → ℝ := fun y r ↦ κ y r ^ 2 / 2 + 1
  have hS : ∀ s t : ℝ, IsMovingNullSurfaceAt (PseudoEuclidean.antiDiagContBilin 3)
      x tVec nVec bVec κ τ f g h A B C s t :=
    fun s t ↦ oneSol_isMoving (3 / 2) 1 (by norm_num) s t
  have hκ_cd : ContDiff ℝ ⊤ (Function.uncurry κ) := by
    change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * Real.exp ((3 / 2) * p.1 +
      (3 / 2) ^ 3 * p.2 + 0) / (1 + Real.exp (2 * ((3 / 2) * p.1 + (3 / 2) ^ 3 * p.2 + 0))))
    exact ContDiff.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hκs_cd : ContDiff ℝ ⊤ (Function.uncurry B) := contDiff_deriv_s_uncurry hκ_cd
  have hκss_cd : ContDiff ℝ ⊤ (Function.uncurry (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y)) := by
    have heq : Function.uncurry (fun y r ↦ iteratedDeriv 2 (fun z ↦ κ z r) y) =
        fun p : ℝ × ℝ ↦ deriv (fun y ↦ B y p.2) p.1 := funext fun p ↦ by
      dsimp [B, Function.uncurry]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]; exact contDiff_deriv_s_uncurry hκs_cd
  refine ⟨x, tVec, nVec, bVec, κ, τ, f, g, h, A, B, C, rfl, hS, ?_,
    fun s t ↦ mkdvOneSolitonKappa_solves_mkdv (3 / 2) 0 s t, ?_⟩
  · intro s t
    rw [mkdvSpecialization_zeroCurvature_iff (-8) (diffAt_t_of_contDiff hκ_cd s t)
      (diffAt_s_of_contDiff hκ_cd s t) (diffAt_s_of_contDiff hκss_cd s t)]
    exact mkdvOneSolitonKappa_solves_mkdv (3 / 2) 0 s t
  · intro s t
    have hC0 : C s t ≠ 0 := by dsimp [C]; positivity
    have ⟨_, hH_eq, hK_eq⟩ := (hS s t).mkdv_curvatures antiDiagContBilin3_isSymm (one_pow 2)
      (by positivity) (diffAt_s_of_contDiff hκ_cd s t) (diffAt_s_of_contDiff hκs_cd s t)
      (diffAt_t_of_contDiff hκ_cd s t) (diffAt_t_of_contDiff hκs_cd s t) (differentiableAt_const 1)
    have ⟨_, _, hK0, _, hHpos⟩ := mkdvExample1_props.1 s t
    exact ⟨hC0, (hS s t).isBilinSurfaceRegularAt_iff.mpr hC0,
      (hS s t).isBilinUnitNormalAt (one_pow 2) hC0, hK_eq.trans hK0, hH_eq ▸ hHpos⟩

end Witness

end Papers.arxiv_2401_12841
