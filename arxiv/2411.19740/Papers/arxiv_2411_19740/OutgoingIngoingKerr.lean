module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v1), https://arxiv.org/abs/2411.19740v1, DOI:
   https://doi.org/10.1007/s10714-025-03364-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpinTeukolsky.RadialSeparation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_19740.ConfluentHeun
public import Papers.arxiv_2411_19740.KerrGeometry
public import Papers.arxiv_2411_19740.KerrTeukolsky
public import Papers.arxiv_2411_19740.TeukolskyTables

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Outgoing and Ingoing Kerr Coordinates, Teukolsky PDEs, and Confluent Heun Bridges

Formalization of Sections 4.1–4.2 (`HypHeunC.tex` `L921–L1027`) of Minucci and Panosso Macedo
(2024, `arXiv:2411.19740v1`), connecting Boyer–Lindquist Teukolsky PDE/ODEs to `(--+)` and `(++-)`
confluent Heun equations.

## Formalization Notes
* `eq:RadialEq_OutKerr` (`L959`): prints `2 i (ω (r^2 + a^2) d/dr - a m) d\hat{R}/dr` with a
  spurious inner `d/dr`; separation gives `2 i (ω (r^2 + a^2) - a m) d\hat{R}/dr`. Disproved by
  `eq959_printed_radial_counterexample`; repaired in `radialOutKerrOp`.
-/

public section

namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

open Filter Set
open scoped Matrix Topology

/-! ### 1. Outgoing Kerr Coordinates, Pushforward Kinnersley Vectors, Horizon Regularity -/

/-- Boyer–Lindquist `(t, r, θ, φ)` from outgoing Kerr `(u, r, θ, φ̂)` (`eq:OutKerr`, `L928`). -/
noncomputable def outgoingBLOfHat (M a u r θ φHat : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (u + kerrPaperTortoise M a r, r, θ, φHat + kerrAngularPhase M a r)
@[simp, grind =] theorem outgoingBLOfHat_apply (M a u r θ φHat : ℝ) :
    outgoingBLOfHat M a u r θ φHat = (u + kerrPaperTortoise M a r, r, θ,
      φHat + kerrAngularPhase M a r) := by unfold outgoingBLOfHat; rfl

/-- Outgoing Kinnersley null vector `ℓ_+^{û}` in outgoing Kerr coordinates (`L932`). -/
def outgoingKinnersleyLPlus : Fin 4 → ℝ := ![0, 1, 0, 0]
@[simp, grind =] theorem outgoingKinnersleyLPlus_apply (i : Fin 4) :
    outgoingKinnersleyLPlus i = ![0, 1, 0, 0] i := by unfold outgoingKinnersleyLPlus; rfl

/-- Ingoing Kinnersley null vector `ℓ_-^{û}` in outgoing Kerr coordinates (`L932`). -/
noncomputable def outgoingKinnersleyLMinus (M a r θ : ℝ) : Fin 4 → ℝ :=
  ![kerrSigmaZero a r / kerrRadialSigma a r θ,
    -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ), 0, a / kerrRadialSigma a r θ]
@[simp, grind =] theorem outgoingKinnersleyLMinus_apply (M a r θ : ℝ) (i : Fin 4) :
    outgoingKinnersleyLMinus M a r θ i = ![kerrSigmaZero a r / kerrRadialSigma a r θ,
      -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ), 0,
      a / kerrRadialSigma a r θ] i := by unfold outgoingKinnersleyLMinus; rfl

private lemma kerrSigmaZero_pos_of_rad {a r θ : ℝ} (hSig : kerrRadialSigma a r θ ≠ 0) :
    0 < kerrSigmaZero a r :=
  (lt_of_le_of_ne (by rw [kerrRadialSigma_apply]; positivity) hSig.symm).trans_le (by
    rw [kerrRadialSigma_apply, kerrSigmaZero_apply]; nlinarith [sq_nonneg a, Real.cos_sq_le_one θ])

private lemma kerrRadialSigma_outer_pos {M a : ℝ} (hM : 0 < M) (θ : ℝ) :
    0 < kerrRadialSigma a (outerHorizonRadius M a) θ := by
  rw [kerrRadialSigma_apply]; have := outerHorizonRadius_pos hM a; positivity

/-- Jacobian pushforward of `kinnersleyLPlus`/`kinnersleyLMinus` along `(t,r,θ,φ) ↦ (u,r,θ,φ̂)`
yields `outgoingKinnersleyLPlus`/`outgoingKinnersleyLMinus` on `r > r_h` (`L932`). -/
theorem outgoingKinnersley_pushforward {M a r θ : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hr : outerHorizonRadius M a < r) (hSig : kerrRadialSigma a r θ ≠ 0) :
    let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
      ![1, -deriv (kerrPaperTortoise M a) r, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, -deriv (kerrAngularPhase M a) r, 0, 1]]
    J *ᵥ kinnersleyLPlus M a r = outgoingKinnersleyLPlus ∧
      J *ᵥ kinnersleyLMinus M a r θ = outgoingKinnersleyLMinus M a r θ := by
  intro J; have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔ := (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  have hdr := (hasDerivAt_kerrPaperTortoise hM ha ha0 hr).deriv
  have hdχ := (hasDerivAt_kerrAngularPhase hM ha ha0 hr).deriv
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [J, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, hdr, hdχ, -kerrRadialSigma_apply] <;>
    · field_simp [hΔ, hSig]; ring

/-- Horizon regularity and horizon generator property (`L934`) at `r_h` and `r_c`. -/
theorem outgoingKinnersley_horizon_regular {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (hSig_c : kerrRadialSigma a (innerHorizonRadius M a) θ ≠ 0) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    (outgoingKinnersleyLMinus M a rh θ 1 = 0 ∧ outgoingKinnersleyLMinus M a rh θ 0 ≠ 0) ∧
      (outgoingKinnersleyLMinus M a rc θ 1 = 0 ∧ outgoingKinnersleyLMinus M a rc θ 0 ≠ 0) ∧
      (outgoingKinnersleyLPlus 1 = 1 ∧ outgoingKinnersleyLPlus 1 ≠ 0 ∧
        outgoingKinnersleyLPlus 0 = 0) := by
  intro rh rc; have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hSig_h : kerrRadialSigma a rh θ ≠ 0 := (kerrRadialSigma_outer_pos hM θ).ne'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp, by simp⟩
  · rw [outgoingKinnersleyLMinus_apply, Matrix.cons_val_one,
      kerrHorizonPoly_outerHorizonRadius ha2]; simp
  · rw [outgoingKinnersleyLMinus_apply, Matrix.cons_val_zero]
    exact div_ne_zero (kerrSigmaZero_pos_of_rad hSig_h).ne' hSig_h
  · rw [outgoingKinnersleyLMinus_apply, Matrix.cons_val_one,
      kerrHorizonPoly_innerHorizonRadius ha2]; simp
  · rw [outgoingKinnersleyLMinus_apply, Matrix.cons_val_zero]
    exact div_ne_zero (kerrSigmaZero_pos_of_rad hSig_c).ne' hSig_c

/-! ### 2. Outgoing Kerr Teukolsky PDE, BL Equivalence, Separation, and Radial ODE -/

/-- Teukolsky master PDE operator in outgoing Kerr coordinates `(u, r, θ, φ̂)`
(`eq:WaveTeuk_OutKerr`, `L946–L949`). -/
noncomputable def teukolskyOutKerrOp (M a s : ℝ) (ΨHat : ℝ → ℝ → ℝ → ℝ → ℂ)
    (u r θ φHat : ℝ) : ℂ :=
  let sθ : ℂ := Real.sin θ; let cθ : ℂ := Real.cos θ / sθ
  (a : ℂ) ^ 2 * sθ ^ 2 * deriv (fun x ↦ deriv (fun y ↦ ΨHat y r θ φHat) x) u + 2 * a *
    (deriv (fun x ↦ deriv (fun y ↦ ΨHat x r θ y) φHat) u - deriv (fun x ↦ deriv (fun y ↦
    ΨHat u x θ y) φHat) r) - 2 * (kerrSigmaZero a r : ℂ) * deriv (fun x ↦ deriv (fun y ↦
    ΨHat x y θ φHat) r) u - 2 * (Complex.I * a * s * Real.cos θ + r * (1 + 2 * s)) * deriv
    (fun x ↦ ΨHat x r θ φHat) u + (kerrHorizonPoly M a r : ℂ) * deriv (fun x ↦ deriv
    (fun y ↦ ΨHat u y θ φHat) x) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv (fun x ↦
    ΨHat u x θ φHat) r + deriv (fun x ↦ deriv (fun y ↦ ΨHat u r y φHat) x) θ + cθ * deriv
    (fun x ↦ ΨHat u r x φHat) θ + (1 / sθ ^ 2) * deriv (fun x ↦ deriv (fun y ↦ ΨHat u r θ y) x)
    φHat + 2 * Complex.I * s * (Real.cos θ / sθ ^ 2) * deriv (fun x ↦ ΨHat u r θ x) φHat -
    (s : ℂ) * ((s : ℂ) * cθ ^ 2 - 1) * ΨHat u r θ φHat
@[simp, grind =] theorem teukolskyOutKerrOp_apply (M a s : ℝ) (ΨHat : ℝ → ℝ → ℝ → ℝ → ℂ)
    (u r θ φHat : ℝ) : teukolskyOutKerrOp M a s ΨHat u r θ φHat =
      let sθ : ℂ := Real.sin θ; let cθ : ℂ := Real.cos θ / sθ
      (a : ℂ) ^ 2 * sθ ^ 2 * deriv (fun x ↦ deriv (fun y ↦ ΨHat y r θ φHat) x) u + 2 * a *
        (deriv (fun x ↦ deriv (fun y ↦ ΨHat x r θ y) φHat) u - deriv (fun x ↦ deriv (fun y ↦
        ΨHat u x θ y) φHat) r) - 2 * (kerrSigmaZero a r : ℂ) * deriv (fun x ↦ deriv (fun y ↦
        ΨHat x y θ φHat) r) u - 2 * (Complex.I * a * s * Real.cos θ + r * (1 + 2 * s)) * deriv
        (fun x ↦ ΨHat x r θ φHat) u + (kerrHorizonPoly M a r : ℂ) * deriv (fun x ↦ deriv
        (fun y ↦ ΨHat u y θ φHat) x) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv (fun x ↦
        ΨHat u x θ φHat) r + deriv (fun x ↦ deriv (fun y ↦ ΨHat u r y φHat) x) θ + cθ * deriv
        (fun x ↦ ΨHat u r x φHat) θ + (1 / sθ ^ 2) * deriv (fun x ↦ deriv (fun y ↦
        ΨHat u r θ y) x) φHat + 2 * Complex.I * s * (Real.cos θ / sθ ^ 2) * deriv (fun x ↦
        ΨHat u r θ x) φHat - (s : ℂ) * ((s : ℂ) * cθ ^ 2 - 1) * ΨHat u r θ φHat := by
  unfold teukolskyOutKerrOp; rfl

private abbrev R4 := ℝ × ℝ × ℝ × ℝ
private def e0 : R4 := (1, 0, 0, 0)
private def e1 : R4 := (0, 1, 0, 0)
private def e2 : R4 := (0, 0, 1, 0)
private def e3 : R4 := (0, 0, 0, 1)

private lemma hd_curve {u θ φ : ℝ} {α β αfn βfn : ℝ → ℝ} {x : ℝ}
    (hα : HasDerivAt α (αfn x) x) (hβ : HasDerivAt β (βfn x) x) :
    HasDerivAt (fun y : ℝ ↦ (u + α y, y, θ, φ + β y)) (αfn x, 1, 0, βfn x) x :=
  (hα.const_add u).prodMk ((hasDerivAt_id x).prodMk
    ((hasDerivAt_const x θ).prodMk (hβ.const_add φ)))

private lemma hasDerivAt_fderiv_apply {H : R4 → ℂ} {p : ℝ → R4} {p' : R4} {x : ℝ}
    {D₂ : R4 →L[ℝ] R4 →L[ℝ] ℂ} {v : R4} (hD : HasFDerivAt (fderiv ℝ H) D₂ (p x))
    (hp : HasDerivAt p p' x) : HasDerivAt (fun t ↦ fderiv ℝ H (p t) v) (D₂ p' v) x :=
  ((hD.comp_hasDerivAt x hp).clm_apply (hasDerivAt_const x v)).congr_deriv (by simp)

private lemma deriv12_shift {H : R4 → ℂ} {D₁ : R4 →L[ℝ] ℂ} {D₂ : R4 →L[ℝ] R4 →L[ℝ] ℂ}
    {p : ℝ → R4} {v : R4} {c : ℂ} {x : ℝ} (hp : ∀ y, HasDerivAt p v y)
    (hEv : ∀ᶠ q in 𝓝 (p x), DifferentiableAt ℝ H q) (hH : HasFDerivAt H D₁ (p x))
    (hD : HasFDerivAt (fderiv ℝ H) D₂ (p x)) {f : ℝ → ℂ} (hf : ∀ y, f y = c * H (p y)) :
    deriv f x = c * D₁ v ∧ deriv (fun t ↦ deriv f t) x = c * D₂ v v := by
  have heq : f = fun y ↦ c * (H ∘ p) y := funext hf
  have hev : (fun t ↦ deriv f t) =ᶠ[𝓝 x] fun t ↦ c * fderiv ℝ H (p t) v :=
    ((hp x).continuousAt.eventually hEv).mono fun t (ht : DifferentiableAt ℝ H (p t)) ↦ by
      rw [heq]; exact ((ht.hasFDerivAt.comp_hasDerivAt t (hp t)).const_mul c).deriv
  exact ⟨by rw [heq]; exact ((hH.comp_hasDerivAt x (hp x)).const_mul c).deriv,
    by rw [hev.deriv_eq]; exact ((hasDerivAt_fderiv_apply hD (hp x)).const_mul c).deriv⟩

private lemma scaled_shift_partials {Ψ Ψ' : ℝ → ℝ → ℝ → ℝ → ℂ} {u r θ φ : ℝ}
    {α β αfn βfn : ℝ → ℝ} {α'' β'' : ℝ} {ρ : ℝ → ℂ} {ρ' ρ'' : ℂ}
    (hΨ : ContDiffAt ℝ 2 (fun p : R4 ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) (u + α r, r, θ, φ + β r))
    (hα : ∀ᶠ x in 𝓝 r, HasDerivAt α (αfn x) x) (hα' : HasDerivAt αfn α'' r)
    (hβ : ∀ᶠ x in 𝓝 r, HasDerivAt β (βfn x) x) (hβ' : HasDerivAt βfn β'' r)
    (hρ : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ ρ x) (hρ1 : HasDerivAt ρ ρ' r)
    (hρ2 : HasDerivAt (deriv ρ) ρ'' r)
    (hEq : ∀ u' r' θ' φ', Ψ' u' r' θ' φ' = ρ r' * Ψ (u' + α r') r' θ' (φ' + β r')) :
    let H : R4 → ℂ := fun p ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2; let p₀ : R4 := (u + α r, r, θ, φ + β r)
    let D₁ := fderiv ℝ H p₀; let D₂ := fderiv ℝ (fderiv ℝ H) p₀; let v : R4 := (αfn r, 1, 0, βfn r)
    deriv (fun x ↦ Ψ' x r θ φ) u = ρ r * D₁ e0 ∧
    deriv (fun x ↦ Ψ' u x θ φ) r = ρ' * H p₀ + ρ r * D₁ v ∧
    deriv (fun x ↦ Ψ' u r x φ) θ = ρ r * D₁ e2 ∧ deriv (fun x ↦ Ψ' u r θ x) φ = ρ r * D₁ e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' y r θ φ) x) u = ρ r * D₂ e0 e0 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' x r θ y) φ) u = ρ r * D₂ e0 e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' u x θ y) φ) r = ρ' * D₁ e3 + ρ r * D₂ v e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' x y θ φ) r) u = ρ' * D₁ e0 + ρ r * D₂ e0 v ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' u y θ φ) x) r =
      ρ'' * H p₀ + 2 * ρ' * D₁ v + ρ r * (D₂ v v + D₁ (α'', 0, 0, β'')) ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' u r y φ) x) θ = ρ r * D₂ e2 e2 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ' u r θ y) x) φ = ρ r * D₂ e3 e3 := by
  intro H p₀ D₁ D₂ v
  have hΨ' : ∀ u' r' θ' φ', Ψ' u' r' θ' φ' = ρ r' * H (u' + α r', r', θ', φ' + β r') := hEq
  have hEv : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ H p :=
    (hΨ.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hH1 : HasFDerivAt H D₁ p₀ := (hΨ.differentiableAt (by norm_num)).hasFDerivAt
  have hD1 : HasFDerivAt (fderiv ℝ H) D₂ p₀ :=
    ((hΨ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd_u (a b c d x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y + a, b, c, d)) e0 x :=
    ((hasDerivAt_id x).add_const a).prodMk ((hasDerivAt_const x b).prodMk
      ((hasDerivAt_const x c).prodMk (hasDerivAt_const x d)))
  have hd_φ (a b c d x : ℝ) : HasDerivAt (fun y : ℝ ↦ (a, b, c, y + d)) e3 x :=
    (hasDerivAt_const x a).prodMk ((hasDerivAt_const x b).prodMk
      ((hasDerivAt_const x c).prodMk ((hasDerivAt_id x).add_const d)))
  have hαr := hα.self_of_nhds; have hβr := hβ.self_of_nhds
  have hcr := (hd_curve (u := u) (θ := θ) (φ := φ) hαr hβr).continuousAt
  have hcu := (hd_u (α r) r θ (φ + β r) u).continuousAt
  obtain ⟨hu1, huu⟩ := deriv12_shift (hd_u (α r) r θ (φ + β r)) hEv hH1 hD1 (fun y ↦ hΨ' y r θ φ)
  obtain ⟨hθ1, hθθ⟩ := deriv12_shift (fun y ↦ (hasDerivAt_const y (u + α r)).prodMk
    ((hasDerivAt_const y r).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y (φ + β r)))))
    hEv hH1 hD1 (fun y ↦ hΨ' u r y φ)
  obtain ⟨hφ1, hφφ⟩ := deriv12_shift (hd_φ (u + α r) r θ (β r)) hEv hH1 hD1 (fun y ↦ hΨ' u r θ y)
  have hev_uφ : (fun x ↦ deriv (fun y ↦ Ψ' x r θ y) φ) =ᶠ[𝓝 u] fun x ↦ ρ r * fderiv ℝ H
      (x + α r, r, θ, φ + β r) e3 := (hcu.eventually hEv).mono fun x
    (hx : DifferentiableAt ℝ H _) ↦ by
      simp_rw [hΨ']; exact ((hx.hasFDerivAt.comp_hasDerivAt φ (hd_φ _ _ _ _ φ)).const_mul _).deriv
  have hev_rφ : (fun x ↦ deriv (fun y ↦ Ψ' u x θ y) φ) =ᶠ[𝓝 r] fun x ↦ ρ x * fderiv ℝ H
      (u + α x, x, θ, φ + β x) e3 := (hcr.eventually hEv).mono fun x
    (hx : DifferentiableAt ℝ H _) ↦ by
      simp_rw [hΨ']; exact ((hx.hasFDerivAt.comp_hasDerivAt φ (hd_φ _ _ _ _ φ)).const_mul _).deriv
  have hev_ur : (fun x ↦ deriv (fun y ↦ Ψ' x y θ φ) r) =ᶠ[𝓝 u] fun x ↦ ρ' * H
      (x + α r, r, θ, φ + β r) + ρ r * fderiv ℝ H (x + α r, r, θ, φ + β r) v :=
    (hcu.eventually hEv).mono fun x (hx : DifferentiableAt ℝ H _) ↦ by
      simp_rw [hΨ']; exact (hρ1.mul (hx.hasFDerivAt.comp_hasDerivAt r (hd_curve hαr hβr))).deriv
  have hev_rr : (fun x ↦ deriv (fun y ↦ Ψ' u y θ φ) x) =ᶠ[𝓝 r] fun x ↦ deriv ρ x * H (u + α x,
      x, θ, φ + β x) + ρ x * fderiv ℝ H (u + α x, x, θ, φ + β x) (αfn x, 1, 0, βfn x) := by
    filter_upwards [hcr.eventually hEv, hα, hβ, hρ] with x (hx : DifferentiableAt ℝ H _) hxα hxβ
      hxρ; simp_rw [hΨ']
    exact (hxρ.hasDerivAt.mul (hx.hasFDerivAt.comp_hasDerivAt x (hd_curve hxα hxβ))).deriv
  have hvec : HasDerivAt (fun x : ℝ ↦ (αfn x, (1 : ℝ), (0 : ℝ), βfn x)) (α'', 0, 0, β'') r :=
    hα'.prodMk ((hasDerivAt_const r 1).prodMk ((hasDerivAt_const r 0).prodMk hβ'))
  have hc1 : HasDerivAt (fun x ↦ H (u + α x, x, θ, φ + β x)) (D₁ v) r := by
    simpa only [Function.comp_def] using hH1.comp_hasDerivAt r (hd_curve hαr hβr)
  have hc2 : HasDerivAt (fun x ↦ fderiv ℝ H (u + α x, x, θ, φ + β x) (αfn x, 1, 0, βfn x))
      (D₂ v v + D₁ (α'', 0, 0, β'')) r := by
    simpa only [Function.comp_def] using (hD1.comp_hasDerivAt r (hd_curve hαr hβr)).clm_apply hvec
  refine ⟨hu1, ?_, hθ1, hφ1, huu, ?_, ?_, ?_, ?_, hθθ, hφφ⟩
  · simp_rw [hΨ']; exact (hρ1.mul (hH1.comp_hasDerivAt r (hd_curve hαr hβr))).deriv
  · rw [hev_uφ.deriv_eq]; exact ((hasDerivAt_fderiv_apply hD1 (hd_u _ _ _ _ u)).const_mul _).deriv
  · rw [hev_rφ.deriv_eq]; exact (hρ1.mul (hasDerivAt_fderiv_apply hD1 (hd_curve hαr hβr))).deriv
  · rw [hev_ur.deriv_eq]; exact (((hH1.comp_hasDerivAt u (hd_u _ _ _ _ u)).const_mul ρ').fun_add
      ((hasDerivAt_fderiv_apply hD1 (hd_u _ _ _ _ u)).const_mul (ρ r))).deriv
  · rw [hev_rr.deriv_eq, ((hρ2.fun_mul hc1).fun_add (hρ1.fun_mul hc2)).deriv, hρ1.deriv]; ring

private lemma hd_kerrHorizonPoly (M a x : ℝ) :
    HasDerivAt (kerrHorizonPoly M a) (2 * (x - M)) x := by
  rw [kerrHorizonPoly_def]
  exact (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul (2 * M))).add_const
    (a ^ 2)).congr_deriv (by ring)

private lemma kerr_shift_second_derivs {M a r : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (hr : outerHorizonRadius M a < r) :
    let Δ := kerrHorizonPoly M a r
    let f : ℝ → ℝ := fun x ↦ (x ^ 2 + a ^ 2) / kerrHorizonPoly M a x
    let g : ℝ → ℝ := fun x ↦ a / kerrHorizonPoly M a x
    (∀ᶠ x in 𝓝 r, HasDerivAt (kerrPaperTortoise M a) (f x) x) ∧ HasDerivAt f (-2 * M * (r ^ 2 -
      a ^ 2) / Δ ^ 2) r ∧ (∀ᶠ x in 𝓝 r, HasDerivAt (kerrAngularPhase M a) (g x) x) ∧
      HasDerivAt g (-2 * a * (r - M) / Δ ^ 2) r := by
  intro Δ f g; have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔ : Δ ≠ 0 := (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  refine ⟨(eventually_gt_nhds hr).mono fun _ hx ↦ hasDerivAt_kerrPaperTortoise hM ha ha0 hx, ?_,
    (eventually_gt_nhds hr).mono fun _ hx ↦ hasDerivAt_kerrAngularPhase hM ha ha0 hx,
    ((hasDerivAt_const r a).div (hd_kerrHorizonPoly M a r) hΔ).congr_deriv (by ring)⟩
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + a ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)
  refine (hnum.div (hd_kerrHorizonPoly M a r) hΔ).congr_deriv ?_
  change (2 * r * Δ - (r ^ 2 + a ^ 2) * (2 * (r - M))) / Δ ^ 2 = _
  dsimp only [Δ]; rw [kerrHorizonPoly_apply]; ring

private lemma sndFDeriv_shift_expand {H : R4 → ℂ} {p₀ : R4} (hSymm : IsSymmSndFDerivAt ℝ H p₀)
    (α' β' α'' β'' : ℝ) :
    let D₁ := fderiv ℝ H p₀; let D₂ := fderiv ℝ (fderiv ℝ H) p₀
    D₁ (α', 1, 0, β') = (α' : ℂ) * D₁ e0 + D₁ e1 + (β' : ℂ) * D₁ e3 ∧
    D₁ (α'', 0, 0, β'') = (α'' : ℂ) * D₁ e0 + (β'' : ℂ) * D₁ e3 ∧
    D₂ (α', 1, 0, β') e3 = (α' : ℂ) * D₂ e0 e3 + D₂ e1 e3 + (β' : ℂ) * D₂ e3 e3 ∧
    D₂ e0 (α', 1, 0, β') = (α' : ℂ) * D₂ e0 e0 + D₂ e0 e1 + (β' : ℂ) * D₂ e0 e3 ∧
    D₂ (α', 1, 0, β') (α', 1, 0, β') = (α' : ℂ) ^ 2 * D₂ e0 e0 + 2 * (α' : ℂ) * D₂ e0 e1 +
      2 * (α' : ℂ) * (β' : ℂ) * D₂ e0 e3 + D₂ e1 e1 + 2 * (β' : ℂ) * D₂ e1 e3 +
      (β' : ℂ) ^ 2 * D₂ e3 e3 := by
  intro D₁ D₂
  have hv : ((α', 1, 0, β') : R4) = α' • e0 + e1 + β' • e3 := by ext <;> simp [e0, e1, e3]
  have ha : ((α'', 0, 0, β'') : R4) = α'' • e0 + β'' • e3 := by ext <;> simp [e0, e3]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hv, ha, map_add, map_smul, add_apply, smul_apply, Complex.real_smul]
  rw [hSymm.eq e1 e0, hSymm.eq e3 e0, hSymm.eq e3 e1]; ring

private lemma bl_partials_from_shift {Ψ : ℝ → ℝ → ℝ → ℝ → ℂ} {t r θ φ : ℝ}
    (hΨ : ContDiffAt ℝ 2 (fun p : R4 ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) (t, r, θ, φ)) :
    let H : R4 → ℂ := fun p ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2
    let D₁ := fderiv ℝ H (t, r, θ, φ); let D₂ := fderiv ℝ (fderiv ℝ H) (t, r, θ, φ)
    deriv (fun x ↦ Ψ x r θ φ) t = D₁ e0 ∧ deriv (fun x ↦ Ψ t x θ φ) r = D₁ e1 ∧
    deriv (fun x ↦ Ψ t r x φ) θ = D₁ e2 ∧ deriv (fun x ↦ Ψ t r θ x) φ = D₁ e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ y r θ φ) x) t = D₂ e0 e0 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ x r θ y) φ) t = D₂ e0 e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ t r θ y) x) φ = D₂ e3 e3 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) r = D₂ e1 e1 ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) θ = D₂ e2 e2 := by
  have hz (x : ℝ) : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
  have hres := scaled_shift_partials (Ψ' := Ψ) (α := fun _ ↦ 0) (β := fun _ ↦ 0) (by simpa using hΨ)
    (Eventually.of_forall hz) (hz r) (Eventually.of_forall hz) (hz r)
    (Eventually.of_forall fun _ ↦ differentiableAt_const (1 : ℂ)) (hasDerivAt_const r 1)
    (by simpa [deriv_const] using hasDerivAt_const r (0 : ℂ)) (fun _ _ _ _ ↦ by simp)
  simp only [add_zero, one_mul, zero_mul, mul_zero, zero_add] at hres
  rcases hres with ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10, h11⟩
  rw [show ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) = e1 from rfl] at h2 h9
  rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero] at h9
  exact ⟨h1, h2, h3, h4, h5, h6, h11, h9, h10⟩

/-- Exact PDE equivalence (`eq:WaveTeuk_OutKerr`, `L946–L949` vs `eq:Teukolsky_BL`, `L520–L526`):
for `ΨHat(u, r, θ, φ̂) = Ψ(u + r^*(r), r, θ, φ̂ + χ(r))` with `Ψ` jointly `C^2`,
`teukolskyOutKerrOp` equals `teukolskyBLOp`. -/
theorem teukolskyOutKerrOp_eq_teukolskyBLOp {M a s u r θ φHat : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) (hs : Real.sin θ ≠ 0)
    {Ψ ΨHat : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hΨ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (outgoingBLOfHat M a u r θ φHat))
    (hEq : ∀ u' r' θ' φ', ΨHat u' r' θ' φ' =
      Ψ (u' + kerrPaperTortoise M a r') r' θ' (φ' + kerrAngularPhase M a r')) :
    teukolskyOutKerrOp M a s ΨHat u r θ φHat =
      teukolskyBLOp M a s Ψ (u + kerrPaperTortoise M a r) r θ (φHat + kerrAngularPhase M a r) := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  obtain ⟨hf_ev, hf', hg_ev, hg'⟩ := kerr_shift_second_derivs hM ha ha0 hr
  rw [outgoingBLOfHat_apply] at hΨ
  obtain ⟨ht1, hr1, hθ1, hφ1, htt, htφ, hφφ, hrr, hθθ⟩ := bl_partials_from_shift hΨ
  obtain ⟨hu1, hur1, huθ1, huφ1, huu, huφ, hrφ, hur, hrr_hat, hθθ_hat, hφφ_hat⟩ :=
    scaled_shift_partials hΨ hf_ev hf' hg_ev hg'
      (Eventually.of_forall fun _ ↦ differentiableAt_const (1 : ℂ)) (hasDerivAt_const r 1)
      (by simpa [deriv_const] using hasDerivAt_const r (0 : ℂ))
      (fun u' r' θ' φ' ↦ by simp only [one_mul]; exact hEq u' r' θ' φ')
  obtain ⟨hD₁v, hD₁a, hD₂_v3, hD₂_0v, hD₂_vv⟩ := sndFDeriv_shift_expand
    (hΨ.isSymmSndFDerivAt (by simp))
    ((r ^ 2 + a ^ 2) / kerrHorizonPoly M a r) (a / kerrHorizonPoly M a r)
    (-2 * M * (r ^ 2 - a ^ 2) / kerrHorizonPoly M a r ^ 2)
    (-2 * a * (r - M) / kerrHorizonPoly M a r ^ 2)
  rw [teukolskyOutKerrOp_apply, teukolskyBLOp_apply, hEq u r θ φHat, hu1, hur1, huθ1, huφ1, huu,
    huφ, hrφ, hur, hrr_hat, hθθ_hat, hφφ_hat, ht1, hr1, hθ1, hφ1, htt, htφ, hφφ, hrr, hθθ]
  simp only [one_mul, zero_mul, zero_add]; rw [hD₁v, hD₁a, hD₂_v3, hD₂_0v, hD₂_vv]
  push_cast; field_simp [hΔC, hsC]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
  push_cast; ring

/-- Repaired outgoing Kerr radial Teukolsky ODE operator (`eq:RadialEq_OutKerr`, `L959–L960`),
with `2 i (ω (r^2 + a^2) - a m) deriv RHat r` repairing the printed spurious second derivative. -/
noncomputable def radialOutKerrOp (M a s m : ℝ) (ω Alm : ℂ) (RHat : ℝ → ℂ) (r : ℝ) : ℂ :=
  (kerrHorizonPoly M a r : ℂ) * deriv (deriv RHat) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) *
    deriv RHat r + 2 * Complex.I * (ω * (kerrSigmaZero a r : ℂ) - a * m) * deriv RHat r -
    (Alm + (a : ℂ) ^ 2 * ω ^ 2 - 2 * a * ω * m - 2 * Complex.I * r * ω * (1 + 2 * s)) * RHat r
@[simp, grind =] theorem radialOutKerrOp_apply (M a s m : ℝ) (ω Alm : ℂ) (RHat : ℝ → ℂ)
    (r : ℝ) : radialOutKerrOp M a s m ω Alm RHat r = (kerrHorizonPoly M a r : ℂ) *
      deriv (deriv RHat) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv RHat r + 2 * Complex.I *
      (ω * (kerrSigmaZero a r : ℂ) - a * m) * deriv RHat r - (Alm + (a : ℂ) ^ 2 * ω ^ 2 -
      2 * a * ω * m - 2 * Complex.I * r * ω * (1 + 2 * s)) * RHat r := by
  unfold radialOutKerrOp; rfl

private lemma deriv12_cexp {f : ℝ → ℂ} (c K : ℂ) (x : ℝ)
    (hf : ∀ y : ℝ, f y = Complex.exp (c * (y : ℂ)) * K) :
    deriv f x = c * Complex.exp (c * (x : ℂ)) * K ∧
      deriv (deriv f) x = c ^ 2 * Complex.exp (c * (x : ℂ)) * K := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (y : ℂ))) y := by
    simpa [mul_comm] using ((hasDerivAt_id y).ofReal_comp.const_mul c).cexp
  have h1 (y : ℝ) : deriv f y = Complex.exp (c * (y : ℂ)) * (c * K) := by
    rw [funext hf, ((hd y).mul_const K).deriv]; ring
  exact ⟨by rw [h1 x]; ring, by rw [show deriv f = fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) *
    (c * K) from funext h1, ((hd x).mul_const (c * K)).deriv]; ring⟩

private lemma deriv12_mul_c {f : ℝ → ℂ} (g : ℝ → ℂ) (K : ℂ) (x : ℝ)
    (hg1 : DifferentiableAt ℝ g x) (hg2 : DifferentiableAt ℝ (deriv g) x)
    (hf : ∀ y : ℝ, f y = g y * K) :
    deriv f x = deriv g x * K ∧ deriv (deriv f) x = deriv (deriv g) x * K :=
  ⟨by rw [funext hf, (hg1.hasDerivAt.mul_const K).deriv],
    by rw [show deriv f = fun y ↦ deriv g y * K from funext fun y ↦ by
      rw [funext hf, deriv_mul_const_field], (hg2.hasDerivAt.mul_const K).deriv]⟩

private lemma sep_mode_partials {c1 c2 : ℂ} {R S : ℝ → ℂ} {u r θ φ : ℝ}
    (hR1 : DifferentiableAt ℝ R r) (hR2 : DifferentiableAt ℝ (deriv R) r)
    (hS1 : DifferentiableAt ℝ S θ) (hS2 : DifferentiableAt ℝ (deriv S) θ) :
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun u' r' θ' φ' ↦
      Complex.exp (c1 * (u' : ℂ)) * Complex.exp (c2 * (φ' : ℂ)) * R r' * S θ'
    let E := Complex.exp (c1 * (u : ℂ)) * Complex.exp (c2 * (φ : ℂ))
    deriv (fun x ↦ Ψ x r θ φ) u = c1 * E * R r * S θ ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ y r θ φ) x) u = c1 ^ 2 * E * R r * S θ ∧
    deriv (fun x ↦ Ψ u r θ x) φ = c2 * E * R r * S θ ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ u r θ y) x) φ = c2 ^ 2 * E * R r * S θ ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ x r θ y) φ) u = c1 * c2 * E * R r * S θ ∧
    deriv (fun x ↦ Ψ u x θ φ) r = E * S θ * deriv R r ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ u y θ φ) x) r = E * S θ * deriv (deriv R) r ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ x y θ φ) r) u = c1 * E * S θ * deriv R r ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ u x θ y) φ) r = c2 * E * S θ * deriv R r ∧
    deriv (fun x ↦ Ψ u r x φ) θ = E * R r * deriv S θ ∧
    deriv (fun x ↦ deriv (fun y ↦ Ψ u r y φ) x) θ = E * R r * deriv (deriv S) θ := by
  intro Ψ E
  obtain ⟨hu, huu⟩ := deriv12_cexp (f := fun x ↦ Ψ x r θ φ) c1
    (Complex.exp (c2 * (φ : ℂ)) * R r * S θ) u (fun y ↦ by dsimp [Ψ]; ring)
  obtain ⟨hφ, hφφ⟩ := deriv12_cexp (f := fun x ↦ Ψ u r θ x) c2
    (Complex.exp (c1 * (u : ℂ)) * R r * S θ) φ (fun y ↦ by dsimp [Ψ]; ring)
  obtain ⟨hr, hrr⟩ := deriv12_mul_c (f := fun x ↦ Ψ u x θ φ) R (E * S θ) r hR1 hR2
    (fun y ↦ by dsimp [Ψ, E]; ring)
  obtain ⟨hθ, hθθ⟩ := deriv12_mul_c (f := fun x ↦ Ψ u r x φ) S (E * R r) θ hS1 hS2
    (fun y ↦ by dsimp [Ψ, E]; ring)
  have huφ := (deriv12_cexp (f := fun x ↦ deriv (fun y ↦ Ψ x r θ y) φ) c1
    (c2 * Complex.exp (c2 * (φ : ℂ)) * R r * S θ) u fun x ↦ by
    rw [(deriv12_cexp c2 (Complex.exp (c1 * (x : ℂ)) * R r * S θ) φ
      (fun y ↦ by dsimp [Ψ]; ring)).1]; ring).1
  have hur := (deriv12_cexp (f := fun x ↦ deriv (fun y ↦ Ψ x y θ φ) r) c1
    (Complex.exp (c2 * (φ : ℂ)) * S θ * deriv R r) u fun x ↦ by
    rw [(deriv12_mul_c R (Complex.exp (c1 * (x : ℂ)) * Complex.exp (c2 * (φ : ℂ)) * S θ) r
      hR1 hR2 (fun y ↦ by dsimp [Ψ]; ring)).1]; ring).1
  have hrφ := (deriv12_mul_c (f := fun x ↦ deriv (fun y ↦ Ψ u x θ y) φ) R (c2 * E * S θ) r
    hR1 hR2 fun x ↦ by
    rw [(deriv12_cexp c2 (Complex.exp (c1 * (u : ℂ)) * R x * S θ) φ
      (fun y ↦ by dsimp [Ψ]; ring)).1]; dsimp [E]; ring).1
  exact ⟨by linear_combination hu, by linear_combination huu, by linear_combination hφ,
    by linear_combination hφφ, by linear_combination huφ, by linear_combination hr,
    by linear_combination hrr, by linear_combination hur, by linear_combination hrφ,
    by linear_combination hθ, by linear_combination hθθ⟩

/-- Frequency-domain separation of variables in outgoing Kerr coordinates (`eq:Fourier_OutKerr`,
`L954`). -/
theorem teukolskyOutKerrOp_sep_mode {M a s m : ℝ} {ω Alm : ℂ} {RHat S : ℝ → ℂ} {u r θ φHat : ℝ}
    (hs : Real.sin θ ≠ 0) (hR : ContDiffAt ℝ 2 RHat r) (hS : ContDiffAt ℝ 2 S θ) :
    let ΨHat : ℝ → ℝ → ℝ → ℝ → ℂ := fun u' r' θ' φ' ↦ Complex.exp (-Complex.I * ω * (u' : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (φ' : ℂ)) * RHat r' * S θ'
    teukolskyOutKerrOp M a s ΨHat u r θ φHat =
      Complex.exp (-Complex.I * ω * (u : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (φHat : ℂ)) *
        (RHat r * angularTeukolskyOp a s m ω Alm S θ +
          radialOutKerrOp M a s m ω Alm RHat r * S θ) := by
  intro ΨHat
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := sep_mode_partials
    (c1 := -Complex.I * ω) (c2 := Complex.I * m) (hR.differentiableAt (by norm_num))
    ((hR.derivWithin (by norm_num)).differentiableAt one_ne_zero)
    (hS.differentiableAt (by norm_num))
    ((hS.derivWithin (by norm_num)).differentiableAt one_ne_zero) (u := u) (r := r) (θ := θ)
    (φ := φHat)
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hcsC : Complex.cos (θ : ℂ) ^ 2 = 1 - Complex.sin (θ : ℂ) ^ 2 := by
    linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)
  rw [teukolskyOutKerrOp_apply, angularTeukolskyOp_apply, radialOutKerrOp_apply,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  dsimp only [ΨHat]; field_simp [hsC]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
  push_cast; ring_nf; simp only [hcsC, Complex.I_sq]; ring

/-- Counterexample refuting the literal printed `eq:RadialEq_OutKerr` (`L959`) on sub-extremal
Kerr `(M = 5, a = 3)` with `(s = 1, ω = 1, m = 0, A_{lm} = 5, r₀ = 10)`. -/
theorem eq959_printed_radial_counterexample :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := 1; let ω : ℂ := 1; let m : ℝ := 0
    let Alm : ℂ := 5; let r₀ : ℝ := 10
    let RHat : ℝ → ℂ := fun r ↦ 1 + ((7 - 30 * Complex.I) / 9) * ((r : ℂ) - r₀) ^ 2
    let printedRad := (kerrHorizonPoly M a r₀ : ℂ) * deriv (deriv RHat) r₀ + 2 *
      ((s : ℂ) + 1) * ((r₀ : ℂ) - M) * deriv RHat r₀ + 2 * Complex.I * (ω *
      (kerrSigmaZero a r₀ : ℂ) * deriv (deriv RHat) r₀ - a * m * deriv RHat r₀) - (Alm +
      (a : ℂ) ^ 2 * ω ^ 2 - 2 * a * ω * m - 2 * Complex.I * r₀ * ω * (1 + 2 * s)) * RHat r₀
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧
      radialOutKerrOp M a s m ω Alm RHat r₀ = 0 ∧ printedRad ≠ 0 := by
  intro M a s ω m Alm r₀ RHat printedRad; set c : ℂ := (7 - 30 * Complex.I) / 9
  have hd_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - r₀) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.sub_const (r₀ : ℂ))
  have hdR_eq (r : ℝ) : HasDerivAt RHat (2 * c * ((r : ℂ) - r₀)) r :=
    ((hasDerivAt_const r (1 : ℂ)).add (((hd_sub r).pow 2).const_mul c)).congr_deriv (by ring)
  have hdR0 : deriv RHat r₀ = 0 := by rw [(hdR_eq r₀).deriv, sub_self, mul_zero]
  have hddR0 : deriv (deriv RHat) r₀ = 2 * c := by
    rw [show deriv RHat = fun r : ℝ ↦ 2 * c * ((r : ℂ) - r₀) from funext fun r ↦ (hdR_eq r).deriv]
    simpa using ((hd_sub r₀).const_mul (2 * c)).deriv
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [radialOutKerrOp_apply, hddR0, hdR0, show RHat r₀ = 1 by simp [RHat]]
    dsimp only [M, a, s, ω, m, Alm, r₀, c]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
    norm_num; ring
  · dsimp only [printedRad]; rw [hddR0, hdR0, show RHat r₀ = 1 by simp [RHat]]
    dsimp only [M, a, s, ω, m, Alm, r₀, c]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
    intro hzero; have hre := congrArg Complex.re hzero; norm_num [Complex.I_re, Complex.I_im] at hre

/-! ### 3. Outgoing Kerr CHE Coefficients and Spacetime Bridge (`L964–L987`) -/

/-- Generic CHE coefficient tuple for `radialOutKerrOp` (`eq:CHE_Coeff_OutKerr_AE`–`C1`,
`L965–L968`) with `y₀ = r_c`, `y₁ = r_h`, and `B₀ = B₁ = D = 0`. -/
noncomputable def outgoingCheCoeffs (M a s m : ℝ) (ω Alm : ℂ) : GenericCheCoeffs where
  y₀ := (innerHorizonRadius M a : ℂ); y₁ := (outerHorizonRadius M a : ℂ)
  A₀ := 1 + Complex.I * (ω - m * innerAngularVelocity M a) / innerSurfaceGravity M a + s
  A₁ := 1 + Complex.I * (ω - m * horizonAngularVelocity M a) /
    outerSurfaceGravity M a + s
  B₀ := 0; B₁ := 0
  C₀ := (innerAngularVelocity M a / (2 * a * innerSurfaceGravity M a)) * (-Alm + 2 * m * a * ω -
    a ^ 2 * ω ^ 2 + 2 * Complex.I * a * ω * kerrSpinRatio M a * (1 + 2 * s))
  C₁ := (horizonAngularVelocity M a / (2 * a * outerSurfaceGravity M a)) *
    (-Alm + 2 * m * a * ω - a ^ 2 * ω ^ 2 +
      2 * Complex.I * outerHorizonRadius M a * ω * (1 + 2 * s))
  D := 0; E := 2 * Complex.I * ω
@[simp, grind =] theorem outgoingCheCoeffs_y₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).y₀ = (innerHorizonRadius M a : ℂ) := by
  unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_y₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).y₁ = (outerHorizonRadius M a : ℂ) := by
  unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_A₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).A₀ = 1 + Complex.I *
      (ω - m * innerAngularVelocity M a) / innerSurfaceGravity M a + s := by
  unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_A₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).A₁ = 1 + Complex.I *
      (ω - m * horizonAngularVelocity M a) / outerSurfaceGravity M a + s := by
  unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_B₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).B₀ = 0 := by unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_B₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).B₁ = 0 := by unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_C₀ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).C₀ = (innerAngularVelocity M a /
      (2 * a * innerSurfaceGravity M a)) * (-Alm + 2 * m * a * ω - a ^ 2 * ω ^ 2 +
      2 * Complex.I * a * ω * kerrSpinRatio M a * (1 + 2 * s)) := by unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_C₁ (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).C₁ = (horizonAngularVelocity M a /
      (2 * a * outerSurfaceGravity M a)) * (-Alm + 2 * m * a * ω - a ^ 2 * ω ^ 2 +
      2 * Complex.I * outerHorizonRadius M a * ω * (1 + 2 * s)) := by
  unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_D (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).D = 0 := by unfold outgoingCheCoeffs; rfl
@[simp, grind =] theorem outgoingCheCoeffs_E (M a s m : ℝ) (ω Alm : ℂ) :
    (outgoingCheCoeffs M a s m ω Alm).E = 2 * Complex.I * ω := by unfold outgoingCheCoeffs; rfl

/-- Complex continuation of `radialOutKerrOp` acting on `RHat : ℂ → ℂ`. -/
noncomputable def radialOutKerrComplexOp (M a s m : ℝ) (ω Alm : ℂ) (RHat : ℂ → ℂ)
    (r : ℂ) : ℂ :=
  (r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2) * deriv (deriv RHat) r + 2 * ((s : ℂ) + 1) *
    (r - M) * deriv RHat r + 2 * Complex.I * (ω * (r ^ 2 + (a : ℂ) ^ 2) - a * m) * deriv RHat r -
    (Alm + (a : ℂ) ^ 2 * ω ^ 2 - 2 * a * ω * m - 2 * Complex.I * r * ω * (1 + 2 * s)) * RHat r
@[simp, grind =] theorem radialOutKerrComplexOp_apply (M a s m : ℝ) (ω Alm : ℂ) (RHat : ℂ → ℂ)
    (r : ℂ) : radialOutKerrComplexOp M a s m ω Alm RHat r =
      (r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2) * deriv (deriv RHat) r + 2 * ((s : ℂ) + 1) *
        (r - M) * deriv RHat r + 2 * Complex.I * (ω * (r ^ 2 + (a : ℂ) ^ 2) - a * m) *
        deriv RHat r - (Alm + (a : ℂ) ^ 2 * ω ^ 2 - 2 * a * ω * m -
        2 * Complex.I * r * ω * (1 + 2 * s)) * RHat r := by unfold radialOutKerrComplexOp; rfl

private lemma outKerr_che_pf_alg {M a rh κ s m ω Alm Omc Omh κc κh r : ℂ}
    (hrh0 : rh ≠ 0) (hκ0 : κ ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (hrc_ne : r - rh * κ ^ 2 ≠ 0) (hrh_ne : r - rh ≠ 0) (ha : a = κ * rh)
    (h2M : 2 * M = rh * (1 + κ ^ 2)) (hoc : Omc = 1 / (rh * κ * (1 + κ ^ 2)))
    (hoh : Omh = κ / (rh * (1 + κ ^ 2))) (hkc : κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)))
    (hkh : κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2))) :
    let d0 := r - rh * κ ^ 2; let d1 := r - rh
    (2 * (s + 1) * (r - M) + 2 * Complex.I * (ω * (r ^ 2 + a ^ 2) - a * m)) / (d0 * d1) =
        (1 + Complex.I * (ω - m * Omc) / κc + s) / d0 +
          (1 + Complex.I * (ω - m * Omh) / κh + s) / d1 + 2 * Complex.I * ω ∧
      -(Alm + a ^ 2 * ω ^ 2 - 2 * a * ω * m - 2 * Complex.I * r * ω * (1 + 2 * s)) / (d0 * d1) =
        ((Omc / (2 * a * κc)) * (-Alm + 2 * m * a * ω - a ^ 2 * ω ^ 2 +
            2 * Complex.I * a * ω * κ * (1 + 2 * s))) / d0 +
          ((Omh / (2 * a * κh)) * (-Alm + 2 * m * a * ω - a ^ 2 * ω ^ 2 +
            2 * Complex.I * rh * ω * (1 + 2 * s))) / d1 := by
  intro d0 d1; have hd0 : d0 ≠ 0 := hrc_ne; have hd1 : d1 ≠ 0 := hrh_ne
  have hM : M = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  rw [ha, hM, hoc, hoh, hkc, hkh]
  refine ⟨?_, ?_⟩ <;> · field_simp [hrh0, hκ0, h1κ, hκ2, hd0, hd1]; dsimp only [d0, d1]; ring

/-- Dividing `radialOutKerrComplexOp` by `Δ(r)` is equivalent on `S \ {r_c, r_h}` to
`IsGenericCheSolOn (outgoingCheCoeffs M a s m ω Alm) RHat S` (`L962–L968`). -/
theorem radialOutKerrComplexOp_eq_zero_iff_genericChe {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) (RHat : ℂ → ℂ) (S : Set ℂ) :
    (∀ r ∈ S \ {(innerHorizonRadius M a : ℂ), (outerHorizonRadius M a : ℂ)},
      DifferentiableAt ℂ RHat r ∧ DifferentiableAt ℂ (deriv RHat) r ∧
        radialOutKerrComplexOp M a s m ω Alm RHat r = 0) ↔
      IsGenericCheSolOn (outgoingCheCoeffs M a s m ω Alm) RHat S := by
  set rh := outerHorizonRadius M a; set κ := kerrSpinRatio M a
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, h2M, hrc_eq, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  rw [isGenericCheSolOn_iff]; simp only [ODE.isSecondOrderLinearODESolOn_iff, outgoingCheCoeffs_y₀,
    outgoingCheCoeffs_y₁, outgoingCheCoeffs_A₀, outgoingCheCoeffs_A₁, outgoingCheCoeffs_B₀,
    outgoingCheCoeffs_B₁, outgoingCheCoeffs_C₀, outgoingCheCoeffs_C₁, outgoingCheCoeffs_D,
    outgoingCheCoeffs_E, hrc_eq]
  refine forall₂_congr fun r hr ↦ ?_
  have hrc_ne : r - (rh : ℂ) * κ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr.2 (Or.inl h)
  have hrh_ne : r - (rh : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hr.2 (Or.inr h)
  set Δ : ℂ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
  have hΔ_eq : Δ = (r - (rh : ℂ) * κ ^ 2) * (r - rh) := by
    have hM_eq : (M : ℂ) = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
    dsimp only [Δ]; rw [ha_eq, hM_eq]; ring
  have hΔ_ne : Δ ≠ 0 := by rw [hΔ_eq]; exact mul_ne_zero hrc_ne hrh_ne
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨hp1, hp0⟩ := outKerr_che_pf_alg (s := (s : ℂ)) (m := (m : ℂ)) (ω := ω) (Alm := Alm)
    hrh0 hκ0 h1κ hκ2 hrc_ne hrh_ne ha_eq h2M hocC hohC hkcC hkhC
  rw [← hΔ_eq] at hp1 hp0; simp only [one_mul, zero_div, add_zero]; rw [← hp1, ← hp0]
  have h_eq : deriv (deriv RHat) r + (2 * ((s : ℂ) + 1) * (r - M) + 2 * Complex.I *
      (ω * (r ^ 2 + (a : ℂ) ^ 2) - a * m)) / Δ * deriv RHat r + -(Alm + (a : ℂ) ^ 2 * ω ^ 2 -
      2 * a * ω * m - 2 * Complex.I * r * ω * (1 + 2 * s)) / Δ * RHat r =
      (1 / Δ) * radialOutKerrComplexOp M a s m ω Alm RHat r := by
    rw [radialOutKerrComplexOp_apply, show r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 = Δ from rfl]
    field_simp [hΔ_ne]; ring
  exact (by rw [h_eq, mul_eq_zero, or_iff_right (one_div_ne_zero hΔ_ne)] : _ ↔ _).symm

private lemma kerr_outIn_C_alg {a rh κ s m ω Alm Omc Omh κc κh : ℂ}
    (hrh0 : rh ≠ 0) (hκ0 : κ ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0) (hκ2 : 1 + κ ^ 2 ≠ 0)
    (ha : a = κ * rh) (hoc : Omc = 1 / (rh * κ * (1 + κ ^ 2)))
    (hoh : Omh = κ / (rh * (1 + κ ^ 2))) (hkc : κc = -(1 - κ ^ 2) / (2 * rh * κ ^ 2 * (1 + κ ^ 2)))
    (hkh : κh = (1 - κ ^ 2) / (2 * rh * (1 + κ ^ 2))) (isIn : Bool) :
    let c0 := (1 / (rh * (1 - κ ^ 2))) * (Alm - 2 * Complex.I * s * κ ^ 2 * rh * ω +
      (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
      (1 + 4 * κ ^ 2 + 5 * κ ^ 4 - 2 * κ ^ 6) * (κ ^ 2 * rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2))
    let c1 := (-1 / (rh * (1 - κ ^ 2))) * (Alm - 2 * Complex.I * s * rh * ω +
      (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
      (-2 + 5 * κ ^ 2 + 4 * κ ^ 4 + κ ^ 6) * (rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2))
    let μc := if isIn then -s - (Complex.I * ω - Complex.I * m * Omc) / (2 * κc)
      else (Complex.I * ω - Complex.I * m * Omc) / (2 * κc)
    let μh := if isIn then -s - (Complex.I * ω - Complex.I * m * Omh) / (2 * κh)
      else (Complex.I * ω - Complex.I * m * Omh) / (2 * κh)
    let s' := if isIn then -s else s; let m' := if isIn then -m else m
    let ω' := if isIn then -ω else ω; let A' := if isIn then Alm + 2 * s else Alm
    ((Omc / (2 * a * κc)) * (-A' + 2 * m' * a * ω' - a ^ 2 * ω' ^ 2 +
          2 * Complex.I * a * ω' * κ * (1 + 2 * s'))) * (rh * (1 - κ ^ 2)) =
        c0 * (rh * (1 - κ ^ 2)) +
          (if isIn then -1 else 1) * Complex.I * rh * ω * (1 - κ ^ 2) * (1 + s + 2 * μc) -
          (μc * (1 + s) + μh * (1 + s) + 2 * μc * μh) ∧
      ((Omh / (2 * a * κh)) * (-A' + 2 * m' * a * ω' - a ^ 2 * ω' ^ 2 +
          2 * Complex.I * rh * ω' * (1 + 2 * s'))) * (rh * (1 - κ ^ 2)) =
        c1 * (rh * (1 - κ ^ 2)) +
          (if isIn then -1 else 1) * Complex.I * rh * ω * (1 - κ ^ 2) * (1 + s + 2 * μh) +
          (μc * (1 + s) + μh * (1 + s) + 2 * μc * μh) := by
  intro c0 c1 μc μh s' m' ω' A'
  cases isIn <;>
    · dsimp only [c0, c1, μc, μh, s', m', ω', A']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ha, hoc, hoh, hkc, hkh]
      refine ⟨?_, ?_⟩ <;> · field_simp [hrh0, hκ0, h1κ, hκ2]; ring_nf; rw [Complex.I_sq]; ring

/-- Outgoing spacetime gauge factor `\hat{\mathcal{Z}}(r) = exp(i ω r^*(r)) exp(-i m χ(r))`
(`L980`). -/
noncomputable def outgoingSpacetimeFactor (M a m : ℝ) (ω : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ω * kerrPaperTortoise M a r) *
    Complex.exp (-Complex.I * m * kerrAngularPhase M a r)
@[simp, grind =] theorem outgoingSpacetimeFactor_apply (M a m : ℝ) (ω : ℂ) (r : ℝ) :
    outgoingSpacetimeFactor M a m ω r = Complex.exp (Complex.I * ω * kerrPaperTortoise M a r) *
      Complex.exp (-Complex.I * m * kerrAngularPhase M a r) := by
  unfold outgoingSpacetimeFactor; rfl

private lemma hasDerivAt_outgoingSpacetimeFactor_raw {M a m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    HasDerivAt (outgoingSpacetimeFactor M a m ω)
      ((Complex.I * (ω * (kerrSigmaZero a r : ℂ) - a * m) /
        (kerrHorizonPoly M a r : ℂ)) * outgoingSpacetimeFactor M a m ω r) r := by
  have h1 := ((hasDerivAt_kerrPaperTortoise hM ha ha0 hr).ofReal_comp.const_mul
    (Complex.I * ω)).cexp
  have h2 := ((hasDerivAt_kerrAngularPhase hM ha ha0 hr).ofReal_comp.const_mul
    (-Complex.I * (m : ℂ))).cexp
  rw [show outgoingSpacetimeFactor M a m ω = fun x ↦
    Complex.exp (Complex.I * ω * kerrPaperTortoise M a x) *
      Complex.exp (-Complex.I * m * kerrAngularPhase M a x) from
    funext (outgoingSpacetimeFactor_apply M a m ω)]
  refine (h1.fun_mul h2).congr_deriv ?_; rw [kerrSigmaZero_apply]; push_cast; ring

private lemma kerr_factor_logDeriv_alg {M a s m : ℝ} (isIn : Bool) (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a
    ((if isIn then -2 * (s : ℂ) * ((r : ℂ) - M) - Complex.I * (ω * (kerrSigmaZero a r : ℂ) -
        a * m) else Complex.I * (ω * (kerrSigmaZero a r : ℂ) - a * m)) /
        (kerrHorizonPoly M a r : ℂ)) =
      heunNu rh κ ω (!isIn) / ((rh : ℂ) - rc) + heunMuC M a s m ω isIn / ((r : ℂ) - rc) +
        heunMuH M a s m ω isIn / ((r : ℂ) - rh) := by
  intro rh rc κ; dsimp only [rh, rc, κ]
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, h2M, hrc_eq, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  set d0 : ℂ := (r : ℂ) - outerHorizonRadius M a * kerrSpinRatio M a ^ 2
  set d1 : ℂ := (r : ℂ) - outerHorizonRadius M a
  have hd0 : d0 ≠ 0 := by
    dsimp only [d0]; rw [← hrc_eq]
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne
      ((innerHorizonRadius_lt_outerHorizonRadius hM ha).trans hr).ne')
  have hd1 : d1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hr.ne')
  have hM_eq : (M : ℂ) = outerHorizonRadius M a * (1 + kerrSpinRatio M a ^ 2) / 2 := by
    linear_combination (1 / 2 : ℂ) * h2M
  have hΔ : (kerrHorizonPoly M a r : ℂ) = d0 * d1 := by
    rw [kerrHorizonPoly_apply]; push_cast; rw [ha_eq, hM_eq]; dsimp only [d0, d1]; ring
  rw [hΔ, kerrSigmaZero_apply]; push_cast
  cases isIn <;>
    · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heunNu_true,
        heunNu_false, heunMuC_false, heunMuC_true, heunMuH_false, heunMuH_true]
      rw [ha_eq, hrc_eq, hocC, hohC, hkcC, hkhC]; try rw [hM_eq]
      rw [show (r : ℂ) - outerHorizonRadius M a * kerrSpinRatio M a ^ 2 = d0 from rfl]
      field_simp [hrh0, hκ0, h1κ, hκ2, hd0, hd1]; dsimp only [d0, d1]; ring

/-- Derivative of `outgoingSpacetimeFactor` on `r > r_h` matches `ν^+ / (r_h - r_c) +
μ_c^- / (r - r_c) + μ_h^- / (r - r_h)` (`L985`). -/
theorem hasDerivAt_outgoingSpacetimeFactor {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let L : ℂ := heunNu rh κ ω true / ((rh : ℂ) - rc) +
      heunMuC M a s m ω false / ((r : ℂ) - rc) + heunMuH M a s m ω false / ((r : ℂ) - rh)
    HasDerivAt (outgoingSpacetimeFactor M a m ω) (L * outgoingSpacetimeFactor M a m ω r) r :=
  (hasDerivAt_outgoingSpacetimeFactor_raw hM ha ha0 ω hr).congr_deriv (congrArg (· * _)
    (by simpa using kerr_factor_logDeriv_alg (s := s) (m := m) false hM ha ha0 ω hr))

private lemma heunZ_pos_sub_one {M a r : ℝ} (hM : 0 < M) (ha : |a| < M)
    (hr : outerHorizonRadius M a < r) :
    let dr := outerHorizonRadius M a - innerHorizonRadius M a
    0 < dr ∧ 0 < r - outerHorizonRadius M a ∧ 0 < r - innerHorizonRadius M a ∧
      heunZOfR M a r = (r - innerHorizonRadius M a) / dr ∧ 0 < heunZOfR M a r ∧
      heunZOfR M a r - 1 = (r - outerHorizonRadius M a) / dr ∧ 0 < heunZOfR M a r - 1 := by
  intro dr; have hlt := innerHorizonRadius_lt_outerHorizonRadius hM ha
  have hdr : 0 < dr := sub_pos.mpr hlt; have hrh := sub_pos.mpr hr
  have hrc := sub_pos.mpr (hlt.trans hr)
  have hz : heunZOfR M a r = (r - innerHorizonRadius M a) / dr := heunZOfR_apply M a r
  have hz1 : heunZOfR M a r - 1 = (r - outerHorizonRadius M a) / dr := by
    rw [hz]; field_simp [hdr.ne']; dsimp [dr]; ring
  exact ⟨hdr, hrh, hrc, hz, hz ▸ div_pos hrc hdr, hz1, hz1 ▸ div_pos hrh hdr⟩

private lemma cpow_eq_cexp_log {x : ℝ} (hx : 0 < x) (μ : ℂ) :
    (x : ℂ) ^ μ = Complex.exp (μ * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

private lemma log_one_sub_div {r x : ℝ} (hr : 0 < r) (hrx : 0 < r - x) :
    Real.log (1 - x / r) = Real.log (r - x) - Real.log r := by
  rw [show 1 - x / r = (r - x) / r by field_simp [hr.ne'], Real.log_div hrx.ne' hr.ne']

/-- Explicit power-product proportionality (`eq:Z_OutKerr`, `L985`) on `r > r_h`. -/
theorem outgoingSpacetimeFactor_eq_z_pow {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    let z : ℝ := heunZOfR M a r
    let c : ℂ := Complex.exp (Complex.I * ω *
      (innerHorizonRadius M a + 2 * M * Real.log (1 - κ ^ 2)))
    c ≠ 0 ∧ outgoingSpacetimeFactor M a m ω r =
      c * (Complex.exp (heunNu rh κ ω true * (z : ℂ)) *
        ((z : ℂ) - 1) ^ heunMuH M a s m ω false * (z : ℂ) ^ heunMuC M a s m ω false) := by
  intro rh κ z c; refine ⟨Complex.exp_ne_zero _, ?_⟩
  have hrh_pos := outerHorizonRadius_pos hM a; have hr_pos := hrh_pos.trans hr
  set dr : ℝ := rh - innerHorizonRadius M a
  obtain ⟨hdr_pos, hrh_sub, hrc_sub, hz_eq, hz_pos, hz1_eq, hz1_pos⟩ := heunZ_pos_sub_one hM ha hr
  have hdr_eq : dr = rh * (1 - κ ^ 2) := by
    change outerHorizonRadius M a - innerHorizonRadius M a = _
    rw [innerHorizonRadius_eq_kappa_sq hM ha]; dsimp only [rh, κ]; ring
  have h1κ_eq : 1 - κ ^ 2 = dr / rh := by rw [hdr_eq, mul_div_cancel_left₀ _ hrh_pos.ne']
  have hsum_κ : (1 / (2 * (outerSurfaceGravity M a : ℂ)) +
      1 / (2 * (innerSurfaceGravity M a : ℂ))) = 2 * (M : ℂ) := by
    exact_mod_cast (kerrTortoiseCoord_partial_fraction hM ha ha0 hrh_sub.ne' hrc_sub.ne'
      hr_pos.ne').1
  have hsum_Ω : ((horizonAngularVelocity M a : ℂ) / (2 * (outerSurfaceGravity M
      a : ℂ)) + (innerAngularVelocity M a : ℂ) / (2 * (innerSurfaceGravity M a : ℂ))) = 0 := by
    exact_mod_cast (kerrAngularPhase_partial_fraction hM ha ha0 hrh_sub.ne' hrc_sub.ne'
      hr_pos.ne').1
  have hr_eq : (r : ℂ) = (innerHorizonRadius M a : ℂ) + (dr : ℂ) * (z : ℂ) := by
    exact_mod_cast (show r = innerHorizonRadius M a + dr * z by
      change z = _ at hz_eq; rw [hz_eq]; field_simp [hdr_pos.ne']; ring)
  have hν_eq : heunNu rh κ ω true * (z : ℂ) = Complex.I * ω * (dr * z : ℝ) := by
    rw [heunNu_true]; dsimp only [rh, κ, dr]; rw [innerHorizonRadius_eq_kappa_sq hM ha]
    push_cast; ring
  rw [outgoingSpacetimeFactor_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    cpow_eq_cexp_log hz1_pos, cpow_eq_cexp_log hz_pos]
  simp only [c, ← Complex.exp_add]; congr 1
  rw [kerrPaperTortoise_apply, kerrAngularPhase_apply, Real.log_div hr_pos.ne' hrh_pos.ne',
    log_one_sub_div hr_pos hrh_sub, log_one_sub_div hr_pos hrc_sub, h1κ_eq,
    Real.log_div hdr_pos.ne' hrh_pos.ne', hz1_eq, Real.log_div hrh_sub.ne' hdr_pos.ne',
    show Real.log z = Real.log (r - innerHorizonRadius M a) - Real.log dr from by
      change Real.log (heunZOfR M a r) = _; rw [hz_eq, Real.log_div hrc_sub.ne' hdr_pos.ne'],
    heunMuH_false, heunMuC_false, hν_eq]
  push_cast; rw [hr_eq]
  linear_combination (Complex.I * ω * ((Real.log dr : ℂ) - (Real.log r : ℂ))) * hsum_κ -
    (Complex.I * m * ((Real.log dr : ℂ) - (Real.log r : ℂ))) * hsum_Ω

private lemma radial_log_deriv_chain {R φ g : ℝ → ℂ} {q : ℝ → ℂ} {q' : ℂ} {r : ℝ}
    (hφ : ∀ᶠ x in 𝓝 r, HasDerivAt φ (q x * φ x) x) (hq : HasDerivAt q q' r)
    (hg : ContDiffAt ℝ 2 g r) (hEq : ∀ x, R x = φ x * g x) :
    deriv R r = q r * φ r * g r + φ r * deriv g r ∧
      deriv (deriv R) r = (q' * φ r + q r * (q r * φ r)) * g r +
        2 * q r * φ r * deriv g r + φ r * deriv (deriv g) r := by
  have hg_ev : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ g x :=
    (hg.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (deriv g) r :=
    (hg.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hφ1 := hφ.self_of_nhds; have hg1 := hg_ev.self_of_nhds
  have hRfun : R = fun x ↦ φ x * g x := funext hEq
  have hdR_ev : deriv R =ᶠ[𝓝 r] fun x ↦ q x * φ x * g x + φ x * deriv g x := by
    filter_upwards [hφ, hg_ev] with x hxφ hxg; rw [hRfun]; exact (hxφ.fun_mul hxg.hasDerivAt).deriv
  have hddR := ((hq.fun_mul hφ1).fun_mul hg1.hasDerivAt).fun_add
    (hφ1.fun_mul hg2.hasDerivAt) |>.congr_of_eventuallyEq hdR_ev
  exact ⟨by rw [hRfun]; exact (hφ1.fun_mul hg1.hasDerivAt).deriv, hddR.deriv.trans (by ring)⟩

private lemma hd_kerrSigmaZero_shift (a m r : ℝ) (ω : ℂ) :
    HasDerivAt (fun x : ℝ ↦ Complex.I * (ω * (kerrSigmaZero a x : ℂ) - a * m))
      (2 * Complex.I * ω * r) r := by
  rw [kerrSigmaZero_def]
  exact (((((((hasDerivAt_pow 2 r).add_const (a ^ 2)).ofReal_comp).const_mul ω).sub_const
    _).const_mul Complex.I)).congr_deriv (by push_cast; ring)

/-- Exact radial ODE gauge equivalence for outgoing Kerr coordinates (`L956–L960`, `L980`). -/
theorem radialTeukolskyPaperOp_outgoing_equiv {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) {R RHat : ℝ → ℂ} {r : ℝ}
    (hr : outerHorizonRadius M a < r) (hR : ContDiffAt ℝ 2 RHat r)
    (hEq : ∀ x, R x = outgoingSpacetimeFactor M a m ω x * RHat x) :
    radialTeukolskyPaperOp M a s m ω Alm R r =
      outgoingSpacetimeFactor M a m ω r * radialOutKerrOp M a s m ω Alm RHat r := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  obtain ⟨hd1, hd2⟩ := radial_log_deriv_chain
    ((eventually_gt_nhds hr).mono fun _ hx ↦ hasDerivAt_outgoingSpacetimeFactor_raw hM ha ha0 ω hx)
    ((hd_kerrSigmaZero_shift a m r ω).div (hd_kerrHorizonPoly M a r).ofReal_comp hΔC) hR hEq
  rw [radialTeukolskyPaperOp_apply, radialOutKerrOp_apply, hEq r, hd1, hd2]
  field_simp [hΔC]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]; push_cast
  ring_nf; rw [Complex.I_sq]; ring

/-! ### 4. Ingoing Kerr Coordinates, Boosted Tetrad, Symmetry PDE, Radial Bridge (`L993–L1027`) -/

/-- Boyer–Lindquist `(t, r, θ, φ)` from ingoing Kerr `(v, r, θ, φ̌)` (`eq:InKerr`, `L993`). -/
noncomputable def ingoingBLOfCheck (M a v r θ φCheck : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (v - kerrPaperTortoise M a r, r, θ, φCheck - kerrAngularPhase M a r)
@[simp, grind =] theorem ingoingBLOfCheck_apply (M a v r θ φCheck : ℝ) :
    ingoingBLOfCheck M a v r θ φCheck = (v - kerrPaperTortoise M a r, r, θ,
      φCheck - kerrAngularPhase M a r) := by unfold ingoingBLOfCheck; rfl

/-- Unboosted outgoing Kinnersley null vector `ℓ_+^{\check{μ}}` in ingoing Kerr (`L997`). -/
noncomputable def ingoingRawLPlus (M a r : ℝ) : Fin 4 → ℝ :=
  ![2 * kerrSigmaZero a r / kerrHorizonPoly M a r, 1, 0,
    2 * a / kerrHorizonPoly M a r]
@[simp, grind =] theorem ingoingRawLPlus_apply (M a r : ℝ) (i : Fin 4) :
    ingoingRawLPlus M a r i = ![2 * kerrSigmaZero a r / kerrHorizonPoly M a r, 1, 0,
      2 * a / kerrHorizonPoly M a r] i := by unfold ingoingRawLPlus; rfl

/-- Unboosted ingoing Kinnersley null vector `ℓ_-^{\check{μ}}` in ingoing Kerr (`L997`). -/
noncomputable def ingoingRawLMinus (M a r θ : ℝ) : Fin 4 → ℝ :=
  ![0, -kerrHorizonPoly M a r / (2 * kerrRadialSigma a r θ), 0, 0]
@[simp, grind =] theorem ingoingRawLMinus_apply (M a r θ : ℝ) (i : Fin 4) :
    ingoingRawLMinus M a r θ i = ![0, -kerrHorizonPoly M a r /
      (2 * kerrRadialSigma a r θ), 0, 0] i := by unfold ingoingRawLMinus; rfl

/-- Boosted outgoing null vector `\check{ℓ}_+ = Δ ℓ_+^{\check{a}}` (`L1002`). -/
noncomputable def ingoingBoostedLPlus (M a r : ℝ) : Fin 4 → ℝ :=
  ![2 * kerrSigmaZero a r, kerrHorizonPoly M a r, 0, 2 * a]
@[simp, grind =] theorem ingoingBoostedLPlus_apply (M a r : ℝ) (i : Fin 4) :
    ingoingBoostedLPlus M a r i = ![2 * kerrSigmaZero a r, kerrHorizonPoly M a r, 0,
      2 * a] i := by unfold ingoingBoostedLPlus; rfl

/-- Boosted ingoing null vector `\check{ℓ}_- = Δ^{-1} ℓ_-^{\check{a}}` (`L1002`). -/
noncomputable def ingoingBoostedLMinus (a r θ : ℝ) : Fin 4 → ℝ :=
  ![0, -1 / (2 * kerrRadialSigma a r θ), 0, 0]
@[simp, grind =] theorem ingoingBoostedLMinus_apply (a r θ : ℝ) (i : Fin 4) :
    ingoingBoostedLMinus a r θ i = ![0, -1 / (2 * kerrRadialSigma a r θ), 0, 0] i := by
  unfold ingoingBoostedLMinus; rfl

/-- Jacobian pushforward along `(t,r,θ,φ) ↦ (v,r,θ,φ̌)` (`L997`) and boost scaling (`L1002`). -/
theorem ingoingKinnersley_pushforward_and_boost {M a r θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) (hSig : kerrRadialSigma a r θ ≠ 0) :
    let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
      ![1, deriv (kerrPaperTortoise M a) r, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, deriv (kerrAngularPhase M a) r, 0, 1]]
    J *ᵥ kinnersleyLPlus M a r = ingoingRawLPlus M a r ∧
      J *ᵥ kinnersleyLMinus M a r θ = ingoingRawLMinus M a r θ ∧
      kerrHorizonPoly M a r • ingoingRawLPlus M a r = ingoingBoostedLPlus M a r ∧
      (kerrHorizonPoly M a r)⁻¹ • ingoingRawLMinus M a r θ =
        ingoingBoostedLMinus a r θ := by
  intro J; have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔ := (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  have hdr := (hasDerivAt_kerrPaperTortoise hM ha ha0 hr).deriv
  have hdχ := (hasDerivAt_kerrAngularPhase hM ha ha0 hr).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdr, hdχ] <;>
      · field_simp [hΔ]; ring
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdr, hdχ,
      -kerrRadialSigma_apply] <;> · field_simp [hΔ, hSig]; ring
  · ext i; fin_cases i <;> simp <;> field_simp [hΔ]
  · ext i; fin_cases i <;> simp [-kerrRadialSigma_apply];
      field_simp [hΔ, hSig]

/-- Horizon regularity and generator property (`L1004`) for the boosted ingoing Kerr tetrad. -/
theorem ingoingKinnersley_horizon_regular {M a θ : ℝ} (hM : 0 < M) (ha : |a| < M)
    (hSig_c : kerrRadialSigma a (innerHorizonRadius M a) θ ≠ 0) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    (ingoingBoostedLPlus M a rh 1 = 0 ∧ ingoingBoostedLPlus M a rh 0 ≠ 0) ∧
      (ingoingBoostedLPlus M a rc 1 = 0 ∧ ingoingBoostedLPlus M a rc 0 ≠ 0) ∧
      (ingoingBoostedLMinus a rh θ 1 ≠ 0 ∧ ingoingBoostedLMinus a rh θ 0 = 0) ∧
      (ingoingBoostedLMinus a rc θ 1 ≠ 0 ∧ ingoingBoostedLMinus a rc θ 0 = 0) := by
  intro rh rc; have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hSig_h : kerrRadialSigma a rh θ ≠ 0 := (kerrRadialSigma_outer_pos hM θ).ne'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, by simp⟩, ⟨?_, by simp⟩⟩
  · rw [ingoingBoostedLPlus_apply, Matrix.cons_val_one,
      kerrHorizonPoly_outerHorizonRadius ha2]; simp
  · rw [ingoingBoostedLPlus_apply, Matrix.cons_val_zero]
    exact mul_ne_zero (by norm_num) (kerrSigmaZero_pos_of_rad hSig_h).ne'
  · rw [ingoingBoostedLPlus_apply, Matrix.cons_val_one,
      kerrHorizonPoly_innerHorizonRadius ha2]; simp
  · rw [ingoingBoostedLPlus_apply, Matrix.cons_val_zero]
    exact mul_ne_zero (by norm_num) (kerrSigmaZero_pos_of_rad hSig_c).ne'
  · rw [ingoingBoostedLMinus_apply, Matrix.cons_val_one]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hSig_h)
  · rw [ingoingBoostedLMinus_apply, Matrix.cons_val_one]
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hSig_c)

/-- Teukolsky master PDE operator in ingoing Kerr coordinates `(v, r, θ, φ̌)` (`L1013`), obtained
from `teukolskyOutKerrOp` under `∂_u → -∂_v`, `∂_{φ̂} → -∂_{φ̌}`, `s → -s`. -/
noncomputable def teukolskyInKerrOp (M a s : ℝ) (ΨCheck : ℝ → ℝ → ℝ → ℝ → ℂ)
    (v r θ φCheck : ℝ) : ℂ :=
  let sθ : ℂ := Real.sin θ; let cθ : ℂ := Real.cos θ / sθ
  (a : ℂ) ^ 2 * sθ ^ 2 * deriv (fun x ↦ deriv (fun y ↦ ΨCheck y r θ φCheck) x) v + 2 * a *
    (deriv (fun x ↦ deriv (fun y ↦ ΨCheck x r θ y) φCheck) v + deriv (fun x ↦ deriv (fun y ↦
    ΨCheck v x θ y) φCheck) r) + 2 * (kerrSigmaZero a r : ℂ) * deriv (fun x ↦ deriv (fun y ↦
    ΨCheck x y θ φCheck) r) v + 2 * (-Complex.I * a * s * Real.cos θ + r * (1 - 2 * s)) * deriv
    (fun x ↦ ΨCheck x r θ φCheck) v + (kerrHorizonPoly M a r : ℂ) * deriv (fun x ↦ deriv
    (fun y ↦ ΨCheck v y θ φCheck) x) r + 2 * (1 - (s : ℂ)) * ((r : ℂ) - M) * deriv (fun x ↦
    ΨCheck v x θ φCheck) r + deriv (fun x ↦ deriv (fun y ↦ ΨCheck v r y φCheck) x) θ + cθ *
    deriv (fun x ↦ ΨCheck v r x φCheck) θ + (1 / sθ ^ 2) * deriv (fun x ↦ deriv (fun y ↦
    ΨCheck v r θ y) x) φCheck + 2 * Complex.I * s * (Real.cos θ / sθ ^ 2) * deriv (fun x ↦
    ΨCheck v r θ x) φCheck - (-s : ℂ) * ((-s : ℂ) * cθ ^ 2 - 1) * ΨCheck v r θ φCheck
@[simp, grind =] theorem teukolskyInKerrOp_apply (M a s : ℝ) (ΨCheck : ℝ → ℝ → ℝ → ℝ → ℂ)
    (v r θ φCheck : ℝ) : teukolskyInKerrOp M a s ΨCheck v r θ φCheck =
      let sθ : ℂ := Real.sin θ; let cθ : ℂ := Real.cos θ / sθ
      (a : ℂ) ^ 2 * sθ ^ 2 * deriv (fun x ↦ deriv (fun y ↦ ΨCheck y r θ φCheck) x) v + 2 * a *
        (deriv (fun x ↦ deriv (fun y ↦ ΨCheck x r θ y) φCheck) v + deriv (fun x ↦ deriv (fun y ↦
        ΨCheck v x θ y) φCheck) r) + 2 * (kerrSigmaZero a r : ℂ) * deriv (fun x ↦ deriv (fun y ↦
        ΨCheck x y θ φCheck) r) v + 2 * (-Complex.I * a * s * Real.cos θ + r * (1 - 2 * s)) * deriv
        (fun x ↦ ΨCheck x r θ φCheck) v + (kerrHorizonPoly M a r : ℂ) * deriv (fun x ↦ deriv
        (fun y ↦ ΨCheck v y θ φCheck) x) r + 2 * (1 - (s : ℂ)) * ((r : ℂ) - M) * deriv (fun x ↦
        ΨCheck v x θ φCheck) r + deriv (fun x ↦ deriv (fun y ↦ ΨCheck v r y φCheck) x) θ + cθ *
        deriv (fun x ↦ ΨCheck v r x φCheck) θ + (1 / sθ ^ 2) * deriv (fun x ↦ deriv (fun y ↦
        ΨCheck v r θ y) x) φCheck + 2 * Complex.I * s * (Real.cos θ / sθ ^ 2) * deriv (fun x ↦
        ΨCheck v r θ x) φCheck - (-s : ℂ) * ((-s : ℂ) * cθ ^ 2 - 1) * ΨCheck v r θ φCheck := by
  unfold teukolskyInKerrOp; rfl

/-- Exact symmetry `∂_u → -∂_v`, `∂_{φ̂} → -∂_{φ̌}`, `s → -s` between `teukolskyInKerrOp` and
`teukolskyOutKerrOp` (`L1013`). -/
theorem teukolskyInKerrOp_eq_teukolskyOutKerrOp_neg (M a s : ℝ) (ΨCheck : ℝ → ℝ → ℝ → ℝ → ℂ)
    (v r θ φCheck : ℝ) :
    teukolskyInKerrOp M a s ΨCheck v r θ φCheck = teukolskyOutKerrOp M a (-s)
      (fun u r' θ' φHat ↦ ΨCheck (-u) r' θ' (-φHat)) (-v) r θ (-φCheck) := by
  have hn1 (g : ℝ → ℂ) (x : ℝ) : deriv (fun y ↦ g (-y)) (-x) = -deriv g x := by
    simpa using deriv_comp_neg g (-x)
  have hn2 (g : ℝ → ℂ) (x : ℝ) :
      deriv (fun u ↦ deriv (fun y ↦ g (-y)) u) (-x) = deriv (fun u ↦ deriv g u) x := by
    simp_rw [deriv_comp_neg g]; rw [deriv.fun_neg, deriv_comp_neg]; simp
  have huφ : deriv (fun x ↦ deriv (fun y ↦ ΨCheck (-x) r θ (-y)) (-φCheck)) (-v) =
      deriv (fun x ↦ deriv (fun y ↦ ΨCheck x r θ y) φCheck) v := by
    rw [show (fun x ↦ deriv (fun y ↦ ΨCheck (-x) r θ (-y)) (-φCheck)) = fun x ↦
      -deriv (fun y ↦ ΨCheck (-x) r θ y) φCheck from funext fun x ↦ hn1 _ φCheck, deriv.fun_neg,
      deriv_comp_neg (fun x ↦ deriv (fun y ↦ ΨCheck x r θ y) φCheck), neg_neg, neg_neg]
  have hrφ : deriv (fun x ↦ deriv (fun y ↦ ΨCheck v x θ (-y)) (-φCheck)) r =
      -deriv (fun x ↦ deriv (fun y ↦ ΨCheck v x θ y) φCheck) r := by
    rw [show (fun x ↦ deriv (fun y ↦ ΨCheck v x θ (-y)) (-φCheck)) = fun x ↦
      -deriv (fun y ↦ ΨCheck v x θ y) φCheck from funext fun x ↦ hn1 _ φCheck, deriv.fun_neg]
  rw [teukolskyInKerrOp_apply, teukolskyOutKerrOp_apply]; simp only [neg_neg]
  rw [hn1 (fun x ↦ ΨCheck x r θ φCheck) v, hn2 (fun x ↦ ΨCheck x r θ φCheck) v,
    hn1 (fun x ↦ ΨCheck v r θ x) φCheck, hn2 (fun x ↦ ΨCheck v r θ x) φCheck, huφ, hrφ,
    hn1 (fun x ↦ deriv (fun y ↦ ΨCheck x y θ φCheck) r) v]; push_cast; ring

private lemma kerr_rpow_second_deriv {M a r : ℝ} (p : ℝ) (hΔ : 0 < kerrHorizonPoly M a r) :
    let ρ : ℝ → ℂ := fun x ↦ ((kerrHorizonPoly M a x ^ p : ℝ) : ℂ)
    let q : ℝ → ℂ := fun x ↦ 2 * (p : ℂ) * ((x : ℂ) - M) / (kerrHorizonPoly M a x : ℂ)
    (∀ᶠ x in 𝓝 r, DifferentiableAt ℝ ρ x) ∧ HasDerivAt ρ (q r * ρ r) r ∧
      HasDerivAt (deriv ρ) ((2 * (p : ℂ) * (kerrHorizonPoly M a r : ℂ) +
        4 * (p : ℂ) * ((p : ℂ) - 1) * ((r : ℂ) - M) ^ 2) /
        (kerrHorizonPoly M a r : ℂ) ^ 2 * ρ r) r := by
  intro ρ q; have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hρ_ev : ∀ᶠ x in 𝓝 r, HasDerivAt ρ (q x * ρ x) x := by
    filter_upwards [continuousAt_const.eventually_lt (hd_kerrHorizonPoly M a r).continuousAt hΔ]
      with x hx
    refine (((hd_kerrHorizonPoly M a x).rpow_const (Or.inl hx.ne')).ofReal_comp).congr_deriv ?_
    rw [Real.rpow_sub hx, Real.rpow_one]; dsimp only [q, ρ]; push_cast; ring
  have hρ1 := hρ_ev.self_of_nhds
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * (p : ℂ) * ((x : ℂ) - M)) (2 * (p : ℂ)) r := by
    simpa using (((hasDerivAt_id r).ofReal_comp.sub_const (M : ℂ)).const_mul (2 * (p : ℂ)))
  have hq1 : HasDerivAt q (2 * (p : ℂ) * ((kerrHorizonPoly M a r : ℂ) -
      2 * ((r : ℂ) - M) ^ 2) / (kerrHorizonPoly M a r : ℂ) ^ 2) r :=
    (hnum.div (hd_kerrHorizonPoly M a r).ofReal_comp hΔC).congr_deriv (by push_cast; ring)
  refine ⟨hρ_ev.mono fun _ hx ↦ hx.differentiableAt, hρ1, ?_⟩
  refine ((hq1.fun_mul hρ1).congr_of_eventuallyEq (hρ_ev.mono fun _ hx ↦ hx.deriv)).congr_deriv ?_
  dsimp only [q]; field_simp [hΔC]; ring

/-- Exact PDE equivalence (`eq:InKerr_MasterFunc`, `L1011–L1013`): for
`ΨCheck(v, r, θ, φ̌) = Δ(r)^s * Ψ(v - r^*(r), r, θ, φ̌ - χ(r))` on `r > r_h` with `Ψ` jointly
`C^2`, `teukolskyInKerrOp` equals `Δ(r)^s * teukolskyBLOp`. -/
theorem teukolskyInKerrOp_eq_teukolskyBLOp {M a s v r θ φCheck : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (hr : outerHorizonRadius M a < r) (hs : Real.sin θ ≠ 0)
    {Ψ ΨCheck : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hΨ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ingoingBLOfCheck M a v r θ φCheck))
    (hEq : ∀ v' r' θ' φ', ΨCheck v' r' θ' φ' =
      ((kerrHorizonPoly M a r' ^ s : ℝ) : ℂ) *
        Ψ (v' - kerrPaperTortoise M a r') r' θ' (φ' - kerrAngularPhase M a r')) :
    teukolskyInKerrOp M a s ΨCheck v r θ φCheck =
      ((kerrHorizonPoly M a r ^ s : ℝ) : ℂ) *
        teukolskyBLOp M a s Ψ (v - kerrPaperTortoise M a r) r θ
          (φCheck - kerrAngularPhase M a r) := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔ_pos := kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  obtain ⟨hf_ev, hf', hg_ev, hg'⟩ := kerr_shift_second_derivs hM ha ha0 hr
  obtain ⟨hρ_ev, hρ1, hρ2⟩ := kerr_rpow_second_deriv (M := M) (a := a) s hΔ_pos
  rw [ingoingBLOfCheck_apply] at hΨ
  have hΨ' : ContDiffAt ℝ 2 (fun p : R4 ↦ Ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (v + -kerrPaperTortoise M a r, r, θ, φCheck + -kerrAngularPhase M a r) := by
    simpa only [← sub_eq_add_neg] using hΨ
  obtain ⟨ht1, hr1, hθ1, hφ1, htt, htφ, hφφ, hrr, hθθ⟩ := bl_partials_from_shift hΨ
  obtain ⟨hv1, hvr1, hvθ1, hvφ1, hvv, hvφ, hrφ, hvr, hrr_c, hθθ_c, hφφ_c⟩ :=
    scaled_shift_partials hΨ' (hf_ev.mono fun x hx ↦ hx.neg) hf'.neg
      (hg_ev.mono fun x hx ↦ hx.neg) hg'.neg hρ_ev hρ1 hρ2
      (fun v' r' θ' φ' ↦ by simp only [Pi.neg_apply, ← sub_eq_add_neg]; exact hEq v' r' θ' φ')
  obtain ⟨hD₁v, hD₁a, hD₂_v3, hD₂_0v, hD₂_vv⟩ := sndFDeriv_shift_expand
    (hΨ'.isSymmSndFDerivAt (by simp))
    (-((r ^ 2 + a ^ 2) / kerrHorizonPoly M a r)) (-(a / kerrHorizonPoly M a r))
    (-(-2 * M * (r ^ 2 - a ^ 2) / kerrHorizonPoly M a r ^ 2))
    (-(-2 * a * (r - M) / kerrHorizonPoly M a r ^ 2))
  simp only [Pi.neg_apply, ← sub_eq_add_neg] at *
  rw [teukolskyInKerrOp_apply, teukolskyBLOp_apply, hEq v r θ φCheck, hv1, hvr1, hvθ1, hvφ1, hvv,
    hvφ, hrφ, hvr, hrr_c, hθθ_c, hφφ_c, ht1, hr1, hθ1, hφ1, htt, htφ, hφφ, hrr, hθθ, hD₁v, hD₁a,
    hD₂_v3, hD₂_0v, hD₂_vv]
  push_cast; field_simp [hΔC, hsC]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
  push_cast; ring

/-- Angular operator symmetry under `(s, m, ω, Alm) ↦ (-s, -m, -ω, Alm + 2s)` (`L1013`). -/
theorem angularTeukolskyOp_neg_symm (a s m : ℝ) (ω Alm : ℂ) (S : ℝ → ℂ) (θ : ℝ) :
    angularTeukolskyOp a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) S θ =
      angularTeukolskyOp a s m ω Alm S θ := by
  rw [angularTeukolskyOp_apply, angularTeukolskyOp_apply]; push_cast; ring_nf

/-- Ingoing Kerr radial Teukolsky ODE operator (`L1013`), obtained from `radialOutKerrOp` under
`(s, m, ω, Alm) ↦ (-s, -m, -ω, Alm + 2s)`. -/
noncomputable def radialInKerrOp (M a s m : ℝ) (ω Alm : ℂ) (RCheck : ℝ → ℂ) (r : ℝ) : ℂ :=
  radialOutKerrOp M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) RCheck r
@[simp, grind =] theorem radialInKerrOp_apply (M a s m : ℝ) (ω Alm : ℂ) (RCheck : ℝ → ℂ)
    (r : ℝ) : radialInKerrOp M a s m ω Alm RCheck r =
      radialOutKerrOp M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) RCheck r := by
  unfold radialInKerrOp; rfl

/-- Frequency-domain separation of variables in ingoing Kerr coordinates (`L1013`). -/
theorem teukolskyInKerrOp_sep_mode {M a s m : ℝ} {ω Alm : ℂ} {RCheck S : ℝ → ℂ}
    {v r θ φCheck : ℝ} (hs : Real.sin θ ≠ 0) (hR : ContDiffAt ℝ 2 RCheck r)
    (hS : ContDiffAt ℝ 2 S θ) :
    let ΨCheck : ℝ → ℝ → ℝ → ℝ → ℂ := fun v' r' θ' φ' ↦ Complex.exp (-Complex.I * ω * (v' : ℂ)) *
      Complex.exp (Complex.I * (m : ℂ) * (φ' : ℂ)) * RCheck r' * S θ'
    teukolskyInKerrOp M a s ΨCheck v r θ φCheck =
      Complex.exp (-Complex.I * ω * (v : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (φCheck : ℂ)) *
        (RCheck r * angularTeukolskyOp a s m ω Alm S θ +
          radialInKerrOp M a s m ω Alm RCheck r * S θ) := by
  intro ΨCheck; rw [teukolskyInKerrOp_eq_teukolskyOutKerrOp_neg]
  have hmode : (fun (u r' θ' φHat : ℝ) ↦ ΨCheck (-u) r' θ' (-φHat)) =
      fun (u r' θ' φHat : ℝ) ↦ Complex.exp (-Complex.I * (-ω) * (u : ℂ)) *
        Complex.exp (Complex.I * ((-m : ℝ) : ℂ) * (φHat : ℂ)) * RCheck r' * S θ' := by
    ext u r' θ' φHat; dsimp [ΨCheck]; push_cast; ring_nf
  rw [hmode, teukolskyOutKerrOp_sep_mode (Alm := Alm + 2 * (s : ℂ)) hs hR hS,
    angularTeukolskyOp_neg_symm, ← radialInKerrOp_apply]; push_cast; ring_nf

/-- Generic CHE coefficient tuple for `radialInKerrOp` (`L1013–L1015`). -/
noncomputable def ingoingCheCoeffs (M a s m : ℝ) (ω Alm : ℂ) : GenericCheCoeffs :=
  outgoingCheCoeffs M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ))
@[simp, grind =] theorem ingoingCheCoeffs_apply (M a s m : ℝ) (ω Alm : ℂ) :
    ingoingCheCoeffs M a s m ω Alm =
      outgoingCheCoeffs M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) := by unfold ingoingCheCoeffs; rfl

/-- Complex continuation of `radialInKerrOp` acting on `RCheck : ℂ → ℂ`. -/
noncomputable def radialInKerrComplexOp (M a s m : ℝ) (ω Alm : ℂ) (RCheck : ℂ → ℂ)
    (r : ℂ) : ℂ :=
  radialOutKerrComplexOp M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) RCheck r
@[simp, grind =] theorem radialInKerrComplexOp_apply (M a s m : ℝ) (ω Alm : ℂ) (RCheck : ℂ → ℂ)
    (r : ℂ) : radialInKerrComplexOp M a s m ω Alm RCheck r =
      radialOutKerrComplexOp M a (-s) (-m) (-ω) (Alm + 2 * (s : ℂ)) RCheck r := by
  unfold radialInKerrComplexOp; rfl

/-- Dividing `radialInKerrComplexOp` by `Δ(r)` is equivalent on `S \ {r_c, r_h}` to
`IsGenericCheSolOn (ingoingCheCoeffs M a s m ω Alm) RCheck S`. -/
theorem radialInKerrComplexOp_eq_zero_iff_genericChe {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) (RCheck : ℂ → ℂ) (S : Set ℂ) :
    (∀ r ∈ S \ {(innerHorizonRadius M a : ℂ), (outerHorizonRadius M a : ℂ)},
      DifferentiableAt ℂ RCheck r ∧ DifferentiableAt ℂ (deriv RCheck) r ∧
        radialInKerrComplexOp M a s m ω Alm RCheck r = 0) ↔
      IsGenericCheSolOn (ingoingCheCoeffs M a s m ω Alm) RCheck S := by
  simp only [radialInKerrComplexOp_apply, ingoingCheCoeffs_apply]
  exact radialOutKerrComplexOp_eq_zero_iff_genericChe hM ha ha0 (-ω) (Alm + 2 * (s : ℂ)) RCheck S

private lemma kerr_outIn_shomotopic_bridge (isIn : Bool) {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    let q := shomotopicCoeffs (if isIn then ingoingCheCoeffs M a s m ω Alm
      else outgoingCheCoeffs M a s m ω Alm) 0 0 0
    q = shomotopicCoeffs (teukolskyCheCoeffs rh κ s m ω Alm)
          (heunMuC M a s m ω isIn) (heunMuH M a s m ω isIn) (heunNu rh κ ω (!isIn)) ∧
      canonicalOfHomotopic q =
        table1CanonicalCoeffs (if isIn then .ppm else .mmp) M a s m ω Alm := by
  intro rh κ q
  obtain ⟨hrh0, hκ0, h1κ, hκ2, ha_eq, _, hrc_eq, hocC, hohC, hkcC, hkhC⟩ :=
    kerr_complex_rates_setup hM ha ha0
  have hkc0 : (innerSurfaceGravity M a : ℂ) ≠ 0 := by
    rw [hkcC]; exact div_ne_zero (neg_ne_zero.mpr h1κ)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hrh0) (pow_ne_zero 2 hκ0)) hκ2)
  have hkh0 : (outerSurfaceGravity M a : ℂ) ≠ 0 := by
    rw [hkhC]; exact div_ne_zero h1κ (mul_ne_zero (mul_ne_zero (by norm_num) hrh0) hκ2)
  obtain ⟨hC0, hC1⟩ := kerr_outIn_C_alg (s := (s : ℂ)) (m := (m : ℂ)) (ω := ω) (Alm := Alm)
    hrh0 hκ0 h1κ hκ2 ha_eq hocC hohC hkcC hkhC isIn
  have hsub : (outerHorizonRadius M a : ℂ) - outerHorizonRadius M a *
      kerrSpinRatio M a ^ 2 = outerHorizonRadius M a * (1 - kerrSpinRatio M a ^ 2) := by
    ring
  let cfg : HeunConfig := if isIn then .ppm else .mmp
  have hBD := teukolskyCanonical_eq_table1 cfg (s := s) (m := m) hM ha ha0 ω Alm
  have hcfg : cfg.isMuCPlus = isIn ∧ cfg.isMuHPlus = isIn ∧ cfg.isNuPlus = !isIn := by
    cases isIn <;> decide
  rw [hcfg.1, hcfg.2.1, hcfg.2.2] at hBD
  have hB0 : q.B₀ = 0 := by cases isIn <;> simp [q, shomotopicCoeffs_B₀]
  have hB1 : q.B₁ = 0 := by cases isIn <;> simp [q, shomotopicCoeffs_B₁]
  have hD0 : q.D = 0 := by cases isIn <;> simp [q, shomotopicCoeffs_D]
  have hq : q = shomotopicCoeffs (teukolskyCheCoeffs rh κ s m ω Alm)
      (heunMuC M a s m ω isIn) (heunMuH M a s m ω isIn) (heunNu rh κ ω (!isIn)) := by
    ext
    · cases isIn <;> rfl
    · cases isIn <;> rfl
    · cases isIn
      · simp only [q, shomotopicCoeffs_A₀, Bool.false_eq_true, ↓reduceIte, outgoingCheCoeffs_A₀,
          teukolskyCheCoeffs_A₀, heunMuC_false, mul_zero, add_zero]; field_simp [hkc0]; ring
      · simp only [q, shomotopicCoeffs_A₀, ↓reduceIte, ingoingCheCoeffs_apply, outgoingCheCoeffs_A₀,
          teukolskyCheCoeffs_A₀, heunMuC_true, mul_zero, add_zero]
        push_cast; field_simp [hkc0]; ring
    · cases isIn
      · simp only [q, shomotopicCoeffs_A₁, Bool.false_eq_true, ↓reduceIte, outgoingCheCoeffs_A₁,
          teukolskyCheCoeffs_A₁, heunMuH_false, mul_zero, add_zero]; field_simp [hkh0]; ring
      · simp only [q, shomotopicCoeffs_A₁, ↓reduceIte, ingoingCheCoeffs_apply, outgoingCheCoeffs_A₁,
          teukolskyCheCoeffs_A₁, heunMuH_true, mul_zero, add_zero]
        push_cast; field_simp [hkh0]; ring
    · exact hB0.trans hBD.1.symm
    · exact hB1.trans hBD.2.1.symm
    · cases isIn
      · simp only [q, shomotopicCoeffs_C₀, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          outgoingCheCoeffs_C₀, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_C₀,
          teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁, teukolskyCheCoeffs_A₀,
          teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_E, teukolskyCheC_false, heunMuC_false,
          heunMuH_false, heunNu_true, mul_zero, zero_mul, add_zero, sub_zero]
        rw [hrc_eq, hsub]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hC0
        linear_combination hC0
      · simp only [q, shomotopicCoeffs_C₀, Bool.not_true, ↓reduceIte, ingoingCheCoeffs_apply,
          outgoingCheCoeffs_C₀, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_C₀,
          teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁, teukolskyCheCoeffs_A₀,
          teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_E, teukolskyCheC_false, heunMuC_true,
          heunMuH_true, heunNu_false, mul_zero, zero_mul, add_zero, sub_zero]; push_cast
        rw [hrc_eq, hsub]; simp only [↓reduceIte, neg_one_mul] at hC0
        linear_combination hC0
    · cases isIn
      · simp only [q, shomotopicCoeffs_C₁, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          outgoingCheCoeffs_C₁, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_C₁,
          teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁, teukolskyCheCoeffs_A₀,
          teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_E, teukolskyCheC_true, heunMuC_false,
          heunMuH_false, heunNu_true, mul_zero, zero_mul, add_zero]
        rw [hrc_eq, hsub]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hC1
        linear_combination hC1
      · simp only [q, shomotopicCoeffs_C₁, Bool.not_true, ↓reduceIte, ingoingCheCoeffs_apply,
          outgoingCheCoeffs_C₁, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_C₁,
          teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁, teukolskyCheCoeffs_A₀,
          teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_E, teukolskyCheC_true, heunMuC_true,
          heunMuH_true, heunNu_false, mul_zero, zero_mul, add_zero]; push_cast
        rw [hrc_eq, hsub]; simp only [↓reduceIte, neg_one_mul] at hC1
        linear_combination hC1
    · exact hD0.trans hBD.2.2.1.symm
    · cases isIn
      · simp only [q, shomotopicCoeffs_E, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          outgoingCheCoeffs_E, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_E,
          heunNu_true, mul_zero, zero_mul, add_zero, zero_add]; rw [hrc_eq]; ring
      · simp only [q, shomotopicCoeffs_E, Bool.not_true, ↓reduceIte, ingoingCheCoeffs_apply,
          outgoingCheCoeffs_E, outgoingCheCoeffs_y₀, outgoingCheCoeffs_y₁, teukolskyCheCoeffs_E,
          heunNu_false, mul_zero, zero_mul, add_zero, zero_add]; rw [hrc_eq]; ring
  exact ⟨hq, hq ▸ hBD.2.2.2⟩

/-- Affine rescaling `z = (r - r_c)/(r_h - r_c)` of `outgoingCheCoeffs` (`μ_c = μ_h = ν = 0`)
equals the `(--+)` `s`-homotopic transformation of `teukolskyCheCoeffs` (`eq:HeunR_+-+`). -/
theorem outgoingCheCoeffs_eq_shomotopic_mmp {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    let q := shomotopicCoeffs (outgoingCheCoeffs M a s m ω Alm) 0 0 0
    q = shomotopicCoeffs (teukolskyCheCoeffs rh κ s m ω Alm)
          (heunMuC M a s m ω false) (heunMuH M a s m ω false) (heunNu rh κ ω true) ∧
      canonicalOfHomotopic q = table1CanonicalCoeffs .mmp M a s m ω Alm := by
  simpa using kerr_outIn_shomotopic_bridge (s := s) (m := m) false hM ha ha0 ω Alm

/-- Affine rescaling `z = (r - r_c)/(r_h - r_c)` of `ingoingCheCoeffs` (`μ_c = μ_h = ν = 0`)
equals the `(++-)` `s`-homotopic transformation of `teukolskyCheCoeffs` (`L1015`). -/
theorem ingoingCheCoeffs_eq_shomotopic_ppm {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) :
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    let q := shomotopicCoeffs (ingoingCheCoeffs M a s m ω Alm) 0 0 0
    q = shomotopicCoeffs (teukolskyCheCoeffs rh κ s m ω Alm)
          (heunMuC M a s m ω true) (heunMuH M a s m ω true) (heunNu rh κ ω false) ∧
      canonicalOfHomotopic q = table1CanonicalCoeffs .ppm M a s m ω Alm := by
  simpa using kerr_outIn_shomotopic_bridge (s := s) (m := m) true hM ha ha0 ω Alm

/-- Ingoing spacetime gauge factor `\check{\mathcal{Z}}(r) = Δ(r)^{-s} exp(-i ω r^*) exp(i m χ)`
(`L1019`). -/
noncomputable def ingoingSpacetimeFactor (M a s m : ℝ) (ω : ℂ) (r : ℝ) : ℂ :=
  ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ω * kerrPaperTortoise M a r) *
    Complex.exp (Complex.I * m * kerrAngularPhase M a r)
@[simp, grind =] theorem ingoingSpacetimeFactor_apply (M a s m : ℝ) (ω : ℂ) (r : ℝ) :
    ingoingSpacetimeFactor M a s m ω r = ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ω * kerrPaperTortoise M a r) *
      Complex.exp (Complex.I * m * kerrAngularPhase M a r) := by
  unfold ingoingSpacetimeFactor; rfl

private lemma ingoingSpacetimeFactor_eq_rpow_mul_out (M a s m : ℝ) (ω : ℂ) (r : ℝ) :
    ingoingSpacetimeFactor M a s m ω r = ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) *
      outgoingSpacetimeFactor M a (-m) (-ω) r := by
  rw [ingoingSpacetimeFactor_apply, outgoingSpacetimeFactor_apply]; push_cast; ring_nf

private lemma hasDerivAt_ingoingSpacetimeFactor_raw {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    HasDerivAt (ingoingSpacetimeFactor M a s m ω)
      (((-2 * (s : ℂ) * ((r : ℂ) - M) - Complex.I * (ω * (kerrSigmaZero a r : ℂ) - a * m)) /
        (kerrHorizonPoly M a r : ℂ)) * ingoingSpacetimeFactor M a s m ω r) r := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hpow := (kerr_rpow_second_deriv (M := M) (a := a) (-s)
    (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr)).2.1
  have hout := hasDerivAt_outgoingSpacetimeFactor_raw hM ha ha0 (-ω) (m := -m) hr
  rw [show ingoingSpacetimeFactor M a s m ω = fun x ↦
    ((kerrHorizonPoly M a x ^ (-s) : ℝ) : ℂ) * outgoingSpacetimeFactor M a (-m) (-ω) x
    from funext (ingoingSpacetimeFactor_eq_rpow_mul_out M a s m ω)]
  refine (hpow.fun_mul hout).congr_deriv ?_; push_cast; ring

/-- Derivative of `ingoingSpacetimeFactor` on `r > r_h` matches `ν^- / (r_h - r_c) +
μ_c^+ / (r - r_c) + μ_h^+ / (r - r_h)` (`L1024`). -/
theorem hasDerivAt_ingoingSpacetimeFactor {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a
    let L : ℂ := heunNu rh κ ω false / ((rh : ℂ) - rc) +
      heunMuC M a s m ω true / ((r : ℂ) - rc) + heunMuH M a s m ω true / ((r : ℂ) - rh)
    HasDerivAt (ingoingSpacetimeFactor M a s m ω) (L * ingoingSpacetimeFactor M a s m ω r) r :=
  (hasDerivAt_ingoingSpacetimeFactor_raw hM ha ha0 ω hr).congr_deriv (congrArg (· * _)
    (by simpa using kerr_factor_logDeriv_alg (s := s) (m := m) true hM ha ha0 ω hr))

/-- Explicit power-product proportionality (`eq:Z_InKerr`, `L1024`) on `r > r_h`. -/
theorem ingoingSpacetimeFactor_eq_z_pow {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M) (ha0 : a ≠ 0)
    (ω : ℂ) {r : ℝ} (hr : outerHorizonRadius M a < r) :
    let rh := outerHorizonRadius M a; let rc := innerHorizonRadius M a
    let κ := kerrSpinRatio M a; let z : ℝ := heunZOfR M a r
    let c : ℂ := (((rh - rc) ^ (-2 * s) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ω * (rc + 2 * M * Real.log (1 - κ ^ 2)))
    c ≠ 0 ∧ ingoingSpacetimeFactor M a s m ω r =
      c * (Complex.exp (heunNu rh κ ω false * (z : ℂ)) *
        ((z : ℂ) - 1) ^ heunMuH M a s m ω true * (z : ℂ) ^ heunMuC M a s m ω true) := by
  intro rh rc κ z c; set dr : ℝ := rh - rc
  obtain ⟨hdr_pos, _, _, hz_eq, hz_pos, hz1_eq, hz1_pos⟩ := heunZ_pos_sub_one hM ha hr
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔ_pos := kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr
  have hΔ_eq : kerrHorizonPoly M a r = dr * dr * z * (z - 1) := by
    rw [kerrHorizonPoly_eq_mul_roots ha2 r]; change (r - rh) * (r - rc) = _
    change z - 1 = _ at hz1_eq; change z = _ at hz_eq; rw [hz1_eq, hz_eq]
    field_simp [hdr_pos.ne']; ring
  have hpowΔ : ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) =
      (((dr ^ (-2 * s) : ℝ) : ℂ) * Complex.exp ((-s : ℂ) * (Real.log (z - 1) : ℂ)) *
        Complex.exp ((-s : ℂ) * (Real.log z : ℂ))) := by
    rw [Real.rpow_def_of_pos hΔ_pos, Real.rpow_def_of_pos hdr_pos, Complex.ofReal_exp,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, hΔ_eq,
      Real.log_mul (mul_ne_zero (mul_ne_zero hdr_pos.ne' hdr_pos.ne') hz_pos.ne') hz1_pos.ne',
      Real.log_mul (mul_ne_zero hdr_pos.ne' hdr_pos.ne') hz_pos.ne',
      Real.log_mul hdr_pos.ne' hdr_pos.ne']; congr 1; push_cast; ring
  obtain ⟨_, hout⟩ := outgoingSpacetimeFactor_eq_z_pow (s := s) hM ha ha0 (-ω) (m := -m) hr
  have hpow1 : ((z : ℂ) - 1) ^ heunMuH M a s (-m) (-ω) false *
      Complex.exp ((-s : ℂ) * (Real.log (z - 1) : ℂ)) = ((z : ℂ) - 1) ^ heunMuH M a s m ω true := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, cpow_eq_cexp_log hz1_pos,
      cpow_eq_cexp_log hz1_pos, ← Complex.exp_add]; congr 1
    rw [heunMuH_false, heunMuH_true]; push_cast; ring
  have hpow2 : (z : ℂ) ^ heunMuC M a s (-m) (-ω) false *
      Complex.exp ((-s : ℂ) * (Real.log z : ℂ)) = (z : ℂ) ^ heunMuC M a s m ω true := by
    rw [cpow_eq_cexp_log hz_pos, cpow_eq_cexp_log hz_pos, ← Complex.exp_add]; congr 1
    rw [heunMuC_false, heunMuC_true]; push_cast; ring
  have hnu : heunNu rh κ (-ω) true = heunNu rh κ ω false := by rw [heunNu_true, heunNu_false]; ring
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hdr_pos _).ne')
    (Complex.exp_ne_zero _), ?_⟩
  rw [ingoingSpacetimeFactor_eq_rpow_mul_out, hpowΔ, hout, ← hpow1, ← hpow2, ← hnu]
  dsimp only [c, dr, rc, κ, rh, z]; ring_nf

/-- Exact radial ODE gauge equivalence for ingoing Kerr coordinates (`L1013–L1024`). -/
theorem radialTeukolskyPaperOp_ingoing_equiv {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ha0 : a ≠ 0) (ω Alm : ℂ) {R RCheck : ℝ → ℂ} {r : ℝ}
    (hr : outerHorizonRadius M a < r) (hR : ContDiffAt ℝ 2 RCheck r)
    (hEq : ∀ x, R x = ingoingSpacetimeFactor M a s m ω x * RCheck x) :
    radialTeukolskyPaperOp M a s m ω Alm R r =
      ingoingSpacetimeFactor M a s m ω r * radialInKerrOp M a s m ω Alm RCheck r := by
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ -2 * (s : ℂ) * ((x : ℂ) - M)) (-2 * (s : ℂ)) r := by
    simpa using (((hasDerivAt_id r).ofReal_comp.sub_const (M : ℂ)).const_mul (-2 * (s : ℂ)))
  obtain ⟨hd1', hd2'⟩ := radial_log_deriv_chain
    ((eventually_gt_nhds hr).mono fun _ hx ↦ hasDerivAt_ingoingSpacetimeFactor_raw hM ha ha0 ω hx)
    ((hd1.fun_sub (hd_kerrSigmaZero_shift a m r ω)).div
      (hd_kerrHorizonPoly M a r).ofReal_comp hΔC) hR hEq
  rw [radialTeukolskyPaperOp_apply, radialInKerrOp_apply, radialOutKerrOp_apply, hEq r, hd1', hd2']
  field_simp [hΔC]; rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]; push_cast
  ring_nf; rw [Complex.I_sq]; ring

/-! ### 5. Non-Vacuity Witness -/

/-- Intended-domain non-vacuity witness on rotating sub-extremal Kerr `M = 5, a = 3`
(`r_h = 9, r_c = 1, κ = 1/3`) at `r = 10, θ = π/4` with `s = -2, ω = 1/3, m = 2, A_{lm} = 5`:
all standing hypotheses hold jointly and both `(--+)` and `(++-)` equivalences apply. -/
theorem outgoingIngoingKerr_nonvacuity_witness :
    let M : ℝ := 5; let a : ℝ := 3; let s : ℝ := -2; let ω : ℂ := 1 / 3; let m : ℝ := 2
    let Alm : ℂ := 5; let r : ℝ := 10; let θ : ℝ := Real.pi / 4
    let rh := outerHorizonRadius M a; let κ := kerrSpinRatio M a
    0 < M ∧ |a| < M ∧ a ≠ 0 ∧ rh < r ∧ Real.sin θ ≠ 0 ∧
      kerrRadialSigma a r θ ≠ 0 ∧ 0 < kerrHorizonPoly M a r ∧
      canonicalOfHomotopic (shomotopicCoeffs (outgoingCheCoeffs M a s m ω Alm) 0 0 0) =
        table1CanonicalCoeffs .mmp M a s m ω Alm ∧
      canonicalOfHomotopic (shomotopicCoeffs (ingoingCheCoeffs M a s m ω Alm) 0 0 0) =
        table1CanonicalCoeffs .ppm M a s m ω Alm ∧
      (∃ cOut ≠ 0, outgoingSpacetimeFactor M a m ω r =
        cOut * (Complex.exp (heunNu rh κ ω true * (heunZOfR M a r : ℂ)) *
          ((heunZOfR M a r : ℂ) - 1) ^ heunMuH M a s m ω false *
          (heunZOfR M a r : ℂ) ^ heunMuC M a s m ω false)) ∧
      (∃ cIn ≠ 0, ingoingSpacetimeFactor M a s m ω r =
        cIn * (Complex.exp (heunNu rh κ ω false * (heunZOfR M a r : ℂ)) *
          ((heunZOfR M a r : ℂ) - 1) ^ heunMuH M a s m ω true *
          (heunZOfR M a r : ℂ) ^ heunMuC M a s m ω true)) := by
  intro M a s ω m Alm r θ rh κ
  obtain ⟨hM, ha, ha0, _, _, _, _, _, _, _, hr, _⟩ := kerrGeometry_nonvacuity_witness
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hs : Real.sin θ ≠ 0 := by dsimp [θ]; rw [Real.sin_pi_div_four]; positivity
  have hSig : kerrRadialSigma a r θ ≠ 0 := by
    rw [kerrRadialSigma_apply]; dsimp [a, r, θ]; positivity
  have hΔ := kerrHorizonPoly_pos_of_gt_outerHorizonRadius ha2 hr
  obtain ⟨_, hmmp⟩ := outgoingCheCoeffs_eq_shomotopic_mmp (s := s) (m := m) hM ha ha0 ω Alm
  obtain ⟨_, hppm⟩ := ingoingCheCoeffs_eq_shomotopic_ppm (s := s) (m := m) hM ha ha0 ω Alm
  obtain ⟨hcOut, hzOut⟩ := outgoingSpacetimeFactor_eq_z_pow (s := s) hM ha ha0 ω hr (m := m)
  obtain ⟨hcIn, hzIn⟩ := ingoingSpacetimeFactor_eq_z_pow (s := s) hM ha ha0 ω hr (m := m)
  exact ⟨hM, ha, ha0, hr, hs, hSig, hΔ, hmmp, hppm, ⟨_, hcOut, hzOut⟩, ⟨_, hcIn, hzIn⟩⟩

end Papers.arxiv_2411_19740
