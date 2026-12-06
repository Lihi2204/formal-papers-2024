module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12653.Operators
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Papers.arxiv_2409_12653.ConfluentBridge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Radial Dunkl–Schrödinger Equations: Isotropic Harmonic and Pseudoharmonic Oscillators

Formalizes Section 3 (`main.tex:438-550`) and Section 3.1 (`main.tex:552-578`) of
`main.tex` (`arXiv:2409.12653v1`):

* **Radial isotropic harmonic oscillator**: defines `harmonicRadialPotential`, the quadratic
  radial coordinate `harmonicRadialVar` (`ρ = (m ω / ħ) r²`), the confluent hypergeometric radial
  wavefunction `harmonicRadialEigenfun`, and the bound-state energy `harmonicEnergy`. Proves the
  coordinate transformation to the `ρ`-ODE (`main.tex:453-456`), the ansatz reduction to Kummer's
  equation (`main.tex:460-475`), the exact radial ODE/Hamiltonian eigenfunction identities, the
  quantized generalized Laguerre polynomial reduction at `E = harmonicEnergy`, strict monotonicity
  in `n` and `d`, and the high-dimensional asymptotic limit `E / (d ħ ω / 2) → 1`.
* **Molecular pseudoharmonic oscillator (PHO)**: defines `phoPotential`, the effective angular
  parameter `phoEffectiveL`, the radial wavefunction `phoRadialEigenfun`, the exact energy
  `phoEnergyExact`, and the literal formula `phoEnergyPaper` printed in `main.tex:572-575`. Proves
  the exact mapping from the PHO radial ODE to the isotropic harmonic oscillator ODE with
  `Ω² = 2 D_e / (m r_e²)` and `δ² = ϖ² + 2 m D_e r_e² / ħ²`, proves that `phoEnergyExact` solves
  the PHO radial eigenvalue equation, and exhibits an explicit counterexample refuting the literal
  factors `4` in `main.tex:567, 572-575`.

## Main declarations

* `Papers.arxiv_2409_12653.harmonicRadialPotential`,
  `Papers.arxiv_2409_12653.harmonicRadialVar`,
  `Papers.arxiv_2409_12653.harmonicRadialEigenfun`,
  `Papers.arxiv_2409_12653.harmonicEnergy`.
* `Papers.arxiv_2409_12653.radialDunklODE_harmonicPotential_comp_var`,
  `Papers.arxiv_2409_12653.harmonic_rho_ode_ansatz`,
  `Papers.arxiv_2409_12653.radialDunklODE_harmonicRadialEigenfun`,
  `Papers.arxiv_2409_12653.radialDunklOp_harmonicRadialEigenfun`,
  `Papers.arxiv_2409_12653.harmonicRadialEigenfun_eq_genLaguerre`,
  `Papers.arxiv_2409_12653.harmonicEnergy_strictMono_n`,
  `Papers.arxiv_2409_12653.harmonicEnergy_strictMono_d`,
  `Papers.arxiv_2409_12653.harmonicEnergy_tendsto_high_dim`.
* `Papers.arxiv_2409_12653.phoPotential`, `Papers.arxiv_2409_12653.phoEffectiveL`,
  `Papers.arxiv_2409_12653.phoRadialEigenfun`,
  `Papers.arxiv_2409_12653.phoEnergyExact`, `Papers.arxiv_2409_12653.phoEnergyPaper`,
  `Papers.arxiv_2409_12653.pho_ode_eq_harmonic_ode`,
  `Papers.arxiv_2409_12653.phoEnergyExact_solves_ode`,
  `Papers.arxiv_2409_12653.phoRadialEigenfun_eq_genLaguerre`,
  `Papers.arxiv_2409_12653.phoEnergyExact_strictMono_n`,
  `Papers.arxiv_2409_12653.pho_paper_formula_counterexample`,
  `Papers.arxiv_2409_12653.pho_paper_energy_fails_exact_eigenfun`,
  `Papers.arxiv_2409_12653.pho_paper_ode_counterexample`,
  `Papers.arxiv_2409_12653.pho_paper_ansatz_fails_pho_ode`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2409_12653/README.md`: for the pseudoharmonic
oscillator (`main.tex:567, 572`), matching `V(r) = D_e (r / r_e - r_e / r)²` yields exact
frequency `Ω² = 2 D_e / (m r_e²)` and energy prefactor `2 √2 ħ √(D_e / (m r_e²))` rather than
the printed `4 D_e / (m r_e²)` and `4 ħ √(D_e / (m r_e²))`; `main.tex:526` is formalized with
the total Dunkl parameter `∑ μ_j` held fixed as `d → ∞`.
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Real Topology

namespace Papers.arxiv_2409_12653

section InternalAPI

private lemma radialDunklOp_eq_expr (d : ℕ) (ħ m Mtotal ϖsq : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    radialDunklOp d ħ m Mtotal ϖsq V U r =
      -(ħ ^ 2 / (2 * m)) *
          (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r) +
        (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r := by rfl

private lemma radialDunklODE_eq_expr (d : ℕ) (ħ m Mtotal ϖsq E : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    radialDunklODE d ħ m Mtotal ϖsq E V U r =
      deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r +
        (-(2 * m / ħ ^ 2) * V r - ϖsq / r ^ 2 + 2 * m * E / ħ ^ 2) * U r := by rfl

private lemma separationConst_eq_expr {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    separationConst μ ℓ =
      4 * (∑ i : Fin (d - 1), ℓ i) *
        ((∑ i : Fin (d - 1), ℓ i) + (∑ j : Fin d, μ j) + ((d : ℝ) - 2) / 2) := by rfl

end InternalAPI

section RadialHarmonicOscillator

/-- Radial isotropic harmonic oscillator potential `V(r) = (m ω² / 2) r²`. -/
def harmonicRadialPotential (m ω r : ℝ) : ℝ :=
  (m * ω ^ 2 / 2) * r ^ 2

/-- Definitional expansion of `harmonicRadialPotential`. -/
theorem harmonicRadialPotential_def (m ω r : ℝ) :
    harmonicRadialPotential m ω r = (m * ω ^ 2 / 2) * r ^ 2 := by rfl

/-- Compatibility between Cartesian `harmonicPotential` and `harmonicRadialPotential` via `‖x‖`. -/
theorem harmonicPotential_eq_harmonicRadialPotential (m ω : ℝ) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    harmonicPotential m ω x = harmonicRadialPotential m ω ‖x‖ := by
  rw [harmonicPotential_eq_norm_sq, harmonicRadialPotential_def]

/-- Dimensionless quadratic radial variable `ρ = (m ω / ħ) r²`. -/
def harmonicRadialVar (m ω ħ r : ℝ) : ℝ :=
  (m * ω / ħ) * r ^ 2

/-- Definitional expansion of `harmonicRadialVar`. -/
theorem harmonicRadialVar_def (m ω ħ r : ℝ) :
    harmonicRadialVar m ω ħ r = (m * ω / ħ) * r ^ 2 := by rfl

/-- Positivity of `harmonicRadialVar` for positive physical parameters and `r ≠ 0`. -/
theorem harmonicRadialVar_pos {m ω ħ r : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (hr : r ≠ 0) :
    0 < harmonicRadialVar m ω ħ r := by
  rw [harmonicRadialVar_def]
  exact mul_pos (div_pos (mul_pos hm hω) hħ) (sq_pos_of_ne_zero hr)

/-- Radial isotropic Dunkl harmonic oscillator eigenfunction in terms of `₁F₁(a, b; ρ)`. -/
def harmonicRadialEigenfun (ħ m ω L Mtotal E : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  let ρ := harmonicRadialVar m ω ħ r
  let a := L + ((d : ℝ) + 2 * Mtotal) / 4 - E / (2 * ħ * ω)
  let b := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L
  ρ ^ L * Real.exp (-ρ / 2) * SpecialFunctions.confluentHypergeometric a b ρ

/-- Definitional expansion of `harmonicRadialEigenfun`. -/
theorem harmonicRadialEigenfun_def (ħ m ω L Mtotal E : ℝ) (d : ℕ) (r : ℝ) :
    harmonicRadialEigenfun ħ m ω L Mtotal E d r =
      let ρ := harmonicRadialVar m ω ħ r
      let a := L + ((d : ℝ) + 2 * Mtotal) / 4 - E / (2 * ħ * ω)
      let b := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L
      ρ ^ L * Real.exp (-ρ / 2) * SpecialFunctions.confluentHypergeometric a b ρ := by rfl

/-- Quantized energy eigenvalue `E_{n, ℓ₁, ..., ℓ_{d-1}, d}` of the `d`-dimensional radial Dunkl
harmonic oscillator. -/
def harmonicEnergy (d n : ℕ) (ħ ω L Mtotal : ℝ) : ℝ :=
  2 * ħ * ω * ((n : ℝ) + L + ((d : ℝ) + 2 * Mtotal) / 4)

/-- Definitional expansion of `harmonicEnergy`. -/
theorem harmonicEnergy_def (d n : ℕ) (ħ ω L Mtotal : ℝ) :
    harmonicEnergy d n ħ ω L Mtotal =
      2 * ħ * ω * ((n : ℝ) + L + ((d : ℝ) + 2 * Mtotal) / 4) := by rfl

/-- Change of variables `ρ = (m ω / ħ) r²` transforming the radial Dunkl harmonic oscillator ODE
into the `ρ`-variable second-order differential equation. -/
theorem radialDunklODE_harmonicPotential_comp_var {d : ℕ} {ħ m ω Mtotal ϖsq E r : ℝ}
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0) (hr : r ≠ 0) {W : ℝ → ℝ}
    (hW : ContDiffAt ℝ 2 W (harmonicRadialVar m ω ħ r)) :
    radialDunklODE d ħ m Mtotal ϖsq E (harmonicRadialPotential m ω)
        (fun t ↦ W (harmonicRadialVar m ω ħ t)) r =
      4 * (m * ω / ħ) *
        (harmonicRadialVar m ω ħ r * deriv (deriv W) (harmonicRadialVar m ω ħ r) +
          ((d : ℝ) + 2 * Mtotal) / 2 * deriv W (harmonicRadialVar m ω ħ r) +
          (-harmonicRadialVar m ω ħ r / 4 - ϖsq / (4 * harmonicRadialVar m ω ħ r) +
            E / (2 * ħ * ω)) * W (harmonicRadialVar m ω ħ r)) := by
  let c : ℝ := m * ω / ħ
  let ρ : ℝ := harmonicRadialVar m ω ħ r
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hm hω) hħ
  have hρ_eq : ρ = c * r ^ 2 := rfl
  have hvar_eq : harmonicRadialVar m ω ħ = fun t ↦ c * t ^ 2 :=
    funext (harmonicRadialVar_def m ω ħ)
  have hcont_var : ContinuousAt (fun t : ℝ ↦ c * t ^ 2) r :=
    (continuous_const.mul (continuous_pow 2)).continuousAt
  have hW_ev : ∀ᶠ y in 𝓝 ρ, ContDiffAt ℝ 2 W y := hW.eventually (by norm_num)
  have hcomp_deriv_ev : (fun t : ℝ ↦ deriv (fun s ↦ W (c * s ^ 2)) t) =ᶠ[𝓝 r]
      fun t : ℝ ↦ deriv W (c * t ^ 2) * (2 * c * t) := by
    filter_upwards [hcont_var.tendsto.eventually hW_ev] with t ht
    have hdW : DifferentiableAt ℝ W (c * t ^ 2) := ht.differentiableAt (by norm_num)
    have hpow : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul c)
    exact (hdW.hasDerivAt.comp t hpow).deriv
  have hdW_diff : DifferentiableAt ℝ (deriv W) ρ :=
    (hW.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 : deriv (fun s ↦ W (c * s ^ 2)) r = deriv W ρ * (2 * c * r) :=
    hcomp_deriv_ev.self_of_nhds
  have hpow_r : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * r) r := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 r).const_mul c)
  have hcomp_dW : HasDerivAt (fun t : ℝ ↦ deriv W (c * t ^ 2))
      (deriv (deriv W) ρ * (2 * c * r)) r := by
    simpa [Function.comp_def] using hdW_diff.hasDerivAt.comp r hpow_r
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * c)
  have hd2_has : HasDerivAt (fun t : ℝ ↦ deriv W (c * t ^ 2) * (2 * c * t))
      (deriv (deriv W) ρ * (2 * c * r) * (2 * c * r) + deriv W ρ * (2 * c)) r :=
    hcomp_dW.mul hlin
  have hd2 : deriv (deriv (fun s ↦ W (c * s ^ 2))) r =
      deriv (deriv W) ρ * (2 * c * r) * (2 * c * r) + deriv W ρ * (2 * c) := by
    rw [hcomp_deriv_ev.deriv_eq, hd2_has.deriv]
  rw [radialDunklODE_eq_expr, harmonicRadialPotential_def]
  simp_rw [hvar_eq]
  rw [hd1, hd2, ← hρ_eq]
  have hρ_ne : ρ ≠ 0 := by
    rw [hρ_eq]
    exact mul_ne_zero hc_ne (pow_ne_zero 2 hr)
  rw [hρ_eq] at hρ_ne ⊢
  dsimp only [c]
  field_simp [hħ, hm, hω, hr, hρ_ne]
  ring

/-- Ansatz substitution `W(ρ) = ρ ^ L * exp(-ρ / 2) * F(ρ)` reducing the `ρ`-variable radial
oscillator equation to Kummer's confluent hypergeometric equation when
`ϖ² = 4 L (L + Mtotal + (d - 2) / 2)`. -/
theorem harmonic_rho_ode_ansatz {d : ℕ} {ħ ω L Mtotal ϖsq E ρ : ℝ} (hρ : 0 < ρ)
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2)) {F : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F ρ) :
    let W : ℝ → ℝ := fun x ↦ x ^ L * Real.exp (-x / 2) * F x
    ρ * deriv (deriv W) ρ + ((d : ℝ) + 2 * Mtotal) / 2 * deriv W ρ +
        (-ρ / 4 - ϖsq / (4 * ρ) + E / (2 * ħ * ω)) * W ρ =
      ρ ^ L * Real.exp (-ρ / 2) *
        (ρ * deriv (deriv F) ρ +
          (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L - ρ) * deriv F ρ -
          (L + ((d : ℝ) + 2 * Mtotal) / 4 - E / (2 * ħ * ω)) * F ρ) := by
  intro W
  let prefac : ℝ → ℝ := fun x ↦ x ^ L * Real.exp (-x / 2)
  have hprefac_hasDeriv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt prefac ((L / x - 1 / 2) * prefac x) x := fun {x} hx ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ L) (L * x ^ (L - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        ((-1 / 2) * Real.exp (-x / 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := by
        simpa [neg_div] using ((hasDerivAt_id x).neg.div_const (2 : ℝ))
      simpa [mul_comm] using hlin.exp
    have hprod := hpow.mul hexp
    refine hprod.congr_deriv ?_
    have hrpow : x ^ (L - 1) = x ^ L / x := by
      rw [Real.rpow_sub hx L 1, Real.rpow_one]
    rw [hrpow]
    dsimp [prefac]
    field_simp [hx.ne']
    ring
  have hF_ev : ∀ᶠ x in 𝓝 ρ, ContDiffAt ℝ 2 F x := hF.eventually (by norm_num)
  have hpos_ev : ∀ᶠ x in 𝓝 ρ, 0 < x := eventually_gt_nhds hρ
  have hW_deriv_ev : deriv W =ᶠ[𝓝 ρ]
      fun x ↦ prefac x * (deriv F x + (L / x - 1 / 2) * F x) := by
    filter_upwards [hpos_ev, hF_ev] with x hx hFx
    have hdF : DifferentiableAt ℝ F x := hFx.differentiableAt (by norm_num)
    have hW_at : HasDerivAt W
        ((L / x - 1 / 2) * prefac x * F x + prefac x * deriv F x) x :=
      (hprefac_hasDeriv hx).mul hdF.hasDerivAt
    rw [hW_at.deriv]
    ring
  have hdW_at : deriv W ρ = prefac ρ * (deriv F ρ + (L / ρ - 1 / 2) * F ρ) :=
    hW_deriv_ev.self_of_nhds
  have hdF_diff : DifferentiableAt ℝ (deriv F) ρ :=
    (hF.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hF_diff : DifferentiableAt ℝ F ρ := hF.differentiableAt (by norm_num)
  have hcoeff_deriv : HasDerivAt (fun x : ℝ ↦ L / x - 1 / 2) (-L / ρ ^ 2) ρ := by
    have hinv : HasDerivAt (fun x : ℝ ↦ L * x⁻¹) (L * (-(ρ ^ 2)⁻¹)) ρ :=
      (hasDerivAt_inv hρ.ne').const_mul L
    have heq : (fun x : ℝ ↦ L / x - 1 / 2) = fun x ↦ L * x⁻¹ - 1 / 2 := by
      ext x; simp [div_eq_mul_inv]
    rw [heq]
    simpa [div_eq_mul_inv, neg_mul] using hinv.sub_const (1 / 2 : ℝ)
  have hbracket_deriv : HasDerivAt
      (fun x ↦ deriv F x + (L / x - 1 / 2) * F x)
      (deriv (deriv F) ρ + ((-L / ρ ^ 2) * F ρ + (L / ρ - 1 / 2) * deriv F ρ)) ρ :=
    hdF_diff.hasDerivAt.add (hcoeff_deriv.mul hF_diff.hasDerivAt)
  have hW_d2_has : HasDerivAt
      (fun x ↦ prefac x * (deriv F x + (L / x - 1 / 2) * F x))
      (((L / ρ - 1 / 2) * prefac ρ) * (deriv F ρ + (L / ρ - 1 / 2) * F ρ) +
        prefac ρ * (deriv (deriv F) ρ +
          ((-L / ρ ^ 2) * F ρ + (L / ρ - 1 / 2) * deriv F ρ))) ρ :=
    (hprefac_hasDeriv hρ).mul hbracket_deriv
  have hd2W_at : deriv (deriv W) ρ =
      ((L / ρ - 1 / 2) * prefac ρ) * (deriv F ρ + (L / ρ - 1 / 2) * F ρ) +
        prefac ρ * (deriv (deriv F) ρ +
          ((-L / ρ ^ 2) * F ρ + (L / ρ - 1 / 2) * deriv F ρ)) := by
    rw [hW_deriv_ev.deriv_eq, hW_d2_has.deriv]
  have hW_at : W ρ = prefac ρ * F ρ := rfl
  rw [hd2W_at, hdW_at, hW_at, hϖ]
  dsimp [prefac]
  field_simp [hρ.ne']
  ring

/-- Exact radial Dunkl–Schrödinger ODE solution for the isotropic harmonic oscillator when
`ϖ² = 4 L (L + Mtotal + (d - 2) / 2)` and `b = (d + 2 Mtotal) / 2 + 2 L ∉ -ℕ`. -/
theorem radialDunklODE_harmonicRadialEigenfun {d : ℕ} {ħ m ω L Mtotal ϖsq E r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hr : 0 < r)
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) :
    radialDunklODE d ħ m Mtotal ϖsq E (harmonicRadialPotential m ω)
      (harmonicRadialEigenfun ħ m ω L Mtotal E d) r = 0 := by
  let a : ℝ := L + ((d : ℝ) + 2 * Mtotal) / 4 - E / (2 * ħ * ω)
  let b : ℝ := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L
  let F : ℝ → ℝ := fun x ↦ SpecialFunctions.confluentHypergeometric a b x
  let W : ℝ → ℝ := fun x ↦ x ^ L * Real.exp (-x / 2) * F x
  let ρ : ℝ := harmonicRadialVar m ω ħ r
  have hρ_pos : 0 < ρ := harmonicRadialVar_pos hħ hm hω hr.ne'
  have hF_smooth : ContDiff ℝ ⊤ F := contDiff_confluentHypergeometric_real a hb
  have hW_smooth : ContDiffAt ℝ 2 W ρ := by
    have hpow : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ L) ρ :=
      Real.contDiffAt_rpow_const_of_ne hρ_pos.ne'
    have hexp : ContDiffAt ℝ 2 (fun x : ℝ ↦ Real.exp (-x / 2)) ρ :=
      ((contDiff_id.neg.div_const (2 : ℝ)).exp).contDiffAt.of_le le_top
    exact (hpow.mul hexp).mul (hF_smooth.contDiffAt.of_le le_top)
  have hfun_eq : harmonicRadialEigenfun ħ m ω L Mtotal E d =
      fun t ↦ W (harmonicRadialVar m ω ħ t) := by
    ext t
    rfl
  rw [hfun_eq,
    radialDunklODE_harmonicPotential_comp_var hħ.ne' hm.ne' hω.ne' hr.ne' hW_smooth]
  have hans := harmonic_rho_ode_ansatz (ħ := ħ) (ω := ω) (E := E) hρ_pos hϖ
    (hF_smooth.contDiffAt.of_le le_top)
  dsimp only [W] at hans
  rw [hans]
  have hkum := confluentHypergeometric_ode_real a hb ρ
  have hkum' : ρ * deriv (deriv F) ρ + (b - ρ) * deriv F ρ - a * F ρ = 0 := hkum
  dsimp only [a, b] at hkum'
  rw [hkum', mul_zero, mul_zero]

/-- Exact radial Dunkl–Schrödinger Hamiltonian eigenvalue equation for the isotropic harmonic
oscillator (`H_r U = E U`). -/
theorem radialDunklOp_harmonicRadialEigenfun {d : ℕ} {ħ m ω L Mtotal ϖsq E r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hr : 0 < r)
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) :
    radialDunklOp d ħ m Mtotal ϖsq (harmonicRadialPotential m ω)
        (harmonicRadialEigenfun ħ m ω L Mtotal E d) r =
      E * harmonicRadialEigenfun ħ m ω L Mtotal E d r :=
  (radialDunklOp_eq_iff_radialDunklODE hħ.ne' hm.ne').mpr
    (radialDunklODE_harmonicRadialEigenfun hħ hm hω hr hϖ hb)

/-- Specialization of `radialDunklOp_harmonicRadialEigenfun` to the angular separation constant
`separationConst μ ℓ` from `Operators.lean`. -/
theorem radialDunklOp_harmonicRadialEigenfun_separationConst {d : ℕ}
    (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) {ħ m ω E r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hr : 0 < r)
    (hb : ∀ kn : ℕ,
      (kn : ℝ) ≠ -(((d : ℝ) + 2 * ∑ j : Fin d, μ j) / 2 + 2 * ∑ i : Fin (d - 1), ℓ i)) :
    radialDunklOp d ħ m (∑ j : Fin d, μ j) (separationConst μ ℓ)
        (harmonicRadialPotential m ω)
        (harmonicRadialEigenfun ħ m ω (∑ i : Fin (d - 1), ℓ i) (∑ j : Fin d, μ j) E d) r =
      E * harmonicRadialEigenfun ħ m ω (∑ i : Fin (d - 1), ℓ i) (∑ j : Fin d, μ j) E d r :=
  radialDunklOp_harmonicRadialEigenfun hħ hm hω hr (separationConst_eq_expr μ ℓ) hb

/-- Quantization identity: at `E = harmonicEnergy d n ħ ω L Mtotal`, the confluent hypergeometric
upper parameter `a` equals `-(n : ℝ)`. -/
theorem harmonicRadialParamA_eq_neg_nat {d n : ℕ} {ħ ω L Mtotal : ℝ}
    (hħ : ħ ≠ 0) (hω : ω ≠ 0) :
    L + ((d : ℝ) + 2 * Mtotal) / 4 -
        harmonicEnergy d n ħ ω L Mtotal / (2 * ħ * ω) =
      -(n : ℝ) := by
  rw [harmonicEnergy_def]
  field_simp [hħ, hω]
  ring

/-- Polynomial bound-state reduction: at `E = harmonicEnergy d n ħ ω L Mtotal`,
`harmonicRadialEigenfun` reduces via `confluentHypergeometric_neg_nat_eq_genLaguerre` to a
scaled generalized Laguerre polynomial `L_n^{(b - 1)}(ρ)`. -/
theorem harmonicRadialEigenfun_eq_genLaguerre {d n : ℕ} {ħ m ω L Mtotal : ℝ}
    (hħ : ħ ≠ 0) (hω : ω ≠ 0)
    (hb : ∀ j < n, (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L) + (j : ℝ) ≠ 0) (r : ℝ) :
    harmonicRadialEigenfun ħ m ω L Mtotal (harmonicEnergy d n ħ ω L Mtotal) d r =
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) *
        (harmonicRadialVar m ω ħ r) ^ L * Real.exp (-(harmonicRadialVar m ω ħ r) / 2) *
        (Polynomial.genLaguerre ℝ ((((d : ℝ) + 2 * Mtotal) / 2 + 2 * L) - 1) n).eval
          (harmonicRadialVar m ω ħ r) := by
  rw [harmonicRadialEigenfun_def]
  dsimp only
  rw [harmonicRadialParamA_eq_neg_nat hħ hω,
    confluentHypergeometric_neg_nat_eq_genLaguerre n hb]
  ring

/-- Quantized Laguerre bound-state eigenvalue equation for `harmonicEnergy d n ħ ω L Mtotal`. -/
theorem radialDunklOp_harmonicLaguerre {d n : ℕ} {ħ m ω L Mtotal ϖsq r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hr : 0 < r)
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) :
    let b := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L
    let U : ℝ → ℝ := fun t ↦
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval b) *
        (harmonicRadialVar m ω ħ t) ^ L * Real.exp (-(harmonicRadialVar m ω ħ t) / 2) *
        (Polynomial.genLaguerre ℝ (b - 1) n).eval (harmonicRadialVar m ω ħ t)
    radialDunklOp d ħ m Mtotal ϖsq (harmonicRadialPotential m ω) U r =
      harmonicEnergy d n ħ ω L Mtotal * U r := by
  have hb_lt : ∀ j < n, (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L) + (j : ℝ) ≠ 0 := fun j _ h ↦
    hb j (by linarith)
  have hfun : (fun t ↦
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) *
        (harmonicRadialVar m ω ħ t) ^ L * Real.exp (-(harmonicRadialVar m ω ħ t) / 2) *
        (Polynomial.genLaguerre ℝ ((((d : ℝ) + 2 * Mtotal) / 2 + 2 * L) - 1) n).eval
          (harmonicRadialVar m ω ħ t)) =
      harmonicRadialEigenfun ħ m ω L Mtotal (harmonicEnergy d n ħ ω L Mtotal) d := by
    ext t
    exact (harmonicRadialEigenfun_eq_genLaguerre hħ.ne' hω.ne' hb_lt t).symm
  change radialDunklOp d ħ m Mtotal ϖsq (harmonicRadialPotential m ω) _ r =
    harmonicEnergy d n ħ ω L Mtotal *
      ((fun t ↦
        ((n ! : ℝ) / (ascPochhammer ℝ n).eval (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L)) *
          (harmonicRadialVar m ω ħ t) ^ L * Real.exp (-(harmonicRadialVar m ω ħ t) / 2) *
          (Polynomial.genLaguerre ℝ ((((d : ℝ) + 2 * Mtotal) / 2 + 2 * L) - 1) n).eval
            (harmonicRadialVar m ω ħ t)) r)
  rw [hfun]
  exact radialDunklOp_harmonicRadialEigenfun hħ hm hω hr hϖ hb

/-- Three-dimensional specialization of `harmonicEnergy`. -/
theorem harmonicEnergy_dim_three (n : ℕ) (ħ ω L Mtotal : ℝ) :
    harmonicEnergy 3 n ħ ω L Mtotal =
      2 * ħ * ω * ((n : ℝ) + L + (3 + 2 * Mtotal) / 4) := by
  rw [harmonicEnergy_def]; norm_num

/-- Strict monotonicity of the harmonic oscillator energy levels in the radial quantum number `n`
for `0 < ħ` and `0 < ω`. -/
theorem harmonicEnergy_strictMono_n (d : ℕ) {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (L Mtotal : ℝ) :
    StrictMono (fun n : ℕ ↦ harmonicEnergy d n ħ ω L Mtotal) := by
  intro n₁ n₂ hn
  dsimp only
  rw [harmonicEnergy_def, harmonicEnergy_def]
  have hlt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hn
  have hc : 0 < 2 * ħ * ω := by positivity
  nlinarith

/-- Strict monotonicity of the harmonic oscillator energy levels in the spatial dimension `d`
for fixed `n`, `L`, `Mtotal` when `0 < ħ` and `0 < ω`. -/
theorem harmonicEnergy_strictMono_d (n : ℕ) {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (L Mtotal : ℝ) :
    StrictMono (fun d : ℕ ↦ harmonicEnergy d n ħ ω L Mtotal) := by
  intro d₁ d₂ hd
  dsimp only
  rw [harmonicEnergy_def, harmonicEnergy_def]
  have hlt : (d₁ : ℝ) < (d₂ : ℝ) := Nat.cast_lt.mpr hd
  have hc : 0 < 2 * ħ * ω := by positivity
  nlinarith

/-- High-dimensional asymptotic limit: for fixed `n`, `L`, `Mtotal`, `0 < ħ`, and `0 < ω`,
`harmonicEnergy d n ħ ω L Mtotal / (d * ħ * ω / 2) → 1` as `d → ∞`. -/
theorem harmonicEnergy_tendsto_high_dim (n : ℕ) {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω)
    (L Mtotal : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦ harmonicEnergy d n ħ ω L Mtotal / ((d : ℝ) * ħ * ω / 2))
      Filter.atTop (nhds 1) := by
  let c : ℝ := 4 * ((n : ℝ) + L + Mtotal / 2)
  have hev : (fun d : ℕ ↦ harmonicEnergy d n ħ ω L Mtotal / ((d : ℝ) * ħ * ω / 2)) =ᶠ[atTop]
      fun d : ℕ ↦ 1 + c / (d : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [harmonicEnergy_def]
    dsimp only [c]
    field_simp [hħ.ne', hω.ne', hd_ne]
    ring
  have hlim : Tendsto (fun d : ℕ ↦ (1 : ℝ) + c / (d : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  exact hlim.congr' hev.symm

end RadialHarmonicOscillator

section PseudoharmonicOscillator

/-- Molecular pseudoharmonic oscillator (PHO) potential `V(r) = D_e (r / r_e - r_e / r)²`. -/
def phoPotential (D_e r_e r : ℝ) : ℝ :=
  D_e * (r / r_e - r_e / r) ^ 2

/-- Definitional expansion of `phoPotential`. -/
theorem phoPotential_def (D_e r_e r : ℝ) :
    phoPotential D_e r_e r = D_e * (r / r_e - r_e / r) ^ 2 := by rfl

/-- Algebraic expansion of the PHO potential for `r_e ≠ 0` and `r ≠ 0`:
`V(r) = (D_e / r_e²) r² + (D_e r_e²) / r² - 2 D_e`. -/
theorem phoPotential_expand {D_e r_e r : ℝ} (hre : r_e ≠ 0) (hr : r ≠ 0) :
    phoPotential D_e r_e r = (D_e / r_e ^ 2) * r ^ 2 + (D_e * r_e ^ 2) / r ^ 2 - 2 * D_e := by
  rw [phoPotential_def]
  field_simp [hre, hr]
  ring

/-- Effective angular parameter `L_eff` solving `4 L_eff (L_eff + Mtotal + (d - 2)/2) = δ²`
for the pseudoharmonic oscillator. -/
def phoEffectiveL (d : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) : ℝ :=
  (1 - Mtotal - (d : ℝ) / 2 +
    Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2)) / 2

/-- Definitional expansion of `phoEffectiveL`. -/
theorem phoEffectiveL_def (d : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) :
    phoEffectiveL d ħ m D_e r_e ϖsq Mtotal =
      (1 - Mtotal - (d : ℝ) / 2 +
        Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
          ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2)) / 2 := by rfl

/-- Exact radial eigenfunction of the `d`-dimensional Dunkl pseudoharmonic oscillator. -/
def phoRadialEigenfun (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) (r : ℝ) : ℝ :=
  let Ω := Real.sqrt (2 * D_e / (m * r_e ^ 2))
  let L_eff := phoEffectiveL d ħ m D_e r_e ϖsq Mtotal
  let E_eff := harmonicEnergy d n ħ Ω L_eff Mtotal
  harmonicRadialEigenfun ħ m Ω L_eff Mtotal E_eff d r

/-- Definitional expansion of `phoRadialEigenfun`. -/
theorem phoRadialEigenfun_def (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) (r : ℝ) :
    phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal r =
      let Ω := Real.sqrt (2 * D_e / (m * r_e ^ 2))
      let L_eff := phoEffectiveL d ħ m D_e r_e ϖsq Mtotal
      let E_eff := harmonicEnergy d n ħ Ω L_eff Mtotal
      harmonicRadialEigenfun ħ m Ω L_eff Mtotal E_eff d r := by rfl

/-- Corrected exact energy eigenvalue `E_{PHO}` of the `d`-dimensional Dunkl pseudoharmonic
oscillator, using the exact `2 √2` prefactor rather than `4`. -/
def phoEnergyExact (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) : ℝ :=
  -2 * D_e + 2 * Real.sqrt 2 * ħ * Real.sqrt (D_e / (m * r_e ^ 2)) *
    ((n : ℝ) + 1 / 2 + (1 / 2) * Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) *
      (Mtotal + (d : ℝ) / 2 - 2) + ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2))

/-- Definitional expansion of `phoEnergyExact`. -/
theorem phoEnergyExact_def (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) :
    phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal =
      -2 * D_e + 2 * Real.sqrt 2 * ħ * Real.sqrt (D_e / (m * r_e ^ 2)) *
        ((n : ℝ) + 1 / 2 + (1 / 2) * Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) *
          (Mtotal + (d : ℝ) / 2 - 2) + ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2)) := by rfl

/-- Literal PHO energy expression printed in the source paper (with prefactor `4` instead of
`2 √2`). -/
def phoEnergyPaper (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) : ℝ :=
  -2 * D_e + 4 * ħ * Real.sqrt (D_e / (m * r_e ^ 2)) *
    ((n : ℝ) + 1 / 2 + (1 / 2) * Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) *
      (Mtotal + (d : ℝ) / 2 - 2) + ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2))

/-- Definitional expansion of `phoEnergyPaper`. -/
theorem phoEnergyPaper_def (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) :
    phoEnergyPaper d n ħ m D_e r_e ϖsq Mtotal =
      -2 * D_e + 4 * ħ * Real.sqrt (D_e / (m * r_e ^ 2)) *
        ((n : ℝ) + 1 / 2 + (1 / 2) * Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) *
          (Mtotal + (d : ℝ) / 2 - 2) + ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2)) := by rfl

/-- Exact equivalence between the PHO radial Dunkl–Schrödinger ODE and the radial isotropic
harmonic oscillator ODE with frequency `Ω = √(2 D_e / (m r_e²))`, centrifugal parameter
`δ² = ϖ² + 2 m D_e r_e² / ħ²`, and shifted energy `E + 2 D_e`. -/
theorem pho_ode_eq_harmonic_ode {d : ℕ} {ħ m D_e r_e ϖsq Mtotal E r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hDe : 0 < D_e) (hre : 0 < r_e) (hr : r ≠ 0) (U : ℝ → ℝ) :
    let Ω := Real.sqrt (2 * D_e / (m * r_e ^ 2))
    let δsq := ϖsq + 2 * m * D_e * r_e ^ 2 / ħ ^ 2
    radialDunklODE d ħ m Mtotal ϖsq E (phoPotential D_e r_e) U r =
      radialDunklODE d ħ m Mtotal δsq (E + 2 * D_e) (harmonicRadialPotential m Ω) U r := by
  intro Ω δsq
  have hΩ_sq : Ω ^ 2 = 2 * D_e / (m * r_e ^ 2) :=
    Real.sq_sqrt (by positivity)
  rw [radialDunklODE_eq_expr, radialDunklODE_eq_expr, phoPotential_expand hre.ne' hr,
    harmonicRadialPotential_def, hΩ_sq]
  dsimp only [δsq]
  field_simp [hħ.ne', hm.ne', hre.ne', hr]
  ring

/-- Exact quadratic separation identity satisfied by `phoEffectiveL` when the discriminant is
nonnegative. -/
theorem phoEffectiveL_separation_eq (d : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ)
    (hdisc : 0 ≤ 1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2) :
    4 * phoEffectiveL d ħ m D_e r_e ϖsq Mtotal *
        (phoEffectiveL d ħ m D_e r_e ϖsq Mtotal + Mtotal + ((d : ℝ) - 2) / 2) =
      ϖsq + 2 * m * D_e * r_e ^ 2 / ħ ^ 2 := by
  rw [phoEffectiveL_def]
  set R := Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
    ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2)
  have hR_sq : R ^ 2 = 1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2 := Real.sq_sqrt hdisc
  calc
    4 * ((1 - Mtotal - (d : ℝ) / 2 + R) / 2) *
        ((1 - Mtotal - (d : ℝ) / 2 + R) / 2 + Mtotal + ((d : ℝ) - 2) / 2)
      = R ^ 2 - (Mtotal + (d : ℝ) / 2 - 1) ^ 2 := by ring
    _ = ϖsq + 2 * m * D_e * r_e ^ 2 / ħ ^ 2 := by rw [hR_sq]; ring

/-- Non-pole property of the effective confluent hypergeometric parameter `b_eff ≥ 1` for the PHO
ground and excited states. -/
theorem phoEffectiveL_b_ge_one (d : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) :
    1 ≤ ((d : ℝ) + 2 * Mtotal) / 2 + 2 * phoEffectiveL d ħ m D_e r_e ϖsq Mtotal := by
  rw [phoEffectiveL_def]
  have hsqrt : 0 ≤ Real.sqrt (1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Shifted energy relation `phoEnergyExact + 2 D_e = harmonicEnergy d n ħ Ω L_eff Mtotal`. -/
theorem phoEnergyExact_eq_shifted_harmonicEnergy (d n : ℕ) (ħ m D_e r_e ϖsq Mtotal : ℝ) :
    phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal + 2 * D_e =
      harmonicEnergy d n ħ (Real.sqrt (2 * D_e / (m * r_e ^ 2)))
        (phoEffectiveL d ħ m D_e r_e ϖsq Mtotal) Mtotal := by
  rw [phoEnergyExact_def, harmonicEnergy_def, phoEffectiveL_def]
  have hsqrt_mul : Real.sqrt (2 * D_e / (m * r_e ^ 2)) =
      Real.sqrt 2 * Real.sqrt (D_e / (m * r_e ^ 2)) := by
    rw [show 2 * D_e / (m * r_e ^ 2) = 2 * (D_e / (m * r_e ^ 2)) by ring,
      Real.sqrt_mul (by norm_num)]
  rw [hsqrt_mul]
  ring

/-- Exact PHO radial eigenvalue equation: `phoRadialEigenfun` solves the radial Dunkl–Schrödinger
equation with potential `phoPotential D_e r_e` and energy `phoEnergyExact`. -/
theorem phoEnergyExact_solves_ode {d n : ℕ} {ħ m D_e r_e ϖsq Mtotal r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hDe : 0 < D_e) (hre : 0 < r_e) (hr : 0 < r)
    (hdisc : 0 ≤ 1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2) :
    radialDunklOp d ħ m Mtotal ϖsq (phoPotential D_e r_e)
        (phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal) r =
      phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal *
        phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal r := by
  let Ω : ℝ := Real.sqrt (2 * D_e / (m * r_e ^ 2))
  let δsq : ℝ := ϖsq + 2 * m * D_e * r_e ^ 2 / ħ ^ 2
  let L_eff : ℝ := phoEffectiveL d ħ m D_e r_e ϖsq Mtotal
  let E_eff : ℝ := harmonicEnergy d n ħ Ω L_eff Mtotal
  have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr (by positivity)
  have hsep : δsq = 4 * L_eff * (L_eff + Mtotal + ((d : ℝ) - 2) / 2) :=
    (phoEffectiveL_separation_eq d ħ m D_e r_e ϖsq Mtotal hdisc).symm
  have hb_ne : ∀ kn : ℕ, (kn : ℝ) ≠ -(((d : ℝ) + 2 * Mtotal) / 2 + 2 * L_eff) := by
    intro kn hkn
    have hge := phoEffectiveL_b_ge_one d ħ m D_e r_e ϖsq Mtotal
    have hk0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
    linarith
  have hode_ho := radialDunklODE_harmonicRadialEigenfun (E := E_eff)
    hħ hm hΩ_pos hr hsep hb_ne
  have hshift : phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal + 2 * D_e = E_eff :=
    phoEnergyExact_eq_shifted_harmonicEnergy d n ħ m D_e r_e ϖsq Mtotal
  have hode_pho : radialDunklODE d ħ m Mtotal ϖsq (phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal)
      (phoPotential D_e r_e) (phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal) r = 0 := by
    have heq := pho_ode_eq_harmonic_ode (d := d) (ϖsq := ϖsq) (Mtotal := Mtotal)
      (E := phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal)
      hħ hm hDe hre hr.ne' (phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal)
    dsimp only at heq
    rw [heq, hshift]
    exact hode_ho
  exact (radialDunklOp_eq_iff_radialDunklODE hħ.ne' hm.ne').mpr hode_pho

/-- Corollary of `phoEnergyExact_solves_ode` when `0 ≤ ϖsq`, where the discriminant is
automatically nonnegative. -/
theorem phoEnergyExact_solves_ode_of_nonneg {d n : ℕ} {ħ m D_e r_e ϖsq Mtotal r : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hDe : 0 < D_e) (hre : 0 < r_e) (hr : 0 < r)
    (hϖ : 0 ≤ ϖsq) :
    radialDunklOp d ħ m Mtotal ϖsq (phoPotential D_e r_e)
        (phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal) r =
      phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal *
        phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal r := by
  have hdisc : 0 ≤ 1 + (Mtotal + (d : ℝ) / 2) * (Mtotal + (d : ℝ) / 2 - 2) +
      ϖsq + 2 * D_e * m * r_e ^ 2 / ħ ^ 2 := by
    have hsq : 0 ≤ (Mtotal + (d : ℝ) / 2 - 1) ^ 2 := sq_nonneg _
    have hterm : 0 ≤ 2 * D_e * m * r_e ^ 2 / ħ ^ 2 := by positivity
    linarith
  exact phoEnergyExact_solves_ode hħ hm hDe hre hr hdisc

/-- Explicit counterexample on `d = 3, n = 0, ħ = 1, m = 1, D_e = 1, r_e = 1, ϖsq = 0, Mtotal = 0`
showing that `phoEnergyPaper ≠ phoEnergyExact`, the printed `Ω² = 4 D_e / (m r_e²)` fails the
PHO radial potential identity at `r = 1`, and `phoEnergyPaper` fails the radial eigenvalue
equation for `U(r) = exp(-r² / √2)` at `r = 1`. -/
theorem pho_paper_formula_counterexample :
    phoEnergyPaper 3 0 1 1 1 1 0 0 ≠ phoEnergyExact 3 0 1 1 1 1 0 0 ∧
      phoPotential 1 1 1 + 2 ≠ (1 * 4 / 2) * (1 : ℝ) ^ 2 + (1 / (1 : ℝ) ^ 2) ∧
      radialDunklOp 3 1 1 0 0 (phoPotential 1 1)
          (fun r : ℝ ↦ Real.exp (-r ^ 2 / Real.sqrt 2)) 1 ≠
        phoEnergyPaper 3 0 1 1 1 1 0 0 *
          (fun r : ℝ ↦ Real.exp (-r ^ 2 / Real.sqrt 2)) 1 := by
  have hsqrt94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : (1 : ℝ) + (0 + (3 : ℝ) / 2) * (0 + (3 : ℝ) / 2 - 2) + 0 +
      2 * 1 * 1 * 1 ^ 2 / 1 ^ 2 = 9 / 4 := by norm_num
  have hpaper_val : phoEnergyPaper 3 0 1 1 1 1 0 0 = 3 := by
    rw [phoEnergyPaper_def]
    simp only [Nat.cast_zero, Nat.cast_ofNat]
    rw [hrad, hsqrt94]
    norm_num
  have hexact_val : phoEnergyExact 3 0 1 1 1 1 0 0 = -2 + 5 / 2 * Real.sqrt 2 := by
    rw [phoEnergyExact_def]
    simp only [Nat.cast_zero, Nat.cast_ofNat]
    rw [hrad, hsqrt94]
    norm_num
    ring
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hpaper_val, hexact_val]
    intro h
    nlinarith [hsqrt2_sq]
  · rw [phoPotential_def]
    norm_num
  · let c : ℝ := -1 / Real.sqrt 2
    let U : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / Real.sqrt 2)
    have hU_eq : U = fun r ↦ Real.exp (c * r ^ 2) := by
      ext r; simp only [U, c]; ring_nf
    have hU_deriv_all : ∀ t : ℝ, deriv U t = Real.exp (c * t ^ 2) * (2 * c * t) := fun t ↦ by
      rw [hU_eq]
      have hlin : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul c)
      exact ((Real.hasDerivAt_exp (c * t ^ 2)).comp t hlin).deriv
    have hU_d1 : deriv U 1 = Real.exp c * (2 * c) := by
      simpa using hU_deriv_all 1
    have hU_d2 : deriv (deriv U) 1 = (2 * c + 4 * c ^ 2) * Real.exp c := by
      have hfun : deriv U = (fun t : ℝ ↦ (2 * c) * t) * (fun t : ℝ ↦ Real.exp (c * t ^ 2)) := by
        ext t
        dsimp only [Pi.mul_apply]
        rw [hU_deriv_all t]
        ring
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ ↦ (2 * c) * t) (2 * c) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 * c)
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t ^ 2))
          (Real.exp (c * 1 ^ 2) * (2 * c * 1)) 1 := by
        have hp : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * 1) 1 := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_pow 2 (1 : ℝ)).const_mul c)
        exact hp.exp
      rw [(hlin.mul hexp).deriv]
      norm_num
      ring
    have hU_one : U 1 = Real.exp c := by
      simp only [U, c]; ring_nf
    have hexp_ne : Real.exp c ≠ 0 := Real.exp_ne_zero c
    have hpho0 : phoPotential 1 1 1 = 0 := by rw [phoPotential_def]; norm_num
    have hc_sq : c ^ 2 = 1 / 2 := by
      dsimp only [c]
      rw [div_pow, neg_one_sq, hsqrt2_sq]
    have hc_eq : 2 * c = -Real.sqrt 2 := by
      dsimp only [c]
      field_simp [hsqrt2_pos.ne']
      linarith [hsqrt2_sq]
    change radialDunklOp 3 1 1 0 0 (phoPotential 1 1) U 1 ≠
      phoEnergyPaper 3 0 1 1 1 1 0 0 * U 1
    rw [radialDunklOp_eq_expr, hU_d2, hU_d1, hU_one, hpho0, hpaper_val]
    norm_num
    intro heq
    have hval : (-(1 / 2 : ℝ) * (6 * c + 4 * c ^ 2) - 3) * Real.exp c = 0 := by
      linarith
    rcases mul_eq_zero.mp hval with hcoeff | hzero
    · have hnum : 3 * Real.sqrt 2 = 8 := by
        rw [hc_sq] at hcoeff
        nlinarith [hc_eq]
      nlinarith [hsqrt2_sq]
    · exact hexp_ne hzero

/-- On the genuine ground-state PHO eigenfunction `phoRadialEigenfun 3 0 1 1 1 1 0 0` (which is
nonzero at `r = 1` and solves the radial Dunkl–Schrödinger equation with `phoEnergyExact`), the
printed eigenvalue `phoEnergyPaper` fails the radial eigenvalue equation at `r = 1`. -/
theorem pho_paper_energy_fails_exact_eigenfun :
    let U := phoRadialEigenfun 3 0 1 1 1 1 0 0
    U 1 ≠ 0 ∧
      radialDunklOp 3 1 1 0 0 (phoPotential 1 1) U 1 ≠
        phoEnergyPaper 3 0 1 1 1 1 0 0 * U 1 := by
  intro U
  have hsol : radialDunklOp 3 1 1 0 0 (phoPotential 1 1) U 1 =
      phoEnergyExact 3 0 1 1 1 1 0 0 * U 1 :=
    phoEnergyExact_solves_ode_of_nonneg (d := 3) (n := 0)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one le_rfl
  have hU_ne : U 1 ≠ 0 := by
    dsimp only [U]
    rw [phoRadialEigenfun_def, harmonicRadialEigenfun_def]
    dsimp only
    have hΩ : 0 < Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hρ : 0 < harmonicRadialVar 1 (Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2))) 1 1 :=
      harmonicRadialVar_pos zero_lt_one zero_lt_one hΩ one_ne_zero
    have ha : phoEffectiveL 3 1 1 1 1 0 0 + (((3 : ℕ) : ℝ) + 2 * 0) / 4 -
        harmonicEnergy 3 0 1 (Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2)))
          (phoEffectiveL 3 1 1 1 1 0 0) 0 /
        (2 * 1 * Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2))) = -(0 : ℕ) :=
      harmonicRadialParamA_eq_neg_nat one_ne_zero hΩ.ne'
    have hval : SpecialFunctions.confluentHypergeometric (0 : ℝ)
        ((((3 : ℕ) : ℝ) + 2 * 0) / 2 + 2 * phoEffectiveL 3 1 1 1 1 0 0)
        (harmonicRadialVar 1 (Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2))) 1 1) = 1 := by
      have hlag := confluentHypergeometric_neg_nat_eq_genLaguerre
        (b := (((3 : ℕ) : ℝ) + 2 * 0) / 2 + 2 * phoEffectiveL 3 1 1 1 1 0 0) 0
        (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
        (harmonicRadialVar 1 (Real.sqrt (2 * 1 / (1 * (1 : ℝ) ^ 2))) 1 1)
      simp only [Nat.cast_zero, neg_zero] at hlag
      rw [hlag, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero, Polynomial.eval_one,
        div_one, Polynomial.genLaguerre_zero, Polynomial.eval_one]
      ring
    rw [ha]
    simp only [Nat.cast_zero, neg_zero]
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hρ _).ne' (Real.exp_ne_zero _))
      one_ne_zero
  refine ⟨hU_ne, ?_⟩
  rw [hsol]
  intro heq
  exact pho_paper_formula_counterexample.1 (mul_right_cancel₀ hU_ne heq.symm)

/-- Generalized Laguerre polynomial reduction for `phoRadialEigenfun` when `0 < ħ, m, D_e, r_e`. -/
theorem phoRadialEigenfun_eq_genLaguerre {d n : ℕ} {ħ m D_e r_e ϖsq Mtotal : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hDe : 0 < D_e) (hre : 0 < r_e) (r : ℝ) :
    let Ω := Real.sqrt (2 * D_e / (m * r_e ^ 2))
    let L_eff := phoEffectiveL d ħ m D_e r_e ϖsq Mtotal
    let b := ((d : ℝ) + 2 * Mtotal) / 2 + 2 * L_eff
    let ρ := harmonicRadialVar m Ω ħ r
    phoRadialEigenfun d n ħ m D_e r_e ϖsq Mtotal r =
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval b) *
        ρ ^ L_eff * Real.exp (-ρ / 2) * (Polynomial.genLaguerre ℝ (b - 1) n).eval ρ := by
  intro Ω L_eff b ρ
  have hΩ : 0 < Ω := Real.sqrt_pos.mpr (by positivity)
  have hb : ∀ j < n, b + (j : ℝ) ≠ 0 := by
    intro j _
    have hge := phoEffectiveL_b_ge_one d ħ m D_e r_e ϖsq Mtotal
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    change (((d : ℝ) + 2 * Mtotal) / 2 + 2 * L_eff) + (j : ℝ) ≠ 0
    linarith
  simpa only [phoRadialEigenfun_def] using
    harmonicRadialEigenfun_eq_genLaguerre hħ.ne' hΩ.ne' hb r

/-- Strict monotonicity of the exact PHO energy `phoEnergyExact` in the radial quantum number `n`
for `0 < ħ`, `0 < m`, `0 < D_e`, and `0 < r_e`. -/
theorem phoEnergyExact_strictMono_n (d : ℕ) {ħ m D_e r_e : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hDe : 0 < D_e) (hre : 0 < r_e) (ϖsq Mtotal : ℝ) :
    StrictMono (fun n : ℕ ↦ phoEnergyExact d n ħ m D_e r_e ϖsq Mtotal) := by
  intro n₁ n₂ hn
  have hcast : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hn
  have hcoeff : 0 < 2 * Real.sqrt 2 * ħ * Real.sqrt (D_e / (m * r_e ^ 2)) := by positivity
  simp only [phoEnergyExact_def]
  nlinarith

/-- Direct ODE counterexample refuting the source paper's frequency identification
`Ω² = 4 D_e / (m r_e²)` (`main.tex:567`): on `U ≡ 1` at `r = 1` with `d = 3, ħ = m = D_e = r_e = 1,
ϖsq = 0, Mtotal = 0`, the PHO radial ODE differs from the harmonic ODE with `Ω = √4 = 2`. -/
theorem pho_paper_ode_counterexample (E : ℝ) :
    let Ω_paper := Real.sqrt (4 * 1 / (1 * (1 : ℝ) ^ 2))
    let δsq := (0 : ℝ) + 2 * 1 * 1 * (1 : ℝ) ^ 2 / 1 ^ 2
    radialDunklODE 3 1 1 0 0 E (phoPotential 1 1) (fun _ ↦ 1) 1 ≠
      radialDunklODE 3 1 1 0 δsq (E + 2 * 1) (harmonicRadialPotential 1 Ω_paper)
        (fun _ ↦ 1) 1 := by
  intro Ω_paper δsq
  have hΩ_sq : Ω_paper ^ 2 = 4 := by
    dsimp only [Ω_paper]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [radialDunklODE_eq_expr, radialDunklODE_eq_expr, phoPotential_def,
    harmonicRadialPotential_def, hΩ_sq]
  dsimp only [δsq]
  intro heq
  norm_num at heq
  linarith

/-- Even when paired with the paper's mismatched frequency `Ω_paper = √(4 D_e / (m r_e²)) = 2`,
the resulting harmonic eigenfunction `U_paper` solves the `Ω = 2` harmonic ODE with shifted energy
`phoEnergyPaper + 2`, yet `U_paper 1 ≠ 0` and it fails the actual PHO radial Dunkl–Schrödinger
eigenvalue equation at `r = 1`. -/
theorem pho_paper_ansatz_fails_pho_ode :
    let L_eff := phoEffectiveL 3 1 1 1 1 0 0
    let E_paper := phoEnergyPaper 3 0 1 1 1 1 0 0
    let U_paper := harmonicRadialEigenfun 1 1 2 L_eff 0 (E_paper + 2) 3
    U_paper 1 ≠ 0 ∧
      radialDunklOp 3 1 1 0 0 (phoPotential 1 1) U_paper 1 ≠ E_paper * U_paper 1 := by
  intro L_eff E_paper U_paper
  have hsqrt94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : (1 : ℝ) + (0 + (3 : ℝ) / 2) * (0 + (3 : ℝ) / 2 - 2) + 0 +
      2 * 1 * 1 * 1 ^ 2 / 1 ^ 2 = 9 / 4 := by norm_num
  have hL : L_eff = 1 / 2 := by
    dsimp only [L_eff]
    rw [phoEffectiveL_def]
    simp only [Nat.cast_ofNat]
    rw [hrad, hsqrt94]
    norm_num
  have hE : E_paper = 3 := by
    dsimp only [E_paper]
    rw [phoEnergyPaper_def]
    simp only [Nat.cast_zero, Nat.cast_ofNat]
    rw [hrad, hsqrt94]
    norm_num
  have hE_harm : E_paper + 2 = harmonicEnergy 3 0 1 2 L_eff 0 := by
    rw [hE, hL, harmonicEnergy_def]
    norm_num
  have hsep : (2 : ℝ) = 4 * L_eff * (L_eff + 0 + ((3 : ℝ) - 2) / 2) := by
    rw [hL]; norm_num
  have hb_ne : ∀ kn : ℕ, (kn : ℝ) ≠ -(((3 : ℝ) + 2 * 0) / 2 + 2 * L_eff) := by
    intro kn hkn
    have hge := phoEffectiveL_b_ge_one 3 1 1 1 1 0 0
    have hk0 : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
    change (kn : ℝ) = -(((3 : ℝ) + 2 * 0) / 2 + 2 * L_eff) at hkn
    linarith
  have hU_harm_ode : radialDunklODE 3 1 1 0 2 (E_paper + 2)
      (harmonicRadialPotential 1 2) U_paper 1 = 0 :=
    radialDunklODE_harmonicRadialEigenfun zero_lt_one zero_lt_one (by norm_num) zero_lt_one
      hsep hb_ne
  have hU_ne : U_paper 1 ≠ 0 := by
    dsimp only [U_paper]
    rw [harmonicRadialEigenfun_def, hE_harm]
    have hρ : 0 < harmonicRadialVar 1 2 1 1 :=
      harmonicRadialVar_pos zero_lt_one zero_lt_one (by norm_num) one_ne_zero
    have ha : L_eff + (((3 : ℕ) : ℝ) + 2 * 0) / 4 -
        harmonicEnergy 3 0 1 2 L_eff 0 / (2 * 1 * 2) = -(0 : ℕ) :=
      harmonicRadialParamA_eq_neg_nat one_ne_zero (by norm_num)
    have hval : SpecialFunctions.confluentHypergeometric (0 : ℝ)
        ((((3 : ℕ) : ℝ) + 2 * 0) / 2 + 2 * L_eff) (harmonicRadialVar 1 2 1 1) = 1 := by
      have hlag := confluentHypergeometric_neg_nat_eq_genLaguerre
        (b := (((3 : ℕ) : ℝ) + 2 * 0) / 2 + 2 * L_eff) 0
        (fun j hj ↦ (Nat.not_lt_zero j hj).elim) (harmonicRadialVar 1 2 1 1)
      simp only [Nat.cast_zero, neg_zero] at hlag
      rw [hlag, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero, Polynomial.eval_one,
        div_one, Polynomial.genLaguerre_zero, Polynomial.eval_one]
      ring
    rw [ha]
    simp only [Nat.cast_zero, neg_zero]
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hρ _).ne' (Real.exp_ne_zero _))
      one_ne_zero
  refine ⟨hU_ne, ?_⟩
  intro heq
  have hU_pho_ode : radialDunklODE 3 1 1 0 0 E_paper (phoPotential 1 1) U_paper 1 = 0 :=
    (radialDunklOp_eq_iff_radialDunklODE one_ne_zero one_ne_zero).mp heq
  have hdiff : radialDunklODE 3 1 1 0 0 E_paper (phoPotential 1 1) U_paper 1 -
      radialDunklODE 3 1 1 0 2 (E_paper + 2) (harmonicRadialPotential 1 2) U_paper 1 =
      2 * U_paper 1 := by
    rw [radialDunklODE_eq_expr, radialDunklODE_eq_expr, phoPotential_def,
      harmonicRadialPotential_def]
    norm_num
    ring
  rw [hU_pho_ode, hU_harm_ode, sub_zero] at hdiff
  exact hU_ne (by linarith)

end PseudoharmonicOscillator

end Papers.arxiv_2409_12653
