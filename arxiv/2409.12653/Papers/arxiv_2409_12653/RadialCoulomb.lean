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
public import Papers.arxiv_2409_12653.ConfluentBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import all Papers.arxiv_2409_12653.Operators
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Radial Dunkl–Schrödinger Equation with the Coulomb Potential

Formalizes Section 4 (`main.tex:580-645`) of `arXiv:2409.12653v1`:
* The `d`-dimensional radial Coulomb potential `coulombRadialPotential` (`V(r) = -e^2 / r`),
  decay parameter `coulombEta` (`η = √(-2 m E) / ħ`), confluent hypergeometric parameters
  `coulombParamA` (`A`) and `coulombParamB` (`B`), and radial eigenfunctions
  `coulombRadialEigenfun` (`main.tex:583-622`).
* Exact ODE reduction from `radialDunklODE` / `radialDunklOp` via the ansatz
  `U(r) = r^(2 L) exp(-η r) Ξ(r)` (`main.tex:590-600`) and substitution `ζ = 2 η r` to Kummer's
  equation (`main.tex:605-618`).
* Quantization condition `A = -n`, Coulomb energy spectrum `coulombEnergy` (`main.tex:626-635`),
  generalized Laguerre polynomial eigenfunctions `coulombLaguerreEigenfun` via
  `confluentHypergeometric_neg_nat_eq_genLaguerre`, `d = 3` specialization, and spectral
  monotonicity in `n` and `d`.
* Exact algebraic remainder identity (`main.tex:639-642`) and `Filter.Tendsto` large-`d`
  asymptotic expansion limits when `L` and `Mtotal` (`∑ μ_j`) are held fixed, together with
  separation-constant bridges and concrete 3D non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2409_12653.coulombRadialPotential`, `Papers.arxiv_2409_12653.coulombEta`,
  `Papers.arxiv_2409_12653.coulombParamA`, `Papers.arxiv_2409_12653.coulombParamB`,
  `Papers.arxiv_2409_12653.coulombRadialEigenfun`.
* `Papers.arxiv_2409_12653.radialDunklODE_coulomb_ansatz`,
  `Papers.arxiv_2409_12653.radialDunklODE_coulombRadialEigenfun`,
  `Papers.arxiv_2409_12653.radialDunklOp_coulombRadialEigenfun`.
* `Papers.arxiv_2409_12653.coulombEffN`, `Papers.arxiv_2409_12653.coulombEnergy`,
  `Papers.arxiv_2409_12653.coulombLaguerreEigenfun`,
  `Papers.arxiv_2409_12653.coulombRadialEigenfun_coulombEnergy_eq_genLaguerre`,
  `Papers.arxiv_2409_12653.radialDunklOp_coulombLaguerreEigenfun`.
* `Papers.arxiv_2409_12653.coulombEnergy_large_dim_remainder`,
  `Papers.arxiv_2409_12653.tendsto_sq_mul_coulombEnergy`,
  `Papers.arxiv_2409_12653.tendsto_cube_mul_coulombEnergy_sub`.

## Source correspondence

`main.tex` (`arXiv:2409.12653v1`), Section 4, lines 580–645.
Large-`d` asymptotics hold with `Mtotal = ∑ μ_j` held fixed (`o(d)`).
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Polynomial Topology

namespace Papers.arxiv_2409_12653

section PrivateOperators

private lemma radialDunklOp_def (d : ℕ) (ħ m Mtotal ϖsq : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    radialDunklOp d ħ m Mtotal ϖsq V U r =
      -(ħ ^ 2 / (2 * m)) *
          (deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r) +
        (V r + ħ ^ 2 * ϖsq / (2 * m * r ^ 2)) * U r := by rfl

private lemma radialDunklODE_def (d : ℕ) (ħ m Mtotal ϖsq E : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    radialDunklODE d ħ m Mtotal ϖsq E V U r =
      deriv (deriv U) r + ((d - 1 + 2 * Mtotal) / r) * deriv U r +
        (-(2 * m / ħ ^ 2) * V r - ϖsq / r ^ 2 + 2 * m * E / ħ ^ 2) * U r := by rfl

private lemma separationConst_def {d : ℕ} (μ : Fin d → ℝ) (ℓ : Fin (d - 1) → ℝ) :
    separationConst μ ℓ =
      let L := ∑ i : Fin (d - 1), ℓ i
      let M := ∑ j : Fin d, μ j
      4 * L * (L + M + ((d : ℝ) - 2) / 2) := by rfl

end PrivateOperators

section CoulombDefinitions

/-- Radial Coulomb potential `V(r) = -e² / r` (`main.tex:584`). -/
def coulombRadialPotential (e_charge r : ℝ) : ℝ :=
  -e_charge ^ 2 / r

/-- Definitional expansion of `coulombRadialPotential`. -/
theorem coulombRadialPotential_def (e_charge r : ℝ) :
    coulombRadialPotential e_charge r = -e_charge ^ 2 / r := by rfl

/-- Radial Coulomb decay parameter `η = √(-2 m E) / ħ` (`main.tex:593`). -/
def coulombEta (ħ m E : ℝ) : ℝ :=
  Real.sqrt (-2 * m * E) / ħ

/-- Definitional expansion of `coulombEta`. -/
theorem coulombEta_def (ħ m E : ℝ) :
    coulombEta ħ m E = Real.sqrt (-2 * m * E) / ħ := by rfl

/-- Positivity of `η` for bound-state energies `E < 0` with `0 < ħ` and `0 < m`. -/
theorem coulombEta_pos {ħ m E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hE : E < 0) :
    0 < coulombEta ħ m E := by
  rw [coulombEta_def]
  have harg : 0 < -2 * m * E := by nlinarith
  exact div_pos (Real.sqrt_pos.mpr harg) hħ

/-- Square identity `η² = -2 m E / ħ²` for `0 ≤ m`, `E ≤ 0`. -/
theorem coulombEta_sq {ħ m E : ℝ} (hm : 0 ≤ m) (hE : E ≤ 0) :
    (coulombEta ħ m E) ^ 2 = -2 * m * E / ħ ^ 2 := by
  rw [coulombEta_def, div_pow, Real.sq_sqrt (by nlinarith)]

/-- Upper Kummer parameter `A = 2 L + Mtotal + (d - 1) / 2 - m e² / (η ħ²)`
(`main.tex:615`). -/
def coulombParamA (d : ℕ) (ħ m e_charge η L Mtotal : ℝ) : ℝ :=
  2 * L + Mtotal + ((d : ℝ) - 1) / 2 - m * e_charge ^ 2 / (η * ħ ^ 2)

/-- Definitional expansion of `coulombParamA`. -/
theorem coulombParamA_def (d : ℕ) (ħ m e_charge η L Mtotal : ℝ) :
    coulombParamA d ħ m e_charge η L Mtotal =
      2 * L + Mtotal + ((d : ℝ) - 1) / 2 - m * e_charge ^ 2 / (η * ħ ^ 2) := by rfl

/-- Lower Kummer parameter `B = 4 L + 2 Mtotal + (d - 1)` (`main.tex:616-617`). -/
def coulombParamB (d : ℕ) (L Mtotal : ℝ) : ℝ :=
  4 * L + 2 * Mtotal + ((d : ℝ) - 1)

/-- Definitional expansion of `coulombParamB`. -/
theorem coulombParamB_def (d : ℕ) (L Mtotal : ℝ) :
    coulombParamB d L Mtotal = 4 * L + 2 * Mtotal + ((d : ℝ) - 1) := by rfl

/-- Positivity of `B` ensures `B ∉ -ℕ`. -/
theorem coulombParamB_not_negNat_of_pos {d : ℕ} {L Mtotal : ℝ}
    (hB : 0 < coulombParamB d L Mtotal) :
    ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal := by
  intro kn h
  have hkn : (0 : ℝ) ≤ (kn : ℝ) := Nat.cast_nonneg kn
  linarith

/-- Unnormalized radial Coulomb eigenfunction
`U(r) = r^(2 L) exp(-η r) ₁F₁(A; B; 2 η r)` (`main.tex:621-622`). -/
def coulombRadialEigenfun (d : ℕ) (ħ m e_charge L Mtotal E : ℝ) (r : ℝ) : ℝ :=
  let η := coulombEta ħ m E
  let A := coulombParamA d ħ m e_charge η L Mtotal
  let B := coulombParamB d L Mtotal
  r ^ (2 * L) * Real.exp (-η * r) * SpecialFunctions.confluentHypergeometric A B (2 * η * r)

/-- Definitional expansion of `coulombRadialEigenfun`. -/
theorem coulombRadialEigenfun_def (d : ℕ) (ħ m e_charge L Mtotal E : ℝ) (r : ℝ) :
    coulombRadialEigenfun d ħ m e_charge L Mtotal E r =
      r ^ (2 * L) * Real.exp (-coulombEta ħ m E * r) *
        SpecialFunctions.confluentHypergeometric
          (coulombParamA d ħ m e_charge (coulombEta ħ m E) L Mtotal)
          (coulombParamB d L Mtotal)
          (2 * coulombEta ħ m E * r) := by rfl

end CoulombDefinitions

section CoulombODEReduction

private lemma hasDerivAt_rpow_mul_exp (L η : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ (2 * L) * Real.exp (-η * s))
      ((2 * L / t - η) * (t ^ (2 * L) * Real.exp (-η * t))) t := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * L)) (2 * L * t ^ (2 * L - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-η * s)) ((-η) * Real.exp (-η * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -η * s) (-η) t := by
      simpa using (hasDerivAt_id t).const_mul (-η)
    simpa [mul_comm] using hlin.exp
  refine (hrpow.mul hexp).congr_deriv ?_
  rw [Real.rpow_sub_one ht (2 * L)]
  field_simp [ht]
  ring

private lemma hasDerivAt_ansatz_mul (L η : ℝ) {Ξ : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hΞ : DifferentiableAt ℝ Ξ t) :
    HasDerivAt (fun s : ℝ ↦ s ^ (2 * L) * Real.exp (-η * s) * Ξ s)
      ((t ^ (2 * L) * Real.exp (-η * t)) *
        (deriv Ξ t + (2 * L / t - η) * Ξ t)) t := by
  refine ((hasDerivAt_rpow_mul_exp L η ht).mul hΞ.hasDerivAt).congr_deriv ?_
  ring

/-- Linearity of `radialDunklODE` under scalar multiplication of the radial wavefunction
(representing the normalization constant `𝓝` in `main.tex:621-622`). -/
theorem radialDunklODE_const_mul (d : ℕ) (ħ m Mtotal ϖsq E : ℝ) (V U : ℝ → ℝ) (c r : ℝ) :
    radialDunklODE d ħ m Mtotal ϖsq E V (fun t ↦ c * U t) r =
      c * radialDunklODE d ħ m Mtotal ϖsq E V U r := by
  have h1 : deriv (fun t ↦ c * U t) = fun t ↦ c * deriv U t :=
    funext fun t ↦ deriv_const_mul_field c
  have h2 : deriv (deriv (fun t ↦ c * U t)) r = c * deriv (deriv U) r := by
    rw [h1, deriv_const_mul_field]
  rw [radialDunklODE_def, radialDunklODE_def, h2, h1]
  ring

/-- Linearity of `radialDunklOp` under scalar multiplication of the radial wavefunction. -/
theorem radialDunklOp_const_mul (d : ℕ) (ħ m Mtotal ϖsq : ℝ) (V U : ℝ → ℝ) (c r : ℝ) :
    radialDunklOp d ħ m Mtotal ϖsq V (fun t ↦ c * U t) r =
      c * radialDunklOp d ħ m Mtotal ϖsq V U r := by
  have h1 : deriv (fun t ↦ c * U t) = fun t ↦ c * deriv U t :=
    funext fun t ↦ deriv_const_mul_field c
  have h2 : deriv (deriv (fun t ↦ c * U t)) r = c * deriv (deriv U) r := by
    rw [h1, deriv_const_mul_field]
  rw [radialDunklOp_def, radialDunklOp_def, h2, h1]
  ring

/-- First-stage ansatz reduction (`main.tex:590-600`): substituting
`U(r) = r^(2 L) exp(-η r) Ξ(r)` into the Coulomb radial ODE yields
`r^(2 L) exp(-η r) * (Ξ''(r) + (B / r - 2 η) Ξ'(r) - (2 η A / r) Ξ(r))`. -/
theorem radialDunklODE_coulomb_ansatz (d : ℕ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (e_charge L Mtotal : ℝ) {E : ℝ} (hE : E < 0) {ϖsq : ℝ}
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    {Ξ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hΞ : ContDiffAt ℝ 2 Ξ r) :
    let η := coulombEta ħ m E
    let A := coulombParamA d ħ m e_charge η L Mtotal
    let B := coulombParamB d L Mtotal
    radialDunklODE d ħ m Mtotal ϖsq E (coulombRadialPotential e_charge)
        (fun t ↦ t ^ (2 * L) * Real.exp (-η * t) * Ξ t) r =
      r ^ (2 * L) * Real.exp (-η * r) *
        (deriv (deriv Ξ) r + (B / r - 2 * η) * deriv Ξ r - (2 * η * A / r) * Ξ r) := by
  intro η A B
  have hr_ne : r ≠ 0 := hr.ne'
  let P : ℝ → ℝ := fun t ↦ t ^ (2 * L) * Real.exp (-η * t)
  let U : ℝ → ℝ := fun t ↦ P t * Ξ t
  have hΞ_ev : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ Ξ t := by
    filter_upwards [hΞ.eventually (by simp)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hd1_at : ∀ t ≠ 0, DifferentiableAt ℝ Ξ t →
      deriv U t = P t * (deriv Ξ t + (2 * L / t - η) * Ξ t) :=
    fun t ht hdt ↦ (hasDerivAt_ansatz_mul L η ht hdt).deriv
  have hev_d1 : deriv U =ᶠ[𝓝 r] fun t ↦ P t * (deriv Ξ t + (2 * L / t - η) * Ξ t) := by
    filter_upwards [eventually_ne_nhds hr_ne, hΞ_ev] with t ht hdt
    exact hd1_at t ht hdt
  have hdΞ : DifferentiableAt ℝ (deriv Ξ) r :=
    (hΞ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 2 * L / t - η) (-(2 * L) / r ^ 2) r := by
    have hinv := (hasDerivAt_inv hr_ne).const_mul (2 * L)
    simpa [div_eq_mul_inv] using (hinv.sub_const η).congr_deriv (by ring)
  have hΞ_diff : DifferentiableAt ℝ Ξ r := hΞ.differentiableAt (by norm_num)
  have hd_fac : HasDerivAt (fun t ↦ deriv Ξ t + (2 * L / t - η) * Ξ t)
      (deriv (deriv Ξ) r + ((-(2 * L) / r ^ 2) * Ξ r + (2 * L / r - η) * deriv Ξ r)) r :=
    hdΞ.hasDerivAt.add (hd_inv.mul hΞ_diff.hasDerivAt)
  have hd_U1 : HasDerivAt (fun t ↦ P t * (deriv Ξ t + (2 * L / t - η) * Ξ t))
      (((2 * L / r - η) * P r) * (deriv Ξ r + (2 * L / r - η) * Ξ r) +
        P r * (deriv (deriv Ξ) r +
          ((-(2 * L) / r ^ 2) * Ξ r + (2 * L / r - η) * deriv Ξ r))) r :=
    (hasDerivAt_rpow_mul_exp L η hr_ne).mul hd_fac
  have hd2_val : deriv (deriv U) r =
      ((2 * L / r - η) * P r) * (deriv Ξ r + (2 * L / r - η) * Ξ r) +
        P r * (deriv (deriv Ξ) r +
          ((-(2 * L) / r ^ 2) * Ξ r + (2 * L / r - η) * deriv Ξ r)) := by
    rw [hev_d1.deriv_eq]
    exact hd_U1.deriv
  have hd1_val : deriv U r = P r * (deriv Ξ r + (2 * L / r - η) * Ξ r) :=
    hd1_at r hr_ne hΞ_diff
  have hη_sq : η ^ 2 = -2 * m * E / ħ ^ 2 := coulombEta_sq hm.le hE.le
  have hE_eq : 2 * m * E / ħ ^ 2 = -(η ^ 2) := by rw [hη_sq]; ring
  have hη_ne : η ≠ 0 := (coulombEta_pos hħ hm hE).ne'
  rw [radialDunklODE_def, hd2_val, hd1_val, coulombRadialPotential_def]
  dsimp only [U, P, A, B]
  rw [hϖ, coulombParamA_def, coulombParamB_def, hE_eq]
  field_simp [hr_ne, hħ.ne', hη_ne]
  ring

/-- Substitution `ζ = 2 η r` reducing the `Ξ` ODE (`main.tex:595-600`) to Kummer's confluent
hypergeometric ODE (`main.tex:605-612`). -/
theorem coulomb_kummer_change_of_var (A B : ℝ) {η r : ℝ} (hη : η ≠ 0) (hr : r ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f (2 * η * r)) :
    let Ξ : ℝ → ℝ := fun t ↦ f (2 * η * t)
    deriv (deriv Ξ) r + (B / r - 2 * η) * deriv Ξ r - (2 * η * A / r) * Ξ r =
      (2 * η / r) *
        ((2 * η * r) * deriv (deriv f) (2 * η * r) +
          (B - 2 * η * r) * deriv f (2 * η * r) - A * f (2 * η * r)) := by
  intro Ξ
  have hlin_c : ContinuousAt (fun t : ℝ ↦ 2 * η * t) r :=
    (continuous_const.mul continuous_id).continuousAt
  have hf_ev : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ f (2 * η * t) := by
    have hev : ∀ᶠ z in 𝓝 (2 * η * r), DifferentiableAt ℝ f z := by
      filter_upwards [hf.eventually (by simp)] with z hz
      exact hz.differentiableAt (by norm_num)
    exact hlin_c.tendsto.eventually hev
  have hd1_ev : deriv Ξ =ᶠ[𝓝 r] fun t ↦ 2 * η * deriv f (2 * η * t) := by
    filter_upwards [hf_ev] with t ht
    have hcomp : HasDerivAt (fun s ↦ f (2 * η * s)) (deriv f (2 * η * t) * (2 * η)) t :=
      ht.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul (2 * η))
    exact hcomp.deriv.trans (by ring)
  have hd1_r : deriv Ξ r = 2 * η * deriv f (2 * η * r) := hd1_ev.self_of_nhds
  have hdf : DifferentiableAt ℝ (deriv f) (2 * η * r) :=
    (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd2_r : deriv (deriv Ξ) r = 4 * η ^ 2 * deriv (deriv f) (2 * η * r) := by
    rw [hd1_ev.deriv_eq]
    have hcomp : HasDerivAt (fun t ↦ 2 * η * deriv f (2 * η * t))
        (2 * η * (deriv (deriv f) (2 * η * r) * (2 * η))) r :=
      (hdf.hasDerivAt.comp r
        (by simpa using (hasDerivAt_id r).const_mul (2 * η))).const_mul (2 * η)
    exact hcomp.deriv.trans (by ring)
  rw [hd2_r, hd1_r]
  dsimp only [Ξ]
  field_simp [hη, hr]
  ring

/-- **Exact radial Coulomb ODE solution (`main.tex:595-622`)**: for `0 < ħ`, `0 < m`, `E < 0`,
`0 < r`, `ϖsq = 4 L (L + Mtotal + (d - 2) / 2)`, and `B ∉ -ℕ`, `coulombRadialEigenfun` solves
`radialDunklODE = 0`. -/
theorem radialDunklODE_coulombRadialEigenfun (d : ℕ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (e_charge L Mtotal : ℝ) {E : ℝ} (hE : E < 0) {ϖsq : ℝ}
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal)
    {r : ℝ} (hr : 0 < r) :
    radialDunklODE d ħ m Mtotal ϖsq E (coulombRadialPotential e_charge)
      (coulombRadialEigenfun d ħ m e_charge L Mtotal E) r = 0 := by
  let η := coulombEta ħ m E
  let A := coulombParamA d ħ m e_charge η L Mtotal
  let B := coulombParamB d L Mtotal
  let f : ℝ → ℝ := fun z ↦ SpecialFunctions.confluentHypergeometric A B z
  have hf_smooth : ContDiff ℝ ⊤ f := contDiff_confluentHypergeometric_real A hb
  have hΞ_cd : ContDiffAt ℝ 2 (fun t ↦ f (2 * η * t)) r :=
    (hf_smooth.contDiffAt.of_le le_top).comp r
      ((contDiff_const.mul contDiff_id).contDiffAt.of_le le_top)
  have hU_eq : coulombRadialEigenfun d ħ m e_charge L Mtotal E =
      fun t ↦ t ^ (2 * L) * Real.exp (-η * t) * f (2 * η * t) := by
    ext t; exact coulombRadialEigenfun_def d ħ m e_charge L Mtotal E t
  have hη_ne : η ≠ 0 := (coulombEta_pos hħ hm hE).ne'
  rw [hU_eq, radialDunklODE_coulomb_ansatz d hħ hm e_charge L Mtotal hE hϖ hr hΞ_cd]
  rw [coulomb_kummer_change_of_var A B hη_ne hr.ne' (hf_smooth.contDiffAt.of_le le_top)]
  have hode := confluentHypergeometric_ode_real A hb (2 * η * r)
  dsimp only [f]
  rw [hode, mul_zero, mul_zero]

/-- **Exact radial Coulomb operator eigenvalue equation (`main.tex:583-622`)**. -/
theorem radialDunklOp_coulombRadialEigenfun (d : ℕ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (e_charge L Mtotal : ℝ) {E : ℝ} (hE : E < 0) {ϖsq : ℝ}
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal)
    {r : ℝ} (hr : 0 < r) :
    radialDunklOp d ħ m Mtotal ϖsq (coulombRadialPotential e_charge)
        (coulombRadialEigenfun d ħ m e_charge L Mtotal E) r =
      E * coulombRadialEigenfun d ħ m e_charge L Mtotal E r :=
  (radialDunklOp_eq_iff_radialDunklODE hħ.ne' hm.ne').mpr
    (radialDunklODE_coulombRadialEigenfun d hħ hm e_charge L Mtotal hE hϖ hb hr)

/-- Normalized radial Coulomb eigenfunction `𝓝 * U(r)` (`main.tex:621-622`) satisfies the same
radial Dunkl–Schrödinger eigenvalue equation. -/
theorem radialDunklOp_norm_mul_coulombRadialEigenfun (d : ℕ) {ħ m : ℝ} (hħ : 0 < ħ)
    (hm : 0 < m) (e_charge L Mtotal : ℝ) {E : ℝ} (hE : E < 0) {ϖsq : ℝ}
    (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal)
    (N_norm : ℝ) {r : ℝ} (hr : 0 < r) :
    radialDunklOp d ħ m Mtotal ϖsq (coulombRadialPotential e_charge)
        (fun t ↦ N_norm * coulombRadialEigenfun d ħ m e_charge L Mtotal E t) r =
      E * (N_norm * coulombRadialEigenfun d ħ m e_charge L Mtotal E r) := by
  rw [radialDunklOp_const_mul,
    radialDunklOp_coulombRadialEigenfun d hħ hm e_charge L Mtotal hE hϖ hb hr]
  ring

end CoulombODEReduction

section CoulombSpectrum

/-- Effective Coulomb principal quantum number
`n_eff = n + 2 L + Mtotal + (d - 1) / 2` (`main.tex:633-635`). -/
def coulombEffN (d n : ℕ) (L Mtotal : ℝ) : ℝ :=
  (n : ℝ) + 2 * L + Mtotal + ((d : ℝ) - 1) / 2

/-- Definitional expansion of `coulombEffN`. -/
theorem coulombEffN_def (d n : ℕ) (L Mtotal : ℝ) :
    coulombEffN d n L Mtotal = (n : ℝ) + 2 * L + Mtotal + ((d : ℝ) - 1) / 2 := by rfl

/-- Bound-state Coulomb energy eigenvalue
`E_{n, ℓ₁, ..., ℓ_{d-1}, d} = -(m e⁴ / (2 ħ²)) / (n + 2 L + Mtotal + (d - 1) / 2)²`
(`main.tex:632-635`). -/
def coulombEnergy (d n : ℕ) (ħ m e_charge L Mtotal : ℝ) : ℝ :=
  -(m * e_charge ^ 4 / (2 * ħ ^ 2)) / (coulombEffN d n L Mtotal) ^ 2

/-- Definitional expansion of `coulombEnergy`. -/
theorem coulombEnergy_def (d n : ℕ) (ħ m e_charge L Mtotal : ℝ) :
    coulombEnergy d n ħ m e_charge L Mtotal =
      -(m * e_charge ^ 4 / (2 * ħ ^ 2)) / (coulombEffN d n L Mtotal) ^ 2 := by rfl

/-- Generalized Laguerre radial Coulomb eigenfunction
`r^(2 L) exp(-η_n r) L_n^{(B - 1)}(2 η_n r)` at `E = coulombEnergy d n ...`. -/
def coulombLaguerreEigenfun (d n : ℕ) (ħ m e_charge L Mtotal : ℝ) (r : ℝ) : ℝ :=
  let η := m * e_charge ^ 2 / (ħ ^ 2 * coulombEffN d n L Mtotal)
  let B := coulombParamB d L Mtotal
  r ^ (2 * L) * Real.exp (-η * r) *
    (Polynomial.genLaguerre ℝ (B - 1) n).eval (2 * η * r)

/-- Definitional expansion of `coulombLaguerreEigenfun`. -/
theorem coulombLaguerreEigenfun_def (d n : ℕ) (ħ m e_charge L Mtotal : ℝ) (r : ℝ) :
    coulombLaguerreEigenfun d n ħ m e_charge L Mtotal r =
      r ^ (2 * L) * Real.exp (-(m * e_charge ^ 2 / (ħ ^ 2 * coulombEffN d n L Mtotal)) * r) *
        (Polynomial.genLaguerre ℝ (coulombParamB d L Mtotal - 1) n).eval
          (2 * (m * e_charge ^ 2 / (ħ ^ 2 * coulombEffN d n L Mtotal)) * r) := by rfl

/-- Bound-state energies `coulombEnergy` are strictly negative when `0 < ħ`, `0 < m`,
`e_charge ≠ 0`, and `coulombEffN ≠ 0`. -/
theorem coulombEnergy_neg {d n : ℕ} {ħ m e_charge L Mtotal : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : coulombEffN d n L Mtotal ≠ 0) :
    coulombEnergy d n ħ m e_charge L Mtotal < 0 := by
  rw [coulombEnergy_def, neg_div, neg_lt_zero]
  have he2 : 0 < e_charge ^ 2 := sq_pos_of_ne_zero he
  have hsq : 0 < (coulombEffN d n L Mtotal) ^ 2 := sq_pos_of_ne_zero hneff
  positivity

/-- Decay parameter `η` evaluated at `E = coulombEnergy` (`main.tex:593, 626-635`). -/
theorem coulombEta_coulombEnergy (d n : ℕ) {ħ m e_charge L Mtotal : ℝ}
    (hħ : 0 < ħ) (hm : 0 ≤ m) (hneff : 0 < coulombEffN d n L Mtotal) :
    coulombEta ħ m (coulombEnergy d n ħ m e_charge L Mtotal) =
      m * e_charge ^ 2 / (ħ ^ 2 * coulombEffN d n L Mtotal) := by
  rw [coulombEta_def, coulombEnergy_def]
  have hneff_ne : coulombEffN d n L Mtotal ≠ 0 := hneff.ne'
  have harg : -2 * m * (-(m * e_charge ^ 4 / (2 * ħ ^ 2)) / (coulombEffN d n L Mtotal) ^ 2) =
      (m * e_charge ^ 2 / (ħ * coulombEffN d n L Mtotal)) ^ 2 := by
    field_simp [hħ.ne', hneff_ne]
  rw [harg, Real.sqrt_sq (by positivity)]
  field_simp [hħ.ne', hneff_ne]

/-- **Quantization condition (`main.tex:626-628`)**: at `E = coulombEnergy`, `A = -n`. -/
theorem coulombParamA_coulombEnergy (d n : ℕ) {ħ m e_charge L Mtotal : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal) :
    coulombParamA d ħ m e_charge
        (coulombEta ħ m (coulombEnergy d n ħ m e_charge L Mtotal)) L Mtotal =
      -(n : ℝ) := by
  rw [coulombEta_coulombEnergy d n hħ hm.le hneff, coulombParamA_def]
  have hneff_ne : coulombEffN d n L Mtotal ≠ 0 := hneff.ne'
  rw [coulombEffN_def] at hneff_ne ⊢
  field_simp [hħ.ne', hm.ne', he, hneff_ne]
  ring

/-- **Generalized Laguerre polynomial reduction (`main.tex:621-635`)**: at `E = coulombEnergy`,
`coulombRadialEigenfun` equals `(n ! / (B)_n) * r^(2 L) exp(-η r) L_n^{(B - 1)}(2 η r)`. -/
theorem coulombRadialEigenfun_coulombEnergy_eq_genLaguerre (d n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) (r : ℝ) :
    let η := m * e_charge ^ 2 / (ħ ^ 2 * coulombEffN d n L Mtotal)
    let B := coulombParamB d L Mtotal
    coulombRadialEigenfun d ħ m e_charge L Mtotal
        (coulombEnergy d n ħ m e_charge L Mtotal) r =
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval B) *
        (r ^ (2 * L) * Real.exp (-η * r) *
          (Polynomial.genLaguerre ℝ (B - 1) n).eval (2 * η * r)) := by
  intro η B
  have hη : coulombEta ħ m (coulombEnergy d n ħ m e_charge L Mtotal) = η :=
    coulombEta_coulombEnergy d n hħ hm.le hneff
  have hA : coulombParamA d ħ m e_charge η L Mtotal = -(n : ℝ) := by
    rw [← hη]
    exact coulombParamA_coulombEnergy d n hħ hm he hneff
  have hb' : ∀ j < n, B + (j : ℝ) ≠ 0 := fun j _ hj ↦ hb j (by linarith)
  rw [coulombRadialEigenfun_def, hη, hA,
    confluentHypergeometric_neg_nat_eq_genLaguerre n hb']
  dsimp only [B]
  ring

/-- Bridge between `coulombRadialEigenfun` at `E = coulombEnergy` and
`coulombLaguerreEigenfun`. -/
theorem coulombRadialEigenfun_coulombEnergy_eq_laguerreEigenfun (d n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) (r : ℝ) :
    coulombRadialEigenfun d ħ m e_charge L Mtotal
        (coulombEnergy d n ħ m e_charge L Mtotal) r =
      ((n ! : ℝ) / (ascPochhammer ℝ n).eval (coulombParamB d L Mtotal)) *
        coulombLaguerreEigenfun d n ħ m e_charge L Mtotal r := by
  rw [coulombLaguerreEigenfun_def]
  exact coulombRadialEigenfun_coulombEnergy_eq_genLaguerre d n hħ hm he hneff hb r

/-- `coulombRadialEigenfun` at `E = coulombEnergy` solves the radial Dunkl–Schrödinger
eigenvalue equation (`main.tex:621-635`). -/
theorem radialDunklOp_coulombRadialEigenfun_coulombEnergy (d n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal)
    {ϖsq : ℝ} (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) {r : ℝ} (hr : 0 < r) :
    radialDunklOp d ħ m Mtotal ϖsq (coulombRadialPotential e_charge)
        (coulombRadialEigenfun d ħ m e_charge L Mtotal
          (coulombEnergy d n ħ m e_charge L Mtotal)) r =
      coulombEnergy d n ħ m e_charge L Mtotal *
        coulombRadialEigenfun d ħ m e_charge L Mtotal
          (coulombEnergy d n ħ m e_charge L Mtotal) r :=
  radialDunklOp_coulombRadialEigenfun d hħ hm e_charge L Mtotal
    (coulombEnergy_neg hħ hm he hneff.ne') hϖ hb hr

/-- `coulombLaguerreEigenfun` solves the radial Dunkl–Schrödinger ODE with eigenvalue
`coulombEnergy d n ħ m e_charge L Mtotal`. -/
theorem radialDunklODE_coulombLaguerreEigenfun (d n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal)
    {ϖsq : ℝ} (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) {r : ℝ} (hr : 0 < r) :
    radialDunklODE d ħ m Mtotal ϖsq (coulombEnergy d n ħ m e_charge L Mtotal)
        (coulombRadialPotential e_charge)
        (coulombLaguerreEigenfun d n ħ m e_charge L Mtotal) r = 0 := by
  let c : ℝ := (n ! : ℝ) / (ascPochhammer ℝ n).eval (coulombParamB d L Mtotal)
  have hpoch_ne : (ascPochhammer ℝ n).eval (coulombParamB d L Mtotal) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hb j (by linarith)
  have hc_ne : c ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hpoch_ne
  have hfun : coulombLaguerreEigenfun d n ħ m e_charge L Mtotal =
      fun t ↦ c⁻¹ * coulombRadialEigenfun d ħ m e_charge L Mtotal
        (coulombEnergy d n ħ m e_charge L Mtotal) t := by
    ext t
    rw [coulombRadialEigenfun_coulombEnergy_eq_laguerreEigenfun d n hħ hm he hneff hb t]
    dsimp only [c]
    field_simp [hc_ne]
  have hode := radialDunklODE_coulombRadialEigenfun d hħ hm e_charge L Mtotal
    (coulombEnergy_neg hħ hm he hneff.ne') hϖ hb hr
  rw [hfun, radialDunklODE_const_mul, hode, mul_zero]

/-- `coulombLaguerreEigenfun` solves the radial Dunkl–Schrödinger eigenvalue equation with
eigenvalue `coulombEnergy d n ħ m e_charge L Mtotal`. -/
theorem radialDunklOp_coulombLaguerreEigenfun (d n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n L Mtotal)
    {ϖsq : ℝ} (hϖ : ϖsq = 4 * L * (L + Mtotal + ((d : ℝ) - 2) / 2))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d L Mtotal) {r : ℝ} (hr : 0 < r) :
    radialDunklOp d ħ m Mtotal ϖsq (coulombRadialPotential e_charge)
        (coulombLaguerreEigenfun d n ħ m e_charge L Mtotal) r =
      coulombEnergy d n ħ m e_charge L Mtotal *
        coulombLaguerreEigenfun d n ħ m e_charge L Mtotal r :=
  (radialDunklOp_eq_iff_radialDunklODE hħ.ne' hm.ne').mpr
    (radialDunklODE_coulombLaguerreEigenfun d n hħ hm he hneff hϖ hb hr)

end CoulombSpectrum

section SpectralPropertiesAndAsymptotics

/-- Three-dimensional specialization (`d = 3`, `main.tex:637`):
`E_{n, ℓ₁, ℓ₂, 3} = -(m e⁴ / (2 ħ²)) / (n + 2 L + Mtotal + 1)²`. -/
theorem coulombEnergy_three (n : ℕ) (ħ m e_charge L Mtotal : ℝ) :
    coulombEnergy 3 n ħ m e_charge L Mtotal =
      -(m * e_charge ^ 4 / (2 * ħ ^ 2)) / ((n : ℝ) + 2 * L + Mtotal + 1) ^ 2 := by
  rw [coulombEnergy_def, coulombEffN_def]
  ring_nf

private lemma coulombEnergy_lt_of_effN_lt {d₁ d₂ n₁ n₂ : ℕ}
    {ħ m e_charge L₁ L₂ M₁ M₂ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d₁ n₁ L₁ M₁)
    (h12 : coulombEffN d₁ n₁ L₁ M₁ < coulombEffN d₂ n₂ L₂ M₂) :
    coulombEnergy d₁ n₁ ħ m e_charge L₁ M₁ < coulombEnergy d₂ n₂ ħ m e_charge L₂ M₂ := by
  rw [coulombEnergy_def, coulombEnergy_def, neg_div, neg_div, neg_lt_neg_iff]
  have hsq : (coulombEffN d₁ n₁ L₁ M₁) ^ 2 < (coulombEffN d₂ n₂ L₂ M₂) ^ 2 := by nlinarith
  have he2 : 0 < e_charge ^ 2 := sq_pos_of_ne_zero he
  have hC : 0 < m * e_charge ^ 4 / (2 * ħ ^ 2) := by positivity
  exact div_lt_div_of_pos_left hC (sq_pos_of_ne_zero hneff.ne') hsq

/-- Strict monotonicity of bound-state Coulomb energy levels in the radial quantum number `n`
(`n₁ < n₂ → E_{n₁} < E_{n₂} < 0`). -/
theorem coulombEnergy_strictMono_nat (d : ℕ) {n₁ n₂ : ℕ} (hn : n₁ < n₂)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n₁ L Mtotal) :
    coulombEnergy d n₁ ħ m e_charge L Mtotal < coulombEnergy d n₂ ħ m e_charge L Mtotal := by
  refine coulombEnergy_lt_of_effN_lt hħ hm he hneff ?_
  rw [coulombEffN_def, coulombEffN_def]
  have hlt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hn
  linarith

/-- Strict monotonicity of bound-state Coulomb energy levels in the spatial dimension `d`
when `L` and `Mtotal` are fixed (`d₁ < d₂ → E_{d₁} < E_{d₂} < 0`). -/
theorem coulombEnergy_strictMono_dim {d₁ d₂ : ℕ} (hd : d₁ < d₂) (n : ℕ)
    {ħ m e_charge L Mtotal : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d₁ n L Mtotal) :
    coulombEnergy d₁ n ħ m e_charge L Mtotal < coulombEnergy d₂ n ħ m e_charge L Mtotal := by
  refine coulombEnergy_lt_of_effN_lt hħ hm he hneff ?_
  rw [coulombEffN_def, coulombEffN_def]
  have hlt : (d₁ : ℝ) < (d₂ : ℝ) := Nat.cast_lt.mpr hd
  linarith

/-- **Exact algebraic remainder identity for the large-`d` expansion (`main.tex:639-642`)**:
for `c = n + 2 L + Mtotal - 1 / 2`, `(d : ℝ) ≠ 0`, and `(d : ℝ) / 2 + c ≠ 0`,
`E_d - (-(2 m e⁴ / ħ²) (1/d² - 4 c / d³)) = -(2 m e⁴ / ħ²) (c² (3 d + 4 c) / (d³ (d/2 + c)²))`. -/
theorem coulombEnergy_large_dim_remainder (d n : ℕ) (ħ m e_charge L Mtotal : ℝ)
    (hd : (d : ℝ) ≠ 0) (hdc : (d : ℝ) / 2 + ((n : ℝ) + 2 * L + Mtotal - 1 / 2) ≠ 0) :
    let c := (n : ℝ) + 2 * L + Mtotal - 1 / 2
    coulombEnergy d n ħ m e_charge L Mtotal -
        (-(2 * m * e_charge ^ 4 / ħ ^ 2) * (1 / (d : ℝ) ^ 2 - 4 * c / (d : ℝ) ^ 3)) =
      -(2 * m * e_charge ^ 4 / ħ ^ 2) *
        (c ^ 2 * (3 * (d : ℝ) + 4 * c) / ((d : ℝ) ^ 3 * ((d : ℝ) / 2 + c) ^ 2)) := by
  intro c
  let K : ℝ := -(2 * m * e_charge ^ 4 / ħ ^ 2)
  have heff : coulombEffN d n L Mtotal = ((d : ℝ) + 2 * c) / 2 := by
    rw [coulombEffN_def]; dsimp only [c]; ring
  have hdc' : (d : ℝ) + 2 * c ≠ 0 := by intro h; dsimp only [c] at h; exact hdc (by linarith)
  rw [coulombEnergy_def, heff]
  have hnum : -(m * e_charge ^ 4 / (2 * ħ ^ 2)) = K / 4 := by dsimp only [K]; ring
  rw [hnum, show (d : ℝ) / 2 + c = ((d : ℝ) + 2 * c) / 2 by ring]
  change K / 4 / (((d : ℝ) + 2 * c) / 2) ^ 2 - K * (1 / (d : ℝ) ^ 2 - 4 * c / (d : ℝ) ^ 3) =
    K * (c ^ 2 * (3 * (d : ℝ) + 4 * c) / ((d : ℝ) ^ 3 * (((d : ℝ) + 2 * c) / 2) ^ 2))
  field_simp [hd, hdc']
  ring

/-- **Leading large-`d` Coulomb energy limit (`main.tex:639-642`)**:
`d² E_d → -(2 m e⁴ / ħ²)` as `d → ∞` with `L` and `Mtotal = ∑ μ_j` held fixed. -/
theorem tendsto_sq_mul_coulombEnergy (n : ℕ) (ħ m e_charge L Mtotal : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2 * coulombEnergy d n ħ m e_charge L Mtotal)
      Filter.atTop (nhds (-(2 * m * e_charge ^ 4 / ħ ^ 2))) := by
  let c : ℝ := (n : ℝ) + 2 * L + Mtotal - 1 / 2
  let K : ℝ := -(2 * m * e_charge ^ 4 / ħ ^ 2)
  have hdiv : Tendsto (fun d : ℕ ↦ 2 * c / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun d : ℕ ↦ (1 + 2 * c / (d : ℝ)) ^ 2) atTop (nhds ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add hdiv).pow 2
  have hlim : Tendsto (fun d : ℕ ↦ K / (1 + 2 * c / (d : ℝ)) ^ 2) atTop (nhds K) := by
    have hinv := (hden.inv₀ (by norm_num)).const_mul K
    simpa [add_zero, one_pow, inv_one, mul_one] using hinv.congr fun d ↦ (div_eq_mul_inv K _).symm
  refine hlim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (-2 * c))
  filter_upwards [eventually_ge_atTop N] with d hd
  have hd_gt : max (0 : ℝ) (-2 * c) < (d : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hd)
  have hd_ne : (d : ℝ) ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hd_gt).ne'
  have hdc_ne : (d : ℝ) + 2 * c ≠ 0 := by
    have hgt : -2 * c < (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hd_gt
    linarith
  have heff : coulombEffN d n L Mtotal = ((d : ℝ) + 2 * c) / 2 := by
    rw [coulombEffN_def]; dsimp only [c]; ring
  rw [coulombEnergy_def, heff]
  have hnum : -(m * e_charge ^ 4 / (2 * ħ ^ 2)) = K / 4 := by dsimp only [K]; ring
  rw [hnum]
  have hden_ne : 1 + 2 * c / (d : ℝ) ≠ 0 := by
    rw [show 1 + 2 * c / (d : ℝ) = ((d : ℝ) + 2 * c) / (d : ℝ) by field_simp [hd_ne]]
    exact div_ne_zero hdc_ne hd_ne
  field_simp [hd_ne, hdc_ne, hden_ne]
  ring

/-- **Subleading `O(d⁻³)` large-`d` Coulomb correction limit (`main.tex:639-642`)**:
`d³ (E_d - (-(2 m e⁴ / ħ²) / d²)) → (8 m e⁴ / ħ²) (n + 2 L + Mtotal - 1 / 2)` as `d → ∞`. -/
theorem tendsto_cube_mul_coulombEnergy_sub (n : ℕ) (ħ m e_charge L Mtotal : ℝ) :
    Filter.Tendsto
      (fun d : ℕ ↦ (d : ℝ) ^ 3 *
        (coulombEnergy d n ħ m e_charge L Mtotal -
          (-(2 * m * e_charge ^ 4 / ħ ^ 2) / (d : ℝ) ^ 2)))
      Filter.atTop
      (nhds ((8 * m * e_charge ^ 4 / ħ ^ 2) * ((n : ℝ) + 2 * L + Mtotal - 1 / 2))) := by
  let c : ℝ := (n : ℝ) + 2 * L + Mtotal - 1 / 2
  let K : ℝ := -(2 * m * e_charge ^ 4 / ħ ^ 2)
  have h1d : Tendsto (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3d : Tendsto (fun d : ℕ ↦ 3 / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4c : Tendsto (fun d : ℕ ↦ 4 * c / (d : ℝ) ^ 2) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow, one_pow, mul_zero] using
      (tendsto_const_nhds (x := 4 * c)).mul (h1d.pow 2)
  have hnum : Tendsto (fun d : ℕ ↦ c ^ 2 * (3 / (d : ℝ) + 4 * c / (d : ℝ) ^ 2))
      atTop (nhds 0) := by
    simpa [add_zero, mul_zero] using (tendsto_const_nhds (x := c ^ 2)).mul (h3d.add h4c)
  have hcd : Tendsto (fun d : ℕ ↦ c / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun d : ℕ ↦ ((1 : ℝ) / 2 + c / (d : ℝ)) ^ 2)
      atTop (nhds ((1 / 2 + 0) ^ 2)) :=
    (tendsto_const_nhds.add hcd).pow 2
  have hrem : Tendsto
      (fun d : ℕ ↦ K * (c ^ 2 * (3 / (d : ℝ) + 4 * c / (d : ℝ) ^ 2) /
        ((1 : ℝ) / 2 + c / (d : ℝ)) ^ 2))
      atTop (nhds 0) := by
    have hq := hnum.div hden (by norm_num)
    simpa [zero_div, mul_zero] using (tendsto_const_nhds (x := K)).mul hq
  have hlim : Tendsto
      (fun d : ℕ ↦ -4 * K * c +
        K * (c ^ 2 * (3 / (d : ℝ) + 4 * c / (d : ℝ) ^ 2) / ((1 : ℝ) / 2 + c / (d : ℝ)) ^ 2))
      atTop (nhds (-4 * K * c)) := by
    simpa [add_zero] using tendsto_const_nhds.add hrem
  have htarget : -4 * K * c =
      (8 * m * e_charge ^ 4 / ħ ^ 2) * ((n : ℝ) + 2 * L + Mtotal - 1 / 2) := by
    dsimp only [K, c]; ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (0 : ℝ) (-2 * c))
  filter_upwards [eventually_ge_atTop N] with d hd
  have hd_gt : max (0 : ℝ) (-2 * c) < (d : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hd)
  have hd_ne : (d : ℝ) ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hd_gt).ne'
  have hdc_ne : (d : ℝ) / 2 + c ≠ 0 := by
    have hgt : -2 * c < (d : ℝ) := lt_of_le_of_lt (le_max_right _ _) hd_gt
    linarith
  have hrem_eq := coulombEnergy_large_dim_remainder d n ħ m e_charge L Mtotal hd_ne hdc_ne
  have hsplit : coulombEnergy d n ħ m e_charge L Mtotal - K / (d : ℝ) ^ 2 =
      -4 * K * c / (d : ℝ) ^ 3 +
        K * (c ^ 2 * (3 * (d : ℝ) + 4 * c) / ((d : ℝ) ^ 3 * ((d : ℝ) / 2 + c) ^ 2)) := by
    dsimp only [K, c] at hrem_eq ⊢
    linear_combination hrem_eq
  have hhalf_ne : (1 : ℝ) / 2 + c / (d : ℝ) ≠ 0 := by
    rw [show (1 : ℝ) / 2 + c / (d : ℝ) = ((d : ℝ) / 2 + c) / (d : ℝ) by field_simp [hd_ne]]
    exact div_ne_zero hdc_ne hd_ne
  rw [hsplit]
  dsimp only [K]
  field_simp [hd_ne, hdc_ne, hhalf_ne]
  ring

end SpectralPropertiesAndAsymptotics

section SeparationBridgeAndWitnesses

/-- Coulomb radial eigenvalue theorem instantiated directly with angular quantum numbers
`ℓ : Fin (d - 1) → ℝ`, Dunkl parameters `μ : Fin d → ℝ`, and `ϖsq = separationConst μ ℓ`. -/
theorem radialDunklOp_coulombRadialEigenfun_separation {d : ℕ} (μ : Fin d → ℝ)
    (ℓ : Fin (d - 1) → ℝ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (e_charge : ℝ) {E : ℝ}
    (hE : E < 0)
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d (∑ i : Fin (d - 1), ℓ i) (∑ j : Fin d, μ j))
    {r : ℝ} (hr : 0 < r) :
    let L := ∑ i : Fin (d - 1), ℓ i
    let Mtotal := ∑ j : Fin d, μ j
    radialDunklOp d ħ m Mtotal (separationConst μ ℓ) (coulombRadialPotential e_charge)
        (coulombRadialEigenfun d ħ m e_charge L Mtotal E) r =
      E * coulombRadialEigenfun d ħ m e_charge L Mtotal E r :=
  radialDunklOp_coulombRadialEigenfun d hħ hm e_charge _ _ hE
    (separationConst_def μ ℓ) hb hr

/-- Laguerre bound-state Coulomb theorem instantiated directly with `ℓ : Fin (d - 1) → ℝ`,
`μ : Fin d → ℝ`, and `ϖsq = separationConst μ ℓ`. -/
theorem radialDunklOp_coulombLaguerreEigenfun_separation {d : ℕ} (n : ℕ) (μ : Fin d → ℝ)
    (ℓ : Fin (d - 1) → ℝ) {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {e_charge : ℝ}
    (he : e_charge ≠ 0)
    (hneff : 0 < coulombEffN d n (∑ i : Fin (d - 1), ℓ i) (∑ j : Fin d, μ j))
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB d (∑ i : Fin (d - 1), ℓ i) (∑ j : Fin d, μ j))
    {r : ℝ} (hr : 0 < r) :
    let L := ∑ i : Fin (d - 1), ℓ i
    let Mtotal := ∑ j : Fin d, μ j
    radialDunklOp d ħ m Mtotal (separationConst μ ℓ) (coulombRadialPotential e_charge)
        (coulombLaguerreEigenfun d n ħ m e_charge L Mtotal) r =
      coulombEnergy d n ħ m e_charge L Mtotal *
        coulombLaguerreEigenfun d n ħ m e_charge L Mtotal r :=
  radialDunklOp_coulombLaguerreEigenfun d n hħ hm he hneff
    (separationConst_def μ ℓ) hb hr

/-- Non-vacuity 3D ground-state witness (`d = 3, n = 0, ħ = 1, m = 1, e_charge = 1, L = 0,
Mtotal = 0`): `E₀ = -1 / 2`, `U(r) = exp(-r)`, solving `H_r U = (-1 / 2) U` for all `0 < r`. -/
theorem coulomb_3d_ground_witness :
    coulombEffN 3 0 0 0 = 1 ∧
      coulombEnergy 3 0 1 1 1 0 0 = -(1 / 2) ∧
      (∀ r : ℝ, coulombLaguerreEigenfun 3 0 1 1 1 0 0 r = Real.exp (-r)) ∧
      (∀ r : ℝ, 0 < r →
        radialDunklOp 3 1 1 0 0 (coulombRadialPotential 1) (fun t ↦ Real.exp (-t)) r =
          -(1 / 2) * Real.exp (-r)) := by
  have heff : coulombEffN 3 0 0 0 = 1 := by rw [coulombEffN_def]; norm_num
  have hE : coulombEnergy 3 0 1 1 1 0 0 = -(1 / 2) := by
    rw [coulombEnergy_three]; norm_num
  have hlag : ∀ r : ℝ, coulombLaguerreEigenfun 3 0 1 1 1 0 0 r = Real.exp (-r) := by
    intro r
    rw [coulombLaguerreEigenfun_def, heff]
    simp [Polynomial.genLaguerre_zero]
  refine ⟨heff, hE, hlag, fun r hr ↦ ?_⟩
  have hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB 3 0 0 :=
    coulombParamB_not_negNat_of_pos (by rw [coulombParamB_def]; norm_num)
  have hop := radialDunklOp_coulombLaguerreEigenfun 3 0 (ħ := 1) (m := 1) (e_charge := 1)
    (L := 0) (Mtotal := 0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [heff]; norm_num) (ϖsq := 0) (by norm_num) hb hr
  have hfun : coulombLaguerreEigenfun 3 0 1 1 1 0 0 = fun t : ℝ ↦ Real.exp (-t) :=
    funext hlag
  rw [hfun, hE] at hop
  exact hop

/-- Non-vacuity deformed excited-state witness (`d = 3, n = 1, ħ = 1, m = 1, e_charge = 1,
L = 1, Mtotal = 1 / 2`, `ϖ² = 8`): `E = -2 / 81`, verifying joint satisfiability with nonzero
angular momentum and nonzero Dunkl deformation. -/
theorem coulomb_3d_deformed_witness :
    coulombEffN 3 1 1 (1 / 2) = 9 / 2 ∧
      coulombEnergy 3 1 1 1 1 1 (1 / 2) = -(2 / 81) ∧
      ∀ r : ℝ, 0 < r →
        radialDunklOp 3 1 1 (1 / 2) 8 (coulombRadialPotential 1)
            (coulombLaguerreEigenfun 3 1 1 1 1 1 (1 / 2)) r =
          -(2 / 81) * coulombLaguerreEigenfun 3 1 1 1 1 1 (1 / 2) r := by
  have heff : coulombEffN 3 1 1 (1 / 2) = 9 / 2 := by rw [coulombEffN_def]; norm_num
  have hE : coulombEnergy 3 1 1 1 1 1 (1 / 2) = -(2 / 81) := by
    rw [coulombEnergy_three]; norm_num
  have hb : ∀ kn : ℕ, (kn : ℝ) ≠ -coulombParamB 3 1 (1 / 2) :=
    coulombParamB_not_negNat_of_pos (by rw [coulombParamB_def]; norm_num)
  refine ⟨heff, hE, fun r hr ↦ ?_⟩
  have hop := radialDunklOp_coulombLaguerreEigenfun 3 1 (ħ := 1) (m := 1) (e_charge := 1)
    (L := 1) (Mtotal := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [heff]; norm_num) (ϖsq := 8) (by norm_num) hb hr
  rwa [hE] at hop

end SeparationBridgeAndWitnesses

end Papers.arxiv_2409_12653
