module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v1),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2401_04586.PlanarDunklPolar
public import Papers.arxiv_2401_04586.RadialCoulombQES

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Dunkl-Coulomb and Quasi-Exactly Solvable Planar Coulomb Eigenstates

Formalizes Section 4 of Quesne (2024), `arXiv:2401.04586v1`
(`main.tex` lines 232–302, Eqs. (20)–(27)) under standard Lean
axioms:
1. Polar separation and radial similarity transformation for the planar Dunkl-Coulomb problem.
2. Exactly solvable (ES) planar Dunkl-Coulomb eigenvalues (with repaired denominator square),
   generalized Laguerre radial eigenstates, full 2D Hamiltonian eigenvalue equation, and weighted
   planar `L²` integrability.
3. Quasi-exactly solvable (QES) planar Dunkl-Coulomb potentials, fixed energy, polynomial-ansatz
   eigenstates, repaired Sturm nodal-count ordering `posRootsCount (p k) = n - k`, completeness in
   degree `≤ n`, and ground-state minimality at `k = Fin.last n` under regularity
   `0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1`.
4. Explicit `n = 0` solution (valid for all `-1/2 < μ₁, μ₂`) and repaired `n = 1` eigenstates
   pairing `α₀ = b + s` (`1` node, excited) with `2aρ + b - s` and `α₁ = b - s` (`0` nodes,
   ground state) with `2aρ + b + s`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### Section 1: Planar Coulomb Potential and Radial Reduction -/

/-- The attractive planar Dunkl-Coulomb potential `-α / (2 * ρ)` on `ℝ × ℝ`. -/
def planarCoulombPotential (α : ℝ) (p : ℝ × ℝ) : ℝ := -α / (2 * polarRadius p)
theorem planarCoulombPotential_def (α : ℝ) :
    planarCoulombPotential α = fun p : ℝ × ℝ ↦ -α / (2 * polarRadius p) := by rfl
@[simp, grind =] theorem planarCoulombPotential_apply (α : ℝ) (p : ℝ × ℝ) :
    planarCoulombPotential α p = -α / (2 * polarRadius p) := by rfl

/-- The planar radial Dunkl differential operator with radial potential `vRad` and angular
quantum number `ν`. -/
def planarCoulombRadialOp (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
    (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ)
theorem planarCoulombRadialOp_def (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) :
    planarCoulombRadialOp μ₁ μ₂ ν vRad R = fun ρ ↦
      (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) := by rfl
@[simp, grind =] theorem planarCoulombRadialOp_apply (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) (ρ : ℝ) :
    planarCoulombRadialOp μ₁ μ₂ ν vRad R ρ =
      (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) := by rfl

private lemma planarCoulombRadialOp_const_mul_of_eqOn_Ioi (μ₁ μ₂ ν : ℝ) (vRad : ℝ → ℝ)
    {R₁ R₂ : ℝ → ℝ} (c : ℝ) (hEq : ∀ r > 0, R₁ r = c * R₂ r) {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν vRad R₁ ρ = c * planarCoulombRadialOp μ₁ μ₂ ν vRad R₂ ρ := by
  have hev : R₁ =ᶠ[𝓝 ρ] fun r ↦ c * R₂ r :=
    Filter.mem_of_superset (Ioi_mem_nhds hρ) fun r hr ↦ hEq r hr
  have hd_ev : deriv R₁ =ᶠ[𝓝 ρ] fun r ↦ c * deriv R₂ r := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    have hr_ev : R₁ =ᶠ[𝓝 r] fun t ↦ c * R₂ t :=
      Filter.mem_of_superset (Ioi_mem_nhds hr) fun t ht ↦ hEq t ht
    rw [hr_ev.deriv_eq, deriv_const_mul_field']
  have hd1 : deriv R₁ ρ = c * deriv R₂ ρ := by rw [hev.deriv_eq, deriv_const_mul_field']
  have hd2 : deriv (deriv R₁) ρ = c * deriv (deriv R₂) ρ := by
    rw [hd_ev.deriv_eq, deriv_const_mul_field']
  rw [planarCoulombRadialOp_apply, planarCoulombRadialOp_apply, hEq ρ hρ, hd1, hd2]; ring

private lemma planarCoulombRadialOp_congr_Ioi (μ₁ μ₂ ν : ℝ) (vRad : ℝ → ℝ)
    {R₁ R₂ : ℝ → ℝ} (hEq : ∀ r > 0, R₁ r = R₂ r) {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν vRad R₁ ρ = planarCoulombRadialOp μ₁ μ₂ ν vRad R₂ ρ := by
  simpa using planarCoulombRadialOp_const_mul_of_eqOn_Ioi μ₁ μ₂ ν vRad 1
    (fun r hr ↦ by rw [one_mul]; exact hEq r hr) hρ

private lemma contDiffOn_const_mul_of_eqOn_Ioi {R₁ R₂ : ℝ → ℝ} (c : ℝ)
    (hEq : ∀ r > 0, R₁ r = c * R₂ r) (hR₂ : ContDiffOn ℝ 2 R₂ (Ioi 0)) :
    ContDiffOn ℝ 2 R₁ (Ioi 0) :=
  (contDiffOn_const.mul hR₂).congr fun r hr ↦ hEq r hr

/-- **Polar separation with angular Dunkl eigenfunctions**: for `ε₁, ε₂ ∈ {0, 1}` and any
radial potential `vRad`, the 2D Dunkl Hamiltonian on `polarSep R (dunklAngularEigenfun ...)`
reduces to `planarCoulombRadialOp` away from the coordinate axes. -/
theorem dunklHamiltonian2D_polarSep_dunklAngularEigenfun (μ₁ μ₂ : ℝ) (vRad R : ℝ → ℝ)
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hR : ContDiffAt ℝ 2 R (polarRadius (x, y))) :
    let ρ := polarRadius (x, y);
    let φ := polarAngle (x, y);
    dunklHamiltonian2D μ₁ μ₂ (fun q ↦ vRad (polarRadius q))
        (polarSep R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)) (x, y) =
      planarCoulombRadialOp μ₁ μ₂ (nuVal ε₁ ε₂ m) vRad R ρ *
        dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ := by
  intro ρ φ
  have hxy : x = ρ * Real.cos φ ∧ y = ρ * Real.sin φ := by
    simpa [ρ, φ, polarCoord, polarRadius_apply, polarAngle_apply, Prod.ext_iff] using
      (polarCoord.left_inv (Or.inr hy : (x, y) ∈ polarCoord.source)).symm
  have hc : Real.cos φ ≠ 0 := fun h ↦ hx (by rw [hxy.1, h, mul_zero])
  have hs : Real.sin φ ≠ 0 := fun h ↦ hy (by rw [hxy.2, h, mul_zero])
  rw [dunklHamiltonian2D_polarSep μ₁ μ₂ vRad R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
      (dunklAngularEigenfun_periodic μ₁ μ₂ ε₁ ε₂ m)
      ((contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).of_le le_top) hx hy hR,
    angularDunklOp_dunklAngularEigenfun μ₁ μ₂ hε₁ hε₂ m hc hs,
    planarCoulombRadialOp_apply]
  ring

/-- **Radial similarity for `planarCoulombRadialOp`**: substituting
`R(r) = r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q(r)` produces the effective 3D radial equation with angular
momentum `l = 2 * ν + μ₁ + μ₂ - 1 / 2`. -/
theorem planarCoulombRadialOp_similarity (μ₁ μ₂ ν : ℝ) (vRad Q : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffAt ℝ 2 Q ρ) :
    let R : ℝ → ℝ := fun r ↦ r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r;
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    planarCoulombRadialOp μ₁ μ₂ ν vRad R ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        (-deriv (deriv Q) ρ + (2 * vRad ρ + l * (l + 1) / ρ ^ 2) * Q ρ) := by
  intro R l
  have hsim := radialSimilarity_eq μ₁ μ₂ ν hρ hQ
  dsimp only at hsim
  rw [planarCoulombRadialOp_apply]
  linear_combination (1 / 2 : ℝ) * hsim

/-- **2D eigenvalue bridge**: any `C^2` radial eigenfunction `R` on `(0, ∞)` of
`planarCoulombRadialOp` yields a 2D separated eigenstate of `dunklHamiltonian2D` on
`{ (x, y) | x ≠ 0 ∧ y ≠ 0 }`. -/
theorem dunklHamiltonian2D_polarSep_of_radialEq {μ₁ μ₂ : ℝ} (vRad R : ℝ → ℝ)
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) (E : ℝ)
    (hR_cd : ContDiffOn ℝ 2 R (Ioi 0))
    (hR_ode : ∀ ρ > 0,
      planarCoulombRadialOp μ₁ μ₂ (nuVal ε₁ ε₂ m) vRad R ρ = E * R ρ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dunklHamiltonian2D μ₁ μ₂ (fun q ↦ vRad (polarRadius q))
        (polarSep R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)) (x, y) =
      E * polarSep R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) (x, y) := by
  have hp_ne : (x, y) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
  have hρ : 0 < polarRadius (x, y) := by
    rw [polarRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)
  rw [dunklHamiltonian2D_polarSep_dunklAngularEigenfun μ₁ μ₂ vRad R hε₁ hε₂ m hx hy
      (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds hρ)),
    hR_ode _ hρ, polarSep_of_ne_zero _ _ hp_ne]
  ring

private lemma one_le_two_mul_nuVal_of_pos {ε₁ ε₂ m : ℕ} (hν : 0 < nuVal ε₁ ε₂ m) :
    1 ≤ 2 * nuVal ε₁ ε₂ m := by
  rw [nuVal_apply] at hν ⊢
  have hne : 2 * m + (ε₁ + ε₂) ≠ 0 := by
    intro h0
    have hm0 : m = 0 := by omega
    have he0 : ε₁ + ε₂ = 0 := by omega
    simp [hm0, he0] at hν
  have h1 : (1 : ℝ) ≤ ((2 * m + (ε₁ + ε₂) : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  linarith [show ((2 * m + (ε₁ + ε₂) : ℕ) : ℝ) = 2 * ((m : ℝ) + ((ε₁ + ε₂ : ℕ) : ℝ) / 2) by
    push_cast; ring]

/-- Whenever `0 < nuVal ε₁ ε₂ m` (every angular mode except `(0, 0, 0)`) and `-1/2 < μ₁, μ₂`,
the planar QES regularity condition `0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1` holds automatically. -/
theorem four_nu_add_two_mu_add_one_pos_of_nu_pos {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁)
    (hμ₂ : -1 / 2 < μ₂) {ε₁ ε₂ m : ℕ} (hν : 0 < nuVal ε₁ ε₂ m) :
    0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1 := by
  linarith [one_le_two_mul_nuVal_of_pos hν]

/-- Whenever `-1 / 2 < μ₁ + μ₂`, the planar QES regularity condition
`0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1` holds for all angular modes `(ε₁, ε₂, m)`. -/
theorem four_nu_add_two_mu_add_one_pos_of_sum {μ₁ μ₂ : ℝ} (hsum : -1 / 2 < μ₁ + μ₂)
    (ε₁ ε₂ m : ℕ) : 0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1 := by
  have h0 : 0 ≤ nuVal ε₁ ε₂ m := by rw [nuVal_apply]; positivity
  linarith

/-! ### Section 2: Exactly Solvable Planar Dunkl-Coulomb Problem -/

/-- Repaired ES planar Dunkl-Coulomb energy `-(α ^ 2) / (8 * (k + 2ν + μ₁ + μ₂ + 1/2) ^ 2)`. -/
def planarESCoulombEnergy (α μ₁ μ₂ ν : ℝ) (k : ℕ) : ℝ :=
  -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2)
theorem planarESCoulombEnergy_def (α μ₁ μ₂ ν : ℝ) :
    planarESCoulombEnergy α μ₁ μ₂ ν =
      fun k : ℕ ↦ -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2) := by rfl
@[simp, grind =] theorem planarESCoulombEnergy_apply (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombEnergy α μ₁ μ₂ ν k =
      -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2) := by rfl

/-- Scale parameter `β = α / (k + 2ν + μ₁ + μ₂ + 1/2)` for the ES planar Dunkl-Coulomb
problem. -/
def planarESCoulombBeta (α μ₁ μ₂ ν : ℝ) (k : ℕ) : ℝ :=
  α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)
theorem planarESCoulombBeta_def (α μ₁ μ₂ ν : ℝ) :
    planarESCoulombBeta α μ₁ μ₂ ν =
      fun k : ℕ ↦ α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) := by rfl
@[simp, grind =] theorem planarESCoulombBeta_apply (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombBeta α μ₁ μ₂ ν k =
      α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) := by rfl

/-- The `k`-th ES planar Dunkl-Coulomb radial eigenfunction
`exp (-1/2 * β * ρ) * (β * ρ)^(2ν) * L_k^{(4ν + 2μ₁ + 2μ₂)}(β * ρ)`. -/
def planarESCoulombRadial (α μ₁ μ₂ ν : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * planarESCoulombBeta α μ₁ μ₂ ν k * ρ) *
    (planarESCoulombBeta α μ₁ μ₂ ν k * ρ) ^ (2 * ν) *
    (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k).eval (planarESCoulombBeta α μ₁ μ₂ ν k * ρ)
theorem planarESCoulombRadial_def (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombRadial α μ₁ μ₂ ν k = fun ρ ↦
      Real.exp (-(1 / 2 : ℝ) * planarESCoulombBeta α μ₁ μ₂ ν k * ρ) *
        (planarESCoulombBeta α μ₁ μ₂ ν k * ρ) ^ (2 * ν) *
        (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k).eval
          (planarESCoulombBeta α μ₁ μ₂ ν k * ρ) := by rfl
@[simp, grind =] theorem planarESCoulombRadial_apply (α μ₁ μ₂ ν : ℝ) (k : ℕ) (ρ : ℝ) :
    planarESCoulombRadial α μ₁ μ₂ ν k ρ =
      Real.exp (-(1 / 2 : ℝ) * planarESCoulombBeta α μ₁ μ₂ ν k * ρ) *
        (planarESCoulombBeta α μ₁ μ₂ ν k * ρ) ^ (2 * ν) *
        (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k).eval
          (planarESCoulombBeta α μ₁ μ₂ ν k * ρ) := by rfl

/-- Bridge between `planarESCoulombEnergy` and `radialCoulombEnergy` with
`l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem planarESCoulombEnergy_eq (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombEnergy α μ₁ μ₂ ν k =
      (1 / 2 : ℝ) * radialCoulombEnergy α (2 * ν + μ₁ + μ₂ - 1 / 2) k := by
  rw [planarESCoulombEnergy_apply, radialCoulombEnergy_apply,
    show (k : ℝ) + (2 * ν + μ₁ + μ₂ - 1 / 2) + 1 = (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2 by ring,
    show 8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2 =
      2 * (4 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2) by ring, ← div_div]
  ring

/-- Bridge between `planarESCoulombBeta` and `radialCoulombBeta` with
`l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem planarESCoulombBeta_eq (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombBeta α μ₁ μ₂ ν k = radialCoulombBeta α (2 * ν + μ₁ + μ₂ - 1 / 2) k := by
  rw [planarESCoulombBeta_apply, radialCoulombBeta_apply]; congr 1; ring

/-- With the repaired energy `-(α^2) / (8 * (...)^2)`, the identity `β = √(-8 * E)` holds. -/
theorem sqrt_neg_eight_mul_planarESCoulombEnergy {α μ₁ μ₂ ν : ℝ} {k : ℕ} (hα : 0 < α)
    (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) :
    Real.sqrt (-8 * planarESCoulombEnergy α μ₁ μ₂ ν k) = planarESCoulombBeta α μ₁ μ₂ ν k := by
  rw [planarESCoulombEnergy_apply, planarESCoulombBeta_apply,
    show -8 * (-(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) ^ 2)) =
      (α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 by field_simp [hk.ne']]
  exact Real.sqrt_sq (div_pos hα hk).le

/-- Positivity of the ES planar Dunkl-Coulomb denominator `k + 2ν + μ₁ + μ₂ + 1/2` holds
automatically whenever `1 ≤ k`, `0 < ν`, or `-1/2 < μ₁ + μ₂` (under `-1/2 < μ₁, μ₂`). -/
theorem planarESCoulomb_denom_pos {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    (ε₁ ε₂ m k : ℕ) (h : 1 ≤ k ∨ 0 < nuVal ε₁ ε₂ m ∨ -1 / 2 < μ₁ + μ₂) :
    0 < (k : ℝ) + 2 * nuVal ε₁ ε₂ m + μ₁ + μ₂ + 1 / 2 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hν0 : 0 ≤ nuVal ε₁ ε₂ m := by rw [nuVal_apply]; positivity
  rcases h with hk | hν | hsum
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · linarith [one_le_two_mul_nuVal_of_pos hν]
  · linarith

/-- Proportionality of `planarESCoulombRadial` to the similarity-transformed 3D Coulomb
eigenfunction `ρ ^ (-(μ₁ + μ₂ + 1/2)) * radialCoulombEigenfun α (2ν + μ₁ + μ₂ - 1/2) k ρ`. -/
theorem planarESCoulombRadial_eq_rpow_mul_radialCoulombEigenfun {α μ₁ μ₂ ν : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    planarESCoulombRadial α μ₁ μ₂ ν k ρ =
      (planarESCoulombBeta α μ₁ μ₂ ν k) ^ (2 * ν) *
        (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
          radialCoulombEigenfun α (2 * ν + μ₁ + μ₂ - 1 / 2) k ρ) := by
  set β := planarESCoulombBeta α μ₁ μ₂ ν k
  have hβ : 0 < β := div_pos hα hk
  rw [planarESCoulombRadial_apply, radialCoulombEigenfun_apply, ← planarESCoulombBeta_eq,
    Real.mul_rpow hβ.le hρ.le,
    show 2 * (2 * ν + μ₁ + μ₂ - 1 / 2) + 1 = 4 * ν + 2 * μ₁ + 2 * μ₂ by ring,
    show β ^ (2 * ν) * (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * (Real.exp (-(1 / 2 : ℝ) * β * ρ) *
      ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) *
        (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k).eval (β * ρ))) =
      Real.exp (-(1 / 2 : ℝ) * β * ρ) * (β ^ (2 * ν) *
        (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1))) *
          (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k).eval (β * ρ) by ring,
    ← Real.rpow_add hρ, show -(μ₁ + μ₂ + 1 / 2) + (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) = 2 * ν by ring]

private lemma radialCoulombHam_radialCoulombEigenfun_of_ne (α l : ℝ) (k : ℕ)
    (hk_ne : (k : ℝ) + l + 1 ≠ 0) {r : ℝ} (hr : 0 < r) :
    radialCoulombHam α l (radialCoulombEigenfun α l k) r =
      radialCoulombEnergy α l k * radialCoulombEigenfun α l k r := by
  set β := radialCoulombBeta α l k
  set L := genLaguerre ℝ (2 * l + 1) k
  set φ := radialCoulombEigenfun α l k
  let c : ℝ := -(1 / 2 : ℝ) * β
  have hφ_eq : φ = fun u : ℝ ↦ Real.exp (c * u) * u ^ (l + 1) * L.eval (β * u) :=
    funext fun u ↦ radialCoulombEigenfun_apply α l k u
  have h1 : ∀ t > 0, HasDerivAt φ
      (Real.exp (c * t) * t ^ l * ((c * t + (l + 1)) * L.eval (β * t) +
        β * t * L.derivative.eval (β * t))) t := by
    intro t ht
    have hpow : t ^ (l + 1) = t * t ^ l := by rw [Real.rpow_add ht, Real.rpow_one, mul_comm]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t :=
      (((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by ring)
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ (l + 1)) ((l + 1) * t ^ l) t := by
      simpa [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (x := t) (p := l + 1) (Or.inl ht.ne'))
    have hbt : HasDerivAt (fun u : ℝ ↦ β * u) β t :=
      ((hasDerivAt_id' t).const_mul β).congr_deriv (mul_one β)
    have hpoly : HasDerivAt (fun u : ℝ ↦ L.eval (β * u)) (β * L.derivative.eval (β * t)) t :=
      ((L.hasDerivAt (β * t)).comp t hbt).congr_deriv (by ring)
    rw [hφ_eq]
    refine ((hexp.mul hrp).mul hpoly).congr_deriv ?_
    dsimp only [Pi.mul_apply]; rw [hpow]; ring
  let d1 : ℝ → ℝ := fun t ↦ Real.exp (c * t) * t ^ l *
    ((c * t + (l + 1)) * L.eval (β * t) + β * t * L.derivative.eval (β * t))
  have hev : deriv φ =ᶠ[𝓝 r] d1 :=
    Filter.mem_of_superset (Ioi_mem_nhds hr) fun t ht ↦ (h1 t ht).deriv
  have hd_pre : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) * t ^ l)
      (c * Real.exp (c * r) * r ^ l + Real.exp (c * r) * (l * r ^ (l - 1))) r :=
    ((((hasDerivAt_id' r).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by ring)).mul
      (Real.hasDerivAt_rpow_const (x := r) (p := l) (Or.inl hr.ne'))
  have hd_in : HasDerivAt
      (fun t : ℝ ↦ (c * t + (l + 1)) * L.eval (β * t) + β * t * L.derivative.eval (β * t))
      (c * L.eval (β * r) + (c * r + (l + 1)) * (β * L.derivative.eval (β * r)) +
        (β * L.derivative.eval (β * r) +
          β * r * (β * L.derivative.derivative.eval (β * r)))) r := by
    have hbr : HasDerivAt (fun t : ℝ ↦ β * t) β r :=
      ((hasDerivAt_id' r).const_mul β).congr_deriv (mul_one β)
    have hp0 : HasDerivAt (fun t : ℝ ↦ L.eval (β * t)) (β * L.derivative.eval (β * r)) r :=
      ((L.hasDerivAt (β * r)).comp r hbr).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun t : ℝ ↦ L.derivative.eval (β * t))
        (β * L.derivative.derivative.eval (β * r)) r :=
      ((L.derivative.hasDerivAt (β * r)).comp r hbr).congr_deriv (by ring)
    have ha1 : HasDerivAt (fun t : ℝ ↦ c * t + (l + 1)) c r :=
      (((hasDerivAt_id' r).const_mul c).congr_deriv (mul_one c)).add_const (l + 1)
    exact (ha1.mul hp0).add (hbr.mul hp1)
  have hpow1 : r ^ (l + 1) = r * r ^ l := by rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
  have hpowm : r ^ (l - 1) = r ^ l / r := by rw [Real.rpow_sub hr, Real.rpow_one]
  have hode := congrArg (eval (β * r)) (genLaguerre_ode ℝ (2 * l + 1) k)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at hode
  have hβ : α = ((k : ℝ) + l + 1) * β := by
    dsimp only [β]; rw [radialCoulombBeta_apply]; field_simp [hk_ne]
  have hE : radialCoulombEnergy α l k = -(1 / 4 : ℝ) * β ^ 2 := by
    rw [radialCoulombEnergy_apply, hβ]; field_simp [hk_ne]
  have hα_div : -α / r = -(((k : ℝ) + l + 1) * β) / r := by rw [hβ]
  have hd1 : deriv d1 r = _ := (hd_pre.mul hd_in).deriv
  rw [radialCoulombHam_apply, radialCoulombPotential_apply, hev.deriv_eq, hd1, hE, hφ_eq, hα_div]
  dsimp only [β, L, c] at *
  rw [hpow1, hpowm]
  field_simp [hr.ne']
  linear_combination -16 * r * radialCoulombBeta α l k * hode

/-- Smoothness (`C^2`) of `planarESCoulombRadial α μ₁ μ₂ ν k` on `(0, ∞)`. -/
theorem contDiffOn_planarESCoulombRadial {α μ₁ μ₂ ν : ℝ} (hα : 0 < α) {k : ℕ}
    (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) :
    ContDiffOn ℝ 2 (planarESCoulombRadial α μ₁ μ₂ ν k) (Ioi 0) :=
  contDiffOn_const_mul_of_eqOn_Ioi ((planarESCoulombBeta α μ₁ μ₂ ν k) ^ (2 * ν))
    (fun _ hr ↦ planarESCoulombRadial_eq_rpow_mul_radialCoulombEigenfun hα hk hr)
    ((contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).mul
      (contDiffOn_radialCoulombEigenfun α (2 * ν + μ₁ + μ₂ - 1 / 2) k))

/-- **ES Planar Dunkl-Coulomb Radial Equation**: on `ρ > 0`, `planarESCoulombRadial` solves the
radial Dunkl-Coulomb eigenvalue equation with energy `planarESCoulombEnergy α μ₁ μ₂ ν k`. -/
theorem planarESCoulomb_radialEq {α μ₁ μ₂ ν : ℝ} (hα : 0 < α) {k : ℕ}
    (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν (fun r ↦ -α / (2 * r))
        (planarESCoulombRadial α μ₁ μ₂ ν k) ρ =
      planarESCoulombEnergy α μ₁ μ₂ ν k * planarESCoulombRadial α μ₁ μ₂ ν k ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  let c : ℝ := (planarESCoulombBeta α μ₁ μ₂ ν k) ^ (2 * ν)
  have hQ_cd : ContDiffAt ℝ 2 (radialCoulombEigenfun α l k) ρ :=
    (contDiffOn_radialCoulombEigenfun α l k).contDiffAt (isOpen_Ioi.mem_nhds hρ)
  have hk_ne : (k : ℝ) + l + 1 ≠ 0 := by
    rw [show (k : ℝ) + l + 1 = (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2 by dsimp [l]; ring]; exact hk.ne'
  have hode := radialCoulombHam_radialCoulombEigenfun_of_ne α l k hk_ne hρ
  rw [radialCoulombHam_apply, radialCoulombPotential_apply] at hode
  rw [planarCoulombRadialOp_const_mul_of_eqOn_Ioi μ₁ μ₂ ν (fun r ↦ -α / (2 * r)) c
      (fun r hr ↦ planarESCoulombRadial_eq_rpow_mul_radialCoulombEigenfun hα hk hr) hρ,
    planarCoulombRadialOp_similarity μ₁ μ₂ ν (fun r ↦ -α / (2 * r))
      (radialCoulombEigenfun α l k) hρ hQ_cd,
    show 2 * (-α / (2 * ρ)) = -α / ρ by ring, hode, planarESCoulombEnergy_eq,
    planarESCoulombRadial_eq_rpow_mul_radialCoulombEigenfun hα hk hρ]
  dsimp only [c, l]; ring

/-- **ES Planar Dunkl-Coulomb 2D Eigenvalue Equation**: away from the coordinate axes (`x ≠ 0`,
`y ≠ 0`), `polarSep (planarESCoulombRadial ...) (dunklAngularEigenfun ...)` is an eigenstate of
`dunklHamiltonian2D` with potential `planarCoulombPotential α`. -/
theorem planarESCoulomb_dunklHamiltonian2D {α μ₁ μ₂ : ℝ} (hα : 0 < α) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m k : ℕ)
    (hk : 0 < (k : ℝ) + 2 * nuVal ε₁ ε₂ m + μ₁ + μ₂ + 1 / 2)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m;
    let ψ := polarSep (planarESCoulombRadial α μ₁ μ₂ ν k)
      (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m);
    dunklHamiltonian2D μ₁ μ₂ (planarCoulombPotential α) ψ (x, y) =
      planarESCoulombEnergy α μ₁ μ₂ ν k * ψ (x, y) := by
  intro ν ψ
  rw [planarCoulombPotential_def]
  exact dunklHamiltonian2D_polarSep_of_radialEq (fun r ↦ -α / (2 * r))
    (planarESCoulombRadial α μ₁ μ₂ ν k) hε₁ hε₂ m (planarESCoulombEnergy α μ₁ μ₂ ν k)
    (contDiffOn_planarESCoulombRadial hα hk) (fun _ hρ ↦ planarESCoulomb_radialEq hα hk hρ) hx hy

/-- Radial weighted `L²` integrability of `planarESCoulombRadial α μ₁ μ₂ ν k` on `(0, ∞)`. -/
theorem integrableOn_planarESCoulombRadial_sq {α μ₁ μ₂ ν : ℝ} (hα : 0 < α) (hμ₁ : -1 / 2 < μ₁)
    (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) {k : ℕ}
    (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) :
    IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarESCoulombRadial α μ₁ μ₂ ν k ρ) ^ 2) (Ioi 0) := by
  set β := planarESCoulombBeta α μ₁ μ₂ ν k
  set P := (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k) ^ 2
  have hβ : 0 < β := div_pos hα hk
  have heq : EqOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (planarESCoulombRadial α μ₁ μ₂ ν k ρ) ^ 2)
      (fun ρ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        (β ^ (4 * ν) * P.coeff j * β ^ j) *
          (ρ ^ (4 * ν + 2 * μ₁ + 2 * μ₂ + 1 + (j : ℝ)) * Real.exp (-β * ρ ^ (1 : ℝ))))
      (Ioi 0) := by
    intro ρ hρ; dsimp only
    rw [planarESCoulombRadial_apply, mul_pow, mul_pow, ← Real.exp_nat_mul,
      Real.mul_rpow hβ.le hρ.le, mul_pow,
      show (β ^ (2 * ν)) ^ 2 = β ^ (4 * ν) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; congr 1; ring,
      show (ρ ^ (2 * ν)) ^ 2 = ρ ^ (4 * ν) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; congr 1; ring,
      ← eval_pow, show P = (genLaguerre ℝ (4 * ν + 2 * μ₁ + 2 * μ₂) k) ^ 2 from rfl,
      P.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ρ ^ (4 * ν + 2 * μ₁ + 2 * μ₂ + 1 + (j : ℝ)) =
        ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * ρ ^ (4 * ν) * ρ ^ j by
      rw [← Real.rpow_natCast ρ j, ← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; ring,
      Real.rpow_one, mul_pow,
      show Real.exp ((2 : ℕ) * (-(1 / 2 : ℝ) * β * ρ)) = Real.exp (-β * ρ) by
        congr 1; push_cast; ring]
    dsimp only [β, P]; ring
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
  refine integrable_finsetSum _ fun j _ ↦ ?_
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) one_pos hβ).const_mul _

/-- **ES Planar Dunkl-Coulomb 2D Weighted `L²` Integrability** under `-1/2 < μ₁, μ₂`, `0 < α`,
and `0 < k + 2ν + μ₁ + μ₂ + 1/2`. -/
theorem integrable_planarESCoulomb_sq {α μ₁ μ₂ : ℝ} (hα : 0 < α) (hμ₁ : -1 / 2 < μ₁)
    (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m k : ℕ)
    (hk : 0 < (k : ℝ) + 2 * nuVal ε₁ ε₂ m + μ₁ + μ₂ + 1 / 2) :
    let ν := nuVal ε₁ ε₂ m;
    Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ (2 * μ₁) * |p.2| ^ (2 * μ₂) *
      (polarSep (planarESCoulombRadial α μ₁ μ₂ ν k)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) p) ^ 2) := by
  intro ν
  have hν0 : 0 ≤ ν := by dsimp only [ν]; rw [nuVal_apply]; positivity
  exact integrable_polarSep_weight hμ₁ hμ₂
    (contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).continuous
    (contDiffOn_planarESCoulombRadial hα hk).continuousOn
    (integrableOn_planarESCoulombRadial_sq hα hμ₁ hμ₂ hν0 hk)

/-- Verification of the misplaced-square typo in the source ES energy: the unbracketed expression
`-(α^2) / (8 * d)^2` gives `Real.sqrt (-8 * E_typo) ≠ planarESCoulombBeta`. -/
theorem planarESCoulombEnergy_source_typo_mismatch {α μ₁ μ₂ ν : ℝ} {k : ℕ} (hα : 0 < α)
    (hk : 0 < (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2) :
    let E_typo : ℝ := -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2;
    E_typo ≠ planarESCoulombEnergy α μ₁ μ₂ ν k ∧
      Real.sqrt (-8 * E_typo) ≠ planarESCoulombBeta α μ₁ μ₂ ν k := by
  intro E_typo
  have he8 : 8 * E_typo = planarESCoulombEnergy α μ₁ μ₂ ν k := by
    dsimp only [E_typo]; rw [planarESCoulombEnergy_apply]; field_simp [hk.ne']
  have hE_ne : planarESCoulombEnergy α μ₁ μ₂ ν k ≠ 0 := by
    rw [planarESCoulombEnergy_apply]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hα.ne')) (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hk.ne'))
  have hnonneg : 0 ≤ -8 * E_typo := by
    rw [show -8 * E_typo = 8 * α ^ 2 / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 by
      dsimp only [E_typo]; ring]
    positivity
  refine ⟨fun h ↦ hE_ne (by linarith [he8]), fun h ↦ ?_⟩
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt hnonneg, planarESCoulombBeta_apply,
    show -8 * E_typo = (α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 / 8 by
      dsimp only [E_typo]; field_simp [hk.ne']] at hsq
  have hpos : 0 < (α / ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 := sq_pos_of_pos (div_pos hα hk)
  linarith

/-! ### Section 3: QES Planar Dunkl-Coulomb Operator, Spectrum, and Minimality -/

/-- Radial QES planar Dunkl-Coulomb potential
`(1/2) * (a² ρ² + 2ab ρ - (b(4ν + 2μ₁ + 2μ₂ + 1) + αk) / ρ)`. -/
def planarQESCoulombRadialPotential (a b μ₁ μ₂ ν αk : ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a ^ 2 * ρ ^ 2 + 2 * a * b * ρ - (b * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1) + αk) / ρ)
theorem planarQESCoulombRadialPotential_def (a b μ₁ μ₂ ν αk : ℝ) :
    planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk = fun ρ ↦
      (1 / 2 : ℝ) *
        (a ^ 2 * ρ ^ 2 + 2 * a * b * ρ - (b * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1) + αk) / ρ) := by rfl
@[simp, grind =] theorem planarQESCoulombRadialPotential_apply (a b μ₁ μ₂ ν αk ρ : ℝ) :
    planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk ρ =
      (1 / 2 : ℝ) *
        (a ^ 2 * ρ ^ 2 + 2 * a * b * ρ - (b * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1) + αk) / ρ) := by rfl

/-- 2D QES planar Dunkl-Coulomb potential evaluated on `ℝ × ℝ`. -/
def planarQESCoulombPotential (a b μ₁ μ₂ ν αk : ℝ) (p : ℝ × ℝ) : ℝ :=
  planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk (polarRadius p)
theorem planarQESCoulombPotential_def (a b μ₁ μ₂ ν αk : ℝ) :
    planarQESCoulombPotential a b μ₁ μ₂ ν αk =
      fun p : ℝ × ℝ ↦ planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk (polarRadius p) := by rfl
@[simp, grind =] theorem planarQESCoulombPotential_apply (a b μ₁ μ₂ ν αk : ℝ) (p : ℝ × ℝ) :
    planarQESCoulombPotential a b μ₁ μ₂ ν αk p =
      planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk (polarRadius p) := by rfl

/-- The fixed QES planar Dunkl-Coulomb energy `a * (n + 2ν + μ₁ + μ₂ + 1) - 1/2 * b²`. -/
def planarQESCoulombEnergy (a b μ₁ μ₂ ν : ℝ) (n : ℕ) : ℝ :=
  a * ((n : ℝ) + 2 * ν + μ₁ + μ₂ + 1) - (1 / 2 : ℝ) * b ^ 2
theorem planarQESCoulombEnergy_def (a b μ₁ μ₂ ν : ℝ) :
    planarQESCoulombEnergy a b μ₁ μ₂ ν =
      fun n : ℕ ↦ a * ((n : ℝ) + 2 * ν + μ₁ + μ₂ + 1) - (1 / 2 : ℝ) * b ^ 2 := by rfl
@[simp, grind =] theorem planarQESCoulombEnergy_apply (a b μ₁ μ₂ ν : ℝ) (n : ℕ) :
    planarQESCoulombEnergy a b μ₁ μ₂ ν n =
      a * ((n : ℝ) + 2 * ν + μ₁ + μ₂ + 1) - (1 / 2 : ℝ) * b ^ 2 := by rfl

/-- Polynomial-ansatz radial wavefunction `exp (-1/2 * a * ρ² - b * ρ) * ρ^(2ν) * p(ρ)`. -/
def planarQESCoulombRadialAnsatz (a b ν : ℝ) (p : ℝ[X]) (ρ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * p.eval ρ
theorem planarQESCoulombRadialAnsatz_def (a b ν : ℝ) (p : ℝ[X]) :
    planarQESCoulombRadialAnsatz a b ν p =
      fun ρ ↦ Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * p.eval ρ := by rfl
@[simp, grind =] theorem planarQESCoulombRadialAnsatz_apply (a b ν : ℝ) (p : ℝ[X]) (ρ : ℝ) :
    planarQESCoulombRadialAnsatz a b ν p ρ =
      Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * p.eval ρ := by rfl

/-- General radial ansatz `exp (-1/2 * a * ρ² - b * ρ) * ρ^(2ν) * f(ρ)` for `f : ℝ → ℝ`. -/
def planarQESCoulombRadialAnsatzFun (a b ν : ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * f ρ
theorem planarQESCoulombRadialAnsatzFun_def (a b ν : ℝ) (f : ℝ → ℝ) :
    planarQESCoulombRadialAnsatzFun a b ν f =
      fun ρ ↦ Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * f ρ := by rfl
@[simp, grind =] theorem planarQESCoulombRadialAnsatzFun_apply (a b ν : ℝ) (f : ℝ → ℝ)
    (ρ : ℝ) :
    planarQESCoulombRadialAnsatzFun a b ν f ρ =
      Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν) * f ρ := by rfl

/-- Bridge between `planarQESCoulombEnergy` and `radialQESCoulombEnergy`. -/
theorem planarQESCoulombEnergy_eq (a b μ₁ μ₂ ν : ℝ) (n : ℕ) :
    planarQESCoulombEnergy a b μ₁ μ₂ ν n =
      (1 / 2 : ℝ) * radialQESCoulombEnergy a b (2 * ν + μ₁ + μ₂ - 1 / 2) n := by
  rw [planarQESCoulombEnergy_apply, radialQESCoulombEnergy_apply]; ring

/-- Bridge between `planarQESCoulombRadialPotential` and `radialQESCoulombPotential`. -/
theorem planarQESCoulombRadialPotential_eq (a b μ₁ μ₂ ν αk : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    2 * planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk ρ +
        (2 * ν + μ₁ + μ₂ - 1 / 2) * (2 * ν + μ₁ + μ₂ + 1 / 2) / ρ ^ 2 =
      radialQESCoulombPotential a b (2 * ν + μ₁ + μ₂ - 1 / 2) αk ρ := by
  rw [planarQESCoulombRadialPotential_apply, radialQESCoulombPotential_apply]
  field_simp [hρ]; ring

/-- Similarity relation between `planarQESCoulombRadialAnsatzFun` and
`radialQESCoulombAnsatzFun` on `(0, ∞)`. -/
theorem planarQESCoulombRadialAnsatzFun_eq (a b μ₁ μ₂ ν : ℝ) (f : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    planarQESCoulombRadialAnsatzFun a b ν f ρ =
      ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        radialQESCoulombAnsatzFun a b (2 * ν + μ₁ + μ₂ - 1 / 2) f ρ := by
  rw [planarQESCoulombRadialAnsatzFun_apply, radialQESCoulombAnsatzFun_apply,
    show ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
      (Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) *
        ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) * f ρ) =
      Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) *
        (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1)) * f ρ by ring,
    ← Real.rpow_add hρ, show -(μ₁ + μ₂ + 1 / 2) + (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) = 2 * ν by ring]

/-- Similarity relation between `planarQESCoulombRadialAnsatz` and `radialQESCoulombAnsatz` on
`(0, ∞)`. -/
theorem planarQESCoulombRadialAnsatz_eq (a b μ₁ μ₂ ν : ℝ) (p : ℝ[X]) {ρ : ℝ} (hρ : 0 < ρ) :
    planarQESCoulombRadialAnsatz a b ν p ρ =
      ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        radialQESCoulombAnsatz a b (2 * ν + μ₁ + μ₂ - 1 / 2) p ρ := by
  simpa only [planarQESCoulombRadialAnsatzFun_apply, planarQESCoulombRadialAnsatz_apply,
    radialQESCoulombAnsatzFun_apply, radialQESCoulombAnsatz_apply] using
    planarQESCoulombRadialAnsatzFun_eq a b μ₁ μ₂ ν p.eval hρ

/-- Smoothness (`C^2`) of `planarQESCoulombRadialAnsatz a b ν p` on `(0, ∞)`. -/
theorem contDiffOn_planarQESCoulombRadialAnsatz (a b ν : ℝ) (p : ℝ[X]) :
    ContDiffOn ℝ 2 (planarQESCoulombRadialAnsatz a b ν p) (Ioi 0) := by
  have hexp : ContDiff ℝ 2 (fun ρ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ)) :=
    ((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).exp
  have hrpow : ContDiffOn ℝ 2 (fun ρ : ℝ ↦ ρ ^ (2 * ν)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr
  have hpoly : ContDiff ℝ 2 (fun ρ : ℝ ↦ p.eval ρ) := by
    simpa [aeval_def] using (p.contDiff_aeval (𝕜 := ℝ) (2 : WithTop ℕ∞))
  exact (hexp.contDiffOn.mul hrpow).mul hpoly.contDiffOn

/-- Similarity bridge for `planarCoulombRadialOp` applied to `planarQESCoulombRadialAnsatz`. -/
theorem planarQESCoulomb_radialOp_eq_similarity (a b μ₁ μ₂ ν αk : ℝ) (p : ℝ[X])
    {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk)
        (planarQESCoulombRadialAnsatz a b ν p) ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        radialQESCoulombHam a b (2 * ν + μ₁ + μ₂ - 1 / 2) αk
          (radialQESCoulombAnsatz a b (2 * ν + μ₁ + μ₂ - 1 / 2) p) ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hQ_cd : ContDiffAt ℝ 2 (radialQESCoulombAnsatz a b l p) ρ :=
    (contDiffOn_radialQESCoulombAnsatz a b l p).contDiffAt (isOpen_Ioi.mem_nhds hρ)
  rw [planarCoulombRadialOp_congr_Ioi μ₁ μ₂ ν
      (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk)
      (fun r hr ↦ planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν p hr) hρ,
    planarCoulombRadialOp_similarity μ₁ μ₂ ν
      (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk) (radialQESCoulombAnsatz a b l p) hρ hQ_cd,
    show 2 * ν + μ₁ + μ₂ - 1 / 2 + 1 = 2 * ν + μ₁ + μ₂ + 1 / 2 by ring,
    planarQESCoulombRadialPotential_eq a b μ₁ μ₂ ν αk hρ.ne', radialQESCoulombHam_apply]

/-- Gauge reduction of the QES planar Dunkl-Coulomb radial operator to
`radialQESCoulombPolyOp`. -/
theorem planarQESCoulomb_radialOp_sub_energy_eq (a b μ₁ μ₂ ν αk : ℝ) (n : ℕ) (p : ℝ[X])
    {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk)
        (planarQESCoulombRadialAnsatz a b ν p) ρ -
        planarQESCoulombEnergy a b μ₁ μ₂ ν n * planarQESCoulombRadialAnsatz a b ν p ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2) *
        ((radialQESCoulombPolyOp a b (2 * ν + μ₁ + μ₂ - 1 / 2) n p - C αk * p).eval ρ) := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hham := radialQESCoulombHam_radialQESCoulombAnsatz a b l αk n p hρ
  rw [planarQESCoulomb_radialOp_eq_similarity a b μ₁ μ₂ ν αk p hρ,
    planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν p hρ, planarQESCoulombEnergy_eq]
  linear_combination (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * hham

/-- Equivalence between `radialQESCoulombPolyOp a b (2ν + μ₁ + μ₂ - 1/2) n p = C αk * p` and the
planar radial eigenvalue equation on `(0, ∞)`. -/
theorem planarQESCoulomb_polyOp_iff_radialEq (a b μ₁ μ₂ ν αk : ℝ) (n : ℕ) (p : ℝ[X]) :
    radialQESCoulombPolyOp a b (2 * ν + μ₁ + μ₂ - 1 / 2) n p = C αk * p ↔
      ∀ ρ > 0,
        planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk)
          (planarQESCoulombRadialAnsatz a b ν p) ρ =
          planarQESCoulombEnergy a b μ₁ μ₂ ν n * planarQESCoulombRadialAnsatz a b ν p ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  constructor
  · intro hp ρ hρ
    have hsub := planarQESCoulomb_radialOp_sub_energy_eq a b μ₁ μ₂ ν αk n p hρ
    rw [hp, sub_self, eval_zero, mul_zero] at hsub
    exact eq_of_sub_eq_zero hsub
  · intro hode
    set D : ℝ[X] := radialQESCoulombPolyOp a b l n p - C αk * p
    suffices hD : D = 0 from sub_eq_zero.mp hD
    by_contra hne
    have hroot : ∀ ρ ∈ Ioi (0 : ℝ), D.eval ρ = 0 := fun ρ hρ ↦ by
      have hsub := planarQESCoulomb_radialOp_sub_energy_eq a b μ₁ μ₂ ν αk n p hρ
      rw [hode ρ hρ, sub_self] at hsub
      have hpre : (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
          Real.exp (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ) * ρ ^ l ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Real.rpow_pos_of_pos hρ _).ne') (Real.exp_pos _).ne')
          (Real.rpow_pos_of_pos hρ _).ne'
      exact (mul_eq_zero.mp hsub.symm).resolve_left hpre
    obtain ⟨ρ, hρ_pos, hρ_not⟩ :=
      ((Ioi_infinite (0 : ℝ)).sdiff D.roots.toFinset.finite_toSet).nonempty
    exact hρ_not (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hroot ρ hρ_pos)))

/-- Weighted 2D `L²` integrability of `polarSep (planarQESCoulombRadialAnsatz a b ν p) Φ`
for any polynomial `p`, `0 < a`, and `-1/2 < μ₁, μ₂` (no extra regularity condition needed). -/
theorem integrable_planarQESCoulombRadialAnsatz {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) (p : ℝ[X]) :
    let ν := nuVal ε₁ ε₂ m;
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
      (polarSep (planarQESCoulombRadialAnsatz a b ν p)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) q) ^ 2) := by
  intro ν
  have hν0 : 0 ≤ ν := by dsimp only [ν]; rw [nuVal_apply]; positivity
  set P := p ^ 2
  have hR_int : IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarQESCoulombRadialAnsatz a b ν p ρ) ^ 2) (Ioi 0) := by
    have heq : EqOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
        (planarQESCoulombRadialAnsatz a b ν p ρ) ^ 2)
        (fun ρ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * (ρ ^ (4 * ν + 2 * μ₁ + 2 * μ₂ + 1 + (j : ℝ)) *
            Real.exp (-a * ρ ^ 2 - 2 * b * ρ))) (Ioi 0) := by
      intro ρ hρ; dsimp only
      rw [planarQESCoulombRadialAnsatz_apply, mul_pow, mul_pow, ← Real.exp_nat_mul,
        show (ρ ^ (2 * ν)) ^ 2 = ρ ^ (4 * ν) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; congr 1; ring,
        ← eval_pow, show P = p ^ 2 from rfl, P.eval_eq_sum_range,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ρ ^ (4 * ν + 2 * μ₁ + 2 * μ₂ + 1 + (j : ℝ)) =
          ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * ρ ^ (4 * ν) * ρ ^ j by
        rw [← Real.rpow_natCast ρ j, ← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; ring,
        show Real.exp ((2 : ℕ) * (-(1 / 2 : ℝ) * a * ρ ^ 2 - b * ρ)) =
          Real.exp (-a * ρ ^ 2 - 2 * b * ρ) by congr 1; push_cast; ring]
      dsimp only [P]; ring
    refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Ioi
    refine integrable_finsetSum _ fun j _ ↦ ?_
    exact (integrableOn_Ioi_rpow_mul_exp_neg_quad
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) ha (2 * b)).const_mul _
  exact integrable_polarSep_weight hμ₁ hμ₂
    (contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).continuous
    (contDiffOn_planarQESCoulombRadialAnsatz a b ν p).continuousOn hR_int

/-- **Ground-state minimality for growth-bounded planar radial states** under `0 < a` and
regularity `0 < 4ν + 2μ₁ + 2μ₂ + 1`. -/
theorem planarQESCoulomb_no_eigenvalue_below_ground_state_of_growth {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ ν : ℝ} (hreg : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1) (n : ℕ) {α₀ : ℝ} {p₀ : ℝ[X]}
    (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_eig : ∀ ρ > 0,
      planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν α₀)
        (planarQESCoulombRadialAnsatz a b ν p₀) ρ =
        planarQESCoulombEnergy a b μ₁ μ₂ ν n * planarQESCoulombRadialAnsatz a b ν p₀ ρ)
    {f : ℝ → ℝ} (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcR : ContDiffOn ℝ 2 (planarQESCoulombRadialAnsatzFun a b ν f) (Ioi 0))
    (hf_deriv0 : ∃ C δ, 0 < δ ∧ ∀ ρ ∈ Ioo (0 : ℝ) δ, |deriv f ρ| ≤ C)
    (hf_top : ∃ C : ℝ, ∃ N : ℕ, ∀ᶠ ρ in atTop, |f ρ| ≤ C * ρ ^ N ∧ |deriv f ρ| ≤ C * ρ ^ N)
    {E' : ℝ} (hE' : E' < planarQESCoulombEnergy a b μ₁ μ₂ ν n)
    (hodeR : ∀ ρ > 0,
      planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν α₀)
        (planarQESCoulombRadialAnsatzFun a b ν f) ρ =
        E' * planarQESCoulombRadialAnsatzFun a b ν f ρ) : False := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl : -1 < l := by dsimp [l]; linarith
  let Q₀ : ℝ → ℝ := radialQESCoulombAnsatz a b l p₀
  let Q : ℝ → ℝ := radialQESCoulombAnsatzFun a b l f
  have hp₀_qes : ∀ r > 0, radialQESCoulombHam a b l α₀ Q₀ r =
      radialQESCoulombEnergy a b l n * Q₀ r := by
    intro r hr
    have heq := hp₀_eig r hr
    rw [planarQESCoulomb_radialOp_eq_similarity a b μ₁ μ₂ ν α₀ p₀ hr,
      planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν p₀ hr, planarQESCoulombEnergy_eq] at heq
    have hfac : (1 / 2 : ℝ) * r ^ (-(μ₁ + μ₂ + 1 / 2)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hfac (by linear_combination heq)
  have hQ_eq : ∀ r > 0, Q r = r ^ (μ₁ + μ₂ + 1 / 2) * planarQESCoulombRadialAnsatzFun a b ν f r :=
    fun r hr ↦ by
      rw [planarQESCoulombRadialAnsatzFun_eq a b μ₁ μ₂ ν f hr, ← mul_assoc, ← Real.rpow_add hr,
        add_neg_cancel, Real.rpow_zero, one_mul]
  have hcQ : ContDiffOn ℝ 2 Q (Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).mul hcR).congr
      fun r hr ↦ hQ_eq r hr
  have hQ_qes : ∀ r > 0, radialQESCoulombHam a b l α₀ Q r = (2 * E') * Q r := by
    intro r hr
    have hQ_at : ContDiffAt ℝ 2 Q r := hcQ.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hr1 := planarCoulombRadialOp_congr_Ioi μ₁ μ₂ ν
      (planarQESCoulombRadialPotential a b μ₁ μ₂ ν α₀)
      (fun t ht ↦ planarQESCoulombRadialAnsatzFun_eq a b μ₁ μ₂ ν f ht) hr
    rw [planarCoulombRadialOp_similarity μ₁ μ₂ ν
        (planarQESCoulombRadialPotential a b μ₁ μ₂ ν α₀) Q hr hQ_at,
      show 2 * ν + μ₁ + μ₂ - 1 / 2 + 1 = 2 * ν + μ₁ + μ₂ + 1 / 2 by ring,
      planarQESCoulombRadialPotential_eq a b μ₁ μ₂ ν α₀ hr.ne'] at hr1
    have heq := hodeR r hr
    rw [hr1, planarQESCoulombRadialAnsatzFun_eq a b μ₁ μ₂ ν f hr] at heq
    rw [radialQESCoulombHam_apply]
    dsimp only [l, Q] at heq ⊢
    have hfac : (1 / 2 : ℝ) * r ^ (-(μ₁ + μ₂ + 1 / 2)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hfac (by linear_combination heq)
  have h2E' : 2 * E' < radialQESCoulombEnergy a b l n := by
    rw [planarQESCoulombEnergy_eq] at hE'; dsimp only [l]; linarith
  exact radialQESCoulomb_no_eigenvalue_below_ground_state_of_growth ha b hl n hp₀_ne hp₀_cnt
    hp₀_qes hf_cont hf0 hcQ hf_deriv0 hf_top h2E' hQ_qes

/-- **Existence, nodal order, `L²` integrability, completeness, and ground-state minimality
for QES planar Dunkl-Coulomb eigenstates** under `0 < a`, `-1/2 < μ₁, μ₂`, and
`0 < 4ν + 2μ₁ + 2μ₂ + 1`. -/
theorem exists_planarQESCoulomb_eigenstates {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1)
    (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m n : ℕ)
    (hreg : 0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1) :
    let ν := nuVal ε₁ ε₂ m;
    let Φ := dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m;
    ∃ (αseq : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictAnti αseq ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, ∀ ρ > 0,
        planarCoulombRadialOp μ₁ μ₂ ν
          (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (αseq k))
          (planarQESCoulombRadialAnsatz a b ν (p k)) ρ =
          planarQESCoulombEnergy a b μ₁ μ₂ ν n *
            planarQESCoulombRadialAnsatz a b ν (p k) ρ) ∧
      (∀ k, ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
        dunklHamiltonian2D μ₁ μ₂ (planarQESCoulombPotential a b μ₁ μ₂ ν (αseq k))
          (polarSep (planarQESCoulombRadialAnsatz a b ν (p k)) Φ) (x, y) =
          planarQESCoulombEnergy a b μ₁ μ₂ ν n *
            polarSep (planarQESCoulombRadialAnsatz a b ν (p k)) Φ (x, y)) ∧
      (∀ k : Fin (n + 1), posRootsCount (p k) = n - k.1) ∧
      (∀ k, Integrable (fun q : ℝ × ℝ ↦
        |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
          (polarSep (planarQESCoulombRadialAnsatz a b ν (p k)) Φ q) ^ 2)) ∧
      (∀ αk : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n →
        (∀ ρ > 0,
          planarCoulombRadialOp μ₁ μ₂ ν
            (planarQESCoulombRadialPotential a b μ₁ μ₂ ν αk)
            (planarQESCoulombRadialAnsatz a b ν q) ρ =
            planarQESCoulombEnergy a b μ₁ μ₂ ν n *
              planarQESCoulombRadialAnsatz a b ν q ρ) →
        αk ∈ Set.range αseq) ∧
      (∀ {f : ℝ → ℝ} {E' : ℝ},
        ContinuousWithinAt f (Ici 0) 0 → f 0 ≠ 0 →
        ContDiffOn ℝ 2 (planarQESCoulombRadialAnsatzFun a b ν f) (Ioi 0) →
        (∃ C δ, 0 < δ ∧ ∀ ρ ∈ Ioo (0 : ℝ) δ, |deriv f ρ| ≤ C) →
        (∃ C : ℝ, ∃ N : ℕ, ∀ᶠ ρ in atTop, |f ρ| ≤ C * ρ ^ N ∧ |deriv f ρ| ≤ C * ρ ^ N) →
        E' < planarQESCoulombEnergy a b μ₁ μ₂ ν n →
        (∀ ρ > 0,
          planarCoulombRadialOp μ₁ μ₂ ν
            (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (αseq (Fin.last n)))
            (planarQESCoulombRadialAnsatzFun a b ν f) ρ =
            E' * planarQESCoulombRadialAnsatzFun a b ν f ρ) →
        False) := by
  intro ν Φ
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl : -1 < l := by dsimp [l]; linarith
  obtain ⟨αseq, p, hα_anti, hp_monic, hp_eig, hp_nodal, hp_int, hcomp⟩ :=
    exists_radialQESCoulomb_eigenstates ha b hl n
  have hrad : ∀ k, ∀ ρ > 0,
      planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (αseq k))
        (planarQESCoulombRadialAnsatz a b ν (p k)) ρ =
        planarQESCoulombEnergy a b μ₁ μ₂ ν n *
          planarQESCoulombRadialAnsatz a b ν (p k) ρ := fun k ρ hρ ↦ by
    rw [planarQESCoulomb_radialOp_eq_similarity a b μ₁ μ₂ ν (αseq k) (p k) hρ, hp_eig k ρ hρ,
      planarQESCoulombEnergy_eq, planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν (p k) hρ]
    ring
  refine ⟨αseq, p, hα_anti, hp_monic, hrad, fun k x y hx hy ↦ ?_, hp_nodal,
    fun k ↦ integrable_planarQESCoulombRadialAnsatz ha b hμ₁ hμ₂ ε₁ ε₂ m (p k),
    fun αk q hq0 hqdeg hqode ↦ ?_,
    fun {f E'} hf_cont hf0 hcR hf_d0 hf_top hE' hodeR ↦ ?_⟩
  · rw [planarQESCoulombPotential_def]
    exact dunklHamiltonian2D_polarSep_of_radialEq
      (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (αseq k))
      (planarQESCoulombRadialAnsatz a b ν (p k)) hε₁ hε₂ m
      (planarQESCoulombEnergy a b μ₁ μ₂ ν n)
      (contDiffOn_planarQESCoulombRadialAnsatz a b ν (p k)) (hrad k) hx hy
  · exact hcomp αk q hq0 hqdeg
      ((planarQESCoulomb_polyOp_iff_radialEq a b μ₁ μ₂ ν αk n q).mpr hqode)
  · exact planarQESCoulomb_no_eigenvalue_below_ground_state_of_growth ha b hreg n
      (hp_monic (Fin.last n)).1.ne_zero
      (by simpa [Fin.last] using hp_nodal (Fin.last n)) (hrad (Fin.last n))
      hf_cont hf0 hcR hf_d0 hf_top hE' hodeR

/-! ### Section 4: Explicit `n = 0` and `n = 1` QES Planar Dunkl-Coulomb Cases -/

/-- Explicit `n = 0` QES planar Dunkl-Coulomb radial equation (`α₀ = 0`, `p = 1`). Valid for all
parameters without needing `0 < 4ν + 2μ₁ + 2μ₂ + 1`. -/
theorem planarQESCoulomb_n0_radialEq (a b μ₁ μ₂ ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν (planarQESCoulombRadialPotential a b μ₁ μ₂ ν 0)
        (planarQESCoulombRadialAnsatz a b ν 1) ρ =
      planarQESCoulombEnergy a b μ₁ μ₂ ν 0 * planarQESCoulombRadialAnsatz a b ν 1 ρ := by
  rw [planarQESCoulomb_radialOp_eq_similarity a b μ₁ μ₂ ν 0 1 hρ,
    radialQESCoulombHam_zero_one a b (2 * ν + μ₁ + μ₂ - 1 / 2) hρ, planarQESCoulombEnergy_eq,
    planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν 1 hρ]
  ring

/-- Explicit `n = 0` QES planar Dunkl-Coulomb 2D Hamiltonian eigenvalue equation (`α₀ = 0`,
`p = 1`), valid for all `-1/2 < μ₁, μ₂` without extra regularity. -/
theorem planarQESCoulomb_n0_dunklHamiltonian2D (a b μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m;
    let ψ := polarSep (planarQESCoulombRadialAnsatz a b ν 1)
      (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m);
    dunklHamiltonian2D μ₁ μ₂ (planarQESCoulombPotential a b μ₁ μ₂ ν 0) ψ (x, y) =
      planarQESCoulombEnergy a b μ₁ μ₂ ν 0 * ψ (x, y) := by
  intro ν ψ
  rw [planarQESCoulombPotential_def]
  exact dunklHamiltonian2D_polarSep_of_radialEq (planarQESCoulombRadialPotential a b μ₁ μ₂ ν 0)
    (planarQESCoulombRadialAnsatz a b ν 1) hε₁ hε₂ m (planarQESCoulombEnergy a b μ₁ μ₂ ν 0)
    (contDiffOn_planarQESCoulombRadialAnsatz a b ν 1)
    (fun _ hρ ↦ planarQESCoulomb_n0_radialEq a b μ₁ μ₂ ν hρ) hx hy

/-- Explicit `n = 0` QES planar Dunkl-Coulomb weighted 2D `L²` integrability, valid for ALL
`0 < a` and `-1/2 < μ₁, μ₂` (since `2l + 2 > -1` holds automatically). -/
theorem planarQESCoulomb_n0_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) :
    let ν := nuVal ε₁ ε₂ m;
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
      (polarSep (planarQESCoulombRadialAnsatz a b ν 1)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) q) ^ 2) :=
  integrable_planarQESCoulombRadialAnsatz ha b hμ₁ hμ₂ ε₁ ε₂ m 1

/-- Explicit `n = 1` QES planar Dunkl-Coulomb coupling parameter
`α = b + σ * √(b² + 2a(4ν + 2μ₁ + 2μ₂ + 1))` (`σ = 1` for `α₀`, `σ = -1` for `α₁`). -/
def planarQESCoulomb_n1_alpha (a b μ₁ μ₂ ν σ : ℝ) : ℝ :=
  b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1))
theorem planarQESCoulomb_n1_alpha_def (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν σ =
      b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1)) := by rfl
@[simp, grind =] theorem planarQESCoulomb_n1_alpha_apply (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν σ =
      b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1)) := by rfl

/-- Repaired explicit `n = 1` QES planar Dunkl-Coulomb polynomial
`2a X + (b - σ * √(b² + 2a(4ν + 2μ₁ + 2μ₂ + 1)))`, pairing `b + σ * s` with `b - σ * s`. -/
def planarQESCoulomb_n1_poly (a b μ₁ μ₂ ν σ : ℝ) : ℝ[X] :=
  2 * C a * X + C (b - σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1)))
theorem planarQESCoulomb_n1_poly_def (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ =
      2 * C a * X +
        C (b - σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1))) := by rfl
@[simp, grind =] theorem planarQESCoulomb_n1_poly_apply (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ =
      2 * C a * X +
        C (b - σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1))) := by rfl

/-- Repaired explicit `n = 1` QES planar Dunkl-Coulomb radial eigenvalue equation for `σ = ±1`
under `0 < a` and `0 < 4ν + 2μ₁ + 2μ₂ + 1`. -/
theorem planarQESCoulomb_n1_radialEq {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hreg : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν
        (planarQESCoulombRadialPotential a b μ₁ μ₂ ν
          (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν σ))
        (planarQESCoulombRadialAnsatz a b ν
          (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ)) ρ =
      planarQESCoulombEnergy a b μ₁ μ₂ ν 1 *
        planarQESCoulombRadialAnsatz a b ν
          (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ) ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have h2l : 2 * l + 2 = 4 * ν + 2 * μ₁ + 2 * μ₂ + 1 := by dsimp [l]; ring
  have hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * l + 2) := by rw [h2l]; positivity
  rw [planarQESCoulomb_radialOp_eq_similarity a b μ₁ μ₂ ν _ _ hρ, planarQESCoulombEnergy_eq,
    planarQESCoulombRadialAnsatz_eq a b μ₁ μ₂ ν _ hρ]
  rcases hσ with rfl | rfl
  · have h1 := radialQESCoulombHam_one_plus a b l hΔ hρ
    simp only [planarQESCoulomb_n1_alpha_apply, planarQESCoulomb_n1_poly_apply, one_mul, ← h2l]
    linear_combination (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * h1
  · have h1 := radialQESCoulombHam_one_minus a b l hΔ hρ
    simp only [planarQESCoulomb_n1_alpha_apply, planarQESCoulomb_n1_poly_apply, neg_one_mul,
      ← sub_eq_add_neg, sub_neg_eq_add, ← h2l]
    linear_combination (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * h1

/-- Repaired explicit `n = 1` QES planar Dunkl-Coulomb 2D Hamiltonian eigenvalue equation for
`σ = ±1` away from the coordinate axes. -/
theorem planarQESCoulomb_n1_dunklHamiltonian2D {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ)
    (hreg : 0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m;
    let ψ := polarSep
      (planarQESCoulombRadialAnsatz a b ν (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ))
      (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m);
    dunklHamiltonian2D μ₁ μ₂
        (planarQESCoulombPotential a b μ₁ μ₂ ν
          (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν σ)) ψ (x, y) =
      planarQESCoulombEnergy a b μ₁ μ₂ ν 1 * ψ (x, y) := by
  intro ν ψ
  rw [planarQESCoulombPotential_def]
  exact dunklHamiltonian2D_polarSep_of_radialEq
    (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν σ))
    (planarQESCoulombRadialAnsatz a b ν (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ))
    hε₁ hε₂ m (planarQESCoulombEnergy a b μ₁ μ₂ ν 1)
    (contDiffOn_planarQESCoulombRadialAnsatz a b ν _)
    (fun _ hρ ↦ planarQESCoulomb_n1_radialEq ha b hreg hσ hρ) hx hy

/-- Explicit `n = 1` QES planar Dunkl-Coulomb weighted 2D `L²` integrability. -/
theorem planarQESCoulomb_n1_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) (σ : ℝ) :
    let ν := nuVal ε₁ ε₂ m;
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
      (polarSep
        (planarQESCoulombRadialAnsatz a b ν (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν σ))
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) q) ^ 2) :=
  integrable_planarQESCoulombRadialAnsatz ha b hμ₁ hμ₂ ε₁ ε₂ m _

/-- Repaired explicit `n = 1` nodal-order theorem: `α₁ < α₀`, the upper coupling `α₀`
(`σ = 1`) has `1` positive root (first excited state), and the lower coupling `α₁` (`σ = -1`)
has `0` positive roots (ground state). -/
theorem planarQESCoulomb_n1_nodal {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hreg : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1) :
    planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν (-1) <
        planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1 ∧
      posRootsCount (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν 1) = 1 ∧
      posRootsCount (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) = 0 := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl : -1 < l := by dsimp [l]; linarith
  have h2l : 2 * l + 2 = 4 * ν + 2 * μ₁ + 2 * μ₂ + 1 := by dsimp [l]; ring
  have hnod := radialQESCoulomb_one_nodal ha b hl
  simpa [planarQESCoulomb_n1_alpha_apply, planarQESCoulomb_n1_poly_apply, h2l,
    ← sub_eq_add_neg, sub_neg_eq_add] using hnod

/-- Explicit `n = 1` ground-state minimality at the lower coupling `α₁ = b - s` (`σ = -1`): no
regular growth-bounded state solves the radial equation below `planarQESCoulombEnergy ... 1`. -/
theorem planarQESCoulomb_n1_ground_minimality {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hreg : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcR : ContDiffOn ℝ 2 (planarQESCoulombRadialAnsatzFun a b ν f) (Ioi 0))
    (hf_deriv0 : ∃ C δ, 0 < δ ∧ ∀ ρ ∈ Ioo (0 : ℝ) δ, |deriv f ρ| ≤ C)
    (hf_top : ∃ C : ℝ, ∃ N : ℕ, ∀ᶠ ρ in atTop, |f ρ| ≤ C * ρ ^ N ∧ |deriv f ρ| ≤ C * ρ ^ N)
    {E' : ℝ} (hE' : E' < planarQESCoulombEnergy a b μ₁ μ₂ ν 1)
    (hodeR : ∀ ρ > 0,
      planarCoulombRadialOp μ₁ μ₂ ν
        (planarQESCoulombRadialPotential a b μ₁ μ₂ ν
          (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν (-1)))
        (planarQESCoulombRadialAnsatzFun a b ν f) ρ =
        E' * planarQESCoulombRadialAnsatzFun a b ν f ρ) : False :=
  planarQESCoulomb_no_eigenvalue_below_ground_state_of_growth ha b hreg 1
    (by
      intro h0
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h0
      simp [planarQESCoulomb_n1_poly_apply, ha.ne'] at hc)
    (planarQESCoulomb_n1_nodal ha b hreg).2.2
    (fun _ hr ↦ planarQESCoulomb_n1_radialEq ha b hreg (Or.inr rfl) hr)
    hf_cont hf0 hcR hf_deriv0 hf_top hE' hodeR

/-- Erratum verification for `n = 1` same-sign pairing: pairing `α₀ = b + s` with `2a X + b + s`
(both `+`) fails the radial eigenvalue equation at every `ρ > 0`. -/
theorem planarQESCoulomb_n1_sameSign_mispaired {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hreg : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 1) {ρ : ℝ} (hρ : 0 < ρ) :
    planarCoulombRadialOp μ₁ μ₂ ν
        (planarQESCoulombRadialPotential a b μ₁ μ₂ ν
          (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1))
        (planarQESCoulombRadialAnsatz a b ν
          (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1))) ρ ≠
      planarQESCoulombEnergy a b μ₁ μ₂ ν 1 *
        planarQESCoulombRadialAnsatz a b ν
          (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) ρ := by
  let s : ℝ := Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hbs : 0 < b + s := by
    have hlt : |b| < s := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
    linarith [(abs_lt.mp hlt).1]
  have h1 := planarQESCoulomb_n1_radialEq ha b hreg (Or.inr rfl) hρ
  have hdiff : planarCoulombRadialOp μ₁ μ₂ ν
      (planarQESCoulombRadialPotential a b μ₁ μ₂ ν
        (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1))
      (planarQESCoulombRadialAnsatz a b ν
        (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1))) ρ -
      planarCoulombRadialOp μ₁ μ₂ ν
        (planarQESCoulombRadialPotential a b μ₁ μ₂ ν
          (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν (-1)))
        (planarQESCoulombRadialAnsatz a b ν
          (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1))) ρ =
      (-s / ρ) * planarQESCoulombRadialAnsatz a b ν
        (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) ρ := by
    simp only [planarCoulombRadialOp_apply, planarQESCoulombRadialPotential_apply,
      planarQESCoulomb_n1_alpha_apply, one_mul, neg_one_mul]
    field_simp [hρ.ne']; ring
  have hans : 0 < planarQESCoulombRadialAnsatz a b ν
      (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) ρ := by
    rw [planarQESCoulombRadialAnsatz_apply, planarQESCoulomb_n1_poly_apply]
    simp only [eval_add, eval_mul, eval_ofNat, eval_C, eval_X, neg_one_mul, sub_neg_eq_add]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hρ _)) (by nlinarith)
  intro heq
  have hzero : (-s / ρ) * planarQESCoulombRadialAnsatz a b ν
      (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) ρ = 0 := by
    rw [← hdiff, heq, h1, sub_self]
  exact ((mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hs_pos.ne') hρ.ne') hans.ne')) hzero

/-- Witness showing necessity of `0 < 4ν + 2μ₁ + 2μ₂ + 1` for `n ≥ 1` QES and `k = 0` ES when
`ν = 0` and `-1/2 < μ₁, μ₂` with `μ₁ + μ₂ ≤ -1/2`. -/
theorem planarQESCoulomb_n1_discriminant_neg_example :
    let μ₁ : ℝ := -3 / 8; let μ₂ : ℝ := -3 / 8;
    let ν : ℝ := nuVal 0 0 0;
    -1 / 2 < μ₁ ∧ -1 / 2 < μ₂ ∧ 4 * ν + 2 * μ₁ + 2 * μ₂ + 1 < 0 ∧
      (0 : ℝ) ^ 2 + 2 * 1 * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1) < 0 ∧
      ((0 : ℕ) : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2 < 0 := by
  rw [nuVal_apply]; norm_num

end Papers.arxiv_2401_04586

end
end
