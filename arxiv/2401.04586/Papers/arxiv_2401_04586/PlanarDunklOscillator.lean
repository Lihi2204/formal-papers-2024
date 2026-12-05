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
public import Papers.arxiv_2401_04586.RadialOscillatorQES

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exactly and Quasi-Exactly Solvable Dunkl Oscillators in the Plane

Formalizes Section 3 of Quesne (2024), `arXiv:2401.04586v1`
(`main.tex` lines 172–228, Eqs. (14)–(19)), under standard Lean
axioms: radial reduction and similarity to `l = 2ν + μ₁ + μ₂ - 1/2`, the exactly solvable (ES)
planar Dunkl oscillator, the quasi-exactly solvable (QES) sextic planar Dunkl oscillator
(`exists_planarQESOsc_eigenstates`), and explicit `n = 0` and `n = 1` algebraic solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

/-! ### Section 1: Planar Radial Reduction and Similarity Bridge -/

/-- Isotropic planar harmonic oscillator potential `(1 / 2) * (x² + y²)`. -/
def planarOscPotential (p : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)
/-- Definitional expansion of `planarOscPotential`. -/
theorem planarOscPotential_def :
    planarOscPotential = fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by rfl
/-- Pointwise evaluation of `planarOscPotential`. -/
@[simp, grind =] theorem planarOscPotential_apply (p : ℝ × ℝ) :
    planarOscPotential p = (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by rfl

/-- Expression of `planarOscPotential` in terms of `polarRadius`. -/
theorem planarOscPotential_eq_polarRadius (p : ℝ × ℝ) :
    planarOscPotential p = (1 / 2 : ℝ) * (polarRadius p) ^ 2 := by
  rw [planarOscPotential_apply, polarRadius_apply, Real.sq_sqrt (by positivity)]

/-- Radial differential operator in the separated planar Dunkl equation. -/
def planarRadialOp (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
    (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ)
/-- Definitional expansion of `planarRadialOp`. -/
theorem planarRadialOp_def (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) :
    planarRadialOp μ₁ μ₂ ν vRad R = fun ρ ↦
      (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) := by rfl
/-- Pointwise evaluation of `planarRadialOp`. -/
@[simp, grind =] theorem planarRadialOp_apply (μ₁ μ₂ ν : ℝ) (vRad R : ℝ → ℝ) (ρ : ℝ) :
    planarRadialOp μ₁ μ₂ ν vRad R ρ =
      (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) := by rfl

private lemma planarRadialOp_congr_of_eventuallyEq {μ₁ μ₂ ν : ℝ} {vRad R₁ R₂ : ℝ → ℝ} {ρ : ℝ}
    (h : R₁ =ᶠ[𝓝 ρ] R₂) :
    planarRadialOp μ₁ μ₂ ν vRad R₁ ρ = planarRadialOp μ₁ μ₂ ν vRad R₂ ρ := by
  have hd : deriv R₁ =ᶠ[𝓝 ρ] deriv R₂ :=
    (eventually_eventually_nhds.mpr h).mono fun _ ht ↦ Filter.EventuallyEq.deriv_eq ht
  rw [planarRadialOp_apply, planarRadialOp_apply, h.eq_of_nhds, h.deriv_eq, hd.deriv_eq]

/-- Separation of the 2D Dunkl Hamiltonian with radial potential `q ↦ vRad (polarRadius q)` on
`polarSep R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)` away from the coordinate axes. -/
theorem dunklHamiltonian2D_polarSep_angular (μ₁ μ₂ : ℝ) (vRad R : ℝ → ℝ)
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hR : ContDiffAt ℝ 2 R (polarRadius (x, y))) :
    dunklHamiltonian2D μ₁ μ₂ (fun q ↦ vRad (polarRadius q))
        (polarSep R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)) (x, y) =
      planarRadialOp μ₁ μ₂ (nuVal ε₁ ε₂ m) vRad R (polarRadius (x, y)) *
        dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (polarAngle (x, y)) := by
  have ⟨hx_pol, hy_pol⟩ : x = polarRadius (x, y) * Real.cos (polarAngle (x, y)) ∧
      y = polarRadius (x, y) * Real.sin (polarAngle (x, y)) := by
    simpa [polarCoord, polarRadius_apply, polarAngle_apply, Prod.ext_iff] using
      (polarCoord.left_inv (Or.inr hy : (x, y) ∈ polarCoord.source)).symm
  have hc_ne : Real.cos (polarAngle (x, y)) ≠ 0 := fun hc ↦ hx (by rw [hx_pol, hc, mul_zero])
  have hs_ne : Real.sin (polarAngle (x, y)) ≠ 0 := fun hs ↦ hy (by rw [hy_pol, hs, mul_zero])
  rw [dunklHamiltonian2D_polarSep μ₁ μ₂ vRad R (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
      (dunklAngularEigenfun_periodic μ₁ μ₂ ε₁ ε₂ m)
      ((contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).of_le le_top) hx hy hR,
    angularDunklOp_dunklAngularEigenfun μ₁ μ₂ hε₁ hε₂ m hc_ne hs_ne, planarRadialOp_apply]
  ring

/-- Similarity transformation of `planarRadialOp` under `R(r) = r^{-(μ₁ + μ₂ + 1/2)} Q(r)` to
the 1D radial Schrödinger operator with effective angular momentum `l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem planarRadialOp_similarity (μ₁ μ₂ ν : ℝ) (vRad : ℝ → ℝ) {Q : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hQ : ContDiffAt ℝ 2 Q ρ) :
    let R : ℝ → ℝ := fun r ↦ r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r;
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    planarRadialOp μ₁ μ₂ ν vRad R ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        (-deriv (deriv Q) ρ + (2 * vRad ρ + l * (l + 1) / ρ ^ 2) * Q ρ) := by
  intro R l; have hsim := radialSimilarity_eq μ₁ μ₂ ν hρ hQ
  dsimp only at hsim; rw [planarRadialOp_apply]
  change (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
    (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) = _
  calc (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (2 * vRad ρ + M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ)
      = (1 / 2 : ℝ) * ((-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
          (M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ) + (2 * vRad ρ) * R ρ) := by ring
    _ = (1 / 2 : ℝ) * (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
          (-deriv (deriv Q) ρ + (l * (l + 1) / ρ ^ 2) * Q ρ) +
          (2 * vRad ρ) * (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * Q ρ)) := by rw [hsim]
    _ = _ := by ring

private lemma planarRadialOp_similarity_of_eqOn_Ioi {μ₁ μ₂ ν : ℝ} (vRad : ℝ → ℝ) {R Q : ℝ → ℝ}
    (hRQ : ∀ r > 0, R r = r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ 2 Q (Ioi 0)) :
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    planarRadialOp μ₁ μ₂ ν vRad R ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        (-deriv (deriv Q) ρ + (2 * vRad ρ + l * (l + 1) / ρ ^ 2) * Q ρ) := by
  rw [planarRadialOp_congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hρ) fun _ hr ↦ hRQ _ hr)]
  exact planarRadialOp_similarity μ₁ μ₂ ν vRad hρ (hQ.contDiffAt (isOpen_Ioi.mem_nhds hρ))

private lemma nuVal_nonneg (ε₁ ε₂ m : ℕ) : 0 ≤ nuVal ε₁ ε₂ m := by
  rw [nuVal_apply]; positivity

private lemma planarRadial_weight_mul_eqOn {μ₁ μ₂ : ℝ} {R₁ R₂ Q₁ Q₂ : ℝ → ℝ}
    (h₁ : ∀ r > 0, R₁ r = r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q₁ r)
    (h₂ : ∀ r > 0, R₂ r = r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q₂ r) :
    EqOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (R₁ ρ * R₂ ρ)) (fun ρ ↦ Q₁ ρ * Q₂ ρ) (Ioi 0) := by
  intro ρ (hρ : 0 < ρ); dsimp only; rw [h₁ ρ hρ, h₂ ρ hρ]
  have hw : ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (-(μ₁ + μ₂ + 1 / 2))) = 1 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show 2 * μ₁ + 2 * μ₂ + 1 + (-(μ₁ + μ₂ + 1 / 2) + -(μ₁ + μ₂ + 1 / 2)) = 0 by ring,
      Real.rpow_zero]
  calc ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
        (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * Q₁ ρ * (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * Q₂ ρ))
      = (ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
          (ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)))) * (Q₁ ρ * Q₂ ρ) := by ring
    _ = Q₁ ρ * Q₂ ρ := by rw [hw, one_mul]

/-! ### Section 2: Exactly Solvable Isotropic Dunkl Oscillator in the Plane -/

/-- Exact energy `2k + 2ν + μ₁ + μ₂ + 1` of the planar ES isotropic Dunkl oscillator. -/
def planarESOscEnergy (μ₁ μ₂ ν : ℝ) (k : ℕ) : ℝ := 2 * (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1
/-- Definitional expansion of `planarESOscEnergy`. -/
theorem planarESOscEnergy_def (μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESOscEnergy μ₁ μ₂ ν k = 2 * (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 := by rfl
/-- Pointwise evaluation of `planarESOscEnergy`. -/
@[simp, grind =] theorem planarESOscEnergy_apply (μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESOscEnergy μ₁ μ₂ ν k = 2 * (k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 := by rfl

/-- Radial wavefunction `exp(-(1/2) ρ²) ρ^{2ν} L_k^{(2ν + μ₁ + μ₂)}(ρ²)` of the planar ES
isotropic Dunkl oscillator. -/
def planarESOscRadial (μ₁ μ₂ ν : ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) * ρ ^ (2 * ν) *
    (Polynomial.genLaguerre ℝ (2 * ν + μ₁ + μ₂) k).eval (ρ ^ 2)
/-- Definitional expansion of `planarESOscRadial`. -/
theorem planarESOscRadial_def (μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESOscRadial μ₁ μ₂ ν k = fun ρ ↦
      Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) * ρ ^ (2 * ν) *
        (Polynomial.genLaguerre ℝ (2 * ν + μ₁ + μ₂) k).eval (ρ ^ 2) := by rfl
/-- Pointwise evaluation of `planarESOscRadial`. -/
@[simp, grind =] theorem planarESOscRadial_apply (μ₁ μ₂ ν : ℝ) (k : ℕ) (ρ : ℝ) :
    planarESOscRadial μ₁ μ₂ ν k ρ =
      Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) * ρ ^ (2 * ν) *
        (Polynomial.genLaguerre ℝ (2 * ν + μ₁ + μ₂) k).eval (ρ ^ 2) := by rfl

/-- Similarity bridge on `(0, ∞)` relating `planarESOscRadial` to `radialOscEigenfun` at
effective angular momentum `l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem planarESOscRadial_eq_similarity (μ₁ μ₂ ν : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    planarESOscRadial μ₁ μ₂ ν k ρ =
      ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * radialOscEigenfun (2 * ν + μ₁ + μ₂ - 1 / 2) k ρ := by
  rw [planarESOscRadial_apply, radialOscEigenfun_apply]
  have hr : ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) = ρ ^ (2 * ν) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [show 2 * ν + μ₁ + μ₂ - 1 / 2 + 2⁻¹ = 2 * ν + μ₁ + μ₂ by ring,
    show -(2⁻¹ : ℝ) = -(1 / 2 : ℝ) by norm_num, ← hr]; ring

/-- `C²` regularity of `planarESOscRadial` on `(0, ∞)`. -/
theorem contDiffOn_planarESOscRadial (μ₁ μ₂ ν : ℝ) (k : ℕ) :
    ContDiffOn ℝ 2 (planarESOscRadial μ₁ μ₂ ν k) (Ioi 0) :=
  (((contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).of_le le_top).mul
    (contDiffOn_radialOscEigenfun _ k)).congr
    fun _ hr ↦ planarESOscRadial_eq_similarity μ₁ μ₂ ν k hr

/-- Radial eigenvalue equation for the planar ES isotropic Dunkl oscillator on `(0, ∞)`. -/
theorem planarRadialOp_planarESOscRadial (μ₁ μ₂ ν : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    planarRadialOp μ₁ μ₂ ν (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (planarESOscRadial μ₁ μ₂ ν k) ρ =
      planarESOscEnergy μ₁ μ₂ ν k * planarESOscRadial μ₁ μ₂ ν k ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hsim := planarRadialOp_similarity_of_eqOn_Ioi (μ₁ := μ₁) (μ₂ := μ₂) (ν := ν)
    (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (fun r hr ↦ planarESOscRadial_eq_similarity μ₁ μ₂ ν k hr)
    hρ (contDiffOn_radialOscEigenfun l k)
  have hham := radialOscHam_radialOscEigenfun l k hρ
  rw [radialOscHam_apply, radialOscEnergy_apply] at hham
  rw [hsim, show 2 * ((1 / 2 : ℝ) * ρ ^ 2) + l * (l + 1) / ρ ^ 2 =
    ρ ^ 2 + l * (l + 1) / ρ ^ 2 by ring, hham, planarESOscRadial_eq_similarity μ₁ μ₂ ν k hρ,
    planarESOscEnergy_apply]
  dsimp only [l]; ring

/-- Full 2D Dunkl Hamiltonian eigenvalue equation for the planar ES isotropic oscillator away
from the coordinate axes. -/
theorem dunklHamiltonian2D_planarESOsc (μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m k : ℕ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m
    let ψ := polarSep (planarESOscRadial μ₁ μ₂ ν k) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
    dunklHamiltonian2D μ₁ μ₂ planarOscPotential ψ (x, y) =
      planarESOscEnergy μ₁ μ₂ ν k * ψ (x, y) := by
  intro ν ψ
  have hρ : 0 < polarRadius (x, y) := by
    rw [polarRadius_apply]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))
  have hpot : planarOscPotential = fun q ↦ (1 / 2 : ℝ) * (polarRadius q) ^ 2 :=
    funext planarOscPotential_eq_polarRadius
  dsimp only [ψ]
  rw [hpot, dunklHamiltonian2D_polarSep_angular μ₁ μ₂ (fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (planarESOscRadial μ₁ μ₂ ν k) hε₁ hε₂ m hx hy
      ((contDiffOn_planarESOscRadial μ₁ μ₂ ν k).contDiffAt (isOpen_Ioi.mem_nhds hρ)),
    planarRadialOp_planarESOscRadial μ₁ μ₂ ν k hρ,
    polarSep_of_ne_zero _ _ fun h0 ↦ hx (congrArg Prod.fst h0)]
  ring

/-- Weighted radial `L²(0, ∞)` inner product and orthogonality for `planarESOscRadial` when
`-1/2 < μ₁, μ₂` and `0 ≤ ν`. -/
theorem integral_planarESOscRadial_mul {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    (hν : 0 ≤ ν) (j k : ℕ) :
    IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarESOscRadial μ₁ μ₂ ν j ρ * planarESOscRadial μ₁ μ₂ ν k ρ)) (Ioi 0) ∧
      ∫ ρ in Ioi 0, ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
        (planarESOscRadial μ₁ μ₂ ν j ρ * planarESOscRadial μ₁ μ₂ ν k ρ) =
        if j = k then Real.Gamma (2 * ν + μ₁ + μ₂ + (k : ℝ) + 1) / (2 * (Nat.factorial k : ℝ))
        else 0 := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have heq := planarRadial_weight_mul_eqOn
    (fun _ hr ↦ planarESOscRadial_eq_similarity μ₁ μ₂ ν j hr)
    (fun _ hr ↦ planarESOscRadial_eq_similarity μ₁ μ₂ ν k hr)
  obtain ⟨hint, hval⟩ := integral_radialOscEigenfun_mul (by dsimp [l]; linarith : -3 / 2 < l) j k
  refine ⟨hint.congr_fun (fun ρ hρ ↦ (heq hρ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, hval,
    show l + (k : ℝ) + 3 / 2 = 2 * ν + μ₁ + μ₂ + (k : ℝ) + 1 by dsimp [l]; ring]

/-- Weighted radial `L²(0, ∞)` square-integrability of `planarESOscRadial`. -/
theorem integrableOn_planarESOscRadial_sq {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁)
    (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) (k : ℕ) :
    IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (planarESOscRadial μ₁ μ₂ ν k ρ) ^ 2)
      (Ioi 0) := by
  simpa only [sq] using (integral_planarESOscRadial_mul hμ₁ hμ₂ hν k k).1

/-- Weighted radial `L²(0, ∞)` orthogonality of distinct `planarESOscRadial` states. -/
theorem integral_planarESOscRadial_mul_eq_zero {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁)
    (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) {j k : ℕ} (hjk : j ≠ k) :
    ∫ ρ in Ioi 0, ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarESOscRadial μ₁ μ₂ ν j ρ * planarESOscRadial μ₁ μ₂ ν k ρ) = 0 := by
  simpa [hjk] using (integral_planarESOscRadial_mul hμ₁ hμ₂ hν j k).2

/-- Weighted planar `L²` integrability of the ES Dunkl isotropic oscillator eigenfunctions. -/
theorem integrable_planarESOsc {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    (ε₁ ε₂ m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ (2 * μ₁) * |p.2| ^ (2 * μ₂) *
      (polarSep (planarESOscRadial μ₁ μ₂ (nuVal ε₁ ε₂ m) k)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) p) ^ 2) :=
  integrable_polarSep_weight hμ₁ hμ₂ (contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).continuous
    (contDiffOn_planarESOscRadial μ₁ μ₂ (nuVal ε₁ ε₂ m) k).continuousOn
    (integrableOn_planarESOscRadial_sq hμ₁ hμ₂ (nuVal_nonneg ε₁ ε₂ m) k)

/-! ### Section 3: Quasi-Exactly Solvable Isotropic Dunkl Oscillator in the Plane -/

/-- Radial potential of the planar QES sextic Dunkl oscillator. -/
def planarQESOscRadialPotential (a b μ₁ μ₂ ν : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a ^ 2 * ρ ^ 6 + 2 * a * b * ρ ^ 4 +
    (b ^ 2 - (4 * ν + 2 * μ₁ + 2 * μ₂ + 4 + 4 * (n : ℝ)) * a) * ρ ^ 2)
/-- Definitional expansion of `planarQESOscRadialPotential`. -/
theorem planarQESOscRadialPotential_def (a b μ₁ μ₂ ν : ℝ) (n : ℕ) :
    planarQESOscRadialPotential a b μ₁ μ₂ ν n = fun ρ ↦
      (1 / 2 : ℝ) * (a ^ 2 * ρ ^ 6 + 2 * a * b * ρ ^ 4 +
        (b ^ 2 - (4 * ν + 2 * μ₁ + 2 * μ₂ + 4 + 4 * (n : ℝ)) * a) * ρ ^ 2) := by rfl
/-- Pointwise evaluation of `planarQESOscRadialPotential`. -/
@[simp, grind =] theorem planarQESOscRadialPotential_apply (a b μ₁ μ₂ ν : ℝ) (n : ℕ) (ρ : ℝ) :
    planarQESOscRadialPotential a b μ₁ μ₂ ν n ρ =
      (1 / 2 : ℝ) * (a ^ 2 * ρ ^ 6 + 2 * a * b * ρ ^ 4 +
        (b ^ 2 - (4 * ν + 2 * μ₁ + 2 * μ₂ + 4 + 4 * (n : ℝ)) * a) * ρ ^ 2) := by rfl

/-- Full 2D potential of the planar QES sextic Dunkl oscillator. -/
def planarQESOscPotential (a b μ₁ μ₂ ν : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  planarQESOscRadialPotential a b μ₁ μ₂ ν n (polarRadius p)
/-- Definitional expansion of `planarQESOscPotential`. -/
theorem planarQESOscPotential_def (a b μ₁ μ₂ ν : ℝ) (n : ℕ) :
    planarQESOscPotential a b μ₁ μ₂ ν n =
      fun p ↦ planarQESOscRadialPotential a b μ₁ μ₂ ν n (polarRadius p) := by rfl
/-- Pointwise evaluation of `planarQESOscPotential`. -/
@[simp, grind =] theorem planarQESOscPotential_apply (a b μ₁ μ₂ ν : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    planarQESOscPotential a b μ₁ μ₂ ν n p =
      planarQESOscRadialPotential a b μ₁ μ₂ ν n (polarRadius p) := by rfl

/-- At `a = 0, b = 1`, the planar QES radial potential reduces to the ES oscillator potential. -/
theorem planarQESOscRadialPotential_zero_one (μ₁ μ₂ ν : ℝ) (n : ℕ) (ρ : ℝ) :
    planarQESOscRadialPotential 0 1 μ₁ μ₂ ν n ρ = (1 / 2 : ℝ) * ρ ^ 2 := by simp

/-- At `a = 0, b = 1`, the planar QES potential reduces to `planarOscPotential`. -/
theorem planarQESOscPotential_zero_one (μ₁ μ₂ ν : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    planarQESOscPotential 0 1 μ₁ μ₂ ν n p = planarOscPotential p := by
  rw [planarQESOscPotential_apply, planarQESOscRadialPotential_zero_one,
    planarOscPotential_eq_polarRadius]

/-- Planar QES oscillator radial ansatz `exp(-a/4 ρ⁴ - b/2 ρ²) ρ^{2ν} q(ρ²)`. -/
def planarQESOscRadialAnsatz (a b ν : ℝ) (q : ℝ[X]) (ρ : ℝ) : ℝ :=
  Real.exp (-a / 4 * ρ ^ 4 - b / 2 * ρ ^ 2) * ρ ^ (2 * ν) * q.eval (ρ ^ 2)
/-- Definitional expansion of `planarQESOscRadialAnsatz`. -/
theorem planarQESOscRadialAnsatz_def (a b ν : ℝ) (q : ℝ[X]) :
    planarQESOscRadialAnsatz a b ν q = fun ρ ↦
      Real.exp (-a / 4 * ρ ^ 4 - b / 2 * ρ ^ 2) * ρ ^ (2 * ν) * q.eval (ρ ^ 2) := by rfl
/-- Pointwise evaluation of `planarQESOscRadialAnsatz`. -/
@[simp, grind =] theorem planarQESOscRadialAnsatz_apply (a b ν : ℝ) (q : ℝ[X]) (ρ : ℝ) :
    planarQESOscRadialAnsatz a b ν q ρ =
      Real.exp (-a / 4 * ρ ^ 4 - b / 2 * ρ ^ 2) * ρ ^ (2 * ν) * q.eval (ρ ^ 2) := by rfl

/-- Similarity bridge on `(0, ∞)` relating `planarQESOscRadialAnsatz` to `radialQESOscAnsatz` at
effective angular momentum `l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem planarQESOscRadialAnsatz_eq_similarity (a b μ₁ μ₂ ν : ℝ) (q : ℝ[X]) {ρ : ℝ}
    (hρ : 0 < ρ) :
    planarQESOscRadialAnsatz a b ν q ρ =
      ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * radialQESOscAnsatz a b (2 * ν + μ₁ + μ₂ - 1 / 2) q ρ := by
  rw [planarQESOscRadialAnsatz_apply, radialQESOscAnsatz_apply]
  have hr : ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * ρ ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) = ρ ^ (2 * ν) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [← hr]; ring

/-- `C²` regularity of `planarQESOscRadialAnsatz` on `(0, ∞)`. -/
theorem contDiffOn_planarQESOscRadialAnsatz (a b ν : ℝ) (q : ℝ[X]) :
    ContDiffOn ℝ 2 (planarQESOscRadialAnsatz a b ν q) (Ioi 0) :=
  (contDiffOn_radialQESOscAnsatz a b (2 * ν - 1) q).congr fun _ _ ↦ by
    simp [planarQESOscRadialAnsatz_apply, radialQESOscAnsatz_apply, sub_add_cancel]

/-- Action of `planarRadialOp` on `planarQESOscRadialAnsatz` in terms of `radialQESOscHam`. -/
theorem planarRadialOp_planarQESOscRadialAnsatz_eq (a b μ₁ μ₂ ν : ℝ) (n : ℕ) (q : ℝ[X])
    {ρ : ℝ} (hρ : 0 < ρ) :
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
    planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
        (planarQESOscRadialAnsatz a b ν q) ρ =
      (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) *
        radialQESOscHam a b l n (radialQESOscAnsatz a b l q) ρ := by
  intro l
  have hsim := planarRadialOp_similarity_of_eqOn_Ioi (μ₁ := μ₁) (μ₂ := μ₂) (ν := ν)
    (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
    (fun r hr ↦ planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q hr) hρ
    (contDiffOn_radialQESOscAnsatz a b l q)
  rw [hsim, radialQESOscHam_apply]; congr 2; rw [planarQESOscRadialPotential_apply]
  dsimp only [l]; ring

/-- Equivalence between the planar QES radial ODE on `(0, ∞)` and the algebraic polynomial
eigenvalue equation for `radialQESOscPolyOp`. -/
theorem planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp (a b μ₁ μ₂ ν : ℝ) (n : ℕ)
    (q : ℝ[X]) (E : ℝ) :
    (∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
        (planarQESOscRadialAnsatz a b ν q) ρ = E * planarQESOscRadialAnsatz a b ν q ρ) ↔
      radialQESOscPolyOp a b (2 * ν + μ₁ + μ₂ - 1 / 2) n q = C (2 * E) * q := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  rw [← radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n q (2 * E)]
  constructor <;> intro h ρ hρ
  · have h1 := h ρ hρ
    rw [planarRadialOp_planarQESOscRadialAnsatz_eq a b μ₁ μ₂ ν n q hρ,
      planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q hρ] at h1
    have hpre : (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hρ _).ne'
    exact mul_left_cancel₀ hpre (by linear_combination h1)
  · rw [planarRadialOp_planarQESOscRadialAnsatz_eq a b μ₁ μ₂ ν n q hρ,
      planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q hρ, h ρ hρ]; ring

/-- Bridge from a radial QES eigenvalue equation to the full 2D Dunkl Hamiltonian equation away
from the coordinate axes. -/
theorem dunklHamiltonian2D_planarQESOsc_of_radial (a b μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m n : ℕ) {q : ℝ[X]} {E : ℝ}
    (hq : ∀ ρ > 0, planarRadialOp μ₁ μ₂ (nuVal ε₁ ε₂ m)
        (planarQESOscRadialPotential a b μ₁ μ₂ (nuVal ε₁ ε₂ m) n)
        (planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m) q) ρ =
      E * planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m) q ρ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m
    let ψ := polarSep (planarQESOscRadialAnsatz a b ν q) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
    dunklHamiltonian2D μ₁ μ₂ (planarQESOscPotential a b μ₁ μ₂ ν n) ψ (x, y) = E * ψ (x, y) := by
  intro ν ψ
  have hρ : 0 < polarRadius (x, y) := by
    rw [polarRadius_apply]
    exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))
  dsimp only [ψ]
  rw [planarQESOscPotential_def a b μ₁ μ₂ ν n,
    dunklHamiltonian2D_polarSep_angular μ₁ μ₂ (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν q) hε₁ hε₂ m hx hy
      ((contDiffOn_planarQESOscRadialAnsatz a b ν q).contDiffAt (isOpen_Ioi.mem_nhds hρ)),
    hq (polarRadius (x, y)) hρ,
    polarSep_of_ne_zero _ _ fun h0 ↦ hx (congrArg Prod.fst h0)]
  ring

/-- Weighted radial `L²(0, ∞)` integrability for products of `planarQESOscRadialAnsatz`. -/
theorem integrableOn_planarQESOscRadialAnsatz_mul {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν)
    (q₁ q₂ : ℝ[X]) :
    IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarQESOscRadialAnsatz a b ν q₁ ρ * planarQESOscRadialAnsatz a b ν q₂ ρ)) (Ioi 0) := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl : -3 / 2 < l := by dsimp [l]; linarith
  exact (integrableOn_radialQESOscAnsatz_mul (b := b) ha hl q₁ q₂).congr_fun
    (fun ρ hρ ↦ (planarRadial_weight_mul_eqOn
      (fun _ hr ↦ planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q₁ hr)
      (fun _ hr ↦ planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q₂ hr) hρ).symm)
    measurableSet_Ioi

/-- Weighted radial `L²(0, ∞)` orthogonality of distinct planar QES oscillator eigenstates. -/
theorem integral_planarQESOscRadialAnsatz_mul_eq_zero {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) (n : ℕ)
    {q₁ q₂ : ℝ[X]} {E₁ E₂ : ℝ} (hE : E₁ ≠ E₂)
    (hq₁ : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν q₁) ρ = E₁ * planarQESOscRadialAnsatz a b ν q₁ ρ)
    (hq₂ : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν q₂) ρ = E₂ * planarQESOscRadialAnsatz a b ν q₂ ρ) :
    ∫ ρ in Ioi 0, ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (planarQESOscRadialAnsatz a b ν q₁ ρ * planarQESOscRadialAnsatz a b ν q₂ ρ) = 0 := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl : -3 / 2 < l := by dsimp [l]; linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (planarRadial_weight_mul_eqOn
    (fun _ hr ↦ planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q₁ hr)
    (fun _ hr ↦ planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν q₂ hr))]
  exact integral_radialQESOscAnsatz_mul_eq_zero ha hl n
    (by intro h; apply hE; linarith)
    ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n q₁ (2 * E₁)).mpr
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n q₁ E₁).mp hq₁))
    ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n q₂ (2 * E₂)).mpr
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n q₂ E₂).mp hq₂))

/-- Weighted planar `L²` integrability of separated planar QES oscillator ansätze. -/
theorem integrable_planarQESOsc {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) (q : ℝ[X]) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ (2 * μ₁) * |p.2| ^ (2 * μ₂) *
      (polarSep (planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m) q)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) p) ^ 2) :=
  integrable_polarSep_weight hμ₁ hμ₂ (contDiff_dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m).continuous
    (contDiffOn_planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m) q).continuousOn
    (by simpa only [sq] using
      integrableOn_planarQESOscRadialAnsatz_mul ha b hμ₁ hμ₂ (nuVal_nonneg ε₁ ε₂ m) q q)

/-! ### Section 4: QES Spectrum, Nodal Counts, Completeness, and Minimality -/

private lemma weighted_wronskian_eq_similarity {a b μ₁ μ₂ ν : ℝ} {p₀ : ℝ[X]} {R : ℝ → ℝ}
    (hcR : ContDiffOn ℝ 2 R (Ioi 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    let c : ℝ := μ₁ + μ₂ + 1 / 2
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
    let Q : ℝ → ℝ := fun r ↦ r ^ c * R r
    ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (deriv R ρ * planarQESOscRadialAnsatz a b ν p₀ ρ -
        R ρ * deriv (planarQESOscRadialAnsatz a b ν p₀) ρ) =
      deriv Q ρ * radialQESOscAnsatz a b l p₀ ρ -
        Q ρ * deriv (radialQESOscAnsatz a b l p₀) ρ := by
  intro c l Q
  let R₀ := planarQESOscRadialAnsatz a b ν p₀; let Q₀ := radialQESOscAnsatz a b l p₀
  have hQ₀ : Q₀ =ᶠ[𝓝 ρ] fun r ↦ r ^ c * R₀ r :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hρ) fun r (hr : 0 < r) ↦ by
      change Q₀ r = r ^ c * R₀ r; dsimp only [Q₀, R₀]
      rw [planarQESOscRadialAnsatz_eq_similarity a b μ₁ μ₂ ν p₀ hr, ← mul_assoc,
        ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  have hdQ : deriv Q ρ = c * ρ ^ (c - 1) * R ρ + ρ ^ c * deriv R ρ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).mul
      (((hcR.of_le (by norm_num)).differentiableOn_one.differentiableAt
        (isOpen_Ioi.mem_nhds hρ)).hasDerivAt)).deriv
  have hdQ₀ : deriv Q₀ ρ = c * ρ ^ (c - 1) * R₀ ρ + ρ ^ c * deriv R₀ ρ := hQ₀.deriv_eq.trans
    ((Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).mul
      ((((contDiffOn_planarQESOscRadialAnsatz a b ν p₀).of_le
        (by norm_num)).differentiableOn_one.differentiableAt
          (isOpen_Ioi.mem_nhds hρ)).hasDerivAt)).deriv
  have hcc : ρ ^ c * ρ ^ c = ρ ^ (2 * μ₁ + 2 * μ₂ + 1) := by
    rw [← Real.rpow_add hρ]; congr 1; dsimp only [c]; ring
  change ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (deriv R ρ * R₀ ρ - R ρ * deriv R₀ ρ) =
    deriv Q ρ * Q₀ ρ - Q ρ * deriv Q₀ ρ
  rw [hdQ, hdQ₀, hQ₀.eq_of_nhds, show Q ρ = ρ ^ c * R ρ from rfl, ← hcc]; ring

/-- Ground-state minimality for smooth planar QES radial states: no state
`R(ρ) = exp(-a/4 ρ⁴ - b/2 ρ²) ρ^{2ν} f(ρ)` with `f` right-continuous and nonvanishing at `0`
and vanishing weighted Wronskian against the ground state at `0⁺` and `∞` can have energy
strictly below a nodeless ground state `E₀`. -/
theorem planarQESOsc_no_eigenvalue_below_ground_state (a b μ₁ μ₂ ν : ℝ) (n : ℕ)
    {p₀ : ℝ[X]} {E₀ E' : ℝ} (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν p₀) ρ = E₀ * planarQESOscRadialAnsatz a b ν p₀ ρ)
    {R f : ℝ → ℝ}
    (hR : ∀ ρ > 0, R ρ = Real.exp (-a / 4 * ρ ^ 4 - b / 2 * ρ ^ 2) * ρ ^ (2 * ν) * f ρ)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcR : ContDiffOn ℝ 2 R (Ioi 0))
    (hR_ham : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      R ρ = E' * R ρ) (hE' : E' < E₀)
    (hW₀ : Tendsto (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (deriv R ρ * planarQESOscRadialAnsatz a b ν p₀ ρ -
        R ρ * deriv (planarQESOscRadialAnsatz a b ν p₀) ρ)) (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
      (deriv R ρ * planarQESOscRadialAnsatz a b ν p₀ ρ -
        R ρ * deriv (planarQESOscRadialAnsatz a b ν p₀) ρ)) atTop (𝓝 0)) : False := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  let c : ℝ := μ₁ + μ₂ + 1 / 2
  let Q : ℝ → ℝ := fun ρ ↦ ρ ^ c * R ρ
  have hcQ : ContDiffOn ℝ 2 Q (Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).of_le le_top).mul hcR
  have hQ_eq : ∀ ρ > 0, Q ρ = Real.exp (-a / 4 * ρ ^ 4 - b / 2 * ρ ^ 2) * ρ ^ (l + 1) * f ρ := by
    intro ρ hρ; rw [show Q ρ = ρ ^ c * R ρ from rfl, hR ρ hρ]
    have hr : ρ ^ c * ρ ^ (2 * ν) = ρ ^ (l + 1) := by
      rw [← Real.rpow_add hρ]; congr 1; dsimp only [c, l]; ring
    rw [← hr]; ring
  have hRQ : ∀ ρ > 0, R ρ = ρ ^ (-c) * Q ρ := fun ρ hρ ↦ by
    dsimp only [Q]; rw [← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, one_mul]
  have hQ_ham : ∀ ρ > 0, radialQESOscHam a b l n Q ρ = (2 * E') * Q ρ := fun ρ hρ ↦ by
    have hsim := planarRadialOp_similarity_of_eqOn_Ioi (μ₁ := μ₁) (μ₂ := μ₂) (ν := ν)
      (planarQESOscRadialPotential a b μ₁ μ₂ ν n) hRQ hρ hcQ
    dsimp only at hsim; rw [hR_ham ρ hρ, hRQ ρ hρ, planarQESOscRadialPotential_apply] at hsim
    rw [radialQESOscHam_apply]; dsimp only [c, l] at hsim ⊢
    have hpre : (1 / 2 : ℝ) * ρ ^ (-(μ₁ + μ₂ + 1 / 2)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hρ _).ne'
    exact mul_left_cancel₀ hpre (by linear_combination -hsim)
  exact radialQESOsc_no_eigenvalue_below_ground_state a b l n hp₀_ne
    hp₀_cnt ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n p₀ (2 * E₀)).mpr
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n p₀ E₀).mp hp₀_ham))
    hQ_eq hf_cont hf0 hcQ hQ_ham (by linarith)
    (hW₀.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hρ ↦
      weighted_wronskian_eq_similarity hcR hρ))
    (hWtop.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hρ ↦
      weighted_wronskian_eq_similarity hcR hρ))

/-- Ground-state minimality for nontrivial polynomial ansätze
`planarQESOscRadialAnsatz a b ν q`. -/
theorem planarQESOsc_no_poly_eigenvalue_below_ground_state {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) (n : ℕ)
    {p₀ q : ℝ[X]} {E₀ E' : ℝ} (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν p₀) ρ = E₀ * planarQESOscRadialAnsatz a b ν p₀ ρ)
    (hq_ne : q ≠ 0)
    (hq_ham : ∀ ρ > 0, planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
      (planarQESOscRadialAnsatz a b ν q) ρ = E' * planarQESOscRadialAnsatz a b ν q ρ)
    (hE' : E' < E₀) : False := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  exact radialQESOsc_no_poly_eigenvalue_below_ground_state ha b (by dsimp [l]; linarith) n hp₀_ne
    hp₀_cnt ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n p₀ (2 * E₀)).mpr
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n p₀ E₀).mp hp₀_ham))
    hq_ne ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n q (2 * E')).mpr
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n q E').mp hq_ham))
    (by linarith)

/-- Existence of `n + 1` QES eigenstates for the planar isotropic Dunkl oscillator with strictly
increasing energies, monic polynomials nonvanishing at `0`, exact nodal counts, radial and 2D
eigenvalue equations, weighted planar `L²` integrability, radial weighted orthogonality,
degree-`≤ n` completeness, and ground-state minimality. -/
theorem exists_planarQESOsc_eigenstates {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m n : ℕ) :
    let ν := nuVal ε₁ ε₂ m
    let Φ := dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m
    ∃ (E : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictMono E ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, posRootsCount (p k) = k.1) ∧
      (∀ k, ∀ ρ > 0,
        planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
          (planarQESOscRadialAnsatz a b ν (p k)) ρ =
          E k * planarQESOscRadialAnsatz a b ν (p k) ρ) ∧
      (∀ k, ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
        dunklHamiltonian2D μ₁ μ₂ (planarQESOscPotential a b μ₁ μ₂ ν n)
          (polarSep (planarQESOscRadialAnsatz a b ν (p k)) Φ) (x, y) =
          E k * polarSep (planarQESOscRadialAnsatz a b ν (p k)) Φ (x, y)) ∧
      (∀ k, Integrable (fun q : ℝ × ℝ ↦
        |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
          (polarSep (planarQESOscRadialAnsatz a b ν (p k)) Φ q) ^ 2)) ∧
      (∀ j k, j ≠ k →
        ∫ ρ in Ioi 0, ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
          (planarQESOscRadialAnsatz a b ν (p j) ρ *
            planarQESOscRadialAnsatz a b ν (p k) ρ) = 0) ∧
      (∀ E' : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n →
        (∀ ρ > 0,
          planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
            (planarQESOscRadialAnsatz a b ν q) ρ =
            E' * planarQESOscRadialAnsatz a b ν q ρ) →
        E' ∈ Set.range E) ∧
      (∀ E' : ℝ, ∀ q : ℝ[X], q ≠ 0 →
        (∀ ρ > 0,
          planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
            (planarQESOscRadialAnsatz a b ν q) ρ =
            E' * planarQESOscRadialAnsatz a b ν q ρ) →
        E 0 ≤ E') := by
  intro ν Φ
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hν : 0 ≤ ν := nuVal_nonneg ε₁ ε₂ m
  have hl : -3 / 2 < l := by dsimp [l]; linarith
  obtain ⟨E_rad, p, hE_mono, hp_monic, hp_ham, hp_nodal, _, _, hp_comp⟩ :=
    exists_radialQESOsc_eigenstates ha b hl n
  let E : Fin (n + 1) → ℝ := fun k ↦ (1 / 2 : ℝ) * E_rad k
  have hrad : ∀ k, ∀ ρ > 0,
      planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν n)
        (planarQESOscRadialAnsatz a b ν (p k)) ρ =
        E k * planarQESOscRadialAnsatz a b ν (p k) ρ := fun k ↦
    (planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n (p k) (E k)).mpr
      ((radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n (p k) (2 * E k)).mp
        (by simpa [E] using hp_ham k))
  refine ⟨E, p, fun i j hij ↦ by dsimp [E]; linarith [hE_mono hij], hp_monic, hp_nodal, hrad,
    fun k x y hx hy ↦ dunklHamiltonian2D_planarQESOsc_of_radial a b μ₁ μ₂ hε₁ hε₂ m n (hrad k)
      hx hy,
    fun k ↦ integrable_planarQESOsc ha b hμ₁ hμ₂ ε₁ ε₂ m (p k),
    fun j k hjk ↦ integral_planarQESOscRadialAnsatz_mul_eq_zero ha b hμ₁ hμ₂ hν n
      (fun h ↦ hjk (hE_mono.injective (by dsimp [E] at h; linarith))) (hrad j) (hrad k),
    ?_, ?_⟩
  · intro E' q hq0 hqdeg hq_rad
    obtain ⟨k, hk⟩ := hp_comp (2 * E') q hq0 hqdeg
      ((planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν n q E').mp hq_rad)
    exact ⟨k, by dsimp [E]; linarith⟩
  · intro E' q hq0 hq_rad; by_contra! hlt
    exact planarQESOsc_no_poly_eigenvalue_below_ground_state ha b hμ₁ hμ₂ hν n
      (hp_monic 0).1.ne_zero (by simpa using hp_nodal 0) (hrad 0) hq0 hq_rad hlt

/-! ### Section 5: Explicit `n = 0` and `n = 1` Planar QES Solutions -/

/-- Explicit `n = 0` energy `(2ν + μ₁ + μ₂ + 1) b` of the planar QES Dunkl oscillator. -/
def planarQESOsc_n0_energy (b μ₁ μ₂ ν : ℝ) : ℝ := (2 * ν + μ₁ + μ₂ + 1) * b
/-- Definitional expansion of `planarQESOsc_n0_energy`. -/
theorem planarQESOsc_n0_energy_def (b μ₁ μ₂ ν : ℝ) :
    planarQESOsc_n0_energy b μ₁ μ₂ ν = (2 * ν + μ₁ + μ₂ + 1) * b := by rfl
/-- Pointwise evaluation of `planarQESOsc_n0_energy`. -/
@[simp, grind =] theorem planarQESOsc_n0_energy_apply (b μ₁ μ₂ ν : ℝ) :
    planarQESOsc_n0_energy b μ₁ μ₂ ν = (2 * ν + μ₁ + μ₂ + 1) * b := by rfl

/-- Explicit `n = 0` radial QES Schrödinger equation on `(0, ∞)`. -/
theorem planarRadialOp_planarQESOsc_n0 (a b μ₁ μ₂ ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν 0)
      (planarQESOscRadialAnsatz a b ν 1) ρ =
      planarQESOsc_n0_energy b μ₁ μ₂ ν * planarQESOscRadialAnsatz a b ν 1 ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  refine (planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν 0 1
    (planarQESOsc_n0_energy b μ₁ μ₂ ν)).mpr ?_ ρ hρ
  rw [radialQESOscPolyOp_n0 a b l, planarQESOsc_n0_energy_apply]; congr 2; dsimp only [l]; ring

/-- Full 2D Dunkl Hamiltonian equation for the explicit `n = 0` planar QES state away from the
coordinate axes. -/
theorem dunklHamiltonian2D_planarQESOsc_n0 (a b μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m
    let ψ := polarSep (planarQESOscRadialAnsatz a b ν 1) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
    dunklHamiltonian2D μ₁ μ₂ (planarQESOscPotential a b μ₁ μ₂ ν 0) ψ (x, y) =
      planarQESOsc_n0_energy b μ₁ μ₂ ν * ψ (x, y) :=
  dunklHamiltonian2D_planarQESOsc_of_radial a b μ₁ μ₂ hε₁ hε₂ m 0
    (fun _ hr ↦ planarRadialOp_planarQESOsc_n0 a b μ₁ μ₂ _ hr) hx hy

/-- Weighted planar `L²` integrability for the explicit `n = 0` planar QES state. -/
theorem integrable_planarQESOsc_n0 {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) :
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
      (polarSep (planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m) 1)
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) q) ^ 2) :=
  integrable_planarQESOsc ha b hμ₁ hμ₂ ε₁ ε₂ m 1

/-- Explicit `n = 1` energies of the planar QES Dunkl oscillator (`σ = 1` ground, `σ = -1`
first excited). -/
def planarQESOsc_n1_energy (a b μ₁ μ₂ ν σ : ℝ) : ℝ :=
  (2 * ν + μ₁ + μ₂ + 2) * b - σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2))
/-- Definitional expansion of `planarQESOsc_n1_energy`. -/
theorem planarQESOsc_n1_energy_def (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESOsc_n1_energy a b μ₁ μ₂ ν σ =
      (2 * ν + μ₁ + μ₂ + 2) * b -
        σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2)) := by rfl
/-- Pointwise evaluation of `planarQESOsc_n1_energy`. -/
@[simp, grind =] theorem planarQESOsc_n1_energy_apply (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESOsc_n1_energy a b μ₁ μ₂ ν σ =
      (2 * ν + μ₁ + μ₂ + 2) * b -
        σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2)) := by rfl

/-- Explicit `n = 1` polynomial factor `2 a X + b + σ √(b² + 2a(4ν + 2μ₁ + 2μ₂ + 2))` of the
planar QES Dunkl oscillator (`σ = 1` ground, `σ = -1` first excited). -/
def planarQESOsc_n1_poly (a b μ₁ μ₂ ν σ : ℝ) : ℝ[X] :=
  2 * C a * X + C (b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2)))
/-- Definitional expansion of `planarQESOsc_n1_poly`. -/
theorem planarQESOsc_n1_poly_def (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESOsc_n1_poly a b μ₁ μ₂ ν σ =
      2 * C a * X +
        C (b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2))) := by rfl
/-- Pointwise evaluation of `planarQESOsc_n1_poly`. -/
@[simp, grind =] theorem planarQESOsc_n1_poly_apply (a b μ₁ μ₂ ν σ : ℝ) :
    planarQESOsc_n1_poly a b μ₁ μ₂ ν σ =
      2 * C a * X +
        C (b + σ * Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2))) := by rfl

/-- Explicit `n = 1` radial QES Schrödinger equation on `(0, ∞)` (`σ² = 1`). -/
theorem planarRadialOp_planarQESOsc_n1_branch (a b μ₁ μ₂ ν σ : ℝ) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    planarRadialOp μ₁ μ₂ ν (planarQESOscRadialPotential a b μ₁ μ₂ ν 1)
      (planarQESOscRadialAnsatz a b ν (planarQESOsc_n1_poly a b μ₁ μ₂ ν σ)) ρ =
      planarQESOsc_n1_energy a b μ₁ μ₂ ν σ *
        planarQESOscRadialAnsatz a b ν (planarQESOsc_n1_poly a b μ₁ μ₂ ν σ) ρ := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  have hl_eq : 2 * l + 3 = 4 * ν + 2 * μ₁ + 2 * μ₂ + 2 := by dsimp [l]; ring
  have hl_eq2 : 2 * l + 5 = 4 * ν + 2 * μ₁ + 2 * μ₂ + 4 := by dsimp [l]; ring
  have hpoly_op := radialQESOscPolyOp_n1_branch a b l σ hσ (by rwa [hl_eq])
  refine (planarRadialOp_planarQESOscRadialAnsatz_iff_polyOp a b μ₁ μ₂ ν 1 _ _).mpr ?_ ρ hρ
  dsimp only at hpoly_op; rw [planarQESOsc_n1_poly_apply, planarQESOsc_n1_energy_apply, ← hl_eq]
  rw [show 2 * ((2 * ν + μ₁ + μ₂ + 2) * b - σ * Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3))) =
    b * (2 * l + 5) - 2 * σ * Real.sqrt (b ^ 2 + 2 * a * (2 * l + 3)) by rw [hl_eq2]; ring]
  exact hpoly_op

/-- Full 2D Dunkl Hamiltonian equation for the explicit `n = 1` planar QES eigenstates (`σ² = 1`)
away from the coordinate axes. -/
theorem dunklHamiltonian2D_planarQESOsc_n1_branch (a b μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 2))
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ν := nuVal ε₁ ε₂ m
    let q := planarQESOsc_n1_poly a b μ₁ μ₂ ν σ
    let ψ := polarSep (planarQESOscRadialAnsatz a b ν q) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m)
    dunklHamiltonian2D μ₁ μ₂ (planarQESOscPotential a b μ₁ μ₂ ν 1) ψ (x, y) =
      planarQESOsc_n1_energy a b μ₁ μ₂ ν σ * ψ (x, y) :=
  dunklHamiltonian2D_planarQESOsc_of_radial a b μ₁ μ₂ hε₁ hε₂ m 1
    (fun _ hr ↦ planarRadialOp_planarQESOsc_n1_branch a b μ₁ μ₂ _ σ hσ hΔ hr) hx hy

/-- Weighted planar `L²` integrability for the explicit `n = 1` planar QES eigenstates. -/
theorem integrable_planarQESOsc_n1_branch {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (ε₁ ε₂ m : ℕ) (σ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * μ₁) * |q.2| ^ (2 * μ₂) *
      (polarSep (planarQESOscRadialAnsatz a b (nuVal ε₁ ε₂ m)
        (planarQESOsc_n1_poly a b μ₁ μ₂ (nuVal ε₁ ε₂ m) σ))
        (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) q) ^ 2) :=
  integrable_planarQESOsc ha b hμ₁ hμ₂ ε₁ ε₂ m _

/-- Nodal count `0` for the `n = 1` ground-state polynomial (`σ = 1`) when `0 < a`, `-1/2 < μ₁`,
`-1/2 < μ₂`, and `0 ≤ ν`. -/
theorem posRootsCount_planarQESOsc_n1_ground {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) :
    posRootsCount (planarQESOsc_n1_poly a b μ₁ μ₂ ν 1) = 0 := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  rw [planarQESOsc_n1_poly_apply, one_mul,
    show 4 * ν + 2 * μ₁ + 2 * μ₂ + 2 = 2 * l + 3 by dsimp [l]; ring]
  exact posRootsCount_n1_ground ha b (by dsimp [l]; linarith)

/-- Nodal count `1` for the `n = 1` first-excited polynomial (`σ = -1`) when `0 < a`,
`-1/2 < μ₁`, `-1/2 < μ₂`, and `0 ≤ ν`. -/
theorem posRootsCount_planarQESOsc_n1_excited {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ ν : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) :
    posRootsCount (planarQESOsc_n1_poly a b μ₁ μ₂ ν (-1)) = 1 := by
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  rw [planarQESOsc_n1_poly_apply, neg_one_mul, ← sub_eq_add_neg,
    show 4 * ν + 2 * μ₁ + 2 * μ₂ + 2 = 2 * l + 3 by dsimp [l]; ring]
  exact posRootsCount_n1_excited ha b (by dsimp [l]; linarith)

/-- Strict energy ordering `E₀ < E₁` for the explicit `n = 1` planar QES eigenvalues. -/
theorem planarQESOsc_n1_energy_ground_lt_excited {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ₁ μ₂ ν : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) (hν : 0 ≤ ν) :
    planarQESOsc_n1_energy a b μ₁ μ₂ ν 1 < planarQESOsc_n1_energy a b μ₁ μ₂ ν (-1) := by
  have h0 : 0 < 4 * ν + 2 * μ₁ + 2 * μ₂ + 2 := by linarith
  have hsqrt : 0 < Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [planarQESOsc_n1_energy_apply, planarQESOsc_n1_energy_apply]; linarith

end Papers.arxiv_2401_04586

end
end
