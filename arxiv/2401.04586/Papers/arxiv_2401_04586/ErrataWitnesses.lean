module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v2),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04586.LineDunklOscillator
public import Papers.arxiv_2401_04586.PlanarDunklCoulomb
public import Papers.arxiv_2401_04586.PlanarDunklOscillator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Source Discrepancy Witnesses and Intended-Domain Non-Vacuity

Formalizes explicit counterexamples (under standard Lean axioms) for the five verified source
discrepancies in Quesne (2024), `arXiv:2401.04586v2` (`main.tex`),
and verifies joint intended-domain non-vacuity across all main theorems:
1. Eq. (11) (`main.tex:156`): missing factor `b` in `ℰ^{(a,b,μ)}_ε = (μ + ε + 1/2) * b`.
2. Line 174 (`main.tex:174`): kinetic sign `+1/2` instead of `-1/2` in `H_{μ₁,μ₂}`.
3. Line 240 (`main.tex:240`): misplaced square `[8(...)]^2` instead of `8(...)^2` in ES Coulomb.
4. Lines 240, 244–299 (Eqs. (20)–(26)): necessity of `0 < 4ν + 2μ₁ + 2μ₂ + 1` (`l > -1`).
5. Lines 251–258, 282–293 (Eqs. (21), (24)–(25)): reversed `±` pairing and variational
   Rayleigh-quotient refutation of the `k = 0` ground-state ordering when `α₀ > α₁ > ⋯ > αₙ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### Section 1: Literal Source Variants for Errata Verification -/

/-- Literal 2D Dunkl Hamiltonian with the `+1/2` kinetic sign printed at `main.tex:174`. -/
def dunklHamiltonian2DLiteral (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p + dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) +
    V p * f p

/-- Definitional expansion of `dunklHamiltonian2DLiteral`. -/
theorem dunklHamiltonian2DLiteral_def (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ) :
    dunklHamiltonian2DLiteral μ₁ μ₂ V f = fun p ↦
      (1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p + dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) +
        V p * f p := by rfl

/-- Pointwise evaluation of `dunklHamiltonian2DLiteral`. -/
@[simp, grind =] theorem dunklHamiltonian2DLiteral_apply (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    dunklHamiltonian2DLiteral μ₁ μ₂ V f p =
      (1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p + dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) +
        V p * f p := by rfl

/-- Literal ES planar Dunkl-Coulomb energy with `8` inside the square (`main.tex:240`). -/
def planarESCoulombEnergyLiteral (α μ₁ μ₂ ν : ℝ) (k : ℕ) : ℝ :=
  -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2

/-- Definitional expansion of `planarESCoulombEnergyLiteral`. -/
theorem planarESCoulombEnergyLiteral_def (α μ₁ μ₂ ν : ℝ) :
    planarESCoulombEnergyLiteral α μ₁ μ₂ ν = fun k : ℕ ↦
      -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 := by rfl

/-- Pointwise evaluation of `planarESCoulombEnergyLiteral`. -/
@[simp, grind =] theorem planarESCoulombEnergyLiteral_apply (α μ₁ μ₂ ν : ℝ) (k : ℕ) :
    planarESCoulombEnergyLiteral α μ₁ μ₂ ν k =
      -(α ^ 2) / (8 * ((k : ℝ) + 2 * ν + μ₁ + μ₂ + 1 / 2)) ^ 2 := by rfl

private lemma angular_polar_point_exists (μ₁ μ₂ : ℝ) (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    (ε₁ ε₂ m : ℕ) :
    ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧
      dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (polarAngle (x, y)) ≠ 0 := by
  obtain ⟨φ, hc, hs, hΦ⟩ := exists_ne_zero_dunklAngularEigenfun μ₁ μ₂ hμ₁ hμ₂ ε₁ ε₂ m
  refine ⟨Real.cos φ, Real.sin φ, hc, hs, ?_⟩
  have hρ1 : polarRadius (Real.cos φ, Real.sin φ) = 1 := by
    rw [polarRadius_apply, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hp := (polarCoord.left_inv (Or.inr hs : (Real.cos φ, Real.sin φ) ∈
    polarCoord.source)).symm
  rw [polarCoord_symm_apply, ← polarRadius_eq_polarCoord_fst,
    ← polarAngle_eq_polarCoord_snd, hρ1, one_mul, one_mul, Prod.mk.injEq] at hp
  have hcos : Real.cos (polarAngle (Real.cos φ, Real.sin φ)) = Real.cos φ := hp.1.symm
  have hsin : Real.sin (polarAngle (Real.cos φ, Real.sin φ)) = Real.sin φ := hp.2.symm
  have h2 : Real.cos (2 * polarAngle (Real.cos φ, Real.sin φ)) = Real.cos (2 * φ) := by
    rw [Real.cos_two_mul, Real.cos_two_mul, hcos]
  simpa only [dunklAngularEigenfun_apply, hcos, hsin, h2] using hΦ

/-! ### Section 2: Counterexamples for Source Discrepancies 1–5 -/

/-- **Erratum 1 (`main.tex:156`, Eq. (11))**: for any `a > 0`, `μ > -1/2`, `ε ∈ {0, 1}`, and
`b ≠ 1`, the `n = 0` ansatz `exp (-a/4 x⁴ - b/2 x²) x^ε` is weighted `L²`-integrable, yet the
literal Eq. (11) energy `μ + ε + 1/2` fails to be the eigenvalue of `lineDunklQESHam a b μ 0`. -/
theorem erratum_eq11_missing_b {a b μ : ℝ} (ha : 0 < a) (hμ : -1 / 2 < μ) {ε : ℕ}
    (hε : ε = 0 ∨ ε = 1) (hb : b ≠ 1) :
    Integrable (fun x : ℝ ↦ |x| ^ (2 * μ) * (lineDunklQESAnsatz a b ε 1 x) ^ 2) ∧
      ∃ x : ℝ, lineDunklQESHam a b μ 0 (lineDunklQESAnsatz a b ε 1) x ≠
        (μ + (ε : ℝ) + 1 / 2) * lineDunklQESAnsatz a b ε 1 x := by
  refine ⟨by simpa only [sq] using integrable_lineDunklQESAnsatz_mul ha b hμ ε ε 1 1, 1, ?_⟩
  rw [lineDunklQES_n0_ham a b μ hε 1, lineDunklQES_n0_energy_def]
  have hψ : lineDunklQESAnsatz a b ε 1 1 ≠ 0 := by
    rw [lineDunklQESAnsatz_apply, eval_one]; positivity
  have hpos : μ + (ε : ℝ) + 1 / 2 ≠ 0 := by
    have : 0 < μ + (ε : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) ε]
    exact this.ne'
  intro heq
  have hcoeff := mul_right_cancel₀ hψ heq
  exact hb (mul_left_cancel₀ hpos (by linear_combination hcoeff))

/-- Concrete witness for Erratum 1 (`a = 1, b = 2, μ = 0, ε = 0, x = 1`). -/
theorem erratum_eq11_concrete_witness :
    lineDunklQESHam 1 2 0 0 (lineDunklQESAnsatz 1 2 0 1) 1 ≠
      (0 + (0 : ℕ) + 1 / 2 : ℝ) * lineDunklQESAnsatz 1 2 0 1 1 := by
  rw [lineDunklQES_n0_ham 1 2 0 (Or.inl rfl) 1, lineDunklQES_n0_energy_def,
    lineDunklQESAnsatz_apply, eval_one]
  norm_num

/-- **Erratum 2 (`main.tex:174`)**: on the ES isotropic Dunkl oscillator ground state
`ψ = polarSep (planarESOscRadial μ₁ μ₂ 0 0) (dunklAngularEigenfun μ₁ μ₂ 0 0 0)`, the literal
`+1/2` Hamiltonian produces `(x² + y² - (μ₁ + μ₂ + 1)) * ψ(x, y)` away from the axes. -/
theorem erratum_line174_literal_eigen_eq (μ₁ μ₂ : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let ψ := polarSep (planarESOscRadial μ₁ μ₂ 0 0) (dunklAngularEigenfun μ₁ μ₂ 0 0 0);
    dunklHamiltonian2DLiteral μ₁ μ₂ planarOscPotential ψ (x, y) =
      (x ^ 2 + y ^ 2 - (μ₁ + μ₂ + 1)) * ψ (x, y) := by
  intro ψ
  have hsum : dunklHamiltonian2DLiteral μ₁ μ₂ planarOscPotential ψ (x, y) +
      dunklHamiltonian2D μ₁ μ₂ planarOscPotential ψ (x, y) =
      2 * planarOscPotential (x, y) * ψ (x, y) := by
    rw [dunklHamiltonian2DLiteral_apply, dunklHamiltonian2D_apply]; ring
  have heig := dunklHamiltonian2D_planarESOsc μ₁ μ₂ (Or.inl rfl) (Or.inl rfl) 0 0 hx hy
  dsimp only at heig
  rw [show nuVal 0 0 0 = 0 by rw [nuVal_apply]; norm_num, planarESOscEnergy_apply] at heig
  norm_num only [Nat.cast_zero, mul_zero, zero_add] at heig
  rw [heig, planarOscPotential_apply] at hsum
  linear_combination hsum

/-- **Erratum 2 refutation**: for any `μ₁, μ₂ : ℝ`, the ES ground state is NOT an eigenstate of
the literal `+1/2` Hamiltonian `dunklHamiltonian2DLiteral` for any real eigenvalue `E`. -/
theorem erratum_line174_not_eigenstate (μ₁ μ₂ E : ℝ) :
    let ψ := polarSep (planarESOscRadial μ₁ μ₂ 0 0) (dunklAngularEigenfun μ₁ μ₂ 0 0 0);
    ¬ ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      dunklHamiltonian2DLiteral μ₁ μ₂ planarOscPotential ψ (x, y) = E * ψ (x, y) := by
  intro ψ h
  have h11 := h 1 1 one_ne_zero one_ne_zero
  have h22 := h 2 2 (by norm_num) (by norm_num)
  rw [erratum_line174_literal_eigen_eq μ₁ μ₂ one_ne_zero one_ne_zero] at h11
  rw [erratum_line174_literal_eigen_eq μ₁ μ₂ (by norm_num) (by norm_num)] at h22
  have hpos1 : ψ (1, 1) ≠ 0 := by
    dsimp only [ψ]
    rw [polarSep_of_ne_zero _ _ (by simp), planarESOscRadial_apply, dunklAngularEigenfun_apply,
      genLaguerre_zero, jacobiPoly_zero]
    simp [Real.rpow_zero]
  have hpos2 : ψ (2, 2) ≠ 0 := by
    dsimp only [ψ]
    rw [polarSep_of_ne_zero _ _ (by simp), planarESOscRadial_apply, dunklAngularEigenfun_apply,
      genLaguerre_zero, jacobiPoly_zero]
    simp [Real.rpow_zero]
  have e1 := mul_right_cancel₀ hpos1 h11
  have e2 := mul_right_cancel₀ hpos2 h22
  linarith

/-- **Erratum 3 (`main.tex:240`)**: the literal ES Coulomb energy `-(α^2) / (8*(...))^2` differs
from the true eigenvalue by a factor of `8` and causes the radial ODE for `k = 0` with
`β_lit = √(-8 E_lit)` to fail at `ρ = 1`. -/
theorem erratum_line240_radial_ode_mismatch {α μ₁ μ₂ ν : ℝ} (hα : 0 < α)
    (hk : 0 < 2 * ν + μ₁ + μ₂ + 1 / 2) :
    let E_lit := planarESCoulombEnergyLiteral α μ₁ μ₂ ν 0;
    let β_lit := Real.sqrt (-8 * E_lit);
    let R_lit : ℝ → ℝ := fun ρ ↦ Real.exp (-(1 / 2 : ℝ) * β_lit * ρ) * (β_lit * ρ) ^ (2 * ν);
    planarCoulombRadialOp μ₁ μ₂ ν (fun r ↦ -α / (2 * r)) R_lit 1 ≠ E_lit * R_lit 1 := by
  intro E_lit β_lit R_lit
  set d : ℝ := 2 * ν + μ₁ + μ₂ + 1 / 2
  have hd_pos : 0 < d := hk
  have hl : -8 * E_lit = α ^ 2 / (8 * d ^ 2) := by
    dsimp only [E_lit, d]
    rw [planarESCoulombEnergyLiteral_apply, Nat.cast_zero, zero_add]
    have hd0 : 2 * ν + μ₁ + μ₂ + 1 / 2 ≠ 0 := hd_pos.ne'
    field_simp [hd0]
  have hpos_val : 0 < -8 * E_lit := by rw [hl]; positivity
  have hnn : 0 ≤ -8 * E_lit := hpos_val.le
  have hE_eq : E_lit = -(1 / 8 : ℝ) * β_lit ^ 2 := by
    rw [show β_lit ^ 2 = -8 * E_lit from Real.sq_sqrt hnn]; ring
  have hβ_pos : 0 < β_lit := Real.sqrt_pos.mpr hpos_val
  have hβ_eq : β_lit = α / (Real.sqrt 8 * d) := by
    have hsq : β_lit ^ 2 = (α / (Real.sqrt 8 * d)) ^ 2 := by
      have hr : (α / (Real.sqrt 8 * d)) ^ 2 = α ^ 2 / (8 * d ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [show β_lit ^ 2 = -8 * E_lit from Real.sq_sqrt hnn, hl, hr]
    exact (sq_eq_sq₀ hβ_pos.le (by positivity)).mp hsq
  let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2
  let Q : ℝ → ℝ := fun r ↦ Real.exp (-(1 / 2 : ℝ) * β_lit * r) * r ^ (l + 1)
  have hR_eq : ∀ r > 0, R_lit r = β_lit ^ (2 * ν) * (r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r) := by
    intro r hr; dsimp only [R_lit, Q, l]
    rw [Real.mul_rpow hβ_pos.le hr.le,
      show β_lit ^ (2 * ν) * (r ^ (-(μ₁ + μ₂ + 1 / 2)) *
        (Real.exp (-(1 / 2 : ℝ) * β_lit * r) * r ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1))) =
        Real.exp (-(1 / 2 : ℝ) * β_lit * r) * (β_lit ^ (2 * ν) *
          (r ^ (-(μ₁ + μ₂ + 1 / 2)) * r ^ (2 * ν + μ₁ + μ₂ - 1 / 2 + 1))) by ring,
      ← Real.rpow_add hr, show -(μ₁ + μ₂ + 1 / 2) + (2 * ν + μ₁ + μ₂ - 1 / 2 + 1) = 2 * ν by ring]
  have hQ_cd : ContDiffAt ℝ 2 Q 1 := by
    have he : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * β_lit * r) :=
      (contDiff_const.mul contDiff_id).exp
    have hp : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ (l + 1)) (Ioi 0) :=
      contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr
    exact (he.contDiffOn.mul hp).contDiffAt (isOpen_Ioi.mem_nhds one_pos)
  have hev_R : R_lit =ᶠ[𝓝 1] fun r ↦ β_lit ^ (2 * ν) * (r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r) :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds one_pos) hR_eq
  have hev_dR : deriv R_lit =ᶠ[𝓝 1] fun r ↦
      β_lit ^ (2 * ν) * deriv (fun t ↦ t ^ (-(μ₁ + μ₂ + 1 / 2)) * Q t) r := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with r hr
    have hr_ev : R_lit =ᶠ[𝓝 r] fun t ↦ β_lit ^ (2 * ν) * (t ^ (-(μ₁ + μ₂ + 1 / 2)) * Q t) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr) hR_eq
    rw [hr_ev.deriv_eq, deriv_const_mul_field']
  have hsim := planarCoulombRadialOp_similarity μ₁ μ₂ ν (fun r ↦ -α / (2 * r)) Q one_pos hQ_cd
  dsimp only at hsim
  have hop_sc : planarCoulombRadialOp μ₁ μ₂ ν (fun r ↦ -α / (2 * r)) R_lit 1 =
      β_lit ^ (2 * ν) * planarCoulombRadialOp μ₁ μ₂ ν (fun r ↦ -α / (2 * r))
        (fun r ↦ r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r) 1 := by
    rw [planarCoulombRadialOp_apply, planarCoulombRadialOp_apply, hev_R.eq_of_nhds,
      hev_R.deriv_eq, deriv_const_mul_field', hev_dR.deriv_eq, deriv_const_mul_field']
    ring
  have hQ_d1 : ∀ t > 0, HasDerivAt Q
      (Real.exp (-(1 / 2 : ℝ) * β_lit * t) * t ^ l *
        ((-(1 / 2 : ℝ) * β_lit * t + (l + 1)))) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * β_lit * u))
        (-(1 / 2 : ℝ) * β_lit * Real.exp (-(1 / 2 : ℝ) * β_lit * t)) t :=
      (((hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ) * β_lit)).congr_deriv
        (mul_one _)).exp.congr_deriv (by ring)
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ (l + 1)) ((l + 1) * t ^ l) t := by
      simpa [add_sub_cancel_right] using
        (Real.hasDerivAt_rpow_const (x := t) (p := l + 1) (Or.inl ht.ne'))
    have hpow : t ^ (l + 1) = t * t ^ l := by rw [Real.rpow_add ht, Real.rpow_one, mul_comm]
    refine (hexp.mul hrp).congr_deriv ?_; rw [hpow]; ring
  have hQ_d2 : deriv (deriv Q) 1 =
      Real.exp (-(1 / 2 : ℝ) * β_lit) *
        ((-(1 / 2 : ℝ) * β_lit) ^ 2 + 2 * (-(1 / 2 : ℝ) * β_lit) * (l + 1) + l * (l + 1)) := by
    let d1 : ℝ → ℝ := fun t ↦
      Real.exp (-(1 / 2 : ℝ) * β_lit * t) * t ^ l * (-(1 / 2 : ℝ) * β_lit * t + (l + 1))
    have hev : deriv Q =ᶠ[𝓝 1] d1 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds one_pos) fun t ht ↦ (hQ_d1 t ht).deriv
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * β_lit * u))
        (-(1 / 2 : ℝ) * β_lit * Real.exp (-(1 / 2 : ℝ) * β_lit * 1)) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).const_mul (-(1 / 2 : ℝ) * β_lit)).congr_deriv
        (mul_one _)).exp.congr_deriv (by ring)
    have hrp : HasDerivAt (fun u : ℝ ↦ u ^ l) (l * (1 : ℝ) ^ (l - 1)) 1 :=
      Real.hasDerivAt_rpow_const (x := 1) (p := l) (Or.inl one_ne_zero)
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * β_lit * t + (l + 1))
        (-(1 / 2 : ℝ) * β_lit) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).const_mul (-(1 / 2 : ℝ) * β_lit)).congr_deriv
        (mul_one _)).add_const _
    have hd1 : HasDerivAt d1 _ 1 := (hexp.mul hrp).mul hlin
    rw [hev.deriv_eq, hd1.deriv]
    simp only [Pi.mul_apply, Real.one_rpow, mul_one]; ring
  have hQ1 : Q 1 = Real.exp (-(1 / 2 : ℝ) * β_lit) := by simp [Q]
  have hR1 : R_lit 1 = β_lit ^ (2 * ν) * Real.exp (-(1 / 2 : ℝ) * β_lit) := by
    dsimp only [R_lit]; rw [mul_one]; ring
  rw [hop_sc, hsim, hQ_d2, hQ1, hR1, hE_eq]
  simp only [Real.one_rpow, one_pow, mul_one, div_one]
  have hdiff : (1 / 2 : ℝ) * (β_lit * d - α) ≠ 0 := by
    rw [hβ_eq]
    intro h0
    have h1 : α / (Real.sqrt 8 * d) * d = α := by linarith
    have h2 : α / Real.sqrt 8 = α := by
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hd_pos.ne'] at h1
    have h3 : α = α * Real.sqrt 8 := by
      have hs8 : Real.sqrt 8 ≠ 0 := by positivity
      exact (div_eq_iff hs8).mp h2
    have h4 : Real.sqrt 8 = 1 := mul_left_cancel₀ hα.ne' (by linarith)
    have h5 := congrArg (· ^ 2) h4; rw [Real.sq_sqrt (by norm_num)] at h5; norm_num at h5
  intro heq
  have hmul : β_lit ^ (2 * ν) * Real.exp (-(1 / 2 : ℝ) * β_lit) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hβ_pos _).ne' (Real.exp_pos _).ne'
  rw [show (2 * ν + μ₁ + μ₂ - 1 / 2 : ℝ) = l from rfl] at heq
  have hfactor : β_lit ^ (2 * ν) * ((1 / 2 : ℝ) *
      (-(Real.exp (-(1 / 2 : ℝ) * β_lit) *
        ((-(1 / 2 : ℝ) * β_lit) ^ 2 + 2 * (-(1 / 2 : ℝ) * β_lit) * (l + 1) + l * (l + 1))) +
      (2 * (-α / 2) + l * (l + 1)) * Real.exp (-(1 / 2 : ℝ) * β_lit))) -
      (-(1 / 8 : ℝ) * β_lit ^ 2 * (β_lit ^ (2 * ν) * Real.exp (-(1 / 2 : ℝ) * β_lit))) =
      (β_lit ^ (2 * ν) * Real.exp (-(1 / 2 : ℝ) * β_lit)) *
        ((1 / 2 : ℝ) * (β_lit * (l + 1) - α)) := by ring
  have hprod0 : (β_lit ^ (2 * ν) * Real.exp (-(1 / 2 : ℝ) * β_lit)) *
      ((1 / 2 : ℝ) * (β_lit * (l + 1) - α)) = 0 := by
    rw [← hfactor, heq, sub_self]
  have hzero := (mul_eq_zero.mp hprod0).resolve_left hmul
  exact hdiff (by dsimp only [d, l] at *; linarith)

/-- **Erratum 4a (`main.tex:240`)**: under only `-1/2 < μ₁, μ₂`, the ES Dunkl-Coulomb `k = 0,
ν = 0` denominator vanishes at `μ₁ = μ₂ = -1/4`, and at `μ₁ = μ₂ = -3/8` the literal state
fails weighted radial `L²(0, ∞)` integrability. -/
theorem erratum_esCoulomb_not_integrable_example :
    let μ₁ : ℝ := -3 / 8; let μ₂ : ℝ := -3 / 8;
    -1 / 2 < μ₁ ∧ -1 / 2 < μ₂ ∧
      ((0 : ℕ) : ℝ) + 2 * nuVal 0 0 0 + (-1 / 4 : ℝ) + (-1 / 4 : ℝ) + 1 / 2 = 0 ∧
      ¬ IntegrableOn (fun ρ : ℝ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) *
        (planarESCoulombRadial 1 μ₁ μ₂ (nuVal 0 0 0) 0 ρ) ^ 2) (Ioi 0) := by
  intro μ₁ μ₂
  refine ⟨by norm_num, by norm_num, by rw [nuVal_apply]; norm_num, fun hint ↦ ?_⟩
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (1 : ℝ)) := by
    have hsub := hint.mono_set (Ici_subset_Ioi.mpr one_pos)
    refine hsub.mono' (aestronglyMeasurable_const) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ (hρ : 1 ≤ ρ)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le one_pos hρ
    rw [Real.norm_of_nonneg zero_le_one, planarESCoulombRadial_apply,
      planarESCoulombBeta_apply, nuVal_apply]
    have hval : ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (Real.exp (-(1 / 2 : ℝ) * (1 / ((0 : ℕ) +
        2 * ((0 : ℕ) + ((0 + 0 : ℕ) : ℝ) / 2) + μ₁ + μ₂ + 1 / 2)) * ρ) *
        (1 / ((0 : ℕ) + 2 * ((0 : ℕ) + ((0 + 0 : ℕ) : ℝ) / 2) + μ₁ + μ₂ + 1 / 2) * ρ) ^
          (2 * ((0 : ℕ) + ((0 + 0 : ℕ) : ℝ) / 2)) *
        (genLaguerre ℝ (4 * ((0 : ℕ) + ((0 + 0 : ℕ) : ℝ) / 2) + 2 * μ₁ + 2 * μ₂) 0).eval
          (1 / ((0 : ℕ) + 2 * ((0 : ℕ) + ((0 + 0 : ℕ) : ℝ) / 2) + μ₁ + μ₂ + 1 / 2) * ρ)) ^ 2 =
        ρ ^ (-(1 / 2 : ℝ)) * Real.exp (4 * ρ) := by
      simp only [Nat.cast_zero, add_zero, zero_div, mul_zero, Real.rpow_zero, mul_one,
        genLaguerre_zero, eval_one, ← Real.exp_nat_mul]
      rw [show 2 * μ₁ + 2 * μ₂ + 1 = -(1 / 2 : ℝ) by norm_num [μ₁, μ₂],
        show (2 : ℕ) * (-(1 / 2 : ℝ) * (1 / (0 + μ₁ + μ₂ + 1 / 2)) * ρ) = 4 * ρ by
          dsimp [μ₁, μ₂]; ring]
    rw [hval]
    have hexp : ρ ≤ Real.exp (4 * ρ) := by
      have := Real.add_one_le_exp (4 * ρ); linarith
    have hrpow : ρ ^ (-(1 / 2 : ℝ)) * ρ = ρ ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ρ]
      rw [← Real.rpow_add hρ_pos]; congr 1; norm_num
    have h1le : 1 ≤ ρ ^ (1 / 2 : ℝ) := Real.one_le_rpow hρ (by norm_num)
    calc (1 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) := h1le
      _ = ρ ^ (-(1 / 2 : ℝ)) * ρ := hrpow.symm
      _ ≤ ρ ^ (-(1 / 2 : ℝ)) * Real.exp (4 * ρ) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hρ_pos.le _)
  rcases (integrableOn_const_iff (C := (1 : ℝ))).mp hint1 with h0 | hfin
  · norm_num at h0
  · simp at hfin

/-- **Erratum 4b (`main.tex:244–299`, Eqs. (20)–(26))**: under only `-1/2 < μ₁, μ₂`, at
`μ₁ = μ₂ = -3/8`, `ν = 0` (`l = -5/4`), `a = 1`, `b = 0`, `n = 1`, the polynomial operator
`radialQESCoulombPolyOp 1 0 (-5/4) 1` has zero real eigenvalues of degree `≤ 1`. -/
theorem erratum_qesCoulomb_n1_no_real_eigenvalues :
    let μ₁ : ℝ := -3 / 8; let μ₂ : ℝ := -3 / 8; let ν : ℝ := nuVal 0 0 0;
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    -1 / 2 < μ₁ ∧ -1 / 2 < μ₂ ∧ -3 / 2 < l ∧
      ∀ αk : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ 1 →
        radialQESCoulombPolyOp 1 0 l 1 q ≠ C αk * q := by
  intro μ₁ μ₂ ν l
  have hl_eq : l = -5 / 4 := by dsimp [l, ν, μ₁, μ₂]; rw [nuVal_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by rw [hl_eq]; norm_num, fun αk q hq0 hqdeg heq ↦ ?_⟩
  rw [hl_eq] at heq
  have hq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext k; rcases k with _ | _ | m
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 2)]
  have hq_smul : q = q.coeff 0 • (1 : ℝ[X]) + q.coeff 1 • X := by
    simpa [smul_eq_C_mul] using hq
  have hL : radialQESCoulombPolyOp 1 0 (-5 / 4) 1 q =
      C (q.coeff 0) * radialQESCoulombPolyOp 1 0 (-5 / 4) 1 1 +
      C (q.coeff 1) * radialQESCoulombPolyOp 1 0 (-5 / 4) 1 X := by
    conv_lhs => rw [hq_smul]; simp only [map_add, map_smul]
    simp only [smul_eq_C_mul]
  have h1 := radialQESCoulombPolyOp_monomial 1 0 (-5 / 4) 1 0
  have hX := radialQESCoulombPolyOp_monomial 1 0 (-5 / 4) 1 1
  simp only [pow_zero, Nat.cast_zero, zero_sub, mul_one, mul_neg, neg_mul, zero_mul,
    Nat.zero_sub, zero_add, pow_one, Nat.cast_one, sub_self] at h1 hX
  rw [show (1 - 1 : ℕ) = 0 from rfl, pow_zero, mul_one] at hX
  rw [hL, h1, hX, hq] at heq
  have c0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
  have c1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C_zero, coeff_C_succ, mul_zero, zero_mul,
    add_zero, zero_add] at c0 c1
  norm_num at c0 c1
  have hsq : (αk ^ 2 + 1) * q.coeff 1 = 0 := by linear_combination 2 * c0 - αk * c1
  have hq1 : q.coeff 1 = 0 := (mul_eq_zero.mp hsq).resolve_left (by nlinarith)
  have hq0' : q.coeff 0 = 0 := by rw [hq1, mul_zero] at c1; linarith
  exact hq0 (by rw [hq, hq0', hq1]; simp)

/-- **Erratum 4c (boundary `l = -1` at `μ₁ = μ₂ = -1/4`)**: at `l = -1`, `a = 1`, `b = 0`, `n = 1`,
every eigenvalue is `0` rather than two distinct couplings `α₀ > α₁`. -/
theorem erratum_qesCoulomb_n1_degenerate_boundary :
    let μ₁ : ℝ := -1 / 4; let μ₂ : ℝ := -1 / 4; let ν : ℝ := nuVal 0 0 0;
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    -1 / 2 < μ₁ ∧ -1 / 2 < μ₂ ∧ l = -1 ∧
      ∀ αk : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ 1 →
        radialQESCoulombPolyOp 1 0 l 1 q = C αk * q → αk = 0 := by
  intro μ₁ μ₂ ν l
  have hl_eq : l = -1 := by dsimp [l, ν, μ₁, μ₂]; rw [nuVal_apply]; norm_num
  refine ⟨by norm_num, by norm_num, hl_eq, fun αk q hq0 hqdeg heq ↦ ?_⟩
  rw [hl_eq] at heq
  have hq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext k; rcases k with _ | _ | m
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 2)]
  have hq_smul : q = q.coeff 0 • (1 : ℝ[X]) + q.coeff 1 • X := by
    simpa [smul_eq_C_mul] using hq
  have hL : radialQESCoulombPolyOp 1 0 (-1) 1 q =
      C (q.coeff 0) * radialQESCoulombPolyOp 1 0 (-1) 1 1 +
      C (q.coeff 1) * radialQESCoulombPolyOp 1 0 (-1) 1 X := by
    conv_lhs => rw [hq_smul]; simp only [map_add, map_smul]
    simp only [smul_eq_C_mul]
  have h1 := radialQESCoulombPolyOp_monomial 1 0 (-1) 1 0
  have hX := radialQESCoulombPolyOp_monomial 1 0 (-1) 1 1
  simp only [pow_zero, Nat.cast_zero, zero_sub, mul_one, mul_neg, neg_mul, zero_mul,
    Nat.zero_sub, zero_add, pow_one, Nat.cast_one, sub_self] at h1 hX
  rw [show (1 - 1 : ℕ) = 0 from rfl, pow_zero, mul_one] at hX
  rw [hL, h1, hX, hq] at heq
  have c0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
  have c1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) heq
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C_zero, coeff_C_succ, mul_zero, zero_mul,
    add_zero, zero_add] at c0 c1
  norm_num at c0 c1
  by_contra hα
  have hq0' : q.coeff 0 = 0 := c0.resolve_left hα
  rw [hq0'] at c1; norm_num at c1
  have hq1' : q.coeff 1 = 0 := c1.resolve_left hα
  exact hq0 (by rw [hq, hq0', hq1']; simp)

/-- **Erratum 5a (`main.tex:285–292`, Eqs. (24)–(25))**: pairing `α₀ = b + s` with the `+`
wavefunction `2a ρ + b + s` fails the full 2D `dunklHamiltonian2D` equation away from the
coordinate axes wherever `dunklAngularEigenfun ≠ 0`. -/
theorem erratum_eq25_eq26_sameSign_2d_mismatch {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ)
    (hreg : 0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hΦ : dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (polarAngle (x, y)) ≠ 0) :
    let ν := nuVal ε₁ ε₂ m;
    let ψ := polarSep (planarQESCoulombRadialAnsatz a b ν
      (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1))) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m);
    dunklHamiltonian2D μ₁ μ₂ (planarQESCoulombPotential a b μ₁ μ₂ ν
      (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1)) ψ (x, y) ≠
      planarQESCoulombEnergy a b μ₁ μ₂ ν 1 * ψ (x, y) := by
  intro ν ψ heq
  have hρ : 0 < polarRadius (x, y) := by
    rw [polarRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)
  have hsep := dunklHamiltonian2D_polarSep_dunklAngularEigenfun μ₁ μ₂
    (planarQESCoulombRadialPotential a b μ₁ μ₂ ν (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1))
    (planarQESCoulombRadialAnsatz a b ν (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)))
    hε₁ hε₂ m hx hy
    ((contDiffOn_planarQESCoulombRadialAnsatz a b ν _).contDiffAt (isOpen_Ioi.mem_nhds hρ))
  dsimp only at hsep
  rw [← planarQESCoulombPotential_def] at hsep
  have hp0 : (x, y) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
  dsimp only [ψ] at heq
  rw [hsep, polarSep_of_ne_zero _ _ hp0, ← mul_assoc] at heq
  exact planarQESCoulomb_n1_sameSign_mispaired ha b hreg hρ (mul_right_cancel₀ hΦ heq)

/-- **Erratum 5a existence**: for all valid standing parameters (`0 < a`, `-1/2 < μ₁, μ₂`,
`ε₁, ε₂ ∈ {0, 1}`, and `0 < 4ν + 2μ₁ + 2μ₂ + 1`), there exists a non-axis point `(x, y)` where
the literal same-sign Eq. (24)–(25) wavefunction is nonzero yet fails `dunklHamiltonian2D`. -/
theorem erratum_eq25_eq26_sameSign_2d_exists {a : ℝ} (ha : 0 < a) (b : ℝ) {μ₁ μ₂ : ℝ}
    (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂) {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1)
    (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) (hreg : 0 < 4 * nuVal ε₁ ε₂ m + 2 * μ₁ + 2 * μ₂ + 1) :
    let ν := nuVal ε₁ ε₂ m;
    let ψ := polarSep (planarQESCoulombRadialAnsatz a b ν
      (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1))) (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m);
    ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ ψ (x, y) ≠ 0 ∧
      dunklHamiltonian2D μ₁ μ₂ (planarQESCoulombPotential a b μ₁ μ₂ ν
        (planarQESCoulomb_n1_alpha a b μ₁ μ₂ ν 1)) ψ (x, y) ≠
        planarQESCoulombEnergy a b μ₁ μ₂ ν 1 * ψ (x, y) := by
  intro ν ψ
  obtain ⟨x, y, hx, hy, hΦ⟩ := angular_polar_point_exists μ₁ μ₂ hμ₁ hμ₂ ε₁ ε₂ m
  have hp0 : (x, y) ≠ 0 := fun h ↦ hx (congrArg Prod.fst h)
  have hρ : 0 < polarRadius (x, y) := by
    rw [polarRadius_apply]; exact Real.sqrt_pos.mpr (by positivity)
  have hrad_pos : 0 < planarQESCoulombRadialAnsatz a b ν
      (planarQESCoulomb_n1_poly a b μ₁ μ₂ ν (-1)) (polarRadius (x, y)) := by
    let s := Real.sqrt (b ^ 2 + 2 * a * (4 * ν + 2 * μ₁ + 2 * μ₂ + 1))
    have hlt : |b| < s := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
    have hbs : 0 < b + s := by linarith [(abs_lt.mp hlt).1]
    rw [planarQESCoulombRadialAnsatz_apply, planarQESCoulomb_n1_poly_apply]
    simp only [eval_add, eval_mul, eval_ofNat, eval_C, eval_X, neg_one_mul, sub_neg_eq_add]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hρ _)) (by nlinarith)
  refine ⟨x, y, hx, hy, ?_,
    erratum_eq25_eq26_sameSign_2d_mismatch ha b hε₁ hε₂ m hreg hx hy hΦ⟩
  dsimp only [ψ]
  rw [polarSep_of_ne_zero _ _ hp0]
  exact mul_ne_zero hrad_pos.ne' hΦ

/-- **Erratum 5b (`main.tex:251–258`, Eq. (21) variational ground-state refutation)**: for
`a > 0`, `l > -1`, `n ≥ 1`, and the QES eigenstates `(αseq, p)` ordered by `α₀ > α₁ > ⋯ > αₙ`,
`p 0` has `n ≥ 1` positive roots (NOT nodeless), AND the nodeless ground-state eigenfunction
`φₙ` of `Hₙ` gives a strictly lower Rayleigh quotient than `E^{(n)}_{a,b,l}` for `H₀`, proving
`E^{(n)}_{a,b,l}` is NOT the ground-state energy of `H^{(n)}_{a,b,l,0}`. -/
theorem erratum_qesCoulomb_k0_not_ground_state {a : ℝ} (ha : 0 < a) (b : ℝ) {l : ℝ}
    (hl : -1 < l) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (αseq : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictAnti αseq ∧
      posRootsCount (p 0) = n ∧
      posRootsCount (p (Fin.last n)) = 0 ∧
      0 < ∫ r in Ioi 0, (radialQESCoulombAnsatz a b l (p (Fin.last n)) r) ^ 2 ∧
      IntegrableOn (fun r ↦ radialQESCoulombAnsatz a b l (p (Fin.last n)) r *
        radialQESCoulombHam a b l (αseq 0)
          (radialQESCoulombAnsatz a b l (p (Fin.last n))) r) (Ioi 0) ∧
      ∫ r in Ioi 0, radialQESCoulombAnsatz a b l (p (Fin.last n)) r *
          radialQESCoulombHam a b l (αseq 0)
            (radialQESCoulombAnsatz a b l (p (Fin.last n))) r <
        radialQESCoulombEnergy a b l n *
          ∫ r in Ioi 0, (radialQESCoulombAnsatz a b l (p (Fin.last n)) r) ^ 2 := by
  obtain ⟨αseq, p, hα_anti, hp_monic, hp_eig, hp_nodal, hp_int, _⟩ :=
    exists_radialQESCoulomb_eigenstates ha b hl n
  let φ := radialQESCoulombAnsatz a b l (p (Fin.last n))
  have hlast_nod : posRootsCount (p (Fin.last n)) = 0 := by
    rw [hp_nodal (Fin.last n), Fin.val_last, Nat.sub_self]
  have hp0_eq : ∀ r > 0, φ r * radialQESCoulombHam a b l (αseq 0) φ r =
      radialQESCoulombEnergy a b l n * (φ r) ^ 2 -
        (αseq 0 - αseq (Fin.last n)) * ((φ r) ^ 2 / r) := fun r hr ↦ by
    have hdiff : radialQESCoulombHam a b l (αseq 0) φ r -
        radialQESCoulombHam a b l (αseq (Fin.last n)) φ r =
        -((αseq 0 - αseq (Fin.last n)) / r) * φ r := by
      rw [radialQESCoulombHam_apply, radialQESCoulombHam_apply,
        radialQESCoulombPotential_apply, radialQESCoulombPotential_apply]
      field_simp [hr.ne']; ring
    have he := hp_eig (Fin.last n) r hr
    dsimp only [φ] at he hdiff ⊢
    linear_combination φ r * (hdiff + he)
  have hint_sq : IntegrableOn (fun r ↦ (φ r) ^ 2) (Ioi 0) := hp_int (Fin.last n)
  have hint_div : IntegrableOn (fun r ↦ (φ r) ^ 2 / r) (Ioi 0) := by
    let P := (p (Fin.last n)) ^ 2
    have hbase : IntegrableOn (fun r : ℝ ↦
        ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * (r ^ (2 * l + 1 + (j : ℝ)) * Real.exp (-a * r ^ 2 - 2 * b * r)))
        (Ioi 0) :=
      integrable_finsetSum _ fun j _ ↦
        (integrableOn_Ioi_rpow_mul_exp_neg_quad (by linarith [Nat.cast_nonneg (α := ℝ) j])
          ha (2 * b)).const_mul _
    refine hbase.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    have hpow : (r ^ (l + 1)) ^ 2 / r = r ^ (2 * l + 1) := by
      rw [← Real.rpow_natCast (r ^ (l + 1)) 2, ← Real.rpow_mul hr.le]
      conv_lhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_sub hr]; congr 1; ring
    have hexp_eq : Real.exp ((2 : ℕ) * (-(1 / 2 : ℝ) * a * r ^ 2 - b * r)) =
        Real.exp (-a * r ^ 2 - 2 * b * r) := by
      congr 1; push_cast; ring
    have hdiv : (φ r) ^ 2 / r = r ^ (2 * l + 1) * Real.exp (-a * r ^ 2 - 2 * b * r) * P.eval r := by
      dsimp only [φ, P]; rw [radialQESCoulombAnsatz_apply]
      have hre : (Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) * r ^ (l + 1) *
            (p (Fin.last n)).eval r) ^ 2 / r =
          Real.exp (-(1 / 2 : ℝ) * a * r ^ 2 - b * r) ^ 2 * ((r ^ (l + 1)) ^ 2 / r) *
            ((p (Fin.last n)).eval r) ^ 2 := by ring
      rw [hre, hpow, ← Real.exp_nat_mul, hexp_eq, eval_pow]; ring
    rw [hdiv, P.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hr, Real.rpow_natCast]; ring
  have hint_diff : IntegrableOn (fun r ↦ radialQESCoulombEnergy a b l n * (φ r) ^ 2 -
      (αseq 0 - αseq (Fin.last n)) * ((φ r) ^ 2 / r)) (Ioi 0) :=
    (hint_sq.const_mul (radialQESCoulombEnergy a b l n)).sub
      (hint_div.const_mul (αseq 0 - αseq (Fin.last n)))
  have hint_ham : IntegrableOn
      (fun r ↦ φ r * radialQESCoulombHam a b l (αseq 0) φ r) (Ioi 0) :=
    hint_diff.congr_fun (fun r hr ↦ (hp0_eq r hr).symm) measurableSet_Ioi
  have hpos_int_of_pos1 {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0))
      (hg_cont : ContinuousOn g (Ioi 0)) (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r)
      (hg1 : 0 < g 1) : 0 < ∫ r in Ioi 0, g r := by
    have hcont : ContinuousAt g 1 := hg_cont.continuousAt (isOpen_Ioi.mem_nhds one_pos)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Ioi_mem_nhds (half_lt_self hg1)))
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (half_pos hδ0) (by norm_num)
    have hsub : Ioc (1 - ε) (1 + ε) ⊆ Ioi (0 : ℝ) := fun r hr ↦ by
      have hle : ε ≤ 1 / 2 := min_le_right _ _
      exact (by linarith [hr.1] : 0 < r)
    have h1 : 0 < ∫ _ in Ioc (1 - ε) (1 + ε), (g 1 / 2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
        show 1 + ε - (1 - ε) = 2 * ε by ring]
      positivity
    have h2 : ∫ _ in Ioc (1 - ε) (1 + ε), (g 1 / 2 : ℝ) ≤
        ∫ r in Ioc (1 - ε) (1 + ε), g r := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub)
        measurableSet_Ioc fun r hr ↦ ?_
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_lt]
        have hle : ε ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hr.1, hr.2]
      exact (hδ hdist).le
    have h3 : ∫ r in Ioc (1 - ε) (1 + ε), g r ≤ ∫ r in Ioi 0, g r :=
      setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)
        (Filter.Eventually.of_forall hsub)
    exact lt_of_lt_of_le h1 (h2.trans h3)
  have hφ_cont : ContinuousOn φ (Ioi 0) :=
    (contDiffOn_radialQESCoulombAnsatz a b l (p (Fin.last n))).continuousOn
  have hp_eval1 : (p (Fin.last n)).eval 1 ≠ 0 := fun h0 ↦ by
    have hmem : (1 : ℝ) ∈ posRootsFinset (p (Fin.last n)) :=
      mem_posRootsFinset_iff.mpr ⟨(hp_monic (Fin.last n)).1.ne_zero, one_pos, h0⟩
    rw [posRootsCount_def, Finset.card_eq_zero] at hlast_nod
    simp [hlast_nod] at hmem
  have hφ1_ne : φ 1 ≠ 0 := by
    dsimp only [φ]; rw [radialQESCoulombAnsatz_apply]
    exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos one_pos _).ne')
      hp_eval1
  have hpos_sq : 0 < ∫ r in Ioi 0, (φ r) ^ 2 :=
    hpos_int_of_pos1 hint_sq (hφ_cont.pow 2) (fun _ _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hφ1_ne)
  have hpos_div : 0 < ∫ r in Ioi 0, (φ r) ^ 2 / r :=
    hpos_int_of_pos1 hint_div
      ((hφ_cont.pow 2).div continuousOn_id fun r (hr : 0 < r) ↦ hr.ne')
      (fun r (hr : 0 < r) ↦ div_nonneg (sq_nonneg _) hr.le)
      (div_pos (sq_pos_of_ne_zero hφ1_ne) one_pos)
  have hα_gap : 0 < αseq 0 - αseq (Fin.last n) :=
    sub_pos.mpr (hα_anti (Fin.lt_def.mpr (by simpa using Nat.succ_le_iff.mp hn)))
  have hint_eq : (∫ r in Ioi 0, φ r * radialQESCoulombHam a b l (αseq 0) φ r) =
      radialQESCoulombEnergy a b l n * (∫ r in Ioi 0, (φ r) ^ 2) -
        (αseq 0 - αseq (Fin.last n)) * (∫ r in Ioi 0, (φ r) ^ 2 / r) := by
    calc (∫ r in Ioi 0, φ r * radialQESCoulombHam a b l (αseq 0) φ r)
        = ∫ r in Ioi 0, (radialQESCoulombEnergy a b l n * (φ r) ^ 2 -
            (αseq 0 - αseq (Fin.last n)) * ((φ r) ^ 2 / r)) :=
          setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hp0_eq r hr
      _ = (∫ r in Ioi 0, radialQESCoulombEnergy a b l n * (φ r) ^ 2) -
            (∫ r in Ioi 0, (αseq 0 - αseq (Fin.last n)) * ((φ r) ^ 2 / r)) :=
          integral_sub (hint_sq.const_mul _) (hint_div.const_mul _)
      _ = radialQESCoulombEnergy a b l n * (∫ r in Ioi 0, (φ r) ^ 2) -
            (αseq 0 - αseq (Fin.last n)) * (∫ r in Ioi 0, (φ r) ^ 2 / r) := by
          rw [integral_const_mul, integral_const_mul]
  refine ⟨αseq, p, hα_anti, ?_, hlast_nod, hpos_sq, hint_ham, ?_⟩
  · rw [hp_nodal 0]; simp
  · change (∫ r in Ioi 0, φ r * radialQESCoulombHam a b l (αseq 0) φ r) <
        radialQESCoulombEnergy a b l n * (∫ r in Ioi 0, (φ r) ^ 2)
    rw [hint_eq]
    linarith [mul_pos hα_gap hpos_div]

/-! ### Section 3: Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity check on non-degenerate parameters (`n = 2`, mixed parities
`ε₁ = 1, ε₂ = 0`, `m = 1`, fractional parameters `μ, μ₁, μ₂ ∉ ℤ`), witnessing 1D QES oscillator,
2D QES oscillator, and 2D QES Coulomb eigenstates together with nontrivial non-axis evaluation
points where `dunklAngularEigenfun ≠ 0`. -/
theorem intended_domain_nonvacuity :
    (∃ (E : Fin 3 → ℝ) (p : Fin 3 → ℝ[X]),
      StrictMono E ∧ (∀ k : Fin 3, (p k).Monic ∧ posRootsCount (p k) = k.1) ∧
      ∀ k : Fin 3, ∀ x : ℝ,
        lineDunklQESHam 1 (-1 / 2) (1 / 4) 2 (lineDunklQESAnsatz 1 (-1 / 2) 1 (p k)) x =
          E k * lineDunklQESAnsatz 1 (-1 / 2) 1 (p k) x) ∧
    (∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧
      dunklAngularEigenfun (1 / 3) (1 / 5) 1 0 1 (polarAngle (x, y)) ≠ 0) ∧
    (∃ (E : Fin 3 → ℝ) (p : Fin 3 → ℝ[X]),
      StrictMono E ∧ (∀ k : Fin 3, posRootsCount (p k) = k.1) ∧
      ∀ k : Fin 3, ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
        dunklHamiltonian2D (1 / 3) (1 / 5)
          (planarQESOscPotential (1 / 2) (3 / 4) (1 / 3) (1 / 5) (nuVal 1 0 1) 2)
          (polarSep (planarQESOscRadialAnsatz (1 / 2) (3 / 4) (nuVal 1 0 1) (p k))
            (dunklAngularEigenfun (1 / 3) (1 / 5) 1 0 1)) (x, y) =
          E k * polarSep (planarQESOscRadialAnsatz (1 / 2) (3 / 4) (nuVal 1 0 1) (p k))
            (dunklAngularEigenfun (1 / 3) (1 / 5) 1 0 1) (x, y)) ∧
    (∃ (αseq : Fin 3 → ℝ) (p : Fin 3 → ℝ[X]),
      StrictAnti αseq ∧ (∀ k : Fin 3, posRootsCount (p k) = 2 - k.1) ∧
      ∀ k : Fin 3, ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
        dunklHamiltonian2D (1 / 3) (1 / 5)
          (planarQESCoulombPotential (1 / 2) (-1 / 3) (1 / 3) (1 / 5) (nuVal 1 0 1) (αseq k))
          (polarSep (planarQESCoulombRadialAnsatz (1 / 2) (-1 / 3) (nuVal 1 0 1) (p k))
            (dunklAngularEigenfun (1 / 3) (1 / 5) 1 0 1)) (x, y) =
          planarQESCoulombEnergy (1 / 2) (-1 / 3) (1 / 3) (1 / 5) (nuVal 1 0 1) 2 *
            polarSep (planarQESCoulombRadialAnsatz (1 / 2) (-1 / 3) (nuVal 1 0 1) (p k))
              (dunklAngularEigenfun (1 / 3) (1 / 5) 1 0 1) (x, y)) := by
  obtain ⟨E1, p1, hE1, hp1_m, hp1_ham, _, hp1_nod, _, _, _, _, _⟩ :=
    exists_lineDunklQES_eigenstates (a := 1) one_pos (-1 / 2) (μ := 1 / 4) (by norm_num)
      (Or.inr rfl) 2
  obtain ⟨E2, p2, hE2, _, hp2_nod, _, hp2_ham, _, _, _, _⟩ :=
    exists_planarQESOsc_eigenstates (a := 1 / 2) (by norm_num) (3 / 4) (μ₁ := 1 / 3) (by norm_num)
      (μ₂ := 1 / 5) (by norm_num) (Or.inr rfl) (Or.inl rfl) 1 2
  have hreg : 0 < 4 * nuVal 1 0 1 + 2 * (1 / 3 : ℝ) + 2 * (1 / 5 : ℝ) + 1 := by
    rw [nuVal_apply]; norm_num
  obtain ⟨αseq, p3, hα3, _, _, hp3_ham, hp3_nod, _, _, _⟩ :=
    exists_planarQESCoulomb_eigenstates (a := 1 / 2) (by norm_num) (-1 / 3) (μ₁ := 1 / 3)
      (by norm_num) (μ₂ := 1 / 5) (by norm_num) (Or.inr rfl) (Or.inl rfl) 1 2 hreg
  refine ⟨⟨E1, p1, hE1, fun k ↦ ⟨(hp1_m k).1, hp1_nod k⟩, hp1_ham⟩,
    angular_polar_point_exists (1 / 3) (1 / 5) (by norm_num) (by norm_num) 1 0 1,
    ⟨E2, p2, hE2, hp2_nod, hp2_ham⟩,
    ⟨αseq, p3, hα3, hp3_nod, hp3_ham⟩⟩

end Papers.arxiv_2401_04586

end
end
