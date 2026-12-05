module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.PeriodicOrbitSymmetry
public import Papers.arxiv_2402_19181.PerturbationTerms

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Harmonic Melnikov Phase Shifts and Half-Period Power Parity

This module formalizes the second-harmonic time-shift identities for `h₂` and `h₃`, Proposition 2
(`\label{pro:P2A}` and `\label{pro:P2B}`) on both `ℝ` and `AddCircle T`, `π / 2`-shift zero
propagation, identical vanishing from zeros at `s` and `s + π / 4`, and the half-period parity of
the instantaneous tidal power components `(J, K)` (`arXiv:2402.19181`, Section 3.2 and
Appendix B.2).

## Main declarations

- **Harmonic shifts and Proposition 2**: `integral_z_mul_vel_two_eq_zero`,
  `hr4bpPerturbH2_add_time`,
  `hr4bpPerturbH3_add_time`, `melnikovIntegral_hr4bpPerturbH2_add_time`,
  `melnikovIntegral_hr4bpPerturbH3_add_time`, `melnikovIntegral_hr4bpPerturbH2_add_orbit`,
  `melnikovIntegral_hr4bpPerturbH3_add_orbit`, `cosTwoQuotient`, `sinTwoQuotient`,
  `melnikovQuotient_hr4bpPerturbH2_add_time`, `melnikovQuotient_hr4bpPerturbH3_add_time`,
  `melnikovQuotient_hr4bpPerturbH2_add_orbit`, `melnikovQuotient_hr4bpPerturbH3_add_orbit`,
  `melnikovIntegral_hr4bpPerturbH2_add_int_mul_pi_div_two_eq_zero`,
  `melnikovIntegral_hr4bpPerturbH3_add_int_mul_pi_div_two_eq_zero`,
  `melnikovIntegral_hr4bpPerturbH2_eq_zero_of_zero_and_add_pi_div_four`,
  `melnikovIntegral_hr4bpPerturbH3_eq_zero_of_zero_and_add_pi_div_four`.
- **Power decomposition and half-period parity**: `hr4bpMelnikovJ2`, `hr4bpMelnikovK2`,
  `hr4bpMelnikovJ3`, `hr4bpMelnikovK3`, `inner_hr4bpPerturbH2_vel`, `inner_hr4bpPerturbH3_vel`,
  `IsHalfPeriodSymmetric.hr4bpMelnikovJ2_eq_neg`, `IsHalfPeriodSymmetric.hr4bpMelnikovK2_eq`,
  `IsHalfPeriodSymmetric.hr4bpMelnikovJ3_eq_neg`, `IsHalfPeriodSymmetric.hr4bpMelnikovK3_eq`.

## Source correspondence

- `3_2_PHMF.tex`: Proposition 2 (`\label{pro:P2A}`, lines 23-45).
- `A2_2_A2S2.tex`: `\label{eqn:trigid}`, `\label{eqn:HP2h3rd}`.

## Formalization Notes

Intermediate display `\label{eqn:HP1h24}` (`A2_2_A2S2.tex`, lines 28-105) prints residual
`-sin(2 τ_s) z(α) kHat` instead of `(cos(2 τ_s) - sin(2 τ_s) - 1) z(α) kHat`
(`hr4bpPerturbH2_add_time`); both integrate to `0` by `integral_z_mul_vel_two_eq_zero`, so
Proposition 2 holds verbatim.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 1. Second-Harmonic Trigonometric Shifts and Phase-Shift Relations -/

private lemma inner_vec3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma hasDerivAt_coord_of_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : HasDerivAt γ w t) (i : Fin 3) :
    HasDerivAt (fun u ↦ γ u i) (w i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := γ t)).comp_hasDerivAt t hγ

private lemma periodic_vel_of_deriv {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar : ℝ}
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr : Function.Periodic r TStar) :
    Function.Periodic v TStar := fun t ↦ by
  have hshift : HasDerivAt (fun u ↦ r (u + TStar)) (v (t + TStar)) t := by
    have h := (hDeriv (t + TStar)).scomp t ((hasDerivAt_id' t).add_const TStar); rwa [one_smul] at h
  rw [show (fun u ↦ r (u + TStar)) = r from funext hr] at hshift; exact hshift.unique (hDeriv t)

/-- Along any `TStar`-periodic curve `rStar` with continuous derivative `vStar`, the integral of
`rStar (s + τ) 2 * vStar (s + τ) 2` over `[0, a * TStar]` vanishes. -/
theorem integral_z_mul_vel_two_eq_zero {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    {TStar : ℝ} (hr : Function.Periodic rStar TStar)
    (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t) (hvCont : Continuous vStar) (a : ℕ) (s : ℝ) :
    (∫ τ in (0 : ℝ)..((a : ℝ) * TStar), rStar (s + τ) 2 * vStar (s + τ) 2) = 0 := by
  have hrCont : Continuous rStar := Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt
  let F : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * rStar (s + τ) 2 ^ 2
  have hFD : ∀ τ ∈ Set.uIcc (0 : ℝ) ((a : ℝ) * TStar),
      HasDerivAt F (rStar (s + τ) 2 * vStar (s + τ) 2) τ := fun τ _ ↦ by
    have hz := ((hasDerivAt_coord_of_hasDerivAt (hDeriv (s + τ)) 2).comp τ
      ((hasDerivAt_id' τ).const_add s)).congr_deriv (by ring)
    exact (((hasDerivAt_pow 2 (rStar (s + τ) 2)).comp τ hz).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hCont : Continuous (fun τ ↦ rStar (s + τ) 2 * vStar (s + τ) 2) :=
    ((PiLp.continuous_apply 2 _ 2).comp (hrCont.comp (continuous_const.add continuous_id))).mul
      ((PiLp.continuous_apply 2 _ 2).comp (hvCont.comp (continuous_const.add continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFD (hCont.intervalIntegrable _ _)]
  simp only [F, add_zero, hr.nat_mul a s, sub_self]

private lemma secondHarmonic_add_time (u w : EuclideanSpace ℝ (Fin 3)) (c z α τs : ℝ) :
    let g := fun β ↦ Real.cos (2 * β) • u + Real.sin (2 * β) • w + c • !₂[(0 : ℝ), 0, z]
    g (α + τs) = Real.cos (2 * τs) • g α - Real.sin (2 * τs) • g (α - Real.pi / 4) +
      ((1 - Real.cos (2 * τs) + Real.sin (2 * τs)) * c) • !₂[(0 : ℝ), 0, z] := by
  intro g; dsimp only [g]
  rw [show 2 * (α + τs) = 2 * α + 2 * τs by ring, show 2 * (α - Real.pi / 4) =
      2 * α - Real.pi / 2 by ring, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i; fin_cases i <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;> ring

/-- Exact pointwise forcing-epoch shift identity for `hr4bpPerturbH2 μ X`. -/
theorem hr4bpPerturbH2_add_time (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α τs : ℝ) :
    hr4bpPerturbH2 μ X (α + τs) = Real.cos (2 * τs) • hr4bpPerturbH2 μ X α -
      Real.sin (2 * τs) • hr4bpPerturbH2 μ X (α - Real.pi / 4) +
        (Real.cos (2 * τs) - Real.sin (2 * τs) - 1) • !₂[0, 0, X.1 2] := by
  have hz : (!₂[(0 : ℝ), 0, -X.1 2] : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • !₂[0, 0, X.1 2] := by
    ext i; fin_cases i <;> simp
  rw [hr4bpPerturbH2_eq_harmonic μ X (α + τs), hr4bpPerturbH2_eq_harmonic μ X α,
    hr4bpPerturbH2_eq_harmonic μ X (α - Real.pi / 4), hz]
  exact (secondHarmonic_add_time _ _ (-1) (X.1 2) α τs).trans (by congr 2; ring)

/-- Exact pointwise forcing-epoch shift identity for `hr4bpPerturbH3 μ X`. -/
theorem hr4bpPerturbH3_add_time (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α τs : ℝ) :
    hr4bpPerturbH3 μ X (α + τs) = Real.cos (2 * τs) • hr4bpPerturbH3 μ X α -
      Real.sin (2 * τs) • hr4bpPerturbH3 μ X (α - Real.pi / 4) := by
  have hz : ∀ v : EuclideanSpace ℝ (Fin 3), v = v + (0 : ℝ) • !₂[(0 : ℝ), 0, X.1 2] := by simp
  rw [hr4bpPerturbH3_eq_harmonic μ X (α + τs), hr4bpPerturbH3_eq_harmonic μ X α,
    hr4bpPerturbH3_eq_harmonic μ X (α - Real.pi / 4), hz (Real.cos (2 * (α + τs)) • _ + _),
    hz (Real.cos (2 * α) • _ + _), hz (Real.cos (2 * (α - Real.pi / 4)) • _ + _)]
  refine (secondHarmonic_add_time _ _ 0 (X.1 2) α τs).trans ?_; simp

private lemma melnikovIntegral_secondHarmonic_add_time
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ} (c : ℝ → ℝ)
    (hgShift : ∀ X α τs, g X (α + τs) = Real.cos (2 * τs) • g X α -
      Real.sin (2 * τs) • g X (α - Real.pi / 4) + c τs • !₂[(0 : ℝ), 0, X.1 2])
    (hgCont : ∀ τ₀', Continuous (fun τ ↦ g (rStar (s + τ), vStar (s + τ)) (τ₀' + τ)))
    (hr : Function.Periodic rStar TStar) (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
    (hvCont : Continuous vStar) (a : ℕ) (τ₀ τs : ℝ) :
    melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s (τ₀ + τs) =
      Real.cos (2 * τs) * melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s τ₀ -
        Real.sin (2 * τs) *
          melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s (τ₀ - Real.pi / 4) := by
  have hrCont : Continuous rStar := Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt
  have hvS : Continuous (fun τ ↦ vStar (s + τ)) := hvCont.comp (continuous_const.add continuous_id)
  have hp (τ₀' : ℝ) : IntervalIntegrable
      (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀' + τ)) (vStar (s + τ)))
      MeasureTheory.volume 0 ((a : ℝ) * TStar) := ((hgCont τ₀').inner hvS).intervalIntegrable _ _
  have hzInt : IntervalIntegrable (fun τ ↦ rStar (s + τ) 2 * vStar (s + τ) 2)
      MeasureTheory.volume 0 ((a : ℝ) * TStar) :=
    (((PiLp.continuous_apply 2 _ 2).comp (hrCont.comp (continuous_const.add continuous_id))).mul
      ((PiLp.continuous_apply 2 _ 2).comp hvS)).intervalIntegrable _ _
  have hPt (τ : ℝ) : inner ℝ (g (rStar (s + τ), vStar (s + τ)) ((τ₀ + τs) + τ)) (vStar (s + τ)) =
      Real.cos (2 * τs) * inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)) -
        Real.sin (2 * τs) * inner ℝ (g (rStar (s + τ), vStar (s + τ)) ((τ₀ - Real.pi / 4) + τ))
          (vStar (s + τ)) + c τs * (rStar (s + τ) 2 * vStar (s + τ) 2) := by
    rw [show (τ₀ + τs) + τ = (τ₀ + τ) + τs by ring, hgShift, show (τ₀ + τ) - Real.pi / 4 =
      (τ₀ - Real.pi / 4) + τ by ring, inner_add_left, inner_sub_left, inner_smul_left,
      inner_smul_left, inner_smul_left, show inner ℝ (!₂[(0 : ℝ), 0, rStar (s + τ) 2] :
        EuclideanSpace ℝ (Fin 3)) (vStar (s + τ)) = rStar (s + τ) 2 * vStar (s + τ) 2 by
      rw [inner_vec3_eq]; simp, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real]
  rw [melnikovIntegral_def, intervalIntegral.integral_congr fun τ _ ↦ hPt τ,
    intervalIntegral.integral_add (((hp τ₀).const_mul _).sub ((hp _).const_mul _))
      (hzInt.const_mul _),
    intervalIntegral.integral_sub ((hp τ₀).const_mul _) ((hp _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,
    integral_z_mul_vel_two_eq_zero hr hDeriv hvCont a s, mul_zero, add_zero, melnikovIntegral_def]

private lemma melnikovIntegral_secondHarmonic_add_orbit
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar T s : ℝ} {a b : ℕ}
    (hgPer : ∀ X, Function.Periodic (g X) Real.pi)
    (hAddTime : ∀ τ₀' τs', melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s (τ₀' + τs') =
      Real.cos (2 * τs') * melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s τ₀' -
        Real.sin (2 * τs') *
          melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s (τ₀' - Real.pi / 4))
    (hr : Function.Periodic rStar TStar) (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Real.pi = T) (τ₀ τs : ℝ) :
    melnikovIntegral g rStar vStar T (s + τs) τ₀ =
      Real.cos (2 * τs) * melnikovIntegral g rStar vStar T s τ₀ +
        Real.sin (2 * τs) * melnikovIntegral g rStar vStar T (s + Real.pi / 4) τ₀ := by
  have hv := periodic_vel_of_deriv hDeriv hr
  rw [melnikovIntegral_shift_orbit hr hv hgPer ha hb s τ₀ τs, show τ₀ - τs = τ₀ + (-τs) by ring,
    ← ha, hAddTime τ₀ (-τs), ha, ← melnikovIntegral_shift_orbit hr hv hgPer ha hb s τ₀
      (Real.pi / 4), show 2 * (-τs) = -(2 * τs) by ring, Real.cos_neg, Real.sin_neg]; ring

section HasDerivAtShifts
variable {μ TStar : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
  (hr : Function.Periodic rStar TStar) (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
  (hvCont : Continuous vStar) (h1 : ∀ t, cr3bpPrimaryVec1 μ (rStar t) ≠ 0)
  (h2 : ∀ t, cr3bpPrimaryVec2 μ (rStar t) ≠ 0)
include hr hDeriv hvCont h1 h2

/-- Forcing-epoch shift formula for `melnikovIntegral (hr4bpPerturbH2 μ)` on `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_add_time_of_hasDerivAt (a : ℕ) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s (τ₀ + τs) =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ -
        Real.sin (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s
          (τ₀ - Real.pi / 4) :=
  melnikovIntegral_secondHarmonic_add_time (fun u ↦ Real.cos (2 * u) - Real.sin (2 * u) - 1)
    (hr4bpPerturbH2_add_time μ) (continuous_hr4bpPerturbH2_along vStar
      (Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt) h1 h2 s)
    hr hDeriv hvCont a τ₀ τs
/-- Forcing-epoch shift formula for `melnikovIntegral (hr4bpPerturbH3 μ)` on `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_add_time_of_hasDerivAt (a : ℕ) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s (τ₀ + τs) =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ -
        Real.sin (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s
          (τ₀ - Real.pi / 4) :=
  melnikovIntegral_secondHarmonic_add_time (fun _ ↦ 0)
    (fun X α u ↦ by rw [hr4bpPerturbH3_add_time, zero_smul, add_zero])
    (continuous_hr4bpPerturbH3_along vStar
      (Differentiable.continuous fun t ↦ (hDeriv t).differentiableAt) h1 h2 s)
    hr hDeriv hvCont a τ₀ τs
/-- Orbit-phase shift formula for `melnikovIntegral (hr4bpPerturbH2 μ)` on periodic `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_add_orbit_of_hasDerivAt {T : ℝ} {a b : ℕ}
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Real.pi = T) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + τs) τ₀ =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T s τ₀ +
        Real.sin (2 * τs) *
          melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + Real.pi / 4) τ₀ :=
  melnikovIntegral_secondHarmonic_add_orbit (hr4bpPerturbH2_periodic μ)
    (melnikovIntegral_hr4bpPerturbH2_add_time_of_hasDerivAt hr hDeriv hvCont h1 h2 a s)
    hr hDeriv ha hb τ₀ τs
/-- Orbit-phase shift formula for `melnikovIntegral (hr4bpPerturbH3 μ)` on periodic `C¹` orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_add_orbit_of_hasDerivAt {T : ℝ} {a b : ℕ}
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Real.pi = T) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + τs) τ₀ =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s τ₀ +
        Real.sin (2 * τs) *
          melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + Real.pi / 4) τ₀ :=
  melnikovIntegral_secondHarmonic_add_orbit (hr4bpPerturbH3_periodic μ)
    (melnikovIntegral_hr4bpPerturbH3_add_time_of_hasDerivAt hr hDeriv hvCont h1 h2 a s)
    hr hDeriv ha hb τ₀ τs
end HasDerivAtShifts

/-- Canonical lift of `x ↦ cos (2 * x)` to `AddCircle T` when `T = b * π`. -/
def cosTwoQuotient {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) : AddCircle T → ℝ :=
  Function.Periodic.lift (f := fun x ↦ Real.cos (2 * x)) (hb ▸ Function.Periodic.nat_mul
    (fun x ↦ by rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]) b)
lemma cosTwoQuotient_def {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) :
    cosTwoQuotient hb = Function.Periodic.lift (f := fun x ↦ Real.cos (2 * x)) (hb ▸
      Function.Periodic.nat_mul (fun x ↦ by
        rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.cos_add_two_pi]) b) := by rfl
@[simp] theorem cosTwoQuotient_mk {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) (x : ℝ) :
    cosTwoQuotient hb (x : AddCircle T) = Real.cos (2 * x) := by rfl

/-- Canonical lift of `x ↦ sin (2 * x)` to `AddCircle T` when `T = b * π`. -/
def sinTwoQuotient {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) : AddCircle T → ℝ :=
  Function.Periodic.lift (f := fun x ↦ Real.sin (2 * x)) (hb ▸ Function.Periodic.nat_mul
    (fun x ↦ by rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.sin_add_two_pi]) b)
lemma sinTwoQuotient_def {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) :
    sinTwoQuotient hb = Function.Periodic.lift (f := fun x ↦ Real.sin (2 * x)) (hb ▸
      Function.Periodic.nat_mul (fun x ↦ by
        rw [show 2 * (x + Real.pi) = 2 * x + 2 * Real.pi by ring, Real.sin_add_two_pi]) b) := by rfl
@[simp] theorem sinTwoQuotient_mk {T : ℝ} {b : ℕ} (hb : (b : ℝ) * Real.pi = T) (x : ℝ) :
    sinTwoQuotient hb (x : AddCircle T) = Real.sin (2 * x) := by rfl

private lemma melnikovQuotient_secondHarmonic_shifts
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Real.pi) (ha : (a : ℝ) * TStar = T)
    (hb : (b : ℝ) * Real.pi = T)
    (hTime : ∀ s₀ t₀ ts : ℝ, melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s₀ (t₀ + ts) =
      Real.cos (2 * ts) * melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s₀ t₀ -
        Real.sin (2 * ts) * melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s₀ (t₀ - Real.pi / 4))
    (hOrb : ∀ s₀ t₀ ts : ℝ, melnikovIntegral g rStar vStar T (s₀ + ts) t₀ =
      Real.cos (2 * ts) * melnikovIntegral g rStar vStar T s₀ t₀ +
        Real.sin (2 * ts) * melnikovIntegral g rStar vStar T (s₀ + Real.pi / 4) t₀)
    (s τ₀ τs : AddCircle T) :
    (melnikovQuotient hr hv hg ha hb s (τ₀ + τs) =
      cosTwoQuotient hb τs * melnikovQuotient hr hv hg ha hb s τ₀ - sinTwoQuotient hb τs *
        melnikovQuotient hr hv hg ha hb s (τ₀ - ((Real.pi / 4 : ℝ) : AddCircle T))) ∧
    (melnikovQuotient hr hv hg ha hb (s + τs) τ₀ =
      cosTwoQuotient hb τs * melnikovQuotient hr hv hg ha hb s τ₀ + sinTwoQuotient hb τs *
        melnikovQuotient hr hv hg ha hb (s + ((Real.pi / 4 : ℝ) : AddCircle T)) τ₀) := by
  induction s using QuotientAddGroup.induction_on with | H s₀ =>
  induction τ₀ using QuotientAddGroup.induction_on with | H t₀ =>
  induction τs using QuotientAddGroup.induction_on with | H ts =>
    exact ⟨by rw [← AddCircle.coe_add, ← AddCircle.coe_sub, melnikovQuotient_mk,
        melnikovQuotient_mk, melnikovQuotient_mk, cosTwoQuotient_mk, sinTwoQuotient_mk, ← ha]
              exact hTime s₀ t₀ ts,
      by rw [← AddCircle.coe_add, ← AddCircle.coe_add, melnikovQuotient_mk, melnikovQuotient_mk,
        melnikovQuotient_mk, cosTwoQuotient_mk, sinTwoQuotient_mk]; exact hOrb s₀ t₀ ts⟩

private lemma melnikovIntegral_secondHarmonic_zeros
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar T s τ₀ : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Real.pi)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Real.pi = T)
    (hOrb : ∀ u : ℝ, melnikovIntegral g rStar vStar T (s + u) τ₀ =
      Real.cos (2 * u) * melnikovIntegral g rStar vStar T s τ₀ +
        Real.sin (2 * u) * melnikovIntegral g rStar vStar T (s + Real.pi / 4) τ₀)
    (hZ : melnikovIntegral g rStar vStar T s τ₀ = 0) :
    (∀ k : ℤ, melnikovIntegral g rStar vStar T (s + (k : ℝ) * (Real.pi / 2)) τ₀ = 0) ∧
    (melnikovIntegral g rStar vStar T (s + Real.pi / 4) τ₀ = 0 →
      ∀ s' τ₀', melnikovIntegral g rStar vStar T s' τ₀' = 0) :=
  ⟨fun k ↦ by rw [hOrb _, hZ, mul_zero, zero_add, show 2 * ((k : ℝ) * (Real.pi / 2)) =
      (k : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, zero_mul],
    fun hZS s' τ₀' ↦ by
      rw [show τ₀' = τ₀ - (τ₀ - τ₀') by ring, ← melnikovIntegral_shift_orbit hr hv hg ha hb s' τ₀ _,
        show s' + (τ₀ - τ₀') = s + (s' + (τ₀ - τ₀') - s) by ring, hOrb _, hZ, hZS]; ring⟩

section Cr3bpTimeShift
variable {μ TStar : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
  (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar TStar)
include hsol hr

/-- Forcing-epoch shift formula for `melnikovIntegral (hr4bpPerturbH2 μ)` on CR3BP orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_add_time (a : ℕ) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s (τ₀ + τs) =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ -
        Real.sin (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s
          (τ₀ - Real.pi / 4) :=
  melnikovIntegral_hr4bpPerturbH2_add_time_of_hasDerivAt hr hsol.hasDerivAt_pos
    hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero a s τ₀ τs
/-- Forcing-epoch shift formula for `melnikovIntegral (hr4bpPerturbH3 μ)` on CR3BP orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_add_time (a : ℕ) (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s (τ₀ + τs) =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ -
        Real.sin (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar ((a : ℝ) * TStar) s
          (τ₀ - Real.pi / 4) :=
  melnikovIntegral_hr4bpPerturbH3_add_time_of_hasDerivAt hr hsol.hasDerivAt_pos
    hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero a s τ₀ τs
end Cr3bpTimeShift

section Cr3bpOrbitResonance
variable {μ TStar T : ℝ} {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℕ}
  (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar TStar)
  (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Real.pi = T)
include hsol hr ha hb

/-- Orbit-phase shift formula for `melnikovIntegral (hr4bpPerturbH2 μ)` on CR3BP periodic orbits. -/
theorem melnikovIntegral_hr4bpPerturbH2_add_orbit (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + τs) τ₀ =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T s τ₀ +
        Real.sin (2 * τs) *
          melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + Real.pi / 4) τ₀ :=
  melnikovIntegral_hr4bpPerturbH2_add_orbit_of_hasDerivAt hr hsol.hasDerivAt_pos
    hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero ha hb s τ₀ τs
/-- Orbit-phase shift formula for `melnikovIntegral (hr4bpPerturbH3 μ)` on CR3BP periodic orbits. -/
theorem melnikovIntegral_hr4bpPerturbH3_add_orbit (s τ₀ τs : ℝ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + τs) τ₀ =
      Real.cos (2 * τs) * melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s τ₀ +
        Real.sin (2 * τs) *
          melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + Real.pi / 4) τ₀ :=
  melnikovIntegral_hr4bpPerturbH3_add_orbit_of_hasDerivAt hr hsol.hasDerivAt_pos
    hsol.continuous_vel hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero ha hb s τ₀ τs
/-- Forcing-epoch decomposition of `melnikovQuotient` for `hr4bpPerturbH2 μ` on `AddCircle T`. -/
theorem melnikovQuotient_hr4bpPerturbH2_add_time (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb s (τ₀ + τs) =
      cosTwoQuotient hb τs *
          melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb s τ₀ -
        sinTwoQuotient hb τs * melnikovQuotient hr (hsol.periodic_vel hr)
          (hr4bpPerturbH2_periodic μ) ha hb s (τ₀ - ((Real.pi / 4 : ℝ) : AddCircle T)) :=
  (melnikovQuotient_secondHarmonic_shifts hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ)
    ha hb (melnikovIntegral_hr4bpPerturbH2_add_time hsol hr a)
    (melnikovIntegral_hr4bpPerturbH2_add_orbit hsol hr ha hb) s τ₀ τs).1
/-- Forcing-epoch decomposition of `melnikovQuotient` for `hr4bpPerturbH3 μ` on `AddCircle T`. -/
theorem melnikovQuotient_hr4bpPerturbH3_add_time (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb s (τ₀ + τs) =
      cosTwoQuotient hb τs *
          melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb s τ₀ -
        sinTwoQuotient hb τs * melnikovQuotient hr (hsol.periodic_vel hr)
          (hr4bpPerturbH3_periodic μ) ha hb s (τ₀ - ((Real.pi / 4 : ℝ) : AddCircle T)) :=
  (melnikovQuotient_secondHarmonic_shifts hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ)
    ha hb (melnikovIntegral_hr4bpPerturbH3_add_time hsol hr a)
    (melnikovIntegral_hr4bpPerturbH3_add_orbit hsol hr ha hb) s τ₀ τs).1
/-- Orbit-phase decomposition of `melnikovQuotient` for `hr4bpPerturbH2 μ` on `AddCircle T`. -/
theorem melnikovQuotient_hr4bpPerturbH2_add_orbit (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb (s + τs) τ₀ =
      cosTwoQuotient hb τs *
          melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb s τ₀ +
        sinTwoQuotient hb τs * melnikovQuotient hr (hsol.periodic_vel hr)
          (hr4bpPerturbH2_periodic μ) ha hb (s + ((Real.pi / 4 : ℝ) : AddCircle T)) τ₀ :=
  (melnikovQuotient_secondHarmonic_shifts hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ)
    ha hb (melnikovIntegral_hr4bpPerturbH2_add_time hsol hr a)
    (melnikovIntegral_hr4bpPerturbH2_add_orbit hsol hr ha hb) s τ₀ τs).2
/-- Orbit-phase decomposition of `melnikovQuotient` for `hr4bpPerturbH3 μ` on `AddCircle T`. -/
theorem melnikovQuotient_hr4bpPerturbH3_add_orbit (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb (s + τs) τ₀ =
      cosTwoQuotient hb τs *
          melnikovQuotient hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb s τ₀ +
        sinTwoQuotient hb τs * melnikovQuotient hr (hsol.periodic_vel hr)
          (hr4bpPerturbH3_periodic μ) ha hb (s + ((Real.pi / 4 : ℝ) : AddCircle T)) τ₀ :=
  (melnikovQuotient_secondHarmonic_shifts hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ)
    ha hb (melnikovIntegral_hr4bpPerturbH3_add_time hsol hr a)
    (melnikovIntegral_hr4bpPerturbH3_add_orbit hsol hr ha hb) s τ₀ τs).2
/-- Quarter-forcing-period zero propagation `M(s + k * (π / 2), τ₀) = 0` for `hr4bpPerturbH2 μ`. -/
theorem melnikovIntegral_hr4bpPerturbH2_add_int_mul_pi_div_two_eq_zero {s τ₀ : ℝ}
    (hZero : melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T s τ₀ = 0) (k : ℤ) :
    melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + (k : ℝ) * (Real.pi / 2)) τ₀ = 0 :=
  (melnikovIntegral_secondHarmonic_zeros hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb
    (melnikovIntegral_hr4bpPerturbH2_add_orbit hsol hr ha hb s τ₀) hZero).1 k
/-- Quarter-forcing-period zero propagation `M(s + k * (π / 2), τ₀) = 0` for `hr4bpPerturbH3 μ`. -/
theorem melnikovIntegral_hr4bpPerturbH3_add_int_mul_pi_div_two_eq_zero {s τ₀ : ℝ}
    (hZero : melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s τ₀ = 0) (k : ℤ) :
    melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + (k : ℝ) * (Real.pi / 2)) τ₀ = 0 :=
  (melnikovIntegral_secondHarmonic_zeros hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb
    (melnikovIntegral_hr4bpPerturbH3_add_orbit hsol hr ha hb s τ₀) hZero).1 k
/-- Identical vanishing criterion for `hr4bpPerturbH2 μ` from zeros at `s` and `s + π / 4`. -/
theorem melnikovIntegral_hr4bpPerturbH2_eq_zero_of_zero_and_add_pi_div_four {s τ₀ : ℝ}
    (hZero : melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T s τ₀ = 0)
    (hZeroShift : melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T (s + Real.pi / 4) τ₀ = 0)
    (s' τ₀' : ℝ) : melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar T s' τ₀' = 0 :=
  (melnikovIntegral_secondHarmonic_zeros hr (hsol.periodic_vel hr) (hr4bpPerturbH2_periodic μ) ha hb
    (melnikovIntegral_hr4bpPerturbH2_add_orbit hsol hr ha hb s τ₀) hZero).2 hZeroShift s' τ₀'
/-- Identical vanishing criterion for `hr4bpPerturbH3 μ` from zeros at `s` and `s + π / 4`. -/
theorem melnikovIntegral_hr4bpPerturbH3_eq_zero_of_zero_and_add_pi_div_four {s τ₀ : ℝ}
    (hZero : melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s τ₀ = 0)
    (hZeroShift : melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T (s + Real.pi / 4) τ₀ = 0)
    (s' τ₀' : ℝ) : melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s' τ₀' = 0 :=
  (melnikovIntegral_secondHarmonic_zeros hr (hsol.periodic_vel hr) (hr4bpPerturbH3_periodic μ) ha hb
    (melnikovIntegral_hr4bpPerturbH3_add_orbit hsol hr ha hb s τ₀) hZero).2 hZeroShift s' τ₀'
end Cr3bpOrbitResonance

/-! ### 2. Instantaneous Power Decomposition (`J, K`) and Half-Period Parity -/

/-- Cosine harmonic power coefficient $J_2(\mu, \bm{X})$ of $\bm{h}_2(\bm{X}, \alpha)$. -/
def hr4bpMelnikovJ2 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 / 2 : ℝ) * (X.1 0 * X.2 0 - X.1 1 * X.2 1) - (1 - μ) * μ * (-hr4bpMatrixEntryA μ X.1 * X.2 0 +
    (X.1 1 * X.2 1 + X.1 2 * X.2 2) * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) +
      hr4bpMatrixEntryE μ X.1))
lemma hr4bpMelnikovJ2_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpMelnikovJ2 μ X = (3 / 2 : ℝ) * (X.1 0 * X.2 0 - X.1 1 * X.2 1) - (1 - μ) * μ *
      (-hr4bpMatrixEntryA μ X.1 * X.2 0 + (X.1 1 * X.2 1 + X.1 2 * X.2 2) *
        (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1)) := by rfl

/-- Sine harmonic power coefficient $K_2(\mu, \bm{X})$ of $\bm{h}_2(\bm{X}, \alpha)$. -/
def hr4bpMelnikovK2 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (3 / 2 : ℝ) * (-X.1 1 * X.2 0 - X.1 0 * X.2 1) + (11 / 8 : ℝ) * (1 - μ) * μ *
    (X.1 1 * X.2 0 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1) -
      hr4bpMatrixEntryB μ X.1 * X.2 1 + hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2 * X.2 2)
lemma hr4bpMelnikovK2_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpMelnikovK2 μ X = (3 / 2 : ℝ) * (-X.1 1 * X.2 0 - X.1 0 * X.2 1) + (11 / 8 : ℝ) * (1 - μ) *
      μ * (X.1 1 * X.2 0 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1) -
        hr4bpMatrixEntryB μ X.1 * X.2 1 + hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2 * X.2 2) := by rfl

/-- Cosine harmonic power coefficient $J_3(\mu, \bm{X})$ of $\bm{h}_3(\bm{X}, \alpha)$. -/
def hr4bpMelnikovJ3 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(38 / 12 : ℝ) * (1 - μ) * μ * (-hr4bpMatrixEntryA μ X.1 * X.2 0 +
    (X.1 1 * X.2 1 + X.1 2 * X.2 2) * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) +
      hr4bpMatrixEntryE μ X.1))
lemma hr4bpMelnikovJ3_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpMelnikovJ3 μ X = -(38 / 12 : ℝ) * (1 - μ) * μ * (-hr4bpMatrixEntryA μ X.1 * X.2 0 +
      (X.1 1 * X.2 1 + X.1 2 * X.2 2) * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) +
        hr4bpMatrixEntryE μ X.1)) := by rfl

/-- Sine harmonic power coefficient $K_3(\mu, \bm{X})$ of $\bm{h}_3(\bm{X}, \alpha)$. -/
def hr4bpMelnikovK3 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (59 / 12 : ℝ) * (1 - μ) * μ *
    (X.1 1 * X.2 0 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1) -
      hr4bpMatrixEntryB μ X.1 * X.2 1 + hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2 * X.2 2)
lemma hr4bpMelnikovK3_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpMelnikovK3 μ X = (59 / 12 : ℝ) * (1 - μ) * μ * (X.1 1 * X.2 0 *
      (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1) -
        hr4bpMatrixEntryB μ X.1 * X.2 1 + hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2 * X.2 2) := by rfl

/-- Harmonic expansion of the instantaneous perturbation power `⟪hr4bpPerturbH2 μ X α, X.2⟫`. -/
theorem inner_hr4bpPerturbH2_vel (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    inner ℝ (hr4bpPerturbH2 μ X α) X.2 = hr4bpMelnikovJ2 μ X * Real.cos (2 * α) +
      hr4bpMelnikovK2 μ X * Real.sin (2 * α) - X.1 2 * X.2 2 := by
  rw [inner_vec3_eq, hr4bpPerturbH2_eq_harmonic, hr4bpMelnikovJ2_def, hr4bpMelnikovK2_def]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; ring
/-- Harmonic expansion of the instantaneous perturbation power `⟪hr4bpPerturbH3 μ X α, X.2⟫`. -/
theorem inner_hr4bpPerturbH3_vel (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    inner ℝ (hr4bpPerturbH3 μ X α) X.2 =
      hr4bpMelnikovJ3 μ X * Real.cos (2 * α) + hr4bpMelnikovK3 μ X * Real.sin (2 * α) := by
  rw [inner_vec3_eq, hr4bpPerturbH3_eq_harmonic, hr4bpMelnikovJ3_def, hr4bpMelnikovK3_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul]; ring

section HalfPeriodParity
variable {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ}
  (hSym : IsHalfPeriodSymmetric rStar vStar TStar s) (hT : 0 ≤ TStar)
  (hDeriv : ∀ t, HasDerivAt rStar (vStar t) t)
include hSym hT hDeriv

/-- Half-period reflection invariance of `hr4bpKappa μ k` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpKappa_eq (μ : ℝ) (k : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpKappa μ k (rStar (s + TStar - τ)) = hr4bpKappa μ k (rStar (s + τ)) := by
  rw [hr4bpKappa_def, hr4bpKappa_def, hSym.norm_cr3bpPrimaryVec1_eq hT hDeriv μ hτ,
    hSym.norm_cr3bpPrimaryVec2_eq hT hDeriv μ hτ]
/-- Half-period reflection invariance of `hr4bpMatrixEntryA` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMatrixEntryA_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMatrixEntryA μ (rStar (s + TStar - τ)) = hr4bpMatrixEntryA μ (rStar (s + τ)) := by
  rw [hr4bpMatrixEntryA_def, hr4bpMatrixEntryA_def, hSym.pos_zero hτ, hSym.hr4bpKappa_eq hT hDeriv
    μ 3 hτ, hSym.hr4bpKappa_eq hT hDeriv μ 5 hτ, hSym.norm_cr3bpPrimaryVec2_eq hT hDeriv μ hτ]
/-- Half-period reflection invariance of `hr4bpMatrixEntryB` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMatrixEntryB_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMatrixEntryB μ (rStar (s + TStar - τ)) = hr4bpMatrixEntryB μ (rStar (s + τ)) := by
  rw [hr4bpMatrixEntryB_def, hr4bpMatrixEntryB_def, hSym.pos_one hτ,
    hSym.hr4bpKappa_eq hT hDeriv μ 3 hτ, hSym.hr4bpKappa_eq hT hDeriv μ 5 hτ]; ring
/-- Half-period reflection invariance of `hr4bpMatrixEntryC` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMatrixEntryC_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMatrixEntryC μ (rStar (s + TStar - τ)) = hr4bpMatrixEntryC μ (rStar (s + τ)) := by
  rw [hr4bpMatrixEntryC_def, hr4bpMatrixEntryC_def, hSym.z_sq_eq hT hDeriv hτ,
    hSym.hr4bpKappa_eq hT hDeriv μ 3 hτ, hSym.hr4bpKappa_eq hT hDeriv μ 5 hτ]
/-- Half-period reflection invariance of `hr4bpMatrixEntryD` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMatrixEntryD_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMatrixEntryD μ (rStar (s + TStar - τ)) = hr4bpMatrixEntryD μ (rStar (s + τ)) := by
  rw [hr4bpMatrixEntryD_def, hr4bpMatrixEntryD_def, hSym.hr4bpKappa_eq hT hDeriv μ 5 hτ]
/-- Half-period reflection invariance of `hr4bpMatrixEntryE` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMatrixEntryE_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMatrixEntryE μ (rStar (s + TStar - τ)) = hr4bpMatrixEntryE μ (rStar (s + τ)) := by
  rw [hr4bpMatrixEntryE_def, hr4bpMatrixEntryE_def, hSym.norm_cr3bpPrimaryVec2_eq hT hDeriv μ hτ]
/-- Odd half-period reflection parity of `hr4bpMelnikovJ2` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMelnikovJ2_eq_neg (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMelnikovJ2 μ (rStar (s + TStar - τ), vStar (s + TStar - τ)) =
      -hr4bpMelnikovJ2 μ (rStar (s + τ), vStar (s + τ)) := by
  rw [hr4bpMelnikovJ2_def, hr4bpMelnikovJ2_def]; simp only [hSym.pos_zero hτ, hSym.vel_zero hτ,
    hSym.pos_one hτ, hSym.vel_one hτ, hSym.pos_mul_vel_two hτ, hSym.hr4bpMatrixEntryA_eq hT hDeriv
      μ hτ, hSym.hr4bpMatrixEntryD_eq hT hDeriv μ hτ, hSym.hr4bpMatrixEntryE_eq hT hDeriv μ hτ]
  ring
/-- Even half-period reflection parity of `hr4bpMelnikovK2` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMelnikovK2_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMelnikovK2 μ (rStar (s + TStar - τ), vStar (s + TStar - τ)) =
      hr4bpMelnikovK2 μ (rStar (s + τ), vStar (s + τ)) := by
  rw [hr4bpMelnikovK2_def, hr4bpMelnikovK2_def]
  simp only [mul_assoc (hr4bpMatrixEntryD _ _ * _), hSym.pos_zero hτ, hSym.vel_zero hτ,
    hSym.pos_one hτ, hSym.vel_one hτ, hSym.pos_mul_vel_two hτ, hSym.hr4bpMatrixEntryB_eq hT hDeriv
      μ hτ, hSym.hr4bpMatrixEntryD_eq hT hDeriv μ hτ, hSym.hr4bpMatrixEntryE_eq hT hDeriv μ hτ]
  ring
/-- Odd half-period reflection parity of `hr4bpMelnikovJ3` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMelnikovJ3_eq_neg (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMelnikovJ3 μ (rStar (s + TStar - τ), vStar (s + TStar - τ)) =
      -hr4bpMelnikovJ3 μ (rStar (s + τ), vStar (s + τ)) := by
  rw [hr4bpMelnikovJ3_def, hr4bpMelnikovJ3_def]; simp only [hSym.pos_zero hτ, hSym.vel_zero hτ,
    hSym.pos_one hτ, hSym.vel_one hτ, hSym.pos_mul_vel_two hτ, hSym.hr4bpMatrixEntryA_eq hT hDeriv
      μ hτ, hSym.hr4bpMatrixEntryD_eq hT hDeriv μ hτ, hSym.hr4bpMatrixEntryE_eq hT hDeriv μ hτ]
  ring
/-- Even half-period reflection parity of `hr4bpMelnikovK3` on `[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.hr4bpMelnikovK3_eq (μ : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    hr4bpMelnikovK3 μ (rStar (s + TStar - τ), vStar (s + TStar - τ)) =
      hr4bpMelnikovK3 μ (rStar (s + τ), vStar (s + τ)) := by
  rw [hr4bpMelnikovK3_def, hr4bpMelnikovK3_def]
  simp only [mul_assoc (hr4bpMatrixEntryD _ _ * _), hSym.pos_zero hτ, hSym.vel_zero hτ,
    hSym.pos_one hτ, hSym.vel_one hτ, hSym.pos_mul_vel_two hτ, hSym.hr4bpMatrixEntryB_eq hT hDeriv
      μ hτ, hSym.hr4bpMatrixEntryD_eq hT hDeriv μ hτ, hSym.hr4bpMatrixEntryE_eq hT hDeriv μ hτ]
  ring
end HalfPeriodParity

end Papers.arxiv_2402_19181

end

end
