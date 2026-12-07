module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marica Minucci, Rodrigo Panosso Macedo,
   "The Confluent Heun functions in Black Hole Perturbation Theory: a spacetime interpretation",
   arXiv:2411.19740 (v3), https://arxiv.org/abs/2411.19740v3, DOI:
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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Teukolsky Equation in Boyer–Lindquist Coordinates and Generic Confluent Heun Form

This module formalizes Section 3.2 (through `eq:coeff_C`, `L517–L586`) of Minucci and Panosso
Macedo (2024, `arXiv:2411.19740v3`), connecting the Boyer–Lindquist Teukolsky PDE and its radial
ODE (`teukolskyRadialOp`) to the generic confluent Heun equation (`GenericCheCoeffs`).
Characteristic exponents, Table 1, and Table 2 live in `TeukolskyTables.lean`.

## Main declarations

* `Papers.arxiv_2411_19740.teukolskyBLOp`, `Papers.arxiv_2411_19740.angularTeukolskyOp`,
  `Papers.arxiv_2411_19740.radialTeukolskyPaperOp`,
  `Papers.arxiv_2411_19740.radialTeukolskyPaperOp_eq_tauCeti`,
  `Papers.arxiv_2411_19740.radial_rpow_deriv_eq`,
  `Papers.arxiv_2411_19740.teukolskyBLOp_sep_mode`,
  `Papers.arxiv_2411_19740.eq523_printed_sign_counterexample`.
* `Papers.arxiv_2411_19740.teukolskyCheA`, `Papers.arxiv_2411_19740.teukolskyCheB`,
  `Papers.arxiv_2411_19740.teukolskyCheC`, `Papers.arxiv_2411_19740.teukolskyCheCoeffs`,
  `Papers.arxiv_2411_19740.teukolskyRadialComplexOp`,
  `Papers.arxiv_2411_19740.kerr_complex_κ_setup`,
  `Papers.arxiv_2411_19740.teukolskyRadialComplexOp_eq_zero_iff_genericChe`,
  `Papers.arxiv_2411_19740.tauCeti_teukolskyRadialOp_eq_zero_of_genericChe`,
  `Papers.arxiv_2411_19740.eq585_printed_C_counterexample`.

## Source correspondence

* `HypHeunC.tex` Section 3.2 (`L517–L586`):
  - `eq:Teukolsky_BL` (`L520–L526`): `teukolskyBLOp`, `eq523_printed_sign_counterexample`.
  - `eq:Fourier_BL`–`eq:RadialTeuk_BL` (`L545–L565`): `angularTeukolskyOp`,
    `radialTeukolskyPaperOp`, `radialTeukolskyPaperOp_eq_tauCeti`, `teukolskyBLOp_sep_mode`.
  - `eq:coeff_ADE`–`eq:coeff_C` (`L579–L585`): `teukolskyCheCoeffs`,
    `teukolskyRadialComplexOp_eq_zero_iff_genericChe`,
    `tauCeti_teukolskyRadialOp_eq_zero_of_genericChe`, `eq585_printed_C_counterexample`.

## Formalization Notes

* `eq:Teukolsky_BL` (`L523`): prints `+ 2 s [M (r^2 - a^2) / Δ + (r + i a cos θ)] Ψ_{,t}`;
  the frequency-domain radial and angular equations (`eq:SpinWeightSphHarm`, `L558`, and
  `eq:RadialTeuk_BL`, `L563`) as well as `eq:WaveTeuk_OutKerr` (`L948`) require
  `-(r + i a cos θ)`. Disproved by `eq523_printed_sign_counterexample` and repaired in
  `teukolskyBLOp`.
* `eq:coeff_C` (`L584–L585`): prints `+ 2 m κ r_h ω (1 + κ^2)^2`, negates the `i = 0` `ω^2`
  polynomial `-(1+i) - (4-9i)κ^2 - (5-9i)κ^4 + (2-i)κ^6`, and writes denominator `(1 - κ)^2`
  for `(1 - κ^2)^2`. Disproved by `eq585_printed_C_counterexample` and repaired in
  `teukolskyCheC`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_19740

open PaperLib.SpinTeukolsky

/-! ### Boyer–Lindquist Teukolsky PDE, Angular ODE, and Radial ODE -/

/-- Boyer–Lindquist Teukolsky master PDE operator (`eq:Teukolsky_BL`, `L520–L526`, with the
repaired `-(r + i a cos θ)` coefficient on `Ψ_{,t}`), acting on `Ψ : ℝ → ℝ → ℝ → ℝ → ℂ` at
`(t, r, θ, φ)`. Note that `Δ^{-s} ∂_r (Δ^{s+1} ∂_r Ψ)` equals `Δ ∂_{rr} Ψ + 2(s+1)(r-M) ∂_r Ψ`
and `(sin θ)^{-1} ∂_θ (sin θ ∂_θ Ψ)` equals `∂_{θθ} Ψ + cot θ ∂_θ Ψ`. -/
noncomputable def teukolskyBLOp (M a s : ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (t r θ φ : ℝ) : ℂ :=
  let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
  let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
  let sinθ : ℂ := (Real.sin θ : ℂ)
  let cosθ : ℂ := (Real.cos θ : ℂ)
  let cotθ : ℂ := cosθ / sinθ
  let ψt := deriv (fun u ↦ Ψ u r θ φ) t
  let ψtt := deriv (fun u ↦ deriv (fun v ↦ Ψ v r θ φ) u) t
  let ψtφ := deriv (fun u ↦ deriv (fun v ↦ Ψ u r θ v) φ) t
  let ψφ := deriv (fun v ↦ Ψ t r θ v) φ
  let ψφφ := deriv (fun u ↦ deriv (fun v ↦ Ψ t r θ v) u) φ
  let ψr := deriv (fun x ↦ Ψ t x θ φ) r
  let ψrr := deriv (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) r
  let ψθ := deriv (fun x ↦ Ψ t r x φ) θ
  let ψθθ := deriv (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) θ;
  -(sig0 ^ 2 / Δ - (a : ℂ) ^ 2 * sinθ ^ 2) * ψtt -
    (4 * (M : ℂ) * a * r / Δ) * ψtφ -
    ((a : ℂ) ^ 2 / Δ - 1 / sinθ ^ 2) * ψφφ +
    Δ * ψrr + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * ψr +
    2 * (s : ℂ) * ((M : ℂ) * ((r : ℂ) ^ 2 - a ^ 2) / Δ - (r + Complex.I * a * cosθ)) * ψt +
    2 * (s : ℂ) * ((a : ℂ) * (r - M) / Δ + Complex.I * cosθ / sinθ ^ 2) * ψφ +
    (ψθθ + cotθ * ψθ) -
    (s : ℂ) * ((s : ℂ) * cotθ ^ 2 - 1) * Ψ t r θ φ

theorem teukolskyBLOp_def (M a s : ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) :
    teukolskyBLOp M a s Ψ = fun t r θ φ ↦
      let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
      let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
      let sinθ : ℂ := (Real.sin θ : ℂ)
      let cosθ : ℂ := (Real.cos θ : ℂ)
      let cotθ : ℂ := cosθ / sinθ;
      -(sig0 ^ 2 / Δ - (a : ℂ) ^ 2 * sinθ ^ 2) *
          deriv (fun u ↦ deriv (fun v ↦ Ψ v r θ φ) u) t -
        (4 * (M : ℂ) * a * r / Δ) * deriv (fun u ↦ deriv (fun v ↦ Ψ u r θ v) φ) t -
        ((a : ℂ) ^ 2 / Δ - 1 / sinθ ^ 2) * deriv (fun u ↦ deriv (fun v ↦ Ψ t r θ v) u) φ +
        Δ * deriv (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) r +
        2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv (fun x ↦ Ψ t x θ φ) r +
        2 * (s : ℂ) * ((M : ℂ) * ((r : ℂ) ^ 2 - a ^ 2) / Δ - (r + Complex.I * a * cosθ)) *
          deriv (fun u ↦ Ψ u r θ φ) t +
        2 * (s : ℂ) * ((a : ℂ) * (r - M) / Δ + Complex.I * cosθ / sinθ ^ 2) *
          deriv (fun v ↦ Ψ t r θ v) φ +
        (deriv (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) θ +
          cotθ * deriv (fun x ↦ Ψ t r x φ) θ) -
        (s : ℂ) * ((s : ℂ) * cotθ ^ 2 - 1) * Ψ t r θ φ := by
  unfold teukolskyBLOp; rfl

@[simp, grind =]
theorem teukolskyBLOp_apply (M a s : ℝ) (Ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (t r θ φ : ℝ) :
    teukolskyBLOp M a s Ψ t r θ φ =
      let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
      let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
      let sinθ : ℂ := (Real.sin θ : ℂ)
      let cosθ : ℂ := (Real.cos θ : ℂ)
      let cotθ : ℂ := cosθ / sinθ;
      -(sig0 ^ 2 / Δ - (a : ℂ) ^ 2 * sinθ ^ 2) *
          deriv (fun u ↦ deriv (fun v ↦ Ψ v r θ φ) u) t -
        (4 * (M : ℂ) * a * r / Δ) * deriv (fun u ↦ deriv (fun v ↦ Ψ u r θ v) φ) t -
        ((a : ℂ) ^ 2 / Δ - 1 / sinθ ^ 2) * deriv (fun u ↦ deriv (fun v ↦ Ψ t r θ v) u) φ +
        Δ * deriv (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) r +
        2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv (fun x ↦ Ψ t x θ φ) r +
        2 * (s : ℂ) * ((M : ℂ) * ((r : ℂ) ^ 2 - a ^ 2) / Δ - (r + Complex.I * a * cosθ)) *
          deriv (fun u ↦ Ψ u r θ φ) t +
        2 * (s : ℂ) * ((a : ℂ) * (r - M) / Δ + Complex.I * cosθ / sinθ ^ 2) *
          deriv (fun v ↦ Ψ t r θ v) φ +
        (deriv (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) θ +
          cotθ * deriv (fun x ↦ Ψ t r x φ) θ) -
        (s : ℂ) * ((s : ℂ) * cotθ ^ 2 - 1) * Ψ t r θ φ := by
  unfold teukolskyBLOp; rfl

/-- Spin-weighted spheroidal harmonic angular Teukolsky operator (`eq:SpinWeightSphHarm`,
`L558`). -/
noncomputable def angularTeukolskyOp (a s m : ℝ) (ω Alm : ℂ) (S : ℝ → ℂ) (θ : ℝ) : ℂ :=
  let sinθ : ℂ := (Real.sin θ : ℂ)
  let cosθ : ℂ := (Real.cos θ : ℂ)
  deriv (deriv S) θ + (cosθ / sinθ) * deriv S θ +
    ((a : ℂ) ^ 2 * ω ^ 2 * cosθ ^ 2 - 2 * (s : ℂ) * a * ω * cosθ -
      ((m + (s : ℂ) * cosθ) / sinθ) ^ 2 + (s : ℂ) + Alm) * S θ

theorem angularTeukolskyOp_def (a s m : ℝ) (ω Alm : ℂ) (S : ℝ → ℂ) :
    angularTeukolskyOp a s m ω Alm S = fun θ ↦
      deriv (deriv S) θ + ((Real.cos θ : ℂ) / Real.sin θ) * deriv S θ +
        ((a : ℂ) ^ 2 * ω ^ 2 * (Real.cos θ : ℂ) ^ 2 - 2 * (s : ℂ) * a * ω * Real.cos θ -
          ((m + (s : ℂ) * Real.cos θ) / Real.sin θ) ^ 2 + (s : ℂ) + Alm) * S θ := by
  unfold angularTeukolskyOp; rfl

@[simp, grind =]
theorem angularTeukolskyOp_apply (a s m : ℝ) (ω Alm : ℂ) (S : ℝ → ℂ) (θ : ℝ) :
    angularTeukolskyOp a s m ω Alm S θ =
      deriv (deriv S) θ + ((Real.cos θ : ℂ) / Real.sin θ) * deriv S θ +
        ((a : ℂ) ^ 2 * ω ^ 2 * (Real.cos θ : ℂ) ^ 2 - 2 * (s : ℂ) * a * ω * Real.cos θ -
          ((m + (s : ℂ) * Real.cos θ) / Real.sin θ) ^ 2 + (s : ℂ) + Alm) * S θ := by
  unfold angularTeukolskyOp; rfl

/-- Paper's Boyer–Lindquist radial Teukolsky operator (`eq:RadialTeuk_BL`, `L563–L564`) with
separation constant `Alm : ℂ` and frequency `ω : ℂ`. -/
noncomputable def radialTeukolskyPaperOp (M a s m : ℝ) (ω Alm : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
  let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
  Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R r +
    (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
        2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * ((r : ℂ) ^ 2 - a ^ 2))) / Δ) *
      R r

theorem radialTeukolskyPaperOp_def (M a s m : ℝ) (ω Alm : ℂ) (R : ℝ → ℂ) :
    radialTeukolskyPaperOp M a s m ω Alm R = fun r ↦
      let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
      let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
      Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R r +
        (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
          ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
            2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * ((r : ℂ) ^ 2 - a ^ 2))) / Δ) *
          R r := by
  unfold radialTeukolskyPaperOp; rfl

@[simp, grind =]
theorem radialTeukolskyPaperOp_apply (M a s m : ℝ) (ω Alm : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    radialTeukolskyPaperOp M a s m ω Alm R r =
      let Δ : ℂ := (kerrHorizonPoly M a r : ℂ)
      let sig0 : ℂ := (kerrSigmaZero a r : ℂ)
      Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R r +
        (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
          ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
            2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * ((r : ℂ) ^ 2 - a ^ 2))) / Δ) *
          R r := by
  unfold radialTeukolskyPaperOp; rfl

/-- On any radius with `Δ ≠ 0`, `radialTeukolskyPaperOp` agrees identically with the canonical
upstream operator `teukolskyRadialOp` via Chandrasekhar/Teukolsky separation constant
`λ = A_{lm} + a^2 ω^2 - 2 a m ω`. -/
theorem radialTeukolskyPaperOp_eq_tauCeti {M a s m ω : ℝ} {Alm : ℂ} {R : ℝ → ℂ} {r : ℝ}
    (hΔ : kerrHorizonPoly M a r ≠ 0) :
    radialTeukolskyPaperOp M a s m ω Alm R r =
      teukolskyRadialOp M a s m ω (Alm + ((a ^ 2 * ω ^ 2 - 2 * a * m * ω : ℝ) : ℂ))
        R r := by
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  rw [radialTeukolskyPaperOp_apply, teukolskyRadialOp_apply,
    teukolskyRadialPotential_apply]
  field_simp [hΔC]
  simp only [kerrRadialPhase_apply, kerrSigmaZero_apply, kerrHorizonPoly_apply,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

/-- Wherever `Δ(r) > 0`, the self-adjoint radial Sturm–Liouville form
`Δ^{-s} ∂_r (Δ^{s+1} ∂_r R)` equals `Δ R'' + 2(s+1)(r-M) R'`. -/
theorem radial_rpow_deriv_eq {M a s r : ℝ} {R : ℝ → ℂ}
    (hΔ : 0 < kerrHorizonPoly M a r) (hR : ContDiffAt ℝ 2 R r) :
    ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) *
        deriv (fun x ↦ ((kerrHorizonPoly M a x ^ (s + 1) : ℝ) : ℂ) * deriv R x) r =
      (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
        2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R r := by
  have hΔ_ne : kerrHorizonPoly M a r ≠ 0 := hΔ.ne'
  have hdΔ : HasDerivAt (kerrHorizonPoly M a) (2 * (r - M)) r := by
    rw [kerrHorizonPoly_def]
    exact (((hasDerivAt_pow 2 r).sub ((hasDerivAt_id r).const_mul (2 * M))).add
      (hasDerivAt_const r (a ^ 2))).congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun x ↦ kerrHorizonPoly M a x ^ (s + 1))
      ((s + 1) * kerrHorizonPoly M a r ^ s * (2 * (r - M))) r := by
    have h := HasDerivAt.rpow_const (p := s + 1) hdΔ (Or.inl hΔ_ne)
    exact h.congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hR' : DifferentiableAt ℝ (deriv R) r :=
    (hR.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hd_prod :
      HasDerivAt (fun x ↦ ((kerrHorizonPoly M a x ^ (s + 1) : ℝ) : ℂ) * deriv R x)
        ((((s + 1) * kerrHorizonPoly M a r ^ s * (2 * (r - M)) : ℝ) : ℂ) * deriv R r +
          ((kerrHorizonPoly M a r ^ (s + 1) : ℝ) : ℂ) * deriv (deriv R) r) r :=
    hd_pow.ofReal_comp.mul hR'.hasDerivAt
  rw [hd_prod.deriv]
  have h1 : kerrHorizonPoly M a r ^ (-s) * kerrHorizonPoly M a r ^ s = 1 := by
    rw [← Real.rpow_add hΔ, neg_add_cancel, Real.rpow_zero]
  have h2 : kerrHorizonPoly M a r ^ (-s) * kerrHorizonPoly M a r ^ (s + 1) =
      kerrHorizonPoly M a r := by
    rw [← Real.rpow_add hΔ, show -s + (s + 1) = 1 by ring, Real.rpow_one]
  calc ((kerrHorizonPoly M a r ^ (-s) : ℝ) : ℂ) *
        ((((s + 1) * kerrHorizonPoly M a r ^ s * (2 * (r - M)) : ℝ) : ℂ) * deriv R r +
          ((kerrHorizonPoly M a r ^ (s + 1) : ℝ) : ℂ) * deriv (deriv R) r)
      = ((kerrHorizonPoly M a r ^ (-s) *
            kerrHorizonPoly M a r ^ (s + 1) : ℝ) : ℂ) * deriv (deriv R) r +
          2 * ((s : ℂ) + 1) * ((r : ℂ) - M) *
            ((kerrHorizonPoly M a r ^ (-s) *
              kerrHorizonPoly M a r ^ s : ℝ) : ℂ) * deriv R r := by
          push_cast; ring
    _ = (kerrHorizonPoly M a r : ℂ) * deriv (deriv R) r +
          2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R r := by
          rw [h1, h2]; push_cast; ring

/-- Frequency-domain separation of variables (`eq:Fourier_BL`, `L545`): for a separated mode
`Ψ(t, r, θ, φ) = exp(-i ω t) * exp(i m φ) * R(r) * S(θ)` with `R` and `S` twice differentiable
at `r` and `θ`, `teukolskyBLOp` splits into the angular and radial Teukolsky operators (`L558`,
`L563`). -/
theorem teukolskyBLOp_sep_mode {M a s m ω : ℝ} {Alm : ℂ} {R S : ℝ → ℂ} {t r θ φ : ℝ}
    (hΔ : kerrHorizonPoly M a r ≠ 0) (hs : Real.sin θ ≠ 0)
    (hR : ContDiffAt ℝ 2 R r) (hS : ContDiffAt ℝ 2 S θ) :
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun t' r' θ' φ' ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (t' : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ' : ℂ)) * R r' * S θ'
    teukolskyBLOp M a s Ψ t r θ φ =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
        (R r * angularTeukolskyOp a s m (ω : ℂ) Alm S θ +
          radialTeukolskyPaperOp M a s m (ω : ℂ) Alm R r * S θ) := by
  intro Ψ
  set et : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ))
  set eφ : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * (m : ℂ) * (v : ℂ))
  have hdt : ∀ u : ℝ, HasDerivAt et (-Complex.I * (ω : ℂ) * et u) u := fun u ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -Complex.I * (ω : ℂ) * (x : ℂ))
        (-Complex.I * (ω : ℂ)) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.const_mul (-Complex.I * (ω : ℂ)))
    exact hl.cexp.congr_deriv (mul_comm _ _)
  have hdφ : ∀ v : ℝ, HasDerivAt eφ (Complex.I * (m : ℂ) * eφ v) v := fun v ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ Complex.I * (m : ℂ) * (x : ℂ))
        (Complex.I * (m : ℂ)) v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.const_mul (Complex.I * (m : ℂ)))
    exact hl.cexp.congr_deriv (mul_comm _ _)
  have hΨ_t : deriv (fun u ↦ Ψ u r θ φ) t = (-Complex.I * ω) * et t * eφ φ * R r * S θ := by
    have h : (fun u ↦ Ψ u r θ φ) = fun u ↦ et u * (eφ φ * R r * S θ) := by
      ext u; simp only [Ψ, et, eφ]; ring
    rw [h, ((hdt t).mul_const _).deriv]; ring
  have hΨ_tt : deriv (fun u ↦ deriv (fun v ↦ Ψ v r θ φ) u) t =
      (-(ω : ℂ) ^ 2) * et t * eφ φ * R r * S θ := by
    have h : (fun u ↦ deriv (fun v ↦ Ψ v r θ φ) u) =
        fun u ↦ et u * ((-Complex.I * ω) * eφ φ * R r * S θ) := by
      ext u
      have hu : (fun v ↦ Ψ v r θ φ) = fun v ↦ et v * (eφ φ * R r * S θ) := by
        ext v; simp only [Ψ, et, eφ]; ring
      rw [hu, ((hdt u).mul_const _).deriv]; ring
    rw [h, ((hdt t).mul_const _).deriv]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(ω : ℂ) ^ 2 * et t * eφ φ * R r * S θ) * hI.symm
  have hΨ_φ : deriv (fun v ↦ Ψ t r θ v) φ = (Complex.I * m) * et t * eφ φ * R r * S θ := by
    have h : (fun v ↦ Ψ t r θ v) = fun v ↦ eφ v * (et t * R r * S θ) := by
      ext v; simp only [Ψ, et, eφ]; ring
    rw [h, ((hdφ φ).mul_const _).deriv]; ring
  have hΨ_φφ : deriv (fun u ↦ deriv (fun v ↦ Ψ t r θ v) u) φ =
      (-(m : ℂ) ^ 2) * et t * eφ φ * R r * S θ := by
    have h : (fun u ↦ deriv (fun v ↦ Ψ t r θ v) u) =
        fun u ↦ eφ u * ((Complex.I * m) * et t * R r * S θ) := by
      ext u
      have hu : (fun v ↦ Ψ t r θ v) = fun v ↦ eφ v * (et t * R r * S θ) := by
        ext v; simp only [Ψ, et, eφ]; ring
      rw [hu, ((hdφ u).mul_const _).deriv]; ring
    rw [h, ((hdφ φ).mul_const _).deriv]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(m : ℂ) ^ 2 * et t * eφ φ * R r * S θ) * hI.symm
  have hΨ_tφ : deriv (fun u ↦ deriv (fun v ↦ Ψ u r θ v) φ) t =
      ((ω : ℂ) * m) * et t * eφ φ * R r * S θ := by
    have h : (fun u ↦ deriv (fun v ↦ Ψ u r θ v) φ) =
        fun u ↦ et u * ((Complex.I * m) * eφ φ * R r * S θ) := by
      ext u
      have hu : (fun v ↦ Ψ u r θ v) = fun v ↦ eφ v * (et u * R r * S θ) := by
        ext v; simp only [Ψ, et, eφ]; ring
      rw [hu, ((hdφ φ).mul_const _).deriv]; ring
    rw [h, ((hdt t).mul_const _).deriv]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(ω : ℂ) * m * et t * eφ φ * R r * S θ) * hI
  have hR1 : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hR2 : DifferentiableAt ℝ (deriv R) r :=
    (hR.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hΨ_r : deriv (fun x ↦ Ψ t x θ φ) r = et t * eφ φ * S θ * deriv R r := by
    have h : (fun x ↦ Ψ t x θ φ) = fun x ↦ R x * (et t * eφ φ * S θ) := by
      ext x; simp only [Ψ, et, eφ]; ring
    rw [h, (hR1.hasDerivAt.mul_const _).deriv]; ring
  have hΨ_rr : deriv (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) r =
      et t * eφ φ * S θ * deriv (deriv R) r := by
    have h : (fun x ↦ deriv (fun y ↦ Ψ t y θ φ) x) =
        fun x ↦ deriv R x * (et t * eφ φ * S θ) := by
      ext x
      have hx : (fun y ↦ Ψ t y θ φ) = fun y ↦ R y * (et t * eφ φ * S θ) := by
        ext y; simp only [Ψ, et, eφ]; ring
      rw [hx, deriv_mul_const_field]
    rw [h, (hR2.hasDerivAt.mul_const _).deriv]; ring
  have hS1 : DifferentiableAt ℝ S θ := hS.differentiableAt (by norm_num)
  have hS2 : DifferentiableAt ℝ (deriv S) θ :=
    (hS.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hΨ_θ : deriv (fun x ↦ Ψ t r x φ) θ = et t * eφ φ * R r * deriv S θ := by
    have h : (fun x ↦ Ψ t r x φ) = fun x ↦ S x * (et t * eφ φ * R r) := by
      ext x; simp only [Ψ, et, eφ]; ring
    rw [h, (hS1.hasDerivAt.mul_const _).deriv]; ring
  have hΨ_θθ : deriv (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) θ =
      et t * eφ φ * R r * deriv (deriv S) θ := by
    have h : (fun x ↦ deriv (fun y ↦ Ψ t r y φ) x) =
        fun x ↦ deriv S x * (et t * eφ φ * R r) := by
      ext x
      have hx : (fun y ↦ Ψ t r y φ) = fun y ↦ S y * (et t * eφ φ * R r) := by
        ext y; simp only [Ψ, et, eφ]; ring
      rw [hx, deriv_mul_const_field]
    rw [h, (hS2.hasDerivAt.mul_const _).deriv]; ring
  have hΔC : (kerrHorizonPoly M a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hcsC : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      norm_cast; exact Real.cos_sq_add_sin_sq θ
    linear_combination hcs
  rw [teukolskyBLOp_apply, angularTeukolskyOp_apply, radialTeukolskyPaperOp_apply]
  rw [hΨ_t, hΨ_tt, hΨ_φ, hΨ_φφ, hΨ_tφ, hΨ_r, hΨ_rr, hΨ_θ, hΨ_θθ]
  dsimp only [Ψ, et, eφ]
  field_simp [hΔC, hsC]
  rw [kerrHorizonPoly_apply, kerrSigmaZero_apply]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring_nf
  simp only [hcsC, Complex.I_sq]
  ring

/-- Counterexample refuting the printed `+ (r + i a cos θ)` sign on `Ψ_{,t}` in `eq:Teukolsky_BL`
(`L523`): on sub-extremal Kerr `(M, a) = (5, 3)` with `(s, ω, m, A_{lm}) = (1, 1, 0, 5)` and
explicit quadratic mode polynomials solving both separated radial and angular equations at
`(r, θ) = (10, π/4)`, the repaired operator `teukolskyBLOp` vanishes while the printed operator
with `+(r + i a cos θ)` evaluates to nonzero. -/
theorem eq523_printed_sign_counterexample :
    let M : ℝ := 5
    let a : ℝ := 3
    let s : ℝ := 1
    let ω : ℝ := 1
    let m : ℝ := 0
    let Alm : ℂ := 5
    let r₀ : ℝ := 10
    let θ₀ : ℝ := Real.pi / 4
    let Δ₀ : ℂ := (kerrHorizonPoly M a r₀ : ℂ)
    let Vrad : ℂ := 2 * Complex.I * s * ω * r₀ - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      (((ω : ℂ) * kerrSigmaZero a r₀) ^ 2 - 4 * (M : ℂ) * a * m * ω * r₀ + (a : ℂ) ^ 2 * m ^ 2 +
        2 * Complex.I * s *
          ((a : ℂ) * m * (r₀ - M) - M * ω * ((r₀ : ℂ) ^ 2 - a ^ 2))) / Δ₀
    let Vang : ℂ := (a : ℂ) ^ 2 * ω ^ 2 * (Real.cos θ₀ : ℂ) ^ 2 -
      2 * (s : ℂ) * a * ω * Real.cos θ₀ -
      (((m : ℂ) + (s : ℂ) * Real.cos θ₀) / Real.sin θ₀) ^ 2 + (s : ℂ) + Alm
    let R : ℝ → ℂ := fun r ↦ 1 - (Vrad / (2 * Δ₀)) * ((r : ℂ) - r₀) ^ 2
    let S : ℝ → ℂ := fun θ ↦ 1 - (Vang / 2) * ((θ : ℂ) - θ₀) ^ 2
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℂ := fun t r θ φ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * R r * S θ
    let printedBL := teukolskyBLOp M a s Ψ 0 r₀ θ₀ 0 +
      4 * (s : ℂ) * ((r₀ : ℂ) + Complex.I * a * Real.cos θ₀) *
        deriv (fun u ↦ Ψ u r₀ θ₀ 0) 0
    teukolskyBLOp M a s Ψ 0 r₀ θ₀ 0 = 0 ∧ printedBL ≠ 0 := by
  intro M a s ω m Alm r₀ θ₀ Δ₀ Vrad Vang R S Ψ printedBL
  have hΔ : kerrHorizonPoly M a r₀ ≠ 0 := by
    rw [kerrHorizonPoly_apply]; dsimp only [M, a, r₀]; norm_num
  have hΔC : Δ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hs : Real.sin θ₀ ≠ 0 := by dsimp only [θ₀]; rw [Real.sin_pi_div_four]; positivity
  have hRcd : ContDiff ℝ 2 R := by
    have h1 : ContDiff ℝ 2 (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
    exact contDiff_const.sub (contDiff_const.mul ((h1.sub contDiff_const).pow 2))
  have hScd : ContDiff ℝ 2 S := by
    have h1 : ContDiff ℝ 2 (fun θ : ℝ ↦ (θ : ℂ)) := Complex.ofRealCLM.contDiff
    exact contDiff_const.sub (contDiff_const.mul ((h1.sub contDiff_const).pow 2))
  have hlinR : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ ((x : ℂ) - r₀) ^ 2) (2 * ((r : ℂ) - r₀)) r :=
    fun r ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - r₀) 1 r := by
        simpa using ((hasDerivAt_id r).ofReal_comp.sub_const (r₀ : ℂ))
      exact (hsub.pow 2).congr_deriv (by ring)
  have hlinS : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ ((x : ℂ) - θ₀) ^ 2) (2 * ((θ : ℂ) - θ₀)) θ :=
    fun θ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - θ₀) 1 θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.sub_const (θ₀ : ℂ))
      exact (hsub.pow 2).congr_deriv (by ring)
  have hdR_eq : ∀ r : ℝ, HasDerivAt R (-(Vrad / Δ₀) * ((r : ℂ) - r₀)) r := fun r ↦ by
    have hd := (hasDerivAt_const r (1 : ℂ)).sub ((hlinR r).const_mul (Vrad / (2 * Δ₀)))
    exact hd.congr_deriv (by ring)
  have hdR0 : deriv R r₀ = 0 := by rw [(hdR_eq r₀).deriv, sub_self, mul_zero]
  have hddR0 : deriv (deriv R) r₀ = -(Vrad / Δ₀) := by
    have heq : deriv R = fun r : ℝ ↦ -(Vrad / Δ₀) * ((r : ℂ) - r₀) :=
      funext fun r ↦ (hdR_eq r).deriv
    rw [heq]
    have hd : HasDerivAt (fun r : ℝ ↦ -(Vrad / Δ₀) * ((r : ℂ) - r₀)) (-(Vrad / Δ₀)) r₀ := by
      have hsub : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - r₀) 1 r₀ := by
        simpa using ((hasDerivAt_id r₀).ofReal_comp.sub_const (r₀ : ℂ))
      simpa using hsub.const_mul (-(Vrad / Δ₀))
    exact hd.deriv
  have hdS_eq : ∀ θ : ℝ, HasDerivAt S (-Vang * ((θ : ℂ) - θ₀)) θ := fun θ ↦ by
    have hd := (hasDerivAt_const θ (1 : ℂ)).sub ((hlinS θ).const_mul (Vang / 2))
    exact hd.congr_deriv (by ring)
  have hdS0 : deriv S θ₀ = 0 := by rw [(hdS_eq θ₀).deriv, sub_self, mul_zero]
  have hddS0 : deriv (deriv S) θ₀ = -Vang := by
    have heq : deriv S = fun θ : ℝ ↦ -Vang * ((θ : ℂ) - θ₀) :=
      funext fun θ ↦ (hdS_eq θ).deriv
    rw [heq]
    have hd : HasDerivAt (fun θ : ℝ ↦ -Vang * ((θ : ℂ) - θ₀)) (-Vang) θ₀ := by
      have hsub : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - θ₀) 1 θ₀ := by
        simpa using ((hasDerivAt_id θ₀).ofReal_comp.sub_const (θ₀ : ℂ))
      simpa using hsub.const_mul (-Vang)
    exact hd.deriv
  have hR0 : R r₀ = 1 := by simp [R]
  have hS0 : S θ₀ = 1 := by simp [S]
  have hang0 : angularTeukolskyOp a s m (ω : ℂ) Alm S θ₀ = 0 := by
    rw [angularTeukolskyOp_apply, hddS0, hdS0, hS0]
    dsimp only [Vang]; ring
  have hrad0 : radialTeukolskyPaperOp M a s m (ω : ℂ) Alm R r₀ = 0 := by
    rw [radialTeukolskyPaperOp_apply, hddR0, hdR0, hR0]
    change Δ₀ * -(Vrad / Δ₀) + 2 * ((s : ℂ) + 1) * ((r₀ : ℂ) - M) * 0 +
      (2 * Complex.I * s * ω * r₀ - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        (((ω : ℂ) * kerrSigmaZero a r₀) ^ 2 - 4 * (M : ℂ) * a * m * ω * r₀ +
          (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s * ((a : ℂ) * m * (r₀ - M) - M * ω * ((r₀ : ℂ) ^ 2 - a ^ 2))) /
          Δ₀) * 1 = 0
    dsimp only [Vrad]
    field_simp [hΔC]
    ring
  have hbl0 : teukolskyBLOp M a s Ψ 0 r₀ θ₀ 0 = 0 := by
    have hsep := teukolskyBLOp_sep_mode (M := M) (a := a) (s := s) (m := m) (ω := ω)
      (Alm := Alm) hΔ hs hRcd.contDiffAt hScd.contDiffAt (t := 0) (φ := 0)
    dsimp only at hsep
    rw [hsep, hang0, hrad0, mul_zero, zero_mul, add_zero, mul_zero]
  refine ⟨hbl0, ?_⟩
  dsimp only [printedBL]
  rw [hbl0, zero_add]
  have hdt : deriv (fun u ↦ Ψ u r₀ θ₀ 0) 0 = (-Complex.I * ω) := by
    have h : (fun u : ℝ ↦ Ψ u r₀ θ₀ 0) =
        fun u : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) := by
      ext u; simp [Ψ, hR0, hS0]
    rw [h]
    have hl : HasDerivAt (fun x : ℝ ↦ -Complex.I * (ω : ℂ) * (x : ℂ))
        (-Complex.I * (ω : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I * (ω : ℂ)))
    simpa using hl.cexp.congr_deriv (mul_comm _ _) |>.deriv
  rw [hdt]
  intro hzero
  have hre := congrArg Complex.re hzero
  have hcos : Real.cos θ₀ ≠ 0 := by dsimp only [θ₀]; rw [Real.cos_pi_div_four]; positivity
  suffices h : Real.cos θ₀ = 0 from hcos h
  dsimp only [s, ω, a, r₀] at hre
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, mul_one, one_mul, zero_mul, sub_zero, mul_zero, zero_add, add_zero,
    neg_zero] at hre
  linarith

/-! ### Reduction of the Radial Teukolsky ODE to the Generic Confluent Heun Equation -/

/-- Generic CHE first-order pole residue `A_i = 1 + s` (`eq:coeff_ADE`, `L579`). -/
def teukolskyCheA (s : ℂ) : ℂ := 1 + s

@[simp, grind =] theorem teukolskyCheA_apply (s : ℂ) : teukolskyCheA s = 1 + s := by
  unfold teukolskyCheA; rfl

/-- Generic CHE second-order pole coefficient `B_i` (`eq:coeff_B`, `L581–L582`) for `i ∈ {0, 1}`
(`false` for `i = 0` at `r_c`, `true` for `i = 1` at `r_h`). -/
noncomputable def teukolskyCheB (rh κ s m : ℝ) (ω : ℂ) (idx : Bool) : ℂ :=
  let exp1 : ℕ := if idx then 1 else 3
  let exp2 : ℕ := if idx then 0 else 2
  let sgn : ℂ := if idx then 1 else -1
  (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2 -
    2 * (rh : ℂ) * ω * m * (κ : ℂ) ^ exp1 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
    ((rh : ℂ) * ω * (κ : ℂ) ^ exp2 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2)) ^ 2 +
    sgn * (Complex.I * s / (1 - (κ : ℂ) ^ 2)) *
      ((m : ℂ) * κ - (rh : ℂ) * ω * (κ : ℂ) ^ exp2 * (1 + (κ : ℂ) ^ 2))

theorem teukolskyCheB_def (rh κ s m : ℝ) (ω : ℂ) :
    teukolskyCheB rh κ s m ω = fun idx ↦
      let exp1 : ℕ := if idx then 1 else 3
      let exp2 : ℕ := if idx then 0 else 2
      let sgn : ℂ := if idx then 1 else -1
      (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2 -
        2 * (rh : ℂ) * ω * m * (κ : ℂ) ^ exp1 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
        ((rh : ℂ) * ω * (κ : ℂ) ^ exp2 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2)) ^ 2 +
        sgn * (Complex.I * s / (1 - (κ : ℂ) ^ 2)) *
          ((m : ℂ) * κ - (rh : ℂ) * ω * (κ : ℂ) ^ exp2 * (1 + (κ : ℂ) ^ 2)) := by
  unfold teukolskyCheB; rfl

@[simp, grind =] theorem teukolskyCheB_false (rh κ s m : ℝ) (ω : ℂ) :
    teukolskyCheB rh κ s m ω false =
      (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2 -
        2 * (rh : ℂ) * ω * m * (κ : ℂ) ^ 3 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
        ((rh : ℂ) * ω * (κ : ℂ) ^ 2 * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2)) ^ 2 -
        (Complex.I * s / (1 - (κ : ℂ) ^ 2)) *
          ((m : ℂ) * κ - (rh : ℂ) * ω * (κ : ℂ) ^ 2 * (1 + (κ : ℂ) ^ 2)) := by
  unfold teukolskyCheB; simp only [Bool.false_eq_true, ↓reduceIte]; ring

@[simp, grind =] theorem teukolskyCheB_true (rh κ s m : ℝ) (ω : ℂ) :
    teukolskyCheB rh κ s m ω true =
      (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2 -
        2 * (rh : ℂ) * ω * m * (κ : ℂ) * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
        ((rh : ℂ) * ω * (1 + (κ : ℂ) ^ 2) / (1 - (κ : ℂ) ^ 2)) ^ 2 +
        (Complex.I * s / (1 - (κ : ℂ) ^ 2)) *
          ((m : ℂ) * κ - (rh : ℂ) * ω * (1 + (κ : ℂ) ^ 2)) := by
  unfold teukolskyCheB; simp only [↓reduceIte]; ring

/-- Exact repaired generic CHE first-order potential residue `C_i` (`eq:coeff_C`, `L584–L585`):
for `i = 0` (`idx = false`, at `r_c`) and `i = 1` (`idx = true`, at `r_h`), repairing the sign
of `-2 m κ r_h ω (1+κ^2)^2`, the `i = 0` sign of the `ω^2` polynomial, and the denominator
`(1 - κ^2)^2`. -/
noncomputable def teukolskyCheC (rh κ s m : ℝ) (ω Alm : ℂ) (idx : Bool) : ℂ :=
  let sgn : ℂ := if idx then -1 else 1
  let exp2 : ℕ := if idx then 0 else 2
  let w2Poly : ℂ := if idx then
      -2 + 5 * (κ : ℂ) ^ 2 + 4 * (κ : ℂ) ^ 4 + (κ : ℂ) ^ 6
    else
      1 + 4 * (κ : ℂ) ^ 2 + 5 * (κ : ℂ) ^ 4 - 2 * (κ : ℂ) ^ 6
  (sgn / ((rh : ℂ) * (1 - (κ : ℂ) ^ 2))) *
    (Alm - 2 * Complex.I * s * (κ : ℂ) ^ exp2 * rh * ω +
      (2 * (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 -
        2 * (m : ℂ) * κ * rh * ω * (1 + (κ : ℂ) ^ 2) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
      w2Poly * ((κ : ℂ) ^ exp2 * (rh : ℂ) ^ 2 * ω ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2))

theorem teukolskyCheC_def (rh κ s m : ℝ) (ω Alm : ℂ) :
    teukolskyCheC rh κ s m ω Alm = fun idx ↦
      let sgn : ℂ := if idx then -1 else 1
      let exp2 : ℕ := if idx then 0 else 2
      let w2Poly : ℂ := if idx then
          -2 + 5 * (κ : ℂ) ^ 2 + 4 * (κ : ℂ) ^ 4 + (κ : ℂ) ^ 6
        else
          1 + 4 * (κ : ℂ) ^ 2 + 5 * (κ : ℂ) ^ 4 - 2 * (κ : ℂ) ^ 6
      (sgn / ((rh : ℂ) * (1 - (κ : ℂ) ^ 2))) *
        (Alm - 2 * Complex.I * s * (κ : ℂ) ^ exp2 * rh * ω +
          (2 * (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 -
            2 * (m : ℂ) * κ * rh * ω * (1 + (κ : ℂ) ^ 2) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
          w2Poly * ((κ : ℂ) ^ exp2 * (rh : ℂ) ^ 2 * ω ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2)) := by
  unfold teukolskyCheC; rfl

@[simp, grind =] theorem teukolskyCheC_false (rh κ s m : ℝ) (ω Alm : ℂ) :
    teukolskyCheC rh κ s m ω Alm false =
      (1 / ((rh : ℂ) * (1 - (κ : ℂ) ^ 2))) *
        (Alm - 2 * Complex.I * s * (κ : ℂ) ^ 2 * rh * ω +
          (2 * (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 -
            2 * (m : ℂ) * κ * rh * ω * (1 + (κ : ℂ) ^ 2) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
          (1 + 4 * (κ : ℂ) ^ 2 + 5 * (κ : ℂ) ^ 4 - 2 * (κ : ℂ) ^ 6) *
            ((κ : ℂ) ^ 2 * (rh : ℂ) ^ 2 * ω ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2)) := by
  unfold teukolskyCheC; simp only [Bool.false_eq_true, ↓reduceIte, pow_two]

@[simp, grind =] theorem teukolskyCheC_true (rh κ s m : ℝ) (ω Alm : ℂ) :
    teukolskyCheC rh κ s m ω Alm true =
      (-1 / ((rh : ℂ) * (1 - (κ : ℂ) ^ 2))) *
        (Alm - 2 * Complex.I * s * rh * ω +
          (2 * (m : ℂ) ^ 2 * (κ : ℂ) ^ 2 -
            2 * (m : ℂ) * κ * rh * ω * (1 + (κ : ℂ) ^ 2) ^ 2) / (1 - (κ : ℂ) ^ 2) ^ 2 +
          (-2 + 5 * (κ : ℂ) ^ 2 + 4 * (κ : ℂ) ^ 4 + (κ : ℂ) ^ 6) *
            ((rh : ℂ) ^ 2 * ω ^ 2 / (1 - (κ : ℂ) ^ 2) ^ 2)) := by
  unfold teukolskyCheC; simp only [↓reduceIte, pow_zero, mul_one, one_mul]

/-- Generic CHE coefficient tuple for the Boyer–Lindquist radial Teukolsky ODE (`eq:coeff_ADE`–
`eq:coeff_C`, `L579–L585`), with `y₀ = r_c = r_h κ^2` and `y₁ = r_h`. -/
noncomputable def teukolskyCheCoeffs (rh κ s m : ℝ) (ω Alm : ℂ) : GenericCheCoeffs where
  y₀ := (rh : ℂ) * (κ : ℂ) ^ 2
  y₁ := (rh : ℂ)
  A₀ := teukolskyCheA (s : ℂ)
  A₁ := teukolskyCheA (s : ℂ)
  B₀ := teukolskyCheB rh κ s m ω false
  B₁ := teukolskyCheB rh κ s m ω true
  C₀ := teukolskyCheC rh κ s m ω Alm false
  C₁ := teukolskyCheC rh κ s m ω Alm true
  D := ω ^ 2
  E := 0

@[simp, grind =] theorem teukolskyCheCoeffs_y₀ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).y₀ = (rh : ℂ) * (κ : ℂ) ^ 2 := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_y₁ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).y₁ = (rh : ℂ) := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_A₀ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).A₀ = 1 + (s : ℂ) := by
  unfold teukolskyCheCoeffs teukolskyCheA; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_A₁ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).A₁ = 1 + (s : ℂ) := by
  unfold teukolskyCheCoeffs teukolskyCheA; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_B₀ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).B₀ = teukolskyCheB rh κ s m ω false := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_B₁ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).B₁ = teukolskyCheB rh κ s m ω true := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_C₀ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).C₀ = teukolskyCheC rh κ s m ω Alm false := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_C₁ (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).C₁ = teukolskyCheC rh κ s m ω Alm true := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_D (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).D = ω ^ 2 := by
  unfold teukolskyCheCoeffs; rfl
@[simp, grind =] theorem teukolskyCheCoeffs_E (rh κ s m : ℝ) (ω Alm : ℂ) :
    (teukolskyCheCoeffs rh κ s m ω Alm).E = 0 := by
  unfold teukolskyCheCoeffs; rfl

/-- Complex-analytic continuation of `radialTeukolskyPaperOp` acting on `R : ℂ → ℂ`. -/
noncomputable def teukolskyRadialComplexOp (M a s m : ℝ) (ω Alm : ℂ) (R : ℂ → ℂ) (r : ℂ) : ℂ :=
  let Δ : ℂ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
  let sig0 : ℂ := r ^ 2 + (a : ℂ) ^ 2
  Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * (r - M) * deriv R r +
    (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
      ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
        2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) * R r

theorem teukolskyRadialComplexOp_def (M a s m : ℝ) (ω Alm : ℂ) (R : ℂ → ℂ) :
    teukolskyRadialComplexOp M a s m ω Alm R = fun r ↦
      let Δ : ℂ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let sig0 : ℂ := r ^ 2 + (a : ℂ) ^ 2
      Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * (r - M) * deriv R r +
        (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
          ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
            2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) *
          R r := by
  unfold teukolskyRadialComplexOp; rfl

@[simp, grind =]
theorem teukolskyRadialComplexOp_apply (M a s m : ℝ) (ω Alm : ℂ) (R : ℂ → ℂ) (r : ℂ) :
    teukolskyRadialComplexOp M a s m ω Alm R r =
      let Δ : ℂ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
      let sig0 : ℂ := r ^ 2 + (a : ℂ) ^ 2
      Δ * deriv (deriv R) r + 2 * ((s : ℂ) + 1) * (r - M) * deriv R r +
        (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
          ((ω * sig0) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
            2 * Complex.I * s * ((a : ℂ) * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) *
          R r := by
  unfold teukolskyRadialComplexOp; rfl

private lemma radial_che_p1_alg {M a rh κ s r : ℂ}
    (hrc : r - rh * κ ^ 2 ≠ 0) (hrh : r - rh ≠ 0)
    (ha : a = κ * rh) (h2M : 2 * M = rh * (1 + κ ^ 2)) :
    2 * (s + 1) * (r - M) / (r ^ 2 - 2 * M * r + a ^ 2) =
      (1 + s) / (r - rh * κ ^ 2) + (1 + s) / (r - rh) := by
  have hM : M = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  rw [ha, hM]
  have hfac : r ^ 2 - 2 * (rh * (1 + κ ^ 2) / 2) * r + (κ * rh) ^ 2 =
      (r - rh * κ ^ 2) * (r - rh) := by ring
  rw [hfac]
  field_simp [hrc, hrh]
  ring

private lemma radial_che_p0_alg {M a rh κ s m ω Alm r : ℂ}
    (hrh0 : rh ≠ 0) (h1κ : 1 - κ ^ 2 ≠ 0)
    (hrc : r - rh * κ ^ 2 ≠ 0) (hrh : r - rh ≠ 0)
    (ha : a = κ * rh) (h2M : 2 * M = rh * (1 + κ ^ 2)) :
    (2 * Complex.I * s * ω * r - a ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + a ^ 2)) ^ 2 - 4 * M * a * m * ω * r + a ^ 2 * m ^ 2 +
          2 * Complex.I * s * (a * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) /
          (r ^ 2 - 2 * M * r + a ^ 2)) / (r ^ 2 - 2 * M * r + a ^ 2) =
      (1 / (rh * (1 - κ ^ 2))) *
          (Alm - 2 * Complex.I * s * κ ^ 2 * rh * ω +
            (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
            (1 + 4 * κ ^ 2 + 5 * κ ^ 4 - 2 * κ ^ 6) * (κ ^ 2 * rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2)) /
          (r - rh * κ ^ 2) +
        (-1 / (rh * (1 - κ ^ 2))) *
          (Alm - 2 * Complex.I * s * rh * ω +
            (2 * m ^ 2 * κ ^ 2 - 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
            (-2 + 5 * κ ^ 2 + 4 * κ ^ 4 + κ ^ 6) * (rh ^ 2 * ω ^ 2 / (1 - κ ^ 2) ^ 2)) /
          (r - rh) +
        (m ^ 2 * κ ^ 2 / (1 - κ ^ 2) ^ 2 -
            2 * rh * ω * m * κ ^ 3 * (1 + κ ^ 2) / (1 - κ ^ 2) ^ 2 +
            (rh * ω * κ ^ 2 * (1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 -
            (Complex.I * s / (1 - κ ^ 2)) * (m * κ - rh * ω * κ ^ 2 * (1 + κ ^ 2))) /
          (r - rh * κ ^ 2) ^ 2 +
        (m ^ 2 * κ ^ 2 / (1 - κ ^ 2) ^ 2 -
            2 * rh * ω * m * κ * (1 + κ ^ 2) / (1 - κ ^ 2) ^ 2 +
            (rh * ω * (1 + κ ^ 2) / (1 - κ ^ 2)) ^ 2 +
            (Complex.I * s / (1 - κ ^ 2)) * (m * κ - rh * ω * (1 + κ ^ 2))) /
          (r - rh) ^ 2 +
        ω ^ 2 := by
  have hM : M = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
  rw [ha, hM]
  set d0 : ℂ := r - rh * κ ^ 2
  set d1 : ℂ := r - rh
  have hd0 : d0 ≠ 0 := hrc
  have hd1 : d1 ≠ 0 := hrh
  have hfac : r ^ 2 - 2 * (rh * (1 + κ ^ 2) / 2) * r + (κ * rh) ^ 2 = d0 * d1 := by
    dsimp only [d0, d1]; ring
  rw [hfac]
  change _ / (d0 * d1) = _ / d0 + _ / d1 + _ / d0 ^ 2 + _ / d1 ^ 2 + ω ^ 2
  field_simp [hrh0, h1κ, hd0, hd1]
  dsimp only [d0, d1]
  ring

/-- Helper packing the complexified sub-extremal `κ`-identities for Boyer–Lindquist proofs. -/
theorem kerr_complex_κ_setup {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    let rh := outerHorizonRadius M a
    let κ := kerrSpinRatio M a
    (rh : ℂ) ≠ 0 ∧ (1 - (κ : ℂ) ^ 2 ≠ 0) ∧ (1 + (κ : ℂ) ^ 2 ≠ 0) ∧
      ((a : ℂ) = κ * rh) ∧ (2 * (M : ℂ) = rh * (1 + κ ^ 2)) ∧
      ((innerHorizonRadius M a : ℂ) = rh * κ ^ 2) := by
  intro rh κ
  have hrh : rh ≠ 0 := (outerHorizonRadius_pos hM a).ne'
  have hκ_lt : κ ^ 2 < 1 := by
    have hM_lt := mass_lt_outerHorizonRadius hM ha
    have hlt : |a| < rh := ha.trans hM_lt
    have hrh_pos : 0 < rh := outerHorizonRadius_pos hM a
    rw [← abs_of_pos hrh_pos] at hlt
    have hsq : a ^ 2 < rh ^ 2 := sq_lt_sq.mpr hlt
    dsimp only [κ]; rw [kerrSpinRatio_apply, div_pow]
    exact (div_lt_one (sq_pos_of_ne_zero hrh)).mpr hsq
  have h1κ : 1 - κ ^ 2 ≠ 0 := by linarith
  have hκ2 : 1 + κ ^ 2 ≠ 0 := by positivity
  have ha_eq : a = κ * rh := by
    change a = (a / rh) * rh
    field_simp [hrh]
  have h2M := two_mul_mass_eq hM ha
  have hrc := innerHorizonRadius_eq_kappa_sq hM ha
  refine ⟨Complex.ofReal_ne_zero.mpr hrh, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h1κ
  · exact_mod_cast hκ2
  · exact_mod_cast ha_eq
  · exact_mod_cast h2M
  · exact_mod_cast hrc

/-- Exact equivalence (`eq:GenConfHeun`–`eq:coeff_C`, `L576–L585`): dividing the radial
Teukolsky ODE `teukolskyRadialComplexOp` by `Δ(r)` is equivalent on `S \ {r_c, r_h}` to
`IsGenericCheSolOn (teukolskyCheCoeffs rh κ s m ω Alm) R S`. -/
theorem teukolskyRadialComplexOp_eq_zero_iff_genericChe {M a s m : ℝ} (hM : 0 < M) (ha : |a| < M)
    (ω Alm : ℂ) (R : ℂ → ℂ) (S : Set ℂ) :
    (∀ r ∈ S \ {(innerHorizonRadius M a : ℂ), (outerHorizonRadius M a : ℂ)},
      DifferentiableAt ℂ R r ∧ DifferentiableAt ℂ (deriv R) r ∧
        teukolskyRadialComplexOp M a s m ω Alm R r = 0) ↔
      IsGenericCheSolOn (teukolskyCheCoeffs (outerHorizonRadius M a)
        (kerrSpinRatio M a) s m ω Alm) R S := by
  set rh := outerHorizonRadius M a
  set κ := kerrSpinRatio M a
  obtain ⟨hrh0, h1κ, _, ha_eq, h2M, hrc_eq⟩ := kerr_complex_κ_setup hM ha
  rw [isGenericCheSolOn_iff]
  simp only [ODE.isSecondOrderLinearODESolOn_iff, teukolskyCheCoeffs_y₀, teukolskyCheCoeffs_y₁,
    teukolskyCheCoeffs_A₀, teukolskyCheCoeffs_A₁, teukolskyCheCoeffs_B₀, teukolskyCheCoeffs_B₁,
    teukolskyCheCoeffs_C₀, teukolskyCheCoeffs_C₁, teukolskyCheCoeffs_D, teukolskyCheCoeffs_E]
  rw [hrc_eq]
  refine forall₂_congr fun r hr ↦ ?_
  have hrc_ne : r - (rh : ℂ) * κ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr.2 (Or.inl h)
  have hrh_ne : r - (rh : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hr.2 (Or.inr h)
  have hΔ_eq : r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 = (r - (rh : ℂ) * κ ^ 2) * (r - rh) := by
    have hM_eq : (M : ℂ) = rh * (1 + κ ^ 2) / 2 := by linear_combination (1 / 2 : ℂ) * h2M
    rw [ha_eq, hM_eq]; ring
  have hΔ_ne : r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2 ≠ 0 := by
    rw [hΔ_eq]; exact mul_ne_zero hrc_ne hrh_ne
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hp1 := radial_che_p1_alg (s := (s : ℂ)) hrc_ne hrh_ne ha_eq h2M
  have hp0 := radial_che_p0_alg (m := (m : ℂ)) (ω := ω) (Alm := Alm) (s := (s : ℂ))
    hrh0 h1κ hrc_ne hrh_ne ha_eq h2M
  have h_eq :
      1 * deriv (deriv R) r +
          ((1 + (s : ℂ)) / (r - rh * κ ^ 2) + (1 + (s : ℂ)) / (r - rh) + 0) * deriv R r +
          (teukolskyCheC rh κ s m ω Alm false / (r - rh * κ ^ 2) +
            teukolskyCheC rh κ s m ω Alm true / (r - rh) +
            teukolskyCheB rh κ s m ω false / (r - rh * κ ^ 2) ^ 2 +
            teukolskyCheB rh κ s m ω true / (r - rh) ^ 2 + ω ^ 2) * R r =
        (1 / (r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2)) *
          teukolskyRadialComplexOp M a s m ω Alm R r := by
    rw [teukolskyRadialComplexOp_apply]
    dsimp only
    simp only [one_mul, add_zero, teukolskyCheC_false, teukolskyCheC_true,
      teukolskyCheB_false, teukolskyCheB_true]
    rw [← hp1, ← hp0]
    set Δ : ℂ := r ^ 2 - 2 * (M : ℂ) * r + (a : ℂ) ^ 2
    have hΔ' : Δ ≠ 0 := hΔ_ne
    field_simp [hΔ']
  rw [h_eq, mul_eq_zero, or_iff_right (one_div_ne_zero hΔ_ne)]

/-- Bridge connecting `teukolskyRadialOp` on `ℝ → ℂ` to `IsGenericCheSolOn`: if `R` agrees
with a holomorphic function `R_C : ℂ → ℂ` on an open domain `S ⊆ ℂ` containing the real interval
`I ⊆ ℝ \ {r_c, r_h}`, then `teukolskyRadialOp` vanishes on `I` whenever `R_C` satisfies
`IsGenericCheSolOn (teukolskyCheCoeffs ...) R_C S`. -/
theorem tauCeti_teukolskyRadialOp_eq_zero_of_genericChe {M a s m ω : ℝ} (hM : 0 < M)
    (ha : |a| < M) (Alm : ℂ) {R : ℝ → ℂ} {R_C : ℂ → ℂ} {I : Set ℝ} {S : Set ℂ}
    (hS : IsOpen S) (hIS : ∀ r ∈ I, (r : ℂ) ∈ S) (hEq : ∀ r : ℝ, R r = R_C (r : ℂ))
    (hChe : IsGenericCheSolOn
      (teukolskyCheCoeffs (outerHorizonRadius M a) (kerrSpinRatio M a) s m (ω : ℂ) Alm)
      R_C S) :
    ∀ r ∈ I, kerrHorizonPoly M a r ≠ 0 →
      teukolskyRadialOp M a s m ω (Alm + ((a ^ 2 * ω ^ 2 - 2 * a * m * ω : ℝ) : ℂ))
        R r = 0 := by
  intro r hrI hΔ
  have ha2 : a ^ 2 ≤ M ^ 2 := (sq_lt_sq.mpr (by rwa [abs_of_pos hM])).le
  have hrc_rh : (r : ℂ) ∉ ({(innerHorizonRadius M a : ℂ),
      (outerHorizonRadius M a : ℂ)} : Set ℂ) := by
    rintro (hc | hh)
    · have hrc : r = innerHorizonRadius M a := Complex.ofReal_injective hc
      exact hΔ (hrc ▸ kerrHorizonPoly_innerHorizonRadius ha2)
    · have hrh : r = outerHorizonRadius M a := Complex.ofReal_injective hh
      exact hΔ (hrh ▸ kerrHorizonPoly_outerHorizonRadius ha2)
  have hmem : (r : ℂ) ∈ S \
      {(innerHorizonRadius M a : ℂ), (outerHorizonRadius M a : ℂ)} :=
    ⟨hIS r hrI, hrc_rh⟩
  have hC := (teukolskyRadialComplexOp_eq_zero_iff_genericChe hM ha (ω : ℂ) Alm R_C S).mpr hChe
    (r : ℂ) hmem
  have hS0 : IsOpen (S \ {(innerHorizonRadius M a : ℂ),
      (outerHorizonRadius M a : ℂ)}) :=
    hS.sdiff (Set.toFinite _).isClosed
  have hd1 : deriv R r = deriv R_C (r : ℂ) := by
    have h1 := (hC.1.hasDerivAt.comp_ofReal (e := R_C)).deriv
    simpa only [funext hEq] using h1
  have hd_ev : deriv R =ᶠ[𝓝 r] fun t : ℝ ↦ deriv R_C (t : ℂ) := by
    have hpre : (fun t : ℝ ↦ (t : ℂ)) ⁻¹' (S \ {(innerHorizonRadius M a : ℂ),
        (outerHorizonRadius M a : ℂ)}) ∈ 𝓝 r :=
      (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hS0.mem_nhds hmem))
    filter_upwards [hpre] with t ht
    have hCt := ((teukolskyRadialComplexOp_eq_zero_iff_genericChe hM ha (ω : ℂ) Alm R_C S).mpr
      hChe (t : ℂ) ht).1
    simpa only [funext hEq] using (hCt.hasDerivAt.comp_ofReal (e := R_C)).deriv
  have hd2 : deriv (deriv R) r = deriv (deriv R_C) (r : ℂ) := by
    rw [hd_ev.deriv_eq]
    exact (hC.2.1.hasDerivAt.comp_ofReal (e := deriv R_C)).deriv
  rw [← radialTeukolskyPaperOp_eq_tauCeti hΔ, radialTeukolskyPaperOp_apply,
    hEq r, hd1, hd2]
  have heq_op : (kerrHorizonPoly M a r : ℂ) * deriv (deriv R_C) (r : ℂ) +
      2 * ((s : ℂ) + 1) * ((r : ℂ) - M) * deriv R_C (r : ℂ) +
      (2 * Complex.I * s * ω * r - (a : ℂ) ^ 2 * ω ^ 2 - Alm +
        (((ω : ℂ) * kerrSigmaZero a r) ^ 2 - 4 * (M : ℂ) * a * m * ω * r + (a : ℂ) ^ 2 * m ^ 2 +
          2 * Complex.I * s *
            ((a : ℂ) * m * (r - M) - M * ω * ((r : ℂ) ^ 2 - a ^ 2))) /
          (kerrHorizonPoly M a r : ℂ)) * R_C (r : ℂ) =
      teukolskyRadialComplexOp M a s m (ω : ℂ) Alm R_C (r : ℂ) := by
    simp only [teukolskyRadialComplexOp_apply, kerrHorizonPoly_apply, kerrSigmaZero_apply,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  rw [heq_op, hC.2.2]

/-- Counterexample refuting the printed `eq:coeff_C` (`L584–L585`): at sub-extremal Kerr
`(M, a) = (5, 3)` (`r_h = 9, κ = 1/3`) and `(s, m, ω, A_{lm}, r) = (-2, 2, 1/3, 5, 10)`, the
printed partial-fraction term `C_0^{\mathrm{pr}}/(r - r_c) + C_1^{\mathrm{pr}}/(r - r_h)`
disagrees with the actual radial Teukolsky potential divided by `Δ`. -/
theorem eq585_printed_C_counterexample :
    let rh : ℂ := 9
    let κ : ℂ := 1 / 3
    let M : ℂ := rh * (1 + κ ^ 2) / 2
    let a : ℂ := κ * rh
    let s : ℂ := -2
    let m : ℂ := 2
    let ω : ℂ := 1 / 3
    let Alm : ℂ := 5
    let r : ℂ := 10
    let Δ : ℂ := r ^ 2 - 2 * M * r + a ^ 2
    let printedC : ℕ → ℂ := fun i ↦
      ((-1) ^ i / (rh * (1 - κ ^ 2))) *
        (Alm - 2 * Complex.I * s * κ ^ (2 - 2 * i) * rh * ω +
          (2 * m ^ 2 * κ ^ 2 + 2 * m * κ * rh * ω * (1 + κ ^ 2) ^ 2) / (1 - κ ^ 2) ^ 2 +
          (-((1 : ℂ) + i) - (4 - 9 * (i : ℂ)) * κ ^ 2 - (5 - 9 * (i : ℂ)) * κ ^ 4 +
              (2 - (i : ℂ)) * κ ^ 6) *
            κ ^ (2 * (1 - i)) * rh ^ 2 * ω ^ 2 / (1 - κ) ^ 2)
    (2 * Complex.I * s * ω * r - a ^ 2 * ω ^ 2 - Alm +
        ((ω * (r ^ 2 + a ^ 2)) ^ 2 - 4 * M * a * m * ω * r + a ^ 2 * m ^ 2 +
          2 * Complex.I * s * (a * m * (r - M) - M * ω * (r ^ 2 - a ^ 2))) / Δ) / Δ ≠
      printedC 0 / (r - rh * κ ^ 2) + printedC 1 / (r - rh) +
        teukolskyCheB 9 (1 / 3) (-2) 2 (1 / 3) false / (r - rh * κ ^ 2) ^ 2 +
        teukolskyCheB 9 (1 / 3) (-2) 2 (1 / 3) true / (r - rh) ^ 2 + ω ^ 2 := by
  intro rh κ M a s m ω Alm r Δ printedC heq
  have hre := congrArg Complex.re heq
  dsimp only [rh, κ, M, a, s, m, ω, Alm, r, Δ, printedC] at hre
  rw [teukolskyCheB_false, teukolskyCheB_true] at hre
  simp only [Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.div_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at hre
  norm_num [Complex.normSq] at hre

end Papers.arxiv_2411_19740
