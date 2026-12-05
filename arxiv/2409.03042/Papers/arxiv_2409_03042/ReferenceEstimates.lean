module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.NonlinearBounds
public import Papers.arxiv_2409_03042.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reference Solution A Priori Energy and Time-Derivative Estimates

This module formalizes Section 3.1 (`\subsection{Estimates for reference solutions}`,
`09-03.tex:347-445`) of `arXiv:2409.03042v1`:

* `Papers.«arxiv-2409.03042».bardina_energy_decay` and
  `Papers.«arxiv-2409.03042».nsAlpha_energy_decay`: exponential decay to the absorbing ball
  $M_1$ (`Lemma \ref{lem1}`, first inequality, `09-03.tex:352-357`).
* `Papers.«arxiv-2409.03042».bardina_dissipation_integral_bound`,
  `Papers.«arxiv-2409.03042».nsAlpha_dissipation_integral_bound`,
  `Papers.«arxiv-2409.03042».bardina_da_integral_bound`, and
  `Papers.«arxiv-2409.03042».nsAlpha_da_integral_bound`: local-in-time integrated
  enstrophy/dissipation bounds (`Lemma \ref{lem1}`, `\eqref{inttT}`, `09-03.tex:360`, and its
  factor-$1/2$ consequence on $\int_t^{t+T} \|Au\|^2$).
* `Papers.«arxiv-2409.03042».bardina_time_deriv_integral_bound`: integrated $L^2$ time-derivative
  bound for the simplified Bardina reference solution (`Lemma \ref{lem3}`, `09-03.tex:386-390`).
* `Papers.«arxiv-2409.03042».nsAlpha_time_deriv_integral_bound`: integrated $L^2$ time-derivative
  bound for the Navier–Stokes-$\alpha$ reference solution (`Lemma \ref{lem7}`,
  `09-03.tex:416-424`, with the $c^4$ coefficient used in `Theorem \ref{teoNSalpha}` at
  `09-03.tex:550-552` and `665-667`).

## Source correspondence

* `Lemma \ref{lem1}` (`09-03.tex:350-381`): `bardina_energy_decay`, `nsAlpha_energy_decay`,
  `bardina_dissipation_integral_bound`, `nsAlpha_dissipation_integral_bound`,
  `bardina_da_integral_bound`, `nsAlpha_da_integral_bound`.
* `Lemma \ref{lem3}` (`09-03.tex:386-411`): `bardina_time_deriv_integral_bound`.
* `Lemma \ref{lem7}` (`09-03.tex:416-444`): `nsAlpha_time_deriv_integral_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

/-! ### 1. Shared energy balance and Lemma 1 (`\ref{lem1}`) -/

private theorem mode_energy_identity {L ν α : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (N : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hN : innerModesH L N (u.embed hL zero_le_two) = 0)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        N k j = f.hat k j) :
    innerH L u_t (u.embed hL zero_le_two) + α ^ 2 * innerH L u_t (stokesOp L u) +
      ν * (normVSq L (u.embed hL one_le_two) + α ^ 2 * normDASq L u) =
      innerH L f (u.embed hL zero_le_two) := by
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      modeVecInner (u_t.hat k) (u.hat k) +
        α ^ 2 * (cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k)) +
        ν * (cubeFreqSq L k * modeVecNormSq (u.hat k)) +
        ν * α ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)) +
        modeVecInner (N k) (u.hat k) =
      modeVecInner (f.hat k) (u.hat k) := fun k ↦ by
    simp only [modeVecInner_def, modeVecNormSq_def]
    have hsum : ∀ j : Fin 3,
        (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re +
          α ^ 2 * (cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re) +
          ν * (cubeFreqSq L k * ‖u.hat k j‖ ^ 2) +
          ν * α ^ 2 * (cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2) +
          (N k j * starRingEnd ℂ (u.hat k j)).re =
        (f.hat k j * starRingEnd ℂ (u.hat k j)).re := fun j ↦ by
      have hm := congrArg (fun z : ℂ ↦ (z * starRingEnd ℂ (u.hat k j)).re) (hpde k j)
      simp only [add_mul, Complex.add_re] at hm
      have h1 : (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j *
          starRingEnd ℂ (u.hat k j)).re =
          (1 + α ^ 2 * cubeFreqSq L k) * (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have h2 : (((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j *
          starRingEnd ℂ (u.hat k j)).re =
          (ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)) * ‖u.hat k j‖ ^ 2 := by
        rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [h1, h2] at hm
      linarith
    calc ∑ j : Fin 3, (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re +
          α ^ 2 * (cubeFreqSq L k * ∑ j : Fin 3, (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re) +
          ν * (cubeFreqSq L k * ∑ j : Fin 3, ‖u.hat k j‖ ^ 2) +
          ν * α ^ 2 * (cubeFreqSq L k ^ 2 * ∑ j : Fin 3, ‖u.hat k j‖ ^ 2) +
          ∑ j : Fin 3, (N k j * starRingEnd ℂ (u.hat k j)).re
        = ∑ j : Fin 3, ((u_t.hat k j * starRingEnd ℂ (u.hat k j)).re +
            α ^ 2 * (cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re) +
            ν * (cubeFreqSq L k * ‖u.hat k j‖ ^ 2) +
            ν * α ^ 2 * (cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2) +
            (N k j * starRingEnd ℂ (u.hat k j)).re) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ j : Fin 3, (f.hat k j * starRingEnd ℂ (u.hat k j)).re :=
          Finset.sum_congr rfl fun j _ ↦ hsum j
  have hembed0 : (u.embed hL zero_le_two).hat = u.hat := by ext k j; rfl
  have hembed1 : (u.embed hL one_le_two).hat = u.hat := by ext k j; rfl
  have hs1 : Summable fun k ↦ modeVecInner (u_t.hat k) (u.hat k) := by
    have h := summable_innerSobolev u_t (u.embed hL zero_le_two)
    simpa only [Real.rpow_zero, one_mul, hembed0] using h
  have hs2 : Summable fun k ↦ α ^ 2 * (cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k)) := by
    have h := (summable_innerSobolev u_t (stokesOp L u)).mul_left (α ^ 2)
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_zero, one_mul, modeVecInner_def, stokesOp_hat, map_mul,
      Complex.conj_ofReal]
    have hm : ∀ j : Fin 3, (u_t.hat k j * ((cubeFreqSq L k : ℂ) *
        starRingEnd ℂ (u.hat k j))).re =
        cubeFreqSq L k * (u_t.hat k j * starRingEnd ℂ (u.hat k j)).re := fun j ↦ by
      have ha : u_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (u.hat k j)) =
          (cubeFreqSq L k : ℂ) * (u_t.hat k j * starRingEnd ℂ (u.hat k j)) := by ring
      rw [ha, Complex.re_ofReal_mul]
    simp_rw [hm, ← Finset.mul_sum]
  have hs3 : Summable fun k ↦ ν * (cubeFreqSq L k * modeVecNormSq (u.hat k)) := by
    have h := ((u.embed hL one_le_two).summable_sobolev).mul_left ν
    simpa only [Real.rpow_one, hembed1] using h
  have hs4 : Summable fun k ↦ ν * α ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)) := by
    have h := u.summable_sobolev.mul_left (ν * α ^ 2)
    simpa only [Real.rpow_two] using h
  have hsf : Summable fun k ↦ modeVecInner (f.hat k) (u.hat k) := by
    have h := summable_innerSobolev f (u.embed hL zero_le_two)
    simpa only [Real.rpow_zero, one_mul, hembed0] using h
  have hsN : Summable fun k ↦ modeVecInner (N k) (u.hat k) := by
    have hsub := hsf.sub (((hs1.add hs2).add hs3).add hs4)
    refine Summable.congr hsub fun k ↦ ?_
    linarith [hpt k]
  have htsum :
      (∑' k, modeVecInner (u_t.hat k) (u.hat k)) +
        (∑' k, α ^ 2 * (cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k))) +
        (∑' k, ν * (cubeFreqSq L k * modeVecNormSq (u.hat k))) +
        (∑' k, ν * α ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) +
        (∑' k, modeVecInner (N k) (u.hat k)) =
      ∑' k, modeVecInner (f.hat k) (u.hat k) := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3,
      ← ((hs1.add hs2).add hs3).tsum_add hs4,
      ← (((hs1.add hs2).add hs3).add hs4).tsum_add hsN]
    exact tsum_congr hpt
  have hN0 : ∑' k, modeVecInner (N k) (u.hat k) = 0 := by
    rw [innerModesH_def] at hN
    exact (mul_eq_zero.mp hN).resolve_left (pow_ne_zero 3 hL.ne')
  rw [hN0, add_zero] at htsum
  have hA : innerH L u_t (stokesOp L u) =
      L ^ 3 * ∑' k, cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k) := by
    simp only [innerH_def, innerSobolev_def, Real.rpow_zero, one_mul, modeVecInner_def,
      stokesOp_hat, map_mul, Complex.conj_ofReal]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : u_t.hat k j * ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (u.hat k j)) =
        (cubeFreqSq L k : ℂ) * (u_t.hat k j * starRingEnd ℂ (u.hat k j)) := by ring
    rw [ha, Complex.re_ofReal_mul]
  have h0 : innerH L u_t (u.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (u_t.hat k) (u.hat k) := by
    simp [innerH_def, innerSobolev_def, hembed0]
  have hf0 : innerH L f (u.embed hL zero_le_two) =
      L ^ 3 * ∑' k, modeVecInner (f.hat k) (u.hat k) := by
    simp [innerH_def, innerSobolev_def, hembed0]
  have hV : normVSq L (u.embed hL one_le_two) =
      L ^ 3 * ∑' k, cubeFreqSq L k * modeVecNormSq (u.hat k) := by
    simp [normVSq_def, normSobolevSq_def, hembed1]
  have hDA : normDASq L u =
      L ^ 3 * ∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k) := by
    simp [normDASq_def, normSobolevSq_def]
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left] at htsum
  rw [h0, hA, hV, hDA, hf0]
  calc L ^ 3 * ∑' k, modeVecInner (u_t.hat k) (u.hat k) +
        α ^ 2 * (L ^ 3 * ∑' k, cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k)) +
        ν * (L ^ 3 * ∑' k, cubeFreqSq L k * modeVecNormSq (u.hat k) +
          α ^ 2 * (L ^ 3 * ∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)))
      = L ^ 3 * ((∑' k, modeVecInner (u_t.hat k) (u.hat k)) +
          α ^ 2 * (∑' k, cubeFreqSq L k * modeVecInner (u_t.hat k) (u.hat k)) +
          ν * (∑' k, cubeFreqSq L k * modeVecNormSq (u.hat k)) +
          ν * α ^ 2 * (∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) := by ring
    _ = L ^ 3 * ∑' k, modeVecInner (f.hat k) (u.hat k) := by rw [htsum]

private theorem forcing_inner_le {L ν : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (f : VVelField L 0) (u : VVelField L 2) :
    innerH L f (u.embed hL zero_le_two) ≤
      (1 / (2 * ν * lambda1 L)) * normHSq L f + (ν / 2) * normVSq L (u.embed hL one_le_two) := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hcs := (le_abs_self _).trans (abs_innerSobolev_le hL.le 0 f (u.embed hL zero_le_two))
  have hpoin := poincare_H_le_V hL (u.embed hL one_le_two)
  have heq : (u.embed hL one_le_two).embed hL zero_le_one = u.embed hL zero_le_two := by
    ext k j; rfl
  rw [heq] at hpoin
  have hsqrt : Real.sqrt (normHSq L (u.embed hL zero_le_two)) ≤
      Real.sqrt ((lambda1 L)⁻¹) * Real.sqrt (normVSq L (u.embed hL one_le_two)) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr hlam.le)]
    exact Real.sqrt_le_sqrt hpoin
  set x := Real.sqrt (normHSq L f)
  set y := Real.sqrt (normVSq L (u.embed hL one_le_two))
  have hx2 : x ^ 2 = normHSq L f := Real.sq_sqrt (normHSq_nonneg hL.le f)
  have hy2 : y ^ 2 = normVSq L (u.embed hL one_le_two) :=
    Real.sq_sqrt (normVSq_nonneg hL.le (u.embed hL one_le_two))
  have hyoung : 0 ≤ ((1 / Real.sqrt (ν * lambda1 L)) * x - Real.sqrt ν * y) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt ((lambda1 L)⁻¹) * x * y ≤
      (1 / (2 * ν * lambda1 L)) * x ^ 2 + (ν / 2) * y ^ 2 := by
    have h2 : (1 / Real.sqrt (ν * lambda1 L)) * Real.sqrt ν = Real.sqrt ((lambda1 L)⁻¹) := by
      rw [Real.sqrt_mul hν.le, Real.sqrt_inv, one_div, mul_inv]
      have hne : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
      calc (Real.sqrt ν)⁻¹ * (Real.sqrt (lambda1 L))⁻¹ * Real.sqrt ν
          = ((Real.sqrt ν)⁻¹ * Real.sqrt ν) * (Real.sqrt (lambda1 L))⁻¹ := by ring
        _ = (Real.sqrt (lambda1 L))⁻¹ := by rw [inv_mul_cancel₀ hne, one_mul]
    have h3 : (1 / Real.sqrt (ν * lambda1 L)) ^ 2 = 1 / (ν * lambda1 L) := by
      rw [one_div, inv_pow, Real.sq_sqrt (mul_pos hν hlam).le, one_div]
    have h4 : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
    have h5 : 2 * ((1 / Real.sqrt (ν * lambda1 L)) * x) * (Real.sqrt ν * y) =
        2 * (Real.sqrt ((lambda1 L)⁻¹) * x * y) := by
      calc 2 * ((1 / Real.sqrt (ν * lambda1 L)) * x) * (Real.sqrt ν * y)
          = 2 * (((1 / Real.sqrt (ν * lambda1 L)) * Real.sqrt ν) * x * y) := by ring
        _ = 2 * (Real.sqrt ((lambda1 L)⁻¹) * x * y) := by rw [h2]
    have hexp : ((1 / Real.sqrt (ν * lambda1 L)) * x - Real.sqrt ν * y) ^ 2 =
        (1 / (ν * lambda1 L)) * x ^ 2 -
          2 * (Real.sqrt ((lambda1 L)⁻¹) * x * y) + ν * y ^ 2 := by
      calc ((1 / Real.sqrt (ν * lambda1 L)) * x - Real.sqrt ν * y) ^ 2
          = (1 / Real.sqrt (ν * lambda1 L)) ^ 2 * x ^ 2 -
              2 * ((1 / Real.sqrt (ν * lambda1 L)) * x) * (Real.sqrt ν * y) +
              Real.sqrt ν ^ 2 * y ^ 2 := by ring
        _ = (1 / (ν * lambda1 L)) * x ^ 2 -
              2 * (Real.sqrt ((lambda1 L)⁻¹) * x * y) + ν * y ^ 2 := by
            rw [h3, h4, h5]
    have hhalf : 2 * ((1 / (2 * ν * lambda1 L)) * x ^ 2) = (1 / (ν * lambda1 L)) * x ^ 2 := by
      field_simp [hν.ne', hlam.ne']
    linarith [hyoung, hexp, hhalf]
  calc innerH L f (u.embed hL zero_le_two)
      ≤ x * Real.sqrt (normHSq L (u.embed hL zero_le_two)) := hcs
    _ ≤ x * (Real.sqrt ((lambda1 L)⁻¹) * y) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = Real.sqrt ((lambda1 L)⁻¹) * x * y := by ring
    _ ≤ (1 / (2 * ν * lambda1 L)) * x ^ 2 + (ν / 2) * y ^ 2 := hprod
    _ = (1 / (2 * ν * lambda1 L)) * normHSq L f + (ν / 2) * normVSq L (u.embed hL one_le_two) := by
        rw [hx2, hy2]

private theorem reference_energy_decay_of_identity {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hinit : u 0 = u₀)
    (hderiv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u s).embed hL one_le_two))
        (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
          α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t)
    (hderiv_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b)
    (hid : ∀ t ≥ 0,
      innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)) +
        ν * (normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t)) =
        innerH L (f t) ((u t).embed hL zero_le_two)) :
    ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        Real.exp (-ν * lambda1 L * t) *
          (normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two)) +
        (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hB_nn : 0 ≤ (1 / (ν * lambda1 L)) * F_sq := by
    have := hf.1; positivity
  have hgron := differential_gronwall_decay (t₀ := 0) (mul_pos hν hlam) hB_nn
    (ξ := fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
      α ^ 2 * normVSq L ((u s).embed hL one_le_two))
    (ξ' := fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
      α ^ 2 * innerH L (u_t s) (stokesOp L (u s))))
    (fun t ht ↦ hderiv t ht)
    (fun a b ha hab ↦ hderiv_int a b ha hab)
    (fun t ht ↦ ?_)
  · intro t ht
    have h1 := hgron t ht
    have h0 : normHSq L ((u 0).embed hL zero_le_two) +
        α ^ 2 * normVSq L ((u 0).embed hL one_le_two) =
        normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two) := by
      rw [hinit]
    have hconst : ((1 / (ν * lambda1 L)) * F_sq) / (ν * lambda1 L) =
        (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq := by
      field_simp [hν.ne', hlam.ne']
    have hexp : -(ν * lambda1 L) * (t - 0) = -ν * lambda1 L * t := by ring
    rw [h0, hconst, hexp] at h1
    exact h1
  · have hstep := hid t ht
    have hfrc := forcing_inner_le hL hν (f t) (u t)
    have hfb := hf.2 t ht
    have hp1 := poincare_H_le_V hL ((u t).embed hL one_le_two)
    have heq : ((u t).embed hL one_le_two).embed hL zero_le_one =
        (u t).embed hL zero_le_two := by ext k j; rfl
    rw [heq] at hp1
    have hp2 := poincare_V_le_DA hL (u t)
    have hpoin_sum :
        lambda1 L * (normHSq L ((u t).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u t).embed hL one_le_two)) ≤
        normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t) := by
      have ha : lambda1 L * normHSq L ((u t).embed hL zero_le_two) ≤
          normVSq L ((u t).embed hL one_le_two) := by
        have := mul_le_mul_of_nonneg_left hp1 hlam.le
        rwa [mul_inv_cancel_left₀ hlam.ne'] at this
      have hb : lambda1 L * normVSq L ((u t).embed hL one_le_two) ≤ normDASq L (u t) := by
        have := mul_le_mul_of_nonneg_left hp2 hlam.le
        rwa [mul_inv_cancel_left₀ hlam.ne'] at this
      have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg α)
      linarith
    have hfb_scaled : (1 / (2 * ν * lambda1 L)) * normHSq L (f t) ≤
        (1 / (2 * ν * lambda1 L)) * F_sq :=
      mul_le_mul_of_nonneg_left hfb (by positivity)
    have htwo : 2 * ((1 / (2 * ν * lambda1 L)) * F_sq) = (1 / (ν * lambda1 L)) * F_sq := by
      field_simp [hν.ne', hlam.ne']
    have hnu_poin : ν * lambda1 L * (normHSq L ((u t).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u t).embed hL one_le_two)) ≤
        ν * (normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t)) := by
      have := mul_le_mul_of_nonneg_left hpoin_sum hν.le
      linarith
    have hV_nonneg : 0 ≤ ν * normVSq L ((u t).embed hL one_le_two) :=
      mul_nonneg hν.le (normVSq_nonneg hL.le _)
    have hDA_nonneg : 0 ≤ ν * (α ^ 2 * normDASq L (u t)) :=
      mul_nonneg hν.le (mul_nonneg (sq_nonneg α) (normDASq_nonneg hL.le _))
    linarith

private theorem reference_sharp_dissipation_integrable {L α : ℝ}
    {u : ℝ → VVelField L 2} (hL : 0 < L)
    (hdissip_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
        α ^ 2 * normDASq L (u s)) volume a b)
    (hda_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun s ↦ normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s))
      volume a b := by
  have heq : (fun s ↦ (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s)) +
      α ^ 2 * normDASq L (u s)) =
      (fun s ↦ normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s)) := by
    ext s; ring
  rw [← heq]
  exact (hdissip_int a b ha hab).add ((hda_int a b ha hab).const_mul (α ^ 2))

private theorem reference_sharp_dissipation_of_identity {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hderiv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u s).embed hL one_le_two))
        (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
          α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t)
    (hderiv_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b)
    (hdissip_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
        α ^ 2 * normDASq L (u s)) volume a b)
    (hda_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b)
    (hid : ∀ t ≥ 0,
      innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)) +
        ν * (normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t)) =
        innerH L (f t) ((u t).embed hL zero_le_two))
    (hM1 : ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        refBoundM1 L ν α hL u₀ F_sq)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T),
      (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s))) ≤
      refBoundM1 L ν α hL u₀ F_sq / ν +
        (T / (ν ^ 2 * lambda1 L)) * F_sq := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hle : t ≤ t + T := by linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (ht.trans (Set.uIcc_of_le hle ▸ hs).1))
    (hderiv_int t (t + T) ht hle)
  have hpt : ∀ s ∈ Set.Icc t (t + T),
      2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t s) (stokesOp L (u s))) +
      ν * (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s)) ≤
      (1 / (ν * lambda1 L)) * F_sq := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht.trans hs.1
    have hstep := hid s hs0
    have hfrc := forcing_inner_le hL hν (f s) (u s)
    have hfb := hf.2 s hs0
    have hfb_scaled : (1 / (2 * ν * lambda1 L)) * normHSq L (f s) ≤
        (1 / (2 * ν * lambda1 L)) * F_sq :=
      mul_le_mul_of_nonneg_left hfb (by positivity)
    have htwo : 2 * ((1 / (2 * ν * lambda1 L)) * F_sq) = (1 / (ν * lambda1 L)) * F_sq := by
      field_simp [hν.ne', hlam.ne']
    linarith
  have hdiss2 := reference_sharp_dissipation_integrable hL hdissip_int hda_int ht hle
  have hint_le :
      (∫ s in t..(t + T),
        (2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
          α ^ 2 * innerH L (u_t s) (stokesOp L (u s))) +
        ν * (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s)))) ≤
      ∫ _ in t..(t + T), ((1 / (ν * lambda1 L)) * F_sq) :=
    intervalIntegral.integral_mono_on hle
      ((hderiv_int t (t + T) ht hle).add (hdiss2.const_mul ν))
      intervalIntegrable_const hpt
  rw [intervalIntegral.integral_add (hderiv_int t (t + T) ht hle) (hdiss2.const_mul ν),
    hftc, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hint_le
  have hE_end : 0 ≤ normHSq L ((u (t + T)).embed hL zero_le_two) +
      α ^ 2 * normVSq L ((u (t + T)).embed hL one_le_two) :=
    add_nonneg (normHSq_nonneg hL.le _) (mul_nonneg (sq_nonneg α) (normVSq_nonneg hL.le _))
  have hE_start := hM1 t ht
  have hsub_t : t + T - t = T := by ring
  rw [hsub_t] at hint_le
  have hnu_int : ν * (∫ s in t..(t + T),
      (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s))) ≤
      refBoundM1 L ν α hL u₀ F_sq + T * ((1 / (ν * lambda1 L)) * F_sq) := by
    linarith
  calc (∫ s in t..(t + T),
        (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s)))
      ≤ (refBoundM1 L ν α hL u₀ F_sq + T * ((1 / (ν * lambda1 L)) * F_sq)) / ν :=
        (le_div_iff₀ hν).mpr (by linarith)
    _ = refBoundM1 L ν α hL u₀ F_sq / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq := by
        field_simp [hν.ne', hlam.ne']

private theorem reference_dissipation_of_identity {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hderiv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u s).embed hL one_le_two))
        (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
          α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t)
    (hderiv_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b)
    (hdissip_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
        α ^ 2 * normDASq L (u s)) volume a b)
    (hda_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b)
    (hid : ∀ t ≥ 0,
      innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)) +
        ν * (normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t)) =
        innerH L (f t) ((u t).embed hL zero_le_two))
    (hM1 : ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        refBoundM1 L ν α hL u₀ F_sq)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T),
      (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s))) ≤
      refBoundM1 L ν α hL u₀ F_sq / ν +
        (T / (ν ^ 2 * lambda1 L)) * F_sq := by
  have hle : t ≤ t + T := by linarith
  have hm := intervalIntegral.integral_mono_on hle
    (hdissip_int t (t + T) ht hle)
    (reference_sharp_dissipation_integrable hL hdissip_int hda_int ht hle) fun s _ ↦ by
      have hda := mul_nonneg (sq_nonneg α) (normDASq_nonneg hL.le (u s))
      linarith
  exact hm.trans (reference_sharp_dissipation_of_identity hL hν hf hderiv hderiv_int hdissip_int
    hda_int hid hM1 ht hT)

private theorem reference_da_integral_of_identity {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0) (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hderiv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((u s).embed hL one_le_two))
        (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
          α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t)
    (hderiv_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b)
    (hdissip_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
        α ^ 2 * normDASq L (u s)) volume a b)
    (hda_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b)
    (hid : ∀ t ≥ 0,
      innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)) +
        ν * (normVSq L ((u t).embed hL one_le_two) + α ^ 2 * normDASq L (u t)) =
        innerH L (f t) ((u t).embed hL zero_le_two))
    (hM1 : ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        refBoundM1 L ν α hL u₀ F_sq)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T), normDASq L (u s)) ≤
      (1 / (2 * α ^ 2)) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hle : t ≤ t + T := by linarith
  have hpt : ∀ s ∈ Set.Icc t (t + T),
      normDASq L (u s) ≤ (1 / (2 * α ^ 2)) *
        (normVSq L ((u s).embed hL one_le_two) + 2 * α ^ 2 * normDASq L (u s)) := fun s _ ↦ by
    have hV := normVSq_nonneg hL.le ((u s).embed hL one_le_two)
    have h1 : normDASq L (u s) = (1 / (2 * α ^ 2)) * (2 * α ^ 2 * normDASq L (u s)) := by
      field_simp [hα2.ne']
    have h2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 1 / (2 * α ^ 2) by positivity)
    linarith
  have hm := intervalIntegral.integral_mono_on hle (hda_int t (t + T) ht hle)
    ((reference_sharp_dissipation_integrable hL hdissip_int hda_int ht hle).const_mul
      (1 / (2 * α ^ 2))) hpt
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (reference_sharp_dissipation_of_identity hL hν hf hderiv hderiv_int hdissip_int hda_int
      hid hM1 ht hT)
    (by positivity))

/-- `Lemma \ref{lem1}` (first inequality, `09-03.tex:352`) for the simplified Bardina system
`\eqref{Bardina1Leray}`. -/
theorem bardina_energy_decay {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsBardinaSol L ν α u₀ f u u_t) :
    ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        Real.exp (-ν * lambda1 L * t) *
          (normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two)) +
        (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq :=
  reference_energy_decay_of_identity hL hν hf hsol.init
    (fun t ht ↦ hsol.energy_deriv hL t ht)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun t ht ↦ mode_energy_identity hL (u t) (u_t t) (f t)
      (bilinearBModes L (u t).hat (u t).hat)
      (bilinearBModes_skew hL (u t) (u t))
      (hsol.pde_mode t ht))

/-- `Lemma \ref{lem1}` (`M_1` uniform bound, `09-03.tex:357`) for the simplified Bardina system. -/
theorem bardina_energy_le_M1 {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsBardinaSol L ν α u₀ f u u_t) :
    ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        refBoundM1 L ν α hL u₀ F_sq := by
  intro t ht
  have hdec := bardina_energy_decay hL hν hf hsol t ht
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hexp : Real.exp (-ν * lambda1 L * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ ν * lambda1 L * t := mul_nonneg (mul_nonneg hν.le hlam.le) ht
    linarith
  have hE0 : 0 ≤ normHSq L (u₀.embed hL zero_le_two) +
      α ^ 2 * normVSq L (u₀.embed hL one_le_two) :=
    add_nonneg (normHSq_nonneg hL.le _) (mul_nonneg (sq_nonneg α) (normVSq_nonneg hL.le _))
  rw [refBoundM1_def]
  nlinarith

/-- `Lemma \ref{lem1}` (`\eqref{inttT}`, `09-03.tex:360`) for the simplified Bardina system. -/
theorem bardina_dissipation_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsBardinaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T),
      (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s))) ≤
      refBoundM1 L ν α hL u₀ F_sq / ν +
        (T / (ν ^ 2 * lambda1 L)) * F_sq :=
  reference_dissipation_of_identity hL hν hf
    (fun s hs ↦ hsol.energy_deriv hL s hs)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun a b ha hab ↦ hsol.dissip_int hL a b ha hab)
    hsol.da_int
    (fun s hs ↦ mode_energy_identity hL (u s) (u_t s) (f s)
      (bilinearBModes L (u s).hat (u s).hat)
      (bilinearBModes_skew hL (u s) (u s))
      (hsol.pde_mode s hs))
    (bardina_energy_le_M1 hL hν hf hsol) ht hT

/-- Sharp factor-$1/2$ integrated $D(A)$-norm bound from `Lemma \ref{lem1}` (`09-03.tex:366-367`)
for the simplified Bardina system `\eqref{Bardina1Leray}`. -/
theorem bardina_da_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsBardinaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T), normDASq L (u s)) ≤
      (1 / (2 * α ^ 2)) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) :=
  reference_da_integral_of_identity hL hν hα hf
    (fun s hs ↦ hsol.energy_deriv hL s hs)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun a b ha hab ↦ hsol.dissip_int hL a b ha hab)
    hsol.da_int
    (fun s hs ↦ mode_energy_identity hL (u s) (u_t s) (f s)
      (bilinearBModes L (u s).hat (u s).hat)
      (bilinearBModes_skew hL (u s) (u s))
      (hsol.pde_mode s hs))
    (bardina_energy_le_M1 hL hν hf hsol) ht hT

/-- `Lemma \ref{lem1}` (first inequality, `09-03.tex:352`) for the Navier–Stokes-$\alpha$ system
`\eqref{NSalpha1Leray}`. -/
theorem nsAlpha_energy_decay {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsNSAlphaSol L ν α u₀ f u u_t) :
    ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        Real.exp (-ν * lambda1 L * t) *
          (normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two)) +
        (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq :=
  reference_energy_decay_of_identity hL hν hf hsol.init
    (fun t ht ↦ hsol.energy_deriv hL t ht)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun t ht ↦ mode_energy_identity hL (u t) (u_t t) (f t)
      (bilinearBTildeModes L (u t).hat
        (((u t).embed hL zero_le_two) + α ^ 2 • stokesOp L (u t)).hat)
      (bilinearBTildeModes_skew hL (u t)
        (((u t).embed hL zero_le_two) + α ^ 2 • stokesOp L (u t)))
      (hsol.pde_mode hL t ht))

/-- `Lemma \ref{lem1}` (`M_1` uniform bound, `09-03.tex:357`) for the Navier–Stokes-$\alpha$
system. -/
theorem nsAlpha_energy_le_M1 {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsNSAlphaSol L ν α u₀ f u u_t) :
    ∀ t ≥ 0,
      normHSq L ((u t).embed hL zero_le_two) + α ^ 2 * normVSq L ((u t).embed hL one_le_two) ≤
        refBoundM1 L ν α hL u₀ F_sq := by
  intro t ht
  have hdec := nsAlpha_energy_decay hL hν hf hsol t ht
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hexp : Real.exp (-ν * lambda1 L * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ ν * lambda1 L * t := mul_nonneg (mul_nonneg hν.le hlam.le) ht
    linarith
  have hE0 : 0 ≤ normHSq L (u₀.embed hL zero_le_two) +
      α ^ 2 * normVSq L (u₀.embed hL one_le_two) :=
    add_nonneg (normHSq_nonneg hL.le _) (mul_nonneg (sq_nonneg α) (normVSq_nonneg hL.le _))
  rw [refBoundM1_def]
  nlinarith

/-- `Lemma \ref{lem1}` (`\eqref{inttT}`, `09-03.tex:360`) for the Navier–Stokes-$\alpha$ system. -/
theorem nsAlpha_dissipation_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsNSAlphaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T),
      (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s))) ≤
      refBoundM1 L ν α hL u₀ F_sq / ν +
        (T / (ν ^ 2 * lambda1 L)) * F_sq :=
  reference_dissipation_of_identity hL hν hf
    (fun s hs ↦ hsol.energy_deriv hL s hs)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun a b ha hab ↦ hsol.dissip_int hL a b ha hab)
    hsol.da_int
    (fun s hs ↦ mode_energy_identity hL (u s) (u_t s) (f s)
      (bilinearBTildeModes L (u s).hat
        (((u s).embed hL zero_le_two) + α ^ 2 • stokesOp L (u s)).hat)
      (bilinearBTildeModes_skew hL (u s)
        (((u s).embed hL zero_le_two) + α ^ 2 • stokesOp L (u s)))
      (hsol.pde_mode hL s hs))
    (nsAlpha_energy_le_M1 hL hν hf hsol) ht hT

/-- Sharp factor-$1/2$ integrated $D(A)$-norm bound from `Lemma \ref{lem1}` (`09-03.tex:366-367`)
for the Navier–Stokes-$\alpha$ system `\eqref{NSalpha1Leray}`. -/
theorem nsAlpha_da_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsNSAlphaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T), normDASq L (u s)) ≤
      (1 / (2 * α ^ 2)) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) :=
  reference_da_integral_of_identity hL hν hα hf
    (fun s hs ↦ hsol.energy_deriv hL s hs)
    (fun a b ha hab ↦ hsol.energy_deriv_int hL a b ha hab)
    (fun a b ha hab ↦ hsol.dissip_int hL a b ha hab)
    hsol.da_int
    (fun s hs ↦ mode_energy_identity hL (u s) (u_t s) (f s)
      (bilinearBTildeModes L (u s).hat
        (((u s).embed hL zero_le_two) + α ^ 2 • stokesOp L (u s)).hat)
      (bilinearBTildeModes_skew hL (u s)
        (((u s).embed hL zero_le_two) + α ^ 2 • stokesOp L (u s)))
      (hsol.pde_mode hL s hs))
    (nsAlpha_energy_le_M1 hL hν hf hsol) ht hT

/-! ### 2. Shared $L^2$ time-derivative norm decomposition -/

private theorem ut_hat_solve {L ν α : ℝ} {u : VVelField L 2} {u_t f : VVelField L 0}
    {N : TauCeti.PDE.Mode3 → Fin 3 → ℂ}
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        N k j = f.hat k j)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    u_t.hat k j =
      -((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j -
        ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j +
        ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j := by
  have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by
    have := cubeFreqSq_nonneg L k; positivity
  have hne : ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hm := congrArg (fun z : ℂ ↦ ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * z) (hpde k j)
  have h1 : ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ *
      (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j) = u_t.hat k j := by
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have h2 : ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ *
      (((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j) =
      ((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j := by
    calc ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ *
          (((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j)
        = (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ *
            ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)) *
            (((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j) := by push_cast; ring
      _ = ((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [mul_add, mul_add, h1, h2] at hm
  linear_combination hm

private theorem summable_helmholtz_nonlinear {L ν α : ℝ}
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (N : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        N k j = f.hat k j) :
    Summable fun k ↦ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (N k) := by
  have hdom : ∀ k : TauCeti.PDE.Mode3,
      (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (N k) ≤
        3 * modeVecNormSq (f.hat k) + 3 * modeVecNormSq (u_t.hat k) +
        3 * (ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) := fun k ↦ by
    simp only [modeVecNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; positivity
    have hN_eq : ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j =
        ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j - u_t.hat k j -
        ((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j := by
      linear_combination ut_hat_solve hpde k j
    set p := ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j‖
    set q := ‖u_t.hat k j‖
    set r := ‖((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j‖
    have htri : ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j‖ ≤ p + q + r := by
      rw [hN_eq]
      calc ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j - u_t.hat k j -
            ((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j‖
          ≤ ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j - u_t.hat k j‖ + r :=
            norm_sub_le _ _
        _ ≤ p + q + r := by
            linarith [norm_sub_le (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j)
              (u_t.hat k j)]
    have hlhs : ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j‖ ^ 2 =
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * ‖N k j‖ ^ 2 := by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, mul_pow]
    have hp : p ^ 2 ≤ ‖f.hat k j‖ ^ 2 := by
      simp only [p, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden,
        mul_pow]
      have hle1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg α) (cubeFreqSq_nonneg L k)])
      have hsq1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr hden.le]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    have hr : r ^ 2 = ν ^ 2 * (cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2) := by
      simp only [r, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have htri2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h3sq : (p + q + r) ^ 2 ≤ 3 * p ^ 2 + 3 * q ^ 2 + 3 * r ^ 2 := by
      nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (r - p)]
    linarith [hlhs, hp, hr]
  have hs_f : Summable fun k ↦ 3 * modeVecNormSq (f.hat k) := by
    have h := f.summable_sobolev.mul_left 3
    simpa only [Real.rpow_zero, one_mul] using h
  have hs_ut : Summable fun k ↦ 3 * modeVecNormSq (u_t.hat k) := by
    have h := u_t.summable_sobolev.mul_left 3
    simpa only [Real.rpow_zero, one_mul] using h
  have hs_u : Summable fun k ↦ 3 * (ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) := by
    have h := u.summable_sobolev.mul_left (3 * ν ^ 2)
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_two]; ring
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _))
    hdom ((hs_f.add hs_ut).add hs_u)

private theorem ut_normHSq_le_three_parts {L ν α : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (N : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        N k j = f.hat k j) :
    normHSq L u_t ≤
      3 * ν ^ 2 * normDASq L u + 3 * helmholtzSmoothedNormHSq L α N + 3 * normHSq L f := by
  have hmode : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ‖u_t.hat k j‖ ^ 2 ≤
        3 * (ν ^ 2 * (cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2)) +
        3 * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * ‖N k j‖ ^ 2) +
        3 * ‖f.hat k j‖ ^ 2 := fun k j ↦ by
    have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; positivity
    set a := ‖((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j‖
    set b := ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j‖
    set c := ‖((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j‖
    have htri : ‖u_t.hat k j‖ ≤ a + b + c := by
      rw [ut_hat_solve hpde k j]
      calc ‖-((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j -
            ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j +
            ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j‖
          ≤ ‖-((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j -
              ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j‖ + c := norm_add_le _ _
        _ ≤ ‖-((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j‖ + b + c := by
            linarith [norm_sub_le (-((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j)
              (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j)]
        _ = a + b + c := by simp [a, b, c]
    have ha : a ^ 2 = ν ^ 2 * (cubeFreqSq L k ^ 2 * ‖u.hat k j‖ ^ 2) := by
      simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hb : b ^ 2 = (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * ‖N k j‖ ^ 2 := by
      simp only [b, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden,
        mul_pow]
    have hc : c ^ 2 ≤ ‖f.hat k j‖ ^ 2 := by
      simp only [c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden,
        mul_pow]
      have hle1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg α) (cubeFreqSq_nonneg L k)])
      have hsq1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr hden.le]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    have htri2 : ‖u_t.hat k j‖ ^ 2 ≤ (a + b + c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h3sq : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    linarith [ha, hb, hc]
  have hk_bound : ∀ k : TauCeti.PDE.Mode3,
      modeVecNormSq (u_t.hat k) ≤
        3 * (ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) +
        3 * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (N k)) +
        3 * modeVecNormSq (f.hat k) := fun k ↦ by
    simp only [modeVecNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hmode k j
  have hs_u : Summable fun k ↦ 3 * (ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) := by
    have h := u.summable_sobolev.mul_left (3 * ν ^ 2)
    refine Summable.congr h fun k ↦ ?_
    simp only [Real.rpow_two]; ring
  have hs_f : Summable fun k ↦ 3 * modeVecNormSq (f.hat k) := by
    have h := f.summable_sobolev.mul_left 3
    simpa only [Real.rpow_zero, one_mul] using h
  have hs_N := summable_helmholtz_nonlinear u u_t f N hpde
  have hs_ut : Summable fun k ↦ modeVecNormSq (u_t.hat k) := by
    have h := u_t.summable_sobolev; simpa only [Real.rpow_zero, one_mul] using h
  have hsum := hs_ut.tsum_le_tsum hk_bound ((hs_u.add (hs_N.mul_left 3)).add hs_f)
  rw [(hs_u.add (hs_N.mul_left 3)).tsum_add hs_f, hs_u.tsum_add (hs_N.mul_left 3),
    tsum_mul_left] at hsum
  have h1 : normHSq L u_t = L ^ 3 * ∑' k, modeVecNormSq (u_t.hat k) := by
    simp [normHSq_def, normSobolevSq_def]
  have h2 : (∑' k, ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) =
      ν ^ 2 * ∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k) := tsum_mul_left
  have h3N : (∑' b, 3 * ((1 + α ^ 2 * cubeFreqSq L b)⁻¹ ^ 2 * modeVecNormSq (N b))) =
      3 * ∑' b, (1 + α ^ 2 * cubeFreqSq L b)⁻¹ ^ 2 * modeVecNormSq (N b) := tsum_mul_left
  have h3f : (∑' b, 3 * modeVecNormSq (f.hat b)) = 3 * ∑' b, modeVecNormSq (f.hat b) :=
    tsum_mul_left
  rw [h2, h3N, h3f] at hsum
  have h4 : normDASq L u = L ^ 3 * ∑' k, cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k) := by
    simp [normDASq_def, normSobolevSq_def]
  have h5 : normHSq L f = L ^ 3 * ∑' k, modeVecNormSq (f.hat k) := by
    simp [normHSq_def, normSobolevSq_def]
  rw [h1, h4, h5, helmholtzSmoothedNormHSq_def]
  have hL3 := mul_le_mul_of_nonneg_left hsum (pow_nonneg hL.le 3)
  linarith

/-! ### 3. Lemma 3 (`\ref{lem3}`, Bardina $\|u_t\|^2$ integral bound) -/

private theorem bardina_pointwise_ut_bound {L ν α : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBModes L u.hat u.hat k j = f.hat k j) :
    normHSq L u_t ≤
      6 * ν ^ 2 * normDASq L u +
        (81 / 256 : ℝ) * (gnConst ^ 16 / ν ^ 6) *
          (normHSq L (u.embed hL zero_le_two) * normVSq L (u.embed hL one_le_two) ^ 4) +
        3 * normHSq L f := by
  have h3 := ut_normHSq_le_three_parts hL u u_t f (bilinearBModes L u.hat u.hat) hpde
  have hgn1 := helmholtz_bilinearB_bound hL hα u
  set E₀ := normHSq L (u.embed hL zero_le_two)
  set E₁ := normVSq L (u.embed hL one_le_two)
  set E₂ := normDASq L u
  have hE₀ : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hE₁ : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hE₂ : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hc_pos : 0 < gnConst := gnConst_pos
  have hhelmsq : 3 * helmholtzSmoothedNormHSq L α (bilinearBModes L u.hat u.hat) ≤
      3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ *
        (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by
    have hnn := helmholtzSmoothedNormHSq_nonneg hL.le α (bilinearBModes L u.hat u.hat)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgn1 2
    rw [Real.sq_sqrt hnn] at hsq
    have hsq1 : Real.sqrt E₁ ^ 2 = E₁ := Real.sq_sqrt hE₁
    have hcalc : (gnConst ^ 2 * Real.sqrt E₀ ^ (1 / 4 : ℝ) * Real.sqrt E₁ *
        Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 =
        gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ *
          (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by
      calc (gnConst ^ 2 * Real.sqrt E₀ ^ (1 / 4 : ℝ) * Real.sqrt E₁ *
            Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2
          = (gnConst ^ 2) ^ 2 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 *
              (Real.sqrt E₁ ^ 2) * (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by ring
        _ = gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ *
              (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by rw [hsq1]; ring
    nlinarith
  have hE2_rpow : (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 = E₂ ^ (3 / 4 : ℝ) := by
    calc (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2
        = (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = Real.sqrt E₂ ^ ((3 / 4 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (Real.sqrt_nonneg _)]
      _ = Real.sqrt E₂ ^ (((2 : ℕ) : ℝ) * (3 / 4 : ℝ)) := by ring_nf
      _ = (Real.sqrt E₂ ^ ((2 : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [Real.rpow_mul (Real.sqrt_nonneg _)]
      _ = E₂ ^ (3 / 4 : ℝ) := by rw [Real.rpow_natCast, Real.sq_sqrt hE₂]
  set X := (4 * ν ^ 2 * E₂) ^ (3 / 4 : ℝ)
  set Y := (3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁) /
    (4 * ν ^ 2) ^ (3 / 4 : ℝ)
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY_nn : 0 ≤ Y := div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hw := Real.geom_mean_le_arith_mean2_weighted
    (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (Real.rpow_nonneg hX_nn (4 / 3 : ℝ)) (Real.rpow_nonneg hY_nn 4) (by norm_num)
  have hXr1 : (X ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) = X := by
    rw [← Real.rpow_mul hX_nn]; norm_num
  have hYr1 : (Y ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = Y := by
    rw [← Real.rpow_mul hY_nn]; norm_num
  have hX43 : X ^ (4 / 3 : ℝ) = 4 * ν ^ 2 * E₂ := by
    dsimp only [X]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hY4 : Y ^ (4 : ℝ) = (81 / 64 : ℝ) * (gnConst ^ 16 / ν ^ 6) * (E₀ * E₁ ^ 4) := by
    dsimp only [Y]
    rw [Real.div_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)]
    have hden : ((4 * ν ^ 2) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = 64 * ν ^ 6 := by
      rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * 4 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; ring
    have h0_pow : ((Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2) ^ (4 : ℕ) = E₀ := by
      calc ((Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2) ^ (4 : ℕ)
          = ((Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ 2 := by
            rw [Real.rpow_natCast]; ring
        _ = (Real.sqrt E₀ ^ ((1 / 4 : ℝ) * ((4 : ℕ) : ℝ))) ^ 2 := by
            rw [← Real.rpow_mul (Real.sqrt_nonneg _)]
        _ = Real.sqrt E₀ ^ 2 := by norm_num
        _ = E₀ := Real.sq_sqrt hE₀
    have hnum : (3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁) ^ (4 : ℝ) =
        81 * gnConst ^ 16 * E₀ * E₁ ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁) ^ (4 : ℕ)
          = 81 * gnConst ^ 16 * (((Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2) ^ (4 : ℕ)) * E₁ ^ 4 := by
            ring
        _ = 81 * gnConst ^ 16 * E₀ * E₁ ^ 4 := by rw [h0_pow]
    rw [hnum, hden]; ring
  have hprod_eq : X * Y =
      3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ *
        (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by
    dsimp only [X, Y]
    rw [Real.mul_rpow (by positivity) hE₂, ← hE2_rpow]
    have hne : (4 * ν ^ 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc (4 * ν ^ 2) ^ (3 / 4 : ℝ) * (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 *
          (3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ / (4 * ν ^ 2) ^ (3 / 4 : ℝ))
        = (3 * gnConst ^ 4 * (Real.sqrt E₀ ^ (1 / 4 : ℝ)) ^ 2 * E₁ / (4 * ν ^ 2) ^ (3 / 4 : ℝ)) *
            (4 * ν ^ 2) ^ (3 / 4 : ℝ) * (Real.sqrt E₂ ^ (3 / 4 : ℝ)) ^ 2 := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hne]
  rw [hXr1, hYr1, hprod_eq, hX43, hY4] at hw
  linarith

/-- `Lemma \ref{lem3}` (`09-03.tex:386-390`): integrated $L^2$ time-derivative bound for the
simplified Bardina system `\eqref{Bardina1Leray}`. -/
theorem bardina_time_deriv_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsBardinaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T), normHSq L (u_t s)) ≤
      (6 * refBoundM1 L ν α hL u₀ F_sq * ν) / α ^ 2 +
        (81 / 256 : ℝ) * ((gnConst ^ 16 * refBoundM1 L ν α hL u₀ F_sq ^ 5 * T) /
          (ν ^ 6 * α ^ 8)) +
        3 * T * (1 + 2 / (α ^ 2 * lambda1 L)) * F_sq := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hle : t ≤ t + T := by linarith
  have hM1 := bardina_energy_le_M1 hL hν hf hsol
  have hdiss := bardina_dissipation_integral_bound hL hν hf hsol ht hT
  set M1 := refBoundM1 L ν α hL u₀ F_sq
  have hM1_nn : 0 ≤ M1 := refBoundM1_nonneg hL u₀ hf.1
  have hpt : ∀ s ∈ Set.Icc t (t + T),
      normHSq L (u_t s) ≤
        (6 * ν ^ 2 / α ^ 2) *
          (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s)) +
        ((81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / (ν ^ 6 * α ^ 8)) + 3 * F_sq) := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht.trans hs.1
    have hpw := bardina_pointwise_ut_bound hL hν hα (u s) (u_t s) (f s) (hsol.pde_mode s hs0)
    have hE := hM1 s hs0
    have hE0_nn := normHSq_nonneg hL.le ((u s).embed hL zero_le_two)
    have hE1_nn := normVSq_nonneg hL.le ((u s).embed hL one_le_two)
    have hE0_le : normHSq L ((u s).embed hL zero_le_two) ≤ M1 := by
      nlinarith [mul_nonneg (sq_nonneg α) hE1_nn]
    have hE1_le : normVSq L ((u s).embed hL one_le_two) ≤ M1 / α ^ 2 := by
      rw [le_div_iff₀ hα2]; nlinarith
    have hprod_le : normHSq L ((u s).embed hL zero_le_two) *
        normVSq L ((u s).embed hL one_le_two) ^ 4 ≤ M1 ^ 5 / α ^ 8 := by
      calc normHSq L ((u s).embed hL zero_le_two) * normVSq L ((u s).embed hL one_le_two) ^ 4
          ≤ M1 * (M1 / α ^ 2) ^ 4 := mul_le_mul hE0_le
            (pow_le_pow_left₀ hE1_nn hE1_le 4) (pow_nonneg hE1_nn 4) hM1_nn
        _ = M1 ^ 5 / α ^ 8 := by ring
    have hc_nn : 0 ≤ (81 / 256 : ℝ) * (gnConst ^ 16 / ν ^ 6) := by
      have := gnConst_pos; positivity
    have hterm2 := mul_le_mul_of_nonneg_left hprod_le hc_nn
    have hDA_le : 6 * ν ^ 2 * normDASq L (u s) ≤
        (6 * ν ^ 2 / α ^ 2) *
          (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s)) := by
      have h1 : 6 * ν ^ 2 * normDASq L (u s) =
          (6 * ν ^ 2 / α ^ 2) * (α ^ 2 * normDASq L (u s)) := by field_simp [hα2.ne']
      nlinarith [mul_le_mul_of_nonneg_left hE1_nn (show 0 ≤ 6 * ν ^ 2 / α ^ 2 by positivity)]
    have hfb := mul_le_mul_of_nonneg_left (hf.2 s hs0) (show (0 : ℝ) ≤ 3 by norm_num)
    have hrhs2 : (81 / 256 : ℝ) * (gnConst ^ 16 / ν ^ 6) * (M1 ^ 5 / α ^ 8) =
        (81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / (ν ^ 6 * α ^ 8)) := by ring
    linarith
  have hint := intervalIntegral.integral_mono_on hle
    (hsol.ut_int t (t + T) ht hle)
    (((hsol.dissip_int hL t (t + T) ht hle).const_mul (6 * ν ^ 2 / α ^ 2)).add
      intervalIntegrable_const)
    hpt
  rw [intervalIntegral.integral_add
    ((hsol.dissip_int hL t (t + T) ht hle).const_mul (6 * ν ^ 2 / α ^ 2))
    intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hint
  have hsub_t : t + T - t = T := by ring
  rw [hsub_t] at hint
  have hdiss_scaled := mul_le_mul_of_nonneg_left hdiss (show 0 ≤ 6 * ν ^ 2 / α ^ 2 by positivity)
  have halg :
      (6 * ν ^ 2 / α ^ 2) * (M1 / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) +
        T * ((81 / 256 : ℝ) * (gnConst ^ 16 * M1 ^ 5 / (ν ^ 6 * α ^ 8)) + 3 * F_sq) =
      (6 * M1 * ν) / α ^ 2 +
        (81 / 256 : ℝ) * ((gnConst ^ 16 * M1 ^ 5 * T) / (ν ^ 6 * α ^ 8)) +
        3 * T * (1 + 2 / (α ^ 2 * lambda1 L)) * F_sq := by
    field_simp [hν.ne', hα2.ne', hlam.ne']
    ring
  linarith

/-! ### 4. Lemma 7 (`\ref{lem7}`, Navier–Stokes-$\alpha$ $\|u_t\|^2$ integral bound) -/

private theorem tsum_sq_add_le_sq_sqrt {x y : TauCeti.PDE.Mode3 → ℝ}
    (hx2 : Summable fun k ↦ x k ^ 2) (hy2 : Summable fun k ↦ y k ^ 2) :
    (∑' k, (x k + y k) ^ 2) ≤
      (Real.sqrt (∑' k, x k ^ 2) + Real.sqrt (∑' k, y k ^ 2)) ^ 2 := by
  set A := Real.sqrt (∑' k, x k ^ 2)
  set B := Real.sqrt (∑' k, y k ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑' k, x k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (x k))
  have hB2 : B ^ 2 = ∑' k, y k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (y k))
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hx0 : ∀ k, x k = 0 := fun k ↦ by
      have hsum0 : (∑' m, x m ^ 2) = 0 := by rw [← hA2, ← hA0]; norm_num
      have hle := hx2.le_tsum k (fun m _ ↦ sq_nonneg (x m))
      rw [hsum0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (x k)))
    have heq : (fun k ↦ (x k + y k) ^ 2) = (fun k ↦ y k ^ 2) := by
      ext k; simp [hx0 k]
    rw [heq, ← hA0, zero_add, hB2]
  · rcases hB_nn.eq_or_lt with hB0 | hBpos
    · have hy0 : ∀ k, y k = 0 := fun k ↦ by
        have hsum0 : (∑' m, y m ^ 2) = 0 := by rw [← hB2, ← hB0]; norm_num
        have hle := hy2.le_tsum k (fun m _ ↦ sq_nonneg (y m))
        rw [hsum0] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (y k)))
      have heq : (fun k ↦ (x k + y k) ^ 2) = (fun k ↦ x k ^ 2) := by
        ext k; simp [hy0 k]
      rw [heq, ← hB0, add_zero, hA2]
    · have hpt : ∀ k, (x k + y k) ^ 2 ≤ (1 + B / A) * x k ^ 2 + (1 + A / B) * y k ^ 2 :=
        fun k ↦ by
          have hsq : 0 ≤ (B * x k - A * y k) ^ 2 := sq_nonneg _
          have h1 : (B / A) * x k ^ 2 + (A / B) * y k ^ 2 - 2 * x k * y k =
              (B * x k - A * y k) ^ 2 / (A * B) := by
            field_simp [hApos.ne', hBpos.ne']; ring
          have hdiv : 0 ≤ (B * x k - A * y k) ^ 2 / (A * B) :=
            div_nonneg hsq (mul_pos hApos hBpos).le
          linarith
      have hs_lhs : Summable fun k ↦ (x k + y k) ^ 2 := by
        refine Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _) hpt
          ((hx2.mul_left (1 + B / A)).add (hy2.mul_left (1 + A / B)))
      have hts := hs_lhs.tsum_le_tsum hpt
        ((hx2.mul_left (1 + B / A)).add (hy2.mul_left (1 + A / B)))
      rw [(hx2.mul_left (1 + B / A)).tsum_add (hy2.mul_left (1 + A / B)),
        tsum_mul_left, tsum_mul_left, ← hA2, ← hB2] at hts
      have hid : (1 + B / A) * A ^ 2 + (1 + A / B) * B ^ 2 = (A + B) ^ 2 := by
        field_simp [hApos.ne', hBpos.ne']; ring
      linarith

private theorem modeVec_sqrt_add_le (a b : Fin 3 → ℂ) :
    Real.sqrt (modeVecNormSq (a + b)) ≤
      Real.sqrt (modeVecNormSq a) + Real.sqrt (modeVecNormSq b) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simp only [modeVecNormSq_def, Pi.add_apply]
  have hcs : (∑ j : Fin 3, ‖a j‖ * ‖b j‖) ^ 2 ≤
      (∑ j : Fin 3, ‖a j‖ ^ 2) * (∑ j : Fin 3, ‖b j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖a j‖) (fun j ↦ ‖b j‖)
  have hsum_le : ∑ j : Fin 3, ‖a j + b j‖ ^ 2 ≤
      (∑ j : Fin 3, ‖a j‖ ^ 2) + 2 * (∑ j : Fin 3, ‖a j‖ * ‖b j‖) +
        (∑ j : Fin 3, ‖b j‖ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a j) (b j)) 2
    linarith
  have hroot : ∑ j : Fin 3, ‖a j‖ * ‖b j‖ ≤
      Real.sqrt (∑ j : Fin 3, ‖a j‖ ^ 2) * Real.sqrt (∑ j : Fin 3, ‖b j‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact hcs
  have hsq1 := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (‖a j‖))
  have hsq2 := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (‖b j‖))
  nlinarith

private theorem normHSq_add_le_sq_sqrt {L : ℝ} (hL : 0 < L) (u v : VVelField L 0) :
    normHSq L (u + v) ≤ (Real.sqrt (normHSq L u) + Real.sqrt (normHSq L v)) ^ 2 := by
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  have hx2 : Summable fun k ↦ modeVecNormSq (u.hat k) := by
    have h := u.summable_sobolev; simpa only [Real.rpow_zero, one_mul] using h
  have hy2 : Summable fun k ↦ modeVecNormSq (v.hat k) := by
    have h := v.summable_sobolev; simpa only [Real.rpow_zero, one_mul] using h
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      modeVecNormSq ((u + v).hat k) ≤
        (Real.sqrt (modeVecNormSq (u.hat k)) + Real.sqrt (modeVecNormSq (v.hat k))) ^ 2 :=
    fun k ↦ by
      have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) (modeVec_sqrt_add_le (u.hat k) (v.hat k)) 2
      rwa [Real.sq_sqrt (modeVecNormSq_nonneg _)] at hm
  have hs_uv : Summable fun k ↦ modeVecNormSq ((u + v).hat k) := by
    have h := (u + v).summable_sobolev; simpa only [Real.rpow_zero, one_mul] using h
  have hs_rhs : Summable fun k ↦
      (Real.sqrt (modeVecNormSq (u.hat k)) + Real.sqrt (modeVecNormSq (v.hat k))) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hx2.mul_left 2).add (hy2.mul_left 2))
    have ha := Real.sq_sqrt (modeVecNormSq_nonneg (u.hat k))
    have hb := Real.sq_sqrt (modeVecNormSq_nonneg (v.hat k))
    nlinarith [sq_nonneg (Real.sqrt (modeVecNormSq (u.hat k)) -
      Real.sqrt (modeVecNormSq (v.hat k)))]
  have hts1 := hs_uv.tsum_le_tsum hpt hs_rhs
  have hts2 := tsum_sq_add_le_sq_sqrt
    (x := fun k ↦ Real.sqrt (modeVecNormSq (u.hat k)))
    (y := fun k ↦ Real.sqrt (modeVecNormSq (v.hat k)))
    (by simpa [Real.sq_sqrt (modeVecNormSq_nonneg _)] using hx2)
    (by simpa [Real.sq_sqrt (modeVecNormSq_nonneg _)] using hy2)
  simp only [Real.sq_sqrt (modeVecNormSq_nonneg _)] at hts2
  rw [normHSq_def, normSobolevSq_def, normHSq_def, normSobolevSq_def, normHSq_def,
    normSobolevSq_def]
  simp only [Real.rpow_zero, one_mul]
  calc L ^ 3 * ∑' k, modeVecNormSq ((u + v).hat k)
      ≤ L ^ 3 * (Real.sqrt (∑' k, modeVecNormSq (u.hat k)) +
          Real.sqrt (∑' k, modeVecNormSq (v.hat k))) ^ 2 :=
        mul_le_mul_of_nonneg_left (hts1.trans hts2) hL3.le
    _ = (Real.sqrt (L ^ 3 * ∑' k, modeVecNormSq (u.hat k)) +
          Real.sqrt (L ^ 3 * ∑' k, modeVecNormSq (v.hat k))) ^ 2 := by
        rw [Real.sqrt_mul hL3.le, Real.sqrt_mul hL3.le]
        have hsq : Real.sqrt (L ^ 3) ^ 2 = L ^ 3 := Real.sq_sqrt hL3.le
        calc L ^ 3 * (Real.sqrt (∑' k, modeVecNormSq (u.hat k)) +
              Real.sqrt (∑' k, modeVecNormSq (v.hat k))) ^ 2
            = Real.sqrt (L ^ 3) ^ 2 * (Real.sqrt (∑' k, modeVecNormSq (u.hat k)) +
                Real.sqrt (∑' k, modeVecNormSq (v.hat k))) ^ 2 := by rw [hsq]
          _ = (Real.sqrt (L ^ 3) * Real.sqrt (∑' k, modeVecNormSq (u.hat k)) +
                Real.sqrt (L ^ 3) * Real.sqrt (∑' k, modeVecNormSq (v.hat k))) ^ 2 := by ring

private theorem ut_sqrt_normHSq_le {L ν α : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (N : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        N k j = f.hat k j) :
    Real.sqrt (normHSq L u_t) ≤
      ν * Real.sqrt (normDASq L u) + Real.sqrt (helmholtzSmoothedNormHSq L α N) +
        Real.sqrt (normHSq L f) := by
  have hL3 : 0 < L ^ 3 := pow_pos hL 3
  have hmode : ∀ (k : TauCeti.PDE.Mode3),
      Real.sqrt (modeVecNormSq (u_t.hat k)) ≤
        ν * (cubeFreqSq L k * Real.sqrt (modeVecNormSq (u.hat k))) +
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ * Real.sqrt (modeVecNormSq (N k)) +
        Real.sqrt (modeVecNormSq (f.hat k)) := fun k ↦ by
    have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; positivity
    let w1 : Fin 3 → ℂ := fun j ↦ -((ν * cubeFreqSq L k : ℝ) : ℂ) * u.hat k j
    let w2 : Fin 3 → ℂ := fun j ↦ -((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * N k j
    let w3 : Fin 3 → ℂ := fun j ↦ ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * f.hat k j
    have heq_vec : u_t.hat k = w1 + w2 + w3 := by
      ext j; simp only [Pi.add_apply, w1, w2, w3, ut_hat_solve hpde k j]; ring
    have hw1 : Real.sqrt (modeVecNormSq w1) =
        ν * (cubeFreqSq L k * Real.sqrt (modeVecNormSq (u.hat k))) := by
      have hm : modeVecNormSq w1 =
          (ν * cubeFreqSq L k) ^ 2 * modeVecNormSq (u.hat k) := by
        simp only [modeVecNormSq_def, w1, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      rw [hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hν.le (cubeFreqSq_nonneg L k))]
      ring
    have hw2 : Real.sqrt (modeVecNormSq w2) =
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ * Real.sqrt (modeVecNormSq (N k)) := by
      have hm : modeVecNormSq w2 =
          (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (N k) := by
        simp only [modeVecNormSq_def, w2, norm_mul, norm_neg, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hden, mul_pow, ← Finset.mul_sum]
      rw [hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hden.le)]
    have hw3 : Real.sqrt (modeVecNormSq w3) ≤ Real.sqrt (modeVecNormSq (f.hat k)) := by
      apply Real.sqrt_le_sqrt
      simp only [modeVecNormSq_def, w3, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hden, mul_pow, ← Finset.mul_sum]
      have hle1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [mul_nonneg (sq_nonneg α) (cubeFreqSq_nonneg L k)])
      have hsq1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr hden.le]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq1
    rw [heq_vec]
    linarith [modeVec_sqrt_add_le (w1 + w2) w3, modeVec_sqrt_add_le w1 w2]
  have hs_N := summable_helmholtz_nonlinear u u_t f N hpde
  let x : TauCeti.PDE.Mode3 → ℝ :=
    fun k ↦ ν * (cubeFreqSq L k * Real.sqrt (modeVecNormSq (u.hat k)))
  let y : TauCeti.PDE.Mode3 → ℝ :=
    fun k ↦ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ * Real.sqrt (modeVecNormSq (N k))
  let z : TauCeti.PDE.Mode3 → ℝ := fun k ↦ Real.sqrt (modeVecNormSq (f.hat k))
  have hx2 : Summable fun k ↦ x k ^ 2 := by
    have h := u.summable_sobolev.mul_left (ν ^ 2)
    refine Summable.congr h fun k ↦ ?_
    dsimp only [x]
    rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (modeVecNormSq_nonneg _)]
  have hy2 : Summable fun k ↦ y k ^ 2 := by
    refine Summable.congr hs_N fun k ↦ ?_
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt (modeVecNormSq_nonneg _)]
  have hz2 : Summable fun k ↦ z k ^ 2 := by
    have h := f.summable_sobolev
    refine Summable.congr h fun k ↦ ?_
    dsimp only [z]
    rw [Real.rpow_zero, one_mul, Real.sq_sqrt (modeVecNormSq_nonneg _)]
  have hxy2 : Summable fun k ↦ (x k + y k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hx2.mul_left 2).add (hy2.mul_left 2))
    nlinarith [sq_nonneg (x k - y k)]
  have hxyz2 : Summable fun k ↦ (x k + y k + z k) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((hxy2.mul_left 2).add (hz2.mul_left 2))
    nlinarith [sq_nonneg ((x k + y k) - z k)]
  have hs_ut : Summable fun k ↦ modeVecNormSq (u_t.hat k) := by
    have h := u_t.summable_sobolev; simpa only [Real.rpow_zero, one_mul] using h
  have hts1 := hs_ut.tsum_le_tsum (fun k ↦ by
    have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmode k) 2
    rwa [Real.sq_sqrt (modeVecNormSq_nonneg _)] at hm) hxyz2
  have hts2 := tsum_sq_add_le_sq_sqrt hxy2 hz2
  have hts3 := tsum_sq_add_le_sq_sqrt hx2 hy2
  have hsum_le : (∑' k, modeVecNormSq (u_t.hat k)) ≤
      (Real.sqrt (∑' k, x k ^ 2) + Real.sqrt (∑' k, y k ^ 2) + Real.sqrt (∑' k, z k ^ 2)) ^ 2 := by
    have hrt3 := Real.sqrt_le_sqrt hts3
    rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt3
    have hsq2 : (Real.sqrt (∑' k, (x k + y k) ^ 2) + Real.sqrt (∑' k, z k ^ 2)) ^ 2 ≤
        (Real.sqrt (∑' k, x k ^ 2) + Real.sqrt (∑' k, y k ^ 2) + Real.sqrt (∑' k, z k ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (by linarith) 2
    linarith [hts1.trans hts2]
  have hx_eq : L ^ 3 * ∑' k, x k ^ 2 = ν ^ 2 * normDASq L u := by
    have heq : (fun k ↦ x k ^ 2) =
        (fun k ↦ ν ^ 2 * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k))) := by
      ext k; dsimp only [x]
      rw [mul_pow, mul_pow, Real.sq_sqrt (modeVecNormSq_nonneg _)]
    rw [heq, tsum_mul_left, normDASq_def, normSobolevSq_def]
    simp only [Real.rpow_two]; ring
  have hy_eq : L ^ 3 * ∑' k, y k ^ 2 = helmholtzSmoothedNormHSq L α N := by
    have heq : (fun k ↦ y k ^ 2) =
        (fun k ↦ (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (N k)) := by
      ext k; dsimp only [y]
      rw [mul_pow, Real.sq_sqrt (modeVecNormSq_nonneg _)]
    rw [heq, helmholtzSmoothedNormHSq_def]
  have hz_eq : L ^ 3 * ∑' k, z k ^ 2 = normHSq L f := by
    have heq : (fun k ↦ z k ^ 2) = (fun k ↦ modeVecNormSq (f.hat k)) := by
      ext k; dsimp only [z]; rw [Real.sq_sqrt (modeVecNormSq_nonneg _)]
    rw [heq, normHSq_def, normSobolevSq_def]
    simp only [Real.rpow_zero, one_mul]
  rw [normHSq_def, normSobolevSq_def]
  simp only [Real.rpow_zero, one_mul]
  rw [Real.sqrt_le_left (by positivity)]
  calc L ^ 3 * ∑' k, modeVecNormSq (u_t.hat k)
      ≤ L ^ 3 * (Real.sqrt (∑' k, x k ^ 2) + Real.sqrt (∑' k, y k ^ 2) +
          Real.sqrt (∑' k, z k ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le hL3.le
    _ = (Real.sqrt (L ^ 3 * ∑' k, x k ^ 2) + Real.sqrt (L ^ 3 * ∑' k, y k ^ 2) +
          Real.sqrt (L ^ 3 * ∑' k, z k ^ 2)) ^ 2 := by
        rw [Real.sqrt_mul hL3.le, Real.sqrt_mul hL3.le, Real.sqrt_mul hL3.le]
        have hsq := Real.sq_sqrt hL3.le
        calc L ^ 3 * (Real.sqrt (∑' k, x k ^ 2) + Real.sqrt (∑' k, y k ^ 2) +
              Real.sqrt (∑' k, z k ^ 2)) ^ 2
            = Real.sqrt (L ^ 3) ^ 2 * (Real.sqrt (∑' k, x k ^ 2) +
                Real.sqrt (∑' k, y k ^ 2) + Real.sqrt (∑' k, z k ^ 2)) ^ 2 := by rw [hsq]
          _ = (Real.sqrt (L ^ 3) * Real.sqrt (∑' k, x k ^ 2) +
                Real.sqrt (L ^ 3) * Real.sqrt (∑' k, y k ^ 2) +
                Real.sqrt (L ^ 3) * Real.sqrt (∑' k, z k ^ 2)) ^ 2 := by ring
    _ = (ν * Real.sqrt (normDASq L u) + Real.sqrt (helmholtzSmoothedNormHSq L α N) +
          Real.sqrt (normHSq L f)) ^ 2 := by
        rw [hx_eq, hy_eq, hz_eq, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le]

private theorem nsAlpha_pointwise_ut_bound {L ν α : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (u : VVelField L 2) (u_t f : VVelField L 0)
    (hpde : ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * u_t.hat k j +
        ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * u.hat k j +
        bilinearBTildeModes L u.hat
          ((u.embed hL zero_le_two) + α ^ 2 • stokesOp L u).hat k j = f.hat k j) :
    normHSq L u_t ≤
      6 * (ν ^ 2 + (gnConst ^ 4 * normVSq L (u.embed hL one_le_two)) / Real.sqrt (lambda1 L)) *
          normDASq L u +
        (3 * gnConst ^ 4 / (Real.sqrt (lambda1 L) * α ^ 4)) *
          (normVSq L (u.embed hL one_le_two) * normHSq L (u.embed hL zero_le_two)) +
        3 * normHSq L f := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  set v := (u.embed hL zero_le_two) + α ^ 2 • stokesOp L u
  have hsqrt_ut := ut_sqrt_normHSq_le hL hν u u_t f (bilinearBTildeModes L u.hat v.hat) hpde
  have hgn4 := helmholtz_bilinearBTilde_bound hL hα u v
  have hv_tri : Real.sqrt (normHSq L v) ≤
      Real.sqrt (normHSq L (u.embed hL zero_le_two)) + α ^ 2 * Real.sqrt (normDASq L u) := by
    have h1 := Real.sqrt_le_sqrt
      (normHSq_add_le_sq_sqrt hL (u.embed hL zero_le_two) (α ^ 2 • stokesOp L u))
    rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hsmul : normHSq L (α ^ 2 • stokesOp L u) = α ^ 4 * normDASq L u := by
      rw [normHSq_def, normSobolevSq_def]
      have heq : (fun k ↦ cubeFreqSq L k ^ (0 : ℝ) *
          modeVecNormSq ((α ^ 2 • stokesOp L u).hat k)) =
          (fun k ↦ α ^ 4 * (cubeFreqSq L k ^ (2 : ℝ) * modeVecNormSq (u.hat k))) := by
        ext k
        simp only [Real.rpow_zero, one_mul, VVelField.smul_hat, stokesOp_hat, modeVecNormSq_def,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum,
          Real.rpow_two]
        ring
      rw [heq, tsum_mul_left, normDASq_def, normSobolevSq_def]; ring
    rw [hsmul, Real.sqrt_mul (by positivity), show α ^ 4 = (α ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg α)] at h1
    exact h1
  set E₀ := normHSq L (u.embed hL zero_le_two)
  set E₁ := normVSq L (u.embed hL one_le_two)
  set E₂ := normDASq L u
  have hE₀_nn : 0 ≤ E₀ := normHSq_nonneg hL.le _
  have hE₁_nn : 0 ≤ E₁ := normVSq_nonneg hL.le _
  have hE₂_nn : 0 ≤ E₂ := normDASq_nonneg hL.le _
  have hc_pos : 0 < gnConst := gnConst_pos
  have hlam_rpow : (lambda1 L) ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt (lambda1 L)))⁻¹ := by
    rw [Real.rpow_neg hlam.le, inv_inj, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hlam.le]; norm_num
  set κ := gnConst ^ 2 * (lambda1 L) ^ (-(1 / 4 : ℝ))
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_sq : κ ^ 2 = gnConst ^ 4 / Real.sqrt (lambda1 L) := by
    dsimp only [κ]
    rw [mul_pow, hlam_rpow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), div_eq_mul_inv]; ring
  have hhelm_le : Real.sqrt (helmholtzSmoothedNormHSq L α (bilinearBTildeModes L u.hat v.hat)) ≤
      κ * Real.sqrt E₁ * Real.sqrt E₂ + (κ / α ^ 2) * Real.sqrt E₁ * Real.sqrt E₀ := by
    have h1 := mul_le_mul_of_nonneg_left hv_tri (show 0 ≤ κ / α ^ 2 * Real.sqrt E₁ by positivity)
    have h2 : (κ / α ^ 2) * Real.sqrt E₁ * (Real.sqrt E₀ + α ^ 2 * Real.sqrt E₂) =
        κ * Real.sqrt E₁ * Real.sqrt E₂ + (κ / α ^ 2) * Real.sqrt E₁ * Real.sqrt E₀ := by
      field_simp [hα2.ne']; ring
    linarith only [hgn4, h1, h2]
  set X := (ν + κ * Real.sqrt E₁) * Real.sqrt E₂
  set Y := (κ / α ^ 2) * Real.sqrt E₁ * Real.sqrt E₀
  set Z := Real.sqrt (normHSq L f)
  have hut_le : Real.sqrt (normHSq L u_t) ≤ X + Y + Z := by
    dsimp only [X, Y, Z]; linarith only [hsqrt_ut, hhelm_le]
  have hut2 : normHSq L u_t ≤ (X + Y + Z) ^ 2 := by
    calc normHSq L u_t = Real.sqrt (normHSq L u_t) ^ 2 :=
          (Real.sq_sqrt (normHSq_nonneg hL.le _)).symm
      _ ≤ (X + Y + Z) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hut_le 2
  have h3sq : (X + Y + Z) ^ 2 ≤ 3 * X ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2 := by
    nlinarith [sq_nonneg (X - Y), sq_nonneg (Y - Z), sq_nonneg (Z - X)]
  have hX2 : 3 * X ^ 2 ≤ 6 * (ν ^ 2 + (gnConst ^ 4 * E₁) / Real.sqrt (lambda1 L)) * E₂ := by
    dsimp only [X]
    have h2pq : (ν + κ * Real.sqrt E₁) ^ 2 ≤ 2 * (ν ^ 2 + (κ * Real.sqrt E₁) ^ 2) := by
      nlinarith [sq_nonneg (ν - κ * Real.sqrt E₁)]
    have hksq : (κ * Real.sqrt E₁) ^ 2 = (gnConst ^ 4 * E₁) / Real.sqrt (lambda1 L) := by
      rw [mul_pow, hκ_sq, Real.sq_sqrt hE₁_nn]; ring
    rw [mul_pow, Real.sq_sqrt hE₂_nn]
    calc 3 * ((ν + κ * Real.sqrt E₁) ^ 2 * E₂)
        ≤ 3 * (2 * (ν ^ 2 + (κ * Real.sqrt E₁) ^ 2) * E₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pq hE₂_nn) (by norm_num)
      _ = 6 * (ν ^ 2 + (gnConst ^ 4 * E₁) / Real.sqrt (lambda1 L)) * E₂ := by rw [hksq]; ring
  have hY2 : 3 * Y ^ 2 = (3 * gnConst ^ 4 / (Real.sqrt (lambda1 L) * α ^ 4)) * (E₁ * E₀) := by
    dsimp only [Y]
    rw [mul_pow, mul_pow, div_pow, hκ_sq, Real.sq_sqrt hE₁_nn, Real.sq_sqrt hE₀_nn]
    field_simp [(Real.sqrt_pos.mpr hlam).ne', hα2.ne']
  have hZ2 : 3 * Z ^ 2 = 3 * normHSq L f := by
    dsimp only [Z]; rw [Real.sq_sqrt (normHSq_nonneg hL.le _)]
  linarith only [hut2, h3sq, hX2, hY2, hZ2]

/-- `Lemma \ref{lem7}` (`09-03.tex:416-424`, with the $c^4$ coefficient used in
`Theorem \ref{teoNSalpha}` at `09-03.tex:550-552` and `665-667`): integrated $L^2$
time-derivative bound for the Navier–Stokes-$\alpha$ system `\eqref{NSalpha1Leray}`. -/
theorem nsAlpha_time_deriv_integral_bound {L ν α F_sq : ℝ}
    {f : ℝ → VVelField L 0}
    (hL : 0 < L) (hν : 0 < ν) (hα : α ≠ 0)
    (hf : IsForceBound L f F_sq)
    {u₀ : VVelField L 2} {u : ℝ → VVelField L 2} {u_t : ℝ → VVelField L 0}
    (hsol : IsNSAlphaSol L ν α u₀ f u u_t)
    {t T : ℝ} (ht : 0 ≤ t) (hT : 0 < T) :
    (∫ s in t..(t + T), normHSq L (u_t s)) ≤
      (6 / α ^ 2) *
        (refBoundM1 L ν α hL u₀ F_sq / ν + (T / (ν ^ 2 * lambda1 L)) * F_sq) *
        (ν ^ 2 + (gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq) /
          (Real.sqrt (lambda1 L) * α ^ 2)) +
        (3 * gnConst ^ 4 * refBoundM1 L ν α hL u₀ F_sq ^ 2) /
          (Real.sqrt (lambda1 L) * α ^ 6) * T +
        3 * T * F_sq := by
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hle : t ≤ t + T := by linarith
  have hM1 := nsAlpha_energy_le_M1 hL hν hf hsol
  have hdiss := nsAlpha_dissipation_integral_bound hL hν hf hsol ht hT
  set M1 := refBoundM1 L ν α hL u₀ F_sq
  have hM1_nn : 0 ≤ M1 := refBoundM1_nonneg hL u₀ hf.1
  have hpt : ∀ s ∈ Set.Icc t (t + T),
      normHSq L (u_t s) ≤
        ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2))) *
          (normVSq L ((u s).embed hL one_le_two) + α ^ 2 * normDASq L (u s)) +
        ((3 * gnConst ^ 4 * M1 ^ 2) / (Real.sqrt (lambda1 L) * α ^ 6) + 3 * F_sq) := fun s hs ↦ by
    have hs0 : 0 ≤ s := ht.trans hs.1
    have hpw := nsAlpha_pointwise_ut_bound hL hν hα (u s) (u_t s) (f s) (hsol.pde_mode hL s hs0)
    have hE := hM1 s hs0
    set E₀ := normHSq L ((u s).embed hL zero_le_two)
    set E₁ := normVSq L ((u s).embed hL one_le_two)
    set E₂ := normDASq L (u s)
    have hE₀_nn : 0 ≤ E₀ := normHSq_nonneg hL.le _
    have hE₁_nn : 0 ≤ E₁ := normVSq_nonneg hL.le _
    have hE₂_nn : 0 ≤ E₂ := normDASq_nonneg hL.le _
    have hE0_le : E₀ ≤ M1 := by nlinarith [mul_nonneg hα2.le hE₁_nn]
    have hE1_le : E₁ ≤ M1 / α ^ 2 := by rw [le_div_iff₀ hα2]; linarith only [hE, hE₀_nn]
    have hc_pos : 0 < gnConst := gnConst_pos
    have h1 : (gnConst ^ 4 * E₁) / Real.sqrt (lambda1 L) ≤
        (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2) := by
      rw [show (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2) =
          (gnConst ^ 4 * (M1 / α ^ 2)) / Real.sqrt (lambda1 L) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE1_le (by positivity))
        (Real.sqrt_nonneg _)
    have h2 : 6 * (ν ^ 2 + (gnConst ^ 4 * E₁) / Real.sqrt (lambda1 L)) * E₂ ≤
        6 * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) * E₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by norm_num))
        hE₂_nn
    have h3 : 6 * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) * E₂ =
        ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2))) *
          (α ^ 2 * E₂) := by field_simp [hα2.ne']
    have h4 := mul_nonneg (show 0 ≤ (6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) /
      (Real.sqrt (lambda1 L) * α ^ 2)) by positivity) hE₁_nn
    have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hE1_le hE0_le hE₀_nn (by positivity))
      (show 0 ≤ 3 * gnConst ^ 4 / (Real.sqrt (lambda1 L) * α ^ 4) by positivity)
    have hY_eq : (3 * gnConst ^ 4 / (Real.sqrt (lambda1 L) * α ^ 4)) * ((M1 / α ^ 2) * M1) =
        (3 * gnConst ^ 4 * M1 ^ 2) / (Real.sqrt (lambda1 L) * α ^ 6) := by ring
    have hfb := mul_le_mul_of_nonneg_left (hf.2 s hs0) (show (0 : ℝ) ≤ 3 by norm_num)
    linarith only [hpw, h2, h3, h4, hprod, hY_eq, hfb]
  have hint := intervalIntegral.integral_mono_on hle (hsol.ut_int t (t + T) ht hle)
    (((hsol.dissip_int hL t (t + T) ht hle).const_mul
      ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)))).add
      intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add
    ((hsol.dissip_int hL t (t + T) ht hle).const_mul
      ((6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2))))
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, show t + T - t = T by ring] at hint
  have hdiss_scaled := mul_le_mul_of_nonneg_left hdiss
    (show 0 ≤ (6 / α ^ 2) * (ν ^ 2 + (gnConst ^ 4 * M1) / (Real.sqrt (lambda1 L) * α ^ 2)) by
      positivity)
  linarith only [hint, hdiss_scaled]

end Papers.arxiv_2409_03042
