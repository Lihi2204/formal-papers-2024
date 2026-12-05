module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03091.MultiplierIdentities

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Multiplier Energy Identities: `(1+t)u`, `E*`, `Δ²u_t`, and `-Δu`

Exact Section 3 multiplier identities along `waveSol 0 (mulWkp0L V hV)` and
`waveSol 2 (mulWkp2L V hV)` for `arXiv:2412.03091`:
1. `weighted_u_multiplier_identity` (`(3.3)`).
2. `weighted_secondEnergy_identity` (`(3.5)`).
3. `biharmonic_dt_multiplier_identity` (`Δ² u_t` multiplier on `W^{4,2}(ℝ)` for Lemma 3.4).
4. `neg_laplacian_u_multiplier_identity` (`-Δu` multiplier for Lemma 3.5).

## Main declarations

* `weighted_u_multiplier_identity`, `weighted_secondEnergy_identity`,
  `biharmonic_dt_multiplier_identity`, `neg_laplacian_u_multiplier_identity`.

## Source correspondence

* Section 3 (`main.tex:382–430, 538–577, 607–623`): `(3.2)`–`(3.3)`, `(3.5)`, Lemma 3.4, and
  Lemma 3.5.

## Formalization Notes

* `weighted_u_multiplier_identity` and `neg_laplacian_u_multiplier_identity` retain the signed
  initial quantities `K0FastSigned` and `C0Signed` from `main.tex:399, 601–603`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

private lemma continuousOn_waveSol_Icc {m : ℕ}
    (P : Wkp (volume : Measure ℝ) ⊤ 2 m →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) (t : ℝ) :
    ContinuousOn (waveSol m P u₀ u₁) (Set.Icc 0 t) :=
  (continuousOn_waveSol m P u₀ u₁).mono Set.Icc_subset_Ici_self

private lemma continuousOn_waveSolDt_Icc {m : ℕ}
    (P : Wkp (volume : Measure ℝ) ⊤ 2 m →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 m)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 (m + 2)) (t : ℝ) :
    ContinuousOn (waveSolDt m P u₀ u₁) (Set.Icc 0 t) :=
  (continuousOn_waveSolDt m P u₀ u₁).mono Set.Icc_subset_Ici_self

/-- `(1+t) u`-multiplier identity `(3.3)`:
`(1/2)(1+t) ‖u(t)‖² + ∫₀ᵗ (1+s) ‖∇u‖² + ∫₀ᵗ (1+s) ∫ V u²
 = K0FastSigned - (1+t)(u_t(t), u(t)) + ∫₀ᵗ (1+s) ‖u_s‖² - (1+t)(∇u_t(t), ∇u(t))
   + 1/2 ‖∇u(t)‖² + ∫₀ᵗ (1+s) ‖∇u_s‖² + 1/2 ∫₀ᵗ ‖u‖² + 1/2 ‖u(t)‖²`. -/
theorem weighted_u_multiplier_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * (1 + t) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t, (1 + s) *
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t, (1 + s) *
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) ^ 2) =
      K0FastSigned (by omega) u₀ u₁ -
        (1 + t) * ⟪wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
          wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) -
        (1 + t) * ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
          wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        (∫ s in (0 : ℝ)..t, (1 + s) *
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t,
          ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        (1 / 2 : ℝ) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let g : ℝ → ℝ := fun s ↦ ⟪wkpValue1D 2 (u_t s), wkpValue1D 2 (u s)⟫_ℝ +
    ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s), wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ +
    (1 / 2 : ℝ) * ‖wkpValue1D 2 (u s)‖ ^ 2
  let g' : ℝ → ℝ := fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2 +
    ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 -
    ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 -
    ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs
  have hg_der : ∀ s, 0 ≤ s → HasDerivWithinAt g (g' s) (Set.Ici 0) s := fun s hs ↦ by
    have h0 := hasDerivWithinAt_inner_comp (wkpValue1D 2) (wkpValue1D 2) hdut hdu hs
    have h1 := hasDerivWithinAt_inner_comp
      (wkpIterDeriv1D 1 2 (by omega)) (wkpIterDeriv1D 1 2 (by omega)) hdut hdu hs
    have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdu hs
    have htot := (h0.add h1).add h2
    have hpde := inner_waveSol_pde_L2 V hV u₀ u₁ (wkpValue1D 2 (u s)) s
    dsimp only [u, u_t, u_tt, P] at hpde ⊢
    rw [inner_val_d2_eq_neg_d1 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)
        (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s),
      inner_val_d2_eq_neg_d1 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)
        (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
      L2_inner_mulLp0L_self, real_inner_self_eq_norm_sq] at hpde
    have hval : (⟪wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ) +
        (⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ) +
        ⟪wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ = g' s := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)),
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))]
      dsimp only [g', u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c := continuousOn_waveSol_Icc P u₀ u₁ t
  have hut_c := continuousOn_waveSolDt_Icc P u₀ u₁ t
  have hn0 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2
  have hn1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have hnt0 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2
  have hnt1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hV_c : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV (continuousOn_waveSol 0 P u₀ u₁) (wkpValue1D 2)).mono
      Set.Icc_subset_Ici_self
  have ip0 : ContinuousOn (fun s ↦ ⟪wkpValue1D 2 (u_t s), wkpValue1D 2 (u s)⟫_ℝ) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hut_c).inner
      ((wkpValue1D 2).continuous.comp_continuousOn hu_c)
  have ip1 : ContinuousOn (fun s ↦ ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s),
      wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).inner
      ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c)
  have hwc : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have hg_c : ContinuousOn g (Set.Icc 0 t) := (ip0.add ip1).add (continuousOn_const.mul hn0)
  have hg'_c : ContinuousOn g' (Set.Icc 0 t) := ((hnt0.add hnt1).sub hn1).sub hV_c
  have hwg_c : ContinuousOn (fun s ↦ (1 + s) * g s) (Set.Icc 0 t) := hwc.mul hg_c
  have hwg'_c : ContinuousOn (fun s ↦ g s + (1 + s) * g' s) (Set.Icc 0 t) :=
    hg_c.add (hwc.mul hg'_c)
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hwg_c hwg'_c fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Set.Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ici 0)).const_add (1 : ℝ)
    convert hlin.mul (hg_der s hs) using 1
    ring
  have hI_u : ∫ s in (0 : ℝ)..t, ⟪wkpValue1D 2 (u_t s), wkpValue1D 2 (u s)⟫_ℝ =
      (1 / 2 : ℝ) * ‖wkpValue1D 2 (u t)‖ ^ 2 - (1 / 2 : ℝ) * ‖wkpValue1D 2 u₀‖ ^ 2 := by
    have hc_half : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * ‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
      continuousOn_const.mul hn0
    have h := integral_sub_of_hasDerivWithinAt_Ici ht hc_half ip0 fun s hs ↦ by
      have hd := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdu hs
      rwa [real_inner_comm (wkpValue1D 2 (u_t s)) (wkpValue1D 2 (u s))] at hd
    dsimp only [u, P] at h ⊢; rwa [waveSol_zero] at h
  have hI_du : ∫ s in (0 : ℝ)..t,
      ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s), wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ =
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) u₀‖ ^ 2 := by
    have hc_half : ContinuousOn
        (fun s ↦ (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
      continuousOn_const.mul hn1
    have h := integral_sub_of_hasDerivWithinAt_Ici ht hc_half ip1 fun s hs ↦ by
      have hd := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdu hs
      rwa [real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (u_t s))
        (wkpIterDeriv1D 1 2 (by omega) (u s))] at hd
    dsimp only [u, P] at h ⊢; rwa [waveSol_zero] at h
  have j0 : IntervalIntegrable (fun s ↦ (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2) volume 0 t :=
    (hwc.mul hnt0).intervalIntegrable_of_Icc ht
  have j1 : IntervalIntegrable
      (fun s ↦ (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) volume 0 t :=
    (hwc.mul hnt1).intervalIntegrable_of_Icc ht
  have j2 : IntervalIntegrable
      (fun s ↦ (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) volume 0 t :=
    (hwc.mul hn1).intervalIntegrable_of_Icc ht
  have j3 : IntervalIntegrable
      (fun s ↦ (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) volume 0 t :=
    (hwc.mul hV_c).intervalIntegrable_of_Icc ht
  have k0 : IntervalIntegrable
      (fun s ↦ ⟪wkpValue1D 2 (u_t s), wkpValue1D 2 (u s)⟫_ℝ) volume 0 t :=
    ip0.intervalIntegrable_of_Icc ht
  have k1 : IntervalIntegrable (fun s ↦ ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s),
      wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ) volume 0 t :=
    ip1.intervalIntegrable_of_Icc ht
  have k2 : IntervalIntegrable
      (fun s ↦ (1 / 2 : ℝ) * ‖wkpValue1D 2 (u s)‖ ^ 2) volume 0 t :=
    (continuousOn_const.mul hn0).intervalIntegrable_of_Icc ht
  have hint_g : ∫ s in (0 : ℝ)..t, g s =
      (1 / 2 : ℝ) * ‖wkpValue1D 2 (u t)‖ ^ 2 - (1 / 2 : ℝ) * ‖wkpValue1D 2 u₀‖ ^ 2 +
      ((1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) u₀‖ ^ 2) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u s)‖ ^ 2 := by
    dsimp only [g]
    rw [intervalIntegral.integral_add (k0.add k1) k2, intervalIntegral.integral_add k0 k1,
      intervalIntegral.integral_const_mul, hI_u, hI_du]
  have hint_g' : ∫ s in (0 : ℝ)..t, (1 + s) * g' s =
      ((∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) -
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) -
      ∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 := by
    have hr : (fun s ↦ (1 + s) * g' s) = fun s ↦ (1 + s) * ‖wkpValue1D 2 (u_t s)‖ ^ 2 +
        (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 -
        (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 -
        (1 + s) * ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 := by ext s; dsimp only [g']; ring
    rw [hr, intervalIntegral.integral_sub ((j0.add j1).sub j2) j3,
      intervalIntegral.integral_sub (j0.add j1) j2, intervalIntegral.integral_add j0 j1]
  have ig : IntervalIntegrable g volume 0 t := hg_c.intervalIntegrable_of_Icc ht
  have iwg' : IntervalIntegrable (fun s ↦ (1 + s) * g' s) volume 0 t :=
    (hwc.mul hg'_c).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_add ig iwg', hint_g, hint_g'] at hftc
  have hg0 : g 0 = ⟪wkpValue1D 2 u₁, wkpValue1D 2 u₀⟫_ℝ +
      ⟪wkpIterDeriv1D 1 2 (by omega) u₁, wkpIterDeriv1D 1 2 (by omega) u₀⟫_ℝ +
      (1 / 2 : ℝ) * ‖wkpValue1D 2 u₀‖ ^ 2 := by
    dsimp only [g, u, u_t, P]; rw [waveSol_zero, waveSolDt_zero]
  have hK0 := K0FastSigned_def (by omega : 1 ≤ 2) u₀ u₁
  rw [hg0, add_zero, one_mul] at hftc
  dsimp only [g, u, u_t, P] at hftc
  linarith

/-- `(1+t)`-weighted second energy identity `(3.5)` for `V ∈ BC¹(ℝ)`:
`(1+t) E*(t) + (1+t)/2 ∫ V |∇u(t)|² + ∫₀ᵗ (1+s) ‖∇u_s‖²
 = E*(0) + 1/2 ∫ V |∇u₀|² + ∫₀ᵗ E*(s) + 1/2 ∫₀ᵗ ∫ V |∇u(s)|² - ∫₀ᵗ (1+s) ∫ u ∇u_s V'`. -/
theorem weighted_secondEnergy_identity (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * secondEnergy (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t) +
      (1 / 2 : ℝ) * (1 + t) * (∫ x : ℝ,
        V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2) +
      (∫ s in (0 : ℝ)..t, (1 + s) *
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) =
      secondEnergy u₀ u₁ +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2) +
        (∫ s in (0 : ℝ)..t, secondEnergy (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)
          (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) ^ 2) -
        (∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ,
          wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
            wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
            deriv V x) := by
  let P := mulWkp0L V hV.isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let Φ : ℝ → ℝ := fun s ↦ secondEnergy (u s) (u_t s) +
    (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2
  let Φ' : ℝ → ℝ := fun s ↦ -(‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
    ∫ x : ℝ, wkpValue1D 2 (u s) x * wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x)
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs
  have hΦ_eq : Φ = fun s ↦ (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2 := by
    ext s; dsimp only [Φ]; rw [secondEnergy_def]; ring
  have hΦ_der : ∀ s, 0 ≤ s → HasDerivWithinAt Φ (Φ' s) (Set.Ici 0) s := fun s hs ↦ by
    rw [hΦ_eq]
    have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdut hs
    have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 2 2 le_rfl) hdut hs
    have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 2 2 le_rfl) hdu hs
    have h4 := hasDerivWithinAt_half_V_sq_comp V hV.isBC (wkpIterDeriv1D 1 2 (by omega)) hdu hs
    have htot := ((h1.add h2).add h3).add h4
    have hpde := inner_waveSol_pde_L2 V hV.isBC u₀ u₁ (-wkpIterDeriv1D 2 2 le_rfl (u_t s)) s
    dsimp only [u, u_t, u_tt, P] at hpde ⊢
    have hibp1 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ =
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg,
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))]
    have hibp2 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ =
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg, real_inner_self_eq_norm_sq]
    have hV_eq :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          mulLp0L V hV.isBC (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s))⟫_ℝ =
        (∫ x : ℝ, wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
            wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
            deriv V x) +
          ⟪mulLp0L V hV.isBC
              (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)),
            wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ := by
      rw [L2_inner_mulLp0L, L2_inner_mulLp0L_left]
      have hrew : ∫ x : ℝ, V x *
            (-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) *
            wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x =
          ∫ x : ℝ, (V x * wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) *
            (-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) :=
        integral_congr_ae (.of_forall fun x ↦ by ring)
      have hlhs : ∫ x : ℝ, V x *
            (-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x) *
            wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x =
          ∫ x : ℝ, V x *
            ((-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)) x) *
            wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x :=
        integral_congr_ae
          ((Lp.coeFn_neg (wkpIterDeriv1D 2 2 le_rfl
            (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))).mono fun x hx ↦ by
              dsimp only; rw [hx, Pi.neg_apply])
      rw [← hlhs, hrew]
      exact inner_neg_laplacian_mul_V V hV _ _
    have hnl (a b : Lp ℝ 2 (volume : Measure ℝ)) : ⟪-a, b⟫_ℝ = -⟪a, b⟫_ℝ := inner_neg_left a b
    rw [hibp1, hibp2, hV_eq, hnl, hnl,
      real_inner_comm (wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s))
        (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s))] at hpde
    have hval : ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ +
        ⟪mulLp0L V hV.isBC
            (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)⟫_ℝ =
        Φ' s := by
      dsimp only [Φ', u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c := continuousOn_waveSol_Icc P u₀ u₁ t
  have hut_c := continuousOn_waveSolDt_Icc P u₀ u₁ t
  have hE_c : ContinuousOn (fun s ↦ secondEnergy (u s) (u_t s)) (Set.Icc 0 t) := by
    simp_rw [secondEnergy_def]
    exact continuousOn_const.mul (((
      ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2).add
      (((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c).norm.pow 2)).add
      (((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c).norm.pow 2))
  have hV_c : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2)
      (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 0 P u₀ u₁)
      (wkpIterDeriv1D 1 2 (by omega))).mono Set.Icc_subset_Ici_self
  have hc_dt : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)
      (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc_F : ContinuousOn (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) =
        fun s ↦ ⟪mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 2 (u s)),
          wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ :=
      funext fun s ↦ by
        rw [L2_inner_mulLp0L_left]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq]
    exact (((mulLp0L (deriv V) hV.deriv_isBC).comp (wkpValue1D 2)).continuous.comp_continuousOn
      hu_c).inner ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c)
  have hwc : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have hΦ_c : ContinuousOn Φ (Set.Icc 0 t) := hE_c.add (continuousOn_const.mul hV_c)
  have hΦ'_c : ContinuousOn Φ' (Set.Icc 0 t) := (hc_dt.add hc_F).neg
  have hwΦ_c : ContinuousOn (fun s ↦ (1 + s) * Φ s) (Set.Icc 0 t) := hwc.mul hΦ_c
  have hwΦ'_c : ContinuousOn (fun s ↦ Φ s + (1 + s) * Φ' s) (Set.Icc 0 t) :=
    hΦ_c.add (hwc.mul hΦ'_c)
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hwΦ_c hwΦ'_c fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Set.Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ici 0)).const_add (1 : ℝ)
    convert hlin.mul (hΦ_der s hs) using 1
    ring
  have iE : IntervalIntegrable (fun s ↦ secondEnergy (u s) (u_t s)) volume 0 t :=
    hE_c.intervalIntegrable_of_Icc ht
  have iV : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) *
      ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2) volume 0 t :=
    (continuousOn_const.mul hV_c).intervalIntegrable_of_Icc ht
  have hint1 : ∫ s in (0 : ℝ)..t, Φ s = (∫ s in (0 : ℝ)..t, secondEnergy (u s) (u_t s)) +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
        V x * (wkpIterDeriv1D 1 2 (by omega) (u s) x) ^ 2 := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_add iE iV, intervalIntegral.integral_const_mul]
  have ia1 : IntervalIntegrable
      (fun s ↦ -((1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)) volume 0 t :=
    (hwc.mul hc_dt).neg.intervalIntegrable_of_Icc ht
  have ia2 : IntervalIntegrable (fun s ↦ (1 + s) * ∫ x : ℝ, wkpValue1D 2 (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) volume 0 t :=
    (hwc.mul hc_F).intervalIntegrable_of_Icc ht
  have hint2 : ∫ s in (0 : ℝ)..t, (1 + s) * Φ' s =
      -(∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) -
        ∫ s in (0 : ℝ)..t, (1 + s) * ∫ x : ℝ, wkpValue1D 2 (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x := by
    have hrew : (fun s ↦ (1 + s) * Φ' s) = fun s ↦
        -((1 + s) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) -
          (1 + s) * ∫ x : ℝ, wkpValue1D 2 (u s) x *
            wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x := by
      ext s; dsimp only [Φ']; ring
    rw [hrew, intervalIntegral.integral_sub ia1 ia2, intervalIntegral.integral_neg]
  have iΦ : IntervalIntegrable Φ volume 0 t := hΦ_c.intervalIntegrable_of_Icc ht
  have iwΦ' : IntervalIntegrable (fun s ↦ (1 + s) * Φ' s) volume 0 t :=
    (hwc.mul hΦ'_c).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_add iΦ iwΦ', hint1, hint2] at hftc
  have hΦ0 : Φ 0 = secondEnergy u₀ u₁ +
      (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2 := by
    dsimp only [Φ, u, u_t, P]; rw [waveSol_zero, waveSolDt_zero]
  rw [hΦ0, add_zero, one_mul] at hftc
  dsimp only [Φ, u, u_t, P] at hftc
  linarith

/-- Higher-order `Δ² u_t`-multiplier identity on `W^{4,2}(ℝ)` for Lemma 3.4:
`1/2 (‖Δu_t(t)‖² + ‖∇Δu_t(t)‖² + ‖∇Δu(t)‖²) + ∫₀ᵗ ‖Δu_s‖² + 1/2 ∫ V |Δu(t)|²
 = E₂(0) + 1/2 ∫ V |Δu₀|² - ∫₀ᵗ ∫ (V'' u + 2 V' ∇u) Δu_s`. -/
theorem biharmonic_dt_multiplier_identity (V : ℝ → ℝ) (hV : IsBC2 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 4) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 3 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s)‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ x : ℝ,
        V x * (wkpIterDeriv1D 2 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ t) x) ^ 2) =
      E2Init (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * (∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) u₀ x) ^ 2) -
        (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          (iteratedDeriv 2 V x * wkpValue1D 4 (waveSol 2 (mulWkp2L V hV) u₀ u₁ s) x +
            2 * deriv V x *
              wkpIterDeriv1D 1 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s) x) *
            wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s) x) := by
  let P := mulWkp2L V hV
  let u := waveSol 2 P u₀ u₁
  let u_t := waveSolDt 2 P u₀ u₁
  let u_tt := waveSolDtt 2 P u₀ u₁
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 2 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 2 P u₀ u₁ hs
  have hcomp_d2 (w : Wkp (volume : Measure ℝ) ⊤ 2 4) :
      wkpIterDeriv1D 2 2 le_rfl (wkpDeriv1D 2 (wkpDeriv1D 3 w)) = wkpIterDeriv1D 4 4 le_rfl w := by
    rw [wkpIterDeriv1D_succ_apply 3 3 le_rfl w,
      wkpIterDeriv1D_succ_apply 2 2 le_rfl (wkpDeriv1D 3 w)]
  have hpde2 (s : ℝ) :
      wkpIterDeriv1D 2 4 (by omega) (u_tt s) - wkpIterDeriv1D 4 4 le_rfl (u_tt s) -
        wkpIterDeriv1D 4 4 le_rfl (u s) +
        (mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 4 (u s)) +
          (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 4 (by omega) (u s)) +
          mulLp0L V hV.isBC (wkpIterDeriv1D 2 4 (by omega) (u s))) +
        wkpIterDeriv1D 2 4 (by omega) (u_t s) = 0 := by
    have h0 := congrArg (wkpIterDeriv1D 2 2 le_rfl) (helmholtzOp1D_waveSolDtt 2 P u₀ u₁ s)
    rw [map_add, map_add, map_sub, map_zero, helmholtzOp1D_apply, map_sub, one_smul,
      wkpIterDeriv1D_lowerOrder, wkpIterDeriv1D_lowerOrder, hcomp_d2, hcomp_d2,
      wkpIterDeriv1D_two_mulWkp2L, wkpValue1D_wkpLowerOrder1D,
      wkpIterDeriv1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D,
      wkpIterDeriv1D_wkpLowerOrder1D] at h0
    exact h0
  have hibp34 (v w : Wkp (volume : Measure ℝ) ⊤ 2 4) :
      ⟪wkpIterDeriv1D 2 4 (by omega) v, wkpIterDeriv1D 4 4 le_rfl w⟫_ℝ =
        -⟪wkpIterDeriv1D 3 4 (by omega) v, wkpIterDeriv1D 3 4 (by omega) w⟫_ℝ := by
    rw [L2_inner_eq_integral_mul, L2_inner_eq_integral_mul]
    exact integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 2) (k₁ := 4) (m := 3) (k₂ := 4)
      (by omega) le_rfl v w
  let Φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 3 4 (by omega) (u_t s)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 3 4 (by omega) (u s)‖ ^ 2 +
    (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u s) x) ^ 2
  let R : ℝ → ℝ := fun s ↦ ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2 +
    ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
      2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
      wkpIterDeriv1D 2 4 (by omega) (u_t s) x
  have hV_term (s : ℝ) :
      ⟪wkpIterDeriv1D 2 4 (by omega) (u_t s),
        mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 4 (u s)) +
          (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 4 (by omega) (u s))⟫_ℝ =
      ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
        2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
        wkpIterDeriv1D 2 4 (by omega) (u_t s) x := by
    rw [inner_add_right, inner_smul_right, L2_inner_mulLp0L, L2_inner_mulLp0L]
    have h1 := (Lp.memLp (mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC
      (wkpValue1D 4 (u s)))).integrable_mul (Lp.memLp (wkpIterDeriv1D 2 4 (by omega) (u_t s)))
    have h2 := ((Lp.memLp (mulLp0L (deriv V) hV.deriv_isBC
      (wkpIterDeriv1D 1 4 (by omega) (u s)))).integrable_mul
      (Lp.memLp (wkpIterDeriv1D 2 4 (by omega) (u_t s)))).const_mul (2 : ℝ)
    have h1' : Integrable (fun x : ℝ ↦ iteratedDeriv 2 V x *
        wkpIterDeriv1D 2 4 (by omega) (u_t s) x * wkpValue1D 4 (u s) x) volume :=
      h1.congr ((mulLp0L_ae (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC
        (wkpValue1D 4 (u s))).mono fun x hx ↦ by rw [Pi.mul_apply, hx]; ring)
    have h2' : Integrable (fun x : ℝ ↦ 2 * (deriv V x *
        wkpIterDeriv1D 2 4 (by omega) (u_t s) x * wkpIterDeriv1D 1 4 (by omega) (u s) x)) volume :=
      h2.congr ((mulLp0L_ae (deriv V) hV.deriv_isBC
        (wkpIterDeriv1D 1 4 (by omega) (u s))).mono fun x hx ↦ by
          dsimp only; rw [Pi.mul_apply, hx]; ring)
    rw [← integral_const_mul, ← integral_add h1' h2']
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt Φ (-R s) (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 2 4 (by omega)) hdut hs
    have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 3 4 (by omega)) hdut hs
    have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 3 4 (by omega)) hdu hs
    have h4 := hasDerivWithinAt_half_V_sq_comp V hV.isBC (wkpIterDeriv1D 2 4 (by omega)) hdu hs
    have htot := ((h1.add h2).add h3).add h4
    have hpde := congrArg (fun z ↦ ⟪wkpIterDeriv1D 2 4 (by omega) (u_t s), z⟫_ℝ) (hpde2 s)
    simp only [inner_add_right, inner_sub_right, inner_zero_right] at hpde
    rw [hibp34 (u_t s) (u_tt s), hibp34 (u_t s) (u s), real_inner_self_eq_norm_sq] at hpde
    have hVt := hV_term s
    rw [inner_add_right] at hVt
    dsimp only [u, u_t, u_tt, P] at hpde hVt ⊢
    have hval : ⟪wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s),
          wkpIterDeriv1D 2 4 (by omega) (waveSolDtt 2 (mulWkp2L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s),
          wkpIterDeriv1D 3 4 (by omega) (waveSolDtt 2 (mulWkp2L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 3 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s),
          wkpIterDeriv1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪mulLp0L V hV.isBC
            (wkpIterDeriv1D 2 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s)),
          wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s)⟫_ℝ =
        -R s := by
      rw [real_inner_comm (wkpIterDeriv1D 3 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 3 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s)),
        real_inner_comm (wkpIterDeriv1D 2 4 (by omega) (waveSolDt 2 (mulWkp2L V hV) u₀ u₁ s))
          (mulLp0L V hV.isBC
            (wkpIterDeriv1D 2 4 (by omega) (waveSol 2 (mulWkp2L V hV) u₀ u₁ s)))]
      dsimp only [R, u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 2 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 2 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hc1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 4 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc2 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 3 4 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 3 4 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc3 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 3 4 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 3 4 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have hcV : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) (u s) x) ^ 2)
      (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 2 P u₀ u₁)
      (wkpIterDeriv1D 2 4 (by omega))).mono Set.Icc_subset_Ici_self
  have hcF : ContinuousOn (fun s ↦ ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
      2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
      wkpIterDeriv1D 2 4 (by omega) (u_t s) x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
          2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
          wkpIterDeriv1D 2 4 (by omega) (u_t s) x) =
        fun s ↦ ⟪wkpIterDeriv1D 2 4 (by omega) (u_t s),
          mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC (wkpValue1D 4 (u s)) +
            (2 : ℝ) • mulLp0L (deriv V) hV.deriv_isBC (wkpIterDeriv1D 1 4 (by omega) (u s))⟫_ℝ :=
      funext fun s ↦ (hV_term s).symm
    rw [heq]
    have hleft := (wkpIterDeriv1D 2 4 (by omega)).continuous.comp_continuousOn hut_c
    have hright1 := ((mulLp0L (iteratedDeriv 2 V) hV.iteratedDeriv_two_isBC).comp
      (wkpValue1D 4)).continuous.comp_continuousOn hu_c
    have hright2 := (continuousOn_const (c := (2 : ℝ))).smul
      (((mulLp0L (deriv V) hV.deriv_isBC).comp
        (wkpIterDeriv1D 1 4 (by omega))).continuous.comp_continuousOn hu_c)
    exact hleft.inner (hright1.add hright2)
  have hΦ_c : ContinuousOn Φ (Set.Icc 0 t) :=
    (((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).add
      (continuousOn_const.mul hc3)).add (continuousOn_const.mul hcV)
  have hR_c : ContinuousOn (fun s ↦ -(R s)) (Set.Icc 0 t) := (hc1.add hcF).neg
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hΦ_c hR_c hder
  have hint_neg : ∫ s in (0 : ℝ)..t, -R s = -(∫ s in (0 : ℝ)..t, R s) :=
    intervalIntegral.integral_neg
  have hint_R : ∫ s in (0 : ℝ)..t, R s =
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 4 (by omega) (u_t s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
          (iteratedDeriv 2 V x * wkpValue1D 4 (u s) x +
            2 * deriv V x * wkpIterDeriv1D 1 4 (by omega) (u s) x) *
            wkpIterDeriv1D 2 4 (by omega) (u_t s) x :=
    intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc ht)
      (hcF.intervalIntegrable_of_Icc ht)
  rw [hint_neg, hint_R] at hftc
  have hΦ0 : Φ 0 = E2Init (by omega) u₀ u₁ +
      (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 2 4 (by omega) u₀ x) ^ 2 := by
    dsimp only [Φ, u, u_t, P]; rw [E2Init_def, waveSol_zero, waveSolDt_zero]; ring
  rw [hΦ0] at hftc
  dsimp only [Φ, u, u_t, P] at hftc
  linarith

/-- `-Δu`-multiplier identity for Lemma 3.5:
`(∇u_t(t), ∇u(t)) + (Δu_t(t), Δu(t)) - ∫₀ᵗ (‖∇u_s‖² + ‖Δu_s‖²) + ∫₀ᵗ ‖Δu‖² + 1/2 ‖∇u(t)‖²
 = C0Signed + ∫₀ᵗ (V u, Δu)`. -/
theorem neg_laplacian_u_multiplier_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
        wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ +
      ⟪wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
        wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ -
      (∫ s in (0 : ℝ)..t,
        (‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 +
          ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2)) +
      (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 =
      C0Signed (by omega) u₀ u₁ +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) *
          wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let Ψ : ℝ → ℝ := fun s ↦
    ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s), wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ +
    ⟪wkpIterDeriv1D 2 2 le_rfl (u_t s), wkpIterDeriv1D 2 2 le_rfl (u s)⟫_ℝ +
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2
  let Ψ' : ℝ → ℝ := fun s ↦
    (‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
      ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2) -
    ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2 +
    ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) * wkpIterDeriv1D 2 2 le_rfl (u s) x
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt Ψ (Ψ' s) (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_inner_comp
      (wkpIterDeriv1D 1 2 (by omega)) (wkpIterDeriv1D 1 2 (by omega)) hdut hdu hs
    have h2 := hasDerivWithinAt_inner_comp
      (wkpIterDeriv1D 2 2 le_rfl) (wkpIterDeriv1D 2 2 le_rfl) hdut hdu hs
    have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdu hs
    have htot := (h1.add h2).add h3
    have hpde := inner_waveSol_pde_L2 V hV u₀ u₁ (-wkpIterDeriv1D 2 2 le_rfl (u s)) s
    dsimp only [u, u_t, u_tt, P] at hpde ⊢
    have hibp1 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg,
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))]
    have hibp2 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg,
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))]
    have hV_eq :
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))⟫_ℝ =
        ∫ x : ℝ, (V x * wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) *
          wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x := by
      rw [L2_inner_mulLp0L]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    have hnl (a b : Lp ℝ 2 (volume : Measure ℝ)) : ⟪-a, b⟫_ℝ = -⟪a, b⟫_ℝ := inner_neg_left a b
    rw [hibp1, hibp2, hnl, hnl, hnl, hV_eq, real_inner_self_eq_norm_sq] at hpde
    have hval : (⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ) +
        (⟪wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ) +
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
        Ψ' s := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)),
        real_inner_comm (wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))]
      dsimp only [Ψ', u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c := continuousOn_waveSol_Icc P u₀ u₁ t
  have hut_c := continuousOn_waveSolDt_Icc P u₀ u₁ t
  have hd1t_c : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2)
      (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hd2t_c : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c).norm.pow 2
  have hd2u_c : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c).norm.pow 2
  have hd1u_c : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2)
      (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have hVu_c : ContinuousOn (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
      wkpIterDeriv1D 2 2 le_rfl (u s) x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
          wkpIterDeriv1D 2 2 le_rfl (u s) x) =
        fun s ↦ ⟪mulLp0L V hV (wkpValue1D 2 (u s)), wkpIterDeriv1D 2 2 le_rfl (u s)⟫_ℝ :=
      funext fun s ↦ by rw [L2_inner_mulLp0L_left]
    rw [heq]
    exact (((mulLp0L V hV).comp (wkpValue1D 2)).continuous.comp_continuousOn hu_c).inner
      ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c)
  have hΨ_c : ContinuousOn Ψ (Set.Icc 0 t) :=
    ((((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).inner
      ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c)).add
      (((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c).inner
        ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c))).add
      (continuousOn_const.mul hd1u_c)
  have hΨ'_c : ContinuousOn Ψ' (Set.Icc 0 t) := ((hd1t_c.add hd2t_c).sub hd2u_c).add hVu_c
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hΨ_c hΨ'_c hder
  have hint : ∫ s in (0 : ℝ)..t, Ψ' s =
      (∫ s in (0 : ℝ)..t,
        (‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
          ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2)) -
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2) +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
        wkpIterDeriv1D 2 2 le_rfl (u s) x := by
    have i12 : IntervalIntegrable (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
        ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2) volume 0 t :=
      (hd1t_c.add hd2t_c).intervalIntegrable_of_Icc ht
    have i3 : IntervalIntegrable
        (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2) volume 0 t :=
      hd2u_c.intervalIntegrable_of_Icc ht
    have i4 : IntervalIntegrable (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
        wkpIterDeriv1D 2 2 le_rfl (u s) x) volume 0 t :=
      hVu_c.intervalIntegrable_of_Icc ht
    dsimp only [Ψ']
    rw [intervalIntegral.integral_add (i12.sub i3) i4, intervalIntegral.integral_sub i12 i3]
  have hΨ0 : Ψ 0 = C0Signed (by omega) u₀ u₁ := by
    dsimp only [Ψ, u, u_t, P]; rw [C0Signed_def, waveSol_zero, waveSolDt_zero]
  rw [hint, hΨ0] at hftc
  dsimp only [Ψ, u, u_t, P] at hftc; linarith

end Papers.arxiv_2412_03091
