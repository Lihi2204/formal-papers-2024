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

public import Papers.arxiv_2412_03091.Identities

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Multiplier Energy Identities: `u` and `-Δu_t`

Exact multiplier identities along `waveSol 0 (mulWkp0L V hV)` for Section 2 of
`arXiv:2412.03091`:
1. `u_multiplier_identity` (`(2.2)`).
2. `inner_neg_laplacian_mul_V`: integration by parts for `∫ (V u) (-Δv)`.
3. `laplacian_dt_multiplier_raw_identity` (`(2.3)`).
4. `laplacian_dt_multiplier_identity` (`(2.4)`).

## Main declarations

* `u_multiplier_identity`, `inner_neg_laplacian_mul_V`,
  `laplacian_dt_multiplier_raw_identity`, `laplacian_dt_multiplier_identity`.

## Source correspondence

* Section 2 (`main.tex:241–274`): `(2.2)`–`(2.4)` and the integration-by-parts identity
  for `∫ V u (-Δ u_s)`.

## Formalization Notes

* `u_multiplier_identity` retains the signed initial inner product `I0Signed` in place of the
  unsigned `I₀²` at `main.tex:250`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

/-- `u`-multiplier identity `(2.2)` for `waveSol 0 (mulWkp0L V hV)`:
`(u_t(t), u(t)) + ∫₀ᵗ ‖∇u‖² + ∫₀ᵗ ∫ V u² + (∇u_t(t), ∇u(t)) + 1/2 ‖u(t)‖²
 = I0Signed + ∫₀ᵗ ‖u_s‖² + ∫₀ᵗ ‖∇u_s‖²`. -/
theorem u_multiplier_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    ⟪wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
        wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ +
      (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t,
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) ^ 2) +
      ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t),
        wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)⟫_ℝ +
      (1 / 2 : ℝ) * ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 =
      I0Signed (by omega) u₀ u₁ +
        (∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t,
          ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let Ψ : ℝ → ℝ := fun s ↦ ⟪wkpValue1D 2 (u_t s), wkpValue1D 2 (u s)⟫_ℝ +
    ⟪wkpIterDeriv1D 1 2 (by omega) (u_t s), wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ +
    (1 / 2 : ℝ) * ‖wkpValue1D 2 (u s)‖ ^ 2
  let Ψ' : ℝ → ℝ := fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2 +
    ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 -
    ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 -
    ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt Ψ (Ψ' s) (Set.Ici 0) s := fun s hs ↦ by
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
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ = Ψ' s := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)),
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))]
      dsimp only [Ψ', u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hc0 : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc2 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2
  have hc3 : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) (Set.Icc 0 t) :=
    (continuousOn_V_sq_comp V hV (continuousOn_waveSol 0 P u₀ u₁) (wkpValue1D 2)).mono
      Set.Icc_subset_Ici_self
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 t) :=
    ((((wkpValue1D 2).continuous.comp_continuousOn hut_c).inner
      ((wkpValue1D 2).continuous.comp_continuousOn hu_c)).add
      (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).inner
        ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c))).add
      (continuousOn_const.mul
        (((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2))
  have hΨ'_cont : ContinuousOn Ψ' (Set.Icc 0 t) := ((hc0.add hc1).sub hc2).sub hc3
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hΨ_cont hΨ'_cont hder
  have hint : ∫ s in (0 : ℝ)..t, Ψ' s =
      ((∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (u_t s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) -
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) -
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2 := by
    have i0 : IntervalIntegrable (fun s ↦ ‖wkpValue1D 2 (u_t s)‖ ^ 2) volume 0 t :=
      hc0.intervalIntegrable_of_Icc ht
    have i1 : IntervalIntegrable
        (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) volume 0 t :=
      hc1.intervalIntegrable_of_Icc ht
    have i2 : IntervalIntegrable
        (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) volume 0 t :=
      hc2.intervalIntegrable_of_Icc ht
    have i3 : IntervalIntegrable
        (fun s ↦ ∫ x : ℝ, V x * (wkpValue1D 2 (u s) x) ^ 2) volume 0 t :=
      hc3.intervalIntegrable_of_Icc ht
    dsimp only [Ψ']
    rw [intervalIntegral.integral_sub ((i0.add i1).sub i2) i3,
      intervalIntegral.integral_sub (i0.add i1) i2, intervalIntegral.integral_add i0 i1]
  have hΨ0 : Ψ 0 = I0Signed (by omega) u₀ u₁ := by
    dsimp only [Ψ, u, u_t, P]; rw [I0Signed_def, waveSol_zero, waveSolDt_zero]
    rw [real_inner_comm (wkpValue1D 2 u₀) (wkpValue1D 2 u₁),
      real_inner_comm (wkpIterDeriv1D 1 2 (by omega) u₀) (wkpIterDeriv1D 1 2 (by omega) u₁)]
  rw [hint, hΨ0] at hftc
  dsimp only [Ψ, u, u_t, P] at hftc; linarith

/-- Spatial integration by parts `∫ (V u)(-Δv) = ∫ u (∇v) V' + ∫ V (∇u)(∇v)` for
`V ∈ BC¹(ℝ)` and `u, v ∈ W^{2,2}(ℝ)`. -/
theorem inner_neg_laplacian_mul_V (V : ℝ → ℝ) (hV : IsBC1 V)
    (u v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∫ x : ℝ, (V x * wkpValue1D 2 u x) * (-wkpIterDeriv1D 2 2 le_rfl v x) =
      (∫ x : ℝ, wkpValue1D 2 u x * wkpIterDeriv1D 1 2 (by omega) v x * deriv V x) +
        ∫ x : ℝ, V x * wkpIterDeriv1D 1 2 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) v x := by
  let Vu1 : Wkp (volume : Measure ℝ) ⊤ 2 1 := mulWkp1L V hV (wkpLowerOrder1D 1 2 (by omega) u)
  let vx1 : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpDeriv1D 1 v
  have hibp := integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg Vu1 vx1
  have hL : ∫ x : ℝ, wkpValue1D 1 Vu1 x * wkpIterDeriv1D 1 1 le_rfl vx1 x =
      -∫ x : ℝ, (V x * wkpValue1D 2 u x) * (-wkpIterDeriv1D 2 2 le_rfl v x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [wkpValue1D_mulWkp1L_ae V hV (wkpLowerOrder1D 1 2 (by omega) u)] with x hVu
    have hvx : wkpIterDeriv1D 1 1 le_rfl vx1 x = wkpIterDeriv1D 2 2 le_rfl v x := by
      change wkpIterDeriv1D 1 1 le_rfl (wkpDeriv1D 1 v) x = _; rw [← wkpIterDeriv1D_succ_apply]
    rw [hVu, wkpValue1D_wkpLowerOrder1D, hvx]; ring
  have hR : ∫ x : ℝ, wkpIterDeriv1D 1 1 le_rfl Vu1 x * wkpValue1D 1 vx1 x =
      ∫ x : ℝ, (wkpValue1D 2 u x * wkpIterDeriv1D 1 2 (by omega) v x * deriv V x +
        V x * wkpIterDeriv1D 1 2 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) v x) := by
    refine integral_congr_ae ?_
    filter_upwards [wkpIterDeriv1D_mulWkp1L_ae V hV (wkpLowerOrder1D 1 2 (by omega) u)]
      with x hVu'
    have hv1 : wkpValue1D 1 vx1 x = wkpIterDeriv1D 1 2 (by omega) v x := by
      change wkpValue1D 1 (wkpDeriv1D 1 v) x = _
      rw [← wkpIterDeriv1D_zero 1 (Nat.zero_le 1), ← wkpIterDeriv1D_succ_apply]
    rw [hVu', wkpValue1D_wkpLowerOrder1D, wkpIterDeriv1D_wkpLowerOrder1D, hv1]; ring
  have ht1 : Integrable (fun x : ℝ ↦
      wkpValue1D 2 u x * wkpIterDeriv1D 1 2 (by omega) v x * deriv V x) volume := by
    have hmul : Integrable (fun x ↦
        (mulLp0L (deriv V) hV.deriv_isBC (wkpValue1D 2 u)) x *
          wkpIterDeriv1D 1 2 (by omega) v x) volume :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    refine hmul.congr ((mulLp0L_ae (deriv V) hV.deriv_isBC (wkpValue1D 2 u)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; ring
  have ht2 : Integrable (fun x : ℝ ↦
      V x * wkpIterDeriv1D 1 2 (by omega) u x * wkpIterDeriv1D 1 2 (by omega) v x) volume := by
    have hmul : Integrable (fun x ↦
        (mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) u)) x *
          wkpIterDeriv1D 1 2 (by omega) v x) volume :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    refine hmul.congr
      ((mulLp0L_ae V hV.isBC (wkpIterDeriv1D 1 2 (by omega) u)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  rw [hL, hR, integral_add ht1 ht2] at hibp; linarith

/-- Raw `-Δu_t`-multiplier identity `(2.3)` without potential integration by parts:
`1/2 (‖∇u_t(t)‖² + ‖Δu_t(t)‖² + ‖Δu(t)‖²) + ∫₀ᵗ ‖∇u_s‖² + ∫₀ᵗ ∫ V u (-Δu_s) = I₁²`. -/
theorem laplacian_dt_multiplier_raw_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) +
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) *
        (-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) x) =
      I1Sq (by omega) u₀ u₁ := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let E₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2 +
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2
  let R : ℝ → ℝ := fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2 +
    ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) * (-wkpIterDeriv1D 2 2 le_rfl (u_t s) x)
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdut : ∀ s, 0 ≤ s → HasDerivWithinAt u_t (u_tt s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt E₂ (-R s) (Set.Ici 0) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdut hs
    have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 2 2 le_rfl) hdut hs
    have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 2 2 le_rfl) hdu hs
    have htot := (h1.add h2).add h3
    have hpde := inner_waveSol_pde_L2 V hV u₀ u₁ (-wkpIterDeriv1D 2 2 le_rfl (u_t s)) s
    dsimp only [u, u_t, u_tt, P] at hpde ⊢
    have hibp1 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
        ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg,
        real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s))]
    have hibp2 :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 := by
      rw [inner_neg_left,
        real_inner_comm (wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))
          (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)),
        inner_val_d2_eq_neg_d1, neg_neg, real_inner_self_eq_norm_sq]
    have hV_eq :
        ⟪-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))⟫_ℝ =
        ∫ x : ℝ, (V x * wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) x) *
          (-wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) x) := by
      rw [L2_inner_mulLp0L]
      refine integral_congr_ae
        ((Lp.coeFn_neg (wkpIterDeriv1D 2 2 le_rfl
          (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, Pi.neg_apply]; ring
    have hneg_l (a b : Lp ℝ 2 (volume : Measure ℝ)) : ⟪-a, b⟫_ℝ = -⟪a, b⟫_ℝ := inner_neg_left a b
    rw [hibp1, hibp2, hV_eq, hneg_l, hneg_l,
      real_inner_comm (wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))
        (wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))] at hpde
    have hval : ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
        ⟪wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
          wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ = -R s := by
      dsimp only [R, u, u_t, P]; linarith
    rwa [hval] at htot
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hc1 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc2 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u_t s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c).norm.pow 2
  have hc3 : ContinuousOn (fun s ↦ ‖wkpIterDeriv1D 2 2 le_rfl (u s)‖ ^ 2) (Set.Icc 0 t) :=
    ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hu_c).norm.pow 2
  have hV_int_eq : (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
        (-wkpIterDeriv1D 2 2 le_rfl (u_t s) x)) =
      fun s ↦ -⟪mulLp0L V hV (wkpValue1D 2 (u s)), wkpIterDeriv1D 2 2 le_rfl (u_t s)⟫_ℝ :=
    funext fun s ↦ by
      rw [L2_inner_mulLp0L_left, ← integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hc4 : ContinuousOn (fun s ↦ ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
      (-wkpIterDeriv1D 2 2 le_rfl (u_t s) x)) (Set.Icc 0 t) := by
    rw [hV_int_eq]
    exact ((((mulLp0L V hV).comp (wkpValue1D 2)).continuous.comp_continuousOn hu_c).inner
      ((wkpIterDeriv1D 2 2 le_rfl).continuous.comp_continuousOn hut_c)).neg
  have hE2_c : ContinuousOn E₂ (Set.Icc 0 t) :=
    ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).add
      (continuousOn_const.mul hc3)
  have hR_c : ContinuousOn (fun s ↦ -R s) (Set.Icc 0 t) := (hc1.add hc4).neg
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hE2_c hR_c hder
  have hint_R : ∫ s in (0 : ℝ)..t, R s =
      (∫ s in (0 : ℝ)..t, ‖wkpIterDeriv1D 1 2 (by omega) (u_t s)‖ ^ 2) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
          (-wkpIterDeriv1D 2 2 le_rfl (u_t s) x) :=
    intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc ht)
      (hc4.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg, hint_R] at hftc
  have hE20 : E₂ 0 = I1Sq (by omega) u₀ u₁ := by
    dsimp only [E₂, u, u_t, P]; rw [I1Sq_def, waveSol_zero, waveSolDt_zero]
  rw [hE20] at hftc
  dsimp only [E₂, u, u_t, P] at hftc; linarith

/-- Integrated `-Δu_t`-multiplier identity `(2.4)` for `V ∈ BC¹(ℝ)`:
`1/2 (‖∇u_t(t)‖² + ‖Δu_t(t)‖² + ‖Δu(t)‖²) + ∫₀ᵗ ‖∇u_s‖² + ∫₀ᵗ ∫ u ∇u_s V' + 1/2 ∫ V |∇u(t)|²
 = I₁² + 1/2 ∫ V |∇u₀|²`. -/
theorem laplacian_dt_multiplier_identity (V : ℝ → ℝ) (hV : IsBC1 V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
      (∫ s in (0 : ℝ)..t,
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2) +
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ, wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
        wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV.isBC) u₀ u₁ s) x *
        deriv V x) +
      (1 / 2 : ℝ) * ∫ x : ℝ,
        V x * (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t) x) ^ 2 =
      I1Sq (by omega) u₀ u₁ +
        (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) u₀ x) ^ 2 := by
  let P := mulWkp0L V hV.isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  have hraw := laplacian_dt_multiplier_raw_identity V hV.isBC u₀ u₁ ht
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hf_c : ContinuousOn (fun r ↦ (1 / 2 : ℝ) *
      ∫ x : ℝ, V x * (wkpIterDeriv1D 1 2 (by omega) (u r) x) ^ 2) (Set.Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_V_sq_comp V hV.isBC (continuousOn_waveSol 0 P u₀ u₁)
      (wkpIterDeriv1D 1 2 (by omega))).mono Set.Icc_subset_Ici_self)
  have hf'_c : ContinuousOn (fun r ↦
      ⟪mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) (u r)),
        wkpIterDeriv1D 1 2 (by omega) (u_t r)⟫_ℝ) (Set.Icc 0 t) :=
    ((((mulLp0L V hV.isBC).comp (wkpIterDeriv1D 1 2 (by omega))).continuous.comp_continuousOn
      hu_c).inner ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c))
  have hftc_V := integral_sub_of_hasDerivWithinAt_Ici ht hf_c hf'_c
    (fun s hs ↦ hasDerivWithinAt_half_V_sq_comp V hV.isBC (wkpIterDeriv1D 1 2 (by omega)) hdu hs)
  have hV_eq : (∫ s in (0 : ℝ)..t,
      ⟪mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) (u s)),
        wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ) =
      ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * wkpIterDeriv1D 1 2 (by omega) (u s) x *
        wkpIterDeriv1D 1 2 (by omega) (u_t s) x :=
    intervalIntegral.integral_congr fun s _ ↦ L2_inner_mulLp0L_left V hV.isBC _ _
  have hcA : ContinuousOn (fun s ↦ ∫ x : ℝ, wkpValue1D 2 (u s) x *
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
  have hcB : ContinuousOn (fun s ↦ ∫ x : ℝ, V x * wkpIterDeriv1D 1 2 (by omega) (u s) x *
      wkpIterDeriv1D 1 2 (by omega) (u_t s) x) (Set.Icc 0 t) := by
    have heq : (fun s ↦ ∫ x : ℝ, V x * wkpIterDeriv1D 1 2 (by omega) (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x) =
        fun s ↦ ⟪mulLp0L V hV.isBC (wkpIterDeriv1D 1 2 (by omega) (u s)),
          wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ :=
      funext fun s ↦ (L2_inner_mulLp0L_left V hV.isBC _ _).symm
    rw [heq]
    exact (((mulLp0L V hV.isBC).comp (wkpIterDeriv1D 1 2 (by omega))).continuous.comp_continuousOn
      hu_c).inner ((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut_c)
  have hsplit : ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (V x * wkpValue1D 2 (u s) x) *
        (-wkpIterDeriv1D 2 2 le_rfl (u_t s) x) =
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ, wkpValue1D 2 (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x * deriv V x) +
        ∫ s in (0 : ℝ)..t, ∫ x : ℝ, V x * wkpIterDeriv1D 1 2 (by omega) (u s) x *
          wkpIterDeriv1D 1 2 (by omega) (u_t s) x := by
    rw [← intervalIntegral.integral_add (hcA.intervalIntegrable_of_Icc ht)
      (hcB.intervalIntegrable_of_Icc ht)]
    exact intervalIntegral.integral_congr fun s _ ↦ inner_neg_laplacian_mul_V V hV (u s) (u_t s)
  dsimp only [u, u_t, P] at hftc_V hV_eq hsplit
  rw [hV_eq, waveSol_zero] at hftc_V
  linarith

end Papers.arxiv_2412_03091
