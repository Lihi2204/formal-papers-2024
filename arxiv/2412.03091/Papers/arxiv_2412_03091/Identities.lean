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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_03091.Existence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total Energy Identities and Time-Antiderivative Energy Estimate

Exact Bochner calculus, total energy identities `(1.3)`, `(3.1)`, `(3.1a)`, and the integrated
antiderivative `w(t) = ∫₀ᵗ u(s) ds` satisfying `(2.1)` and the identity for `J₀²`.

## Main declarations

* `totalEnergy_hasDerivWithinAt`, `totalEnergy_identity_Icc`, `totalEnergy_identity`,
  `totalEnergy_antitone`, `totalEnergy_weighted_identity`, `totalEnergy_sq_weighted_le`.
* `waveAntideriv`, `waveAntideriv_zero`, `hasDerivWithinAt_waveAntideriv`,
  `continuousOn_waveAntideriv`, `helmholtzOp1D_waveAntideriv_ode`, `waveAntideriv_energy_identity`.

## Source correspondence

* Section 1 (`main.tex:104–107`): `(1.3)` (`totalEnergy_identity`).
* Section 2 (`main.tex:197–215`): `(2.1)` and Lemma 2.1 energy identity.
* Section 3 (`main.tex:330–375`): weighted energy identities `(3.1)` and `(3.1a)`.

## Formalization Notes

* `waveAntideriv_energy_identity` preserves the exact `1/2` factor on `‖u(t)‖²` from the
  integrated identity at `main.tex:206`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti
open scoped InnerProductSpace Real

/-! ### 1. Bochner Calculus, `L²` Inner Products, and PDE Pairings -/

/-- Express the real `L²(ℝ)` inner product as the integral of the pointwise product. -/
theorem L2_inner_eq_integral_mul (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- Express `⟪f, V g⟫_{L²}` as `∫ V x * f x * g x`. -/
theorem L2_inner_mulLp0L (V : ℝ → ℝ) (hV : IsBC V) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, mulLp0L V hV g⟫_ℝ = ∫ x : ℝ, V x * f x * g x := by
  rw [L2_inner_eq_integral_mul]
  refine integral_congr_ae ((mulLp0L_ae V hV g).mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; ring

/-- Express `⟪V f, g⟫_{L²}` as `∫ V x * f x * g x`. -/
theorem L2_inner_mulLp0L_left (V : ℝ → ℝ) (hV : IsBC V) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪mulLp0L V hV f, g⟫_ℝ = ∫ x : ℝ, V x * f x * g x := by
  rw [real_inner_comm g (mulLp0L V hV f), L2_inner_mulLp0L]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Express `⟪f, V f⟫_{L²}` as `∫ V x * (f x)²`. -/
theorem L2_inner_mulLp0L_self (V : ℝ → ℝ) (hV : IsBC V) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, mulLp0L V hV f⟫_ℝ = ∫ x : ℝ, V x * (f x) ^ 2 := by
  rw [L2_inner_mulLp0L]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Symmetry of the potential bilinear form `⟪f, V g⟫_{L²} = ⟪g, V f⟫_{L²}`. -/
theorem L2_inner_mulLp0L_comm (V : ℝ → ℝ) (hV : IsBC V) (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, mulLp0L V hV g⟫_ℝ = ⟪g, mulLp0L V hV f⟫_ℝ := by
  rw [L2_inner_mulLp0L, L2_inner_mulLp0L]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- Fundamental theorem of calculus on `[0, t]` for right-hand `[0, ∞)` derivatives. -/
theorem integral_sub_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hf'_cont : ContinuousOn f' (Set.Icc 0 t))
    (hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f (f' s) (Set.Ici 0) s) :
    ∫ s in (0 : ℝ)..t, f' s = f t - f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hf_cont
      (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (hf'_cont.intervalIntegrable_of_Icc ht_pos.le)

/-- Fundamental theorem of calculus on `[a, b]` (`0 ≤ a ≤ b`) for `[0, ∞)` derivatives. -/
theorem integral_Icc_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f (f' s) (Set.Ici 0) s) :
    ∫ s in a..b, f' s = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_lt.le hf_cont
      (fun s hs ↦ (hderiv s (ha.trans hs.1.le)).hasDerivAt
        (Ici_mem_nhds (ha.trans_lt hs.1)))
      (hf'_cont.intervalIntegrable_of_Icc hab_lt.le)

/-- Derivative of `r ↦ 1/2 ‖L (φ r)‖²` along `[0, ∞)`. -/
theorem hasDerivWithinAt_half_norm_sq_comp {k : ℕ}
    {φ φ' : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (L : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hφ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici 0) s)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * ‖L (φ r)‖ ^ 2)
      ⟪L (φ s), L (φ' s)⟫_ℝ (Set.Ici 0) s := by
  have hd : HasDerivWithinAt (fun r ↦ L (φ r)) (L (φ' s)) (Set.Ici 0) s :=
    L.hasFDerivAt.comp_hasDerivWithinAt s (hφ s hs)
  simpa [mul_assoc] using hd.norm_sq.const_mul (1 / 2 : ℝ)

/-- Derivative of `r ↦ 1/2 ∫ V (L (φ r))²` along `[0, ∞)`. -/
theorem hasDerivWithinAt_half_V_sq_comp (V : ℝ → ℝ) (hV : IsBC V) {k : ℕ}
    {φ φ' : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (L : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hφ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici 0) s)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * ∫ x : ℝ, V x * (L (φ r) x) ^ 2)
      ⟪mulLp0L V hV (L (φ s)), L (φ' s)⟫_ℝ (Set.Ici 0) s := by
  have heq : (fun r ↦ (1 / 2 : ℝ) * ∫ x : ℝ, V x * (L (φ r) x) ^ 2) =
      fun r ↦ (1 / 2 : ℝ) * ⟪L (φ r), mulLp0L V hV (L (φ r))⟫_ℝ :=
    funext fun r ↦ by rw [L2_inner_mulLp0L_self]
  rw [heq]
  have hd1 : HasDerivWithinAt (fun r ↦ L (φ r)) (L (φ' s)) (Set.Ici 0) s :=
    L.hasFDerivAt.comp_hasDerivWithinAt s (hφ s hs)
  have hd2 : HasDerivWithinAt (fun r ↦ mulLp0L V hV (L (φ r)))
      (mulLp0L V hV (L (φ' s))) (Set.Ici 0) s :=
    (mulLp0L V hV).hasFDerivAt.comp_hasDerivWithinAt s hd1
  have hin := (hd1.inner ℝ hd2).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (⟪L (φ s), mulLp0L V hV (L (φ' s))⟫_ℝ +
      ⟪L (φ' s), mulLp0L V hV (L (φ s))⟫_ℝ) = ⟪mulLp0L V hV (L (φ s)), L (φ' s)⟫_ℝ := by
    rw [L2_inner_mulLp0L_comm V hV (L (φ s)) (L (φ' s)),
      real_inner_comm (L (φ' s)) (mulLp0L V hV (L (φ s)))]
    ring
  rwa [hval] at hin

/-- Derivative of `r ↦ ⟪L₁ (φ r), L₂ (ψ r)⟫_ℝ` along `[0, ∞)`. -/
theorem hasDerivWithinAt_inner_comp {k : ℕ}
    {φ φ' ψ ψ' : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k}
    (L₁ L₂ : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hφ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici 0) s)
    (hψ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt ψ (ψ' s) (Set.Ici 0) s)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ⟪L₁ (φ r), L₂ (ψ r)⟫_ℝ)
      (⟪L₁ (φ s), L₂ (ψ' s)⟫_ℝ + ⟪L₁ (φ' s), L₂ (ψ s)⟫_ℝ) (Set.Ici 0) s := by
  have hd1 : HasDerivWithinAt (fun r ↦ L₁ (φ r)) (L₁ (φ' s)) (Set.Ici 0) s :=
    L₁.hasFDerivAt.comp_hasDerivWithinAt s (hφ s hs)
  have hd2 : HasDerivWithinAt (fun r ↦ L₂ (ψ r)) (L₂ (ψ' s)) (Set.Ici 0) s :=
    L₂.hasFDerivAt.comp_hasDerivWithinAt s (hψ s hs)
  exact hd1.inner ℝ hd2

/-- Continuity of `r ↦ ∫ V (L (φ r))²` on `[0, ∞)` when `φ` is continuous on `[0, ∞)`. -/
theorem continuousOn_V_sq_comp (V : ℝ → ℝ) (hV : IsBC V) {k : ℕ}
    {φ : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 k} (hφ : ContinuousOn φ (Set.Ici 0))
    (L : Wkp (volume : Measure ℝ) ⊤ 2 k →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    ContinuousOn (fun r ↦ ∫ x : ℝ, V x * (L (φ r) x) ^ 2) (Set.Ici 0) := by
  have heq : (fun r ↦ ∫ x : ℝ, V x * (L (φ r) x) ^ 2) =
      fun r ↦ ⟪L (φ r), mulLp0L V hV (L (φ r))⟫_ℝ :=
    funext fun r ↦ by rw [L2_inner_mulLp0L_self]
  rw [heq]
  exact (L.continuous.comp_continuousOn hφ).inner
    (((mulLp0L V hV).comp L).continuous.comp_continuousOn hφ)

/-- Exact `L²(ℝ)` PDE identity `u_{tt} - Δu_{tt} - Δu + V u + u_t = 0` for `waveSol 0`. -/
theorem waveSol_pde_L2 (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) (s : ℝ) :
    wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s) -
      wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s) -
      wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) +
      mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)) +
      wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) = 0 := by
  have hpde := congrArg (wkpValue1D 0) (helmholtzOp1D_waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)
  rw [map_add, map_add, map_sub, map_zero, helmholtzOp1D_apply, map_sub, one_smul,
    wkpValue1D_lowerOrder, wkpValue1D_lowerOrder, wkpValue1D_mulWkp0L,
    wkpValue1D_wkpLowerOrder1D, wkpValue1D_wkpLowerOrder1D] at hpde
  have hd2 (w : Wkp (volume : Measure ℝ) ⊤ 2 2) :
      wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 w)) = wkpIterDeriv1D 2 2 le_rfl w := by
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
  rw [hd2, hd2] at hpde; exact hpde

/-- `L²(ℝ)` inner-product pairing of the wave PDE with a test function `M`. -/
theorem inner_waveSol_pde_L2 (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) (M : Lp ℝ 2 (volume : Measure ℝ)) (s : ℝ) :
    ⟪M, wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ -
      ⟪M, wkpIterDeriv1D 2 2 le_rfl (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ -
      ⟪M, wkpIterDeriv1D 2 2 le_rfl (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
      ⟪M, mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s))⟫_ℝ +
      ⟪M, wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ = 0 := by
  have h0 := congrArg (fun z ↦ ⟪M, z⟫_ℝ) (waveSol_pde_L2 V hV u₀ u₁ s)
  simpa only [inner_add_right, inner_sub_right, inner_zero_right] using h0

/-- Integration by parts `⟪v, Δw⟫_{L²} = -⟪∇v, ∇w⟫_{L²}` for `v, w ∈ W^{2,2}(ℝ)`. -/
theorem inner_val_d2_eq_neg_d1 (v w : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ⟪wkpValue1D 2 v, wkpIterDeriv1D 2 2 le_rfl w⟫_ℝ =
      -⟪wkpIterDeriv1D 1 2 (by omega) v, wkpIterDeriv1D 1 2 (by omega) w⟫_ℝ := by
  rw [L2_inner_eq_integral_mul, L2_inner_eq_integral_mul, ← wkpIterDeriv1D_zero 2 (Nat.zero_le 2)]
  exact integral_wkpIterDeriv1D_mul_succ_eq_neg (j := 0) (k₁ := 2) (m := 1) (k₂ := 2)
    (by omega) le_rfl v w

/-! ### 2. Total Energy Identity `(1.3)`, Monotonicity, and Weighted Forms `(3.1)`–`(3.1a)` -/

/-- Differentiability of `totalEnergy` along `waveSol 0 (mulWkp0L V hV)` on `[0, ∞)` with
derivative `-‖u_t(s)‖²`. -/
theorem totalEnergy_hasDerivWithinAt (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt
      (fun r ↦ totalEnergy V (by omega)
        (waveSol 0 (mulWkp0L V hV) u₀ u₁ r) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ r))
      (-‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2) (Set.Ici 0) s := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  have hdu : ∀ r, 0 ≤ r → HasDerivWithinAt u (u_t r) (Set.Ici 0) r :=
    fun r hr ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hr
  have hdut : ∀ r, 0 ≤ r → HasDerivWithinAt u_t (u_tt r) (Set.Ici 0) r :=
    fun r hr ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hr
  have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdut hs
  have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdut hs
  have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdu hs
  have h4 := hasDerivWithinAt_half_V_sq_comp V hV (wkpValue1D 2) hdu hs
  have hsum := ((h1.add h2).add h3).add h4
  have hfun : (fun r ↦ totalEnergy V (by omega) (u r) (u_t r)) = fun r ↦
      (((1 / 2 : ℝ) * ‖wkpValue1D 2 (u_t r)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u_t r)‖ ^ 2) +
        (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u r)‖ ^ 2) +
        (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpValue1D 2 (u r) x) ^ 2 := by
    ext r; rw [totalEnergy_def]; ring
  rw [hfun]
  have hpde := inner_waveSol_pde_L2 V hV u₀ u₁ (wkpValue1D 2 (u_t s)) s
  have hibp1 := inner_val_d2_eq_neg_d1 (u_t s) (u_tt s)
  have hibp2 := inner_val_d2_eq_neg_d1 (u_t s) (u s)
  dsimp only [u, u_t, u_tt, P] at hpde hibp1 hibp2 ⊢
  rw [hibp1, hibp2, real_inner_self_eq_norm_sq] at hpde
  have hd_eq : (⟪wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
        wkpValue1D 2 (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
      ⟪wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s),
        wkpIterDeriv1D 1 2 (by omega) (waveSolDtt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ) +
      ⟪wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s),
        wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ +
      ⟪mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)),
        wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)⟫_ℝ =
      -‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 := by
    rw [real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))
        (wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)),
      real_inner_comm (wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s))
        (mulLp0L V hV (wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)))]
    linarith
  rwa [hd_eq] at hsum

private lemma continuousOn_totalEnergy (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ContinuousOn (fun r ↦ totalEnergy V (by omega)
      (waveSol 0 (mulWkp0L V hV) u₀ u₁ r) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ r))
      (Set.Ici 0) := by
  let P := mulWkp0L V hV
  have hE : (fun r ↦ totalEnergy V (by omega) (waveSol 0 P u₀ u₁ r) (waveSolDt 0 P u₀ u₁ r)) =
      fun r ↦ (1 / 2 : ℝ) * (‖wkpValue1D 2 (waveSolDt 0 P u₀ u₁ r)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 P u₀ u₁ r)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 P u₀ u₁ r)‖ ^ 2 +
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveSol 0 P u₀ u₁ r) x) ^ 2) :=
    funext fun r ↦ totalEnergy_def V (by omega) _ _
  rw [hE]
  have hu := continuousOn_waveSol 0 P u₀ u₁
  have hut := continuousOn_waveSolDt 0 P u₀ u₁
  refine continuousOn_const.mul ((((
    ((wkpValue1D 2).continuous.comp_continuousOn hut).norm.pow 2).add
    (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hut).norm.pow 2)).add
    (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu).norm.pow 2)).add
    (continuousOn_V_sq_comp V hV hu (wkpValue1D 2)))

/-- Total energy identity `(1.3)` over `[a, b]` (`0 ≤ a ≤ b`). -/
theorem totalEnergy_identity_Icc (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ b)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ b) +
      ∫ s in a..b, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 =
      totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ a)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ a) := by
  let P := mulWkp0L V hV
  have hEc : ContinuousOn (fun r ↦ totalEnergy V (by omega)
      (waveSol 0 P u₀ u₁ r) (waveSolDt 0 P u₀ u₁ r)) (Set.Icc a b) :=
    (continuousOn_totalEnergy V hV u₀ u₁).mono fun _ h ↦ ha.trans h.1
  have hd : ContinuousOn (fun s ↦ -‖wkpValue1D 2 (waveSolDt 0 P u₀ u₁ s)‖ ^ 2) (Set.Icc a b) :=
    ((((wkpValue1D 2).continuous.comp_continuousOn (continuousOn_waveSolDt 0 P u₀ u₁)).norm.pow
      2).neg).mono fun _ h ↦ ha.trans h.1
  have hftc := integral_Icc_of_hasDerivWithinAt_Ici ha hab hEc hd
    fun _ hs ↦ totalEnergy_hasDerivWithinAt V hV u₀ u₁ hs
  rw [intervalIntegral.integral_neg] at hftc; linarith

/-- Total energy identity `(1.3)`: `E_u(t) + ∫₀ᵗ ‖u_s‖² ds = E_u(0)` for `0 ≤ t`. -/
theorem totalEnergy_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) +
      ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 =
      totalEnergy V (by omega) u₀ u₁ := by
  have hid := totalEnergy_identity_Icc V hV u₀ u₁ le_rfl ht
  rwa [waveSol_zero, waveSolDt_zero] at hid

/-- Energy monotonicity: `E_u(t) ≤ E_u(s)` for `0 ≤ s ≤ t`. -/
theorem totalEnergy_antitone (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) ≤
      totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) := by
  have hid := totalEnergy_identity_Icc V hV u₀ u₁ hs hst
  have hnn : 0 ≤ ∫ r in s..t, ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ r)‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _
  linarith

/-- Weighted energy identity `(3.1a)` used in Lemma 3.1:
`(1 + t) E_u(t) + ∫₀ᵗ (1 + s) ‖u_s‖² ds = E_u(0) + ∫₀ᵗ E_u(s) ds`. -/
theorem totalEnergy_weighted_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) +
      ∫ s in (0 : ℝ)..t, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 =
      totalEnergy V (by omega) u₀ u₁ +
        ∫ s in (0 : ℝ)..t, totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)
          (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) := by
  let P := mulWkp0L V hV
  let E : ℝ → ℝ := fun r ↦ totalEnergy V (by omega) (waveSol 0 P u₀ u₁ r)
    (waveSolDt 0 P u₀ u₁ r)
  let D : ℝ → ℝ := fun r ↦ ‖wkpValue1D 2 (waveSolDt 0 P u₀ u₁ r)‖ ^ 2
  have hEc : ContinuousOn E (Set.Icc 0 t) :=
    (continuousOn_totalEnergy V hV u₀ u₁).mono Set.Icc_subset_Ici_self
  have hDc : ContinuousOn D (Set.Icc 0 t) :=
    (((wkpValue1D 2).continuous.comp_continuousOn (continuousOn_waveSolDt 0 P u₀ u₁)).norm.pow
      2).mono Set.Icc_subset_Ici_self
  have hlin_c : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have hf_c : ContinuousOn (fun r ↦ (1 + r) * E r) (Set.Icc 0 t) := hlin_c.mul hEc
  have hf'_c : ContinuousOn (fun r ↦ E r - (1 + r) * D r) (Set.Icc 0 t) :=
    hEc.sub (hlin_c.mul hDc)
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r ↦ (1 + r) * E r)
      (E s - (1 + s) * D s) (Set.Ici 0) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Set.Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ici 0)).const_add (1 : ℝ)
    convert hlin.mul (totalEnergy_hasDerivWithinAt V hV u₀ u₁ hs) using 1; ring
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hf_c hf'_c hder
  have hint : ∫ s in (0 : ℝ)..t, (E s - (1 + s) * D s) =
      (∫ s in (0 : ℝ)..t, E s) - ∫ s in (0 : ℝ)..t, (1 + s) * D s :=
    intervalIntegral.integral_sub (hEc.intervalIntegrable_of_Icc ht)
      ((hlin_c.mul hDc).intervalIntegrable_of_Icc ht)
  rw [hint] at hftc
  have hE0 : E 0 = totalEnergy V (by omega) u₀ u₁ := by simp [E]
  dsimp only [E, D, P] at hftc hE0; linarith

/-- Quadratic weighted energy inequality `(3.1)`:
`(1 + t)² E_u(t) ≤ E_u(0) + 2 ∫₀ᵗ (1 + s) E_u(s) ds`. -/
theorem totalEnergy_sq_weighted_le (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * totalEnergy V (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
        (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) ≤
      totalEnergy V (by omega) u₀ u₁ +
        2 * ∫ s in (0 : ℝ)..t, (1 + s) * totalEnergy V (by omega)
          (waveSol 0 (mulWkp0L V hV) u₀ u₁ s) (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ s) := by
  let P := mulWkp0L V hV
  let E : ℝ → ℝ := fun r ↦ totalEnergy V (by omega) (waveSol 0 P u₀ u₁ r)
    (waveSolDt 0 P u₀ u₁ r)
  let D : ℝ → ℝ := fun r ↦ ‖wkpValue1D 2 (waveSolDt 0 P u₀ u₁ r)‖ ^ 2
  have hEc : ContinuousOn E (Set.Icc 0 t) :=
    (continuousOn_totalEnergy V hV u₀ u₁).mono Set.Icc_subset_Ici_self
  have hDc : ContinuousOn D (Set.Icc 0 t) :=
    (((wkpValue1D 2).continuous.comp_continuousOn (continuousOn_waveSolDt 0 P u₀ u₁)).norm.pow
      2).mono Set.Icc_subset_Ici_self
  have hlin_c : ContinuousOn (fun r : ℝ ↦ 1 + r) (Set.Icc 0 t) :=
    continuousOn_const.add continuousOn_id
  have hf_c : ContinuousOn (fun r ↦ (1 + r) ^ 2 * E r) (Set.Icc 0 t) :=
    (hlin_c.pow 2).mul hEc
  have hc1 : ContinuousOn (fun s ↦ 2 * ((1 + s) * E s)) (Set.Icc 0 t) :=
    continuousOn_const.mul (hlin_c.mul hEc)
  have hc2 : ContinuousOn (fun s ↦ (1 + s) ^ 2 * D s) (Set.Icc 0 t) :=
    (hlin_c.pow 2).mul hDc
  have hc12 : ContinuousOn (fun s ↦ 2 * ((1 + s) * E s) - (1 + s) ^ 2 * D s) (Set.Icc 0 t) :=
    hc1.sub hc2
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r ↦ (1 + r) ^ 2 * E r)
      (2 * ((1 + s) * E s) - (1 + s) ^ 2 * D s) (Set.Ici 0) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Set.Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ici 0)).const_add (1 : ℝ)
    convert (hlin.mul hlin).mul (totalEnergy_hasDerivWithinAt V hV u₀ u₁ hs) using 1
    · ext r; dsimp only [E, P]; simp only [Pi.mul_apply]; ring
    · dsimp only [E, D, P]; simp only [Pi.mul_apply]; ring
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hf_c hc12 hder
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc ht)
      (hc2.intervalIntegrable_of_Icc ht),
    intervalIntegral.integral_const_mul] at hftc
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) ^ 2 * D s :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE0 : E 0 = totalEnergy V (by omega) u₀ u₁ := by simp [E]
  dsimp only [E, D, P] at hftc hE0 hnn; linarith

/-! ### 3. Antiderivative `w(t) = ∫₀ᵗ u(s) ds`, ODE `(2.1)`, and Lemma 2.1 Identity -/

/-- Time antiderivative `w(t) = ∫₀ᵗ u(s) ds` in `W^{2,2}(ℝ)` for `u = waveSol 0 (mulWkp0L V hV)`. -/
def waveAntideriv (V : ℝ → ℝ) (hV : IsBC V) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    (t : ℝ) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  ∫ s in (0 : ℝ)..t, waveSol 0 (mulWkp0L V hV) u₀ u₁ s

theorem waveAntideriv_def (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) (t : ℝ) :
    waveAntideriv V hV u₀ u₁ t = ∫ s in (0 : ℝ)..t, waveSol 0 (mulWkp0L V hV) u₀ u₁ s := by
  unfold waveAntideriv; rfl

@[simp, grind =] theorem waveAntideriv_zero (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) : waveAntideriv V hV u₀ u₁ 0 = 0 := by
  rw [waveAntideriv_def, intervalIntegral.integral_same]

/-- Right-hand differentiability of `waveAntideriv` within `[0, ∞)` with derivative `waveSol`. -/
theorem hasDerivWithinAt_waveAntideriv (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (waveAntideriv V hV u₀ u₁) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)
      (Set.Ici 0) t := by
  let P := mulWkp0L V hV
  let g : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun r ↦ waveSol 0 P u₀ u₁ (max r 0)
  have hg_cont : Continuous g := (continuousOn_waveSol 0 P u₀ u₁).comp_continuous
    (continuous_id.max continuous_const) fun r ↦ le_max_right r 0
  have hd_g : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have heq : ∀ r ∈ Set.Ici (0 : ℝ), waveAntideriv V hV u₀ u₁ r = ∫ s in (0 : ℝ)..r, g s :=
    fun r hr ↦ by
      rw [waveAntideriv_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (Set.mem_Ici.mp hr)] at hs
      change _ = waveSol 0 P u₀ u₁ (max s 0); rw [max_eq_left hs.1]
  have hd_w := hd_g.hasDerivWithinAt (s := Set.Ici 0) |>.congr heq (heq t ht)
  change HasDerivWithinAt (waveAntideriv V hV u₀ u₁) (waveSol 0 P u₀ u₁ (max t 0)) (Set.Ici 0) t
    at hd_w
  rwa [max_eq_left ht] at hd_w

/-- Continuity of `waveAntideriv` on `[0, ∞)`. -/
theorem continuousOn_waveAntideriv (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ContinuousOn (waveAntideriv V hV u₀ u₁) (Set.Ici 0) := fun t ht ↦
  (hasDerivWithinAt_waveAntideriv V hV u₀ u₁ (t := t) ht).continuousWithinAt

/-- Integrated ODE `(2.1)` for `w = waveAntideriv`:
`(1 - ∂_x²) u_t(t) - ∂_x² w(t) + V w(t) + u(t) = u₀ + u₁ - ∂_x² u₁` in `W^{0,2}(ℝ)`. -/
theorem helmholtzOp1D_waveAntideriv_ode (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    helmholtzOp1D 1 0 (waveSolDt 0 (mulWkp0L V hV) u₀ u₁ t) -
      wkpDeriv1D 0 (wkpDeriv1D 1 (waveAntideriv V hV u₀ u₁ t)) +
      mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (waveAntideriv V hV u₀ u₁ t)) +
      wkpLowerOrder1D 0 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t) =
      wkpLowerOrder1D 0 2 (by omega) u₀ + helmholtzOp1D 1 0 u₁ := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  have hu_c : ContinuousOn u (Set.Icc 0 t) := (continuousOn_waveSol 0 P u₀ u₁).mono
    Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 t) := (continuousOn_waveSolDt 0 P u₀ u₁).mono
    Set.Icc_subset_Ici_self
  have hutt_c : ContinuousOn u_tt (Set.Icc 0 t) := (continuousOn_waveSolDtt 0 P u₀ u₁).mono
    Set.Icc_subset_Ici_self
  have hu_int : IntervalIntegrable u volume 0 t := hu_c.intervalIntegrable_of_Icc ht
  have hut_int : IntervalIntegrable u_t volume 0 t := hut_c.intervalIntegrable_of_Icc ht
  have hutt_int : IntervalIntegrable u_tt volume 0 t := hutt_c.intervalIntegrable_of_Icc ht
  have hint_u : ∫ s in (0 : ℝ)..t, u_t s = u t - u₀ := by
    have h := integral_sub_of_hasDerivWithinAt_Ici ht hu_c hut_c
      (fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs)
    rwa [show u 0 = u₀ from waveSol_zero 0 P u₀ u₁] at h
  have hint_ut : ∫ s in (0 : ℝ)..t, u_tt s = u_t t - u₁ := by
    have h := integral_sub_of_hasDerivWithinAt_Ici ht hut_c hutt_c
      (fun s hs ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hs)
    rwa [show u_t 0 = u₁ from waveSolDt_zero 0 P u₀ u₁] at h
  have hc1 : ∫ s in (0 : ℝ)..t, helmholtzOp1D 1 0 (u_tt s) =
      helmholtzOp1D 1 0 (∫ s in (0 : ℝ)..t, u_tt s) :=
    (helmholtzOp1D 1 0).intervalIntegral_comp_comm hutt_int
  have hc2 : ∫ s in (0 : ℝ)..t, wkpDeriv1D 0 (wkpDeriv1D 1 (u s)) =
      wkpDeriv1D 0 (wkpDeriv1D 1 (∫ s in (0 : ℝ)..t, u s)) :=
    ((wkpDeriv1D 0).comp (wkpDeriv1D 1)).intervalIntegral_comp_comm hu_int
  have hc3 : ∫ s in (0 : ℝ)..t, mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (u s)) =
      mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (∫ s in (0 : ℝ)..t, u s)) :=
    ((mulWkp0L V hV).comp (wkpLowerOrder1D 0 2 (by omega))).intervalIntegral_comp_comm hu_int
  have hc4 : ∫ s in (0 : ℝ)..t, wkpLowerOrder1D 0 2 (by omega) (u_t s) =
      wkpLowerOrder1D 0 2 (by omega) (∫ s in (0 : ℝ)..t, u_t s) :=
    (wkpLowerOrder1D 0 2 (by omega)).intervalIntegral_comp_comm hut_int
  have hpde_int : ∫ s in (0 : ℝ)..t, (helmholtzOp1D 1 0 (u_tt s) -
      wkpDeriv1D 0 (wkpDeriv1D 1 (u s)) +
      mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (u s)) +
      wkpLowerOrder1D 0 2 (by omega) (u_t s)) = 0 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ helmholtzOp1D_waveSolDtt 0 P u₀ u₁ s,
      intervalIntegral.integral_zero]
  have hi1 : IntervalIntegrable (fun s ↦ helmholtzOp1D 1 0 (u_tt s)) volume 0 t :=
    ((helmholtzOp1D 1 0).continuous.comp_continuousOn hutt_c).intervalIntegrable_of_Icc ht
  have hi2 : IntervalIntegrable (fun s ↦ wkpDeriv1D 0 (wkpDeriv1D 1 (u s))) volume 0 t :=
    (((wkpDeriv1D 0).comp (wkpDeriv1D 1)).continuous.comp_continuousOn
      hu_c).intervalIntegrable_of_Icc ht
  have hi3 : IntervalIntegrable (fun s ↦ mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (u s)))
      volume 0 t :=
    (((mulWkp0L V hV).comp (wkpLowerOrder1D 0 2 (by omega))).continuous.comp_continuousOn
      hu_c).intervalIntegrable_of_Icc ht
  have hi4 : IntervalIntegrable (fun s ↦ wkpLowerOrder1D 0 2 (by omega) (u_t s)) volume 0 t :=
    ((wkpLowerOrder1D 0 2 (by omega)).continuous.comp_continuousOn
      hut_c).intervalIntegrable_of_Icc ht
  rw [intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, hc1, hc2, hc3, hc4] at hpde_int
  change helmholtzOp1D 1 0 (∫ s in (0 : ℝ)..t, u_tt s) -
      wkpDeriv1D 0 (wkpDeriv1D 1 (waveAntideriv V hV u₀ u₁ t)) +
      mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (waveAntideriv V hV u₀ u₁ t)) +
      wkpLowerOrder1D 0 2 (by omega) (∫ s in (0 : ℝ)..t, u_t s) = 0 at hpde_int
  rw [hint_ut, hint_u, map_sub, map_sub] at hpde_int
  have hre : helmholtzOp1D 1 0 (u_t t) -
      wkpDeriv1D 0 (wkpDeriv1D 1 (waveAntideriv V hV u₀ u₁ t)) +
      mulWkp0L V hV (wkpLowerOrder1D 0 2 (by omega) (waveAntideriv V hV u₀ u₁ t)) +
      wkpLowerOrder1D 0 2 (by omega) (u t) -
      (wkpLowerOrder1D 0 2 (by omega) u₀ + helmholtzOp1D 1 0 u₁) = 0 := by
    rw [← hpde_int]; abel
  exact sub_eq_zero.mp hre

/-- Exact energy identity for `w = waveAntideriv` paired with `w_t = u` (Lemma 2.1 identity,
preserving the `1/2` factor on `‖u(t)‖²`):
`1/2 (‖u(t)‖² + ‖∇u(t)‖² + ‖∇w(t)‖² + ∫ V w(t)²) + ∫₀ᵗ ‖u(s)‖² ds
 = 1/2 (‖u₀‖² + ‖∇u₀‖²) + ∫ (u₀ + u₁ - Δu₁) w(t)`. -/
theorem waveAntideriv_energy_identity (V : ℝ → ℝ) (hV : IsBC V)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * (‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveSol 0 (mulWkp0L V hV) u₀ u₁ t)‖ ^ 2 +
        ‖wkpIterDeriv1D 1 2 (by omega) (waveAntideriv V hV u₀ u₁ t)‖ ^ 2 +
        ∫ x : ℝ, V x * (wkpValue1D 2 (waveAntideriv V hV u₀ u₁ t) x) ^ 2) +
      ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV) u₀ u₁ s)‖ ^ 2 =
      (1 / 2 : ℝ) * (‖wkpValue1D 2 u₀‖ ^ 2 + ‖wkpIterDeriv1D 1 2 (by omega) u₀‖ ^ 2) +
        ∫ x : ℝ, (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
          wkpIterDeriv1D 2 2 le_rfl u₁ x) *
          wkpValue1D 2 (waveAntideriv V hV u₀ u₁ t) x := by
  let P := mulWkp0L V hV
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let w := waveAntideriv V hV u₀ u₁
  let F₀ : Lp ℝ 2 (volume : Measure ℝ) :=
    wkpValue1D 2 u₀ + wkpValue1D 2 u₁ - wkpIterDeriv1D 2 2 le_rfl u₁
  have hF₀_eq : wkpValue1D 0 (wkpLowerOrder1D 0 2 (by omega) u₀ + helmholtzOp1D 1 0 u₁) = F₀ := by
    rw [map_add, helmholtzOp1D_apply, map_sub, one_smul, wkpValue1D_wkpLowerOrder1D,
      wkpValue1D_lowerOrder, wkpValue1D_lowerOrder]
    have hd2 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 u₁)) =
        wkpIterDeriv1D 2 2 le_rfl u₁ := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    rw [hd2]; dsimp only [F₀]; abel
  have hF₀_ae : (F₀ : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x - wkpIterDeriv1D 2 2 le_rfl u₁ x := by
    filter_upwards [Lp.coeFn_sub (wkpValue1D 2 u₀ + wkpValue1D 2 u₁)
        (wkpIterDeriv1D 2 2 le_rfl u₁),
      Lp.coeFn_add (wkpValue1D 2 u₀) (wkpValue1D 2 u₁)] with x hsub hadd
    dsimp only [F₀]; rw [hsub, Pi.sub_apply, hadd, Pi.add_apply]
  have hode_L2 : ∀ s : ℝ, 0 ≤ s →
      wkpValue1D 2 (u_t s) - wkpIterDeriv1D 2 2 le_rfl (u_t s) -
        wkpIterDeriv1D 2 2 le_rfl (w s) + mulLp0L V hV (wkpValue1D 2 (w s)) +
        wkpValue1D 2 (u s) = F₀ := fun s hs ↦ by
    have h0 := congrArg (wkpValue1D 0) (helmholtzOp1D_waveAntideriv_ode V hV u₀ u₁ hs)
    rw [map_add, map_add, map_sub, helmholtzOp1D_apply, map_sub, one_smul, wkpValue1D_lowerOrder,
      wkpValue1D_lowerOrder, wkpValue1D_mulWkp0L, wkpValue1D_wkpLowerOrder1D,
      wkpValue1D_wkpLowerOrder1D, hF₀_eq] at h0
    have hd2 (z : Wkp (volume : Measure ℝ) ⊤ 2 2) :
        wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 z)) = wkpIterDeriv1D 2 2 le_rfl z := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    rw [hd2, hd2] at h0; exact h0
  have hdu : ∀ s, 0 ≤ s → HasDerivWithinAt u (u_t s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hs
  have hdw : ∀ s, 0 ≤ s → HasDerivWithinAt w (u s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_waveAntideriv V hV u₀ u₁ hs
  let Φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (‖wkpValue1D 2 (u s)‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) (w s)‖ ^ 2 +
      ∫ x : ℝ, V x * (wkpValue1D 2 (w s) x) ^ 2) -
    ⟪F₀, wkpValue1D 2 (w s)⟫_ℝ
  have hΦ_eq : Φ = fun s ↦ (((1 / 2 : ℝ) * ‖wkpValue1D 2 (u s)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (u s)‖ ^ 2) +
      (1 / 2 : ℝ) * ‖wkpIterDeriv1D 1 2 (by omega) (w s)‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ x : ℝ, V x * (wkpValue1D 2 (w s) x) ^ 2) -
      ⟪F₀, wkpValue1D 2 (w s)⟫_ℝ := by
    ext s; dsimp only [Φ]; ring
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt Φ (-‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Ici 0) s :=
    fun s hs ↦ by
      rw [hΦ_eq]
      have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdu hs
      have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdu hs
      have h3 := hasDerivWithinAt_half_norm_sq_comp (wkpIterDeriv1D 1 2 (by omega)) hdw hs
      have h4 := hasDerivWithinAt_half_V_sq_comp V hV (wkpValue1D 2) hdw hs
      have h5 : HasDerivWithinAt (fun r ↦ ⟪F₀, wkpValue1D 2 (w r)⟫_ℝ)
          ⟪F₀, wkpValue1D 2 (u s)⟫_ℝ (Set.Ici 0) s := by
        have hlin := (hasDerivWithinAt_const s (Set.Ici 0) F₀).inner ℝ
          ((wkpValue1D 2).hasFDerivAt.comp_hasDerivWithinAt s (hdw s hs))
        simpa using hlin
      have htot := (((h1.add h2).add h3).add h4).sub h5
      have hpair := congrArg (fun z ↦ ⟪wkpValue1D 2 (u s), z⟫_ℝ) (hode_L2 s hs)
      simp only [inner_add_right, inner_sub_right] at hpair
      rw [inner_val_d2_eq_neg_d1 (u s) (u_t s), inner_val_d2_eq_neg_d1 (u s) (w s),
        real_inner_self_eq_norm_sq] at hpair
      have hval : ⟪wkpValue1D 2 (u s), wkpValue1D 2 (u_t s)⟫_ℝ +
          ⟪wkpIterDeriv1D 1 2 (by omega) (u s), wkpIterDeriv1D 1 2 (by omega) (u_t s)⟫_ℝ +
          ⟪wkpIterDeriv1D 1 2 (by omega) (w s), wkpIterDeriv1D 1 2 (by omega) (u s)⟫_ℝ +
          ⟪mulLp0L V hV (wkpValue1D 2 (w s)), wkpValue1D 2 (u s)⟫_ℝ -
          ⟪F₀, wkpValue1D 2 (u s)⟫_ℝ = -‖wkpValue1D 2 (u s)‖ ^ 2 := by
        rw [real_inner_comm (wkpIterDeriv1D 1 2 (by omega) (u s))
            (wkpIterDeriv1D 1 2 (by omega) (w s)),
          real_inner_comm (wkpValue1D 2 (u s)) (mulLp0L V hV (wkpValue1D 2 (w s))),
          real_inner_comm (wkpValue1D 2 (u s)) F₀]
        linarith
      rwa [hval] at htot
  have hu_c : ContinuousOn u (Set.Icc 0 t) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hw_c : ContinuousOn w (Set.Icc 0 t) :=
    (continuousOn_waveAntideriv V hV u₀ u₁).mono Set.Icc_subset_Ici_self
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    (continuousOn_const.mul (((((
      ((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2).add
      (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hu_c).norm.pow 2)).add
      (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hw_c).norm.pow 2)).add
      ((continuousOn_V_sq_comp V hV (continuousOn_waveAntideriv V hV u₀ u₁) (wkpValue1D 2)).mono
        Set.Icc_subset_Ici_self)))).sub
      (continuousOn_const.inner ((wkpValue1D 2).continuous.comp_continuousOn hw_c))
  have hd_cont : ContinuousOn (fun s ↦ -‖wkpValue1D 2 (u s)‖ ^ 2) (Set.Icc 0 t) :=
    (((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2).neg
  have hftc := integral_sub_of_hasDerivWithinAt_Ici ht hΦ_cont hd_cont hder
  rw [intervalIntegral.integral_neg] at hftc
  have hΦ0 : Φ 0 = (1 / 2 : ℝ) * (‖wkpValue1D 2 u₀‖ ^ 2 +
      ‖wkpIterDeriv1D 1 2 (by omega) u₀‖ ^ 2) := by
    simp [Φ, w, u, waveAntideriv_zero, waveSol_zero]
  have hint_eq : ∫ x : ℝ, (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
        wkpIterDeriv1D 2 2 le_rfl u₁ x) * wkpValue1D 2 (w t) x =
      ⟪F₀, wkpValue1D 2 (w t)⟫_ℝ := by
    rw [L2_inner_eq_integral_mul]
    exact integral_congr_ae (hF₀_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  dsimp only [Φ, u, w, P] at hftc hΦ0 hint_eq
  rw [hint_eq]; linarith

end Papers.arxiv_2412_03091
