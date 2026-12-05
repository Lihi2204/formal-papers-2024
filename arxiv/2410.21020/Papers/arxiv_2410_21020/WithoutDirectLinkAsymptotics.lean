module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.WithoutDirectLink

/-!
# High-SNR Asymptotic Outage Probabilities and Diversity Orders Without Direct Link

Formalizes Section III.A.2 (`Asymptotic Analysis`, lines 167–174) of Demirkol and Kucur
(`arXiv:2410.21020v1`):
* High-SNR asymptotic expressions `outageProbU2Asymp` (`P_2^∞`), `upsilon3Asymp` (`Υ₃^∞`), and
  `outageProbU1NoDLAsymp` (`P_1^∞`);
* Closed-form integral evaluation `upsilon3Asymp_integral_eq` for both `N = 2` (`ν = 0`) and
  `N ≠ 2` (`ν = m(2 - N) ≠ 0`);
* Exact asymptotic prefactor identity `outageProbU2Asymp_mul_rpow_eq`, scaling limit
  `tendsto_outageProbU2_mul_rpow`, asymptotic equivalence `tendsto_outageProbU2Exact_div_asymp`,
  and diversity order `2m` (`diversityOrder_outageProbU2`) for `U₂`;
* High-SNR error floor `tendsto_outageProbU1NoDL_errorFloor` induced by nonlinear EH saturation,
  exact asymptotic ratio equivalence `tendsto_outageProbU1NoDLExact_div_asymp`, and diversity order
  `0` (`diversityOrder_outageProbU1NoDL`) for `U₁` without direct link.

## Main declarations

* `outageProbU2Asymp`, `outageProbU2Asymp_mul_rpow_eq`, `tendsto_outageProbU2_mul_rpow`,
  `tendsto_outageProbU2Exact_div_asymp`, `diversityOrder_outageProbU2`
* `upsilon3Asymp`, `outageProbU1NoDLAsymp`, `upsilon3Asymp_integral_eq`
* `tendsto_outageProbU1NoDL_errorFloor`, `tendsto_outageProbU1NoDLAsymp_errorFloor`,
  `tendsto_outageProbU1NoDLExact_div_asymp`, `diversityOrder_outageProbU1NoDL`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section III.A.2
  (`Asymptotic Analysis`, lines 167–174).

## Formalization Notes

* Line 168 omits the `max 0` guard and reverses the sign on
  `F_{‖h₂‖_F²}^∞(β₁) - F_{‖h₂‖_F²}^∞(τ₁*)` in `P_2^∞`, causing disagreement whenever `β₁ < τ₁*`.
* Line 173 evaluates `B` at `τ₁` and `β₂` (instead of `β₂` and `β₁` with `max 0` guard and
  `τ₂*` separation), writes `+ D P_S^{-2m}` instead of `- D P_S^{-2m}`, evaluates `F` at `β₂`
  instead of `β₁`, omits the `τ₃* < β₁` guard in `E` and `F`, and uses `F_{‖h₀‖_F²}^∞` instead
  of the exact `F_{‖h₀‖_F²}` in the saturation floor `C`; `outageProbU1NoDLAsymp` repairs all of
  these so `P₁(P_S) / P₁^∞(P_S) → 1` (`upsilon3Asymp` matches the subleading `Υ₃^∞` integral of
  lines 169–172, which applies `F_{‖h₀‖_F²}^∞` on an `O(1)` argument at `O(P_S^{-2m})`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology Interval

namespace Papers.arxiv_2410_21020

/-! ### High-SNR Asymptotic Analysis and Diversity Orders (Section III.A.2, Lines 167–174) -/

/-- High-SNR asymptotic outage probability `P_2^∞` of the near relay user `U₂` (line 168). -/
def outageProbU2Asymp (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) : ℝ :=
  ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
    ((P_S * beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) ^ (2 * m) -
      max 0 ((P_S * beta1 η ρ ϖ σSI2 P_S P_th) ^ (2 * m) -
        (P_S * tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2) ^ (2 * m))) *
    P_S ^ (-(2 * (m : ℝ)))

/-- Unfolding lemma for `outageProbU2Asymp`. -/
theorem outageProbU2Asymp_def (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) :
    outageProbU2Asymp m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 =
      ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
        ((P_S * beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) ^ (2 * m) -
          max 0 ((P_S * beta1 η ρ ϖ σSI2 P_S P_th) ^ (2 * m) -
            (P_S * tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2) ^ (2 * m))) *
        P_S ^ (-(2 * (m : ℝ))) := by
  rfl

/-- High-SNR asymptotic outage component `Υ₃^∞` (lines 169–172), splitting `N = 2` (`ν = 0`)
and `N ≠ 2` (`ν = m(2 - N) ≠ 0`). -/
def upsilon3Asymp (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let nu := (m : ℝ) * (2 - (N : ℝ))
  let prefactor :=
    2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
      (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) /
      (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1))
  if t3 < b1 then
    prefactor * (if N = 2 then Real.log b1 - Real.log t3 else (b1 ^ nu - t3 ^ nu) / nu)
  else 0

/-- Unfolding lemma for `upsilon3Asymp`. -/
theorem upsilon3Asymp_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon3Asymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
      let b1 := beta1 η ρ ϖ σSI2 P_S P_th
      let nu := (m : ℝ) * (2 - (N : ℝ))
      let prefactor :=
        2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
          (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) /
          (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1))
      if t3 < b1 then
        prefactor * (if N = 2 then Real.log b1 - Real.log t3 else (b1 ^ nu - t3 ^ nu) / nu)
      else 0 := by
  rfl

/-- Repaired high-SNR asymptotic outage probability `P_1^∞` of `U₁` without direct link (line 173,
using exact `gammaCDF` in the saturation floor `C` alongside repaired `τ₂*`, `β₁`, `β₃*`, `max 0`
guard, and `upsilon3Asymp`). -/
def outageProbU1NoDLAsymp (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let f2Inf := fun x : ℝ ↦
    (m / Ω2) ^ (2 * m) * x ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)
  f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
    max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
      f2Inf (beta1 η ρ ϖ σSI2 P_S P_th)) +
    upsilon3Asymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    (1 - f2Inf (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))

/-- Unfolding lemma for `outageProbU1NoDLAsymp`. -/
theorem outageProbU1NoDLAsymp_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    outageProbU1NoDLAsymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let f2Inf := fun x : ℝ ↦
        (m / Ω2) ^ (2 * m) * x ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)
      f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
        max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
          f2Inf (beta1 η ρ ϖ σSI2 P_S P_th)) +
        upsilon3Asymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        (1 - f2Inf (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th)) := by
  rfl

/-- Exact integral evaluation of `Υ₃^∞` (lines 170–171) splitting `N = 2` (`ν = 0`, logarithmic
branch) and `N ≠ 2` (`ν = m(2 - N) ≠ 0`, power branch). -/
theorem upsilon3Asymp_integral_eq {m N : ℕ} (hm : 1 ≤ m)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (ht3b1 : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) :
    ∫ x in (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)..(beta1 η ρ ϖ σSI2 P_S P_th),
        (2 * (m : ℝ) * (m / Ω2) ^ (2 * m) * x ^ ((2 * m : ℕ) - 1) /
          Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
        ((m / Ω0 * (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))) ^ (m * N) /
          Real.Gamma (((m * N : ℕ) : ℝ) + 1)) =
      upsilon3Asymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp2 : 0 < phi2 η ρ ϖ σSI2 σ2 := phi2_pos hη hρ hσ2 hloop
  have ht1_pos : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
    tau1_pos hρ1 hσ2 hPS hγ1 ha
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  have ht3_pos : 0 < t3 := by
    rw [show t3 = tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 from rfl, tau3Star_def]
    exact lt_of_lt_of_le ht1_pos (le_max_right 0 _)
  have hb1_pos : 0 < b1 := ht3_pos.trans ht3b1
  let nu : ℝ := (m : ℝ) * (2 - (N : ℝ))
  let prefactor : ℝ :=
    2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
      (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) /
      (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1))
  have hcongr : ∀ x ∈ uIcc t3 b1,
      (2 * (m : ℝ) * (m / Ω2) ^ (2 * m) * x ^ ((2 * m : ℕ) - 1) /
          Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
        ((m / Ω0 * (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))) ^ (m * N) /
          Real.Gamma (((m * N : ℕ) : ℝ) + 1)) =
      prefactor * x ^ (nu - 1) := by
    intro x hx
    rw [uIcc_of_le ht3b1.le] at hx
    have hxpos : 0 < x := ht3_pos.trans_le hx.1
    have hcoeff :
        m / Ω0 * (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) =
          (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) / x := by
      field_simp [hΩ0.ne', hp2.ne', hPS.ne', hxpos.ne']
    have hxpow : x ^ ((2 * m : ℕ) - 1) * (x ^ (m * N))⁻¹ = x ^ (nu - 1) := by
      have hk2_sub : 1 ≤ 2 * m := by omega
      have h1 : (x ^ ((2 * m : ℕ) - 1) : ℝ) =
          x ^ (((2 * m : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast x ((2 * m : ℕ) - 1), Nat.cast_sub hk2_sub, Nat.cast_one]
      have h2 : (x ^ (m * N) : ℝ)⁻¹ = x ^ (-((m * N : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast x (m * N), ← Real.rpow_neg hxpos.le]
      rw [h1, h2, ← Real.rpow_add hxpos]
      congr 1
      dsimp [nu]
      push_cast
      ring
    have hpow' :
        ((m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) / x) ^ (m * N) =
          (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) * (x ^ (m * N))⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
    rw [hcoeff, hpow']
    dsimp [prefactor]
    calc (2 * (m : ℝ) * (m / Ω2) ^ (2 * m) * x ^ ((2 * m : ℕ) - 1) /
            Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
          ((m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) *
            (x ^ (m * N))⁻¹ / Real.Gamma (((m * N : ℕ) : ℝ) + 1))
        = (2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
            (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) /
            (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1))) *
          (x ^ ((2 * m : ℕ) - 1) * (x ^ (m * N))⁻¹) := by ring
      _ = (2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
            (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)) ^ (m * N) /
            (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1))) *
          x ^ (nu - 1) := by rw [hxpow]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    upsilon3Asymp_def]
  dsimp only
  simp only [ht3b1, ↓reduceIte]
  congr 1
  by_cases hN2 : N = 2
  · simp only [hN2, ↓reduceIte]
    have hnu0 : nu - 1 = -1 := by
      dsimp [nu]
      rw [hN2]
      norm_num
    have hinv : ∀ x ∈ uIcc t3 b1, x ^ (nu - 1) = x⁻¹ := fun x _ ↦ by
      rw [hnu0, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr hinv, integral_inv_of_pos ht3_pos hb1_pos,
      Real.log_div hb1_pos.ne' ht3_pos.ne']
  · simp only [hN2, ↓reduceIte]
    have hN2' : (2 : ℝ) - (N : ℝ) ≠ 0 := by
      intro h0
      apply hN2
      have hcast : (N : ℝ) = (2 : ℝ) := by linarith
      exact Nat.cast_injective hcast
    have hnu : nu ≠ 0 := mul_ne_zero hm_pos.ne' hN2'
    have h1 : nu - 1 ≠ -1 := fun h ↦ hnu (by linarith)
    have h0_notMem : (0 : ℝ) ∉ uIcc t3 b1 := by
      rw [uIcc_of_le ht3b1.le]
      intro h0
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨h1, h0_notMem⟩), sub_add_cancel]

private lemma tendsto_rpow_mul_gammaCDF_div_atTop {k r c : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hc : 0 ≤ c) :
    Tendsto (fun P_S : ℝ ↦ P_S ^ k * gammaCDF k r (c / P_S)) atTop
      (nhds ((r * c) ^ k / Real.Gamma (k + 1))) := by
  let L : ℝ := (r * c) ^ k / Real.Gamma (k + 1)
  have hlower : Tendsto (fun P_S : ℝ ↦ Real.exp (-(r * (c / P_S))) * L) atTop (nhds L) := by
    have h0 : Tendsto (fun P_S : ℝ ↦ -(r * (c / P_S))) atTop (nhds 0) := by
      have hdiv : Tendsto (fun P_S : ℝ ↦ c / P_S) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds.mul hdiv).neg
    simpa [Real.exp_zero, one_mul] using (Real.continuous_exp.tendsto 0 |>.comp h0).mul_const L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have harg : 0 ≤ c / P_S := div_nonneg hc hPS.le
    have hlow := exp_neg_mul_rpow_le_gammaCDF hk hr harg
    have hpow : P_S ^ k * (r * (c / P_S)) ^ k = (r * c) ^ k := by
      rw [← mul_div_assoc, Real.div_rpow (mul_nonneg hr.le hc) hPS.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hPS k).ne']
    calc Real.exp (-(r * (c / P_S))) * L
        = P_S ^ k * (Real.exp (-(r * (c / P_S))) * (r * (c / P_S)) ^ k /
            Real.Gamma (k + 1)) := by
          dsimp [L]
          rw [← hpow]
          ring
      _ ≤ P_S ^ k * gammaCDF k r (c / P_S) :=
          mul_le_mul_of_nonneg_left hlow (Real.rpow_pos_of_pos hPS k).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have harg : 0 ≤ c / P_S := div_nonneg hc hPS.le
    have hup := gammaCDF_le_rpow hk hr harg
    have hpow : P_S ^ k * (r * (c / P_S)) ^ k = (r * c) ^ k := by
      rw [← mul_div_assoc, Real.div_rpow (mul_nonneg hr.le hc) hPS.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hPS k).ne']
    calc P_S ^ k * gammaCDF k r (c / P_S)
        ≤ P_S ^ k * ((r * (c / P_S)) ^ k / Real.Gamma (k + 1)) :=
          mul_le_mul_of_nonneg_left hup (Real.rpow_pos_of_pos hPS k).le
      _ = L := by
          dsimp [L]
          rw [← hpow]
          ring

private lemma tendsto_gammaCDF_div_atTop_zero {k r c : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hc : 0 ≤ c) :
    Tendsto (fun P_S : ℝ ↦ gammaCDF k r (c / P_S)) atTop (nhds 0) := by
  have h1 := tendsto_rpow_mul_gammaCDF_div_atTop hk hr hc
  have h2 : Tendsto (fun P_S : ℝ ↦ P_S ^ (-k)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hk
  have hmul : Tendsto (fun P_S : ℝ ↦ P_S ^ (-k) * (P_S ^ k * gammaCDF k r (c / P_S))) atTop
      (nhds 0) := by
    simpa using h2.mul h1
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  rw [← mul_assoc, ← Real.rpow_add hPS, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma diversityOrder_of_tendsto_rpow_mul {f : ℝ → ℝ} {d C : ℝ} (hC : 0 < C)
    (hf_pos : ∀ᶠ P_S in atTop, 0 < f P_S)
    (hlim : Tendsto (fun P_S : ℝ ↦ P_S ^ d * f P_S) atTop (nhds C)) :
    Tendsto (fun P_S : ℝ ↦ -Real.log (f P_S) / Real.log P_S) atTop (nhds d) := by
  have hlog_lim : Tendsto (fun P_S : ℝ ↦ Real.log (P_S ^ d * f P_S)) atTop (nhds (Real.log C)) :=
    hlim.log hC.ne'
  have hdiv : Tendsto (fun P_S : ℝ ↦ Real.log (P_S ^ d * f P_S) / Real.log P_S) atTop
      (nhds 0) :=
    hlog_lim.div_atTop Real.tendsto_log_atTop
  have hsub : Tendsto (fun P_S : ℝ ↦ d - Real.log (P_S ^ d * f P_S) / Real.log P_S) atTop
      (nhds d) := by
    simpa using tendsto_const_nhds.sub hdiv
  refine hsub.congr' ?_
  filter_upwards [hf_pos, eventually_gt_atTop (1 : ℝ)] with P_S hf hPS1
  have hPS0 : 0 < P_S := zero_lt_one.trans hPS1
  have hlogPS : 0 < Real.log P_S := Real.log_pos hPS1
  rw [Real.log_mul (Real.rpow_pos_of_pos hPS0 d).ne' hf.ne', Real.log_rpow hPS0]
  field_simp [hlogPS.ne']
  ring

private lemma mul_tau1_const {a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ}
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S) :
    P_S * tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 =
      2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)) := by
  rw [tau1_def]
  field_simp [hPS.ne', hσ2.ne', (sub_pos.mpr hρ1).ne']

private lemma mul_tau2_const {a2 ρ η ϖ σSI2 σ2 P_S γth2 : ℝ}
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S) :
    P_S * tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 =
      2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2)) := by
  rw [tau2_def]
  field_simp [hPS.ne', hσ2.ne', (sub_pos.mpr hρ1).ne']

private lemma mul_beta1_const {η ρ ϖ σSI2 P_S P_th : ℝ} (hρ : 0 < ρ) (hPS : 0 < P_S) :
    P_S * beta1 η ρ ϖ σSI2 P_S P_th = P_th * (1 - η * ρ * ϖ * σSI2) / ρ := by
  rw [beta1_def]
  field_simp [hPS.ne', hρ.ne']

private lemma mul_beta2_const {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hρ1 : ρ < 1) (hPS : 0 < P_S) :
    P_S * beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1)) := by
  rw [beta2_def]
  field_simp [hPS.ne', (sub_pos.mpr hρ1).ne']

private lemma mul_beta3_const {a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 : ℝ}
    (ha2 : 0 < a2) (hρ1 : ρ < 1) (hPS : 0 < P_S) :
    P_S * beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 =
      2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ)) := by
  rw [beta3_def]
  field_simp [hPS.ne', ha2.ne', (sub_pos.mpr hρ1).ne']

/-- For `P_S > 0`, `P_S^{2m} * P_2^∞(P_S)` equals a `P_S`-independent scaling constant. -/
theorem outageProbU2Asymp_mul_rpow_eq {m : ℕ}
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ}
    (ha2 : 0 < a2) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S) :
    P_S ^ (2 * (m : ℝ)) *
        outageProbU2Asymp m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 =
      let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
      let ct2 := 2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))
      let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
      let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
        ((1 - ρ) * (a1 - a2 * γth1))
      let cb3 := 2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))
      ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
        ((max cb1 (max cb2 cb3)) ^ (2 * m) -
          max 0 (cb1 ^ (2 * m) - (max 0 (max ct1 ct2)) ^ (2 * m))) := by
  have ht1s_eq : P_S * tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 =
      max 0 (max (2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)))
        (2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2)))) := by
    rw [tau1Star_def, mul_max_of_nonneg _ _ hPS.le, mul_max_of_nonneg _ _ hPS.le, mul_zero,
      mul_tau1_const hρ1 hσ2 hPS, mul_tau2_const hρ1 hσ2 hPS]
  have hb1_eq : P_S * beta1 η ρ ϖ σSI2 P_S P_th =
      P_th * (1 - η * ρ * ϖ * σSI2) / ρ := mul_beta1_const hρ hPS
  have hb1s_eq : P_S * beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 =
      max (P_th * (1 - η * ρ * ϖ * σSI2) / ρ)
        (max (2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1)))
          (2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ)))) := by
    rw [beta1Star_def, mul_max_of_nonneg _ _ hPS.le, mul_max_of_nonneg _ _ hPS.le,
      mul_beta1_const hρ hPS, mul_beta2_const hρ1 hPS, mul_beta3_const ha2 hρ1 hPS]
  have hcancel : P_S ^ (2 * (m : ℝ)) * P_S ^ (-(2 * (m : ℝ))) = 1 := by
    rw [← Real.rpow_add hPS, add_neg_cancel, Real.rpow_zero]
  dsimp only
  rw [outageProbU2Asymp_def, ht1s_eq, hb1_eq, hb1s_eq]
  calc
    P_S ^ (2 * (m : ℝ)) *
        (((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
          ((max (P_th * (1 - η * ρ * ϖ * σSI2) / ρ)
              (max (2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
                  ((1 - ρ) * (a1 - a2 * γth1)))
                (2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))))) ^ (2 * m) -
            max 0 ((P_th * (1 - η * ρ * ϖ * σSI2) / ρ) ^ (2 * m) -
              (max 0 (max (2 * γth1 * σ2 /
                  ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)))
                (2 * γth2 * σ2 /
                  ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))))) ^ (2 * m))) *
          P_S ^ (-(2 * (m : ℝ))))
        = (P_S ^ (2 * (m : ℝ)) * P_S ^ (-(2 * (m : ℝ)))) *
            (((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
              ((max (P_th * (1 - η * ρ * ϖ * σSI2) / ρ)
                  (max (2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
                      ((1 - ρ) * (a1 - a2 * γth1)))
                    (2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
                      (a2 * (1 - ρ))))) ^ (2 * m) -
                max 0 ((P_th * (1 - η * ρ * ϖ * σSI2) / ρ) ^ (2 * m) -
                  (max 0 (max (2 * γth1 * σ2 /
                      ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)))
                    (2 * γth2 * σ2 /
                      ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))))) ^ (2 * m)))) := by ring
    _ = ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
          ((max (P_th * (1 - η * ρ * ϖ * σSI2) / ρ)
              (max (2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
                  ((1 - ρ) * (a1 - a2 * γth1)))
                (2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))))) ^ (2 * m) -
            max 0 ((P_th * (1 - η * ρ * ϖ * σSI2) / ρ) ^ (2 * m) -
              (max 0 (max (2 * γth1 * σ2 /
                  ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)))
                (2 * γth2 * σ2 /
                  ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))))) ^ (2 * m))) := by
        rw [hcancel, one_mul]

private lemma u2Asymp_const_pos_and_tendsto {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
    let ct2 := 2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))
    let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
    let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
      ((1 - ρ) * (a1 - a2 * γth1))
    let cb3 := 2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))
    let C := ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
      ((max cb1 (max cb2 cb3)) ^ (2 * m) -
        max 0 (cb1 ^ (2 * m) - (max 0 (max ct1 ct2)) ^ (2 * m)))
    0 < C ∧
      Tendsto (fun P_S : ℝ ↦
        P_S ^ (2 * (m : ℝ)) * outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2)
        atTop (nhds C) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
  let ct2 := 2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))
  let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let cb3 := 2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))
  let ct1s := max 0 (max ct1 ct2)
  let cb1s := max cb1 (max cb2 cb3)
  have hct1_pos : 0 < ct1 := by
    dsimp [ct1]
    exact div_pos (by positivity) (mul_pos h1ρ (sub_pos.mpr ha))
  have hcb1_pos : 0 < cb1 := by
    dsimp [cb1]
    exact div_pos (mul_pos hPth (sub_pos.mpr hloop)) hρ
  have hct1s_pos : 0 < ct1s := lt_of_lt_of_le hct1_pos ((le_max_left _ _).trans (le_max_right 0 _))
  have hcb1_le : cb1 ≤ cb1s := le_max_left _ _
  have hcb1s_pos : 0 < cb1s := hcb1_pos.trans_le hcb1_le
  let coeff : ℝ := (m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)
  have hcoeff_pos : 0 < coeff :=
    div_pos (pow_pos hr2 (2 * m)) (Real.Gamma_pos_of_pos (by linarith))
  let C : ℝ := coeff * (cb1s ^ (2 * m) - max 0 (cb1 ^ (2 * m) - ct1s ^ (2 * m)))
  have hC_pos : 0 < C := by
    dsimp [C]
    refine mul_pos hcoeff_pos ?_
    rcases le_or_gt (cb1 ^ (2 * m) - ct1s ^ (2 * m)) 0 with hle | hgt
    · rw [max_eq_left hle, sub_zero]
      exact pow_pos hcb1s_pos (2 * m)
    · rw [max_eq_right hgt.le]
      have hpow_le : cb1 ^ (2 * m) ≤ cb1s ^ (2 * m) := pow_le_pow_left₀ hcb1_pos.le hcb1_le (2 * m)
      have hpow_pos : 0 < ct1s ^ (2 * m) := pow_pos hct1s_pos (2 * m)
      linarith
  refine ⟨hC_pos, ?_⟩
  have hlim_b1s := tendsto_rpow_mul_gammaCDF_div_atTop hk2 hr2 hcb1s_pos.le
  have hlim_b1 := tendsto_rpow_mul_gammaCDF_div_atTop hk2 hr2 hcb1_pos.le
  have hlim_t1s := tendsto_rpow_mul_gammaCDF_div_atTop hk2 hr2 hct1s_pos.le
  have hcomb := hlim_b1s.sub ((hlim_b1.sub hlim_t1s).max (tendsto_const_nhds (x := (0 : ℝ))))
  have hL_eq :
      ((m / Ω2 * cb1s) ^ ((2 * m : ℕ) : ℝ) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
        max ((m / Ω2 * cb1) ^ ((2 * m : ℕ) : ℝ) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
          (m / Ω2 * ct1s) ^ ((2 * m : ℕ) : ℝ) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) 0) = C := by
    rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, mul_pow, mul_pow, mul_pow,
      max_comm]
    dsimp [C, coeff]
    rcases le_or_gt (cb1 ^ (2 * m) - ct1s ^ (2 * m)) 0 with hle | hgt
    · have hle' : (m / Ω2) ^ (2 * m) * cb1 ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
          (m / Ω2) ^ (2 * m) * ct1s ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) ≤ 0 := by
        rw [← sub_div, ← mul_sub]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr2.le _) hle)
          (Real.Gamma_pos_of_pos (by linarith)).le
      rw [max_eq_left hle, max_eq_left hle', sub_zero, sub_zero]
      ring
    · have hgt' : 0 ≤ (m / Ω2) ^ (2 * m) * cb1 ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
          (m / Ω2) ^ (2 * m) * ct1s ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) := by
        rw [← sub_div, ← mul_sub]
        exact div_nonneg (mul_nonneg (pow_nonneg hr2.le _) hgt.le)
          (Real.Gamma_pos_of_pos (by linarith)).le
      rw [max_eq_right hgt.le, max_eq_right hgt']
      ring
  rw [hL_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  have ht1s_eq : tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 = ct1s / P_S := by
    rw [eq_div_iff hPS.ne', mul_comm, tau1Star_def, mul_max_of_nonneg _ _ hPS.le,
      mul_max_of_nonneg _ _ hPS.le, mul_zero,
      mul_tau1_const hρ1 hσ2 hPS, mul_tau2_const hρ1 hσ2 hPS]
  have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
    rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
  have hb1s_eq : beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 = cb1s / P_S := by
    rw [eq_div_iff hPS.ne', mul_comm, beta1Star_def, mul_max_of_nonneg _ _ hPS.le,
      mul_max_of_nonneg _ _ hPS.le, mul_beta1_const hρ hPS,
      mul_beta2_const hρ1 hPS, mul_beta3_const ha2 hρ1 hPS]
  have hp2m : P_S ^ ((2 * m : ℕ) : ℝ) = P_S ^ (2 * (m : ℝ)) := by push_cast; rfl
  rw [outageProbU2Exact_def, ht1s_eq, hb1_eq, hb1s_eq, hp2m, mul_sub]
  congr 1
  rcases le_or_gt (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb1 / P_S) -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (ct1s / P_S)) 0 with hle | hgt
  · have hle' : P_S ^ (2 * (m : ℝ)) * gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb1 / P_S) -
        P_S ^ (2 * (m : ℝ)) * gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (ct1s / P_S) ≤ 0 := by
      rw [← mul_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hPS _).le hle
    rw [max_comm, max_eq_left hle, max_eq_left hle', mul_zero]
  · have hgt' : 0 ≤ P_S ^ (2 * (m : ℝ)) * gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb1 / P_S) -
        P_S ^ (2 * (m : ℝ)) * gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (ct1s / P_S) := by
      rw [← mul_sub]
      exact mul_nonneg (Real.rpow_pos_of_pos hPS _).le hgt.le
    rw [max_comm, max_eq_right hgt.le, max_eq_right hgt', mul_sub]

/-- High-SNR scaling limit `lim_{P_S → ∞} P_S^{2m} P_2(P_S) > 0` for user `U₂`. -/
theorem tendsto_outageProbU2_mul_rpow {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    ∃ C > 0,
      Tendsto (fun P_S : ℝ ↦
        P_S ^ (2 * (m : ℝ)) * outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2)
        atTop (nhds C) := by
  rcases u2Asymp_const_pos_and_tendsto (γth2 := γth2) hm hΩ2 ha2 hη hρ hρ1 hϖ hSI hσ2 hPth hloop
    hγ1 ha with ⟨hC, hlim⟩
  exact ⟨_, hC, hlim⟩

/-- High-SNR asymptotic equivalence `lim_{P_S → ∞} P_2(P_S) / P_2^∞(P_S) = 1` for user `U₂`. -/
theorem tendsto_outageProbU2Exact_div_asymp {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦
        outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 /
          outageProbU2Asymp m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2)
      atTop (nhds 1) := by
  let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
  let ct2 := 2 * γth2 * σ2 / ((1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))
  let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let cb3 := 2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * (1 - ρ))
  let C := ((m / Ω2) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
    ((max cb1 (max cb2 cb3)) ^ (2 * m) -
      max 0 (cb1 ^ (2 * m) - (max 0 (max ct1 ct2)) ^ (2 * m)))
  rcases u2Asymp_const_pos_and_tendsto (γth2 := γth2) hm hΩ2 ha2 hη hρ hρ1 hϖ hSI hσ2 hPth hloop
    hγ1 ha with ⟨hC, hlim⟩
  have hC' : 0 < C := hC
  have hlim' : Tendsto (fun P_S : ℝ ↦
      P_S ^ (2 * (m : ℝ)) * outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2)
      atTop (nhds C) := hlim
  have hdiv : Tendsto (fun P_S : ℝ ↦
      (P_S ^ (2 * (m : ℝ)) * outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) / C)
      atTop (nhds 1) := by
    simpa [div_self hC'.ne'] using hlim'.div_const C
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  dsimp only [C, cb1, cb2, cb3, ct1, ct2]
  rw [← outageProbU2Asymp_mul_rpow_eq (m := m) ha2 hρ hρ1 hσ2 hPS,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hPS _).ne']


/-- Diversity order of `U₂` is `2m`:
`lim_{P_S → ∞} (-log P_2(P_S) / log P_S) = 2m`. -/
theorem diversityOrder_outageProbU2 {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦
        -Real.log (outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) / Real.log P_S)
      atTop (nhds (2 * (m : ℝ))) := by
  rcases tendsto_outageProbU2_mul_rpow hm hΩ2 ha2 hη hρ hρ1 hϖ hSI hσ2 hPth hloop hγ1 ha
    with ⟨C, hC, hlim⟩
  refine diversityOrder_of_tendsto_rpow_mul hC ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  exact outageProbU2Exact_pos hm hΩ2 hρ hρ1 hσ2 hPS hPth hloop hγ1 ha

/-- High-SNR error floor of `U₁` without direct link:
`lim_{P_S → ∞} P_1(P_S) = F_{‖h₀‖_F²}(γ_{th_1} σ² / (η P_th))`. -/
theorem tendsto_outageProbU1NoDL_errorFloor {m N : ℕ} (hm : 1 ≤ m)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦ outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds (gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
  let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let ct2s := min ct1 cb1
  let cb3s := max cb1 cb2
  have hct1_pos : 0 < ct1 := by
    dsimp [ct1]
    exact div_pos (by positivity) (mul_pos h1ρ (sub_pos.mpr ha))
  have hcb1_pos : 0 < cb1 := by
    dsimp [cb1]
    exact div_pos (mul_pos hPth (sub_pos.mpr hloop)) hρ
  have hcb2_pos : 0 < cb2 := by
    dsimp [cb2]
    have hnum : 0 < 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) := by positivity
    exact div_pos hnum (mul_pos h1ρ (sub_pos.mpr ha'))
  have hu1_lim : Tendsto (fun P_S : ℝ ↦ upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds 0) := by
    refine (tendsto_gammaCDF_div_atTop_zero hk2 hr2 (le_min hct1_pos.le hcb1_pos.le)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have heq : tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = ct2s / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, tau2Star_def, mul_min_of_nonneg _ _ hPS.le,
        mul_tau1_const hρ1 hσ2 hPS, mul_beta1_const hρ hPS]
    rw [upsilon1_def, heq]
  have hu2_lim : Tendsto (fun P_S : ℝ ↦ upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun P_S : ℝ ↦
        max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb2 / P_S) -
          gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb1 / P_S))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max
        ((tendsto_gammaCDF_div_atTop_zero hk2 hr2 hcb2_pos.le).sub
          (tendsto_gammaCDF_div_atTop_zero hk2 hr2 hcb1_pos.le))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
    have hb2_eq : beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = cb2 / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, mul_beta2_const hρ1 hPS]
    rw [upsilon2_def, hb1_eq, hb2_eq]
  have hu3_lim :
      Tendsto (fun P_S : ℝ ↦ upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
        atTop (nhds 0) := by
    have hup_lim : Tendsto (fun P_S : ℝ ↦ gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb1 / P_S))
        atTop (nhds 0) :=
      tendsto_gammaCDF_div_atTop_zero hk2 hr2 hcb1_pos.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S _
      rw [upsilon3Integral_def]
      dsimp only
      split_ifs with ht3b1
      · exact intervalIntegral.integral_nonneg ht3b1.le fun x _ ↦
          mul_nonneg (gammaPDFReal_nonneg hk2 hr2 x) (gammaCDF_nonneg _ (m / Ω0) _)
      · exact le_rfl
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
        rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
      rw [upsilon3Integral_def]
      dsimp only
      split_ifs with ht3b1
      · have hint1 : IntervalIntegrable
            (fun x : ℝ ↦ gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
              gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)))
            volume (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) (beta1 η ρ ϖ σSI2 P_S P_th) := by
          have hmeas : Measurable
              (fun x : ℝ ↦ gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
                gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))) := by
            fun_prop
          refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht3b1.le).mpr ?_
          refine (TauCeti.Probability.integrable_gammaPDFReal hk2 hr2).integrableOn.mono'
            hmeas.aestronglyMeasurable ?_
          filter_upwards with x
          rw [Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg hk2 hr2 x)
            (gammaCDF_nonneg _ (m / Ω0) _))]
          exact mul_le_of_le_one_right (gammaPDFReal_nonneg hk2 hr2 x)
            (gammaCDF_lt_one _ (m / Ω0) _).le
        have hle : ∫ x in (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)..(beta1 η ρ ϖ σSI2 P_S P_th),
              gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
                gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) ≤
            ∫ x in (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)..(beta1 η ρ ϖ σSI2 P_S P_th),
              gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x := by
          refine intervalIntegral.integral_mono_on ht3b1.le hint1
            (TauCeti.Probability.integrable_gammaPDFReal hk2 hr2).intervalIntegrable fun x _ ↦ ?_
          exact mul_le_of_le_one_right (gammaPDFReal_nonneg hk2 hr2 x)
            (gammaCDF_lt_one _ (m / Ω0) _).le
        rw [integral_gammaPDFReal hk2 hr2 ht3b1.le, hb1_eq] at hle
        rw [hb1_eq]
        linarith [gammaCDF_nonneg ((2 * m : ℕ) : ℝ) (m / Ω2)
          (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)]
      · exact gammaCDF_nonneg _ (m / Ω2) _
  let Cfloor := gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))
  have hu4_lim : Tendsto (fun P_S : ℝ ↦ upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds Cfloor) := by
    have h0 : Tendsto (fun P_S : ℝ ↦
        (1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (cb3s / P_S)) * Cfloor) atTop (nhds Cfloor) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_gammaCDF_div_atTop_zero hk2 hr2 (le_max_of_le_left hcb1_pos.le))).mul_const Cfloor
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hb3s_eq : beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = cb3s / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, beta3Star_def, mul_max_of_nonneg _ _ hPS.le,
        mul_beta1_const hρ hPS, mul_beta2_const hρ1 hPS]
    rw [upsilon4_def, hb3s_eq]
  have htot := ((hu1_lim.add hu2_lim).add hu3_lim).add hu4_lim
  dsimp [Cfloor] at htot
  simpa only [outageProbU1NoDLExact_def, add_zero, zero_add] using htot

/-- High-SNR limit of the repaired asymptotic approximation `outageProbU1NoDLAsymp`:
`lim_{P_S → ∞} P_1^∞(P_S) = F_{‖h₀‖_F²}(γ_{th_1} σ² / (η P_th))`, matching the exact error floor
`tendsto_outageProbU1NoDL_errorFloor`. -/
theorem tendsto_outageProbU1NoDLAsymp_errorFloor {m N : ℕ} (hm : 1 ≤ m)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦ outageProbU1NoDLAsymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds (gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hp2 : 0 < phi2 η ρ ϖ σSI2 σ2 := phi2_pos hη hρ hσ2 hloop
  let ct1 := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
  let cb1 := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let cb2 := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let ct2s := min ct1 cb1
  let ct3s := max 0 ct1
  let cb3s := max cb1 cb2
  have hct1_pos : 0 < ct1 := by
    dsimp [ct1]
    exact div_pos (by positivity) (mul_pos h1ρ (sub_pos.mpr ha))
  have hcb1_pos : 0 < cb1 := by
    dsimp [cb1]
    exact div_pos (mul_pos hPth (sub_pos.mpr hloop)) hρ
  have htend_inv2m : Tendsto (fun P_S : ℝ ↦ P_S ^ (-(2 * (m : ℝ)))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have htend_pow2m : ∀ c : ℝ,
      Tendsto (fun P_S : ℝ ↦
        (m / Ω2) ^ (2 * m) * (c / P_S) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1))
        atTop (nhds 0) := fun c ↦ by
    have h0 : Tendsto (fun P_S : ℝ ↦
        ((m / Ω2) ^ (2 * m) * c ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
          P_S ^ (-(2 * (m : ℝ)))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul htend_inv2m
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hp : (P_S ^ (2 * m))⁻¹ = P_S ^ (-(2 * (m : ℝ))) := by
      rw [← Real.rpow_natCast P_S (2 * m), ← Real.rpow_neg hPS.le]
      push_cast
      rfl
    have hdiv : (c / P_S) ^ (2 * m) = c ^ (2 * m) * (P_S ^ (2 * m))⁻¹ := by
      rw [div_pow, div_eq_mul_inv]
    rw [hdiv]
    calc ((m / Ω2) ^ (2 * m) * c ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
          P_S ^ (-(2 * (m : ℝ)))
        = ((m / Ω2) ^ (2 * m) * c ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) *
            (P_S ^ (2 * m))⁻¹ := by rw [hp]
      _ = (m / Ω2) ^ (2 * m) * (c ^ (2 * m) * (P_S ^ (2 * m))⁻¹) /
            Real.Gamma (((2 * m : ℕ) : ℝ) + 1) := by ring
  have hu3_lim : Tendsto (fun P_S : ℝ ↦ upsilon3Asymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds 0) := by
    by_cases hcond : ct3s < cb1
    · let nu : ℝ := (m : ℝ) * (2 - (N : ℝ))
      let tailConst : ℝ := if N = 2 then Real.log cb1 - Real.log ct3s
        else (cb1 ^ nu - ct3s ^ nu) / nu
      let K : ℝ := 2 * (m : ℝ) * (m / Ω2) ^ (2 * m) *
        (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * Ω0)) ^ (m * N) /
        (Real.Gamma (((2 * m : ℕ) : ℝ) + 1) * Real.Gamma (((m * N : ℕ) : ℝ) + 1)) * tailConst
      have h0 : Tendsto (fun P_S : ℝ ↦ K * P_S ^ (-(2 * (m : ℝ)))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul htend_inv2m
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      have ht3_eq : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 = ct3s / P_S := by
        rw [eq_div_iff hPS.ne', mul_comm, tau3Star_def, mul_max_of_nonneg _ _ hPS.le, mul_zero,
          mul_tau1_const hρ1 hσ2 hPS]
      have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
        rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
      have ht3b1 : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th := by
        rw [ht3_eq, hb1_eq]
        exact div_lt_div_of_pos_right hcond hPS
      rw [upsilon3Asymp_def]
      dsimp only
      simp only [ht3b1, ↓reduceIte]
      rw [ht3_eq, hb1_eq]
      have hct3s_pos : 0 < ct3s := lt_of_lt_of_le hct1_pos (le_max_right 0 _)
      have hcoeff :
          m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0) =
            (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * Ω0)) / P_S := by
        field_simp [hp2.ne', hPS.ne', hΩ0.ne']
      have hpowPS : (P_S ^ (m * N))⁻¹ = P_S ^ (-((m * N : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast P_S (m * N), ← Real.rpow_neg hPS.le]
      have hpow' :
          ((m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * Ω0)) / P_S) ^ (m * N) =
            (m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * Ω0)) ^ (m * N) * P_S ^ (-((m * N : ℕ) : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, hpowPS]
      rw [hcoeff, hpow']
      by_cases hN2 : N = 2
      · simp only [hN2, ↓reduceIte]
        dsimp [K, tailConst]
        simp only [hN2, ↓reduceIte]
        rw [Real.log_div hcb1_pos.ne' hPS.ne', Real.log_div hct3s_pos.ne' hPS.ne',
          sub_sub_sub_cancel_right]
        have hexp : P_S ^ (-((m * 2 : ℕ) : ℝ)) = P_S ^ (-(2 * (m : ℝ))) := by
          push_cast
          ring_nf
        rw [hexp]
        ring
      · simp only [hN2, ↓reduceIte]
        dsimp [K, tailConst]
        simp only [hN2, ↓reduceIte]
        dsimp [nu]
        rw [Real.div_rpow hcb1_pos.le hPS.le,
          Real.div_rpow hct3s_pos.le hPS.le, ← sub_div,
          div_eq_mul_inv (cb1 ^ ((m : ℝ) * (2 - (N : ℝ))) - ct3s ^ ((m : ℝ) * (2 - (N : ℝ))))
            (P_S ^ ((m : ℝ) * (2 - (N : ℝ)))),
          ← Real.rpow_neg hPS.le]
        have hexp : P_S ^ (-((m * N : ℕ) : ℝ)) * P_S ^ (-((m : ℝ) * (2 - (N : ℝ)))) =
            P_S ^ (-(2 * (m : ℝ))) := by
          rw [← Real.rpow_add hPS]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      have ht3_eq : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 = ct3s / P_S := by
        rw [eq_div_iff hPS.ne', mul_comm, tau3Star_def, mul_max_of_nonneg _ _ hPS.le, mul_zero,
          mul_tau1_const hρ1 hσ2 hPS]
      have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
        rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
      have hnot : ¬ (tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) := by
        rw [ht3_eq, hb1_eq]
        exact fun hlt ↦ hcond ((div_lt_div_iff_of_pos_right hPS).mp hlt)
      rw [upsilon3Asymp_def]
      dsimp only
      simp only [hnot, ↓reduceIte]
  let C := gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))
  have h1 : Tendsto (fun P_S : ℝ ↦
      (m / Ω2) ^ (2 * m) * (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ^ (2 * m) /
        Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    refine (htend_pow2m ct2s).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have heq : tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = ct2s / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, tau2Star_def, mul_min_of_nonneg _ _ hPS.le,
        mul_tau1_const hρ1 hσ2 hPS, mul_beta1_const hρ hPS]
    rw [heq]
  have h2 : Tendsto (fun P_S : ℝ ↦
      max 0 ((m / Ω2) ^ (2 * m) * (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ^ (2 * m) /
          Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
        (m / Ω2) ^ (2 * m) * (beta1 η ρ ϖ σSI2 P_S P_th) ^ (2 * m) /
          Real.Gamma (((2 * m : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
    have h0 : Tendsto (fun P_S : ℝ ↦
        max 0 ((m / Ω2) ^ (2 * m) * (cb2 / P_S) ^ (2 * m) / Real.Gamma (((2 * m : ℕ) : ℝ) + 1) -
          (m / Ω2) ^ (2 * m) * (cb1 / P_S) ^ (2 * m) /
            Real.Gamma (((2 * m : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max ((htend_pow2m cb2).sub (htend_pow2m cb1))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, mul_beta1_const hρ hPS]
    have hb2_eq : beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = cb2 / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, mul_beta2_const hρ1 hPS]
    rw [hb1_eq, hb2_eq]
  have h4 : Tendsto (fun P_S : ℝ ↦
      (1 - (m / Ω2) ^ (2 * m) * (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ^ (2 * m) /
        Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) * C) atTop (nhds C) := by
    have h0 : Tendsto (fun P_S : ℝ ↦
        (1 - (m / Ω2) ^ (2 * m) * (cb3s / P_S) ^ (2 * m) /
          Real.Gamma (((2 * m : ℕ) : ℝ) + 1)) * C) atTop (nhds C) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (htend_pow2m cb3s)).mul_const C
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hb3s_eq : beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = cb3s / P_S := by
      rw [eq_div_iff hPS.ne', mul_comm, beta3Star_def, mul_max_of_nonneg _ _ hPS.le,
        mul_beta1_const hρ hPS, mul_beta2_const hρ1 hPS]
    rw [hb3s_eq]
  have htot := ((h1.add h2).add hu3_lim).add h4
  dsimp [C] at htot
  simpa only [outageProbU1NoDLAsymp_def, add_zero, zero_add] using htot

/-- Exact high-SNR asymptotic ratio equivalence for `U₁` without direct link:
`lim_{P_S → ∞} P_1(P_S) / P_1^∞(P_S) = 1`. -/
theorem tendsto_outageProbU1NoDLExact_div_asymp {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦
        outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 /
          outageProbU1NoDLAsymp m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop (nhds 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by positivity
  have hr0 : 0 < m / Ω0 := div_pos hm_pos hΩ0
  let Cfloor := gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))
  have hCfloor_pos : 0 < Cfloor := by
    dsimp [Cfloor]
    rw [gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk0 (mul_pos hr0 (by positivity))
  have h1 := tendsto_outageProbU1NoDL_errorFloor (N := N) (Ω0 := Ω0) hm hΩ2 hη hρ hρ1 hϖ hSI hσ2
    hPth hloop hγ1 ha
  have h2 := tendsto_outageProbU1NoDLAsymp_errorFloor (N := N) (Ω2 := Ω2) hm hΩ0 hη hρ hρ1 hϖ hSI
    hσ2 hPth hloop hγ1 ha
  have hdiv := h1.div h2 hCfloor_pos.ne'
  dsimp [Cfloor] at hCfloor_pos
  rwa [div_self hCfloor_pos.ne'] at hdiv

/-- Diversity order of `U₁` without direct link is `0` due to the nonlinear EH saturation floor:
`lim_{P_S → ∞} (-log P_1(P_S) / log P_S) = 0`. -/
theorem diversityOrder_outageProbU1NoDL {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S : ℝ ↦
        -Real.log (outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) /
          Real.log P_S)
      atTop (nhds 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by positivity
  have hr0 : 0 < m / Ω0 := div_pos hm_pos hΩ0
  let Cfloor := gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))
  have hCfloor_pos : 0 < Cfloor := by
    dsimp [Cfloor]
    rw [gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk0 (mul_pos hr0 (by positivity))
  have hlim := tendsto_outageProbU1NoDL_errorFloor (N := N) (Ω0 := Ω0) hm hΩ2 hη hρ hρ1 hϖ hSI hσ2
    hPth hloop hγ1 ha
  have hlog : Tendsto (fun P_S : ℝ ↦
      -Real.log (outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1))
      atTop (nhds (-Real.log Cfloor)) :=
    (hlim.log hCfloor_pos.ne').neg
  exact hlog.div_atTop Real.tendsto_log_atTop

end Papers.arxiv_2410_21020

end
