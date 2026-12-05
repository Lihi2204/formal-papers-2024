module

/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_07914.ExteriorMASBounded

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Large-`N` Asymptotics and Convergence of Bounded-FS Exterior MAS (`arXiv:2404.07914`)

This module formalizes Sections 4.2 (`\label{asymptotic}`, lines 323–369) and 4.3
(`\label{convMAS1}`, lines 370–400) of Georgios D. Kolezas, George Fikioris, and
John A. Roumeliotis, *Convergence, divergence, and inherent oscillations in MFS solutions of
two-dimensional Laplace-Neumann problems* (`arXiv:2404.07914v1`).

## Main declarations

* **Large-`N` current asymptotics (`\eqref{asyI0}`–`\eqref{asyILodd}`)**:
  `Papers.arxiv_2404_07914.identity4_trig_sum`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedCurrentDFT_zero`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedCurrentDFT_pos`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedCurrent_physical`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedCurrent_unphysical_mean`,
  `Papers.arxiv_2404_07914.extBoundedCurrent_unphysical_oscillation_lower`.
* **Series expansion and convergence of the MAS potential (`\eqref{AscN1}`–`\eqref{Asclim3}`)**:
  `Papers.arxiv_2404_07914.hasSum_extBoundedMASPotential_bilateral`,
  `Papers.arxiv_2404_07914.tendsto_extBoundedMASPotential`.

## Source correspondence

`ex_article.tex`:
* Section 4.2 (`\eqref{asyI0}`–`\eqref{asyILodd}`): `identity4_trig_sum`,
  `tendsto_extBoundedCurrentDFT_zero`, `tendsto_extBoundedCurrentDFT_pos`,
  `tendsto_extBoundedCurrent_physical`, `tendsto_extBoundedCurrent_unphysical_mean`,
  `extBoundedCurrent_unphysical_oscillation_lower`.
* Section 4.3 (`\eqref{AscN2}`–`\eqref{Asclim3}`):
  `hasSum_extBoundedMASPotential_bilateral`, `tendsto_extBoundedMASPotential`.

## Formalization Notes

* Formalization note (Section 4.2, `\eqref{asyILodd}`): for `raux < rcri`, the dominant mean term
  `(I / N) * (rcri / raux) ^ N` governs `I_ℓ` (`tendsto_extBoundedCurrent_unphysical_mean`), while
  the centered oscillatory deviation `I_ℓ - I^{(0)}` grows exponentially on the scale
  `(rcri / raux) ^ ((N + 1) / 2)` (`extBoundedCurrent_unphysical_oscillation_lower`). Replacing
  `I^{(m)}` by `(I / N) * (rcri / raux) ^ m` is not uniform near `m ≈ (N - 1) / 2`, which shifts
  the oscillatory amplitude by a factor depending on `rcyl / rfil` and `raux / rcyl` (see also
  `ExteriorMASTraditional.lean` for `\eqref{asyILodd-prime}`).
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped BigOperators Real Topology

open Complex Filter

/-! ### Section 1: Large-`N` Current Asymptotics (Section 4.2) -/

section CurrentAsymptotics

private lemma geometric_cosine_sum_mul_denom (M : ℕ) (t θ : ℝ) :
    (t ^ 2 - 2 * t * Real.cos θ + 1) *
        ∑ m ∈ Finset.Icc 1 M, t ^ m * Real.cos ((m : ℝ) * θ) =
      t ^ (M + 2) * Real.cos ((M : ℝ) * θ) - t ^ (M + 1) * Real.cos (((M : ℝ) + 1) * θ) -
        t ^ 2 + t * Real.cos θ := by
  induction M with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty, mul_zero,
        Nat.cast_zero, zero_mul, Real.cos_zero, zero_add, one_mul, pow_one]
      ring
  | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), mul_add, ih]
      have hsum_cos : Real.cos (((M : ℝ) + 2) * θ) + Real.cos ((M : ℝ) * θ) =
          2 * Real.cos (((M : ℝ) + 1) * θ) * Real.cos θ := by
        have h1 : ((M : ℝ) + 2) * θ = ((M : ℝ) + 1) * θ + θ := by ring
        have h2 : (M : ℝ) * θ = ((M : ℝ) + 1) * θ - θ := by ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      rw [show ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 by push_cast; ring,
        show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring,
        show M + 1 + 2 = M + 3 by omega, show M + 1 + 1 = M + 2 by omega,
        show t ^ (M + 3) = t ^ (M + 2) * t from pow_succ t (M + 2),
        show t ^ (M + 2) = t ^ (M + 1) * t from pow_succ t (M + 1)]
      linear_combination t ^ (M + 1) * t * hsum_cos

private lemma masRatioParams {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) :
    0 < rcyl ∧ 0 < rfil ∧ 0 < rcyl / rfil ∧ rcyl / rfil < 1 ∧ 0 < raux / rcyl ∧
      raux / rcyl < 1 ∧ 0 < criticalRadius rcyl rfil / raux ∧
      criticalRadius rcyl rfil / raux = (rcyl / rfil) / (raux / rcyl) := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  refine ⟨hrcyl, hrfil, div_pos hrcyl hrfil, (div_lt_one hrfil).mpr h2,
    div_pos hraux hrcyl, (div_lt_one hrcyl).mpr h1,
    div_pos (criticalRadius_pos hrcyl hrfil) hraux, ?_⟩
  rw [criticalRadius_def]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']

/-- Closed-form finite-`N` cosine sum `\eqref{identity4}` for odd `N = 2 * K + 1`. -/
theorem identity4_trig_sum (K : ℕ) {t : ℝ} (ℓ : ℕ)
    (hden : t ^ 2 - 2 * t * Real.cos (2 * Real.pi * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) + 1 ≠ 0) :
    t ^ (2 * K + 1) + 2 * ∑ m ∈ Finset.Icc 1 K,
        t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) =
      t ^ (2 * K + 1) + 2 * (((-1 : ℝ) ^ ℓ * t ^ (K + 1) * (t - 1) *
          Real.cos (Real.pi * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) - t ^ 2 +
          t * Real.cos (2 * Real.pi * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ))) /
        (t ^ 2 - 2 * t * Real.cos (2 * Real.pi * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) + 1)) := by
  let N : ℕ := 2 * K + 1
  let θ : ℝ := 2 * Real.pi * (ℓ : ℝ) / (N : ℝ)
  let α : ℝ := Real.pi * (ℓ : ℝ) / (N : ℝ)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_K : Real.cos ((K : ℝ) * θ) = (-1 : ℝ) ^ ℓ * Real.cos α := by
    have hang : (K : ℝ) * θ = (ℓ : ℝ) * Real.pi - α := by
      dsimp only [θ, α, N]; field_simp [hN_ne]; push_cast; ring
    rw [hang, show (ℓ : ℝ) * Real.pi - α = -(α - (ℓ : ℝ) * Real.pi) by ring, Real.cos_neg,
      Real.cos_sub_nat_mul_pi]
  have hcos_K1 : Real.cos (((K : ℝ) + 1) * θ) = (-1 : ℝ) ^ ℓ * Real.cos α := by
    have hang : ((K : ℝ) + 1) * θ = α + (ℓ : ℝ) * Real.pi := by
      dsimp only [θ, α, N]; field_simp [hN_ne]; push_cast; ring
    rw [hang, Real.cos_add_nat_mul_pi]
  have hmul := geometric_cosine_sum_mul_denom K t θ
  have hsum_ang : ∑ m ∈ Finset.Icc 1 K,
      t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 K, t ^ m * Real.cos ((m : ℝ) * θ) :=
    Finset.sum_congr rfl fun m _ ↦ by congr 2; dsimp only [θ, N]; ring
  rw [hsum_ang]; congr 2
  rw [eq_div_iff hden, mul_comm _ (t ^ 2 - 2 * t * Real.cos θ + 1), hmul, hcos_K, hcos_K1]; ring

private lemma tendsto_one_sub_pow_div_one_sub_pow {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Tendsto (fun N : ℕ ↦ (1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) atTop (𝓝 1) := by
  have hlim_b : Tendsto (fun N : ℕ ↦ 1 - b ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).comp
      (tendsto_add_atTop_nat 1))
  have hlim_a : Tendsto (fun N : ℕ ↦ 1 - a ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).comp
      (tendsto_add_atTop_nat 1))
  simpa [Pi.div_def] using hlim_b.div hlim_a (by norm_num)

private lemma tendsto_nat_mul_pow_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) * q ^ K) atTop (𝓝 0) := by
  have hb : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log q) hb).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' (eventually_ge_atTop 1 |>.mono fun K _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.rpow_one, show -(-Real.log q) * (K : ℝ) = (K : ℝ) * Real.log q by ring,
    ← Real.log_rpow hq0, Real.exp_log (Real.rpow_pos_of_pos hq0 _), Real.rpow_natCast]

/-- Large-`N` asymptotic `\eqref{asyI0}` for the zero-mode DFT `I^{(0)}`:
`(N + 1) * I^{(0)} / (rcri / raux) ^ (N + 1) → I` as `N → ∞`. -/
theorem tendsto_extBoundedCurrentDFT_zero (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        extBoundedCurrentDFT (N + 1) I raux rcyl rfil 0 /
          (criticalRadius rcyl rfil / raux) ^ (N + 1))
      atTop (𝓝 I) := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  have ha : |rcyl / rfil| < 1 := by
    rw [abs_of_nonneg (div_nonneg hrcyl.le hrfil.le), div_lt_one hrfil]; exact h2
  have hb : |raux / rcyl| < 1 := by
    rw [abs_of_nonneg (div_nonneg hraux.le hrcyl.le), div_lt_one hrcyl]; exact h1
  have hratio : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
      extBoundedCurrentDFT (N + 1) I raux rcyl rfil 0 /
        (criticalRadius rcyl rfil / raux) ^ (N + 1)) =
      fun N : ℕ ↦ I * ((1 - (raux / rcyl) ^ (N + 1)) / (1 - (rcyl / rfil) ^ (N + 1))) := by
    funext N
    rw [extBoundedCurrentDFT_zero, criticalRadius_def]
    have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h1a : 1 - (rcyl / rfil) ^ (N + 1) ≠ 0 := by
      have : (rcyl / rfil) ^ (N + 1) < 1 :=
        pow_lt_one₀ (div_nonneg hrcyl.le hrfil.le) ((div_lt_one hrfil).mpr h2) (Nat.succ_ne_zero N)
      linarith
    have hbN : (raux / rcyl) ^ (N + 1) ≠ 0 := (pow_pos (div_pos hraux hrcyl) _).ne'
    have hpow : (rcyl ^ 2 / rfil / raux) ^ (N + 1) =
        (rcyl / rfil) ^ (N + 1) / (raux / rcyl) ^ (N + 1) := by
      rw [← div_pow]; congr 1; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
    rw [hpow]; field_simp [hN_ne, h1a, hbN]
  rw [hratio]
  simpa using (tendsto_one_sub_pow_div_one_sub_pow ha hb).const_mul I

/-- Large-`N` asymptotic `\eqref{asyIm}` for fixed nonzero mode `m ≥ 1`:
`(N + 1) * I^{(m)} / (rcri / raux) ^ m → I` as `N → ∞`. -/
theorem tendsto_extBoundedCurrentDFT_pos (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m : ZMod (N + 1)) /
          (criticalRadius rcyl rfil / raux) ^ m)
      atTop (𝓝 I) := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  have ha0 : 0 < a := div_pos hrcyl hrfil
  have ha1 : a < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr h1
  have hha : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hhb : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have hev : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m : ZMod (N + 1)) /
          (criticalRadius rcyl rfil / raux) ^ m) =ᶠ[atTop]
      fun N : ℕ ↦ I * (((1 + a ^ (N + 1 - 2 * m)) / (1 + b ^ (N + 1 - 2 * m))) *
        ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1)))) := by
    filter_upwards [eventually_ge_atTop (2 * m)] with N hN
    have hm_lt : m < N + 1 := by omega
    have hm_val : (m : ZMod (N + 1)).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod (N + 1)).val ≠ 0 := by rw [hm_val]; omega
    rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_ne, hm_val, criticalRadius_def]
    have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h1a : 1 - a ^ (N + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))).ne'
    have hden_b2 : 1 + b ^ (N + 1 - 2 * m) ≠ 0 := by positivity
    have hsplit_a : a ^ (N + 1 - m) + a ^ m = a ^ m * (1 + a ^ (N + 1 - 2 * m)) := by
      rw [mul_add, mul_one, ← pow_add, show m + (N + 1 - 2 * m) = N + 1 - m by omega, add_comm]
    have hsplit_b : b ^ (N + 1 - m) + b ^ m = b ^ m * (1 + b ^ (N + 1 - 2 * m)) := by
      rw [mul_add, mul_one, ← pow_add, show m + (N + 1 - 2 * m) = N + 1 - m by omega, add_comm]
    have hpow : (rcyl ^ 2 / rfil / raux) ^ m = a ^ m / b ^ m := by
      rw [← div_pow]; congr 1; dsimp only [a, b]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
    change ((N + 1 : ℕ) : ℝ) * ((I / ((N + 1 : ℕ) : ℝ)) * ((a ^ (N + 1 - m) + a ^ m) *
        (1 - b ^ (N + 1))) / ((b ^ (N + 1 - m) + b ^ m) * (1 - a ^ (N + 1)))) /
      (rcyl ^ 2 / rfil / raux) ^ m = _
    rw [hsplit_a, hsplit_b, hpow]
    field_simp [hN_ne, h1a, hden_b2, (pow_pos ha0 m).ne', (pow_pos hb0 m).ne']
  refine Tendsto.congr' hev.symm ?_
  have hshift : Tendsto (fun N : ℕ ↦ N + 1 - 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨k + 2 * m, fun N hN ↦ by omega⟩
  have ha_shift : Tendsto (fun N : ℕ ↦ 1 + a ^ (N + 1 - 2 * m)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hha).comp hshift)
  have hb_shift : Tendsto (fun N : ℕ ↦ 1 + b ^ (N + 1 - 2 * m)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hhb).comp hshift)
  simpa using ((ha_shift.div hb_shift (by norm_num)).mul
    (tendsto_one_sub_pow_div_one_sub_pow hha hhb)).const_mul I

/-- Case 1 (physical regime `rcri < raux`, `\eqref{asyILodd-tsmall}`): as `K → ∞` (`N = 2K + 1`),
the normalized MAS currents `(2K + 1) * I_ℓ` converge uniformly in `ℓ` to
`2 I (-t^2 + t cos(2π ℓ / N)) / (t^2 - 2t cos(2π ℓ / N) + 1)` where `t = rcri / raux < 1`. -/
theorem tendsto_extBoundedCurrent_physical (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hphys : criticalRadius rcyl rfil < raux) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |((2 * K + 1 : ℕ) : ℝ) * extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ -
        2 * I * (-(criticalRadius rcyl rfil / raux) ^ 2 +
            (criticalRadius rcyl rfil / raux) *
              Real.cos (masAngle (2 * K + 1) ℓ)) /
          ((criticalRadius rcyl rfil / raux) ^ 2 -
            2 * (criticalRadius rcyl rfil / raux) *
              Real.cos (masAngle (2 * K + 1) ℓ) + 1)| < ε := by
  obtain ⟨hrcyl, hrfil, ha0, ha1, hb0, hb1, ht0, ht_eq⟩ := masRatioParams hraux h1 h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  set t : ℝ := criticalRadius rcyl rfil / raux
  have hha : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hhb : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have ht1 : t < 1 := (div_lt_one hraux).mpr hphys
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  have hab_lt : a < b := by rw [← div_lt_one hb0, ← ht_eq]; exact ht1
  set q : ℝ := max t b
  have hq0 : 0 < q := lt_of_lt_of_le ht0 (le_max_left _ _)
  have hq1 : q < 1 := max_lt ht1 hb1
  have hden_t : ∀ θ : ℝ, (1 - t) ^ 2 ≤ t ^ 2 - 2 * t * Real.cos θ + 1 := fun θ ↦ by
    have hcos : 2 * t * Real.cos θ ≤ 2 * t * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity)
    nlinarith
  have hden_pos : ∀ θ : ℝ, t ^ 2 - 2 * t * Real.cos θ + 1 ≠ 0 := fun θ ↦
    (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr ht1)) (hden_t θ)).ne'
  have hlim_err : Tendsto (fun K : ℕ ↦
      |I| * (t ^ (2 * K + 1) * (1 + (1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1))) +
        2 * (K : ℝ) * (((1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1)) * 2 +
          1 / (1 - a ^ (2 * K + 1))) * q ^ (K + 1)) +
        (t ^ (2 * K + 1) + 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2)))
      atTop (𝓝 0) := by
    have heven_top : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun K hK ↦ by omega⟩
    have hodd : Tendsto (fun K : ℕ ↦ 2 * K + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun K hK ↦ by omega⟩
    have ht_pow : Tendsto (fun K : ℕ ↦ t ^ (2 * K + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos ht0]; exact ht1)).comp hodd
    have hK_q : Tendsto (fun K : ℕ ↦ (K : ℝ) * q ^ (K + 1)) atTop (𝓝 0) := by
      simpa [pow_succ, mul_assoc] using (tendsto_nat_mul_pow_zero hq0 hq1).mul_const q
    have h_ratio : Tendsto (fun K : ℕ ↦ (1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1)))
        atTop (𝓝 1) := (tendsto_one_sub_pow_div_one_sub_pow hha hhb).comp heven_top
    have h_inv_a : Tendsto (fun K : ℕ ↦ 1 / (1 - a ^ (2 * K + 1))) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hha).comp hodd)) (by norm_num)
    have ht_K1 : Tendsto (fun K : ℕ ↦ t ^ (K + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos ht0]; exact ht1)).comp
        (tendsto_add_atTop_nat 1)
    have h1' : Tendsto (fun K : ℕ ↦
        t ^ (2 * K + 1) * (1 + (1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1)))) atTop (𝓝 0) := by
      simpa using ht_pow.mul ((tendsto_const_nhds (x := (1 : ℝ))).add h_ratio)
    have h2' : Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) * (((1 - b ^ (2 * K + 1)) /
        (1 - a ^ (2 * K + 1)) * 2 + 1 / (1 - a ^ (2 * K + 1))) * q ^ (K + 1))) atTop (𝓝 0) := by
      have hmul :=
        (hK_q.mul ((h_ratio.mul (tendsto_const_nhds (x := (2 : ℝ)))).add h_inv_a)).const_mul 2
      have hmul' : Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) * (((1 - b ^ (2 * K + 1)) /
          (1 - a ^ (2 * K + 1)) * 2 + 1 / (1 - a ^ (2 * K + 1))) * q ^ (K + 1)))
          atTop (𝓝 (2 * (0 * (1 * 2 + 1 / (1 - 0))))) :=
        hmul.congr fun K ↦ by ring
      simpa only [mul_zero, sub_zero, div_one, mul_one, zero_mul] using hmul'
    have h3' : Tendsto (fun K : ℕ ↦ t ^ (2 * K + 1) +
        2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2) atTop (𝓝 0) := by
      simpa using ht_pow.add
        ((((ht_K1.mul_const |t - 1|).add (ht_K1.mul_const |t - 1|)).const_mul 2).div_const
          ((1 - t) ^ 2))
    simpa using ((h1'.add h2').add h3').const_mul |I|
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim_err.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨K₀, fun K hK ℓ ↦ ?_⟩
  let N : ℕ := 2 * K + 1
  have hN_odd : Odd N := ⟨K, rfl⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_half : (N - 1) / 2 = K := by omega
  have hIℓ := extBoundedCurrent_eq_cosine_sum_of_odd hN_odd I raux rcyl rfil ℓ
  have hid4 := identity4_trig_sum K ℓ.val (hden_pos (2 * Real.pi * (ℓ.val : ℝ) / (N : ℝ)))
  have h1a_pos : 0 < 1 - a ^ N := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have h1b_pos : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have h_zero : |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 - I * t ^ N| ≤
      |I| * (t ^ N * (1 + (1 - b ^ N) / (1 - a ^ N))) := by
    have heq0 : (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 =
        I * t ^ N * ((1 - b ^ N) / (1 - a ^ N)) := by
      rw [extBoundedCurrentDFT_zero]
      change (N : ℝ) * ((I / (N : ℝ)) * (a ^ N * (1 - b ^ N)) / (b ^ N * (1 - a ^ N))) = _
      rw [ht_pow_eq N]; field_simp [hN_ne, h1a_pos.ne', (pow_pos hb0 N).ne']
    rw [heq0, show I * t ^ N * ((1 - b ^ N) / (1 - a ^ N)) - I * t ^ N =
        I * (t ^ N * ((1 - b ^ N) / (1 - a ^ N) - 1)) by ring,
      abs_mul, abs_mul, abs_of_pos (pow_pos ht0 N)]
    have htri : |(1 - b ^ N) / (1 - a ^ N) - 1| ≤ 1 + (1 - b ^ N) / (1 - a ^ N) := by
      rw [abs_sub_comm]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_one, abs_of_nonneg (div_nonneg h1b_pos.le h1a_pos.le)])
    gcongr
  have h_mid : ∀ m ∈ Finset.Icc 1 K,
      |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m| ≤
        |I| * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < N := by omega
    have hm_val : (m : ZMod N).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod N).val ≠ 0 := by rw [hm_val]; omega
    have heqm : (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) =
        I * ((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)) * ((1 - b ^ N) / (1 - a ^ N)) := by
      rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_ne, hm_val]
      change (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
          ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) = _
      have hbm : b ^ (N - m) + b ^ m ≠ 0 := by positivity
      field_simp [hN_ne, h1a_pos.ne', hbm]
    have hsplit : (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m =
        I * ((((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) - t ^ m) *
            ((1 - b ^ N) / (1 - a ^ N))) +
          t ^ m * (((1 - b ^ N) / (1 - a ^ N)) - 1)) := by
      rw [heqm]; ring
    have h_diff1 : |(a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) - t ^ m| ≤ 2 * q ^ (K + 1) := by
      have hbm_pos : 0 < b ^ (N - m) + b ^ m := by positivity
      have hbm_ge : b ^ m ≤ b ^ (N - m) + b ^ m := le_add_of_nonneg_left (pow_nonneg hb0.le _)
      rw [ht_pow_eq m, div_sub_div _ _ hbm_pos.ne' (pow_pos hb0 m).ne', abs_div,
        abs_of_pos (mul_pos hbm_pos (pow_pos hb0 m))]
      have hnum : |(a ^ (N - m) + a ^ m) * b ^ m - (b ^ (N - m) + b ^ m) * a ^ m| =
          |a ^ (N - m) * b ^ m - a ^ m * b ^ (N - m)| := by congr 1; ring
      rw [hnum]
      have h1_le : a ^ (N - m) * b ^ m / ((b ^ (N - m) + b ^ m) * b ^ m) ≤ q ^ (K + 1) := by
        calc a ^ (N - m) * b ^ m / ((b ^ (N - m) + b ^ m) * b ^ m)
            ≤ a ^ (N - m) * b ^ m / (b ^ m * b ^ m) := by gcongr
          _ = (a ^ m / b ^ m) * a ^ (N - 2 * m) := by
              rw [show N - m = m + (N - 2 * m) by omega, pow_add (a := a) m (N - 2 * m)]
              field_simp [(pow_pos hb0 m).ne']
          _ = t ^ m * a ^ (N - 2 * m) := by rw [← ht_pow_eq m]
          _ ≤ q ^ m * q ^ (N - 2 * m) :=
              mul_le_mul (pow_le_pow_left₀ ht0.le (le_max_left _ _) _)
                (pow_le_pow_left₀ ha0.le (le_trans hab_lt.le (le_max_right _ _)) _)
                (pow_nonneg ha0.le _) (pow_nonneg hq0.le _)
          _ = q ^ (N - m) := by rw [← pow_add, show m + (N - 2 * m) = N - m by omega]
          _ ≤ q ^ (K + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have h2_le : a ^ m * b ^ (N - m) / ((b ^ (N - m) + b ^ m) * b ^ m) ≤ q ^ (K + 1) := by
        calc a ^ m * b ^ (N - m) / ((b ^ (N - m) + b ^ m) * b ^ m)
            ≤ a ^ m * b ^ (N - m) / (b ^ m * b ^ m) := by gcongr
          _ = (a ^ m / b ^ m) * b ^ (N - 2 * m) := by
              rw [show N - m = m + (N - 2 * m) by omega, pow_add (a := b)]
              field_simp [(pow_pos hb0 m).ne']
          _ = t ^ m * b ^ (N - 2 * m) := by rw [← ht_pow_eq m]
          _ ≤ q ^ m * q ^ (N - 2 * m) :=
              mul_le_mul (pow_le_pow_left₀ ht0.le (le_max_left _ _) _)
                (pow_le_pow_left₀ hb0.le (le_max_right _ _) _)
                (pow_nonneg hb0.le _) (pow_nonneg hq0.le _)
          _ = q ^ (N - m) := by rw [← pow_add, show m + (N - 2 * m) = N - m by omega]
          _ ≤ q ^ (K + 1) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      calc |a ^ (N - m) * b ^ m - a ^ m * b ^ (N - m)| / ((b ^ (N - m) + b ^ m) * b ^ m)
          ≤ (a ^ (N - m) * b ^ m + a ^ m * b ^ (N - m)) / ((b ^ (N - m) + b ^ m) * b ^ m) := by
            gcongr
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
        _ = a ^ (N - m) * b ^ m / ((b ^ (N - m) + b ^ m) * b ^ m) +
              a ^ m * b ^ (N - m) / ((b ^ (N - m) + b ^ m) * b ^ m) := add_div _ _ _
        _ ≤ q ^ (K + 1) + q ^ (K + 1) := add_le_add h1_le h2_le
        _ = 2 * q ^ (K + 1) := by ring
    have h_diff2 : |t ^ m * ((1 - b ^ N) / (1 - a ^ N) - 1)| ≤
        (1 / (1 - a ^ N)) * q ^ (K + 1) := by
      have haN_lt : a ^ N < b ^ N := pow_lt_pow_left₀ hab_lt ha0.le (by omega)
      have hrat_le : (1 - b ^ N) / (1 - a ^ N) ≤ 1 := (div_le_one h1a_pos).mpr (by linarith)
      have habs_eq : |(1 - b ^ N) / (1 - a ^ N) - 1| = (b ^ N - a ^ N) / (1 - a ^ N) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hrat_le), neg_sub, one_sub_div h1a_pos.ne']
        congr 1; ring
      have htm_le : t ^ m ≤ 1 := pow_le_one₀ ht0.le ht1.le
      have hbN_le : b ^ N ≤ q ^ (K + 1) :=
        (pow_le_pow_left₀ hb0.le (le_max_right _ _) N).trans
          (pow_le_pow_of_le_one hq0.le hq1.le (by omega))
      rw [abs_mul, abs_of_pos (pow_pos ht0 m), habs_eq]
      calc t ^ m * ((b ^ N - a ^ N) / (1 - a ^ N))
          ≤ 1 * ((b ^ N - a ^ N) / (1 - a ^ N)) :=
            mul_le_mul_of_nonneg_right htm_le (by positivity)
        _ ≤ b ^ N / (1 - a ^ N) := by rw [one_mul]; gcongr; linarith [pow_nonneg ha0.le N]
        _ = (1 / (1 - a ^ N)) * b ^ N := by ring
        _ ≤ (1 / (1 - a ^ N)) * q ^ (K + 1) := by gcongr
    rw [hsplit, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg I)
    rw [abs_mul, abs_of_nonneg (div_nonneg h1b_pos.le h1a_pos.le),
      add_mul _ _ (q ^ (K + 1)), mul_assoc _ 2 (q ^ (K + 1)), mul_comm _ (2 * q ^ (K + 1))]
    exact add_le_add (mul_le_mul_of_nonneg_right h_diff1 (div_nonneg h1b_pos.le h1a_pos.le)) h_diff2
  let θ : ℝ := masAngle N ℓ
  have hθ : θ = 2 * Real.pi * (ℓ.val : ℝ) / (N : ℝ) := rfl
  have hcos_sum :
      |(N : ℝ) * extBoundedCurrent N I raux rcyl rfil ℓ -
        I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
          t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))| ≤
      |I| * (t ^ N * (1 + (1 - b ^ N) / (1 - a ^ N)) +
        2 * (K : ℝ) * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) := by
    rw [hIℓ, hK_half]
    have hcongr : ∑ m ∈ Finset.Icc 1 K,
        ((N : ℝ) * (2 * (extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
          Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))) -
         I * (2 * (t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))))) =
        ∑ m ∈ Finset.Icc 1 K,
          2 * (((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    have hdiff_eq :
        (N : ℝ) * (extBoundedCurrentDFT N I raux rcyl rfil 0 +
          2 * ∑ m ∈ Finset.Icc 1 K,
            extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) -
          I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
            t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) =
          ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 - I * t ^ N) +
          2 * ∑ m ∈ Finset.Icc 1 K,
            ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
      calc (N : ℝ) * (extBoundedCurrentDFT N I raux rcyl rfil 0 + 2 * ∑ m ∈ Finset.Icc 1 K,
              extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) -
            I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
              t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))
          = ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 - I * t ^ N) +
            (∑ m ∈ Finset.Icc 1 K, (N : ℝ) * (2 * (extBoundedCurrentDFT N I raux rcyl rfil
                (m : ZMod N) * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))) -
             ∑ m ∈ Finset.Icc 1 K, I * (2 * (t ^ m *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))))) := by
              simp only [Finset.mul_sum, mul_add]; ring
        _ = ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 - I * t ^ N) +
            ∑ m ∈ Finset.Icc 1 K,
              ((N : ℝ) * (2 * (extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))) -
               I * (2 * (t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))))) := by
              rw [← Finset.sum_sub_distrib]
        _ = _ := by rw [hcongr, Finset.mul_sum]
    rw [hdiff_eq]
    have hsum_le : ∑ m ∈ Finset.Icc 1 K,
          |((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| ≤
        (K : ℝ) * (|I| * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) := by
      calc ∑ m ∈ Finset.Icc 1 K,
            |((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))|
          ≤ ∑ _m ∈ Finset.Icc 1 K,
              (|I| * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
              (h_mid m hm)
        _ = (K : ℝ) *
              (|I| * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have h2sum : |2 * ∑ m ∈ Finset.Icc 1 K,
          ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| ≤
        |I| * (2 * (K : ℝ) *
          (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) := by
      calc |2 * ∑ m ∈ Finset.Icc 1 K,
              ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))|
          = 2 * |∑ m ∈ Finset.Icc 1 K,
              ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| := by
              rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * ∑ m ∈ Finset.Icc 1 K,
              |((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) - I * t ^ m) *
                Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ 2 * ((K : ℝ) * (|I| * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) *
              q ^ (K + 1)))) := by gcongr
        _ = _ := by ring
    have hs := add_le_add h_zero h2sum
    refine (abs_add_le _ _).trans (hs.trans_eq ?_)
    ring
  have hid_tail :
      |I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
          t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) -
        2 * I * (-t ^ 2 + t * Real.cos θ) / (t ^ 2 - 2 * t * Real.cos θ + 1)| ≤
      |I| * (t ^ N + 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2) := by
    have hsum_eq : ∑ m ∈ Finset.Icc 1 K, t ^ m * Real.cos ((m : ℝ) * θ) =
        ∑ m ∈ Finset.Icc 1 K, t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) :=
      Finset.sum_congr rfl fun m _ ↦ by congr 2; dsimp only [θ]; rw [masAngle_def]; ring
    have hid4' : t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K, t ^ m * Real.cos ((m : ℝ) * θ) =
        t ^ N + 2 * (((-1 : ℝ) ^ ℓ.val * t ^ (K + 1) * (t - 1) *
            Real.cos (Real.pi * (ℓ.val : ℝ) / (N : ℝ)) - t ^ 2 + t * Real.cos θ) /
          (t ^ 2 - 2 * t * Real.cos θ + 1)) := by
      rw [hsum_eq]; exact hid4
    rw [← hsum_eq, hid4']
    have hsplit_tail :
        I * (t ^ N + 2 * (((-1 : ℝ) ^ ℓ.val * t ^ (K + 1) * (t - 1) *
            Real.cos (Real.pi * (ℓ.val : ℝ) / (N : ℝ)) - t ^ 2 + t * Real.cos θ) /
          (t ^ 2 - 2 * t * Real.cos θ + 1))) -
          2 * I * (-t ^ 2 + t * Real.cos θ) / (t ^ 2 - 2 * t * Real.cos θ + 1) =
        I * (t ^ N + 2 * ((-1 : ℝ) ^ ℓ.val * t ^ (K + 1) * (t - 1) *
            Real.cos (Real.pi * (ℓ.val : ℝ) / (N : ℝ))) /
          (t ^ 2 - 2 * t * Real.cos θ + 1)) := by ring
    rw [hsplit_tail, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg I)
    have hden_ge := hden_t θ
    have hden_gt : 0 < t ^ 2 - 2 * t * Real.cos θ + 1 :=
      lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr ht1)) hden_ge
    have hnum_le : |(-1 : ℝ) ^ ℓ.val * t ^ (K + 1) * (t - 1) *
          Real.cos (Real.pi * (ℓ.val : ℝ) / (N : ℝ))| ≤ t ^ (K + 1) * |t - 1| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos ht0 _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_of_pos (pow_pos ht0 N)]) ?_)
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hden_gt]
    calc 2 * |(-1 : ℝ) ^ ℓ.val * t ^ (K + 1) * (t - 1) *
            Real.cos (Real.pi * (ℓ.val : ℝ) / (N : ℝ))| /
          (t ^ 2 - 2 * t * Real.cos θ + 1)
        ≤ 2 * (t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2 :=
          div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos (sub_pos.mpr ht1)) hden_ge
      _ ≤ 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2 := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  have hbound :
      |(N : ℝ) * extBoundedCurrent N I raux rcyl rfil ℓ -
        2 * I * (-t ^ 2 + t * Real.cos θ) / (t ^ 2 - 2 * t * Real.cos θ + 1)| ≤
      |I| * (t ^ N * (1 + (1 - b ^ N) / (1 - a ^ N)) +
        2 * (K : ℝ) * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1)) +
        (t ^ N + 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2)) := by
    calc |(N : ℝ) * extBoundedCurrent N I raux rcyl rfil ℓ -
            2 * I * (-t ^ 2 + t * Real.cos θ) / (t ^ 2 - 2 * t * Real.cos θ + 1)|
        ≤ |(N : ℝ) * extBoundedCurrent N I raux rcyl rfil ℓ -
            I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
              t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)))| +
          |I * (t ^ N + 2 * ∑ m ∈ Finset.Icc 1 K,
              t ^ m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) -
            2 * I * (-t ^ 2 + t * Real.cos θ) / (t ^ 2 - 2 * t * Real.cos θ + 1)| :=
          abs_sub_le _ _ _
      _ ≤ _ := by
          have hs := add_le_add hcos_sum hid_tail
          linarith [show |I| * (t ^ N * (1 + (1 - b ^ N) / (1 - a ^ N)) +
              2 * (K : ℝ) * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1))) +
            |I| * (t ^ N + 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2) =
            |I| * (t ^ N * (1 + (1 - b ^ N) / (1 - a ^ N)) +
              2 * (K : ℝ) * (((1 - b ^ N) / (1 - a ^ N) * 2 + 1 / (1 - a ^ N)) * q ^ (K + 1)) +
              (t ^ N + 2 * (t ^ (K + 1) * |t - 1| + t ^ (K + 1) * |t - 1|) / (1 - t) ^ 2)) by ring]
  have hK0_bound := hK₀ K hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK0_bound
  exact lt_of_le_of_lt hbound (by simpa [N, mul_assoc] using hK0_bound)

/-- Case 2 dominant mean (`raux < rcri`, `\eqref{asyILodd}`): as `K → ∞` (`N = 2K + 1`),
`(2K + 1) * I_ℓ / (rcri / raux) ^ (2K + 1) → I` uniformly in `ℓ`. -/
theorem tendsto_extBoundedCurrent_unphysical_mean (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hunphys : raux < criticalRadius rcyl rfil) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ ℓ : Fin (2 * K + 1),
      |((2 * K + 1 : ℕ) : ℝ) * extBoundedCurrent (2 * K + 1) I raux rcyl rfil ℓ /
          (criticalRadius rcyl rfil / raux) ^ (2 * K + 1) - I| < ε := by
  obtain ⟨hrcyl, hrfil, ha0, ha1, hb0, hb1, ht0, ht_eq⟩ := masRatioParams hraux h1 h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  set t : ℝ := criticalRadius rcyl rfil / raux
  have hha : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hhb : |b| < 1 := by rw [abs_of_pos hb0]; exact hb1
  have ht_gt : 1 < t := (one_lt_div hraux).mpr hunphys
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  have htinv0 : 0 < t⁻¹ := inv_pos.mpr ht0
  have htinv1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht_gt
  have hlim : Tendsto (fun K : ℕ ↦
      |I| * (|(1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1)) - 1| +
        4 * ((1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1))) * ((K : ℝ) * t⁻¹ ^ (K + 1))))
      atTop (𝓝 0) := by
    have heven_top : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun K hK ↦ by omega⟩
    have h_ratio : Tendsto (fun K : ℕ ↦ (1 - b ^ (2 * K + 1)) / (1 - a ^ (2 * K + 1)))
        atTop (𝓝 1) := (tendsto_one_sub_pow_div_one_sub_pow hha hhb).comp heven_top
    have hK_t : Tendsto (fun K : ℕ ↦ (K : ℝ) * t⁻¹ ^ (K + 1)) atTop (𝓝 0) := by
      simpa [pow_succ, mul_assoc] using (tendsto_nat_mul_pow_zero htinv0 htinv1).mul_const t⁻¹
    simpa using ((h_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.add
      ((h_ratio.const_mul 4).mul hK_t)).const_mul |I|
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨K₀, fun K hK ℓ ↦ ?_⟩
  let N : ℕ := 2 * K + 1
  have hN_odd : Odd N := ⟨K, rfl⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1a_pos : 0 < 1 - a ^ N := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have h1b_pos : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have htN_pos : 0 < t ^ N := pow_pos ht0 N
  have heq0 : (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil 0 / t ^ N =
      I * ((1 - b ^ N) / (1 - a ^ N)) := by
    rw [extBoundedCurrentDFT_zero]
    change (N : ℝ) * ((I / (N : ℝ)) * (a ^ N * (1 - b ^ N)) / (b ^ N * (1 - a ^ N))) / t ^ N = _
    rw [ht_pow_eq N]; field_simp [hN_ne, h1a_pos.ne', (pow_pos hb0 N).ne', (pow_pos ha0 N).ne']
  have hmid : ∀ m ∈ Finset.Icc 1 K,
      |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| ≤
        2 * |I| * ((1 - b ^ N) / (1 - a ^ N)) * t ^ K := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < N := by omega
    have hm_val : (m : ZMod N).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod N).val ≠ 0 := by rw [hm_val]; omega
    rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_ne, hm_val]
    have hnum_le : a ^ (N - m) + a ^ m ≤ 2 * a ^ m := by
      have : a ^ (N - m) ≤ a ^ m := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
      linarith
    have hden_ge : b ^ m ≤ b ^ (N - m) + b ^ m := le_add_of_nonneg_left (pow_nonneg hb0.le _)
    have hquot : (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) ≤ 2 * t ^ m := by
      calc (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)
          ≤ (2 * a ^ m) / b ^ m := div_le_div₀ (by positivity) hnum_le (pow_pos hb0 m) hden_ge
        _ = 2 * t ^ m := by rw [ht_pow_eq m]; ring
    have htm_le : t ^ m ≤ t ^ K := pow_le_pow_right₀ ht_gt.le hm.2
    have heqm : (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
          ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) =
        I * ((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)) * ((1 - b ^ N) / (1 - a ^ N)) := by
      have hbm : b ^ (N - m) + b ^ m ≠ 0 := by positivity
      field_simp [hN_ne, h1a_pos.ne', hbm]
    change |(N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
        ((b ^ (N - m) + b ^ m) * (1 - a ^ N)))| ≤ _
    have hq_nn : 0 ≤ (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) :=
      div_nonneg (add_nonneg (pow_nonneg ha0.le _) (pow_nonneg ha0.le _))
        (add_nonneg (pow_nonneg hb0.le _) (pow_nonneg hb0.le _))
    rw [heqm, abs_mul, abs_mul, abs_of_nonneg hq_nn,
      abs_of_nonneg (div_nonneg h1b_pos.le h1a_pos.le)]
    calc |I| * ((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)) * ((1 - b ^ N) / (1 - a ^ N))
        ≤ |I| * (2 * t ^ K) * ((1 - b ^ N) / (1 - a ^ N)) := by
          gcongr; exact hquot.trans (by gcongr)
      _ = 2 * |I| * ((1 - b ^ N) / (1 - a ^ N)) * t ^ K := by ring
  rw [extBoundedCurrent_eq_cosine_sum_of_odd hN_odd]
  have hK_half : (N - 1) / 2 = K := by omega
  rw [hK_half, mul_add ((N : ℝ)), add_div, heq0]
  have hsplit : I * ((1 - b ^ N) / (1 - a ^ N)) + (N : ℝ) * (2 * ∑ m ∈ Finset.Icc 1 K,
        extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
          Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))) / t ^ N - I =
      I * (((1 - b ^ N) / (1 - a ^ N)) - 1) +
        (2 / t ^ N) * ∑ m ∈ Finset.Icc 1 K,
          ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
    have hcos_sum_eq : ∑ m ∈ Finset.Icc 1 K,
          ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) =
        (N : ℝ) * ∑ m ∈ Finset.Icc 1 K,
          extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) *
            Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcos_sum_eq]; ring
  rw [hsplit]
  have hsum_abs : |∑ m ∈ Finset.Icc 1 K,
        ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
          Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| ≤
      (K : ℝ) * (2 * |I| * ((1 - b ^ N) / (1 - a ^ N)) * t ^ K) := by
    calc |∑ m ∈ Finset.Icc 1 K,
            ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 1 K,
            |((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 K, (2 * |I| * ((1 - b ^ N) / (1 - a ^ N)) * t ^ K) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hmid m hm)
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hbound_a : |I * (((1 - b ^ N) / (1 - a ^ N)) - 1)| =
      |I| * |(1 - b ^ N) / (1 - a ^ N) - 1| := abs_mul _ _
  have hbound_b : |(2 / t ^ N) * ∑ m ∈ Finset.Icc 1 K,
        ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
          Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))| ≤
      |I| * (4 * ((1 - b ^ N) / (1 - a ^ N)) * ((K : ℝ) * t⁻¹ ^ (K + 1))) := by
    rw [abs_mul, abs_of_pos (div_pos two_pos htN_pos)]
    calc (2 / t ^ N) * |∑ m ∈ Finset.Icc 1 K,
            ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) *
              Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ))|
        ≤ (2 / t ^ N) * ((K : ℝ) * (2 * |I| * ((1 - b ^ N) / (1 - a ^ N)) * t ^ K)) := by gcongr
      _ = |I| * (4 * ((1 - b ^ N) / (1 - a ^ N)) * ((K : ℝ) * t⁻¹ ^ (K + 1))) := by
          rw [inv_pow, show N = K + (K + 1) by omega, pow_add]
          field_simp [(pow_pos ht0 K).ne', (pow_pos ht0 (K + 1)).ne']; ring
  have hbound := (abs_add_le _ _).trans (add_le_add hbound_a.le hbound_b)
  rw [← mul_add] at hbound
  have hK0_bound := hK₀ K hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK0_bound
  exact lt_of_le_of_lt hbound (by simpa [N] using hK0_bound)

/-- Case 2 exponential oscillatory lower bound (`raux < rcri`, `\eqref{asyILodd}`): for odd
`N = 2K + 1`, the centered oscillation at `ℓ = 0` satisfies
`|(2K + 1) * (I_0 - I^{(0)})| ≥ |I| * (rcri / raux) ^ K` (exponentially growing on the
scale `(rcri / raux) ^ ((N + 1) / 2)`). -/
theorem extBoundedCurrent_unphysical_oscillation_lower (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hunphys : raux < criticalRadius rcyl rfil) {K : ℕ} (hK : 1 ≤ K) :
    |I| * (criticalRadius rcyl rfil / raux) ^ K ≤
      ((2 * K + 1 : ℕ) : ℝ) * |extBoundedCurrent (2 * K + 1) I raux rcyl rfil 0 -
        extBoundedCurrentDFT (2 * K + 1) I raux rcyl rfil 0| := by
  obtain ⟨hrcyl, hrfil, ha0, ha1, hb0, hb1, ht0, ht_eq⟩ := masRatioParams hraux h1 h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  set t : ℝ := criticalRadius rcyl rfil / raux
  have ht_gt : 1 < t := (one_lt_div hraux).mpr hunphys
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  have hba_lt : b < a := by rw [← one_lt_div hb0, ← ht_eq]; exact ht_gt
  let N : ℕ := 2 * K + 1
  have hN_odd : Odd N := ⟨K, rfl⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1a_pos : 0 < 1 - a ^ N := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have h1b_pos : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have h1b_ge : 1 - a ^ N ≤ 1 - b ^ N := by
    linarith [pow_lt_pow_left₀ hba_lt hb0.le (by omega : N ≠ 0)]
  have hrat_ge : 1 ≤ (1 - b ^ N) / (1 - a ^ N) := (one_le_div h1a_pos).mpr h1b_ge
  have hI0 := extBoundedCurrent_eq_cosine_sum_of_odd hN_odd I raux rcyl rfil 0
  have hK_half : (N - 1) / 2 = K := by omega
  have hterm : ∀ m ∈ Finset.Icc 1 K,
      (1 / 2 : ℝ) * |I| * t ^ m ≤
        |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < N := by omega
    have hm_val : (m : ZMod N).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod N).val ≠ 0 := by rw [hm_val]; omega
    rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_ne, hm_val]
    have hnum_ge : a ^ m ≤ a ^ (N - m) + a ^ m := le_add_of_nonneg_left (pow_nonneg ha0.le _)
    have hden_le : b ^ (N - m) + b ^ m ≤ 2 * b ^ m := by
      have : b ^ (N - m) ≤ b ^ m := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
      linarith
    have hquot : (1 / 2 : ℝ) * t ^ m ≤ (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) := by
      calc (1 / 2 : ℝ) * t ^ m = a ^ m / (2 * b ^ m) := by rw [ht_pow_eq m]; ring
        _ ≤ (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) :=
          div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    have heqm : (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
          ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) =
        I * ((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)) * ((1 - b ^ N) / (1 - a ^ N)) := by
      have hbm : b ^ (N - m) + b ^ m ≠ 0 := by positivity
      field_simp [hN_ne, h1a_pos.ne', hbm]
    change _ ≤ |(N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
        ((b ^ (N - m) + b ^ m) * (1 - a ^ N)))|
    have hq_nn : 0 ≤ (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) :=
      div_nonneg (add_nonneg (pow_nonneg ha0.le _) (pow_nonneg ha0.le _))
        (add_nonneg (pow_nonneg hb0.le _) (pow_nonneg hb0.le _))
    rw [heqm, abs_mul, abs_mul, abs_of_nonneg hq_nn,
      abs_of_nonneg (div_nonneg h1b_pos.le h1a_pos.le)]
    calc (1 / 2 : ℝ) * |I| * t ^ m = |I| * ((1 / 2 : ℝ) * t ^ m) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hquot (abs_nonneg I)) hrat_ge
          zero_le_one (by positivity)
  have hsgn : ∀ m ∈ Finset.Icc 1 K,
      |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| =
        (if 0 ≤ I then 1 else -1) *
          ((N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < N := by omega
    have hm_val : (m : ZMod N).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod N).val ≠ 0 := by rw [hm_val]; omega
    rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hm_ne, hm_val]
    have hnum_pos : 0 < (a ^ (N - m) + a ^ m) * (1 - b ^ N) := by positivity
    have hden_pos : 0 < (b ^ (N - m) + b ^ m) * (1 - a ^ N) := by positivity
    have hpos_fac : 0 < (a ^ (N - m) + a ^ m) * (1 - b ^ N) /
        ((b ^ (N - m) + b ^ m) * (1 - a ^ N)) := div_pos hnum_pos hden_pos
    have heqm : (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
          ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) =
        I * ((a ^ (N - m) + a ^ m) * (1 - b ^ N) / ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) := by
      have hbm : b ^ (N - m) + b ^ m ≠ 0 := by positivity
      field_simp [hN_ne, h1a_pos.ne', hbm]
    change |(N : ℝ) * _| = (if 0 ≤ I then 1 else -1) * ((N : ℝ) * _)
    rw [heqm, abs_mul, abs_of_pos hpos_fac]
    split_ifs with hI
    · rw [abs_of_nonneg hI, one_mul]
    · rw [abs_of_neg (lt_of_not_ge hI)]; ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiff : (N : ℝ) * |extBoundedCurrent N I raux rcyl rfil 0 -
        extBoundedCurrentDFT N I raux rcyl rfil 0| =
      2 * ∑ m ∈ Finset.Icc 1 K,
        |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
    have hsum_sgn : |∑ m ∈ Finset.Icc 1 K,
          (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| =
        ∑ m ∈ Finset.Icc 1 K,
          |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
      have hpos_sum : (0 : ℝ) ≤ (if 0 ≤ I then (1 : ℝ) else -1) *
          ∑ m ∈ Finset.Icc 1 K, (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) := by
        rw [Finset.mul_sum]
        exact Finset.sum_nonneg fun m hm ↦ by rw [← hsgn m hm]; exact abs_nonneg _
      calc |∑ m ∈ Finset.Icc 1 K, (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)|
          = |(if 0 ≤ I then (1 : ℝ) else -1) * ∑ m ∈ Finset.Icc 1 K,
              (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
            rw [abs_mul]; split_ifs <;> simp
        _ = (if 0 ≤ I then (1 : ℝ) else -1) * ∑ m ∈ Finset.Icc 1 K,
              (N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N) :=
            abs_of_nonneg hpos_sum
        _ = ∑ m ∈ Finset.Icc 1 K,
              |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ (hsgn m hm).symm
    nth_rw 1 [← abs_of_pos hN_pos]
    rw [← abs_mul, hI0, hK_half]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      add_sub_cancel_left]
    rw [← mul_assoc, mul_comm (N : ℝ) 2, mul_assoc, Finset.mul_sum, abs_mul, abs_of_pos two_pos,
      hsum_sgn]
  rw [hdiff]
  have hsingle : (1 / 2 : ℝ) * |I| * t ^ K ≤
      ∑ m ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) * |I| * t ^ m) :=
    Finset.single_le_sum (f := fun m : ℕ ↦ (1 / 2 : ℝ) * |I| * t ^ m)
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hK, le_rfl⟩)
  calc |I| * t ^ K = 2 * ((1 / 2 : ℝ) * |I| * t ^ K) := by ring
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) * |I| * t ^ m) := by gcongr
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 K,
          |(N : ℝ) * extBoundedCurrentDFT N I raux rcyl rfil (m : ZMod N)| := by
        gcongr with m hm; exact hterm m hm

end CurrentAsymptotics

/-! ### Section 2: Bilateral Series Expansion and Potential Convergence (Section 4.3) -/

section PotentialConvergence

/-- Exact bilateral Fourier-Laurent series `\eqref{AscN1}` of `extBoundedMASPotential` with exact
MAS currents `extBoundedCurrent`, for all `N ≥ 1` and `0 ≤ raux < ρ`. -/
theorem hasSum_extBoundedMASPotential_bilateral {N : ℕ} [NeZero N] {μ₀ I raux rcyl rfil ρ : ℝ}
    (hraux : 0 ≤ raux) (hρ : raux < ρ) (φ : ℝ) :
    HasSum
      (fun m : {m : ℤ // m ≠ 0} ↦
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((N : ℂ) * (extBoundedCurrentDFT N I raux rcyl rfil (m.1 : ZMod N) : ℂ)) /
            (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
      ((extBoundedMASPotential N μ₀ raux (extBoundedCurrent N I raux rcyl rfil)
        (polarToComplex ρ φ) : ℝ) : ℂ) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hraux hρ
  have hne : ∀ ℓ : Fin N, polarToComplex ρ φ ≠ polarToComplex raux (masAngle N ℓ) := fun ℓ heq ↦ by
    have hn := congrArg norm heq
    rw [norm_polarToComplex_of_nonneg hρ_pos.le, norm_polarToComplex_of_nonneg hraux] at hn
    linarith
  have hlog : ∀ ℓ : Fin N,
      HasSum (fun m : {m : ℤ // m ≠ 0} ↦
          (1 / 2 : ℂ) * ((1 / (m.1.natAbs : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs)) *
            Complex.exp ((m.1 : ℂ) * ((φ : ℂ) - (masAngle N ℓ : ℂ)) * Complex.I))
        (((-Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
            ρ) : ℝ) : ℂ)) := fun ℓ ↦ by
    have h := hasSum_radialLog_complex hraux hρ hρ_pos (φ - masAngle N ℓ)
    convert h using 2
    · push_cast; ring
    · simp only [div_self hρ_pos.ne', Real.log_one, zero_sub]
      rw [show 2 * ρ * raux = 2 * raux * ρ by ring, add_comm (ρ ^ 2) (raux ^ 2)]
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin N)),
      HasSum (fun m : {m : ℤ // m ≠ 0} ↦
          ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            (((extBoundedCurrent N I raux rcyl rfil ℓ : ℂ) *
                Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I))) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
        (((-(μ₀ / (2 * Real.pi)) *
            (extBoundedCurrent N I raux rcyl rfil ℓ *
              Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
                Real.cos (φ - masAngle N ℓ)) / ρ)) : ℝ) : ℂ)) := fun ℓ _ ↦ by
    have hmul := (hlog ℓ).mul_left
      (((μ₀ / (2 * Real.pi) * extBoundedCurrent N I raux rcyl rfil ℓ : ℝ) : ℂ))
    have hlim : (((μ₀ / (2 * Real.pi) * extBoundedCurrent N I raux rcyl rfil ℓ : ℝ) : ℂ) *
          (((-Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
            Real.cos (φ - masAngle N ℓ)) / ρ) : ℝ) : ℂ))) =
        ((-(μ₀ / (2 * Real.pi)) *
            (extBoundedCurrent N I raux rcyl rfil ℓ *
              Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
                Real.cos (φ - masAngle N ℓ)) / ρ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlim] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    have hexp : Complex.exp ((m.1 : ℂ) * ((φ : ℂ) - (masAngle N ℓ : ℂ)) * Complex.I) =
        Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I)) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; push_cast; ring
  have hsum := hasSum_sum hterm
  have hpot : (∑ ℓ : Fin N, ((-(μ₀ / (2 * Real.pi)) *
        (extBoundedCurrent N I raux rcyl rfil ℓ *
          Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
            Real.cos (φ - masAngle N ℓ)) / ρ)) : ℝ) : ℂ)) =
      ((extBoundedMASPotential N μ₀ raux (extBoundedCurrent N I raux rcyl rfil)
        (polarToComplex ρ φ) : ℝ) : ℂ) := by
    rw [extBoundedMASPotential_polar hρ_pos hne, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; push_cast; ring
  rw [hpot] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hdft : ∑ ℓ : Fin N, (extBoundedCurrent N I raux rcyl rfil ℓ : ℂ) *
        Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I)) =
      (N : ℂ) * (extBoundedCurrentDFT N I raux rcyl rfil (m.1 : ZMod N) : ℂ) := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hc := circDFT_extBoundedCurrent (N := N) I raux rcyl rfil (m.1 : ZMod N)
    rw [circDFT_intCast_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hc
    have hmul := congrArg (fun z : ℂ ↦ (N : ℂ) * z) hc
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hℓ_cast : ((ℓ : ℕ) : ZMod N).val = ℓ.val := ZMod.val_natCast_of_lt ℓ.isLt
    rw [show (⟨((ℓ : ℕ) : ZMod N).val, ZMod.val_lt ((ℓ : ℕ) : ZMod N)⟩ : Fin N) = ℓ from
      Fin.ext hℓ_cast, masAngle_def]
    congr 2; push_cast; ring
  have hsum_fac : ∑ x : Fin N, ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((extBoundedCurrent N I raux rcyl rfil x : ℂ) *
            Complex.exp (-((m.1 : ℂ) * (masAngle N x : ℂ) * Complex.I))) /
          (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I)) =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((∑ ℓ : Fin N, (extBoundedCurrent N I raux rcyl rfil ℓ : ℂ) *
            Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I))) /
          (m.1.natAbs : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I)) := by
    simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [hsum_fac, hdft]

/-- Convergence of the bounded-fundamental-solution MAS potential
`\eqref{Asclim1}`–`\eqref{Asclim3}` for `0 < raux < rcyl < rfil` in both physical and
unphysical regimes (`rcyl < ‖z‖`). -/
theorem tendsto_extBoundedMASPotential (μ₀ I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) {z : ℂ} (hz : rcyl < ‖z‖) :
    Tendsto (fun N : ℕ ↦
        extBoundedMASPotential (N + 1) μ₀ raux
          (extBoundedCurrent (N + 1) I raux rcyl rfil) z)
      atTop (𝓝 (extExactScatteredPotential μ₀ I rcyl rfil z)) := by
  obtain ⟨hrcyl, hrfil, ha0, ha1, hb0, hb1, ht0, ht_eq⟩ := masRatioParams hraux h1 h2
  have hcri_pos : 0 < criticalRadius rcyl rfil := criticalRadius_pos hrcyl hrfil
  have hcri_lt : criticalRadius rcyl rfil < rcyl := criticalRadius_lt_of_lt hrcyl h2
  set ρ : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hρ_raux : raux < ρ := lt_trans h1 hz
  have hρ_cri : criticalRadius rcyl rfil < ρ := lt_trans hcri_lt hz
  have hρ_pos : 0 < ρ := lt_trans hraux hρ_raux
  have hz_polar : polarToComplex ρ φ = z := by
    rw [polarToComplex_def]; exact Complex.norm_mul_exp_arg_mul_I z
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  set t : ℝ := criticalRadius rcyl rfil / raux
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  set R : ℝ := max raux (criticalRadius rcyl rfil)
  have hR0 : 0 < R := lt_of_lt_of_le hraux (le_max_left _ _)
  have hR_lt : R < ρ := max_lt hρ_raux hρ_cri
  have hRρ_lt : R / ρ < 1 := (div_lt_one hρ_pos).mpr hR_lt
  have hRρ_nn : 0 ≤ R / ρ := div_nonneg hR0.le hρ_pos.le
  let f : ℕ → {m : ℤ // m ≠ 0} → ℂ := fun N m ↦
    ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
      ((((N + 1 : ℕ) : ℂ) *
          (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) /
        (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
        Complex.exp ((m.1 : ℂ) * φ * Complex.I))
  let g : {m : ℤ // m ≠ 0} → ℂ := fun m ↦
    ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
      ((I : ℂ) / (m.1.natAbs : ℂ) * (((criticalRadius rcyl rfil / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
        Complex.exp ((m.1 : ℂ) * φ * Complex.I))
  let bound : {m : ℤ // m ≠ 0} → ℝ := fun m ↦
    |(μ₀ / (4 * Real.pi))| * (2 * |I| / (1 - a)) * (R / ρ) ^ m.1.natAbs
  have hf_sum : ∀ N : ℕ,
      ∑' m : {m : ℤ // m ≠ 0}, f N m =
        (extBoundedMASPotential (N + 1) μ₀ raux
          (extBoundedCurrent (N + 1) I raux rcyl rfil) z : ℂ) := fun N ↦ by
    have h := (hasSum_extBoundedMASPotential_bilateral (N := N + 1) (μ₀ := μ₀) (I := I)
      (rcyl := rcyl) (rfil := rfil) hraux.le hρ_raux φ).tsum_eq
    simpa only [f, hz_polar] using h
  have hg_sum :
      ∑' m : {m : ℤ // m ≠ 0}, g m = (extExactScatteredPotential μ₀ I rcyl rfil z : ℂ) := by
    have h := (hasSum_radialLog_complex hcri_pos.le hρ_cri hρ_pos φ).mul_left
      ((μ₀ * I / (2 * Real.pi) : ℝ) : ℂ)
    have hval : ((μ₀ * I / (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.log (ρ / ρ) - Real.log (Real.sqrt (criticalRadius rcyl rfil ^ 2 + ρ ^ 2 -
          2 * criticalRadius rcyl rfil * ρ * Real.cos φ) / ρ) : ℝ) : ℂ) =
        (extExactScatteredPotential μ₀ I rcyl rfil z : ℂ) := by
      have hne : polarToComplex ρ φ ≠ (criticalRadius rcyl rfil : ℂ) :=
        polarToComplex_ne_ofReal_of_abs_ne (by
          rw [abs_of_pos hρ_pos, abs_of_pos hcri_pos]; exact hρ_cri.ne') _
      rw [← hz_polar, extExactScatteredPotential_polar hρ_pos (by simpa [hz_polar] using hne),
        div_self hρ_pos.ne', Real.log_one, zero_sub,
        show criticalRadius rcyl rfil ^ 2 + ρ ^ 2 - 2 * criticalRadius rcyl rfil * ρ * Real.cos φ =
          ρ ^ 2 + criticalRadius rcyl rfil ^ 2 - 2 * ρ * criticalRadius rcyl rfil * Real.cos φ by
          ring]
      push_cast; ring
    rw [hval] at h
    exact (h.congr_fun fun m ↦ by dsimp only [g]; push_cast; ring).tsum_eq
  have hbound_sum : Summable bound := by
    have hgeom : Summable (fun k : ℕ ↦ (R / ρ) ^ k) :=
      summable_geometric_of_lt_one hRρ_nn hRρ_lt
    have hnat : Summable (fun n : {m : ℤ // m ≠ 0} ↦ (R / ρ) ^ n.1.natAbs) := by
      have hpos : Summable (fun k : ℕ ↦ (R / ρ) ^ (k + 1)) :=
        hgeom.comp_injective (fun x y hxy ↦ by omega)
      let e : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} :=
        { toFun := Sum.elim (fun k ↦ ⟨(k : ℤ) + 1, by omega⟩) (fun k ↦ ⟨-((k : ℤ) + 1), by omega⟩)
          invFun := fun m ↦ if 0 < m.1 then Sum.inl (m.1.natAbs - 1) else Sum.inr (m.1.natAbs - 1)
          left_inv := fun x ↦ by
            cases x with
            | inl k => dsimp; split_ifs <;> [congr 1; omega]
            | inr k => dsimp; split_ifs <;> [omega; congr 1]
          right_inv := fun m ↦ by
            ext; rcases m with ⟨m, hm⟩; dsimp; split_ifs <;> simp <;> omega }
      refine e.summable_iff.mp (Summable.sum (f := fun x : ℕ ⊕ ℕ ↦ (R / ρ) ^ (e x).1.natAbs)
        (hpos.congr fun k ↦ ?_) (hpos.congr fun k ↦ ?_))
      · dsimp only [Function.comp_def, e, Sum.elim_inl]; congr 1
      · dsimp only [Function.comp_def, e, Sum.elim_inr]; congr 1
    exact hnat.mul_left (|(μ₀ / (4 * Real.pi))| * (2 * |I| / (1 - a)))
  have hnorm_le : ∀ (N : ℕ) (m : {m : ℤ // m ≠ 0}), ‖f N m‖ ≤ bound m := fun N m ↦ by
    dsimp only [f, bound]
    set k : ℕ := m.1.natAbs
    have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr m.2
    have hnorm_exp : ‖Complex.exp ((m.1 : ℂ) * φ * Complex.I)‖ = 1 := by
      rw [show (m.1 : ℂ) * φ * Complex.I = (((m.1 : ℝ) * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hprod_c : ((N + 1 : ℕ) : ℂ) *
          (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) =
        ((((N + 1 : ℕ) : ℝ) *
          extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_c]
    have hnorm_rhs : ‖((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          ((((((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℝ) : ℂ) /
            (k : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ k) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I))‖ =
        |μ₀ / (4 * Real.pi)| *
          (|((N + 1 : ℕ) : ℝ) *
              extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1))| *
            ((k : ℝ))⁻¹ * (raux / ρ) ^ k) := by
      rw [div_eq_mul_inv _ (k : ℂ), norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
        hnorm_exp, mul_one]
      simp only [Complex.norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hraux.le hρ_pos.le)]
    rw [show ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          ((((((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℝ) : ℂ) /
            ((m.1.natAbs : ℕ) : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)) =
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          ((((((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℝ) : ℂ) /
            (k : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ k) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)) from rfl, hnorm_rhs]
    have hinv_k : ((k : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact Nat.one_le_cast.mpr hk_pos
    have hcoeff_le : |((N + 1 : ℕ) : ℝ) *
          extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1))| *
          (raux / ρ) ^ k ≤
        (2 * |I| / (1 - a)) * (R / ρ) ^ k := by
      have hm_zmod : (m.1 : ZMod (N + 1)) = (k : ZMod (N + 1)) ∨
          (m.1 : ZMod (N + 1)) = -(k : ZMod (N + 1)) := by
        rcases Int.natAbs_eq m.1 with h | h
        · left; change (m.1 : ZMod (N + 1)) = ((m.1.natAbs : ℤ) : ZMod (N + 1))
          rw [← h]
        · right; change (m.1 : ZMod (N + 1)) = -((m.1.natAbs : ℤ) : ZMod (N + 1))
          conv_lhs => rw [h]
          push_cast; rfl
      have hdft_eq : extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) =
          extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) := by
        rcases hm_zmod with h | h <;> rw [h]
        exact extBoundedCurrentDFT_neg I raux rcyl rfil _
      rw [hdft_eq]
      let r : ℕ := (k : ZMod (N + 1)).val
      have hr_le_k : r ≤ k := by dsimp only [r]; rw [ZMod.val_natCast]; exact Nat.mod_le k (N + 1)
      have hr_lt : r < N + 1 := ZMod.val_lt _
      have h1a_pos : 0 < 1 - a ^ (N + 1) :=
        sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))
      have h1a_ge : 1 - a ≤ 1 - a ^ (N + 1) := by
        have hpow : a ^ (N + 1) ≤ a := by
          simpa only [pow_one] using pow_le_pow_of_le_one ha0.le ha1.le (Nat.succ_pos N)
        linarith
      have h1b_le : 1 - b ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hb0.le (N + 1)]
      have h1b_nn : 0 ≤ 1 - b ^ (N + 1) :=
        (sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (Nat.succ_ne_zero N))).le
      have hfac_le : (1 - b ^ (N + 1)) / (1 - a ^ (N + 1)) ≤ 1 / (1 - a) :=
        div_le_div₀ zero_le_one h1b_le (sub_pos.mpr ha1) h1a_ge
      have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      by_cases hr0 : r = 0
      · have hdvd : N + 1 ∣ k := (ZMod.natCast_eq_zero_iff k (N + 1)).mp
          ((ZMod.val_eq_zero _).mp hr0)
        have hN_le_k : N + 1 ≤ k := Nat.le_of_dvd hk_pos hdvd
        have heq0 : ((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) =
            I * t ^ (N + 1) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
          rw [show (k : ZMod (N + 1)) = 0 from (ZMod.val_eq_zero _).mp hr0,
            extBoundedCurrentDFT_zero]
          dsimp only [a, b]
          rw [ht_pow_eq (N + 1)]
          dsimp only [a, b]
          field_simp [hN1_ne, h1a_pos.ne', (pow_pos hb0 (N + 1)).ne']
        rw [heq0, abs_mul, abs_mul, abs_of_pos (pow_pos ht0 (N + 1)),
          abs_of_nonneg (div_nonneg h1b_nn h1a_pos.le)]
        have hpow_R : t ^ (N + 1) * (raux / ρ) ^ k ≤ (R / ρ) ^ k := by
          have hk_split : (raux / ρ) ^ k = (raux / ρ) ^ (N + 1) * (raux / ρ) ^ (k - (N + 1)) := by
            rw [← pow_add, show (N + 1) + (k - (N + 1)) = k by omega]
          calc t ^ (N + 1) * (raux / ρ) ^ k
              = (criticalRadius rcyl rfil / ρ) ^ (N + 1) * (raux / ρ) ^ (k - (N + 1)) := by
                rw [hk_split, ← mul_assoc, ← mul_pow]
                congr 2; dsimp only [t]; field_simp [hraux.ne', hρ_pos.ne']
            _ ≤ (R / ρ) ^ (N + 1) * (R / ρ) ^ (k - (N + 1)) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (le_max_right _ _) hρ_pos.le) _)
                  (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (le_max_left _ _) hρ_pos.le) _)
                  (by positivity) (by positivity)
            _ = (R / ρ) ^ k := by rw [← pow_add, show (N + 1) + (k - (N + 1)) = k by omega]
        calc |I| * t ^ (N + 1) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * (raux / ρ) ^ k
            = |I| * (t ^ (N + 1) * (raux / ρ) ^ k) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
              ring
          _ ≤ |I| * (R / ρ) ^ k * (1 / (1 - a)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_R (abs_nonneg I)) hfac_le
                (div_nonneg h1b_nn h1a_pos.le) (mul_nonneg (abs_nonneg I) (pow_nonneg hRρ_nn k))
          _ ≤ (2 * |I| / (1 - a)) * (R / ρ) ^ k := by
              rw [mul_comm _ (1 / (1 - a)), ← mul_assoc, mul_comm (1 / (1 - a)) |I|]
              have : |I| * (1 / (1 - a)) ≤ 2 * |I| / (1 - a) := by
                rw [mul_one_div, div_le_div_iff_of_pos_right (sub_pos.mpr ha1)]
                linarith [abs_nonneg I]
              exact mul_le_mul_of_nonneg_right this (pow_nonneg hRρ_nn k)
      · rw [extBoundedCurrentDFT_of_val_ne_zero _ _ _ _ hr0]
        change |((N + 1 : ℕ) : ℝ) * ((I / ((N + 1 : ℕ) : ℝ)) *
            ((a ^ (N + 1 - r) + a ^ r) * (1 - b ^ (N + 1))) /
            ((b ^ (N + 1 - r) + b ^ r) * (1 - a ^ (N + 1))))| * (raux / ρ) ^ k ≤ _
        have hbm : b ^ (N + 1 - r) + b ^ r ≠ 0 := by positivity
        have heqr : ((N + 1 : ℕ) : ℝ) * ((I / ((N + 1 : ℕ) : ℝ)) *
            ((a ^ (N + 1 - r) + a ^ r) * (1 - b ^ (N + 1))) /
            ((b ^ (N + 1 - r) + b ^ r) * (1 - a ^ (N + 1)))) =
            I * ((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) *
              ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
          field_simp [hN1_ne, h1a_pos.ne', hbm]
        have hq_nn : 0 ≤ (a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r) :=
          div_nonneg (add_nonneg (pow_nonneg ha0.le _) (pow_nonneg ha0.le _))
            (add_nonneg (pow_nonneg hb0.le _) (pow_nonneg hb0.le _))
        rw [heqr, abs_mul, abs_mul, abs_of_nonneg hq_nn,
          abs_of_nonneg (div_nonneg h1b_nn h1a_pos.le)]
        have term_bound : ∀ u : ℕ, u ≤ k → t ^ u * (raux / ρ) ^ k ≤ (R / ρ) ^ k := fun u hu ↦ by
          have hk_split : (raux / ρ) ^ k = (raux / ρ) ^ u * (raux / ρ) ^ (k - u) := by
            rw [← pow_add, show u + (k - u) = k by omega]
          have hut : t ^ u * (raux / ρ) ^ k =
              (criticalRadius rcyl rfil / ρ) ^ u * (raux / ρ) ^ (k - u) := by
            rw [hk_split, ← mul_assoc, ← mul_pow]
            congr 2; dsimp only [t]; field_simp [hraux.ne', hρ_pos.ne']
          rw [hut]
          calc (criticalRadius rcyl rfil / ρ) ^ u * (raux / ρ) ^ (k - u)
              ≤ (R / ρ) ^ u * (R / ρ) ^ (k - u) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (le_max_right _ _) hρ_pos.le) _)
                  (pow_le_pow_left₀ (by positivity)
                    (div_le_div_of_nonneg_right (le_max_left _ _) hρ_pos.le) _)
                  (by positivity) (by positivity)
            _ = (R / ρ) ^ k := by rw [← pow_add, show u + (k - u) = k by omega]
        have h1_le : a ^ r / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k ≤ (R / ρ) ^ k := by
          calc a ^ r / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k
              ≤ a ^ r / b ^ r * (raux / ρ) ^ k :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (pow_nonneg ha0.le r) (pow_pos hb0 r)
                    (le_add_of_nonneg_left (pow_nonneg hb0.le _)))
                  (pow_nonneg (div_nonneg hraux.le hρ_pos.le) k)
            _ = t ^ r * (raux / ρ) ^ k := by rw [ht_pow_eq r]
            _ ≤ (R / ρ) ^ k := term_bound r hr_le_k
        have h2_le : a ^ (N + 1 - r) / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k ≤
            (R / ρ) ^ k := by
          by_cases hle : N + 1 - r ≤ r
          · calc a ^ (N + 1 - r) / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k
                ≤ a ^ (N + 1 - r) / b ^ (N + 1 - r) * (raux / ρ) ^ k :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (pow_nonneg ha0.le _) (pow_pos hb0 _)
                      (le_add_of_nonneg_right (pow_nonneg hb0.le _)))
                    (pow_nonneg (div_nonneg hraux.le hρ_pos.le) k)
              _ = t ^ (N + 1 - r) * (raux / ρ) ^ k := by rw [ht_pow_eq (N + 1 - r)]
              _ ≤ (R / ρ) ^ k := term_bound (N + 1 - r) (hle.trans hr_le_k)
          · have hlt_r : r ≤ N + 1 - r := by omega
            calc a ^ (N + 1 - r) / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k
                ≤ a ^ r / b ^ r * (raux / ρ) ^ k :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div₀ (pow_nonneg ha0.le _)
                      (pow_le_pow_of_le_one ha0.le ha1.le hlt_r) (pow_pos hb0 r)
                      (le_add_of_nonneg_left (pow_nonneg hb0.le _)))
                    (pow_nonneg (div_nonneg hraux.le hρ_pos.le) k)
              _ = t ^ r * (raux / ρ) ^ k := by rw [ht_pow_eq r]
              _ ≤ (R / ρ) ^ k := term_bound r hr_le_k
        have hsum_R : (a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r) * (raux / ρ) ^ k ≤
            2 * (R / ρ) ^ k := by
          rw [add_div, add_mul]; linarith
        calc |I| * ((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) *
              ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * (raux / ρ) ^ k
            = |I| * (((a ^ (N + 1 - r) + a ^ r) / (b ^ (N + 1 - r) + b ^ r)) * (raux / ρ) ^ k) *
                ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by ring
          _ ≤ |I| * (2 * (R / ρ) ^ k) * (1 / (1 - a)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsum_R (abs_nonneg I)) hfac_le
                (div_nonneg h1b_nn h1a_pos.le)
                (mul_nonneg (abs_nonneg I) (mul_nonneg (by norm_num) (pow_nonneg hRρ_nn k)))
          _ = (2 * |I| / (1 - a)) * (R / ρ) ^ k := by ring
    calc |μ₀ / (4 * Real.pi)| *
          (|((N + 1 : ℕ) : ℝ) *
              extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1))| *
            ((k : ℝ))⁻¹ * (raux / ρ) ^ k)
        = |μ₀ / (4 * Real.pi)| *
            ((k : ℝ)⁻¹ * (|((N + 1 : ℕ) : ℝ) *
              extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1))| *
              (raux / ρ) ^ k)) := by ring
      _ ≤ |μ₀ / (4 * Real.pi)| * (1 * ((2 * |I| / (1 - a)) * (R / ρ) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_k hcoeff_le (by positivity) zero_le_one)
            (abs_nonneg _)
      _ = |μ₀ / (4 * Real.pi)| * (2 * |I| / (1 - a)) * (R / ρ) ^ k := by ring
  have hpt : ∀ m : {m : ℤ // m ≠ 0}, Tendsto (fun N : ℕ ↦ f N m) atTop (𝓝 (g m)) := fun m ↦ by
    dsimp only [f, g]
    set k : ℕ := m.1.natAbs
    have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr m.2
    have hpow_c : ∀ N : ℕ,
        (((N + 1 : ℕ) : ℂ) *
            (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) *
          (((raux / ρ : ℝ) : ℂ) ^ k) =
        (((((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) / t ^ k) *
            (criticalRadius rcyl rfil / ρ) ^ k : ℝ) : ℂ) := fun N ↦ by
      have hm_zmod : (m.1 : ZMod (N + 1)) = (k : ZMod (N + 1)) ∨
          (m.1 : ZMod (N + 1)) = -(k : ZMod (N + 1)) := by
        rcases Int.natAbs_eq m.1 with h | h
        · left; change (m.1 : ZMod (N + 1)) = ((m.1.natAbs : ℤ) : ZMod (N + 1))
          rw [← h]
        · right; change (m.1 : ZMod (N + 1)) = -((m.1.natAbs : ℤ) : ZMod (N + 1))
          conv_lhs => rw [h]
          push_cast; rfl
      have hdft_eq : extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) =
          extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) := by
        rcases hm_zmod with h | h <;> rw [h]; exact extBoundedCurrentDFT_neg I raux rcyl rfil _
      rw [hdft_eq]
      have hcri_pow : (t ^ k : ℝ) * (raux / ρ) ^ k = (criticalRadius rcyl rfil / ρ) ^ k := by
        rw [← mul_pow]; congr 1; dsimp only [t]; field_simp [hraux.ne', hρ_pos.ne']
      have hreal : ((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) * (raux / ρ) ^ k =
          (((N + 1 : ℕ) : ℝ) *
            extBoundedCurrentDFT (N + 1) I raux rcyl rfil (k : ZMod (N + 1)) / t ^ k) *
            (criticalRadius rcyl rfil / ρ) ^ k := by
        rw [← hcri_pow]; field_simp [(pow_pos ht0 k).ne']
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow] using
        congrArg ((↑) : ℝ → ℂ) hreal
    have hlim_dft := ((tendsto_extBoundedCurrentDFT_pos I hraux h1 h2 hk_pos).mul_const
      ((criticalRadius rcyl rfil / ρ) ^ k))
    have hlim_c : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) *
          (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ)) *
          (((raux / ρ : ℝ) : ℂ) ^ k))
        atTop (𝓝 ((I : ℂ) * (((criticalRadius rcyl rfil / ρ : ℝ) : ℂ) ^ k))) := by
      have hc := (Complex.continuous_ofReal.tendsto _).comp hlim_dft
      have hc' := hc.congr' (Eventually.of_forall fun N ↦ (hpow_c N).symm)
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hc'
    have hlim_full := (((hlim_c.div_const (k : ℂ)).mul_const
      (Complex.exp ((m.1 : ℂ) * φ * Complex.I))).const_mul ((μ₀ / (4 * Real.pi) : ℝ) : ℂ))
    have heq_lim : ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((I : ℂ) * (((criticalRadius rcyl rfil / ρ : ℝ) : ℂ) ^ k) / (k : ℂ)) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)) =
          ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            ((I : ℂ) / (k : ℂ) * (((criticalRadius rcyl rfil / ρ : ℝ) : ℂ) ^ k) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)) := by ring
    rw [heq_lim] at hlim_full
    exact hlim_full.congr' (Eventually.of_forall fun N ↦ by simp only [div_eq_mul_inv]; ring)
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hpt
    (Eventually.of_forall fun N ↦ hnorm_le N)
  simp_rw [hf_sum, hg_sum] at htsum
  exact (Complex.continuous_re.tendsto _).comp htsum

end PotentialConvergence

end Papers.arxiv_2404_07914
