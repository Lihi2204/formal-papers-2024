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

public import Papers.arxiv_2404_07914.ExteriorMASTraditional

import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2404_07914.ExteriorMASBoundedAsymptotics
import Papers.arxiv_2404_07914.PoissonIntegrals

/-!
# Exterior Circular Traditional-MAS Asymptotics and Conditioning (`arXiv:2404.07914`)

This module formalizes the large-`N` asymptotics, potential convergence
(`\eqref{obtain-exact-solution-prime}`), condition number (`\eqref{condition-number-kappa-prime}`),
and source discrepancies of Section 5 (`\label{MAStrad}`, lines 455–497) together with the low-pass
filter insensitivity bound of Section 4.5 (`\label{section-insensitivity}`, lines 413–424) of
Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and
inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
(`arXiv:2404.07914v1`).

## Main declarations

* **Large-`N` current asymptotics and Erratum 1**:
  `Papers.arxiv_2404_07914.tendsto_extTradCurrentDFT_zero`,
  `Papers.arxiv_2404_07914.tendsto_extTradCurrent_unphysical_sum_zero`,
  `Papers.arxiv_2404_07914.extTradCurrent_critical`,
  `Papers.arxiv_2404_07914.extTradCurrent_unphysical_erratum_lower`.
* **Potential series and convergence (`\eqref{obtain-exact-solution-prime}`)**:
  `Papers.arxiv_2404_07914.hasSum_extTradMASPotential_bilateral`,
  `Papers.arxiv_2404_07914.tendsto_extTradMASPotential`.
* **Condition number (`\eqref{condition-number-kappa-prime}`), Erratum 2, and low-pass bound**:
  `Papers.arxiv_2404_07914.l2CondNumber_extTradSys_eq_even`,
  `Papers.arxiv_2404_07914.l2CondNumber_extTradSys_eq_odd`,
  `Papers.arxiv_2404_07914.l2CondNumber_extTradSys_odd_ratio_lt_one`,
  `Papers.arxiv_2404_07914.extTradMAS_lowPass_insensitivity_bound`.

## Source correspondence

`ex_article.tex`:
* Section 5 Cases 1–3 & `\eqref{obtain-exact-solution-prime}` (lines 455–486):
  `tendsto_extTradCurrentDFT_zero`, `tendsto_extTradCurrent_unphysical_sum_zero`,
  `extTradCurrent_critical`, `extTradCurrent_unphysical_erratum_lower`,
  `hasSum_extTradMASPotential_bilateral`, `tendsto_extTradMASPotential`.
* Section 5 `\eqref{condition-number-kappa-prime}` (lines 488–493) and Section 4.5:
  `l2CondNumber_extTradSys_eq_even`, `l2CondNumber_extTradSys_eq_odd`,
  `l2CondNumber_extTradSys_odd_ratio_lt_one`, `extTradMAS_lowPass_insensitivity_bound`.

## Formalization Notes

* Section 5 (`\eqref{asyILodd-prime}`, line 472): in the unphysical regime `raux < rcri`, replacing
  `I^{(m)}` by `(I / N) * t ^ m` is not uniform near `m ≈ (N - 1) / 2`. Consequently, at `ℓ = 0`
  the ratio `I'_0 / ((2 I / N) * t ^ ((N + 1) / 2) * (t - 1) / (t ^ 2 - 2 t + 1))` remains
  strictly above `1` as `N → ∞` (`extTradCurrent_unphysical_erratum_lower`).
* Section 5 (`\eqref{condition-number-kappa-prime}`, line 491): `κ' ~ (rcyl / raux) ^ (N / 2)`
  holds with unit prefactor for even `N` (`l2CondNumber_extTradSys_eq_even`), whereas for odd `N`
  `B^{((N - 1) / 2)} ~ (1 + b) / 2 * b ^ ((N - 1) / 2)` (`b = raux / rcyl`) yields the exact
  constant ratio `2 * √b / (1 + b) < 1` (`l2CondNumber_extTradSys_odd_ratio_lt_one`).
-/

@[expose] public section

namespace Papers.arxiv_2404_07914

open scoped BigOperators Real Topology

open Complex Filter

/-! ### Section 3: Asymptotics, Critical Case, Erratum 1, and Potential Convergence -/

section TraditionalAsymptotics

private lemma tendsto_one_sub_pow_div_one_sub_pow' {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Tendsto (fun N : ℕ ↦ (1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) atTop (𝓝 1) := by
  have hlim_b : Tendsto (fun N : ℕ ↦ 1 - b ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).comp
      (tendsto_add_atTop_nat 1))
  have hlim_a : Tendsto (fun N : ℕ ↦ 1 - a ^ (N + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).comp
      (tendsto_add_atTop_nat 1))
  simpa [Pi.div_def] using hlim_b.div hlim_a (by norm_num)

/-- Zero-mode asymptotics for `I'^{(0)}`: `(N + 1) * I'^{(0)} / (rcyl / rfil)^(N + 1) → I`. -/
theorem tendsto_extTradCurrentDFT_zero (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 ≤ raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) :
    Tendsto (fun N : ℕ ↦
        ((N + 1 : ℕ) : ℝ) * extTradCurrentDFT (N + 1) I raux rcyl rfil 0 /
          (rcyl / rfil) ^ (N + 1))
      atTop (𝓝 I) := by
  have hrcyl : 0 < rcyl := lt_of_le_of_lt hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  have ha0 : 0 < a := div_pos hrcyl hrfil
  have ha1 : a < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 ≤ b := div_nonneg hraux hrcyl.le
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr h1
  have hha : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hhb : |b| < 1 := by rw [abs_of_nonneg hb0]; exact hb1
  have heq : (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * extTradCurrentDFT (N + 1) I raux rcyl rfil 0 /
        a ^ (N + 1)) =
      fun N : ℕ ↦ I * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
    funext N
    rw [extTradCurrentDFT_zero]
    have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h1a : 1 - a ^ (N + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))).ne'
    have haN : a ^ (N + 1) ≠ 0 := (pow_pos ha0 (N + 1)).ne'
    dsimp only [a, b]
    field_simp [hN, h1a, haN]
  rw [heq]
  simpa using (tendsto_one_sub_pow_div_one_sub_pow' hha hhb).const_mul I

/-- Total traditional MAS current converges to `0` (`∑ ℓ, I'_ℓ → 0`), giving the zero asymptotic
mean in Case 2 (`\eqref{asyILodd-prime}`). -/
theorem tendsto_extTradCurrent_unphysical_sum_zero (I : ℝ) {raux rcyl rfil : ℝ}
    (hraux : 0 ≤ raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ : Fin (N + 1), extTradCurrent (N + 1) I raux rcyl rfil ℓ)
      atTop (𝓝 0) := by
  have hrcyl : 0 < rcyl := lt_of_le_of_lt hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  set a : ℝ := rcyl / rfil
  set b : ℝ := raux / rcyl
  have ha0 : 0 < a := div_pos hrcyl hrfil
  have ha1 : a < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 ≤ b := div_nonneg hraux hrcyl.le
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr h1
  have hha : |a| < 1 := by rw [abs_of_pos ha0]; exact ha1
  have hhb : |b| < 1 := by rw [abs_of_nonneg hb0]; exact hb1
  have heq : (fun N : ℕ ↦ ∑ ℓ : Fin (N + 1), extTradCurrent (N + 1) I raux rcyl rfil ℓ) =
      fun N : ℕ ↦ I * a ^ (N + 1) * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) := by
    funext N
    rw [sum_extTradCurrent, extTradCurrentDFT_zero]
    have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have h1a : 1 - a ^ (N + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))).ne'
    dsimp only [a, b]
    field_simp [hN, h1a]
  rw [heq]
  have ha_pow : Tendsto (fun N : ℕ ↦ a ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hha).comp (tendsto_add_atTop_nat 1)
  simpa using ((ha_pow.const_mul I).mul (tendsto_one_sub_pow_div_one_sub_pow' hha hhb))

/-- Case 3 (critical radius `raux = rcri`): for every `N ≥ 1`,
`I'_ℓ = (if ℓ = 0 then I else 0) + (I / N) * ((rcyl / rfil) ^ N - 1)`. -/
theorem extTradCurrent_critical {N : ℕ} [NeZero N] (I : ℝ) {rcyl rfil : ℝ}
    (hrcyl : 0 < rcyl) (hlt : rcyl < rfil) (ℓ : Fin N) :
    extTradCurrent N I (criticalRadius rcyl rfil) rcyl rfil ℓ =
      (if ℓ = 0 then I else 0) + (I / (N : ℝ)) * ((rcyl / rfil) ^ N - 1) := by
  have hrfil : 0 < rfil := lt_trans hrcyl hlt
  have heq_ab : criticalRadius rcyl rfil / rcyl = rcyl / rfil := by
    rw [criticalRadius_def]; field_simp [hrcyl.ne', hrfil.ne']
  have ha_lt : rcyl / rfil < 1 := (div_lt_one hrfil).mpr hlt
  have ha_nn : 0 ≤ rcyl / rfil := div_nonneg hrcyl.le hrfil.le
  have h1a : 1 - (rcyl / rfil) ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ha_nn ha_lt (NeZero.ne N))).ne'
  have haN : (rcyl / rfil) ^ N ≠ 0 := (pow_pos (div_pos hrcyl hrfil) N).ne'
  rw [extTradCurrent_eq_extBoundedCurrent_add, extBoundedCurrent_critical I hrcyl hlt ℓ,
    extTradCurrentDFT_zero, extBoundedCurrentDFT_zero, heq_ab]
  congr 1
  field_simp [h1a, haN]

/-- Erratum 1 disproof (`\eqref{asyILodd-prime}`, line 472): in the unphysical regime
`0 < raux < rcri < rcyl < rfil` with `0 < I`, `a = rcyl / rfil`, `b = raux / rcyl`, and
`t = rcri / raux = a / b > 1`, the ratio of `I'_0` to the stated asymptotic expression
`(2 * I / N) * t ^ ((N + 1) / 2) * (t - 1) / (t ^ 2 - 2 * t + 1)` remains strictly bounded away
from `1` above for all sufficiently large odd `N = 2 * K + 1`. -/
theorem extTradCurrent_unphysical_erratum_lower {I raux rcyl rfil : ℝ}
    (hI : 0 < I) (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil)
    (hunphys : raux < criticalRadius rcyl rfil) :
    let a : ℝ := rcyl / rfil
    let b : ℝ := raux / rcyl
    let t : ℝ := criticalRadius rcyl rfil / raux
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (1 + ((t - 1) / (2 * t)) * ((a - b) / (1 + b))) *
          ((2 * I / ((2 * K + 1 : ℕ) : ℝ)) *
            (t ^ (K + 1) * (t - 1) / (t ^ 2 - 2 * t + 1))) ≤
        extTradCurrent (2 * K + 1) I raux rcyl rfil 0 := by
  intro a b t
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
  have ha0 : 0 < a := div_pos hrcyl hrfil
  have ha1 : a < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr h1
  have ht_gt : 1 < t := (one_lt_div hraux).mpr hunphys
  have ht0 : 0 < t := zero_lt_one.trans ht_gt
  have ht_eq : t = a / b := by
    dsimp only [t, a, b]; rw [criticalRadius_def]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  have hba_lt : b < a := by rw [← one_lt_div hb0, ← ht_eq]; exact ht_gt
  set c : ℝ := ((t - 1) / (2 * t)) * ((a - b) / (1 + b))
  have hc0 : 0 < c := by
    have h1' : 0 < t - 1 := sub_pos.mpr ht_gt
    have h2' : 0 < a - b := sub_pos.mpr hba_lt
    positivity
  have htinv0 : 0 < t⁻¹ := inv_pos.mpr ht0
  have htinv1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht_gt
  have hlim : Tendsto (fun K : ℕ ↦ (t⁻¹) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos htinv0]; exact htinv1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hc0))
  refine ⟨max K₀ 1, fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hKc : (t⁻¹) ^ K < c := hK₀ K ((le_max_left K₀ 1).trans hK)
  let N : ℕ := 2 * K + 1
  have hN_odd : Odd N := ⟨K, rfl⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h1a_pos : 0 < 1 - a ^ N := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (by omega))
  have h1b_pos : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have h1b_ge : 1 - a ^ N ≤ 1 - b ^ N := by
    linarith [pow_lt_pow_left₀ hba_lt hb0.le (by omega : N ≠ 0)]
  have hrat_ge : 1 ≤ (1 - b ^ N) / (1 - a ^ N) := (one_le_div h1a_pos).mpr h1b_ge
  have hdft0_nn : 0 ≤ extTradCurrentDFT N I raux rcyl rfil 0 := by
    rw [extTradCurrentDFT_zero]
    exact div_nonneg (mul_nonneg (div_nonneg hI.le hN_pos.le)
      (mul_nonneg (pow_nonneg ha0.le N) h1b_pos.le)) h1a_pos.le
  have hterm_ge : ∀ m ∈ Finset.Icc 1 K,
      (if m = K then (1 + (a - b) / (1 + b)) * t ^ K else t ^ m) ≤
        (N : ℝ) * extTradCurrentDFT N I raux rcyl rfil (m : ZMod N) / I := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lt : m < N := by omega
    have hm_val : (m : ZMod N).val = m := ZMod.val_natCast_of_lt hm_lt
    have hm_ne : (m : ZMod N).val ≠ 0 := by rw [hm_val]; omega
    rw [extTradCurrentDFT_of_val_ne_zero N I raux rcyl rfil hm_ne,
      extBoundedCurrentDFT_of_val_ne_zero I raux rcyl rfil hm_ne, hm_val]
    have heqm : (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
          ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) / I =
        ((a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m)) * ((1 - b ^ N) / (1 - a ^ N)) := by
      have hbm : b ^ (N - m) + b ^ m ≠ 0 := by positivity
      field_simp [hN_ne, hI.ne', h1a_pos.ne', hbm]
    change _ ≤ (N : ℝ) * ((I / (N : ℝ)) * ((a ^ (N - m) + a ^ m) * (1 - b ^ N)) /
        ((b ^ (N - m) + b ^ m) * (1 - a ^ N))) / I
    rw [heqm]
    let k : ℕ := K - m
    have hk_eq : N - m = m + (2 * k + 1) := by omega
    have hq_eq : (a ^ (N - m) + a ^ m) / (b ^ (N - m) + b ^ m) =
        t ^ m * ((1 + a ^ (2 * k + 1)) / (1 + b ^ (2 * k + 1))) := by
      rw [hk_eq, pow_add a, pow_add b, ht_pow_eq m]
      have hbm : b ^ m * (1 + b ^ (2 * k + 1)) ≠ 0 := by positivity
      have hb_m : b ^ m ≠ 0 := (pow_pos hb0 m).ne'
      field_simp [hbm, hb_m]; ring
    rw [hq_eq]
    have hfac_ge : (if m = K then 1 + (a - b) / (1 + b) else 1) ≤
        (1 + a ^ (2 * k + 1)) / (1 + b ^ (2 * k + 1)) := by
      split_ifs with hmK
      · have hk0 : k = 0 := by omega
        rw [hk0, mul_zero, zero_add, pow_one, pow_one]
        have heq_ab : 1 + (a - b) / (1 + b) = (1 + a) / (1 + b) := by
          field_simp [show (1 + b : ℝ) ≠ 0 by positivity]; ring
        rw [heq_ab]
      · have hpow_le : b ^ (2 * k + 1) ≤ a ^ (2 * k + 1) :=
          pow_le_pow_left₀ hb0.le hba_lt.le (2 * k + 1)
        exact (one_le_div (by positivity)).mpr (by linarith)
    have hsplit_lhs : (if m = K then (1 + (a - b) / (1 + b)) * t ^ K else t ^ m) =
        t ^ m * (if m = K then 1 + (a - b) / (1 + b) else 1) := by
      split_ifs with hmK <;> [rw [hmK, mul_comm]; rw [mul_one]]
    rw [hsplit_lhs]
    have h1_le : t ^ m * (if m = K then 1 + (a - b) / (1 + b) else 1) ≤
        t ^ m * ((1 + a ^ (2 * k + 1)) / (1 + b ^ (2 * k + 1))) :=
      mul_le_mul_of_nonneg_left hfac_ge (pow_nonneg ht0.le m)
    exact h1_le.trans (le_mul_of_one_le_right (by positivity) hrat_ge)
  have hsum_ge : (∑ m ∈ Finset.Icc 1 K, t ^ m) + ((a - b) / (1 + b)) * t ^ K ≤
      ∑ m ∈ Finset.Icc 1 K,
        (N : ℝ) * extTradCurrentDFT N I raux rcyl rfil (m : ZMod N) / I := by
    have hsum_ite : ∑ m ∈ Finset.Icc 1 K,
          (if m = K then (1 + (a - b) / (1 + b)) * t ^ K else t ^ m) =
        (∑ m ∈ Finset.Icc 1 K, t ^ m) + ((a - b) / (1 + b)) * t ^ K := by
      have hsplit : ∀ m : ℕ,
          (if m = K then (1 + (a - b) / (1 + b)) * t ^ K else t ^ m) =
            t ^ m + (if m = K then ((a - b) / (1 + b)) * t ^ K else 0) := fun m ↦ by
        split_ifs with hmK <;> [rw [hmK]; skip] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩]
      simp
    rw [← hsum_ite]
    exact Finset.sum_le_sum hterm_ge
  have hgeom : (∑ m ∈ Finset.Icc 1 K, t ^ m) * (t - 1) = t ^ (K + 1) - t := by
    have hgen : ∀ M : ℕ, (∑ m ∈ Finset.Icc 1 M, t ^ m) * (t - 1) = t ^ (M + 1) - t := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), add_mul, ih, pow_succ t (M + 1)]
          ring
    exact hgen K
  have ht_sub_pos : 0 < t - 1 := sub_pos.mpr ht_gt
  have hgeom_div : ∑ m ∈ Finset.Icc 1 K, t ^ m = (t ^ (K + 1) - t) / (t - 1) :=
    eq_div_of_mul_eq ht_sub_pos.ne' hgeom
  have hden_sq : t ^ 2 - 2 * t + 1 = (t - 1) ^ 2 := by ring
  have htarget_simp : t ^ (K + 1) * (t - 1) / (t ^ 2 - 2 * t + 1) = t ^ (K + 1) / (t - 1) := by
    rw [hden_sq]; field_simp [ht_sub_pos.ne']
  have hrem_le : t / (t - 1) ≤ ((1 / 2 : ℝ) * ((a - b) / (1 + b))) * t ^ K := by
    have hmul : (t⁻¹) ^ K * (t / (t - 1)) ≤ c * (t / (t - 1)) :=
      mul_le_mul_of_nonneg_right hKc.le (div_nonneg ht0.le ht_sub_pos.le)
    have hc_mul : c * (t / (t - 1)) = (1 / 2 : ℝ) * ((a - b) / (1 + b)) := by
      dsimp only [c]; field_simp [ht0.ne', ht_sub_pos.ne']
    have hinv_mul : t ^ K * ((t⁻¹) ^ K * (t / (t - 1))) = t / (t - 1) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    calc t / (t - 1) = t ^ K * ((t⁻¹) ^ K * (t / (t - 1))) := hinv_mul.symm
      _ ≤ t ^ K * (c * (t / (t - 1))) := mul_le_mul_of_nonneg_left hmul (pow_nonneg ht0.le K)
      _ = ((1 / 2 : ℝ) * ((a - b) / (1 + b))) * t ^ K := by rw [hc_mul]; ring
  have hc_pow : c * t ^ (K + 1) / (t - 1) = ((1 / 2 : ℝ) * ((a - b) / (1 + b))) * t ^ K := by
    rw [pow_succ]; dsimp only [c]; field_simp [ht0.ne', ht_sub_pos.ne']
  have hcore_le : (1 + c) * (t ^ (K + 1) / (t - 1)) ≤
      (∑ m ∈ Finset.Icc 1 K, t ^ m) + ((a - b) / (1 + b)) * t ^ K := by
    rw [hgeom_div]
    have h1' : (1 + c) * (t ^ (K + 1) / (t - 1)) =
        t ^ (K + 1) / (t - 1) + ((1 / 2 : ℝ) * ((a - b) / (1 + b))) * t ^ K := by
      rw [add_mul, one_mul, ← hc_pow]; ring
    have h2' : (t ^ (K + 1) - t) / (t - 1) + ((a - b) / (1 + b)) * t ^ K =
        t ^ (K + 1) / (t - 1) + (((a - b) / (1 + b)) * t ^ K - t / (t - 1)) := by
      rw [sub_div]; ring
    linarith
  have hI0 := extTradCurrent_eq_cosine_sum_of_odd hN_odd I raux rcyl rfil 0
  have hK_half : (N - 1) / 2 = K := by omega
  rw [hK_half] at hI0
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at hI0
  have hmul_pos : 0 < 2 * I / (N : ℝ) := div_pos (mul_pos two_pos hI) hN_pos
  have hsum_scaled := mul_le_mul_of_nonneg_left (hcore_le.trans hsum_ge) hmul_pos.le
  have hlhs_eq : (2 * I / (N : ℝ)) * ((1 + c) * (t ^ (K + 1) / (t - 1))) =
      (1 + c) * ((2 * I / (N : ℝ)) * (t ^ (K + 1) * (t - 1) / (t ^ 2 - 2 * t + 1))) := by
    rw [htarget_simp]; ring
  have hrhs_eq : (2 * I / (N : ℝ)) * ∑ m ∈ Finset.Icc 1 K,
        (N : ℝ) * extTradCurrentDFT N I raux rcyl rfil (m : ZMod N) / I =
      2 * ∑ m ∈ Finset.Icc 1 K, extTradCurrentDFT N I raux rcyl rfil (m : ZMod N) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hN_ne, hI.ne']
  rw [hlhs_eq, hrhs_eq] at hsum_scaled
  rw [hI0]
  linarith

private lemma hasSum_extTradMASPotential_bilateral_gen {N : ℕ} [NeZero N]
    {μ₀ raux dref ρ : ℝ} (hraux : 0 ≤ raux) (hρ : raux < ρ) (hdref : 0 < dref) (φ : ℝ)
    (Ivec : Fin N → ℝ) :
    HasSum
      (fun m : {m : ℤ // m ≠ 0} ↦
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((N : ℂ) * circDFT N (fun p ↦ (Ivec ⟨p.val, ZMod.val_lt p⟩ : ℂ))
              (m.1 : ZMod N)) /
            (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
      ((extTradMASPotential N μ₀ raux dref Ivec (polarToComplex ρ φ) +
        (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (ρ / dref) : ℝ) : ℂ) := by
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
            (((Ivec ℓ : ℂ) *
                Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I))) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
        (((-(μ₀ / (2 * Real.pi)) *
            (Ivec ℓ * Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
              Real.cos (φ - masAngle N ℓ)) / ρ)) : ℝ) : ℂ)) := fun ℓ _ ↦ by
    have hmul := (hlog ℓ).mul_left (((μ₀ / (2 * Real.pi) * Ivec ℓ : ℝ) : ℂ))
    have hlim : (((μ₀ / (2 * Real.pi) * Ivec ℓ : ℝ) : ℂ) *
          (((-Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
            Real.cos (φ - masAngle N ℓ)) / ρ) : ℝ) : ℂ))) =
        ((-(μ₀ / (2 * Real.pi)) *
            (Ivec ℓ * Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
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
        (Ivec ℓ * Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
          Real.cos (φ - masAngle N ℓ)) / ρ)) : ℝ) : ℂ)) =
      ((extTradMASPotential N μ₀ raux dref Ivec (polarToComplex ρ φ) +
        (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (ρ / dref) : ℝ) : ℂ) := by
    rw [extTradMASPotential_polar hdref hne]
    have hlog_split : ∀ ℓ : Fin N,
        Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
            dref) =
          Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
              ρ) +
            Real.log (ρ / dref) := fun ℓ ↦ by
      have hdist : 0 < Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
          Real.cos (φ - masAngle N ℓ)) := by
        have hpos := norm_sub_pos_iff.mpr (hne ℓ)
        rwa [norm_polarToComplex_sub_polarToComplex] at hpos
      rw [← Real.log_mul (div_pos hdist hρ_pos).ne' (div_pos hρ_pos hdref).ne']
      congr 1; field_simp [hρ_pos.ne', hdref.ne']
    have hreal : (∑ ℓ : Fin N, -(μ₀ / (2 * Real.pi)) *
          (Ivec ℓ * Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
            Real.cos (φ - masAngle N ℓ)) / ρ))) =
        -(μ₀ / (2 * Real.pi)) * ∑ ℓ : Fin N, Ivec ℓ *
            Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux *
              Real.cos (φ - masAngle N ℓ)) / dref) +
          (μ₀ / (2 * Real.pi)) * (∑ ℓ : Fin N, Ivec ℓ) * Real.log (ρ / dref) := by
      have hlog' : ∀ ℓ : Fin N,
          Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
              ρ) =
            Real.log (Real.sqrt (ρ ^ 2 + raux ^ 2 - 2 * ρ * raux * Real.cos (φ - masAngle N ℓ)) /
                dref) -
              Real.log (ρ / dref) := fun ℓ ↦ by linarith [hlog_split ℓ]
      simp only [hlog', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [← mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    exact_mod_cast hreal
  rw [hpot] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hdft : ∑ ℓ : Fin N, (Ivec ℓ : ℂ) *
        Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I)) =
      (N : ℂ) * circDFT N (fun p ↦ (Ivec ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m.1 : ZMod N) := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [circDFT_intCast_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← mul_assoc, mul_inv_cancel₀ hN,
      one_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hℓ_cast : ((ℓ : ℕ) : ZMod N).val = ℓ.val := ZMod.val_natCast_of_lt ℓ.isLt
    rw [show (⟨((ℓ : ℕ) : ZMod N).val, ZMod.val_lt ((ℓ : ℕ) : ZMod N)⟩ : Fin N) = ℓ from
      Fin.ext hℓ_cast, masAngle_def]
    congr 2; push_cast; ring
  have hsum_fac : ∑ x : Fin N, ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((Ivec x : ℂ) * Complex.exp (-((m.1 : ℂ) * (masAngle N x : ℂ) * Complex.I))) /
          (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I)) =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((∑ ℓ : Fin N, (Ivec ℓ : ℂ) *
            Complex.exp (-((m.1 : ℂ) * (masAngle N ℓ : ℂ) * Complex.I))) /
          (m.1.natAbs : ℂ)) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I)) := by
    simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [hsum_fac, hdft]

/-- Exact bilateral Fourier-Laurent series of `extTradMASPotential` with exact MAS currents
`extTradCurrent`, for all `N ≥ 1`, `0 ≤ raux < ρ`, and `0 < dref`. -/
theorem hasSum_extTradMASPotential_bilateral {N : ℕ} [NeZero N]
    {μ₀ I raux rcyl rfil dref ρ : ℝ} (hraux : 0 ≤ raux) (hρ : raux < ρ) (hdref : 0 < dref)
    (φ : ℝ) :
    HasSum
      (fun m : {m : ℤ // m ≠ 0} ↦
        ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
          (((N : ℂ) * (extTradCurrentDFT N I raux rcyl rfil (m.1 : ZMod N) : ℂ)) /
            (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
            Complex.exp ((m.1 : ℂ) * φ * Complex.I)))
      ((extTradMASPotential N μ₀ raux dref (extTradCurrent N I raux rcyl rfil)
          (polarToComplex ρ φ) +
        (μ₀ / (2 * Real.pi)) * ((N : ℝ) * extTradCurrentDFT N I raux rcyl rfil 0) *
          Real.log (ρ / dref) : ℝ) : ℂ) := by
  have h := hasSum_extTradMASPotential_bilateral_gen (μ₀ := μ₀) hraux hρ hdref φ
    (extTradCurrent N I raux rcyl rfil)
  rw [sum_extTradCurrent] at h
  exact h.congr_fun fun m ↦ by rw [circDFT_extTradCurrent]

private noncomputable def nonzeroIntEquiv : ℕ ⊕ ℕ ≃ {m : ℤ // m ≠ 0} where
  toFun := Sum.elim (fun k ↦ ⟨(k : ℤ) + 1, by omega⟩) (fun k ↦ ⟨-((k : ℤ) + 1), by omega⟩)
  invFun m := if 0 < m.1 then Sum.inl (m.1.natAbs - 1) else Sum.inr (m.1.natAbs - 1)
  left_inv x := by
    cases x with
    | inl k =>
        have h0 : 0 < (k : ℤ) + 1 := by omega
        dsimp; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; congr 1
    | inr k =>
        have h0 : ¬0 < -((k : ℤ) + 1) := by omega
        dsimp; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; congr 1
  right_inv m := by
    ext; rcases m with ⟨m, hm⟩; dsimp; split_ifs with h
    · simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr]; omega

private lemma summable_pow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ q ^ m.1.natAbs) := by
  have hpos : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (fun _ _ h ↦ by omega)
  refine nonzeroIntEquiv.summable_iff.mp (Summable.sum
    (f := fun x : ℕ ⊕ ℕ ↦ q ^ (nonzeroIntEquiv x).1.natAbs)
    (hpos.congr fun k ↦ by dsimp [nonzeroIntEquiv]; congr 1)
    (hpos.congr fun k ↦ by dsimp [nonzeroIntEquiv]; congr 1))

private lemma tsum_bilateral_shift_geom_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (S : ℕ)
    (hS : 1 ≤ S) :
    ∑' m : {m : ℤ // m ≠ 0}, (if S ≤ m.1.natAbs then q ^ m.1.natAbs else 0) =
      2 * (q ^ S / (1 - q)) := by
  let e : ℕ ⊕ ℕ → {m : ℤ // m ≠ 0} := Sum.elim
    (fun k ↦ ⟨((k + S : ℕ) : ℤ), by
      have : k + S ≠ 0 := by omega
      exact_mod_cast this⟩)
    (fun k ↦ ⟨-((k + S : ℕ) : ℤ), by
      have : k + S ≠ 0 := by omega
      omega⟩)
  have he_inj : Function.Injective e := by
    rintro (a | a) (b | b) hxy
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl] at hval
      exact congrArg Sum.inl (by omega)
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hval
      exfalso; omega
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hval
      exfalso; omega
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inr] at hval
      exact congrArg Sum.inr (by omega)
  let f : {m : ℤ // m ≠ 0} → ℝ := fun m ↦ if S ≤ m.1.natAbs then q ^ m.1.natAbs else 0
  have he_range : ∀ m : {m : ℤ // m ≠ 0}, m ∉ Set.range e → f m = 0 := fun m hnot ↦ by
    dsimp only [f]; rw [ite_eq_right_iff]; intro hle
    exfalso; apply hnot
    rcases lt_or_gt_of_ne m.2 with hneg | hpos
    · refine ⟨Sum.inr (m.1.natAbs - S), Subtype.ext ?_⟩
      dsimp [e]; omega
    · refine ⟨Sum.inl (m.1.natAbs - S), Subtype.ext ?_⟩
      dsimp [e]; omega
  have hgeom : HasSum (fun k : ℕ ↦ q ^ (k + S)) (q ^ S / (1 - q)) := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ S)
    have heq : (fun k : ℕ ↦ q ^ S * q ^ k) = fun k : ℕ ↦ q ^ (k + S) := by
      ext k; rw [add_comm k S, pow_add]
    rw [heq, ← div_eq_mul_inv] at h
    exact h
  have hfe : HasSum (fun x : ℕ ⊕ ℕ ↦ f (e x)) (2 * (q ^ S / (1 - q))) := by
    have hinl : HasSum (fun k : ℕ ↦ f (e (Sum.inl k))) (q ^ S / (1 - q)) := by
      refine hgeom.congr_fun fun k ↦ ?_
      dsimp only [f, e, Sum.elim_inl]
      have hle : S ≤ ((k + S : ℕ) : ℤ).natAbs := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Int.natAbs_natCast]
    have hinr : HasSum (fun k : ℕ ↦ f (e (Sum.inr k))) (q ^ S / (1 - q)) := by
      refine hgeom.congr_fun fun k ↦ ?_
      dsimp only [f, e, Sum.elim_inr]
      have hle : S ≤ (-((k + S : ℕ) : ℤ)).natAbs := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Int.natAbs_neg, Int.natAbs_natCast]
    have hsum := HasSum.sum (f := fun x : ℕ ⊕ ℕ ↦ f (e x)) hinl hinr
    simpa [two_mul] using hsum
  exact ((he_inj.hasSum_iff he_range).mp hfe).tsum_eq

private lemma tsum_bilateral_dvd_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (S : ℕ)
    (hS : 1 ≤ S) :
    ∑' m : {m : ℤ // m ≠ 0}, (if S ∣ m.1.natAbs then q ^ (m.1.natAbs - S) else 0) ≤
      2 / (1 - q) := by
  let e : ℕ ⊕ ℕ → {m : ℤ // m ≠ 0} := Sum.elim
    (fun k ↦ ⟨(((k + 1) * S : ℕ) : ℤ), by
      have : (k + 1) * S ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero k) (by omega)
      exact_mod_cast this⟩)
    (fun k ↦ ⟨-(((k + 1) * S : ℕ) : ℤ), by
      have : (k + 1) * S ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero k) (by omega)
      omega⟩)
  have he_inj : Function.Injective e := by
    rintro (a | a) (b | b) hxy
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl] at hval
      have h1 : (a + 1) * S = (b + 1) * S := Int.ofNat.inj hval
      exact congrArg Sum.inl (Nat.succ.inj (mul_right_cancel₀ (by omega) h1))
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hval
      have ha : (0 : ℤ) < (((a + 1) * S : ℕ) : ℤ) := by positivity
      have hb : (0 : ℤ) < (((b + 1) * S : ℕ) : ℤ) := by positivity
      exfalso; omega
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hval
      have ha : (0 : ℤ) < (((a + 1) * S : ℕ) : ℤ) := by positivity
      have hb : (0 : ℤ) < (((b + 1) * S : ℕ) : ℤ) := by positivity
      exfalso; omega
    · have hval := congrArg Subtype.val hxy
      simp only [e, Sum.elim_inr] at hval
      have h1 : (a + 1) * S = (b + 1) * S := Int.ofNat.inj (neg_inj.mp hval)
      exact congrArg Sum.inr (Nat.succ.inj (mul_right_cancel₀ (by omega) h1))
  let f : {m : ℤ // m ≠ 0} → ℝ := fun m ↦ if S ∣ m.1.natAbs then q ^ (m.1.natAbs - S) else 0
  have he_range : ∀ m : {m : ℤ // m ≠ 0}, m ∉ Set.range e → f m = 0 := fun m hnot ↦ by
    dsimp only [f]; rw [ite_eq_right_iff]; intro hdvd
    exfalso; apply hnot
    have hk1 : 1 ≤ m.1.natAbs / S := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr m.2) hdvd) hS
    have hmul : (m.1.natAbs / S - 1 + 1) * S = m.1.natAbs := by
      rw [Nat.sub_add_cancel hk1]; exact Nat.div_mul_cancel hdvd
    have hmul_z : (((m.1.natAbs / S - 1 + 1) * S : ℕ) : ℤ) = (m.1.natAbs : ℤ) := by
      exact_mod_cast hmul
    rcases lt_or_gt_of_ne m.2 with hneg | hpos
    · refine ⟨Sum.inr (m.1.natAbs / S - 1), Subtype.ext ?_⟩
      dsimp [e]; exact_mod_cast (congrArg Neg.neg hmul_z).trans (by omega)
    · refine ⟨Sum.inl (m.1.natAbs / S - 1), Subtype.ext ?_⟩
      dsimp [e]; exact_mod_cast hmul_z.trans (by omega)
  have hfe_le : ∀ x : ℕ ⊕ ℕ, f (e x) ≤ Sum.elim (fun k : ℕ ↦ q ^ k) (fun k : ℕ ↦ q ^ k) x := by
    have hle_mul : ∀ k : ℕ, k ≤ (k + 1) * S - S := fun k ↦ by
      rw [add_mul, one_mul, Nat.add_sub_cancel]; exact Nat.le_mul_of_pos_right k hS
    intro x
    cases x with
    | inl k =>
        dsimp only [f, e, Sum.elim_inl]
        have hnat : (((k + 1) * S : ℕ) : ℤ).natAbs = (k + 1) * S := Int.natAbs_natCast _
        have hdiv : S ∣ (((k + 1) * S : ℕ) : ℤ).natAbs := by
          rw [hnat]; exact dvd_mul_left S (k + 1)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h), hnat]
        exact pow_le_pow_of_le_one hq0 hq1.le (hle_mul k)
    | inr k =>
        dsimp only [f, e, Sum.elim_inr]
        have hnat : (-(((k + 1) * S : ℕ) : ℤ)).natAbs = (k + 1) * S := by
          rw [Int.natAbs_neg, Int.natAbs_natCast]
        have hdiv : S ∣ (-(((k + 1) * S : ℕ) : ℤ)).natAbs := by
          rw [hnat]; exact dvd_mul_left S (k + 1)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h), hnat]
        exact pow_le_pow_of_le_one hq0 hq1.le (hle_mul k)
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hgeom2 : Summable (Sum.elim (fun k : ℕ ↦ q ^ k) (fun k : ℕ ↦ q ^ k)) :=
    Summable.sum (f := Sum.elim (fun k : ℕ ↦ q ^ k) (fun k : ℕ ↦ q ^ k)) hgeom hgeom
  have hsum_fe : Summable (fun x : ℕ ⊕ ℕ ↦ f (e x)) :=
    hgeom2.of_nonneg_of_le (fun _ ↦ by dsimp only [f]; split_ifs <;> positivity) hfe_le
  have h1' : (∑' m : {m : ℤ // m ≠ 0}, f m) = ∑' x : ℕ ⊕ ℕ, f (e x) :=
    ((he_inj.hasSum_iff he_range).mp hsum_fe.hasSum).tsum_eq
  rw [h1']
  refine (hsum_fe.tsum_le_tsum hfe_le hgeom2).trans_eq ?_
  rw [Summable.tsum_sum (f := Sum.elim (fun k : ℕ ↦ q ^ k) (fun k : ℕ ↦ q ^ k)) hgeom hgeom]
  simp only [Sum.elim_inl, Sum.elim_inr, tsum_geometric_of_lt_one hq0 hq1]
  ring

/-- Convergence of the traditional-fundamental-solution MAS potential
`\eqref{obtain-exact-solution-prime}` for `0 < raux < rcyl < rfil`, `0 < dref`, and `rcyl < ‖z‖`. -/
theorem tendsto_extTradMASPotential (μ₀ I : ℝ) {raux rcyl rfil dref : ℝ}
    (hraux : 0 < raux) (h1 : raux < rcyl) (h2 : rcyl < rfil) (hdref : 0 < dref)
    {z : ℂ} (hz : rcyl < ‖z‖) :
    Tendsto (fun N : ℕ ↦
        extTradMASPotential (N + 1) μ₀ raux dref
          (extTradCurrent (N + 1) I raux rcyl rfil) z)
      atTop (𝓝 (extExactScatteredPotential μ₀ I rcyl rfil z)) := by
  have hrcyl : 0 < rcyl := lt_trans hraux h1
  have hrfil : 0 < rfil := lt_trans hrcyl h2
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
  have ha0 : 0 < a := div_pos hrcyl hrfil
  have ha1 : a < 1 := (div_lt_one hrfil).mpr h2
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr h1
  have ht0 : 0 < t := div_pos hcri_pos hraux
  have ht_eq : t = a / b := by
    dsimp only [t, a, b]; rw [criticalRadius_def]; field_simp [hrcyl.ne', hraux.ne', hrfil.ne']
  have ht_pow_eq : ∀ k : ℕ, t ^ k = a ^ k / b ^ k := fun k ↦ by rw [ht_eq, div_pow]
  have hq_nn : 0 ≤ raux / ρ := div_nonneg hraux.le hρ_pos.le
  have hq_lt : raux / ρ < 1 := (div_lt_one hρ_pos).mpr hρ_raux
  have hdiff_tendsto : Tendsto (fun N : ℕ ↦
      (extTradMASPotential (N + 1) μ₀ raux dref (extTradCurrent (N + 1) I raux rcyl rfil) z +
        (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) *
          extTradCurrentDFT (N + 1) I raux rcyl rfil 0) * Real.log (ρ / dref)) -
      extBoundedMASPotential (N + 1) μ₀ raux
        (extBoundedCurrent (N + 1) I raux rcyl rfil) z) atTop (𝓝 0) := by
    have hC_lim : Tendsto (fun N : ℕ ↦
        (|μ₀ / (4 * Real.pi)| * (|I| / (1 - a)) * ((a * raux / ρ) ^ (N + 1) +
          (criticalRadius rcyl rfil / ρ) ^ (N + 1))) * (2 / (1 - raux / ρ))) atTop (𝓝 0) := by
      have ha_q : |a * raux / ρ| < 1 := by
        rw [abs_of_pos (by positivity), mul_div_assoc, mul_comm a]
        exact (mul_lt_of_lt_one_left ha0 hq_lt).trans ha1
      have hc_q : |criticalRadius rcyl rfil / ρ| < 1 := by
        rw [abs_of_pos (div_pos hcri_pos hρ_pos)]; exact (div_lt_one hρ_pos).mpr hρ_cri
      have h1' := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha_q).comp (tendsto_add_atTop_nat 1)
      have h2' := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc_q).comp (tendsto_add_atTop_nat 1)
      simpa using (((h1'.add h2').const_mul (|μ₀ / (4 * Real.pi)| * (|I| / (1 - a)))).mul_const
        (2 / (1 - raux / ρ)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hC_lim)
    intro N
    have hsub := (hasSum_extTradMASPotential_bilateral (N := N + 1) (μ₀ := μ₀) (I := I)
      (rcyl := rcyl) (rfil := rfil) (dref := dref) hraux.le hρ_raux hdref φ).sub
      (hasSum_extBoundedMASPotential_bilateral (N := N + 1) (μ₀ := μ₀) (I := I)
        (rcyl := rcyl) (rfil := rfil) hraux.le hρ_raux φ)
    rw [hz_polar] at hsub
    have hdiff_c : ‖(extTradMASPotential (N + 1) μ₀ raux dref
          (extTradCurrent (N + 1) I raux rcyl rfil) z +
        (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) *
          extTradCurrentDFT (N + 1) I raux rcyl rfil 0) * Real.log (ρ / dref)) -
        extBoundedMASPotential (N + 1) μ₀ raux
          (extBoundedCurrent (N + 1) I raux rcyl rfil) z‖ =
        ‖∑' m : {m : ℤ // m ≠ 0},
          (((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            (((N + 1 : ℕ) : ℂ) *
              (extTradCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)) -
          ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            (((N + 1 : ℕ) : ℂ) *
              (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)))‖ := by
      set lhs : ℝ := (extTradMASPotential (N + 1) μ₀ raux dref
          (extTradCurrent (N + 1) I raux rcyl rfil) z +
        (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) *
          extTradCurrentDFT (N + 1) I raux rcyl rfil 0) * Real.log (ρ / dref)) -
        extBoundedMASPotential (N + 1) μ₀ raux
          (extBoundedCurrent (N + 1) I raux rcyl rfil) z
      calc ‖lhs‖ = ‖(lhs : ℂ)‖ := (Complex.norm_real lhs).symm
        _ = _ := by
          dsimp only [lhs]
          rw [Complex.ofReal_sub, ← hsub.tsum_eq]
    rw [hdiff_c]
    let C0 : ℝ := |μ₀ / (4 * Real.pi)| * (|I| / (1 - a)) *
      ((a * raux / ρ) ^ (N + 1) + (criticalRadius rcyl rfil / ρ) ^ (N + 1))
    let g : {m : ℤ // m ≠ 0} → ℝ := fun m ↦
      if N + 1 ∣ m.1.natAbs then C0 * (raux / ρ) ^ (m.1.natAbs - (N + 1)) else 0
    have hnat_sum : Summable (fun m : {m : ℤ // m ≠ 0} ↦ (raux / ρ) ^ m.1.natAbs) :=
      summable_pow_natAbs hq_nn hq_lt
    have hg_sum : Summable g := by
      have hq_pos : 0 < raux / ρ := div_pos hraux hρ_pos
      refine ((hnat_sum.mul_left (C0 / (raux / ρ) ^ (N + 1))).of_nonneg_of_le
        (fun _ ↦ by dsimp only [g]; split_ifs <;> positivity) (fun m ↦ ?_))
      dsimp only [g]
      split_ifs with hdiv
      · have hle : N + 1 ≤ m.1.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr m.2) hdiv
        have hpow : (raux / ρ) ^ (m.1.natAbs - (N + 1)) =
            (raux / ρ) ^ m.1.natAbs / (raux / ρ) ^ (N + 1) := by
          rw [eq_div_iff (pow_pos hq_pos (N + 1)).ne', ← pow_add, Nat.sub_add_cancel hle]
        exact le_of_eq (by rw [hpow]; ring)
      · positivity
    have hg_tsum_le : ∑' m : {m : ℤ // m ≠ 0}, g m ≤ C0 * (2 / (1 - raux / ρ)) := by
      have hfac : g = fun m : {m : ℤ // m ≠ 0} ↦
          C0 * (if N + 1 ∣ m.1.natAbs then (raux / ρ) ^ (m.1.natAbs - (N + 1)) else 0) := by
        ext m; dsimp only [g]; split_ifs <;> ring
      rw [hfac, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (tsum_bilateral_dvd_geom_le hq_nn hq_lt (N + 1) (Nat.succ_pos N)) (by positivity)
    have hterm_le : ∀ m : {m : ℤ // m ≠ 0},
        ‖((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            (((N + 1 : ℕ) : ℂ) *
              (extTradCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I)) -
          ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
            (((N + 1 : ℕ) : ℂ) *
              (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
              (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
              Complex.exp ((m.1 : ℂ) * φ * Complex.I))‖ ≤ g m := fun m ↦ by
      dsimp only [g]
      by_cases hdvd : N + 1 ∣ m.1.natAbs
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
        have hm0 : (m.1 : ZMod (N + 1)) = 0 := by
          rcases Int.natAbs_eq m.1 with h | h
          · rw [h]; exact (ZMod.natCast_eq_zero_iff m.1.natAbs (N + 1)).mpr hdvd
          · rw [h, Int.cast_neg, neg_eq_zero]
            exact (ZMod.natCast_eq_zero_iff m.1.natAbs (N + 1)).mpr hdvd
        have h1a : 0 < 1 - a ^ (N + 1) := sub_pos.mpr (pow_lt_one₀ ha0.le ha1 (Nat.succ_ne_zero N))
        have h1b : 0 < 1 - b ^ (N + 1) := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (Nat.succ_ne_zero N))
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        have hN_le : N + 1 ≤ m.1.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr m.2) hdvd
        have hdelta : |((N + 1 : ℕ) : ℝ) * (extTradCurrentDFT (N + 1) I raux rcyl rfil 0 -
              extBoundedCurrentDFT (N + 1) I raux rcyl rfil 0)| ≤
            (|I| / (1 - a)) * (a ^ (N + 1) + t ^ (N + 1)) := by
          rw [extTradCurrentDFT_zero, extBoundedCurrentDFT_zero]
          have hsub_eq : ((N + 1 : ℕ) : ℝ) *
              ((I / ((N + 1 : ℕ) : ℝ)) * (a ^ (N + 1) * (1 - b ^ (N + 1))) / (1 - a ^ (N + 1)) -
                (I / ((N + 1 : ℕ) : ℝ)) * (a ^ (N + 1) * (1 - b ^ (N + 1))) /
                  (b ^ (N + 1) * (1 - a ^ (N + 1)))) =
              I * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * (a ^ (N + 1) - t ^ (N + 1)) := by
            rw [ht_pow_eq (N + 1)]
            field_simp [hN1, h1a.ne', (pow_pos hb0 (N + 1)).ne']
          change |((N + 1 : ℕ) : ℝ) * _| ≤ _
          rw [hsub_eq, abs_mul, abs_mul, abs_of_nonneg (div_nonneg h1b.le h1a.le)]
          have h1a_ge : 1 - a ≤ 1 - a ^ (N + 1) := by
            have hpow : a ^ (N + 1) ≤ a := by
              simpa only [pow_one] using pow_le_pow_of_le_one ha0.le ha1.le (Nat.succ_pos N)
            linarith
          have hfac_le : (1 - b ^ (N + 1)) / (1 - a ^ (N + 1)) ≤ 1 / (1 - a) :=
            div_le_div₀ zero_le_one (by linarith [pow_nonneg hb0.le (N + 1)])
              (sub_pos.mpr ha1) h1a_ge
          have hdiff_le : |a ^ (N + 1) - t ^ (N + 1)| ≤ a ^ (N + 1) + t ^ (N + 1) :=
            (abs_sub _ _).trans_eq (by
              rw [abs_of_pos (pow_pos ha0 _), abs_of_pos (pow_pos ht0 _)])
          calc |I| * ((1 - b ^ (N + 1)) / (1 - a ^ (N + 1))) * |a ^ (N + 1) - t ^ (N + 1)|
              ≤ |I| * (1 / (1 - a)) * (a ^ (N + 1) + t ^ (N + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (abs_nonneg I)) hdiff_le
                  (abs_nonneg _) (by positivity)
            _ = (|I| / (1 - a)) * (a ^ (N + 1) + t ^ (N + 1)) := by ring
        have hterm_eq :
            ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
                (((N + 1 : ℕ) : ℂ) *
                  (extTradCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
                  (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
                  Complex.exp ((m.1 : ℂ) * φ * Complex.I)) -
              ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
                (((N + 1 : ℕ) : ℂ) *
                  (extBoundedCurrentDFT (N + 1) I raux rcyl rfil (m.1 : ZMod (N + 1)) : ℂ) /
                  (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
                  Complex.exp ((m.1 : ℂ) * φ * Complex.I)) =
            ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
              (((((N + 1 : ℕ) : ℝ) * (extTradCurrentDFT (N + 1) I raux rcyl rfil 0 -
                  extBoundedCurrentDFT (N + 1) I raux rcyl rfil 0) : ℝ) : ℂ) *
                ((m.1.natAbs : ℂ)⁻¹) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
                Complex.exp ((m.1 : ℂ) * φ * Complex.I)) := by
          rw [hm0]; push_cast; ring
        have hnorm_exp : ‖Complex.exp ((m.1 : ℂ) * φ * Complex.I)‖ = 1 := by
          rw [show (m.1 : ℂ) * φ * Complex.I = (((m.1 : ℝ) * φ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hk_inv : ((m.1.natAbs : ℝ))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; exact Nat.one_le_cast.mpr (Int.natAbs_pos.mpr m.2)
        have hpow_split : (raux / ρ) ^ m.1.natAbs =
            (raux / ρ) ^ (N + 1) * (raux / ρ) ^ (m.1.natAbs - (N + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hN_le]
        have hpow_fac : (a ^ (N + 1) + t ^ (N + 1)) * (raux / ρ) ^ (N + 1) =
            (a * raux / ρ) ^ (N + 1) + (criticalRadius rcyl rfil / ρ) ^ (N + 1) := by
          rw [add_mul, ← mul_pow, ← mul_pow]
          congr 2
          · ring
          · dsimp only [t]; field_simp [hraux.ne', hρ_pos.ne']
        rw [hterm_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, hnorm_exp, mul_one]
        simp only [Complex.norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
          abs_of_nonneg hq_nn]
        calc |μ₀ / (4 * Real.pi)| * (|((N + 1 : ℕ) : ℝ) *
              (extTradCurrentDFT (N + 1) I raux rcyl rfil 0 -
                extBoundedCurrentDFT (N + 1) I raux rcyl rfil 0)| *
              (m.1.natAbs : ℝ)⁻¹ * (raux / ρ) ^ m.1.natAbs)
            ≤ |μ₀ / (4 * Real.pi)| * (((|I| / (1 - a)) * (a ^ (N + 1) + t ^ (N + 1))) * 1 *
                ((raux / ρ) ^ (N + 1) * (raux / ρ) ^ (m.1.natAbs - (N + 1)))) := by
              rw [← hpow_split]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul hdelta hk_inv (by positivity) (by positivity))
                (pow_nonneg hq_nn _)) (abs_nonneg _)
          _ = |μ₀ / (4 * Real.pi)| * (|I| / (1 - a)) *
                ((a ^ (N + 1) + t ^ (N + 1)) * (raux / ρ) ^ (N + 1)) *
                (raux / ρ) ^ (m.1.natAbs - (N + 1)) := by ring
          _ = C0 * (raux / ρ) ^ (m.1.natAbs - (N + 1)) := by
                dsimp only [C0]; rw [hpow_fac]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
        have hm_val : (m.1 : ZMod (N + 1)).val ≠ 0 := by
          intro h0
          have hm_z : (m.1 : ZMod (N + 1)) = 0 := (ZMod.val_eq_zero _).mp h0
          apply hdvd
          rcases Int.natAbs_eq m.1 with h | h
          · exact (ZMod.natCast_eq_zero_iff m.1.natAbs (N + 1)).mp
              (by rw [← Int.cast_natCast (R := ZMod (N + 1)), ← h]; exact hm_z)
          · exact (ZMod.natCast_eq_zero_iff m.1.natAbs (N + 1)).mp
              (neg_eq_zero.mp (by
                rw [← Int.cast_natCast (R := ZMod (N + 1)), ← Int.cast_neg, ← h]; exact hm_z))
        rw [extTradCurrentDFT_of_val_ne_zero (N + 1) I raux rcyl rfil hm_val, sub_self,
          norm_zero]
    exact (norm_tsum_le_tsum_norm hsub.summable.norm).trans
      ((Summable.tsum_le_tsum hterm_le hsub.summable.norm hg_sum).trans hg_tsum_le)
  have hlog_zero : Tendsto (fun N : ℕ ↦
      (μ₀ / (2 * Real.pi)) * (((N + 1 : ℕ) : ℝ) * extTradCurrentDFT (N + 1) I raux rcyl rfil 0) *
        Real.log (ρ / dref)) atTop (𝓝 0) := by
    have hsum_z : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) *
        extTradCurrentDFT (N + 1) I raux rcyl rfil 0) atTop (𝓝 0) := by
      simpa only [← sum_extTradCurrent] using
        tendsto_extTradCurrent_unphysical_sum_zero I hraux.le h1 h2
    simpa using ((hsum_z.const_mul (μ₀ / (2 * Real.pi))).mul_const (Real.log (ρ / dref)))
  have hbdd := tendsto_extBoundedMASPotential μ₀ I hraux h1 h2 hz
  have hcomb := (hdiff_tendsto.add hbdd).sub hlog_zero
  simpa only [zero_add, sub_zero, add_sub_cancel_right] using hcomb.congr fun N ↦ by ring

end TraditionalAsymptotics

/-! ### Section 4: Condition Number (`\eqref{condition-number-kappa-prime}`) and Low-Pass Bound -/

section ConditioningAndInsensitivity

private lemma extTradSys_sup_eigenvalue {N : ℕ} [NeZero N] {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    Finset.sup' Finset.univ Finset.univ_nonempty
        (fun m : Fin N ↦ |circEigenvalue (extTradSysFirstRow N rcyl raux) m|) =
      (N : ℝ) * (1 / (1 - (raux / rcyl) ^ N)) := by
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  set b : ℝ := raux / rcyl
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have h1b : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (NeZero.ne N))
  have heig0 : circEigenvalue (extTradSysFirstRow N rcyl raux) 0 =
      (N : ℝ) * (1 / (1 - b ^ N)) := by
    rw [circEigenvalue_apply, Fin.val_zero, Nat.cast_zero,
      circDFT_extTradSysFirstRow_eq hraux.le hlt 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (ZMod.val_zero (n := N)) h), Complex.ofReal_re]
  have heig_pos_all : ∀ m : Fin N, 0 < circEigenvalue (extTradSysFirstRow N rcyl raux) m :=
    fun m ↦ circEigenvalue_extTradSysFirstRow_pos hraux hlt m
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_) ?_
  · rw [abs_of_pos (heig_pos_all m)]
    by_cases hm0 : m = 0
    · subst hm0; rw [heig0]
    · have hm_val : ((m : ℕ) : ZMod N).val = m.val := ZMod.val_natCast_of_lt m.isLt
      have hm_ne : ((m : ℕ) : ZMod N).val ≠ 0 := by rw [hm_val]; exact Fin.val_ne_of_ne hm0
      rw [circEigenvalue_apply, circDFT_extTradSysFirstRow_eq hraux.le hlt ((m : ℕ) : ZMod N),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hm_val, Complex.ofReal_re]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
      have hb_le1 : b ^ (N - m.val) + b ^ m.val ≤ 2 := by
        linarith [pow_le_one₀ hb0.le hb1.le (n := N - m.val),
          pow_le_one₀ hb0.le hb1.le (n := m.val)]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1b]; linarith
  · rw [← heig0, ← abs_of_pos (heig_pos_all 0)]
    exact Finset.le_sup' (fun m : Fin N ↦ |circEigenvalue (extTradSysFirstRow N rcyl raux) m|)
      (Finset.mem_univ 0)

/-- Exact `ℓ₂` condition number `\eqref{condition-number-kappa-prime}` for even `N = 2 * K`
(`K ≥ 1`): `l2CondNumber = (rcyl / raux) ^ K`. -/
theorem l2CondNumber_extTradSys_eq_even {K : ℕ} (hK : 1 ≤ K) {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    (Matrix.rowCirculant (extTradSysFirstRow (2 * K) rcyl raux)).l2CondNumber =
      (rcyl / raux) ^ K := by
  have : NeZero (2 * K) := ⟨by omega⟩
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  set b : ℝ := raux / rcyl
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have h1b : 0 < 1 - b ^ (2 * K) := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have heven := extTradSysFirstRow_neg (N := 2 * K) rcyl raux
  have hne : ∀ m : Fin (2 * K), circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) m ≠ 0 :=
    fun m ↦ (circEigenvalue_extTradSysFirstRow_pos hraux hlt m).ne'
  have heig0 : circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) 0 =
      ((2 * K : ℕ) : ℝ) * (1 / (1 - b ^ (2 * K))) := by
    rw [circEigenvalue_apply, Fin.val_zero, Nat.cast_zero,
      circDFT_extTradSysFirstRow_eq hraux.le hlt 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (ZMod.val_zero (n := 2 * K)) h), Complex.ofReal_re]
  have heig_pos : ∀ {m : Fin (2 * K)}, m ≠ 0 →
      circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) m =
        ((2 * K : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((b ^ (2 * K - m.val) + b ^ m.val) /
          (1 - b ^ (2 * K)))) := fun {m} hm ↦ by
    have hm_val : ((m : ℕ) : ZMod (2 * K)).val = m.val := ZMod.val_natCast_of_lt m.isLt
    have hm_ne : ((m : ℕ) : ZMod (2 * K)).val ≠ 0 := by rw [hm_val]; exact Fin.val_ne_of_ne hm
    rw [circEigenvalue_apply, circDFT_extTradSysFirstRow_eq hraux.le hlt ((m : ℕ) : ZMod (2 * K)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hm_val, Complex.ofReal_re]
  have heig_pos_all : ∀ m : Fin (2 * K),
      0 < circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) m :=
    fun m ↦ circEigenvalue_extTradSysFirstRow_pos hraux hlt m
  let mK : Fin (2 * K) := ⟨K, by omega⟩
  have hmK_ne : mK ≠ 0 := by simp [mK, Fin.ext_iff]; omega
  have heigK : circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) mK =
      ((2 * K : ℕ) : ℝ) * (b ^ K / (1 - b ^ (2 * K))) := by
    rw [heig_pos hmK_ne]
    simp only [mK, show 2 * K - K = K by omega]
    ring
  have hN_nn : (0 : ℝ) ≤ ((2 * K : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun m : Fin (2 * K) ↦ |circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) m|) =
      ((2 * K : ℕ) : ℝ) * (b ^ K / (1 - b ^ (2 * K))) := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_)
    · rw [← heigK, ← abs_of_pos (heig_pos_all mK)]
      exact Finset.inf'_le (fun m : Fin (2 * K) ↦
        |circEigenvalue (extTradSysFirstRow (2 * K) rcyl raux) m|) (Finset.mem_univ mK)
    · rw [abs_of_pos (heig_pos_all m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [heig0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nn
        exact div_le_div_of_nonneg_right (pow_le_one₀ hb0.le hb1.le) h1b.le
      · rw [heig_pos hm0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nn
        have hsum_ge : 2 * b ^ K ≤ b ^ (2 * K - m.val) + b ^ m.val := by
          by_cases hle : m.val ≤ K
          · set d : ℕ := K - m.val
            have hm_eq : m.val = K - d := by omega
            have hnm_eq : 2 * K - m.val = K + d := by omega
            rw [hnm_eq, hm_eq]
            have hKd : K = (K - d) + d := by omega
            have hpowK : b ^ K = b ^ (K - d) * b ^ d := by conv_lhs => rw [hKd, pow_add]
            have hpow_add : b ^ (K + d) = b ^ (K - d) * b ^ d * b ^ d := by
              rw [pow_add, ← hpowK]
            rw [hpowK, hpow_add]
            have hsq : 0 ≤ b ^ (K - d) * (1 - b ^ d) ^ 2 := by positivity
            linarith
          · set d : ℕ := m.val - K
            have hm_eq : m.val = K + d := by omega
            have hnm_eq : 2 * K - m.val = K - d := by omega
            rw [hnm_eq, hm_eq]
            have hKd : K = (K - d) + d := by omega
            have hpowK : b ^ K = b ^ (K - d) * b ^ d := by conv_lhs => rw [hKd, pow_add]
            have hpow_add : b ^ (K + d) = b ^ (K - d) * b ^ d * b ^ d := by
              rw [pow_add, ← hpowK]
            rw [hpowK, hpow_add]
            have hsq : 0 ≤ b ^ (K - d) * (1 - b ^ d) ^ 2 := by positivity
            linarith
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1b]; linarith
  rw [l2CondNumber_rowCirculant_eq heven hne, extTradSys_sup_eigenvalue hraux hlt, hinf]
  have hN_ne : ((2 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbK_ne : b ^ K ≠ 0 := (pow_pos hb0 K).ne'
  rw [show rcyl / raux = b⁻¹ by dsimp only [b]; rw [inv_div], inv_pow]
  dsimp only [b] at h1b ⊢
  field_simp [hN_ne, h1b.ne', hbK_ne]

/-- Exact `ℓ₂` condition number for odd `N = 2 * K + 1` (`K ≥ 1`):
`l2CondNumber = 2 / ((raux / rcyl) ^ (K + 1) + (raux / rcyl) ^ K)`. -/
theorem l2CondNumber_extTradSys_eq_odd {K : ℕ} (hK : 1 ≤ K) {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    (Matrix.rowCirculant (extTradSysFirstRow (2 * K + 1) rcyl raux)).l2CondNumber =
      2 / ((raux / rcyl) ^ (K + 1) + (raux / rcyl) ^ K) := by
  have : NeZero (2 * K + 1) := ⟨by omega⟩
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  set b : ℝ := raux / rcyl
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have h1b : 0 < 1 - b ^ (2 * K + 1) := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by omega))
  have heven := extTradSysFirstRow_neg (N := 2 * K + 1) rcyl raux
  have hne : ∀ m : Fin (2 * K + 1),
      circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) m ≠ 0 :=
    fun m ↦ (circEigenvalue_extTradSysFirstRow_pos hraux hlt m).ne'
  have heig0 : circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) 0 =
      ((2 * K + 1 : ℕ) : ℝ) * (1 / (1 - b ^ (2 * K + 1))) := by
    rw [circEigenvalue_apply, Fin.val_zero, Nat.cast_zero,
      circDFT_extTradSysFirstRow_eq hraux.le hlt 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (ZMod.val_zero (n := 2 * K + 1)) h), Complex.ofReal_re]
  have heig_pos : ∀ {m : Fin (2 * K + 1)}, m ≠ 0 →
      circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) m =
        ((2 * K + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((b ^ (2 * K + 1 - m.val) + b ^ m.val) /
          (1 - b ^ (2 * K + 1)))) := fun {m} hm ↦ by
    have hm_val : ((m : ℕ) : ZMod (2 * K + 1)).val = m.val := ZMod.val_natCast_of_lt m.isLt
    have hm_ne : ((m : ℕ) : ZMod (2 * K + 1)).val ≠ 0 := by rw [hm_val]; exact Fin.val_ne_of_ne hm
    rw [circEigenvalue_apply,
      circDFT_extTradSysFirstRow_eq hraux.le hlt ((m : ℕ) : ZMod (2 * K + 1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne), hm_val, Complex.ofReal_re]
  have heig_pos_all : ∀ m : Fin (2 * K + 1),
      0 < circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) m :=
    fun m ↦ circEigenvalue_extTradSysFirstRow_pos hraux hlt m
  let mK : Fin (2 * K + 1) := ⟨K, by omega⟩
  have hmK_ne : mK ≠ 0 := by simp [mK, Fin.ext_iff]; omega
  have heigK : circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) mK =
      ((2 * K + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((b ^ (K + 1) + b ^ K) /
        (1 - b ^ (2 * K + 1)))) := by
    rw [heig_pos hmK_ne]
    simp only [mK, show 2 * K + 1 - K = K + 1 by omega]
  have hN_nn : (0 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun m : Fin (2 * K + 1) ↦
          |circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) m|) =
      ((2 * K + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((b ^ (K + 1) + b ^ K) /
        (1 - b ^ (2 * K + 1)))) := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_)
    · rw [← heigK, ← abs_of_pos (heig_pos_all mK)]
      exact Finset.inf'_le (fun m : Fin (2 * K + 1) ↦
        |circEigenvalue (extTradSysFirstRow (2 * K + 1) rcyl raux) m|) (Finset.mem_univ mK)
    · rw [abs_of_pos (heig_pos_all m)]
      by_cases hm0 : m = 0
      · subst hm0; rw [heig0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nn
        have hb_le1 : b ^ (K + 1) + b ^ K ≤ 2 := by
          linarith [pow_le_one₀ hb0.le hb1.le (n := K + 1), pow_le_one₀ hb0.le hb1.le (n := K)]
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1b]; linarith
      · rw [heig_pos hm0]
        refine mul_le_mul_of_nonneg_left ?_ hN_nn
        have hsum_ge : b ^ (K + 1) + b ^ K ≤ b ^ (2 * K + 1 - m.val) + b ^ m.val := by
          by_cases hle : m.val ≤ K
          · set d : ℕ := K - m.val
            have hm_eq : m.val = K - d := by omega
            have hnm_eq : 2 * K + 1 - m.val = K + d + 1 := by omega
            rw [hnm_eq, hm_eq, show K + d + 1 = (K - d) + (2 * d + 1) by omega,
              pow_add b (K - d) (2 * d + 1)]
            have hd1 : 0 ≤ 1 - b ^ d := by linarith [pow_le_one₀ hb0.le hb1.le (n := d)]
            have hd2 : 0 ≤ 1 - b ^ (d + 1) := by linarith [pow_le_one₀ hb0.le hb1.le (n := d + 1)]
            have hfac : 0 ≤ b ^ (K - d) * (1 - b ^ d) * (1 - b ^ (d + 1)) := by positivity
            have hK_eq : b ^ (K - d) * b ^ d = b ^ K := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hK1_eq : b ^ (K - d) * b ^ (d + 1) = b ^ (K + 1) := by
              rw [← pow_add, show K - d + (d + 1) = K + 1 by omega]
            have hK2_eq : b ^ (K - d) * b ^ d * b ^ (d + 1) = b ^ (K - d) * b ^ (2 * d + 1) := by
              rw [mul_assoc, ← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
            linarith [show b ^ (K - d) * (1 - b ^ d) * (1 - b ^ (d + 1)) =
              b ^ (K - d) - b ^ (K - d) * b ^ d - b ^ (K - d) * b ^ (d + 1) +
                b ^ (K - d) * b ^ d * b ^ (d + 1) by ring]
          · set d : ℕ := m.val - (K + 1)
            have hm_eq : m.val = K + d + 1 := by omega
            have hnm_eq : 2 * K + 1 - m.val = K - d := by omega
            have hd_le : d ≤ K := by omega
            rw [hnm_eq, hm_eq, show K + d + 1 = (K - d) + (2 * d + 1) by omega,
              pow_add b (K - d) (2 * d + 1)]
            have hd1 : 0 ≤ 1 - b ^ d := by linarith [pow_le_one₀ hb0.le hb1.le (n := d)]
            have hd2 : 0 ≤ 1 - b ^ (d + 1) := by linarith [pow_le_one₀ hb0.le hb1.le (n := d + 1)]
            have hfac : 0 ≤ b ^ (K - d) * (1 - b ^ d) * (1 - b ^ (d + 1)) := by positivity
            have hK_eq : b ^ (K - d) * b ^ d = b ^ K := by
              rw [← pow_add, Nat.sub_add_cancel hd_le]
            have hK1_eq : b ^ (K - d) * b ^ (d + 1) = b ^ (K + 1) := by
              rw [← pow_add, show K - d + (d + 1) = K + 1 by omega]
            have hK2_eq : b ^ (K - d) * b ^ d * b ^ (d + 1) = b ^ (K - d) * b ^ (2 * d + 1) := by
              rw [mul_assoc, ← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
            linarith [show b ^ (K - d) * (1 - b ^ d) * (1 - b ^ (d + 1)) =
              b ^ (K - d) - b ^ (K - d) * b ^ d - b ^ (K - d) * b ^ (d + 1) +
                b ^ (K - d) * b ^ d * b ^ (d + 1) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_ge h1b.le) (by norm_num)
  rw [l2CondNumber_rowCirculant_eq heven hne, extTradSys_sup_eigenvalue hraux hlt, hinf]
  have hN_ne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_ne : b ^ (K + 1) + b ^ K ≠ 0 := by positivity
  dsimp only [b] at h1b ⊢
  field_simp [hN_ne, h1b.ne', hsum_ne]

/-- Erratum 2 disproof (`\eqref{condition-number-kappa-prime}`, line 491): for every odd
`N = 2 * K + 1` (`K ≥ 1`) and `0 < raux < rcyl`, the ratio of `κ'` to `(rcyl / raux) ^ (N / 2)`
equals the `K`-independent constant `2 * √(raux / rcyl) / (1 + raux / rcyl) < 1`. -/
theorem l2CondNumber_extTradSys_odd_ratio_lt_one {K : ℕ} (hK : 1 ≤ K) {rcyl raux : ℝ}
    (hraux : 0 < raux) (hlt : raux < rcyl) :
    let b : ℝ := raux / rcyl
    (Matrix.rowCirculant (extTradSysFirstRow (2 * K + 1) rcyl raux)).l2CondNumber /
        ((rcyl / raux) ^ (((2 * K + 1 : ℕ) : ℝ) / 2)) =
      2 * Real.sqrt b / (1 + b) ∧ 2 * Real.sqrt b / (1 + b) < 1 := by
  intro b
  have hrcyl : 0 < rcyl := lt_trans hraux hlt
  have hb0 : 0 < b := div_pos hraux hrcyl
  have hb1 : b < 1 := (div_lt_one hrcyl).mpr hlt
  have hsqrt_lt : Real.sqrt b < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hrpow : (rcyl / raux) ^ (((2 * K + 1 : ℕ) : ℝ) / 2) = (b ^ K * Real.sqrt b)⁻¹ := by
    have hinv : rcyl / raux = b⁻¹ := by dsimp only [b]; rw [inv_div]
    have hexp : (((2 * K + 1 : ℕ) : ℝ) / 2) = (K : ℝ) + 1 / 2 := by push_cast; ring
    rw [hinv, hexp, Real.rpow_add (inv_pos.mpr hb0), Real.rpow_natCast, inv_pow,
      Real.inv_rpow hb0.le, ← Real.sqrt_eq_rpow, ← mul_inv]
  constructor
  · rw [l2CondNumber_extTradSys_eq_odd hK hraux hlt, hrpow, div_inv_eq_mul]
    have hbK : b ^ K ≠ 0 := (pow_pos hb0 K).ne'
    have h1b : 1 + b ≠ 0 := by positivity
    rw [pow_succ]
    dsimp only [b] at hbK h1b ⊢
    field_simp [hbK, h1b]
    ring
  · rw [div_lt_one (by positivity)]
    have hsq : 0 < (1 - Real.sqrt b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_lt)
    have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
    nlinarith

/-- Low-pass filter insensitivity bound (Section 4.5): if a perturbation `δI : Fin N → ℝ` has
zero DC mean (`∑ ℓ, δI ℓ = 0`) and zero DFT modes up to cutoff `M`
(`m.val ≤ M ∨ N - m.val ≤ M`), with high-frequency modes bounded by `C`, then its contribution to
`extTradMASPotential` at `polarToComplex ρ φ` (`0 ≤ raux < ρ`) is attenuated by
`(raux / ρ) ^ (M + 1) / (1 - raux / ρ)`. -/
theorem extTradMAS_lowPass_insensitivity_bound {N : ℕ} [NeZero N] (M : ℕ)
    {μ₀ raux dref ρ : ℝ} (hraux : 0 ≤ raux) (hρ : raux < ρ) (hdref : 0 < dref) (φ : ℝ)
    {δI : Fin N → ℝ} (hsum0 : ∑ ℓ : Fin N, δI ℓ = 0)
    (hlow : ∀ m : ZMod N, m.val ≤ M ∨ N - m.val ≤ M →
      circDFT N (fun p ↦ (δI ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m = 0)
    {C : ℝ} (hbound : ∀ m : ZMod N,
      ‖(N : ℂ) * circDFT N (fun p ↦ (δI ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m‖ ≤ C) :
    |extTradMASPotential N μ₀ raux dref δI (polarToComplex ρ φ)| ≤
      (|μ₀| / (2 * Real.pi)) * (C / ((M + 1 : ℕ) : ℝ)) *
        ((raux / ρ) ^ (M + 1) / (1 - raux / ρ)) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt hraux hρ
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  have hq_nn : 0 ≤ raux / ρ := div_nonneg hraux hρ_pos.le
  have hq_lt : raux / ρ < 1 := (div_lt_one hρ_pos).mpr hρ
  have hhas := hasSum_extTradMASPotential_bilateral_gen (μ₀ := μ₀) hraux hρ hdref φ δI
  rw [hsum0, mul_zero, zero_mul, add_zero] at hhas
  set C1 : ℝ := (|μ₀| / (4 * Real.pi)) * (C / ((M + 1 : ℕ) : ℝ))
  let g : {m : ℤ // m ≠ 0} → ℝ := fun m ↦
    if M + 1 ≤ m.1.natAbs then C1 * (raux / ρ) ^ m.1.natAbs else 0
  have hg_sum : Summable g :=
    ((summable_pow_natAbs hq_nn hq_lt).mul_left C1).of_nonneg_of_le
      (fun m ↦ by dsimp only [g]; split_ifs <;> positivity)
      (fun m ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; positivity])
  have hnorm_le : ∀ m : {m : ℤ // m ≠ 0},
      ‖((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        (((N : ℂ) * circDFT N (fun p ↦ (δI ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m.1 : ZMod N)) /
          (m.1.natAbs : ℂ) * (((raux / ρ : ℝ) : ℂ) ^ m.1.natAbs) *
          Complex.exp ((m.1 : ℂ) * φ * Complex.I))‖ ≤ g m := fun m ↦ by
    dsimp only [g]
    by_cases hM : M + 1 ≤ m.1.natAbs
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h)]
      have hnorm_exp : ‖Complex.exp ((m.1 : ℂ) * φ * Complex.I)‖ = 1 := by
        rw [show (m.1 : ℂ) * φ * Complex.I = (((m.1 : ℝ) * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hinv_le : (m.1.natAbs : ℝ)⁻¹ ≤ ((M + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos M)) (Nat.cast_le.mpr hM)
      have h4pi : |μ₀ / (4 * Real.pi)| = |μ₀| / (4 * Real.pi) := by
        rw [abs_div, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
      rw [div_eq_mul_inv _ (m.1.natAbs : ℂ), norm_mul, norm_mul, norm_mul, norm_mul, norm_inv,
        hnorm_exp, mul_one]
      simp only [Complex.norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_of_nonneg hq_nn, h4pi]
      calc |μ₀| / (4 * Real.pi) *
            (‖(N : ℂ) * circDFT N (fun p ↦ (δI ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m.1 : ZMod N)‖ *
              (m.1.natAbs : ℝ)⁻¹ * (raux / ρ) ^ m.1.natAbs)
          ≤ |μ₀| / (4 * Real.pi) *
              (C * ((M + 1 : ℕ) : ℝ)⁻¹ * (raux / ρ) ^ m.1.natAbs) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul (hbound _) hinv_le (by positivity) hC_nn) (pow_nonneg hq_nn _))
              (by positivity)
        _ = C1 * (raux / ρ) ^ m.1.natAbs := by dsimp only [C1]; rw [div_eq_mul_inv]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hM)]
      have hkm : m.1.natAbs ≤ M := by omega
      have hzero : circDFT N (fun p ↦ (δI ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m.1 : ZMod N) = 0 := by
        apply hlow
        rcases Int.natAbs_eq m.1 with hm_pos | hm_neg
        · left
          have hval_le : (m.1 : ZMod N).val ≤ m.1.natAbs := by
            rw [hm_pos, Int.cast_natCast, ZMod.val_natCast]; exact Nat.mod_le _ _
          exact hval_le.trans hkm
        · by_cases hk0 : ((m.1.natAbs : ℕ) : ZMod N) = 0
          · left
            have hm0 : (m.1 : ZMod N) = 0 := by
              rw [hm_neg, Int.cast_neg, Int.cast_natCast, hk0, neg_zero]
            simp [hm0]
          · right
            have hm_eq : (m.1 : ZMod N) = -((m.1.natAbs : ℕ) : ZMod N) := by
              conv_lhs => rw [hm_neg, Int.cast_neg, Int.cast_natCast]
            have hneg_val : (m.1 : ZMod N).val = N - ((m.1.natAbs : ℕ) : ZMod N).val := by
              rw [hm_eq, ZMod.neg_val]
              simp only [hk0, ↓reduceIte]
            have hval_lt : ((m.1.natAbs : ℕ) : ZMod N).val < N := ZMod.val_lt _
            have hsub : N - (m.1 : ZMod N).val = ((m.1.natAbs : ℕ) : ZMod N).val := by
              rw [hneg_val]; omega
            rw [hsub, ZMod.val_natCast]; exact (Nat.mod_le _ _).trans hkm
      rw [hzero, mul_zero, zero_div, zero_mul, zero_mul, mul_zero, norm_zero]
  have hg_tsum : ∑' m : {m : ℤ // m ≠ 0}, g m =
      (|μ₀| / (2 * Real.pi)) * (C / ((M + 1 : ℕ) : ℝ)) *
        ((raux / ρ) ^ (M + 1) / (1 - raux / ρ)) := by
    have hfac : g = fun m : {m : ℤ // m ≠ 0} ↦
        C1 * (if M + 1 ≤ m.1.natAbs then (raux / ρ) ^ m.1.natAbs else 0) := by
      ext m; dsimp only [g]; split_ifs <;> ring
    rw [hfac, tsum_mul_left, tsum_bilateral_shift_geom_eq hq_nn hq_lt (M + 1) (Nat.succ_pos M)]
    dsimp only [C1]; ring
  have hnorm_pot : |extTradMASPotential N μ₀ raux dref δI (polarToComplex ρ φ)| =
      ‖((extTradMASPotential N μ₀ raux dref δI (polarToComplex ρ φ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_pot, ← hhas.tsum_eq]
  exact (norm_tsum_le_tsum_norm hhas.summable.norm).trans
    ((Summable.tsum_le_tsum hnorm_le hhas.summable.norm hg_sum).trans_eq hg_tsum)

end ConditioningAndInsensitivity

end Papers.arxiv_2404_07914
