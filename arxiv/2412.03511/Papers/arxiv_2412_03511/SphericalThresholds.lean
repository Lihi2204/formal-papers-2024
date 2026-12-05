module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spherical $p$-Spin Thresholds, Large-$p$ Asymptotics, and Comparisons

Formalization (under standard Lean axioms) of Section 6 of Ahmed El Alaoui, *Near-optimal
shattering in the Ising pure $p$-spin and rarity of solutions returned by stable algorithms*
(`arXiv:2412.03511`), establishing the spherical soft-OGP threshold $\bar{\beta}_d^{\mathrm{sph}}$,
its large-$p$ limit and numerical enclosure for the pure $p$-spin model, the spherical dynamical
transition $\beta_d^{\mathrm{sph}}$ and its $\sqrt{e}$ limit, the pairwise all-cluster separation
constant $C$, and the spherical algorithmic threshold $E_{\mathrm{ALG}}$ together with their strict
asymptotic separations.

## Main declarations

- `Papers.arxiv_2412_03511.sphericalUpperDynThreshold`,
  `Papers.arxiv_2412_03511.sphericalLimitingUpperDyn`:
  spherical soft-OGP inverse-temperature threshold $\bar{\beta}_d^{\mathrm{sph}}$ and its
  large-$p$ pure $p$-spin limit $\inf_{\lambda > 0} \sqrt{2\lambda} / (1 - e^{-\lambda})$.
- `Papers.arxiv_2412_03511.tendsto_sphericalUpperDynThreshold_purePSpin`,
  `Papers.arxiv_2412_03511.sphericalLimitingUpperDyn_mem_Ioo`:
  convergence $\bar{\beta}_d^{\mathrm{sph}} \to \inf_{\lambda > 0}
  \sqrt{2\lambda}/(1 - e^{-\lambda})$ as $p \to \infty$ and tight rational enclosure $(2.21, 2.22)$.
- `Papers.arxiv_2412_03511.sphericalDynThreshold`,
  `Papers.arxiv_2412_03511.tendsto_sphericalDynThreshold`,
  `Papers.arxiv_2412_03511.sqrt_exp_one_lt_sphericalLimitingUpperDyn`:
  spherical dynamical transition $\beta_d^{\mathrm{sph}}$, its $\sqrt{e}$ limit, and strict gap
  $\sqrt{e} < \lim_{p \to \infty} \bar{\beta}_d^{\mathrm{sph}}$.
- `Papers.arxiv_2412_03511.sphericalAllClusterConst`,
  `Papers.arxiv_2412_03511.sphericalAllClusterConst_mem_Ioo`,
  `Papers.arxiv_2412_03511.sphericalLimitingUpperDyn_lt_sphericalAllClusterConst`:
  all-cluster separation threshold $C \in (2.3, 2.4)$ and strict gap above the soft-OGP limit.
- `Papers.arxiv_2412_03511.sphericalAlgThreshold`,
  `Papers.arxiv_2412_03511.sphericalAlgThreshold_purePSpin`,
  `Papers.arxiv_2412_03511.tendsto_sphericalAlgThreshold_purePSpin`,
  `Papers.arxiv_2412_03511.eventually_sphericalAlgThreshold_lt_upperDynThreshold`:
  spherical algorithmic threshold $E_{\mathrm{ALG}} = \int_0^1 \sqrt{\xi''(x)}\,\mathrm{d}x$,
  closed form $2\sqrt{(p-1)/p}$ for pure $p$-spin, limit $2$, and eventual strict inequality
  $E_{\mathrm{ALG}} < \bar{\beta}_d^{\mathrm{sph}}$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`), Section 6 (`sec:spherical`):
  - Equation (6.1), lines 584–589: `sphericalUpperDynThreshold`.
  - Equation (6.2), lines 590–594: `sphericalLimitingUpperDyn`,
    `tendsto_sphericalUpperDynThreshold_purePSpin`, `sphericalLimitingUpperDyn_mem_Ioo`.
  - Equation (6.3), lines 595–600: `sphericalDynThreshold`, `tendsto_sphericalDynThreshold`,
    `sqrt_exp_one_lt_sphericalLimitingUpperDyn`.
  - Equation (6.4), lines 602–607: `sphericalAllClusterConst`,
    `sphericalAllClusterConst_mem_Ioo`, `sphericalLimitingUpperDyn_lt_sphericalAllClusterConst`,
    `sInf_sphericalAllCluster_swapped_eq`.
  - Lines 609–612: `sphericalAlgThreshold`, `sphericalAlgThreshold_purePSpin`,
    `tendsto_sphericalAlgThreshold_purePSpin`,
    `eventually_sphericalAlgThreshold_lt_upperDynThreshold`.

## Formalization Notes

- Section 6, Equation (6.4) (`main.tex` line 604, `arXiv:2412.03511`): the interval for
  $\lambda_1 > 3\lambda_2 > 0$ ($\lambda_2 \approx 0.71$, $\lambda_1 \approx 2.13$) is printed as
  $[\lambda_1, \lambda_2]$ (matching the order in $[1 - \lambda_1/p, 1 - \lambda_2/p]$ on line
  602), which is empty in $\mathbb{R}$ and collapses the infimum to
  `sphericalLimitingUpperDyn` $< 2.22$ (`sInf_sphericalAllCluster_swapped_eq`). Using the
  intended interval $[\lambda_2, \lambda_1]$ in `sphericalAllClusterConst` yields $C \in (2.3, 2.4)$
  matching $2.342\ldots$ (`sphericalAllClusterConst_mem_Ioo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology

/-! ### Spherical soft-OGP threshold $\bar{\beta}_d^{\mathrm{sph}}$ and limiting profile -/

/-- Spherical soft-OGP inverse-temperature threshold
$\bar{\beta}_d^{\mathrm{sph}} = \inf_{q \in (0, 1)}
\frac{\sqrt{\xi'(1)(1 - q^2)}}{\xi(1) - \xi(q)}$. -/
def sphericalUpperDynThreshold (γ : ℕ → ℝ) : ℝ :=
  sInf ((fun q : ℝ ↦
    Real.sqrt (pSpinCovDeriv γ 1 * (1 - q ^ 2)) /
      (pSpinCovSeries γ 1 - pSpinCovSeries γ q)) '' Ioo (0 : ℝ) 1)

lemma sphericalUpperDynThreshold_def (γ : ℕ → ℝ) :
    sphericalUpperDynThreshold γ =
      sInf ((fun q : ℝ ↦
        Real.sqrt (pSpinCovDeriv γ 1 * (1 - q ^ 2)) /
          (pSpinCovSeries γ 1 - pSpinCovSeries γ q)) '' Ioo (0 : ℝ) 1) := by rfl

theorem sphericalUpperDynThreshold_nonneg {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ) :
    0 ≤ sphericalUpperDynThreshold γ := by
  rw [sphericalUpperDynThreshold_def]
  refine le_csInf (nonempty_Ioo.mpr zero_lt_one |>.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact div_nonneg (Real.sqrt_nonneg _) (hγ.covSeries_one_sub_pos hq.1.le hq.2).le

theorem sphericalUpperDynThreshold_le_of_mem {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    sphericalUpperDynThreshold γ ≤
      Real.sqrt (pSpinCovDeriv γ 1 * (1 - q ^ 2)) /
        (pSpinCovSeries γ 1 - pSpinCovSeries γ q) := by
  rw [sphericalUpperDynThreshold_def]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact div_nonneg (Real.sqrt_nonneg _) (hγ.covSeries_one_sub_pos hr.1.le hr.2).le

/-- Large-$p$ limiting spherical soft-OGP threshold
$\inf_{\lambda > 0} \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}}$ for the pure $p$-spin model. -/
def sphericalLimitingUpperDyn : ℝ :=
  sInf ((fun lam : ℝ ↦ Real.sqrt (2 * lam) / (1 - Real.exp (-lam))) '' Ioi (0 : ℝ))

lemma sphericalLimitingUpperDyn_def :
    sphericalLimitingUpperDyn =
      sInf ((fun lam : ℝ ↦ Real.sqrt (2 * lam) / (1 - Real.exp (-lam))) '' Ioi (0 : ℝ)) := by
  rfl

theorem sphericalLimitingUpperDyn_le_of_pos {lam : ℝ} (hlam : 0 < lam) :
    sphericalLimitingUpperDyn ≤ Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) := by
  rw [sphericalLimitingUpperDyn_def]
  refine csInf_le ⟨0, ?_⟩ ⟨lam, hlam, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hexp : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hx.out])
  exact div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr hexp).le

/-! ### Unimodality and rational bounds for the limiting profile -/

private def limitingProfile (lam : ℝ) : ℝ :=
  Real.sqrt (2 * lam) / (1 - Real.exp (-lam))

private def limitingSqProfile (lam : ℝ) : ℝ :=
  2 * lam / (1 - Real.exp (-lam)) ^ 2

private lemma one_sub_exp_neg_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < 1 - Real.exp (-lam) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))

private lemma sqrt_limitingSqProfile {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (limitingSqProfile lam) = limitingProfile lam := by
  have hden := one_sub_exp_neg_pos hlam
  rw [limitingSqProfile, limitingProfile, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le]

private lemma hasDerivAt_limitingSqProfile {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt limitingSqProfile
      (2 * Real.exp (-lam) * (Real.exp lam - 1 - 2 * lam) / (1 - Real.exp (-lam)) ^ 3) lam := by
  have hden : 1 - Real.exp (-lam) ≠ 0 := (one_sub_exp_neg_pos hlam).ne'
  have hu : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-lam)) lam := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-lam) * (-1)) lam :=
      (hasDerivAt_id lam).neg.exp
    simpa using h1.const_sub (1 : ℝ)
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 lam := by
    simpa using (hasDerivAt_id lam).const_mul (2 : ℝ)
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ 2)
      (2 * (1 - Real.exp (-lam)) * Real.exp (-lam)) lam := by
    simpa [pow_one, mul_assoc] using hu.fun_pow 2
  have hdiv : HasDerivAt limitingSqProfile
      ((2 * (1 - Real.exp (-lam)) ^ 2 -
        2 * lam * (2 * (1 - Real.exp (-lam)) * Real.exp (-lam))) /
        ((1 - Real.exp (-lam)) ^ 2) ^ 2) lam :=
    hnum.fun_div hsq (pow_ne_zero 2 hden)
  refine hdiv.congr_deriv ?_
  have hexp : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have halg : 2 * (1 - Real.exp (-lam)) ^ 2 -
      2 * lam * (2 * (1 - Real.exp (-lam)) * Real.exp (-lam)) =
      2 * (1 - Real.exp (-lam)) * Real.exp (-lam) * (Real.exp lam - 1 - 2 * lam) := by
    calc 2 * (1 - Real.exp (-lam)) ^ 2 -
          2 * lam * (2 * (1 - Real.exp (-lam)) * Real.exp (-lam))
        = 2 * (1 - Real.exp (-lam)) *
            (1 - Real.exp (-lam) - 2 * lam * Real.exp (-lam)) := by ring
      _ = 2 * (1 - Real.exp (-lam)) *
            (Real.exp (-lam) * Real.exp lam - Real.exp (-lam) - 2 * lam * Real.exp (-lam)) := by
          rw [hexp]
      _ = 2 * (1 - Real.exp (-lam)) * Real.exp (-lam) * (Real.exp lam - 1 - 2 * lam) := by ring
  rw [halg]
  field_simp [hden]

private lemma exp_five_fourths_lt : Real.exp (5 / 4 : ℝ) < 7 / 2 := by
  have h58 : Real.exp (5 / 8 : ℝ) < 187 / 100 := by
    have hb := Real.exp_bound' (x := (5 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hpos : 0 < Real.exp (5 / 8 : ℝ) := Real.exp_pos _
  have hadd : (5 / 4 : ℝ) = 5 / 8 + 5 / 8 := by norm_num
  rw [hadd, Real.exp_add]
  nlinarith

private lemma exp_63_50_gt : (88 / 25 : ℝ) < Real.exp (63 / 50 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (63 / 50 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exp_three_fourths_lt : Real.exp (3 / 4 : ℝ) < 53 / 25 := by
  have hb := Real.exp_bound' (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exp_nine_fourths_lt : Real.exp (9 / 4 : ℝ) < (53 / 25 : ℝ) ^ 3 := by
  have h34 := exp_three_fourths_lt
  have hpos : 0 < Real.exp (3 / 4 : ℝ) := Real.exp_pos _
  have hadd : (9 / 4 : ℝ) = 3 / 4 + 3 / 4 + 3 / 4 := by norm_num
  rw [hadd, Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (3 / 4 : ℝ))]

private lemma exp_seven_tenths_gt : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exp_eleven_fifths_gt : (17 / 2 : ℝ) < Real.exp (11 / 5 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (11 / 5 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma exists_minimizer_limitingSqProfile :
    ∃ lamStar ∈ Icc (5 / 4 : ℝ) (63 / 50),
      Real.exp lamStar = 1 + 2 * lamStar ∧
      AntitoneOn limitingSqProfile (Ioc 0 lamStar) ∧
      MonotoneOn limitingSqProfile (Ici lamStar) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp x - 1 - 2 * x
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_lo : ψ (5 / 4) ≤ 0 := by dsimp [ψ]; linarith [exp_five_fourths_lt]
  have hψ_hi : 0 ≤ ψ (63 / 50) := by dsimp [ψ]; linarith [exp_63_50_gt]
  obtain ⟨lamStar, hmem, hroot⟩ := intermediate_value_Icc (by norm_num : (5 / 4 : ℝ) ≤ 63 / 50)
    hψ_cont.continuousOn ⟨hψ_lo, hψ_hi⟩
  have hexp_star : Real.exp lamStar = 1 + 2 * lamStar := by dsimp [ψ] at hroot; linarith
  have hstar_pos : 0 < lamStar := by linarith [hmem.1]
  have hcont_pos : ∀ {s : Set ℝ}, (∀ x ∈ s, 0 < x) → ContinuousOn limitingSqProfile s := by
    intro s hs
    refine ContinuousOn.div (by fun_prop) (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_
    exact pow_ne_zero 2 (one_sub_exp_neg_pos (hs x hx)).ne'
  let dSq : ℝ → ℝ := fun x ↦
    2 * Real.exp (-x) * (Real.exp x - 1 - 2 * x) / (1 - Real.exp (-x)) ^ 3
  have hanti : AntitoneOn limitingSqProfile (Ioc 0 lamStar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := dSq) (convex_Ioc 0 lamStar)
      (hcont_pos fun _ hx ↦ hx.1)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx
      exact (hasDerivAt_limitingSqProfile hx.1).hasDerivWithinAt
    · rw [interior_Ioc] at hx
      set t : ℝ := x / lamStar
      have ht0 : 0 ≤ t := div_nonneg hx.1.le hstar_pos.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hstar_pos).mpr hx.2.le)
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ lamStar) ht1 ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      have htx : t * lamStar = x := div_mul_cancel₀ x hstar_pos.ne'
      rw [htx, hexp_star] at hconv
      have hψx : Real.exp x - 1 - 2 * x ≤ 0 := by dsimp [t] at hconv; nlinarith
      have hden : 0 < (1 - Real.exp (-x)) ^ 3 := pow_pos (one_sub_exp_neg_pos hx.1) 3
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hψx) hden.le
  have hmono : MonotoneOn limitingSqProfile (Ici lamStar) := by
    have hψ_mono : MonotoneOn ψ (Ici lamStar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ Real.exp x - 2)
        (convex_Ici lamStar) hψ_cont.continuousOn (fun x _ ↦ ?_) (fun x hx ↦ ?_)
      · have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - 1) (Real.exp x - 0) x :=
          (Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x (1 : ℝ))
        have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        have hd : HasDerivAt ψ (Real.exp x - 2) x := by simpa [ψ] using h1.fun_sub h2
        exact hd.hasDerivWithinAt
      · rw [interior_Ici] at hx
        have hexp_gt : Real.exp lamStar < Real.exp x := Real.exp_lt_exp.mpr hx
        linarith [hmem.1]
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dSq) (convex_Ici lamStar)
      (hcont_pos fun _ hx ↦ lt_of_lt_of_le hstar_pos hx)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (hasDerivAt_limitingSqProfile (hstar_pos.trans hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      have hψx : 0 ≤ Real.exp x - 1 - 2 * x := by
        have hle := hψ_mono (le_rfl : lamStar ∈ Ici lamStar) hx.le hx.le
        dsimp [ψ] at hle hroot
        linarith
      have hden : 0 < (1 - Real.exp (-x)) ^ 3 :=
        pow_pos (one_sub_exp_neg_pos (hstar_pos.trans hx)) 3
      exact div_nonneg (mul_nonneg (by positivity) hψx) hden.le
  exact ⟨lamStar, hmem, hexp_star, hanti, hmono⟩

private lemma limitingProfile_le_max_endpoints {a b lam : ℝ} (ha : 0 < a) (hlam : lam ∈ Icc a b) :
    limitingProfile lam ≤ max (limitingProfile a) (limitingProfile b) := by
  obtain ⟨lamStar, _, _, hanti, hmono⟩ := exists_minimizer_limitingSqProfile
  have hpos_lam : 0 < lam := lt_of_lt_of_le ha hlam.1
  have hpos_b : 0 < b := lt_of_lt_of_le hpos_lam hlam.2
  rw [← sqrt_limitingSqProfile hpos_lam, ← sqrt_limitingSqProfile ha,
    ← sqrt_limitingSqProfile hpos_b]
  rcases le_total lam lamStar with hle | hge
  · have hsq : limitingSqProfile lam ≤ limitingSqProfile a :=
      hanti ⟨ha, hlam.1.trans hle⟩ ⟨hpos_lam, hle⟩ hlam.1
    exact (Real.sqrt_le_sqrt hsq).trans (le_max_left _ _)
  · have hsq : limitingSqProfile lam ≤ limitingSqProfile b :=
      hmono hge (hge.trans hlam.2) hlam.2
    exact (Real.sqrt_le_sqrt hsq).trans (le_max_right _ _)

/-- Tight rational enclosure $2.21 < \inf_{\lambda > 0} \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}} <
2.22$ for the limiting spherical soft-OGP threshold. -/
theorem sphericalLimitingUpperDyn_mem_Ioo :
    sphericalLimitingUpperDyn ∈ Ioo (221 / 100 : ℝ) (222 / 100 : ℝ) := by
  obtain ⟨lamStar, hmem, hexp_star, hanti, hmono⟩ := exists_minimizer_limitingSqProfile
  have hstar_pos : 0 < lamStar := by linarith [hmem.1]
  have hval : limitingSqProfile lamStar = (1 + 2 * lamStar) ^ 2 / (2 * lamStar) := by
    have h1 : 0 < 1 + 2 * lamStar := by linarith
    have hexp_neg : Real.exp (-lamStar) = (1 + 2 * lamStar)⁻¹ := by
      rw [Real.exp_neg, hexp_star]
    rw [limitingSqProfile, hexp_neg]
    field_simp [h1.ne', hstar_pos.ne']
    ring
  have hsq_lo : (221 / 100 : ℝ) ^ 2 < limitingSqProfile lamStar := by
    rw [hval, lt_div_iff₀ (by positivity)]
    nlinarith [hmem.1, hmem.2]
  have hsq_hi : limitingSqProfile lamStar < (222 / 100 : ℝ) ^ 2 := by
    rw [hval, div_lt_iff₀ (by positivity)]
    nlinarith [hmem.1, hmem.2]
  have hprof_lo : (221 / 100 : ℝ) < limitingProfile lamStar := by
    rw [← sqrt_limitingSqProfile hstar_pos, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 221 / 100)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lo
  have hprof_hi : limitingProfile lamStar < (222 / 100 : ℝ) := by
    rw [← sqrt_limitingSqProfile hstar_pos, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 222 / 100)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_hi
  refine ⟨lt_of_lt_of_le hprof_lo ?_,
    (sphericalLimitingUpperDyn_le_of_pos hstar_pos).trans_lt hprof_hi⟩
  rw [sphericalLimitingUpperDyn_def]
  refine le_csInf (nonempty_Ioi.image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  change limitingProfile lamStar ≤ limitingProfile lam
  rw [← sqrt_limitingSqProfile hstar_pos, ← sqrt_limitingSqProfile hlam]
  rcases le_total lam lamStar with hle | hge
  · exact Real.sqrt_le_sqrt (hanti ⟨hlam, hle⟩ ⟨hstar_pos, le_rfl⟩ hle)
  · exact Real.sqrt_le_sqrt (hmono (le_rfl : lamStar ∈ Ici lamStar) hge hge)

/-! ### Large-$p$ convergence of $\bar{\beta}_d^{\mathrm{sph}}$ for pure $p$-spin -/

private lemma one_sub_one_sub_div_pow_le {p : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlamp : 2 * lam ≤ (p : ℝ)) :
    1 - (1 - lam / (p : ℝ)) ^ p ≤ (1 - Real.exp (-lam)) + 2 * lam ^ 2 / (p : ℝ) := by
  rcases eq_or_lt_of_le (Nat.cast_nonneg p : (0 : ℝ) ≤ p) with hp0 | hp_pos
  · have hlam_eq : lam = 0 := by linarith
    have hp_zero : p = 0 := Nat.cast_eq_zero.mp hp0.symm
    subst hlam_eq hp_zero
    simp
  · set x : ℝ := lam / (p : ℝ)
    have hx0 : 0 ≤ x := div_nonneg hlam0 hp_pos.le
    have hx_half : 2 * x ≤ 1 := by
      dsimp [x]; rw [← mul_div_assoc]; exact (div_le_one hp_pos).mpr hlamp
    have hx1 : x ≤ 1 := by linarith
    have hstep1 : 1 ≤ Real.exp (x + 2 * x ^ 2) * (1 - x) := by
      have h1 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
        linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
      calc (1 : ℝ) ≤ 1 + x ^ 2 * (1 - 2 * x) :=
            le_add_of_nonneg_right (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx_half))
        _ = (1 + (x + 2 * x ^ 2)) * (1 - x) := by ring
        _ ≤ Real.exp (x + 2 * x ^ 2) * (1 - x) :=
            mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hx1)
    have hstep2 : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos (-(x + 2 * x ^ 2))).le
      rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hpow : Real.exp (-lam - 2 * lam ^ 2 / (p : ℝ)) ≤ (1 - x) ^ p := by
      have hexp_pow := pow_le_pow_left₀ (Real.exp_pos _).le hstep2 p
      rw [← Real.exp_nat_mul] at hexp_pow
      have harg : (p : ℝ) * -(x + 2 * x ^ 2) = -lam - 2 * lam ^ 2 / (p : ℝ) := by
        dsimp [x]; field_simp [hp_pos.ne']; ring
      rwa [harg] at hexp_pow
    have hlow :
        Real.exp (-lam) - 2 * lam ^ 2 / (p : ℝ) ≤ Real.exp (-lam - 2 * lam ^ 2 / (p : ℝ)) := by
      have hsub : -lam - 2 * lam ^ 2 / (p : ℝ) = -lam + -(2 * lam ^ 2 / (p : ℝ)) := by ring
      rw [hsub, Real.exp_add]
      have h1 : 1 - 2 * lam ^ 2 / (p : ℝ) ≤ Real.exp (-(2 * lam ^ 2 / (p : ℝ))) := by
        linarith [Real.add_one_le_exp (-(2 * lam ^ 2 / (p : ℝ)))]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam)).le
      have hexp_le_one : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq_nn : 0 ≤ 2 * lam ^ 2 / (p : ℝ) := div_nonneg (by positivity) hp_pos.le
      nlinarith
    linarith

/-- For the pure $p$-spin model $\xi(x) = x^p$, the spherical soft-OGP threshold converges as
$p \to \infty$ to $\inf_{\lambda > 0} \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}}$. -/
theorem tendsto_sphericalUpperDynThreshold_purePSpin :
    Tendsto (fun p : ℕ ↦ sphericalUpperDynThreshold (purePSpinWeights p))
      atTop (𝓝 sphericalLimitingUpperDyn) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set a' : ℝ := (a + sphericalLimitingUpperDyn) / 2
    have ha_lt : a < a' := by dsimp [a']; linarith
    have ha'_lt : a' < sphericalLimitingUpperDyn := by dsimp [a']; linarith
    have hL_lt_three : sphericalLimitingUpperDyn < 3 := by
      linarith [sphericalLimitingUpperDyn_mem_Ioo.2]
    have htend_fac : Tendsto (fun p : ℕ ↦
        sphericalLimitingUpperDyn * Real.sqrt (1 - 8 / (p : ℝ)) / (1 + 5120 / (p : ℝ)))
        atTop (𝓝 sphericalLimitingUpperDyn) := by
      have h0 : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun p : ℕ ↦ 1 - 8 / (p : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (h0.const_mul (8 : ℝ))
      have hden : Tendsto (fun p : ℕ ↦ 1 + 5120 / (p : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (h0.const_mul (5120 : ℝ))
      have hmul : Tendsto (fun p : ℕ ↦ sphericalLimitingUpperDyn * Real.sqrt (1 - 8 / (p : ℝ)))
          atTop (𝓝 sphericalLimitingUpperDyn) := by
        simpa [Pi.mul_def] using
          (tendsto_const_nhds (x := sphericalLimitingUpperDyn)).mul hnum.sqrt
      simpa [Pi.div_def] using hmul.div hden one_ne_zero
    filter_upwards [eventually_ge_atTop 32, htend_fac.eventually (lt_mem_nhds ha'_lt)]
      with p hp hfac
    refine lt_of_lt_of_le ha_lt ?_
    rw [sphericalUpperDynThreshold_def]
    refine le_csInf (nonempty_Ioo.mpr zero_lt_one |>.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hp2 : 2 ≤ p := by omega
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    dsimp only
    simp only [pSpinCovDeriv_purePSpinWeights hp2, pSpinCovSeries_purePSpinWeights hp2,
      one_pow, mul_one]
    set lam : ℝ := (p : ℝ) * (1 - q)
    have hlam_pos : 0 < lam := mul_pos hp_pos (sub_pos.mpr hq.2)
    have hlam_lt_p : lam < (p : ℝ) := by dsimp [lam]; nlinarith [hq.1]
    have hq_eq : q = 1 - lam / (p : ℝ) := by dsimp [lam]; field_simp [hp_pos.ne']; ring
    have hnum_eq : (p : ℝ) * (1 - q ^ 2) = lam * (2 - lam / (p : ℝ)) := by
      rw [hq_eq]; field_simp [hp_pos.ne']; ring
    have hqpow_pos : 0 < 1 - q ^ p := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 (by omega))
    rcases le_or_gt 16 lam with h16 | hlt16
    · have h2 : 1 ≤ 2 - lam / (p : ℝ) := by
        linarith [(div_le_one hp_pos).mpr hlam_lt_p.le]
      have hnum16 : (4 : ℝ) ^ 2 ≤ (p : ℝ) * (1 - q ^ 2) := by rw [hnum_eq]; nlinarith
      have hsqrt4 : (4 : ℝ) ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt hnum16
      have hden1 : 1 - q ^ p ≤ 1 := sub_le_self 1 (pow_nonneg hq.1.le p)
      have hge4 : 4 ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) / (1 - q ^ p) := by
        rw [le_div_iff₀ hqpow_pos]; nlinarith
      linarith
    · rcases le_or_gt lam (1 / 9 : ℝ) with hsmall | hmid
      · have hbern : 1 - lam ≤ q ^ p := by
          have hb := one_add_mul_sub_le_pow (a := q) (by linarith [hq.1]) p
          have hmul : (p : ℝ) * (q - 1) = -lam := by dsimp [lam]; ring
          linarith
        have h2 : 1 ≤ 2 - lam / (p : ℝ) := by
          linarith [(div_le_one hp_pos).mpr hlam_lt_p.le]
        have hnum_ge : lam ≤ (p : ℝ) * (1 - q ^ 2) := by rw [hnum_eq]; nlinarith
        have hsqrt_lam : Real.sqrt lam ≤ 1 / 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
          exact Real.sqrt_le_sqrt (by linarith : lam ≤ (1 / 3 : ℝ) ^ 2)
        have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
        have hge3 : 3 ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) / (1 - q ^ p) := by
          rw [le_div_iff₀ hqpow_pos]
          calc 3 * (1 - q ^ p) ≤ 3 * lam := by linarith
            _ = 3 * Real.sqrt lam * Real.sqrt lam := by
                rw [mul_assoc, Real.mul_self_sqrt hlam_pos.le]
            _ ≤ 1 * Real.sqrt lam :=
                mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
            _ ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) := by
                rw [one_mul]; exact Real.sqrt_le_sqrt hnum_ge
        linarith
      · have hexp_lb : (1 / 10 : ℝ) ≤ 1 - Real.exp (-lam) := by
          have h19 : (10 / 9 : ℝ) ≤ Real.exp (1 / 9 : ℝ) := by
            linarith [Real.add_one_le_exp (1 / 9 : ℝ)]
          have hle : Real.exp (-lam) ≤ Real.exp (-(1 / 9 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hinv : Real.exp (-(1 / 9 : ℝ)) ≤ 9 / 10 := by
            rw [Real.exp_neg]
            exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact h19)
          linarith
        have hden_ub : 1 - q ^ p ≤ (1 - Real.exp (-lam)) * (1 + 5120 / (p : ℝ)) := by
          have hp32 : (32 : ℝ) ≤ p := by exact_mod_cast hp
          have hub := one_sub_one_sub_div_pow_le hlam_pos.le (by linarith)
          rw [← hq_eq] at hub
          have hdiv_le : 2 * lam ^ 2 / (p : ℝ) ≤ 512 / (p : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [hlt16, hlam_pos]) hp_pos.le
          have hprod : 512 / (p : ℝ) ≤ (1 - Real.exp (-lam)) * (5120 / (p : ℝ)) := by
            calc 512 / (p : ℝ) = (1 / 10 : ℝ) * (5120 / (p : ℝ)) := by ring
              _ ≤ (1 - Real.exp (-lam)) * (5120 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hexp_lb (by positivity)
          linarith
        have hnum_lb : 2 * lam * (1 - 8 / (p : ℝ)) ≤ (p : ℝ) * (1 - q ^ 2) := by
          rw [hnum_eq]
          have hdiv : lam / (p : ℝ) ≤ 16 / (p : ℝ) :=
            div_le_div_of_nonneg_right hlt16.le hp_pos.le
          have h1 : 1 - 8 / (p : ℝ) ≤ 1 - (lam / (p : ℝ)) / 2 := by
            linarith [show (16 : ℝ) / (p : ℝ) = 2 * (8 / (p : ℝ)) by ring]
          calc 2 * lam * (1 - 8 / (p : ℝ))
              ≤ 2 * lam * (1 - (lam / (p : ℝ)) / 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = lam * (2 - lam / (p : ℝ)) := by ring
        have hsqrt_lb :
            Real.sqrt (2 * lam) * Real.sqrt (1 - 8 / (p : ℝ)) ≤
              Real.sqrt ((p : ℝ) * (1 - q ^ 2)) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hnum_lb
        have hden_pos2 : 0 < (1 - Real.exp (-lam)) * (1 + 5120 / (p : ℝ)) :=
          mul_pos (one_sub_exp_neg_pos hlam_pos) (by positivity)
        have hprof_ge := sphericalLimitingUpperDyn_le_of_pos hlam_pos
        calc a' ≤ sphericalLimitingUpperDyn * Real.sqrt (1 - 8 / (p : ℝ)) /
              (1 + 5120 / (p : ℝ)) := hfac.le
          _ ≤ (Real.sqrt (2 * lam) / (1 - Real.exp (-lam))) * Real.sqrt (1 - 8 / (p : ℝ)) /
              (1 + 5120 / (p : ℝ)) := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprof_ge (Real.sqrt_nonneg _)) (by positivity)
          _ = (Real.sqrt (2 * lam) * Real.sqrt (1 - 8 / (p : ℝ))) /
              ((1 - Real.exp (-lam)) * (1 + 5120 / (p : ℝ))) := by
              rw [div_mul_eq_mul_div, div_div]
          _ ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) /
              ((1 - Real.exp (-lam)) * (1 + 5120 / (p : ℝ))) :=
              div_le_div_of_nonneg_right hsqrt_lb hden_pos2.le
          _ ≤ Real.sqrt ((p : ℝ) * (1 - q ^ 2)) / (1 - q ^ p) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hqpow_pos hden_ub
  · rw [sphericalLimitingUpperDyn_def] at hb
    obtain ⟨_, ⟨lam, hlam, rfl⟩, hlam_lt⟩ :=
      (csInf_lt_iff ⟨0, by
        rintro _ ⟨x, hx, rfl⟩
        exact div_nonneg (Real.sqrt_nonneg _) (one_sub_exp_neg_pos hx).le⟩
        (nonempty_Ioi.image _)).mp hb
    have hlam_pos : 0 < lam := hlam
    have htend : Tendsto (fun p : ℕ ↦
        Real.sqrt (2 * lam - lam ^ 2 / (p : ℝ)) / (1 - (1 + (-lam) / (p : ℝ)) ^ p))
        atTop (𝓝 (Real.sqrt (2 * lam) / (1 - Real.exp (-lam)))) := by
      have h0 : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun p : ℕ ↦ 2 * lam - lam ^ 2 / (p : ℝ)) atTop (𝓝 (2 * lam)) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (h0.const_mul (lam ^ 2))
      have hden : Tendsto (fun p : ℕ ↦ 1 - (1 + (-lam) / (p : ℝ)) ^ p)
          atTop (𝓝 (1 - Real.exp (-lam))) :=
        tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-lam))
      simpa [Pi.div_def] using hnum.sqrt.div hden (one_sub_exp_neg_pos hlam_pos).ne'
    have hgt_lam : ∀ᶠ p : ℕ in atTop, lam < (p : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop lam)
    filter_upwards [eventually_ge_atTop 2, hgt_lam, htend.eventually (gt_mem_nhds hlam_lt)]
      with p hp2 hplam hval
    set q : ℝ := 1 - lam / (p : ℝ)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hq_mem : q ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [q]; linarith [(div_lt_one hp_pos).mpr hplam],
       by dsimp [q]; linarith [div_pos hlam_pos hp_pos]⟩
    have hle := sphericalUpperDynThreshold_le_of_mem (isFiniteMixture_purePSpinWeights hp2) hq_mem
    simp only [pSpinCovDeriv_purePSpinWeights hp2, pSpinCovSeries_purePSpinWeights hp2,
      one_pow, mul_one] at hle
    have hnum_eq : (p : ℝ) * (1 - q ^ 2) = 2 * lam - lam ^ 2 / (p : ℝ) := by
      dsimp [q]; field_simp [hp_pos.ne']; ring
    have hq_pow : q ^ p = (1 + (-lam) / (p : ℝ)) ^ p := by congr 1; dsimp [q]; ring
    rw [hnum_eq, hq_pow] at hle
    exact hle.trans_lt hval

/-! ### Spherical dynamical transition $\beta_d^{\mathrm{sph}}$ and strict gap -/

/-- Spherical pure $p$-spin dynamical transition inverse temperature
$\beta_d^{\mathrm{sph}} = \sqrt{\frac{(p - 1)^{p - 1}}{p (p - 2)^{p - 2}}}$. -/
def sphericalDynThreshold (p : ℕ) : ℝ :=
  Real.sqrt (((p - 1 : ℕ) : ℝ) ^ (p - 1) / ((p : ℝ) * ((p - 2 : ℕ) : ℝ) ^ (p - 2)))

lemma sphericalDynThreshold_def (p : ℕ) :
    sphericalDynThreshold p =
      Real.sqrt (((p - 1 : ℕ) : ℝ) ^ (p - 1) /
        ((p : ℝ) * ((p - 2 : ℕ) : ℝ) ^ (p - 2))) := by rfl

/-- Large-$p$ convergence $\beta_d^{\mathrm{sph}} \to \sqrt{e}$ as $p \to \infty$. -/
theorem tendsto_sphericalDynThreshold :
    Tendsto sphericalDynThreshold atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  rw [← tendsto_add_atTop_iff_nat 3]
  have hexp : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
      atTop (𝓝 (Real.exp 1)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp 1)
  have hrat : Tendsto (fun n : ℕ ↦
      (1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) / (1 + (2 : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    have h2 : Tendsto (fun n : ℕ ↦ 1 + (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add (h0.const_mul (2 : ℝ))
    simpa [Pi.div_def] using h1.div h2 one_ne_zero
  have hprod : Tendsto (fun n : ℕ ↦
      ((1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) / (1 + (2 : ℝ) / ((n + 1 : ℕ) : ℝ))) *
        (1 + (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) := by
    simpa [Pi.mul_def] using hrat.mul hexp
  refine hprod.sqrt.congr fun n ↦ ?_
  rw [sphericalDynThreshold_def]
  congr 1
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  rw [show ((n + 2 : ℕ) : ℝ) = m + 1 by dsimp [m]; push_cast; ring,
    show ((n + 3 : ℕ) : ℝ) = m + 2 by dsimp [m]; push_cast; ring]
  have hbase : 1 + (1 : ℝ) / m = (m + 1) / m := by field_simp [hm_ne]
  have hfrac : (1 + (1 : ℝ) / m) / (1 + (2 : ℝ) / m) = (m + 1) / (m + 2) := by
    field_simp [hm_ne, (by dsimp [m]; positivity : m + 2 ≠ 0)]
  rw [hfrac, hbase, div_pow, pow_succ (m + 1) (n + 1)]
  field_simp [hm_ne, pow_ne_zero (n + 1) hm_ne, (by dsimp [m]; positivity : m + 2 ≠ 0)]

/-- Strict asymptotic gap $\sqrt{e} < \inf_{\lambda > 0} \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}}$
between the spherical dynamical transition limit and the spherical soft-OGP threshold limit. -/
theorem sqrt_exp_one_lt_sphericalLimitingUpperDyn :
    Real.sqrt (Real.exp 1) < sphericalLimitingUpperDyn := by
  have hexp4 : Real.exp 1 < 2 ^ 2 := by linarith [Real.exp_one_lt_three]
  have hsqrt2 : Real.sqrt (Real.exp 1) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le hexp4
  linarith [sphericalLimitingUpperDyn_mem_Ioo.1]

/-- For all sufficiently large $p$, $\beta_d^{\mathrm{sph}} < \bar{\beta}_d^{\mathrm{sph}}$ in the
pure $p$-spin model. -/
theorem eventually_sphericalDynThreshold_lt_upperDynThreshold :
    ∀ᶠ p : ℕ in atTop,
      sphericalDynThreshold p < sphericalUpperDynThreshold (purePSpinWeights p) := by
  set mid : ℝ := (Real.sqrt (Real.exp 1) + sphericalLimitingUpperDyn) / 2
  have hlo : Real.sqrt (Real.exp 1) < mid := by
    dsimp [mid]; linarith [sqrt_exp_one_lt_sphericalLimitingUpperDyn]
  have hhi : mid < sphericalLimitingUpperDyn := by
    dsimp [mid]; linarith [sqrt_exp_one_lt_sphericalLimitingUpperDyn]
  filter_upwards [tendsto_sphericalDynThreshold.eventually (gt_mem_nhds hlo),
    tendsto_sphericalUpperDynThreshold_purePSpin.eventually (lt_mem_nhds hhi)] with p hp1 hp2
  exact hp1.trans hp2

/-! ### Spherical all-cluster separation threshold $C$ -/

/-- Spherical pairwise all-cluster separation threshold $C$, defined as the infimum of
$v \ge \inf_{\lambda > 0} \sqrt{2\lambda}/(1 - e^{-\lambda})$ admitting $0 < \lambda_2$ and
$\lambda_1 > 3 \lambda_2$ such that $\sqrt{2\lambda}/(1 - e^{-\lambda}) \le v$ throughout the
non-empty interval $[\lambda_2, \lambda_1]$ (corresponding to the overlap window
$[1 - \lambda_1 / p, 1 - \lambda_2 / p]$ with $\lambda_2 < \lambda_1$). -/
def sphericalAllClusterConst : ℝ :=
  sInf {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
    ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
      ∀ lam ∈ Icc lam₂ lam₁, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v}

lemma sphericalAllClusterConst_def :
    sphericalAllClusterConst =
      sInf {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
        ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
          ∀ lam ∈ Icc lam₂ lam₁, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v} := by
  rfl

/-- Tight enclosure $C \in (2.3, 2.4)$ for the spherical all-cluster separation threshold. -/
theorem sphericalAllClusterConst_mem_Ioo :
    sphericalAllClusterConst ∈ Ioo (23 / 10 : ℝ) (24 / 10 : ℝ) := by
  have h710 : limitingProfile (7 / 10) ≤ 119 / 50 := by
    rw [← sqrt_limitingSqProfile (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 119 / 50)]
    refine Real.sqrt_le_sqrt ?_
    have hexp_inv : Real.exp (-(7 / 10 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr
        (by norm_num; exact exp_seven_tenths_gt)
    have hden : (1 / 2 : ℝ) ^ 2 ≤ (1 - Real.exp (-(7 / 10 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [limitingSqProfile, div_le_iff₀ (pow_pos (one_sub_exp_neg_pos (by norm_num)) 2)]
    nlinarith
  have h115 : limitingProfile (11 / 5) ≤ 119 / 50 := by
    rw [← sqrt_limitingSqProfile (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 119 / 50)]
    refine Real.sqrt_le_sqrt ?_
    have hexp_inv : Real.exp (-(11 / 5 : ℝ)) < 2 / 17 := by
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr
        (by norm_num; exact exp_eleven_fifths_gt)
    have hden : (15 / 17 : ℝ) ^ 2 ≤ (1 - Real.exp (-(11 / 5 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [limitingSqProfile, div_le_iff₀ (pow_pos (one_sub_exp_neg_pos (by norm_num)) 2)]
    nlinarith
  have hwitness : (119 / 50 : ℝ) ∈ {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
      ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
        ∀ lam ∈ Icc lam₂ lam₁, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v} := by
    refine ⟨by linarith [sphericalLimitingUpperDyn_mem_Ioo.2],
      7 / 10, by norm_num, 11 / 5, by norm_num, fun lam hlam ↦ ?_⟩
    exact (limitingProfile_le_max_endpoints (by norm_num) hlam).trans (max_le h710 h115)
  have h34 : (231 / 100 : ℝ) ≤ limitingProfile (3 / 4) := by
    rw [← sqrt_limitingSqProfile (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 231 / 100)]
    refine Real.sqrt_le_sqrt ?_
    have hexp_inv : (25 / 53 : ℝ) < Real.exp (-(3 / 4 : ℝ)) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr
        (by norm_num; exact exp_three_fourths_lt)
    have hpos := one_sub_exp_neg_pos (by norm_num : (0 : ℝ) < 3 / 4)
    have hden : (1 - Real.exp (-(3 / 4 : ℝ))) ^ 2 ≤ (28 / 53 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos.le (by linarith) 2
    rw [limitingSqProfile, le_div_iff₀ (pow_pos hpos 2)]
    nlinarith
  have h94 : (231 / 100 : ℝ) ≤ limitingProfile (9 / 4) := by
    rw [← sqrt_limitingSqProfile (by norm_num), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 231 / 100)]
    refine Real.sqrt_le_sqrt ?_
    have hexp_inv : ((25 / 53 : ℝ) ^ 3) < Real.exp (-(9 / 4 : ℝ)) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by positivity) (Real.exp_pos _)).mpr
        (by linarith [exp_nine_fourths_lt])
    have hpos := one_sub_exp_neg_pos (by norm_num : (0 : ℝ) < 9 / 4)
    have hden : (1 - Real.exp (-(9 / 4 : ℝ))) ^ 2 ≤ (1 - (25 / 53 : ℝ) ^ 3) ^ 2 :=
      pow_le_pow_left₀ hpos.le (by linarith) 2
    rw [limitingSqProfile, le_div_iff₀ (pow_pos hpos 2)]
    nlinarith
  have hlb_all : ∀ v ∈ {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
      ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
        ∀ lam ∈ Icc lam₂ lam₁, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v},
      (231 / 100 : ℝ) ≤ v := by
    rintro v ⟨_, lam₂, hlam₂, lam₁, hlam₁, hv⟩
    obtain ⟨lamStar, hmem, _, hanti, hmono⟩ := exists_minimizer_limitingSqProfile
    have hlam₂_lt_lam₁ : lam₂ ≤ lam₁ := by linarith
    rcases le_or_gt lam₂ (3 / 4 : ℝ) with hle | hgt
    · have h34_le_star : (3 / 4 : ℝ) ≤ lamStar := by linarith [hmem.1]
      have hsq := hanti ⟨hlam₂, hle.trans h34_le_star⟩ ⟨by norm_num, h34_le_star⟩ hle
      have hprof : limitingProfile (3 / 4) ≤ limitingProfile lam₂ := by
        rw [← sqrt_limitingSqProfile (by norm_num), ← sqrt_limitingSqProfile hlam₂]
        exact Real.sqrt_le_sqrt hsq
      exact (h34.trans hprof).trans (hv lam₂ ⟨le_rfl, hlam₂_lt_lam₁⟩)
    · have h94_lt : (9 / 4 : ℝ) < lam₁ := by linarith
      have hstar_le_94 : lamStar ≤ (9 / 4 : ℝ) := by linarith [hmem.2]
      have hsq := hmono hstar_le_94 (hstar_le_94.trans h94_lt.le) h94_lt.le
      have hprof : limitingProfile (9 / 4) ≤ limitingProfile lam₁ := by
        rw [← sqrt_limitingSqProfile (by norm_num),
          ← sqrt_limitingSqProfile (by linarith : 0 < lam₁)]
        exact Real.sqrt_le_sqrt hsq
      exact (h94.trans hprof).trans (hv lam₁ ⟨hlam₂_lt_lam₁, le_rfl⟩)
  rw [sphericalAllClusterConst_def]
  refine ⟨lt_of_lt_of_le (by norm_num : (23 / 10 : ℝ) < 231 / 100)
    (le_csInf ⟨119 / 50, hwitness⟩ hlb_all),
    lt_of_le_of_lt (csInf_le ⟨231 / 100, hlb_all⟩ hwitness)
      (by norm_num : (119 / 50 : ℝ) < 24 / 10)⟩

/-- Strict separation $\inf_{\lambda > 0} \frac{\sqrt{2\lambda}}{1 - e^{-\lambda}} < C$ between the
spherical soft-OGP limit and the all-cluster separation threshold. -/
theorem sphericalLimitingUpperDyn_lt_sphericalAllClusterConst :
    sphericalLimitingUpperDyn < sphericalAllClusterConst := by
  linarith [sphericalLimitingUpperDyn_mem_Ioo.2, sphericalAllClusterConst_mem_Ioo.1]

/-- Writing the transposed interval $[\lambda_1, \lambda_2]$ for $\lambda_1 > 3\lambda_2 > 0$ yields
the empty interval in $\mathbb{R}$, collapsing the infimum to `sphericalLimitingUpperDyn` $< 2.22$
rather than $2.342\ldots$. -/
theorem sInf_sphericalAllCluster_swapped_eq :
    sInf {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
      ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
        ∀ lam ∈ Icc lam₁ lam₂, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v} =
      sphericalLimitingUpperDyn := by
  have heq : {v : ℝ | sphericalLimitingUpperDyn ≤ v ∧
      ∃ lam₂ > 0, ∃ lam₁ > 3 * lam₂,
        ∀ lam ∈ Icc lam₁ lam₂, Real.sqrt (2 * lam) / (1 - Real.exp (-lam)) ≤ v} =
      Ici sphericalLimitingUpperDyn := by
    ext v
    refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, 1, zero_lt_one, 4, by norm_num, fun lam hlam ↦ ?_⟩⟩
    exfalso
    linarith [hlam.1, hlam.2]
  rw [heq, csInf_Ici]

/-! ### Spherical algorithmic threshold $E_{\mathrm{ALG}}$ -/

/-- Spherical algorithmic energy threshold
$E_{\mathrm{ALG}} = \int_0^1 \sqrt{\xi''(x)}\,\mathrm{d}x$ for maximizing the mixed $p$-spin
Hamiltonian on the sphere. -/
def sphericalAlgThreshold (γ : ℕ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.sqrt (pSpinCovSecondDeriv γ x)

lemma sphericalAlgThreshold_def (γ : ℕ → ℝ) :
    sphericalAlgThreshold γ = ∫ x in (0 : ℝ)..1, Real.sqrt (pSpinCovSecondDeriv γ x) := by rfl

theorem sphericalAlgThreshold_nonneg (γ : ℕ → ℝ) :
    0 ≤ sphericalAlgThreshold γ := by
  rw [sphericalAlgThreshold_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _

/-- Exact closed form $E_{\mathrm{ALG}} = 2\sqrt{(p - 1) / p}$ for the pure $p$-spin model with
$p \ge 2$. -/
theorem sphericalAlgThreshold_purePSpin {p : ℕ} (hp : 2 ≤ p) :
    sphericalAlgThreshold (purePSpinWeights p) =
      2 * Real.sqrt (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
  rw [sphericalAlgThreshold_def]
  set r : ℝ := ((p - 2 : ℕ) : ℝ) / 2
  have hcongr : EqOn (fun x : ℝ ↦ Real.sqrt (pSpinCovSecondDeriv (purePSpinWeights p) x))
      (fun x : ℝ ↦ Real.sqrt ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) * x ^ r) (uIcc (0 : ℝ) 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only
    rw [pSpinCovSecondDeriv_purePSpinWeights hp x, Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x (p - 2), ← Real.rpow_mul hx.1]
    dsimp [r]
    ring_nf
  have hr_gt : -1 < r := by
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    linarith
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hr_gt)]
  have hr1_pos : 0 < r + 1 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hr1_pos.ne', sub_zero]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hr1_eq : r + 1 = (p : ℝ) / 2 := by
    dsimp [r]
    have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp]; push_cast; rfl
    rw [hp2]
    ring
  rw [hr1_eq, Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_div (Nat.cast_nonneg _)]
  have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  calc Real.sqrt (p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) * (1 / ((p : ℝ) / 2))
      = 2 * Real.sqrt (p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) /
          (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by rw [hsq]; ring
    _ = 2 * (Real.sqrt ((p - 1 : ℕ) : ℝ) / Real.sqrt (p : ℝ)) := by
          field_simp [hsqrt_ne]

/-- Large-$p$ limit $E_{\mathrm{ALG}} \to 2$ for the pure $p$-spin model. -/
theorem tendsto_sphericalAlgThreshold_purePSpin :
    Tendsto (fun p : ℕ ↦ sphericalAlgThreshold (purePSpinWeights p)) atTop (𝓝 2) := by
  have htend : Tendsto (fun p : ℕ ↦ 2 * Real.sqrt (1 - (1 : ℝ) / (p : ℝ))) atTop (𝓝 2) := by
    have h0 : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun p : ℕ ↦ 1 - (1 : ℝ) / (p : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0
    have h2 := tendsto_const_nhds (x := (2 : ℝ)).mul h1.sqrt
    simpa using h2
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with p hp
  rw [sphericalAlgThreshold_purePSpin hp]
  congr 2
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; rfl
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [hp1, sub_div, div_self hp_ne]

/-- For all sufficiently large $p$, the spherical algorithmic threshold satisfies
$E_{\mathrm{ALG}} < \bar{\beta}_d^{\mathrm{sph}}$ in the pure $p$-spin model. -/
theorem eventually_sphericalAlgThreshold_lt_upperDynThreshold :
    ∀ᶠ p : ℕ in atTop,
      sphericalAlgThreshold (purePSpinWeights p) <
        sphericalUpperDynThreshold (purePSpinWeights p) := by
  have h1 := tendsto_sphericalAlgThreshold_purePSpin.eventually
    (gt_mem_nhds (by norm_num : (2 : ℝ) < 21 / 10))
  have h2 := tendsto_sphericalUpperDynThreshold_purePSpin.eventually
    (lt_mem_nhds (by linarith [sphericalLimitingUpperDyn_mem_Ioo.1] :
      (21 / 10 : ℝ) < sphericalLimitingUpperDyn))
  filter_upwards [h1, h2] with p hp1 hp2
  exact hp1.trans hp2

end Papers.arxiv_2412_03511
