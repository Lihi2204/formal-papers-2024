module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2407_16401.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Bessel $J_1$ Tail Estimates and Analytic Fourier Identities for the $\sinh$-Type Window

Formalizes the Section 4 Bessel-function bounds, global analytic Bochner–Fourier transform
representation, and inner/outer Bessel integral estimates for the $\sinh$-type regularized
Shannon sampling formula (`arXiv:2407.16401`):

* **Liouville ODE energy bound for $J_1$**: $|J_1(s)| \le s/2$ for $s > 0$ and
  $|J_1(s)| \le 1 / \sqrt{s}$ for $s \ge 2$ (`abs_besselJ_one_le_half_mul`,
  `abs_besselJ_one_le_inv_sqrt`).
* **Global tail integral bounds**: $s \mapsto |J_1(s)| / \sqrt{s^2 + \beta^2} \in L^1(0, \infty)$
  bounded by $1 / \beta + \sqrt{2}\,\pi / \sqrt{\beta}$ and $1 + \sqrt{2}$
  (`integrableOn_abs_besselJ_one_div_sqrt`, `integral_abs_besselJ_one_div_sqrt_le`,
  `integral_abs_besselJ_one_div_sqrt_le_one_add_sqrt_two`).
* **Outer $J_1$ integral bound (`Lemma:estimate_integralJ1`)**: substitution identity and bound
  $\bigl|\int_1^W J_1(\beta\sqrt{\nu^2 - 1}) / \sqrt{\nu^2 - 1}\,d\nu\bigr| \le
  (1 - e^{-\beta}) / \beta + \sqrt{2}\,\pi / \sqrt{\beta}$ for $W > 1$, $\beta > 0$
  (`integral_besselJ_one_sqrt_sub_one_eq`, `estimate_integralJ1`).
* **Global analytic Bochner–Fourier formula and inner $I_1$ integral**: entire analytic
  continuation of $\mathcal{F}_B(\varphi_{\sinh})$ via `Real.besselJReduced`, inner branch
  $m |w| < \beta$ via `Real.besselI`, and
  $\int_0^1 I_1(\beta\sqrt{1 - \nu^2}) / \sqrt{1 - \nu^2}\,d\nu = (2/\beta)\sinh^2(\beta/2)$
  (`bochnerFourier_sinhWindow_eq_besselJReduced`, `bochnerFourier_sinhWindow_inner`,
  `integral_besselI_one_div_sqrt_one_sub_sq`).

## Source correspondence

* `arxiv.tex`, Section 4 (`sec:sinh`, lines 608–795):
  `Lemma:estimate_integralJ1` (`eq:integralJ1_est`, `eq:est_J1`, `eq:integralJ1_infty`), inner
  Fourier branch (`eq:hatvarphisinh` for $|\nu| < 1$), and `eq:shapecond1`.

## Formalization Notes

None. The paper proof of `Lemma:estimate_integralJ1` invokes an alternating zero-sum argument
via Gradshteyn–Ryzhik 6.645-1; here the exact bound is proved unconditionally using Liouville
energy monotonicity on $[2, \infty)$, integration by parts for $\beta \ge 1$, and the global tail
bound for $0 < \beta < 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology FourierTransform Nat Real ContDiff

namespace Papers.arxiv_2407_16401

/-! ### Liouville ODE energy bound for `J_1` -/

/-- Small-argument bound `|J_1(s)| ≤ s / 2` for `s > 0`. -/
theorem abs_besselJ_one_le_half_mul {s : ℝ} (hs : 0 < s) : |Real.besselJ 1 s| ≤ s / 2 := by
  have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (by norm_num) hs
  rwa [Real.rpow_one, show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, div_one] at h

private lemma even_partial_sum_le_of_antitone_hasSum {a : ℕ → ℝ} {S : ℝ}
    (ha : Antitone a) (hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) S) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * a j ≤ S := by
  have hmono : Monotone fun n : ℕ ↦ ∑ j ∈ Finset.range (2 * n), (-1 : ℝ) ^ j * a j :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * n) = 1 by simp [pow_mul],
        show (-1 : ℝ) ^ (2 * n + 1) = -1 by simp [pow_succ, pow_mul]]
      linarith [ha (Nat.le_succ (2 * n))]
  exact ge_of_tendsto (hsum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hn ↦ by omega⟩))
    (eventually_atTop.mpr ⟨k, fun _ hn ↦ hmono hn⟩)

private lemma le_odd_partial_sum_of_antitone_hasSum {a : ℕ → ℝ} {S : ℝ}
    (ha : Antitone a) (hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) S) (k : ℕ) :
    S ≤ ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * a j := by
  have hanti : Antitone fun n : ℕ ↦ ∑ j ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ j * a j :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, show (-1 : ℝ) ^ (2 * n + 1) = -1 by simp [pow_succ, pow_mul],
        show (-1 : ℝ) ^ (2 * n + 2) = 1 by
          rw [show 2 * n + 2 = 2 * (n + 1) by omega]; simp [pow_mul]]
      linarith [ha (Nat.le_succ (2 * n + 1))]
  exact le_of_tendsto (hsum.tendsto_sum_nat.comp
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hn ↦ by omega⟩))
    (eventually_atTop.mpr ⟨k, fun _ hn ↦ hanti hn⟩)

private lemma antitone_inv_fact_prod (k : ℕ) :
    Antitone fun j : ℕ ↦ ((j ! : ℝ) * ((j + k)! : ℝ))⁻¹ :=
  antitone_nat_of_succ_le fun n ↦ inv_anti₀ (by positivity) <|
    mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
      (by exact_mod_cast Nat.factorial_le (by omega : n + k ≤ (n + 1) + k))
      (by positivity) (by positivity)

private lemma besselJ_zero_two_bounds : 2 / 9 ≤ Real.besselJ 0 2 ∧ Real.besselJ 0 2 ≤ 1 / 4 := by
  let a : ℕ → ℝ := fun j ↦ ((j ! : ℝ) * ((j + 0)! : ℝ))⁻¹
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) (Real.besselJ 0 2) := by
    simpa [a, div_eq_mul_inv] using Real.hasSum_besselJ_natCast 0 2
  have hlo := even_partial_sum_le_of_antitone_hasSum (antitone_inv_fact_prod 0) hsum 2
  have hhi := le_odd_partial_sum_of_antitone_hasSum (antitone_inv_fact_prod 0) hsum 1
  norm_num [a, Finset.sum_range_succ, Nat.factorial] at hlo hhi; exact ⟨hlo, hhi⟩

private lemma besselJ_one_two_bounds : 1 / 2 ≤ Real.besselJ 1 2 ∧ Real.besselJ 1 2 ≤ 7 / 12 := by
  let b : ℕ → ℝ := fun j ↦ ((j ! : ℝ) * ((j + 1)! : ℝ))⁻¹
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * b j) (Real.besselJ 1 2) := by
    simpa [b, div_eq_mul_inv] using Real.hasSum_besselJ_natCast 1 2
  have hlo := even_partial_sum_le_of_antitone_hasSum (antitone_inv_fact_prod 1) hsum 1
  have hhi := le_odd_partial_sum_of_antitone_hasSum (antitone_inv_fact_prod 1) hsum 1
  norm_num [b, Finset.sum_range_succ, Nat.factorial] at hlo hhi; exact ⟨hlo, hhi⟩

private lemma deriv_sqrt_mul_besselJ_one_at_two :
    deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ 1 y) 2 =
      (4 * Real.besselJ 0 2 - Real.besselJ 1 2) / (2 * Real.sqrt 2) := by
  have hd1 : DifferentiableAt ℝ (Real.besselJ 1) 2 := by
    simpa using (Real.analyticAt_besselJ_natCast 1 2).differentiableAt
  have hj1 : deriv (Real.besselJ 1) 2 = Real.besselJ 0 2 - Real.besselJ 1 2 / 2 := by
    linarith [((hasDerivAt_id' 2).mul hd1.hasDerivAt).unique (Real.hasDerivAt_mul_besselJ_one 2)]
  have hu : deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ 1 y) 2 =
      1 / (2 * Real.sqrt 2) * Real.besselJ 1 2 + Real.sqrt 2 * deriv (Real.besselJ 1) 2 :=
    ((Real.hasDerivAt_sqrt two_ne_zero).mul hd1.hasDerivAt).deriv
  rw [hu, hj1]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt two_pos.le]; ring

private lemma liouvilleEnergy_antitoneOn :
    AntitoneOn (fun s : ℝ ↦ (Real.sqrt s * Real.besselJ 1 s) ^ 2 +
      (deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ 1 y) s) ^ 2 / (1 - 3 / (4 * s ^ 2)))
      (Set.Ici (2 : ℝ)) := by
  let u : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.besselJ 1 y
  let u' : ℝ → ℝ := fun y ↦
    1 / (2 * Real.sqrt y) * Real.besselJ 1 y + Real.sqrt y * deriv (Real.besselJ 1) y
  let p : ℝ → ℝ := fun y ↦ 1 - 3 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + (deriv u y) ^ 2 / p y
  have hd1 : ∀ {y : ℝ}, DifferentiableAt ℝ (Real.besselJ 1) y := fun {y} ↦ by
    simpa using (Real.analyticAt_besselJ_natCast 1 y).differentiableAt
  have hu_hd : ∀ {y : ℝ}, 0 < y → HasDerivAt u (u' y) y := fun {y} hy ↦
    (Real.hasDerivAt_sqrt hy.ne').mul hd1.hasDerivAt
  have hdu_d : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ (deriv u) y := fun {y} hy ↦ by
    have hev : deriv u =ᶠ[𝓝 y] u' := eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ (hu_hd ht).deriv
    have hsq := (Real.hasDerivAt_sqrt hy.ne').differentiableAt
    have hd2 : DifferentiableAt ℝ (deriv (Real.besselJ 1)) y := by
      simpa using (Real.analyticAt_besselJ_natCast 1 y).deriv.differentiableAt
    exact ((((differentiableAt_const _).div (hsq.const_mul 2)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hy).ne')).mul hd1).add
      (hsq.mul hd2)).congr_of_eventuallyEq hev
  have hp_pos : ∀ {s : ℝ}, 2 ≤ s → 0 < p s := fun {s} hs ↦ by
    dsimp only [p]; have h4 : (4 : ℝ) ≤ s ^ 2 := by nlinarith
    linarith [show 3 / (4 * s ^ 2) ≤ 3 / 16 by gcongr; nlinarith]
  have hp_hd : ∀ {s : ℝ}, 2 ≤ s → HasDerivAt p (3 / (2 * s ^ 3)) s := fun {s} hs ↦ by
    have hs_ne : s ≠ 0 := by linarith
    rw [show p = fun y : ℝ ↦ 1 - (3 / 4 : ℝ) * (y ^ 2)⁻¹ by ext y; dsimp only [p]; ring]
    exact ((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_pow 2 s).inv
      (pow_ne_zero 2 hs_ne)).const_mul (3 / 4))).congr_deriv (by field_simp [hs_ne]; ring)
  have hE_hd : ∀ s ∈ Set.Ioi (2 : ℝ),
      HasDerivAt E (-(3 / (2 * s ^ 3)) * (deriv u s) ^ 2 / (p s) ^ 2) s := fun s hs ↦ by
    have hs2 : 2 ≤ s := le_of_lt hs; have hs0 : 0 < s := by linarith
    have hode := Real.sqrt_mul_besselJ_natCast_liouville_ode 1 hs0
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hode; norm_num at hode
    have hu'' : deriv (deriv u) s = -p s * u s := by
      have hode' : deriv (deriv u) s + p s * u s = 0 := by simpa [u, p] using hode
      linarith
    have hd_u2 : HasDerivAt (fun y ↦ u y ^ 2) (2 * u s * deriv u s) s := by
      convert ((hu_hd hs0).pow 2) using 1; rw [(hu_hd hs0).deriv]; ring
    have hd_du2 : HasDerivAt (fun y ↦ deriv u y ^ 2) (2 * deriv u s * deriv (deriv u) s) s := by
      convert ((hdu_d hs0).hasDerivAt.pow 2) using 1; ring
    refine (hd_u2.add (hd_du2.div (hp_hd hs2) (hp_pos hs2).ne')).congr_deriv ?_
    rw [hu'']; field_simp [(hp_pos hs2).ne']; ring
  have hE_cont : ContinuousOn E (Set.Ici (2 : ℝ)) := fun s hs ↦ by
    have hs0 : 0 < s := by linarith [Set.mem_Ici.mp hs]
    exact (((hu_hd hs0).continuousAt.pow 2).add (((hdu_d hs0).continuousAt.pow 2).div
      (hp_hd hs).continuousAt (hp_pos hs).ne')).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2) hE_cont
    (fun s hs ↦ (hE_hd s (by simpa [interior_Ici] using hs)).hasDerivWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs; have hs0 : 0 < s := by linarith [Set.mem_Ioi.mp hs]
  rw [neg_mul, neg_div]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))

/-- Liouville ODE uniform decay bound `|J_1(s)| ≤ 1 / √s` for all `s ≥ 2`. -/
theorem abs_besselJ_one_le_inv_sqrt {s : ℝ} (hs : 2 ≤ s) :
    |Real.besselJ 1 s| ≤ 1 / Real.sqrt s := by
  have hs0 : 0 < s := by linarith
  let u : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.besselJ 1 y
  let p : ℝ → ℝ := fun y ↦ 1 - 3 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + (deriv u y) ^ 2 / p y
  have hp_pos : 0 < p s := by
    dsimp only [p]; have h4 : (4 : ℝ) ≤ s ^ 2 := by nlinarith
    linarith [show 3 / (4 * s ^ 2) ≤ 3 / 16 by gcongr; nlinarith]
  have hE_le : E s ≤ E 2 :=
    liouvilleEnergy_antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hE2_le : E 2 ≤ 673 / 936 := by
    dsimp only [E, u, p]; rw [deriv_sqrt_mul_besselJ_one_at_two]
    obtain ⟨hJ0_lo, hJ0_hi⟩ := besselJ_zero_two_bounds
    obtain ⟨hJ1_lo, hJ1_hi⟩ := besselJ_one_two_bounds
    have hu2_sq : (Real.sqrt 2 * Real.besselJ 1 2) ^ 2 ≤ 49 / 72 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]; nlinarith
    have hdu2_sq :
        ((4 * Real.besselJ 0 2 - Real.besselJ 1 2) / (2 * Real.sqrt 2)) ^ 2 ≤ 1 / 32 := by
      rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le]
      have hnum : (4 * Real.besselJ 0 2 - Real.besselJ 1 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    rw [show (1 : ℝ) - 3 / (4 * (2 : ℝ) ^ 2) = 13 / 16 by norm_num]; linarith
  have h1 : u s ^ 2 ≤ E s := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp_pos.le)
  have habs_mul : Real.sqrt s * |Real.besselJ 1 s| ≤ 1 := by
    have hsq : (Real.sqrt s * |Real.besselJ 1 s|) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      have hle : u s ^ 2 ≤ (673 / 936 : ℝ) := h1.trans (hE_le.trans hE2_le)
      have hle1 : u s ^ 2 ≤ (1 : ℝ) ^ 2 := hle.trans (by norm_num)
      rw [mul_pow, sq_abs, ← mul_pow]
      simpa [u] using hle1
    nlinarith [mul_nonneg (Real.sqrt_nonneg s) (abs_nonneg (Real.besselJ 1 s))]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr hs0)).mpr habs_mul

/-! ### Global tail integral bounds on `|J_1(s)| / √(s^2 + β^2)` -/

private lemma integral_Ioi_two_inv_sqrt_mul_add {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ 1 / (Real.sqrt s * (s + β))) (Set.Ioi 2) volume ∧
      (∫ s in Set.Ioi (2 : ℝ), 1 / (Real.sqrt s * (s + β))) ≤ Real.pi / Real.sqrt β := by
  let g : ℝ → ℝ := fun s ↦ (2 / Real.sqrt β) * Real.arctan (Real.sqrt (s / β))
  let g' : ℝ → ℝ := fun s ↦ 1 / (Real.sqrt s * (s + β))
  have hcont : ContinuousWithinAt g (Set.Ici 2) 2 := (by fun_prop : Continuous g).continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hs0 : 0 < s := by linarith [Set.mem_Ioi.mp hs]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t / β))
        (1 / (2 * Real.sqrt β * Real.sqrt s)) s := by
      refine (((hasDerivAt_id' s).div_const β).sqrt (div_pos hs0 hβ).ne').congr_deriv ?_
      rw [Real.sqrt_div hs0.le]
      field_simp [hβ.ne', (Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hs0).ne']
      rw [Real.sq_sqrt hβ.le]
    refine (((Real.hasDerivAt_arctan (Real.sqrt (s / β))).comp s h1).const_mul
      (2 / Real.sqrt β)).congr_deriv ?_
    dsimp only [Function.comp_apply, g']; rw [Real.sq_sqrt (div_pos hs0 hβ).le]
    field_simp [hβ.ne', (Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hs0).ne',
      (by positivity : s + β ≠ 0)]; rw [Real.sq_sqrt hβ.le]; ring
  have hg'_nn : ∀ s ∈ Set.Ioi (2 : ℝ), 0 ≤ g' s := fun s hs ↦ by
    have hs0 : 0 < s := by linarith [Set.mem_Ioi.mp hs]
    dsimp only [g']; positivity
  have hg_tend : Tendsto g atTop (𝓝 (Real.pi / Real.sqrt β)) := by
    have ht1 : Tendsto (fun s : ℝ ↦ s / β) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B * β, fun s hs ↦ (le_div_iff₀ hβ).mpr hs⟩
    have ht3 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_sqrt_atTop.comp ht1)).const_mul (2 / Real.sqrt β)
    rwa [show (2 / Real.sqrt β) * (Real.pi / 2) = Real.pi / Real.sqrt β by ring] at ht3
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nn hg_tend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nn hg_tend]
  linarith [mul_nonneg (by positivity : 0 ≤ 2 / Real.sqrt β)
    (Real.arctan_nonneg.mpr (Real.sqrt_nonneg (2 / β)))]

private lemma integral_abs_besselJ_one_div_sqrt_aux {β : ℝ} (hβ : 0 < β) :
    let f : ℝ → ℝ := fun s ↦ |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2)
    IntegrableOn f (Set.Ioi 0) volume ∧
      (∫ s in Set.Ioi (0 : ℝ), f s) ≤ 1 / β + Real.sqrt 2 * Real.pi / Real.sqrt β ∧
      (∫ s in Set.Ioi (0 : ℝ), f s) ≤ 1 + Real.sqrt 2 := by
  intro f
  have hf_cont : Continuous f :=
    (continuous_abs.comp (by simpa using Real.continuous_besselJ_natCast 1)).div (by fun_prop)
      fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnear_int : IntegrableOn f (Set.Ioc 0 2) volume := (hf_cont.intervalIntegrable 0 2).1
  have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Set.Ioi 2) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hf_le_rpow : ∀ s ∈ Set.Ioi (2 : ℝ), f s ≤ s ^ (-(3 / 2 : ℝ)) := fun s hs ↦ by
    have hs2 : 2 ≤ s := (Set.mem_Ioi.mp hs).le; have hs0 : 0 < s := by linarith
    have hsqrt_le : s ≤ Real.sqrt (s ^ 2 + β ^ 2) :=
      (Real.sqrt_sq hs0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
    refine ((div_le_div_of_nonneg_right (abs_besselJ_one_le_inv_sqrt hs2)
      (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) hs0 hsqrt_le)).trans_eq
      ?_
    rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hs0.le,
      ← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; norm_num
  have hfar_int : IntegrableOn f (Set.Ioi 2) volume := by
    refine hrpow.mono' hf_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]; exact hf_le_rpow s hs
  have hsplit : ∫ s in Set.Ioi (0 : ℝ), f s =
      (∫ s in Set.Ioc (0 : ℝ) 2, f s) + (∫ s in Set.Ioi (2 : ℝ), f s) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hnear_int hfar_int]
  have hnear_sqrt : (∫ s in Set.Ioc (0 : ℝ) 2, f s) ≤ (Real.sqrt (4 + β ^ 2) - β) / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + β ^ 2) / 2)
        ((s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) s := fun s _ ↦
      ((((by simpa using (hasDerivAt_pow 2 s).add_const (β ^ 2) :
        HasDerivAt (fun t : ℝ ↦ t ^ 2 + β ^ 2) (2 * s) s).sqrt
        (by positivity : s ^ 2 + β ^ 2 ≠ 0)).div_const 2).congr_deriv (by ring))
    have hc : Continuous (fun s : ℝ ↦ (s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) :=
      (continuous_id.div_const 2).div (by fun_prop) fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hval : (∫ s in Set.Ioc (0 : ℝ) 2, (s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) =
        (Real.sqrt (4 + β ^ 2) - β) / 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 2)]
      norm_num [Real.sqrt_sq hβ.le]; ring
    exact (setIntegral_mono_on hnear_int (hc.intervalIntegrable 0 2).1 measurableSet_Ioc fun s hs ↦
      div_le_div_of_nonneg_right (abs_besselJ_one_le_half_mul hs.1) (Real.sqrt_nonneg _)).trans_eq
      hval
  have hnear_inv : (∫ s in Set.Ioc (0 : ℝ) 2, f s) ≤ 1 / β := by
    refine hnear_sqrt.trans ?_; rw [div_le_div_iff₀ two_pos hβ]
    have hsq : (β * Real.sqrt (4 + β ^ 2)) ^ 2 ≤ (β ^ 2 + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [mul_nonneg hβ.le (Real.sqrt_nonneg (4 + β ^ 2))]
  have hnear_one : (∫ s in Set.Ioc (0 : ℝ) 2, f s) ≤ 1 := by
    refine hnear_sqrt.trans ?_
    have hsqrt_le : Real.sqrt (4 + β ^ 2) ≤ β + 2 :=
      (Real.sqrt_le_sqrt (by nlinarith [hβ])).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  obtain ⟨hinv_int, hinv_le⟩ := integral_Ioi_two_inv_sqrt_mul_add hβ
  have hfar_pi : (∫ s in Set.Ioi (2 : ℝ), f s) ≤ Real.sqrt 2 * Real.pi / Real.sqrt β := by
    have hmono := setIntegral_mono_on hfar_int (hinv_int.const_mul (Real.sqrt 2))
      measurableSet_Ioi fun s hs ↦ by
        have hs2 : 2 ≤ s := (Set.mem_Ioi.mp hs).le; have hs0 : 0 < s := by linarith
        have hsqrt_le : s + β ≤ Real.sqrt 2 * Real.sqrt (s ^ 2 + β ^ 2) := by
          have hsq : (s + β) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (s ^ 2 + β ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity)]
            nlinarith [sq_nonneg (s - β)]
          nlinarith [add_nonneg hs0.le hβ.le,
            mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (s ^ 2 + β ^ 2))]
        have hdiv_le : 1 / Real.sqrt (s ^ 2 + β ^ 2) ≤ Real.sqrt 2 / (s + β) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]; linarith
        refine (div_le_div_of_nonneg_right (abs_besselJ_one_le_inv_sqrt hs2)
          (Real.sqrt_nonneg _)).trans ?_
        rw [div_eq_mul_inv (1 / Real.sqrt s)]
        exact (mul_le_mul_of_nonneg_left (by simpa using hdiv_le) (by positivity)).trans_eq
          (by field_simp [(Real.sqrt_pos.mpr hs0).ne', (by positivity : s + β ≠ 0)])
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hfar_sqrt2 : (∫ s in Set.Ioi (2 : ℝ), f s) ≤ Real.sqrt 2 := by
    have hmono := setIntegral_mono_on hfar_int hrpow measurableSet_Ioi hf_le_rpow
    have hval := integral_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := (2 : ℝ))
      (by norm_num) (by norm_num)
    have hrhs : -((2 : ℝ) ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) = Real.sqrt 2 := by
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']; rw [Real.sq_sqrt two_pos.le]
    rwa [hval, hrhs] at hmono
  refine ⟨?_, by rw [hsplit]; exact add_le_add hnear_inv hfar_pi,
    by rw [hsplit]; exact add_le_add hnear_one hfar_sqrt2⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]; exact hnear_int.union hfar_int

/-- Global $L^1(0, \infty)$ integrability of `s ↦ |J_1(s)| / √(s^2 + β^2)` for `β > 0`. -/
theorem integrableOn_abs_besselJ_one_div_sqrt {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2)) (Set.Ioi 0) volume :=
  (integral_abs_besselJ_one_div_sqrt_aux hβ).1

/-- Tail integral bound `∫_0^∞ |J_1(s)| / √(s^2 + β^2) ds ≤ 1 / β + √2 * π / √β` for `β > 0`. -/
theorem integral_abs_besselJ_one_div_sqrt_le {β : ℝ} (hβ : 0 < β) :
    ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) ≤
      1 / β + Real.sqrt 2 * Real.pi / Real.sqrt β :=
  (integral_abs_besselJ_one_div_sqrt_aux hβ).2.1

/-- Uniform global tail bound `∫_0^∞ |J_1(s)| / √(s^2 + β^2) ds ≤ 1 + √2` for all `β > 0`. -/
theorem integral_abs_besselJ_one_div_sqrt_le_one_add_sqrt_two {β : ℝ} (hβ : 0 < β) :
    ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) ≤ 1 + Real.sqrt 2 :=
  (integral_abs_besselJ_one_div_sqrt_aux hβ).2.2

/-- Sharp tail bound for `β ≥ 2`:
`∫_0^∞ |J_1(s)| / √(s^2 + β^2) ds ≤ 1 / β + 4 / √β - 2 * √2 / β`. -/
theorem integral_abs_besselJ_one_div_sqrt_sharp_le {β : ℝ} (hβ : 2 ≤ β) :
    ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) ≤
      1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β := by
  have hβ0 : 0 < β := by linarith
  let f : ℝ → ℝ := fun s ↦ |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2)
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := integrableOn_abs_besselJ_one_div_sqrt hβ0
  have h02 : IntegrableOn f (Set.Ioc 0 2) volume :=
    hf_int.mono_set (Set.Ioc_subset_Ioi_self)
  have h2b : IntegrableOn f (Set.Ioc 2 β) volume :=
    hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by norm_num)))
  have hb_inf : IntegrableOn f (Set.Ioi β) volume :=
    hf_int.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have h2_inf : IntegrableOn f (Set.Ioi 2) volume :=
    hf_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit1 : ∫ s in Set.Ioi (0 : ℝ), f s =
      (∫ s in Set.Ioc (0 : ℝ) 2, f s) + (∫ s in Set.Ioi (2 : ℝ), f s) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h02 h2_inf]
  have hsplit2 : ∫ s in Set.Ioi (2 : ℝ), f s =
      (∫ s in Set.Ioc (2 : ℝ) β, f s) + (∫ s in Set.Ioi β, f s) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hβ,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h2b hb_inf]
  have hnear_le : ∫ s in Set.Ioc (0 : ℝ) 2, f s ≤ 1 / β := by
    have hf_cont : Continuous f :=
      (continuous_abs.comp (by simpa using Real.continuous_besselJ_natCast 1)).div (by fun_prop)
        fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc : Continuous (fun s : ℝ ↦ (s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) :=
      (continuous_id.div_const 2).div (by fun_prop) fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd : ∀ s ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + β ^ 2) / 2)
        ((s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) s := fun s _ ↦
      ((((by simpa using (hasDerivAt_pow 2 s).add_const (β ^ 2) :
        HasDerivAt (fun t : ℝ ↦ t ^ 2 + β ^ 2) (2 * s) s).sqrt
        (by positivity : s ^ 2 + β ^ 2 ≠ 0)).div_const 2).congr_deriv (by ring))
    have hval : (∫ s in Set.Ioc (0 : ℝ) 2, (s / 2) / Real.sqrt (s ^ 2 + β ^ 2)) =
        (Real.sqrt (4 + β ^ 2) - β) / 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 2)]
      norm_num [Real.sqrt_sq hβ0.le]; ring
    have hmono := (setIntegral_mono_on h02 (hc.intervalIntegrable 0 2).1 measurableSet_Ioc
      fun s hs ↦ div_le_div_of_nonneg_right (abs_besselJ_one_le_half_mul hs.1)
        (Real.sqrt_nonneg _)).trans_eq hval
    refine hmono.trans ?_; rw [div_le_div_iff₀ two_pos hβ0]
    have hsq : (β * Real.sqrt (4 + β ^ 2)) ^ 2 ≤ (β ^ 2 + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith [mul_nonneg hβ0.le (Real.sqrt_nonneg (4 + β ^ 2))]
  have hmid_le : ∫ s in Set.Ioc (2 : ℝ) β, f s ≤ 2 / Real.sqrt β - 2 * Real.sqrt 2 / β := by
    have hc : ContinuousOn (fun s : ℝ ↦ 1 / (β * Real.sqrt s)) (Set.uIcc 2 β) := by
      refine ContinuousOn.div continuousOn_const (continuousOn_const.mul
        Real.continuous_sqrt.continuousOn) fun s hs ↦ ?_
      rw [Set.uIcc_of_le hβ] at hs
      exact mul_ne_zero hβ0.ne' (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
    have hd : ∀ s ∈ Set.uIcc (2 : ℝ) β, HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t / β)
        (1 / (β * Real.sqrt s)) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hβ] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      refine (((Real.hasDerivAt_sqrt hs0.ne').const_mul 2).div_const β).congr_deriv ?_
      field_simp [hβ0.ne', (Real.sqrt_pos.mpr hs0).ne']
    have hval : ∫ s in Set.Ioc (2 : ℝ) β, 1 / (β * Real.sqrt s) =
        2 / Real.sqrt β - 2 * Real.sqrt 2 / β := by
      rw [← intervalIntegral.integral_of_le hβ,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
      field_simp [hβ0.ne', (Real.sqrt_pos.mpr hβ0).ne']
      rw [mul_sub, Real.mul_self_sqrt hβ0.le]
    have hint_g : IntegrableOn (fun s : ℝ ↦ 1 / (β * Real.sqrt s)) (Set.Ioc 2 β) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hβ]; exact hc.intervalIntegrable
    refine (setIntegral_mono_on h2b hint_g measurableSet_Ioc fun s hs ↦ ?_).trans_eq hval
    have hs2 : 2 ≤ s := hs.1.le
    have hs0 : 0 < s := by linarith
    have hsqrt_le : β ≤ Real.sqrt (s ^ 2 + β ^ 2) :=
      (Real.sqrt_sq hβ0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg s]))
    refine (div_le_div_of_nonneg_right (abs_besselJ_one_le_inv_sqrt hs2)
      (Real.sqrt_nonneg _)).trans ?_
    rw [div_div, mul_comm (Real.sqrt s)]
    exact one_div_le_one_div_of_le (mul_pos hβ0 (Real.sqrt_pos.mpr hs0))
      (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _))
  have hfar_le : ∫ s in Set.Ioi β, f s ≤ 2 / Real.sqrt β := by
    have hrpow : IntegrableOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Set.Ioi β) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hβ0
    have hmono : ∫ s in Set.Ioi β, f s ≤ ∫ s in Set.Ioi β, s ^ (-(3 / 2 : ℝ)) := by
      refine setIntegral_mono_on hb_inf hrpow measurableSet_Ioi fun s hs ↦ ?_
      have hs2 : 2 ≤ s := hβ.trans (Set.mem_Ioi.mp hs).le
      have hs0 : 0 < s := by linarith
      have hsqrt_le : s ≤ Real.sqrt (s ^ 2 + β ^ 2) :=
        (Real.sqrt_sq hs0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg β]))
      refine ((div_le_div_of_nonneg_right (abs_besselJ_one_le_inv_sqrt hs2)
        (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) hs0 hsqrt_le)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hs0.le,
        ← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; norm_num
    have hval := integral_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := β) (by norm_num) hβ0
    have hrhs : -(β ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) = 2 / Real.sqrt β := by
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hβ0.le,
        ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hβ0).ne']
    rwa [hval, hrhs] at hmono
  change ∫ s in Set.Ioi (0 : ℝ), f s ≤ 1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β
  calc ∫ s in Set.Ioi (0 : ℝ), f s
      = (∫ s in Set.Ioc (0 : ℝ) 2, f s) +
          ((∫ s in Set.Ioc (2 : ℝ) β, f s) + (∫ s in Set.Ioi β, f s)) := by
          rw [hsplit1, hsplit2]
    _ ≤ 1 / β + (2 / Real.sqrt β - 2 * Real.sqrt 2 / β + 2 / Real.sqrt β) := by
          gcongr
    _ = 1 / β + 4 / Real.sqrt β - 2 * Real.sqrt 2 / β := by ring

/-! ### Boundedness of the outer Bessel integral (`estimate_integralJ1`) -/

/-- Change-of-variables identity `ν = √((s/β)^2 + 1)` reducing the outer Bessel integral on
`[1, W]` to `[0, β √(W^2 - 1)]`. -/
theorem integral_besselJ_one_sqrt_sub_one_eq {W β : ℝ} (hW : 1 < W) (hβ : 0 < β) :
    ∫ ν in (1 : ℝ)..W, Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1) =
      ∫ s in (0 : ℝ)..(β * Real.sqrt (W ^ 2 - 1)),
        Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2) := by
  let h : ℝ → ℝ := fun ν ↦ Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1)
  let g : ℝ → ℝ := fun s ↦ Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)
  let ψ : ℝ → ℝ := fun s ↦ Real.sqrt ((s / β) ^ 2 + 1)
  let ψ' : ℝ → ℝ := fun s ↦ s / (β * Real.sqrt (s ^ 2 + β ^ 2))
  set u := β * Real.sqrt (W ^ 2 - 1)
  have hu_pos : 0 < u := mul_pos hβ (Real.sqrt_pos.mpr (by nlinarith))
  have hψ_u : ψ u = W := by
    dsimp only [ψ, u]; rw [mul_div_cancel_left₀ _ hβ.ne', Real.sq_sqrt (by nlinarith),
      sub_add_cancel, Real.sqrt_sq (by linarith)]
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (t / β) ^ 2 + 1) (2 * (s / β) * β⁻¹) s := by
      simpa using (((hasDerivAt_id' s).div_const β).pow 2).add_const (1 : ℝ)
    refine (hq.sqrt (by positivity : (s / β) ^ 2 + 1 ≠ 0)).congr_deriv ?_
    have hsq : (s / β) ^ 2 + 1 = (s ^ 2 + β ^ 2) / β ^ 2 := by rw [div_pow]; field_simp [hβ.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hβ.le]; dsimp only [ψ']
    field_simp [hβ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < s ^ 2 + β ^ 2)).ne']
  have hψ'_cont : Continuous ψ' := continuous_id.div (continuous_const.mul (by fun_prop))
    fun s ↦ mul_ne_zero hβ.ne' (Real.sqrt_pos.mpr (by positivity)).ne'
  have hJ1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
  have hh_cont : ContinuousOn h (Set.Ioi 1) :=
    ((hJ1.comp (continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_pow 2).sub continuous_const)))).continuousOn).div
      (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)).continuousOn
      fun ν (hν : 1 < ν) ↦ (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hg_cont : Continuous g :=
    hJ1.div (by fun_prop) fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hh_int : IntegrableOn h (Set.uIcc 1 W) volume := by
    have hh_ioc : IntegrableOn h (Set.Ioc 1 W) volume := by
      refine (integrableOn_const (C := β / 2) (hs := measure_Ioc_lt_top.ne)).mono'
        ((hh_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
      have hrad : 0 < Real.sqrt (ν ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hν.1])
      rw [Real.norm_eq_abs]; dsimp only [h]; rw [abs_div, abs_of_pos hrad]
      exact (div_le_div_of_nonneg_right (abs_besselJ_one_le_half_mul (mul_pos hβ hrad))
        hrad.le).trans_eq (by field_simp [hrad.ne'])
    rw [Set.uIcc_of_le hW.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hW.le).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hW.le).mpr hh_ioc)
  have hsub_eps : ∀ ε ∈ Set.Ioc 0 u, (∫ s in ε..u, g s) = ∫ ν in (ψ ε)..W, h ν := fun ε hε ↦ by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := u) (f := ψ)
      (f' := ψ') (g := h) (fun s _ ↦ hψ_deriv s) hψ'_cont.continuousOn ?_
    · rw [hψ_u] at hsub
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).symm.trans hsub
      rw [uIcc_of_le hε.2] at hs; have hs0 : 0 < s := hε.1.trans_le hs.1
      have hrad : Real.sqrt (ψ s ^ 2 - 1) = s / β := by
        dsimp only [ψ]; rw [Real.sq_sqrt (by positivity), add_sub_cancel_right,
          Real.sqrt_sq (div_nonneg hs0.le hβ.le)]
      dsimp only [Function.comp_apply, h, ψ', g]; rw [hrad, mul_div_cancel₀ _ hβ.ne']
      field_simp [hβ.ne', hs0.ne']
    · refine hh_cont.mono fun ν ⟨s, hs, hν⟩ ↦ ?_
      rw [uIcc_of_le hε.2] at hs; have hs0 : 0 < s := hε.1.trans_le hs.1
      rw [← hν]; exact Set.mem_Ioi.mpr (Real.lt_sqrt_of_sq_lt
        (by linarith [sq_pos_of_pos (div_pos hs0 hβ)]))
  have hmem_gt : Set.Ioc 0 u ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hu_pos
  have htend_lhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..u, g s) (𝓝[>] 0)
      (𝓝 (∫ s in (0 : ℝ)..u, g s)) := by
    have hg_cc : IntegrableOn g (Set.uIcc 0 u) volume := by
      rw [Set.uIcc_of_le hu_pos.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu_pos.le).mp
        (hg_cont.intervalIntegrable 0 u)
    exact (intervalIntegral.continuousOn_primitive_interval_left hg_cc
      0 Set.left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset hmem_gt (by
        rw [Set.uIcc_of_le hu_pos.le]; exact Set.Ioc_subset_Icc_self)))
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ∫ ν in (ψ ε)..W, h ν) (𝓝[>] 0)
      (𝓝 (∫ ν in (1 : ℝ)..W, h ν)) := by
    have hψ_0 : Tendsto ψ (𝓝[>] 0) (𝓝 1) :=
      ((by fun_prop : Continuous ψ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp [ψ])
    refine (intervalIntegral.continuousOn_primitive_interval_left hh_int 1
      Set.left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hψ_0,
        mem_of_superset hmem_gt fun ε hε ↦ ?_⟩)
    rw [Set.uIcc_of_le hW.le]
    refine ⟨Real.one_le_sqrt.mpr (by linarith [sq_nonneg (ε / β)]), ?_⟩
    rw [← hψ_u]; dsimp only [ψ]
    exact Real.sqrt_le_sqrt (by
      have := sq_le_sq' (by linarith [div_nonneg hε.1.le hβ.le, div_nonneg hu_pos.le hβ.le])
        (div_le_div_of_nonneg_right hε.2 hβ.le)
      linarith)
  exact (tendsto_nhds_unique (htend_lhs.congr' (mem_of_superset hmem_gt hsub_eps))
    htend_rhs).symm

/-- Integration-by-parts bound for `β ≥ 1`:
`|∫ ν in 1..W, J_1(β √(ν^2 - 1)) / √(ν^2 - 1) dν| ≤ 2 / β` for `W > 1`, `β ≥ 1`. -/
theorem estimate_integralJ1_of_one_le {W β : ℝ} (hW : 1 < W) (hβ : 1 ≤ β) :
    |∫ ν in (1 : ℝ)..W, Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1)| ≤
      2 / β := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  rw [integral_besselJ_one_sqrt_sub_one_eq hW hβ0]
  set u := β * Real.sqrt (W ^ 2 - 1)
  have hu_pos : 0 < u := mul_pos hβ0 (Real.sqrt_pos.mpr (by nlinarith))
  let v : ℝ → ℝ := fun s ↦ -Real.besselJ 0 s
  let v' : ℝ → ℝ := fun s ↦ Real.besselJ 1 s
  let w : ℝ → ℝ := fun s ↦ (Real.sqrt (s ^ 2 + β ^ 2))⁻¹
  let w' : ℝ → ℝ := fun s ↦ -s / ((s ^ 2 + β ^ 2) * Real.sqrt (s ^ 2 + β ^ 2))
  have hv_deriv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt v (v' s) s := fun s _ ↦ by
    convert (Real.hasDerivAt_besselJ_zero s).neg using 1; dsimp [v']; ring
  have hw_deriv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt w (w' s) s := fun s _ ↦ by
    have hpos : 0 < s ^ 2 + β ^ 2 := by positivity
    have hne : Real.sqrt (s ^ 2 + β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + β ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (β ^ 2)
    refine ((hq.sqrt hpos.ne').inv hne).congr_deriv ?_
    dsimp only [w']; field_simp [hne]; rw [Real.sq_sqrt hpos.le]
  have hv_cont : Continuous v := by simpa [v] using (Real.continuous_besselJ_natCast 0).neg
  have hv'_cont : Continuous v' := by simpa [v'] using Real.continuous_besselJ_natCast 1
  have hw_cont : Continuous w := (by fun_prop : Continuous fun s : ℝ ↦
    Real.sqrt (s ^ 2 + β ^ 2)).inv₀ fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw'_cont : Continuous w' := continuous_id.neg.div (by fun_prop) fun s ↦
    mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hv_deriv hw_deriv
    (hv'_cont.intervalIntegrable 0 u) (hw'_cont.intervalIntegrable 0 u)
  have hadd : ∫ s in (0 : ℝ)..u, (v' s * w s + v s * w' s) =
      (∫ s in (0 : ℝ)..u, v' s * w s) + ∫ s in (0 : ℝ)..u, v s * w' s :=
    intervalIntegral.integral_add ((hv'_cont.mul hw_cont).intervalIntegrable 0 u)
      ((hv_cont.mul hw'_cont).intervalIntegrable 0 u)
  have hsplit : (∫ s in (0 : ℝ)..u, Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)) =
      (v u * w u - v 0 * w 0) - ∫ s in (0 : ℝ)..u, v s * w' s := by
    have heq_l : (∫ s in (0 : ℝ)..u, Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)) =
        ∫ s in (0 : ℝ)..u, v' s * w s :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp only [v', w]; rw [div_eq_mul_inv]
    linarith
  have hw0 : w 0 = 1 / β := by
    dsimp only [w]; rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hβ0.le, one_div]
  have hJ0_bd : ∀ s : ℝ, |Real.besselJ 0 s| ≤ 1 := fun s ↦ by
    simpa using Real.abs_besselJ_natCast_le_one 0 s
  have hbd_end : |v u * w u - v 0 * w 0| ≤ 1 / β + w u := by
    rw [show v 0 = -1 by simp [v, Real.besselJ_zero], hw0, neg_one_mul, sub_neg_eq_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |v u| = |Real.besselJ 0 u| by simp [v],
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (one_div_pos.mpr hβ0)]
    have hle : |Real.besselJ 0 u| * w u ≤ w u :=
      mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg (u ^ 2 + β ^ 2))) (hJ0_bd u)
    linarith
  have hbd_int : |∫ s in (0 : ℝ)..u, v s * w' s| ≤ 1 / β - w u := by
    calc |∫ s in (0 : ℝ)..u, v s * w' s|
        ≤ ∫ s in (0 : ℝ)..u, |v s * w' s| :=
          intervalIntegral.abs_integral_le_integral_abs hu_pos.le
      _ ≤ ∫ s in (0 : ℝ)..u, -w' s := by
          refine intervalIntegral.integral_mono_on hu_pos.le
            ((hv_cont.mul hw'_cont).intervalIntegrable 0 u).abs
            (hw'_cont.neg.intervalIntegrable 0 u) fun s hs ↦ ?_
          have hw'_np : w' s ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity)
          rw [abs_mul, abs_of_nonpos hw'_np, show |v s| = |Real.besselJ 0 s| by simp [v]]
          exact mul_le_of_le_one_left (neg_nonneg.mpr hw'_np) (hJ0_bd s)
      _ = 1 / β - w u := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
            (hw'_cont.intervalIntegrable 0 u), hw0]; ring
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add hbd_end hbd_int).trans_eq (by ring))

/-- **Lemma `estimate_integralJ1`**: for all `W > 1` and `β > 0`,
`|∫ ν in 1..W, J_1(β √(ν^2 - 1)) / √(ν^2 - 1) dν| ≤ (1 - e^{-β})/β + √2 π / √β`. -/
theorem estimate_integralJ1 {W β : ℝ} (hW : 1 < W) (hβ : 0 < β) :
    |∫ ν in (1 : ℝ)..W, Real.besselJ 1 (β * Real.sqrt (ν ^ 2 - 1)) / Real.sqrt (ν ^ 2 - 1)| ≤
      (1 - Real.exp (-β)) / β + Real.sqrt 2 * Real.pi / Real.sqrt β := by
  have hexp_pos : 0 < (1 - Real.exp (-β)) / β :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))) hβ
  have hsqrt2_lb : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_ub : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases le_or_gt 1 β with hβ_ge | hβ_lt
  · have h2_div := estimate_integralJ1_of_one_le hW hβ_ge
    have hsqrt_le : Real.sqrt β ≤ β :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hβ.le)
    have h2_lt : 2 / β ≤ Real.sqrt 2 * Real.pi / Real.sqrt β :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hβ) hsqrt_le).trans
        (by gcongr; nlinarith)
    linarith
  · rw [integral_besselJ_one_sqrt_sub_one_eq hW hβ]
    set u := β * Real.sqrt (W ^ 2 - 1)
    have hu_pos : 0 < u := mul_pos hβ (Real.sqrt_pos.mpr (by nlinarith))
    have hsub_le : |∫ s in (0 : ℝ)..u, Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)| ≤
        1 + Real.sqrt 2 := by
      calc |∫ s in (0 : ℝ)..u, Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)|
          ≤ ∫ s in (0 : ℝ)..u, |Real.besselJ 1 s / Real.sqrt (s ^ 2 + β ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hu_pos.le
        _ = ∫ s in Set.Ioc (0 : ℝ) u, |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) := by
            rw [intervalIntegral.integral_of_le hu_pos.le]
            exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        _ ≤ ∫ s in Set.Ioi (0 : ℝ), |Real.besselJ 1 s| / Real.sqrt (s ^ 2 + β ^ 2) :=
            setIntegral_mono_set (integrableOn_abs_besselJ_one_div_sqrt hβ)
              (.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
              Set.Ioc_subset_Ioi_self.eventuallySubset
        _ ≤ 1 + Real.sqrt 2 := integral_abs_besselJ_one_div_sqrt_le_one_add_sqrt_two hβ
    have hsqrt_lt : Real.sqrt β < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have hpi_cmp : 1 + Real.sqrt 2 ≤ Real.sqrt 2 * Real.pi / Real.sqrt β :=
      (by nlinarith : 1 + Real.sqrt 2 ≤ Real.sqrt 2 * Real.pi).trans
        ((le_div_iff₀ (Real.sqrt_pos.mpr hβ)).mpr
          (mul_le_of_le_one_right (by positivity) hsqrt_lt.le))
    linarith

/-! ### Global analytic Fourier identity and inner Bessel integral for the `sinh` window -/

private lemma bochnerFourier_sinhWindow_eq_besselJReduced_of_lt {β m w : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hw : β < m * |w|) :
    bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w =
      (((m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) * (β / 2) *
        Real.besselJReduced 1 ((m * w) ^ 2 - β ^ 2) : ℝ) : ℂ) := by
  rw [MeasureTheory.bochnerFourier_sinhWindow_eq hβ hm hw]; congr 1
  set t := Real.sqrt ((m * w / β) ^ 2 - 1)
  have ht_sq_pos : 0 < (m * w / β) ^ 2 - 1 := by
    rw [sub_pos, div_pow, one_lt_div (pow_pos hβ 2), ← sq_abs (m * w), abs_mul, abs_of_pos hm]
    nlinarith
  have ht_ne : t ≠ 0 := (Real.sqrt_pos.mpr ht_sq_pos).ne'
  have hb := Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 (β * t)
  simp only [Nat.cast_one, pow_one] at hb
  rw [hb, mul_pow, show t ^ 2 = (m * w / β) ^ 2 - 1 from Real.sq_sqrt ht_sq_pos.le,
    show β ^ 2 * ((m * w / β) ^ 2 - 1) = (m * w) ^ 2 - β ^ 2 by rw [div_pow]; field_simp [hβ.ne']]
  field_simp [ht_ne]

/-- Global analytic Bochner–Fourier transform identity for `Real.sinhWindow β m`, valid for ALL
`w : ℝ` without restriction on `m * |w|` vs. `β`. -/
theorem bochnerFourier_sinhWindow_eq_besselJReduced {β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (w : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w =
      (((m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) * (β / 2) *
        Real.besselJReduced 1 ((m * w) ^ 2 - β ^ 2) : ℝ) : ℂ) := by
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let F : ℂ → ℂ := fun z ↦
    (c : ℂ) * ∫ x : ℝ, Complex.exp (-(x : ℂ) * z * Complex.I) * (Real.sinhWindow β m x : ℂ)
  let pref : ℝ := (m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) * (β / 2)
  let G : ℂ → ℂ := fun z ↦
    (pref : ℂ) * Complex.regularizedHGFun 0 {(2 : ℂ)} (-(((m : ℂ) * z) ^ 2 - (β : ℂ) ^ 2) / 4)
  have hF_real : ∀ t : ℝ, F (t : ℂ) =
      bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) t := fun t ↦ by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
    dsimp only [F, c]; rw [Complex.real_smul]; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; push_cast; ring_nf
  have hG_real : ∀ t : ℝ, G (t : ℂ) =
      (((pref * Real.besselJReduced 1 ((m * t) ^ 2 - β ^ 2)) : ℝ) : ℂ) := fun t ↦ by
    dsimp only [G, pref]
    rw [Real.besselJReduced_def, show ((1 : ℕ) : ℂ) + 1 = (2 : ℂ) by norm_num]
    have him := Complex.regularizedHGFun_zero_singleton_ofReal_im 2 (-((m * t) ^ 2 - β ^ 2) / 4)
    rw [Complex.ofReal_ofNat] at him
    have harg1 : -(((m : ℂ) * (t : ℂ)) ^ 2 - (β : ℂ) ^ 2) / 4 =
        (((-((m * t) ^ 2 - β ^ 2) / 4 : ℝ) : ℂ)) := by push_cast; ring
    have harg2 : -(((m * t) ^ 2 - β ^ 2 : ℝ) : ℂ) / 4 =
        (((-((m * t) ^ 2 - β ^ 2) / 4 : ℝ) : ℂ)) := by push_cast; ring
    rw [harg1, harg2]
    have hre : Complex.regularizedHGFun 0 {(2 : ℂ)}
          (((-((m * t) ^ 2 - β ^ 2) / 4 : ℝ) : ℂ)) =
        (((Complex.regularizedHGFun 0 {(2 : ℂ)}
          (((-((m * t) ^ 2 - β ^ 2) / 4 : ℝ) : ℂ))).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [him, Complex.ofReal_im])
    rw [hre, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hF_diff : Differentiable ℂ F := fun z₀ ↦ by
    let Φ : ℂ → ℝ → ℂ := fun z x ↦
      Complex.exp (-(x : ℂ) * z * Complex.I) * (Real.sinhWindow β m x : ℂ)
    let Φ' : ℂ → ℝ → ℂ := fun z x ↦
      (-(x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * z * Complex.I) *
        (Real.sinhWindow β m x : ℂ)
    let bound : ℝ → ℝ := (Set.Icc (-m) m).indicator fun _ ↦ m * Real.exp (m * (‖z₀‖ + 1))
    have hwin_cont : Continuous (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_sinhWindow β hm)
    have hΦ_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (Φ z) volume :=
      Eventually.of_forall fun z ↦
        ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-(x : ℂ) * z * Complex.I)).mul hwin_cont).aestronglyMeasurable
    have hΦ_int : Integrable (Φ z₀) volume :=
      ((by fun_prop : Continuous (Φ z₀)).integrable_of_hasCompactSupport
        ((Real.hasCompactSupport_sinhWindow β hm.le).comp_left Complex.ofReal_zero).mul_left)
    have hΦ'_meas : AEStronglyMeasurable (Φ' z₀) volume :=
      ((by fun_prop : Continuous fun x : ℝ ↦
        (-(x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * z₀ * Complex.I)).mul
        hwin_cont).aestronglyMeasurable
    have hbound_le : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖Φ' z x‖ ≤ bound x := by
      refine ae_of_all _ fun x z hz ↦ ?_; dsimp only [bound]
      by_cases hx : x ∈ Set.Icc (-m) m
      · rw [Set.indicator_of_mem hx]; have hx_abs : |x| ≤ m := abs_le.mpr hx
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := (norm_le_norm_add_norm_sub' z z₀).trans (by linarith)
        have hre_le : (-(x : ℂ) * z * Complex.I).re ≤ m * (‖z₀‖ + 1) :=
          (Complex.re_le_norm _).trans (by
            simpa [Complex.norm_real] using mul_le_mul hx_abs hz_norm (norm_nonneg z) hm.le)
        have hwin_le : ‖(Real.sinhWindow β m x : ℂ)‖ ≤ 1 := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sinhWindow_le_one hβ hm x
        dsimp only [Φ']
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, Complex.norm_exp]
        have hcexp : |x| * Real.exp (-(x : ℂ) * z * Complex.I).re ≤
            m * Real.exp (m * (‖z₀‖ + 1)) :=
          mul_le_mul hx_abs (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le hm.le
        exact (mul_le_mul_of_nonneg_left hwin_le (by positivity)).trans
          (by rw [mul_one]; exact hcexp)
      · rw [Set.indicator_of_notMem hx]; dsimp only [Φ']
        rw [Real.sinhWindow_eq_zero_of_lt (not_le.mp fun hle ↦ hx (abs_le.mp hle)),
          Complex.ofReal_zero, mul_zero, norm_zero]
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hΦ_deriv : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1,
        HasDerivAt (fun w ↦ Φ w x) (Φ' z x) z := ae_of_all _ fun x z _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ -(x : ℂ) * w * Complex.I) (-(x : ℂ) * Complex.I) z := by
        simpa [mul_comm, mul_assoc] using
          (((hasDerivAt_id' z).const_mul (-(x : ℂ))).mul_const Complex.I)
      refine (hlin.cexp.mul_const (Real.sinhWindow β m x : ℂ)).congr_deriv ?_; dsimp only [Φ']; ring
    dsimp only [F]
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      hΦ_meas hΦ_int hΦ'_meas hbound_le hbound_int hΦ_deriv).2.const_mul (c : ℂ)).differentiableAt
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF_diff.analyticAt z
  have hG_an : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦
    analyticAt_const.mul ((Complex.analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  let z₀ : ℂ := ((β / m + 1 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = G z := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]; intro U hU
    let seq : ℕ → ℂ := fun n ↦ ((β / m + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝 z₀) := by
      have ht : Tendsto (fun n : ℕ ↦ β / m + 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (β / m + 1)) := by
        simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    have hmem : ∀ᶠ n in atTop, seq n ∈ U := htend hU
    obtain ⟨n, hn⟩ := hmem.exists
    have hgt : β / m < β / m + 1 + 1 / ((n : ℝ) + 1) := by
      linarith [(by positivity : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1))]
    have hmw : β < m * |β / m + 1 + 1 / ((n : ℝ) + 1)| := by
      rw [abs_of_pos (lt_trans (div_pos hβ hm) hgt)]; exact (div_lt_iff₀' hm).mp hgt
    have heq : F (seq n) = G (seq n) := by
      dsimp only [seq]; rw [hF_real, hG_real]
      exact bochnerFourier_sinhWindow_eq_besselJReduced_of_lt hβ hm hmw
    have hne : seq n ≠ z₀ := fun heq_z ↦ by
      have hre := congrArg Complex.re heq_z
      dsimp only [seq, z₀] at hre; simp only [Complex.ofReal_re] at hre
      linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    exact ⟨seq n, hn, heq, hne⟩
  have hEq := hF_an.eqOn_of_preconnected_of_frequently_eq hG_an isPreconnected_univ
    (Set.mem_univ z₀) hfreq (Set.mem_univ (w : ℂ))
  rw [hF_real w, hG_real w] at hEq; simpa [pref] using hEq

/-- Inner-branch Bochner–Fourier transform identity for `Real.sinhWindow β m` when
`m * |w| < β`. -/
theorem bochnerFourier_sinhWindow_inner {β m w : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hw : m * |w| < β) :
    bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w =
      (((m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
        (Real.besselI 1 (β * Real.sqrt (1 - (m * w / β) ^ 2)) /
          Real.sqrt (1 - (m * w / β) ^ 2)) : ℝ) : ℂ) := by
  rw [bochnerFourier_sinhWindow_eq_besselJReduced hβ hm w]; congr 1
  have hmw_sq : (m * w) ^ 2 < β ^ 2 := by
    rw [← sq_abs (m * w), abs_mul, abs_of_pos hm]; nlinarith [mul_nonneg hm.le (abs_nonneg w)]
  have h1m_pos : 0 < 1 - (m * w / β) ^ 2 := by rwa [sub_pos, div_pow, div_lt_one (pow_pos hβ 2)]
  set r := β * Real.sqrt (1 - (m * w / β) ^ 2)
  have hr_pos : 0 < r := mul_pos hβ (Real.sqrt_pos.mpr h1m_pos)
  have hr_sq : r ^ 2 / 4 = -((m * w) ^ 2 - β ^ 2) / 4 := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt h1m_pos.le, div_pow]; field_simp [hβ.ne']; ring
  rw [Real.besselJReduced_def, show ((1 : ℕ) : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
    show -((((m * w) ^ 2 - β ^ 2 : ℝ) : ℂ)) / 4 = ((r ^ 2 / 4 : ℝ) : ℂ) by
      rw [hr_sq]; push_cast; ring,
    Real.regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI 2 hr_pos,
    show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, show (2 - 1 : ℝ) = 1 by norm_num,
    inv_div]
  dsimp only [r]; field_simp [hβ.ne', (Real.sqrt_pos.mpr h1m_pos).ne']

private lemma cosh_sub_one_eq_two_mul_sinh_half_sq (β : ℝ) :
    Real.cosh β - 1 = 2 * Real.sinh (β / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (β / 2) * Real.exp (β / 2) = Real.exp β := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(β / 2)) * Real.exp (-(β / 2)) = Real.exp (-β) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (β / 2) * Real.exp (-(β / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq (Real.exp (β / 2) - Real.exp (-(β / 2)))]

/-- Exact inner $I_1$ integral:
`∫ ν in 0..1, I_1(β √(1 - ν^2)) / √(1 - ν^2) dν = (2 / β) * sinh(β / 2)^2` for `β > 0`. -/
theorem integral_besselI_one_div_sqrt_one_sub_sq {β : ℝ} (hβ : 0 < β) :
    ∫ ν in (0 : ℝ)..1,
        Real.besselI 1 (β * Real.sqrt (1 - ν ^ 2)) / Real.sqrt (1 - ν ^ 2) =
      (2 / β) * Real.sinh (β / 2) ^ 2 := by
  let h : ℝ → ℝ := fun ν ↦ Real.besselI 1 (β * Real.sqrt (1 - ν ^ 2)) / Real.sqrt (1 - ν ^ 2)
  have himg : Real.sin '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
    ext ν; constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]), ?_⟩
      simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
    · intro hν
      exact ⟨Real.arcsin ν, ⟨Real.arcsin_pos.mpr hν.1, Real.arcsin_lt_pi_div_two.mpr hν.2⟩,
        Real.sin_arcsin (by linarith [hν.1]) hν.2.le⟩
  have hinj : Set.InjOn Real.sin (Set.Ioo 0 (Real.pi / 2)) := Real.strictMonoOn_sin.injOn.mono
    (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [Real.pi_pos])))
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj h
  rw [himg] at hsub
  have hsub_eq : ∫ ν in (0 : ℝ)..1, h ν =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.besselI 1 (β * Real.cos θ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    dsimp only [h]
    rw [abs_of_pos hcos, smul_eq_mul, show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hcos.le, mul_div_cancel₀ _ hcos.ne']
  rw [hsub_eq]
  let F : ℕ → ℝ → ℝ := fun j θ ↦
    ((β / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ))) * Real.cos θ ^ (2 * j + 1)
  let c : ℕ → ℝ := fun j ↦ (β / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ))
  have hdom : HasSum (fun j : ℕ ↦ ∫ θ in Set.Ioo 0 (Real.pi / 2), F j θ)
      (∫ θ in Set.Ioo 0 (Real.pi / 2), Real.besselI 1 (β * Real.cos θ)) := by
    refine hasSum_integral_of_dominated_convergence (fun j _ ↦ c j)
      (fun j ↦ (by fun_prop : Continuous (F j)).aestronglyMeasurable.restrict)
      (fun j ↦ ?_) (Eventually.of_forall fun _ ↦ by simpa [c] using
        (Real.hasSum_besselI_natCast 1 β).summable)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hcos : 0 ≤ Real.cos θ :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
      dsimp only [F, c]; rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hcos _))]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hcos (Real.cos_le_one θ))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
      simpa [F, mul_div_assoc', mul_pow] using
        (Real.hasSum_besselI_natCast 1 (β * Real.cos θ)).congr_fun fun j ↦ by ring
  have hterm : ∀ j : ℕ, ∫ θ in Set.Ioo 0 (Real.pi / 2), F j θ =
      β ^ (2 * j + 1) / ((2 * j + 2)! : ℝ) := fun j ↦ by
    have hcos_int := Real.integral_cos_pow_odd_mul_sin_rpow j (ν := (0 : ℝ)) (by norm_num)
    simp only [mul_zero, Real.rpow_zero, mul_one, zero_add, add_zero] at hcos_int
    have hgam := Real.Gamma_nat_add_half_eq_factorial (j + 1)
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) + 3 / 2 by push_cast; ring,
      show 2 * (j + 1) = 2 * j + 2 by omega, show (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (2 * j + 2) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring] at hgam
    dsimp only [F]
    rw [integral_const_mul, hcos_int, Real.Gamma_one_half_eq, hgam, div_pow,
      pow_succ (2 : ℝ) (2 * j + 1)]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < (j : ℝ) + 3 / 2)).ne',
      (by positivity : (j ! : ℝ) ≠ 0), (by positivity : ((j + 1)! : ℝ) ≠ 0),
      (by positivity : ((2 * j + 2)! : ℝ) ≠ 0)]
  have hsum_cosh : HasSum (fun j : ℕ ↦ β ^ (2 * j + 1) / ((2 * j + 2)! : ℝ))
      ((2 / β) * Real.sinh (β / 2) ^ 2) := by
    have hcosh := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh β)
    simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at hcosh
    rw [cosh_sub_one_eq_two_mul_sinh_half_sq] at hcosh
    convert (hcosh.mul_left (1 / β)).congr_fun (fun j ↦ ?_) using 1
    · ring
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ β (2 * j + 1),
        show (2 * j + 1) + 1 = 2 * j + 2 by omega]; field_simp [hβ.ne']
  exact (hdom.congr_fun (fun j ↦ (hterm j).symm)).unique hsum_cosh

end Papers.arxiv_2407_16401
