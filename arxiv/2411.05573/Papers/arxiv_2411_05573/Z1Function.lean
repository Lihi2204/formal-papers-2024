module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.HardyZ
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# The Auxiliary Function `Z₁(s)` for Local Extrema of `|ζ(1/2 + it)|`

This module develops the functional-equation factor `χ(s) = Γℝ(1 - s) / Γℝ(s)`, the auxiliary
function `f(s) = -(1 / 2) (χ'/χ)(s)`, and the Conrey–Ghosh function
`Z₁(s) = ζ'(s) - (1 / 2) (χ'/χ)(s) ζ(s)`, whose critical-line zeros match those of `hardyZ'`,
together with its unconditional comparison to `(ξ'/ξ)(s)` and real-differentiability of `hardyZ'`.

The RH-conditional off-line zero confinement and critical-line interlacing theorems (and their
unconditional headlines) live in `Papers.arxiv_2411_05573.Z1CriticalLine`.

## Main declarations

* `Papers.arxiv_2411_05573.chi`, `Papers.arxiv_2411_05573.chi_mul_chi_one_sub`,
  `Papers.arxiv_2411_05573.norm_chi_criticalLine`,
  `Papers.arxiv_2411_05573.riemannZeta_eq_chi_mul_one_sub`,
  `Papers.arxiv_2411_05573.chi_eq_RiemannZeta_chiFactor`,
  `Papers.arxiv_2411_05573.logDeriv_chi_eq_digamma`,
  `Papers.arxiv_2411_05573.exists_norm_logDeriv_chi_sub_neg_log_le`,
  `Papers.arxiv_2411_05573.exists_norm_deriv_logDeriv_chi_le`.
* `Papers.arxiv_2411_05573.fAux`, `Papers.arxiv_2411_05573.exists_norm_fAux_sub_half_log_le`,
  `Papers.arxiv_2411_05573.exists_norm_deriv_fAux_le`.
* `Papers.arxiv_2411_05573.Z1`, `Papers.arxiv_2411_05573.differentiable_hardyZ`,
  `Papers.arxiv_2411_05573.norm_Z1_criticalLine`,
  `Papers.arxiv_2411_05573.deriv_hardyZ_eq_zero_iff`,
  `Papers.arxiv_2411_05573.Z1_functional_eq`,
  `Papers.arxiv_2411_05573.logDeriv_Z1_functional_eq`,
  `Papers.arxiv_2411_05573.logDeriv_Z1_eq`.
* `Papers.arxiv_2411_05573.Z1_div_riemannZeta_sub_logDeriv_xi`,
  `Papers.arxiv_2411_05573.differentiable_deriv_hardyZ`.

## Source correspondence

`main.tex` (Hughes–Lugmayer–Pearce-Crump): `\label{Lemmas}` (`chi`,
`Z1`, `Z1_eq_add_fAux`), `\label{lem:CGLemma}` (1)–(2) (`norm_Z1_criticalLine`,
`deriv_hardyZ_eq_zero_iff`, `Z1_functional_eq`), `\eqref{eq:ChiPrimeOverChi}`,
`\eqref{eq:logderivZ1FE}`, `\eqref{eq:f(s)}`, `\eqref{eq:logderivZ1}`. Off-line zero confinement
and critical-line interlacing (`\label{lem:CGLemma}` (3)–(4) and local extrema) are formalized in
`Papers.arxiv_2411_05573.Z1CriticalLine`.

## Formalization Notes

None.
-/

public section

open Complex ComplexConjugate Filter Metric Real Set Topology
open PaperLib

namespace Papers.arxiv_2411_05573

/-! ### Internal analyticity, symmetry, and geometry helpers -/

private lemma hasDerivAt_conj_of_conj_symm {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (conj s)) (hsym : ∀ z : ℂ, f (conj z) = conj (f z)) :
    HasDerivAt f (conj (deriv f (conj s))) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] s) (𝓝[≠] (conj s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_conj.tendsto s).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with z hz h; exact hz ((starRingEnd ℂ).injective h))
  refine (((Complex.continuous_conj.tendsto (deriv f (conj s))).comp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)).comp hmap).congr fun z ↦ ?_
  simp only [Function.comp_apply, slope_def_field, hsym, ← map_sub, ← map_div₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma Gammaℝ_ne_zero_iff {s : ℂ} : Gammaℝ s ≠ 0 ↔ ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff, not_exists]
private lemma Gammaℝ_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 :=
  Gammaℝ_ne_zero_iff.mpr fun n hn ↦ hs (by rw [hn]; simp)
private lemma analyticAt_Gammaℝ {s : ℂ} (hGs : Gammaℝ s ≠ 0) : AnalyticAt ℂ Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hGs)
  rwa [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun z ↦ inv_inv _] at h
private lemma eventually_Gammaℝ_one_sub_ne_zero {s : ℂ} (hG1s : Gammaℝ (1 - s) ≠ 0) :
    ∀ᶠ z in 𝓝 s, Gammaℝ (1 - z) ≠ 0 :=
  ((analyticAt_Gammaℝ hG1s).comp (analyticAt_const.sub analyticAt_id)).continuousAt.eventually_ne
    hG1s
private lemma analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) s hs1
private lemma half_add_I_ne_one (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h; simp at this
private lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) : Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
private lemma Gammaℝ_one_sub_half_add_I_ne_zero (t : ℝ) :
    Gammaℝ (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
private lemma hasDerivAt_comp_criticalLine {f : ℂ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f ((1 / 2 : ℂ) + (t : ℂ) * I)) :
    HasDerivAt (fun u : ℝ ↦ f ((1 / 2 : ℂ) + (u : ℂ) * I))
      (deriv f ((1 / 2 : ℂ) + (t : ℂ) * I) * I) t := by
  have hline : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) + w * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (1 / 2 : ℂ)
  exact (hf.hasDerivAt.comp (t : ℂ) hline).comp_ofReal
private lemma digamma_conj (s : ℂ) : Complex.digamma (conj s) = conj (Complex.digamma s) := by
  by_cases hs : ∀ m : ℕ, s ≠ -(m : ℂ)
  · have hd := hasDerivAt_conj_of_conj_symm (s := conj s)
      (by simpa using Complex.differentiableAt_Gamma _ hs) Complex.Gamma_conj
    rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hd.deriv, Complex.conj_conj,
      Complex.Gamma_conj, map_div₀]
  · push Not at hs; obtain ⟨m, rfl⟩ := hs
    simp [Complex.digamma_def, logDeriv_apply, Complex.Gamma_neg_nat_eq_zero m]
private lemma deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  by_cases hs1 : s = 1
  · subst hs1
    have hnd : ¬ DifferentiableAt ℂ riemannZeta 1 := fun hd ↦ by
      have h1 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] 1) (𝓝 (1 - 1)) :=
        ((continuousAt_id.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
      exact one_ne_zero (tendsto_nhds_unique riemannZeta_residue_one
        (by simpa using h1.mul (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)))
    simp [deriv_zero_of_not_differentiableAt hnd]
  · simpa using (hasDerivAt_conj_of_conj_symm (s := conj s)
      (by simpa using differentiableAt_riemannZeta hs1) riemannZeta_conj).deriv
private lemma one_sub_cos_one_fifth_pos : 0 < 1 - Real.cos (1 / 5) := by
  have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num : (0 : ℝ) < 1 / 5)
  simp only [Real.cos_zero] at this; linarith
private lemma abs_arg_le_pi_sub_one_fifth {z : ℂ} (hre : -z.re ≤ 4 * |z.im|) (him : z.im ≠ 0) :
    |z.arg| ≤ Real.pi - 1 / 5 := by
  have hz0 : z ≠ 0 := fun h ↦ him (by simp [h]); have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_cases hre0 : 0 ≤ z.re
  · exact (Complex.abs_arg_le_pi_div_two_iff.mpr hre0).trans (by linarith [Real.pi_gt_three])
  · push Not at hre0
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : (-z.re) ^ 2 ≤ (49 / 50 * ‖z‖) ^ 2 := by
      nlinarith [abs_nonneg z.im, sq_abs z.im, sq_nonneg z.re]
    have hle_norm : -z.re ≤ Real.cos (1 / 5) * ‖z‖ :=
      (by nlinarith [sq_nonneg ((-z.re) - 49 / 50 * ‖z‖)] : -z.re ≤ 49 / 50 * ‖z‖).trans <|
        mul_le_mul_of_nonneg_right
          (by linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 5 : ℝ))]) hnorm_pos.le
    have hcos_le : Real.cos (Real.pi - 1 / 5) ≤ Real.cos |z.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hz0, le_div_iff₀ hnorm_pos]; linarith
    by_contra hgt; push Not at hgt
    linarith [Real.strictAntiOn_cos ⟨by linarith [Real.pi_gt_three], by linarith⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hgt]
private lemma norm_digamma_sub_log_le_of_re_bd {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hre : -w.re ≤ 4 * |w.im|) (him : w.im ≠ 0) (hrw : r ≤ ‖w‖) :
    ‖Complex.digamma w - Complex.log w‖ ≤ (1 + 4 / (1 - Real.cos (1 / 5)) ^ 2) / r :=
  (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := 1 / 5) (by norm_num)
    (by linarith [Real.pi_gt_three]) (abs_arg_le_pi_sub_one_fifth hre him)).trans <|
    div_le_div_of_nonneg_left (by have := one_sub_cos_one_fifth_pos; positivity) hr hrw
private lemma norm_log_one_add_ratio_le {a t M : ℝ} (ha : |a| ≤ M) (ht : 1 ≤ t) :
    ‖Complex.log (1 + ((a / t : ℝ) : ℂ) * I)‖ ≤ (M ^ 2 / 2 + M) / t := by
  set y : ℝ := a / t; set w : ℂ := 1 + (y : ℂ) * I; have ht0 : 0 < t := by linarith
  have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
  have hre_bd : |(Complex.log w).re| ≤ y ^ 2 / 2 := by
    have hnorm_sq : ‖w‖ ^ 2 = 1 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg y, norm_nonneg w]))]
    have h2 : 2 * Real.log ‖w‖ = Real.log (1 + y ^ 2) := by rw [← hnorm_sq, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2)]
  have him_bd : |(Complex.log w).im| ≤ |y| := by
    have htan : Real.tan w.arg = y := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw0,
        show w.re = 1 by simp [w], show w.im = y by simp [w]]
      have hnz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0; field_simp
    rw [Complex.log_im, (Real.arctan_eq_of_tan_eq htan
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [w]))))).symm]
    simpa [Real.arctan_zero, Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan) (C := 1)
        (fun x _ ↦ Real.differentiableAt_arctan x) (fun x _ ↦ by
          rw [(Real.hasDerivAt_arctan x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ 1 + x ^ 2) (by positivity))
        (mem_univ 0) (mem_univ y)
  have hdiv1 : y ^ 2 ≤ M ^ 2 / t := by
    have ha2 : a ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg a) (le_trans (abs_nonneg a) ha)).mpr ha
    rw [show y ^ 2 = a ^ 2 / t ^ 2 by dsimp [y]; ring, div_le_div_iff₀ (sq_pos_of_pos ht0) ht0]
    nlinarith [show t ≤ t ^ 2 by nlinarith, sq_nonneg M]
  have hdiv2 : |y| ≤ M / t := by
    dsimp [y]; rw [abs_div, abs_of_pos ht0]; exact div_le_div_of_nonneg_right ha ht0.le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans <| (add_le_add hre_bd him_bd).trans <|
    by linarith [(by ring : M ^ 2 / t / 2 + M / t = (M ^ 2 / 2 + M) / t)]
private lemma abs_re_sub_le_norm {w z : ℂ} {r : ℝ} (h : ‖w - z‖ ≤ r) : |w.re - z.re| ≤ r :=
  (show |w.re - z.re| ≤ ‖w - z‖ by simpa [sub_re] using Complex.abs_re_le_norm (w - z)).trans h
private lemma abs_im_sub_le_norm {w z : ℂ} {r : ℝ} (h : ‖w - z‖ ≤ r) : |w.im - z.im| ≤ r :=
  (show |w.im - z.im| ≤ ‖w - z‖ by simpa [sub_im] using Complex.abs_im_le_norm (w - z)).trans h
private lemma one_sub_criticalLine_div_two (t : ℝ) :
    (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) / 2 = conj (((1 / 2 : ℂ) + (t : ℂ) * I) / 2) := by
  apply Complex.ext; · simp [Complex.conj_ofNat]; norm_num
  · simp [Complex.conj_ofNat]
private lemma add_conj_eq_two_re (z : ℂ) : conj z + z = 2 * (z.re : ℂ) := by
  apply Complex.ext; · simp; ring
  · simp

/-! ### Section 1: The functional-equation factor `χ(s)`, `χ'/χ(s)`, and `f(s)` -/

/-- The canonical functional-equation factor `χ(s) = Γℝ(1 - s) / Γℝ(s)` for the Riemann zeta
function, satisfying `ζ(s) = χ(s) ζ(1 - s)` and `χ(s) χ(1 - s) = 1`. -/
noncomputable def chi (s : ℂ) : ℂ := Gammaℝ (1 - s) / Gammaℝ s

/-- Definitional unfolding of `chi`. -/
theorem chi_def (s : ℂ) : chi s = Gammaℝ (1 - s) / Gammaℝ s := by rfl

/-- `chi s` is nonzero whenever neither `Γℝ(s)` nor `Γℝ(1 - s)` vanishes. -/
theorem chi_ne_zero {s : ℂ} (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) : chi s ≠ 0 :=
  div_ne_zero hG1s hGs

/-- Reciprocity identity `χ(s) χ(1 - s) = 1` away from poles of `Γℝ(s)` and `Γℝ(1 - s)`. -/
theorem chi_mul_chi_one_sub {s : ℂ} (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) :
    chi s * chi (1 - s) = 1 := by
  rw [chi_def, chi_def, sub_sub_cancel]; field_simp [hGs, hG1s]

/-- Conjugation symmetry `χ(conj s) = conj (χ s)`. -/
theorem chi_conj (s : ℂ) : chi (conj s) = conj (chi s) := by
  rw [chi_def, chi_def, map_div₀, ← Complex.Gammaℝ_conj, ← Complex.Gammaℝ_conj]; simp

/-- `χ(1 / 2 + i t)` has unit modulus on the critical line. -/
theorem norm_chi_criticalLine (t : ℝ) : ‖chi ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = 1 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  rw [chi_def, show 1 - s = conj s by apply Complex.ext <;> simp [s]; norm_num,
    Complex.Gammaℝ_conj, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_I_ne_zero t))]

/-- Functional equation `ζ(s) = χ(s) ζ(1 - s)` for `s ≠ 0, 1` and `Γℝ(1 - s) ≠ 0`. -/
theorem riemannZeta_eq_chi_mul_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG : Gammaℝ (1 - s) ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm),
    completedRiemannZeta_one_sub, chi_def, div_mul_div_comm, mul_comm (Gammaℝ (1 - s)),
    mul_div_mul_right _ _ hG]

/-- `chi` is analytic at every point `s` where `Γℝ(1 - s) ≠ 0`. -/
theorem analyticAt_chi {s : ℂ} (hG1s : Gammaℝ (1 - s) ≠ 0) : AnalyticAt ℂ chi s := by
  rw [show chi = fun z : ℂ ↦ Gammaℝ (1 - z) * (Gammaℝ z)⁻¹ from
    funext fun z ↦ by rw [chi_def, div_eq_mul_inv]]
  exact ((analyticAt_Gammaℝ hG1s).comp (analyticAt_const.sub analyticAt_id)).mul
    (Complex.differentiable_Gammaℝ_inv.analyticAt s)

/-- `chi` is complex-differentiable at every point `s` where `Γℝ(1 - s) ≠ 0`. -/
theorem differentiableAt_chi {s : ℂ} (hG1s : Gammaℝ (1 - s) ≠ 0) : DifferentiableAt ℂ chi s :=
  (analyticAt_chi hG1s).differentiableAt

/-- On the half-plane `s.re < 1`, `chi` agrees with `RiemannZeta.chiFactor`. -/
theorem chi_eq_RiemannZeta_chiFactor {s : ℂ} (hs : s.re < 1) :
    chi s = RiemannZeta.chiFactor s := by
  have hAn1 : AnalyticOnNhd ℂ chi {z : ℂ | z.re < 1} := fun z hz ↦
    analyticAt_chi (Complex.Gammaℝ_ne_zero_of_re_pos (by change z.re < 1 at hz; simp; linarith))
  have hAn2 : AnalyticOnNhd ℂ RiemannZeta.chiFactor {z : ℂ | z.re < 1} :=
    RiemannZeta.differentiableOn_chiFactor.analyticOnNhd (isOpen_lt continuous_re continuous_const)
  have heq : chi =ᶠ[𝓝 (-1 : ℂ)] RiemannZeta.chiFactor := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
      (by norm_num : (-1 : ℂ) ∈ {z : ℂ | z.re < 0})] with z hz
    have hz_re : z.re < 0 := hz; have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
    have h1 := riemannZeta_eq_chi_mul_one_sub hz0 (fun h ↦ by simp [h] at hz_re; linarith)
      (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    exact mul_right_cancel₀ (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))
      (h1.symm.trans (RiemannZeta.riemannZeta_eq_chiFactor_mul (by linarith) hz0))
  exact hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2
    (convex_halfSpace_re_lt 1).isPreconnected (by norm_num) heq hs

/-- Explicit digamma representation of `(χ'/χ)(s)` away from poles of `Γℝ(s)` and `Γℝ(1 - s)`. -/
theorem logDeriv_chi_eq_digamma {s : ℂ} (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) :
    logDeriv chi s = (Real.log Real.pi : ℂ) -
      (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) - (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have h1 := (analyticAt_Gammaℝ hGs).differentiableAt
  have h2 := (analyticAt_Gammaℝ hG1s).differentiableAt
  rw [show chi = fun z : ℂ ↦ Gammaℝ (1 - z) / Gammaℝ z from funext chi_def,
    logDeriv_fun_div (f := fun z ↦ Gammaℝ (1 - z)) (g := Gammaℝ) s hG1s hGs
      (h2.comp s ((differentiableAt_const 1).sub differentiableAt_id)) h1,
    show (fun z : ℂ ↦ Gammaℝ (1 - z)) = Gammaℝ ∘ (fun z : ℂ ↦ 1 - z) from rfl,
    logDeriv_comp h2 ((differentiableAt_const 1).sub differentiableAt_id), deriv_const_sub,
    deriv_id'', Complex.logDeriv_Gammaℝ (Gammaℝ_ne_zero_iff.mp hG1s),
    Complex.logDeriv_Gammaℝ (Gammaℝ_ne_zero_iff.mp hGs)]; ring

/-- Functional symmetry `(χ'/χ)(1 - s) = (χ'/χ)(s)`. -/
theorem logDeriv_chi_one_sub (s : ℂ) : logDeriv chi (1 - s) = logDeriv chi s := by
  by_cases hGs : Gammaℝ s = 0; · simp [logDeriv_apply, chi_def, hGs]
  by_cases hG1s : Gammaℝ (1 - s) = 0; · simp [logDeriv_apply, chi_def, hG1s]
  rw [logDeriv_chi_eq_digamma hG1s (by simpa [sub_sub_cancel] using hGs),
    logDeriv_chi_eq_digamma hGs hG1s, sub_sub_cancel]; ring

/-- Conjugation symmetry `(χ'/χ)(conj s) = conj ((χ'/χ)(s))`. -/
theorem logDeriv_chi_conj (s : ℂ) : logDeriv chi (conj s) = conj (logDeriv chi s) := by
  by_cases hGs : Gammaℝ s = 0
  · simp [logDeriv_apply, chi_conj, show chi s = 0 by rw [chi_def, hGs, div_zero]]
  by_cases hG1s : Gammaℝ (1 - s) = 0
  · simp [logDeriv_apply, chi_conj, show chi s = 0 by rw [chi_def, hG1s, zero_div]]
  have hd := hasDerivAt_conj_of_conj_symm (s := conj s)
    (by simpa using differentiableAt_chi hG1s) chi_conj
  rw [logDeriv_apply, logDeriv_apply, hd.deriv, Complex.conj_conj, chi_conj, map_div₀]

/-- `logDeriv chi` is analytic wherever `Γℝ(s) ≠ 0` and `Γℝ(1 - s) ≠ 0`. -/
theorem analyticAt_logDeriv_chi {s : ℂ} (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) :
    AnalyticAt ℂ (logDeriv chi) s :=
  (analyticAt_chi hG1s).deriv.div (analyticAt_chi hG1s) (chi_ne_zero hGs hG1s)
private lemma norm_logDeriv_chi_sub_neg_log_le_of_im_ge {z : ℂ}
    (hre : |z.re| ≤ 3) (him : 1 ≤ z.im) :
    ‖logDeriv chi z + (Real.log (z.im / (2 * Real.pi)) : ℂ)‖ ≤
      (4 * (1 + 4 / (1 - Real.cos (1 / 5)) ^ 2) + 20) / (1 + z.im) := by
  set C₀ : ℝ := 1 + 4 / (1 - Real.cos (1 / 5)) ^ 2
  set σ : ℝ := z.re; set t : ℝ := z.im; have ht0 : 0 < t := by linarith
  have h1σ_abs : |1 - σ| ≤ 4 := by rw [abs_le] at hre ⊢; constructor <;> linarith
  set z₁ : ℂ := z / 2; set z₂ : ℂ := (1 - z) / 2
  have hdig_bd : ∀ w : ℂ, -w.re ≤ 4 * |w.im| → |w.im| = t / 2 →
      ‖Complex.digamma w - Complex.log w‖ ≤ 2 * C₀ / t := fun w hwr hwi ↦
    (norm_digamma_sub_log_le_of_re_bd (r := t / 2) (by linarith) hwr
      (fun h ↦ by simp [h] at hwi; linarith) (hwi ▸ Complex.abs_im_le_norm w)).trans_eq (by ring)
  have hd₁ := hdig_bd z₁ (by simp [z₁, t, abs_of_pos (by linarith : 0 < t / 2)]
                             linarith [(abs_le.mp hre).1])
    (by simp [z₁, t, abs_of_pos (by linarith : 0 < t / 2)])
  have hd₂ : ‖Complex.digamma z₂ - Complex.log z₂‖ ≤ 2 * C₀ / t := by
    have hiz₂ : |z₂.im| = t / 2 := by
      rw [show z₂.im = -(t / 2) by simp [z₂, t]; ring, abs_neg, abs_of_pos (by linarith)]
    exact hdig_bd z₂ (by rw [hiz₂, show z₂.re = (1 - σ) / 2 by simp [z₂, σ]]
                         linarith [(abs_le.mp h1σ_abs).1]) hiz₂
  set w₁ : ℂ := 1 + (((-σ) / t : ℝ) : ℂ) * I; set w₂ : ℂ := 1 + (((1 - σ) / t : ℝ) : ℂ) * I
  have hlog_part : ∀ (u w : ℂ), (u = I ∨ u = -I) → w.re = 1 →
      Complex.log (u * (((t / 2 : ℝ) : ℂ) * w)) =
        Complex.log u + (Real.log (t / 2) : ℂ) + Complex.log w := fun u w hu hwr ↦ by
    have hwn : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hwr] at this
    have ht2 : ((t / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (show 0 < (((t / 2 : ℝ) : ℂ) * w).re by simp [hwr]; linarith)))
    have hmul : Complex.log (u * (((t / 2 : ℝ) : ℂ) * w)) =
        Complex.log u + Complex.log (((t / 2 : ℝ) : ℂ) * w) := by
      rcases hu with rfl | rfl
      · exact Complex.log_mul I_ne_zero (mul_ne_zero ht2 hwn) ⟨by rw [Complex.arg_I]; linarith
          [harg.1, Real.pi_pos], by rw [Complex.arg_I]; linarith [harg.2]⟩
      · exact Complex.log_mul (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero ht2 hwn)
          ⟨by rw [Complex.arg_neg_I]; linarith [harg.1],
           by rw [Complex.arg_neg_I]; linarith [harg.2, Real.pi_pos]⟩
    rw [hmul, mul_comm ((t / 2 : ℝ) : ℂ) w, Complex.log_mul_ofReal (t / 2) (by linarith) w hwn]
    ring
  have hdecomp : logDeriv chi z + (Real.log (t / (2 * Real.pi)) : ℂ) = -(1 / 2 : ℂ) *
      ((Complex.digamma z₁ - Complex.log z₁) + (Complex.digamma z₂ - Complex.log z₂) +
        Complex.log w₁ + Complex.log w₂) := by
    have hz₁_fac : z₁ = I * (((t / 2 : ℝ) : ℂ) * w₁) := by
      apply Complex.ext <;> simp [z₁, w₁, σ, t]; field_simp [show z.im ≠ 0 by linarith]
    have hz₂_fac : z₂ = (-I) * (((t / 2 : ℝ) : ℂ) * w₂) := by
      apply Complex.ext <;> simp [z₂, w₂, σ, t]; · field_simp [show z.im ≠ 0 by linarith]
      · ring
    have hlog_real : (Real.log Real.pi : ℂ) - (Real.log (t / 2) : ℂ) +
        (Real.log (t / (2 * Real.pi)) : ℂ) = 0 := by
      rw [← ofReal_sub, ← ofReal_add, Real.log_div ht0.ne' two_ne_zero,
        Real.log_div ht0.ne' (by positivity), Real.log_mul two_ne_zero Real.pi_pos.ne']
      push_cast; ring
    have hsum : Complex.log z₁ + Complex.log z₂ =
        2 * (Real.log (t / 2) : ℂ) + Complex.log w₁ + Complex.log w₂ := by
      rw [hz₁_fac, hz₂_fac, hlog_part I w₁ (Or.inl rfl) (by simp [w₁]),
        hlog_part (-I) w₂ (Or.inr rfl) (by simp [w₂]), Complex.log_I, Complex.log_neg_I]; ring
    rw [logDeriv_chi_eq_digamma (Gammaℝ_ne_zero_of_im_ne_zero ht0.ne')
      (Gammaℝ_ne_zero_of_im_ne_zero (by simp; linarith))]
    change (Real.log Real.pi : ℂ) - (1 / 2 : ℂ) * Complex.digamma z₂ -
      (1 / 2 : ℂ) * Complex.digamma z₁ + (Real.log (t / (2 * Real.pi)) : ℂ) = _
    linear_combination hlog_real - (1 / 2 : ℂ) * hsum
  have hw₁ := (norm_log_one_add_ratio_le (a := -σ) (M := 3) (by simpa [abs_neg] using hre)
    him).trans (div_le_div_of_nonneg_right (by norm_num : (3 : ℝ) ^ 2 / 2 + 3 ≤ 8) ht0.le)
  have hw₂ := (norm_log_one_add_ratio_le (a := 1 - σ) (M := 4) h1σ_abs him).trans
    (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ^ 2 / 2 + 4 ≤ 12) ht0.le)
  have htri : ‖(Complex.digamma z₁ - Complex.log z₁) + (Complex.digamma z₂ - Complex.log z₂) +
        Complex.log w₁ + Complex.log w₂‖ ≤ (4 * C₀ + 20) / t := by
    linarith only [norm_add_le ((Complex.digamma z₁ - Complex.log z₁) +
        (Complex.digamma z₂ - Complex.log z₂) + Complex.log w₁) (Complex.log w₂),
      norm_add_le ((Complex.digamma z₁ - Complex.log z₁) + (Complex.digamma z₂ - Complex.log z₂))
        (Complex.log w₁),
      norm_add_le (Complex.digamma z₁ - Complex.log z₁) (Complex.digamma z₂ - Complex.log z₂),
      hd₁, hd₂, hw₁, hw₂, (by ring : 2 * C₀ / t + 2 * C₀ / t + 8 / t + 12 / t = (4 * C₀ + 20) / t)]
  rw [hdecomp, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact ((mul_le_mul_of_nonneg_left htri (by norm_num)).trans_eq (by ring)).trans <|
    (mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ ht0 (by linarith)]; linarith :
      1 / t ≤ 2 / (1 + t)) (by positivity : 0 ≤ 2 * C₀ + 10)).trans_eq (by ring)
private lemma exists_norm_logDeriv_chi_sub_neg_log_le_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 3 → 1 ≤ |s.im| →
      ‖logDeriv chi s + (Real.log (|s.im| / (2 * Real.pi)) : ℂ)‖ ≤ C / (1 + |s.im|) := by
  refine ⟨4 * (1 + 4 / (1 - Real.cos (1 / 5)) ^ 2) + 20,
    by have := one_sub_cos_one_fifth_pos; positivity, fun s hre him ↦ ?_⟩
  rcases le_or_gt 0 s.im with hs | hs
  · rw [abs_of_nonneg hs] at him ⊢; exact norm_logDeriv_chi_sub_neg_log_le_of_im_ge hre him
  · have h := norm_logDeriv_chi_sub_neg_log_le_of_im_ge (z := conj s) (by simpa using hre)
      (by rw [Complex.conj_im]; rw [abs_of_neg hs] at him; linarith)
    rw [Complex.conj_im, logDeriv_chi_conj] at h
    rw [abs_of_neg hs, ← Complex.norm_conj]; simpa only [map_add, Complex.conj_ofReal] using h

/-- Stirling asymptotic for `(χ'/χ)(s)` on vertical strips `|Re s| ≤ 2`, `|Im s| ≥ 1`:
`(χ'/χ)(s) = -log(|Im s| / (2π)) + O(1 / (1 + |Im s|))`. -/
theorem exists_norm_logDeriv_chi_sub_neg_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → 1 ≤ |s.im| →
      ‖logDeriv chi s + (Real.log (|s.im| / (2 * Real.pi)) : ℂ)‖ ≤ C / (1 + |s.im|) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_logDeriv_chi_sub_neg_log_le_strip
  exact ⟨C, hC, fun s hre him ↦ hbd s (by linarith) him⟩

/-- Cauchy derivative estimate for `(χ'/χ)'(s)` on vertical strips `|Re s| ≤ 2`, `|Im s| ≥ 2`:
`‖(χ'/χ)'(s)‖ ≤ C / (1 + |Im s|)`. -/
theorem exists_norm_deriv_logDeriv_chi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → 2 ≤ |s.im| →
      ‖deriv (logDeriv chi) s‖ ≤ C / (1 + |s.im|) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_norm_logDeriv_chi_sub_neg_log_le_strip
  refine ⟨4 * C₁ + 8, by positivity, fun s hre him ↦ ?_⟩
  set c : ℂ := (Real.log (|s.im| / (2 * Real.pi)) : ℂ); set g : ℂ → ℂ := fun w ↦ logDeriv chi w + c
  have hdiff : DiffContOnCl ℂ g (ball s (1 / 2)) := DifferentiableOn.diffContOnCl fun w hw ↦ by
    rw [closure_ball s (by norm_num : (1 / 2 : ℝ) ≠ 0), mem_closedBall, dist_eq_norm] at hw
    have hw_im_diff := abs_im_sub_le_norm hw
    have hw_im_ne : w.im ≠ 0 := fun h ↦ by rw [h, zero_sub, abs_neg] at hw_im_diff; linarith
    exact ((analyticAt_logDeriv_chi (Gammaℝ_ne_zero_of_im_ne_zero hw_im_ne)
      (Gammaℝ_ne_zero_of_im_ne_zero (by simp [hw_im_ne]))).differentiableAt.add
      (differentiableAt_const c)).differentiableWithinAt
  have hsphere : ∀ w ∈ sphere s (1 / 2), ‖g w‖ ≤ (2 * C₁ + 4) / (1 + |s.im|) := fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw; have hw_re_diff := abs_re_sub_le_norm hw.le
    have habs_diff : |(|w.im| - |s.im|)| ≤ 1 / 2 :=
      (abs_abs_sub_abs_le_abs_sub w.im s.im).trans (abs_im_sub_le_norm hw.le)
    have hw_im : 1 ≤ |w.im| := by linarith [(abs_le.mp habs_diff).1]
    have h1' : ‖logDeriv chi w + (Real.log (|w.im| / (2 * Real.pi)) : ℂ)‖ ≤
        2 * C₁ / (1 + |s.im|) :=
      (hbd w (by linarith [abs_sub_abs_le_abs_sub w.re s.re]) hw_im).trans (by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hC₁, (abs_le.mp habs_diff).1])
    have hlog_diff : ‖c - (Real.log (|w.im| / (2 * Real.pi)) : ℂ)‖ ≤ 4 / (1 + |s.im|) := by
      dsimp only [c]; rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.log_div (by positivity) (by positivity),
        show |s.im| / (2 * Real.pi) / (|w.im| / (2 * Real.pi)) = |s.im| / |w.im| by
          field_simp [Real.pi_ne_zero]]
      have hlog_abs : |Real.log (|s.im| / |w.im|)| ≤ 1 / |w.im| := by
        rcases le_total |w.im| |s.im| with hle | hle
        · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hle))]
          have hsub : |s.im| / |w.im| - 1 ≤ 1 / |w.im| := by
            rw [div_sub_one (by linarith)]
            exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp habs_diff).1]) (by linarith)
          linarith [Real.log_le_sub_one_of_pos (show 0 < |s.im| / |w.im| by positivity)]
        · rw [show Real.log (|s.im| / |w.im|) = -Real.log (|w.im| / |s.im|) by
              rw [← Real.log_inv, inv_div],
            abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hle))]
          have hsub : |w.im| / |s.im| - 1 ≤ 1 / |w.im| := by
            rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith [(abs_le.mp habs_diff).2]
          linarith [Real.log_le_sub_one_of_pos (show 0 < |w.im| / |s.im| by positivity)]
      exact hlog_abs.trans <| by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith [(abs_le.mp habs_diff).1]
    rw [show g w = (logDeriv chi w + (Real.log (|w.im| / (2 * Real.pi)) : ℂ)) +
        (c - (Real.log (|w.im| / (2 * Real.pi)) : ℂ)) by dsimp [g]; ring]
    exact (norm_add_le _ _).trans ((add_le_add h1' hlog_diff).trans_eq (by ring))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff hsphere
  rw [show deriv g s = deriv (logDeriv chi) s by simp [g]] at hcauchy
  exact hcauchy.trans_eq (by ring)

/-- The auxiliary function `f(s) = -(1 / 2) (χ'/χ)(s)` appearing in `Z₁(s) = ζ'(s) + f(s) ζ(s)`. -/
noncomputable def fAux (s : ℂ) : ℂ := -(1 / 2 : ℂ) * logDeriv chi s

/-- Definitional unfolding of `fAux`. -/
theorem fAux_def (s : ℂ) : fAux s = -(1 / 2 : ℂ) * logDeriv chi s := by rfl

/-- Functional symmetry `f(1 - s) = f(s)`. -/
theorem fAux_one_sub (s : ℂ) : fAux (1 - s) = fAux s := by
  rw [fAux_def, fAux_def, logDeriv_chi_one_sub]

/-- Conjugation symmetry `f(conj s) = conj (f s)`. -/
theorem fAux_conj (s : ℂ) : fAux (conj s) = conj (fAux s) := by
  rw [fAux_def, fAux_def, logDeriv_chi_conj, map_mul, map_neg, map_div₀, map_one, map_ofNat]

/-- `fAux` is analytic wherever `Γℝ(s) ≠ 0` and `Γℝ(1 - s) ≠ 0`. -/
theorem analyticAt_fAux {s : ℂ} (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) :
    AnalyticAt ℂ fAux s := analyticAt_const.mul (analyticAt_logDeriv_chi hGs hG1s)

/-- Asymptotic estimate `f(s) = (1 / 2) log(|Im s| / (2π)) + O(1 / (1 + |Im s|))` on `|Re s| ≤ 2`,
`|Im s| ≥ 1`. -/
theorem exists_norm_fAux_sub_half_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → 1 ≤ |s.im| →
      ‖fAux s - (((1 / 2 : ℝ) * Real.log (|s.im| / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤
        C / (1 + |s.im|) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_logDeriv_chi_sub_neg_log_le
  refine ⟨C / 2, half_pos hC, fun s hre him ↦ ?_⟩
  rw [show fAux s - (((1 / 2 : ℝ) * Real.log (|s.im| / (2 * Real.pi)) : ℝ) : ℂ) =
      -(1 / 2 : ℂ) * (logDeriv chi s + (Real.log (|s.im| / (2 * Real.pi)) : ℂ)) by
    rw [fAux_def]; push_cast; ring, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (hbd s hre him) (by norm_num)).trans_eq (by ring)

/-- Derivative bound `‖f'(s)‖ ≤ C / (1 + |Im s|)` on `|Re s| ≤ 2`, `|Im s| ≥ 2`. -/
theorem exists_norm_deriv_fAux_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, |s.re| ≤ 2 → 2 ≤ |s.im| →
      ‖deriv fAux s‖ ≤ C / (1 + |s.im|) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_deriv_logDeriv_chi_le
  refine ⟨C / 2, half_pos hC, fun s hre him ↦ ?_⟩
  rw [show fAux = fun z : ℂ ↦ -(1 / 2 : ℂ) * logDeriv chi z from funext fAux_def,
    deriv_const_mul_field, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (hbd s hre him) (by norm_num)).trans_eq (by ring)

/-! ### Section 2: Definition and exact properties of `Z₁(s)` -/

/-- The Conrey–Ghosh function `Z₁(s) = ζ'(s) - (1 / 2) (χ'/χ)(s) ζ(s)`. -/
noncomputable def Z1 (s : ℂ) : ℂ :=
  deriv riemannZeta s - (1 / 2 : ℂ) * logDeriv chi s * riemannZeta s

/-- Definitional unfolding of `Z1`. -/
theorem Z1_def (s : ℂ) :
    Z1 s = deriv riemannZeta s - (1 / 2 : ℂ) * logDeriv chi s * riemannZeta s := by rfl

/-- Equivalent form `Z₁(s) = ζ'(s) + f(s) ζ(s)`. -/
theorem Z1_eq_add_fAux (s : ℂ) : Z1 s = deriv riemannZeta s + fAux s * riemannZeta s := by
  rw [Z1_def, fAux_def]; ring

/-- Conjugation symmetry `Z₁(conj s) = conj (Z₁ s)`. -/
theorem Z1_conj (s : ℂ) : Z1 (conj s) = conj (Z1 s) := by
  rw [Z1_eq_add_fAux, Z1_eq_add_fAux, deriv_riemannZeta_conj, fAux_conj, riemannZeta_conj]; simp

/-- `Z₁` is analytic away from `s = 1` and the poles of `Γℝ(s)` and `Γℝ(1 - s)`. -/
theorem analyticAt_Z1 {s : ℂ} (hs1 : s ≠ 1) (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) :
    AnalyticAt ℂ Z1 s := by
  rw [show Z1 = fun z : ℂ ↦ deriv riemannZeta z + fAux z * riemannZeta z from funext Z1_eq_add_fAux]
  exact (analyticAt_riemannZeta hs1).deriv.add
    ((analyticAt_fAux hGs hG1s).mul (analyticAt_riemannZeta hs1))

/-- `Z₁` is complex-differentiable away from `s = 1` and the poles of `Γℝ(s)` and `Γℝ(1 - s)`. -/
theorem differentiableAt_Z1 {s : ℂ} (hs1 : s ≠ 1) (hGs : Gammaℝ s ≠ 0)
    (hG1s : Gammaℝ (1 - s) ≠ 0) : DifferentiableAt ℂ Z1 s :=
  (analyticAt_Z1 hs1 hGs hG1s).differentiableAt

/-- On the critical line, `f(1 / 2 + i t)` equals `θ'(t)`. -/
theorem fAux_criticalLine (t : ℝ) :
    fAux ((1 / 2 : ℂ) + (t : ℂ) * I) = ((deriv RiemannSiegel.theta t : ℝ) : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hslit : (1 / 4 : ℂ) + (t / 2 : ℂ) * I ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  have hlg : HasDerivAt TauCeti.logGamma (Complex.digamma ((1 / 4 : ℂ) + (t / 2 : ℂ) * I))
      ((1 / 4 : ℂ) + (t / 2 : ℂ) * I) := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  have hline : HasDerivAt (fun w : ℂ ↦ (1 / 4 : ℂ) + (w / 2) * I) (I / 2) (t : ℂ) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (((hasDerivAt_id' (t : ℂ)).div_const 2).mul_const I).const_add (1 / 4 : ℂ)
  have hθ_deriv : HasDerivAt RiemannSiegel.theta ((Complex.digamma ((1 / 4 : ℂ) + (t / 2 : ℂ) * I) *
      (I / 2)).im - Real.log Real.pi / 2) t := by
    rw [show RiemannSiegel.theta = fun u : ℝ ↦ (TauCeti.logGamma ((1 / 4 : ℂ) +
        ((u : ℂ) / 2) * I)).im - u / 2 * Real.log Real.pi from funext RiemannSiegel.theta_def]
    have hsub : HasDerivAt (fun u : ℝ ↦ u / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id' t).div_const 2).mul_const (Real.log Real.pi)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((hlg.comp (t : ℂ) hline).comp_ofReal)).fun_sub hsub
  have him_eval : (Complex.digamma ((1 / 4 : ℂ) + (t / 2 : ℂ) * I) * (I / 2)).im =
      (Complex.digamma (s / 2)).re / 2 := by
    rw [show (1 / 4 : ℂ) + (t / 2 : ℂ) * I = s / 2 by simp [s]; ring, mul_im, div_ofNat_re,
      div_ofNat_im, I_re, I_im]; ring
  rw [hθ_deriv.deriv, him_eval, fAux_def, logDeriv_chi_eq_digamma (Gammaℝ_half_add_I_ne_zero t)
    (Gammaℝ_one_sub_half_add_I_ne_zero t), one_sub_criticalLine_div_two t, digamma_conj]
  push_cast; linear_combination (1 / 4 : ℂ) * add_conj_eq_two_re (Complex.digamma (s / 2))
private lemma hasDerivAt_ofReal_hardyZ (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (hardyZ u : ℂ))
      (I * Complex.exp (I * (RiemannSiegel.theta t : ℂ)) * Z1 ((1 / 2 : ℂ) + (t : ℂ) * I)) t := by
  have hprod := ((((RiemannSiegel.differentiable_theta t).hasDerivAt.ofReal_comp).const_mul
    I).cexp).fun_mul (hasDerivAt_comp_criticalLine
      (differentiableAt_riemannZeta (half_add_I_ne_one t)))
  rw [show (fun u : ℝ ↦ Complex.exp (I * (RiemannSiegel.theta u : ℂ)) *
      riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * I)) = fun u : ℝ ↦ (hardyZ u : ℂ) from
    funext RiemannSiegel.exp_I_theta_mul_riemannZeta] at hprod
  refine hprod.congr_deriv ?_; rw [Z1_eq_add_fAux, fAux_criticalLine]; ring

/-- Hardy's `Z`-function is everywhere real-differentiable. -/
theorem differentiable_hardyZ : Differentiable ℝ hardyZ := fun t ↦ by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ofReal_hardyZ t)
  rw [show (⇑Complex.reCLM ∘ fun u : ℝ ↦ (hardyZ u : ℂ)) = hardyZ from funext fun _ ↦ rfl] at hre
  exact hre.differentiableAt

/-- Complex derivative of `hardyZ` along the critical line: `(Z'(t) : ℂ) = i e^{i θ(t)} Z₁(s)`. -/
theorem ofReal_deriv_hardyZ (t : ℝ) : ((deriv hardyZ t : ℝ) : ℂ) =
    I * Complex.exp (I * (RiemannSiegel.theta t : ℂ)) * Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) :=
  ((differentiable_hardyZ t).hasDerivAt.ofReal_comp).unique (hasDerivAt_ofReal_hardyZ t)

/-- On the critical line, `‖Z₁(1 / 2 + i t)‖ = |Z'(t)|`. -/
theorem norm_Z1_criticalLine (t : ℝ) : ‖Z1 ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = |deriv hardyZ t| := by
  have h := congrArg norm (ofReal_deriv_hardyZ t)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_exp] at h; simpa using h.symm

/-- On the critical line, `Z'(t) = 0` if and only if `Z₁(1 / 2 + i t) = 0`. -/
theorem deriv_hardyZ_eq_zero_iff (t : ℝ) :
    deriv hardyZ t = 0 ↔ Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
  rw [← abs_eq_zero, ← norm_Z1_criticalLine, norm_eq_zero]

/-- Functional equation `Z₁(s) = -χ(s) Z₁(1 - s)` away from `0, 1` and `Γℝ` poles. -/
theorem Z1_functional_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) : Z1 s = -chi s * Z1 (1 - s) := by
  have hfe_nhds : riemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦ chi z * riemannZeta (1 - z) := by
    filter_upwards [continuousAt_id.eventually_ne hs0, continuousAt_id.eventually_ne hs1,
      eventually_Gammaℝ_one_sub_ne_zero hG1s] with z hz0 hz1 hzG
    exact riemannZeta_eq_chi_mul_one_sub hz0 hz1 hzG
  have hderiv : deriv riemannZeta s =
      deriv chi s * riemannZeta (1 - s) - chi s * deriv riemannZeta (1 - s) := by
    rw [hfe_nhds.deriv_eq]
    have hcomp : HasDerivAt (fun z : ℂ ↦ riemannZeta (1 - z))
        (deriv riemannZeta (1 - s) * (-1)) s :=
      (differentiableAt_riemannZeta (fun h ↦ hs0 (by linear_combination -h))).hasDerivAt.comp s
        (by simpa using (hasDerivAt_id' s).const_sub (1 : ℂ))
    rw [((differentiableAt_chi hG1s).hasDerivAt.fun_mul hcomp).deriv]; ring
  rw [Z1_def, Z1_def, hderiv, riemannZeta_eq_chi_mul_one_sub hs0 hs1 hG1s,
    logDeriv_chi_one_sub, logDeriv_apply]; field_simp [chi_ne_zero hGs hG1s]; ring

/-- Functional equation `(Z₁'/Z₁)(s) = (χ'/χ)(s) - (Z₁'/Z₁)(1 - s)` for the log-derivative. -/
theorem logDeriv_Z1_functional_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0) (hZ1 : Z1 (1 - s) ≠ 0) :
    logDeriv Z1 s = logDeriv chi s - logDeriv Z1 (1 - s) := by
  have hfe_nhds : Z1 =ᶠ[𝓝 s] fun z : ℂ ↦ -chi z * Z1 (1 - z) := by
    filter_upwards [continuousAt_id.eventually_ne hs0, continuousAt_id.eventually_ne hs1,
      (analyticAt_Gammaℝ hGs).continuousAt.eventually_ne hGs,
      eventually_Gammaℝ_one_sub_ne_zero hG1s] with z hz0 hz1 hzG hzG1
    exact Z1_functional_eq hz0 hz1 hzG hzG1
  have hZ1_diff : DifferentiableAt ℂ Z1 (1 - s) :=
    differentiableAt_Z1 (fun h ↦ hs0 (by linear_combination -h)) hG1s
      (by simpa [sub_sub_cancel] using hGs)
  rw [logDeriv_apply, hfe_nhds.deriv_eq, hfe_nhds.self_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun z ↦ -chi z) (g := fun z ↦ Z1 (1 - z)) s
      (neg_ne_zero.mpr (chi_ne_zero hGs hG1s)) hZ1 (differentiableAt_chi hG1s).neg
      (hZ1_diff.comp s ((differentiableAt_const 1).sub differentiableAt_id)),
    logDeriv_neg, show (fun z : ℂ ↦ Z1 (1 - z)) = Z1 ∘ (fun z : ℂ ↦ 1 - z) from rfl,
    logDeriv_comp hZ1_diff ((differentiableAt_const 1).sub differentiableAt_id),
    deriv_const_sub, deriv_id'']; ring

/-- Expansion of `(Z₁'/Z₁)(s)` in terms of `ζ`, `ζ'`, `ζ''`, `f`, and `f'`. -/
theorem logDeriv_Z1_eq {s : ℂ} (hs1 : s ≠ 1) (hGs : Gammaℝ s ≠ 0) (hG1s : Gammaℝ (1 - s) ≠ 0)
    (hζ : riemannZeta s ≠ 0) (hZ1 : Z1 s ≠ 0) :
    logDeriv Z1 s = (deriv (deriv riemannZeta) s + fAux s * deriv riemannZeta s) /
        (deriv riemannZeta s + fAux s * riemannZeta s) +
      deriv fAux s / (logDeriv riemannZeta s + fAux s) := by
  have hζ_an := analyticAt_riemannZeta hs1
  have hd : HasDerivAt Z1 (deriv (deriv riemannZeta) s +
      (deriv fAux s * riemannZeta s + fAux s * deriv riemannZeta s)) s := by
    rw [show Z1 = fun z : ℂ ↦ deriv riemannZeta z + fAux z * riemannZeta z from
      funext Z1_eq_add_fAux]
    exact hζ_an.deriv.differentiableAt.hasDerivAt.fun_add
      ((analyticAt_fAux hGs hG1s).differentiableAt.hasDerivAt.fun_mul
        hζ_an.differentiableAt.hasDerivAt)
  have hden : deriv riemannZeta s + fAux s * riemannZeta s ≠ 0 := by rwa [← Z1_eq_add_fAux]
  have hld_den : logDeriv riemannZeta s + fAux s ≠ 0 := fun h ↦ hden <| by
    rw [logDeriv_apply] at h
    simpa [add_mul, div_mul_cancel₀ _ hζ] using congrArg (· * riemannZeta s) h
  rw [logDeriv_apply, hd.deriv, Z1_eq_add_fAux, logDeriv_apply]; field_simp [hζ, hden, hld_den]
  ring

/-! ### Comparison with `(ξ'/ξ)(s)` and real-differentiability of `hardyZ'` -/

/-- Comparison identity between `Z₁(s) / ζ(s)` and the logarithmic derivative `(ξ'/ξ)(s)` of the
entire zeta completion `ξ`. -/
theorem Z1_div_riemannZeta_sub_logDeriv_xi {s : ℂ} (hGs : Gammaℝ s ≠ 0)
    (hG1s : Gammaℝ (1 - s) ≠ 0) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    Z1 s / riemannZeta s - logDeriv TauCeti.LFunctions.zetaEntireCompletion s = -s⁻¹ - (s - 1)⁻¹ +
      (1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2)) := by
  have hnp : ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := Gammaℝ_ne_zero_iff.mp hGs
  have hs0 : s ≠ 0 := by simpa using hnp 0
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
    rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta hnp hs1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hGs) hζ
  have hxi_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s = s⁻¹ + (s - 1)⁻¹ -
      (Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2 + logDeriv riemannZeta s := by
    linear_combination Complex.logDeriv_zetaEntireCompletion_eq_half_tsum hξ +
      Complex.neg_logDeriv_riemannZeta_eq_hadamard hnp hs1 hζ
  rw [show Z1 s / riemannZeta s = logDeriv riemannZeta s - (1 / 2 : ℂ) * logDeriv chi s by
    rw [Z1_def, sub_div, mul_div_cancel_right₀ _ hζ, ← logDeriv_apply],
    logDeriv_chi_eq_digamma hGs hG1s, hxi_eq]; ring

private lemma hasDerivAt_ofReal_deriv_hardyZ (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((deriv hardyZ u : ℝ) : ℂ))
      (I * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          (I * ((deriv RiemannSiegel.theta t : ℝ) : ℂ))) * Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) +
        I * Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          (deriv Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) * I)) t := by
  have hθ_d := ((RiemannSiegel.differentiable_theta t).hasDerivAt.ofReal_comp.const_mul I).cexp
  have hZ1_d := hasDerivAt_comp_criticalLine (differentiableAt_Z1 (half_add_I_ne_one t)
    (Gammaℝ_half_add_I_ne_zero t) (Gammaℝ_one_sub_half_add_I_ne_zero t))
  have hprod := (hθ_d.const_mul I).fun_mul hZ1_d
  rwa [show (fun u : ℝ ↦ I * Complex.exp (I * (RiemannSiegel.theta u : ℂ)) *
      Z1 ((1 / 2 : ℂ) + (u : ℂ) * I)) = fun u : ℝ ↦ ((deriv hardyZ u : ℝ) : ℂ) from
    funext fun u ↦ (ofReal_deriv_hardyZ u).symm] at hprod

/-- The derivative `hardyZ'` of Hardy's `Z`-function is everywhere real-differentiable. -/
theorem differentiable_deriv_hardyZ : Differentiable ℝ (deriv hardyZ) := fun t ↦ by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ofReal_deriv_hardyZ t)
  rw [show (⇑Complex.reCLM ∘ fun u : ℝ ↦ ((deriv hardyZ u : ℝ) : ℂ)) = deriv hardyZ from
    funext fun _ ↦ rfl] at hre
  exact hre.differentiableAt

end Papers.arxiv_2411_05573
