module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.NarayanaCombinatorics
public import Papers.arxiv_2405_08133.VSaddleIntegral

import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Papers.arxiv_2405_08133.CatalanGF
import Papers.arxiv_2405_08133.StirlingAsymptotics

/-!
# Local Expansion and Bivariate Asymptotics for Powers of the Narayana Logarithm

Local square-root expansion near `(p(ℓ), q(ℓ))` and bivariate coefficient asymptotics for
`(log N(z, t))^r` in Example `eg:Narayana` (`arXiv:2405.08133`), proved under standard Lean
axioms.

## Main declarations

- `narayana_log_pow_local_expansion`: local expansion of `(log N(z, t))^r` near
  `(narayanaCritP ell, narayanaCritQ ell)` within the closed critical polydisc with `O(‖u - u₀‖)`
  remainder.
- `bivarCoeff_log_narayanaGF_pow_isEquivalent`: uniform ray asymptotic for
  `[z^{n_k} t^{s_k}] (log N(z, t))^r` whenever `n_k → ∞` and `|n_k - ℓ s_k| ≤ B`.
- `bivarCoeff_log_narayanaGF_pow_ray_isEquivalent`: exact specialization along `(m k, k)` for
  integers `m > 1`.

## Source correspondence

- Example `eg:Narayana` (`FPSAC-Logarithmic-arXiv.tex`, L212–221):
  `narayana_log_pow_local_expansion`, `bivarCoeff_log_narayanaGF_pow_isEquivalent`,
  `bivarCoeff_log_narayanaGF_pow_ray_isEquivalent`.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter MeasureTheory Metric Set Topology
open scoped Asymptotics Nat

/-! ### 1. Algebraic Helpers and Local Expansion Near `(p(ℓ), q(ℓ))` -/

private noncomputable def narB (z t : ℂ) : ℂ := 1 + z - t * z
private noncomputable def narSqrtT (t : ℂ) : ℂ := t ^ (1 / 2 : ℂ)
private noncomputable def narRho (t : ℂ) : ℂ := ((1 + narSqrtT t) ^ 2)⁻¹
private noncomputable def narQ (z t : ℂ) : ℂ := 1 - (1 - narSqrtT t) ^ 2 * z
private noncomputable def narSQ (z t : ℂ) : ℂ := (narQ z t) ^ (1 / 2 : ℂ)
private noncomputable def narC (r : ℕ) (t : ℂ) : ℂ :=
  -(r : ℂ) * (Complex.log (1 + narSqrtT t)) ^ (r - 1) * t ^ (1 / 4 : ℂ)
private noncomputable def narLogPow (r : ℕ) (z t : ℂ) : ℂ := (Complex.log (narayanaGF z t)) ^ r
private noncomputable def narD (r : ℕ) (z t : ℂ) : ℂ :=
  narLogPow r z t - narC r t * (1 - z / narRho t) ^ (1 / 2 : ℂ)
private noncomputable def narPsi (r : ℕ) (w t : ℂ) : ℂ :=
  (Complex.log (2 / (narB (narRho t * (1 - w ^ 2)) t +
    narSQ (narRho t * (1 - w ^ 2)) t * w))) ^ r - narC r t * w

private lemma narP_pos {ell : ℝ} (hell : 1 < ell) : 0 < narayanaCritP ell := by
  rw [narayanaCritP_apply]; exact sq_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hell))
private lemma narQ_pos {ell : ℝ} (hell : 1 < ell) : 0 < narayanaCritQ ell := by
  rw [narayanaCritQ_apply]; exact div_pos one_pos (sq_pos_of_pos (by linarith))
private lemma ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) : a ≠ 0 :=
  fun h ↦ by rw [h, zero_re] at ha; exact ha.false
private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
private lemma norm_ofReal_mul_exp_I {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    ‖(q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = q := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hq, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma norm_exp_neg_nat_I (s : ℕ) (θ : ℝ) :
    ‖Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -(s : ℂ) * Complex.I * (θ : ℂ) = ((-(s : ℝ) * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma exp_I_mul_add_two_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  push_cast; rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
    2 * (Real.pi : ℂ) * Complex.I by ring, exp_two_pi_mul_I, mul_one]
private lemma cos_eq_one_sub_two_sin_sq (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
  linarith [Real.sin_sq_add_cos_sq (x / 2)]
private lemma dist_ofReal_mul_exp_I {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    dist ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (q : ℂ) = 2 * q * |Real.sin (θ / 2)| := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero,
        mul_comm Complex.I, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        cos_eq_one_sub_two_sin_sq θ, mul_pow, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2),
        cos_eq_one_sub_two_sin_sq θ]
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * |Real.sin (θ / 2)|)]
      using congrArg Real.sqrt hsq
  rw [dist_eq_norm, show (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ) =
    (q : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) by ring, norm_mul, norm_real,
    Real.norm_of_nonneg hq, h1]; ring
private lemma exists_thickening_analyticAt {f : ℂ × ℂ → ℂ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hf : ∀ u ∈ K, AnalyticAt ℂ f u) : ∃ η > 0, ∀ u ∈ thickening η K, AnalyticAt ℂ f u :=
  hK.exists_thickening_subset_open (t := {u | AnalyticAt ℂ f u})
    (isOpen_iff_mem_nhds.mpr fun _ h ↦ h.eventually_analyticAt) hf
private lemma one_sub_div_re_pos {z ρ : ℂ} (hz : ‖z‖ < ‖ρ‖) : 0 < (1 - z / ρ).re := by
  have hlt : ‖z / ρ‖ < 1 := by rwa [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) hz)]
  have := re_le_norm (z / ρ); simp only [sub_re, one_re]; linarith
private lemma cauchy_iteratedDeriv_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (n : ℕ)
    (hdiff : DifferentiableOn ℂ f (closedBall c R)) (hbd : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ (n ! : ℝ) * M / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := M) n hR
    ⟨hdiff.mono ball_subset_closedBall, hdiff.continuousOn.mono closure_ball_subset_closedBall⟩ hbd
private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [cpow_def_of_ne_zero hz, sq, ← Complex.exp_add,
    show Complex.log z * (1 / 2 : ℂ) + Complex.log z * (1 / 2 : ℂ) = Complex.log z by ring,
    Complex.exp_log hz]
private lemma cpow_quarter_sq (z : ℂ) : (z ^ (1 / 4 : ℂ)) ^ 2 = z ^ (1 / 2 : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]; congr 1; ring
private lemma cpow_half_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a ^ (1 / 2 : ℂ)).re := by
  have := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  rw [cpow_def_of_ne_zero (ne_zero_of_re_pos ha), exp_re,
    show (Complex.log a * (1 / 2 : ℂ)).im = a.arg / 2 by simp [mul_im, log_im]; ring]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
private lemma cpow_half_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (a * b) ^ (1 / 2 : ℂ) = a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) := by
  have ha0 := ne_zero_of_re_pos ha; have hb0 := ne_zero_of_re_pos hb
  have := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  rw [cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero hb0,
    show Complex.log (a * b) = Complex.log a + Complex.log b by
      rw [← show Complex.exp (Complex.log a + Complex.log b) = a * b by
        rw [Complex.exp_add, Complex.exp_log ha0, Complex.exp_log hb0], Complex.log_exp] <;>
        simp only [add_im, log_im] <;> linarith, add_mul, Complex.exp_add]
private lemma cpow_half_sq_eq {w : ℂ} (hw : 0 < w.re) : (w ^ 2) ^ (1 / 2 : ℂ) = w := by
  rw [sq, cpow_half_mul_of_re_pos hw hw, ← sq, cpow_half_sq]
private lemma narayanaRadicand_eq_factor (z t : ℂ) :
    narayanaRadicand z t = (1 - z / narRho t) * narQ z t := by
  set s := narSqrtT t; have hs : s ^ 2 = t := cpow_half_sq t
  simp only [narayanaRadicand_apply, narRho, narQ, div_inv_eq_mul]
  change (1 + z - t * z) ^ 2 - 4 * z = (1 - z * (1 + s) ^ 2) * (1 - (1 - s) ^ 2 * z)
  rw [← hs]; ring
private lemma narSqrtT_crit {ell : ℝ} (hell : 1 < ell) :
    narSqrtT (narayanaCritQ ell : ℂ) = (((1 / (ell - 1) : ℝ) : ℂ)) := by
  have : 0 < ell - 1 := by linarith
  rw [narSqrtT, show (narayanaCritQ ell : ℂ) = (((1 / (ell - 1) : ℝ) : ℂ)) ^ 2 by
    rw [narayanaCritQ_apply]; push_cast; rw [one_div, one_div, inv_pow]]
  exact cpow_half_sq_eq (by rw [ofReal_re]; positivity)
private lemma one_add_narSqrtT_crit {ell : ℝ} (hell : 1 < ell) :
    1 + narSqrtT (narayanaCritQ ell : ℂ) = ((ell / (ell - 1) : ℝ) : ℂ) := by
  rw [narSqrtT_crit hell]; push_cast
  field_simp [(by exact_mod_cast (by linarith : ell - 1 ≠ 0) : (ell : ℂ) - 1 ≠ 0)]; ring
private lemma narQ_quarter_crit {ell : ℝ} (hell : 1 < ell) :
    (narayanaCritQ ell : ℂ) ^ (1 / 4 : ℂ) = (((1 / Real.sqrt (ell - 1) : ℝ) : ℂ)) := by
  have h1 : 0 < ell - 1 := by linarith
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (narQ_pos hell).le,
    narayanaCritQ_apply, one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul h1.le, show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, one_div]
private lemma narRho_crit {ell : ℝ} (hell : 1 < ell) :
    narRho (narayanaCritQ ell : ℂ) = (narayanaCritP ell : ℂ) := by
  rw [narRho, narSqrtT_crit hell, narayanaCritP_apply]; push_cast
  field_simp [(by exact_mod_cast (by linarith : ell ≠ 0) : (ell : ℂ) ≠ 0),
    (by exact_mod_cast (by linarith : ell - 1 ≠ 0) : (ell : ℂ) - 1 ≠ 0)]; ring
private lemma nar_crit_analytic {ell : ℝ} (hell : 1 < ell) (r : ℕ) :
    let q := narayanaCritQ ell
    AnalyticAt ℂ narSqrtT (q : ℂ) ∧ 1 + narSqrtT (q : ℂ) ∈ slitPlane ∧
      AnalyticAt ℂ narRho (q : ℂ) ∧ AnalyticAt ℂ (narC r) (q : ℂ) ∧
      0 < (2 * (q : ℂ) ^ (1 / 4 : ℂ) / (1 + narSqrtT (q : ℂ))).re := by
  intro q; have ⟨hq, hell0, hell1⟩ : 0 < q ∧ 0 < ell ∧ 0 < ell - 1 :=
    ⟨narQ_pos hell, by linarith, by linarith⟩
  have hq_slit : (q : ℂ) ∈ slitPlane := Or.inl (by simpa using hq)
  have hs_an : AnalyticAt ℂ narSqrtT (q : ℂ) := analyticAt_id.cpow analyticAt_const hq_slit
  have h1s_slit : 1 + narSqrtT (q : ℂ) ∈ slitPlane := by
    rw [one_add_narSqrtT_crit hell]; exact Or.inl (by rw [ofReal_re]; positivity)
  refine ⟨hs_an, h1s_slit,
    ((analyticAt_const.add hs_an).pow 2).inv (pow_ne_zero 2 (slitPlane_ne_zero h1s_slit)),
    (analyticAt_const.mul (((analyticAt_const.add hs_an).clog h1s_slit).pow (r - 1))).mul
      (analyticAt_id.cpow analyticAt_const hq_slit), ?_⟩
  rw [narQ_quarter_crit hell, one_add_narSqrtT_crit hell,
    show (2 : ℂ) * (((1 / Real.sqrt (ell - 1) : ℝ) : ℂ)) / ((ell / (ell - 1) : ℝ) : ℂ) =
      (((2 * (1 / Real.sqrt (ell - 1)) / (ell / (ell - 1)) : ℝ) : ℂ)) by push_cast; rfl,
    ofReal_re]; positivity

/-- Local square-root expansion of `(log N(z, t))^r` near `(p(ℓ), q(ℓ))` within the closed
critical polydisc (`FPSAC-Logarithmic-arXiv.tex`, L214). -/
theorem narayana_log_pow_local_expansion {ell : ℝ} (hell : 1 < ell) (r : ℕ) :
    (fun u : ℂ × ℂ ↦
      (Complex.log (narayanaGF u.1 u.2)) ^ r -
        (Complex.log ((1 + (narayanaCritP ell : ℂ) -
          (narayanaCritP ell : ℂ) * (narayanaCritQ ell : ℂ)) /
          (2 * (narayanaCritP ell : ℂ)))) ^ r -
        (-(r : ℂ) * (Complex.log ((1 + (narayanaCritP ell : ℂ) -
          (narayanaCritP ell : ℂ) * (narayanaCritQ ell : ℂ)) /
          (2 * (narayanaCritP ell : ℂ)))) ^ (r - 1) *
          (narayanaRadicand u.1 u.2) ^ (1 / 2 : ℂ) /
          (1 + (narayanaCritP ell : ℂ) -
            (narayanaCritP ell : ℂ) * (narayanaCritQ ell : ℂ))))
      =O[𝓝[Metric.closedBall (0 : ℂ) (narayanaCritP ell) ×ˢ
          Metric.closedBall (0 : ℂ) (narayanaCritQ ell)]
        ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))]
      fun u : ℂ × ℂ ↦ ‖u - ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))‖ := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell
  set u₀ : ℂ × ℂ := ((p : ℂ), (q : ℂ)); set B₀ : ℂ := narB (p : ℂ) (q : ℂ)
  have ⟨hell0, hell1⟩ : (0 : ℝ) < ell ∧ (0 : ℝ) < ell - 1 := ⟨by linarith, by linarith⟩
  have ⟨hell_c, hell1_c⟩ : (ell : ℂ) ≠ 0 ∧ (ell : ℂ) - 1 ≠ 0 :=
    ⟨ofReal_ne_zero.mpr hell0.ne', by exact_mod_cast hell1.ne'⟩
  have hB₀_eq : B₀ = (((2 * (ell - 1) / ell : ℝ) : ℂ)) := by
    simp only [B₀, narB, p, q, narayanaCritP_apply, narayanaCritQ_apply]; push_cast
    field_simp [hell_c, hell1_c]; ring
  have hB₀_ne : B₀ ≠ 0 := by rw [hB₀_eq]; exact ofReal_ne_zero.mpr (by positivity)
  have h2B₀ : 2 / B₀ = ((ell / (ell - 1) : ℝ) : ℂ) := by
    rw [hB₀_eq]; push_cast; field_simp [hell_c, hell1_c]
  have hratio : (1 + (p : ℂ) - (p : ℂ) * (q : ℂ)) / (2 * (p : ℂ)) = 2 / B₀ := by
    rw [h2B₀]; simp only [p, q, narayanaCritP_apply, narayanaCritQ_apply]; push_cast
    field_simp [hell_c, hell1_c]; ring
  have hslit0 : 2 / (B₀ + 0) ∈ slitPlane := by
    rw [add_zero, h2B₀]; exact Or.inl (by rw [ofReal_re]; positivity)
  let g : ℂ → ℂ := fun w ↦ (Complex.log (2 / (B₀ + w))) ^ r
  have hg_an : AnalyticAt ℂ g 0 := ((analyticAt_const.div (analyticAt_const.add analyticAt_id)
    (by simpa using hB₀_ne)).clog hslit0).pow r
  have hg1 : deriv g 0 = -(r : ℂ) * (Complex.log (2 / B₀)) ^ (r - 1) / B₀ := by
    have h2 : HasDerivAt (fun w : ℂ ↦ 2 / (B₀ + w)) (-2 / B₀ ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_div
        (by simpa using (hasDerivAt_const (0 : ℂ) B₀).fun_add (hasDerivAt_id' 0))
        (by simpa using hB₀_ne) using 1; ring
    have h3 : HasDerivAt (fun w : ℂ ↦ Complex.log (2 / (B₀ + w))) (-1 / B₀) 0 := by
      convert h2.clog hslit0 using 1; simp only [add_zero]; field_simp [hB₀_ne]
    rw [(show HasDerivAt g ((r : ℂ) * (Complex.log (2 / B₀)) ^ (r - 1) * (-1 / B₀)) 0 by
      convert h3.fun_pow r using 1; simp).deriv]; ring
  have hg_O : (fun w : ℂ ↦ g w - g 0 - deriv g 0 * w) =O[𝓝 (0 : ℂ)] fun w ↦ ‖w‖ ^ 2 := by
    have hd := (hg_an.dslope 0).differentiableAt.isBigO_sub.norm_right; rw [dslope_same] at hd
    refine ((Asymptotics.isBigO_refl (fun w : ℂ ↦ w) (𝓝 0)).norm_right.mul hd).congr'
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [show g w - g 0 = w * dslope g 0 w by
          simpa using (sub_smul_dslope g 0 w).symm]; ring)
      (Filter.Eventually.of_forall fun w ↦ by simp [sq])
  have hB_an : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ narB u.1 u.2) u₀ :=
    (analyticAt_const.add analyticAt_fst).sub (analyticAt_snd.mul analyticAt_fst)
  let w : ℂ × ℂ → ℂ := fun u ↦ (narB u.1 u.2 - B₀) + (narayanaRadicand u.1 u.2) ^ (1 / 2 : ℂ)
  have hB_O : (fun u : ℂ × ℂ ↦ narB u.1 u.2 - B₀) =O[𝓝 u₀] fun u ↦ ‖u - u₀‖ := by
    simpa [B₀] using hB_an.differentiableAt.isBigO_sub.norm_right
  have hH_O : (fun u : ℂ × ℂ ↦ narayanaRadicand u.1 u.2) =O[𝓝 u₀] fun u ↦ ‖u - u₀‖ :=
    (((hB_an.pow 2).sub (analyticAt_const.mul analyticAt_fst)).congr
      (Filter.Eventually.of_forall fun v ↦ (narayanaRadicand_apply v.1 v.2).symm)
    ).differentiableAt.isBigO_sub.norm_right.congr_left fun u ↦ by
      rw [show narayanaRadicand u₀.1 u₀.2 = 0 from narayanaRadicand_crit_zero hell, sub_zero]
  have hw2_O : (fun u : ℂ × ℂ ↦ ‖w u‖ ^ 2) =O[𝓝 u₀] fun u ↦ ‖u - u₀‖ := by
    obtain ⟨CB, _, hCB⟩ := hB_O.exists_nonneg; obtain ⟨CH, _, hCH⟩ := hH_O.exists_nonneg
    refine Asymptotics.IsBigO.of_bound (2 * (CB ^ 2 + CH)) ?_
    filter_upwards [hCB.bound, hCH.bound, Metric.ball_mem_nhds u₀ zero_lt_one] with u hBu hHu hu1
    rw [mem_ball, dist_eq_norm] at hu1
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hBu hHu ⊢; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsqH : ‖(narayanaRadicand u.1 u.2) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖narayanaRadicand u.1 u.2‖ := by
      rw [← norm_pow, cpow_half_sq]
    nlinarith [norm_add_le (narB u.1 u.2 - B₀) ((narayanaRadicand u.1 u.2) ^ (1 / 2 : ℂ)),
      pow_le_pow_left₀ (norm_nonneg _) hBu 2, sq_nonneg CB, norm_nonneg (w u), hsqH,
      sq_nonneg (‖narB u.1 u.2 - B₀‖ - ‖(narayanaRadicand u.1 u.2) ^ (1 / 2 : ℂ)‖),
      show ‖u - u₀‖ ^ 2 ≤ ‖u - u₀‖ by nlinarith [norm_nonneg (u - u₀)]]
  have hw_tend : Tendsto w (𝓝 u₀) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp (hw2_O.trans_tendsto (by
        simpa [sub_self] using ((tendsto_id (x := 𝓝 u₀)).sub (tendsto_const_nhds (x := u₀))).norm))
  refine (((hg_O.comp_tendsto hw_tend).trans hw2_O).add (hB_O.const_mul_left (deriv g 0))).mono
    nhdsWithin_le_nhds |>.congr_left fun u ↦ ?_
  rw [hratio, show 1 + (p : ℂ) - (p : ℂ) * (q : ℂ) = B₀ by simp [B₀, narB]; ring,
    show narayanaGF u.1 u.2 = 2 / (B₀ + w u) by
      simp only [narayanaGF_apply, w, narB]; congr 1; ring,
    hg1]; simp only [g, add_zero, w, Function.comp_apply]; ring

/-! ### 2. Cauchy Reduction to the `t`-Circle and Off-Arc Exponential Decay -/

private lemma analyticAt_narLogPow_of_ne_crit {ell : ℝ} (hell : 1 < ell) (r : ℕ) {z t : ℂ}
    (hz : ‖z‖ ≤ narayanaCritP ell) (ht : ‖t‖ ≤ narayanaCritQ ell)
    (hne : (z, t) ≠ ((narayanaCritP ell : ℂ), (narayanaCritQ ell : ℂ))) :
    AnalyticAt ℂ (fun u : ℂ × ℂ ↦ narLogPow r u.1 u.2) (z, t) := by
  have hlin : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ 1 + v.1 - v.2 * v.1) (z, t) :=
    (analyticAt_const.add analyticAt_fst).sub (analyticAt_snd.mul analyticAt_fst)
  have hH : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ narayanaRadicand v.1 v.2) (z, t) :=
    ((hlin.pow 2).sub (analyticAt_const.mul analyticAt_fst)).congr
      (Filter.Eventually.of_forall fun v ↦ (narayanaRadicand_apply v.1 v.2).symm)
  exact (((analyticAt_const.div (hlin.add (hH.cpow analyticAt_const
    (narayanaRadicand_mem_slitPlane hell hz ht hne))) (narayanaGF_denom_ne_zero hell hz ht)).congr
    (Filter.Eventually.of_forall fun v ↦ (narayanaGF_apply v.1 v.2).symm)).clog
    (narayanaGF_mem_slitPlane hell hz ht)).pow r

private lemma radial_dist_closedBall {z : ℂ} {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    (hz : ‖z‖ < R + η) : ∃ v ∈ closedBall (0 : ℂ) R, dist z v < η := by
  by_cases hle : ‖z‖ ≤ R
  · exact ⟨z, by simpa [mem_closedBall, dist_zero_right] using hle, by simpa using hη⟩
  · push Not at hle
    refine ⟨((R / ‖z‖ : ℝ) : ℂ) * z, by
      rw [mem_closedBall, dist_zero_right, norm_mul, norm_real,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)], ?_⟩
    rw [dist_eq_norm, show z - ((R / ‖z‖ : ℝ) : ℂ) * z = (((1 - R / ‖z‖ : ℝ) : ℂ)) * z by
      push_cast; ring, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
      ((div_le_one (by linarith)).mpr hle.le)), sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
    linarith

private lemma bivarCoeff_narLogPow_circleIntegral {ell : ℝ} (hell : 1 < ell) (r n : ℕ) :
    Continuous (fun θ : ℝ ↦ iteratedDeriv n (fun z ↦ narLogPow r z
        ((narayanaCritQ ell : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 / (n ! : ℂ)) ∧
      ∀ s : ℕ, bivarCoeff (narLogPow r) n s =
        (2 * Real.pi : ℂ)⁻¹ * (narayanaCritQ ell : ℂ) ^ (-(s : ℤ)) *
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
            (iteratedDeriv n (fun z ↦ narLogPow r z
              ((narayanaCritQ ell : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 / (n ! : ℂ)) := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell
  have hp : 0 < p := narP_pos hell; have hq : 0 < q := narQ_pos hell
  obtain ⟨η, hη, hthick⟩ := exists_thickening_analyticAt (f := fun v ↦ narLogPow r v.1 v.2)
    ((isCompact_closedBall (0 : ℂ) (p / 2)).prod (isCompact_closedBall (0 : ℂ) q))
    fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ by
      rw [mem_closedBall, dist_zero_right] at hz ht
      exact analyticAt_narLogPow_of_ne_crit hell r (hz.trans (by linarith)) ht fun heq ↦ by
        rw [congrArg Prod.fst heq, norm_real, Real.norm_of_nonneg hp.le] at hz; linarith
  have hF_an : AnalyticOnNhd ℂ (fun u : ℂ × ℂ ↦ narLogPow r u.1 u.2)
      (ball 0 (p / 2) ×ˢ ball 0 (q + η)) := fun u hu ↦ by
    obtain ⟨v2, hv2, hdv2⟩ := radial_dist_closedBall hq hη (by simpa [dist_zero_right] using hu.2)
    exact hthick _ (Metric.mem_thickening_iff.mpr ⟨(u.1, v2), ⟨ball_subset_closedBall hu.1, hv2⟩, by
      rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]⟩)
  let xCoeff : ℂ → ℂ := fun t ↦ iteratedDeriv n (fun z ↦ narLogPow r z t) 0 / (n ! : ℂ)
  have hps_x : HasFPowerSeriesOnBall xCoeff (.ofScalars ℂ (bivarCoeff (narLogPow r) n)) 0
      (ENNReal.ofReal (q + η)) := hasFPowerSeriesOnBall_of_hasSum_ball (by positivity) fun t ht ↦ by
    have hrowB (m : ℕ) : Summable (fun j : ℕ ↦ bivarCoeff (narLogPow r) m j * t ^ j) := by
      have hz0 : ((p / 4 : ℝ) : ℂ) ∈ ball (0 : ℂ) (p / 2) := by
        rw [mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      have hne : ((p / 4 : ℝ) : ℂ) ^ m ≠ 0 := pow_ne_zero m (ofReal_ne_zero.mpr (by positivity))
      exact ((hasSum_bivarCoeff hF_an hz0 ht).summable.prod_factor m |>.mul_left
        ((((p / 4 : ℝ) : ℂ) ^ m)⁻¹)).congr fun j ↦ by dsimp only; field_simp [hne]
    have hps_z : HasFPowerSeriesOnBall (fun z ↦ narLogPow r z t)
        (.ofScalars ℂ fun m ↦ ∑' j, bivarCoeff (narLogPow r) m j * t ^ j) 0
        (ENNReal.ofReal (p / 2)) :=
      hasFPowerSeriesOnBall_of_hasSum_ball (by positivity) fun z hz ↦ by
        have hB := hasSum_bivarCoeff hF_an hz ht
        have hrow (m) : HasSum (fun j ↦ bivarCoeff (narLogPow r) m j * z ^ m * t ^ j)
            ((∑' j, bivarCoeff (narLogPow r) m j * t ^ j) * z ^ m) :=
          ((hrowB m).hasSum.mul_right (z ^ m)).congr_fun fun j ↦ by ring
        convert (hB.summable.prod.congr fun m ↦ (hrow m).tsum_eq).hasSum
        rw [tsum_congr fun m ↦ (hrow m).tsum_eq.symm,
          ← hB.summable.tsum_prod' fun m ↦ (hrow m).summable, hB.tsum_eq]
    have heq := congrArg (fun ps : FormalMultilinearSeries ℂ ℂ ℂ ↦ ps n fun _ ↦ 1)
      (((hF_an (0, t) ⟨mem_ball_self (by positivity), ht⟩).comp₂ analyticAt_id
        analyticAt_const).hasFPowerSeriesAt.eq_formalMultilinearSeries hps_z.hasFPowerSeriesAt)
    rw [show xCoeff t = ∑' j, bivarCoeff (narLogPow r) n j * t ^ j by
      simpa [xCoeff, FormalMultilinearSeries.ofScalars_apply_eq] using heq]
    exact (hrowB n).hasSum
  have hx_an : AnalyticOnNhd ℂ xCoeff (ball 0 (q + η)) := fun t ht ↦ hps_x.analyticAt_of_mem
    (by rwa [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)])
  refine ⟨continuous_iff_continuousAt.mpr fun θ ↦ (hx_an _ (by
      rw [mem_ball, dist_zero_right, norm_ofReal_mul_exp_I hq.le]; linarith)
    ).continuousAt.comp (by fun_prop), fun s ↦ ?_⟩
  set I : ℂ := ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
    xCoeff ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hcoeff_s : bivarCoeff (narLogPow r) n s = iteratedDeriv s xCoeff 0 / (s ! : ℂ) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using (congrArg
      (fun ps : FormalMultilinearSeries ℂ ℂ ℂ ↦ ps s fun _ ↦ 1)
      ((hx_an 0 (mem_ball_self (by positivity))).hasFPowerSeriesAt.eq_formalMultilinearSeries
        hps_x.hasFPowerSeriesAt)).symm
  have hC := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hq s (fun y hy ↦
    (hx_an y (closedBall_subset_ball (by linarith) hy)).differentiableAt.differentiableWithinAt)
  have hcirc_eq : (∮ y in C(0, q), (1 / (y - 0) ^ (s + 1)) • xCoeff y) =
      Complex.I * (q : ℂ) ^ (-(s : ℤ)) * I := by
    have hsh := (show Function.Periodic (fun θ : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
        xCoeff ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) from fun θ ↦ by
      simp only [exp_I_mul_add_two_pi, show Complex.exp (-(s : ℂ) * Complex.I *
          ((θ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) by
        push_cast; rw [mul_add, Complex.exp_add, show -(s : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
          ((-s : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]]
      ).intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
    dsimp only [I]; rw [← hsh, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set w : ℂ := (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hpow : w * (w ^ (s + 1))⁻¹ =
        (q : ℂ) ^ (-(s : ℤ)) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hq.ne')
        (Complex.exp_ne_zero _)), one_mul, mul_pow, mul_inv, ← zpow_natCast (q : ℂ) s, ← zpow_neg,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 2; ring
    simp only [smul_eq_mul, sub_zero, one_div, deriv_circleMap,
      show circleMap 0 q θ = w by simp [w, circleMap, mul_comm]]
    rw [show w * Complex.I * ((w ^ (s + 1))⁻¹ * xCoeff w) =
      Complex.I * (w * (w ^ (s + 1))⁻¹) * xCoeff w by ring, hpow]; ring
  rw [smul_eq_mul, hcirc_eq] at hC; rw [hcoeff_s]
  change iteratedDeriv s xCoeff 0 / (s ! : ℂ) = (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) * I
  rw [show iteratedDeriv s xCoeff 0 / (s ! : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I * (q : ℂ) ^ (-(s : ℤ)) * I) by
    rw [hC]; field_simp [two_pi_I_ne_zero, Nat.cast_ne_zero.mpr s.factorial_ne_zero]]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]

private lemma abs_sin_half_ge {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
  have h1 : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [abs_of_nonneg h0]))]
    · rw [abs_of_neg h0, ← abs_neg (Real.sin _), ← Real.sin_neg, ← neg_div, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h0]))]
  rw [h1]
  exact (le_of_eq (by field_simp [Real.pi_ne_zero])).trans
    (Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith : |θ| / 2 ≤ Real.pi / 2))

private lemma exists_off_arc_xCoeff_bound {ell δ : ℝ} (hell : 1 < ell) (hδ : 0 < δ) (r : ℕ) :
    ∃ η > 0, ∃ C ≥ 0, ∀ (t : ℂ), t ∈ closedBall (0 : ℂ) (narayanaCritQ ell) \
        ball (narayanaCritQ ell : ℂ) δ → ∀ n : ℕ,
      ‖iteratedDeriv n (fun z ↦ narLogPow r z t) 0 / (n ! : ℂ)‖ ≤
        C * (narayanaCritP ell + η) ^ (-(n : ℤ)) := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell; have hp := narP_pos hell
  set K_off : Set ℂ := closedBall (0 : ℂ) q \ ball (q : ℂ) δ
  have hK_comp : IsCompact K_off := (isCompact_closedBall (0 : ℂ) q).diff isOpen_ball
  obtain ⟨η₀, hη₀, hthick⟩ := exists_thickening_analyticAt (f := fun v ↦ narLogPow r v.1 v.2)
    ((isCompact_closedBall (0 : ℂ) p).prod hK_comp) fun ⟨z, t⟩ ⟨hz, ht1, ht2⟩ ↦ by
      rw [mem_closedBall, dist_zero_right] at hz ht1
      exact analyticAt_narLogPow_of_ne_crit hell r hz ht1 fun heq ↦ ht2
        (by rw [congrArg Prod.snd heq]; exact mem_ball_self hδ)
  set η : ℝ := η₀ / 2
  have hcomp_an : ∀ u ∈ closedBall (0 : ℂ) (p + η) ×ˢ K_off,
      AnalyticAt ℂ (fun v ↦ narLogPow r v.1 v.2) u := fun u hu ↦ by
    obtain ⟨v1, hv1, hdv1⟩ := radial_dist_closedBall (η := η₀) hp hη₀
      (lt_of_le_of_lt (by simpa [dist_zero_right] using hu.1) (by dsimp [η]; linarith))
    exact hthick _ (Metric.mem_thickening_iff.mpr ⟨(v1, u.2), ⟨hv1, hu.2⟩, by
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]⟩)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (p + η)).prod hK_comp
    ).exists_bound_of_continuousOn (f := fun u : ℂ × ℂ ↦ narLogPow r u.1 u.2)
      fun u hu ↦ (hcomp_an u hu).continuousAt.continuousWithinAt
  refine ⟨η, half_pos hη₀, max M 0, le_max_right _ _, fun t ht n ↦ ?_⟩
  have hc := cauchy_iteratedDeriv_bound (M := max M 0) (by positivity) n
    (fun z hz ↦ ((hcomp_an (z, t) ⟨hz, ht⟩).comp₂ analyticAt_id
      analyticAt_const).differentiableAt.differentiableWithinAt)
    fun z hz ↦ (hM (z, t) ⟨sphere_subset_closedBall hz, ht⟩).trans (le_max_left _ _)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < (n ! : ℝ))]
  exact hc.trans_eq (by rw [zpow_neg, zpow_natCast]; ring)

/-! ### 3. Near-Arc Factorization and Uniform `D''` Cauchy Bound -/

private lemma narQ_re_pos {z t : ℂ} (hs : 0 < (narSqrtT t).re) (hz : ‖z‖ ≤ ‖narRho t‖) :
    0 < (narQ z t).re := by
  have hlt : ‖1 - narSqrtT t‖ < ‖1 + narSqrtT t‖ := by
    have hsq : ‖1 - narSqrtT t‖ ^ 2 < ‖1 + narSqrtT t‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg (1 - narSqrtT t), norm_nonneg (1 + narSqrtT t)]
  have hprod_lt : ‖(1 - narSqrtT t) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left ((by simp [narRho] : ‖narRho t‖ =
      (‖1 + narSqrtT t‖ ^ 2)⁻¹) ▸ hz) (sq_nonneg _)).trans_lt ?_
    rw [mul_inv_lt_iff₀ (sq_pos_of_pos (lt_of_le_of_lt (norm_nonneg _) hlt)), one_mul]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  have := re_le_norm ((1 - narSqrtT t) ^ 2 * z); simp only [narQ, sub_re, one_re]; linarith

private lemma narD_eq_narPsi {r : ℕ} {z t : ℂ} (hs : 0 < (narSqrtT t).re)
    (hz : ‖z‖ < ‖narRho t‖) : narD r z t = narPsi r ((1 - z / narRho t) ^ (1 / 2 : ℂ)) t := by
  have hρ_ne : narRho t ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) hz).ne'
  have hrad : (narayanaRadicand z t) ^ (1 / 2 : ℂ) =
      (1 - z / narRho t) ^ (1 / 2 : ℂ) * narSQ z t := by
    rw [narayanaRadicand_eq_factor]
    exact cpow_half_mul_of_re_pos (one_sub_div_re_pos hz) (narQ_re_pos hs hz.le)
  have hz_eq : narRho t * (1 - ((1 - z / narRho t) ^ (1 / 2 : ℂ)) ^ 2) = z := by
    rw [cpow_half_sq]; field_simp [hρ_ne]; ring
  simp only [narD, narPsi, narLogPow, narayanaGF_apply, hz_eq, narB]
  rw [hrad, mul_comm (narSQ z t)]

private lemma narB_narRho_eq {t : ℂ} (h1 : 1 + narSqrtT t ≠ 0) :
    narB (narRho t) t = 2 / (1 + narSqrtT t) := by
  set s := narSqrtT t; have hs : s ^ 2 = t := cpow_half_sq t
  change 1 + ((1 + s) ^ 2)⁻¹ - t * ((1 + s) ^ 2)⁻¹ = 2 / (1 + s); rw [← hs]; field_simp [h1]; ring

private lemma deriv_narPsi_zero {r : ℕ} {t : ℂ} (hs : 0 < (narSqrtT t).re)
    (h1slit : 1 + narSqrtT t ∈ slitPlane)
    (hsq_re : 0 < (2 * t ^ (1 / 4 : ℂ) / (1 + narSqrtT t)).re) :
    deriv (fun w ↦ narPsi r w t) 0 = 0 := by
  have h1ne := slitPlane_ne_zero h1slit; have hB0 := narB_narRho_eq h1ne
  have hSQ0 : narSQ (narRho t) t = 2 * t ^ (1 / 4 : ℂ) / (1 + narSqrtT t) := by
    rw [narSQ, show narQ (narRho t) t = (2 * t ^ (1 / 4 : ℂ) / (1 + narSqrtT t)) ^ 2 by
      simp only [narQ, narRho]; field_simp [h1ne]; rw [cpow_quarter_sq, ← narSqrtT]; ring]
    exact cpow_half_sq_eq hsq_re
  let zw : ℂ → ℂ := fun w ↦ narRho t * (1 - w ^ 2)
  let den : ℂ → ℂ := fun w ↦ narB (zw w) t + narSQ (zw w) t * w
  have hz_d : HasDerivAt zw 0 0 := by
    simpa [zw] using (show HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - w ^ 2) 0 0 by
      convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id' 0).fun_pow 2) using 1
      ring).const_mul (narRho t)
  have hSQ_an : AnalyticAt ℂ (fun w ↦ narSQ (zw w) t) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.mul
      (analyticAt_const.sub (analyticAt_id.pow 2))))).cpow analyticAt_const (by
        have hQ0 : narQ (narRho t) t ∈ slitPlane := Or.inl (narQ_re_pos hs le_rfl)
        simpa [narQ] using hQ0)
  have hden_d : HasDerivAt den (narSQ (narRho t) t) 0 := by
    have hB_d : HasDerivAt (fun w ↦ narB (zw w) t) 0 0 := by
      simpa [narB] using
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add hz_d).fun_sub (hz_d.const_mul t)
    simpa [den, zw] using
      hB_d.fun_add (hSQ_an.differentiableAt.hasDerivAt.fun_mul (hasDerivAt_id' 0))
  have hval0 : 2 / den 0 = 1 + narSqrtT t := by
    simp only [den, zw, zero_pow two_ne_zero, sub_zero, mul_one, mul_zero, add_zero, hB0]
    field_simp [h1ne]
  have hq_d : HasDerivAt (fun w ↦ 2 / den w)
      (-2 * narSQ (narRho t) t / narB (narRho t) t ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℂ) (2 : ℂ)).fun_div hden_d
      (by simpa [den, zw, hB0] using div_ne_zero two_ne_zero h1ne) using 1
    simp only [den, zw, zero_pow two_ne_zero, sub_zero, mul_one, mul_zero, add_zero]; ring
  have hlog_d : HasDerivAt (fun w ↦ Complex.log (2 / den w)) (-(t ^ (1 / 4 : ℂ))) 0 := by
    convert hq_d.clog (by rw [hval0]; exact h1slit) using 1
    rw [hval0, hSQ0, hB0]; field_simp [h1ne]
  have hpow_d : HasDerivAt (fun w ↦ (Complex.log (2 / den w)) ^ r) (narC r t) 0 := by
    convert hlog_d.fun_pow r using 1; rw [hval0, narC]; ring
  exact (show HasDerivAt (fun w ↦ narPsi r w t) 0 0 by
    simpa [narPsi, den, zw] using hpow_d.fun_sub ((hasDerivAt_id' 0).const_mul (narC r t))).deriv

private lemma exists_near_arc_D_secondDeriv_bound {ell : ℝ} (hell : 1 < ell) (r : ℕ) :
    ∃ δ₂ > 0, δ₂ < Real.pi / 2 ∧
      (∀ t ∈ closedBall (narayanaCritQ ell : ℂ) δ₂,
        0 < (narSqrtT t).re ∧ narayanaCritP ell / 2 ≤ ‖narRho t‖ ∧
          ‖narRho t‖ ≤ 2 * narayanaCritP ell ∧
          AnalyticOnNhd ℂ (fun z ↦ narD r z t) (ball 0 ‖narRho t‖)) ∧
      ∃ M₂ ≥ 0, ∀ t ∈ closedBall (narayanaCritQ ell : ℂ) δ₂, ∀ z ∈ ball (0 : ℂ) ‖narRho t‖,
        ‖iteratedDeriv 2 (fun ζ ↦ narD r ζ t) z‖ ≤ M₂ * ‖1 - z / narRho t‖ ^ (-(1 / 2 : ℝ)) := by
  set p := narayanaCritP ell; set q := narayanaCritQ ell
  have hp : 0 < p := narP_pos hell; have hq : 0 < q := narQ_pos hell
  obtain ⟨hs_an_q, h1s_slit_q, hρ_an_q, hc_an_q, hsq4_q_pos⟩ := nar_crit_analytic hell r
  have hs0 : 0 < (narSqrtT (q : ℂ)).re := by
    rw [narSqrtT_crit hell, ofReal_re]; positivity [show (0 : ℝ) < ell - 1 by linarith]
  set K_w : Set ℂ := {w | ‖1 - w ^ 2‖ ≤ 1 ∧ 0 ≤ w.re}
  have hKw_bd : ∀ w ∈ K_w, ‖w‖ ≤ Real.sqrt 2 := fun w hw ↦ by
    have h1 : ‖w‖ ^ 2 ≤ 2 := by
      rw [← norm_pow, show w ^ 2 = 1 - (1 - w ^ 2) by ring]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hw.1])
    nlinarith [norm_nonneg w, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hKw_comp : IsCompact K_w := (isCompact_closedBall (0 : ℂ) (Real.sqrt 2)).of_isClosed_subset
    ((isClosed_le (continuous_const.sub (continuous_id.pow 2)).norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))
    fun w hw ↦ by simpa [dist_zero_right] using hKw_bd w hw
  obtain ⟨η, hη, hthick⟩ := exists_thickening_analyticAt (f := fun v ↦ narPsi r v.1 v.2)
    (hKw_comp.prod (isCompact_singleton (x := (q : ℂ)))) fun ⟨w, t⟩ ⟨⟨hw1, hwre0⟩, htq⟩ ↦ by
      obtain rfl := mem_singleton_iff.mp htq; set z : ℂ := narRho (q : ℂ) * (1 - w ^ 2)
      have hz_le : ‖z‖ ≤ ‖narRho (q : ℂ)‖ := by
        dsimp [z]; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hw1
      have hz2 : AnalyticAt ℂ (fun u : ℂ × ℂ ↦ narRho u.2 * (1 - u.1 ^ 2)) (w, (q : ℂ)) :=
        (hρ_an_q.comp_of_eq analyticAt_snd rfl).mul (analyticAt_const.sub (analyticAt_fst.pow 2))
      have hB2 := ((analyticAt_const (v := (1 : ℂ))).add hz2).sub (analyticAt_snd.mul hz2)
      have hQ2 := (analyticAt_const (v := (1 : ℂ))).sub
        ((((analyticAt_const (v := (1 : ℂ))).sub
          (hs_an_q.comp_of_eq analyticAt_snd rfl)).pow 2).mul hz2)
      have hden_slit : narB z (q : ℂ) + narSQ z (q : ℂ) * w ≠ 0 ∧
          2 / (narB z (q : ℂ) + narSQ z (q : ℂ) * w) ∈ slitPlane := by
        rcases eq_or_ne w 0 with rfl | hw0
        · have hB0 : narB z (q : ℂ) + narSQ z (q : ℂ) * 0 = 2 / (1 + narSqrtT (q : ℂ)) := by
            simp only [z, zero_pow two_ne_zero, sub_zero, mul_one, mul_zero, add_zero]
            exact narB_narRho_eq (slitPlane_ne_zero h1s_slit_q)
          rw [hB0, div_div_eq_mul_div, mul_div_cancel_left₀ _ two_ne_zero]
          exact ⟨div_ne_zero two_ne_zero (slitPlane_ne_zero h1s_slit_q), h1s_slit_q⟩
        · have hw2_re : 0 < (w ^ 2).re := by
            have hsq : ‖1 - w ^ 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (1 - w ^ 2)]
            have hpos := normSq_pos.mpr (pow_ne_zero 2 hw0)
            rw [← normSq_eq_norm_sq, normSq_apply] at hsq; rw [normSq_apply] at hpos
            simp at hsq; nlinarith
          have hw_re : 0 < w.re := by
            have : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, mul_re]; ring
            nlinarith [sq_nonneg w.im]
          have hrad_eq : narSQ z (q : ℂ) * w = (narayanaRadicand z (q : ℂ)) ^ (1 / 2 : ℂ) := by
            rw [narayanaRadicand_eq_factor, show 1 - z / narRho (q : ℂ) = w ^ 2 by
              dsimp [z]; rw [narRho_crit hell,
                mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hp.ne')]; ring,
              cpow_half_mul_of_re_pos hw2_re (narQ_re_pos hs0 hz_le),
              cpow_half_sq_eq hw_re, mul_comm, narSQ]
          have hzp_le : ‖z‖ ≤ p := by
            rwa [narRho_crit hell, norm_real, Real.norm_of_nonneg hp.le] at hz_le
          have hq_le : ‖(q : ℂ)‖ ≤ q := by rw [norm_real, Real.norm_of_nonneg hq.le]
          rw [narB, hrad_eq]
          exact ⟨narayanaGF_denom_ne_zero hell hzp_le hq_le,
            by simpa [narayanaGF_apply] using narayanaGF_mem_slitPlane hell hzp_le hq_le⟩
      exact ((((analyticAt_const (v := (2 : ℂ))).div (hB2.add ((hQ2.cpow
        (analyticAt_const (v := (1 / 2 : ℂ))) (Or.inl (narQ_re_pos hs0 hz_le))).mul
          analyticAt_fst)) hden_slit.1).clog hden_slit.2).pow r).sub
        ((hc_an_q.comp_of_eq analyticAt_snd rfl).mul analyticAt_fst)
  have hcth (v : ℂ) (hv : v ∈ cthickening (η / 4) K_w) : ∃ w ∈ K_w, dist v w < η / 2 :=
    Metric.mem_thickening_iff.mp
      (Metric.cthickening_subset_thickening' (half_pos hη) (by linarith) K_w hv)
  obtain ⟨M_psi, hM_psi⟩ := (((isCompact_closedBall (0 : ℂ) (Real.sqrt 2 + η / 2)
    ).of_isClosed_subset (isClosed_cthickening (δ := η / 4) (E := K_w)) fun v hv ↦ by
      obtain ⟨w, hw, hvw⟩ := hcth v hv; have := dist_triangle v w 0
      rw [dist_zero_right, dist_zero_right] at this
      rw [mem_closedBall, dist_zero_right]; linarith [hKw_bd w hw]).prod
    (isCompact_closedBall (q : ℂ) (η / 4))).exists_bound_of_continuousOn
      (f := fun u : ℂ × ℂ ↦ narPsi r u.1 u.2) fun u hu ↦ by
        obtain ⟨w, hw, hvw⟩ := hcth u.1 hu.1
        exact (hthick _ (Metric.mem_thickening_iff.mpr ⟨(w, (q : ℂ)), ⟨hw, rfl⟩, by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by linarith, lt_of_le_of_lt (mem_closedBall.mp hu.2) (by linarith)⟩⟩)
          ).continuousAt.continuousWithinAt
  obtain ⟨δ_t0, hδ_t0, hgood_ball⟩ := Metric.eventually_nhds_iff.mp (by
    have hv : ‖narRho (q : ℂ)‖ = p := by rw [narRho_crit hell, norm_real, Real.norm_of_nonneg hp.le]
    filter_upwards [(Complex.continuous_re.continuousAt.comp hs_an_q.continuousAt).eventually
        (isOpen_Ioi.mem_nhds hs0),
      (continuousAt_const.add hs_an_q.continuousAt).eventually
        (isOpen_slitPlane.mem_nhds h1s_slit_q),
      (Complex.continuous_re.continuousAt.comp ((continuousAt_const.mul
        (continuousAt_id.cpow continuousAt_const (Or.inl (by dsimp; exact hq)))).div
          (continuousAt_const.add hs_an_q.continuousAt) (slitPlane_ne_zero h1s_slit_q))).eventually
        (isOpen_Ioi.mem_nhds hsq4_q_pos),
      hρ_an_q.continuousAt.norm.eventually (Ioo_mem_nhds (by linarith : p / 2 < ‖narRho (q : ℂ)‖)
        (by linarith : ‖narRho (q : ℂ)‖ < 2 * p))] with t a b c d using ⟨a, b, c, d.1.le, d.2.le⟩ :
    ∀ᶠ t in 𝓝 (q : ℂ), 0 < (narSqrtT t).re ∧ 1 + narSqrtT t ∈ slitPlane ∧
      0 < (2 * t ^ (1 / 4 : ℂ) / (1 + narSqrtT t)).re ∧ p / 2 ≤ ‖narRho t‖ ∧ ‖narRho t‖ ≤ 2 * p)
  set δ₂ : ℝ := min (min (δ_t0 / 2) (η / 4)) (Real.pi / 4)
  set V_w : Set ℂ := thickening (η / 2) K_w
  have ht_good (t : ℂ) (ht : t ∈ closedBall (q : ℂ) δ₂) := hgood_ball ((mem_closedBall.mp ht
    ).trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ_t0)))
  have hψ_an_all : ∀ t ∈ closedBall (q : ℂ) δ₂, AnalyticOnNhd ℂ (fun w ↦ narPsi r w t) V_w :=
    fun t ht v hv ↦ by
      obtain ⟨w, hw, hvw⟩ := Metric.mem_thickening_iff.mp hv
      have := (mem_closedBall.mp ht).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact (hthick _ (Metric.mem_thickening_iff.mpr ⟨(w, (q : ℂ)), ⟨hw, rfl⟩, by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨by linarith, by linarith⟩⟩)).comp₂
        analyticAt_id analyticAt_const
  have hw_mem_Kw : ∀ {t z : ℂ}, ‖z‖ < ‖narRho t‖ → (1 - z / narRho t) ^ (1 / 2 : ℂ) ∈ K_w :=
    fun {t z} hz ↦ ⟨by
      rw [cpow_half_sq, sub_sub_cancel, norm_div, div_le_one (lt_of_le_of_lt (norm_nonneg _) hz)]
      exact hz.le, (cpow_half_re_pos (one_sub_div_re_pos hz)).le⟩
  have hψ_mem : ∀ {t z : ℂ}, ‖z‖ < ‖narRho t‖ → (1 - z / narRho t) ^ (1 / 2 : ℂ) ∈ V_w :=
    fun hz ↦ Metric.self_subset_thickening (half_pos hη) _ (hw_mem_Kw hz)
  set M₃ : ℝ := 6 * max M_psi 0 / (η / 4) ^ 3; set M₂ : ℝ := M₃ / p ^ 2
  refine ⟨δ₂, lt_min (lt_min (half_pos hδ_t0) (by positivity)) (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
    fun t ht ↦ ⟨(ht_good t ht).1, (ht_good t ht).2.2.2.1, (ht_good t ht).2.2.2.2, fun z hz ↦ by
      have hz_lt : ‖z‖ < ‖narRho t‖ := by simpa [dist_zero_right] using hz
      have hρ_ne : narRho t ≠ 0 := norm_ne_zero_iff.mp (by linarith [(ht_good t ht).2.2.2.1])
      refine (AnalyticAt.comp (f := fun ζ ↦ (1 - ζ / narRho t) ^ (1 / 2 : ℂ))
        (hψ_an_all t ht _ (hψ_mem hz_lt)) (((analyticAt_const (v := (1 : ℂ))).sub
          (analyticAt_id.div (analyticAt_const (v := narRho t)) hρ_ne)).cpow
          (analyticAt_const (v := (1 / 2 : ℂ))) (Or.inl (one_sub_div_re_pos hz_lt)))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact (narD_eq_narPsi (ht_good t ht).1 (by simpa [dist_zero_right] using hζ)).symm⟩,
    M₂, by positivity, fun t ht z hz ↦ ?_⟩
  have htp := ht_good t ht; have hz_lt : ‖z‖ < ‖narRho t‖ := by simpa [dist_zero_right] using hz
  have hρ_pos : 0 < ‖narRho t‖ := by linarith [htp.2.2.2.1]
  have hρ_ne : narRho t ≠ 0 := norm_ne_zero_iff.mp hρ_pos.ne'
  let ψ : ℂ → ℂ := fun w ↦ narPsi r w t
  let wfun : ℂ → ℂ := fun ζ ↦ (1 - ζ / narRho t) ^ (1 / 2 : ℂ)
  set w₀ := wfun z; have h1re := one_sub_div_re_pos hz_lt
  have hw₀_ne : w₀ ≠ 0 := ne_zero_of_re_pos (cpow_half_re_pos h1re); have hψ_an := hψ_an_all t ht
  have hw_hd (ζ : ℂ) (hζre : 0 < (1 - ζ / narRho t).re) :
      HasDerivAt wfun (-(2 * narRho t * wfun ζ)⁻¹) ζ := by
    have hwne : wfun ζ ≠ 0 := ne_zero_of_re_pos (cpow_half_re_pos hζre)
    have h1 : HasDerivAt (fun x ↦ 1 - x / narRho t) (-(narRho t)⁻¹) ζ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_const ζ (1 : ℂ)).fun_sub
        ((hasDerivAt_id' ζ).div_const (narRho t))
    convert h1.cpow_const (Or.inl hζre) using 1
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, cpow_neg]
    change -(2 * narRho t * wfun ζ)⁻¹ = (1 / 2 : ℂ) * (wfun ζ)⁻¹ * -(narRho t)⁻¹
    field_simp [hρ_ne, hwne]
  have hD1_ev : ∀ᶠ ζ in 𝓝 z,
      deriv (fun x ↦ narD r x t) ζ = -(deriv ψ (wfun ζ)) / (2 * narRho t * wfun ζ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζb
    have hζ_lt : ‖ζ‖ < ‖narRho t‖ := by simpa [dist_zero_right] using hζb
    have hcomp := (hψ_an (wfun ζ) (hψ_mem hζ_lt)).differentiableAt.hasDerivAt.comp ζ
      (hw_hd ζ (one_sub_div_re_pos hζ_lt))
    rw [(hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζb)
      fun x hx ↦ narD_eq_narPsi htp.1 (by simpa [dist_zero_right] using hx))).deriv]; ring
  have hD2_eq : iteratedDeriv 2 (fun x ↦ narD r x t) z =
      (w₀ * deriv (deriv ψ) w₀ - deriv ψ w₀) / (4 * narRho t ^ 2 * w₀ ^ 3) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hψ1_hd := (hψ_an.deriv w₀ (hψ_mem hz_lt)).differentiableAt.hasDerivAt.comp z (hw_hd z h1re)
    rw [(((hψ1_hd.neg).fun_div ((hw_hd z h1re).const_mul (2 * narRho t))
      (mul_ne_zero (mul_ne_zero two_ne_zero hρ_ne) hw₀_ne)).congr_of_eventuallyEq hD1_ev).deriv]
    simp only [Pi.neg_apply, Function.comp_apply, show wfun z = w₀ from rfl]
    field_simp [hρ_ne, hw₀_ne]; ring
  have hψ3_bd (u : ℂ) (hu : u ∈ K_w) : ‖deriv (deriv (deriv ψ)) u‖ ≤ M₃ := by
    have ht_le : dist t (q : ℂ) ≤ η / 4 :=
      (mem_closedBall.mp ht).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hc := cauchy_iteratedDeriv_bound (M := max M_psi 0) (by positivity : 0 < η / 4) 3
      (fun v hv ↦ (hψ_an v (Metric.mem_thickening_iff.mpr ⟨u, hu,
        (mem_closedBall.mp hv).trans_lt (by linarith)⟩)).differentiableAt.differentiableWithinAt)
      fun v hv ↦ (hM_psi (v, t) ⟨Metric.mem_cthickening_of_dist_le v u (η / 4) K_w hu
        (mem_closedBall.mp (sphere_subset_closedBall hv)), mem_closedBall.mpr ht_le⟩).trans
        (le_max_left _ _)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at hc
    simpa [M₃, Nat.factorial] using hc
  have hseg_Kw (u : ℂ) (hu : u ∈ segment ℝ (0 : ℂ) w₀) : u ∈ K_w ∧ ‖u‖ ≤ ‖w₀‖ := by
    rcases hu with ⟨a, b, ha, hb, hab, rfl⟩; simp only [smul_zero, zero_add, Complex.real_smul]
    have hw₀_Kw := hw_mem_Kw hz_lt
    refine ⟨⟨?_, by rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
                    exact mul_nonneg hb hw₀_Kw.2⟩,
      by rw [norm_mul, norm_real, Real.norm_of_nonneg hb]
         exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)⟩
    rw [show 1 - ((b : ℂ) * w₀) ^ 2 =
      (((1 - b ^ 2 : ℝ) : ℂ)) + (((b ^ 2 : ℝ) : ℂ)) * (1 - w₀ ^ 2) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by nlinarith),
      Real.norm_of_nonneg (sq_nonneg b)]; nlinarith [hw₀_Kw.1, sq_nonneg b]
  let N : ℂ → ℂ := fun u ↦ u * deriv (deriv ψ) u - deriv ψ u
  have hN_hd (u : ℂ) (hu : u ∈ segment ℝ (0 : ℂ) w₀) :
      HasDerivAt N (u * deriv (deriv (deriv ψ)) u) u := by
    have hu_V : u ∈ V_w := Metric.self_subset_thickening (half_pos hη) _ (hseg_Kw u hu).1
    convert ((hasDerivAt_id' u).fun_mul
      (hψ_an.deriv.deriv u hu_V).differentiableAt.hasDerivAt).fun_sub
      (hψ_an.deriv u hu_V).differentiableAt.hasDerivAt using 1; ring
  have hN_bd := (convex_segment (0 : ℂ) w₀).norm_image_sub_le_of_norm_deriv_le
    (fun u hu ↦ (hN_hd u hu).differentiableAt)
    (fun u hu ↦ by rw [(hN_hd u hu).deriv, norm_mul]
                   exact mul_le_mul (hseg_Kw u hu).2 (hψ3_bd u (hseg_Kw u hu).1) (norm_nonneg _)
                     (norm_nonneg _))
    (left_mem_segment ℝ 0 w₀) (right_mem_segment ℝ 0 w₀)
  rw [show N 0 = 0 by simp [N, ψ, deriv_narPsi_zero htp.1 htp.2.1 htp.2.2.1], sub_zero,
    sub_zero] at hN_bd
  have hnorm_w_eq : ‖w₀‖⁻¹ = ‖1 - z / narRho t‖ ^ (-(1 / 2 : ℝ)) := by
    rw [show ‖1 - z / narRho t‖ = ‖w₀‖ ^ 2 by rw [← norm_pow, cpow_half_sq],
      Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hD2_eq, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  have h4ρ : p ^ 2 ≤ 4 * ‖narRho t‖ ^ 2 := by nlinarith [htp.2.2.2.1]
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  calc ‖w₀ * deriv (deriv ψ) w₀ - deriv ψ w₀‖ / (4 * ‖narRho t‖ ^ 2 * ‖w₀‖ ^ 3)
      ≤ (‖w₀‖ * M₃ * ‖w₀‖) / (4 * ‖narRho t‖ ^ 2 * ‖w₀‖ ^ 3) :=
        div_le_div_of_nonneg_right hN_bd (by positivity)
    _ = (M₃ / (4 * ‖narRho t‖ ^ 2)) * ‖w₀‖⁻¹ := by field_simp [hw_pos.ne', hρ_pos.ne']
    _ ≤ M₂ * ‖1 - z / narRho t‖ ^ (-(1 / 2 : ℝ)) := by rw [hnorm_w_eq]; dsimp [M₂]; gcongr

private lemma integral_abs_rpow_neg_half_le :
    IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Icc (-Real.pi) Real.pi) ∧
      (∫ u in (-Real.pi)..Real.pi, |u| ^ (-(1 / 2 : ℝ))) = 4 * Real.sqrt Real.pi := by
  have hpi := Real.pi_pos.le
  have hint_p : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).congr
      fun u hu ↦ by rw [uIoc_of_le hpi] at hu; rw [abs_of_nonneg hu.1.le]
  have hint_n : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume (-Real.pi) 0 := by
    simpa [abs_neg] using (hint_p.comp_sub_left 0).symm
  have hpos : (∫ u in (0 : ℝ)..Real.pi, |u| ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt Real.pi := by
    rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) fun u hu ↦ by
        rw [uIcc_of_le hpi] at hu; rw [abs_of_nonneg hu.1],
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))), Real.zero_rpow (by norm_num),
      sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
  have hneg : (∫ u in (-Real.pi)..0, |u| ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt Real.pi := by
    simpa [abs_neg] using (intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (a := -Real.pi) (b := 0)).trans (by simpa using hpos)
  exact ⟨(integrableOn_Icc_iff_integrableOn_Ioc).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos])).mp (hint_n.trans hint_p)),
    by rw [← intervalIntegral.integral_add_adjacent_intervals hint_n hint_p, hneg, hpos]; ring⟩

private lemma norm_one_sub_mul_exp_ge {s u : ℝ} (hs0 : 1 / 2 ≤ s) (hu : |u| ≤ Real.pi) :
    (Real.sqrt 2 / Real.pi) * |u| ≤ ‖1 - (s : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ := by
  have hsq : 2 * (|u| / Real.pi) ^ 2 ≤ ‖1 - (s : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im, zero_mul, sub_zero, zero_mul, add_zero, mul_comm Complex.I,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have : (|u| / Real.pi) ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (abs_sin_half_ge hu) 2
    nlinarith [Real.sin_sq_add_cos_sq u, cos_eq_one_sub_two_sin_sq u, sq_nonneg (1 - s)]
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (by positivity : 0 ≤ |u| / Real.pi), div_mul_eq_mul_div, mul_div_assoc] using
    Real.sqrt_le_sqrt hsq

private lemma exists_near_arc_D_coeff_bound {ell : ℝ} (hell : 1 < ell) (r : ℕ) :
    ∃ δ₂ > 0, δ₂ < Real.pi / 2 ∧
      (∀ t ∈ closedBall (narayanaCritQ ell : ℂ) δ₂,
        0 < (narSqrtT t).re ∧ narayanaCritP ell / 2 ≤ ‖narRho t‖ ∧
          ‖narRho t‖ ≤ 2 * narayanaCritP ell) ∧
      ∃ C_D ≥ 0, ∀ t ∈ closedBall (narayanaCritQ ell : ℂ) δ₂, ∀ n : ℕ, 2 ≤ n →
        ‖iteratedDeriv n (fun z ↦ narD r z t) 0 / (n ! : ℂ)‖ ≤
          C_D * (‖narRho t‖ ^ n)⁻¹ * (n : ℝ) ^ (-(2 : ℝ)) := by
  set p := narayanaCritP ell; have hp : 0 < p := narP_pos hell
  obtain ⟨δ₂, hδ₂, hδ₂_pi, htp_all, M₂, hM₂, hD2_bd⟩ := exists_near_arc_D_secondDeriv_bound hell r
  set K_int : ℝ := (Real.pi / Real.sqrt 2) ^ (1 / 2 : ℝ) * (4 * Real.sqrt Real.pi)
  set C_D : ℝ := 2 * (2 * Real.pi)⁻¹ * (2 * p) ^ 2 * Real.exp 1 * M₂ * K_int
  refine ⟨δ₂, hδ₂, hδ₂_pi, fun t ht ↦ ⟨(htp_all t ht).1, (htp_all t ht).2.1, (htp_all t ht).2.2.1⟩,
    C_D, by positivity, fun t ht n hn ↦ ?_⟩
  obtain ⟨_, hρ_lb, hρ_ub, hD_an⟩ := htp_all t ht
  have hρ_pos : 0 < ‖narRho t‖ := lt_of_lt_of_le (half_pos hp) hρ_lb
  set f : ℂ → ℂ := fun z ↦ narD r z t; set g : ℂ → ℂ := iteratedDeriv 2 f
  have hg_eq : g = deriv (deriv f) := by ext z; simp [g, iteratedDeriv_succ]
  have hsplit_deriv : iteratedDeriv n f 0 / (n ! : ℂ) =
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ))⁻¹ * (iteratedDeriv (n - 2) g 0 / ((n - 2)! : ℂ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : iteratedDeriv (2 + m) f 0 = iteratedDeriv m g 0 := by
      rw [hg_eq, show 2 + m = (m + 1) + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
    have h2 : ((2 + m)! : ℂ) = ((2 + m : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) := by
      rw [show 2 + m = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    simp only [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, h1, h2]; field_simp
  set s_n : ℝ := 1 - 1 / (n : ℝ); have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn_lo : 1 / 2 ≤ s_n := by
    have hdiv : 1 / (n : ℝ) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 2) hn2_ge
    have hsub : (1 : ℝ) - 1 / 2 ≤ 1 - 1 / (n : ℝ) := sub_le_sub_left hdiv 1
    norm_num at hsub
    simpa [s_n, one_div] using hsub
  have hsn_lt : s_n < 1 := sub_lt_self 1 (div_pos zero_lt_one hn_pos)
  set R_n : ℝ := s_n * ‖narRho t‖
  have hRn_pos : 0 < R_n := mul_pos (lt_of_lt_of_le (by norm_num) hsn_lo) hρ_pos
  have hRn_lt : R_n < ‖narRho t‖ := mul_lt_of_lt_one_left hρ_pos hsn_lt
  have hg_an : AnalyticOnNhd ℂ g (ball 0 ‖narRho t‖) := by rw [hg_eq]; exact hD_an.deriv.deriv
  have hcauchy : iteratedDeriv (n - 2) g 0 / ((n - 2)! : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R_n), (1 / z ^ (n - 1)) * g z := by
    have hc := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hRn_pos (n - 2)
      fun z hz ↦
        (hg_an z (closedBall_subset_ball hRn_lt hz)).differentiableAt.differentiableWithinAt
    simp only [sub_zero, smul_eq_mul, show n - 2 + 1 = n - 1 by omega] at hc; rw [hc]
    field_simp [two_pi_I_ne_zero,
      (Nat.cast_ne_zero.mpr (n - 2).factorial_ne_zero : ((n - 2)! : ℂ) ≠ 0)]
  set α : ℝ := (narRho t).arg
  have hnorm_circ :
      ‖∮ z in C(0, R_n), (1 / z ^ (n - 1)) * g z‖ ≤ (R_n ^ (n - 2))⁻¹ * M₂ * K_int := by
    rw [circleIntegral]
    let ci : ℝ → ℂ := fun θ ↦
      deriv (circleMap 0 R_n) θ • ((1 / (circleMap 0 R_n θ) ^ (n - 1)) * g (circleMap 0 R_n θ))
    let base : ℝ → ℝ := fun u ↦ ‖1 - (s_n : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ^ (-(1 / 2 : ℝ))
    let rhs : ℝ → ℝ := fun θ ↦ (R_n ^ (n - 2))⁻¹ * M₂ * base (θ - α)
    have hpt (θ : ℝ) : ‖ci θ‖ ≤ rhs θ := by
      set z := circleMap 0 R_n θ
      have hz_norm : ‖z‖ = R_n := by
        simpa [z, dist_zero_right] using circleMap_mem_sphere 0 hRn_pos.le θ
      have hratio : z / narRho t = (s_n : ℂ) * Complex.exp (Complex.I * ((θ - α : ℝ) : ℂ)) := by
        dsimp [z]; rw [circleMap, zero_add, ← Complex.norm_mul_exp_arg_mul_I (narRho t),
          show (R_n : ℂ) = (s_n : ℂ) * (‖narRho t‖ : ℂ) by dsimp [R_n]; push_cast; ring,
          show ((θ - α : ℝ) : ℂ) = (θ : ℂ) - (α : ℂ) by push_cast; ring, mul_sub, Complex.exp_sub,
          mul_comm (θ : ℂ), show ((narRho t).arg : ℂ) * Complex.I = Complex.I * (α : ℂ) by
            dsimp [α]; ring]
        field_simp [ofReal_ne_zero.mpr hρ_pos.ne', Complex.exp_ne_zero _]
      have hg_bd := hD2_bd t ht z (by rw [mem_ball, dist_zero_right, hz_norm]; exact hRn_lt)
      rw [hratio] at hg_bd; dsimp [ci]
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow, deriv_circleMap, norm_mul,
        Complex.norm_I, mul_one, hz_norm, ← mul_assoc,
        show R_n * (1 / R_n ^ (n - 1)) = (R_n ^ (n - 2))⁻¹ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
          simp only [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, pow_succ]
          field_simp [hRn_pos.ne']]
      exact (mul_le_mul_of_nonneg_left hg_bd (by positivity)).trans_eq (by dsimp [rhs, base]; ring)
    have hcont_lhs : Continuous (fun θ ↦ ‖ci θ‖) :=
      (((by rw [funext (deriv_circleMap 0 R_n)]; fun_prop : Continuous (deriv (circleMap 0 R_n)))
        ).smul ((continuous_const.div ((continuous_circleMap 0 R_n).pow _) fun θ ↦
          pow_ne_zero _ (norm_ne_zero_iff.mp (by simpa [dist_zero_right] using
            (circleMap_mem_sphere 0 hRn_pos.le θ).symm ▸ hRn_pos.ne'))).mul
        (hg_an.continuousOn.comp_continuous (continuous_circleMap 0 R_n) fun θ ↦ by
          simpa [dist_zero_right] using (circleMap_mem_sphere (0 : ℂ) hRn_pos.le θ).le.trans_lt
            hRn_lt))).norm
    have hcont_base : Continuous base :=
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.mul Complex.continuous_ofReal).cexp))).norm.rpow_const fun u ↦ Or.inl
          fun h0 ↦ by
            have := norm_sub_norm_le (1 : ℂ) ((s_n : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
            rw [norm_one, norm_ofReal_mul_exp_I (by linarith only [hsn_lo])] at this
            dsimp at h0; linarith only [this, h0, hsn_lt]
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), rhs θ) =
        (R_n ^ (n - 2))⁻¹ * M₂ * ∫ u in (-Real.pi)..Real.pi, base u := by
      have hp1 := (show Function.Periodic rhs (2 * Real.pi) from fun θ ↦ by
        dsimp [rhs, base]
        rw [show θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi by ring, exp_I_mul_add_two_pi]
        ).intervalIntegral_add_eq 0 (-Real.pi + α)
      rw [zero_add, show -Real.pi + α + 2 * Real.pi = Real.pi + α by ring] at hp1
      rw [hp1]; dsimp [rhs]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (f := base) α]
      simp [sub_eq_add_neg, add_assoc]
    have hphi_int_le : (∫ u in (-Real.pi)..Real.pi, base u) ≤ K_int := by
      obtain ⟨hint_abs, hval_abs⟩ := integral_abs_rpow_neg_half_le
      have hle_pi : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
      rw [intervalIntegral.integral_of_le hle_pi]
      refine (integral_mono_ae
        (hcont_base.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hint_abs.mono_set Ioc_subset_Icc_self).const_mul _) ?_).trans_eq
        (by rw [integral_const_mul, ← intervalIntegral.integral_of_le hle_pi, hval_abs])
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ u : ℝ ∂volume, u ≠ 0)] with u hu hu0
      refine (Real.rpow_le_rpow_of_nonpos (by positivity [abs_pos.mpr hu0])
        (norm_one_sub_mul_exp_ge hsn_lo (abs_le.mpr ⟨hu.1.le, hu.2⟩))
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (abs_nonneg u),
        show (Real.sqrt 2 / Real.pi) ^ (-(1 / 2 : ℝ)) = (Real.pi / Real.sqrt 2) ^ (1 / 2 : ℝ) by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ci θ‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), rhs θ :=
          (intervalIntegral.norm_integral_le_integral_norm (f := ci) Real.two_pi_pos.le).trans
            (intervalIntegral.integral_mono_on Real.two_pi_pos.le (hcont_lhs.intervalIntegrable _ _)
              ((continuous_const.mul (hcont_base.comp (continuous_id.sub continuous_const))
                ).intervalIntegrable _ _) fun θ _ ↦ hpt θ)
      _ ≤ (R_n ^ (n - 2))⁻¹ * M₂ * K_int := by
          rw [hshift]; exact mul_le_mul_of_nonneg_left hphi_int_le (by positivity)
  have hRn_inv_le : (R_n ^ (n - 2))⁻¹ ≤ (2 * p) ^ 2 * Real.exp 1 * (‖narRho t‖ ^ n)⁻¹ := by
    have hsn_inv_le : (s_n ^ (n - 2))⁻¹ ≤ Real.exp 1 := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2_ge]
      rw [← inv_pow, show s_n⁻¹ = 1 + 1 / ((n : ℝ) - 1) by
        dsimp [s_n]; field_simp [hn_pos.ne', hn1_pos.ne']; ring]
      exact (pow_le_pow_left₀ (by positivity)
        ((add_comm (1 : ℝ) _).le.trans (Real.add_one_le_exp (1 / ((n : ℝ) - 1)))) (n - 2)).trans
        ((Real.exp_nat_mul _ _).symm.trans_le (Real.exp_le_exp.mpr (by
          rw [mul_one_div, div_le_one hn1_pos, Nat.cast_sub hn]; push_cast; linarith only [])))
    have hρ_split : (‖narRho t‖ ^ (n - 2))⁻¹ = ‖narRho t‖ ^ 2 * (‖narRho t‖ ^ n)⁻¹ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [show 2 + m - 2 = m by omega, pow_add]; field_simp [hρ_pos.ne']
    dsimp [R_n]; rw [mul_pow, mul_inv, hρ_split]
    exact (mul_le_mul hsn_inv_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hρ_ub 2) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hnn1_le : ((n : ℝ) * ((n - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
    have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hn2_ge]
    rw [Real.rpow_neg hn_pos.le, show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by norm_cast,
      show 2 * ((n : ℝ) ^ 2)⁻¹ = ((n : ℝ) * ((n : ℝ) / 2))⁻¹ by field_simp [hn_pos.ne']]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hn1_ge hn_pos.le)
  rw [hsplit_deriv, hcauchy, norm_mul, norm_mul, norm_inv, norm_inv, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast,
    show ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_I, mul_one, show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]]
  exact (mul_le_mul hnn1_le (mul_le_mul_of_nonneg_left (hnorm_circ.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRn_inv_le hM₂) (by positivity)))
    (by positivity)) (by positivity) (by positivity)).trans_eq (by dsimp [C_D]; ring)

/-! ### 4. Gaussian Decay, Saddle-Point Integration, and Final Asymptotics -/

private lemma narRho_norm_inv_le_exp {ell θ : ℝ} (hell : 1 < ell) (hθ : |θ| ≤ Real.pi / 2) :
    ‖narRho ((narayanaCritQ ell : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖⁻¹ ≤
      (narayanaCritP ell)⁻¹ *
        Real.exp (-((1 / (ell - 1)) / ((1 + 1 / (ell - 1)) ^ 2 * Real.pi ^ 2)) * θ ^ 2) := by
  set s₀ : ℝ := 1 / (ell - 1)
  have hs₀ : 0 < s₀ := by positivity [show (0 : ℝ) < ell - 1 by linarith]
  set w : ℂ := (s₀ : ℂ) * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  have hwre : w.re = s₀ * Real.cos (θ / 2) := by
    dsimp [w]
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_comm Complex.I, exp_ofReal_mul_I_re]
  have hwim : w.im = s₀ * Real.sin (θ / 2) := by
    dsimp [w]
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_comm Complex.I, exp_ofReal_mul_I_im]
  have hw_re : 0 < w.re := by
    rw [hwre]; have := abs_le.mp hθ
    exact mul_pos hs₀
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hw_sq : w ^ 2 = (narayanaCritQ ell : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp [w]; rw [mul_pow, ← Complex.exp_nat_mul, narayanaCritQ_apply]; congr 1
    · dsimp [s₀]; push_cast; rw [one_div, one_div, inv_pow]
    · congr 1; push_cast; ring
  have hnorm_sq : ‖1 + w‖ ^ 2 = (1 + s₀) ^ 2 - 4 * s₀ * Real.sin (θ / 4) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp only [add_re, add_im, one_re, one_im, zero_add,
      hwre, hwim]
    have hcos := cos_eq_one_sub_two_sin_sq (θ / 2); rw [show θ / 2 / 2 = θ / 4 by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), hcos]
  have hp_inv : (narayanaCritP ell)⁻¹ = (1 + s₀) ^ 2 := by
    rw [narayanaCritP_apply]; dsimp [s₀]
    field_simp [show ell ≠ 0 by linarith, show ell - 1 ≠ 0 by linarith]; ring
  have hsin_sq : θ ^ 2 / (4 * Real.pi ^ 2) ≤ Real.sin (θ / 4) ^ 2 := by
    have h1 := abs_sin_half_ge (θ := θ / 2) (by rw [abs_div, abs_two]; linarith [Real.pi_pos])
    rw [abs_div, abs_two, show θ / 2 / 2 = θ / 4 by ring] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs, div_pow, div_pow, sq_abs] at h2; convert h2 using 1; ring
  have h1s_pos : 0 < (1 + s₀) ^ 2 := by positivity
  rw [narRho, show narSqrtT ((narayanaCritQ ell : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = w by
      rw [narSqrtT, ← hw_sq]; exact cpow_half_sq_eq hw_re, norm_inv, inv_inv, norm_pow, hnorm_sq,
    hp_inv, show (1 + s₀) ^ 2 - 4 * s₀ * Real.sin (θ / 4) ^ 2 =
      (1 + s₀) ^ 2 * (1 - (4 * s₀ / (1 + s₀) ^ 2) * Real.sin (θ / 4) ^ 2) by
      field_simp [h1s_pos.ne']]
  refine mul_le_mul_of_nonneg_left ((by
    linarith [Real.add_one_le_exp (-(4 * s₀ / (1 + s₀) ^ 2 * Real.sin (θ / 4) ^ 2))] :
      1 - 4 * s₀ / (1 + s₀) ^ 2 * Real.sin (θ / 4) ^ 2 ≤
        Real.exp (-(4 * s₀ / (1 + s₀) ^ 2 * Real.sin (θ / 4) ^ 2))).trans
    (Real.exp_le_exp.mpr ?_)) h1s_pos.le
  rw [neg_mul, show s₀ / ((1 + s₀) ^ 2 * Real.pi ^ 2) * θ ^ 2 =
    4 * s₀ / (1 + s₀) ^ 2 * (θ ^ 2 / (4 * Real.pi ^ 2)) by
      field_simp [h1s_pos.ne', Real.pi_ne_zero], neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hsin_sq (by positivity)

private lemma narRho_deriv_jet {ell : ℝ} (hell : 1 < ell) :
    let p := narayanaCritP ell; let q := narayanaCritQ ell
    let g : ℂ → ℂ := fun t ↦ narRho t / (p : ℂ)
    AnalyticAt ℂ g (q : ℂ) ∧ g (q : ℂ) = 1 ∧
      deriv g (q : ℂ) = -chi1 narayanaRadicand (p : ℂ) (q : ℂ) / (p : ℂ) ∧
      deriv (deriv g) (q : ℂ) = -2 * chi2 narayanaRadicand (p : ℂ) (q : ℂ) / (p : ℂ) := by
  intro p q g
  have ⟨hp, hq, hell0, hell1⟩ : 0 < p ∧ 0 < q ∧ 0 < ell ∧ 0 < ell - 1 :=
    ⟨narP_pos hell, narQ_pos hell, by linarith, by linarith⟩
  have hp_ne : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  obtain ⟨hs_an, h1s_slit, hρ_an, _, _⟩ := nar_crit_analytic hell 1
  have h1s_q := one_add_narSqrtT_crit hell; have h1s_ne := slitPlane_ne_zero h1s_slit
  have hst_ne : narSqrtT (q : ℂ) ≠ 0 := by
    rw [narSqrtT_crit hell]; exact ofReal_ne_zero.mpr (by positivity)
  have hs_hd : ∀ᶠ t in 𝓝 (q : ℂ), HasDerivAt narSqrtT ((2 * narSqrtT t)⁻¹) t := by
    filter_upwards [isOpen_slitPlane.mem_nhds (Or.inl (by rw [ofReal_re]; exact hq) :
      (q : ℂ) ∈ slitPlane)] with t ht
    have hne : narSqrtT t ≠ 0 := fun h ↦ slitPlane_ne_zero ht (by
      have := congrArg (· ^ 2) h; rwa [narSqrtT, cpow_half_sq, zero_pow two_ne_zero] at this)
    refine ((hasDerivAt_id' t).cpow_const (c := (1 / 2 : ℂ)) ht).congr_deriv ?_
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by ring, cpow_neg]
    change (1 / 2 : ℂ) * (narSqrtT t)⁻¹ * 1 = (2 * narSqrtT t)⁻¹; field_simp [hne]
  have hρ_hd : ∀ᶠ t in 𝓝 (q : ℂ),
      HasDerivAt narRho (-((1 + narSqrtT t) ^ 3 * narSqrtT t)⁻¹) t := by
    filter_upwards [hs_hd, (continuousAt_const.add hs_an.continuousAt).eventually
      (isOpen_ne.mem_nhds h1s_ne), hs_an.continuousAt.eventually (isOpen_ne.mem_nhds hst_ne)]
      with t ht h1t hst
    change 1 + narSqrtT t ≠ 0 at h1t
    refine ((((hasDerivAt_const t (1 : ℂ)).fun_add ht).fun_pow 2).inv
      (pow_ne_zero 2 h1t)).congr_deriv ?_
    norm_num
    field_simp [h1t, hst]
  have hρ1 : deriv narRho (q : ℂ) = -chi1 narayanaRadicand (p : ℂ) (q : ℂ) := by
    rw [hρ_hd.self_of_nhds.deriv, chi1_narayanaRadicand hell, h1s_q, narSqrtT_crit hell]; push_cast
    field_simp [ofReal_ne_zero.mpr hell0.ne', ofReal_ne_zero.mpr hell1.ne']
  have hρ2 : deriv (deriv narRho) (q : ℂ) = -2 * chi2 narayanaRadicand (p : ℂ) (q : ℂ) := by
    have hinv := (((((hasDerivAt_const (q : ℂ) (1 : ℂ)).fun_add hs_hd.self_of_nhds).fun_pow 3
      ).fun_mul hs_hd.self_of_nhds).fun_inv (mul_ne_zero (pow_ne_zero 3 h1s_ne) hst_ne)).neg
    rw [(hinv.congr_of_eventuallyEq (hρ_hd.mono fun _ ht ↦ ht.deriv)).deriv,
      chi2_narayanaRadicand hell, h1s_q, narSqrtT_crit hell]; push_cast
    field_simp [ofReal_ne_zero.mpr hell0.ne', ofReal_ne_zero.mpr hell1.ne']; ring
  refine ⟨hρ_an.div analyticAt_const hp_ne, by dsimp [g]; rw [narRho_crit hell, div_self hp_ne],
    by rw [(hρ_an.differentiableAt.hasDerivAt.div_const (p : ℂ)).deriv, hρ1], ?_⟩
  rw [((hρ_an.deriv.differentiableAt.hasDerivAt.div_const (p : ℂ)).congr_of_eventuallyEq
    (hρ_an.eventually_analyticAt.mono fun _ ht ↦
      (ht.differentiableAt.hasDerivAt.div_const (p : ℂ)).deriv)).deriv, hρ2]

private lemma iteratedDeriv_one_sub_div_cpow_half {ρ : ℂ} (hρ : ρ ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z / ρ) ^ (1 / 2 : ℂ)) 0 / (n ! : ℂ) =
      (ρ ^ n)⁻¹ * Ring.multichoose (-(1 / 2 : ℂ)) n := by
  have hps := hasFPowerSeriesOnBall_of_hasSum_ball
    (c := fun k ↦ (ρ ^ k)⁻¹ * Ring.multichoose (-(1 / 2 : ℂ)) k) (norm_pos_iff.mpr hρ) fun z hz ↦ by
      have hs := (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose
        (-(1 / 2 : ℂ))).hasSum (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
            ENNReal.ofReal_lt_ofReal_iff zero_lt_one, norm_div, div_lt_one (norm_pos_iff.mpr hρ)]
          simpa [dist_zero_right] using hz)
      simp only [zero_add, cpow_neg, div_inv_eq_mul, one_mul,
        FormalMultilinearSeries.ofScalars_apply_eq] at hs
      exact hs.congr_fun fun k ↦ by rw [div_pow, div_eq_mul_inv]; ring
  have han : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z / ρ) ^ (1 / 2 : ℂ)) 0 :=
    (analyticAt_const.sub (analyticAt_id.div analyticAt_const hρ)).cpow analyticAt_const (by simp)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using
    congrArg (fun ps : FormalMultilinearSeries ℂ ℂ ℂ ↦ ps n fun _ ↦ 1)
      (han.hasFPowerSeriesAt.eq_formalMultilinearSeries hps.hasFPowerSeriesAt)

/-- Uniform bivariate ray asymptotic for `[z^{n_k} t^{s_k}] (log N(z, t))^r` along any sequence
`(n_k, s_k)` with `n_k → ∞` and `|n_k - ℓ s_k| ≤ B` (`FPSAC-Logarithmic-arXiv.tex`, L218). -/
theorem bivarCoeff_log_narayanaGF_pow_isEquivalent
    {ell B : ℝ} (hell : 1 < ell) {r : ℕ} (hr : 1 ≤ r)
    {n s : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hray : ∀ᶠ k in atTop, |(n k : ℝ) - ell * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff (fun z t ↦ (Complex.log (narayanaGF z t)) ^ r) (n k) (s k)) ~[atTop]
      fun k ↦ (((r : ℝ) / (2 * Real.pi) * Real.log (ell / (ell - 1)) ^ (r - 1) *
        (ell / (ell - 1)) * (n k : ℝ) ^ (-(2 : ℝ)) *
        (narayanaCritP ell) ^ (-(n k : ℤ)) * (narayanaCritQ ell) ^ (-(s k : ℤ)) : ℝ) : ℂ) := by
  have hB : 0 ≤ B := let ⟨_, hk⟩ := hray.exists; (abs_nonneg _).trans hk
  set p := narayanaCritP ell; set q := narayanaCritQ ell
  have ⟨hp, hq, hell0, hell1⟩ : 0 < p ∧ 0 < q ∧ 0 < ell ∧ 0 < ell - 1 :=
    ⟨narP_pos hell, narQ_pos hell, by linarith, by linarith⟩
  have hlog_pos : 0 < Real.log (ell / (ell - 1)) :=
    Real.log_pos (by rw [one_lt_div hell1]; linarith)
  set L_c : ℝ := (r : ℝ) / (2 * Real.pi) * Real.log (ell / (ell - 1)) ^ (r - 1) * (ell / (ell - 1))
  have hL_pos : 0 < L_c := by have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; positivity
  obtain ⟨hg_an, hg0, hg1, hg2⟩ := narRho_deriv_jet hell
  have hH := smoothMinimalCritical_narayanaRadicand hell (lt_add_one p) (lt_add_one q)
  set M := saddleM narayanaRadicand (p : ℂ) (q : ℂ) (ell : ℂ)
  have hM_val : M = ((-((ell - 1) ^ 5 / (2 * ell ^ 2)) : ℝ) : ℂ) := by
    dsimp [M]; rw [saddleM_narayanaRadicand hell]; push_cast; ring
  obtain ⟨_, _, _, hC_an, _⟩ := nar_crit_analytic hell r
  obtain ⟨δ_s, hδ_s, hsaddle⟩ := uniform_vSaddle_of_curve hp hq hell0 hB hH.chi1_eq
    (saddleM_apply narayanaRadicand (p : ℂ) (q : ℂ) (ell : ℂ)) hH.saddleM_im
    (by change M.re < 0; rw [hM_val, ofReal_re]
        linarith [show (0 : ℝ) < (ell - 1) ^ 5 / (2 * ell ^ 2) by positivity])
    hg_an hg0 hg1 hg2 hC_an
  obtain ⟨δ₂, hδ₂, _, htp_D, C_D, _, hD_coeff⟩ := exists_near_arc_D_coeff_bound hell r
  obtain ⟨δ_an, hδ_an, hCρ_an⟩ := Metric.eventually_nhds_iff.mp
    (hC_an.eventually_analyticAt.and hg_an.eventually_analyticAt)
  set δ : ℝ := min (min (δ_s / 2) (Real.pi / 4)) (min (δ₂ / (2 * q)) (δ_an / (2 * q)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hδ_s) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨C_sad, hC_sad, r₀_sad, _, h_sad⟩ := hsaddle δ ⟨hδ_pos,
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ_s)⟩
  set δ_off : ℝ := 2 * q / Real.pi * δ
  obtain ⟨η_off, hη_off, C_off, _, h_off⟩ :=
    exists_off_arc_xCoeff_bound hell (by positivity : 0 < δ_off) r
  have hCq : narC r (q : ℂ) =
      (((-(r : ℝ) * Real.log (ell / (ell - 1)) ^ (r - 1) / Real.sqrt (ell - 1) : ℝ) : ℂ)) := by
    rw [narC, one_add_narSqrtT_crit hell, ← Complex.ofReal_log (by positivity),
      narQ_quarter_crit hell]; push_cast; ring
  have hsqrt_sad (m : ℕ) (hm : 1 ≤ m) :
      Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (m : ℂ))) =
        (((2 * ell * Real.sqrt Real.pi / (Real.sqrt (ell - 1) * Real.sqrt (m : ℝ)) : ℝ) : ℂ)) := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [show 2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (m : ℂ)) =
        (((4 * Real.pi * ell ^ 2 / ((ell - 1) * (m : ℝ)) : ℝ) : ℂ)) by
      rw [hM_val]; simp only [q, narayanaCritQ_apply]; push_cast
      field_simp [ofReal_ne_zero.mpr hell0.ne', ofReal_ne_zero.mpr hell1.ne',
        ofReal_ne_zero.mpr hm0.ne']; ring,
      Complex.sqrt, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← one_div, ← Real.sqrt_eq_rpow]
    congr 1; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hell1.le, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq hell0.le]; ring
  obtain ⟨C_mc, _, hC_mc⟩ := multichoose_neg_one_half_isBigO.exists_nonneg
  set c₀ : ℝ := (1 / (ell - 1)) / ((1 + 1 / (ell - 1)) ^ 2 * Real.pi ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hratio_lt : p / (p + η_off) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set M_c : ℝ := ‖narC r (q : ℂ)‖ * (2 * ell * Real.sqrt Real.pi / Real.sqrt (ell - 1))
  set C_res : ℝ := (2 * Real.pi)⁻¹ * C_D * Real.sqrt (Real.pi / c₀)
  set C_sad_t : ℝ :=
    (2 * Real.pi)⁻¹ * (C_mc * (M_c + C_sad) + (1 / (2 * Real.sqrt Real.pi)) * C_sad)
  set C₁ : ℝ := C_sad_t + C_res; set pi2 : ℂ := (2 * (Real.pi : ℂ))⁻¹
  let γ : ℝ → ℂ := fun θ ↦ (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hpi_norm : ‖pi2‖ = (2 * Real.pi)⁻¹ := by
    rw [show pi2 = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by dsimp [pi2]; push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hbd_ev : ∀ᶠ k in atTop, ‖bivarCoeff (narLogPow r) (n k) (s k) -
      (((L_c * (n k : ℝ) ^ (-(2 : ℝ)) * p ^ (-(n k : ℤ)) * q ^ (-(s k : ℤ)) : ℝ) : ℂ))‖ ≤
      (C₁ * (n k : ℝ) ^ (-(5 / 2 : ℝ)) + C_off * (p / (p + η_off)) ^ n k) *
        (p ^ (-(n k : ℤ)) * q ^ (-(s k : ℤ))) := by
    filter_upwards [hn.eventually (eventually_ge_atTop (max r₀_sad 2)), hray,
      hn.eventually hC_mc.bound] with k hnk hrayk hmck
    set m := n k; set j := s k; have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hnk
    have hm1 : 1 ≤ m := le_trans (by norm_num) hm2; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set mc : ℂ := Ring.multichoose (-(1 / 2 : ℂ)) m
    set lead : ℂ := ((L_c * (m : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ)
    let ej : ℝ → ℂ := fun θ ↦ Complex.exp (-(j : ℂ) * Complex.I * (θ : ℂ))
    let xCoeff : ℂ → ℂ := fun t ↦ iteratedDeriv m (fun z ↦ narLogPow r z t) 0 / (m ! : ℂ)
    let intF : ℝ → ℂ := fun θ ↦ ej θ * xCoeff (γ θ)
    obtain ⟨hx_cont, hcoeff_all⟩ := bivarCoeff_narLogPow_circleIntegral hell r m
    have hintF_int (a b : ℝ) : IntervalIntegrable intF volume a b :=
      (((continuous_const.mul Complex.continuous_ofReal).cexp).mul hx_cont).intervalIntegrable a b
    have hsplit_int : (∫ θ in (-Real.pi)..Real.pi, intF θ) =
        (∫ θ in (-Real.pi)..(-δ), intF θ) + (∫ θ in (-δ)..δ, intF θ) +
          (∫ θ in δ..Real.pi, intF θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hintF_int (-Real.pi) δ) (hintF_int δ Real.pi),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hintF_int (-Real.pi) (-δ)) (hintF_int (-δ) δ)]
    have hoff_tot : ‖pi2 * ((∫ θ in (-Real.pi)..(-δ), intF θ) + (∫ θ in δ..Real.pi, intF θ))‖ ≤
        C_off * (p / (p + η_off)) ^ m * p ^ (-(m : ℤ)) := by
      have hoff_int (a b : ℝ) (hab : a ≤ b) (hb_len : b - a = Real.pi - δ)
          (hmem : ∀ θ ∈ Ioc a b, |θ| ≤ Real.pi ∧ δ ≤ |θ|) :
          ‖∫ θ in a..b, intF θ‖ ≤ (Real.pi - δ) * (C_off * (p + η_off) ^ (-(m : ℤ))) := by
        simpa [hb_len, abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi - δ), mul_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
            (C := C_off * (p + η_off) ^ (-(m : ℤ))) fun θ hθ ↦ by
              rw [uIoc_of_le hab] at hθ
              rw [show ‖intF θ‖ = ‖xCoeff (γ θ)‖ by
                dsimp [intF, ej]; rw [norm_mul, norm_exp_neg_nat_I, one_mul]]
              refine h_off (γ θ) ⟨by
                rw [mem_closedBall, dist_zero_right, norm_ofReal_mul_exp_I hq.le], ?_⟩ m
              rw [mem_ball, not_lt, dist_ofReal_mul_exp_I hq.le]
              have := abs_sin_half_ge (hmem θ hθ).1; have := (hmem θ hθ).2
              calc δ_off ≤ 2 * q / Real.pi * |θ| := by dsimp [δ_off]; gcongr
                _ = 2 * q * (|θ| / Real.pi) := by ring
                _ ≤ 2 * q * |Real.sin (θ / 2)| := by gcongr
      have hL := hoff_int (-Real.pi) (-δ) (by linarith [Real.pi_pos]) (by ring) fun θ hθ ↦
        ⟨abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2]⟩,
          by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]⟩
      have hR := hoff_int δ Real.pi (by linarith [Real.pi_pos]) rfl fun θ hθ ↦
        ⟨abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩,
          by rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1.le⟩
      have h2pi : (2 * Real.pi)⁻¹ * (2 * (Real.pi - δ)) ≤ 1 := by
        rw [show (2 * Real.pi)⁻¹ * (2 * (Real.pi - δ)) = (Real.pi - δ) / Real.pi by
          field_simp [Real.pi_ne_zero]]; exact (div_le_one Real.pi_pos).mpr (by linarith)
      have hpow_eq : (p + η_off) ^ (-(m : ℤ)) = (p / (p + η_off)) ^ m * p ^ (-(m : ℤ)) := by
        rw [div_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp [hp.ne', (show p + η_off ≠ 0 by positivity)]
      rw [norm_mul, hpi_norm]
      have htri : (2 * Real.pi)⁻¹ *
            ‖(∫ θ in (-Real.pi)..(-δ), intF θ) + ∫ θ in δ..Real.pi, intF θ‖ ≤
          ((2 * Real.pi)⁻¹ * (2 * (Real.pi - δ))) * (C_off * (p + η_off) ^ (-(m : ℤ))) := by
        linarith [mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hL hR))
          (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
      exact htri.trans ((mul_le_mul_of_nonneg_right h2pi (by positivity)).trans_eq
        (by rw [one_mul, hpow_eq]; ring))
    let mainF : ℝ → ℂ := fun θ ↦
      narC r (γ θ) * ej θ * (narRho (γ θ) / (p : ℂ)) ^ (-(m : ℤ)) * ((p : ℂ) ^ (-(m : ℤ)) * mc)
    let resF : ℝ → ℂ := fun θ ↦ ej θ * (iteratedDeriv m (fun z ↦ narD r z (γ θ)) 0 / (m ! : ℂ))
    have hθ_dist (θ : ℝ) (hθ : θ ∈ Icc (-δ) δ) : dist (γ θ) (q : ℂ) ≤ q * δ := by
      rw [dist_ofReal_mul_exp_I hq.le]
      have : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
        simpa [abs_div, abs_two] using Real.abs_sin_le_abs (x := θ / 2)
      nlinarith [abs_le.mpr hθ]
    have hθ_in_cb (θ : ℝ) (hθ : θ ∈ Icc (-δ) δ) : γ θ ∈ closedBall (q : ℂ) δ₂ :=
      (hθ_dist θ hθ).trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        hq.le).trans (by rw [show q * (δ₂ / (2 * q)) = δ₂ / 2 by field_simp [hq.ne']]; linarith))
    have hnear_eq (θ : ℝ) (hθ : θ ∈ Icc (-δ) δ) : intF θ = mainF θ + resF θ := by
      have hρ_ne : narRho (γ θ) ≠ 0 :=
        norm_ne_zero_iff.mp (by linarith [(htp_D (γ θ) (hθ_in_cb θ hθ)).2.1])
      have hp_ne : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
      have hpow_an : AnalyticAt ℂ (fun z ↦ (1 - z / narRho (γ θ)) ^ (1 / 2 : ℂ)) 0 :=
        (analyticAt_const.sub (analyticAt_id.div analyticAt_const hρ_ne)).cpow
          analyticAt_const (by simp)
      have hlog_an : AnalyticAt ℂ (fun z ↦ narLogPow r z (γ θ)) 0 :=
        (analyticAt_narLogPow_of_ne_crit hell r (z := (0 : ℂ)) (t := γ θ)
          (by rw [norm_zero]; exact hp.le) (by rw [norm_ofReal_mul_exp_I hq.le])
          (fun h ↦ hp.ne' (ofReal_injective (congrArg Prod.fst h).symm))).comp₂
            analyticAt_id analyticAt_const
      have hiter_sub : iteratedDeriv m (fun z ↦ narD r z (γ θ)) 0 =
          iteratedDeriv m (fun z ↦ narLogPow r z (γ θ)) 0 -
            narC r (γ θ) * iteratedDeriv m (fun z ↦ (1 - z / narRho (γ θ)) ^ (1 / 2 : ℂ)) 0 := by
        rw [show (fun z ↦ narD r z (γ θ)) = (fun z ↦ narLogPow r z (γ θ)) -
            (fun z ↦ narC r (γ θ) * (1 - z / narRho (γ θ)) ^ (1 / 2 : ℂ)) from rfl,
          iteratedDeriv_sub (hlog_an.contDiffAt (n := m))
            (by simpa [Pi.mul_def] using (analyticAt_const.mul hpow_an).contDiffAt (n := m)),
          iteratedDeriv_const_mul_field]
      have hx_split : xCoeff (γ θ) = narC r (γ θ) * ((narRho (γ θ) / (p : ℂ)) ^ (-(m : ℤ)) *
            (p : ℂ) ^ (-(m : ℤ))) * mc +
          iteratedDeriv m (fun z ↦ narD r z (γ θ)) 0 / (m ! : ℂ) := by
        rw [show (narRho (γ θ) / (p : ℂ)) ^ (-(m : ℤ)) * (p : ℂ) ^ (-(m : ℤ)) =
            (narRho (γ θ) ^ m)⁻¹ by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]; field_simp [hρ_ne, hp_ne]]
        dsimp [xCoeff, mc]
        rw [hiter_sub, sub_div, mul_div_assoc, iteratedDeriv_one_sub_div_cpow_half hρ_ne m]; ring
      dsimp [intF, mainF, resF]; rw [hx_split]; ring
    have hmainF_int : IntervalIntegrable mainF volume (-δ) δ :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith) fun θ hθ ↦ by
        have ht_an : dist (γ θ) (q : ℂ) < δ_an := (hθ_dist θ hθ).trans_lt
          ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hq.le).trans_lt
            (by rw [show q * (δ_an / (2 * q)) = δ_an / 2 by field_simp [hq.ne']]; linarith))
        have hρ_ne : narRho (γ θ) ≠ 0 :=
          norm_ne_zero_iff.mp (by linarith [(htp_D (γ θ) (hθ_in_cb θ hθ)).2.1])
        have ht_c : ContinuousAt γ θ := by dsimp [γ]; fun_prop
        exact ((((ContinuousAt.comp (f := γ) (hCρ_an ht_an).1.continuousAt ht_c).mul
          (by dsimp [ej]; fun_prop)).mul ((ContinuousAt.comp (f := γ) (hCρ_an ht_an).2.continuousAt
            ht_c).zpow₀ _ (Or.inl (div_ne_zero hρ_ne (ofReal_ne_zero.mpr hp.ne'))))).mul
          continuousAt_const).continuousWithinAt
    have hresF_int : IntervalIntegrable resF volume (-δ) δ :=
      ((hintF_int (-δ) δ).sub hmainF_int).congr fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith)] at hθ; rw [hnear_eq θ ⟨hθ.1.le, hθ.2⟩]; ring
    have hnear_int : (∫ θ in (-δ)..δ, intF θ) =
        (∫ θ in (-δ)..δ, mainF θ) + ∫ θ in (-δ)..δ, resF θ := by
      rw [← intervalIntegral.integral_add hmainF_int hresF_int]
      exact intervalIntegral.integral_congr fun θ hθ ↦
        hnear_eq θ (by rwa [uIcc_of_le (by linarith)] at hθ)
    have hres_bd : ‖∫ θ in (-δ)..δ, resF θ‖ ≤
        C_D * Real.sqrt (Real.pi / c₀) * (m : ℝ) ^ (-(5 / 2 : ℝ)) * p ^ (-(m : ℤ)) := by
      let boundF : ℝ → ℝ := fun θ ↦
        C_D * (m : ℝ) ^ (-(2 : ℝ)) * p ^ (-(m : ℤ)) * Real.exp (-(c₀ * (m : ℝ)) * θ ^ 2)
      have hgauss_le : (∫ θ in (-δ)..δ, Real.exp (-(c₀ * (m : ℝ)) * θ ^ 2)) ≤
          Real.sqrt (Real.pi / c₀) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), ← show
          Real.sqrt (Real.pi / (c₀ * (m : ℝ))) =
            Real.sqrt (Real.pi / c₀) * (m : ℝ) ^ (-(1 / 2 : ℝ)) by
              rw [show Real.pi / (c₀ * (m : ℝ)) = (Real.pi / c₀) * (m : ℝ)⁻¹ by
                  field_simp [hc₀.ne', hm_pos.ne'], Real.sqrt_mul (by positivity),
                Real.sqrt_inv, Real.sqrt_eq_rpow (m : ℝ), Real.rpow_neg hm_pos.le],
          ← integral_gaussian]
        exact setIntegral_le_integral (integrable_exp_neg_mul_sq (mul_pos hc₀ hm_pos))
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have hm52 : (m : ℝ) ^ (-(2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hstep1 : ‖∫ θ in (-δ)..δ, resF θ‖ ≤ ∫ θ in (-δ)..δ, boundF θ :=
        (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hresF_int.norm
            ((by dsimp [boundF]; fun_prop : Continuous boundF).intervalIntegrable _ _) fun θ hθ ↦ by
              have hpow : (‖narRho (γ θ)‖ ^ m)⁻¹ ≤
                  p ^ (-(m : ℤ)) * Real.exp (-(c₀ * (m : ℝ)) * θ ^ 2) := by
                rw [← inv_pow]
                exact (pow_le_pow_left₀ (by positivity) (narRho_norm_inv_le_exp hell
                  (abs_le.mpr ⟨by linarith [hθ.1, hδ_le_pi4, Real.pi_pos],
                    by linarith [hθ.2, hδ_le_pi4, Real.pi_pos]⟩)) m).trans_eq
                  (by rw [mul_pow, ← Real.exp_nat_mul, zpow_neg, zpow_natCast, inv_pow]
                      congr 2; ring)
              dsimp [resF, ej, boundF]; rw [norm_mul, norm_exp_neg_nat_I, one_mul]
              exact ((hD_coeff (γ θ) (hθ_in_cb θ hθ) m hm2).trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))).trans_eq
                  (by ring))
      refine hstep1.trans ?_; dsimp [boundF]; rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hgauss_le (by positivity)).trans_eq
        (by linear_combination (C_D * Real.sqrt (Real.pi / c₀) * p ^ (-(m : ℤ))) * hm52)
    set I_sad : ℂ :=
      ∫ θ in (-δ)..δ, narC r (γ θ) * ej θ * (narRho (γ θ) / (p : ℂ)) ^ (-(m : ℤ))
    set I_sad0 : ℂ :=
      narC r (q : ℂ) * Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (m : ℂ)))
    have hsad_diff : ‖I_sad - I_sad0‖ ≤ C_sad / (m : ℝ) :=
      h_sad m j (le_trans (le_max_left _ _) hnk) hrayk
    have hIsad_norm : ‖I_sad‖ ≤ M_c + C_sad := by
      have hm1_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hIsad0 : ‖I_sad0‖ ≤ M_c := by
        dsimp [I_sad0, M_c]
        rw [hsqrt_sad m hm1, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_right (by positivity) (by simpa using Real.sqrt_le_sqrt hm1_le)))
          (norm_nonneg _)
      rw [show I_sad = I_sad0 + (I_sad - I_sad0) by ring]
      exact (norm_add_le _ _).trans
        (add_le_add hIsad0 (hsad_diff.trans (div_le_self hC_sad.le hm1_le)))
    set mc0_r : ℝ := (1 / (2 * Real.sqrt Real.pi)) * (m : ℝ) ^ (-(3 / 2 : ℝ))
    set mc0 : ℂ := -((mc0_r : ℝ) : ℂ)
    have hmc_diff : ‖mc - mc0‖ ≤ C_mc * (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
      have hcast : mc = ((Ring.multichoose (-(1 / 2 : ℝ)) m : ℝ) : ℂ) := by
        dsimp [mc]; rw [Ring.multichoose_eq_prod_range_div_factorial,
          Ring.multichoose_eq_prod_range_div_factorial]; push_cast; rfl
      rw [hcast, show ((Ring.multichoose (-(1 / 2 : ℝ)) m : ℝ) : ℂ) - mc0 =
          ((Ring.multichoose (-(1 / 2 : ℝ)) m + mc0_r : ℝ) : ℂ) by dsimp [mc0]; push_cast; ring,
        norm_real]
      simpa [mc0_r, Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)] using hmck
    have hlead_eq : pi2 * I_sad0 * mc0 = lead := by
      dsimp [pi2, I_sad0, mc0, mc0_r, lead, L_c]; rw [hCq, hsqrt_sad m hm1,
        show (m : ℝ) ^ (-(2 : ℝ)) = (Real.sqrt (m : ℝ))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos]; norm_num]
      generalize (m : ℝ) ^ (-(3 / 2 : ℝ)) = a; push_cast
      have hsq_c : (Real.sqrt (ell - 1) : ℂ) ^ 2 = (ell : ℂ) - 1 := by
        exact_mod_cast Real.sq_sqrt hell1.le
      field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hell1).ne',
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm_pos).ne',
        ofReal_ne_zero.mpr Real.pi_ne_zero, (by exact_mod_cast hell1.ne' : (ell : ℂ) - 1 ≠ 0)]
      linear_combination
        -((r : ℂ) * (Real.log (ell / (ell - 1)) : ℂ) ^ (r - 1) * (ell : ℂ) * (a : ℂ)) * hsq_c
    have hmain_diff : ‖pi2 * I_sad * mc - lead‖ ≤ C_sad_t * (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← hlead_eq, show pi2 * I_sad * mc - pi2 * I_sad0 * mc0 =
          pi2 * (I_sad * (mc - mc0) + (I_sad - I_sad0) * mc0) by ring, norm_mul, hpi_norm]
      have ht1 : ‖I_sad * (mc - mc0)‖ ≤ (M_c + C_sad) * C_mc * (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [norm_mul]
        exact (mul_le_mul hIsad_norm hmc_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖(I_sad - I_sad0) * mc0‖ ≤
          C_sad * (1 / (2 * Real.sqrt Real.pi)) * (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [norm_mul, show ‖mc0‖ = mc0_r by
          dsimp [mc0]; rw [norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]]
        refine (mul_le_mul_of_nonneg_right hsad_diff (by positivity)).trans_eq ?_
        dsimp [mc0_r]; rw [div_eq_mul_inv]
        have hm52 : (m : ℝ)⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) = (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; norm_num
        linear_combination C_sad * (1 / (2 * Real.sqrt Real.pi)) * hm52
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2))
        (by positivity)).trans_eq (by dsimp [C_sad_t]; ring)
    have htotal_eq : bivarCoeff (narLogPow r) m j -
        (((L_c * (m : ℝ) ^ (-(2 : ℝ)) * p ^ (-(m : ℤ)) * q ^ (-(j : ℤ)) : ℝ) : ℂ)) =
        ((pi2 * I_sad * mc - lead) * (p : ℂ) ^ (-(m : ℤ)) + pi2 * (∫ θ in (-δ)..δ, resF θ) +
          pi2 * ((∫ θ in (-Real.pi)..(-δ), intF θ) + ∫ θ in δ..Real.pi, intF θ)) *
          (q : ℂ) ^ (-(j : ℤ)) := by
      rw [hcoeff_all j, hsplit_int, hnear_int, intervalIntegral.integral_mul_const]
      dsimp only [pi2, lead, I_sad]; push_cast; ring
    have h1 : ‖(pi2 * I_sad * mc - lead) * (p : ℂ) ^ (-(m : ℤ))‖ ≤
        C_sad_t * (m : ℝ) ^ (-(5 / 2 : ℝ)) * p ^ (-(m : ℤ)) := by
      rw [norm_mul, norm_zpow, norm_real, Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_right hmain_diff (by positivity)
    have h2 : ‖pi2 * (∫ θ in (-δ)..δ, resF θ)‖ ≤
        C_res * (m : ℝ) ^ (-(5 / 2 : ℝ)) * p ^ (-(m : ℤ)) := by
      rw [norm_mul, hpi_norm]
      exact (mul_le_mul_of_nonneg_left hres_bd (by positivity)).trans_eq (by dsimp [C_res]; ring)
    rw [htotal_eq, norm_mul, norm_zpow, norm_real, Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_right (((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add h1 h2) hoff_tot))
      (by positivity)).trans_eq (by dsimp [C₁]; ring)
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]; intro c hc
  have hsum_t : Tendsto (fun k ↦ C₁ * (n k : ℝ) ^ (-(1 / 2 : ℝ)) +
      C_off * ((n k : ℝ) ^ 2 * (p / (p + η_off)) ^ n k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_zero] using
      ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C₁).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity)
        hratio_lt).const_mul C_off)).comp hn
  filter_upwards [hbd_ev, hn.eventually (eventually_ge_atTop 1),
    hsum_t.eventually (Iio_mem_nhds (mul_pos hc hL_pos))] with k hbk hnk hlt
  have hm_pos : (0 : ℝ) < (n k : ℝ) := by positivity
  have hrew : C₁ * (n k : ℝ) ^ (-(5 / 2 : ℝ)) + C_off * (p / (p + η_off)) ^ n k =
      (C₁ * (n k : ℝ) ^ (-(1 / 2 : ℝ)) + C_off * ((n k : ℝ) ^ 2 * (p / (p + η_off)) ^ n k)) *
        (n k : ℝ) ^ (-(2 : ℝ)) := by
    have h1 : (n k : ℝ) ^ (-(5 / 2 : ℝ)) = (n k : ℝ) ^ (-(1 / 2 : ℝ)) * (n k : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have h2 : (n k : ℝ) ^ 2 * (n k : ℝ) ^ (-(2 : ℝ)) = 1 := by
      rw [show (n k : ℝ) ^ 2 = (n k : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hm_pos]; simp
    rw [h1]; linear_combination -C_off * (p / (p + η_off)) ^ n k * h2
  rw [show ‖(((L_c * (n k : ℝ) ^ (-(2 : ℝ)) * p ^ (-(n k : ℤ)) * q ^ (-(s k : ℤ)) : ℝ) : ℂ))‖ =
      L_c * (n k : ℝ) ^ (-(2 : ℝ)) * (p ^ (-(n k : ℤ)) * q ^ (-(s k : ℤ))) by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]; ring]
  exact (hbk.trans_eq (by rw [hrew]; ring)).trans ((mul_le_mul_of_nonneg_right hlt.le
    (by positivity : 0 ≤ (n k : ℝ) ^ (-(2 : ℝ)) * (p ^ (-(n k : ℤ)) * q ^ (-(s k : ℤ))))).trans_eq
    (by ring))

/-- Exact specialization of `bivarCoeff_log_narayanaGF_pow_isEquivalent` along the integer ray
`(m k, k)` for `m > 1` (`FPSAC-Logarithmic-arXiv.tex`, L218). -/
theorem bivarCoeff_log_narayanaGF_pow_ray_isEquivalent {m : ℕ} (hm : 1 < m) {r : ℕ} (hr : 1 ≤ r) :
    (fun k ↦ bivarCoeff (fun z t ↦ (Complex.log (narayanaGF z t)) ^ r) (m * k) k) ~[atTop]
      fun k ↦ (((r : ℝ) / (2 * Real.pi) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) ^ (r - 1) *
        (k : ℝ) ^ (-(2 : ℝ)) * ((m : ℝ) - 1) ^ (-(2 * (k : ℝ) * ((m : ℝ) - 1) + 1)) *
        (m : ℝ) ^ (2 * (m : ℝ) * (k : ℝ) - 1) : ℝ) : ℂ) := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ⟨hm_pos, hm1_pos⟩ : (0 : ℝ) < (m : ℝ) ∧ (0 : ℝ) < (m : ℝ) - 1 := ⟨by linarith, by linarith⟩
  refine (bivarCoeff_log_narayanaGF_pow_isEquivalent (ell := (m : ℝ)) (B := 0) hm_real hr
    (n := fun k ↦ m * k) (s := id) (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩)
    (Filter.Eventually.of_forall fun k ↦ by simp)).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  congr 1
  have hp_pow : (narayanaCritP (m : ℝ)) ^ (-((m * k : ℕ) : ℤ)) =
      (m : ℝ) ^ (2 * (m : ℝ) * (k : ℝ)) * ((m : ℝ) - 1) ^ (-(2 * (m : ℝ) * (k : ℝ))) := by
    rw [narayanaCritP_apply, show (1 : ℝ) - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by
        field_simp [hm_pos.ne'], zpow_neg, zpow_natCast, ← pow_mul, div_pow, inv_div,
      div_eq_mul_inv, show 2 * (m * k) = 2 * m * k by ring, ← Real.rpow_natCast (m : ℝ),
      ← Real.rpow_natCast ((m : ℝ) - 1), ← Real.rpow_neg hm1_pos.le]; push_cast; rfl
  have hq_pow : (narayanaCritQ (m : ℝ)) ^ (-(k : ℤ)) = ((m : ℝ) - 1) ^ (2 * (k : ℝ)) := by
    rw [narayanaCritQ_apply, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, ← pow_mul,
      ← Real.rpow_natCast ((m : ℝ) - 1)]; push_cast; rfl
  change (r : ℝ) / (2 * Real.pi) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) ^ (r - 1) *
      ((m : ℝ) / ((m : ℝ) - 1)) * ((m * k : ℕ) : ℝ) ^ (-(2 : ℝ)) *
      (narayanaCritP (m : ℝ)) ^ (-((m * k : ℕ) : ℤ)) * (narayanaCritQ (m : ℝ)) ^ (-(k : ℤ)) = _
  rw [hp_pow, hq_pow, show ((m * k : ℕ) : ℝ) ^ (-(2 : ℝ)) =
      (m : ℝ) ^ (-(2 : ℝ)) * (k : ℝ) ^ (-(2 : ℝ)) by
    push_cast; exact Real.mul_rpow hm_pos.le hk_pos.le, div_eq_mul_inv (m : ℝ) ((m : ℝ) - 1),
    ← show ((m : ℝ) - 1)⁻¹ * ((m : ℝ) - 1) ^ (-(2 * (m : ℝ) * (k : ℝ))) *
      ((m : ℝ) - 1) ^ (2 * (k : ℝ)) = ((m : ℝ) - 1) ^ (-(2 * (k : ℝ) * ((m : ℝ) - 1) + 1)) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hm1_pos, ← Real.rpow_add hm1_pos]; congr 1; ring,
    ← show (m : ℝ) * (m : ℝ) ^ (-(2 : ℝ)) * (m : ℝ) ^ (2 * (m : ℝ) * (k : ℝ)) =
      (m : ℝ) ^ (2 * (m : ℝ) * (k : ℝ) - 1) by
        rw [show (m : ℝ) * (m : ℝ) ^ (-(2 : ℝ)) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(2 : ℝ)) by simp,
          ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring]; ring

end Papers.arxiv_2405_08133
