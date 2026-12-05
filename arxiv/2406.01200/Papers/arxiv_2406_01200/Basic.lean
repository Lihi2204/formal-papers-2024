module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuankui Ma, Taekyun Kim, and Dae San Kim,
   "Probabilistic Lah numbers and Lah-Bell polynomials", arXiv:2406.01200 (v1),
   https://arxiv.org/abs/2406.01200v1. Copyright (c) 2024 Yuankui Ma, Taekyun Kim, and Dae San Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_01200/README.md.
-/

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Combinatorics.Enumerative.BellPolynomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Probability.Moments.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Probabilistic Lah Numbers and Probabilistic Lah–Bell Polynomials

Analytic and algebraic theory of probabilistic Lah numbers $L_Y(n, k)$ and probabilistic Lah–Bell
polynomials $B_n^{(L, Y)}(x)$ associated with a real-valued random variable $Y$ satisfying
`0 ∈ interior (integrableExpSet Y P)`.

## Main declarations

- `Papers.arxiv_2406_01200.mem_interior_integrableExpSet_zero_iff`,
  `Papers.arxiv_2406_01200.differentiableOn_complexMGF_neg_clog_one_sub`,
  `Papers.arxiv_2406_01200.hasSum_integral_ascPochhammer_div_factorial`,
  `Papers.arxiv_2406_01200.analyticAt_integral_inv_one_sub_rpow_sub_one`,
  `Papers.arxiv_2406_01200.taylorSeries_integral_inv_one_sub_rpow_sub_one`.
- `Papers.arxiv_2406_01200.probLahNumber`,
  `Papers.arxiv_2406_01200.probLahNumber_egf_eq_taylorSeries`,
  `Papers.arxiv_2406_01200.hasSum_probLahNumber_add_div_factorial`,
  `Papers.arxiv_2406_01200.probLahNumber_eq_sum_ascPochhammer_partialSum`,
  `Papers.arxiv_2406_01200.integral_ascPochhammer_partialSum_eq_sum_probLahNumber`.
- `Papers.arxiv_2406_01200.probLahBellPoly`,
  `Papers.arxiv_2406_01200.probLahBellPoly_egf_eq_subst_exp`,
  `Papers.arxiv_2406_01200.hasSum_probLahBellPoly_div_factorial`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_eq_exp_neg_mul_tsum`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_succ`,
  `Papers.arxiv_2406_01200.eval_probLahBellPoly_add`,
  `Papers.arxiv_2406_01200.iteratedDeriv_eval_probLahBellPoly`,
  `Papers.arxiv_2406_01200.deriv_eval_probLahBellPoly`.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.01200v1`, Section 2):
- `\label{15}`: `mem_interior_integrableExpSet_zero_iff`, `one_sub_pos_of_abs_lt_one_sub_exp_neg`,
  `abs_neg_log_one_sub_lt`, `integrable_inv_one_sub_rpow`, `integral_inv_one_sub_rpow_eq_mgf`,
  `differentiableOn_complexMGF_neg_clog_one_sub`, `complexMGF_neg_clog_one_sub_ofReal`,
  `integrable_ascPochhammer_eval`, `hasSum_integral_ascPochhammer_div_factorial`,
  `analyticAt_integral_inv_one_sub_rpow_sub_one`, `taylorSeries_integral_inv_one_sub_rpow_sub_one`.
- `\label{16}`, `\label{17}`: `probLahNumber`, `probLahNumber_def`, `probLahNumber_identDistrib`,
  `probLahNumber_zero_zero`, `probLahNumber_succ_zero`, `probLahNumber_zero_succ`,
  `probLahNumber_egf_eq_taylorSeries`, `probLahNumber_eq_coeff_taylorSeries`,
  `probLahNumber_eq_zero_of_lt`, `probLahNumber_self`, `probLahNumber_one_right`,
  `hasSum_probLahNumber_div_factorial`, `hasSum_probLahNumber_add_div_factorial`,
  `exists_pos_hasSum_probLahNumber_div_factorial`,
  `exists_pos_hasSum_probLahNumber_add_div_factorial`,
  `probLahNumber_eq_sum_ascPochhammer_partialSum`,
  `probLahNumber_eq_sum_ascPochhammer_partialSum_all`,
  `integral_ascPochhammer_partialSum_eq_sum_probLahNumber`.
- `\label{21}`–`\label{24}`, `\label{34}`:
  `probLahBellPoly`, `probLahBellPoly_def`, `coeff_probLahBellPoly`, `eval_probLahBellPoly`,
  `probLahBellPoly_zero`, `probLahBellPoly_identDistrib`, `probLahBellPoly_egf_eq_subst_exp`,
  `hasSum_probLahBellPoly_div_factorial`, `tsum_probLahBellPoly_div_factorial`,
  `exists_pos_hasSum_probLahBellPoly_div_factorial`,
  `hasSum_ascPochhammer_partialSum_div_factorial`, `eval_probLahBellPoly_eq_exp_neg_mul_tsum`,
  `eval_probLahBellPoly_succ`, `eval_probLahBellPoly_add`, `iteratedDeriv_eval_probLahBellPoly`,
  `deriv_eval_probLahBellPoly`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2406_01200

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Moment-generating neighborhood and rising-factorial moment analyticity -/

private lemma sub_exp_neg_pos {r : ℝ} (hr0 : 0 < r) : 0 < 1 - Real.exp (-r) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr0))
private lemma two_lt_exp_add_exp_neg {r : ℝ} (hr0 : 0 < r) : 2 < Real.exp r + Real.exp (-r) := by
  have hpos : 0 < Real.exp (-r) * (Real.exp r - 1) ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr0)))
  have hmul : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hid : Real.exp (-r) * (Real.exp r - 1) ^ 2 = Real.exp r + Real.exp (-r) - 2 := by
    calc Real.exp (-r) * (Real.exp r - 1) ^ 2
        = (Real.exp (-r) * Real.exp r) * Real.exp r -
            2 * (Real.exp (-r) * Real.exp r) + Real.exp (-r) := by ring
      _ = Real.exp r + Real.exp (-r) - 2 := by rw [hmul]; ring
  linarith
/-- If $|t| < 1 - e^{-r}$, then $1 - t > 0$. -/
theorem one_sub_pos_of_abs_lt_one_sub_exp_neg {r t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    0 < 1 - t := by linarith [(abs_lt.mp ht).2, Real.exp_pos (-r)]
/-- For $r > 0$ and $|t| < 1 - e^{-r}$, the parameter $u = -\log(1 - t)$ satisfies $|u| < r$. -/
theorem abs_neg_log_one_sub_lt {r t : ℝ} (hr0 : 0 < r) (ht : |t| < 1 - Real.exp (-r)) :
    |-Real.log (1 - t)| < r := by
  have h1t := one_sub_pos_of_abs_lt_one_sub_exp_neg ht
  obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht
  have hexp_sum := two_lt_exp_add_exp_neg hr0
  rw [abs_neg, abs_lt, Real.lt_log_iff_exp_lt h1t, Real.log_lt_iff_lt_exp h1t]
  exact ⟨by linarith, by linarith⟩

private lemma abs_ascPochhammer_eval_le (n : ℕ) (y : ℝ) :
    |(ascPochhammer ℝ n).eval y| ≤ (ascPochhammer ℝ n).eval |y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hnn : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    exact mul_le_mul ih ((abs_add_le y (n : ℝ)).trans_eq (by rw [hnn]))
      (abs_nonneg _) ((abs_nonneg _).trans ih)
private lemma hasSum_ascPochhammer_eval_div_factorial (y : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval y * t ^ n / (n.factorial : ℝ))
      (((1 - t)⁻¹ : ℝ) ^ y) := by
  have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have hraw := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero y).hasSum_sub hmem
  rw [sub_zero, one_div, ← Real.inv_rpow (by linarith [(abs_lt.mp ht).2] : 0 ≤ 1 - t)] at hraw
  refine hraw.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.factorial : ℝ) * Ring.choose (y + (n : ℝ) - 1) n = (ascPochhammer ℝ n).eval y := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      show y + (n : ℝ) - 1 - (n : ℝ) + 1 = y by ring, Polynomial.ascPochhammer_smeval_eq_eval]
  field_simp [hnf]; rw [← hch]; ring
private lemma iteratedDeriv_of_differentiableOn_ball {R : ℝ} {Ψ : ℂ → ℂ} {ψ : ℝ → ℝ}
    (hΨ : DifferentiableOn ℂ Ψ (Metric.ball 0 R))
    (hΨψ : ∀ s : ℝ, |s| < R → Ψ s = ((ψ s : ℝ) : ℂ)) :
    ∀ n : ℕ, ∀ s : ℝ, |s| < R → iteratedDeriv n Ψ s = ((iteratedDeriv n ψ s : ℝ) : ℂ) := by
  have hΨ_an : ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n Ψ) (Metric.ball 0 R) := fun n ↦ by
    induction n with
    | zero => simpa using hΨ.analyticOnNhd Metric.isOpen_ball
    | succ n ih => rw [iteratedDeriv_succ]; exact fun z hz ↦ (ih z hz).deriv
  intro n; induction n with
  | zero => exact fun s hs ↦ by simpa using hΨψ s hs
  | succ n ih =>
    intro s hs
    have hsC : (s : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hs
    have hd_comp : HasDerivAt (fun u : ℝ ↦ iteratedDeriv n Ψ u)
        (deriv (iteratedDeriv n Ψ) (s : ℂ)) s := by
      simpa using (hΨ_an n (s : ℂ) hsC).differentiableAt.hasDerivAt.comp_ofReal
    have hev : (fun u : ℝ ↦ iteratedDeriv n Ψ u) =ᶠ[𝓝 s]
        fun u : ℝ ↦ ((iteratedDeriv n ψ u : ℝ) : ℂ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const :
        IsOpen {u : ℝ | |u| < R}).mem_nhds hs] with u hu using ih u hu
    have hd_ofReal := hd_comp.congr_of_eventuallyEq hev.symm
    have hd_re : HasDerivAt (iteratedDeriv n ψ) (deriv (iteratedDeriv n Ψ) (s : ℂ)).re s := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd_ofReal
    have hd_im : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv (iteratedDeriv n Ψ) (s : ℂ)).im s := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_ofReal
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hd_re.deriv]
    exact Complex.ext rfl (hd_im.unique (hasDerivAt_const s (0 : ℝ)))
private lemma hasSum_iteratedDeriv_of_differentiableOn_ball {R : ℝ} (hR : 0 < R) {Ψ : ℂ → ℂ}
    {ψ : ℝ → ℝ} (hΨ : DifferentiableOn ℂ Ψ (Metric.ball 0 R))
    (hΨψ : ∀ s : ℝ, |s| < R → Ψ s = ((ψ s : ℝ) : ℂ)) {t : ℝ} (ht : |t| < R) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n ψ 0 * t ^ n / (n.factorial : ℝ)) (ψ t) := by
  have htC : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hre := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hΨ htC)
  rw [hΨψ t ht, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have h0 : iteratedDeriv n Ψ 0 = ((iteratedDeriv n ψ 0 : ℝ) : ℂ) := by
    simpa using iteratedDeriv_of_differentiableOn_ball hΨ hΨψ n 0 (by simpa using hR)
  rw [sub_zero, h0, smul_eq_mul, smul_eq_mul]
  have hcast : ((n.factorial : ℂ)⁻¹ * ((t : ℂ) ^ n * ((iteratedDeriv n ψ 0 : ℝ) : ℂ))) =
      ((iteratedDeriv n ψ 0 * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

section GeneralMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

private lemma mem_interior_of_forall_abs_lt {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * Y ω)) P) :
    0 ∈ interior (integrableExpSet Y P) :=
  mem_interior.mpr ⟨Metric.ball 0 r,
    fun u hu ↦ hr u (by simpa [Metric.mem_ball, dist_zero_right] using hu),
    Metric.isOpen_ball, Metric.mem_ball_self hr0⟩
private lemma exists_pos_integrable_exp_of_mem_interior (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ r > 0, ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * Y ω)) P := by
  obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hY
  exact ⟨r, hr0, fun u hu ↦
    interior_subset (hrball (by simpa [Metric.mem_ball, dist_zero_right] using hu))⟩
private noncomputable def mgfSubOneTaylor (Y : Ω → ℝ) (P : Measure Ω) : PowerSeries ℝ :=
  TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0
private lemma mgfSubOneTaylor_def :
    mgfSubOneTaylor Y P =
      TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 := rfl

/-- Equivalence between `0 ∈ interior (integrableExpSet Y P)` and raw-moment power series
convergence of `mgf Y P` on $(-r, r)$ for some $r > 0$. -/
theorem mem_interior_integrableExpSet_zero_iff :
    0 ∈ interior (integrableExpSet Y P) ↔
      ∃ r > 0, ∀ t, |t| < r → Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        HasSum (fun n : ℕ ↦ P[Y ^ n] * (t ^ n / (n.factorial : ℝ))) (mgf Y P t) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨r, hr0, hr⟩ ↦ mem_interior_of_forall_abs_lt hr0 fun t ht ↦ (hr t ht).1⟩
  obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine ⟨r, hr0, fun t ht ↦
    ⟨interior_subset (hrball (by simpa [Metric.mem_ball, dist_zero_right] using ht)), ?_⟩⟩
  have hdiff : DifferentiableOn ℂ (complexMGF Y P) (Metric.ball 0 r) :=
    differentiableOn_complexMGF.mono fun z hz ↦ hrball <| by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢; exact (Complex.abs_re_le_norm z).trans_lt hz
  have htC : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hiter : ∀ n : ℕ,
      iteratedDeriv n (complexMGF Y P) 0 = ((∫ ω, (Y ^ n) ω ∂P : ℝ) : ℂ) := fun n ↦ by
    rw [iteratedDeriv_complexMGF (by simpa using h0) n, ← integral_complex_ofReal]
    congr 1; ext ω; simp
  have hre := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hdiff htC)
  rw [complexMGF_ofReal, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  rw [sub_zero, hiter n, smul_eq_mul, smul_eq_mul]
  have hcast : ((n.factorial : ℂ)⁻¹ * ((t : ℂ) ^ n * ((∫ ω, (Y ^ n) ω ∂P : ℝ) : ℂ))) =
      ((P[Y ^ n] * (t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- Identity $\int ((1 - t)^{-1})^Y \,\mathrm{d}P = \mathrm{mgf}\, Y\, P\, (-\log(1 - t))$ for
$|t| < 1 - e^{-r}$. -/
theorem integral_inv_one_sub_rpow_eq_mgf {r t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) = mgf Y P (-Real.log (1 - t)) := by
  rw [mgf]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (inv_pos.mpr (one_sub_pos_of_abs_lt_one_sub_exp_neg ht)), Real.log_inv]

/-- Real-axis specialization of `complexMGF Y P (-Complex.log (1 - t))` for $|t| < 1 - e^{-r}$. -/
theorem complexMGF_neg_clog_one_sub_ofReal {r t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    complexMGF Y P (-Complex.log (1 - (t : ℂ))) = ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P : ℝ) : ℂ) := by
  rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (one_sub_pos_of_abs_lt_one_sub_exp_neg ht).le, ← Complex.ofReal_neg,
    complexMGF_ofReal, integral_inv_one_sub_rpow_eq_mgf ht]
/-- Integrability of rising-factorial moments $\langle Y \rangle_n$ under
`0 ∈ interior (integrableExpSet Y P)`. -/
theorem integrable_ascPochhammer_eval (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) :
    Integrable (fun ω ↦ (ascPochhammer ℝ n).eval (Y ω)) P := by
  rw [show (fun ω ↦ (ascPochhammer ℝ n).eval (Y ω)) =
    fun ω ↦ ∑ i ∈ Finset.range ((ascPochhammer ℝ n).natDegree + 1),
      (ascPochhammer ℝ n).coeff i * Y ω ^ i from
        funext fun ω ↦ (ascPochhammer ℝ n).eval_eq_sum_range (Y ω)]
  exact integrable_finsetSum _ fun i _ ↦
    (integrable_pow_of_mem_interior_integrableExpSet hY i).const_mul _
/-- The probabilistic Lah number $L_Y(n, k)$ associated with $Y$ on `(Ω, P)`, defined as the $n$-th
iterated derivative at $0$ of $t \mapsto \frac{1}{k!} (\mathbb{E}[((1 - t)^{-1})^Y] - 1)^k$. -/
noncomputable def probLahNumber (Y : Ω → ℝ) (P : Measure Ω) (n k : ℕ) : ℝ :=
  iteratedDeriv n
    (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) 0

/-- Unfolding identity for `ProbabilityTheory.probLahNumber`. -/
theorem probLahNumber_def (Y : Ω → ℝ) (P : Measure Ω) (n k : ℕ) :
    probLahNumber Y P n k =
      iteratedDeriv n
        (fun t : ℝ ↦ ((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) 0 := rfl

/-- Identically distributed random variables have equal probabilistic Lah numbers. -/
theorem probLahNumber_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → ℝ} {Q : Measure Ω'}
    (h : IdentDistrib Y Z P Q) (n k : ℕ) : probLahNumber Y P n k = probLahNumber Z Q n k := by
  have hint_eq : ∀ t : ℝ,
      (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) = ∫ ω', ((1 - t)⁻¹ : ℝ) ^ (Z ω') ∂Q := fun t ↦
    (h.comp (by fun_prop : Measurable fun y : ℝ ↦ ((1 - t)⁻¹ : ℝ) ^ y)).integral_eq
  simp only [probLahNumber_def, hint_eq]

/-- Base value $L_Y(0, 0) = 1$. -/
@[simp]
theorem probLahNumber_zero_zero (Y : Ω → ℝ) (P : Measure Ω) : probLahNumber Y P 0 0 = 1 := by
  simp [probLahNumber_def]
/-- Boundary vanishing $L_Y(n + 1, 0) = 0$. -/
@[simp]
theorem probLahNumber_succ_zero (Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    probLahNumber Y P (n + 1) 0 = 0 := by simp [probLahNumber_def, iteratedDeriv_const]
/-- Boundary vanishing $L_Y(0, k + 1) = 0$ on a probability space. -/
@[simp]
theorem probLahNumber_zero_succ (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) :
    probLahNumber Y P 0 (k + 1) = 0 := by simp [probLahNumber_def]

section RadiusGen

variable {r : ℝ} (hr0 : 0 < r) (hr : ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * Y ω)) P)
include hr0 hr

/-- Integrability of $((1 - t)^{-1})^Y$ for $|t| < 1 - e^{-r}$ when $\exp(u Y) \in L^1(P)$ on
$(-r, r)$. -/
theorem integrable_inv_one_sub_rpow {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    Integrable (fun ω ↦ ((1 - t)⁻¹ : ℝ) ^ (Y ω)) P := by
  refine (hr (-Real.log (1 - t)) (abs_neg_log_one_sub_lt hr0 ht)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (inv_pos.mpr (one_sub_pos_of_abs_lt_one_sub_exp_neg ht)), Real.log_inv]

/-- Complex holomorphicity of $z \mapsto \mathrm{complexMGF}\, Y\, P\, (-\log(1 - z))$ on
$|z| < 1 - e^{-r}$ whenever $\exp(u Y)$ is integrable for $|u| < r$ ($r > 0$). -/
theorem differentiableOn_complexMGF_neg_clog_one_sub :
    DifferentiableOn ℂ (fun z : ℂ ↦ complexMGF Y P (-Complex.log (1 - z)))
      (Metric.ball 0 (1 - Real.exp (-r))) := by
  have hsub : Metric.ball (0 : ℝ) r ⊆ interior (integrableExpSet Y P) :=
    interior_maximal (fun u hu ↦ hr u (by simpa [Metric.mem_ball, dist_zero_right] using hu))
      Metric.isOpen_ball
  intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
  have hre_pos : 0 < (1 - z).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z, Real.exp_pos (-r)]
  have hslit : 1 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl hre_pos)
  have hnorm_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le hre_pos (Complex.re_le_norm (1 - z))
  have hlog_mem : (-Complex.log (1 - z)).re ∈ interior (integrableExpSet Y P) := by
    apply hsub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, Complex.neg_re, Complex.log_re,
      abs_neg, abs_lt]
    exact ⟨(Real.lt_log_iff_exp_lt hnorm_pos).mpr
        (by linarith [show 1 - ‖z‖ ≤ ‖(1 : ℂ) - z‖ by simpa using norm_sub_norm_le (1 : ℂ) z]),
      (Real.log_lt_iff_lt_exp hnorm_pos).mpr
        (by linarith [show ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ by simpa using norm_sub_le (1 : ℂ) z,
          two_lt_exp_add_exp_neg hr0])⟩
  have hd_inner : DifferentiableAt ℂ (fun w : ℂ ↦ -Complex.log (1 - w)) z :=
    (((by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z).clog hslit).neg).differentiableAt
  exact ((hasDerivAt_complexMGF hlog_mem).differentiableAt.comp z hd_inner).differentiableWithinAt

/-- Convergent rising-factorial moment series on $|t| < 1 - e^{-r}$. -/
theorem hasSum_integral_ascPochhammer_div_factorial {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    HasSum (fun n : ℕ ↦ (∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P) * t ^ n / (n.factorial : ℝ))
      (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) := by
  have hY_meas :=
    aemeasurable_of_mem_interior_integrableExpSet (mem_interior_of_forall_abs_lt hr0 hr)
  have ht1 : |t| < 1 := lt_of_lt_of_le ht (by linarith [Real.exp_pos (-r)])
  have habs_lt : |(|t|)| < 1 - Real.exp (-r) := by simpa using ht
  have habs1 : |(|t|)| < 1 := by simpa using ht1
  let bound : ℕ → Ω → ℝ := fun n ω ↦ (ascPochhammer ℝ n).eval |Y ω| * |t| ^ n / (n.factorial : ℝ)
  have hdom_int : Integrable (fun ω ↦ ((1 - |t|)⁻¹ : ℝ) ^ |Y ω|) P := by
    have hv : |-Real.log (1 - |t|)| < r := abs_neg_log_one_sub_lt hr0 habs_lt
    refine (integrable_exp_mul_abs (hr (-Real.log (1 - |t|)) hv)
      (hr (-(-Real.log (1 - |t|))) (by simpa using hv))).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Real.rpow_def_of_pos (inv_pos.mpr (one_sub_pos_of_abs_lt_one_sub_exp_neg habs_lt)),
      Real.log_inv]
  have hsum := hasSum_integral_of_dominated_convergence bound
    (fun n ↦ ((((ascPochhammer ℝ n).continuous.measurable.comp_aemeasurable hY_meas).mul_const
      (t ^ n)).div_const (n.factorial : ℝ)).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun ω ↦ by
      have hfn : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Function.comp_apply, bound, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, hfn]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_ascPochhammer_eval_le n (Y ω))
          (pow_nonneg (abs_nonneg t) n)) (Nat.cast_nonneg _))
    (ae_of_all _ fun ω ↦ (hasSum_ascPochhammer_eval_div_factorial |Y ω| habs1).summable)
    (hdom_int.congr (ae_of_all _ fun ω ↦
      (hasSum_ascPochhammer_eval_div_factorial |Y ω| habs1).tsum_eq.symm))
    (ae_of_all _ fun ω ↦ hasSum_ascPochhammer_eval_div_factorial (Y ω) ht1)
  exact hsum.congr_fun fun n ↦ by simp only [Function.comp_apply, integral_div, integral_mul_const]

/-- Convergent exponential generating function of `probLahNumber` on $|t| < 1 - e^{-r}$. -/
theorem hasSum_probLahNumber_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    HasSum (fun n : ℕ ↦ probLahNumber Y P n k * t ^ n / (n.factorial : ℝ))
      (((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) := by
  let Ψ : ℂ → ℂ := fun z ↦
    ((k.factorial : ℂ)⁻¹) * (complexMGF Y P (-Complex.log (1 - z)) - 1) ^ k
  have hΨ : DifferentiableOn ℂ Ψ (Metric.ball 0 (1 - Real.exp (-r))) :=
    (differentiableOn_const _).mul (((differentiableOn_complexMGF_neg_clog_one_sub hr0 hr).sub
      (differentiableOn_const (1 : ℂ))).pow k)
  exact hasSum_iteratedDeriv_of_differentiableOn_ball (sub_exp_neg_pos hr0) hΨ
    (fun s hs ↦ by simp [Ψ, complexMGF_neg_clog_one_sub_ofReal hs]) ht

end RadiusGen

/-- Neighborhood exponential generating function for `probLahNumber` under
`0 ∈ interior (integrableExpSet Y P)`. -/
theorem exists_pos_hasSum_probLahNumber_div_factorial (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ R > 0, ∀ k : ℕ, ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦ probLahNumber Y P n k * t ^ n / (n.factorial : ℝ))
        (((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior hY
  exact ⟨1 - Real.exp (-r), sub_exp_neg_pos hr0,
    fun k _ ht ↦ hasSum_probLahNumber_div_factorial hr0 hr k ht⟩

/-- The $n$-th probabilistic Lah–Bell polynomial $B_n^{(L, Y)}(X) \in \mathbb{R}[X]$. -/
noncomputable def probLahBellPoly (Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (probLahNumber Y P n k) * Polynomial.X ^ k
/-- Unfolding identity for `ProbabilityTheory.probLahBellPoly`. -/
theorem probLahBellPoly_def (Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    probLahBellPoly Y P n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (probLahNumber Y P n k) * Polynomial.X ^ k := rfl
/-- Degree-$k$ coefficient of `probLahBellPoly Y P n`. -/
@[simp, grind =]
theorem coeff_probLahBellPoly (Y : Ω → ℝ) (P : Measure Ω) (n k : ℕ) :
    (probLahBellPoly Y P n).coeff k = if k ≤ n then probLahNumber Y P n k else 0 := by
  rw [probLahBellPoly_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]
/-- Evaluation of `probLahBellPoly Y P n` at $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem eval_probLahBellPoly (Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x = ∑ k ∈ Finset.range (n + 1), probLahNumber Y P n k * x ^ k := by
  rw [probLahBellPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp
/-- Base polynomial $B_0^{(L, Y)}(X) = 1$. -/
@[simp]
theorem probLahBellPoly_zero (Y : Ω → ℝ) (P : Measure Ω) : probLahBellPoly Y P 0 = 1 := by
  simp [probLahBellPoly_def]
/-- Identically distributed random variables have equal probabilistic Lah–Bell polynomials. -/
theorem probLahBellPoly_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → ℝ}
    {Q : Measure Ω'} (h : IdentDistrib Y Z P Q) (n : ℕ) :
    probLahBellPoly Y P n = probLahBellPoly Z Q n := by
  simp only [probLahBellPoly_def, probLahNumber_identDistrib h]
end GeneralMeasure

/-! ### Power series, generating functions, and main identities on probability spaces -/

private lemma powerSeries_eq_of_derivative_eq_mul {S₁ S₂ W : PowerSeries ℝ}
    (hd₁ : PowerSeries.derivative S₁ = S₁ * W) (hd₂ : PowerSeries.derivative S₂ = S₂ * W)
    (hc : PowerSeries.coeff 0 S₁ = PowerSeries.coeff 0 S₂) : S₁ = S₂ := by
  have hle : ∀ n : ℕ, ∀ k ≤ n, PowerSeries.coeff k (S₁ - S₂) = 0 := fun n ↦ by
    induction n with
    | zero => intro k hk; rw [Nat.le_zero.mp hk, map_sub, hc, sub_self]
    | succ m ih =>
      intro k hk; rcases Nat.of_le_succ hk with hkm | rfl
      · exact ih k hkm
      · have hdm : PowerSeries.coeff m (PowerSeries.derivative (S₁ - S₂)) =
            PowerSeries.coeff m ((S₁ - S₂) * W) := by rw [map_sub, hd₁, hd₂, sub_mul]
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hdm
        have hrhs : ∑ i ∈ Finset.range (m + 1),
            PowerSeries.coeff i (S₁ - S₂) * PowerSeries.coeff (m - i) W = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), zero_mul]
        rw [hrhs] at hdm
        exact (mul_eq_zero.mp hdm).resolve_right (by positivity : ((m : ℝ) + 1) ≠ 0)
  ext n; exact sub_eq_zero.mp (hle n n le_rfl)
private lemma derivative_taylorSeries_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    PowerSeries.derivative (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_succ', Nat.factorial_succ]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn1, hnf]
private lemma taylorSeries_exp_comp_eq_subst {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (hh0 : h 0 = 0) :
    TauCeti.taylorSeries (fun t : ℝ ↦ Real.exp (h t)) 0 =
      (PowerSeries.exp ℝ).subst (TauCeti.taylorSeries h 0) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (h t)
  have hF : AnalyticAt ℝ F 0 := hh.rexp'
  have hH0 : PowerSeries.constantCoeff (TauCeti.taylorSeries h 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hh.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_zero, hh0, Nat.factorial_zero,
      Nat.cast_one, div_one]
  have hderiv_ev : deriv F =ᶠ[𝓝 0] F * deriv h := by
    filter_upwards [hh.eventually_analyticAt] with t ht
    simp only [F, Pi.mul_apply]; exact ht.differentiableAt.hasDerivAt.exp.deriv
  have hd₁ : PowerSeries.derivative (TauCeti.taylorSeries F 0) =
      TauCeti.taylorSeries F 0 * PowerSeries.derivative (TauCeti.taylorSeries h 0) := by
    rw [derivative_taylorSeries_zero hF, TauCeti.taylorSeries_congr hderiv_ev,
      TauCeti.taylorSeries_mul hF hh.deriv, derivative_taylorSeries_zero hh]
  have hd₂ : PowerSeries.derivative ((PowerSeries.exp ℝ).subst (TauCeti.taylorSeries h 0)) =
      (PowerSeries.exp ℝ).subst (TauCeti.taylorSeries h 0) *
        PowerSeries.derivative (TauCeti.taylorSeries h 0) := by
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hH0),
      PowerSeries.derivative_exp]
  have hc1 : PowerSeries.coeff 0 (TauCeti.taylorSeries F 0) = 1 := by
    rw [hF.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_zero]; simp [F, hh0]
  have hc2 : PowerSeries.coeff 0 ((PowerSeries.exp ℝ).subst (TauCeti.taylorSeries h 0)) = 1 := by
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hH0 0]
    simp [PowerSeries.coeff_exp]
  exact powerSeries_eq_of_derivative_eq_mul hd₁ hd₂ (hc1.trans hc2.symm)
private lemma coeff_pow_eq_sum_choose_neg_one_pow (G : PowerSeries ℝ) (n k : ℕ) :
    PowerSeries.coeff n (G ^ k) = ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) * PowerSeries.coeff n ((1 + G) ^ l) := by
  have hG : G = (1 + G) + (-1 : PowerSeries ℝ) := by abel
  conv_lhs => rw [hG, add_pow]
  rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (1 + G) ^ l * (-1 : PowerSeries ℝ) ^ (k - l) * (k.choose l : PowerSeries ℝ) =
      PowerSeries.C ((k.choose l : ℝ) * (-1 : ℝ) ^ (k - l)) * (1 + G) ^ l := by
    rw [map_mul, map_natCast, map_pow, map_neg, map_one, mul_right_comm, mul_comm _ ((1 + G) ^ l),
      mul_assoc]
  rw [hterm, PowerSeries.coeff_C_mul]
private lemma coeff_one_add_pow_eq_sum_choose (G : PowerSeries ℝ) (n k : ℕ) :
    PowerSeries.coeff n ((1 + G) ^ k) =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * PowerSeries.coeff n (G ^ m) := by
  rw [add_comm (1 : PowerSeries ℝ) G, add_pow, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, ← map_natCast PowerSeries.C (k.choose m), mul_comm (G ^ m),
    PowerSeries.coeff_C_mul]
private lemma subst_rescale_exp_eq_subst_C_mul {G : PowerSeries ℝ}
    (hG0 : PowerSeries.constantCoeff G = 0) (a : ℝ) :
    (PowerSeries.rescale a (PowerSeries.exp ℝ)).subst G =
      (PowerSeries.exp ℝ).subst (PowerSeries.C a * G) := by
  have haG0 : PowerSeries.constantCoeff (PowerSeries.C a * G) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hG0, mul_zero]
  ext m
  rw [PowerSeries.coeff_subst_eq_sum_range _ hG0 m, PowerSeries.coeff_subst_eq_sum_range _ haG0 m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_rescale, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  simp [smul_eq_mul, mul_assoc, mul_left_comm]
private lemma derivative_subst_exp_C_mul {G : PowerSeries ℝ}
    (hG0 : PowerSeries.constantCoeff G = 0) (x : ℝ) :
    PowerSeries.derivative ((PowerSeries.exp ℝ).subst (PowerSeries.C x * G)) =
      PowerSeries.C x *
        (PowerSeries.derivative G * (PowerSeries.exp ℝ).subst (PowerSeries.C x * G)) := by
  have hxG0 : PowerSeries.constantCoeff (PowerSeries.C x * G) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hG0, mul_zero]
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hxG0),
    PowerSeries.derivative_exp,
    show PowerSeries.C x * G = x • G from (PowerSeries.smul_eq_C_mul G x).symm,
    Derivation.map_smul, PowerSeries.smul_eq_C_mul (PowerSeries.derivative G) x,
    PowerSeries.smul_eq_C_mul, mul_comm _ (PowerSeries.C x * PowerSeries.derivative G), mul_assoc]
private lemma hasSum_pow_div_factorial_mul_descPochhammer (m : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) * (descPochhammer ℝ m).eval (k : ℝ))
      (Real.exp x * x ^ m) := by
  have hexp : HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hshift : HasSum (fun j : ℕ ↦ x ^ (j + m) / ((j + m).factorial : ℝ) *
      (descPochhammer ℝ m).eval ((j + m : ℕ) : ℝ)) (Real.exp x * x ^ m) := by
    refine (hexp.mul_right (x ^ m)).congr_fun fun j ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial]
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
    rw [Nat.add_sub_cancel] at h1
    have hfacR : (((j + m).descFactorial m : ℝ) * (j.factorial : ℝ)) =
        ((j + m).factorial : ℝ) := by
      exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose]; linarith :
        (j + m).descFactorial m * j.factorial = (j + m).factorial)
    have hjm0 : ((j + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + m))
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [pow_add]; field_simp [hjm0, hj0]; rw [← hfacR]; ring
  have hzero : ∑ i ∈ Finset.range m,
      x ^ i / (i.factorial : ℝ) * (descPochhammer ℝ m).eval (i : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [descPochhammer_eval_natCast_of_lt (Finset.mem_range.mp hi), mul_zero]
  rwa [← hasSum_nat_add_iff' m, hzero, sub_zero]
private lemma factorial_mul_inv_mul_div_sub {n k : ℕ} (hkn : k ≤ n) (a b : ℝ) :
    (n.factorial : ℝ) * (((k.factorial : ℝ)⁻¹ * a) * (b / ((n - k).factorial : ℝ))) =
      (n.choose k : ℝ) * a * b := by
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← hch]; field_simp [hkf, hnkf]

section ProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

section InteriorMGF

variable (hY : 0 ∈ interior (integrableExpSet Y P))
include hY

private lemma hasFPowerSeriesAt_integral_inv_one_sub_rpow_sub_one :
    HasFPowerSeriesAt (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n = 0 then 0 else ((n.factorial : ℝ)⁻¹) * ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P) 0 := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior hY
  have hR := sub_exp_neg_pos hr0
  let c : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else ((n.factorial : ℝ)⁻¹) * ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P
  have hrad : ENNReal.ofReal (1 - Real.exp (-r)) ≤
      (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
    have hr'_abs : |(r' : ℝ)| < 1 - Real.exp (-r) := by
      rw [abs_of_nonneg r'.coe_nonneg]; exact ENNReal.coe_lt_ofReal.mp hr'
    have hr_absY : ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * |Y ω|)) P := fun u hu ↦
      integrable_exp_mul_abs (hr u hu) (hr (-u) (by simpa using hu))
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg n)) (fun n ↦ ?_)
      (hasSum_integral_ascPochhammer_div_factorial hr0 hr_absY hr'_abs).summable
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c]
    · have hfn : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [c, hn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_inv, hfn]
      have hint_abs : |∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P| ≤
          ∫ ω, (ascPochhammer ℝ n).eval |Y ω| ∂P :=
        abs_integral_le_integral_abs.trans <| integral_mono (integrable_ascPochhammer_eval hY n).abs
          (integrable_ascPochhammer_eval (mem_interior_of_forall_abs_lt hr0 hr_absY) n)
          fun ω ↦ abs_ascPochhammer_eval_le n (Y ω)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (pow_nonneg r'.coe_nonneg n)).trans_eq (by ring)
  refine ⟨ENNReal.ofReal (1 - Real.exp (-r)),
    { r_le := hrad, r_pos := ENNReal.ofReal_pos.mpr hR, hasSum := fun {t} ht ↦ ?_ }⟩
  have htabs : |t| < 1 - Real.exp (-r) := by
    rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hR] at ht
  have hmain := (hasSum_integral_ascPochhammer_div_factorial hr0 hr htabs).sub
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  rw [zero_add]; refine hmain.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]; ring

/-- Real analyticity at $0$ of $t \mapsto \int ((1 - t)^{-1})^Y \,\mathrm{d}P - 1$. -/
theorem analyticAt_integral_inv_one_sub_rpow_sub_one :
    AnalyticAt ℝ (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 :=
  (hasFPowerSeriesAt_integral_inv_one_sub_rpow_sub_one hY).analyticAt
/-- Formal Taylor series at $0$ of $t \mapsto \int ((1 - t)^{-1})^Y \,\mathrm{d}P - 1$. -/
theorem taylorSeries_integral_inv_one_sub_rpow_sub_one :
    TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0 =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else ((n.factorial : ℝ)⁻¹) * ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P := by
  ext n; rw [(hasFPowerSeriesAt_integral_inv_one_sub_rpow_sub_one hY).coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
private lemma constantCoeff_mgfSubOneTaylor :
    PowerSeries.constantCoeff (mgfSubOneTaylor Y P) = 0 := by
  rw [mgfSubOneTaylor_def, taylorSeries_integral_inv_one_sub_rpow_sub_one hY,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
/-- Formal exponential generating series of `probLahNumber Y P · k` via `TauCeti.taylorSeries`. -/
theorem probLahNumber_egf_eq_taylorSeries (k : ℕ) :
    PowerSeries.mk (fun n ↦ probLahNumber Y P n k / (n.factorial : ℝ)) =
      ((k.factorial : ℝ)⁻¹) •
        (TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0) ^ k := by
  let g : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1
  have hg : AnalyticAt ℝ g 0 := analyticAt_integral_inv_one_sub_rpow_sub_one hY
  let fk : ℝ → ℝ := (fun _ ↦ ((k.factorial : ℝ)⁻¹)) * g ^ k
  have hfk : AnalyticAt ℝ fk 0 := analyticAt_const.mul (hg.pow k)
  have hts : TauCeti.taylorSeries fk 0 =
      ((k.factorial : ℝ)⁻¹) • (TauCeti.taylorSeries g 0) ^ k := by
    rw [TauCeti.taylorSeries_mul analyticAt_const (hg.pow k), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hg k, PowerSeries.smul_eq_C_mul]
  rw [← hts]; ext n
  rw [PowerSeries.coeff_mk, hfk.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars]; rfl
/-- Coefficient formula expressing `probLahNumber Y P n k` via `TauCeti.taylorSeries`. -/
theorem probLahNumber_eq_coeff_taylorSeries (n k : ℕ) :
    probLahNumber Y P n k = (n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹) * PowerSeries.coeff n
      ((TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0) ^ k) := by
  have h := congrArg (PowerSeries.coeff n) (probLahNumber_egf_eq_taylorSeries hY k)
  rw [PowerSeries.coeff_mk, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul,
    div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)] at h
  linarith
/-- Probabilistic Lah numbers vanish above the main diagonal ($n < k$). -/
theorem probLahNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : probLahNumber Y P n k = 0 := by
  rw [probLahNumber_eq_coeff_taylorSeries hY n k, ← mgfSubOneTaylor_def,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_mgfSubOneTaylor hY),
    ordBellPoly_eq_zero_of_lt h, mul_zero]
/-- Diagonal evaluation $L_Y(n, n) = (\mathbb{E}[Y])^n$. -/
theorem probLahNumber_self (n : ℕ) : probLahNumber Y P n n = (∫ ω, Y ω ∂P) ^ n := by
  have hc1 : PowerSeries.coeff 1 (mgfSubOneTaylor Y P) = ∫ ω, Y ω ∂P := by
    rw [mgfSubOneTaylor_def, taylorSeries_integral_inv_one_sub_rpow_sub_one hY,
      PowerSeries.coeff_mk]; simp
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [probLahNumber_eq_coeff_taylorSeries hY n n, ← mgfSubOneTaylor_def, mul_inv_cancel₀ hn0,
    one_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_mgfSubOneTaylor hY),
    ordBellPoly_self, hc1]
/-- First-column evaluation $L_Y(n, 1) = \mathbb{E}[\langle Y \rangle_n]$ for $n \ge 1$. -/
theorem probLahNumber_one_right {n : ℕ} (hn : 1 ≤ n) :
    probLahNumber Y P n 1 = ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂P := by
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [probLahNumber_eq_coeff_taylorSeries hY n 1, ← mgfSubOneTaylor_def,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_mgfSubOneTaylor hY),
    ordBellPoly_one hn, mgfSubOneTaylor_def, taylorSeries_integral_inv_one_sub_rpow_sub_one hY,
    PowerSeries.coeff_mk]
  simp [hn_ne, mul_inv_cancel_left₀ hn0]
section PartialSums
variable {Y_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun Y_seq P)
  (h_ident : ∀ j, IdentDistrib (Y_seq j) Y P P)
include h_indep h_ident

private lemma integral_ascPochhammer_partialSum_eq_factorial_mul_coeff (l n : ℕ) :
    ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range l, Y_seq j ω) ∂P =
      (n.factorial : ℝ) * PowerSeries.coeff n ((1 + mgfSubOneTaylor Y P) ^ l) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior hY
  have hmeas : ∀ j ∈ Finset.range l, AEMeasurable (Y_seq j) P :=
    fun j _ ↦ (h_ident j).aemeasurable_fst
  have hmgf_eq : ∀ j, mgf (Y_seq j) P = mgf Y P := fun j ↦ mgf_congr_identDistrib (h_ident j)
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range l, Y_seq j ω
  have hS_int : 0 ∈ interior (integrableExpSet S P) :=
    mem_interior_of_forall_abs_lt hr0 fun u hu ↦
      h_indep.integrable_exp_mul_sum_of_aemeasurable hmeas fun j _ ↦ by
        rw [← mgf_pos_iff, hmgf_eq j]; exact mgf_pos (hr u hu)
  let g : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1
  let gS : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (S ω) ∂P) - 1
  have hg : AnalyticAt ℝ g 0 := analyticAt_integral_inv_one_sub_rpow_sub_one hY
  have hgS : AnalyticAt ℝ gS 0 := analyticAt_integral_inv_one_sub_rpow_sub_one hS_int
  have hev : (fun _ : ℝ ↦ (1 : ℝ)) + gS =ᶠ[𝓝 0] ((fun _ : ℝ ↦ (1 : ℝ)) + g) ^ l := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const :
      IsOpen {t : ℝ | |t| < 1 - Real.exp (-r)}).mem_nhds (by simpa using sub_exp_neg_pos hr0)]
      with t ht
    simp only [Pi.add_apply, Pi.pow_apply, g, gS, add_sub_cancel]
    rw [integral_inv_one_sub_rpow_eq_mgf ht, integral_inv_one_sub_rpow_eq_mgf ht,
      h_indep.mgf_sum_of_aemeasurable hmeas]; simp [hmgf_eq]
  have hts : 1 + TauCeti.taylorSeries gS 0 = (1 + mgfSubOneTaylor Y P) ^ l := by
    have h1 := TauCeti.taylorSeries_congr hev
    rwa [TauCeti.taylorSeries_add analyticAt_const hgS,
      TauCeti.taylorSeries_pow (analyticAt_const.add hg) l,
      TauCeti.taylorSeries_add analyticAt_const hg,
      TauCeti.taylorSeries_const, map_one, ← mgfSubOneTaylor_def] at h1
  rw [← hts, map_add, taylorSeries_integral_inv_one_sub_rpow_sub_one hS_int,
    PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [S, hn, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
      (n.factorial : ℝ) ≠ 0)]
private lemma sum_choose_neg_one_pow_integral_ascPochhammer_partialSum (n k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
        ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range l, Y_seq j ω) ∂P =
      (n.factorial : ℝ) * PowerSeries.coeff n (mgfSubOneTaylor Y P ^ k) := by
  rw [coeff_pow_eq_sum_choose_neg_one_pow (mgfSubOneTaylor Y P) n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_ascPochhammer_partialSum_eq_factorial_mul_coeff hY h_indep h_ident l n]; ring

/-- Alternating binomial expression for `probLahNumber Y P n k` ($k \le n$) in terms of
rising-factorial moments of partial sums $S_l = \sum_{j < l} Y_j$ of independent copies of $Y$. -/
theorem probLahNumber_eq_sum_ascPochhammer_partialSum {n k : ℕ} (hkn : k ≤ n) :
    probLahNumber Y P n k = ((k.factorial : ℝ)⁻¹) * ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
        ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range l, Y_seq j ω) ∂P := by
  rw [← Nat.sub_add_cancel hkn,
    sum_choose_neg_one_pow_integral_ascPochhammer_partialSum hY h_indep h_ident (n - k + k) k,
    probLahNumber_eq_coeff_taylorSeries hY (n - k + k) k, ← mgfSubOneTaylor_def]; ring

/-- Unconditional alternating binomial expression for `probLahNumber Y P n k`. -/
theorem probLahNumber_eq_sum_ascPochhammer_partialSum_all (n k : ℕ) :
    probLahNumber Y P n k = ((k.factorial : ℝ)⁻¹) * ∑ l ∈ Finset.range (k + 1),
      (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) *
        ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range l, Y_seq j ω) ∂P := by
  rcases le_or_gt k n with hkn | hlt
  · exact probLahNumber_eq_sum_ascPochhammer_partialSum hY h_indep h_ident hkn
  · rw [probLahNumber_eq_zero_of_lt hY hlt,
      sum_choose_neg_one_pow_integral_ascPochhammer_partialSum hY h_indep h_ident n k,
      PowerSeries.coeff_pow_of_constantCoeff_eq_zero (constantCoeff_mgfSubOneTaylor hY),
      ordBellPoly_eq_zero_of_lt hlt, mul_zero, mul_zero]
/-- Dual falling-factorial expansion $\mathbb{E}[\langle S_k \rangle_n] = \sum_{m=0}^n (k)_m
L_Y(n, m)$. -/
theorem integral_ascPochhammer_partialSum_eq_sum_probLahNumber (n k : ℕ) :
    ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range k, Y_seq j ω) ∂P =
      ∑ m ∈ Finset.range (n + 1), (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m := by
  rw [integral_ascPochhammer_partialSum_eq_factorial_mul_coeff hY h_indep h_ident k n,
    coeff_one_add_pow_eq_sum_choose (mgfSubOneTaylor Y P) n k, Finset.mul_sum]
  have hterm : ∀ m : ℕ,
      (n.factorial : ℝ) * ((k.choose m : ℝ) * PowerSeries.coeff n (mgfSubOneTaylor Y P ^ m)) =
        (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m := fun m ↦ by
    rw [probLahNumber_eq_coeff_taylorSeries hY n m, ← mgfSubOneTaylor_def,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast; field_simp [hm0]
  simp_rw [hterm]
  have hsub_k : ∑ m ∈ Finset.range (k + 1),
      (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m =
      ∑ m ∈ Finset.range (max k n + 1),
        (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmk ↦ by
      rw [descPochhammer_eval_natCast_of_lt (by simp only [Finset.mem_range, not_lt] at hmk; omega),
        zero_mul]
  have hsub_n : ∑ m ∈ Finset.range (n + 1),
      (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m =
      ∑ m ∈ Finset.range (max k n + 1),
        (descPochhammer ℝ m).eval (k : ℝ) * probLahNumber Y P n m :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hmn ↦ by
      rw [probLahNumber_eq_zero_of_lt hY (by simp only [Finset.mem_range, not_lt] at hmn; omega),
        mul_zero]
  exact hsub_k.trans hsub_n.symm
/-- Dobinski-like convergent series `HasSum` for `probLahBellPoly`. -/
theorem hasSum_ascPochhammer_partialSum_div_factorial (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ) *
        ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range k, Y_seq j ω) ∂P)
      (Real.exp x * (probLahBellPoly Y P n).eval x) := by
  have hsum := hasSum_sum (s := Finset.range (n + 1)) fun m _ ↦
    (hasSum_pow_div_factorial_mul_descPochhammer m x).mul_right (probLahNumber Y P n m)
  have hrhs : ∑ m ∈ Finset.range (n + 1), (Real.exp x * x ^ m) * probLahNumber Y P n m =
      Real.exp x * (probLahBellPoly Y P n).eval x := by
    rw [eval_probLahBellPoly, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrhs] at hsum; refine hsum.congr_fun fun k ↦ ?_
  rw [integral_ascPochhammer_partialSum_eq_sum_probLahNumber hY h_indep h_ident n k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- Dobinski-like formula $B_n^{(L, Y)}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{x^k}{k!}
\mathbb{E}[\langle S_k \rangle_n]$. -/
theorem eval_probLahBellPoly_eq_exp_neg_mul_tsum (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P n).eval x = Real.exp (-x) * ∑' k : ℕ, x ^ k / (k.factorial : ℝ) *
      ∫ ω, (ascPochhammer ℝ n).eval (∑ j ∈ Finset.range k, Y_seq j ω) ∂P := by
  rw [(hasSum_ascPochhammer_partialSum_div_factorial hY h_indep h_ident n x).tsum_eq,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end PartialSums

/-- Formal exponential generating series of `(probLahBellPoly Y P ·).eval x` via substitution into
`PowerSeries.exp ℝ`. -/
theorem probLahBellPoly_egf_eq_subst_exp (x : ℝ) :
    PowerSeries.mk (fun n ↦ (probLahBellPoly Y P n).eval x / (n.factorial : ℝ)) =
      (PowerSeries.exp ℝ).subst (PowerSeries.C x *
        TauCeti.taylorSeries (fun t : ℝ ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) 0) := by
  rw [← mgfSubOneTaylor_def]
  have hxG0 : PowerSeries.constantCoeff (PowerSeries.C x * mgfSubOneTaylor Y P) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_mgfSubOneTaylor hY, mul_zero]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ) hxG0 n,
    eval_probLahBellPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, mul_pow, ← map_pow,
    PowerSeries.coeff_C_mul, probLahNumber_eq_coeff_taylorSeries hY n k, ← mgfSubOneTaylor_def,
    Rat.smul_def, smul_eq_mul]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn0]

/-- Recurrence relation
$B_{n+1}^{(L, Y)}(x) = x \sum_{k=0}^n \binom{n}{k} \mathbb{E}[\langle Y \rangle_{k+1}]
B_{n-k}^{(L, Y)}(x)$. -/
theorem eval_probLahBellPoly_succ (n : ℕ) (x : ℝ) :
    (probLahBellPoly Y P (n + 1)).eval x = x * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (∫ ω, (ascPochhammer ℝ (k + 1)).eval (Y ω) ∂P) *
        (probLahBellPoly Y P (n - k)).eval x := by
  let B := PowerSeries.mk (fun m ↦ (probLahBellPoly Y P m).eval x / (m.factorial : ℝ))
  have hB : B = (PowerSeries.exp ℝ).subst (PowerSeries.C x * mgfSubOneTaylor Y P) := by
    rw [mgfSubOneTaylor_def, ← probLahBellPoly_egf_eq_subst_exp hY x]
  have hdB : PowerSeries.derivative B =
      PowerSeries.C x * (PowerSeries.derivative (mgfSubOneTaylor Y P) * B) := by
    rw [hB]; exact derivative_subst_exp_C_mul (constantCoeff_mgfSubOneTaylor hY) x
  have hc := congrArg (PowerSeries.coeff n) hdB
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hlhs : (probLahBellPoly Y P (n + 1)).eval x / ((n + 1).factorial : ℝ) * ((n : ℝ) + 1) =
      (probLahBellPoly Y P (n + 1)).eval x / (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; field_simp [hn1, hnf]
  rw [hlhs, div_eq_iff hnf, mul_assoc, mul_comm _ (n.factorial : ℝ), Finset.mul_sum] at hc
  rw [hc]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdG : PowerSeries.coeff k (PowerSeries.derivative (mgfSubOneTaylor Y P)) =
      ((k.factorial : ℝ)⁻¹) * ∫ ω, (ascPochhammer ℝ (k + 1)).eval (Y ω) ∂P := by
    rw [PowerSeries.coeff_derivative, mgfSubOneTaylor_def,
      taylorSeries_integral_inv_one_sub_rpow_sub_one hY, PowerSeries.coeff_mk, Nat.factorial_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; field_simp [hk1, hkf]
  rw [hdG, PowerSeries.coeff_mk,
    factorial_mul_inv_mul_div_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Binomial convolution identity
$B_n^{(L, Y)}(x + y) = \sum_{k=0}^n \binom{n}{k} B_k^{(L, Y)}(x) B_{n-k}^{(L, Y)}(y)$. -/
theorem eval_probLahBellPoly_add (n : ℕ) (x y : ℝ) :
    (probLahBellPoly Y P n).eval (x + y) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (probLahBellPoly Y P k).eval x *
        (probLahBellPoly Y P (n - k)).eval y := by
  have hG0 := constantCoeff_mgfSubOneTaylor hY
  have hresc : ∀ a : ℝ,
      (PowerSeries.rescale a (PowerSeries.exp ℝ)).subst (mgfSubOneTaylor Y P) =
        PowerSeries.mk (fun m ↦ (probLahBellPoly Y P m).eval a / (m.factorial : ℝ)) := fun a ↦ by
    rw [subst_rescale_exp_eq_subst_C_mul hG0 a, mgfSubOneTaylor_def,
      probLahBellPoly_egf_eq_subst_exp hY a]
  have hmul := congrArg (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hG0))
    (PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) x y)
  rw [map_mul] at hmul; simp only [PowerSeries.coe_substAlgHom] at hmul
  rw [hresc x, hresc y, hresc (x + y)] at hmul
  have hc := congrArg (PowerSeries.coeff n) hmul.symm
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hnf, mul_comm _ (n.factorial : ℝ), Finset.mul_sum] at hc
  rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, div_eq_inv_mul ((probLahBellPoly Y P k).eval x),
    factorial_mul_inv_mul_div_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Higher-order derivative formula ($k \le n$):
$\frac{\mathrm{d}^k}{\mathrm{d}x^k} B_n^{(L, Y)}(x) =
k! \sum_{j=0}^{n - k} \binom{n}{j} B_j^{(L, Y)}(x) L_Y(n - j, k)$. -/
theorem iteratedDeriv_eval_probLahBellPoly {n k : ℕ} (hkn : k ≤ n) (x : ℝ) :
    iteratedDeriv k (fun y ↦ (probLahBellPoly Y P n).eval y) x =
      (k.factorial : ℝ) * ∑ j ∈ Finset.range (n - k + 1),
        (n.choose j : ℝ) * (probLahBellPoly Y P j).eval x * probLahNumber Y P (n - j) k := by
  have hshift := congrFun
    (iteratedDeriv_comp_const_add k (fun y ↦ (probLahBellPoly Y P n).eval y) x) 0
  rw [add_zero] at hshift; rw [← hshift]
  have hfun : (fun u : ℝ ↦ (probLahBellPoly Y P n).eval (x + u)) =
      fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (probLahBellPoly Y P j).eval x) *
        ∑ m ∈ Finset.range (n - j + 1), probLahNumber Y P (n - j) m * u ^ m := by
    ext u; rw [eval_probLahBellPoly_add hY n x u]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_probLahBellPoly Y P (n - j) u]
  have hcont_inner : ∀ j, ContDiffAt ℝ k
      (fun u : ℝ ↦ ∑ m ∈ Finset.range (n - j + 1), probLahNumber Y P (n - j) m * u ^ m) 0 :=
    fun j ↦ ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_id.pow m)
  rw [hfun, iteratedDeriv_fun_sum fun j _ ↦ contDiffAt_const.mul (hcont_inner j)]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      iteratedDeriv k
        (fun u : ℝ ↦ ((n.choose j : ℝ) * (probLahBellPoly Y P j).eval x) *
          ∑ m ∈ Finset.range (n - j + 1), probLahNumber Y P (n - j) m * u ^ m) 0 =
        if j ≤ n - k then (k.factorial : ℝ) *
          ((n.choose j : ℝ) * (probLahBellPoly Y P j).eval x * probLahNumber Y P (n - j) k)
        else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_id.pow m)]
    have hpow : ∀ m, iteratedDeriv k (fun u : ℝ ↦ probLahNumber Y P (n - j) m * u ^ m) 0 =
        if k = m then probLahNumber Y P (n - j) k * (k.factorial : ℝ) else 0 := fun m ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with hkm; · subst hkm; rfl
      · simp
    simp_rw [hpow]; simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
    have hiff : k ≤ n - j ↔ j ≤ n - k := by
      rw [Nat.le_sub_iff_add_le hjn, Nat.le_sub_iff_add_le hkn, add_comm]
    by_cases hjk : j ≤ n - k
    · have hknj : k ≤ n - j := hiff.mpr hjk; simp only [hknj, hjk, ↓reduceIte]; ring
    · have hknj : ¬ k ≤ n - j := mt hiff.mp hjk; simp only [hknj, hjk, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n k)))]
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte]
  · intro j _ hjnk
    have hjk : ¬ j ≤ n - k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hjnk
    simp only [hjk, ↓reduceIte]

/-- First-derivative formula ($n \ge 1$):
$\frac{\mathrm{d}}{\mathrm{d}x} B_n^{(L, Y)}(x) =
\sum_{j=0}^{n - 1} \binom{n}{j} \mathbb{E}[\langle Y \rangle_{n - j}] B_j^{(L, Y)}(x)$. -/
theorem deriv_eval_probLahBellPoly {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (fun y ↦ (probLahBellPoly Y P n).eval y) x = ∑ j ∈ Finset.range n,
      (n.choose j : ℝ) * (∫ ω, (ascPochhammer ℝ (n - j)).eval (Y ω) ∂P) *
        (probLahBellPoly Y P j).eval x := by
  rw [← iteratedDeriv_one, iteratedDeriv_eval_probLahBellPoly hY hn x,
    Nat.sub_add_cancel hn, Nat.factorial_one, Nat.cast_one, one_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [probLahNumber_one_right hY (by omega : 1 ≤ n - j)]; ring

end InteriorMGF

section RadiusProb
variable {r : ℝ} (hr0 : 0 < r) (hr : ∀ u, |u| < r → Integrable (fun ω ↦ Real.exp (u * Y ω)) P)
include hr0 hr
/-- Shifted convergent exponential generating function of `probLahNumber` on $|t| < 1 - e^{-r}$. -/
theorem hasSum_probLahNumber_add_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    HasSum (fun n : ℕ ↦ probLahNumber Y P (n + k) k * t ^ (n + k) / ((n + k).factorial : ℝ))
      (((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) := by
  have hsum := hasSum_probLahNumber_div_factorial hr0 hr k ht
  have hzero : ∑ i ∈ Finset.range k, probLahNumber Y P i k * t ^ i / (i.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [probLahNumber_eq_zero_of_lt (mem_interior_of_forall_abs_lt hr0 hr)
        (Finset.mem_range.mp hi), zero_mul, zero_div]
  rwa [← hasSum_nat_add_iff' k, hzero, sub_zero] at hsum
/-- Convergent exponential generating function of `probLahBellPoly` on $|t| < 1 - e^{-r}$. -/
theorem hasSum_probLahBellPoly_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    HasSum (fun n : ℕ ↦ (probLahBellPoly Y P n).eval x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1))) := by
  have h0_int := mem_interior_of_forall_abs_lt hr0 hr
  let g : ℝ → ℝ := fun t ↦ (∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (x * g t)
  let Ψ : ℂ → ℂ := fun z ↦ Complex.exp ((x : ℂ) * (complexMGF Y P (-Complex.log (1 - z)) - 1))
  have hΨ : DifferentiableOn ℂ Ψ (Metric.ball 0 (1 - Real.exp (-r))) :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const (x : ℂ)).mul
      ((differentiableOn_complexMGF_neg_clog_one_sub hr0 hr).sub (differentiableOn_const 1)))
  have hsum := hasSum_iteratedDeriv_of_differentiableOn_ball (sub_exp_neg_pos hr0) hΨ
    (fun s hs ↦ by
      dsimp only [Ψ, ψ, g]
      rw [complexMGF_neg_clog_one_sub_ofReal hs, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, Complex.ofReal_exp]) ht
  have hg := analyticAt_integral_inv_one_sub_rpow_sub_one h0_int
  have hxg : AnalyticAt ℝ (fun s : ℝ ↦ x * g s) 0 := analyticAt_const.mul hg
  have hψ_an : AnalyticAt ℝ ψ 0 := hxg.rexp'
  have hts_xg : TauCeti.taylorSeries (fun s : ℝ ↦ x * g s) 0 =
      PowerSeries.C x * TauCeti.taylorSeries g 0 := by
    change TauCeti.taylorSeries ((fun _ : ℝ ↦ x) * g) 0 = _
    rw [TauCeti.taylorSeries_mul analyticAt_const hg, TauCeti.taylorSeries_const]
  have hts_ψ : TauCeti.taylorSeries ψ 0 =
      PowerSeries.mk (fun n ↦ (probLahBellPoly Y P n).eval x / (n.factorial : ℝ)) := by
    rw [probLahBellPoly_egf_eq_subst_exp h0_int x, ← hts_xg]
    exact taylorSeries_exp_comp_eq_subst hxg (by simp [g])
  refine hsum.congr_fun fun n ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) hts_ψ
  rw [hψ_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_mk] at hc
  rw [(div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
    (n.factorial : ℝ) ≠ 0)).mp hc]
/-- `tsum` exponential generating function of `probLahBellPoly` on $|t| < 1 - e^{-r}$. -/
theorem tsum_probLahBellPoly_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1 - Real.exp (-r)) :
    Real.exp (x * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1)) =
      ∑' n : ℕ, (probLahBellPoly Y P n).eval x * t ^ n / (n.factorial : ℝ) :=
  (hasSum_probLahBellPoly_div_factorial hr0 hr x ht).tsum_eq.symm
end RadiusProb
/-- Shifted neighborhood exponential generating function for `probLahNumber`. -/
theorem exists_pos_hasSum_probLahNumber_add_div_factorial
    (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ R > 0, ∀ k : ℕ, ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦ probLahNumber Y P (n + k) k * t ^ (n + k) / ((n + k).factorial : ℝ))
        (((k.factorial : ℝ)⁻¹) * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1) ^ k) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior hY
  exact ⟨1 - Real.exp (-r), sub_exp_neg_pos hr0,
    fun k _ ht ↦ hasSum_probLahNumber_add_div_factorial hr0 hr k ht⟩
/-- Neighborhood exponential generating function for `probLahBellPoly`. -/
theorem exists_pos_hasSum_probLahBellPoly_div_factorial
    (hY : 0 ∈ interior (integrableExpSet Y P)) :
    ∃ R > 0, ∀ x : ℝ, ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦ (probLahBellPoly Y P n).eval x * t ^ n / (n.factorial : ℝ))
        (Real.exp (x * ((∫ ω, ((1 - t)⁻¹ : ℝ) ^ (Y ω) ∂P) - 1))) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_integrable_exp_of_mem_interior hY
  exact ⟨1 - Real.exp (-r), sub_exp_neg_pos hr0,
    fun x _ ht ↦ hasSum_probLahBellPoly_div_factorial hr0 hr x ht⟩
end ProbabilityMeasure
end Papers.arxiv_2406_01200
