module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Concentration Results, Technical Inequalities, and Asymptotic Bounds (`arXiv:2404.10148v1`)

This module formalizes the concentration theory and technical calculus lemmas of Appendix A.5,
the dot-product bound comparisons of §A.3.4, and the asymptotic dimension ratio analysis of
§A.4.5 of *Node Similarities under Random Projections: Limits and Pathological Cases*
(`arXiv:2404.10148v1`).

## Main declarations

* `Papers.«arxiv-2404.10148».lemma_improvementExponential`: rational lower bound on
  `1 + s - √(1 + 2s)` for `s ≥ 0`.
* `Papers.«arxiv-2404.10148».lemma_inequality1_nonneg`,
  `Papers.«arxiv-2404.10148».lemma_inequality1_nonpos`,
  `Papers.«arxiv-2404.10148».lemma_inequality1`: quadratic upper bounds on `-log (1 - s) - s`.
* `Papers.«arxiv-2404.10148».lemma_variationalCalculus`: Legendre–Fenchel maximizer on `(0, c⁻¹)`.
* `Papers.«arxiv-2404.10148».hasSubGammaMGF_of_log_mgf_le`,
  `Papers.«arxiv-2404.10148».thm_subgamma`,
  `Papers.«arxiv-2404.10148».hasSubGammaMGF_zero_of_log_mgf_le`,
  `Papers.«arxiv-2404.10148».thm_subgaussian_of_subgamma_zero`: sub-gamma and sub-Gaussian
  tail bounds via `HasSubGammaMGF`.
* `Papers.«arxiv-2404.10148».propo_gammaTails`,
  `Papers.«arxiv-2404.10148».hasSubGammaMGF_of_gammaTails`,
  `Papers.«arxiv-2404.10148».hasSubGammaMGF_neg_of_gammaTails`,
  `Papers.«arxiv-2404.10148».gammaTailsCorollary_counterexample`,
  `Papers.«arxiv-2404.10148».gammaTailsCorollary`: gamma-MGF cumulant bounds, refutation of the
  logarithmic-LHS corollary statement, and repaired two-sided tail corollary.
* `Papers.«arxiv-2404.10148».lemma_denominatorBounds_counterexample`,
  `Papers.«arxiv-2404.10148».lemma_denominatorBounds`: refutation of the unsigned denominator
  bound and proof under `0 ≤ ρ`.
* `Papers.«arxiv-2404.10148».lemma_appLogLemma`: polynomial-to-exponential comparison bound.
* `Papers.«arxiv-2404.10148».psi`, `Papers.«arxiv-2404.10148».hasDerivAt_psi`,
  `Papers.«arxiv-2404.10148».lemma_meanValue`: derivative and MVT bounds for `h / √(1 + h²)`.
* `Papers.«arxiv-2404.10148».propo_asymptoticAnalysis`: asymptotic equivalence of dimension bounds
  as `ε → 0⁺`.
* `Papers.«arxiv-2404.10148».exp_neg_div_add_le_exp_neg_div_eight`,
  `Papers.«arxiv-2404.10148».one_sub_four_exp_le_one_sub_two_exp`: dot-product comparison bounds.

## Source correspondence

* `paper_appendix.tex`: §A.3.4 (lines 650–668), §A.4.5
  (`propo:asymptoticAnalysis`, lines 1118–1145), and §A.5 (lines 1158–1389).

## Source discrepancies

* `gammaTailsCorollary_counterexample` refutes the literal corollary at
  `paper_appendix.tex:1239-1252` where an extraneous `log` appears on the LHS of the MGF bound;
  `gammaTailsCorollary` formalizes the repaired bound matching `propo_gammaTails`.
* `lemma_denominatorBounds_counterexample` refutes `lemma:denominatorBounds` at
  `paper_appendix.tex:1331-1334` for negative `ρ` (`ε = 1/2, ρ = -4/5`);
  `lemma_denominatorBounds` proves the inequality under `0 ≤ ρ`.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Elementary technical inequalities -/

/-- Rational lower bound `s² / (2(1 + s)) ≤ 1 + s - √(1 + 2s)` for `s ≥ 0`. -/
theorem lemma_improvementExponential {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 / (2 * (1 + s)) ≤ 1 + s - √(1 + 2 * s) := by
  simpa only [subGammaRate_def] using div_le_subGammaRate hs

/-- Remainder bound `-log (1 - s) - s ≤ s² / (2(1 - s))` for `s ∈ [0, 1)`. -/
theorem lemma_inequality1_nonneg {s : ℝ} (hs : s ∈ Ico 0 1) :
    -Real.log (1 - s) - s ≤ s ^ 2 / (2 * (1 - s)) :=
  Real.neg_log_one_sub_sub_le hs.1 hs.2

/-- Remainder bound `-log (1 - s) - s ≤ s² / 2` for `s ≤ 0`. -/
theorem lemma_inequality1_nonpos {s : ℝ} (hs : s ≤ 0) :
    -Real.log (1 - s) - s ≤ s ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) + (-u + u ^ 2 / 2)
  have hf_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (u ^ 2 / (1 + u)) u := by
    intro u hu
    have h1u : 1 + u ≠ 0 := by positivity
    have hlog := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).log h1u
    have hpoly := ((hasDerivAt_id' u).fun_neg).fun_add ((hasDerivAt_pow 2 u).div_const 2)
    refine (hlog.fun_add hpoly).congr_deriv ?_
    field_simp; ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.log
        (continuousOn_const.add continuousOn_id) fun u (hu : 0 ≤ u) ↦ by positivity)
        (continuousOn_id.neg.add ((continuous_id.pow 2).div_const 2).continuousOn)
    · intro u hu; exact (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hf_deriv u hu0).deriv]; positivity
  have h0u : f 0 ≤ f (-s) := hmono (le_refl 0) (neg_nonneg.mpr hs) (neg_nonneg.mpr hs)
  simp only [f, add_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0u
  rw [show (1 + -s : ℝ) = 1 - s by ring, neg_sq] at h0u
  linarith

/-- Combined quadratic bounds on `-log (1 - s) - s` on `[0, 1)` and `(-∞, 0]`. -/
theorem lemma_inequality1 :
    (∀ s ∈ Ico (0 : ℝ) 1, -Real.log (1 - s) - s ≤ s ^ 2 / (2 * (1 - s))) ∧
      (∀ s : ℝ, s ≤ 0 → -Real.log (1 - s) - s ≤ s ^ 2 / 2) :=
  ⟨fun _ hs ↦ lemma_inequality1_nonneg hs, fun _ hs ↦ lemma_inequality1_nonpos hs⟩

/-- Variational maximization of `l ↦ l * t - v * l² / (2(1 - c l))` on `(0, c⁻¹)`. -/
theorem lemma_variationalCalculus {t v c : ℝ} (ht : 0 < t) (hv : 0 < v) (hc : 0 < c) :
    ((√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c)) ∈ Ioo 0 c⁻¹) ∧
      IsMaxOn (fun l ↦ l * t - v * l ^ 2 / (2 * (1 - c * l))) (Ioo 0 c⁻¹)
        ((√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c))) ∧
      ((√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c))) * t -
          v * ((√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c))) ^ 2 /
            (2 * (1 - c * ((√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c))))) =
        v / c ^ 2 * (1 + t * c / v - √(1 + 2 * t * c / v)) := by
  set vn : ℝ≥0 := v.toNNReal
  set cn : ℝ≥0 := c.toNNReal
  have hvn : 0 < vn := Real.toNNReal_pos.mpr hv
  have hcn : 0 < cn := Real.toNNReal_pos.mpr hc
  have hvn_coe : (vn : ℝ) = v := Real.coe_toNNReal v hv.le
  have hcn_coe : (cn : ℝ) = c := Real.coe_toNNReal c hc.le
  have hsqv_pos : 0 < √v := Real.sqrt_pos.mpr hv
  have hsqvt_pos : 0 < √(v + 2 * t * c) := Real.sqrt_pos.mpr (by positivity)
  have hlt_sq : √v < √(v + 2 * t * c) := Real.sqrt_lt_sqrt hv.le (by linarith [mul_pos ht hc])
  have hl_eq : (√(v + 2 * t * c) - √v) / (c * √(v + 2 * t * c)) =
      subGammaOptTilt vn cn t := by
    rw [subGammaOptTilt_def, hvn_coe, hcn_coe]
    have hsqrt : √(1 + 2 * c * t / v) = √(v + 2 * t * c) / √v := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
    rw [hsqrt]; field_simp
  refine ⟨⟨div_pos (sub_pos.mpr hlt_sq) (mul_pos hc hsqvt_pos), ?_⟩, ?_, ?_⟩
  · rw [div_lt_iff₀ (mul_pos hc hsqvt_pos), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    linarith
  · intro l hl
    have hcl : (cn : ℝ) * l < 1 := by
      rw [hcn_coe]; exact (lt_div_iff₀' hc).mp (by simpa only [one_div] using hl.2)
    have hle := legendre_le_subGammaRate (t := t) (s := l) hvn hcn ht.le hcl
    have heq := subGammaOptTilt_legendre_eq (t := t) hvn hcn ht.le
    rw [hvn_coe, hcn_coe] at hle heq; rw [← hl_eq] at heq
    exact hle.trans_eq heq.symm
  · have heq := subGammaOptTilt_legendre_eq (t := t) hvn hcn ht.le
    rw [hvn_coe, hcn_coe, ← hl_eq, subGammaRate_def] at heq
    refine heq.trans ?_
    rw [show c * t / v = t * c / v by ring, show 2 * (t * c / v) = 2 * t * c / v by ring]

/-! ### 2. Sub-gamma and sub-Gaussian tail theorems -/

/-- Right-tail sub-gamma MGF property from a cumulant bound on `(0, c⁻¹)`. -/
theorem hasSubGammaMGF_of_log_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hmgf : ∀ l ∈ Ioo 0 c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ v * l ^ 2 / (2 * (1 - c * l))) :
    HasSubGammaMGF (fun ω ↦ X ω - μ[X]) v.toNNReal c.toNNReal μ := by
  rw [hasSubGammaMGF_iff]
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  have hc_coe : (c.toNNReal : ℝ) = c := Real.coe_toNNReal c hc.le
  refine ⟨fun l hl hcl ↦ ?_, fun l hl hcl ↦ ?_⟩
  · rcases hl.eq_or_lt with rfl | hl_pos
    · simp
    · rw [hc_coe] at hcl
      have hl_lt : l < c⁻¹ := by simpa only [one_div] using (lt_div_iff₀' hc).mpr hcl
      exact (hmgf l ⟨hl_pos, hl_lt⟩).1
  · rcases hl.eq_or_lt with rfl | hl_pos
    · simp
    · rw [hc_coe] at hcl ⊢; rw [hv_coe]
      have hl_lt : l < c⁻¹ := by simpa only [one_div] using (lt_div_iff₀' hc).mpr hcl
      obtain ⟨hint, hlog⟩ := hmgf l ⟨hl_pos, hl_lt⟩
      exact (Real.exp_log (mgf_pos' (IsProbabilityMeasure.ne_zero μ) hint)).symm.trans_le
        (Real.exp_le_exp.mpr hlog)

/-- Sub-gamma tail inequality (Theorem `thm:subgamma`). -/
theorem thm_subgamma {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {v c : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hmgf : ∀ l ∈ Ioo 0 c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ v * l ^ 2 / (2 * (1 - c * l)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < X ω - μ[X]} ≤ Real.exp (-t ^ 2 / (2 * (v + c * t))) := by
  have hsg := hasSubGammaMGF_of_log_mgf_le hv hc hmgf
  have hsub : {ω | t < X ω - μ[X]} ⊆ {ω | t ≤ X ω - μ[X]} := fun _ (hω : t < _) ↦ hω.le
  refine (measureReal_mono hsub).trans ?_
  simpa only [Real.coe_toNNReal v hv.le, Real.coe_toNNReal c hc.le] using
    hsg.measureReal_ge_le ht

/-- Right-tail sub-gamma MGF property with `c = 0` from a quadratic cumulant bound on `[0, ∞)`. -/
theorem hasSubGammaMGF_zero_of_log_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ v * l ^ 2 / 2) :
    HasSubGammaMGF (fun ω ↦ X ω - μ[X]) v.toNNReal 0 μ := by
  rw [hasSubGammaMGF_iff]
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  refine ⟨fun l hl _ ↦ (hmgf l hl).1, fun l hl _ ↦ ?_⟩
  simp only [NNReal.coe_zero, zero_mul, sub_zero, mul_one, hv_coe]
  obtain ⟨hint, hlog⟩ := hmgf l hl
  exact (Real.exp_log (mgf_pos' (IsProbabilityMeasure.ne_zero μ) hint)).symm.trans_le
    (Real.exp_le_exp.mpr hlog)

/-- Sub-Gaussian tail inequality (`c = 0` specialization of the sub-gamma tail theorem). -/
theorem thm_subgaussian_of_subgamma_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hmgf : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ v * l ^ 2 / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < X ω - μ[X]} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  have hsg := hasSubGammaMGF_zero_of_log_mgf_le hv hmgf
  have hsub : {ω | t < X ω - μ[X]} ⊆ {ω | t ≤ X ω - μ[X]} := fun _ (hω : t < _) ↦ hω.le
  refine (measureReal_mono hsub).trans ?_
  simpa only [Real.coe_toNNReal v hv.le, NNReal.coe_zero, zero_mul, add_zero] using
    hsg.measureReal_ge_le ht

/-! ### 3. Gamma-MGF cumulant bounds, erratum disproof, and repaired corollary -/

private lemma log_mgf_le_mul_neg_log_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p c l : ℝ} (hc : 0 < c) (hl : l < c⁻¹)
    (hint : Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ)
    (hmgf : mgf (fun ω ↦ X ω - μ[X]) μ l ≤ Real.exp (-l * p) / (1 - c * l) ^ (p / c)) :
    Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤
      (p / c) * (-Real.log (1 - c * l) - c * l) := by
  have hcl_lt : c * l < 1 := (lt_div_iff₀' hc).mp (by simpa only [one_div] using hl)
  have h1cl : 0 < 1 - c * l := sub_pos.mpr hcl_lt
  have hlog := Real.log_le_log (mgf_pos' (IsProbabilityMeasure.ne_zero μ) hint) hmgf
  rw [Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos h1cl _).ne',
    Real.log_exp, Real.log_rpow h1cl] at hlog
  refine hlog.trans_eq ?_; field_simp [hc.ne']; ring

/-- Gamma-type MGF cumulant bounds (`propo:gammaTails`). -/
theorem propo_gammaTails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hmgf : ∀ l < c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      mgf (fun ω ↦ X ω - μ[X]) μ l ≤ Real.exp (-l * p) / (1 - c * l) ^ (p / c)) :
    (∀ l ∈ Ioo 0 c⁻¹,
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ p * c * l ^ 2 / (2 * (1 - c * l))) ∧
    (∀ l ≤ 0,
      Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤ p * c * l ^ 2 / 2) := by
  refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · have hstep := log_mgf_le_mul_neg_log_one_sub hc hl.2 (hmgf l hl.2).1 (hmgf l hl.2).2
    have hcl_lt : c * l < 1 := (lt_div_iff₀' hc).mp (by simpa only [one_div] using hl.2)
    have hineq := mul_le_mul_of_nonneg_left
      (lemma_inequality1_nonneg ⟨mul_nonneg hc.le hl.1.le, hcl_lt⟩) (div_pos hp hc).le
    refine hstep.trans (hineq.trans_eq ?_); field_simp [hc.ne']
  · have hl_lt : l < c⁻¹ := hl.trans_lt (inv_pos.mpr hc)
    have hstep := log_mgf_le_mul_neg_log_one_sub hc hl_lt (hmgf l hl_lt).1 (hmgf l hl_lt).2
    have hineq := mul_le_mul_of_nonneg_left
      (lemma_inequality1_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hl)) (div_pos hp hc).le
    refine hstep.trans (hineq.trans_eq ?_); field_simp [hc.ne']

/-- Right-tail `HasSubGammaMGF` deduced from gamma-type MGF bounds. -/
theorem hasSubGammaMGF_of_gammaTails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hmgf : ∀ l < c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      mgf (fun ω ↦ X ω - μ[X]) μ l ≤ Real.exp (-l * p) / (1 - c * l) ^ (p / c)) :
    HasSubGammaMGF (fun ω ↦ X ω - μ[X]) (p * c).toNNReal c.toNNReal μ :=
  hasSubGammaMGF_of_log_mgf_le (mul_pos hp hc) hc fun l hl ↦
    ⟨(hmgf l hl.2).1, (propo_gammaTails hp hc hmgf).1 l hl⟩

/-- Left-tail `HasSubGammaMGF` (at `c = 0`) deduced from gamma-type MGF bounds. -/
theorem hasSubGammaMGF_neg_of_gammaTails {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hmgf : ∀ l < c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      mgf (fun ω ↦ X ω - μ[X]) μ l ≤ Real.exp (-l * p) / (1 - c * l) ^ (p / c)) :
    HasSubGammaMGF (fun ω ↦ μ[X] - X ω) (p * c).toNNReal 0 μ := by
  have hneg : (fun ω ↦ (-X) ω - μ[-X]) = fun ω ↦ μ[X] - X ω := by
    ext ω; simp only [Pi.neg_apply, integral_neg]; ring
  rw [← hneg]
  refine hasSubGammaMGF_zero_of_log_mgf_le (mul_pos hp hc) fun l hl ↦ ?_
  have hl' : -l < c⁻¹ := (neg_nonpos.mpr hl).trans_lt (inv_pos.mpr hc)
  have hint_eq : (fun ω ↦ Real.exp (l * ((-X) ω - μ[-X]))) =
      fun ω ↦ Real.exp (-l * (X ω - μ[X])) := by
    ext ω; simp only [Pi.neg_apply, integral_neg]; congr 1; ring
  have hmgf_eq : mgf (fun ω ↦ (-X) ω - μ[-X]) μ l = mgf (fun ω ↦ X ω - μ[X]) μ (-l) := by
    simp only [mgf, hint_eq]
  rw [hint_eq, hmgf_eq]
  refine ⟨(hmgf (-l) hl').1, ?_⟩
  simpa only [neg_sq] using (propo_gammaTails hp hc hmgf).2 (-l) (neg_nonpos.mpr hl)

private lemma rad_log_cosh_le_one {l : ℝ} (hl1 : -1 ≤ l) (hl2 : l ≤ 1) :
    Real.log ((Real.exp (-l) + Real.exp l) / 2) ≤ 1 := by
  have hpos : 0 < (Real.exp (-l) + Real.exp l) / 2 := by positivity
  have h1 : Real.exp (-l) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp l ≤ Real.exp 1 := Real.exp_le_exp.mpr hl2
  exact (Real.log_le_log hpos (by linarith)).trans_eq (Real.log_exp 1)

private lemma rad_rpow_ge_one {l : ℝ} (hl : l < 5) :
    1 ≤ Real.exp (-2 * l) / (1 - (1 / 5 : ℝ) * l) ^ ((2 : ℝ) / (1 / 5)) := by
  have hs : (1 / 5 : ℝ) * l < 1 := by linarith
  rw [Real.rpow_def_of_pos (sub_pos.mpr hs), show (2 : ℝ) / (1 / 5) = 10 by norm_num, mul_comm,
    ← Real.exp_sub, Real.one_le_exp_iff]
  linarith [Real.neg_log_one_sub_sub_nonneg hs]

private lemma rad_pos_bound {l : ℝ} (hl1 : 1 ≤ l) (hl2 : l < 5) :
    Real.log ((Real.exp (-l) + Real.exp l) / 2) ≤
      Real.exp (-2 * l) / (1 - (1 / 5 : ℝ) * l) ^ ((2 : ℝ) / (1 / 5)) := by
  have hpos : 0 < (Real.exp (-l) + Real.exp l) / 2 := by positivity
  have hlhs : Real.log ((Real.exp (-l) + Real.exp l) / 2) ≤ l :=
    (Real.log_le_log hpos (by linarith [Real.exp_le_exp.mpr (by linarith : -l ≤ l)])).trans_eq
      (Real.log_exp l)
  have hs0 : 0 ≤ (1 / 5 : ℝ) * l := by linarith
  have hs1 : (1 / 5 : ℝ) * l < 1 := by linarith
  have hlog_sub : ((1 / 5 : ℝ) * l) ^ 2 / 2 ≤
      -Real.log (1 - (1 / 5 : ℝ) * l) - (1 / 5 : ℝ) * l := by
    let g : ℝ → ℝ := fun s ↦ -Real.log (1 - s) + (-s - s ^ 2 / 2)
    have hg_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt g (s ^ 2 / (1 - s)) s := by
      intro s hs
      have h1ms : 1 - s ≠ 0 := by linarith [hs.2]
      have hlog := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).log h1ms).fun_neg
      have hpoly := ((hasDerivAt_id' s).fun_neg).fun_sub ((hasDerivAt_pow 2 s).div_const 2)
      refine (hlog.fun_add hpoly).congr_deriv ?_
      field_simp; ring
    have hmono : MonotoneOn g (Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · refine ContinuousOn.add (ContinuousOn.neg (ContinuousOn.log
          (continuousOn_const.sub continuousOn_id) fun s hs ↦ by linarith [hs.2]))
          (continuousOn_id.neg.sub ((continuous_id.pow 2).div_const 2).continuousOn)
      · intro s hs; exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm : s ∈ Ico (0 : ℝ) 1 := interior_subset hs
        have hs0' : 0 ≤ s := hsm.1
        have h1ms : 0 < 1 - s := by linarith [hsm.2]
        rw [(hg_deriv s hsm).deriv]; positivity
    have h0s := hmono ⟨le_refl 0, zero_lt_one⟩ ⟨hs0, hs1⟩ hs0
    simp only [g, sub_zero, Real.log_one, neg_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0s
    linarith
  rw [Real.rpow_def_of_pos (sub_pos.mpr hs1), show (2 : ℝ) / (1 / 5) = 10 by norm_num,
    ← Real.exp_sub]
  have hsq5 : ((1 / 5 : ℝ) * l) ^ 2 / 2 * 10 = l ^ 2 / 5 := by ring
  have harg : l ^ 2 / 5 ≤ -2 * l - Real.log (1 - (1 / 5 : ℝ) * l) * 10 := by
    linarith [hlog_sub, hsq5]
  have hexp_poly : 1 + (l ^ 2 / 5) + (l ^ 2 / 5) ^ 2 / 2 ≤ Real.exp (l ^ 2 / 5) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ l ^ 2 / 5) 3
  have hl_poly : l ≤ 1 + (l ^ 2 / 5) + (l ^ 2 / 5) ^ 2 / 2 := by
    linarith [show 0 ≤ (l ^ 2 - 3) ^ 2 + 16 * (l - 25 / 16) ^ 2 + 31 / 16 by positivity]
  exact hlhs.trans (hl_poly.trans (hexp_poly.trans (Real.exp_le_exp.mpr harg)))

private lemma rad_neg_bound {l : ℝ} (hl : l ≤ -1) :
    Real.log ((Real.exp (-l) + Real.exp l) / 2) ≤
      Real.exp (-2 * l) / (1 - (1 / 5 : ℝ) * l) ^ ((2 : ℝ) / (1 / 5)) := by
  set u : ℝ := -l
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (2 : ℝ)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hexp_neg : Real.exp l ≤ 1 / 4 * Real.exp u := by
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp2
    calc Real.exp l = Real.exp (-2 * u) * Real.exp u := by
          rw [← Real.exp_add]; dsimp [u]; congr 1; ring
      _ ≤ Real.exp (-2) * Real.exp u :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg u)
      _ ≤ 1 / 4 * Real.exp u := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg u)
  have hpos : 0 < (Real.exp (-l) + Real.exp l) / 2 := by positivity
  have hlhs_exp : (Real.exp (-l) + Real.exp l) / 2 ≤ (5 / 8) * Real.exp u := by
    change (Real.exp u + Real.exp l) / 2 ≤ (5 / 8) * Real.exp u; linarith
  have hlog58 : Real.log (5 / 8 : ℝ) ≤ -(2 / 5 : ℝ) := by
    have hexp15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have h1 : 1 - (1 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 5) h1
      rw [inv_inv] at h2; linarith
    have hexp25 : Real.exp (2 / 5 : ℝ) ≤ 8 / 5 := by
      rw [show (2 / 5 : ℝ) = 1 / 5 + 1 / 5 by ring, Real.exp_add]
      nlinarith [Real.exp_nonneg (1 / 5 : ℝ)]
    have h58 : (5 / 8 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (Real.exp_pos _) hexp25).trans_eq' (by norm_num)
    exact (Real.log_le_log (by norm_num) h58).trans_eq (Real.log_exp _)
  have hlhs : Real.log ((Real.exp (-l) + Real.exp l) / 2) ≤ u - 2 / 5 := by
    have hlog := Real.log_le_log hpos hlhs_exp
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at hlog; linarith
  have h1u : 0 < 1 + u / 5 := by linarith
  have hlog_lb : (u / 5) ^ 2 / (2 * (1 + u / 5)) ≤ u / 5 - Real.log (1 + u / 5) := by
    let h : ℝ → ℝ := fun x ↦ (x - Real.log (1 + x)) - x ^ 2 / (2 * (1 + x))
    have hh_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt h (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by positivity
      have hlog := (hasDerivAt_id' x).fun_sub
        (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).log h1x)
      have hden := (hasDerivAt_const x (2 : ℝ)).fun_mul
        ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x))
      have hrat := (hasDerivAt_pow 2 x).fun_div hden (by positivity)
      refine (hlog.fun_sub hrat).congr_deriv ?_
      field_simp; ring
    have hmono : MonotoneOn h (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub (continuousOn_id.sub (ContinuousOn.log
          (continuousOn_const.add continuousOn_id) fun x (hx : 0 ≤ x) ↦ by positivity))
          (ContinuousOn.div (continuousOn_pow 2)
            (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
            fun x (hx : 0 ≤ x) ↦ by positivity)
      · intro x hx; exact (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hh_deriv x hx0).deriv]; positivity
    have h0x := hmono (le_refl 0) (by positivity : 0 ≤ u / 5) (by positivity : 0 ≤ u / 5)
    simp only [h, sub_zero, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_one, zero_div] at h0x
    linarith
  have h10 : u ^ 2 / (5 + u) ≤ 10 * (u / 5 - Real.log (1 + u / 5)) := by
    have h5u : u ^ 2 / (5 + u) = 10 * ((u / 5) ^ 2 / (2 * (1 + u / 5))) := by field_simp; ring
    linarith
  rw [show 1 - (1 / 5 : ℝ) * l = 1 + u / 5 by dsimp [u]; ring, Real.rpow_def_of_pos h1u,
    show (2 : ℝ) / (1 / 5) = 10 by norm_num, ← Real.exp_sub,
    show -2 * l - Real.log (1 + u / 5) * 10 = 10 * (u / 5 - Real.log (1 + u / 5)) by
      dsimp [u]; ring]
  set x : ℝ := u ^ 2 / (5 + u)
  have hexp_poly : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by dsimp [x]; positivity) 4
  have hpoly : u - 2 / 5 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    have hv : 0 ≤ u - 1 := by linarith
    have hsos : 0 ≤ 5 * (u - 1) ^ 6 + 45 * (u - 1) ^ 5 + 225 * ((u - 1) ^ 2 - 3) ^ 2 +
        2 * (u - 1) ^ 3 + 110 * (u - 1) * (2 * (u - 1) - 1) ^ 2 + 71 * (u - 1) ^ 2 +
        1200 * (u - 2) ^ 2 + 31 * (u - 1) + 542 := by positivity
    have h5u : 5 + u ≠ 0 := by linarith
    have hid : 30 * (5 + u) ^ 3 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 - (u - 2 / 5)) =
        5 * (u - 1) ^ 6 + 45 * (u - 1) ^ 5 + 225 * ((u - 1) ^ 2 - 3) ^ 2 +
        2 * (u - 1) ^ 3 + 110 * (u - 1) * (2 * (u - 1) - 1) ^ 2 + 71 * (u - 1) ^ 2 +
        1200 * (u - 2) ^ 2 + 31 * (u - 1) + 542 := by
      dsimp [x]; field_simp; ring
    have hden : 0 < 30 * (5 + u) ^ 3 := by positivity
    nlinarith
  exact hlhs.trans (hpoly.trans (hexp_poly.trans (Real.exp_le_exp.mpr h10)))

/-- Disproof of the literal `corollary` in `paper_appendix.tex:1239-1252` where an extraneous
`log` appears on the LHS of the MGF bound (`p = 2, c = 1/5, t = 99/100`, symmetric Rademacher). -/
theorem gammaTailsCorollary_counterexample :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Ω → ℝ) (p c : ℝ),
        Measurable X → Integrable X μ → 0 < p → 0 < c →
        (∀ l < c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
          Real.log (mgf (fun ω ↦ X ω - μ[X]) μ l) ≤
            Real.exp (-l * p) / (1 - c * l) ^ (p / c)) →
        ∀ t ≥ 0,
          μ.real {ω | t < X ω - μ[X]} ≤ Real.exp (-t ^ 2 / (2 * (p * c + c * t))) ∧
          μ.real {ω | X ω - μ[X] < -t} ≤ Real.exp (-t ^ 2 / (2 * p * c))) := by
  intro H
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let _ := hprob
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hint_id : Integrable (id : ℝ → ℝ) μ :=
    ((integrable_dirac (a := (-1 : ℝ)) (f := id) eNorm_lt_top).add_measure
      (integrable_dirac (a := (1 : ℝ)) (f := id) eNorm_lt_top)).smul_measure hhalf_ne
  have hmean : μ[id] = 0 := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    rw [integral_add_measure (integrable_dirac (a := (-1 : ℝ)) (f := id) eNorm_lt_top)
        (integrable_dirac (a := (1 : ℝ)) (f := id) eNorm_lt_top),
      integral_dirac, integral_dirac]
    norm_num
  have hmgf : ∀ l : ℝ, l < (1 / 5 : ℝ)⁻¹ →
      Integrable (fun ω : ℝ ↦ Real.exp (l * (id ω - μ[id]))) μ ∧
      Real.log (mgf (fun ω : ℝ ↦ id ω - μ[id]) μ l) ≤
        Real.exp (-l * 2) / (1 - (1 / 5 : ℝ) * l) ^ ((2 : ℝ) / (1 / 5)) := by
    intro l hl
    have hl5 : l < 5 := by simpa using hl
    have hint : Integrable (fun ω : ℝ ↦ Real.exp (l * (id ω - μ[id]))) μ :=
      ((integrable_dirac (a := (-1 : ℝ)) eNorm_lt_top).add_measure
        (integrable_dirac (a := (1 : ℝ)) eNorm_lt_top)).smul_measure hhalf_ne
    have hmgf_val : mgf (fun ω : ℝ ↦ id ω - μ[id]) μ l = (Real.exp (-l) + Real.exp l) / 2 := by
      rw [mgf, hmean]
      simp only [sub_zero, id_eq, μ, integral_smul_measure, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [integral_add_measure (integrable_dirac (a := (-1 : ℝ)) eNorm_lt_top)
          (integrable_dirac (a := (1 : ℝ)) eNorm_lt_top), integral_dirac, integral_dirac]
      simp only [mul_neg, mul_one]; ring
    refine ⟨hint, ?_⟩
    rw [hmgf_val, show -l * 2 = -2 * l by ring]
    rcases le_or_gt l (-1) with h1 | h1
    · exact rad_neg_bound h1
    · rcases le_or_gt l 1 with h2 | h2
      · exact (rad_log_cosh_le_one h1.le h2).trans (rad_rpow_ge_one hl5)
      · exact rad_pos_bound h2.le hl5
  have htail := (H ℝ μ id 2 (1 / 5) measurable_id hint_id (by norm_num) (by norm_num) hmgf
    (99 / 100) (by norm_num)).1
  have hmeas_lhs : μ.real {ω : ℝ | (99 / 100 : ℝ) < id ω - μ[id]} = 1 / 2 := by
    rw [hmean, measureReal_def]
    simp only [sub_zero, id_eq, μ, smul_apply, add_apply, smul_eq_mul]
    have hm1 : Measure.dirac (-1 : ℝ) {ω : ℝ | (99 / 100 : ℝ) < ω} = 0 := by
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_apply]
      split_ifs with hmem
      · exfalso; rw [Set.mem_ofPred_eq] at hmem; norm_num at hmem
      · rfl
    have hp1 : Measure.dirac (1 : ℝ) {ω : ℝ | (99 / 100 : ℝ) < ω} = 1 := by
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_apply]
      split_ifs with hmem
      · rfl
      · exfalso; rw [Set.mem_ofPred_eq] at hmem; norm_num at hmem
    rw [hm1, hp1, zero_add, mul_one, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hnum_rhs : Real.exp (-(99 / 100 : ℝ) ^ 2 / (2 * (2 * (1 / 5) + (1 / 5) * (99 / 100)))) <
      1 / 2 := by
    rw [show -(99 / 100 : ℝ) ^ 2 / (2 * (2 * (1 / 5) + (1 / 5) * (99 / 100))) =
        -(9801 / 11960 : ℝ) by norm_num, Real.exp_neg, ← one_div]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (9801 / 11960 : ℝ)) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith : (2 : ℝ) < Real.exp (9801 / 11960))
  linarith

/-- Repaired two-sided sub-gamma / sub-Gaussian tail corollary under gamma-type MGF bounds. -/
theorem gammaTailsCorollary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hmgf : ∀ l < c⁻¹, Integrable (fun ω ↦ Real.exp (l * (X ω - μ[X]))) μ ∧
      mgf (fun ω ↦ X ω - μ[X]) μ l ≤ Real.exp (-l * p) / (1 - c * l) ^ (p / c))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < X ω - μ[X]} ≤ Real.exp (-t ^ 2 / (2 * (p * c + c * t))) ∧
      μ.real {ω | X ω - μ[X] < -t} ≤ Real.exp (-t ^ 2 / (2 * p * c)) := by
  refine ⟨?_, ?_⟩
  · have hsg := hasSubGammaMGF_of_gammaTails hp hc hmgf
    have hsub : {ω | t < X ω - μ[X]} ⊆ {ω | t ≤ X ω - μ[X]} := fun _ (hω : t < _) ↦ hω.le
    refine (measureReal_mono hsub).trans ?_
    simpa only [Real.coe_toNNReal (p * c) (mul_pos hp hc).le, Real.coe_toNNReal c hc.le] using
      hsg.measureReal_ge_le ht
  · have hsg_neg := hasSubGammaMGF_neg_of_gammaTails hp hc hmgf
    have hsub : {ω | X ω - μ[X] < -t} ⊆ {ω | t ≤ μ[X] - X ω} := fun _ hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢; linarith
    refine (measureReal_mono hsub).trans ?_
    simpa only [Real.coe_toNNReal (p * c) (mul_pos hp hc).le, NNReal.coe_zero, zero_mul,
      add_zero, mul_assoc] using hsg_neg.measureReal_ge_le ht

/-! ### 4. Denominator bounds, log approximation, and mean-value estimates -/

/-- Disproof of the unsigned `lemma:denominatorBounds` (`paper_appendix.tex:1331-1334`) for
`ε = 1/2` and `ρ = -4/5`. -/
theorem lemma_denominatorBounds_counterexample :
    ¬ (∀ ε ρ : ℝ, ε ∈ Ioo 0 1 → ρ ^ 2 ∈ Icc ε 1 →
      (ρ * √(1 - ε) - (ε / 2) * √(1 - ρ ^ 2)) ^ 2 + 1 - ρ ^ 2 ≤ 1 - ε * ρ ^ 2) := by
  intro H
  have h := H (1 / 2) (-4 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hsqrt1 : √(1 - (1 / 2 : ℝ)) ^ 2 = 1 - 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsqrt1_pos : 0 < √(1 - (1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2 : √(1 - (-4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (-4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : ((-4 / 5 : ℝ) * √(1 - (1 / 2 : ℝ)) -
      ((1 / 2 : ℝ) / 2) * √(1 - (-4 / 5 : ℝ) ^ 2)) ^ 2 =
      ((4 / 5 : ℝ) * √(1 - (1 / 2 : ℝ)) + 3 / 20) ^ 2 := by
    rw [hsqrt2]; ring
  rw [hsq] at h
  nlinarith [hsqrt1, hsqrt1_pos]

/-- Repaired denominator inequality (`lemma:denominatorBounds`) under `0 ≤ ρ`. -/
theorem lemma_denominatorBounds {ε ρ : ℝ} (hε : ε ∈ Ioo 0 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ^ 2 ∈ Icc ε 1) :
    (ρ * √(1 - ε) - (ε / 2) * √(1 - ρ ^ 2)) ^ 2 + 1 - ρ ^ 2 ≤ 1 - ε * ρ ^ 2 := by
  have h1ε : 0 ≤ 1 - ε := by linarith [hε.2]
  have hρ_ge_ε : ε ≤ ρ := by
    have hεsq : ε ^ 2 ≤ ρ ^ 2 := (by nlinarith [hε.1, hε.2] : ε ^ 2 ≤ ε).trans hρ.1
    nlinarith [sq_nonneg (ρ - ε)]
  have hsqrt_le : √(1 - ρ ^ 2) ≤ √(1 - ε) := Real.sqrt_le_sqrt (by linarith [hρ.1])
  have hnonneg : 0 ≤ ρ * √(1 - ε) - (ε / 2) * √(1 - ρ ^ 2) := by
    have h1 : (ε / 2) * √(1 - ρ ^ 2) ≤ ε * √(1 - ρ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hε.1]) (Real.sqrt_nonneg _)
    linarith [mul_le_mul hρ_ge_ε hsqrt_le (Real.sqrt_nonneg _) hρ0]
  have hle : ρ * √(1 - ε) - (ε / 2) * √(1 - ρ ^ 2) ≤ ρ * √(1 - ε) := by
    linarith [mul_nonneg (by linarith [hε.1] : 0 ≤ ε / 2) (Real.sqrt_nonneg (1 - ρ ^ 2))]
  have hsq : (ρ * √(1 - ε) - (ε / 2) * √(1 - ρ ^ 2)) ^ 2 ≤ (ρ * √(1 - ε)) ^ 2 :=
    pow_le_pow_left₀ hnonneg hle 2
  rw [mul_pow, Real.sq_sqrt h1ε] at hsq
  linarith

/-- Polynomial-to-exponential bound (`lemma:appLogLemma`) for `ε ∈ (0, 1)` and `0 ≤ p`. -/
theorem lemma_appLogLemma {ε p : ℝ} (hε : ε ∈ Ioo 0 1) (hp : 0 ≤ p) :
    (1 + ε ^ 2 / (2 * (1 + ε * √2))) ^ (-(p / 2)) ≤
      Real.exp (-(p / 4) * (ε ^ 2 / (1 + ε) ^ 2)) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  set u : ℝ := ε ^ 2 / (2 * (1 + ε * √2))
  have hu : 0 < u := by dsimp [u]; positivity
  have h1u : 0 < 1 + u := by linarith
  have hlog : -Real.log (1 + u) ≤ -u + u ^ 2 / 2 := by
    have h := lemma_inequality1_nonpos (s := -u) (neg_nonpos.mpr hu.le)
    rw [sub_neg_eq_add, sub_neg_eq_add, neg_sq] at h; linarith
  have hdiff : u ^ 2 / 2 ≤ u - ε ^ 2 / (2 * (1 + ε) ^ 2) := by
    have h1_le_sqrt2 : 1 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hsqrt2_le32 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2_sub_pos : 0 < 2 - √2 := by linarith
    have hden1 : 0 < 1 + ε * √2 := by positivity
    have hden2 : 0 < 1 + ε := by linarith
    have hstep1 : 1 + ε * √2 ≤ 1 + ε / (2 - √2) := by
      rw [add_le_add_iff_left, le_div_iff₀ h2_sub_pos]
      have hsq2 : √2 * (2 - √2) = 2 * √2 - 2 := by
        calc √2 * (2 - √2) = 2 * √2 - (√2) ^ 2 := by ring
          _ = 2 * √2 - 2 := by rw [Real.sq_sqrt (by norm_num)]
      nlinarith
    have hstep2 : (1 + ε) ^ 2 - (1 + ε * √2) = ε * (2 - √2) * (1 + ε / (2 - √2)) := by
      field_simp [h2_sub_pos.ne']; ring
    have hnum_ge : ε * (2 - √2) * (1 + ε * √2) ≤ (1 + ε) ^ 2 - (1 + ε * √2) := by
      rw [hstep2]; exact mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hε0.le h2_sub_pos.le)
    have hdiff_eq : u - ε ^ 2 / (2 * (1 + ε) ^ 2) =
        ε ^ 2 * ((1 + ε) ^ 2 - (1 + ε * √2)) / (2 * (1 + ε) ^ 2 * (1 + ε * √2)) := by
      dsimp [u]; field_simp
    have hge1 : ε ^ 3 / (4 * (1 + ε) ^ 2) ≤ u - ε ^ 2 / (2 * (1 + ε) ^ 2) := by
      rw [hdiff_eq]
      calc ε ^ 3 / (4 * (1 + ε) ^ 2)
          = ε ^ 2 * (ε * (1 / 2) * (1 + ε * √2)) / (2 * (1 + ε) ^ 2 * (1 + ε * √2)) := by
            field_simp; ring
        _ ≤ ε ^ 2 * (ε * (2 - √2) * (1 + ε * √2)) / (2 * (1 + ε) ^ 2 * (1 + ε * √2)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hε0.le) hden1.le) (sq_nonneg ε)
        _ ≤ ε ^ 2 * ((1 + ε) ^ 2 - (1 + ε * √2)) / (2 * (1 + ε) ^ 2 * (1 + ε * √2)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hnum_ge (sq_nonneg ε)
    have hge2 : u ^ 2 / 2 ≤ ε ^ 3 / (4 * (1 + ε) ^ 2) := by
      have hu_eq : u ^ 2 / 2 = ε ^ 4 / (8 * (1 + ε * √2) ^ 2) := by dsimp [u]; field_simp; ring
      rw [hu_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 : (1 + ε) ^ 2 ≤ (1 + ε * √2) ^ 2 := pow_le_pow_left₀ hden2.le (by nlinarith) 2
      have hpow : ε ^ 4 ≤ ε ^ 3 := by
        calc ε ^ 4 = ε * ε ^ 3 := by ring
          _ ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right hε1.le (pow_nonneg hε0.le 3)
          _ = ε ^ 3 := one_mul _
      calc ε ^ 4 * (4 * (1 + ε) ^ 2) = 4 * (ε ^ 4 * (1 + ε) ^ 2) := by ring
        _ ≤ 4 * (ε ^ 3 * (1 + ε) ^ 2) := by
            linarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg (1 + ε))]
        _ ≤ 8 * (ε ^ 3 * (1 + ε * √2) ^ 2) := by nlinarith [pow_nonneg hε0.le 3]
        _ = ε ^ 3 * (8 * (1 + ε * √2) ^ 2) := by ring
    exact hge2.trans hge1
  have hlog2 : -Real.log (1 + u) ≤ -(ε ^ 2 / (2 * (1 + ε) ^ 2)) := by linarith
  rw [Real.rpow_def_of_pos h1u, Real.exp_le_exp]
  calc Real.log (1 + u) * -(p / 2) = (p / 2) * (-Real.log (1 + u)) := by ring
    _ ≤ (p / 2) * (-(ε ^ 2 / (2 * (1 + ε) ^ 2))) := mul_le_mul_of_nonneg_left hlog2 (by linarith)
    _ = -(p / 4) * (ε ^ 2 / (1 + ε) ^ 2) := by field_simp; ring

/-- Auxiliary function `ψ(h) = h / √(1 + h²)` used in the mean value estimates. -/
noncomputable def psi (h : ℝ) : ℝ := h / √(1 + h ^ 2)

/-- Definitional formula for `psi`. -/
lemma psi_def : psi = fun h : ℝ ↦ h / √(1 + h ^ 2) := by rfl

/-- Evaluation formula for `psi`. -/
@[simp] lemma psi_apply (h : ℝ) : psi h = h / √(1 + h ^ 2) := by rfl

/-- Derivative `ψ'(h) = (1 + h²)^(-3/2)`. -/
theorem hasDerivAt_psi (h : ℝ) :
    HasDerivAt psi ((1 + h ^ 2) ^ (-(3 / 2 : ℝ))) h := by
  have hpos : 0 < 1 + h ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + h ^ 2) := Real.sqrt_pos.mpr hpos
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * h) h := by
    refine ((hasDerivAt_const h (1 : ℝ)).fun_add (hasDerivAt_pow 2 h)).congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (2 * h / (2 * √(1 + h ^ 2))) h :=
    hinner.sqrt hpos.ne'
  have hdiv := (hasDerivAt_id' h).fun_div hsqrt hsqrt_pos.ne'
  have hval : (1 * √(1 + h ^ 2) - h * (2 * h / (2 * √(1 + h ^ 2)))) /
      (√(1 + h ^ 2)) ^ 2 = (1 + h ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsq : (√(1 + h ^ 2)) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt hpos.le
    field_simp; nlinarith [hsq]
  rw [psi_def]
  exact hdiv.congr_deriv hval

/-- `psi` is strictly increasing on `ℝ`. -/
theorem strictMono_psi : StrictMono psi := by
  refine strictMono_of_deriv_pos fun h ↦ ?_
  rw [(hasDerivAt_psi h).deriv]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Mean value upper bound (`lemma:meanValue` (a)) for `0 ≤ a < b`. -/
theorem lemma_meanValue_a {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    psi b - psi a ≤ ((1 + a ^ 2) ^ (-(3 / 2 : ℝ))) * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope psi
    (fun x ↦ (1 + x ^ 2) ^ (-(3 / 2 : ℝ))) hab
    (fun x _ ↦ (hasDerivAt_psi x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_psi x)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  have hca : 1 + a ^ 2 ≤ 1 + c ^ 2 := by nlinarith [hc.1]
  have hpow : (1 + c ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + a ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hca (by norm_num)
  rw [← hslope]; exact mul_le_mul_of_nonneg_right hpow (sub_pos.mpr hab).le

/-- Mean value upper bound (`lemma:meanValue` (b)) for `a < 0 < b`. -/
theorem lemma_meanValue_b {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    psi b - psi a ≤ b - a := by
  have hab : a < b := ha.trans hb
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope psi
    (fun x ↦ (1 + x ^ 2) ^ (-(3 / 2 : ℝ))) hab
    (fun x _ ↦ (hasDerivAt_psi x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_psi x)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  have hpow : (1 + c ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
      (by linarith [sq_nonneg c] : (1 : ℝ) ≤ 1 + c ^ 2) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  rw [← hslope]; simpa using mul_le_mul_of_nonneg_right hpow (sub_pos.mpr hab).le

/-- Combined derivative and mean value theorem estimates (`lemma:meanValue`). -/
theorem lemma_meanValue :
    (∀ h : ℝ, HasDerivAt psi ((1 + h ^ 2) ^ (-(3 / 2 : ℝ))) h) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → psi b - psi a ≤ ((1 + a ^ 2) ^ (-(3 / 2 : ℝ))) * (b - a)) ∧
    (∀ a b : ℝ, a < 0 → 0 < b → psi b - psi a ≤ b - a) :=
  ⟨hasDerivAt_psi, fun _ _ ha hab ↦ lemma_meanValue_a ha hab,
    fun _ _ ha hb ↦ lemma_meanValue_b ha hb⟩

/-! ### 5. Asymptotic dimension ratio and dot-product comparison bounds -/

/-- Asymptotic equivalence of cosine-similarity and Euclidean JL sample complexity bounds as
`ε → 0⁺` (`propo:asymptoticAnalysis`, lines 1118–1123). -/
theorem propo_asymptoticAnalysis {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    Tendsto
      (fun ε : ℝ ↦
        (2 * Real.log (2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ) /
          Real.log (1 + ε ^ 2 / (2 * (1 + ε * √2)))) /
        (4 / ε ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) - 1) / δ)))
      (𝓝[>] 0) (𝓝 1) := by
  set C : ℝ := 2 * (k : ℝ) * ((k : ℝ) - 1) / δ
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_gt_one : 1 < C := by dsimp [C]; rw [lt_div_iff₀ hδ.1]; nlinarith [hδ.2]
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt_one
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC_gt_one
  let u : ℝ → ℝ := fun ε ↦ ε ^ 2 / (2 * (1 + ε * √2))
  have hslope : Tendsto (fun x : ℝ ↦ x / Real.log (1 + x)) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    have ht : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
    simpa [inv_div] using ht.inv₀ one_ne_zero
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt u 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      simpa [u] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp [u]; exact (div_pos (sq_pos_of_pos hε) (by positivity)).ne'
  have hfac1 : Tendsto (fun ε : ℝ ↦ Real.log (C * (1 + ε ^ 2 / 4)) / Real.log C)
      (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.log (C * (1 + ε ^ 2 / 4)) / Real.log C) 0 :=
      ContinuousAt.div (ContinuousAt.log (by fun_prop) (by norm_num; exact hC_pos.ne'))
        continuousAt_const hlogC_pos.ne'
    simpa [div_self hlogC_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfac2 : Tendsto (fun ε : ℝ ↦ u ε / Real.log (1 + u ε)) (𝓝[>] 0) (𝓝 1) :=
    hslope.comp hu_tendsto
  have hfac3 : Tendsto (fun ε : ℝ ↦ 1 + ε * √2) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ 1 + ε * √2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := (hfac1.mul hfac2).mul hfac3
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε0 : ε ≠ 0 := hε.ne'
  have h1s : 1 + ε * √2 ≠ 0 := by positivity
  have hu_pos : 0 < u ε := by dsimp [u]; positivity
  have hlog_u : Real.log (1 + u ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hC_eq : 2 * (k : ℝ) * ((k : ℝ) - 1) * (1 + ε ^ 2 / 4) / δ = C * (1 + ε ^ 2 / 4) := by
    dsimp [C]; ring
  rw [hC_eq]; dsimp [u]; field_simp [hε0, h1s, hlog_u, hlogC_pos.ne']; ring

/-- Comparison of Proposition `propo:EstimatesNoRho` with Kaban's dot-product tail bound
(`paper_appendix.tex:650-660`). -/
theorem exp_neg_div_add_le_exp_neg_div_eight {ε q : ℝ} (hε : ε ∈ Ioo 0 1) (hq : 0 ≤ q) :
    Real.exp (-q * ε ^ 2 / (4 * (1 + ε))) ≤ Real.exp (-q * ε ^ 2 / 8) := by
  refine Real.exp_le_exp.mpr ?_
  have hdiv : q * ε ^ 2 / 8 ≤ q * ε ^ 2 / (4 * (1 + ε)) :=
    div_le_div_of_nonneg_left (mul_nonneg hq (sq_nonneg ε)) (by linarith [hε.1])
      (by linarith [hε.2])
  linarith [show -q * ε ^ 2 / (4 * (1 + ε)) = -(q * ε ^ 2 / (4 * (1 + ε))) by ring,
    show -q * ε ^ 2 / 8 = -(q * ε ^ 2 / 8) by ring]

/-- Comparison of Proposition `propo:EstimatesNoRho` with Kang (2021) and Achlioptas (2003)
(`paper_appendix.tex:662-668`). -/
theorem one_sub_four_exp_le_one_sub_two_exp {ε q : ℝ} (hε : ε ∈ Ioo 0 1) (hq : 0 ≤ q) :
    1 - 4 * Real.exp (-q * (ε ^ 2 - ε ^ 3) / 4) ≤
      1 - 2 * Real.exp (-q * ε ^ 2 / (4 * (1 + ε))) := by
  have h1ε : 0 < 1 + ε := by linarith [hε.1]
  have hpoly : ε ^ 2 - ε ^ 3 ≤ ε ^ 2 / (1 + ε) := by
    rw [le_div_iff₀ h1ε]; nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
  have hexp_arg : -q * ε ^ 2 / (4 * (1 + ε)) ≤ -q * (ε ^ 2 - ε ^ 3) / 4 := by
    have h1 : q * (ε ^ 2 - ε ^ 3) / 4 ≤ q * (ε ^ 2 / (1 + ε)) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hq) (by norm_num)
    have h2 : q * (ε ^ 2 / (1 + ε)) / 4 = q * ε ^ 2 / (4 * (1 + ε)) := by field_simp
    linarith [show -q * ε ^ 2 / (4 * (1 + ε)) = -(q * ε ^ 2 / (4 * (1 + ε))) by ring,
      show -q * (ε ^ 2 - ε ^ 3) / 4 = -(q * (ε ^ 2 - ε ^ 3) / 4) by ring]
  have hexp : Real.exp (-q * ε ^ 2 / (4 * (1 + ε))) ≤ Real.exp (-q * (ε ^ 2 - ε ^ 3) / 4) :=
    Real.exp_le_exp.mpr hexp_arg
  linarith [Real.exp_pos (-q * (ε ^ 2 - ε ^ 3) / 4)]

end Papers.arxiv_2404_10148
