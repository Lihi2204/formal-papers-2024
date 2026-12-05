module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aloïs Duguet, Margarida Carvalho, Gabriele
   Dragotto, Sandra Ulrich Ngueveu, "Computing Approximate Nash Equilibria for Integer
   Programming Games", arXiv:2402.04250, https://arxiv.org/abs/2402.04250, DOI:
   https://doi.org/10.1007/s11590-025-02221-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ExponentialCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cybersecurity Cost Functions, Conic Formulations, and Curvature Analysis

This module formalizes Section 4.1.1 ("Cybersecurity Costs") of Duguet, Carvalho, Dragotto, and
Ngueveu, *Computing Approximate Nash Equilibria for Integer Programming Games* (`arXiv:2402.04250`),
together with the exact rotated second-order cone and exponential cone reformulations of the convex
cost functions and the three-phase curvature analysis refuting the paper's Appendix claim about the
nonconvex cost function.

1. **Cost functions and budget caps**: `invSqrtSecCost`, `invSqrtSecCap`, `logSecCost`,
   `logSecCap`, and `nonconvexSecCost`, with evaluation, zero-value, continuity, strict
   monotonicity, and boundary blowup (`Tendsto ... (𝓝[<] 1) Filter.atTop`) APIs on `[0, 1)`.
2. **Budget-threshold equivalences**: the general bijection lemma
   `existsUnique_budgetCap_of_strictMonoOn` (via `intermediate_value_Ico`), closed-form rational
   and exponential thresholds `invSqrtSecCap` (`invSqrtSecCap_isRat`) and `logSecCap`, and unique
   threshold equivalence `nonconvexSecCost_le_iff_of_eq` for `nonconvexSecCost`.
3. **Convexity and exact conic reformulations**: strict convexity and convexity on `[0, 1)` for
   `invSqrtSecCost` and `logSecCost`, the rotated second-order cone equivalence
   `mem_rotatedSecondOrderCone_invSqrt_iff` and exact RSOCP epigraph characterization
   `isGreatest_invSqrtSecCost_rsocp_opt` via `ProperCone.rotatedSecondOrderCone`, and the exact
   exponential cone epigraph characterization `isGreatest_logSecCost_expCone_opt` via
   `ProperCone.exponentialCone`, `ProperCone.expTriple`, and
   `ProperCone.le_log_iff_expTriple_mem_exponentialCone`.
4. **Nonconvexity, three-phase curvature, and Erratum 3 refutation**: second-derivative proofs of
   strict convexity of `nonconvexSecCost α` on `[0, 1/4000]`, strict concavity on `[1/50, 1/10]`,
   and strict convexity on `[2/5, 1)`, yielding `not_convexOn_nonconvexSecCost` and the
   Appendix curvature refutation `not_exists_convex_then_concave_nonconvexSecCost`.

## Main declarations

Inside `namespace Papers.arxiv_2402_04250`:
- `invSqrtSecCost`, `invSqrtSecCost_def`, `invSqrtSecCost_apply`, `invSqrtSecCost_zero`,
  `continuousOn_invSqrtSecCost`, `strictMonoOn_invSqrtSecCost`,
  `tendsto_invSqrtSecCost_nhdsLT_one`.
- `invSqrtSecCap`, `invSqrtSecCap_def`, `invSqrtSecCap_apply`, `invSqrtSecCap_zero`,
  `invSqrtSecCap_mem_Ico`, `invSqrtSecCost_invSqrtSecCap`, `invSqrtSecCost_le_iff`,
  `invSqrtSecCap_isRat`.
- `logSecCost`, `logSecCost_def`, `logSecCost_apply`, `logSecCost_zero`,
  `continuousOn_logSecCost`, `strictMonoOn_logSecCost`, `tendsto_logSecCost_nhdsLT_one`.
- `logSecCap`, `logSecCap_def`, `logSecCap_apply`, `logSecCap_zero`, `logSecCap_mem_Ico`,
  `logSecCost_logSecCap`, `logSecCost_le_iff`.
- `nonconvexSecCost`, `nonconvexSecCost_def`, `nonconvexSecCost_apply`, `nonconvexSecCost_zero`,
  `continuousOn_nonconvexSecCost`, `strictMonoOn_nonconvexSecCost`,
  `tendsto_nonconvexSecCost_nhdsLT_one`, `existsUnique_nonconvexSecCap`,
  `nonconvexSecCost_le_iff_of_eq`.
- `existsUnique_budgetCap_of_strictMonoOn`.
- `strictConvexOn_invSqrtSecCost`, `convexOn_invSqrtSecCost`,
  `mem_rotatedSecondOrderCone_invSqrt_iff`, `isGreatest_invSqrtSecCost_rsocp_opt`.
- `strictConvexOn_logSecCost`, `convexOn_logSecCost`, `isGreatest_logSecCost_expCone_opt`.
- `strictConvexOn_nonconvexSecCost_low`, `strictConcaveOn_nonconvexSecCost_mid`,
  `strictConvexOn_nonconvexSecCost_high`, `not_convexOn_nonconvexSecCost`,
  `not_exists_convex_then_concave_nonconvexSecCost`.

## Source correspondence

Formalizes `main.tex`:
- Section 4.1.1 (`main.tex` lines 349–365, within `\label{subsection_model}` and
  `\label{Program:Game}`): cost definitions, budget-cap equivalences, convexity, and conic
  reformulations.
- Appendix (`main.tex` line 572): three-phase curvature analysis and convex-then-concave refutation.

## Formalization Notes

- **Appendix (`main.tex` line 572)**: The Appendix states that the nonconvex cybersecurity cost
  function $h_{\mathrm{NCF}}(s) = \alpha(1/\sqrt{1 - s} + 2/(1 + e^{-20s}) - 2)$ is "convex and
  then concave on $[0, 1]$". In fact, its second derivative is strictly positive near $0$
  ($s \in [0, 1/4000]$), strictly negative on $[1/50, 1/10]$, and strictly positive again on
  $[2/5, 1)$ as $(1 - s)^{-5/2}$ dominates the exponentially decaying logistic term. Hence no split
  point $c \in [0, 1]$ exists with $h_{\mathrm{NCF}}$ convex on $[0, c] \cap [0, 1)$ and concave
  on $[c, 1)$, as disproved in `not_exists_convex_then_concave_nonconvexSecCost`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04250

open scoped Topology

/-! ### Private analytic helpers -/

private lemma tendsto_one_sub_nhdsLT_one :
    Filter.Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Filter.Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hcont
  · exact eventually_nhdsWithin_of_forall fun _ hs ↦ sub_pos.mpr hs

private lemma tendsto_inv_sqrt_one_sub_nhdsLT_one :
    Filter.Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 - s)) (𝓝[<] 1) Filter.atTop := by
  have hsqrt : Filter.Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Real.sqrt_zero] using hcont
    · exact eventually_nhdsWithin_of_forall fun _ hy ↦ Real.sqrt_pos.mpr hy
  have hcomp : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt (1 - s)) (𝓝[<] 1) (𝓝[>] 0) :=
    hsqrt.comp tendsto_one_sub_nhdsLT_one
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hcomp

private lemma deriv2_eq_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x)
    {x : ℝ} (hx : x ∈ U) : (deriv^[2] f) x = f'' x := by
  have h_eq : deriv f =ᶠ[𝓝 x] f' :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hf' y hy).deriv
  have h_deriv2 : HasDerivAt (deriv f) (f'' x) x := (hf'' x hx).congr_of_eventuallyEq h_eq
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact h_deriv2.deriv

private noncomputable def invSqrtDeriv1 (s : ℝ) : ℝ :=
  1 / (2 * (1 - s) * Real.sqrt (1 - s))

private noncomputable def invSqrtDeriv2 (s : ℝ) : ℝ :=
  3 / (4 * (1 - s) ^ 2 * Real.sqrt (1 - s))

private lemma hasDerivAt_inv_sqrt_one_sub {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) (invSqrtDeriv1 s) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hsqrt : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
      (1 / (2 * Real.sqrt (1 - s)) * -1) s :=
    (Real.hasDerivAt_sqrt h1s.ne').comp s hsub
  have hinv := hsq.inv hsqrt.ne'
  simp only [one_div]
  refine hinv.congr_deriv ?_
  have hsq_eq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1s.le
  rw [invSqrtDeriv1, hsq_eq]
  field_simp

private lemma hasDerivAt_invSqrtDeriv1 {s : ℝ} (hs : s < 1) :
    HasDerivAt invSqrtDeriv1 (invSqrtDeriv2 s) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hsqrt : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) s := by
    simpa only [mul_neg, mul_one] using hsub.const_mul 2
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x))
      (1 / (2 * Real.sqrt (1 - s)) * -1) s :=
    (Real.hasDerivAt_sqrt h1s.ne').comp s hsub
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x) * Real.sqrt (1 - x))
      (-3 * Real.sqrt (1 - s)) s := by
    refine (hlin.mul hsq).congr_deriv ?_
    have hsq_eq : Real.sqrt (1 - s) * Real.sqrt (1 - s) = 1 - s := Real.mul_self_sqrt h1s.le
    field_simp
    nlinarith [hsq_eq]
  have hden_ne : 2 * (1 - s) * Real.sqrt (1 - s) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun x ↦ (2 * (1 - x) * Real.sqrt (1 - x))⁻¹) (invSqrtDeriv2 s) s := by
    refine (hden.inv hden_ne).congr_deriv ?_
    have hsq_eq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1s.le
    rw [invSqrtDeriv2]
    field_simp
    nlinarith [hsq_eq]
  exact hinv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [invSqrtDeriv1, one_div])

private noncomputable def sigmoid2 (s : ℝ) : ℝ :=
  2 / (1 + Real.exp (-20 * s))

private noncomputable def sigmoidDeriv1 (s : ℝ) : ℝ :=
  40 * Real.exp (-20 * s) / (1 + Real.exp (-20 * s)) ^ 2

private noncomputable def sigmoidDeriv2 (s : ℝ) : ℝ :=
  800 * Real.exp (-20 * s) * (Real.exp (-20 * s) - 1) / (1 + Real.exp (-20 * s)) ^ 3

private lemma hasDerivAt_neg_twenty_mul (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -20 * x) (-20) s := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-20 : ℝ)

private lemma hasDerivAt_sigmoid2 (s : ℝ) :
    HasDerivAt sigmoid2 (sigmoidDeriv1 s) s := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-20 * x))
      (Real.exp (-20 * s) * (-20)) s :=
    (Real.hasDerivAt_exp (-20 * s)).comp s (hasDerivAt_neg_twenty_mul s)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-20 * x))
      (Real.exp (-20 * s) * (-20)) s := hexp.const_add 1
  have hpos : 1 + Real.exp (-20 * s) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun x ↦ 2 / (1 + Real.exp (-20 * x))) (sigmoidDeriv1 s) s := by
    refine ((hasDerivAt_const s (2 : ℝ)).fun_div hden hpos).congr_deriv ?_
    rw [sigmoidDeriv1]
    field_simp
    ring
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_sigmoidDeriv1 (s : ℝ) :
    HasDerivAt sigmoidDeriv1 (sigmoidDeriv2 s) s := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-20 * x))
      (Real.exp (-20 * s) * (-20)) s :=
    (Real.hasDerivAt_exp (-20 * s)).comp s (hasDerivAt_neg_twenty_mul s)
  have hnum : HasDerivAt (fun x : ℝ ↦ 40 * Real.exp (-20 * x))
      (40 * (Real.exp (-20 * s) * (-20))) s := hexp.const_mul 40
  have hden1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-20 * x))
      (Real.exp (-20 * s) * (-20)) s := hexp.const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-20 * x)) ^ 2)
      (2 * (1 + Real.exp (-20 * s)) ^ 1 * (Real.exp (-20 * s) * (-20))) s :=
    hden1.pow 2
  have hden_ne : (1 + Real.exp (-20 * s)) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun x ↦ 40 * Real.exp (-20 * x) / (1 + Real.exp (-20 * x)) ^ 2)
      (sigmoidDeriv2 s) s := by
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    have h1e_ne : 1 + Real.exp (-20 * s) ≠ 0 := by positivity
    rw [sigmoidDeriv2]
    field_simp
    ring
  exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma not_concaveOn_of_strictConvexOn {D : Set ℝ} {f : ℝ → ℝ}
    (hsc : StrictConvexOn ℝ D f) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ¬ ConcaveOn ℝ D f := by
  intro hc
  have hlt := hsc.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hle := hc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  linarith

private lemma not_convexOn_of_strictConcaveOn {D : Set ℝ} {f : ℝ → ℝ}
    (hsc : StrictConcaveOn ℝ D f) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) :
    ¬ ConvexOn ℝ D f := by
  intro hc
  have hlt := hsc.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hle := hc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  linarith

/-! ### Cost function definitions and basic properties -/

/-- The inverse-square-root cybersecurity cost function
$h_{\mathrm{ISR}}(s) = \alpha (1 / \sqrt{1 - s} - 1)$ with parameter $\alpha$. -/
noncomputable def invSqrtSecCost (α s : ℝ) : ℝ :=
  α * (1 / Real.sqrt (1 - s) - 1)

/-- Definitional equality for `invSqrtSecCost`. -/
lemma invSqrtSecCost_def :
    invSqrtSecCost = fun α s ↦ α * (1 / Real.sqrt (1 - s) - 1) := rfl

/-- Evaluation formula for `invSqrtSecCost`. -/
@[simp, grind =] lemma invSqrtSecCost_apply (α s : ℝ) :
    invSqrtSecCost α s = α * (1 / Real.sqrt (1 - s) - 1) := rfl

/-- Zero security level incurs zero inverse-square-root cost. -/
lemma invSqrtSecCost_zero (α : ℝ) : invSqrtSecCost α 0 = 0 := by
  simp

/-- Closed-form security cap $\bar{s}_{\mathrm{ISR}}(\alpha, B) = 1 - (\alpha / (\alpha + B))^2$
solving $h_{\mathrm{ISR}}(\bar{s}) = B$. -/
noncomputable def invSqrtSecCap (α B : ℝ) : ℝ :=
  1 - (α / (α + B)) ^ 2

/-- Definitional equality for `invSqrtSecCap`. -/
lemma invSqrtSecCap_def :
    invSqrtSecCap = fun α B ↦ 1 - (α / (α + B)) ^ 2 := rfl

/-- Evaluation formula for `invSqrtSecCap`. -/
@[simp, grind =] lemma invSqrtSecCap_apply (α B : ℝ) :
    invSqrtSecCap α B = 1 - (α / (α + B)) ^ 2 := rfl

/-- Zero budget yields zero inverse-square-root security cap when `α ≠ 0`. -/
lemma invSqrtSecCap_zero {α : ℝ} (hα : α ≠ 0) : invSqrtSecCap α 0 = 0 := by
  simp [invSqrtSecCap_apply, hα]

/-- Continuity of `invSqrtSecCost α` on `[0, 1)`. -/
theorem continuousOn_invSqrtSecCost (α : ℝ) :
    ContinuousOn (invSqrtSecCost α) (Set.Ico 0 1) := by
  rw [invSqrtSecCost_def]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
  refine ContinuousOn.div continuousOn_const (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
  exact (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)).ne'

/-- Strict monotonicity of `invSqrtSecCost α` on `[0, 1)` for `0 < α`. -/
theorem strictMonoOn_invSqrtSecCost {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (invSqrtSecCost α) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hlt_sub : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  have hsqrt : Real.sqrt (1 - y) < Real.sqrt (1 - x) := Real.sqrt_lt_sqrt h1y.le hlt_sub
  have hinv : 1 / Real.sqrt (1 - x) < 1 / Real.sqrt (1 - y) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr h1y) hsqrt
  simpa only [invSqrtSecCost_apply] using mul_lt_mul_of_pos_left (sub_lt_sub_right hinv 1) hα

/-- Left-hand blowup `Filter.Tendsto (invSqrtSecCost α) (𝓝[<] 1) Filter.atTop` for `0 < α`. -/
theorem tendsto_invSqrtSecCost_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (invSqrtSecCost α) (𝓝[<] 1) Filter.atTop := by
  rw [invSqrtSecCost_def]
  exact Filter.Tendsto.const_mul_atTop hα
    (tendsto_inv_sqrt_one_sub_nhdsLT_one.atTop_add tendsto_const_nhds)

/-- The logarithmic cybersecurity cost function $h_{\log}(s) = -\alpha \ln(1 - s)$ with parameter
$\alpha$. -/
noncomputable def logSecCost (α s : ℝ) : ℝ :=
  -α * Real.log (1 - s)

/-- Definitional equality for `logSecCost`. -/
lemma logSecCost_def : logSecCost = fun α s ↦ -α * Real.log (1 - s) := rfl

/-- Evaluation formula for `logSecCost`. -/
@[simp, grind =] lemma logSecCost_apply (α s : ℝ) :
    logSecCost α s = -α * Real.log (1 - s) := rfl

/-- Zero security level incurs zero logarithmic cost. -/
lemma logSecCost_zero (α : ℝ) : logSecCost α 0 = 0 := by
  simp

/-- Closed-form security cap $\bar{s}_{\log}(\alpha, B) = 1 - \exp(-B / \alpha)$ solving
$h_{\log}(\bar{s}) = B$. -/
noncomputable def logSecCap (α B : ℝ) : ℝ :=
  1 - Real.exp (-B / α)

/-- Definitional equality for `logSecCap`. -/
lemma logSecCap_def : logSecCap = fun α B ↦ 1 - Real.exp (-B / α) := rfl

/-- Evaluation formula for `logSecCap`. -/
@[simp, grind =] lemma logSecCap_apply (α B : ℝ) :
    logSecCap α B = 1 - Real.exp (-B / α) := rfl

/-- Zero budget yields zero logarithmic security cap. -/
lemma logSecCap_zero (α : ℝ) : logSecCap α 0 = 0 := by
  simp

/-- Continuity of `logSecCost α` on `[0, 1)`. -/
theorem continuousOn_logSecCost (α : ℝ) :
    ContinuousOn (logSecCost α) (Set.Ico 0 1) := by
  rw [logSecCost_def]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.comp Real.continuousOn_log
    (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_)
  exact (sub_pos.mpr hs.2).ne'

/-- Strict monotonicity of `logSecCost α` on `[0, 1)` for `0 < α`. -/
theorem strictMonoOn_logSecCost {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (logSecCost α) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hlog : Real.log (1 - y) < Real.log (1 - x) :=
    Real.log_lt_log h1y (sub_lt_sub_left hxy 1)
  have hneg : -Real.log (1 - x) < -Real.log (1 - y) := neg_lt_neg hlog
  simpa only [logSecCost_apply, neg_mul, mul_neg] using mul_lt_mul_of_pos_left hneg hα

/-- Left-hand blowup `Filter.Tendsto (logSecCost α) (𝓝[<] 1) Filter.atTop` for `0 < α`. -/
theorem tendsto_logSecCost_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (logSecCost α) (𝓝[<] 1) Filter.atTop := by
  have hlog : Filter.Tendsto (fun s : ℝ ↦ -Real.log (1 - s)) (𝓝[<] 1) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)
  simpa only [logSecCost_def, neg_mul, ← mul_neg] using Filter.Tendsto.const_mul_atTop hα hlog

/-- The nonconvex cybersecurity cost function
$h_{\mathrm{NCF}}(s) = \alpha (1 / \sqrt{1 - s} + 2 / (1 + e^{-20s}) - 2)$. -/
noncomputable def nonconvexSecCost (α s : ℝ) : ℝ :=
  α * (1 / Real.sqrt (1 - s) + 2 / (1 + Real.exp (-20 * s)) - 2)

/-- Definitional equality for `nonconvexSecCost`. -/
lemma nonconvexSecCost_def :
    nonconvexSecCost = fun α s ↦
      α * (1 / Real.sqrt (1 - s) + 2 / (1 + Real.exp (-20 * s)) - 2) := rfl

/-- Evaluation formula for `nonconvexSecCost`. -/
@[simp, grind =] lemma nonconvexSecCost_apply (α s : ℝ) :
    nonconvexSecCost α s =
      α * (1 / Real.sqrt (1 - s) + 2 / (1 + Real.exp (-20 * s)) - 2) := rfl

/-- Zero security level incurs zero nonconvex cost. -/
lemma nonconvexSecCost_zero (α : ℝ) : nonconvexSecCost α 0 = 0 := by
  simp
  norm_num

/-- Continuity of `nonconvexSecCost α` on `[0, 1)`. -/
theorem continuousOn_nonconvexSecCost (α : ℝ) :
    ContinuousOn (nonconvexSecCost α) (Set.Ico 0 1) := by
  rw [nonconvexSecCost_def]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub (ContinuousOn.add ?_ ?_)
    continuousOn_const)
  · refine ContinuousOn.div continuousOn_const (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub continuousOn_id)) fun s hs ↦ ?_
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)).ne'
  · refine ContinuousOn.div continuousOn_const ?_ fun s _ ↦ by positivity
    exact continuousOn_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn

/-- Strict monotonicity of `nonconvexSecCost α` on `[0, 1)` for `0 < α`. -/
theorem strictMonoOn_nonconvexSecCost {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (nonconvexSecCost α) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hinv_sqrt : 1 / Real.sqrt (1 - x) < 1 / Real.sqrt (1 - y) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr h1y) (Real.sqrt_lt_sqrt h1y.le
      (sub_lt_sub_left hxy 1))
  have hexp : Real.exp (-20 * y) < Real.exp (-20 * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hsig : 2 / (1 + Real.exp (-20 * x)) < 2 / (1 + Real.exp (-20 * y)) :=
    div_lt_div_of_pos_left zero_lt_two (by positivity) (by linarith)
  simpa only [nonconvexSecCost_apply] using mul_lt_mul_of_pos_left
    (sub_lt_sub_right (add_lt_add hinv_sqrt hsig) 2) hα

/-- Left-hand blowup `Filter.Tendsto (nonconvexSecCost α) (𝓝[<] 1) Filter.atTop` for `0 < α`. -/
theorem tendsto_nonconvexSecCost_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (nonconvexSecCost α) (𝓝[<] 1) Filter.atTop := by
  rw [nonconvexSecCost_def]
  have hsig : ContinuousAt (fun s : ℝ ↦ 2 / (1 + Real.exp (-20 * s)) - 2) 1 := by
    refine ContinuousAt.sub (ContinuousAt.div continuousAt_const ?_ (by positivity))
      continuousAt_const
    exact continuousAt_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousAt
  have hsum : Filter.Tendsto
      (fun s : ℝ ↦ 1 / Real.sqrt (1 - s) + (2 / (1 + Real.exp (-20 * s)) - 2))
      (𝓝[<] 1) Filter.atTop :=
    tendsto_inv_sqrt_one_sub_nhdsLT_one.atTop_add hsig.continuousWithinAt
  simpa only [add_sub_assoc] using Filter.Tendsto.const_mul_atTop hα hsum

/-! ### General and concrete budget-cap equivalences -/

/-- For any function `h` on `[0, 1)` with `h 0 = 0`, continuity on `[0, 1)`, strict monotonicity on
`[0, 1)`, and `Filter.Tendsto h (𝓝[<] 1) Filter.atTop`, and any nonnegative budget `0 ≤ B`, there
is a unique threshold `sBar ∈ [0, 1)` solving `h sBar = B`, and for every `s ∈ [0, 1)`,
`h s ≤ B ↔ s ≤ sBar`. -/
theorem existsUnique_budgetCap_of_strictMonoOn {h : ℝ → ℝ} (h0 : h 0 = 0)
    (hcont : ContinuousOn h (Set.Ico 0 1)) (hmono : StrictMonoOn h (Set.Ico 0 1))
    (htend : Filter.Tendsto h (𝓝[<] 1) Filter.atTop) {B : ℝ} (hB : 0 ≤ B) :
    (∃! sBar ∈ Set.Ico (0 : ℝ) 1, h sBar = B) ∧
      ∀ sBar ∈ Set.Ico (0 : ℝ) 1, h sBar = B → ∀ s ∈ Set.Ico (0 : ℝ) 1, h s ≤ B ↔ s ≤ sBar := by
  have hev_top : ∀ᶠ s in 𝓝[<] 1, B < h s := htend.eventually (Filter.eventually_gt_atTop B)
  have hev_pos : ∀ᶠ s in 𝓝[<] 1, s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s₁, hs₁_gt, hs₁_pos, hs₁_lt⟩ := (hev_top.and hev_pos).exists
  have hsub : Set.Icc (0 : ℝ) s₁ ⊆ Set.Ico (0 : ℝ) 1 :=
    fun s hs ↦ ⟨hs.1, hs.2.trans_lt hs₁_lt⟩
  have hivt := intermediate_value_Ico hs₁_pos.le (hcont.mono hsub)
  have hB_mem : B ∈ Set.Ico (h 0) (h s₁) := ⟨h0.symm ▸ hB, hs₁_gt⟩
  obtain ⟨sBar, hsBar_Ico, hsBar_eq⟩ := hivt hB_mem
  have hsBar_mem : sBar ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hsBar_Ico.1, hsBar_Ico.2.trans hs₁_lt⟩
  refine ⟨⟨sBar, ⟨hsBar_mem, hsBar_eq⟩, fun s' ⟨hs', hs'_eq⟩ ↦
    hmono.injOn hs' hsBar_mem (hs'_eq.trans hsBar_eq.symm)⟩, ?_⟩
  intro sBar' hsBar' hsBar'_eq s hs
  rw [← hsBar'_eq]
  exact hmono.le_iff_le hs hsBar'

/-- For `0 < α` and `0 ≤ B`, `invSqrtSecCap α B ∈ [0, 1)`. -/
theorem invSqrtSecCap_mem_Ico {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    invSqrtSecCap α B ∈ Set.Ico (0 : ℝ) 1 := by
  have hden : 0 < α + B := add_pos_of_pos_of_nonneg hα hB
  have hratio_pos : 0 < α / (α + B) := div_pos hα hden
  have hratio_le : α / (α + B) ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right hB)
  have hsq_pos : 0 < (α / (α + B)) ^ 2 := sq_pos_of_pos hratio_pos
  have hsq_le : (α / (α + B)) ^ 2 ≤ 1 := by nlinarith
  rw [invSqrtSecCap_apply]
  exact ⟨sub_nonneg.mpr hsq_le, sub_lt_self 1 hsq_pos⟩

/-- For `0 < α` and `0 ≤ B`, `invSqrtSecCost α (invSqrtSecCap α B) = B`. -/
theorem invSqrtSecCost_invSqrtSecCap {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    invSqrtSecCost α (invSqrtSecCap α B) = B := by
  have hden : 0 < α + B := add_pos_of_pos_of_nonneg hα hB
  have hratio : 0 ≤ α / (α + B) := (div_pos hα hden).le
  rw [invSqrtSecCost_apply, invSqrtSecCap_apply, sub_sub_cancel, Real.sqrt_sq hratio]
  field_simp
  ring

/-- Budget equivalence for the inverse-square-root cost: for `0 < α`, `0 ≤ B`, and `s ∈ [0, 1)`,
`invSqrtSecCost α s ≤ B ↔ s ≤ invSqrtSecCap α B`. -/
theorem invSqrtSecCost_le_iff {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, invSqrtSecCost α s ≤ B ↔ s ≤ invSqrtSecCap α B :=
  (existsUnique_budgetCap_of_strictMonoOn (invSqrtSecCost_zero α)
    (continuousOn_invSqrtSecCost α) (strictMonoOn_invSqrtSecCost hα)
    (tendsto_invSqrtSecCost_nhdsLT_one hα) hB).2
    (invSqrtSecCap α B) (invSqrtSecCap_mem_Ico hα hB) (invSqrtSecCost_invSqrtSecCap hα hB)

/-- Rationality of the inverse-square-root security cap for rational `α > 0` and `B ≥ 0`. -/
theorem invSqrtSecCap_isRat {α B : ℚ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∃ q : ℚ, invSqrtSecCap (α : ℝ) (B : ℝ) = (q : ℝ) := by
  refine ⟨1 - (α / (α + B)) ^ 2, ?_⟩
  have hne : ((α : ℝ) + (B : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (add_pos_of_pos_of_nonneg hα hB).ne')
  apply mul_right_cancel₀ hne
  simp only [invSqrtSecCap_apply]
  push_cast
  field_simp

/-- For `0 < α` and `0 ≤ B`, `logSecCap α B ∈ [0, 1)`. -/
theorem logSecCap_mem_Ico {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    logSecCap α B ∈ Set.Ico (0 : ℝ) 1 := by
  have hexp_pos : 0 < Real.exp (-B / α) := Real.exp_pos _
  have harg : -B / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) hα.le
  have hexp_le : Real.exp (-B / α) ≤ 1 := Real.exp_le_one_iff.mpr harg
  rw [logSecCap_apply]
  exact ⟨sub_nonneg.mpr hexp_le, sub_lt_self 1 hexp_pos⟩

/-- For `α ≠ 0`, `logSecCost α (logSecCap α B) = B`. -/
theorem logSecCost_logSecCap {α B : ℝ} (hα : α ≠ 0) :
    logSecCost α (logSecCap α B) = B := by
  rw [logSecCost_apply, logSecCap_apply, sub_sub_cancel, Real.log_exp]
  field_simp

/-- Budget equivalence for the logarithmic cost: for `0 < α`, `0 ≤ B`, and `s ∈ [0, 1)`,
`logSecCost α s ≤ B ↔ s ≤ logSecCap α B`. -/
theorem logSecCost_le_iff {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, logSecCost α s ≤ B ↔ s ≤ logSecCap α B :=
  (existsUnique_budgetCap_of_strictMonoOn (logSecCost_zero α) (continuousOn_logSecCost α)
    (strictMonoOn_logSecCost hα) (tendsto_logSecCost_nhdsLT_one hα) hB).2
    (logSecCap α B) (logSecCap_mem_Ico hα hB) (logSecCost_logSecCap hα.ne')

/-- Existence and uniqueness of the budget cap for `nonconvexSecCost α` when `0 < α` and
`0 ≤ B`. -/
theorem existsUnique_nonconvexSecCap {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) :
    ∃! sBar ∈ Set.Ico (0 : ℝ) 1, nonconvexSecCost α sBar = B :=
  (existsUnique_budgetCap_of_strictMonoOn (nonconvexSecCost_zero α)
    (continuousOn_nonconvexSecCost α) (strictMonoOn_nonconvexSecCost hα)
    (tendsto_nonconvexSecCost_nhdsLT_one hα) hB).1

/-- Budget equivalence for the nonconvex cost: for `0 < α` and `sBar ∈ [0, 1)` solving
`nonconvexSecCost α sBar = B`, `nonconvexSecCost α s ≤ B ↔ s ≤ sBar` for every `s ∈ [0, 1)`. -/
theorem nonconvexSecCost_le_iff_of_eq {α B sBar : ℝ} (hα : 0 < α)
    (hsBar : sBar ∈ Set.Ico (0 : ℝ) 1) (heq : nonconvexSecCost α sBar = B) :
    ∀ s ∈ Set.Ico (0 : ℝ) 1, nonconvexSecCost α s ≤ B ↔ s ≤ sBar := by
  have hB : 0 ≤ B := by
    rw [← heq, ← nonconvexSecCost_zero α]
    exact (strictMonoOn_nonconvexSecCost hα).monotoneOn (Set.left_mem_Ico.mpr zero_lt_one) hsBar
      hsBar.1
  exact (existsUnique_budgetCap_of_strictMonoOn (nonconvexSecCost_zero α)
    (continuousOn_nonconvexSecCost α) (strictMonoOn_nonconvexSecCost hα)
    (tendsto_nonconvexSecCost_nhdsLT_one hα) hB).2 sBar hsBar heq

/-! ### Convexity and exact conic reformulations -/

/-- Strict convexity of `invSqrtSecCost α` on `[0, 1)` for `0 < α`. -/
theorem strictConvexOn_invSqrtSecCost {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ico 0 1) (invSqrtSecCost α) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ico 0 1) (continuousOn_invSqrtSecCost α) ?_
  intro s hs
  have hf' : ∀ x ∈ Set.Iio (1 : ℝ),
      HasDerivAt (invSqrtSecCost α) (α * invSqrtDeriv1 x) x := fun x hx ↦ by
    simpa only [invSqrtSecCost_def] using
      ((hasDerivAt_inv_sqrt_one_sub hx).sub_const 1).const_mul α
  have hf'' : ∀ x ∈ Set.Iio (1 : ℝ),
      HasDerivAt (fun y ↦ α * invSqrtDeriv1 y) (α * invSqrtDeriv2 x) x :=
    fun x hx ↦ (hasDerivAt_invSqrtDeriv1 hx).const_mul α
  rw [deriv2_eq_of_hasDerivAt isOpen_Iio hf' hf'' hs.2, invSqrtDeriv2]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  positivity

/-- Convexity of `invSqrtSecCost α` on `[0, 1)` for `0 < α`. -/
theorem convexOn_invSqrtSecCost {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ico 0 1) (invSqrtSecCost α) :=
  (strictConvexOn_invSqrtSecCost hα).convexOn

/-- Rotated second-order cone reformulation of the auxiliary constraints
`0 ≤ sNL`, `0 ≤ tNL`, `sNL ^ 2 ≤ 1 - s`, and `1 ≤ sNL * tNL` when `s ≤ 1`. -/
theorem mem_rotatedSecondOrderCone_invSqrt_iff {s sNL tNL : ℝ} (hs : s ≤ 1) :
    (0 ≤ sNL ∧ 0 ≤ tNL ∧ sNL ^ 2 ≤ 1 - s ∧ 1 ≤ sNL * tNL) ↔
      (WithLp.toLp 2 (WithLp.toLp 2 ((1 - s) / 2, (1 : ℝ)), sNL) ∈
        ProperCone.rotatedSecondOrderCone ℝ ∧
       WithLp.toLp 2 (WithLp.toLp 2 (sNL / 2, tNL), (1 : ℝ)) ∈
        ProperCone.rotatedSecondOrderCone ℝ) := by
  simp only [ProperCone.mem_rotatedSecondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs]
  have h1s : 0 ≤ (1 - s) / 2 := div_nonneg (sub_nonneg.mpr hs) zero_le_two
  constructor
  · rintro ⟨hsNL, htNL, hsq, hprod⟩
    refine ⟨⟨h1s, zero_le_one, ?_⟩, ⟨div_nonneg hsNL zero_le_two, htNL, ?_⟩⟩
    · linarith
    · norm_num; linarith
  · rintro ⟨⟨_, _, hsq⟩, ⟨hsNL, htNL, hprod⟩⟩
    norm_num at hprod
    exact ⟨by linarith, htNL, by linarith, by linarith⟩

/-- Exact rotated second-order cone epigraph characterization of `-invSqrtSecCost α s` for
`0 < α` and `s < 1`. -/
theorem isGreatest_invSqrtSecCost_rsocp_opt {α s : ℝ} (hα : 0 < α) (hs : s < 1) :
    IsGreatest
      {v : ℝ | ∃ sNL tNL : ℝ,
        WithLp.toLp 2 (WithLp.toLp 2 ((1 - s) / 2, (1 : ℝ)), sNL) ∈
          ProperCone.rotatedSecondOrderCone ℝ ∧
        WithLp.toLp 2 (WithLp.toLp 2 (sNL / 2, tNL), (1 : ℝ)) ∈
          ProperCone.rotatedSecondOrderCone ℝ ∧
        v = -α * (tNL - 1)}
      (-invSqrtSecCost α s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
  refine ⟨⟨Real.sqrt (1 - s), 1 / Real.sqrt (1 - s), ?_⟩, ?_⟩
  · have hcones := (mem_rotatedSecondOrderCone_invSqrt_iff
      (sNL := Real.sqrt (1 - s)) (tNL := 1 / Real.sqrt (1 - s)) hs.le).mp
      ⟨hsqrt_pos.le, by positivity, (Real.sq_sqrt h1s.le).le,
        by rw [mul_one_div_cancel hsqrt_pos.ne']⟩
    refine ⟨hcones.1, hcones.2, ?_⟩
    simp only [invSqrtSecCost_apply]
    ring
  · rintro v ⟨sNL, tNL, hcone1, hcone2, rfl⟩
    obtain ⟨hsNL, htNL, hsq, hprod⟩ :=
      (mem_rotatedSecondOrderCone_invSqrt_iff hs.le).mpr ⟨hcone1, hcone2⟩
    have hsNL_le : sNL ≤ Real.sqrt (1 - s) := Real.le_sqrt_of_sq_le hsq
    have hprod_sqrt : 1 ≤ Real.sqrt (1 - s) * tNL :=
      hprod.trans (mul_le_mul_of_nonneg_right hsNL_le htNL)
    have htNL_ge : 1 / Real.sqrt (1 - s) ≤ tNL := (div_le_iff₀' hsqrt_pos).mpr hprod_sqrt
    rw [invSqrtSecCost_apply]
    nlinarith

/-- Strict convexity of `logSecCost α` on `[0, 1)` for `0 < α`. -/
theorem strictConvexOn_logSecCost {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ico 0 1) (logSecCost α) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ico 0 1) (continuousOn_logSecCost α) ?_
  intro s hs
  have hf' : ∀ x ∈ Set.Iio (1 : ℝ), HasDerivAt (logSecCost α) (α / (1 - x)) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr hx
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * -1) x :=
      (Real.hasDerivAt_log h1x.ne').comp x hsub
    simpa only [logSecCost_def] using (hlog.const_mul (-α)).congr_deriv (by field_simp)
  have hf'' : ∀ x ∈ Set.Iio (1 : ℝ),
      HasDerivAt (fun y : ℝ ↦ α / (1 - y)) (α / (1 - x) ^ 2) x := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr hx
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
    exact ((hasDerivAt_const x α).fun_div hsub h1x.ne').congr_deriv (by ring)
  rw [deriv2_eq_of_hasDerivAt isOpen_Iio hf' hf'' hs.2]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  positivity

/-- Convexity of `logSecCost α` on `[0, 1)` for `0 < α`. -/
theorem convexOn_logSecCost {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ (Set.Ico 0 1) (logSecCost α) :=
  (strictConvexOn_logSecCost hα).convexOn

/-- Exact exponential cone epigraph characterization of `-logSecCost α s` for `0 < α` and
`s < 1`, using the canonical `ProperCone.exponentialCone` (`ProperCone.expTriple tNL 1 (1 - s)`
corresponding to MOSEK's `(1 - s, 1, tNL)` coordinate ordering). -/
theorem isGreatest_logSecCost_expCone_opt {α s : ℝ} (hα : 0 < α) (hs : s < 1) :
    IsGreatest
      {v : ℝ | ∃ tNL : ℝ,
        ProperCone.expTriple tNL 1 (1 - s) ∈ ProperCone.exponentialCone ∧ v = α * tNL}
      (-logSecCost α s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  refine ⟨⟨Real.log (1 - s),
      (ProperCone.le_log_iff_expTriple_mem_exponentialCone h1s).mp le_rfl, ?_⟩, ?_⟩
  · simp only [logSecCost_apply]
    ring
  · rintro v ⟨tNL, htNL, rfl⟩
    have htNL_le : tNL ≤ Real.log (1 - s) :=
      (ProperCone.le_log_iff_expTriple_mem_exponentialCone h1s).mpr htNL
    rw [logSecCost_apply]
    nlinarith

/-! ### Nonconvexity, three-phase curvature, and Erratum 3 refutation -/

private lemma nonconvexSecCost_deriv2_eq {α s : ℝ} (hs : s < 1) :
    (deriv^[2] (nonconvexSecCost α)) s = α * (invSqrtDeriv2 s + sigmoidDeriv2 s) := by
  have hf' : ∀ x ∈ Set.Iio (1 : ℝ),
      HasDerivAt (nonconvexSecCost α) (α * (invSqrtDeriv1 x + sigmoidDeriv1 x)) x :=
    fun x hx ↦ by
      have h1 := ((hasDerivAt_inv_sqrt_one_sub hx).add (hasDerivAt_sigmoid2 x)).sub_const 2
      have h2 := h1.const_mul α
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [nonconvexSecCost_apply, sigmoid2, Pi.add_apply])
  have hf'' : ∀ x ∈ Set.Iio (1 : ℝ),
      HasDerivAt (fun y ↦ α * (invSqrtDeriv1 y + sigmoidDeriv1 y))
        (α * (invSqrtDeriv2 x + sigmoidDeriv2 x)) x := fun x hx ↦
    ((hasDerivAt_invSqrtDeriv1 hx).add (hasDerivAt_sigmoidDeriv1 x)).const_mul α
  exact deriv2_eq_of_hasDerivAt isOpen_Iio hf' hf'' hs

/-- Low-security strict convexity of `nonconvexSecCost α` on `[0, 1 / 4000]` for `0 < α`. -/
theorem strictConvexOn_nonconvexSecCost_low {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Icc 0 (1 / 4000)) (nonconvexSecCost α) := by
  have hsub : Set.Icc (0 : ℝ) (1 / 4000) ⊆ Set.Ico 0 1 :=
    fun s hs ↦ ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
  refine strictConvexOn_of_deriv2_pos' (convex_Icc 0 (1 / 4000))
    ((continuousOn_nonconvexSecCost α).mono hsub) fun s hs ↦ ?_
  rw [nonconvexSecCost_deriv2_eq (hsub hs).2]
  have h1s_pos : 0 < 1 - s := by linarith [hs.2]
  have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
  have hsqrt_le : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.mpr h1s_le
  have hsqrt_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s_pos
  have hden1_le : 4 * (1 - s) ^ 2 * Real.sqrt (1 - s) ≤ 4 := by
    have hsq_le : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hinv_lb : (3 / 4 : ℝ) ≤ invSqrtDeriv2 s := by
    rw [invSqrtDeriv2, le_div_iff₀ (by positivity)]
    linarith
  have ht0 : 0 ≤ 20 * s := by linarith [hs.1]
  have ht_le : 20 * s ≤ 1 / 200 := by linarith [hs.2]
  have hE_ge : 199 / 200 ≤ Real.exp (-20 * s) := by
    have hadd : -20 * s + 1 ≤ Real.exp (-20 * s) := Real.add_one_le_exp (-20 * s)
    linarith
  have hE_le : Real.exp (-20 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1E_ge : 399 / 200 ≤ 1 + Real.exp (-20 * s) := by linarith
  have h1E_cube : (6 : ℝ) ≤ (1 + Real.exp (-20 * s)) ^ 3 := by
    have hpow : (399 / 200 : ℝ) ^ 3 ≤ (1 + Real.exp (-20 * s)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1E_ge 3
    linarith
  have hnum_ub : 800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) ≤ 4 := by
    have h1 : 1 - Real.exp (-20 * s) ≤ 1 / 200 := by linarith
    have h2 : 800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) ≤ 800 * 1 * (1 / 200) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by norm_num)) h1 (by linarith) (by positivity)
    linarith
  have hsig_lb : (-2 / 3 : ℝ) ≤ sigmoidDeriv2 s := by
    rw [sigmoidDeriv2, le_div_iff₀ (by positivity)]
    nlinarith
  have hsum_pos : 0 < invSqrtDeriv2 s + sigmoidDeriv2 s := by linarith
  exact mul_pos hα hsum_pos

/-- Intermediate strict concavity of `nonconvexSecCost α` on `[1 / 50, 1 / 10]` for `0 < α`. -/
theorem strictConcaveOn_nonconvexSecCost_mid {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Icc (1 / 50) (1 / 10)) (nonconvexSecCost α) := by
  have hsub : Set.Icc (1 / 50 : ℝ) (1 / 10) ⊆ Set.Ico 0 1 :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine strictConcaveOn_of_deriv2_neg' (convex_Icc (1 / 50) (1 / 10))
    ((continuousOn_nonconvexSecCost α).mono hsub) fun s hs ↦ ?_
  rw [nonconvexSecCost_deriv2_eq (hsub hs).2]
  have h1s_ge : (9 / 10 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have hsqrt_ge : (9 / 10 : ℝ) ≤ Real.sqrt (1 - s) := by
    calc
      (9 / 10 : ℝ) = Real.sqrt ((9 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt (by linarith)
  have hden1_ge : (2916 / 1000 : ℝ) ≤ 4 * (1 - s) ^ 2 * Real.sqrt (1 - s) := by
    have hsq_ge : (81 / 100 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith
    nlinarith
  have hinv_ub : invSqrtDeriv2 s ≤ 250 / 243 := by
    rw [invSqrtDeriv2, div_le_iff₀ (by positivity)]
    linarith
  have ht_lb : (2 / 5 : ℝ) ≤ 20 * s := by linarith [hs.1]
  have ht_ub : 20 * s ≤ 2 := by linarith [hs.2]
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_neg2 : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
    have hpow : (1 / 2 : ℝ) ^ 4 ≤ (Real.exp (-1 / 2)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 4
    have heq : (Real.exp (-1 / 2)) ^ 4 = Real.exp (-2) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hE_ge : (1 / 16 : ℝ) ≤ Real.exp (-20 * s) :=
    hexp_neg2.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_25 : (7 / 5 : ℝ) ≤ Real.exp (2 / 5) := by
    linarith [Real.add_one_le_exp (2 / 5 : ℝ)]
  have hE_le : Real.exp (-20 * s) ≤ 5 / 7 := by
    have h1 : Real.exp (-20 * s) ≤ Real.exp (-2 / 5) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2 / 5) = (Real.exp (2 / 5))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    have h3 : (Real.exp (2 / 5))⁻¹ ≤ (7 / 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_25
    linarith
  have h1E_le : 1 + Real.exp (-20 * s) ≤ 2 := by linarith
  have h1E_cube : (1 + Real.exp (-20 * s)) ^ 3 ≤ 8 := by
    have hpow : (1 + Real.exp (-20 * s)) ^ 3 ≤ (2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1E_le 3
    linarith
  have hnum_lb : (100 / 7 : ℝ) ≤ 800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) := by
    have h1 : (2 / 7 : ℝ) ≤ 1 - Real.exp (-20 * s) := by linarith
    have h2 : 800 * (1 / 16 : ℝ) * (2 / 7) ≤
        800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE_ge (by norm_num)) h1 (by norm_num) (by positivity)
    linarith
  have hsig_ub : sigmoidDeriv2 s ≤ -25 / 14 := by
    rw [sigmoidDeriv2, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum_neg : invSqrtDeriv2 s + sigmoidDeriv2 s < 0 := by linarith
  exact mul_neg_of_pos_of_neg hα hsum_neg

/-- High-security strict convexity of `nonconvexSecCost α` on `[2 / 5, 1)` for `0 < α`. -/
theorem strictConvexOn_nonconvexSecCost_high {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ico (2 / 5) 1) (nonconvexSecCost α) := by
  have hsub : Set.Ico (2 / 5 : ℝ) 1 ⊆ Set.Ico 0 1 :=
    fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  refine strictConvexOn_of_deriv2_pos' (convex_Ico (2 / 5) 1)
    ((continuousOn_nonconvexSecCost α).mono hsub) fun s hs ↦ ?_
  rw [nonconvexSecCost_deriv2_eq hs.2]
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h1s_le : 1 - s ≤ 3 / 5 := by linarith [hs.1]
  have hsqrt_le : Real.sqrt (1 - s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s_pos
  have hden1_le : 4 * (1 - s) ^ 2 * Real.sqrt (1 - s) ≤ 36 / 25 := by
    have hsq_le : (1 - s) ^ 2 ≤ 9 / 25 := by nlinarith
    nlinarith
  have hinv_lb : (25 / 12 : ℝ) ≤ invSqrtDeriv2 s := by
    rw [invSqrtDeriv2, le_div_iff₀ (by positivity)]
    linarith
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp_two : (5 : ℝ) ≤ Real.exp 2 := by
    have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 4
    have heq : (Real.exp (1 / 2)) ^ 4 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hexp_eight : (625 : ℝ) ≤ Real.exp 8 := by
    have hpow : (5 : ℝ) ^ 4 ≤ (Real.exp 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp_two 4
    have heq : (Real.exp 2) ^ 4 = Real.exp 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hexp_ge : (625 : ℝ) ≤ Real.exp (20 * s) :=
    hexp_eight.trans (Real.exp_le_exp.mpr (by linarith [hs.1]))
  have hE_le : Real.exp (-20 * s) ≤ 1 / 625 := by
    rw [show (-20 : ℝ) * s = -(20 * s) by ring, Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num) hexp_ge
  have h1E_ge : (1 : ℝ) ≤ (1 + Real.exp (-20 * s)) ^ 3 :=
    one_le_pow₀ (by linarith [Real.exp_pos (-20 * s)])
  have hnum_ub : 800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) ≤ 32 / 25 := by
    have h1 : 1 - Real.exp (-20 * s) ≤ 1 := by linarith [Real.exp_pos (-20 * s)]
    have h2 : 800 * Real.exp (-20 * s) * (1 - Real.exp (-20 * s)) ≤ 800 * (1 / 625) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by norm_num)) h1
        (sub_nonneg.mpr (hE_le.trans (by norm_num))) (by positivity)
    linarith
  have hsig_lb : (-32 / 25 : ℝ) ≤ sigmoidDeriv2 s := by
    rw [sigmoidDeriv2, le_div_iff₀ (by positivity)]
    nlinarith
  have hsum_pos : 0 < invSqrtDeriv2 s + sigmoidDeriv2 s := by linarith
  exact mul_pos hα hsum_pos

/-- Nonconvexity of `nonconvexSecCost α` on `[0, 1)` for `0 < α`. -/
theorem not_convexOn_nonconvexSecCost {α : ℝ} (hα : 0 < α) :
    ¬ ConvexOn ℝ (Set.Ico 0 1) (nonconvexSecCost α) := by
  intro hconv
  have hmid : ConvexOn ℝ (Set.Icc (1 / 50) (1 / 10)) (nonconvexSecCost α) :=
    hconv.subset (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (convex_Icc (1 / 50) (1 / 10))
  exact not_convexOn_of_strictConcaveOn (strictConcaveOn_nonconvexSecCost_mid hα)
    (by norm_num : (1 / 50 : ℝ) ∈ Set.Icc (1 / 50) (1 / 10))
    (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc (1 / 50) (1 / 10))
    (by norm_num) hmid

/-- Erratum 3 refutation of `main.tex` line 572: for `0 < α`, there exists no split point
`c ∈ [0, 1]` such that `nonconvexSecCost α` is convex on `[0, c] ∩ [0, 1)` and concave on
`[c, 1)`. -/
theorem not_exists_convex_then_concave_nonconvexSecCost {α : ℝ} (hα : 0 < α) :
    ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1,
      ConvexOn ℝ (Set.Icc 0 c ∩ Set.Ico 0 1) (nonconvexSecCost α) ∧
      ConcaveOn ℝ (Set.Ico c 1) (nonconvexSecCost α) := by
  rintro ⟨c, -, hL, hR⟩
  rcases le_or_gt c (2 / 5) with hc | hc
  · have hconc_high : ConcaveOn ℝ (Set.Ico (2 / 5) 1) (nonconvexSecCost α) :=
      hR.subset (fun s hs ↦ ⟨hc.trans hs.1, hs.2⟩) (convex_Ico (2 / 5) 1)
    exact not_concaveOn_of_strictConvexOn (strictConvexOn_nonconvexSecCost_high hα)
      (by norm_num : (2 / 5 : ℝ) ∈ Set.Ico (2 / 5) 1)
      (by norm_num : (4 / 5 : ℝ) ∈ Set.Ico (2 / 5) 1)
      (by norm_num) hconc_high
  · have hconv_mid : ConvexOn ℝ (Set.Icc (1 / 50) (1 / 10)) (nonconvexSecCost α) :=
      hL.subset (fun s hs ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2, hc]⟩,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩) (convex_Icc (1 / 50) (1 / 10))
    exact not_convexOn_of_strictConcaveOn (strictConcaveOn_nonconvexSecCost_mid hα)
      (by norm_num : (1 / 50 : ℝ) ∈ Set.Icc (1 / 50) (1 / 10))
      (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc (1 / 50) (1 / 10))
      (by norm_num) hconv_mid

end Papers.arxiv_2402_04250
