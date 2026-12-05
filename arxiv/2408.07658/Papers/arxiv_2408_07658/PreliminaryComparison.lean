module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.BoundedTwoVarComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Characterization of the Two-Variable Gini Mean Comparison Set

This module establishes, under standard Lean axioms, the explicit characterization of the
two-variable comparison relation $\Gamma_2(I)$ on non-degenerate positive intervals
$I \subseteq (0, \infty)$ satisfying $\inf I = 0$ or $\sup I = \infty$, and re-exports the
bounded-interval characterization from `BoundedTwoVarComparison`, completing the $\Gamma_2(I)$
part of Theorem 2 in Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with fixed
number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniCompSet_two_of_sInf_eq_zero_or_not_bddAbove`: characterization of
  $\Gamma_2(I)$ via $r + s \le p + q$, $\lambda(r, s) \le \lambda(p, q)$, and
  $\mu(r, s) \le \mu(p, q)$ when $\inf I = 0$ or $I$ is unbounded above.
* `Papers.arxiv_2408_07658.giniCompSet_two_of_bddAbove_sInf_pos`: re-exported characterization of
  $\Gamma_2(I)$ on bounded-above positive intervals with $0 < \inf I < \sup I$.

## Source correspondence

* Section 2, Theorem 2, parts concerning $\Gamma_2(I)$:
  `giniCompSet_two_of_sInf_eq_zero_or_not_bddAbove`,
  `giniCompSet_two_of_bddAbove_sInf_pos`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u :=
    funext fun u ↦ Real.tanh_eq_sinh_div_cosh u
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp
  linarith

private theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private theorem continuous_tanh : Continuous Real.tanh :=
  differentiable_tanh.continuous

private theorem strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos x) 2)

private theorem continuous_tanh_convexComb (a b : ℝ) :
    Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * a + θ * b) :=
  continuous_tanh.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

private theorem abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  have hle : ∀ t ≥ 0, Real.tanh t ≤ t := by
    intro t ht
    let h : ℝ → ℝ := fun u ↦ u - Real.tanh u
    have hdiff : Differentiable ℝ h := differentiable_id.sub differentiable_tanh
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hdiff.continuous.continuousOn hdiff.differentiableOn fun u hu ↦ ?_
      have hd : HasDerivAt h (1 - 1 / Real.cosh u ^ 2) u :=
        (hasDerivAt_id u).sub (hasDerivAt_tanh u)
      rw [hd.deriv]
      have hc : 1 ≤ Real.cosh u ^ 2 := by
        nlinarith [Real.one_le_cosh u]
      have hdiv : 1 / Real.cosh u ^ 2 ≤ 1 := div_le_one_of_le₀ hc (sq_nonneg _)
      linarith
    have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [h] at h0
    rw [Real.tanh_zero, sub_zero] at h0
    linarith
  rcases le_total 0 z with hz | hz
  · have hpos : 0 ≤ Real.tanh z := by
      rw [← Real.tanh_zero]
      exact strictMono_tanh.monotone hz
    rw [abs_of_nonneg hpos, abs_of_nonneg hz]
    exact hle z hz
  · have hneg : Real.tanh z ≤ 0 := by
      rw [← Real.tanh_zero]
      exact strictMono_tanh.monotone hz
    rw [abs_of_nonpos hneg, abs_of_nonpos hz, ← Real.tanh_neg]
    exact hle (-z) (neg_nonneg.mpr hz)

private theorem abs_tanh_sub_self_le_cube (z : ℝ) : |Real.tanh z - z| ≤ |z| ^ 3 := by
  have hnonneg : ∀ t ≥ 0, |Real.tanh t - t| ≤ t ^ 3 := by
    intro t ht
    let g : ℝ → ℝ := fun u ↦ u - Real.tanh u
    have hg_deriv : ∀ u, HasDerivAt g (Real.tanh u ^ 2) u := by
      intro u
      have hd := (hasDerivAt_id u).sub (hasDerivAt_tanh u)
      have hval : 1 - 1 / Real.cosh u ^ 2 = Real.tanh u ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh u, div_pow]
        have hsq := Real.cosh_sq_sub_sinh_sq u
        have hcne : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
        field_simp
        linarith
      rw [hval] at hd
      exact hd
    have hlo : 0 ≤ g t := by
      have hmono : Monotone g := monotone_of_deriv_nonneg
        (fun u ↦ (hg_deriv u).differentiableAt)
        (fun u ↦ by rw [(hg_deriv u).deriv]; exact sq_nonneg _)
      have h0 := hmono ht
      dsimp only [g] at h0 ⊢
      rwa [Real.tanh_zero, sub_self] at h0
    have hhi : g t ≤ t ^ 3 := by
      let q : ℝ → ℝ := fun u ↦ u ^ 3 - g u
      have hq_diff : Differentiable ℝ q :=
        (differentiable_pow 3).sub (differentiable_id.sub differentiable_tanh)
      have hq_mono : MonotoneOn q (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          hq_diff.continuous.continuousOn hq_diff.differentiableOn fun u hu ↦ ?_
        rw [interior_Ici] at hu
        have hu_pos : 0 < u := hu
        have hdq : HasDerivAt q (3 * u ^ 2 - Real.tanh u ^ 2) u := by
          have hp3 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * u ^ 2) u := by
            simpa using hasDerivAt_pow 3 u
          exact hp3.sub (hg_deriv u)
        rw [hdq.deriv]
        have habs := abs_tanh_le_abs u
        rw [abs_of_pos hu_pos] at habs
        have hsq : Real.tanh u ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hu_pos])
        nlinarith
      have h0 := hq_mono (Set.mem_Ici.mpr le_rfl) ht ht
      dsimp only [q, g] at h0
      rw [Real.tanh_zero] at h0
      linarith
    have hrew : |Real.tanh t - t| = g t := by
      rw [← abs_neg, neg_sub]
      exact abs_of_nonneg hlo
    rwa [hrew]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact hnonneg z hz
  · rw [abs_of_nonpos hz]
    have h := hnonneg (-z) (neg_nonneg.mpr hz)
    have heq : |Real.tanh (-z) - (-z)| = |Real.tanh z - z| := by
      rw [Real.tanh_neg, ← abs_neg]
      congr 1
      ring
    rwa [heq] at h

private theorem tendsto_inv_atTop_zero :
    Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun z hz ↦ ?_⟩
  have hz_gt : ε⁻¹ < z := lt_of_lt_of_le (lt_add_one _) hz
  have hz_pos : 0 < z := lt_trans (inv_pos.mpr hε) hz_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hz_pos)]
  exact (inv_lt_comm₀ hz_pos hε).mpr hz_gt

private theorem log_cosh_eq_abs (z : ℝ) :
    Real.log (Real.cosh z) = |z| - Real.log 2 + Real.log (1 + Real.exp (-2 * |z|)) := by
  rw [← Real.cosh_abs z, Real.cosh_eq]
  have hsum : Real.exp |z| + Real.exp (-|z|) = Real.exp |z| * (1 + Real.exp (-2 * |z|)) := by
    have hmul : Real.exp |z| * Real.exp (-2 * |z|) = Real.exp (-|z|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have h1pos : 0 < 1 + Real.exp (-2 * |z|) := by positivity
  rw [hsum, Real.log_div (mul_pos (Real.exp_pos _) h1pos).ne' two_ne_zero,
    Real.log_mul (Real.exp_pos _).ne' h1pos.ne', Real.log_exp]
  ring

private theorem log_cosh_bounds (z : ℝ) :
    |z| - Real.log 2 ≤ Real.log (Real.cosh z) ∧ Real.log (Real.cosh z) ≤ |z| := by
  constructor
  · rw [log_cosh_eq_abs]
    have hlog_pos : 0 ≤ Real.log (1 + Real.exp (-2 * |z|)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-2 * |z|)])
    linarith
  · have hcosh_le : Real.cosh z ≤ Real.exp |z| := by
      rw [← Real.cosh_abs z, Real.cosh_eq]
      have hexp_le : Real.exp (-|z|) ≤ Real.exp |z| :=
        Real.exp_le_exp.mpr (by linarith [abs_nonneg z])
      linarith
    calc Real.log (Real.cosh z) ≤ Real.log (Real.exp |z|) :=
          Real.log_le_log (Real.cosh_pos z) hcosh_le
      _ = |z| := Real.log_exp |z|

private theorem sub_div_two_le_log_one_add_sub {y₁ y₂ : ℝ}
    (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    (y₂ - y₁) / 2 ≤ Real.log (1 + y₂) - Real.log (1 + y₁) := by
  let h : ℝ → ℝ := fun y ↦ Real.log (1 + y) - y / 2
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (continuous_id.div_const 2).continuousOn
    exact (continuous_const.add continuous_id).continuousOn.log fun u hu ↦ by
      change 1 + u ≠ 0
      linarith [hu.1]
  have hd_on : ∀ y ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt h ((1 + y)⁻¹ - 1 / 2) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_pos : 0 < 1 + y := by linarith [hy.1]
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log hy_pos.ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const 2
    exact (hlog.sub hlin).congr_deriv (by rw [one_div])
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun y hy ↦ (hd_on y hy).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [(hd_on y hy).deriv]
    rw [interior_Icc] at hy
    have hy_pos : 0 < 1 + y := by linarith [hy.1]
    have hinv : 1 / 2 ≤ (1 + y)⁻¹ := by
      rw [one_div, inv_le_inv₀ two_pos hy_pos]
      linarith [hy.2]
    linarith
  have hle := hmono ⟨hy₁, hy₁₂.trans hy₂⟩ ⟨hy₁.trans hy₁₂, hy₂⟩ hy₁₂
  dsimp only [h] at hle
  linarith


/-- Explicit characterization of $\Gamma_2(I)$ on a nonempty order-connected positive interval
$I \subseteq (0, \infty)$ satisfying $\inf I = 0$ or $\sup I = \infty$: a parameter pair
$((r, s), (p, q))$ belongs to $\Gamma_2(I)$ if and only if $r + s \le p + q$,
$\lambda(r, s) \le \lambda(p, q)$, and $\mu(r, s) \le \mu(p, q)$. -/
theorem giniCompSet_two_of_sInf_eq_zero_or_not_bddAbove {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (hunb : sInf I = 0 ∨ ¬ BddAbove I) :
    giniCompSet 2 I =
      { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
          giniLambda param.1.1 param.1.2 ≤ giniLambda param.2.1 param.2.2 ∧
          giniMu param.1.1 param.1.2 ≤ giniMu param.2.1 param.2.2 } := by
  have h0 : sInf (I * I⁻¹) = 0 := (sInf_mul_inv_eq_zero_iff hIpos hIne).mpr hunb
  rw [giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero hIpos hIne hIint (by omega) h0]
  have hIoi_iff : ∀ r s p q : ℝ,
      ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Ioi 0) ↔
        ∀ u > 0, phi (r * u) (s * u) ≤ phi (p * u) (q * u) := by
    intro r s p q
    constructor
    · intro h u hu
      have hIcc_sub : Set.Icc (Real.exp (-u)) (Real.exp u) ⊆ Set.Ioi 0 := fun z hz ↦
        lt_of_lt_of_le (Real.exp_pos (-u)) hz.1
      have hle_exp : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      have hlt_exp : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      have ha' : 0 < sInf (Set.Icc (Real.exp (-u)) (Real.exp u)) := by
        rw [csInf_Icc hle_exp]; exact Real.exp_pos (-u)
      have hab' : sInf (Set.Icc (Real.exp (-u)) (Real.exp u)) <
          sSup (Set.Icc (Real.exp (-u)) (Real.exp u)) := by
        rw [csInf_Icc hle_exp, csSup_Icc hle_exp]; exact hlt_exp
      have hU_eq : (1 / 2 : ℝ) * Real.log (sSup (Set.Icc (Real.exp (-u)) (Real.exp u)) /
          sInf (Set.Icc (Real.exp (-u)) (Real.exp u))) = u := by
        rw [csInf_Icc hle_exp, csSup_Icc hle_exp, ← Real.exp_sub, Real.log_exp]
        ring
      have hIcc_mem : ((r, s), (p, q)) ∈ giniCompSet 2
          (Set.Icc (sInf (Set.Icc (Real.exp (-u)) (Real.exp u)))
            (sSup (Set.Icc (Real.exp (-u)) (Real.exp u)))) := by
        rw [csInf_Icc hle_exp, csSup_Icc hle_exp]
        exact giniCompSet_anti_set hIcc_sub 2 h
      exact (giniCompSet_two_Icc_iff_forall_phi ha' hab').mp hIcc_mem u ⟨hu, by rw [hU_eq]⟩
    · intro h
      rw [mem_giniCompSet_iff]
      intro x hx
      have hx0 : 0 < x 0 := hx 0
      have hx1 : 0 < x 1 := hx 1
      rcases eq_or_lt_of_le (min_le_max : min (x 0) (x 1) ≤ max (x 0) (x 1)) with heq | hlt
      · have hx_eq : x 0 = x 1 := by
          have h1 : min (x 0) (x 1) ≤ x 0 := min_le_left _ _
          have h2 : x 0 ≤ max (x 0) (x 1) := le_max_left _ _
          have h3 : min (x 0) (x 1) ≤ x 1 := min_le_right _ _
          have h4 : x 1 ≤ max (x 0) (x 1) := le_max_right _ _
          linarith
        have hx_const : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i <;> [rfl; exact hx_eq.symm]
        rw [hx_const, giniMean_const (by omega) hx0, giniMean_const (by omega) hx0]
      · let a₀ : ℝ := min (x 0) (x 1)
        let b₀ : ℝ := max (x 0) (x 1)
        have ha₀ : 0 < a₀ := lt_min hx0 hx1
        have ha' : 0 < sInf (Set.Icc a₀ b₀) := by rw [csInf_Icc hlt.le]; exact ha₀
        have hab' : sInf (Set.Icc a₀ b₀) < sSup (Set.Icc a₀ b₀) := by
          rw [csInf_Icc hlt.le, csSup_Icc hlt.le]; exact hlt
        have hIcc_mem : ((r, s), (p, q)) ∈ giniCompSet 2
            (Set.Icc (sInf (Set.Icc a₀ b₀)) (sSup (Set.Icc a₀ b₀))) := by
          rw [giniCompSet_two_Icc_iff_forall_phi ha' hab']
          intro u hu
          exact h u hu.1
        rw [csInf_Icc hlt.le, csSup_Icc hlt.le] at hIcc_mem
        exact mem_giniCompSet_iff.mp hIcc_mem x fun i ↦ by
          fin_cases i
          · exact ⟨min_le_left _ _, le_max_left _ _⟩
          · exact ⟨min_le_right _ _, le_max_right _ _⟩
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  change ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Ioi 0) ↔
    r + s ≤ p + q ∧ giniLambda r s ≤ giniLambda p q ∧ giniMu r s ≤ giniMu p q
  rw [hIoi_iff]
  have hlim_mu : ∀ a b : ℝ,
      Filter.Tendsto (fun M : ℝ ↦ phi (a * M) (b * M)) Filter.atTop (nhds (giniMu a b)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [giniMu_self]
      simp only [phi_self]
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [Real.sign_of_neg ha]
        have h1 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (2 * a * M)) Filter.atTop (nhds 0) := by
          have hc : Filter.Tendsto (fun M : ℝ ↦ (2 * a) * M) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
          exact (Real.tendsto_exp_atBot.comp hc).congr fun M ↦ by simp
        have hlim' : Filter.Tendsto (fun M : ℝ ↦ -(1 - Real.exp (2 * a * M)) /
            (1 + Real.exp (2 * a * M))) Filter.atTop (nhds (-(1 - 0) / (1 + 0))) :=
          ((tendsto_const_nhds.sub h1).neg).div (tendsto_const_nhds.add h1) (by norm_num)
        have hval : -(1 - (0 : ℝ)) / (1 + 0) = -1 := by ring
        rw [hval] at hlim'
        refine hlim'.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with M _
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hpos : 0 < Real.exp (-(a * M)) := Real.exp_pos _
        have hmul : Real.exp (-(a * M)) * Real.exp (2 * a * M) = Real.exp (a * M) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hmul]
        have hne1 : Real.exp (-(a * M)) ≠ 0 := hpos.ne'
        have hne2 : 1 + Real.exp (2 * a * M) ≠ 0 := by positivity
        field_simp; ring
      · simp
      · rw [Real.sign_of_pos ha]
        have h1 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (-2 * a * M)) Filter.atTop (nhds 0) := by
          have hc : Filter.Tendsto (fun M : ℝ ↦ (-2 * a) * M) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
          exact (Real.tendsto_exp_atBot.comp hc).congr fun M ↦ by simp
        have hlim' : Filter.Tendsto (fun M : ℝ ↦ (1 - Real.exp (-2 * a * M)) /
            (1 + Real.exp (-2 * a * M))) Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
          (tendsto_const_nhds.sub h1).div (tendsto_const_nhds.add h1) (by norm_num)
        have hval : (1 - (0 : ℝ)) / (1 + 0) = 1 := by ring
        rw [hval] at hlim'
        refine hlim'.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with M _
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hmul : Real.exp (a * M) * Real.exp (-2 * a * M) = Real.exp (-(a * M)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hmul]
        have hne2 : 1 + Real.exp (-2 * a * M) ≠ 0 := by positivity
        field_simp
    · rw [giniMu_of_ne hab]
      have hinv0 : Filter.Tendsto (fun M : ℝ ↦
          (Real.log (1 + Real.exp (-2 * |a * M|)) -
            Real.log (1 + Real.exp (-2 * |b * M|))) / ((a - b) * M))
          Filter.atTop (nhds 0) := by
        have hbound : ∀ M ≥ 1,
            |(Real.log (1 + Real.exp (-2 * |a * M|)) -
              Real.log (1 + Real.exp (-2 * |b * M|))) / ((a - b) * M)| ≤
              (2 * Real.log 2 / |a - b|) * M⁻¹ := by
          intro M hM
          have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
          have hsub_ne : |a - b| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab)
          have hexp_a : Real.exp (-2 * |a * M|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (a * M)])
          have hexp_b : Real.exp (-2 * |b * M|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (b * M)])
          have hlog1 : 0 ≤ Real.log (1 + Real.exp (-2 * |a * M|)) ∧
              Real.log (1 + Real.exp (-2 * |a * M|)) ≤ Real.log 2 :=
            ⟨Real.log_nonneg (by linarith [Real.exp_pos (-2 * |a * M|)]),
              Real.log_le_log (by positivity) (by linarith)⟩
          have hlog2 : 0 ≤ Real.log (1 + Real.exp (-2 * |b * M|)) ∧
              Real.log (1 + Real.exp (-2 * |b * M|)) ≤ Real.log 2 :=
            ⟨Real.log_nonneg (by linarith [Real.exp_pos (-2 * |b * M|)]),
              Real.log_le_log (by positivity) (by linarith)⟩
          have hden_abs : |(a - b) * M| = |a - b| * M := by rw [abs_mul, abs_of_pos hM_pos]
          rw [abs_div, hden_abs, div_le_iff₀ (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) hM_pos)]
          have hdiff : |Real.log (1 + Real.exp (-2 * |a * M|)) -
              Real.log (1 + Real.exp (-2 * |b * M|))| ≤ 2 * Real.log 2 := by
            rw [abs_le]; constructor <;> linarith [Real.log_nonneg one_le_two]
          calc |Real.log (1 + Real.exp (-2 * |a * M|)) -
                  Real.log (1 + Real.exp (-2 * |b * M|))|
              ≤ 2 * Real.log 2 := hdiff
            _ = (2 * Real.log 2 / |a - b|) * M⁻¹ * (|a - b| * M) := by
                have hMne : M ≠ 0 := hM_pos.ne'
                field_simp
        have hlim_inv : Filter.Tendsto (fun M : ℝ ↦ (2 * Real.log 2 / |a - b|) * M⁻¹)
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := 2 * Real.log 2 / |a - b|)).mul
            tendsto_inv_atTop_zero
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_inv
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        rw [Real.norm_eq_abs]
        exact hbound M hM
      have htot := (tendsto_const_nhds (x := (|a| - |b|) / (a - b))).add hinv0
      rw [add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with M hM
      have hne : a * M ≠ b * M := fun h0 ↦ hab (mul_right_cancel₀ hM.ne' h0)
      rw [phi_of_ne hne, log_cosh_eq_abs, log_cosh_eq_abs, abs_mul, abs_mul, abs_of_pos hM]
      have hsub : a * M - b * M = (a - b) * M := by ring
      have hMne : M ≠ 0 := hM.ne'
      have hne_ab : a - b ≠ 0 := sub_ne_zero.mpr hab
      rw [hsub]; field_simp; ring
  have h1_minus_phi_pos : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → 0 < a → ∀ M > 0,
      1 - phi (a * M) (b * M) =
        if b = 0 then (Real.log 2 - Real.log (1 + Real.exp (-2 * a * M))) / (a * M)
        else if a = b then 2 * Real.exp (-2 * a * M) / (1 + Real.exp (-2 * a * M))
        else (Real.log (1 + Real.exp (-2 * b * M)) -
          Real.log (1 + Real.exp (-2 * a * M))) / ((a - b) * M) := by
    intro a b hb0 hba ha0 M hM
    have hMne : M ≠ 0 := hM.ne'
    symm
    split_ifs with hb_eq hab_eq
    · subst hb_eq
      have hne : a * M ≠ 0 := by simp [ha0.ne', hMne]
      rw [zero_mul, phi_of_ne hne, log_cosh_eq_abs, log_cosh_eq_abs, abs_zero, mul_zero,
        Real.exp_zero, abs_of_pos (mul_pos ha0 hM)]
      have h12 : (1 : ℝ) + 1 = 2 := by ring
      rw [h12, sub_zero]
      field_simp; ring
    · subst hab_eq
      rw [phi_self, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hmul : Real.exp (a * M) * Real.exp (-2 * a * M) = Real.exp (-(a * M)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hmul]
      have hne2 : 1 + Real.exp (-2 * a * M) ≠ 0 := by positivity
      field_simp; ring
    · have hne : a * M ≠ b * M := fun h0 ↦ hab_eq (mul_right_cancel₀ hMne h0)
      rw [phi_of_ne hne, log_cosh_eq_abs, log_cosh_eq_abs,
        abs_of_pos (mul_pos ha0 hM), abs_of_nonneg (mul_nonneg hb0 hM.le)]
      have hsub : a * M - b * M = (a - b) * M := by ring
      have hne_ab : a - b ≠ 0 := sub_ne_zero.mpr hab_eq
      rw [hsub]; field_simp; ring
  have hmu_eq_one_iff : ∀ u v : ℝ, giniMu u v = 1 ↔ 0 ≤ u ∧ 0 ≤ v ∧ 0 < u + v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [giniMu_self]
      rcases lt_trichotomy u 0 with h | rfl | h
      · rw [Real.sign_of_neg h]; constructor <;> [intro heq; rintro ⟨hu, _⟩] <;> linarith
      · simp
      · rw [Real.sign_of_pos h]; exact ⟨fun _ ↦ ⟨h.le, h.le, by linarith⟩, fun _ ↦ rfl⟩
    · rw [giniMu_of_ne huv]
      constructor
      · intro heq
        have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
        have habs : |u| - |v| = u - v := (div_eq_one_iff_eq hsub_ne).mp heq
        have hu_nn : 0 ≤ u := by
          by_contra hlt; push Not at hlt
          rcases le_total 0 v with hv | hv
          · rw [abs_of_neg hlt, abs_of_nonneg hv] at habs
            linarith
          · rw [abs_of_neg hlt, abs_of_nonpos hv] at habs
            exact huv (by linarith)
        have hv_nn : 0 ≤ v := by
          by_contra hlt; push Not at hlt
          rw [abs_of_nonneg hu_nn, abs_of_neg hlt] at habs
          exact huv (by linarith)
        refine ⟨hu_nn, hv_nn, ?_⟩
        rcases eq_or_lt_of_le hu_nn with rfl | hpos
        · exact lt_of_le_of_ne (by linarith) (fun h0 ↦ huv (by linarith))
        · linarith
      · rintro ⟨hu, hv, _⟩
        rw [abs_of_nonneg hu, abs_of_nonneg hv, div_self (sub_ne_zero.mpr huv)]
  have hmu_neg_neg : ∀ u v : ℝ, giniMu (-u) (-v) = -giniMu u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [giniMu_self, Real.sign_neg]
    · have hne : -u ≠ -v := neg_inj.ne.mpr huv
      rw [giniMu_of_ne hne, giniMu_of_ne huv, abs_neg, abs_neg]
      have hsub : -u - -v = -(u - v) := by ring
      rw [hsub, div_neg]
  have hmu_bounds : ∀ u v : ℝ, -1 ≤ giniMu u v ∧ giniMu u v ≤ 1 := by
    intro u v
    by_cases huv : u = v
    · subst huv; rw [giniMu_self]
      rcases lt_trichotomy u 0 with h | rfl | h
      · rw [Real.sign_of_neg h]; norm_num
      · simp
      · rw [Real.sign_of_pos h]; norm_num
    · rw [giniMu_of_ne huv]
      have hsub := abs_abs_sub_abs_le_abs_sub u v
      have habs_le : -|u - v| ≤ |u| - |v| ∧ |u| - |v| ≤ |u - v| := abs_le.mp hsub
      rcases lt_or_gt_of_ne huv with h1 | h1
      · constructor
        · rw [le_div_iff_of_neg (sub_neg.mpr h1), neg_one_mul]
          linarith [habs_le.2, abs_of_neg (sub_neg.mpr h1)]
        · rw [div_le_one_of_neg (sub_neg.mpr h1)]
          linarith [habs_le.1, abs_of_neg (sub_neg.mpr h1)]
      · constructor
        · rw [le_div_iff₀ (sub_pos.mpr h1), neg_one_mul]
          linarith [habs_le.1, abs_of_pos (sub_pos.mpr h1)]
        · rw [div_le_one (sub_pos.mpr h1)]
          linarith [habs_le.2, abs_of_pos (sub_pos.mpr h1)]
  have hgap_phi_nonneg : ∀ {u₁ v₁ u₂ v₂ : ℝ},
      0 ≤ u₁ → 0 ≤ v₁ → 0 < u₁ + v₁ → 0 ≤ u₂ → 0 ≤ v₂ → 0 < u₂ + v₂ →
      min u₁ v₁ < min u₂ v₂ →
      ∀ᶠ M in Filter.atTop, phi (u₁ * M) (v₁ * M) < phi (u₂ * M) (v₂ * M) := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hs1 hu2 hv2 hs2 hmin_lt
    let a₁ : ℝ := max u₁ v₁
    let b₁ : ℝ := min u₁ v₁
    let a₂ : ℝ := max u₂ v₂
    let b₂ : ℝ := min u₂ v₂
    have hb1_nn : 0 ≤ b₁ := le_min hu1 hv1
    have ha1_pos : 0 < a₁ := by
      by_contra hle; push Not at hle
      have h1 : u₁ ≤ 0 := (le_max_left u₁ v₁).trans hle
      have h2 : v₁ ≤ 0 := (le_max_right u₁ v₁).trans hle
      linarith
    have hb2_nn : 0 ≤ b₂ := le_min hu2 hv2
    have ha2_pos : 0 < a₂ := by
      by_contra hle; push Not at hle
      have h1 : u₂ ≤ 0 := (le_max_left u₂ v₂).trans hle
      have h2 : v₂ ≤ 0 := (le_max_right u₂ v₂).trans hle
      linarith
    have hphi_rew1 : ∀ M, phi (u₁ * M) (v₁ * M) = phi (a₁ * M) (b₁ * M) := fun M ↦ by
      rcases le_total u₁ v₁ with huv | hvu
      · rw [show a₁ = v₁ from max_eq_right huv, show b₁ = u₁ from min_eq_left huv, phi_symm]
      · rw [show a₁ = u₁ from max_eq_left hvu, show b₁ = v₁ from min_eq_right hvu]
    have hphi_rew2 : ∀ M, phi (u₂ * M) (v₂ * M) = phi (a₂ * M) (b₂ * M) := fun M ↦ by
      rcases le_total u₂ v₂ with huv | hvu
      · rw [show a₂ = v₂ from max_eq_right huv, show b₂ = u₂ from min_eq_left huv, phi_symm]
      · rw [show a₂ = u₂ from max_eq_left hvu, show b₂ = v₂ from min_eq_right hvu]
    change b₁ < b₂ at hmin_lt
    have hb2_pos : 0 < b₂ := lt_of_le_of_lt hb1_nn hmin_lt
    have hhi2 : ∀ᶠ M in Filter.atTop,
        1 - phi (a₂ * M) (b₂ * M) ≤
          max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) := by
      by_cases hab2 : a₂ = b₂
      · filter_upwards [Filter.eventually_gt_atTop 0] with M hM
        rw [h1_minus_phi_pos hb2_nn min_le_max ha2_pos M hM,
          ite_eq_right hb2_pos.ne', ite_eq_left hab2]
        have hden : 1 ≤ 1 + Real.exp (-2 * a₂ * M) := by linarith [Real.exp_pos (-2 * a₂ * M)]
        calc 2 * Real.exp (-2 * a₂ * M) / (1 + Real.exp (-2 * a₂ * M))
            ≤ 2 * Real.exp (-2 * a₂ * M) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
          _ = 2 * Real.exp (-2 * b₂ * M) := by rw [div_one, hab2]
          _ ≤ max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      · have hab2_lt : b₂ < a₂ := lt_of_le_of_ne min_le_max (Ne.symm hab2)
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
        rw [h1_minus_phi_pos hb2_nn min_le_max ha2_pos M hM_pos,
          ite_eq_right hb2_pos.ne', ite_eq_right hab2]
        have hlog_le : Real.log (1 + Real.exp (-2 * b₂ * M)) -
            Real.log (1 + Real.exp (-2 * a₂ * M)) ≤ Real.exp (-2 * b₂ * M) := by
          have h1 : Real.log (1 + Real.exp (-2 * b₂ * M)) ≤ Real.exp (-2 * b₂ * M) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h2 : 0 ≤ Real.log (1 + Real.exp (-2 * a₂ * M)) :=
            Real.log_nonneg (by linarith [Real.exp_pos (-2 * a₂ * M)])
          linarith
        have hden_ge : a₂ - b₂ ≤ (a₂ - b₂) * M := le_mul_of_one_le_right (sub_pos.mpr hab2_lt).le hM
        calc (Real.log (1 + Real.exp (-2 * b₂ * M)) - Real.log (1 + Real.exp (-2 * a₂ * M))) /
              ((a₂ - b₂) * M)
            ≤ Real.exp (-2 * b₂ * M) / ((a₂ - b₂) * M) :=
              div_le_div_of_nonneg_right hlog_le (mul_pos (sub_pos.mpr hab2_lt) hM_pos).le
          _ ≤ Real.exp (-2 * b₂ * M) / (a₂ - b₂) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hab2_lt) hden_ge
          _ = (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) := by ring
          _ ≤ max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    rcases eq_or_lt_of_le hb1_nn with hb1_zero | hb1_pos
    · have hlim1 : Filter.Tendsto (fun M : ℝ ↦ M * (1 - phi (a₁ * M) (b₁ * M)))
          Filter.atTop (nhds (Real.log 2 / a₁)) := by
        have hexp0 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (-2 * a₁ * M)) Filter.atTop (nhds 0) := by
          have hc : Filter.Tendsto (fun M : ℝ ↦ (-2 * a₁) * M) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
          exact (Real.tendsto_exp_atBot.comp hc).congr fun M ↦ by simp
        have hlog0 : Filter.Tendsto (fun M : ℝ ↦ Real.log (1 + Real.exp (-2 * a₁ * M)))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun M : ℝ ↦ 1 + Real.exp (-2 * a₁ * M)) Filter.atTop
              (nhds 1) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
          have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
          rwa [Real.log_one] at h
        have hlim' : Filter.Tendsto
            (fun M : ℝ ↦ (Real.log 2 - Real.log (1 + Real.exp (-2 * a₁ * M))) / a₁)
            Filter.atTop (nhds (Real.log 2 / a₁)) := by
          simpa using (tendsto_const_nhds.sub hlog0).div_const a₁
        refine hlim'.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with M hM
        rw [h1_minus_phi_pos hb1_nn min_le_max ha1_pos M hM, ite_eq_left hb1_zero.symm]
        have hgoal : (Real.log 2 - Real.log (1 + Real.exp (-2 * a₁ * M))) / a₁ =
            M * ((Real.log 2 - Real.log (1 + Real.exp (-2 * a₁ * M))) / (a₁ * M)) := by
          have ha1_ne : a₁ ≠ 0 := ha1_pos.ne'
          have hMne : M ≠ 0 := hM.ne'
          field_simp
        exact hgoal
      have hlim2 : Filter.Tendsto (fun M : ℝ ↦ M * (1 - phi (a₂ * M) (b₂ * M)))
          Filter.atTop (nhds 0) := by
        have hMe0 : Filter.Tendsto
            (fun M : ℝ ↦ max 2 (1 / (a₂ - b₂)) * (M * Real.exp (-2 * b₂ * M)))
            Filter.atTop (nhds 0) := by
          have hmul0 : Filter.Tendsto (fun M : ℝ ↦ M * Real.exp (-2 * b₂ * M))
              Filter.atTop (nhds 0) := by
            have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have hc : Filter.Tendsto (fun M : ℝ ↦ (2 * b₂) * M) Filter.atTop Filter.atTop :=
              Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
            have hcomp := (h.comp hc).const_mul (1 / (2 * b₂))
            rw [mul_zero] at hcomp
            refine hcomp.congr fun M ↦ ?_
            dsimp only [Function.comp_def]
            have hb2ne : b₂ ≠ 0 := hb2_pos.ne'
            simp only [pow_one]
            have harg : -(2 * b₂ * M) = -2 * b₂ * M := by ring
            rw [harg]
            field_simp
          simpa using hmul0.const_mul (max 2 (1 / (a₂ - b₂)))
        have hphi_le_one : ∀ M > 0, phi (a₂ * M) (b₂ * M) ≤ 1 := by
          intro M _
          rw [← hphi_rew2 M, phi_eq_integral_tanh]
          have hcont : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * (v₂ * M) + θ * (u₂ * M)) :=
            continuous_tanh.comp
              (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const))
          have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
            (hcont.intervalIntegrable 0 1)
            ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 1)
            fun θ _ ↦ ?_
          · simpa using hmono
          · rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _)]
            rw [Real.sinh_eq, Real.cosh_eq]
            linarith [Real.exp_pos (-((1 - θ) * (v₂ * M) + θ * (u₂ * M)))]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' ?_ ?_ hMe0
        · filter_upwards [Filter.eventually_gt_atTop 0] with M hM
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hM.le (sub_nonneg.mpr (hphi_le_one M hM)))]
          exact mul_nonneg hM.le (sub_nonneg.mpr (hphi_le_one M hM))
        · filter_upwards [hhi2, Filter.eventually_gt_atTop 0] with M hle hM
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hM.le (sub_nonneg.mpr (hphi_le_one M hM)))]
          calc M * (1 - phi (a₂ * M) (b₂ * M))
              ≤ M * (max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M)) :=
                mul_le_mul_of_nonneg_left hle hM.le
            _ = max 2 (1 / (a₂ - b₂)) * (M * Real.exp (-2 * b₂ * M)) := by ring
      have hpos_lim : 0 < Real.log 2 / a₁ - 0 := by
        rw [sub_zero]
        exact div_pos (Real.log_pos one_lt_two) ha1_pos
      have hlt_ev := ((hlim1.sub hlim2).eventually (Ioi_mem_nhds hpos_lim)).and
        (Filter.eventually_gt_atTop 0)
      filter_upwards [hlt_ev] with M ⟨hsub, hM⟩
      rw [hphi_rew1 M, hphi_rew2 M]
      have hmul : M * (1 - phi (a₂ * M) (b₂ * M)) < M * (1 - phi (a₁ * M) (b₁ * M)) := by linarith
      have hsub2 := mul_lt_mul_iff_right₀ hM |>.mp hmul
      linarith
    · let c₁ : ℝ := if a₁ = b₁ then 1 else 1 / (4 * (a₁ - b₁))
      have hc1_pos : 0 < c₁ := by
        dsimp only [c₁]; split_ifs with h
        · exact zero_lt_one
        · have : b₁ < a₁ := lt_of_le_of_ne min_le_max (Ne.symm h); positivity
      have hlo1 : ∀ᶠ M in Filter.atTop,
          c₁ * (Real.exp (-2 * b₁ * M) / M) ≤ 1 - phi (a₁ * M) (b₁ * M) := by
        by_cases hab1 : a₁ = b₁
        · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
          have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
          rw [h1_minus_phi_pos hb1_nn min_le_max ha1_pos M hM_pos,
            ite_eq_right hb1_pos.ne', ite_eq_left hab1]
          have hc1_eq : c₁ = 1 := ite_eq_left hab1
          rw [hc1_eq, one_mul]
          have ha_eq : max u₁ v₁ = b₁ := hab1
          rw [ha_eq]
          have hexp_le : Real.exp (-2 * b₁ * M) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          have hden : 1 + Real.exp (-2 * b₁ * M) ≤ 2 := by linarith
          calc Real.exp (-2 * b₁ * M) / M ≤ Real.exp (-2 * b₁ * M) :=
                div_le_self (Real.exp_pos _).le hM
            _ = 2 * Real.exp (-2 * b₁ * M) / 2 := by ring
            _ ≤ 2 * Real.exp (-2 * b₁ * M) / (1 + Real.exp (-2 * b₁ * M)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        · have hab1_lt : b₁ < a₁ := lt_of_le_of_ne min_le_max (Ne.symm hab1)
          have hexp_small : ∀ᶠ M in Filter.atTop,
              Real.exp (-2 * a₁ * M) ≤ (1 / 2) * Real.exp (-2 * b₁ * M) := by
            have hlim0 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (-2 * (a₁ - b₁) * M))
                Filter.atTop (nhds 0) := by
              have hc : Filter.Tendsto (fun M : ℝ ↦ (-2 * (a₁ - b₁)) * M)
                  Filter.atTop Filter.atBot :=
                Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
              exact (Real.tendsto_exp_atBot.comp hc).congr fun M ↦ by simp
            filter_upwards [hlim0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
              with M hM
            have hmul : Real.exp (-2 * a₁ * M) =
                Real.exp (-2 * b₁ * M) * Real.exp (-2 * (a₁ - b₁) * M) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hmul]
            linarith [mul_le_mul_of_nonneg_left hM (Real.exp_pos (-2 * b₁ * M)).le]
          filter_upwards [hexp_small, Filter.eventually_ge_atTop 1] with M hsmall hM
          have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
          rw [h1_minus_phi_pos hb1_nn min_le_max ha1_pos M hM_pos,
            ite_eq_right hb1_pos.ne', ite_eq_right hab1]
          have hc1_eq : c₁ = 1 / (4 * (a₁ - b₁)) := ite_eq_right hab1
          rw [hc1_eq]
          have hy1_nn : 0 ≤ Real.exp (-2 * a₁ * M) := (Real.exp_pos _).le
          have hy12 : Real.exp (-2 * a₁ * M) ≤ Real.exp (-2 * b₁ * M) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hy2_le : Real.exp (-2 * b₁ * M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hsub_log := sub_div_two_le_log_one_add_sub hy1_nn hy12 hy2_le
          have hquarter : (1 / 4 : ℝ) * Real.exp (-2 * b₁ * M) ≤
              (Real.exp (-2 * b₁ * M) - Real.exp (-2 * a₁ * M)) / 2 := by linarith
          have hdiv := div_le_div_of_nonneg_right (hquarter.trans hsub_log)
            (mul_pos (sub_pos.mpr hab1_lt) hM_pos).le
          have hgoal : 1 / (4 * (a₁ - b₁)) * (Real.exp (-2 * b₁ * M) / M) =
              1 / 4 * Real.exp (-2 * b₁ * M) / ((a₁ - b₁) * M) := by
            have h1 : a₁ - b₁ ≠ 0 := (sub_pos.mpr hab1_lt).ne'
            have h2 : M ≠ 0 := hM_pos.ne'
            field_simp
          rw [hgoal]
          exact hdiv
      have hratio : Filter.Tendsto
          (fun M : ℝ ↦ M * Real.exp (-2 * (b₂ - b₁) * M)) Filter.atTop (nhds 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hc : Filter.Tendsto (fun M : ℝ ↦ (2 * (b₂ - b₁)) * M) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id
        have hcomp := (h.comp hc).const_mul (1 / (2 * (b₂ - b₁)))
        rw [mul_zero] at hcomp
        refine hcomp.congr fun M ↦ ?_
        dsimp only [Function.comp_def]
        have hne : b₂ - b₁ ≠ 0 := (sub_pos.mpr hmin_lt).ne'
        simp only [pow_one]
        have harg : -(2 * (b₂ - b₁) * M) = -2 * (b₂ - b₁) * M := by ring
        rw [harg]; field_simp
      have hconst_lt : Filter.Tendsto
          (fun M : ℝ ↦ (max 2 (1 / (a₂ - b₂)) / c₁) * (M * Real.exp (-2 * (b₂ - b₁) * M)))
          Filter.atTop (nhds 0) := by
        simpa using hratio.const_mul (max 2 (1 / (a₂ - b₂)) / c₁)
      have hev_lt : ∀ᶠ M in Filter.atTop,
          max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) <
            c₁ * (Real.exp (-2 * b₁ * M) / M) := by
        filter_upwards [hconst_lt.eventually (Iio_mem_nhds zero_lt_one),
          Filter.eventually_gt_atTop 0] with M hM_lt hM_pos
        have hM_lt' : max 2 (1 / (a₂ - b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) < c₁ := by
          have h1 := mul_lt_mul_of_pos_right hM_lt hc1_pos
          rw [one_mul] at h1
          have hc1ne : c₁ ≠ 0 := hc1_pos.ne'
          have h1_eq : max 2 (1 / (a₂ - b₂)) / c₁ * (M * Real.exp (-2 * (b₂ - b₁) * M)) * c₁ =
              max 2 (1 / (a₂ - b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) := by
            field_simp
          rwa [← h1_eq]
        have hmul_exp := mul_lt_mul_of_pos_right hM_lt' (Real.exp_pos (-2 * b₁ * M))
        have hexp_eq : Real.exp (-2 * (b₂ - b₁) * M) * Real.exp (-2 * b₁ * M) =
            Real.exp (-2 * b₂ * M) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) * M <
            c₁ * Real.exp (-2 * b₁ * M) := by
          calc max 2 (1 / (a₂ - b₂)) * Real.exp (-2 * b₂ * M) * M
              = max 2 (1 / (a₂ - b₂)) * M *
                  (Real.exp (-2 * (b₂ - b₁) * M) * Real.exp (-2 * b₁ * M)) := by
                  rw [hexp_eq]; ring
            _ = max 2 (1 / (a₂ - b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) *
                  Real.exp (-2 * b₁ * M) := by
                  ring
            _ < c₁ * Real.exp (-2 * b₁ * M) := hmul_exp
        have h2 := (lt_div_iff₀ hM_pos).mpr h1
        simpa only [mul_div_assoc] using h2
      filter_upwards [hlo1, hhi2, hev_lt] with M h1 h2 hlt
      rw [hphi_rew1 M, hphi_rew2 M]; linarith
  have hlam_nonneg_of_not_nonpos : ∀ u v : ℝ, ¬ (u ≤ 0 ∧ v ≤ 0) → 0 ≤ giniLambda u v := by
    intro u v hnot
    by_cases h1 : 0 ≤ u ∧ 0 ≤ v
    · rw [giniLambda_of_nonneg h1.1 h1.2]; exact le_min h1.1 h1.2
    · rw [giniLambda_def, ite_eq_right h1, ite_eq_right hnot]
  have hlam_nonpos_of_not_nonneg : ∀ u v : ℝ, ¬ (0 ≤ u ∧ 0 ≤ v) → giniLambda u v ≤ 0 := by
    intro u v hnot
    by_cases h2 : u ≤ 0 ∧ v ≤ 0
    · rw [giniLambda_of_nonpos h2.1 h2.2]; exact max_le h2.1 h2.2
    · rw [giniLambda_def, ite_eq_right hnot, ite_eq_right h2]
  constructor
  · intro h
    have hmu : giniMu r s ≤ giniMu p q :=
      le_of_tendsto_of_tendsto (hlim_mu r s) (hlim_mu p q)
        (Filter.eventually_gt_atTop 0 |>.mono fun M hM ↦ h M hM)
    have hsum_le : r + s ≤ p + q := by
      have hdiv : ∀ u > 0, phi (r * u) (s * u) / u ≤ phi (p * u) (q * u) / u := fun u hu ↦
        div_le_div_of_nonneg_right (h u hu) hu.le
      have hev : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0),
          phi (r * u) (s * u) / u ≤ phi (p * u) (q * u) / u := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hdiv u hu
      have hlim := le_of_tendsto_of_tendsto (tendsto_phi_scale_div_zero r s)
        (tendsto_phi_scale_div_zero p q) hev
      linarith
    have hlam_le : giniLambda r s ≤ giniLambda p q := by
      rcases lt_trichotomy (giniLambda r s) 0 with hlam_neg | hlam_zero | hlam_pos
      · by_contra hnot; push Not at hnot
        have hrs_np : r ≤ 0 ∧ s ≤ 0 := by
          by_contra h1; exact absurd hlam_neg (not_lt.mpr (hlam_nonneg_of_not_nonpos r s h1))
        have hpq_np : p ≤ 0 ∧ q ≤ 0 := by
          by_contra h1; exact absurd (hlam_neg.trans' hnot)
            (not_lt.mpr (hlam_nonneg_of_not_nonpos p q h1))
        rw [giniLambda_of_nonpos hrs_np.1 hrs_np.2] at hlam_neg hnot
        rw [giniLambda_of_nonpos hpq_np.1 hpq_np.2] at hnot
        have hneg_lt : min (-r) (-s) < min (-p) (-q) := by
          rw [min_neg_neg, min_neg_neg]; exact neg_lt_neg hnot
        have hpq_sum_pos : 0 < -p + -q := by
          have hp_le : p ≤ max p q := le_max_left p q
          have hq_le : q ≤ max p q := le_max_right p q
          linarith only [hp_le, hq_le, hlam_neg, hnot]
        have hrs_sum_pos : 0 < -r + -s := by
          have hr_le : r ≤ max r s := le_max_left r s
          have hs_le : s ≤ max r s := le_max_right r s
          linarith only [hr_le, hs_le, hlam_neg]
        have hgap := hgap_phi_nonneg (u₁ := -r) (v₁ := -s) (u₂ := -p) (v₂ := -q)
          (by linarith only [hrs_np.1]) (by linarith only [hrs_np.2]) hrs_sum_pos
          (by linarith only [hpq_np.1]) (by linarith only [hpq_np.2]) hpq_sum_pos hneg_lt
        obtain ⟨M, hM_lt, hM_pos⟩ := (hgap.and (Filter.eventually_gt_atTop 0)).exists
        have h1 : phi (-p * M) (-q * M) = -phi (p * M) (q * M) := by simp_rw [neg_mul, phi_neg_neg]
        have h2 : phi (-r * M) (-s * M) = -phi (r * M) (s * M) := by simp_rw [neg_mul, phi_neg_neg]
        rw [h1, h2] at hM_lt
        have hM := h M hM_pos
        linarith only [hM, hM_lt]
      · by_contra hnot; push Not at hnot
        have hpq_np : p ≤ 0 ∧ q ≤ 0 := by
          by_contra h1; exact absurd (hlam_zero.symm ▸ hnot)
            (not_lt.mpr (hlam_nonneg_of_not_nonpos p q h1))
        rw [giniLambda_of_nonpos hpq_np.1 hpq_np.2] at hnot
        have hmax_pq_neg : max p q < 0 := by linarith only [hlam_zero, hnot]
        have hpq_sum_pos : 0 < -p + -q := by
          have hp_le : p ≤ max p q := le_max_left p q
          have hq_le : q ≤ max p q := le_max_right p q
          linarith only [hp_le, hq_le, hmax_pq_neg]
        have hmu_pq : giniMu p q = -1 := by
          have h1 := (hmu_eq_one_iff (-p) (-q)).mpr
            ⟨by linarith only [hpq_np.1], by linarith only [hpq_np.2], hpq_sum_pos⟩
          rw [hmu_neg_neg] at h1; linarith only [h1]
        have hmu_rs : giniMu r s = -1 :=
          le_antisymm (by linarith only [hmu, hmu_pq]) (hmu_bounds r s).1
        have hneg_rs := (hmu_eq_one_iff (-r) (-s)).mp (by rw [hmu_neg_neg, hmu_rs]; ring)
        have hlam_rs_max : max r s = 0 := by
          rw [giniLambda_of_nonpos (by linarith only [hneg_rs.1]) (by linarith only [hneg_rs.2.1])]
            at hlam_zero
          exact hlam_zero
        have hneg_lt : min (-r) (-s) < min (-p) (-q) := by
          rw [min_neg_neg, min_neg_neg, hlam_rs_max, neg_zero]
          exact neg_pos.mpr hmax_pq_neg
        have hgap := hgap_phi_nonneg (u₁ := -r) (v₁ := -s) (u₂ := -p) (v₂ := -q)
          hneg_rs.1 hneg_rs.2.1 hneg_rs.2.2
          (by linarith only [hpq_np.1]) (by linarith only [hpq_np.2]) hpq_sum_pos hneg_lt
        obtain ⟨M, hM_lt, hM_pos⟩ := (hgap.and (Filter.eventually_gt_atTop 0)).exists
        have h1 : phi (-p * M) (-q * M) = -phi (p * M) (q * M) := by simp_rw [neg_mul, phi_neg_neg]
        have h2 : phi (-r * M) (-s * M) = -phi (r * M) (s * M) := by simp_rw [neg_mul, phi_neg_neg]
        rw [h1, h2] at hM_lt
        have hM := h M hM_pos
        linarith only [hM, hM_lt]
      · by_contra hnot; push Not at hnot
        have hrs_nn : 0 ≤ r ∧ 0 ≤ s := by
          by_contra h1; exact absurd hlam_pos (not_lt.mpr (hlam_nonpos_of_not_nonneg r s h1))
        rw [giniLambda_of_nonneg hrs_nn.1 hrs_nn.2] at hlam_pos hnot
        have hrs_sum_pos : 0 < r + s := by
          have hr_ge : min r s ≤ r := min_le_left r s
          have hs_ge : min r s ≤ s := min_le_right r s
          linarith only [hr_ge, hs_ge, hlam_pos]
        have hmu_rs : giniMu r s = 1 :=
          (hmu_eq_one_iff r s).mpr ⟨hrs_nn.1, hrs_nn.2, hrs_sum_pos⟩
        have hmu_pq : giniMu p q = 1 :=
          le_antisymm (hmu_bounds p q).2 (by linarith only [hmu, hmu_rs])
        have hpos_pq := (hmu_eq_one_iff p q).mp hmu_pq
        rw [giniLambda_of_nonneg hpos_pq.1 hpos_pq.2.1] at hnot
        have hgap := hgap_phi_nonneg hpos_pq.1 hpos_pq.2.1 hpos_pq.2.2
          hrs_nn.1 hrs_nn.2 hrs_sum_pos hnot
        obtain ⟨M, hM_lt, hM_pos⟩ := (hgap.and (Filter.eventually_gt_atTop 0)).exists
        have hM := h M hM_pos
        linarith only [hM, hM_lt]
    exact ⟨hsum_le, hlam_le, hmu⟩
  · rintro ⟨hsum, hlam, hmu⟩ u hu
    have hbounded : ∀ U ≥ u, phi (r * U) (s * U) ≤ phi (p * U) (q * U) →
        phi (r * u) (s * u) ≤ phi (p * u) (q * u) := by
      intro U hU hU_phi
      have hU_pos : 0 < U := hu.trans_le hU
      let b : ℝ := Real.exp (2 * U)
      have hb_gt1 : 1 < b := Real.one_lt_exp_iff.mpr (by linarith)
      have ha_sInf : 0 < sInf (Set.Icc (1 : ℝ) b) := by rw [csInf_Icc hb_gt1.le]; exact zero_lt_one
      have hab_lt : sInf (Set.Icc (1 : ℝ) b) < sSup (Set.Icc (1 : ℝ) b) := by
        rw [csInf_Icc hb_gt1.le, csSup_Icc hb_gt1.le]; exact hb_gt1
      have hU_eq : (1 / 2 : ℝ) * Real.log (sSup (Set.Icc (1 : ℝ) b) / sInf (Set.Icc (1 : ℝ) b)) =
          U := by
        rw [csInf_Icc hb_gt1.le, csSup_Icc hb_gt1.le, div_one, Real.log_exp]; ring
      have hchar := giniCompSet_two_of_bddAbove_sInf_pos (I := Set.Icc (1 : ℝ) b)
        (fun _ hz ↦ lt_of_lt_of_le zero_lt_one hz.1) Set.ordConnected_Icc bddAbove_Icc ha_sInf
        hab_lt
      have ha_exp : ![sInf (Set.Icc (1 : ℝ) b), sSup (Set.Icc (1 : ℝ) b)] =
          fun i ↦ Real.exp U * ![Real.exp (-U), Real.exp U] i := by
        ext i; fin_cases i
        · simp [csInf_Icc hb_gt1.le, ← Real.exp_add]
        · simp [csSup_Icc hb_gt1.le, b, ← Real.exp_add]; ring_nf
      have hgini_U : giniMean 2 r s ![sInf (Set.Icc (1 : ℝ) b), sSup (Set.Icc (1 : ℝ) b)] ≤
          giniMean 2 p q ![sInf (Set.Icc (1 : ℝ) b), sSup (Set.Icc (1 : ℝ) b)] := by
        have hy_pos : ∀ i : Fin 2, 0 < ![Real.exp (-U), Real.exp U] i := by
          intro i; fin_cases i <;> exact Real.exp_pos _
        rw [ha_exp, giniMean_homog (by omega) (Real.exp_pos U) hy_pos,
          giniMean_homog (by omega) (Real.exp_pos U) hy_pos,
          mul_le_mul_iff_right₀ (Real.exp_pos U),
          ← Real.log_le_log_iff (giniMean_pos (by omega) hy_pos) (giniMean_pos (by omega) hy_pos),
          giniMean_two_exp_neg_pos, giniMean_two_exp_neg_pos]
        exact mul_le_mul_of_nonneg_left hU_phi hU_pos.le
      have hmem : ((r, s), (p, q)) ∈ giniCompSet 2
          (Set.Icc (sInf (Set.Icc (1 : ℝ) b)) (sSup (Set.Icc (1 : ℝ) b))) := by
        rw [csInf_Icc hb_gt1.le, csSup_Icc hb_gt1.le]
        rw [hchar]; exact ⟨hsum, hgini_U⟩
      rw [giniCompSet_two_Icc_iff_forall_phi ha_sInf hab_lt, hU_eq] at hmem
      exact hmem u ⟨hu, hU⟩
    rcases eq_or_lt_of_le hmu with hmu_eq | hmu_lt
    · have hphi_mono : ∀ u₁ v₁ u₂ v₂ : ℝ, u₁ ≤ u₂ → v₁ ≤ v₂ → phi u₁ v₁ ≤ phi u₂ v₂ := by
        intro u₁ v₁ u₂ v₂ h1 h2
        have hA : phi u₁ v₁ ≤ phi u₂ v₁ := (phi_strictMono_left v₁).monotone h1
        have hB : phi u₂ v₁ ≤ phi u₂ v₂ := by
          rw [phi_symm u₂ v₁, phi_symm u₂ v₂]
          exact (phi_strictMono_left u₂).monotone h2
        exact hA.trans hB
      have hphi_opp_asymp : ∀ {a₁ b₁ a₂ b₂ : ℝ},
          0 < b₁ → b₁ < a₁ → 0 < b₂ → b₂ < a₂ → b₁ < b₂ →
          (a₁ - b₁) / (a₁ + b₁) = (a₂ - b₂) / (a₂ + b₂) →
          ∀ᶠ M in Filter.atTop, phi (a₁ * M) (-b₁ * M) < phi (a₂ * M) (-b₂ * M) := by
        intro a₁ b₁ a₂ b₂ hb1 ha1 hb2 ha2 hb12 hmu_ab
        let μ : ℝ := (a₁ - b₁) / (a₁ + b₁)
        have hphi_rew : ∀ {a b : ℝ}, 0 < b → b < a → (a - b) / (a + b) = μ → ∀ M > 0,
            μ - phi (a * M) (-b * M) =
              (Real.log (1 + Real.exp (-2 * b * M)) -
                Real.log (1 + Real.exp (-2 * a * M))) / ((a + b) * M) := by
          intro a b hb ha hmu' M hM
          have hne : a * M ≠ -b * M := by intro h; nlinarith
          rw [phi_of_ne hne, log_cosh_eq_abs, log_cosh_eq_abs,
            abs_of_pos (mul_pos (hb.trans ha) hM),
            abs_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hM)]
          have hsub : a * M - -b * M = (a + b) * M := by ring
          have hneg : -(-b * M) = b * M := by ring
          rw [hsub, hneg, ← hmu']
          have h1 : a + b ≠ 0 := by linarith
          have h2 : M ≠ 0 := hM.ne'
          field_simp; ring
        have hhi2 : ∀ᶠ M in Filter.atTop,
            μ - phi (a₂ * M) (-b₂ * M) ≤ (1 / (a₂ + b₂)) * Real.exp (-2 * b₂ * M) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with M hM
          have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
          rw [hphi_rew hb2 ha2 hmu_ab.symm M hM_pos]
          have hlog_le : Real.log (1 + Real.exp (-2 * b₂ * M)) -
              Real.log (1 + Real.exp (-2 * a₂ * M)) ≤ Real.exp (-2 * b₂ * M) := by
            have h1 : Real.log (1 + Real.exp (-2 * b₂ * M)) ≤ Real.exp (-2 * b₂ * M) :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
            have h2 : 0 ≤ Real.log (1 + Real.exp (-2 * a₂ * M)) :=
              Real.log_nonneg (by linarith [Real.exp_pos (-2 * a₂ * M)])
            linarith
          have hden_ge : a₂ + b₂ ≤ (a₂ + b₂) * M := le_mul_of_one_le_right (by linarith) hM
          calc (Real.log (1 + Real.exp (-2 * b₂ * M)) - Real.log (1 + Real.exp (-2 * a₂ * M))) /
                ((a₂ + b₂) * M)
              ≤ Real.exp (-2 * b₂ * M) / ((a₂ + b₂) * M) :=
                div_le_div_of_nonneg_right hlog_le (mul_pos (by linarith) hM_pos).le
            _ ≤ Real.exp (-2 * b₂ * M) / (a₂ + b₂) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hden_ge
            _ = (1 / (a₂ + b₂)) * Real.exp (-2 * b₂ * M) := by ring
        let c₁ : ℝ := 1 / (4 * (a₁ + b₁))
        have hc1_pos : 0 < c₁ := div_pos zero_lt_one (mul_pos (by norm_num) (by linarith))
        have hlo1 : ∀ᶠ M in Filter.atTop,
            c₁ * (Real.exp (-2 * b₁ * M) / M) ≤ μ - phi (a₁ * M) (-b₁ * M) := by
          have hexp_small : ∀ᶠ M in Filter.atTop,
              Real.exp (-2 * a₁ * M) ≤ (1 / 2) * Real.exp (-2 * b₁ * M) := by
            have hlim0 : Filter.Tendsto (fun M : ℝ ↦ Real.exp (-2 * (a₁ - b₁) * M))
                Filter.atTop (nhds 0) := by
              have hc : Filter.Tendsto (fun M : ℝ ↦ (-2 * (a₁ - b₁)) * M)
                  Filter.atTop Filter.atBot :=
                Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
              exact (Real.tendsto_exp_atBot.comp hc).congr fun M ↦ by simp
            filter_upwards [hlim0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
              with M hM
            have hmul : Real.exp (-2 * a₁ * M) =
                Real.exp (-2 * b₁ * M) * Real.exp (-2 * (a₁ - b₁) * M) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hmul]
            linarith [mul_le_mul_of_nonneg_left hM (Real.exp_pos (-2 * b₁ * M)).le]
          filter_upwards [hexp_small, Filter.eventually_gt_atTop 0] with M hsmall hM
          rw [hphi_rew hb1 ha1 rfl M hM]
          have hy1_nn : 0 ≤ Real.exp (-2 * a₁ * M) := (Real.exp_pos _).le
          have hy12 : Real.exp (-2 * a₁ * M) ≤ Real.exp (-2 * b₁ * M) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hy2_le : Real.exp (-2 * b₁ * M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hsub_log := sub_div_two_le_log_one_add_sub hy1_nn hy12 hy2_le
          have hquarter : (1 / 4 : ℝ) * Real.exp (-2 * b₁ * M) ≤
              (Real.exp (-2 * b₁ * M) - Real.exp (-2 * a₁ * M)) / 2 := by linarith
          have hdiv := div_le_div_of_nonneg_right (hquarter.trans hsub_log)
            (mul_pos (add_pos (hb1.trans ha1) hb1) hM).le
          have hgoal : c₁ * (Real.exp (-2 * b₁ * M) / M) =
              1 / 4 * Real.exp (-2 * b₁ * M) / ((a₁ + b₁) * M) := by
            have h1 : a₁ + b₁ ≠ 0 := (add_pos (hb1.trans ha1) hb1).ne'
            have h2 : M ≠ 0 := hM.ne'
            dsimp only [c₁]
            field_simp
          rw [hgoal]
          exact hdiv
        have hratio : Filter.Tendsto
            (fun M : ℝ ↦ M * Real.exp (-2 * (b₂ - b₁) * M)) Filter.atTop (nhds 0) := by
          have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have hc : Filter.Tendsto (fun M : ℝ ↦ (2 * (b₂ - b₁)) * M) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id
          have hcomp := (h.comp hc).const_mul (1 / (2 * (b₂ - b₁)))
          rw [mul_zero] at hcomp
          refine hcomp.congr fun M ↦ ?_
          dsimp only [Function.comp_def]
          have hne : b₂ - b₁ ≠ 0 := (sub_pos.mpr hb12).ne'
          simp only [pow_one]
          have harg : -(2 * (b₂ - b₁) * M) = -2 * (b₂ - b₁) * M := by ring
          rw [harg]; field_simp
        have hconst_lt : Filter.Tendsto
            (fun M : ℝ ↦ ((1 / (a₂ + b₂)) / c₁) * (M * Real.exp (-2 * (b₂ - b₁) * M)))
            Filter.atTop (nhds 0) := by
          simpa using hratio.const_mul ((1 / (a₂ + b₂)) / c₁)
        have hev_lt : ∀ᶠ M in Filter.atTop,
            (1 / (a₂ + b₂)) * Real.exp (-2 * b₂ * M) < c₁ * (Real.exp (-2 * b₁ * M) / M) := by
          filter_upwards [hconst_lt.eventually (Iio_mem_nhds zero_lt_one),
            Filter.eventually_gt_atTop 0] with M hM_lt hM_pos
          have hM_lt' : (1 / (a₂ + b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) < c₁ := by
            have h1 := mul_lt_mul_of_pos_right hM_lt hc1_pos
            rw [one_mul] at h1
            have hc1ne : c₁ ≠ 0 := hc1_pos.ne'
            have h1_eq : (1 / (a₂ + b₂)) / c₁ * (M * Real.exp (-2 * (b₂ - b₁) * M)) * c₁ =
                (1 / (a₂ + b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) := by
              field_simp
            rwa [← h1_eq]
          have hmul_exp := mul_lt_mul_of_pos_right hM_lt' (Real.exp_pos (-2 * b₁ * M))
          have hexp_eq : Real.exp (-2 * (b₂ - b₁) * M) * Real.exp (-2 * b₁ * M) =
              Real.exp (-2 * b₂ * M) := by
            rw [← Real.exp_add]; congr 1; ring
          have h1 :
              (1 / (a₂ + b₂)) * (M * Real.exp (-2 * b₂ * M)) < c₁ * Real.exp (-2 * b₁ * M) := by
            calc (1 / (a₂ + b₂)) * (M * Real.exp (-2 * b₂ * M))
                = (1 / (a₂ + b₂)) * M *
                    (Real.exp (-2 * (b₂ - b₁) * M) * Real.exp (-2 * b₁ * M)) := by
                    rw [hexp_eq]; ring
              _ = (1 / (a₂ + b₂)) * M * Real.exp (-2 * (b₂ - b₁) * M) * Real.exp (-2 * b₁ * M) := by
                    ring
              _ < c₁ * Real.exp (-2 * b₁ * M) := hmul_exp
          have h2 : (1 / (a₂ + b₂)) * Real.exp (-2 * b₂ * M) * M < c₁ * Real.exp (-2 * b₁ * M) := by
            linarith
          have h3 := (lt_div_iff₀ hM_pos).mpr h2
          simpa only [mul_div_assoc] using h3
        filter_upwards [hlo1, hhi2, hev_lt] with M h1 h2 hlt
        linarith
      have hpos_opp_case : ∀ {u₁ v₁ u₂ v₂ : ℝ},
          u₁ + v₁ ≤ u₂ + v₂ → giniMu u₁ v₁ = giniMu u₂ v₂ → 0 < giniMu u₁ v₁ →
          giniMu u₁ v₁ < 1 →
          ∃ U ≥ u, phi (u₁ * U) (v₁ * U) ≤ phi (u₂ * U) (v₂ * U) := by
        intro u₁ v₁ u₂ v₂ hsum' hmu_eq' hmu_pos hmu_lt1
        let a₁ : ℝ := max u₁ v₁
        let b₁ : ℝ := -min u₁ v₁
        let a₂ : ℝ := max u₂ v₂
        let b₂ : ℝ := -min u₂ v₂
        have h1_opp : min u₁ v₁ < 0 ∧ 0 < max u₁ v₁ := by
          have hne : u₁ ≠ v₁ := by
            intro heq; subst heq
            rw [giniMu_self] at hmu_pos hmu_lt1
            rcases lt_trichotomy u₁ 0 with h | rfl | h
            · rw [Real.sign_of_neg h] at hmu_pos; linarith
            · simp at hmu_pos
            · rw [Real.sign_of_pos h] at hmu_lt1; exact lt_irrefl 1 hmu_lt1
          rw [giniMu_of_ne hne] at hmu_pos hmu_lt1
          have h1 : ¬ (0 ≤ u₁ ∧ 0 ≤ v₁) := by
            rintro ⟨h1, h2⟩
            rw [abs_of_nonneg h1, abs_of_nonneg h2, div_self (sub_ne_zero.mpr hne)] at hmu_lt1
            exact lt_irrefl 1 hmu_lt1
          have h2 : ¬ (u₁ ≤ 0 ∧ v₁ ≤ 0) := by
            rintro ⟨h1, h2⟩
            rw [abs_of_nonpos h1, abs_of_nonpos h2] at hmu_pos
            have hrew : (-u₁ - -v₁) / (u₁ - v₁) = -1 := by
              have hne1 : u₁ - v₁ ≠ 0 := sub_ne_zero.mpr hne
              field_simp; ring
            rw [hrew] at hmu_pos
            linarith
          rcases lt_or_ge u₁ 0 with hu1 | hu1 <;> rcases lt_or_ge v₁ 0 with hv1 | hv1
          · exact False.elim (h2 ⟨hu1.le, hv1.le⟩)
          · rcases eq_or_lt_of_le hv1 with rfl | hv1_pos
            · exact False.elim (h2 ⟨hu1.le, le_rfl⟩)
            · exact ⟨by rw [min_eq_left (hu1.le.trans hv1_pos.le)]; exact hu1,
                by rw [max_eq_right (hu1.le.trans hv1_pos.le)]; exact hv1_pos⟩
          · rcases eq_or_lt_of_le hu1 with rfl | hu1_pos
            · exact False.elim (h2 ⟨le_rfl, hv1.le⟩)
            · exact ⟨by rw [min_eq_right (hv1.le.trans hu1_pos.le)]; exact hv1,
                by rw [max_eq_left (hv1.le.trans hu1_pos.le)]; exact hu1_pos⟩
          · exact False.elim (h1 ⟨hu1, hv1⟩)
        have h2_opp : min u₂ v₂ < 0 ∧ 0 < max u₂ v₂ := by
          have hmu_pos2 : 0 < giniMu u₂ v₂ := by linarith
          have hmu_lt1_2 : giniMu u₂ v₂ < 1 := by linarith
          have hne : u₂ ≠ v₂ := by
            intro heq; subst heq
            rw [giniMu_self] at hmu_pos2 hmu_lt1_2
            rcases lt_trichotomy u₂ 0 with h | rfl | h
            · rw [Real.sign_of_neg h] at hmu_pos2; linarith
            · simp at hmu_pos2
            · rw [Real.sign_of_pos h] at hmu_lt1_2; exact lt_irrefl 1 hmu_lt1_2
          rw [giniMu_of_ne hne] at hmu_pos2 hmu_lt1_2
          have h1 : ¬ (0 ≤ u₂ ∧ 0 ≤ v₂) := by
            rintro ⟨h1, h2⟩
            rw [abs_of_nonneg h1, abs_of_nonneg h2, div_self (sub_ne_zero.mpr hne)] at hmu_lt1_2
            exact lt_irrefl 1 hmu_lt1_2
          have h2 : ¬ (u₂ ≤ 0 ∧ v₂ ≤ 0) := by
            rintro ⟨h1, h2⟩
            rw [abs_of_nonpos h1, abs_of_nonpos h2] at hmu_pos2
            have hrew : (-u₂ - -v₂) / (u₂ - v₂) = -1 := by
              have hne1 : u₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne
              field_simp; ring
            rw [hrew] at hmu_pos2
            linarith
          rcases lt_or_ge u₂ 0 with hu2 | hu2 <;> rcases lt_or_ge v₂ 0 with hv2 | hv2
          · exact False.elim (h2 ⟨hu2.le, hv2.le⟩)
          · rcases eq_or_lt_of_le hv2 with rfl | hv2_pos
            · exact False.elim (h2 ⟨hu2.le, le_rfl⟩)
            · exact ⟨by rw [min_eq_left (hu2.le.trans hv2_pos.le)]; exact hu2,
                by rw [max_eq_right (hu2.le.trans hv2_pos.le)]; exact hv2_pos⟩
          · rcases eq_or_lt_of_le hu2 with rfl | hu2_pos
            · exact False.elim (h2 ⟨le_rfl, hv2.le⟩)
            · exact ⟨by rw [min_eq_right (hv2.le.trans hu2_pos.le)]; exact hv2,
                by rw [max_eq_left (hv2.le.trans hu2_pos.le)]; exact hu2_pos⟩
          · exact False.elim (h1 ⟨hu2, hv2⟩)
        have hb1_pos : 0 < b₁ := by dsimp only [b₁]; linarith [h1_opp.1]
        have hb2_pos : 0 < b₂ := by dsimp only [b₂]; linarith [h2_opp.1]
        have hmu_eq_1 : giniMu u₁ v₁ = (a₁ - b₁) / (a₁ + b₁) := by
          rcases le_total u₁ v₁ with h | h
          · have hne : u₁ ≠ v₁ := by
              intro heq; rw [heq, min_self, max_self] at h1_opp
              exact lt_irrefl _ (h1_opp.1.trans h1_opp.2)
            rw [giniMu_of_ne hne]
            have ha : a₁ = v₁ := max_eq_right h
            have hb : b₁ = -u₁ := by dsimp only [b₁]; rw [min_eq_left h]
            have hu1_neg : u₁ < 0 := by have := h1_opp.1; rwa [min_eq_left h] at this
            have hv1_pos : 0 < v₁ := by have := h1_opp.2; rwa [max_eq_right h] at this
            rw [ha, hb, abs_of_neg hu1_neg, abs_of_pos hv1_pos]
            have hne1 : u₁ - v₁ ≠ 0 := sub_ne_zero.mpr hne
            have hne2 : v₁ + -u₁ ≠ 0 := by linarith
            field_simp; ring
          · have hne : u₁ ≠ v₁ := by
              intro heq; rw [heq, min_self, max_self] at h1_opp
              exact lt_irrefl _ (h1_opp.1.trans h1_opp.2)
            rw [giniMu_of_ne hne]
            have ha : a₁ = u₁ := max_eq_left h
            have hb : b₁ = -v₁ := by dsimp only [b₁]; rw [min_eq_right h]
            have hu1_pos : 0 < u₁ := by have := h1_opp.2; rwa [max_eq_left h] at this
            have hv1_neg : v₁ < 0 := by have := h1_opp.1; rwa [min_eq_right h] at this
            rw [ha, hb, abs_of_pos hu1_pos, abs_of_neg hv1_neg]
            congr 1
        have hmu_eq_2 : giniMu u₂ v₂ = (a₂ - b₂) / (a₂ + b₂) := by
          rcases le_total u₂ v₂ with h | h
          · have hne : u₂ ≠ v₂ := by
              intro heq; rw [heq, min_self, max_self] at h2_opp
              exact lt_irrefl _ (h2_opp.1.trans h2_opp.2)
            rw [giniMu_of_ne hne]
            have ha : a₂ = v₂ := max_eq_right h
            have hb : b₂ = -u₂ := by dsimp only [b₂]; rw [min_eq_left h]
            have hu2_neg : u₂ < 0 := by have := h2_opp.1; rwa [min_eq_left h] at this
            have hv2_pos : 0 < v₂ := by have := h2_opp.2; rwa [max_eq_right h] at this
            rw [ha, hb, abs_of_neg hu2_neg, abs_of_pos hv2_pos]
            have hne1 : u₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne
            have hne2 : v₂ + -u₂ ≠ 0 := by linarith
            field_simp; ring
          · have hne : u₂ ≠ v₂ := by
              intro heq; rw [heq, min_self, max_self] at h2_opp
              exact lt_irrefl _ (h2_opp.1.trans h2_opp.2)
            rw [giniMu_of_ne hne]
            have ha : a₂ = u₂ := max_eq_left h
            have hb : b₂ = -v₂ := by dsimp only [b₂]; rw [min_eq_right h]
            have hu2_pos : 0 < u₂ := by have := h2_opp.2; rwa [max_eq_left h] at this
            have hv2_neg : v₂ < 0 := by have := h2_opp.1; rwa [min_eq_right h] at this
            rw [ha, hb, abs_of_pos hu2_pos, abs_of_neg hv2_neg]
            congr 1
        have ha1_gt : b₁ < a₁ := by
          have : 0 < (a₁ - b₁) / (a₁ + b₁) := by linarith
          have hp : 0 < a₁ + b₁ := by linarith [h1_opp.2, hb1_pos]
          rw [div_pos_iff] at this
          rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have ha2_gt : b₂ < a₂ := by
          have : 0 < (a₂ - b₂) / (a₂ + b₂) := by linarith
          have hp : 0 < a₂ + b₂ := by linarith [h2_opp.2, hb2_pos]
          rw [div_pos_iff] at this
          rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have hr1 : a₁ - b₁ = u₁ + v₁ := by have := max_add_min u₁ v₁; dsimp only [a₁, b₁]; linarith
        have hr2 : a₂ - b₂ = u₂ + v₂ := by have := max_add_min u₂ v₂; dsimp only [a₂, b₂]; linarith
        have hmu_rat : (a₁ - b₁) / (a₁ + b₁) = (a₂ - b₂) / (a₂ + b₂) := by linarith
        have hcross : a₁ * b₂ = a₂ * b₁ := by
          have hden1 : a₁ + b₁ ≠ 0 := by linarith [h1_opp.2, hb1_pos]
          have hden2 : a₂ + b₂ ≠ 0 := by linarith [h2_opp.2, hb2_pos]
          have heq := (div_eq_div_iff hden1 hden2).mp hmu_rat
          linarith
        have hb1_le_b2 : b₁ ≤ b₂ := by
          have h1 : (a₁ - b₁) * b₂ = (a₂ - b₂) * b₁ := by linarith
          have h2 : (a₂ - b₂) * b₁ ≤ (a₂ - b₂) * b₂ := by nlinarith
          exact le_of_mul_le_mul_left h2 (sub_pos.mpr ha2_gt)
        rcases eq_or_lt_of_le hb1_le_b2 with hb_eq | hb_lt
        · have ha_eq : a₁ = a₂ := by
            have h1 : a₁ * b₂ = a₂ * b₂ := by rw [hb_eq] at hcross; exact hcross
            exact mul_right_cancel₀ hb2_pos.ne' h1
          refine ⟨u, le_rfl, ?_⟩
          have hphi1 : phi (u₁ * u) (v₁ * u) = phi (a₁ * u) (-b₁ * u) := by
            rcases le_total u₁ v₁ with h | h
            · rw [phi_symm, show a₁ = v₁ from max_eq_right h, show -b₁ = u₁ by
                dsimp only [b₁]; rw [min_eq_left h]; ring]
            · rw [show a₁ = u₁ from max_eq_left h, show -b₁ = v₁ by
                dsimp only [b₁]; rw [min_eq_right h]; ring]
          have hphi2 : phi (u₂ * u) (v₂ * u) = phi (a₂ * u) (-b₂ * u) := by
            rcases le_total u₂ v₂ with h | h
            · rw [phi_symm, show a₂ = v₂ from max_eq_right h, show -b₂ = u₂ by
                dsimp only [b₂]; rw [min_eq_left h]; ring]
            · rw [show a₂ = u₂ from max_eq_left h, show -b₂ = v₂ by
                dsimp only [b₂]; rw [min_eq_right h]; ring]
          rw [hphi1, hphi2, ha_eq, hb_eq]
        · have hev := hphi_opp_asymp hb1_pos ha1_gt hb2_pos ha2_gt hb_lt hmu_rat
          obtain ⟨U, hU_lt, hU_ge⟩ := (hev.and (Filter.eventually_ge_atTop u)).exists
          have hphi1 : phi (u₁ * U) (v₁ * U) = phi (a₁ * U) (-b₁ * U) := by
            rcases le_total u₁ v₁ with h | h
            · rw [phi_symm, show a₁ = v₁ from max_eq_right h, show -b₁ = u₁ by
                dsimp only [b₁]; rw [min_eq_left h]; ring]
            · rw [show a₁ = u₁ from max_eq_left h, show -b₁ = v₁ by
                dsimp only [b₁]; rw [min_eq_right h]; ring]
          have hphi2 : phi (u₂ * U) (v₂ * U) = phi (a₂ * U) (-b₂ * U) := by
            rcases le_total u₂ v₂ with h | h
            · rw [phi_symm, show a₂ = v₂ from max_eq_right h, show -b₂ = u₂ by
                dsimp only [b₂]; rw [min_eq_left h]; ring]
            · rw [show a₂ = u₂ from max_eq_left h, show -b₂ = v₂ by
                dsimp only [b₂]; rw [min_eq_right h]; ring]
          exact ⟨U, hU_ge, by rw [hphi1, hphi2]; exact hU_lt.le⟩
      rcases lt_trichotomy (giniMu r s) 0 with hmu_neg | hmu_zero | hmu_pos
      · rcases eq_or_lt_of_le (hmu_bounds r s).1 with hneg1 | hgt_neg1
        · have hneg_rs := (hmu_eq_one_iff (-r) (-s)).mp (by rw [hmu_neg_neg, ← hneg1]; ring)
          have hneg_pq := (hmu_eq_one_iff (-p) (-q)).mp (by
            rw [hmu_neg_neg, ← hmu_eq, ← hneg1]; ring)
          have hmax_rs_le : max r s ≤ max p q := by
            rw [giniLambda_of_nonpos (by linarith [hneg_rs.1]) (by linarith [hneg_rs.2.1]),
              giniLambda_of_nonpos (by linarith [hneg_pq.1]) (by linarith [hneg_pq.2.1])] at hlam
            exact hlam
          rcases eq_or_lt_of_le hmax_rs_le with hmax_eq | hmax_lt
          · have hmin_le : min r s ≤ min p q := by
              have h1 := max_add_min r s; have h2 := max_add_min p q
              linarith only [hsum, hmax_eq, h1, h2]
            have h1 : phi (r * u) (s * u) = phi (max r s * u) (min r s * u) := by
              rcases le_total r s with hrs | hsr
              · rw [max_eq_right hrs, min_eq_left hrs, phi_symm]
              · rw [max_eq_left hsr, min_eq_right hsr]
            have h2 : phi (p * u) (q * u) = phi (max p q * u) (min p q * u) := by
              rcases le_total p q with hpq | hqp
              · rw [max_eq_right hpq, min_eq_left hpq, phi_symm]
              · rw [max_eq_left hqp, min_eq_right hqp]
            rw [h1, h2]
            exact hphi_mono (max r s * u) (min r s * u) (max p q * u) (min p q * u)
              (mul_le_mul_of_nonneg_right hmax_eq.le hu.le)
              (mul_le_mul_of_nonneg_right hmin_le hu.le)
          · have hmin_lt : min (-p) (-q) < min (-r) (-s) := by
              rw [min_neg_neg, min_neg_neg]; exact neg_lt_neg hmax_lt
            have hgap := hgap_phi_nonneg hneg_pq.1 hneg_pq.2.1 hneg_pq.2.2
              hneg_rs.1 hneg_rs.2.1 hneg_rs.2.2 hmin_lt
            obtain ⟨U, hU_lt, hU_ge⟩ := (hgap.and (Filter.eventually_ge_atTop u)).exists
            have h1 : phi (-p * U) (-q * U) = -phi (p * U) (q * U) := by
              simp_rw [neg_mul, phi_neg_neg]
            have h2 : phi (-r * U) (-s * U) = -phi (r * U) (s * U) := by
              simp_rw [neg_mul, phi_neg_neg]
            rw [h1, h2] at hU_lt
            exact hbounded U hU_ge (by linarith only [hU_lt])
        · have hmu_opp_eq : giniMu (-p) (-q) = giniMu (-r) (-s) := by
            rw [hmu_neg_neg, hmu_neg_neg, hmu_eq]
          have hmu_opp_pos : 0 < giniMu (-p) (-q) := by
            rw [hmu_neg_neg]; linarith only [hmu_eq, hmu_neg]
          have hmu_opp_lt1 : giniMu (-p) (-q) < 1 := by
            rw [hmu_neg_neg]; linarith only [hmu_eq, hgt_neg1]
          obtain ⟨U, hU_ge, hU_le⟩ := hpos_opp_case (u₁ := -p) (v₁ := -q) (u₂ := -r) (v₂ := -s)
            (by linarith only [hsum]) hmu_opp_eq hmu_opp_pos hmu_opp_lt1
          have h1 : phi (-p * U) (-q * U) = -phi (p * U) (q * U) := by
            simp_rw [neg_mul, phi_neg_neg]
          have h2 : phi (-r * U) (-s * U) = -phi (r * U) (s * U) := by
            simp_rw [neg_mul, phi_neg_neg]
          rw [h1, h2] at hU_le
          exact hbounded U hU_ge (by linarith only [hU_le])
      · have hmu_zero_sum : ∀ u v : ℝ, giniMu u v = 0 → u + v = 0 := by
          intro u v h0
          by_cases huv : u = v
          · subst huv; rw [giniMu_self] at h0
            rcases lt_trichotomy u 0 with h | rfl | h
            · rw [Real.sign_of_neg h] at h0; linarith only [h0]
            · simp
            · rw [Real.sign_of_pos h] at h0; linarith only [h0]
          · rw [giniMu_of_ne huv] at h0
            have habs : |u| - |v| = 0 := by
              by_contra hne; exact absurd h0 (div_ne_zero hne (sub_ne_zero.mpr huv))
            rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 v with hv0 | hv0
            · rw [abs_of_nonneg hu0, abs_of_nonneg hv0] at habs
              exact absurd (by linarith only [habs]) huv
            · rw [abs_of_nonneg hu0, abs_of_nonpos hv0] at habs; linarith only [habs]
            · rw [abs_of_nonpos hu0, abs_of_nonneg hv0] at habs; linarith only [habs]
            · rw [abs_of_nonpos hu0, abs_of_nonpos hv0] at habs
              exact absurd (by linarith only [habs]) huv
        have hzero_rs : r + s = 0 := hmu_zero_sum r s hmu_zero
        have hzero_pq : p + q = 0 := hmu_zero_sum p q (by linarith only [hmu_eq, hmu_zero])
        have hs_eq : s * u = -(r * u) := by linear_combination u * hzero_rs
        have hq_eq : q * u = -(p * u) := by linear_combination u * hzero_pq
        rw [hs_eq, hq_eq, phi_neg_eq_zero, phi_neg_eq_zero]
      · rcases eq_or_lt_of_le (hmu_bounds r s).2 with heq1 | hlt1
        · have hpos_rs := (hmu_eq_one_iff r s).mp heq1
          have hpos_pq := (hmu_eq_one_iff p q).mp (by linarith only [hmu_eq, heq1])
          have hmin_rs_le : min r s ≤ min p q := by
            rw [giniLambda_of_nonneg hpos_rs.1 hpos_rs.2.1,
              giniLambda_of_nonneg hpos_pq.1 hpos_pq.2.1] at hlam
            exact hlam
          rcases eq_or_lt_of_le hmin_rs_le with hmin_eq | hmin_lt
          · have hmax_le : max r s ≤ max p q := by
              have h1 := max_add_min r s
              have h2 := max_add_min p q
              linarith only [hsum, hmin_eq, h1, h2]
            have h1 : phi (r * u) (s * u) = phi (max r s * u) (min r s * u) := by
              rcases le_total r s with hrs | hsr
              · rw [max_eq_right hrs, min_eq_left hrs, phi_symm]
              · rw [max_eq_left hsr, min_eq_right hsr]
            have h2 : phi (p * u) (q * u) = phi (max p q * u) (min p q * u) := by
              rcases le_total p q with hpq | hqp
              · rw [max_eq_right hpq, min_eq_left hpq, phi_symm]
              · rw [max_eq_left hqp, min_eq_right hqp]
            rw [h1, h2]
            exact hphi_mono (max r s * u) (min r s * u) (max p q * u) (min p q * u)
              (mul_le_mul_of_nonneg_right hmax_le hu.le)
              (mul_le_mul_of_nonneg_right hmin_eq.le hu.le)
          · have hgap := hgap_phi_nonneg hpos_rs.1 hpos_rs.2.1 hpos_rs.2.2
              hpos_pq.1 hpos_pq.2.1 hpos_pq.2.2 hmin_lt
            obtain ⟨U, hU_lt, hU_ge⟩ := (hgap.and (Filter.eventually_ge_atTop u)).exists
            exact hbounded U hU_ge hU_lt.le
        · obtain ⟨U, hU_ge, hU_le⟩ := hpos_opp_case hsum hmu_eq hmu_pos hlt1
          exact hbounded U hU_ge hU_le
    · have hgap : 0 < giniMu p q - giniMu r s := sub_pos.mpr hmu_lt
      have hev := ((hlim_mu p q).sub (hlim_mu r s)).eventually (Ioi_mem_nhds hgap)
      obtain ⟨U, hU_lt, hU_ge⟩ := (hev.and (Filter.eventually_ge_atTop u)).exists
      exact hbounded U hU_ge (by linarith only [hU_lt])

end Papers.arxiv_2408_07658

