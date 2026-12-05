module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Pozharskiy, Armin Nurkanović, Moritz
   Diehl, "Finite Elements with Switch Detection for Numerical Optimal Control of Projected
   Dynamical Systems", arXiv:2404.05367, https://arxiv.org/abs/2404.05367. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_05367.Defs
public import Papers.arxiv_2404_05367.Equivalence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Sqrt

/-!
# Switching Properties of Dynamic Complementarity Systems (Proposition 2 and Errata)

This module formalizes the continuity and discontinuity behavior of constraints and multipliers at
switching times (Proposition 2 and its left-limit consequence), the closed-form single-active
constraint multiplier formula, and rigorous counterexamples documenting source discrepancies,
all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_05367.constraint_continuousOn`,
  `Papers.arxiv_2404_05367.constraint_continuous`: continuity of `t ↦ c k (x t)` (Proposition 2,
  Part 1).
- `Papers.arxiv_2404_05367.single_active_multiplier_eq`,
  `Papers.arxiv_2404_05367.single_active_multiplier_eq_max`: repaired closed-form multiplier
  formula for a single active constraint.
- `Papers.arxiv_2404_05367.multiplier_not_continuousAt_of_becomesActive`: discontinuity and
  one-sided limits of `t ↦ lam t k` when constraint `k` becomes active with no other active
  constraints (Proposition 2, Part 2, repaired).
- `Papers.arxiv_2404_05367.multiplier_continuousAt_of_becomesInactive`,
  `Papers.arxiv_2404_05367.multiplier_eq_zero_of_isPDSVelocity_single_active`: continuity and
  vanishing one-sided limits of `t ↦ lam t k` when constraint `k` becomes inactive with no other
  active constraints (Proposition 2, Part 3, repaired).
- `Papers.arxiv_2404_05367.left_limits_zero_at_switch`: both left limits of `c k (x t)` and
  `lam t k` vanish at single-constraint switches.
- `Papers.arxiv_2404_05367.not_becomesInactiveAtLiteral_of_continuous`: impossibility of the
  literal closed-right interval in the definition of becoming inactive.
- `Papers.arxiv_2404_05367.counterexample_prop2_part2_multiConstraint`,
  `Papers.arxiv_2404_05367.counterexample_prop2_part3_multiConstraint`: smooth convex LICQ
  counterexamples refuting the literal multi-constraint statements of Proposition 2, Parts 2 and 3.
- `Papers.arxiv_2404_05367.counterexample_eq5_missing_minus`: counterexample to the missing minus
  sign in the literal closed-form multiplier formula.

## Source correspondence

Corresponds to Section II-E (`sec:types-of-switches`, Proposition 2 `prop:switches`, Eq. (5)
`eq:lambda-closed-form`, and the left-limit consequence) of `cdc2024_fesd_pds.tex`
(`arXiv:2404.05367`).
-/

public section

namespace Papers.arxiv_2404_05367

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Part A: Positive Results (Proposition 2 and Left-Limit Consequence) -/

section ContinuityPart1

/-- Interval continuity of a constraint along a trajectory: composition of a continuous constraint
`c k` with a trajectory `x` continuous on `[0, T]` is continuous on `[0, T]`. -/
theorem constraint_continuousOn {H : Type*} [TopologicalSpace H] {nc : ℕ}
    {c : Fin nc → H → ℝ} {T : ℝ} {x : ℝ → H} {k : Fin nc}
    (hx : ContinuousOn x (Icc 0 T)) (hc : Continuous (c k)) :
    ContinuousOn (fun t ↦ c k (x t)) (Icc 0 T) :=
  hc.comp_continuousOn hx

/-- Global continuity of a constraint along a trajectory: composition of a continuous constraint
`c k` with a continuous trajectory `x` is continuous. -/
theorem constraint_continuous {H : Type*} [TopologicalSpace H] {nc : ℕ}
    {c : Fin nc → H → ℝ} {x : ℝ → H} {k : Fin nc}
    (hx : Continuous x) (hc : Continuous (c k)) :
    Continuous (fun t ↦ c k (x t)) :=
  hc.comp hx

end ContinuityPart1

section HilbertSwitches

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {nc : ℕ}

private lemma inner_gradient_eq_fderiv (g : H → ℝ) (x v : H) :
    ⟪gradient g x, v⟫_ℝ = fderiv ℝ g x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private lemma continuous_gradient_of_contDiff {g : H → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (gradient g) := by
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp hfd

private lemma gradient_ne_zero_of_hasLICQAt {c : Fin nc → H → ℝ} {y : H} {k : Fin nc}
    (hlicq : HasLICQAt c y) (hk : c k y = 0) :
    gradient (c k) y ≠ 0 :=
  ((hasLICQAt_iff c y).1 hlicq).ne_zero ⟨k, hk⟩

private lemma lam_eq_zero_of_pos {a b : ℝ} (hcomp : complementarity a b) (ha : 0 < a) :
    b = 0 :=
  (mul_eq_zero.mp (complementarity_iff.1 hcomp).2.2).resolve_left ha.ne'

private lemma continuousAt_of_tendsto_nhdsWithin_Iio_Ioi {g : ℝ → ℝ} {a : ℝ}
    (hleft : Tendsto g (𝓝[<] a) (𝓝 (g a))) (hright : Tendsto g (𝓝[>] a) (𝓝 (g a))) :
    ContinuousAt g a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hl : ∀ᶠ t in 𝓝[<] a, dist (g t) (g a) < ε :=
    Metric.tendsto_nhds.1 hleft ε hε
  have hr : ∀ᶠ t in 𝓝[>] a, dist (g t) (g a) < ε :=
    Metric.tendsto_nhds.1 hright ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hl hr
  obtain ⟨δ₁, hδ₁, hhl⟩ := hl
  obtain ⟨δ₂, hδ₂, hhr⟩ := hr
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · exact hhl (lt_of_lt_of_le ht (min_le_left _ _)) hlt
  · simpa [dist_self] using hε
  · exact hhr (lt_of_lt_of_le ht (min_le_right _ _)) hgt

/-- Closed-form multiplier formula for a single active constraint (repaired sign): when `c k ∘ x`
vanishes identically on `(a, b)`, `t ∈ (a, b)` satisfies the DCS ODE and complementarity, every
other constraint `c j (x t)` (`j ≠ k`) is strictly positive, `c k` is differentiable at `x t`, and
`∇ (c k) (x t) ≠ 0`, then `lam t k = -⟪∇ (c k) (x t), f (x t)⟫ / ‖∇ (c k) (x t)‖ ^ 2`. -/
theorem single_active_multiplier_eq {c : Fin nc → H → ℝ} {f : H → H} {x : ℝ → H}
    {lam : ℝ → Fin nc → ℝ} {a b t : ℝ} {k : Fin nc}
    (ht : t ∈ Ioo a b)
    (hderiv : HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hzero : ∀ s ∈ Ioo a b, c k (x s) = 0)
    (hother : ∀ j : Fin nc, j ≠ k → 0 < c j (x t))
    (hcomp : ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hdiff : DifferentiableAt ℝ (c k) (x t))
    (hgrad : gradient (c k) (x t) ≠ 0) :
    lam t k = -⟪gradient (c k) (x t), f (x t)⟫_ℝ / ‖gradient (c k) (x t)‖ ^ 2 := by
  have hconst : HasDerivAt (fun s ↦ c k (x s)) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hzero s hs
  have hchain :
      HasDerivAt (fun s ↦ c k (x s))
        (fderiv ℝ (c k) (x t) (f (x t) + gradSum c (x t) (lam t))) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hderiv
  have hfd0 : fderiv ℝ (c k) (x t) (f (x t) + gradSum c (x t) (lam t)) = 0 :=
    hchain.unique hconst
  have hinner0 : ⟪gradient (c k) (x t), f (x t) + gradSum c (x t) (lam t)⟫_ℝ = 0 := by
    rwa [inner_gradient_eq_fderiv]
  have hgradSum : gradSum c (x t) (lam t) = lam t k • gradient (c k) (x t) := by
    rw [gradSum_apply]
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    rw [lam_eq_zero_of_pos (hcomp j) (hother j hjk), zero_smul]
  rw [hgradSum, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner0
  have hnorm_ne : ‖gradient (c k) (x t)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  field_simp [hnorm_ne]
  linarith

/-- Nonnegative `max` form of the repaired single-active-constraint multiplier formula. -/
theorem single_active_multiplier_eq_max {c : Fin nc → H → ℝ} {f : H → H} {x : ℝ → H}
    {lam : ℝ → Fin nc → ℝ} {a b t : ℝ} {k : Fin nc}
    (ht : t ∈ Ioo a b)
    (hderiv : HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hzero : ∀ s ∈ Ioo a b, c k (x s) = 0)
    (hother : ∀ j : Fin nc, j ≠ k → 0 < c j (x t))
    (hcomp : ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hdiff : DifferentiableAt ℝ (c k) (x t))
    (hgrad : gradient (c k) (x t) ≠ 0) :
    lam t k = max 0 (-⟪gradient (c k) (x t), f (x t)⟫_ℝ / ‖gradient (c k) (x t)‖ ^ 2) := by
  have heq := single_active_multiplier_eq ht hderiv hzero hother hcomp hdiff hgrad
  have hnonneg : 0 ≤ lam t k := (complementarity_iff.1 (hcomp k)).2.1
  rw [← heq, max_eq_right hnonneg]

private lemma tendsto_multiplier_formula {c : Fin nc → H → ℝ} {f : H → H} {x : ℝ → H}
    {tHat : ℝ} {k : Fin nc}
    (hc : ContDiff ℝ 1 (c k)) (hf : ContinuousAt f (x tHat))
    (hx : ContinuousAt x tHat) (hgrad : gradient (c k) (x tHat) ≠ 0) :
    Tendsto
      (fun t ↦ -⟪gradient (c k) (x t), f (x t)⟫_ℝ / ‖gradient (c k) (x t)‖ ^ 2)
      (𝓝 tHat)
      (𝓝 (-⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2)) := by
  have hg_cont : ContinuousAt (fun t ↦ gradient (c k) (x t)) tHat :=
    (continuous_gradient_of_contDiff hc).continuousAt.comp hx
  have hf_cont : ContinuousAt (fun t ↦ f (x t)) tHat := hf.comp hx
  have hnum : ContinuousAt (fun t ↦ -⟪gradient (c k) (x t), f (x t)⟫_ℝ) tHat :=
    (hg_cont.inner hf_cont).neg
  have hden : ContinuousAt (fun t ↦ ‖gradient (c k) (x t)‖ ^ 2) tHat :=
    (hg_cont.norm).pow 2
  have hden_ne : ‖gradient (c k) (x tHat)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  exact (hnum.div hden hden_ne).tendsto

private lemma eventually_other_pos_and_grad_ne_zero {c : Fin nc → H → ℝ} {x : ℝ → H}
    {tHat : ℝ} {k : Fin nc}
    (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i)) (hx : ContinuousAt x tHat)
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j (x tHat))
    (hgrad : gradient (c k) (x tHat) ≠ 0) :
    (∀ᶠ t in 𝓝 tHat, ∀ j : Fin nc, j ≠ k → 0 < c j (x t)) ∧
      (∀ᶠ t in 𝓝 tHat, gradient (c k) (x t) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · rw [eventually_all]
    intro j
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hjk).elim
    · have hj_cont : ContinuousAt (fun t ↦ c j (x t)) tHat :=
        (hc j).continuous.continuousAt.comp hx
      filter_upwards [hj_cont.eventually (lt_mem_nhds (hsingle j hjk))] with t ht _
      exact ht
  · have hg_cont : ContinuousAt (fun t ↦ gradient (c k) (x t)) tHat :=
      (continuous_gradient_of_contDiff (hc k)).continuousAt.comp hx
    exact hg_cont.eventually (isOpen_ne.mem_nhds hgrad)

/-- Discontinuity of the multiplier when a single active constraint becomes active: if constraint
`k` becomes active at `tHat ∈ (0, T)` with no other constraints active at `x tHat`, LICQ holds at
`x tHat`, and `f (x tHat)` lies outside the Bouligand tangent cone of `feasibleSet c` at `x tHat`,
then `lam · k` has left limit `0` and strictly positive right limit
`-⟪∇ (c k) (x tHat), f (x tHat)⟫ / ‖∇ (c k) (x tHat)‖ ^ 2`, and is therefore discontinuous at
`tHat`. -/
theorem multiplier_not_continuousAt_of_becomesActive {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} {lam : ℝ → Fin nc → ℝ} {k : Fin nc} {tHat : ℝ}
    (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hf : ContinuousAt f (x tHat))
    (htHat : tHat ∈ Ioo 0 T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hcomp : ∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hlicq : HasLICQAt c (x tHat))
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j (x tHat))
    (hode : ∃ δ > 0, ∀ t ∈ Ioo tHat (tHat + δ),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hact : BecomesActiveAt c x lam k tHat)
    (hnot_tan : f (x tHat) ∉ posTangentConeAt (feasibleSet c) (x tHat)) :
    Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) ∧
      Tendsto (fun t ↦ lam t k) (𝓝[>] tHat)
        (𝓝 (-⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2)) ∧
      0 < -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2 ∧
      ¬ ContinuousAt (fun t ↦ lam t k) tHat := by
  have hx_at : ContinuousAt x tHat := hx_cont.continuousAt (Icc_mem_nhds htHat.1 htHat.2)
  rw [becomesActiveAt_def] at hact
  obtain ⟨ε, hε, hleft_inact, hright_act⟩ := hact
  obtain ⟨δ, hδ, hode_r⟩ := hode
  have hck_right : ∀ s ∈ Ico tHat (tHat + ε), c k (x s) = 0 := by
    intro s hs
    rcases hright_act s hs with hs_s | hs_w
    · exact (mem_stronglyActiveSet_iff.1 hs_s).1
    · exact (mem_weaklyActiveSet_iff.1 hs_w).1
  have hck_zero : c k (x tHat) = 0 := hck_right tHat ⟨le_rfl, by linarith⟩
  have hgrad : gradient (c k) (x tHat) ≠ 0 := gradient_ne_zero_of_hasLICQAt hlicq hck_zero
  have hleft_lim : Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : tHat - ε < tHat)] with t ht
    exact ((mem_inactiveSet_iff.1 (hleft_inact t ⟨ht.1.le, ht.2⟩)).2).symm
  have hfeas : x tHat ∈ feasibleSet c := by
    rw [mem_feasibleSet_iff]
    exact fun i ↦ (complementarity_iff.1 (hcomp tHat (Ioo_subset_Icc_self htHat) i)).1
  have hinner_neg : ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ < 0 := by
    rw [posTangentConeAt_feasibleSet_eq_linearized hfeas (fun i ↦ (hc i).contDiffAt) hlicq,
      mem_linearizedTangentCone_iff] at hnot_tan
    push Not at hnot_tan
    obtain ⟨i, hi_zero, hi_neg⟩ := hnot_tan
    have hik : i = k := by
      by_contra hne
      exact (hsingle i hne).ne' hi_zero
    rwa [← hik]
  have hpos_lim :
      0 < -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2 := by
    have hnum_pos : 0 < -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ := neg_pos.2 hinner_neg
    have hden_pos : 0 < ‖gradient (c k) (x tHat)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 hgrad) 2
    exact div_pos hnum_pos hden_pos
  obtain ⟨hev_other, hev_grad⟩ :=
    eventually_other_pos_and_grad_ne_zero hc hx_at hsingle hgrad
  have hright_lim :
      Tendsto (fun t ↦ lam t k) (𝓝[>] tHat)
        (𝓝 (-⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2)) := by
    have hform := (tendsto_multiplier_formula (hc k) hf hx_at hgrad).mono_left
      (nhdsWithin_le_nhds (s := Ioi tHat))
    refine hform.congr' ?_
    have hev_eps : ∀ᶠ t in 𝓝[>] tHat, t ∈ Ioo tHat (tHat + ε) :=
      Ioo_mem_nhdsGT (by linarith : tHat < tHat + ε)
    have hev_del : ∀ᶠ t in 𝓝[>] tHat, t ∈ Ioo tHat (tHat + δ) :=
      Ioo_mem_nhdsGT (by linarith : tHat < tHat + δ)
    have hev_Icc : ∀ᶠ t in 𝓝[>] tHat, t ∈ Icc 0 T :=
      nhdsWithin_le_nhds (Icc_mem_nhds htHat.1 htHat.2)
    filter_upwards [hev_eps, hev_del, hev_Icc, hev_other.filter_mono nhdsWithin_le_nhds,
      hev_grad.filter_mono nhdsWithin_le_nhds] with t ht_eps ht_del ht_Icc ht_other ht_grad
    exact (single_active_multiplier_eq ht_eps (hode_r t ht_del)
      (fun s hs ↦ hck_right s ⟨hs.1.le, hs.2⟩) ht_other (hcomp t ht_Icc)
      ((hc k).differentiable one_ne_zero (x t)) ht_grad).symm
  have hnot_cont : ¬ ContinuousAt (fun t ↦ lam t k) tHat := by
    intro hcont
    have hl : lam tHat k = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hleft_lim
    have hr :
        lam tHat k =
          -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hright_lim
    linarith
  exact ⟨hleft_lim, hright_lim, hpos_lim, hnot_cont⟩

private lemma becomesInactive_inner_and_limits {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} {lam : ℝ → Fin nc → ℝ} {k : Fin nc} {tHat : ℝ}
    (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hf : ContinuousAt f (x tHat))
    (htHat : tHat ∈ Ioo 0 T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hcomp : ∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hlicq : HasLICQAt c (x tHat))
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j (x tHat))
    (hode : ∃ δ > 0, ∀ t ∈ Ioo (tHat - δ) tHat ∪ Ioo tHat (tHat + δ),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hinact : BecomesInactiveAt c x lam k tHat) :
    c k (x tHat) = 0 ∧
      ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ = 0 ∧
      Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) ∧
      Tendsto (fun t ↦ lam t k) (𝓝[>] tHat) (𝓝 0) := by
  have hx_at : ContinuousAt x tHat := hx_cont.continuousAt (Icc_mem_nhds htHat.1 htHat.2)
  rw [becomesInactiveAt_def] at hinact
  obtain ⟨ε, hε, hleft_not_inact, hright_inact⟩ := hinact
  obtain ⟨δ, hδ, hode_punc⟩ := hode
  set a := max 0 (tHat - ε)
  have ha_lt : a < tHat := max_lt htHat.1 (by linarith)
  have hck_left : ∀ s ∈ Ioo a tHat, c k (x s) = 0 := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 T := ⟨le_trans (le_max_left _ _) hs.1.le, le_trans hs.2.le htHat.2.le⟩
    have hs_Ico : s ∈ Ico (tHat - ε) tHat := ⟨le_trans (le_max_right _ _) hs.1.le, hs.2⟩
    have hcomp_s := complementarity_iff.1 (hcomp s hs_Icc k)
    by_contra hne
    have hpos : 0 < c k (x s) := lt_of_le_of_ne hcomp_s.1 (Ne.symm hne)
    have hlam0 : lam s k = 0 := (mul_eq_zero.mp hcomp_s.2.2).resolve_left hpos.ne'
    exact hleft_not_inact s hs_Ico (mem_inactiveSet_iff.2 ⟨hpos, hlam0⟩)
  have hck_cont : ContinuousAt (fun t ↦ c k (x t)) tHat :=
    (hc k).continuous.continuousAt.comp hx_at
  have hck_left_lim : Tendsto (fun t ↦ c k (x t)) (𝓝[<] tHat) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with s hs
    exact (hck_left s hs).symm
  have hck_zero : c k (x tHat) = 0 :=
    tendsto_nhds_unique (hck_cont.tendsto.mono_left nhdsWithin_le_nhds) hck_left_lim
  have hgrad : gradient (c k) (x tHat) ≠ 0 := gradient_ne_zero_of_hasLICQAt hlicq hck_zero
  have hright_lim : Tendsto (fun t ↦ lam t k) (𝓝[>] tHat) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : tHat < tHat + ε)] with t ht
    exact ((mem_inactiveSet_iff.1 (hright_inact t ht)).2).symm
  obtain ⟨hev_other, hev_grad⟩ :=
    eventually_other_pos_and_grad_ne_zero hc hx_at hsingle hgrad
  have hleft_lim_form :
      Tendsto (fun t ↦ lam t k) (𝓝[<] tHat)
        (𝓝 (-⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2)) := by
    have hform := (tendsto_multiplier_formula (hc k) hf hx_at hgrad).mono_left
      (nhdsWithin_le_nhds (s := Iio tHat))
    refine hform.congr' ?_
    have hev_a : ∀ᶠ t in 𝓝[<] tHat, t ∈ Ioo a tHat := Ioo_mem_nhdsLT ha_lt
    have hev_del : ∀ᶠ t in 𝓝[<] tHat, t ∈ Ioo (tHat - δ) tHat :=
      Ioo_mem_nhdsLT (by linarith : tHat - δ < tHat)
    have hev_Icc : ∀ᶠ t in 𝓝[<] tHat, t ∈ Icc 0 T :=
      nhdsWithin_le_nhds (Icc_mem_nhds htHat.1 htHat.2)
    filter_upwards [hev_a, hev_del, hev_Icc, hev_other.filter_mono nhdsWithin_le_nhds,
      hev_grad.filter_mono nhdsWithin_le_nhds] with t ht_a ht_del ht_Icc ht_other ht_grad
    exact (single_active_multiplier_eq ht_a (hode_punc t (Or.inl ht_del)) hck_left ht_other
      (hcomp t ht_Icc) ((hc k).differentiable one_ne_zero (x t)) ht_grad).symm
  have hinner_le : ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ ≤ 0 := by
    have hnonneg_ev : ∀ᶠ t in 𝓝[<] tHat, 0 ≤ lam t k := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds htHat.1 htHat.2)] with t ht
      exact (complementarity_iff.1 (hcomp t ht k)).2.1
    have hlim_nonneg :
        0 ≤ -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ / ‖gradient (c k) (x tHat)‖ ^ 2 :=
      ge_of_tendsto hleft_lim_form hnonneg_ev
    have hden_pos : 0 < ‖gradient (c k) (x tHat)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 hgrad) 2
    have hnum_nonneg : 0 ≤ -⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ :=
      (div_nonneg_iff.1 hlim_nonneg).resolve_right (fun h ↦ not_lt_of_ge h.2 hden_pos) |>.1
    linarith
  have hinner_ge : 0 ≤ ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    have hinner_cont : ContinuousAt (fun t ↦ ⟪gradient (c k) (x t), f (x t)⟫_ℝ) tHat :=
      ((continuous_gradient_of_contDiff (hc k)).continuousAt.comp hx_at).inner (hf.comp hx_at)
    have hev_neg : ∀ᶠ t in 𝓝 tHat, ⟪gradient (c k) (x t), f (x t)⟫_ℝ < 0 :=
      hinner_cont.eventually (gt_mem_nhds hlt)
    have hev_both : ∀ᶠ t in 𝓝 tHat,
        (∀ j : Fin nc, j ≠ k → 0 < c j (x t)) ∧ ⟪gradient (c k) (x t), f (x t)⟫_ℝ < 0 :=
      hev_other.and hev_neg
    rw [Metric.eventually_nhds_iff] at hev_both
    obtain ⟨η₁, hη₁, hball⟩ := hev_both
    set η := min (min ε δ) (min η₁ (T - tHat))
    have hη_pos : 0 < η := lt_min (lt_min hε hδ) (lt_min hη₁ (sub_pos.2 htHat.2))
    set b := tHat + η / 2 with hb_def
    have hlt_b : tHat < b := by linarith [hb_def]
    have hb_le_T : b ≤ T := by
      have : η ≤ T - tHat := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hb_def]
    have hcont_g : ContinuousOn (fun s ↦ c k (x s)) (Icc tHat b) := by
      refine (hc k).continuous.comp_continuousOn (hx_cont.mono ?_)
      intro s hs
      exact ⟨le_trans htHat.1.le hs.1, le_trans hs.2 hb_le_T⟩
    have hderiv_g :
        ∀ s ∈ Ioo tHat b,
          HasDerivAt (fun r ↦ c k (x r)) ⟪gradient (c k) (x s), f (x s)⟫_ℝ s := by
      intro s hs
      have hs_eps : s ∈ Ioo tHat (tHat + ε) := by
        have : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
        exact ⟨hs.1, by linarith [hs.2, hb_def]⟩
      have hs_del : s ∈ Ioo tHat (tHat + δ) := by
        have : η ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
        exact ⟨hs.1, by linarith [hs.2, hb_def]⟩
      have hs_ball : dist s tHat < η₁ := by
        have hη_le : η ≤ η₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
        linarith [hs.2, hb_def]
      have hs_Icc : s ∈ Icc 0 T :=
        ⟨le_trans htHat.1.le hs.1.le, le_trans hs.2.le hb_le_T⟩
      have hlam_zero : ∀ i : Fin nc, lam s i = 0 := by
        intro i
        by_cases hik : i = k
        · subst hik; exact (mem_inactiveSet_iff.1 (hright_inact s hs_eps)).2
        · exact lam_eq_zero_of_pos (hcomp s hs_Icc i) ((hball hs_ball).1 i hik)
      have hgs0 : gradSum c (x s) (lam s) = 0 := by
        rw [gradSum_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hlam_zero i, zero_smul]
      have hdx : HasDerivAt x (f (x s)) s := by
        have h := hode_punc s (Or.inr hs_del)
        rwa [hgs0, add_zero] at h
      have hcomp_d := ((hc k).differentiable one_ne_zero (x s)).hasFDerivAt.comp_hasDerivAt s hdx
      rwa [← inner_gradient_eq_fderiv] at hcomp_d
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ c k (x s))
      (fun s ↦ ⟪gradient (c k) (x s), f (x s)⟫_ℝ) hlt_b hcont_g hderiv_g
    have hξ_ball : dist ξ tHat < η₁ := by
      have hη_le : η ≤ η₁ := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξ.1)]
      linarith [hξ.2, hb_def]
    have hξ_neg : ⟪gradient (c k) (x ξ), f (x ξ)⟫_ℝ < 0 := (hball hξ_ball).2
    have hb_eps : b ∈ Ioo tHat (tHat + ε) := by
      have : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
      exact ⟨hlt_b, by linarith [hb_def]⟩
    have hcb_pos : 0 < c k (x b) := (mem_inactiveSet_iff.1 (hright_inact b hb_eps)).1
    have hslope_pos : 0 < (c k (x b) - c k (x tHat)) / (b - tHat) := by
      rw [hck_zero, sub_zero]
      exact div_pos hcb_pos (sub_pos.2 hlt_b)
    linarith
  have hinner_eq : ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ = 0 :=
    le_antisymm hinner_le hinner_ge
  have hleft_lim : Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) := by
    simpa [hinner_eq] using hleft_lim_form
  exact ⟨hck_zero, hinner_eq, hleft_lim, hright_lim⟩

/-- Under a single active constraint `k` at `x`, LICQ, `⟪∇ (c k) x, f x⟫ = 0`, and simultaneous
PDS/DCS velocity relations at `x`, the multiplier `lam k` automatically vanishes. -/
theorem multiplier_eq_zero_of_isPDSVelocity_single_active {c : Fin nc → H → ℝ} {f : H → H}
    {x v : H} {lam : Fin nc → ℝ} {k : Fin nc}
    (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x)
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j x)
    (hinner : ⟪gradient (c k) x, f x⟫_ℝ = 0)
    (hpds : IsPDSVelocity c f x v)
    (hdcs : IsDCSVelocity c f x lam v) :
    lam k = 0 := by
  obtain ⟨hx, hv_proj⟩ := isPDSVelocity_iff.1 hpds
  obtain ⟨hv_eq, hcomp⟩ := isDCSVelocity_iff.1 hdcs
  have htan := posTangentConeAt_feasibleSet_eq_linearized hx hc hlicq
  have hf_mem : f x ∈ posTangentConeAt (feasibleSet c) x := by
    rw [htan, mem_linearizedTangentCone_iff]
    intro i hi
    have hik : i = k := by
      by_contra hne
      exact (hsingle i hne).ne' hi
    rw [hik, hinner]
  have hv_f : v = f x := by
    rw [hv_proj]
    exact Optimization.metricProj_eq_self hf_mem
  have hgs0 : gradSum c x lam = gradSum c x 0 := by
    have h1 : gradSum c x lam = 0 := by
      have : f x + gradSum c x lam = f x + 0 := by rw [← hv_eq, hv_f, add_zero]
      exact add_left_cancel this
    have h2 : gradSum c x 0 = 0 := by simp [gradSum_apply]
    rw [h1, h2]
  have hcomp0 : ∀ i : Fin nc, complementarity (c i x) ((0 : Fin nc → ℝ) i) := fun i ↦
    complementarity_iff.2 ⟨(mem_feasibleSet_iff.1 hx) i, le_rfl, mul_zero _⟩
  have hlam0 : lam = 0 := unique_multiplier_of_hasLICQAt hlicq hcomp hcomp0 hgs0
  simp [hlam0]

/-- Continuity of the multiplier when a single active constraint becomes inactive (with open right
interval): if constraint `k` becomes inactive at `tHat ∈ (0, T)` with no other constraints active
at `x tHat`, LICQ holds at `x tHat`, and the DCS ODE holds on a neighborhood of `tHat`, then
`⟪∇ (c k) (x tHat), f (x tHat)⟫ = 0`, `lam tHat k = 0`, both one-sided limits of `lam · k` at
`tHat` equal `0`, and `lam · k` is continuous at `tHat`. -/
theorem multiplier_continuousAt_of_becomesInactive {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} {lam : ℝ → Fin nc → ℝ} {k : Fin nc} {tHat : ℝ}
    (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hf : ContinuousAt f (x tHat))
    (htHat : tHat ∈ Ioo 0 T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hcomp : ∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hlicq : HasLICQAt c (x tHat))
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j (x tHat))
    (hode : ∃ δ > 0, ∀ t ∈ Ioo (tHat - δ) (tHat + δ),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hinact : BecomesInactiveAt c x lam k tHat) :
    ⟪gradient (c k) (x tHat), f (x tHat)⟫_ℝ = 0 ∧
      lam tHat k = 0 ∧
      Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) ∧
      Tendsto (fun t ↦ lam t k) (𝓝[>] tHat) (𝓝 0) ∧
      ContinuousAt (fun t ↦ lam t k) tHat := by
  obtain ⟨δ, hδ, hode_full⟩ := hode
  have hode_punc : ∃ δ' > 0, ∀ t ∈ Ioo (tHat - δ') tHat ∪ Ioo tHat (tHat + δ'),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t :=
    ⟨δ, hδ, fun t ht ↦ hode_full t (by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, lt_trans h2 (by linarith)⟩
      · exact ⟨lt_trans (by linarith) h1, h2⟩)⟩
  obtain ⟨hck_zero, hinner, hleft, hright⟩ :=
    becomesInactive_inner_and_limits hc hf htHat hx_cont hcomp hlicq hsingle hode_punc hinact
  have hderiv_tHat : HasDerivAt x (f (x tHat) + gradSum c (x tHat) (lam tHat)) tHat :=
    hode_full tHat ⟨by linarith, by linarith⟩
  have hck_deriv : HasDerivAt (fun s ↦ c k (x s))
      ⟪gradient (c k) (x tHat), f (x tHat) + gradSum c (x tHat) (lam tHat)⟫_ℝ tHat := by
    have hgrad : HasGradientAt (c k) (gradient (c k) (x tHat)) (x tHat) :=
      ((hc k).differentiable one_ne_zero (x tHat)).hasGradientAt
    simpa [Function.comp_def] using hgrad.hasFDerivAt.comp_hasDerivAt tHat hderiv_tHat
  have hloc_min : IsLocalMin (fun s ↦ c k (x s)) tHat := by
    filter_upwards [Icc_mem_nhds htHat.1 htHat.2] with s hs
    have hcs : 0 ≤ c k (x s) := (complementarity_iff.1 (hcomp s hs k)).1
    linarith
  have hderiv_zero :
      ⟪gradient (c k) (x tHat), f (x tHat) + gradSum c (x tHat) (lam tHat)⟫_ℝ = 0 :=
    hloc_min.hasDerivAt_eq_zero hck_deriv
  have hgs_single : gradSum c (x tHat) (lam tHat) = lam tHat k • gradient (c k) (x tHat) := by
    rw [gradSum_apply]
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    have hcj_pos : 0 < c j (x tHat) := hsingle j hjk
    have hcj_comp := complementarity_iff.1 (hcomp tHat ⟨htHat.1.le, htHat.2.le⟩ j)
    have hlamj : lam tHat j = 0 := (mul_eq_zero.mp hcj_comp.2.2).resolve_left hcj_pos.ne'
    simp [hlamj]
  have hgnz : gradient (c k) (x tHat) ≠ 0 := by
    have hli := (hasLICQAt_iff c (x tHat)).1 hlicq
    exact hli.ne_zero ⟨k, hck_zero⟩
  have hnorm_pos : 0 < ‖gradient (c k) (x tHat)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgnz)
  rw [hgs_single, inner_add_right, hinner, zero_add, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hderiv_zero
  have hlam_tHat : lam tHat k = 0 := (mul_eq_zero.mp hderiv_zero).resolve_right hnorm_pos.ne'
  have hcont : ContinuousAt (fun t ↦ lam t k) tHat :=
    continuousAt_of_tendsto_nhdsWithin_Iio_Ioi (by simpa [hlam_tHat] using hleft)
      (by simpa [hlam_tHat] using hright)
  exact ⟨hinner, hlam_tHat, hleft, hright, hcont⟩

/-- Left-limit behavior at a single-constraint switch: whether constraint `k` becomes active
(`BecomesActiveAt`) or becomes inactive (`BecomesInactiveAt`), both the constraint value
`c k (x t)` and the multiplier `lam t k` converge to `0` as `t → tHat⁻`. -/
theorem left_limits_zero_at_switch {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} {lam : ℝ → Fin nc → ℝ} {k : Fin nc} {tHat : ℝ}
    (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hf : ContinuousAt f (x tHat))
    (htHat : tHat ∈ Ioo 0 T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hcomp : ∀ t ∈ Icc 0 T, ∀ i : Fin nc, complementarity (c i (x t)) (lam t i))
    (hlicq : HasLICQAt c (x tHat))
    (hsingle : ∀ j : Fin nc, j ≠ k → 0 < c j (x tHat))
    (hode : ∃ δ > 0, ∀ t ∈ Ioo (tHat - δ) tHat ∪ Ioo tHat (tHat + δ),
      HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t)
    (hsw : BecomesActiveAt c x lam k tHat ∨ BecomesInactiveAt c x lam k tHat) :
    Tendsto (fun t ↦ c k (x t)) (𝓝[<] tHat) (𝓝 0) ∧
      Tendsto (fun t ↦ lam t k) (𝓝[<] tHat) (𝓝 0) := by
  have hx_at : ContinuousAt x tHat := hx_cont.continuousAt (Icc_mem_nhds htHat.1 htHat.2)
  have hck_cont : ContinuousAt (fun t ↦ c k (x t)) tHat :=
    (hc k).continuous.continuousAt.comp hx_at
  rcases hsw with hact | hinact
  · rw [becomesActiveAt_def] at hact
    obtain ⟨ε, hε, hleft_inact, hright_act⟩ := hact
    have hck_zero : c k (x tHat) = 0 := by
      rcases hright_act tHat ⟨le_rfl, by linarith⟩ with hs | hw
      · exact (mem_stronglyActiveSet_iff.1 hs).1
      · exact (mem_weaklyActiveSet_iff.1 hw).1
    refine ⟨by simpa [hck_zero] using hck_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : tHat - ε < tHat)] with t ht
    exact ((mem_inactiveSet_iff.1 (hleft_inact t ⟨ht.1.le, ht.2⟩)).2).symm
  · obtain ⟨hck_zero, _, hleft_lam, _⟩ :=
      becomesInactive_inner_and_limits hc hf htHat hx_cont hcomp hlicq hsingle hode hinact
    exact ⟨by simpa [hck_zero] using hck_cont.tendsto.mono_left nhdsWithin_le_nhds, hleft_lam⟩

end HilbertSwitches

/-! ### Part B: Errata Counterexamples (Standard Lean Axioms) -/

section ErrataCounterexamples

/-- Erratum for the definition of becoming inactive: no continuous constraint `t ↦ c k (x t)`
satisfying complementarity on a left neighborhood `(tHat - δ, tHat)` can satisfy the literal
half-closed-right-interval predicate `BecomesInactiveAtLiteral` at `tHat`. -/
theorem not_becomesInactiveAtLiteral_of_continuous {H : Type*} {nc : ℕ}
    {c : Fin nc → H → ℝ} {x : ℝ → H} {lam : ℝ → Fin nc → ℝ} {k : Fin nc} {tHat δ : ℝ}
    (hδ : 0 < δ)
    (hc_cont : ContinuousAt (fun t ↦ c k (x t)) tHat)
    (hcomp : ∀ t ∈ Ioo (tHat - δ) tHat, complementarity (c k (x t)) (lam t k)) :
    ¬ BecomesInactiveAtLiteral c x lam k tHat := by
  intro hlit
  rw [becomesInactiveAtLiteral_def] at hlit
  obtain ⟨ε, hε, hleft, hright⟩ := hlit
  have hpos : 0 < c k (x tHat) :=
    (mem_inactiveSet_iff.1 (hright tHat ⟨le_rfl, by linarith⟩)).1
  have hleft_lim : Tendsto (fun t ↦ c k (x t)) (𝓝[<] tHat) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [lt_min hε hδ] : tHat - min ε δ < tHat)] with t ht
    have ht_eps : t ∈ Ico (tHat - ε) tHat := ⟨by linarith [min_le_left ε δ, ht.1], ht.2⟩
    have ht_del : t ∈ Ioo (tHat - δ) tHat := ⟨by linarith [min_le_right ε δ, ht.1], ht.2⟩
    have hc_t := complementarity_iff.1 (hcomp t ht_del)
    symm
    by_contra hne
    have hc_pos : 0 < c k (x t) := lt_of_le_of_ne hc_t.1 (Ne.symm hne)
    have hlam0 : lam t k = 0 := (mul_eq_zero.mp hc_t.2.2).resolve_left hc_pos.ne'
    exact hleft t ht_eps (mem_inactiveSet_iff.2 ⟨hc_pos, hlam0⟩)
  have hzero : c k (x tHat) = 0 :=
    tendsto_nhds_unique (hc_cont.tendsto.mono_left nhdsWithin_le_nhds) hleft_lim
  linarith

private lemma hasGradientAt_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a x : H) (d : ℝ) :
    gradient (fun y ↦ ⟪a, y⟫_ℝ + d) x = a := by
  have h1 : HasFDerivAt (fun y ↦ ⟪a, y⟫_ℝ) (InnerProductSpace.toDual ℝ H a) x :=
    (InnerProductSpace.toDual ℝ H a).hasFDerivAt
  have hfd : HasFDerivAt (fun y ↦ ⟪a, y⟫_ℝ + d) (InnerProductSpace.toDual ℝ H a) x :=
    h1.add_const d
  rw [gradient, hfd.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma contDiff_inner_const {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (a : H) (d : ℝ) :
    ContDiff ℝ 2 (fun y ↦ ⟪a, y⟫_ℝ + d) :=
  (InnerProductSpace.toDual ℝ H a).contDiff.add contDiff_const

private lemma hasDerivAt_euc3 {g₀ g₁ g₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) (h₂ : HasDerivAt g₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s, g₂ s])
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hfun : (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s, g₂ s]) =
      fun s ↦ g₀ s • e 0 + g₁ s • e 1 + g₂ s • e 2 := by
    funext s; ext i; fin_cases i <;> simp [e]
  have hvec : WithLp.toLp 2 ![d₀, d₁, d₂] = d₀ • e 0 + d₁ • e 1 + d₂ • e 2 := by
    ext i; fin_cases i <;> simp [e]
  rw [hfun, hvec]
  exact ((h₀.smul_const (e 0)).add (h₁.smul_const (e 1))).add (h₂.smul_const (e 2))

private lemma hasDerivAt_euc2 {g₀ g₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hfun : (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s]) = fun s ↦ g₀ s • e 0 + g₁ s • e 1 := by
    funext s; ext i; fin_cases i <;> simp [e]
  have hvec : WithLp.toLp 2 ![d₀, d₁] = d₀ • e 0 + d₁ • e 1 := by
    ext i; fin_cases i <;> simp [e]
  rw [hfun, hvec]
  exact (h₀.smul_const (e 0)).add (h₁.smul_const (e 1))

private lemma hasDerivAt_cubic_hinge (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s < 1 then (1 - s) ^ 3 else 0)
      (if t < 1 then -3 * (t - 1) ^ 2 else 0) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-3 * (t - 1) ^ 2) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hpow := hsub.pow 3
      have hval : (3 : ℕ) * (1 - t) ^ (3 - 1) * (-1) = -3 * (t - 1) ^ 2 := by ring
      rwa [hval] at hpow
    simp only [hlt, ↓reduceIte]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    have hslt : s < 1 := hs
    simp [hslt]
  · simp only [lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min 1 (Real.sqrt ε), lt_min zero_lt_one (Real.sqrt_pos.2 hε), fun h hdist hne ↦ ?_⟩
    have habs : |h| < min 1 (Real.sqrt ε) := by simpa [Real.dist_eq] using hdist
    have hlt_sqrt : |h| < Real.sqrt ε := lt_of_lt_of_le habs (min_le_right _ _)
    simp only [lt_irrefl, ↓reduceIte, smul_eq_mul, dist_zero_right, Real.norm_eq_abs, sub_zero]
    by_cases h1 : 1 + h < 1
    · simp only [h1, ↓reduceIte]
      have hsimp : h⁻¹ * (1 - (1 + h)) ^ 3 = -(h ^ 2) := by
        have hne' : h ≠ 0 := hne
        field_simp [hne']
        ring
      rw [hsimp, abs_neg, abs_pow]
      have hsq : |h| ^ 2 < (Real.sqrt ε) ^ 2 :=
        pow_lt_pow_left₀ hlt_sqrt (abs_nonneg h) (by norm_num)
      rwa [Real.sq_sqrt hε.le] at hsq
    · simp only [h1, ↓reduceIte, mul_zero, abs_zero]
      exact hε
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    have hge : ¬ s < 1 := not_lt.2 (le_of_lt hs)
    simp [hge]

/-- Counterexample showing multiplier discontinuity can fail when multiple constraints are active
at the switching time: on `EuclideanSpace ℝ (Fin 3)` with `nc = 2` smooth linear constraints
satisfying convexity, closedness, and LICQ everywhere, and a smooth vector field `f`, there exists
a DCS/PDS trajectory `(x, lam)` on `[0, 2]` where constraint `1` becomes active at `tHat = 1` and
`f (x 1) ∉ posTangentConeAt (feasibleSet c) (x 1)`, yet `t ↦ lam t 1` is continuous at `1`. -/
theorem counterexample_prop2_part2_multiConstraint :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x : ℝ → EuclideanSpace ℝ (Fin 3))
      (lam : ℝ → Fin 2 → ℝ),
      (∀ i : Fin 2, ContDiff ℝ 2 (c i)) ∧
      ContDiff ℝ 2 f ∧
      IsClosed (feasibleSet c) ∧
      Convex ℝ (feasibleSet c) ∧
      (∀ y ∈ feasibleSet c, HasLICQAt c y) ∧
      IsDCSTrajectory c f 2 x lam ∧
      IsPDSTrajectory c f 2 x ∧
      BecomesActiveAt c x lam 1 1 ∧
      f (x 1) ∉ posTangentConeAt (feasibleSet c) (x 1) ∧
      ContinuousAt (fun t ↦ lam t 1) 1 := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let c : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i y ↦
    match i with
    | ⟨0, _⟩ => y 0
    | ⟨1, _⟩ => y 1
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    WithLp.toLp 2 ![-1, -3 * (y 2 - 1) ^ 2, 1]
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![0, if t < 1 then (1 - t) ^ 3 else 0, t]
  let lam : ℝ → Fin 2 → ℝ := fun t ↦ ![1, if t < 1 then 0 else 3 * (t - 1) ^ 2]
  have hc0_eq : c 0 = fun y ↦ ⟪e 0, y⟫_ℝ + 0 := by
    funext y; simp [c, e, EuclideanSpace.inner_single_left]
  have hc1_eq : c 1 = fun y ↦ ⟪e 1, y⟫_ℝ + 0 := by
    funext y; simp [c, e, EuclideanSpace.inner_single_left]
  have hc_cd2 : ∀ i : Fin 2, ContDiff ℝ 2 (c i) := by
    intro i; fin_cases i
    · rw [hc0_eq]; exact contDiff_inner_const (e 0) 0
    · rw [hc1_eq]; exact contDiff_inner_const (e 1) 0
  have hgrad0 : ∀ y, gradient (c 0) y = e 0 := fun y ↦ by
    rw [hc0_eq]; exact hasGradientAt_inner_const (e 0) y 0
  have hgrad1 : ∀ y, gradient (c 1) y = e 1 := fun y ↦ by
    rw [hc1_eq]; exact hasGradientAt_inner_const (e 1) y 0
  have hf_cd2 : ContDiff ℝ 2 f := by
    have hfeq : f = fun y ↦ (-1 : ℝ) • e 0 + (-3 * (y 2 - 1) ^ 2) • e 1 + (1 : ℝ) • e 2 := by
      funext y; ext i; fin_cases i <;> simp [f, e]
    rw [hfeq]
    have hcoord2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) := by
      have h2 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) = fun y ↦ ⟪e 2, y⟫_ℝ + 0 := by
        funext y; simp [e, EuclideanSpace.inner_single_left]
      rw [h2]; exact contDiff_inner_const (e 2) 0
    have hmid : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ -3 * (y 2 - 1) ^ 2) :=
      contDiff_const.mul ((hcoord2.sub contDiff_const).pow 2)
    exact (contDiff_const.add (hmid.smul contDiff_const)).add contDiff_const
  have hclosed : IsClosed (feasibleSet c) :=
    isClosed_feasibleSet fun i ↦ (hc_cd2 i).continuous
  have hconv : Convex ℝ (feasibleSet c) := by
    intro u hu v hv a b ha hb _
    rw [mem_feasibleSet_iff] at hu hv ⊢
    intro i; fin_cases i
    · have hu0 : 0 ≤ u 0 := hu 0
      have hv0 : 0 ≤ v 0 := hv 0
      change 0 ≤ a * u 0 + b * v 0
      nlinarith
    · have hu1 : 0 ≤ u 1 := hu 1
      have hv1 : 0 ≤ v 1 := hv 1
      change 0 ≤ a * u 1 + b * v 1
      nlinarith
  have hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y := by
    intro y _
    rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
    intro g hg j
    have hinner_zero : ∀ idx : Fin 3,
        ∑ i : {i : Fin 2 // c i y = 0}, g i * ⟪e idx, gradient (c i.1) y⟫_ℝ = 0 := by
      intro idx
      have h0 : ⟪e idx, ∑ i : {i : Fin 2 // c i y = 0}, g i • gradient (c i.1) y⟫_ℝ = 0 := by
        rw [hg, inner_zero_right]
      simpa [inner_sum, real_inner_smul_right] using h0
    rcases j with ⟨j, hj⟩
    fin_cases j
    · have h0 := hinner_zero 0
      rw [Finset.sum_eq_single ⟨0, hj⟩] at h0
      · simpa [hgrad0, e, EuclideanSpace.inner_single_left] using h0
      · intro b _ hb
        rcases b with ⟨b, hb'⟩
        fin_cases b
        · exact (hb rfl).elim
        · simp [hgrad1, e, EuclideanSpace.inner_single_left]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have h1 := hinner_zero 1
      rw [Finset.sum_eq_single ⟨1, hj⟩] at h1
      · simpa [hgrad1, e, EuclideanSpace.inner_single_left] using h1
      · intro b _ hb
        rcases b with ⟨b, hb'⟩
        fin_cases b
        · simp [hgrad0, e, EuclideanSpace.inner_single_left]
        · exact (hb rfl).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hderiv_all : ∀ t : ℝ, HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t := by
    intro t
    have hd : HasDerivAt x (WithLp.toLp 2 ![0, if t < 1 then -3 * (t - 1) ^ 2 else 0, 1]) t :=
      hasDerivAt_euc3 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_cubic_hinge t) (hasDerivAt_id' t)
    have hvec :
        f (x t) + gradSum c (x t) (lam t) =
          WithLp.toLp 2 ![0, if t < 1 then -3 * (t - 1) ^ 2 else 0, 1] := by
      ext i
      fin_cases i
      · by_cases hlt : t < 1 <;>
          simp [f, lam, gradSum_apply, hgrad0, hgrad1, e, hlt]
      · by_cases hlt : t < 1 <;>
          simp [f, x, lam, gradSum_apply, hgrad0, hgrad1, e, hlt]
      · by_cases hlt : t < 1 <;>
          simp [f, lam, gradSum_apply, hgrad0, hgrad1, e, hlt]
    rwa [hvec]
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.2 fun t ↦ (hderiv_all t).continuousAt
  have hdcs : IsDCSTrajectory c f 2 x lam := by
    rw [isDCSTrajectory_def]
    refine ⟨hx_cont.continuousOn, ?_, Filter.Eventually.of_forall hderiv_all⟩
    intro t _ i
    rw [complementarity_iff]
    fin_cases i
    · simp [c, x, lam]
    · by_cases hlt : t < 1
      · simp only [c, x, lam, hlt, ↓reduceIte, Matrix.cons_val_one]
        exact ⟨pow_nonneg (by linarith) 3, le_rfl, mul_zero _⟩
      · have hc1 : c 1 (x t) = 0 := by simp [c, x, hlt]
        have hl1 : lam t 1 = 3 * (t - 1) ^ 2 := by simp [lam, hlt]
        change 0 ≤ c 1 (x t) ∧ 0 ≤ lam t 1 ∧ c 1 (x t) * lam t 1 = 0
        rw [hc1, hl1]
        exact ⟨le_rfl, by positivity, zero_mul _⟩
  have hpds : IsPDSTrajectory c f 2 x :=
    (isPDSTrajectory_iff_exists_isDCSTrajectory
      (fun i ↦ (hc_cd2 i).of_le (by norm_num)) hlicq).2 ⟨lam, hdcs⟩
  have hact : BecomesActiveAt c x lam 1 1 := by
    rw [becomesActiveAt_def]
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro t ht
      rw [mem_inactiveSet_iff]
      have hlt : t < 1 := ht.2
      simp [c, x, lam, hlt]
    · intro t ht
      have hge : ¬ t < 1 := not_lt.2 ht.1
      rw [mem_union, mem_stronglyActiveSet_iff, mem_weaklyActiveSet_iff]
      have hc1 : c 1 (x t) = 0 := by simp [c, x, hge]
      have hl1 : lam t 1 = 3 * (t - 1) ^ 2 := by simp [lam, hge]
      rw [hc1, hl1]
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact Or.inr ⟨rfl, by norm_num⟩
      · have hsub : 0 < t - 1 := sub_pos.2 hgt
        exact Or.inl ⟨rfl, by positivity⟩
  have hnot_tan : f (x 1) ∉ posTangentConeAt (feasibleSet c) (x 1) := by
    have hx1 : x 1 ∈ feasibleSet c := by
      rw [mem_feasibleSet_iff]
      intro i; fin_cases i <;> simp [c, x]
    rw [posTangentConeAt_feasibleSet_eq_linearized hx1
      (fun i ↦ ((hc_cd2 i).of_le (by norm_num)).contDiffAt) (hlicq (x 1) hx1),
      mem_linearizedTangentCone_iff]
    intro hmem
    have h0 := hmem 0 (by simp [c, x])
    rw [hgrad0] at h0
    simp [e, EuclideanSpace.inner_single_left, f] at h0
    linarith
  have hcont_lam : ContinuousAt (fun t ↦ lam t 1) 1 := by
    have hl : Tendsto (fun t ↦ lam t 1) (𝓝[<] (1 : ℝ)) (𝓝 (lam 1 1)) := by
      have hval : lam 1 1 = 0 := by simp [lam]
      rw [hval]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hlt : t < 1 := ht
      simp [lam, hlt]
    have hr : Tendsto (fun t ↦ lam t 1) (𝓝[>] (1 : ℝ)) (𝓝 (lam 1 1)) := by
      have hval : lam 1 1 = 0 := by simp [lam]
      rw [hval]
      have hpoly : Tendsto (fun t : ℝ ↦ 3 * (t - 1) ^ 2) (𝓝[>] 1) (𝓝 0) := by
        have hc_p : ContinuousAt (fun t : ℝ ↦ 3 * (t - 1) ^ 2) 1 := by fun_prop
        simpa using hc_p.tendsto.mono_left nhdsWithin_le_nhds
      refine hpoly.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hge : ¬ t < 1 := not_lt.2 (le_of_lt ht)
      simp [lam, hge]
    exact continuousAt_of_tendsto_nhdsWithin_Iio_Ioi hl hr
  exact ⟨c, f, x, lam, hc_cd2, hf_cd2, hclosed, hconv, hlicq, hdcs, hpds, hact, hnot_tan, hcont_lam⟩

/-- Counterexample showing multiplier continuity at deactivation can fail when multiple constraints
are active at the switching time: on `EuclideanSpace ℝ (Fin 2)` with `nc = 2` smooth linear
constraints satisfying convexity, closedness, and LICQ everywhere, and a constant vector field `f`,
there exists a DCS/PDS trajectory `(x, lam)` on `[0, 2]` satisfying the DCS ODE pointwise on
`(0, 1) ∪ (1, 2)` where constraint `1` becomes inactive at `tHat = 1`, yet `t ↦ lam t 1` has a
strictly positive left limit and zero right limit at `1` (hence is discontinuous at `1`). -/
theorem counterexample_prop2_part3_multiConstraint :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (lam : ℝ → Fin 2 → ℝ),
      (∀ i : Fin 2, ContDiff ℝ 2 (c i)) ∧
      ContDiff ℝ 2 f ∧
      IsClosed (feasibleSet c) ∧
      Convex ℝ (feasibleSet c) ∧
      (∀ y ∈ feasibleSet c, HasLICQAt c y) ∧
      IsDCSTrajectory c f 2 x lam ∧
      IsPDSTrajectory c f 2 x ∧
      (∀ t ∈ Ioo (0 : ℝ) 1 ∪ Ioo 1 2, HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t) ∧
      BecomesInactiveAt c x lam 1 1 ∧
      (∃ L > 0, Tendsto (fun t ↦ lam t 1) (𝓝[<] (1 : ℝ)) (𝓝 L)) ∧
      Tendsto (fun t ↦ lam t 1) (𝓝[>] (1 : ℝ)) (𝓝 0) ∧
      ¬ ContinuousAt (fun t ↦ lam t 1) 1 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦
    match i with
    | ⟨0, _⟩ => y 0
    | ⟨1, _⟩ => y 0 + y 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦
    WithLp.toLp 2 ![-2, 1]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t ≤ 1 then WithLp.toLp 2 ![(3 / 2 : ℝ) * (1 - t), -(3 / 2 : ℝ) * (1 - t)]
    else WithLp.toLp 2 ![0, t - 1]
  let lam : ℝ → Fin 2 → ℝ := fun t ↦ if t < 1 then ![0, (1 / 2 : ℝ)] else ![2, 0]
  have hc0_eq : c 0 = fun y ↦ ⟪e 0, y⟫_ℝ + 0 := by
    funext y; simp [c, e, EuclideanSpace.inner_single_left]
  have hc1_eq : c 1 = fun y ↦ ⟪e 0 + e 1, y⟫_ℝ + 0 := by
    funext y; simp [c, e, inner_add_left, EuclideanSpace.inner_single_left]
  have hc_cd2 : ∀ i : Fin 2, ContDiff ℝ 2 (c i) := by
    intro i; fin_cases i
    · rw [hc0_eq]; exact contDiff_inner_const (e 0) 0
    · rw [hc1_eq]; exact contDiff_inner_const (e 0 + e 1) 0
  have hgrad0 : ∀ y, gradient (c 0) y = e 0 := fun y ↦ by
    rw [hc0_eq]; exact hasGradientAt_inner_const (e 0) y 0
  have hgrad1 : ∀ y, gradient (c 1) y = e 0 + e 1 := fun y ↦ by
    rw [hc1_eq]; exact hasGradientAt_inner_const (e 0 + e 1) y 0
  have hf_cd2 : ContDiff ℝ 2 f := contDiff_const
  have hclosed : IsClosed (feasibleSet c) :=
    isClosed_feasibleSet fun i ↦ (hc_cd2 i).continuous
  have hconv : Convex ℝ (feasibleSet c) := by
    intro u hu v hv a b ha hb _
    rw [mem_feasibleSet_iff] at hu hv ⊢
    intro i; fin_cases i
    · have hu0 : 0 ≤ u 0 := hu 0
      have hv0 : 0 ≤ v 0 := hv 0
      change 0 ≤ a * u 0 + b * v 0
      nlinarith
    · have hu1 : 0 ≤ u 0 + u 1 := hu 1
      have hv1 : 0 ≤ v 0 + v 1 := hv 1
      change 0 ≤ (a * u 0 + b * v 0) + (a * u 1 + b * v 1)
      nlinarith
  have hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y := by
    intro y _
    rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
    intro g hg
    have hinner_zero : ∀ idx : Fin 2,
        ∑ i : {i : Fin 2 // c i y = 0}, g i * ⟪e idx, gradient (c i.1) y⟫_ℝ = 0 := by
      intro idx
      have h0 : ⟪e idx, ∑ i : {i : Fin 2 // c i y = 0}, g i • gradient (c i.1) y⟫_ℝ = 0 := by
        rw [hg, inner_zero_right]
      simpa [inner_sum, real_inner_smul_right] using h0
    have hg1 : ∀ h1 : c 1 y = 0, g ⟨1, h1⟩ = 0 := by
      intro h1
      have hsum := hinner_zero 1
      rw [Finset.sum_eq_single ⟨1, h1⟩] at hsum
      · simpa [hgrad1, e, inner_add_right, EuclideanSpace.inner_single_left] using hsum
      · intro b _ hb
        rcases b with ⟨b, hb'⟩
        fin_cases b
        · simp [hgrad0, e, EuclideanSpace.inner_single_left]
        · exact (hb rfl).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    intro j
    rcases j with ⟨j, hj⟩
    fin_cases j
    · have h0 := hinner_zero 0
      rw [Finset.sum_eq_single ⟨0, hj⟩] at h0
      · simpa [hgrad0, e, EuclideanSpace.inner_single_left] using h0
      · intro b _ hb
        rcases b with ⟨b, hb'⟩
        fin_cases b
        · exact (hb rfl).elim
        · simp [hg1 hb']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · exact hg1 hj
  have hderiv_ne : ∀ t : ℝ, t ≠ 1 → HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hd0 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * (1 - s)) (-(3 / 2 : ℝ)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
        simpa using h1.const_mul (3 / 2 : ℝ)
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(3 / 2 : ℝ) * (1 - s)) (3 / 2 : ℝ) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
        simpa using h1.const_mul (-(3 / 2 : ℝ))
      have hd : HasDerivAt x (WithLp.toLp 2 ![-(3 / 2 : ℝ), 3 / 2]) t := by
        refine (hasDerivAt_euc2 hd0 hd1).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hsle : s ≤ 1 := le_of_lt hs
        simp [x, hsle]
      have hvec : f (x t) + gradSum c (x t) (lam t) = WithLp.toLp 2 ![-(3 / 2 : ℝ), 3 / 2] := by
        ext i; fin_cases i
        · simp [f, lam, hlt, gradSum_apply, hgrad0, hgrad1, e]; ring
        · simp [f, lam, hlt, gradSum_apply, hgrad0, hgrad1, e]; ring
      rwa [hvec]
    · have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
      have hd : HasDerivAt x (WithLp.toLp 2 ![(0 : ℝ), 1]) t := by
        refine (hasDerivAt_euc2 hd0 hd1).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have hsgt : ¬ s ≤ 1 := not_le.2 hs
        simp [x, hsgt]
      have hvec : f (x t) + gradSum c (x t) (lam t) = WithLp.toLp 2 ![(0 : ℝ), 1] := by
        ext i; fin_cases i
        · simp [f, lam, not_lt.2 hgt.le, gradSum_apply, hgrad0, hgrad1, e]
        · simp [f, lam, not_lt.2 hgt.le, gradSum_apply, hgrad0, hgrad1, e]
      rwa [hvec]
  have hx_cont : Continuous x := by
    have hx_eq : x = fun t ↦
        (if t ≤ 1 then (3 / 2 : ℝ) * (1 - t) else 0) • e 0 +
        (if t ≤ 1 then -(3 / 2 : ℝ) * (1 - t) else t - 1) • e 1 := by
      funext t; ext i; fin_cases i <;> by_cases h : t ≤ 1 <;> simp [x, e, h]
    rw [hx_eq]
    have h0 : Continuous (fun t : ℝ ↦ if t ≤ 1 then (3 / 2 : ℝ) * (1 - t) else 0) := by
      refine continuous_if_le continuous_id continuous_const
        (by fun_prop : Continuous fun t : ℝ ↦ (3 / 2 : ℝ) * (1 - t)).continuousOn
        continuousOn_const ?_
      intro t ht; simp [ht]
    have h1 : Continuous (fun t : ℝ ↦ if t ≤ 1 then -(3 / 2 : ℝ) * (1 - t) else t - 1) := by
      refine continuous_if_le continuous_id continuous_const
        (by fun_prop : Continuous fun t : ℝ ↦ -(3 / 2 : ℝ) * (1 - t)).continuousOn
        (by fun_prop : Continuous fun t : ℝ ↦ t - 1).continuousOn ?_
      intro t ht; simp [ht]
    exact (h0.smul continuous_const).add (h1.smul continuous_const)
  have hdcs : IsDCSTrajectory c f 2 x lam := by
    rw [isDCSTrajectory_def]
    refine ⟨hx_cont.continuousOn, ?_, ?_⟩
    · intro t _ i
      rw [complementarity_iff]
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · fin_cases i
        · simp only [c, x, lam, hlt.le, hlt, ↓reduceIte, Matrix.cons_val_zero]
          exact ⟨by linarith, le_rfl, mul_zero _⟩
        · simp only [c, x, lam, hlt.le, hlt, ↓reduceIte, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          refine ⟨by linarith, by norm_num, by ring⟩
      · fin_cases i
        · simp [c, x, lam]
        · simp [c, x, lam]
      · fin_cases i
        · simp [c, x, lam, not_le.2 hgt, not_lt.2 hgt.le]
        · simp only [c, x, lam, not_le.2 hgt, not_lt.2 hgt.le, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, le_rfl, mul_zero _⟩
    · have hne1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)), t ≠ 1 := by
        rw [ae_iff]
        have hsub : {t : ℝ | ¬ t ≠ 1} ⊆ ({1} : Set ℝ) := fun t ht ↦ by simpa using ht
        refine measure_mono_null hsub ?_
        exact le_antisymm
          ((Measure.restrict_apply_le (Ioo (0 : ℝ) 2) ({1} : Set ℝ)).trans_eq
            (measure_singleton (1 : ℝ)))
          bot_le
      filter_upwards [hne1] with t ht
      exact hderiv_ne t ht
  have hpds : IsPDSTrajectory c f 2 x :=
    (isPDSTrajectory_iff_exists_isDCSTrajectory
      (fun i ↦ (hc_cd2 i).of_le (by norm_num)) hlicq).2 ⟨lam, hdcs⟩
  have hinact : BecomesInactiveAt c x lam 1 1 := by
    rw [becomesInactiveAt_def]
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro t ht
      rw [mem_inactiveSet_iff]
      have hlt : t < 1 := ht.2
      simp [c, x, hlt.le]
    · intro t ht
      rw [mem_inactiveSet_iff]
      have hgt : 1 < t := ht.1
      simp [c, x, lam, not_le.2 hgt, not_lt.2 hgt.le]
      linarith
  have hode_pt :
      ∀ t ∈ Ioo (0 : ℝ) 1 ∪ Ioo 1 2, HasDerivAt x (f (x t) + gradSum c (x t) (lam t)) t := by
    intro t ht
    rcases ht with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact hderiv_ne t hlt.ne
    · exact hderiv_ne t hgt.ne'
  have hl : Tendsto (fun t ↦ lam t 1) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : t < 1 := ht
    simp [lam, hlt]
  have hr : Tendsto (fun t ↦ lam t 1) (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt : 1 < t := ht
    simp [lam, not_lt.2 hgt.le]
  have hnot_cont : ¬ ContinuousAt (fun t ↦ lam t 1) 1 := by
    intro hcont
    have heq : lam 1 1 = 1 / 2 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hl
    have hval : lam 1 1 = 0 := by simp [lam]
    linarith
  exact ⟨c, f, x, lam, hc_cd2, hf_cd2, hclosed, hconv, hlicq, hdcs, hpds, hode_pt, hinact,
    ⟨1 / 2, by norm_num, hl⟩, hr, hnot_cont⟩

/-- Counterexample to the missing minus sign in the unsigned closed-form multiplier formula
`max 0 (⟪∇ c_k, f⟫ / ‖∇ c_k‖ ^ 2)` on the smooth, closed, convex, globally LICQ planar rotational
system `c 0 x = x 1 + 1`, `f x = (x 1, -x 0)` at the active boundary state `x₀ = (√3, -1)` with
active multiplier `λ₀ = √3`. -/
theorem counterexample_eq5_missing_minus :
    ∃ (c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2))
      (lam₀ : Fin 1 → ℝ),
      (∀ i : Fin 1, ContDiff ℝ 2 (c i)) ∧
      ContDiff ℝ 2 f ∧
      IsClosed (feasibleSet c) ∧
      Convex ℝ (feasibleSet c) ∧
      (∀ y ∈ feasibleSet c, HasLICQAt c y) ∧
      IsDCSVelocity c f x₀ lam₀ (f x₀ + gradSum c x₀ lam₀) ∧
      IsPDSVelocity c f x₀ (f x₀ + gradSum c x₀ lam₀) ∧
      max 0 (⟪gradient (c 0) x₀, f x₀⟫_ℝ / ‖gradient (c 0) x₀‖ ^ 2) = 0 ∧
      max 0 (-⟪gradient (c 0) x₀, f x₀⟫_ℝ / ‖gradient (c 0) x₀‖ ^ 2) = lam₀ 0 ∧
      lam₀ 0 = Real.sqrt 3 ∧
      max 0 (⟪gradient (c 0) x₀, f x₀⟫_ℝ / ‖gradient (c 0) x₀‖ ^ 2) ≠ lam₀ 0 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 1 + 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    WithLp.toLp 2 ![y 1, -y 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 3, -1]
  let lam₀ : Fin 1 → ℝ := ![Real.sqrt 3]
  have hc_eq : c 0 = fun y ↦ ⟪e 1, y⟫_ℝ + 1 := by
    funext y; simp [c, e, EuclideanSpace.inner_single_left]
  have hc_cd2 : ∀ i : Fin 1, ContDiff ℝ 2 (c i) := by
    intro i; fin_cases i; rw [hc_eq]; exact contDiff_inner_const (e 1) 1
  have hf_cd2 : ContDiff ℝ 2 f := by
    have hf_eq : f = fun y ↦ ⟪e 1, y⟫_ℝ • e 0 + (-⟪e 0, y⟫_ℝ) • e 1 := by
      funext y; ext i; fin_cases i <;> simp [f, e, EuclideanSpace.inner_single_left]
    rw [hf_eq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (e 1)).contDiff.smul
        contDiff_const).add
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (e 0)).contDiff.neg).smul
        contDiff_const)
  have hclosed : IsClosed (feasibleSet c) :=
    isClosed_feasibleSet fun i ↦ (hc_cd2 i).continuous
  have hconv : Convex ℝ (feasibleSet c) := by
    intro a ha b hb u v hu hv huv
    rw [mem_feasibleSet_iff] at ha hb ⊢
    intro i; fin_cases i
    have ha1 : 0 ≤ a 1 + 1 := ha 0
    have hb1 : 0 ≤ b 1 + 1 := hb 0
    change 0 ≤ (u • a + v • b) 1 + 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hgrad_all : ∀ y, gradient (c 0) y = e 1 := fun y ↦ by
    rw [hc_eq]; exact hasGradientAt_inner_const (e 1) y 1
  have hgrad : gradient (c 0) x₀ = e 1 := hgrad_all x₀
  have hcd : ∀ i : Fin 1, ContDiffAt ℝ 1 (c i) x₀ := fun i ↦
    ((hc_cd2 i).of_le (by norm_num)).contDiffAt
  have hlicq_all : ∀ y ∈ feasibleSet c, HasLICQAt c y := by
    intro y _
    rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord : (∑ i : {i : Fin 1 // c i y = 0}, g i • gradient (c i.1) y) 1 = 0 := by
      rw [hg]; rfl
    rcases j with ⟨j, hj⟩
    fin_cases j
    have hsum : (∑ i : {i : Fin 1 // c i y = 0}, g i • gradient (c i.1) y) 1 = g ⟨0, hj⟩ := by
      rw [Finset.sum_eq_single ⟨0, hj⟩]
      · simp [hgrad_all y, e]
      · intro b _ hb
        rcases b with ⟨b, hb'⟩
        fin_cases b
        exact (hb rfl).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simpa [hsum] using hcoord
  have hcomp : ∀ i : Fin 1, complementarity (c i x₀) (lam₀ i) := by
    intro i; fin_cases i
    rw [complementarity_iff]
    refine ⟨by simp [c, x₀], Real.sqrt_nonneg 3, by simp [c, x₀]⟩
  have hdcs : IsDCSVelocity c f x₀ lam₀ (f x₀ + gradSum c x₀ lam₀) :=
    isDCSVelocity_iff.2 ⟨rfl, hcomp⟩
  have hinner_f : ⟪gradient (c 0) x₀, f x₀⟫_ℝ = -Real.sqrt 3 := by
    rw [hgrad]
    simp [e, EuclideanSpace.inner_single_left, f, x₀]
  have hnorm_sq : ‖gradient (c 0) x₀‖ ^ 2 = 1 := by
    rw [hgrad]
    simp [e]
  have hpds : IsPDSVelocity c f x₀ (f x₀ + gradSum c x₀ lam₀) := by
    have hx₀ : x₀ ∈ feasibleSet c := by
      rw [mem_feasibleSet_iff]
      intro i; fin_cases i; simp [c, x₀]
    have htang : ∀ i : Fin 1, c i x₀ = 0 →
        ⟪gradient (c i) x₀, f x₀ + gradSum c x₀ lam₀⟫_ℝ = 0 := by
      intro i _
      fin_cases i
      rw [gradSum_apply, Fin.sum_univ_one, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hinner_f, hnorm_sq]
      simp [lam₀]
    exact (isPDSVelocity_iff_exists_isDCSVelocity_of_tangent hx₀ hcd
      (hlicq_all x₀ hx₀) htang).2 ⟨lam₀, hdcs⟩
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨c, f, x₀, lam₀, hc_cd2, hf_cd2, hclosed, hconv, hlicq_all, hdcs, hpds, ?_, ?_, rfl, ?_⟩
  · rw [hinner_f, hnorm_sq, div_one]
    exact max_eq_left (by linarith)
  · rw [hinner_f, hnorm_sq, neg_neg, div_one]
    exact max_eq_right hsqrt_pos.le
  · rw [hinner_f, hnorm_sq, div_one, max_eq_left (by linarith)]
    exact hsqrt_pos.ne

end ErrataCounterexamples

end Papers.arxiv_2404_05367
