module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munther A. Dahleh, Thibaut Horel, M. Umar
   B. Niazi, "Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents",
   arXiv:2406.12648 (v1), https://arxiv.org/abs/2406.12648. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2406_12648.SingleStage

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Stage Contracts with Hidden Second-Stage Action

Analysis of truthful play when the principal observes only the first-stage action and commits to
an incentive schedule for the second stage without second-stage monitoring.

## Main declarations

- `Papers.arxiv_2406_12648.cumulUtilityReal_sub_bestResponse`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_iff_bregmanDiv`: Bregman divergence
  characterization `\eqref{eq:truthfulness}` of truthful play over positive types and incentives.
- `Papers.arxiv_2406_12648.counterexample_prop1_zero_mem`,
  `Papers.arxiv_2406_12648.counterexample_prop1_monotoneOn_discont`: counterexamples showing
  non-constant truthful schedules exist when `0 ∈ A` (both continuous non-monotone and
  discontinuous monotone step schedules).
- `Papers.arxiv_2406_12648.inducesTruthfulPlay_iff_const_of_zero_notMem`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_iff_const_of_monotoneOn`: repaired continuous-type
  impossibility theorems (when `0 ∉ A`, or when `c.u₂` is monotone and continuous on `A`).
- `Papers.arxiv_2406_12648.stepSchedule`, `Papers.arxiv_2406_12648.stepContract`,
  `Papers.arxiv_2406_12648.truthThresholdCond`,
  `Papers.arxiv_2406_12648.truthThresholdCond_iff_bregmanDiv`: step-function contracts and
  Fenchel–Young threshold inequalities `\eqref{eq:truth-d-1}` and `\eqref{eq:truth-d-2}`.
- `Papers.arxiv_2406_12648.inducesTruthfulPlay_stepContract_iff`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_stepContract_iff_of_eq_low`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_stepContract_iff_of_gt`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_stepContract_iff_of_lt`,
  `Papers.arxiv_2406_12648.inducesTruthfulPlay_stepContract_of_eq_low_of_gt`,
  `Papers.arxiv_2406_12648.not_inducesTruthfulPlay_stepContract_of_eq_low_of_lt`: two-sided and
  nonnegative-action characterizations of truthful step contracts, including the lower boundary.
- `Papers.arxiv_2406_12648.counterexample_prop2_neg_actions`,
  `Papers.arxiv_2406_12648.counterexample_prop2_boundary`,
  `Papers.arxiv_2406_12648.counterexample_prop2_boundary_lt`: counterexamples to the literal
  two-type step-contract characterization when negative actions are permitted or `φ'(t) = u₁ / θ_H`.
- `Papers.arxiv_2406_12648.truthThresholdCond_rhs_nonneg`,
  `Papers.arxiv_2406_12648.truthThresholdCond_rhs_pos_H`,
  `Papers.arxiv_2406_12648.truthThresholdCond_rhs_pos_L`,
  `Papers.arxiv_2406_12648.truthThresholdCond_rhs_strictMonoOn_H`,
  `Papers.arxiv_2406_12648.truthThresholdCond_rhs_strictAntiOn_L`: nonnegativity, positivity, and
  strict monotonicity/antitonicity of the threshold upper bounds.

## Source correspondence

- `main.tex` (`arXiv:2406.12648v1`, Section 3.1–3.2):
  `\label{eq:truthfulness}`, and Remark 3.

## Formalization Notes

- In Proposition `\label{prop:impossibility}`, when `0 ∈ A` (so the open set `A` contains negative
  actions and `(convexConj A φ).toReal` decreases on `(0, φ'(0))` and increases on `(φ'(0), ∞)`),
  non-constant schedules can induce truthful play: both continuous decreasing schedules
  (`counterexample_prop1_zero_mem`) and discontinuous monotone step schedules
  (`counterexample_prop1_monotoneOn_discont`). Requiring `0 ∉ A` or both monotonicity and
  continuity of `u₂` on `A` restores the impossibility equivalence.
- In Proposition `\label{prop:truth-d}`, two additional conditions are needed: (i) `A ⊆ [0, ∞)` so
  that `(convexConj A φ).toReal` is monotone on `U` (`counterexample_prop2_neg_actions` shows
  type `θ_L` can otherwise profit from a lower incentive `u_H < u_L`), and (ii) strict inequality
  `u₁ / θ_H < φ'(t)` (`counterexample_prop2_boundary` and `counterexample_prop2_boundary_lt` show
  that at `φ'(t) = u₁ / θ_H`, truthfulness holds unconditionally for `u_L > u_H` and fails
  unconditionally for `u_L < u_H` due to right-continuity of `u₂` at `t`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2406_12648

/-! ### Bregman characterization and continuous-type impossibility -/

/-- Excess cumulative utility of playing `a₁` over the myopic best response `a_θ(u₁)` expressed via
convex conjugate increments and the Bregman divergence `D_φ(a₁, a_θ(u₁))`. -/
theorem cumulUtilityReal_sub_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (c : TwoStageContract) {θ a₁ : ℝ}
    (hθ : θ ∈ Θ) (hu₁ : c.u₁ ∈ U) :
    cumulUtilityReal A φ c θ a₁ - cumulUtilityReal A φ c θ (bestResponse A φ θ c.u₁) =
      θ * ((convexConj A φ (c.u₂ a₁ / θ)).toReal -
        (convexConj A φ (c.u₂ (bestResponse A φ θ c.u₁) / θ)).toReal -
        bregmanDiv φ a₁ (bestResponse A φ θ c.u₁)) := by
  set a := bestResponse A φ θ c.u₁
  have ha : a ∈ A := h.bestResponse_mem_A hθ hu₁
  rw [cumulUtilityReal_def, cumulUtilityReal_def,
    bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha)]
  have hmul : c.u₁ = θ * deriv φ a := (h.mul_deriv_bestResponse hθ hu₁).symm
  rw [hmul]
  ring

/-- Bregman divergence characterization of truthful play when `Θ = (0, ∞)` and `U = (0, ∞)`:
`c` induces truthful play iff for all `a, aHat ∈ A`,
`φ⋆(u₂(aHat) * φ'(a) / u₁) - φ⋆(u₂(a) * φ'(a) / u₁) ≤ D_φ(aHat, a)`. -/
theorem inducesTruthfulPlay_iff_bregmanDiv {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (c : TwoStageContract)
    (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ)) (hu₂ : ∀ a ∈ A, c.u₂ a ∈ Set.Ioi (0 : ℝ)) :
    InducesTruthfulPlay A φ (Set.Ioi 0) c ↔
      ∀ a ∈ A, ∀ aHat ∈ A,
        (convexConj A φ (c.u₂ aHat * deriv φ a / c.u₁)).toReal -
          (convexConj A φ (c.u₂ a * deriv φ a / c.u₁)).toReal ≤ bregmanDiv φ aHat a := by
  rw [h.inducesTruthfulPlay_iff_real c hu₁ hu₂]
  have hu₁_pos : 0 < c.u₁ := hu₁
  have hu₁_ne : c.u₁ ≠ 0 := hu₁_pos.ne'
  constructor
  · intro htr a ha aHat haHat
    have hda_pos : 0 < deriv φ a := h.deriv_mem_U ha
    set θ := c.u₁ / deriv φ a
    have hθ : θ ∈ Set.Ioi (0 : ℝ) := div_pos hu₁_pos hda_pos
    have hbr : bestResponse A φ θ c.u₁ = a := by
      rw [bestResponse_def, show c.u₁ / θ = deriv φ a by simp only [θ]; field_simp]
      exact h.derivInv_deriv ha
    have hle := htr θ hθ aHat haHat
    have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := aHat)
    rw [hbr] at hle hsub
    have hmul_le : θ * ((convexConj A φ (c.u₂ aHat / θ)).toReal -
        (convexConj A φ (c.u₂ a / θ)).toReal - bregmanDiv φ aHat a) ≤ 0 := by linarith
    have hθ_pos : 0 < θ := hθ
    have hnonpos := nonpos_of_mul_nonpos_right hmul_le hθ_pos
    have hdiv : ∀ x : ℝ, c.u₂ x / θ = c.u₂ x * deriv φ a / c.u₁ := fun x ↦ by
      simp only [θ]
      field_simp
    rw [hdiv aHat, hdiv a] at hnonpos
    linarith
  · intro hbreg θ hθ aHat haHat
    have hθ_pos : 0 < θ := hθ
    set a := bestResponse A φ θ c.u₁
    have ha : a ∈ A := h.bestResponse_mem_A hθ hu₁
    have hda : deriv φ a = c.u₁ / θ := h.deriv_bestResponse hθ hu₁
    have hdiv : ∀ x : ℝ, c.u₂ x * deriv φ a / c.u₁ = c.u₂ x / θ := fun x ↦ by
      rw [hda]
      field_simp
    have hle := hbreg a ha aHat haHat
    rw [hdiv aHat, hdiv a] at hle
    have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := aHat)
    have hmul_le : θ * ((convexConj A φ (c.u₂ aHat / θ)).toReal -
        (convexConj A φ (c.u₂ a / θ)).toReal - bregmanDiv φ aHat a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (by linarith)
    linarith

private lemma exp_sub_one_sub_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

private lemma monotoneOn_exp_sub_one_sub :
    MonotoneOn (fun x : ℝ ↦ Real.exp x - 1 - x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hdiff : y - x + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp (y - x)
  have hexp_ge : 1 ≤ Real.exp (y - x) := Real.one_le_exp (sub_nonneg.2 hxy)
  have hmul : (1 : ℝ) * (y - x) ≤ Real.exp x * (Real.exp (y - x) - 1) :=
    mul_le_mul hx1 (by linarith) (sub_nonneg.2 hxy) (by positivity)
  have hexp_eq : Real.exp x * (Real.exp (y - x) - 1) = Real.exp y - Real.exp x := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  linarith

private lemma antitoneOn_exp_sub_one_sub :
    AntitoneOn (fun x : ℝ ↦ Real.exp x - 1 - x) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hy1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.2 hy
  have hdiff : x - y + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
  have hle1 : Real.exp (x - y) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hxy)
  have hmul : Real.exp y * (1 - Real.exp (x - y)) ≤ 1 * (y - x) :=
    mul_le_mul hy1 (by linarith) (sub_nonneg.2 hle1) zero_le_one
  have hexp_eq : Real.exp y * (1 - Real.exp (x - y)) = Real.exp y - Real.exp x := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  linarith

private lemma toReal_convexConj_exp (u : ℝ) (hu : 0 < u) :
    (convexConj Set.univ Real.exp u).toReal = u * (Real.log u - 1) := by
  have hcon := isContractSetting_exp.toReal_convexConj_deriv (Set.mem_univ (Real.log u))
  rw [Real.deriv_exp, Real.exp_log hu] at hcon
  rw [hcon]
  ring

/-- Counterexample showing that when `0 ∈ A`, a continuous, non-constant, decreasing second-stage
schedule can induce truthful play over `Θ = (0, ∞)` and `U = (0, ∞)`. -/
theorem counterexample_prop1_zero_mem :
    InducesTruthfulPlay Set.univ Real.exp (Set.Ioi 0)
      ⟨1, fun a ↦ Real.exp (-min (max a 1) 2)⟩ ∧
      ¬ ∃ k : ℝ, ∀ a ∈ (Set.univ : Set ℝ), Real.exp (-min (max a 1) 2) = k := by
  refine ⟨?_, ?_⟩
  · have hu₁ : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
    have hu₂ : ∀ a ∈ (Set.univ : Set ℝ), Real.exp (-min (max a 1) 2) ∈ Set.Ioi (0 : ℝ) :=
      fun a _ ↦ Real.exp_pos _
    rw [inducesTruthfulPlay_iff_bregmanDiv isContractSetting_exp _ hu₁ hu₂]
    intro a _ b _
    set u := min (max a 1) 2
    set v := min (max b 1) 2
    have hdiv_eq : ∀ t : ℝ,
        Real.exp (-t) * deriv Real.exp a / 1 = Real.exp (a - t) := fun t ↦ by
      rw [Real.deriv_exp, div_one, ← Real.exp_add]
      ring_nf
    rw [hdiv_eq v, hdiv_eq u]
    have hconj_eq : ∀ t : ℝ,
        (convexConj Set.univ Real.exp (Real.exp (a - t))).toReal =
          Real.exp a * ((a - t - 1) * Real.exp (-t)) := fun t ↦ by
      rw [toReal_convexConj_exp _ (Real.exp_pos _), Real.log_exp]
      have hexp : Real.exp (a - t) = Real.exp a * Real.exp (-t) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [hexp]
      ring
    rw [hconj_eq v, hconj_eq u]
    have hbreg : bregmanDiv Real.exp b a =
        Real.exp a * (Real.exp (b - a) - 1 - (b - a)) := by
      rw [bregmanDiv_eq_of_differentiableAt (Real.differentiableAt_exp), Real.deriv_exp]
      have hexp : Real.exp b = Real.exp a * Real.exp (b - a) := by
        rw [← Real.exp_add, add_sub_cancel]
      rw [hexp]
      ring
    rw [hbreg, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
    let haFn : ℝ → ℝ := fun t ↦ (a - t - 1) * Real.exp (-t)
    change haFn v - haFn u ≤ Real.exp (b - a) - 1 - (b - a)
    have h_diff : ∀ t : ℝ,
        haFn t - haFn a = Real.exp (-t) * (Real.exp (t - a) - 1 - (t - a)) := fun t ↦ by
      simp only [haFn, sub_self, zero_sub]
      have hexp : Real.exp (-t) * Real.exp (t - a) = Real.exp (-a) := by
        rw [← Real.exp_add]
        ring_nf
      linarith
    have hau : haFn a ≤ haFn u := by
      have hnonneg : 0 ≤ haFn u - haFn a := by
        rw [h_diff u]
        exact mul_nonneg (Real.exp_pos _).le (exp_sub_one_sub_nonneg (u - a))
      linarith
    have hv1 : 1 ≤ v := le_min (le_max_right b 1) (by norm_num)
    have hv_le : haFn v - haFn a ≤ Real.exp (v - a) - 1 - (v - a) := by
      rw [h_diff v]
      have hexp1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hnn := exp_sub_one_sub_nonneg (v - a)
      nlinarith
    rcases le_total b 1 with hb1 | hb1
    · have hv_eq : v = 1 := by
        dsimp [v]
        rw [max_eq_right hb1]
        norm_num
      rcases le_total a 1 with ha1 | ha1
      · have hu_eq : u = 1 := by
          dsimp [u]
          rw [max_eq_right ha1]
          norm_num
        rw [hv_eq, hu_eq, sub_self]
        exact exp_sub_one_sub_nonneg (b - a)
      · have hg := antitoneOn_exp_sub_one_sub (show b - a ≤ 0 by linarith)
          (show v - a ≤ 0 by rw [hv_eq]; linarith) (by rw [hv_eq]; linarith)
        linarith
    · rcases le_total b 2 with hb2 | hb2
      · have hv_eq : v = b := by
          dsimp [v]
          rw [max_eq_left hb1, min_eq_left hb2]
        rw [hv_eq] at hv_le ⊢
        linarith
      · have hv_eq : v = 2 := by
          dsimp [v]
          exact min_eq_right (le_trans hb2 (le_max_left b 1))
        rcases le_total 2 a with ha2 | ha2
        · have hu_eq : u = 2 := by
            dsimp [u]
            exact min_eq_right (le_trans ha2 (le_max_left a 1))
          rw [hv_eq, hu_eq, sub_self]
          exact exp_sub_one_sub_nonneg (b - a)
        · have hg := monotoneOn_exp_sub_one_sub
            (show 0 ≤ v - a by rw [hv_eq]; linarith)
            (show 0 ≤ b - a by linarith) (by rw [hv_eq]; linarith)
          linarith
  · rintro ⟨k, hk⟩
    have h1 := hk 1 (Set.mem_univ 1)
    have h2 := hk 2 (Set.mem_univ 2)
    have hmin1 : min (max (1 : ℝ) 1) 2 = 1 := by norm_num
    have hmin2 : min (max (2 : ℝ) 1) 2 = 2 := by norm_num
    rw [hmin1] at h1
    rw [hmin2] at h2
    have hexp : Real.exp (-1 : ℝ) = Real.exp (-2 : ℝ) := h1.trans h2.symm
    have heq := Real.exp_injective hexp
    norm_num at heq

/-- Counterexample showing that when `0 ∈ A`, monotonicity of `u₂` alone (without continuity) does
not force `u₂` to be constant under truthful play over `Θ = (0, ∞)` and `U = (0, ∞)`. -/
theorem counterexample_prop1_monotoneOn_discont :
    ∃ c : TwoStageContract,
      c.u₁ ∈ Set.Ioi (0 : ℝ) ∧
      (∀ a ∈ (Set.univ : Set ℝ), c.u₂ a ∈ Set.Ioi (0 : ℝ)) ∧
      MonotoneOn c.u₂ Set.univ ∧
      InducesTruthfulPlay Set.univ Real.exp (Set.Ioi 0) c ∧
      ¬ ∃ k : ℝ, ∀ a ∈ (Set.univ : Set ℝ), c.u₂ a = k := by
  let f : ℝ → ℝ := fun u ↦ u * (Real.log u - 1)
  have h1e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcont : ContinuousOn f (Set.Icc 1 (Real.exp 1)) := by
    refine ContinuousOn.mul continuousOn_id ((ContinuousOn.log continuousOn_id fun u hu ↦ ?_).sub
      continuousOn_const)
    exact (lt_of_lt_of_le zero_lt_one hu.1).ne'
  have hf1 : f 1 = -1 := by simp [f]
  have hfe : f (Real.exp 1) = 0 := by simp [f]
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp_inv : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp2
  have hmem_Icc : -2 * Real.exp (-1 : ℝ) ∈ Set.Icc (f 1) (f (Real.exp 1)) := by
    rw [hf1, hfe]
    exact ⟨by linarith, by linarith [Real.exp_pos (-1 : ℝ)]⟩
  obtain ⟨cPlus, hcPlus_mem, hcPlus_eq⟩ := intermediate_value_Icc h1e hcont hmem_Icc
  have hcPlus_gt : 1 < cPlus := by
    refine lt_of_le_of_ne hcPlus_mem.1 ?_
    rintro rfl
    rw [hf1] at hcPlus_eq
    linarith
  have hcMinus_lt : Real.exp (-1 : ℝ) < cPlus := by linarith
  let u₂ : ℝ → ℝ := fun a ↦ if a ≤ 0 then Real.exp (-1 : ℝ) else cPlus
  let c : TwoStageContract := ⟨1, u₂⟩
  have hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have hu₂ : ∀ a ∈ (Set.univ : Set ℝ), c.u₂ a ∈ Set.Ioi (0 : ℝ) := fun a _ ↦ by
    dsimp [c, u₂]
    split_ifs
    · exact Real.exp_pos _
    · exact zero_lt_one.trans hcPlus_gt
  have hf_u₂ : ∀ a : ℝ, f (u₂ a) = -2 * Real.exp (-1 : ℝ) := fun a ↦ by
    dsimp [u₂]
    split_ifs
    · simp [f]
      ring
    · exact hcPlus_eq
  refine ⟨c, hu₁, hu₂, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    dsimp [c, u₂]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact hcMinus_lt.le
    · exact absurd (hxy.trans hy) hx
    · exact le_rfl
  · rw [isContractSetting_exp.inducesTruthfulPlay_iff_real c hu₁ hu₂]
    intro θ hθ a₁ ha₁
    have hθ_pos : 0 < θ := hθ
    set aStar := bestResponse Set.univ Real.exp θ c.u₁
    have haStar_mem : aStar ∈ (Set.univ : Set ℝ) := Set.mem_univ aStar
    have hbr_max := isContractSetting_exp.bestResponse_isMaxOn hθ hu₁ ha₁
    simp only [Set.mem_ofPred_eq, agentUtility_def] at hbr_max
    have haStar_eq : aStar = -Real.log θ := by
      have hd := isContractSetting_exp.deriv_bestResponse hθ hu₁
      rw [Real.deriv_exp] at hd
      have hlog := congrArg Real.log hd
      rw [Real.log_exp, Real.log_div one_ne_zero hθ_pos.ne', Real.log_one, zero_sub] at hlog
      exact hlog
    have hutil_eq : ∀ x : ℝ,
        cumulUtilityReal Set.univ Real.exp c θ x =
          (c.u₁ * x - θ * Real.exp x) - 2 * Real.exp (-1 : ℝ) + u₂ x * (-Real.log θ) := by
      intro x
      have hux_pos : 0 < u₂ x / θ := div_pos (hu₂ x (Set.mem_univ x)) hθ_pos
      rw [cumulUtilityReal_def, toReal_convexConj_exp _ hux_pos]
      have hlog : Real.log (u₂ x / θ) = Real.log (u₂ x) - Real.log θ :=
        Real.log_div (hu₂ x (Set.mem_univ x)).ne' hθ_pos.ne'
      have hmul : θ * (u₂ x / θ * (Real.log (u₂ x) - Real.log θ - 1)) =
          f (u₂ x) + u₂ x * (-Real.log θ) := by
        simp only [f]
        field_simp
        ring
      rw [hlog, hmul, hf_u₂ x]
      ring
    rw [hutil_eq a₁, hutil_eq aStar]
    have hstep_le : u₂ a₁ * (-Real.log θ) ≤ u₂ aStar * (-Real.log θ) := by
      rcases le_or_gt aStar 0 with haStar_le | haStar_gt
      · have hlog_le : -Real.log θ ≤ 0 := haStar_eq ▸ haStar_le
        have hu_le : u₂ aStar ≤ u₂ a₁ := by
          dsimp [u₂]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact hcMinus_lt.le
          · exact absurd haStar_le h1
          · exact absurd haStar_le h1
        exact mul_le_mul_of_nonpos_right hu_le hlog_le
      · have hlog_gt : 0 < -Real.log θ := haStar_eq ▸ haStar_gt
        have hu_le : u₂ a₁ ≤ u₂ aStar := by
          dsimp [u₂]
          split_ifs with h1 h2 h2
          · exact absurd haStar_gt (not_lt.2 h2)
          · exact hcMinus_lt.le
          · exact absurd haStar_gt (not_lt.2 h2)
          · exact le_rfl
        exact mul_le_mul_of_nonneg_right hu_le hlog_gt.le
    linarith
  · rintro ⟨k, hk⟩
    have h0 := hk 0 (Set.mem_univ 0)
    have h1 := hk 1 (Set.mem_univ 1)
    dsimp [c, u₂] at h0 h1
    simp only [le_refl, ↓reduceIte, show ¬ ((1 : ℝ) ≤ 0) by norm_num] at h0 h1
    linarith

private lemma inducesTruthfulPlay_of_const {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (c : TwoStageContract)
    (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ)) (hu₂ : ∀ a ∈ A, c.u₂ a ∈ Set.Ioi (0 : ℝ))
    {k : ℝ} (hk : ∀ a ∈ A, c.u₂ a = k) :
    InducesTruthfulPlay A φ (Set.Ioi 0) c := by
  rw [inducesTruthfulPlay_iff_bregmanDiv h c hu₁ hu₂]
  intro a ha aHat haHat
  rw [hk aHat haHat, hk a ha, sub_self]
  exact bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi haHat ha

private lemma hasDerivAt_zero_of_bregmanDiv {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (c : TwoStageContract)
    (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ)) (hu₂ : ∀ x ∈ A, c.u₂ x ∈ Set.Ioi (0 : ℝ))
    (hbreg : ∀ a ∈ A, ∀ aHat ∈ A,
      (convexConj A φ (c.u₂ aHat * deriv φ a / c.u₁)).toReal -
        (convexConj A φ (c.u₂ a * deriv φ a / c.u₁)).toReal ≤ bregmanDiv φ aHat a)
    {a : ℝ} (ha : a ∈ A) (hcont : ContinuousAt c.u₂ a)
    (haStar_ne : derivInv A φ (c.u₂ a * deriv φ a / c.u₁) ≠ 0) :
    HasDerivAt c.u₂ 0 a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hu₁_pos : 0 < c.u₁ := hu₁
  let α : ℝ → ℝ := fun x ↦ deriv φ x / c.u₁
  have hα_pos : ∀ x ∈ A, 0 < α x := fun x hx ↦ div_pos (h.deriv_mem_U hx) hu₁_pos
  have hα_cont : ContinuousAt α a :=
    (h.continuousOn_deriv.continuousAt (h.isOpen_A.mem_nhds ha)).div_const c.u₁
  have hmemU : ∀ x ∈ A, ∀ y ∈ A, c.u₂ x * α y ∈ Set.Ioi (0 : ℝ) :=
    fun x hx y hy ↦ mul_pos (hu₂ x hx) (hα_pos y hy)
  set L := derivInv A φ (c.u₂ a * α a) * α a
  have haStar_ne' : derivInv A φ (c.u₂ a * α a) ≠ 0 := by
    simpa [α, mul_div_assoc] using haStar_ne
  have hL_ne : L ≠ 0 := mul_ne_zero haStar_ne' (hα_pos a ha).ne'
  let g : ℝ → ℝ := fun x ↦ derivInv A φ (c.u₂ x * α x) * α x
  have hg_cont : ContinuousAt g a := by
    have hinv_cont : ContinuousAt (derivInv A φ) (c.u₂ a * α a) :=
      h.continuousOn_derivInv.continuousAt (isOpen_Ioi.mem_nhds (hmemU a ha a ha))
    have hmul_cont : ContinuousAt (fun x ↦ c.u₂ x * α x) a := hcont.mul hα_cont
    exact (hinv_cont.tendsto.comp hmul_cont.tendsto).mul hα_cont
  have h_upper_mul : ∀ x ∈ A, L * (c.u₂ x - c.u₂ a) ≤ bregmanDiv φ x a := by
    intro x hx
    have hmul := h.mul_sub_le_toReal_convexConj_sub (hmemU a ha a ha) (hmemU x hx a ha)
    have hsub : c.u₂ x * α a - c.u₂ a * α a = α a * (c.u₂ x - c.u₂ a) := by ring
    have hb := hbreg a ha x hx
    dsimp only [α] at hb hmul hsub L
    rw [mul_div_assoc, mul_div_assoc] at hb
    nlinarith
  have h_lower_mul : ∀ x ∈ A, g x * (c.u₂ a - c.u₂ x) ≤ bregmanDiv φ a x := by
    intro x hx
    have hmul := h.mul_sub_le_toReal_convexConj_sub (hmemU x hx x hx) (hmemU a ha x hx)
    have hsub : c.u₂ a * α x - c.u₂ x * α x = α x * (c.u₂ a - c.u₂ x) := by ring
    have hb := hbreg x hx a ha
    dsimp only [α] at hb hmul hsub g
    rw [mul_div_assoc, mul_div_assoc] at hb
    nlinarith
  have hevA : ∀ᶠ x in 𝓝[≠] a, x ∈ A := nhdsWithin_le_nhds (h.isOpen_A.mem_nhds ha)
  have hbound : ∀ᶠ x in 𝓝[≠] a,
      (|L| / 2) * |slope c.u₂ a x| ≤
        max |bregmanDiv φ x a / (x - a)| |bregmanDiv φ a x / (x - a)| := by
    have hev_g : ∀ᶠ x in 𝓝[≠] a, |g x - L| ≤ |L| / 2 :=
      nhdsWithin_le_nhds
        (hg_cont.eventually (Metric.closedBall_mem_nhds L (half_pos (abs_pos.2 hL_ne))))
    filter_upwards [hevA, hev_g, self_mem_nhdsWithin] with x hx hxg hx_ne
    have hbx : 0 ≤ bregmanDiv φ x a :=
      bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi hx ha
    have hba : 0 ≤ bregmanDiv φ a x :=
      bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha hx
    have hux := h_upper_mul x hx
    have hlx := h_lower_mul x hx
    have habs_diff :
        (|L| / 2) * |c.u₂ x - c.u₂ a| ≤ max (bregmanDiv φ x a) (bregmanDiv φ a x) := by
      rcases lt_or_gt_of_ne hL_ne with hL_neg | hL_pos
      · have hL_abs : |L| = -L := abs_of_neg hL_neg
        have hg_lt : g x ≤ L / 2 := by linarith [(abs_le.1 hxg).2]
        rw [hL_abs]
        rcases le_total 0 (c.u₂ x - c.u₂ a) with hd_nn | hd_np
        · rw [abs_of_nonneg hd_nn]
          have h1 : (-L / 2) * (c.u₂ x - c.u₂ a) ≤ -g x * (c.u₂ x - c.u₂ a) :=
            mul_le_mul_of_nonneg_right (by linarith) hd_nn
          have h2 : -g x * (c.u₂ x - c.u₂ a) = g x * (c.u₂ a - c.u₂ x) := by ring
          exact (h1.trans_eq h2).trans (hlx.trans (le_max_right _ _))
        · rw [abs_of_nonpos hd_np]
          have h1 : (-L / 2) * -(c.u₂ x - c.u₂ a) ≤ -L * -(c.u₂ x - c.u₂ a) :=
            mul_le_mul_of_nonneg_right (by linarith) (neg_nonneg.2 hd_np)
          have h2 : -L * -(c.u₂ x - c.u₂ a) = L * (c.u₂ x - c.u₂ a) := by ring
          exact (h1.trans_eq h2).trans (hux.trans (le_max_left _ _))
      · have hL_abs : |L| = L := abs_of_pos hL_pos
        have hg_gt : L / 2 ≤ g x := by linarith [(abs_le.1 hxg).1]
        rw [hL_abs]
        rcases le_total 0 (c.u₂ x - c.u₂ a) with hd_nn | hd_np
        · rw [abs_of_nonneg hd_nn]
          have h1 : (L / 2) * (c.u₂ x - c.u₂ a) ≤ L * (c.u₂ x - c.u₂ a) :=
            mul_le_mul_of_nonneg_right (by linarith) hd_nn
          exact h1.trans (hux.trans (le_max_left _ _))
        · rw [abs_of_nonpos hd_np]
          have h1 : (L / 2) * -(c.u₂ x - c.u₂ a) ≤ g x * -(c.u₂ x - c.u₂ a) :=
            mul_le_mul_of_nonneg_right (by linarith) (neg_nonneg.2 hd_np)
          have h2 : g x * -(c.u₂ x - c.u₂ a) = g x * (c.u₂ a - c.u₂ x) := by ring
          exact (h1.trans_eq h2).trans (hlx.trans (le_max_right _ _))
    have hxa_pos : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hx_ne)
    rw [slope_def_field, abs_div]
    have hdiv_le : ((|L| / 2) * |c.u₂ x - c.u₂ a|) / |x - a| ≤
        max |bregmanDiv φ x a / (x - a)| |bregmanDiv φ a x / (x - a)| := by
      rw [abs_div, abs_div]
      rcases le_max_iff.1 habs_diff with hbx_le | hba_le
      · refine le_max_of_le_left ((div_le_div_of_nonneg_right hbx_le hxa_pos.le).trans ?_)
        exact div_le_div_of_nonneg_right (le_abs_self _) hxa_pos.le
      · refine le_max_of_le_right ((div_le_div_of_nonneg_right hba_le hxa_pos.le).trans ?_)
        exact div_le_div_of_nonneg_right (le_abs_self _) hxa_pos.le
    calc
      (|L| / 2) * (|c.u₂ x - c.u₂ a| / |x - a|)
          = ((|L| / 2) * |c.u₂ x - c.u₂ a|) / |x - a| := by ring
      _ ≤ max |bregmanDiv φ x a / (x - a)| |bregmanDiv φ a x / (x - a)| := hdiv_le
  have hlim_rhs : Tendsto
      (fun x ↦ max |bregmanDiv φ x a / (x - a)| |bregmanDiv φ a x / (x - a)|)
      (𝓝[≠] a) (𝓝 0) := by
    have h1 := (h.tendsto_bregmanDiv_div_sub_zero ha).abs
    have h2 := (h.tendsto_bregmanDiv_symm_div_sub_zero ha).abs
    simpa using h1.max h2
  have hlim_prod : Tendsto (fun x ↦ (|L| / 2) * |slope c.u₂ a x|) (𝓝[≠] a) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (abs_nonneg _))
      hbound hlim_rhs
  have hlim_abs : Tendsto (fun x ↦ |slope c.u₂ a x|) (𝓝[≠] a) (𝓝 0) := by
    have hdiv := hlim_prod.const_mul (2 / |L|)
    have heq : (fun x ↦ (2 / |L|) * ((|L| / 2) * |slope c.u₂ a x|)) =
        fun x ↦ |slope c.u₂ a x| := by
      ext x
      field_simp [hL_ne]
    rw [heq, mul_zero] at hdiv
    exact hdiv
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hlim_abs

private lemma bregmanDiv_tendsto_left {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ bregmanDiv φ x a) (𝓝 a) (𝓝 0) := by
  have heq : (fun x ↦ bregmanDiv φ x a) = fun x ↦ φ x - φ a - deriv φ a * (x - a) := by
    ext x
    exact bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha) x
  rw [heq]
  have hcont : ContinuousAt φ a := (h.differentiableAt_phi ha).continuousAt
  have hlim : Tendsto (fun x ↦ φ x - φ a - deriv φ a * (x - a)) (𝓝 a)
      (𝓝 (φ a - φ a - deriv φ a * (a - a))) :=
    (hcont.tendsto.sub_const _).sub ((tendsto_id.sub_const a).const_mul _)
  simpa using hlim

private lemma bregmanDiv_tendsto_right {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {a : ℝ} (ha : a ∈ A) :
    Tendsto (fun x ↦ bregmanDiv φ a x) (𝓝 a) (𝓝 0) := by
  have heq : (fun x ↦ bregmanDiv φ a x) =ᶠ[𝓝 a]
      fun x ↦ φ a - φ x - deriv φ x * (a - x) := by
    filter_upwards [h.isOpen_A.mem_nhds ha] with x hx
    exact bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hx) a
  rw [tendsto_congr' heq]
  have hcont_φ : ContinuousAt φ a := (h.differentiableAt_phi ha).continuousAt
  have hcont_d : ContinuousAt (deriv φ) a :=
    h.continuousOn_deriv.continuousAt (h.isOpen_A.mem_nhds ha)
  have hlim : Tendsto (fun x ↦ φ a - φ x - deriv φ x * (a - x)) (𝓝 a)
      (𝓝 (φ a - φ a - deriv φ a * (a - a))) :=
    (tendsto_const_nhds.sub hcont_φ.tendsto).sub
      (hcont_d.tendsto.mul (tendsto_const_nhds.sub tendsto_id))
  simpa using hlim

private lemma continuousAt_of_bregmanDiv_of_zero_notMem {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (h0 : (0 : ℝ) ∉ A)
    (c : TwoStageContract) (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ))
    (hu₂ : ∀ x ∈ A, c.u₂ x ∈ Set.Ioi (0 : ℝ))
    (hbreg : ∀ a ∈ A, ∀ aHat ∈ A,
      (convexConj A φ (c.u₂ aHat * deriv φ a / c.u₁)).toReal -
        (convexConj A φ (c.u₂ a * deriv φ a / c.u₁)).toReal ≤ bregmanDiv φ aHat a)
    {a : ℝ} (ha : a ∈ A) :
    ContinuousAt c.u₂ a := by
  let f : ℝ → ℝ := fun u ↦ (convexConj A φ u).toReal
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have heq : Set.EqOn f (fun u ↦ u * derivInv A φ u - φ (derivInv A φ u)) (Set.Ioi 0) :=
      fun u hu ↦ h.toReal_convexConj_eq hu
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_id.mul h.continuousOn_derivInv).sub
      (h.diff_phi.continuousOn.comp h.continuousOn_derivInv fun _ hu ↦ h.derivInv_mem_A hu)
  have hsign : (∀ x ∈ A, 0 < x) ∨ (∀ x ∈ A, x < 0) := by
    by_contra! hnot
    obtain ⟨⟨x, hx, hx_le⟩, ⟨y, hy, hy_ge⟩⟩ := hnot
    have hx_lt : x < 0 := lt_of_le_of_ne hx_le (fun hxz ↦ h0 (hxz ▸ hx))
    have hy_gt : 0 < y := lt_of_le_of_ne hy_ge (fun hyz ↦ h0 (hyz.symm ▸ hy))
    set t := (-x) / (y - x)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    have hcomb : (1 - t) • x + t • y = 0 := by
      simp only [smul_eq_mul, t]
      field_simp [show y - x ≠ 0 by linarith]
      ring
    have hmem0 : (0 : ℝ) ∈ A := hcomb ▸ h.convex_A hx hy ht1 ht0 (by ring)
    exact h0 hmem0
  have hu₁_pos : 0 < c.u₁ := hu₁
  let α : ℝ → ℝ := fun x ↦ deriv φ x / c.u₁
  have hα_pos : ∀ x ∈ A, 0 < α x := fun x hx ↦ div_pos (h.deriv_mem_U hx) hu₁_pos
  have hα_cont : ContinuousAt α a :=
    (h.continuousOn_deriv.continuousAt (h.isOpen_A.mem_nhds ha)).div_const c.u₁
  rw [Metric.continuousAt_iff]
  intro ε hε
  set ε' := min ε (c.u₂ a / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos (hu₂ a ha))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hu_minus_pos : 0 < c.u₂ a - ε' := by linarith [min_le_right ε (c.u₂ a / 2), hu₂ a ha]
  have hu_plus_pos : 0 < c.u₂ a + ε' := by linarith [hu₂ a ha]
  have hlimL := bregmanDiv_tendsto_left h ha
  have hlimR := bregmanDiv_tendsto_right h ha
  rcases hsign with hpos | hneg
  · have hf_mono : StrictMonoOn f (Set.Ioi 0) := by
      intro u₁' hu₁' u₂' hu₂' hlt
      have hsub := h.toReal_convexConj_sub_eq_bregmanDiv hu₁' hu₂'
      have hinv_pos : 0 < derivInv A φ u₁' := hpos _ (h.derivInv_mem_A hu₁')
      have hb_nn : 0 ≤ bregmanDiv φ (derivInv A φ u₁') (derivInv A φ u₂') :=
        bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi
          (h.derivInv_mem_A hu₁') (h.derivInv_mem_A hu₂')
      have hmul : 0 < derivInv A φ u₁' * (u₂' - u₁') := mul_pos hinv_pos (sub_pos.2 hlt)
      change f u₁' < f u₂'
      linarith
    set δ₁ := f ((c.u₂ a + ε') * α a) - f (c.u₂ a * α a)
    have hδ₁_pos : 0 < δ₁ := sub_pos.2 (hf_mono (mul_pos (hu₂ a ha) (hα_pos a ha))
      (mul_pos hu_plus_pos (hα_pos a ha)) (mul_lt_mul_of_pos_right (by linarith) (hα_pos a ha)))
    set δ₂ := f (c.u₂ a * α a) - f ((c.u₂ a - ε') * α a)
    have hδ₂_pos : 0 < δ₂ := sub_pos.2 (hf_mono (mul_pos hu_minus_pos (hα_pos a ha))
      (mul_pos (hu₂ a ha) (hα_pos a ha)) (mul_lt_mul_of_pos_right (by linarith) (hα_pos a ha)))
    have hcont_f1 : ContinuousAt (fun x ↦ f (c.u₂ a * α x)) a :=
      (hf_cont.continuousAt (isOpen_Ioi.mem_nhds (mul_pos (hu₂ a ha) (hα_pos a ha)))).tendsto.comp
        (hα_cont.const_mul (c.u₂ a)).tendsto
    have hcont_f2 : ContinuousAt (fun x ↦ f ((c.u₂ a - ε') * α x)) a :=
      (hf_cont.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hu_minus_pos (hα_pos a ha)))).tendsto.comp
        (hα_cont.const_mul (c.u₂ a - ε')).tendsto
    have hev : ∀ᶠ x in 𝓝 a, x ∈ A ∧ bregmanDiv φ x a < δ₁ ∧ bregmanDiv φ a x < δ₂ / 2 ∧
        δ₂ / 2 < f (c.u₂ a * α x) - f ((c.u₂ a - ε') * α x) := by
      refine Filter.Eventually.and (h.isOpen_A.mem_nhds ha)
        (Filter.Eventually.and (hlimL.eventually (Iio_mem_nhds hδ₁_pos))
          (Filter.Eventually.and (hlimR.eventually (Iio_mem_nhds (half_pos hδ₂_pos)))
            ((hcont_f1.sub hcont_f2).eventually (Ioi_mem_nhds (half_lt_self hδ₂_pos)))))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ_pos, fun {x} hdist ↦ ?_⟩
    obtain ⟨hx, hbx, hba, hfdiff⟩ := hball hdist
    have h1 := hbreg a ha x hx
    rw [mul_div_assoc, mul_div_assoc] at h1
    have hlt1 : f (c.u₂ x * α a) < f ((c.u₂ a + ε') * α a) := by
      change f (c.u₂ x * α a) - f (c.u₂ a * α a) ≤ bregmanDiv φ x a at h1
      linarith
    have hx_lt : c.u₂ x < c.u₂ a + ε' := by
      have hmul := (hf_mono.lt_iff_lt (mul_pos (hu₂ x hx) (hα_pos a ha))
        (mul_pos hu_plus_pos (hα_pos a ha))).1 hlt1
      exact lt_of_mul_lt_mul_right hmul (hα_pos a ha).le
    have h2 := hbreg x hx a ha
    rw [mul_div_assoc, mul_div_assoc] at h2
    have hlt2 : f ((c.u₂ a - ε') * α x) < f (c.u₂ x * α x) := by
      change f (c.u₂ a * α x) - f (c.u₂ x * α x) ≤ bregmanDiv φ a x at h2
      linarith
    have hx_gt : c.u₂ a - ε' < c.u₂ x := by
      have hmul := (hf_mono.lt_iff_lt (mul_pos hu_minus_pos (hα_pos x hx))
        (mul_pos (hu₂ x hx) (hα_pos x hx))).1 hlt2
      exact lt_of_mul_lt_mul_right hmul (hα_pos x hx).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
      intro u₁' hu₁' u₂' hu₂' hlt
      have hsub := h.toReal_convexConj_sub_eq_bregmanDiv hu₂' hu₁'
      have hinv_neg : derivInv A φ u₂' < 0 := hneg _ (h.derivInv_mem_A hu₂')
      have hb_nn : 0 ≤ bregmanDiv φ (derivInv A φ u₂') (derivInv A φ u₁') :=
        bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi
          (h.derivInv_mem_A hu₂') (h.derivInv_mem_A hu₁')
      have hmul : 0 < derivInv A φ u₂' * (u₁' - u₂') :=
        mul_pos_of_neg_of_neg hinv_neg (sub_neg.2 hlt)
      change f u₂' < f u₁'
      linarith
    set δ₁ := f ((c.u₂ a - ε') * α a) - f (c.u₂ a * α a)
    have hδ₁_pos : 0 < δ₁ := sub_pos.2 (hf_anti (mul_pos hu_minus_pos (hα_pos a ha))
      (mul_pos (hu₂ a ha) (hα_pos a ha)) (mul_lt_mul_of_pos_right (by linarith) (hα_pos a ha)))
    set δ₂ := f (c.u₂ a * α a) - f ((c.u₂ a + ε') * α a)
    have hδ₂_pos : 0 < δ₂ := sub_pos.2 (hf_anti (mul_pos (hu₂ a ha) (hα_pos a ha))
      (mul_pos hu_plus_pos (hα_pos a ha)) (mul_lt_mul_of_pos_right (by linarith) (hα_pos a ha)))
    have hcont_f1 : ContinuousAt (fun x ↦ f (c.u₂ a * α x)) a :=
      (hf_cont.continuousAt (isOpen_Ioi.mem_nhds (mul_pos (hu₂ a ha) (hα_pos a ha)))).tendsto.comp
        (hα_cont.const_mul (c.u₂ a)).tendsto
    have hcont_f2 : ContinuousAt (fun x ↦ f ((c.u₂ a + ε') * α x)) a :=
      (hf_cont.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hu_plus_pos (hα_pos a ha)))).tendsto.comp
        (hα_cont.const_mul (c.u₂ a + ε')).tendsto
    have hev : ∀ᶠ x in 𝓝 a, x ∈ A ∧ bregmanDiv φ x a < δ₁ ∧ bregmanDiv φ a x < δ₂ / 2 ∧
        δ₂ / 2 < f (c.u₂ a * α x) - f ((c.u₂ a + ε') * α x) := by
      refine Filter.Eventually.and (h.isOpen_A.mem_nhds ha)
        (Filter.Eventually.and (hlimL.eventually (Iio_mem_nhds hδ₁_pos))
          (Filter.Eventually.and (hlimR.eventually (Iio_mem_nhds (half_pos hδ₂_pos)))
            ((hcont_f1.sub hcont_f2).eventually (Ioi_mem_nhds (half_lt_self hδ₂_pos)))))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ_pos, fun {x} hdist ↦ ?_⟩
    obtain ⟨hx, hbx, hba, hfdiff⟩ := hball hdist
    have h1 := hbreg a ha x hx
    rw [mul_div_assoc, mul_div_assoc] at h1
    have hlt1 : f (c.u₂ x * α a) < f ((c.u₂ a - ε') * α a) := by
      change f (c.u₂ x * α a) - f (c.u₂ a * α a) ≤ bregmanDiv φ x a at h1
      linarith
    have hx_gt : c.u₂ a - ε' < c.u₂ x := by
      have hmul := (hf_anti.lt_iff_gt (mul_pos (hu₂ x hx) (hα_pos a ha))
        (mul_pos hu_minus_pos (hα_pos a ha))).1 hlt1
      exact lt_of_mul_lt_mul_right hmul (hα_pos a ha).le
    have h2 := hbreg x hx a ha
    rw [mul_div_assoc, mul_div_assoc] at h2
    have hlt2 : f ((c.u₂ a + ε') * α x) < f (c.u₂ x * α x) := by
      change f (c.u₂ a * α x) - f (c.u₂ x * α x) ≤ bregmanDiv φ a x at h2
      linarith
    have hx_lt : c.u₂ x < c.u₂ a + ε' := by
      have hmul := (hf_anti.lt_iff_gt (mul_pos hu_plus_pos (hα_pos x hx))
        (mul_pos (hu₂ x hx) (hα_pos x hx))).1 hlt2
      exact lt_of_mul_lt_mul_right hmul (hα_pos x hx).le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

private lemma eq_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hcont : ContinuousOn f (Set.Icc x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f 0 z) :
    f x = f y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv
    have hne : y - x ≠ 0 := (sub_pos.2 hlt).ne'
    have hsub : f y - f x = 0 := (div_eq_zero_iff.1 hslope.symm).resolve_right hne
    linarith

/-- Repaired continuous-type impossibility theorem when `0 ∉ A`: over `Θ = (0, ∞)` and
`U = (0, ∞)`, a second-stage schedule `u₂ : A → U` induces truthful play iff it is constant. -/
theorem inducesTruthfulPlay_iff_const_of_zero_notMem {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (h0 : (0 : ℝ) ∉ A)
    (c : TwoStageContract) (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ))
    (hu₂ : ∀ a ∈ A, c.u₂ a ∈ Set.Ioi (0 : ℝ)) :
    InducesTruthfulPlay A φ (Set.Ioi 0) c ↔ ∃ k : ℝ, ∀ a ∈ A, c.u₂ a = k := by
  refine ⟨fun htr ↦ ?_, fun ⟨k, hk⟩ ↦ inducesTruthfulPlay_of_const h c hu₁ hu₂ hk⟩
  have hbreg := (inducesTruthfulPlay_iff_bregmanDiv h c hu₁ hu₂).1 htr
  obtain ⟨a₀, ha₀⟩ := h.nonempty_A
  refine ⟨c.u₂ a₀, fun a ha ↦ ?_⟩
  have hderiv : ∀ z ∈ A, HasDerivAt c.u₂ 0 z := fun z hz ↦ by
    have hcont_z := continuousAt_of_bregmanDiv_of_zero_notMem h h0 c hu₁ hu₂ hbreg hz
    have hinv_mem : derivInv A φ (c.u₂ z * deriv φ z / c.u₁) ∈ A :=
      h.derivInv_mem_A (div_pos (mul_pos (hu₂ z hz) (h.deriv_mem_U hz)) hu₁)
    exact hasDerivAt_zero_of_bregmanDiv h c hu₁ hu₂ hbreg hz hcont_z
      (fun hne ↦ h0 (hne ▸ hinv_mem))
  rcases le_total a₀ a with hle | hle
  · have hIcc : Set.Icc a₀ a ⊆ A := h.ordConnected_A.out ha₀ ha
    exact (eq_on_Icc_of_hasDerivAt_zero hle
      (fun z hz ↦ (hderiv z (hIcc hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hderiv z (hIcc (Set.Ioo_subset_Icc_self hz)))).symm
  · have hIcc : Set.Icc a a₀ ⊆ A := h.ordConnected_A.out ha ha₀
    exact eq_on_Icc_of_hasDerivAt_zero hle
      (fun z hz ↦ (hderiv z (hIcc hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hderiv z (hIcc (Set.Ioo_subset_Icc_self hz)))

/-- Repaired continuous-type impossibility theorem allowing `0 ∈ A`: when `u₂` is monotone and
continuous on `A`, it induces truthful play over `Θ = (0, ∞)` and `U = (0, ∞)` iff it is
constant on `A`. -/
theorem inducesTruthfulPlay_iff_const_of_monotoneOn {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ)
    (c : TwoStageContract) (hu₁ : c.u₁ ∈ Set.Ioi (0 : ℝ))
    (hu₂ : ∀ a ∈ A, c.u₂ a ∈ Set.Ioi (0 : ℝ))
    (hmono : MonotoneOn c.u₂ A) (hcont : ContinuousOn c.u₂ A) :
    InducesTruthfulPlay A φ (Set.Ioi 0) c ↔ ∃ k : ℝ, ∀ a ∈ A, c.u₂ a = k := by
  refine ⟨fun htr ↦ ?_, fun ⟨k, hk⟩ ↦ inducesTruthfulPlay_of_const h c hu₁ hu₂ hk⟩
  have hbreg := (inducesTruthfulPlay_iff_bregmanDiv h c hu₁ hu₂).1 htr
  let aStar : ℝ → ℝ := fun z ↦ derivInv A φ (c.u₂ z * deriv φ z / c.u₁)
  have haStar_mono : StrictMonoOn aStar A := by
    intro x hx y hy hxy
    have hux : 0 < c.u₂ x := hu₂ x hx
    have hdx : 0 < deriv φ x := h.deriv_mem_U hx
    have hdx_lt : deriv φ x < deriv φ y := h.strictMonoOn_deriv hx hy hxy
    have hux_le : c.u₂ x ≤ c.u₂ y := hmono hx hy hxy.le
    have hmul_lt : c.u₂ x * deriv φ x / c.u₁ < c.u₂ y * deriv φ y / c.u₁ := by
      have h1 : c.u₂ x * deriv φ x < c.u₂ x * deriv φ y := mul_lt_mul_of_pos_left hdx_lt hux
      have h2 : c.u₂ x * deriv φ y ≤ c.u₂ y * deriv φ y :=
        mul_le_mul_of_nonneg_right hux_le (h.deriv_mem_U hy).le
      exact div_lt_div_of_pos_right (lt_of_lt_of_le h1 h2) hu₁
    exact h.strictMonoOn_derivInv
      (div_pos (mul_pos hux hdx) hu₁)
      (div_pos (mul_pos (hu₂ y hy) (h.deriv_mem_U hy)) hu₁) hmul_lt
  have hderiv_of_ne : ∀ z ∈ A, aStar z ≠ 0 → HasDerivAt c.u₂ 0 z := fun z hz hne ↦
    hasDerivAt_zero_of_bregmanDiv h c hu₁ hu₂ hbreg hz
      (hcont.continuousAt (h.isOpen_A.mem_nhds hz)) hne
  have heq_of_le : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → c.u₂ x = c.u₂ y := by
    intro x hx y hy hxy
    have hIcc : Set.Icc x y ⊆ A := h.ordConnected_A.out hx hy
    by_cases hex : ∃ z₀ ∈ Set.Ioo x y, aStar z₀ = 0
    · obtain ⟨z₀, hz₀, hz₀_eq⟩ := hex
      have hz₀A : z₀ ∈ A := hIcc (Set.Ioo_subset_Icc_self hz₀)
      have h1 := eq_on_Icc_of_hasDerivAt_zero hz₀.1.le
        (hcont.mono ((Set.Icc_subset_Icc_right hz₀.2.le).trans hIcc))
        (fun z hz ↦ hderiv_of_ne z (hIcc ⟨hz.1.le, hz.2.le.trans hz₀.2.le⟩)
          (haStar_mono (hIcc ⟨hz.1.le, hz.2.le.trans hz₀.2.le⟩) hz₀A hz.2 |>.trans_eq hz₀_eq).ne)
      have h2 := eq_on_Icc_of_hasDerivAt_zero hz₀.2.le
        (hcont.mono ((Set.Icc_subset_Icc_left hz₀.1.le).trans hIcc))
        (fun z hz ↦ hderiv_of_ne z (hIcc ⟨hz₀.1.le.trans hz.1.le, hz.2.le⟩)
          ((hz₀_eq.symm.trans_lt
            (haStar_mono hz₀A (hIcc ⟨hz₀.1.le.trans hz.1.le, hz.2.le⟩) hz.1)).ne'))
      exact h1.trans h2
    · push Not at hex
      exact eq_on_Icc_of_hasDerivAt_zero hxy (hcont.mono hIcc)
        (fun z hz ↦ hderiv_of_ne z (hIcc (Set.Ioo_subset_Icc_self hz)) (hex z hz))
  obtain ⟨a₀, ha₀⟩ := h.nonempty_A
  refine ⟨c.u₂ a₀, fun a ha ↦ ?_⟩
  rcases le_total a₀ a with hle | hle
  · exact (heq_of_le a₀ ha₀ a ha hle).symm
  · exact heq_of_le a ha a₀ ha₀ hle

/-! ### Two-type step contracts and threshold characterizations -/

/-- Step-function second-stage incentive schedule paying `u_L` when `t ≤ a₁` and `u_H` when
`a₁ < t`. -/
def stepSchedule (t u_L u_H a₁ : ℝ) : ℝ :=
  if t ≤ a₁ then u_L else u_H

theorem stepSchedule_def (t u_L u_H a₁ : ℝ) :
    stepSchedule t u_L u_H a₁ = if t ≤ a₁ then u_L else u_H :=
  rfl

@[simp]
theorem stepSchedule_of_le {t u_L u_H a₁ : ℝ} (h : t ≤ a₁) :
    stepSchedule t u_L u_H a₁ = u_L := by
  dsimp only [stepSchedule]
  split_ifs
  rfl

@[simp]
theorem stepSchedule_of_lt {t u_L u_H a₁ : ℝ} (h : a₁ < t) :
    stepSchedule t u_L u_H a₁ = u_H := by
  dsimp only [stepSchedule]
  split_ifs
  · linarith
  · rfl

private lemma stepSchedule_mem_U {U : Set ℝ} {t u_L u_H : ℝ}
    (huL : u_L ∈ U) (huH : u_H ∈ U) (a₁ : ℝ) :
    stepSchedule t u_L u_H a₁ ∈ U := by
  dsimp only [stepSchedule]
  split_ifs
  · exact huL
  · exact huH

/-- Two-stage contract pairing first-stage payment `u₁` with the step-function second-stage
schedule `stepSchedule t u_L u_H`. -/
def stepContract (u₁ t u_L u_H : ℝ) : TwoStageContract :=
  ⟨u₁, stepSchedule t u_L u_H⟩

theorem stepContract_def (u₁ t u_L u_H : ℝ) :
    stepContract u₁ t u_L u_H = ⟨u₁, stepSchedule t u_L u_H⟩ :=
  rfl

@[simp]
theorem stepContract_u₁ (u₁ t u_L u_H : ℝ) :
    (stepContract u₁ t u_L u_H).u₁ = u₁ :=
  rfl

@[simp]
theorem stepContract_u₂ (u₁ t u_L u_H : ℝ) :
    (stepContract u₁ t u_L u_H).u₂ = stepSchedule t u_L u_H :=
  rfl

/-- Fenchel–Young threshold inequality controlling whether type `θ` prefers its truthful
first-stage action (receiving `uBase`) over deviating across the threshold `t` (receiving
`uGain`). -/
def truthThresholdCond (A : Set ℝ) (φ : ℝ → ℝ) (θ u₁ uGain uBase t : ℝ) : Prop :=
  (convexConj A φ (uGain / θ)).toReal - (convexConj A φ (uBase / θ)).toReal ≤
    φ t + (convexConj A φ (u₁ / θ)).toReal - u₁ * t / θ

theorem truthThresholdCond_def (A : Set ℝ) (φ : ℝ → ℝ) (θ u₁ uGain uBase t : ℝ) :
    truthThresholdCond A φ θ u₁ uGain uBase t ↔
      (convexConj A φ (uGain / θ)).toReal - (convexConj A φ (uBase / θ)).toReal ≤
        φ t + (convexConj A φ (u₁ / θ)).toReal - u₁ * t / θ :=
  Iff.rfl

/-- Bregman divergence form of `truthThresholdCond`: the upper bound equals
`D_φ(t, a_θ(u₁))`. -/
theorem truthThresholdCond_iff_bregmanDiv {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ : ℝ} (hθ : θ ∈ Θ) (hu₁ : u₁ ∈ U)
    (uGain uBase t : ℝ) :
    truthThresholdCond A φ θ u₁ uGain uBase t ↔
      (convexConj A φ (uGain / θ)).toReal - (convexConj A φ (uBase / θ)).toReal ≤
        bregmanDiv φ t (bestResponse A φ θ u₁) := by
  rw [truthThresholdCond_def]
  set aStar := bestResponse A φ θ u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  have hconj : (convexConj A φ (u₁ / θ)).toReal = (u₁ / θ) * aStar - φ aStar := by
    rw [h.toReal_convexConj_eq (h.div_mem_U hu₁ hθ)]
    rfl
  have hderiv : deriv φ aStar = u₁ / θ := h.deriv_bestResponse hθ hu₁
  have hrhs : φ t + (convexConj A φ (u₁ / θ)).toReal - u₁ * t / θ =
      bregmanDiv φ t aStar := by
    rw [hconj, bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi haStar), hderiv]
    ring
  rw [hrhs]

private lemma bregmanDiv_le_of_le_of_le {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {aStar t a₁ : ℝ}
    (haStar : aStar ∈ A) (ht : t ∈ A) (ha₁ : a₁ ∈ A)
    (hle : aStar ≤ t) (ha₁_ge : t ≤ a₁) :
    bregmanDiv φ t aStar ≤ bregmanDiv φ a₁ aStar := by
  have hd_aStar := h.differentiableAt_phi haStar
  have hd_t := h.differentiableAt_phi ht
  rw [bregmanDiv_eq_of_differentiableAt hd_aStar t,
    bregmanDiv_eq_of_differentiableAt hd_aStar a₁]
  have hb_nn : 0 ≤ bregmanDiv φ a₁ t :=
    bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha₁ ht
  rw [bregmanDiv_eq_of_differentiableAt hd_t a₁] at hb_nn
  have hderiv_le : deriv φ aStar ≤ deriv φ t :=
    h.strictMonoOn_deriv.monotoneOn haStar ht hle
  have hprod : 0 ≤ (deriv φ t - deriv φ aStar) * (a₁ - t) :=
    mul_nonneg (sub_nonneg.2 hderiv_le) (sub_nonneg.2 ha₁_ge)
  linarith

private lemma bregmanDiv_le_of_lt_of_le {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {aStar t a₁ : ℝ}
    (haStar : aStar ∈ A) (ht : t ∈ A) (ha₁ : a₁ ∈ A)
    (hge : t ≤ aStar) (ha₁_lt : a₁ < t) :
    bregmanDiv φ t aStar ≤ bregmanDiv φ a₁ aStar := by
  have hd_aStar := h.differentiableAt_phi haStar
  have hd_t := h.differentiableAt_phi ht
  rw [bregmanDiv_eq_of_differentiableAt hd_aStar t,
    bregmanDiv_eq_of_differentiableAt hd_aStar a₁]
  have hb_nn : 0 ≤ bregmanDiv φ a₁ t :=
    bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha₁ ht
  rw [bregmanDiv_eq_of_differentiableAt hd_t a₁] at hb_nn
  have hderiv_le : deriv φ t ≤ deriv φ aStar :=
    h.strictMonoOn_deriv.monotoneOn ht haStar hge
  have hprod : 0 ≤ (deriv φ aStar - deriv φ t) * (t - a₁) :=
    mul_nonneg (sub_nonneg.2 hderiv_le) (sub_pos.2 ha₁_lt).le
  linarith

private lemma forall_ge_bregmanDiv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {aStar t C : ℝ}
    (haStar : aStar ∈ A) (ht : t ∈ A) (hle : aStar ≤ t) :
    (∀ a₁ ∈ A, t ≤ a₁ → C ≤ bregmanDiv φ a₁ aStar) ↔ C ≤ bregmanDiv φ t aStar :=
  ⟨fun hfor ↦ hfor t ht le_rfl,
    fun hC _ ha₁ ha₁_ge ↦ hC.trans (bregmanDiv_le_of_le_of_le h haStar ht ha₁ hle ha₁_ge)⟩

private lemma forall_lt_bregmanDiv_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {aStar t C : ℝ}
    (haStar : aStar ∈ A) (ht : t ∈ A) (hge : t ≤ aStar) :
    (∀ a₁ ∈ A, a₁ < t → C ≤ bregmanDiv φ a₁ aStar) ↔ C ≤ bregmanDiv φ t aStar := by
  refine ⟨fun hfor ↦ ?_,
    fun hC a₁ ha₁ ha₁_lt ↦ hC.trans (bregmanDiv_le_of_lt_of_le h haStar ht ha₁ hge ha₁_lt)⟩
  let x : ℕ → ℝ := fun n ↦ t - 1 / ((n : ℝ) + 1)
  have hx_lim : Tendsto x atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [x] using tendsto_const_nhds.sub h1
  have hx_mem : ∀ᶠ n in atTop, x n ∈ A := hx_lim.eventually (h.isOpen_A.mem_nhds ht)
  have hx_lt : ∀ n : ℕ, x n < t := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [x]
    linarith
  have hev_le : ∀ᶠ n in atTop, C ≤ bregmanDiv φ (x n) aStar := by
    filter_upwards [hx_mem] with n hn
    exact hfor (x n) hn (hx_lt n)
  have hb_cont : ContinuousAt (fun y ↦ bregmanDiv φ y aStar) t := by
    have heq : (fun y ↦ bregmanDiv φ y aStar) =
        fun y ↦ φ y - φ aStar - deriv φ aStar * (y - aStar) := by
      ext y
      exact bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi haStar) y
    rw [heq]
    exact ((h.differentiableAt_phi ht).continuousAt.sub_const _).sub
      ((continuousAt_id.sub_const aStar).const_mul _)
  exact ge_of_tendsto (hb_cont.tendsto.comp hx_lim) hev_le

private lemma stepContract_truthful_at_type_of_lt {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ t u_L u_H : ℝ}
    (hθ : θ ∈ Θ) (ht : t ∈ A) (hu₁ : u₁ ∈ U) (hlt : u₁ / θ < deriv φ t) :
    (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ a₁ ≤
        cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ (bestResponse A φ θ u₁)) ↔
      truthThresholdCond A φ θ u₁ u_L u_H t := by
  set c := stepContract u₁ t u_L u_H
  set aStar := bestResponse A φ θ u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  have hθ_pos : 0 < θ := h.theta_pos hθ
  have haStar_lt : aStar < t := by
    have hd : deriv φ aStar < deriv φ t := by
      rw [h.deriv_bestResponse hθ hu₁]
      exact hlt
    exact (h.strictMonoOn_deriv.lt_iff_lt haStar ht).1 hd
  have hu2_star : c.u₂ aStar = u_H := stepSchedule_of_lt haStar_lt
  have hiff_all :
      (∀ a₁ ∈ A, cumulUtilityReal A φ c θ a₁ ≤ cumulUtilityReal A φ c θ aStar) ↔
        ∀ a₁ ∈ A, t ≤ a₁ →
          (convexConj A φ (u_L / θ)).toReal - (convexConj A φ (u_H / θ)).toReal ≤
            bregmanDiv φ a₁ aStar := by
    constructor
    · intro hall a₁ ha₁ ha₁_ge
      have hle := hall a₁ ha₁
      have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := a₁)
      rw [stepContract_u₁] at hsub
      change cumulUtilityReal A φ c θ a₁ - cumulUtilityReal A φ c θ aStar = _ at hsub
      rw [hu2_star, stepContract_u₂, stepSchedule_of_le ha₁_ge] at hsub
      have hmul : θ * ((convexConj A φ (u_L / θ)).toReal -
          (convexConj A φ (u_H / θ)).toReal - bregmanDiv φ a₁ aStar) ≤ 0 := by linarith
      linarith [nonpos_of_mul_nonpos_right hmul hθ_pos]
    · intro hge a₁ ha₁
      have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := a₁)
      rw [stepContract_u₁] at hsub
      change cumulUtilityReal A φ c θ a₁ - cumulUtilityReal A φ c θ aStar = _ at hsub
      rcases lt_or_ge a₁ t with ha₁_lt | ha₁_ge
      · rw [hu2_star, stepContract_u₂, stepSchedule_of_lt ha₁_lt, sub_self, zero_sub] at hsub
        have hb_nn : 0 ≤ bregmanDiv φ a₁ aStar :=
          bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha₁ haStar
        have hmul : θ * -bregmanDiv φ a₁ aStar ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (neg_nonpos.2 hb_nn)
        linarith
      · rw [hu2_star, stepContract_u₂, stepSchedule_of_le ha₁_ge] at hsub
        have hle := hge a₁ ha₁ ha₁_ge
        have hmul : θ * ((convexConj A φ (u_L / θ)).toReal -
            (convexConj A φ (u_H / θ)).toReal - bregmanDiv φ a₁ aStar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (by linarith)
        linarith
  rw [hiff_all, forall_ge_bregmanDiv_iff h haStar ht haStar_lt.le,
    truthThresholdCond_iff_bregmanDiv h hθ hu₁]

private lemma stepContract_truthful_at_type_of_ge {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ t u_L u_H : ℝ}
    (hθ : θ ∈ Θ) (ht : t ∈ A) (hu₁ : u₁ ∈ U) (hle : deriv φ t ≤ u₁ / θ) :
    (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ a₁ ≤
        cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ (bestResponse A φ θ u₁)) ↔
      truthThresholdCond A φ θ u₁ u_H u_L t := by
  set c := stepContract u₁ t u_L u_H
  set aStar := bestResponse A φ θ u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  have hθ_pos : 0 < θ := h.theta_pos hθ
  have ht_le : t ≤ aStar := by
    have hd : deriv φ t ≤ deriv φ aStar := by
      rw [h.deriv_bestResponse hθ hu₁]
      exact hle
    exact (h.strictMonoOn_deriv.le_iff_le ht haStar).1 hd
  have hu2_star : c.u₂ aStar = u_L := stepSchedule_of_le ht_le
  have hiff_all :
      (∀ a₁ ∈ A, cumulUtilityReal A φ c θ a₁ ≤ cumulUtilityReal A φ c θ aStar) ↔
        ∀ a₁ ∈ A, a₁ < t →
          (convexConj A φ (u_H / θ)).toReal - (convexConj A φ (u_L / θ)).toReal ≤
            bregmanDiv φ a₁ aStar := by
    constructor
    · intro hall a₁ ha₁ ha₁_lt
      have hle' := hall a₁ ha₁
      have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := a₁)
      rw [stepContract_u₁] at hsub
      change cumulUtilityReal A φ c θ a₁ - cumulUtilityReal A φ c θ aStar = _ at hsub
      rw [hu2_star, stepContract_u₂, stepSchedule_of_lt ha₁_lt] at hsub
      have hmul : θ * ((convexConj A φ (u_H / θ)).toReal -
          (convexConj A φ (u_L / θ)).toReal - bregmanDiv φ a₁ aStar) ≤ 0 := by linarith
      linarith [nonpos_of_mul_nonpos_right hmul hθ_pos]
    · intro hlt' a₁ ha₁
      have hsub := cumulUtilityReal_sub_bestResponse h c hθ hu₁ (a₁ := a₁)
      rw [stepContract_u₁] at hsub
      change cumulUtilityReal A φ c θ a₁ - cumulUtilityReal A φ c θ aStar = _ at hsub
      rcases lt_or_ge a₁ t with ha₁_lt | ha₁_ge
      · rw [hu2_star, stepContract_u₂, stepSchedule_of_lt ha₁_lt] at hsub
        have hle' := hlt' a₁ ha₁ ha₁_lt
        have hmul : θ * ((convexConj A φ (u_H / θ)).toReal -
            (convexConj A φ (u_L / θ)).toReal - bregmanDiv φ a₁ aStar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (by linarith)
        linarith
      · rw [hu2_star, stepContract_u₂, stepSchedule_of_le ha₁_ge, sub_self, zero_sub] at hsub
        have hb_nn : 0 ≤ bregmanDiv φ a₁ aStar :=
          bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha₁ haStar
        have hmul : θ * -bregmanDiv φ a₁ aStar ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (neg_nonpos.2 hb_nn)
        linarith
  rw [hiff_all, forall_lt_bregmanDiv_iff h haStar ht ht_le,
    truthThresholdCond_iff_bregmanDiv h hθ hu₁]

/-- General two-sided characterization of truthful play for two-type step contracts on the interior
interval `u₁ / θ_H < φ'(t) ≤ u₁ / θ_L` (without restricting `A ⊆ [0, ∞)`): truthfulness holds iff
both `truthThresholdCond` inequalities hold simultaneously. -/
theorem inducesTruthfulPlay_stepContract_iff {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : u₁ / θ_H < deriv φ t) (hhigh : deriv φ t ≤ u₁ / θ_L) :
    InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) ↔
      truthThresholdCond A φ θ_H u₁ u_L u_H t ∧
        truthThresholdCond A φ θ_L u₁ u_H u_L t := by
  have hL : θ_L ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert θ_L {θ_H}
  have hH : θ_H ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert_of_mem θ_L rfl
  have hu₁_pos : 0 < u₁ := by
    have hlt_div : u₁ / θ_H < u₁ / θ_L := hlow.trans_le hhigh
    rw [div_lt_div_iff₀ (h.theta_pos hH) (h.theta_pos hL)] at hlt_div
    nlinarith
  have hhigh' : deriv φ t ≤ u₁ / θ_L := hhigh
  rw [h.inducesTruthfulPlay_iff_real (stepContract u₁ t u_L u_H) hu₁
    (fun a₁ _ ↦ stepSchedule_mem_U huL huH a₁), stepContract_u₁]
  have hpair :
      (∀ θ ∈ ({θ_L, θ_H} : Set ℝ), ∀ a₁ ∈ A,
        cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ (bestResponse A φ θ u₁)) ↔
      (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_H a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_H (bestResponse A φ θ_H u₁)) ∧
      (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_L a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_L (bestResponse A φ θ_L u₁)) := by
    simp [and_comm]
  rw [hpair, stepContract_truthful_at_type_of_lt h hH ht hu₁ hlow,
    stepContract_truthful_at_type_of_ge h hL ht hu₁ hhigh']

/-- General lower-boundary characterization of truthful play for two-type step contracts when
`φ'(t) = u₁ / θ_H`. -/
theorem inducesTruthfulPlay_stepContract_iff_of_eq_low {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : deriv φ t = u₁ / θ_H) (hhigh : deriv φ t ≤ u₁ / θ_L) :
    InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) ↔
      (convexConj A φ (u_H / θ_H)).toReal ≤ (convexConj A φ (u_L / θ_H)).toReal ∧
        truthThresholdCond A φ θ_L u₁ u_H u_L t := by
  have hL : θ_L ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert θ_L {θ_H}
  have hH : θ_H ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert_of_mem θ_L rfl
  have hu₁_nn : 0 ≤ u₁ := by
    have hle_div : u₁ / θ_H ≤ u₁ / θ_L := hlow ▸ hhigh
    rw [div_le_div_iff₀ (h.theta_pos hH) (h.theta_pos hL)] at hle_div
    nlinarith
  have hhigh' : deriv φ t ≤ u₁ / θ_L :=
    hlow.symm ▸ div_le_div_of_nonneg_left hu₁_nn (h.theta_pos hL) hθ.le
  rw [h.inducesTruthfulPlay_iff_real (stepContract u₁ t u_L u_H) hu₁
    (fun a₁ _ ↦ stepSchedule_mem_U huL huH a₁), stepContract_u₁]
  have hpair :
      (∀ θ ∈ ({θ_L, θ_H} : Set ℝ), ∀ a₁ ∈ A,
        cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ (bestResponse A φ θ u₁)) ↔
      (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_H a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_H (bestResponse A φ θ_H u₁)) ∧
      (∀ a₁ ∈ A, cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_L a₁ ≤
          cumulUtilityReal A φ (stepContract u₁ t u_L u_H) θ_L (bestResponse A φ θ_L u₁)) := by
    simp [and_comm]
  rw [hpair, stepContract_truthful_at_type_of_ge h hH ht hu₁ hlow.le,
    stepContract_truthful_at_type_of_ge h hL ht hu₁ hhigh']
  have hbr_H : bestResponse A φ θ_H u₁ = t := by
    rw [bestResponse_def, ← hlow]
    exact h.derivInv_deriv ht
  rw [truthThresholdCond_iff_bregmanDiv h hH hu₁, hbr_H, bregmanDiv_self, sub_nonpos]

private lemma truthThresholdCond_of_nonneg_of_le {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (hAnonneg : A ⊆ Set.Ici 0)
    {θ u₁ uGain uBase t : ℝ} (hθ : θ ∈ Θ) (ht : t ∈ A) (hu₁ : u₁ ∈ U)
    (huGain : uGain ∈ U) (huBase : uBase ∈ U) (hle : uGain ≤ uBase) :
    truthThresholdCond A φ θ u₁ uGain uBase t := by
  rw [truthThresholdCond_iff_bregmanDiv h hθ hu₁]
  have hθ_pos : 0 < θ := h.theta_pos hθ
  have hmono := h.monotoneOn_toReal_convexConj_of_nonneg hAnonneg
    (h.div_mem_U huGain hθ) (h.div_mem_U huBase hθ)
    (div_le_div_of_nonneg_right hle hθ_pos.le)
  have hb_nn : 0 ≤ bregmanDiv φ t (bestResponse A φ θ u₁) :=
    bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ht
      (h.bestResponse_mem_A hθ hu₁)
  linarith

/-- Repaired characterization of truthful step contracts when `A ⊆ [0, ∞)`, `u_H < u_L`, and
`u₁ / θ_H < φ'(t) ≤ u₁ / θ_L`: truthfulness holds iff type `θ_H`'s threshold condition holds. -/
theorem inducesTruthfulPlay_stepContract_iff_of_gt {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ) (hAnonneg : A ⊆ Set.Ici 0)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : u₁ / θ_H < deriv φ t) (hhigh : deriv φ t ≤ u₁ / θ_L)
    (hu : u_H < u_L) :
    InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) ↔
      truthThresholdCond A φ θ_H u₁ u_L u_H t := by
  rw [inducesTruthfulPlay_stepContract_iff h ht hu₁ huL huH hθ hlow hhigh]
  have hL : θ_L ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert θ_L {θ_H}
  exact and_iff_left (truthThresholdCond_of_nonneg_of_le h hAnonneg hL ht hu₁ huH huL hu.le)

/-- Repaired characterization of truthful step contracts when `A ⊆ [0, ∞)`, `u_L < u_H`, and
`u₁ / θ_H < φ'(t) ≤ u₁ / θ_L`: truthfulness holds iff type `θ_L`'s threshold condition holds. -/
theorem inducesTruthfulPlay_stepContract_iff_of_lt {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ) (hAnonneg : A ⊆ Set.Ici 0)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : u₁ / θ_H < deriv φ t) (hhigh : deriv φ t ≤ u₁ / θ_L)
    (hu : u_L < u_H) :
    InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) ↔
      truthThresholdCond A φ θ_L u₁ u_H u_L t := by
  rw [inducesTruthfulPlay_stepContract_iff h ht hu₁ huL huH hθ hlow hhigh]
  have hH : θ_H ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert_of_mem θ_L rfl
  exact and_iff_right (truthThresholdCond_of_nonneg_of_le h hAnonneg hH ht hu₁ huL huH hu.le)

/-- At the lower boundary `φ'(t) = u₁ / θ_H` with `A ⊆ [0, ∞)` and `u_H < u_L`, the step
contract always induces truthful play. -/
theorem inducesTruthfulPlay_stepContract_of_eq_low_of_gt {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ) (hAnonneg : A ⊆ Set.Ici 0)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : deriv φ t = u₁ / θ_H) (hhigh : deriv φ t ≤ u₁ / θ_L)
    (hu : u_H < u_L) :
    InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) := by
  rw [inducesTruthfulPlay_stepContract_iff_of_eq_low h ht hu₁ huL huH hθ hlow hhigh]
  have hL : θ_L ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert θ_L {θ_H}
  have hH : θ_H ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert_of_mem θ_L rfl
  have hθH_pos : 0 < θ_H := h.theta_pos hH
  have hmono := h.monotoneOn_toReal_convexConj_of_nonneg hAnonneg
    (h.div_mem_U huH hH) (h.div_mem_U huL hH)
    (div_le_div_of_nonneg_right hu.le hθH_pos.le)
  exact ⟨hmono, truthThresholdCond_of_nonneg_of_le h hAnonneg hL ht hu₁ huH huL hu.le⟩

/-- At the lower boundary `φ'(t) = u₁ / θ_H` with `A ⊆ [0, ∞)` and `u_L < u_H`, the step
contract never induces truthful play. -/
theorem not_inducesTruthfulPlay_stepContract_of_eq_low_of_lt {A U : Set ℝ} {φ : ℝ → ℝ}
    {θ_L θ_H u₁ t u_L u_H : ℝ}
    (h : IsContractSetting A U {θ_L, θ_H} φ) (hAnonneg : A ⊆ Set.Ici 0)
    (ht : t ∈ A) (hu₁ : u₁ ∈ U) (huL : u_L ∈ U) (huH : u_H ∈ U)
    (hθ : θ_L < θ_H) (hlow : deriv φ t = u₁ / θ_H) (hhigh : deriv φ t ≤ u₁ / θ_L)
    (hu : u_L < u_H) :
    ¬ InducesTruthfulPlay A φ {θ_L, θ_H} (stepContract u₁ t u_L u_H) := by
  rw [inducesTruthfulPlay_stepContract_iff_of_eq_low h ht hu₁ huL huH hθ hlow hhigh]
  rintro ⟨hle, _⟩
  have hH : θ_H ∈ ({θ_L, θ_H} : Set ℝ) := Set.mem_insert_of_mem θ_L rfl
  have hθH_pos : 0 < θ_H := h.theta_pos hH
  have huL_mem := h.div_mem_U huL hH
  have huH_mem := h.div_mem_U huH hH
  have hdiv_lt : u_L / θ_H < u_H / θ_H := div_lt_div_of_pos_right hu hθH_pos
  have hsub := h.toReal_convexConj_sub_eq_bregmanDiv huL_mem huH_mem
  have hinv_nn : 0 ≤ derivInv A φ (u_L / θ_H) := hAnonneg (h.derivInv_mem_A huL_mem)
  have hmul_nn : 0 ≤ derivInv A φ (u_L / θ_H) * (u_H / θ_H - u_L / θ_H) :=
    mul_nonneg hinv_nn (sub_pos.2 hdiv_lt).le
  have hinv_ne : derivInv A φ (u_L / θ_H) ≠ derivInv A φ (u_H / θ_H) :=
    (h.strictMonoOn_derivInv huL_mem huH_mem hdiv_lt).ne
  have hb_pos : 0 < bregmanDiv φ (derivInv A φ (u_L / θ_H)) (derivInv A φ (u_H / θ_H)) :=
    bregmanDiv_pos h.isOpen_A h.strictConvex_phi h.diff_phi
      (h.derivInv_mem_A huL_mem) (h.derivInv_mem_A huH_mem) hinv_ne
  linarith

private lemma isContractSetting_halfSq_univ_pair :
    IsContractSetting Set.univ Set.univ {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) where
  isOpen_A := isContractSetting_halfSq_univ.isOpen_A
  theta_pos := by
    intro θ hθ
    rcases hθ with rfl | rfl <;> norm_num
  u_cases := isContractSetting_halfSq_univ.u_cases
  diff_phi := isContractSetting_halfSq_univ.diff_phi
  strictConvex_phi := isContractSetting_halfSq_univ.strictConvex_phi
  deriv_image := isContractSetting_halfSq_univ.deriv_image

private lemma isContractSetting_halfSq_pos_pair :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) where
  isOpen_A := isContractSetting_halfSq_pos.isOpen_A
  theta_pos := by
    intro θ hθ
    rcases hθ with rfl | rfl <;> norm_num
  u_cases := isContractSetting_halfSq_pos.u_cases
  diff_phi := isContractSetting_halfSq_pos.diff_phi
  strictConvex_phi := isContractSetting_halfSq_pos.strictConvex_phi
  deriv_image := isContractSetting_halfSq_pos.deriv_image

private lemma deriv_halfSq (a : ℝ) : deriv (fun x : ℝ ↦ x ^ 2 / 2) a = a := by
  simp

private lemma toReal_convexConj_halfSq_univ (u : ℝ) :
    (convexConj Set.univ (fun a : ℝ ↦ a ^ 2 / 2) u).toReal = u ^ 2 / 2 := by
  have h := isContractSetting_halfSq_univ.toReal_convexConj_deriv (Set.mem_univ u)
  rw [deriv_halfSq] at h
  rw [h]
  ring

private lemma toReal_convexConj_halfSq_pos {u : ℝ} (hu : 0 < u) :
    (convexConj (Set.Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) u).toReal = u ^ 2 / 2 := by
  have h := isContractSetting_halfSq_pos.toReal_convexConj_deriv hu
  rw [deriv_halfSq] at h
  rw [h]
  ring

/-- Counterexample showing that when negative actions are permitted (`A = ℝ`), type `θ_H`'s
threshold inequality can hold for `u_H < u_L` while type `θ_L` profitably deviates to a negative
second-stage effort under the lower incentive `u_H`. -/
theorem counterexample_prop2_neg_actions :
    IsContractSetting Set.univ Set.univ {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) ∧
      (2 : ℝ) / 2 < deriv (fun a : ℝ ↦ a ^ 2 / 2) (3 / 2) ∧
      deriv (fun a : ℝ ↦ a ^ 2 / 2) (3 / 2) ≤ (2 : ℝ) / 1 ∧
      (-5 : ℝ) < -1 ∧
      truthThresholdCond Set.univ (fun a : ℝ ↦ a ^ 2 / 2) 2 2 (-1) (-5) (3 / 2) ∧
      ¬ InducesTruthfulPlay Set.univ (fun a : ℝ ↦ a ^ 2 / 2) {1, 2}
        (stepContract 2 (3 / 2) (-1) (-5)) := by
  refine ⟨isContractSetting_halfSq_univ_pair, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [deriv_halfSq]
    norm_num
  · rw [deriv_halfSq]
    norm_num
  · rw [truthThresholdCond_def, toReal_convexConj_halfSq_univ, toReal_convexConj_halfSq_univ,
      toReal_convexConj_halfSq_univ]
    norm_num
  · rw [inducesTruthfulPlay_stepContract_iff isContractSetting_halfSq_univ_pair
      (Set.mem_univ (3 / 2)) (Set.mem_univ 2) (Set.mem_univ (-1)) (Set.mem_univ (-5))
      (by norm_num) (by rw [deriv_halfSq]; norm_num) (by rw [deriv_halfSq]; norm_num)]
    rintro ⟨_, hL⟩
    rw [truthThresholdCond_def, toReal_convexConj_halfSq_univ, toReal_convexConj_halfSq_univ,
      toReal_convexConj_halfSq_univ] at hL
    norm_num at hL

/-- Counterexample showing that at the lower boundary `φ'(t) = u₁ / θ_H` with `u_H < u_L`,
truthful play holds even when type `θ_H`'s threshold inequality fails. -/
theorem counterexample_prop2_boundary :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) ∧
      (2 : ℝ) / 2 ≤ deriv (fun a : ℝ ↦ a ^ 2 / 2) 1 ∧
      deriv (fun a : ℝ ↦ a ^ 2 / 2) 1 ≤ (2 : ℝ) / 1 ∧
      (1 : ℝ) < 4 ∧
      InducesTruthfulPlay (Set.Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) {1, 2}
        (stepContract 2 1 4 1) ∧
      ¬ truthThresholdCond (Set.Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) 2 2 4 1 1 := by
  refine ⟨isContractSetting_halfSq_pos_pair, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [deriv_halfSq]
    norm_num
  · rw [deriv_halfSq]
    norm_num
  · exact inducesTruthfulPlay_stepContract_of_eq_low_of_gt isContractSetting_halfSq_pos_pair
      Set.Ioi_subset_Ici_self (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [deriv_halfSq]; norm_num) (by rw [deriv_halfSq]; norm_num)
      (by norm_num)
  · rw [truthThresholdCond_def,
      toReal_convexConj_halfSq_pos (by norm_num),
      toReal_convexConj_halfSq_pos (by norm_num),
      toReal_convexConj_halfSq_pos (by norm_num)]
    norm_num

/-- Counterexample showing that at the lower boundary `φ'(t) = u₁ / θ_H` with `u_L < u_H`,
truthful play fails even when type `θ_L`'s threshold inequality holds. -/
theorem counterexample_prop2_boundary_lt :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) {1, 2} (fun a : ℝ ↦ a ^ 2 / 2) ∧
      (2 : ℝ) / 2 ≤ deriv (fun a : ℝ ↦ a ^ 2 / 2) 1 ∧
      deriv (fun a : ℝ ↦ a ^ 2 / 2) 1 ≤ (2 : ℝ) / 1 ∧
      (1 : ℝ) < 11 / 10 ∧
      truthThresholdCond (Set.Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) 1 2 (11 / 10) 1 1 ∧
      ¬ InducesTruthfulPlay (Set.Ioi 0) (fun a : ℝ ↦ a ^ 2 / 2) {1, 2}
        (stepContract 2 1 1 (11 / 10)) := by
  refine ⟨isContractSetting_halfSq_pos_pair, ?_, ?_, by norm_num, ?_, ?_⟩
  · rw [deriv_halfSq]
    norm_num
  · rw [deriv_halfSq]
    norm_num
  · rw [truthThresholdCond_def,
      toReal_convexConj_halfSq_pos (by norm_num),
      toReal_convexConj_halfSq_pos (by norm_num),
      toReal_convexConj_halfSq_pos (by norm_num)]
    norm_num
  · exact not_inducesTruthfulPlay_stepContract_of_eq_low_of_lt isContractSetting_halfSq_pos_pair
      Set.Ioi_subset_Ici_self (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [deriv_halfSq]; norm_num) (by rw [deriv_halfSq]; norm_num)
      (by norm_num)

private lemma truthThresholdCond_rhs_eq_bregmanDiv {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ : ℝ} (hθ : θ ∈ Θ) (hu₁ : u₁ ∈ U) (t : ℝ) :
    φ t + (convexConj A φ (u₁ / θ)).toReal - u₁ * t / θ =
      bregmanDiv φ t (bestResponse A φ θ u₁) := by
  set aStar := bestResponse A φ θ u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  rw [h.toReal_convexConj_eq (h.div_mem_U hu₁ hθ),
    bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi haStar),
    h.deriv_bestResponse hθ hu₁]
  change φ t + ((u₁ / θ) * aStar - φ aStar) - u₁ * t / θ =
    φ t - φ aStar - (u₁ / θ) * (t - aStar)
  ring

/-- Nonnegativity of the threshold upper bound by Fenchel–Young / Bregman divergence. -/
theorem truthThresholdCond_rhs_nonneg {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ t : ℝ}
    (hθ : θ ∈ Θ) (hu₁ : u₁ ∈ U) (ht : t ∈ A) :
    0 ≤ φ t + (convexConj A φ (u₁ / θ)).toReal - u₁ * t / θ := by
  rw [truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t]
  exact bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ht
    (h.bestResponse_mem_A hθ hu₁)

/-- Strict positivity of type `θ_H`'s threshold upper bound when `u₁ / θ_H < φ'(t)`. -/
theorem truthThresholdCond_rhs_pos_H {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ_H u₁ t : ℝ}
    (hθ : θ_H ∈ Θ) (hu₁ : u₁ ∈ U) (ht : t ∈ A) (hlt : u₁ / θ_H < deriv φ t) :
    0 < φ t + (convexConj A φ (u₁ / θ_H)).toReal - u₁ * t / θ_H := by
  rw [truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t]
  have hne : t ≠ bestResponse A φ θ_H u₁ := fun heq ↦ by
    have hd := h.deriv_bestResponse hθ hu₁
    rw [← heq] at hd
    linarith
  exact bregmanDiv_pos h.isOpen_A h.strictConvex_phi h.diff_phi ht
    (h.bestResponse_mem_A hθ hu₁) hne

/-- Strict positivity of type `θ_L`'s threshold upper bound when `φ'(t) < u₁ / θ_L`. -/
theorem truthThresholdCond_rhs_pos_L {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ_L u₁ t : ℝ}
    (hθ : θ_L ∈ Θ) (hu₁ : u₁ ∈ U) (ht : t ∈ A) (hlt : deriv φ t < u₁ / θ_L) :
    0 < φ t + (convexConj A φ (u₁ / θ_L)).toReal - u₁ * t / θ_L := by
  rw [truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t]
  have hne : t ≠ bestResponse A φ θ_L u₁ := fun heq ↦ by
    have hd := h.deriv_bestResponse hθ hu₁
    rw [← heq] at hd
    linarith
  exact bregmanDiv_pos h.isOpen_A h.strictConvex_phi h.diff_phi ht
    (h.bestResponse_mem_A hθ hu₁) hne

/-- Strict monotonicity of type `θ_H`'s threshold upper bound on `{t ∈ A | u₁ / θ_H ≤ φ'(t)}`,
showing that the largest feasible incentive spread for `u_L > u_H` occurs at `φ'(t) = u₁ / θ_L`. -/
theorem truthThresholdCond_rhs_strictMonoOn_H {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ_H u₁ : ℝ}
    (hθ : θ_H ∈ Θ) (hu₁ : u₁ ∈ U) :
    StrictMonoOn (fun t ↦ φ t + (convexConj A φ (u₁ / θ_H)).toReal - u₁ * t / θ_H)
      {t ∈ A | u₁ / θ_H ≤ deriv φ t} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t₁,
    truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t₂]
  set aStar := bestResponse A φ θ_H u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  have hd_aStar := h.differentiableAt_phi haStar
  have hd_t₁ := h.differentiableAt_phi ht₁.1
  rw [bregmanDiv_eq_of_differentiableAt hd_aStar t₁,
    bregmanDiv_eq_of_differentiableAt hd_aStar t₂]
  have hb_pos : 0 < bregmanDiv φ t₂ t₁ :=
    bregmanDiv_pos h.isOpen_A h.strictConvex_phi h.diff_phi ht₂.1 ht₁.1 hlt.ne'
  rw [bregmanDiv_eq_of_differentiableAt hd_t₁ t₂] at hb_pos
  have hderiv_eq : deriv φ aStar = u₁ / θ_H := h.deriv_bestResponse hθ hu₁
  have hprod : 0 ≤ (deriv φ t₁ - deriv φ aStar) * (t₂ - t₁) :=
    mul_nonneg (sub_nonneg.2 (hderiv_eq ▸ ht₁.2)) (sub_pos.2 hlt).le
  linarith

/-- Strict antitonicity of type `θ_L`'s threshold upper bound on `{t ∈ A | φ'(t) ≤ u₁ / θ_L}`,
showing that the largest feasible incentive spread for `u_H > u_L` occurs at `φ'(t) = u₁ / θ_H`. -/
theorem truthThresholdCond_rhs_strictAntiOn_L {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ_L u₁ : ℝ}
    (hθ : θ_L ∈ Θ) (hu₁ : u₁ ∈ U) :
    StrictAntiOn (fun t ↦ φ t + (convexConj A φ (u₁ / θ_L)).toReal - u₁ * t / θ_L)
      {t ∈ A | deriv φ t ≤ u₁ / θ_L} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t₁,
    truthThresholdCond_rhs_eq_bregmanDiv h hθ hu₁ t₂]
  set aStar := bestResponse A φ θ_L u₁
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu₁
  have hd_aStar := h.differentiableAt_phi haStar
  have hd_t₂ := h.differentiableAt_phi ht₂.1
  rw [bregmanDiv_eq_of_differentiableAt hd_aStar t₁,
    bregmanDiv_eq_of_differentiableAt hd_aStar t₂]
  have hb_pos : 0 < bregmanDiv φ t₁ t₂ :=
    bregmanDiv_pos h.isOpen_A h.strictConvex_phi h.diff_phi ht₁.1 ht₂.1 hlt.ne
  rw [bregmanDiv_eq_of_differentiableAt hd_t₂ t₁] at hb_pos
  have hderiv_eq : deriv φ aStar = u₁ / θ_L := h.deriv_bestResponse hθ hu₁
  have hprod : 0 ≤ (deriv φ aStar - deriv φ t₂) * (t₂ - t₁) :=
    mul_nonneg (sub_nonneg.2 (hderiv_eq ▸ ht₂.2)) (sub_pos.2 hlt).le
  linarith

end Papers.arxiv_2406_12648
