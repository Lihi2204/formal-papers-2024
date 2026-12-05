module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PdmpProcess

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Measurability, Probability Law, and Rate Clamping of Coupled PDMPs

Continuation of `PdmpProcess.lean` establishing path-space measurability, the probability law,
and rate-clamping localization for the coupled PDMP (`arXiv:2406.12493v1`, Section 1 & Section 4):

1. Joint measurability of jump states (`measurable_pdmpJumpState`), piecewise-linear time changes
   (`pwLinTimeChange`), metrizability (`instMetrizableSpacePdmpTrajectory`), Borel measurability
   of `pdmpSamplePath` (`measurable_pdmpSamplePath`), and probability law `pdmpLaw`
   (`instIsProbabilityMeasurePdmpLaw`).
2. Rate clamping localization (`clampRateSystem`, `castTraj`, `clampCastTraj`,
   `pdmpSamplePath_clamp_agreeOn`, `pdmpSamplePath_clamp_agreeOn_of_clamp`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity

namespace Papers.arxiv_2406_12493

/-! ### 1. Measurability and Path-Space Probability Law -/

section SamplePathMeasAndLaw

private lemma rateAlong_eq {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (α : Fin M) (r : ℝ) :
    rateAlong sys x u₀ α r = sys.rate α x (odeFlow sys x u₀ r.toNNReal) := rfl

private lemma jumpWaitMin_eq {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) :
    jumpWaitMin sys N ω st = Finset.univ.inf (jumpWaitChan sys N ω st) := rfl

private lemma pwFlux_eq {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (α : Fin M) (t : ℝ≥0) :
    pwFlux D α t = ((D.c (pwIndex D t) α : ℝ) / (N : ℝ)) := rfl

private lemma pwConc_eq {M d m : ℕ} {sys : PdmpSystem M d m} {N : ℕ}
    (D : PiecewisePdmpData sys N) (t : ℝ≥0) :
    pwConc D t = jumpConc sys N (D.c (pwIndex D t)) := rfl

private lemma jumpConc_eq {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (k : Fin M → ℕ) (i : Fin d) :
    jumpConc sys N k i = sys.initConc i + ∑ α : Fin M, ((k α : ℝ) / (N : ℝ)) * sys.stoich α i :=
  rfl

private lemma jumpCumulAlong_eq {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (st : PdmpJumpState M m) (α : Fin M) (s : ℝ≥0) :
    jumpCumulAlong sys N st α s = st.cumul α + Real.toNNReal (∫ r in (0 : ℝ)..(s : ℝ),
      sys.rate α (jumpConc sys N st.count)
        (odeFlow sys (jumpConc sys N st.count) st.slow r.toNNReal)) := rfl

private lemma measurable_countable_comp {Ω C Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace Y]
    {g : Ω → C} (hg : Measurable g) (f : Ω → C → Y) (hf : ∀ c : C, Measurable fun ω ↦ f ω c) :
    Measurable fun ω ↦ f ω (g ω) := by
  intro U hU
  have heq : (fun ω ↦ f ω (g ω)) ⁻¹' U = ⋃ c : C, (g ⁻¹' {c}) ∩ ((fun ω ↦ f ω c) ⁻¹' U) := by
    ext ω; simp [eq_comm]
  rw [heq]
  exact MeasurableSet.iUnion fun c ↦ (hg (measurableSet_singleton c)).inter (hf c hU)

private lemma continuous_integral_rateAlong {M d m : ℕ} (sys : PdmpSystem M d m)
    (x : Fin d → ℝ) (α : Fin M) :
    Continuous fun p : (Fin m → ℝ) × ℝ≥0 ↦ ∫ r in (0 : ℝ)..(p.2 : ℝ), rateAlong sys x p.1 α r := by
  rw [continuous_iff_continuousAt]; rintro ⟨u₀, Δ₀⟩; let B : ℝ := (Δ₀ : ℝ) + 1
  let F : (Fin m → ℝ) × ℝ≥0 → ℝ → ℝ :=
    fun p r ↦ if r ≤ (p.2 : ℝ) then rateAlong sys x p.1 α r else 0
  have hF_meas : ∀ p, Measurable (F p) := fun p ↦
    (continuous_rateAlong sys x p.1 α).measurable.indicator measurableSet_Iic
  have hF_bound : ∀ p r, ‖F p r‖ ≤ sys.rateBound := fun p r ↦ by
    dsimp only [F]; split_ifs
    · rw [rateAlong_eq, Real.norm_eq_abs, abs_of_nonneg (sys.rate_nonneg α _ _)]
      exact sys.rate_le α _ _
    · simpa using sys.rateBound_pos.le
  have hcont_at : ContinuousAt (fun p ↦ ∫ r in (0 : ℝ)..B, F p r) (u₀, Δ₀) := by
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ : ℝ ↦ sys.rateBound)
      (Eventually.of_forall fun p ↦ (hF_meas p).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun r _ ↦ hF_bound p r)
      intervalIntegrable_const ?_
    filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬ r ≠ (Δ₀ : ℝ)} = 0)] with r hr _
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · refine ContinuousAt.congr ?_ (eventually_of_mem
        ((isOpen_lt continuous_const (NNReal.continuous_coe.comp continuous_snd)).mem_nhds hlt)
        fun p hp ↦ (ite_eq_left_iff.mpr fun h ↦ (h hp.le).elim).symm)
      exact ((continuous_rate_prod sys α).comp ((continuous_const (y := x)).prodMk
        ((continuous_odeFlow sys).comp
          ((continuous_const (y := x)).prodMk
            (continuous_fst.prodMk (continuous_const (y := r.toNNReal))))))).continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
        ((isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const).mem_nhds hgt)
        fun p hp ↦ (ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hp h).elim).symm)
  refine hcont_at.congr (eventually_of_mem
    ((isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const).mem_nhds
      (by simp [B] : (Δ₀ : ℝ) < B)) fun p hp ↦ ?_)
  have hp' : (p.2 : ℝ) < B := hp
  have hintF : ∀ a b : ℝ, IntervalIntegrable (F p) volume a b := fun a b ↦
    intervalIntegrable_const.mono_fun' (hF_meas p).aestronglyMeasurable
      (ae_of_all _ fun r ↦ hF_bound p r)
  have h1 : (∫ r in (0 : ℝ)..(p.2 : ℝ), F p r) =
      ∫ r in (0 : ℝ)..(p.2 : ℝ), rateAlong sys x p.1 α r := by
    rw [intervalIntegral.integral_of_le p.2.coe_nonneg,
      intervalIntegral.integral_of_le p.2.coe_nonneg]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      ite_eq_left_iff.mpr fun h ↦ (h hr.2).elim
  have h2 : (∫ r in (p.2 : ℝ)..B, F p r) = 0 := by
    rw [intervalIntegral.integral_of_le hp'.le,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hr.1 h).elim),
      MeasureTheory.integral_zero]
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hintF 0 (p.2 : ℝ)) (hintF (p.2 : ℝ) B),
    h1, h2, add_zero]

private def stepNext {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (ω : PoissonOmega M)
    (st : PdmpJumpState M m) : PdmpJumpState M m :=
  ⟨((st.time.untopD 0 + (jumpWaitMin sys N ω st).untopD 0 : ℝ≥0) : WithTop ℝ≥0),
    fun α ↦ if jumpWaitChan sys N ω st α = jumpWaitMin sys N ω st then st.count α + 1
      else st.count α,
    odeFlow sys (jumpConc sys N st.count) st.slow ((jumpWaitMin sys N ω st).untopD 0),
    fun α ↦ jumpCumulAlong sys N st α ((jumpWaitMin sys N ω st).untopD 0)⟩

private lemma pdmpJumpStep_fields {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) :
    let stop := st.time = ⊤ ∨ jumpWaitMin sys N ω st = ⊤
    (pdmpJumpStep sys N ω st).time = (if stop then ⊤ else (stepNext sys N ω st).time) ∧
    (pdmpJumpStep sys N ω st).count = (if stop then st.count else (stepNext sys N ω st).count) ∧
    (pdmpJumpStep sys N ω st).slow = (if stop then st.slow else (stepNext sys N ω st).slow) ∧
    (pdmpJumpStep sys N ω st).cumul = (if stop then st.cumul else (stepNext sys N ω st).cumul) := by
  cases h1 : st.time using WithTop.recTopCoe with
  | top => simp [pdmpJumpStep_of_time_top sys N ω h1, h1]
  | coe t =>
    cases h2 : jumpWaitMin sys N ω st using WithTop.recTopCoe with
    | top => simp [pdmpJumpStep_of_waitMin_top sys N ω h1 h2]
    | coe d =>
      simp only [pdmpJumpStep_of_waitMin_coe sys N ω h1 h2, stepNext, h1, h2,
        WithTop.coe_ne_top, or_self, ↓reduceIte, WithTop.untopD_coe, and_self]

/-- Joint measurability of the $n$-th jump state `(time, count, slow, cumul)` on
`PoissonOmega M`. -/
theorem measurable_pdmpJumpState {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) (n : ℕ) :
    Measurable (fun ω : PoissonOmega M ↦ (pdmpJumpState sys N ω n).time) ∧
    Measurable (fun ω : PoissonOmega M ↦ (pdmpJumpState sys N ω n).count) ∧
    Measurable (fun ω : PoissonOmega M ↦ (pdmpJumpState sys N ω n).slow) ∧
    Measurable (fun ω : PoissonOmega M ↦ (pdmpJumpState sys N ω n).cumul) := by
  induction n with
  | zero =>
    simp_rw [pdmpJumpState_zero]
    exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
  | succ n ih =>
    rcases ih with ⟨ht, hc, hs, hl⟩
    set st : PoissonOmega M → PdmpJumpState M m := fun ω ↦ pdmpJumpState sys N ω n
    have hThresh : ∀ α : Fin M, Measurable fun ω ↦ jumpThresh N ω α ((st ω).count α) := fun α ↦
      measurable_countable_comp ((measurable_pi_apply α).comp hc) (fun ω c ↦ jumpThresh N ω α c)
        fun c ↦ ((measurable_arrival (fun k ↦ measurable_pi_apply k) (c + 1)).comp
          (measurable_pi_apply α)).div_const _
    have hCumul : ∀ (α : Fin M) {Δ : PoissonOmega M → ℝ≥0} (hΔ : Measurable Δ),
        Measurable fun ω ↦ jumpCumulAlong sys N (st ω) α (Δ ω) := fun α {Δ} hΔ ↦
      ((measurable_pi_apply α).comp hl).add (continuous_real_toNNReal.measurable.comp
        (measurable_countable_comp hc
          (fun ω c ↦ ∫ r in (0 : ℝ)..(Δ ω : ℝ), rateAlong sys (jumpConc sys N c) (st ω).slow α r)
          fun c ↦ (continuous_integral_rateAlong sys (jumpConc sys N c) α).measurable.comp
            (hs.prodMk hΔ)))
    have hwChan : ∀ α : Fin M, Measurable fun ω ↦ jumpWaitChan sys N ω (st ω) α := fun α ↦ by
      refine measurable_of_Iic fun b ↦ ?_
      cases b using WithTop.recTopCoe with
      | top => simp
      | coe q =>
        have heq : (fun ω ↦ jumpWaitChan sys N ω (st ω) α) ⁻¹' Set.Iic (q : WithTop ℝ≥0) =
            {ω | jumpThresh N ω α ((st ω).count α) ≤ jumpCumulAlong sys N (st ω) α q} := by
          ext ω; exact jumpWaitChan_le_coe_iff sys N ω (st ω) α q
        rw [heq]
        exact measurableSet_le (hThresh α) (hCumul α measurable_const)
    have hwMin : Measurable fun ω ↦ jumpWaitMin sys N ω (st ω) := by
      refine measurable_of_Iic fun b ↦ ?_
      cases b using WithTop.recTopCoe with
      | top => simp
      | coe q =>
        by_cases hM : 0 < M
        · have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          have heq : (fun ω ↦ jumpWaitMin sys N ω (st ω)) ⁻¹' Set.Iic (q : WithTop ℝ≥0) =
              ⋃ α : Fin M, (fun ω ↦ jumpWaitChan sys N ω (st ω) α) ⁻¹'
                Set.Iic (q : WithTop ℝ≥0) := by
            ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, jumpWaitMin_eq,
              ← Finset.inf'_eq_inf hne, Finset.inf'_le_iff]
            exact ⟨fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ⟨α, Finset.mem_univ α, hα⟩⟩
          rw [heq]
          exact MeasurableSet.iUnion fun α ↦ hwChan α measurableSet_Iic
        · have : IsEmpty (Fin M) := ⟨fun i ↦ hM (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
          have heq : (fun ω ↦ jumpWaitMin sys N ω (st ω)) ⁻¹' Set.Iic (q : WithTop ℝ≥0) = ∅ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
              jumpWaitMin_eq, Finset.univ_eq_empty, Finset.inf_empty]
            exact not_le_of_gt (WithTop.coe_lt_top q)
          rw [heq]
          exact MeasurableSet.empty
    have hTop : MeasurableSet {ω | (st ω).time = ⊤ ∨ jumpWaitMin sys N ω (st ω) = ⊤} :=
      (ht (measurableSet_singleton ⊤)).union (hwMin (measurableSet_singleton ⊤))
    have hΔ₀ : Measurable fun ω ↦ (jumpWaitMin sys N ω (st ω)).untopD 0 := hwMin.untopD 0
    have hf := fun ω ↦ pdmpJumpStep_fields sys N ω (st ω); dsimp only at hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (fun ω ↦ (pdmpJumpState sys N ω (n + 1)).time) = _ from
          funext fun ω ↦ (pdmpJumpState_succ sys N ω n).symm ▸ (hf ω).1]
      exact Measurable.ite hTop measurable_const ((ht.untopD 0).add hΔ₀).withTop_coe
    · rw [show (fun ω ↦ (pdmpJumpState sys N ω (n + 1)).count) = _ from
          funext fun ω ↦ (pdmpJumpState_succ sys N ω n).symm ▸ (hf ω).2.1]
      exact Measurable.ite hTop hc (measurable_pi_iff.mpr fun α ↦
        Measurable.ite (measurableSet_eq_fun (hwChan α) hwMin)
          (((measurable_pi_apply α).comp hc).add measurable_const)
            ((measurable_pi_apply α).comp hc))
    · rw [show (fun ω ↦ (pdmpJumpState sys N ω (n + 1)).slow) = _ from
          funext fun ω ↦ (pdmpJumpState_succ sys N ω n).symm ▸ (hf ω).2.2.1]
      exact Measurable.ite hTop hs (measurable_countable_comp hc
        (fun ω c ↦ odeFlow sys (jumpConc sys N c)
          (st ω).slow ((jumpWaitMin sys N ω (st ω)).untopD 0))
        fun c ↦ (continuous_odeFlow sys).measurable.comp
          ((measurable_const (a := jumpConc sys N c)).prodMk (hs.prodMk hΔ₀)))
    · rw [show (fun ω ↦ (pdmpJumpState sys N ω (n + 1)).cumul) = _ from
          funext fun ω ↦ (pdmpJumpState_succ sys N ω n).symm ▸ (hf ω).2.2.2]
      exact Measurable.ite hTop hl (measurable_pi_iff.mpr fun α ↦ hCumul α hΔ₀)

private def shiftIso (a b : ℝ) : ℝ ≃o ℝ where
  toFun x := x - a + b
  invFun y := y - b + a
  left_inv x := by ring
  right_inv y := by ring
  map_rel_iff' := by simp

private def segIso (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) : ℝ ≃o ℝ where
  toFun x := a₂ + (b₂ - a₂) / (b₁ - a₁) * (x - a₁)
  invFun y := a₁ + (b₁ - a₁) / (b₂ - a₂) * (y - a₂)
  left_inv x := by
    have h1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h₁.ne'
    have h2 : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h₂.ne'
    dsimp only; field_simp [h1, h2]; ring
  right_inv y := by
    have h1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h₁.ne'
    have h2 : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h₂.ne'
    dsimp only; field_simp [h1, h2]; ring
  map_rel_iff' {x y} := by
    have hm : 0 < (b₂ - a₂) / (b₁ - a₁) := div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)
    change a₂ + (b₂ - a₂) / (b₁ - a₁) * (x - a₁) ≤ a₂ + (b₂ - a₂) / (b₁ - a₁) * (y - a₁) ↔ x ≤ y
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hm, sub_le_sub_iff_right]

private lemma abs_segIso_sub_le {a₁ b₁ a₂ b₂ x : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hax : a₁ ≤ x) (hxb : x ≤ b₁) :
    |segIso a₁ b₁ a₂ b₂ h₁ h₂ x - x| ≤ max |a₂ - a₁| |b₂ - b₁| := by
  have hne : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h₁.ne'
  have hcomb : segIso a₁ b₁ a₂ b₂ h₁ h₂ x - x =
      ((b₁ - x) / (b₁ - a₁)) * (a₂ - a₁) + ((x - a₁) / (b₁ - a₁)) * (b₂ - b₁) := by
    change a₂ + (b₂ - a₂) / (b₁ - a₁) * (x - a₁) - x = _; field_simp [hne]; ring
  have h1 : 0 ≤ (b₁ - x) / (b₁ - a₁) := div_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr h₁).le
  have h2 : 0 ≤ (x - a₁) / (b₁ - a₁) := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr h₁).le
  have hsum : (b₁ - x) / (b₁ - a₁) + (x - a₁) / (b₁ - a₁) = 1 := by field_simp [hne]; ring
  rw [hcomb]
  calc |((b₁ - x) / (b₁ - a₁)) * (a₂ - a₁) + ((x - a₁) / (b₁ - a₁)) * (b₂ - b₁)|
      ≤ |((b₁ - x) / (b₁ - a₁)) * (a₂ - a₁)| + |((x - a₁) / (b₁ - a₁)) * (b₂ - b₁)| :=
        abs_add_le _ _
    _ = ((b₁ - x) / (b₁ - a₁)) * |a₂ - a₁| + ((x - a₁) / (b₁ - a₁)) * |b₂ - b₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ ((b₁ - x) / (b₁ - a₁)) * max |a₂ - a₁| |b₂ - b₁| +
          ((x - a₁) / (b₁ - a₁)) * max |a₂ - a₁| |b₂ - b₁| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
    _ = max |a₂ - a₁| |b₂ - b₁| := by rw [← add_mul, hsum, one_mul]

private def glueOrderIso (e₁ e₂ : ℝ ≃o ℝ) (c₁ c₂ : ℝ)
    (h₁ : e₁ c₁ = c₂) (h₂ : e₂ c₁ = c₂) : ℝ ≃o ℝ where
  toFun x := if x ≤ c₁ then e₁ x else e₂ x
  invFun y := if y ≤ c₂ then e₁.symm y else e₂.symm y
  left_inv x := by
    dsimp only; split_ifs with h1 h2 h2
    · exact e₁.symm_apply_apply x
    · exact (h2 (h₁ ▸ e₁.monotone h1)).elim
    · exact (h1 (e₂.le_iff_le.mp (h2.trans h₂.symm.le))).elim
    · exact e₂.symm_apply_apply x
  right_inv y := by
    dsimp only; split_ifs with h1 h2 h2
    · exact e₁.apply_symm_apply y
    · exact (h2 (e₁.le_iff_le.mp (by rw [e₁.apply_symm_apply, h₁]; exact h1))).elim
    · exact (h1 (by simpa [e₂.apply_symm_apply, h₂] using e₂.monotone h2)).elim
    · exact e₂.apply_symm_apply y
  map_rel_iff' {x y} := by
    change (if x ≤ c₁ then e₁ x else e₂ x) ≤ (if y ≤ c₁ then e₁ y else e₂ y) ↔ x ≤ y
    split_ifs with hx hy hy
    · exact e₁.le_iff_le
    · exact iff_of_true ((e₁.monotone hx).trans (h₁ ▸ h₂ ▸ e₂.monotone (not_le.mp hy).le))
        (hx.trans (not_le.mp hy).le)
    · exact iff_of_false (not_le_of_gt ((e₁.monotone hy).trans_lt (h₁ ▸ h₂ ▸ e₂.lt_iff_lt.mpr
        (not_le.mp hx)))) (fun h ↦ hx (h.trans hy))
    · exact e₂.le_iff_le

private abbrev lastFin (r : ℕ) : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩

private def pwRealIso : (r : ℕ) → (t s : Fin (r + 1) → ℝ) → StrictMono t → StrictMono s →
    { e : ℝ ≃o ℝ // (∀ k : Fin (r + 1), e (t k) = s k) ∧
      (∀ x : ℝ, t 0 ≤ x → |e x - x| ≤
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (r + 1) ↦ |s k - t k|)) }
  | 0, t, s, _, _ =>
    ⟨shiftIso (t 0) (s 0), fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; simp [shiftIso],
      fun x _ ↦ by
        rw [show shiftIso (t 0) (s 0) x - x = s 0 - t 0 by dsimp [shiftIso]; ring]
        exact Finset.le_sup' (fun k : Fin 1 ↦ |s k - t k|) (Finset.mem_univ 0)⟩
  | r + 1, t, s, ht, hs => by
    let m := (lastFin r).castSucc; let l := lastFin (r + 1)
    have htm : t m < t l := ht (@Fin.castSucc_lt_succ (r + 1) (lastFin r))
    have hsm : s m < s l := hs (@Fin.castSucc_lt_succ (r + 1) (lastFin r))
    let ih := pwRealIso r (t ∘ Fin.castSucc) (s ∘ Fin.castSucc)
      (ht.comp Fin.strictMono_castSucc) (hs.comp Fin.strictMono_castSucc)
    let eSeg := segIso (t m) (t l) (s m) (s l) htm hsm
    let eShift := shiftIso (t l) (s l)
    have hSegR : eSeg (t l) = s l := by
      change s m + (s l - s m) / (t l - t m) * (t l - t m) = s l
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr htm.ne'), add_sub_cancel]
    let e₂ := glueOrderIso eSeg eShift (t l) (s l) hSegR (by simp [eShift, shiftIso])
    have he₂L : e₂ (t m) = s m := by
      change (if t m ≤ t l then eSeg (t m) else eShift (t m)) = s m
      rw [ite_eq_left_iff.mpr fun h ↦ (h htm.le).elim]
      change s m + (s l - s m) / (t l - t m) * (t m - t m) = s m
      simp
    let e := glueOrderIso ih.1 e₂ (t m) (s m) (ih.2.1 (lastFin r)) he₂L
    refine ⟨e, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change (if t l ≤ t m then ih.1 (t l) else e₂ (t l)) = s l
        rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt htm h).elim]
        change (if t l ≤ t l then eSeg (t l) else eShift (t l)) = s l
        rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]; exact hSegR
      · have hle : t j.castSucc ≤ t m :=
          ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
        change (if t j.castSucc ≤ t m then ih.1 (t j.castSucc) else e₂ (t j.castSucc)) =
          s j.castSucc
        rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]; exact ih.2.1 j
    · intro x hx0
      change |(if x ≤ t m then ih.1 x else e₂ x) - x| ≤ _; split_ifs with hxm
      · exact (ih.2.2 x hx0).trans (Finset.sup'_le _ _ fun j _ ↦
          Finset.le_sup' (fun k : Fin (r + 2) ↦ |s k - t k|) (Finset.mem_univ j.castSucc))
      · change |(if x ≤ t l then eSeg x else eShift x) - x| ≤ _; split_ifs with hxl
        · exact (abs_segIso_sub_le htm hsm (lt_of_not_ge hxm).le hxl).trans (max_le
            (Finset.le_sup' (fun k : Fin (r + 2) ↦ |s k - t k|) (Finset.mem_univ m))
            (Finset.le_sup' (fun k : Fin (r + 2) ↦ |s k - t k|) (Finset.mem_univ l)))
        · rw [show eShift x - x = s l - t l by dsimp [eShift, shiftIso]; ring]
          exact Finset.le_sup' (fun k : Fin (r + 2) ↦ |s k - t k|) (Finset.mem_univ l)

/-- Piecewise-linear order isomorphism on $\mathbb{R}_{\ge 0}$ sending grid `t` to grid `s`. -/
def pwLinTimeChange (r : ℕ) (t s : Fin (r + 1) → ℝ≥0)
    (ht : StrictMono t) (hs : StrictMono s) (ht0 : t 0 = 0) (hs0 : s 0 = 0) :
    ProbabilityTheory.SkorokhodSpace.TimeChange :=
  let e := pwRealIso r (fun k ↦ (t k : ℝ)) (fun k ↦ (s k : ℝ))
    (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)) (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hs h))
  have h0 : e.1 0 = 0 := by
    have ht0' : (t 0 : ℝ) = 0 := by rw [ht0, NNReal.coe_zero]
    have hs0' : (s 0 : ℝ) = 0 := by rw [hs0, NNReal.coe_zero]
    calc e.1 0 = e.1 (t 0 : ℝ) := congrArg e.1 ht0'.symm
      _ = (s 0 : ℝ) := e.2.1 0
      _ = 0 := hs0'
  { toFun x := ⟨e.1 x, h0 ▸ e.1.monotone x.2⟩
    invFun y := ⟨e.1.symm y, e.1.le_iff_le.mp (by rw [e.1.apply_symm_apply, h0]; exact y.2)⟩
    left_inv x := Subtype.ext (e.1.symm_apply_apply x.1)
    right_inv y := Subtype.ext (e.1.apply_symm_apply y.1)
    map_rel_iff' := e.1.le_iff_le }

/-- `pwLinTimeChange` maps each grid node `t k` to `s k`. -/
theorem pwLinTimeChange_apply_fin (r : ℕ) (t s : Fin (r + 1) → ℝ≥0)
    (ht : StrictMono t) (hs : StrictMono s) (ht0 : t 0 = 0) (hs0 : s 0 = 0) (k : Fin (r + 1)) :
    pwLinTimeChange r t s ht hs ht0 hs0 (t k) = s k :=
  Subtype.ext ((pwRealIso r (fun i ↦ (t i : ℝ)) (fun i ↦ (s i : ℝ))
    (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)) (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hs h))).2.1 k)

/-- Distortion bound for `pwLinTimeChange` in terms of the maximum node displacement. -/
theorem timeDistortion_pwLinTimeChange_le (r : ℕ) (t s : Fin (r + 1) → ℝ≥0)
    (ht : StrictMono t) (hs : StrictMono s) (ht0 : t 0 = 0) (hs0 : s 0 = 0) (T : ℝ≥0) :
    ProbabilityTheory.SkorokhodSpace.timeDistortion (pwLinTimeChange r t s ht hs ht0 hs0) T ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (r + 1) ↦ |(s k : ℝ) - (t k : ℝ)|) :=
  ciSup_le fun x ↦ (pwRealIso r (fun i ↦ (t i : ℝ)) (fun i ↦ (s i : ℝ))
    (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)) (fun _ _ h ↦ NNReal.coe_lt_coe.mpr (hs h))).2.2
    x.1 (by rw [ht0, NNReal.coe_zero]; exact x.1.2)

private def truncSlowFun {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (c : Fin (r + 1) → (Fin M → ℕ)) : ℕ → ℝ≥0 → Fin m → ℝ
  | 0, t => odeFlow sys (jumpConc sys N (c 0)) sys.initSlow t
  | k + 1, t =>
    if h : k + 1 ≤ r then
      let τk := τ ⟨k + 1, Nat.lt_succ_of_le h⟩
      if t ≤ τk then truncSlowFun sys N r τ c k t
      else odeFlow sys (jumpConc sys N (c ⟨k + 1, Nat.lt_succ_of_le h⟩))
        (truncSlowFun sys N r τ c k τk) (t - τk)
    else truncSlowFun sys N r τ c k t

private lemma truncSlowFun_zero {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (c : Fin (r + 1) → (Fin M → ℕ)) (t : ℝ≥0) :
    truncSlowFun sys N r τ c 0 t = odeFlow sys (jumpConc sys N (c 0)) sys.initSlow t := rfl

private lemma truncSlowFun_succ {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (c : Fin (r + 1) → (Fin M → ℕ)) (k : ℕ) (t : ℝ≥0) :
    truncSlowFun sys N r τ c (k + 1) t =
      if h : k + 1 ≤ r then
        let τk := τ ⟨k + 1, Nat.lt_succ_of_le h⟩
        if t ≤ τk then truncSlowFun sys N r τ c k t
        else odeFlow sys (jumpConc sys N (c ⟨k + 1, Nat.lt_succ_of_le h⟩))
          (truncSlowFun sys N r τ c k τk) (t - τk)
      else truncSlowFun sys N r τ c k t := rfl

private lemma truncSlowFun_eq_of_le {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (hτ0 : τ 0 = 0) (c : Fin (r + 1) → (Fin M → ℕ))
    (k : ℕ) (hk : k ≤ r) {t : ℝ≥0} (ht : τ ⟨k, Nat.lt_succ_of_le hk⟩ ≤ t) :
    truncSlowFun sys N r τ c k t =
      odeFlow sys (jumpConc sys N (c ⟨k, Nat.lt_succ_of_le hk⟩))
        (truncSlowFun sys N r τ c k (τ ⟨k, Nat.lt_succ_of_le hk⟩))
        (t - τ ⟨k, Nat.lt_succ_of_le hk⟩) := by
  cases k with
  | zero =>
    have hfin : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
    rw [hfin, hτ0, tsub_zero, truncSlowFun_zero, truncSlowFun_zero, odeFlow_zero]
  | succ k =>
    have hnode : truncSlowFun sys N r τ c (k + 1) (τ ⟨k + 1, Nat.lt_succ_of_le hk⟩) =
        truncSlowFun sys N r τ c k (τ ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
      rw [truncSlowFun_succ]; simp only [hk, ↓reduceDIte, le_refl, ↓reduceIte]
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [hnode, tsub_self, odeFlow_zero]
    · rw [truncSlowFun_succ]; simp only [hk, ↓reduceDIte, not_le_of_gt hlt, ↓reduceIte]
      rw [hnode]

private lemma continuous_truncSlowFun {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (k : ℕ) :
    Continuous fun p : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} × ℝ≥0 ↦
      truncSlowFun sys N r p.1.1 c k p.2 := by
  induction k with
  | zero =>
    exact (continuous_odeFlow sys).comp
      ((continuous_const (y := jumpConc sys N (c 0))).prodMk
        ((continuous_const (y := sys.initSlow)).prodMk continuous_snd))
  | succ k ih =>
    by_cases hk : k + 1 ≤ r
    · let idx : Fin (r + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hfun : (fun p : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} × ℝ≥0 ↦
          truncSlowFun sys N r p.1.1 c (k + 1) p.2) = fun p ↦
          if p.2 ≤ p.1.1 idx then truncSlowFun sys N r p.1.1 c k p.2
          else odeFlow sys (jumpConc sys N (c idx))
            (truncSlowFun sys N r p.1.1 c k (p.1.1 idx)) (p.2 - p.1.1 idx) :=
        funext fun p ↦ by rw [truncSlowFun_succ]; simp only [hk, ↓reduceDIte, idx]
      have hτk : Continuous fun p : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} × ℝ≥0 ↦
          p.1.1 idx := (continuous_apply idx).comp (continuous_subtype_val.comp continuous_fst)
      rw [hfun]; refine Continuous.if_le ih ?_ continuous_snd hτk fun p hp ↦ ?_
      · exact (continuous_odeFlow sys).comp
          ((continuous_const (y := jumpConc sys N (c idx))).prodMk
            ((ih.comp (continuous_fst.prodMk hτk)).prodMk (continuous_snd.sub hτk)))
      · change p.2 = p.1.1 idx at hp; rw [hp, tsub_self, odeFlow_zero]
    · have hfun : (fun p : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} × ℝ≥0 ↦
          truncSlowFun sys N r p.1.1 c (k + 1) p.2) = fun p ↦
          truncSlowFun sys N r p.1.1 c k p.2 :=
        funext fun p ↦ by rw [truncSlowFun_succ]; simp only [hk, ↓reduceDIte]
      rw [hfun]; exact ih

private lemma truncSlowFun_const_of_lt {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (hτ : StrictMono τ) (c : Fin (r + 1) → (Fin M → ℕ))
    {m k : ℕ} (hmk : m ≤ k) (hkr : k ≤ r) {t : ℝ≥0}
    (ht : ∀ h : m + 1 ≤ r, t < τ ⟨m + 1, Nat.lt_succ_of_le h⟩) :
    truncSlowFun sys N r τ c k t = truncSlowFun sys N r τ c m t := by
  induction k with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmk; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · have hm1 : m + 1 ≤ r := by omega
      have hle : t ≤ τ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ :=
        (ht hm1).le.trans (hτ.monotone (Fin.mk_le_mk.mpr (by omega)))
      rw [truncSlowFun_succ]; simp only [hkr, ↓reduceDIte, hle, ↓reduceIte]
      exact ih (by omega) (by omega)

private lemma dite_le_of_mono {α : Type*} [Preorder α] {r : ℕ}
    {f : Fin (r + 1) → α} (hf : Monotone f) {topVal : α} (htop : ∀ i : Fin (r + 1), f i ≤ topVal)
    {a b : ℕ} (hab : a ≤ b) :
    (if h : a ≤ r then f ⟨a, Nat.lt_succ_of_le h⟩ else topVal) ≤
    (if h : b ≤ r then f ⟨b, Nat.lt_succ_of_le h⟩ else topVal) := by
  split_ifs with ha hb
  · exact hf hab
  · exact htop _
  · omega
  · exact le_rfl

private def truncDataOfTuple {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c) :
    PiecewisePdmpData sys N where
  τ n := if h : n ≤ r then (τ ⟨n, Nat.lt_succ_of_le h⟩ : WithTop ℝ≥0) else ⊤
  c n := if h : n ≤ r then c ⟨n, Nat.lt_succ_of_le h⟩ else c (lastFin r)
  u n := truncSlowFun sys N r τ c n (if h : n ≤ r then τ ⟨n, Nat.lt_succ_of_le h⟩ else 0)
  τ_zero := by simp [hτ0]
  τ_mono _ _ hab := dite_le_of_mono (fun _ _ h ↦ WithTop.coe_le_coe.mpr (hτ.monotone h))
    (fun _ ↦ le_top) hab
  τ_strict k hk := by
    have hk1 : k + 1 ≤ r := by
      by_contra hnot; simp only [hnot, ↓reduceDIte] at hk; exact hk rfl
    simp only [Nat.le_of_succ_le hk1, hk1, ↓reduceDIte, WithTop.coe_lt_coe]
    exact hτ (Nat.lt_succ_self k)
  τ_nonexp _ := ⟨r + 1, by
    have hnr : ¬ r + 1 ≤ r := by omega
    simp only [hnr, ↓reduceDIte]; exact WithTop.coe_lt_top _⟩
  c_zero := by simp [hc0]
  c_mono _ _ hab := dite_le_of_mono hc (fun i ↦ hc (Fin.le_last i)) hab
  u_zero := by simp [hτ0, truncSlowFun]
  u_succ k hk0 hk1 := by
    have hkr : k + 1 ≤ r := by
      by_contra hnot; simp only [hnot, ↓reduceDIte] at hk1; exact hk1 rfl
    have hkr0 : k ≤ r := Nat.le_of_succ_le hkr
    let τ₁ := τ ⟨k + 1, Nat.lt_succ_of_le hkr⟩
    simp only [hkr, hkr0, ↓reduceDIte]
    have hnode : truncSlowFun sys N r τ c (k + 1) τ₁ = truncSlowFun sys N r τ c k τ₁ := by
      rw [truncSlowFun_succ]; simp only [hkr, ↓reduceDIte, τ₁, le_refl, ↓reduceIte]
    exact hnode.trans (truncSlowFun_eq_of_le sys N r τ hτ0 c k hkr0
      (hτ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le)

private lemma pwIndex_truncDataOfTuple_comp {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ₁ τ₂ : Fin (r + 1) → ℝ≥0) (hτ₁0 : τ₁ 0 = 0) (hτ₁ : StrictMono τ₁)
    (hτ₂0 : τ₂ 0 = 0) (hτ₂ : StrictMono τ₂)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c) (u : ℝ≥0) :
    pwIndex (truncDataOfTuple sys N r τ₂ hτ₂0 hτ₂ c hc0 hc)
        (pwLinTimeChange r τ₁ τ₂ hτ₁ hτ₂ hτ₁0 hτ₂0 u) =
      pwIndex (truncDataOfTuple sys N r τ₁ hτ₁0 hτ₁ c hc0 hc) u := by
  let D₁ := truncDataOfTuple sys N r τ₁ hτ₁0 hτ₁ c hc0 hc
  let D₂ := truncDataOfTuple sys N r τ₂ hτ₂0 hτ₂ c hc0 hc
  let γ := pwLinTimeChange r τ₁ τ₂ hτ₁ hτ₂ hτ₁0 hτ₂0; let k := pwIndex D₁ u
  have hlo1 := pwTime_le D₁ u; have hhi1 := lt_pwTime_succ D₁ u
  have hkr : k ≤ r := by
    by_contra! hgt
    have htop : D₁.τ k = ⊤ := by simp only [D₁, truncDataOfTuple, not_le_of_gt hgt, ↓reduceDIte]
    rw [htop] at hlo1; cases hlo1
  have hlo1' : τ₁ ⟨k, Nat.lt_succ_of_le hkr⟩ ≤ u := WithTop.coe_le_coe.mp
    ((show D₁.τ k = (τ₁ ⟨k, Nat.lt_succ_of_le hkr⟩ : WithTop ℝ≥0) by
      simp only [D₁, truncDataOfTuple, hkr, ↓reduceDIte]) ▸ hlo1)
  have hlo2 : D₂.τ k ≤ (γ u : WithTop ℝ≥0) := by
    rw [show D₂.τ k = (τ₂ ⟨k, Nat.lt_succ_of_le hkr⟩ : WithTop ℝ≥0) by
        simp only [D₂, truncDataOfTuple, hkr, ↓reduceDIte],
      WithTop.coe_le_coe, ← pwLinTimeChange_apply_fin r τ₁ τ₂ hτ₁ hτ₂ hτ₁0 hτ₂0]
    exact γ.monotone hlo1'
  have hhi2 : (γ u : WithTop ℝ≥0) < D₂.τ (k + 1) := by
    by_cases hk1 : k + 1 ≤ r
    · have h1 : u < τ₁ ⟨k + 1, Nat.lt_succ_of_le hk1⟩ := WithTop.coe_lt_coe.mp
        ((show D₁.τ (k + 1) = (τ₁ ⟨k + 1, Nat.lt_succ_of_le hk1⟩ : WithTop ℝ≥0) by
          simp only [D₁, truncDataOfTuple, hk1, ↓reduceDIte]) ▸ hhi1)
      rw [show D₂.τ (k + 1) = (τ₂ ⟨k + 1, Nat.lt_succ_of_le hk1⟩ : WithTop ℝ≥0) by
          simp only [D₂, truncDataOfTuple, hk1, ↓reduceDIte],
        WithTop.coe_lt_coe, ← pwLinTimeChange_apply_fin r τ₁ τ₂ hτ₁ hτ₂ hτ₁0 hτ₂0]
      exact γ.strictMono h1
    · have htop : D₂.τ (k + 1) = ⊤ := by simp only [D₂, truncDataOfTuple, hk1, ↓reduceDIte]
      rw [htop]; exact WithTop.coe_lt_top _
  exact pwIndex_eq_of_mem D₂ hlo2 hhi2

private lemma pwSlow_truncDataOfTuple_eq {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (τ : Fin (r + 1) → ℝ≥0) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c) (t : ℝ≥0) :
    pwSlow (truncDataOfTuple sys N r τ hτ0 hτ c hc0 hc) t = truncSlowFun sys N r τ c r t := by
  let D := truncDataOfTuple sys N r τ hτ0 hτ c hc0 hc; let idx := pwIndex D t
  have hlo := pwTime_le D t; have hhi := lt_pwTime_succ D t
  have hir : idx ≤ r := by
    by_contra! hgt
    have htop : D.τ idx = ⊤ := by simp only [D, truncDataOfTuple, not_le_of_gt hgt, ↓reduceDIte]
    rw [htop] at hlo; cases hlo
  have hti : D.τ idx = (τ ⟨idx, Nat.lt_succ_of_le hir⟩ : WithTop ℝ≥0) := by
    simp only [D, truncDataOfTuple, hir, ↓reduceDIte]
  have ht_lt : ∀ h : idx + 1 ≤ r, t < τ ⟨idx + 1, Nat.lt_succ_of_le h⟩ := fun h ↦
    WithTop.coe_lt_coe.mp ((show D.τ (idx + 1) = (τ ⟨idx + 1, Nat.lt_succ_of_le h⟩ : WithTop ℝ≥0)
      by simp only [D, truncDataOfTuple, h, ↓reduceDIte]) ▸ hhi)
  rw [truncSlowFun_const_of_lt sys N r τ hτ c hir le_rfl ht_lt,
    truncSlowFun_eq_of_le sys N r τ hτ0 c idx hir (WithTop.coe_le_coe.mp (hti ▸ hlo)),
    pwSlow_eq_of_pwIndex D rfl (pwTime_ne_top D t)]
  have huntop : (D.τ idx).untop (pwTime_ne_top D t) = τ ⟨idx, Nat.lt_succ_of_le hir⟩ :=
    WithTop.coe_inj.mp ((WithTop.coe_untop _ (pwTime_ne_top D t)).trans hti)
  have hci : D.c idx = c ⟨idx, Nat.lt_succ_of_le hir⟩ := by
    simp only [D, truncDataOfTuple, hir, ↓reduceDIte]
  have hui : D.u idx = truncSlowFun sys N r τ c idx (τ ⟨idx, Nat.lt_succ_of_le hir⟩) := by
    simp only [D, truncDataOfTuple, hir, ↓reduceDIte]
  rw [huntop, hci, hui]

private lemma continuous_pwComp_truncData {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c)
    {E : Type*} [MetricSpace E] (F : (Fin M → ℕ) → E) :
    Continuous fun τ : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} ↦
      (⟨fun u ↦ F ((truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc).c
          (pwIndex (truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc) u)),
        isCadlag_comp_pwIndex (truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc)
          (fun k ↦ F ((truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc).c k))⟩ :
        ProbabilityTheory.SkorokhodSpace E) := by
  rw [continuous_iff_continuousAt]; intro τ₁
  rw [ContinuousAt, (ProbabilityTheory.SkorokhodSpace.nhds_hasBasis _).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε; rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun τ₂ hdist ↦ ⟨pwLinTimeChange r τ₂.1 τ₁.1 τ₂.2.2 τ₁.2.2 τ₂.2.1 τ₁.2.1, ?_⟩⟩
  have hdist_eq : ProbabilityTheory.SkorokhodSpace.distSupAt
      ⟨fun u ↦ F ((truncDataOfTuple sys N r τ₁.1 τ₁.2.1 τ₁.2.2 c hc0 hc).c
          (pwIndex (truncDataOfTuple sys N r τ₁.1 τ₁.2.1 τ₁.2.2 c hc0 hc) u)),
        isCadlag_comp_pwIndex (truncDataOfTuple sys N r τ₁.1 τ₁.2.1 τ₁.2.2 c hc0 hc)
          (fun k ↦ F ((truncDataOfTuple sys N r τ₁.1 τ₁.2.1 τ₁.2.2 c hc0 hc).c k))⟩
      ⟨fun u ↦ F ((truncDataOfTuple sys N r τ₂.1 τ₂.2.1 τ₂.2.2 c hc0 hc).c
          (pwIndex (truncDataOfTuple sys N r τ₂.1 τ₂.2.1 τ₂.2.2 c hc0 hc) u)),
        isCadlag_comp_pwIndex (truncDataOfTuple sys N r τ₂.1 τ₂.2.1 τ₂.2.2 c hc0 hc)
          (fun k ↦ F ((truncDataOfTuple sys N r τ₂.1 τ₂.2.1 τ₂.2.2 c hc0 hc).c k))⟩
      (pwLinTimeChange r τ₂.1 τ₁.1 τ₂.2.2 τ₁.2.2 τ₂.2.1 τ₁.2.1) T = 0 := by
    refine le_antisymm (ciSup_le fun u ↦ ?_) (Real.iSup_nonneg fun _ ↦ dist_nonneg)
    dsimp only [ProbabilityTheory.SkorokhodSpace.coe_mk]
    rw [pwIndex_truncDataOfTuple_comp sys N r τ₂.1 τ₁.1 τ₂.2.1 τ₂.2.2 τ₁.2.1 τ₁.2.2 c hc0 hc u.1,
      show (truncDataOfTuple sys N r τ₁.1 τ₁.2.1 τ₁.2.2 c hc0 hc).c =
        (truncDataOfTuple sys N r τ₂.1 τ₂.2.1 τ₂.2.2 c hc0 hc).c from rfl,
      dist_self]
  rw [ProbabilityTheory.SkorokhodSpace.skorokhodCostAt_def, hdist_eq, max_eq_left
    (ProbabilityTheory.SkorokhodSpace.timeDistortion_nonneg _ T)]
  refine (timeDistortion_pwLinTimeChange_le r τ₂.1 τ₁.1 τ₂.2.2 τ₁.2.2 τ₂.2.1 τ₁.2.1 T).trans_lt ?_
  rw [Finset.sup'_lt_iff]; intro k _
  have hk := (dist_le_pi_dist τ₂.1 τ₁.1 k).trans_lt hdist
  rwa [NNReal.dist_eq, abs_sub_comm] at hk

/-- Truncated piecewise PDMP trajectory determined by its first `r` jump times and counts. -/
def truncTraj {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c)
    (τ : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ}) : PdmpTrajectory sys :=
  piecewiseTrajectory (truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc)

/-- Continuity of `truncTraj` in the tuple of strictly increasing jump times `τ`. -/
theorem continuous_truncTraj {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c) :
    Continuous (truncTraj sys N r c hc0 hc) := by
  rw [PdmpTrajectory.isInducing_embed.continuous_iff]
  refine Continuous.prodMk (continuous_pi fun α ↦ ?_) (Continuous.prodMk ?_ ?_)
  · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous_iff]
    refine (continuous_pwComp_truncData sys N r c hc0 hc (fun k ↦ (k α : ℝ) / (N : ℝ))).congr
      fun τ ↦ ?_
    ext t; exact (piecewiseTrajectory_flux _ α t).symm
  · refine (continuous_pwComp_truncData sys N r c hc0 hc (jumpConc sys N)).congr fun τ ↦ ?_
    ext t i; exact congrFun (piecewiseTrajectory_conc _ t).symm i
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_truncSlowFun sys N r c r).congr fun p ↦
        (pwSlow_truncDataOfTuple_eq sys N r p.1.1 p.1.2.1 p.1.2.2 c hc0 hc p.2).symm.trans
          (piecewiseTrajectory_slow _ p.2).symm)

/-- A `PiecewisePdmpData` trajectory agrees on `[0, T]` with `truncTraj` whenever `D.τ r ≠ ⊤`
and `T < D.τ (r + 1)`. -/
theorem piecewiseTrajectory_agreeOn_truncTraj {M d m : ℕ} (sys : PdmpSystem M d m) (N r : ℕ)
    (D : PiecewisePdmpData sys N)
    (τ : {τ : Fin (r + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ})
    (c : Fin (r + 1) → (Fin M → ℕ)) (hc0 : c 0 = 0) (hc : Monotone c)
    (hτ : ∀ k : Fin (r + 1), D.τ k = (τ.1 k : WithTop ℝ≥0))
    (hc_eq : ∀ k : Fin (r + 1), D.c k = c k)
    {T : ℝ≥0} (hT : (T : WithTop ℝ≥0) < D.τ (r + 1)) :
    ∀ t ≤ T,
      (∀ α, (piecewiseTrajectory D).flux α t = (truncTraj sys N r c hc0 hc τ).flux α t) ∧
      (piecewiseTrajectory D).conc t = (truncTraj sys N r c hc0 hc τ).conc t ∧
      (piecewiseTrajectory D).slow t = (truncTraj sys N r c hc0 hc τ).slow t := by
  let Dt := truncDataOfTuple sys N r τ.1 τ.2.1 τ.2.2 c hc0 hc
  have hu_eq : ∀ (k : ℕ) (hk : k ≤ r), D.u k = Dt.u k := by
    intro k; induction k with
    | zero => intro _; rw [D.u_zero, Dt.u_zero]
    | succ k ih =>
      intro hk
      have hk0 : k ≤ r := Nat.le_of_succ_le hk
      have hne0 : D.τ k ≠ ⊤ := by rw [hτ ⟨k, Nat.lt_succ_of_le hk0⟩]; exact WithTop.coe_ne_top
      have hne1 : D.τ (k + 1) ≠ ⊤ := by
        rw [hτ ⟨k + 1, Nat.lt_succ_of_le hk⟩]; exact WithTop.coe_ne_top
      have hne0' : Dt.τ k ≠ ⊤ := by
        simp only [Dt, truncDataOfTuple, hk0, ↓reduceDIte]; exact WithTop.coe_ne_top
      have hne1' : Dt.τ (k + 1) ≠ ⊤ := by
        simp only [Dt, truncDataOfTuple, hk, ↓reduceDIte]; exact WithTop.coe_ne_top
      rw [D.u_succ k hne0 hne1, Dt.u_succ k hne0' hne1', ih hk0]
      have hc' : D.c k = Dt.c k := by
        simp only [Dt, truncDataOfTuple, hk0, ↓reduceDIte]; exact hc_eq ⟨k, Nat.lt_succ_of_le hk0⟩
      have ht0' : (D.τ k).untop hne0 = (Dt.τ k).untop hne0' := WithTop.coe_inj.mp (by
        rw [WithTop.coe_untop, WithTop.coe_untop, hτ ⟨k, Nat.lt_succ_of_le hk0⟩]
        simp only [Dt, truncDataOfTuple, hk0, ↓reduceDIte])
      have ht1' : (D.τ (k + 1)).untop hne1 = (Dt.τ (k + 1)).untop hne1' := WithTop.coe_inj.mp (by
        rw [WithTop.coe_untop, WithTop.coe_untop, hτ ⟨k + 1, Nat.lt_succ_of_le hk⟩]
        simp only [Dt, truncDataOfTuple, hk, ↓reduceDIte])
      rw [hc', ht0', ht1']
  intro t ht
  have ht_lt : (t : WithTop ℝ≥0) < D.τ (r + 1) := (WithTop.coe_le_coe.mpr ht).trans_lt hT
  have hidx_le : pwIndex D t ≤ r := by
    by_contra! hgt
    exact not_lt_of_ge ((D.τ_mono hgt).trans (pwTime_le D t)) ht_lt
  have hidx_eq : pwIndex Dt t = pwIndex D t := by
    refine pwIndex_eq_of_mem Dt ?_ ?_
    · have h1 : Dt.τ (pwIndex D t) = D.τ (pwIndex D t) := by
        simp only [Dt, truncDataOfTuple, hidx_le, ↓reduceDIte]
        exact (hτ ⟨pwIndex D t, Nat.lt_succ_of_le hidx_le⟩).symm
      rw [h1]; exact pwTime_le D t
    · by_cases hk1 : pwIndex D t + 1 ≤ r
      · have h2 : Dt.τ (pwIndex D t + 1) = D.τ (pwIndex D t + 1) := by
          simp only [Dt, truncDataOfTuple, hk1, ↓reduceDIte]
          exact (hτ ⟨pwIndex D t + 1, Nat.lt_succ_of_le hk1⟩).symm
        rw [h2]; exact lt_pwTime_succ D t
      · simp only [Dt, truncDataOfTuple, hk1, ↓reduceDIte]; exact WithTop.coe_lt_top _
  have hc_idx : D.c (pwIndex D t) = Dt.c (pwIndex Dt t) := by
    rw [hidx_eq]; simp only [Dt, truncDataOfTuple, hidx_le, ↓reduceDIte]
    exact hc_eq ⟨pwIndex D t, Nat.lt_succ_of_le hidx_le⟩
  refine ⟨fun α ↦ ?_, ?_, ?_⟩
  · rw [piecewiseTrajectory_flux, truncTraj, piecewiseTrajectory_flux,
      pwFlux_def, pwFlux_def, hc_idx]
  · rw [piecewiseTrajectory_conc, truncTraj, piecewiseTrajectory_conc,
      pwConc_def, pwConc_def, hc_idx]
  · rw [piecewiseTrajectory_slow, truncTraj, piecewiseTrajectory_slow,
      pwSlow_eq_of_pwIndex D rfl (pwTime_ne_top D t),
      pwSlow_eq_of_pwIndex Dt rfl (pwTime_ne_top Dt t), hc_idx, hu_eq _ hidx_le]
    have hτ_eq : (D.τ (pwIndex D t)).untop (pwTime_ne_top D t) =
        (Dt.τ (pwIndex Dt t)).untop (pwTime_ne_top Dt t) := WithTop.coe_inj.mp (by
      rw [WithTop.coe_untop, WithTop.coe_untop, hidx_eq, hτ ⟨pwIndex D t,
        Nat.lt_succ_of_le hidx_le⟩]
      simp only [Dt, truncDataOfTuple, hidx_le, ↓reduceDIte])
    rw [hτ_eq]
    exact congrArg (fun u ↦ odeFlow sys _ u _) (congrArg Dt.u hidx_eq.symm)

private lemma measurable_of_continuous_on_measurableSet {Ω Y X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set Ω} [DecidablePred (· ∈ U)] (hU : MeasurableSet U) (h : Ω → Y) (hh : Measurable h)
    {V : Set Y} (hUV : ∀ ω ∈ U, h ω ∈ V) (g : V → X) (hg : Continuous g) (x₀ : X) :
    Measurable fun ω ↦ if hω : ω ∈ U then g ⟨h ω, hUV ω hω⟩ else x₀ := by
  classical
  rw [BorelSpace.measurable_eq (α := X)]; refine measurable_generateFrom fun W hW ↦ ?_
  obtain ⟨W_Y, hW_Y, hpre⟩ := isOpen_induced_iff.mp (hW.preimage hg)
  have heq : (fun ω ↦ if hω : ω ∈ U then g ⟨h ω, hUV ω hω⟩ else x₀) ⁻¹' W =
      (U ∩ h ⁻¹' W_Y) ∪ (if x₀ ∈ W then Uᶜ else ∅) := by
    ext ω; rcases em (ω ∈ U) with hω | hω
    · have hmem : g ⟨h ω, hUV ω hω⟩ ∈ W ↔ h ω ∈ W_Y := by
        rw [← Set.mem_preimage, ← hpre]; rfl
      simp only [Set.mem_preimage, hω, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff, true_and]
      split_ifs <;> simp [hmem, hω]
    · simp only [Set.mem_preimage, hω, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff, false_and,
        false_or]
      split_ifs with hx0 <;> simp [hx0, hω]
  rw [heq]; refine (hU.inter (hh hW_Y.measurableSet)).union ?_
  split_ifs
  · exact hU.compl
  · exact MeasurableSet.empty

private def truncRank {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ) (ω : PoissonOmega M) : ℕ :=
  ((Finset.range (K + 1)).filter (fun k ↦ (pdmpJumpState sys N ω k).time ≠ ⊤)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), by simp⟩⟩

private lemma truncRank_le {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ) (ω : PoissonOmega M) :
    truncRank sys N K ω ≤ K :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

private lemma truncRank_time_ne_top {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ)
    (ω : PoissonOmega M) : (pdmpJumpState sys N ω (truncRank sys N K ω)).time ≠ ⊤ :=
  (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.range (K + 1)).filter (fun k ↦ (pdmpJumpState sys N ω k).time ≠ ⊤))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), by simp⟩⟩)).2

private lemma le_truncRank_of_ne_top {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ)
    (ω : PoissonOmega M) {k : ℕ} (hkK : k ≤ K) (ht : (pdmpJumpState sys N ω k).time ≠ ⊤) :
    k ≤ truncRank sys N K ω :=
  Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkK), ht⟩)

private lemma measurable_truncRank {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ) :
    Measurable (truncRank sys N K) := by
  refine measurable_of_Iic fun b ↦ ?_
  by_cases hb : K ≤ b
  · have heq : truncRank sys N K ⁻¹' Set.Iic b = Set.univ := by
      ext ω; simp [(truncRank_le sys N K ω).trans hb]
    rw [heq]; exact MeasurableSet.univ
  · have heq : truncRank sys N K ⁻¹' Set.Iic b =
        ⋂ k ∈ (Finset.Icc (b + 1) K : Set ℕ), {ω | (pdmpJumpState sys N ω k).time = ⊤} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Finset.mem_coe,
        Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
      · by_contra hne; exact absurd (le_truncRank_of_ne_top sys N K ω hk.2 hne |>.trans h)
          (by omega)
      · by_contra! hgt; exact truncRank_time_ne_top sys N K ω (h _ ⟨hgt, truncRank_le sys N K ω⟩)
    rw [heq]; exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurable_pdmpJumpState sys N k).1 (measurableSet_singleton ⊤)

private lemma fin_strictMono_of_lt_succ {r : ℕ} {f : Fin (r + 1) → ℝ≥0}
    (h : ∀ k (hk : k + 1 ≤ r), f ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ <
      f ⟨k + 1, Nat.lt_succ_of_le hk⟩) : StrictMono f := by
  intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero => rw [show b = ⟨a.1 + 1, by omega⟩ from Fin.ext (by omega)]; exact h a.1 (by omega)
  | succ d ih =>
    have hm : a < ⟨a.1 + d + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    rw [show b = ⟨a.1 + d + 1 + 1, by omega⟩ from Fin.ext (by omega)]
    exact (ih (b := ⟨a.1 + d + 1, by omega⟩) hm rfl).trans
      (h (a.1 + d + 1) (by omega))

private def truncCountOfTag {M : ℕ} (K : ℕ)
    (q : Fin (K + 1) × (Fin (K + 1) → Fin M → ℕ)) : Fin (q.1.1 + 1) → Fin M → ℕ :=
  fun k ↦ q.2 ⟨k.1,
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) (Nat.le_of_lt_succ q.1.2))⟩

private def truncTag {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ) (ω : PoissonOmega M) :
    Fin (K + 1) × (Fin (K + 1) → Fin M → ℕ) :=
  (⟨truncRank sys N K ω, Nat.lt_succ_of_le (truncRank_le sys N K ω)⟩,
    fun k ↦ (pdmpJumpState sys N ω k.1).count)

private lemma coe_untopD_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    ((a.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = a := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp ha; rfl

private lemma truncTuple_spec {M d m : ℕ} (sys : PdmpSystem M d m) {N K : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω) {r : ℕ}
    (hr : r ≤ truncRank sys N K ω) :
    (fun k : Fin (r + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0) 0 = 0 ∧
      StrictMono (fun k : Fin (r + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0) := by
  have hne : ∀ k : Fin (r + 1), (pdmpJumpState sys N ω k.1).time ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (truncRank_time_ne_top sys N K ω)
      (pdmpJumpState_time_mono sys N ω (Nat.le_trans (Nat.le_of_lt_succ k.2) hr))
  refine ⟨WithTop.coe_inj.mp ((coe_untopD_of_ne_top (hne 0)).trans (by simp)),
    fin_strictMono_of_lt_succ fun k hk ↦ ?_⟩
  rw [← WithTop.coe_lt_coe, coe_untopD_of_ne_top (hne _), coe_untopD_of_ne_top (hne _)]
  exact pdmpJumpState_time_strictMono_of_ne_top sys hN hω (hne ⟨k + 1, Nat.lt_succ_of_le hk⟩)

private def pdmpTruncPath {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ)
    (ω : PoissonOmega M) : PdmpTrajectory sys := by
  classical
  exact if h : 0 < N ∧ isGoodPoissonOmega ω then
    let q := truncTag sys N K ω
    truncTraj sys N q.1.1 (truncCountOfTag K q) (by simp [q, truncCountOfTag, truncTag])
      (fun _ _ hab ↦ pdmpJumpState_count_mono sys N ω hab)
      ⟨fun k : Fin (q.1.1 + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0,
        truncTuple_spec sys h.1 h.2 le_rfl⟩
  else zeroFluxTrajectory sys

private def cellTraj {M d m : ℕ} (sys : PdmpSystem M d m) {N K : ℕ} (hN : 0 < N)
    (q : Fin (K + 1) × (Fin (K + 1) → Fin M → ℕ)) (ω : PoissonOmega M) :
    PdmpTrajectory sys := by
  classical
  let c := truncCountOfTag K q
  exact if hc : c 0 = 0 ∧ Monotone c then
    if hU : ω ∈ ({ω | isGoodPoissonOmega ω} ∩ truncTag sys N K ⁻¹' {q}) then
      truncTraj sys N q.1.1 c hc.1 hc.2
        ⟨fun k : Fin (q.1.1 + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0,
          truncTuple_spec sys hN hU.1 (congrArg Fin.val (congrArg Prod.fst hU.2)).symm.le⟩
    else zeroFluxTrajectory sys
  else zeroFluxTrajectory sys

private lemma measurable_cellTraj {M d m : ℕ} (sys : PdmpSystem M d m) {N K : ℕ} (hN : 0 < N)
    (htag : Measurable (truncTag sys N K)) (q : Fin (K + 1) × (Fin (K + 1) → Fin M → ℕ)) :
    Measurable (cellTraj sys hN q) := by
  classical
  by_cases hc : truncCountOfTag K q 0 = 0 ∧ Monotone (truncCountOfTag K q)
  · have heq : cellTraj sys hN q = fun ω ↦
        if hU : ω ∈ ({ω | isGoodPoissonOmega ω} ∩ truncTag sys N K ⁻¹' {q}) then
          truncTraj sys N q.1.1 (truncCountOfTag K q) hc.1 hc.2
            ⟨fun k : Fin (q.1.1 + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0,
              truncTuple_spec sys hN hU.1 (congrArg Fin.val (congrArg Prod.fst hU.2)).symm.le⟩
        else zeroFluxTrajectory sys := by
      funext ω; rw [cellTraj]; simp only [hc, and_self, ↓reduceDIte]
    rw [heq]
    exact measurable_of_continuous_on_measurableSet
      ((measurableSet_isGoodPoissonOmega M).inter (htag (measurableSet_singleton q)))
      (fun ω (k : Fin (q.1.1 + 1)) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0)
      (measurable_pi_iff.mpr fun k ↦ (measurable_pdmpJumpState sys N k.1).1.untopD 0)
      (V := {τ : Fin (q.1.1 + 1) → ℝ≥0 | τ 0 = 0 ∧ StrictMono τ})
      (fun ω hU ↦ truncTuple_spec sys hN hU.1 (congrArg Fin.val (congrArg Prod.fst hU.2)).symm.le)
      (truncTraj sys N q.1.1 (truncCountOfTag K q) hc.1 hc.2)
      (continuous_truncTraj sys N q.1.1 (truncCountOfTag K q) hc.1 hc.2) (zeroFluxTrajectory sys)
  · have heq : cellTraj sys hN q = fun _ ↦ zeroFluxTrajectory sys := by
      funext ω; rw [cellTraj]; simp only [hc, ↓reduceDIte]
    rw [heq]; exact measurable_const

private lemma measurable_pdmpTruncPath {M d m : ℕ} (sys : PdmpSystem M d m) (N K : ℕ) :
    Measurable (pdmpTruncPath sys N K) := by
  classical
  by_cases hN : 0 < N
  · have hrankFin : Measurable (fun ω : PoissonOmega M ↦
        (⟨truncRank sys N K ω, Nat.lt_succ_of_le (truncRank_le sys N K ω)⟩ : Fin (K + 1))) := by
      intro S _
      have heq : (fun ω : PoissonOmega M ↦
          (⟨truncRank sys N K ω, Nat.lt_succ_of_le (truncRank_le sys N K ω)⟩ : Fin (K + 1))) ⁻¹' S =
          ⋃ i ∈ S, truncRank sys N K ⁻¹' {i.1} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨⟨truncRank sys N K ω, Nat.lt_succ_of_le (truncRank_le sys N K ω)⟩,
            h, rfl⟩,
          fun ⟨i, hi, heq⟩ ↦ (Fin.ext heq :
            (⟨truncRank sys N K ω, Nat.lt_succ_of_le (truncRank_le sys N K ω)⟩ :
              Fin (K + 1)) = i) ▸ hi⟩
      rw [heq]
      exact MeasurableSet.biUnion (Set.to_countable S) fun i _ ↦
        measurable_truncRank sys N K (measurableSet_singleton i.1)
    have htag : Measurable (truncTag sys N K) :=
      hrankFin.prodMk
        (measurable_pi_iff.mpr fun (k : Fin (K + 1)) ↦ (measurable_pdmpJumpState sys N k.1).2.1)
    have heq : pdmpTruncPath sys N K = fun ω ↦ cellTraj sys hN (truncTag sys N K ω) ω := by
      funext ω; rcases em (isGoodPoissonOmega ω) with hω | hω
      · have hc : truncCountOfTag K (truncTag sys N K ω) 0 = 0 ∧
            Monotone (truncCountOfTag K (truncTag sys N K ω)) :=
          ⟨by simp [truncCountOfTag, truncTag], fun _ _ hab ↦ pdmpJumpState_count_mono sys N ω hab⟩
        have hU : ω ∈ ({ω | isGoodPoissonOmega ω} ∩ truncTag sys N K ⁻¹' {truncTag sys N K ω}) :=
          ⟨hω, rfl⟩
        rw [pdmpTruncPath, cellTraj]
        simp only [hN, hω, and_self, ↓reduceDIte, hc, hU]
      · have hnot : ¬ (0 < N ∧ isGoodPoissonOmega ω) := fun h ↦ hω h.2
        rw [pdmpTruncPath, cellTraj]; simp only [hnot, ↓reduceDIte]
        split_ifs with hc hU
        · exact (hω hU.1).elim
        · rfl
        · rfl
    rw [heq]
    exact measurable_countable_comp htag (fun ω q ↦ cellTraj sys hN q ω)
      (measurable_cellTraj sys hN htag)
  · have heq : pdmpTruncPath sys N K = fun _ ↦ zeroFluxTrajectory sys := by
      funext ω; rw [pdmpTruncPath]; simp only [hN, false_and, ↓reduceDIte]
    rw [heq]; exact measurable_const

private lemma pdmpTruncPath_agreeOn {M d m : ℕ} (sys : PdmpSystem M d m) {N : ℕ}
    (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    {T : ℝ≥0} {N₀ K : ℕ} (hN₀ : (T : WithTop ℝ≥0) < (pdmpJumpState sys N ω N₀).time)
    (hNK : N₀ ≤ K) :
    ∀ t ≤ T,
      (∀ α, (pdmpTruncPath sys N K ω).flux α t = (pdmpSamplePath sys N ω).flux α t) ∧
      (pdmpTruncPath sys N K ω).conc t = (pdmpSamplePath sys N ω).conc t ∧
      (pdmpTruncPath sys N K ω).slow t = (pdmpSamplePath sys N ω).slow t := by
  classical
  let q := truncTag sys N K ω; let c := truncCountOfTag K q
  have hc0 : c 0 = 0 := by simp [c, q, truncCountOfTag, truncTag]
  have hc : Monotone c := fun _ _ hab ↦ pdmpJumpState_count_mono sys N ω hab
  let τ : {τ : Fin (q.1.1 + 1) → ℝ≥0 // τ 0 = 0 ∧ StrictMono τ} :=
    ⟨fun k : Fin (q.1.1 + 1) ↦ ((pdmpJumpState sys N ω k.1).time).untopD 0,
      truncTuple_spec sys hN hω le_rfl⟩
  let Dt := truncDataOfTuple sys N q.1.1 τ.1 τ.2.1 τ.2.2 c hc0 hc
  let Ds := sampleData sys hN hω
  have htrunc_eq : pdmpTruncPath sys N K ω = piecewiseTrajectory Dt := by
    rw [pdmpTruncPath]; simp only [hN, hω, and_self, ↓reduceDIte]; rfl
  have hτ_le : ∀ k (hk : k ≤ q.1.1), Dt.τ k = Ds.τ k := fun k hk ↦ by
    simp only [Dt, Ds, truncDataOfTuple, hk, ↓reduceDIte, sampleData_τ]
    exact coe_untopD_of_ne_top (ne_top_of_le_ne_top (truncRank_time_ne_top sys N K ω)
      (pdmpJumpState_time_mono sys N ω hk))
  have hc_le : ∀ k (hk : k ≤ q.1.1), Dt.c k = Ds.c k := fun k hk ↦ by
    simp only [Dt, Ds, truncDataOfTuple, hk, ↓reduceDIte]
    simp only [sampleData_c, c, q, truncCountOfTag, truncTag]
  have hu_eq : ∀ k (hk : k ≤ q.1.1), Dt.u k = Ds.u k := by
    intro k hk; induction k with
    | zero => exact Dt.u_zero.trans Ds.u_zero.symm
    | succ k ih =>
      have htk : Ds.τ k ≠ ⊤ := by
        rw [sampleData_τ]
        exact ne_top_of_le_ne_top (truncRank_time_ne_top sys N K ω)
          (pdmpJumpState_time_mono sys N ω (Nat.le_of_succ_le hk))
      have htk1 : Ds.τ (k + 1) ≠ ⊤ := by
        rw [sampleData_τ]
        exact ne_top_of_le_ne_top (truncRank_time_ne_top sys N K ω)
          (pdmpJumpState_time_mono sys N ω hk)
      have htk' : Dt.τ k ≠ ⊤ := (hτ_le k (Nat.le_of_succ_le hk)).symm ▸ htk
      have htk1' : Dt.τ (k + 1) ≠ ⊤ := (hτ_le (k + 1) hk).symm ▸ htk1
      rw [Dt.u_succ k htk' htk1', Ds.u_succ k htk htk1, ih (Nat.le_of_succ_le hk),
        hc_le k (Nat.le_of_succ_le hk)]
      have hu0 : (Dt.τ k).untop htk' = (Ds.τ k).untop htk :=
        WithTop.coe_inj.mp (by rw [WithTop.coe_untop, WithTop.coe_untop,
          hτ_le k (Nat.le_of_succ_le hk)])
      have hu1 : (Dt.τ (k + 1)).untop htk1' = (Ds.τ (k + 1)).untop htk1 :=
        WithTop.coe_inj.mp (by rw [WithTop.coe_untop, WithTop.coe_untop, hτ_le (k + 1) hk])
      rw [hu0, hu1]
  intro t htT; let idx := pwIndex Ds t
  have hlo_s : (pdmpJumpState sys N ω idx).time ≤ (t : WithTop ℝ≥0) := by
    simpa only [Ds, sampleData_τ] using pwTime_le Ds t
  have hlt_N₀ : (pdmpJumpState sys N ω idx).time < (pdmpJumpState sys N ω N₀).time :=
    hlo_s.trans_lt ((WithTop.coe_le_coe.mpr htT).trans_lt hN₀)
  have hidx_ne : (pdmpJumpState sys N ω idx).time ≠ ⊤ := ne_top_of_lt hlt_N₀
  have hidx_lt : idx < N₀ := by
    by_contra! hge; exact not_lt_of_ge (pdmpJumpState_time_mono sys N ω hge) hlt_N₀
  have hir : idx ≤ q.1.1 := le_truncRank_of_ne_top sys N K ω (hidx_lt.le.trans hNK) hidx_ne
  have hti : Dt.τ idx = Ds.τ idx := hτ_le idx hir
  have hhi_t : (t : WithTop ℝ≥0) < Dt.τ (idx + 1) := by
    by_cases hir1 : idx + 1 ≤ q.1.1
    · rw [hτ_le (idx + 1) hir1]; exact lt_pwTime_succ Ds t
    · have htop : Dt.τ (idx + 1) = ⊤ := by simp only [Dt, truncDataOfTuple, hir1, ↓reduceDIte]
      rw [htop]; exact WithTop.coe_lt_top _
  have hpwi : pwIndex Dt t = idx := pwIndex_eq_of_mem Dt (hti ▸ pwTime_le Ds t) hhi_t
  have hc_eq : Dt.c idx = Ds.c idx := hc_le idx hir
  rw [htrunc_eq, pdmpSamplePath_eq_piecewise sys hN hω]
  refine ⟨fun α ↦ ?_, ?_, ?_⟩
  · rw [piecewiseTrajectory_flux, piecewiseTrajectory_flux, pwFlux_eq, pwFlux_eq, hpwi, hc_eq]
  · rw [piecewiseTrajectory_conc, piecewiseTrajectory_conc, pwConc_eq, pwConc_eq, hpwi, hc_eq]
  · rw [piecewiseTrajectory_slow, piecewiseTrajectory_slow]
    have hdt_ne : Dt.τ idx ≠ ⊤ := hpwi ▸ pwTime_ne_top Dt t
    have hds_ne : Ds.τ idx ≠ ⊤ := pwTime_ne_top Ds t
    have h1 := pwSlow_eq_of_pwIndex Dt hpwi hdt_ne
    have h2 := pwSlow_eq_of_pwIndex Ds rfl hds_ne
    rw [h1, h2, hc_eq, hu_eq idx hir]
    have huntop : (Dt.τ idx).untop hdt_ne = (Ds.τ idx).untop hds_ne :=
      WithTop.coe_inj.mp (by rw [WithTop.coe_untop, WithTop.coe_untop, hti])
    rw [huntop]

private lemma tendsto_pdmpTruncPath {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) :
    Tendsto (fun K ↦ pdmpTruncPath sys N K ω) atTop (𝓝 (pdmpSamplePath sys N ω)) := by
  classical
  rcases em (0 < N ∧ isGoodPoissonOmega ω) with ⟨hN, hω⟩ | h
  · rw [PdmpTrajectory.isInducing_embed.tendsto_nhds_iff]
    change Tendsto (fun K ↦ ((pdmpTruncPath sys N K ω).flux,
        (pdmpTruncPath sys N K ω).conc, (pdmpTruncPath sys N K ω).slow))
      atTop (𝓝 ((pdmpSamplePath sys N ω).flux,
        (pdmpSamplePath sys N ω).conc, (pdmpSamplePath sys N ω).slow))
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun α : Fin M ↦ ?_)
      (Tendsto.prodMk_nhds ?_ ?_)
    · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
      refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
      obtain ⟨N₀, hN₀⟩ := pdmpJumpState_nonexplosion sys hN hω T
      exact eventually_atTop.mpr ⟨N₀, fun K hNK t ht ↦ by
        change dist ((pdmpTruncPath sys N K ω).flux α t) ((pdmpSamplePath sys N ω).flux α t) < ε
        rw [(pdmpTruncPath_agreeOn sys hN hω hN₀ hNK t ht).1 α, dist_self]; exact hε⟩
    · refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
      obtain ⟨N₀, hN₀⟩ := pdmpJumpState_nonexplosion sys hN hω T
      exact eventually_atTop.mpr ⟨N₀, fun K hNK t ht ↦ by
        rw [(pdmpTruncPath_agreeOn sys hN hω hN₀ hNK t ht).2.1, dist_self]; exact hε⟩
    · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K_cpt hK_cpt; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      rcases K_cpt.eq_empty_or_nonempty with rfl | _
      · simp
      · obtain ⟨T, hT⟩ := hK_cpt.bddAbove
        obtain ⟨N₀, hN₀⟩ := pdmpJumpState_nonexplosion sys hN hω T
        refine eventually_atTop.mpr ⟨N₀, fun K hNK t ht ↦ ?_⟩
        rw [(pdmpTruncPath_agreeOn sys hN hω hN₀ hNK t (hT ht)).2.2, dist_self]; exact hε
  · have heq : (fun K ↦ pdmpTruncPath sys N K ω) = fun _ ↦ pdmpSamplePath sys N ω := by
      funext K
      rw [pdmpTruncPath, pdmpSamplePath_eq_zeroFlux_of_not_good sys N h]
      simp only [h, ↓reduceDIte]
    rw [heq]; exact tendsto_const_nhds

/-- Metrizability of `PdmpTrajectory sys` induced by `PdmpTrajectory.embed`. -/
instance instMetrizableSpacePdmpTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) :
    TopologicalSpace.MetrizableSpace (PdmpTrajectory sys) := by
  have : TopologicalSpace.PseudoMetrizableSpace (ProbabilityTheory.SkorokhodSpace ℝ) :=
    UniformSpace.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)) :=
    UniformSpace.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace MonotoneCadlagHalfLine :=
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.pseudoMetrizableSpace
  obtain ⟨_, hV⟩ := (𝓤 (Fin m → ℝ)).exists_antitone_basis
  have : (𝓤 C(ℝ≥0, Fin m → ℝ)).IsCountablyGenerated :=
    ((CompactExhaustion.choice ℝ≥0).hasAntitoneBasis_compactConvergenceUniformity
      hV).isCountablyGenerated
  have : TopologicalSpace.PseudoMetrizableSpace C(ℝ≥0, Fin m → ℝ) :=
    UniformSpace.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (PdmpTrajectory sys) :=
    PdmpTrajectory.isInducing_embed.pseudoMetrizableSpace
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- Borel measurability of `pdmpSamplePath sys N : PoissonOmega M → PdmpTrajectory sys`. -/
theorem measurable_pdmpSamplePath {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) :
    Measurable (pdmpSamplePath sys N) :=
  measurable_of_tendsto_metrizable (measurable_pdmpTruncPath sys N)
    (tendsto_pi_nhds.mpr (tendsto_pdmpTruncPath sys N))

/-- Path-space probability law
$P^N = \mathbb{P} \circ (\omega \mapsto \mathrm{pdmpSamplePath}(\omega))^{-1}$ of the $N$-scaled
PDMP on `PdmpTrajectory sys`. -/
@[expose]
def pdmpLaw {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) : Measure (PdmpTrajectory sys) :=
  (poissonProductMeasure M).map (pdmpSamplePath sys N)

/-- Definitional expansion of `pdmpLaw`. -/
theorem pdmpLaw_def {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) :
    pdmpLaw sys N = (poissonProductMeasure M).map (pdmpSamplePath sys N) := rfl

/-- `pdmpLaw sys N` is a probability measure on `PdmpTrajectory sys`. -/
instance instIsProbabilityMeasurePdmpLaw {M d m : ℕ} (sys : PdmpSystem M d m) (N : ℕ) :
    IsProbabilityMeasure (pdmpLaw sys N) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pdmpSamplePath sys N).aemeasurable).mpr
    inferInstance

end SamplePathMeasAndLaw

/-! ### 4. Rate Clamping Localization -/

section ClampLocalization

/-- Clamped PDMP system obtained by replacing every reaction rate $\lambda_\alpha(x, u)$
with $\max(\varepsilon, \lambda_\alpha(x, u))$ and `rateBound` with $\max(\varepsilon, K)$. -/
@[expose]
def clampRateSystem {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    PdmpSystem M d m where
  stoich := sys.stoich
  rate := fun α x u ↦ max ε (sys.rate α x u)
  drift := sys.drift
  initConc := sys.initConc
  initSlow := sys.initSlow
  rateBound := max ε sys.rateBound
  growthBound := sys.growthBound
  lipschitzConst := sys.lipschitzConst
  rateBound_pos := lt_max_of_lt_left hε
  growthBound_pos := sys.growthBound_pos
  lipschitzConst_nonneg := sys.lipschitzConst_nonneg
  rate_nonneg := fun α x u ↦ le_max_of_le_left hε.le
  rate_le := fun α x u ↦ max_le_max le_rfl (sys.rate_le α x u)
  drift_growth := sys.drift_growth
  drift_lipschitz := sys.drift_lipschitz
  rate_lipschitz := fun α x₁ u₁ x₂ u₂ ↦ by
    have hmax : |max ε (sys.rate α x₁ u₁) - max ε (sys.rate α x₂ u₂)| ≤
        |sys.rate α x₁ u₁ - sys.rate α x₂ u₂| := by
      wlog h : sys.rate α x₂ u₂ ≤ sys.rate α x₁ u₁
      · simpa only [abs_sub_comm] using this sys hε α x₂ u₂ x₁ u₁ (le_of_not_ge h)
      have h1 : max ε (sys.rate α x₁ u₁) - max ε (sys.rate α x₂ u₂) ≤
          sys.rate α x₁ u₁ - sys.rate α x₂ u₂ :=
        sub_le_iff_le_add.mpr (max_le
          (by linarith [le_max_left ε (sys.rate α x₂ u₂)])
          (by linarith [le_max_right ε (sys.rate α x₂ u₂)]))
      exact (abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl h))).trans_le
        (h1.trans (le_abs_self _))
    exact hmax.trans (sys.rate_lipschitz α x₁ u₁ x₂ u₂)
  initConc_nonneg := sys.initConc_nonneg

@[simp] theorem clampRateSystem_stoich {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    (clampRateSystem sys hε).stoich = sys.stoich := rfl
@[simp] theorem clampRateSystem_rate {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε)
    (α : Fin M) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    (clampRateSystem sys hε).rate α x u = max ε (sys.rate α x u) := rfl
@[simp] theorem clampRateSystem_drift {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    (clampRateSystem sys hε).drift = sys.drift := rfl
@[simp] theorem clampRateSystem_initConc {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    (clampRateSystem sys hε).initConc = sys.initConc := rfl
@[simp] theorem clampRateSystem_initSlow {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    (clampRateSystem sys hε).initSlow = sys.initSlow := rfl
@[simp] theorem clampRateSystem_rateBound {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) : (clampRateSystem sys hε).rateBound = max ε sys.rateBound := rfl

/-- Canonical homeomorphism between trajectory spaces of PDMP systems sharing stoichiometry,
drift, and initial conditions. -/
@[expose]
def castTraj {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich) (hdrift : sys₁.drift = sys₂.drift)
    (hconc : sys₁.initConc = sys₂.initConc) (hslow : sys₁.initSlow = sys₂.initSlow) :
    PdmpTrajectory sys₁ ≃ₜ PdmpTrajectory sys₂ where
  toFun ω :=
    { flux := ω.flux, conc := ω.conc, slow := ω.slow
      conc_eq := fun t i ↦ by rw [← hconc, ← hstoich]; exact ω.conc_eq t i
      slow_eq := fun t j ↦ by rw [← hslow, ← hdrift]; exact ω.slow_eq t j }
  invFun ω :=
    { flux := ω.flux, conc := ω.conc, slow := ω.slow
      conc_eq := fun t i ↦ by rw [hconc, hstoich]; exact ω.conc_eq t i
      slow_eq := fun t j ↦ by rw [hslow, hdrift]; exact ω.slow_eq t j }
  left_inv ω := by cases ω; rfl
  right_inv ω := by cases ω; rfl
  continuous_toFun :=
    PdmpTrajectory.isInducing_embed.continuous_iff.mpr PdmpTrajectory.isInducing_embed.continuous
  continuous_invFun :=
    PdmpTrajectory.isInducing_embed.continuous_iff.mpr PdmpTrajectory.isInducing_embed.continuous

@[simp] theorem castTraj_flux {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich) (hdrift : sys₁.drift = sys₂.drift)
    (hconc : sys₁.initConc = sys₂.initConc) (hslow : sys₁.initSlow = sys₂.initSlow)
    (ω : PdmpTrajectory sys₁) : (castTraj hstoich hdrift hconc hslow ω).flux = ω.flux := rfl
@[simp] theorem castTraj_conc {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich) (hdrift : sys₁.drift = sys₂.drift)
    (hconc : sys₁.initConc = sys₂.initConc) (hslow : sys₁.initSlow = sys₂.initSlow)
    (ω : PdmpTrajectory sys₁) : (castTraj hstoich hdrift hconc hslow ω).conc = ω.conc := rfl
@[simp] theorem castTraj_slow {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich) (hdrift : sys₁.drift = sys₂.drift)
    (hconc : sys₁.initConc = sys₂.initConc) (hslow : sys₁.initSlow = sys₂.initSlow)
    (ω : PdmpTrajectory sys₁) : (castTraj hstoich hdrift hconc hslow ω).slow = ω.slow := rfl

/-- Canonical homeomorphism `PdmpTrajectory sys ≃ₜ PdmpTrajectory (clampRateSystem sys hε)`. -/
abbrev clampCastTraj {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ} (hε : 0 < ε) :
    PdmpTrajectory sys ≃ₜ PdmpTrajectory (clampRateSystem sys hε) :=
  castTraj rfl rfl rfl rfl

private lemma odeFlow_clampRateSystem {M d m : ℕ} (sys : PdmpSystem M d m) {ε : ℝ}
    (hε : 0 < ε) (x : Fin d → ℝ) (u₀ : Fin m → ℝ) :
    odeFlow (clampRateSystem sys hε) x u₀ = odeFlow sys x u₀ :=
  DFunLike.ext _ _ fun t ↦
    odeFlow_unique sys x u₀ (odeFlow (clampRateSystem sys hε) x u₀) t
      (fun s _ i ↦ odeFlow_eq_integral (clampRateSystem sys hε) x u₀ s i) le_rfl

private lemma jumpWaitMin_eq_of_cumul_eq {M d m : ℕ} (sA sB : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) {Δ₀ : ℝ≥0}
    (hwA : jumpWaitMin sA N ω st = (Δ₀ : WithTop ℝ≥0))
    (hq_eq : ∀ q ≤ Δ₀, ∀ α : Fin M,
      jumpCumulAlong sB N st α q = jumpCumulAlong sA N st α q) :
    jumpWaitMin sB N ω st = (Δ₀ : WithTop ℝ≥0) ∧
      ∀ α : Fin M, jumpWaitChan sB N ω st α = (Δ₀ : WithTop ℝ≥0) ↔
        jumpWaitChan sA N ω st α = (Δ₀ : WithTop ℝ≥0) := by
  have hgeA : ∀ α : Fin M, (Δ₀ : WithTop ℝ≥0) ≤ jumpWaitChan sA N ω st α := fun α ↦
    hwA ▸ Finset.inf_le (f := fun β ↦ jumpWaitChan sA N ω st β) (Finset.mem_univ α)
  have hge : ∀ α : Fin M, (Δ₀ : WithTop ℝ≥0) ≤ jumpWaitChan sB N ω st α := by
    intro α; by_contra! hlt
    cases hwB : jumpWaitChan sB N ω st α using WithTop.recTopCoe with
    | top => rw [hwB] at hlt; exact not_lt_of_ge le_top hlt
    | coe q =>
      have hq : q < Δ₀ := WithTop.coe_lt_coe.mp (hwB ▸ hlt)
      have hle1 : jumpThresh N ω α (st.count α) ≤ jumpCumulAlong sA N st α q :=
        hq_eq q hq.le α ▸ (jumpWaitChan_le_coe_iff sB N ω st α q).mp hwB.le
      exact not_lt_of_ge (WithTop.coe_le_coe.mp
        ((hgeA α).trans ((jumpWaitChan_le_coe_iff sA N ω st α q).mpr hle1))) hq
  have hiff : ∀ α : Fin M, jumpWaitChan sB N ω st α = (Δ₀ : WithTop ℝ≥0) ↔
      jumpWaitChan sA N ω st α = (Δ₀ : WithTop ℝ≥0) := fun α ↦
    ⟨fun hB ↦ le_antisymm ((jumpWaitChan_le_coe_iff sA N ω st α Δ₀).mpr
        (hq_eq Δ₀ le_rfl α ▸ (jumpWaitChan_le_coe_iff sB N ω st α Δ₀).mp hB.le)) (hgeA α),
      fun hA ↦ le_antisymm ((jumpWaitChan_le_coe_iff sB N ω st α Δ₀).mpr
        (hq_eq Δ₀ le_rfl α ▸ (jumpWaitChan_le_coe_iff sA N ω st α Δ₀).mp hA.le)) (hge α)⟩
  obtain ⟨α₀, hα₀⟩ := exists_min_chan_of_waitMin_coe sA N ω st hwA
  exact ⟨le_antisymm (Finset.inf_le_of_le (Finset.mem_univ α₀) ((hiff α₀).mpr hα₀).le)
    (Finset.le_inf fun α _ ↦ hge α), hiff⟩

private lemma jumpStep_eq_of_le_T {M d m : ℕ} (sA sB : PdmpSystem M d m) (N : ℕ)
    (ω : PoissonOmega M) (st : PdmpJumpState M m) (τ₀ T : ℝ≥0)
    (htime : st.time = (τ₀ : WithTop ℝ≥0))
    (hflow : ∀ Δ : ℝ≥0, odeFlow sB (jumpConc sB N st.count) st.slow Δ =
      odeFlow sA (jumpConc sA N st.count) st.slow Δ)
    (hleA : (pdmpJumpStep sA N ω st).time ≤ (T : WithTop ℝ≥0))
    (hcum : ∀ q : ℝ≥0, ((τ₀ + q : ℝ≥0) : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0)
        (min (pdmpJumpStep sA N ω st).time (pdmpJumpStep sB N ω st).time) →
      ∀ α : Fin M, jumpCumulAlong sB N st α q = jumpCumulAlong sA N st α q) :
    pdmpJumpStep sB N ω st = pdmpJumpStep sA N ω st := by
  have hwA_ne : jumpWaitMin sA N ω st ≠ ⊤ := fun htop ↦ by
    rw [pdmpJumpStep_of_waitMin_top sA N ω htime htop] at hleA; cases hleA
  obtain ⟨ΔA, hΔA⟩ := WithTop.ne_top_iff_exists.mp hwA_ne
  have htimeA : (pdmpJumpStep sA N ω st).time = ((τ₀ + ΔA : ℝ≥0) : WithTop ℝ≥0) := by
    rw [pdmpJumpStep_of_waitMin_coe sA N ω htime hΔA.symm]
  have hle_min : ((τ₀ + ΔA : ℝ≥0) : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0)
      (min (pdmpJumpStep sA N ω st).time (pdmpJumpStep sB N ω st).time) := by
    refine le_min (htimeA ▸ hleA) (le_min (htimeA ▸ le_rfl) ?_)
    cases hB : jumpWaitMin sB N ω st using WithTop.recTopCoe with
    | top => rw [pdmpJumpStep_of_waitMin_top sB N ω htime hB]; exact le_top
    | coe ΔB =>
      rw [pdmpJumpStep_of_waitMin_coe sB N ω htime hB]; by_contra! hlt
      have hBA : ΔB < ΔA := (add_lt_add_iff_left τ₀).mp (WithTop.coe_lt_coe.mp hlt)
      have hqB : ∀ q ≤ ΔB, ∀ α : Fin M,
          jumpCumulAlong sA N st α q = jumpCumulAlong sB N st α q := fun q hq α ↦
        (hcum q (le_min (le_trans (WithTop.coe_le_coe.mpr (add_le_add_right (hq.trans hBA.le) τ₀))
            (htimeA ▸ hleA))
          (le_min (htimeA ▸ WithTop.coe_le_coe.mpr (add_le_add_right (hq.trans hBA.le) τ₀))
            (by rw [pdmpJumpStep_of_waitMin_coe sB N ω htime hB, WithTop.coe_le_coe]
                exact add_le_add_right hq τ₀))) α).symm
      obtain ⟨hwA_eq, _⟩ := jumpWaitMin_eq_of_cumul_eq sB sA N ω st hB hqB
      exact absurd (WithTop.coe_inj.mp (hΔA.trans hwA_eq)) hBA.ne'
  have hqA : ∀ q ≤ ΔA, ∀ α : Fin M,
      jumpCumulAlong sB N st α q = jumpCumulAlong sA N st α q :=
    fun q hq ↦ hcum q (le_trans (WithTop.coe_le_coe.mpr (add_le_add_right hq τ₀)) hle_min)
  obtain ⟨hwB_eq, hiff⟩ := jumpWaitMin_eq_of_cumul_eq sA sB N ω st hΔA.symm hqA
  rw [pdmpJumpStep_of_waitMin_coe sB N ω htime hwB_eq,
    pdmpJumpStep_of_waitMin_coe sA N ω htime hΔA.symm]
  refine PdmpJumpState.ext rfl (funext fun α ↦ ?_) (hflow ΔA) (funext fun α ↦ hqA ΔA le_rfl α)
  simp only [hiff α]

private lemma pdmpSamplePath_clamp_agreeOn_aux {M d m : ℕ} (sys : PdmpSystem M d m)
    {N : ℕ} (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ k : ℕ, ∀ st : PdmpJumpState M m,
      pdmpJumpState sys N ω k = st →
      pdmpJumpState (clampRateSystem sys hε) N ω k = st →
      st.time ≤ (T : WithTop ℝ≥0) →
      ∀ r : ℝ≥0,
        (st.time + (r : WithTop ℝ≥0)) ≤ min (T : WithTop ℝ≥0)
          (min (pdmpJumpState sys N ω (k + 1)).time
            (pdmpJumpState (clampRateSystem sys hε) N ω (k + 1)).time) →
        ∀ α : Fin M, ε ≤ sys.rate α (jumpConc sys N st.count)
          (odeFlow sys (jumpConc sys N st.count) st.slow r)) :
    ∀ s : ℝ≥0, s ≤ T →
      (∀ α, (pdmpSamplePath (clampRateSystem sys hε) N ω).flux α s =
        (pdmpSamplePath sys N ω).flux α s) ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).conc s =
        (pdmpSamplePath sys N ω).conc s ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).slow s =
        (pdmpSamplePath sys N ω).slow s := by
  let sys' := clampRateSystem sys hε
  have hjump : ∀ k : ℕ,
      ((pdmpJumpState sys N ω k).time ≤ (T : WithTop ℝ≥0) ∨
        (pdmpJumpState sys' N ω k).time ≤ (T : WithTop ℝ≥0)) →
      pdmpJumpState sys' N ω k = pdmpJumpState sys N ω k := by
    intro k; induction k with
    | zero => intro _; simp [sys']
    | succ k ih =>
      intro hk1
      have hlt_k : (pdmpJumpState sys N ω k).time ≤ (T : WithTop ℝ≥0) ∨
          (pdmpJumpState sys' N ω k).time ≤ (T : WithTop ℝ≥0) := hk1.imp
        (fun h ↦ (pdmpJumpState_time_mono sys N ω (Nat.le_succ k)).trans h)
        (fun h ↦ (pdmpJumpState_time_mono sys' N ω (Nat.le_succ k)).trans h)
      have hst_eq := ih hlt_k; set st := pdmpJumpState sys N ω k
      have hst_le : st.time ≤ (T : WithTop ℝ≥0) := hlt_k.elim id (fun h ↦ hst_eq ▸ h)
      obtain ⟨τ₀, hτ₀⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hst_le)
      have hcum : ∀ q : ℝ≥0, ((τ₀ + q : ℝ≥0) : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0)
          (min (pdmpJumpStep sys N ω st).time (pdmpJumpStep sys' N ω st).time) →
          ∀ α : Fin M, jumpCumulAlong sys' N st α q = jumpCumulAlong sys N st α q := by
        intro q hq α
        have hconc_sys' : jumpConc sys' N st.count = jumpConc sys N st.count := rfl
        rw [jumpCumulAlong_eq, jumpCumulAlong_eq, hconc_sys', odeFlow_clampRateSystem sys hε]
        congr 2; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le q.coe_nonneg] at hr
        have hq' : ((τ₀ + q : ℝ≥0) : WithTop ℝ≥0) ≤ min (T : WithTop ℝ≥0)
            (min (pdmpJumpState sys N ω (k + 1)).time (pdmpJumpState sys' N ω (k + 1)).time) := by
          rw [pdmpJumpState_succ, pdmpJumpState_succ, hst_eq]; exact hq
        have hr_mem : (st.time + (r.toNNReal : WithTop ℝ≥0)) ≤ min (T : WithTop ℝ≥0)
            (min (pdmpJumpState sys N ω (k + 1)).time (pdmpJumpState sys' N ω (k + 1)).time) := by
          refine le_trans ?_ hq'
          rw [← hτ₀, ← WithTop.coe_add (a := τ₀) (b := r.toNNReal), WithTop.coe_le_coe]
          exact add_le_add_right (Real.toNNReal_le_iff_le_coe.mpr hr.2) τ₀
        exact max_eq_right (hseg k st rfl hst_eq hst_le r.toNNReal hr_mem α)
      rw [pdmpJumpState_succ, pdmpJumpState_succ, hst_eq]
      rcases hk1 with h1 | h1
      · exact jumpStep_eq_of_le_T sys sys' N ω st τ₀ T hτ₀.symm
          (fun Δ ↦ by
            rw [show jumpConc sys' N st.count = jumpConc sys N st.count from rfl]
            exact DFunLike.congr_fun (odeFlow_clampRateSystem sys hε _ _) Δ)
          (by rw [← pdmpJumpState_succ]; exact h1) hcum
      · exact (jumpStep_eq_of_le_T sys' sys N ω st τ₀ T hτ₀.symm
          (fun Δ ↦ by
            rw [show jumpConc sys' N st.count = jumpConc sys N st.count from rfl]
            exact (DFunLike.congr_fun (odeFlow_clampRateSystem sys hε _ _) Δ).symm)
          (by rw [← hst_eq, ← pdmpJumpState_succ]; exact h1)
          fun q hq α ↦ (hcum q (by simpa [min_comm] using hq) α).symm).symm
  intro s hsT; let D := sampleData sys hN hω; let k := pwIndex D s
  have hlo : (pdmpJumpState sys N ω k).time ≤ (s : WithTop ℝ≥0) := by
    simpa only [D, sampleData_τ] using pwTime_le D s
  have hhi : (s : WithTop ℝ≥0) < (pdmpJumpState sys N ω (k + 1)).time := by
    simpa only [D, sampleData_τ] using lt_pwTime_succ D s
  have hstk := hjump k (Or.inl (hlo.trans (WithTop.coe_le_coe.mpr hsT)))
  have hlo' : (pdmpJumpState sys' N ω k).time ≤ (s : WithTop ℝ≥0) := hstk ▸ hlo
  have hhi' : (s : WithTop ℝ≥0) < (pdmpJumpState sys' N ω (k + 1)).time := by
    by_contra! hle'; have hstk1 := hjump (k + 1) (Or.inr (hle'.trans (WithTop.coe_le_coe.mpr hsT)))
    rw [hstk1] at hle'; exact not_lt_of_ge hle' hhi
  have htk : (pdmpJumpState sys N ω k).time ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlo
  have htk' : (pdmpJumpState sys' N ω k).time ≠ ⊤ := hstk ▸ htk
  have hτ₀_le : (pdmpJumpState sys N ω k).time.untop htk ≤ s :=
    WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk).symm ▸ hlo)
  have hτ₀_le' : (pdmpJumpState sys' N ω k).time.untop htk' ≤ s :=
    WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htk').symm ▸ hlo')
  refine ⟨fun α ↦ ?_, ?_, ?_⟩
  · rw [pdmpSamplePath_flux_eq_of_mem sys' hN hω hlo' hhi' α,
      pdmpSamplePath_flux_eq_of_mem sys hN hω hlo hhi α, hstk]
  · ext i; rw [pdmpSamplePath_conc_eq_of_mem sys' hN hω hlo' hhi' i,
      pdmpSamplePath_conc_eq_of_mem sys hN hω hlo hhi i, hstk]; rfl
  · rw [pdmpSamplePath_slow_eq_of_mem sys' hN hω k htk' hτ₀_le' hhi'.le,
      pdmpSamplePath_slow_eq_of_mem sys hN hω k htk hτ₀_le hhi.le, odeFlow_clampRateSystem sys hε]
    have huntop : (pdmpJumpState sys' N ω k).time.untop htk' =
        (pdmpJumpState sys N ω k).time.untop htk :=
      WithTop.coe_inj.mp (by rw [WithTop.coe_untop, WithTop.coe_untop, hstk])
    rw [huntop, hstk]; rfl

private lemma rate_seg_ge_of_traj {M d m : ℕ} (sys sys_traj : PdmpSystem M d m)
    {N : ℕ} (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    (T : ℝ≥0) (ε : ℝ) (hstoich : sys_traj.stoich = sys.stoich)
    (hconc : sys_traj.initConc = sys.initConc)
    (hflow : ∀ x u₀, odeFlow sys_traj x u₀ = odeFlow sys x u₀)
    (hlow : ∀ α (s : ℝ≥0), s ≤ T →
      ε ≤ sys.rate α ((pdmpSamplePath sys_traj N ω).conc s) ((pdmpSamplePath sys_traj N ω).slow s))
    (k : ℕ) (st : PdmpJumpState M m) (hst : pdmpJumpState sys_traj N ω k = st)
    (hst_le : st.time ≤ (T : WithTop ℝ≥0))
    (r : ℝ≥0) (hr : (st.time + (r : WithTop ℝ≥0)) ≤ min (T : WithTop ℝ≥0)
      (pdmpJumpState sys_traj N ω (k + 1)).time) (α : Fin M) :
    ε ≤ sys.rate α (jumpConc sys N st.count)
      (odeFlow sys (jumpConc sys N st.count) st.slow r) := by
  have htk : (pdmpJumpState sys_traj N ω k).time ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (hst ▸ hst_le)
  obtain ⟨τ₀, hτ₀⟩ := WithTop.ne_top_iff_exists.mp htk
  have hst_time : st.time = (τ₀ : WithTop ℝ≥0) := hst ▸ hτ₀.symm
  have hr_le_T : τ₀ + r ≤ T := by
    have := hr.trans (min_le_left _ _); rwa [hst_time, ← WithTop.coe_add,
      WithTop.coe_le_coe] at this
  have hr_le_next : ((τ₀ + r : ℝ≥0) : WithTop ℝ≥0) ≤ (pdmpJumpState sys_traj N ω (k + 1)).time := by
    have := hr.trans (min_le_right _ _); rwa [hst_time, ← WithTop.coe_add] at this
  have hlt_next : (pdmpJumpState sys_traj N ω k).time < (pdmpJumpState sys_traj N ω (k +
    1)).time := by
    by_cases htop : (pdmpJumpState sys_traj N ω (k + 1)).time = ⊤
    · rw [htop, hτ₀.symm]; exact WithTop.coe_lt_top _
    · exact pdmpJumpState_time_strictMono_of_ne_top sys_traj hN hω htop
  have hpt : ∀ u : ℝ≥0, ((τ₀ + u : ℝ≥0) : WithTop ℝ≥0) < (pdmpJumpState sys_traj N ω (k + 1)).time →
      (pdmpSamplePath sys_traj N ω).conc (τ₀ + u) = jumpConc sys N st.count ∧
      (pdmpSamplePath sys_traj N ω).slow (τ₀ + u) =
        odeFlow sys (jumpConc sys N st.count) st.slow u := fun u hu ↦ by
    have hlo : (pdmpJumpState sys_traj N ω k).time ≤ ((τ₀ + u : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hτ₀.symm, WithTop.coe_le_coe]; exact le_self_add
    have huntop : (pdmpJumpState sys_traj N ω k).time.untop htk = τ₀ :=
      WithTop.coe_inj.mp ((WithTop.coe_untop _ htk).trans hτ₀.symm)
    refine ⟨?_, ?_⟩
    · ext i; rw [pdmpSamplePath_conc_eq_of_mem sys_traj hN hω hlo hu i, hst, jumpConc_eq]
      simp [hstoich, hconc]
    · rw [pdmpSamplePath_slow_eq_of_mem sys_traj hN hω k htk (huntop ▸ le_self_add) hu.le,
        huntop, add_tsub_cancel_left, hst, hflow]
      have hc_eq : (fun i ↦ sys_traj.initConc i + ∑ α : Fin M,
          (st.count α : ℝ) / (N : ℝ) * sys_traj.stoich α i) = jumpConc sys N st.count := by
        ext i; rw [jumpConc_eq]; simp [hstoich, hconc]
      rw [hc_eq]
  rcases eq_or_lt_of_le (zero_le (a := r)) with rfl | hr_pos
  · obtain ⟨hc0, hs0⟩ := hpt 0 (by simpa [← hτ₀] using hlt_next)
    rw [← hs0, ← hc0]; exact hlow α (τ₀ + 0) hr_le_T
  · have hval : sys.rate α (jumpConc sys N st.count)
        (odeFlow sys (jumpConc sys N st.count) st.slow r) =
        rateAlong sys (jumpConc sys N st.count) st.slow α (r : ℝ) := by
      rw [rateAlong_eq, Real.toNNReal_coe]
    rw [hval]
    refine ge_of_tendsto ((continuous_rateAlong sys (jumpConc sys N st.count) st.slow
        α).tendsto (r : ℝ) |>.mono_left (nhdsWithin_le_nhds (s := Set.Iio (r : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.mpr hr_pos)] with u hu
    have hu_lt : u.toNNReal < r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le]; exact hu.2
    obtain ⟨hcu, hsu⟩ := hpt u.toNNReal
      (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (add_lt_add_of_le_of_lt le_rfl hu_lt)) hr_le_next)
    rw [rateAlong_eq, ← hsu, ← hcu]
    exact hlow α (τ₀ + u.toNNReal) ((add_le_add le_rfl hu_lt.le).trans hr_le_T)

/-- **Rate clamping localization**: if all reaction intensities along the unclamped trajectory
`pdmpSamplePath sys N ω` stay $\ge \varepsilon > 0$ on $[0, T]$, then `pdmpSamplePath sys N ω`
and `pdmpSamplePath (clampRateSystem sys hε) N ω` have identical `flux`, `conc`, and `slow` on
$[0, T]$. -/
theorem pdmpSamplePath_clamp_agreeOn {M d m : ℕ} (sys : PdmpSystem M d m)
    {N : ℕ} (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ α (s : ℝ≥0), s ≤ T →
      ε ≤ sys.rate α ((pdmpSamplePath sys N ω).conc s) ((pdmpSamplePath sys N ω).slow s)) :
    ∀ s : ℝ≥0, s ≤ T →
      (∀ α, (pdmpSamplePath (clampRateSystem sys hε) N ω).flux α s =
        (pdmpSamplePath sys N ω).flux α s) ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).conc s =
        (pdmpSamplePath sys N ω).conc s ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).slow s =
        (pdmpSamplePath sys N ω).slow s :=
  pdmpSamplePath_clamp_agreeOn_aux sys hN hω T hε fun k st hst _ hst_le r hr α ↦
    rate_seg_ge_of_traj sys sys hN hω T ε rfl rfl (fun _ _ ↦ rfl) hlow k st hst hst_le r
      (hr.trans (min_le_min_left _ (min_le_left _ _))) α

/-- **Rate clamping localization (clamped hypothesis)**: if all reaction intensities of `sys`
evaluated along the clamped trajectory `pdmpSamplePath (clampRateSystem sys hε) N ω` stay
$\ge \varepsilon > 0$ on $[0, T]$, then the clamped and unclamped trajectories agree on $[0, T]$. -/
theorem pdmpSamplePath_clamp_agreeOn_of_clamp {M d m : ℕ} (sys : PdmpSystem M d m)
    {N : ℕ} (hN : 0 < N) {ω : PoissonOmega M} (hω : isGoodPoissonOmega ω)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hlow : ∀ α (s : ℝ≥0), s ≤ T →
      ε ≤ sys.rate α ((pdmpSamplePath (clampRateSystem sys hε) N ω).conc s)
        ((pdmpSamplePath (clampRateSystem sys hε) N ω).slow s)) :
    ∀ s : ℝ≥0, s ≤ T →
      (∀ α, (pdmpSamplePath (clampRateSystem sys hε) N ω).flux α s =
        (pdmpSamplePath sys N ω).flux α s) ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).conc s =
        (pdmpSamplePath sys N ω).conc s ∧
      (pdmpSamplePath (clampRateSystem sys hε) N ω).slow s =
        (pdmpSamplePath sys N ω).slow s :=
  pdmpSamplePath_clamp_agreeOn_aux sys hN hω T hε fun k st _ hst' hst_le r hr α ↦
    rate_seg_ge_of_traj sys (clampRateSystem sys hε) hN hω T ε rfl rfl
      (odeFlow_clampRateSystem sys hε) hlow k st hst' hst_le r
      (hr.trans (min_le_min_left _ (min_le_right _ _))) α

end ClampLocalization

end Papers.arxiv_2406_12493
