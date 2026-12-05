module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Knopova, Yana Mokanu, "On ergodic
   property of the solution to a Lévy-driven SDE", arXiv:2409.01720,
   https://arxiv.org/abs/2409.01720. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01720/README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2409_01720.ErgodicityTheorem
import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 1: One-Dimensional One-Sided $\alpha$-Stable Lévy-Driven SDE

Formalizes Example 1 of Knopova and Mokanu (`arXiv:2409.01720`) on `State 1` across
$\alpha \in (1, 2)$, $\alpha \in (0, 1)$, and $\alpha = 1$, including exact growth rates, the
repaired $\zeta < 1$ drift bound and $\zeta = 1$ erratum witness, compact boundedness for
`smoothFlatRadialBase 1`, the shifted log-power rate for $\alpha = 1$, and a concrete witness.
-/

public section

namespace Papers.arxiv_2409_01720

open MeasureTheory Filter Bornology
open scoped Topology ENNReal NNReal

/-! ### Definitions -/

/-- Canonical one-sided $\alpha$-stable Lévy measure $u^{-1-\alpha}\mathbf{1}_{u>0}\,du$. -/
noncomputable def alphaStableOneSidedMeasure (α : ℝ) : Measure (State 1) :=
  Measure.map (EuclideanSpace.finOneEquivReal.symm : ℝ → State 1)
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (t ^ (-1 - α))))
theorem alphaStableOneSidedMeasure_def (α : ℝ) : alphaStableOneSidedMeasure α =
    Measure.map (EuclideanSpace.finOneEquivReal.symm : ℝ → State 1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal (t ^ (-1 - α)))) := by rfl

/-- Jump coefficient $k(x, u) = u \cdot b(x)$ for Example 1 on `State 1`. -/
noncomputable def example1Jump (b : State 1 → ℝ) (x u : State 1) : State 1 := (b x * u 0) • !₂[1]
theorem example1Jump_def (b : State 1 → ℝ) :
    example1Jump b = fun x u ↦ (b x * u 0) • !₂[1] := by rfl
@[simp] theorem example1Jump_apply (b : State 1 → ℝ) (x u : State 1) :
    example1Jump b x u = (b x * u 0) • !₂[1] := by rfl

/-- Drift coefficient $\ell(x) = \|x\|^\eta$ for Example 1 on `State 1`. -/
noncomputable def example1Drift (η : ℝ) (x : State 1) : State 1 := !₂[‖x‖ ^ η]
theorem example1Drift_def (η : ℝ) : example1Drift η = fun x ↦ !₂[‖x‖ ^ η] := by rfl
@[simp] theorem example1Drift_apply (η : ℝ) (x : State 1) :
    example1Drift η x = !₂[‖x‖ ^ η] := by rfl

/-- Concrete jump amplitude $b(x) = -x_0$ ($\|x\| \le 1$), $-\|x\|^{\beta-1}x_0$ ($\|x\| > 1$). -/
noncomputable def example1ConcreteB (β : ℝ) (x : State 1) : ℝ :=
  if ‖x‖ ≤ 1 then -(x 0) else -(‖x‖ ^ (β - 1)) * (x 0)
theorem example1ConcreteB_def (β : ℝ) : example1ConcreteB β =
    fun x ↦ if ‖x‖ ≤ 1 then -(x 0) else -(‖x‖ ^ (β - 1)) * (x 0) := by rfl
@[simp] theorem example1ConcreteB_apply (β : ℝ) (x : State 1) : example1ConcreteB β x =
    if ‖x‖ ≤ 1 then -(x 0) else -(‖x‖ ^ (β - 1)) * (x 0) := by rfl

/-- Shift threshold $M = \exp(1 / (q(1 - q)))$ ensuring concavity on $[0, \infty)$. -/
noncomputable def example1LogRateThreshold (q : ℝ) : ℝ := Real.exp (1 / (q * (1 - q)))
theorem example1LogRateThreshold_def (q : ℝ) :
    example1LogRateThreshold q = Real.exp (1 / (q * (1 - q))) := by rfl

/-- Repaired shifted log-power rate function $f(u) = C (u + M)^q \ln(u + M)$ for $\alpha = 1$. -/
noncomputable def example1ShiftedLogRate (C q u : ℝ) : ℝ :=
  C * (u + example1LogRateThreshold q) ^ q * Real.log (u + example1LogRateThreshold q)
theorem example1ShiftedLogRate_def (C q : ℝ) : example1ShiftedLogRate C q = fun u ↦
    C * (u + example1LogRateThreshold q) ^ q * Real.log (u + example1LogRateThreshold q) := by rfl
@[simp] theorem example1ShiftedLogRate_apply (C q u : ℝ) : example1ShiftedLogRate C q u =
    C * (u + example1LogRateThreshold q) ^ q * Real.log (u + example1LogRateThreshold q) := by rfl

/-! ### Private Measure and Asymptotic Helpers -/

private noncomputable def fin1Equiv : ℝ ≃ᵐ State 1 :=
  EuclideanSpace.finOneEquivReal.symm.toHomeomorph.toMeasurableEquiv
private abbrev IsEx1B (b : State 1 → ℝ) (β : ℝ) : Prop :=
  Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1)
private lemma fin1Equiv_coord0 (t : ℝ) : (fin1Equiv t) 0 = t := by
  simp [fin1Equiv, EuclideanSpace.finOneEquivReal_symm_apply]
private lemma fin1Equiv_ne_zero {t : ℝ} (ht : 0 < t) : fin1Equiv t ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun v : State 1 ↦ v 0) h; rw [fin1Equiv_coord0, PiLp.zero_apply] at h0
  linarith
private lemma norm_state1_eq_abs (x : State 1) : ‖x‖ = |x 0| := by
  simpa [Real.norm_eq_abs] using (EuclideanSpace.finOneEquivReal.norm_map x).symm
private lemma norm_lp2_one (a : ℝ) : ‖(!₂[a] : State 1)‖ = |a| := by rw [norm_state1_eq_abs]; simp
private lemma coord0_ne_zero {x : State 1} (hx : x ≠ 0) : x 0 ≠ 0 :=
  fun h ↦ hx (by ext i; fin_cases i; exact h)
private lemma norm_jump_eq (b : State 1 → ℝ) (x : State 1) (t : ℝ) :
    ‖example1Jump b x (fin1Equiv t)‖ = |b x| * |t| := by
  rw [example1Jump_apply, fin1Equiv_coord0, norm_smul, Real.norm_eq_abs, norm_lp2_one, abs_one,
    mul_one, abs_mul]
private lemma measurable_jump (b : State 1 → ℝ) (x : State 1) : Measurable (example1Jump b x) :=
  (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).smul
    measurable_const
private lemma cobounded_norm_gt (R : ℝ) : ∀ᶠ x : State 1 in cobounded (State 1), R < ‖x‖ :=
  tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)
private lemma tendsto_norm_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : State 1 ↦ ‖x‖ ^ (-a)) (cobounded (State 1)) (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_norm_cobounded_atTop
private lemma rpow_mul_div_rpow {A B r s : ℝ} (hB : 0 < B) (hr : 0 ≤ r) :
    B ^ s * (r / B) ^ (s - A) = B ^ A * r ^ (s - A) := by
  rw [Real.div_rpow hr hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le, mul_comm (r ^ _),
    ← mul_assoc, ← Real.rpow_add hB]; congr 2; ring
private lemma rpow_div_add_inv {x a b : ℝ} (hx : 0 < x) : x ^ a / x ^ (a + b) = (x ^ b)⁻¹ := by
  rw [← Real.rpow_sub hx, show a - (a + b) = -b by ring, Real.rpow_neg hx.le]
private lemma sign_mul_abs_eq (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]
private lemma integrableOn_alphaStable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {S : Set (State 1)} (hS : MeasurableSet S) {g : State 1 → E} :
    IntegrableOn g S (alphaStableOneSidedMeasure α) ↔ IntegrableOn
      (fun t ↦ t ^ (-1 - α) • g (fin1Equiv t)) (Set.Ioi 0 ∩ fin1Equiv ⁻¹' S) volume := by
  have hT := fin1Equiv.measurable hS
  rw [alphaStableOneSidedMeasure_def,
    show (EuclideanSpace.finOneEquivReal.symm : ℝ → State 1) = fin1Equiv from rfl,
    integrableOn_map_equiv, IntegrableOn, restrict_withDensity hT, Measure.restrict_restrict hT,
    Set.inter_comm (fin1Equiv ⁻¹' S), integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_; filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter hT)]
  intro t ht; simp only [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)]
private lemma setIntegral_alphaStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {S : Set (State 1)} (hS : MeasurableSet S) (g : State 1 → E) :
    ∫ u in S, g u ∂(alphaStableOneSidedMeasure α) =
      ∫ t in Set.Ioi 0 ∩ fin1Equiv ⁻¹' S, t ^ (-1 - α) • g (fin1Equiv t) := by
  have hT := fin1Equiv.measurable hS
  rw [alphaStableOneSidedMeasure_def,
    show (EuclideanSpace.finOneEquivReal.symm : ℝ → State 1) = fin1Equiv from rfl,
    setIntegral_map_equiv, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hT, Measure.restrict_restrict hT,
    Set.inter_comm (fin1Equiv ⁻¹' S)]
  exact setIntegral_congr_fun (measurableSet_Ioi.inter hT) fun t ht ↦ by
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)]
private lemma preimage_ex1_eq {S : Set (State 1)} {T : Set ℝ} (hT0 : ∀ t ∈ T, 0 < t)
    (hiff : ∀ {t : ℝ}, 0 < t → (fin1Equiv t ∈ S ↔ t ∈ T)) :
    Set.Ioi 0 ∩ fin1Equiv ⁻¹' (puncturedState 1 ∩ S) = T := by
  ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, mem_puncturedState_iff]
  exact ⟨fun ⟨ht, _, h⟩ ↦ (hiff ht).mp h,
    fun ht ↦ ⟨hT0 t ht, fin1Equiv_ne_zero (hT0 t ht), (hiff (hT0 t ht)).mpr ht⟩⟩
private lemma preimage_ann_eq {b : State 1 → ℝ} {x : State 1} (hb : b x ≠ 0) {r R : ℝ}
    (hr : 0 ≤ r) : Set.Ioi 0 ∩ fin1Equiv ⁻¹' (puncturedState 1 ∩
      jumpAnnulus (example1Jump b) x r R) = Set.Ioc (r / |b x|) (R / |b x|) :=
  preimage_ex1_eq (fun _ h ↦ lt_of_le_of_lt (div_nonneg hr (abs_nonneg _)) h.1) fun ht ↦ by
    rw [jumpAnnulus_def, Set.mem_ofPred_eq, Set.mem_Ioc, norm_jump_eq, abs_of_pos ht,
      div_lt_iff₀' (abs_pos.mpr hb), le_div_iff₀' (abs_pos.mpr hb)]
private lemma preimage_ball_eq {b : State 1 → ℝ} {x : State 1} (hb : b x ≠ 0) (R : ℝ) :
    Set.Ioi 0 ∩ fin1Equiv ⁻¹' (puncturedState 1 ∩ jumpBall (example1Jump b) x R) =
      Set.Ioc 0 (R / |b x|) :=
  preimage_ex1_eq (fun _ h ↦ h.1) fun ht ↦ by
    rw [jumpBall_def, Set.mem_ofPred_eq, Set.mem_Ioc, norm_jump_eq, abs_of_pos ht,
      le_div_iff₀' (abs_pos.mpr hb), iff_and_self]; exact fun _ ↦ ht
private lemma preimage_large_eq {b : State 1 → ℝ} {x : State 1} (hb : b x ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) : Set.Ioi 0 ∩ fin1Equiv ⁻¹' (puncturedState 1 ∩
      (jumpBall (example1Jump b) x R)ᶜ) = Set.Ioi (R / |b x|) :=
  preimage_ex1_eq (fun _ h ↦ lt_of_le_of_lt (div_nonneg hR (abs_nonneg _)) h) fun ht ↦ by
    rw [Set.mem_compl_iff, jumpBall_def, Set.mem_ofPred_eq, Set.mem_Ioi, norm_jump_eq,
      abs_of_pos ht, not_le, div_lt_iff₀' (abs_pos.mpr hb)]
private lemma jump_integrand_eq {α q t : ℝ} (b : State 1 → ℝ) (x : State 1) (ht : 0 < t) :
    t ^ (-1 - α) • ‖example1Jump b x (fin1Equiv t)‖ ^ q = |b x| ^ q * t ^ (q - 1 - α) := by
  rw [smul_eq_mul, norm_jump_eq, abs_of_pos ht, Real.mul_rpow (abs_nonneg _) ht.le, mul_left_comm,
    ← Real.rpow_add ht, show (-1 - α) + q = q - 1 - α by ring]
private lemma integral_norm_jump_rpow {α q : ℝ} {b : State 1 → ℝ} {x : State 1} {S : Set (State 1)}
    (hS : MeasurableSet S) {T : Set ℝ} (hTm : MeasurableSet T)
    (hT : Set.Ioi 0 ∩ fin1Equiv ⁻¹' S = T) (hT0 : ∀ t ∈ T, 0 < t) :
    ∫ u in S, ‖example1Jump b x u‖ ^ q ∂(alphaStableOneSidedMeasure α) =
      |b x| ^ q * ∫ t in T, t ^ (q - 1 - α) := by
  rw [setIntegral_alphaStable hS, hT, ← integral_const_mul]
  exact setIntegral_congr_fun hTm fun t ht ↦ jump_integrand_eq b x (hT0 t ht)
private lemma integrableOn_norm_jump_rpow {α q : ℝ} {b : State 1 → ℝ} {x : State 1}
    {S : Set (State 1)} (hS : MeasurableSet S) {T : Set ℝ} (hTm : MeasurableSet T)
    (hT : Set.Ioi 0 ∩ fin1Equiv ⁻¹' S = T) (hT0 : ∀ t ∈ T, 0 < t)
    (hInt : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1 - α)) T volume) :
    IntegrableOn (fun u ↦ ‖example1Jump b x u‖ ^ q) S (alphaStableOneSidedMeasure α) := by
  rw [integrableOn_alphaStable_iff hS, hT]
  exact IntegrableOn.congr_fun (hInt.const_mul (|b x| ^ q))
    (fun t ht ↦ (jump_integrand_eq b x (hT0 t ht)).symm) hTm
private lemma integrableOn_ann_ex1 {α : ℝ} (b : State 1 → ℝ) {x : State 1} (hb : b x ≠ 0) :
    IntegrableOn (example1Jump b x) (puncturedState 1 ∩ jumpAnnulus (example1Jump b) x 1 ‖x‖)
      (alphaStableOneSidedMeasure α) := by
  rw [integrableOn_alphaStable_iff ((measurableSet_puncturedState 1).inter
      (measurableSet_jumpAnnulus (measurable_jump b x) 1 ‖x‖)), preimage_ann_eq hb zero_le_one]
  have hc : ContinuousOn (fun t : ℝ ↦ (t ^ (-1 - α) * (b x * t)) • (!₂[1] : State 1))
      (Set.Icc (1 / |b x|) (‖x‖ / |b x|)) :=
    ((continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc _ _) ↦ Or.inl (lt_of_lt_of_le
      (div_pos zero_lt_one (abs_pos.mpr hb)) ht.1).ne').mul
      (continuousOn_const.mul continuousOn_id)).smul continuousOn_const
  exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ by
    dsimp only; rw [example1Jump_apply, fin1Equiv_coord0, smul_smul]) measurableSet_Ioc
private lemma integrableOn_ball_sq_ex1 {α : ℝ} (hα2 : α < 2) (b : State 1 → ℝ) {x : State 1}
    (hb : b x ≠ 0) (R : ℝ) (hR : 0 ≤ R) : IntegrableOn (fun u ↦ ‖example1Jump b x u‖ ^ 2)
      (puncturedState 1 ∩ jumpBall (example1Jump b) x R) (alphaStableOneSidedMeasure α) := by
  simpa only [Real.rpow_two] using integrableOn_norm_jump_rpow (q := 2)
    ((measurableSet_puncturedState 1).inter (measurableSet_jumpBall (measurable_jump b x) R))
    measurableSet_Ioc (preimage_ball_eq hb R) (fun _ h ↦ h.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (div_nonneg hR (abs_nonneg _))).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 - 1 - α)))
private lemma integrableOn_large_p_ex1 {α p : ℝ} (hpα : p < α) (b : State 1 → ℝ) {x : State 1}
    (hb : b x ≠ 0) (hx1 : 1 < ‖x‖) : IntegrableOn (fun u ↦ ‖example1Jump b x u‖ ^ p)
      (puncturedState 1 ∩ (jumpBall (example1Jump b) x ‖x‖)ᶜ) (alphaStableOneSidedMeasure α) :=
  integrableOn_norm_jump_rpow ((measurableSet_puncturedState 1).inter
    (measurableSet_jumpBall (measurable_jump b x) ‖x‖).compl) measurableSet_Ioi
    (preimage_large_eq hb (norm_nonneg x)) (fun _ h ↦ lt_trans (div_pos (by linarith)
      (abs_pos.mpr hb)) h) (integrableOn_Ioi_rpow_of_lt (by linarith : p - 1 - α < -1)
      (div_pos (by linarith) (abs_pos.mpr hb)))
private lemma eventually_abs_b_and_neg {b : State 1 → ℝ} {β : ℝ} (hb_lim : IsEx1B b β) :
    (∀ᶠ x in cobounded (State 1), b x ≠ 0 ∧ x 0 * b x < 0) ∧
      Tendsto (fun x : State 1 ↦ |b x| / ‖x‖ ^ β) (cobounded (State 1)) (𝓝 1) := by
  have hev1 := cobounded_norm_gt 1; refine ⟨?_, ?_⟩
  · filter_upwards [hev1, hb_lim.eventually (eventually_gt_nhds zero_lt_one)] with x hx1 hpos
    have hx0 := coord0_ne_zero (norm_ne_zero_iff.mp (by linarith))
    have hs : x 0 * Real.sign (x 0) = |x 0| := by
      rcases lt_or_gt_of_ne hx0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos,
        abs_of_neg, abs_of_pos, h]
    have hxy : x 0 * (-Real.sign (x 0) * ‖x‖ ^ β) < 0 := by
      rw [show x 0 * (-Real.sign (x 0) * ‖x‖ ^ β) = -(x 0 * Real.sign (x 0)) * ‖x‖ ^ β by ring, hs]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (abs_pos.mpr hx0))
        (Real.rpow_pos_of_pos (by linarith) _)
    have hmul : x 0 * b x < 0 := by
      rw [show x 0 * b x = (x 0 * (-Real.sign (x 0) * ‖x‖ ^ β)) *
          (b x / (-Real.sign (x 0) * ‖x‖ ^ β)) by
        field_simp [left_ne_zero_of_mul hxy.ne, right_ne_zero_of_mul hxy.ne]]
      exact mul_neg_of_neg_of_pos hxy hpos
    exact ⟨right_ne_zero_of_mul hmul.ne, hmul⟩
  · have habs := (continuous_abs.tendsto 1).comp hb_lim; rw [abs_one] at habs
    refine habs.congr' (hev1.mono fun x hx1 ↦ ?_)
    have hx0 := coord0_ne_zero (norm_ne_zero_iff.mp (by linarith))
    have hs : |-Real.sign (x 0)| = 1 := by
      rcases lt_or_gt_of_ne hx0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_mul, hs, one_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
private lemma tendsto_abs_b_rpow_div {b : State 1 → ℝ} {α β : ℝ} (hb_lim : IsEx1B b β) :
    Tendsto (fun x : State 1 ↦ |b x| ^ α / ‖x‖ ^ (α * β)) (cobounded (State 1)) (𝓝 1) := by
  have hpow := (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto.comp
    (eventually_abs_b_and_neg hb_lim).2; rw [Real.one_rpow] at hpow
  refine hpow.congr' ((cobounded_norm_gt 0).mono fun x hx ↦ ?_); dsimp only [Function.comp_apply]
  rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, mul_comm β]
private lemma angleCos_jump_neg_one {b : State 1 → ℝ} {x : State 1} (hx : x ≠ 0)
    (hxb : x 0 * b x < 0) {t : ℝ} (ht : 0 < t) :
    angleCos x (example1Jump b x (fin1Equiv t)) = -1 := by
  have hb := right_ne_zero_of_mul hxb.ne
  have hne : example1Jump b x (fin1Equiv t) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_jump_eq, abs_of_pos ht]; exact mul_ne_zero (abs_ne_zero.mpr hb) ht.ne')
  have hmul : x 0 * b x = -(|x 0| * |b x|) := by rw [← abs_mul, abs_of_neg hxb, neg_neg]
  have hin : inner ℝ x (example1Jump b x (fin1Equiv t)) = x 0 * (b x * t) := by
    rw [example1Jump_apply, fin1Equiv_coord0, PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  rw [angleCos_eq_inner_div hx hne, norm_jump_eq, abs_of_pos ht, norm_state1_eq_abs, hin,
    show x 0 * (b x * t) = -(|x 0| * (|b x| * t)) by linear_combination t * hmul, neg_div,
    div_self (mul_ne_zero (abs_ne_zero.mpr (coord0_ne_zero hx))
      (mul_ne_zero (abs_ne_zero.mpr hb) ht.ne'))]
private lemma angleCos_sq_state1 {x y : State 1} (hx : x ≠ 0) (hy : y ≠ 0) :
    angleCos x y ^ 2 = 1 := by
  rw [angleCos_eq_inner_div hx hy, div_pow, mul_pow,
    show inner ℝ x y = x 0 * y 0 by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply]; simp [mul_comm],
    show ‖x‖ ^ 2 = x 0 ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one],
    show ‖y‖ ^ 2 = y 0 ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]]
  field_simp [coord0_ne_zero hx, coord0_ne_zero hy]
private lemma tendsto_ratio_rpow_zero {f g : State 1 → ℝ} {a b L₁ L₂ : ℝ} (hab : a < b)
    (hL₂ : L₂ ≠ 0) (hf : Tendsto (fun x ↦ f x / ‖x‖ ^ a) (cobounded (State 1)) (𝓝 L₁))
    (hg : Tendsto (fun x ↦ g x / ‖x‖ ^ b) (cobounded (State 1)) (𝓝 L₂)) :
    Tendsto (fun x ↦ f x / g x) (cobounded (State 1)) (𝓝 0) := by
  have h1 := (hf.div hg hL₂).mul (tendsto_norm_rpow_neg (sub_pos.mpr hab)); rw [mul_zero] at h1
  refine h1.congr' ((cobounded_norm_gt 0).mono fun x hx0 ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [show ‖x‖ ^ (-(b - a)) = ‖x‖ ^ a / ‖x‖ ^ b by rw [← Real.rpow_sub hx0]; congr 1; ring]
  field_simp [(Real.rpow_pos_of_pos hx0 _).ne']
private lemma tendsto_ratio_rpow_const {f g : State 1 → ℝ} {a L₁ L₂ : ℝ} (hL₂ : L₂ ≠ 0)
    (hf : Tendsto (fun x ↦ f x / ‖x‖ ^ a) (cobounded (State 1)) (𝓝 L₁))
    (hg : Tendsto (fun x ↦ g x / ‖x‖ ^ a) (cobounded (State 1)) (𝓝 L₂)) :
    Tendsto (fun x ↦ f x / g x) (cobounded (State 1)) (𝓝 (L₁ / L₂)) :=
  (hf.div hg hL₂).congr' ((cobounded_norm_gt 0).mono fun x hx0 ↦ by
    dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hx0 _).ne'])
private lemma tendsto_ratio_rpow_log_zero {f g : State 1 → ℝ} {a b L₁ L₂ : ℝ} (hab : a ≤ b)
    (hL₂ : L₂ ≠ 0) (hf : Tendsto (fun x ↦ f x / ‖x‖ ^ a) (cobounded (State 1)) (𝓝 L₁))
    (hg : Tendsto (fun x ↦ g x / (‖x‖ ^ b * Real.log ‖x‖)) (cobounded (State 1)) (𝓝 L₂)) :
    Tendsto (fun x ↦ f x / g x) (cobounded (State 1)) (𝓝 0) := by
  have hlog : Tendsto (fun x : State 1 ↦ (Real.log ‖x‖)⁻¹) (cobounded (State 1)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop)
  have hrp : Tendsto (fun x : State 1 ↦ ‖x‖ ^ (a - b) / Real.log ‖x‖) (cobounded (State 1)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      ((cobounded_norm_gt 1).mono fun x hx1 ↦
        div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hx1).le)
      ((cobounded_norm_gt 1).mono fun x hx1 ↦ (div_eq_mul_inv _ _).trans_le
        (mul_le_of_le_one_left (inv_nonneg.mpr (Real.log_pos hx1).le)
          (Real.rpow_le_one_of_one_le_of_nonpos hx1.le (sub_nonpos.mpr hab))))
  have h1 := (hf.div hg hL₂).mul hrp; rw [mul_zero] at h1
  refine h1.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_); have hx0 : 0 < ‖x‖ := by linarith
  dsimp only [Pi.mul_apply, Pi.div_apply]; rw [Real.rpow_sub hx0]
  field_simp [(Real.log_pos hx1).ne', (Real.rpow_pos_of_pos hx0 _).ne']

/-! ### Growth Formulas and Drift Asymptotics -/

private lemma phiAnn_integral_eq {α p τ : ℝ} (hτ1 : τ < 1) {b : State 1 → ℝ} {x : State 1}
    (hx : 1 < ‖x‖) (hb : b x ≠ 0) :
    phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p τ x =
      ‖x‖ ^ (p - 1) * (|b x| * ∫ t in Set.Ioc (‖x‖ ^ τ / |b x|) (‖x‖ / |b x|), t ^ (-α)) ∧
    0 < ‖x‖ ^ τ / |b x| ∧ ‖x‖ ^ τ / |b x| ≤ ‖x‖ / |b x| := by
  have ⟨hx0, hB⟩ : 0 < ‖x‖ ∧ 0 < |b x| := ⟨by linarith, abs_pos.mpr hb⟩
  have ha : 0 < ‖x‖ ^ τ / |b x| := div_pos (Real.rpow_pos_of_pos hx0 _) hB
  have hint := integral_norm_jump_rpow (α := α) (q := 1) (b := b) (x := x)
    ((measurableSet_puncturedState 1).inter (measurableSet_jumpAnnulus (measurable_jump b x)
      (‖x‖ ^ τ) ‖x‖)) measurableSet_Ioc (preimage_ann_eq hb (Real.rpow_nonneg hx0.le _))
    fun _ ht ↦ lt_trans ha ht.1
  simp only [Real.rpow_one, show (1 : ℝ) - 1 - α = -α by ring] at hint
  exact ⟨by rw [phiAnn_def, hint], ha,
    div_le_div_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le hx.le hτ1.le) hB.le⟩

/-- Exact formula for $\phi^{ann}_\tau(x)$ when $\alpha \ne 1$, $0 \le \tau < 1$, $\|x\| > 1$,
and $b(x) \ne 0$. -/
theorem example1_phiAnn_eq_of_ne_one {α p τ : ℝ} (hα : α ≠ 1) (_hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {b : State 1 → ℝ} {x : State 1} (hx : 1 < ‖x‖) (hb : b x ≠ 0) :
    phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p τ x =
      (|b x| ^ α / (1 - α)) * (‖x‖ ^ (p - α) - ‖x‖ ^ (p - 1 + τ * (1 - α))) := by
  have ⟨hx0, hB⟩ : 0 < ‖x‖ ∧ 0 < |b x| := ⟨by linarith, abs_pos.mpr hb⟩
  obtain ⟨heq, ha, hab⟩ := phiAnn_integral_eq (α := α) (p := p) hτ1 hx hb
  rw [heq, Real.setIntegral_Ioc_rpow (fun h ↦ hα (by linarith)) ha hab, show -α + 1 = 1 - α by ring]
  have h1 := rpow_mul_div_rpow (s := 1) (A := α) hB hx0.le
  have h2 := rpow_mul_div_rpow (s := 1) (A := α) hB (Real.rpow_nonneg hx0.le τ)
  simp only [Real.rpow_one, ← Real.rpow_mul hx0.le] at h1 h2
  rw [show ‖x‖ ^ (p - 1) * (|b x| * (((‖x‖ / |b x|) ^ (1 - α) -
      (‖x‖ ^ τ / |b x|) ^ (1 - α)) / (1 - α))) = (|b x| ^ α / (1 - α)) *
      (‖x‖ ^ (p - 1) * ‖x‖ ^ (1 - α) - ‖x‖ ^ (p - 1) * ‖x‖ ^ (τ * (1 - α))) by
    field_simp [sub_ne_zero.mpr hα.symm]; rw [mul_sub, h1, h2]; ring,
    ← Real.rpow_add hx0, ← Real.rpow_add hx0, show p - 1 + (1 - α) = p - α by ring]

/-- Exact formula for $\phi^{ann}_\tau(x)$ when $\alpha = 1$, $0 \le \tau < 1$, $\|x\| > 1$,
and $b(x) \ne 0$. -/
theorem example1_phiAnn_eq_of_eq_one {p τ : ℝ} (_hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {b : State 1 → ℝ} {x : State 1} (hx : 1 < ‖x‖) (hb : b x ≠ 0) :
    phiAnn (example1Jump b) (alphaStableOneSidedMeasure 1) p τ x =
      (1 - τ) * |b x| * ‖x‖ ^ (p - 1) * Real.log ‖x‖ := by
  have ⟨hx0, hB⟩ : 0 < ‖x‖ ∧ 0 < |b x| := ⟨by linarith, abs_pos.mpr hb⟩
  obtain ⟨heq, ha, hab⟩ := phiAnn_integral_eq (α := 1) (p := p) hτ1 hx hb
  rw [heq, ← intervalIntegral.integral_of_le hab]; simp only [Real.rpow_neg_one]
  rw [integral_inv_of_pos ha (ha.trans_le hab), show (‖x‖ / |b x|) / (‖x‖ ^ τ / |b x|) =
    ‖x‖ ^ (1 - τ) by rw [div_div_div_cancel_right₀ hB.ne', Real.rpow_sub hx0, Real.rpow_one],
    Real.log_rpow hx0]; ring

/-- Identity $\phi^{big}(x) = \frac{p}{2}\phi^{ann}_\lambda(x)$. -/
theorem example1_phiBig_eq (b : State 1 → ℝ) (ν : Measure (State 1)) (p lam : ℝ) (x : State 1) :
    phiBig (example1Jump b) ν p lam x = (p / 2) * phiAnn (example1Jump b) ν p lam x := by
  rw [phiBig_def, phiAnn_def]; ring

/-- Exact formula for $\phi^{ball}_+(x)$ when $\alpha < 2$, $\lambda \ge 0$, $\|x\| > 1$,
and $b(x) \ne 0$. -/
theorem example1_phiBallPlus_eq {α p lam : ℝ} (hα2 : α < 2) (_hlam0 : 0 ≤ lam)
    {b : State 1 → ℝ} {x : State 1} (hx : 1 < ‖x‖) (hb : b x ≠ 0) :
    phiBallPlus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x =
      (2 - α)⁻¹ * |b x| ^ α * ‖x‖ ^ (p - 2 + lam * (2 - α)) := by
  have ⟨hx0, hB⟩ : 0 < ‖x‖ ∧ 0 < |b x| := ⟨by linarith, abs_pos.mpr hb⟩
  have hint := integral_norm_jump_rpow (α := α) (q := 2) (b := b) (x := x)
    ((measurableSet_puncturedState 1).inter (measurableSet_jumpBall (measurable_jump b x)
      (‖x‖ ^ lam))) measurableSet_Ioc (preimage_ball_eq hb (‖x‖ ^ lam)) fun _ ht ↦ ht.1
  simp only [show (2 : ℝ) - 1 - α = 1 - α by ring] at hint
  rw [phiBallPlus_def]; simp only [← Real.rpow_two]
  rw [hint, Real.setIntegral_Ioc_zero_rpow (by linarith)
      (div_nonneg (Real.rpow_nonneg hx0.le _) hB.le), show 1 - α + 1 = 2 - α by ring]
  have hpow := rpow_mul_div_rpow (s := 2) (A := α) hB (Real.rpow_nonneg hx0.le lam)
  simp only [Real.rpow_two, ← Real.rpow_mul hx0.le] at hpow; simp only [Real.rpow_two]
  rw [show ‖x‖ ^ (p - 2) * (|b x| ^ 2 * ((‖x‖ ^ lam / |b x|) ^ (2 - α) / (2 - α))) =
      (2 - α)⁻¹ * (|b x| ^ 2 * (‖x‖ ^ lam / |b x|) ^ (2 - α)) * ‖x‖ ^ (p - 2) by ring,
    hpow, mul_assoc (2 - α)⁻¹, mul_assoc (|b x| ^ α), ← Real.rpow_add hx0, ← mul_assoc,
    add_comm (lam * (2 - α))]

/-- Equality $\phi^{ball}_-(x) = \phi^{ball}_+(x)$ whenever $x \ne 0$ and $b(x) \ne 0$. -/
theorem example1_phiBallMinus_eq_phiBallPlus {α p lam : ℝ} {b : State 1 → ℝ} {x : State 1}
    (hx : x ≠ 0) (hb : b x ≠ 0) :
    phiBallMinus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x =
      phiBallPlus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x := by
  have hm := (measurableSet_puncturedState 1).inter
    (measurableSet_jumpBall (measurable_jump b x) (‖x‖ ^ lam))
  rw [phiBallMinus_def, phiBallPlus_def, setIntegral_alphaStable hm, setIntegral_alphaStable hm]
  refine congrArg _ (setIntegral_congr_fun
    (measurableSet_Ioc.congr (preimage_ball_eq hb (‖x‖ ^ lam)).symm) fun t ht ↦ ?_)
  have ht0 := ((preimage_ball_eq hb (‖x‖ ^ lam)).subset ht).1
  have hne : example1Jump b x (fin1Equiv t) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_jump_eq, abs_of_pos ht0]; exact mul_ne_zero (abs_ne_zero.mpr hb) ht0.ne')
  rw [angleCos_sq_state1 hx hne, mul_one]

/-- Exact formula for $\phi^{large}(x)$ when $p < \alpha$, $\|x\| > 1$, and $b(x) \ne 0$. -/
theorem example1_phiLarge_eq {α p : ℝ} (hpα : p < α) {b : State 1 → ℝ} {x : State 1}
    (hx : 1 < ‖x‖) (hb : b x ≠ 0) :
    phiLarge (example1Jump b) (alphaStableOneSidedMeasure α) p x =
      (α - p)⁻¹ * |b x| ^ α * ‖x‖ ^ (p - α) := by
  have ⟨hx0, hB⟩ : 0 < ‖x‖ ∧ 0 < |b x| := ⟨by linarith, abs_pos.mpr hb⟩
  have ha : 0 < ‖x‖ / |b x| := div_pos hx0 hB
  have hint := integral_norm_jump_rpow (α := α) (q := p) (b := b) (x := x)
    ((measurableSet_puncturedState 1).inter
      (measurableSet_jumpBall (measurable_jump b x) ‖x‖).compl)
    measurableSet_Ioi (preimage_large_eq hb hx0.le) fun _ ht ↦ lt_trans ha ht
  rw [phiLarge_def, hint, integral_Ioi_rpow_of_lt (by linarith : p - 1 - α < -1) ha,
    show p - 1 - α + 1 = p - α by ring,
    show |b x| ^ p * (-(‖x‖ / |b x|) ^ (p - α) / (p - α)) =
      (α - p)⁻¹ * (|b x| ^ p * (‖x‖ / |b x|) ^ (p - α)) by
        field_simp [show p - α ≠ 0 by linarith]; ring,
    rpow_mul_div_rpow (s := p) (A := α) hB hx0.le]; ring

private lemma tendsto_ex1_of_eq {α β γ L : ℝ} {b : State 1 → ℝ} {f : State 1 → ℝ}
    (hb_lim : IsEx1B b β) (hf : ∀ x : State 1, 1 < ‖x‖ → b x ≠ 0 →
      f x / ‖x‖ ^ γ = L * (|b x| ^ α / ‖x‖ ^ (α * β))) :
    Tendsto (fun x : State 1 ↦ f x / ‖x‖ ^ γ) (cobounded (State 1)) (𝓝 L) := by
  have hlim := (tendsto_abs_b_rpow_div (α := α) hb_lim).const_mul L; rw [mul_one] at hlim
  exact hlim.congr' ((eventually_abs_b_and_neg hb_lim).1.and (cobounded_norm_gt 1) |>.mono
    fun x ⟨hx, h1⟩ ↦ (hf x h1 hx.1).symm)
private lemma tendsto_ex1_ann_of_eq {α β γ e L : ℝ} (he : 0 < e) {b : State 1 → ℝ}
    {f : State 1 → ℝ} (hb_lim : IsEx1B b β) (hf : ∀ x : State 1, 1 < ‖x‖ → b x ≠ 0 →
      f x / ‖x‖ ^ γ = L * (|b x| ^ α / ‖x‖ ^ (α * β)) * (1 - ‖x‖ ^ (-e))) :
    Tendsto (fun x : State 1 ↦ f x / ‖x‖ ^ γ) (cobounded (State 1)) (𝓝 L) := by
  have hlim := ((tendsto_abs_b_rpow_div (α := α) hb_lim).const_mul L).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_norm_rpow_neg he))
  rw [mul_one, sub_zero, mul_one] at hlim
  exact hlim.congr' ((eventually_abs_b_and_neg hb_lim).1.and (cobounded_norm_gt 1) |>.mono
    fun x ⟨hx, h1⟩ ↦ (hf x h1 hx.1).symm)

/-- Asymptotic of $\phi^{ann}_\tau(x)$ for $\alpha > 1$ and $0 \le \tau < 1$. -/
theorem example1_phiAnn_tendsto_gt_one {α β p τ : ℝ} (hα : 1 < α) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {b : State 1 → ℝ} (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    Tendsto (fun x : State 1 ↦ phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p τ x /
        ‖x‖ ^ (p - 1 + α * β + τ * (1 - α))) (cobounded (State 1)) (𝓝 ((α - 1)⁻¹)) :=
  tendsto_ex1_ann_of_eq (mul_pos (sub_pos.mpr hτ1) (sub_pos.mpr hα)) hb_lim fun x hx1 hb ↦ by
    have hx0 : 0 < ‖x‖ := by linarith
    rw [example1_phiAnn_eq_of_ne_one hα.ne' hτ0 hτ1 hx1 hb, mul_div_assoc, sub_div,
      show ‖x‖ ^ (p - α) / ‖x‖ ^ (p - 1 + α * β + τ * (1 - α)) =
          (‖x‖ ^ (α * β))⁻¹ * ‖x‖ ^ (-((1 - τ) * (α - 1))) by
        rw [← Real.rpow_sub hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 1; ring,
      show p - 1 + α * β + τ * (1 - α) = (p - 1 + τ * (1 - α)) + α * β by ring,
      rpow_div_add_inv hx0, show (1 - α) = -(α - 1) by ring]
    field_simp [show α - 1 ≠ 0 by linarith]; ring

/-- Asymptotic of $\phi^{ann}_\tau(x)$ for $0 < \alpha < 1$ and $0 \le \tau < 1$. -/
theorem example1_phiAnn_tendsto_lt_one {α β p τ : ℝ} (hα1 : α < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {b : State 1 → ℝ} (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    Tendsto (fun x : State 1 ↦
        phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p τ x / ‖x‖ ^ (p - α + α * β))
      (cobounded (State 1)) (𝓝 ((1 - α)⁻¹)) :=
  tendsto_ex1_ann_of_eq (mul_pos (sub_pos.mpr hτ1) (sub_pos.mpr hα1)) hb_lim fun x hx1 hb ↦ by
    have hx0 : 0 < ‖x‖ := by linarith
    rw [example1_phiAnn_eq_of_ne_one hα1.ne hτ0 hτ1 hx1 hb, mul_div_assoc, sub_div,
      rpow_div_add_inv hx0,
      show ‖x‖ ^ (p - 1 + τ * (1 - α)) / ‖x‖ ^ (p - α + α * β) =
          (‖x‖ ^ (α * β))⁻¹ * ‖x‖ ^ (-((1 - τ) * (1 - α))) by
        rw [← Real.rpow_sub hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 1; ring]
    simp only [div_eq_mul_inv]; ring

/-- Asymptotic of $\phi^{ann}_\tau(x)$ for $\alpha = 1$ and $0 \le \tau < 1$. -/
theorem example1_phiAnn_tendsto_eq_one {β p τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {b : State 1 → ℝ} (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    Tendsto (fun x : State 1 ↦ phiAnn (example1Jump b) (alphaStableOneSidedMeasure 1) p τ x /
        (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖)) (cobounded (State 1)) (𝓝 (1 - τ)) := by
  have hlim := (eventually_abs_b_and_neg hb_lim).2.const_mul (1 - τ); rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [(eventually_abs_b_and_neg hb_lim).1, cobounded_norm_gt 1] with x ⟨hb, _⟩ hx1
  have hx0 : 0 < ‖x‖ := by linarith
  rw [example1_phiAnn_eq_of_eq_one hτ0 hτ1 hx1 hb,
    show ‖x‖ ^ (p - 1 + β) = ‖x‖ ^ (p - 1) * ‖x‖ ^ β from Real.rpow_add hx0 _ _]
  field_simp [(Real.log_pos hx1).ne', (Real.rpow_pos_of_pos hx0 _).ne']

/-- Asymptotic of $\phi^{ball}_+(x)$ and $\phi^{ball}_-(x)$ for $\alpha < 2$ and $\lambda \ge 0$. -/
theorem example1_phiBall_tendsto {α β p lam : ℝ} (hα2 : α < 2) (hlam0 : 0 ≤ lam)
    {b : State 1 → ℝ} (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    Tendsto (fun x : State 1 ↦ phiBallPlus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x /
        ‖x‖ ^ (p - 2 + α * β + lam * (2 - α))) (cobounded (State 1)) (𝓝 ((2 - α)⁻¹)) ∧
    Tendsto (fun x : State 1 ↦
        phiBallMinus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x /
          ‖x‖ ^ (p - 2 + α * β + lam * (2 - α))) (cobounded (State 1)) (𝓝 ((2 - α)⁻¹)) := by
  have hplus : Tendsto (fun x : State 1 ↦
      phiBallPlus (example1Jump b) (alphaStableOneSidedMeasure α) p lam x /
        ‖x‖ ^ (p - 2 + α * β + lam * (2 - α))) (cobounded (State 1)) (𝓝 ((2 - α)⁻¹)) :=
    tendsto_ex1_of_eq (α := α) hb_lim fun x hx1 hb ↦ by
      have hx0 : 0 < ‖x‖ := by linarith
      rw [example1_phiBallPlus_eq hα2 hlam0 hx1 hb, show ‖x‖ ^ (p - 2 + α * β + lam * (2 - α)) =
          ‖x‖ ^ (α * β) * ‖x‖ ^ (p - 2 + lam * (2 - α)) by rw [← Real.rpow_add hx0]; congr 1; ring,
        mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx0 _).ne', mul_div_assoc]
  refine ⟨hplus, hplus.congr' ?_⟩
  filter_upwards [(eventually_abs_b_and_neg hb_lim).1, cobounded_norm_gt 1] with x ⟨hb, _⟩ hx1
  rw [example1_phiBallMinus_eq_phiBallPlus (norm_ne_zero_iff.mp (by linarith)) hb]

/-- Asymptotic of $\phi^{large}(x)$ for $p < \alpha$. -/
theorem example1_phiLarge_tendsto {α β p : ℝ} (hpα : p < α) {b : State 1 → ℝ}
    (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    Tendsto (fun x : State 1 ↦
        phiLarge (example1Jump b) (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ (p - α + α * β))
      (cobounded (State 1)) (𝓝 ((α - p)⁻¹)) :=
  tendsto_ex1_of_eq (α := α) hb_lim fun x hx1 hb ↦ by
    have hx0 : 0 < ‖x‖ := by linarith
    rw [example1_phiLarge_eq hpα hx1 hb, show ‖x‖ ^ (p - α + α * β) =
        ‖x‖ ^ (α * β) * ‖x‖ ^ (p - α) by rw [← Real.rpow_add hx0]; congr 1; ring,
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx0 _).ne', mul_div_assoc]

private lemma phiAnn_zero_pos {α β p : ℝ} {b : State 1 → ℝ} (hb_lim : IsEx1B b β) :
    ∀ᶠ x in cobounded (State 1),
      0 < phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p 0 x := by
  filter_upwards [(eventually_abs_b_and_neg hb_lim).1, cobounded_norm_gt 1] with x ⟨hb, _⟩ hx1
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · rw [example1_phiAnn_eq_of_ne_one hα.ne le_rfl zero_lt_one hx1 hb]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb) _) (by linarith)) (sub_pos.mpr
      (by simpa using Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith : p - 1 < p - α)))
  · rw [example1_phiAnn_eq_of_eq_one le_rfl zero_lt_one hx1 hb, sub_zero, one_mul]
    exact mul_pos (mul_pos (abs_pos.mpr hb) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.log_pos hx1)
  · rw [example1_phiAnn_eq_of_ne_one hα.ne' le_rfl zero_lt_one hx1 hb]
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hb) _)
      (by linarith)) (sub_neg.mpr (by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith : p - α < p - 1)))

private lemma tendsto_drift_div_phiAnn_zero {α β p η : ℝ} (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : IsEx1B b β) :
    Tendsto (fun x : State 1 ↦ (‖x‖ ^ (p - 1) * ‖example1Drift η x‖) /
        phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p 0 x)
      (cobounded (State 1)) (𝓝 0) := by
  have hf : Tendsto (fun x : State 1 ↦ (‖x‖ ^ (p - 1) * ‖example1Drift η x‖) /
      ‖x‖ ^ (p - 1 + η)) (cobounded (State 1)) (𝓝 1) := tendsto_const_nhds.congr'
    ((cobounded_norm_gt 0).mono fun x hx ↦ by
      dsimp only; rw [example1Drift_apply, norm_lp2_one, abs_of_nonneg (Real.rpow_nonneg hx.le _),
        ← Real.rpow_add hx, div_self (Real.rpow_pos_of_pos hx _).ne'])
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · exact tendsto_ratio_rpow_zero (by linarith : p - 1 + η < p - α + α * β)
      (inv_ne_zero (by linarith)) hf (example1_phiAnn_tendsto_lt_one hα le_rfl zero_lt_one hb_lim)
  · exact tendsto_ratio_rpow_log_zero (by linarith : p - 1 + η ≤ p - 1 + β) one_ne_zero hf
      (by simpa using example1_phiAnn_tendsto_eq_one (p := p) le_rfl zero_lt_one hb_lim)
  · have hgt := example1_phiAnn_tendsto_gt_one (p := p) hα le_rfl zero_lt_one hb_lim
    simp only [zero_mul, add_zero] at hgt
    exact tendsto_ratio_rpow_zero (by linarith : p - 1 + η < p - 1 + α * β)
      (inv_ne_zero (by linarith)) hf hgt

/-- Eventually as $\|x\| \to \infty$, $\phi^{drift}(x) = \phi^{ann}_0(x)$. -/
theorem example1_phiDrift_eq_phiAnn_zero {α β p η : ℝ} (_hα0 : 0 < α) (_hα2 : α < 2)
    (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    ∀ᶠ x in cobounded (State 1),
      phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p x =
        phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p 0 x := by
  have hrat := (tendsto_drift_div_phiAnn_zero (p := p) hηab hb_lim).eventually
    (eventually_lt_nhds zero_lt_one)
  filter_upwards [phiAnn_zero_pos hb_lim, hrat, cobounded_norm_gt 1] with x hann hlt hx1
  have hmul : ‖x‖ ^ (p - 1) * ‖example1Drift η x‖ ≤
      phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p 0 x := ((div_lt_one hann).mp hlt).le
  rw [phiAnn_def, Real.rpow_zero] at hmul
  rw [phiDrift_def, phiAnn_def, Real.rpow_zero,
    max_eq_right (le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos (by linarith) _))]

private lemma driftGeneratorPart_ex1_eq {α p η : ℝ} {b : State 1 → ℝ} {φ : State 1 → ℝ}
    (hφ : IsSmoothRadialLyapunovBase φ) {x : State 1} (hx1 : 1 < ‖x‖) (hxb : x 0 * b x < 0) :
    driftGeneratorPart (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      (radialLyapunov φ p) x =
      p * ‖x‖ ^ (p - 1) * (‖example1Drift η x‖ * angleCos x (example1Drift η x)) -
        p * phiAnn (example1Jump b) (alphaStableOneSidedMeasure α) p 0 x := by
  have hx0 := norm_ne_zero_iff.mp (by linarith); have hb := right_ne_zero_of_mul hxb.ne
  have hm := (measurableSet_puncturedState 1).inter
    (measurableSet_jumpAnnulus (measurable_jump b x) 1 ‖x‖)
  have hang : ∫ u in puncturedState 1 ∩ jumpAnnulus (example1Jump b) x 1 ‖x‖,
      ‖example1Jump b x u‖ * angleCos x (example1Jump b x u) ∂(alphaStableOneSidedMeasure α) =
      -∫ u in puncturedState 1 ∩ jumpAnnulus (example1Jump b) x 1 ‖x‖,
        ‖example1Jump b x u‖ ∂(alphaStableOneSidedMeasure α) := by
    rw [setIntegral_alphaStable hm, setIntegral_alphaStable hm, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_Ioc.congr (preimage_ann_eq hb zero_le_one).symm)
      fun t ht ↦ ?_
    have ht0 := lt_trans (div_pos zero_lt_one (abs_pos.mpr hb))
      ((preimage_ann_eq hb zero_le_one).subset ht).1
    rw [smul_eq_mul, smul_eq_mul, angleCos_jump_neg_one hx0 hxb ht0]; ring
  rw [driftGeneratorPart_radialLyapunov_eq _ _ _ hφ p hx1 (integrableOn_ann_ex1 b hb), hang,
    phiAnn_def, Real.rpow_zero]; ring

/-- Repaired drift bound: for every $\zeta < 1$, eventually $\mathcal{L}^{drift} V(x) \le
-p \zeta \phi^{drift}(x)$. -/
theorem example1_driftGeneratorPart_eventually_le {α β p η : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hηab : η < α * β) {b : State 1 → ℝ} (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) {ζ : ℝ} (hζ : ζ < 1) :
    ∀ᶠ x in cobounded (State 1),
      driftGeneratorPart (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
        (radialLyapunov φ p) x ≤ -p * ζ *
          phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p x := by
  have hev_rat := (tendsto_drift_div_phiAnn_zero (p := p) hηab hb_lim).eventually
    (eventually_lt_nhds (sub_pos.mpr hζ))
  filter_upwards [(eventually_abs_b_and_neg hb_lim).1, phiAnn_zero_pos (p := p) (α := α) hb_lim,
    example1_phiDrift_eq_phiAnn_zero hα0 hα2 hηab hb_lim, hev_rat, cobounded_norm_gt 1]
    with x ⟨_, hxb⟩ hann hphi_eq hrat hx1
  rw [driftGeneratorPart_ex1_eq hφ hx1 hxb, hphi_eq]
  have hcos : ‖example1Drift η x‖ * angleCos x (example1Drift η x) ≤ ‖example1Drift η x‖ :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_angleCos_le_one _ _))
      (norm_nonneg _)).trans_eq (mul_one _)
  have h1 := mul_le_mul_of_nonneg_left hcos
    (mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg x) (p - 1)))
  have h2 := ((div_lt_iff₀ hann).mp hrat).le; nlinarith

/-- Erratum witness: exact $\zeta = 1$ fails for $x = !₂[r]$ with large $r > 0$. -/
theorem example1_driftGeneratorPart_zeta_one_fails_pos {α β p η : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hηab : η < α * β) {b : State 1 → ℝ} (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ) :
    ∀ᶠ r : ℝ in atTop,
      (-p * 1) * phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
        p (!₂[r]) <
      driftGeneratorPart (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
        (radialLyapunov φ p) (!₂[r]) := by
  rcases (Metric.isCobounded_iff_closedBall_compl_subset (0 : State 1)).mp
    ((eventually_abs_b_and_neg hb_lim).1.and
      (example1_phiDrift_eq_phiAnn_zero (p := p) hα0 hα2 hηab hb_lim)) with ⟨R, hR⟩
  refine (eventually_gt_atTop (max R 1)).mono fun r hr ↦ ?_
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_right R 1) hr; have hr0 : 0 < r := by linarith
  have hnorm : ‖(!₂[r] : State 1)‖ = r := by rw [norm_lp2_one, abs_of_pos hr0]
  rcases hR (by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
      exact lt_of_le_of_lt (le_max_left R 1) hr) with ⟨⟨_, hxb⟩, hphi_eq⟩
  have hrp : 0 < r ^ η := Real.rpow_pos_of_pos hr0 _
  have hcos : angleCos (!₂[r] : State 1) (example1Drift η (!₂[r] : State 1)) = 1 := by
    rw [angleCos_eq_inner_div (norm_ne_zero_iff.mp (by rw [hnorm]; linarith))
        (norm_ne_zero_iff.mp (by
          rw [example1Drift_apply, hnorm, norm_lp2_one, abs_of_pos hrp]; exact hrp.ne')),
      example1Drift_apply, hnorm, norm_lp2_one, abs_of_pos hrp,
      show inner ℝ (!₂[r] : State 1) (!₂[r ^ η] : State 1) = r * r ^ η by
        rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm],
      div_self (mul_ne_zero hr0.ne' hrp.ne')]
  rw [driftGeneratorPart_ex1_eq hφ (by rw [hnorm]; exact hr1) hxb, hphi_eq, hcos, mul_one,
    example1Drift_apply, hnorm, norm_lp2_one, abs_of_pos hrp]
  linarith [mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hr0 (p - 1))) hrp]

/-! ### Compact Boundedness -/

private lemma radialLyapunov_smoothFlat_le {p : ℝ} (hp0 : 0 ≤ p) (y : State 1) :
    radialLyapunov (smoothFlatRadialBase 1) p y ≤ 1 + ‖y‖ ^ p := by
  have hφ :=
    (isSmoothRadialLyapunovBase_def _).mp (isSmoothRadialLyapunovBase_smoothFlatRadialBase 1)
  rw [radialLyapunov_def]
  have hle : smoothFlatRadialBase 1 y ≤ ‖y‖ := by
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · exact hφ.2.2.2 y hy
    · rw [hφ.2.2.1 y hy]
  linarith [Real.rpow_le_rpow (hφ.2.1 y) hle hp0]

/-- For continuous `b` and `V = radialLyapunov (smoothFlatRadialBase 1) p` ($0 < p < \alpha < 2$,
$\eta \ge 0$), `extendedGenerator` is bounded above on every compact set. -/
theorem bddAbove_extendedGenerator_example1_smoothFlat {α p η : ℝ} (_hα0 : 0 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hpα : p < α) (hη : 0 ≤ η) {b : State 1 → ℝ}
    (hb_cont : Continuous b) (K : Set (State 1)) (hK : IsCompact K) :
    BddAbove (extendedGenerator (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      (radialLyapunov (smoothFlatRadialBase 1) p) '' K) := by
  let V := radialLyapunov (smoothFlatRadialBase 1) p
  have hV_cd2 : ContDiff ℝ 2 V :=
    (contDiff_radialLyapunov_smoothFlatRadialBase 1 hp0).of_le (by norm_cast)
  have hV_base := isSmoothRadialLyapunovBase_smoothFlatRadialBase 1
  rcases hK.isBounded.subset_closedBall (0 : State 1) with ⟨R₀, hKR₀⟩; let R := max R₀ 1
  have hKR : K ⊆ Metric.closedBall (0 : State 1) R :=
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  rcases (isCompact_closedBall (0 : State 1) R).exists_bound_of_continuousOn
    hb_cont.continuousOn with ⟨M_b, hM_b⟩
  let B₀ := max M_b 1; have hB₀_pos : 0 < B₀ := zero_lt_one.trans_le (le_max_right M_b 1)
  have hfd_cont : Continuous (fderiv ℝ V) := hV_cd2.continuous_fderiv (by decide)
  have hit_cont : Continuous (iteratedFDeriv ℝ 2 V) := hV_cd2.continuous_iteratedFDeriv (by decide)
  rcases (isCompact_closedBall (0 : State 1) R).exists_bound_of_continuousOn
    hfd_cont.continuousOn with ⟨M₁r, hM₁⟩
  rcases (isCompact_closedBall (0 : State 1) (R + 1)).exists_bound_of_continuousOn
    hit_cont.continuousOn with ⟨M₂r, hM₂⟩
  let M₁ := max M₁r 0; let M₂ := max M₂r 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _; have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hℓ_cont : Continuous (example1Drift η) := by
    rw [show example1Drift η = fun x : State 1 ↦ (‖x‖ ^ η) • (!₂[1] : State 1) from
      funext fun x ↦ by ext i; fin_cases i; simp]
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hη).smul continuous_const
  rcases (isCompact_closedBall (0 : State 1) R).exists_bound_of_continuousOn
    (hfd_cont.clm_apply hℓ_cont).continuousOn with ⟨M_dr, hM_dr⟩
  let t₀ := 1 / B₀; have ht₀_pos : 0 < t₀ := div_pos zero_lt_one hB₀_pos
  let C_sm := M₂ * B₀ ^ 2; let C_lg := 2 + 2 * R ^ p + M₁
  let G : ℝ → ℝ := fun t ↦ if t ≤ t₀ then C_sm * t ^ 2 else C_lg + B₀ ^ p * t ^ p
  have hG_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) * G t) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀_pos.le]
    refine (IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le
        ht₀_pos.le).mp (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < 1 - α))).const_mul C_sm) (fun t ht ↦ ?_) measurableSet_Ioc).union
      (IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1)
        ht₀_pos).const_mul C_lg).add ((integrableOn_Ioi_rpow_of_lt
        (by linarith : p - 1 - α < -1) ht₀_pos).const_mul (B₀ ^ p)))
        (fun t ht ↦ ?_) measurableSet_Ioi)
    · dsimp only [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, ← Real.rpow_two t,
        mul_left_comm, ← Real.rpow_add ht.1, show (-1 - α) + 2 = 1 - α by ring, mul_comm]
    · dsimp only [Pi.add_apply, G]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
        mul_add, mul_comm (t ^ (-1 - α)) C_lg, mul_left_comm (t ^ (-1 - α)),
        ← Real.rpow_add (lt_trans ht₀_pos ht), show (-1 - α) + p = p - 1 - α by ring]
  refine ⟨M_dr + ∫ t in Set.Ioi 0, t ^ (-1 - α) * G t, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hb_bd : |b x| ≤ B₀ := (hM_b x (hKR hx)).trans (le_max_left _ _)
  have hx_bd : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
  let g : State 1 → ℝ := fun u ↦ V (x + example1Jump b x u) - V x -
    if ‖example1Jump b x u‖ ≤ 1 then fderiv ℝ V x (example1Jump b x u) else 0
  have hg_meas : Measurable g :=
    ((hV_cd2.continuous.comp (continuous_const.add ((continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).smul continuous_const))).sub
        continuous_const).measurable.sub (Measurable.ite
      (measurableSet_le (measurable_jump b x).norm measurable_const)
      ((fderiv ℝ V x).continuous.measurable.comp (measurable_jump b x)) measurable_const)
  have hg_bd : ∀ t ∈ Set.Ioi (0 : ℝ), |g (fin1Equiv t)| ≤ G t := fun t ht ↦ by
    have ht0 : 0 < t := ht; let j := example1Jump b x (fin1Equiv t)
    have hkt : ‖j‖ = |b x| * t := by rw [norm_jump_eq, abs_of_pos ht0]
    by_cases ht_le : t ≤ t₀
    · have hk1 : ‖j‖ ≤ 1 := by
        rw [hkt]; exact (mul_le_mul_of_nonneg_right hb_bd ht0.le).trans
          ((mul_le_mul_of_nonneg_left ht_le hB₀_pos.le).trans_eq (mul_one_div_cancel hB₀_pos.ne'))
      rw [show g (fin1Equiv t) = V (x + j) - V x - fderiv ℝ V x j by
          dsimp [g, j]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk1 h],
        taylor_integral_remainder_contDiff2 (fun θ _ ↦ hV_cd2.contDiffAt), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_sm * t ^ 2)
          fun θ hθ ↦ ?_).trans_eq (by rw [sub_zero, abs_one, mul_one]; simp [G, ht_le])
      rw [Set.uIoc_of_le zero_le_one] at hθ
      have hmem : x + θ • j ∈ Metric.closedBall (0 : State 1) (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_add_le _ _).trans (add_le_add hx_bd (by
          rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
          exact (mul_le_mul hθ.2 hk1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
      have hnorm2 : ∏ i : Fin 2, ‖![j, j] i‖ ≤ (B₀ * t) ^ 2 := by
        rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq, hkt]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) ht0.le)
          (mul_le_mul_of_nonneg_right hb_bd ht0.le) 2
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        (((iteratedFDeriv ℝ 2 V (x + θ • j)).le_opNorm ![j, j]).trans
          (mul_le_mul ((hM₂ _ hmem).trans (le_max_left _ _)) hnorm2
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM₂_nn))
        (norm_nonneg _) zero_le_one).trans_eq (by dsimp [C_sm]; ring)
    · have h2 := Real.rpow_add_le_add_rpow (norm_nonneg x) (mul_nonneg hB₀_pos.le ht0.le)
        hp0.le hp1.le
      rw [Real.mul_rpow hB₀_pos.le ht0.le] at h2
      have hnorm_sum : ‖x + j‖ ^ p ≤ R ^ p + B₀ ^ p * t ^ p :=
        (Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le x j).trans (add_le_add_right
          (hkt.symm ▸ mul_le_mul_of_nonneg_right hb_bd ht0.le) _)) hp0.le).trans
          (h2.trans (add_le_add_left (Real.rpow_le_rpow (norm_nonneg x) hx_bd hp0.le) _))
      have hVdiff : |V (x + j) - V x| ≤ 2 + 2 * R ^ p + B₀ ^ p * t ^ p := by
        have hxp := Real.rpow_le_rpow (norm_nonneg x) hx_bd hp0.le
        rw [abs_le]; constructor <;> linarith [one_le_radialLyapunov hV_base p (x + j),
          radialLyapunov_smoothFlat_le hp0.le (x + j), one_le_radialLyapunov hV_base p x,
          radialLyapunov_smoothFlat_le hp0.le x]
      have hif : |if ‖j‖ ≤ 1 then fderiv ℝ V x j else 0| ≤ M₁ := by
        split_ifs with hk1
        · exact ((fderiv ℝ V x).le_opNorm j).trans ((mul_le_mul ((hM₁ x (hKR hx)).trans
            (le_max_left _ _)) hk1 (norm_nonneg _) hM₁_nn).trans_eq (mul_one M₁))
        · simpa [abs_zero] using hM₁_nn
      dsimp [G]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_le]
      exact (abs_sub _ _).trans (by dsimp [C_lg]; linarith)
  have hpre : Set.Ioi 0 ∩ fin1Equiv ⁻¹' puncturedState 1 = Set.Ioi 0 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, mem_puncturedState_iff,
      and_iff_left_iff_imp]; exact fun ht ↦ fin1Equiv_ne_zero ht
  have hlhs : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - α) • g (fin1Equiv t)) (Set.Ioi 0) volume := by
    refine hG_int.mono' ((measurable_id.pow_const (-1 - α)).smul
      (hg_meas.comp fin1Equiv.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact mul_le_mul_of_nonneg_left (hg_bd t ht) (Real.rpow_nonneg ht.le _)
  rw [extendedGenerator_def]; refine add_le_add ((le_abs_self _).trans (hM_dr x (hKR hx))) ?_
  rw [setIntegral_alphaStable (measurableSet_puncturedState 1), hpre]
  exact integral_mono_ae hlhs hG_int (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg_bd t ht)) (Real.rpow_nonneg ht.le _))

/-! ### Three Regimes -/

private def Ex1Ratios (α p lam η C_big C_large : ℝ) (b : State 1 → ℝ) : Prop :=
  let ν := alphaStableOneSidedMeasure α; let k := example1Jump b; let ℓ := example1Drift η
  Tendsto (fun x ↦ phiBig k ν p lam x / phiDrift ℓ k ν p x) (cobounded (State 1)) (𝓝 C_big) ∧
  Tendsto (fun x ↦ phiLarge k ν p x / phiDrift ℓ k ν p x) (cobounded (State 1)) (𝓝 C_large) ∧
  Tendsto (fun x ↦ phiBallPlus k ν p lam x / phiDrift ℓ k ν p x) (cobounded (State 1)) (𝓝 0) ∧
  Tendsto (fun x ↦ phiBallMinus k ν p lam x / phiDrift ℓ k ν p x) (cobounded (State 1)) (𝓝 0)

private lemma ex1_constants_of_ratios {α p lam η C_big C_large : ℝ} {b : State 1 → ℝ}
    (h : Ex1Ratios α p lam η C_big C_large b) :
    constBig (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p lam =
      (C_big : EReal) ∧
    constLarge (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p =
      (C_large : EReal) ∧
    constTildeDriftPlus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 ∧
    constTildeDriftMinus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 := by
  have hnb : NeBot (cobounded (State 1)) := NormedSpace.cobounded_neBot ℝ (State 1)
  have ls {f : State 1 → ℝ} {c : ℝ} (hf : Tendsto f (cobounded (State 1)) (𝓝 c)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hf).limsup_eq
  have li {f : State 1 → ℝ} {c : ℝ} (hf : Tendsto f (cobounded (State 1)) (𝓝 c)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hf).liminf_eq
  rw [constBig_def, constLarge_def, constTildeDriftPlus_def, constTildeDriftMinus_def]
  exact ⟨ls h.1, ls h.2.1, ls h.2.2.1, li h.2.2.2⟩

private lemma continuous_radialLyapunov_self {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    {p : ℝ} (hp : 0 ≤ p) : Continuous (radialLyapunov φ p) := by
  rw [show radialLyapunov φ p = fun x ↦ 1 + φ x ^ p from funext (radialLyapunov_def φ p)]
  exact continuous_const.add (((isSmoothRadialLyapunovBase_def φ).mp hφ).1.continuous.rpow_const
    fun _ ↦ Or.inr hp)

private lemma example1_lyapunov_of_bddAbove {α β p lam η C_big C_large L_f : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp1 : p < 1) (hpα : p < α)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ} (hb_lim : IsEx1B b β)
    {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    (hL_bdd : ∀ K : Set (State 1), IsCompact K → BddAbove (extendedGenerator (example1Drift η)
      (example1Jump b) (alphaStableOneSidedMeasure α) (radialLyapunov φ p) '' K))
    (hrat : Ex1Ratios α p lam η C_big C_large b) {f : ℝ → ℝ} (hf_rate : IsValidRateFunction f)
    (hfV_cont : Continuous (fun x : State 1 ↦ f (radialLyapunov φ p x)))
    (hf_lim : Tendsto (fun x : State 1 ↦ f (radialLyapunov φ p x) /
      phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p x)
      (cobounded (State 1)) (𝓝 L_f)) (hL_f : L_f < p - C_big - C_large) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov φ p) f C' := by
  let ν := alphaStableOneSidedMeasure α; let k := example1Jump b; let ℓ := example1Drift η
  let V := radialLyapunov φ p
  let δ := (p - C_big - C_large - L_f) / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  let ζ := 1 - δ / p; have hζ : ζ < 1 := by dsimp [ζ]; linarith [div_pos hδ hp0]
  have hpζ : p * ζ = p - δ := by dsimp [ζ]; field_simp [hp0.ne']
  have hint_b := (eventually_abs_b_and_neg hb_lim).1
  have hev_L := lemma1_generator_upper_bound_asymptotic ℓ k ν hφ hp0 hp1 hlam0 hlam1
    (Eventually.of_forall (measurable_jump b)) (hint_b.mono fun _ hx ↦ integrableOn_ann_ex1 b hx.1)
    (hint_b.mono fun _ hx ↦
      integrableOn_ball_sq_ex1 hα2 b hx.1 _ (Real.rpow_nonneg (norm_nonneg _) _))
    (hint_b.and (cobounded_norm_gt 1) |>.mono fun _ ⟨hx, hx1⟩ ↦
      integrableOn_large_p_ex1 hpα b hx.1 hx1)
    (example1_driftGeneratorPart_eventually_le hα0 hα2 hp0 hηab hb_lim hφ hζ) (1 / 2) (by norm_num)
  have hQ := (((((hrat.2.2.1.const_mul (1 + 1 / 2 : ℝ)).add
    (hrat.2.2.2.const_mul ((1 - 1 / 2 : ℝ) * (p - 2)))).const_mul (p / 2)).const_add
      (-p * ζ)).add hrat.1).add hrat.2.1; simp only [mul_zero, add_zero] at hQ
  have hev_cob : ∀ᶠ x in cobounded (State 1), extendedGenerator ℓ k ν V x ≤ -f (V x) := by
    filter_upwards [hev_L, hQ.eventually (eventually_lt_nhds (show -p * ζ + C_big + C_large <
        -p * ζ + C_big + C_large + δ by linarith)),
      hf_lim.eventually (eventually_lt_nhds (show L_f < L_f + δ by linarith)),
      phiAnn_zero_pos (p := p) (α := α) hb_lim,
      example1_phiDrift_eq_phiAnn_zero (p := p) hα0 hα2 hηab hb_lim]
      with x hLx hQx hfx hann hpeq
    have hpos : 0 < phiDrift ℓ k ν p x := hpeq.symm ▸ hann
    have h1 := ((div_lt_iff₀ hpos).mp hfx).le; have hm := mul_le_mul_of_nonneg_right hQx.le hpos.le
    dsimp only [ℓ, k, ν] at hpos hLx hm ⊢
    field_simp [hpos.ne'] at hm
    have hgap : L_f + δ ≤ -(-p * ζ + C_big + C_large + δ) := by
      rw [neg_mul, hpζ]; dsimp [δ]; linarith
    nlinarith
  rcases (Metric.isCobounded_iff_closedBall_compl_subset (0 : State 1)).mp hev_cob with ⟨R, hR⟩
  have hcomp := isCompact_closedBall (0 : State 1) R
  rcases hL_bdd _ hcomp with ⟨M_L, hM_L⟩; rcases (hcomp.image hfV_cont).bddAbove with ⟨M_V, hM_V⟩
  refine ⟨max 1 (M_L + M_V), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
  rw [satisfiesGeneratorLyapunov_def]
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), isNormLike_radialLyapunov hφ hp0,
    hf_rate, one_le_radialLyapunov hφ p, fun x ↦ ?_⟩
  rcases le_or_gt (dist x 0) R with hxR | hxR
  · have hxB : x ∈ Metric.closedBall (0 : State 1) R := Metric.mem_closedBall.mpr hxR
    linarith [hM_L ⟨x, hxB, rfl⟩, hM_V ⟨x, hxB, rfl⟩, le_max_right 1 (M_L + M_V)]
  · have hle : extendedGenerator ℓ k ν V x ≤ -f (V x) :=
      hR (by rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]; exact hxR)
    linarith [hle, le_trans zero_le_one (le_max_left (1 : ℝ) (M_L + M_V))]

private lemma example1_rpow_of_bddAbove {α β p lam η C_big C_large L_dr γ C : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hp0 : 0 < p) (hp1 : p < 1) (hpα : p < α)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ} (hb_lim : IsEx1B b β)
    {φ : State 1 → ℝ} (hφ : IsSmoothRadialLyapunovBase φ)
    (hL_bdd : ∀ K : Set (State 1), IsCompact K → BddAbove (extendedGenerator (example1Drift η)
      (example1Jump b) (alphaStableOneSidedMeasure α) (radialLyapunov φ p) '' K))
    (hL_dr : 0 < L_dr) (hdr : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η)
      (example1Jump b) (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ γ) (cobounded (State 1)) (𝓝 L_dr))
    (hrat : Ex1Ratios α p lam η C_big C_large b) (hγ0 : 0 < γ) (hγp : γ ≤ p) (hC0 : 0 < C)
    (hC_lt : C < (p - C_big - C_large) * L_dr) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov φ p) (fun u ↦ C * u ^ (γ / p)) C' := by
  have hV_lim : Tendsto (fun x : State 1 ↦ radialLyapunov φ p x ^ (γ / p) / ‖x‖ ^ γ)
      (cobounded (State 1)) (𝓝 1) := by
    have h1 := (Real.continuousAt_rpow_const (1 + 0 : ℝ) (γ / p)
      (Or.inl (by norm_num))).tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_norm_rpow_neg hp0))
    rw [add_zero, Real.one_rpow] at h1
    refine h1.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_)
    have hx0 : 0 < ‖x‖ := by linarith
    have hxp : 0 < ‖x‖ ^ p := Real.rpow_pos_of_pos hx0 p
    dsimp only [Function.comp_apply]
    rw [radialLyapunov_eq_of_one_lt_norm hφ p hx1,
      show 1 + ‖x‖ ^ p = ‖x‖ ^ p * (1 + ‖x‖ ^ (-p)) by
        rw [mul_add, mul_one, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]; ring,
      Real.mul_rpow hxp.le (by positivity), ← Real.rpow_mul hx0.le, mul_div_cancel₀ _ hp0.ne']
    field_simp [(Real.rpow_pos_of_pos hx0 γ).ne']
  have hf_lim : Tendsto (fun x : State 1 ↦ (C * radialLyapunov φ p x ^ (γ / p)) /
      phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p x)
      (cobounded (State 1)) (𝓝 (C / L_dr)) := by
    have h := (hV_lim.const_mul C).div hdr hL_dr.ne'; rw [mul_one] at h
    refine h.congr' ((cobounded_norm_gt 0).mono fun x hx0 ↦ ?_); dsimp only [Pi.div_apply]
    rw [mul_div_assoc', div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hx0 _).ne']
  exact example1_lyapunov_of_bddAbove hα0 hα2 hp0 hp1 hpα hlam0 hlam1 hηab hb_lim hφ hL_bdd hrat
    (isValidRateFunction_rpow hC0 hγ0 hγp)
    (continuous_const.mul ((continuous_radialLyapunov_self hφ hp0.le).rpow_const fun x ↦
      Or.inl (by linarith [one_le_radialLyapunov hφ p x]))) hf_lim ((div_lt_iff₀ hL_dr).mpr hC_lt)

/-! #### Regime 1: $\alpha \in (1, 2)$ -/

private lemma example1_ratios_gt_one {α β p lam η : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : IsEx1B b β) : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η)
      (example1Jump b) (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ (p - 1 + α * β))
      (cobounded (State 1)) (𝓝 ((α - 1)⁻¹)) ∧ Ex1Ratios α p lam η 0 0 b := by
  have hL : (α - 1)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have hdr0 := example1_phiAnn_tendsto_gt_one (p := p) hα le_rfl zero_lt_one hb_lim
  simp only [zero_mul, add_zero] at hdr0
  have hdr : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ (p - 1 + α * β))
      (cobounded (State 1)) (𝓝 ((α - 1)⁻¹)) :=
    hdr0.congr' ((example1_phiDrift_eq_phiAnn_zero (p := p) (by linarith) hα2 hηab
      hb_lim).mono fun _ hx ↦ by dsimp only; rw [hx])
  have hball := example1_phiBall_tendsto (α := α) (p := p) hα2 hlam0.le hb_lim
  have hballexp : p - 2 + α * β + lam * (2 - α) < p - 1 + α * β := by
    nlinarith [show lam * (2 - α) < 1 by nlinarith]
  exact ⟨hdr,
    tendsto_ratio_rpow_zero (by nlinarith : p - 1 + α * β + lam * (1 - α) < p - 1 + α * β) hL
      (((example1_phiAnn_tendsto_gt_one (p := p) hα hlam0.le hlam1 hb_lim).const_mul
        (p / 2)).congr fun x ↦ by rw [example1_phiBig_eq, mul_div_assoc]) hdr,
    tendsto_ratio_rpow_zero (by linarith : p - α + α * β < p - 1 + α * β) hL
      (example1_phiLarge_tendsto (by linarith) hb_lim) hdr,
    tendsto_ratio_rpow_zero hballexp hL hball.1 hdr,
    tendsto_ratio_rpow_zero hballexp hL hball.2 hdr⟩

/-- Exact comparison constants for Example 1 in Regime 1 ($\alpha \in (1, 2)$). -/
theorem example1_constants_alpha_gt_one {α β p lam η : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hp1 : p < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    constBig (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p lam = 0 ∧
    constLarge (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p = 0 ∧
    constTildeDriftPlus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 ∧
    constTildeDriftMinus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 :=
  ex1_constants_of_ratios (example1_ratios_gt_one hα hα2 hp1 hlam0 hlam1 hηab hb_lim).2

/-- Generator Lyapunov inequality in Regime 1 ($\alpha \in (1, 2)$) for
$0 < C < p / (\alpha - 1)$. -/
theorem example1_alpha_gt_one {α β p lam η C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (h1p : 1 - p < α * β) (hab1 : α * β ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hC_lt : C < p / (α - 1)) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov (smoothFlatRadialBase 1) p)
      (fun u ↦ C * u ^ ((p - 1 + α * β) / p)) C' := by
  have h := example1_ratios_gt_one hα hα2 hp1 hlam0 hlam1 hηab hb_lim
  exact example1_rpow_of_bddAbove (by linarith) hα2 hp0 hp1 (by linarith) hlam0.le hlam1 hηab hb_lim
    (isSmoothRadialLyapunovBase_smoothFlatRadialBase 1)
    (bddAbove_extendedGenerator_example1_smoothFlat (by linarith) hα2 hp0 hp1 (by linarith)
      hη0.le hb_lip.choose_spec.continuous) (inv_pos.mpr (by linarith : 0 < α - 1)) h.1 h.2
    (by linarith) (by linarith) hC0 (by simpa [sub_zero, div_eq_mul_inv] using hC_lt)

/-- Paper constant specialization in Regime 1 ($\alpha \in (1, 2)$) for $0 < C \le p$. -/
theorem example1_alpha_gt_one_paper_const {α β p lam η C : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hp0 : 0 < p) (hp1 : p < 1) (h1p : 1 - p < α * β) (hab1 : α * β ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hCp : C ≤ p) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov (smoothFlatRadialBase 1) p)
      (fun u ↦ C * u ^ ((p - 1 + α * β) / p)) C' :=
  example1_alpha_gt_one hα hα2 hp0 hp1 h1p hab1 hlam0 hlam1 hη0 hηab hb_lip hb_lim hC0
    (hCp.trans_lt ((lt_div_iff₀ (by linarith : 0 < α - 1)).mpr (by nlinarith)))

/-! #### Regime 2: $\alpha \in (0, 1)$ -/

private lemma regime2_p_lt_alpha {α p : ℝ} (hα1 : α < 1) (hp0 : 0 < p)
    (hquad : p ^ 2 - p * α + 2 * (1 - α) < 0) : p < α ∧ 0 < p / 2 - (1 - α) / (α - p) := by
  have hpα : p < α := by nlinarith
  refine ⟨hpα, ?_⟩
  rw [show p / 2 - (1 - α) / (α - p) = -(p ^ 2 - p * α + 2 * (1 - α)) / (2 * (α - p)) by
    field_simp [show α - p ≠ 0 by linarith]; ring]
  exact div_pos (by linarith) (by linarith)

private lemma example1_ratios_lt_one {α β p lam η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hpα : p < α) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : IsEx1B b β) : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η)
      (example1Jump b) (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ (p - α + α * β))
      (cobounded (State 1)) (𝓝 ((1 - α)⁻¹)) ∧
      Ex1Ratios α p lam η (p / 2) ((1 - α) / (α - p)) b := by
  have hL : (1 - α)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have hdr : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) p x / ‖x‖ ^ (p - α + α * β))
      (cobounded (State 1)) (𝓝 ((1 - α)⁻¹)) :=
    (example1_phiAnn_tendsto_lt_one (p := p) hα1 le_rfl zero_lt_one hb_lim).congr'
      ((example1_phiDrift_eq_phiAnn_zero (p := p) hα0 (by linarith) hηab hb_lim).mono
        fun _ hx ↦ by dsimp only; rw [hx])
  have hball := example1_phiBall_tendsto (α := α) (p := p) (by linarith) hlam0.le hb_lim
  have hballexp : p - 2 + α * β + lam * (2 - α) < p - α + α * β := by
    nlinarith [show (1 - lam) * (2 - α) > 0 by nlinarith]
  have heq1 : ((p / 2) * (1 - α)⁻¹) / (1 - α)⁻¹ = p / 2 := by field_simp [hL]
  have heq2 : (α - p)⁻¹ / (1 - α)⁻¹ = (1 - α) / (α - p) := by
    rw [div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  exact ⟨hdr, heq1 ▸ tendsto_ratio_rpow_const hL
      (((example1_phiAnn_tendsto_lt_one (p := p) hα1 hlam0.le hlam1 hb_lim).const_mul
        (p / 2)).congr fun x ↦ by rw [example1_phiBig_eq, mul_div_assoc]) hdr,
    heq2 ▸ tendsto_ratio_rpow_const hL (example1_phiLarge_tendsto hpα hb_lim) hdr,
    tendsto_ratio_rpow_zero hballexp hL hball.1 hdr,
    tendsto_ratio_rpow_zero hballexp hL hball.2 hdr⟩

/-- Exact comparison constants for Example 1 in Regime 2 ($\alpha \in (0, 1)$). -/
theorem example1_constants_alpha_lt_one {α β p lam η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hpα : p < α) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lim : Tendsto (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1)) :
    constBig (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p lam =
      ((p / 2 : ℝ) : EReal) ∧
    constLarge (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α) p =
      (((1 - α) / (α - p) : ℝ) : EReal) ∧
    constTildeDriftPlus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 ∧
    constTildeDriftMinus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure α)
      p lam = 0 :=
  ex1_constants_of_ratios (example1_ratios_lt_one hα0 hα1 hpα hlam0 hlam1 hηab hb_lim).2

/-- Generator Lyapunov inequality in Regime 2 ($\alpha \in (0, 1)$). -/
theorem example1_alpha_lt_one {α β p lam η C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hquad : p ^ 2 - p * α + 2 * (1 - α) < 0) (hβ1 : β < 1) (hαp : α - p < α * β)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η) (hηab : η < α * β) {b : State 1 → ℝ}
    (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hC_lt : C < (p / 2 - (1 - α) / (α - p)) / (1 - α)) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov (smoothFlatRadialBase 1) p)
      (fun u ↦ C * u ^ ((p - α + α * β) / p)) C' := by
  obtain ⟨hpα, _⟩ := regime2_p_lt_alpha hα1 hp0 hquad
  have h := example1_ratios_lt_one hα0 hα1 hpα hlam0 hlam1 hηab hb_lim
  exact example1_rpow_of_bddAbove hα0 (by linarith) hp0 hp1 hpα hlam0.le hlam1 hηab hb_lim
    (isSmoothRadialLyapunovBase_smoothFlatRadialBase 1)
    (bddAbove_extendedGenerator_example1_smoothFlat hα0 (by linarith) hp0 hp1 hpα hη0.le
      hb_lip.choose_spec.continuous) (inv_pos.mpr (by linarith : 0 < 1 - α)) h.1 h.2
    (by linarith) (by nlinarith) hC0 (by convert hC_lt using 1; rw [div_eq_mul_inv]; ring)

/-- Paper constant specialization in Regime 2 ($\alpha \in (0, 1)$) for
$0 < C \le p/2 - (1-\alpha)/(\alpha - p)$. -/
theorem example1_alpha_lt_one_paper_const {α β p lam η C : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hquad : p ^ 2 - p * α + 2 * (1 - α) < 0) (hβ1 : β < 1)
    (hαp : α - p < α * β) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η) (hηab : η < α * β)
    {b : State 1 → ℝ} (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hCp : C ≤ p / 2 - (1 - α) / (α - p)) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure α) (radialLyapunov (smoothFlatRadialBase 1) p)
      (fun u ↦ C * u ^ ((p - α + α * β) / p)) C' :=
  example1_alpha_lt_one hα0 hα1 hp0 hp1 hquad hβ1 hαp hlam0 hlam1 hη0 hηab hb_lip hb_lim hC0
    (hCp.trans_lt ((lt_div_iff₀ (by linarith : 0 < 1 - α)).mpr
      (by nlinarith [(regime2_p_lt_alpha hα1 hp0 hquad).2])))

/-! #### Regime 3: $\alpha = 1$ -/

private lemma example1_ratios_eq_one {β p lam η : ℝ} (hp1 : p < 1) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hηb : η < β) {b : State 1 → ℝ} (hb_lim : IsEx1B b β) :
    Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure 1) p x / (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖))
      (cobounded (State 1)) (𝓝 1) ∧ Ex1Ratios 1 p lam η ((p / 2) * (1 - lam)) 0 b := by
  have hdr : Tendsto (fun x : State 1 ↦ phiDrift (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure 1) p x / (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖))
      (cobounded (State 1)) (𝓝 1) := by
    simpa using (example1_phiAnn_tendsto_eq_one (p := p) le_rfl zero_lt_one hb_lim).congr'
      ((example1_phiDrift_eq_phiAnn_zero (p := p) zero_lt_one one_lt_two
        (by simpa using hηb) hb_lim).mono fun _ hx ↦ by rw [hx])
  have hbig : Tendsto (fun x : State 1 ↦ phiBig (example1Jump b) (alphaStableOneSidedMeasure 1)
      p lam x / phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1) p x)
      (cobounded (State 1)) (𝓝 ((p / 2) * (1 - lam))) := by
    have h1 := ((example1_phiAnn_tendsto_eq_one (p := p) hlam0.le hlam1 hb_lim).const_mul
      (p / 2)).div hdr one_ne_zero; rw [div_one] at h1
    refine h1.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_); dsimp only [Pi.div_apply]
    rw [example1_phiBig_eq, mul_div_assoc, div_div_div_cancel_right₀
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx1)).ne', mul_div_assoc]
  have hball := example1_phiBall_tendsto (α := 1) (β := β) (p := p) one_lt_two hlam0.le hb_lim
  exact ⟨hdr, hbig,
    tendsto_ratio_rpow_log_zero (a := p - 1 + β) le_rfl one_ne_zero
      ((example1_phiLarge_tendsto (α := 1) (β := β) hp1 hb_lim).congr fun x ↦ by rw [one_mul]) hdr,
    tendsto_ratio_rpow_log_zero (a := p - 2 + β + lam) (by linarith) one_ne_zero
      (hball.1.congr fun x ↦ by rw [one_mul, show (2 - 1 : ℝ) = 1 by norm_num, mul_one]) hdr,
    tendsto_ratio_rpow_log_zero (a := p - 2 + β + lam) (by linarith) one_ne_zero
      (hball.2.congr fun x ↦ by rw [one_mul, show (2 - 1 : ℝ) = 1 by norm_num, mul_one]) hdr⟩

/-- Exact comparison constants for Example 1 in Regime 3 ($\alpha = 1$). -/
theorem example1_constants_alpha_eq_one {β p lam η : ℝ} (hp1 : p < 1) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hηb : η < β) {b : State 1 → ℝ} (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1)) :
    constBig (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1) p lam =
      (((p / 2) * (1 - lam) : ℝ) : EReal) ∧
    constLarge (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1) p = 0 ∧
    constTildeDriftPlus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1)
      p lam = 0 ∧
    constTildeDriftMinus (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1)
      p lam = 0 :=
  ex1_constants_of_ratios (example1_ratios_eq_one hp1 hlam0 hlam1 hηb hb_lim).2

/-- For $C > 0$ and $0 < q < 1$, `example1ShiftedLogRate C q` is a valid rate function. -/
theorem isValidRateFunction_example1ShiftedLogRate {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q)
    (hq1 : q < 1) : IsValidRateFunction (example1ShiftedLogRate C q) := by
  let M := example1LogRateThreshold q; have hqM : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hlogM : Real.log M = 1 / (q * (1 - q)) := by
    dsimp [M]; rw [example1LogRateThreshold_def, Real.log_exp]
  have hM1 : 1 < M := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hqM)
  let f := example1ShiftedLogRate C q
  let f₁ : ℝ → ℝ := fun u ↦ C * (u + M) ^ (q - 1) * (q * Real.log (u + M) + 1)
  let f₂ : ℝ → ℝ := fun u ↦ C * (u + M) ^ (q - 2) * (q * (q - 1) * Real.log (u + M) + 2 * q - 1)
  have hpos_all : ∀ u ≥ 0, 0 < f u := fun u hu ↦
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)) (Real.log_pos (by linarith))
  have hf_hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (f₁ u) u := fun u hu ↦ by
    have huM : 0 < u + M := by linarith
    have ha := (hasDerivAt_id u).add_const M
    refine (((ha.rpow_const (Or.inl huM.ne')).const_mul C).mul
      ((Real.hasDerivAt_log huM.ne').comp u ha)).congr_deriv ?_
    have hmul : (u + M) ^ (q - 1) * (u + M) = (u + M) ^ q := by
      rw [← Real.rpow_add_one huM.ne', sub_add_cancel]
    dsimp [f₁]; field_simp [huM.ne']; rw [← hmul]; ring
  have hf₁_hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt f₁ (f₂ u) u := fun u hu ↦ by
    have huM : 0 < u + M := by linarith
    have ha := (hasDerivAt_id u).add_const M
    refine (((ha.rpow_const (Or.inl huM.ne')).const_mul C).mul
      (((Real.hasDerivAt_log huM.ne').comp u ha).const_mul q |>.add_const 1)).congr_deriv ?_
    have hmul : (u + M) ^ (q - 1) * (u + M)⁻¹ = (u + M) ^ (q - 2) := by
      rw [← Real.rpow_neg_one (u + M), ← Real.rpow_add huM]; congr 1; ring
    dsimp [f₂]; rw [show q - 1 - 1 = q - 2 by ring, mul_one,
      show C * (u + M) ^ (q - 1) * (q * (u + M)⁻¹) =
        C * q * ((u + M) ^ (q - 1) * (u + M)⁻¹) by ring, hmul]; ring
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    fun u hu ↦ (hf_hd u hu).continuousAt.continuousWithinAt
  have hderiv_eq : Set.EqOn (deriv f) f₁ (Set.Ioi 0) := fun u hu ↦ (hf_hd u (le_of_lt hu)).deriv
  have hd_diff1 : ∀ u ∈ interior (Set.Ici (0 : ℝ)), DifferentiableAt ℝ f u := fun u hu ↦ by
    rw [interior_Ici] at hu; exact (hf_hd u (le_of_lt hu)).differentiableAt
  have hd2 : ∀ u : ℝ, 0 < u → HasDerivAt (deriv f) (f₂ u) u := fun u hu0 ↦ (hf₁_hd u
    hu0.le).congr_of_eventuallyEq (hderiv_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu0))
  rw [isValidRateFunction_def]
  refine ⟨fun u hu ↦ hpos_all u (by linarith), f, fun _ _ ↦ rfl, fun u hu ↦ (hpos_all u hu).le,
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
      (fun u hu ↦ (hd_diff1 u hu).differentiableWithinAt) fun u hu ↦ by
        rw [interior_Ici] at hu; have hu0 : 0 < u := hu; rw [hderiv_eq hu0]
        exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))
          (add_nonneg (mul_nonneg hq0.le (Real.log_nonneg (by linarith))) zero_le_one),
    concaveOn_of_deriv2_nonpos (convex_Ici 0) hf_cont
      (fun u hu ↦ (hd_diff1 u hu).differentiableWithinAt) (fun u hu ↦ by
        rw [interior_Ici] at hu; exact (hd2 u hu).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        rw [interior_Ici] at hu; have hu0 : 0 < u := hu; change deriv (deriv f) u ≤ 0
        rw [(hd2 u hu0).deriv]
        have hlog_ge : 1 / (q * (1 - q)) ≤ Real.log (u + M) :=
          hlogM ▸ Real.log_le_log (by linarith) (by linarith)
        have hprod : q * (q - 1) * Real.log (u + M) ≤ -1 := by
          have h := mul_le_mul_of_nonpos_left hlog_ge (by nlinarith : q * (q - 1) ≤ 0)
          have hcalc : q * (q - 1) * (1 / (q * (1 - q))) = -1 := by field_simp [hqM.ne']; ring
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)) (by linarith)⟩

/-- Generator Lyapunov inequality in Regime 3 ($\alpha = 1$) for $0 < C < (1 + \lambda) / 2$. -/
theorem example1_alpha_eq_one {β p lam η C : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ1 : β < 1)
    (h1p : 1 - p < β) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η) (hηb : η < β)
    {b : State 1 → ℝ} (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hC_lt : C < (1 + lam) / 2) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure 1) (radialLyapunov (smoothFlatRadialBase 1) p)
      (example1ShiftedLogRate C ((p - 1 + β) / p)) C' := by
  let φ := smoothFlatRadialBase 1; have hφ := isSmoothRadialLyapunovBase_smoothFlatRadialBase 1
  let q := (p - 1 + β) / p
  have hq0 : 0 < q := div_pos (by linarith) hp0
  have hq1 : q < 1 := (div_lt_one hp0).mpr (by linarith)
  let T := example1LogRateThreshold q
  have hT_pos : 0 < T := by dsimp [T]; rw [example1LogRateThreshold_def]; positivity
  have h := example1_ratios_eq_one hp1 hlam0 hlam1 hηb hb_lim
  have hw : Tendsto (fun x : State 1 ↦ 1 + (1 + T) * ‖x‖ ^ (-p)) (cobounded (State 1)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_norm_rpow_neg hp0).const_mul (1 + T))
  have hlog_div : Tendsto (fun x : State 1 ↦
      Real.log (1 + (1 + T) * ‖x‖ ^ (-p)) / Real.log ‖x‖) (cobounded (State 1)) (𝓝 0) := by
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hw).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop)
  have hf_lim : Tendsto (fun x : State 1 ↦
      example1ShiftedLogRate C q (radialLyapunov φ p x) / (‖x‖ ^ (p - 1 + β) * Real.log ‖x‖))
      (cobounded (State 1)) (𝓝 (C * p)) := by
    have hlim := (((Real.continuousAt_rpow_const (1 : ℝ) q (Or.inl one_ne_zero)).tendsto.comp
      hw).mul ((tendsto_const_nhds (x := p)).add hlog_div)).const_mul C
    rw [Real.one_rpow, one_mul, add_zero] at hlim
    refine hlim.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_)
    have hx0 : 0 < ‖x‖ := by linarith
    have hxp : 0 < ‖x‖ ^ p := Real.rpow_pos_of_pos hx0 p
    have hw_pos : 0 < 1 + (1 + T) * ‖x‖ ^ (-p) := by positivity
    have hsum : radialLyapunov φ p x + T = ‖x‖ ^ p * (1 + (1 + T) * ‖x‖ ^ (-p)) := by
      rw [radialLyapunov_eq_of_one_lt_norm hφ p hx1, mul_add, mul_one, ← mul_assoc,
        mul_comm (‖x‖ ^ p), mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]; ring
    dsimp only [Function.comp_apply]
    rw [example1ShiftedLogRate_apply, hsum, Real.mul_rpow hxp.le hw_pos.le,
      ← Real.rpow_mul hx0.le, show p * q = p - 1 + β from mul_div_cancel₀ _ hp0.ne',
      Real.log_mul hxp.ne' hw_pos.ne', Real.log_rpow hx0]
    field_simp [(Real.log_pos hx1).ne', (Real.rpow_pos_of_pos hx0 _).ne']
  have hrat : Tendsto (fun x : State 1 ↦ example1ShiftedLogRate C q (radialLyapunov φ p x) /
      phiDrift (example1Drift η) (example1Jump b) (alphaStableOneSidedMeasure 1) p x)
      (cobounded (State 1)) (𝓝 (C * p)) := by
    have hdiv := hf_lim.div h.1 one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_); dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx1)).ne']
  exact example1_lyapunov_of_bddAbove zero_lt_one one_lt_two hp0 hp1 hp1 hlam0.le hlam1
    (by simpa using hηb) hb_lim hφ
    (bddAbove_extendedGenerator_example1_smoothFlat zero_lt_one one_lt_two hp0 hp1 hp1
      hη0.le hb_lip.choose_spec.continuous)
    h.2 (isValidRateFunction_example1ShiftedLogRate hC0 hq0 hq1)
    ((continuous_const.mul (((continuous_radialLyapunov_self hφ hp0.le).add
      continuous_const).rpow_const fun x ↦ Or.inl (by
        dsimp only [Pi.add_apply]; linarith [one_le_radialLyapunov hφ p x]))).mul
      (((continuous_radialLyapunov_self hφ hp0.le).add continuous_const).log fun x ↦ by
        dsimp only [Pi.add_apply]; linarith [one_le_radialLyapunov hφ p x])) hrat (by nlinarith)

/-- Paper constant specialization in Regime 3 ($\alpha = 1$) for
$0 < C \le \frac{p}{2}(1 + \lambda)$. -/
theorem example1_alpha_eq_one_paper_const {β p lam η C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ1 : β < 1) (h1p : 1 - p < β) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hη0 : 0 < η)
    (hηb : η < β) {b : State 1 → ℝ} (hb_lip : ∃ L : ℝ≥0, LipschitzWith L b) (hb_lim : Tendsto
      (fun x : State 1 ↦ b x / (-Real.sign (x 0) * ‖x‖ ^ β)) (cobounded (State 1)) (𝓝 1))
    (hC0 : 0 < C) (hCp : C ≤ (p / 2) * (1 + lam)) :
    ∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift η) (example1Jump b)
      (alphaStableOneSidedMeasure 1) (radialLyapunov (smoothFlatRadialBase 1) p)
      (example1ShiftedLogRate C ((p - 1 + β) / p)) C' :=
  example1_alpha_eq_one hp0 hp1 hβ1 h1p hlam0 hlam1 hη0 hηb hb_lip hb_lim hC0
    (hCp.trans_lt (by nlinarith))

/-! ### Concrete Witness -/

private lemma concreteB_1d_lipschitz {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    LipschitzWith 1 (fun t : ℝ ↦ if |t| ≤ 1 then -t else -(|t| ^ (β - 1)) * t) := by
  let g : ℝ → ℝ := fun t ↦ if |t| ≤ 1 then -t else -(|t| ^ (β - 1)) * t
  have hg0 : g 0 = 0 := by simp [g]
  have hg_neg (t : ℝ) : g (-t) = -g t := by dsimp [g]; rw [abs_neg]; split_ifs <;> ring
  have hg_icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : |g a - g b| ≤ b - a := by
    have heq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : g t = -t := by
      dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨by linarith, ht1⟩) h]
    rw [heq ha (hab.trans hb), heq (ha.trans hab) hb, neg_sub_neg]
    exact (abs_of_nonneg (sub_nonneg.mpr hab)).le
  have hg_ici {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : |g a - g b| ≤ b - a := by
    have hsub {z : ℝ} (hz : 1 ≤ z) : g z = -(z ^ β) := by
      dsimp [g]; split_ifs with h
      · rw [le_antisymm ((le_abs_self z).trans h) hz]; simp
      · rw [abs_of_pos (by linarith), neg_mul, ← Real.rpow_add_one (by linarith : z ≠ 0),
          sub_add_cancel]
    have hlip := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := -fun t : ℝ ↦ t ^ β)
      (fun z hz ↦ ((Real.hasDerivAt_rpow_const (p := β)
        (Or.inl (by linarith [Set.mem_Ici.mp hz]))).neg).differentiableAt)
      (fun z (hz : 1 ≤ z) ↦ by
        rw [((Real.hasDerivAt_rpow_const (p := β) (Or.inl (by linarith))).neg).deriv,
          Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg hβ0 (Real.rpow_nonneg (by linarith) _))]
        exact (mul_le_of_le_one_right hβ0
          (Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith))).trans hβ1) ha (ha.trans hab)
    dsimp only [Pi.neg_apply] at hlip
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
    rw [hsub ha, hsub (ha.trans hab), abs_sub_comm]; exact hlip
  have hg_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |g a - g b| ≤ b - a := by
    rcases le_or_gt b 1 with hb | hb
    · exact hg_icc ha hab hb
    · rcases le_or_gt 1 a with ha1 | ha1
      · exact hg_ici ha1 hab
      · exact (abs_sub_le (g a) (g 1) (g b)).trans
          (by linarith [hg_icc ha ha1.le le_rfl, hg_ici le_rfl hb.le])
  have hxy {a b : ℝ} (hab : a ≤ b) : |g a - g b| ≤ b - a := by
    rcases le_or_gt 0 a with ha | ha
    · exact hg_nn ha hab
    · rcases le_or_gt b 0 with hb | hb
      · have h := hg_nn (neg_nonneg.mpr hb) (neg_le_neg hab)
        rw [hg_neg, hg_neg, show -g b - -g a = g a - g b by ring] at h; linarith
      · have h1 := hg_nn le_rfl (neg_pos.mpr ha).le; have h2 := hg_nn le_rfl hb.le
        simp only [hg0, hg_neg, zero_sub, abs_neg, sub_zero] at h1 h2
        exact (abs_sub_le (g a) 0 (g b)).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith)
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (g x), abs_sub_comm x]; exact this y x (le_of_not_ge hle)
  · rw [abs_sub_comm x y]; exact (hxy hle).trans_eq (abs_of_nonneg (sub_nonneg.mpr hle)).symm

/-- Concrete jump amplitude `example1ConcreteB β` is `1`-Lipschitz for $0 \le \beta \le 1$. -/
theorem lipschitzWith_example1ConcreteB {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    LipschitzWith 1 (example1ConcreteB β) := by
  have heq : example1ConcreteB β =
      (fun t : ℝ ↦ if |t| ≤ 1 then -t else -(|t| ^ (β - 1)) * t) ∘ (fun x : State 1 ↦ x 0) := by
    ext x; simp [example1ConcreteB_apply, norm_state1_eq_abs]
  have hproj : LipschitzWith 1 (fun x : State 1 ↦ x 0) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply, norm_state1_eq_abs]
  rw [heq]; simpa using (concreteB_1d_lipschitz hβ0 hβ1).comp hproj

/-- Concrete jump amplitude `example1ConcreteB β` satisfies the asymptotic ratio limit $1$. -/
theorem tendsto_example1ConcreteB (β : ℝ) :
    Tendsto (fun x : State 1 ↦ example1ConcreteB β x / (-Real.sign (x 0) * ‖x‖ ^ β))
      (cobounded (State 1)) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ((cobounded_norm_gt 1).mono fun x hx1 ↦ ?_)
  have hx0 := coord0_ne_zero (norm_ne_zero_iff.mp (by linarith))
  have hsgn : Real.sign (x 0) * ‖x‖ = x 0 := by rw [norm_state1_eq_abs, sign_mul_abs_eq]
  have hs_ne : Real.sign (x 0) ≠ 0 := by
    rcases lt_or_gt_of_ne hx0 with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hmul : ‖x‖ ^ (β - 1) * x 0 = Real.sign (x 0) * ‖x‖ ^ β := by
    calc ‖x‖ ^ (β - 1) * x 0 = ‖x‖ ^ (β - 1) * (Real.sign (x 0) * ‖x‖) := by rw [hsgn]
      _ = Real.sign (x 0) * (‖x‖ ^ (β - 1) * ‖x‖) := by ring
      _ = Real.sign (x 0) * ‖x‖ ^ β := by
        rw [← Real.rpow_add_one (by linarith : ‖x‖ ≠ 0), sub_add_cancel]
  dsimp only
  rw [example1ConcreteB_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1), neg_mul,
    hmul, ← neg_mul, div_self (mul_ne_zero (neg_ne_zero.mpr hs_ne)
      (Real.rpow_pos_of_pos (by linarith) _).ne')]

/-- Concrete witness instantiating all three Example 1 regimes with `example1ConcreteB` and
`smoothFlatRadialBase 1`. -/
theorem example1_concrete_witness :
    (∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift (1 / 4))
      (example1Jump (example1ConcreteB (1 / 2))) (alphaStableOneSidedMeasure (3 / 2))
      (radialLyapunov (smoothFlatRadialBase 1) (1 / 2))
      (fun u ↦ (1 / 2 : ℝ) * u ^ ((((1 / 2 : ℝ) - 1 + (3 / 2 : ℝ) * (1 / 2 : ℝ)) / (1 / 2 : ℝ))))
      C') ∧
    (∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift (1 / 4))
      (example1Jump (example1ConcreteB (1 / 2))) (alphaStableOneSidedMeasure (15 / 16))
      (radialLyapunov (smoothFlatRadialBase 1) (1 / 2))
      (fun u ↦ (3 / 28 : ℝ) * u ^ ((((1 / 2 : ℝ) - (15 / 16 : ℝ) +
        (15 / 16 : ℝ) * (1 / 2 : ℝ)) / (1 / 2 : ℝ)))) C') ∧
    (∃ C' > 0, SatisfiesGeneratorLyapunov (example1Drift (1 / 4))
      (example1Jump (example1ConcreteB (3 / 4))) (alphaStableOneSidedMeasure 1)
      (radialLyapunov (smoothFlatRadialBase 1) (1 / 2))
      (example1ShiftedLogRate (3 / 8) ((((1 / 2 : ℝ) - 1 + (3 / 4 : ℝ)) / (1 / 2 : ℝ)))) C') :=
  ⟨example1_alpha_gt_one_paper_const (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨1, lipschitzWith_example1ConcreteB (by norm_num) (by norm_num)⟩
      (tendsto_example1ConcreteB _) (by norm_num) (by norm_num),
   example1_alpha_lt_one_paper_const (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ⟨1, lipschitzWith_example1ConcreteB (by norm_num) (by norm_num)⟩
      (tendsto_example1ConcreteB _) (by norm_num) (by norm_num),
   example1_alpha_eq_one_paper_const (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨1, lipschitzWith_example1ConcreteB (by norm_num) (by norm_num)⟩
      (tendsto_example1ConcreteB _) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2409_01720
