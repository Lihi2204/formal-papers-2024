module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2409_09091.Defs

import PaperLib.Probability.Queueing.StationaryLindley
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2409_09091.FiltrationConditional
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Counterexamples for Theorem 5.6 and Capacity Non-Measurability (`Backlog_v5.tex:240, 625–626`)

Formalizes verified counterexamples for Lindskog and Wüthrich (`arXiv:2409.09091v1`) under
standard Lean axioms: `giG1Errata_admissible`, `giG1Errata_eq12_discrepancy`,
`giG1Errata_eq13_discrepancy`, `thm56_eq12_refuted`, `thm56_eq12_calG_refuted`,
`thm56_eq13_refuted`, `thm56_eq13_calG_refuted`, and `capacity_not_measurable_calH_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2409_09091
open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section Helpers

private def retBacklog (b c : ℝ) : ℝ := if b ≤ c then 0 else 1 - c / b
private def unprocRep (b r c : ℝ) : ℝ :=
  if b ≤ c then (if b + r ≤ c then 0 else 1 - (c - b) / r) else 1

private lemma retBacklog_mem_Icc {b c : ℝ} (hc : 0 < c) : retBacklog b c ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [retBacklog, Set.mem_Icc]; split_ifs with h; · norm_num
  have hb : 0 < b := lt_trans hc (not_le.mp h)
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (not_le.mp h).le hb.le), sub_le_self _ (by positivity)⟩

private lemma unprocRep_mem_Icc {b r c : ℝ} : unprocRep b r c ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unprocRep, Set.mem_Icc]; split_ifs with h1 h2 <;> [norm_num; skip; norm_num]
  have hr : 0 < r := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hr).mpr (by linarith)),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr h1) hr.le)⟩

private lemma mul_retBacklog_add_mul_unprocRep {b r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    b * retBacklog b c + r * unprocRep b r c = max (b + r - c) 0 := by
  simp only [retBacklog, unprocRep]; split_ifs with h1 h2
  · rw [mul_zero, mul_zero, add_zero, max_eq_right (by linarith)]
  · have hp : 0 < r := by linarith
    rw [mul_zero, zero_add, max_eq_left (by linarith)]; field_simp [hp.ne']; ring
  · have hp : 0 < b := by linarith
    rw [mul_one, max_eq_left (by linarith)]; field_simp [hp.ne']; ring

private lemma exists_lindleyWait_eq_zero_of_tendsto_atBot {S A : ℕ → ℝ}
    (hD : Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n, (S s - A s)) atTop atBot) (N : ℕ) :
    ∃ M ≥ N, lindleyWait 0 S A M = 0 := by
  by_contra! hall
  have hsum (m : ℕ) : lindleyWait 0 S A (m + N) = lindleyWait 0 S A N +
      ((∑ s ∈ Finset.range (m + N), (S s - A s)) - ∑ s ∈ Finset.range N, (S s - A s)) := by
    induction m with | zero => simp | succ m ih =>
      have hmax : lindleyWait 0 S A (m + N + 1) =
          lindleyWait 0 S A (m + N) + S (m + N) - A (m + N) := by
        rw [lindleyWait_succ]; exact max_eq_right (not_lt.mp fun hc ↦ hall (m + N + 1) (by omega)
          (by rw [lindleyWait_succ, max_eq_left hc.le]))
      rw [show m + 1 + N = m + N + 1 by omega, hmax, ih, Finset.sum_range_succ]; ring
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_atBot_add_const_left atTop (lindleyWait 0 S A N)
    (tendsto_atBot_add_const_right atTop (-∑ s ∈ Finset.range N, (S s - A s))
      (hD.comp (tendsto_add_atTop_nat N)))).eventually (eventually_le_atBot (0 : ℝ)))
  linarith [lt_of_le_of_ne (lindleyWait_nonneg le_rfl S A (m + N)) (Ne.symm (hall _ (by omega))),
    show lindleyWait 0 S A (m + N) ≤ 0 from (hsum m) ▸ hm m le_rfl]

private def bernoulliFair : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
private instance instIsProbBernoulliFair : IsProbabilityMeasure bernoulliFair := by
  dsimp only [bernoulliFair]; infer_instance
private lemma integral_bernoulliFair (g : Bool → ℝ) :
    ∫ b, g b ∂bernoulliFair = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  rw [bernoulliFair, integral_bernoulliMeasure]; norm_num [smul_eq_mul]
private lemma bernoulliFair_singleton (b : Bool) : bernoulliFair {b} = (1 / 2 : ℝ≥0∞) := by
  have hr : bernoulliFair.real {b} = 1 / 2 := by
    rw [← integral_indicator_one (measurableSet_singleton b), show ({b} : Set Bool).indicator
        (1 : Bool → ℝ) = fun x ↦ if x = b then 1 else 0 from funext fun x ↦ by
        simp [Set.indicator_apply, eq_comm], integral_bernoulliFair]; cases b <;> norm_num
  rw [← ENNReal.ofReal_toReal (measure_ne_top bernoulliFair {b}), ← measureReal_def, hr, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

private lemma ae_tendsto_sum_atBot_bernoulliFair {f : Bool → ℝ}
    (hf : (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false < 0) :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ bernoulliFair),
      Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n, f (u s)) atTop atBot := by
  let μZ := bernoulliFair.map f; have hm : Measurable f := measurable_of_finite f
  have hint : Integrable id μZ := (integrable_map_measure aestronglyMeasurable_id
    hm.aemeasurable).mpr (integrable_bernoulliMeasure _ _ _ _)
  have hneg : ∫ z, z ∂μZ < 0 := by
    change ∫ z, id z ∂μZ < 0; rw [integral_map hm.aemeasurable aestronglyMeasurable_id]
    simpa only [id_eq, integral_bernoulliFair] using hf
  have hmap : (Measure.infinitePi (fun _ : ℕ ↦ bernoulliFair)).map (fun u s ↦ f (u s)) =
      walkStepLaw μZ := walkStepLaw_def μZ ▸ Measure.infinitePi_map_pi _ fun _ ↦ hm
  have hpi : Measurable (fun (u : ℕ → Bool) (s : ℕ) ↦ f (u s)) :=
    measurable_pi_iff.mpr fun s ↦ hm.comp (measurable_pi_apply s)
  filter_upwards [(ae_map_iff hpi.aemeasurable (measurableSet_tendsto atBot fun n ↦
    measurable_walkPartialSum n)).mp (hmap.symm ▸ ae_tendsto_walkPartialSum_atBot hint hneg)]
    with u hu; simpa only [walkPartialSum_def] using hu

private lemma iIndepFun_const_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℝ) : iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ c) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s _
  by_cases h : ∃ k ∈ S, c ∉ s k
  · obtain ⟨k, hk, hck⟩ := h; have hp : (fun _ : Ω ↦ c) ⁻¹' s k = ∅ := by simp [hck]
    rw [Set.eq_empty_of_subset_empty ((Set.iInter₂_subset k hk).trans hp.subset),
      measure_empty, Finset.prod_eq_zero hk (by simp [hp])]
  · push Not at h
    rw [show (⋂ k ∈ S, (fun _ : Ω ↦ c) ⁻¹' s k) = Set.univ from by
        ext; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iInter₂.mpr h⟩, measure_univ,
      Finset.prod_eq_one fun k hk ↦ by rw [Set.preimage_const_of_mem (h k hk), measure_univ]]

end Helpers

section GiG1Witness

private abbrev giG1BaseMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliFair)

/-- Full-measure negative-drift event on `ℕ → Bool` ensuring pathwise claims closure. -/
def giG1DriftEvent : Set (ℕ → Bool) := {u : ℕ → Bool | Tendsto
  (fun n : ℕ ↦ ∑ s ∈ Finset.range n, (2 - (if u s then (1 / 2 : ℝ) else 4))) atTop atBot}
/-- Definitional equation for `giG1DriftEvent`. -/
theorem giG1DriftEvent_def : giG1DriftEvent = {u : ℕ → Bool | Tendsto
    (fun n : ℕ ↦ ∑ s ∈ Finset.range n, (2 - (if u s then (1 / 2 : ℝ) else 4)))
      atTop atBot} := by rfl
private lemma measurableSet_giG1DriftEvent : MeasurableSet giG1DriftEvent :=
  giG1DriftEvent_def ▸ measurableSet_tendsto atBot fun _ ↦ Finset.measurable_sum _ fun s _ ↦
    (measurable_of_finite (fun b : Bool ↦ 2 - (if b then (1 / 2 : ℝ) else 4))).comp
      (measurable_pi_apply s)
private lemma ae_mem_giG1DriftEvent : ∀ᵐ u ∂giG1BaseMeasure, u ∈ giG1DriftEvent :=
  ae_tendsto_sum_atBot_bernoulliFair (f := fun b ↦ 2 - if b then (1 / 2 : ℝ) else 4) (by norm_num)

/-- Sample space of negative-drift capacity trajectories for the `GI/G/1` witness. -/
abbrev giG1Space : Type := ↥giG1DriftEvent
/-- Probability measure on `giG1Space` restricting the fair i.i.d. product measure. -/
def giG1Measure : Measure giG1Space := giG1BaseMeasure.comap Subtype.val
/-- Probability measure instance on `giG1Space`. -/
instance isProbabilityMeasure_giG1Measure : IsProbabilityMeasure giG1Measure :=
  (MeasurableEmbedding.subtype_coe measurableSet_giG1DriftEvent).isProbabilityMeasure_comap
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using ae_mem_giG1DriftEvent)
private lemma giG1MeasurePreservingVal :
    MeasurePreserving Subtype.val giG1Measure giG1BaseMeasure :=
  ⟨measurable_subtype_coe, by rw [giG1Measure, (MeasurableEmbedding.subtype_coe
    measurableSet_giG1DriftEvent).map_comap, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_eq_self_of_ae_mem ae_mem_giG1DriftEvent]⟩

/-- Cell reported claims `R_{i,j}` (`i₀ = 0, J = 0`). -/
def giG1R (i : ℤ) (j : ℕ) (_ : giG1Space) : ℝ := if 0 ≤ i ∧ j = 0 then 2 else 0
/-- Unapplied definitional equation for `giG1R`. -/
theorem giG1R_def (i : ℤ) (j : ℕ) : giG1R i j = fun _ ↦ if 0 ≤ i ∧ j = 0 then 2 else 0 := by rfl
/-- Applied definitional equation for `giG1R`. -/
@[simp, grind =] theorem giG1R_apply (i : ℤ) (j : ℕ) (ω : giG1Space) :
    giG1R i j ω = if 0 ≤ i ∧ j = 0 then 2 else 0 := by rfl

/-- Processing capacities `C_t ∈ {1/2, 4}` (`t ≥ 0`). -/
def giG1C (t : ℤ) (ω : giG1Space) : ℝ :=
  if 0 ≤ t then (if ω.1 t.toNat then (1 / 2 : ℝ) else 4) else 4
/-- Unapplied definitional equation for `giG1C`. -/
theorem giG1C_def (t : ℤ) :
    giG1C t = fun ω ↦ if 0 ≤ t then (if ω.1 t.toNat then (1 / 2 : ℝ) else 4) else 4 := by rfl
/-- Applied definitional equation for `giG1C`. -/
@[simp, grind =] theorem giG1C_apply (t : ℤ) (ω : giG1Space) :
    giG1C t ω = if 0 ≤ t then (if ω.1 t.toNat then (1 / 2 : ℝ) else 4) else 4 := by rfl

private abbrev giG1Coord (k : ℕ) (ω : giG1Space) : Bool := ω.1 k
private def giG1Wait (n : ℕ) (ω : giG1Space) : ℝ :=
  lindleyWait 0 (fun _ ↦ 2) (fun s ↦ giG1C (s : ℤ) ω) n

/-- Cell backlog counts `B_{i,j}` (`i₀ = 0, J = 0`). -/
def giG1B (i : ℤ) : ℕ → giG1Space → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun ω ↦ if 0 ≤ i then let t := i.toNat + j
      giG1B i j ω * retBacklog (giG1Wait t ω) (giG1C (t : ℤ) ω) +
        giG1R i j ω * unprocRep (giG1Wait t ω) 2 (giG1C (t : ℤ) ω) else 0
/-- Initial zero backlog for `giG1B`. -/
@[simp, grind =] theorem giG1B_zero (i : ℤ) (ω : giG1Space) : giG1B i 0 ω = 0 := by rfl

/-- Cell processed claims `P_{i,j}` (`i₀ = 0, J = 0`). -/
def giG1P (i : ℤ) (j : ℕ) (ω : giG1Space) : ℝ :=
  if 0 ≤ i then giG1B i j ω + giG1R i j ω - giG1B i (j + 1) ω else 0
/-- Unapplied definitional equation for `giG1P`. -/
theorem giG1P_def (i : ℤ) (j : ℕ) : giG1P i j = fun ω ↦
    if 0 ≤ i then giG1B i j ω + giG1R i j ω - giG1B i (j + 1) ω else 0 := by rfl

/-- Stationary development expectation vector `μ_dev` (`μ_dev 0 = 2`). -/
def giG1MuDev (j : ℕ) : ℝ := if j = 0 then 2 else 0
/-- Unapplied definitional equation for `giG1MuDev`. -/
theorem giG1MuDev_def : giG1MuDev = fun j : ℕ ↦ if j = 0 then 2 else 0 := by rfl
/-- Applied definitional equation for `giG1MuDev`. -/
@[simp, grind =] theorem giG1MuDev_apply (j : ℕ) : giG1MuDev j = if j = 0 then 2 else 0 := by rfl

private lemma giG1C_nat (n : ℕ) :
    giG1C (n : ℤ) = (fun b : Bool ↦ if b then (1 / 2 : ℝ) else 4) ∘ giG1Coord n :=
  funext fun ω ↦ by simp [giG1C_apply]
private lemma giG1C_pos (t : ℤ) (ω : giG1Space) : 0 < giG1C t ω := by
  rw [giG1C_apply]; split_ifs <;> norm_num
private lemma reportedAgg_giG1R_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    reportedAgg 0 giG1R t = fun _ ↦ (2 : ℝ) := funext fun _ ↦ by simp [ht]
private lemma measurable_giG1Coord (k : ℕ) : Measurable (giG1Coord k) :=
  (measurable_pi_apply k).comp measurable_subtype_coe
private lemma measurable_giG1C_blockSigma {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    Measurable[blockSigma giG1Coord S] (giG1C (n : ℤ)) := giG1C_nat n ▸
  (measurable_of_finite _).comp (measurable_blockSigma_of_mem (β := fun _ ↦ Bool) hn)

private lemma measurable_giG1B_blockSigma {S : Set ℕ} {i : ℤ} {j : ℕ}
    (hS : 0 ≤ i → ∀ k, k < i.toNat + j → k ∈ S) :
    Measurable[blockSigma giG1Coord S] (giG1B i j) := by
  induction j with | zero => exact measurable_const | succ j ih =>
    by_cases hi : 0 ≤ i; swap; · simp only [giG1B, hi, ↓reduceIte]; exact measurable_const
    simp only [giG1B, hi, ↓reduceIte]
    have hmW : Measurable[blockSigma giG1Coord S] (giG1Wait (i.toNat + j)) :=
      @measurable_lindleyWait _ (blockSigma giG1Coord S) _ _ _ _ measurable_const
        (fun _ _ ↦ measurable_const) fun k hk ↦ measurable_giG1C_blockSigma (hS hi k (by omega))
    have hmC := measurable_giG1C_blockSigma (hS hi (i.toNat + j) (by omega))
    exact ((ih fun h k hk ↦ hS h k (by omega)).mul (Measurable.ite (measurableSet_le hmW hmC)
      measurable_const (measurable_const.sub (hmC.div hmW)))).add (measurable_const.mul
      (Measurable.ite (measurableSet_le hmW hmC) (Measurable.ite
        (measurableSet_le (hmW.add measurable_const) hmC) measurable_const
        (measurable_const.sub ((hmC.sub hmW).div measurable_const))) measurable_const))

private lemma giG1B_nonneg (i : ℤ) (j : ℕ) (ω : giG1Space) : 0 ≤ giG1B i j ω := by
  induction j with | zero => simp | succ j ih =>
    by_cases hi : 0 ≤ i; swap; · simp [giG1B, hi]
    simp only [giG1B, hi, ↓reduceIte]
    exact add_nonneg (mul_nonneg ih (retBacklog_mem_Icc (giG1C_pos _ ω)).1)
      (mul_nonneg (by simp only [giG1R_apply]; split_ifs <;> norm_num) unprocRep_mem_Icc.1)

private lemma giG1P_nonneg (i : ℤ) (j : ℕ) (ω : giG1Space) : 0 ≤ giG1P i j ω := by
  rw [giG1P_def]; by_cases hi : 0 ≤ i; swap; · simp [hi]
  simp only [hi, ↓reduceIte, giG1B]
  linarith [add_nonneg (mul_nonneg (giG1B_nonneg i j ω) (sub_nonneg.mpr (retBacklog_mem_Icc
      (b := giG1Wait (i.toNat + j) ω) (giG1C_pos ((i.toNat + j : ℕ) : ℤ) ω)).2))
    (mul_nonneg (show 0 ≤ giG1R i j ω by simp only [giG1R_apply]; split_ifs <;> norm_num)
      (sub_nonneg.mpr (unprocRep_mem_Icc (b := giG1Wait (i.toNat + j) ω) (r := 2)
        (c := giG1C ((i.toNat + j : ℕ) : ℤ) ω)).2))]

private lemma sum_Icc_giG1R {t : ℤ} (ht : 0 ≤ t) (ω : giG1Space) :
    ∑ i ∈ Finset.Icc (0 : ℤ) t, giG1R i (t - i).toNat ω = 2 := by
  rw [Finset.sum_eq_single t] <;> [simp [ht];
    (intro i hi _; rw [Finset.mem_Icc] at hi; simp; omega);
    (intro h; exact absurd (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) h)]

private lemma backlogAgg_giG1B_nat (n : ℕ) (ω : giG1Space) :
    backlogAgg 0 giG1B (n : ℤ) ω = giG1Wait n ω := by
  induction n with | zero => rw [backlogAgg_apply]; simp [giG1Wait] | succ n ih =>
    have hterm : ∀ i ∈ Finset.Icc (0 : ℤ) (n : ℤ), giG1B i ((n + 1 : ℕ) - i).toNat ω =
        giG1B i (n - i).toNat ω * retBacklog (giG1Wait n ω) (giG1C (n : ℤ) ω) +
          giG1R i (n - i).toNat ω * unprocRep (giG1Wait n ω) 2 (giG1C (n : ℤ) ω) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [show (((n + 1 : ℕ) : ℤ) - i).toNat = (n - i).toNat + 1 by
        omega]; simp [giG1B, hi.1, show i.toNat + (n - i).toNat = n by omega]
    rw [backlogAgg_apply, show Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (n : ℤ)) by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Int.sub_self, Int.toNat_zero, giG1B_zero, zero_add,
      Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← backlogAgg_apply, ih, sum_Icc_giG1R (Nat.cast_nonneg n) ω,
      mul_retBacklog_add_mul_unprocRep (by norm_num) (giG1C_pos (n : ℤ) ω)]
    simp only [giG1Wait, lindleyWait_succ, max_comm]

private lemma giG1_closed_claims (i : ℤ) (hi : 0 ≤ i) (ω : giG1Space) :
    (∑' j, giG1R i j ω) = ∑' j, giG1P i j ω := by
  have hD : Tendsto (fun n : ℕ ↦ ∑ s ∈ Finset.range n, ((2 : ℝ) - giG1C (s : ℤ) ω))
      atTop atBot := by
    simp_rw [show ∀ s : ℕ, (2 : ℝ) - giG1C (s : ℤ) ω = 2 - if ω.1 s then 1 / 2 else 4 from
      fun s ↦ by simp]; exact ω.2
  obtain ⟨M, _, hWM⟩ := exists_lindleyWait_eq_zero_of_tendsto_atBot hD (i.toNat + 1)
  have hBk : giG1B i (M - i.toNat) ω = 0 := by
    have hagg := backlogAgg_giG1B_nat M ω
    rw [show giG1Wait M ω = 0 from hWM, backlogAgg_apply] at hagg
    have hle := Finset.single_le_sum (s := Finset.Icc (0 : ℤ) (M : ℤ))
      (fun i' _ ↦ giG1B_nonneg i' ((M : ℤ) - i').toNat ω) (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
    rw [show ((M : ℤ) - i).toNat = M - i.toNat by omega] at hle
    exact le_antisymm (by linarith) (giG1B_nonneg i (M - i.toNat) ω)
  have hR0 : ∀ m ≥ M - i.toNat, giG1R i m ω = 0 := fun m hm ↦ by simp; omega
  have hB0 (d : ℕ) : giG1B i (M - i.toNat + d) ω = 0 := by
    induction d with | zero => exact hBk | succ d ih =>
      rw [show M - i.toNat + (d + 1) = (M - i.toNat + d) + 1 by omega]
      simp only [giG1B, hi, ↓reduceIte]; rw [ih, hR0 _ (by omega), zero_mul, zero_mul, add_zero]
  have hP0 (m : ℕ) (hm : M - i.toNat ≤ m) : giG1P i m ω = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; simp only [giG1P_def, hi, ↓reduceIte]
    rw [hB0 d, hR0 _ (by omega), show M - i.toNat + d + 1 = M - i.toNat + (d + 1) by omega,
      hB0 (d + 1)]; ring
  have hsum (m : ℕ) : ∑ j ∈ Finset.range m, giG1R i j ω =
      giG1B i m ω + ∑ j ∈ Finset.range m, giG1P i j ω := by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; simp only [giG1P_def, hi, ↓reduceIte]
      ring
  rw [tsum_eq_sum (s := Finset.range (M - i.toNat)) (fun j hj ↦ hR0 j (by simpa using hj)),
    tsum_eq_sum (s := Finset.range (M - i.toNat)) (fun j hj ↦ hP0 j (by simpa using hj)),
    hsum (M - i.toNat), hBk, zero_add]

private lemma giG1_isClaimsRunoff : IsClaimsRunoff 0 0 giG1B giG1R giG1P giG1C where
  measurable_B i j := (measurable_giG1B_blockSigma (S := Set.univ) fun _ _ _ ↦ trivial).mono
    (blockSigma_le Set.univ fun k _ ↦ measurable_giG1Coord k) le_rfl
  measurable_R _ _ := measurable_const
  measurable_P i j := by
    rw [giG1P_def]; by_cases hi : 0 ≤ i; swap; · simp [hi]
    have hm (k : ℕ) := (measurable_giG1B_blockSigma (S := Set.univ) (i := i) (j := k)
      fun _ _ _ ↦ trivial).mono (blockSigma_le Set.univ fun s _ ↦ measurable_giG1Coord s) le_rfl
    simp only [hi, ↓reduceIte]; exact ((hm j).add measurable_const).sub (hm (j + 1))
  measurable_C t := by
    by_cases ht : 0 ≤ t
    · rw [show t = (t.toNat : ℤ) by omega, giG1C_nat]
      exact (measurable_of_finite _).comp (measurable_giG1Coord t.toNat)
    · rw [show giG1C t = fun _ ↦ (4 : ℝ) from funext fun ω ↦ by simp [giG1C_apply, ht]]
      exact measurable_const
  zero_before_i₀ i hi j ω := by
    have hB : giG1B i j ω = 0 := by cases j <;> simp [giG1B, not_le.mpr hi]
    simp [giG1P_def, not_le.mpr hi, hB]
  reported_zero_gt_J _ _ hj _ := by simp [Nat.ne_of_gt hj]
  capacity_pos t _ ω := giG1C_pos t ω
  nonneg_R _ _ _ := by simp only [giG1R_apply]; split_ifs <;> norm_num
  nonneg_B := giG1B_nonneg; backlog_zero _ _ := rfl; nonneg_P := giG1P_nonneg
  closed_claims := giG1_closed_claims; backlog_dynamics i hi j ω := by simp [giG1P_def, hi]
  processed_agg_eq t ht ω := by
    rw [processedAgg_apply, backlogAgg_apply, reportedAgg_giG1R_of_nonneg ht]
    have hterm : ∀ i ∈ Finset.Icc (0 : ℤ) t, giG1P i (t - i).toNat ω =
        giG1B i (t - i).toNat ω + giG1R i (t - i).toNat ω - giG1B i ((t - i).toNat + 1) ω :=
      fun i hi ↦ by rw [Finset.mem_Icc] at hi; simp [giG1P_def, hi.1]
    have hB_cur : ∑ i ∈ Finset.Icc (0 : ℤ) t, giG1B i (t - i).toNat ω = giG1Wait t.toNat ω := by
      have h := backlogAgg_giG1B_nat t.toNat ω; rwa [backlogAgg_apply, show (t.toNat : ℤ) = t by
        omega] at h
    have hB_succ : ∑ i ∈ Finset.Icc (0 : ℤ) t, giG1B i ((t - i).toNat + 1) ω =
        giG1Wait (t.toNat + 1) ω := by
      have h := backlogAgg_giG1B_nat (t.toNat + 1) ω
      rw [show ((t.toNat + 1 : ℕ) : ℤ) = t + 1 by omega, backlogAgg_apply,
        show Finset.Icc (0 : ℤ) (t + 1) = insert (t + 1) (Finset.Icc (0 : ℤ) t) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Int.sub_self, Int.toNat_zero, giG1B_zero, zero_add] at h
      rw [← h]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [show (t + 1 - i).toNat = (t - i).toNat + 1 by omega]
    have hW1 : giG1Wait (t.toNat + 1) ω = max 0 (giG1Wait t.toNat ω + 2 - giG1C t ω) := by
      rw [giG1Wait, lindleyWait_succ, show ((t.toNat : ℕ) : ℤ) = t by omega]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_Icc_giG1R ht ω, hB_succ, hB_cur, hW1]
    rcases le_total (giG1Wait t.toNat ω + 2) (giG1C t ω) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private lemma giG1_isBacklogFirstSharing :
    IsBacklogFirstSharing giG1Measure 0 0 giG1B giG1R giG1P giG1C where
  condExp_processed_eq i hi t ht := by
    classical
    have hAx := giG1_isClaimsRunoff
    have hP_eq : giG1P i (t - i).toNat = fun ω ↦
        giG1B i (t - i).toNat ω * backlogProcProb 0 giG1B giG1C t ω +
          giG1R i (t - i).toNat ω * reportedProcProb 0 0 giG1B giG1R giG1C t ω := funext fun ω ↦ by
      have hB : backlogAgg 0 giG1B t ω = giG1Wait t.toNat ω := by
        have h := backlogAgg_giG1B_nat t.toNat ω; rwa [show (t.toNat : ℤ) = t by omega] at h
      have hR : reportedAgg 0 giG1R t ω = 2 := by rw [reportedAgg_giG1R_of_nonneg (by omega)]
      have h1 : backlogProcProb 0 giG1B giG1C t ω =
          1 - retBacklog (giG1Wait t.toNat ω) (giG1C t ω) := by
        rw [backlogProcProb_apply, retBacklog]; simp only [Set.indicator_apply, Set.mem_compl_iff,
          mem_scbEvent_iff, hB]; split_ifs <;> ring
      have h2 : reportedProcProb 0 0 giG1B giG1R giG1C t ω =
          1 - unprocRep (giG1Wait t.toNat ω) 2 (giG1C t ω) := by
        rw [reportedProcProb_apply, unprocRep]; simp only [Set.indicator_apply, Set.mem_inter_iff,
          Set.mem_compl_iff, mem_scEvent_iff, mem_scbEvent_iff, hB, hR]
        split_ifs <;> first | tauto | linarith
      rw [h1, h2]; simp only [giG1P_def, giG1B, hi, ↓reduceIte]
      rw [show i.toNat + (t - i).toNat = t.toNat by omega, show (t.toNat : ℤ) = t by omega]; ring
    have hmeas : Measurable[calF 0 0 giG1B giG1R giG1P t ⊔ calG giG1B giG1R t]
        (giG1P i (t - i).toNat) :=
      hP_eq ▸ (((measurable_B_calG giG1B giG1R (by omega)).mono le_sup_right le_rfl).mul
          ((measurable_backlogProcProb_calF hAx (by omega)).mono le_sup_left le_rfl)).add
        (((measurable_R_calG giG1B giG1R (by omega)).mono le_sup_right le_rfl).mul
          ((measurable_reportedProcProb_calF hAx (by omega)).mono le_sup_left le_rfl))
    rw [condExp_of_stronglyMeasurable (sup_le (calF_le hAx t) (calG_le hAx t))
        hmeas.stronglyMeasurable (integrable_P_of_integrable_reportedAgg hAx
          (fun s hs ↦ by rw [reportedAgg_giG1R_of_nonneg hs]; exact integrable_const 2) i _),
      hP_eq]

private lemma iIndepFun_giG1_coords : iIndepFun giG1Coord giG1Measure := by
  have hb := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliFair) fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hm k (hk : k ∈ S) : MeasurableSet ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k) :=
    (measurable_pi_apply k) (hs k hk)
  have hbS : giG1BaseMeasure (⋂ k ∈ S, (fun u : ℕ → Bool ↦ u k) ⁻¹' s k) =
      ∏ k ∈ S, giG1BaseMeasure ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k) := by
    simpa only [id_eq] using hb S fun k hk ↦ hs k hk
  simp_rw [show ∀ k, giG1Coord k ⁻¹' s k = Subtype.val ⁻¹' ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k)
    from fun _ ↦ rfl, ← Set.preimage_iInter₂]
  rw [giG1MeasurePreservingVal.measure_preimage
    (Finset.measurableSet_biInter S hm).nullMeasurableSet, hbS]
  exact Finset.prod_congr rfl fun k hk ↦
    (giG1MeasurePreservingVal.measure_preimage (hm k hk).nullMeasurableSet).symm

private lemma hasLaw_giG1_coord (k : ℕ) : HasLaw (giG1Coord k) bernoulliFair giG1Measure :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliFair) k).comp
    giG1MeasurePreservingVal).hasLaw
private lemma giG1R_zero_eq {i : ℤ} (hi : 0 ≤ i) : giG1R i 0 = fun _ ↦ (2 : ℝ) :=
  funext fun _ ↦ by simp [hi]
private lemma giG1_rhs_eq {i : ℤ} (hi : 0 ≤ i) :
    (fun ω ↦ (giG1MuDev 0 / totalExpectedReported 0 giG1MuDev) * reportedAgg 0 giG1R i ω) =
      fun _ ↦ 2 := funext fun _ ↦ by simp [hi]

private lemma giG1_isStationaryClaimsRunoff :
    IsStationaryClaimsRunoff giG1Measure 0 0 giG1B giG1R giG1P giG1C giG1MuDev := by
  let φ : Bool → ℝ := fun b ↦ if b then (1 / 2 : ℝ) else 4
  have hφ : Measurable φ := measurable_of_finite φ
  have hind (A B : Set ℕ) (hAB : Disjoint A B) :
      Indep (blockSigma giG1Coord A) (blockSigma giG1Coord B) giG1Measure :=
    indep_blockSigma_of_disjoint iIndepFun_giG1_coords measurable_giG1Coord hAB
  exact
    { reported_iid := by simp only [Nat.cast_zero, zero_add]; rw [show (fun n : ℕ ↦
        reportedAgg 0 giG1R (n : ℤ)) = fun _ _ ↦ 2 from funext fun n ↦
        reportedAgg_giG1R_of_nonneg (by omega)]; exact iIndepFun_const_real _ 2
      reported_ident := fun n ↦ by
        simp only [Nat.cast_zero, zero_add]
        rw [reportedAgg_giG1R_of_nonneg (by omega), reportedAgg_giG1R_of_nonneg le_rfl]
        exact .refl measurable_const.aemeasurable
      capacity_iid := by simp only [Nat.cast_zero, zero_add]; rw [show (fun n : ℕ ↦
        giG1C (n : ℤ)) = fun n ↦ φ ∘ giG1Coord n from funext giG1C_nat]; exact
        iIndepFun_giG1_coords.comp _ fun _ ↦ hφ
      capacity_ident := fun n ↦ by
        simp only [Nat.cast_zero, zero_add]
        have hL (k : ℕ) : HasLaw (giG1C (k : ℤ)) (bernoulliFair.map φ) giG1Measure :=
          giG1C_nat k ▸ HasLaw.comp ⟨hφ.aemeasurable, rfl⟩ (hasLaw_giG1_coord k)
        exact (hL n).identDistrib (hL 0)
      indep_reported_capacity := by
        simp only [Nat.cast_zero, zero_add]
        rw [le_bot_iff.mp (iSup_le fun n ↦ by rw [reportedAgg_giG1R_of_nonneg (by omega)]; simp)]
        exact indep_bot_left _
      integrable_reported_all := fun t ht ↦ reportedAgg_giG1R_of_nonneg ht ▸ integrable_const 2
      integrable_capacity := by
        simp only [Nat.cast_zero, add_zero]; rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, giG1C_nat]
        exact (hasLaw_giG1_coord 0).integrable_comp (integrable_bernoulliMeasure _ _ _ _)
      reported_mean_pos := by simp
      reported_mean_lt_capacity := by
        simp only [Nat.cast_zero, add_zero]
        have hC : ∫ ω, giG1C 0 ω ∂giG1Measure = 9 / 4 := by
          change ∫ ω, φ (giG1Coord 0 ω) ∂giG1Measure = 9 / 4
          rw [← integral_map (measurable_giG1Coord 0).aemeasurable hφ.aestronglyMeasurable,
            (hasLaw_giG1_coord 0).map_eq, integral_bernoulliFair]; norm_num [φ]
        rw [show ∫ ω, reportedAgg 0 giG1R 0 ω ∂giG1Measure = 2 by simp, hC]; norm_num
      indep_calH_futureAgg := fun t ht ↦ indep_of_indep_of_le
        (hind (Set.Iic t.toNat) (Set.Ioi t.toNat) (Set.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; omega))
        (by
          rw [calH_le_iff]; intro i j hij
          have hB0 := measurable_giG1B_blockSigma (S := Set.Iic t.toNat) (i := i) (j := j)
            fun _ k hk ↦ Set.mem_Iic.mpr (by omega)
          refine ⟨⟨measurable_const, hB0⟩, ?_⟩; rw [giG1P_def]; by_cases hi : 0 ≤ i
          · simp only [hi, ↓reduceIte]; exact (hB0.add measurable_const).sub
              (measurable_giG1B_blockSigma fun _ k hk ↦ Set.mem_Iic.mpr (by omega))
          · simp only [hi, ↓reduceIte]; exact measurable_const)
        (by
          rw [futureAggSigma_le_iff]; intro s hs
          refine ⟨by rw [reportedAgg_giG1R_of_nonneg (by omega)]; exact measurable_const, ?_⟩
          have hs_eq : giG1C s = giG1C (s.toNat : ℤ) := by
            rw [show (s.toNat : ℤ) = s by omega]
          rw [hs_eq]
          exact measurable_giG1C_blockSigma (Set.mem_Ioi.mpr (by omega)))
      indep_calG_presentCapFutureAgg := fun t ht ↦ indep_of_indep_of_le
        (hind (Set.Iio t.toNat) (Set.Ici t.toNat) (Set.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Set.mem_Iio, Set.mem_Ici] at h1 h2; omega))
        (by
          rw [calG_le_iff]; exact fun i j hij ↦ ⟨measurable_const,
            measurable_giG1B_blockSigma fun _ k hk ↦ Set.mem_Iio.mpr (by omega)⟩)
        (by
          rw [presentCapFutureAggSigma_le_iff]; refine ⟨?_, fun s hs ↦
              ⟨by rw [reportedAgg_giG1R_of_nonneg (by omega)]; exact measurable_const, ?_⟩⟩
          · have ht_eq : giG1C t = giG1C (t.toNat : ℤ) := by
              rw [show (t.toNat : ℤ) = t by omega]
            rw [ht_eq]
            exact measurable_giG1C_blockSigma (Set.mem_Ici.mpr le_rfl)
          · have hs_eq : giG1C s = giG1C (s.toNat : ℤ) := by
              rw [show (s.toNat : ℤ) = s by omega]
            rw [hs_eq]
            exact measurable_giG1C_blockSigma (Set.mem_Ici.mpr (by omega)))
      mu_dev_pos := fun j hj ↦ by
        rw [giG1MuDev_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_zero.mp hj) h]; norm_num
      mu_dev_zero_gt_J := fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hj)
      reported_mean_eq_sum_mu := by simp
      condExp_reported_calF := fun i hi j hj _ ↦ by
        obtain rfl := Nat.le_zero.mp hj; simp only [Nat.cast_zero, add_zero]
        rw [giG1R_zero_eq hi, giG1_rhs_eq hi, condExp_const (calF_le giG1_isClaimsRunoff _)]
      condExp_reported_self := fun i hi j hj _ ↦ by
        obtain rfl := Nat.le_zero.mp hj; simp only [Nat.cast_zero, add_zero]
        rw [giG1R_zero_eq hi, giG1_rhs_eq hi,
          condExp_const (measurable_reportedAgg giG1_isClaimsRunoff _).comap_le] }

/-- Joint admissibility of the stationary `GI/G/1` witness (`i₀ = 0, J = 0`),
including `hCellPast`. -/
theorem giG1Errata_admissible :
    IsProbabilityMeasure giG1Measure ∧ IsClaimsRunoff 0 0 giG1B giG1R giG1P giG1C ∧
      IsBacklogFirstSharing giG1Measure 0 0 giG1B giG1R giG1P giG1C ∧
      IsStationaryClaimsRunoff giG1Measure 0 0 giG1B giG1R giG1P giG1C giG1MuDev ∧
      (∀ i' ≥ (0 : ℤ), ∀ j : ℕ, j ≤ 0 → ∀ t_p : ℤ, (0 : ℤ) + (0 : ℤ) ≤ t_p → t_p < i' + j →
        giG1Measure[giG1R i' j |
            calF 0 0 giG1B giG1R giG1P (i' + j) ⊔ calG giG1B giG1R t_p] =ᵐ[giG1Measure] fun ω ↦
          (giG1MuDev j / totalExpectedReported 0 giG1MuDev) *
            reportedAgg 0 giG1R (i' + j) ω) := by
  refine ⟨isProbabilityMeasure_giG1Measure, giG1_isClaimsRunoff, giG1_isBacklogFirstSharing,
    giG1_isStationaryClaimsRunoff, fun i' hi' j hj _ _ _ ↦ ?_⟩
  obtain rfl := Nat.le_zero.mp hj; simp only [Nat.cast_zero, add_zero]
  rw [giG1R_zero_eq hi', giG1_rhs_eq hi',
    condExp_const (sup_le (calF_le giG1_isClaimsRunoff _) (calG_le giG1_isClaimsRunoff _))]

end GiG1Witness

section Theorem56Refutations

private lemma integral_giG1_triple (g : Bool → Bool → Bool → ℝ) :
    ∫ ω : giG1Space, g (ω.1 0) (ω.1 1) (ω.1 2) ∂giG1Measure = (1 / 8 : ℝ) *
      (g true true true + g true true false + g true false true + g true false false +
        g false true true + g false true false + g false false true + g false false false) := by
  have he := measurable_giG1Coord
  have h12 := iIndepFun_giG1_coords.indepFun (by decide : (1 : ℕ) ≠ 2)
  have h0_12 : (giG1Coord 0) ⟂ᵢ[giG1Measure] (fun ω ↦ (giG1Coord 1 ω, giG1Coord 2 ω)) :=
    (iIndepFun_giG1_coords.indepFun_set ({0} : Set ℕ) ({1, 2} : Set ℕ)
      (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; omega) he).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Set ℕ)))
      ((measurable_pi_apply (⟨1, by simp⟩ : ({1, 2} : Set ℕ))).prodMk
        (measurable_pi_apply (⟨2, by simp⟩ : ({1, 2} : Set ℕ))))
  have hmap : giG1Measure.map (fun ω ↦ (giG1Coord 0 ω, (giG1Coord 1 ω, giG1Coord 2 ω))) =
      bernoulliFair.prod (bernoulliFair.prod bernoulliFair) := by
    rw [h0_12.map_prod_eq_prod_map_map (he 0).aemeasurable ((he 1).prodMk (he 2)).aemeasurable,
      (hasLaw_giG1_coord 0).map_eq, h12.map_prod_eq_prod_map_map (he 1).aemeasurable
      (he 2).aemeasurable, (hasLaw_giG1_coord 1).map_eq, (hasLaw_giG1_coord 2).map_eq]
  let φ : Bool × (Bool × Bool) → ℝ := fun x ↦ g x.1 x.2.1 x.2.2
  change ∫ ω : giG1Space, φ (giG1Coord 0 ω, (giG1Coord 1 ω, giG1Coord 2 ω)) ∂giG1Measure = _
  rw [← integral_map ((he 0).prodMk ((he 1).prodMk (he 2))).aemeasurable
      (measurable_of_finite φ).aestronglyMeasurable, hmap, integral_prod φ (.of_finite)]
  have hind (a : Bool) : ∫ p : Bool × Bool, g a p.1 p.2 ∂(bernoulliFair.prod bernoulliFair) =
      (1 / 4 : ℝ) * (g a true true + g a true false + g a false true + g a false false) := by
    rw [integral_prod _ (.of_finite)]; simp_rw [integral_bernoulliFair]; ring
  simp_rw [φ, hind, integral_bernoulliFair]; ring

private lemma calG_giG1_zero_eq_bot : calG giG1B giG1R 0 = ⊥ := le_bot_iff.mp (by
  rw [calG_le_iff]; exact fun _ _ _ ↦ ⟨measurable_const, blockSigma_empty giG1Coord ▸
    measurable_giG1B_blockSigma (S := ∅) fun _ _ _ ↦ by exfalso; omega⟩)
private lemma calE_giG1_zero_eq_bot : calE 0 0 giG1B giG1R 0 = ⊥ :=
  le_bot_iff.mp ((calE_le_calG 0 0 giG1B giG1R 0).trans calG_giG1_zero_eq_bot.le)

private lemma giG1_val_zero (ω : giG1Space) :
    unprocessedReported 0 0 giG1B giG1R giG1C 0 ω = (if ω.1 0 then (3 / 2 : ℝ) else 0) ∧
      giG1B 0 1 ω = (if ω.1 0 then (3 / 2 : ℝ) else 0) ∧
      backlogRetention 0 giG1B giG1C 1 ω = (if ω.1 0 ∧ ω.1 1 then (2 / 3 : ℝ) else 0) ∧
      giG1B 0 2 ω = (if ω.1 0 ∧ ω.1 1 then (1 : ℝ) else 0) := by
  classical
  have hB0 : backlogAgg 0 giG1B 0 ω = 0 := by simp [backlogAgg_apply]
  have hB1 : backlogAgg 0 giG1B 1 ω = giG1Wait 1 ω := backlogAgg_giG1B_nat 1 ω
  have hR0 : reportedAgg 0 giG1R 0 ω = 2 := by rw [reportedAgg_giG1R_of_nonneg le_rfl]
  rw [unprocessedReported_apply, reportedUnprocProb_apply, backlogRetention_apply]
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff, mem_scEvent_iff,
    mem_scbEvent_iff, hB0, hB1, hR0]
  cases h0 : ω.1 0 <;> cases h1 : ω.1 1 <;>
    simp [giG1Wait, giG1B, retBacklog, unprocRep, h0, h1] <;> norm_num

private lemma giG1_val_one (ω : giG1Space) :
    giG1B 0 3 ω = (if ω.1 0 ∧ ω.1 1 ∧ ω.1 2 then (5 / 6 : ℝ) else 0) ∧
      backlogRetention 0 giG1B giG1C 2 ω =
        (if ω.1 1 ∧ ω.1 2 then (if ω.1 0 then (5 / 6 : ℝ) else (2 / 3 : ℝ)) else 0) := by
  classical
  have hB2 : backlogAgg 0 giG1B 2 ω = giG1Wait 2 ω := backlogAgg_giG1B_nat 2 ω
  rw [backlogRetention_apply]; simp only [Set.indicator_apply, Set.mem_compl_iff, mem_scbEvent_iff,
    hB2]; cases h0 : ω.1 0 <;> cases h1 : ω.1 1 <;> cases h2 : ω.1 2 <;>
    simp [giG1Wait, giG1B, retBacklog, unprocRep, h0, h1, h2] <;> norm_num

/-- Discrepancy refuting Theorem 5.6 eq `(19)` (`Backlog_v5.tex:625`) at `i=0, τ=0, k=1`. -/
theorem giG1Errata_eq12_discrepancy :
    giG1Measure[giG1B 0 2 | calG giG1B giG1R 0] =ᵐ[giG1Measure] (fun _ ↦ (1 / 4 : ℝ)) ∧
      giG1Measure[unprocessedReported 0 0 giG1B giG1R giG1C 0 | calE 0 0 giG1B giG1R 0]
        =ᵐ[giG1Measure] (fun _ ↦ (3 / 4 : ℝ)) ∧
      giG1Measure[backlogRetention 0 giG1B giG1C 1 | calE 0 0 giG1B giG1R 0]
        =ᵐ[giG1Measure] (fun _ ↦ (1 / 6 : ℝ)) ∧ (1 / 4 : ℝ) ≠ (3 / 4) * (1 / 6) := by
  have hB2 : ∫ ω, giG1B 0 2 ω ∂giG1Measure = 1 / 4 := by
    rw [show giG1B 0 2 = fun ω ↦ if ω.1 0 ∧ ω.1 1 then (1 : ℝ) else 0 from
      funext fun ω ↦ (giG1_val_zero ω).2.2.2,
      integral_giG1_triple (fun a b _ ↦ if a ∧ b then (1 : ℝ) else 0)]; norm_num
  have hF0 : ∫ ω, unprocessedReported 0 0 giG1B giG1R giG1C 0 ω ∂giG1Measure = 3 / 4 := by
    rw [show unprocessedReported 0 0 giG1B giG1R giG1C 0 = fun ω ↦
        if ω.1 0 then (3 / 2 : ℝ) else 0 from funext fun ω ↦ (giG1_val_zero ω).1,
      integral_giG1_triple (fun a _ _ ↦ if a then (3 / 2 : ℝ) else 0)]; norm_num
  have hG1 : ∫ ω, backlogRetention 0 giG1B giG1C 1 ω ∂giG1Measure = 1 / 6 := by
    rw [show backlogRetention 0 giG1B giG1C 1 = fun ω ↦
        if ω.1 0 ∧ ω.1 1 then (2 / 3 : ℝ) else 0 from funext fun ω ↦ (giG1_val_zero ω).2.2.1,
      integral_giG1_triple (fun a b _ ↦ if a ∧ b then (2 / 3 : ℝ) else 0)]; norm_num
  refine ⟨.of_eq (by rw [calG_giG1_zero_eq_bot, condExp_bot, hB2]),
    .of_eq (by rw [calE_giG1_zero_eq_bot, condExp_bot, hF0]),
    .of_eq (by rw [calE_giG1_zero_eq_bot, condExp_bot, hG1]), by norm_num⟩

private lemma calG_giG1_one_eq_comap :
    calG giG1B giG1R 1 = MeasurableSpace.comap (giG1Coord 0) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [calG_le_iff]; exact fun i j _ ↦ ⟨measurable_const, (measurable_giG1B_blockSigma
      (S := {0}) (i := i) (j := j) fun _ _ _ ↦ by simp; omega).mono
      (by rw [blockSigma_def, iSup_singleton]) le_rfl⟩
  · rw [← measurable_iff_comap_le, show giG1Coord 0 =
        (fun x : ℝ ↦ if x = 3 / 2 then true else false) ∘ giG1B 0 1 from funext fun ω ↦ by
      rw [Function.comp_apply, (giG1_val_zero ω).2.1]
      cases h0 : ω.1 0 <;> simp [h0]; norm_num]
    exact (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      measurable_const).comp (measurable_B_calG giG1B giG1R (by omega))

private lemma calE_giG1_one_eq_comap :
    calE 0 0 giG1B giG1R 1 = MeasurableSpace.comap (giG1Coord 0) inferInstance := by
  refine le_antisymm ((calE_le_calG 0 0 giG1B giG1R 1).trans calG_giG1_one_eq_comap.le) ?_
  have hagg : backlogAgg 0 giG1B 1 = giG1B 0 1 := funext fun ω ↦ by
    rw [backlogAgg_apply, show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]; simp [giG1B_zero]
  rw [← measurable_iff_comap_le, show giG1Coord 0 =
      (fun x : ℝ ↦ if x = 3 / 2 then true else false) ∘ backlogAgg 0 giG1B 1 from
    funext fun ω ↦ by
      rw [Function.comp_apply, hagg, (giG1_val_zero ω).2.1]
      cases h0 : ω.1 0 <;> simp [h0]; norm_num]
  exact (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    measurable_const).comp (measurable_backlogAgg_calE 0 0 giG1B giG1R le_rfl)

private lemma condExp_giG1_triple_coord0 {f : giG1Space → ℝ} (g : Bool → Bool → Bool → ℝ)
    (hf : Integrable f giG1Measure) (hfg : ∀ ω, f ω = g (ω.1 0) (ω.1 1) (ω.1 2)) :
    giG1Measure[f | MeasurableSpace.comap (giG1Coord 0) inferInstance] =ᵐ[giG1Measure] fun ω ↦
      if ω.1 0 then (1 / 4 : ℝ) *
        (g true true true + g true true false + g true false true + g true false false)
      else (1 / 4 : ℝ) *
        (g false true true + g false true false + g false false true + g false false false) := by
  let cT := (1 / 4 : ℝ) *
    (g true true true + g true true false + g true false true + g true false false)
  let cF := (1 / 4 : ℝ) *
    (g false true true + g false true false + g false false true + g false false false)
  let hfn : giG1Space → ℝ := fun ω ↦ if ω.1 0 then cT else cF
  have hm : Measurable[MeasurableSpace.comap (giG1Coord 0) inferInstance] hfn :=
    (measurable_of_finite (fun b : Bool ↦ if b then cT else cF)).comp
      (Measurable.of_comap_le le_rfl)
  have hint : Integrable hfn giG1Measure := (integrable_const (max |cT| |cF|)).mono'
    (hm.mono (measurable_giG1Coord 0).comap_le le_rfl).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only [hfn]; split_ifs <;> simp)
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (measurable_giG1Coord 0) hf hint hm.aestronglyMeasurable fun b ↦ ?_).symm
  have hsb : MeasurableSet {ω : giG1Space | ω.1 0 = b} :=
    (measurable_giG1Coord 0) (measurableSet_singleton b)
  have hreal : giG1Measure.real {ω : giG1Space | ω.1 0 = b} = 1 / 2 := by
    rw [measureReal_def, show {ω : giG1Space | ω.1 0 = b} = giG1Coord 0 ⁻¹' {b} from rfl,
      ← Measure.map_apply (measurable_giG1Coord 0) (measurableSet_singleton b),
      (hasLaw_giG1_coord 0).map_eq, bernoulliFair_singleton b]; norm_num
  have hInt : ∫ ω in {ω : giG1Space | ω.1 0 = b}, f ω ∂giG1Measure =
      (1 / 2 : ℝ) * (if b then cT else cF) := by
    rw [← integral_indicator hsb, show {ω : giG1Space | ω.1 0 = b}.indicator f =
        fun ω ↦ if ω.1 0 = b then g (ω.1 0) (ω.1 1) (ω.1 2) else 0 from
          funext fun ω ↦ by simp [Set.indicator_apply, hfg ω],
      integral_giG1_triple (fun x y z ↦ if x = b then g x y z else 0)]
    cases b <;>
      simp only [cT, cF, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false] <;> ring
  rw [show giG1Coord 0 ⁻¹' {b} = {ω : giG1Space | ω.1 0 = b} from rfl, setIntegral_congr_fun hsb
      (g := fun _ ↦ if b then cT else cF) (fun ω (hω : ω.1 0 = b) ↦ by simp only [hfn, hω]),
    setIntegral_const, hreal, smul_eq_mul, hInt]

/-- Discrepancy refuting Theorem 5.6 eq `(20)` (`Backlog_v5.tex:626`) at `i=0, τ=1, k=1`. -/
theorem giG1Errata_eq13_discrepancy :
    let A : Set giG1Space := {ω | ω.1 0 = true}
    MeasurableSet[calG giG1B giG1R 1] A ∧ giG1Measure A = (1 / 2 : ℝ≥0∞) ∧
      A.indicator (giG1Measure[giG1B 0 3 | calG giG1B giG1R 1]) =ᵐ[giG1Measure]
        A.indicator (fun _ ↦ (5 / 24 : ℝ)) ∧
      A.indicator (fun ω ↦ giG1B 0 1 ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 1 | calE 0 0 giG1B giG1R 1] ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 2 | calE 0 0 giG1B giG1R 1] ω) =ᵐ[giG1Measure]
        A.indicator (fun _ ↦ (5 / 48 : ℝ)) ∧ (5 / 24 : ℝ) ≠ 5 / 48 := by
  intro A; have hAx := giG1_isClaimsRunoff; have hStat := giG1_isStationaryClaimsRunoff
  have hB3 := (condExp_giG1_triple_coord0 (fun a b c ↦ if a ∧ b ∧ c then 5 / 6 else 0)
    (hStat.integrable_B hAx 0 3) (fun ω ↦ (giG1_val_one ω).1)).symm
  have hG1 := (condExp_giG1_triple_coord0 (fun a b _ ↦ if a ∧ b then 2 / 3 else 0)
    (integrable_backlogRetention hAx (t := 1) (by omega)) (fun ω ↦ (giG1_val_zero ω).2.2.1)).symm
  have hG2 := (condExp_giG1_triple_coord0
    (fun a b c ↦ if b ∧ c then (if a then (5 / 6 : ℝ) else 2 / 3) else 0)
    (integrable_backlogRetention hAx (t := 2) (by omega)) (fun ω ↦ (giG1_val_one ω).2)).symm
  rw [← calG_giG1_one_eq_comap] at hB3; rw [← calE_giG1_one_eq_comap] at hG1 hG2
  refine ⟨calG_giG1_one_eq_comap.symm ▸ MeasurableSet.preimage (measurableSet_singleton true)
      (Measurable.of_comap_le le_rfl),
    by rw [show A = giG1Coord 0 ⁻¹' {true} from rfl, ← Measure.map_apply (measurable_giG1Coord 0)
      (measurableSet_singleton true), (hasLaw_giG1_coord 0).map_eq, bernoulliFair_singleton true],
    ?_, ?_, by norm_num⟩
  · filter_upwards [hB3] with ω hω; by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← hω,
        ite_eq_left_iff.mpr fun hc ↦ absurd (show ω.1 0 = true from h) hc]; norm_num
    · simp [Set.indicator_of_notMem h]
  · filter_upwards [hG1, hG2] with ω h1 h2; by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← h1, ← h2, (giG1_val_zero ω).2.1]
      simp [show ω.1 0 = true from h]; norm_num
    · simp [Set.indicator_of_notMem h]

private lemma eq12_contra {m : MeasurableSpace giG1Space}
    (hF : giG1Measure[unprocessedReported 0 0 giG1B giG1R giG1C 0 | m] =ᵐ[giG1Measure]
      fun _ ↦ (3 / 4 : ℝ))
    (hG : giG1Measure[backlogRetention 0 giG1B giG1C 1 | m] =ᵐ[giG1Measure] fun _ ↦ (1 / 6 : ℝ))
    (h12 : giG1Measure[giG1B 0 2 | calG giG1B giG1R 0] =ᵐ[giG1Measure] fun ω ↦
      giG1Measure[unprocessedReported 0 0 giG1B giG1R giG1C 0 | m] ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 1 | m] ω) : False := by
  obtain ⟨hL, _, _, hne⟩ := giG1Errata_eq12_discrepancy
  have hAE : ∀ᵐ ω ∂giG1Measure, (1 / 4 : ℝ) = (3 / 4) * (1 / 6) := by
    filter_upwards [h12, hL, hF, hG] with ω h0 hLω hFω hGω; rw [h0, hFω, hGω] at hLω; exact hLω.symm
  exact hne hAE.exists.choose_spec

private lemma eq13_contra {m : MeasurableSpace giG1Space}
    (hR : ({ω : giG1Space | ω.1 0 = true}).indicator (fun ω ↦ giG1B 0 1 ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 1 | m] ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 2 | m] ω)
      =ᵐ[giG1Measure] ({ω : giG1Space | ω.1 0 = true}).indicator fun _ ↦ (5 / 48 : ℝ))
    (h13 : giG1Measure[giG1B 0 3 | calG giG1B giG1R 1] =ᵐ[giG1Measure] fun ω ↦
      giG1B 0 1 ω * giG1Measure[backlogRetention 0 giG1B giG1C 1 | m] ω *
        giG1Measure[backlogRetention 0 giG1B giG1C 2 | m] ω) : False := by
  obtain ⟨_, hAμ, hL, _, hne⟩ := giG1Errata_eq13_discrepancy
  have hAE : ∀ᵐ ω ∂giG1Measure, ω ∉ ({ω : giG1Space | ω.1 0 = true} : Set giG1Space) := by
    filter_upwards [h13, hL, hR] with ω h0 hLω hRω hA
    simp only [Set.indicator_of_mem (show ω ∈ {ω : giG1Space | ω.1 0 = true} from hA)] at hLω hRω
    exact hne (by rw [← hLω, h0, hRω])
  have hzero : giG1Measure ({ω : giG1Space | ω.1 0 = true} : Set giG1Space) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAE
  rw [hAμ] at hzero; norm_num at hzero

/-- Universal disproof of Theorem 5.6 eq `(19)` (`Backlog_v5.tex:625`, `calE_τ`-form). -/
theorem thm56_eq12_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      (∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
        μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
          (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[unprocessedReported i₀ J B R C τ | calE i₀ J B R τ] ω * μ[fun ω' ↦ ∏ l ∈
              Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
            else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[backlogRetention i₀ B C τ | calE i₀ J B R τ] ω *
            μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calE i₀ J B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, hCell⟩ := giG1Errata_admissible
  obtain ⟨_, hF, hG, _⟩ := giG1Errata_eq12_discrepancy; refine eq12_contra hF hG ?_
  filter_upwards [H hAx hProc hStat hCell (i := 0) (τ := 0) le_rfl le_rfl (k := 1) (by omega)]
    with ω h0
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_zero,
    Nat.cast_one, add_zero, zero_add, sub_zero, Int.reduceToNat, Nat.reduceAdd, giG1B_zero,
    zero_mul] at h0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), ite_eq_left_iff.mpr fun h ↦
      absurd ⟨le_rfl, le_rfl⟩ h, ite_eq_left_iff.mpr fun h ↦ absurd (le_refl (0 : ℤ)) h,
    zero_add, add_zero, show giG1R 0 0 ω / reportedAgg 0 giG1R 0 ω = 1 by simp, one_mul] at h0
  exact h0

/-- Universal disproof of Theorem 5.6 eq `(19)` (`Backlog_v5.tex:625, 629`, `calG_τ`-form). -/
theorem thm56_eq12_calG_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      (∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
        μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
          (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[unprocessedReported i₀ J B R C τ | calG B R τ] ω * μ[fun ω' ↦ ∏ l ∈ Finset.Icc
              1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[backlogRetention i₀ B C τ | calG B R τ] ω *
            μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calG B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, hCell⟩ := giG1Errata_admissible
  obtain ⟨_, hF, hG, _⟩ := giG1Errata_eq12_discrepancy
  rw [calE_giG1_zero_eq_bot, ← calG_giG1_zero_eq_bot] at hF hG; refine eq12_contra hF hG ?_
  filter_upwards [H hAx hProc hStat hCell (i := 0) (τ := 0) le_rfl le_rfl (k := 1) (by omega)]
    with ω h0
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_zero,
    Nat.cast_one, add_zero, zero_add, sub_zero, Int.reduceToNat, Nat.reduceAdd, giG1B_zero,
    zero_mul] at h0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), ite_eq_left_iff.mpr fun h ↦
      absurd ⟨le_rfl, le_rfl⟩ h, ite_eq_left_iff.mpr fun h ↦ absurd (le_refl (0 : ℤ)) h,
    zero_add, add_zero, show giG1R 0 0 ω / reportedAgg 0 giG1R 0 ω = 1 by simp, one_mul] at h0
  exact h0

/-- Universal disproof of Theorem 5.6 eq `(20)` (`Backlog_v5.tex:626`, `calE_τ`-form) for
`i + J < τ`. -/
theorem thm56_eq13_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      (∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
        μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
          (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → i + (J : ℤ) < τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[unprocessedReported i₀ J B R C τ | calE i₀ J B R τ] ω * μ[fun ω' ↦ ∏ l ∈
              Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω
            else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[backlogRetention i₀ B C τ | calE i₀ J B R τ] ω *
            μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calE i₀ J B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, hCell⟩ := giG1Errata_admissible
  obtain ⟨_, _, _, hR, _⟩ := giG1Errata_eq13_discrepancy; refine eq13_contra hR ?_
  filter_upwards [H hAx hProc hStat hCell (i := 0) (τ := 1) le_rfl (by omega) (by omega) (k := 1)
    (by omega)] with ω h0
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_zero, Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd] at h0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), ite_eq_right_iff.mpr fun h ↦
      absurd h (by decide), ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : ℤ) ≤ 1) h,
    zero_add, zero_add] at h0; exact h0

/-- Universal disproof of Theorem 5.6 eq `(20)` (`Backlog_v5.tex:626, 629`, `calG_τ`-form) for
`i + J < τ`. -/
theorem thm56_eq13_calG_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      (∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
        μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
          (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → i + (J : ℤ) < τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[unprocessedReported i₀ J B R C τ | calG B R τ] ω * μ[fun ω' ↦ ∏ l ∈ Finset.Icc
              1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[backlogRetention i₀ B C τ | calG B R τ] ω *
            μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calG B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, hCell⟩ := giG1Errata_admissible
  obtain ⟨_, _, _, hR, _⟩ := giG1Errata_eq13_discrepancy
  rw [calE_giG1_one_eq_comap, ← calG_giG1_one_eq_comap] at hR; refine eq13_contra hR ?_
  filter_upwards [H hAx hProc hStat hCell (i := 0) (τ := 1) le_rfl (by omega) (by omega) (k := 1)
    (by omega)] with ω h0
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_zero, Int.reduceAdd, Int.reduceToNat, Nat.reduceAdd] at h0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), ite_eq_right_iff.mpr fun h ↦
      absurd h (by decide), ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : ℤ) ≤ 1) h,
    zero_add, zero_add] at h0; exact h0

end Theorem56Refutations

section CapacityNonMeasurable

/-- Standing-hypothesis witness (`i₀ = 0, J = 0, R_{t,0} = 1, C_t ∈ {2, 3}`) proving that
`C 0` need not be `calH 0`-measurable (`Backlog_v5.tex:240`). -/
theorem capacity_not_measurable_calH_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B R P : ℤ → ℕ → Ω → ℝ)
      (C : ℤ → Ω → ℝ) (μ_dev : ℕ → ℝ), IsProbabilityMeasure μ ∧ IsClaimsRunoff 0 0 B R P C ∧
      IsBacklogFirstSharing μ 0 0 B R P C ∧ IsStationaryClaimsRunoff μ 0 0 B R P C μ_dev ∧
      ¬ Measurable[calH B R P 0] (C 0) := by
  let Ω := ℕ → Bool; let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ bernoulliFair)
  let R : ℤ → ℕ → Ω → ℝ := fun i j _ ↦ if 0 ≤ i ∧ j = 0 then 1 else 0
  let B : ℤ → ℕ → Ω → ℝ := fun _ _ _ ↦ 0; let φ : Bool → ℝ := fun b ↦ if b then 2 else 3
  let C : ℤ → Ω → ℝ := fun t u ↦ if 0 ≤ t then φ (u t.toNat) else 3
  let μ_dev : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0; have hφ : Measurable φ := .of_discrete
  have hRa (t : ℤ) (ht : 0 ≤ t) : reportedAgg 0 R t = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by
    simp only [reportedAgg_apply, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      CharP.cast_eq_zero, sub_zero, R, ht, and_self, ↓reduceIte]
  have hCn (n : ℕ) : C (n : ℤ) = φ ∘ fun u : Ω ↦ u n := funext fun u ↦ by simp [C]
  have hmp (k : ℕ) : HasLaw (fun u : Ω ↦ u k) bernoulliFair μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliFair) k).hasLaw
  have hAx : IsClaimsRunoff 0 0 B R R C :=
    { measurable_B := fun _ _ ↦ measurable_const, measurable_R := fun _ _ ↦ measurable_const
      measurable_P := fun _ _ ↦ measurable_const
      measurable_C := fun t ↦ by
        by_cases ht : 0 ≤ t
        · have hCeq : C t = C (t.toNat : ℤ) := by rw [show (t.toNat : ℤ) = t by omega]
          rw [hCeq, hCn]
          exact hφ.comp (measurable_pi_apply t.toNat)
        · rw [show C t = fun _ ↦ (3 : ℝ) from funext fun u ↦ by simp [C, ht]]
          exact measurable_const
      zero_before_i₀ := fun i hi _ _ ↦ by simp [R, B, not_le.mpr hi]
      reported_zero_gt_J := fun _ _ hj _ ↦ by simp [R, Nat.ne_of_gt hj]
      capacity_pos := fun _ _ _ ↦ by dsimp only [C, φ]; split_ifs <;> norm_num
      nonneg_R := fun _ _ _ ↦ by dsimp only [R]; split_ifs <;> norm_num
      nonneg_B := fun _ _ _ ↦ le_rfl, backlog_zero := fun _ _ ↦ rfl
      nonneg_P := fun _ _ _ ↦ by dsimp only [R]; split_ifs <;> norm_num
      closed_claims := fun _ _ _ ↦ rfl, backlog_dynamics := fun _ _ _ _ ↦ by simp [B]
      processed_agg_eq := fun t ht u ↦ by
        have hP : processedAgg 0 R t u = 1 := by
          rw [processedAgg_apply, Finset.sum_eq_single t] <;> [simp [R, ht];
            (intro i hi _; rw [Finset.mem_Icc] at hi; simp [R]; omega);
            (intro h; exact absurd (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) h)]
        rw [hP, show backlogAgg 0 B t u = 0 by simp [B], hRa t ht, zero_add,
          min_eq_left (by dsimp only [C, φ]; split_ifs <;> norm_num)] }
  have hProc : IsBacklogFirstSharing μ 0 0 B R R C :=
    { condExp_processed_eq := fun i _ t _ ↦ by
        have hsc (u) : u ∈ scEvent 0 0 B R C t := by rw [mem_scEvent_iff, show backlogAgg 0 B t u =
          0 by simp [B], hRa t (by omega), zero_add]; dsimp only [C, φ]; split_ifs <;> norm_num
        have hPeq : R i (t - i).toNat = fun u ↦ B i (t - i).toNat u * backlogProcProb 0 B C t u +
            R i (t - i).toNat u * reportedProcProb 0 0 B R C t u := funext fun u ↦ by
          simp [B, R, hsc u, show u ∉ (scEvent 0 0 B R C t)ᶜ ∩ scbEvent 0 B C t from fun h ↦
            h.1 (hsc u)]
        rw [← hPeq, show R i (t - i).toNat = fun _ ↦ R i (t - i).toNat (fun _ ↦ true) from rfl,
          condExp_const (sup_le (calF_le hAx t) (calG_le hAx t))] }
  have hHb (t : ℤ) : calH B R R t = ⊥ := le_bot_iff.mp (by
    rw [calH_le_iff]; exact fun _ _ _ ↦ ⟨⟨measurable_const, measurable_const⟩, measurable_const⟩)
  have hRe (i : ℤ) (hi : 0 ≤ i) : (R i 0 = fun _ ↦ (1 : ℝ)) ∧
      (fun u ↦ (μ_dev 0 / totalExpectedReported 0 μ_dev) * reportedAgg 0 R i u) = fun _ ↦ 1 :=
    ⟨funext fun _ ↦ by simp [R, hi], funext fun _ ↦ by rw [hRa i hi]; simp [μ_dev]⟩
  have hStat : IsStationaryClaimsRunoff μ 0 0 B R R C μ_dev :=
    { reported_iid := by
        simp only [Nat.cast_zero, zero_add]
        rw [show (fun n : ℕ ↦ reportedAgg 0 R (n : ℤ)) = fun _ _ ↦ 1 from
          funext fun n ↦ hRa n (by omega)]
        exact iIndepFun_const_real _ 1
      reported_ident := fun n ↦ by
        simp only [Nat.cast_zero, zero_add]
        rw [hRa n (by omega), hRa 0 le_rfl]
        exact .refl measurable_const.aemeasurable
      capacity_iid := by
        simp only [Nat.cast_zero, zero_add]
        rw [show (fun n : ℕ ↦ C (n : ℤ)) = fun n u ↦ φ (u n) from funext hCn]
        exact (iIndepFun_infinitePi
          (P := fun _ : ℕ ↦ bernoulliFair) fun _ ↦ measurable_id).comp _ fun _ ↦ hφ
      capacity_ident := fun n ↦ by
        simp only [Nat.cast_zero, zero_add]
        have hL (k : ℕ) : HasLaw (C (k : ℤ)) (bernoulliFair.map φ) μ :=
          hCn k ▸ HasLaw.comp ⟨hφ.aemeasurable, rfl⟩ (hmp k)
        exact (hL n).identDistrib (hL 0)
      indep_reported_capacity := by
        simp only [Nat.cast_zero, zero_add]
        rw [le_bot_iff.mp (iSup_le fun n ↦ by rw [hRa n (by omega)]; simp)]
        exact indep_bot_left _
      integrable_reported_all := fun t ht ↦ hRa t ht ▸ integrable_const 1
      integrable_capacity := by
        simp only [Nat.cast_zero, add_zero]
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hCn 0]
        exact (hmp 0).integrable_comp (integrable_bernoulliMeasure _ _ _ _)
      reported_mean_pos := by simp only [Nat.cast_zero, add_zero]; rw [hRa 0 le_rfl]; simp
      reported_mean_lt_capacity := by
        simp only [Nat.cast_zero, add_zero]
        have hC : ∫ u, C 0 u ∂μ = 5 / 2 := by
          change ∫ u, φ (u 0) ∂μ = 5 / 2
          rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ.aestronglyMeasurable,
            (hmp 0).map_eq, integral_bernoulliFair]
          norm_num [φ]
        rw [hRa 0 le_rfl, hC]
        norm_num
      indep_calH_futureAgg := fun t _ ↦ by rw [hHb t]; exact indep_bot_left _
      indep_calG_presentCapFutureAgg := fun t _ ↦ by
        rw [le_bot_iff.mp ((calG_le_calH B R R t).trans (hHb t).le)]
        exact indep_bot_left _
      mu_dev_pos := fun j hj ↦ by
        dsimp only [μ_dev]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_zero.mp hj) h]
        norm_num
      mu_dev_zero_gt_J := fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hj)
      reported_mean_eq_sum_mu := by
        simp only [Nat.cast_zero, add_zero]
        rw [hRa 0 le_rfl]
        simp [μ_dev]
      condExp_reported_calF := fun i hi j hj _ ↦ by
        obtain rfl := Nat.le_zero.mp hj
        simp only [Nat.cast_zero, add_zero]
        rw [(hRe i hi).1, (hRe i hi).2, condExp_const (calF_le hAx _)]
      condExp_reported_self := fun i hi j hj _ ↦ by
        obtain rfl := Nat.le_zero.mp hj
        simp only [Nat.cast_zero, add_zero]
        rw [(hRe i hi).1, (hRe i hi).2, condExp_const (measurable_reportedAgg hAx _).comap_le] }
  refine ⟨Ω, inferInstance, μ, B, R, R, C, μ_dev, inferInstance, hAx, hProc, hStat, fun hm ↦ ?_⟩
  rw [hHb 0] at hm; have hs : MeasurableSet[⊥] ((C 0) ⁻¹' {2}) := hm (measurableSet_singleton 2)
  have hpre : (C 0) ⁻¹' {2} = {u : Ω | u 0 = true} := by
    ext u; dsimp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred, C, φ]
    cases u 0 <;> norm_num
  rw [hpre, MeasurableSpace.measurableSet_bot_iff] at hs; rcases hs with h | h
  · have hmem : (fun _ : ℕ ↦ true) ∈ ({u : Ω | u 0 = true} : Set Ω) := rfl; rwa [h] at hmem
  · have hmem : (fun _ : ℕ ↦ false) ∈ (Set.univ : Set Ω) := trivial
    rw [← h] at hmem; exact Bool.false_ne_true hmem

end CapacityNonMeasurable

end Papers.arxiv_2409_09091
