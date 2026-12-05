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
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2409_09091.FiltrationConditional
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Errata: Assumption 5.1(ii), Theorem 5.6, and Corollary 5.9 (`Backlog_v5.tex:459, 616–661`)

Formalizes verified source discrepancies showing that `IsStationaryClaimsRunoff` (Assumption
5.1(ii))
does not imply the past-cell proportionality condition `hCellPast` and that without `hCellPast`,
general-lag (`k ≥ 1`) Theorem 5.6 (`Backlog_v5.tex:616–630`) and Corollary 5.9
(`Backlog_v5.tex:652–661`) fail even under deterministic constant capacity `C_t = 3/2`.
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
      have hne := hall (m + N + 1) (by omega)
      have hmax : lindleyWait 0 S A (m + N + 1) =
          lindleyWait 0 S A (m + N) + S (m + N) - A (m + N) := by
        rw [lindleyWait_succ] at hne ⊢
        rcases le_total 0 (lindleyWait 0 S A (m + N) + S (m + N) - A (m + N)) with h | h
        · exact max_eq_right h
        · exact absurd (max_eq_left h) hne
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
    rw [← integral_indicator_one (measurableSet_singleton b),
      show ({b} : Set Bool).indicator (1 : Bool → ℝ) = fun x ↦ if x = b then 1 else 0 from
        funext fun x ↦ by simp [Set.indicator_apply, eq_comm], integral_bernoulliFair]
    cases b <;> norm_num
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
    have hI : (⋂ k ∈ S, (fun _ : Ω ↦ c) ⁻¹' s k) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact h
    rw [hI, measure_univ, Finset.prod_eq_one fun k hk ↦ by
      rw [Set.preimage_const_of_mem (h k hk), measure_univ]]

end Helpers

section Assump51Witness

private abbrev assump51BaseMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliFair)

/-- Full-measure negative-drift event on `ℕ → Bool` for the correlated-cell counterexample. -/
def assump51DriftEvent : Set (ℕ → Bool) := {u : ℕ → Bool | Tendsto
  (fun n : ℕ ↦ ∑ s ∈ Finset.range n, ((if u s then (2 : ℝ) else 0) - 3 / 2)) atTop atBot}
/-- Definitional equation for `assump51DriftEvent`. -/
theorem assump51DriftEvent_def : assump51DriftEvent = {u : ℕ → Bool | Tendsto
    (fun n : ℕ ↦ ∑ s ∈ Finset.range n, ((if u s then (2 : ℝ) else 0) - 3 / 2))
      atTop atBot} := by rfl
private lemma measurableSet_assump51DriftEvent : MeasurableSet assump51DriftEvent :=
  assump51DriftEvent_def ▸ measurableSet_tendsto atBot fun _ ↦ Finset.measurable_sum _ fun s _ ↦
    (measurable_of_finite (fun b : Bool ↦ (if b then (2 : ℝ) else 0) - 3 / 2)).comp
      (measurable_pi_apply s)
private lemma ae_mem_assump51DriftEvent : ∀ᵐ u ∂assump51BaseMeasure, u ∈ assump51DriftEvent :=
  ae_tendsto_sum_atBot_bernoulliFair (f := fun b ↦ (if b then (2 : ℝ) else 0) - 3 / 2)
    (by norm_num)

/-- Sample space `Bool × ↥assump51DriftEvent` separating cell allocation from aggregate totals. -/
abbrev assump51Space : Type := Bool × ↥assump51DriftEvent
private abbrev assump51TailMeasure : Measure ↥assump51DriftEvent :=
  assump51BaseMeasure.comap Subtype.val
private instance instIsProbAssump51Tail : IsProbabilityMeasure assump51TailMeasure :=
  (MeasurableEmbedding.subtype_coe measurableSet_assump51DriftEvent).isProbabilityMeasure_comap
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using ae_mem_assump51DriftEvent)
private lemma assump51TailPreservingVal :
    MeasurePreserving Subtype.val assump51TailMeasure assump51BaseMeasure :=
  ⟨measurable_subtype_coe, by rw [assump51TailMeasure, (MeasurableEmbedding.subtype_coe
    measurableSet_assump51DriftEvent).map_comap, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Measure.restrict_eq_self_of_ae_mem ae_mem_assump51DriftEvent]⟩

/-- Product probability measure on `assump51Space`. -/
def assump51Measure : Measure assump51Space := bernoulliFair.prod assump51TailMeasure
/-- Probability measure instance on `assump51Space`. -/
instance isProbabilityMeasure_assump51Measure : IsProbabilityMeasure assump51Measure := by
  dsimp only [assump51Measure]; infer_instance

private def assump51Coord : Option ℕ → assump51Space → Bool
  | none => fun p ↦ p.1
  | some k => fun p ↦ p.2.1 k
private lemma measurable_assump51Coord (x : Option ℕ) : Measurable (assump51Coord x) := by
  cases x with
  | none => exact measurable_fst
  | some k => exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)

private lemma iIndepFun_assump51_tail :
    iIndepFun (fun (k : ℕ) (u : ↥assump51DriftEvent) ↦ u.1 k) assump51TailMeasure := by
  have hb := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliFair) fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hm k (hk : k ∈ S) : MeasurableSet ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k) :=
    (measurable_pi_apply k) (hs k hk)
  have hbS : assump51BaseMeasure (⋂ k ∈ S, (fun u : ℕ → Bool ↦ u k) ⁻¹' s k) =
      ∏ k ∈ S, assump51BaseMeasure ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k) := by
    simpa only [id_eq] using hb S fun k hk ↦ hs k hk
  simp_rw [show ∀ k, (fun u : ↥assump51DriftEvent ↦ u.1 k) ⁻¹' s k =
    Subtype.val ⁻¹' ((fun u : ℕ → Bool ↦ u k) ⁻¹' s k) from fun _ ↦ rfl, ← Set.preimage_iInter₂]
  rw [assump51TailPreservingVal.measure_preimage
      (Finset.measurableSet_biInter S hm).nullMeasurableSet, hbS]
  exact Finset.prod_congr rfl fun k hk ↦
    (assump51TailPreservingVal.measure_preimage (hm k hk).nullMeasurableSet).symm

private lemma iIndepFun_assump51_coords : iIndepFun assump51Coord assump51Measure := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let T : Finset ℕ := S.preimage some (fun _ _ _ _ h ↦ Option.some.inj h)
  let A₀ : Set Bool := if none ∈ S then s none else Set.univ
  have hSet : (⋂ x ∈ S, assump51Coord x ⁻¹' s x) =
      A₀ ×ˢ (⋂ k ∈ T, (fun u : ↥assump51DriftEvent ↦ u.1 k) ⁻¹' s (some k)) := by
    ext p; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, T]
    refine ⟨fun hp ↦ ⟨?_, fun k hk ↦ hp (some k) (Finset.mem_preimage.mp hk)⟩,
      fun ⟨hp1, hp2⟩ x hx ↦ ?_⟩
    · by_cases hn : none ∈ S
      · simp only [A₀, hn, ↓reduceIte]; exact hp none hn
      · simp only [A₀, hn, ↓reduceIte, Set.mem_univ]
    · cases x with
      | none => simp only [A₀, hx, ↓reduceIte] at hp1; exact hp1
      | some k => exact hp2 k (Finset.mem_preimage.mpr hx)
  have hTail := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp iIndepFun_assump51_tail)
    T (sets := fun k ↦ s (some k)) (fun k hk ↦ hs (some k) (Finset.mem_preimage.mp hk))
  have hSome (k : ℕ) : assump51Measure (assump51Coord (some k) ⁻¹' s (some k)) =
      assump51TailMeasure ((fun u : ↥assump51DriftEvent ↦ u.1 k) ⁻¹' s (some k)) := by
    rw [show assump51Coord (some k) ⁻¹' s (some k) =
        Set.univ ×ˢ ((fun u : ↥assump51DriftEvent ↦ u.1 k) ⁻¹' s (some k)) from by
        ext ⟨_, _⟩; simp [assump51Coord],
      assump51Measure, Measure.prod_prod, measure_univ, one_mul]
  have hNone : assump51Measure (assump51Coord none ⁻¹' s none) = bernoulliFair (s none) := by
    rw [show assump51Coord none ⁻¹' s none = s none ×ˢ Set.univ from by
        ext ⟨_, _⟩; simp [assump51Coord],
      assump51Measure, Measure.prod_prod, measure_univ, mul_one]
  have hProdT : ∏ k ∈ T, assump51TailMeasure ((fun u : ↥assump51DriftEvent ↦ u.1 k) ⁻¹'
      s (some k)) = ∏ x ∈ S.erase none, assump51Measure (assump51Coord x ⁻¹' s x) := by
    refine Finset.prod_bij (fun k _ ↦ some k) (fun k hk ↦ Finset.mem_erase.mpr
      ⟨Option.some_ne_none k, Finset.mem_preimage.mp hk⟩) (fun _ _ _ _ h ↦ Option.some.inj h)
      ?_ (fun k _ ↦ (hSome k).symm)
    intro x hx; rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
    cases x with
    | none => exact absurd rfl hxne
    | some k => exact ⟨k, Finset.mem_preimage.mpr hxS, rfl⟩
  rw [hSet]; conv_lhs => rw [assump51Measure, Measure.prod_prod, hTail, hProdT]
  by_cases hn : none ∈ S
  · simp only [A₀, hn, ↓reduceIte]; rw [← hNone]
    exact Finset.mul_prod_erase S (fun x ↦ assump51Measure (assump51Coord x ⁻¹' s x)) hn
  · simp only [A₀, hn, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem hn]

private lemma hasLaw_assump51_coord (x : Option ℕ) :
    HasLaw (assump51Coord x) bernoulliFair assump51Measure := by
  cases x with
  | none => exact ⟨measurable_fst.aemeasurable, by
      change Measure.map Prod.fst (bernoulliFair.prod assump51TailMeasure) = bernoulliFair
      rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  | some k =>
    have hsnd : MeasurePreserving Prod.snd assump51Measure assump51TailMeasure :=
      ⟨measurable_snd, by
        change Measure.map Prod.snd (bernoulliFair.prod assump51TailMeasure) = assump51TailMeasure
        rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bernoulliFair) k).comp
      (assump51TailPreservingVal.comp hsnd)).hasLaw

private def assump51X (s : ℕ) (p : assump51Space) : ℝ := if p.2.1 s then 2 else 0

/-- Cell reported claims `R_{i,j}` (`i₀ = 0, J = 1`). -/
def assump51R (i : ℤ) (j : ℕ) (p : assump51Space) : ℝ :=
  if 0 ≤ i ∧ j ≤ 1 then
    if j = 0 then (if i = 0 then (if p.2.1 0 then 2 else 0)
      else if p.1 then (if p.2.1 i.toNat then 2 else 0) else 0)
    else (if p.1 then 0 else if p.2.1 (i.toNat + 1) then 2 else 0)
  else 0
/-- Unapplied definitional equation for `assump51R`. -/
theorem assump51R_def (i : ℤ) (j : ℕ) : assump51R i j = fun p ↦
    if 0 ≤ i ∧ j ≤ 1 then
      if j = 0 then (if i = 0 then (if p.2.1 0 then 2 else 0)
        else if p.1 then (if p.2.1 i.toNat then 2 else 0) else 0)
      else (if p.1 then 0 else if p.2.1 (i.toNat + 1) then 2 else 0)
    else 0 := by rfl
/-- Applied definitional equation for `assump51R`. -/
@[simp, grind =] theorem assump51R_apply (i : ℤ) (j : ℕ) (p : assump51Space) :
    assump51R i j p = if 0 ≤ i ∧ j ≤ 1 then
      if j = 0 then (if i = 0 then (if p.2.1 0 then 2 else 0)
        else if p.1 then (if p.2.1 i.toNat then 2 else 0) else 0)
      else (if p.1 then 0 else if p.2.1 (i.toNat + 1) then 2 else 0) else 0 := by rfl

/-- Constant deterministic processing capacity `C_t = 3/2`. -/
def assump51C (_ : ℤ) (_ : assump51Space) : ℝ := 3 / 2
/-- Unapplied definitional equation for `assump51C`. -/
theorem assump51C_def (t : ℤ) : assump51C t = fun _ ↦ (3 / 2 : ℝ) := by rfl
/-- Applied definitional equation for `assump51C`. -/
@[simp, grind =] theorem assump51C_apply (t : ℤ) (p : assump51Space) :
    assump51C t p = (3 / 2 : ℝ) := by rfl

private def assump51Wait (n : ℕ) (p : assump51Space) : ℝ :=
  lindleyWait 0 (fun s ↦ assump51X s p) (fun _ ↦ 3 / 2) n

/-- Cell backlog counts `B_{i,j}` (`i₀ = 0, J = 1`). -/
def assump51B (i : ℤ) : ℕ → assump51Space → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun p ↦ if 0 ≤ i then let t := i.toNat + j
      assump51B i j p * retBacklog (assump51Wait t p) (3 / 2) +
        assump51R i j p * unprocRep (assump51Wait t p) (assump51X t p) (3 / 2) else 0
/-- Initial zero backlog for `assump51B`. -/
@[simp, grind =] theorem assump51B_zero (i : ℤ) (p : assump51Space) :
    assump51B i 0 p = 0 := by rfl

/-- Cell processed claims `P_{i,j}` (`i₀ = 0, J = 1`). -/
def assump51P (i : ℤ) (j : ℕ) (p : assump51Space) : ℝ :=
  if 0 ≤ i then assump51B i j p + assump51R i j p - assump51B i (j + 1) p else 0
/-- Unapplied definitional equation for `assump51P`. -/
theorem assump51P_def (i : ℤ) (j : ℕ) : assump51P i j = fun p ↦
    if 0 ≤ i then assump51B i j p + assump51R i j p - assump51B i (j + 1) p else 0 := by rfl

/-- Stationary development expectation vector `μ_dev` (`μ_dev 0 = μ_dev 1 = 1/2`). -/
def assump51MuDev (j : ℕ) : ℝ := if j ≤ 1 then (1 / 2 : ℝ) else 0
/-- Unapplied definitional equation for `assump51MuDev`. -/
theorem assump51MuDev_def : assump51MuDev = fun j : ℕ ↦ if j ≤ 1 then (1 / 2 : ℝ) else 0 := by
  rfl
/-- Applied definitional equation for `assump51MuDev`. -/
@[simp, grind =] theorem assump51MuDev_apply (j : ℕ) :
    assump51MuDev j = if j ≤ 1 then (1 / 2 : ℝ) else 0 := by rfl

private lemma assump51X_nat (s : ℕ) :
    assump51X s = (fun b : Bool ↦ if b then (2 : ℝ) else 0) ∘ assump51Coord (some s) := rfl
private lemma assump51X_nonneg (s : ℕ) (p : assump51Space) : 0 ≤ assump51X s p := by
  dsimp only [assump51X]; split_ifs <;> norm_num
private lemma assump51X_le_two (s : ℕ) (p : assump51Space) : assump51X s p ≤ 2 := by
  dsimp only [assump51X]; split_ifs <;> norm_num

private lemma reportedAgg_assump51R_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    reportedAgg 1 assump51R t = assump51X t.toNat := funext fun p ↦ by
  rw [reportedAgg_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, assump51R_apply, assump51X]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have htm1 : 0 ≤ t - 1 := by omega
    have hcast : (t - 1).toNat + 1 = t.toNat := by omega
    simp only [ht, le_rfl, true_and, htm1, ht0, ↓reduceIte, Nat.one_ne_zero, hcast]
    cases p.1 <;> cases p.2.1 t.toNat <;> simp

private lemma reportedAgg_assump51R_of_lt {t : ℤ} (ht : t < 0) :
    reportedAgg 1 assump51R t = 0 := funext fun p ↦ by
  rw [reportedAgg_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, assump51R_apply, show ¬ (0 ≤ t) by omega,
    show ¬ (0 ≤ t - 1) by omega, false_and, ↓reduceIte, Pi.zero_apply, add_zero]

private lemma measurable_assump51X_blockSigma {S : Set (Option ℕ)} {s : ℕ} (hs : some s ∈ S) :
    Measurable[blockSigma assump51Coord S] (assump51X s) := assump51X_nat s ▸
  (measurable_of_finite _).comp (measurable_blockSigma_of_mem (β := fun _ ↦ Bool) hs)

private lemma measurable_assump51Wait_blockSigma {S : Set (Option ℕ)} {n : ℕ}
    (hS : ∀ k < n, some k ∈ S) : Measurable[blockSigma assump51Coord S] (assump51Wait n) :=
  @measurable_lindleyWait _ (blockSigma assump51Coord S) _ _ _ _ measurable_const
    (fun k hk ↦ measurable_assump51X_blockSigma (hS k hk)) (fun _ _ ↦ measurable_const)

private lemma measurable_assump51R_blockSigma {S : Set (Option ℕ)} {i : ℤ} {j : ℕ}
    (hS : 0 ≤ i → j ≤ 1 → none ∈ S ∧ some (i.toNat + j) ∈ S) :
    Measurable[blockSigma assump51Coord S] (assump51R i j) := by
  by_cases hij : 0 ≤ i ∧ j ≤ 1; swap
  · rw [show assump51R i j = 0 from funext fun p ↦ by simp [hij]]; exact measurable_const
  obtain ⟨hnone, hsome⟩ := hS hij.1 hij.2
  have hmN : Measurable[blockSigma assump51Coord S] (assump51Coord none) :=
    measurable_blockSigma_of_mem (β := fun _ ↦ Bool) hnone
  have hmS := measurable_assump51X_blockSigma hsome
  by_cases hj : j = 0
  · subst hj; rw [Nat.add_zero] at hmS
    by_cases hi0 : i = 0
    · subst hi0; rw [show assump51R 0 0 = assump51X 0 from funext fun p ↦ by simp [assump51X]]
      exact hmS
    · rw [show assump51R i 0 = fun p ↦ if assump51Coord none p = true then assump51X i.toNat p
        else 0 from funext fun p ↦ by
        by_cases hp : p.1 <;> simp [hij.1, hi0, assump51Coord, assump51X, hp]]
      exact Measurable.ite (hmN (measurableSet_singleton true)) hmS measurable_const
  · have hj1 : j = 1 := by omega
    subst hj1
    rw [show assump51R i 1 = fun p ↦ if assump51Coord none p = true then 0
        else assump51X (i.toNat + 1) p from funext fun p ↦ by
      by_cases hp : p.1 <;> simp [hij.1, assump51Coord, assump51X, hp]]
    exact Measurable.ite (hmN (measurableSet_singleton true)) measurable_const hmS

private lemma measurable_assump51B_blockSigma {S : Set (Option ℕ)} {i : ℤ} {j : ℕ}
    (hS : 0 ≤ i → none ∈ S ∧ ∀ k < i.toNat + j, some k ∈ S) :
    Measurable[blockSigma assump51Coord S] (assump51B i j) := by
  induction j with | zero => exact measurable_const | succ j ih =>
    by_cases hi : 0 ≤ i; swap; · simp only [assump51B, hi, ↓reduceIte]; exact measurable_const
    simp only [assump51B, hi, ↓reduceIte]
    have hmW := measurable_assump51Wait_blockSigma (S := S) (n := i.toNat + j)
      fun k hk ↦ (hS hi).2 k (by omega)
    have hmX := measurable_assump51X_blockSigma ((hS hi).2 (i.toNat + j) (by omega))
    have hmR := measurable_assump51R_blockSigma (S := S) (i := i) (j := j)
      fun _ _ ↦ ⟨(hS hi).1, (hS hi).2 (i.toNat + j) (by omega)⟩
    have hc : Measurable[blockSigma assump51Coord S] (fun _ : assump51Space ↦ (3 / 2 : ℝ)) :=
      measurable_const
    exact ((ih fun h ↦ ⟨(hS h).1, fun k hk ↦ (hS h).2 k (by omega)⟩).mul
        (Measurable.ite (measurableSet_le hmW hc) measurable_const
          (measurable_const.sub (hc.div hmW)))).add
      (hmR.mul (Measurable.ite (measurableSet_le hmW hc)
        (Measurable.ite (measurableSet_le (hmW.add hmX) hc) measurable_const
          (measurable_const.sub ((hc.sub hmW).div hmX))) measurable_const))

private lemma assump51R_nonneg (i : ℤ) (j : ℕ) (p : assump51Space) : 0 ≤ assump51R i j p := by
  simp only [assump51R_apply]; split_ifs <;> norm_num

private lemma assump51B_nonneg (i : ℤ) (j : ℕ) (p : assump51Space) : 0 ≤ assump51B i j p := by
  induction j with | zero => simp | succ j ih =>
    by_cases hi : 0 ≤ i; swap; · simp [assump51B, hi]
    simp only [assump51B, hi, ↓reduceIte]
    exact add_nonneg (mul_nonneg ih (retBacklog_mem_Icc (by norm_num : (0 : ℝ) < 3 / 2)).1)
      (mul_nonneg (assump51R_nonneg i j p) unprocRep_mem_Icc.1)

private lemma assump51P_nonneg (i : ℤ) (j : ℕ) (p : assump51Space) : 0 ≤ assump51P i j p := by
  rw [assump51P_def]; by_cases hi : 0 ≤ i; swap; · simp [hi]
  simp only [hi, ↓reduceIte, assump51B]
  linarith [add_nonneg (mul_nonneg (assump51B_nonneg i j p) (sub_nonneg.mpr
      (retBacklog_mem_Icc (b := assump51Wait (i.toNat + j) p) (by norm_num : (0 : ℝ) < 3 / 2)).2))
    (mul_nonneg (assump51R_nonneg i j p) (sub_nonneg.mpr
      (unprocRep_mem_Icc (b := assump51Wait (i.toNat + j) p) (r := assump51X (i.toNat + j) p)
        (c := 3 / 2)).2))]

private lemma sum_Icc_assump51R {t : ℤ} (ht : 0 ≤ t) (p : assump51Space) :
    ∑ i ∈ Finset.Icc (0 : ℤ) t, assump51R i (t - i).toNat p = assump51X t.toNat p := by
  by_cases ht0 : t = 0
  · subst ht0; simp [assump51R_apply, assump51X]
  · have hsub : Finset.Icc (t - (1 : ℕ)) t ⊆ Finset.Icc (0 : ℤ) t := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi ⊢; omega
    have hsum : ∑ i ∈ Finset.Icc (t - (1 : ℕ)) t, assump51R i (t - i).toNat p =
        ∑ i ∈ Finset.Icc (0 : ℤ) t, assump51R i (t - i).toNat p :=
      Finset.sum_subset hsub fun i hi hni ↦ by
        rw [Finset.mem_Icc] at hi hni
        simp only [assump51R_apply, ite_eq_right_iff]; intro h; exfalso; omega
    rw [← hsum, ← reportedAgg_eq_sum_Icc 1 assump51R t p, reportedAgg_assump51R_of_nonneg ht]

private lemma backlogAgg_assump51B_nat (n : ℕ) (p : assump51Space) :
    backlogAgg 0 assump51B (n : ℤ) p = assump51Wait n p := by
  induction n with | zero => rw [backlogAgg_apply]; simp [assump51Wait] | succ n ih =>
    have hIcc : Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (n : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hterm : ∀ i ∈ Finset.Icc (0 : ℤ) (n : ℤ), assump51B i ((n + 1 : ℕ) - i).toNat p =
        assump51B i (n - i).toNat p * retBacklog (assump51Wait n p) (3 / 2) +
          assump51R i (n - i).toNat p * unprocRep (assump51Wait n p) (assump51X n p) (3 / 2) :=
      fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [show (((n + 1 : ℕ) : ℤ) - i).toNat = (n - i).toNat + 1 by omega]
        simp [assump51B, hi.1, show i.toNat + (n - i).toNat = n by omega]
    rw [backlogAgg_apply, hIcc, Finset.sum_insert (by simp), Int.sub_self, Int.toNat_zero,
      assump51B_zero, zero_add, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← backlogAgg_apply, ih,
      sum_Icc_assump51R (Nat.cast_nonneg n) p, Int.toNat_natCast,
      mul_retBacklog_add_mul_unprocRep (assump51X_nonneg n p) (by norm_num : (0 : ℝ) < 3 / 2)]
    simp only [assump51Wait, lindleyWait_succ, max_comm]

private lemma assump51_closed_claims (i : ℤ) (hi : 0 ≤ i) (p : assump51Space) :
    (∑' j, assump51R i j p) = ∑' j, assump51P i j p := by
  obtain ⟨M, _, hWM⟩ := exists_lindleyWait_eq_zero_of_tendsto_atBot p.2.2 (i.toNat + 2)
  have hBk : assump51B i (M - i.toNat) p = 0 := by
    have hagg := backlogAgg_assump51B_nat M p
    rw [show assump51Wait M p = 0 from hWM, backlogAgg_apply] at hagg
    have hle := Finset.single_le_sum (s := Finset.Icc (0 : ℤ) (M : ℤ))
      (fun i' _ ↦ assump51B_nonneg i' ((M : ℤ) - i').toNat p) (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
    rw [show ((M : ℤ) - i).toNat = M - i.toNat by omega] at hle
    exact le_antisymm (by linarith) (assump51B_nonneg i (M - i.toNat) p)
  have hR0 : ∀ m ≥ M - i.toNat, assump51R i m p = 0 := fun m hm ↦ by simp; omega
  have hB0 (d : ℕ) : assump51B i (M - i.toNat + d) p = 0 := by
    induction d with | zero => exact hBk | succ d ih =>
      rw [show M - i.toNat + (d + 1) = (M - i.toNat + d) + 1 by omega]
      simp only [assump51B, hi, ↓reduceIte]
      rw [ih, hR0 _ (by omega), zero_mul, zero_mul, add_zero]
  have hP0 (m : ℕ) (hm : M - i.toNat ≤ m) : assump51P i m p = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; simp only [assump51P_def, hi, ↓reduceIte]
    rw [hB0 d, hR0 _ (by omega), show M - i.toNat + d + 1 = M - i.toNat + (d + 1) by omega,
      hB0 (d + 1)]; ring
  have hsum (m : ℕ) : ∑ j ∈ Finset.range m, assump51R i j p =
      assump51B i m p + ∑ j ∈ Finset.range m, assump51P i j p := by
    induction m with | zero => simp | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [assump51P_def, hi, ↓reduceIte]; ring
  rw [tsum_eq_sum (s := Finset.range (M - i.toNat)) (fun j hj ↦ hR0 j (by simpa using hj)),
    tsum_eq_sum (s := Finset.range (M - i.toNat)) (fun j hj ↦ hP0 j (by simpa using hj)),
    hsum (M - i.toNat), hBk, zero_add]

private lemma assump51_isClaimsRunoff :
    IsClaimsRunoff 0 1 assump51B assump51R assump51P assump51C where
  measurable_B i j := (measurable_assump51B_blockSigma (S := Set.univ) fun _ ↦
    ⟨trivial, fun _ _ ↦ trivial⟩).mono (blockSigma_le Set.univ fun x _ ↦
      measurable_assump51Coord x) le_rfl
  measurable_R i j := (measurable_assump51R_blockSigma (S := Set.univ) fun _ _ ↦
    ⟨trivial, trivial⟩).mono (blockSigma_le Set.univ fun x _ ↦ measurable_assump51Coord x) le_rfl
  measurable_P i j := by
    rw [assump51P_def]; by_cases hi : 0 ≤ i; swap; · simp [hi]
    have hmB (k : ℕ) := (measurable_assump51B_blockSigma (S := Set.univ) (i := i) (j := k)
      fun _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩).mono
      (blockSigma_le Set.univ fun x _ ↦ measurable_assump51Coord x) le_rfl
    have hmR := (measurable_assump51R_blockSigma (S := Set.univ) (i := i) (j := j) fun _ _ ↦
      ⟨trivial, trivial⟩).mono
      (blockSigma_le Set.univ fun x _ ↦ measurable_assump51Coord x) le_rfl
    simp only [hi, ↓reduceIte]; exact ((hmB j).add hmR).sub (hmB (j + 1))
  measurable_C _ := measurable_const
  zero_before_i₀ i hi j p := by
    have hB : assump51B i j p = 0 := by cases j <;> simp [assump51B, not_le.mpr hi]
    simp [assump51P_def, not_le.mpr hi, hB]
  reported_zero_gt_J i j hj p := by simp [assump51R_apply, show ¬ j ≤ 1 by omega]
  capacity_pos _ _ _ := by norm_num
  nonneg_R := assump51R_nonneg; nonneg_B := assump51B_nonneg; backlog_zero _ _ := rfl
  nonneg_P := assump51P_nonneg; closed_claims := assump51_closed_claims
  backlog_dynamics i hi j p := by simp only [assump51P_def, hi, ↓reduceIte]; ring
  processed_agg_eq t ht p := by
    rw [processedAgg_apply, backlogAgg_apply, reportedAgg_assump51R_of_nonneg ht, assump51C_apply]
    have hterm : ∀ i ∈ Finset.Icc (0 : ℤ) t, assump51P i (t - i).toNat p =
        assump51B i (t - i).toNat p + assump51R i (t - i).toNat p -
          assump51B i ((t - i).toNat + 1) p :=
      fun i hi ↦ by rw [Finset.mem_Icc] at hi; simp [assump51P_def, hi.1]
    have hB_cur : ∑ i ∈ Finset.Icc (0 : ℤ) t, assump51B i (t - i).toNat p =
        assump51Wait t.toNat p := by
      have h := backlogAgg_assump51B_nat t.toNat p
      rwa [backlogAgg_apply, show (t.toNat : ℤ) = t by omega] at h
    have hB_succ : ∑ i ∈ Finset.Icc (0 : ℤ) t, assump51B i ((t - i).toNat + 1) p =
        assump51Wait (t.toNat + 1) p := by
      have h := backlogAgg_assump51B_nat (t.toNat + 1) p
      have hIcc : Finset.Icc (0 : ℤ) (t + 1) = insert (t + 1) (Finset.Icc (0 : ℤ) t) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show ((t.toNat + 1 : ℕ) : ℤ) = t + 1 by omega, backlogAgg_apply, hIcc,
        Finset.sum_insert (by simp), Int.sub_self, Int.toNat_zero, assump51B_zero, zero_add] at h
      rw [← h]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [show (t + 1 - i).toNat = (t - i).toNat + 1 by omega]
    have hW1 : assump51Wait (t.toNat + 1) p =
        max 0 (assump51Wait t.toNat p + assump51X t.toNat p - 3 / 2) := by
      dsimp only [assump51Wait]; rw [lindleyWait_succ, max_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_Icc_assump51R ht p, hB_succ, hB_cur, hW1]
    rcases le_total (assump51Wait t.toNat p + assump51X t.toNat p) (3 / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private lemma integrable_assump51_reportedAgg (t : ℤ) :
    Integrable (reportedAgg 1 assump51R t) assump51Measure :=
  (integrable_const (2 : ℝ)).mono'
    (measurable_reportedAgg assump51_isClaimsRunoff t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (reportedAgg_nonneg assump51_isClaimsRunoff t p)]
      by_cases ht : 0 ≤ t
      · rw [reportedAgg_assump51R_of_nonneg ht]; exact assump51X_le_two _ _
      · rw [reportedAgg_assump51R_of_lt (not_le.mp ht)]; norm_num)

private lemma assump51_isBacklogFirstSharing :
    IsBacklogFirstSharing assump51Measure 0 1 assump51B assump51R assump51P assump51C where
  condExp_processed_eq i hi t ht := by
    classical
    have hAx := assump51_isClaimsRunoff
    have hP_eq : assump51P i (t - i).toNat = fun p ↦
        assump51B i (t - i).toNat p * backlogProcProb 0 assump51B assump51C t p +
          assump51R i (t - i).toNat p *
            reportedProcProb 0 1 assump51B assump51R assump51C t p := funext fun p ↦ by
      have hB : backlogAgg 0 assump51B t p = assump51Wait t.toNat p := by
        have h := backlogAgg_assump51B_nat t.toNat p; rwa [show (t.toNat : ℤ) = t by omega] at h
      have hR : reportedAgg 1 assump51R t p = assump51X t.toNat p := by
        rw [reportedAgg_assump51R_of_nonneg (by omega)]
      have h1 : backlogProcProb 0 assump51B assump51C t p =
          1 - retBacklog (assump51Wait t.toNat p) (3 / 2) := by
        rw [backlogProcProb_apply, retBacklog]
        simp only [Set.indicator_apply, Set.mem_compl_iff, mem_scbEvent_iff, hB, assump51C_apply]
        split_ifs <;> ring
      have h2 : reportedProcProb 0 1 assump51B assump51R assump51C t p =
          1 - unprocRep (assump51Wait t.toNat p) (assump51X t.toNat p) (3 / 2) := by
        rw [reportedProcProb_apply, unprocRep]
        simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff, mem_scEvent_iff,
          mem_scbEvent_iff, hB, hR, assump51C_apply]
        split_ifs <;> first | tauto | linarith [assump51X_nonneg t.toNat p]
      rw [h1, h2]; simp only [assump51P_def, assump51B, hi, ↓reduceIte]
      rw [show i.toNat + (t - i).toNat = t.toNat by omega]; ring
    have hmeas : Measurable[calF 0 1 assump51B assump51R assump51P t ⊔ calG assump51B assump51R t]
        (assump51P i (t - i).toNat) :=
      hP_eq ▸ (((measurable_B_calG assump51B assump51R (by omega)).mono le_sup_right le_rfl).mul
          ((measurable_backlogProcProb_calF hAx (by omega)).mono le_sup_left le_rfl)).add
        (((measurable_R_calG assump51B assump51R (by omega)).mono le_sup_right le_rfl).mul
          ((measurable_reportedProcProb_calF hAx (by omega)).mono le_sup_left le_rfl))
    have hint : Integrable (assump51P i (t - i).toNat) assump51Measure :=
      integrable_P_of_integrable_reportedAgg hAx (fun s _ ↦ integrable_assump51_reportedAgg s) i _
    rw [condExp_of_stronglyMeasurable (sup_le (calF_le hAx t) (calG_le hAx t))
      hmeas.stronglyMeasurable hint, hP_eq]

private lemma calF_assump51_le_tail (t : ℤ) :
    calF 0 1 assump51B assump51R assump51P t ≤ blockSigma assump51Coord (Set.range some) := by
  have hAx := assump51_isClaimsRunoff; rw [calF_le_iff]; intro s _
  by_cases hs : 0 ≤ s; swap
  · rw [reportedAgg_assump51R_of_lt (not_le.mp hs),
      show backlogAgg 0 assump51B s = 0 from funext fun p ↦ backlogAgg_of_lt _ p (not_le.mp hs),
      show processedAgg 0 assump51P s = 0 from
        funext fun p ↦ processedAgg_of_lt _ p (not_le.mp hs)]
    exact ⟨⟨measurable_const, measurable_const⟩, measurable_const⟩
  have hR :
      Measurable[blockSigma assump51Coord (Set.range some)] (reportedAgg 1 assump51R s) := by
    rw [reportedAgg_assump51R_of_nonneg hs]
    exact measurable_assump51X_blockSigma (Set.mem_range_self s.toNat)
  have hB : Measurable[blockSigma assump51Coord (Set.range some)] (backlogAgg 0 assump51B s) := by
    rw [show backlogAgg 0 assump51B s = assump51Wait s.toNat from funext fun p ↦ by
      have h := backlogAgg_assump51B_nat s.toNat p
      rwa [show (s.toNat : ℤ) = s by omega] at h]
    exact measurable_assump51Wait_blockSigma fun k _ ↦ Set.mem_range_self k
  have hP :
      Measurable[blockSigma assump51Coord (Set.range some)] (processedAgg 0 assump51P s) := by
    rw [show processedAgg 0 assump51P s = fun p ↦
        min (backlogAgg 0 assump51B s p + reportedAgg 1 assump51R s p) (3 / 2) from
      funext fun p ↦ hAx.processed_agg_eq s hs p]
    exact (hB.add hR).min measurable_const
  exact ⟨⟨hR, hB⟩, hP⟩

private lemma calH_assump51_le_blockSigma (t : ℤ) :
    calH assump51B assump51R assump51P t ≤
      blockSigma assump51Coord (insert none (some '' Set.Iic t.toNat)) := by
  rw [calH_le_iff]; intro i j hij
  have hR := measurable_assump51R_blockSigma
    (S := insert none (some '' Set.Iic t.toNat)) (i := i) (j := j)
    fun hi0 hj1 ↦ ⟨Set.mem_insert _ _,
      Set.mem_insert_of_mem _ ⟨i.toNat + j, Set.mem_Iic.mpr (by omega), rfl⟩⟩
  have hB (k : ℕ) (hk : i + (k : ℤ) ≤ t) := measurable_assump51B_blockSigma
    (S := insert none (some '' Set.Iic t.toNat)) (i := i) (j := k) fun hi0 ↦
      ⟨Set.mem_insert _ _, fun m hm ↦
        Set.mem_insert_of_mem _ ⟨m, Set.mem_Iic.mpr (by omega), rfl⟩⟩
  refine ⟨⟨hR, hB j hij⟩, ?_⟩; rw [assump51P_def]; by_cases hi : 0 ≤ i; swap; · simp [hi]
  simp only [hi, ↓reduceIte]; exact ((hB j hij).add hR).sub (measurable_assump51B_blockSigma
    fun hi0 ↦ ⟨Set.mem_insert _ _, fun m hm ↦
      Set.mem_insert_of_mem _ ⟨m, Set.mem_Iic.mpr (by omega), rfl⟩⟩)

private lemma integral_assump51Coord_ite (x : Option ℕ) (a b : ℝ) :
    ∫ p, (if assump51Coord x p then a else b) ∂assump51Measure = (a + b) / 2 := by
  have hm : Measurable (fun z : Bool ↦ if z then a else b) := measurable_of_finite _
  change ∫ p, (fun z : Bool ↦ if z then a else b) (assump51Coord x p) ∂assump51Measure = _
  rw [← integral_map (measurable_assump51Coord x).aemeasurable hm.aestronglyMeasurable,
    (hasLaw_assump51_coord x).map_eq, integral_bernoulliFair]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma condExp_mul_assump51Coord (m : MeasurableSpace assump51Space)
    (x : Option ℕ) (S : Set (Option ℕ)) (hxS : x ∉ S)
    (hmS : m ≤ blockSigma assump51Coord S) (hm : m ≤ Prod.instMeasurableSpace)
    {f W : assump51Space → ℝ} (a b : ℝ)
    (hf : f = ((fun z : Bool ↦ if z then a else b) ∘ assump51Coord x) * W)
    (hf_int : Integrable f assump51Measure) (hmW : Measurable[m] W) :
    assump51Measure[f | m] =ᵐ[assump51Measure] fun p ↦ ((a + b) / 2) * W p := by
  let _ : MeasurableSpace assump51Space := Prod.instMeasurableSpace
  have hmean := integral_assump51Coord_ite x a b
  let Z : assump51Space → ℝ := (fun z : Bool ↦ if z then a else b) ∘ assump51Coord x
  have hmZ : Measurable[blockSigma assump51Coord {x}] Z :=
    (measurable_of_finite _).comp (measurable_blockSigma_of_mem (β := fun _ ↦ Bool) rfl)
  have hZ_int : Integrable Z assump51Measure :=
    (integrable_const (max |a| |b|)).mono'
      (hmZ.mono (blockSigma_le _ fun y _ ↦
        measurable_assump51Coord y) le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Z, Function.comp_apply]; split_ifs <;> simp)
  have hInd : Indep (blockSigma assump51Coord {x}) m assump51Measure :=
    indep_of_indep_of_le (indep_blockSigma_of_disjoint iIndepFun_assump51_coords
      measurable_assump51Coord (Set.disjoint_singleton_left.mpr hxS)) le_rfl hmS
  have hp := condExp_mul_of_stronglyMeasurable_right hmW.stronglyMeasurable (hf ▸ hf_int) hZ_int
  have hi := condExp_indep_eq (blockSigma_le _ fun y _ ↦ measurable_assump51Coord y) hm
    hmZ.stronglyMeasurable hInd
  rw [hf]; filter_upwards [hp, hi] with p h1 h2
  simp only [Pi.mul_apply] at h1; rw [h1, h2]; change (∫ q, (if assump51Coord x q then a else b)
    ∂assump51Measure) * W p = _; rw [hmean]

private lemma condExp_assump51R_of_le (m : MeasurableSpace assump51Space)
    {i : ℤ} {j : ℕ} (hi : 0 ≤ i) (hj : j ≤ 1) (ht : 1 ≤ i + (j : ℤ))
    (hmR : Measurable[m] (reportedAgg 1 assump51R (i + (j : ℤ))))
    (hmTail : m ≤ blockSigma assump51Coord (Set.range some)) :
    assump51Measure[assump51R i j | m] =ᵐ[assump51Measure] fun p ↦
      (assump51MuDev j / totalExpectedReported 1 assump51MuDev) *
        reportedAgg 1 assump51R (i + (j : ℤ)) p := by
  let _ : MeasurableSpace assump51Space := Prod.instMeasurableSpace
  have hR_int : Integrable (assump51R i j) assump51Measure :=
    integrable_R_of_integrable_reportedAgg assump51_isClaimsRunoff
      (fun s _ ↦ integrable_assump51_reportedAgg s) i j
  have hZ_eq : assump51R i j =
      ((fun z : Bool ↦ if z then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 1)) ∘
        assump51Coord none) * reportedAgg 1 assump51R (i + (j : ℤ)) := funext fun p ↦ by
    rw [Pi.mul_apply, Function.comp_apply, reportedAgg_assump51R_of_nonneg (by omega)]
    by_cases hj0 : j = 0
    · subst hj0; have hi0 : i ≠ 0 := by omega
      simp only [Nat.cast_zero, add_zero, assump51R_apply, hi, true_and, ↓reduceIte,
        hi0, assump51Coord, assump51X]; cases p.1 <;> simp
    · have hj1 : j = 1 := by omega
      subst hj1; have hcast : (i + (1 : ℕ)).toNat = i.toNat + 1 := by omega
      simp only [assump51R_apply, hi, le_rfl, true_and, Nat.one_ne_zero, ↓reduceIte, hcast,
        assump51Coord, assump51X]; cases p.1 <;> simp
  have hce := condExp_mul_assump51Coord m none (Set.range some) (by simp) hmTail
    (hmTail.trans (blockSigma_le _ fun x _ ↦ measurable_assump51Coord x))
    (if j = 0 then (1 : ℝ) else 0) (if j = 0 then 0 else 1) hZ_eq hR_int hmR
  have hmu : assump51MuDev j / totalExpectedReported 1 assump51MuDev = 1 / 2 := by
    simp [assump51MuDev_apply, hj, totalExpectedReported_apply, Finset.sum_range_succ]; norm_num
  filter_upwards [hce] with p hp; rw [hp, hmu]; split_ifs <;> norm_num

private lemma assump51_isStationaryClaimsRunoff :
    IsStationaryClaimsRunoff assump51Measure 0 1 assump51B assump51R assump51P assump51C
      assump51MuDev := by
  let ψ : Bool → ℝ := fun b ↦ if b then (2 : ℝ) else 0
  have hψ : Measurable ψ := measurable_of_finite ψ
  have hcoord : iIndepFun (fun n : ℕ ↦ assump51Coord (some (n + 1))) assump51Measure :=
    iIndepFun_assump51_coords.precomp (fun m n h ↦ by simpa using h)
  have hRn (n : ℕ) : reportedAgg 1 assump51R (0 + (1 : ℤ) + (n : ℤ)) =
      ψ ∘ assump51Coord (some (n + 1)) := by
    rw [zero_add, show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
      reportedAgg_assump51R_of_nonneg (by omega), Int.toNat_natCast]; rfl
  have hDisj (t : ℤ) :
      Disjoint (insert none (some '' Set.Iic t.toNat)) (some '' Set.Ioi t.toNat) :=
    Set.disjoint_left.mpr fun x h1 ⟨k, hk, hxk⟩ ↦ by
      rcases h1 with rfl | ⟨m, hm, hxm⟩
      · cases hxk
      · rw [← hxk] at hxm; rw [Option.some.inj hxm] at hm
        simp only [Set.mem_Iic, Set.mem_Ioi] at hm hk; omega
  exact
    { reported_iid := by
        simp only [Nat.cast_one]
        rw [show (fun n : ℕ ↦ reportedAgg 1 assump51R (0 + (1 : ℤ) + n)) =
          fun n ↦ ψ ∘ assump51Coord (some (n + 1)) from funext hRn]
        exact hcoord.comp _ fun _ ↦ hψ
      reported_ident := fun n ↦ by
        simp only [Nat.cast_one]
        have hL (k : ℕ) : HasLaw (reportedAgg 1 assump51R (0 + (1 : ℤ) + k))
            (bernoulliFair.map ψ) assump51Measure :=
          hRn k ▸ HasLaw.comp ⟨hψ.aemeasurable, rfl⟩ (hasLaw_assump51_coord (some (k + 1)))
        exact (hL n).identDistrib (hL 0)
      capacity_iid := by
        simp only [Nat.cast_one, zero_add]
        rw [show (fun (n : ℕ) (p : assump51Space) ↦ assump51C (1 + (n : ℤ)) p) =
          fun _ _ ↦ (3 / 2 : ℝ) from rfl]; exact iIndepFun_const_real _ (3 / 2)
      capacity_ident := fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable
      indep_reported_capacity := by
        have hbot : (⨆ n : ℕ, MeasurableSpace.comap (assump51C (0 + (1 : ℕ) + n))
            inferInstance) = ⊥ :=
          le_antisymm (iSup_le fun n ↦ by rw [assump51C_def]; simp) bot_le
        rw [hbot]; exact indep_bot_right _
      integrable_reported_all := fun t _ ↦ integrable_assump51_reportedAgg t
      integrable_capacity := integrable_const _
      reported_mean_pos := by
        simp only [Nat.cast_one, zero_add,
          reportedAgg_assump51R_of_nonneg (by omega : (0 : ℤ) ≤ 1)]
        rw [show (1 : ℤ).toNat = 1 from rfl, show assump51X 1 =
          fun p ↦ if assump51Coord (some 1) p then 2 else 0 from rfl, integral_assump51Coord_ite]
        norm_num
      reported_mean_lt_capacity := by
        simp only [Nat.cast_one, zero_add,
          reportedAgg_assump51R_of_nonneg (by omega : (0 : ℤ) ≤ 1)]
        rw [show (1 : ℤ).toNat = 1 from rfl, show assump51X 1 =
          fun p ↦ if assump51Coord (some 1) p then 2 else 0 from rfl, integral_assump51Coord_ite,
          show (fun ω : assump51Space ↦ assump51C 1 ω) = fun _ ↦ 3 / 2 from rfl,
          integral_const, smul_eq_mul, measureReal_def, measure_univ]; norm_num
      indep_calH_futureAgg := fun t ht ↦ by
        have hfut : futureAggSigma 1 assump51R assump51C t ≤
            blockSigma assump51Coord (some '' Set.Ioi t.toNat) := by
          rw [futureAggSigma_le_iff]; intro s hs
          refine ⟨?_, measurable_const⟩; rw [reportedAgg_assump51R_of_nonneg (by omega)]
          exact measurable_assump51X_blockSigma ⟨s.toNat, Set.mem_Ioi.mpr (by omega), rfl⟩
        exact indep_of_indep_of_le (indep_blockSigma_of_disjoint iIndepFun_assump51_coords
          measurable_assump51Coord (hDisj t)) (calH_assump51_le_blockSigma t) hfut
      indep_calG_presentCapFutureAgg := fun t ht ↦ by
        have hfut : presentCapFutureAggSigma 1 assump51R assump51C t ≤
            blockSigma assump51Coord (some '' Set.Ioi t.toNat) := by
          rw [presentCapFutureAggSigma_le_iff]
          refine ⟨measurable_const, fun s hs ↦ ⟨?_, measurable_const⟩⟩
          rw [reportedAgg_assump51R_of_nonneg (by omega)]
          exact measurable_assump51X_blockSigma ⟨s.toNat, Set.mem_Ioi.mpr (by omega), rfl⟩
        exact indep_of_indep_of_le (indep_blockSigma_of_disjoint iIndepFun_assump51_coords
          measurable_assump51Coord (hDisj t))
          ((calG_le_calH assump51B assump51R assump51P t).trans (calH_assump51_le_blockSigma t))
          hfut
      mu_dev_pos := fun j hj ↦ by simp [hj]
      mu_dev_zero_gt_J := fun j hj ↦ by simp [show ¬ j ≤ 1 by omega]
      reported_mean_eq_sum_mu := by
        simp only [Nat.cast_one, zero_add,
          reportedAgg_assump51R_of_nonneg (by omega : (0 : ℤ) ≤ 1)]
        rw [show (1 : ℤ).toNat = 1 from rfl, show assump51X 1 =
          fun p ↦ if assump51Coord (some 1) p then 2 else 0 from rfl, integral_assump51Coord_ite]
        simp [totalExpectedReported_apply, Finset.sum_range_succ]; norm_num
      condExp_reported_calF := fun i hi j hj ht ↦ condExp_assump51R_of_le _ hi hj (by omega)
        (measurable_reportedAgg_calF 0 1 assump51B assump51R assump51P le_rfl)
        (calF_assump51_le_tail _)
      condExp_reported_self := fun i hi j hj ht ↦ condExp_assump51R_of_le _ hi hj (by omega)
        (Measurable.of_comap_le le_rfl) (measurable_iff_comap_le.mp (by
          rw [reportedAgg_assump51R_of_nonneg (by omega)]
          exact measurable_assump51X_blockSigma (Set.mem_range_self _))) }

/-- Joint admissibility of the correlated-cell deterministic-capacity witness
(`i₀=0, J=1, C=3/2`): all standing assumptions hold with `C_t = 3/2` everywhere. -/
theorem assump51_counterexample_admissible :
    IsProbabilityMeasure assump51Measure ∧
      IsClaimsRunoff 0 1 assump51B assump51R assump51P assump51C ∧
      IsBacklogFirstSharing assump51Measure 0 1 assump51B assump51R assump51P assump51C ∧
      IsStationaryClaimsRunoff assump51Measure 0 1 assump51B assump51R assump51P assump51C
        assump51MuDev ∧
      (∀ t ω, assump51C t ω = 3 / 2) :=
  ⟨isProbabilityMeasure_assump51Measure, assump51_isClaimsRunoff, assump51_isBacklogFirstSharing,
    assump51_isStationaryClaimsRunoff, fun _ _ ↦ rfl⟩

end Assump51Witness

section Assumption51AndCor59Errata

private lemma assump51Measure_three_coords {x₀ x₁ x₂ : Option ℕ}
    (hx : x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂) (b₀ b₁ b₂ : Bool) :
    assump51Measure {p | assump51Coord x₀ p = b₀ ∧ assump51Coord x₁ p = b₁ ∧
      assump51Coord x₂ p = b₂} = (1 / 8 : ℝ≥0∞) := by
  let S : Finset (Option ℕ) := {x₀, x₁, x₂}
  let s : Option ℕ → Set Bool := fun x ↦ if x = x₀ then {b₀} else if x = x₁ then {b₁} else {b₂}
  have hms (x : Option ℕ) : MeasurableSet (s x) := by
    dsimp only [s]; split_ifs <;> exact measurableSet_singleton _
  have hInter : {p | assump51Coord x₀ p = b₀ ∧ assump51Coord x₁ p = b₁ ∧
      assump51Coord x₂ p = b₂} = ⋂ x ∈ S, assump51Coord x ⁻¹' s x := by
    ext p; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, S, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h0, h1, h2⟩ x h ↦ ?_, fun hp ↦ ⟨?_, ?_, ?_⟩⟩
    · rcases h with rfl | rfl | rfl
      · simp [s, h0]
      · simp [s, hx.1.symm, h1]
      · simp [s, hx.2.1.symm, hx.2.2.symm, h2]
    · have := hp x₀ (.inl rfl); simpa [s] using this
    · have := hp x₁ (.inr (.inl rfl)); simpa [s, hx.1.symm] using this
    · have := hp x₂ (.inr (.inr rfl)); simpa [s, hx.2.1.symm, hx.2.2.symm] using this
  have hInd := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp iIndepFun_assump51_coords) S
    (sets := s) fun x _ ↦ hms x
  have hOne (x : Option ℕ) : assump51Measure (assump51Coord x ⁻¹' s x) = (1 / 2 : ℝ≥0∞) := by
    rw [← Measure.map_apply (measurable_assump51Coord x) (hms x),
      (hasLaw_assump51_coord x).map_eq]
    dsimp only [s]; split_ifs <;> exact bernoulliFair_singleton _
  rw [hInter, hInd, Finset.prod_insert (by simp [hx.1, hx.2.1]),
    Finset.prod_insert (by simp [hx.2.2]), Finset.prod_singleton, hOne, hOne, hOne]
  simp only [one_div]; rw [← ENNReal.mul_inv (by simp) (by simp),
    ← ENNReal.mul_inv (by simp) (by simp)]; norm_num

/-- Explicit `calF_2 ⊔ calG_1`-measurable discrepancy at `i=1, j=1, t_p=1` refuting
`IsStationaryClaimsRunoff → hCellPast`. -/
theorem assump51_hCellPast_discrepancy :
    let S : Set assump51Space := {p | assump51R 1 0 p = 2 ∧ reportedAgg 1 assump51R 2 p = 2}
    MeasurableSet[calF 0 1 assump51B assump51R assump51P 2 ⊔ calG assump51B assump51R 1] S ∧
      assump51Measure S = (1 / 8 : ℝ≥0∞) ∧
      (∫ p in S, assump51R 1 1 p ∂assump51Measure) = 0 ∧
      (∫ p in S, (assump51MuDev 1 / totalExpectedReported 1 assump51MuDev) *
        reportedAgg 1 assump51R 2 p ∂assump51Measure) = 1 / 8 ∧ (0 : ℝ) ≠ 1 / 8 := by
  intro S; have hAx := assump51_isClaimsRunoff
  have hm : calF 0 1 assump51B assump51R assump51P 2 ⊔ calG assump51B assump51R 1 ≤
      (inferInstance : MeasurableSpace assump51Space) := sup_le (calF_le hAx 2) (calG_le hAx 1)
  have hSm : MeasurableSet[calF 0 1 assump51B assump51R assump51P 2 ⊔
      calG assump51B assump51R 1] S :=
    (((measurable_R_calG assump51B assump51R (by omega)).mono le_sup_right le_rfl)
      (measurableSet_singleton 2)).inter
      (((measurable_reportedAgg_calF 0 1 assump51B assump51R assump51P le_rfl).mono
        le_sup_left le_rfl) (measurableSet_singleton 2))
  have hSeq : S = {p | assump51Coord none p = true ∧ assump51Coord (some 1) p = true ∧
      assump51Coord (some 2) p = true} := by
    ext p; simp only [S, Set.mem_ofPred, assump51R_apply, reportedAgg_assump51R_of_nonneg
      (by omega : (0 : ℤ) ≤ 2), assump51X, assump51Coord]
    cases p.1 <;> cases h1 : p.2.1 1 <;> cases h2 : p.2.1 2 <;> simp [h1, h2]
  have hSμ : assump51Measure S = (1 / 8 : ℝ≥0∞) := by
    rw [hSeq]; exact assump51Measure_three_coords (by decide) true true true
  have hSreal : assump51Measure.real S = 1 / 8 := by rw [measureReal_def, hSμ]; norm_num
  have hL : ∫ p in S, assump51R 1 1 p ∂assump51Measure = 0 := by
    have h0 : Set.EqOn (assump51R 1 1) (fun _ ↦ (0 : ℝ)) S := fun p hp ↦ by
      rw [hSeq] at hp; simp [assump51R_apply, show p.1 = true from hp.1]
    rw [setIntegral_congr_fun (hm S hSm) h0]; simp
  have hR : ∫ p in S, (assump51MuDev 1 / totalExpectedReported 1 assump51MuDev) *
      reportedAgg 1 assump51R 2 p ∂assump51Measure = 1 / 8 := by
    have h1 : Set.EqOn (fun p ↦ (assump51MuDev 1 / totalExpectedReported 1 assump51MuDev) *
        reportedAgg 1 assump51R 2 p) (fun _ ↦ (1 : ℝ)) S := fun p hp ↦ by
      have hR2 : reportedAgg 1 assump51R 2 p = 2 := hp.2
      dsimp only; rw [hR2, assump51MuDev_apply]
      norm_num [totalExpectedReported_apply, Finset.sum_range_succ]
    rw [setIntegral_congr_fun (hm S hSm) h1, setIntegral_const, hSreal, smul_eq_mul, mul_one]
  exact ⟨hSm, hSμ, hL, hR, by norm_num⟩

/-- Universal disproof showing Assumption 5.1(ii) (`IsStationaryClaimsRunoff`) does not imply the
past-cell proportionality condition `hCellPast` needed in Theorem 5.6 and Corollary 5.9. -/
theorem assumption51_ii_not_implies_hCellPast :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p : ℤ, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
        μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
          (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) := by
  intro H
  obtain ⟨_, hAx, hProc, hStat, _⟩ := assump51_counterexample_admissible
  obtain ⟨hSm, _, hL, hR, hne⟩ := assump51_hCellPast_discrepancy
  have hm : calF 0 1 assump51B assump51R assump51P 2 ⊔ calG assump51B assump51R 1 ≤
      (inferInstance : MeasurableSpace assump51Space) := sup_le (calF_le hAx 2) (calG_le hAx 1)
  have hCE := H hAx hProc hStat 1 (by omega) 1 le_rfl 1 le_rfl (by omega)
  rw [show (1 : ℤ) + (1 : ℕ) = 2 by rfl] at hCE
  have hIntEq := setIntegral_condExp hm (hStat.integrable_R hAx 1 1) hSm
  have hRHS := setIntegral_congr_ae (hm _ hSm) (by filter_upwards [hCE] with p hp _ using hp)
  exact hne (by rw [← hL, ← hIntEq, hRHS, hR])

private lemma assump51Wait_two_le_one (p : assump51Space) : assump51Wait 2 p ≤ 1 := by
  cases h0 : p.2.1 0 <;> cases h1 : p.2.1 1 <;>
    simp [assump51Wait, assump51X, h0, h1] <;> norm_num

private lemma assump51_retention_two_eq_zero :
    backlogRetention 0 assump51B assump51C 2 = 0 := funext fun p ↦ by
  have hB2 : backlogAgg 0 assump51B 2 p = assump51Wait 2 p := backlogAgg_assump51B_nat 2 p
  have hscb : p ∈ scbEvent 0 assump51B assump51C 2 := by
    rw [mem_scbEvent_iff, hB2, assump51C_apply]
    exact (assump51Wait_two_le_one p).trans (by norm_num)
  rw [backlogRetention_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb),
    Pi.zero_apply]

private lemma integrable_assump51_F2 :
    Integrable (unprocessedReported 0 1 assump51B assump51R assump51C 2) assump51Measure :=
  integrable_unprocessedReported_of_integrable_reportedAgg assump51_isClaimsRunoff
    assump51_isStationaryClaimsRunoff.integrable_reported_all (by omega)

private lemma assump51_condExp_F2_of_le (m : MeasurableSpace assump51Space)
    (hmB : MeasurableSpace.comap (backlogAgg 0 assump51B 2) inferInstance ≤ m)
    (hmH : m ≤ calH assump51B assump51R assump51P 1) :
    assump51Measure[unprocessedReported 0 1 assump51B assump51R assump51C 2 | m]
      =ᵐ[assump51Measure] fun p ↦ (1 / 2 : ℝ) * (assump51Wait 2 p + 1 / 2) := by
  let _ : MeasurableSpace assump51Space := Prod.instMeasurableSpace
  have hAx := assump51_isClaimsRunoff
  let W : assump51Space → ℝ := fun p ↦ assump51Wait 2 p + 1 / 2
  have hF2 : unprocessedReported 0 1 assump51B assump51R assump51C 2 =
      ((fun z : Bool ↦ if z then (1 : ℝ) else 0) ∘ assump51Coord (some 2)) * W :=
    funext fun p ↦ by
      have hB2 : backlogAgg 0 assump51B 2 p = assump51Wait 2 p := backlogAgg_assump51B_nat 2 p
      have hR2 : reportedAgg 1 assump51R 2 p = assump51X 2 p := by
        rw [reportedAgg_assump51R_of_nonneg (by omega), show (2 : ℤ).toNat = 2 from rfl]
      have hW0 : 0 ≤ assump51Wait 2 p := lindleyWait_nonneg le_rfl _ _ _
      have hW1 : assump51Wait 2 p ≤ 1 := assump51Wait_two_le_one p
      have hscb : p ∈ scbEvent 0 assump51B assump51C 2 := by
        rw [mem_scbEvent_iff, hB2, assump51C_apply]; linarith
      rw [Pi.mul_apply, Function.comp_apply, unprocessedReported_apply, reportedUnprocProb_apply,
        hR2, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hscb), zero_add]
      cases h2 : p.2.1 2
      · have hsc : p ∈ scEvent 0 1 assump51B assump51R assump51C 2 := by
          rw [mem_scEvent_iff, hB2, hR2, assump51C_apply]; dsimp only [assump51X]; rw [h2]; simp
          linarith
        have hn : p ∉ (scEvent 0 1 assump51B assump51R assump51C 2)ᶜ ∩
            scbEvent 0 assump51B assump51C 2 := fun h ↦ h.1 hsc
        rw [Set.indicator_of_notMem hn]; simp [assump51Coord, h2, assump51X]
      · have hnsc : p ∉ scEvent 0 1 assump51B assump51R assump51C 2 := by
          rw [mem_scEvent_iff, hB2, hR2, assump51C_apply]; dsimp only [assump51X]; rw [h2]; simp
          linarith
        have hm : p ∈ (scEvent 0 1 assump51B assump51R assump51C 2)ᶜ ∩
            scbEvent 0 assump51B assump51C 2 := ⟨hnsc, hscb⟩
        rw [Set.indicator_of_mem hm, hB2, hR2, assump51C_apply]
        simp [W, assump51Coord, h2, assump51X]; ring
  have hW_eq : W = fun p ↦ backlogAgg 0 assump51B 2 p + 1 / 2 := funext fun p ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, backlogAgg_assump51B_nat 2 p]
  have hmW : Measurable[m] W := hW_eq ▸ (Measurable.of_comap_le hmB).add measurable_const
  have hxS : some 2 ∉ insert none (some '' Set.Iic (1 : ℤ).toNat) := fun h ↦ by
    rcases h with h | ⟨k, hk, hxk⟩
    · cases h
    · rw [Option.some.inj hxk] at hk; simp at hk
  have hce := condExp_mul_assump51Coord m (some 2) (insert none (some '' Set.Iic (1 : ℤ).toNat))
    hxS (hmH.trans (calH_assump51_le_blockSigma 1)) (hmH.trans (calH_le hAx 1)) 1 0 hF2
    integrable_assump51_F2 hmW
  filter_upwards [hce] with p hp; rw [hp]; norm_num [W]

/-- Explicit `calG_1`-measurable discrepancy at `i=1, τ=1, k=1` refuting Corollary 5.9 and
Theorem 5.6 without `hCellPast` even when `C_t = 3/2` is deterministic constant. -/
theorem assump51_cor59_discrepancy :
    let E₂ : Set assump51Space := {p | assump51R 1 0 p = 2 ∧ assump51B 0 1 p = 0}
    MeasurableSet[calG assump51B assump51R 1] E₂ ∧ assump51Measure E₂ = (1 / 8 : ℝ≥0∞) ∧
      E₂.indicator (assump51Measure[assump51B 1 2 | calG assump51B assump51R 1])
        =ᵐ[assump51Measure] E₂.indicator (fun _ ↦ (0 : ℝ)) ∧
      E₂.indicator (fun p ↦ (assump51MuDev 1 / totalExpectedReported 1 assump51MuDev) *
        assump51Measure[unprocessedReported 0 1 assump51B assump51R assump51C 2 |
          MeasurableSpace.comap (backlogAgg 0 assump51B 2) inferInstance] p) =ᵐ[assump51Measure]
        E₂.indicator (fun _ ↦ (1 / 4 : ℝ)) ∧ (0 : ℝ) ≠ 1 / 4 := by
  intro E₂; have hAx := assump51_isClaimsRunoff; have hStat := assump51_isStationaryClaimsRunoff
  have hE₂m : MeasurableSet[calG assump51B assump51R 1] E₂ :=
    ((measurable_R_calG assump51B assump51R (by omega)) (measurableSet_singleton 2)).inter
      ((measurable_B_calG assump51B assump51R (by omega)) (measurableSet_singleton 0))
  have hB01 : ∀ p, assump51B 0 1 p = if p.2.1 0 then (1 / 2 : ℝ) else 0 := fun p ↦ by
    cases h0 : p.2.1 0
    · simp [assump51B, assump51Wait, assump51X, retBacklog, unprocRep, h0]
    · simp [assump51B, assump51Wait, assump51X, retBacklog, unprocRep, h0]; norm_num
  have hE₂eq : E₂ = {p | assump51Coord none p = true ∧ assump51Coord (some 0) p = false ∧
      assump51Coord (some 1) p = true} := by
    ext p; simp only [E₂, Set.mem_ofPred, assump51R_apply, hB01 p, assump51Coord]
    cases p.1 <;> cases p.2.1 0 <;> cases h1 : p.2.1 1 <;> simp [h1]
  have hE₂μ : assump51Measure E₂ = (1 / 8 : ℝ≥0∞) := by
    rw [hE₂eq]; exact assump51Measure_three_coords (by decide) true false true
  have hB12 : ∀ p ∈ E₂, assump51B 1 2 p = 0 := fun p hp ↦ by
    rw [hE₂eq] at hp; obtain ⟨hnone, h0, h1⟩ := hp; simp only [assump51Coord] at hnone h0 h1
    have hW2 : assump51Wait 2 p = 1 / 2 := by
      simp [assump51Wait, assump51X, h0, h1]; norm_num
    simp [assump51B, assump51R_apply, hW2, retBacklog, hnone]; norm_num
  have hLHS : E₂.indicator (assump51Measure[assump51B 1 2 | calG assump51B assump51R 1])
      =ᵐ[assump51Measure] E₂.indicator (fun _ ↦ (0 : ℝ)) := by
    have hInd0 : E₂.indicator (assump51B 1 2) = fun _ ↦ (0 : ℝ) := funext fun p ↦ by
      by_cases hp : p ∈ E₂ <;> simp [hp, hB12]
    have hpull := (condExp_indicator (hStat.integrable_B hAx 1 2) hE₂m).symm
    have hce0 : assump51Measure[E₂.indicator (assump51B 1 2) | calG assump51B assump51R 1] =
        fun _ ↦ (0 : ℝ) := by rw [hInd0, condExp_const (calG_le hAx 1)]
    filter_upwards [hpull] with p hp; by_cases hpE : p ∈ E₂
    · rw [hp, hce0]; simp [hpE]
    · simp [hpE]
  have hF2 := assump51_condExp_F2_of_le _ le_rfl ((measurable_iff_comap_le.mp
    (measurable_backlogAgg_add_one_calE_of_const hAx (by omega) (fun _ ↦ rfl))).trans
    ((calE_le_calG 0 1 assump51B assump51R 1).trans
      (calG_le_calH assump51B assump51R assump51P 1)))
  refine ⟨hE₂m, hE₂μ, hLHS, ?_, by norm_num⟩
  filter_upwards [hF2] with p hp; by_cases hpE : p ∈ E₂
  · rw [Set.indicator_of_mem hpE, Set.indicator_of_mem hpE, hp]
    rw [hE₂eq] at hpE; obtain ⟨_, h0, h1⟩ := hpE; simp only [assump51Coord] at h0 h1
    have hW2 : assump51Wait 2 p = 1 / 2 := by simp [assump51Wait, assump51X, h0, h1]; norm_num
    rw [hW2, assump51MuDev_apply]; simp [totalExpectedReported_apply, Finset.sum_range_succ]
    norm_num
  · simp [Set.indicator_of_notMem hpE]

private lemma assump51_contra_of_m (m : MeasurableSpace assump51Space)
    (hmB : MeasurableSpace.comap (backlogAgg 0 assump51B 2) inferInstance ≤ m)
    (hmH : m ≤ calH assump51B assump51R assump51P 1)
    (hEq : assump51Measure[assump51B 1 2 | calG assump51B assump51R 1] =ᵐ[assump51Measure]
      fun p ↦ (assump51MuDev 1 / totalExpectedReported 1 assump51MuDev) *
        assump51Measure[unprocessedReported 0 1 assump51B assump51R assump51C 2 | m] p) :
    False := by
  let _ : MeasurableSpace assump51Space := Prod.instMeasurableSpace
  let E₂ : Set assump51Space := {p | assump51R 1 0 p = 2 ∧ assump51B 0 1 p = 0}
  obtain ⟨_, hE₂μ, hLHS, hRHS_B, hne⟩ := assump51_cor59_discrepancy
  have hF2m := assump51_condExp_F2_of_le m hmB hmH
  have hF2B := assump51_condExp_F2_of_le _ le_rfl ((measurable_iff_comap_le.mp
    (measurable_backlogAgg_add_one_calE_of_const assump51_isClaimsRunoff (by omega)
      (fun _ ↦ rfl))).trans ((calE_le_calG 0 1 assump51B assump51R 1).trans
      (calG_le_calH assump51B assump51R assump51P 1)))
  have hAE : ∀ᵐ p ∂assump51Measure, p ∉ E₂ := by
    filter_upwards [hEq, hLHS, hRHS_B, hF2m, hF2B] with p hp hL hRB hm hB hpE
    rw [Set.indicator_of_mem (show p ∈ E₂ from hpE),
      Set.indicator_of_mem (show p ∈ E₂ from hpE)] at hL hRB
    rw [hp, hm, ← hB] at hL; exact hne (by rw [← hL, hRB])
  have hzero : assump51Measure E₂ = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAE
  rw [hE₂μ] at hzero; norm_num at hzero

/-- Universal disproof showing Theorem 5.6 (`calE_τ`-form) fails without `hCellPast` even under
Assumption 5.1 (`IsStationaryClaimsRunoff`) and deterministic constant capacity. -/
theorem thm56_without_hCellPast_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' * ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calE i₀ J B R τ] ω else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
            ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calE i₀ J B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, _⟩ := assump51_counterexample_admissible
  have h56 := H hAx hProc hStat (i := 1) (τ := 1) (by omega) (by omega) (k := 1) (by omega)
  refine assump51_contra_of_m _ (measurable_iff_comap_le.mp
      (measurable_backlogAgg_add_one_calE_of_const hAx (by omega) (fun _ ↦ rfl)))
    ((calE_le_calG 0 1 assump51B assump51R 1).trans
      (calG_le_calH assump51B assump51R assump51P 1)) ?_
  filter_upwards [h56] with p hp
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_one, sub_self,
    Int.toNat_zero, Int.reduceAdd, Nat.reduceAdd, Int.toNat_one, assump51_retention_two_eq_zero,
    Pi.zero_apply, mul_zero, assump51B_zero, zero_mul] at hp
  rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2)] at hp
  have hce0 : (fun _ : assump51Space ↦ (0 : ℝ)) = 0 := rfl
  simp only [Finset.prod_empty, mul_one, hce0, condExp_zero, Pi.zero_apply, mul_zero, ite_self,
    add_zero, show (1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 2 by decide] at hp
  exact hp

/-- Universal disproof showing Theorem 5.6 (`calG_τ`-form) fails without `hCellPast` even under
Assumption 5.1 (`IsStationaryClaimsRunoff`) and deterministic constant capacity. -/
theorem thm56_calG_without_hCellPast_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            μ[fun ω' ↦ unprocessedReported i₀ J B R C τ ω' * ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' | calG B R τ] ω else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * μ[fun ω' ↦ backlogRetention i₀ B C τ ω' *
            ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              calG B R τ] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, _⟩ := assump51_counterexample_admissible
  have h56 := H hAx hProc hStat (i := 1) (τ := 1) (by omega) (by omega) (k := 1) (by omega)
  refine assump51_contra_of_m _ ((measurable_iff_comap_le.mp
      (measurable_backlogAgg_add_one_calE_of_const hAx (by omega) (fun _ ↦ rfl))).trans
      (calE_le_calG 0 1 assump51B assump51R 1)) (calG_le_calH assump51B assump51R assump51P 1) ?_
  filter_upwards [h56] with p hp
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_one, sub_self,
    Int.toNat_zero, Int.reduceAdd, Nat.reduceAdd, Int.toNat_one, assump51_retention_two_eq_zero,
    Pi.zero_apply, mul_zero, assump51B_zero, zero_mul] at hp
  rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2)] at hp
  have hce0 : (fun _ : assump51Space ↦ (0 : ℝ)) = 0 := rfl
  simp only [Finset.prod_empty, mul_one, hce0, condExp_zero, Pi.zero_apply, mul_zero, ite_self,
    add_zero, show (1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 2 by decide] at hp
  exact hp

/-- Universal disproof showing Corollary 5.9 (`Backlog_v5.tex:652–661`) fails without `hCellPast`
even under constant deterministic capacity `C_t = c` and Assumption 5.1. -/
theorem cor59_without_hCellPast_refuted :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ}
        {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ},
      IsClaimsRunoff i₀ J B R P C → IsBacklogFirstSharing μ i₀ J B R P C →
      IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev →
      ∀ {c : ℝ}, (∀ t ω, C t ω = c) →
      ∀ {i τ : ℤ}, i₀ ≤ i → i₀ + (J : ℤ) ≤ τ → ∀ {k : ℕ}, i ≤ τ + (k : ℤ) →
        μ[B i ((τ - i + (k : ℤ)).toNat + 1) | calG B R τ] =ᵐ[μ] fun ω ↦
          (∑ m ∈ Finset.Icc 1 k, if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * μ[fun ω' ↦
              unprocessedReported i₀ J B R C (τ + (m : ℤ)) ω' * ∏ l ∈ Finset.Icc (m + 1) k,
                backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
                  MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω else 0) +
          (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then (R i (τ - i).toNat ω / reportedAgg J R τ ω) *
            unprocessedReported i₀ J B R C τ ω * μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k,
              backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
                MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω else 0) +
          (if i ≤ τ then B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
            μ[fun ω' ↦ ∏ l ∈ Finset.Icc 1 k, backlogRetention i₀ B C (τ + (l : ℤ)) ω' |
              MeasurableSpace.comap (backlogAgg i₀ B (τ + 1)) inferInstance] ω else 0)) := by
  intro H; obtain ⟨_, hAx, hProc, hStat, hC⟩ := assump51_counterexample_admissible
  have h59 := H hAx hProc hStat hC (i := 1) (τ := 1) (by omega) (by omega) (k := 1) (by omega)
  refine assump51_contra_of_m _ le_rfl ((measurable_iff_comap_le.mp
      (measurable_backlogAgg_add_one_calE_of_const hAx (by omega) (fun _ ↦ rfl))).trans
      ((calE_le_calG 0 1 assump51B assump51R 1).trans
        (calG_le_calH assump51B assump51R assump51P 1))) ?_
  filter_upwards [h59] with p hp
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton, Nat.cast_one, sub_self,
    Int.toNat_zero, Int.reduceAdd, Nat.reduceAdd, Int.toNat_one, assump51_retention_two_eq_zero,
    Pi.zero_apply, assump51B_zero, zero_mul] at hp
  rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2)] at hp
  have hce0 : (fun _ : assump51Space ↦ (0 : ℝ)) = 0 := rfl
  simp only [Finset.prod_empty, mul_one, hce0, condExp_zero, Pi.zero_apply, mul_zero, ite_self,
    add_zero, show (1 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 2 by decide] at hp
  exact hp

end Assumption51AndCor59Errata

end Papers.arxiv_2409_09091
