module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Probability.BanachRegularVariation.RegularVariation
public import PaperLib.Probability.BanachRegularVariation.VaguePositiveRay
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

/-!
# Order Statistics, Empirical Ray Measure, Tail Quantile, and Second-Moment Continuity

Formalizes descending `k`-th largest order statistics, the empirical tail point measure on
`(0, ∞]`, upper-tail quantile asymptotics, Lemma `l:cont` (`lemma_cont_bounded` + unbounded
counterexamples), and Lemma `l:cont-2` (`lemma_cont2`) of `arXiv:2405.17318` (under standard
Lean axioms).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2405_17318

private abbrev Ray : Type := Set.Ioi (0 : ℝ≥0∞)
private abbrev rayIci (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t ≤ x.1}
private abbrev rayIoi (t : ℝ) : Set Ray := {x : Ray | ENNReal.ofReal t < x.1}

/-- Map-based evaluation of `survivalFun` for `AEMeasurable` random variables. -/
theorem survivalFun_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : AEMeasurable R P) (x : ℝ) :
    survivalFun (P.map R) x = P.real {ω | x < R ω} := by
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, Measure.real,
    Measure.map_apply_of_aemeasurable hR measurableSet_Ioi]; rfl

/-- Integrability and linearity of finite sums of real-valued integrable functions. -/
theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure Ray)
    (A : Set Ray) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-! ### 1. Descending $k$-th largest order statistic -/

section OrderStatistics

variable {n : ℕ}

/-- Descending $k$-th largest order statistic $R_{(k)}$ of `r : Fin n → ℝ` for `1 ≤ k ≤ n`. -/
def topKthOrderStat (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨n - k, by omega⟩ r

/-- Definitional unfolding of `topKthOrderStat`. -/
theorem topKthOrderStat_def (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) :
    topKthOrderStat k hk1 hkn r = TauCeti.orderStatistic ⟨n - k, by omega⟩ r := by rfl

/-- Evaluation of `topKthOrderStat` via `TauCeti.orderStatistic`. -/
@[simp, grind =]
theorem topKthOrderStat_eq_orderStatistic (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) :
    topKthOrderStat k hk1 hkn r = TauCeti.orderStatistic ⟨n - k, by omega⟩ r := by rfl

private lemma card_filter_add_not (r : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n ↦ p (r i)).card +
      (Finset.univ.filter fun i : Fin n ↦ ¬ p (r i)).card = n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin n ↦ p (r i))

/-- Upper bound characterization `R_{(k)} ≤ t ↔ #{i | t < r i} < k`. -/
theorem topKthOrderStat_le_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (t : ℝ) :
    topKthOrderStat k hk1 hkn r ≤ t ↔ (Finset.univ.filter fun i : Fin n ↦ t < r i).card < k := by
  rw [topKthOrderStat_eq_orderStatistic, TauCeti.orderStatistic_le_iff]
  have hsum := card_filter_add_not r (· ≤ t); simp only [not_le] at hsum; dsimp only; omega

/-- Strict lower bound characterization `t < R_{(k)} ↔ k ≤ #{i | t < r i}`. -/
theorem lt_topKthOrderStat_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (t : ℝ) :
    t < topKthOrderStat k hk1 hkn r ↔ k ≤ (Finset.univ.filter fun i : Fin n ↦ t < r i).card := by
  rw [← not_le, topKthOrderStat_le_iff, not_lt]

/-- Strict upper bound characterization `R_{(k)} < t ↔ #{i | t ≤ r i} < k`. -/
theorem topKthOrderStat_lt_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (t : ℝ) :
    topKthOrderStat k hk1 hkn r < t ↔ (Finset.univ.filter fun i : Fin n ↦ t ≤ r i).card < k := by
  rw [topKthOrderStat_eq_orderStatistic, TauCeti.orderStatistic_lt_iff]
  have hsum := card_filter_add_not r (· < t); simp only [not_lt] at hsum; dsimp only; omega

/-- Weak lower bound characterization `t ≤ R_{(k)} ↔ k ≤ #{i | t ≤ r i}`. -/
theorem le_topKthOrderStat_iff (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (r : Fin n → ℝ) (t : ℝ) :
    t ≤ topKthOrderStat k hk1 hkn r ↔ k ≤ (Finset.univ.filter fun i : Fin n ↦ t ≤ r i).card := by
  rw [← not_lt, topKthOrderStat_lt_iff, not_lt]

/-- For `k = 1`, `topKthOrderStat` equals the sample maximum. -/
theorem topKthOrderStat_one (h1n : 1 ≤ n) (r : Fin n → ℝ) :
    topKthOrderStat 1 le_rfl h1n r = Finset.univ.sup' ⟨⟨0, h1n⟩, Finset.mem_univ _⟩ r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [topKthOrderStat_eq_orderStatistic,
    show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m by ext; simp,
    TauCeti.orderStatistic_last]

/-- Nonnegativity of `topKthOrderStat` on nonnegative tuples. -/
theorem topKthOrderStat_nonneg_of_nonneg (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : 0 ≤ topKthOrderStat k hk1 hkn r := by
  rw [le_topKthOrderStat_iff]; simpa [Finset.filter_true_of_mem fun i _ ↦ hr i] using hkn

/-- Strict positivity of `topKthOrderStat` on strictly positive tuples. -/
theorem topKthOrderStat_pos_of_pos (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) : 0 < topKthOrderStat k hk1 hkn r := by
  rw [lt_topKthOrderStat_iff]; simpa [Finset.filter_true_of_mem fun i _ ↦ hr i] using hkn

/-- Borel measurability of `topKthOrderStat`. -/
@[fun_prop]
theorem measurable_topKthOrderStat (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Measurable (topKthOrderStat k hk1 hkn : (Fin n → ℝ) → ℝ) :=
  TauCeti.measurable_orderStatistic ⟨n - k, by omega⟩

/-- Almost-everywhere measurability of `topKthOrderStat` on random variables. -/
theorem aemeasurable_topKthOrderStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) {R : Fin n → Ω → ℝ} (hR : ∀ i, AEMeasurable (R i) P) :
    AEMeasurable (fun ω ↦ topKthOrderStat k hk1 hkn (fun i ↦ R i ω)) P :=
  (measurable_topKthOrderStat k hk1 hkn).comp_aemeasurable (AEMeasurable.of_eval hR)

end OrderStatistics

/-! ### 2. Empirical tail point measure on `(0, ∞]` -/

section EmpiricalRayMeasure

private lemma pos_and_ofReal_le_div_iff {c u t : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (0 < t ∧ ENNReal.ofReal u ≤ (realToIoiENNReal (t / c)).1) ↔ c * u ≤ t :=
  ⟨fun ⟨ht, hm⟩ ↦ by
    rw [realToIoiENNReal_of_pos (div_pos ht hc)] at hm
    exact (mul_comm c u).trans_le
      ((le_div_iff₀ hc).mp ((ENNReal.ofReal_le_ofReal_iff (div_pos ht hc).le).mp hm)),
   fun hct ↦ ⟨(mul_pos hc hu).trans_le hct, by
    rw [realToIoiENNReal_of_pos (div_pos ((mul_pos hc hu).trans_le hct) hc)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hc).mpr ((mul_comm u c).trans_le hct))⟩⟩

private lemma pos_and_ofReal_lt_div_iff {c u t : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (0 < t ∧ ENNReal.ofReal u < (realToIoiENNReal (t / c)).1) ↔ c * u < t :=
  ⟨fun ⟨ht, hm⟩ ↦ by
    rw [realToIoiENNReal_of_pos (div_pos ht hc)] at hm
    exact (mul_comm c u).trans_lt
      ((lt_div_iff₀ hc).mp ((ENNReal.ofReal_lt_ofReal_iff (div_pos ht hc)).mp hm)),
   fun hct ↦ ⟨(mul_pos hc hu).trans hct, by
    rw [realToIoiENNReal_of_pos (div_pos ((mul_pos hc hu).trans hct) hc)]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos ((mul_pos hc hu).trans hct) hc)).mpr
      ((lt_div_iff₀ hc).mpr ((mul_comm u c).trans_lt hct))⟩⟩

private lemma integrable_sq_finset_sum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure Ray)
    (h : ∀ i ∈ s, Integrable (fun y : Ray ↦ y.1.toReal ^ 2) (μ i)) :
    Integrable (fun y : Ray ↦ y.1.toReal ^ 2) (∑ i ∈ s, μ i) ∧
      ∫ y, y.1.toReal ^ 2 ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ y, y.1.toReal ^ 2 ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hi_int := h i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hi_int.add_measure hs_int, by rw [integral_add_measure hi_int hs_int, hs_eq]⟩

variable {n : ℕ} (k : ℕ)

/-- Empirical tail point measure $k^{-1} \sum_{i=1}^n \varepsilon_{r_i / c}$ on
`Set.Ioi (0 : ℝ≥0∞)`, placing Dirac masses only when `0 < r i` and `0 < c`. -/
def empiricalRayMeasure (c : ℝ) (r : Fin n → ℝ) :
    LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) :=
  ((k : ℝ≥0)⁻¹) • ∑ i : Fin n,
    if 0 < r i ∧ 0 < c then LocallyFiniteMeasure.dirac (realToIoiENNReal (r i / c)) else 0

/-- Definitional unfolding of `empiricalRayMeasure`. -/
theorem empiricalRayMeasure_def (c : ℝ) (r : Fin n → ℝ) :
    empiricalRayMeasure k c r =
      ((k : ℝ≥0)⁻¹) • ∑ i : Fin n,
        if 0 < r i ∧ 0 < c then
          LocallyFiniteMeasure.dirac (realToIoiENNReal (r i / c)) else 0 := by rfl

/-- When the scaling threshold `c ≤ 0`, `empiricalRayMeasure` vanishes identically. -/
@[simp]
theorem empiricalRayMeasure_of_nonpos_scale {c : ℝ} (hc : c ≤ 0) (r : Fin n → ℝ) :
    empiricalRayMeasure k c r = 0 := by
  rw [empiricalRayMeasure_def, Finset.sum_eq_zero fun i _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hc), smul_zero]

private lemma toMeasure_empiricalRayMeasure (c : ℝ) (r : Fin n → ℝ) :
    (empiricalRayMeasure k c r : Measure Ray) =
      (k : ℝ≥0)⁻¹ • ∑ i : Fin n,
        if 0 < r i ∧ 0 < c then Measure.dirac (realToIoiENNReal (r i / c)) else 0 := by
  rw [empiricalRayMeasure_def, LocallyFiniteMeasure.toMeasure_smul,
    LocallyFiniteMeasure.toMeasure_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma empiricalRayMeasure_real_of_pos {c : ℝ} (hc : 0 < c) (r : Fin n → ℝ) {S : Set Ray}
    (hS : MeasurableSet S) {p : ℝ → Prop} [DecidablePred p]
    (hp : ∀ t : ℝ, (0 < t ∧ realToIoiENNReal (t / c) ∈ S) ↔ p t) :
    (empiricalRayMeasure k c r : Measure Ray).real S =
      (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ p (r i)).card : ℝ) := by
  rw [Measure.real, toMeasure_empiricalRayMeasure, Measure.coe_nnreal_smul_apply,
    ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast]
  congr 1; rw [measure_finset_sum_apply, ENNReal.toReal_sum fun i _ ↦ by
      split_ifs; exacts [measure_ne_top _ S, by simp], Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p (r i)
  · obtain ⟨hr_pos, hmem⟩ := (hp (r i)).mpr hpi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_pos, hc⟩ h, Measure.dirac_apply' _ hS,
      indicator_of_mem hmem]; simp [hpi]
  · simp only [hpi, ↓reduceIte, Nat.cast_zero]; by_cases hr_pos : 0 < r i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_pos, hc⟩ h, Measure.dirac_apply' _ hS,
        indicator_of_notMem fun hm ↦ hpi ((hp (r i)).mp ⟨hr_pos, hm⟩)]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr_pos]; simp

/-- Closed upper-ray evaluation of `empiricalRayMeasure` for positive `c` and `u`. -/
theorem empiricalRayMeasure_real_Ici_of_pos {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (r : Fin n → ℝ) :
    (empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))).real
        {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal u ≤ x.1} =
      (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ c * u ≤ r i).card : ℝ) :=
  empiricalRayMeasure_real_of_pos k hc r
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
    fun _ ↦ pos_and_ofReal_le_div_iff hc hu

/-- Open upper-ray evaluation of `empiricalRayMeasure` for positive `c` and `u`. -/
theorem empiricalRayMeasure_real_Ioi_of_pos {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (r : Fin n → ℝ) :
    (empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))).real
        {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal u < x.1} =
      (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ c * u < r i).card : ℝ) :=
  empiricalRayMeasure_real_of_pos k hc r
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
    fun _ ↦ pos_and_ofReal_lt_div_iff hc hu

/-- Global integrability of `x ↦ x.1.toReal ^ 2` against `empiricalRayMeasure k c r`. -/
theorem integrable_sq_empiricalRayMeasure (c : ℝ) (r : Fin n → ℝ) :
    Integrable (fun x : Set.Ioi (0 : ℝ≥0∞) ↦ x.1.toReal ^ 2)
      (empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
  rw [toMeasure_empiricalRayMeasure]; refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  refine (integrable_sq_finset_sum_measure Finset.univ _ fun i _ ↦ ?_).1
  split_ifs; exacts [integrable_dirac (by simp), integrable_zero_measure]

private lemma setIntegral_sq_empiricalRayMeasure_of_mem_iff {c : ℝ} (hc : 0 < c) (r : Fin n → ℝ)
    {S : Set Ray} (hS : MeasurableSet S) {T : Set ℝ}
    (hST : ∀ t : ℝ, (0 < t ∧ realToIoiENNReal (t / c) ∈ S) ↔ t ∈ T) :
    ∫ x in S, x.1.toReal ^ 2 ∂(empiricalRayMeasure k c r : Measure Ray) =
      (k : ℝ)⁻¹ * ∑ i : Fin n, T.indicator (fun t : ℝ ↦ (t / c) ^ 2) (r i) := by
  classical
  have hmeas : Measurable (fun y : Ray ↦ y.1.toReal ^ 2) := by fun_prop
  rw [toMeasure_empiricalRayMeasure, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast]
  congr 1
  let ν : Fin n → Measure Ray := fun i ↦
    if 0 < r i ∧ 0 < c then Measure.dirac (realToIoiENNReal (r i / c)) else 0
  have hrest : (∑ i : Fin n, ν i).restrict S = ∑ i : Fin n, (ν i).restrict S := by
    ext A hA; rw [Measure.restrict_apply hA, measure_finset_sum_apply, measure_finset_sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (Measure.restrict_apply hA).symm
  change ∫ x in S, x.1.toReal ^ 2 ∂(∑ i : Fin n, ν i) = _; rw [hrest]
  rw [(integrable_sq_finset_sum_measure Finset.univ (fun i ↦ (ν i).restrict S) fun i _ ↦ by
    dsimp only [ν]; split_ifs
    · exact (integrable_dirac (by simp)).mono_measure Measure.restrict_le_self
    · rw [Measure.restrict_zero]; exact integrable_zero_measure).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [ν]
  by_cases hT : r i ∈ T
  · obtain ⟨hr_pos, hmem⟩ := (hST (r i)).mpr hT
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_pos, hc⟩ h,
      setIntegral_dirac' hmeas.stronglyMeasurable _ hS]
    simp [hmem, indicator_of_mem hT, toReal_val_realToIoiENNReal_of_pos (div_pos hr_pos hc)]
  · rw [indicator_of_notMem hT]; by_cases hr_pos : 0 < r i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_pos, hc⟩ h,
        setIntegral_dirac' hmeas.stronglyMeasurable _ hS,
        ite_eq_right_iff.mpr fun hm ↦ absurd ((hST (r i)).mp ⟨hr_pos, hm⟩) hT]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr_pos, Measure.restrict_zero,
        integral_zero_measure]

/-- Upper-ray second-moment integral of `empiricalRayMeasure` for positive `a` and `c`. -/
theorem setIntegral_sq_empiricalRayMeasure_Ici_of_pos {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (r : Fin n → ℝ) :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.1}, x.1.toReal ^ 2
        ∂(empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))) =
      (k : ℝ)⁻¹ * ∑ i : Fin n, (Set.Ici (c * a)).indicator (fun t : ℝ ↦ (t / c) ^ 2) (r i) :=
  setIntegral_sq_empiricalRayMeasure_of_mem_iff k hc r
    (isClosed_le continuous_const continuous_subtype_val).measurableSet
    fun _ ↦ pos_and_ofReal_le_div_iff hc ha

/-- Unit upper-ray second-moment integral of `empiricalRayMeasure` for nonnegative `c`. -/
theorem setIntegral_sq_empiricalRayMeasure_Ici_one_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (r : Fin n → ℝ) :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, x.1.toReal ^ 2
        ∂(empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))) =
      (k : ℝ)⁻¹ * ∑ i : Fin n, (Set.Ici c).indicator (fun t : ℝ ↦ (t / c) ^ 2) (r i) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [empiricalRayMeasure_of_nonpos_scale k le_rfl r]; simp
  · simpa only [ENNReal.ofReal_one, mul_one] using
      setIntegral_sq_empiricalRayMeasure_Ici_of_pos k hc_pos one_pos r

/-- Bounded-interval second-moment integral of `empiricalRayMeasure` on `[a, b]` (`0 < a ≤ b`). -/
theorem setIntegral_sq_empiricalRayMeasure_Icc_of_pos {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a ≤ b) (r : Fin n → ℝ) :
    ∫ x in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal b},
        x.1.toReal ^ 2 ∂(empiricalRayMeasure k c r : Measure (Set.Ioi (0 : ℝ≥0∞))) =
      (k : ℝ)⁻¹ * ∑ i : Fin n,
        (Set.Icc (c * a) (c * b)).indicator (fun t : ℝ ↦ (t / c) ^ 2) (r i) := by
  refine setIntegral_sq_empiricalRayMeasure_of_mem_iff k hc r
    ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)).measurableSet fun t ↦ ?_
  refine ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨(pos_and_ofReal_le_div_iff hc ha).mp ⟨ht, h1⟩, ?_⟩, fun hcab ↦ ?_⟩
  · rw [realToIoiENNReal_of_pos (div_pos ht hc)] at h2
    exact ((div_le_iff₀ hc).mp ((ENNReal.ofReal_le_ofReal_iff (ha.trans_le hab).le).mp h2)).trans_eq
      (mul_comm b c)
  · obtain ⟨ht, h1⟩ := (pos_and_ofReal_le_div_iff hc ha).mpr hcab.1
    refine ⟨ht, h1, ?_⟩; rw [realToIoiENNReal_of_pos (div_pos ht hc)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hc).mpr (hcab.2.trans_eq (mul_comm c b)))

end EmpiricalRayMeasure

/-! ### 3. Upper-tail quantile function and Karamata asymptotic scaling -/

section TailQuantile

/-- Upper-tail quantile function $b(t) := F^{\leftarrow}(1 - t^{-1})$ of `μ`. -/
def tailQuantile (μ : Measure ℝ) (t : ℝ) : ℝ := μ.quantile (1 - t⁻¹)

/-- Definitional unfolding of `tailQuantile`. -/
theorem tailQuantile_def (μ : Measure ℝ) (t : ℝ) :
    tailQuantile μ t = μ.quantile (1 - t⁻¹) := by rfl

/-- Evaluation of `tailQuantile`. -/
@[simp, grind =]
theorem tailQuantile_apply (μ : Measure ℝ) (t : ℝ) :
    tailQuantile μ t = μ.quantile (1 - t⁻¹) := by rfl

/-- Lower-tail comparison `tailQuantile μ t ≤ x ↔ survivalFun μ x ≤ t⁻¹` for `1 < t`. -/
theorem tailQuantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t)
    (x : ℝ) : tailQuantile μ t ≤ x ↔ survivalFun μ x ≤ t⁻¹ := by
  rw [tailQuantile_apply,
    μ.quantile_le_iff (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht))
      (sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans ht))),
    survivalFun_eq_measureReal_Ioi, μ.measureReal_Ioi_eq_one_sub_cdf x]
  constructor <;> intro h <;> linarith

/-- Strict lower-tail comparison `x < tailQuantile μ t ↔ t⁻¹ < survivalFun μ x` for `1 < t`. -/
theorem lt_tailQuantile_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t)
    (x : ℝ) : x < tailQuantile μ t ↔ t⁻¹ < survivalFun μ x := by
  rw [← not_le, tailQuantile_le_iff μ ht, not_le]

/-- Positivity of a regularly varying survival function everywhere on `ℝ`. -/
theorem survivalFun_pos_of_isRegularlyVarying {μ : Measure ℝ} {ρ : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun μ) ρ) (x : ℝ) : 0 < survivalFun μ x := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hRV.1
  exact (hT (max x T) (le_max_right x T)).trans_le (antitone_survivalFun μ (le_max_left x T))

/-- For `μ` with regularly varying survival function of index `-α`, `tailQuantile μ t → +∞`. -/
theorem tendsto_tailQuantile_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)) :
    Tendsto (tailQuantile μ) atTop atTop := by
  rw [tendsto_atTop]; intro M
  have hS : 0 < survivalFun μ (M + 1) := survivalFun_pos_of_isRegularlyVarying hRV (M + 1)
  filter_upwards [eventually_gt_atTop (max 1 (survivalFun μ (M + 1))⁻¹)] with t ht
  have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
  linarith [(lt_tailQuantile_iff μ ht1 (M + 1)).mpr
    ((inv_lt_comm₀ hS (zero_lt_one.trans ht1)).mp ((le_max_right _ _).trans_lt ht))]

/-- Continuity neighborhood around `1` for `(r * t) ^ (-α)`. -/
theorem exists_rpow_nhds_one {r α ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (r * (1 + η)) ^ (-α) ∈ Set.Ioo (r ^ (-α) - ε) (r ^ (-α) + ε) ∧
      (r * (1 - η)) ^ (-α) ∈ Set.Ioo (r ^ (-α) - ε) (r ^ (-α) + ε) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (r * t) ^ (-α)) 1 :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (mul_ne_zero hr.ne' one_ne_zero))).comp (continuous_const_mul r).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  rw [mul_one] at hball; let η : ℝ := min (δ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hlt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have h1 := hball (x := 1 + η) (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη])
  have h2 := hball (x := 1 - η) (by
    rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη])
  rw [Real.dist_eq, abs_lt] at h1 h2
  exact ⟨η, hη, (min_le_right _ _).trans_lt (by norm_num),
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Asymptotic tail normalization `t * survivalFun μ (tailQuantile μ t) → 1` as `t → +∞`. -/
theorem tendsto_mul_survivalFun_tailQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)) :
    Tendsto (fun t : ℝ ↦ t * survivalFun μ (tailQuantile μ t)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 4); have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  obtain ⟨η, hη, _, hhi_m, hlo_m⟩ := exists_rpow_nhds_one (r := 1) (α := α) one_pos hε'
  simp only [Real.one_rpow, one_mul] at hhi_m hlo_m
  have hb_top := tendsto_tailQuantile_atTop hRV
  filter_upwards [eventually_gt_atTop (1 : ℝ), hb_top.eventually (eventually_gt_atTop (0 : ℝ)),
    ((hRV.tendsto_div (by linarith : 0 < 1 + η)).comp hb_top).eventually (Ioi_mem_nhds hhi_m.1),
    ((hRV.tendsto_div (by linarith : 0 < 1 - η)).comp hb_top).eventually (Iio_mem_nhds hlo_m.2)]
    with t ht1 hb_pos hhi hlo
  have hS : 0 < survivalFun μ (tailQuantile μ t) :=
    survivalFun_pos_of_isRegularlyVarying hRV (tailQuantile μ t)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have h1 : t * survivalFun μ ((1 + η) * tailQuantile μ t) ≤ 1 := by
    simpa [mul_inv_cancel₀ ht0.ne'] using mul_le_mul_of_nonneg_left
      ((tailQuantile_le_iff μ ht1 ((1 + η) * tailQuantile μ t)).mp (by nlinarith)) ht0.le
  have h2 : 1 < t * survivalFun μ ((1 - η) * tailQuantile μ t) := by
    simpa [mul_inv_cancel₀ ht0.ne'] using mul_lt_mul_of_pos_left
      ((lt_tailQuantile_iff μ ht1 ((1 - η) * tailQuantile μ t)).mp (by nlinarith)) ht0
  have h_lo : (1 - ε') * (t * survivalFun μ (tailQuantile μ t)) < 1 := by
    have := (lt_div_iff₀ hS).mp hhi; nlinarith
  have h_hi : 1 < (1 + ε') * (t * survivalFun μ (tailQuantile μ t)) := by
    have := (div_lt_iff₀ hS).mp hlo; nlinarith
  have hx_nn : 0 ≤ t * survivalFun μ (tailQuantile μ t) :=
    mul_nonneg ht0.le (survivalFun_nonneg _ _)
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ 1 / 4 := min_le_right _ _
  have hx_lt : t * survivalFun μ (tailQuantile μ t) < 4 / 3 := by nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by nlinarith, by nlinarith⟩

/-- Under `1 ≤ k m ≤ n m` and `(k m : ℝ) / (n m : ℝ) → 0`, `(n m : ℝ) / (k m : ℝ) → +∞`. -/
theorem tendsto_div_atTop_of_tendsto_div_nhds_zero {n k : ℕ → ℕ}
    (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (n m : ℝ) / (k m : ℝ)) atTop atTop := by
  rw [tendsto_atTop]; intro B; let C : ℝ := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hev : ∀ᶠ m in atTop, (k m : ℝ) / (n m : ℝ) < C⁻¹ := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hkn_zero C⁻¹ (inv_pos.mpr hC)
  filter_upwards [hk1, hkn, hev] with m hkm1 hkmn hm
  have hk_pos : (0 : ℝ) < k m := by exact_mod_cast (zero_lt_one.trans_le hkm1)
  have hn_pos : (0 : ℝ) < n m := by exact_mod_cast (zero_lt_one.trans_le (hkm1.trans hkmn))
  have hinv := (lt_inv_comm₀ hC (div_pos hk_pos hn_pos)).mpr hm
  rw [inv_div] at hinv; exact (le_max_left B 1).trans hinv.le

/-- General ray tail scaling `u m * survivalFun μ (c m * r) → r ^ (-α)` for `r > 0`. -/
theorem tendsto_seq_mul_survivalFun_mul {μ : Measure ℝ} {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α))
    {u c : ℕ → ℝ} (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ u m * survivalFun μ (c m)) atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m ↦ u m * survivalFun μ (c m * r)) atTop (𝓝 (r ^ (-α))) := by
  have hprod := hc_norm.mul ((hRV.tendsto_div_mul_right hr).comp hc_top)
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m _
  have hS : survivalFun μ (c m) ≠ 0 := (survivalFun_pos_of_isRegularlyVarying hRV (c m)).ne'
  dsimp only [Function.comp_apply]; field_simp [hS]

/-- Weak-inequality ray tail scaling `u m * P.real {ω | c m * r ≤ R ω} → r ^ (-α)` for `r > 0`. -/
theorem tendsto_seq_mul_measureReal_Ici_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : AEMeasurable R P) {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R)) (-α))
    {u c : ℕ → ℝ} (hu_nn : ∀ᶠ m in atTop, 0 ≤ u m) (hc_top : Tendsto c atTop atTop)
    (hc_norm : Tendsto (fun m ↦ u m * survivalFun (P.map R) (c m)) atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun m ↦ u m * P.real {ω | c m * r ≤ R ω}) atTop (𝓝 (r ^ (-α))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, _, _, hlo_m⟩ := exists_rpow_nhds_one (r := r) (α := α) hr (half_pos hε)
  filter_upwards [hu_nn, hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    (tendsto_seq_mul_survivalFun_mul hRV hc_top hc_norm hr).eventually
      (Ioi_mem_nhds (by linarith : r ^ (-α) - ε < r ^ (-α))),
    (tendsto_seq_mul_survivalFun_mul hRV hc_top hc_norm
      (show 0 < r * (1 - η) by positivity)).eventually (Iio_mem_nhds hlo_m.2)]
    with m hum hc_pos hlo hhi
  have hm₁ : u m * survivalFun (P.map R) (c m * r) ≤ u m * P.real {ω | c m * r ≤ R ω} := by
    rw [survivalFun_map_eq hR]; exact mul_le_mul_of_nonneg_left
      (measureReal_mono (fun _ (hx : c m * r < R _) ↦ hx.le) (measure_ne_top P _)) hum
  have hm₂ : u m * P.real {ω | c m * r ≤ R ω} ≤
      u m * survivalFun (P.map R) (c m * (r * (1 - η))) := by
    rw [survivalFun_map_eq hR]; exact mul_le_mul_of_nonneg_left (measureReal_mono
      (fun _ (hx : c m * r ≤ R _) ↦ (mul_lt_mul_of_pos_left (by nlinarith) hc_pos).trans_le hx)
      (measure_ne_top P _)) hum
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end TailQuantile

/-! ### 4. Bounded repair and unbounded counterexample for Lemma `l:cont` and Lemma `l:cont-2` -/

section LemmaCont

/-- **Lemma `l:cont` (bounded compact interval repair, `ecc.tex:948-953`)**: for `0 < a ≤ b`,
vague convergence `γs → paretoRayLFMeasure α hα` implies
`∫_[a, b] r^2 dγ_n → ∫_[a, b] r^2 dν_α`. -/
theorem lemma_cont_bounded {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b)
    {γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    (hγ : Tendsto γs atTop (𝓝 (paretoRayLFMeasure α hα))) :
    Tendsto
      (fun n ↦ ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal b},
        r.1.toReal ^ 2 ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop
      (𝓝 (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal b},
        r.1.toReal ^ 2 ∂paretoRayMeasure α)) :=
  LocallyFiniteMeasure.tendsto_setIntegral_sq_Icc_paretoRay_of_vague hα hγ ha hab

/-- **Lemma `l:cont` (unbounded compact interval counterexample, `ecc.tex:948-953, 957, 1069`)**:
`[1, ∞]` is compact in `(0, ∞]`, yet vague `γs → ν_3` fails to preserve `∫_[1, ∞] r^2`. -/
theorem lemma_cont_unbounded_counterexample :
    IsCompact {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1} ∧
      ∃ γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)),
        Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) ∧
        (∀ n : ℕ, IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.1.toReal ^ 2)
          {x | (1 : ℝ≥0∞) ≤ x.1} (γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) ∧
        (∀ n : ℕ, ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, r.1.toReal ^ 2
          ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 4) ∧
        ¬ Tendsto (fun n ↦ ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, r.1.toReal ^ 2
            ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop
            (𝓝 (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, r.1.toReal ^ 2
              ∂(paretoRayLFMeasure 3 (by norm_num) : Measure (Set.Ioi (0 : ℝ≥0∞))))) :=
  ⟨isCompact_Ici_Ioi_ennreal (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ≥0∞)),
    LocallyFiniteMeasure.exists_tendsto_vague_paretoRay_not_tendsto_setIntegral_sq_Ici_one⟩

/-- **Lemma `l:cont` (unbounded blow-up variant)**: `∫_[1, ∞] r^2 dγ_n` can diverge to `+∞`. -/
theorem lemma_cont_unbounded_blowup :
    IsCompact {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1} ∧
      ∃ γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)),
        Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) ∧
        (∀ n : ℕ, IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.1.toReal ^ 2)
          {x | (1 : ℝ≥0∞) ≤ x.1} (γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) ∧
        (∀ n : ℕ, ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, r.1.toReal ^ 2
          ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 3 + ((n : ℝ) + 1)) ∧
        Tendsto (fun n ↦ ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.1}, r.1.toReal ^ 2
          ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop atTop :=
  ⟨isCompact_Ici_Ioi_ennreal (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ≥0∞)),
    LocallyFiniteMeasure.exists_tendsto_vague_paretoRay_tendsto_atTop_setIntegral_sq_Ici_one⟩

/-- **Lemma `l:cont-2` (`ecc.tex:1074-1076`)**: for `1 ≤ M`, `ν ↦ ∫_[1, M] r^2 dν` is
continuous at `paretoRayLFMeasure α hα`. -/
theorem lemma_cont2 {α M : ℝ} (hα : 0 < α) (hM : 1 ≤ M) :
    ContinuousAt
      (fun ν : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) ↦
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal 1 ≤ x.1 ∧ x.1 ≤ ENNReal.ofReal M},
          r.1.toReal ^ 2 ∂(ν : Measure (Set.Ioi (0 : ℝ≥0∞))))
      (paretoRayLFMeasure α hα) :=
  LocallyFiniteMeasure.continuousAt_setIntegral_sq_Icc_paretoRay hα zero_lt_one hM

end LemmaCont


/-- Tail quantile normalization `(n_m / k_m) * S(b(n_m / k_m)) → 1` and `b(n_m / k_m) → ∞`. -/
theorem tailQuantile_nk_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R₀ : Ω → ℝ} (hR₀ : AEMeasurable R₀ P) {α : ℝ}
    (hRV : Asymptotics.IsRegularlyVarying (survivalFun (P.map R₀)) (-α)) {n k : ℕ → ℕ}
    (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))) atTop atTop ∧
      Tendsto (fun m ↦ ((n m : ℝ) / (k m : ℝ)) *
        survivalFun (P.map R₀) (tailQuantile (P.map R₀) ((n m : ℝ) / (k m : ℝ))))
        atTop (𝓝 1) := by
  have : IsProbabilityMeasure (P.map R₀) :=
    (Measure.isProbabilityMeasure_map_iff hR₀).mpr inferInstance
  have hnk := tendsto_div_atTop_of_tendsto_div_nhds_zero hk1 hkn hkn_zero
  exact ⟨(tendsto_tailQuantile_atTop hRV).comp hnk,
    (tendsto_mul_survivalFun_tailQuantile hRV).comp hnk⟩

end Papers.arxiv_2405_17318

end
end
