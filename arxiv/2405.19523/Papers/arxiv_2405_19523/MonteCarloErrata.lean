module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v3), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.ErrataExamples
public import Papers.arxiv_2405_19523.ConvergenceInProb
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Conditional

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Monte-Carlo Cross-Validation Counterexamples for Theorem 2 (Erratum 3)

Constructs compiling counterexamples on genuine carriers (`PointConfig ℝ`, `poissonConfigMeasure`,
`infMcMeasure`, and `foldBernoulliMeasure`) witnessing Erratum 3 of Jansson and Cronie
(`arXiv:2405.19523v3`, Section 3 & Appendix A.1.1):
- `ae_tendsto_ncard_Ioc_sq_div_poissonConfigMeasure`: Borel–Cantelli asymptotic spatial density on
  `Ioc 0 (m ^ 2)` for homogeneous Poisson point processes on `ℝ`.
- `erratum_thm2_unbounded_infinite_counterexample`: `infMcMeasure` (`iCondIndepFun` `k`-fold
  Bernoulli(`1/√k`) thinnings of an a.s. infinite unit-rate Poisson process on `ℝ`) refuting
  Theorem 2 without global finiteness `hXfin`.
- `erratum_thm2_min_fold_not_tendstoInMeasure`: refuting the foldwise-minimum convergence claim
  in Appendix A.1.1 (`main.tex:2061-2068`) on `twoPtConfig = {0, 1}`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Theorem 2 unbounded infinite `X` & `min_j` counterexamples (Erratum 3) -/

section Theorem2Counterexamples

/-- By Chebyshev's inequality on `m^2`-intervals and Borel–Cantelli, `poissonConfigMeasure z
volume` on `ℝ` has asymptotic density `z` along `Ioc 0 (m ^ 2)` almost surely. -/
theorem ae_tendsto_ncard_Ioc_sq_div_poissonConfigMeasure (z : ℝ≥0) :
    ∀ᵐ ω ∂(poissonConfigMeasure z (volume : Measure ℝ)),
      Tendsto (fun m : ℕ ↦ ((ω.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)
        atTop (𝓝 (z : ℝ)) := by
  let P : Measure (PointConfig ℝ) := poissonConfigMeasure z (volume : Measure ℝ)
  have hunit (n : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      |((ω.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 - (z : ℝ)| <
        1 / (n + 1 : ℝ) := by
    let ε : ℝ := 1 / (n + 1 : ℝ); have hε : 0 < ε := by positivity
    let s (m : ℕ) : Set (PointConfig ℝ) :=
      {ω | ε ≤ |((ω.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 - (z : ℝ)|}
    let b (m : ℕ) : ℝ := if m = 0 then 1 else ((z : ℝ) / ε ^ 2) * ((m : ℝ) ^ 2)⁻¹
    have hb_sum : Summable b := (summable_nat_add_iff 1).mp <|
      (((summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
        ).mul_left ((z : ℝ) / ε ^ 2)).congr fun m ↦ by simp [b]
    have hs_le (m : ℕ) : P (s m) ≤ ENNReal.ofReal (b m) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa [b] using prob_le_one
      · have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        let A : Set ℝ := Ioc (0 : ℝ) ((m : ℝ) ^ 2)
        let Y (ω : PointConfig ℝ) : ℝ := ((ω.pts ∩ A).ncard : ℝ)
        have hlaw := hasLaw_ncard_poissonConfigMeasure z (Metric.isBounded_Ioc 0 _)
          measurableSet_Ioc (A := A)
        let r : ℝ≥0 := ((z • (volume : Measure ℝ)) A).toNNReal
        have hr : (r : ℝ) = (z : ℝ) * (m : ℝ) ^ 2 := by
          rw [← ENNReal.coe_toReal]; dsimp only [r, A]
          rw [smul_apply, ENNReal.smul_def, smul_eq_mul, Real.volume_Ioc, sub_zero,
            ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top),
            ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (sq_nonneg _)]
        have hMemLp : MemLp Y 2 P := hlaw.memLp_comp
          ((memLp_two_iff_integrable_sq measurable_from_top.aestronglyMeasurable).mpr <| by
            simpa only [Real.rpow_two] using
              integrable_natCast_rpow_poissonMeasure r (p := 2) zero_le_two)
        have hMean : P[Y] = (z : ℝ) * (m : ℝ) ^ 2 := by
          rw [integral_ncard_poissonConfigMeasure z (Metric.isBounded_Ioc 0 _) measurableSet_Ioc,
            measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sq_nonneg _)]
        have hVar : Var[Y; P] = (z : ℝ) * (m : ℝ) ^ 2 := by
          change Var[(Nat.cast : ℕ → ℝ) ∘ fun ω : PointConfig ℝ ↦ (ω.pts ∩ A).ncard; P] = _
          rw [← variance_map measurable_from_top.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
            variance_natCast_poissonMeasure, hr]
        have hset : s m = {ω | ε * (m : ℝ) ^ 2 ≤ |Y ω - P[Y]|} := by
          ext ω; simp only [s, mem_ofPred_eq, Y, A, hMean]
          rw [show ((ω.pts ∩ Ioc 0 ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 - (z : ℝ) =
              (((ω.pts ∩ Ioc 0 ((m : ℝ) ^ 2)).ncard : ℝ) - (z : ℝ) * (m : ℝ) ^ 2) / (m : ℝ) ^ 2
              by field_simp, abs_div, abs_of_pos hm2, le_div_iff₀ hm2]
        have hcheb := meas_ge_le_variance_div_sq hMemLp (mul_pos hε hm2)
        rw [← hset, hVar] at hcheb
        exact hcheb.trans_eq (by simp only [b, hm0, ↓reduceIte]; congr 1; field_simp)
    exact (ae_eventually_notMem (ne_top_of_le_ne_top hb_sum.tsum_ofReal_lt_top.ne
      (tsum_le_tsum hs_le))).mono fun ω hω ↦ hω.mono fun m hm ↦ by
        simpa only [s, mem_ofPred_eq, not_le] using hm
  filter_upwards [ae_all_iff.mpr hunit] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hω n)
  exact ⟨N, fun m hm ↦ by simpa only [Real.dist_eq, one_div] using (hN m hm).trans hn⟩

private def rateEvent (z : ℝ) : Set (PointConfig ℝ) :=
  ⋂ n : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m),
    {y : PointConfig ℝ |
      |((y.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 - z| < 1 / (n + 1 : ℝ)}

private lemma measurableSet_rateEvent (z : ℝ) : MeasurableSet (rateEvent z) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (continuous_abs.measurable.comp
      (((measurable_from_top.comp (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ioc 0 _)
        measurableSet_Ioc)).div_const _).sub measurable_const)) measurable_const

private lemma mem_rateEvent_iff {z : ℝ} {x : PointConfig ℝ} :
    x ∈ rateEvent z ↔
      Tendsto (fun m : ℕ ↦ ((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)
        atTop (𝓝 z) := by
  simp only [rateEvent, mem_iInter, mem_iUnion, mem_ofPred_eq]; rw [Metric.tendsto_atTop]
  exact ⟨fun h ε hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε; let ⟨N, hN⟩ := h n
    ⟨N, fun m hm ↦ (hN m hm).trans hn⟩, fun h n ↦ h (1 / (n + 1 : ℝ)) (by positivity)⟩

private lemma ae_rateEvent_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → PointConfig ℝ} (hX : Measurable X) (z : ℝ≥0)
    (hlaw : HasLaw X (poissonConfigMeasure z (volume : Measure ℝ)) P) :
    ∀ᵐ ω ∂P, X ω ∈ rateEvent z := by
  rw [ae_iff, show {ω | X ω ∉ rateEvent z} = X ⁻¹' (rateEvent z)ᶜ from rfl,
    ← Measure.map_apply hX (measurableSet_rateEvent z).compl, hlaw.map_eq]
  change (poissonConfigMeasure z (volume : Measure ℝ)) {x | x ∉ rateEvent z} = 0; rw [← ae_iff]
  exact (ae_tendsto_ncard_Ioc_sq_div_poissonConfigMeasure z).mono fun _ ↦ mem_rateEvent_iff.mpr

/-- Bounded measurable test function equal to `1` when the empirical density of `x` along
`Ioc 0 (m ^ 2)` converges to `1` and `0` otherwise. -/
def infRateIndicator (_u : ℝ) (x : PointConfig ℝ) : ℝ := by
  classical
  exact if Tendsto (fun m : ℕ ↦ ((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)
    atTop (𝓝 1) then 1 else 0

/-- Defining equation for `infRateIndicator`. -/
theorem infRateIndicator_def (u : ℝ) (x : PointConfig ℝ) :
    infRateIndicator u x = by
      classical
      exact if Tendsto (fun m : ℕ ↦ ((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)
        atTop (𝓝 1) then 1 else 0 := (rfl)

private lemma infRateIndicator_eq_indicator (u : ℝ) (x : PointConfig ℝ) :
    infRateIndicator u x = (rateEvent 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical rw [infRateIndicator_def]; split_ifs with h
  · exact (indicator_of_mem (mem_rateEvent_iff.mpr h) (fun _ ↦ (1 : ℝ))).symm
  · exact (indicator_of_notMem (mt mem_rateEvent_iff.mp h) (fun _ ↦ (1 : ℝ))).symm

private lemma infRateIndicator_erasePt (u v : ℝ) (x : PointConfig ℝ) :
    infRateIndicator u (x.erasePt v) = infRateIndicator u x := by
  have hiff : x.erasePt v ∈ rateEvent 1 ↔ x ∈ rateEvent 1 := by
    rw [mem_rateEvent_iff, mem_rateEvent_iff]
    let f (y : PointConfig ℝ) (m : ℕ) : ℝ :=
      ((y.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2
    have hdiff : Tendsto (fun m : ℕ ↦ f (x.erasePt v) m - f x m) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) ?_ (by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_ge_atTop 1] with m _
      have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hfin := x.finite_inter (Metric.isBounded_Ioc 0 ((m : ℝ) ^ 2))
      have hsub : (x.erasePt v).pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2) =
          (x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)) \ {v} := by
        ext w; simp [PointConfig.pts_erasePt]; tauto
      have hle1 : (((x.erasePt v).pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) ≤
          ((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) := by
        exact_mod_cast hsub ▸ Set.ncard_le_ncard sdiff_subset hfin
      have hge1 : ((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) - 1 ≤
          (((x.erasePt v).pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) := by
        rw [hsub]; by_cases hv : v ∈ x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)
        · rw [Set.ncard_sdiff_singleton_of_mem hv,
            Nat.cast_sub (Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨v, hv⟩)), Nat.cast_one]
        · rw [sdiff_singleton_eq_self hv]; linarith
      rw [Real.norm_eq_abs]; dsimp only [f]; rw [← sub_div, abs_div, abs_of_pos hm2]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm2.le
    exact ⟨fun h ↦ by simpa [f] using h.sub hdiff, fun h ↦ by simpa [f] using h.add hdiff⟩
  simp only [infRateIndicator_eq_indicator]
  by_cases hx : x ∈ rateEvent 1
  · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]

/-- Spatial cell-and-rank coordinate `(⌊u⌋, #(x.pts ∩ [⌊u⌋, u)))` on `ℝ`, injective on `x.pts` for
every locally finite configuration `x : PointConfig ℝ` (even when `x.pts` is infinite). -/
def intCellRank (x : PointConfig ℝ) (u : ℝ) : ℤ × ℕ :=
  (⌊u⌋, (x.pts ∩ Ico (⌊u⌋ : ℝ) u).ncard)

/-- Defining equation for `intCellRank`. -/
theorem intCellRank_def (x : PointConfig ℝ) (u : ℝ) :
    intCellRank x u = (⌊u⌋, (x.pts ∩ Ico (⌊u⌋ : ℝ) u).ncard) := (rfl)

private lemma intCellRank_injOn (x : PointConfig ℝ) : Set.InjOn (intCellRank x) x.pts := by
  intro u hu v hv heq
  obtain ⟨hfl, hnc⟩ := Prod.mk.inj heq
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exfalso
    have hlt : (x.pts ∩ Ico (⌊u⌋ : ℝ) u).ncard < (x.pts ∩ Ico (⌊v⌋ : ℝ) v).ncard := by
      rw [← hfl]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right x.pts (Ico_subset_Ico_right huv.le),
        fun hsub ↦ lt_irrefl u (hsub ⟨hu, Int.floor_le u, huv⟩).2.2⟩
        (x.finite_inter (Metric.isBounded_Ico _ v))
    exact hlt.ne hnc
  · rfl
  · exfalso
    have hlt : (x.pts ∩ Ico (⌊v⌋ : ℝ) v).ncard < (x.pts ∩ Ico (⌊u⌋ : ℝ) u).ncard := by
      rw [hfl]
      exact Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right x.pts (Ico_subset_Ico_right hvu.le),
        fun hsub ↦ lt_irrefl v (hsub ⟨hv, Int.floor_le v, hvu⟩).2.2⟩
        (x.finite_inter (Metric.isBounded_Ico _ u))
    exact hlt.ne hnc.symm

/-- Independent `Fin k → (ℤ × ℕ) → Bool` `Bernoulli(mcRetentionProb k)` mark law at round `k`. -/
def infMarkLaw (k : ℕ) : Measure (Fin k → (ℤ × ℕ) → Bool) :=
  Measure.infinitePi fun _ : Fin k ↦ Measure.infinitePi fun _ : ℤ × ℕ ↦
    bernoulliMeasure true false (mcRetentionProb k)

private instance instIsProbabilityMeasureInfMarkLaw (k : ℕ) :
    IsProbabilityMeasure (infMarkLaw k) := by
  rw [infMarkLaw]; infer_instance

/-- Joint probability law on `PointConfig ℝ × ((k : ℕ) → Fin k → (ℤ × ℕ) → Bool)` coupling the
infinite unit-rate Poisson process on `ℝ` with conditionally i.i.d. `Bernoulli(mcRetentionProb k)`
marks across all `k` and folds `i : Fin k`. -/
def infMcMeasure : Measure (PointConfig ℝ × ((k : ℕ) → Fin k → (ℤ × ℕ) → Bool)) :=
  (poissonConfigMeasure 1 (volume : Measure ℝ)).prod (Measure.infinitePi infMarkLaw)

/-- Defining equation for `infMcMeasure`. -/
theorem infMcMeasure_def :
    infMcMeasure =
      (poissonConfigMeasure 1 (volume : Measure ℝ)).prod (Measure.infinitePi infMarkLaw) := (rfl)

/-- `infMcMeasure` is a probability measure. -/
instance instIsProbabilityMeasureInfMcMeasure : IsProbabilityMeasure infMcMeasure := by
  rw [infMcMeasure_def]; infer_instance

/-- Full point process `ω.1` on `ℝ` under `infMcMeasure`. -/
def infMcFull (ω : PointConfig ℝ × ((k : ℕ) → Fin k → (ℤ × ℕ) → Bool)) : PointConfig ℝ := ω.1

/-- Validation fold `i : Fin k` at round count `k` retaining points `u ∈ ω.1` with mark `true` at
`intCellRank ω.1 u`. -/
def infMcVal (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → (ℤ × ℕ) → Bool)) : PointConfig ℝ :=
  ω.1.window {u | ω.2 k i (intCellRank ω.1 u) = true}

/-- Training fold `ω.1 \ infMcVal k i ω` paired with `infMcVal k i ω`. -/
def infMcTrain (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → (ℤ × ℕ) → Bool)) : PointConfig ℝ :=
  ω.1.eraseSet (infMcVal k i ω).pts

private lemma measurable_ncard_inter_pred_real {X : Type*} [MeasurableSpace X]
    {D : Set ℝ} (hDb : IsBounded D) (hDm : MeasurableSet D) {E : Set (X × ℝ)}
    (hEm : MeasurableSet E) :
    Measurable fun q : X × PointConfig ℝ ↦ ((q.2.pts ∩ D) ∩ {u | (q.1, u) ∈ E}).ncard := by
  rw [show (fun q : X × PointConfig ℝ ↦ ((q.2.pts ∩ D) ∩ {u | (q.1, u) ∈ E}).ncard) =
      fun q ↦ ⌊(∑' y : ↑(q.2.pts ∩ D), E.indicator (1 : X × ℝ → ℝ≥0∞) (q.1, y.1)).toNNReal⌋₊
      from by
    ext ⟨a, x⟩; classical
    have _ : Fintype ↑(x.pts ∩ D) := (x.finite_inter hDb).fintype
    let fs : Finset ↑(x.pts ∩ D) := Finset.univ.filter fun y ↦ (a, y.1) ∈ E
    have hset : (x.pts ∩ D) ∩ {u | (a, u) ∈ E} = Subtype.val '' (fs : Set ↑(x.pts ∩ D)) := by
      ext u; simp only [fs, mem_inter_iff, mem_ofPred_eq, mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨hu, hp⟩ ↦ ⟨u, hu, hp, rfl⟩, fun ⟨v, hv, hp, hvu⟩ ↦ hvu ▸ ⟨hv, hp⟩⟩
    have hsum : (∑ y : ↑(x.pts ∩ D), E.indicator (1 : X × ℝ → ℝ≥0∞) (a, y.1)) =
        ((∑ y : ↑(x.pts ∩ D), if (a, y.1) ∈ E then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
      push_cast; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (a, y.1) ∈ E <;> simp [hy]
    rw [tsum_fintype, hset, Subtype.val_injective.injOn.ncard_image, Set.ncard_coe_finset,
      Finset.card_filter, hsum, ENNReal.toNNReal_natCast, Nat.floor_natCast]]
  exact (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (measurable_tsum_window_prod hDb hDm (measurable_one.indicator hEm))

private lemma measurable_infMcVal (k : ℕ) (i : Fin k) : Measurable (infMcVal k i) := by
  let M_space := PointConfig ℝ × ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool)
  have hcell_rank (z : ℤ) : Measurable fun p : PointConfig ℝ × ℝ ↦
      (p.1.pts ∩ (Ico (z : ℝ) (z + 1) ∩ Iio p.2)).ncard := by
    rw [show (fun p : PointConfig ℝ × ℝ ↦ (p.1.pts ∩ (Ico (z : ℝ) (z + 1) ∩ Iio p.2)).ncard) =
        (fun q : ℝ × PointConfig ℝ ↦
          ((q.2.pts ∩ Ico (z : ℝ) (z + 1)) ∩ {y | (q.1, y) ∈ {q : ℝ × ℝ | q.2 < q.1}}).ncard) ∘
          Prod.swap from by
      ext ⟨x, u⟩; exact congrArg Set.ncard (Set.ext fun w ↦ by simp [mem_inter_iff, and_assoc])]
    exact (measurable_ncard_inter_pred_real (Metric.isBounded_Ico _ _) measurableSet_Ico
      (measurableSet_lt measurable_snd measurable_fst)).comp measurable_swap
  have hmark_eval (z : ℤ) : Measurable fun q : ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) × ℕ ↦
      q.1 k i (z, q.2) := fun s _ ↦ by
    rw [show (fun q : ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) × ℕ ↦ q.1 k i (z, q.2)) ⁻¹' s =
        ⋃ n : ℕ, {q | q.2 = n} ∩ {q | q.1 k i (z, n) ∈ s} from by ext ⟨m, r⟩; simp]
    refine MeasurableSet.iUnion fun n ↦ (measurable_snd (measurableSet_singleton n)).inter ?_
    have hmn : Measurable fun q : ((m : ℕ) → Fin m → (ℤ × ℕ) → Bool) × ℕ ↦ q.1 k i (z, n) :=
      (measurable_pi_apply (z, n)).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply k).comp measurable_fst))
    exact hmn s.toFinite.measurableSet
  have hPz (z : ℤ) : MeasurableSet {q : M_space × ℝ |
      q.1.2 k i (z, (q.1.1.pts ∩ (Ico (z : ℝ) (z + 1) ∩ Iio q.2)).ncard) = true} :=
    ((hmark_eval z).comp ((measurable_snd.comp measurable_fst).prodMk
      ((hcell_rank z).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      (measurableSet_singleton true)
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  obtain ⟨R, hR⟩ := hΛb.subset_closedBall 0
  let Z : Finset ℤ := Finset.Icc ⌊-R⌋ (⌈R⌉ + 1)
  have hcover {u : ℝ} (hu : u ∈ Λ) : ⌊u⌋ ∈ Z := by
    have hbu := hR hu; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hbu
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono hbu.1,
      (Int.floor_le_ceil u).trans ((Int.ceil_mono hbu.2).trans (by omega))⟩
  have hnc_eq (ω : M_space) : ((infMcVal k i ω).pts ∩ Λ).ncard =
      ∑ z ∈ Z, ((ω.1.pts ∩ (Λ ∩ Ico (z : ℝ) (z + 1))) ∩
        {u | ω.2 k i (z, (ω.1.pts ∩ (Ico (z : ℝ) (z + 1) ∩ Iio u)).ncard) = true}).ncard := by
    let S_z (z : ℤ) : Set ℝ := (ω.1.pts ∩ (Λ ∩ Ico (z : ℝ) (z + 1))) ∩
      {u | ω.2 k i (z, (ω.1.pts ∩ (Ico (z : ℝ) (z + 1) ∩ Iio u)).ncard) = true}
    have hfin (z : ℤ) : (S_z z).Finite :=
      (ω.1.finite_inter (hΛb.subset inter_subset_left)).subset inter_subset_left
    have hdisj : (Z : Set ℤ).PairwiseDisjoint S_z := fun z₁ _ z₂ _ hne ↦
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ hne <| Int.floor_eq_iff.mpr hu1.1.2.2 |>.symm.trans
        (Int.floor_eq_iff.mpr hu2.1.2.2)
    have hunion : ((infMcVal k i ω).pts ∩ Λ) = ⋃ z ∈ Z, S_z z := by
      ext u; simp only [infMcVal, PointConfig.pts_window, intCellRank_def, mem_inter_iff,
        mem_ofPred_eq, mem_iUnion, S_z]
      refine ⟨fun ⟨⟨hux, hm⟩, huΛ⟩ ↦ ⟨⌊u⌋, hcover huΛ, ⟨hux, huΛ, Int.floor_le u,
        Int.lt_floor_add_one u⟩, ?_⟩, fun ⟨z, _, ⟨hux, huΛ, hzu⟩, hm⟩ ↦ ⟨⟨hux, ?_⟩, huΛ⟩⟩
      · convert hm using 3; refine congrArg Set.ncard (Set.ext fun w ↦ ?_)
        simp only [mem_inter_iff, mem_Ico, mem_Iio]
        exact ⟨fun ⟨hw, ⟨hz, _⟩, hwu⟩ ↦ ⟨hw, hz, hwu⟩,
          fun ⟨hw, hz, hwu⟩ ↦ ⟨hw, ⟨hz, hwu.trans (Int.lt_floor_add_one u)⟩, hwu⟩⟩
      · rw [Int.floor_eq_iff.mpr hzu]; convert hm using 3
        refine congrArg Set.ncard (Set.ext fun w ↦ ?_); simp only [mem_inter_iff, mem_Ico, mem_Iio]
        exact ⟨fun ⟨hw, hz, hwu⟩ ↦ ⟨hw, ⟨hz, hwu.trans hzu.2⟩, hwu⟩,
          fun ⟨hw, ⟨hz, _⟩, hwu⟩ ↦ ⟨hw, hz, hwu⟩⟩
    classical
    rw [hunion, show (⋃ z ∈ Z, S_z z) = ↑(Z.biUnion fun z ↦ (hfin z).toFinset) by ext u; simp,
      Set.ncard_coe_finset, Finset.card_biUnion fun z₁ hz₁ z₂ hz₂ hne ↦
        Finset.disjoint_left.mpr fun u hu1 hu2 ↦ Set.disjoint_left.mp (hdisj hz₁ hz₂ hne)
          ((hfin z₁).mem_toFinset.mp hu1) ((hfin z₂).mem_toFinset.mp hu2)]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [funext hnc_eq]; exact Finset.measurable_sum Z fun z _ ↦
    (measurable_ncard_inter_pred_real (hΛb.subset inter_subset_left) (hΛm.inter measurableSet_Ico)
      (hPz z)).comp (measurable_id.prodMk measurable_fst)

/-- Measurability of `infMcFull`. -/
theorem measurable_infMcFull : Measurable infMcFull := measurable_fst

private lemma measurable_infMcTrain (k : ℕ) (i : Fin k) : Measurable (infMcTrain k i) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  rw [show (fun ω ↦ ((infMcTrain k i ω).pts ∩ Λ).ncard) =
      fun ω ↦ (ω.1.pts ∩ Λ).ncard - ((infMcVal k i ω).pts ∩ Λ).ncard from funext fun ω ↦ by
    rw [show (infMcTrain k i ω).pts ∩ Λ = (ω.1.pts ∩ Λ) \ ((infMcVal k i ω).pts ∩ Λ) from by
      ext u; simp only [infMcTrain, PointConfig.pts_eraseSet, mem_inter_iff, Set.mem_sdiff]; tauto]
    exact Set.ncard_sdiff' (inter_subset_inter_left Λ (by
      rw [infMcVal, PointConfig.pts_window]; exact inter_subset_left)) (ω.1.finite_inter hΛb)]
  exact ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_fst).sub
    ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp (measurable_infMcVal k i))

private lemma iCondIndepFun_infMcFolds (k : ℕ) :
    iCondIndepFun (trainSigma infMcFull) (trainSigma_le measurable_infMcFull)
      (fun i : Fin k ↦ fun ω ↦ (infMcTrain k i ω, infMcVal k i ω)) infMcMeasure := by
  let Ω := PointConfig ℝ × ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool)
  let M_all := Measure.infinitePi infMarkLaw
  let f (i : Fin k) (ω : Ω) : PointConfig ℝ × PointConfig ℝ := (infMcTrain k i ω, infMcVal k i ω)
  have hf (i : Fin k) : Measurable (f i) :=
    (measurable_infMcTrain k i).prodMk (measurable_infMcVal k i)
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ f hf]; intro S sets hsets
  let g_x (x : PointConfig ℝ) (i : Fin k) (c : (ℤ × ℕ) → Bool) : PointConfig ℝ × PointConfig ℝ :=
    let v := x.window {u | c (intCellRank x u) = true}; (x.eraseSet v.pts, v)
  have hg_eq (x : PointConfig ℝ) (i : Fin k) (m : (n : ℕ) → Fin n → (ℤ × ℕ) → Bool) :
      f i (x, m) = g_x x i (m k i) := rfl
  have hg_meas (x : PointConfig ℝ) (i : Fin k) : Measurable (g_x x i) := by
    let emb : ((ℤ × ℕ) → Bool) → ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) :=
      fun c n j p ↦ if n = k ∧ j.1 = i.1 then c p else false
    have hemb : Measurable emb := Measurable.of_eval fun n ↦ Measurable.of_eval fun j ↦
      Measurable.of_eval fun p ↦ by
        by_cases h : n = k ∧ j.1 = i.1
        · rw [show (fun c : (ℤ × ℕ) → Bool ↦ emb c n j p) = fun c ↦ c p from funext fun c ↦
            by simp [emb, h]]; exact measurable_pi_apply p
        · rw [show (fun c : (ℤ × ℕ) → Bool ↦ emb c n j p) = fun _ ↦ false from funext fun c ↦
            by simp [emb, h]]; exact measurable_const
    have hg_emb : g_x x i = fun c ↦ f i (x, emb c) := funext fun c ↦ by simp [hg_eq, emb]
    rw [hg_emb]; exact (hf i).comp (measurable_const.prodMk hemb)
  have hcond_prod {H : Ω → ℝ} (hHm : Measurable H) (hHb : ∀ ω, |H ω| ≤ 1) :
      infMcMeasure[H | trainSigma infMcFull] =ᵐ[infMcMeasure]
        fun ω ↦ ∫ m, H (ω.1, m) ∂M_all := by
    let F₀ : PointConfig ℝ → ℝ := fun x ↦ ∫ m, H (x, m) ∂M_all
    have hF₀_sm : StronglyMeasurable F₀ := hHm.stronglyMeasurable.integral_prod_right'
    have hH_int : Integrable H infMcMeasure := Integrable.of_bound hHm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hHb ω)
    have hF₀_int : Integrable (fun ω : Ω ↦ F₀ ω.1) infMcMeasure := Integrable.of_bound
      (hF₀_sm.measurable.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun m ↦ hHb (ω.1, m))).trans_eq
            (by simp [integral_const])))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (trainSigma_le measurable_infMcFull) hH_int
      (fun _ _ _ ↦ hF₀_int.integrableOn) (fun s hs _ ↦ ?_)
      (stronglyMeasurable_trainSigma_comp infMcFull hF₀_sm.measurable).aestronglyMeasurable).symm
    rw [trainSigma_def] at hs; rcases hs with ⟨s₀, hs₀, rfl⟩
    have hpre : (infMcFull ⁻¹' s₀ : Set Ω) = s₀ ×ˢ Set.univ :=
      Set.ext fun ⟨_, _⟩ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [hpre, infMcMeasure_def,
      MeasureTheory.setIntegral_prod _ (infMcMeasure_def ▸ hF₀_int.integrableOn),
      MeasureTheory.setIntegral_prod _ (infMcMeasure_def ▸ hH_int.integrableOn)]
    refine setIntegral_congr_fun hs₀ fun x _ ↦ ?_
    simp only [Measure.restrict_univ, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
  have hE_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf i (hsets i hi)
  have h1 := hcond_prod (H := (⋂ i ∈ S, f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)))
    (measurable_const.indicator hE_inter) fun ω ↦ by
      by_cases h : ω ∈ ⋂ i ∈ S, f i ⁻¹' sets i <;> simp [h]
  have h2_each (i : Fin k) (hi : i ∈ S) :
      infMcMeasure⟦f i ⁻¹' sets i | trainSigma infMcFull⟧ =ᵐ[infMcMeasure]
        fun ω ↦ ∫ m, (f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (ω.1, m) ∂M_all :=
    hcond_prod (H := (f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)))
      (measurable_const.indicator (hf i (hsets i hi))) fun ω ↦ by
        by_cases h : ω ∈ f i ⁻¹' sets i <;> simp [h]
  have h2_prod : (∏ i ∈ S, infMcMeasure⟦f i ⁻¹' sets i | trainSigma infMcFull⟧) =ᵐ[infMcMeasure]
      fun ω ↦ ∏ i ∈ S, ∫ m, (f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (ω.1, m) ∂M_all := by
    filter_upwards [(eventually_all_finset S).mpr fun i hi ↦ h2_each i hi] with ω hω
    rw [Finset.prod_apply]; exact Finset.prod_congr rfl fun i hi ↦ hω i hi
  refine h1.trans (Eventually.mp h2_prod (Eventually.of_forall fun ω hprod ↦ ?_))
  rw [hprod]; dsimp only
  let x := ω.1
  let B (i : Fin k) : Set ((ℤ × ℕ) → Bool) := if i ∈ S then g_x x i ⁻¹' sets i else Set.univ
  have hBm (i : Fin k) (hi : i ∈ S) : MeasurableSet (B i) := by
    simp only [B, hi, ↓reduceIte]; exact hg_meas x i (hsets i hi)
  have hlhs_eq : (∫ m, (⋂ i ∈ S, f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (x, m) ∂M_all) =
      (infMarkLaw k).real (Set.pi (↑S) B) := by
    let E_l : Set ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) := {m | (x, m) ∈ ⋂ i ∈ S, f i ⁻¹' sets i}
    have hset : E_l = (fun m : (n : ℕ) → Fin n → (ℤ × ℕ) → Bool ↦ m k) ⁻¹' Set.pi (↑S) B := by
      ext m; simp only [E_l, mem_ofPred_eq, mem_iInter, mem_preimage, Set.mem_pi, Finset.mem_coe, B]
      exact forall₂_congr fun i hi ↦ by simp [hg_eq x i m, hi]
    have hind_l : (fun m ↦ (⋂ i ∈ S, f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (x, m)) =
        E_l.indicator (fun _ ↦ (1 : ℝ)) := funext fun m ↦ by
      by_cases hm : (x, m) ∈ ⋂ i ∈ S, f i ⁻¹' sets i
      · exact (Set.indicator_of_mem hm _).trans
          (Set.indicator_of_mem (s := E_l) hm (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem hm _).trans
          (Set.indicator_of_notMem (s := E_l) hm (fun _ ↦ (1 : ℝ))).symm
    rw [hind_l, hset, integral_indicator ((measurable_pi_apply k)
        (MeasurableSet.pi S.countable_toSet hBm)), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ← Measure.map_apply (measurable_pi_apply k)
        (MeasurableSet.pi S.countable_toSet hBm), Measure.infinitePi_map_eval infMarkLaw k,
      measureReal_def]
  have hrhs_eq (i : Fin k) (hi : i ∈ S) :
      (∫ m, (f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (x, m) ∂M_all) =
        ((Measure.infinitePi fun _ : ℤ × ℕ ↦ bernoulliMeasure true false (mcRetentionProb k))).real
          (B i) := by
    let E_r : Set ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) := {m | (x, m) ∈ f i ⁻¹' sets i}
    let proj_i : ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) → ((ℤ × ℕ) → Bool) :=
      (fun b : Fin k → (ℤ × ℕ) → Bool ↦ b i) ∘ (fun m : (n : ℕ) → Fin n → (ℤ × ℕ) → Bool ↦ m k)
    have hproj_m : Measurable proj_i :=
      (measurable_pi_apply i).comp (measurable_pi_apply (a := k))
    have hset : E_r = proj_i ⁻¹' B i := by ext m; simp [E_r, proj_i, B, hi, hg_eq x i m]
    have hind_r : (fun m ↦ (f i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (x, m)) =
        E_r.indicator (fun _ ↦ (1 : ℝ)) := funext fun m ↦ by
      by_cases hm : (x, m) ∈ f i ⁻¹' sets i
      · exact (Set.indicator_of_mem hm _).trans
          (Set.indicator_of_mem (s := E_r) hm (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem hm _).trans
          (Set.indicator_of_notMem (s := E_r) hm (fun _ ↦ (1 : ℝ))).symm
    rw [hind_r, hset, integral_indicator (hproj_m (hBm i hi)), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, ← Measure.map_apply hproj_m (hBm i hi),
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (a := k)),
      Measure.infinitePi_map_eval infMarkLaw k]
    dsimp only [infMarkLaw]; rw [Measure.infinitePi_map_eval _ i, measureReal_def]
  rw [hlhs_eq, Finset.prod_congr rfl hrhs_eq]; dsimp only [infMarkLaw]
  rw [measureReal_def, Measure.infinitePi_pi _ hBm, ENNReal.toReal_prod]; rfl

private lemma ae_infMcTrain_not_mem_rateEvent {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    ∀ᵐ ω ∂infMcMeasure, infMcTrain k i ω ∉ rateEvent 1 := by
  let M_all := Measure.infinitePi infMarkLaw
  let E : Set (PointConfig ℝ × ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool)) :=
    {ω | infMcTrain k i ω ∉ rateEvent 1}
  have hEm : MeasurableSet E := (measurable_infMcTrain k i (measurableSet_rateEvent 1)).compl
  rw [infMcMeasure_def]; refine (Measure.ae_prod_mem_iff_ae_ae_mem hEm).mpr ?_
  filter_upwards [ae_tendsto_ncard_Ioc_sq_div_poissonConfigMeasure 1] with x hx_rate
  have h_slice : ∀ᵐ c ∂(Measure.infinitePi fun _ : ℤ × ℕ ↦
      bernoulliMeasure true false (mcRetentionProb k)),
      Tendsto (fun m : ℕ ↦
        (((x.window {u | c (intCellRank x u) = false}).pts ∩
          Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)
        atTop (𝓝 (1 - (mcRetentionProb k : ℝ))) := by
    let μ_c := Measure.infinitePi fun _ : ℤ × ℕ ↦ bernoulliMeasure true false (mcRetentionProb k)
    let q : ℝ := 1 - (mcRetentionProb k : ℝ)
    have hunit (n : ℕ) : ∀ᵐ c ∂μ_c, ∀ᶠ m : ℕ in atTop,
        |(((x.window {u | c (intCellRank x u) = false}).pts ∩
            Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 -
          q * (((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)| <
          1 / (n + 1 : ℝ) := by
      let ε : ℝ := 1 / (n + 1 : ℝ); have hε : 0 < ε := by positivity
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hx_rate) 1 zero_lt_one
      let b (m : ℕ) : ℝ := if m < max M₀ 1 then 1 else (2 / ε ^ 2) * ((m : ℝ) ^ 2)⁻¹
      have hb_sum : Summable b := (summable_nat_add_iff (max M₀ 1)).mp <|
        (((summable_nat_add_iff (max M₀ 1)).mpr
          ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))).mul_left
          (2 / ε ^ 2)).congr fun m ↦ by
            dsimp only [b]; exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)).symm
      let s (m : ℕ) : Set ((ℤ × ℕ) → Bool) := {c | ε ≤
        |(((x.window {u | c (intCellRank x u) = false}).pts ∩
            Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 -
          q * (((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2)|}
      have hs_le (m : ℕ) : μ_c (s m) ≤ ENNReal.ofReal (b m) := by
        by_cases hm : m < max M₀ 1
        · dsimp only [b]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hm hn, ENNReal.ofReal_one]
          exact prob_le_one
        · push Not at hm; have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
            have : 1 ≤ m := (le_max_right M₀ 1).trans hm; positivity
          let F_set := x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)
          have hF_fin : F_set.Finite := x.finite_inter (Metric.isBounded_Ioc 0 _)
          classical let _ : Fintype F_set := hF_fin.fintype
          let φ : ((ℤ × ℕ) → Bool) → (F_set → Bool) := fun c u ↦ c (intCellRank x u.1)
          have hφ_meas : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
          have hφ_map : μ_c.map φ =
              Measure.pi fun _ : F_set ↦ bernoulliMeasure true false (mcRetentionProb k) := by
            rw [← Measure.infinitePi_eq_pi _]
            exact Measure.map_infinitePi_infinitePi_of_inj fun u v huv ↦
              Subtype.ext ((intCellRank_injOn x) u.2.1 v.2.1 huv)
          let indB : Bool → ℝ := fun b_val ↦ if b_val = false then 1 else 0
          let S_pi : (F_set → Bool) → ℝ := fun d ↦ ∑ u : F_set, indB (d u)
          have hS_meas : Measurable S_pi := Finset.measurable_sum _ fun u _ ↦
            (Measurable.of_discrete : Measurable indB).comp (measurable_pi_apply u)
          have hnc_eq (c : (ℤ × ℕ) → Bool) :
              (((x.window {u | c (intCellRank x u) = false}).pts ∩
                Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) = S_pi (φ c) := by
            have hset : (x.window {u | c (intCellRank x u) = false}).pts ∩
                Ioc (0 : ℝ) ((m : ℝ) ^ 2) =
                ↑((Finset.univ.filter fun u : F_set ↦ φ c u = false).image Subtype.val) := by
              ext u; simp only [PointConfig.pts_window, Finset.coe_image, Finset.coe_filter,
                Finset.mem_univ, true_and, mem_image, Subtype.exists, mem_inter_iff,
                mem_ofPred_eq, F_set, φ]
              exact ⟨fun ⟨⟨hux, hc⟩, huI⟩ ↦ ⟨u, ⟨hux, huI⟩, hc, rfl⟩,
                fun ⟨_, ⟨hux, huI⟩, hc, rfl⟩ ↦ ⟨⟨hux, hc⟩, huI⟩⟩
            rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by dsimp [S_pi, indB]; split_ifs <;> simp
          let P_pi := Measure.pi fun _ : F_set ↦ bernoulliMeasure true false (mcRetentionProb k)
          have hcard_eq : (Fintype.card F_set : ℝ) = (F_set.ncard : ℝ) := by
            rw [Set.ncard_eq_toFinset_card F_set hF_fin, Set.Finite.card_toFinset]
          have hMean_c : ∫ c, S_pi (φ c) ∂μ_c = q * (F_set.ncard : ℝ) := by
            have hterm (u : F_set) : ∫ d, indB (d u) ∂(Measure.pi fun _ : F_set ↦
                bernoulliMeasure true false (mcRetentionProb k)) = q := by
              have heval := Measure.infinitePi_map_eval
                (fun _ : F_set ↦ bernoulliMeasure true false (mcRetentionProb k)) u
              rw [Measure.infinitePi_eq_pi] at heval
              rw [← integral_map (measurable_pi_apply u).aemeasurable
                  (Measurable.of_discrete : Measurable indB).aestronglyMeasurable,
                heval, integral_bernoulliMeasure]; simp [indB, q]
            rw [← integral_map hφ_meas.aemeasurable hS_meas.aestronglyMeasurable, hφ_map]
            dsimp only [S_pi]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
            simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq,
              mul_comm]
          have hVar_pi : Var[S_pi; P_pi] ≤ (F_set.ncard : ℝ) := by
            have hv := variance_sum_pi
              (μ := fun _ : F_set ↦ bernoulliMeasure true false (mcRetentionProb k))
              (X := fun _ b_val ↦ indB b_val) (fun _ ↦ MemLp.of_bound
                (Measurable.of_discrete : Measurable indB).aestronglyMeasurable 1
                (Eventually.of_forall fun b_val ↦ by cases b_val <;> simp [indB]))
            have hS_fn : S_pi = ∑ i : F_set, fun ω : F_set → Bool ↦ indB (ω i) := funext fun d ↦
              (Finset.sum_apply d Finset.univ (fun i ω ↦ indB (ω i))).symm
            dsimp only [P_pi]; rw [hS_fn, hv, ← hcard_eq]
            refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ (variance_le_expectation_sq
              (Measurable.of_discrete : Measurable indB).aestronglyMeasurable).trans ?_).trans_eq
              (by simp)
            rw [integral_bernoulliMeasure]; norm_num [Pi.pow_apply, indB, smul_eq_mul]
            linarith [(mcRetentionProb k).2.1]
          have hMemLp_c : MemLp (fun c ↦ S_pi (φ c)) 2 μ_c :=
            MemLp.of_bound (hS_meas.comp hφ_meas).aestronglyMeasurable (Fintype.card F_set : ℝ)
              (Eventually.of_forall fun c ↦ by
                dsimp only [S_pi]; rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                  by dsimp [indB]; split_ifs <;> norm_num)]
                exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
                  dsimp [indB]; split_ifs <;> norm_num).trans_eq (by simp))
          have hVar_c : Var[fun c ↦ S_pi (φ c); μ_c] ≤ 2 * (m : ℝ) ^ 2 := by
            have hv_map : Var[S_pi ∘ φ; μ_c] = Var[S_pi; P_pi] := by
              dsimp [P_pi]; rw [← hφ_map, variance_map hS_meas.aemeasurable hφ_meas.aemeasurable]
            have hdist := hM₀ m ((le_max_left M₀ 1).trans hm)
            rw [Real.dist_eq, NNReal.coe_one, abs_lt] at hdist
            exact hv_map.trans_le
              (hVar_pi.trans (((div_lt_iff₀ hm2).mp (by linarith [hdist.2])).le))
          have hset_eq : s m = {c | ε * (m : ℝ) ^ 2 ≤ |S_pi (φ c) - ∫ c', S_pi (φ c') ∂μ_c|} := by
            ext c; simp only [s, mem_ofPred_eq, hnc_eq c, hMean_c]
            rw [show S_pi (φ c) / (m : ℝ) ^ 2 - q * ((F_set.ncard : ℝ) / (m : ℝ) ^ 2) =
                (S_pi (φ c) - q * (F_set.ncard : ℝ)) / (m : ℝ) ^ 2 by ring,
              abs_div, abs_of_pos hm2, le_div_iff₀ hm2]
          have hcheb := meas_ge_le_variance_div_sq hMemLp_c (mul_pos hε hm2)
          rw [← hset_eq] at hcheb; refine hcheb.trans ?_
          have hb_pos : 0 ≤ b m := by simp only [b, not_lt.mpr hm, ↓reduceIte]; positivity
          rw [ENNReal.ofReal_le_ofReal_iff hb_pos]; simp only [b, not_lt.mpr hm, ↓reduceIte]
          exact (div_le_div_of_nonneg_right hVar_c (sq_nonneg _)).trans_eq (by field_simp)
      exact (ae_eventually_notMem (ne_top_of_le_ne_top hb_sum.tsum_ofReal_lt_top.ne
        (tsum_le_tsum hs_le))).mono fun c hc ↦ hc.mono fun m hm ↦ by
          simpa only [s, mem_ofPred_eq, not_le] using hm
    filter_upwards [ae_all_iff.mpr hunit] with c hc
    have hdiff : Tendsto (fun m : ℕ ↦
        (((x.window {u | c (intCellRank x u) = false}).pts ∩
            Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2 -
          q * (((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := eventually_atTop.mp (hc n)
      exact ⟨N, fun m hm ↦ by
        simpa only [Real.dist_eq, sub_zero, one_div] using (hN m hm).trans hn⟩
    have hprod : Tendsto (fun m : ℕ ↦
        q * (((x.pts ∩ Ioc (0 : ℝ) ((m : ℝ) ^ 2)).ncard : ℝ) / (m : ℝ) ^ 2))
        atTop (𝓝 q) := by simpa only [NNReal.coe_one, mul_one] using hx_rate.const_mul q
    simpa only [zero_add] using (hdiff.add hprod).congr fun m ↦ by
      rw [PointConfig.pts_window]; ring
  let proj_ki : ((n : ℕ) → Fin n → (ℤ × ℕ) → Bool) → ((ℤ × ℕ) → Bool) :=
    (fun b : Fin k → (ℤ × ℕ) → Bool ↦ b i) ∘ (fun m : (n : ℕ) → Fin n → (ℤ × ℕ) → Bool ↦ m k)
  have hproj_meas : Measurable proj_ki :=
    (measurable_pi_apply i).comp (measurable_pi_apply (a := k))
  have hproj_map : M_all.map proj_ki =
      Measure.infinitePi fun _ : ℤ × ℕ ↦ bernoulliMeasure true false (mcRetentionProb k) := by
    dsimp only [proj_ki]
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply (a := k)),
      Measure.infinitePi_map_eval infMarkLaw k]
    dsimp only [infMarkLaw]; exact Measure.infinitePi_map_eval _ i
  filter_upwards [ae_of_ae_map hproj_meas.aemeasurable (hproj_map.symm ▸ h_slice)] with m hm hmem
  have hpts_eq : (infMcTrain k i (x, m)).pts =
      (x.window {u | m k i (intCellRank x u) = false}).pts := by
    ext u; simp only [infMcTrain, infMcVal, PointConfig.pts_eraseSet, PointConfig.pts_window,
      Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    cases hm_val : m k i (intCellRank x u) <;> simp
  have hmem' := mem_rateEvent_iff.mp hmem; simp_rw [hpts_eq] at hmem'
  linarith [tendsto_nhds_unique hm hmem', mcRetentionProb_pos k hk]

/-- **Erratum 3a counterexample (Theorem 2 unbounded infinite `X`)**: on `S = ℝ` with unit-rate
Poisson process `infMcFull` (`(infMcFull ω).pts.Infinite` a.s.), `(infMcTrain k i, infMcVal k i)`
forms `k` conditionally mutually independent `Bernoulli(mcRetentionProb k)` CV splits given
`infMcFull` (`iCondIndepFun`), with exact PPL compensator `mcRetentionProb k`, yet for bounded
`infRateIndicator` (`|h| ≤ 1`), `mcAvgPredError` vanishes a.s. while the innovation error on
`[0, 1]` has distance `≥ 1/2` from `0` with probability `≥ exp (-1)`, refuting convergence in
probability. -/
theorem erratum_thm2_unbounded_infinite_counterexample :
    let ξ : (k : ℕ) → Fin k → ℝ → PointConfig ℝ → ℝ :=
      fun k _ _ _ ↦ (mcRetentionProb k : ℝ)
    IsProbabilityMeasure infMcMeasure ∧
    (∀ᵐ ω ∂infMcMeasure, (infMcFull ω).pts.Infinite) ∧
    IsPapangelouGNZ infMcMeasure volume infMcFull (fun _ _ ↦ 1) ∧
    (∀ k (i : Fin k) ω, IsCVSplit (infMcFull ω) ⟨infMcTrain k i ω, infMcVal k i ω⟩) ∧
    (∀ k, iCondIndepFun (trainSigma infMcFull) (trainSigma_le measurable_infMcFull)
      (fun i : Fin k ↦ fun ω ↦ (infMcTrain k i ω, infMcVal k i ω)) infMcMeasure) ∧
    (∀ k (i : Fin k) u ω, pplCompensator infMcMeasure (fun _ _ ↦ 1)
      (fun _ ↦ (mcRetentionProb k : ℝ)) (infMcTrain k i) (infMcVal k i) u ω =
        ξ k i u (infMcTrain k i ω)) ∧
    (∀ x u, |infRateIndicator u x| ≤ 1) ∧
    (∀ k : ℕ, (fun ω ↦ mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal
        mcRetentionProb (Icc (0 : ℝ) 1) k ω) =ᵐ[infMcMeasure] 0) ∧
    (∀ k : ℕ, ENNReal.expNeg 1 ≤ infMcMeasure {ω | (1 / 2 : ℝ) ≤ dist
        (mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal
          mcRetentionProb (Icc (0 : ℝ) 1) k ω)
        (innovationError volume (fun _ _ ↦ 1) infRateIndicator (Icc (0 : ℝ) 1)
          (infMcFull ω))}) ∧
    ¬ TendstoInMeasure infMcMeasure
        (mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal
          mcRetentionProb (Icc (0 : ℝ) 1))
        atTop (fun ω ↦ innovationError volume (fun _ _ ↦ 1) infRateIndicator (Icc (0 : ℝ) 1)
          (infMcFull ω)) := by
  intro ξ
  have hlaw_full : HasLaw infMcFull (poissonConfigMeasure 1 (volume : Measure ℝ)) infMcMeasure :=
    ⟨measurable_infMcFull.aemeasurable, by
      change infMcMeasure.map Prod.fst = _; rw [infMcMeasure_def, Measure.map_fst_prod]; simp⟩
  have hae_full : ∀ᵐ ω ∂infMcMeasure, infMcFull ω ∈ rateEvent 1 := by
    simpa only [NNReal.coe_one] using ae_rateEvent_of_hasLaw measurable_infMcFull 1 hlaw_full
  have hinf : ∀ᵐ ω ∂infMcMeasure, (infMcFull ω).pts.Infinite := hae_full.mono fun ω hω hfin ↦
    one_ne_zero <| tendsto_nhds_unique (mem_rateEvent_iff.mp hω) <|
      squeeze_zero (fun _ ↦ by positivity) (fun m ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Set.ncard_le_ncard inter_subset_left hfin)) (sq_nonneg _))
        (tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hgnz : IsPapangelouGNZ infMcMeasure volume infMcFull (fun _ _ ↦ 1) := by
    rw [isPapangelouGNZ_iff]; intro A hAb hAm h hMeas hSumInt hSumAbsInt hIntInt hIntAbsInt
    have hcw_m {g : ℝ → PointConfig ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
        Measurable fun x : PointConfig ℝ ↦ configWindowSum A x (fun u ↦ g u (x.erasePt u)) := by
      let F : PointConfig ℝ × ℝ → ℝ := fun q ↦ g q.2 (q.1.erasePt q.2)
      have hF := hg.comp (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap))
      have mk (s : PointConfig ℝ × ℝ → ℝ) (hs : Measurable s) : Measurable fun x : PointConfig ℝ ↦
          (∑' y : ↑(x.pts ∩ A), ENNReal.ofReal (s (x, y.1))).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_tsum_window_prod hAb hAm
          (ENNReal.measurable_ofReal.comp hs)).comp (measurable_id.prodMk measurable_id))
      rw [show (fun x : PointConfig ℝ ↦ configWindowSum A x (fun u ↦ g u (x.erasePt u))) =
          fun x ↦ (∑' y : ↑(x.pts ∩ A), ENNReal.ofReal (F (x, y.1))).toReal -
            (∑' y : ↑(x.pts ∩ A), ENNReal.ofReal (-F (x, y.1))).toReal from funext fun x ↦ by
        have _ : Fintype ↑(x.pts ∩ A) := (x.finite_inter hAb).fintype
        rw [configWindowSum_def, tsum_fintype, tsum_fintype, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
          exact (max_zero_sub_max_neg_zero_eq_self (F (x, y.1))).symm]
      exact (mk F hF).sub (mk (-F) hF.neg)
    have h1m := hcw_m hMeas
    have h2m := hcw_m (g := fun u x ↦ |h u x|) (continuous_abs.measurable.comp hMeas)
    have h3m : StronglyMeasurable fun x : PointConfig ℝ ↦ ∫ u in A, h u x * (1 : ℝ) ∂volume :=
      (hMeas.mul measurable_const).stronglyMeasurable.integral_prod_left
    have h4m : StronglyMeasurable fun x : PointConfig ℝ ↦ ∫ u in A, |h u x * (1 : ℝ)| ∂volume :=
      StronglyMeasurable.integral_prod_left (f := fun u x ↦ |h u x * (1 : ℝ)|)
        (continuous_abs.measurable.comp (hMeas.mul measurable_const)).stronglyMeasurable
    have lift {f : PointConfig ℝ → ℝ} (hf : StronglyMeasurable f)
        (hi : Integrable (fun ω ↦ f (infMcFull ω)) infMcMeasure) :
        Integrable f (poissonConfigMeasure 1 volume) := hlaw_full.map_eq ▸
      (integrable_map_measure hf.aestronglyMeasurable measurable_infMcFull.aemeasurable).mpr hi
    have heq := isPapangelouGNZ_iff.mp (isPapangelouGNZ_poissonConfigMeasure 1 volume) hAb hAm
      hMeas (lift h1m.stronglyMeasurable hSumInt) (lift h2m.stronglyMeasurable hSumAbsInt)
      (lift h3m hIntInt) (lift h4m hIntAbsInt)
    dsimp only [id] at heq; rw [← hlaw_full.map_eq] at heq
    simpa only [NNReal.coe_one] using
      (integral_map measurable_infMcFull.aemeasurable h1m.aestronglyMeasurable).symm.trans
        (heq.trans (integral_map measurable_infMcFull.aemeasurable h3m.aestronglyMeasurable))
  have hcomp (k : ℕ) (i : Fin k) (u : ℝ) (ω : _) :
      pplCompensator infMcMeasure (fun _ _ ↦ 1) (fun _ ↦ (mcRetentionProb k : ℝ))
        (infMcTrain k i) (infMcVal k i) u ω = ξ k i u (infMcTrain k i ω) := by
    rw [pplCompensator_def, congrFun (pplWeight_eq_of_const_condIntensity infMcMeasure
      (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ (mcRetentionProb k : ℝ)) (measurable_infMcTrain k i)
      (infMcVal k i) (u := u) one_ne_zero) ω, mul_one]
  have hmc0 (k : ℕ) : (fun ω ↦ mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal
      mcRetentionProb (Icc (0 : ℝ) 1) k ω) =ᵐ[infMcMeasure] 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Eventually.of_forall fun ω ↦ by simp [mcAvgPredError_def]
    · filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin k))).mpr fun i _ ↦
        ae_infMcTrain_not_mem_rateEvent (Nat.pos_of_ne_zero hk0) i] with ω hω
      simp only [mcAvgPredError_def, Pi.zero_apply, mul_eq_zero]; right
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [predictionError_def, configWindowSum_congr (g := fun _ ↦ 0) fun u _ ↦ by
          rw [infRateIndicator_erasePt, infRateIndicator_eq_indicator,
            indicator_of_notMem (hω i hi)],
        configWindowSum_zero, zero_sub, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by
        rw [infRateIndicator_eq_indicator, indicator_of_notMem (hω i hi), zero_mul]
  have hbound (k : ℕ) : ENNReal.expNeg 1 ≤ infMcMeasure {ω | (1 / 2 : ℝ) ≤ dist
      (mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal
        mcRetentionProb (Icc (0 : ℝ) 1) k ω)
      (innovationError volume (fun _ _ ↦ 1) infRateIndicator (Icc (0 : ℝ) 1)
        (infMcFull ω))} := by
    have hvoid : infMcMeasure {ω | (infMcFull ω).pts ∩ Icc (0 : ℝ) 1 = ∅} = ENNReal.expNeg 1 := by
      rw [show {ω | (infMcFull ω).pts ∩ Icc (0 : ℝ) 1 = ∅} =
          infMcFull ⁻¹' {x : PointConfig ℝ | x.pts ∩ Icc (0 : ℝ) 1 = ∅} from rfl,
        ← Measure.map_apply measurable_infMcFull
          (measurableSet_pts_inter_eq_empty measurableSet_Icc),
        hlaw_full.map_eq, poissonConfigMeasure_inter_eq_empty 1 volume measurableSet_Icc]
      simp [Real.volume_Icc]
    rw [← hvoid]; refine measure_mono_ae ?_
    filter_upwards [hmc0 k, hae_full] with ω hmc hfull hω0
    have hinnov : innovationError volume (fun _ _ ↦ 1) infRateIndicator (Icc (0 : ℝ) 1)
        (infMcFull ω) = -1 := by
      rw [innovationError_def, predictionError_def, configWindowSum_def,
        show (infMcFull ω).pts ∩ Icc (0 : ℝ) 1 = ∅ from hω0]; simp only [tsum_empty, zero_sub]
      rw [setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
          rw [infRateIndicator_eq_indicator, indicator_of_mem hfull, mul_one],
        setIntegral_const, smul_eq_mul, mul_one]; norm_num [measureReal_def, Real.volume_Icc]
    rw [show mcAvgPredError volume infRateIndicator ξ infMcTrain infMcVal mcRetentionProb
        (Icc (0 : ℝ) 1) k ω = 0 from hmc, hinnov, Real.dist_eq]; norm_num
  refine ⟨inferInstance, hinf, hgnz, fun k i ω ↦ isCVSplit_iff.mpr
      ⟨by rw [infMcVal, PointConfig.pts_window]; exact inter_subset_left, rfl⟩,
    iCondIndepFun_infMcFolds, hcomp, fun x u ↦ ?_, hmc0, hbound, fun htm ↦ ?_⟩
  · rw [infRateIndicator_eq_indicator]; by_cases hx : x ∈ rateEvent 1 <;> simp [hx]
  · have hle := ge_of_tendsto ((tendstoInMeasure_iff_dist.mp htm) (1 / 2 : ℝ) (by norm_num))
      (Eventually.of_forall hbound)
    exact ENNReal.coe_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp ENNReal.one_ne_top)
      (le_antisymm hle bot_le)
/-- Deterministic two-point configuration `{0, 1}` on `ℝ`. -/
def twoPtConfig : PointConfig ℝ := PointConfig.ofFinset {0, 1}

/-- Independent `Fin k → Fin 2 → Bool` `Bernoulli(mcRetentionProb k)` folds on `twoPtConfig`. -/
def twoPtFoldVal (k : ℕ) (i : Fin k) (ω : (n : ℕ) → Fin n → Fin 2 → Bool) : PointConfig ℝ :=
  twoPtConfig.window {u | (u = 0 ∧ ω k i 0 = true) ∨ (u = 1 ∧ ω k i 1 = true)}

/-- Training configuration `twoPtConfig \ twoPtFoldVal k i ω`. -/
def twoPtFoldTrain (k : ℕ) (i : Fin k) (ω : (n : ℕ) → Fin n → Fin 2 → Bool) : PointConfig ℝ :=
  twoPtConfig.eraseSet (twoPtFoldVal k i ω).pts

/-- Joint law over `k` with `k` i.i.d. `Bernoulli(mcRetentionProb k)` thinnings of `{0, 1}`. -/
def foldBernoulliMeasure : Measure ((n : ℕ) → Fin n → Fin 2 → Bool) :=
  Measure.infinitePi fun k ↦ Measure.pi fun _ : Fin k ↦
    Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure true false (mcRetentionProb k)

/-- **Erratum 3b counterexample (Theorem 2 `min_j` failure, `arXiv:2405.19523v3` Appendix A.1)**:
on `twoPtConfig = {0, 1}` with `h(u; y) = 1_{1 ∈ y}`, the foldwise minimum
`min_{j : Fin k} h(0; X_j^T \ {0})` vanishes whenever `1` enters at least one validation fold
`X_j^V`, which has probability `1 - (1 - 1/√k)^k → 1 ≠ 0`. -/
theorem erratum_thm2_min_fold_not_tendstoInMeasure :
    let h : ℝ → PointConfig ℝ → ℝ :=
      fun _ y ↦ ({z : PointConfig ℝ | (1 : ℝ) ∈ z.pts}.indicator fun _ ↦ (1 : ℝ)) y
    let foldMin : ℕ → ((n : ℕ) → Fin n → Fin 2 → Bool) → ℝ := fun k ω ↦
      if hk : 0 < k then Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun j : Fin k ↦ h 0 ((twoPtFoldTrain k j ω).erasePt 0)) else 0
    (∀ k (i : Fin k) ω, IsCVSplit twoPtConfig ⟨twoPtFoldTrain k i ω, twoPtFoldVal k i ω⟩) ∧
    Tendsto (fun k ↦ foldBernoulliMeasure
        {ω | (1 / 2 : ℝ) ≤ dist (foldMin k ω) (h 0 (twoPtConfig.erasePt 0))}) atTop (𝓝 1) ∧
    ¬ TendstoInMeasure foldBernoulliMeasure foldMin atTop
        (fun _ ↦ h 0 (twoPtConfig.erasePt 0)) := by
  intro h foldMin
  have _ : IsProbabilityMeasure foldBernoulliMeasure := by rw [foldBernoulliMeasure]; infer_instance
  have hsplit (k : ℕ) (i : Fin k) (ω : (n : ℕ) → Fin n → Fin 2 → Bool) :
      IsCVSplit twoPtConfig ⟨twoPtFoldTrain k i ω, twoPtFoldVal k i ω⟩ :=
    isCVSplit_iff.mpr ⟨by rw [twoPtFoldVal, PointConfig.pts_window]; exact inter_subset_left, rfl⟩
  have hh_mem {y : PointConfig ℝ} (hy : (1 : ℝ) ∈ y.pts) : h 0 y = 1 :=
    Set.indicator_of_mem (s := {z : PointConfig ℝ | (1 : ℝ) ∈ z.pts}) hy _
  have hh_notMem {y : PointConfig ℝ} (hy : (1 : ℝ) ∉ y.pts) : h 0 y = 0 :=
    Set.indicator_of_notMem (s := {z : PointConfig ℝ | (1 : ℝ) ∈ z.pts}) hy _
  have htarget : h 0 (twoPtConfig.erasePt 0) = 1 :=
    hh_mem (by simp [twoPtConfig, PointConfig.pts_erasePt])
  have hmem_train (k : ℕ) (j : Fin k) (ω : (n : ℕ) → Fin n → Fin 2 → Bool) :
      (1 : ℝ) ∈ ((twoPtFoldTrain k j ω).erasePt 0).pts ↔ ω k j 1 = false := by
    cases hb : ω k j 1 <;> simp [twoPtFoldTrain, twoPtFoldVal, twoPtConfig,
      PointConfig.pts_erasePt, PointConfig.pts_eraseSet, PointConfig.pts_window, hb]
  have hcalc (k : ℕ) (hk : 2 ≤ k) :
      foldBernoulliMeasure {ω | (1 / 2 : ℝ) ≤ dist (foldMin k ω) (h 0 (twoPtConfig.erasePt 0))} =
        1 - ENNReal.ofReal ((1 - (mcRetentionProb k : ℝ)) ^ k) := by
    have hk0 : 0 < k := by omega
    have hset_eq : {ω | (1 / 2 : ℝ) ≤ dist (foldMin k ω) (h 0 (twoPtConfig.erasePt 0))} =
        ((fun ω : (n : ℕ) → Fin n → Fin 2 → Bool ↦ ω k) ⁻¹'
          (Set.univ.pi fun _ : Fin k ↦ {b : Fin 2 → Bool | b 1 = false}))ᶜ := by
      ext ω; rw [htarget, mem_ofPred_eq, Real.dist_eq, mem_compl_iff, mem_preimage, mem_univ_pi]
      simp only [foldMin, hk0, ↓reduceDIte]; refine ⟨fun hge hall ↦ ?_, fun hnot ↦ ?_⟩
      · have hinf1 : Finset.univ.inf' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
            (fun j : Fin k ↦ h 0 ((twoPtFoldTrain k j ω).erasePt 0)) = 1 :=
          le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, hk0⟩)).trans_eq
            (hh_mem ((hmem_train k ⟨0, hk0⟩ ω).mpr (hall ⟨0, hk0⟩))))
            (Finset.le_inf' _ _ fun j _ ↦ le_of_eq (hh_mem ((hmem_train k j ω).mpr (hall j))).symm)
        rw [hinf1, sub_self, abs_zero] at hge; norm_num at hge
      · push Not at hnot; obtain ⟨j, hj⟩ := hnot
        have h0le : Finset.univ.inf' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
            (fun j : Fin k ↦ h 0 ((twoPtFoldTrain k j ω).erasePt 0)) ≤ 0 :=
          (Finset.inf'_le _ (Finset.mem_univ j)).trans_eq (hh_notMem (mt (hmem_train k j ω).mp hj))
        have h0ge : 0 ≤ Finset.univ.inf' ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
            (fun j : Fin k ↦ h 0 ((twoPtFoldTrain k j ω).erasePt 0)) :=
          Finset.le_inf' _ _ fun i _ ↦ Set.indicator_nonneg
            (s := {z : PointConfig ℝ | (1 : ℝ) ∈ z.pts}) (fun _ _ ↦ zero_le_one) _
        rw [le_antisymm h0le h0ge, zero_sub, abs_neg, abs_one]; norm_num
    have hms : MeasurableSet (Set.univ.pi fun _ : Fin k ↦ {b : Fin 2 → Bool | b 1 = false}) :=
      MeasurableSet.univ_pi fun _ ↦ (measurableSet_singleton false).preimage (measurable_pi_apply 1)
    rw [hset_eq, measure_compl ((measurable_pi_apply k) hms) (measure_ne_top _ _), measure_univ,
      ← Measure.map_apply (measurable_pi_apply k) hms,
      show foldBernoulliMeasure.map (fun ω ↦ ω k) = _ from Measure.infinitePi_map_eval _ k,
      Measure.pi_pi]
    have hcomp : (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure true false (mcRetentionProb k))
        {b : Fin 2 → Bool | b 1 = false} = ENNReal.ofReal (1 - (mcRetentionProb k : ℝ)) := by
      rw [show {b : Fin 2 → Bool | b 1 = false} = Set.univ.pi (fun j : Fin 2 ↦
          if j = 1 then {false} else univ) by ext b; simp [Fin.forall_fin_two],
        Measure.pi_pi, Fin.prod_univ_two]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, measure_univ, one_mul]
      rw [bernoulliMeasure_apply_of_notMem_of_mem (mcRetentionProb k)
          (measurableSet_singleton false) (by decide : (true : Bool) ≠ false) (mem_singleton _),
        ← ENNReal.ofReal_coe_nnreal,
        show ((unitInterval.toNNReal (unitInterval.symm (mcRetentionProb k)) : ℝ≥0) : ℝ) =
          (unitInterval.symm (mcRetentionProb k) : ℝ) from rfl, unitInterval.coe_symm_eq]
    simp only [hcomp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; exact (ENNReal.ofReal_pow (sub_nonneg.mpr (mcRetentionProb k).2.2) k).symm
  have hpow0 : Tendsto (fun k : ℕ ↦ (1 - (mcRetentionProb k : ℝ)) ^ k) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ pow_nonneg (sub_nonneg.mpr (mcRetentionProb k).2.2) k)
      ?_ (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk1 : 1 ≤ k := by omega
    have hsq : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
    have hbase : 1 - (mcRetentionProb k : ℝ) ≤ (1 + (mcRetentionProb k : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith [(mcRetentionProb k).2.1])]
      nlinarith [sq_nonneg (mcRetentionProb k : ℝ)]
    calc (1 - (mcRetentionProb k : ℝ)) ^ k ≤ ((1 + (mcRetentionProb k : ℝ))⁻¹) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.mpr (mcRetentionProb k).2.2) hbase k
      _ = ((1 + (mcRetentionProb k : ℝ)) ^ k)⁻¹ := inv_pow _ k
      _ ≤ (1 + (k : ℝ) * (mcRetentionProb k : ℝ))⁻¹ := inv_anti₀
          (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mcRetentionProb k).2.1])
          (one_add_mul_le_pow (by linarith [(mcRetentionProb k).2.1]) k)
      _ = (1 + Real.sqrt k)⁻¹ := by
          congr 2; rw [mcRetentionProb_coe k hk1, mul_one_div, div_eq_iff hsq.ne',
            Real.mul_self_sqrt (Nat.cast_nonneg k)]
  have hsub : Tendsto (fun k ↦ (1 : ℝ≥0∞) - ENNReal.ofReal ((1 - (mcRetentionProb k : ℝ)) ^ k))
      atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_zero, tsub_zero] using
      ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
        (ENNReal.tendsto_ofReal hpow0) (Or.inl ENNReal.one_ne_top)
  have htend1 : Tendsto (fun k ↦ foldBernoulliMeasure
      {ω | (1 / 2 : ℝ) ≤ dist (foldMin k ω) (h 0 (twoPtConfig.erasePt 0))}) atTop (𝓝 1) :=
    hsub.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ (hcalc k hk).symm)
  refine ⟨hsplit, htend1, fun htm ↦ one_ne_zero (tendsto_nhds_unique htend1
    ((tendstoInMeasure_iff_dist.mp htm) (1 / 2 : ℝ) (by norm_num)))⟩
end Theorem2Counterexamples
end Papers.arxiv_2405_19523
