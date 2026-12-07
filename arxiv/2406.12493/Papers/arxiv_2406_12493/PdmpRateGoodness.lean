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

public import Papers.arxiv_2406_12493.Defs
public import Papers.arxiv_2406_12493.TrajectoryTopology
public import Papers.arxiv_2406_12493.TimeRescaling
public import Papers.arxiv_2406_12493.PoissonRateGoodness

import PaperLib.Probability.SkorokhodSpace.HalfLineCompactness
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.Ascoli
import Papers.arxiv_2406_12493.PoissonTightness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# PDMP Rate Functional Variational Representation, Lower Semicontinuity, and Goodness

Formalization of the partition variational representation, finite-horizon truncation, lower
semicontinuity, and good-rate compactness for `pdmpRate sys` in Barbet, MacLaurin, and
Silverstein (`arXiv:2406.12493v1`), without positive-rate assumptions on `sys : PdmpSystem M d m`,
under standard Lean axioms.

## Main declarations

- `pdmpPartitionCost`, `pdmpPartitionCost_def`, `pdmpPartitionCost_le_pdmpRate`,
  `pdmpRate_eq_iSup_partition`
- `pdmpRateUpTo`, `pdmpRateUpTo_def`, `pdmpRateUpTo_le_pdmpRate`, `pdmpRateUpTo_mono`,
  `pdmpRate_eq_iSup_pdmpRateUpTo`, `pdmpRateUpTo_eq_of_agreeOn`
- `instFirstCountableTopology_pdmpTrajectory`, `lowerSemicontinuous_pdmpRateUpTo`,
  `lowerSemicontinuous_pdmpRate`, `isGoodRateFunction_pdmpRate`,
  `iSup_iInf_eq_iInf_iSup_of_isCompact`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`): Section 4 (variational formula, lower semicontinuity, and goodness).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Finite-Partition Variational Representation of `pdmpRate` -/

/-- Finite-partition Legendre/reaction cost along a grid $0 = t_0 < t_1 < \dots < t_n$ for a
coupled PDMP trajectory $\omega \in \Upsilon$. -/
def pdmpPartitionCost {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) : ℝ≥0∞ :=
  ∑ α : Fin M, ∑ k : Fin n,
    reactionCostENN
      (cumulIntensity sys ω α (t k.succ) - cumulIntensity sys ω α (t k.castSucc))
      (ω.flux α (t k.succ) - ω.flux α (t k.castSucc))

/-- Definitional expansion of `pdmpPartitionCost`. -/
theorem pdmpPartitionCost_def {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) :
    pdmpPartitionCost sys ω n t =
      ∑ α : Fin M, ∑ k : Fin n,
        reactionCostENN
          (cumulIntensity sys ω α (t k.succ) - cumulIntensity sys ω α (t k.castSucc))
          (ω.flux α (t k.succ) - ω.flux α (t k.castSucc)) := by
  let _ := sys.rate
  rw [pdmpPartitionCost]

private lemma reactionCostENN_interval_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) (α : Fin M) {zdot : ℝ → ℝ}
    (hzdot : HasLocallyIntegrableDeriv (ω.flux α) zdot) {a b : ℝ≥0} (hab : a ≤ b) :
    reactionCostENN (cumulIntensity sys ω α b - cumulIntensity sys ω α a)
        (ω.flux α b - ω.flux α a) ≤
      ∫⁻ r in Set.Ioc (a : ℝ) (b : ℝ),
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot r) := by
  rw [reactionCostENN_eq_iSup_legendre (sub_nonneg.mpr (cumulIntensity_mono sys ω α hab))]
  refine iSup_le fun θ ↦ ?_
  have hint_fn : ∀ x y : ℝ, IntervalIntegrable zdot volume x y := fun x y ↦
    (hzdot.2.1.integrableOn_isCompact (isCompact_uIcc (a := x) (b := y))).intervalIntegrable
  have hz_eq : ω.flux α b - ω.flux α a = ∫ r in (a : ℝ)..(b : ℝ), zdot r := by
    have ha0 := hzdot.2.2 a; have hb0 := hzdot.2.2 b
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint_fn 0 a) (hint_fn a b)]
  have hΛ_eq : cumulIntensity sys ω α b - cumulIntensity sys ω α a =
      ∫ r in (a : ℝ)..(b : ℝ),
        sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)) := by
    rw [cumulIntensity_def, cumulIntensity_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rate_along sys ω α 0 a) (intervalIntegrable_rate_along sys ω α a b),
      add_sub_cancel_left]
  have hcomb : θ * (ω.flux α b - ω.flux α a) -
      (cumulIntensity sys ω α b - cumulIntensity sys ω α a) * (Real.exp θ - 1) =
      ∫ r in Set.Ioc (a : ℝ) (b : ℝ), (θ * zdot r -
        sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)) * (Real.exp θ - 1)) := by
    rw [hz_eq, hΛ_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((hint_fn a b).const_mul θ)
        ((intervalIntegrable_rate_along sys ω α a b).mul_const (Real.exp θ - 1)),
      intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  rw [hcomb]
  refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    (μ := volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)))).trans (lintegral_mono fun r ↦ ?_)
  rw [reactionCostENN_eq_iSup_legendre (sys.rate_nonneg α _ _)]
  exact le_iSup_of_le θ le_rfl

private lemma pairwise_disjoint_Ioc_of_strictMono {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : StrictMono t) :
    Pairwise (Function.onFun Disjoint fun k : Fin n ↦
      Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro r hri hrj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hle : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) :=
      NNReal.coe_le_coe.mpr (ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
    linarith [hri.2, hrj.1]
  · have hle : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) :=
      NNReal.coe_le_coe.mpr (ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
    linarith [hrj.2, hri.1]

private lemma sum_fin_succ_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) =
      ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) from rfl, ih fun i ↦ f i.castSucc]
    simp

private lemma ae_continuousAt_toNNReal_of_isCadlag {E : Type*} [MetricSpace E]
    (x : ProbabilityTheory.SkorokhodSpace E) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ContinuousAt x (Real.toNNReal r) := by
  let D : Set ℝ := { r : ℝ | 0 < r ∧ ¬ ContinuousAt x (Real.toNNReal r) }
  have hD_count : D.Countable := Set.MapsTo.countable_of_injOn (f := Real.toNNReal)
    (fun _ hr ↦ hr.2)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      rw [← Real.coe_toNNReal r₁ hr₁.1.le, ← Real.coe_toNNReal r₂ hr₂.1.le, heq])
    (countable_not_continuousAt_of_isCadlag x.isCadlag)
  filter_upwards [compl_mem_ae_iff.mpr (hD_count.measure_zero volume)] with r hr hr_pos
  by_contra hdisc; exact hr ⟨hr_pos, hdisc⟩

/-- **Partition upper bound**: on every strictly increasing partition $0 = t_0 < \dots < t_n$,
the partition cost is bounded above by `pdmpRate sys ω`. -/
theorem pdmpPartitionCost_le_pdmpRate {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht0 : t 0 = 0)
    (ht : StrictMono t) :
    pdmpPartitionCost sys ω n t ≤ pdmpRate sys ω := by
  rw [pdmpPartitionCost_def, pdmpRate_def]
  refine le_iInf₂ fun zdot hzdot ↦ Finset.sum_le_sum fun α _ ↦ ?_
  have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin n)),
      Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ)) ⊆ Set.Ioi (0 : ℝ) := by
    rintro r hr
    simp only [Finset.mem_univ, Set.mem_iUnion, exists_true_left, Set.mem_Ioc] at hr
    rcases hr with ⟨k, h1, _⟩
    exact (NNReal.coe_le_coe.mpr (ht0 ▸ ht.monotone (Fin.zero_le k.castSucc))).trans_lt h1
  calc ∑ k : Fin n,
        reactionCostENN
          (cumulIntensity sys ω α (t k.succ) - cumulIntensity sys ω α (t k.castSucc))
          (ω.flux α (t k.succ) - ω.flux α (t k.castSucc))
      ≤ ∑ k : Fin n, ∫⁻ r in Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ),
          reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
            (zdot α r) :=
        Finset.sum_le_sum fun k _ ↦
          reactionCostENN_interval_le sys ω α (hzdot α) (ht Fin.castSucc_lt_succ).le
    _ = ∫⁻ r in ⋃ k ∈ (Finset.univ : Finset (Fin n)),
          Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ),
          reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
            (zdot α r) :=
        (lintegral_biUnion_finset (fun i _ j _ hij ↦ pairwise_disjoint_Ioc_of_strictMono ht hij)
          (fun _ _ ↦ measurableSet_Ioc) _).symm
    _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
          reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
            (zdot α r) :=
        lintegral_mono_set hsub

private lemma linear_le_reactionCostENN {lam K B Δ q : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ K * Δ)
    (hB : 0 < B) {C : ℝ} (hC : 0 ≤ C)
    (hcost : reactionCostENN lam q ≤ ENNReal.ofReal C) :
    Real.log B * q - (K * B) * Δ ≤ C := by
  have hleg : ENNReal.ofReal (Real.log B * q - lam * (B - 1)) ≤ ENNReal.ofReal C := by
    have h1 : ENNReal.ofReal (Real.log B * q - lam * (Real.exp (Real.log B) - 1)) ≤
        reactionCostENN lam q := by
      rw [reactionCostENN_eq_iSup_legendre hlam0 q]; exact le_iSup_of_le (Real.log B) le_rfl
    rw [Real.exp_log hB] at h1; exact h1.trans hcost
  have hreal : Real.log B * q - lam * (B - 1) ≤ C := (ENNReal.ofReal_le_ofReal_iff hC).mp hleg
  have hlamB : lam * (B - 1) ≤ (K * B) * Δ := by
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_self B zero_le_one) hlam0,
      mul_le_mul_of_nonneg_right hlam hB.le]
  linarith

private lemma reactionCostENN_smul_pos {h : ℝ} (hh : 0 < h) {lam : ℝ} (hlam : 0 ≤ lam) (q : ℝ) :
    reactionCostENN (h * lam) (h * q) = ENNReal.ofReal h * reactionCostENN lam q := by
  rw [reactionCostENN_eq_iSup_legendre (mul_nonneg hh.le hlam),
    reactionCostENN_eq_iSup_legendre hlam, ENNReal.mul_iSup]
  refine iSup_congr fun θ ↦ ?_
  rw [← ENNReal.ofReal_mul hh.le]; congr 1; ring

private lemma channel_increment_bound_of_partition_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      pdmpPartitionCost sys ω n t ≤ ENNReal.ofReal C)
    (α : Fin M) {s u : ℝ≥0} (hsu : s < u) {B : ℝ} (hB : 0 < B) :
    Real.log B * (ω.flux α u - ω.flux α s) -
      (sys.rateBound * B) * ((u : ℝ) - (s : ℝ)) ≤ C := by
  have hcost_seg : reactionCostENN (cumulIntensity sys ω α u - cumulIntensity sys ω α s)
      (ω.flux α u - ω.flux α s) ≤ ENNReal.ofReal C := by
    by_cases hs0 : s = 0
    · subst hs0
      let t : Fin 2 → ℝ≥0 := ![0, u]
      have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hsu
      have hα := Finset.single_le_sum (f := fun β : Fin M ↦ ∑ k : Fin 1, reactionCostENN
        (cumulIntensity sys ω β (t k.succ) - cumulIntensity sys ω β (t k.castSucc))
        (ω.flux β (t k.succ) - ω.flux β (t k.castSucc)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ α)
      rw [← pdmpPartitionCost_def] at hα
      exact le_trans (by simpa [t] using hα) (hS 1 t rfl ht)
    · let t : Fin 3 → ℝ≥0 := ![0, s, u]
      have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        · exact pos_iff_ne_zero.mpr hs0
        · exact hsu
      have hα := Finset.single_le_sum (f := fun β : Fin M ↦ ∑ k : Fin 2, reactionCostENN
        (cumulIntensity sys ω β (t k.succ) - cumulIntensity sys ω β (t k.castSucc))
        (ω.flux β (t k.succ) - ω.flux β (t k.castSucc)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ α)
      rw [← pdmpPartitionCost_def, Fin.sum_univ_two] at hα
      exact ((le_add_of_nonneg_left zero_le).trans (by simpa [t] using hα)).trans (hS 2 t rfl ht)
  exact linear_le_reactionCostENN (sub_nonneg.mpr (cumulIntensity_mono sys ω α hsu.le))
    (cumulIntensity_sub_le sys ω α hsu.le) hB hC hcost_seg

private lemma flux_diff_le_of_increment_bound {y : MonotoneCadlagHalfLine} {K C η : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hη : 0 < η)
    (hinc : ∀ {s u : ℝ≥0}, s < u → ∀ {B : ℝ}, 0 < B →
      Real.log B * (y u - y s) - (K * B) * ((u : ℝ) - (s : ℝ)) ≤ C)
    {t t₀ : ℝ≥0} (ht : dist t t₀ < 1 / (K * Real.exp ((C + 1) / η) + 1)) :
    |y t - y t₀| < η := by
  let B : ℝ := Real.exp ((C + 1) / η)
  have hB : 0 < B := Real.exp_pos _
  have hlogB : Real.log B = (C + 1) / η := Real.log_exp _
  have hlogB_pos : 0 < Real.log B := by rw [hlogB]; positivity
  have hden_pos : 0 < K * B + 1 := by positivity
  let δ : ℝ := 1 / (K * B + 1)
  have hbound : ∀ {a b : ℝ≥0}, a < b → (b : ℝ) - (a : ℝ) < δ → y b - y a < η := by
    intro a b hab hdt
    have hKB_dt : (K * B) * ((b : ℝ) - (a : ℝ)) < 1 := by
      have h1 : (K * B) * ((b : ℝ) - (a : ℝ)) ≤ (K * B + 1) * ((b : ℝ) - (a : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab.le))
      have h2 : (K * B + 1) * ((b : ℝ) - (a : ℝ)) < (K * B + 1) * δ :=
        mul_lt_mul_of_pos_left hdt hden_pos
      have h3 : (K * B + 1) * δ = 1 := by dsimp only [δ]; field_simp [hden_pos.ne']
      linarith
    have hmul_lt : Real.log B * (y b - y a) < C + 1 := by linarith [hinc hab hB]
    have hdiv := (lt_div_iff₀' hlogB_pos).mpr hmul_lt
    have hrhs : (C + 1) / Real.log B = η := by
      rw [hlogB]; field_simp [hη.ne', (show 0 < C + 1 by linarith).ne']
    linarith
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (y.monotone hlt.le))]
    refine hbound hlt ?_
    rwa [NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le))] at ht
  · simpa using hη
  · rw [abs_of_nonneg (sub_nonneg.mpr (y.monotone hgt.le))]
    refine hbound hgt ?_
    rwa [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hgt.le))] at ht

private def cutMonotoneCadlagHalfLine (y : MonotoneCadlagHalfLine) (K : ℝ) (_ : 0 < K)
    (T : ℝ≥0) : MonotoneCadlagHalfLine where
  toSkorokhod :=
    let f : ℝ≥0 → ℝ := fun t ↦ (1 / K) * y (min t T) + max ((t : ℝ) - (T : ℝ)) 0
    have hcad_cut : IsCadlag (fun t : ℝ≥0 ↦ y (min t T)) := by
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · rcases lt_or_ge t T with htT | hTt
        · rw [ContinuousWithinAt, min_eq_left htT.le]
          exact (y.toSkorokhod.isRightContinuous t).congr' (by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT)] with s (hs : s < T)
            exact (congrArg y (min_eq_left hs.le)).symm)
        · exact tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
            exact (congrArg y
              ((min_eq_right (hTt.trans hs.le)).trans (min_eq_right hTt).symm)).symm)
      · rcases eq_zero_or_pos t with rfl | _
        · refine ⟨y (min 0 T), ?_⟩
          rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]; exact tendsto_bot
        · rcases le_or_gt t T with htT | hTt
          · obtain ⟨l, hl⟩ := y.toSkorokhod.isCadlag.tendsto_nhdsLT t
            exact ⟨l, hl.congr' (by
              filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
              exact (congrArg y (min_eq_left (hs.le.trans htT))).symm)⟩
          · exact ⟨y T, tendsto_const_nhds.congr' (by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hTt)] with s (hs : T < s)
              exact (congrArg y (min_eq_right hs.le)).symm)⟩
    have hcont_tail : Continuous fun t : ℝ≥0 ↦ max ((t : ℝ) - (T : ℝ)) 0 :=
      (NNReal.continuous_coe.sub continuous_const).max continuous_const
    ⟨f, (hcad_cut.const_smul (1 / K)).add hcont_tail.isCadlag⟩
  map_zero' := by simp [y.map_zero]
  monotone' s t hst := add_le_add
    (mul_le_mul_of_nonneg_left (y.monotone (min_le_min_right T hst)) (by positivity))
    (max_le_max (sub_le_sub_right (NNReal.coe_le_coe.mpr hst) _) le_rfl)

private lemma cutMonotoneCadlagHalfLine_apply (y : MonotoneCadlagHalfLine) {K : ℝ}
    (hK : 0 < K) (T t : ℝ≥0) :
    cutMonotoneCadlagHalfLine y K hK T t =
      (1 / K) * y (min t T) + max ((t : ℝ) - (T : ℝ)) 0 :=
  rfl

private lemma cutMonotoneCadlagHalfLine_apply_of_le (y : MonotoneCadlagHalfLine) {K : ℝ}
    (hK : 0 < K) {T t : ℝ≥0} (ht : t ≤ T) :
    cutMonotoneCadlagHalfLine y K hK T t = (1 / K) * y t := by
  rw [cutMonotoneCadlagHalfLine_apply, min_eq_left ht,
    max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr ht)), add_zero]

private lemma cut_seg_poissonEntropy_le_reactionCostENN {K Δ q lam : ℝ} (hK : 0 < K)
    (hΔ : 0 < Δ) (hq : 0 ≤ q) (hlam0 : 0 ≤ lam) (hlam : lam ≤ K * Δ) :
    ENNReal.ofReal (Δ * poissonEntropy ((q / K) / Δ)) ≤
      ENNReal.ofReal (1 / K) * reactionCostENN lam q + ENNReal.ofReal Δ := by
  let r : ℝ := (q / K) / Δ
  rcases le_or_gt r 1 with hr1 | hr1
  · have hpe : poissonEntropy r ≤ 1 := by
      rcases eq_or_lt_of_le (show 0 ≤ r by positivity) with h0 | hpos
      · simp [← h0]
      · rw [poissonEntropy_of_pos hpos]
        linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hr1)]
    exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hpe hΔ.le).trans_eq
      (mul_one Δ))).trans le_add_self
  · have hlam_exp : lam * (Real.exp (Real.log r) - 1) ≤ (K * Δ) * (r - 1) := by
      rw [Real.exp_log (zero_lt_one.trans hr1)]
      exact mul_le_mul_of_nonneg_right hlam (by linarith)
    have hcalc : Δ * poissonEntropy r =
        (1 / K) * (Real.log r * q - (K * Δ) * (r - 1)) := by
      rw [poissonEntropy_of_pos (zero_lt_one.trans hr1)]
      dsimp only [r]; field_simp [hK.ne', hΔ.ne']; ring
    have hreal_le : Δ * poissonEntropy r ≤
        (1 / K) * (Real.log r * q - lam * (Real.exp (Real.log r) - 1)) := by
      rw [hcalc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ENNReal.ofReal (Δ * poissonEntropy r)
        ≤ ENNReal.ofReal (1 / K) *
            ENNReal.ofReal (Real.log r * q - lam * (Real.exp (Real.log r) - 1)) :=
          (ENNReal.ofReal_le_ofReal hreal_le).trans_eq (ENNReal.ofReal_mul (by positivity))
      _ ≤ ENNReal.ofReal (1 / K) * reactionCostENN lam q := by
          gcongr; rw [reactionCostENN_eq_iSup_legendre hlam0 q]
          exact le_iSup_of_le (Real.log r) le_rfl
      _ ≤ ENNReal.ofReal (1 / K) * reactionCostENN lam q + ENNReal.ofReal Δ := le_self_add

private lemma poissonPartitionCost_cut_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) (α : Fin M) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      pdmpPartitionCost sys ω n t ≤ ENNReal.ofReal C)
    (N : ℕ) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      poissonPartitionCost (cutMonotoneCadlagHalfLine (ω.flux α) sys.rateBound
        sys.rateBound_pos ((N + 1 : ℕ) : ℝ≥0)) n t ≤
        ENNReal.ofReal (C / sys.rateBound + ((N + 1 : ℕ) : ℝ)) := by
  let K : ℝ := sys.rateBound; have hK : 0 < K := sys.rateBound_pos
  let T : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0); have hT_pos : 0 < T := by dsimp only [T]; positivity
  let y_cut := cutMonotoneCadlagHalfLine (ω.flux α) K hK T
  let term : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (((b : ℝ) - (a : ℝ)) *
    poissonEntropy ((y_cut b - y_cut a) / ((b : ℝ) - (a : ℝ))))
  let rhs : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (1 / K) *
    reactionCostENN (cumulIntensity sys ω α b - cumulIntensity sys ω α a)
      (ω.flux α b - ω.flux α a) + ENNReal.ofReal ((b : ℝ) - (a : ℝ))
  have hseg_le : ∀ {a b : ℝ≥0}, a < b → b ≤ T → term a b ≤ rhs a b := fun {a b} hab hbT ↦ by
    dsimp only [term, rhs]
    rw [cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK (hab.le.trans hbT),
      cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK hbT, ← mul_sub,
      show (1 / K * (ω.flux α b - ω.flux α a)) / ((b : ℝ) - (a : ℝ)) =
        ((ω.flux α b - ω.flux α a) / K) / ((b : ℝ) - (a : ℝ)) by ring]
    exact cut_seg_poissonEntropy_le_reactionCostENN hK (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab))
      (sub_nonneg.mpr ((ω.flux α).monotone hab.le))
      (sub_nonneg.mpr (cumulIntensity_mono sys ω α hab.le)) (cumulIntensity_sub_le sys ω α hab.le)
  have hseg_tail : ∀ {a b : ℝ≥0}, a < b → T ≤ a → term a b = 0 := fun {a b} hab hTa ↦ by
    have hdiff : y_cut b - y_cut a = (b : ℝ) - (a : ℝ) := by
      simp only [y_cut, cutMonotoneCadlagHalfLine_apply, min_eq_right (hTa.trans hab.le),
        min_eq_right hTa, max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hTa.trans hab.le))),
        max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hTa))]
      ring
    dsimp only [term]
    rw [hdiff, div_self (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)).ne',
      poissonEntropy_one, mul_zero, ENNReal.ofReal_zero]
  have hseg_straddle : ∀ {a b : ℝ≥0}, a < T → T < b → term a b ≤ rhs a T :=
    fun {a b} haT hTb ↦ by
      let Δ₁ : ℝ := (T : ℝ) - (a : ℝ); let Δ₂ : ℝ := (b : ℝ) - (T : ℝ); let Δ : ℝ :=
        (b : ℝ) - (a : ℝ)
      have hΔ₁ : 0 < Δ₁ := sub_pos.mpr (NNReal.coe_lt_coe.mpr haT)
      have hΔ₂ : 0 < Δ₂ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hTb)
      have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr (haT.trans hTb))
      have hdiff : y_cut b - y_cut a = (1 / K) * (ω.flux α T - ω.flux α a) + Δ₂ := by
        simp only [y_cut, cutMonotoneCadlagHalfLine_apply, min_eq_right hTb.le, min_eq_left haT.le,
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hTb.le)),
          max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr haT.le))]
        dsimp only [Δ₂]; ring
      have hconv_pt : (y_cut b - y_cut a) / Δ =
          (Δ₁ / Δ) * (((ω.flux α T - ω.flux α a) / K) / Δ₁) + (Δ₂ / Δ) * 1 := by
        rw [hdiff]; dsimp only [Δ₁, Δ₂, Δ] at hΔ₁ hΔ ⊢; field_simp [hΔ.ne', hΔ₁.ne']
      have hconv := convexOn_poissonEntropy.2
        (div_nonneg (div_nonneg (sub_nonneg.mpr ((ω.flux α).monotone haT.le)) hK.le) hΔ₁.le)
        zero_le_one (div_nonneg hΔ₁.le hΔ.le) (div_nonneg hΔ₂.le hΔ.le)
        (by dsimp only [Δ₁, Δ₂, Δ] at hΔ ⊢; field_simp [hΔ.ne']; ring)
      simp only [smul_eq_mul, poissonEntropy_one, mul_zero, add_zero] at hconv
      rw [← hconv_pt] at hconv
      have hmul : Δ * poissonEntropy ((y_cut b - y_cut a) / Δ) ≤
          Δ₁ * poissonEntropy (((ω.flux α T - ω.flux α a) / K) / Δ₁) := by
        have h1 := mul_le_mul_of_nonneg_left hconv hΔ.le
        have h2 : Δ * (Δ₁ / Δ * poissonEntropy (((ω.flux α T - ω.flux α a) / K) / Δ₁)) =
            Δ₁ * poissonEntropy (((ω.flux α T - ω.flux α a) / K) / Δ₁) := by field_simp [hΔ.ne']
        linarith
      exact (ENNReal.ofReal_le_ofReal hmul).trans (cut_seg_poissonEntropy_le_reactionCostENN hK hΔ₁
        (sub_nonneg.mpr ((ω.flux α).monotone haT.le))
        (sub_nonneg.mpr (cumulIntensity_mono sys ω α haT.le))
          (cumulIntensity_sub_le sys ω α haT.le))
  have hsum_bound : ∀ {m' : ℕ} {s : Fin (m' + 1) → ℝ≥0}, s 0 = 0 → StrictMono s →
      s (Fin.last m') ≤ T → ∑ j : Fin m', rhs (s j.castSucc) (s j.succ) ≤
        ENNReal.ofReal (C / K + ((N + 1 : ℕ) : ℝ)) := by
    intro m' s hs0 hs hsT
    have hRHS : ENNReal.ofReal (1 / K) * ENNReal.ofReal C + ENNReal.ofReal (T : ℝ) =
        ENNReal.ofReal (C / K + ((N + 1 : ℕ) : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) hC) (NNReal.coe_nonneg T)]
      congr 1; dsimp only [T]; push_cast; ring
    have hchan_cost : (∑ j : Fin m', reactionCostENN
        (cumulIntensity sys ω α (s j.succ) - cumulIntensity sys ω α (s j.castSucc))
        (ω.flux α (s j.succ) - ω.flux α (s j.castSucc))) ≤ ENNReal.ofReal C := by
      have hα := Finset.single_le_sum (f := fun β : Fin M ↦ ∑ k : Fin m', reactionCostENN
        (cumulIntensity sys ω β (s k.succ) - cumulIntensity sys ω β (s k.castSucc))
        (ω.flux β (s k.succ) - ω.flux β (s k.castSucc)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ α)
      rw [← pdmpPartitionCost_def] at hα
      exact hα.trans (hS m' s hs0 hs)
    dsimp only [rhs]
    rw [← hRHS, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left hchan_cost zero_le) ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hs Fin.castSucc_lt_succ).le)),
      sum_fin_succ_sub (fun i ↦ (s i : ℝ)), hs0, NNReal.coe_zero, sub_zero]
    exact ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hsT)
  intro n t ht0 ht
  rw [poissonPartitionCost_def]
  change (∑ k : Fin n, term (t k.castSucc) (t k.succ)) ≤ _
  rcases lt_or_ge (t (Fin.last n)) T with hlast_lt | hT_le_last
  · exact (Finset.sum_le_sum fun k _ ↦ hseg_le (ht Fin.castSucc_lt_succ)
      ((ht.monotone (Fin.le_last k.succ)).trans hlast_lt.le)).trans
      (hsum_bound ht0 ht hlast_lt.le)
  let S_lt : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ t i < T
  have h0_mem : (0 : Fin (n + 1)) ∈ S_lt :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.symm ▸ hT_pos⟩
  let i_max : Fin (n + 1) := S_lt.max' ⟨0, h0_mem⟩
  have hi_max_lt : t i_max < T := (Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨0, h0_mem⟩)).2
  have hi_ne_last : i_max ≠ Fin.last n := fun h ↦ not_lt_of_ge hT_le_last (h ▸ hi_max_lt)
  let k₀ : Fin n := i_max.castPred hi_ne_last
  have hk₀_cast : k₀.castSucc = i_max := Fin.castSucc_castPred i_max hi_ne_last
  have hk₀_succ_ge : T ≤ t k₀.succ := by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (Finset.le_max' S_lt k₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hlt⟩))
      (by change i_max < k₀.succ; rw [← hk₀_cast]; exact Fin.castSucc_lt_succ)
  let m' : ℕ := k₀.1 + 1
  let s : Fin (m' + 1) → ℝ≥0 := fun j ↦ if hj : j.1 ≤ k₀.1 then t ⟨j.1, by omega⟩ else T
  have hs0 : s 0 = 0 := by simpa [s, Nat.zero_le k₀.1] using ht0
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    by_cases hj : j.1 + 1 ≤ k₀.1
    · simp only [s, Fin.val_castSucc, Fin.val_succ, show j.1 ≤ k₀.1 by omega, hj, ↓reduceDIte]
      exact ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    · have hj_eq : j.1 = k₀.1 := by omega
      simp only [s, Fin.val_castSucc, Fin.val_succ, hj_eq.le, hj, ↓reduceDIte]
      rw [show (⟨j.1, by omega⟩ : Fin (n + 1)) = k₀.castSucc from Fin.ext hj_eq, hk₀_cast]
      exact hi_max_lt
  have hs_last : s (Fin.last m') = T := by
    simp [s, show ¬ (m' ≤ k₀.1) by dsimp only [m']; omega]
  have hsplit_sum : (∑ k : Fin n, term (t k.castSucc) (t k.succ)) =
      ∑ k ∈ Finset.univ.filter fun k : Fin n ↦ k.1 ≤ k₀.1, term (t k.castSucc) (t k.succ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
    exact hseg_tail (ht Fin.castSucc_lt_succ)
      (hk₀_succ_ge.trans (ht.monotone (Fin.succ_le_castSucc_iff.mpr hk)))
  let e : Fin m' → Fin n := fun j ↦ ⟨j.1, by omega⟩
  have he_inj : Function.Injective e :=
    fun _ _ h ↦ Fin.ext (by simpa [e] using congrArg Fin.val h)
  have he_img : Finset.image e Finset.univ = Finset.univ.filter fun k : Fin n ↦ k.1 ≤ k₀.1 := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, e, m']
    exact ⟨by rintro ⟨j, rfl⟩; exact Nat.lt_succ_iff.mp j.2,
      fun hk ↦ ⟨⟨k.1, Nat.lt_succ_of_le hk⟩, rfl⟩⟩
  have hterm_s : ∀ j : Fin m', term (t (e j).castSucc) (t (e j).succ) ≤
      rhs (s j.castSucc) (s j.succ) := fun j ↦ by
    have hj_le : j.1 ≤ k₀.1 := Nat.lt_succ_iff.mp j.2
    rw [show s j.castSucc = t (e j).castSucc by simp [s, hj_le, e]]
    rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
    · rw [show s j.succ = t (e j).succ by simp [s, hj_lt, e]]
      exact hseg_le (ht Fin.castSucc_lt_succ)
        ((ht.monotone (hk₀_cast ▸ Fin.le_iff_val_le_val.mpr hj_lt)).trans hi_max_lt.le)
    · rw [show s j.succ = T by simp [s, show ¬ (j.1 + 1 ≤ k₀.1) by omega],
        show e j = k₀ from Fin.ext hj_eq]
      rcases eq_or_lt_of_le hk₀_succ_ge with hT_eq | hT_lt
      · rw [← hT_eq]; exact hseg_le (hT_eq ▸ ht Fin.castSucc_lt_succ) le_rfl
      · exact hseg_straddle (hk₀_cast ▸ hi_max_lt) hT_lt
  calc ∑ k : Fin n, term (t k.castSucc) (t k.succ)
      = ∑ j : Fin m', term (t (e j).castSucc) (t (e j).succ) := by
        rw [hsplit_sum, ← he_img, Finset.sum_image fun a _ b _ h ↦ he_inj h]
    _ ≤ _ := (Finset.sum_le_sum fun j _ ↦ hterm_s j).trans (hsum_bound hs0 hs_mono hs_last.le)

private lemma exists_hasLocallyIntegrableDeriv_of_partition_le {M d m : ℕ}
    (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      pdmpPartitionCost sys ω n t ≤ ENNReal.ofReal C) (α : Fin M) :
    ∃ zdot : ℝ → ℝ, HasLocallyIntegrableDeriv (ω.flux α) zdot := by
  let K : ℝ := sys.rateBound; have hK : 0 < K := sys.rateBound_pos
  have hex_cut : ∀ N : ℕ, ∃ g : ℝ → ℝ, HasLocallyIntegrableDeriv
      (cutMonotoneCadlagHalfLine (ω.flux α) K hK ((N + 1 : ℕ) : ℝ≥0)) g := fun N ↦ by
    have hrate_lt : poissonRateOne
        (cutMonotoneCadlagHalfLine (ω.flux α) K hK ((N + 1 : ℕ) : ℝ≥0)) < ⊤ := by
      rw [poissonRateOne_eq_iSup_partition]
      exact (iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht0 ↦ iSup_le fun ht ↦
        poissonPartitionCost_cut_le sys ω α hC hS N n t ht0 ht).trans_lt ENNReal.ofReal_lt_top
    rw [poissonRateOne_def] at hrate_lt
    obtain ⟨g, h1⟩ := iInf_lt_iff.mp hrate_lt; exact ⟨g, (iInf_lt_iff.mp h1).1⟩
  choose g hg using hex_cut
  let zdot : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else K * g ⌊s⌋₊ s
  have hloc_zdot : LocallyIntegrable zdot volume := fun x ↦ by
    let M₀ : ℕ := ⌊max (x + 1) 0⌋₊ + 1
    refine ⟨Set.Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    let S_fn : ℝ → ℝ := fun s ↦ ∑ n ∈ Finset.range M₀,
      (Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)).indicator (fun r ↦ K * g n r) s
    have hint_S : IntegrableOn S_fn (Set.Ioc (x - 1) (x + 1)) volume :=
      MeasureTheory.integrable_finsetSum _ fun n _ ↦ (((hg n).2.1.integrableOn_isCompact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self |>.const_mul K).indicator measurableSet_Ioc
    have hae_eq : ∀ᵐ s ∂volume.restrict (Set.Ioc (x - 1) (x + 1)), S_fn s = zdot s := by
      have hnot_int : ∀ᵐ s : ℝ ∂volume, ∀ n : ℕ, s ≠ (n : ℝ) :=
        ae_all_iff.mpr fun n ↦ by simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hnot_int] with s hs_ne hs_ioc
      have hM0_gt : x + 1 < (M₀ : ℝ) := by
        have := Nat.lt_floor_add_one (max (x + 1) 0)
        push_cast [M₀] at this ⊢; linarith [le_max_left (x + 1) 0]
      rcases le_or_gt s 0 with hs0 | hs0
      · dsimp only [zdot, S_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
        exact Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem
          (fun hm ↦ by linarith [hm.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) _
      · dsimp only [zdot, S_fn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs0)]
        have hk_lt : ⌊s⌋₊ < M₀ := by
          exact_mod_cast (Nat.floor_le hs0.le).trans_lt (hs_ioc.2.trans_lt hM0_gt)
        have hs_ioc_k : s ∈ Set.Ioc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ + 1 : ℕ) : ℝ) :=
          ⟨lt_of_le_of_ne (Nat.floor_le hs0.le) (hs_ne ⌊s⌋₊).symm,
            (by exact_mod_cast Nat.lt_floor_add_one s : s < ((⌊s⌋₊ + 1 : ℕ) : ℝ)).le⟩
        refine (Finset.sum_eq_single_of_mem ⌊s⌋₊ (Finset.mem_range.mpr hk_lt) ?_).trans
          (Set.indicator_of_mem hs_ioc_k _)
        intro n _ hnk
        refine Set.indicator_of_notMem (fun hmem ↦ hnk ?_) _
        exact ((Nat.floor_eq_iff hs0.le).mpr ⟨hmem.1.le, lt_of_le_of_ne
          (by exact_mod_cast hmem.2) (fun heq ↦ hs_ne (n + 1) (by push_cast; exact heq))⟩).symm
    exact hint_S.congr hae_eq
  refine ⟨zdot, ?_, hloc_zdot, fun t ↦ ?_⟩
  · refine Measurable.ite measurableSet_Iic measurable_const (measurable_const.mul fun A hA ↦ ?_)
    have hpre : (fun s : ℝ ↦ g ⌊s⌋₊ s) ⁻¹' A =
        ⋃ n : ℕ, ((fun s : ℝ ↦ ⌊s⌋₊) ⁻¹' {n}) ∩ ((g n) ⁻¹' A) := by ext s; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      ((Nat.measurable_floor (R := ℝ)) (measurableSet_singleton n)).inter ((hg n).1 hA)
  · rw [(ω.flux α).map_zero, zero_add]
    have hpiece : ∀ (n : ℕ) {a b : ℝ≥0}, (n : ℝ≥0) ≤ a → a ≤ b → b ≤ ((n + 1 : ℕ) : ℝ≥0) →
        ∫ s in (a : ℝ)..(b : ℝ), zdot s = ω.flux α b - ω.flux α a := fun n a b hna hab hb1 ↦ by
      have ha_nn : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast hna
      have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      have hb1_r : (b : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hb1
      have hcongr : ∫ s in (a : ℝ)..(b : ℝ), zdot s = ∫ s in (a : ℝ)..(b : ℝ), K * g n s := by
        rw [intervalIntegral.integral_of_le hab_r, intervalIntegral.integral_of_le hab_r]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ ((n + 1 : ℕ) : ℝ) by
          simp [ae_iff, measure_singleton]] with s hs_ne hs_ioc
        have hs_pos : 0 < s := ((Nat.cast_nonneg n).trans ha_nn).trans_lt hs_ioc.1
        have hfloor : ⌊s⌋₊ = n := (Nat.floor_eq_iff hs_pos.le).mpr
          ⟨ha_nn.trans hs_ioc.1.le, by exact_mod_cast lt_of_le_of_ne (hs_ioc.2.trans hb1_r) hs_ne⟩
        dsimp only [zdot]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs_pos), hfloor]
      have hg_diff : ∫ s in (a : ℝ)..(b : ℝ), K * g n s = ω.flux α b - ω.flux α a := by
        rw [intervalIntegral.integral_const_mul]
        have hint_g : ∀ x y : ℝ, IntervalIntegrable (g n) volume x y := fun x y ↦
          ((hg n).2.1.integrableOn_isCompact (isCompact_uIcc (a := x) (b := y))).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_g 0 a) (hint_g a b)
        have hfa := (hg n).2.2 a; have hfb := (hg n).2.2 b
        rw [cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK (hab.trans hb1),
          cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK (zero_le : (0 : ℝ≥0) ≤ _),
          (ω.flux α).map_zero, mul_zero] at hfa
        rw [cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK hb1,
          cutMonotoneCadlagHalfLine_apply_of_le (ω.flux α) hK (zero_le : (0 : ℝ≥0) ≤ _),
          (ω.flux α).map_zero, mul_zero] at hfb
        have hInt : ∫ s in (a : ℝ)..(b : ℝ), g n s = (1 / K) * (ω.flux α b - ω.flux α a) := by
          linarith
        rw [hInt]; field_simp [hK.ne']
      exact hcongr.trans hg_diff
    have hint_z : ∀ x y : ℝ, IntervalIntegrable zdot volume x y := fun x y ↦
      (hloc_zdot.integrableOn_isCompact (isCompact_uIcc (a := x) (b := y))).intervalIntegrable
    have hnat_int : ∀ m : ℕ, ∫ s in (0 : ℝ)..(m : ℝ), zdot s = ω.flux α (m : ℝ≥0) := by
      intro m; induction m with
      | zero => simp [(ω.flux α).map_zero]
      | succ k ih =>
        have hpk := hpiece k (a := (k : ℝ≥0)) (b := ((k + 1 : ℕ) : ℝ≥0)) le_rfl
          (by exact_mod_cast Nat.le_succ k) le_rfl
        simp only [NNReal.coe_natCast] at hpk
        rw [Nat.cast_succ, ← show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 from Nat.cast_succ k,
          ← intervalIntegral.integral_add_adjacent_intervals (hint_z 0 k)
            (hint_z k ((k + 1 : ℕ) : ℝ)), ih, hpk]; ring
    let k : ℕ := ⌊(t : ℝ)⌋₊
    have hkt : (k : ℝ≥0) ≤ t := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.floor_le (NNReal.coe_nonneg t)
    have htk1 : t ≤ ((k + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    have hpk := hpiece k le_rfl hkt htk1; simp only [NNReal.coe_natCast] at hpk
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_z 0 k) (hint_z k t),
      hnat_int k, hpk]; ring

private lemma lsc_le_liminf_of_tendsto {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    f x ≤ Filter.liminf (fun n ↦ f (u n)) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc ↦ Filter.le_liminf_of_le (by isBoundedDefault)
    ((hu.eventually ((lowerSemicontinuous_iff_isOpen_preimage.mp hf c).mem_nhds hc)).mono
      fun _ h ↦ h.le)

private lemma tendsto_slope_straddle' {F : ℝ → ℝ} {f' r : ℝ} (hF : HasDerivAt F f' r)
    {a b : ℕ → ℝ} (ha_le : ∀ n, a n ≤ r) (hb_gt : ∀ n, r < b n)
    (ha_lim : Tendsto a atTop (𝓝 r)) (hb_lim : Tendsto b atTop (𝓝 r)) :
    Tendsto (fun n ↦ (F (b n) - F (a n)) / (b n - a n)) atTop (𝓝 f') := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hF.tendsto_slope_zero ε hε))
  filter_upwards [Metric.tendsto_nhds.mp ha_lim δ hδ,
    Metric.tendsto_nhds.mp hb_lim δ hδ] with n ha_d hb_d
  have hba_pos : 0 < b n - a n := sub_pos.mpr ((ha_le n).trans_lt (hb_gt n))
  have hbr_pos : 0 < b n - r := sub_pos.mpr (hb_gt n)
  have hb_slope : |(F (b n) - F r) / (b n - r) - f'| < ε := by
    have h := hball (by simpa [Real.dist_eq] using hb_d) (sub_ne_zero.mpr (hb_gt n).ne')
    rwa [add_sub_cancel, smul_eq_mul, inv_mul_eq_div, Real.dist_eq] at h
  rcases eq_or_lt_of_le (ha_le n) with ha_eq | ha_lt
  · rwa [ha_eq]
  · have hra_pos : 0 < r - a n := sub_pos.mpr ha_lt
    have ha_slope' : |(F r - F (a n)) / (r - a n) - f'| < ε := by
      have h := hball (by simpa [Real.dist_eq] using ha_d) (sub_ne_zero.mpr ha_lt.ne)
      rw [add_sub_cancel, smul_eq_mul, inv_mul_eq_div, Real.dist_eq,
        show (F (a n) - F r) / (a n - r) = (F r - F (a n)) / (r - a n) by
          rw [← neg_sub (F r) (F (a n)), ← neg_sub r (a n), neg_div_neg_eq]] at h
      exact h
    let w₁ : ℝ := (b n - r) / (b n - a n); let w₂ : ℝ := (r - a n) / (b n - a n)
    have hw₁ : 0 < w₁ := div_pos hbr_pos hba_pos
    have hw₂ : 0 ≤ w₂ := div_nonneg hra_pos.le hba_pos.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]; rw [← add_div, sub_add_sub_cancel, div_self hba_pos.ne']
    rw [Real.dist_eq, show (F (b n) - F (a n)) / (b n - a n) - f' =
      w₁ * ((F (b n) - F r) / (b n - r) - f') + w₂ * ((F r - F (a n)) / (r - a n) - f') by
        dsimp only [w₁, w₂]; field_simp [hba_pos.ne', hbr_pos.ne', hra_pos.ne']; ring]
    calc |w₁ * ((F (b n) - F r) / (b n - r) - f') + w₂ * ((F r - F (a n)) / (r - a n) - f')|
        ≤ w₁ * |(F (b n) - F r) / (b n - r) - f'| +
            w₂ * |(F r - F (a n)) / (r - a n) - f'| :=
          (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg hw₁.le, abs_of_nonneg hw₂])
      _ < w₁ * ε + w₂ * ε := by
          linarith [mul_lt_mul_of_pos_left hb_slope hw₁, mul_le_mul_of_nonneg_left ha_slope'.le hw₂]
      _ = ε := by rw [← add_mul, hw_sum, one_mul]

private lemma lintegral_pdmpRate_le_of_partition_bound {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) {zdot : Fin M → ℝ → ℝ}
    (hzdot : ∀ α, HasLocallyIntegrableDeriv (ω.flux α) (zdot α)) {S : ℝ≥0∞}
    (hS : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      pdmpPartitionCost sys ω n t ≤ S) :
    (∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
      reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
        (zdot α r)) ≤ S := by
  let dyadStep : ℕ → ℝ := fun N ↦ 1 / (2 : ℝ) ^ (N + 1)
  have hstep_pos : ∀ N : ℕ, 0 < dyadStep N := fun N ↦ by dsimp only [dyadStep]; positivity
  let dyadPt : ℕ → ℕ → ℝ≥0 := fun N k ↦
    ⟨(k : ℝ) * dyadStep N, mul_nonneg (Nat.cast_nonneg k) (hstep_pos N).le⟩
  let cellCost : Fin M → ℕ → ℕ → ℝ≥0∞ := fun α N k ↦ reactionCostENN
    ((cumulIntensity sys ω α (dyadPt N (k + 1)) - cumulIntensity sys ω α (dyadPt N k)) / dyadStep N)
    ((ω.flux α (dyadPt N (k + 1)) - ω.flux α (dyadPt N k)) / dyadStep N)
  let g : Fin M → ℕ → ℝ → ℝ≥0∞ := fun α N r ↦
    if 0 < r ∧ r < ((N + 1 : ℕ) : ℝ) then cellCost α N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ else 0
  have hg_meas : ∀ α N, Measurable (g α N) := fun α N ↦
    Measurable.ite measurableSet_Ioo ((measurable_from_nat (f := cellCost α N)).comp
      (Nat.measurable_floor.comp (measurable_id.mul measurable_const))) measurable_const
  have hg_sum_int : ∀ N : ℕ, (∫⁻ r in Set.Ioi (0 : ℝ), ∑ α : Fin M, g α N r) ≤ S := fun N ↦ by
    let nN : ℕ := (N + 1) * 2 ^ (N + 1); let tN : Fin (nN + 1) → ℝ≥0 := fun i ↦ dyadPt N i
    have htN0 : tN 0 = 0 := by ext; change ((0 : ℕ) : ℝ) * dyadStep N = 0; simp
    have htN_mono : StrictMono tN := fun _ _ hij ↦
      NNReal.coe_lt_coe.mp (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (hstep_pos N))
    have htN_last : (tN (Fin.last nN) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      change ((nN : ℕ) : ℝ) * dyadStep N = ((N + 1 : ℕ) : ℝ); dsimp only [nN, dyadStep]
      push_cast; field_simp [(show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity).ne']
    have hunion_eq : Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
        ⋃ i ∈ (Finset.univ : Finset (Fin nN)), Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ) := by
      ext r; simp only [Set.mem_Ioc, Finset.mem_univ, Set.mem_iUnion, exists_true_left]
      constructor
      · rintro ⟨_, hrN⟩
        let S_ge : Finset (Fin (nN + 1)) := Finset.univ.filter fun j ↦ r ≤ (tN j : ℝ)
        have hlast_mem : Fin.last nN ∈ S_ge :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htN_last ▸ hrN⟩
        let jmin : Fin (nN + 1) := S_ge.min' ⟨Fin.last nN, hlast_mem⟩
        have hjmin_ge : r ≤ (tN jmin : ℝ) :=
          (Finset.mem_filter.mp (Finset.min'_mem S_ge ⟨Fin.last nN, hlast_mem⟩)).2
        have hjmin_ne0 : jmin ≠ 0 :=
          fun h0 ↦ by rw [h0, htN0, NNReal.coe_zero] at hjmin_ge; linarith
        let i : Fin nN := jmin.pred hjmin_ne0
        have hi_succ : i.succ = jmin := Fin.succ_pred jmin hjmin_ne0
        have hi_cast_lt : (tN i.castSucc : ℝ) < r := by
          by_contra hnot; push Not at hnot
          exact not_lt_of_ge (Finset.min'_le S_ge i.castSucc
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
            (hi_succ ▸ Fin.castSucc_lt_succ : i.castSucc < jmin)
        exact ⟨i, hi_cast_lt, hi_succ ▸ hjmin_ge⟩
      · rintro ⟨i, hr1, hr2⟩
        exact ⟨(NNReal.coe_nonneg _).trans_lt hr1,
          hr2.trans (htN_last ▸ NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.le_last i.succ)))⟩
    have hchan : ∀ α : Fin M, (∫⁻ r in Set.Ioi (0 : ℝ), g α N r) =
        ∑ i : Fin nN, reactionCostENN
          (cumulIntensity sys ω α (tN i.succ) - cumulIntensity sys ω α (tN i.castSucc))
          (ω.flux α (tN i.succ) - ω.flux α (tN i.castSucc)) := fun α ↦ by
      have hioi_eq : (∫⁻ r in Set.Ioi (0 : ℝ), g α N r) =
          ∫⁻ r in Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ), g α N r := by
        symm
        rw [← Set.inter_eq_left.mpr (Set.Ioc_subset_Ioi_self :
          Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) ⊆ Set.Ioi 0),
          ← setLIntegral_indicator measurableSet_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 ↦ ?_
        by_cases hmem : r ∈ Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ)
        · exact Set.indicator_of_mem hmem _
        · rw [Set.indicator_of_notMem hmem]; symm; dsimp only [g]
          exact ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ (hmem ⟨hr0, hlt.le⟩).elim
      have hpiece : ∀ i : Fin nN,
          (∫⁻ r in Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g α N r) =
            reactionCostENN
              (cumulIntensity sys ω α (tN i.succ) - cumulIntensity sys ω α (tN i.castSucc))
              (ω.flux α (tN i.succ) - ω.flux α (tN i.castSucc)) := fun i ↦ by
        have hae_ioo : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ)),
            g α N r = cellCost α N i := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [show ∀ᵐ r : ℝ, r ≠ (tN i.succ : ℝ) by simp [ae_iff, measure_singleton]]
            with r hr_ne hmem
          have hr_lt_succ : r < (tN i.succ : ℝ) := lt_of_le_of_ne hmem.2 hr_ne
          have hr_pos : 0 < r := (NNReal.coe_nonneg _).trans_lt hmem.1
          have hr_lt_N : r < ((N + 1 : ℕ) : ℝ) := hr_lt_succ.trans_le
            (htN_last ▸ NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.le_last _)))
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
          have hfloor : ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ = (i : ℕ) := by
            rw [Nat.floor_eq_iff (by positivity)]
            have h1 : (tN i.castSucc : ℝ) * (2 : ℝ) ^ (N + 1) = (i : ℝ) := by
              change ((i.castSucc : ℕ) : ℝ) * dyadStep N * (2 : ℝ) ^ (N + 1) = (i : ℝ)
              simp only [dyadStep, Fin.val_castSucc]; field_simp [hpow.ne']
            have h2 : (tN i.succ : ℝ) * (2 : ℝ) ^ (N + 1) = ((i : ℕ) + 1 : ℝ) := by
              change ((i.succ : ℕ) : ℝ) * dyadStep N * (2 : ℝ) ^ (N + 1) = ((i : ℕ) + 1 : ℝ)
              simp only [dyadStep, Fin.val_succ]; push_cast; field_simp [hpow.ne']
            exact ⟨by linarith [mul_le_mul_of_nonneg_right hmem.1.le hpow.le],
              by linarith [mul_lt_mul_of_pos_right hr_lt_succ hpow]⟩
          simp only [g, hr_pos, hr_lt_N, and_self, ↓reduceIte, hfloor]
        rw [lintegral_congr_ae hae_ioo, lintegral_const,
          Measure.restrict_apply_univ, Real.volume_Ioc]
        have hdiff_eq : (tN i.succ : ℝ) - (tN i.castSucc : ℝ) = dyadStep N := by
          change ((i.succ : ℕ) : ℝ) * dyadStep N - ((i.castSucc : ℕ) : ℝ) * dyadStep N = _
          simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
        have hΛ_div_nn : 0 ≤ (cumulIntensity sys ω α (tN i.succ) -
            cumulIntensity sys ω α (tN i.castSucc)) / dyadStep N :=
          div_nonneg (sub_nonneg.mpr
            (cumulIntensity_mono sys ω α (htN_mono Fin.castSucc_lt_succ).le)) (hstep_pos N).le
        have hsucc_pt : tN i.succ = dyadPt N (i + 1) := rfl
        have hcast_pt : tN i.castSucc = dyadPt N i := rfl
        dsimp only [cellCost]
        rw [← hsucc_pt, ← hcast_pt, hdiff_eq, mul_comm,
          ← reactionCostENN_smul_pos (hstep_pos N) hΛ_div_nn,
          mul_div_cancel₀ _ (hstep_pos N).ne', mul_div_cancel₀ _ (hstep_pos N).ne']
      calc (∫⁻ r in Set.Ioi (0 : ℝ), g α N r)
          = ∫⁻ r in ⋃ i ∈ (Finset.univ : Finset (Fin nN)),
              Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g α N r := by rw [hioi_eq, hunion_eq]
        _ = ∑ i ∈ (Finset.univ : Finset (Fin nN)),
              ∫⁻ r in Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g α N r :=
            lintegral_biUnion_finset
              (fun i _ j _ hij ↦ pairwise_disjoint_Ioc_of_strictMono htN_mono hij)
              (fun _ _ ↦ measurableSet_Ioc) _
        _ = _ := Finset.sum_congr rfl fun i _ ↦ hpiece i
    calc (∫⁻ r in Set.Ioi (0 : ℝ), ∑ α : Fin M, g α N r)
        = ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ), g α N r :=
          lintegral_finsetSum Finset.univ fun α _ ↦ hg_meas α N
      _ = pdmpPartitionCost sys ω nN tN := by
          rw [pdmpPartitionCost_def]; exact Finset.sum_congr rfl fun α _ ↦ hchan α
      _ ≤ S := hS nN tN htN0 htN_mono
  have hconc_ae := ae_continuousAt_toNNReal_of_isCadlag ω.conc
  have hderiv_all : ∀ᵐ r : ℝ ∂volume,
      ∀ α : Fin M, ∀ c : ℝ, HasDerivAt (fun x ↦ ∫ s in c..x, zdot α s) (zdot α r) r :=
    ae_all_iff.mpr fun α ↦ LocallyIntegrable.ae_hasDerivAt_integral (hzdot α).2.1
  have hae_lim : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), (∑ α : Fin M,
      reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
        (zdot α r)) ≤ Filter.liminf (fun N ↦ ∑ α : Fin M, g α N r) atTop := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hderiv_all, hconc_ae] with r hr_deriv hr_conc hr0
    refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
      (ENNReal.sum_liminf_le_liminf_sum Finset.univ (fun α N ↦ g α N r))
    let a : ℕ → ℝ := fun N ↦ (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ : ℝ) * dyadStep N
    let b : ℕ → ℝ := fun N ↦ ((⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1 : ℕ) : ℝ) * dyadStep N
    have hpow_pos : ∀ N : ℕ, (0 : ℝ) < (2 : ℝ) ^ (N + 1) := fun N ↦ by positivity
    have ha_le : ∀ N : ℕ, a N ≤ r := fun N ↦ by
      dsimp only [a, dyadStep]; rw [mul_one_div, div_le_iff₀ (hpow_pos N)]
      exact Nat.floor_le (mul_nonneg hr0.le (hpow_pos N).le)
    have hb_gt : ∀ N : ℕ, r < b N := fun N ↦ by
      dsimp only [b, dyadStep]; rw [mul_one_div, lt_div_iff₀ (hpow_pos N)]
      exact_mod_cast Nat.lt_floor_add_one (r * (2 : ℝ) ^ (N + 1))
    have hb_sub_a : ∀ N : ℕ, b N - a N = dyadStep N :=
      fun N ↦ by dsimp only [a, b]; push_cast; ring
    have hstep_lim : Tendsto dyadStep atTop (𝓝 0) := by
      rw [show dyadStep = fun N : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ N) by
        ext N; simp only [dyadStep, pow_succ, one_div, inv_pow]; ring]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
    have hb_lim : Tendsto b atTop (𝓝 r) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add hstep_lim)
      (fun N ↦ (hb_gt N).le) (fun N ↦ by linarith [ha_le N, hb_sub_a N])
    have ha_lim : Tendsto a atTop (𝓝 r) := by
      rw [show a = fun N ↦ b N - dyadStep N from funext fun N ↦ by linarith [hb_sub_a N]]
      simpa using hb_lim.sub hstep_lim
    let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, zdot α s
    let lam_fn : ℝ → ℝ := fun s ↦
      sys.rate α (ω.conc (Real.toNNReal s)) (ω.slow (Real.toNNReal s))
    have hcont_lam : ContinuousAt lam_fn r := (continuous_rate_prod sys α).continuousAt.comp
      (((hr_conc hr0).comp continuous_real_toNNReal.continuousAt).prodMk
        (ω.slow.continuous.comp continuous_real_toNNReal).continuousAt)
    have hmeas_lam : StronglyMeasurableAtFilter lam_fn (𝓝 r) :=
      ((continuous_rate_prod sys α).comp_stronglyMeasurable
        (((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
          ω.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable).prodMk
          (ω.slow.continuous.stronglyMeasurable.comp_measurable
            continuous_real_toNNReal.measurable))).stronglyMeasurableAtFilter
    have hlsc_pair := lsc_le_liminf_of_tendsto lowerSemicontinuous_reactionCostENN
      ((tendsto_slope_straddle' (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_rate_along sys ω α 0 r) hmeas_lam hcont_lam)
        ha_le hb_gt ha_lim hb_lim).prodMk_nhds
        (tendsto_slope_straddle' (hr_deriv α 0) ha_le hb_gt ha_lim hb_lim))
    have hev_eq : ∀ᶠ N in atTop, g α N r = reactionCostENN
        (((∫ s in (0 : ℝ)..(b N), lam_fn s) - (∫ s in (0 : ℝ)..(a N), lam_fn s)) / (b N - a N))
        ((F (b N) - F (a N)) / (b N - a N)) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt r
      refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hcond : 0 < r ∧ r < ((N + 1 : ℕ) : ℝ) :=
        ⟨hr0, hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)⟩
      have hg_eq : g α N r = cellCost α N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ :=
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h
      have hΛ_diff : cumulIntensity sys ω α (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1)) -
          cumulIntensity sys ω α (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊) =
          (∫ s in (0 : ℝ)..(b N), lam_fn s) - (∫ s in (0 : ℝ)..(a N), lam_fn s) := by
        rw [cumulIntensity_def, cumulIntensity_def]; rfl
      have hz_diff : ω.flux α (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1)) -
          ω.flux α (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊) = F (b N) - F (a N) := by
        have h1 := (hzdot α).2.2 (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1))
        have h2 := (hzdot α).2.2 (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊)
        have hb_coe : (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1) : ℝ) = b N := rfl
        have ha_coe : (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ : ℝ) = a N := rfl
        rw [hb_coe] at h1; rw [ha_coe] at h2; dsimp only [F]; linarith
      rw [hg_eq]; dsimp only [cellCost]; rw [hΛ_diff, hz_diff, hb_sub_a N]
    exact hlsc_pair.trans_eq (Filter.liminf_congr hev_eq).symm
  have hsum_lint :
      (∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∑ α : Fin M,
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r) := by
    refine (lintegral_finsetSum Finset.univ fun α _ ↦ ?_).symm
    have hconc_meas : Measurable ω.conc :=
      (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
        ω.conc.isRightContinuous).measurable
    exact lowerSemicontinuous_reactionCostENN.measurable.comp
      (((continuous_rate_prod sys α).measurable.comp
        ((hconc_meas.comp continuous_real_toNNReal.measurable).prodMk
          (ω.slow.continuous.measurable.comp continuous_real_toNNReal.measurable))).prodMk
        (hzdot α).1)
  calc (∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r))
      = ∫⁻ r in Set.Ioi (0 : ℝ), ∑ α : Fin M,
          reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
            (zdot α r) := hsum_lint
    _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), Filter.liminf (fun N ↦ ∑ α : Fin M, g α N r) atTop :=
        lintegral_mono_ae hae_lim
    _ ≤ Filter.liminf (fun N ↦ ∫⁻ r in Set.Ioi (0 : ℝ), ∑ α : Fin M, g α N r) atTop :=
        MeasureTheory.lintegral_liminf_le
          fun N ↦ Finset.measurable_sum Finset.univ fun α _ ↦ hg_meas α N
    _ ≤ S := Filter.liminf_le_of_frequently_le' (Eventually.of_forall hg_sum_int).frequently

/-- **Partition variational representation of $\mathcal{J}$**: for every trajectory
$\omega \in \Upsilon$,
$$\mathcal{J}(\omega) = \sup_{0 = t_0 < t_1 < \dots < t_n}
  \sum_{\alpha \in \mathscr{R}} \sum_{k=0}^{n-1} L_{\Lambda_\alpha(\omega, t_{k+1}) -
    \Lambda_\alpha(\omega, t_k)}(z_\alpha(t_{k+1}) - z_\alpha(t_k)).$$ -/
theorem pdmpRate_eq_iSup_partition {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) :
    pdmpRate sys ω =
      ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t),
        pdmpPartitionCost sys ω n t := by
  let S : ℝ≥0∞ :=
    ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t),
      pdmpPartitionCost sys ω n t
  refine le_antisymm ?_
    (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ht0 ↦ iSup_le fun ht ↦
      pdmpPartitionCost_le_pdmpRate sys ω ht0 ht)
  by_cases hS_top : S = ⊤
  · change pdmpRate sys ω ≤ S; rw [hS_top]; exact le_top
  · let C : ℝ := S.toReal
    have hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
        pdmpPartitionCost sys ω n t ≤ ENNReal.ofReal C := fun n t ht0 ht ↦ by
      rw [ENNReal.ofReal_toReal hS_top]
      exact le_iSup₂_of_le n t (le_iSup₂_of_le ht0 ht le_rfl)
    choose zdot hzdot using fun α : Fin M ↦
      exists_hasLocallyIntegrableDeriv_of_partition_le sys ω ENNReal.toReal_nonneg hpart α
    exact (iInf₂_le zdot hzdot).trans (lintegral_pdmpRate_le_of_partition_bound sys ω hzdot
      fun n t ht0 ht ↦ le_iSup₂_of_le n t (le_iSup₂_of_le ht0 ht le_rfl))

/-! ### 2. Finite-Horizon Truncation `pdmpRateUpTo` and Localization -/

/-- Finite-horizon truncated PDMP rate functional $\mathcal{J}_T(\omega)$, taking the supremum of
`pdmpPartitionCost sys ω n t` over partitions $0 = t_0 < t_1 < \dots < t_n < T$. -/
def pdmpRateUpTo {M d m : ℕ} (sys : PdmpSystem M d m) (T : ℝ≥0)
    (ω : PdmpTrajectory sys) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t) (_ : ∀ i, t i < T),
    pdmpPartitionCost sys ω n t

/-- Definitional expansion of `pdmpRateUpTo`. -/
theorem pdmpRateUpTo_def {M d m : ℕ} (sys : PdmpSystem M d m) (T : ℝ≥0)
    (ω : PdmpTrajectory sys) :
    pdmpRateUpTo sys T ω =
      ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t) (_ : ∀ i, t i < T),
        pdmpPartitionCost sys ω n t := by
  let _ := sys.rate
  rw [pdmpRateUpTo]

/-- Upper bound $\mathcal{J}_T(\omega) \le \mathcal{J}(\omega)$ for every horizon $T \ge 0$. -/
theorem pdmpRateUpTo_le_pdmpRate {M d m : ℕ} (sys : PdmpSystem M d m) (T : ℝ≥0)
    (ω : PdmpTrajectory sys) :
    pdmpRateUpTo sys T ω ≤ pdmpRate sys ω :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ht0 ↦ iSup_le fun ht ↦ iSup_le fun _ ↦
    pdmpPartitionCost_le_pdmpRate sys ω ht0 ht

/-- Monotonicity of `pdmpRateUpTo` in the time horizon $T$. -/
theorem pdmpRateUpTo_mono {M d m : ℕ} (sys : PdmpSystem M d m) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (ω : PdmpTrajectory sys) :
    pdmpRateUpTo sys T₁ ω ≤ pdmpRateUpTo sys T₂ ω := by
  let _ := sys.rate
  exact iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht0 ↦ iSup_le fun ht ↦ iSup_le fun htT₁ ↦
    le_iSup₂_of_le n t
      (le_iSup₂_of_le ht0 ht (le_iSup_of_le (fun i ↦ (htT₁ i).trans_le hT) le_rfl))

/-- Monotone exhaustion $\mathcal{J}(\omega) = \sup_{T \in \mathbb{N}} \mathcal{J}_T(\omega)$. -/
theorem pdmpRate_eq_iSup_pdmpRateUpTo {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) :
    pdmpRate sys ω = ⨆ T : ℕ, pdmpRateUpTo sys (T : ℝ≥0) ω := by
  refine le_antisymm ?_ (iSup_le fun T ↦ pdmpRateUpTo_le_pdmpRate sys (T : ℝ≥0) ω)
  rw [pdmpRate_eq_iSup_partition]
  refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun ht0 ↦ iSup_le fun ht ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_gt (t (Fin.last n) : ℝ)
  have htT : ∀ i : Fin (n + 1), t i < (T : ℝ≥0) := fun i ↦
    (ht.monotone (Fin.le_last i)).trans_lt (NNReal.coe_lt_coe.mp hT)
  exact le_iSup_of_le T (le_iSup₂_of_le n t (le_iSup₂_of_le ht0 ht (le_iSup_of_le htT le_rfl)))

/-- **Finite-horizon localization**: if two trajectories $\omega_1, \omega_2$ (possibly for two
different systems) have identical fluxes, concentrations, slow states, and reaction rates along
their trajectories up to time $T$, then $\mathcal{J}_T(\omega_1) = \mathcal{J}_T(\omega_2)$. -/
theorem pdmpRateUpTo_eq_of_agreeOn {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m} (T : ℝ≥0)
    (ω₁ : PdmpTrajectory sys₁) (ω₂ : PdmpTrajectory sys₂)
    (hflux : ∀ α, ∀ s ≤ T, ω₁.flux α s = ω₂.flux α s)
    (hconc : ∀ s ≤ T, ω₁.conc s = ω₂.conc s)
    (hslow : ∀ s ≤ T, ω₁.slow s = ω₂.slow s)
    (hrate : ∀ α, ∀ s ≤ T,
      sys₁.rate α (ω₁.conc s) (ω₁.slow s) = sys₂.rate α (ω₂.conc s) (ω₂.slow s)) :
    pdmpRateUpTo sys₁ T ω₁ = pdmpRateUpTo sys₂ T ω₂ := by
  have hΛ : ∀ α, ∀ u ≤ T, cumulIntensity sys₁ ω₁ α u = cumulIntensity sys₂ ω₂ α u := by
    intro α u hu; rw [cumulIntensity_def, cumulIntensity_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg u)] at hs
    have hs_le : Real.toNNReal s ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hu
    have hconc_s := congrArg (fun f ↦ sys₁.rate α f (ω₁.slow (Real.toNNReal s)))
      (hconc (Real.toNNReal s) hs_le)
    have hslow_s := congrArg (fun u₀ ↦ sys₁.rate α (ω₂.conc (Real.toNNReal s)) u₀)
      (hslow (Real.toNNReal s) hs_le)
    simpa only [hconc_s, hslow_s] using hrate α (Real.toNNReal s) hs_le
  refine iSup_congr fun n ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun htT ↦ ?_
  rw [pdmpPartitionCost_def, pdmpPartitionCost_def]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : t k.succ ≤ T := (htT k.succ).le; have h0 : t k.castSucc ≤ T := (htT k.castSucc).le
  rw [hΛ α (t k.succ) h1, hΛ α (t k.castSucc) h0, hflux α (t k.succ) h1,
    hflux α (t k.castSucc) h0]

/-! ### 3. Lower Semicontinuity, Good-Rate Compactness, and Compact Minimax Exchange -/

instance instFirstCountableTopology_pdmpTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) :
    FirstCountableTopology (PdmpTrajectory sys) :=
  (PdmpTrajectory.isInducing_embed (sys := sys)).firstCountableTopology

private lemma tendsto_cumulIntensity_of_tendsto {M d m : ℕ} (sys : PdmpSystem M d m)
    {ω : ℕ → PdmpTrajectory sys} {ω₀ : PdmpTrajectory sys}
    (hω : Tendsto ω atTop (𝓝 ω₀)) (α : Fin M) (t : ℝ≥0) :
    Tendsto (fun k ↦ cumulIntensity sys (ω k) α t) atTop (𝓝 (cumulIntensity sys ω₀ α t)) := by
  have hx_lim : Tendsto (fun k ↦ (ω k).conc) atTop (𝓝 ω₀.conc) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
      ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω)
  have hu_lim : Tendsto (fun k ↦ (ω k).slow) atTop (𝓝 ω₀.slow) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp
      ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω)
  let F : ℕ → ℝ → ℝ := fun k s ↦
    sys.rate α ((ω k).conc (Real.toNNReal s)) ((ω k).slow (Real.toNNReal s))
  let f : ℝ → ℝ := fun s ↦ sys.rate α (ω₀.conc (Real.toNNReal s)) (ω₀.slow (Real.toNNReal s))
  have hae_lim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)),
      Tendsto (fun k ↦ F k s) atTop (𝓝 (f s)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_continuousAt_toNNReal_of_isCadlag ω₀.conc] with s hs_cont hs_ioc
    exact (continuous_rate_prod sys α).continuousAt.tendsto.comp
      ((tendsto_apply_of_tendsto_skorokhod hx_lim (hs_cont hs_ioc.1)).prodMk_nhds
        ((continuous_eval_const (Real.toNNReal s)).continuousAt.tendsto.comp hu_lim))
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ sys.rateBound)
    (fun k ↦ (intervalIntegrable_rate_along sys (ω k) α 0 (t : ℝ)).1.aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun k ↦ Eventually.of_forall fun s ↦ by
      change |F k s| ≤ sys.rateBound
      rw [abs_of_nonneg (sys.rate_nonneg α _ _)]; exact sys.rate_le α _ _)
    hae_lim
  simpa only [F, f, cumulIntensity_def, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    using hint

private lemma exists_seq_allFlux_continuousAt_ge {M d m : ℕ} {sys : PdmpSystem M d m}
    (ω₀ : PdmpTrajectory sys) {t T : ℝ≥0} (htT : t < T) :
    ∃ seq : ℕ → ℝ≥0,
      (∀ k : ℕ, (∀ α : Fin M, ContinuousAt (ω₀.flux α) (seq k)) ∧ t ≤ seq k ∧ seq k < T) ∧
      Tendsto seq atTop (𝓝 t) := by
  let D : Set ℝ≥0 := ⋃ α : Fin M, { r : ℝ≥0 | ¬ ContinuousAt (ω₀.flux α) r }
  have hDc : D.Countable := Set.countable_iUnion fun α ↦
    countable_not_continuousAt_of_isCadlag (ω₀.flux α).toSkorokhod.isCadlag
  have hmem : ∀ k : ℕ, (Set.Ioo t (min T (t + 1 / ((k : ℝ≥0) + 1))) \ D).Nonempty := by
    intro k; by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    let b : ℝ≥0 := min T (t + 1 / ((k : ℝ≥0) + 1))
    have hsub_real : Set.Ioo (t : ℝ) (b : ℝ) ⊆ (fun r : ℝ≥0 ↦ (r : ℝ)) '' D := by
      rintro r ⟨hr1, hr2⟩; have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr1.le
      refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩ <;>
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
    have hvol0 := measure_mono_null hsub_real ((hDc.image _).measure_zero volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
    linarith [NNReal.coe_lt_coe.mpr (lt_min htT (lt_add_of_pos_right t (by positivity)) : t < b)]
  choose seq hseq using hmem
  refine ⟨seq, fun k ↦ ⟨fun α ↦ ?_, (hseq k).1.1.le, (hseq k).1.2.trans_le (min_le_left _ _)⟩, ?_⟩
  · by_contra hdisc; exact (hseq k).2 (Set.mem_iUnion.mpr ⟨α, hdisc⟩)
  · rw [← NNReal.tendsto_coe]
    have hlim0 : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ NNReal.coe_le_coe.mpr (hseq k).1.1.le) fun k ↦ ?_
    have hlt := NNReal.coe_lt_coe.mpr ((hseq k).1.2.trans_le (min_le_right _ _))
    push_cast at hlt; exact hlt.le

/-- **Lower semicontinuity of $\mathcal{J}_T$**: for every finite horizon $T \ge 0$, the
truncated rate functional `pdmpRateUpTo sys T` is lower semicontinuous on `PdmpTrajectory sys`. -/
theorem lowerSemicontinuous_pdmpRateUpTo {M d m : ℕ} (sys : PdmpSystem M d m) (T : ℝ≥0) :
    LowerSemicontinuous (pdmpRateUpTo sys T) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c; refine IsSeqClosed.isClosed fun ω ω₀ hω hω_lim ↦ ?_; by_contra hgt
  simp only [Set.mem_preimage, Set.mem_Iic, not_le] at hgt; rw [pdmpRateUpTo_def] at hgt
  obtain ⟨n, hgt⟩ := lt_iSup_iff.mp hgt; obtain ⟨t, hgt⟩ := lt_iSup_iff.mp hgt
  obtain ⟨ht0, hgt⟩ := lt_iSup_iff.mp hgt; obtain ⟨ht, hgt⟩ := lt_iSup_iff.mp hgt
  obtain ⟨htT, hcost_gt⟩ := lt_iSup_iff.mp hgt
  have hex_seq : ∀ i : Fin (n + 1), ∃ seq : ℕ → ℝ≥0,
      (∀ m : ℕ, (i = 0 → seq m = 0) ∧
        (i ≠ 0 → ∀ α : Fin M, ContinuousAt (ω₀.flux α) (seq m)) ∧
        t i ≤ seq m ∧ seq m < T) ∧ Tendsto seq atTop (𝓝 (t i)) := fun i ↦ by
    by_cases hi : i = 0
    · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd hi h,
        by rw [hi, ht0], by simpa [ht0] using htT 0⟩, by rw [hi, ht0]; exact tendsto_const_nhds⟩
    · obtain ⟨seq, hseq_prop, hseq_lim⟩ := exists_seq_allFlux_continuousAt_ge ω₀ (htT i)
      exact ⟨seq, fun m ↦ ⟨fun h ↦ absurd h hi, fun _ ↦ (hseq_prop m).1,
        (hseq_prop m).2.1, (hseq_prop m).2.2⟩, hseq_lim⟩
  choose s hs_prop hs_lim using hex_seq
  have hev_step_lt : ∀ᶠ m in atTop, ∀ k : Fin n, s k.castSucc m < s k.succ m :=
    eventually_all.mpr fun k ↦ (hs_lim k.castSucc).eventually_lt (hs_lim k.succ)
      (ht Fin.castSucc_lt_succ)
  let s' : ℕ → Fin (n + 1) → ℝ≥0 := fun m i ↦ s i m
  have hΛ : ∀ (α : Fin M) (j : Fin (n + 1)),
      Tendsto (fun m ↦ cumulIntensity sys ω₀ α (s' m j)) atTop
        (𝓝 (cumulIntensity sys ω₀ α (t j))) := fun α j ↦ by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      (continuous_cumulIntensity_toNNReal sys ω₀ α).continuousAt.tendsto.comp
        (NNReal.continuous_coe.continuousAt.tendsto.comp (hs_lim j))
  have hz : ∀ (α : Fin M) (j : Fin (n + 1)),
      Tendsto (fun m ↦ ω₀.flux α (s' m j)) atTop (𝓝 (ω₀.flux α (t j))) := fun α j ↦
    (continuousWithinAt_Ioi_iff_Ici.mp ((ω₀.flux α).toSkorokhod.isRightContinuous
      (t j))).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hs_lim j) (Eventually.of_forall fun m ↦ (hs_prop j m).2.2.1))
  have hpart_liminf : pdmpPartitionCost sys ω₀ n t ≤
      Filter.liminf (fun m ↦ pdmpPartitionCost sys ω₀ n (s' m)) atTop := by
    simp_rw [pdmpPartitionCost_def]
    refine (Finset.sum_le_sum fun α _ ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (ENNReal.sum_liminf_le_liminf_sum Finset.univ _)).trans
      (ENNReal.sum_liminf_le_liminf_sum Finset.univ _)
    exact lsc_le_liminf_of_tendsto lowerSemicontinuous_reactionCostENN
      (((hΛ α k.succ).sub (hΛ α k.castSucc)).prodMk_nhds ((hz α k.succ).sub (hz α k.castSucc)))
  obtain ⟨m₀, hm₀_step, hm₀_gt⟩ :=
    (hev_step_lt.and (Filter.eventually_lt_of_lt_liminf (hcost_gt.trans_le hpart_liminf))).exists
  let s₀ : Fin (n + 1) → ℝ≥0 := s' m₀
  have hs₀_0 : s₀ 0 = 0 := (hs_prop 0 m₀).1 rfl
  have hs₀_mono : StrictMono s₀ := Fin.strictMono_iff_lt_succ.mpr hm₀_step
  have hs₀_T : ∀ i : Fin (n + 1), s₀ i < T := fun i ↦ (hs_prop i m₀).2.2.2
  have hz_lim : ∀ α : Fin M,
      Tendsto (fun k ↦ ((ω k).flux α).toSkorokhod) atTop (𝓝 (ω₀.flux α).toSkorokhod) := fun α ↦
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp
      ((continuous_apply α).continuousAt.tendsto.comp ((continuous_fst.tendsto ω₀.embed).comp
        ((PdmpTrajectory.isInducing_embed (sys := sys)).tendsto_nhds_iff.mp hω_lim)))
  have hcost_liminf : pdmpPartitionCost sys ω₀ n s₀ ≤
      Filter.liminf (fun k ↦ pdmpPartitionCost sys (ω k) n s₀) atTop := by
    simp_rw [pdmpPartitionCost_def]
    refine (Finset.sum_le_sum fun α _ ↦ (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (ENNReal.sum_liminf_le_liminf_sum Finset.univ _)).trans
      (ENNReal.sum_liminf_le_liminf_sum Finset.univ _)
    have hΛ1 := tendsto_cumulIntensity_of_tendsto sys hω_lim α (s₀ j.succ)
    have hΛ0 := tendsto_cumulIntensity_of_tendsto sys hω_lim α (s₀ j.castSucc)
    have hz1 := tendsto_apply_of_tendsto_skorokhod (hz_lim α)
      ((hs_prop j.succ m₀).2.1 j.succ_ne_zero α)
    have hz0 : Tendsto (fun k ↦ (ω k).flux α (s₀ j.castSucc)) atTop
        (𝓝 (ω₀.flux α (s₀ j.castSucc))) := by
      by_cases hj0 : j.castSucc = 0
      · simp [show s₀ j.castSucc = 0 by rw [hj0]; exact hs₀_0, MonotoneCadlagHalfLine.map_zero]
      · exact tendsto_apply_of_tendsto_skorokhod (hz_lim α) ((hs_prop j.castSucc m₀).2.1 hj0 α)
    exact lsc_le_liminf_of_tendsto lowerSemicontinuous_reactionCostENN
      ((hΛ1.sub hΛ0).prodMk_nhds (hz1.sub hz0))
  have hle_c : Filter.liminf (fun k ↦ pdmpPartitionCost sys (ω k) n s₀) atTop ≤ c :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨k, hk⟩ := hb.exists
      have hpart_le : pdmpPartitionCost sys (ω k) n s₀ ≤ pdmpRateUpTo sys T (ω k) := by
        rw [pdmpRateUpTo_def]
        exact le_iSup₂_of_le n s₀ (le_iSup₂_of_le hs₀_0 hs₀_mono (le_iSup_of_le hs₀_T le_rfl))
      exact hk.trans (hpart_le.trans (hω k))
  exact lt_irrefl c (hm₀_gt.trans_le (hcost_liminf.trans hle_c))

/-- **Lower semicontinuity of $\mathcal{J}$**: the coupled PDMP rate functional `pdmpRate sys` is
lower semicontinuous on `PdmpTrajectory sys` for arbitrary `sys : PdmpSystem M d m`. -/
theorem lowerSemicontinuous_pdmpRate {M d m : ℕ} (sys : PdmpSystem M d m) :
    LowerSemicontinuous (pdmpRate sys) := by
  rw [show pdmpRate sys = fun ω ↦ ⨆ T : ℕ, pdmpRateUpTo sys (T : ℝ≥0) ω from
    funext (pdmpRate_eq_iSup_pdmpRateUpTo sys)]
  exact lowerSemicontinuous_iSup fun T ↦ lowerSemicontinuous_pdmpRateUpTo sys (T : ℝ≥0)

private lemma sublevel_pdmpRate_flux_increment {M d m : ℕ} (sys : PdmpSystem M d m)
    {ω : PdmpTrajectory sys} {C : ℝ} (hC : 0 ≤ C) (hω : pdmpRate sys ω ≤ ENNReal.ofReal C)
    (α : Fin M) {s u : ℝ≥0} (hsu : s < u) {B : ℝ} (hB : 0 < B) :
    Real.log B * (ω.flux α u - ω.flux α s) -
      (sys.rateBound * B) * ((u : ℝ) - (s : ℝ)) ≤ C :=
  channel_increment_bound_of_partition_le sys ω hC
    (fun _ _ ht0 ht ↦ (pdmpPartitionCost_le_pdmpRate sys ω ht0 ht).trans hω) α hsu hB

private lemma continuous_flux_of_pdmpRate_ne_top {M d m : ℕ} (sys : PdmpSystem M d m)
    {ω : PdmpTrajectory sys} {C : ℝ} (hC : 0 ≤ C) (hω : pdmpRate sys ω ≤ ENNReal.ofReal C)
    (α : Fin M) :
    Continuous (ω.flux α) := by
  rw [Metric.continuous_iff]; intro t₀ ε hε; have := sys.rateBound_pos
  refine ⟨1 / (sys.rateBound * Real.exp ((C + 1) / ε) + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  exact flux_diff_le_of_increment_bound sys.rateBound_pos hC hε
    (fun {s u} hsu {B} hB ↦ sublevel_pdmpRate_flux_increment sys hC hω α hsu hB) ht

private lemma hasDerivWithinAt_pi_of_coord' {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x) :
    HasDerivWithinAt f f' s x := by
  have := Fintype.ofFinite ι; rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  convert hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt using 1; ext y; simp

private lemma slow_norm_le_of_conc_bound {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) {T Mx : ℝ} (hMx : 0 ≤ Mx)
    (hconc : ∀ s : ℝ≥0, (s : ℝ) ≤ T → ‖ω.conc s‖ ≤ Mx) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    ‖ω.slow t‖ ≤
      (‖sys.initSlow‖ + (1 + Mx) * sys.growthBound * (T : ℝ)) *
        Real.exp (sys.growthBound * (T : ℝ)) := by
  let u : ℝ → Fin m → ℝ := fun r ↦ ω.slow (Real.toNNReal r)
  let u' : ℝ → Fin m → ℝ := fun r ↦
    sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r))
  have hu_deriv : ∀ r ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt u (u' r) (Set.Ici r) r := fun r hr ↦
    hasDerivWithinAt_pi_of_coord' fun j ↦ by
      dsimp only [u, u']; rw [Real.toNNReal_of_nonneg hr.1]
      exact pdmpTrajectory_hasDerivWithinAt_slow_coord sys ω ⟨r, hr.1⟩ j
  have hu0 : ‖u 0‖ ≤ ‖sys.initSlow‖ := by
    rw [show u 0 = sys.initSlow from funext fun j ↦ by simpa [u] using ω.slow_eq 0 j]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) T,
      ‖u' r‖ ≤ sys.growthBound * ‖u r‖ + sys.growthBound * (1 + Mx) := fun r hr ↦ by
    have hcx : ‖ω.conc (Real.toNNReal r)‖ ≤ Mx := by
      rw [Real.toNNReal_of_nonneg hr.1]; exact hconc ⟨r, hr.1⟩ hr.2.le
    calc ‖u' r‖ ≤ sys.growthBound * (1 + ‖u r‖ + ‖ω.conc (Real.toNNReal r)‖) := sys.drift_growth _ _
      _ ≤ sys.growthBound * (1 + ‖u r‖ + Mx) :=
          mul_le_mul_of_nonneg_left (by linarith) sys.growthBound_pos.le
      _ = sys.growthBound * ‖u r‖ + sys.growthBound * (1 + Mx) := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (ω.slow.continuous.comp continuous_real_toNNReal).continuousOn hu_deriv hu0 hbound
    (t : ℝ) ⟨NNReal.coe_nonneg t, ht⟩
  rw [gronwallBound_of_K_ne_0 sys.growthBound_pos.ne'] at hgron
  change ‖ω.slow (Real.toNNReal (t : ℝ))‖ ≤ _ at hgron
  rw [sub_zero, Real.toNNReal_coe, mul_div_cancel_left₀ _ sys.growthBound_pos.ne'] at hgron
  have hexp_sub : Real.exp (sys.growthBound * (t : ℝ)) - 1 ≤
      (sys.growthBound * (t : ℝ)) * Real.exp (sys.growthBound * (t : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(sys.growthBound * (t : ℝ)))] :
        1 - sys.growthBound * (t : ℝ) ≤ Real.exp (-(sys.growthBound * (t : ℝ))))
      (Real.exp_pos (sys.growthBound * (t : ℝ))).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h1; linarith
  have hK_nn := sys.growthBound_pos.le
  have ht_exp := mul_le_mul_of_nonneg_left hexp_sub (by positivity : 0 ≤ 1 + Mx)
  have hbound_t : ‖ω.slow t‖ ≤
      (‖sys.initSlow‖ + (1 + Mx) * sys.growthBound * (t : ℝ)) *
        Real.exp (sys.growthBound * (t : ℝ)) := by
    dsimp only at hgron; linarith
  exact hbound_t.trans
    (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hK_nn)) (Real.exp_pos _).le
      (add_nonneg (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) hK_nn) ((NNReal.coe_nonneg t).trans ht))))

private lemma sublevel_flux_channel_compact {M d m : ℕ} (sys : PdmpSystem M d m)
    (α_lvl : ℝ≥0∞) (hα_lvl : α_lvl ≠ ⊤) (β : Fin M) :
    IsCompact (closure { y : MonotoneCadlagHalfLine |
      ∃ ω : PdmpTrajectory sys, pdmpRate sys ω ≤ α_lvl ∧ ω.flux β = y }) := by
  let C : ℝ := α_lvl.toReal; have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hα_eq : ENNReal.ofReal C = α_lvl := ENNReal.ofReal_toReal hα_lvl
  refine isCompact_closure_monotoneCadlagHalfLine (fun T ↦ ?_) (fun T k ↦ ?_)
  · refine ⟨C + (sys.rateBound * Real.exp 1) * ((T : ℝ) + 1), ?_⟩
    rintro y ⟨ω, hω, rfl⟩; rw [← hα_eq] at hω
    have hinc := sublevel_pdmpRate_flux_increment sys hC hω β (by positivity : (0 : ℝ≥0) < T + 1)
      (Real.exp_pos 1)
    simp only [Real.log_exp, one_mul, (ω.flux β).map_zero, sub_zero, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_zero] at hinc
    linarith [(ω.flux β).monotone (le_add_right le_rfl : (T : ℝ≥0) ≤ T + 1)]
  · let ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by dsimp only [ε]; positivity
    let B : ℝ := Real.exp (4 * (C + 1) / ε); have hB : 0 < B := Real.exp_pos _
    have hlogB : Real.log B = 4 * (C + 1) / ε := Real.log_exp _
    have hK_pos : 0 < sys.rateBound := sys.rateBound_pos
    let δ : ℝ := min 1 (1 / (2 * (sys.rateBound * B + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, ?_⟩; rintro y ⟨ω, hω, rfl⟩; rw [← hα_eq] at hω
    let hstep : ℝ := 3 * δ / 2; have hh_pos : 0 < hstep := by dsimp only [hstep]; positivity
    let mN : ℕ := ⌊(T : ℝ) / hstep⌋₊
    let t : Fin (mN + 2) → ℝ≥0 := fun j ↦
      ⟨(j : ℝ) * hstep, mul_nonneg (Nat.cast_nonneg j) hh_pos.le⟩
    have ht_coe : ∀ j : Fin (mN + 2), (t j : ℝ) = (j : ℝ) * hstep := fun _ ↦ rfl
    have ht0 : t 0 = 0 := by ext; rw [ht_coe]; simp
    have htT : (T : ℝ≥0) < t (Fin.last (mN + 1)) := by
      rw [← NNReal.coe_lt_coe, ht_coe, Fin.val_last, ← div_lt_iff₀ hh_pos]
      exact_mod_cast Nat.lt_floor_add_one ((T : ℝ) / hstep)
    have hgap : ∀ j : Fin (mN + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ) := fun j ↦ by
      rw [ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]; dsimp only [hstep]; push_cast; linarith
    have hosc : ∀ (j : Fin (mN + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
        |(ω.flux β).toSkorokhod u - (ω.flux β).toSkorokhod v| ≤ ε / 2 :=
          fun j u v hu1 hu2 hv1 hv2 ↦ by
      have hinc := sublevel_pdmpRate_flux_increment sys hC hω β
        (Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
          rw [← NNReal.coe_lt_coe, ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
          push_cast; linarith) (Fin.castSucc_lt_succ (i := j))) hB
      rw [show (t j.succ : ℝ) - (t j.castSucc : ℝ) = hstep by
        rw [ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]; push_cast; ring] at hinc
      have hden_pos : 0 < sys.rateBound * B + 1 := by positivity
      have hKB_le : (sys.rateBound * B) * δ ≤ 1 / 2 := by
        have h3 : (sys.rateBound * B + 1) * (1 / (2 * (sys.rateBound * B + 1))) = 1 / 2 := by
          field_simp [hden_pos.ne']
        nlinarith [min_le_right (1 : ℝ) (1 / (2 * (sys.rateBound * B + 1)))]
      have hKB_step : (sys.rateBound * B) * hstep ≤ 1 := by dsimp only [hstep]; linarith
      have hdiv := (le_div_iff₀' (by rw [hlogB]; positivity : 0 < Real.log B)).mpr
        (by linarith : Real.log B * (ω.flux β (t j.succ) - ω.flux β (t j.castSucc)) ≤ C + 1)
      have hrhs : (C + 1) / Real.log B = ε / 4 := by
        rw [hlogB]; field_simp [hε.ne', (show 0 < C + 1 by linarith).ne']
      change |ω.flux β u - ω.flux β v| ≤ ε / 2; rw [abs_le]
      constructor <;> linarith [(ω.flux β).monotone hu1, (ω.flux β).monotone hu2.le,
        (ω.flux β).monotone hv1, (ω.flux β).monotone hv2.le]
    exact (ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_partition (half_pos hε).le
      ht0 htT hgap hosc).trans_lt (half_lt_self hε)

private lemma isCompact_closure_continuousMap_nnreal {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {s : Set C(ℝ≥0, E)}
    (hs_eqcont : ∀ t₀ : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ s, ∀ t : ℝ≥0, dist t t₀ < δ → dist (f t) (f t₀) < ε)
    (hs_bdd : ∀ t : ℝ≥0, ∃ R : ℝ, ∀ f ∈ s, ‖f t‖ ≤ R) :
    IsCompact (closure s) := by
  let 𝔖 : Set (Set ℝ≥0) := { K : Set ℝ≥0 | IsCompact K }
  have hclemb : IsClosedEmbedding
      (UniformOnFun.ofFun 𝔖 ∘ (ContinuousMap.toFun : C(ℝ≥0, E) → ℝ≥0 → E)) := by
    have hemb := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := ℝ≥0) (β := E)
    refine ⟨⟨hemb.isInducing, hemb.injective⟩, ?_⟩
    change IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact (α := ℝ≥0) (β := E)))
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ hK ↦ hK) hclemb
    (fun K _ ↦ Equicontinuous.equicontinuousOn (fun t₀ U hU ↦ ?_) K) (fun K _ t _ ↦ ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
    obtain ⟨δ, hδ, hδ_prop⟩ := hs_eqcont t₀ ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ⟨f, hf⟩ ↦ ?_⟩
    exact hball (by change dist (f t₀) (f t) < ε; rw [dist_comm]; exact hδ_prop f hf t ht)
  · obtain ⟨R, hR⟩ := hs_bdd t
    exact ⟨Metric.closedBall (0 : E) R, isCompact_closedBall 0 R,
      fun f hf ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR f hf⟩

private lemma norm_sum_mul_stoich_le {M d m : ℕ} (sys : PdmpSystem M d m)
    {a : Fin M → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ β, |a β| ≤ B) :
    ‖fun i : Fin d ↦ ∑ β : Fin M, a β * sys.stoich β i‖ ≤ B * stoichNormConst sys := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (stoichNormConst_nonneg sys))]
  intro i; rw [Real.norm_eq_abs, stoichNormConst_def, Finset.mul_sum]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun β _ ↦ abs_mul _ _)).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  exact mul_le_mul (ha β) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich β) i)
    (abs_nonneg _) hB

/-- **Goodness of $\mathcal{J}$**: for arbitrary `sys : PdmpSystem M d m` (with no positive-rate
assumption), `pdmpRate sys` is a good rate function on `PdmpTrajectory sys`. -/
theorem isGoodRateFunction_pdmpRate {M d m : ℕ} (sys : PdmpSystem M d m) :
    TauCeti.Probability.IsGoodRateFunction (pdmpRate sys) where
  lowerSemicontinuous := lowerSemicontinuous_pdmpRate sys
  isCompact_sublevel α hα := by
    let S : Set (PdmpTrajectory sys) := { ω | pdmpRate sys ω ≤ α }
    have hS_closed : IsClosed S := (lowerSemicontinuous_pdmpRate sys).isClosed_preimage α
    let C : ℝ := α.toReal; have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hα_eq : ENNReal.ofReal C = α := ENNReal.ofReal_toReal hα
    let Kz : Set (Fin M → MonotoneCadlagHalfLine) :=
      Set.univ.pi fun β ↦ closure { y : MonotoneCadlagHalfLine | ∃ ω ∈ S, ω.flux β = y }
    have hKz : IsCompact Kz := isCompact_univ_pi fun β ↦ sublevel_flux_channel_compact sys α hα β
    have hflux_bound : ∀ (ω : PdmpTrajectory sys) (_ : ω ∈ S) (T s : ℝ≥0) (β : Fin M),
        s ≤ T → |ω.flux β s| ≤ C + (sys.rateBound * Real.exp 1) * ((T : ℝ) + 1) :=
      fun ω hω T s β hs ↦ by
        rw [abs_of_nonneg ((ω.flux β).nonneg s)]
        have hinc := sublevel_pdmpRate_flux_increment sys hC (hω.trans hα_eq.ge) β
          (by positivity : (0 : ℝ≥0) < T + 1) (Real.exp_pos 1)
        simp only [Real.log_exp, one_mul, (ω.flux β).map_zero, sub_zero, NNReal.coe_add,
          NNReal.coe_one, NNReal.coe_zero] at hinc
        linarith [(ω.flux β).monotone (hs.trans (le_add_right le_rfl : T ≤ T + 1))]
    let R_conc : ℝ≥0 → ℝ := fun T ↦ ‖sys.initConc‖ +
      (C + (sys.rateBound * Real.exp 1) * ((T : ℝ) + 1)) * stoichNormConst sys
    have hR_conc_nn : ∀ T : ℝ≥0, 0 ≤ R_conc T := fun T ↦ by
      have := sys.rateBound_pos; have := stoichNormConst_nonneg sys
      exact add_nonneg (norm_nonneg _) (by positivity)
    have hconc_bound_all : ∀ (ω : PdmpTrajectory sys) (_ : ω ∈ S) (T s : ℝ≥0),
        s ≤ T → ‖ω.conc s‖ ≤ R_conc T := fun ω hω T s hs ↦ by
      have hR_nn : 0 ≤ C + (sys.rateBound * Real.exp 1) * ((T : ℝ) + 1) := by
        have := sys.rateBound_pos; positivity
      rw [show (ω.conc s : Fin d → ℝ) =
        sys.initConc + fun i ↦ ∑ β : Fin M, ω.flux β s * sys.stoich β i from
        funext fun i ↦ ω.conc_eq s i]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (norm_sum_mul_stoich_le sys hR_nn fun β ↦ hflux_bound ω hω T s β hs))
    let concContFun : ∀ (ω : PdmpTrajectory sys), ω ∈ S → C(ℝ≥0, Fin d → ℝ) := fun ω hω ↦
      ⟨fun t i ↦ sys.initConc i + ∑ β : Fin M, ω.flux β t * sys.stoich β i,
        continuous_pi fun i ↦ continuous_const.add (continuous_finsetSum Finset.univ fun β _ ↦
          (continuous_flux_of_pdmpRate_ne_top sys hC (hω.trans hα_eq.ge) β).mul
            continuous_const)⟩
    have hconcCont_eq : ∀ (ω : PdmpTrajectory sys) (hω : ω ∈ S),
        ProbabilityTheory.SkorokhodSpace.ofContinuous (concContFun ω hω) = ω.conc :=
      fun ω _ ↦ by ext t i; exact (ω.conc_eq t i).symm
    let Kx_cont : Set C(ℝ≥0, Fin d → ℝ) := closure
      { f : C(ℝ≥0, Fin d → ℝ) | ∃ (ω : PdmpTrajectory sys) (hω : ω ∈ S), concContFun ω hω = f }
    have hKx_cont_cpt : IsCompact Kx_cont :=
      isCompact_closure_continuousMap_nnreal (fun t₀ ε hε ↦ by
        let Cξ : ℝ := stoichNormConst sys + 1
        have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
        let η : ℝ := ε / Cξ; have hη : 0 < η := div_pos hε hCξ; have := sys.rateBound_pos
        refine ⟨1 / (sys.rateBound * Real.exp ((C + 1) / η) + 1), by positivity, ?_⟩
        rintro f ⟨ω, hω, rfl⟩ t ht
        have hflux_diff : ∀ β : Fin M, |ω.flux β t - ω.flux β t₀| ≤ η := fun β ↦
          (flux_diff_le_of_increment_bound sys.rateBound_pos hC hη
            (fun {s u} hsu {B} hB ↦
              sublevel_pdmpRate_flux_increment sys hC (hω.trans hα_eq.ge) β hsu hB) ht).le
        rw [dist_eq_norm, show concContFun ω hω t - concContFun ω hω t₀ =
          fun i ↦ ∑ β : Fin M, (ω.flux β t - ω.flux β t₀) * sys.stoich β i from funext fun i ↦ by
            simp [concContFun, sub_mul, Finset.sum_sub_distrib]]
        calc ‖fun i ↦ ∑ β : Fin M, (ω.flux β t - ω.flux β t₀) * sys.stoich β i‖
            ≤ η * stoichNormConst sys := norm_sum_mul_stoich_le sys hη.le hflux_diff
          _ < η * Cξ := mul_lt_mul_of_pos_left (by linarith) hη
          _ = ε := by dsimp only [η]; field_simp [hCξ.ne'])
        (fun t ↦ ⟨R_conc t, by rintro f ⟨ω, hω, rfl⟩; rw [show concContFun ω hω t = ω.conc t by
          ext i; exact (ω.conc_eq t i).symm]; exact hconc_bound_all ω hω t t le_rfl⟩)
    let Kx : Set (ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)) :=
      ProbabilityTheory.SkorokhodSpace.ofContinuous '' Kx_cont
    have hKx : IsCompact Kx :=
      hKx_cont_cpt.image ProbabilityTheory.SkorokhodSpace.continuous_ofContinuous
    let B_slow : ℝ≥0 → ℝ := fun T ↦
      (‖sys.initSlow‖ + (1 + R_conc T) * sys.growthBound * (T : ℝ)) *
        Real.exp (sys.growthBound * (T : ℝ))
    have hB_slow_nn : ∀ T : ℝ≥0, 0 ≤ B_slow T := fun T ↦ mul_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith [hR_conc_nn T]) sys.growthBound_pos.le)
        (NNReal.coe_nonneg T))) (Real.exp_pos _).le
    have hslow_bound_all : ∀ (ω : PdmpTrajectory sys) (_ : ω ∈ S) (T t : ℝ≥0),
        t ≤ T → ‖ω.slow t‖ ≤ B_slow T := fun ω hω T t ht ↦
      slow_norm_le_of_conc_bound sys ω (hR_conc_nn T)
        (fun s hs ↦ hconc_bound_all ω hω T s (NNReal.coe_le_coe.mp hs)) ht
    let Ku : Set C(ℝ≥0, Fin m → ℝ) := closure { u : C(ℝ≥0, Fin m → ℝ) | ∃ ω ∈ S, ω.slow = u }
    have hKu : IsCompact Ku := by
      refine isCompact_closure_continuousMap_nnreal (fun t₀ ε hε ↦ ?_)
        (fun t ↦ ⟨B_slow t, by rintro u ⟨ω, hω, rfl⟩; exact hslow_bound_all ω hω t t le_rfl⟩)
      let T : ℝ≥0 := t₀ + 1; let K_lip : ℝ := sys.growthBound * (1 + B_slow T + R_conc T)
      have hK_nn : 0 ≤ K_lip :=
        mul_nonneg sys.growthBound_pos.le (by linarith [hB_slow_nn T, hR_conc_nn T])
      refine ⟨min (1 / 2) (ε / (K_lip + 1)), lt_min (by norm_num) (by positivity), ?_⟩
      rintro u ⟨ω, hω, rfl⟩ t ht
      have htT : t ≤ T := NNReal.coe_le_coe.mp (by
        have hdt : |(t : ℝ) - (t₀ : ℝ)| < 1 / 2 := by
          rw [← NNReal.dist_eq]; exact ht.trans_le (min_le_left _ _)
        rw [NNReal.coe_add, NNReal.coe_one]; linarith [(abs_lt.mp hdt).2])
      have hnorm_u : ‖ω.slow t - ω.slow t₀‖ ≤ K_lip * |(t : ℝ) - (t₀ : ℝ)| := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (abs_nonneg _))).mpr fun j ↦ ?_
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_drift_comp sys ω.conc ω.slow j 0 (t₀ : ℝ))
          (intervalIntegrable_drift_comp sys ω.conc ω.slow j (t₀ : ℝ) (t : ℝ))
        rw [Pi.sub_apply, Real.norm_eq_abs, ω.slow_eq t j, ω.slow_eq t₀ j,
          add_sub_add_left_eq_sub, show (∫ r in (0 : ℝ)..(t : ℝ),
              sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j) -
            (∫ r in (0 : ℝ)..(t₀ : ℝ),
              sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j) =
          ∫ r in (t₀ : ℝ)..(t : ℝ),
            sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j by linarith]
        have hbound_int : ∀ r ∈ Set.uIoc (t₀ : ℝ) (t : ℝ),
            ‖sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j‖ ≤ K_lip := by
          intro r hr
          have hr_le : Real.toNNReal r ≤ T := Real.toNNReal_le_iff_le_coe.mpr (by
            rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨_, hrt⟩ | ⟨_, hrt₀⟩
            · exact hrt.trans (NNReal.coe_le_coe.mpr htT)
            · exact hrt₀.trans (NNReal.coe_le_coe.mpr (le_add_right le_rfl : t₀ ≤ T)))
          have hs_b := hslow_bound_all ω hω T (Real.toNNReal r) hr_le
          have hc_b := hconc_bound_all ω hω T (Real.toNNReal r) hr_le
          rw [Real.norm_eq_abs]
          exact ((norm_le_pi_norm _ j).trans (sys.drift_growth _ _)).trans
            (mul_le_mul_of_nonneg_left (by linarith) sys.growthBound_pos.le)
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (C := K_lip) hbound_int
      have hdt_lt : |(t : ℝ) - (t₀ : ℝ)| < ε / (K_lip + 1) := by
        rw [← NNReal.dist_eq]; exact ht.trans_le (min_le_right _ _)
      rw [dist_eq_norm]
      calc ‖ω.slow t - ω.slow t₀‖
          ≤ K_lip * |(t : ℝ) - (t₀ : ℝ)| := hnorm_u
        _ ≤ (K_lip + 1) * |(t : ℝ) - (t₀ : ℝ)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K_lip + 1) * (ε / (K_lip + 1)) := mul_lt_mul_of_pos_left hdt_lt (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact ((PdmpTrajectory.isInducing_embed (sys := sys)).isCompact_preimage
      (isClosed_range_pdmpTrajectory_embed sys) (hKz.prod (hKx.prod hKu))).of_isClosed_subset
      hS_closed fun ω hω ↦ ⟨fun β _ ↦ subset_closure ⟨ω, hω, rfl⟩,
        ⟨concContFun ω hω, subset_closure ⟨ω, hω, rfl⟩, hconcCont_eq ω hω⟩,
        subset_closure ⟨ω, hω, rfl⟩⟩

/-- **Dini minimax exchange on compact sets**: for a pointwise monotone increasing sequence
$f_n : X \to [0, \infty]$ of lower semicontinuous functions on a compact set $K \subseteq X$,
$$\sup_{n \in \mathbb{N}} \inf_{x \in K} f_n(x) =
  \inf_{x \in K} \sup_{n \in \mathbb{N}} f_n(x).$$ -/
theorem iSup_iInf_eq_iInf_iSup_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℕ → X → ℝ≥0∞}
    (hmono : ∀ x ∈ K, Monotone (fun n ↦ f n x))
    (hlsc : ∀ n, LowerSemicontinuous (f n)) :
    (⨆ n : ℕ, ⨅ x ∈ K, f n x) = ⨅ x ∈ K, ⨆ n : ℕ, f n x := by
  refine le_antisymm (iSup_le fun n ↦ le_iInf₂ fun x hx ↦
    (biInf_le (f n) hx).trans (le_iSup (fun m ↦ f m x) n))
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hdisj : Disjoint K (⋂ n ∈ (Set.univ : Set ℕ), (f n) ⁻¹' Set.Iic c') := by
    rw [Set.disjoint_left]; intro x hxK hx_int
    simp only [Set.mem_iInter, Set.mem_univ, Set.mem_preimage, Set.mem_Iic, forall_true_left]
      at hx_int
    exact not_lt_of_ge (iSup_le hx_int) (hc'.trans_le (biInf_le (fun y ↦ ⨆ n : ℕ, f n y) hxK))
  obtain ⟨u, hu⟩ := (LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset hK
    (fun n _ ↦ (hlsc n).lowerSemicontinuousOn K)).mp hdisj
  let N : ℕ := u.sup fun i ↦ (i : ℕ)
  exact hcc'.le.trans ((le_iInf₂ fun x hx ↦ by
    obtain ⟨i, hi_u, hi_gt⟩ := hu x hx
    exact hi_gt.le.trans (hmono x hx (Finset.le_sup
      (f := fun j : (Set.univ : Set ℕ) ↦ (j : ℕ)) hi_u))).trans
      (le_iSup (fun n ↦ ⨅ x ∈ K, f n x) N))

end Papers.arxiv_2406_12493
