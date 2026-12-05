module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.ConvergenceErrata
public import Papers.arxiv_2405_19523.GeyerModel

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Model Counterexamples for Corollary 1 and Lemma 4 (Errata 5–6)

Constructs compiling counterexamples on genuine canonical point-process carriers (`PointConfig ℝ`
and the independent-thinning Poisson strip `stripMeasure` with retention $p \in (0, 1)$)
witnessing Errata 5–6 of Jansson and Cronie (`arXiv:2405.19523v1`, Sections 3–4 and Appendix A.1):
5. `erratum_cor1_log_pplWeight_counterexample`, `erratum_cor1_powerTestFun_unbounded`
   (Corollary 1 `log V_θ` identity and unbounded `p_k^{-1}` under `powerTestFun 1`).
6. `geyerOpitzExponent`, `erratum_lemma4_noninteger_s`, `erratum_lemma4_pplWeight_noninteger_s`,
   `erratum_lemma4_mem_configuration` (Lemma 4 `s ∈ ℕ` and `u ∉ x` hypotheses).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Corollary 1 `log V_θ` identity and unbounded `p_k^{-1}` (Erratum 5) -/

section Corollary1Counterexamples

/-- **Erratum 5a (Corollary 1 `log V_θ` identity)**: on the genuine independent $1/3$-thinning
`(stripTrain p₁, stripVal p₁)` of the unit-rate Poisson process `stripFull` under `stripMeasure`
(`IsPapangelouGNZ` for the bounded Gibbs family $\lambda_\theta = e^\theta$ with
$\theta \in \Theta = [0, 1]$, true parameter $\theta_0 = 0 \in \Theta$, and $p_1 = 1/3 \in (0, 1)$),
at $\theta = \log 2 \in \Theta$ we have $\lambda_\theta \equiv 2$ and
`log V_θ = log (1/3) ≠ log (1/3) + log 2 = log p + log E[λ_θ | X^T]`. -/
theorem erratum_cor1_log_pplWeight_counterexample :
    let P := stripMeasure
    let p₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let Φ₁ : ℝ → ℝ → ℝ := fun _ θ ↦ θ
    let Φ₂ : ℝ → PointConfig ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let Θ : Set ℝ := Icc 0 1
    let θ₀ : ℝ := 0
    let θ : ℝ := Real.log 2
    let lam : ℝ → PointConfig ℝ → ℝ := gibbsCondIntensity Φ₁ Φ₂ θ
    IsProbabilityMeasure P ∧ (0 : ℝ) < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1 ∧
    IsBounded Θ ∧ θ₀ ∈ Θ ∧ θ ∈ Θ ∧
    IsPapangelouGNZ P volume stripFull (gibbsCondIntensity Φ₁ Φ₂ θ₀) ∧
    IsMarkedPapangelouGNZ P volume (stripTrain p₁) (stripVal p₁) (fun _ _ ↦ (p₁ : ℝ)) ∧
    IndepFun (stripTrain p₁) (stripVal p₁) P ∧
    (∀ ω, IsCVSplit (stripFull ω) ⟨stripTrain p₁ ω, stripVal p₁ ω⟩) ∧
    (∀ u, |Φ₁ u θ| ≤ 1) ∧ (∀ u x, |Φ₂ u x θ| ≤ 0) ∧
    ∀ ω, Real.log (pplWeight P lam (fun _ ↦ (p₁ : ℝ)) (stripTrain p₁) (stripVal p₁) 0 ω) ≠
      Real.log (p₁ : ℝ) +
        Real.log (P[fun ω' ↦ lam 0 (stripFull ω') | trainSigma (stripTrain p₁)] ω) := by
  intro P p₁ Φ₁ Φ₂ Θ θ₀ θ lam
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlam0 : gibbsCondIntensity Φ₁ Φ₂ θ₀ = fun _ _ ↦ 1 := by
    ext u x; simp [gibbsCondIntensity_def, Φ₁, Φ₂, θ₀]
  have hlam : lam = fun _ _ ↦ 2 := by
    ext u x; simp [lam, gibbsCondIntensity_def, Φ₁, Φ₂, θ, Real.exp_log zero_lt_two]
  have hW : pplWeight P lam (fun _ ↦ (p₁ : ℝ)) (stripTrain p₁) (stripVal p₁) 0 =
      fun _ ↦ (p₁ : ℝ) := by
    rw [hlam]
    exact pplWeight_eq_of_const_condIntensity P (ρ := fun _ ↦ (2 : ℝ)) (fun _ ↦ (p₁ : ℝ))
      (measurable_stripTrain p₁) (stripVal p₁) two_ne_zero
  have hE : P[fun ω' ↦ lam 0 (stripFull ω') | trainSigma (stripTrain p₁)] = fun _ ↦ (2 : ℝ) := by
    rw [hlam]; exact condExp_const (trainSigma_le (measurable_stripTrain p₁)) (2 : ℝ)
  refine ⟨inferInstance, by norm_num [p₁], by norm_num [p₁], Metric.isBounded_Icc 0 1,
    ⟨le_rfl, zero_le_one⟩, ⟨hlog2_pos.le, hlog2_le⟩, hlam0 ▸ isPapangelouGNZ_stripFull,
    isMarkedPapangelouGNZ_strip p₁, indepFun_stripTrain_stripVal p₁, isCVSplit_stripFull p₁,
    fun _ ↦ by rw [abs_of_nonneg hlog2_pos.le]; exact hlog2_le, fun _ _ ↦ by simp [Φ₂],
    fun ω ↦ ?_⟩
  rw [congrFun hW ω, congrFun hE ω]; linarith

/-- **Erratum 5b (Corollary 1 unbounded `p_k^{-1}` under `powerTestFun 1`)**: on the unit-rate
Poisson thinning `(stripTrain (mcRetentionProb k), stripVal (mcRetentionProb k))` under
`stripMeasure`, `powerTestFun 1` evaluated at the exact PPL compensator equals `√k → ∞` as
`k → ∞`. -/
theorem erratum_cor1_powerTestFun_unbounded :
    IsProbabilityMeasure stripMeasure ∧
    IsPapangelouGNZ stripMeasure volume stripFull (fun _ _ ↦ 1) ∧
    (∀ k ≥ 1, IndepFun (stripTrain (mcRetentionProb k)) (stripVal (mcRetentionProb k))
        stripMeasure ∧
      ∀ ω, IsCVSplit (stripFull ω)
        ⟨stripTrain (mcRetentionProb k) ω, stripVal (mcRetentionProb k) ω⟩) ∧
    (∀ k ≥ 1, ∀ x ω,
      powerTestFun 1 (fun u _ ↦ pplCompensator stripMeasure (fun _ _ ↦ 1)
        (fun _ ↦ (mcRetentionProb k : ℝ))
        (stripTrain (mcRetentionProb k)) (stripVal (mcRetentionProb k)) u ω) 0 x =
        Real.sqrt k) ∧
    Tendsto (fun k ↦ powerTestFun 1 (fun u _ ↦ pplCompensator stripMeasure (fun _ _ ↦ 1)
        (fun _ ↦ (mcRetentionProb k : ℝ))
        (stripTrain (mcRetentionProb k)) (stripVal (mcRetentionProb k)) u
        PointConfig.empty)
      0 PointConfig.empty) atTop atTop := by
  have hval {k : ℕ} (hk : 1 ≤ k) (x : PointConfig ℝ) (ω : PointConfig (ℝ × ℝ)) :
      powerTestFun 1 (fun u _ ↦ pplCompensator stripMeasure (fun _ _ ↦ 1)
        (fun _ ↦ (mcRetentionProb k : ℝ))
        (stripTrain (mcRetentionProb k)) (stripVal (mcRetentionProb k)) u ω) 0 x =
        Real.sqrt k := by
    rw [powerTestFun_def, pplCompensator_strip_const, mcRetentionProb_coe k hk,
      Real.rpow_one, one_div_one_div]
  refine ⟨inferInstance, isPapangelouGNZ_stripFull,
    fun k _ ↦ ⟨indepFun_stripTrain_stripVal (mcRetentionProb k),
      isCVSplit_stripFull (mcRetentionProb k)⟩,
    fun k hk ↦ hval hk, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ (hval hk PointConfig.empty _).symm)⟩

end Corollary1Counterexamples

/-! ### 2. Lemma 4 Opitz sum hypotheses `s ∈ ℕ` and `u ∉ x` (Erratum 6) -/

section Lemma4Counterexamples

/-- Opitz-style indicator-sum exponent written in Lemma 4 without enforcing `s ∈ ℕ` or `u ∉ x`. -/
def geyerOpitzExponent {S : Type*} [MetricSpace S] (R s : ℝ) (u : S) (x : PointConfig S) : ℝ :=
  min s (straussNeighborCount R u x : ℝ) +
    ∑' y : x.pts, (Metric.closedBall u R).indicator
      (fun z ↦ ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ s}).indicator (fun _ ↦ (1 : ℝ))
        (straussNeighborCount R z (x.insertPt u))) y.1

/-- Defining equation for `geyerOpitzExponent`. -/
theorem geyerOpitzExponent_def {S : Type*} [MetricSpace S] (R s : ℝ) (u : S) (x : PointConfig S) :
    geyerOpitzExponent R s u x = min s (straussNeighborCount R u x : ℝ) +
      ∑' y : x.pts, (Metric.closedBall u R).indicator
        (fun z ↦ ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ s}).indicator (fun _ ↦ (1 : ℝ))
          (straussNeighborCount R z (x.insertPt u))) y.1 := (rfl)

private lemma straussNeighborCount_ofFinset (R y : ℝ) (s : Finset ℝ) :
    straussNeighborCount R y (PointConfig.ofFinset s) =
      ∑ v ∈ s, if v ≠ y ∧ |v - y| ≤ R then 1 else 0 := by
  classical
  rw [straussNeighborCount_def, PointConfig.pts_ofFinset,
    show ((s : Set ℝ) \ {y}) ∩ Metric.closedBall y R =
      ↑(s.filter fun v ↦ v ≠ y ∧ |v - y| ≤ R) by
      ext v; simp [Metric.mem_closedBall, Real.dist_eq, and_assoc],
    Set.ncard_coe_finset, Finset.card_filter]

/-- **Erratum 6a (Lemma 4 non-integer saturation `s`)**: for `s = 3/2`, `x = {0, 1}`, `R = 2`,
and `u = 2 ∉ x`, `geyerExponent = 5/2 ≠ 3/2 = geyerOpitzExponent`. -/
theorem erratum_lemma4_noninteger_s :
    let x : PointConfig ℝ := PointConfig.ofFinset {0, 1}
    (2 : ℝ) ∉ x.pts ∧
    geyerExponent 2 (3 / 2 : ℝ) 2 x = 5 / 2 ∧
    geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x = 3 / 2 ∧
    geyerExponent 2 (3 / 2 : ℝ) 2 x ≠ geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x := by
  intro x
  have h201 : x.insertPt 2 = PointConfig.ofFinset {2, 0, 1} := PointConfig.ext <| by simp [x]
  have hd2 : straussNeighborCount 2 (2 : ℝ) x = 2 := by
    change straussNeighborCount 2 2 (PointConfig.ofFinset {0, 1}) = 2
    rw [straussNeighborCount_ofFinset, Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hd0 : straussNeighborCount 2 (0 : ℝ) x = 1 := by
    change straussNeighborCount 2 0 (PointConfig.ofFinset {0, 1}) = 1
    rw [straussNeighborCount_ofFinset, Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hd1 : straussNeighborCount 2 (1 : ℝ) x = 1 := by
    change straussNeighborCount 2 1 (PointConfig.ofFinset {0, 1}) = 1
    rw [straussNeighborCount_ofFinset, Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hd0i : straussNeighborCount 2 (0 : ℝ) (x.insertPt 2) = 2 := by
    rw [h201, straussNeighborCount_ofFinset, Finset.sum_insert (by norm_num),
      Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hd1i : straussNeighborCount 2 (1 : ℝ) (x.insertPt 2) = 2 := by
    rw [h201, straussNeighborCount_ofFinset, Finset.sum_insert (by norm_num),
      Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hge : geyerExponent 2 (3 / 2 : ℝ) 2 x = 5 / 2 := by
    rw [geyerExponent_def, hd2, tsum_subtype x.pts (fun y ↦
      min (3 / 2 : ℝ) (straussNeighborCount 2 y (x.insertPt 2) : ℝ) -
        min (3 / 2 : ℝ) (straussNeighborCount 2 y x : ℝ)),
      tsum_eq_sum (s := ({(0 : ℝ), 1} : Finset ℝ))
        (fun y hy ↦ indicator_of_notMem (by simpa [x] using hy) _),
      Finset.sum_pair (by norm_num), indicator_of_mem (by simp [x]),
      indicator_of_mem (by simp [x]), hd0i, hd0, hd1i, hd1]; norm_num
  have hop : geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x = 3 / 2 := by
    let g : ℝ → ℝ := fun z ↦ (Metric.closedBall (2 : ℝ) 2).indicator (fun w ↦
      ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (3 / 2 : ℝ)}).indicator (fun _ ↦ (1 : ℝ))
        (straussNeighborCount 2 w (x.insertPt 2))) z
    have h0 : g 0 = 0 := by
      dsimp only [g]
      rw [indicator_of_mem (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num),
        hd0i, indicator_of_notMem (by norm_num)]
    have h1 : g 1 = 0 := by
      dsimp only [g]
      rw [indicator_of_mem (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num),
        hd1i, indicator_of_notMem (by norm_num)]
    rw [geyerOpitzExponent_def, hd2, tsum_subtype x.pts g,
      tsum_eq_sum (s := ({(0 : ℝ), 1} : Finset ℝ))
        (fun y hy ↦ indicator_of_notMem (by simpa [x] using hy) _),
      Finset.sum_pair (by norm_num), indicator_of_mem (by simp [x]),
      indicator_of_mem (by simp [x]), h0, h1]; norm_num
  refine ⟨by simp [x], hge, hop, by rw [hge, hop]; norm_num⟩

private lemma measurable_ncard_inter_closedBall_pair (R u : ℝ) :
    Measurable fun p : PointConfig ℝ × ℝ ↦
      ((p.1.pts ∩ Metric.closedBall u (2 * R)) ∩
        {z : ℝ | z ≠ p.2 ∧ dist z p.2 ≤ R}).ncard := by
  let D : Set ℝ := Metric.closedBall u (2 * R)
  have hDb : IsBounded D := Metric.isBounded_closedBall
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≠ q.1 ∧ dist q.2 q.1 ≤ R}
  have hEm : MeasurableSet E :=
    (measurableSet_eq_fun measurable_snd measurable_fst).compl.inter
      (measurableSet_le (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
        measurable_const)
  have heq : (fun p : PointConfig ℝ × ℝ ↦
      ((p.1.pts ∩ D) ∩ {z : ℝ | z ≠ p.2 ∧ dist z p.2 ≤ R}).ncard) =
      (fun q : ℝ × PointConfig ℝ ↦
        ⌊(∑' y : ↑(q.2.pts ∩ D), E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, y.1)).toNNReal⌋₊) ∘
        Prod.swap := by
    ext ⟨x, y⟩; classical
    have _ : Fintype ↑(x.pts ∩ D) := (x.finite_inter hDb).fintype
    let fs : Finset ↑(x.pts ∩ D) := Finset.univ.filter fun w ↦ (y, w.1) ∈ E
    have hset : (x.pts ∩ D) ∩ {z : ℝ | z ≠ y ∧ dist z y ≤ R} =
        Subtype.val '' (fs : Set ↑(x.pts ∩ D)) := by
      ext z; simp only [fs, E, mem_inter_iff, mem_ofPred_eq, mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨hz, hp⟩ ↦ ⟨z, hz, hp, rfl⟩, fun ⟨w, hw, hp, hwz⟩ ↦ hwz ▸ ⟨hw, hp⟩⟩
    have hsum : (∑ w : ↑(x.pts ∩ D), E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, w.1)) =
        ((∑ w : ↑(x.pts ∩ D), if (y, w.1) ∈ E then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
      push_cast; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : (y, w.1) ∈ E <;> simp [hw]
    dsimp only [Function.comp_apply, Prod.swap]
    rw [tsum_fintype, hset, Subtype.val_injective.injOn.ncard_image, Set.ncard_coe_finset,
      Finset.card_filter, hsum, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  rw [heq]
  exact ((Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (measurable_tsum_window_prod hDb hDm (measurable_one.indicator hEm))).comp measurable_swap

private lemma straussNeighborCount_eq_inter_doubleBall {R u y : ℝ} (hy : y ∈ Metric.closedBall u R)
    (x : PointConfig ℝ) :
    straussNeighborCount R y x =
      ((x.pts ∩ Metric.closedBall u (2 * R)) ∩ {z : ℝ | z ≠ y ∧ dist z y ≤ R}).ncard := by
  rw [straussNeighborCount_def]; congr 1; ext z
  simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, Metric.mem_closedBall,
    mem_ofPred_eq]
  refine ⟨fun ⟨⟨hzx, hzy⟩, hzd⟩ ↦ ⟨⟨hzx, (dist_triangle z y u).trans (by
    linarith [Metric.mem_closedBall.mp hy])⟩, hzy, hzd⟩, fun ⟨⟨hzx, _⟩, hzy, hzd⟩ ↦
    ⟨⟨hzx, hzy⟩, hzd⟩⟩

private lemma measurable_geyerExponent_real (R s u : ℝ) (hR : 0 ≤ R) :
    Measurable fun x : PointConfig ℝ ↦ geyerExponent R s u x := by
  let B : Set ℝ := Metric.closedBall u R
  let g_nb : PointConfig ℝ × ℝ → ℕ := fun p ↦
    ((p.1.pts ∩ Metric.closedBall u (2 * R)) ∩ {z : ℝ | z ≠ p.2 ∧ dist z p.2 ≤ R}).ncard
  have hg_nb : Measurable g_nb := measurable_ncard_inter_closedBall_pair R u
  have hg_ins : Measurable fun p : PointConfig ℝ × ℝ ↦ g_nb (p.1.insertPt u, p.2) :=
    hg_nb.comp ((measurable_insertPt_pair.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  let F : PointConfig ℝ × ℝ → ℝ := fun p ↦
    min s (g_nb (p.1.insertPt u, p.2) : ℝ) - min s (g_nb p : ℝ)
  have hF_meas : Measurable F :=
    (measurable_const.min (measurable_from_top.comp hg_ins)).sub
      (measurable_const.min (measurable_from_top.comp hg_nb))
  have hhead : Measurable fun x : PointConfig ℝ ↦ min s (straussNeighborCount R u x : ℝ) :=
    measurable_const.min (measurable_from_top.comp (by
      rw [show straussNeighborCount R u = fun x ↦ g_nb (x, u) from
        funext fun x ↦ straussNeighborCount_eq_inter_doubleBall (Metric.mem_closedBall_self hR) x]
      exact hg_nb.comp (measurable_id.prodMk measurable_const)))
  have htail : Measurable fun x : PointConfig ℝ ↦
      (∑' y : ↑(x.pts ∩ B), ENNReal.ofReal (F (x, y.1))).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_tsum_window_prod Metric.isBounded_closedBall
      Metric.isClosed_closedBall.measurableSet (ENNReal.measurable_ofReal.comp hF_meas)).comp
      (measurable_id.prodMk measurable_id))
  rw [show (fun x : PointConfig ℝ ↦ geyerExponent R s u x) = fun x ↦
      min s (straussNeighborCount R u x : ℝ) +
        (∑' y : ↑(x.pts ∩ B), ENNReal.ofReal (F (x, y.1))).toReal from funext fun x ↦ by
    classical
    have _ : Fintype ↑(x.pts ∩ B) := (x.finite_inter Metric.isBounded_closedBall).fintype
    rw [geyerExponent_eq_sum_windowFinset, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    congr 1
    let e : ↑(x.pts ∩ B) ≃ ↑(x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R))) :=
      Equiv.subtypeEquivRight fun y ↦ (PointConfig.mem_windowFinset x _).symm
    rw [← Finset.sum_coe_sort (x.windowFinset _), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 := straussNeighborCount_eq_inter_doubleBall y.2.2 x
    have h2 := straussNeighborCount_eq_inter_doubleBall y.2.2 (x.insertPt u)
    have hnn : 0 ≤ F (x, y.1) := by
      dsimp only [F, g_nb]; rw [← h1, ← h2]
      exact sub_nonneg.mpr (min_le_min_left s (Nat.cast_le.mpr (straussNeighborCount_mono
        (by rw [PointConfig.pts_insertPt]; exact subset_insert _ _))))
    rw [ENNReal.toReal_ofReal hnn]
    have he : (e y : ℝ) = y.1 := rfl
    dsimp only [F, g_nb]; rw [he, ← h1, ← h2]]
  exact hhead.add htail

private lemma measurable_geyerOpitzExponent_real (R s u : ℝ) (hR : 0 ≤ R) :
    Measurable fun x : PointConfig ℝ ↦ geyerOpitzExponent R s u x := by
  let B : Set ℝ := Metric.closedBall u R
  let g_nb : PointConfig ℝ × ℝ → ℕ := fun p ↦
    ((p.1.pts ∩ Metric.closedBall u (2 * R)) ∩ {z : ℝ | z ≠ p.2 ∧ dist z p.2 ≤ R}).ncard
  have hg_nb : Measurable g_nb := measurable_ncard_inter_closedBall_pair R u
  have hg_ins : Measurable fun p : PointConfig ℝ × ℝ ↦ g_nb (p.1.insertPt u, p.2) :=
    hg_nb.comp ((measurable_insertPt_pair.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  let I_s : Set ℕ := {d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ s}
  let G : PointConfig ℝ × ℝ → ℝ := fun p ↦
    I_s.indicator (fun _ ↦ (1 : ℝ)) (g_nb (p.1.insertPt u, p.2))
  have hG_meas : Measurable G :=
    (measurable_from_top (f := I_s.indicator fun _ ↦ (1 : ℝ))).comp hg_ins
  have hhead : Measurable fun x : PointConfig ℝ ↦ min s (straussNeighborCount R u x : ℝ) :=
    measurable_const.min (measurable_from_top.comp (by
      rw [show straussNeighborCount R u = fun x ↦ g_nb (x, u) from
        funext fun x ↦ straussNeighborCount_eq_inter_doubleBall (Metric.mem_closedBall_self hR) x]
      exact hg_nb.comp (measurable_id.prodMk measurable_const)))
  have htail : Measurable fun x : PointConfig ℝ ↦
      (∑' y : ↑(x.pts ∩ B), ENNReal.ofReal (G (x, y.1))).toReal :=
    ENNReal.measurable_toReal.comp ((measurable_tsum_window_prod Metric.isBounded_closedBall
      Metric.isClosed_closedBall.measurableSet (ENNReal.measurable_ofReal.comp hG_meas)).comp
      (measurable_id.prodMk measurable_id))
  rw [show (fun x : PointConfig ℝ ↦ geyerOpitzExponent R s u x) = fun x ↦
      min s (straussNeighborCount R u x : ℝ) +
        (∑' y : ↑(x.pts ∩ B), ENNReal.ofReal (G (x, y.1))).toReal from funext fun x ↦ by
    classical
    have _ : Fintype ↑(x.pts ∩ B) := (x.finite_inter Metric.isBounded_closedBall).fintype
    rw [geyerOpitzExponent_def]; congr 1
    let w := x.windowFinset (Metric.isBounded_closedBall (x := u) (r := R))
    rw [tsum_subtype x.pts (fun y ↦ B.indicator
      (fun z ↦ I_s.indicator (fun _ ↦ (1 : ℝ)) (straussNeighborCount R z (x.insertPt u))) y),
      tsum_eq_sum (s := w) fun y hy ↦ by
        by_cases hyx : y ∈ x.pts
        · rw [indicator_of_mem hyx]
          exact indicator_of_notMem (fun hyB ↦ hy ((PointConfig.mem_windowFinset x _).mpr
            ⟨hyx, hyB⟩)) _
        · exact indicator_of_notMem hyx _,
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    let e : ↑(x.pts ∩ B) ≃ ↑w :=
      Equiv.subtypeEquivRight fun y ↦ (PointConfig.mem_windowFinset x _).symm
    rw [← Finset.sum_coe_sort w, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hGnn : 0 ≤ G (x, y.1) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have he : (e y : ℝ) = y.1 := rfl
    rw [ENNReal.toReal_ofReal hGnn, he, indicator_of_mem y.2.1, indicator_of_mem y.2.2]
    dsimp only [G, g_nb]
    rw [← straussNeighborCount_eq_inter_doubleBall y.2.2 (x.insertPt u)]]
  exact hhead.add htail

private lemma geyerOpitzExponent_le_geyerExponent_three_halves {x : PointConfig ℝ}
    (hu : (2 : ℝ) ∉ x.pts) :
    geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x ≤ geyerExponent 2 (3 / 2 : ℝ) 2 x := by
  classical
  let w := x.windowFinset (Metric.isBounded_closedBall (x := (2 : ℝ)) (r := 2))
  have hge := geyerExponent_eq_sum_windowFinset 2 (3 / 2 : ℝ) 2 x
  have hop : geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x =
      min (3 / 2 : ℝ) (straussNeighborCount 2 2 x : ℝ) + ∑ y ∈ w,
        ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (3 / 2 : ℝ)}).indicator (fun _ ↦ (1 : ℝ))
          (straussNeighborCount 2 y (x.insertPt 2)) := by
    rw [geyerOpitzExponent_def]; congr 1
    rw [tsum_subtype x.pts, tsum_eq_sum (s := w) fun y hy ↦ by
      by_cases hyx : y ∈ x.pts
      · rw [indicator_of_mem hyx]
        exact indicator_of_notMem (fun hyB ↦ hy ((PointConfig.mem_windowFinset x _).mpr
          ⟨hyx, hyB⟩)) _
      · exact indicator_of_notMem hyx _]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    obtain ⟨hyx, hyB⟩ := (PointConfig.mem_windowFinset x _).mp hy
    rw [indicator_of_mem hyx, indicator_of_mem hyB]
  rw [hge, hop]; refine add_le_add le_rfl (Finset.sum_le_sum fun y hy ↦ ?_)
  obtain ⟨hyx, hyB⟩ := (PointConfig.mem_windowFinset x _).mp hy
  have hne : (2 : ℝ) ≠ y := fun h ↦ hu (h ▸ hyx)
  have h2B : (2 : ℝ) ∈ Metric.closedBall y 2 := by
    rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall]
  have hset : ((x.insertPt 2).pts \ {y}) ∩ Metric.closedBall y 2 =
      insert (2 : ℝ) ((x.pts \ {y}) ∩ Metric.closedBall y 2) := by
    ext v; simp only [PointConfig.pts_insertPt, mem_inter_iff, Set.mem_sdiff, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨⟨hv, hvy⟩, hvb⟩ ↦ hv.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨⟨h, hvy⟩, hvb⟩),
      fun h ↦ h.elim (fun hv ↦ ⟨⟨Or.inl hv, hv ▸ hne⟩, hv ▸ h2B⟩)
        (fun ⟨⟨hv, hvy⟩, hvb⟩ ↦ ⟨⟨Or.inr hv, hvy⟩, hvb⟩)⟩
  have hsucc : straussNeighborCount 2 y (x.insertPt 2) = straussNeighborCount 2 y x + 1 := by
    rw [straussNeighborCount_def, straussNeighborCount_def, hset,
      Set.ncard_insert_of_notMem (fun h : (2 : ℝ) ∈ (x.pts \ {y}) ∩ Metric.closedBall y 2 ↦
        hu h.1.1) ((x.finite_inter Metric.isBounded_closedBall).subset
          (inter_subset_inter_left _ sdiff_subset))]
  rw [hsucc]
  rcases straussNeighborCount 2 y x with _ | k
  · rw [Nat.zero_add, indicator_of_mem (by norm_num)]; norm_num
  · rw [indicator_of_notMem (by
      simp only [mem_ofPred_eq, not_and, not_le]; intro _; push_cast; linarith)]
    exact sub_nonneg.mpr (min_le_min_left _ (by push_cast; linarith))

private lemma geyerExponent_three_halves_le (x : PointConfig ℝ) :
    geyerExponent 2 (3 / 2 : ℝ) 2 x ≤ 11 / 2 := by
  have h := geyerCondIntensity_le_on_real (β := 1) zero_le_one 2 (γ := 2) one_le_two (3 / 2) 2 x
  rw [geyerCondIntensity_def, one_mul, one_mul] at h
  have hceil : (Nat.ceil (3 / 2 : ℝ) : ℝ) = 2 := by
    norm_cast; exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  rw [hceil] at h
  by_contra hlt; push Not at hlt
  exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (by linarith : (3 / 2 : ℝ) + 2 * 2 < _)).not_ge h

private lemma geyerOpitzExponent_nonneg (x : PointConfig ℝ) :
    0 ≤ geyerOpitzExponent 2 (3 / 2 : ℝ) 2 x := by
  rw [geyerOpitzExponent_def]
  exact add_nonneg (le_min (by norm_num) (Nat.cast_nonneg _))
    (tsum_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)

/-- **Erratum 6b (Lemma 4 PPL weight at non-integer `s` on genuine independent thinning)**:
on the unit-rate Poisson process `stripFull` under `stripMeasure` with genuine independent
$1/3$-thinning `(stripTrain p₁, stripVal p₁)` (`p₁ = 1/3 ∈ (0, 1)`, `IsPapangelouGNZ`,
`IsMarkedPapangelouGNZ`, `IndepFun`, `IsCVSplit`), both conditional-expectation integrands are
integrable yet the Geyer PPL weight at `s = 3/2, R = 2, γ = 1/2, u = 2` is not almost surely equal
to the Opitz-exponent conditional expectation of Lemma 4. -/
theorem erratum_lemma4_pplWeight_noninteger_s :
    let P := stripMeasure
    let p₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let X := stripFull
    let X_T := stripTrain p₁
    let X_V := stripVal p₁
    let lhsFn := fun ω' ↦ Real.exp (Real.log (1 / 2) *
      geyerExponent 2 (3 / 2) 2 ((X_T ω').union (X_V ω')) -
      Real.log (1 / 2) * geyerExponent 2 (3 / 2) 2 (X_T ω'))
    let rhsFn := fun ω' ↦ Real.exp (Real.log (1 / 2) *
      geyerOpitzExponent 2 (3 / 2) 2 ((X_T ω').union (X_V ω')) -
      Real.log (1 / 2) * geyerOpitzExponent 2 (3 / 2) 2 (X_T ω'))
    IsProbabilityMeasure P ∧ (0 : ℝ) < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1 ∧
    IsPapangelouGNZ P volume X (fun _ _ ↦ 1) ∧
    IsMarkedPapangelouGNZ P volume X_T X_V (fun _ _ ↦ (p₁ : ℝ)) ∧
    IndepFun X_T X_V P ∧
    (∀ ω, IsCVSplit (X ω) ⟨X_T ω, X_V ω⟩) ∧
    Integrable lhsFn P ∧ Integrable rhsFn P ∧
    ¬ (pplWeight P (geyerCondIntensity 1 2 (1 / 2) (3 / 2)) (fun _ ↦ (p₁ : ℝ)) X_T X_V 2 =ᵐ[P]
      fun ω ↦ (p₁ : ℝ) * P[rhsFn | trainSigma X_T] ω) := by
  intro P p₁ X X_T X_V lhsFn rhsFn
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hunion_eq (ω : PointConfig (ℝ × ℝ)) : (X_T ω).union (X_V ω) = X ω := by
    have hsplit := isCVSplit_iff.mp (isCVSplit_stripFull p₁ ω)
    dsimp only at hsplit
    exact PointConfig.ext <| by
      dsimp only [X, X_T, X_V]
      rw [PointConfig.pts_union, hsplit.2, PointConfig.pts_eraseSet,
        Set.sdiff_union_of_subset hsplit.1]
  have hae_not2 : ∀ᵐ ω ∂P, (2 : ℝ) ∉ (X ω).pts ∧ (2 : ℝ) ∉ (X_T ω).pts ∧ (2 : ℝ) ∉ (X_V ω).pts := by
    have hm2 : MeasurableSet {z : PointConfig ℝ | (2 : ℝ) ∈ z.pts} :=
      measurableSet_mem_pts.preimage (measurable_const.prodMk measurable_id)
    have hfull2 : P {ω | (2 : ℝ) ∈ (X ω).pts} = 0 := by
      rw [show {ω | (2 : ℝ) ∈ (X ω).pts} = X ⁻¹' {z : PointConfig ℝ | (2 : ℝ) ∈ z.pts} from rfl,
        ← Measure.map_apply measurable_stripFull hm2, hasLaw_stripFull.map_eq]
      exact poissonConfigMeasure_mem_pts 1 (volume : Measure ℝ) 2
    filter_upwards [ae_iff.mpr (show P {ω | ¬((2 : ℝ) ∉ (X ω).pts)} = 0 by
      simpa only [not_not] using hfull2)] with ω hω
    refine ⟨hω, fun hT ↦ hω ?_, fun hV ↦ hω ?_⟩
    · rw [← hunion_eq ω, PointConfig.pts_union]; exact Or.inl hT
    · rw [← hunion_eq ω, PointConfig.pts_union]; exact Or.inr hV
  have hlhs_meas : Measurable lhsFn := by
    have heq : lhsFn = fun ω ↦ Real.exp (Real.log (1 / 2) * geyerExponent 2 (3 / 2) 2 (X ω) -
        Real.log (1 / 2) * geyerExponent 2 (3 / 2) 2 (X_T ω)) := funext fun ω ↦ by
      simp [lhsFn, hunion_eq ω]
    rw [heq]; exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_geyerExponent_real 2 (3 / 2) 2 (by norm_num)).comp
        measurable_stripFull)).sub (measurable_const.mul
        ((measurable_geyerExponent_real 2 (3 / 2) 2 (by norm_num)).comp
          (measurable_stripTrain p₁))))
  have hrhs_meas : Measurable rhsFn := by
    have heq : rhsFn = fun ω ↦ Real.exp (Real.log (1 / 2) * geyerOpitzExponent 2 (3 / 2) 2 (X ω) -
        Real.log (1 / 2) * geyerOpitzExponent 2 (3 / 2) 2 (X_T ω)) := funext fun ω ↦ by
      simp [rhsFn, hunion_eq ω]
    rw [heq]; exact Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_geyerOpitzExponent_real 2 (3 / 2) 2 (by norm_num)).comp
        measurable_stripFull)).sub (measurable_const.mul
        ((measurable_geyerOpitzExponent_real 2 (3 / 2) 2 (by norm_num)).comp
          (measurable_stripTrain p₁))))
  let C : ℝ := Real.exp (-Real.log (1 / 2) * (11 / 2))
  have hlhs_int : Integrable lhsFn P := Integrable.of_bound hlhs_meas.aestronglyMeasurable C <|
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 := geyerExponent_nonneg (R := 2) (by norm_num : (0 : ℝ) ≤ 3 / 2) 2
        ((X_T ω).union (X_V ω))
      have h2 := geyerExponent_three_halves_le (X_T ω)
      nlinarith
  have hrhs_int : Integrable rhsFn P := Integrable.of_bound hrhs_meas.aestronglyMeasurable C <|
    hae_not2.mono fun ω ⟨_, hT2, _⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 := geyerOpitzExponent_nonneg ((X_T ω).union (X_V ω))
      have h2 := (geyerOpitzExponent_le_geyerExponent_three_halves hT2).trans
        (geyerExponent_three_halves_le (X_T ω))
      nlinarith
  refine ⟨inferInstance, by norm_num [p₁], by norm_num [p₁], isPapangelouGNZ_stripFull,
    isMarkedPapangelouGNZ_strip p₁, indepFun_stripTrain_stripVal p₁, isCVSplit_stripFull p₁,
    hlhs_int, hrhs_int, fun hae ↦ ?_⟩
  rw [pplWeight_geyerCondIntensity P one_ne_zero 2 (by norm_num) (3 / 2) _ X_T X_V 2] at hae
  have hcond_eq : P[lhsFn | trainSigma X_T] =ᵐ[P] P[rhsFn | trainSigma X_T] :=
    hae.mono fun ω hω ↦ mul_left_cancel₀ (by norm_num [p₁] : (p₁ : ℝ) ≠ 0) hω
  let E_T0 : Set (PointConfig ℝ) := {z | z.pts ∩ Metric.closedBall (2 : ℝ) 4 = ∅}
  have hET0m : MeasurableSet E_T0 :=
    measurableSet_pts_inter_eq_empty Metric.isClosed_closedBall.measurableSet
  let E_T : Set (PointConfig (ℝ × ℝ)) := X_T ⁻¹' E_T0
  have hET_tr : MeasurableSet[trainSigma X_T] E_T := by
    rw [trainSigma_def]; exact ⟨E_T0, hET0m, rfl⟩
  have hETm : MeasurableSet E_T := trainSigma_le (measurable_stripTrain p₁) _ hET_tr
  have hset_eq : ∫ ω in E_T, lhsFn ω ∂P = ∫ ω in E_T, rhsFn ω ∂P := by
    rw [← setIntegral_condExp (trainSigma_le (measurable_stripTrain p₁)) hlhs_int hET_tr,
      ← setIntegral_condExp (trainSigma_le (measurable_stripTrain p₁)) hrhs_int hET_tr]
    exact setIntegral_congr_ae hETm (hcond_eq.mono fun _ h _ ↦ h)
  have hET_simp {ω : PointConfig (ℝ × ℝ)} (hω : ω ∈ E_T) :
      geyerExponent 2 (3 / 2 : ℝ) 2 (X_T ω) = 0 ∧
      geyerOpitzExponent 2 (3 / 2 : ℝ) 2 (X_T ω) = 0 ∧
      geyerExponent 2 (3 / 2 : ℝ) 2 ((X_T ω).union (X_V ω)) =
        geyerExponent 2 (3 / 2 : ℝ) 2 (X_V ω) ∧
      geyerOpitzExponent 2 (3 / 2 : ℝ) 2 ((X_T ω).union (X_V ω)) =
        geyerOpitzExponent 2 (3 / 2 : ℝ) 2 (X_V ω) := by
    have hT0 : ∀ v ∈ (X_T ω).pts, v ∉ Metric.closedBall (2 : ℝ) 4 := fun v hv hvB ↦
      Set.eq_empty_iff_forall_notMem.mp hω v ⟨hv, hvB⟩
    have hnb_eq (y : ℝ) (hy : y ∈ Metric.closedBall (2 : ℝ) 2) (z : PointConfig ℝ)
        (hz : z.pts ∩ Metric.closedBall (2 : ℝ) 4 = ∅) :
        straussNeighborCount 2 y (z.union (X_V ω)) = straussNeighborCount 2 y (X_V ω) ∧
        straussNeighborCount 2 y ((z.union (X_V ω)).insertPt 2) =
          straussNeighborCount 2 y ((X_V ω).insertPt 2) := by
      have hdisj (v : ℝ) (hv : v ∈ z.pts) : v ∉ Metric.closedBall y 2 := fun hvB ↦ by
        have h1 : dist v y ≤ 2 := Metric.mem_closedBall.mp hvB
        have h2 : dist y (2 : ℝ) ≤ 2 := Metric.mem_closedBall.mp hy
        exact Set.eq_empty_iff_forall_notMem.mp hz v ⟨hv, Metric.mem_closedBall.mpr <|
          (dist_triangle v y 2).trans (by linarith)⟩
      constructor
      · rw [straussNeighborCount_def, straussNeighborCount_def]; congr 1; ext v
        simp only [PointConfig.pts_union, mem_inter_iff, Set.mem_sdiff, mem_union]
        exact ⟨fun ⟨⟨hv, hvy⟩, hvB⟩ ↦ ⟨⟨hv.elim (fun h ↦ False.elim (hdisj v h hvB)) id, hvy⟩, hvB⟩,
          fun ⟨⟨hv, hvy⟩, hvB⟩ ↦ ⟨⟨Or.inr hv, hvy⟩, hvB⟩⟩
      · rw [straussNeighborCount_def, straussNeighborCount_def]; congr 1; ext v
        simp only [PointConfig.pts_insertPt, PointConfig.pts_union, mem_inter_iff, Set.mem_sdiff,
          mem_insert_iff, mem_union]
        exact ⟨fun ⟨⟨hv, hvy⟩, hvB⟩ ↦ ⟨⟨hv.elim Or.inl (fun h ↦ Or.inr (h.elim
            (fun h1 ↦ False.elim (hdisj v h1 hvB)) id)), hvy⟩, hvB⟩,
          fun ⟨⟨hv, hvy⟩, hvB⟩ ↦ ⟨⟨hv.elim Or.inl (fun h ↦ Or.inr (Or.inr h)), hvy⟩, hvB⟩⟩
    have hT2 : straussNeighborCount 2 (2 : ℝ) (X_T ω) = 0 := by
      rw [straussNeighborCount_def, Set.ncard_eq_zero ((X_T ω).finite_inter
        Metric.isBounded_closedBall |>.subset (inter_subset_inter_left _ sdiff_subset)),
        eq_empty_iff_forall_notMem]
      rintro v ⟨⟨hv, _⟩, hvB⟩
      exact hT0 v hv (Metric.closedBall_subset_closedBall (by norm_num) hvB)
    have hT_ge : geyerExponent 2 (3 / 2 : ℝ) 2 (X_T ω) = 0 := by
      rw [geyerExponent_def, hT2]
      simp only [Nat.cast_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 3 / 2), zero_add]
      have h0 : (fun y : (X_T ω).pts ↦
          min (3 / 2 : ℝ) (straussNeighborCount 2 y.1 ((X_T ω).insertPt 2) : ℝ) -
            min (3 / 2 : ℝ) (straussNeighborCount 2 y.1 (X_T ω) : ℝ)) = fun _ ↦ 0 :=
        funext fun ⟨y, hy⟩ ↦ by
          rw [straussNeighborCount_insertPt_of_notMem_closedBall _ (fun hyB ↦
            hT0 y hy (Metric.closedBall_subset_closedBall (by norm_num) hyB)), sub_self]
      rw [h0, tsum_zero]
    have hT_op : geyerOpitzExponent 2 (3 / 2 : ℝ) 2 (X_T ω) = 0 := by
      rw [geyerOpitzExponent_def, hT2]
      simp only [Nat.cast_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 3 / 2), zero_add]
      have h0 : (fun y : (X_T ω).pts ↦ (Metric.closedBall (2 : ℝ) 2).indicator
          (fun z ↦ ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (3 / 2 : ℝ)}).indicator (fun _ ↦ (1 : ℝ))
            (straussNeighborCount 2 z ((X_T ω).insertPt 2))) y.1) = fun _ ↦ 0 :=
        funext fun ⟨y, hy⟩ ↦ indicator_of_notMem (fun hyB ↦
          hT0 y hy (Metric.closedBall_subset_closedBall (by norm_num) hyB)) _
      rw [h0, tsum_zero]
    have hw_eq : ((X_T ω).union (X_V ω)).windowFinset
        (Metric.isBounded_closedBall (x := (2 : ℝ)) (r := 2)) =
        (X_V ω).windowFinset (Metric.isBounded_closedBall (x := (2 : ℝ)) (r := 2)) := by
      ext y; simp only [PointConfig.mem_windowFinset, PointConfig.pts_union, mem_union]
      exact ⟨fun ⟨hy, hyB⟩ ↦ ⟨hy.elim (fun h ↦ False.elim (hT0 y h
          (Metric.closedBall_subset_closedBall (by norm_num) hyB))) id, hyB⟩,
        fun ⟨hy, hyB⟩ ↦ ⟨Or.inr hy, hyB⟩⟩
    have hU_ge : geyerExponent 2 (3 / 2 : ℝ) 2 ((X_T ω).union (X_V ω)) =
        geyerExponent 2 (3 / 2 : ℝ) 2 (X_V ω) := by
      rw [geyerExponent_eq_sum_windowFinset, geyerExponent_eq_sum_windowFinset,
        (hnb_eq 2 (Metric.mem_closedBall_self (by norm_num)) (X_T ω) hω).1, hw_eq]
      congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyB := ((PointConfig.mem_windowFinset _ _).mp hy).2
      rw [(hnb_eq y hyB (X_T ω) hω).1, (hnb_eq y hyB (X_T ω) hω).2]
    have hU_op : geyerOpitzExponent 2 (3 / 2 : ℝ) 2 ((X_T ω).union (X_V ω)) =
        geyerOpitzExponent 2 (3 / 2 : ℝ) 2 (X_V ω) := by
      classical
      rw [geyerOpitzExponent_def, geyerOpitzExponent_def,
        (hnb_eq 2 (Metric.mem_closedBall_self (by norm_num)) (X_T ω) hω).1]
      congr 1
      let w := (X_V ω).windowFinset (Metric.isBounded_closedBall (x := (2 : ℝ)) (r := 2))
      rw [tsum_subtype ((X_T ω).union (X_V ω)).pts, tsum_subtype (X_V ω).pts,
        tsum_eq_sum (s := w) fun y hy ↦ by
          by_cases hyU : y ∈ ((X_T ω).union (X_V ω)).pts
          · rw [indicator_of_mem hyU]; exact indicator_of_notMem (fun hyB ↦ hy <| by
              dsimp only [w]; rw [← hw_eq]
              exact (PointConfig.mem_windowFinset _ _).mpr ⟨hyU, hyB⟩) _
          · exact indicator_of_notMem hyU _,
        tsum_eq_sum (s := w) fun y hy ↦ by
          by_cases hyV : y ∈ (X_V ω).pts
          · rw [indicator_of_mem hyV]; exact indicator_of_notMem (fun hyB ↦
              hy ((PointConfig.mem_windowFinset _ _).mpr ⟨hyV, hyB⟩)) _
          · exact indicator_of_notMem hyV _]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨hyV, hyB⟩ := (PointConfig.mem_windowFinset _ _).mp hy
      have hyU : y ∈ ((X_T ω).union (X_V ω)).pts := by
        rw [PointConfig.pts_union]; exact Or.inr hyV
      rw [indicator_of_mem hyU, indicator_of_mem hyB, indicator_of_mem hyV, indicator_of_mem hyB,
        (hnb_eq y hyB (X_T ω) hω).2]
    exact ⟨hT_ge, hT_op, hU_ge, hU_op⟩
  have hdiff_nn : ∀ᵐ ω ∂P.restrict E_T, 0 ≤ rhsFn ω - lhsFn ω := by
    filter_upwards [ae_restrict_mem hETm, ae_restrict_of_ae hae_not2] with ω hω ⟨_, _, hV2⟩
    obtain ⟨h1, h2, h3, h4⟩ := hET_simp hω
    dsimp only [lhsFn, rhsFn]; rw [h1, h2, h3, h4, mul_zero, sub_zero, sub_zero]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (geyerOpitzExponent_le_geyerExponent_three_halves hV2) hlog_neg.le))
  let A₁ : Set ℝ := Ico (0 : ℝ) 1
  let A₂ : Set ℝ := Icc (-2 : ℝ) 6 \ A₁
  let E_V0 : Set (PointConfig ℝ) := {z | (z.pts ∩ A₁).ncard = 2 ∧ z.pts ∩ A₂ = ∅}
  have hEV0m : MeasurableSet E_V0 :=
    ((measurable_ncard_inter_of_isBounded (Metric.isBounded_Ico 0 1) measurableSet_Ico)
      (measurableSet_singleton 2)).inter
      (measurableSet_pts_inter_eq_empty (measurableSet_Icc.diff measurableSet_Ico))
  let E_V : Set (PointConfig (ℝ × ℝ)) := X_V ⁻¹' E_V0
  have hEVm : MeasurableSet E_V := measurable_stripVal p₁ hEV0m
  have hgap_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) - (1 / 2 : ℝ) ^ (5 / 2 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num))
  have hEV_gap {ω : PointConfig (ℝ × ℝ)} (hωT : ω ∈ E_T) (hωV : ω ∈ E_V) :
      rhsFn ω - lhsFn ω = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) - (1 / 2 : ℝ) ^ (5 / 2 : ℝ) := by
    obtain ⟨hT1, hT2, hU1, hU2⟩ := hET_simp hωT
    obtain ⟨hcard, hA2⟩ := hωV
    obtain ⟨y₁, y₂, hne, hpair⟩ := Set.ncard_eq_two.mp hcard
    have hy1_mem : y₁ ∈ (X_V ω).pts ∩ A₁ := hpair ▸ mem_insert y₁ {y₂}
    have hy2_mem : y₂ ∈ (X_V ω).pts ∩ A₁ := hpair ▸ mem_insert_of_mem y₁ (mem_singleton y₂)
    have hV_Icc : (X_V ω).pts ∩ Icc (-2 : ℝ) 6 = {y₁, y₂} := by
      ext v; simp only [mem_inter_iff]
      refine ⟨fun ⟨hv, hvI⟩ ↦ ?_, fun hv ↦ ?_⟩
      · by_cases hvA1 : v ∈ A₁
        · exact hpair ▸ ⟨hv, hvA1⟩
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hA2 v ⟨hv, hvI, hvA1⟩)
      · rcases hv with rfl | rfl
        · exact ⟨hy1_mem.1, by linarith [hy1_mem.2.1], by linarith [hy1_mem.2.2]⟩
        · exact ⟨hy2_mem.1, by linarith [hy2_mem.2.1], by linarith [hy2_mem.2.2]⟩
    have hy_in_22 (y : ℝ) (hy : y ∈ A₁) : y ∈ Metric.closedBall (2 : ℝ) 2 := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hball_sub {y : ℝ} (hy : y ∈ A₁) : Metric.closedBall y 2 ⊆ Icc (-2 : ℝ) 6 := fun v hv ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hv
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2_not : (2 : ℝ) ∉ (X_V ω).pts := fun h2 ↦ Set.eq_empty_iff_forall_notMem.mp hA2 2
      ⟨h2, ⟨by norm_num, by norm_num⟩, fun h ↦ by linarith [h.2]⟩
    have hd2 : straussNeighborCount 2 (2 : ℝ) (X_V ω) = 2 := by
      rw [straussNeighborCount_def, show ((X_V ω).pts \ {2}) ∩ Metric.closedBall 2 2 = {y₁, y₂} by
        ext v; simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
        refine ⟨fun ⟨⟨hv, _⟩, hvB⟩ ↦ ?_, fun hv ↦ ?_⟩
        · have hvI : v ∈ Icc (-2 : ℝ) 6 := by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hvB
            exact ⟨by linarith, by linarith⟩
          exact hV_Icc ▸ ⟨hv, hvI⟩
        · rcases hv with h | h
          · rw [h]; exact ⟨⟨hy1_mem.1, by linarith [hy1_mem.2.2]⟩, hy_in_22 y₁ hy1_mem.2⟩
          · rw [h]; exact ⟨⟨hy2_mem.1, by linarith [hy2_mem.2.2]⟩, hy_in_22 y₂ hy2_mem.2⟩,
        Set.ncard_pair hne]
    have hd_y {a b : ℝ} (hab : a ≠ b) (ha : a ∈ A₁) (hb : b ∈ A₁)
        (hpair' : {y₁, y₂} = ({a, b} : Set ℝ)) :
        straussNeighborCount 2 a (X_V ω) = 1 ∧
        straussNeighborCount 2 a ((X_V ω).insertPt 2) = 2 := by
      have haV : a ∈ (X_V ω).pts := (hV_Icc ▸ (hpair' ▸ mem_insert a {b})).1
      have hbV : b ∈ (X_V ω).pts := (hV_Icc ▸ (hpair' ▸ mem_insert_of_mem a (mem_singleton b))).1
      have hdab : dist b a ≤ 2 := by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have h2a : dist (2 : ℝ) a ≤ 2 := by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2]
      have h1 : straussNeighborCount 2 a (X_V ω) = 1 := by
        rw [straussNeighborCount_def, show ((X_V ω).pts \ {a}) ∩ Metric.closedBall a 2 = {b} by
          ext v; simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
          refine ⟨fun ⟨⟨hv, hva⟩, hvB⟩ ↦ ?_, fun hv ↦ by
            rw [hv]; exact ⟨⟨hbV, hab.symm⟩, hdab⟩⟩
          have hv2 : v ∈ ({a, b} : Set ℝ) := hpair' ▸ hV_Icc ▸ ⟨hv, hball_sub ha hvB⟩
          exact hv2.elim (fun h ↦ False.elim (hva h)) id, Set.ncard_singleton]
      have h2 : straussNeighborCount 2 a ((X_V ω).insertPt 2) = 2 := by
        rw [straussNeighborCount_def, show (((X_V ω).insertPt 2).pts \ {a}) ∩
            Metric.closedBall a 2 = {2, b} by
          ext v; simp only [PointConfig.pts_insertPt, mem_inter_iff, Set.mem_sdiff,
            mem_insert_iff, mem_singleton_iff]
          refine ⟨fun ⟨⟨hv, hva⟩, hvB⟩ ↦ hv.elim Or.inl fun hvX ↦ ?_, fun hv ↦ hv.elim
            (fun h ↦ by rw [h]; exact ⟨⟨Or.inl rfl, by linarith [ha.2]⟩, h2a⟩)
            (fun h ↦ by rw [h]; exact ⟨⟨Or.inr hbV, hab.symm⟩, hdab⟩)⟩
          have hv2 : v ∈ ({a, b} : Set ℝ) := hpair' ▸ hV_Icc ▸ ⟨hvX, hball_sub ha hvB⟩
          exact Or.inr (hv2.elim (fun h ↦ False.elim (hva h)) id),
          Set.ncard_pair (by linarith [hb.2])]
      exact ⟨h1, h2⟩
    have hdy1 := hd_y hne hy1_mem.2 hy2_mem.2 rfl
    have hdy2 := hd_y hne.symm hy2_mem.2 hy1_mem.2 (Set.pair_comm y₁ y₂)
    have hwf : (X_V ω).windowFinset (Metric.isBounded_closedBall (x := (2 : ℝ)) (r := 2)) =
        {y₁, y₂} := by
      ext v; simp only [PointConfig.mem_windowFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hv, hvB⟩ ↦ ?_, fun hv ↦ hv.elim
        (fun h ↦ by rw [h]; exact ⟨hy1_mem.1, hy_in_22 y₁ hy1_mem.2⟩)
        (fun h ↦ by rw [h]; exact ⟨hy2_mem.1, hy_in_22 y₂ hy2_mem.2⟩)⟩
      have hvI : v ∈ Icc (-2 : ℝ) 6 := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hvB; exact ⟨by linarith, by linarith⟩
      have hvpair : v ∈ ({y₁, y₂} : Set ℝ) := hV_Icc ▸ ⟨hv, hvI⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using hvpair
    have hge_val : geyerExponent 2 (3 / 2 : ℝ) 2 (X_V ω) = 5 / 2 := by
      rw [geyerExponent_eq_sum_windowFinset, hd2, hwf, Finset.sum_pair hne,
        hdy1.1, hdy1.2, hdy2.1, hdy2.2]; norm_num
    have hop_val : geyerOpitzExponent 2 (3 / 2 : ℝ) 2 (X_V ω) = 3 / 2 := by
      classical
      rw [geyerOpitzExponent_def, hd2, tsum_subtype (X_V ω).pts,
        tsum_eq_sum (s := ({y₁, y₂} : Finset ℝ))
        fun y hy ↦ by
          by_cases hyV : y ∈ (X_V ω).pts
          · rw [indicator_of_mem hyV]
            exact indicator_of_notMem (fun hyB ↦ hy (hwf ▸ (PointConfig.mem_windowFinset _ _).mpr
              ⟨hyV, hyB⟩)) _
          · exact indicator_of_notMem hyV _, Finset.sum_pair hne,
        indicator_of_mem hy1_mem.1, indicator_of_mem (hy_in_22 y₁ hy1_mem.2), hdy1.2,
        indicator_of_notMem (by norm_num), indicator_of_mem hy2_mem.1,
        indicator_of_mem (hy_in_22 y₂ hy2_mem.2), hdy2.2, indicator_of_notMem (by norm_num)]
      norm_num
    dsimp only [lhsFn, rhsFn]
    rw [hT1, hT2, hU1, hU2, hge_val, hop_val, mul_zero, sub_zero, sub_zero,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hET_pos : 0 < P E_T := by
    rw [show E_T = X_T ⁻¹' E_T0 from rfl, ← Measure.map_apply (measurable_stripTrain p₁) hET0m,
      (hasLaw_stripTrain p₁).map_eq]
    dsimp only [E_T0]
    erw [poissonConfigMeasure_inter_eq_empty _ volume Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Metric.isBounded_closedBall.measure_lt_top.ne))))
  have hEV_pos : 0 < P E_V := by
    let zV : ℝ≥0 := ⟨(p₁ : ℝ), p₁.2.1⟩
    let Q := poissonConfigMeasure zV (volume : Measure ℝ)
    have hQeq : P E_V = Q E_V0 := by
      rw [show E_V = X_V ⁻¹' E_V0 from rfl, ← Measure.map_apply (measurable_stripVal p₁) hEV0m,
        (hasLaw_stripVal p₁).map_eq]
    rw [hQeq]
    have hA1m : MeasurableSet A₁ := measurableSet_Ico
    have hA2m : MeasurableSet A₂ := measurableSet_Icc.diff measurableSet_Ico
    have hA1b : IsBounded A₁ := Metric.isBounded_Ico 0 1
    have hA2b : IsBounded A₂ := (Metric.isBounded_Icc (-2) 6).subset sdiff_subset
    have hdisj : Pairwise (Disjoint on ![A₁, A₂]) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_sdiff_self_right
      · exact disjoint_sdiff_self_left
      · exact absurd rfl hij
    have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure zV (volume : Measure ℝ)
    have hind := hprm.iIndepFun (A := ![A₁, A₂])
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by
        fin_cases i <;>
          exact ENNReal.mul_lt_top ENNReal.coe_lt_top
            (by first | exact hA1b.measure_lt_top | exact hA2b.measure_lt_top))
      hdisj
    have hEV0_eq : E_V0 = {z : PointConfig ℝ | z.toMeasure A₁ = 2} ∩
        {z : PointConfig ℝ | z.toMeasure A₂ = 0} := by
      ext z; simp only [E_V0, mem_ofPred_eq, mem_inter_iff]
      rw [z.toMeasure_apply hA1m, z.toMeasure_apply hA2m,
        ← (z.finite_inter hA1b).cast_ncard_eq, ← (z.finite_inter hA2b).cast_ncard_eq,
        ENat.toENNReal_coe, ENat.toENNReal_coe, Nat.cast_eq_zero,
        Set.ncard_eq_zero (z.finite_inter hA2b)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, h2⟩⟩
    have hmul : Q E_V0 = Q {z : PointConfig ℝ | z.toMeasure A₁ = 2} *
        Q {z : PointConfig ℝ | z.toMeasure A₂ = 0} := by
      have hind01 := hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)
      rw [hEV0_eq]
      exact hind01.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 2)
        (measurableSet_singleton 0)
    rw [hmul]; refine ENNReal.mul_pos ?_ ?_
    · have hlaw1 := hprm.hasLaw hA1m (ENNReal.mul_lt_top ENNReal.coe_lt_top hA1b.measure_lt_top)
      have hr1 : ((zV • (volume : Measure ℝ)) A₁).toNNReal = zV := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one, mul_one, ENNReal.toNNReal_coe]
      have hm1 : Measurable fun z : PointConfig ℝ ↦ z.toMeasure A₁ :=
        (Measure.measurable_coe hA1m).comp PointConfig.measurable_toMeasure
      rw [show {z : PointConfig ℝ | z.toMeasure A₁ = 2} =
          (fun z : PointConfig ℝ ↦ z.toMeasure A₁) ⁻¹' {(2 : ℝ≥0∞)} from rfl,
        ← Measure.map_apply hm1 (measurableSet_singleton _)]
      dsimp only [Q]
      rw [hlaw1.map_eq, Measure.map_apply measurable_from_top (measurableSet_singleton _),
        show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(2 : ℝ≥0∞)} = {2} from by
          ext n; simp only [mem_preimage, mem_singleton_iff]; exact_mod_cast Iff.rfl, hr1]
      exact (poissonMeasure_singleton_ne_zero_iff zV 2).mpr (Or.inl fun h ↦ by
        have h1 : (zV : ℝ) = 0 := congrArg NNReal.toReal h
        change (1 / 3 : ℝ) = 0 at h1; norm_num at h1)
    · rw [show {z : PointConfig ℝ | z.toMeasure A₂ = 0} = {z : PointConfig ℝ | z.pts ∩ A₂ = ∅} by
        ext z; rw [mem_ofPred_eq, mem_ofPred_eq, z.toMeasure_apply hA2m,
          ← (z.finite_inter hA2b).cast_ncard_eq, ENat.toENNReal_coe, Nat.cast_eq_zero,
          Set.ncard_eq_zero (z.finite_inter hA2b)],
        poissonConfigMeasure_inter_eq_empty _ volume hA2m]
      exact (ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hA2b.measure_lt_top.ne)))).ne'
  have hETV_pos : 0 < P.real (E_T ∩ E_V) := by
    have hm : P (E_T ∩ E_V) = P E_T * P E_V :=
      (indepFun_stripTrain_stripVal p₁).measure_inter_preimage_eq_mul _ _ hET0m hEV0m
    rw [measureReal_def, hm]
    exact ENNReal.toReal_pos (ENNReal.mul_pos hET_pos.ne' hEV_pos.ne').ne'
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hzero : ∫ ω in E_T, (rhsFn ω - lhsFn ω) ∂P = 0 := by
    rw [integral_sub hrhs_int.integrableOn hlhs_int.integrableOn, hset_eq, sub_self]
  have hle : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ) - (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) * P.real (E_T ∩ E_V) ≤
      ∫ ω in E_T, (rhsFn ω - lhsFn ω) ∂P := by
    have hsub := setIntegral_mono_set (s := E_T ∩ E_V) (hrhs_int.sub hlhs_int).integrableOn
      hdiff_nn (Eventually.of_forall inter_subset_left)
    simp_rw [Pi.sub_apply] at hsub
    refine le_trans ?_ hsub
    rw [setIntegral_congr_fun (hETm.inter hEVm) fun ω hω ↦ hEV_gap hω.1 hω.2,
      setIntegral_const, smul_eq_mul, mul_comm]
  linarith [mul_pos hgap_pos hETV_pos]

/-- **Erratum 6c (Lemma 4 membership `u ∉ x`)**: `u ∉ x.pts` is also required in Lemma 4; for
`x = {0, 1/2}`, `R = 1`, `s = 1`, and `u = 0 ∈ x.pts`,
`geyerExponent = 1 ≠ 3 = geyerOpitzExponent`. -/
theorem erratum_lemma4_mem_configuration :
    let x : PointConfig ℝ := PointConfig.ofFinset {0, 1 / 2}
    (0 : ℝ) ∈ x.pts ∧
    geyerExponent 1 (1 : ℕ) 0 x = 1 ∧
    geyerOpitzExponent 1 (1 : ℕ) 0 x = 3 ∧
    geyerExponent 1 (1 : ℕ) 0 x ≠ geyerOpitzExponent 1 (1 : ℕ) 0 x := by
  intro x
  have hins : x.insertPt 0 = x := PointConfig.ext <| by simp [x, PointConfig.pts_insertPt]
  have hd0 : straussNeighborCount 1 (0 : ℝ) x = 1 := by
    change straussNeighborCount 1 0 (PointConfig.ofFinset {0, 1 / 2}) = 1
    rw [straussNeighborCount_ofFinset, Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hd_half : straussNeighborCount 1 (1 / 2 : ℝ) x = 1 := by
    change straussNeighborCount 1 (1 / 2) (PointConfig.ofFinset {0, 1 / 2}) = 1
    rw [straussNeighborCount_ofFinset, Finset.sum_pair (by norm_num)]; split_ifs <;> norm_num at *
  have hge : geyerExponent 1 (1 : ℕ) 0 x = 1 := by
    rw [geyerExponent_def, hins, hd0]
    simp only [sub_self, tsum_zero, add_zero, Nat.cast_one, min_self]
  have hop : geyerOpitzExponent 1 (1 : ℕ) 0 x = 3 := by
    let g : ℝ → ℝ := fun z ↦ (Metric.closedBall (0 : ℝ) 1).indicator
      (fun w ↦ ({d : ℕ | (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 : ℕ)}).indicator (fun _ ↦ (1 : ℝ))
        (straussNeighborCount 1 w (x.insertPt 0))) z
    have h0 : g 0 = 1 := by
      dsimp only [g]; rw [hins, indicator_of_mem (by simp [Metric.mem_closedBall]), hd0,
        indicator_of_mem (by norm_num)]
    have hhalf : g (1 / 2) = 1 := by
      dsimp only [g]
      rw [hins, indicator_of_mem (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num),
        hd_half, indicator_of_mem (by norm_num)]
    rw [geyerOpitzExponent_def, hd0, tsum_subtype x.pts g,
      tsum_eq_sum (s := ({(0 : ℝ), 1 / 2} : Finset ℝ))
        (fun y hy ↦ indicator_of_notMem (by simpa [x] using hy) _),
      Finset.sum_pair (by norm_num), indicator_of_mem (by simp [x]),
      indicator_of_mem (by simp [x]), h0, hhalf]; norm_num
  refine ⟨by simp [x], hge, hop, by rw [hge, hop]; norm_num⟩

end Lemma4Counterexamples

end Papers.arxiv_2405_19523
