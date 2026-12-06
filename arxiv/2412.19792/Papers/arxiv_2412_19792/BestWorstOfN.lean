module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v1), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.StochasticBandit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2412_19792.CalibratedProcedures
public import Papers.arxiv_2412_19792.CoupledFixedPoint
public import Papers.arxiv_2412_19792.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2412_19792.RewardCalibration

/-!
# Best-of-N and Worst-of-N Inference-Time Procedures (`arXiv:2412.19792v1`)

Formalizes Section 4.3 (`lem:bofn_wofn`, `thm:wr_kl_bon_won`, `ctrl_new.tex:164-226`,
`app_proof.tex:120-138, 208-210`) of Balashankar et al., *InfAlign: Inference-aware language
model alignment* (`arXiv:2412.19792v1`), and connects the closed-form formulas directly to the
variational functionals `bonFunctional`, `wonFunctional`, and `densityKL` on the canonical `[0, 1]`
continuous language model.

## Main definitions

- `Papers.arxiv_2412_19792.argMaxIndex`, `argMinIndex`: canonical smallest-index maximizer and
  minimizer of a finite tuple `f : Fin N → ℝ` (`0 < N`), built on `ProbabilityTheory.argmaxFin`.
- `Papers.arxiv_2412_19792.bestOfNSelector`, `worstOfNSelector`: `N`-sample Best-of-N and
  Worst-of-N selection maps on `Fin N → Y`.
- `Papers.arxiv_2412_19792.bestOfNPolicy`, `worstOfNPolicy`: induced pushforward policies under
  the product measure `Measure.pi (fun _ : Fin N ↦ μ)`.
- `Papers.arxiv_2412_19792.ctrlDensity`: normalized tilted density
  `u ↦ Real.exp (Φ u / β) / ctrlPartition Φ β` on `[0, 1]`.

## Main results

- `Papers.arxiv_2412_19792.measurable_bestOfNSelector`,
  `Papers.arxiv_2412_19792.measurable_worstOfNSelector`: measurability of selectors.
- `Papers.arxiv_2412_19792.lem_bofn_density`, `Papers.arxiv_2412_19792.lem_wofn_density`:
  explicit Radon–Nikodym density formulas (`lem:bofn_wofn`).
- `Papers.arxiv_2412_19792.isCalibratedProcedure_bestOfN`,
  `Papers.arxiv_2412_19792.isCalibratedProcedure_worstOfN`: calibration of `BoN` and `WoN`.
- `Papers.arxiv_2412_19792.thm_wr_bon`, `thm_wr_won`, `thm_kl_bon_won`, `thm_wr_kl_bon_won`:
  closed-form inference-time win rate and KL divergence formulas (`thm:wr_kl_bon_won`).
- `Papers.arxiv_2412_19792.inferenceWinRate_bestOfN_eq_bonFunctional`,
  `Papers.arxiv_2412_19792.inferenceWinRate_worstOfN_eq_wonFunctional`,
  `Papers.arxiv_2412_19792.klDiv_ctrlPolicy_eq_densityKL`,
  `Papers.arxiv_2412_19792.canonical_uniform_ctrl_bon_won`,
  `Papers.arxiv_2412_19792.cor_coupled_bon_of_infAlignMaximizer`,
  `Papers.arxiv_2412_19792.cor_coupled_won_of_infAlignMaximizer`: policy-level bridge to
  `CoupledFixedPoint` deriving `cor:coupled_won` from `IsInfAlignMaximizer`.
- `Papers.arxiv_2412_19792.nonvacuity_continuous_ctrl_bon_won`,
  `Papers.arxiv_2412_19792.nonvacuity_cor_coupled_policy_bon_won`: joint non-vacuity witnesses on
  `TauCeti.Probability.uniformMeasure 0 1`.

All results in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_19792

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section SelectorsAndPolicies

/-- Canonical index maximizing `f : Fin N → ℝ` via `ProbabilityTheory.argmaxFin`. -/
@[expose]
noncomputable def argMaxIndex {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) : Fin N :=
  let _ : NeZero N := ⟨hN.ne'⟩
  ProbabilityTheory.argmaxFin f

/-- Unfolding characterization of `argMaxIndex`. -/
theorem argMaxIndex_def {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    argMaxIndex hN f = @ProbabilityTheory.argmaxFin N ⟨hN.ne'⟩ f :=
  rfl

theorem le_apply_argMaxIndex {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (j : Fin N) :
    f j ≤ f (argMaxIndex hN f) :=
  @ProbabilityTheory.le_argmaxFin N ⟨hN.ne'⟩ f j

/-- Canonical index minimizing `f : Fin N → ℝ` via `ProbabilityTheory.argmaxFin (-f)`. -/
@[expose]
noncomputable def argMinIndex {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) : Fin N :=
  let _ : NeZero N := ⟨hN.ne'⟩
  ProbabilityTheory.argmaxFin (-f)

/-- Unfolding characterization of `argMinIndex`. -/
theorem argMinIndex_def {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    argMinIndex hN f = @ProbabilityTheory.argmaxFin N ⟨hN.ne'⟩ (-f) :=
  rfl

theorem apply_argMinIndex_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (j : Fin N) :
    f (argMinIndex hN f) ≤ f j := by
  have h := @ProbabilityTheory.le_argmaxFin N ⟨hN.ne'⟩ (-f) j
  simp only [Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-- Best-of-N selector picking the reward-maximizing response from `N` samples
(`ctrl_new.tex:174`). -/
noncomputable def bestOfNSelector {X Y : Type*} {N : ℕ} (hN : 0 < N) (r : X → Y → ℝ)
    (x : X) (ys : Fin N → Y) : Y :=
  ys (argMaxIndex hN (fun i ↦ r x (ys i)))

theorem bestOfNSelector_def {X Y : Type*} {N : ℕ} (hN : 0 < N) (r : X → Y → ℝ)
    (x : X) (ys : Fin N → Y) :
    bestOfNSelector hN r x ys = ys (argMaxIndex hN (fun i ↦ r x (ys i))) := by
  rfl

/-- Worst-of-N selector picking the reward-minimizing response from `N` samples
(`ctrl_new.tex:181`). -/
noncomputable def worstOfNSelector {X Y : Type*} {N : ℕ} (hN : 0 < N) (r : X → Y → ℝ)
    (x : X) (ys : Fin N → Y) : Y :=
  ys (argMinIndex hN (fun i ↦ r x (ys i)))

theorem worstOfNSelector_def {X Y : Type*} {N : ℕ} (hN : 0 < N) (r : X → Y → ℝ)
    (x : X) (ys : Fin N → Y) :
    worstOfNSelector hN r x ys = ys (argMinIndex hN (fun i ↦ r x (ys i))) := by
  rfl

/-- Best-of-N inference-time policy (`ctrl_new.tex:172-177`). -/
noncomputable def bestOfNPolicy {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (μ : Measure Y) : Measure Y :=
  (Measure.pi (fun _ : Fin N ↦ μ)).map (bestOfNSelector hN r x)

theorem bestOfNPolicy_def {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (μ : Measure Y) :
    bestOfNPolicy hN r x μ = (Measure.pi (fun _ : Fin N ↦ μ)).map (bestOfNSelector hN r x) := by
  rfl

/-- Worst-of-N inference-time policy (`ctrl_new.tex:179-183`). -/
noncomputable def worstOfNPolicy {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (μ : Measure Y) : Measure Y :=
  (Measure.pi (fun _ : Fin N ↦ μ)).map (worstOfNSelector hN r x)

theorem worstOfNPolicy_def {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (μ : Measure Y) :
    worstOfNPolicy hN r x μ = (Measure.pi (fun _ : Fin N ↦ μ)).map (worstOfNSelector hN r x) := by
  rfl

private lemma measurableSet_argMaxIndex_eq {X Y : Type*} [MeasurableSpace Y] {N : ℕ}
    (hN : 0 < N) {r : X → Y → ℝ} {x : X} (hr : Measurable (r x)) (k : Fin N) :
    MeasurableSet {ys : Fin N → Y | argMaxIndex hN (fun i ↦ r x (ys i)) = k} := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hcomp : Measurable (fun ys : Fin N → Y ↦ argMaxIndex hN (fun i ↦ r x (ys i))) := by
    simp_rw [argMaxIndex_def]
    exact ProbabilityTheory.measurable_argmaxFin.comp
      (Measurable.of_eval fun i ↦ hr.comp (measurable_pi_apply i))
  exact hcomp (measurableSet_singleton k)

private lemma measurableSet_argMinIndex_eq {X Y : Type*} [MeasurableSpace Y] {N : ℕ}
    (hN : 0 < N) {r : X → Y → ℝ} {x : X} (hr : Measurable (r x)) (k : Fin N) :
    MeasurableSet {ys : Fin N → Y | argMinIndex hN (fun i ↦ r x (ys i)) = k} := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hcomp : Measurable (fun ys : Fin N → Y ↦ argMinIndex hN (fun i ↦ r x (ys i))) := by
    simp_rw [argMinIndex_def]
    exact ProbabilityTheory.measurable_argmaxFin.comp
      (Measurable.of_eval fun i ↦ (hr.comp (measurable_pi_apply i)).neg)
  exact hcomp (measurableSet_singleton k)

private lemma bestOfNSelector_preimage {X Y : Type*} {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (s : Set Y) :
    bestOfNSelector hN r x ⁻¹' s =
      ⋃ k ∈ (Finset.univ : Finset (Fin N)),
        ({ys : Fin N → Y | argMaxIndex hN (fun i ↦ r x (ys i)) = k} ∩ Function.eval k ⁻¹' s) := by
  ext ys
  simp only [Set.mem_preimage, bestOfNSelector_def, Set.mem_iUnion₂, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Function.eval]
  constructor
  · intro h
    exact ⟨argMaxIndex hN (fun i ↦ r x (ys i)), by simp, rfl, h⟩
  · rintro ⟨k, -, hk, hmem⟩
    rwa [hk]

private lemma worstOfNSelector_preimage {X Y : Type*} {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) (x : X) (s : Set Y) :
    worstOfNSelector hN r x ⁻¹' s =
      ⋃ k ∈ (Finset.univ : Finset (Fin N)),
        ({ys : Fin N → Y | argMinIndex hN (fun i ↦ r x (ys i)) = k} ∩ Function.eval k ⁻¹' s) := by
  ext ys
  simp only [Set.mem_preimage, worstOfNSelector_def, Set.mem_iUnion₂, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Function.eval]
  constructor
  · intro h
    exact ⟨argMinIndex hN (fun i ↦ r x (ys i)), by simp, rfl, h⟩
  · rintro ⟨k, -, hk, hmem⟩
    rwa [hk]

/-- Measurability of `bestOfNSelector` when `r x` is measurable. -/
theorem measurable_bestOfNSelector {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x)) :
    Measurable (bestOfNSelector hN r x) := by
  intro s hs
  rw [bestOfNSelector_preimage]
  refine Finset.measurableSet_biUnion Finset.univ fun k _ ↦ ?_
  exact (measurableSet_argMaxIndex_eq hN hr k).inter (measurable_pi_apply k hs)

/-- Measurability of `worstOfNSelector` when `r x` is measurable. -/
theorem measurable_worstOfNSelector {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x)) :
    Measurable (worstOfNSelector hN r x) := by
  intro s hs
  rw [worstOfNSelector_preimage]
  refine Finset.measurableSet_biUnion Finset.univ fun k _ ↦ ?_
  exact (measurableSet_argMinIndex_eq hN hr k).inter (measurable_pi_apply k hs)

end SelectorsAndPolicies

section DensityAndCalibration

private lemma measure_eq_zero_of_continuous {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) (y : Y) :
    μ {z | r x z = r x y} = 0 := by
  obtain ⟨_, hr, hnull⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hpre : {z | r x z = r x y} = (r x) ⁻¹' {r x y} := rfl
  rw [hpre, ← Measure.map_apply hr (measurableSet_singleton _)]
  exact measure_singleton (r x y)

private lemma measure_lt_eq_calibratedReward {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) (y : Y) :
    μ {z | r x z < r x y} = ENNReal.ofReal (calibratedReward r μ x y) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hzero : μ {z | r x y = r x z} = 0 := by
    have heq : {z | r x y = r x z} = {z | r x z = r x y} := by
      ext z; simp [eq_comm]
    rw [heq]
    exact measure_eq_zero_of_continuous hc y
  have hzero_real : μ.real {z | r x y = r x z} = 0 := by simp [Measure.real, hzero]
  rw [calibratedReward_eq_measureReal hr μ y, hzero_real, mul_zero, add_zero, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma measure_le_eq_calibratedReward {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) (y : Y) :
    μ {z | r x z ≤ r x y} = ENNReal.ofReal (calibratedReward r μ x y) := by
  rw [← measure_lt_eq_calibratedReward hc y]
  refine le_antisymm ?_ (measure_mono fun z (hz : r x z < r x y) ↦ hz.le)
  have hsub : {z | r x z ≤ r x y} ⊆ {z | r x z < r x y} ∪ {z | r x z = r x y} :=
    fun z (hz : r x z ≤ r x y) ↦ hz.lt_or_eq
  calc
    μ {z | r x z ≤ r x y} ≤ μ ({z | r x z < r x y} ∪ {z | r x z = r x y}) := measure_mono hsub
    _ ≤ μ {z | r x z < r x y} + μ {z | r x z = r x y} := measure_union_le _ _
    _ = μ {z | r x z < r x y} := by rw [measure_eq_zero_of_continuous hc y, add_zero]

private lemma measure_gt_eq_one_sub_calibratedReward {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) (y : Y) :
    μ {z | r x y < r x z} = ENNReal.ofReal (1 - calibratedReward r μ x y) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hcompl : {z | r x y < r x z} = {z | r x z ≤ r x y}ᶜ := by
    ext z; simp
  have hm : MeasurableSet {z | r x z ≤ r x y} := measurableSet_le hr measurable_const
  rw [hcompl, measure_compl hm (measure_ne_top μ _), measure_univ,
    measure_le_eq_calibratedReward hc y, ENNReal.ofReal_sub _ (calibratedReward_nonneg r μ x y),
    ENNReal.ofReal_one]

private lemma measure_ge_eq_one_sub_calibratedReward {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) (y : Y) :
    μ {z | r x y ≤ r x z} = ENNReal.ofReal (1 - calibratedReward r μ x y) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hcompl : {z | r x y ≤ r x z} = {z | r x z < r x y}ᶜ := by
    ext z; simp
  have hm : MeasurableSet {z | r x z < r x y} := measurableSet_lt hr measurable_const
  rw [hcompl, measure_compl hm (measure_ne_top μ _), measure_univ,
    measure_lt_eq_calibratedReward hc y, ENNReal.ofReal_sub _ (calibratedReward_nonneg r μ x y),
    ENNReal.ofReal_one]

/-- **Best-of-N Radon–Nikodym Density (`lem:bofn_wofn`)**: for a continuous language model `μ`, the
Best-of-N policy has Radon–Nikodym density `N * C_{r, μ}(x, y)^(N - 1)` with respect to `μ`
(`ctrl_new.tex:190-192`, `app_proof.tex:121-128`). -/
theorem lem_bofn_density {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) :
    bestOfNPolicy hN r x μ =
      μ.withDensity (fun y ↦ ENNReal.ofReal ((N : ℝ) * calibratedReward r μ x y ^ (N - 1))) := by
  rcases N with _ | n
  · exact absurd hN (lt_irrefl 0)
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  ext s hs
  rw [bestOfNPolicy_def, Measure.map_apply (measurable_bestOfNSelector hN hr) hs,
    bestOfNSelector_preimage, withDensity_apply _ hs]
  let A : Fin (n + 1) → Set (Fin (n + 1) → Y) := fun k ↦
    {ys : Fin (n + 1) → Y | argMaxIndex hN (fun i ↦ r x (ys i)) = k} ∩ Function.eval k ⁻¹' s
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_argMaxIndex_eq hN hr k).inter (measurable_pi_apply k hs)
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1))) A := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ys h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [measure_biUnion_finset hA_disj (fun k _ ↦ hA_meas k)]
  have hterm : ∀ k : Fin (n + 1),
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) (A k) =
        ∫⁻ y in s, ENNReal.ofReal (calibratedReward r μ x y ^ n) ∂μ := by
    intro k
    let μ₀ : Measure (Fin n → Y) := Measure.pi (fun _ : Fin n ↦ μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) k
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k).symm
    have he_eq : (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) (A k) =
        (μ.prod μ₀) (e.symm ⁻¹' A k) :=
      (hmp.measure_preimage (hA_meas k).nullMeasurableSet).symm
    rw [he_eq, Measure.prod_apply (hmp.measurable (hA_meas k)), ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    let ins : (Fin n → Y) → (Fin (n + 1) → Y) := fun zs ↦ k.insertNth (α := fun _ ↦ Y) y zs
    have hins_same : ∀ zs : Fin n → Y, ins zs k = y := fun zs ↦
      Fin.insertNth_apply_same (α := fun _ ↦ Y) k y zs
    have hins_succ : ∀ (zs : Fin n → Y) (j : Fin n), ins zs (k.succAbove j) = zs j :=
      fun zs j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Y) k y zs j
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      have hpre : Prod.mk y ⁻¹' (e.symm ⁻¹' A k) =
          {zs : Fin n → Y | argMaxIndex hN (fun i ↦ r x (ins zs i)) = k} := by
        ext zs
        simp only [Set.mem_preimage, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.eval]
        change (argMaxIndex hN (fun i ↦ r x (ins zs i)) = k ∧ ins zs k ∈ s) ↔
          argMaxIndex hN (fun i ↦ r x (ins zs i)) = k
        rw [hins_same zs]
        exact and_iff_left hy
      rw [hpre]
      have hsub1 : Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x z < r x y}) ⊆
          {zs : Fin n → Y | argMaxIndex hN (fun i ↦ r x (ins zs i)) = k} := by
        intro zs hzs
        rw [Set.mem_univ_pi] at hzs
        rw [Set.mem_ofPred_eq]
        have hlt_all : ∀ j : Fin (n + 1), j ≠ k → r x (ins zs j) < r x (ins zs k) := by
          intro j hj
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [hins_same zs, hins_succ zs m]
          exact hzs m
        by_contra hne
        have hle := le_apply_argMaxIndex hN (fun i ↦ r x (ins zs i)) k
        have hlt := hlt_all _ hne
        linarith
      have hsub2 :
          {zs : Fin n → Y | argMaxIndex hN (fun i ↦ r x (ins zs i)) = k} ⊆
            Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x z ≤ r x y}) := by
        intro zs hzs
        rw [Set.mem_ofPred_eq] at hzs
        rw [Set.mem_univ_pi]
        intro m
        have hm := le_apply_argMaxIndex hN (fun i ↦ r x (ins zs i)) (k.succAbove m)
        rwa [hzs, hins_same zs, hins_succ zs m] at hm
      have hm1 : μ₀ (Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x z < r x y})) =
          ENNReal.ofReal (calibratedReward r μ x y ^ n) := by
        dsimp only [μ₀]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          measure_lt_eq_calibratedReward hc y,
          ← ENNReal.ofReal_pow (calibratedReward_nonneg r μ x y)]
      have hm2 : μ₀ (Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x z ≤ r x y})) =
          ENNReal.ofReal (calibratedReward r μ x y ^ n) := by
        dsimp only [μ₀]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          measure_le_eq_calibratedReward hc y,
          ← ENNReal.ofReal_pow (calibratedReward_nonneg r μ x y)]
      exact le_antisymm ((measure_mono hsub2).trans hm2.le)
        (hm1.symm.le.trans (measure_mono hsub1))
    · rw [Set.indicator_of_notMem hy]
      have hempty : Prod.mk y ⁻¹' (e.symm ⁻¹' A k) = ∅ := by
        ext zs
        simp only [Set.mem_preimage, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.eval,
          Set.mem_empty_iff_false, iff_false]
        change ¬ (argMaxIndex hN (fun i ↦ r x (ins zs i)) = k ∧ ins zs k ∈ s)
        rw [hins_same zs]
        exact fun h ↦ hy h.2
      rw [hempty, measure_empty]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← lintegral_const_mul' ((n + 1 : ℕ) : ℝ≥0∞) _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)) :=
    (ENNReal.ofReal_natCast (n + 1)).symm
  rw [hn1, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.add_sub_cancel]

/-- **Worst-of-N Radon–Nikodym Density (`lem:bofn_wofn`)**: for a continuous language model `μ`,
the Worst-of-N policy has Radon–Nikodym density `N * (1 - C_{r, μ}(x, y))^(N - 1)` with
respect to `μ` (`ctrl_new.tex:193-195`, `app_proof.tex:130-138`). -/
theorem lem_wofn_density {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {μ : Measure Y} {x : X} (hc : IsContinuousPolicy r μ x) :
    worstOfNPolicy hN r x μ =
      μ.withDensity
        (fun y ↦ ENNReal.ofReal ((N : ℝ) * (1 - calibratedReward r μ x y) ^ (N - 1))) := by
  rcases N with _ | n
  · exact absurd hN (lt_irrefl 0)
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  ext s hs
  rw [worstOfNPolicy_def, Measure.map_apply (measurable_worstOfNSelector hN hr) hs,
    worstOfNSelector_preimage, withDensity_apply _ hs]
  let A : Fin (n + 1) → Set (Fin (n + 1) → Y) := fun k ↦
    {ys : Fin (n + 1) → Y | argMinIndex hN (fun i ↦ r x (ys i)) = k} ∩ Function.eval k ⁻¹' s
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_argMinIndex_eq hN hr k).inter (measurable_pi_apply k hs)
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1))) A := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ys h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [measure_biUnion_finset hA_disj (fun k _ ↦ hA_meas k)]
  have hterm : ∀ k : Fin (n + 1),
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) (A k) =
        ∫⁻ y in s, ENNReal.ofReal ((1 - calibratedReward r μ x y) ^ n) ∂μ := by
    intro k
    let μ₀ : Measure (Fin n → Y) := Measure.pi (fun _ : Fin n ↦ μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Y) k
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) k).symm
    have he_eq : (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) (A k) =
        (μ.prod μ₀) (e.symm ⁻¹' A k) :=
      (hmp.measure_preimage (hA_meas k).nullMeasurableSet).symm
    rw [he_eq, Measure.prod_apply (hmp.measurable (hA_meas k)), ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    have h1sub_nn : 0 ≤ 1 - calibratedReward r μ x y :=
      sub_nonneg.mpr (calibratedReward_le_one hr μ y)
    let ins : (Fin n → Y) → (Fin (n + 1) → Y) := fun zs ↦ k.insertNth (α := fun _ ↦ Y) y zs
    have hins_same : ∀ zs : Fin n → Y, ins zs k = y := fun zs ↦
      Fin.insertNth_apply_same (α := fun _ ↦ Y) k y zs
    have hins_succ : ∀ (zs : Fin n → Y) (j : Fin n), ins zs (k.succAbove j) = zs j :=
      fun zs j ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Y) k y zs j
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      have hpre : Prod.mk y ⁻¹' (e.symm ⁻¹' A k) =
          {zs : Fin n → Y | argMinIndex hN (fun i ↦ r x (ins zs i)) = k} := by
        ext zs
        simp only [Set.mem_preimage, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.eval]
        change (argMinIndex hN (fun i ↦ r x (ins zs i)) = k ∧ ins zs k ∈ s) ↔
          argMinIndex hN (fun i ↦ r x (ins zs i)) = k
        rw [hins_same zs]
        exact and_iff_left hy
      rw [hpre]
      have hsub1 : Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x y < r x z}) ⊆
          {zs : Fin n → Y | argMinIndex hN (fun i ↦ r x (ins zs i)) = k} := by
        intro zs hzs
        rw [Set.mem_univ_pi] at hzs
        rw [Set.mem_ofPred_eq]
        have hlt_all : ∀ j : Fin (n + 1), j ≠ k → r x (ins zs k) < r x (ins zs j) := by
          intro j hj
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [hins_same zs, hins_succ zs m]
          exact hzs m
        by_contra hne
        have hle := apply_argMinIndex_le hN (fun i ↦ r x (ins zs i)) k
        have hlt := hlt_all _ hne
        linarith
      have hsub2 :
          {zs : Fin n → Y | argMinIndex hN (fun i ↦ r x (ins zs i)) = k} ⊆
            Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x y ≤ r x z}) := by
        intro zs hzs
        rw [Set.mem_ofPred_eq] at hzs
        rw [Set.mem_univ_pi]
        intro m
        have hm := apply_argMinIndex_le hN (fun i ↦ r x (ins zs i)) (k.succAbove m)
        rwa [hzs, hins_same zs, hins_succ zs m] at hm
      have hm1 : μ₀ (Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x y < r x z})) =
          ENNReal.ofReal ((1 - calibratedReward r μ x y) ^ n) := by
        dsimp only [μ₀]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          measure_gt_eq_one_sub_calibratedReward hc y, ← ENNReal.ofReal_pow h1sub_nn]
      have hm2 : μ₀ (Set.univ.pi (fun _ : Fin n ↦ {z : Y | r x y ≤ r x z})) =
          ENNReal.ofReal ((1 - calibratedReward r μ x y) ^ n) := by
        dsimp only [μ₀]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          measure_ge_eq_one_sub_calibratedReward hc y, ← ENNReal.ofReal_pow h1sub_nn]
      exact le_antisymm ((measure_mono hsub2).trans hm2.le)
        (hm1.symm.le.trans (measure_mono hsub1))
    · rw [Set.indicator_of_notMem hy]
      have hempty : Prod.mk y ⁻¹' (e.symm ⁻¹' A k) = ∅ := by
        ext zs
        simp only [Set.mem_preimage, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.eval,
          Set.mem_empty_iff_false, iff_false]
        change ¬ (argMinIndex hN (fun i ↦ r x (ins zs i)) = k ∧ ins zs k ∈ s)
        rw [hins_same zs]
        exact fun h ↦ hy h.2
      rw [hempty, measure_empty]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← lintegral_const_mul' ((n + 1 : ℕ) : ℝ≥0∞) _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)) :=
    (ENNReal.ofReal_natCast (n + 1)).symm
  rw [hn1, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.add_sub_cancel]

private lemma intervalIntegral_nat_mul_pow {N : ℕ} (hN : 0 < N) (w : ℝ) :
    ∫ t in (0 : ℝ)..w, (N : ℝ) * t ^ (N - 1) = w ^ N := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun s : ℝ ↦ s ^ N) ((N : ℝ) * t ^ (N - 1)) t := fun t _ ↦ by
    simpa using hasDerivAt_pow N t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (N : ℝ) * t ^ (N - 1)) volume 0 w :=
    (continuous_const.mul (continuous_pow (N - 1))).intervalIntegrable 0 w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_pow hN.ne', sub_zero]

private lemma intervalIntegral_nat_mul_one_sub_pow {N : ℕ} (w : ℝ) :
    ∫ t in (0 : ℝ)..w, (N : ℝ) * (1 - t) ^ (N - 1) = 1 - (1 - w) ^ N := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) w,
      HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ N)) ((N : ℝ) * (1 - t) ^ (N - 1)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ N) ((N : ℝ) * (1 - t) ^ (N - 1) * (-1)) t :=
      h1.pow N
    convert h2.neg using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (N : ℝ) * (1 - t) ^ (N - 1)) volume 0 w :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))).intervalIntegrable 0 w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Best-of-N is a calibrated inference-time procedure with mapping function
`g(u) = N * u^(N - 1)` (`ctrl_new.tex:198`). -/
theorem isCalibratedProcedure_bestOfN {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) :
    IsCalibratedProcedure (bestOfNPolicy hN r) r (fun u ↦ (N : ℝ) * u ^ (N - 1)) := by
  rw [isCalibratedProcedure_iff]
  have hg_cont : Continuous (fun u : ℝ ↦ (N : ℝ) * u ^ (N - 1)) :=
    continuous_const.mul (continuous_pow (N - 1))
  have hg_meas : Measurable (fun u : ℝ ↦ (N : ℝ) * u ^ (N - 1)) := hg_cont.measurable
  have hg_int : IntegrableOn (fun u : ℝ ↦ (N : ℝ) * u ^ (N - 1)) (Set.Ioc (0 : ℝ) 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_val : ∫ u in Set.Ioc (0 : ℝ) 1, (N : ℝ) * u ^ (N - 1) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_nat_mul_pow hN 1, one_pow]
  refine ⟨hg_meas, fun u hu ↦ mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hu.1 _),
    hg_int, by rw [hg_val]; exact zero_lt_one, fun x μ hc ↦ ?_⟩
  have hnorm : ∫ y, (N : ℝ) * calibratedReward r μ x y ^ (N - 1) ∂μ = 1 := by
    rw [integral_comp_calibratedReward_eq hc hg_meas, intervalIntegral_nat_mul_pow hN 1, one_pow]
  rw [hnorm, ENNReal.ofReal_one, inv_one, one_smul]
  exact lem_bofn_density hN hc

/-- Worst-of-N is a calibrated inference-time procedure with mapping function
`g(u) = N * (1 - u)^(N - 1)` (`ctrl_new.tex:198`). -/
theorem isCalibratedProcedure_worstOfN {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    (r : X → Y → ℝ) :
    IsCalibratedProcedure (worstOfNPolicy hN r) r (fun u ↦ (N : ℝ) * (1 - u) ^ (N - 1)) := by
  rw [isCalibratedProcedure_iff]
  have hg_cont : Continuous (fun u : ℝ ↦ (N : ℝ) * (1 - u) ^ (N - 1)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))
  have hg_meas : Measurable (fun u : ℝ ↦ (N : ℝ) * (1 - u) ^ (N - 1)) := hg_cont.measurable
  have hg_int : IntegrableOn (fun u : ℝ ↦ (N : ℝ) * (1 - u) ^ (N - 1)) (Set.Ioc (0 : ℝ) 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_val : ∫ u in Set.Ioc (0 : ℝ) 1, (N : ℝ) * (1 - u) ^ (N - 1) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral_nat_mul_one_sub_pow 1,
      sub_self, zero_pow hN.ne', sub_zero]
  refine ⟨hg_meas,
    fun u hu ↦ mul_nonneg (Nat.cast_nonneg N) (pow_nonneg (sub_nonneg.mpr hu.2) _),
    hg_int, by rw [hg_val]; exact zero_lt_one, fun x μ hc ↦ ?_⟩
  have hnorm : ∫ y, (N : ℝ) * (1 - calibratedReward r μ x y) ^ (N - 1) ∂μ = 1 := by
    rw [integral_comp_calibratedReward_eq hc hg_meas, intervalIntegral_nat_mul_one_sub_pow 1,
      sub_self, zero_pow hN.ne', sub_zero]
  rw [hnorm, ENNReal.ofReal_one, inv_one, one_smul]
  exact lem_wofn_density hN hc

end DensityAndCalibration

section WinRateAndKLTheorems

private lemma winRate_add_swap {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ₁ μ₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    winRate r μ₁ μ₂ x + winRate r μ₂ μ₁ x = 1 := by
  rw [winRate_def, winRate_def]
  have hswap : ∫ p : Y × Y, winIndicator r x p.1 p.2 ∂(μ₂.prod μ₁) =
      ∫ p : Y × Y, winIndicator r x p.2 p.1 ∂(μ₁.prod μ₂) :=
    integral_prod_swap (μ := μ₁) (ν := μ₂) (fun p : Y × Y ↦ winIndicator r x p.2 p.1)
  have hi1 := integrable_winIndicator_prod hr μ₁ μ₂
  have hi2 : Integrable (fun p : Y × Y ↦ winIndicator r x p.2 p.1) (μ₁.prod μ₂) :=
    (integrable_winIndicator_prod hr μ₂ μ₁).swap
  rw [hswap, ← integral_add hi1 hi2]
  simp_rw [winIndicator_add_swap]
  simp

private noncomputable def clampedTiltedCDF' (Φ : ℝ → ℝ) (β u : ℝ) : ℝ :=
  ctrlTiltedCDF Φ β (max 0 (min 1 u))

private lemma clampedTiltedCDF'_eq_of_mem_Icc {Φ : ℝ → ℝ} {β u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    clampedTiltedCDF' Φ β u = ctrlTiltedCDF Φ β u := by
  simp [clampedTiltedCDF', min_eq_right hu.2, max_eq_right hu.1]

private lemma measurable_clampedTiltedCDF' {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    Measurable (clampedTiltedCDF' Φ β) := by
  refine Monotone.measurable fun u v huv ↦ ?_
  refine monotoneOn_ctrlTiltedCDF hexp ?_ ?_ (max_le_max_left 0 (min_le_min_left 1 huv))
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **CTRL Best-of-N Win Rate (`thm:wr_kl_bon_won`)**: for any continuous language model
`(r, μ_ref)` at prompt `x`, the Best-of-N inference-time win rate of `ctrlPolicy μ_ref Φ r β x`
against `μ_ref` equals `1 - N ∫₀¹ F_{Φ, β}(u)^N u^(N - 1) du` (`eqn:bon_win_rate`,
`ctrl_new.tex:206-210`, `app_proof.tex:208-210`). -/
theorem thm_wr_bon {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate (bestOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
      1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, ctrlTiltedCDF Φ β u ^ N * u ^ (N - 1) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  let μ_ctrl := ctrlPolicy μ_ref Φ r β x
  have hc_ctrl : IsContinuousPolicy r μ_ctrl x := isContinuousPolicy_ctrlPolicy hc hΦ hexp
  have hBoN := isCalibratedProcedure_bestOfN hN r
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hBoN hc
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hBoN hc_ctrl
  have hswap : inferenceWinRate (bestOfNPolicy hN r) r μ_ctrl μ_ref x =
      1 - inferenceWinRate (bestOfNPolicy hN r) r μ_ref μ_ctrl x := by
    rw [inferenceWinRate_def, inferenceWinRate_def]
    linarith [winRate_add_swap hr (bestOfNPolicy hN r x μ_ctrl) (bestOfNPolicy hN r x μ_ref)]
  have hrev : inferenceWinRate (bestOfNPolicy hN r) r μ_ref μ_ctrl x =
      (N : ℝ) * ∫ u in (0 : ℝ)..1, ctrlTiltedCDF Φ β u ^ N * u ^ (N - 1) := by
    rw [inferenceWinRate_eq_integral_calibratedReward (bestOfNPolicy hN r) hr μ_ref μ_ctrl]
    have hcal_eq : ∀ y : Y,
        calibratedReward r (bestOfNPolicy hN r x μ_ctrl) x y =
          clampedTiltedCDF' Φ β (calibratedReward r μ_ref x y) ^ N := by
      intro y
      have hden : ∫ u in (0 : ℝ)..1, (N : ℝ) * u ^ (N - 1) = 1 := by
        rw [intervalIntegral_nat_mul_pow hN 1, one_pow]
      rw [calibratedReward_apply_of_isCalibratedProcedure hBoN hc_ctrl y, hden, div_one,
        intervalIntegral_nat_mul_pow hN,
        calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF hc hΦ hexp y,
        clampedTiltedCDF'_eq_of_mem_Icc (calibratedReward_mem_Icc hr μ_ref y)]
    simp_rw [hcal_eq, lem_bofn_density hN hc]
    have hρ_meas :
        AEMeasurable (fun y ↦ (N : ℝ) * calibratedReward r μ_ref x y ^ (N - 1)) μ_ref :=
      (measurable_const.mul ((measurable_calibratedReward hr μ_ref).pow_const _)).aemeasurable
    have hρ_nn : 0 ≤ᵐ[μ_ref] (fun y ↦ (N : ℝ) * calibratedReward r μ_ref x y ^ (N - 1)) :=
      Eventually.of_forall fun y ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (calibratedReward_nonneg r μ_ref x y) _)
    rw [TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
    simp_rw [smul_eq_mul]
    have hf_meas :
        Measurable (fun u : ℝ ↦ ((N : ℝ) * u ^ (N - 1)) * clampedTiltedCDF' Φ β u ^ N) :=
      (measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_clampedTiltedCDF' hexp).pow_const _)
    rw [integral_comp_calibratedReward_eq hc hf_meas]
    have hcongr : ∫ u in (0 : ℝ)..1, ((N : ℝ) * u ^ (N - 1)) * clampedTiltedCDF' Φ β u ^ N =
        ∫ u in (0 : ℝ)..1, (N : ℝ) * (ctrlTiltedCDF Φ β u ^ N * u ^ (N - 1)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
      rw [clampedTiltedCDF'_eq_of_mem_Icc huIcc]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hswap, hrev]

/-- **CTRL Worst-of-N Win Rate (`thm:wr_kl_bon_won`)**: for any continuous language model
`(r, μ_ref)` at prompt `x`, the Worst-of-N inference-time win rate of `ctrlPolicy μ_ref Φ r β x`
against `μ_ref` equals `N ∫₀¹ (1 - F_{Φ, β}(u))^N (1 - u)^(N - 1) du` (`eqn:won_win_rate`,
`ctrl_new.tex:211-215`, `app_proof.tex:208-210`). -/
theorem thm_wr_won {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate (worstOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
      (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  let μ_ctrl := ctrlPolicy μ_ref Φ r β x
  have hc_ctrl : IsContinuousPolicy r μ_ctrl x := isContinuousPolicy_ctrlPolicy hc hΦ hexp
  have hWoN := isCalibratedProcedure_worstOfN hN r
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hWoN hc
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hWoN hc_ctrl
  have hswap : inferenceWinRate (worstOfNPolicy hN r) r μ_ctrl μ_ref x =
      1 - inferenceWinRate (worstOfNPolicy hN r) r μ_ref μ_ctrl x := by
    rw [inferenceWinRate_def, inferenceWinRate_def]
    linarith [winRate_add_swap hr (worstOfNPolicy hN r x μ_ctrl) (worstOfNPolicy hN r x μ_ref)]
  have hrev : inferenceWinRate (worstOfNPolicy hN r) r μ_ref μ_ctrl x =
      1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) := by
    rw [inferenceWinRate_eq_integral_calibratedReward (worstOfNPolicy hN r) hr μ_ref μ_ctrl]
    have hcal_eq : ∀ y : Y,
        calibratedReward r (worstOfNPolicy hN r x μ_ctrl) x y =
          1 - (1 - clampedTiltedCDF' Φ β (calibratedReward r μ_ref x y)) ^ N := by
      intro y
      have hden : ∫ u in (0 : ℝ)..1, (N : ℝ) * (1 - u) ^ (N - 1) = 1 := by
        rw [intervalIntegral_nat_mul_one_sub_pow 1, sub_self, zero_pow hN.ne', sub_zero]
      rw [calibratedReward_apply_of_isCalibratedProcedure hWoN hc_ctrl y, hden, div_one,
        intervalIntegral_nat_mul_one_sub_pow,
        calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF hc hΦ hexp y,
        clampedTiltedCDF'_eq_of_mem_Icc (calibratedReward_mem_Icc hr μ_ref y)]
    simp_rw [hcal_eq, lem_wofn_density hN hc]
    have hρ_meas :
        AEMeasurable (fun y ↦ (N : ℝ) * (1 - calibratedReward r μ_ref x y) ^ (N - 1)) μ_ref :=
      (measurable_const.mul
        ((measurable_const.sub (measurable_calibratedReward hr μ_ref)).pow_const _)).aemeasurable
    have hρ_nn : 0 ≤ᵐ[μ_ref] (fun y ↦ (N : ℝ) * (1 - calibratedReward r μ_ref x y) ^ (N - 1)) :=
      Eventually.of_forall fun y ↦
        mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr (calibratedReward_le_one hr μ_ref y)) _)
    rw [TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
    simp_rw [smul_eq_mul]
    have hf_meas :
        Measurable (fun u : ℝ ↦
          ((N : ℝ) * (1 - u) ^ (N - 1)) * (1 - (1 - clampedTiltedCDF' Φ β u) ^ N)) :=
      (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
        (measurable_const.sub
          ((measurable_const.sub (measurable_clampedTiltedCDF' hexp)).pow_const _))
    rw [integral_comp_calibratedReward_eq hc hf_meas]
    have h1_int : IntervalIntegrable (fun u : ℝ ↦ (N : ℝ) * (1 - u) ^ (N - 1)) volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow (N - 1))).intervalIntegrable
        0 1
    have h2_meas :
        Measurable (fun u : ℝ ↦
          (N : ℝ) * ((1 - clampedTiltedCDF' Φ β u) ^ N * (1 - u) ^ (N - 1))) :=
      measurable_const.mul
        (((measurable_const.sub (measurable_clampedTiltedCDF' hexp)).pow_const _).mul
          ((measurable_const.sub measurable_id).pow_const _))
    have h2_int : IntervalIntegrable
        (fun u : ℝ ↦ (N : ℝ) * ((1 - clampedTiltedCDF' Φ β u) ^ N * (1 - u) ^ (N - 1)))
        volume 0 1 := by
      have hvol : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (IntegrableOn.of_bound hvol h2_meas.aestronglyMeasurable (N : ℝ) ?_)
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [clampedTiltedCDF'_eq_of_mem_Icc huIcc]
      have hF_mem := ctrlTiltedCDF_mem_Icc hexp huIcc
      have h1F_nonneg : 0 ≤ 1 - ctrlTiltedCDF Φ β u := sub_nonneg.mpr hF_mem.2
      have h1F_le : 1 - ctrlTiltedCDF Φ β u ≤ 1 := by linarith [hF_mem.1]
      have h1u_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr huIcc.2
      have h1u_le : 1 - u ≤ 1 := by linarith [huIcc.1]
      have hprod_nn : 0 ≤ (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) :=
        mul_nonneg (pow_nonneg h1F_nonneg _) (pow_nonneg h1u_nonneg _)
      have hprod_le : (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) ≤ 1 := by
        calc (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1)
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ h1F_nonneg h1F_le) (pow_le_one₀ h1u_nonneg h1u_le)
              (pow_nonneg h1u_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hprod_nn)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg N) hprod_le
    have hcongr1 :
        ∫ u in (0 : ℝ)..1,
            ((N : ℝ) * (1 - u) ^ (N - 1)) * (1 - (1 - clampedTiltedCDF' Φ β u) ^ N) =
          ∫ u in (0 : ℝ)..1,
            ((N : ℝ) * (1 - u) ^ (N - 1) -
              (N : ℝ) * ((1 - clampedTiltedCDF' Φ β u) ^ N * (1 - u) ^ (N - 1))) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring
    have hcongr2 :
        ∫ u in (0 : ℝ)..1, (N : ℝ) * ((1 - clampedTiltedCDF' Φ β u) ^ N * (1 - u) ^ (N - 1)) =
          ∫ u in (0 : ℝ)..1, (N : ℝ) * ((1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
      rw [clampedTiltedCDF'_eq_of_mem_Icc huIcc]
    rw [hcongr1, intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral_nat_mul_one_sub_pow 1, sub_self, zero_pow hN.ne', sub_zero,
      hcongr2, intervalIntegral.integral_const_mul]
  rw [hswap, hrev]
  ring

/-- **CTRL KL Divergence (`thm:wr_kl_bon_won`)**: for any continuous language model
`(r, μ_ref)` at prompt `x`, the KL divergence of `ctrlPolicy μ_ref Φ r β x` from `μ_ref` equals
`ctrlKLDivFormula Φ β` (`eqn:kl_div_2`, `ctrl_new.tex:216-222`, `app_proof.tex:208-210`). -/
theorem thm_kl_bon_won {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal = ctrlKLDivFormula Φ β :=
  klDiv_ctrlPolicy_eq hc hβ hΦ hexp hΦexp

/-- **CTRL Win Rate and KL Divergence (`thm:wr_kl_bon_won`)**: simultaneous characterization of
Best-of-N win rate, Worst-of-N win rate, and KL divergence for `ctrlPolicy μ_ref Φ r β x`
(`ctrl_new.tex:202-224`). -/
theorem thm_wr_kl_bon_won {X Y : Type*} [MeasurableSpace Y] {N : ℕ} (hN : 0 < N)
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate (bestOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
        1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, ctrlTiltedCDF Φ β u ^ N * u ^ (N - 1) ∧
      inferenceWinRate (worstOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
        (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) ∧
      (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal = ctrlKLDivFormula Φ β :=
  ⟨thm_wr_bon hN hc hΦ hexp, thm_wr_won hN hc hΦ hexp, thm_kl_bon_won hc hβ hΦ hexp hΦexp⟩

end WinRateAndKLTheorems

section CoupledFixedPointConnection

/-- The normalized exponentially tilted probability density on `[0, 1]` induced by `Φ` and `β`. -/
noncomputable def ctrlDensity (Φ : ℝ → ℝ) (β u : ℝ) : ℝ :=
  Real.exp (Φ u / β) / ctrlPartition Φ β

theorem ctrlDensity_def (Φ : ℝ → ℝ) (β u : ℝ) :
    ctrlDensity Φ β u = Real.exp (Φ u / β) / ctrlPartition Φ β := by
  rfl

/-- The CDF `densityCDF (ctrlDensity Φ β)` coincides with `ctrlTiltedCDF Φ β`. -/
theorem densityCDF_ctrlDensity (Φ : ℝ → ℝ) (β u : ℝ) :
    densityCDF (ctrlDensity Φ β) u = ctrlTiltedCDF Φ β u := by
  rw [densityCDF_def, ctrlTiltedCDF_def]
  simp_rw [ctrlDensity_def]
  exact intervalIntegral.integral_div _ _

/-- `bonFunctional N (ctrlDensity Φ β)` matches the CTRL Best-of-N win-rate formula
(`thm:wr_kl_bon_won`). -/
theorem bonFunctional_ctrlDensity (N : ℕ) (Φ : ℝ → ℝ) (β : ℝ) :
    bonFunctional N (ctrlDensity Φ β) =
      1 - (N : ℝ) * ∫ u in (0 : ℝ)..1, ctrlTiltedCDF Φ β u ^ N * u ^ (N - 1) := by
  rw [bonFunctional_def]
  simp_rw [densityCDF_ctrlDensity]

/-- `wonFunctional N (ctrlDensity Φ β)` matches the CTRL Worst-of-N win-rate formula
(`thm:wr_kl_bon_won`). -/
theorem wonFunctional_ctrlDensity (N : ℕ) (Φ : ℝ → ℝ) (β : ℝ) :
    wonFunctional N (ctrlDensity Φ β) =
      (N : ℝ) * ∫ u in (0 : ℝ)..1, (1 - ctrlTiltedCDF Φ β u) ^ N * (1 - u) ^ (N - 1) := by
  rw [wonFunctional_def]
  simp_rw [densityCDF_ctrlDensity]

/-- `densityKL (ctrlDensity Φ β)` matches `ctrlKLDivFormula Φ β`. -/
theorem densityKL_ctrlDensity {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    densityKL (ctrlDensity Φ β) = ctrlKLDivFormula Φ β := by
  have hZpos : 0 < ctrlPartition Φ β := ctrlPartition_pos hexp
  have hZne : ctrlPartition Φ β ≠ 0 := hZpos.ne'
  have hi1 : IntervalIntegrable
      (fun u ↦ (1 / β) * (Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) volume 0 1 := by
    have hfun : (fun u ↦ (1 / β) * (Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) =
        fun u ↦ ((1 / β) / ctrlPartition Φ β) * (Φ u * Real.exp (Φ u / β)) := by
      ext u; ring
    rw [hfun]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hΦexp).const_mul _
  have hi2 : IntervalIntegrable
      (fun u ↦ Real.log (ctrlPartition Φ β) * (Real.exp (Φ u / β) / ctrlPartition Φ β))
      volume 0 1 :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hexp).div_const
      _).const_mul _
  have hcongr : ∫ u in (0 : ℝ)..1, ctrlDensity Φ β u * Real.log (ctrlDensity Φ β u) =
      ∫ u in (0 : ℝ)..1,
        ((1 / β) * (Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β -
          Real.log (ctrlPartition Φ β) * (Real.exp (Φ u / β) / ctrlPartition Φ β)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ctrlDensity_def, Real.log_div (Real.exp_pos _).ne' hZne, Real.log_exp]
    ring
  rw [densityKL_def, hcongr, intervalIntegral.integral_sub hi1 hi2, ctrlKLDivFormula_def]
  have h1 : ∫ u in (0 : ℝ)..1, (1 / β) * (Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β =
      (1 / β) * ((∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, mul_div_assoc]
  have h2 : ∫ u in (0 : ℝ)..1,
      Real.log (ctrlPartition Φ β) * (Real.exp (Φ u / β) / ctrlPartition Φ β) =
      Real.log (ctrlPartition Φ β) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, ← ctrlPartition_def,
      div_self hZne, mul_one]
  rw [h1, h2]

/-- If `Φ` is continuous on `[0, 1]`, then `ctrlDensity Φ β` is a continuous strictly positive
probability density on `[0, 1]` in the sense of `CoupledFixedPoint.IsContPosDensity`. -/
theorem isContPosDensity_ctrlDensity {Φ : ℝ → ℝ} {β : ℝ}
    (hΦ : ContinuousOn Φ (Set.Icc (0 : ℝ) 1)) :
    IsContPosDensity (ctrlDensity Φ β) := by
  have hexp_cont : ContinuousOn (fun u ↦ Real.exp (Φ u / β)) (Set.Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (hΦ.div_const β)
  have hexp_int : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    hexp_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hZpos : 0 < ctrlPartition Φ β := ctrlPartition_pos hexp_int
  rw [isContPosDensity_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hfn : ctrlDensity Φ β = fun u ↦ Real.exp (Φ u / β) / ctrlPartition Φ β :=
      funext (ctrlDensity_def Φ β)
    rw [hfn]
    exact hexp_cont.div_const _
  · intro u _
    rw [ctrlDensity_def]
    exact div_pos (Real.exp_pos _) hZpos
  · simp_rw [ctrlDensity_def]
    rw [intervalIntegral.integral_div, ← ctrlPartition_def, div_self hZpos.ne']

/-- Best-of-N win rate under `ctrlPolicy` equals `bonFunctional N (ctrlDensity Φ β)`. -/
theorem inferenceWinRate_bestOfN_eq_bonFunctional {X Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate (bestOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
      bonFunctional N (ctrlDensity Φ β) := by
  rw [thm_wr_bon hN hc hΦ hexp, bonFunctional_ctrlDensity]

/-- Worst-of-N win rate under `ctrlPolicy` equals `wonFunctional N (ctrlDensity Φ β)`. -/
theorem inferenceWinRate_worstOfN_eq_wonFunctional {X Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate (worstOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β x) μ_ref x =
      wonFunctional N (ctrlDensity Φ β) := by
  rw [thm_wr_won hN hc hΦ hexp, wonFunctional_ctrlDensity]

/-- KL divergence of `ctrlPolicy` from `μ_ref` equals `densityKL (ctrlDensity Φ β)`. -/
theorem klDiv_ctrlPolicy_eq_densityKL {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal = densityKL (ctrlDensity Φ β) := by
  rw [thm_kl_bon_won hc hβ hΦ hexp hΦexp, densityKL_ctrlDensity hexp hΦexp]

/-- The canonical `[0, 1]` language model (`μ_ref = uniformMeasure 0 1`, `r _ u = u`) is a
continuous policy. -/
theorem isContinuousPolicy_uniformMeasure_zero_one :
    IsContinuousPolicy (fun (_ : Unit) (u : ℝ) ↦ u)
      (TauCeti.Probability.uniformMeasure 0 1) () := by
  rw [isContinuousPolicy_iff]
  refine ⟨inferInstance, measurable_id, ⟨fun t ↦ ?_⟩⟩
  rw [Measure.map_id', TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left (measure_singleton t))

/-- Direct realization of `bonFunctional`, `wonFunctional`, and `densityKL` on the canonical
`[0, 1]` continuous language model (`r _ u = u`,
`μ_ref = TauCeti.Probability.uniformMeasure 0 1`). -/
theorem canonical_uniform_ctrl_bon_won {N : ℕ} (hN : 0 < N) {Φ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    let r₀ : Unit → ℝ → ℝ := fun _ u ↦ u
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    inferenceWinRate (bestOfNPolicy hN r₀) r₀ (ctrlPolicy μ₀ Φ r₀ β ()) μ₀ () =
        bonFunctional N (ctrlDensity Φ β) ∧
      inferenceWinRate (worstOfNPolicy hN r₀) r₀ (ctrlPolicy μ₀ Φ r₀ β ()) μ₀ () =
        wonFunctional N (ctrlDensity Φ β) ∧
      (klDiv (ctrlPolicy μ₀ Φ r₀ β ()) μ₀).toReal = densityKL (ctrlDensity Φ β) := by
  have hc₀ := isContinuousPolicy_uniformMeasure_zero_one
  exact ⟨inferenceWinRate_bestOfN_eq_bonFunctional hN hc₀ hΦ hexp,
    inferenceWinRate_worstOfN_eq_wonFunctional hN hc₀ hΦ hexp,
    klDiv_ctrlPolicy_eq_densityKL hc₀ hβ hΦ hexp hΦexp⟩

private lemma exists_continuous_ctrlDensity_eq {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : IsContPosDensity g) :
    ∃ Ψ : ℝ → ℝ, Continuous Ψ ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ctrlDensity Ψ β u = g u) ∧
      (∀ N : ℕ, bonFunctional N (ctrlDensity Ψ β) = bonFunctional N g) ∧
      (∀ N : ℕ, wonFunctional N (ctrlDensity Ψ β) = wonFunctional N g) ∧
      densityKL (ctrlDensity Ψ β) = densityKL g := by
  obtain ⟨hg_cont, hg_pos, hg_int⟩ := (isContPosDensity_iff g).mp hg
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, clamp u = u := fun u hu ↦ by
    simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
  let Ψ : ℝ → ℝ := fun u ↦ β * Real.log (g (clamp u))
  have hg_comp : Continuous (fun u ↦ g (clamp u)) :=
    hg_cont.comp_continuous hclamp_cont hclamp_mem
  have hΨ_cont : Continuous Ψ :=
    continuous_const.mul (hg_comp.log fun u ↦ (hg_pos _ (hclamp_mem u)).ne')
  have hexp_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (Ψ u / β) = g u := fun u hu ↦ by
    dsimp only [Ψ]
    rw [hclamp_eq u hu, mul_div_cancel_left₀ _ hβ.ne', Real.exp_log (hg_pos u hu)]
  have hZ : ctrlPartition Ψ β = 1 := by
    rw [ctrlPartition_def]
    calc
      ∫ u in (0 : ℝ)..1, Real.exp (Ψ u / β) = ∫ u in (0 : ℝ)..1, g u :=
        intervalIntegral.integral_congr fun u hu ↦
          hexp_eq u (by simpa [Set.uIcc_of_le zero_le_one] using hu)
      _ = 1 := hg_int
  have hdens : ∀ u ∈ Set.Icc (0 : ℝ) 1, ctrlDensity Ψ β u = g u := fun u hu ↦ by
    rw [ctrlDensity_def, hexp_eq u hu, hZ, div_one]
  have hcdf : ∀ u ∈ Set.Icc (0 : ℝ) 1, densityCDF (ctrlDensity Ψ β) u = densityCDF g u := by
    intro u hu
    rw [densityCDF_def, densityCDF_def]
    refine intervalIntegral.integral_congr fun t ht ↦ hdens t ?_
    rw [Set.uIcc_of_le hu.1] at ht
    exact ⟨ht.1, ht.2.trans hu.2⟩
  refine ⟨Ψ, hΨ_cont, hdens, fun N ↦ ?_, fun N ↦ ?_, ?_⟩
  · rw [bonFunctional_def, bonFunctional_def]
    congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [hcdf u (by simpa [Set.uIcc_of_le zero_le_one] using hu)]
  · rw [wonFunctional_def, wonFunctional_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [hcdf u (by simpa [Set.uIcc_of_le zero_le_one] using hu)]
  · rw [densityKL_def, densityKL_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [hdens u (by simpa [Set.uIcc_of_le zero_le_one] using hu)]

private lemma transform_eq_add_const_of_ctrlDensity_eq {Φ optT : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hΦ_cont : ContinuousOn Φ (Set.Icc (0 : ℝ) 1))
    (hopt_cont : ContinuousOn optT (Set.Icc (0 : ℝ) 1))
    (hdens : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ctrlDensity Φ β u = Real.exp (optT u / β) / ∫ s in (0 : ℝ)..1, Real.exp (optT s / β)) :
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, Φ u = optT u + C := by
  have hexpΦ_int : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp_continuousOn (hΦ_cont.div_const β)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hZΦ : 0 < ctrlPartition Φ β := ctrlPartition_pos hexpΦ_int
  have hexpOpt_int : IntegrableOn (fun u ↦ Real.exp (optT u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp_continuousOn (hopt_cont.div_const β)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hZOpt : 0 < ∫ s in (0 : ℝ)..1, Real.exp (optT s / β) := by
    rw [← ctrlPartition_def]
    exact ctrlPartition_pos hexpOpt_int
  refine ⟨β * (Real.log (ctrlPartition Φ β) - Real.log (∫ s in (0 : ℝ)..1, Real.exp (optT s / β))),
    fun u hu ↦ ?_⟩
  have hlog := congrArg Real.log (hdens u hu)
  rw [ctrlDensity_def, Real.log_div (Real.exp_pos _).ne' hZΦ.ne', Real.log_exp,
    Real.log_div (Real.exp_pos _).ne' hZOpt.ne', Real.log_exp] at hlog
  have hmul := congrArg (fun t ↦ β * t) hlog
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp at hmul
  linarith

/-- **Policy-level Coupled Fixed-Point Characterization (`cor:coupled_won`, Best-of-N)**:
for any continuous language model `(r, μ_ref)` at prompt `x`, any `N > 0`, `β > 0`, and any
measurable reward transformation `Φ` continuous on `[0, 1]`, if `ctrlPolicy μ_ref Φ r β x`
solves the Best-of-N InfAlign problem (`IsInfAlignMaximizer`), then its induced density
`f := ctrlDensity Φ β` satisfies the coupled fixed-point equation
`f(u) = exp(bonOptTransform N f u / β) / ∫₀¹ exp(bonOptTransform N f s / β) ds` on `[0, 1]`,
and `Φ` agrees with `bonOptTransform N f` on `[0, 1]` up to an additive constant. -/
theorem cor_coupled_bon_of_infAlignMaximizer {X Y : Type*} [MeasurableSpace Y]
    {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β)
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ_cont : ContinuousOn Φ (Set.Icc (0 : ℝ) 1))
    (hmax : IsInfAlignMaximizer (bestOfNPolicy hN r) μ_ref r β x (ctrlPolicy μ_ref Φ r β x)) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      ctrlDensity Φ β u = Real.exp (bonOptTransform N (ctrlDensity Φ β) u / β) /
        ∫ s in (0 : ℝ)..1, Real.exp (bonOptTransform N (ctrlDensity Φ β) s / β)) ∧
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Φ u = bonOptTransform N (ctrlDensity Φ β) u + C := by
  have hexpΦ : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp_continuousOn (hΦ_cont.div_const β)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hΦexpΦ : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (hΦ_cont.mul (Real.continuous_exp.comp_continuousOn
      (hΦ_cont.div_const β))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf : IsContPosDensity (ctrlDensity Φ β) := isContPosDensity_ctrlDensity hΦ_cont
  have hf_max : ∀ g, IsContPosDensity g →
      bonFunctional N g - β * densityKL g ≤
        bonFunctional N (ctrlDensity Φ β) - β * densityKL (ctrlDensity Φ β) := by
    intro g hg
    obtain ⟨Ψ, hΨ_cont, _, hbonΨ, _, hklΨ⟩ := exists_continuous_ctrlDensity_eq hβ hg
    have hexpΨ : IntegrableOn (fun u ↦ Real.exp (Ψ u / β)) (Set.Ioc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (hΨ_cont.div_const β)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hΨexpΨ : IntegrableOn (fun u ↦ Ψ u * Real.exp (Ψ u / β)) (Set.Ioc (0 : ℝ) 1) :=
      (hΨ_cont.mul (Real.continuous_exp.comp
        (hΨ_cont.div_const β))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hopt := ((isInfAlignMaximizer_iff _ _ _ _ _ _).mp hmax).2.2
      (ctrlPolicy μ_ref Ψ r β x)
      (isProbabilityMeasure_ctrlPolicy hc hΨ_cont.measurable hexpΨ)
      (klDiv_ctrlPolicy_ne_top hc hΨ_cont.measurable hexpΨ hΨexpΨ)
    rw [infAlignObj_def, infAlignObj_def,
      inferenceWinRate_bestOfN_eq_bonFunctional hN hc hΨ_cont.measurable hexpΨ,
      inferenceWinRate_bestOfN_eq_bonFunctional hN hc hΦ_meas hexpΦ,
      klDiv_ctrlPolicy_eq_densityKL hc hβ hΨ_cont.measurable hexpΨ hΨexpΨ,
      klDiv_ctrlPolicy_eq_densityKL hc hβ hΦ_meas hexpΦ hΦexpΦ,
      hbonΨ N, hklΨ] at hopt
    exact hopt
  have hdens := cor_coupled_bon hN hβ hf hf_max
  exact ⟨hdens, transform_eq_add_const_of_ctrlDensity_eq hβ hΦ_cont
    (continuousOn_bonOptTransform N ((isContPosDensity_iff _).mp hf).1) hdens⟩

/-- **Policy-level Coupled Fixed-Point Characterization (`cor:coupled_won`, Worst-of-N)**:
for any continuous language model `(r, μ_ref)` at prompt `x`, any `N > 0`, `β > 0`, and any
measurable reward transformation `Φ` continuous on `[0, 1]`, if `ctrlPolicy μ_ref Φ r β x`
solves the Worst-of-N InfAlign problem (`IsInfAlignMaximizer`), then its induced density
`f := ctrlDensity Φ β` satisfies the coupled fixed-point equation
`f(u) = exp(wonOptTransform N f u / β) / ∫₀¹ exp(wonOptTransform N f s / β) ds` on `[0, 1]`,
and `Φ` agrees with `wonOptTransform N f` on `[0, 1]` up to an additive constant. -/
theorem cor_coupled_won_of_infAlignMaximizer {X Y : Type*} [MeasurableSpace Y]
    {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β)
    {r : X → Y → ℝ} {μ_ref : Measure Y} {x : X} (hc : IsContinuousPolicy r μ_ref x)
    {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ_cont : ContinuousOn Φ (Set.Icc (0 : ℝ) 1))
    (hmax : IsInfAlignMaximizer (worstOfNPolicy hN r) μ_ref r β x (ctrlPolicy μ_ref Φ r β x)) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      ctrlDensity Φ β u = Real.exp (wonOptTransform N (ctrlDensity Φ β) u / β) /
        ∫ s in (0 : ℝ)..1, Real.exp (wonOptTransform N (ctrlDensity Φ β) s / β)) ∧
    ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Φ u = wonOptTransform N (ctrlDensity Φ β) u + C := by
  have hexpΦ : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp_continuousOn (hΦ_cont.div_const β)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hΦexpΦ : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (hΦ_cont.mul (Real.continuous_exp.comp_continuousOn
      (hΦ_cont.div_const β))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf : IsContPosDensity (ctrlDensity Φ β) := isContPosDensity_ctrlDensity hΦ_cont
  have hf_max : ∀ g, IsContPosDensity g →
      wonFunctional N g - β * densityKL g ≤
        wonFunctional N (ctrlDensity Φ β) - β * densityKL (ctrlDensity Φ β) := by
    intro g hg
    obtain ⟨Ψ, hΨ_cont, _, _, hwonΨ, hklΨ⟩ := exists_continuous_ctrlDensity_eq hβ hg
    have hexpΨ : IntegrableOn (fun u ↦ Real.exp (Ψ u / β)) (Set.Ioc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (hΨ_cont.div_const β)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hΨexpΨ : IntegrableOn (fun u ↦ Ψ u * Real.exp (Ψ u / β)) (Set.Ioc (0 : ℝ) 1) :=
      (hΨ_cont.mul (Real.continuous_exp.comp
        (hΨ_cont.div_const β))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hopt := ((isInfAlignMaximizer_iff _ _ _ _ _ _).mp hmax).2.2
      (ctrlPolicy μ_ref Ψ r β x)
      (isProbabilityMeasure_ctrlPolicy hc hΨ_cont.measurable hexpΨ)
      (klDiv_ctrlPolicy_ne_top hc hΨ_cont.measurable hexpΨ hΨexpΨ)
    rw [infAlignObj_def, infAlignObj_def,
      inferenceWinRate_worstOfN_eq_wonFunctional hN hc hΨ_cont.measurable hexpΨ,
      inferenceWinRate_worstOfN_eq_wonFunctional hN hc hΦ_meas hexpΦ,
      klDiv_ctrlPolicy_eq_densityKL hc hβ hΨ_cont.measurable hexpΨ hΨexpΨ,
      klDiv_ctrlPolicy_eq_densityKL hc hβ hΦ_meas hexpΦ hΦexpΦ,
      hwonΨ N, hklΨ] at hopt
    exact hopt
  have hdens := cor_coupled_won hN hβ hf hf_max
  exact ⟨hdens, transform_eq_add_const_of_ctrlDensity_eq hβ hΦ_cont
    (continuousOn_wonOptTransform N ((isContPosDensity_iff _).mp hf).1) hdens⟩

end CoupledFixedPointConnection

section NonVacuity

/-- Joint non-vacuity witness on a genuine non-degenerate continuous language model (`Y = ℝ`,
`μ_ref = TauCeti.Probability.uniformMeasure 0 1`, `r _ y = y`, `N = 4`, `β = 1`,
`Φ = expTiltTransform 2`): verifies `IsContinuousPolicy`, calibration of both `bestOfNPolicy` and
`worstOfNPolicy`, all integrability hypotheses of `thm_calibrated_procedure_extended`,
`thm_wr_bon`, `thm_wr_won`, and `thm_kl_bon_won`, `IsContPosDensity (ctrlDensity Φ β)`, and the
exact agreement with `bonFunctional`, `wonFunctional`, and `densityKL`. -/
theorem nonvacuity_continuous_ctrl_bon_won :
    let r : Unit → ℝ → ℝ := fun _ y ↦ y
    let μ_ref : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let N : ℕ := 4
    let β : ℝ := 1
    let Φ : ℝ → ℝ := expTiltTransform 2
    ∃ (hN : 0 < N),
      0 < β ∧
      IsContinuousPolicy r μ_ref () ∧
      IsCalibratedProcedure (bestOfNPolicy hN r) r (fun u ↦ (N : ℝ) * u ^ (N - 1)) ∧
      IsCalibratedProcedure (worstOfNPolicy hN r) r (fun u ↦ (N : ℝ) * (1 - u) ^ (N - 1)) ∧
      Measurable Φ ∧
      IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) ∧
      IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) ∧
      IsContPosDensity (ctrlDensity Φ β) ∧
      inferenceWinRate (bestOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β ()) μ_ref () =
        bonFunctional N (ctrlDensity Φ β) ∧
      inferenceWinRate (worstOfNPolicy hN r) r (ctrlPolicy μ_ref Φ r β ()) μ_ref () =
        wonFunctional N (ctrlDensity Φ β) ∧
      (klDiv (ctrlPolicy μ_ref Φ r β ()) μ_ref).toReal = densityKL (ctrlDensity Φ β) := by
  intro r μ_ref N β Φ
  have hN : 0 < N := by decide
  have hβ : 0 < β := zero_lt_one
  have hc : IsContinuousPolicy r μ_ref () := isContinuousPolicy_uniformMeasure_zero_one
  have hBoN := isCalibratedProcedure_bestOfN hN r
  have hWoN := isCalibratedProcedure_worstOfN hN r
  have hΦ_cont : Continuous Φ := continuous_expTiltTransform 2
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (hΦ_cont.div_const β)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1) :=
    (hΦ_cont.mul (Real.continuous_exp.comp
      (hΦ_cont.div_const β))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdens : IsContPosDensity (ctrlDensity Φ β) :=
    isContPosDensity_ctrlDensity hΦ_cont.continuousOn
  have hcanon := canonical_uniform_ctrl_bon_won hN hβ hΦ_meas hexp hΦexp
  exact ⟨hN, hβ, hc, hBoN, hWoN, hΦ_meas, hexp, hΦexp, hdens, hcanon.1, hcanon.2.1, hcanon.2.2⟩

/-- Non-vacuity witness for the policy-level Corollary 2 theorems
(`cor_coupled_bon_of_infAlignMaximizer` and `cor_coupled_won_of_infAlignMaximizer`): on the
canonical `[0, 1]` continuous model at `N = 1`, `β = 1`, `Φ = id`, `ctrlPolicy` is a genuine
`IsInfAlignMaximizer` for both `bestOfNPolicy` and `worstOfNPolicy`. -/
theorem nonvacuity_cor_coupled_policy_bon_won :
    let r : Unit → ℝ → ℝ := fun _ y ↦ y
    let μ_ref : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let N : ℕ := 1
    let β : ℝ := 1
    let Φ : ℝ → ℝ := id
    ∃ (hN : 0 < N),
      0 < β ∧
      IsContinuousPolicy r μ_ref () ∧
      Measurable Φ ∧
      ContinuousOn Φ (Set.Icc (0 : ℝ) 1) ∧
      IsInfAlignMaximizer (bestOfNPolicy hN r) μ_ref r β () (ctrlPolicy μ_ref Φ r β ()) ∧
      IsInfAlignMaximizer (worstOfNPolicy hN r) μ_ref r β () (ctrlPolicy μ_ref Φ r β ()) := by
  intro r μ_ref N β Φ
  have hN : 0 < N := zero_lt_one
  have hbon1 : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → bestOfNPolicy hN r () μ = μ := by
    intro μ hμ
    have hsel : bestOfNSelector hN r () = Function.eval (0 : Fin 1) := by
      ext ys
      rw [bestOfNSelector_def, Subsingleton.elim (argMaxIndex hN fun i ↦ r () (ys i)) 0]
    rw [bestOfNPolicy_def, hsel]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
  have hwon1 : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → worstOfNPolicy hN r () μ = μ := by
    intro μ hμ
    have hsel : worstOfNSelector hN r () = Function.eval (0 : Fin 1) := by
      ext ys
      rw [worstOfNSelector_def, Subsingleton.elim (argMinIndex hN fun i ↦ r () (ys i)) 0]
    rw [worstOfNPolicy_def, hsel]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
  have hno := (cor_no_inference_procedure (μ_ref := μ_ref) (r := r) (x := ())
    zero_lt_one measurable_id).1
  have hctrl_eq : ctrlPolicy μ_ref Φ r β () =
      gibbsPolicy μ_ref (fun x' y ↦ calibratedReward r μ_ref x' y) 1 () :=
    ctrlPolicy_def μ_ref Φ r β ()
  rw [← hctrl_eq] at hno
  obtain ⟨hprob, hkl, hopt⟩ := (isInfAlignMaximizer_iff _ _ _ _ _ _).mp hno
  refine ⟨hN, zero_lt_one, isContinuousPolicy_uniformMeasure_zero_one, measurable_id,
    continuousOn_id, ?_, ?_⟩
  · rw [isInfAlignMaximizer_iff]
    refine ⟨hprob, hkl, fun μ hμ hklμ ↦ ?_⟩
    have hle := hopt μ hμ hklμ
    rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_def, inferenceWinRate_def] at hle
    rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_def, inferenceWinRate_def,
      hbon1 μ hμ, hbon1 _ hprob, hbon1 μ_ref inferInstance]
    exact hle
  · rw [isInfAlignMaximizer_iff]
    refine ⟨hprob, hkl, fun μ hμ hklμ ↦ ?_⟩
    have hle := hopt μ hμ hklμ
    rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_def, inferenceWinRate_def] at hle
    rw [infAlignObj_def, infAlignObj_def, inferenceWinRate_def, inferenceWinRate_def,
      hwon1 μ hμ, hwon1 _ hprob, hwon1 μ_ref inferInstance]
    exact hle

end NonVacuity

end Papers.arxiv_2412_19792

end
