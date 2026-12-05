module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.ConfidenceIntervals
public import Papers.arxiv_2408_04595.GrowingArms
import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Gaussian Bandit Witness and Eq. `(3.4)` Counterexample

This module provides:
1. A genuine, non-degenerate `K`-armed Gaussian UCB bandit construction (`gaussBanditMeasure`,
   `gaussRewardTable`, `gaussUCBArms`, `gaussUCBRewards`) on `Fin K → ℕ → ℝ`, proving that every
   hypothesis of Theorem 3.1 (`bandit_stability`), Corollary 1
   (`bandit_sampleVar_tendstoInMeasure`), and Theorem 3.2 (`ucb_confidence_interval_coverage`) is
   jointly inhabited on a standard non-degenerate Gaussian bandit
   (`gaussBandit_twoArm_stability`, `gaussBandit_twoArm_confInterval_coverage`).
2. A compiling asymptotic counterexample (`litConfInterval_coverage_tendsto_zero` and
   `gaussBandit_twoArm_litConfInterval_coverage_tendsto_zero`) showing that the literal interval
   `litConfInterval` written in `Eq. (3.4)`—which omits the square root on `n_{a, T}` and the
   square on `u_a \hat{\sigma}_a`—has coverage converging to `0` rather than `\Phi(z) - \Phi(-z)`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2408_04595

public section

section GaussianBanditWitness

/-- Sample space of infinite i.i.d. reward tables `(Y_{a, m})_{a ∈ Fin K, m ∈ ℕ}` for a `K`-armed
stochastic bandit. -/
abbrev GaussBanditSpace (K : ℕ) : Type :=
  Fin K → ℕ → ℝ

/-- Product Gaussian law on `GaussBanditSpace K` under which arm `a` yields i.i.d. `N(μ a, 1)`
rewards across pulls `m : ℕ`, independently across arms `a : Fin K`. -/
noncomputable def gaussBanditMeasure {K : ℕ} (μ : Fin K → ℝ) : Measure (GaussBanditSpace K) :=
  Measure.infinitePi fun a : Fin K ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ a) 1

/-- Canonical latent reward table `Y a m ω = ω a m` on `GaussBanditSpace K`. -/
def gaussRewardTable {K : ℕ} (a : Fin K) (m : ℕ) (ω : GaussBanditSpace K) : ℝ :=
  ω a m

/-- Constructive UCB arm sequence `A_{T, t}(ω)` driven by the reward table
`ω : GaussBanditSpace K`. -/
noncomputable def gaussUCBArms {K : ℕ} (hK : 0 < K) (T t : ℕ) (ω : GaussBanditSpace K) : Fin K :=
  ucbPolicyArms hK T (fun a m ↦ ω a m) t

/-- Constructive UCB observed reward sequence `X_{T, t}(ω)` coupled to `gaussUCBArms`. -/
noncomputable def gaussUCBRewards {K : ℕ} (hK : 0 < K) (T t : ℕ) (ω : GaussBanditSpace K) : ℝ :=
  ucbPolicyRewards hK T (fun a m ↦ ω a m) t

/-- `gaussBanditMeasure μ` is a probability measure. -/
instance isProbabilityMeasure_gaussBanditMeasure {K : ℕ} (μ : Fin K → ℝ) :
    IsProbabilityMeasure (gaussBanditMeasure μ) := by
  dsimp [gaussBanditMeasure]
  infer_instance

/-- Under `gaussBanditMeasure μ`, each reward `gaussRewardTable a m` has law
`gaussianReal (μ a) 1`. -/
lemma hasLaw_gaussRewardTable {K : ℕ} (μ : Fin K → ℝ) (a : Fin K) (m : ℕ) :
    HasLaw (gaussRewardTable a m) (gaussianReal (μ a) 1) (gaussBanditMeasure μ) where
  aemeasurable := ((measurable_pi_apply m).comp (measurable_pi_apply a)).aemeasurable
  map_eq := by
    have hcomp :
        gaussRewardTable a m = (fun f : ℕ → ℝ ↦ f m) ∘ (fun ω : GaussBanditSpace K ↦ ω a) :=
      rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply a)]
    dsimp [gaussBanditMeasure]
    rw [Measure.infinitePi_map_eval
        (fun b : Fin K ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ b) 1) a,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal (μ a) 1) m]

/-- `gaussRewardTable` under `gaussBanditMeasure μ` forms a valid `1`-sub-Gaussian bandit
environment (`IsSubgaussianBanditEnv`) with mean vector `μ`, variance vector `1`, and
sub-Gaussian parameter `1`. -/
theorem isSubgaussianBanditEnv_gaussBandit {K : ℕ} (μ : Fin K → ℝ) :
    IsSubgaussianBanditEnv (gaussBanditMeasure μ) μ (fun _ ↦ 1) (fun _ ↦ 1) gaussRewardTable where
  measurable_reward a m := (measurable_pi_apply m).comp (measurable_pi_apply a)
  indep_arms :=
    iIndepFun_infinitePi
      (P := fun a : Fin K ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ a) 1)
      (X := fun _ f ↦ f) (fun _ ↦ measurable_id)
  indep_pulls a := by
    have hmap :
        (gaussBanditMeasure μ).map (fun ω : GaussBanditSpace K ↦ ω a) =
          Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ a) 1 := by
      dsimp [gaussBanditMeasure]
      exact Measure.infinitePi_map_eval
        (fun b : Fin K ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ b) 1) a
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal (μ a) 1)
        (X := fun _ x ↦ x) (fun _ ↦ measurable_id))) S hsets
    have hpre :
        (⋂ m ∈ S, gaussRewardTable a m ⁻¹' sets m) =
          (fun ω : GaussBanditSpace K ↦ ω a) ⁻¹' (⋂ m ∈ S, (fun f : ℕ → ℝ ↦ f m) ⁻¹' sets m) := by
      ext ω; simp [gaussRewardTable]
    have hm_inter : MeasurableSet (⋂ m ∈ S, (fun f : ℕ → ℝ ↦ f m) ⁻¹' sets m) :=
      S.measurableSet_biInter fun m hm ↦ (measurable_pi_apply m) (hsets m hm)
    have hprod_eq :
        (∏ m ∈ S, (gaussBanditMeasure μ) (gaussRewardTable a m ⁻¹' sets m)) =
          ∏ m ∈ S, (Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ a) 1)
            ((fun f : ℕ → ℝ ↦ f m) ⁻¹' sets m) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hpre_m :
          gaussRewardTable a m ⁻¹' sets m =
            (fun ω : GaussBanditSpace K ↦ ω a) ⁻¹' ((fun f : ℕ → ℝ ↦ f m) ⁻¹' sets m) := rfl
      rw [hpre_m, ← Measure.map_apply (measurable_pi_apply a)
        ((measurable_pi_apply m) (hsets m hm)), hmap]
    rw [hpre, ← Measure.map_apply (measurable_pi_apply a) hm_inter, hmap, hprod_eq]
    exact hind
  ident_pulls a m :=
    ⟨((measurable_pi_apply m).comp (measurable_pi_apply a)).aemeasurable,
      ((measurable_pi_apply 1).comp (measurable_pi_apply a)).aemeasurable,
      (hasLaw_gaussRewardTable μ a m).map_eq.trans (hasLaw_gaussRewardTable μ a 1).map_eq.symm⟩
  mean_eq a :=
    (hasLaw_gaussRewardTable μ a 1).integral_eq.trans integral_id_gaussianReal
  var_eq a := by
    have hlaw := hasLaw_gaussRewardTable μ a 1
    have hmean : ∫ x, gaussRewardTable a 1 x ∂(gaussBanditMeasure μ) = μ a :=
      hlaw.integral_eq.trans integral_id_gaussianReal
    have hvar : Var[gaussRewardTable a 1; gaussBanditMeasure μ] = 1 := by
      rw [hlaw.variance_eq]
      exact_mod_cast (variance_id_gaussianReal (μ := μ a) (v := 1))
    rw [variance_eq_integral hlaw.aemeasurable, hmean] at hvar
    exact hvar
  subgaussian a := by
    have hlaw := hasLaw_gaussRewardTable μ a 1
    have hcent :
        HasLaw (fun ω ↦ gaussRewardTable a 1 ω - μ a) (gaussianReal 0 1)
          (gaussBanditMeasure μ) :=
      { aemeasurable :=
          (measurable_sub_const (μ a)).aemeasurable.comp_aemeasurable hlaw.aemeasurable
        map_eq := by
          have hcomp :
              (fun ω ↦ gaussRewardTable a 1 ω - μ a) =
                (fun x : ℝ ↦ x - μ a) ∘ gaussRewardTable a 1 := rfl
          rw [hcomp, ← Measure.map_map (measurable_sub_const (μ a))
              ((measurable_pi_apply 1).comp (measurable_pi_apply a)),
            hlaw.map_eq]
          simpa [sub_eq_add_neg] using
            (gaussianReal_map_add_const (μ := μ a) (v := 1) (-μ a)) }
    simpa only [one_pow, Real.toNNReal_one] using
      hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hcent

/-- `gaussUCBArms` satisfies `IsUCBAllocation` on every path `ω : GaussBanditSpace K`. -/
theorem isUCBAllocation_gaussUCB {K : ℕ} (hK : 0 < K) (T : ℕ) (ω : GaussBanditSpace K) :
    IsUCBAllocation (gaussUCBArms hK T) (gaussUCBRewards hK T) T ω :=
  isUCBAllocation_ucbPolicyArms hK T (fun a m ↦ ω a m)

/-- `gaussUCBRewards` is realized from `gaussRewardTable` along `gaussUCBArms` on every path `ω`. -/
theorem isRewardTableRealization_gaussUCB {K : ℕ} (hK : 0 < K) (T : ℕ) (ω : GaussBanditSpace K) :
    IsRewardTableRealization (gaussUCBArms hK T) (gaussUCBRewards hK T) gaussRewardTable T ω := by
  intro t _
  rfl

private lemma measurable_of_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] (f : α → β)
    (hf : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s _
  have hpre : f ⁻¹' s = ⋃ y ∈ s, f ⁻¹' {y} := by ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hf y

private lemma measurable_eval_countable_right {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {f : Ω → ι} (hf : Measurable f) (g : ι → Ω → ℝ) (hg : ∀ i : ι, Measurable (g i)) :
    Measurable (fun ω ↦ g (f ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ g (f ω) ω) ⁻¹' s = ⋃ i : ι, (f ⁻¹' {i} ∩ g i ⁻¹' s) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦
    (hf (measurableSet_singleton i)).inter (hg i hs)

private lemma measurable_argmaxFin {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    {f : Fin K → Ω → ℝ} (hf : ∀ a : Fin K, Measurable (f a)) :
    Measurable (fun ω ↦ argmaxFin hK fun a ↦ f a ω) := by
  refine measurable_of_discrete (fun ω ↦ argmaxFin hK fun a ↦ f a ω) fun b ↦ ?_
  let maxSet (ω : Ω) : Finset (Fin K) :=
    Finset.univ.filter fun a : Fin K ↦ ∀ c : Fin K, f c ω ≤ f a ω
  have hmaxSet_meas : ∀ S : Finset (Fin K), MeasurableSet {ω | maxSet ω = S} := by
    intro S
    have heq : {ω | maxSet ω = S} =
        (⋂ a ∈ S, ⋂ c : Fin K, {ω | f c ω ≤ f a ω}) ∩
          (⋂ a ∈ (Finset.univ \ S), ⋃ c : Fin K, {ω | ¬ f c ω ≤ f a ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, maxSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Finset.mem_sdiff]
      constructor
      · intro h
        exact ⟨fun a ha c ↦ (h a).mpr ha c, fun a ha ↦ by
          by_contra! hall
          exact ha ((h a).mp hall)⟩
      · rintro ⟨h1, h2⟩ a
        refine ⟨fun ha ↦ ?_, fun ha ↦ h1 a ha⟩
        by_contra haS
        obtain ⟨c, hc⟩ := h2 a haS
        exact hc (ha c)
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact S.measurableSet_biInter fun a _ ↦ MeasurableSet.iInter fun c ↦
        measurableSet_le (hf c) (hf a)
    · exact (Finset.univ \ S).measurableSet_biInter fun a _ ↦ MeasurableSet.iUnion fun c ↦
        (measurableSet_le (hf c) (hf a)).compl
  have hconst : ∀ (S : Finset (Fin K)) {ω₁ ω₂ : Ω},
      maxSet ω₁ = S → maxSet ω₂ = S →
        argmaxFin hK (fun a ↦ f a ω₁) = argmaxFin hK (fun a ↦ f a ω₂) := by
    intro S ω₁ ω₂ h1 h2
    dsimp only [maxSet] at h1 h2
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [argmaxFin_def, argmaxFin_def]
    have hp : (fun a : Fin K ↦ a ∈ Finset.univ ∧ ∀ c ∈ Finset.univ, f c ω₁ ≤ f a ω₁) =
        (fun a : Fin K ↦ a ∈ Finset.univ ∧ ∀ c ∈ Finset.univ, f c ω₂ ≤ f a ω₂) := by
      ext a
      simp only [Finset.mem_univ, forall_true_left, true_and]
      rw [h1 a, h2 a]
    congr 1
  have hunion :
      (fun ω ↦ argmaxFin hK fun a ↦ f a ω) ⁻¹' {b} =
        ⋃ (S : Finset (Fin K)) (_ : ∀ ω, maxSet ω = S → argmaxFin hK (fun a ↦ f a ω) = b),
          {ω | maxSet ω = S} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hb
      exact ⟨maxSet ω, fun ω' hS ↦ (hconst (maxSet ω) hS rfl).trans hb, rfl⟩
    · rintro ⟨S, hSb, hS⟩
      exact hSb ω hS
  rw [hunion]
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ hmaxSet_meas S

private lemma measurable_ucbPolicyPrefix_coord {K : ℕ} (hK : 0 < K) (T n : ℕ) :
    ∀ i : Fin (n + 1), Measurable (fun ω : GaussBanditSpace K ↦
      ucbPolicyPrefix hK T (fun a m ↦ ω a m) n i) := by
  induction n with
  | zero =>
    intro i
    fin_cases i
    exact measurable_const
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp_rw [ucbPolicyPrefix_succ, Fin.snoc_last]
      split_ifs with hlt
      · exact measurable_const
      · refine measurable_argmaxFin hK fun a ↦ ?_
        let Aprev (s : ℕ) (_ : Unit) (ω : GaussBanditSpace K) : Fin K :=
          if hs : s ≤ n then ucbPolicyPrefix hK T (fun b m ↦ ω b m) n ⟨s, Nat.lt_succ_of_le hs⟩
          else ⟨0, hK⟩
        have hAprev_meas : ∀ s, Measurable (fun ω : GaussBanditSpace K ↦ Aprev s () ω) := by
          intro s
          dsimp only [Aprev]
          split_ifs with hs
          · exact ih ⟨s, Nat.lt_succ_of_le hs⟩
          · exact measurable_const
        let Xprev (s : ℕ) (_ : Unit) (ω : GaussBanditSpace K) : ℝ :=
          ω (Aprev s () ω) (pullCount (fun r _ ↦ Aprev r () ω) (Aprev s () ω) s ())
        have hXprev_meas : ∀ s, Measurable (fun ω : GaussBanditSpace K ↦ Xprev s () ω) := by
          intro s
          have hpair : Measurable (fun ω : GaussBanditSpace K ↦
              (Aprev s () ω, pullCount (fun r _ ↦ Aprev r () ω) (Aprev s () ω) s ())) := by
            refine Measurable.prodMk (hAprev_meas s) ?_
            refine measurable_of_discrete
              (fun ω : GaussBanditSpace K ↦
                pullCount (fun r _ ↦ Aprev r () ω) (Aprev s () ω) s ()) fun c ↦ ?_
            have hunion :
                (fun ω : GaussBanditSpace K ↦
                  pullCount (fun r _ ↦ Aprev r () ω) (Aprev s () ω) s ()) ⁻¹' {c} =
                  ⋃ b : Fin K, ({ω | Aprev s () ω = b} ∩
                    {ω | pullCount (fun r _ ↦ Aprev r () ω) b s () = c}) := by
              ext ω; simp
            rw [hunion]
            exact MeasurableSet.iUnion fun b ↦
              (hAprev_meas s (measurableSet_singleton b)).inter
                (measurable_pullCount (fun r ↦ hAprev_meas r) b s (measurableSet_singleton c))
          exact measurable_eval_countable_right hpair
            (fun (q : Fin K × ℕ) (ω : GaussBanditSpace K) ↦ ω q.1 q.2)
            (fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
        have hpull_meas := measurable_pullCount (fun r ↦ hAprev_meas r) a n
        have hsum_meas : Measurable (fun ω : GaussBanditSpace K ↦
            armSum (fun r _ ↦ Aprev r () ω) (fun r _ ↦ Xprev r () ω) a n ()) := by
          simp only [armSum_def]
          refine Finset.measurable_sum _ fun s _ ↦ ?_
          exact Measurable.ite (hAprev_meas s (measurableSet_singleton a))
            (hXprev_meas s) measurable_const
        have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
        exact (hsum_meas.div (hcast_meas.comp hpull_meas)).add
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.div (hcast_meas.comp hpull_meas)))
    · simp_rw [ucbPolicyPrefix_castSucc]
      exact ih j

/-- `gaussUCBArms hK T t` is measurable on `GaussBanditSpace K` for all `T, t`. -/
theorem measurable_gaussUCBArms {K : ℕ} (hK : 0 < K) (T t : ℕ) :
    Measurable (gaussUCBArms hK T t) :=
  measurable_ucbPolicyPrefix_coord hK T t (Fin.last t)

/-- `gaussUCBRewards hK T t` is measurable on `GaussBanditSpace K` for all `T, t`. -/
theorem measurable_gaussUCBRewards {K : ℕ} (hK : 0 < K) (T t : ℕ) :
    Measurable (gaussUCBRewards hK T t) := by
  have hpair : Measurable (fun ω : GaussBanditSpace K ↦
      (gaussUCBArms hK T t ω, pullCount (gaussUCBArms hK T) (gaussUCBArms hK T t ω) t ω)) := by
    refine Measurable.prodMk (measurable_gaussUCBArms hK T t) ?_
    refine measurable_of_discrete
      (fun ω : GaussBanditSpace K ↦
        pullCount (gaussUCBArms hK T) (gaussUCBArms hK T t ω) t ω) fun c ↦ ?_
    have hunion :
        (fun ω : GaussBanditSpace K ↦
          pullCount (gaussUCBArms hK T) (gaussUCBArms hK T t ω) t ω) ⁻¹' {c} =
          ⋃ b : Fin K, ({ω | gaussUCBArms hK T t ω = b} ∩
            {ω | pullCount (gaussUCBArms hK T) b t ω = c}) := by
      ext ω; simp
    rw [hunion]
    exact MeasurableSet.iUnion fun b ↦
      (measurable_gaussUCBArms hK T t (measurableSet_singleton b)).inter
        (measurable_pullCount (fun r ↦ measurable_gaussUCBArms hK T r) b t
          (measurableSet_singleton c))
  exact measurable_eval_countable_right hpair
    (fun (q : Fin K × ℕ) (ω : GaussBanditSpace K) ↦ ω q.1 q.2)
    (fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))

/-- Canonical `2`-armed Gaussian mean vector `\mu = (1, 0)`. -/
@[expose] def twoArmMeans : Fin 2 → ℝ := fun a ↦ if a.1 = 0 then 1 else 0

@[simp]
lemma twoArmMeans_zero : twoArmMeans 0 = 1 := rfl

@[simp]
lemma twoArmMeans_one : twoArmMeans 1 = 0 := rfl

/-- **Joint intended-domain non-vacuity witness (Theorem 3.1)**: the `2`-armed Gaussian UCB bandit
with means `\mu = (1, 0)` and unit variances satisfies every hypothesis of `bandit_stability`. -/
theorem gaussBandit_twoArm_stability :
    ∀ a : Fin 2,
      IsArmStable (gaussBanditMeasure twoArmMeans) (gaussUCBArms (by omega : 0 < 2))
        (fun _ ↦ a) (fun T ↦ armTargetPulls 2 (fun b ↦ twoArmMeans 0 - twoArmMeans b) T a) := by
  have hK : 0 < 2 := by omega
  refine bandit_stability hK (isSubgaussianBanditEnv_gaussBandit twoArmMeans)
    (fun T _ ω ↦ isRewardTableRealization_gaussUCB hK T ω)
    (fun T _ ω ↦ isUCBAllocation_gaussUCB hK T ω)
    (fun a ↦ by fin_cases a <;> simp [twoArmMeans])
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun a ↦ ?_)
  fin_cases a
  · simp [twoArmMeans]
  · simp only [twoArmMeans, ↓reduceIte, one_ne_zero, sub_zero]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp
        ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

/-- **Joint intended-domain non-vacuity witness (Theorem 3.2)**: on the `2`-armed Gaussian UCB
bandit with means `\mu = (1, 0)` and unit variances, the repaired confidence interval `confInterval`
with `u = (1, 1)` and empirical variances `sampleVar` achieves exact asymptotic coverage
`\Phi(z) - \Phi(-z)` for every `z ≥ 0`. -/
theorem gaussBandit_twoArm_confInterval_coverage {z : ℝ} (hz : 0 ≤ z) :
    Tendsto
      (fun T : ℕ ↦
        (gaussBanditMeasure twoArmMeans).real
          {ω | (∑ a : Fin 2, (1 : ℝ) * twoArmMeans a) ∈
            confInterval (gaussUCBArms (by omega : 0 < 2) T)
              (gaussUCBRewards (by omega : 0 < 2) T)
              (fun a T ω ↦ sampleVar (gaussUCBArms (by omega : 0 < 2) T)
                (gaussUCBRewards (by omega : 0 < 2) T) a T ω)
              (fun _ ↦ 1) z T ω})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) := by
  have hK : 0 < 2 := by omega
  have hgap : ∀ a : Fin 2,
      Tendsto (fun T : ℕ ↦ (twoArmMeans ⟨0, hK⟩ - twoArmMeans a) / Real.sqrt (2 * Real.log T))
        atTop (𝓝 0) := by
    intro a
    fin_cases a
    · simp [twoArmMeans]
    · simp only [twoArmMeans, ↓reduceIte, one_ne_zero, sub_zero]
      exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num)
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have hvar := fun a : Fin 2 ↦
    bandit_sampleVar_tendstoInMeasure hK (isSubgaussianBanditEnv_gaussBandit twoArmMeans)
      (fun T _ ω ↦ isRewardTableRealization_gaussUCB hK T ω)
      (fun T _ ω ↦ isUCBAllocation_gaussUCB hK T ω)
      (fun b ↦ by fin_cases b <;> simp [twoArmMeans])
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hgap a
  exact ucb_confidence_interval_coverage hK (isSubgaussianBanditEnv_gaussBandit twoArmMeans)
    (fun T _ ω ↦ isRewardTableRealization_gaussUCB hK T ω)
    (fun T _ ω ↦ isUCBAllocation_gaussUCB hK T ω)
    (fun b ↦ by fin_cases b <;> simp [twoArmMeans])
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hgap
    (fun T t ↦ measurable_gaussUCBArms hK T t)
    (fun T t ↦ measurable_gaussUCBRewards hK T t)
    (fun _ ↦ zero_lt_one)
    (by simp)
    hvar hz

end GaussianBanditWitness

section Equation453Counterexample

/-- **Compiling counterexample for `Eq. (3.4)`**:
on a `2`-armed bandit with positive gap `\Delta_1 = \mu_0 - \mu_1 > 0` and unit variances
`\sigma_0^2 = \sigma_1^2 = 1`, if arm pulls satisfy Theorem 3.1 (`IsArmStable` with targets
`armTargetPulls 2 \Delta T a`), then the literal confidence interval `litConfInterval` from
`Eq. (3.4)`—whose half-width is
`z \sum_{a} u_a \hat{\sigma}_a / n_{a, T}` (with `n_{a, T}` instead of `\sqrt{n_{a, T}}` and
unsquared `u_a \hat{\sigma}_a`)—has coverage converging to `0` as `T \to \infty` for `u = (1, 1)`
and any `z > 0`, rather than `\Phi(z) - \Phi(-z) > 0`. -/
theorem litConfInterval_coverage_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {A : ℕ → ℕ → Ω → Fin 2} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin 2 → ℕ → Ω → ℝ}
    {μ lam : Fin 2 → ℝ} {B z : ℝ}
    (henv : IsSubgaussianBanditEnv P μ (fun _ ↦ 1) lam Y)
    (hreal : ∀ T, 2 ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hucb : ∀ T, 2 ≤ T → ∀ ω, IsUCBAllocation (A T) (X T) T ω)
    (hopt : μ 1 < μ 0)
    (hlam_nn : ∀ a : Fin 2, 0 ≤ lam a) (hlam_le : ∀ a : Fin 2, lam a ≤ B)
    (hA_meas : ∀ T t, Measurable (A T t)) (hX_meas : ∀ T t, Measurable (X T t))
    (hz : 0 < z) :
    Tendsto
      (fun T : ℕ ↦ P.real {ω | (∑ a : Fin 2, (1 : ℝ) * μ a) ∈
        litConfInterval (A T) (X T) (fun _ _ _ ↦ 1) (fun _ ↦ 1) z T ω})
      atTop (𝓝 0) := by
  have hK : 0 < 2 := by omega
  let Δ : Fin 2 → ℝ := fun b ↦ μ 0 - μ b
  have hΔ₀ : Δ ⟨0, hK⟩ = 0 := by simp [Δ]
  have hΔ₁_pos : 0 < Δ 1 := sub_pos.mpr hopt
  have hgap : ∀ a : Fin 2,
      Tendsto (fun T : ℕ ↦ (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0) := by
    intro a
    fin_cases a
    · simp
    · exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num)
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have hstab := bandit_stability hK henv hreal hucb
    (fun a ↦ by fin_cases a <;> [exact le_rfl; exact hopt.le]) hlam_nn hlam_le hgap
  let nStar : Fin 2 → ℕ → ℝ := fun a T ↦ armTargetPulls 2 Δ T a
  let seStar : ℕ → ℝ := fun T ↦ Real.sqrt (∑ a : Fin 2, (1 : ℝ) * (1 : ℝ) ^ 2 / nStar a T)
  have hnStar_pos : ∀ T ≥ 2, ∀ a : Fin 2, 0 < nStar a T := fun T hT a ↦
    armTargetPulls_pos hK hT hΔ₀ a
  have hseStar_pos : ∀ T ≥ 2, 0 < seStar T := by
    intro T hT
    refine Real.sqrt_pos.mpr ?_
    have h0 := hnStar_pos T hT 0
    have h1 := hnStar_pos T hT 1
    simp only [Fin.sum_univ_two]
    positivity
  have hnStar1_tendsto : Tendsto (nStar 1) atTop atTop :=
    tendsto_armTargetPulls_atTop (fun _ ↦ hK) (fun _ ↦ hΔ₀)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)) (hgap 1)
  have hnStar0_tendsto : Tendsto (nStar 0) atTop atTop :=
    tendsto_armTargetPulls_atTop (fun _ ↦ hK) (fun _ ↦ hΔ₀)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)) (hgap 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lip⟩ : ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < δ →
      cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r) < ε / 2 := by
    refine ⟨ε / 4, by positivity, fun r hr0 hr ↦ ?_⟩
    have h0 := abs_cdf_gaussianReal_sub_le 0 one_ne_zero r (-r)
    have hge1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      simp only [NNReal.coe_one, mul_one]
      linarith [Real.two_le_pi]
    have hle_abs := h0.trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hge1))
    rw [show r - (-r) = 2 * r by ring, abs_of_nonneg (by linarith : 0 ≤ 2 * r)] at hle_abs
    linarith [(abs_le.mp hle_abs).2]
  have hcov_δ := ucb_confidence_interval_coverage (u := fun _ ↦ 1) (z := δ / 2) hK henv hreal hucb
    (fun a ↦ by fin_cases a <;> [exact le_rfl; exact hopt.le]) hlam_nn hlam_le hgap
    hA_meas hX_meas (fun _ ↦ zero_lt_one) (by simp)
    (fun _ ↦ tendstoInMeasure_const_of_tendsto tendsto_const_nhds) (by positivity)
  have h1_ev := (tendstoInMeasure_iff_measureReal_norm.mp (hstab 1).1) (1 / 2 : ℝ) (by norm_num)
  have h0_ev := (tendstoInMeasure_iff_measureReal_norm.mp (hstab 0).1) (1 / 2 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    hcov_δ.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)),
    h1_ev.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)),
    h0_ev.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)),
    hnStar1_tendsto.eventually (eventually_gt_atTop ((16 * z / δ) ^ 2 + 1)),
    hnStar0_tendsto.eventually (eventually_gt_atTop ((16 * z / δ) ^ 2 + 1))] with
    T hT2 hcovT h1T h0T hn1_big hn0_big
  have hse_pos : 0 < seStar T := hseStar_pos T hT2
  have hn0_pos : 0 < nStar 0 T := hnStar_pos T hT2 0
  have hn1_pos : 0 < nStar 1 T := hnStar_pos T hT2 1
  have hsub :
      {ω | (∑ a : Fin 2, (1 : ℝ) * μ a) ∈
          litConfInterval (A T) (X T) (fun _ _ _ ↦ 1) (fun _ ↦ 1) z T ω} ⊆
        {ω | (∑ a : Fin 2, (1 : ℝ) * μ a) ∈
          confInterval (A T) (X T) (fun _ _ _ ↦ 1) (fun _ ↦ 1) (δ / 2) T ω} ∪
        ({ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 0 T ω : ℝ) / nStar 0 T - 1‖} ∪
          {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 1 T ω : ℝ) / nStar 1 T - 1‖}) := by
    intro ω hω
    rcases le_or_gt (1 / 2 : ℝ) ‖(pullCount (A T) 0 T ω : ℝ) / nStar 0 T - 1‖ with h0 | h0
    · exact Or.inr (Or.inl h0)
    · rcases le_or_gt (1 / 2 : ℝ) ‖(pullCount (A T) 1 T ω : ℝ) / nStar 1 T - 1‖ with h1 | h1
      · exact Or.inr (Or.inr h1)
      · refine Or.inl ?_
        simp only [Real.norm_eq_abs, abs_lt] at h0 h1
        have hpull0_ge : nStar 0 T / 2 ≤ (pullCount (A T) 0 T ω : ℝ) := by
          have h0_lt : 1 / 2 < (pullCount (A T) 0 T ω : ℝ) / nStar 0 T := by linarith [h0.1]
          have := (lt_div_iff₀ hn0_pos).mp h0_lt
          linarith
        have hpull1_ge : nStar 1 T / 2 ≤ (pullCount (A T) 1 T ω : ℝ) := by
          have h1_lt : 1 / 2 < (pullCount (A T) 1 T ω : ℝ) / nStar 1 T := by linarith [h1.1]
          have := (lt_div_iff₀ hn1_pos).mp h1_lt
          linarith
        have hpull0_pos : (0 : ℝ) < (pullCount (A T) 0 T ω : ℝ) := by linarith
        have hpull1_pos : (0 : ℝ) < (pullCount (A T) 1 T ω : ℝ) := by linarith
        have hpull0_le : (pullCount (A T) 0 T ω : ℝ) ≤ 2 * nStar 0 T := by
          have h0_gt : (pullCount (A T) 0 T ω : ℝ) / nStar 0 T < 2 := by linarith [h0.2]
          have := (div_lt_iff₀ hn0_pos).mp h0_gt
          linarith
        have hpull1_le : (pullCount (A T) 1 T ω : ℝ) ≤ 2 * nStar 1 T := by
          have h1_gt : (pullCount (A T) 1 T ω : ℝ) / nStar 1 T < 2 := by linarith [h1.2]
          have := (div_lt_iff₀ hn1_pos).mp h1_gt
          linarith
        have hse_ge0 : (Real.sqrt (nStar 0 T))⁻¹ ≤ seStar T := by
          rw [← Real.sqrt_inv]
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_two, one_mul, one_pow, one_div]
          linarith [inv_nonneg.mpr hn1_pos.le]
        have hse_ge1 : (Real.sqrt (nStar 1 T))⁻¹ ≤ seStar T := by
          rw [← Real.sqrt_inv]
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_two, one_mul, one_pow, one_div]
          linarith [inv_nonneg.mpr hn0_pos.le]
        have hsqrt0_gt : 16 * z / δ < Real.sqrt (nStar 0 T) := by
          rw [Real.lt_sqrt (by positivity)]
          linarith
        have hsqrt1_gt : 16 * z / δ < Real.sqrt (nStar 1 T) := by
          rw [Real.lt_sqrt (by positivity)]
          linarith
        have hterm0 : z * (1 / (pullCount (A T) 0 T ω : ℝ)) ≤ (δ / 8) * seStar T := by
          have hinv : 1 / (pullCount (A T) 0 T ω : ℝ) ≤ 2 / nStar 0 T := by
            rw [div_le_div_iff₀ hpull0_pos hn0_pos]; linarith
          have hsq : nStar 0 T = Real.sqrt (nStar 0 T) * Real.sqrt (nStar 0 T) :=
            (Real.mul_self_sqrt hn0_pos.le).symm
          have h2 : 2 * z / nStar 0 T ≤ (δ / 8) * (Real.sqrt (nStar 0 T))⁻¹ := by
            conv_lhs => rw [hsq]
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hn0_pos)]
            have hmul_lt := (div_lt_iff₀ hδ_pos).mp hsqrt0_gt
            linarith
          calc z * (1 / (pullCount (A T) 0 T ω : ℝ))
              ≤ z * (2 / nStar 0 T) := mul_le_mul_of_nonneg_left hinv hz.le
            _ = 2 * z / nStar 0 T := by ring
            _ ≤ (δ / 8) * (Real.sqrt (nStar 0 T))⁻¹ := h2
            _ ≤ (δ / 8) * seStar T := mul_le_mul_of_nonneg_left hse_ge0 (by positivity)
        have hterm1 : z * (1 / (pullCount (A T) 1 T ω : ℝ)) ≤ (δ / 8) * seStar T := by
          have hinv : 1 / (pullCount (A T) 1 T ω : ℝ) ≤ 2 / nStar 1 T := by
            rw [div_le_div_iff₀ hpull1_pos hn1_pos]; linarith
          have hsq : nStar 1 T = Real.sqrt (nStar 1 T) * Real.sqrt (nStar 1 T) :=
            (Real.mul_self_sqrt hn1_pos.le).symm
          have h2 : 2 * z / nStar 1 T ≤ (δ / 8) * (Real.sqrt (nStar 1 T))⁻¹ := by
            conv_lhs => rw [hsq]
            rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
            rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hn1_pos)]
            have hmul_lt := (div_lt_iff₀ hδ_pos).mp hsqrt1_gt
            linarith
          calc z * (1 / (pullCount (A T) 1 T ω : ℝ))
              ≤ z * (2 / nStar 1 T) := mul_le_mul_of_nonneg_left hinv hz.le
            _ = 2 * z / nStar 1 T := by ring
            _ ≤ (δ / 8) * (Real.sqrt (nStar 1 T))⁻¹ := h2
            _ ≤ (δ / 8) * seStar T := mul_le_mul_of_nonneg_left hse_ge1 (by positivity)
        have hse_hat_ge : seStar T / 2 ≤
            Real.sqrt (∑ a : Fin 2, (1 : ℝ) * (1 : ℝ) ^ 2 / (pullCount (A T) a T ω : ℝ)) := by
          have h4 : (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4, ← Real.sqrt_div (Finset.sum_nonneg fun a _ ↦
            div_nonneg (by norm_num) (hnStar_pos T hT2 a).le)]
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_two, one_mul, one_pow, one_div]
          have h0_le : (nStar 0 T)⁻¹ / 4 ≤ ((pullCount (A T) 0 T ω : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) hpull0_pos]
            linarith
          have h1_le : (nStar 1 T)⁻¹ / 4 ≤ ((pullCount (A T) 1 T ω : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) hpull1_pos]
            linarith
          linarith
        have hse_hat_ge' : seStar T / 2 ≤
            Real.sqrt (1 * 1 ^ 2 / (pullCount (A T) 0 T ω : ℝ) +
              1 * 1 ^ 2 / (pullCount (A T) 1 T ω : ℝ)) := by
          simpa only [Fin.sum_univ_two] using hse_hat_ge
        have hlit_hw :
            z * (∑ a : Fin 2, (1 : ℝ) * Real.sqrt 1 / (pullCount (A T) a T ω : ℝ)) ≤
              (δ / 2) * Real.sqrt (∑ a : Fin 2, (1 : ℝ) * (1 : ℝ) ^ 2 /
                (pullCount (A T) a T ω : ℝ)) := by
          simp only [Fin.sum_univ_two, Real.sqrt_one, mul_one] at hterm0 hterm1 ⊢
          calc z * (1 / (pullCount (A T) 0 T ω : ℝ) + 1 / (pullCount (A T) 1 T ω : ℝ))
              ≤ (δ / 4) * seStar T := by linarith
            _ = (δ / 2) * (seStar T / 2) := by ring
            _ ≤ (δ / 2) * Real.sqrt (1 * 1 ^ 2 / (pullCount (A T) 0 T ω : ℝ) +
                  1 * 1 ^ 2 / (pullCount (A T) 1 T ω : ℝ)) :=
                mul_le_mul_of_nonneg_left hse_hat_ge' (by positivity)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [litConfInterval_def] at hω
        rw [confInterval_def]
        simp only [Set.mem_Icc, Real.sqrt_one] at hω hlit_hw ⊢
        exact ⟨by linarith [hω.1, hlit_hw], by linarith [hω.2, hlit_hw]⟩
  have hm1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have hm2 : P.real ({ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 0 T ω : ℝ) / nStar 0 T - 1‖} ∪
      {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 1 T ω : ℝ) / nStar 1 T - 1‖}) ≤
      P.real {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 0 T ω : ℝ) / nStar 0 T - 1‖} +
        P.real {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 1 T ω : ℝ) / nStar 1 T - 1‖} :=
    measureReal_union_le _ _
  have hcov_lt : P.real {ω | (∑ a : Fin 2, (1 : ℝ) * μ a) ∈
      confInterval (A T) (X T) (fun _ _ _ ↦ 1) (fun _ ↦ 1) (δ / 2) T ω} < (3 / 4) * ε := by
    have h1 := (abs_lt.mp (Metric.mem_ball.mp hcovT)).2
    have h2 := hδ_lip (δ / 2) (by positivity) (by linarith)
    linarith
  have h0T' : P.real {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 0 T ω : ℝ) / nStar 0 T - 1‖} < ε / 8 :=
    h0T
  have h1T' : P.real {ω | (1 / 2 : ℝ) ≤ ‖(pullCount (A T) 1 T ω : ℝ) / nStar 1 T - 1‖} < ε / 8 :=
    h1T
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hm1, hm2, hcov_lt, h0T', h1T']

/-- Instantiation of `litConfInterval_coverage_tendsto_zero` on the concrete `2`-armed Gaussian
UCB bandit `gaussBanditMeasure twoArmMeans`. -/
theorem gaussBandit_twoArm_litConfInterval_coverage_tendsto_zero {z : ℝ} (hz : 0 < z) :
    Tendsto
      (fun T : ℕ ↦
        (gaussBanditMeasure twoArmMeans).real
          {ω | (∑ a : Fin 2, (1 : ℝ) * twoArmMeans a) ∈
            litConfInterval (gaussUCBArms (by omega : 0 < 2) T)
              (gaussUCBRewards (by omega : 0 < 2) T) (fun _ _ _ ↦ 1) (fun _ ↦ 1) z T ω})
      atTop (𝓝 0) := by
  have hK : 0 < 2 := by omega
  exact litConfInterval_coverage_tendsto_zero
    (isSubgaussianBanditEnv_gaussBandit twoArmMeans)
    (fun T _ ω ↦ isRewardTableRealization_gaussUCB hK T ω)
    (fun T _ ω ↦ isUCBAllocation_gaussUCB hK T ω)
    (by simp [twoArmMeans])
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun T t ↦ measurable_gaussUCBArms hK T t)
    (fun T t ↦ measurable_gaussUCBRewards hK T t)
    hz

end Equation453Counterexample

end

end Papers.arxiv_2408_04595
