module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.JointDoubleBPA

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint-Space Double BPA Branch Decompositions and First-Order Branch Integrability

Defines the branchwise summands (`firstBranch`, `secondBranch`, `bernoulliFirstBranch`,
`bernoulliSecondBranch`) on `(DoubleBPASpace N M, doubleBPALaw net θ x₀)`, proves their
measurability and almost-sure finite-support decompositions, establishes the split-coupling
Lyapunov bound `pairPopLyapunov_splitCoupling_le`, and proves Horvitz–Thompson integrability
and unbiasedness on first-order branches (`tsum_lintegral_firstBranch_lt_top`,
`lintegral_bernoulliFirstBranch_eq`, `integral_bernoulliFirstBranch_eq`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

private local instance instSigmaFiniteSrnSplitCouplingLawUnbiased {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SigmaFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  exact @IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance

private local instance instSFiniteSrnSplitCouplingLawUnbiased {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instSigmaFiniteSrnSplitCouplingLawUnbiased net θ x₁ x₂
  exact inferInstance

section UnbiasedJoint

variable {N M d : ℕ}

/-- First-order branch contribution `firstBranch` indexed by `(p, k)` on `DoubleBPASpace`. -/
noncomputable def firstBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (idx : FirstOrderSeedIdx M) (z : DoubleBPASpace N M) : ℝ :=
  if jumpTime z.1 idx.1 < (T : ℝ≥0∞) then
    jointFirstTermValue net i j θ f T z idx.1 idx.2
  else 0

/-- Measurable second-order branch contribution `secondBranch` on `DoubleBPASpace`. -/
noncomputable def secondBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (idx : SecondOrderSeedIdx M) (z : DoubleBPASpace N M) : ℝ :=
  let p := idx.1
  let k := idx.2.1
  let fstSide := idx.2.2.1
  let q := idx.2.2.2.1
  let ℓ := idx.2.2.2.2
  let ω₁ := jointFirstOrderPath net θ z p k
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then
    jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
  else 0

/-- Bernoulli-modulated first-order branch contribution on `DoubleBPASpace`. -/
noncomputable def bernoulliFirstBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ : ℝ)
    (idx : FirstOrderSeedIdx M) (z : DoubleBPASpace N M) : ℝ :=
  if jumpTime z.1 idx.1 < (T : ℝ≥0∞) then
    if jointFirstOrderCoin net θ C₁ T z idx.1 idx.2 then
      (1 / firstOrderBernoulliParam net θ C₁ T z.1 idx.1 idx.2) *
        jointFirstTermValue net i j θ f T z idx.1 idx.2
    else 0
  else 0

/-- Bernoulli-modulated second-order branch contribution on `DoubleBPASpace`. -/
noncomputable def bernoulliSecondBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ)
    (idx : SecondOrderSeedIdx M) (z : DoubleBPASpace N M) : ℝ :=
  let p := idx.1
  let k := idx.2.1
  let fstSide := idx.2.2.1
  let q := idx.2.2.2.1
  let ℓ := idx.2.2.2.2
  let ω₁ := jointFirstOrderPath net θ z p k
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then
    if jointFirstOrderCoin net θ C₁ T z p k ∧
        jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
      (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
        (1 / secondOrderBernoulliParam net θ C₂ T z.1 p ω₁ q ℓ fstSide) *
        jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
    else 0
  else 0

theorem firstBranch_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (idx : FirstOrderSeedIdx M) (z : DoubleBPASpace N M) :
    firstBranch net i j θ f T idx z =
      if jumpTime z.1 idx.1 < (T : ℝ≥0∞) then
        jointFirstTermValue net i j θ f T z idx.1 idx.2
      else 0 := by rfl

theorem secondBranch_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (idx : SecondOrderSeedIdx M) (z : DoubleBPASpace N M) :
    secondBranch net i j θ f T idx z =
      let p := idx.1
      let k := idx.2.1
      let fstSide := idx.2.2.1
      let q := idx.2.2.2.1
      let ℓ := idx.2.2.2.2
      let ω₁ := jointFirstOrderPath net θ z p k
      let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
      if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then
        jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
      else 0 := by rfl

theorem bernoulliFirstBranch_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ : ℝ)
    (idx : FirstOrderSeedIdx M) (z : DoubleBPASpace N M) :
    bernoulliFirstBranch net i j θ f T C₁ idx z =
      if jumpTime z.1 idx.1 < (T : ℝ≥0∞) then
        if jointFirstOrderCoin net θ C₁ T z idx.1 idx.2 then
          (1 / firstOrderBernoulliParam net θ C₁ T z.1 idx.1 idx.2) *
            jointFirstTermValue net i j θ f T z idx.1 idx.2
        else 0
      else 0 := by rfl

theorem bernoulliSecondBranch_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ)
    (idx : SecondOrderSeedIdx M) (z : DoubleBPASpace N M) :
    bernoulliSecondBranch net i j θ f T C₁ C₂ idx z =
      let p := idx.1
      let k := idx.2.1
      let fstSide := idx.2.2.1
      let q := idx.2.2.2.1
      let ℓ := idx.2.2.2.2
      let ω₁ := jointFirstOrderPath net θ z p k
      let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
      if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then
        if jointFirstOrderCoin net θ C₁ T z p k ∧
            jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
          (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
            (1 / secondOrderBernoulliParam net θ C₂ T z.1 p ω₁ q ℓ fstSide) *
            jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
        else 0
      else 0 := by rfl

private lemma measurable_firstOrderBernoulliParam (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (C₁ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun ω : MainPath N ↦ firstOrderBernoulliParam net θ C₁ T ω p k) := by
  simp_rw [firstOrderBernoulliParam_def]
  have hw : Measurable (fun ω : MainPath N ↦ firstOrderWeight net θ k (ω p).1) :=
    (measurable_of_countable (firstOrderWeight net θ k)).comp
      (measurable_fst.comp (measurable_pi_apply p))
  exact measurable_const.min (((measurable_jumpIntervalLen T p).div_const C₁).mul hw)

private lemma measurable_secondOrderBernoulliParam (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (C₂ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) (fstSide : Bool)
    (q : ℕ) (ℓ : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦
      secondOrderBernoulliParam net θ C₂ T z.1 p
        (jointFirstOrderPath net θ z p k) q ℓ fstSide) := by
  let ω₁ : DoubleBPASpace N M → CoupledPath N := fun z ↦ jointFirstOrderPath net θ z p k
  let rem : DoubleBPASpace N M → ℝ≥0∞ :=
    fun z ↦ (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  have hm₁ : Measurable ω₁ := measurable_jointFirstOrderPath net θ p k
  have hm_rem : Measurable rem := measurable_coe_nnreal_ennreal.comp
    (measurable_real_toNNReal.comp (measurable_const.sub
      ((measurable_jumpTime p).ennreal_toReal.comp measurable_fst)))
  have hm_len1 : Measurable (fun z : DoubleBPASpace N M ↦ jumpIntervalLen z.1 T p) :=
    (measurable_jumpIntervalLen (T : ℝ≥0∞) p).comp measurable_fst
  have hm_len2 : Measurable (fun z : DoubleBPASpace N M ↦ jumpIntervalLen (ω₁ z) (rem z) q) := by
    simp_rw [jumpIntervalLen_def]
    exact ((((measurable_jumpTime (q + 1)).comp hm₁).min hm_rem).sub
      (((measurable_jumpTime q).comp hm₁).min hm_rem)).ennreal_toReal
  have hm_w : Measurable (fun z : DoubleBPASpace N M ↦ ∑ j' : Fin d,
      |partialDeriv j' (net.propensity ℓ (if fstSide then (ω₁ z q).1.1 else (ω₁ z q).1.2))
        θ|) :=
    (measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦
      ∑ j' : Fin d, |partialDeriv j' (net.propensity ℓ (if fstSide then s.1 else s.2)) θ|).comp
      (measurable_fst.comp ((measurable_pi_apply q).comp hm₁))
  simp_rw [secondOrderBernoulliParam_def]
  exact measurable_const.min (((hm_len1.mul hm_len2).div_const C₂).mul hm_w)

lemma measurable_firstBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (idx : FirstOrderSeedIdx M) :
    Measurable (firstBranch net i j θ f T idx) :=
  measurable_jointFirstTermValue_ite net i j θ f T idx.1 idx.2

lemma measurable_secondBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (idx : SecondOrderSeedIdx M) :
    Measurable (secondBranch net i j θ f T idx) :=
  measurable_jointSecondTermBranchValue_ite net i j θ f T
    idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2

lemma measurable_bernoulliFirstBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ : ℝ)
    (idx : FirstOrderSeedIdx M) :
    Measurable (bernoulliFirstBranch net i j θ f T C₁ idx) := by
  have hmγ : Measurable (fun z : DoubleBPASpace N M ↦
      firstOrderBernoulliParam net θ C₁ T z.1 idx.1 idx.2) :=
    (measurable_firstOrderBernoulliParam net θ C₁ T idx.1 idx.2).comp measurable_fst
  have hmcoin : Measurable (fun z : DoubleBPASpace N M ↦
      jointFirstOrderCoin net θ C₁ T z idx.1 idx.2) := by
    simp_rw [jointFirstOrderCoin_def]
    exact measurable_bernoulliRealize_uncurry.comp (hmγ.prodMk
      ((measurable_pi_apply idx).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hmfac : Measurable (fun z : DoubleBPASpace N M ↦
      if jointFirstOrderCoin net θ C₁ T z idx.1 idx.2 then
        1 / firstOrderBernoulliParam net θ C₁ T z.1 idx.1 idx.2 else 0) :=
    Measurable.ite (measurableSet_eq_fun hmcoin measurable_const)
      (measurable_const.div hmγ) measurable_const
  have heq : bernoulliFirstBranch net i j θ f T C₁ idx =
      fun z ↦ (if jointFirstOrderCoin net θ C₁ T z idx.1 idx.2 then
        1 / firstOrderBernoulliParam net θ C₁ T z.1 idx.1 idx.2 else 0) *
          firstBranch net i j θ f T idx z := by
    ext z; dsimp only [bernoulliFirstBranch, firstBranch]
    by_cases hp : jumpTime z.1 idx.1 < (T : ℝ≥0∞)
    · by_cases hc : jointFirstOrderCoin net θ C₁ T z idx.1 idx.2 <;> simp [hp, hc]
    · simp [hp]
  rw [heq]; exact hmfac.mul (measurable_firstBranch net i j θ f T idx)

lemma measurable_bernoulliSecondBranch (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ)
    (idx : SecondOrderSeedIdx M) :
    Measurable (bernoulliSecondBranch net i j θ f T C₁ C₂ idx) := by
  let p := idx.1
  let k := idx.2.1
  let fstSide := idx.2.2.1
  let q := idx.2.2.2.1
  let ℓ := idx.2.2.2.2
  have hmγ₁ : Measurable (fun z : DoubleBPASpace N M ↦
      firstOrderBernoulliParam net θ C₁ T z.1 p k) :=
    (measurable_firstOrderBernoulliParam net θ C₁ T p k).comp measurable_fst
  have hmcoin₁ : Measurable (fun z : DoubleBPASpace N M ↦
      jointFirstOrderCoin net θ C₁ T z p k) := by
    simp_rw [jointFirstOrderCoin_def]
    exact measurable_bernoulliRealize_uncurry.comp (hmγ₁.prodMk
      ((measurable_pi_apply (p, k)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hmγ₂ : Measurable (fun z : DoubleBPASpace N M ↦
      secondOrderBernoulliParam net θ C₂ T z.1 p
        (jointFirstOrderPath net θ z p k) q ℓ fstSide) :=
    measurable_secondOrderBernoulliParam net θ C₂ T p k fstSide q ℓ
  have hmcoin₂ : Measurable (fun z : DoubleBPASpace N M ↦
      jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ) := by
    simp_rw [jointSecondOrderCoin_def]
    exact measurable_bernoulliRealize_uncurry.comp (hmγ₂.prodMk
      ((measurable_pi_apply idx).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hset : MeasurableSet {z : DoubleBPASpace N M |
      jointFirstOrderCoin net θ C₁ T z p k = true ∧
        jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ = true} :=
    (measurableSet_eq_fun hmcoin₁ measurable_const).inter
      (measurableSet_eq_fun hmcoin₂ measurable_const)
  have hmfac : Measurable (fun z : DoubleBPASpace N M ↦
      if jointFirstOrderCoin net θ C₁ T z p k ∧
          jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
        (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
          (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
            (jointFirstOrderPath net θ z p k) q ℓ fstSide) else 0) :=
    Measurable.ite hset ((measurable_const.div hmγ₁).mul (measurable_const.div hmγ₂))
      measurable_const
  have heq : bernoulliSecondBranch net i j θ f T C₁ C₂ idx =
      fun z ↦ (if jointFirstOrderCoin net θ C₁ T z p k ∧
          jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
        (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
          (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
            (jointFirstOrderPath net θ z p k) q ℓ fstSide) else 0) *
          secondBranch net i j θ f T idx z := by
    ext z; dsimp only [bernoulliSecondBranch, secondBranch]
    by_cases hcond : jumpTime z.1 p < (T : ℝ≥0∞) ∧
        jumpTime (jointFirstOrderPath net θ z p k) q <
          (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
    · by_cases hc : jointFirstOrderCoin net θ C₁ T z p k ∧
          jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ <;>
        simp [p, k, fstSide, q, ℓ, hcond, hc]
    · simp [p, k, fstSide, q, ℓ, hcond]
  rw [heq]; exact hmfac.mul (measurable_secondBranch net i j θ f T idx)

lemma ae_finite_firstBranch_support (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {F : FirstOrderSeedIdx M → DoubleBPASpace N M → ℝ}
    (hsupp : ∀ idx z, ¬ jumpTime z.1 idx.1 < (T : ℝ≥0∞) → F idx z = 0) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀, Set.Finite {idx | F idx z ≠ 0} := by
  filter_upwards [ae_jumpCountAt_main net hdyn hθ x₀] with z hmain
  obtain ⟨Kp, hKp⟩ := exists_range_jumpTime_lt (hmain T)
  refine (Finset.finite_toSet ((Finset.range (Kp + 1)) ×ˢ Finset.univ)).subset ?_
  intro idx hne
  refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
  by_contra hnot
  exact hne (hsupp idx z (hKp idx.1 hnot))

private lemma ae_exists_branchCutoff (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀,
      ∃ Kp Qmax : ℕ,
        (∀ p ∉ Finset.range (Kp + 1), ¬ jumpTime z.1 p < (T : ℝ≥0∞)) ∧
        (∀ p ∈ Finset.range (Kp + 1), ∀ k : Fin M, ∀ q ∉ Finset.range (Qmax + 1),
          ¬ jumpTime (jointFirstOrderPath net θ z p k) q <
            (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)) := by
  filter_upwards [ae_jumpCountAt_main net hdyn hθ x₀,
    ae_jumpCountAt_firstOrder net hdyn hθ x₀] with z hmain hfo
  obtain ⟨Kp, hKp⟩ := exists_range_jumpTime_lt (hmain T)
  have hKq : ∀ p k, ∃ Kq : ℕ, ∀ q ∉ Finset.range (Kq + 1),
      ¬ jumpTime (jointFirstOrderPath net θ z p k) q <
        (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) := fun p k ↦
    exists_range_jumpTime_lt (hfo p k ((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal)
  choose Kq hKq_spec using hKq
  let Pset := Finset.range (Kp + 1) ×ˢ (Finset.univ : Finset (Fin M))
  let Qmax : ℕ := Pset.sup fun pk ↦ Kq pk.1 pk.2
  refine ⟨Kp, Qmax, hKp, fun p hp k q hq ↦ ?_⟩
  apply hKq_spec p k q
  have hpk_mem : (p, k) ∈ Pset := Finset.mem_product.mpr ⟨hp, Finset.mem_univ k⟩
  have hle : Kq p k ≤ Qmax := Finset.le_sup (f := fun pk ↦ Kq pk.1 pk.2) hpk_mem
  simp only [Finset.mem_range, not_lt] at hq ⊢; exact le_trans (Nat.succ_le_succ hle) hq

lemma ae_finite_secondBranch_support (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {F : SecondOrderSeedIdx M → DoubleBPASpace N M → ℝ}
    (hsupp : ∀ idx z, ¬ (jumpTime z.1 idx.1 < (T : ℝ≥0∞) ∧
      jumpTime (jointFirstOrderPath net θ z idx.1 idx.2.1) idx.2.2.2.1 <
        (((T : ℝ) - (jumpTime z.1 idx.1).toReal).toNNReal : ℝ≥0∞)) → F idx z = 0) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀, Set.Finite {idx | F idx z ≠ 0} := by
  filter_upwards [ae_exists_branchCutoff net hdyn hθ x₀ T] with z ⟨Kp, Qmax, hKp, hQ⟩
  refine (Finset.finite_toSet (Finset.range (Kp + 1) ×ˢ (Finset.univ : Finset (Fin M)) ×ˢ
    (Finset.univ : Finset Bool) ×ˢ Finset.range (Qmax + 1) ×ˢ
    (Finset.univ : Finset (Fin M)))).subset ?_
  intro idx hne
  have hcond : jumpTime z.1 idx.1 < (T : ℝ≥0∞) ∧
      jumpTime (jointFirstOrderPath net θ z idx.1 idx.2.1) idx.2.2.2.1 <
        (((T : ℝ) - (jumpTime z.1 idx.1).toReal).toNNReal : ℝ≥0∞) := by
    by_contra hnot; exact hne (hsupp idx z hnot)
  have hp_mem : idx.1 ∈ Finset.range (Kp + 1) := by
    by_contra hnot; exact hKp idx.1 hnot hcond.1
  have hq_mem : idx.2.2.2.1 ∈ Finset.range (Qmax + 1) := by
    by_contra hnot; exact hQ idx.1 hp_mem idx.2.1 idx.2.2.2.1 hnot hcond.2
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hp_mem,
    Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨hq_mem, Finset.mem_univ _⟩⟩⟩⟩)

lemma ae_doubleBPAEstimator_eq_branchSums (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (i j : Fin d) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀,
      doubleBPAEstimator net i j θ f T z =
        (∑' idx : FirstOrderSeedIdx M, firstBranch net i j θ f T idx z) +
          (∑' idx : SecondOrderSeedIdx M, secondBranch net i j θ f T idx z) +
          (∑' idx : SecondOrderSeedIdx M, secondBranch net j i θ f T idx z) := by
  filter_upwards [ae_exists_branchCutoff net hdyn hθ x₀ T] with z ⟨Kp, Qmax, hKp, hQ⟩
  let Rp := Finset.range (Kp + 1)
  let Rq := Finset.range (Qmax + 1)
  rw [doubleBPAEstimator_def,
    tsum_eq_sum (s := Rp) (fun p hp ↦ by simp [hKp p hp]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)))
      (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hidx
        simp [firstBranch, hKp idx.1 hidx]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
      Rq ×ˢ (Finset.univ : Finset (Fin M))) (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and] at hidx
        by_cases hp : idx.1 ∈ Rp
        · have hq : idx.2.2.2.1 ∉ Rq := fun hq ↦ hidx ⟨hp, hq⟩
          simp [secondBranch, hQ idx.1 hp idx.2.1 idx.2.2.2.1 hq]
        · simp [secondBranch, hKp idx.1 hp]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
      Rq ×ˢ (Finset.univ : Finset (Fin M))) (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and] at hidx
        by_cases hp : idx.1 ∈ Rp
        · have hq : idx.2.2.2.1 ∉ Rq := fun hq ↦ hidx ⟨hp, hq⟩
          simp [secondBranch, hQ idx.1 hp idx.2.1 idx.2.2.2.1 hq]
        · simp [secondBranch, hKp idx.1 hp])]
  simp_rw [Finset.sum_product]
  have hp_eq (p : ℕ) (hp : p ∈ Rp) :
      (if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∑ k : Fin M, (jointFirstTermValue net i j θ f T z p k +
          ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
              (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
            ∑ fstSide : Bool, ∑ ℓ : Fin M,
              (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
          else 0) else 0) =
      (∑ k : Fin M, firstBranch net i j θ f T (p, k) z) +
        (∑ k : Fin M, ∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
          secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z) +
        (∑ k : Fin M, ∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
          secondBranch net j i θ f T (p, k, fstSide, q, ℓ) z) := by
    by_cases hpt : jumpTime z.1 p < (T : ℝ≥0∞)
    · simp only [hpt, ↓reduceIte, firstBranch, secondBranch, true_and]
      have hq_eq (k : Fin M) :
          (∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
              (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
            ∑ fstSide : Bool, ∑ ℓ : Fin M,
              (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
          else 0) =
          (∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
            if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ else 0) +
          (∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
            if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ else 0) := by
        rw [tsum_eq_sum (s := Rq) (fun q hq ↦ by simp [hQ p hp k q hq])]
        have hq_split (q : ℕ) :
            (if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              ∑ fstSide : Bool, ∑ ℓ : Fin M,
                (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                  jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
            else 0) =
            (∑ fstSide : Bool, ∑ ℓ : Fin M,
              if jumpTime (jointFirstOrderPath net θ z p k) q <
                  (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ else 0) +
            (∑ fstSide : Bool, ∑ ℓ : Fin M,
              if jumpTime (jointFirstOrderPath net θ z p k) q <
                  (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ else 0) := by
          by_cases hqt : jumpTime (jointFirstOrderPath net θ z p k) q <
              (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
          · simp [hqt, Finset.sum_add_distrib]
          · simp [hqt]
        rw [Finset.sum_congr rfl fun q _ ↦ hq_split q, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Rq) (t := (Finset.univ : Finset Bool))]
        rw [Finset.sum_comm (s := Rq) (t := (Finset.univ : Finset Bool))]
      simp_rw [hq_eq, Finset.sum_add_distrib]; ring
    · simp [hpt, firstBranch, secondBranch]
  rw [Finset.sum_congr rfl hp_eq]
  simp_rw [Finset.sum_add_distrib]

lemma ae_bernoulliDoubleBPAEstimator_eq_branchSums (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (i j : Fin d) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ) (T : ℝ≥0)
    (C₁ C₂ : ℝ) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀,
      bernoulliDoubleBPAEstimator net i j θ f T C₁ C₂ z =
        (∑' idx : FirstOrderSeedIdx M, bernoulliFirstBranch net i j θ f T C₁ idx z) +
          (∑' idx : SecondOrderSeedIdx M, bernoulliSecondBranch net i j θ f T C₁ C₂ idx z) +
          (∑' idx : SecondOrderSeedIdx M, bernoulliSecondBranch net j i θ f T C₁ C₂ idx z) := by
  filter_upwards [ae_exists_branchCutoff net hdyn hθ x₀ T] with z ⟨Kp, Qmax, hKp, hQ⟩
  let Rp := Finset.range (Kp + 1)
  let Rq := Finset.range (Qmax + 1)
  rw [bernoulliDoubleBPAEstimator_def,
    tsum_eq_sum (s := Rp) (fun p hp ↦ by simp [hKp p hp]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)))
      (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hidx
        simp [bernoulliFirstBranch, hKp idx.1 hidx]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
      Rq ×ˢ (Finset.univ : Finset (Fin M))) (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and] at hidx
        by_cases hp : idx.1 ∈ Rp
        · have hq : idx.2.2.2.1 ∉ Rq := fun hq ↦ hidx ⟨hp, hq⟩
          simp [bernoulliSecondBranch, hQ idx.1 hp idx.2.1 idx.2.2.2.1 hq]
        · simp [bernoulliSecondBranch, hKp idx.1 hp]),
    tsum_eq_sum (s := Rp ×ˢ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool) ×ˢ
      Rq ×ˢ (Finset.univ : Finset (Fin M))) (fun idx hidx ↦ by
        simp only [Finset.mem_product, Finset.mem_univ, and_true, true_and] at hidx
        by_cases hp : idx.1 ∈ Rp
        · have hq : idx.2.2.2.1 ∉ Rq := fun hq ↦ hidx ⟨hp, hq⟩
          simp [bernoulliSecondBranch, hQ idx.1 hp idx.2.1 idx.2.2.2.1 hq]
        · simp [bernoulliSecondBranch, hKp idx.1 hp])]
  simp_rw [Finset.sum_product]
  have hp_eq (p : ℕ) (hp : p ∈ Rp) :
      (if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∑ k : Fin M,
          if jointFirstOrderCoin net θ C₁ T z p k then
            (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
              (jointFirstTermValue net i j θ f T z p k +
                ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
                    (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                  ∑ fstSide : Bool, ∑ ℓ : Fin M,
                    if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                      (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                        (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                        (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                          jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
                    else 0
                else 0)
          else 0
      else 0) =
      (∑ k : Fin M, bernoulliFirstBranch net i j θ f T C₁ (p, k) z) +
        (∑ k : Fin M, ∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
          bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z) +
        (∑ k : Fin M, ∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
          bernoulliSecondBranch net j i θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z) := by
    by_cases hpt : jumpTime z.1 p < (T : ℝ≥0∞)
    · simp only [hpt, ↓reduceIte, bernoulliFirstBranch, bernoulliSecondBranch, true_and]
      have hk_eq (k : Fin M) :
          (if jointFirstOrderCoin net θ C₁ T z p k then
            (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
              (jointFirstTermValue net i j θ f T z p k +
                ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
                    (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                  ∑ fstSide : Bool, ∑ ℓ : Fin M,
                    if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                      (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                        (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                        (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                          jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
                    else 0
                else 0)
          else 0) =
          (if jointFirstOrderCoin net θ C₁ T z p k then
            (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
              jointFirstTermValue net i j θ f T z p k else 0) +
          (∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
            if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              if jointFirstOrderCoin net θ C₁ T z p k ∧
                  jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
                  (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                    (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                  jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
              else 0
            else 0) +
          (∑ fstSide : Bool, ∑ q ∈ Rq, ∑ ℓ : Fin M,
            if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              if jointFirstOrderCoin net θ C₁ T z p k ∧
                  jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
                  (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                    (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                  jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ
              else 0
            else 0) := by
        rw [tsum_eq_sum (s := Rq) (fun q hq ↦ by simp [hQ p hp k q hq])]
        by_cases hc1 : jointFirstOrderCoin net θ C₁ T z p k
        · simp only [hc1, ↓reduceIte, true_and]
          have hq_split (q : ℕ) :
              (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
                (if jumpTime (jointFirstOrderPath net θ z p k) q <
                    (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                  ∑ fstSide : Bool, ∑ ℓ : Fin M,
                    if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                      (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                        (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                        (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                          jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
                    else 0
                else 0) =
                (∑ fstSide : Bool, ∑ ℓ : Fin M,
                  if jumpTime (jointFirstOrderPath net θ z p k) q <
                      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                    if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                      (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
                        (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                          (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                        jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
                    else 0
                  else 0) +
                (∑ fstSide : Bool, ∑ ℓ : Fin M,
                  if jumpTime (jointFirstOrderPath net θ z p k) q <
                      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
                    if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then
                      (1 / firstOrderBernoulliParam net θ C₁ T z.1 p k) *
                        (1 / secondOrderBernoulliParam net θ C₂ T z.1 p
                          (jointFirstOrderPath net θ z p k) q ℓ fstSide) *
                        jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ
                    else 0
                  else 0) := by
            by_cases hqt : jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
            · simp only [hqt, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun fstSide _ ↦
                Finset.sum_congr rfl fun ℓ _ ↦ ?_
              by_cases hc2 : jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ <;>
                simp [hc2, mul_add, mul_assoc]
            · simp [hqt]
          rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun q _ ↦ hq_split q,
            Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Rq) (t := (Finset.univ : Finset Bool))]
          rw [Finset.sum_comm (s := Rq) (t := (Finset.univ : Finset Bool))]
          ring
        · simp [hc1]
      rw [Finset.sum_congr rfl fun k _ ↦ hk_eq k]
      simp_rw [Finset.sum_add_distrib]
    · simp [hpt, bernoulliFirstBranch, bernoulliSecondBranch]
  rw [Finset.sum_congr rfl hp_eq]
  simp_rw [Finset.sum_add_distrib]

/-- Projection of `DoubleBPASpace` onto the main path and first-order coordinates `(p, k)`. -/
def proj1Map {N M : ℕ} (p : ℕ) (k : Fin M) (z : DoubleBPASpace N M) :
    MainPath N × unitInterval × unitInterval :=
  (z.1, z.2.1 (p, k), z.2.2.1 (p, k))

theorem proj1Map_def {N M : ℕ} (p : ℕ) (k : Fin M) (z : DoubleBPASpace N M) :
    proj1Map (N := N) (M := M) p k z = (z.1, z.2.1 (p, k), z.2.2.1 (p, k)) := by rfl

/-- Zero-padded section embedding `(p, k)` first-order coordinates into `DoubleBPASpace`. -/
def sect1Map {N M : ℕ} (p : ℕ) (k : Fin M)
    (q : MainPath N × unitInterval × unitInterval) : DoubleBPASpace N M :=
  (q.1, Function.update (fun _ ↦ (0 : unitInterval)) (p, k) q.2.1,
    Function.update (fun _ ↦ (0 : unitInterval)) (p, k) q.2.2,
    fun _ ↦ (0 : unitInterval), fun _ ↦ (0 : unitInterval))

theorem sect1Map_def {N M : ℕ} (p : ℕ) (k : Fin M)
    (q : MainPath N × unitInterval × unitInterval) :
    sect1Map (N := N) (M := M) p k q =
      (q.1, Function.update (fun _ ↦ (0 : unitInterval)) (p, k) q.2.1,
        Function.update (fun _ ↦ (0 : unitInterval)) (p, k) q.2.2,
        fun _ ↦ (0 : unitInterval), fun _ ↦ (0 : unitInterval)) := by rfl

lemma measurable_sect1Map {N M : ℕ} (p : ℕ) (k : Fin M) :
    Measurable (sect1Map (N := N) (M := M) p k) := by
  refine measurable_fst.prodMk ?_
  refine (measurable_pi_iff.mpr fun idx ↦ ?_).prodMk ?_
  · simp only [Function.update_apply]; split_ifs <;> fun_prop
  refine (measurable_pi_iff.mpr fun idx ↦ ?_).prodMk ?_
  · simp only [Function.update_apply]; split_ifs <;> fun_prop
  exact measurable_const.prodMk measurable_const

/-- Projection of `DoubleBPASpace` onto `(p, k, fstSide, q, ℓ)` auxiliary coordinates. -/
def proj2Map {N M : ℕ} (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (z : DoubleBPASpace N M) :
    MainPath N × unitInterval × unitInterval × unitInterval × unitInterval :=
  (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
    z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ))

theorem proj2Map_def {N M : ℕ} (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (z : DoubleBPASpace N M) :
    proj2Map (N := N) (M := M) p k fstSide q ℓ z =
      (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
        z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ)) := by rfl

/-- Zero-padded section embedding `(p, k, fstSide, q, ℓ)` coordinates into `DoubleBPASpace`. -/
def sect2Map {N M : ℕ} (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (r : MainPath N × unitInterval × unitInterval × unitInterval × unitInterval) :
    DoubleBPASpace N M :=
  (r.1,
    Function.update (fun _ ↦ (0 : unitInterval)) (p, k) r.2.1,
    Function.update (fun _ ↦ (0 : unitInterval)) (p, k) r.2.2.1,
    Function.update (fun _ ↦ (0 : unitInterval)) (p, k, fstSide, q, ℓ) r.2.2.2.1,
    Function.update (fun _ ↦ (0 : unitInterval)) (p, k, fstSide, q, ℓ) r.2.2.2.2)

theorem sect2Map_def {N M : ℕ} (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (r : MainPath N × unitInterval × unitInterval × unitInterval × unitInterval) :
    sect2Map (N := N) (M := M) p k fstSide q ℓ r =
      (r.1,
        Function.update (fun _ ↦ (0 : unitInterval)) (p, k) r.2.1,
        Function.update (fun _ ↦ (0 : unitInterval)) (p, k) r.2.2.1,
        Function.update (fun _ ↦ (0 : unitInterval)) (p, k, fstSide, q, ℓ) r.2.2.2.1,
        Function.update (fun _ ↦ (0 : unitInterval)) (p, k, fstSide, q, ℓ) r.2.2.2.2) := by rfl

lemma measurable_sect2Map {N M : ℕ} (p : ℕ) (k : Fin M) (fstSide : Bool)
    (q : ℕ) (ℓ : Fin M) :
    Measurable (sect2Map (N := N) (M := M) p k fstSide q ℓ) := by
  refine measurable_fst.prodMk ?_
  refine (measurable_pi_iff.mpr fun idx ↦ ?_).prodMk ?_
  · simp only [Function.update_apply]; split_ifs <;> fun_prop
  refine (measurable_pi_iff.mpr fun idx ↦ ?_).prodMk ?_
  · simp only [Function.update_apply]; split_ifs <;> fun_prop
  refine (measurable_pi_iff.mpr fun idx ↦ ?_).prodMk ?_
  · simp only [Function.update_apply]; split_ifs <;> fun_prop
  · refine measurable_pi_iff.mpr fun idx ↦ ?_
    simp only [Function.update_apply]; split_ifs <;> fun_prop

lemma firstBranch_comp_proj1 (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M)
    (z : DoubleBPASpace N M) :
    firstBranch net i j θ f T (p, k) (sect1Map p k (proj1Map p k z)) =
      firstBranch net i j θ f T (p, k) z := by
  simp [firstBranch, jointFirstTermValue_def net, jointFirstOrderPath_def net, sect1Map, proj1Map]

lemma bernoulliFirstBranch_comp_proj1 (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ : ℝ) (p : ℕ) (k : Fin M)
    (z : DoubleBPASpace N M) :
    bernoulliFirstBranch net i j θ f T C₁ (p, k) (sect1Map p k (proj1Map p k z)) =
      bernoulliFirstBranch net i j θ f T C₁ (p, k) z := by
  simp [bernoulliFirstBranch, jointFirstOrderCoin_def net, jointFirstTermValue_def net,
    jointFirstOrderPath_def net, sect1Map, proj1Map]

lemma secondBranch_comp_proj2 (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M)
    (fstSide : Bool) (q : ℕ) (ℓ : Fin M) (z : DoubleBPASpace N M) :
    secondBranch net i j θ f T (p, k, fstSide, q, ℓ)
        (sect2Map p k fstSide q ℓ (proj2Map p k fstSide q ℓ z)) =
      secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z := by
  simp [secondBranch, jointSecondTermBranchValue_def net, jointSecondOrderPath_def net,
    jointFirstOrderPath_def net, sect2Map, proj2Map]

lemma bernoulliSecondBranch_comp_proj2 (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ) (p : ℕ) (k : Fin M)
    (fstSide : Bool) (q : ℕ) (ℓ : Fin M) (z : DoubleBPASpace N M) :
    bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ)
        (sect2Map p k fstSide q ℓ (proj2Map p k fstSide q ℓ z)) =
      bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z := by
  simp [bernoulliSecondBranch, jointFirstOrderCoin_def net, jointSecondOrderCoin_def net,
    jointSecondTermBranchValue_def net, jointSecondOrderPath_def net, jointFirstOrderPath_def net,
    sect2Map, proj2Map]

lemma pairPopLyapunov_splitCoupling_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (T : ℝ≥0) (m : ℕ) :
    ∃ cT ≥ (0 : ℝ), ∀ (x₁ x₂ : Fin N → ℕ) {L : ℝ≥0}, (L : ℝ) ≤ (T : ℝ) →
      Integrable (fun ω₁ ↦ ∫ u in (0 : ℝ)..(L : ℝ),
        pairPopLyapunov m (jumpProcess ω₁ u.toNNReal)) (net.srnSplitCouplingLaw θ x₁ x₂) ∧
      ∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), pairPopLyapunov m (jumpProcess ω₁ u.toNNReal))
          ∂net.srnSplitCouplingLaw θ x₁ x₂ ≤
        (T : ℝ) * Real.exp (cT * (T : ℝ)) * pairPopLyapunov m (x₁, x₂) := by
  obtain ⟨cT, hcT, hmom_T⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn m
  refine ⟨cT, hcT, fun x₁ x₂ L hLT ↦ ?_⟩
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) (L : ℝ), ∀ (y : Fin N → ℕ),
      |popLyapunov m y| ≤ 1 * popLyapunov m y := fun _ _ y ↦ by
    rw [one_mul, abs_of_nonneg (popLyapunov_nonneg m y)]
  have hside₁ := srnSplitCoupling_trajectory_fubini_fst net hdyn hθ x₁ x₂ (L := L)
    (G := fun _ y ↦ popLyapunov m y) (fun _ ↦ measurable_const) zero_le_one hbd
  have hside₂ := srnSplitCoupling_trajectory_fubini_snd net hdyn hθ x₁ x₂ (L := L)
    (G := fun _ y ↦ popLyapunov m y) (fun _ ↦ measurable_const) zero_le_one hbd
  have hinner_eq : ∀ᵐ ω₁ ∂net.srnSplitCouplingLaw θ x₁ x₂,
      (∫ u in (0 : ℝ)..(L : ℝ), popLyapunov m (jumpProcess ω₁ u.toNNReal).1) +
      (∫ u in (0 : ℝ)..(L : ℝ), popLyapunov m (jumpProcess ω₁ u.toNNReal).2) =
      ∫ u in (0 : ℝ)..(L : ℝ), pairPopLyapunov m (jumpProcess ω₁ u.toNNReal) := by
    filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ x₁ x₂] with ω₁ hfin₁
    have hi1 := intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top
      (S := (Fin N → ℕ) × (Fin N → ℕ)) (hfin₁ L) (H := fun p _ ↦ popLyapunov m p.1)
      fun _ ↦ intervalIntegrable_const
    have hi2 := intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top
      (S := (Fin N → ℕ) × (Fin N → ℕ)) (hfin₁ L) (H := fun p _ ↦ popLyapunov m p.2)
      fun _ ↦ intervalIntegrable_const
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ ↦ (pairPopLyapunov_apply m _).symm
  refine ⟨(hside₁.1.add hside₂.1).congr hinner_eq, ?_⟩
  have hsub_bd (x : Fin N → ℕ) :
      ∫ ω', (∫ u in (0 : ℝ)..(L : ℝ), popLyapunov m (jumpProcess ω' u.toNNReal))
          ∂net.srnLaw θ x ≤
        (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov m x := by
    have hfub := ReactionNetwork.trajectory_integral_fubini_of_lyapunov (t := L)
      (G := fun _ y ↦ popLyapunov m y)
      (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ m · x)
      (hmom_T θ hθ · x) hcT (fun _ ↦ measurable_const) zero_le_one hbd
    rw [← hfub.2.2]
    calc ∫ u in (0 : ℝ)..(L : ℝ), ∫ ω', popLyapunov m (jumpProcess ω' u.toNNReal)
          ∂net.srnLaw θ x
        ≤ ∫ _u in (0 : ℝ)..(L : ℝ), Real.exp (cT * (T : ℝ)) * popLyapunov m x :=
          intervalIntegral.integral_mono_on L.coe_nonneg hfub.1 intervalIntegrable_const
            fun u hu ↦ by
              have hexp : Real.exp (cT * (u.toNNReal : ℝ)) ≤ Real.exp (cT * (T : ℝ)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2.trans hLT) hcT)
              exact (hmom_T θ hθ u.toNNReal x).trans
                (mul_le_mul_of_nonneg_right hexp (popLyapunov_nonneg _ _))
      _ = (L : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov m x := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov m x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLT (Real.exp_pos _).le)
            (popLyapunov_nonneg _ _)
  rw [← integral_congr_ae hinner_eq, integral_add hside₁.1 hside₂.1, hside₁.2, hside₂.2]
  calc _ ≤ (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov m x₁ +
        (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov m x₂ := add_le_add (hsub_bd x₁) (hsub_bd x₂)
    _ = (T : ℝ) * Real.exp (cT * (T : ℝ)) * pairPopLyapunov m (x₁, x₂) := by
        rw [pairPopLyapunov_apply]; ring

lemma lintegral_bernoulliFirstBranch_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ)
    (T : ℝ≥0) {C₁ : ℝ} (hC₁ : 0 < C₁) (p : ℕ) (k : Fin M) :
    ∫⁻ z, ‖bernoulliFirstBranch net i j θ f T C₁ (p, k) z‖ₑ ∂doubleBPALaw net θ x₀ =
      ∫⁻ z, ‖firstBranch net i j θ f T (p, k) z‖ₑ ∂doubleBPALaw net θ x₀ := by
  let bf := fun q ↦ bernoulliFirstBranch net i j θ f T C₁ (p, k) (sect1Map p k q)
  let ff := fun q ↦ firstBranch net i j θ f T (p, k) (sect1Map p k q)
  have hm_bf : Measurable bf :=
    (measurable_bernoulliFirstBranch net i j θ f T C₁ (p, k)).comp (measurable_sect1Map p k)
  have hm_ff : Measurable ff :=
    (measurable_firstBranch net i j θ f T (p, k)).comp (measurable_sect1Map p k)
  have hmp := measurePreserving_proj1 net θ x₀ p k
  have h1 : (∫⁻ z, ‖bernoulliFirstBranch net i j θ f T C₁ (p, k) z‖ₑ ∂doubleBPALaw net θ x₀) =
      ∫⁻ q, ‖bf q‖ₑ ∂((net.srnLaw θ x₀).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
    have hcomp : (fun z ↦ ‖bernoulliFirstBranch net i j θ f T C₁ (p, k) z‖ₑ) =
        fun z ↦ ‖bf (z.1, z.2.1 (p, k), z.2.2.1 (p, k))‖ₑ := by
      ext z; dsimp [bf]
      exact congrArg (‖·‖ₑ) (bernoulliFirstBranch_comp_proj1 net i j θ f T C₁ p k z).symm
    rw [hcomp, ← lintegral_map hm_bf.eNorm hmp.measurable, hmp.map_eq]
  have h2 : (∫⁻ z, ‖firstBranch net i j θ f T (p, k) z‖ₑ ∂doubleBPALaw net θ x₀) =
      ∫⁻ q, ‖ff q‖ₑ ∂((net.srnLaw θ x₀).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
    have hcomp : (fun z ↦ ‖firstBranch net i j θ f T (p, k) z‖ₑ) =
        fun z ↦ ‖ff (z.1, z.2.1 (p, k), z.2.2.1 (p, k))‖ₑ := by
      ext z; dsimp [ff]
      exact congrArg (‖·‖ₑ) (firstBranch_comp_proj1 net i j θ f T p k z).symm
    rw [hcomp, ← lintegral_map hm_ff.eNorm hmp.measurable, hmp.map_eq]
  rw [h1, h2, lintegral_prod _ hm_bf.aestronglyMeasurable.eNorm,
    lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖bf (ω, y)‖ₑ)
      (hm_bf.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id)),
    lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖ff (ω, y)‖ₑ)
      (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id))]
  refine lintegral_congr fun u₁ ↦ ?_
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · let γ₁ := firstOrderBernoulliParam net θ C₁ T ω p k
    have hγ0 : 0 ≤ γ₁ := firstOrderBernoulliParam_nonneg net θ hC₁.le T ω p k
    have hγ1 : γ₁ ≤ 1 := firstOrderBernoulliParam_le_one net θ C₁ T ω p k
    let v := jointFirstTermValue net i j θ f T (sect1Map p k (ω, u₁, 0)) p k
    have hff_eq (b₁ : unitInterval) : ff (ω, u₁, b₁) = v := by
      simp [ff, firstBranch, v, jointFirstTermValue_def, jointFirstOrderPath_def, sect1Map, hp]
    have hbf_eq (b₁ : unitInterval) : ‖bf (ω, u₁, b₁)‖ₑ =
        if bernoulliRealize γ₁ b₁ then ‖v‖ₑ / ENNReal.ofReal γ₁ else 0 := by
      have hv_eq : jointFirstTermValue net i j θ f T (sect1Map p k (ω, u₁, b₁)) p k = v := by
        simp [v, jointFirstTermValue_def, jointFirstOrderPath_def, sect1Map]
      have hc_eq : jointFirstOrderCoin net θ C₁ T (sect1Map p k (ω, u₁, b₁)) p k =
          bernoulliRealize γ₁ b₁ := by
        simp [jointFirstOrderCoin_def, sect1Map, γ₁]
      have hγ_eq : firstOrderBernoulliParam net θ C₁ T (sect1Map p k (ω, u₁, b₁)).1 p k = γ₁ := rfl
      have hp' : jumpTime (sect1Map p k (ω, u₁, b₁)).1 p < (T : ℝ≥0∞) := hp
      dsimp only [bf, bernoulliFirstBranch]
      simp only [hp', ↓reduceIte]
      rw [hc_eq, hv_eq, hγ_eq]
      by_cases hc : bernoulliRealize γ₁ b₁
      · simp only [hc, ↓reduceIte]
        rcases eq_or_lt_of_le hγ0 with h0 | hpos
        · have hv0 := jointFirstTermValue_eq_zero_of_gamma1 net i j θ f hC₁ T
            (sect1Map p k (ω, u₁, 0)) p k hp (by simpa [γ₁, sect1Map] using h0.symm)
          simp [v, hv0]
        · rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_one_div, abs_of_pos hpos,
            ENNReal.ofReal_mul (one_div_nonneg.mpr hpos.le),
            one_div, ENNReal.ofReal_inv_of_pos hpos, ← Real.eNorm_eq_ofReal_abs,
            mul_comm, div_eq_mul_inv]
      · simp [hc]
    simp_rw [hbf_eq, hff_eq, lintegral_const, measure_univ, mul_one]
    refine lintegral_ite_bernoulliRealize_div hγ0 hγ1 fun h0 ↦ ?_
    have hv0 := jointFirstTermValue_eq_zero_of_gamma1 net i j θ f hC₁ T
      (sect1Map p k (ω, u₁, 0)) p k hp (by simpa [γ₁, sect1Map] using h0)
    simp [v, hv0]
  · simp [bf, ff, bernoulliFirstBranch, firstBranch, sect1Map, hp]

lemma tsum_lintegral_firstBranch_lt_top (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑' idx : FirstOrderSeedIdx M,
      ∫⁻ z, ‖firstBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀) < ⊤ := by
  obtain ⟨K, hK, m, hslice⟩ := lintegral_firstTerm_slice_le net hdyn hreg hf hθ T
  have hpiece (p : ℕ) (k : Fin M) :
      (∫⁻ z, ‖firstBranch net i j θ f T (p, k) z‖ₑ ∂doubleBPALaw net θ x₀) ≤
        ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
    let ff := fun q ↦ firstBranch net i j θ f T (p, k) (sect1Map p k q)
    have hm_ff : Measurable ff :=
      (measurable_firstBranch net i j θ f T (p, k)).comp (measurable_sect1Map p k)
    have hmp := measurePreserving_proj1 net θ x₀ p k
    have hcomp : (fun z ↦ ‖firstBranch net i j θ f T (p, k) z‖ₑ) =
        fun z ↦ ‖ff (z.1, z.2.1 (p, k), z.2.2.1 (p, k))‖ₑ := by
      ext z; dsimp [ff]
      exact congrArg (‖·‖ₑ) (firstBranch_comp_proj1 net i j θ f T p k z).symm
    rw [hcomp, ← lintegral_map hm_ff.eNorm hmp.measurable, hmp.map_eq,
      lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm]
    refine lintegral_mono fun ω ↦ ?_
    rw [lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖ff (ω, y)‖ₑ)
      (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id))]
    by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
    · simp only [hp, ↓reduceIte]
      have hconst (u₁ : unitInterval) :
          (∫⁻ b₁ : unitInterval, ‖ff (ω, u₁, b₁)‖ₑ ∂volume) =
            ‖let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
             partialDeriv2 i j (net.propensity k (ω p).1) θ *
               ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
                 ((T : ℝ) - (jumpTime ω p).toReal),
                 (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1)‖ₑ := by
        have heq (b₁ : unitInterval) : ff (ω, u₁, b₁) =
            let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
            partialDeriv2 i j (net.propensity k (ω p).1) θ *
              ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
                ((T : ℝ) - (jumpTime ω p).toReal),
                (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1) := by
          simp [ff, firstBranch, jointFirstTermValue_def, jointFirstOrderPath_def, sect1Map, hp]
        simp_rw [heq, lintegral_const, measure_univ, mul_one]
      simp_rw [hconst]
      exact hslice ω p k hp
    · simp only [hp, ↓reduceIte]
      have h0 : ∀ u₁ b₁, ff (ω, u₁, b₁) = 0 := fun u₁ b₁ ↦ by
        simp [ff, firstBranch, sect1Map, hp]
      simp [h0]
  have hm_bd (p : ℕ) : Measurable (fun ω : MainPath N ↦
      if jumpTime ω p < (T : ℝ≥0∞) then
        ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_jumpTime p) measurable_const)
      (ENNReal.measurable_ofReal.comp ((measurable_jumpIntervalLen T p).mul
        (measurable_const.mul ((measurable_of_countable (popLyapunov m)).comp
          (measurable_fst.comp (measurable_pi_apply p)))))) measurable_const
  calc ∑' idx : FirstOrderSeedIdx M,
        ∫⁻ z, ‖firstBranch net i j θ f T idx z‖ₑ ∂doubleBPALaw net θ x₀
      = ∑' p : ℕ, ∑ k : Fin M,
          ∫⁻ z, ‖firstBranch net i j θ f T (p, k) z‖ₑ ∂doubleBPALaw net θ x₀ := by
        rw [tsum_prod']; simp_rw [tsum_fintype]
    _ ≤ ∑' p : ℕ, ∑ _k : Fin M, ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ :=
        tsum_le_tsum fun p ↦ Finset.sum_le_sum fun k _ ↦ hpiece p k
    _ = (M : ℝ≥0∞) * ∑' p : ℕ, ∫⁻ ω, (if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.tsum_mul_left]
    _ = (M : ℝ≥0∞) * ∫⁻ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
          ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0)
          ∂net.srnLaw θ x₀ := by
        rw [← lintegral_tsum fun p ↦ (hm_bd p).aemeasurable]
    _ ≤ (M : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal
          (K * ∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m (jumpProcess ω s.toNNReal))
          ∂net.srnLaw θ x₀ := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hω
        obtain ⟨Kp, hKp⟩ := exists_range_jumpTime_lt (hω T)
        have hite (p : ℕ) : (if jumpTime ω p < (T : ℝ≥0∞) then
            ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) else 0) =
            ENNReal.ofReal (if jumpTime ω p < (T : ℝ≥0∞) then
              jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1) else 0) := by
          split_ifs <;> simp
        simp_rw [hite]
        rw [tsum_eq_sum (s := Finset.range (Kp + 1)) (fun p hp ↦ by simp [hKp p hp]),
          ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
            split_ifs
            · exact mul_nonneg (jumpIntervalLen_nonneg _ _ _)
                (mul_nonneg hK (popLyapunov_nonneg _ _))
            · exact le_rfl]
        refine ENNReal.ofReal_le_ofReal ?_
        have hts : (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
            jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1) else 0) =
            ∑ p ∈ Finset.range (Kp + 1), if jumpTime ω p < (T : ℝ≥0∞) then
              jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1) else 0 :=
          tsum_eq_sum fun p hp ↦ by simp [hKp p hp]
        rw [← hts]
        exact tsum_jumpTime_lt_le_integral (hω T) fun p _ ↦ by ring_nf; exact le_rfl
    _ = (M : ℝ≥0∞) * (ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal
          (∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m (jumpProcess ω s.toNNReal))
          ∂net.srnLaw θ x₀) := by
        congr 1; simp_rw [ENNReal.ofReal_mul hK]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_trajectory_popLyapunov_lt_top net hdyn hθ x₀ T m))

lemma integral_bernoulliFirstBranch_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ)
    (T : ℝ≥0) {C₁ : ℝ} (hC₁ : 0 < C₁) (p : ℕ) (k : Fin M)
    (hbi : Integrable (bernoulliFirstBranch net i j θ f T C₁ (p, k)) (doubleBPALaw net θ x₀))
    (hfi : Integrable (firstBranch net i j θ f T (p, k)) (doubleBPALaw net θ x₀)) :
    ∫ z, bernoulliFirstBranch net i j θ f T C₁ (p, k) z ∂doubleBPALaw net θ x₀ =
      ∫ z, firstBranch net i j θ f T (p, k) z ∂doubleBPALaw net θ x₀ := by
  let bf := fun q ↦ bernoulliFirstBranch net i j θ f T C₁ (p, k) (sect1Map p k q)
  let ff := fun q ↦ firstBranch net i j θ f T (p, k) (sect1Map p k q)
  have hm_bf : Measurable bf :=
    (measurable_bernoulliFirstBranch net i j θ f T C₁ (p, k)).comp (measurable_sect1Map p k)
  have hm_ff : Measurable ff :=
    (measurable_firstBranch net i j θ f T (p, k)).comp (measurable_sect1Map p k)
  have hmp := measurePreserving_proj1 net θ x₀ p k
  have hcomp_bf : bernoulliFirstBranch net i j θ f T C₁ (p, k) =
      bf ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k)) := by
    ext z; exact (bernoulliFirstBranch_comp_proj1 net i j θ f T C₁ p k z).symm
  have hcomp_ff : firstBranch net i j θ f T (p, k) =
      ff ∘ fun z ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k)) := by
    ext z; exact (firstBranch_comp_proj1 net i j θ f T p k z).symm
  have h_bf_int : Integrable bf
      ((net.srnLaw θ x₀).prod ((volume : Measure unitInterval).prod volume)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hm_bf.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (hcomp_bf ▸ hbi)
  have h_ff_int : Integrable ff
      ((net.srnLaw θ x₀).prod ((volume : Measure unitInterval).prod volume)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hm_ff.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (hcomp_ff ▸ hfi)
  have h1 : ∫ z, bernoulliFirstBranch net i j θ f T C₁ (p, k) z ∂doubleBPALaw net θ x₀ =
      ∫ ω, (∫ ub : unitInterval × unitInterval, bf (ω, ub) ∂(volume.prod volume))
        ∂net.srnLaw θ x₀ := by
    rw [hcomp_bf]; dsimp only [Function.comp_def]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_bf.aestronglyMeasurable), hmp.map_eq, integral_prod _ h_bf_int]
  have h2 : ∫ z, firstBranch net i j θ f T (p, k) z ∂doubleBPALaw net θ x₀ =
      ∫ ω, (∫ ub : unitInterval × unitInterval, ff (ω, ub) ∂(volume.prod volume))
        ∂net.srnLaw θ x₀ := by
    rw [hcomp_ff]; dsimp only [Function.comp_def]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hm_ff.aestronglyMeasurable), hmp.map_eq, integral_prod _ h_ff_int]
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [h_bf_int.prod_right_ae, h_ff_int.prod_right_ae] with ω hbf_ω hff_ω
  rw [integral_prod _ hbf_ω, integral_prod _ hff_ω]
  refine integral_congr_ae (ae_of_all _ fun u₁ ↦ ?_)
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · let γ₁ := firstOrderBernoulliParam net θ C₁ T ω p k
    have hγ0 : 0 ≤ γ₁ := firstOrderBernoulliParam_nonneg net θ hC₁.le T ω p k
    have hγ1 : γ₁ ≤ 1 := firstOrderBernoulliParam_le_one net θ C₁ T ω p k
    let v := jointFirstTermValue net i j θ f T (sect1Map p k (ω, u₁, 0)) p k
    have hff_eq (b₁ : unitInterval) : ff (ω, u₁, b₁) = v := by
      simp [ff, firstBranch, v, jointFirstTermValue_def, jointFirstOrderPath_def, sect1Map, hp]
    have hbf_eq (b₁ : unitInterval) : bf (ω, u₁, b₁) =
        if bernoulliRealize γ₁ b₁ then v / γ₁ else 0 := by
      have hv_eq : jointFirstTermValue net i j θ f T (sect1Map p k (ω, u₁, b₁)) p k = v := by
        simp [v, jointFirstTermValue_def, jointFirstOrderPath_def, sect1Map]
      have hc_eq : jointFirstOrderCoin net θ C₁ T (sect1Map p k (ω, u₁, b₁)) p k =
          bernoulliRealize γ₁ b₁ := by
        simp [jointFirstOrderCoin_def, sect1Map, γ₁]
      have hγ_eq : firstOrderBernoulliParam net θ C₁ T (sect1Map p k (ω, u₁, b₁)).1 p k = γ₁ := rfl
      have hp' : jumpTime (sect1Map p k (ω, u₁, b₁)).1 p < (T : ℝ≥0∞) := hp
      dsimp only [bf, bernoulliFirstBranch]
      simp only [hp', ↓reduceIte]
      rw [hc_eq, hv_eq, hγ_eq, one_div, mul_comm, div_eq_mul_inv]
    simp_rw [hbf_eq, hff_eq, integral_const, smul_eq_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    exact integral_bernoulliRealize_ht hγ0 hγ1 fun h0 ↦
      jointFirstTermValue_eq_zero_of_gamma1 net i j θ f hC₁ T
        (sect1Map p k (ω, u₁, 0)) p k hp (by simpa [γ₁, sect1Map] using h0)
  · simp [bf, ff, bernoulliFirstBranch, firstBranch, sect1Map, hp]

lemma measurable_secondBranch_slice_pair (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : MainPath N) (p : ℕ) (k : Fin M)
    (hp : jumpTime ω p < (T : ℝ≥0∞)) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    Measurable (fun r : CoupledPath N × unitInterval ↦
      if jumpTime r.1 q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
        let y := if fstSide then (r.1 q).1.1 else (r.1 q).1.2
        let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) r.2
        let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
        (if fstSide then (-1 : ℝ) else 1) *
          partialDeriv i (net.propensity k (ω p).1) θ *
          partialDeriv j (net.propensity ℓ y) θ *
          ∫ u in (jumpTime r.1 q).toReal..(min (jumpTime r.1 (q + 1)) rem).toReal,
            ∫ s in (jumpTime ω p).toReal..
              min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
              (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
      else 0) := by
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
  let a₁ : ℝ := (jumpTime ω p).toReal
  let b₁ : ℝ := (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal
  let a₂ : CoupledPath N → ℝ := fun ω₁ ↦ (jumpTime ω₁ q).toReal
  let b₂ : CoupledPath N → ℝ := fun ω₁ ↦ (min (jumpTime ω₁ (q + 1)) rem).toReal
  have hm_a₂ : Measurable a₂ := (measurable_jumpTime q).ennreal_toReal
  have hm_b₂ : Measurable b₂ := ((measurable_jumpTime (q + 1)).min measurable_const).ennreal_toReal
  have hm_hq : MeasurableSet {ω₁ : CoupledPath N | jumpTime ω₁ q < rem} :=
    measurableSet_lt (measurable_jumpTime q) measurable_const
  let yfn : CoupledPath N → Fin N → ℕ :=
    fun ω₁ ↦ if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
  have hm_y : Measurable yfn :=
    (measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦
      if fstSide then s.1 else s.2).comp (measurable_fst.comp (measurable_pi_apply q))
  let ω₂fn : CoupledPath N × unitInterval → CoupledPath N :=
    fun r ↦ sampleCoupledPath net θ (yfn r.1) (net.srnJumpMap ℓ (yfn r.1)) r.2
  have hm_ω₂ : Measurable ω₂fn :=
    (measurable_sampleCoupledPath_uncurry net θ).comp
      (((hm_y.comp measurable_fst).prodMk
        (((measurable_of_countable (net.srnJumpMap ℓ)).comp hm_y).comp measurable_fst)).prodMk
          measurable_snd)
  let G : ((CoupledPath N × unitInterval) × ℝ) × ℝ → ℝ := fun arg ↦
    if (jumpTime arg.1.1.1 q < rem) ∧
        (a₂ arg.1.1.1 < arg.1.2 ∧ arg.1.2 ≤ b₂ arg.1.1.1) ∧
        (a₁ < arg.2 ∧ arg.2 ≤ min b₁ ((T : ℝ) - arg.1.2)) then
      f (jumpProcess (ω₂fn arg.1.1) ((T : ℝ) - arg.2 - arg.1.2).toNNReal).2 -
        f (jumpProcess (ω₂fn arg.1.1) ((T : ℝ) - arg.2 - arg.1.2).toNNReal).1
    else 0
  have hG : Measurable G := by
    have hr : Measurable (fun arg : ((CoupledPath N × unitInterval) × ℝ) × ℝ ↦ arg.1.1) :=
      measurable_fst.comp measurable_fst
    have hjp : Measurable (fun arg : ((CoupledPath N × unitInterval) × ℝ) × ℝ ↦
        jumpProcess (ω₂fn arg.1.1) ((T : ℝ) - arg.2 - arg.1.2).toNNReal) :=
      measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp
            ((measurable_const.sub measurable_snd).sub (measurable_snd.comp measurable_fst))).prodMk
          (hm_ω₂.comp hr))
    have hset : MeasurableSet {arg : ((CoupledPath N × unitInterval) × ℝ) × ℝ |
        (jumpTime arg.1.1.1 q < rem) ∧
        (a₂ arg.1.1.1 < arg.1.2 ∧ arg.1.2 ≤ b₂ arg.1.1.1) ∧
        (a₁ < arg.2 ∧ arg.2 ≤ min b₁ ((T : ℝ) - arg.1.2))} :=
      (hm_hq.preimage (measurable_fst.comp hr)).inter
        (((measurableSet_lt (hm_a₂.comp (measurable_fst.comp hr))
              (measurable_snd.comp measurable_fst)).inter
            (measurableSet_le (measurable_snd.comp measurable_fst)
              (hm_b₂.comp (measurable_fst.comp hr)))).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd
              (measurable_const.min (measurable_const.sub (measurable_snd.comp measurable_fst))))))
    exact Measurable.ite hset
      ((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦ f s.2 - f s.1).comp hjp)
      measurable_const
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hH_meas : Measurable (fun ru : (CoupledPath N × unitInterval) × ℝ ↦ ∫ s, G (ru, s) ∂μT) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have hI_meas : Measurable (fun r : CoupledPath N × unitInterval ↦
      ∫ u, (∫ s, G ((r, u), s) ∂μT) ∂μT) :=
    hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  have ha₁ : 0 ≤ a₁ := ENNReal.toReal_nonneg
  have hb₁_le : b₁ ≤ (T : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
  have ha₁_le_b₁ : a₁ ≤ b₁ := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
    (min_le_right _ _)) (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)
  have hrem_nn : 0 ≤ (T : ℝ) - a₁ := sub_nonneg.mpr (ha₁_le_b₁.trans hb₁_le)
  have hrem_coe : rem.toReal = (T : ℝ) - a₁ := by simp [rem, a₁, Real.coe_toNNReal _ hrem_nn]
  have hI_eq : ∀ r : CoupledPath N × unitInterval, (∫ u, (∫ s, G ((r, u), s) ∂μT) ∂μT) =
      if jumpTime r.1 q < rem then
        ∫ u in a₂ r.1..b₂ r.1, ∫ s in a₁..min b₁ ((T : ℝ) - u),
          (f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).1)
      else 0 := fun r ↦ by
    by_cases hq : jumpTime r.1 q < rem
    · have ha₂ : 0 ≤ a₂ r.1 := ENNReal.toReal_nonneg
      have ha₂_le_b₂ : a₂ r.1 ≤ b₂ r.1 := ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
        (le_min (monotone_jumpTime r.1 (Nat.le_succ q)) hq.le)
      have hb₂_le : b₂ r.1 ≤ (T : ℝ) - a₁ :=
        (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq hrem_coe
      have hsub_u : Set.Ioc (a₂ r.1) (b₂ r.1) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) := fun u hu ↦
        ⟨ha₂.trans_lt hu.1, hu.2.trans (hb₂_le.trans (sub_le_self _ ha₁))⟩
      have h_inner (u : ℝ) : (∫ s, G ((r, u), s) ∂μT) =
          Set.indicator (Set.Ioc (a₂ r.1) (b₂ r.1)) (fun u ↦
            ∫ s in a₁..min b₁ ((T : ℝ) - u),
              (f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).2 -
                f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).1)) u := by
        by_cases hu : u ∈ Set.Ioc (a₂ r.1) (b₂ r.1)
        · have hmin_ge : a₁ ≤ min b₁ ((T : ℝ) - u) :=
            le_min ha₁_le_b₁ (by linarith [hu.2, hb₂_le])
          have hmin_le : min b₁ ((T : ℝ) - u) ≤ (T : ℝ) := (min_le_left _ _).trans hb₁_le
          have hsub_s : Set.Ioc a₁ (min b₁ ((T : ℝ) - u)) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) :=
            fun s hs ↦ ⟨ha₁.trans_lt hs.1, hs.2.trans hmin_le⟩
          have hG_eq : (fun s ↦ G ((r, u), s)) = Set.indicator
              (Set.Ioc a₁ (min b₁ ((T : ℝ) - u))) (fun s ↦
                f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).2 -
                  f (jumpProcess (ω₂fn r) ((T : ℝ) - s - u).toNNReal).1) := by
            ext s; by_cases hs : s ∈ Set.Ioc a₁ (min b₁ ((T : ℝ) - u))
            · have hs' : a₁ < s ∧ s ≤ min b₁ ((T : ℝ) - u) := hs
              simp only [Set.indicator_of_mem hs, G, hq, hu.1, hu.2, hs', and_self, ↓reduceIte]
            · have hns : ¬ (a₁ < s ∧ s ≤ min b₁ ((T : ℝ) - u)) := hs
              simp only [Set.indicator_of_notMem hs, G, hq, hu.1, hu.2, true_and, hns,
                and_false, ↓reduceIte]
          rw [hG_eq, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict_of_subset hsub_s,
            ← intervalIntegral.integral_of_le hmin_ge, Set.indicator_of_mem hu]
        · have hnu : ¬ (a₂ r.1 < u ∧ u ≤ b₂ r.1) := hu
          have hG0 : ∀ s, G ((r, u), s) = 0 := fun s ↦ by
            simp only [G, hq, true_and, hnu, false_and, ↓reduceIte]
          simp [hG0, hu]
      simp_rw [h_inner]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub_u,
        ← intervalIntegral.integral_of_le ha₂_le_b₂]
      simp only [hq, ↓reduceIte]
    · have hG0 : ∀ u s, G ((r, u), s) = 0 := fun u s ↦ by simp only [G, hq, false_and, ↓reduceIte]
      simp [hG0, hq]
  have hm_coeff : Measurable (fun r : CoupledPath N × unitInterval ↦
      (if fstSide then (-1 : ℝ) else 1) *
        partialDeriv i (net.propensity k (ω p).1) θ *
        partialDeriv j (net.propensity ℓ (yfn r.1)) θ) :=
    measurable_const.mul ((measurable_of_countable fun x : Fin N → ℕ ↦
      partialDeriv j (net.propensity ℓ x) θ).comp (hm_y.comp measurable_fst))
  have heq : (fun r : CoupledPath N × unitInterval ↦
      if jumpTime r.1 q < rem then
        let y := if fstSide then (r.1 q).1.1 else (r.1 q).1.2
        let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) r.2
        (if fstSide then (-1 : ℝ) else 1) *
          partialDeriv i (net.propensity k (ω p).1) θ *
          partialDeriv j (net.propensity ℓ y) θ *
          ∫ u in (jumpTime r.1 q).toReal..(min (jumpTime r.1 (q + 1)) rem).toReal,
            ∫ s in (jumpTime ω p).toReal..
              min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
              (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
      else 0) =
      fun r : CoupledPath N × unitInterval ↦
        ((if fstSide then (-1 : ℝ) else 1) *
          partialDeriv i (net.propensity k (ω p).1) θ *
          partialDeriv j (net.propensity ℓ (yfn r.1)) θ) *
          ∫ u, (∫ s, G ((r, u), s) ∂μT) ∂μT := by
    ext r; rw [hI_eq r]; dsimp only [yfn, ω₂fn, a₂, b₂, a₁, b₁]; split_ifs <;> ring
  exact heq ▸ hm_coeff.mul hI_meas

lemma lintegral_bernoulliSecondBranch_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (x₀ : Fin N → ℕ)
    (T : ℝ≥0) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    ∫⁻ z, ‖bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z‖ₑ
        ∂doubleBPALaw net θ x₀ =
      ∫⁻ z, ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ
        ∂doubleBPALaw net θ x₀ := by
  let bf := fun r ↦
    bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
  let ff := fun r ↦
    secondBranch net i j θ f T (p, k, fstSide, q, ℓ) (sect2Map p k fstSide q ℓ r)
  have hm_bf : Measurable bf :=
    (measurable_bernoulliSecondBranch net i j θ f T C₁ C₂ _).comp
      (measurable_sect2Map p k fstSide q ℓ)
  have hm_ff : Measurable ff :=
    (measurable_secondBranch net i j θ f T _).comp (measurable_sect2Map p k fstSide q ℓ)
  have hmp := measurePreserving_proj2 net θ x₀ p k fstSide q ℓ
  have h1 : ∫⁻ z, ‖bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z‖ₑ
        ∂doubleBPALaw net θ x₀ =
      ∫⁻ r, ‖bf r‖ₑ ∂((net.srnLaw θ x₀).prod
        (volume.prod (volume.prod (volume.prod volume)))) := by
    have hcomp : (fun z ↦
          ‖bernoulliSecondBranch net i j θ f T C₁ C₂ (p, k, fstSide, q, ℓ) z‖ₑ) =
        fun z ↦ ‖bf (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
          z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ))‖ₑ := by
      ext z; dsimp [bf]
      exact congrArg (‖·‖ₑ)
        (bernoulliSecondBranch_comp_proj2 net i j θ f T C₁ C₂ p k fstSide q ℓ z).symm
    rw [hcomp, ← lintegral_map hm_bf.eNorm hmp.measurable, hmp.map_eq]
  have h2 : ∫⁻ z, ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ
        ∂doubleBPALaw net θ x₀ =
      ∫⁻ r, ‖ff r‖ₑ ∂((net.srnLaw θ x₀).prod
        (volume.prod (volume.prod (volume.prod volume)))) := by
    have hcomp : (fun z ↦ ‖secondBranch net i j θ f T (p, k, fstSide, q, ℓ) z‖ₑ) =
        fun z ↦ ‖ff (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
          z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ))‖ₑ := by
      ext z; dsimp [ff]
      exact congrArg (‖·‖ₑ) (secondBranch_comp_proj2 net i j θ f T p k fstSide q ℓ z).symm
    rw [hcomp, ← lintegral_map hm_ff.eNorm hmp.measurable, hmp.map_eq]
  rw [h1, h2, lintegral_prod _ hm_bf.aestronglyMeasurable.eNorm,
    lintegral_prod _ hm_ff.aestronglyMeasurable.eNorm]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_prod (fun y : unitInterval × unitInterval × unitInterval × unitInterval ↦
        ‖bf (ω, y)‖ₑ)
      (hm_bf.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id)),
    lintegral_prod (fun y : unitInterval × unitInterval × unitInterval × unitInterval ↦
        ‖ff (ω, y)‖ₑ)
      (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk measurable_id))]
  refine lintegral_congr fun u₁ ↦ ?_
  let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
  by_cases hcond : jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem
  · rcases hcond with ⟨hp, hq⟩
    let γ₁ := firstOrderBernoulliParam net θ C₁ T ω p k
    let γ₂ := secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide
    have hγ₁0 : 0 ≤ γ₁ := firstOrderBernoulliParam_nonneg net θ hC₁.le T ω p k
    have hγ₁1 : γ₁ ≤ 1 := firstOrderBernoulliParam_le_one net θ C₁ T ω p k
    have hγ₂0 : 0 ≤ γ₂ := secondOrderBernoulliParam_nonneg net θ hC₂.le T ω p ω₁ q ℓ fstSide
    have hγ₂1 : γ₂ ≤ 1 := secondOrderBernoulliParam_le_one net θ C₂ T ω p ω₁ q ℓ fstSide
    let v : unitInterval → ℝ := fun u₂ ↦
      jointSecondTermBranchValue net i j θ f T (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0))
        p k fstSide q ℓ
    have hff_eq (b₁ u₂ b₂ : unitInterval) : ff (ω, u₁, b₁, u₂, b₂) = v u₂ := by
      dsimp only [ff, secondBranch]
      simp only [v, jointSecondTermBranchValue_def, jointSecondOrderPath_def,
        jointFirstOrderPath_def, sect2Map, Function.update_self]
      change (if jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then _ else 0) = _
      exact ite_eq_left ⟨hp, hq⟩
    have hinner_u2 (b₁ : unitInterval) :
        (∫⁻ ub : unitInterval × unitInterval, ‖bf (ω, u₁, b₁, ub)‖ₑ ∂(volume.prod volume)) =
          if bernoulliRealize γ₁ b₁ then
            (∫⁻ u₂ : unitInterval, ‖v u₂‖ₑ ∂volume) / ENNReal.ofReal γ₁
          else 0 := by
      rw [lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖bf (ω, u₁, b₁, y)‖ₑ)
        (hm_bf.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))))]
      have h_b2 (u₂ : unitInterval) :
          (∫⁻ b₂ : unitInterval, ‖bf (ω, u₁, b₁, u₂, b₂)‖ₑ ∂volume) =
            if bernoulliRealize γ₁ b₁ then ‖v u₂‖ₑ / ENNReal.ofReal γ₁ else 0 := by
        have hc1_eq (b₂ : unitInterval) :
            jointFirstOrderCoin net θ C₁ T (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k =
              bernoulliRealize γ₁ b₁ := by
          simp only [jointFirstOrderCoin_def, sect2Map, Function.update_self, γ₁]
        have hc2_eq (b₂ : unitInterval) :
            jointSecondOrderCoin net θ C₂ T
              (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k fstSide q ℓ =
              bernoulliRealize γ₂ b₂ := by
          simp only [jointSecondOrderCoin_def, jointFirstOrderPath_def, sect2Map,
            Function.update_self, γ₂, ω₁]
        have hv_eq (b₂ : unitInterval) :
            jointSecondTermBranchValue net i j θ f T
              (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k fstSide q ℓ = v u₂ := by
          simp only [v, jointSecondTermBranchValue_def, jointSecondOrderPath_def,
            jointFirstOrderPath_def, sect2Map, Function.update_self]
        by_cases hc1 : bernoulliRealize γ₁ b₁
        · simp only [hc1, ↓reduceIte]
          have hstep (b₂ : unitInterval) : ‖bf (ω, u₁, b₁, u₂, b₂)‖ₑ =
              if bernoulliRealize γ₂ b₂ then (‖v u₂‖ₑ / ENNReal.ofReal γ₁) / ENNReal.ofReal γ₂
              else 0 := by
            have hcond' : jumpTime (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p <
                  (T : ℝ≥0∞) ∧
                jumpTime (jointFirstOrderPath net θ
                  (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k) q <
                  (((T : ℝ) - (jumpTime (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1
                    p).toReal).toNNReal : ℝ≥0∞) := by
              simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]
              exact ⟨hp, hq⟩
            have hγ₁_eq : firstOrderBernoulliParam net θ C₁ T
                (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p k = γ₁ := rfl
            have hγ₂_eq : secondOrderBernoulliParam net θ C₂ T
                (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)).1 p
                (jointFirstOrderPath net θ
                  (sect2Map p k fstSide q ℓ (ω, u₁, b₁, u₂, b₂)) p k) q ℓ fstSide = γ₂ := by
              simp only [γ₂, jointFirstOrderPath_def, sect2Map, Function.update_self, ω₁]
            dsimp only [bf, bernoulliSecondBranch]
            simp only [hcond']
            rw [hc1_eq, hc2_eq, hv_eq, hγ₁_eq, hγ₂_eq]
            simp only [hc1, true_and]
            by_cases hc2 : bernoulliRealize γ₂ b₂
            · simp only [hc2, ↓reduceIte]
              rcases eq_or_lt_of_le hγ₁0 with h10 | h1pos
              · have hv0 := jointSecondTermBranchValue_eq_zero_of_gamma1 net i j θ f hC₁ T
                  (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
                  (by simpa [sect2Map] using hp)
                  (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]; exact hq)
                  (by simpa [γ₁, sect2Map] using h10.symm)
                simp [v, hv0]
              rcases eq_or_lt_of_le hγ₂0 with h20 | h2pos
              · have hv0 := jointSecondTermBranchValue_eq_zero_of_gamma2 net i j θ f hC₂ T
                  (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
                  (by simpa [sect2Map] using hp)
                  (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]; exact hq)
                  (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]
                      exact h20.symm)
                simp [v, hv0]
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_one_div, abs_one_div,
                abs_of_pos h1pos, abs_of_pos h2pos,
                ENNReal.ofReal_mul (mul_nonneg (one_div_nonneg.mpr h1pos.le)
                  (one_div_nonneg.mpr h2pos.le)),
                ENNReal.ofReal_mul (one_div_nonneg.mpr h1pos.le),
                one_div, one_div, ENNReal.ofReal_inv_of_pos h1pos,
                ENNReal.ofReal_inv_of_pos h2pos, ← Real.eNorm_eq_ofReal_abs,
                div_eq_mul_inv, div_eq_mul_inv]
              ring
            · simp [hc2]
          simp_rw [hstep]
          refine lintegral_ite_bernoulliRealize_div hγ₂0 hγ₂1 fun h20 ↦ ?_
          have hv0 := jointSecondTermBranchValue_eq_zero_of_gamma2 net i j θ f hC₂ T
            (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
            (by simpa [sect2Map] using hp)
            (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]; exact hq)
            (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]; exact h20)
          simp [v, hv0]
        · simp only [hc1]
          have h0 : ∀ b₂ : unitInterval, ‖bf (ω, u₁, b₁, u₂, b₂)‖ₑ = 0 := fun b₂ ↦ by
            dsimp only [bf, bernoulliSecondBranch]
            split_ifs with hcond' hc'
            · exfalso; rw [hc1_eq] at hc'; exact hc1 hc'.1
            · exact eNorm_zero
            · exact eNorm_zero
          simp [h0]
      simp_rw [h_b2]
      by_cases hc1 : bernoulliRealize γ₁ b₁
      · simp only [hc1, ↓reduceIte, div_eq_mul_inv]
        have hm_v : Measurable (fun u₂ : unitInterval ↦ ‖v u₂‖ₑ) := by
          have heq_v : (fun u₂ : unitInterval ↦ ff (ω, u₁, 0, u₂, 0)) = v :=
            funext fun u₂ ↦ hff_eq 0 u₂ 0
          rw [← heq_v]
          exact (hm_ff.comp (measurable_const.prodMk (measurable_const.prodMk
            (measurable_const.prodMk (measurable_id.prodMk measurable_const))))).eNorm
        rw [lintegral_mul_const _ hm_v]
      · simp [hc1]
    rw [lintegral_prod (fun y : unitInterval × unitInterval × unitInterval ↦ ‖bf (ω, u₁, y)‖ₑ)
        (hm_bf.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))),
      lintegral_prod (fun y : unitInterval × unitInterval × unitInterval ↦ ‖ff (ω, u₁, y)‖ₑ)
        (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))]
    simp_rw [hinner_u2]
    have hff_rhs : (∫⁻ b₁ : unitInterval, ∫⁻ ub : unitInterval × unitInterval,
        ‖ff (ω, u₁, b₁, ub)‖ₑ ∂(volume.prod volume) ∂volume) =
        ∫⁻ u₂ : unitInterval, ‖v u₂‖ₑ ∂volume := by
      have hconst (b₁ : unitInterval) :
          (∫⁻ ub : unitInterval × unitInterval, ‖ff (ω, u₁, b₁, ub)‖ₑ ∂(volume.prod volume)) =
            ∫⁻ u₂ : unitInterval, ‖v u₂‖ₑ ∂volume := by
        rw [lintegral_prod (fun y : unitInterval × unitInterval ↦ ‖ff (ω, u₁, b₁, y)‖ₑ)
          (hm_ff.aestronglyMeasurable.eNorm.comp_measurable (measurable_const.prodMk
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))))]
        simp_rw [hff_eq, lintegral_const, measure_univ, mul_one]
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    rw [hff_rhs]
    refine lintegral_ite_bernoulliRealize_div hγ₁0 hγ₁1 fun h10 ↦ ?_
    have hv0 : ∀ u₂ : unitInterval, v u₂ = 0 := fun u₂ ↦
      jointSecondTermBranchValue_eq_zero_of_gamma1 net i j θ f hC₁ T
        (sect2Map p k fstSide q ℓ (ω, u₁, 0, u₂, 0)) p k fstSide q ℓ
        (by simpa [sect2Map] using hp)
        (by simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]; exact hq)
        (by simpa [γ₁, sect2Map] using h10)
    simp [hv0]
  · have hcond' : ¬ (jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem) := hcond
    have h0_bf : ∀ x : unitInterval × unitInterval × unitInterval,
        bf (ω, u₁, x) = 0 := fun x ↦ by
      dsimp only [bf, bernoulliSecondBranch]
      simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]
      change (if jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then _ else 0) = 0
      simp only [hcond', ↓reduceIte]
    have h0_ff : ∀ x : unitInterval × unitInterval × unitInterval,
        ff (ω, u₁, x) = 0 := fun x ↦ by
      dsimp only [ff, secondBranch]
      simp only [sect2Map, jointFirstOrderPath_def, Function.update_self]
      change (if jumpTime ω p < (T : ℝ≥0∞) ∧ jumpTime ω₁ q < rem then _ else 0) = 0
      simp only [hcond', ↓reduceIte]
    simp [h0_bf, h0_ff]

end UnbiasedJoint

end Papers.arxiv_2410_11471

end
