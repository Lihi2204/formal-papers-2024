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

public import Papers.arxiv_2410_11471.DoubleBPA
public import Papers.arxiv_2410_11471.BernoulliModulation
public import Papers.arxiv_2410_11471.SensitivityFormula
public import TauCeti.Probability.Kernel.Randomization
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single Joint Probability Space for Full Algorithm 1 (Double BPA)

Assembles a single joint probability space `DoubleBPASpace N M` with probability measure
`doubleBPALaw net θ x₀` carrying the main trajectory `ω ~ net.srnLaw θ x₀` together with the
countable i.i.d. hierarchy of first- and second-order two-way split-coupled auxiliary paths
(`srnSplitCouplingLaw`) and Bernoulli thinning variables (`β_{pk}`, `β_{pk1qℓ}`, `β_{pk2qℓ}`),
corresponding to Section 3.1.2–3.1.3 and Algorithm 1 of Badolle–Gupta–Khammash
(`arXiv:2410.11471v1`, `main.tex:346-483, 501-545`) under standard Lean axioms:

1. **Joint probability space**: `MainPath`, `CoupledPath`, `DoubleBPASpace`, `doubleBPALaw`,
   `sampleCoupledPath`, `bernoulliRealize`, `jointFirstOrderPath`, `jointFirstOrderCoin`,
   `jointSecondOrderPath`, `jointSecondOrderCoin`.
2. **Full unmodulated Double BPA estimator**: `doubleBPAEstimator`,
   `integrable_doubleBPAEstimator`, `integral_doubleBPAEstimator_eq_secondOrderSensitivity`.
3. **Full Bernoulli-modulated Algorithm 1 estimator and pair counts**:
   `bernoulliDoubleBPAEstimator`, `integrable_bernoulliDoubleBPAEstimator`,
   `integral_bernoulliDoubleBPAEstimator_eq_secondOrderSensitivity`,
   `bernoulliFirstOrderPairCount`, and `bernoulliSecondOrderPairCount` (with joint cost
   bounds in `JointDoubleBPACost.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open TauCeti.Probability (unitIntervalCoding measurable_uncurry_unitIntervalCoding
  measurable_unitIntervalCoding map_volume_unitIntervalCoding)
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

section JointSpace

variable {N M d : ℕ}

/-- Path space of a single `N`-species stochastic reaction network. -/
abbrev MainPath (N : ℕ) := ℕ → (Fin N → ℕ) × ℝ≥0∞

/-- Path space of a two-way coupled pair of `N`-species stochastic reaction networks. -/
abbrev CoupledPath (N : ℕ) := ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞

/-- First-order auxiliary uniform seed index `(p, k)`. -/
abbrev FirstOrderSeedIdx (M : ℕ) := ℕ × Fin M

/-- Second-order auxiliary uniform seed index `(p, k, fstSide, q, ℓ)`. -/
abbrev SecondOrderSeedIdx (M : ℕ) := ℕ × Fin M × Bool × ℕ × Fin M

/-- Single joint probability space supporting the main trajectory `ω`, the independent
`unitInterval` seeds `(u₁, u₂)` for the entire first- and second-order auxiliary split-coupling
hierarchy, and the independent `unitInterval` seeds `(b₁, b₂)` for the Bernoulli modulation
variables `β_{pk}` and `β_{pkx qℓ}`. -/
abbrev DoubleBPASpace (N M : ℕ) :=
  MainPath N ×
    (FirstOrderSeedIdx M → unitInterval) ×
    (FirstOrderSeedIdx M → unitInterval) ×
    (SecondOrderSeedIdx M → unitInterval) ×
    (SecondOrderSeedIdx M → unitInterval)

/-- Joint probability law on `DoubleBPASpace N M` with `ω ~ net.srnLaw θ x₀` and mutually
independent i.i.d. uniform `[0, 1]` seeds for all auxiliary paths and Bernoulli coins. -/
def doubleBPALaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) :
    Measure (DoubleBPASpace N M) :=
  (net.srnLaw θ x₀).prod
    ((Measure.infinitePi fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)).prod
      ((Measure.infinitePi fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)).prod
        ((Measure.infinitePi fun _ : SecondOrderSeedIdx M ↦
            (volume : Measure unitInterval)).prod
          (Measure.infinitePi fun _ : SecondOrderSeedIdx M ↦
            (volume : Measure unitInterval)))))

instance instIsProbabilityMeasureDoubleBPALaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) : IsProbabilityMeasure (doubleBPALaw net θ x₀) := by
  dsimp [doubleBPALaw]; infer_instance

/-- Jointly measurable realization of `net.srnSplitCouplingLaw θ x₁ x₂` from a `unitInterval`
seed `u`. -/
def sampleCoupledPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ)
    (u : unitInterval) : CoupledPath N :=
  unitIntervalCoding (CoupledPath N) ⟨net.srnSplitCouplingLaw θ x₁ x₂, inferInstance⟩ u

lemma measurable_sampleCoupledPath_uncurry (net : ReactionNetwork N M d) (θ : Fin d → ℝ) :
    Measurable (fun q : ((Fin N → ℕ) × (Fin N → ℕ)) × unitInterval ↦
      sampleCoupledPath net θ q.1.1 q.1.2 q.2) := by
  have hm : Measurable (fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦
      (⟨net.srnSplitCouplingLaw θ p.1 p.2, inferInstance⟩ : ProbabilityMeasure (CoupledPath N))) :=
    measurable_of_countable _
  exact (measurable_uncurry_unitIntervalCoding (CoupledPath N)).comp
    ((hm.comp measurable_fst).prodMk measurable_snd)

lemma measurable_sampleCoupledPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₁ x₂ : Fin N → ℕ) : Measurable (sampleCoupledPath net θ x₁ x₂) :=
  measurable_unitIntervalCoding ⟨net.srnSplitCouplingLaw θ x₁ x₂, inferInstance⟩

lemma map_volume_sampleCoupledPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₁ x₂ : Fin N → ℕ) :
    (volume : Measure unitInterval).map (sampleCoupledPath net θ x₁ x₂) =
      net.srnSplitCouplingLaw θ x₁ x₂ :=
  map_volume_unitIntervalCoding ⟨net.srnSplitCouplingLaw θ x₁ x₂, inferInstance⟩

/-- Realization of a `Bernoulli(γ)` random variable from a `unitInterval` seed `u`. -/
def bernoulliRealize (γ : ℝ) (u : unitInterval) : Bool :=
  decide ((u : ℝ) < γ)

lemma measurable_bernoulliRealize_uncurry :
    Measurable (fun q : ℝ × unitInterval ↦ bernoulliRealize q.1 q.2) := by
  have hs : MeasurableSet {q : ℝ × unitInterval | (q.2 : ℝ) < q.1} :=
    measurableSet_lt (continuous_subtype_val.comp continuous_snd).measurable measurable_fst
  have hdec : (fun q : ℝ × unitInterval ↦ bernoulliRealize q.1 q.2) =
      fun q ↦ if (q.2 : ℝ) < q.1 then true else false := by
    ext q; simp [bernoulliRealize]
  rw [hdec]
  exact Measurable.ite hs measurable_const measurable_const

lemma measurable_bernoulliRealize (γ : ℝ) : Measurable (bernoulliRealize γ) :=
  measurable_bernoulliRealize_uncurry.comp (measurable_const.prodMk measurable_id)

lemma map_volume_bernoulliRealize {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (volume : Measure unitInterval).map (bernoulliRealize γ) = (bernoulliThinPMF γ).toMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  have ht : ((volume : Measure unitInterval).map (bernoulliRealize γ)) {true} =
      (bernoulliThinPMF γ).toMeasure {true} := by
    have hpre : bernoulliRealize γ ⁻¹' {true} = Subtype.val ⁻¹' Set.Iio γ := by
      ext u; simp [bernoulliRealize]
    have hm : MeasurableSet (Subtype.val ⁻¹' Set.Iio γ : Set unitInterval) :=
      measurableSet_Iio.preimage continuous_subtype_val.measurable
    rw [Measure.map_apply (measurable_bernoulliRealize γ) (measurableSet_singleton true), hpre,
      unitInterval.volume_def,
      Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ hs ↦ MeasurableSet.subtype_image measurableSet_Icc hs) _ hm]
    have him : Subtype.val '' (Subtype.val ⁻¹' Set.Iio γ : Set unitInterval) =
        Set.Ico (0 : ℝ) γ := by
      ext x; simp only [Subtype.image_preimage_coe, Set.mem_inter_iff, Set.mem_Iio,
        Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨hx0, hx1⟩ ↦ ⟨hx0.1, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, hx1.le.trans hγ1⟩, hx1⟩⟩
    rw [him, Real.volume_Ico, sub_zero, (bernoulliThinPMF γ).toMeasure_apply_singleton true
        (measurableSet_singleton true), bernoulliThinPMF_true, min_eq_left hγ1]
  cases b
  · have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [hc, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_univ, measure_univ, ht]
  · exact ht

/-- First-order coupled auxiliary path `(X_θ^{(p,k,1)}, X_θ^{(p,k,2)})` on `DoubleBPASpace`. -/
def jointFirstOrderPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) : CoupledPath N :=
  sampleCoupledPath net θ (z.1 p).1 (net.srnJumpMap k (z.1 p).1) (z.2.1 (p, k))

theorem jointFirstOrderPath_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) :
    jointFirstOrderPath net θ z p k =
      sampleCoupledPath net θ (z.1 p).1 (net.srnJumpMap k (z.1 p).1) (z.2.1 (p, k)) := by rfl

/-- First-order Bernoulli thinning coin `β_{pk}` on `DoubleBPASpace`. -/
def jointFirstOrderCoin (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₁ : ℝ) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) : Bool :=
  bernoulliRealize (firstOrderBernoulliParam net θ C₁ T z.1 p k) (z.2.2.1 (p, k))

theorem jointFirstOrderCoin_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₁ : ℝ) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) :
    jointFirstOrderCoin net θ C₁ T z p k =
      bernoulliRealize (firstOrderBernoulliParam net θ C₁ T z.1 p k) (z.2.2.1 (p, k)) := by rfl

/-- Second-order coupled auxiliary path `(X_θ^{(p,k,x,q,ℓ,1)}, X_θ^{(p,k,x,q,ℓ,2)})` on
`DoubleBPASpace` (with `fstSide = true` selecting `X^{(p,k,1)}` and `false` selecting
`X^{(p,k,2)}`). -/
def jointSecondOrderPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    CoupledPath N :=
  let ω₁ := jointFirstOrderPath net θ z p k
  let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
  sampleCoupledPath net θ y (net.srnJumpMap ℓ y) (z.2.2.2.1 (p, k, fstSide, q, ℓ))

theorem jointSecondOrderPath_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    jointSecondOrderPath net θ z p k fstSide q ℓ =
      let ω₁ := jointFirstOrderPath net θ z p k
      let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
      sampleCoupledPath net θ y (net.srnJumpMap ℓ y) (z.2.2.2.1 (p, k, fstSide, q, ℓ)) := by rfl

/-- Second-order Bernoulli thinning coin `β_{pkx qℓ}` on `DoubleBPASpace`. -/
def jointSecondOrderCoin (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₂ : ℝ) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    Bool :=
  bernoulliRealize
    (secondOrderBernoulliParam net θ C₂ T z.1 p (jointFirstOrderPath net θ z p k) q ℓ fstSide)
    (z.2.2.2.2 (p, k, fstSide, q, ℓ))

theorem jointSecondOrderCoin_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₂ : ℝ) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ =
      bernoulliRealize
        (secondOrderBernoulliParam net θ C₂ T z.1 p (jointFirstOrderPath net θ z p k) q ℓ fstSide)
        (z.2.2.2.2 (p, k, fstSide, q, ℓ)) := by rfl

lemma measurePreserving_proj1 (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (p : ℕ) (k : Fin M) :
    MeasurePreserving (fun z : DoubleBPASpace N M ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k)))
      (doubleBPALaw net θ x₀)
      ((net.srnLaw θ x₀).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
  have hev1 := measurePreserving_eval_infinitePi
    (fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k)
  have hev2 := measurePreserving_eval_infinitePi
    (fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k)
  exact (MeasurePreserving.id (net.srnLaw θ x₀)).prod
    (hev1.prod (hev2.comp MeasureTheory.measurePreserving_fst))

lemma measurePreserving_proj2 (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    MeasurePreserving (fun z : DoubleBPASpace N M ↦
        (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
          z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ)))
      (doubleBPALaw net θ x₀)
      ((net.srnLaw θ x₀).prod
        ((volume : Measure unitInterval).prod
          ((volume : Measure unitInterval).prod
            ((volume : Measure unitInterval).prod (volume : Measure unitInterval))))) := by
  have hev1 := measurePreserving_eval_infinitePi
    (fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k)
  have hev2 := measurePreserving_eval_infinitePi
    (fun _ : FirstOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k)
  have hev3 := measurePreserving_eval_infinitePi
    (fun _ : SecondOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k, fstSide, q, ℓ)
  have hev4 := measurePreserving_eval_infinitePi
    (fun _ : SecondOrderSeedIdx M ↦ (volume : Measure unitInterval)) (p, k, fstSide, q, ℓ)
  exact (MeasurePreserving.id (net.srnLaw θ x₀)).prod (hev1.prod (hev2.prod (hev3.prod hev4)))

lemma measurable_jointFirstOrderPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : ℕ) (k : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦ jointFirstOrderPath net θ z p k) := by
  have h1 : Measurable (fun z : DoubleBPASpace N M ↦
      ((z.1 p).1, net.srnJumpMap k (z.1 p).1)) :=
    (measurable_of_countable fun x : Fin N → ℕ ↦ (x, net.srnJumpMap k x)).comp
      (measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst))
  exact (measurable_sampleCoupledPath_uncurry net θ).comp
    (h1.prodMk ((measurable_pi_apply (p, k)).comp (measurable_fst.comp measurable_snd)))

end JointSpace

section JointEstimators

variable {N M d : ℕ}

/-- First-order auxiliary branch contribution for `(p, k)` on `DoubleBPASpace`. -/
def jointFirstTermValue (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) : ℝ :=
  partialDeriv2 i j (net.propensity k (z.1 p).1) θ *
    ∫ s in ((T : ℝ) - (min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal)..
      ((T : ℝ) - (jumpTime z.1 p).toReal),
      (f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).2 -
        f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).1)

theorem jointFirstTermValue_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) :
    jointFirstTermValue net i j θ f T z p k =
      partialDeriv2 i j (net.propensity k (z.1 p).1) θ *
        ∫ s in ((T : ℝ) - (min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal)..
          ((T : ℝ) - (jumpTime z.1 p).toReal),
          (f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).2 -
            f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).1) := by rfl

/-- Second-order auxiliary branch contribution for `(p, k, fstSide, q, ℓ)` on `DoubleBPASpace`. -/
def jointSecondTermBranchValue (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M)
    (fstSide : Bool) (q : ℕ) (ℓ : Fin M) : ℝ :=
  let ω₁ := jointFirstOrderPath net θ z p k
  let ω₂ := jointSecondOrderPath net θ z p k fstSide q ℓ
  let x := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  (if fstSide then (-1 : ℝ) else 1) *
    partialDeriv i (net.propensity k (z.1 p).1) θ *
    partialDeriv j (net.propensity ℓ x) θ *
    ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
      ∫ s in (jumpTime z.1 p).toReal..
        min ((min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)

theorem jointSecondTermBranchValue_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M)
    (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ =
      let ω₁ := jointFirstOrderPath net θ z p k
      let ω₂ := jointSecondOrderPath net θ z p k fstSide q ℓ
      let x := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
      let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
      (if fstSide then (-1 : ℝ) else 1) *
        partialDeriv i (net.propensity k (z.1 p).1) θ *
        partialDeriv j (net.propensity ℓ x) θ *
        ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
          ∫ s in (jumpTime z.1 p).toReal..
            min ((min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
            (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1) := by rfl

/-- Full unmodulated Double BPA estimator for `S_θ^{(i,j)}(x₀, f, T)` on the single joint space
`DoubleBPASpace`. -/
def doubleBPAEstimator (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M) : ℝ :=
  ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
    ∑ k : Fin M, (jointFirstTermValue net i j θ f T z p k +
      ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
          (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
        ∑ fstSide : Bool, ∑ ℓ : Fin M,
          (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
            jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
      else 0)
  else 0

theorem doubleBPAEstimator_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (z : DoubleBPASpace N M) :
    doubleBPAEstimator net i j θ f T z =
      ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∑ k : Fin M, (jointFirstTermValue net i j θ f T z p k +
          ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
              (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
            ∑ fstSide : Bool, ∑ ℓ : Fin M,
              (jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ +
                jointSecondTermBranchValue net j i θ f T z p k fstSide q ℓ)
          else 0)
      else 0 := by rfl

/-- Full Bernoulli-modulated Algorithm 1 Double BPA estimator for `S_θ^{(i,j)}(x₀, f, T)` on
the single joint probability space `DoubleBPASpace` with normalization constants `(C₁, C₂)`. -/
def bernoulliDoubleBPAEstimator (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ) (z : DoubleBPASpace N M) : ℝ :=
  ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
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
  else 0

theorem bernoulliDoubleBPAEstimator_def (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (C₁ C₂ : ℝ) (z : DoubleBPASpace N M) :
    bernoulliDoubleBPAEstimator net i j θ f T C₁ C₂ z =
      ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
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
      else 0 := by rfl

/-- Total number of active first-order auxiliary process pairs spawned by Algorithm 1 on a
sample `z : DoubleBPASpace N M`. -/
def bernoulliFirstOrderPairCount (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (T : ℝ≥0)
    (C₁ : ℝ) (z : DoubleBPASpace N M) : ℝ :=
  ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
    ∑ k : Fin M, if jointFirstOrderCoin net θ C₁ T z p k then (1 : ℝ) else 0
  else 0

theorem bernoulliFirstOrderPairCount_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (C₁ : ℝ) (z : DoubleBPASpace N M) :
    bernoulliFirstOrderPairCount net θ T C₁ z =
      ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∑ k : Fin M, if jointFirstOrderCoin net θ C₁ T z p k then (1 : ℝ) else 0
      else 0 := by rfl

/-- Total number of active second-order auxiliary process pairs spawned by Algorithm 1 on a
sample `z : DoubleBPASpace N M`. -/
def bernoulliSecondOrderPairCount (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (T : ℝ≥0)
    (C₁ C₂ : ℝ) (z : DoubleBPASpace N M) : ℝ :=
  ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
    ∑ k : Fin M,
      if jointFirstOrderCoin net θ C₁ T z p k then
        ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
            (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
          ∑ fstSide : Bool, ∑ ℓ : Fin M,
            if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then (1 : ℝ) else 0
        else 0
      else 0
  else 0

theorem bernoulliSecondOrderPairCount_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (C₁ C₂ : ℝ) (z : DoubleBPASpace N M) :
    bernoulliSecondOrderPairCount net θ T C₁ C₂ z =
      ∑' p : ℕ, if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∑ k : Fin M,
          if jointFirstOrderCoin net θ C₁ T z p k then
            ∑' q : ℕ, if jumpTime (jointFirstOrderPath net θ z p k) q <
                (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
              ∑ fstSide : Bool, ∑ ℓ : Fin M,
                if jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ then (1 : ℝ) else 0
            else 0
          else 0
      else 0 := by rfl

end JointEstimators

section AELemmasAndMeasurability

variable {N M d : ℕ}

lemma measurable_jointSecondOrderPath (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦
      jointSecondOrderPath net θ z p k fstSide q ℓ) := by
  have hm1 := measurable_jointFirstOrderPath net θ p k
  have hy : Measurable (fun z : DoubleBPASpace N M ↦
      if fstSide then (jointFirstOrderPath net θ z p k q).1.1
      else (jointFirstOrderPath net θ z p k q).1.2) := by
    have hq := (measurable_pi_apply q).comp hm1
    exact (measurable_of_countable fun p_st : (Fin N → ℕ) × (Fin N → ℕ) ↦
      if fstSide then p_st.1 else p_st.2).comp (measurable_fst.comp hq)
  have hpair : Measurable (fun z : DoubleBPASpace N M ↦
      (if fstSide then (jointFirstOrderPath net θ z p k q).1.1
       else (jointFirstOrderPath net θ z p k q).1.2,
       net.srnJumpMap ℓ (if fstSide then (jointFirstOrderPath net θ z p k q).1.1
       else (jointFirstOrderPath net θ z p k q).1.2))) :=
    (measurable_of_countable fun y : Fin N → ℕ ↦ (y, net.srnJumpMap ℓ y)).comp hy
  exact (measurable_sampleCoupledPath_uncurry net θ).comp
    (hpair.prodMk ((measurable_pi_apply (p, k, fstSide, q, ℓ)).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma measurable_jointFirstOrderCoin (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (C₁ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦ jointFirstOrderCoin net θ C₁ T z p k) := by
  have hγ : Measurable (fun ω : MainPath N ↦ firstOrderBernoulliParam net θ C₁ T ω p k) := by
    simp_rw [firstOrderBernoulliParam_def]
    exact measurable_const.min (((measurable_jumpIntervalLen (T : ℝ≥0∞) p).div_const C₁).mul
      ((measurable_of_countable _).comp (measurable_fst.comp (measurable_pi_apply p))))
  exact measurable_bernoulliRealize_uncurry.comp
    ((hγ.comp measurable_fst).prodMk
      ((measurable_pi_apply (p, k)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))

lemma measurable_jointSecondOrderCoin (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (C₂ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦
      jointSecondOrderCoin net θ C₂ T z p k fstSide q ℓ) := by
  have hm1 := measurable_jointFirstOrderPath net θ p k
  have hlen₁ : Measurable (fun z : DoubleBPASpace N M ↦ jumpIntervalLen z.1 T p) :=
    (measurable_jumpIntervalLen (T : ℝ≥0∞) p).comp measurable_fst
  have hrem : Measurable (fun z : DoubleBPASpace N M ↦
      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
      (measurable_const.sub ((measurable_jumpTime p).ennreal_toReal.comp measurable_fst)))
  have hlen₂ : Measurable (fun z : DoubleBPASpace N M ↦
      jumpIntervalLen (jointFirstOrderPath net θ z p k)
        (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) q) := by
    simp_rw [jumpIntervalLen_def]
    exact ((((measurable_jumpTime (q + 1)).comp hm1).min hrem).sub
      (((measurable_jumpTime q).comp hm1).min hrem)).ennreal_toReal
  have hw : Measurable (fun z : DoubleBPASpace N M ↦
      ∑ j : Fin d, |partialDeriv j (net.propensity ℓ
        (if fstSide then (jointFirstOrderPath net θ z p k q).1.1
         else (jointFirstOrderPath net θ z p k q).1.2)) θ|) :=
    (measurable_of_countable (fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦
      ∑ j : Fin d, |partialDeriv j (net.propensity ℓ (if fstSide then s.1 else s.2)) θ|)).comp
      (measurable_fst.comp ((measurable_pi_apply q).comp hm1))
  have hγ : Measurable (fun z : DoubleBPASpace N M ↦
      secondOrderBernoulliParam net θ C₂ T z.1 p
        (jointFirstOrderPath net θ z p k) q ℓ fstSide) := by
    simp_rw [secondOrderBernoulliParam_def]
    exact measurable_const.min (((hlen₁.mul hlen₂).div_const C₂).mul hw)
  exact measurable_bernoulliRealize_uncurry.comp
    (hγ.prodMk ((measurable_pi_apply (p, k, fstSide, q, ℓ)).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma ae_jumpCountAt_main (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀, ∀ t : ℝ≥0, jumpCountAt z.1 t < ⊤ :=
  (MeasureTheory.measurePreserving_fst :
    MeasurePreserving Prod.fst (doubleBPALaw net θ x₀) (net.srnLaw θ x₀)).quasiMeasurePreserving.ae
      (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀)

lemma ae_waiting_pos_main (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀, ∀ p : ℕ, 0 < (z.1 (p + 1)).2 := by
  have h : ∀ᵐ ω ∂net.srnLaw θ x₀, ∀ p : ℕ, 0 < (ω (p + 1)).2 := by
    rw [ReactionNetwork.srnLaw_def]; exact jumpChainLaw_ae_waiting_pos net.srnJumpMap _ x₀
  exact (MeasureTheory.measurePreserving_fst :
    MeasurePreserving Prod.fst (doubleBPALaw net θ x₀)
      (net.srnLaw θ x₀)).quasiMeasurePreserving.ae h

lemma ae_jumpCountAt_firstOrder (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀, ∀ (p : ℕ) (k : Fin M) (t : ℝ≥0),
      jumpCountAt (jointFirstOrderPath net θ z p k) t < ⊤ := by
  refine ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun k ↦ ?_
  let S : Set (CoupledPath N) := {ω₁ | ¬ ∀ n : ℕ, jumpCountAt ω₁ n < ⊤}
  have hmS : MeasurableSet S := by
    have hSeq : S = (⋂ n : ℕ, {ω₁ : CoupledPath N | jumpCountAt ω₁ (n : ℝ≥0) < (⊤ : ℝ≥0∞)})ᶜ := by
      ext ω₁; simp [S]
    rw [hSeq]
    exact MeasurableSet.compl (MeasurableSet.iInter fun n : ℕ ↦
      measurableSet_lt (measurable_uncurry_jumpCountAt.comp
        ((measurable_const (a := (n : ℝ≥0))).prodMk measurable_id)) measurable_const)
  have hnull : doubleBPALaw net θ x₀
      ((fun z : DoubleBPASpace N M ↦ jointFirstOrderPath net θ z p k) ⁻¹' S) = 0 := by
    let T_set : Set (MainPath N × unitInterval × unitInterval) :=
      {q | sampleCoupledPath net θ (q.1 p).1 (net.srnJumpMap k (q.1 p).1) q.2.1 ∈ S}
    have hmT : MeasurableSet T_set :=
      hmS.preimage ((measurable_sampleCoupledPath_uncurry net θ).comp
        (((measurable_of_countable fun x : Fin N → ℕ ↦ (x, net.srnJumpMap k x)).comp
          (measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_snd)))
    have hpre : (fun z : DoubleBPASpace N M ↦ jointFirstOrderPath net θ z p k) ⁻¹' S =
        (fun z : DoubleBPASpace N M ↦ (z.1, z.2.1 (p, k), z.2.2.1 (p, k))) ⁻¹' T_set := rfl
    rw [hpre, (measurePreserving_proj1 net θ x₀ p k).measure_preimage hmT.nullMeasurableSet,
      Measure.prod_apply hmT]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmT)).mpr
      (ae_of_all _ fun ω ↦ ?_)
    have hslice : Prod.mk ω ⁻¹' T_set =
        ((fun u : unitInterval ↦ sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u) ⁻¹'
          S) ×ˢ Set.univ := by
      ext ⟨u, b⟩; simp [T_set]
    dsimp only
    rw [hslice, Measure.prod_prod, ← Measure.map_apply (measurable_sampleCoupledPath _ _ _ _) hmS,
      map_volume_sampleCoupledPath]
    have hae0 : (net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) S = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
        (net.srnJumpMap k (ω p).1)] with ω₁ hω₁ n
      exact hω₁ n
    rw [hae0, zero_mul]; rfl
  have hnat : ∀ᵐ z ∂doubleBPALaw net θ x₀,
      ∀ n : ℕ, jumpCountAt (jointFirstOrderPath net θ z p k) n < ⊤ :=
    ae_iff.mpr hnull
  filter_upwards [hnat] with z hz t
  obtain ⟨m, hm⟩ := jumpCountAt_lt_top_iff.mp (hz ⌈(t : ℝ)⌉₊)
  refine jumpCountAt_lt_top_iff.mpr ⟨m, lt_of_le_of_lt ?_ hm⟩
  exact_mod_cast Nat.le_ceil (t : ℝ)

lemma ae_jumpCountAt_secondOrder (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (x₀ : Fin N → ℕ) :
    ∀ᵐ z ∂doubleBPALaw net θ x₀,
      ∀ (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M) (t : ℝ≥0),
        jumpCountAt (jointSecondOrderPath net θ z p k fstSide q ℓ) t < ⊤ := by
  refine ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun fstSide ↦
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun ℓ ↦ ?_
  let S : Set (CoupledPath N) := {ω₂ | ¬ ∀ n : ℕ, jumpCountAt ω₂ n < ⊤}
  have hmS : MeasurableSet S := by
    have hSeq : S = (⋂ n : ℕ, {ω₂ : CoupledPath N | jumpCountAt ω₂ (n : ℝ≥0) < (⊤ : ℝ≥0∞)})ᶜ := by
      ext ω₂; simp [S]
    rw [hSeq]
    exact MeasurableSet.compl (MeasurableSet.iInter fun n : ℕ ↦
      measurableSet_lt (measurable_uncurry_jumpCountAt.comp
        ((measurable_const (a := (n : ℝ≥0))).prodMk measurable_id)) measurable_const)
  have hnull : doubleBPALaw net θ x₀
      ((fun z : DoubleBPASpace N M ↦ jointSecondOrderPath net θ z p k fstSide q ℓ) ⁻¹' S) = 0 := by
    let getY : MainPath N × unitInterval → Fin N → ℕ := fun r ↦
      let ω₁ := sampleCoupledPath net θ (r.1 p).1 (net.srnJumpMap k (r.1 p).1) r.2
      if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
    have hgetY : Measurable getY := by
      have hm_ω₁ : Measurable (fun r : MainPath N × unitInterval ↦
          sampleCoupledPath net θ (r.1 p).1 (net.srnJumpMap k (r.1 p).1) r.2) :=
        (measurable_sampleCoupledPath_uncurry net θ).comp
          (((measurable_of_countable fun x : Fin N → ℕ ↦ (x, net.srnJumpMap k x)).comp
            (measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst))).prodMk
            measurable_snd)
      exact (measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦
        if fstSide then s.1 else s.2).comp
          (measurable_fst.comp ((measurable_pi_apply q).comp hm_ω₁))
    let T_set : Set (MainPath N × unitInterval × unitInterval × unitInterval × unitInterval) :=
      {r | sampleCoupledPath net θ (getY (r.1, r.2.1))
        (net.srnJumpMap ℓ (getY (r.1, r.2.1))) r.2.2.2.1 ∈ S}
    have hmT : MeasurableSet T_set :=
      hmS.preimage ((measurable_sampleCoupledPath_uncurry net θ).comp
        (((measurable_of_countable fun y : Fin N → ℕ ↦ (y, net.srnJumpMap ℓ y)).comp
          (hgetY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hpre : (fun z : DoubleBPASpace N M ↦ jointSecondOrderPath net θ z p k fstSide q ℓ) ⁻¹' S =
        (fun z : DoubleBPASpace N M ↦
          (z.1, z.2.1 (p, k), z.2.2.1 (p, k),
            z.2.2.2.1 (p, k, fstSide, q, ℓ), z.2.2.2.2 (p, k, fstSide, q, ℓ))) ⁻¹' T_set := rfl
    rw [hpre, (measurePreserving_proj2 net θ x₀ p k fstSide q ℓ).measure_preimage
      hmT.nullMeasurableSet, Measure.prod_apply hmT]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmT)).mpr
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Measure.prod_apply (measurable_prodMk_left hmT)]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (measurable_prodMk_left hmT))).mpr
      (ae_of_all _ fun u₁ ↦ ?_)
    have hslice2 : Prod.mk u₁ ⁻¹' (Prod.mk ω ⁻¹' T_set) =
        Set.univ ×ˢ (((fun u₂ : unitInterval ↦ sampleCoupledPath net θ (getY (ω, u₁))
          (net.srnJumpMap ℓ (getY (ω, u₁))) u₂) ⁻¹' S) ×ˢ Set.univ) := by
      ext ⟨b₁, u₂, b₂⟩; simp [T_set]
    dsimp only
    rw [hslice2, Measure.prod_prod, Measure.prod_prod,
      ← Measure.map_apply (measurable_sampleCoupledPath _ _ _ _) hmS, map_volume_sampleCoupledPath]
    have hae0 : (net.srnSplitCouplingLaw θ (getY (ω, u₁))
        (net.srnJumpMap ℓ (getY (ω, u₁)))) S = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (getY (ω, u₁))
        (net.srnJumpMap ℓ (getY (ω, u₁)))] with ω₂ hω₂ n
      exact hω₂ n
    rw [hae0, zero_mul, mul_zero]; rfl
  have hnat : ∀ᵐ z ∂doubleBPALaw net θ x₀,
      ∀ n : ℕ, jumpCountAt (jointSecondOrderPath net θ z p k fstSide q ℓ) n < ⊤ :=
    ae_iff.mpr hnull
  filter_upwards [hnat] with z hz t
  obtain ⟨m, hm⟩ := jumpCountAt_lt_top_iff.mp (hz ⌈(t : ℝ)⌉₊)
  refine jumpCountAt_lt_top_iff.mpr ⟨m, lt_of_le_of_lt ?_ hm⟩
  exact_mod_cast Nat.le_ceil (t : ℝ)

lemma aestronglyMeasurable_tsum_jumpTime_lt_path {α S : Type*} [MeasurableSpace α]
    [MeasurableSpace S] {P : Measure α} (path : α → ℕ → S × ℝ≥0∞)
    (hpath : Measurable path) (T : α → ℝ≥0) (hTm : Measurable T)
    (hfin : ∀ᵐ z ∂P, jumpCountAt (path z) (T z) < ⊤)
    {g : α → ℕ → ℝ} (hg : ∀ p : ℕ, Measurable (fun z ↦ g z p)) :
    AEStronglyMeasurable (fun z ↦ ∑' p : ℕ,
      if jumpTime (path z) p < (T z : ℝ≥0∞) then g z p else 0) P := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n z ↦ ∑ p ∈ Finset.range n,
      if jumpTime (path z) p < (T z : ℝ≥0∞) then g z p else 0)
    (fun n ↦ (Finset.measurable_sum _ fun p _ ↦ Measurable.ite
      (measurableSet_lt ((measurable_jumpTime p).comp hpath)
        (measurable_coe_nnreal_ennreal.comp hTm))
      (hg p) measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hfin] with z hz
  obtain ⟨K, hK⟩ := exists_range_jumpTime_lt hz
  have hsp : ∀ p ∉ Finset.range (K + 1),
      (if jumpTime (path z) p < (T z : ℝ≥0∞) then g z p else 0) = 0 :=
    fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hK p hp)
  rw [tsum_eq_sum hsp]
  exact tendsto_atTop_of_eventually_const fun n hn ↦ by
    rw [← Finset.sum_subset (Finset.range_mono hn) fun p _ hp ↦ hsp p hp]

lemma lintegral_ite_bernoulliRealize_div {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {a : ℝ≥0∞} (ha0 : γ = 0 → a = 0) :
    ∫⁻ u : unitInterval, (if bernoulliRealize γ u then a / ENNReal.ofReal γ else 0)
      ∂volume = a := by
  let φ : Bool → ℝ≥0∞ := fun b ↦ if b then a / ENNReal.ofReal γ else 0
  have hind : (fun u : unitInterval ↦ if bernoulliRealize γ u then a / ENNReal.ofReal γ else 0) =
      fun u ↦ φ (bernoulliRealize γ u) := rfl
  rw [hind, ← lintegral_map (measurable_of_finite φ) (measurable_bernoulliRealize γ),
    map_volume_bernoulliRealize hγ0 hγ1, lintegral_fintype, Fintype.sum_bool]
  simp only [φ, ↓reduceIte, Bool.false_eq_true, zero_mul, add_zero,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    bernoulliThinPMF_true, min_eq_left hγ1]
  rcases hγ0.eq_or_lt with rfl | hpos
  · simp [ha0 rfl]
  · change a / ENNReal.ofReal γ * ENNReal.ofReal γ = a
    exact ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

lemma integral_bernoulliRealize_ht {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {v : ℝ} (hv0 : γ = 0 → v = 0) :
    ∫ u : unitInterval, (if bernoulliRealize γ u then v / γ else 0) ∂volume = v := by
  let φ : Bool → ℝ := fun b ↦ if b then v / γ else 0
  have hind : (fun u : unitInterval ↦ if bernoulliRealize γ u then v / γ else 0) =
      fun u ↦ φ (bernoulliRealize γ u) := rfl
  rw [hind, ← integral_map (measurable_bernoulliRealize γ).aemeasurable
      (measurable_of_finite φ).aestronglyMeasurable, map_volume_bernoulliRealize hγ0 hγ1]
  rcases hγ0.eq_or_lt with rfl | hpos
  · simp [φ, hv0 rfl]
  · exact integral_bernoulliThinPMF_div hpos hγ1 v

end AELemmasAndMeasurability

section IntegrabilityAndUnbiasedness

variable {N M d : ℕ}

private local instance instSigmaFiniteSrnSplitCouplingLawJoint {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SigmaFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  exact @IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance

private local instance instSFiniteSrnSplitCouplingLawJoint {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instSigmaFiniteSrnSplitCouplingLawJoint net θ x₁ x₂
  exact inferInstance

lemma jumpIntervalLen_eq_sub_local {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0} {l : ℕ}
    (hl : jumpTime ω l < (T : ℝ≥0∞)) :
    jumpIntervalLen ω T l = (min (jumpTime ω (l + 1)) T).toReal - (jumpTime ω l).toReal := by
  rw [jumpIntervalLen_def, min_eq_left hl.le, ENNReal.toReal_sub_of_le
    (le_min (monotone_jumpTime ω (Nat.le_succ l)) hl.le)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ (T : ℝ≥0∞)))]

lemma jumpIntervalLen_eq_zero_of_sub_local {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    {l : ℕ} (hl : jumpTime ω l < (T : ℝ≥0∞)) (h0 : jumpIntervalLen ω T l = 0) :
    (min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal = (jumpTime ω l).toReal := by
  rw [jumpIntervalLen_def] at h0
  have hsub0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
    (ENNReal.sub_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)))
  rw [le_antisymm (tsub_eq_zero_iff_le.mp hsub0)
    (min_le_min_right _ (monotone_jumpTime ω (Nat.le_succ l))), min_eq_left hl.le]

lemma satisfiesPropensityRegularityOn_swap_local (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {i j : Fin d}
    (hreg : net.SatisfiesPropensityRegularityOn U i j) :
    net.SatisfiesPropensityRegularityOn U j i := by
  obtain ⟨hc3, hpi, hpj, hpij⟩ := (ReactionNetwork.satisfiesPropensityRegularityOn_def
    net U i j).mp hreg
  rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]; refine ⟨hc3, hpj, hpi, fun k ↦ ?_⟩
  obtain ⟨C, hC, r, hr, hbd⟩ := hpij k
  exact ⟨C, hC, r, hr, fun x ξ hξ ↦ by
    rw [partialDeriv2_comm_of_contDiffOn hU ((hc3 k x).of_le (m := 2) (by norm_num)) hξ j i]
    exact hbd x ξ hξ⟩

lemma pairPopLyapunov_srnJumpMap_le (net : ReactionNetwork N M d) (m : ℕ)
    (k : Fin M) (x : Fin N → ℕ) :
    pairPopLyapunov m (x, net.srnJumpMap k x) ≤
      (1 + (1 + (net.maxStoichNorm : ℝ)) ^ m) * popLyapunov m x := by
  have h1 : 1 + (stateNorm (net.srnJumpMap k x) : ℝ) ≤
      (1 + (net.maxStoichNorm : ℝ)) * (1 + (stateNorm x : ℝ)) := by
    have hcast : (stateNorm (net.srnJumpMap k x) : ℝ) ≤
        (stateNorm x : ℝ) + (net.maxStoichNorm : ℝ) := by
      exact_mod_cast net.stateNorm_srnJumpMap_le k x
    nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x), Nat.cast_nonneg (α := ℝ) net.maxStoichNorm]
  have hpow : popLyapunov m (net.srnJumpMap k x) ≤
      (1 + (net.maxStoichNorm : ℝ)) ^ m * popLyapunov m x := by
    simpa only [popLyapunov_apply, mul_pow] using pow_le_pow_left₀ (by positivity) h1 m
  rw [pairPopLyapunov_apply]; dsimp only; rw [add_mul, one_mul]
  linarith [hpow]

private lemma lintegral_srnSplitCoupling_abs_sub_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    {f : (Fin N → ℕ) → ℝ} {Kf c₁ : ℝ} (hKf : 0 ≤ Kf) (hc₁ : 0 ≤ c₁) {mf : ℕ}
    (hbd : ∀ x, |f x| ≤ Kf * popLyapunov mf x)
    (hmom : ∀ (t : ℝ≥0) (x₁ x₂ : Fin N → ℕ),
      ∫ ω, pairPopLyapunov mf (jumpProcess ω t) ∂net.srnSplitCouplingLaw θ x₁ x₂ ≤
        Real.exp (c₁ * (t : ℝ)) * pairPopLyapunov mf (x₁, x₂))
    {T : ℝ≥0} {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ (T : ℝ)) (x₁ x₂ : Fin N → ℕ) :
    (∫⁻ ω, ENNReal.ofReal |f (jumpProcess ω s.toNNReal).2 - f (jumpProcess ω s.toNNReal).1|
      ∂net.srnSplitCouplingLaw θ x₁ x₂) ≤
      ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov mf (x₁, x₂)) := by
  have hle (ω : CoupledPath N) :
      ENNReal.ofReal |f (jumpProcess ω s.toNNReal).2 - f (jumpProcess ω s.toNNReal).1| ≤
        ENNReal.ofReal (2 * Kf * pairPopLyapunov mf (jumpProcess ω s.toNNReal)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : popLyapunov mf (jumpProcess ω s.toNNReal).1 ≤
        pairPopLyapunov mf (jumpProcess ω s.toNNReal) := by
      simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_right (popLyapunov_nonneg _ _)
    have h2 : popLyapunov mf (jumpProcess ω s.toNNReal).2 ≤
        pairPopLyapunov mf (jumpProcess ω s.toNNReal) := by
      simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_left (popLyapunov_nonneg _ _)
    linarith [abs_sub (f (jumpProcess ω s.toNNReal).2) (f (jumpProcess ω s.toNNReal).1),
      hbd (jumpProcess ω s.toNNReal).1, hbd (jumpProcess ω s.toNNReal).2,
      mul_le_mul_of_nonneg_left h1 hKf, mul_le_mul_of_nonneg_left h2 hKf]
  refine (lintegral_mono hle).trans ?_
  have hint := (integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ mf s.toNNReal x₁ x₂).const_mul
    (2 * Kf)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦
    mul_nonneg (by positivity) (pairPopLyapunov_nonneg _ _)), integral_const_mul]
  have hs_le : (s.toNNReal : ℝ) ≤ (T : ℝ) := by rw [Real.coe_toNNReal s hs0]; exact hsT
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 * Kf) * ∫ ω, pairPopLyapunov mf (jumpProcess ω s.toNNReal)
        ∂net.srnSplitCouplingLaw θ x₁ x₂
      ≤ (2 * Kf) * (Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov mf (x₁, x₂)) :=
        mul_le_mul_of_nonneg_left ((hmom s.toNNReal x₁ x₂).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hc₁))
            (pairPopLyapunov_nonneg _ _))) (by positivity)
    _ = 2 * Kf * Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov mf (x₁, x₂) := by ring

lemma lintegral_trajectory_popLyapunov_lt_top (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m (jumpProcess ω s.toNNReal))
      ∂net.srnLaw θ x₀ < ⊤ := by
  obtain ⟨c, hc, hmom⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn m
  have hint := (ReactionNetwork.trajectory_integral_fubini_of_lyapunov (t := T)
    (G := fun _ y ↦ popLyapunov m y)
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ m · x₀)
    (hmom θ hθ · x₀) hc (fun _ ↦ measurable_const) zero_le_one fun _ _ y ↦ by
      rw [one_mul, abs_of_nonneg (popLyapunov_nonneg m y)]).2.1
  have hnn : ∀ ω : MainPath N,
      0 ≤ ∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m (jumpProcess ω s.toNNReal) := fun _ ↦
    intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ popLyapunov_nonneg _ _
  have heq : (fun ω : MainPath N ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..(T : ℝ),
      popLyapunov m (jumpProcess ω s.toNNReal))) = fun ω ↦
      ‖∫ s in (0 : ℝ)..(T : ℝ), popLyapunov m (jumpProcess ω s.toNNReal)‖ₑ := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω)]
  rw [heq]; exact hint.2

lemma integrable_tsum_of_ae_finite {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {F : ι → α → ℝ} (hm : ∀ i, Measurable (F i))
    (hbnd : (∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ) < ⊤)
    (hae : ∀ᵐ x ∂μ, Set.Finite {i | F i x ≠ 0}) :
    Integrable (fun x ↦ ∑' i, F i x) μ ∧ (∀ i, Integrable (F i) μ) ∧
      ∫ x, (∑' i, F i x) ∂μ = ∑' i, ∫ x, F i x ∂μ := by
  have haesm : ∀ i, AEStronglyMeasurable (F i) μ := fun i ↦ (hm i).aestronglyMeasurable
  have hint : Integrable (fun x ↦ ∑' i, F i x) μ := by
    refine ⟨AEStronglyMeasurable.tsum haesm, ?_⟩
    have hae_le : ∀ᵐ x ∂μ, ‖∑' i, F i x‖ₑ ≤ ∑' i, ‖F i x‖ₑ := by
      filter_upwards [hae] with x hx
      let S := hx.toFinset
      have h0 : ∀ i ∉ S, F i x = 0 := fun i hi ↦ not_not.mp fun hne ↦ hi (hx.mem_toFinset.mpr hne)
      rw [tsum_eq_sum h0, tsum_eq_sum (fun i hi ↦ by simp [h0 i hi])]
      exact eNorm_sum_le S (fun i ↦ F i x)
    calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono_ae hae_le
      _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i ↦ (haesm i).eNorm
      _ < ⊤ := hbnd
  exact ⟨hint, fun i ↦ ⟨haesm i, lt_of_le_of_lt (le_tsum (fun j ↦ ∫⁻ x, ‖F j x‖ₑ ∂μ) i) hbnd⟩,
    integral_tsum haesm hbnd.ne⟩

lemma measurable_jointFirstTermValue_ite (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦
      if jumpTime z.1 p < (T : ℝ≥0∞) then jointFirstTermValue net i j θ f T z p k else 0) := by
  let a : DoubleBPASpace N M → ℝ :=
    fun z ↦ (T : ℝ) - (min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal
  let b : DoubleBPASpace N M → ℝ := fun z ↦ (T : ℝ) - (jumpTime z.1 p).toReal
  have hm_a : Measurable a := measurable_const.sub
    ((((measurable_jumpTime (p + 1)).comp measurable_fst).min measurable_const).ennreal_toReal)
  have hm_b : Measurable b :=
    measurable_const.sub ((measurable_jumpTime p).ennreal_toReal.comp measurable_fst)
  have hm_hp : MeasurableSet {z : DoubleBPASpace N M | jumpTime z.1 p < (T : ℝ≥0∞)} :=
    measurableSet_lt ((measurable_jumpTime p).comp measurable_fst) measurable_const
  let F : DoubleBPASpace N M × ℝ → ℝ := fun q ↦
    if jumpTime q.1.1 p < (T : ℝ≥0∞) ∧ a q.1 < q.2 ∧ q.2 ≤ b q.1 then
      f (jumpProcess (jointFirstOrderPath net θ q.1 p k) q.2.toNNReal).2 -
        f (jumpProcess (jointFirstOrderPath net θ q.1 p k) q.2.toNNReal).1
    else 0
  have hF : Measurable F := by
    have hjp : Measurable (fun q : DoubleBPASpace N M × ℝ ↦
        jumpProcess (jointFirstOrderPath net θ q.1 p k) q.2.toNNReal) :=
      measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk
          ((measurable_jointFirstOrderPath net θ p k).comp measurable_fst))
    have hset : MeasurableSet {q : DoubleBPASpace N M × ℝ |
        jumpTime q.1.1 p < (T : ℝ≥0∞) ∧ a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
      (hm_hp.preimage measurable_fst).inter
        ((measurableSet_lt (hm_a.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd (hm_b.comp measurable_fst)))
    exact Measurable.ite hset
      ((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦ f s.2 - f s.1).comp hjp)
      measurable_const
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hI_meas : Measurable (fun z : DoubleBPASpace N M ↦ ∫ s, F (z, s) ∂μT) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hI_eq : ∀ z : DoubleBPASpace N M, (∫ s, F (z, s) ∂μT) =
      if jumpTime z.1 p < (T : ℝ≥0∞) then
        ∫ s in a z..b z,
          (f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).2 -
            f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).1)
      else 0 := fun z ↦ by
    by_cases hp : jumpTime z.1 p < (T : ℝ≥0∞)
    · have ha0 : 0 ≤ a z :=
        sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _))
      have hab : a z ≤ b z := sub_le_sub_left (ENNReal.toReal_mono (ne_top_of_le_ne_top
        ENNReal.coe_ne_top (min_le_right _ _)) (le_min (monotone_jumpTime z.1 (Nat.le_succ p))
        hp.le)) _
      have hbT : b z ≤ (T : ℝ) := sub_le_self _ ENNReal.toReal_nonneg
      have hsub : Set.Ioc (a z) (b z) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) := fun s hs ↦
        ⟨ha0.trans_lt hs.1, hs.2.trans hbT⟩
      have hF_eq : (fun s ↦ F (z, s)) = Set.indicator (Set.Ioc (a z) (b z)) (fun s ↦
          f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).2 -
            f (jumpProcess (jointFirstOrderPath net θ z p k) s.toNNReal).1) := by
        ext s; by_cases hs : s ∈ Set.Ioc (a z) (b z)
        · have hs' : a z < s ∧ s ≤ b z := hs
          simp only [Set.indicator_of_mem hs, F, hp, true_and, hs', ↓reduceIte]
        · have hns : ¬ (a z < s ∧ s ≤ b z) := hs
          simp only [Set.indicator_of_notMem hs, F, hp, true_and, hns, ↓reduceIte]
      rw [hF_eq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub,
        ← intervalIntegral.integral_of_le hab, ite_eq_left hp]
    · simp [F, hp]
  have hm_coeff : Measurable (fun z : DoubleBPASpace N M ↦
      partialDeriv2 i j (net.propensity k (z.1 p).1) θ) :=
    (measurable_of_countable fun x : Fin N → ℕ ↦
      partialDeriv2 i j (net.propensity k x) θ).comp
      (measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst))
  have heq : (fun z : DoubleBPASpace N M ↦
      if jumpTime z.1 p < (T : ℝ≥0∞) then jointFirstTermValue net i j θ f T z p k else 0) =
      fun z ↦ partialDeriv2 i j (net.propensity k (z.1 p).1) θ * ∫ s, F (z, s) ∂μT := by
    ext z; rw [hI_eq z]; by_cases hp : jumpTime z.1 p < (T : ℝ≥0∞)
    · simp [hp, jointFirstTermValue_def, a, b]
    · simp [hp]
  rw [heq]; exact hm_coeff.mul hI_meas

lemma measurable_jointSecondTermBranchValue_ite (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) (fstSide : Bool)
    (q : ℕ) (ℓ : Fin M) :
    Measurable (fun z : DoubleBPASpace N M ↦
      if jumpTime z.1 p < (T : ℝ≥0∞) ∧
          jumpTime (jointFirstOrderPath net θ z p k) q <
            (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞) then
        jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ
      else 0) := by
  let ω₁ (z : DoubleBPASpace N M) := jointFirstOrderPath net θ z p k
  let rem (z : DoubleBPASpace N M) : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  let a₁ (z : DoubleBPASpace N M) : ℝ := (jumpTime z.1 p).toReal
  let b₁ (z : DoubleBPASpace N M) : ℝ := (min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal
  let a₂ (z : DoubleBPASpace N M) : ℝ := (jumpTime (ω₁ z) q).toReal
  let b₂ (z : DoubleBPASpace N M) : ℝ := (min (jumpTime (ω₁ z) (q + 1)) (rem z)).toReal
  have hm₁ : Measurable ω₁ := measurable_jointFirstOrderPath net θ p k
  have hm_rem : Measurable rem := measurable_coe_nnreal_ennreal.comp
    (measurable_real_toNNReal.comp
      (measurable_const.sub ((measurable_jumpTime p).ennreal_toReal.comp measurable_fst)))
  have hm_a₁ : Measurable a₁ := (measurable_jumpTime p).ennreal_toReal.comp measurable_fst
  have hm_b₁ : Measurable b₁ :=
    (((measurable_jumpTime (p + 1)).comp measurable_fst).min measurable_const).ennreal_toReal
  have hm_a₂ : Measurable a₂ := ((measurable_jumpTime q).comp hm₁).ennreal_toReal
  have hm_b₂ : Measurable b₂ :=
    ((((measurable_jumpTime (q + 1)).comp hm₁).min hm_rem).ennreal_toReal)
  have hm_hp : MeasurableSet {z : DoubleBPASpace N M | jumpTime z.1 p < (T : ℝ≥0∞)} :=
    measurableSet_lt ((measurable_jumpTime p).comp measurable_fst) measurable_const
  have hm_hq : MeasurableSet {z : DoubleBPASpace N M | jumpTime (ω₁ z) q < rem z} :=
    measurableSet_lt ((measurable_jumpTime q).comp hm₁) hm_rem
  let G : (DoubleBPASpace N M × ℝ) × ℝ → ℝ := fun r ↦
    if (jumpTime r.1.1.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ r.1.1) q < rem r.1.1) ∧
        (a₂ r.1.1 < r.1.2 ∧ r.1.2 ≤ b₂ r.1.1) ∧
        (a₁ r.1.1 < r.2 ∧ r.2 ≤ min (b₁ r.1.1) ((T : ℝ) - r.1.2)) then
      f (jumpProcess (jointSecondOrderPath net θ r.1.1 p k fstSide q ℓ)
          ((T : ℝ) - r.2 - r.1.2).toNNReal).2 -
        f (jumpProcess (jointSecondOrderPath net θ r.1.1 p k fstSide q ℓ)
          ((T : ℝ) - r.2 - r.1.2).toNNReal).1
    else 0
  have hG : Measurable G := by
    have hjp : Measurable (fun r : (DoubleBPASpace N M × ℝ) × ℝ ↦
        jumpProcess (jointSecondOrderPath net θ r.1.1 p k fstSide q ℓ)
          ((T : ℝ) - r.2 - r.1.2).toNNReal) :=
      measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp
            ((measurable_const.sub measurable_snd).sub (measurable_snd.comp measurable_fst))).prodMk
          ((measurable_jointSecondOrderPath net θ p k fstSide q ℓ).comp
            (measurable_fst.comp measurable_fst)))
    have hz_fn : Measurable (fun r : (DoubleBPASpace N M × ℝ) × ℝ ↦ r.1.1) :=
      measurable_fst.comp measurable_fst
    have hset : MeasurableSet {r : (DoubleBPASpace N M × ℝ) × ℝ |
        (jumpTime r.1.1.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ r.1.1) q < rem r.1.1) ∧
        (a₂ r.1.1 < r.1.2 ∧ r.1.2 ≤ b₂ r.1.1) ∧
        (a₁ r.1.1 < r.2 ∧ r.2 ≤ min (b₁ r.1.1) ((T : ℝ) - r.1.2))} :=
      ((hm_hp.preimage hz_fn).inter (hm_hq.preimage hz_fn)).inter
        (((measurableSet_lt (hm_a₂.comp hz_fn) (measurable_snd.comp measurable_fst)).inter
            (measurableSet_le (measurable_snd.comp measurable_fst) (hm_b₂.comp hz_fn))).inter
          ((measurableSet_lt (hm_a₁.comp hz_fn) measurable_snd).inter
            (measurableSet_le measurable_snd
              ((hm_b₁.comp hz_fn).min
                (measurable_const.sub (measurable_snd.comp measurable_fst))))))
    exact Measurable.ite hset
      ((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦ f s.2 - f s.1).comp hjp)
      measurable_const
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hH_meas : Measurable (fun zu : DoubleBPASpace N M × ℝ ↦ ∫ s, G (zu, s) ∂μT) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have hI_meas : Measurable (fun z : DoubleBPASpace N M ↦ ∫ u, (∫ s, G ((z, u), s) ∂μT) ∂μT) :=
    hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hI_eq : ∀ z : DoubleBPASpace N M, (∫ u, (∫ s, G ((z, u), s) ∂μT) ∂μT) =
      if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ z) q < rem z then
        ∫ u in a₂ z..b₂ z, ∫ s in a₁ z..min (b₁ z) ((T : ℝ) - u),
          (f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
              ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
              ((T : ℝ) - s - u).toNNReal).1)
      else 0 := fun z ↦ by
    by_cases hcond : jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ z) q < rem z
    · rcases hcond with ⟨hp, hq⟩
      have ha₁ : 0 ≤ a₁ z := ENNReal.toReal_nonneg
      have hb₁_le : b₁ z ≤ (T : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
      have ha₁_le_b₁ : a₁ z ≤ b₁ z := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
        (min_le_right _ _)) (le_min (monotone_jumpTime z.1 (Nat.le_succ p)) hp.le)
      have hrem_nn : 0 ≤ (T : ℝ) - a₁ z := sub_nonneg.mpr (ha₁_le_b₁.trans hb₁_le)
      have hrem_coe : (rem z).toReal = (T : ℝ) - a₁ z := by
        simp [rem, a₁, Real.coe_toNNReal _ hrem_nn]
      have ha₂ : 0 ≤ a₂ z := ENNReal.toReal_nonneg
      have ha₂_le_b₂ : a₂ z ≤ b₂ z := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
        (min_le_right _ _)) (le_min (monotone_jumpTime (ω₁ z) (Nat.le_succ q)) hq.le)
      have hb₂_le : b₂ z ≤ (T : ℝ) - a₁ z :=
        (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq hrem_coe
      have hsub_u : Set.Ioc (a₂ z) (b₂ z) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) := fun u hu ↦
        ⟨ha₂.trans_lt hu.1, hu.2.trans (hb₂_le.trans (sub_le_self _ ha₁))⟩
      have h_inner (u : ℝ) : (∫ s, G ((z, u), s) ∂μT) =
          Set.indicator (Set.Ioc (a₂ z) (b₂ z)) (fun u ↦
            ∫ s in a₁ z..min (b₁ z) ((T : ℝ) - u),
              (f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
                  ((T : ℝ) - s - u).toNNReal).2 -
                f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
                  ((T : ℝ) - s - u).toNNReal).1)) u := by
        by_cases hu : u ∈ Set.Ioc (a₂ z) (b₂ z)
        · have hmin_ge : a₁ z ≤ min (b₁ z) ((T : ℝ) - u) :=
            le_min ha₁_le_b₁ (by linarith [hu.2, hb₂_le])
          have hmin_le : min (b₁ z) ((T : ℝ) - u) ≤ (T : ℝ) := (min_le_left _ _).trans hb₁_le
          have hsub_s : Set.Ioc (a₁ z) (min (b₁ z) ((T : ℝ) - u)) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) :=
            fun s hs ↦ ⟨ha₁.trans_lt hs.1, hs.2.trans hmin_le⟩
          have hG_eq : (fun s ↦ G ((z, u), s)) = Set.indicator
              (Set.Ioc (a₁ z) (min (b₁ z) ((T : ℝ) - u))) (fun s ↦
                f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
                    ((T : ℝ) - s - u).toNNReal).2 -
                  f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
                    ((T : ℝ) - s - u).toNNReal).1) := by
            ext s; by_cases hs : s ∈ Set.Ioc (a₁ z) (min (b₁ z) ((T : ℝ) - u))
            · have hs' : a₁ z < s ∧ s ≤ min (b₁ z) ((T : ℝ) - u) := hs
              simp only [Set.indicator_of_mem hs, G, hp, hq, hu.1, hu.2, hs', and_self, ↓reduceIte]
            · have hns : ¬ (a₁ z < s ∧ s ≤ min (b₁ z) ((T : ℝ) - u)) := hs
              simp only [Set.indicator_of_notMem hs, G, hp, hq, hu.1, hu.2, true_and, hns,
                and_false, ↓reduceIte]
          rw [hG_eq, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict_of_subset hsub_s,
            ← intervalIntegral.integral_of_le hmin_ge, Set.indicator_of_mem hu]
        · have hnu : ¬ (a₂ z < u ∧ u ≤ b₂ z) := hu
          have hG0 : ∀ s, G ((z, u), s) = 0 := fun s ↦ by
            simp only [G, hp, hq, true_and, hnu, false_and, ↓reduceIte]
          simp [hG0, hu]
      simp_rw [h_inner]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub_u,
        ← intervalIntegral.integral_of_le ha₂_le_b₂, ite_eq_left ⟨hp, hq⟩]
    · have hG0 : ∀ u s, G ((z, u), s) = 0 := fun u s ↦ by
        simp only [G, hcond, false_and, ↓reduceIte]
      simp [hG0, hcond]
  have hm_coeff : Measurable (fun z : DoubleBPASpace N M ↦
      (if fstSide then (-1 : ℝ) else 1) *
        partialDeriv i (net.propensity k (z.1 p).1) θ *
        partialDeriv j (net.propensity ℓ (if fstSide then (ω₁ z q).1.1 else (ω₁ z q).1.2)) θ) :=
    (measurable_const.mul ((measurable_of_countable fun x : Fin N → ℕ ↦
      partialDeriv i (net.propensity k x) θ).comp
      (measurable_fst.comp ((measurable_pi_apply p).comp measurable_fst)))).mul
      ((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦
        partialDeriv j (net.propensity ℓ (if fstSide then s.1 else s.2)) θ).comp
        (measurable_fst.comp ((measurable_pi_apply q).comp hm₁)))
  have heq : (fun z : DoubleBPASpace N M ↦
      if jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ z) q < rem z then
        jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ else 0) =
      fun z ↦ ((if fstSide then (-1 : ℝ) else 1) *
        partialDeriv i (net.propensity k (z.1 p).1) θ *
        partialDeriv j (net.propensity ℓ (if fstSide then (ω₁ z q).1.1 else (ω₁ z q).1.2)) θ) *
          ∫ u, (∫ s, G ((z, u), s) ∂μT) ∂μT := by
    ext z; rw [hI_eq z]
    by_cases hcond : jumpTime z.1 p < (T : ℝ≥0∞) ∧ jumpTime (ω₁ z) q < rem z
    · simp [hcond, jointSecondTermBranchValue_def, ω₁, rem, a₁, b₁, a₂, b₂]
    · simp [hcond]
  rw [heq]; exact hm_coeff.mul hI_meas

lemma jointFirstTermValue_eq_zero_of_gamma1 (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (hp : jumpTime z.1 p < (T : ℝ≥0∞))
    (hγ : firstOrderBernoulliParam net θ C₁ T z.1 p k = 0) :
    jointFirstTermValue net i j θ f T z p k = 0 := by
  rw [firstOrderBernoulliParam_def] at hγ
  rcases min_eq_iff.mp hγ with ⟨h1, _⟩ | ⟨hprod, _⟩
  · linarith
  · rcases mul_eq_zero.mp hprod with hdiv | hsum
    · have h0 := jumpIntervalLen_eq_zero_of_sub_local hp
        (div_eq_zero_iff.mp hdiv |>.resolve_right hC₁.ne')
      rw [jointFirstTermValue_def, h0, intervalIntegral.integral_same, mul_zero]
    · have ha : 0 ≤ ∑ i' : Fin d, 2 * |partialDeriv i' (net.propensity k (z.1 p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hb_nn : 0 ≤ ∑ i' : Fin d, ∑ j' : Fin d,
          |partialDeriv2 i' j' (net.propensity k (z.1 p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hb0 : ∑ i' : Fin d, ∑ j' : Fin d,
          |partialDeriv2 i' j' (net.propensity k (z.1 p).1) θ| = 0 := by
        rw [firstOrderWeight_def] at hsum; linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp hb0 i (Finset.mem_univ i)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi0 j
        (Finset.mem_univ j)
      rw [jointFirstTermValue_def, abs_eq_zero.mp hij0, zero_mul]

private lemma jointSecondTermBranchValue_eq_zero_of_len1 (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (hp : jumpTime z.1 p < (T : ℝ≥0∞))
    (hq : jumpTime (jointFirstOrderPath net θ z p k) q <
      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞))
    (hδp : jumpIntervalLen z.1 T p = 0) :
    jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ = 0 := by
  have heq := jumpIntervalLen_eq_zero_of_sub_local hp hδp
  let ω₁ := jointFirstOrderPath net θ z p k
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞)
  have hs0 : ∀ u ∈ Set.uIcc (jumpTime ω₁ q).toReal (min (jumpTime ω₁ (q + 1)) rem).toReal,
      ∫ s in (jumpTime z.1 p).toReal..min ((min (jumpTime z.1 (p + 1)) (T : ℝ≥0∞)).toReal)
        ((T : ℝ) - u),
        (f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
            ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess (jointSecondOrderPath net θ z p k fstSide q ℓ)
            ((T : ℝ) - s - u).toNNReal).1) = 0 := fun u hu ↦ by
    have hab := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
      (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
    rw [Set.uIcc_of_le hab] at hu
    have hrem_nn : 0 ≤ (T : ℝ) - (jumpTime z.1 p).toReal := sub_nonneg.mpr
      ((ENNReal.toReal_mono ENNReal.coe_ne_top hp.le).trans_eq (ENNReal.coe_toReal T))
    have hrem_le : (min (jumpTime ω₁ (q + 1)) rem).toReal ≤ (T : ℝ) - (jumpTime z.1 p).toReal :=
      (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ rem)).trans_eq
        (by simpa only [rem, ENNReal.coe_toReal] using Real.coe_toNNReal _ hrem_nn)
    rw [heq, min_eq_left (by linarith [hu.2, hrem_le]), intervalIntegral.integral_same]
  simp only [jointSecondTermBranchValue_def]
  rw [intervalIntegral.integral_congr hs0, intervalIntegral.integral_zero, mul_zero]

lemma jointSecondTermBranchValue_eq_zero_of_gamma1 (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (hp : jumpTime z.1 p < (T : ℝ≥0∞))
    (hq : jumpTime (jointFirstOrderPath net θ z p k) q <
      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞))
    (hγ : firstOrderBernoulliParam net θ C₁ T z.1 p k = 0) :
    jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ = 0 := by
  rw [firstOrderBernoulliParam_def] at hγ
  rcases min_eq_iff.mp hγ with ⟨h1, _⟩ | ⟨hprod, _⟩
  · linarith
  · rcases mul_eq_zero.mp hprod with hdiv | hsum
    · exact jointSecondTermBranchValue_eq_zero_of_len1 net i j θ f T z p k fstSide q ℓ hp hq
        (div_eq_zero_iff.mp hdiv |>.resolve_right hC₁.ne')
    · have ha_nn : 0 ≤ ∑ i' : Fin d, 2 * |partialDeriv i' (net.propensity k (z.1 p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hb_nn : 0 ≤ ∑ i' : Fin d, ∑ j' : Fin d,
          |partialDeriv2 i' j' (net.propensity k (z.1 p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ha0 : ∑ i' : Fin d, 2 * |partialDeriv i' (net.propensity k (z.1 p).1) θ| = 0 := by
        rw [firstOrderWeight_def] at hsum; linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp ha0 i
        (Finset.mem_univ i)
      have hdi0 : partialDeriv i (net.propensity k (z.1 p).1) θ = 0 := by
        rw [mul_eq_zero, abs_eq_zero] at hi0; exact hi0.resolve_left two_ne_zero
      simp only [jointSecondTermBranchValue_def, hdi0, mul_zero, zero_mul]

lemma jointSecondTermBranchValue_eq_zero_of_gamma2 (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) (T : ℝ≥0)
    (z : DoubleBPASpace N M) (p : ℕ) (k : Fin M) (fstSide : Bool) (q : ℕ) (ℓ : Fin M)
    (hp : jumpTime z.1 p < (T : ℝ≥0∞))
    (hq : jumpTime (jointFirstOrderPath net θ z p k) q <
      (((T : ℝ) - (jumpTime z.1 p).toReal).toNNReal : ℝ≥0∞))
    (hγ : secondOrderBernoulliParam net θ C₂ T z.1 p (jointFirstOrderPath net θ z p k) q ℓ fstSide
      = 0) :
    jointSecondTermBranchValue net i j θ f T z p k fstSide q ℓ = 0 := by
  rw [secondOrderBernoulliParam_def] at hγ
  rcases min_eq_iff.mp hγ with ⟨h1, _⟩ | ⟨hprod, _⟩
  · linarith
  · rcases mul_eq_zero.mp hprod with hdiv | hsum
    · rcases mul_eq_zero.mp (div_eq_zero_iff.mp hdiv |>.resolve_right hC₂.ne') with hδp | hδq
      · exact jointSecondTermBranchValue_eq_zero_of_len1 net i j θ f T z p k fstSide q ℓ hp hq hδp
      · simp only [jointSecondTermBranchValue_def]
        rw [jumpIntervalLen_eq_zero_of_sub_local hq hδq, intervalIntegral.integral_same, mul_zero]
    · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum j
        (Finset.mem_univ j)
      simp only [jointSecondTermBranchValue_def]
      rw [abs_eq_zero.mp hj0, mul_zero, zero_mul]

lemma lintegral_firstTerm_slice_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (T : ℝ≥0) :
    ∃ K ≥ (0 : ℝ), ∃ m : ℕ, ∀ (ω : MainPath N) (p : ℕ) (k : Fin M),
      jumpTime ω p < (T : ℝ≥0∞) →
      (∫⁻ u₁ : unitInterval,
        ‖let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
         partialDeriv2 i j (net.propensity k (ω p).1) θ *
           ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
             ((T : ℝ) - (jumpTime ω p).toReal),
             (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1)‖ₑ ∂volume) ≤
        ENNReal.ofReal (jumpIntervalLen ω T p * (K * popLyapunov m (ω p).1)) := by
  obtain ⟨Kf, hKf, mf, hbd_f⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c₁, hc₁, hmom₁⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn mf
  obtain ⟨_, _, _, hp2⟩ := (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  obtain ⟨Kp, hKp, mp, hbd_p⟩ := exists_uniform_nat_pow_bound hp2
  let K := Kp * (2 * Kf * Real.exp (c₁ * (T : ℝ)) * (1 + (1 + (net.maxStoichNorm : ℝ)) ^ mf))
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, mp + mf, fun ω p k hp ↦ ?_⟩
  let a := (T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal
  let b := (T : ℝ) - (jumpTime ω p).toReal
  have ha0 : 0 ≤ a := sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _))
  have hab : a ≤ b := sub_le_sub_left (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
    (min_le_right _ _)) (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)) _
  have hbT : b ≤ (T : ℝ) := sub_le_self _ ENNReal.toReal_nonneg
  have hF_m : Measurable (fun q : CoupledPath N × ℝ ↦
      ENNReal.ofReal |f (jumpProcess q.1 q.2.toNNReal).2 - f (jumpProcess q.1 q.2.toNNReal).1|) :=
    ((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦ |f s.2 - f s.1|).comp
      (measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))).ennreal_ofReal
  let φ : CoupledPath N → ℝ≥0∞ := fun ω₁ ↦
    ENNReal.ofReal |partialDeriv2 i j (net.propensity k (ω p).1) θ| *
      ∫⁻ s in Set.Ioc a b,
        ENNReal.ofReal |f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1|
  have hφ_m : Measurable φ := measurable_const.mul (Measurable.lintegral_prod_right' hF_m)
  have hpt : ∀ u₁ : unitInterval,
      ‖let ω₁ := sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁
       partialDeriv2 i j (net.propensity k (ω p).1) θ *
         ∫ s in a..b, (f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1)‖ₑ ≤
      φ (sampleCoupledPath net θ (ω p).1 (net.srnJumpMap k (ω p).1) u₁) := fun u₁ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      intervalIntegral.integral_of_le hab]
    dsimp only [φ]; gcongr
    rw [← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    exact lintegral_congr fun s ↦ Real.eNorm_eq_ofReal_abs _
  refine (lintegral_mono hpt).trans ?_
  rw [← lintegral_map hφ_m (measurable_sampleCoupledPath _ _ _ _), map_volume_sampleCoupledPath]
  dsimp only [φ]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hF_m),
    lintegral_lintegral_swap hF_m.aemeasurable]
  have hI_le : (∫⁻ s in Set.Ioc a b, ∫⁻ ω₁, ENNReal.ofReal
        |f (jumpProcess ω₁ s.toNNReal).2 - f (jumpProcess ω₁ s.toNNReal).1|
        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) ≤
      ENNReal.ofReal (jumpIntervalLen ω T p) * ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
        pairPopLyapunov mf ((ω p).1, net.srnJumpMap k (ω p).1)) := by
    have hba_len : b - a = jumpIntervalLen ω T p := by
      dsimp [a, b]; rw [jumpIntervalLen_eq_sub_local hp]; ring
    calc _ ≤ ∫⁻ _s in Set.Ioc a b, ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
            pairPopLyapunov mf ((ω p).1, net.srnJumpMap k (ω p).1)) :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun s hs ↦
              lintegral_srnSplitCoupling_abs_sub_le net hdyn hθ hKf hc₁ hbd_f (hmom₁ θ hθ)
                (ha0.trans hs.1.le) (hs.2.trans hbT) _ _)
      _ = ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
            pairPopLyapunov mf ((ω p).1, net.srnJumpMap k (ω p).1)) * volume (Set.Ioc a b) := by
          rw [setLIntegral_const]
      _ = _ := by rw [Real.volume_Ioc, mul_comm, hba_len]
  refine (mul_le_mul_right hI_le _).trans ?_
  rw [← ENNReal.ofReal_mul (jumpIntervalLen_nonneg _ _ _),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul : |partialDeriv2 i j (net.propensity k (ω p).1) θ| *
      (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
        pairPopLyapunov mf ((ω p).1, net.srnJumpMap k (ω p).1)) ≤
      K * popLyapunov (mp + mf) (ω p).1 := by
    calc _ ≤ (Kp * popLyapunov mp (ω p).1) *
          (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
            ((1 + (1 + (net.maxStoichNorm : ℝ)) ^ mf) * popLyapunov mf (ω p).1)) :=
          mul_le_mul (hbd_p k (ω p).1 θ hθ)
            (mul_le_mul_of_nonneg_left (pairPopLyapunov_srnJumpMap_le net mf k (ω p).1)
              (by positivity))
            (mul_nonneg (by positivity) (pairPopLyapunov_nonneg _ _))
            (mul_nonneg hKp (popLyapunov_nonneg _ _))
      _ = K * (popLyapunov mp (ω p).1 * popLyapunov mf (ω p).1) := by dsimp [K]; ring
      _ = K * popLyapunov (mp + mf) (ω p).1 := by rw [popLyapunov_mul]
  calc _ = jumpIntervalLen ω T p * (|partialDeriv2 i j (net.propensity k (ω p).1) θ| *
        (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
          pairPopLyapunov mf ((ω p).1, net.srnJumpMap k (ω p).1))) := by ring
    _ ≤ jumpIntervalLen ω T p * (K * popLyapunov (mp + mf) (ω p).1) :=
        mul_le_mul_of_nonneg_left hmul (jumpIntervalLen_nonneg _ _ _)

lemma lintegral_secondTerm_slice_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U) (T : ℝ≥0) :
    ∃ K ≥ (0 : ℝ), ∃ m : ℕ, ∀ (ω : MainPath N) (p : ℕ) (k : Fin M),
      jumpTime ω p < (T : ℝ≥0∞) →
      ∀ (ω₁ : CoupledPath N) (fstSide : Bool) (q : ℕ) (ℓ : Fin M),
      jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) →
      (∫⁻ u₂ : unitInterval,
        ‖let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
         let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
         let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
         (if fstSide then (-1 : ℝ) else 1) *
           partialDeriv i (net.propensity k (ω p).1) θ *
           partialDeriv j (net.propensity ℓ y) θ *
           ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
             ∫ s in (jumpTime ω p).toReal..
               min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
               (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                 f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ∂volume) ≤
        ENNReal.ofReal (jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
          (jumpIntervalLen ω₁ (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) q *
            (K * pairPopLyapunov m (ω₁ q).1))) := by
  obtain ⟨Kf, hKf, mf, hbd_f⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c₁, hc₁, hmom₁⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn mf
  obtain ⟨_, _, hpj, _⟩ := (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  obtain ⟨Kj, hKj, mj, hbd_j⟩ := exists_uniform_nat_pow_bound hpj
  let K := Kj * (2 * Kf * Real.exp (c₁ * (T : ℝ)) * (1 + (1 + (net.maxStoichNorm : ℝ)) ^ mf))
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, mj + mf, fun ω p k hp ω₁ fstSide q ℓ hq ↦ ?_⟩
  let y := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
  let a₁ := (jumpTime ω p).toReal
  let b₁ := (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal
  let a₂ := (jumpTime ω₁ q).toReal
  let b₂ := (min (jumpTime ω₁ (q + 1)) rem).toReal
  have ha₁ : 0 ≤ a₁ := ENNReal.toReal_nonneg
  have ha₁_le_b₁ : a₁ ≤ b₁ := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
    (min_le_right _ _)) (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)
  have hb₁_le : b₁ ≤ (T : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
  have hrem_nn : 0 ≤ (T : ℝ) - a₁ := sub_nonneg.mpr (ha₁_le_b₁.trans hb₁_le)
  have hrem_coe : rem.toReal = (T : ℝ) - a₁ := by simp [rem, a₁, Real.coe_toNNReal _ hrem_nn]
  have ha₂ : 0 ≤ a₂ := ENNReal.toReal_nonneg
  have ha₂_le_b₂ : a₂ ≤ b₂ := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
    (min_le_right _ _)) (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
  have hb₂_le : b₂ ≤ (T : ℝ) - a₁ :=
    (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq hrem_coe
  let c₀ : ℝ≥0∞ := ENNReal.ofReal
    (|partialDeriv i (net.propensity k (ω p).1) θ| * |partialDeriv j (net.propensity ℓ y) θ|)
  let G : CoupledPath N × ℝ × ℝ → ℝ≥0∞ := fun r ↦
    if a₁ < r.2.2 ∧ r.2.2 ≤ min b₁ ((T : ℝ) - r.2.1) then
      ENNReal.ofReal |f (jumpProcess r.1 ((T : ℝ) - r.2.2 - r.2.1).toNNReal).2 -
        f (jumpProcess r.1 ((T : ℝ) - r.2.2 - r.2.1).toNNReal).1|
    else 0
  have hG_m : Measurable G := by
    have hjp : Measurable (fun r : CoupledPath N × ℝ × ℝ ↦
        jumpProcess r.1 ((T : ℝ) - r.2.2 - r.2.1).toNNReal) :=
      measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp
          ((measurable_const.sub (measurable_snd.comp measurable_snd)).sub
            (measurable_fst.comp measurable_snd))).prodMk measurable_fst)
    have hset : MeasurableSet {r : CoupledPath N × ℝ × ℝ |
        a₁ < r.2.2 ∧ r.2.2 ≤ min b₁ ((T : ℝ) - r.2.1)} :=
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd)
          (measurable_const.min (measurable_const.sub (measurable_fst.comp measurable_snd))))
    exact Measurable.ite hset
      (((measurable_of_countable fun s : (Fin N → ℕ) × (Fin N → ℕ) ↦ |f s.2 - f s.1|).comp
        hjp).ennreal_ofReal)
      measurable_const
  let φ : CoupledPath N → ℝ≥0∞ := fun ω₂ ↦
    c₀ * ∫⁻ p_us in Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁, G (ω₂, p_us)
  have hφ_m : Measurable φ := measurable_const.mul (Measurable.lintegral_prod_right' hG_m)
  have hpt : ∀ u₂ : unitInterval,
      ‖let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
       (if fstSide then (-1 : ℝ) else 1) *
         partialDeriv i (net.propensity k (ω p).1) θ *
         partialDeriv j (net.propensity ℓ y) θ *
         ∫ u in a₂..b₂, ∫ s in a₁..min b₁ ((T : ℝ) - u),
           (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
             f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ ≤
      φ (sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂) := fun u₂ ↦ by
    let ω₂ := sampleCoupledPath net θ y (net.srnJumpMap ℓ y) u₂
    have habs_sign : |(if fstSide then (-1 : ℝ) else 1)| = 1 := by cases fstSide <;> norm_num
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, habs_sign, one_mul,
      ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)), ← Real.eNorm_eq_ofReal_abs,
      intervalIntegral.integral_of_le ha₂_le_b₂]
    dsimp only [φ]; gcongr
    have hGω₂ : Measurable (fun p_us : ℝ × ℝ ↦ G (ω₂, p_us)) :=
      hG_m.comp (measurable_const.prodMk measurable_id)
    have heq_in (u : ℝ) : (∫⁻ s in Set.Ioc a₁ b₁, G (ω₂, u, s)) =
        ∫⁻ s in Set.Ioc a₁ (min b₁ ((T : ℝ) - u)),
          ‖f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1‖ₑ := by
      have hsub : Set.Ioc a₁ (min b₁ ((T : ℝ) - u)) ⊆ Set.Ioc a₁ b₁ :=
        Set.Ioc_subset_Ioc_right (min_le_left _ _)
      have hG_s : (fun s ↦ G (ω₂, u, s)) = Set.indicator (Set.Ioc a₁ (min b₁ ((T : ℝ) - u)))
          (fun s ↦ ‖f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1‖ₑ) := by
        ext s; by_cases hs : s ∈ Set.Ioc a₁ (min b₁ ((T : ℝ) - u))
        · have hs' : a₁ < s ∧ s ≤ min b₁ ((T : ℝ) - u) := hs
          simp only [Set.indicator_of_mem hs, G, hs', and_self, ↓reduceIte,
            Real.eNorm_eq_ofReal_abs]
        · have hns : ¬ (a₁ < s ∧ s ≤ min b₁ ((T : ℝ) - u)) := hs
          simp only [Set.indicator_of_notMem hs, G, hns, ↓reduceIte]
      rw [hG_s, setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    calc ‖∫ u in Set.Ioc a₂ b₂, ∫ s in a₁..min b₁ ((T : ℝ) - u),
            (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ
        ≤ ∫⁻ u in Set.Ioc a₂ b₂, ‖∫ s in a₁..min b₁ ((T : ℝ) - u),
            (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ u in Set.Ioc a₂ b₂, ∫⁻ s in Set.Ioc a₁ b₁, G (ω₂, u, s) := by
          refine setLIntegral_mono_ae (Measurable.lintegral_prod_right' hGω₂).aemeasurable
            (ae_of_all _ fun u hu ↦ ?_)
          have hmin_ge : a₁ ≤ min b₁ ((T : ℝ) - u) :=
            le_min ha₁_le_b₁ (by linarith [hu.2, hb₂_le])
          rw [intervalIntegral.integral_of_le hmin_ge]
          exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (heq_in u).symm
      _ = ∫⁻ p_us in Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁, G (ω₂, p_us) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hGω₂.aemeasurable]
  refine (lintegral_mono hpt).trans ?_
  rw [← lintegral_map hφ_m (measurable_sampleCoupledPath _ _ _ _), map_volume_sampleCoupledPath]
  dsimp only [φ]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hG_m),
    lintegral_lintegral_swap hG_m.aemeasurable]
  have h_us (q_us : ℝ × ℝ) (hq_us : q_us ∈ Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁) :
      (∫⁻ ω₂, G (ω₂, q_us) ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y)) ≤
      ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
        pairPopLyapunov mf (y, net.srnJumpMap ℓ y)) := by
    by_cases hcond : a₁ < q_us.2 ∧ q_us.2 ≤ min b₁ ((T : ℝ) - q_us.1)
    · have hrem_nn : 0 ≤ (T : ℝ) - q_us.2 - q_us.1 := by linarith [hcond.2.trans (min_le_right _ _)]
      have hrem_le : (T : ℝ) - q_us.2 - q_us.1 ≤ (T : ℝ) := by
        linarith [ha₁.trans hq_us.2.1.le, ha₂.trans hq_us.1.1.le]
      simp only [G, hcond, and_self, ↓reduceIte]
      exact lintegral_srnSplitCoupling_abs_sub_le net hdyn hθ hKf hc₁ hbd_f (hmom₁ θ hθ)
        hrem_nn hrem_le y _
    · simp only [G, hcond, ↓reduceIte, lintegral_zero, zero_le]
  have hI_le : (∫⁻ q_us in Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁,
        ∫⁻ ω₂, G (ω₂, q_us) ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y)) ≤
      ENNReal.ofReal (jumpIntervalLen ω₁ rem q * jumpIntervalLen ω T p) *
        ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
          pairPopLyapunov mf (y, net.srnJumpMap ℓ y)) := by
    have hb₂_len : b₂ - a₂ = jumpIntervalLen ω₁ rem q := by
      dsimp [a₂, b₂]; rw [jumpIntervalLen_eq_sub_local hq]
    have hb₁_len : b₁ - a₁ = jumpIntervalLen ω T p := by
      dsimp [a₁, b₁]; rw [jumpIntervalLen_eq_sub_local hp]
    calc _ ≤ ∫⁻ _q in Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁, ENNReal.ofReal
            (2 * Kf * Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov mf (y, net.srnJumpMap ℓ y)) :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ h_us)
      _ = ENNReal.ofReal (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
            pairPopLyapunov mf (y, net.srnJumpMap ℓ y)) *
            volume (Set.Ioc a₂ b₂ ×ˢ Set.Ioc a₁ b₁) := by rw [setLIntegral_const]
      _ = _ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
            hb₂_len, hb₁_len, ← ENNReal.ofReal_mul (jumpIntervalLen_nonneg _ _ _), mul_comm]
  refine (mul_le_mul_right hI_le _).trans ?_
  dsimp only [c₀]
  rw [← ENNReal.ofReal_mul
      (mul_nonneg (jumpIntervalLen_nonneg _ _ _) (jumpIntervalLen_nonneg _ _ _)),
    ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy_pair : popLyapunov (mj + mf) y ≤ pairPopLyapunov (mj + mf) (ω₁ q).1 := by
    dsimp [y]; cases fstSide
    · simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_left (popLyapunov_nonneg _ _)
    · simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_right (popLyapunov_nonneg _ _)
  have hmul : |partialDeriv j (net.propensity ℓ y) θ| *
      (2 * Kf * Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov mf (y, net.srnJumpMap ℓ y)) ≤
      K * pairPopLyapunov (mj + mf) (ω₁ q).1 := by
    calc _ ≤ (Kj * popLyapunov mj y) * (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
          ((1 + (1 + (net.maxStoichNorm : ℝ)) ^ mf) * popLyapunov mf y)) :=
          mul_le_mul (hbd_j ℓ y θ hθ) (mul_le_mul_of_nonneg_left
            (pairPopLyapunov_srnJumpMap_le net mf ℓ y) (by positivity))
            (mul_nonneg (by positivity) (pairPopLyapunov_nonneg _ _))
            (mul_nonneg hKj (popLyapunov_nonneg _ _))
      _ = K * (popLyapunov mj y * popLyapunov mf y) := by dsimp [K]; ring
      _ = K * popLyapunov (mj + mf) y := by rw [popLyapunov_mul]
      _ ≤ K * pairPopLyapunov (mj + mf) (ω₁ q).1 := mul_le_mul_of_nonneg_left hy_pair hK
  calc _ = jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
        (jumpIntervalLen ω₁ rem q * (|partialDeriv j (net.propensity ℓ y) θ| *
          (2 * Kf * Real.exp (c₁ * (T : ℝ)) *
            pairPopLyapunov mf (y, net.srnJumpMap ℓ y)))) := by ring
    _ ≤ jumpIntervalLen ω T p * |partialDeriv i (net.propensity k (ω p).1) θ| *
        (jumpIntervalLen ω₁ rem q * (K * pairPopLyapunov (mj + mf) (ω₁ q).1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (jumpIntervalLen_nonneg _ _ _))
          (mul_nonneg (jumpIntervalLen_nonneg _ _ _) (abs_nonneg _))


end IntegrabilityAndUnbiasedness

end Papers.arxiv_2410_11471

end

