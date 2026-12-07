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

public import PaperLib.Probability.PureJumpProcess.SplitCoupling
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2410_11471.Defs

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exact SSA and Repaired Coupled Modified Next Reaction Method Kernels

Formalization of Section 3.2.2 Algorithms 8–12 for Badolle–Gupta–Khammash (`arXiv:2410.11471v1`,
`main.tex`) under standard Lean axioms:

1. **Algorithms 8 & 9 — Exact SSA step kernel**:
   `updateState`, `ssaStepLaw`, and step-kernel exactness `ssaStepLaw_eq_jumpChainKernel`.
2. **Algorithms 10, 11, 12 — Coupled mNRM exactness and literal discrepancy witnesses**:
   `updateCoupledState`, `updateCoupledState_eq_splitCouplingJumpMap`, literal Algorithm 10
   unsubtracted-rate / indexing counterexamples (`literal_coupled_nrm_rate_distortion`,
   `literal_alg11_index_mismatch`), clock-overwrite / threshold-reset negative-step counterexample
   (`literal_coupled_nrm_negative_step`), repaired `repairedNextReactionCoupledNRM`, competing
   exponential min-and-argmin exactness, and `repairedCoupledNRMStep_eq_jumpChainKernel`.

## Main declarations

* `Papers.arxiv_2410_11471.updateState`
* `Papers.arxiv_2410_11471.ssaStepLaw`
* `Papers.arxiv_2410_11471.ssaStepLaw_eq_jumpChainKernel`
* `Papers.arxiv_2410_11471.updateCoupledState`
* `Papers.arxiv_2410_11471.updateCoupledState_eq_splitCouplingJumpMap`
* `Papers.arxiv_2410_11471.literal_coupled_nrm_rate_distortion`
* `Papers.arxiv_2410_11471.literal_alg11_index_mismatch`
* `Papers.arxiv_2410_11471.literal_coupled_nrm_negative_step`
* `Papers.arxiv_2410_11471.repairedNextReactionCoupledNRM`
* `Papers.arxiv_2410_11471.repairedCoupledNRMStep_eq_jumpChainKernel`

## Source correspondence

* `main.tex`:
  * Algorithms 8–9 (`alg:next_reaction_ssa`, lines 736–762): `ssaStepLaw`,
    `updateState`, `ssaStepLaw_eq_jumpChainKernel`.
  * Algorithms 10–12 (lines 764–817): `updateCoupledState`, `repairedNextReactionCoupledNRM`,
    `repairedCoupledNRMStep_eq_jumpChainKernel`.

## Source notes

* **Algorithm 10 line 768 (`main.tex:768`) vs Algorithm 11 lines 790, 793 (`main.tex:790, 793`)**:
  literal Algorithm 10 assigns unsubtracted marginal rates $(\lambda_k(x), \lambda_k(\tilde x),
  \lambda_k(x) \wedge \lambda_k(\tilde x))$ instead of $(\lambda_k(x) - \lambda_k(x) \wedge
  \lambda_k(\tilde x), \lambda_k(\tilde x) - \lambda_k(x) \wedge \lambda_k(\tilde x),
  \lambda_k(x) \wedge \lambda_k(\tilde x))$, distorting the marginal CTMC generator and total
  jump rate (`literal_coupled_nrm_rate_distortion`), and indexes $\ell \in \{1, 2, 3\}$ while
  Algorithm 11 tests $\ell^* \in \{0, 1\}$ and $\ell^* \in \{0, 2\}$
  (`literal_alg11_index_mismatch`).
* **Algorithm 10 lines 778–779 (`main.tex:778-779`)**: literal line 778 overwrites
  $I_{k\ell} \leftarrow \lambda_{k\ell} \Delta t$ rather than accumulating $I_{k\ell} +
  \lambda_{k\ell} \Delta t$, and line 779 replaces $\tau_{k^*\ell^*}$ by a fresh $\mathcal{E}(1)$
  draw rather than incrementing $\tau_{k^*\ell^*} + \mathcal{E}(1)$, yielding a negative next-jump
  waiting time whenever the fresh draw falls below $I_{k^*\ell^*} > 0$
  (`literal_coupled_nrm_negative_step`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Algorithms 8 & 9: Exact SSA Step Kernel -/

section SSAKernel

variable {N M d : ℕ}

/-- Post-reaction state update (`Algorithm 9`, `UpdateState(x, k*)`, `main.tex:757-760`):
$x \leftarrow x + \zeta_{k^*}$ via stoichiometric displacement. -/
def updateState (net : ReactionNetwork N M d) (x : Fin N → ℕ) (kStar : Fin M) : Fin N → ℕ :=
  displaceState (net.stoich kStar) x

theorem updateState_def (net : ReactionNetwork N M d) (x : Fin N → ℕ) (kStar : Fin M) :
    updateState net x kStar = displaceState (net.stoich kStar) x := by rfl

@[simp, grind =]
theorem updateState_apply (net : ReactionNetwork N M d) (x : Fin N → ℕ) (kStar : Fin M) :
    updateState net x kStar = net.srnJumpMap kStar x := by
  rw [updateState_def net, ReactionNetwork.srnJumpMap_apply net]

/-- Categorical reaction-selection probability mass function (`Algorithm 8`, `main.tex:746-747`)
when `0 < ∑ k, max (net.propensity k x θ) 0`. -/
def ssaChannelPMF (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (hpos : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0) : PMF (Fin M) :=
  PMF.ofFintype
    (fun k : Fin M ↦
      ENNReal.ofReal
        (max (net.propensity k x θ) 0 / ∑ j : Fin M, max (net.propensity j x θ) 0))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (le_max_right _ _) hpos.le),
        ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one])

theorem ssaChannelPMF_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (hpos : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0) :
    ssaChannelPMF net θ x hpos =
      PMF.ofFintype
        (fun k : Fin M ↦
          ENNReal.ofReal
            (max (net.propensity k x θ) 0 / ∑ j : Fin M, max (net.propensity j x θ) 0))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (le_max_right _ _) hpos.le),
            ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]) := by rfl

@[simp, grind =]
theorem ssaChannelPMF_apply (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (hpos : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0) (k : Fin M) :
    ssaChannelPMF net θ x hpos k =
      ENNReal.ofReal
        (max (net.propensity k x θ) 0 / ∑ j : Fin M, max (net.propensity j x θ) 0) := by
  rw [ssaChannelPMF_def net, PMF.ofFintype_apply]

/-- Combined one-step joint law of `(next state, Δt)` generated by `Algorithm 8` (`NextReactionSSA`)
together with `Algorithm 9` (`UpdateState`). When `λ₀ = net.totalPropensity x θ ≤ 0`, waiting time
is deterministic `Δt = ⊤` and the state remains `x`; when `0 < λ₀`, `Δt ~ Exp(λ₀)` is
independent of the categorical channel draw `k* ~ ssaChannelPMF` updated by `updateState`. -/
def ssaStepLaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ) :
    Measure ((Fin N → ℕ) × ℝ≥0∞) :=
  if hpos : 0 < net.totalPropensity x θ then
    let hPosSum : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0 := by
      have hle : net.totalPropensity x θ ≤ ∑ k : Fin M, max (net.propensity k x θ) 0 := by
        rw [ReactionNetwork.totalPropensity_apply]
        exact Finset.sum_le_sum fun k _ ↦ le_max_left _ _
      exact hpos.trans_le hle
    let waitLaw : Measure ℝ≥0∞ :=
      (TauCeti.Probability.nnrealExpMeasure (net.totalPropensity x θ)).map ((↑) : ℝ≥0 → ℝ≥0∞)
    (((ssaChannelPMF net θ x hPosSum).toMeasure).prod waitLaw).map
      (fun p : Fin M × ℝ≥0∞ ↦ (updateState net x p.1, p.2))
  else
    Measure.dirac (x, (⊤ : ℝ≥0∞))

theorem ssaStepLaw_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ) :
    ssaStepLaw net θ x =
      if hpos : 0 < net.totalPropensity x θ then
        let hPosSum : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0 := by
          have hle : net.totalPropensity x θ ≤ ∑ k : Fin M, max (net.propensity k x θ) 0 := by
            rw [ReactionNetwork.totalPropensity_apply]
            exact Finset.sum_le_sum fun k _ ↦ le_max_left _ _
          exact hpos.trans_le hle
        (((ssaChannelPMF net θ x hPosSum).toMeasure).prod
          ((TauCeti.Probability.nnrealExpMeasure (net.totalPropensity x θ)).map
            ((↑) : ℝ≥0 → ℝ≥0∞))).map
          (fun p : Fin M × ℝ≥0∞ ↦ (updateState net x p.1, p.2))
      else
        Measure.dirac (x, (⊤ : ℝ≥0∞)) := by rfl

theorem ssaStepLaw_of_nonpos {net : ReactionNetwork N M d} {θ : Fin d → ℝ} {x : Fin N → ℕ}
    (h0 : net.totalPropensity x θ ≤ 0) :
    ssaStepLaw net θ x = Measure.dirac (x, (⊤ : ℝ≥0∞)) := by
  rw [ssaStepLaw_def, dite_eq_right (fun h ↦ absurd h h0.not_gt)]

private lemma measure_prod_map_prod_mk {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  have : IsProbabilityMeasure ((μ.prod ν).map (Prod.map f g)) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMap hg).aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht),
    show Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) from rfl,
    Measure.prod_prod, Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hg ht]

/-- **Exactness of Algorithms 8 & 9**: under nonnegative reaction propensities at `(x, θ)`,
`ssaStepLaw net θ x` equals `ProbabilityTheory.jumpChainKernel net.srnJumpMap (net.srnRate θ)
(x, t_prev)` identically for every `t_prev : ℝ≥0∞`. -/
theorem ssaStepLaw_eq_jumpChainKernel {net : ReactionNetwork N M d} {θ : Fin d → ℝ}
    {x : Fin N → ℕ} (hnn : ∀ k : Fin M, 0 ≤ net.propensity k x θ) (t_prev : ℝ≥0∞) :
    ssaStepLaw net θ x =
      ProbabilityTheory.jumpChainKernel net.srnJumpMap (net.srnRate θ) (x, t_prev) := by
  rw [ProbabilityTheory.jumpChainKernel_apply]
  have hrate_nn : ∀ k : Fin M, 0 ≤ net.srnRate θ k x := fun k ↦ by
    rw [ReactionNetwork.srnRate_apply]; exact hnn k
  have htot_eq : ProbabilityTheory.totalJumpRate (net.srnRate θ) x = net.totalPropensity x θ := by
    rw [ReactionNetwork.totalPropensity_def]
  by_cases hpos : 0 < net.totalPropensity x θ
  · have hPosSum : 0 < ∑ k : Fin M, max (net.propensity k x θ) 0 := by
      have hle : net.totalPropensity x θ ≤ ∑ k : Fin M, max (net.propensity k x θ) 0 := by
        rw [ReactionNetwork.totalPropensity_apply]
        exact Finset.sum_le_sum fun k _ ↦ le_max_left _ _
      exact hpos.trans_le hle
    have : IsProbabilityMeasure
        ((TauCeti.Probability.nnrealExpMeasure (net.totalPropensity x θ)).map
          ((↑) : ℝ≥0 → ℝ≥0∞)) := by
      have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hpos
      exact (Measure.isProbabilityMeasure_map_iff
        measurable_coe_nnreal_ennreal.aemeasurable).mpr inferInstance
    have hmap :
        (((ssaChannelPMF net θ x hPosSum).toMeasure).prod
          ((TauCeti.Probability.nnrealExpMeasure (net.totalPropensity x θ)).map
            ((↑) : ℝ≥0 → ℝ≥0∞))).map
          (fun p : Fin M × ℝ≥0∞ ↦ (updateState net x p.1, p.2)) =
        (((ssaChannelPMF net θ x hPosSum).toMeasure).map (updateState net x)).prod
          (((TauCeti.Probability.nnrealExpMeasure (net.totalPropensity x θ)).map
            ((↑) : ℝ≥0 → ℝ≥0∞)).map id) :=
      measure_prod_map_prod_mk _ _ (measurable_of_countable _) measurable_id
    rw [ssaStepLaw_def, dite_eq_left hpos, hmap, Measure.map_id,
      ProbabilityTheory.waitingKernel_apply_pos (htot_eq ▸ hpos), htot_eq]
    congr 1
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y),
      PMF.toMeasure_apply_fintype,
      ProbabilityTheory.jumpStepKernel_apply_singleton hrate_nn y,
      ite_eq_left_iff.mpr fun h ↦ absurd (htot_eq ▸ hpos) h, htot_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum_eq : (∑ j : Fin M, max (net.propensity j x θ) 0) = net.totalPropensity x θ := by
      rw [ReactionNetwork.totalPropensity_apply]
      exact Finset.sum_congr rfl fun j _ ↦ max_eq_left (hnn j)
    by_cases hk : net.srnJumpMap k x = y
    · have hmem : k ∈ updateState net x ⁻¹' {y} := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff, updateState_apply] using hk
      rw [Set.indicator_of_mem hmem, ite_eq_left hk, ssaChannelPMF_apply,
        ReactionNetwork.srnRate_apply, max_eq_left (hnn k), hsum_eq]
    · have hnmem : k ∉ updateState net x ⁻¹' {y} := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff, updateState_apply] using hk
      rw [Set.indicator_of_notMem hnmem, ite_eq_right hk]
  · have hstep_dirac :
        ProbabilityTheory.jumpStepKernel net.srnJumpMap (net.srnRate θ) x = Measure.dirac x := by
      refine Measure.ext_of_singleton fun y ↦ ?_
      rw [ProbabilityTheory.jumpStepKernel_apply_singleton hrate_nn y,
        ite_eq_right_iff.mpr fun h ↦ absurd (htot_eq ▸ h) hpos]
    have hwait_dirac :
        ProbabilityTheory.waitingKernel (net.srnRate θ) x = Measure.dirac (⊤ : ℝ≥0∞) := by
      rw [ProbabilityTheory.waitingKernel_def,
        ite_eq_right_iff.mpr fun h ↦ absurd (htot_eq ▸ h) hpos]
    rw [ssaStepLaw_def, dite_eq_right hpos, hstep_dirac, hwait_dirac, Measure.dirac_prod_dirac]

end SSAKernel

/-! ### 2. Algorithms 10, 11, 12: Coupled mNRM Discrepancy Witnesses and Exactness -/

section CoupledNRM

variable {N M d : ℕ}

/-- Coupled state update (`Algorithm 11`, `UpdateCoupledState(x, x̃, k*, m*)`, `main.tex:789-797`)
indexed on `Fin 3` representing `{0, 1, 2}`: `0` updates both coordinates, `1` updates the first
only, and `2` updates the second only. -/
def updateCoupledState (net : ReactionNetwork N M d)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (kStar : Fin M) (mStar : Fin 3) :
    (Fin N → ℕ) × (Fin N → ℕ) :=
  (if mStar = 0 ∨ mStar = 1 then displaceState (net.stoich kStar) p.1 else p.1,
   if mStar = 0 ∨ mStar = 2 then displaceState (net.stoich kStar) p.2 else p.2)

theorem updateCoupledState_def (net : ReactionNetwork N M d)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (kStar : Fin M) (mStar : Fin 3) :
    updateCoupledState net p kStar mStar =
      (if mStar = 0 ∨ mStar = 1 then displaceState (net.stoich kStar) p.1 else p.1,
       if mStar = 0 ∨ mStar = 2 then displaceState (net.stoich kStar) p.2 else p.2) := by rfl

@[simp, grind =]
theorem updateCoupledState_eq_splitCouplingJumpMap (net : ReactionNetwork N M d)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (kStar : Fin M) (mStar : Fin 3) :
    updateCoupledState net p kStar mStar =
      ProbabilityTheory.splitCouplingJumpMap net.srnJumpMap net.srnJumpMap (kStar, mStar) p := by
  fin_cases mStar <;>
    simp [updateCoupledState_def net, ProbabilityTheory.splitCouplingJumpMap_apply]

/-- Literal Algorithm 10 (`main.tex:768`) unsubtracted channel rates on `Fin M × Fin 3`:
`(λ_k(x), λ_k(x̃), λ_k(x) ∧ λ_k(x̃))` without subtracting `min` from the marginal channels. -/
def literalCoupledNRMRate (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (c : Fin M × Fin 3) (p : (Fin N → ℕ) × (Fin N → ℕ)) : ℝ :=
  if c.2 = 0 then net.propensity c.1 p.1 θ
  else if c.2 = 1 then net.propensity c.1 p.2 θ
  else min (net.propensity c.1 p.1 θ) (net.propensity c.1 p.2 θ)

theorem literalCoupledNRMRate_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (c : Fin M × Fin 3) (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    literalCoupledNRMRate net θ c p =
      if c.2 = 0 then net.propensity c.1 p.1 θ
      else if c.2 = 1 then net.propensity c.1 p.2 θ
      else min (net.propensity c.1 p.1 θ) (net.propensity c.1 p.2 θ) := by rfl

/-- Literal Algorithm 11 (`main.tex:789-797`) update predicate expressed on 1-based channel indices
`ℓ* ∈ {1, 2, 3}` from literal Algorithm 10 (`main.tex:769`): updates `x` when `ℓ* ∈ {0, 1}` and
updates `x̃` when `ℓ* ∈ {0, 2}`. -/
def literalAlg11IndexAction (net : ReactionNetwork N M d)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (kStar : Fin M) (ellStar : ℕ) :
    (Fin N → ℕ) × (Fin N → ℕ) :=
  (if ellStar = 0 ∨ ellStar = 1 then displaceState (net.stoich kStar) p.1 else p.1,
   if ellStar = 0 ∨ ellStar = 2 then displaceState (net.stoich kStar) p.2 else p.2)

theorem literalAlg11IndexAction_def (net : ReactionNetwork N M d)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (kStar : Fin M) (ellStar : ℕ) :
    literalAlg11IndexAction net p kStar ellStar =
      (if ellStar = 0 ∨ ellStar = 1 then displaceState (net.stoich kStar) p.1 else p.1,
       if ellStar = 0 ∨ ellStar = 2 then displaceState (net.stoich kStar) p.2 else p.2) := by rfl

/-- Literal Algorithm 10 lines 778–779 internal clock and threshold update
(`I'_{k,m} ← r_{k,m} * Δt`, `τ'_{k*,m*} ← E`), overwriting accumulated internal times and
discarding the old threshold `τ_{k*,m*}`. -/
def literalCoupledNRMStepState {M : ℕ} (r : Fin M × Fin 3 → ℝ)
    (Δt : ℝ) (cStar : Fin M × Fin 3) (E : ℝ) :
    (Fin M × Fin 3 → ℝ) × (Fin M × Fin 3 → ℝ) :=
  (fun c ↦ r c * Δt, fun c ↦ if c = cStar then E else 0)

theorem literalCoupledNRMStepState_def {M : ℕ} (r : Fin M × Fin 3 → ℝ)
    (Δt : ℝ) (cStar : Fin M × Fin 3) (E : ℝ) :
    literalCoupledNRMStepState r Δt cStar E =
      (fun c ↦ r c * Δt, fun c ↦ if c = cStar then E else 0) := by rfl

/-- One-species, one-reaction, one-parameter constant birth network $\emptyset \to \mathbf{S_1}$
with unit propensity $\lambda_0(x, \theta) = 1$. -/
def unitBirthNet : ReactionNetwork 1 1 1 where
  stoich := fun _ _ ↦ 1
  propensity := fun _ _ _ ↦ 1

theorem unitBirthNet_def :
    unitBirthNet = { stoich := fun _ _ ↦ 1, propensity := fun _ _ _ ↦ 1 } := by rfl

@[simp, grind =]
theorem unitBirthNet_stoich (k : Fin 1) (c : Fin 1) : unitBirthNet.stoich k c = 1 := by
  rw [unitBirthNet_def]

@[simp, grind =]
theorem unitBirthNet_propensity (k : Fin 1) (x : Fin 1 → ℕ) (θ : Fin 1 → ℝ) :
    unitBirthNet.propensity k x θ = 1 := by
  rw [unitBirthNet_def]

/-- **Discrepancy witness (Algorithm 10 line 768)**: on the diagonal `(0, 0)` of `unitBirthNet`,
literal unsubtracted rates (`literalCoupledNRMRate`) assign rate `1` to all three channels, giving
total jump rate `3 ≠ 1` and doubling the first-marginal jump generator action (`2 ≠ 1`), whereas
`splitCouplingRate` preserves both the total rate `1` and the exact marginal generator. -/
theorem literal_coupled_nrm_rate_distortion :
    let θ : Fin 1 → ℝ := fun _ ↦ 1
    let x₀ : Fin 1 → ℕ := fun _ ↦ 0
    let f : (Fin 1 → ℕ) → ℝ := fun x ↦ (x 0 : ℝ)
    let rLit := literalCoupledNRMRate unitBirthNet θ
    let ΔC := ProbabilityTheory.splitCouplingJumpMap
      unitBirthNet.srnJumpMap unitBirthNet.srnJumpMap
    let rRep := ProbabilityTheory.splitCouplingRate
      (unitBirthNet.srnRate θ) (unitBirthNet.srnRate θ)
    ProbabilityTheory.totalJumpRate rLit (x₀, x₀) = 3 ∧
      unitBirthNet.totalPropensity x₀ θ = 1 ∧
      ProbabilityTheory.totalJumpRate rRep (x₀, x₀) = 1 ∧
      ProbabilityTheory.jumpOp ΔC rLit (fun p ↦ f p.1) (x₀, x₀) = 2 ∧
      unitBirthNet.srnGenerator θ f x₀ = 1 ∧
      ProbabilityTheory.jumpOp ΔC rRep (fun p ↦ f p.1) (x₀, x₀) = 1 := by
  dsimp only
  have hdisp : displaceState (unitBirthNet.stoich 0) (fun _ : Fin 1 ↦ 0) 0 = 1 := by
    have hadm : IsAdmissibleStep (unitBirthNet.stoich 0) (fun _ : Fin 1 ↦ 0) := by
      rw [isAdmissibleStep_iff]; intro c; simp
    have hz := displaceState_apply_of_admissible hadm 0
    rw [unitBirthNet_stoich] at hz
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ProbabilityTheory.totalJumpRate_apply, literalCoupledNRMRate_def]
  · simp [ReactionNetwork.totalPropensity_apply]
  · rw [ProbabilityTheory.totalJumpRate_splitCouplingRate]
    simp [ReactionNetwork.srnRate_apply]
  · simp [ProbabilityTheory.jumpOp_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      literalCoupledNRMRate_def, ProbabilityTheory.splitCouplingJumpMap_apply,
      ReactionNetwork.srnJumpMap_apply, hdisp]
    norm_num
  · simp [ReactionNetwork.srnGenerator_apply, stateDiff_apply, hdisp]
  · have hfst := ProbabilityTheory.jumpOp_splitCoupling_fst
      unitBirthNet.srnJumpMap unitBirthNet.srnJumpMap
      (unitBirthNet.srnRate fun _ ↦ 1) (unitBirthNet.srnRate fun _ ↦ 1)
      (fun x : Fin 1 → ℕ ↦ (x 0 : ℝ)) (fun _ ↦ 0, fun _ ↦ 0)
    dsimp only at hfst ⊢
    rw [hfst]
    simp [ProbabilityTheory.jumpOp_apply, ReactionNetwork.srnJumpMap_apply,
      ReactionNetwork.srnRate_apply, hdisp]

/-- **Discrepancy witness (Algorithm 10 line 769 vs Algorithm 11 lines 790, 793)**: literal
1-based channel index `ℓ* = 3` (the joint channel in line 768) triggers **no update at all** in
literal Algorithm 11 (`(0, 0)` stays `(0, 0)`), while `ℓ* = 1` updates `x` instead of `x` alone
being channel `0` and `ℓ* = 2` updates `x̃` even though line 768 puts `λ_k(x̃)` at `ℓ = 2` and
`λ_k(x) ∧ λ_k(x̃)` at `ℓ = 3`. -/
theorem literal_alg11_index_mismatch :
    let x₀ : Fin 1 → ℕ := fun _ ↦ 0
    literalAlg11IndexAction unitBirthNet (x₀, x₀) 0 3 = (x₀, x₀) ∧
      literalAlg11IndexAction unitBirthNet (x₀, x₀) 0 1 ≠ (x₀, x₀) := by
  dsimp only
  have hdisp : displaceState (unitBirthNet.stoich 0) (fun _ : Fin 1 ↦ 0) 0 = 1 := by
    have hadm : IsAdmissibleStep (unitBirthNet.stoich 0) (fun _ : Fin 1 ↦ 0) := by
      rw [isAdmissibleStep_iff]; intro c; simp
    have hz := displaceState_apply_of_admissible hadm 0
    rw [unitBirthNet_stoich] at hz
    omega
  refine ⟨by simp [literalAlg11IndexAction_def], ?_⟩
  intro h
  have h0 := congrArg (fun p : (Fin 1 → ℕ) × (Fin 1 → ℕ) ↦ p.1 0) h
  simp [literalAlg11IndexAction_def, hdisp] at h0

/-- **Discrepancy witness (Algorithm 10 lines 778–779)**: starting from `I_{k,m} = 0` on
`unitBirthNet` and taking one step of duration `Δt₁ = 2` on channel `c* = (0, 0)` with unit
propensity, literal line 778 sets `I'_{(0,0)} = 1 * 2 = 2` while line 779 draws a fresh unit
exponential `E = 1 ∈ (0, 2)`, yielding a **strictly negative** next-step firing time
`(τ' c* - I' c*) / 1 = -1 < 0`. -/
theorem literal_coupled_nrm_negative_step :
    let θ : Fin 1 → ℝ := fun _ ↦ 1
    let r : Fin 1 × Fin 3 → ℝ := fun c ↦
      ProbabilityTheory.splitCouplingRate (unitBirthNet.srnRate θ) (unitBirthNet.srnRate θ)
        c (0, 0)
    let cStar : Fin 1 × Fin 3 := (0, 0)
    let st := literalCoupledNRMStepState r 2 cStar 1
    0 < (1 : ℝ) ∧ r cStar = 1 ∧ (st.2 cStar - st.1 cStar) / r cStar = -1 ∧
      (st.2 cStar - st.1 cStar) / r cStar < 0 := by
  dsimp only
  have hr : ProbabilityTheory.splitCouplingRate
      (unitBirthNet.srnRate (fun _ : Fin 1 ↦ 1))
      (unitBirthNet.srnRate (fun _ : Fin 1 ↦ 1)) (0, 0) (0, 0) = 1 := by
    simp [ProbabilityTheory.splitCouplingRate_apply, ReactionNetwork.srnRate_apply]
  refine ⟨one_pos, hr, ?_, ?_⟩
  · rw [literalCoupledNRMStepState_def, hr]; norm_num
  · rw [literalCoupledNRMStepState_def, hr]; norm_num

/-- Next-step waiting time of a channel `(k, m)` in the **repaired** coupled mNRM:
`(τ - I) / r` (or `⊤` when `r ≤ 0`) in `ℝ≥0∞`. -/
def channelWaitTime (r : ℝ) (rem : ℝ≥0) : ℝ≥0∞ :=
  if 0 < r then ((rem / Real.toNNReal r : ℝ≥0) : ℝ≥0∞) else ⊤

theorem channelWaitTime_def (r : ℝ) (rem : ℝ≥0) :
    channelWaitTime r rem =
      if 0 < r then ((rem / Real.toNNReal r : ℝ≥0) : ℝ≥0∞) else ⊤ := by rfl

@[simp, grind =]
theorem channelWaitTime_of_pos {r : ℝ} (hr : 0 < r) (rem : ℝ≥0) :
    channelWaitTime r rem = ((rem / Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := by
  rw [channelWaitTime_def, ite_eq_left hr]

@[simp, grind =]
theorem channelWaitTime_of_nonpos {r : ℝ} (hr : r ≤ 0) (rem : ℝ≥0) :
    channelWaitTime r rem = ⊤ := by
  rw [channelWaitTime_def, ite_eq_right hr.not_gt]

/-- Output state returned by one call to `repairedNextReactionCoupledNRM`. -/
structure RepairedCoupledNRMOutput (N M : ℕ) where
  /-- Elapsed holding time until the next reaction event. -/
  deltaT : ℝ≥0∞
  /-- Selected reaction-coupling channel `(k, m)` (`k : Fin M`, `m : Fin 3`). -/
  nextChannel : Fin M × Fin 3
  /-- Updated coupled state pair `(x, y)` after applying the selected channel jump. -/
  nextState : (Fin N → ℕ) × (Fin N → ℕ)
  /-- Updated internal times `T_{k,m}` for each channel. -/
  nextInternal : Fin M × Fin 3 → ℝ≥0
  /-- Updated firing thresholds `P_{k,m}` for each channel. -/
  nextThreshold : Fin M × Fin 3 → ℝ≥0

private noncomputable def argminChannelIdx {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞) :
    Fin (M * 3) :=
  let _ : DecidableRel (· ≤ · : ℝ≥0∞ → ℝ≥0∞ → Prop) := Classical.decRel _
  let minVal : ℝ≥0∞ := ⨅ c : Fin M × Fin 3, f c
  have hex : ∃ idx : Fin (M * 3), f (finProdFinEquiv.symm idx) = minVal := by
    let _ : LinearOrder (Fin M × Fin 3) :=
      LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hne : (Finset.univ : Finset (Fin M × Fin 3)).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    obtain ⟨c0, _, hc0⟩ := Finset.univ.exists_min_image f hne
    refine ⟨finProdFinEquiv c0, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact le_antisymm (le_iInf fun c ↦ hc0 c (Finset.mem_univ c)) (iInf_le f c0)
  Fin.find (fun idx : Fin (M * 3) ↦ f (finProdFinEquiv.symm idx) = minVal) hex

private lemma argminChannelIdx_spec {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞) :
    f (finProdFinEquiv.symm (argminChannelIdx f)) = ⨅ c : Fin M × Fin 3, f c := by
  dsimp only [argminChannelIdx]
  exact @Fin.find_spec _ (fun idx : Fin (M * 3) ↦ f (finProdFinEquiv.symm idx) = ⨅ c, f c) _ _

private lemma argminChannelIdx_min {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞)
    {j : Fin (M * 3)} (hj : j < argminChannelIdx f) :
    f (finProdFinEquiv.symm j) ≠ ⨅ c : Fin M × Fin 3, f c := by
  dsimp only [argminChannelIdx] at hj
  exact Fin.find_min _ hj

/-- Canonical smallest minimizing channel on `Fin M × Fin 3` via `Fin.find` on `finProdFinEquiv`
order, ensuring tie-breaking measurability and uniqueness. -/
private noncomputable def argminChannel {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞) :
    Fin M × Fin 3 :=
  finProdFinEquiv.symm (argminChannelIdx f)

private lemma argminChannel_apply_eq_iInf {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞) :
    f (argminChannel f) = ⨅ c : Fin M × Fin 3, f c :=
  argminChannelIdx_spec f

private lemma argminChannel_le {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞)
    (c : Fin M × Fin 3) : f (argminChannel f) ≤ f c := by
  rw [argminChannel_apply_eq_iInf f]; exact iInf_le f c

private lemma argminChannel_eq_iff {M : ℕ} [NeZero M] (f : Fin M × Fin 3 → ℝ≥0∞)
    (cStar : Fin M × Fin 3) :
    argminChannel f = cStar ↔
      (∀ c : Fin M × Fin 3, f cStar ≤ f c) ∧
      (∀ c : Fin M × Fin 3, finProdFinEquiv c < finProdFinEquiv cStar → f cStar < f c) := by
  constructor
  · intro heq
    have hidx : argminChannelIdx f = finProdFinEquiv cStar := by
      have h1 := congrArg finProdFinEquiv heq
      dsimp only [argminChannel] at h1
      rwa [Equiv.apply_symm_apply] at h1
    refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
    · rw [← heq, argminChannel_apply_eq_iInf f]; exact iInf_le f c
    · have hlt_idx : finProdFinEquiv c < argminChannelIdx f := hidx ▸ hc
      have hne : f c ≠ ⨅ d : Fin M × Fin 3, f d := by
        simpa [Equiv.symm_apply_apply] using argminChannelIdx_min f hlt_idx
      have hlt_inf : (⨅ d : Fin M × Fin 3, f d) < f c :=
        lt_of_le_of_ne (iInf_le f c) hne.symm
      rw [← heq, argminChannel_apply_eq_iInf f]
      exact hlt_inf
  · rintro ⟨hle, hlt⟩
    have hminStar : f cStar = ⨅ c : Fin M × Fin 3, f c :=
      le_antisymm (le_iInf hle) (iInf_le f cStar)
    have hle_idx : argminChannelIdx f ≤ finProdFinEquiv cStar := by
      by_contra hnot
      have hne := argminChannelIdx_min f (not_le.mp hnot)
      rw [Equiv.symm_apply_apply] at hne
      exact hne hminStar
    rcases hle_idx.eq_or_lt with hEq | hLt
    · dsimp only [argminChannel]
      rw [hEq, Equiv.symm_apply_apply]
    · have hc_lt := hlt (argminChannel f) (by
        dsimp only [argminChannel]
        rwa [Equiv.apply_symm_apply])
      rw [argminChannel_apply_eq_iInf f, ← hminStar] at hc_lt
      exact False.elim (lt_irrefl (f cStar) hc_lt)

/-- **Repaired coupled mNRM** step (`NextReactionCoupledNRM` + `UpdateCoupledState`):
given internal clocks `I`, firing thresholds `τ` (with residual `rem c = τ c - I c`), and fresh
unit exponential `E : ℝ≥0`, selects minimum wait `Δt = ⨅ c, channelWaitTime (r c) (rem c)` and
minimizing channel `c*`, updates state via `updateCoupledState`, increments `I' c = I c +
Real.toNNReal (r c) * dtNN`, and increments `τ' c* = τ c* + E`. -/
def repairedNextReactionCoupledNRM [NeZero M] (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0) :
    RepairedCoupledNRMOutput N M :=
  let r : Fin M × Fin 3 → ℝ := fun c ↦
    ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p
  let rem : Fin M × Fin 3 → ℝ≥0 := fun c ↦ τ c - I c
  let Δts : Fin M × Fin 3 → ℝ≥0∞ := fun c ↦ channelWaitTime (r c) (rem c)
  let Δt : ℝ≥0∞ := ⨅ c : Fin M × Fin 3, Δts c
  let cStar : Fin M × Fin 3 := argminChannel Δts
  let nextState := if Δt = ⊤ then p else updateCoupledState net p cStar.1 cStar.2
  let dtNN : ℝ≥0 := if Δt = ⊤ then 0 else Δt.toNNReal
  let nextI : Fin M × Fin 3 → ℝ≥0 := fun c ↦ I c + Real.toNNReal (r c) * dtNN
  let nextTau : Fin M × Fin 3 → ℝ≥0 := fun c ↦ if c = cStar then τ c + E else τ c
  ⟨Δt, cStar, nextState, nextI, nextTau⟩

theorem repairedNextReactionCoupledNRM_deltaT [NeZero M] (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ)) (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0) :
    (repairedNextReactionCoupledNRM net θ p I τ E).deltaT =
      ⨅ c : Fin M × Fin 3, channelWaitTime
        (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p)
        (τ c - I c) := by rfl

theorem repairedNextReactionCoupledNRM_nextState [NeZero M] (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ)) (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0) :
    let out := repairedNextReactionCoupledNRM net θ p I τ E
    out.nextState =
      if out.deltaT = ⊤ then p
      else updateCoupledState net p out.nextChannel.1 out.nextChannel.2 := by
  rfl

theorem repairedNextReactionCoupledNRM_nextInternal [NeZero M] (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ)) (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0)
    (c : Fin M × Fin 3) :
    let out := repairedNextReactionCoupledNRM net θ p I τ E
    let dtNN : ℝ≥0 := if out.deltaT = ⊤ then 0 else out.deltaT.toNNReal
    out.nextInternal c =
      I c + Real.toNNReal
        (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p) * dtNN := by
  rfl

theorem repairedNextReactionCoupledNRM_nextThreshold [NeZero M] (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ)) (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0)
    (c : Fin M × Fin 3) :
    let out := repairedNextReactionCoupledNRM net θ p I τ E
    out.nextThreshold c = if c = out.nextChannel then τ c + E else τ c := by
  rfl

theorem repairedNextReactionCoupledNRM_deltaT_apply_nextChannel [NeZero M]
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ))
    (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0) :
    let out := repairedNextReactionCoupledNRM net θ p I τ E
    channelWaitTime
        (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) out.nextChannel p)
        (τ out.nextChannel - I out.nextChannel) =
      out.deltaT := by
  dsimp only [repairedNextReactionCoupledNRM]
  exact argminChannel_apply_eq_iInf fun c ↦
    channelWaitTime (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p)
      (τ c - I c)

theorem repairedNextReactionCoupledNRM_nextChannel_eq_iff [NeZero M]
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ))
    (I τ : Fin M × Fin 3 → ℝ≥0) (E : ℝ≥0) (cStar : Fin M × Fin 3) :
    (repairedNextReactionCoupledNRM net θ p I τ E).nextChannel = cStar ↔
      (∀ c : Fin M × Fin 3,
        channelWaitTime
          (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) cStar p)
          (τ cStar - I cStar) ≤
        channelWaitTime
          (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p)
          (τ c - I c)) ∧
      (∀ c : Fin M × Fin 3, finProdFinEquiv c < finProdFinEquiv cStar →
        channelWaitTime
          (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) cStar p)
          (τ cStar - I cStar) <
        channelWaitTime
          (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p)
          (τ c - I c)) :=
  argminChannel_eq_iff (fun c ↦ channelWaitTime
    (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p) (τ c - I c)) cStar

/-- Projected `(nextState, Δt)` step map of `repairedNextReactionCoupledNRM` as a function of the
i.i.d. residual clocks `rem : Fin M × Fin 3 → ℝ≥0` (`rem c = τ c - I c`), handling `M = 0` via the
no-reaction absorbing `(p, ⊤)`. -/
def repairedCoupledNRMStepMap (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) (rem : Fin M × Fin 3 → ℝ≥0) :
    ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ :=
  match M with
  | 0 => (p, ⊤)
  | m + 1 =>
    let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let out := repairedNextReactionCoupledNRM net θ p 0 rem 0
    (out.nextState, out.deltaT)

/-- Unfolding lemma for `repairedCoupledNRMStepMap` when the reaction count is `m + 1`. -/
theorem repairedCoupledNRMStepMap_succ {m : ℕ} (net : ReactionNetwork N (m + 1) d)
    (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ))
    (rem : Fin (m + 1) × Fin 3 → ℝ≥0) :
    repairedCoupledNRMStepMap net θ p rem =
      let out := repairedNextReactionCoupledNRM net θ p 0 rem 0
      (out.nextState, out.deltaT) := by rfl

/-! #### Competing-Exponentials Minimum & Argmin Exactness -/

section CompetingExponentials

theorem tail_div_nnrealExpMeasure_one {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    (TauCeti.Probability.nnrealExpMeasure 1) {x : ℝ≥0 | (t : ℝ≥0∞) < channelWaitTime r x} =
      ENNReal.ofReal (Real.exp (-(r * (t : ℝ)))) := by
  have hm_set : MeasurableSet {x : ℝ≥0 | (t : ℝ≥0∞) < channelWaitTime r x} := by
    have hEq : {x : ℝ≥0 | (t : ℝ≥0∞) < channelWaitTime r x} =
        Set.Ioi (t * Real.toNNReal r) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, channelWaitTime_of_pos hr, ENNReal.coe_lt_coe,
        lt_div_iff₀ (Real.toNNReal_pos.mpr hr)]
    rw [hEq]; exact measurableSet_Ioi
  have hpre : Real.toNNReal ⁻¹' {x : ℝ≥0 | (t : ℝ≥0∞) < channelWaitTime r x} =
      Set.Ioi (r * (t : ℝ)) := by
    ext u
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
    simp only [channelWaitTime_of_pos hr, ENNReal.coe_lt_coe,
      lt_div_iff₀ (Real.toNNReal_pos.mpr hr)]
    rw [Real.lt_toNNReal_iff_coe_lt]
    push_cast
    rw [Real.coe_toNNReal r hr.le, mul_comm]
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_apply measurable_real_toNNReal hm_set,
    hpre, TauCeti.Probability.measure_Ioi_expMeasure one_pos]
  split_ifs with hnn
  · rw [one_mul]
  · exact absurd (mul_nonneg hr.le t.2) hnn

theorem nnrealExpMeasure_one_nullSingleton (a : ℝ≥0) :
    TauCeti.Probability.nnrealExpMeasure 1 ({a} : Set ℝ≥0) = 0 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_apply measurable_real_toNNReal (measurableSet_singleton a)]
  rcases eq_or_lt_of_le a.2 with ha0 | hapos
  · have hsub : Real.toNNReal ⁻¹' {a} ⊆ Set.Iic 0 := fun u hu ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
      by_contra hu0
      rw [Set.mem_Iic, not_le] at hu0
      have h1 : ((a : ℝ≥0) : ℝ) = u := by
        rw [← hu, Real.coe_toNNReal u hu0.le]
      linarith [show (a : ℝ) = 0 from ha0.symm]
    exact measure_mono_null hsub (by
      have hae := ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
      convert hae using 2
      ext u; simp)
  · have hEq : Real.toNNReal ⁻¹' {a} = {(a : ℝ)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hu
        by_cases hu0 : 0 ≤ u
        · have h1 := congrArg NNReal.toReal hu
          rwa [Real.coe_toNNReal u hu0] at h1
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)] at hu
          have : (a : ℝ) = 0 := by rw [← hu]; rfl
          exact False.elim (hapos.ne' this)
      · intro hu; subst hu; exact Real.toNNReal_coe
    rw [hEq, measure_singleton]

theorem measurable_channelWaitTime (r : ℝ) :
    Measurable (fun x : ℝ≥0 ↦ channelWaitTime r x) := by
  by_cases hr : 0 < r
  · simp_rw [channelWaitTime_of_pos hr]
    exact measurable_coe_nnreal_ennreal.comp (measurable_id.div_const _)
  · simp_rw [channelWaitTime_of_nonpos (not_lt.mp hr)]
    exact measurable_const

private lemma measurable_argminChannel {M : ℕ} [NeZero M] (r : Fin M × Fin 3 → ℝ) :
    Measurable (fun rem : Fin M × Fin 3 → ℝ≥0 ↦
      argminChannel (fun c ↦ channelWaitTime (r c) (rem c))) := by
  refine measurable_to_countable fun rem₀ ↦ ?_
  set cStar : Fin M × Fin 3 := argminChannel (fun c ↦ channelWaitTime (r c) (rem₀ c))
  have hmeas : ∀ c : Fin M × Fin 3,
      Measurable (fun rem : Fin M × Fin 3 → ℝ≥0 ↦ channelWaitTime (r c) (rem c)) :=
    fun c ↦ (measurable_channelWaitTime (r c)).comp (measurable_pi_apply c)
  have heq : (fun rem : Fin M × Fin 3 → ℝ≥0 ↦
        argminChannel (fun c ↦ channelWaitTime (r c) (rem c))) ⁻¹' {cStar} =
      ⋂ c : Fin M × Fin 3,
        (if finProdFinEquiv c < finProdFinEquiv cStar then
          {rem | channelWaitTime (r cStar) (rem cStar) < channelWaitTime (r c) (rem c)}
         else
          {rem | channelWaitTime (r cStar) (rem cStar) ≤ channelWaitTime (r c) (rem c)}) := by
    ext rem
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, argminChannel_eq_iff]
    constructor
    · rintro ⟨hle, hlt⟩ c
      split_ifs with hc
      · exact hlt c hc
      · exact hle c
    · intro h
      refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
      · have hc' := h c
        split_ifs at hc'
        · exact hc'.le
        · exact hc'
      · have hc' := h c
        rw [ite_eq_left hc] at hc'
        exact hc'
  rw [heq]
  refine MeasurableSet.iInter fun c ↦ ?_
  split_ifs
  · exact measurableSet_lt (hmeas cStar) (hmeas c)
  · exact measurableSet_le (hmeas cStar) (hmeas c)

/-- Independent unit-exponential residual clock law on `Fin M × Fin 3 → ℝ≥0`. -/
def coupledNRMClockLaw (M : ℕ) : Measure (Fin M × Fin 3 → ℝ≥0) :=
  Measure.pi fun _ : Fin M × Fin 3 ↦ TauCeti.Probability.nnrealExpMeasure 1

theorem coupledNRMClockLaw_def (M : ℕ) :
    coupledNRMClockLaw M =
      Measure.pi fun _ : Fin M × Fin 3 ↦ TauCeti.Probability.nnrealExpMeasure 1 := by rfl

instance instIsProbabilityMeasureCoupledNRMClockLaw (M : ℕ) :
    IsProbabilityMeasure (coupledNRMClockLaw M) := by
  rw [coupledNRMClockLaw_def]
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  infer_instance

/-- Measurability of `repairedCoupledNRMStepMap net θ p` in the clock vector `rem`. -/
theorem measurable_repairedCoupledNRMStepMap (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    Measurable (repairedCoupledNRMStepMap net θ p) := by
  cases M with
  | zero =>
    change Measurable fun _ : Fin 0 × Fin 3 → ℝ≥0 ↦ (p, (⊤ : ℝ≥0∞))
    exact measurable_const
  | succ m =>
    let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let r : Fin (m + 1) × Fin 3 → ℝ := fun c ↦
      ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p
    have hwait : ∀ c : Fin (m + 1) × Fin 3,
        Measurable (fun rem : Fin (m + 1) × Fin 3 → ℝ≥0 ↦ channelWaitTime (r c) (rem c)) :=
      fun c ↦ (measurable_channelWaitTime (r c)).comp (measurable_pi_apply c)
    have hdt : Measurable (fun rem : Fin (m + 1) × Fin 3 → ℝ≥0 ↦
        ⨅ c : Fin (m + 1) × Fin 3, channelWaitTime (r c) (rem c)) :=
      Measurable.iInf hwait
    have hargmin := measurable_argminChannel r
    have hupd : Measurable (fun rem : Fin (m + 1) × Fin 3 → ℝ≥0 ↦
        updateCoupledState net p
          (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).1
          (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).2) :=
      (measurable_of_countable (fun c : Fin (m + 1) × Fin 3 ↦
        updateCoupledState net p c.1 c.2)).comp hargmin
    have hstate : Measurable (fun rem : Fin (m + 1) × Fin 3 → ℝ≥0 ↦
        if (⨅ c, channelWaitTime (r c) (rem c)) = ⊤ then p
        else updateCoupledState net p
          (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).1
          (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).2) :=
      Measurable.ite (hdt (measurableSet_singleton ⊤)) measurable_const hupd
    have hmap_eq : repairedCoupledNRMStepMap net θ p = fun rem ↦
        (if (⨅ c, channelWaitTime (r c) (rem c)) = ⊤ then p
         else updateCoupledState net p
           (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).1
           (argminChannel fun c ↦ channelWaitTime (r c) (rem c)).2,
         ⨅ c : Fin (m + 1) × Fin 3, channelWaitTime (r c) (rem c)) := by
      funext rem
      dsimp only [repairedCoupledNRMStepMap, repairedNextReactionCoupledNRM]
      simp only [Pi.zero_apply, tsub_zero]
      rfl
    rw [hmap_eq]
    exact hstate.prodMk hdt

theorem measurable_repairedNextReactionCoupledNRM_nextChannel [NeZero M]
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    Measurable (fun q : (Fin M × Fin 3 → ℝ≥0) × (Fin M × Fin 3 → ℝ≥0) × ℝ≥0 ↦
      (repairedNextReactionCoupledNRM net θ p q.1 q.2.1 q.2.2).nextChannel) := by
  let r : Fin M × Fin 3 → ℝ := fun c ↦
    ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ) c p
  have hsub : Measurable (fun q : (Fin M × Fin 3 → ℝ≥0) × (Fin M × Fin 3 → ℝ≥0) × ℝ≥0 ↦
      fun c ↦ q.2.1 c - q.1 c) :=
    measurable_pi_iff.mpr fun c ↦
      ((measurable_pi_apply c).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_pi_apply c).comp measurable_fst)
  exact (measurable_argminChannel r).comp hsub

theorem coupledNRMClockLaw_tie_null {M : ℕ} {r : Fin M × Fin 3 → ℝ}
    {c₀ c₁ : Fin M × Fin 3} (hne : c₀ ≠ c₁) (hr₀ : 0 < r c₀) (hr₁ : 0 < r c₁) :
    coupledNRMClockLaw M
        {rem | channelWaitTime (r c₀) (rem c₀) = channelWaitTime (r c₁) (rem c₁)} = 0 := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let μ₁ := TauCeti.Probability.nnrealExpMeasure 1
  have hmp : MeasurePreserving (fun rem : Fin M × Fin 3 → ℝ≥0 ↦ (rem c₀, rem c₁))
      (coupledNRMClockLaw M) (μ₁.prod μ₁) :=
    TauCeti.measurePreserving_eval_pair (fun _ ↦ μ₁) hne
  let S : Set (ℝ≥0 × ℝ≥0) :=
    {q | channelWaitTime (r c₀) q.1 = channelWaitTime (r c₁) q.2}
  have hmS : MeasurableSet S :=
    measurableSet_eq_fun
      ((measurable_channelWaitTime (r c₀)).comp measurable_fst)
      ((measurable_channelWaitTime (r c₁)).comp measurable_snd)
  have hpre : (fun rem : Fin M × Fin 3 → ℝ≥0 ↦ (rem c₀, rem c₁)) ⁻¹' S =
      {rem | channelWaitTime (r c₀) (rem c₀) = channelWaitTime (r c₁) (rem c₁)} := rfl
  rw [← hpre, hmp.measure_preimage hmS.nullMeasurableSet, Measure.prod_apply hmS]
  have hae : (fun x₀ ↦ μ₁ (Prod.mk x₀ ⁻¹' S)) = fun _ ↦ 0 := funext fun x₀ ↦ by
    have hslice : Prod.mk x₀ ⁻¹' S = {(x₀ / Real.toNNReal (r c₀)) * Real.toNNReal (r c₁)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, S,
        channelWaitTime_of_pos hr₀, channelWaitTime_of_pos hr₁, ENNReal.coe_inj]
      rw [eq_comm, div_eq_iff (Real.toNNReal_pos.mpr hr₁).ne', eq_comm]
    rw [hslice]
    exact nnrealExpMeasure_one_nullSingleton _
  rw [hae, lintegral_zero]

theorem coupledNRMClockLaw_wait_zero_null {M : ℕ} [NeZero M] (r : Fin M × Fin 3 → ℝ) :
    coupledNRMClockLaw M {rem | (⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c)) = 0} = 0 := by
  have hsub : {rem : Fin M × Fin 3 → ℝ≥0 |
        (⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c)) = 0} ⊆
      ⋃ c : Fin M × Fin 3, {rem | rem c = 0} := by
    intro rem h0
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at h0 ⊢
    obtain ⟨c₀, hc₀⟩ := exists_eq_ciInf_of_finite (f := fun c ↦ channelWaitTime (r c) (rem c))
    refine ⟨c₀, ?_⟩
    have hcw : channelWaitTime (r c₀) (rem c₀) = 0 := hc₀.trans h0
    by_cases hr : 0 < r c₀
    · rw [channelWaitTime_of_pos hr, ENNReal.coe_eq_zero,
        div_eq_zero_iff] at hcw
      rcases hcw with hrem | hden
      · exact hrem
      · exact False.elim ((Real.toNNReal_pos.mpr hr).ne' hden)
    · rw [channelWaitTime_of_nonpos (not_lt.mp hr)] at hcw
      exact False.elim (ENNReal.top_ne_zero hcw)
  refine measure_mono_null hsub (measure_iUnion_null fun c₀ ↦ ?_)
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hpre : (fun rem : Fin M × Fin 3 → ℝ≥0 ↦ rem c₀) ⁻¹' ({0} : Set ℝ≥0) =
      {rem | rem c₀ = 0} := rfl
  have hmp : MeasurePreserving (fun rem : Fin M × Fin 3 → ℝ≥0 ↦ rem c₀)
      (coupledNRMClockLaw M) (TauCeti.Probability.nnrealExpMeasure 1) :=
    measurePreserving_eval (fun _ ↦ TauCeti.Probability.nnrealExpMeasure 1) c₀
  rw [← hpre, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
  exact nnrealExpMeasure_one_nullSingleton 0

private lemma coupledNRMClockLaw_jointEvent {M : ℕ} [NeZero M] {r : Fin M × Fin 3 → ℝ}
    (hr_nn : ∀ c, 0 ≤ r c) {c₀ : Fin M × Fin 3} (hr₀ : 0 < r c₀) (t : ℝ≥0) :
    coupledNRMClockLaw M
        {rem | argminChannel (fun c ↦ channelWaitTime (r c) (rem c)) = c₀ ∧
          (t : ℝ≥0∞) < ⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c)} =
      ENNReal.ofReal (r c₀ / (∑ c : Fin M × Fin 3, r c) *
        Real.exp (-((∑ c : Fin M × Fin 3, r c) * (t : ℝ)))) := by
  let Λ : ℝ := ∑ c : Fin M × Fin 3, r c
  have hΛ_pos : 0 < Λ :=
    lt_of_lt_of_le hr₀ (Finset.single_le_sum (fun c _ ↦ hr_nn c) (Finset.mem_univ c₀))
  let strictEv : Set (Fin M × Fin 3 → ℝ≥0) :=
    {rem | (t : ℝ≥0∞) < channelWaitTime (r c₀) (rem c₀) ∧
      ∀ c : Fin M × Fin 3, c ≠ c₀ →
        channelWaitTime (r c₀) (rem c₀) < channelWaitTime (r c) (rem c)}
  let jointEv : Set (Fin M × Fin 3 → ℝ≥0) :=
    {rem | argminChannel (fun c ↦ channelWaitTime (r c) (rem c)) = c₀ ∧
      (t : ℝ≥0∞) < ⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c)}
  have hsub1 : strictEv ⊆ jointEv := by
    rintro rem ⟨ht, hlt⟩
    have harg : argminChannel (fun c ↦ channelWaitTime (r c) (rem c)) = c₀ :=
      (argminChannel_eq_iff _ c₀).mpr ⟨fun c ↦ by
        rcases eq_or_ne c c₀ with rfl | hne
        · exact le_rfl
        · exact (hlt c hne).le, fun c _ ↦ hlt c (by
          intro heq; subst heq; exact lt_irrefl _ (by assumption))⟩
    have hinf : (⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c)) =
        channelWaitTime (r c₀) (rem c₀) := by
      rw [← harg]; exact (argminChannel_apply_eq_iInf _).symm
    exact ⟨harg, hinf ▸ ht⟩
  have hsub2 : jointEv \ strictEv ⊆
      ⋃ c : {c : Fin M × Fin 3 // c ≠ c₀ ∧ 0 < r c},
        {rem | channelWaitTime (r c₀) (rem c₀) = channelWaitTime (r c.1) (rem c.1)} := by
    rintro rem ⟨⟨harg, ht⟩, hnstrict⟩
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_lt, strictEv] at hnstrict
    have hinf : channelWaitTime (r c₀) (rem c₀) =
        ⨅ c : Fin M × Fin 3, channelWaitTime (r c) (rem c) := by
      rw [← harg]
      exact argminChannel_apply_eq_iInf (fun c ↦ channelWaitTime (r c) (rem c))
    have ht₀ : (t : ℝ≥0∞) < channelWaitTime (r c₀) (rem c₀) := hinf ▸ ht
    obtain ⟨c₁, hc₁_ne, hle⟩ := hnstrict ht₀
    have hc₁_le : channelWaitTime (r c₁) (rem c₁) ≤ channelWaitTime (r c₀) (rem c₀) := hle
    have hc₀_le : channelWaitTime (r c₀) (rem c₀) ≤ channelWaitTime (r c₁) (rem c₁) := by
      rw [hinf]; exact iInf_le _ c₁
    have heq_wait : channelWaitTime (r c₀) (rem c₀) = channelWaitTime (r c₁) (rem c₁) :=
      le_antisymm hc₀_le hc₁_le
    have hc₁_pos : 0 < r c₁ := by
      by_contra hnot
      rw [channelWaitTime_of_nonpos (not_lt.mp hnot), channelWaitTime_of_pos hr₀] at heq_wait
      exact ENNReal.coe_ne_top heq_wait
    exact Set.mem_iUnion.mpr ⟨⟨c₁, hc₁_ne, hc₁_pos⟩, heq_wait⟩
  have hnull_diff : coupledNRMClockLaw M (jointEv \ strictEv) = 0 :=
    measure_mono_null hsub2 (measure_iUnion_null fun c ↦
      coupledNRMClockLaw_tie_null c.2.1.symm hr₀ c.2.2)
  have hm_strict : MeasurableSet strictEv := by
    have hwait : ∀ c, Measurable fun rem : Fin M × Fin 3 → ℝ≥0 ↦ channelWaitTime (r c) (rem c) :=
      fun c ↦ (measurable_channelWaitTime (r c)).comp (measurable_pi_apply c)
    have h1 : MeasurableSet {rem : Fin M × Fin 3 → ℝ≥0 |
        (t : ℝ≥0∞) < channelWaitTime (r c₀) (rem c₀)} :=
      measurableSet_lt measurable_const (hwait c₀)
    have h2 : MeasurableSet {rem : Fin M × Fin 3 → ℝ≥0 |
        ∀ c : Fin M × Fin 3, c ≠ c₀ →
          channelWaitTime (r c₀) (rem c₀) < channelWaitTime (r c) (rem c)} := by
      have h_eq : {rem : Fin M × Fin 3 → ℝ≥0 |
          ∀ c : Fin M × Fin 3, c ≠ c₀ →
            channelWaitTime (r c₀) (rem c₀) < channelWaitTime (r c) (rem c)} =
          ⋂ c : {c : Fin M × Fin 3 // c ≠ c₀},
            {rem : Fin M × Fin 3 → ℝ≥0 |
              channelWaitTime (r c₀) (rem c₀) < channelWaitTime (r c.1) (rem c.1)} := by
        ext rem; simp
      rw [h_eq]
      exact MeasurableSet.iInter fun c ↦ measurableSet_lt (hwait c₀) (hwait c.1)
    exact h1.inter h2
  have heq_meas : coupledNRMClockLaw M jointEv = coupledNRMClockLaw M strictEv := by
    have hle1 : coupledNRMClockLaw M strictEv ≤ coupledNRMClockLaw M jointEv :=
      measure_mono hsub1
    have hle2 : coupledNRMClockLaw M jointEv ≤
        coupledNRMClockLaw M strictEv + coupledNRMClockLaw M (jointEv \ strictEv) := by
      calc coupledNRMClockLaw M jointEv
          ≤ coupledNRMClockLaw M (strictEv ∪ (jointEv \ strictEv)) :=
            measure_mono fun x hx ↦ by
              by_cases hxs : x ∈ strictEv
              · exact Or.inl hxs
              · exact Or.inr ⟨hx, hxs⟩
        _ ≤ coupledNRMClockLaw M strictEv + coupledNRMClockLaw M (jointEv \ strictEv) :=
            measure_union_le _ _
    rw [hnull_diff, add_zero] at hle2
    exact le_antisymm hle2 hle1
  rw [heq_meas]
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let μ₁ := TauCeti.Probability.nnrealExpMeasure 1
  let otherTy := {c : Fin M × Fin 3 // c ≠ c₀}
  have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin M × Fin 3 ↦ μ₁) c₀
  let prodEv : Set (ℝ≥0 × (otherTy → ℝ≥0)) :=
    {q | (t : ℝ≥0∞) < channelWaitTime (r c₀) q.1 ∧
      ∀ j : otherTy, channelWaitTime (r c₀) q.1 < channelWaitTime (r j.1) (q.2 j)}
  have hpre : Equiv.piSplitAt c₀ (fun _ : Fin M × Fin 3 ↦ ℝ≥0) ⁻¹' prodEv = strictEv := by
    ext rem
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.piSplitAt_apply, prodEv, strictEv]
    constructor
    · rintro ⟨ht, hall⟩
      exact ⟨ht, fun c hne ↦ hall ⟨c, hne⟩⟩
    · rintro ⟨ht, hall⟩
      exact ⟨ht, fun j ↦ hall j.1 j.2⟩
  have hm_prodEv : MeasurableSet prodEv := by
    have h1 : MeasurableSet {q : ℝ≥0 × (otherTy → ℝ≥0) |
        (t : ℝ≥0∞) < channelWaitTime (r c₀) q.1} :=
      measurableSet_lt measurable_const ((measurable_channelWaitTime (r c₀)).comp measurable_fst)
    have h2 : MeasurableSet {q : ℝ≥0 × (otherTy → ℝ≥0) |
        ∀ j : otherTy, channelWaitTime (r c₀) q.1 < channelWaitTime (r j.1) (q.2 j)} := by
      have h_eq : {q : ℝ≥0 × (otherTy → ℝ≥0) |
          ∀ j : otherTy, channelWaitTime (r c₀) q.1 < channelWaitTime (r j.1) (q.2 j)} =
          ⋂ j : otherTy, {q : ℝ≥0 × (otherTy → ℝ≥0) |
            channelWaitTime (r c₀) q.1 < channelWaitTime (r j.1) (q.2 j)} := by
        ext q; simp
      rw [h_eq]
      exact MeasurableSet.iInter fun j : otherTy ↦ measurableSet_lt
        ((measurable_channelWaitTime (r c₀)).comp measurable_fst)
        ((measurable_channelWaitTime (r j.1)).comp ((measurable_pi_apply j).comp measurable_snd))
    exact h1.inter h2
  rw [coupledNRMClockLaw_def, ← hpre, hmp.measure_preimage hm_prodEv.nullMeasurableSet,
    Measure.prod_apply hm_prodEv]
  let Λ_other : ℝ := ∑ j : otherTy, r j.1
  have hΛ_sum : r c₀ + Λ_other = Λ := by
    dsimp only [Λ_other, Λ]
    have hsplit := Finset.add_sum_erase Finset.univ r (Finset.mem_univ c₀)
    rw [← hsplit]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h) (fun c hc ↦ ⟨⟨c, (Finset.mem_erase.mp hc).1⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hslice_eq : ∀ x₀ : ℝ≥0,
      (Measure.pi fun _ : otherTy ↦ μ₁) (Prod.mk x₀ ⁻¹' prodEv) =
        if (t : ℝ≥0∞) < channelWaitTime (r c₀) x₀ then
          ENNReal.ofReal (Real.exp (-(Λ_other * ((x₀ : ℝ) / r c₀))))
        else 0 := fun x₀ ↦ by
    by_cases ht : (t : ℝ≥0∞) < channelWaitTime (r c₀) x₀
    · rw [ite_eq_left ht]
      have hpi : Prod.mk x₀ ⁻¹' prodEv =
          Set.univ.pi fun j : otherTy ↦ {y : ℝ≥0 | channelWaitTime (r c₀) x₀ <
            channelWaitTime (r j.1) y} := by
        ext w; simp [prodEv, ht]
      rw [hpi, Measure.pi_pi]
      have hfac : ∀ j : otherTy,
          μ₁ {y : ℝ≥0 | channelWaitTime (r c₀) x₀ < channelWaitTime (r j.1) y} =
            ENNReal.ofReal (Real.exp (-(r j.1 * ((x₀ : ℝ) / r c₀)))) := fun j ↦ by
        rcases (hr_nn j.1).eq_or_lt with hj0 | hjpos
        · have huniv : {y : ℝ≥0 | channelWaitTime (r c₀) x₀ < channelWaitTime (r j.1) y} =
              Set.univ := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            rw [channelWaitTime_of_pos hr₀, channelWaitTime_of_nonpos hj0.symm.le]
            exact ENNReal.coe_lt_top
          rw [huniv, measure_univ, ← hj0]
          simp
        · rw [channelWaitTime_of_pos hr₀]
          have htail := tail_div_nnrealExpMeasure_one hjpos (x₀ / Real.toNNReal (r c₀))
          simpa [μ₁, Real.coe_toNNReal (r c₀) hr₀.le] using htail
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      congr 1
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    · rw [ite_eq_right ht]
      have hemp : Prod.mk x₀ ⁻¹' prodEv = ∅ := by
        ext w; simp [prodEv, ht]
      rw [hemp, measure_empty]
  rw [lintegral_congr hslice_eq]
  have hmap_exp : (∫⁻ x₀ : ℝ≥0,
        (if (t : ℝ≥0∞) < channelWaitTime (r c₀) x₀ then
          ENNReal.ofReal (Real.exp (-(Λ_other * ((x₀ : ℝ) / r c₀))))
        else 0) ∂μ₁) =
      ∫⁻ u : ℝ,
        (if (t : ℝ≥0∞) < channelWaitTime (r c₀) u.toNNReal then
          ENNReal.ofReal (Real.exp (-(Λ_other * ((u.toNNReal : ℝ) / r c₀))))
        else 0) ∂expMeasure 1 := by
    dsimp only [μ₁]
    rw [TauCeti.Probability.nnrealExpMeasure_def, lintegral_map]
    · refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_lt measurable_const (measurable_channelWaitTime (r c₀))
      · refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
        exact (measurable_const.mul (measurable_coe_nnreal_real.div_const _)).neg
    · exact measurable_real_toNNReal
  rw [hmap_exp]
  let g : ℝ → ℝ := fun u ↦
    if r c₀ * (t : ℝ) < u then Real.exp (-(Λ_other * (u / r c₀))) else 0
  have hae_g : (fun u : ℝ ↦
        if (t : ℝ≥0∞) < channelWaitTime (r c₀) u.toNNReal then
          ENNReal.ofReal (Real.exp (-(Λ_other * ((u.toNNReal : ℝ) / r c₀))))
        else 0) =ᵐ[expMeasure 1] fun u ↦ ENNReal.ofReal (g u) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
    have hcond : (t : ℝ≥0∞) < channelWaitTime (r c₀) u.toNNReal ↔ r c₀ * (t : ℝ) < u := by
      rw [channelWaitTime_of_pos hr₀, ENNReal.coe_lt_coe,
        lt_div_iff₀ (Real.toNNReal_pos.mpr hr₀), Real.lt_toNNReal_iff_coe_lt]
      push_cast
      rw [Real.coe_toNNReal (r c₀) hr₀.le, mul_comm]
    rw [Real.coe_toNNReal u hu.le]
    by_cases hlt : r c₀ * (t : ℝ) < u
    · simp only [g, ite_eq_left hlt, ite_eq_left (hcond.mpr hlt)]
    · simp only [g, ite_eq_right hlt, ite_eq_right (hcond.not.mpr hlt), ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hae_g]
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_id.div_const _)).neg))
      measurable_const
  have hg_nn : 0 ≤ᵐ[expMeasure 1] g := ae_of_all _ fun u ↦ by
    dsimp only [g]; split_ifs <;> positivity
  have hg_int : Integrable g (expMeasure 1) := by
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    refine Integrable.of_mem_Icc (0 : ℝ) 1 hg_meas.aemeasurable (ae_of_all _ fun u ↦ ?_)
    dsimp only [g]
    split_ifs with hlt
    · have harg_le : -(Λ_other * (u / r c₀)) ≤ 0 := by
        have hΛo_nn : 0 ≤ Λ_other := Finset.sum_nonneg fun j _ ↦ hr_nn j.1
        have hu_nn : 0 ≤ u := le_trans (mul_nonneg hr₀.le t.2) hlt.le
        have := div_nonneg hu_nn hr₀.le
        linarith [mul_nonneg hΛo_nn this]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr harg_le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  congr 1
  let a : ℝ := Λ / r c₀
  have ha : 0 < a := div_pos hΛ_pos hr₀
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos g]
  have hcongr_Ioi : Set.EqOn
      (fun u ↦ (1 * Real.exp (-(1 * u))) • g u)
      (fun u ↦ a⁻¹ * ((a * Real.exp (-(a * u))) •
        (if r c₀ * (t : ℝ) < u then (1 : ℝ) else 0))) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only [g, smul_eq_mul]
    split_ifs with hlt
    · have ha_ne : a ≠ 0 := ha.ne'
      have hexp_eq : Real.exp (-(1 * u)) * Real.exp (-(Λ_other * (u / r c₀))) =
          Real.exp (-(a * u)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [a]
        have hr0_ne : r c₀ ≠ 0 := hr₀.ne'
        rw [← hΛ_sum]
        field_simp [hr0_ne]
        ring
      calc (1 * Real.exp (-(1 * u))) * Real.exp (-(Λ_other * (u / r c₀)))
          = Real.exp (-(a * u)) := by rw [one_mul, hexp_eq]
        _ = a⁻¹ * (a * Real.exp (-(a * u)) * 1) := by field_simp [ha_ne]
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi, integral_const_mul,
    ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi ha]
  have hind : (fun u : ℝ ↦ if r c₀ * (t : ℝ) < u then (1 : ℝ) else 0) =
      Set.indicator (Set.Ioi (r c₀ * (t : ℝ))) 1 := by
    ext u; simp [Set.indicator]
  rw [hind, integral_indicator_one measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_expMeasure ha (r c₀ * (t : ℝ)),
    ite_eq_left (mul_nonneg hr₀.le t.coe_nonneg)]
  have hr0_ne : r c₀ ≠ 0 := hr₀.ne'
  have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
  dsimp only [a]
  rw [inv_div]
  congr 1
  congr 2
  field_simp [hr0_ne]
  dsimp only [Λ]
  ring

/-- **Exactness of the repaired coupled mNRM** (`Algorithms 10–12`): under nonnegative propensities
`hnn`, pushing `coupledNRMClockLaw M` forward along `repairedCoupledNRMStepMap net θ p` yields
`ProbabilityTheory.jumpChainKernel (splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
(splitCouplingRate (net.srnRate θ) (net.srnRate θ)) (p, t_prev)` identically for all
`M : ℕ`, `θ`, `p`, and `t_prev : ℝ≥0∞`. -/
theorem repairedCoupledNRMStep_eq_jumpChainKernel {net : ReactionNetwork N M d}
    {θ : Fin d → ℝ} {p : (Fin N → ℕ) × (Fin N → ℕ)}
    (hnn : ∀ k : Fin M, ∀ x : Fin N → ℕ, 0 ≤ net.propensity k x θ) (t_prev : ℝ≥0∞) :
    (coupledNRMClockLaw M).map (repairedCoupledNRMStepMap net θ p) =
      ProbabilityTheory.jumpChainKernel
        (ProbabilityTheory.splitCouplingJumpMap net.srnJumpMap net.srnJumpMap)
        (ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ))
        (p, t_prev) := by
  let ΔC := ProbabilityTheory.splitCouplingJumpMap net.srnJumpMap net.srnJumpMap
  let rC := ProbabilityTheory.splitCouplingRate (net.srnRate θ) (net.srnRate θ)
  have hrC_nn : ∀ c : Fin M × Fin 3, 0 ≤ rC c p := fun c ↦ by
    refine ProbabilityTheory.splitCouplingRate_nonneg ?_ ?_
    · rw [ReactionNetwork.srnRate_apply]; exact hnn c.1 p.1
    · rw [ReactionNetwork.srnRate_apply]; exact hnn c.1 p.2
  rw [ProbabilityTheory.jumpChainKernel_apply]
  rcases M with _ | m
  · have htot0 : ProbabilityTheory.totalJumpRate rC p = 0 := by
      simp [ProbabilityTheory.totalJumpRate_apply]
    have hstep_dir : ProbabilityTheory.jumpStepKernel ΔC rC p = Measure.dirac p := by
      refine Measure.ext_of_singleton fun y ↦ ?_
      rw [ProbabilityTheory.jumpStepKernel_apply_singleton hrC_nn y,
        ite_eq_right (by rw [htot0]; exact lt_irrefl 0)]
    have hwait_dir : ProbabilityTheory.waitingKernel rC p = Measure.dirac (⊤ : ℝ≥0∞) := by
      rw [ProbabilityTheory.waitingKernel_def, ite_eq_right (by rw [htot0]; exact lt_irrefl 0)]
    rw [hstep_dir, hwait_dir, Measure.dirac_prod_dirac]
    have hmap_const : (repairedCoupledNRMStepMap net θ p : (Fin 0 × Fin 3 → ℝ≥0) → _) =
        fun _ ↦ (p, (⊤ : ℝ≥0∞)) := rfl
    rw [hmap_const, Measure.map_const, measure_univ, one_smul]
  · let _ : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let r : Fin (m + 1) × Fin 3 → ℝ := fun c ↦ rC c p
    let Λ : ℝ := ProbabilityTheory.totalJumpRate rC p
    have hΛ_eq : Λ = ∑ c : Fin (m + 1) × Fin 3, r c := rfl
    by_cases hΛ_pos : 0 < Λ
    · have hΛ_pos' : 0 < ∑ c : Fin (m + 1) × Fin 3, r c := hΛ_eq ▸ hΛ_pos
      obtain ⟨c₁, _, hc₁_pos⟩ : ∃ c ∈ Finset.univ, 0 < r c := by
        by_contra hnot
        push Not at hnot
        have hle0 : ∑ c : Fin (m + 1) × Fin 3, r c ≤ 0 :=
          Finset.sum_nonpos fun c hc ↦ hnot c hc
        exact hle0.not_gt hΛ_pos'
      let channelPMF : PMF (Fin (m + 1) × Fin 3) :=
        PMF.ofFintype (fun c ↦ ENNReal.ofReal (r c / Λ)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ div_nonneg (hrC_nn c) hΛ_pos.le),
            ← Finset.sum_div, ← hΛ_eq, div_self hΛ_pos.ne', ENNReal.ofReal_one])
      let pairMap : (Fin (m + 1) × Fin 3 → ℝ≥0) → (Fin (m + 1) × Fin 3) × ℝ≥0∞ :=
        fun rem ↦ (argminChannel (fun c ↦ channelWaitTime (r c) (rem c)),
          ⨅ c : Fin (m + 1) × Fin 3, channelWaitTime (r c) (rem c))
      have hm_pair : Measurable pairMap :=
        (measurable_argminChannel r).prodMk
          (Measurable.iInf fun c ↦ (measurable_channelWaitTime (r c)).comp (measurable_pi_apply c))
      let μ_pair : Measure ((Fin (m + 1) × Fin 3) × ℝ≥0∞) :=
        (coupledNRMClockLaw (m + 1)).map pairMap
      let ν_pair : Measure ((Fin (m + 1) × Fin 3) × ℝ≥0∞) :=
        channelPMF.toMeasure.prod (ProbabilityTheory.waitingKernel rC p)
      have hpair_eq : μ_pair = ν_pair := by
        have hslice : ∀ c₀ : Fin (m + 1) × Fin 3,
            (μ_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd =
              (ν_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd := fun c₀ ↦ by
          let μ_c := (μ_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd
          let ν_c := (ν_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd
          have hμ_apply : ∀ B : Set ℝ≥0∞, MeasurableSet B →
              μ_c B = μ_pair ({c₀} ×ˢ B) := fun B hB ↦ by
            rw [Measure.map_apply measurable_snd hB,
              Measure.restrict_apply (hB.preimage measurable_snd)]
            congr 1; ext q; simp [Set.mem_prod, and_comm]
          have hν_apply : ∀ B : Set ℝ≥0∞, MeasurableSet B →
              ν_c B = ν_pair ({c₀} ×ˢ B) := fun B hB ↦ by
            rw [Measure.map_apply measurable_snd hB,
              Measure.restrict_apply (hB.preimage measurable_snd)]
            congr 1; ext q; simp [Set.mem_prod, and_comm]
          have hIoi : ∀ u : ℝ≥0∞, μ_c (Set.Ioi u) = ν_c (Set.Ioi u) := fun u ↦ by
            rw [hμ_apply _ measurableSet_Ioi, hν_apply _ measurableSet_Ioi]
            rcases eq_or_ne u ⊤ with rfl | hu_ne
            · simp
            · lift u to ℝ≥0 using hu_ne
              have hpre_ev : pairMap ⁻¹' ({c₀} ×ˢ Set.Ioi (u : ℝ≥0∞)) =
                  {rem | argminChannel (fun c ↦ channelWaitTime (r c) (rem c)) = c₀ ∧
                    (u : ℝ≥0∞) < ⨅ c, channelWaitTime (r c) (rem c)} := by
                ext rem; simp [pairMap, Set.mem_prod]
              dsimp only [μ_pair, ν_pair]
              rw [Measure.map_apply hm_pair ((measurableSet_singleton c₀).prod measurableSet_Ioi),
                hpre_ev, Measure.prod_prod,
                PMF.toMeasure_apply_singleton _ c₀ (measurableSet_singleton c₀),
                PMF.ofFintype_apply]
              have hwk := ProbabilityTheory.waitingKernel_Ioi (Φ := rC) (x := p) hΛ_pos.le
                u.coe_nonneg
              rw [ENNReal.ofReal_coe_nnreal] at hwk
              rw [hwk]
              by_cases hr₀ : 0 < r c₀
              · rw [coupledNRMClockLaw_jointEvent hrC_nn hr₀ u, ← hΛ_eq,
                  ← ENNReal.ofReal_mul (div_nonneg hr₀.le hΛ_pos.le)]
                dsimp only [r, Λ]
                congr 1
                ring
              · have hr₀_eq : r c₀ = 0 := le_antisymm (not_lt.mp hr₀) (hrC_nn c₀)
                have hemp : {rem : Fin (m + 1) × Fin 3 → ℝ≥0 |
                    argminChannel (fun c ↦ channelWaitTime (r c) (rem c)) = c₀ ∧
                    (u : ℝ≥0∞) < ⨅ c, channelWaitTime (r c) (rem c)} = ∅ := by
                  ext rem
                  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨harg, _⟩
                  have hmin : channelWaitTime (r c₀) (rem c₀) ≤ channelWaitTime (r c₁) (rem c₁) :=
                    harg ▸ argminChannel_le (fun c ↦ channelWaitTime (r c) (rem c)) c₁
                  rw [channelWaitTime_of_nonpos hr₀_eq.le, channelWaitTime_of_pos hc₁_pos] at hmin
                  exact ENNReal.coe_ne_top (top_le_iff.mp hmin)
                rw [hemp, measure_empty, hr₀_eq, zero_div, ENNReal.ofReal_zero, zero_mul]
          have hzero_μ : μ_c {0} = 0 := by
            rw [hμ_apply _ (measurableSet_singleton 0)]
            dsimp only [μ_pair]
            rw [Measure.map_apply hm_pair
              ((measurableSet_singleton c₀).prod (measurableSet_singleton 0))]
            refine measure_mono_null (fun rem hrem ↦ ?_) (coupledNRMClockLaw_wait_zero_null r)
            exact hrem.2
          have hzero_ν : ν_c {0} = 0 := by
            rw [hν_apply _ (measurableSet_singleton 0)]
            dsimp only [ν_pair]
            rw [Measure.prod_prod]
            have h := ae_iff.mp
              ((ProbabilityTheory.waitingKernel_ae_pos rC p).mono fun w hw ↦ hw.ne')
            have hw0 : ProbabilityTheory.waitingKernel rC p {0} = 0 := by
              convert h using 2
              ext a
              simp
            rw [hw0, mul_zero]
          have huniv : μ_c Set.univ = ν_c Set.univ := by
            have hdecomp : (Set.univ : Set ℝ≥0∞) = {0} ∪ Set.Ioi 0 := by
              ext w
              simp
            have hdisj : Disjoint ({0} : Set ℝ≥0∞) (Set.Ioi 0) :=
              Set.disjoint_singleton_left.mpr (by simp)
            rw [hdecomp, measure_union hdisj measurableSet_Ioi,
              measure_union hdisj measurableSet_Ioi, hzero_μ, hzero_ν, zero_add, zero_add,
              hIoi 0]
          have : IsFiniteMeasure μ_c := ⟨by
            rw [hμ_apply _ MeasurableSet.univ]
            exact measure_lt_top μ_pair _⟩
          refine MeasureTheory.ext_of_generate_finite (Set.range Set.Ioi)
            (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ≥0∞))
            isPiSystem_Ioi ?_ huniv
          rintro _ ⟨u, rfl⟩
          exact hIoi u
        refine Measure.ext fun E hE ↦ ?_
        have hdecomp : E = ⋃ c₀ : Fin (m + 1) × Fin 3, ({c₀} ×ˢ (Prod.mk c₀ ⁻¹' E)) := by
          ext q; simp
        have hdisj : Pairwise fun a b : Fin (m + 1) × Fin 3 ↦
            Disjoint ({a} ×ˢ (Prod.mk a ⁻¹' E)) ({b} ×ˢ (Prod.mk b ⁻¹' E)) := fun a b hab ↦
          Set.disjoint_left.mpr fun q hqa hqb ↦ hab (hqa.1.symm.trans hqb.1)
        have hmeas_c : ∀ c₀, MeasurableSet ({c₀} ×ˢ (Prod.mk c₀ ⁻¹' E)) := fun c₀ ↦
          (measurableSet_singleton c₀).prod (hE.preimage measurable_prodMk_left)
        rw [hdecomp, measure_iUnion hdisj hmeas_c, measure_iUnion hdisj hmeas_c]
        refine tsum_congr fun c₀ ↦ ?_
        have hpre_c : (μ_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd (Prod.mk c₀ ⁻¹' E) =
            μ_pair ({c₀} ×ˢ (Prod.mk c₀ ⁻¹' E)) := by
          rw [Measure.map_apply measurable_snd (hE.preimage measurable_prodMk_left),
            Measure.restrict_apply
              ((hE.preimage measurable_prodMk_left).preimage measurable_snd)]
          congr 1; ext q; simp [Set.mem_prod, and_comm]
        have hpre_ν : (ν_pair.restrict ({c₀} ×ˢ Set.univ)).map Prod.snd (Prod.mk c₀ ⁻¹' E) =
            ν_pair ({c₀} ×ˢ (Prod.mk c₀ ⁻¹' E)) := by
          rw [Measure.map_apply measurable_snd (hE.preimage measurable_prodMk_left),
            Measure.restrict_apply
              ((hE.preimage measurable_prodMk_left).preimage measurable_snd)]
          congr 1; ext q; simp [Set.mem_prod, and_comm]
        rw [← hpre_c, ← hpre_ν, hslice c₀]
      let g_push : (Fin (m + 1) × Fin 3) × ℝ≥0∞ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ :=
        Prod.map (fun c ↦ updateCoupledState net p c.1 c.2) id
      have hg_meas : Measurable g_push :=
        (measurable_of_countable
          (fun c : Fin (m + 1) × Fin 3 ↦ updateCoupledState net p c.1 c.2)).prodMap
          measurable_id
      have hg_comp : g_push ∘ pairMap = repairedCoupledNRMStepMap net θ p := by
        funext rem
        have hne_top : (⨅ c : Fin (m + 1) × Fin 3, channelWaitTime (r c) (rem c)) ≠ ⊤ := by
          have hle_c1 : (⨅ c, channelWaitTime (r c) (rem c)) ≤
              channelWaitTime (r c₁) (rem c₁) := iInf_le _ c₁
          rw [channelWaitTime_of_pos hc₁_pos] at hle_c1
          exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle_c1
        refine Prod.ext ?_ ?_
        · dsimp only [Function.comp_apply, g_push, pairMap, Prod.map_apply, id_eq,
            repairedCoupledNRMStepMap, repairedNextReactionCoupledNRM]
          simp only [Pi.zero_apply, tsub_zero]
          exact (ite_eq_right hne_top).symm
        · dsimp only [Function.comp_apply, g_push, pairMap, Prod.map_apply, id_eq,
            repairedCoupledNRMStepMap, repairedNextReactionCoupledNRM, r, rC]
          simp only [Pi.zero_apply, tsub_zero]
      rw [← hg_comp, ← Measure.map_map hg_meas hm_pair]
      change μ_pair.map g_push = _
      rw [hpair_eq]
      dsimp only [ν_pair, g_push]
      have hprob_ch : IsProbabilityMeasure channelPMF.toMeasure := inferInstance
      have hprob_w : IsProbabilityMeasure (ProbabilityTheory.waitingKernel rC p) := inferInstance
      rw [measure_prod_map_prod_mk channelPMF.toMeasure (ProbabilityTheory.waitingKernel rC p)
        (measurable_of_countable _) measurable_id, Measure.map_id]
      congr 1
      refine Measure.ext_of_singleton fun y ↦ ?_
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y),
        PMF.toMeasure_apply_fintype,
        ProbabilityTheory.jumpStepKernel_apply_singleton hrC_nn y, ite_eq_left hΛ_pos]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change _ = if ΔC c p = y then ENNReal.ofReal (r c / Λ) else 0
      by_cases hc : ΔC c p = y
      · have hmem :
            c ∈ (fun d : Fin (m + 1) × Fin 3 ↦ updateCoupledState net p d.1 d.2) ⁻¹' {y} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff, updateCoupledState_eq_splitCouplingJumpMap]
          exact hc
        rw [Set.indicator_of_mem hmem, ite_eq_left hc, PMF.ofFintype_apply]
      · have hnmem :
            c ∉ (fun d : Fin (m + 1) × Fin 3 ↦ updateCoupledState net p d.1 d.2) ⁻¹' {y} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff, updateCoupledState_eq_splitCouplingJumpMap]
          exact hc
        rw [Set.indicator_of_notMem hnmem, ite_eq_right hc]
    · have htot_le : ProbabilityTheory.totalJumpRate rC p ≤ 0 := not_lt.mp hΛ_pos
      have hr0 : ∀ c : Fin (m + 1) × Fin 3, r c = 0 := fun c ↦
        (ProbabilityTheory.totalJumpRate_eq_zero_iff hrC_nn).mp
          (le_antisymm htot_le (ProbabilityTheory.totalJumpRate_nonneg hrC_nn)) c
      have hstep_dir : ProbabilityTheory.jumpStepKernel ΔC rC p = Measure.dirac p := by
        refine Measure.ext_of_singleton fun y ↦ ?_
        rw [ProbabilityTheory.jumpStepKernel_apply_singleton hrC_nn y,
          ite_eq_right hΛ_pos]
      have hwait_dir : ProbabilityTheory.waitingKernel rC p = Measure.dirac (⊤ : ℝ≥0∞) := by
        rw [ProbabilityTheory.waitingKernel_def, ite_eq_right hΛ_pos]
      rw [hstep_dir, hwait_dir, Measure.dirac_prod_dirac]
      have hmap_const : repairedCoupledNRMStepMap net θ p = fun _ ↦ (p, (⊤ : ℝ≥0∞)) := by
        funext rem
        have hinf_top : (⨅ c : Fin (m + 1) × Fin 3, channelWaitTime (r c) (rem c)) = ⊤ :=
          iInf_eq_top.mpr fun c ↦ channelWaitTime_of_nonpos (hr0 c).le (rem c)
        refine Prod.ext ?_ ?_
        · dsimp only [repairedCoupledNRMStepMap, repairedNextReactionCoupledNRM]
          simp only [Pi.zero_apply, tsub_zero]
          exact ite_eq_left hinf_top
        · dsimp only [repairedCoupledNRMStepMap, repairedNextReactionCoupledNRM]
          simp only [Pi.zero_apply, tsub_zero]
          exact hinf_top
      rw [hmap_const, Measure.map_const, measure_univ, one_smul]

end CompetingExponentials

end CoupledNRM

end Papers.arxiv_2410_11471
