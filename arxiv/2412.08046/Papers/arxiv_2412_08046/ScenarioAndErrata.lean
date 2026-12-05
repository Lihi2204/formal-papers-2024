module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Joshua L. Pulsipher, Yixin
   Ye, Kyle Harshbarger, Scott Bury, Carl D. Laird, Ignacio E. Grossmann, "Optimal Reactive
   Operation of General Topology Supply Chain and Manufacturing Networks under Disruptions",
   arXiv:2412.08046, https://arxiv.org/abs/2412.08046. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08046.CaseStudy
public import Papers.arxiv_2412_08046.DisruptionsAndSensitivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disruption Scenarios, Benchmarks, and Source-Errata Counterexamples

Formalizes concrete reactive disruption scenarios on `dowNet`, benchmark identities from the model
presentation in `arXiv:2412.08046v1`, and compiling counterexamples for every statement discrepancy
documented in `README.md#formalization-notes` under standard Lean axioms:

- **Positive-delay PATP witness on `dowNet`**: multi-period recipe execution (`prodDelay = 1` at
  Plant 1 for `Fluid F`) satisfying `IsExtFeasible` and `IsProdDelayRepaired`.
- **Marine-shutdown + Plant-1-shutdown disruption witness on `dowNet`**: immediate disruption with
  air-freight rerouting (`W1 → W2`), active NID buffer-stock drawdown (`K = -1 < 0`), and active
  FID terminal inventory deviation (`Deviation = 2 > 0`), strictly enlarging reactive feasibility
  beyond `IsTerminalRecovery` and `IsInvLowerHard`.
- **Reflected displaced ReLU benchmark**: exact MILP behavior below (`I = 20`), at (`I = 50`), and
  above (`I = 80`) buffer threshold `I^L = 50` on `[0, 100]`.
- **Late-delivery penalty accumulation and zero-order cancellation**: general telescoping identity
  for single-order delayed fulfillment and strict profit suboptimality of `y = 1` when `δ = 0` and
  `λ^δ > 0`.
- **Source-errata counterexamples**:
  1. Time-varying shipping delays `τ = ![2, 1, 0]` in `IsShipDelay` (phantom material creation
     violating global mass conservation, and multi-shipment arrival collision).
  2. Time-varying PATP production durations `τ^P = ![2, 1, 0]` in `IsProdDelay` (phantom finished
     product creation without raw material purchase).
  3. Time-window SLA MILP reformulation `IsSlaWindowMilp` vs. `IsSlaWindowDisjunctive` and
     `IsSlaWindowMilpRepaired` for `τ^{SLA} = 1 > 0`.

## Main declarations

- `Papers.arxiv_2412_08046.dowNet_patp_positive_delay_feasible`
- `Papers.arxiv_2412_08046.dowNet_disruption_nid_fid_feasible`
- `Papers.arxiv_2412_08046.negRelu_fig4_benchmark`
- `Papers.arxiv_2412_08046.cum_late_penalty_single_unit`
- `Papers.arxiv_2412_08046.zero_order_cancel_suboptimal`
- `Papers.arxiv_2412_08046.erratum_timeVarying_shipDelay_nonconserving`
- `Papers.arxiv_2412_08046.erratum_timeVarying_shipDelay_collision`
- `Papers.arxiv_2412_08046.erratum_timeVarying_prodDelay_nonconserving`
- `Papers.arxiv_2412_08046.erratum_slaWindow_milp_inequivalent`

## Source correspondence

- `sections/base_model.tex`: Equations `\eqref{eq:delay}`–
  `\eqref{eq:delays}`, Figure `\ref{fig:late_delivery}` (`base_model.tex:289–313`), and zero-order
  cancellation note (`base_model.tex:364`).
- `sections/extensions.tex`: PATP (`\label{sec:production_time}`,
  `\eqref{eq:production_delays}`), time-window SLA (`\eqref{eq:sla2_disjunction}`,
  `\eqref{eq:sla2_reformulation}`), FID, NID, and Figure `\ref{fig:relu}`
  (`extensions.tex:271–276`).
- `sections/disruptions.tex`: Section 4
  (`\label{sec:disruption_modeling}`, `disruptions.tex:87–90`).
- `sections/results.tex`: Sections 5–6 (`\label{sec:case_study}`, `results.tex:433–459`).

## Formalization Notes

- Verbatim `IsShipDelay` (`\eqref{eq:delay}`–`\eqref{eq:delays}`) under time-varying `τ_{mat}`
  both admits mass-creating phantom arrivals (`erratum_timeVarying_shipDelay_nonconserving`) and
  rejects valid multi-period arrival collisions (`erratum_timeVarying_shipDelay_collision`);
  `IsShipDelayRepaired` resolves both.
- Verbatim `IsProdDelay` (`\eqref{eq:production_delays}`) under time-varying `τ^P_{prt}` admits
  phantom recipe completions violating global mass conservation
  (`erratum_timeVarying_prodDelay_nonconserving`); `IsProdDelayRepaired` resolves this.
- Verbatim `IsSlaWindowMilp` (`\eqref{eq:sla2_reformulation}`) forces the entire window sum to
  vanish when `w_{mst} = 0`, contradicting `IsSlaWindowDisjunctive` (`\eqref{eq:sla2_disjunction}`)
  for `τ^{SLA}_{mst} > 0` (`erratum_slaWindow_milp_inequivalent`); `IsSlaWindowMilpRepaired`
  restores exact equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2412_08046

/-! ### Shared private helpers for `dowNet` and schedule verification -/

section SharedHelpers

private lemma dowNet_isStorageNode_iff (n : DowNode) :
    dowNet.isStorageNode n ↔ n = .p1 ∨ n = .p2 ∨ n = .w1 ∨ n = .w2 := by
  rw [SupplyChainNetwork.isStorageNode_iff, dowNet_isPlant_iff, dowNet_isWarehouse_iff]
  cases n <;> simp

private lemma dowNet_arcMat_eq (a : DowArc) :
    dowNet.arcMat a = match a with
      | .aS1P1 => {.rawA} | .aS2P1 => {.rawB}
      | .aP1W1Road | .aW1W2Marine | .aW1W2Air => {.fluidF, .blendA, .blendB, .blendC}
      | .aP1C1 => {.dp} | .aP1C2 => {.blendC1} | .aW1C3 | .aW2C5 => {.blendA, .blendB}
      | .aW1C4 => {.blendC, .fluidF} | .aW2C6 => {.blendC} | .aW2P2 => {.fluidF}
      | .aP2C7 => {.sr1, .sr2} | .aP2C8 => {.sr3} | .aP2C9 => {.sr4} := by
  cases a <;> rfl

private lemma dowNet_nodeMat_eq (n : DowNode) :
    dowNet.nodeMat n = match n with
      | .s1 => {.rawA} | .s2 => {.rawB}
      | .p1 => {.rawA, .rawB, .dp, .fluidF, .blendA, .blendB, .blendC, .blendC1}
      | .w1 | .w2 => {.fluidF, .blendA, .blendB, .blendC}
      | .p2 => {.fluidF, .sr1, .sr2, .sr3, .sr4}
      | .c1 => {.dp} | .c2 => {.blendC1} | .c3 | .c5 => {.blendA, .blendB}
      | .c4 => {.blendC, .fluidF} | .c6 => {.blendC} | .c7 => {.sr1, .sr2}
      | .c8 => {.sr3} | .c9 => {.sr4} := by
  cases n <;> rfl

private lemma dowNet_recipes_eq (n : DowNode) :
    dowNet.recipes n = match n with
      | .p1 => {.rDP, .rFluidF, .rBlendA, .rBlendB, .rBlendC, .rBlendC1}
      | .p2 => {.rSR1, .rSR2, .rSR3, .rSR4}
      | _ => ∅ := by
  cases n <;> rfl

private lemma dowNet_bom_rFluidF (m : DowMat) :
    dowNet.bom .rFluidF m = if m = .rawA then -1 else if m = .fluidF then 1 else 0 := by
  cases m <;>
    first
    | (change ((0 : ℚ) : ℝ) = 0; norm_num)
    | (change ((-1 : ℚ) : ℝ) = -1; norm_num)
    | (change ((1 : ℚ) : ℝ) = 1; norm_num)

private lemma dowNet_bom_rSR3 (m : DowMat) :
    dowNet.bom .rSR3 m = if m = .fluidF then -1 else if m = .sr3 then 1 else 0 := by
  cases m <;>
    first
    | (change ((0 : ℚ) : ℝ) = 0; norm_num)
    | (change ((-1 : ℚ) : ℝ) = -1; norm_num)
    | (change ((1 : ℚ) : ℝ) = 1; norm_num)

private lemma isUnmetMilp_of_exact_dem {N A M R : Type*} {T : ℕ}
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T}
    (hprev : ∀ c m, par.unmetPrevInit c m = 0) (hunmet : ∀ c m t, s.unmet c m t = 0)
    (hcan : ∀ c m t, s.cancel c m t = 0) (hdem : ∀ c m t, s.dem c m t = par.order c m t) :
    IsUnmetMilp net par s := by
  intro c _ m _ ⟨k, hk⟩
  cases k with
  | zero =>
    rw [show (⟨0, hk⟩ : Fin (T + 1)) = 0 from rfl, prevUnmet_zero, hunmet, hprev, hdem, hcan]; ring
  | succ k =>
    rw [prevUnmet_succ par s c m hk, hunmet, hunmet, hdem, hcan]; ring

private lemma isShipDelay_of_zero_or_inactive {N A M R : Type*} {T : ℕ}
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T}
    (h : ∀ a m, (∀ t, par.shipDelay a m t = 0 ∧ s.fOut a m t = s.fIn a m t) ∨
      (∀ t, s.fIn a m t = 0 ∧ s.fOut a m t = 0)) :
    IsShipDelay net par s := by
  refine ⟨fun a m _ t ht ↦ ?_, fun a m _ t ht ↦ ?_, fun a m _ t ht ↦ ?_⟩
  · rcases h a m with h0 | hinact
    · have hidx : (⟨t.val + par.shipDelay a m t, Nat.lt_succ_of_le ht⟩ : Fin (T + 1)) = t :=
        Fin.ext (by simp [(h0 t).1])
      rw [hidx, (h0 t).2]
    · rw [(hinact t).1, (hinact _).2]
  · rcases h a m with h0 | hinact
    · exfalso; have := t.isLt; have hd := (h0 t).1; omega
    · exact (hinact t).1
  · rcases h a m with h0 | hinact
    · exfalso; have hd := (h0 t).1; omega
    · exact (hinact t).2

end SharedHelpers

/-! ### 1. Positive-delay PATP witness on `dowNet` -/

section DowPatpPositiveDelay

/-- Extension parameters on `dowNet` with positive one-period production duration (`prodDelay = 1`)
for `rFluidF` at Plant 1 and instantaneous execution elsewhere. -/
noncomputable def dowEpPatpPos : ExtParams DowNode DowArc DowMat DowRecipe 2 where
  prodDelay p r _ := if p = .p1 ∧ r = .rFluidF then 1 else 0
  flowLower _ _ _ := 1; costFlowFix _ _ _ := 1; buySla _ _ _ := 2
  slaWindow _ _ _ := 1; costDev _ _ := 4; costNegDev _ _ _ := 6

/-- Base parameters on `dowNet` over `T = 2` for the positive-delay PATP scenario, with an order of
`2` units of `Fluid F` at customer `c4` at `t = 2`. -/
noncomputable def dowParPatpPos : BaseParams DowNode DowArc DowMat DowRecipe 2 where
  order c m t := if c = .c4 ∧ m = .fluidF ∧ t = 2 then 2 else 0
  bufferStock _ _ _ := 4; bufferFrac _ _ _ := 1 / 2; shipDelay _ _ _ := 0
  flowUpper _ _ _ := 5; prodUpper _ _ _ := 5; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ _ := 0; invInit _ _ := 5
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow _ _ _ := 1; costBuy _ _ _ := 3; costProd _ _ _ := 2; costInv _ _ _ := 1

/-- Base schedule for the positive-delay PATP scenario: `Raw A` is purchased at `s1` and delivered
to `p1` at `t = 1`, while completed `Fluid F` is shipped `p1 → w1 → c4` at `t = 2`. -/
noncomputable def dowSchedPatpPos : BaseSchedule DowNode DowArc DowMat DowRecipe 2 where
  fIn a m t :=
    if (a = .aS1P1 ∧ m = .rawA ∧ t = 1) ∨ (a = .aP1W1Road ∧ m = .fluidF ∧ t = 2) ∨
      (a = .aW1C4 ∧ m = .fluidF ∧ t = 2) then 2 else 0
  fOut a m t :=
    if (a = .aS1P1 ∧ m = .rawA ∧ t = 1) ∨ (a = .aP1W1Road ∧ m = .fluidF ∧ t = 2) ∨
      (a = .aW1C4 ∧ m = .fluidF ∧ t = 2) then 2 else 0
  prod _ _ _ := 0; inv _ _ _ := 5
  buy sup m t := if sup = .s1 ∧ m = .rawA ∧ t = 1 then 2 else 0
  dem c m t := if c = .c4 ∧ m = .fluidF ∧ t = 2 then 2 else 0
  unmet _ _ _ := 0; cancel _ _ _ := 0

/-- Extended PATP schedule initiating `2` units of `rFluidF` at `p1` at `t = 1` and completing `2`
units at `t = 2`, maintaining constant inventory `5` across all storage facilities. -/
noncomputable def dowExtSchedPatpPos : ExtSchedule DowNode DowArc DowMat DowRecipe 2 where
  pIn p r t := if p = .p1 ∧ r = .rFluidF ∧ t = 1 then 2 else 0
  pOut p r t := if p = .p1 ∧ r = .rFluidF ∧ t = 2 then 2 else 0
  flowActive _ _ _ := 0; slaActive _ _ _ := 0; dev _ _ := 0
  negDev _ _ _ := 0; negDevActive _ _ _ := 0

/-- Feasibility of the positive-delay PATP schedule on `dowNet` under both verbatim `IsProdDelay`
and arrival-sum `IsProdDelayRepaired` with strictly positive production duration
`prodDelay .p1 .rFluidF 1 = 1`. -/
theorem dowNet_patp_positive_delay_feasible :
    dowEpPatpPos.prodDelay .p1 .rFluidF 1 = 1 ∧
      IsExtFeasible dowNet dowParPatpPos dowEpPatpPos
        { (default : ExtensionFlags) with patp := true } dowSchedPatpPos dowExtSchedPatpPos ∧
      IsProdDelayRepaired dowNet dowEpPatpPos dowExtSchedPatpPos := by
  have hprodDelay : IsProdDelay dowNet dowEpPatpPos dowExtSchedPatpPos := by
    refine ⟨fun p hp r _ t ht ↦ ?_, fun p _ r _ t ht ↦ ?_, fun p _ r _ t ht ↦ ?_⟩
    · rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl
      · by_cases hr : r = .rFluidF
        · subst hr; fin_cases t <;> dsimp [dowEpPatpPos] at ht <;> [rfl; rfl; omega]
        · have hd : dowEpPatpPos.prodDelay .p1 r t = 0 := by simp [dowEpPatpPos, hr]
          have hidx : (⟨t.val + dowEpPatpPos.prodDelay .p1 r t, Nat.lt_succ_of_le ht⟩ : Fin 3) =
              t := Fin.ext (by simp [hd])
          rw [hidx]; simp [dowExtSchedPatpPos, hr]
      · have hd : dowEpPatpPos.prodDelay .p2 r t = 0 := rfl
        have hidx : (⟨t.val + dowEpPatpPos.prodDelay .p2 r t, Nat.lt_succ_of_le ht⟩ : Fin 3) =
            t := Fin.ext (by simp [hd])
        rw [hidx]; rfl
    · by_cases hp1 : p = .p1 ∧ r = .rFluidF
      · rcases hp1 with ⟨rfl, rfl⟩
        fin_cases t <;> dsimp [dowEpPatpPos] at ht <;> [omega; omega; rfl]
      · dsimp [dowEpPatpPos] at ht; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1] at ht; omega
    · by_cases hp1 : p = .p1 ∧ r = .rFluidF
      · rcases hp1 with ⟨rfl, rfl⟩
        fin_cases t <;> dsimp [dowEpPatpPos] at ht <;> [rfl; omega; omega]
      · dsimp [dowEpPatpPos] at ht; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1] at ht; omega
  have hrepaired : IsProdDelayRepaired dowNet dowEpPatpPos dowExtSchedPatpPos :=
    (isProdDelay_iff_isProdDelayRepaired_of_const dowNet dowEpPatpPos dowExtSchedPatpPos
      fun p _ r _ ↦ ⟨if p = .p1 ∧ r = .rFluidF then 1 else 0, fun _ ↦ rfl⟩).mp hprodDelay
  refine ⟨rfl, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ ↦ Optimization.isBinary_zero,
    ?_, trivial, trivial, fun _ _ _ _ ↦ rfl, ?_⟩, hrepaired⟩
  · exact isShipDelay_of_zero_or_inactive fun _ _ ↦ Or.inl fun _ ↦ ⟨rfl, rfl⟩
  · intro w hw m _ t _
    rcases (dowNet_isWarehouse_iff w).mp hw with rfl | rfl <;>
      rw [dowNet_inArcs, dowNet_outArcs] <;>
      by_cases hm : m = .fluidF <;> by_cases ht2 : t = 2 <;>
      simp [dowSchedPatpPos, dowNet_arcMat_eq, hm, ht2]
  · intro c hc m _ t; rw [dowNet_inArcs]
    rcases (dowNet_isCustomer_iff c).mp hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      by_cases hm : m = .fluidF <;> by_cases ht2 : t = 2 <;>
      simp [dowSchedPatpPos, dowNet_arcMat_eq, hm, ht2]
  · intro sup hs m _ t; rw [dowNet_outArcs]
    rcases (dowNet_isSupplier_iff sup).mp hs with rfl | rfl <;>
      by_cases hm : m = .rawA <;> by_cases ht1 : t = 1 <;>
      simp [dowSchedPatpPos, dowNet_arcMat_eq, hm, ht1]
  · exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp [dowSchedPatpPos, dowParPatpPos],
      fun _ _ _ ↦ by simp [dowSchedPatpPos, dowParPatpPos],
      fun _ _ _ _ ↦ by simp [dowSchedPatpPos, dowParPatpPos],
      fun _ _ _ _ ↦ by simp [dowSchedPatpPos, dowParPatpPos]⟩
  · exact isUnmetMilp_of_exact_dem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  · refine ⟨fun _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num,
      fun _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [dowSchedPatpPos, dowParPatpPos]; norm_num⟩
  · refine ⟨?_, hprodDelay, fun _ _ _ _ _ ↦
        ⟨by dsimp [dowExtSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num,
         by dsimp [dowExtSchedPatpPos, dowParPatpPos]; split_ifs <;> norm_num⟩,
      fun _ _ _ _ ↦ by simp [dowExtSchedPatpPos, dowParPatpPos]⟩
    intro p hp m _ t ht0
    rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl
    · rw [dowNet_inArcs, dowNet_outArcs, dowNet_recipes_eq]
      have hout_sum :
          (∑ r ∈ ({.rDP, .rFluidF, .rBlendA, .rBlendB, .rBlendC, .rBlendC1} : Finset DowRecipe),
            if 0 < dowNet.bom r m then dowNet.bom r m * dowExtSchedPatpPos.pOut .p1 r t else 0) =
          if 0 < dowNet.bom .rFluidF m then
            dowNet.bom .rFluidF m * dowExtSchedPatpPos.pOut .p1 .rFluidF t else 0 :=
        Finset.sum_eq_single DowRecipe.rFluidF
          (fun r _ hr ↦ by simp [dowExtSchedPatpPos, hr]) (fun h ↦ absurd (by decide) h)
      have hin_sum :
          (∑ r ∈ ({.rDP, .rFluidF, .rBlendA, .rBlendB, .rBlendC, .rBlendC1} : Finset DowRecipe),
            if dowNet.bom r m < 0 then dowNet.bom r m * dowExtSchedPatpPos.pIn .p1 r t else 0) =
          if dowNet.bom .rFluidF m < 0 then
            dowNet.bom .rFluidF m * dowExtSchedPatpPos.pIn .p1 .rFluidF t else 0 :=
        Finset.sum_eq_single DowRecipe.rFluidF
          (fun r _ hr ↦ by simp [dowExtSchedPatpPos, hr]) (fun h ↦ absurd (by decide) h)
      rw [hout_sum, hin_sum, dowNet_bom_rFluidF]
      fin_cases t
      · simp at ht0
      · by_cases hA : m = .rawA <;> by_cases hF : m = .fluidF <;>
          simp [dowSchedPatpPos, dowExtSchedPatpPos, dowNet_arcMat_eq, hA, hF]
      · by_cases hA : m = .rawA <;> by_cases hF : m = .fluidF <;>
          simp [dowSchedPatpPos, dowExtSchedPatpPos, dowNet_arcMat_eq, hA, hF]
    · rw [dowNet_inArcs, dowNet_outArcs, dowNet_recipes_eq]
      simp [dowSchedPatpPos, dowExtSchedPatpPos, dowNet_arcMat_eq]
  · intro _ _ _ _ _; rw [BaseParams.invLower_def]; dsimp [dowParPatpPos, dowSchedPatpPos]; norm_num

end DowPatpPositiveDelay

/-! ### 2. Disruption + air-freight rerouting + NID + FID witness on `dowNet` -/

section DowDisruptionScenario

/-- Nominal pre-disruption parameters on `dowNet` with buffer stock `8` (`invLower = 4`), initial
inventory `5`, and customer `c8` ordering `2` units of `SR 3` at `t = 1`. -/
noncomputable def dowParScenarioNom : BaseParams DowNode DowArc DowMat DowRecipe 2 where
  order c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0
  bufferStock _ _ _ := 8; bufferFrac _ _ _ := 1 / 2
  shipDelay a _ _ := if a = .aW1W2Marine then 1 else 0
  flowUpper _ _ _ := 5; prodUpper _ _ _ := 5; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ _ := 0; invInit _ _ := 5
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow a _ _ := if a = .aW1W2Air then 2 else 1
  costBuy _ _ _ := 3; costProd _ _ _ := 2; costInv _ _ _ := 1

/-- Disrupted parameters on `dowNet`: marine arc `aW1W2Marine` and Plant 1 production are
completely shut down across `[0, 2]`, while air freight `aW1W2Air` remains available. -/
noncomputable def dowParScenarioDisr : BaseParams DowNode DowArc DowMat DowRecipe 2 where
  order c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0
  bufferStock _ _ _ := 8; bufferFrac _ _ _ := 1 / 2
  shipDelay a _ _ := if a = .aW1W2Marine then 1 else 0
  flowUpper a _ _ := if a = .aW1W2Marine then 0 else 5
  prodUpper p _ _ := if p = .p1 then 0 else 5
  invUpper _ _ _ := 10; buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ _ := 0; invInit _ _ := 5
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow a _ _ := if a = .aW1W2Air then 2 else 1
  costBuy _ _ _ := 3; costProd _ _ _ := 2; costInv _ _ _ := 1

/-- Extension parameters for the `dowNet` marine/plant disruption scenario. -/
noncomputable def dowEpScenario : ExtParams DowNode DowArc DowMat DowRecipe 2 where
  prodDelay _ _ _ := 0; flowLower _ _ _ := 1; costFlowFix _ _ _ := 1
  buySla _ _ _ := 2; slaWindow _ _ _ := 1; costDev _ _ := 4; costNegDev _ _ _ := 6

/-- Reactive disrupted schedule on `dowNet`: Warehouse 1 draws down `Fluid F` inventory from `5` to
`3` (below `invLower = 4`), reroutes `2` units via air freight `aW1W2Air` to `w2` and `p2`, and
delivers `2` units of `SR 3` to `c8` at `t = 1`. -/
noncomputable def dowSchedScenarioDisr : BaseSchedule DowNode DowArc DowMat DowRecipe 2 where
  fIn a m t :=
    if t = 1 ∧ ((a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 2 else 0
  fOut a m t :=
    if t = 1 ∧ ((a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 2 else 0
  prod p r t := if p = .p2 ∧ r = .rSR3 ∧ t = 1 then 2 else 0
  inv n m t := if n = .w1 ∧ m = .fluidF ∧ t ≠ 0 then 3 else 5
  buy _ _ _ := 0; unmet _ _ _ := 0; cancel _ _ _ := 0
  dem c m t := if c = .c8 ∧ m = .sr3 ∧ t = 1 then 2 else 0

/-- Extended reactive variables for `dowSchedScenarioDisr` with active FTC indicators, active FID
terminal deviation `dev .w1 .fluidF = 2`, and active NID violation `negDev .w1 .fluidF = -1` at
`t = 1, 2`. -/
noncomputable def dowExtSchedScenarioDisr : ExtSchedule DowNode DowArc DowMat DowRecipe 2 where
  pIn _ _ _ := 0; pOut _ _ _ := 0; slaActive _ _ _ := 0
  flowActive a m t :=
    if t = 1 ∧ ((a = .aW1W2Air ∧ m = .fluidF) ∨ (a = .aW2P2 ∧ m = .fluidF) ∨
      (a = .aP2C8 ∧ m = .sr3)) then 1 else 0
  dev n m := if n = .w1 ∧ m = .fluidF then 2 else 0
  negDev n m t := if n = .w1 ∧ m = .fluidF ∧ t ≠ 0 then -1 else 0
  negDevActive n m t := if n = .w1 ∧ m = .fluidF ∧ t ≠ 0 then 1 else 0

/-- Complete marine and Plant-1 shutdown scenario on `dowNet`: the reactive air-freight schedule is
feasible under FTC + single-period SLA + FID + NID while strictly violating both hard terminal
inventory recovery (`IsTerminalRecovery`) and hard buffer-stock lower bounds (`IsInvLowerHard`). -/
theorem dowNet_disruption_nid_fid_feasible :
    IsImmediateDisruption dowNet dowParScenarioDisr dowParScenarioNom 0 2 ∧
      IsShutdown (dowParScenarioDisr.flowUpper .aW1W2Marine .fluidF) 0 2 ∧
      IsShutdown (dowParScenarioDisr.prodUpper .p1 .rFluidF) 0 2 ∧
      IsExtFeasible dowNet dowParScenarioDisr dowEpScenario
        { patp := false, ftc := true, sla := .single, fid := true, nid := true }
        dowSchedScenarioDisr dowExtSchedScenarioDisr ∧
      ¬ IsTerminalRecovery dowNet dowParScenarioDisr dowSchedScenarioDisr ∧
      ¬ IsInvLowerHard dowNet dowParScenarioDisr dowSchedScenarioDisr := by
  refine ⟨?_, ⟨by decide, fun _ _ ↦ rfl⟩, ⟨by decide, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · rw [isImmediateDisruption_iff, isWindowBoundTightened_iff, isBoundTightened_iff,
      sameNonUpperParams_iff]
    refine ⟨rfl, by decide, ⟨?_, ?_, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun t ht ↦ ?_⟩
    · intro a _ _ _; dsimp [dowParScenarioDisr, dowParScenarioNom]; split_ifs <;> norm_num
    · intro p _ _ _ _; dsimp [dowParScenarioDisr, dowParScenarioNom]; split_ifs <;> norm_num
    · exfalso; fin_cases t <;> simp at ht
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ ↦ Optimization.isBinary_zero,
      ⟨?_, ?_, fun _ _ _ _ ↦ by simp [dowSchedScenarioDisr, dowParScenarioDisr]⟩,
      ⟨?_, ?_⟩, ⟨?_, fun _ _ _ _ _ ↦ Optimization.isBinary_zero⟩, ?_, ⟨?_, ?_⟩⟩
    · refine isShipDelay_of_zero_or_inactive fun a m ↦ ?_
      by_cases ha : a = .aW1W2Marine
      · subst ha; exact Or.inr fun _ ↦ by simp [dowSchedScenarioDisr]
      · exact Or.inl fun _ ↦ ⟨by simp [dowParScenarioDisr, ha], rfl⟩
    · intro w hw m _ t ht0
      rcases (dowNet_isWarehouse_iff w).mp hw with rfl | rfl <;>
        rw [dowNet_inArcs, dowNet_outArcs]
      · fin_cases t
        · simp at ht0
        · by_cases hm : m = .fluidF <;> simp [dowSchedScenarioDisr, dowNet_arcMat_eq, hm]; norm_num
        · by_cases hm : m = .fluidF <;> simp [dowSchedScenarioDisr, dowNet_arcMat_eq, hm]
      · by_cases hm : m = .fluidF <;> by_cases ht1 : t = 1 <;>
          simp [dowSchedScenarioDisr, dowNet_arcMat_eq, hm, ht1]
    · intro c hc m _ t; rw [dowNet_inArcs]
      rcases (dowNet_isCustomer_iff c).mp hc with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        by_cases hm : m = .sr3 <;> by_cases ht1 : t = 1 <;>
        simp [dowSchedScenarioDisr, dowNet_arcMat_eq, hm, ht1]
    · intro sup hs m _ t; rw [dowNet_outArcs]
      rcases (dowNet_isSupplier_iff sup).mp hs with rfl | rfl <;>
        simp [dowSchedScenarioDisr, dowNet_arcMat_eq]
    · exact ⟨fun _ _ _ _ ↦ by simp [dowSchedScenarioDisr, dowParScenarioDisr],
        fun _ _ _ ↦ by simp [dowSchedScenarioDisr, dowParScenarioDisr],
        fun _ _ _ ↦ by simp [dowSchedScenarioDisr, dowParScenarioDisr],
        fun _ _ _ _ ↦ by simp [dowSchedScenarioDisr, dowParScenarioDisr],
        fun _ _ _ _ ↦ rfl⟩
    · exact isUnmetMilp_of_exact_dem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl)
    · have hflow (a : DowArc) (m : DowMat) (t : Fin 3) :
          0 ≤ dowSchedScenarioDisr.fIn a m t ∧
            dowSchedScenarioDisr.fIn a m t ≤ dowParScenarioDisr.flowUpper a m t := by
        by_cases ha : a = .aW1W2Marine
        · subst ha; simp [dowSchedScenarioDisr, dowParScenarioDisr]
        · dsimp [dowSchedScenarioDisr, dowParScenarioDisr]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; split_ifs <;> norm_num
      refine ⟨fun a m _ t ↦ hflow a m t, fun a m _ t ↦ hflow a m t,
        fun _ _ _ _ _ ↦ by
          dsimp [dowSchedScenarioDisr, dowParScenarioDisr]; split_ifs <;> norm_num,
        fun _ _ _ _ _ ↦ by
          dsimp [dowSchedScenarioDisr, dowParScenarioDisr]; split_ifs <;> norm_num,
        fun _ _ _ _ _ ↦ by dsimp [dowSchedScenarioDisr, dowParScenarioDisr]; norm_num,
        fun _ _ _ _ _ ↦ by dsimp [dowSchedScenarioDisr, dowParScenarioDisr]; norm_num⟩
    · intro p hp m _ t _
      rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl <;>
        rw [dowNet_inArcs, dowNet_outArcs, dowNet_recipes_eq]
      · simp [dowSchedScenarioDisr, dowNet_arcMat_eq]
      · have hsum :
            (∑ r ∈ ({.rSR1, .rSR2, .rSR3, .rSR4} : Finset DowRecipe),
              dowNet.bom r m * dowSchedScenarioDisr.prod .p2 r t) =
            dowNet.bom .rSR3 m * dowSchedScenarioDisr.prod .p2 .rSR3 t :=
          Finset.sum_eq_single DowRecipe.rSR3
            (fun r _ hr ↦ by simp [dowSchedScenarioDisr, hr]) (fun h ↦ absurd (by decide) h)
        rw [hsum, dowNet_bom_rSR3]
        by_cases hF : m = .fluidF <;> by_cases hS : m = .sr3 <;> by_cases ht1 : t = 1 <;>
          simp [dowSchedScenarioDisr, dowNet_arcMat_eq, hF, hS, ht1]
    · intro p hp _ _ _
      rcases (dowNet_isPlant_iff p).mp hp with rfl | rfl
      · simp [dowSchedScenarioDisr, dowParScenarioDisr]
      · dsimp [dowSchedScenarioDisr, dowParScenarioDisr]; split_ifs <;> norm_num
    · intro a _ _ _
      by_cases ha : a = .aW1W2Marine
      · subst ha
        simp [dowSchedScenarioDisr, dowExtSchedScenarioDisr, dowParScenarioDisr, dowEpScenario]
      · dsimp [dowSchedScenarioDisr, dowExtSchedScenarioDisr, dowParScenarioDisr, dowEpScenario]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; split_ifs <;> norm_num
    · intro _ _ _ _
      simp only [dowExtSchedScenarioDisr, Optimization.isBinary_iff]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · intro _ _ _ _ _
      dsimp [dowSchedScenarioDisr, dowExtSchedScenarioDisr, dowParScenarioDisr, dowEpScenario]
      norm_num
    · rw [isFidDeviation_iff_abs_le]; intro n _ m _
      dsimp [dowParScenarioDisr, dowSchedScenarioDisr, dowExtSchedScenarioDisr]
      by_cases h : n = .w1 ∧ m = .fluidF
      · rcases h with ⟨rfl, rfl⟩; norm_num
      · simp [h]
    · intro _ _ _ _ _; rw [BaseParams.invLower_def]
      dsimp [dowParScenarioDisr, dowSchedScenarioDisr, dowExtSchedScenarioDisr]
      split_ifs <;> norm_num
    · intro _ _ _ _ _
      simp only [dowExtSchedScenarioDisr, Optimization.isBinary_iff]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · intro htr
    have hw1 : dowNet.isStorageNode .w1 := by rw [dowNet_isStorageNode_iff]; simp
    have hm : DowMat.fluidF ∈ dowNet.nodeMat .w1 := by rw [dowNet_nodeMat_eq]; decide
    have heq := htr .w1 hw1 .fluidF hm
    dsimp [dowSchedScenarioDisr, dowParScenarioDisr] at heq; norm_num at heq
  · intro hlow
    have hw1 : dowNet.isStorageNode .w1 := by rw [dowNet_isStorageNode_iff]; simp
    have hm : DowMat.fluidF ∈ dowNet.nodeMat .w1 := by rw [dowNet_nodeMat_eq]; decide
    have hle := hlow .w1 hw1 .fluidF hm 1
    rw [BaseParams.invLower_def] at hle
    dsimp [dowParScenarioDisr, dowSchedScenarioDisr] at hle; norm_num at hle

end DowDisruptionScenario

/-! ### 3. Reflected displaced ReLU benchmark on `[0, 100]` with threshold `I^L = 50` -/

section ReluBenchmark

/-- Single-facility storage network used to benchmark the reflected displaced ReLU NID constraints
on `I ∈ [0, 100]` with threshold `I^L = 50`. -/
noncomputable def reluBenchNet : SupplyChainNetwork Unit Empty Unit Empty where
  role _ := .warehouse; src := Empty.elim; dst := Empty.elim; slaSupplier _ := False
  nodeMat _ := {()}; arcMat := Empty.elim; recipes _ := ∅; bom := Empty.elim

/-- Benchmark parameters imposing `I^L = 50` (`bufferStock = 50`, `bufferFrac = 1`) and
`I^U = 100`. -/
noncomputable def reluBenchPar : BaseParams Unit Empty Unit Empty 0 where
  order _ _ _ := 0; bufferStock _ _ _ := 50; bufferFrac _ _ _ := 1; shipDelay := Empty.elim
  flowUpper := Empty.elim; prodUpper _ := Empty.elim; invUpper _ _ _ := 100
  buyUpper _ _ _ := 0; demUpper _ _ _ := 0; unmetUpper _ _ _ := 0
  fInInit := Empty.elim; fOutInit := Empty.elim; prodInit _ := Empty.elim; invInit _ _ := 50
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 0; costUnmet _ _ _ := 0; costCancel _ _ _ := 0
  costFlow := Empty.elim; costBuy _ _ _ := 0; costProd _ := Empty.elim; costInv _ _ _ := 0

/-- Single-period base schedule holding inventory level `invVal`. -/
noncomputable def reluBenchSched (invVal : ℝ) : BaseSchedule Unit Empty Unit Empty 0 where
  fIn := Empty.elim; fOut := Empty.elim; prod _ := Empty.elim; inv _ _ _ := invVal
  buy _ _ _ := 0; dem _ _ _ := 0; unmet _ _ _ := 0; cancel _ _ _ := 0

/-- Extended schedule assigning NID negative deviation `kVal` and binary indicator `zVal`. -/
noncomputable def reluBenchExtSched (kVal zVal : ℝ) : ExtSchedule Unit Empty Unit Empty 0 where
  pIn _ := Empty.elim; pOut _ := Empty.elim; flowActive := Empty.elim; slaActive _ _ _ := 0
  dev _ _ := 0; negDev _ _ _ := kVal; negDevActive _ _ _ := zVal

/-- Exact behavior of `IsNegInvMilp` on `I ∈ [0, 100]` with `I^L = 50`: below threshold (`I = 20`)
any binary solution uniquely forces `(K, z) = (-30, 1)`, at threshold (`I = 50`) both `(0, 0)` and
`(0, 1)` are feasible, and above threshold (`I = 80`) any binary solution uniquely forces
`(K, z) = (0, 0)`. -/
theorem negRelu_fig4_benchmark :
    IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 20) (reluBenchExtSched (-30) 1) ∧
      (∀ K z : ℝ, Optimization.IsBinary z →
        IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 20) (reluBenchExtSched K z) →
        K = -30 ∧ z = 1) ∧
      (IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 50) (reluBenchExtSched 0 0) ∧
        IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 50) (reluBenchExtSched 0 1)) ∧
      IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 80) (reluBenchExtSched 0 0) ∧
      (∀ K z : ℝ, Optimization.IsBinary z →
        IsNegInvMilp reluBenchNet reluBenchPar (reluBenchSched 80) (reluBenchExtSched K z) →
        K = 0 ∧ z = 0) := by
  have hw : reluBenchNet.isStorageNode () := Or.inr rfl
  have hm : () ∈ reluBenchNet.nodeMat () := Finset.mem_singleton_self ()
  refine ⟨fun _ _ _ _ _ ↦ ?_, fun K z hz h ↦ ?_, ⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩,
    fun _ _ _ _ _ ↦ ?_, fun K z hz h ↦ ?_⟩
  · rw [BaseParams.invLower_def]; dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched]; norm_num
  · have h0 := h () hw () hm 0; rw [BaseParams.invLower_def] at h0
    dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched] at h0
    rcases (Optimization.isBinary_iff z).mp hz with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · rw [BaseParams.invLower_def]; dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched]; norm_num
  · rw [BaseParams.invLower_def]; dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched]; norm_num
  · rw [BaseParams.invLower_def]; dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched]; norm_num
  · have h0 := h () hw () hm 0; rw [BaseParams.invLower_def] at h0
    dsimp [reluBenchPar, reluBenchSched, reluBenchExtSched] at h0
    rcases (Optimization.isBinary_iff z).mp hz with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

end ReluBenchmark

/-! ### 4. Late-delivery penalty accumulation and zero-order cancellation tradeoff -/

section LateDeliveryAndZeroOrderCancel

/-- Single-order late-delivery penalty accumulation: when a non-canceled order of size `δ` placed
at `tDue` is fulfilled at `tDel ≥ tDue` with zero initial carry-in and no other orders or
deliveries, `unmet` equals `δ` on `[tDue, tDel)` and `0` elsewhere, so total unmet-demand penalty
accumulates `δ * ∑_{tDue ≤ t < tDel} λ^U_{mct}`. -/
theorem cum_late_penalty_single_unit {N A M R : Type*} {T : ℕ}
    {net : SupplyChainNetwork N A M R} {par : BaseParams N A M R T}
    {s : BaseSchedule N A M R T} (hu : IsUnmetMilp net par s)
    {c : N} (hc : net.isCustomer c) {m : M} (hm : m ∈ net.nodeMat c)
    {tDue tDel : Fin (T + 1)} (hDueDel : tDue ≤ tDel) {δ : ℝ}
    (hinit : par.unmetPrevInit c m = 0)
    (hord : ∀ t : Fin (T + 1), par.order c m t = if t = tDue then δ else 0)
    (hcan : s.cancel c m tDue = 0)
    (hdem : ∀ t : Fin (T + 1), s.dem c m t = if t = tDel then δ else 0) :
    (∀ t : Fin (T + 1), s.unmet c m t = if tDue ≤ t ∧ t < tDel then δ else 0) ∧
      (∑ t : Fin (T + 1), par.costUnmet c m t * s.unmet c m t) =
        δ * ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ tDue ≤ t ∧ t < tDel),
          par.costUnmet c m t := by
  have hnet (u : Fin (T + 1)) :
      par.order c m u * (1 - s.cancel c m u) - s.dem c m u =
        (if u = tDue then δ else 0) - (if u = tDel then δ else 0) := by
    rw [hord u, hdem u]
    by_cases huDue : u = tDue
    · subst huDue; simp [hcan]
    · simp [huDue]
  have hstep (k : ℕ) (hk : k < T + 1) :
      s.unmet c m ⟨k, hk⟩ =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (T + 1) ↦ u.val ≤ k),
          ((if u = tDue then δ else 0) - (if u = tDel then δ else 0)) := by
    induction k with
    | zero =>
      have hsing : Finset.univ.filter (fun u : Fin (T + 1) ↦ u.val ≤ 0) = {0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]; omega
      rw [hsing, Finset.sum_singleton]
      have h0 := hu c hc m hm 0; rw [prevUnmet_zero, hinit] at h0
      linarith [hnet 0, show s.unmet c m ⟨0, hk⟩ = s.unmet c m 0 from rfl]
    | succ k ih =>
      let sPrev := Finset.univ.filter (fun u : Fin (T + 1) ↦ u.val ≤ k)
      let sCurr := Finset.univ.filter (fun u : Fin (T + 1) ↦ u.val ≤ k + 1)
      have hset : sCurr = insert ⟨k + 1, hk⟩ sPrev := by
        ext u; simp only [sCurr, sPrev, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]; omega
      have hsucc := hu c hc m hm ⟨k + 1, hk⟩; rw [prevUnmet_succ par s c m hk] at hsucc
      have hprev := ih (Nat.lt_of_succ_lt hk)
      change s.unmet c m ⟨k + 1, hk⟩ = ∑ u ∈ sCurr, _
      rw [hset, Finset.sum_insert (by simp [sPrev])]; linarith [hsucc, hprev, hnet ⟨k + 1, hk⟩]
  have hunmet_eq (t : Fin (T + 1)) :
      s.unmet c m t = if tDue ≤ t ∧ t < tDel then δ else 0 := by
    have ht := hstep t.val t.isLt
    have hfilt : Finset.univ.filter (fun u : Fin (T + 1) ↦ u.val ≤ t.val) =
        Finset.univ.filter (fun u : Fin (T + 1) ↦ u ≤ t) := rfl
    rw [show (⟨t.val, t.isLt⟩ : Fin (T + 1)) = t from rfl, hfilt, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq'] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht]
    by_cases h1 : tDue ≤ t <;> by_cases h2 : t < tDel
    · have hnot : ¬ tDel ≤ t := not_le.mpr h2; simp [h1, h2, hnot]
    · have hle : tDel ≤ t := not_lt.mp h2; simp [h1, h2, hle]
    · have hnot : ¬ tDel ≤ t := fun h ↦ h1 (hDueDel.trans h); simp [h1, hnot]
    · have hnot : ¬ tDel ≤ t := fun h ↦ h1 (hDueDel.trans h); simp [h1, hnot]
  refine ⟨hunmet_eq, ?_⟩
  calc
    (∑ t : Fin (T + 1), par.costUnmet c m t * s.unmet c m t)
        = ∑ t : Fin (T + 1), if tDue ≤ t ∧ t < tDel then par.costUnmet c m t * δ else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hunmet_eq t]; split_ifs <;> ring
    _ = ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ tDue ≤ t ∧ t < tDel),
          par.costUnmet c m t * δ := by rw [← Finset.sum_filter]
    _ = δ * ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ tDue ≤ t ∧ t < tDel),
          par.costUnmet c m t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Node type of a two-node (`supplier → customer`) supply chain network. -/
inductive TwoNode | sNode | cNode deriving DecidableEq, Repr

/-- Explicit equivalence `TwoNode ≃ Fin 2`. -/
def twoNodeEquiv : TwoNode ≃ Fin 2 where
  toFun | .sNode => 0 | .cNode => 1
  invFun | ⟨0, _⟩ => .sNode | ⟨1, _⟩ => .cNode
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype TwoNode := Fintype.ofEquiv (Fin 2) twoNodeEquiv.symm

/-- Two-node (`supplier → customer`) supply chain network with SLA-eligible supplier `.sNode`. -/
noncomputable def twoNodeNet : SupplyChainNetwork TwoNode Unit Unit Empty where
  role | .sNode => .supplier | .cNode => .customer
  src _ := .sNode; dst _ := .cNode; slaSupplier n := n = .sNode
  nodeMat _ := {()}; arcMat _ := {()}; recipes _ := ∅; bom := Empty.elim

private lemma twoNodeNet_partitions :
    twoNodeNet.suppliers = {.sNode} ∧ twoNodeNet.customers = {.cNode} ∧
      twoNodeNet.plants = ∅ ∧ twoNodeNet.storageNodes = ∅ ∧
      twoNodeNet.inArcs .cNode = {()} ∧ twoNodeNet.outArcs .sNode = {()} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Finset.univ.filter (fun n : TwoNode ↦ twoNodeNet.role n = .supplier) = {.sNode}; decide
  · change Finset.univ.filter (fun n : TwoNode ↦ twoNodeNet.role n = .customer) = {.cNode}; decide
  · change Finset.univ.filter (fun n : TwoNode ↦ twoNodeNet.role n = .plant) = ∅; decide
  · change Finset.univ.filter (fun n : TwoNode ↦
      twoNodeNet.role n = .plant ∨ twoNodeNet.role n = .warehouse) = ∅; decide
  · change Finset.univ.filter (fun _ : Unit ↦ twoNodeNet.dst () = .cNode) = {()}; decide
  · change Finset.univ.filter (fun _ : Unit ↦ twoNodeNet.src () = .sNode) = {()}; decide

private lemma twoNodeNet_isBaseFeasible {par : BaseParams TwoNode Unit Unit Empty 2}
    {s : BaseSchedule TwoNode Unit Unit Empty 2}
    (hd : ∀ t, par.shipDelay () () t = 0 ∧ s.fOut () () t = s.fIn () () t)
    (hdem : ∀ t, s.dem .cNode () t = s.fOut () () t)
    (hbuy : ∀ t, s.buy .sNode () t = s.fIn () () t)
    (hinit : s.fIn () () 0 = par.fInInit () () ∧ s.fOut () () 0 = par.fOutInit () () ∧
      s.dem .cNode () 0 = par.demInit .cNode () ∧ s.buy .sNode () 0 = par.buyInit .sNode ())
    (hunmet : IsUnmetMilp twoNodeNet par s)
    (hbds : (∀ t, 0 ≤ s.fIn () () t ∧ s.fIn () () t ≤ par.flowUpper () () t) ∧
      (∀ t, 0 ≤ s.fOut () () t ∧ s.fOut () () t ≤ par.flowUpper () () t) ∧
      (∀ t, 0 ≤ s.dem .cNode () t ∧ s.dem .cNode () t ≤ par.demUpper .cNode () t) ∧
      (∀ t, 0 ≤ s.buy .sNode () t ∧ s.buy .sNode () t ≤ par.buyUpper .sNode () t) ∧
      (∀ t, 0 ≤ s.unmet .cNode () t ∧ s.unmet .cNode () t ≤ par.unmetUpper .cNode () t))
    (hbin : IsBinaryCancel twoNodeNet s) :
    IsBaseFeasible twoNodeNet par s := by
  rcases twoNodeNet_partitions with ⟨_, _, _, _, hinC, houtS⟩
  refine ⟨⟨isShipDelay_of_zero_or_inactive fun _ _ ↦ Or.inl hd, ?_, ?_, ?_, ?_, ?_, hunmet,
    ?_, hbin⟩, ?_, ?_⟩
  · intro w hw; cases w <;> cases hw
  · intro p hp; cases p <;> cases hp
  · intro c hc m _ t; cases c; · cases hc
    cases m; rw [hinC]; simp [twoNodeNet, hdem t]
  · intro sup hs m _ t; cases sup
    · cases m; rw [houtS]; simp [twoNodeNet, hbuy t]
    · cases hs
  · refine ⟨?_, fun _ _ _ ↦ hinit.1, fun _ _ _ ↦ hinit.2.1, ?_, ?_, ?_⟩
    · intro n hn; cases n <;> rcases hn with h | h <;> cases h
    · intro p hp; cases p <;> cases hp
    · intro c hc m _; cases c; · cases hc
      cases m; exact hinit.2.2.1
    · intro sup hs m _; cases sup
      · cases m; exact hinit.2.2.2
      · cases hs
  · refine ⟨fun _ _ _ t ↦ hbds.1 t, fun _ _ _ t ↦ hbds.2.1 t, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn; cases n <;> rcases hn with h | h <;> cases h
    · intro p hp; cases p <;> cases hp
    · intro c hc m _ t; cases c; · cases hc
      cases m; exact hbds.2.2.1 t
    · intro sup hs m _ t; cases sup
      · cases m; exact hbds.2.2.2.1 t
      · cases hs
    · intro c hc m _ t; cases c; · cases hc
      cases m; exact hbds.2.2.2.2 t
  · intro n hn; cases n <;> rcases hn with h | h <;> cases h
  · intro n hn; cases n <;> rcases hn with h | h <;> cases h

/-- Parameters on `twoNodeNet` with zero order (`δ = 0`) at `t = 1`, positive order `2` at `t = 2`,
and positive cancellation penalty `λ^δ = 5`. -/
noncomputable def cancelSuboptPar : BaseParams TwoNode Unit Unit Empty 2 where
  order c _ t := if c = .cNode ∧ t = 2 then 2 else 0
  bufferStock _ _ _ := 0; bufferFrac _ _ _ := 0; shipDelay _ _ _ := 0
  flowUpper _ _ _ := 5; prodUpper _ := Empty.elim; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ := Empty.elim; invInit _ _ := 0
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 5
  costFlow _ _ _ := 1; costBuy _ _ _ := 3; costProd _ := Empty.elim; costInv _ _ _ := 1

/-- Base schedule on `twoNodeNet` parameterized by the cancellation value `yVal` at
`(.cNode, (), 1)` while fulfilling the `t = 2` order of `2` units on time. -/
noncomputable def cancelSuboptSched (yVal : ℝ) : BaseSchedule TwoNode Unit Unit Empty 2 where
  fIn _ _ t := if t = 2 then 2 else 0
  fOut _ _ t := if t = 2 then 2 else 0
  prod _ := Empty.elim; inv _ _ _ := 0; unmet _ _ _ := 0
  buy sup _ t := if sup = .sNode ∧ t = 2 then 2 else 0
  dem c _ t := if c = .cNode ∧ t = 2 then 2 else 0
  cancel c _ t := if c = .cNode ∧ t = 1 then yVal else 0

private lemma cancelSuboptSched_feasible {yVal : ℝ} (hy : Optimization.IsBinary yVal) :
    IsBaseFeasible twoNodeNet cancelSuboptPar (cancelSuboptSched yVal) := by
  refine twoNodeNet_isBaseFeasible (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ by simp [cancelSuboptSched])
    (fun _ ↦ by simp [cancelSuboptSched]) ⟨rfl, rfl, rfl, rfl⟩ ?_
    ⟨fun _ ↦ by dsimp [cancelSuboptSched, cancelSuboptPar]; split_ifs <;> norm_num,
     fun _ ↦ by dsimp [cancelSuboptSched, cancelSuboptPar]; split_ifs <;> norm_num,
     fun _ ↦ by dsimp [cancelSuboptSched, cancelSuboptPar]; split_ifs <;> norm_num,
     fun _ ↦ by dsimp [cancelSuboptSched, cancelSuboptPar]; split_ifs <;> norm_num,
     fun _ ↦ by dsimp [cancelSuboptSched, cancelSuboptPar]; norm_num⟩ ?_
  · intro c _ _ _ ⟨k, hk⟩
    cases k with
    | zero =>
      rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, prevUnmet_zero]
      cases c <;> simp [cancelSuboptSched, cancelSuboptPar]
    | succ k =>
      rw [prevUnmet_succ cancelSuboptPar (cancelSuboptSched yVal) c () hk]
      cases k with
      | zero => cases c <;> simp [cancelSuboptSched, cancelSuboptPar]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; cases c <;> simp [cancelSuboptSched, cancelSuboptPar]
  · intro c _ _ _ t; dsimp [cancelSuboptSched]; split_ifs <;>
      [exact hy; exact Optimization.isBinary_zero]

/-- Zero-order cancellation suboptimality: at a slot with `δ_{mct} = 0` and positive cancellation
penalty `λ^δ_{mct} = 5 > 0`, both `y = 1` and `y = 0` satisfy `IsBaseFeasible`, yet `y = 1` yields
strictly lower `baseProfit` than `y = 0`. -/
theorem zero_order_cancel_suboptimal :
    cancelSuboptPar.order .cNode () 1 = 0 ∧
      0 < cancelSuboptPar.costCancel .cNode () 1 ∧
      IsBaseFeasible twoNodeNet cancelSuboptPar (cancelSuboptSched 1) ∧
      IsBaseFeasible twoNodeNet cancelSuboptPar (cancelSuboptSched 0) ∧
      baseProfit twoNodeNet cancelSuboptPar (cancelSuboptSched 1) <
        baseProfit twoNodeNet cancelSuboptPar (cancelSuboptSched 0) := by
  refine ⟨rfl, by dsimp [cancelSuboptPar]; norm_num,
    cancelSuboptSched_feasible Optimization.isBinary_one,
    cancelSuboptSched_feasible Optimization.isBinary_zero, ?_⟩
  rcases twoNodeNet_partitions with ⟨hsup, hcust, hpl, hst, _, _⟩
  rw [baseProfit_def, baseProfit_def, hsup, hcust, hpl, hst,
    Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [twoNodeNet, cancelSuboptPar, cancelSuboptSched]; norm_num

end LateDeliveryAndZeroOrderCancel

/-! ### 5. Source-errata counterexamples (time-varying delays and time-window SLA) -/

section Erratum1ShipDelay

/-- Nodes of the 3-node (`supplier → warehouse → customer`) shipping-delay counterexample network.
-/
inductive ShipErrataNode | sNode | wNode | cNode deriving DecidableEq, Repr

/-- Explicit equivalence `ShipErrataNode ≃ Fin 3`. -/
def shipErrataNodeEquiv : ShipErrataNode ≃ Fin 3 where
  toFun | .sNode => 0 | .wNode => 1 | .cNode => 2
  invFun | ⟨0, _⟩ => .sNode | ⟨1, _⟩ => .wNode | ⟨2, _⟩ => .cNode
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ShipErrataNode := Fintype.ofEquiv (Fin 3) shipErrataNodeEquiv.symm

/-- Directed arcs `sNode → wNode` and `wNode → cNode` in `shipErrataNet`. -/
inductive ShipErrataArc | aSupWh | aWhCust deriving DecidableEq, Repr

/-- Explicit equivalence `ShipErrataArc ≃ Fin 2`. -/
def shipErrataArcEquiv : ShipErrataArc ≃ Fin 2 where
  toFun | .aSupWh => 0 | .aWhCust => 1
  invFun | ⟨0, _⟩ => .aSupWh | ⟨1, _⟩ => .aWhCust
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ShipErrataArc := Fintype.ofEquiv (Fin 2) shipErrataArcEquiv.symm

/-- Three-node (`supplier → warehouse → customer`) network for the time-varying shipping-delay
counterexamples. -/
noncomputable def shipErrataNet : SupplyChainNetwork ShipErrataNode ShipErrataArc Unit Empty where
  role | .sNode => .supplier | .wNode => .warehouse | .cNode => .customer
  src | .aSupWh => .sNode | .aWhCust => .wNode
  dst | .aSupWh => .wNode | .aWhCust => .cNode
  slaSupplier n := n = .sNode; nodeMat _ := {()}; arcMat _ := {()}
  recipes _ := ∅; bom := Empty.elim

private lemma shipErrataNet_props :
    IsArcMatConsistent shipErrataNet ∧ IsMassBalancedRecipe shipErrataNet ∧
      IsTerminalFlowDirection shipErrataNet ∧
      shipErrataNet.inArcs .wNode = {.aSupWh} ∧ shipErrataNet.outArcs .wNode = {.aWhCust} ∧
      shipErrataNet.inArcs .cNode = {.aWhCust} ∧ shipErrataNet.outArcs .sNode = {.aSupWh} ∧
      shipErrataNet.customers = {.cNode} ∧ shipErrataNet.suppliers = {.sNode} := by
  refine ⟨fun a m _ ↦ by cases a <;> cases m <;>
      exact ⟨Finset.mem_singleton_self (), Finset.mem_singleton_self ()⟩,
    ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; cases p <;> cases hp
  · intro sup hs; cases sup
    · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.dst a = .sNode) = ∅; decide
    · cases hs
    · cases hs
  · intro c hc; cases c
    · cases hc
    · cases hc
    · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.src a = .cNode) = ∅; decide
  · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.dst a = .wNode) = _; decide
  · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.src a = .wNode) = _; decide
  · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.dst a = .cNode) = _; decide
  · change Finset.univ.filter (fun a : ShipErrataArc ↦ shipErrataNet.src a = .sNode) = _; decide
  · change Finset.univ.filter (fun n : ShipErrataNode ↦ shipErrataNet.role n = .customer) = _
    decide
  · change Finset.univ.filter (fun n : ShipErrataNode ↦ shipErrataNet.role n = .supplier) = _
    decide

/-- Parameters on `shipErrataNet` with time-varying shipping delay `τ = ![2, 1, 0]` on `aSupWh`. -/
noncomputable def shipErrataPar : BaseParams ShipErrataNode ShipErrataArc Unit Empty 2 where
  order c _ t := if c = .cNode ∧ t = 1 then 4 else 0
  bufferStock _ _ _ := 4; bufferFrac _ _ _ := 1 / 2
  shipDelay a _ t := match a with | .aSupWh => ![2, 1, 0] t | .aWhCust => 0
  flowUpper _ _ _ := 5; prodUpper _ := Empty.elim; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ := Empty.elim; invInit _ _ := 5
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow _ _ _ := 1; costBuy _ _ _ := 3; costProd _ := Empty.elim; costInv _ _ _ := 1

/-- Schedule exploiting `τ = ![2, 1, 0]` under verbatim `IsShipDelay`: zero purchase enters
`aSupWh`, yet `fOut .aSupWh () 1 = 4` emerges unguarded (`1 < τ_1 = 1` is false and no `t` has
`t + τ_t = 1`), delivering `4` units to `cNode` with `0` units bought at `sNode`. -/
noncomputable def shipErrataPhantomSched :
    BaseSchedule ShipErrataNode ShipErrataArc Unit Empty 2 where
  fIn a _ t := if a = .aWhCust ∧ t = 1 then 4 else 0
  fOut _ _ t := if t = 1 then 4 else 0
  prod _ := Empty.elim; inv _ _ _ := 5; buy _ _ _ := 0
  dem c _ t := if c = .cNode ∧ t = 1 then 4 else 0
  unmet _ _ _ := 0; cancel _ _ _ := 0

/-- Erratum 1a (non-conservation under verbatim `IsShipDelay`): on `shipErrataNet`
(`IsArcMatConsistent`, `IsMassBalancedRecipe`, `IsTerminalFlowDirection`) with time-varying delay
`![2, 1, 0]`, `shipErrataPhantomSched` satisfies full `IsBaseFeasible`, violates
`IsShipDelayRepaired`, and delivers `4` units of customer demand from `0` supplier purchases. -/
theorem erratum_timeVarying_shipDelay_nonconserving :
    IsArcMatConsistent shipErrataNet ∧ IsMassBalancedRecipe shipErrataNet ∧
      IsTerminalFlowDirection shipErrataNet ∧
      IsBaseFeasible shipErrataNet shipErrataPar shipErrataPhantomSched ∧
      ¬ IsShipDelayRepaired shipErrataNet shipErrataPar shipErrataPhantomSched ∧
      (∑ c ∈ shipErrataNet.customers, ∑ m ∈ shipErrataNet.nodeMat c,
        ∑ t : Fin 3, shipErrataPhantomSched.dem c m t) ≠
      (∑ sup ∈ shipErrataNet.suppliers, ∑ m ∈ shipErrataNet.nodeMat sup,
        ∑ t : Fin 3, shipErrataPhantomSched.buy sup m t) := by
  rcases shipErrataNet_props with ⟨hcons, hbal, hdir, hinW, houtW, hinC, houtS, hcust, hsup⟩
  refine ⟨hcons, hbal, hdir, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ ↦ Optimization.isBinary_zero⟩, fun _ _ _ _ ↦ rfl, ?_⟩, ?_, ?_⟩
  · refine ⟨fun a _ _ t _ ↦ ?_, fun a _ _ t ht ↦ ?_, fun a _ _ t ht ↦ ?_⟩
    · cases a <;> fin_cases t <;> rfl
    · cases a <;> fin_cases t <;> simp [shipErrataPar] at ht
    · cases a <;> fin_cases t <;> simp [shipErrataPar] at ht; rfl
  · intro w hw _ _ t _
    have hw_eq : w = .wNode := by cases w <;> simp_all [shipErrataNet]
    subst hw_eq; rw [hinW, houtW]
    by_cases ht1 : t = 1 <;> simp [shipErrataPhantomSched, shipErrataNet, ht1]
  · intro p hp; cases p <;> cases hp
  · intro c hc _ _ t
    have hc_eq : c = .cNode := by cases c <;> simp_all [shipErrataNet]
    subst hc_eq; rw [hinC]
    by_cases ht1 : t = 1 <;> simp [shipErrataPhantomSched, shipErrataNet, ht1]
  · intro sup hs _ _ _
    have hs_eq : sup = .sNode := by cases sup <;> simp_all [shipErrataNet]
    subst hs_eq; rw [houtS]; simp [shipErrataPhantomSched, shipErrataNet]
  · refine ⟨fun _ _ _ _ ↦ rfl, fun a _ _ ↦ by cases a <;> rfl, fun _ _ _ ↦ rfl, ?_,
      fun c _ _ _ ↦ by cases c <;> rfl, fun _ _ _ _ ↦ rfl⟩
    intro p hp; cases p <;> cases hp
  · exact isUnmetMilp_of_exact_dem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  · refine ⟨fun _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; norm_num, ?_,
      fun _ _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; norm_num,
      fun _ _ _ _ _ ↦ by dsimp [shipErrataPhantomSched, shipErrataPar]; norm_num⟩
    intro p hp; cases p <;> cases hp
  · intro _ _ _ _ _; rw [BaseParams.invLower_def]
    dsimp [shipErrataPar, shipErrataPhantomSched]; norm_num
  · intro hrep
    have hu1 := hrep.2 .aSupWh () (Finset.mem_singleton_self ()) 1
    have hemp : Finset.univ.filter
        (fun t : Fin 3 ↦ t.val + shipErrataPar.shipDelay .aSupWh () t = (1 : Fin 3).val) = ∅ := by
      ext t; fin_cases t <;> simp [shipErrataPar]
    rw [hemp, Finset.sum_empty] at hu1; dsimp [shipErrataPhantomSched] at hu1; norm_num at hu1
  · rw [hcust, hsup]; simp only [Finset.sum_singleton, Fin.sum_univ_three]
    dsimp [shipErrataNet, shipErrataPhantomSched]; norm_num

/-- Physically valid collision schedule under `τ = ![2, 1, 0]` on `aSupWh`: ships `2` units at
`t = 1` (`1 + 1 = 2`) and `2` units at `t = 2` (`2 + 0 = 2`), arriving together as `fOut = 4` at
`t = 2`. -/
noncomputable def shipErrataCollisionSched :
    BaseSchedule ShipErrataNode ShipErrataArc Unit Empty 2 where
  fIn a _ t := match a with
    | .aSupWh => if t = 1 ∨ t = 2 then 2 else 0
    | .aWhCust => if t = 2 then 4 else 0
  fOut _ _ t := if t = 2 then 4 else 0
  prod _ := Empty.elim; inv _ _ _ := 5
  buy sup _ t := if sup = .sNode ∧ (t = 1 ∨ t = 2) then 2 else 0
  dem c _ t := if c = .cNode ∧ t = 2 then 4 else 0
  unmet _ _ _ := 0; cancel _ _ _ := 0

/-- Erratum 1b (multi-shipment collision under verbatim `IsShipDelay`): under `τ = ![2, 1, 0]`,
`shipErrataCollisionSched` satisfies `IsShipDelayRepaired` and conserves transit mass
(`∑ fIn = 4 = ∑ fOut`), yet violates verbatim `IsShipDelay`. -/
theorem erratum_timeVarying_shipDelay_collision :
    IsShipDelayRepaired shipErrataNet shipErrataPar shipErrataCollisionSched ∧
      (∑ t : Fin 3, shipErrataCollisionSched.fIn .aSupWh () t = 4 ∧
        ∑ t : Fin 3, shipErrataCollisionSched.fOut .aSupWh () t = 4) ∧
      ¬ IsShipDelay shipErrataNet shipErrataPar shipErrataCollisionSched := by
  refine ⟨⟨fun a _ _ t ht ↦ ?_, fun a _ _ u ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · cases a <;> fin_cases t <;> simp [shipErrataPar] at ht
  · cases a
    · fin_cases u
      · have h0 : Finset.univ.filter
            (fun t : Fin 3 ↦ t.val + shipErrataPar.shipDelay .aSupWh () t = 0) = ∅ := by
          ext t; fin_cases t <;> simp [shipErrataPar]
        change shipErrataCollisionSched.fOut .aSupWh () 0 = _; rw [h0]; rfl
      · have h1 : Finset.univ.filter
            (fun t : Fin 3 ↦ t.val + shipErrataPar.shipDelay .aSupWh () t = 1) = ∅ := by
          ext t; fin_cases t <;> simp [shipErrataPar]
        change shipErrataCollisionSched.fOut .aSupWh () 1 = _; rw [h1]; rfl
      · have h2 : Finset.univ.filter
            (fun t : Fin 3 ↦ t.val + shipErrataPar.shipDelay .aSupWh () t = 2) = Finset.univ := by
          ext t; fin_cases t <;> simp [shipErrataPar]
        change shipErrataCollisionSched.fOut .aSupWh () 2 = _
        rw [h2, Fin.sum_univ_three]; dsimp [shipErrataCollisionSched]; norm_num
    · have hu : Finset.univ.filter
          (fun t : Fin 3 ↦ t.val + shipErrataPar.shipDelay .aWhCust () t = u.val) = {u} := by
        ext t; simp [shipErrataPar, Fin.ext_iff]
      rw [hu, Finset.sum_singleton]; rfl
  · rw [Fin.sum_univ_three]; dsimp [shipErrataCollisionSched]; norm_num
  · rw [Fin.sum_univ_three]; dsimp [shipErrataCollisionSched]; norm_num
  · intro hsd
    have h1 := hsd.1 .aSupWh () (Finset.mem_singleton_self ()) 1 (by decide)
    dsimp [shipErrataPar, shipErrataCollisionSched] at h1; norm_num at h1

end Erratum1ShipDelay

section Erratum2ProdDelay

/-- Nodes of the 3-node (`supplier → plant → customer`) PATP counterexample network. -/
inductive ProdErrataNode | sNode | pNode | cNode deriving DecidableEq, Repr

/-- Explicit equivalence `ProdErrataNode ≃ Fin 3`. -/
def prodErrataNodeEquiv : ProdErrataNode ≃ Fin 3 where
  toFun | .sNode => 0 | .pNode => 1 | .cNode => 2
  invFun | ⟨0, _⟩ => .sNode | ⟨1, _⟩ => .pNode | ⟨2, _⟩ => .cNode
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ProdErrataNode := Fintype.ofEquiv (Fin 3) prodErrataNodeEquiv.symm

/-- Directed arcs `sNode → pNode` and `pNode → cNode` in `prodErrataNet`. -/
inductive ProdErrataArc | aSupPlant | aPlantCust deriving DecidableEq, Repr

/-- Explicit equivalence `ProdErrataArc ≃ Fin 2`. -/
def prodErrataArcEquiv : ProdErrataArc ≃ Fin 2 where
  toFun | .aSupPlant => 0 | .aPlantCust => 1
  invFun | ⟨0, _⟩ => .aSupPlant | ⟨1, _⟩ => .aPlantCust
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ProdErrataArc := Fintype.ofEquiv (Fin 2) prodErrataArcEquiv.symm

/-- Raw material (`raw`) and finished product (`fin`) for the PATP counterexample network. -/
inductive ProdErrataMat | raw | fin deriving DecidableEq, Repr

/-- Explicit equivalence `ProdErrataMat ≃ Fin 2`. -/
def prodErrataMatEquiv : ProdErrataMat ≃ Fin 2 where
  toFun | .raw => 0 | .fin => 1
  invFun | ⟨0, _⟩ => .raw | ⟨1, _⟩ => .fin
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ProdErrataMat := Fintype.ofEquiv (Fin 2) prodErrataMatEquiv.symm

/-- Three-node (`supplier → plant → customer`) manufacturing network with mass-balanced recipe
converting `1` unit of `raw` into `1` unit of `fin`. -/
noncomputable def prodErrataNet :
    SupplyChainNetwork ProdErrataNode ProdErrataArc ProdErrataMat Unit where
  role | .sNode => .supplier | .pNode => .plant | .cNode => .customer
  src | .aSupPlant => .sNode | .aPlantCust => .pNode
  dst | .aSupPlant => .pNode | .aPlantCust => .cNode
  slaSupplier n := n = .sNode
  nodeMat | .sNode => {.raw} | .pNode => {.raw, .fin} | .cNode => {.fin}
  arcMat | .aSupPlant => {.raw} | .aPlantCust => {.fin}
  recipes | .pNode => {()} | _ => ∅
  bom _ m := match m with | .raw => -1 | .fin => 1

private lemma prodErrataNet_props :
    IsArcMatConsistent prodErrataNet ∧ IsMassBalancedRecipe prodErrataNet ∧
      IsTerminalFlowDirection prodErrataNet ∧
      prodErrataNet.inArcs .pNode = {.aSupPlant} ∧ prodErrataNet.outArcs .pNode = {.aPlantCust} ∧
      prodErrataNet.inArcs .cNode = {.aPlantCust} ∧ prodErrataNet.outArcs .sNode = {.aSupPlant} ∧
      prodErrataNet.customers = {.cNode} ∧ prodErrataNet.suppliers = {.sNode} := by
  refine ⟨fun a m hm ↦ by cases a <;> cases m <;> simp [prodErrataNet] at hm ⊢,
    fun p hp _ _ ↦ ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp_eq : p = .pNode := by cases p <;> simp_all [prodErrataNet]
    subst hp_eq; simp [prodErrataNet]
  · intro sup hs; cases sup
    · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.dst a = .sNode) = ∅; decide
    · cases hs
    · cases hs
  · intro c hc; cases c
    · cases hc
    · cases hc
    · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.src a = .cNode) = ∅; decide
  · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.dst a = .pNode) = _; decide
  · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.src a = .pNode) = _; decide
  · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.dst a = .cNode) = _; decide
  · change Finset.univ.filter (fun a : ProdErrataArc ↦ prodErrataNet.src a = .sNode) = _; decide
  · change Finset.univ.filter (fun n : ProdErrataNode ↦ prodErrataNet.role n = .customer) = _
    decide
  · change Finset.univ.filter (fun n : ProdErrataNode ↦ prodErrataNet.role n = .supplier) = _
    decide

/-- Base parameters on `prodErrataNet` with customer demand order `4` of `fin` at `t = 1`. -/
noncomputable def prodErrataPar :
    BaseParams ProdErrataNode ProdErrataArc ProdErrataMat Unit 2 where
  order c m t := if c = .cNode ∧ m = .fin ∧ t = 1 then 4 else 0
  bufferStock _ _ _ := 4; bufferFrac _ _ _ := 1 / 2; shipDelay _ _ _ := 0
  flowUpper _ _ _ := 5; prodUpper _ _ _ := 5; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ _ := 0; invInit _ _ := 5
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow _ _ _ := 1; costBuy _ _ _ := 3; costProd _ _ _ := 2; costInv _ _ _ := 1

/-- Extension parameters on `prodErrataNet` with time-varying production duration
`τ^P = ![2, 1, 0]`. -/
noncomputable def prodErrataEp :
    ExtParams ProdErrataNode ProdErrataArc ProdErrataMat Unit 2 where
  prodDelay _ _ := ![2, 1, 0]; flowLower _ _ _ := 1; costFlowFix _ _ _ := 1
  buySla _ _ _ := 2; slaWindow _ _ _ := 1; costDev _ _ := 4; costNegDev _ _ _ := 6

/-- Base schedule shipping `4` units of `fin` from `pNode` to `cNode` at `t = 1` with `buy = 0`. -/
noncomputable def prodErrataSched :
    BaseSchedule ProdErrataNode ProdErrataArc ProdErrataMat Unit 2 where
  fIn a m t := if a = .aPlantCust ∧ m = .fin ∧ t = 1 then 4 else 0
  fOut a m t := if a = .aPlantCust ∧ m = .fin ∧ t = 1 then 4 else 0
  prod _ _ _ := 0; inv _ _ _ := 5; buy _ _ _ := 0
  dem c m t := if c = .cNode ∧ m = .fin ∧ t = 1 then 4 else 0
  unmet _ _ _ := 0; cancel _ _ _ := 0

/-- PATP schedule with `pIn = 0` and unguarded phantom completion `pOut .pNode () 1 = 4`. -/
noncomputable def prodErrataExtSched :
    ExtSchedule ProdErrataNode ProdErrataArc ProdErrataMat Unit 2 where
  pIn _ _ _ := 0; pOut p _ t := if p = .pNode ∧ t = 1 then 4 else 0
  flowActive _ _ _ := 0; slaActive _ _ _ := 0; dev _ _ := 0
  negDev _ _ _ := 0; negDevActive _ _ _ := 0

/-- Erratum 2 (non-conservation under verbatim `IsProdDelay`): on `prodErrataNet` with
`τ^P = ![2, 1, 0]`, `(prodErrataSched, prodErrataExtSched)` satisfies `IsExtFeasible` for PATP,
violates `IsProdDelayRepaired`, and delivers `4` units of `fin` from `0` purchased `raw`. -/
theorem erratum_timeVarying_prodDelay_nonconserving :
    IsArcMatConsistent prodErrataNet ∧ IsMassBalancedRecipe prodErrataNet ∧
      IsTerminalFlowDirection prodErrataNet ∧
      IsExtFeasible prodErrataNet prodErrataPar prodErrataEp
        { (default : ExtensionFlags) with patp := true } prodErrataSched prodErrataExtSched ∧
      ¬ IsProdDelayRepaired prodErrataNet prodErrataEp prodErrataExtSched ∧
      (∑ c ∈ prodErrataNet.customers, ∑ m ∈ prodErrataNet.nodeMat c,
        ∑ t : Fin 3, prodErrataSched.dem c m t) ≠
      (∑ sup ∈ prodErrataNet.suppliers, ∑ m ∈ prodErrataNet.nodeMat sup,
        ∑ t : Fin 3, prodErrataSched.buy sup m t) := by
  rcases prodErrataNet_props with ⟨hcons, hbal, hdir, hinP, houtP, hinC, houtS, hcust, hsup⟩
  refine ⟨hcons, hbal, hdir, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ _ _ _ _ ↦ Optimization.isBinary_zero, ?_, trivial, trivial,
    fun _ _ _ _ ↦ rfl, ?_⟩, ?_, ?_⟩
  · exact isShipDelay_of_zero_or_inactive fun _ _ ↦ Or.inl fun _ ↦ ⟨rfl, rfl⟩
  · intro w hw; cases w <;> cases hw
  · intro c hc m _ t
    have hc_eq : c = .cNode := by cases c <;> simp_all [prodErrataNet]
    subst hc_eq; rw [hinC]
    cases m <;> by_cases ht1 : t = 1 <;> simp [prodErrataSched, prodErrataNet, ht1]
  · intro sup hs _ _ _
    have hs_eq : sup = .sNode := by cases sup <;> simp_all [prodErrataNet]
    subst hs_eq; rw [houtS]; simp [prodErrataSched, prodErrataNet]
  · exact ⟨fun _ _ _ _ ↦ rfl, fun a m _ ↦ by cases a <;> cases m <;> rfl,
      fun a m _ ↦ by cases a <;> cases m <;> rfl,
      fun c _ m _ ↦ by cases c <;> cases m <;> rfl, fun _ _ _ _ ↦ rfl⟩
  · exact isUnmetMilp_of_exact_dem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
  · refine ⟨fun _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; norm_num,
      fun _ _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; split_ifs <;> norm_num,
      fun _ _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; norm_num,
      fun _ _ _ _ _ ↦ by dsimp [prodErrataSched, prodErrataPar]; norm_num⟩
  · refine ⟨?_, ⟨fun p _ _ _ t _ ↦ ?_, fun _ _ _ _ t ht ↦ ?_, fun p _ _ _ t ht ↦ ?_⟩,
      fun _ _ _ _ _ ↦ ⟨by dsimp [prodErrataExtSched, prodErrataPar]; norm_num,
        by dsimp [prodErrataExtSched, prodErrataPar]; split_ifs <;> norm_num⟩,
      fun _ _ _ _ ↦ rfl⟩
    · intro p hp m _ t _
      have hp_eq : p = .pNode := by cases p <;> simp_all [prodErrataNet]
      subst hp_eq; rw [hinP, houtP]
      cases m <;> by_cases ht1 : t = 1 <;>
        simp [prodErrataSched, prodErrataExtSched, prodErrataNet, ht1]
    · cases p <;> fin_cases t <;> rfl
    · fin_cases t <;> simp [prodErrataEp] at ht
    · cases p <;> fin_cases t <;> simp [prodErrataEp] at ht <;> rfl
  · intro _ _ _ _ _; rw [BaseParams.invLower_def]
    dsimp [prodErrataPar, prodErrataSched]; norm_num
  · intro hrep
    have hu1 := hrep.2 .pNode rfl () (Finset.mem_singleton_self ()) 1
    have hemp : Finset.univ.filter
        (fun t : Fin 3 ↦ t.val + prodErrataEp.prodDelay .pNode () t = (1 : Fin 3).val) = ∅ := by
      ext t; fin_cases t <;> simp [prodErrataEp]
    rw [hemp, Finset.sum_empty] at hu1; dsimp [prodErrataExtSched] at hu1; norm_num at hu1
  · rw [hcust, hsup]; simp only [Finset.sum_singleton, Fin.sum_univ_three]
    dsimp [prodErrataNet, prodErrataSched]; norm_num

end Erratum2ProdDelay

section Erratum3SlaWindow

/-- Base parameters on `twoNodeNet` for the time-window SLA counterexample (`B^U = 5`, order `3`
at `t = 1`). -/
noncomputable def slaErrataPar : BaseParams TwoNode Unit Unit Empty 2 where
  order c _ t := if c = .cNode ∧ t = 1 then 3 else 0
  bufferStock _ _ _ := 0; bufferFrac _ _ _ := 0; shipDelay _ _ _ := 0
  flowUpper _ _ _ := 5; prodUpper _ := Empty.elim; invUpper _ _ _ := 10
  buyUpper _ _ _ := 5; demUpper _ _ _ := 5; unmetUpper _ _ _ := 10
  fInInit _ _ := 0; fOutInit _ _ := 0; prodInit _ := Empty.elim; invInit _ _ := 0
  buyInit _ _ := 0; demInit _ _ := 0; unmetPrevInit _ _ := 0
  priceDem _ _ _ := 20; costUnmet _ _ _ := 5; costCancel _ _ _ := 15
  costFlow _ _ _ := 1; costBuy _ _ _ := 3; costProd _ := Empty.elim; costInv _ _ _ := 1

/-- Extension parameters on `twoNodeNet` with positive SLA window `τ^{SLA} = 1` and `B^{SLA} = 2`.
-/
noncomputable def slaErrataEp : ExtParams TwoNode Unit Unit Empty 2 where
  prodDelay _ := Empty.elim; flowLower _ _ _ := 1; costFlowFix _ _ _ := 1
  buySla _ _ _ := 2; slaWindow _ _ _ := 1; costDev _ _ := 4; costNegDev _ _ _ := 6

/-- Boolean GDP SLA decision `W_0 = false, W_1 = true, W_2 = false` at supplier `.sNode`. -/
def slaErrataW (sup : TwoNode) (_ : Unit) (t : Fin 3) : Bool :=
  decide (sup = .sNode ∧ t = 1)

/-- Base schedule purchasing `B_0 = 0, B_1 = 3, B_2 = 0` at `.sNode` and delivering `3` at `t = 1`.
-/
noncomputable def slaErrataSched : BaseSchedule TwoNode Unit Unit Empty 2 where
  fIn _ _ t := if t = 1 then 3 else 0
  fOut _ _ t := if t = 1 then 3 else 0
  prod _ := Empty.elim; inv _ _ _ := 0; unmet _ _ _ := 0; cancel _ _ _ := 0
  buy sup _ t := if sup = .sNode ∧ t = 1 then 3 else 0
  dem c _ t := if c = .cNode ∧ t = 1 then 3 else 0

/-- Extended schedule setting `slaActive = boolIndicator ∘ slaErrataW`
(`w_0 = 0, w_1 = 1, w_2 = 0`). -/
noncomputable def slaErrataExtSched : ExtSchedule TwoNode Unit Unit Empty 2 where
  pIn _ := Empty.elim; pOut _ := Empty.elim; flowActive _ _ _ := 0
  slaActive sup m t := boolIndicator (slaErrataW sup m t)
  dev _ _ := 0; negDev _ _ _ := 0; negDevActive _ _ _ := 0

/-- Erratum 3 (time-window SLA MILP inequivalence): for `τ^{SLA} = 1 > 0`, `B^{SLA} = 2`, and
`B^U = 5`, purchasing `B = ![0, 3, 0]` with `W = ![false, true, false]` (`w = boolIndicator ∘ W`)
satisfies `S^{SLA} ⊆ S`, `IsBaseFeasible`, `IsSlaWindowDisjunctive`, and `IsSlaWindowMilpRepaired`
(hence `IsExtFeasible` with `sla := .window`), yet violates verbatim `IsSlaWindowMilp` at `t = 0`.
-/
theorem erratum_slaWindow_milp_inequivalent :
    (∀ n : TwoNode, twoNodeNet.slaSupplier n → twoNodeNet.isSupplier n) ∧
      (0 : Fin 3).val + slaErrataEp.slaWindow .sNode () 0 ≤ 2 ∧
      IsBaseFeasible twoNodeNet slaErrataPar slaErrataSched ∧
      IsSlaWindowDisjunctive twoNodeNet slaErrataPar slaErrataEp slaErrataSched slaErrataW ∧
      IsSlaWindowMilpRepaired twoNodeNet slaErrataPar slaErrataEp
        (slaWindowBigM slaErrataPar slaErrataEp) slaErrataSched slaErrataExtSched ∧
      IsExtFeasible twoNodeNet slaErrataPar slaErrataEp
        { (default : ExtensionFlags) with sla := .window } slaErrataSched slaErrataExtSched ∧
      ¬ IsSlaWindowMilp twoNodeNet slaErrataPar slaErrataEp slaErrataSched slaErrataExtSched := by
  have hwin0 : slaWindowFinset slaErrataEp .sNode () 0 = {0, 1} := by
    rw [slaWindowFinset_def]
    change Finset.univ.filter (fun t' : Fin 3 ↦ 0 ≤ t'.val ∧ t'.val ≤ 0 + 1) = {0, 1}; decide
  have hwin1 : slaWindowFinset slaErrataEp .sNode () 1 = {1, 2} := by
    rw [slaWindowFinset_def]
    change Finset.univ.filter (fun t' : Fin 3 ↦ 1 ≤ t'.val ∧ t'.val ≤ 1 + 1) = {1, 2}; decide
  have hbase : IsBaseFeasible twoNodeNet slaErrataPar slaErrataSched :=
    twoNodeNet_isBaseFeasible (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ by simp [slaErrataSched])
      (fun _ ↦ by simp [slaErrataSched]) ⟨rfl, rfl, rfl, rfl⟩
      (isUnmetMilp_of_exact_dem (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl))
      ⟨fun _ ↦ by dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num,
       fun _ ↦ by dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num,
       fun _ ↦ by dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num,
       fun _ ↦ by dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num,
       fun _ ↦ by dsimp [slaErrataSched, slaErrataPar]; norm_num⟩
      (fun _ _ _ _ _ ↦ Optimization.isBinary_zero)
  have hdisj : IsSlaWindowDisjunctive twoNodeNet slaErrataPar slaErrataEp slaErrataSched
      slaErrataW := by
    intro sup hsup m _ t ht
    have hsup_eq : sup = .sNode := hsup.2
    subst hsup_eq; cases m
    fin_cases t <;> dsimp only
    · dsimp [slaErrataW, slaErrataSched]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, slaWindowSum_def, hwin1]
      simp [slaErrataW, slaErrataSched, slaErrataEp, slaErrataPar]; norm_num
    · dsimp [slaErrataEp] at ht; omega
  have hrep : IsSlaWindowMilpRepaired twoNodeNet slaErrataPar slaErrataEp
      (slaWindowBigM slaErrataPar slaErrataEp) slaErrataSched slaErrataExtSched :=
    (isSlaWindowDisjunctive_iff_isSlaWindowMilpRepaired twoNodeNet slaErrataPar slaErrataEp
      (slaWindowBigM slaErrataPar slaErrataEp) slaErrataSched slaErrataExtSched slaErrataW
      (fun _ _ _ _ _ ↦ by dsimp [slaErrataSched]; split_ifs <;> norm_num)
      (fun _ _ _ _ _ ↦ by dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num)
      (fun _ _ _ _ _ _ ↦ slaWindowBigM_sufficient fun _ ↦ by
        dsimp [slaErrataSched, slaErrataPar]; split_ifs <;> norm_num)
      (fun _ _ _ _ _ ↦ rfl)).mp hdisj
  have hext : IsExtFeasible twoNodeNet slaErrataPar slaErrataEp
      { (default : ExtensionFlags) with sla := .window } slaErrataSched slaErrataExtSched := by
    rcases (isBaseFeasible_iff_isExtFeasible_default twoNodeNet slaErrataPar slaErrataEp
      slaErrataSched slaErrataExtSched).mp hbase with ⟨h1, h2, h3, _, _, h6, h7⟩
    exact ⟨h1, h2, h3, trivial, ⟨hrep, fun _ _ _ _ _ ↦ isBinary_boolIndicator _⟩, h6, h7⟩
  refine ⟨fun n hn ↦ by subst hn; rfl, by decide, hbase, hdisj, hrep, hext, ?_⟩
  intro hmilp
  have h0 := hmilp .sNode ⟨rfl, rfl⟩ () (Finset.mem_singleton_self ()) 0 (by decide)
  have hsum0 : slaWindowSum slaErrataEp slaErrataSched .sNode () 0 = 3 := by
    rw [slaWindowSum_def, hwin0]; simp [slaErrataSched]
  have hact0 : slaErrataExtSched.slaActive .sNode () 0 = 0 := rfl
  rw [hsum0, hact0] at h0; dsimp [slaErrataPar] at h0; linarith [h0.2]

end Erratum3SlaWindow

end Papers.arxiv_2412_08046
