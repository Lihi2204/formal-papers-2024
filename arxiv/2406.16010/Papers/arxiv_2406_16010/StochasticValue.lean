module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.Defs

/-!
# Recourse Convexity, Value Functions, EVPI, and Dynamic vs. Static Capacity Planning

Analytical properties of the two-stage multi-period stochastic hub capacity planning and relay
routing model under standard Lean axioms for `arXiv:2406.16010v1` (*Multi-Period Stochastic
Logistic Hub Capacity Planning for Relay Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan,
and Benoit Montreuil):

1. **Relatively complete recourse & LP convexity**: path-flow construction along directed paths
   proving feasibility of second-stage period recourse
   (`exists_periodProperFeasible_of_hasDirectedPath`, `exists_recoursePlan_isMSHCRPLPFeasible`),
   `Module ℝ` instances on `PeriodRecourse` and `RecoursePlan`, convexity of LP feasible regions,
   and linearity of `totalObjective`.
2. **Value functions, EVPI, and dynamic vs. static planning**: `optPeriodRecourseVal`, season
   Wait-and-See and EVPI bridges (`seasonWaitAndSeeVal`, `multiSeasonWaitAndSeeVal`,
   `multiSeasonEVPI`) to `PaperLib.Optimization.StochasticProgramming.Basic`, dynamic dominance
   (`dynamicOptVal_le_staticOptVal`), and strict two-season dynamic savings
   (`exists_strict_dynamic_savings`).

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
`\label{Sec:pd}`, `\label{Sec:model}`, `\label{eq:1}`--`\label{eq:9}`, `\label{Sec:er}`, and
`\label{tab:results}`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

/-! ### 1. Relatively complete second-stage recourse and LP relaxation convexity -/

section AlgebraicStructure

variable {V : Type*} {K : ℕ} {Period Scenario : Fin (K + 1) → Type*}

instance instZeroPeriodRecourse : Zero (PeriodRecourse V) := ⟨⟨0, 0⟩⟩
instance instAddPeriodRecourse : Add (PeriodRecourse V) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.flow + r₂.flow, r₁.extraCap + r₂.extraCap⟩⟩
instance instNegPeriodRecourse : Neg (PeriodRecourse V) := ⟨fun r ↦ ⟨-r.flow, -r.extraCap⟩⟩
instance instSubPeriodRecourse : Sub (PeriodRecourse V) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.flow - r₂.flow, r₁.extraCap - r₂.extraCap⟩⟩
instance instSMulPeriodRecourse (R : Type*) [SMul R ℝ] : SMul R (PeriodRecourse V) :=
  ⟨fun c r ↦ ⟨c • r.flow, c • r.extraCap⟩⟩

@[simp, grind =] lemma PeriodRecourse.zero_flow : (0 : PeriodRecourse V).flow = 0 := rfl
@[simp, grind =] lemma PeriodRecourse.zero_extraCap : (0 : PeriodRecourse V).extraCap = 0 := rfl
@[simp, grind =] lemma PeriodRecourse.add_flow (r₁ r₂ : PeriodRecourse V) :
    (r₁ + r₂).flow = r₁.flow + r₂.flow := rfl
@[simp, grind =] lemma PeriodRecourse.add_extraCap (r₁ r₂ : PeriodRecourse V) :
    (r₁ + r₂).extraCap = r₁.extraCap + r₂.extraCap := rfl
@[simp, grind =] lemma PeriodRecourse.neg_flow (r : PeriodRecourse V) : (-r).flow = -r.flow := rfl
@[simp, grind =] lemma PeriodRecourse.neg_extraCap (r : PeriodRecourse V) :
    (-r).extraCap = -r.extraCap := rfl
@[simp, grind =] lemma PeriodRecourse.sub_flow (r₁ r₂ : PeriodRecourse V) :
    (r₁ - r₂).flow = r₁.flow - r₂.flow := rfl
@[simp, grind =] lemma PeriodRecourse.sub_extraCap (r₁ r₂ : PeriodRecourse V) :
    (r₁ - r₂).extraCap = r₁.extraCap - r₂.extraCap := rfl
@[simp, grind =] lemma PeriodRecourse.smul_flow {R : Type*} [SMul R ℝ]
    (c : R) (r : PeriodRecourse V) : (c • r).flow = c • r.flow := rfl
@[simp, grind =] lemma PeriodRecourse.smul_extraCap {R : Type*} [SMul R ℝ]
    (c : R) (r : PeriodRecourse V) : (c • r).extraCap = c • r.extraCap := rfl

instance instAddCommGroupPeriodRecourse : AddCommGroup (PeriodRecourse V) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n r := n • r
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z r := z • r
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance instModuleRealPeriodRecourse : Module ℝ (PeriodRecourse V) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul a b _ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a _ _ := by ext <;> exact smul_add a _ _
  add_smul a b _ := by ext <;> exact add_smul a b _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

instance instZeroRecoursePlan : Zero (RecoursePlan V K Period Scenario) := ⟨⟨0, 0⟩⟩
instance instAddRecoursePlan : Add (RecoursePlan V K Period Scenario) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.flow + r₂.flow, r₁.extraCap + r₂.extraCap⟩⟩
instance instNegRecoursePlan : Neg (RecoursePlan V K Period Scenario) :=
  ⟨fun r ↦ ⟨-r.flow, -r.extraCap⟩⟩
instance instSubRecoursePlan : Sub (RecoursePlan V K Period Scenario) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.flow - r₂.flow, r₁.extraCap - r₂.extraCap⟩⟩
instance instSMulRecoursePlan (R : Type*) [SMul R ℝ] :
    SMul R (RecoursePlan V K Period Scenario) := ⟨fun c r ↦ ⟨c • r.flow, c • r.extraCap⟩⟩

@[simp, grind =] lemma RecoursePlan.zero_flow :
    (0 : RecoursePlan V K Period Scenario).flow = 0 := rfl
@[simp, grind =] lemma RecoursePlan.zero_extraCap :
    (0 : RecoursePlan V K Period Scenario).extraCap = 0 := rfl
@[simp, grind =] lemma RecoursePlan.add_flow (r₁ r₂ : RecoursePlan V K Period Scenario) :
    (r₁ + r₂).flow = r₁.flow + r₂.flow := rfl
@[simp, grind =] lemma RecoursePlan.add_extraCap (r₁ r₂ : RecoursePlan V K Period Scenario) :
    (r₁ + r₂).extraCap = r₁.extraCap + r₂.extraCap := rfl
@[simp, grind =] lemma RecoursePlan.neg_flow (r : RecoursePlan V K Period Scenario) :
    (-r).flow = -r.flow := rfl
@[simp, grind =] lemma RecoursePlan.neg_extraCap (r : RecoursePlan V K Period Scenario) :
    (-r).extraCap = -r.extraCap := rfl
@[simp, grind =] lemma RecoursePlan.sub_flow (r₁ r₂ : RecoursePlan V K Period Scenario) :
    (r₁ - r₂).flow = r₁.flow - r₂.flow := rfl
@[simp, grind =] lemma RecoursePlan.sub_extraCap (r₁ r₂ : RecoursePlan V K Period Scenario) :
    (r₁ - r₂).extraCap = r₁.extraCap - r₂.extraCap := rfl
@[simp, grind =] lemma RecoursePlan.smul_flow {R : Type*} [SMul R ℝ]
    (c : R) (r : RecoursePlan V K Period Scenario) : (c • r).flow = c • r.flow := rfl
@[simp, grind =] lemma RecoursePlan.smul_extraCap {R : Type*} [SMul R ℝ]
    (c : R) (r : RecoursePlan V K Period Scenario) : (c • r).extraCap = c • r.extraCap := rfl

instance instAddCommGroupRecoursePlan : AddCommGroup (RecoursePlan V K Period Scenario) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n r := n • r
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z r := z • r
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance instModuleRealRecoursePlan : Module ℝ (RecoursePlan V K Period Scenario) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul a b _ := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a _ _ := by ext <;> exact smul_add a _ _
  add_smul a b _ := by ext <;> exact add_smul a b _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

@[simp, grind =] lemma RecoursePlan.atPeriod_zero (t : Fin (K + 1)) (φ : Period t)
    (ω : Scenario t) : (0 : RecoursePlan V K Period Scenario).atPeriod t φ ω = 0 := by ext <;> rfl
@[simp, grind =] lemma RecoursePlan.atPeriod_add (r₁ r₂ : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    (r₁ + r₂).atPeriod t φ ω = r₁.atPeriod t φ ω + r₂.atPeriod t φ ω := by ext <;> rfl
@[simp, grind =] lemma RecoursePlan.atPeriod_smul (a : ℝ) (r : RecoursePlan V K Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    (a • r).atPeriod t φ ω = a • r.atPeriod t φ ω := by ext <;> rfl

end AlgebraicStructure

section RelativelyCompleteRecourse

private def quiverPathArcFlow {V : Type*} [DecidableEq V] [Quiver V] {u : V} :
    ∀ {v : V}, Quiver.Path u v → V × V → ℝ
  | _, Quiver.Path.nil => fun _ ↦ 0
  | w, Quiver.Path.cons (b := b) p _ => fun a ↦ quiverPathArcFlow p a + if a = (b, w) then 1 else 0

private lemma quiverPathArcFlow_nonneg {V : Type*} [DecidableEq V] [Quiver V] {u v : V}
    (γ : Quiver.Path u v) (a : V × V) : 0 ≤ quiverPathArcFlow γ a := by
  induction γ with
  | nil => exact le_rfl
  | cons p _ ih => dsimp [quiverPathArcFlow]; split_ifs <;> linarith

variable {V : Type*} [DecidableEq V]

private lemma netNodeFlow_single_arc (net : RelayNetwork V) {b c : V}
    (hbc : (b, c) ∈ net.arcs) (z : V) :
    netNodeFlow net (fun a ↦ if a = (b, c) then (1 : ℝ) else 0) z =
      (if z = b then 1 else 0) - (if z = c then 1 else 0) := by
  rw [netNodeFlow_def]
  have hOut : ∑ a ∈ net.outArcs z, (if a = (b, c) then (1 : ℝ) else 0) =
      if z = b then 1 else 0 := by
    rw [Finset.sum_ite_eq']; by_cases hzb : z = b
    · subst hzb; simp [hbc]
    · have hNot : (b, c) ∉ net.outArcs z := by
        rw [RelayNetwork.mem_outArcs_iff]; rintro ⟨_, hEq⟩; exact hzb hEq.symm
      simp [hzb, hNot]
  have hIn : ∑ a ∈ net.inArcs z, (if a = (b, c) then (1 : ℝ) else 0) = if z = c then 1 else 0 := by
    rw [Finset.sum_ite_eq']; by_cases hzc : z = c
    · subst hzc; simp [hbc]
    · have hNot : (b, c) ∉ net.inArcs z := by
        rw [RelayNetwork.mem_inArcs_iff]; rintro ⟨_, hEq⟩; exact hzc hEq.symm
      simp [hzc, hNot]
  rw [hOut, hIn]

private lemma netNodeFlow_quiverPathArcFlow (net : RelayNetwork V) {u v : V}
    (γ : @Quiver.Path V net.toQuiver u v) (z : V) :
    netNodeFlow net (@quiverPathArcFlow V _ net.toQuiver u v γ) z = nodeSupply 1 u v z := by
  let _ : Quiver V := net.toQuiver
  induction γ with
  | nil => rw [nodeSupply_self_od]; simp [quiverPathArcFlow, netNodeFlow_apply]
  | @cons b c p e ih =>
      have hAdd : netNodeFlow net (quiverPathArcFlow (Quiver.Path.cons p e)) z =
          netNodeFlow net (quiverPathArcFlow p) z +
            netNodeFlow net (fun a ↦ if a = (b, c) then (1 : ℝ) else 0) z := by
        simp only [quiverPathArcFlow, netNodeFlow_apply, Finset.sum_add_distrib]; ring
      rw [hAdd, ih, netNodeFlow_single_arc net e.down z, nodeSupply_apply, nodeSupply_apply]; ring

private lemma netNodeFlow_smul (net : RelayNetwork V) (q : ℝ) (f : V × V → ℝ) (z : V) :
    netNodeFlow net (fun a ↦ q * f a) z = q * netNodeFlow net f z := by
  rw [netNodeFlow_def, netNodeFlow_def, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub]

/-- **Relatively complete second-stage recourse**: whenever period duration is strictly positive,
active origin-destination demands are nonnegative, every active origin-destination pair is
connected by a directed path in `P.net`, and contracted hub capacities at `X` are nonnegative on
`P.net.hubs`, there exists a proper-flow feasible single-period recourse `r` for `(X, t, φ, ω)`. -/
theorem exists_periodProperFeasible_of_hasDirectedPath {K L : ℕ}
    {Period Scenario : Fin (K + 1) → Type*}
    (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t)
    (hDays : 0 < P.periodDays)
    (hDem : ∀ p ∈ P.net.odPairs, 0 ≤ P.demand t φ ω p.1 p.2)
    (hPath : ∀ p ∈ P.net.odPairs, P.net.HasDirectedPath p.1 p.2)
    (hCap : ∀ h ∈ P.net.hubs, 0 ≤ contractedHubCap P X h t) :
    ∃ r : PeriodRecourse V, IsPeriodProperFeasible P X t φ ω r := by
  classical
  let F : V → V → (V × V) → ℝ := fun o d a ↦
    if hp : (o, d) ∈ P.net.odPairs then
      P.demand t φ ω o d * @quiverPathArcFlow V _ P.net.toQuiver o d
        ((RelayNetwork.hasDirectedPath_iff.mp (hPath (o, d) hp)).some) a
    else 0
  have hF_nonneg : ∀ p ∈ P.net.odPairs, ∀ a ∈ P.net.arcs, 0 ≤ F p.1 p.2 a := by
    intro ⟨o, d⟩ hp a _; dsimp [F]; split_ifs
    exact mul_nonneg (hDem (o, d) hp) (@quiverPathArcFlow_nonneg V _ P.net.toQuiver o d _ a)
  let E : V → ℝ := fun h ↦ hubInflowVolume P.net F h / P.periodDays
  refine ⟨⟨F, E⟩, ?_⟩; rw [isPeriodProperFeasible_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [isProperFlowConserved_iff]; intro ⟨o, d⟩ hp v
    have hFeq : F o d = fun a ↦ P.demand t φ ω o d * @quiverPathArcFlow V _ P.net.toQuiver o d
        ((RelayNetwork.hasDirectedPath_iff.mp (hPath (o, d) hp)).some) a := by
      ext a; dsimp [F]; split_ifs; rfl
    change netNodeFlow P.net (F o d) v = nodeSupply (P.demand t φ ω o d) o d v
    rw [hFeq, netNodeFlow_smul, netNodeFlow_quiverPathArcFlow, nodeSupply_apply, nodeSupply_apply]
    split_ifs <;> ring
  · rw [isHubCapSatisfied_iff]; intro h hh
    change hubInflowVolume P.net F h ≤ P.periodDays * (contractedHubCap P X h t + E h)
    dsimp only [E]
    have hMul : P.periodDays * (hubInflowVolume P.net F h / P.periodDays) =
        hubInflowVolume P.net F h := mul_div_cancel₀ _ hDays.ne'
    have hCapH := hCap h hh; nlinarith
  · rw [isPeriodRecourseNonneg_iff]; refine ⟨hF_nonneg, fun h _ ↦ ?_⟩
    change 0 ≤ hubInflowVolume P.net F h / P.periodDays
    refine div_nonneg ?_ hDays.le; rw [hubInflowVolume_def]
    exact Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun a ha ↦
      hF_nonneg p hp a (P.net.inArcs_subset_arcs h ha)

/-- Under LP-feasible first-stage schedule `X`, nonnegative modular capacities `P.hubCap`, positive
period duration, nonnegative demands, and directed origin-destination reachability, there exists a
complete recourse plan `rec` satisfying `IsMSHCRPLPFeasible P X rec`. -/
theorem exists_recoursePlan_isMSHCRPLPFeasible {K L : ℕ}
    {Period Scenario : Fin (K + 1) → Type*}
    (P : HubCapacityProgram V K L Period Scenario)
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX : IsFirstStageLPFeasible P.net X) (hDays : 0 < P.periodDays)
    (hHubCap : ∀ h ∈ P.net.hubs, ∀ l : Fin (L + 1), 0 ≤ P.hubCap h l)
    (hDem : ∀ t φ ω, ∀ p ∈ P.net.odPairs, 0 ≤ P.demand t φ ω p.1 p.2)
    (hPath : ∀ p ∈ P.net.odPairs, P.net.HasDirectedPath p.1 p.2) :
    ∃ rec : RecoursePlan V K Period Scenario, IsMSHCRPLPFeasible P X rec := by
  have hXNonneg := (isFirstStageLPFeasible_iff.mp hX).1
  have hCapNonneg : ∀ t : Fin (K + 1), ∀ h ∈ P.net.hubs, 0 ≤ contractedHubCap P X h t := by
    intro t h hh; rw [contractedHubCap_def]
    exact Finset.sum_nonneg fun l₁ _ ↦ Finset.sum_nonneg fun l₂ _ ↦
      mul_nonneg (hHubCap h hh l₂) (hXNonneg h hh l₁ l₂ t)
  have hEx : ∀ t φ ω, ∃ r : PeriodRecourse V, IsPeriodProperFeasible P X t φ ω r :=
    fun t φ ω ↦ exists_periodProperFeasible_of_hasDirectedPath P X t φ ω hDays (hDem t φ ω) hPath
      (hCapNonneg t)
  let rChoice : ∀ t, Period t → Scenario t → PeriodRecourse V := fun t φ ω ↦ (hEx t φ ω).choose
  refine ⟨⟨fun t φ ω ↦ (rChoice t φ ω).flow, fun t φ ω ↦ (rChoice t φ ω).extraCap⟩, ?_⟩
  rw [isMSHCRPLPFeasible_iff]; exact ⟨hX, fun t φ ω ↦ (hEx t φ ω).choose_spec⟩

end RelativelyCompleteRecourse

section LPConvexity

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Linearity of `firstStageHubCost` under affine/linear combinations of first-stage schedules. -/
theorem firstStageHubCost_combo (P : HubCapacityProgram V K L Period Scenario)
    (a b : ℝ) (X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) :
    firstStageHubCost P (a • X₁ + b • X₂) =
      a * firstStageHubCost P X₁ + b * firstStageHubCost P X₂ := by
  simp only [firstStageHubCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring

/-- Linearity of `contractedHubCap` in the first-stage schedule `X`. -/
theorem contractedHubCap_combo (P : HubCapacityProgram V K L Period Scenario)
    (a b : ℝ) (X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (h : V) (t : Fin (K + 1)) :
    contractedHubCap P (a • X₁ + b • X₂) h t =
      a * contractedHubCap P X₁ h t + b * contractedHubCap P X₂ h t := by
  simp only [contractedHubCap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring

/-- Linearity of `periodRecourseCost` in the single-period recourse vector `r`. -/
theorem periodRecourseCost_combo (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) (a b : ℝ) (r₁ r₂ : PeriodRecourse V) :
    periodRecourseCost P t φ ω (a • r₁ + b • r₂) =
      a * periodRecourseCost P t φ ω r₁ + b * periodRecourseCost P t φ ω r₂ := by
  simp only [periodRecourseCost_apply, periodTransportCost_apply, periodExtraCapCost_apply,
    PeriodRecourse.add_flow, PeriodRecourse.smul_flow, PeriodRecourse.add_extraCap,
    PeriodRecourse.smul_extraCap, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_left_comm]
  ring

/-- Linearity of `expectedSecondStageCost` in the second-stage recourse plan `rec`. -/
theorem expectedSecondStageCost_combo [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (a b : ℝ)
    (rec₁ rec₂ : RecoursePlan V K Period Scenario) :
    expectedSecondStageCost P (a • rec₁ + b • rec₂) =
      a * expectedSecondStageCost P rec₁ + b * expectedSecondStageCost P rec₂ := by
  simp only [expectedSecondStageCost_apply, RecoursePlan.atPeriod_add, RecoursePlan.atPeriod_smul,
    periodRecourseCost_combo, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun ω _ ↦
    Finset.sum_congr rfl fun φ _ ↦ by ring

/-- Linearity of `totalObjective` under linear combinations of `(X, rec)`. -/
theorem totalObjective_combo [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) (a b : ℝ)
    (X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec₁ rec₂ : RecoursePlan V K Period Scenario) :
    totalObjective P (a • X₁ + b • X₂) (a • rec₁ + b • rec₂) =
      a * totalObjective P X₁ rec₁ + b * totalObjective P X₂ rec₂ := by
  rw [totalObjective_def, totalObjective_def, totalObjective_def,
    firstStageHubCost_combo, expectedSecondStageCost_combo]; ring

/-- Convex combinations preserve `IsFirstStageLPFeasible`. -/
theorem IsFirstStageLPFeasible.combo {net : RelayNetwork V}
    {X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    (hX₁ : IsFirstStageLPFeasible net X₁) (hX₂ : IsFirstStageLPFeasible net X₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFirstStageLPFeasible net (a • X₁ + b • X₂) := by
  rw [isFirstStageLPFeasible_iff] at hX₁ hX₂ ⊢
  rcases hX₁ with ⟨hN₁, hI₁, hS₁, hC₁⟩; rcases hX₂ with ⟨hN₂, hI₂, hS₂, hC₂⟩
  refine ⟨fun h hh l₁ l₂ t ↦ ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hN₁ h hh l₁ l₂ t)) (mul_nonneg hb (hN₂ h hh l₁ l₂ t))
  · rw [isInitialCapEmpty_iff] at hI₁ hI₂ ⊢; intro h hh
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hI₁ h hh, hI₂ h hh, mul_one, hab]
  · rw [isSingleStrategyPerSeason_iff] at hS₁ hS₂ ⊢; intro h hh t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hS₁ h hh t, hS₂ h hh t, mul_one, hab]
  · rw [isConsecutiveCapTransition_iff] at hC₁ hC₂ ⊢; intro l h hh s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hC₁ l h hh s, hC₂ l h hh s]

/-- The set of LP-feasible first-stage schedules is convex over `ℝ`. -/
theorem convex_setOf_isFirstStageLPFeasible (net : RelayNetwork V) :
    Convex ℝ { X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ |
      IsFirstStageLPFeasible net X } :=
  fun _ hX₁ _ hX₂ _ _ ha hb hab ↦ hX₁.combo hX₂ ha hb hab

section DecidableLPConvexity

variable [DecidableEq V]

/-- Convex combinations preserve `IsPeriodProperFeasible`. -/
theorem IsPeriodProperFeasible.combo {P : HubCapacityProgram V K L Period Scenario}
    {X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r₁ r₂ : PeriodRecourse V}
    (hr₁ : IsPeriodProperFeasible P X₁ t φ ω r₁) (hr₂ : IsPeriodProperFeasible P X₂ t φ ω r₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPeriodProperFeasible P (a • X₁ + b • X₂) t φ ω (a • r₁ + b • r₂) := by
  rw [isPeriodProperFeasible_iff] at hr₁ hr₂ ⊢
  rcases hr₁ with ⟨hF₁, hCap₁, hN₁⟩; rcases hr₂ with ⟨hF₂, hCap₂, hN₂⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperFlowConserved_iff] at hF₁ hF₂ ⊢; intro p hp v
    have hLin : netNodeFlow P.net ((a • r₁ + b • r₂).flow p.1 p.2) v =
        a * netNodeFlow P.net (r₁.flow p.1 p.2) v + b * netNodeFlow P.net (r₂.flow p.1 p.2) v := by
      simp only [PeriodRecourse.add_flow, PeriodRecourse.smul_flow, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, netNodeFlow_apply, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hLin, hF₁ p hp v, hF₂ p hp v, ← add_mul, hab, one_mul]
  · rw [isHubCapSatisfied_iff] at hCap₁ hCap₂ ⊢; intro h hh
    have hInLin : hubInflowVolume P.net (a • r₁ + b • r₂).flow h =
        a * hubInflowVolume P.net r₁.flow h + b * hubInflowVolume P.net r₂.flow h := by
      simp only [hubInflowVolume_apply, PeriodRecourse.add_flow, PeriodRecourse.smul_flow,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hInLin, contractedHubCap_combo]
    simp only [PeriodRecourse.add_extraCap, PeriodRecourse.smul_extraCap, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hCap₁ h hh) ha, mul_le_mul_of_nonneg_left (hCap₂ h hh) hb]
  · rw [isPeriodRecourseNonneg_iff] at hN₁ hN₂ ⊢
    refine ⟨fun p hp arc harc ↦ ?_, fun h hh ↦ ?_⟩
    · simp only [PeriodRecourse.add_flow, PeriodRecourse.smul_flow, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hN₁.1 p hp arc harc)) (mul_nonneg hb (hN₂.1 p hp arc harc))
    · simp only [PeriodRecourse.add_extraCap, PeriodRecourse.smul_extraCap, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hN₁.2 h hh)) (mul_nonneg hb (hN₂.2 h hh))

/-- Convex combinations preserve full two-stage LP relaxation feasibility `IsMSHCRPLPFeasible`. -/
theorem IsMSHCRPLPFeasible.combo {P : HubCapacityProgram V K L Period Scenario}
    {X₁ X₂ : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec₁ rec₂ : RecoursePlan V K Period Scenario}
    (h₁ : IsMSHCRPLPFeasible P X₁ rec₁) (h₂ : IsMSHCRPLPFeasible P X₂ rec₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsMSHCRPLPFeasible P (a • X₁ + b • X₂) (a • rec₁ + b • rec₂) := by
  rw [isMSHCRPLPFeasible_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1.combo h₂.1 ha hb hab, fun t φ ω ↦ ?_⟩
  rw [RecoursePlan.atPeriod_add, RecoursePlan.atPeriod_smul, RecoursePlan.atPeriod_smul]
  exact (h₁.2 t φ ω).combo (h₂.2 t φ ω) ha hb hab

/-- The LP-relaxed two-stage MSHCRP feasible region is convex over `ℝ`. -/
theorem convex_setOf_isMSHCRPLPFeasible (P : HubCapacityProgram V K L Period Scenario) :
    Convex ℝ { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario | IsMSHCRPLPFeasible P pair.1 pair.2 } :=
  fun _ h₁ _ h₂ _ _ ha hb hab ↦ h₁.combo h₂ ha hb hab

/-- Convexity of `totalObjective` on the LP-relaxed feasible region `IsMSHCRPLPFeasible`. -/
theorem convexOn_totalObjective_lpFeasible [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    (P : HubCapacityProgram V K L Period Scenario) :
    ConvexOn ℝ { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario | IsMSHCRPLPFeasible P pair.1 pair.2 }
      (fun pair ↦ totalObjective P pair.1 pair.2) := by
  refine ⟨convex_setOf_isMSHCRPLPFeasible P, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact (totalObjective_combo P a b p₁.1 p₂.1 p₁.2 p₂.2).le

end DecidableLPConvexity

end LPConvexity

/-! ### 2. Two-stage value function, EVPI bridge, and dynamic vs. static planning -/

section ValueFunctionsAndDynamicDominance

variable {V : Type*} {K L : ℕ} {Period Scenario : Fin (K + 1) → Type*}

/-- Nonnegativity of `periodRecourseCost` on every `IsPeriodRecourseNonneg` recourse under
nonnegative flow unit cost, arc travel times, and extra-capacity penalties. -/
theorem periodRecourseCost_nonneg_of_nonneg {P : HubCapacityProgram V K L Period Scenario}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r : PeriodRecourse V}
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h)
    (hNonneg : IsPeriodRecourseNonneg P.net r) : 0 ≤ periodRecourseCost P t φ ω r := by
  rw [isPeriodRecourseNonneg_iff] at hNonneg
  rw [periodRecourseCost_def, periodTransportCost_def, periodExtraCapCost_def]
  exact add_nonneg (Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (mul_nonneg hFlowCost (hTime a ha)) (hNonneg.1 p hp a ha))
    (Finset.sum_nonneg fun h hh ↦ mul_nonneg (hPen h hh) (hNonneg.2 h hh))

/-- Season-`t` scenario cost combining season-`t` first-stage hub cost and season-`t` period
recourse costs under scenario `ω`. -/
def seasonScenarioTotalCost [∀ t, Fintype (Period t)]
    (P : HubCapacityProgram V K L Period Scenario) (t : Fin (K + 1)) (ω : Scenario t)
    (pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario) : ℝ :=
  (∑ h ∈ P.net.hubs, ∑ l₁ : Fin (L + 1), ∑ l₂ : Fin (L + 1), P.hubCost h l₁ l₂ * pair.1 h l₁ l₂ t) +
    ∑ φ : Period t, periodRecourseCost P t φ ω (pair.2.atPeriod t φ ω)

lemma seasonScenarioTotalCost_def [∀ t, Fintype (Period t)]
    (P : HubCapacityProgram V K L Period Scenario) (t : Fin (K + 1)) (ω : Scenario t)
    (pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario) :
    seasonScenarioTotalCost P t ω pair = (∑ h ∈ P.net.hubs, ∑ l₁ : Fin (L + 1),
      ∑ l₂ : Fin (L + 1), P.hubCost h l₁ l₂ * pair.1 h l₁ l₂ t) +
      ∑ φ : Period t, periodRecourseCost P t φ ω (pair.2.atPeriod t φ ω) := rfl

@[simp, grind =] lemma seasonScenarioTotalCost_apply [∀ t, Fintype (Period t)]
    (P : HubCapacityProgram V K L Period Scenario) (t : Fin (K + 1)) (ω : Scenario t)
    (pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario) :
    seasonScenarioTotalCost P t ω pair = (∑ h ∈ P.net.hubs, ∑ l₁ : Fin (L + 1),
      ∑ l₂ : Fin (L + 1), P.hubCost h l₁ l₂ * pair.1 h l₁ l₂ t) +
      ∑ φ : Period t, periodRecourseCost P t φ ω (pair.2.atPeriod t φ ω) := rfl

/-- Under `P.HasSeasonProbWeights`, `totalObjective P X rec` decomposes as the season sum of
`Optimization.recourseObjective (P.prob t) (seasonScenarioTotalCost P t) (X, rec)`. -/
theorem totalObjective_eq_sum_season_recourseObjective
    [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]
    {P : HubCapacityProgram V K L Period Scenario} (hProb : P.HasSeasonProbWeights)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (rec : RecoursePlan V K Period Scenario) :
    totalObjective P X rec = ∑ t : Fin (K + 1),
      Optimization.recourseObjective (P.prob t) (seasonScenarioTotalCost P t) (X, rec) := by
  rw [totalObjective_def, firstStageHubCost_def, expectedSecondStageCost_eq_sum_recourseObjective,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Optimization.recourseObjective_apply, Optimization.recourseObjective_apply]
  simp only [seasonScenarioTotalCost_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hProb.sum_prob_eq_one t, one_mul]

section DecidableValueFunctions

variable [DecidableEq V]

/-- Optimal single-period second-stage recourse value for first-stage schedule `X` in season `t`,
period `φ`, and scenario `ω`. -/
noncomputable def optPeriodRecourseVal (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) : ℝ :=
  sInf (periodRecourseCost P t φ ω '' { r : PeriodRecourse V | IsPeriodProperFeasible P X t φ ω r })

lemma optPeriodRecourseVal_def (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    optPeriodRecourseVal P X t φ ω = sInf (periodRecourseCost P t φ ω ''
      { r : PeriodRecourse V | IsPeriodProperFeasible P X t φ ω r }) := rfl

@[simp, grind =] lemma optPeriodRecourseVal_apply (P : HubCapacityProgram V K L Period Scenario)
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    (t : Fin (K + 1)) (φ : Period t) (ω : Scenario t) :
    optPeriodRecourseVal P X t φ ω = sInf (periodRecourseCost P t φ ω ''
      { r : PeriodRecourse V | IsPeriodProperFeasible P X t φ ω r }) := rfl

/-- Lower-boundedness of `periodRecourseCost` over proper-feasible recourses under nonnegative unit
flow cost, arc travel times, and extra-capacity penalties. -/
theorem bddBelow_periodRecourseCost {P : HubCapacityProgram V K L Period Scenario}
    (X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ)
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t}
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h) :
    BddBelow (periodRecourseCost P t φ ω ''
      { r : PeriodRecourse V | IsPeriodProperFeasible P X t φ ω r }) :=
  ⟨0, by
    rintro _ ⟨r, hr, rfl⟩
    exact periodRecourseCost_nonneg_of_nonneg hFlowCost hTime hPen
      (isPeriodProperFeasible_iff.mp hr).2.2⟩

/-- Upper bound `optPeriodRecourseVal ≤ periodRecourseCost` for any feasible period recourse `r`. -/
theorem optPeriodRecourseVal_le {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {t : Fin (K + 1)} {φ : Period t} {ω : Scenario t} {r : PeriodRecourse V}
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h)
    (hr : IsPeriodProperFeasible P X t φ ω r) :
    optPeriodRecourseVal P X t φ ω ≤ periodRecourseCost P t φ ω r :=
  csInf_le (bddBelow_periodRecourseCost X hFlowCost hTime hPen) ⟨r, hr, rfl⟩

/-- Nonnegativity of `seasonScenarioTotalCost` on LP-feasible solutions under nonnegative costs. -/
theorem seasonScenarioTotalCost_nonneg [∀ t, Fintype (Period t)]
    {P : HubCapacityProgram V K L Period Scenario} {t : Fin (K + 1)} {ω : Scenario t}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ φ, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h)
    (hFeas : IsMSHCRPLPFeasible P X rec) : 0 ≤ seasonScenarioTotalCost P t ω (X, rec) := by
  rw [isMSHCRPLPFeasible_iff] at hFeas
  have hXNonneg := (isFirstStageLPFeasible_iff.mp hFeas.1).1
  rw [seasonScenarioTotalCost_def]
  exact add_nonneg (Finset.sum_nonneg fun h hh ↦ Finset.sum_nonneg fun l₁ _ ↦
      Finset.sum_nonneg fun l₂ _ ↦ mul_nonneg (hHubCost h hh l₁ l₂) (hXNonneg h hh l₁ l₂ t))
    (Finset.sum_nonneg fun φ _ ↦ periodRecourseCost_nonneg_of_nonneg hFlowCost (hTime φ) hPen
      (isPeriodProperFeasible_iff.mp (hFeas.2 t φ ω)).2.2)

section FinitePeriodScenario

variable [∀ t, Fintype (Period t)] [∀ t, Fintype (Scenario t)]

/-- Season-`t` Wait-and-See optimal value over `IsMSHCRPFeasible`, via
`Optimization.waitAndSeeVal`. -/
noncomputable def seasonWaitAndSeeVal (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) : ℝ :=
  Optimization.waitAndSeeVal
    { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
    (P.prob t) (seasonScenarioTotalCost P t)

lemma seasonWaitAndSeeVal_def (P : HubCapacityProgram V K L Period Scenario) (t : Fin (K + 1)) :
    seasonWaitAndSeeVal P t = Optimization.waitAndSeeVal
      { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
        RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
      (P.prob t) (seasonScenarioTotalCost P t) := rfl

@[simp, grind =] lemma seasonWaitAndSeeVal_apply (P : HubCapacityProgram V K L Period Scenario)
    (t : Fin (K + 1)) :
    seasonWaitAndSeeVal P t = Optimization.waitAndSeeVal
      { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
        RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
      (P.prob t) (seasonScenarioTotalCost P t) := rfl

/-- Season-summed perfect-information Wait-and-See value across all planning seasons. -/
noncomputable def multiSeasonWaitAndSeeVal (P : HubCapacityProgram V K L Period Scenario) : ℝ :=
  ∑ t : Fin (K + 1), seasonWaitAndSeeVal P t

lemma multiSeasonWaitAndSeeVal_def (P : HubCapacityProgram V K L Period Scenario) :
    multiSeasonWaitAndSeeVal P = ∑ t : Fin (K + 1), seasonWaitAndSeeVal P t := rfl

@[simp, grind =] lemma multiSeasonWaitAndSeeVal_apply
    (P : HubCapacityProgram V K L Period Scenario) :
    multiSeasonWaitAndSeeVal P = ∑ t : Fin (K + 1), seasonWaitAndSeeVal P t := rfl

/-- Season-summed EVPI (`∑ t, Optimization.evpi ...`) bridging MSHCRP to
`PaperLib.Optimization.StochasticProgramming.Basic`. -/
noncomputable def multiSeasonEVPI (P : HubCapacityProgram V K L Period Scenario) : ℝ :=
  ∑ t : Fin (K + 1), Optimization.evpi
    { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
    (P.prob t) (seasonScenarioTotalCost P t)

lemma multiSeasonEVPI_def (P : HubCapacityProgram V K L Period Scenario) :
    multiSeasonEVPI P = ∑ t : Fin (K + 1), Optimization.evpi
      { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
        RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
      (P.prob t) (seasonScenarioTotalCost P t) := rfl

@[simp, grind =] lemma multiSeasonEVPI_apply (P : HubCapacityProgram V K L Period Scenario) :
    multiSeasonEVPI P = ∑ t : Fin (K + 1), Optimization.evpi
      { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
        RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
      (P.prob t) (seasonScenarioTotalCost P t) := rfl

/-- Optimal dynamic two-stage MSHCRP objective value (`sInf` over `IsMSHCRPFeasible`). -/
noncomputable def dynamicOptVal (P : HubCapacityProgram V K L Period Scenario) : ℝ :=
  sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
    RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
    { pair | IsMSHCRPFeasible P pair.1 pair.2 })

lemma dynamicOptVal_def (P : HubCapacityProgram V K L Period Scenario) :
    dynamicOptVal P = sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
      { pair | IsMSHCRPFeasible P pair.1 pair.2 }) := rfl

@[simp, grind =] lemma dynamicOptVal_apply (P : HubCapacityProgram V K L Period Scenario) :
    dynamicOptVal P = sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
      { pair | IsMSHCRPFeasible P pair.1 pair.2 }) := rfl

/-- Optimal static two-stage MSHCRP objective value (`sInf` over `IsStaticMSHCRPFeasible`). -/
noncomputable def staticOptVal (P : HubCapacityProgram V K L Period Scenario) : ℝ :=
  sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
    RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
    { pair | IsStaticMSHCRPFeasible P pair.1 pair.2 })

lemma staticOptVal_def (P : HubCapacityProgram V K L Period Scenario) :
    staticOptVal P = sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
      { pair | IsStaticMSHCRPFeasible P pair.1 pair.2 }) := rfl

@[simp, grind =] lemma staticOptVal_apply (P : HubCapacityProgram V K L Period Scenario) :
    staticOptVal P = sInf ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
      { pair | IsStaticMSHCRPFeasible P pair.1 pair.2 }) := rfl

/-- Nonnegativity of `totalObjective` on `IsMSHCRPLPFeasible` under nonnegative probabilities and
unit costs. -/
theorem totalObjective_nonneg_of_lpFeasible {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (hProb : ∀ t ω, 0 ≤ P.prob t ω) (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ t φ ω, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h)
    (hFeas : IsMSHCRPLPFeasible P X rec) : 0 ≤ totalObjective P X rec := by
  rw [isMSHCRPLPFeasible_iff] at hFeas
  have hXNonneg := (isFirstStageLPFeasible_iff.mp hFeas.1).1
  rw [totalObjective_def, firstStageHubCost_def, expectedSecondStageCost_def]
  exact add_nonneg (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun h hh ↦
      Finset.sum_nonneg fun l₁ _ ↦ Finset.sum_nonneg fun l₂ _ ↦
        mul_nonneg (hHubCost h hh l₁ l₂) (hXNonneg h hh l₁ l₂ t))
    (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun ω _ ↦ Finset.sum_nonneg fun φ _ ↦
      mul_nonneg (hProb t ω) (periodRecourseCost_nonneg_of_nonneg hFlowCost (hTime t φ ω) hPen
        (isPeriodProperFeasible_iff.mp (hFeas.2 t φ ω)).2.2))

/-- Lower-boundedness of `totalObjective` over `IsMSHCRPFeasible` under nonnegative costs and
weights. -/
theorem bddBelow_totalObjective_mshcrpFeasible {P : HubCapacityProgram V K L Period Scenario}
    (hProb : ∀ t ω, 0 ≤ P.prob t ω) (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ t φ ω, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h) :
    BddBelow ((fun pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
      RecoursePlan V K Period Scenario ↦ totalObjective P pair.1 pair.2) ''
      { pair | IsMSHCRPFeasible P pair.1 pair.2 }) :=
  ⟨0, by rintro _ ⟨⟨X, rec⟩, hFeas, rfl⟩
         exact totalObjective_nonneg_of_lpFeasible hProb hHubCost hFlowCost hTime hPen
           hFeas.toLPFeasible⟩

/-- Nonnegativity of `multiSeasonEVPI` and perfect-information lower bound
`multiSeasonWaitAndSeeVal P ≤ dynamicOptVal P` under `P.HasSeasonProbWeights` and nonnegative
costs. -/
theorem multiSeasonEVPI_nonneg_and_waitAndSee_le_dynamicOptVal
    {P : HubCapacityProgram V K L Period Scenario}
    (hNe : ∃ X rec, IsMSHCRPFeasible P X rec) (hProb : P.HasSeasonProbWeights)
    (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ t φ ω, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h) :
    0 ≤ multiSeasonEVPI P ∧ multiSeasonWaitAndSeeVal P ≤ dynamicOptVal P := by
  rcases hNe with ⟨X₀, rec₀, hFeas₀⟩
  let S := { pair : (V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ) ×
    RecoursePlan V K Period Scenario | IsMSHCRPFeasible P pair.1 pair.2 }
  have hSNe : S.Nonempty := ⟨(X₀, rec₀), hFeas₀⟩
  have hBdd : ∀ t ω, BddBelow (seasonScenarioTotalCost P t ω '' S) := fun t ω ↦
    ⟨0, by rintro _ ⟨⟨X, rec⟩, hF, rfl⟩
           exact seasonScenarioTotalCost_nonneg hHubCost hFlowCost (fun φ ↦ hTime t φ ω) hPen
             hF.toLPFeasible⟩
  refine ⟨?_, ?_⟩
  · rw [multiSeasonEVPI_def]
    exact Finset.sum_nonneg fun t _ ↦ Optimization.evpi_nonneg hSNe (hProb t).nonneg (hBdd t)
  · rw [dynamicOptVal_def]; refine le_csInf (hSNe.image _) ?_
    rintro _ ⟨⟨X, rec⟩, hF, rfl⟩; dsimp only
    rw [totalObjective_eq_sum_season_recourseObjective hProb, multiSeasonWaitAndSeeVal_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_; rw [seasonWaitAndSeeVal_def]
    exact (Optimization.waitAndSeeVal_le_recourseOptVal hSNe (hProb t).nonneg (hBdd t)).trans
      (Optimization.recourseOptVal_le
        (Optimization.bddBelow_recourseObjective (hProb t).nonneg (hBdd t)) hF)

/-- For every feasible `(X, rec)`, `multiSeasonWaitAndSeeVal P ≤ totalObjective P X rec`. -/
theorem multiSeasonWaitAndSeeVal_le_totalObjective {P : HubCapacityProgram V K L Period Scenario}
    {X : V → Fin (L + 1) → Fin (L + 1) → Fin (K + 1) → ℝ}
    {rec : RecoursePlan V K Period Scenario}
    (hFeas : IsMSHCRPFeasible P X rec) (hProb : P.HasSeasonProbWeights)
    (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ t φ ω, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h) :
    multiSeasonWaitAndSeeVal P ≤ totalObjective P X rec :=
  (multiSeasonEVPI_nonneg_and_waitAndSee_le_dynamicOptVal ⟨X, rec, hFeas⟩ hProb
    hHubCost hFlowCost hTime hPen).2.trans (csInf_le
    (bddBelow_totalObjective_mshcrpFeasible hProb.prob_nonneg hHubCost hFlowCost hTime hPen)
    ⟨(X, rec), hFeas, rfl⟩)

/-- **Dynamic capacity planning dominates static capacity planning**: whenever at least one
static-feasible two-stage plan exists and costs/weights are nonnegative,
`dynamicOptVal P ≤ staticOptVal P`. -/
theorem dynamicOptVal_le_staticOptVal {P : HubCapacityProgram V K L Period Scenario}
    (hStaticNe : ∃ X rec, IsStaticMSHCRPFeasible P X rec)
    (hProb : ∀ t ω, 0 ≤ P.prob t ω) (hHubCost : ∀ h ∈ P.net.hubs, ∀ l₁ l₂, 0 ≤ P.hubCost h l₁ l₂)
    (hFlowCost : 0 ≤ P.flowUnitCost) (hTime : ∀ t φ ω, ∀ a ∈ P.net.arcs, 0 ≤ P.travelTime t φ ω a)
    (hPen : ∀ h ∈ P.net.hubs, 0 ≤ P.extraCapPenalty h) :
    dynamicOptVal P ≤ staticOptVal P := by
  rcases hStaticNe with ⟨X₀, rec₀, hS₀⟩
  rw [dynamicOptVal_def, staticOptVal_def]
  refine csInf_le_csInf (bddBelow_totalObjective_mshcrpFeasible hProb hHubCost hFlowCost hTime hPen)
    ⟨totalObjective P X₀ rec₀, ⟨(X₀, rec₀), hS₀, rfl⟩⟩ ?_
  rintro _ ⟨⟨X, rec⟩, hS, rfl⟩; exact ⟨(X, rec), hS.toMSHCRPFeasible, rfl⟩

end FinitePeriodScenario

end DecidableValueFunctions

end ValueFunctionsAndDynamicDominance

section StrictDynamicSavings

private def savingsNet : RelayNetwork (Fin 3) where
  origins := {0}
  destinations := {2}
  hubs := {1}
  odPairs := {(0, 2)}
  arcs := {(0, 1), (1, 2)}

private noncomputable def savingsProgram :
    HubCapacityProgram (Fin 3) 1 1 (fun _ ↦ Unit) (fun _ ↦ Unit) where
  net := savingsNet
  demand t _ _ o d := if t = 0 ∧ o = 0 ∧ d = 2 then 10 else 0
  travelTime _ _ _ _ := 1
  hubCost _ _ l₂ := if l₂ = 1 then 4 else 0
  flowUnitCost := 0
  extraCapPenalty _ := 10
  hubCap _ := ![0, 10]
  periodDays := 1
  prob _ _ := 1

private def savingsDynX : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun h l₁ l₂ t ↦
  if h = 1 then if t = 0 then (if l₁ = 0 ∧ l₂ = 1 then 1 else 0)
    else (if l₁ = 1 ∧ l₂ = 0 then 1 else 0)
  else 0

private def savingsDynRec : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit) where
  flow t _ _ o d a :=
    if t = 0 ∧ o = 0 ∧ d = 2 ∧ (a = (0, 1) ∨ a = (1, 2)) then 10 else 0
  extraCap _ _ _ _ := 0

private def savingsStatHighX : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun h l₁ l₂ t ↦
  if h = 1 then if t = 0 then (if l₁ = 0 ∧ l₂ = 1 then 1 else 0)
    else (if l₁ = 1 ∧ l₂ = 1 then 1 else 0)
  else 0

private lemma savingsNet_out0 : savingsNet.outArcs 0 = {(0, 1)} := by decide
private lemma savingsNet_in0 : savingsNet.inArcs 0 = ∅ := by decide
private lemma savingsNet_out1 : savingsNet.outArcs 1 = {(1, 2)} := by decide
private lemma savingsNet_in1 : savingsNet.inArcs 1 = {(0, 1)} := by decide
private lemma savingsNet_out2 : savingsNet.outArcs 2 = ∅ := by decide
private lemma savingsNet_in2 : savingsNet.inArcs 2 = {(1, 2)} := by decide

private lemma savings_firstStageFeasible {X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hBin : ∀ l₁ l₂ t, IsBinaryVal (X 1 l₁ l₂ t))
    (hInit : X 1 0 0 0 + X 1 0 1 0 = 1)
    (hS0 : X 1 0 0 0 + X 1 0 1 0 + (X 1 1 0 0 + X 1 1 1 0) = 1)
    (hS1 : X 1 0 0 1 + X 1 0 1 1 + (X 1 1 0 1 + X 1 1 1 1) = 1)
    (hT0 : X 1 0 0 0 + X 1 1 0 0 = X 1 0 0 1 + X 1 0 1 1)
    (hT1 : X 1 0 1 0 + X 1 1 1 0 = X 1 1 0 1 + X 1 1 1 1) :
    IsFirstStageFeasible savingsNet X := by
  rw [isFirstStageFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh l₁ l₂ t
    simp only [savingsNet, Finset.mem_singleton] at hh; subst hh; exact hBin l₁ l₂ t
  · rw [isInitialCapEmpty_iff]; intro h hh
    simp only [savingsNet, Finset.mem_singleton] at hh; subst hh
    rw [Fin.sum_univ_two]; exact hInit
  · rw [isSingleStrategyPerSeason_iff]; intro h hh t
    simp only [savingsNet, Finset.mem_singleton] at hh; subst hh
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases t <;> assumption
  · rw [isConsecutiveCapTransition_iff]; intro l h hh s
    simp only [savingsNet, Finset.mem_singleton] at hh; subst hh
    fin_cases s; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases l <;> assumption

private lemma savingsDynRec_periodProperFeasible
    {X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (h0 : 10 ≤ contractedHubCap savingsProgram X 1 0)
    (h1 : 0 ≤ contractedHubCap savingsProgram X 1 1)
    (t : Fin 2) (φ ω : Unit) :
    IsPeriodProperFeasible savingsProgram X t φ ω (savingsDynRec.atPeriod t φ ω) := by
  rw [isPeriodProperFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isProperFlowConserved_iff]; intro p hp v
    change p ∈ savingsNet.odPairs at hp
    rw [show savingsNet.odPairs = {(0, 2)} from rfl, Finset.mem_singleton] at hp; subst hp
    fin_cases t <;> fin_cases v <;>
      simp [netNodeFlow_apply, nodeSupply_apply, savingsProgram, savingsDynRec,
        savingsNet_out0, savingsNet_in0, savingsNet_out1, savingsNet_in1,
        savingsNet_out2, savingsNet_in2]
  · rw [isHubCapSatisfied_iff]; intro h hh
    simp only [savingsProgram, savingsNet, Finset.mem_singleton] at hh; subst hh
    change hubInflowVolume savingsNet (savingsDynRec.atPeriod t φ ω).flow 1 ≤
      savingsProgram.periodDays * (contractedHubCap savingsProgram X 1 t +
        (savingsDynRec.atPeriod t φ ω).extraCap 1)
    rw [hubInflowVolume_apply, show savingsNet.odPairs = {(0, 2)} from rfl, savingsNet_in1,
      Finset.sum_singleton, Finset.sum_singleton]
    have hD : savingsProgram.periodDays = 1 := rfl
    have hE : (savingsDynRec.atPeriod t φ ω).extraCap 1 = 0 := rfl
    rw [hD, hE, one_mul, add_zero]
    fin_cases t
    · exact le_trans (by norm_num [savingsDynRec]) h0
    · exact le_trans (by norm_num [savingsDynRec]) h1
  · rw [isPeriodRecourseNonneg_iff]
    refine ⟨fun p hp a _ ↦ ?_, fun _ _ ↦ by simp [savingsDynRec]⟩
    change 0 ≤ savingsDynRec.flow t φ ω p.1 p.2 a
    dsimp only [savingsDynRec]; split_ifs <;> norm_num

private lemma savingsDyn_isMSHCRPFeasible :
    IsMSHCRPFeasible savingsProgram savingsDynX savingsDynRec := by
  rw [isMSHCRPFeasible_iff]
  refine ⟨savings_firstStageFeasible (fun l₁ l₂ t ↦ by
      fin_cases l₁ <;> fin_cases l₂ <;> fin_cases t <;> simp [savingsDynX, isBinaryVal_iff])
      (by norm_num [savingsDynX]) (by norm_num [savingsDynX])
      (by norm_num [savingsDynX]) (by norm_num [savingsDynX]) (by norm_num [savingsDynX]),
    savingsDynRec_periodProperFeasible ?_ ?_⟩ <;>
    (rw [contractedHubCap_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two];
      norm_num [savingsProgram, savingsDynX])

private lemma savingsStatHigh_isStaticMSHCRPFeasible :
    IsStaticMSHCRPFeasible savingsProgram savingsStatHighX savingsDynRec := by
  rw [isStaticMSHCRPFeasible_iff, isStaticFirstStage_iff]
  refine ⟨⟨savings_firstStageFeasible (fun l₁ l₂ t ↦ by
      fin_cases l₁ <;> fin_cases l₂ <;> fin_cases t <;> simp [savingsStatHighX, isBinaryVal_iff])
      (by norm_num [savingsStatHighX]) (by norm_num [savingsStatHighX])
      (by norm_num [savingsStatHighX]) (by norm_num [savingsStatHighX])
      (by norm_num [savingsStatHighX]), ?_⟩,
    savingsDynRec_periodProperFeasible ?_ ?_⟩
  · intro h hh s l₁ l₂ hne
    simp only [savingsProgram, savingsNet, Finset.mem_singleton] at hh; subst hh
    fin_cases s; fin_cases l₁ <;> fin_cases l₂ <;>
      first | exact absurd rfl hne | simp [savingsStatHighX]
  all_goals
    rw [contractedHubCap_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [savingsProgram, savingsStatHighX]

private lemma savingsProgram_cap0_bound
    {X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    {rec : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit)}
    (hFirst : IsFirstStageFeasible savingsProgram.net X)
    (hPer0 : IsPeriodProperFeasible savingsProgram X 0 () () (rec.atPeriod 0 () ())) :
    X 1 1 0 0 = 0 ∧ X 1 1 1 0 = 0 ∧
      10 ≤ 10 * X 1 0 1 0 + (rec.atPeriod 0 () ()).extraCap 1 := by
  have hBin := (isFirstStageFeasible_iff.mp hFirst).1
  have hInit := isInitialCapEmpty_iff.mp (isFirstStageFeasible_iff.mp hFirst).2.1 1 (by decide)
  have hSingle0 := isSingleStrategyPerSeason_iff.mp (isFirstStageFeasible_iff.mp hFirst).2.2.1
    1 (by decide) 0
  have hNonneg : ∀ l₁ l₂ t, 0 ≤ X 1 l₁ l₂ t :=
    fun l₁ l₂ t ↦ (hBin 1 (by decide) l₁ l₂ t).nonneg
  rw [Fin.sum_univ_two] at hInit hSingle0
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hSingle0
  have hX10 : X 1 1 0 0 = 0 := by linarith [hNonneg 1 0 0, hNonneg 1 1 0]
  have hX11 : X 1 1 1 0 = 0 := by linarith [hNonneg 1 0 0, hNonneg 1 1 0]
  have hFlow := isProperFlowConserved_iff.mp (isPeriodProperFeasible_iff.mp hPer0).1
    (0, 2) (by decide) 0
  change netNodeFlow savingsNet ((rec.atPeriod 0 () ()).flow 0 2) 0 =
    nodeSupply (savingsProgram.demand 0 () () 0 2) 0 2 0 at hFlow
  rw [netNodeFlow_apply, savingsNet_out0, savingsNet_in0, Finset.sum_singleton, Finset.sum_empty,
    sub_zero, nodeSupply_apply] at hFlow
  have hDem0 : savingsProgram.demand 0 () () 0 2 = 10 := by simp [savingsProgram]
  rw [hDem0] at hFlow
  have hEq10 : (rec.atPeriod 0 () ()).flow 0 2 (0, 1) = 10 := by norm_num at hFlow; exact hFlow
  have hCap0 := isHubCapSatisfied_iff.mp (isPeriodProperFeasible_iff.mp hPer0).2.1 1 (by decide)
  change hubInflowVolume savingsNet (rec.atPeriod 0 () ()).flow 1 ≤
    savingsProgram.periodDays * (contractedHubCap savingsProgram X 1 0 +
      (rec.atPeriod 0 () ()).extraCap 1) at hCap0
  rw [hubInflowVolume_apply, show savingsNet.odPairs = {(0, 2)} from rfl, savingsNet_in1,
    Finset.sum_singleton, Finset.sum_singleton, hEq10, contractedHubCap_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hX11] at hCap0
  norm_num [savingsProgram] at hCap0
  exact ⟨hX10, hX11, hCap0⟩

private lemma savingsProgram_firstStageHubCost_expand (X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ) :
    firstStageHubCost savingsProgram X =
      4 * X 1 0 1 0 + 4 * X 1 1 1 0 + 4 * X 1 0 1 1 + 4 * X 1 1 1 1 := by
  simp only [firstStageHubCost_apply, savingsProgram, savingsNet, Finset.sum_singleton]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num; ring

private lemma savingsProgram_expectedSecondStageCost_expand
    (rec : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit)) :
    expectedSecondStageCost savingsProgram rec =
      10 * ((rec.atPeriod 0 () ()).extraCap 1 + (rec.atPeriod 1 () ()).extraCap 1) := by
  simp only [expectedSecondStageCost_apply, Fintype.sum_unique, periodRecourseCost_apply,
    periodTransportCost_apply, periodExtraCapCost_apply, savingsProgram, savingsNet,
    Finset.sum_singleton]
  rw [Fin.sum_univ_two]
  have hZero : ∀ (t : Fin 2), ∑ arc ∈ {(0, 1), (1, 2)},
      (0 : ℝ) * 1 * (rec.atPeriod t default default).flow 0 2 arc = 0 := fun t ↦ by
    simp [Finset.sum_eq_zero]
  rw [hZero 0, hZero 1]
  change 1 * (0 + 10 * (rec.atPeriod 0 () ()).extraCap 1) +
      1 * (0 + 10 * (rec.atPeriod 1 () ()).extraCap 1) =
    10 * ((rec.atPeriod 0 () ()).extraCap 1 + (rec.atPeriod 1 () ()).extraCap 1)
  ring

private lemma savingsProgram_dynamic_lower_bound
    {X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    {rec : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit)}
    (hFeas : IsMSHCRPFeasible savingsProgram X rec) :
    4 ≤ totalObjective savingsProgram X rec := by
  rw [isMSHCRPFeasible_iff] at hFeas
  obtain ⟨_, hX11, hCap0⟩ := savingsProgram_cap0_bound hFeas.1 (hFeas.2 0 () ())
  have hBin := (isFirstStageFeasible_iff.mp hFeas.1).1
  have hNonneg : ∀ l₁ l₂ t, 0 ≤ X 1 l₁ l₂ t := fun l₁ l₂ t ↦ (hBin 1 (by decide) l₁ l₂ t).nonneg
  have hExtra0 := (isPeriodRecourseNonneg_iff.mp
    (isPeriodProperFeasible_iff.mp (hFeas.2 0 () ())).2.2).2 1 (by decide)
  have hExtra1 := (isPeriodRecourseNonneg_iff.mp
    (isPeriodProperFeasible_iff.mp (hFeas.2 1 () ())).2.2).2 1 (by decide)
  rw [totalObjective_def, savingsProgram_firstStageHubCost_expand,
    savingsProgram_expectedSecondStageCost_expand, hX11]
  rcases hBin 1 (by decide) 0 1 0 with hX0 | hX1
  · rw [hX0] at hCap0 ⊢; linarith [hNonneg 0 1 1, hNonneg 1 1 1]
  · rw [hX1]; linarith [hNonneg 0 1 1, hNonneg 1 1 1]

private lemma savingsProgram_static_lower_bound
    {X : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    {rec : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit)}
    (hFeas : IsStaticMSHCRPFeasible savingsProgram X rec) :
    8 ≤ totalObjective savingsProgram X rec ∧
      (8 ≤ firstStageHubCost savingsProgram X ∨
        10 ≤ expectedTotalExtraCap savingsProgram rec) := by
  rw [isStaticMSHCRPFeasible_iff, isStaticFirstStage_iff] at hFeas
  rcases hFeas with ⟨⟨hFirst, hNoChange⟩, hPer⟩
  obtain ⟨_, hX11, hCap0⟩ := savingsProgram_cap0_bound hFirst (hPer 0 () ())
  have hBin := (isFirstStageFeasible_iff.mp hFirst).1
  have hTrans1 := isConsecutiveCapTransition_iff.mp (isFirstStageFeasible_iff.mp hFirst).2.2.2
    1 1 (by decide) 0
  have hNo10 : X 1 1 0 1 = 0 := hNoChange 1 (by decide) 0 1 0 (by decide)
  have hNo01 : X 1 0 1 1 = 0 := hNoChange 1 (by decide) 0 0 1 (by decide)
  have hEq11 : X 1 1 1 1 = X 1 0 1 0 := by
    rw [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl, Fin.sum_univ_two, Fin.sum_univ_two] at hTrans1
    linarith
  have hFirstEq : firstStageHubCost savingsProgram X = 8 * X 1 0 1 0 := by
    rw [savingsProgram_firstStageHubCost_expand, hX11, hNo01, hEq11]; ring
  have hExtra0 := (isPeriodRecourseNonneg_iff.mp
    (isPeriodProperFeasible_iff.mp (hPer 0 () ())).2.2).2 1 (by decide)
  have hExtra1 := (isPeriodRecourseNonneg_iff.mp
    (isPeriodProperFeasible_iff.mp (hPer 1 () ())).2.2).2 1 (by decide)
  have hExtraTotEq : expectedTotalExtraCap savingsProgram rec =
      (rec.atPeriod 0 () ()).extraCap 1 + (rec.atPeriod 1 () ()).extraCap 1 := by
    simp only [expectedTotalExtraCap_apply, Fintype.sum_unique, savingsProgram, savingsNet,
      Finset.sum_singleton]
    rw [Fin.sum_univ_two]
    change 1 * (rec.atPeriod 0 () ()).extraCap 1 + 1 * (rec.atPeriod 1 () ()).extraCap 1 = _
    ring
  rw [totalObjective_def, hFirstEq, savingsProgram_expectedSecondStageCost_expand, hExtraTotEq]
  rcases hBin 1 (by decide) 0 1 0 with hX0 | hX1
  · rw [hX0] at hCap0 ⊢; exact ⟨by linarith, Or.inr (by linarith)⟩
  · rw [hX1]; exact ⟨by linarith, Or.inl (by norm_num)⟩

/-- **Strict dynamic capacity-planning savings**: there exists a two-season (`K = 1`), three-node
(`Fin 3`), two-level (`L = 1`) `HubCapacityProgram` with valid probability weights and relay
compliance such that `dynamicOptVal P < staticOptVal P`, and an explicit dynamic-optimal plan
`(X_dyn, rec_dyn)` that strictly beats every static-feasible plan `(X_stat, rec_stat)` both in
total expected cost and in either first-stage hub cost or expected extra-capacity usage. -/
theorem exists_strict_dynamic_savings :
    ∃ (P : HubCapacityProgram (Fin 3) 1 1 (fun _ ↦ Unit) (fun _ ↦ Unit))
      (X_dyn : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (rec_dyn : RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit)),
      P.HasSeasonProbWeights ∧ P.net.HasEndpointRoles ∧
      P.net.IsRelayCompliant 5.5 (P.travelTime 0 () ()) ∧
      IsMSHCRPFeasible P X_dyn rec_dyn ∧
      (∃ X_stat rec_stat, IsStaticMSHCRPFeasible P X_stat rec_stat) ∧
      totalObjective P X_dyn rec_dyn = dynamicOptVal P ∧
      dynamicOptVal P < staticOptVal P ∧
      ∀ X_stat rec_stat, IsStaticMSHCRPFeasible P X_stat rec_stat →
        totalObjective P X_dyn rec_dyn < totalObjective P X_stat rec_stat ∧
        (firstStageHubCost P X_dyn < firstStageHubCost P X_stat ∨
          expectedTotalExtraCap P rec_dyn < expectedTotalExtraCap P rec_stat) := by
  have hDynHub : firstStageHubCost savingsProgram savingsDynX = 4 := by
    rw [savingsProgram_firstStageHubCost_expand]; norm_num [savingsDynX]
  have hDynExtra : expectedTotalExtraCap savingsProgram savingsDynRec = 0 := by
    simp [expectedTotalExtraCap_apply, savingsProgram, savingsNet, savingsDynRec]
  have hDynObj : totalObjective savingsProgram savingsDynX savingsDynRec = 4 := by
    rw [totalObjective_def, hDynHub, savingsProgram_expectedSecondStageCost_expand]
    norm_num [savingsDynRec]
  have hBddDyn : BddBelow ((fun pair : (Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ) ×
      RecoursePlan (Fin 3) 1 (fun _ ↦ Unit) (fun _ ↦ Unit) ↦
      totalObjective savingsProgram pair.1 pair.2) ''
      { pair | IsMSHCRPFeasible savingsProgram pair.1 pair.2 }) :=
    ⟨0, by rintro _ ⟨⟨X, rec⟩, hF, rfl⟩; linarith [savingsProgram_dynamic_lower_bound hF]⟩
  refine ⟨savingsProgram, savingsDynX, savingsDynRec, ?_, ?_, ?_,
    savingsDyn_isMSHCRPFeasible,
    ⟨savingsStatHighX, savingsDynRec, savingsStatHigh_isStaticMSHCRPFeasible⟩, ?_, ?_, ?_⟩
  · rw [HubCapacityProgram.hasSeasonProbWeights_iff]
    intro _; rw [Optimization.isProbWeights_iff]; simp [savingsProgram]
  · rw [RelayNetwork.hasEndpointRoles_iff]; decide
  · rw [RelayNetwork.isRelayCompliant_iff]; intro _ _; simp only [savingsProgram]; norm_num
  · rw [hDynObj, dynamicOptVal_def]
    refine le_antisymm ?_
      (csInf_le hBddDyn ⟨(savingsDynX, savingsDynRec), savingsDyn_isMSHCRPFeasible, hDynObj⟩)
    refine le_csInf ⟨4, ⟨(savingsDynX, savingsDynRec), savingsDyn_isMSHCRPFeasible, hDynObj⟩⟩ ?_
    rintro _ ⟨⟨X, rec⟩, hF, rfl⟩; exact savingsProgram_dynamic_lower_bound hF
  · have hDynLe : dynamicOptVal savingsProgram ≤ 4 := by
      rw [dynamicOptVal_def]
      exact csInf_le hBddDyn ⟨(savingsDynX, savingsDynRec), savingsDyn_isMSHCRPFeasible, hDynObj⟩
    have hStatGe : 8 ≤ staticOptVal savingsProgram := by
      rw [staticOptVal_def]
      refine le_csInf ⟨totalObjective savingsProgram savingsStatHighX savingsDynRec,
        ⟨(savingsStatHighX, savingsDynRec), savingsStatHigh_isStaticMSHCRPFeasible, rfl⟩⟩ ?_
      rintro _ ⟨⟨X, rec⟩, hS, rfl⟩; exact (savingsProgram_static_lower_bound hS).1
    linarith
  · intro X_stat rec_stat hStat
    rcases savingsProgram_static_lower_bound hStat with ⟨hTotGe, hHubGe | hExtraGe⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

end StrictDynamicSavings

end Papers.arxiv_2406_16010
