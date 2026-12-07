module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.ConstraintCurateOPT
public import Papers.arxiv_2409_19060.AdaptiveApproxComposition
public import Papers.arxiv_2409_19060.AdaptivePrivacyFilter
public import Papers.arxiv_2409_19060.Subsampling
public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal

public section

/-!
# Full Dynamic Constraint-Based CURATE Algorithm (`online_CURATE_algo`)

Formalizes the two-phase PC workflow (`main.tex:205–206`, Figure 1) and dynamic Algorithm 1
(`main.tex:285–311`) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`).
-/

section PCSkeletonAndOrientation

/-- One PC skeleton-pruning step (`main.tex:205–206, 304`, Figure 1): deletes every edge `e`
for which some test `(e, S) ∈ pcOrderTests G i` returned `false`. -/
def pcSkeletonUpdateStep {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (i : ℕ) (testKeep : Sym2 (Fin d) × Finset (Fin d) → Bool) : SimpleGraph (Fin d) :=
  G.deleteEdges {e : Sym2 (Fin d) | ∃ S : Finset (Fin d),
    (e, S) ∈ pcOrderTests G i ∧ testKeep (e, S) = false}

lemma pcSkeletonUpdateStep_def {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (i : ℕ) (testKeep : Sym2 (Fin d) × Finset (Fin d) → Bool) :
    pcSkeletonUpdateStep G i testKeep = G.deleteEdges {e : Sym2 (Fin d) | ∃ S : Finset (Fin d),
      (e, S) ∈ pcOrderTests G i ∧ testKeep (e, S) = false} := by rfl

theorem pcSkeletonUpdateStep_le {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (i : ℕ) (testKeep : Sym2 (Fin d) × Finset (Fin d) → Bool) :
    pcSkeletonUpdateStep G i testKeep ≤ G := by
  rw [pcSkeletonUpdateStep_def]; exact SimpleGraph.deleteEdges_le _

theorem card_edgeFinset_pcSkeletonUpdateStep_le {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (i : ℕ) (testKeep : Sym2 (Fin d) × Finset (Fin d) → Bool)
    [DecidableRel (pcSkeletonUpdateStep G i testKeep).Adj] :
    (pcSkeletonUpdateStep G i testKeep).edgeFinset.card ≤ G.edgeFinset.card :=
  Finset.card_le_card (SimpleGraph.edgeFinset_mono (pcSkeletonUpdateStep_le G i testKeep))

/-- Multi-order PC skeleton chain (`main.tex:205–206, 291–308`) starting from `G₀ = ⊤`. -/
noncomputable def pcSkeletonChain {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool) :
    ℕ → SimpleGraph (Fin d)
  | 0 => ⊤
  | i + 1 =>
    let G := pcSkeletonChain stepKeep i; let _ := Classical.decRel G.Adj
    pcSkeletonUpdateStep G i (stepKeep i G)

@[simp] theorem pcSkeletonChain_zero {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool) :
    pcSkeletonChain stepKeep 0 = ⊤ := by rfl

theorem pcSkeletonChain_succ {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool) (i : ℕ) :
    pcSkeletonChain stepKeep (i + 1) =
      let G := pcSkeletonChain stepKeep i; let _ := Classical.decRel G.Adj
      pcSkeletonUpdateStep G i (stepKeep i G) := by rfl

theorem pcSkeletonChain_succ_le {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool) (i : ℕ) :
    pcSkeletonChain stepKeep (i + 1) ≤ pcSkeletonChain stepKeep i := by
  let G := pcSkeletonChain stepKeep i; let _ := Classical.decRel G.Adj
  exact pcSkeletonUpdateStep_le G i (stepKeep i G)

theorem pcSkeletonChain_antitone {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool) :
    Antitone (pcSkeletonChain stepKeep) :=
  antitone_nat_of_succ_le (pcSkeletonChain_succ_le stepKeep)

theorem card_edgeFinset_pcSkeletonChain_zero {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool)
    [DecidableRel (pcSkeletonChain stepKeep 0).Adj] :
    (pcSkeletonChain stepKeep 0).edgeFinset.card = Nat.choose d 2 := by
  have heq : (pcSkeletonChain stepKeep 0).edgeFinset = (⊤ : SimpleGraph (Fin d)).edgeFinset := by
    ext e; simp [pcSkeletonChain_zero]
  rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem card_edgeFinset_pcSkeletonChain_antitone {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool)
    {i j : ℕ} (hij : i ≤ j) [DecidableRel (pcSkeletonChain stepKeep i).Adj]
    [DecidableRel (pcSkeletonChain stepKeep j).Adj] :
    (pcSkeletonChain stepKeep j).edgeFinset.card ≤ (pcSkeletonChain stepKeep i).edgeFinset.card :=
  Finset.card_le_card (SimpleGraph.edgeFinset_mono (pcSkeletonChain_antitone stepKeep hij))

theorem card_edgeFinset_pcSkeletonChain_le {d : ℕ}
    (stepKeep : (i : ℕ) → SimpleGraph (Fin d) → Sym2 (Fin d) × Finset (Fin d) → Bool)
    (i : ℕ) [DecidableRel (pcSkeletonChain stepKeep i).Adj] :
    (pcSkeletonChain stepKeep i).edgeFinset.card ≤ Nat.choose d 2 := by
  calc (pcSkeletonChain stepKeep i).edgeFinset.card
      ≤ (⊤ : SimpleGraph (Fin d)).edgeFinset.card :=
          Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
    _ = Nat.choose d 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Collider orientation predicate (`main.tex:206`, Figure 1): `u → v` is oriented by an
unshielded triple `u - v - w` with `v ∉ sep s(u, w)`. -/
def IsPCVStructureWing {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) (u v : Fin d) : Prop :=
  ∃ w : Fin d, G.Adj w v ∧ u ≠ w ∧ ¬ G.Adj u w ∧
    ∃ S : Finset (Fin d), sep s(u, w) = some S ∧ v ∉ S

lemma isPCVStructureWing_iff {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) (u v : Fin d) :
    IsPCVStructureWing G sep u v ↔
      ∃ w : Fin d, G.Adj w v ∧ u ≠ w ∧ ¬ G.Adj u w ∧
        ∃ S : Finset (Fin d), sep s(u, w) = some S ∧ v ∉ S := by rfl

/-- Deterministic PC orientation phase (`main.tex:206`, Figure 1): orients unshielded triples
`a - c - b` with `c ∉ sep s(a, b)` into `a → c ← b` and leaves other edges bidirected. -/
def pcOrientSkeleton {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) : Digraph (Fin d) where
  Adj u v := G.Adj u v ∧ (IsPCVStructureWing G sep u v ∨ ¬ IsPCVStructureWing G sep v u)

lemma pcOrientSkeleton_adj {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) (u v : Fin d) :
    (pcOrientSkeleton G sep).Adj u v ↔
      G.Adj u v ∧ (IsPCVStructureWing G sep u v ∨ ¬ IsPCVStructureWing G sep v u) := by rfl

theorem pcOrientSkeleton_le_toDigraph {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) :
    pcOrientSkeleton G sep ≤ G.toDigraph :=
      fun _ _ huv ↦ (SimpleGraph.toDigraph_adj G _ _).mpr huv.1

theorem pcOrientSkeleton_vStructure_adj {d : ℕ} (G : SimpleGraph (Fin d))
    (sep : Sym2 (Fin d) → Option (Finset (Fin d))) {a b c : Fin d} {S : Finset (Fin d)}
    (hac : G.Adj a c) (hbc : G.Adj b c) (hab : a ≠ b) (hnot : ¬ G.Adj a b)
    (hsep : sep s(a, b) = some S) (hcS : c ∉ S) :
    (pcOrientSkeleton G sep).Adj a c ∧ (pcOrientSkeleton G sep).Adj b c := by
  refine ⟨⟨hac, Or.inl ⟨b, hbc, hab, hnot, S, hsep, hcS⟩⟩,
    ⟨hbc, Or.inl ⟨a, hac, hab.symm, fun hba ↦ hnot hba.symm, S, ?_, hcS⟩⟩⟩
  rwa [Sym2.eq_swap]

/-- **DP Preservation of the PC Orientation Phase (`main.tex:206–207`)**. -/
theorem pcOrientation_isApproxDP (d : ℕ) {Z Skel : Type*} {n : ℕ}
    [MeasurableSpace Skel] [MeasurableSpace (Digraph (Fin d))]
    {M_skel : (Fin n → Z) → Measure Skel} {εTot δTot : ℝ}
    (hSkel : IsApproxDPMechanism M_skel εTot δTot)
    (orient : Skel → Digraph (Fin d)) (horient : Measurable orient) :
    IsApproxDPMechanism (fun D ↦ (M_skel D).map orient) εTot δTot :=
  hSkel.postProcess horient

/-- Specialization of `pcOrientation_isApproxDP` to `pcOrientSkeleton`. -/
theorem pcOrientSkeleton_isApproxDP (d : ℕ) {Z : Type*} {n : ℕ}
    [MeasurableSpace (SimpleGraph (Fin d) × (Sym2 (Fin d) → Option (Finset (Fin d))))]
    [MeasurableSingletonClass
      (SimpleGraph (Fin d) × (Sym2 (Fin d) → Option (Finset (Fin d))))]
    [MeasurableSpace (Digraph (Fin d))]
    {M_skel : (Fin n → Z) →
      Measure (SimpleGraph (Fin d) × (Sym2 (Fin d) → Option (Finset (Fin d))))}
    {εTot δTot : ℝ} (hSkel : IsApproxDPMechanism M_skel εTot δTot) :
    IsApproxDPMechanism (fun D ↦ (M_skel D).map (fun p ↦ pcOrientSkeleton p.1 p.2)) εTot δTot :=
  pcOrientation_isApproxDP d hSkel (fun p ↦ pcOrientSkeleton p.1 p.2) (measurable_of_finite _)

end PCSkeletonAndOrientation

section OPTMinimizerViaEdgeCount

/-- **Existence of an `OPT` Minimizer via Surviving Edge Count** (Equation `(3)`,
`main.tex:256–264`): derives `0 < edgeAwareTestBound (e i) d i` from `0 < e i ∧ i ≤ d - 2`. -/
theorem exists_curateOpt_minimizer_of_edgeCount
    {i d : ℕ} {e : ℕ → ℕ} {c₁ c₂ : ℕ → ℝ} {T β₁ β₂ Δ₁ εTot δ' : ℝ}
    (hd : 2 ≤ d) (hi : i ≤ d - 2) (hei : 0 < e i)
    (hεTot : 0 ≤ εTot) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hΔ : 0 < Δ₁)
    (hc : ∀ j ∈ Finset.Icc i (d - 2), c₁ j ∈ Set.Icc 0 1 ∧ c₂ j ∈ Set.Icc 0 1) :
    ∃ εStar : ℕ → ℝ,
      IsFeasibleCurateBudget i d (fun j ↦ (edgeAwareTestBound (e j) d j : ℝ)) εTot δ' εStar ∧
        (∀ ε, IsFeasibleCurateBudget i d (fun j ↦ (edgeAwareTestBound (e j) d j : ℝ)) εTot δ' ε →
          curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ εStar ≤
            curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ ε) ∧
        curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ εStar ∈ Set.Icc 0 2 :=
  exists_curateOpt_minimizer hd hi hεTot hδ'0 hδ'1 hT hβ₁ hβ₂ hΔ hc
    (fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_pos.mpr (edgeAwareTestBound_pos hei hi))

end OPTMinimizerViaEdgeCount

section DynamicAlgorithm1

/-- Per-order output space for dynamic Algorithm 1: execution flag (`true` = executed,
`false` = halted early) paired with up to `agnosticTestBound d j` test outcomes. -/
abbrev OnlineCurateOrderOut (W : Type*) (d j : ℕ) := Bool × (Fin (agnosticTestBound d j) → W)

/-- Pads a `t`-tuple of test outcomes into `Bool × (Fin M → W)` with execution flag `true`. -/
def padOrderOutcomes {W : Type*} {t : ℕ} (M : ℕ) (w₀ : W) (v : Fin t → W) :
    Bool × (Fin M → W) := (true, fun idx ↦ if h : idx.1 < t then v ⟨idx.1, h⟩ else w₀)

lemma padOrderOutcomes_def {W : Type*} {t : ℕ} (M : ℕ) (w₀ : W) (v : Fin t → W) :
    padOrderOutcomes M w₀ v =
      (true, fun idx ↦ if h : idx.1 < t then v ⟨idx.1, h⟩ else w₀) := by rfl

lemma measurable_padOrderOutcomes {W : Type*} [MeasurableSpace W] (t M : ℕ) (w₀ : W) :
    Measurable (padOrderOutcomes (t := t) M w₀) := by
  refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun idx ↦ ?_)
  by_cases h : idx.1 < t
  · simpa [padOrderOutcomes, h] using measurable_pi_apply (⟨idx.1, h⟩ : Fin t)
  · simp [h]

/-- Prefix restriction of a multi-order trajectory `OrderHistory Y m` to `j ≤ m`. -/
def curatePrefixHistory {Y : ℕ → Type*} {m : ℕ} (hist : OrderHistory Y m)
    {j : ℕ} (hj : j ≤ m) : OrderHistory Y j :=
  fun r : Fin j ↦ hist ⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩

lemma curatePrefixHistory_def {Y : ℕ → Type*} {m : ℕ} (hist : OrderHistory Y m)
    {j : ℕ} (hj : j ≤ m) :
    curatePrefixHistory hist hj =
      fun r : Fin j ↦ hist ⟨r.1, Nat.lt_of_lt_of_le r.2 hj⟩ := by rfl

section FilterDefs

variable {W : Type*} {d : ℕ} (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
  (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ) (δ δ' εTot δTot : ℝ)

/-- Recursive latching privacy-filter state `(stepEps, stepDelta, canRun)` at order `j`
(`main.tex:305–309`). Once any earlier order halts (`false`), all subsequent orders remain
halted (`false`). -/
noncomputable def onlineCurateBudgetState :
    (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ × ℝ × Bool
  | j, prevO =>
    let prevCanRun := ∀ r : Fin j,
      (onlineCurateBudgetState r.1 (curatePrefixHistory prevO (Nat.le_of_lt r.2))).2.2 = true
    let usedEps := ∑ r : Fin j,
      (onlineCurateBudgetState r.1 (curatePrefixHistory prevO (Nat.le_of_lt r.2))).1
    let usedDelta := ∑ r : Fin j,
      (onlineCurateBudgetState r.1 (curatePrefixHistory prevO (Nat.le_of_lt r.2))).2.1
    let sEps := orderCurateEps (tNat j prevO : ℝ) (εSched j prevO) δ'
    let sDelta := orderCurateDelta (tNat j prevO : ℝ) δ δ'
    @ite _ (prevCanRun ∧ usedEps + sEps ≤ εTot ∧ usedDelta + sDelta < δTot)
      (Classical.propDecidable _) (sEps, sDelta, true) (0, 0, false)
termination_by j => j
decreasing_by all_goals simp_wf

/-- Executed `ε` cost at order `j` (`0` if halted early). -/
noncomputable def onlineCurateStepEps (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    ℝ := (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).1

lemma onlineCurateStepEps_def (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    onlineCurateStepEps tNat εSched δ δ' εTot δTot j prevO =
      (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).1 := by rfl

/-- Executed `δ` cost at order `j` (`0` if halted early). -/
noncomputable def onlineCurateStepDelta (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j)
    :
    ℝ := (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).2.1

lemma onlineCurateStepDelta_def (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    onlineCurateStepDelta tNat εSched δ δ' εTot δTot j prevO =
      (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).2.1 := by rfl

/-- Early-stopping flag at order `j` (`true` = execute order `j`, `false` = halt). -/
noncomputable def onlineCurateCanRun (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    Bool := (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).2.2

lemma onlineCurateCanRun_def (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    onlineCurateCanRun tNat εSched δ δ' εTot δTot j prevO =
      (onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO).2.2 := by rfl

/-- Per-order kernel of dynamic Algorithm 1 (`online_CURATE_algo`, `main.tex:293–309`). -/
noncomputable def onlineCurateOrderStep {Z : Type*} [MeasurableSpace W] {n : ℕ}
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (w₀ : W) (j : ℕ) (D : Fin n → Z) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    Measure (OnlineCurateOrderOut W d j) :=
  let _ := Classical.propDecidable
  if onlineCurateCanRun tNat εSched δ δ' εTot δTot j prevO = true ∧
      tNat j prevO ≤ agnosticTestBound d j then
    (composeAdaptiveK (tNat j prevO) (fun r D' prevT ↦ K j r D' prevO prevT) D).map
      (padOrderOutcomes (agnosticTestBound d j) w₀)
  else Measure.dirac (false, fun _ ↦ w₀)

lemma onlineCurateOrderStep_def {Z : Type*} [MeasurableSpace W] {n : ℕ}
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (w₀ : W) (j : ℕ) (D : Fin n → Z) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO =
      @ite _ (onlineCurateCanRun tNat εSched δ δ' εTot δTot j prevO = true ∧
          tNat j prevO ≤ agnosticTestBound d j) (Classical.propDecidable _)
        ((composeAdaptiveK (tNat j prevO) (fun r D' prevT ↦ K j r D' prevO prevT) D).map
          (padOrderOutcomes (agnosticTestBound d j) w₀))
        (Measure.dirac (false, fun _ ↦ w₀)) := by rfl

/-- Full dynamic Algorithm 1 (`online_CURATE_algo`, `main.tex:285–311`) across orders `0..d-2`. -/
noncomputable def onlineCurateMechanism {Z : Type*} [MeasurableSpace W] {n : ℕ}
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (w₀ : W) (D : Fin n → Z) : Measure (OrderHistory (OnlineCurateOrderOut W d) (d - 1)) :=
  composeAdaptiveOrders (OnlineCurateOrderOut W d) (d - 1)
    (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀) D

lemma onlineCurateMechanism_def {Z : Type*} [MeasurableSpace W] {n : ℕ}
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (w₀ : W) (D : Fin n → Z) :
    onlineCurateMechanism tNat εSched δ δ' εTot δTot K w₀ D =
      composeAdaptiveOrders (OnlineCurateOrderOut W d) (d - 1)
        (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀) D := by rfl

lemma onlineCurateBudgetState_unfold (j : ℕ)
    (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    onlineCurateBudgetState tNat εSched δ δ' εTot δTot j prevO =
      let prevCanRun := ∀ r : Fin j, onlineCurateCanRun tNat εSched δ δ' εTot δTot r.1
        (curatePrefixHistory prevO (Nat.le_of_lt r.2)) = true
      let usedEps := ∑ r : Fin j, onlineCurateStepEps tNat εSched δ δ' εTot δTot r.1
        (curatePrefixHistory prevO (Nat.le_of_lt r.2))
      let usedDelta := ∑ r : Fin j, onlineCurateStepDelta tNat εSched δ δ' εTot δTot r.1
        (curatePrefixHistory prevO (Nat.le_of_lt r.2))
      let sEps := orderCurateEps (tNat j prevO : ℝ) (εSched j prevO) δ'
      let sDelta := orderCurateDelta (tNat j prevO : ℝ) δ δ'
      @ite _ (prevCanRun ∧ usedEps + sEps ≤ εTot ∧ usedDelta + sDelta < δTot)
        (Classical.propDecidable _) (sEps, sDelta, true) (0, 0, false) := by
  conv_lhs => rw [onlineCurateBudgetState]
  rfl

theorem onlineCurateCanRun_of_le {j k : ℕ} (hjk : j ≤ k)
    (hist : OrderHistory (OnlineCurateOrderOut W d) k)
    (hrun : onlineCurateCanRun tNat εSched δ δ' εTot δTot k hist = true) :
    onlineCurateCanRun tNat εSched δ δ' εTot δTot j (curatePrefixHistory hist hjk) = true := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
  · have hpref : curatePrefixHistory hist hjk = hist := by
      funext r
      rw [curatePrefixHistory_def]
    rwa [hpref]
  · rw [onlineCurateCanRun_def, onlineCurateBudgetState_unfold] at hrun
    dsimp only at hrun
    split_ifs at hrun with hcond
    exact hcond.1 ⟨j, hlt⟩

theorem onlineCurateCanRun_eq_false_of_le {j k : ℕ} (hjk : j ≤ k)
    (hist : OrderHistory (OnlineCurateOrderOut W d) k)
    (hhalt : onlineCurateCanRun tNat εSched δ δ' εTot δTot j
      (curatePrefixHistory hist hjk) = false) :
    onlineCurateCanRun tNat εSched δ δ' εTot δTot k hist = false := by
  by_contra hne
  have htrue : onlineCurateCanRun tNat εSched δ δ' εTot δTot k hist = true :=
    Bool.eq_true_of_not_eq_false hne
  have hpref := onlineCurateCanRun_of_le tNat εSched δ δ' εTot δTot hjk hist htrue
  rw [hpref] at hhalt
  exact Bool.noConfusion hhalt

private lemma onlineCurateBudgetState_nonneg (hδ : 0 ≤ δ) (hδ'0 : 0 < δ')
    (j : ℕ) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    0 ≤ onlineCurateStepEps tNat εSched δ δ' εTot δTot j prevO ∧
      0 ≤ onlineCurateStepDelta tNat εSched δ δ' εTot δTot j prevO := by
  rw [onlineCurateStepEps, onlineCurateStepDelta, onlineCurateBudgetState_unfold]
  dsimp only; split_ifs
  · exact ⟨orderCurateEps_nonneg (Nat.cast_nonneg _),
      orderCurateDelta_nonneg (Nat.cast_nonneg _) hδ hδ'0.le⟩
  · exact ⟨le_rfl, le_rfl⟩

private lemma onlineCurateBudgetState_sum_le (hεTot : 0 ≤ εTot) (hδTot : 0 ≤ δTot) :
    ∀ (k : ℕ) (hist : OrderHistory (OnlineCurateOrderOut W d) k),
      (∑ j : Fin k, onlineCurateStepEps tNat εSched δ δ' εTot δTot j.1
        (curatePrefixHistory hist (Nat.le_of_lt j.2))) ≤ εTot ∧
      (∑ j : Fin k, onlineCurateStepDelta tNat εSched δ δ' εTot δTot j.1
        (curatePrefixHistory hist (Nat.le_of_lt j.2))) ≤ δTot
  | 0, _ => by simp [hεTot, hδTot]
  | k + 1, hist => by
    let prev := curatePrefixHistory hist (Nat.le_succ k)
    have ih := onlineCurateBudgetState_sum_le hεTot hδTot k prev
    have hE := Fin.sum_univ_castSucc (fun j : Fin (k + 1) ↦ onlineCurateStepEps tNat εSched δ δ'
      εTot δTot j.1 (curatePrefixHistory hist (Nat.le_of_lt j.2)))
    have hD := Fin.sum_univ_castSucc (fun j : Fin (k + 1) ↦ onlineCurateStepDelta tNat εSched δ δ'
      εTot δTot j.1 (curatePrefixHistory hist (Nat.le_of_lt j.2)))
    change _ = (∑ j : Fin k, onlineCurateStepEps tNat εSched δ δ' εTot δTot j.1
      (curatePrefixHistory prev (Nat.le_of_lt j.2))) +
      onlineCurateStepEps tNat εSched δ δ' εTot δTot k prev at hE
    change _ = (∑ j : Fin k, onlineCurateStepDelta tNat εSched δ δ' εTot δTot j.1
      (curatePrefixHistory prev (Nat.le_of_lt j.2))) +
      onlineCurateStepDelta tNat εSched δ δ' εTot δTot k prev at hD
    rw [hE, hD, onlineCurateStepEps, onlineCurateStepDelta, onlineCurateBudgetState_unfold]
    dsimp only; split_ifs with hcond
    · exact ⟨hcond.2.1, hcond.2.2.le⟩
    · simpa using ih

end FilterDefs

private lemma measurable_onlineCurateBudgetState {W : Type*} [MeasurableSpace W] {d m : ℕ}
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ) (δ δ' εTot δTot : ℝ)
    (htMeas : ∀ j < m, Measurable (tNat j)) (hεMeas : ∀ j < m, Measurable (εSched j)) :
    ∀ j < m, Measurable (onlineCurateStepEps tNat εSched δ δ' εTot δTot j) ∧
      Measurable (onlineCurateStepDelta tNat εSched δ δ' εTot δTot j) ∧
      Measurable (onlineCurateCanRun tNat εSched δ δ' εTot δTot j) := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hpref : ∀ r : Fin j, Measurable (fun prevO : OrderHistory (OnlineCurateOrderOut W d) j ↦
        curatePrefixHistory prevO (Nat.le_of_lt r.2)) := fun r ↦
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, Nat.lt_trans i.2 r.2⟩ : Fin j)
    have hcanPrev : MeasurableSet {prevO : OrderHistory (OnlineCurateOrderOut W d) j |
        ∀ r : Fin j, onlineCurateCanRun tNat εSched δ δ' εTot δTot r.1
          (curatePrefixHistory prevO (Nat.le_of_lt r.2)) = true} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun r ↦
        ((ih r.1 r.2 (Nat.lt_trans r.2 hj)).2.2.comp (hpref r))
          (MeasurableSpace.measurableSet_top : MeasurableSet ({true} : Set Bool))
    have husedEps := Finset.measurable_sum (Finset.univ : Finset (Fin j)) fun r _ ↦
      (ih r.1 r.2 (Nat.lt_trans r.2 hj)).1.comp (hpref r)
    have husedDelta := Finset.measurable_sum (Finset.univ : Finset (Fin j)) fun r _ ↦
      (ih r.1 r.2 (Nat.lt_trans r.2 hj)).2.1.comp (hpref r)
    have ht_real : Measurable (fun prevO ↦ (tNat j prevO : ℝ)) :=
      measurable_from_top.comp (htMeas j hj)
    have hcont : Continuous (fun p : ℝ × ℝ ↦ orderCurateEps p.1 p.2 δ') := by
      rw [show (fun p : ℝ × ℝ ↦ orderCurateEps p.1 p.2 δ') = fun p ↦
          p.1 * p.2 ^ 2 + Real.sqrt (2 * Real.log (1 / δ') * p.1 * p.2 ^ 2) by
        ext p; rw [orderCurateEps_def]]
      exact (continuous_fst.mul (continuous_snd.pow 2)).add
        (((continuous_const.mul continuous_fst).mul (continuous_snd.pow 2)).sqrt)
    have hsEps := hcont.measurable.comp (ht_real.prodMk (hεMeas j hj))
    have hsDelta : Measurable (fun prevO ↦ orderCurateDelta (tNat j prevO : ℝ) δ δ') := by
      rw [show (fun prevO ↦ orderCurateDelta (tNat j prevO : ℝ) δ δ') = fun prevO ↦
          δ' + (tNat j prevO : ℝ) * δ by ext prevO; rw [orderCurateDelta_def]]
      exact measurable_const.add (ht_real.mul measurable_const)
    let cond : OrderHistory (OnlineCurateOrderOut W d) j → Prop := fun prevO ↦
      (∀ r : Fin j, onlineCurateCanRun tNat εSched δ δ' εTot δTot r.1
          (curatePrefixHistory prevO (Nat.le_of_lt r.2)) = true) ∧
      (∑ r : Fin j, onlineCurateStepEps tNat εSched δ δ' εTot δTot r.1
          (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
        orderCurateEps (tNat j prevO : ℝ) (εSched j prevO) δ' ≤ εTot ∧
      (∑ r : Fin j, onlineCurateStepDelta tNat εSched δ δ' εTot δTot r.1
          (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
        orderCurateDelta (tNat j prevO : ℝ) δ δ' < δTot
    have hcond : MeasurableSet {prevO | cond prevO} :=
      hcanPrev.inter ((measurableSet_le (husedEps.add hsEps) measurable_const).inter
        (measurableSet_lt (husedDelta.add hsDelta) measurable_const))
    classical
    refine ⟨?_, ?_, ?_⟩
    · rw [show onlineCurateStepEps tNat εSched δ δ' εTot δTot j = fun prevO ↦
          if cond prevO then orderCurateEps (tNat j prevO : ℝ) (εSched j prevO) δ' else 0 from
        funext fun prevO ↦ by
          rw [onlineCurateStepEps, onlineCurateBudgetState_unfold]; dsimp only
          split_ifs <;> rfl]
      exact Measurable.ite hcond hsEps measurable_const
    · rw [show onlineCurateStepDelta tNat εSched δ δ' εTot δTot j = fun prevO ↦
          if cond prevO then orderCurateDelta (tNat j prevO : ℝ) δ δ' else 0 from
        funext fun prevO ↦ by
          rw [onlineCurateStepDelta, onlineCurateBudgetState_unfold]; dsimp only
          split_ifs <;> rfl]
      exact Measurable.ite hcond hsDelta measurable_const
    · rw [show onlineCurateCanRun tNat εSched δ δ' εTot δTot j = fun prevO ↦
          if cond prevO then true else false from
        funext fun prevO ↦ by
          rw [onlineCurateCanRun, onlineCurateBudgetState_unfold]; dsimp only
          split_ifs <;> rfl]
      exact Measurable.ite hcond measurable_const measurable_const

private lemma measurable_onlineCurateOrderStep {Z W : Type*} [MeasurableSpace W] {n d : ℕ}
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ)
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (δ δ' εTot δTot : ℝ) (w₀ : W) {j : ℕ}
    (hCan : Measurable (onlineCurateCanRun tNat εSched δ δ' εTot δTot j)) (ht : Measurable (tNat j))
    (hKm : ∀ r < agnosticTestBound d j, ∀ D,
      Measurable (Function.uncurry (fun prevO prevT ↦ K j r D prevO prevT)))
    (hProb : ∀ r < agnosticTestBound d j, ∀ D prevO prevT,
      IsProbabilityMeasure (K j r D prevO prevT)) (D : Fin n → Z) :
    Measurable (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let M := agnosticTestBound d j; let can := onlineCurateCanRun tNat εSched δ δ' εTot δTot j
  let runSet : Set (OrderHistory (OnlineCurateOrderOut W d) j) :=
    {prevO | can prevO = true ∧ tNat j prevO ≤ M}
  have hrunSet : MeasurableSet runSet :=
    (hCan (MeasurableSpace.measurableSet_top : MeasurableSet ({true} : Set Bool))).inter
      (measurableSet_le ht measurable_const)
  rw [show (fun prevO ↦ onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO E) =
      fun prevO ↦ (∑ k ∈ Finset.range (M + 1),
        {prevO | can prevO = true ∧ tNat j prevO = k}.indicator (fun prevO ↦ if k ≤ M then
          ((composeAdaptiveK k (fun r D' prevT ↦ K j r D' prevO prevT) D).map
            (padOrderOutcomes M w₀)) E else 0) prevO) +
        runSetᶜ.indicator (fun _ ↦ Measure.dirac (false, fun _ ↦ w₀) E) prevO by
    ext prevO; by_cases hrun : prevO ∈ runSet
    · have hstep : onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO E =
          ((composeAdaptiveK (tNat j prevO) (fun r D' prevT ↦ K j r D' prevO prevT) D).map
            (padOrderOutcomes M w₀)) E := by
        dsimp only [onlineCurateOrderStep]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨hrun.1, hrun.2⟩)
      rw [hstep, Set.indicator_of_notMem (not_not.mpr hrun), add_zero,
        Finset.sum_eq_single (tNat j prevO)]
      · simp [hrun.1, hrun.2]
      · intro k _ hne; simp [show ¬ (can prevO = true ∧ tNat j prevO = k) from fun h ↦ hne h.2.symm]
      · intro hm; exfalso; exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hrun.2))
    · have hz : (∑ k ∈ Finset.range (M + 1),
          {prevO | can prevO = true ∧ tNat j prevO = k}.indicator (fun prevO ↦ if k ≤ M then
            ((composeAdaptiveK k (fun r D' prevT ↦ K j r D' prevO prevT) D).map
              (padOrderOutcomes M w₀)) E else 0) prevO) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [show ¬ (can prevO = true ∧ tNat j prevO = k) from
          fun h1 ↦ hrun ⟨h1.1, h1.2 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩]
      have hstep : onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO E =
          Measure.dirac (false, fun _ ↦ w₀) E := by
        dsimp only [onlineCurateOrderStep]; split_ifs with h
        · exact False.elim (hrun ⟨h.1, h.2⟩)
        · rfl
      rw [hstep, Set.indicator_of_mem hrun, hz, zero_add]]
  refine Measurable.add (Finset.measurable_sum _ fun k hk ↦ ?_)
    (measurable_const.indicator hrunSet.compl)
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Measurable.indicator ?_ ((hCan (MeasurableSpace.measurableSet_top :
    MeasurableSet ({true} : Set Bool))).inter (ht (MeasurableSpace.measurableSet_top :
    MeasurableSet ({k} : Set ℕ))))
  simp only [hk_le, ↓reduceIte]
  exact (Measure.measurable_coe hE).comp ((Measure.measurable_map _
    (measurable_padOrderOutcomes k M w₀)).comp (measurable_composeAdaptiveK_param k
      (fun prevO r D' prevT ↦ K j r D' prevO prevT) D (fun r hr ↦ hKm r (lt_of_lt_of_le hr hk_le) D)
      (fun r hr prevO prevT ↦ hProb r (lt_of_lt_of_le hr hk_le) D prevO prevT)))

private lemma isProbabilityMeasure_onlineCurateOrderStep {Z W : Type*} [MeasurableSpace W]
    {n d : ℕ} (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ)
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    (δ δ' εTot δTot : ℝ) (w₀ : W) {j : ℕ}
    (hKm : ∀ r < agnosticTestBound d j, ∀ D,
      Measurable (Function.uncurry (fun prevO prevT ↦ K j r D prevO prevT)))
    (hProb : ∀ r < agnosticTestBound d j, ∀ D prevO prevT,
      IsProbabilityMeasure (K j r D prevO prevT))
    (D : Fin n → Z) (prevO : OrderHistory (OnlineCurateOrderOut W d) j) :
    IsProbabilityMeasure (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO) := by
  rw [onlineCurateOrderStep]; split_ifs with h
  · have _ := isProbabilityMeasure_composeAdaptiveK (tNat j prevO)
      (fun r D' prevT ↦ K j r D' prevO prevT)
      (fun r hr D' ↦ (hKm r (lt_of_lt_of_le hr h.2) D').comp measurable_prodMk_left)
      (fun r hr D' prevT ↦ hProb r (lt_of_lt_of_le hr h.2) D' prevO prevT) D
    refine ⟨?_⟩
    rw [Measure.map_apply (measurable_padOrderOutcomes (tNat j prevO) (agnosticTestBound d j) w₀)
      MeasurableSet.univ]
    simp
  · infer_instance

/-- **Cumulative Differential Privacy of Full Dynamic Algorithm 1 (`online_CURATE_algo`,
`main.tex:285–311`)**. -/
theorem onlineCurate_cumulative_privacy {Z W : Type*} [MeasurableSpace W] {n d : ℕ}
    (G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → SimpleGraph (Fin d))
    [∀ j prevO, DecidableRel (G j prevO).Adj]
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ)
    (K : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    {δ δ' εTot δTot : ℝ} (w₀ : W) (hδ : 0 ≤ δ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hεTot : 0 ≤ εTot) (hδTot : 0 ≤ δTot)
    (htNat : ∀ j < d - 1, ∀ prevO, tNat j prevO ≤ (pcOrderTests (G j prevO) j).card)
    (htMeas : ∀ j < d - 1, Measurable (tNat j)) (hεMeas : ∀ j < d - 1, Measurable (εSched j))
    (hεNonneg : ∀ j < d - 1, ∀ prevO, 0 ≤ εSched j prevO)
    (hKm : ∀ j < d - 1, ∀ r < agnosticTestBound d j, ∀ D,
      Measurable (Function.uncurry (fun prevO prevT ↦ K j r D prevO prevT)))
    (hProb : ∀ j < d - 1, ∀ r < agnosticTestBound d j, ∀ D prevO prevT,
      IsProbabilityMeasure (K j r D prevO prevT))
    (hDP : ∀ j < d - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      IsApproxDPMechanism (fun D ↦ K j r D prevO prevT) (εSched j prevO) δ) :
    IsApproxDPMechanism (onlineCurateMechanism tNat εSched δ δ' εTot δTot K w₀) εTot δTot := by
  have htBound : ∀ j < d - 1, ∀ prevO, tNat j prevO ≤ agnosticTestBound d j := fun j hj prevO ↦
    (htNat j hj prevO).trans (card_pcOrderTests_le_agnostic (G j prevO) j)
  have hStepDP : ∀ j < d - 1, ∀ prevO,
      IsApproxDPMechanism (fun D ↦ onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO)
        (onlineCurateStepEps tNat εSched δ δ' εTot δTot j prevO)
        (onlineCurateStepDelta tNat εSched δ δ' εTot δTot j prevO) := by
    intro j hj prevO; rw [onlineCurateStepEps, onlineCurateStepDelta,
      onlineCurateBudgetState_unfold]
    dsimp only; split_ifs with hcond
    · have hcan : onlineCurateCanRun tNat εSched δ δ' εTot δTot j prevO = true := by
        rw [onlineCurateCanRun, onlineCurateBudgetState_unfold]; simp [hcond]
      have hle := htBound j hj prevO
      rw [show (fun D ↦ onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO) =
          fun D ↦ (composeAdaptiveK (tNat j prevO) (fun r D' prevT ↦ K j r D' prevO prevT) D).map
            (padOrderOutcomes (agnosticTestBound d j) w₀) by
        funext D; dsimp only [onlineCurateOrderStep]; split_ifs with h
        · rfl
        · exact False.elim (h ⟨hcan, hle⟩)]
      exact (adaptive_approxDP_advanced_composition (tNat j prevO)
        (fun r D' prevT ↦ K j r D' prevO prevT)
        (fun r hr D' ↦ (hKm j hj r (lt_of_lt_of_le hr hle) D').comp measurable_prodMk_left)
        (fun r hr D' prevT ↦ hProb j hj r (lt_of_lt_of_le hr hle) D' prevO prevT)
        (fun r hr prevT ↦ hDP j hj prevO r hr prevT) (hεNonneg j hj prevO) hδ hδ'0 hδ'1).postProcess
        (measurable_padOrderOutcomes (tNat j prevO) (agnosticTestBound d j) w₀)
    · have hcan : onlineCurateCanRun tNat εSched δ δ' εTot δTot j prevO = false := by
        rw [onlineCurateCanRun, onlineCurateBudgetState_unfold]; simp [hcond]
      rw [show (fun D ↦ onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀ j D prevO) =
          fun _ ↦ Measure.dirac (false, fun _ ↦ w₀) by
        funext D; dsimp only [onlineCurateOrderStep]; split_ifs with h
        · simp [hcan] at h
        · rfl, isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
      intro D D' _; exact isApproxIndistinguishable_zero_zero_refl _
  exact adaptive_privacy_filter_basic_composition (OnlineCurateOrderOut W d)
    (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀)
    (fun j hj D ↦ measurable_onlineCurateOrderStep tNat εSched K δ δ' εTot δTot w₀
      (measurable_onlineCurateBudgetState tNat εSched δ δ' εTot δTot htMeas hεMeas j hj).2.2
      (htMeas j hj) (hKm j hj) (hProb j hj) D)
    (fun j hj D prevO ↦ isProbabilityMeasure_onlineCurateOrderStep tNat εSched K δ δ' εTot δTot w₀
      (hKm j hj) (hProb j hj) D prevO) hStepDP
    (fun j _ prevO ↦ (onlineCurateBudgetState_nonneg tNat εSched δ δ' εTot δTot hδ hδ'0 j prevO).1)
    (fun j _ prevO ↦ (onlineCurateBudgetState_nonneg tNat εSched δ δ' εTot δTot hδ hδ'0 j prevO).2)
    hεTot hδTot
    (fun hist ↦ (onlineCurateBudgetState_sum_le tNat εSched δ δ' εTot δTot hεTot hδTot (d -
      1) hist).1)
    (fun hist ↦ (onlineCurateBudgetState_sum_le tNat εSched δ δ' εTot δTot hεTot hδTot (d -
      1) hist).2)

/-- Dynamic randomized Laplace three-region DP-CI test kernel for Algorithm 1 (`W = Bool`). -/
noncomputable def dpCIOnlineCurateTestK {Z : Type*} {n d : ℕ}
    (f : (j r : ℕ) → (Fin n → Z) → OrderHistory (OnlineCurateOrderOut Bool d) j → (Fin r → Bool) →
      ℝ)
    (T β₁ β₂ Δ₁ : ℝ) (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    (j r : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (OnlineCurateOrderOut Bool d) j) (prevT : Fin r → Bool) : Measure Bool :=
  if 0 < εSched j prevO then dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (εSched j prevO)
  else Measure.dirac true

lemma dpCIOnlineCurateTestK_def {Z : Type*} {n d : ℕ}
    (f : (j r : ℕ) → (Fin n → Z) → OrderHistory (OnlineCurateOrderOut Bool d) j → (Fin r → Bool) →
      ℝ)
    (T β₁ β₂ Δ₁ : ℝ) (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    (j r : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (OnlineCurateOrderOut Bool d) j) (prevT : Fin r → Bool) :
    dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT =
      if 0 < εSched j prevO then dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (εSched j prevO)
      else Measure.dirac true := by rfl

section DPCITestHelpers

variable {Z : Type*} {n d : ℕ}
  (f : (j r : ℕ) → (Fin n → Z) → OrderHistory (OnlineCurateOrderOut Bool d) j → (Fin r → Bool) → ℝ)
  (T β₁ β₂ : ℝ)

private lemma dpCIOnlineCurateTestK_prob {Δ₁ : ℝ} (hΔ : 0 < Δ₁)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    (j r : ℕ) (D : Fin n → Z) (prevO : OrderHistory (OnlineCurateOrderOut Bool d) j)
    (prevT : Fin r → Bool) :
    IsProbabilityMeasure (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT) := by
  rw [dpCIOnlineCurateTestK_def]; split_ifs with hpos
  · exact isProbabilityMeasure_dpCITestMeasure hΔ hpos
  · infer_instance

private lemma dpCIOnlineCurateTestK_dp {Δ₁ δ : ℝ} (hΔ : 0 < Δ₁) (hδ : 0 ≤ δ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    {j r : ℕ} {prevO : OrderHistory (OnlineCurateOrderOut Bool d) j} {prevT : Fin r → Bool}
    (hε : 0 ≤ εSched j prevO) (hsens : HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) Δ₁) :
    IsApproxDPMechanism
      (fun D ↦ dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT)
      (εSched j prevO) δ := by
  have heq : (fun D ↦ dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT) =
      if 0 < εSched j prevO then
        fun D ↦ dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (εSched j prevO)
      else fun _ ↦ Measure.dirac true := by
    split_ifs with hpos <;> funext D <;> simp [dpCIOnlineCurateTestK_def, hpos]
  rw [heq]; split_ifs with hpos
  · have hpure := dpCITestMeasure_isPureDP (T := T) (β₁ := β₁) (β₂ := β₂) hΔ hpos hsens
    rw [isPureDPMechanism_iff] at hpure; rw [isApproxDPMechanism_iff]; exact hpure.mono le_rfl hδ
  · rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]; intro D D' _
    exact (isApproxIndistinguishable_zero_zero_refl (Measure.dirac true)).mono hε hδ

end DPCITestHelpers

/-- **Cumulative Differential Privacy of Dynamic Algorithm 1 with Laplace DP-CI Tests**. -/
theorem onlineCurate_dpCITest_cumulative_privacy {Z : Type*} {n d : ℕ}
    (G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → SimpleGraph (Fin d))
    [∀ j prevO, DecidableRel (G j prevO).Adj]
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℕ)
    (f : (j r : ℕ) → (Fin n → Z) → OrderHistory (OnlineCurateOrderOut Bool d) j → (Fin r → Bool) →
      ℝ)
    {T β₁ β₂ Δ₁ : ℝ} (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    {δ δ' εTot δTot : ℝ} (hΔ : 0 < Δ₁) (hδ : 0 ≤ δ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hεTot : 0 ≤ εTot) (hδTot : 0 ≤ δTot)
    (htNat : ∀ j < d - 1, ∀ prevO, tNat j prevO ≤ (pcOrderTests (G j prevO) j).card)
    (hεNonneg : ∀ j < d - 1, ∀ prevO, 0 ≤ εSched j prevO)
    (hfSens : ∀ j < d - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) Δ₁) :
    IsApproxDPMechanism (onlineCurateMechanism tNat εSched δ δ' εTot δTot
      (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) true) εTot δTot :=
  onlineCurate_cumulative_privacy G tNat εSched (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched)
    true hδ hδ'0 hδ'1 hεTot hδTot htNat (fun _ _ ↦ measurable_of_finite _)
    (fun _ _ ↦ measurable_of_finite _) hεNonneg (fun _ _ _ _ _ ↦ measurable_of_finite _)
    (fun _ _ _ _ D prevO prevT ↦ dpCIOnlineCurateTestK_prob f T β₁ β₂ hΔ εSched _ _ D
      prevO prevT)
    (fun j hj prevO r hr prevT ↦ dpCIOnlineCurateTestK_dp f T β₁ β₂ hΔ hδ εSched
      (hεNonneg j hj prevO) (hfSens j hj prevO r hr prevT))

/-- **Subsampled Dynamic Algorithm 1 Privacy (`main.tex:284, 289–311`)**. -/
theorem subsampled_onlineCurate_isApproxDP {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n m d : ℕ} [NeZero n] (hm : m ≤ n)
    (G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → SimpleGraph (Fin d))
    [∀ j prevO, DecidableRel (G j prevO).Adj]
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℕ)
    (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut W d) j → ℝ)
    (K : (j r : ℕ) → (Fin m → Z) →
      OrderHistory (OnlineCurateOrderOut W d) j → (Fin r → W) → Measure W)
    {δ δ' εTot δTot : ℝ} (w₀ : W) (hδ : 0 ≤ δ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hεTot : 0 ≤ εTot) (hδTot : 0 ≤ δTot)
    (htNat : ∀ j < d - 1, ∀ prevO, tNat j prevO ≤ (pcOrderTests (G j prevO) j).card)
    (htMeas : ∀ j < d - 1, Measurable (tNat j)) (hεMeas : ∀ j < d - 1, Measurable (εSched j))
    (hεNonneg : ∀ j < d - 1, ∀ prevO, 0 ≤ εSched j prevO)
    (hKm : ∀ j < d - 1, ∀ r < agnosticTestBound d j, ∀ D,
      Measurable (Function.uncurry (fun prevO prevT ↦ K j r D prevO prevT)))
    (hProb : ∀ j < d - 1, ∀ r < agnosticTestBound d j, ∀ D prevO prevT,
      IsProbabilityMeasure (K j r D prevO prevT))
    (hDP : ∀ j < d - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      IsApproxDPMechanism (fun D ↦ K j r D prevO prevT) (εSched j prevO) δ)
    (hMeasD : Measurable (onlineCurateMechanism (n := m) tNat εSched δ δ' εTot δTot K w₀)) :
    IsApproxDPMechanism (subsampledMechanism (n := n) m
        (onlineCurateMechanism (n := m) tNat εSched δ δ' εTot δTot K w₀))
      (Real.log (1 + ((m : ℝ) / (n : ℝ)) * (Real.exp εTot - 1))) (((m : ℝ) / (n : ℝ)) * δTot) :=
  subsampledMechanism_isApproxDP hm hMeasD
    (fun D ↦ isProbabilityMeasure_composeAdaptiveOrders (OnlineCurateOrderOut W d) (d - 1)
      (onlineCurateOrderStep tNat εSched δ δ' εTot δTot K w₀)
      (fun j hj D' ↦ measurable_onlineCurateOrderStep tNat εSched K δ δ' εTot δTot w₀
        (measurable_onlineCurateBudgetState tNat εSched δ δ' εTot δTot htMeas hεMeas j hj).2.2
        (htMeas j hj) (hKm j hj) (hProb j hj) D')
      (fun j hj D' prevO ↦ isProbabilityMeasure_onlineCurateOrderStep tNat εSched K δ δ' εTot δTot
        w₀ (hKm j hj) (hProb j hj) D' prevO) D)
    hεTot hδTot (onlineCurate_cumulative_privacy G tNat εSched K w₀ hδ hδ'0 hδ'1 hεTot hδTot
      htNat htMeas hεMeas hεNonneg hKm hProb hDP)

private lemma measurable_dpCITestMeasure_stat (T β₁ β₂ : ℝ) {Δ₁ ε : ℝ} (hΔ : 0 < Δ₁) (hε : 0 < ε) :
    Measurable (fun w : ℝ ↦ dpCITestMeasure w T β₁ β₂ Δ₁ ε) := by
  have _ := isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) 0
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  let κ : Kernel ℝ ℝ := Kernel.const ℝ (laplaceMeasure 0 (Δ₁ / ε))
  let g : ℝ × ℝ → Measure Bool := fun p ↦
    if p.1 + p.2 < T * (1 - β₁) then Measure.dirac true
    else if T * (1 + β₂) < p.1 + p.2 then Measure.dirac false
    else (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_const
        (measurable_fst.add measurable_snd)) measurable_const measurable_const)
  rw [show (fun w : ℝ ↦ dpCITestMeasure w T β₁ β₂ Δ₁ ε E) = fun w ↦ ∫⁻ z, g (w, z) E ∂(κ w) by
    ext w; rw [dpCITestMeasure_def]
    exact Measure.bind_apply hE (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  exact Measurable.lintegral_kernel_prod_right (κ := κ) ((Measure.measurable_coe hE).comp hg)

private lemma measurable_composeAdaptiveOrders_finite {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    [∀ j, Finite (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    (k : ℕ) (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (hMm : ∀ j < k, ∀ prevO, Measurable (fun D ↦ M j D prevO))
    (hProb : ∀ j < k, ∀ D prevO, IsProbabilityMeasure (M j D prevO)) :
    Measurable (fun D ↦ composeAdaptiveOrders Y k M D) := by
  induction k with
  | zero =>
    rw [show (fun D : Fin n → Z ↦ composeAdaptiveOrders Y 0 M D) = fun _ ↦
        Measure.dirac (fun r : Fin 0 ↦ Fin.elim0 r) by ext D E _; rw [composeAdaptiveOrders_zero]]
    exact measurable_const
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hMm j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj))
    let _ : Fintype (OrderHistory Y k) := Fintype.ofFinite _
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    rw [show (fun D : Fin n → Z ↦ composeAdaptiveOrders Y (k + 1) M D E) =
        fun D ↦ ∑ prevO : OrderHistory Y k, composeAdaptiveOrders Y k M D {prevO} *
          ((M k D prevO).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prevO)) E by
      ext D; rw [composeAdaptiveOrders_succ]
      have hm := measurable_map_finSnoc (measurable_of_finite _) (hProb k (Nat.lt_succ_self k) D)
      rw [Measure.bind_apply hE hm.aemeasurable, lintegral_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    refine Finset.measurable_sum Finset.univ fun prevO _ ↦ Measurable.mul
      ((Measure.measurable_coe (measurableSet_singleton prevO)).comp ih') ?_
    have hsnoc : Measurable (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prevO) := by
      refine measurable_pi_iff.mpr fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r
      · simp only [Fin.snoc_last]; exact measurable_id
      · simp only [Fin.snoc_castSucc]; exact measurable_const
    rw [show (fun D : Fin n → Z ↦ ((M k D prevO).map
          (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prevO)) E) =
        fun D ↦ M k D prevO ((Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prevO) ⁻¹' E) by
      ext D; exact Measure.map_apply hsnoc hE]
    exact (Measure.measurable_coe (hsnoc hE)).comp (hMm k (Nat.lt_succ_self k) prevO)

/-- **Subsampled Dynamic Algorithm 1 with Laplace DP-CI Tests (`main.tex:284, 289–311`)**. -/
theorem subsampled_onlineCurate_dpCITest_isApproxDP {Z : Type*} [MeasurableSpace Z]
    {n m d : ℕ} [NeZero n] (hm : m ≤ n)
    (G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → SimpleGraph (Fin d))
    [∀ j prevO, DecidableRel (G j prevO).Adj]
    (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℕ)
    (f : (j r : ℕ) → (Fin m → Z) → OrderHistory (OnlineCurateOrderOut Bool d) j → (Fin r → Bool) →
      ℝ)
    {T β₁ β₂ Δ₁ : ℝ} (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool d) j → ℝ)
    {δ δ' εTot δTot : ℝ} (hΔ : 0 < Δ₁) (hδ : 0 ≤ δ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hεTot : 0 ≤ εTot) (hδTot : 0 ≤ δTot)
    (htNat : ∀ j < d - 1, ∀ prevO, tNat j prevO ≤ (pcOrderTests (G j prevO) j).card)
    (hεNonneg : ∀ j < d - 1, ∀ prevO, 0 ≤ εSched j prevO)
    (hfMeas : ∀ j < d - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      Measurable (fun D ↦ f j r D prevO prevT))
    (hfSens : ∀ j < d - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) Δ₁) :
    IsApproxDPMechanism (subsampledMechanism (n := n) m (onlineCurateMechanism (n := m) tNat εSched
        δ δ' εTot δTot (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) true))
      (Real.log (1 + ((m : ℝ) / (n : ℝ)) * (Real.exp εTot - 1))) (((m : ℝ) / (n : ℝ)) * δTot) := by
  have hProbK : ∀ j < d - 1, ∀ r < agnosticTestBound d j, ∀ D prevO prevT,
      IsProbabilityMeasure (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT) :=
    fun _ _ _ _ D prevO prevT ↦
      dpCIOnlineCurateTestK_prob f T β₁ β₂ hΔ εSched _ _ D prevO prevT
  have hMeasD : Measurable (onlineCurateMechanism (n := m) tNat εSched δ δ' εTot δTot
      (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) true) := by
    refine measurable_composeAdaptiveOrders_finite (OnlineCurateOrderOut Bool d) (d - 1)
      (onlineCurateOrderStep tNat εSched δ δ' εTot δTot
        (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) true) ?_
      (fun j hj D prevO ↦ isProbabilityMeasure_onlineCurateOrderStep tNat εSched
        (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) δ δ' εTot δTot true
        (fun _ _ _ ↦ measurable_of_finite _) (hProbK j hj) D prevO)
    intro j hj prevO; dsimp only [onlineCurateOrderStep]; split_ifs with hcond
    · refine (Measure.measurable_map _
          (measurable_padOrderOutcomes (tNat j prevO) (agnosticTestBound d j) true)).comp ?_
      refine measurable_composeAdaptiveOrders_finite (fun _ ↦ Bool) (tNat j prevO)
        (fun r D' prevT ↦ dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D' prevO prevT)
        ?_ (fun r hr D' prevT ↦ hProbK j hj r (lt_of_lt_of_le hr hcond.2) D' prevO prevT)
      intro r hr prevT
      rw [show (fun D : Fin m → Z ↦
          dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched j r D prevO prevT) =
          if 0 < εSched j prevO then
            fun D ↦ dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (εSched j prevO)
          else fun _ ↦ Measure.dirac true by
        split_ifs with hpos <;> funext D <;> simp [dpCIOnlineCurateTestK_def, hpos]]
      split_ifs with hpos
      · exact (measurable_dpCITestMeasure_stat T β₁ β₂ hΔ hpos).comp (hfMeas j hj prevO r hr prevT)
      · exact measurable_const
    · exact measurable_const
  exact subsampled_onlineCurate_isApproxDP hm G tNat εSched
    (dpCIOnlineCurateTestK f T β₁ β₂ Δ₁ εSched) true hδ hδ'0 hδ'1 hεTot hδTot htNat
    (fun _ _ ↦ measurable_of_finite _) (fun _ _ ↦ measurable_of_finite _) hεNonneg
    (fun _ _ _ _ _ ↦ measurable_of_finite _) hProbK
    (fun j hj prevO r hr prevT ↦ dpCIOnlineCurateTestK_dp f T β₁ β₂ hΔ hδ εSched
      (hεNonneg j hj prevO) (hfSens j hj prevO r hr prevT)) hMeasD

/-- **Joint-Hypothesis Non-Vacuity Witness for Dynamic Algorithm 1 and Subsampling**
(`d = 3`, `m = 2 ≤ n = 4`, `Z = ℝ`, `Δ₁ = 1`, `δ = 1 / 100`, `δ' = 1 / 4`, `εTot = 1`,
`δTot = 3 / 4 < 1`, `tNat 0 = 3`, `tNat 1 = 1`, `onlineCurateCanRun = true`, non-constant `f`). -/
theorem exists_onlineCurate_nonvacuous_witness :
    ∃ (G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → SimpleGraph (Fin 3))
      (hDec : ∀ j prevO, DecidableRel (G j prevO).Adj)
      (tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → ℕ)
      (f : (j r : ℕ) → (Fin 2 → ℝ) →
        OrderHistory (OnlineCurateOrderOut Bool 3) j → (Fin r → Bool) → ℝ)
      (εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → ℝ),
      (∀ prevO, G 0 prevO = ⊤) ∧
      (∀ j < 3 - 1, ∀ prevO,
        0 < tNat j prevO ∧ @tNat j prevO ≤ (@pcOrderTests 3 (G j prevO) (hDec j prevO) j).card) ∧
      (∀ j < 3 - 1, ∀ prevO, 0 < εSched j prevO) ∧
      (∀ j < 3 - 1, ∀ prevO,
        onlineCurateCanRun tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) j prevO = true) ∧
      (∀ j < 3 - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
        Measurable (fun D ↦ f j r D prevO prevT)) ∧
      (∀ j < 3 - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
        HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) 1) ∧
      (∃ D D', f 0 0 D (fun r : Fin 0 ↦ Fin.elim0 r) Fin.elim0 ≠
        f 0 0 D' (fun r : Fin 0 ↦ Fin.elim0 r) Fin.elim0) ∧
      IsApproxDPMechanism (onlineCurateMechanism (Z := ℝ) (n := 2) (d := 3) tNat εSched
        (1 / 100) (1 / 4) 1 (3 / 4)
        (dpCIOnlineCurateTestK f (1 / 2) (1 / 10) (1 / 10) 1 εSched) true) 1 (3 / 4) ∧
      IsApproxDPMechanism (subsampledMechanism (Z := ℝ) (n := 4) 2 (onlineCurateMechanism (n := 2)
          (d := 3) tNat εSched (1 / 100) (1 / 4) 1 (3 / 4)
          (dpCIOnlineCurateTestK f (1 / 2) (1 / 10) (1 / 10) 1 εSched) true))
        (Real.log (1 + ((2 : ℝ) / (4 : ℝ)) * (Real.exp 1 - 1)))
        (((2 : ℝ) / (4 : ℝ)) * (3 / 4)) := by
  let G : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → SimpleGraph (Fin 3) :=
    fun _ _ ↦ ⊤
  let hDec : ∀ j prevO, DecidableRel (G j prevO).Adj := fun _ _ ↦ inferInstance
  let tNat : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → ℕ :=
    fun j _ ↦ if j = 0 then 3 else 1
  let clip1 : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let f : (j r : ℕ) → (Fin 2 → ℝ) →
      OrderHistory (OnlineCurateOrderOut Bool 3) j → (Fin r → Bool) → ℝ :=
    fun _ _ D _ _ ↦ (clip1 (D 0) + clip1 (D 1)) / 2
  let εSched : (j : ℕ) → OrderHistory (OnlineCurateOrderOut Bool 3) j → ℝ := fun _ _ ↦ 1 / 10
  have hclip : ∀ x : ℝ, clip1 x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have htBound : ∀ j < 3 - 1, ∀ prevO,
      0 < tNat j prevO ∧ @tNat j prevO ≤ (@pcOrderTests 3 (G j prevO) (hDec j prevO) j).card := by
    intro j hj prevO
    have hcard : (@pcOrderTests 3 (G j prevO) (hDec j prevO) j).card =
        Nat.choose 3 2 * Nat.choose (3 - 2) j := by
      dsimp only [G]
      rw [pcOrderTests_top_eq_orderCondTests, card_orderCondTests_eq, edgeAwareTestBound_def,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    interval_cases j
    · exact ⟨by norm_num [tNat], by norm_num [tNat, hcard]⟩
    · exact ⟨by norm_num [tNat], by norm_num [tNat, hcard]⟩
  have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show (1 / (1 / 4 : ℝ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith
  have hsEps0 : orderCurateEps 3 (1 / 10) (1 / 4) ≤ 43 / 100 := by
    rw [orderCurateEps_def]
    have hsq : Real.sqrt (2 * Real.log (1 / (1 / 4 : ℝ)) * 3 * (1 / 10 : ℝ) ^ 2) ≤ 4 / 10 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    linarith
  have hsEps1 : orderCurateEps 1 (1 / 10) (1 / 4) ≤ 21 / 100 := by
    rw [orderCurateEps_def]
    have hsq : Real.sqrt (2 * Real.log (1 / (1 / 4 : ℝ)) * 1 * (1 / 10 : ℝ) ^ 2) ≤ 2 / 10 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    linarith
  have hsDelta0 : orderCurateDelta 3 (1 / 100) (1 / 4) = 28 / 100 := by
    rw [orderCurateDelta_def]; norm_num
  have hsDelta1 : orderCurateDelta 1 (1 / 100) (1 / 4) = 26 / 100 := by
    rw [orderCurateDelta_def]; norm_num
  have hcan0 : ∀ prevO,
      onlineCurateCanRun tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) 0 prevO = true := by
    intro prevO
    rw [onlineCurateCanRun_def, onlineCurateBudgetState_unfold]
    dsimp only
    have hcond : (∀ r : Fin 0, onlineCurateCanRun tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
          (curatePrefixHistory prevO (Nat.le_of_lt r.2)) = true) ∧
        (∑ r : Fin 0, onlineCurateStepEps tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
            (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
          orderCurateEps (tNat 0 prevO : ℝ) (εSched 0 prevO) (1 / 4) ≤ 1 ∧
        (∑ r : Fin 0, onlineCurateStepDelta tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
            (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
          orderCurateDelta (tNat 0 prevO : ℝ) (1 / 100) (1 / 4) < 3 / 4 := by
      refine ⟨fun r ↦ Fin.elim0 r, ?_, ?_⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, tNat, ↓reduceIte, εSched]
        norm_num at *; linarith
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, tNat, ↓reduceIte]
        norm_num; rw [hsDelta0]; norm_num
    split_ifs; simp_all
  have hstepEps0 : ∀ prevO,
      onlineCurateStepEps tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) 0 prevO =
        orderCurateEps 3 (1 / 10) (1 / 4) := by
    intro prevO
    rw [onlineCurateStepEps_def, onlineCurateBudgetState_unfold]
    dsimp only; split_ifs with hcond
    · simp [tNat, εSched]
    · exfalso
      have h0 := hcan0 prevO
      rw [onlineCurateCanRun_def, onlineCurateBudgetState_unfold] at h0
      dsimp only at h0; split_ifs at h0
  have hstepDelta0 : ∀ prevO,
      onlineCurateStepDelta tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) 0 prevO = 28 / 100 := by
    intro prevO
    rw [onlineCurateStepDelta_def, onlineCurateBudgetState_unfold]
    dsimp only; split_ifs with hcond
    · simpa [tNat] using hsDelta0
    · exfalso
      have h0 := hcan0 prevO
      rw [onlineCurateCanRun_def, onlineCurateBudgetState_unfold] at h0
      dsimp only at h0; split_ifs at h0
  have hcan : ∀ j < 3 - 1, ∀ prevO,
      onlineCurateCanRun tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) j prevO = true := by
    intro j hj prevO
    interval_cases j
    · exact hcan0 prevO
    · rw [onlineCurateCanRun_def, onlineCurateBudgetState_unfold]
      dsimp only
      have hcond : (∀ r : Fin 1, onlineCurateCanRun tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
            (curatePrefixHistory prevO (Nat.le_of_lt r.2)) = true) ∧
          (∑ r : Fin 1, onlineCurateStepEps tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
              (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
            orderCurateEps (tNat 1 prevO : ℝ) (εSched 1 prevO) (1 / 4) ≤ 1 ∧
          (∑ r : Fin 1, onlineCurateStepDelta tNat εSched (1 / 100) (1 / 4) 1 (3 / 4) r.1
              (curatePrefixHistory prevO (Nat.le_of_lt r.2))) +
            orderCurateDelta (tNat 1 prevO : ℝ) (1 / 100) (1 / 4) < 3 / 4 := by
        refine ⟨fun r ↦ ?_, ?_, ?_⟩
        · fin_cases r; exact hcan0 _
        · rw [Fin.sum_univ_one]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, hstepEps0, tNat, one_ne_zero,
            ↓reduceIte, Nat.cast_one, εSched]
          linarith
        · rw [Fin.sum_univ_one]
          simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, hstepDelta0, tNat, one_ne_zero,
            ↓reduceIte, Nat.cast_one]
          rw [hsDelta1]; norm_num
      split_ifs; simp_all
  have hfMeas : ∀ j < 3 - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      Measurable (fun D ↦ f j r D prevO prevT) := fun _ _ _ _ _ _ ↦
    ((measurable_const.max (measurable_const.min (measurable_pi_apply 0))).add
      (measurable_const.max (measurable_const.min (measurable_pi_apply 1)))).div_const 2
  have hfSens : ∀ j < 3 - 1, ∀ prevO, ∀ r < tNat j prevO, ∀ prevT,
      HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) 1 := by
    intro _ _ _ _ _ _; rw [hasScalarL1Sensitivity_iff]; intro D D' hAdj
    obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff D D').mp hAdj
    have h0 := hclip (D 0); have h1 := hclip (D 1)
    have h0' := hclip (D' 0); have h1' := hclip (D' 1)
    dsimp only [f]; fin_cases i₀
    · rw [hi₀ 1 (by decide), abs_le]; constructor <;> linarith [h0.1, h0.2, h0'.1, h0'.2]
    · rw [hi₀ 0 (by decide), abs_le]; constructor <;> linarith [h1.1, h1.2, h1'.1, h1'.2]
  have hfNonConst : ∃ D D', f 0 0 D (fun r : Fin 0 ↦ Fin.elim0 r) Fin.elim0 ≠
      f 0 0 D' (fun r : Fin 0 ↦ Fin.elim0 r) Fin.elim0 :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, by norm_num [f, clip1]⟩
  refine ⟨G, hDec, tNat, f, εSched, fun _ ↦ rfl, htBound, fun _ _ _ ↦ by norm_num, hcan,
    hfMeas, hfSens, hfNonConst, ?_, ?_⟩
  · exact onlineCurate_dpCITest_cumulative_privacy G tNat f εSched
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun j hj prevO ↦ (htBound j hj prevO).2)
      (fun _ _ _ ↦ by norm_num) hfSens
  · exact subsampled_onlineCurate_dpCITest_isApproxDP (n := 4) (m := 2) (by norm_num : 2 ≤ 4)
      G tNat f εSched (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun j hj prevO ↦ (htBound j hj prevO).2)
      (fun _ _ _ ↦ by norm_num) hfMeas hfSens

end DynamicAlgorithm1

end

end Papers.arxiv_2409_19060
