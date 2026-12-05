module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.Topologies
public import Papers.arxiv_2411_07106.Models
public import PaperLib.Topology.GeneralizedOpen.SemiContinuity

/-!
# Topological Characterization of Stabilizing Consensus

Section 5 of the paper: proper stabilizing consensus decision functions (`def:properSC`), the
non-uniform discrete specialization of Levine's semi-continuity characterization (`OurThm12:Lev`),
semi-continuity of proper stabilizing consensus global decision functions (`lem:Scont:Sconsensus`),
nowhere dense boundaries and discontinuity sets (`lem:nowheredenselimits`, `lem:nowheredense`),
and the forward semi-open partition characterization (`thm:Schar:nonunif` `⇒`) together with
the local-view neighborhood inclusion `D_p(γ, t_i)` (`eq:openincl`) (under standard Lean axioms).
(Note: the converse direction of `thm:Schar:nonunif` and `lem:nonproperreduction` have errata
formalized in `ErrataCounterexamples.lean` and documented in `README.md#formalization-notes`.)
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set TopologicalSpace
open scoped Topology

private theorem isSemiOpen_singleton_of_isOpen {X : Type*} [TopologicalSpace X] {x : X}
    (hx : IsOpen ({x} : Set X)) : IsSemiOpen ({x} : Set X) :=
  hx.isSemiOpen

private theorem isNowhereDense_frontier_of_isSemiOpen {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsSemiOpen A) : IsNowhereDense (frontier A) := by
  have hcl : closure A = closure (interior A) :=
    Subset.antisymm (closure_minimal hA isClosed_closure) (closure_mono interior_subset)
  have hfr : frontier A = frontier (interior A) := by
    rw [frontier, frontier, hcl, interior_interior]
  rw [hfr]
  exact isNowhereDense_frontier_of_isOpen isOpen_interior

namespace SystemModel

section ProperStabilizing

variable {P C V : Type*} (M : SystemModel P C V)

/-- Condition (ii) of properness for a family of decision sets (`def:properSC`): every member
`γ ∈ part v` either lies in `closure (interior (part v))` or is an isolated point `{γ}` in
`M.admissible` with `M.nonunifTopology`. -/
def IsProperDecisionSets (part : V → Set M.admissible) : Prop :=
  ∀ v : V, ∀ γ ∈ part v,
    γ ∈ @closure M.admissible M.nonunifTopology
        (@interior M.admissible M.nonunifTopology (part v)) ∨
      @IsOpen M.admissible M.nonunifTopology ({γ} : Set M.admissible)

/-- Definitional unfolding of `IsProperDecisionSets`. -/
theorem isProperDecisionSets_def (part : V → Set M.admissible) :
    M.IsProperDecisionSets part =
      (∀ v : V, ∀ γ ∈ part v,
        γ ∈ @closure M.admissible M.nonunifTopology
            (@interior M.admissible M.nonunifTopology (part v)) ∨
          @IsOpen M.admissible M.nonunifTopology ({γ} : Set M.admissible)) := by rfl

/-- Properness of decision sets in `nonunifTopology` is equivalent to every decision set being
semi-open in `nonunifTopology` (`def:properSC`, Levine's Def. 1). -/
theorem isProperDecisionSets_iff_forall_isSemiOpen (part : V → Set M.admissible) :
    M.IsProperDecisionSets part ↔
      ∀ v : V, @IsSemiOpen M.admissible M.nonunifTopology (part v) := by
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  constructor
  · intro h v γ hγ
    rcases h v γ hγ with hcl | hiso
    · exact hcl
    · have hsub : ({γ} : Set M.admissible) ⊆ interior (part v) :=
        interior_maximal (Set.singleton_subset_iff.mpr hγ) hiso
      exact subset_closure (hsub (Set.mem_singleton γ))
  · intro h v γ hγ
    exact Or.inl (h v hγ)

/-- A stabilizing consensus algorithm `Δ` is proper (`def:properSC` (ii)) if its induced global
decision sets `Σ_v = (stabGlobalDecision Δ hΔ) ⁻¹' {v}` satisfy `IsProperDecisionSets`. -/
def IsProperStabilizing (Δ : P → C → V) (hΔ : M.SolvesStabilizing Δ) : Prop :=
  M.IsProperDecisionSets fun v ↦ (M.stabGlobalDecision Δ hΔ) ⁻¹' {v}

/-- Definitional unfolding of `IsProperStabilizing`. -/
theorem isProperStabilizing_def (Δ : P → C → V) (hΔ : M.SolvesStabilizing Δ) :
    M.IsProperStabilizing Δ hΔ =
      M.IsProperDecisionSets fun v ↦ (M.stabGlobalDecision Δ hΔ) ⁻¹' {v} := by rfl

/-- A stabilizing consensus algorithm is proper iff every induced decision set is semi-open in
`M.nonunifTopology`. -/
theorem isProperStabilizing_iff_forall_isSemiOpen (Δ : P → C → V) (hΔ : M.SolvesStabilizing Δ) :
    M.IsProperStabilizing Δ hΔ ↔
      ∀ v : V, @IsSemiOpen M.admissible M.nonunifTopology
        ((M.stabGlobalDecision Δ hΔ) ⁻¹' {v}) :=
  M.isProperDecisionSets_iff_forall_isSemiOpen _

end ProperStabilizing

end SystemModel

namespace HOSystem

/-- Full properness (`def:properSC` (i) and (ii)) for a stabilizing consensus algorithm on an
`HOSystem`: the system satisfies independent arbitrary input assignments (`IsIIASystem`) and its
induced decision sets satisfy `SystemModel.IsProperStabilizing`. -/
def IsProperStabilizing {P C V : Type*} (H : HOSystem P C V) (Δ : P → C → V)
    (hΔ : H.toSystemModel.SolvesStabilizing Δ) : Prop :=
  H.IsIIASystem ∧ H.toSystemModel.IsProperStabilizing Δ hΔ

/-- Definitional unfolding of `HOSystem.IsProperStabilizing`. -/
theorem isProperStabilizing_def {P C V : Type*} (H : HOSystem P C V) (Δ : P → C → V)
    (hΔ : H.toSystemModel.SolvesStabilizing Δ) :
    H.IsProperStabilizing Δ hΔ =
      (H.IsIIASystem ∧ H.toSystemModel.IsProperStabilizing Δ hΔ) := by rfl

/-- Equivalence characterization of `HOSystem.IsProperStabilizing`. -/
theorem isProperStabilizing_iff {P C V : Type*} (H : HOSystem P C V) (Δ : P → C → V)
    (hΔ : H.toSystemModel.SolvesStabilizing Δ) :
    H.IsProperStabilizing Δ hΔ ↔
      H.IsIIASystem ∧ H.toSystemModel.IsProperStabilizing Δ hΔ := by rfl

end HOSystem

namespace SystemModel

section SemiContinuityAndBoundaries

variable {P C V : Type*} (M : SystemModel P C V)

/-- Specialization of Levine's semi-continuity characterization (`OurThm12:Lev`) to
`M.admissible` equipped with `M.nonunifTopology` and discrete `V`. -/
theorem isSemiContinuous_nonunif_iff_forall_mem_isSemiOpen [TopologicalSpace V]
    [DiscreteTopology V] (f : M.admissible → V) :
    @IsSemiContinuous M.admissible V M.nonunifTopology _ f ↔
      ∀ γ : M.admissible, ∃ A : Set M.admissible,
        @IsSemiOpen M.admissible M.nonunifTopology A ∧ γ ∈ A ∧ f '' A ⊆ {f γ} :=
  @isSemiContinuous_iff_forall_mem_isSemiOpen_preimage_singleton M.admissible V
    M.nonunifTopology _ _ f

/-- Pointwise constant-value phrasing of `OurThm12:Lev`. -/
theorem isSemiContinuous_nonunif_iff_forall_exists_isSemiOpen_eq [TopologicalSpace V]
    [DiscreteTopology V] (f : M.admissible → V) :
    @IsSemiContinuous M.admissible V M.nonunifTopology _ f ↔
      ∀ γ : M.admissible, ∃ A : Set M.admissible,
        @IsSemiOpen M.admissible M.nonunifTopology A ∧ γ ∈ A ∧ ∀ δ ∈ A, f δ = f γ := by
  rw [M.isSemiContinuous_nonunif_iff_forall_mem_isSemiOpen]
  refine forall_congr' fun γ ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun h δ hδ ↦ Set.mem_singleton_iff.mp (h ⟨δ, hδ, rfl⟩),
    fun h _ ⟨δ, hδ, heq⟩ ↦ heq ▸ h δ hδ⟩

/-- Semi-continuity of the global decision function of a proper stabilizing consensus algorithm
(`lem:Scont:Sconsensus`), proved via the three-case construction (interior ball, isolated
singleton, union of interior balls around included boundary points) and `OurThm12:Lev`. -/
theorem isSemiContinuous_stabGlobalDecision_of_isProper [TopologicalSpace V]
    {Δ : P → C → V} {hΔ : M.SolvesStabilizing Δ} (hprop : M.IsProperStabilizing Δ hΔ) :
    @IsSemiContinuous M.admissible V M.nonunifTopology _ (M.stabGlobalDecision Δ hΔ) := by
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let f := M.stabGlobalDecision Δ hΔ
  have hso : ∀ v : V, IsSemiOpen (f ⁻¹' {v}) :=
    (M.isProperStabilizing_iff_forall_isSemiOpen Δ hΔ).mp hprop
  rw [isSemiContinuous_iff]
  intro O _
  have heq : f ⁻¹' O = ⋃₀ { S : Set M.admissible | ∃ v ∈ O, S = f ⁻¹' {v} } := by
    ext γ; simp only [Set.mem_preimage, Set.mem_sUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨f ⁻¹' {f γ}, ⟨f γ, h, rfl⟩, rfl⟩,
      fun ⟨_, ⟨_, hv, hS⟩, hγ⟩ ↦
        (Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hS ▸ hγ))) ▸ hv⟩
  rw [heq]
  exact IsSemiOpen.sUnion fun S ⟨v, _, hv⟩ ↦ hv ▸ hso v

/-- Explicit three-case witness version of `lem:Scont:Sconsensus` matching the ball/singleton/union
construction of Section 5 in the paper (`paper.tex:1182-1209`). -/
theorem exists_isSemiOpen_witness_of_isProper {Δ : P → C → V} {hΔ : M.SolvesStabilizing Δ}
    (hprop : M.IsProperStabilizing Δ hΔ) (γ : M.admissible) :
    ∃ A : Set M.admissible, @IsSemiOpen M.admissible M.nonunifTopology A ∧ γ ∈ A ∧
      ∀ δ ∈ A, M.stabGlobalDecision Δ hΔ δ = M.stabGlobalDecision Δ hΔ γ := by
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let f := M.stabGlobalDecision Δ hΔ
  let v := f γ
  by_cases hint : γ ∈ interior (f ⁻¹' {v})
  · exact ⟨interior (f ⁻¹' {v}), isOpen_interior.isSemiOpen, hint, fun δ hδ ↦ interior_subset hδ⟩
  · by_cases hiso : IsOpen ({γ} : Set M.admissible)
    · exact ⟨{γ}, hiso.isSemiOpen, rfl, fun δ hδ ↦ by rw [Set.mem_singleton_iff.mp hδ]⟩
    · have hcl : γ ∈ closure (interior (f ⁻¹' {v})) := (hprop v γ rfl).resolve_right hiso
      have hopen : IsOpen (interior (f ⁻¹' {v})) := isOpen_interior
      refine ⟨insert γ (interior (f ⁻¹' {v})), ?_, Set.mem_insert γ _, fun δ hδ ↦ ?_⟩
      · intro x hx
        rcases hx with rfl | hx
        · exact closure_mono (interior_maximal (Set.subset_insert _ _) hopen) hcl
        · exact subset_closure (interior_maximal (Set.subset_insert _ _) hopen hx)
      · rcases hδ with rfl | hδ
        · rfl
        · exact interior_subset hδ

/-- Nowhere denseness of the boundary and included boundary of every decision set of a proper
stabilizing consensus algorithm (`lem:nowheredenselimits`). -/
theorem isNowhereDense_frontier_of_isProperStabilizing {Δ : P → C → V}
    {hΔ : M.SolvesStabilizing Δ} (hprop : M.IsProperStabilizing Δ hΔ) (v : V) :
    @IsNowhereDense M.admissible M.nonunifTopology
      (@frontier M.admissible M.nonunifTopology ((M.stabGlobalDecision Δ hΔ) ⁻¹' {v})) :=
  @isNowhereDense_frontier_of_isSemiOpen M.admissible M.nonunifTopology _
    ((M.isProperStabilizing_iff_forall_isSemiOpen Δ hΔ).mp hprop v)

/-- Nowhere denseness of the included boundary of every decision set of a proper stabilizing
consensus algorithm (`lem:nowheredenselimits`). -/
theorem isNowhereDense_includedBoundary_of_isProperStabilizing {Δ : P → C → V}
    {hΔ : M.SolvesStabilizing Δ} (hprop : M.IsProperStabilizing Δ hΔ) (v : V) :
    @IsNowhereDense M.admissible M.nonunifTopology
      (@includedBoundary M.admissible M.nonunifTopology ((M.stabGlobalDecision Δ hΔ) ⁻¹' {v})) :=
  @isNowhereDense_includedBoundary_of_isSemiOpen M.admissible M.nonunifTopology _
    ((M.isProperStabilizing_iff_forall_isSemiOpen Δ hΔ).mp hprop v)

/-- Nowhere denseness of the discontinuity set of a proper stabilizing consensus global decision
function when `V` is finite (`lem:nowheredense`). -/
theorem isNowhereDense_not_continuousAt_stabGlobalDecision_of_isProper [Finite V]
    [TopologicalSpace V] {Δ : P → C → V} {hΔ : M.SolvesStabilizing Δ}
    (hprop : M.IsProperStabilizing Δ hΔ) :
    @IsNowhereDense M.admissible M.nonunifTopology
      {γ : M.admissible |
        ¬ @ContinuousAt M.admissible V M.nonunifTopology _ (M.stabGlobalDecision Δ hΔ) γ} :=
  @isNowhereDense_not_continuousAt_of_isSemiContinuous_finite M.admissible V
    M.nonunifTopology _ _ _ (M.isSemiContinuous_stabGlobalDecision_of_isProper hprop)

/-- Forward direction (`⇒`) of `thm:Schar:nonunif`: a proper stabilizing consensus algorithm with
weak validity induces a partition of `M.admissible` into `nonunifTopology`-semi-open decision sets
containing every `v`-valent execution. -/
theorem semiOpen_partition_of_isProperStabilizing {Δ : P → C → V} {hΔ : M.SolvesStabilizing Δ}
    (hprop : M.IsProperStabilizing Δ hΔ) :
    ∃ part : V → Set M.admissible,
      (∀ v, @IsSemiOpen M.admissible M.nonunifTopology (part v)) ∧
      Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
      (∀ v (γ : M.admissible), M.IsValent v γ.1 → γ ∈ part v) :=
  ⟨fun v ↦ (M.stabGlobalDecision Δ hΔ) ⁻¹' {v},
    (M.isProperStabilizing_iff_forall_isSemiOpen Δ hΔ).mp hprop,
    fun _ _ hvw ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hvw (h₁.symm.trans h₂),
    Set.eq_univ_iff_forall.mpr fun γ ↦ Set.mem_iUnion.mpr ⟨M.stabGlobalDecision Δ hΔ γ, rfl⟩,
    fun _ _ hv ↦ M.stabGlobalDecision_eq_of_isValent hΔ hv⟩

end SemiContinuityAndBoundaries

section LocalViewCompatibility

variable {P C V : Type*} (M : SystemModel P C V)

/-- Local-view compatible admissible executions `D_p(γ, t_i)` observed by process `p` from
configuration `C'` (`paper.tex:1291-1295`). -/
def localViewCompatSet (p : P) (C' : C) : Set M.admissible :=
  {δ : M.admissible | p ∈ M.obExec δ.1 ∧ ∃ s : ℕ, M.indist p C' (δ.1 s)}

/-- Definitional unfolding of `localViewCompatSet`. -/
theorem localViewCompatSet_def (p : P) (C' : C) :
    M.localViewCompatSet p C' =
      {δ : M.admissible | p ∈ M.obExec δ.1 ∧ ∃ s : ℕ, M.indist p C' (δ.1 s)} := by rfl

/-- Membership characterization for `localViewCompatSet`. -/
@[simp, grind =]
theorem mem_localViewCompatSet_iff {p : P} {C' : C} {δ : M.admissible} :
    δ ∈ M.localViewCompatSet p C' ↔ p ∈ M.obExec δ.1 ∧ ∃ s : ℕ, M.indist p C' (δ.1 s) := by rfl

/-- An execution always belongs to its own `localViewCompatSet` when `p` is obedient. -/
theorem mem_localViewCompatSet_self {γ : M.admissible} {p : P} (hp : p ∈ M.obExec γ.1)
    (t : ℕ) : γ ∈ M.localViewCompatSet p (γ.1 t) :=
  ⟨hp, t, M.indist_refl p (γ.1 t)⟩

/-- Along an admissible execution, `t ↦ M.localViewCompatSet p (γ.1 t)` is antitone. -/
theorem localViewCompatSet_antitone {γ : M.admissible} (p : P) :
    Antitone (fun t ↦ M.localViewCompatSet p (γ.1 t)) := by
  intro t₁ t₂ ht δ ⟨hpδ, s, hind⟩
  obtain ⟨s', _, hind'⟩ := M.historyRecall γ.1 γ.2 δ.1 δ.2 p s ht hind
  exact ⟨hpδ, s', hind'⟩

/-- Inclusion `D_p(γ, t) ⊆ B^p_{2^{-l}}(γ)` for `l ≤ weakClock p (γ t)` (`eq:openincl`). -/
theorem localViewCompatSet_subset_forwardOpenBall_viewDist {γ : M.admissible} {p : P}
    (hp : p ∈ M.obExec γ.1) {t l : ℕ} (hl : l ≤ M.weakClock p (γ.1 t)) :
    M.localViewCompatSet p (γ.1 t) ⊆
      QuasiUniformity.forwardOpenBall (fun α β : M.admissible ↦ M.viewDist p α.1 β.1)
        γ ((2 : ℝ) ^ (-(l : ℤ))) := by
  intro δ ⟨hpδ, s, hind⟩
  rw [QuasiUniformity.mem_forwardOpenBall]
  exact (M.viewDist_lt_inv_two_pow_iff p γ.1 δ.1 l).mpr fun k hk ↦
    ⟨M.fullInfoRecall γ.1 γ.2 δ.1 δ.2 p t s hind k (hk.trans hl),
      M.obExec_subset_ob _ k hp, M.obExec_subset_ob _ k hpδ⟩

/-- Inclusion `D_p(γ, t) ⊆ B_{2^{-l}}(γ)` in `nonunifDist` for `l ≤ weakClock p (γ t)`
(`eq:openincl`, `paper.tex:1342-1347`). -/
theorem localViewCompatSet_subset_forwardOpenBall_nonunifDist {γ : M.admissible} {p : P}
    (hp : p ∈ M.obExec γ.1) {t l : ℕ} (hl : l ≤ M.weakClock p (γ.1 t)) :
    M.localViewCompatSet p (γ.1 t) ⊆
      QuasiUniformity.forwardOpenBall (fun α β : M.admissible ↦ M.nonunifDist α.1 β.1)
        γ ((2 : ℝ) ^ (-(l : ℤ))) := by
  intro δ hδ
  rw [QuasiUniformity.mem_forwardOpenBall]
  have hlt := M.localViewCompatSet_subset_forwardOpenBall_viewDist hp hl hδ
  rw [QuasiUniformity.mem_forwardOpenBall] at hlt
  exact (M.nonunifDist_le_viewDist ⟨hp, hδ.1⟩).trans_lt hlt

end LocalViewCompatibility

end SystemModel

end Papers.arxiv_2411_07106
