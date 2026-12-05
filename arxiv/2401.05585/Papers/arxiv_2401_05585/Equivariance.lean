module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tajana Ban Kirigin, Jesse Comer, Max
   Kanovich, Andre Scedrov, Carolyn Talcott, "Technical Report: Time-Bounded Resilience",
   arXiv:2401.05585, https://arxiv.org/abs/2401.05585. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2401_05585.Semantics

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith

/-!
# Ground-Constant Equivariance and Canonical Fresh Allocation

Because freshable ground constants $\mathcal{G}$ are disjoint from the planning alphabet
$\Sigma_P$, rules, and critical/goal specifications, every base-type-preserving permutation
$\pi : \mathcal{G} \xrightarrow{\sim} \mathcal{G}$ is an automorphism of the timed MSR
transition system and of $(n, a, b)$-resilience.

Consequently, restricting fresh variable instantiation in both system traces and adversarial
update steps to a deterministic canonical fresh allocator (`nextFreshIdx`) preserves
$(n, a, b)$-resilience identically while keeping fresh ground constant identifiers polynomially
bounded for the $\Sigma^{\mathrm{P}}_{2n+1}$ decision procedure.

## Main definitions

* `Papers.arxiv_2401_05585.IsTypePreserving`: base-type-preserving permutations of `GConst`.
* `Papers.arxiv_2401_05585.nextFreshIdx`, `Papers.arxiv_2401_05585.canonFreshSubst`:
  deterministic canonical fresh-constant allocation.
* `Papers.arxiv_2401_05585.StepInstCanon`, `Papers.arxiv_2401_05585.IsResilientCanon`:
  resilience restricted to canonical fresh allocation.

## Main results

* `Papers.arxiv_2401_05585.isResilientOpt_mapGConst_iff`: full $\mathcal{G}$-equivariance of
  $(n, a, b)$-resilience.
* `Papers.arxiv_2401_05585.exists_perm_fixing_mapping`: finite-support type-preserving
  permutation aligning two fresh ground-constant tuples.
* `Papers.arxiv_2401_05585.isResilientCanon_iff_isResilientOpt`: canonical fresh allocation
  is exact for $(n, a, b)$-resilience.
-/

public section

namespace Papers.arxiv_2401_05585

/-! ### Base-Type-Preserving Permutations of Ground Constants -/

/-- A permutation of `GConst` is base-type-preserving iff `(π g).baseType = g.baseType` for all
`g`. -/
@[expose] def IsTypePreserving (π : Equiv.Perm GConst) : Prop :=
  ∀ g : GConst, (π g).baseType = g.baseType

/-- The inverse of a base-type-preserving permutation is base-type-preserving. -/
theorem IsTypePreserving.symm {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) :
    IsTypePreserving π.symm := fun g => by
  have h := hπ (π.symm g)
  simpa using h.symm

/-- Composition of base-type-preserving permutations is base-type-preserving. -/
theorem IsTypePreserving.trans {π₁ π₂ : Equiv.Perm GConst}
    (h₁ : IsTypePreserving π₁) (h₂ : IsTypePreserving π₂) :
    IsTypePreserving (π₁.trans π₂) := fun g =>
  (h₂ (π₁ g)).trans (h₁ g)

/-- Swapping two ground constants of the same base type is base-type-preserving. -/
theorem isTypePreserving_swap {a b : GConst} (hab : a.baseType = b.baseType) :
    IsTypePreserving (Equiv.swap a b) := fun g => by
  by_cases hga : g = a
  · subst hga; simp [hab]
  · by_cases hgb : g = b
    · subst hgb; simp [hab]
    · simp [Equiv.swap_apply_of_ne_of_ne hga hgb]

/-- `GroundTerm.mapGConst` along a permutation `π` is injective. -/
theorem GroundTerm.mapGConst_injective (π : Equiv.Perm GConst) :
    Function.Injective (GroundTerm.mapGConst π) := fun a b h => by
  have h' := congrArg (GroundTerm.mapGConst π.symm) h
  rw [GroundTerm.mapGConst_comp, GroundTerm.mapGConst_comp] at h'
  have hid : (π.symm ∘ π : GConst → GConst) = id := funext fun g => π.symm_apply_apply g
  simpa [hid, GroundTerm.mapGConst_id] using h'

/-- `TimestampedFact.mapGConst` along a permutation `π` is injective. -/
theorem TimestampedFact.mapGConst_injective (π : Equiv.Perm GConst) :
    Function.Injective (TimestampedFact.mapGConst π) := fun f₁ f₂ h => by
  have h' := congrArg (TimestampedFact.mapGConst π.symm) h
  rw [TimestampedFact.mapGConst_comp, TimestampedFact.mapGConst_comp] at h'
  have hid : (π.symm ∘ π : GConst → GConst) = id := funext fun g => π.symm_apply_apply g
  simpa [hid, TimestampedFact.mapGConst_id] using h'

/-- `Config.mapGConst` composes functorially. -/
theorem Config.mapGConst_comp (π₁ π₂ : GConst → GConst) (S : Config) :
    Config.mapGConst π₁ (Config.mapGConst π₂ S) = Config.mapGConst (π₁ ∘ π₂) S := by
  simp only [Config.mapGConst_eq_map]
  rw [Multiset.map_map]
  congr 1
  funext f
  exact TimestampedFact.mapGConst_comp π₁ π₂ f

/-- `Config.mapGConst id` is the identity. -/
@[simp] theorem Config.mapGConst_id (S : Config) : Config.mapGConst id S = S := by
  simp only [Config.mapGConst_eq_map]
  simp [TimestampedFact.mapGConst_id]

/-- Applying `π.symm` then `π` on a `Config` is the identity. -/
@[simp] theorem Config.mapGConst_symm_cancel (π : Equiv.Perm GConst) (S : Config) :
    Config.mapGConst π (Config.mapGConst π.symm S) = S := by
  rw [Config.mapGConst_comp]
  have hid : (π ∘ π.symm : GConst → GConst) = id := funext fun g => π.apply_symm_apply g
  rw [hid, Config.mapGConst_id]

/-- Applying `π` then `π.symm` on a `Config` is the identity. -/
@[simp] theorem Config.mapGConst_cancel_symm (π : Equiv.Perm GConst) (S : Config) :
    Config.mapGConst π.symm (Config.mapGConst π S) = S := by
  rw [Config.mapGConst_comp]
  have hid : (π.symm ∘ π : GConst → GConst) = id := funext fun g => π.symm_apply_apply g
  rw [hid, Config.mapGConst_id]

/-- `Config.mapGConst` of a permutation distributes over multiset subtraction and addition. -/
theorem Config.mapGConst_sub_add (π : Equiv.Perm GConst) (S A B : Config) :
    Config.mapGConst π ((S - A) + B) =
      (Config.mapGConst π S - Config.mapGConst π A) + Config.mapGConst π B := by
  simp only [Config.mapGConst_eq_map]
  rw [Multiset.map_add]
  congr 1
  ext x
  let f : TimestampedFact → TimestampedFact := TimestampedFact.mapGConst π
  let finv : TimestampedFact → TimestampedFact := TimestampedFact.mapGConst π.symm
  have hfinj : Function.Injective f := TimestampedFact.mapGConst_injective π
  have hffinv : f (finv x) = x := by
    simp only [f, finv, TimestampedFact.mapGConst_comp]
    have hid : (π ∘ π.symm : GConst → GConst) = id := funext fun g => π.apply_symm_apply g
    rw [hid, TimestampedFact.mapGConst_id]
  rw [← hffinv, Multiset.count_sub,
    Multiset.count_map_eq_count' f _ hfinj,
    Multiset.count_map_eq_count' f _ hfinj,
    Multiset.count_map_eq_count' f _ hfinj,
    Multiset.count_sub]

/-- `Config.mapGConst` of a list equals the multiset of the mapped list. -/
theorem Config.mapGConst_coe (π : GConst → GConst) (L : List TimestampedFact) :
    Config.mapGConst π (L : Config) = (L.map (TimestampedFact.mapGConst π) : Config) := rfl

/-- `Config.mapGConst` preserves `BoundedSize`. -/
theorem Config.boundedSize_mapGConst_iff (π : GConst → GConst) (K : ℕ) (S : Config) :
    Config.BoundedSize K (Config.mapGConst π S) ↔ Config.BoundedSize K S := by
  simp only [Config.boundedSize_iff, Config.mapGConst_eq_map]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    TimestampedFact.size_mapGConst]

/-- `Config.mapGConst` preserves `SatisfiesBound`. -/
theorem Config.satisfiesBound_mapGConst_iff (π : GConst → GConst) (bound : Option ℕ) (S : Config) :
    Config.SatisfiesBound bound (Config.mapGConst π S) ↔ Config.SatisfiesBound bound S := by
  cases bound with
  | none => rfl
  | some K => exact boundedSize_mapGConst_iff π K S

/-- `Config.mapGConst` preserves `HasGlobalTime`. -/
theorem Config.hasGlobalTime_mapGConst_iff (sig : PlanningAlphabet) (π : Equiv.Perm GConst)
    (S : Config) (t : ℕ) :
    Config.HasGlobalTime sig (Config.mapGConst π S) t ↔ Config.HasGlobalTime sig S t := by
  simp only [Config.hasGlobalTime_iff, Config.mapGConst_eq_map]
  have hcnt : (Multiset.map (TimestampedFact.mapGConst π) S).countP
      (fun f => f.atom.pred = sig.timePred) =
      S.countP (fun f => f.atom.pred = sig.timePred) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    rfl
  have htf : TimestampedFact.mapGConst π (Config.timeFact sig t) = Config.timeFact sig t := rfl
  have hmem : Config.timeFact sig t ∈ Multiset.map (TimestampedFact.mapGConst π) S ↔
      Config.timeFact sig t ∈ S := by
    rw [← htf]
    exact Multiset.mem_map_of_injective (TimestampedFact.mapGConst_injective π)
  rw [hcnt, hmem]

/-- `Config.mapGConst` preserves `globalTime`. -/
theorem Config.globalTime_mapGConst (sig : PlanningAlphabet) (π : GConst → GConst) (S : Config) :
    Config.globalTime sig (Config.mapGConst π S) = Config.globalTime sig S := by
  simp only [Config.globalTime_eq_sum, Config.mapGConst_eq_map]
  rw [Multiset.filter_map, Multiset.map_map]
  rfl

/-- Ground terms of `Config.mapGConst π S` are the images of ground terms of `S`. -/
theorem Config.mem_groundTerms_mapGConst (π : Equiv.Perm GConst) (S : Config) (a : GroundTerm) :
    a.mapGConst π ∈ Config.groundTerms (Config.mapGConst π S) ↔ a ∈ Config.groundTerms S := by
  simp only [Config.mem_groundTerms_iff, Config.mapGConst_eq_map, Multiset.mem_map]
  constructor
  · rintro ⟨f', ⟨f, hf, rfl⟩, ha⟩
    refine ⟨f, hf, ?_⟩
    simp only [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
      TimestampedFact.mapGConst_eq_mk,
      AtomicFact.mapGConst_eq_mk, List.mem_flatMap, List.mem_map] at ha ⊢
    rcases ha with ⟨b', ⟨b, hb, rfl⟩, hab⟩
    rw [GroundTerm.subterms_mapGConst, List.mem_map] at hab
    rcases hab with ⟨x, hx, hxa⟩
    have hxeq : x = a := GroundTerm.mapGConst_injective π hxa
    subst hxeq
    exact ⟨b, hb, hx⟩
  · rintro ⟨f, hf, ha⟩
    refine ⟨f.mapGConst π, ⟨f, hf, rfl⟩, ?_⟩
    simp only [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
      TimestampedFact.mapGConst_eq_mk,
      AtomicFact.mapGConst_eq_mk, List.mem_flatMap, List.mem_map] at ha ⊢
    rcases ha with ⟨b, hb, hab⟩
    refine ⟨b.mapGConst π, ⟨b, hb, rfl⟩, ?_⟩
    rw [GroundTerm.subterms_mapGConst]
    exact List.mem_map_of_mem hab

/-- Timestamps are invariant under `Config.mapGConst`. -/
theorem Config.timestamps_mapGConst (π : GConst → GConst) (S : Config) :
    Config.timestamps (Config.mapGConst π S) = Config.timestamps S := by
  ext t
  simp [Config.mem_timestamps_iff, Config.mapGConst_eq_map, TimestampedFact.mapGConst_eq_mk]

/-- Ground constants of `Config.mapGConst π S` are the images of `Config.gconsts S`. -/
theorem Config.mem_gconsts_mapGConst (π : Equiv.Perm GConst) (S : Config) (g : GConst) :
    π g ∈ Config.gconsts (Config.mapGConst π S) ↔ g ∈ Config.gconsts S := by
  rw [Config.mem_gconsts_iff_mem_groundTerms, Config.mem_gconsts_iff_mem_groundTerms]
  exact Config.mem_groundTerms_mapGConst π S (.gconst g)

/-- Fixing all ground constants in `S` fixes `S` under `Config.mapGConst`. -/
theorem Config.mapGConst_eq_self {π : GConst → GConst} {S : Config}
    (h : ∀ g ∈ Config.gconsts S, π g = g) : Config.mapGConst π S = S := by
  simp only [Config.mapGConst_eq_map]
  conv_rhs => rw [← Multiset.map_id S]
  refine Multiset.map_congr rfl fun f hf => ?_
  exact TimestampedFact.mapGConst_eq_self fun g hg => h g ⟨f, hf, hg⟩

/-- Apply a ground-constant permutation `π` to a ground substitution `σ`. -/
@[expose] def GroundSubst.mapGConst (π : GConst → GConst) (σ : GroundSubst) : GroundSubst :=
  ⟨fun v => (σ.fo v).mapGConst π, σ.time⟩

/-- `MatchesRule` is equivariant under base-type-preserving permutations of `GConst`. -/
theorem matchesRule_mapGConst {sig : PlanningAlphabet} {r : InstantaneousRule}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S : Config} {σ : GroundSubst}
    (h : MatchesRule sig r S σ) :
    MatchesRule sig r (Config.mapGConst π S) (σ.mapGConst π) := by
  rcases h with ⟨hfo, htime, hfresh, hinj, hpre, hguards⟩
  refine ⟨fun v hv => ?_, fun tv htv => ?_, fun v hv => ?_, fun v₁ hv₁ v₂ hv₂ heq => ?_, ?_,
    hguards⟩
  · have ⟨hgt, hwt⟩ := hfo v hv
    refine ⟨(Config.mem_groundTerms_mapGConst π S (σ.fo v)).mpr hgt, ?_⟩
    unfold GroundSubst.mapGConst; simp only [GroundTerm.wellTyped_iff_inferType]
    rw [GroundTerm.inferType_mapGConst sig hπ]
    exact hwt
  · rw [Config.timestamps_mapGConst]
    exact htime tv htv
  · obtain ⟨g, hσg, hbt, hgnot⟩ := hfresh v hv
    refine ⟨π g, by simp [GroundSubst.mapGConst, hσg, GroundTerm.mapGConst_gconst], by rw [hπ, hbt],
      ?_⟩
    rwa [Config.mem_gconsts_mapGConst]
  · exact hinj v₁ hv₁ v₂ hv₂ (GroundTerm.mapGConst_injective π heq)
  · have hmap : (((r.precondition sig).map (TimestampedFormula.subst (σ.mapGConst π)) : Config)) =
        Config.mapGConst π ((r.precondition sig).map (TimestampedFormula.subst σ) : Config) := by
      simp only [Config.mapGConst_coe, List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => ?_
      exact (TimestampedFact.mapGConst_subst π σ f).symm
    rw [hmap]
    exact Multiset.map_le_map hpre

/-- `StepInst` is equivariant under base-type-preserving permutations of `GConst`. -/
theorem stepInst_mapGConst {sig : PlanningAlphabet} {r : InstantaneousRule}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S S' : Config}
    (h : StepInst sig r S S') :
    StepInst sig r (Config.mapGConst π S) (Config.mapGConst π S') := by
  rcases h with ⟨σ, hm, rfl⟩
  refine ⟨σ.mapGConst π, matchesRule_mapGConst hπ hm, ?_⟩
  rw [Config.mapGConst_sub_add]
  congr 1
  · congr 1
    simp only [Config.mapGConst_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => TimestampedFact.mapGConst_subst π σ f
  · simp only [Config.mapGConst_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun f _ => TimestampedFact.mapGConst_subst π σ f

/-- `StepInst` holds iff its image under a base-type-preserving permutation holds. -/
theorem stepInst_mapGConst_iff {sig : PlanningAlphabet} {r : InstantaneousRule}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S S' : Config} :
    StepInst sig r (Config.mapGConst π S) (Config.mapGConst π S') ↔ StepInst sig r S S' := by
  refine ⟨fun h => ?_, stepInst_mapGConst hπ⟩
  have h' := stepInst_mapGConst hπ.symm h
  rwa [Config.mapGConst_cancel_symm, Config.mapGConst_cancel_symm] at h'

/-- `StepTick` is equivariant under permutations of `GConst`. -/
theorem stepTick_mapGConst {sig : PlanningAlphabet} (π : Equiv.Perm GConst) {S S' : Config}
    (h : StepTick sig S S') :
    StepTick sig (Config.mapGConst π S) (Config.mapGConst π S') := by
  rcases h with ⟨t, ht, rfl⟩
  refine ⟨t, (Config.hasGlobalTime_mapGConst_iff sig π S t).mpr ht, ?_⟩
  rw [Config.mapGConst_sub_add]
  rfl

/-- `Step` is equivariant under base-type-preserving permutations of `GConst`. -/
theorem step_mapGConst {sig : PlanningAlphabet} {r : Rule} {π : Equiv.Perm GConst}
    (hπ : IsTypePreserving π) {S S' : Config} (h : Step sig r S S') :
    Step sig r (Config.mapGConst π S) (Config.mapGConst π S') := by
  cases r with
  | tick => exact stepTick_mapGConst π h
  | inst ir => exact stepInst_mapGConst hπ h

/-- `MatchesSpec` is equivariant under base-type-preserving permutations of `GConst`. -/
theorem matchesSpec_mapGConst {sig : PlanningAlphabet} {p : ConfigSpec}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S : Config} {σ : GroundSubst}
    (h : MatchesSpec sig p S σ) :
    MatchesSpec sig p (Config.mapGConst π S) (σ.mapGConst π) := by
  rcases h with ⟨hwt, hsub, hguards⟩
  refine ⟨fun v hv => ?_, ?_, hguards⟩
  · unfold GroundSubst.mapGConst; simp only [GroundTerm.wellTyped_iff_inferType]
    rw [GroundTerm.inferType_mapGConst sig hπ]
    exact hwt v hv
  · have hmap : ((p.facts.map (TimestampedFormula.subst (σ.mapGConst π)) : Config)) =
        Config.mapGConst π (p.facts.map (TimestampedFormula.subst σ) : Config) := by
      simp only [Config.mapGConst_coe, List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => (TimestampedFact.mapGConst_subst π σ f).symm
    rw [hmap]
    exact Multiset.map_le_map hsub

/-- `IsCritical` is invariant under base-type-preserving permutations of `GConst`. -/
theorem isCritical_mapGConst_iff {sig : PlanningAlphabet} {CS : List ConfigSpec}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S : Config} :
    IsCritical sig CS (Config.mapGConst π S) ↔ IsCritical sig CS S := by
  constructor
  · rintro ⟨p, hp, σ, hm⟩
    have hm' := matchesSpec_mapGConst hπ.symm hm
    rw [Config.mapGConst_comp] at hm'
    have hid : (π.symm ∘ π : GConst → GConst) = id := by funext g; simp
    rw [hid, Config.mapGConst_id] at hm'
    exact ⟨p, hp, σ.mapGConst π.symm, hm'⟩
  · rintro ⟨p, hp, σ, hm⟩
    exact ⟨p, hp, σ.mapGConst π, matchesSpec_mapGConst hπ hm⟩

/-- `IsGoal` is invariant under base-type-preserving permutations of `GConst`. -/
theorem isGoal_mapGConst_iff {sig : PlanningAlphabet} {GS : List ConfigSpec}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π) {S : Config} :
    IsGoal sig GS (Config.mapGConst π S) ↔ IsGoal sig GS S := by
  constructor
  · rintro ⟨p, hp, σ, hm⟩
    have hm' := matchesSpec_mapGConst hπ.symm hm
    rw [Config.mapGConst_comp] at hm'
    have hid : (π.symm ∘ π : GConst → GConst) = id := by funext g; simp
    rw [hid, Config.mapGConst_id] at hm'
    exact ⟨p, hp, σ.mapGConst π.symm, hm'⟩
  · rintro ⟨p, hp, σ, hm⟩
    exact ⟨p, hp, σ.mapGConst π, matchesSpec_mapGConst hπ hm⟩

/-- Rename all ground constants in every configuration of a trace `τ`. -/
@[expose] def Trace.mapGConst (π : GConst → GConst) (τ : Trace) : Trace :=
  ⟨Config.mapGConst π τ.start, τ.steps.map fun s => ⟨s.rule, Config.mapGConst π s.target⟩⟩

/-- `configAt` commutes with `Trace.mapGConst`. -/
theorem Trace.configAt_mapGConst (π : GConst → GConst) (τ : Trace) (i : ℕ) :
    (τ.mapGConst π).configAt i = Config.mapGConst π (τ.configAt i) := by
  unfold Trace.mapGConst; simp only [Trace.configAt_eq_getD, Trace.configs_eq_cons_map]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_map]
    cases τ.steps[i]? <;> rfl

/-- `configs` commutes with `Trace.mapGConst`. -/
theorem Trace.configs_mapGConst (π : GConst → GConst) (τ : Trace) :
    (τ.mapGConst π).configs = τ.configs.map (Config.mapGConst π) := by
  simp [Trace.configs_eq_cons_map, Trace.mapGConst, List.map_map, Function.comp_def]

/-- `last` commutes with `Trace.mapGConst`. -/
theorem Trace.last_mapGConst (π : GConst → GConst) (τ : Trace) :
    (τ.mapGConst π).last = Config.mapGConst π τ.last := by
  rw [Trace.last_eq_configAt, Trace.last_eq_configAt]
  have hlen : (τ.mapGConst π).steps.length = τ.steps.length := by simp [Trace.mapGConst]
  rw [hlen, Trace.configAt_mapGConst]

/-- `tickCount` is invariant under `Trace.mapGConst`. -/
theorem Trace.tickCount_mapGConst (π : GConst → GConst) (τ : Trace) :
    (τ.mapGConst π).tickCount = τ.tickCount := by
  simp [Trace.tickCount_eq_countP, Trace.mapGConst, List.countP_map, Function.comp_def]

/-- **Full $\mathcal{G}$-equivariance of $(n, a, b)$-resilience**: applying any
base-type-preserving permutation `π` of ground constants to the initial configuration of a
planning scenario preserves $(n, a, b)$-resilient traces identically. -/
theorem isResilientTraceOpt_mapGConst {bound : Option ℕ} {n a b : ℕ}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π)
    {A : PlanningScenario} {L : List TimestampedFact} {τ : Trace}
    (h : IsResilientTraceOpt bound n a b (A.withInitConfig L) τ) :
    IsResilientTraceOpt bound n a b
      (A.withInitConfig (L.map (TimestampedFact.mapGConst π))) (τ.mapGConst π) := by
  have hzero : ∀ (a' : ℕ) (L' : List TimestampedFact) (τ' : Trace),
      IsResilientTraceOpt bound 0 a' b (A.withInitConfig L') τ' →
      IsResilientTraceOpt bound 0 a' b
        (A.withInitConfig (L'.map (TimestampedFact.mapGConst π))) (τ'.mapGConst π) := by
    intro a' L' τ' h0
    rw [isResilientTraceOpt_zero_iff] at h0 ⊢
    rcases h0 with ⟨hstart, hvalid, hbd, hcomp, hgoal, hticks⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Trace.mapGConst, PlanningScenario.withInitConfig_eq_mk] at hstart ⊢
      rw [hstart]; rfl
    · intro i hi
      have hi' : i < τ'.steps.length := by simpa [Trace.mapGConst] using hi
      have ⟨hr, hstep⟩ := hvalid i hi'
      have hcfg : (τ'.mapGConst π).configAt i = Config.mapGConst π (τ'.configAt i) :=
        Trace.configAt_mapGConst π τ' i
      have hrule_i : ((τ'.mapGConst π).steps[i]).rule = (τ'.steps[i]).rule := by
        simp [Trace.mapGConst]
      have htar_i : ((τ'.mapGConst π).steps[i]).target =
          Config.mapGConst π (τ'.steps[i]).target := by
        simp [Trace.mapGConst]
      rw [hcfg, hrule_i, htar_i]
      exact ⟨hr, step_mapGConst hπ hstep⟩
    · intro S hS
      rw [Trace.configs_mapGConst, List.mem_map] at hS
      rcases hS with ⟨S₀, hS₀, rfl⟩
      exact (Config.satisfiesBound_mapGConst_iff π bound S₀).mpr (hbd S₀ hS₀)
    · intro S hS
      rw [Trace.configs_mapGConst, List.mem_map] at hS
      rcases hS with ⟨S₀, hS₀, rfl⟩
      exact fun hc => hcomp S₀ hS₀ ((isCritical_mapGConst_iff hπ).mp hc)
    · rw [Trace.last_mapGConst]
      exact (isGoal_mapGConst_iff hπ).mpr hgoal
    · rw [Trace.tickCount_mapGConst]; exact hticks
  induction n generalizing a L τ with
  | zero => exact hzero a L τ h
  | succ n ih =>
    rw [isResilientTraceOpt_succ_iff] at h ⊢
    rcases h with ⟨h0, hupd⟩
    refine ⟨hzero a L τ h0, fun i hi r hr S' hstep hbd hd => ?_⟩
    have hi' : i ≤ τ.steps.length := by simpa [Trace.mapGConst] using hi
    have hcfg_i : (τ.mapGConst π).configAt i = Config.mapGConst π (τ.configAt i) :=
      Trace.configAt_mapGConst π τ i
    rw [hcfg_i] at hstep hd ⊢
    simp only [PlanningScenario.withInitConfig_eq_mk, ← Config.mapGConst_coe,
      Config.globalTime_mapGConst] at hd ⊢
    -- Pull `S'` back via `π.symm`.
    let S'pre := Config.mapGConst π.symm S'
    have hS'_eq : Config.mapGConst π S'pre = S' := Config.mapGConst_symm_cancel π S'
    have hstep_pre : StepInst A.alphabet r (τ.configAt i) S'pre := by
      rw [← stepInst_mapGConst_iff hπ, hS'_eq]
      exact hstep
    have hbd_pre : Config.SatisfiesBound bound S'pre :=
      (Config.satisfiesBound_mapGConst_iff π.symm bound S').mpr hbd
    obtain ⟨S'list, hS'list, τ', hτ'⟩ := hupd i hi' r hr S'pre hstep_pre hbd_pre hd
    refine ⟨S'list.map (TimestampedFact.mapGConst π), ?_, τ'.mapGConst π, ih hτ'⟩
    rw [← Config.mapGConst_coe, hS'list, hS'_eq]

/-- **$\mathcal{G}$-equivariance iff**: `(n, a, b)`-resilience is invariant under
base-type-preserving permutations of `GConst`. -/
theorem isResilientOpt_mapGConst_iff {bound : Option ℕ} {n a b : ℕ}
    {π : Equiv.Perm GConst} (hπ : IsTypePreserving π)
    {A : PlanningScenario} {L : List TimestampedFact} :
    IsResilientOpt bound n a b (A.withInitConfig (L.map (TimestampedFact.mapGConst π))) ↔
      IsResilientOpt bound n a b (A.withInitConfig L) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.mapGConst π.symm, ?_⟩
    have h := isResilientTraceOpt_mapGConst hπ.symm hτ
    have hL : (L.map (TimestampedFact.mapGConst π)).map (TimestampedFact.mapGConst π.symm) = L := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id L]
      refine List.map_congr_left fun f _ => ?_
      rw [Function.comp_apply, TimestampedFact.mapGConst_comp]
      have hid : (π.symm ∘ π : GConst → GConst) = id := funext fun g => π.symm_apply_apply g
      rw [hid, TimestampedFact.mapGConst_id]; rfl
    rwa [hL] at h
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.mapGConst π, isResilientTraceOpt_mapGConst hπ hτ⟩

/-! ### Finite-Support Permutation Alignment and Canonical Fresh Allocation -/

/-- Given two equal-length duplicate-free lists `as`, `bs` of ground constants disjoint from a set
`avoid` with matching base types, there exists a base-type-preserving permutation `π` of `GConst`
fixing every element of `avoid` and mapping `as[i] ↦ bs[i]`. -/
theorem exists_perm_fixing_mapping (avoid : Set GConst) :
    ∀ (pairs : List (GConst × GConst)),
      (pairs.map Prod.fst).Nodup →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, p.1.baseType = p.2.baseType ∧ p.1 ∉ avoid ∧ p.2 ∉ avoid) →
      ∃ π : Equiv.Perm GConst,
        IsTypePreserving π ∧
        (∀ g ∈ avoid, π g = g) ∧
        (∀ p ∈ pairs, π p.1 = p.2)
  | [], _, _, _ => ⟨Equiv.refl GConst, fun _ => rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | (a, b) :: rest, hnd₁, hnd₂, hall => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd₁ hnd₂
    obtain ⟨hbt_ab, ha_av, hb_av⟩ := hall (a, b) List.mem_cons_self
    obtain ⟨π₁, hπ₁_tp, hπ₁_fix, hπ₁_map⟩ := exists_perm_fixing_mapping avoid rest
      hnd₁.2 hnd₂.2 (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    let π : Equiv.Perm GConst := π₁.trans (Equiv.swap (π₁ a) b)
    have hbt_swap : (π₁ a).baseType = b.baseType := (hπ₁_tp a).trans hbt_ab
    refine ⟨π, hπ₁_tp.trans (isTypePreserving_swap hbt_swap), fun g hg => ?_, fun p hp => ?_⟩
    · have h1 : π₁ g = g := hπ₁_fix g hg
      have hne1 : g ≠ π₁ a := fun heq => by
        have hga : g = a := π₁.injective (h1.trans heq)
        exact ha_av (hga ▸ hg)
      have hne2 : g ≠ b := fun heq => hb_av (heq ▸ hg)
      simp only [π, Equiv.trans_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simp [π]
      · have h1 : π₁ p.1 = p.2 := hπ₁_map p hp'
        have hne1 : p.2 ≠ π₁ a := fun heq => by
          have hpa : p.1 = a := π₁.injective (h1.trans heq)
          exact hnd₁.1 ⟨p, hp', hpa⟩
        have hne2 : p.2 ≠ b := fun heq => hnd₂.1 ⟨p, hp', heq⟩
        simp only [π, Equiv.trans_apply, h1]
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Strictly upper-bounding index for all ground constants appearing in a configuration list `S`:
every `g` occurring in `S` satisfies `g.idx < nextFreshIdx S`. -/
@[expose] def nextFreshIdx (S : List TimestampedFact) : ℕ :=
  (S.flatMap TimestampedFact.gconsts).foldl (fun m g => max m (g.idx + 1)) 0

/-- Helper: `foldl (fun m g => max m (g.idx + 1)) init l` is at least `init` and exceeds `g.idx`
for every `g ∈ l`. -/
theorem foldl_max_gconst_spec (l : List GConst) (init : ℕ) :
    init ≤ l.foldl (fun m g => max m (g.idx + 1)) init ∧
    ∀ g ∈ l, g.idx < l.foldl (fun m g => max m (g.idx + 1)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have ⟨hinit, hxs⟩ := ih (max init (x.idx + 1))
    refine ⟨(le_max_left _ _).trans hinit, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · have hle : g.idx + 1 ≤ max init (g.idx + 1) := le_max_right _ _
      omega
    · exact hxs g hg'

/-- Every ground constant occurring in `S` has index strictly less than `nextFreshIdx S`. -/
theorem idx_lt_nextFreshIdx {S : List TimestampedFact} {g : GConst}
    (hg : g ∈ Config.gconsts (S : Config)) : g.idx < nextFreshIdx S := by
  rcases hg with ⟨f, hf, hgf⟩
  have hmem : g ∈ S.flatMap TimestampedFact.gconsts :=
    List.mem_flatMap.mpr ⟨f, Multiset.mem_coe.mp hf, hgf⟩
  exact (foldl_max_gconst_spec _ 0).2 g hmem

/-- Canonical fresh-constant substitution: retains `σ` on precondition and time variables, and
deterministically assigns each `v ∈ r.freshFoVars` to
`⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩`. -/
@[expose] def canonFreshSubst (S : List TimestampedFact) (r : InstantaneousRule)
    (σ : GroundSubst) : GroundSubst :=
  ⟨fun v =>
      if r.freshFoVars.contains v then
        .gconst ⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩
      else σ.fo v,
    σ.time⟩

/-- Canonical fresh substitution matches `r` at `S` whenever `σ` does, and agrees with `σ` on all
precondition variables and time variables. -/
theorem matchesRule_canonFreshSubst {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S : List TimestampedFact} {σ : GroundSubst}
    (hm : MatchesRule sig r (S : Config) σ) :
    MatchesRule sig r (S : Config) (canonFreshSubst S r σ) := by
  have hdisj : ∀ v ∈ r.preFoVars, v ∉ r.freshFoVars := by
    intro v hv hvf
    simp only [InstantaneousRule.freshFoVars_eq_filter, List.mem_filter, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hvf
    exact hvf.2 hv
  have hpre_eq : ∀ f ∈ r.precondition sig,
      f.subst (canonFreshSubst S r σ) = f.subst σ := by
    intro f hf
    refine TimestampedFormula.subst_congr (fun v hv => ?_) rfl
    have hv_pre : v ∈ r.preFoVars := by
      simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append, List.mem_cons,
        List.mem_append] at hf
      rcases hf with rfl | hsc | hcons
      · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
      · simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
          List.mem_append]
        exact ⟨f, Or.inl hsc, hv⟩
      · simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
          List.mem_append]
        exact ⟨f, Or.inr hcons, hv⟩
    have hnot : v ∉ r.freshFoVars := hdisj v hv_pre
    simp [canonFreshSubst, hnot]
  rcases hm with ⟨hfo, htime, _, _, hpre, hguards⟩
  refine ⟨fun v hv => ?_, htime, fun v hv => ?_, fun v₁ hv₁ v₂ hv₂ heq => ?_, ?_, hguards⟩
  · have hnot : v ∉ r.freshFoVars := hdisj v hv
    simpa [canonFreshSubst, hnot] using hfo v hv
  · refine ⟨⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩,
      by simp [canonFreshSubst, hv], rfl, fun hmem => ?_⟩
    have hlt := idx_lt_nextFreshIdx hmem
    simp only at hlt
    omega
  · simp only [canonFreshSubst, List.contains_eq_mem, hv₁, hv₂, decide_true, ↓reduceIte,
      GroundTerm.gconst.injEq, GConst.mk.injEq] at heq
    have hidx : r.freshFoVars.idxOf v₁ = r.freshFoVars.idxOf v₂ := by omega
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₁)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₂)
    rw [← h1, ← h2]
    congr 1
  · have hm_eq : (r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) =
        (r.precondition sig).map (TimestampedFormula.subst σ) :=
      List.map_congr_left hpre_eq
    rwa [hm_eq]

/-- **Canonical alignment lemma**: for any instantaneous step `S →_r S'` witnessed by `σ`, the
canonical fresh substitution `canonFreshSubst S r σ` produces a configuration `S'_canon` such that
`S' = Config.mapGConst π S'_canon` for a base-type-preserving permutation `π` fixing `S`. -/
theorem exists_canon_perm_of_stepInst {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S : List TimestampedFact} {S' : Config} (hstep : StepInst sig r (S : Config) S') :
    ∃ (σ : GroundSubst) (π : Equiv.Perm GConst),
      MatchesRule sig r (S : Config) σ ∧
      IsTypePreserving π ∧
      (∀ g ∈ Config.gconsts (S : Config), π g = g) ∧
      let σc := canonFreshSubst S r σ
      let Sc : Config :=
        ((S : Config) - ((r.precondition sig).map (TimestampedFormula.subst σc) : Config)) +
        ((r.postcondition sig).map (TimestampedFormula.subst σc) : Config)
      MatchesRule sig r (S : Config) σc ∧
      S' = Config.mapGConst π Sc := by
  rcases hstep with ⟨σ, hm, rfl⟩
  have hmc := matchesRule_canonFreshSubst hm
  -- Build the list of fresh-constant pairs `(canon_g v, orig_g v)` for `v ∈ r.freshFoVars`.
  have hfresh_nodup : r.freshFoVars.Nodup :=
    (List.nodup_dedup _).filter _
  -- Extract the fresh GConst assigned by `σ` for each `v ∈ r.freshFoVars`.
  let origG (v : FoVar) : GConst :=
    match σ.fo v with
    | .gconst g => g
    | _ => ⟨v.baseType, 0⟩
  let canonG (v : FoVar) : GConst :=
    ⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩
  let pairs : List (GConst × GConst) := r.freshFoVars.map fun v => (canonG v, origG v)
  have horig_spec : ∀ v ∈ r.freshFoVars,
      σ.fo v = .gconst (origG v) ∧ (origG v).baseType = v.baseType ∧
      origG v ∉ Config.gconsts (S : Config) := by
    intro v hv
    obtain ⟨g, hσg, hbt, hnot⟩ := hm.2.2.1 v hv
    have hg : origG v = g := by simp [origG, hσg]
    rw [hg]
    exact ⟨hσg, hbt, hnot⟩
  have hnd₁ : (pairs.map Prod.fst).Nodup := by
    simp only [pairs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun v₁ hv₁ v₂ hv₂ heq => ?_) hfresh_nodup
    have hidx : r.freshFoVars.idxOf v₁ = r.freshFoVars.idxOf v₂ := by
      simp only [canonG, GConst.mk.injEq] at heq; omega
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₁)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₂)
    rw [← h1, ← h2]
    congr 1
  have hnd₂ : (pairs.map Prod.snd).Nodup := by
    simp only [pairs, List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun v₁ hv₁ v₂ hv₂ heq => ?_) hfresh_nodup
    have h1 := (horig_spec v₁ hv₁).1
    have h2 := (horig_spec v₂ hv₂).1
    exact hm.2.2.2.1 v₁ hv₁ v₂ hv₂ (by rw [h1, h2, heq])
  have hall : ∀ p ∈ pairs,
      p.1.baseType = p.2.baseType ∧
      p.1 ∉ Config.gconsts (S : Config) ∧
      p.2 ∉ Config.gconsts (S : Config) := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have ⟨_, hbt, hnot⟩ := horig_spec v hv
    refine ⟨by simp [canonG, hbt], fun hmem => ?_, hnot⟩
    have hlt := idx_lt_nextFreshIdx hmem
    simp only [canonG] at hlt
    omega
  obtain ⟨π, hπ_tp, hπ_fix, hπ_map⟩ :=
    exists_perm_fixing_mapping (Config.gconsts (S : Config)) pairs hnd₁ hnd₂ hall
  refine ⟨σ, π, hm, hπ_tp, hπ_fix, hmc, ?_⟩
  rw [Config.mapGConst_sub_add, Config.mapGConst_eq_self hπ_fix]
  -- Show `(precondition.map (subst σc)).map (mapGConst π) = precondition.map (subst σ)`
  -- and similarly for `postcondition`.
  have hfo_all : ∀ v, (v ∈ r.preFoVars ∨ v ∈ r.postFoVars) →
      ((canonFreshSubst S r σ).fo v).mapGConst π = σ.fo v := by
    intro v hv
    by_cases hvf : v ∈ r.freshFoVars
    · have hpair : (canonG v, origG v) ∈ pairs := List.mem_map_of_mem hvf
      have hmap := hπ_map _ hpair
      have hσv := (horig_spec v hvf).1
      simp only [canonFreshSubst, List.contains_eq_mem, hvf, decide_true, ↓reduceIte,
        GroundTerm.mapGConst_gconst, hσv, GroundTerm.gconst.injEq]
      exact hmap
    · have hpre_v : v ∈ r.preFoVars := by
        rcases hv with h | h
        · exact h
        · by_contra hnot
          exact hvf (List.mem_filter.mpr ⟨h, by simp [hnot]⟩)
      simp only [canonFreshSubst, List.contains_eq_mem, hvf, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      refine GroundTerm.mapGConst_eq_self fun g hg => hπ_fix g ?_
      have hsub : GroundTerm.gconst g ∈ (σ.fo v).subterms :=
        (GroundTerm.mem_gconsts_iff (σ.fo v) g).mp hg
      have ⟨f, hf, hsub_f⟩ := (hm.1 v hpre_v).1
      have hgt : GroundTerm.gconst g ∈ Config.groundTerms (S : Config) := by
        refine ⟨f, hf, ?_⟩
        simp only [TimestampedFact.subterms_eq_atom_subterms, AtomicFact.subterms_eq_flatMap,
          List.mem_flatMap] at hsub_f ⊢
        rcases hsub_f with ⟨b, hb, hvb⟩
        exact ⟨b, hb, GroundTerm.subterms_trans hsub hvb⟩
      exact Config.mem_gconsts_iff_mem_groundTerms.mpr hgt
  have hpre_map :
      Config.mapGConst π
          ((r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config) =
        ((r.precondition sig).map (TimestampedFormula.subst σ) : Config) := by
    simp only [Config.mapGConst_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun f hf => ?_
    rw [Function.comp_apply, TimestampedFact.mapGConst_subst]
    refine TimestampedFormula.subst_congr (fun v hv => hfo_all v (Or.inl ?_)) rfl
    simp only [InstantaneousRule.precondition_eq_cons_append, List.cons_append, List.mem_cons,
      List.mem_append] at hf
    rcases hf with rfl | hsc | hcons
    · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
    · simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
      List.mem_append]
      exact ⟨f, Or.inl hsc, hv⟩
    · simp only [InstantaneousRule.preFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
      List.mem_append]
      exact ⟨f, Or.inr hcons, hv⟩
  have hpost_map :
      Config.mapGConst π
          ((r.postcondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config) =
        ((r.postcondition sig).map (TimestampedFormula.subst σ) : Config) := by
    simp only [Config.mapGConst_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun f hf => ?_
    rw [Function.comp_apply, TimestampedFact.mapGConst_subst]
    refine TimestampedFormula.subst_congr (fun v hv => hfo_all v (Or.inr ?_)) rfl
    simp only [InstantaneousRule.postcondition_eq_cons_append, List.cons_append, List.mem_cons,
      List.mem_append] at hf
    rcases hf with rfl | hsc | hcre
    · simp [InstantaneousRule.timeFormula_eq_mk, AtomicFormula.foVars_eq_flatMap] at hv
    · simp only [InstantaneousRule.postFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
      List.mem_append]
      exact ⟨f, Or.inl hsc, hv⟩
    · simp only [InstantaneousRule.postFoVars_eq_dedup, List.mem_dedup, List.mem_flatMap,
      List.mem_append]
      exact ⟨f, Or.inr hcre, hv⟩
  rw [hpre_map, hpost_map]

/-- One-step instantaneous transition using deterministic canonical fresh allocation. -/
@[expose] def StepInstCanon (sig : PlanningAlphabet) (r : InstantaneousRule)
    (S : List TimestampedFact) (S' : Config) : Prop :=
  ∃ σ, MatchesRule sig r (S : Config) (canonFreshSubst S r σ) ∧
    S' = ((S : Config) -
        ((r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config)) +
      ((r.postcondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) : Config)

/-- Every canonical instantaneous step is a valid instantaneous step. -/
theorem stepInst_of_canon {sig : PlanningAlphabet} {r : InstantaneousRule}
    {S : List TimestampedFact} {S' : Config} (h : StepInstCanon sig r S S') :
    StepInst sig r (S : Config) S' := by
  rcases h with ⟨σ, hm, rfl⟩
  exact ⟨canonFreshSubst S r σ, hm, rfl⟩

/-- One-step timed MSR transition using canonical fresh allocation on instantaneous rules. -/
@[expose] def StepCanon (sig : PlanningAlphabet) : Rule → List TimestampedFact → Config → Prop
  | .tick, S, S' => StepTick sig (S : Config) S'
  | .inst r, S, S' => StepInstCanon sig r S S'

/-- Every canonical step is a valid timed MSR step. -/
theorem step_of_canon {sig : PlanningAlphabet} {r : Rule}
    {S : List TimestampedFact} {S' : Config} (h : StepCanon sig r S S') :
    Step sig r (S : Config) S' := by
  cases r with
  | tick => exact h
  | inst ir => exact stepInst_of_canon h

/-- A canonical trace step records the rule and list representative of the target configuration. -/
@[ext]
structure CanonTraceStep where
  /-- The rule applied in this step. -/
  rule : Rule
  /-- List representative of the resulting configuration. -/
  target : List TimestampedFact

/-- A canonical trace represented with concrete list configurations at each step. -/
@[ext]
structure CanonTrace where
  /-- Initial configuration list. -/
  start : List TimestampedFact
  /-- Sequence of canonical transition steps. -/
  steps : List CanonTraceStep

namespace CanonTrace

/-- Convert a `CanonTrace` to a semantic `Trace`. -/
@[expose] def toTrace (τ : CanonTrace) : Trace :=
  ⟨(τ.start : Config), τ.steps.map fun s => ⟨s.rule, (s.target : Config)⟩⟩

/-- The `i`-th configuration list of a `CanonTrace`. -/
@[expose] def configListAt (τ : CanonTrace) (i : ℕ) : List TimestampedFact :=
  (τ.start :: τ.steps.map CanonTraceStep.target).getD i τ.start

/-- `toTrace.configAt i` equals `(configListAt i : Config)`. -/
theorem toTrace_configAt (τ : CanonTrace) (i : ℕ) :
    τ.toTrace.configAt i = (τ.configListAt i : Config) := by
  unfold toTrace configListAt; simp only [Trace.configAt_eq_getD, Trace.configs_eq_cons_map]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.map_map, Function.comp_def, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_map]
    cases τ.steps[i]? <;> rfl

/-- Validity of a `CanonTrace` using canonical fresh allocation at every step. -/
@[expose] def IsValid (sig : PlanningAlphabet) (R : List Rule) (τ : CanonTrace) : Prop :=
  ∀ (i : ℕ) (hi : i < τ.steps.length),
    (τ.steps[i]).rule ∈ R ∧
    StepCanon sig (τ.steps[i]).rule (τ.configListAt i) ((τ.steps[i]).target : Config)

/-- Every valid `CanonTrace` yields a valid semantic `Trace`. -/
theorem toTrace_isValid {sig : PlanningAlphabet} {R : List Rule} {τ : CanonTrace}
    (h : τ.IsValid sig R) : τ.toTrace.IsValid sig R := by
  intro i hi
  simp only [toTrace, List.length_map] at hi
  have ⟨hr, hs⟩ := h i hi
  simp only [toTrace, List.getElem_map]
  refine ⟨hr, ?_⟩
  rw [show (⟨↑τ.start, τ.steps.map fun s => ⟨s.rule, ↑s.target⟩⟩ : Trace).configAt i =
      (τ.configListAt i : Config) from toTrace_configAt τ i]
  exact step_of_canon hs

end CanonTrace

/-- Recursive $(n, a, b)$-resilience using canonical fresh allocation in both traces and
adversarial update rules. -/
@[expose] def IsResilientCanonTrace (bound : Option ℕ) :
    ℕ → ℕ → ℕ → PlanningScenario → CanonTrace → Prop
  | 0, a, b, A, τ =>
      τ.start = A.initConfig ∧
      τ.IsValid A.alphabet A.systemRules ∧
      τ.toTrace.SatisfiesBound bound ∧
      τ.toTrace.IsCompliant A.alphabet A.critSpec ∧
      IsGoal A.alphabet A.goalSpec τ.toTrace.last ∧
      τ.toTrace.tickCount ≤ a + b
  | n + 1, a, b, A, τ =>
      IsResilientCanonTrace bound 0 a b A τ ∧
      ∀ (i : ℕ) (_hi : i ≤ τ.steps.length) (r : InstantaneousRule),
        r ∈ A.updateRules →
        ∀ (S'list : List TimestampedFact),
          StepInstCanon A.alphabet r (τ.configListAt i) (S'list : Config) →
          Config.SatisfiesBound bound (S'list : Config) →
          let t₀ := Config.globalTime A.alphabet (A.initConfig : Config)
          let tᵢ := Config.globalTime A.alphabet (τ.configListAt i : Config)
          tᵢ - t₀ ≤ a →
          ∃ τ', IsResilientCanonTrace bound n (a - (tᵢ - t₀)) b (A.withInitConfig S'list) τ'

/-- Existence of a canonical $(n, a, b)$-resilient trace. -/
@[expose] def IsResilientCanon (bound : Option ℕ) (n a b : ℕ) (A : PlanningScenario) : Prop :=
  ∃ τ, IsResilientCanonTrace bound n a b A τ

/-- Helper: given any valid semantic trace `τ` starting from `(L : Config)`, construct a valid
`CanonTrace` `τc` starting from `L` with the same rule sequence and a family of
base-type-preserving permutations `πs` mapping `τc.configListAt i` to `τ.configAt i`. -/
theorem exists_canonTrace_equiv {sig : PlanningAlphabet} {R : List Rule}
    {L : List TimestampedFact} {τ : Trace}
    (hstart : τ.start = (L : Config)) (hvalid : τ.IsValid sig R) :
    ∃ (τc : CanonTrace) (πs : ℕ → Equiv.Perm GConst),
      τc.start = L ∧
      τc.steps.map CanonTraceStep.rule = τ.steps.map TraceStep.rule ∧
      τc.IsValid sig R ∧
      (∀ i, IsTypePreserving (πs i)) ∧
      (∀ i ≤ τ.steps.length,
        τ.configAt i = Config.mapGConst (πs i) (τc.configListAt i : Config)) := by
  rcases τ with ⟨S₀, steps⟩
  simp only at hstart
  subst hstart
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨⟨L, []⟩, fun _ => Equiv.refl GConst, rfl, rfl, (fun _ hi => by cases hi),
      fun _ _ => rfl, fun i hi => ?_⟩
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [CanonTrace.configListAt]
  | append_singleton ss lastStep ih =>
    have hcfg_le : ∀ i ≤ ss.length,
        (⟨(L : Config), ss ++ [lastStep]⟩ : Trace).configAt i =
        (⟨(L : Config), ss⟩ : Trace).configAt i := by
      intro i hi
      simp only [Trace.configAt_eq_getD, Trace.configs_eq_cons_map]
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < (ss.map TraceStep.target).length := by simp; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hvalid_pre : (⟨(L : Config), ss⟩ : Trace).IsValid sig R := by
      intro i hi
      simp only at hi
      have hi' : i < (ss ++ [lastStep]).length := by simp; omega
      have ⟨hr, hstep⟩ := hvalid i hi'
      simp only [List.getElem_append_left hi] at hr hstep
      refine ⟨hr, ?_⟩
      rwa [← hcfg_le i (by omega)]
    obtain ⟨τc_pre, πs_pre, hstart_pre, hrule_pre, hval_pre, htp_pre, hcfg_pre⟩ :=
      ih hvalid_pre
    have hlen_pre : τc_pre.steps.length = ss.length := by
      have := congrArg List.length hrule_pre
      simpa using this
    have hlast_idx : ss.length < (ss ++ [lastStep]).length := by simp
    have ⟨hr_last, hstep_last⟩ := hvalid ss.length hlast_idx
    simp only [List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton] at hr_last hstep_last
    rw [hcfg_le ss.length le_rfl, hcfg_pre ss.length le_rfl] at hstep_last
    set π_prev := πs_pre ss.length
    have htp_prev := htp_pre ss.length
    set Sc_prev := τc_pre.configListAt ss.length
    have hstep_back : Step sig lastStep.rule (Sc_prev : Config)
        (Config.mapGConst π_prev.symm lastStep.target) := by
      have h := step_mapGConst htp_prev.symm hstep_last
      rwa [Config.mapGConst_cancel_symm] at h
    have hcanon_last : ∃ (S_next_list : List TimestampedFact) (π_local : Equiv.Perm GConst),
        IsTypePreserving π_local ∧
        StepCanon sig lastStep.rule Sc_prev (S_next_list : Config) ∧
        lastStep.target = Config.mapGConst (π_local.trans π_prev) (S_next_list : Config) := by
      cases hrl : lastStep.rule with
      | tick =>
        rw [hrl] at hstep_back
        let S_t := Config.mapGConst π_prev.symm lastStep.target
        have hSn : (S_t.out : Config) = S_t := Quot.out_eq S_t
        refine ⟨S_t.out, Equiv.refl GConst, fun _ => rfl, ?_, ?_⟩
        · change StepTick sig (Sc_prev : Config) (S_t.out : Config)
          rw [hSn]; exact hstep_back
        · rw [hSn]
          exact (Config.mapGConst_symm_cancel π_prev lastStep.target).symm
      | inst ir =>
        rw [hrl] at hstep_back
        obtain ⟨σ, π_loc, _, htp_loc, _, hmc, heq_loc⟩ :=
          exists_canon_perm_of_stepInst hstep_back
        let σc := canonFreshSubst Sc_prev ir σ
        let Sc_target : Config :=
          ((Sc_prev : Config) -
            ((ir.precondition sig).map (TimestampedFormula.subst σc) : Config)) +
          ((ir.postcondition sig).map (TimestampedFormula.subst σc) : Config)
        have hSn : (Sc_target.out : Config) = Sc_target := Quot.out_eq Sc_target
        refine ⟨Sc_target.out, π_loc, htp_loc, ?_, ?_⟩
        · change StepInstCanon sig ir Sc_prev (Sc_target.out : Config)
          exact ⟨σ, hmc, hSn⟩
        · rw [hSn, ← Config.mapGConst_symm_cancel π_prev lastStep.target, heq_loc,
            Config.mapGConst_comp]
          rfl
    obtain ⟨S_next_list, π_loc, htp_loc, hstep_c, htarget_eq⟩ := hcanon_last
    let τc_new : CanonTrace := ⟨L, τc_pre.steps ++ [⟨lastStep.rule, S_next_list⟩]⟩
    let πs_new (i : ℕ) : Equiv.Perm GConst :=
      if i ≤ ss.length then πs_pre i else π_loc.trans π_prev
    have hcfg_new_le : ∀ i ≤ ss.length,
        τc_new.configListAt i = τc_pre.configListAt i := by
      intro i hi
      unfold CanonTrace.configListAt
      cases i with
      | zero => exact hstart_pre.symm
      | succ j =>
        have hj : j < (τc_pre.steps.map CanonTraceStep.target).length := by simp; omega
        simp [τc_new, hstart_pre, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    refine ⟨τc_new, πs_new, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [τc_new, List.map_append, List.map_singleton]
      rw [hrule_pre]
    · intro i hi
      simp only [τc_new, List.length_append, List.length_singleton] at hi
      by_cases hil : i < τc_pre.steps.length
      · have ⟨hr_i, hs_i⟩ := hval_pre i hil
        simp only [τc_new, List.getElem_append_left hil]
        rw [hcfg_new_le i (by omega)]
        exact ⟨hr_i, hs_i⟩
      · have hieq : i = τc_pre.steps.length := by omega
        subst hieq
        simp only [τc_new, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        rw [hcfg_new_le τc_pre.steps.length (by omega), hlen_pre]
        exact ⟨hr_last, hstep_c⟩
    · intro i
      dsimp only [πs_new]
      split_ifs
      · exact htp_pre i
      · exact htp_loc.trans htp_prev
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i ≤ ss.length
      · rw [hcfg_le i hil, hcfg_pre i hil, hcfg_new_le i hil]
        simp [πs_new, hil]
      · have hieq : i = ss.length + 1 := by omega
        subst hieq
        have hlt : ss.length < (ss ++ [lastStep]).length := by simp
        rw [Trace.configAt_succ _ hlt]
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
          πs_new, show ¬ (ss.length + 1 ≤ ss.length) by omega, ↓reduceIte]
        have hcl : τc_new.configListAt (ss.length + 1) = S_next_list := by
          unfold CanonTrace.configListAt
          simp only [τc_new, List.map_append, List.map_singleton, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ]
          have hlen_map : (τc_pre.steps.map CanonTraceStep.target).length = ss.length := by
            simp [hlen_pre]
          rw [List.getElem?_append_right (by omega), hlen_map, Nat.sub_self]
          rfl
        rw [hcl]
        exact htarget_eq

private theorem tickCount_eq_of_map_rule {τc : CanonTrace} {τ : Trace}
    (hrule : τc.steps.map CanonTraceStep.rule = τ.steps.map TraceStep.rule) :
    τc.toTrace.tickCount = τ.tickCount := by
  have h1 : ∀ {α : Type} (l : List α) (f : α → Rule),
      l.countP (fun x => match f x with | .tick => true | .inst _ => false) =
      (l.map f).countP (fun r => match r with | .tick => true | .inst _ => false) := by
    intro α l f
    rw [List.countP_map]
    rfl
  unfold CanonTrace.toTrace; simp only [Trace.tickCount_eq_countP]
  rw [List.countP_map]
  change τc.steps.countP
      (fun x => match x.rule with | .tick => true | .inst _ => false) =
    τ.steps.countP (fun x => match x.rule with | .tick => true | .inst _ => false)
  rw [h1 τc.steps CanonTraceStep.rule, hrule, ← h1 τ.steps TraceStep.rule]

/-- **Exact equivalence between canonical and general $(n, a, b)$-resilience**:
restricting fresh ground-constant instantiation to `canonFreshSubst` (in both system traces and
adversarial update steps) does not change $(n, a, b)$-resilience for any planning scenario `A`. -/
theorem isResilientCanon_iff_isResilientOpt {bound : Option ℕ} {n a b : ℕ}
    {A : PlanningScenario} :
    IsResilientCanon bound n a b A ↔ IsResilientOpt bound n a b A := by
  induction n generalizing a A with
  | zero =>
    constructor
    · rintro ⟨τc, hτc⟩
      rw [IsResilientCanonTrace] at hτc
      rcases hτc with ⟨hstart, hval, hbd, hcomp, hgoal, hticks⟩
      refine ⟨τc.toTrace, ?_⟩
      rw [isResilientTraceOpt_zero_iff]
      exact ⟨by simp [CanonTrace.toTrace, hstart], τc.toTrace_isValid hval, hbd, hcomp, hgoal,
        hticks⟩
    · rintro ⟨τ, hτ⟩
      rw [isResilientTraceOpt_zero_iff] at hτ
      rcases hτ with ⟨hstart, hval, hbd, hcomp, hgoal, hticks⟩
      obtain ⟨τc, πs, hstart_c, hrule_c, hval_c, htp, hcfg⟩ :=
        exists_canonTrace_equiv hstart hval
      have hlen_c : τc.steps.length = τ.steps.length := by
        have := congrArg List.length hrule_c; simpa using this
      refine ⟨τc, ?_⟩
      rw [IsResilientCanonTrace]
      refine ⟨hstart_c, hval_c, ?_, ?_, ?_, ?_⟩
      · intro S hS
        obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
        simp only [CanonTrace.toTrace, List.length_map] at hi
        rw [CanonTrace.toTrace_configAt]
        have hi' : i ≤ τ.steps.length := by omega
        have hbd_i := hbd _ (Trace.configAt_mem_configs τ hi')
        rw [hcfg i hi'] at hbd_i
        exact (Config.satisfiesBound_mapGConst_iff (πs i) bound _).mp hbd_i
      · intro S hS hc
        obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
        simp only [CanonTrace.toTrace, List.length_map] at hi
        rw [CanonTrace.toTrace_configAt] at hc
        have hi' : i ≤ τ.steps.length := by omega
        have hc' : IsCritical A.alphabet A.critSpec (τ.configAt i) := by
          rw [hcfg i hi']
          exact (isCritical_mapGConst_iff (htp i)).mpr hc
        exact hcomp _ (Trace.configAt_mem_configs τ hi') hc'
      · rw [Trace.last_eq_configAt] at hgoal ⊢
        have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
        rw [hlen_to, CanonTrace.toTrace_configAt, hlen_c]
        rw [hcfg τ.steps.length le_rfl] at hgoal
        exact (isGoal_mapGConst_iff (htp τ.steps.length)).mp hgoal
      · rw [tickCount_eq_of_map_rule hrule_c]
        exact hticks
  | succ n ih =>
    constructor
    · rintro ⟨τc, hτc⟩
      rw [IsResilientCanonTrace] at hτc
      rcases hτc with ⟨h0, hupd⟩
      rw [IsResilientCanonTrace] at h0
      rcases h0 with ⟨hstart, hval, hbd, hcomp, hgoal, hticks⟩
      refine ⟨τc.toTrace, ?_⟩
      rw [isResilientTraceOpt_succ_iff]
      refine ⟨?_, fun i hi r hr S' hstep hS'bd hd => ?_⟩
      · rw [isResilientTraceOpt_zero_iff]
        exact ⟨by simp [CanonTrace.toTrace, hstart], τc.toTrace_isValid hval, hbd, hcomp, hgoal,
          hticks⟩
      · simp only [CanonTrace.toTrace, List.length_map] at hi
        rw [CanonTrace.toTrace_configAt] at hstep hd ⊢
        obtain ⟨σ, π, _, hπ_tp, _, hmc, heq_S'⟩ := exists_canon_perm_of_stepInst hstep
        let σc := canonFreshSubst (τc.configListAt i) r σ
        let Sc : Config :=
          ((τc.configListAt i : Config) -
            ((r.precondition A.alphabet).map (TimestampedFormula.subst σc) : Config)) +
          ((r.postcondition A.alphabet).map (TimestampedFormula.subst σc) : Config)
        have hSc_list : (Sc.out : Config) = Sc := Quot.out_eq Sc
        have hstep_c : StepInstCanon A.alphabet r (τc.configListAt i) (Sc.out : Config) :=
          ⟨σ, hmc, hSc_list⟩
        have hSc_bd : Config.SatisfiesBound bound (Sc.out : Config) := by
          have h1 : S' = Config.mapGConst π (Sc.out : Config) := by
            rw [heq_S', hSc_list]
          rw [h1] at hS'bd
          exact (Config.satisfiesBound_mapGConst_iff π bound _).mp hS'bd
        obtain ⟨τc', hτc'⟩ := hupd i hi r hr Sc.out hstep_c hSc_bd hd
        have hres_c : IsResilientOpt bound n
            (a - (Config.globalTime A.alphabet (τc.configListAt i : Config) -
              Config.globalTime A.alphabet (A.initConfig : Config))) b
            (A.withInitConfig Sc.out) :=
          ih.mp ⟨τc', hτc'⟩
        have hres_img := (isResilientOpt_mapGConst_iff hπ_tp (A := A) (L := Sc.out)).mpr hres_c
        obtain ⟨τ', hτ'⟩ := hres_img
        refine ⟨Sc.out.map (TimestampedFact.mapGConst π), ?_, τ', hτ'⟩
        rw [← Config.mapGConst_coe, hSc_list, ← heq_S']
    · rintro ⟨τ, hτ⟩
      rw [isResilientTraceOpt_succ_iff] at hτ
      rcases hτ with ⟨h0, hupd⟩
      rw [isResilientTraceOpt_zero_iff] at h0
      rcases h0 with ⟨hstart, hval, hbd, hcomp, hgoal, hticks⟩
      obtain ⟨τc, πs, hstart_c, hrule_c, hval_c, htp, hcfg⟩ :=
        exists_canonTrace_equiv hstart hval
      have hlen_c : τc.steps.length = τ.steps.length := by
        have := congrArg List.length hrule_c; simpa using this
      refine ⟨τc, ?_⟩
      rw [IsResilientCanonTrace]
      refine ⟨?_, fun i hi r hr S'list hstep_c hS'bd hd => ?_⟩
      · rw [IsResilientCanonTrace]
        refine ⟨hstart_c, hval_c, ?_, ?_, ?_, ?_⟩
        · intro S hS
          obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
          simp only [CanonTrace.toTrace, List.length_map] at hi
          rw [CanonTrace.toTrace_configAt]
          have hi' : i ≤ τ.steps.length := by omega
          have hbd_i := hbd _ (Trace.configAt_mem_configs τ hi')
          rw [hcfg i hi'] at hbd_i
          exact (Config.satisfiesBound_mapGConst_iff (πs i) bound _).mp hbd_i
        · intro S hS hc
          obtain ⟨i, hi, rfl⟩ := (Trace.mem_configs_iff τc.toTrace S).mp hS
          simp only [CanonTrace.toTrace, List.length_map] at hi
          rw [CanonTrace.toTrace_configAt] at hc
          have hi' : i ≤ τ.steps.length := by omega
          have hc' : IsCritical A.alphabet A.critSpec (τ.configAt i) := by
            rw [hcfg i hi']
            exact (isCritical_mapGConst_iff (htp i)).mpr hc
          exact hcomp _ (Trace.configAt_mem_configs τ hi') hc'
        · rw [Trace.last_eq_configAt] at hgoal ⊢
          have hlen_to : τc.toTrace.steps.length = τc.steps.length := List.length_map ..
          rw [hlen_to, CanonTrace.toTrace_configAt, hlen_c]
          rw [hcfg τ.steps.length le_rfl] at hgoal
          exact (isGoal_mapGConst_iff (htp τ.steps.length)).mp hgoal
        · rw [tickCount_eq_of_map_rule hrule_c]
          exact hticks
      · have hi' : i ≤ τ.steps.length := by omega
        have hstep_img : StepInst A.alphabet r (τ.configAt i)
            (Config.mapGConst (πs i) (S'list : Config)) := by
          rw [hcfg i hi']
          exact stepInst_mapGConst (htp i) (stepInst_of_canon hstep_c)
        have hbd_img : Config.SatisfiesBound bound (Config.mapGConst (πs i) (S'list : Config)) :=
          (Config.satisfiesBound_mapGConst_iff (πs i) bound _).mpr hS'bd
        have hgt_eq : Config.globalTime A.alphabet (τ.configAt i) =
            Config.globalTime A.alphabet (τc.configListAt i : Config) := by
          rw [hcfg i hi', Config.globalTime_mapGConst]
        obtain ⟨S'rep, hS'rep, τ', hτ'⟩ :=
          hupd i hi' r hr _ hstep_img hbd_img (by rwa [hgt_eq])
        have hres_img : IsResilientOpt bound n
            (a - (Config.globalTime A.alphabet (τc.configListAt i : Config) -
              Config.globalTime A.alphabet (A.initConfig : Config))) b
            (A.withInitConfig (S'list.map (TimestampedFact.mapGConst (πs i)))) := by
          refine ⟨τ', ?_⟩
          rw [← hgt_eq]
          exact (isResilientTraceOpt_congr_init (by rw [← Config.mapGConst_coe, ← hS'rep])).mp hτ'
        have hres_orig :=
          (isResilientOpt_mapGConst_iff (htp i) (A := A) (L := S'list)).mp hres_img
        exact ih.mpr hres_orig

/-! ### Semantic Projection and Characterization API -/

/-- Fold representation of `nextFreshIdx`. -/
theorem nextFreshIdx_eq_foldl (S : List TimestampedFact) :
    nextFreshIdx S =
      (S.flatMap TimestampedFact.gconsts).foldl (fun m g => max m (g.idx + 1)) 0 := rfl

/-- First-order substitution component of `canonFreshSubst`. -/
theorem canonFreshSubst_fo (S : List TimestampedFact) (r : InstantaneousRule)
    (σ : GroundSubst) (v : FoVar) :
    (canonFreshSubst S r σ).fo v =
      if r.freshFoVars.contains v then
        .gconst ⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩
      else σ.fo v := rfl

/-- Time substitution component of `canonFreshSubst`. -/
theorem canonFreshSubst_time (S : List TimestampedFact) (r : InstantaneousRule)
    (σ : GroundSubst) :
    (canonFreshSubst S r σ).time = σ.time := rfl

/-- Structure expansion of `canonFreshSubst`. -/
theorem canonFreshSubst_eq_mk (S : List TimestampedFact) (r : InstantaneousRule)
    (σ : GroundSubst) :
    canonFreshSubst S r σ =
      { fo := fun v =>
          if r.freshFoVars.contains v then
            GroundTerm.gconst ⟨v.baseType, nextFreshIdx S + r.freshFoVars.idxOf v⟩
          else σ.fo v
        time := σ.time } := rfl

/-- Characterization of `StepInstCanon`. -/
theorem stepInstCanon_iff (sig : PlanningAlphabet) (r : InstantaneousRule)
    (S : List TimestampedFact) (S' : Config) :
    StepInstCanon sig r S S' ↔
      ∃ σ, MatchesRule sig r (S : Config) (canonFreshSubst S r σ) ∧
        S' = ((S : Config) -
            ((r.precondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) :
              Config)) +
          ((r.postcondition sig).map (TimestampedFormula.subst (canonFreshSubst S r σ)) :
            Config) := Iff.rfl

namespace CanonTrace

/-- Start configuration of `CanonTrace.toTrace`. -/
theorem toTrace_start (τ : CanonTrace) : τ.toTrace.start = (τ.start : Config) := rfl

/-- Step list of `CanonTrace.toTrace`. -/
theorem toTrace_steps (τ : CanonTrace) :
    τ.toTrace.steps = τ.steps.map fun s => ⟨s.rule, (s.target : Config)⟩ := rfl

/-- Constructor form of `CanonTrace.toTrace`. -/
theorem toTrace_eq_mk (τ : CanonTrace) :
    τ.toTrace = ⟨(τ.start : Config), τ.steps.map fun s => ⟨s.rule, (s.target : Config)⟩⟩ := rfl

/-- Expansion of `CanonTrace.configListAt`. -/
theorem configListAt_eq_getD (τ : CanonTrace) (i : ℕ) :
    τ.configListAt i = (τ.start :: τ.steps.map CanonTraceStep.target).getD i τ.start := rfl

end CanonTrace

/-- Base case (`n = 0`) characterization of `IsResilientCanonTrace`. -/
theorem isResilientCanonTrace_zero_iff (bound : Option ℕ) (a b : ℕ) (A : PlanningScenario)
    (τ : CanonTrace) :
    IsResilientCanonTrace bound 0 a b A τ ↔
      τ.start = A.initConfig ∧
      τ.IsValid A.alphabet A.systemRules ∧
      τ.toTrace.SatisfiesBound bound ∧
      τ.toTrace.IsCompliant A.alphabet A.critSpec ∧
      IsGoal A.alphabet A.goalSpec τ.toTrace.last ∧
      τ.toTrace.tickCount ≤ a + b := by
  rw [IsResilientCanonTrace]

/-- Inductive step (`n + 1`) characterization of `IsResilientCanonTrace`. -/
theorem isResilientCanonTrace_succ_iff (bound : Option ℕ) (n a b : ℕ) (A : PlanningScenario)
    (τ : CanonTrace) :
    IsResilientCanonTrace bound (n + 1) a b A τ ↔
      IsResilientCanonTrace bound 0 a b A τ ∧
      ∀ (i : ℕ) (_hi : i ≤ τ.steps.length) (r : InstantaneousRule),
        r ∈ A.updateRules →
        ∀ (S'list : List TimestampedFact),
          StepInstCanon A.alphabet r (τ.configListAt i) (S'list : Config) →
          Config.SatisfiesBound bound (S'list : Config) →
          let t₀ := Config.globalTime A.alphabet (A.initConfig : Config)
          let tᵢ := Config.globalTime A.alphabet (τ.configListAt i : Config)
          tᵢ - t₀ ≤ a →
          ∃ τ', IsResilientCanonTrace bound n (a - (tᵢ - t₀)) b (A.withInitConfig S'list) τ' := by
  conv_lhs => rw [IsResilientCanonTrace]

/-- Characterization of `IsResilientCanon`. -/
theorem isResilientCanon_iff (bound : Option ℕ) (n a b : ℕ) (A : PlanningScenario) :
    IsResilientCanon bound n a b A ↔ ∃ τ, IsResilientCanonTrace bound n a b A τ := Iff.rfl

end Papers.arxiv_2401_05585
