module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2407_00220.ReflectionPrinciple

/-!
# Counterexamples for Statement Discrepancies

This module constructs compiling counterexamples on finite-stage factor systems, targets, and
simply typed λ-terms satisfying all standing assumptions of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`),
documenting three statement discrepancies whose repaired forms are proved in
`FunctionSpaceLimits.lean`, `Judgements.lean`, and `ReflectionPrinciple.lean`.

## Main declarations

- `binSeqStage`, `instInverseSystemBinSeq`, `binSeqFactorSystem`, `stepSeq`,
  `delayedBinSeqFactorTarget`, `delayedBinSeq_isExtensional`, `delayedBinSeq_isComplete`,
  `delayedBinSeq_not_isMaximal`, `dFun_delayedBinSeq_not_isComplete`,
  `eqcondprop_completeness_counterexample`: a standard, stable, inverse factor system of finite
  binary sequences `Fin j.1 → Bool` and a complete, extensional (non-maximal) `FactorTarget` over
  `atTopPotentialFilter ℕ+` whose function space `[ℕ →_D N]` fails `IsComplete` despite
  `ConditionD`.
- `redexTerm`, `redexHasType`, `redex_isCore_ctxArr`, `redex_not_inCoreFragment`,
  `redex_hasState_isEmpty`, `coreFragment_iff_counterexample`, `rootOnlyTerm`, `rootOnlyHasType`,
  `rootOnlyCounterexample`: a non-β-normal redex `(λ x₁ : nat → nat. x₁ x₀) (λ x₁ : nat. x₁)`
  satisfying `Γ → ρ ∈ Typᶜ` that lies outside `HasType.InCoreFragment` and admits zero `HasState`
  derivations in every index model, together with a closed β-normal counterexample to the forward
  implication under a root-context-only reading.
- `natId_inCoreFragment`, `id_funDefinedSet_eq`, `id_funDefinedSet_not_mem_atTopPotentialFilter`,
  `abstraction_limit_eval_counterexample`: on the standard limit `⟦nat⟧ = ℕ`, the identity map
  `id : ℕ → ℕ` arising from the closed core-fragment term `() ⊢ λ x₀ : nat. x₀ : nat → nat` has
  defined-stage set `{p : ℕ+ × ℕ+ | p.1 ≤ p.2}`, which does not belong to
  `atTopPotentialFilter (ℕ+ × ℕ+)` even though `Filter.atTop` satisfies both `(Filter)` and
  `ConditionD`.

## Source correspondence

- Proposition `\label{eqcondprop}` (Section 2.5, lines 660–686 of `ReflPotInf.tex`):
  `binSeqFactorSystem`, `delayedBinSeqFactorTarget`, `delayedBinSeq_isExtensional`,
  `delayedBinSeq_isComplete`, `dFun_delayedBinSeq_not_isComplete`,
  `eqcondprop_completeness_counterexample`.
- Unlabelled core-fragment lemma (Section 3.1, lines 736–755 of `ReflPotInf.tex`):
  `redexTerm`, `redexHasType`, `redex_isCore_ctxArr`, `redex_not_inCoreFragment`,
  `redex_hasState_isEmpty`, `coreFragment_iff_counterexample`, `rootOnlyCounterexample`.
- Limit term evaluation on λ-abstraction (Section 3.3, lines 805–812 of `ReflPotInf.tex`):
  `natId_inCoreFragment`, `id_funDefinedSet_eq`, `id_funDefinedSet_not_mem_atTopPotentialFilter`,
  `abstraction_limit_eval_counterexample`.

## Formalization Notes

1. **Proposition `\label{eqcondprop}` (`ReflPotInf.tex` lines 660–686, `arXiv:2407.00220v1`)**:
   Completeness of `N` over `N_J` under `ConditionD` does not by itself imply completeness of
   `[M →_D N]` over `[M_I → N_J]`, because pointwise limit elements `f(a)` only satisfy
   `Ext(f(a)) ~ β_a` rather than `β_a ⊆ Ext(f(a))`, so the candidate function `f` need not have
   `I_f ∈ D(I × J)` unless `N` is also maximal (`dFun_isComplete` in `FunctionSpaceLimits.lean`).
2. **Unlabelled Lemma in Section 3.1 (`ReflPotInf.tex` line 745, `arXiv:2407.00220v1`)**:
   A non-β-normal typed term `Γ ⊢ r : ρ` can satisfy `Γ → ρ ∈ Typᶜ` while binding a non-core
   variable `x₁ : nat → nat` inside a β-redex and admitting no state judgements; equivalence with
   `Γ → ρ ∈ Typᶜ` holds for β-normal terms
   (`HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal` in `Judgements.lean`).
3. **Limit evaluation of λ-abstraction in Section 3.3 (`ReflPotInf.tex` lines 805–812,
   `arXiv:2407.00220v1`)**: Membership of `B ↦ ⟦r⟧_{A.B}` in `[⟦ρ⟧ →_D ⟦σ⟧]` requires a filter
   hypothesis stronger than `(Filter)` and `ConditionD` alone, witnessed by `id : ℕ → ℕ` over
   `Filter.atTop` on `ℕ+ × ℕ+`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe v

/-! ### Discrepancy 1: Completeness of `[M →_D N]` Without Maximality of `N` -/

/-- Agreement between `atTopPotentialFilter ℕ+` and `natTailFilter`. -/
theorem atTopPotentialFilter_pnat_eq : atTopPotentialFilter ℕ+ = natTailFilter :=
  rfl

/-- Product `Filter.atTop` potential filter on `ℕ+ × ℕ+`. -/
abbrev atTopProdPNatFilter : PotentialFilter (ℕ+ × ℕ+) :=
  @atTopPotentialFilter (ℕ+ × ℕ+) _
    (funSpaceIndex_nonempty ℕ+ ℕ+) (funSpaceIndex_isDirected ℕ+ ℕ+)

/-- Stage carrier `Seq^∞_j = (Fin j.1 → Bool)` of finite binary sequences for `j ∈ ℕ+`. -/
abbrev binSeqStage (j : ℕ+) : Type := Fin j.1 → Bool

/-- Prefix restriction `proj_{j', j} : (Fin j'.1 → Bool) → (Fin j.1 → Bool)` on finite binary
sequences for `j ≤ j'`. -/
def binSeqProj ⦃j j' : ℕ+⦄ (h : j ≤ j') (s : Fin j'.1 → Bool) : Fin j.1 → Bool :=
  fun t ↦ s (natEmb h t)

@[simp]
theorem binSeqProj_apply {j j' : ℕ+} (h : j ≤ j') (s : Fin j'.1 → Bool) (t : Fin j.1) :
    binSeqProj h s t = s (natEmb h t) := rfl

/-- Zero-padding (`false`-padding) embedding `(Fin j.1 → Bool) → (Fin j'.1 → Bool)` on finite
binary sequences for `j ≤ j'`. -/
def binSeqEmb {j j' : ℕ+} (_ : j ≤ j') (s : Fin j.1 → Bool) : Fin j'.1 → Bool :=
  fun t ↦ if ht : t.1 < j.1 then s ⟨t.1, ht⟩ else false

@[simp]
theorem binSeqEmb_apply {j j' : ℕ+} (h : j ≤ j') (s : Fin j.1 → Bool) (t : Fin j'.1) :
    binSeqEmb h s t = if ht : t.1 < j.1 then s ⟨t.1, ht⟩ else false := rfl

/-- Prefix restriction `binSeqProj h` is a left inverse to `false`-padding `binSeqEmb h`. -/
theorem binSeqProj_binSeqEmb {j j' : ℕ+} (h : j ≤ j') (s : Fin j.1 → Bool) :
    binSeqProj h (binSeqEmb h s) = s := by
  funext t; simp [t.2]

/-- Identity law for `binSeqEmb` at `j ≤ j`. -/
theorem binSeqEmb_refl (j : ℕ+) (s : Fin j.1 → Bool) :
    binSeqEmb (le_refl j) s = s := by
  funext t; simp [t.2]

/-- Functoriality of `binSeqEmb` across `j ≤ j' ≤ j''`. -/
theorem binSeqEmb_trans {j j' j'' : ℕ+} (h₁ : j ≤ j') (h₂ : j' ≤ j'')
    (s : Fin j.1 → Bool) :
    binSeqEmb h₂ (binSeqEmb h₁ s) = binSeqEmb (le_trans h₁ h₂) s := by
  funext t
  have hj : j.1 ≤ j'.1 := h₁
  by_cases ht : t.1 < j.1
  · simp [ht, lt_of_lt_of_le ht hj]
  · by_cases ht' : t.1 < j'.1 <;> simp [ht, ht']

/-- `(binSeqStage, binSeqProj)` forms a Mathlib `InverseSystem` over `ℕ+`. -/
instance instInverseSystemBinSeq : _root_.InverseSystem (F := binSeqStage) binSeqProj where
  map_self := fun _ s ↦ funext fun _ ↦ congrArg s (Fin.ext rfl)
  map_map := fun ⦃_ _ _⦄ _ _ s ↦ funext fun _ ↦ congrArg s (Fin.ext rfl)

/-- `false`-padding maps `binSeqEmb` as `≍`-embeddings on
`inverseToSystem binSeqStage binSeqProj`. -/
def binSeqCompEmb : CompEmb (inverseToSystem binSeqStage binSeqProj) where
  emb h := binSeqEmb h
  map_consistent h _ _ hab :=
    (inverseSystem_isStandard binSeqStage binSeqProj).consistent_iff_eq.mpr
      (congrArg (binSeqEmb h)
        ((inverseSystem_isStandard binSeqStage binSeqProj).consistent_iff_eq.mp hab))
  emb_refl j s := by
    rw [binSeqEmb_refl]
    exact (inverseToSystem binSeqStage binSeqProj).consistent_refl s
  emb_trans h₁ h₂ s := by
    rw [binSeqEmb_trans]
    exact (inverseToSystem binSeqStage binSeqProj).consistent_refl _

@[simp]
theorem binSeqCompEmb_emb {j j' : ℕ+} (h : j ≤ j') (s : Fin j.1 → Bool) :
    binSeqCompEmb.emb h s = binSeqEmb h s := rfl

/-- `(binSeqEmb, binSeqProj)` forms a `≍`-embedding-projection pair on
`inverseToSystem binSeqStage binSeqProj`. -/
theorem binSeq_emb_proj_pair :
    CompEmbProjPair binSeqCompEmb (inverseToCompProj binSeqStage binSeqProj) := by
  intro _ _ h s
  rw [binSeqCompEmb_emb, inverseToCompProj_proj, binSeqProj_binSeqEmb]
  exact (inverseToSystem binSeqStage binSeqProj).consistent_refl s

/-- Inverse factor system of finite binary sequences `(Fin j.1 → Bool)_{j ∈ ℕ+}`. -/
@[reducible]
noncomputable def binSeqFactorSystem : FactorSystem ℕ+ :=
  inverseFactorSystemOfInverseSystem binSeqStage binSeqProj binSeqCompEmb binSeq_emb_proj_pair

/-- Every stage carrier `Fin j.1 → Bool` of `binSeqFactorSystem` is finite. -/
theorem binSeqFactorSystem_carrier_finite (j : ℕ+) :
    Finite (binSeqFactorSystem.carrier j) := inferInstance

/-- Predecessor relation of `binSeqFactorSystem`: `s' ↦ s` iff `binSeqProj h s' = s`. -/
theorem binSeqFactorSystem_pmap_iff {j' j : ℕ+} (h : j ≤ j')
    (s' : binSeqFactorSystem.carrier j') (s : binSeqFactorSystem.carrier j) :
    binSeqFactorSystem.pmap h s' s ↔ binSeqProj h s' = s := Iff.rfl

/-- `binSeqFactorSystem` is an inverse factor system. -/
theorem binSeqFactorSystem_isInverse :
    IsInverse binSeqFactorSystem.toPrefactorWithProj :=
  inverseFactorSystemOfInverseSystem_isInverse binSeqStage binSeqProj _ _

/-- `binSeqFactorSystem` satisfies standardness `(Fun)`. -/
theorem binSeqFactorSystem_isStandard :
    binSeqFactorSystem.toSystem.IsStandard :=
  inverseFactorSystemOfInverseSystem_isStandard binSeqStage binSeqProj _ _

/-- `binSeqFactorSystem` satisfies stability `(Stab)`. -/
theorem binSeqFactorSystem_isStable :
    binSeqFactorSystem.toSystem.IsStable :=
  binSeqFactorSystem_isStandard.isStable

/-- Eventually-`true` sequence `stepSeq n : ℕ → Bool` turning `true` from index `n` onward. -/
def stepSeq (n : ℕ) : ℕ → Bool := fun t ↦ decide (n ≤ t)

@[simp]
theorem stepSeq_apply (n t : ℕ) : stepSeq n t = decide (n ≤ t) := rfl

/-- Distinct threshold indices produce distinct sequences `stepSeq n`. -/
theorem stepSeq_injective : Function.Injective stepSeq := by
  intro m n h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := congr_fun h m
    simp [Nat.not_le.mpr hlt] at hm
  · have hn := congr_fun h n
    simp [Nat.not_le.mpr hgt] at hn

/-- `false`-padding stage-to-carrier embedding `(Fin j.1 → Bool) → (ℕ → Bool)`. -/
def binSeqTargetEmb (j : ℕ+) (s : Fin j.1 → Bool) : ℕ → Bool :=
  fun t ↦ if ht : t < j.1 then s ⟨t, ht⟩ else false

@[simp]
theorem binSeqTargetEmb_apply (j : ℕ+) (s : Fin j.1 → Bool) (t : ℕ) :
    binSeqTargetEmb j s t = if ht : t < j.1 then s ⟨t, ht⟩ else false := rfl

/-- Prefix restriction carrier-to-stage projection `(ℕ → Bool) → (Fin j.1 → Bool)`. -/
def binSeqTargetProj (j : ℕ+) (α : ℕ → Bool) : Fin j.1 → Bool :=
  fun t ↦ α t.1

@[simp]
theorem binSeqTargetProj_apply (j : ℕ+) (α : ℕ → Bool) (t : Fin j.1) :
    binSeqTargetProj j α t = α t.1 := rfl

/-- No `false`-padded stage sequence `binSeqTargetEmb j s` equals any eventually-`true` sequence
`stepSeq n`. -/
theorem binSeqTargetEmb_ne_stepSeq (j : ℕ+) (s : Fin j.1 → Bool) (n : ℕ) :
    binSeqTargetEmb j s ≠ stepSeq n := by
  intro h
  have eval_at := congr_fun h (max j.1 n)
  simp [Nat.not_lt.mpr (le_max_left j.1 n), le_max_right j.1 n] at eval_at

/-- Delayed target predecessor relation on `ℕ → Bool` over `binSeqFactorSystem`: `α ↦ s` at stage
`j` holds iff `s` is the length-`j` prefix of `α` and, whenever `α = stepSeq n`, `n + 1 ≤ j.1`. -/
def delayedBinSeqPmap (α : ℕ → Bool) (j : ℕ+) (s : Fin j.1 → Bool) : Prop :=
  (∀ n : ℕ, α = stepSeq n → n + 1 ≤ j.1) ∧ s = binSeqTargetProj j α

@[simp]
theorem delayedBinSeqPmap_iff (α : ℕ → Bool) (j : ℕ+) (s : Fin j.1 → Bool) :
    delayedBinSeqPmap α j s ↔
      (∀ n : ℕ, α = stepSeq n → n + 1 ≤ j.1) ∧ s = binSeqTargetProj j α := Iff.rfl

/-- `(ℕ → Bool, delayedBinSeqPmap)` as a `PrefactorTarget` for `binSeqFactorSystem` over
`atTopPotentialFilter ℕ+`. -/
@[reducible]
def delayedBinSeqPrefactorTarget :
    PrefactorTarget binSeqFactorSystem.toPrefactorSystem (atTopPotentialFilter ℕ+) where
  carrier := ℕ → Bool
  pmap := delayedBinSeqPmap
  definedSet_mem α := by
    classical
    by_cases h : ∃ n : ℕ, α = stepSeq n
    · obtain ⟨n₀, rfl⟩ := h
      refine (atTopPotentialFilter ℕ+).mem_of_superset
        ((atTopPotentialFilter ℕ+).ici_mem ⟨n₀ + 1, Nat.succ_pos n₀⟩) fun j hj ↦
        ⟨binSeqTargetProj j (stepSeq n₀), fun n hn ↦ stepSeq_injective hn ▸ hj, rfl⟩
    · refine (atTopPotentialFilter ℕ+).mem_of_superset
        ((atTopPotentialFilter ℕ+).ici_mem ⟨1, Nat.zero_lt_one⟩) fun j _ ↦
        ⟨binSeqTargetProj j α, fun n hn ↦ False.elim (h ⟨n, hn⟩), rfl⟩
  pmap_of_pmap {_ _ _} h {_ _} hs' hs := by
    rw [binSeqFactorSystem_pmap_iff, hs'.2, hs.2]; funext t; simp

/-- `(ℕ → Bool, delayedBinSeqPmap)` equipped with `binSeqTargetEmb` and `binSeqTargetProj` as a
`FactorTarget` for `binSeqFactorSystem` over `atTopPotentialFilter ℕ+`. -/
@[reducible]
def delayedBinSeqFactorTarget :
    FactorTarget binSeqFactorSystem (atTopPotentialFilter ℕ+) where
  toPrefactorTarget := delayedBinSeqPrefactorTarget
  Emb := binSeqTargetEmb
  Proj := binSeqTargetProj
  Emb_consistent hab := congrArg _ ((binSeqFactorSystem_isStandard.consistent_iff_eq).mp hab)
  Emb_emb {j j'} h s := by
    funext t
    have hj : j.1 ≤ j'.1 := h
    by_cases ht : t < j.1
    · simp [ht, lt_of_lt_of_le ht hj]
    · by_cases ht' : t < j'.1 <;> simp [ht, ht']
  pmap_Emb {j' j} h {s' s} hp := by
    rw [binSeqFactorSystem_pmap_iff] at hp
    refine ⟨fun n hn ↦ False.elim (binSeqTargetEmb_ne_stepSeq j' s' n hn), ?_⟩
    rw [← hp]
    funext t
    have ht' : t.1 < j'.1 := lt_of_lt_of_le t.2 h
    simp only [binSeqProj_apply, binSeqTargetProj_apply, binSeqTargetEmb_apply, ht', dite_true]
    exact congrArg s' (Fin.ext rfl)
  Proj_proj {j j'} h α := by
    have heq : binSeqProj h (binSeqTargetProj j' α) = binSeqTargetProj j α := by funext t; simp
    rw [inverseToCompProj_proj, heq]
    exact binSeqFactorSystem.toSystem.consistent_refl _
  pmap_Proj {_ _} h {α s} hp := by
    rw [binSeqFactorSystem_pmap_iff, hp.2]; funext t; simp
  Proj_Emb_pair j s := by
    have heq : binSeqTargetProj j (binSeqTargetEmb j s) = s := by funext t; simp [t.2]
    rw [heq]; exact binSeqFactorSystem.toSystem.consistent_refl s

/-- Maximal closure of `Ext(α)` in `delayedBinSeqFactorTarget` recovers all prefixes of `α` at
every stage `j : ℕ+`. -/
theorem mem_closure_ext_delayedBinSeq_iff (α : ℕ → Bool) (j : ℕ+) (s : Fin j.1 → Bool) :
    s ∈ (closure (delayedBinSeqFactorTarget.toPrefactorTarget.extConsistentSet α)).carrier j ↔
      s = binSeqTargetProj j α := by
  let N := delayedBinSeqFactorTarget.toPrefactorTarget
  constructor
  · intro hs
    obtain ⟨j', ⟨s', hs'⟩, hj⟩ :=
      (atTopPotentialFilter ℕ+).exists_mem_ge (N.definedSet_mem α) j
    have hp : binSeqFactorSystem.pmap hj s' s :=
      mem_closure_iff.mp hs j' hj s' ((Target.mem_ext_iff N.toTarget).mpr hs')
    rw [binSeqFactorSystem_pmap_iff, hs'.2] at hp
    rw [← hp]; funext t; simp
  · rintro rfl
    refine mem_closure_iff.mpr fun j' hj s' hs' ↦ ?_
    have hs'_eq : s' = binSeqTargetProj j' α := ((Target.mem_ext_iff N.toTarget).mp hs').2
    rw [binSeqFactorSystem_pmap_iff, hs'_eq]; funext t; simp

/-- `delayedBinSeqFactorTarget` is extensional over `binSeqFactorSystem`. -/
theorem delayedBinSeq_isExtensional :
    delayedBinSeqFactorTarget.toPrefactorTarget.IsExtensional := by
  intro α β hcl
  funext t
  let j : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
  have hmem : binSeqTargetProj j α ∈
      (closure (delayedBinSeqFactorTarget.toPrefactorTarget.extConsistentSet β)).carrier j := by
    rw [← hcl, mem_closure_ext_delayedBinSeq_iff]
  exact congr_fun ((mem_closure_ext_delayedBinSeq_iff β j _).mp hmem) ⟨t, Nat.lt_succ_self t⟩

/-- `delayedBinSeqFactorTarget` is complete over `binSeqFactorSystem`. -/
theorem delayedBinSeq_isComplete :
    delayedBinSeqFactorTarget.toPrefactorTarget.IsComplete := by
  let D := atTopPotentialFilter ℕ+
  let N := delayedBinSeqFactorTarget.toPrefactorTarget
  intro γ
  classical
  have hex : ∀ t : ℕ, ∃ p : {k : ℕ+ // ⟨t + 1, Nat.succ_pos t⟩ ≤ k},
      (γ.carrier p.1).Nonempty := fun t ↦ by
    obtain ⟨k, hne, hk⟩ := D.exists_mem_ge γ.definedSet_mem ⟨t + 1, Nat.succ_pos t⟩
    exact ⟨⟨k, hk⟩, hne⟩
  let α : ℕ → Bool := fun t ↦
    let p := Classical.choose (hex t)
    let s := Classical.choose (Classical.choose_spec (hex t))
    s ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) p.2⟩
  refine ⟨α, ?_⟩
  change closure (N.extConsistentSet α) = closure γ
  rw [closure_eq_iff_consistent_same_stage]
  intro j u v hu hv
  have hu_eq : u = binSeqTargetProj j α := ((Target.mem_ext_iff N.toTarget).mp hu).2
  refine (binSeqFactorSystem_isStandard.consistent_iff_eq).mpr ?_
  rw [hu_eq]
  funext t
  let p := Classical.choose (hex t.1)
  let s := Classical.choose (Classical.choose_spec (hex t.1))
  have hs : s ∈ γ.carrier p.1 := Classical.choose_spec (Classical.choose_spec (hex t.1))
  obtain ⟨k, ⟨w, hw⟩, hjk⟩ := D.exists_mem_ge γ.definedSet_mem (max j p.1)
  have hj_le_k : j ≤ k := le_trans (le_max_left j p.1) hjk
  have hp_le_k : p.1 ≤ k := le_trans (le_max_right j p.1) hjk
  have hwv : binSeqProj hj_le_k w = v :=
    (binSeqFactorSystem_pmap_iff hj_le_k w v).mp (γ.pmap_of_mem hj_le_k w v hw hv)
  have hws : binSeqProj hp_le_k w = s :=
    (binSeqFactorSystem_pmap_iff hp_le_k w s).mp (γ.pmap_of_mem hp_le_k w s hw hs)
  have h1 : s ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_self t.1) p.2⟩ =
      w ⟨t.1, lt_of_lt_of_le t.2 hj_le_k⟩ := by rw [← hws]; rfl
  have h2 : v t = w ⟨t.1, lt_of_lt_of_le t.2 hj_le_k⟩ := by rw [← hwv]; rfl
  exact h1.trans h2.symm

/-- `delayedBinSeqFactorTarget` is not maximal over `binSeqFactorSystem` (`stepSeq 1` has no
predecessor at stage `1`, whereas its closure contains `binSeqTargetProj 1 (stepSeq 1)`). -/
theorem delayedBinSeq_not_isMaximal :
    ¬ delayedBinSeqFactorTarget.toPrefactorTarget.IsMaximal := by
  let N := delayedBinSeqFactorTarget.toPrefactorTarget
  intro hmax
  let j₁ : ℕ+ := ⟨1, Nat.zero_lt_one⟩
  have hcl : N.extConsistentSet (stepSeq 1) = closure (N.extConsistentSet (stepSeq 1)) :=
    eq_closure_of_isDynamicElement (hmax (stepSeq 1)) fun _ _ hx ↦ hx
  have hmem : binSeqTargetProj j₁ (stepSeq 1) ∈ (N.extConsistentSet (stepSeq 1)).carrier j₁ := by
    rw [hcl, mem_closure_ext_delayedBinSeq_iff]
  have hp : delayedBinSeqPmap (stepSeq 1) j₁ (binSeqTargetProj j₁ (stepSeq 1)) :=
    (Target.mem_ext_iff N.toTarget).mp hmem
  exact absurd (hp.1 1 rfl) (by decide)

/-- Stage function `m ↦ (t ↦ stepSeq m.1 t.1)` in `[ℕ_i → Seq^∞_j]` at `p = (i, j)`. -/
noncomputable def stepStageFun (p : ℕ+ × ℕ+) :
    (funSpaceFactorSystem natDirectFactorSystem binSeqFactorSystem).carrier p :=
  ConsistentFun.ofIsStandard natDirectFactorSystem_isStandard
    fun (m : Fin p.1.1) (t : Fin p.2.1) ↦ stepSeq m.1 t.1

theorem stepStageFun_apply (p : ℕ+ × ℕ+) (m : Fin p.1.1) (t : Fin p.2.1) :
    stepStageFun p m t = stepSeq m.1 t.1 := rfl

/-- Consistent set `ζ` in `[natDirectFactorSystem → binSeqFactorSystem]` populated at every stage
`p : ℕ+ × ℕ+` by `{stepStageFun p}`. -/
noncomputable def stepConsistentSet :
    ConsistentSet
      (funSpaceFactorSystem natDirectFactorSystem binSeqFactorSystem).toSystem
      atTopProdPNatFilter where
  carrier p := {stepStageFun p}
  pmap_of_mem {_ _} h f' f hf' hf := by
    rw [Set.mem_singleton_iff] at hf' hf; subst hf' hf
    rw [funSpaceFactorSystem_pmap_iff]
    intro m' m hm
    rw [natDirectFactorSystem_pmap_iff] at hm
    rw [binSeqFactorSystem_pmap_iff]
    funext t
    rw [binSeqProj_apply, stepStageFun_apply, stepStageFun_apply, natEmb_val, hm]
  definedSet_mem := by
    rw [show {p : ℕ+ × ℕ+ | ({stepStageFun p} : Set _).Nonempty} = Set.univ from
      Set.eq_univ_of_forall fun p ↦ ⟨stepStageFun p, rfl⟩]
    exact Filter.univ_mem

/-- Function-space target `[ℕ →_D delayedBinSeqFactorTarget]` fails `IsComplete` over
`atTopProdPNatFilter`, refuting completeness preservation without maximality of the codomain. -/
theorem dFun_delayedBinSeq_not_isComplete :
    ¬ (dFunFactorTarget (natDirectFactorTarget (atTopPotentialFilter ℕ+))
        delayedBinSeqFactorTarget atTopProdPNatFilter).toPrefactorTarget.IsComplete := by
  let D_I := atTopPotentialFilter ℕ+
  let M := natDirectFactorTarget D_I
  let N := delayedBinSeqFactorTarget
  let S := funSpaceFactorSystem natDirectFactorSystem binSeqFactorSystem
  let T := (dFunFactorTarget M N atTopProdPNatFilter).toPrefactorTarget
  let _ : Nonempty (ℕ+ × ℕ+) := funSpaceIndex_nonempty ℕ+ ℕ+
  intro hcomp
  obtain ⟨f, hcl⟩ := hcomp stepConsistentSet
  have hS_std : S.IsStandard :=
    funSpace_isStandard natDirectFactorSystem binSeqFactorSystem binSeqFactorSystem_isStandard
  have hf_eq : ∀ n : ℕ, f.1 n = stepSeq n := by
    intro n
    funext t
    let p₀ : ℕ+ × ℕ+ := (⟨n + 1, Nat.succ_pos n⟩, ⟨t + 1, Nat.succ_pos t⟩)
    obtain ⟨p, hp_mem, hp₀⟩ := atTopProdPNatFilter.exists_mem_ge f.2 p₀
    obtain ⟨f_p, hf_p⟩ := mem_funDefinedSet_iff.mp hp_mem
    have hc : S.Consistent f_p (stepStageFun p) :=
      (closure_eq_iff_consistent_same_stage (T.extConsistentSet f) stepConsistentSet).mp hcl
        p f_p (stepStageFun p) ((Target.mem_ext_iff T.toTarget).mpr hf_p) rfl
    have hfp_eq : f_p = stepStageFun p := (hS_std.consistent_iff_eq).mp hc
    let m : Fin p.1.1 := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) hp₀.1⟩
    have hpmap : delayedBinSeqPmap (f.1 n) p.2 (f_p m) := hf_p n m rfl
    rw [hfp_eq] at hpmap
    have ht_eq := congr_fun hpmap.2 ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) hp₀.2⟩
    simpa [stepStageFun_apply] using ht_eq.symm
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ :=
    Filter.mem_atTop_sets.mp (mem_atTopPotentialFilter_iff.mp f.2)
  let i₁ : ℕ+ := max i₀ ⟨j₀.1 + 1, Nat.succ_pos j₀.1⟩
  have hmem : (i₁, j₀) ∈ funDefinedSet M.toTarget N.toTarget f.1 :=
    hp₀ (i₁, j₀) ⟨le_max_left _ _, le_refl j₀⟩
  obtain ⟨g, hg⟩ := mem_funDefinedSet_iff.mp hmem
  let m : Fin i₁.1 := ⟨j₀.1, lt_of_lt_of_le (Nat.lt_succ_self j₀.1) (le_max_right _ _)⟩
  have hpmap : delayedBinSeqPmap (f.1 j₀.1) j₀ (g m) := hg j₀.1 m rfl
  have hle : j₀.1 + 1 ≤ j₀.1 := hpmap.1 j₀.1 (hf_eq j₀.1)
  exact Nat.not_succ_le_self j₀.1 hle

/-- Combined counterexample showing that `ConditionD`, factor-limit domain `M`, and a complete,
extensional `FactorTarget` `N` on standard finite-stage factor systems do not suffice for
completeness of `dFunFactorTarget M N D_IJ` when `N` is not maximal. -/
theorem eqcondprop_completeness_counterexample :
    ConditionD atTopProdPNatFilter
      (atTopPotentialFilter ℕ+) (atTopPotentialFilter ℕ+) ∧
    IsFactorLimit.{0, 0, 0, 0} (natDirectFactorTarget (atTopPotentialFilter ℕ+)) ∧
    delayedBinSeqFactorTarget.toPrefactorTarget.IsComplete ∧
    delayedBinSeqFactorTarget.toPrefactorTarget.IsExtensional ∧
    ¬ delayedBinSeqFactorTarget.toPrefactorTarget.IsMaximal ∧
    ¬ (dFunFactorTarget (natDirectFactorTarget (atTopPotentialFilter ℕ+))
        delayedBinSeqFactorTarget atTopProdPNatFilter).toPrefactorTarget.IsComplete :=
  ⟨atTopPotentialFilter_conditionD ℕ+ ℕ+,
   natDirect_isFactorLimit (atTopPotentialFilter ℕ+),
   delayedBinSeq_isComplete,
   delayedBinSeq_isExtensional,
   delayedBinSeq_not_isMaximal,
   dFun_delayedBinSeq_not_isComplete⟩

/-! ### Discrepancy 2: Core Fragment vs. `Γ → ρ ∈ Typᶜ` on Non-β-Normal Terms -/

/-- Single-variable core context `Γ = (x₀ : nat)` over `NatBoolBase`. -/
abbrev redexCtx : Ctx NatBoolBase :=
  Ctx.nil.snoc (.base .nat)

/-- Non-β-normal redex `(λ x₁ : nat → nat. x₁ x₀) (λ x₁ : nat. x₁)` over `NatBoolBase`. -/
def redexTerm : Term NatBoolBase :=
  .app
    (.lam 1 (.arr (.base .nat) (.base .nat)) (.app (.var 1) (.var 0)))
    (.lam 1 (.base .nat) (.var 1))

/-- Typing derivation `(x₀ : nat) ⊢ redexTerm : nat` eliminating the non-core cut type
`nat → nat`. -/
def redexHasType : HasType redexCtx redexTerm (.base .nat) :=
  .app
    (.lam
      (.app
        (HasType.var (Γ := redexCtx.snoc (.arr (.base .nat) (.base .nat))) (k := 1) (by decide))
        (HasType.var (Γ := redexCtx.snoc (.arr (.base .nat) (.base .nat))) (k := 0) (by decide))))
    (.lam
      (HasType.var (Γ := redexCtx.snoc (.base .nat)) (k := 1) (by decide)))

/-- `redexTerm` is not β-normal because its head is a λ-abstraction applied to an argument. -/
theorem redex_not_isBetaNormal : ¬ IsBetaNormal redexTerm := by simp [redexTerm]

/-- The root context `redexCtx = (x₀ : nat)` belongs to the core context class (`nat ∈ Typ⁺`). -/
theorem redexCtx_isCoreCtx : redexCtx.IsCoreCtx .prop := by simp

/-- The iterated context arrow `ctxArr redexCtx (.base .nat) = nat → nat` belongs to `Typᶜ`. -/
theorem redex_isCore_ctxArr : IsCore .prop (ctxArr redexCtx (.base .nat)) := by simp

/-- `redexHasType` does not belong to `HasType.InCoreFragment .prop`, since its left subderivation
extends the context with `x₁ : nat → nat ∉ Typ⁺ ∪ Typ⁻`. -/
theorem redex_not_inCoreFragment : ¬ redexHasType.InCoreFragment .prop := by
  intro h
  have hc := HasType.inCoreFragment_imp_isCore_ctxArr h.2.1
  simp at hc

/-- In every preordered stage-index assignment `baseIdx`, every state context `C`, and every target
stage `j`, `redexTerm` admits zero `HasState` derivations. -/
theorem redex_hasState_isEmpty {baseIdx : NatBoolBase → Type v} [∀ ι, Preorder (baseIdx ι)]
    (C : CtxIdx baseIdx redexCtx) (j : baseIdx .nat) :
    IsEmpty (HasState .prop baseIdx C redexTerm (.base .nat) redexHasType j) := by
  refine ⟨fun s ↦ ?_⟩
  match s with
  | .app (.lam (.app sv1 _)) _ =>
    cases sv1 with
    | var_pos _ hpos _ => exact natBool_nat_endo_polarity.1 hpos
    | var_neg _ hneg _ => exact natBool_nat_endo_polarity.2.1 hneg

/-- Combined counterexample to the backward direction of `r :^Γ ρ ∈ CoreFragment ↔ Γ → ρ ∈ Typᶜ`
without β-normality: `redexCtx` is a core context and `ctxArr redexCtx (.base .nat) ∈ Typᶜ`, yet
`redexHasType` is outside `InCoreFragment` and admits no state judgements. -/
theorem coreFragment_iff_counterexample {baseIdx : NatBoolBase → Type v}
    [∀ ι, Preorder (baseIdx ι)] :
    redexCtx.IsCoreCtx .prop ∧
    IsCore .prop (ctxArr redexCtx (.base .nat)) ∧
    ¬ redexHasType.InCoreFragment .prop ∧
    ∀ (C : CtxIdx baseIdx redexCtx) (j : baseIdx .nat),
      IsEmpty (HasState .prop baseIdx C redexTerm (.base .nat) redexHasType j) :=
  ⟨redexCtx_isCoreCtx, redex_isCore_ctxArr, redex_not_inCoreFragment, redex_hasState_isEmpty⟩

/-- Closed β-normal λ-term `λ x₀ : nat → nat. λ x₁ : nat. x₁` over `NatBoolBase`. -/
def rootOnlyTerm : Term NatBoolBase :=
  .lam 0 (.arr (.base .nat) (.base .nat)) (.lam 1 (.base .nat) (.var 1))

/-- Higher-order endomorphism type `(nat → nat) → (nat → nat)` over `NatBoolBase`. -/
abbrev rootOnlyTy : Ty NatBoolBase :=
  .arr (.arr (.base .nat) (.base .nat)) (.arr (.base .nat) (.base .nat))

/-- Closed typing derivation `() ⊢ λ x₀ : nat → nat. λ x₁ : nat. x₁ : (nat → nat) → (nat → nat)`. -/
def rootOnlyHasType : HasType .nil rootOnlyTerm rootOnlyTy :=
  .lam (.lam
    (HasType.var
      (Γ := (Ctx.nil.snoc (.arr (.base NatBoolBase.nat) (.base .nat))).snoc (.base .nat))
      (k := 1) (by decide)))

/-- `rootOnlyTerm` is β-normal. -/
theorem rootOnlyTerm_isBetaNormal : IsBetaNormal rootOnlyTerm := by simp [rootOnlyTerm]

/-- `ctxArr .nil rootOnlyTy = (nat → nat) → (nat → nat)` does not belong to `Typᶜ`. -/
theorem rootOnly_not_isCore_ctxArr : ¬ IsCore .prop (ctxArr .nil rootOnlyTy) := by simp

/-- `rootOnlyHasType` does not belong to `HasType.InCoreFragment .prop`. -/
theorem rootOnly_not_inCoreFragment : ¬ rootOnlyHasType.InCoreFragment .prop :=
  fun h ↦ rootOnly_not_isCore_ctxArr (HasType.inCoreFragment_imp_isCore_ctxArr h)

/-- Reading the core-fragment condition on the root context `Γ` alone falsifies the forward
implication to `Γ → ρ ∈ Typᶜ`, even for the closed β-normal term `rootOnlyTerm`. -/
theorem rootOnlyCounterexample :
    (Ctx.nil (Base := NatBoolBase)).IsCoreCtx .prop ∧
    IsBetaNormal rootOnlyTerm ∧
    ¬ IsCore .prop (ctxArr .nil rootOnlyTy) ∧
    ¬ rootOnlyHasType.InCoreFragment .prop :=
  ⟨Ctx.isCoreCtx_nil NatBoolBase.prop,
   rootOnlyTerm_isBetaNormal,
   rootOnly_not_isCore_ctxArr,
   rootOnly_not_inCoreFragment⟩

/-! ### Discrepancy 3: Limit Evaluation of Abstraction Under `(Filter)` and `(D)` Alone -/

/-- The closed identity derivation `natIdHasType` belongs to the core fragment and `natIdTerm` is
β-normal. -/
theorem natId_inCoreFragment : natIdHasType.InCoreFragment .prop ∧ IsBetaNormal natIdTerm := by
  have hb : IsBetaNormal natIdTerm := by
    rw [natIdTerm_def]
    simp
  refine ⟨(HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal .prop hb natIdHasType).mpr ?_,
    hb⟩
  simp

/-- On the natural-number factor limit `natDirectFactorTarget (atTopPotentialFilter ℕ+)` with
carrier `ℕ`, the defined-stage set of `id : ℕ → ℕ` is `{p : ℕ+ × ℕ+ | p.1 ≤ p.2}`. -/
theorem id_funDefinedSet_eq :
    funDefinedSet (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget
      (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget (id : ℕ → ℕ) =
      {p : ℕ+ × ℕ+ | p.1 ≤ p.2} := by
  ext ⟨i, j⟩
  rw [mem_funDefinedSet_iff]
  constructor
  · rintro ⟨f_p, hf_p⟩
    let m : Fin i.1 := ⟨i.1 - 1, Nat.sub_lt i.2 Nat.zero_lt_one⟩
    have hm : (f_p m).1 = i.1 - 1 := hf_p (i.1 - 1) m rfl
    have hlt : (f_p m).1 < j.1 := (f_p m).2
    have hi : 0 < i.1 := i.2
    change i.1 ≤ j.1
    omega
  · intro hij
    exact ⟨ConsistentFun.ofIsStandard natDirectFactorSystem_isStandard (natEmb hij),
      fun _ _ ha ↦ ha⟩

/-- The defined-stage set of `id : ℕ → ℕ` on `natDirectFactorTarget (atTopPotentialFilter ℕ+)`
does not belong to `atTopPotentialFilter (ℕ+ × ℕ+)`. -/
theorem id_funDefinedSet_not_mem_atTopPotentialFilter :
    funDefinedSet (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget
      (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget (id : ℕ → ℕ) ∉
      @atTopPotentialFilter (ℕ+ × ℕ+) _
        (funSpaceIndex_nonempty ℕ+ ℕ+) (funSpaceIndex_isDirected ℕ+ ℕ+) := by
  rw [id_funDefinedSet_eq, mem_atTopPotentialFilter_iff, Filter.mem_atTop_sets]
  rintro ⟨⟨i₀, j₀⟩, hp₀⟩
  let i₁ : ℕ+ := ⟨max i₀.1 (j₀.1 + 1), lt_of_lt_of_le i₀.2 (le_max_left _ _)⟩
  have hi₀₁ : i₀ ≤ i₁ := le_max_left i₀.1 (j₀.1 + 1)
  have hle : i₁ ≤ j₀ := hp₀ (i₁, j₀) ⟨hi₀₁, le_refl j₀⟩
  have hgt : j₀.1 + 1 ≤ i₁.1 := le_max_right i₀.1 (j₀.1 + 1)
  exact Nat.not_succ_le_self j₀.1 (le_trans hgt hle)

/-- Combined counterexample for limit evaluation of λ-abstractions: `natIdHasType` lies in the core
fragment, `atTopPotentialFilter` satisfies `(Filter)` and `ConditionD`, and `ℕ` is a factor limit of
`natDirectFactorSystem`, yet `id : ℕ → ℕ` does not belong to `[ℕ →_atTop ℕ]`. -/
theorem abstraction_limit_eval_counterexample :
    natIdHasType.InCoreFragment .prop ∧
    ConditionD atTopProdPNatFilter
      (atTopPotentialFilter ℕ+) (atTopPotentialFilter ℕ+) ∧
    IsFactorLimit.{0, 0, 0, 0} (natDirectFactorTarget (atTopPotentialFilter ℕ+)) ∧
    funDefinedSet (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget
      (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget (id : ℕ → ℕ) =
      {p : ℕ+ × ℕ+ | p.1 ≤ p.2} ∧
    ¬ ∃ f : DFun (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget
        (natDirectFactorTarget (atTopPotentialFilter ℕ+)).toTarget atTopProdPNatFilter,
        f.1 = id := by
  refine ⟨natId_inCoreFragment.1,
    atTopPotentialFilter_conditionD ℕ+ ℕ+,
    natDirect_isFactorLimit (atTopPotentialFilter ℕ+),
    id_funDefinedSet_eq, ?_⟩
  rintro ⟨⟨_, hf⟩, rfl⟩
  exact id_funDefinedSet_not_mem_atTopPotentialFilter hf

end Papers.arxiv_2407_00220
