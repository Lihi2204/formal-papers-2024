module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.HeavyLightDecomp
import Mathlib.Tactic.Ring

/-!
# Heavy-Light Decomposition Static Forest Data Structure (Appendix A)

This module formalizes **Appendix A (`\label{apx:heavy_light_decomposition}`, `main.tex:619-658`)**
of *Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`): a heavy-light
decomposition (HLD) data structure for a static rooted temporal forest `F` with `n` vertices and
`M` edge labels, composing one Theorem 1 (`thm_static_path`) oracle `𝒪_h` per extended heavy path
`P_h` with an `O(1)` static LCA oracle.

## Main definitions

* `hldHeadsFinset`, `HLDHead`, `StaticTemporalForestState`, `StaticForestHLDOp`,
  `staticForestHLDSpec`, `hldOracleSpec`, `hldOracleExec`, `hldOracleImpl`, `hldUpperCharge`.
* `hldFoldEA`, `hldFoldLD`, `hldSegmentsBetween`, `staticForestHLDMethods`,
  `staticForestHLDRefinement`, `buildStaticForestHLD`, `hldSpace`, `hldBuildCost`.

## Main results

* `hld_sum_totalLabels`, `hld_sum_extPathLen_le`: linear edge-label and path-length sums.
* `hldOracleImpl_bound`: realized worst-case `O(log M)` bound on the oracle family.
* `staticForestHLD_chargeBound`: worst-case `O(log M)` updates and `O(log n · log M)` queries.
* `thm_heavy_light_static_forest`: full Appendix A
  theorem (linear space `≤ n + 8M`, `O(n + M log L)` build, `O(log M)` updates,
  `O(log n · log M)` EA/LD/reachability queries, realized over `thm_static_path`).
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure

section HeavyLightDataStructure

variable {V : Type} [DecidableEq V]

/-- Finite set of heavy chain heads in `F.verts`. -/
noncomputable def hldHeadsFinset (F : RootedForest V) : Finset V :=
  @Finset.filter _ F.isHeavyHead (Classical.decPred _) F.verts

/-- Subtype of heavy chain heads indexing the family of Theorem 1 static-path oracles `{𝒪_h}`. -/
abbrev HLDHead (F : RootedForest V) := { h : V // h ∈ hldHeadsFinset F }

theorem mem_hldHeadsFinset_iff (F : RootedForest V) (h : V) :
    h ∈ hldHeadsFinset F ↔ h ∈ F.verts ∧ F.isHeavyHead h := by
  unfold hldHeadsFinset; classical simp

/-- Static-forest temporal state on a fixed rooted forest `F : RootedForest V` (`main.tex:626`). -/
@[ext]
structure StaticTemporalForestState (F : RootedForest V) where
  /-- Finite integer label set on each edge `e_v = (v, p(v))`. -/
  labels : V → Finset ℤ
  /-- Roots carry no edge labels. -/
  labels_empty_of_root : ∀ v, F.parent v = none → labels v = ∅

/-- Convert `StaticTemporalForestState F` to a `TemporalForest V`. -/
@[expose] def StaticTemporalForestState.toTemporalForest {F : RootedForest V}
    (S : StaticTemporalForestState F) : TemporalForest V where
  forest := F
  labels := S.labels
  labels_empty_of_root := S.labels_empty_of_root

/-- Add label `ℓ` to edge `e_u` of a static forest state. -/
@[expose] def StaticTemporalForestState.addLabel {F : RootedForest V}
    (S : StaticTemporalForestState F) (u : V) (ℓ : ℤ) : StaticTemporalForestState F :=
  if h : F.parent u ≠ none then
    { labels := fun x => if x = u then insert ℓ (S.labels u) else S.labels x
      labels_empty_of_root := fun x hx => by
        have hxu : x ≠ u := fun heq => h (heq ▸ hx)
        simp [hxu, S.labels_empty_of_root x hx] }
  else S

/-- Delete label `ℓ` from edge `e_u` of a static forest state. -/
@[expose] def StaticTemporalForestState.delLabel {F : RootedForest V}
    (S : StaticTemporalForestState F) (u : V) (ℓ : ℤ) : StaticTemporalForestState F :=
  if h : F.parent u ≠ none then
    { labels := fun x => if x = u then (S.labels u).erase ℓ else S.labels x
      labels_empty_of_root := fun x hx => by
        have hxu : x ≠ u := fun heq => h (heq ▸ hx)
        simp [hxu, S.labels_empty_of_root x hx] }
  else S

/-- Operations of the HLD static-forest data structure (`apx:heavy_light_decomposition`). -/
inductive StaticForestHLDOp (V : Type) where
  | eaQuery (u v : V) (t : ExtInt)
  | ldQuery (u v : V) (t : ExtInt)
  | reachQuery (u v : V) (t_d t_a : ExtInt)
  | addLabel (u : V) (ℓ : ℤ)
  | delLabel (u : V) (ℓ : ℤ)

/-- Result type for each `StaticForestHLDOp V`. -/
abbrev StaticForestHLDOp.Result {V : Type} : StaticForestHLDOp V → Type
  | .eaQuery _ _ _ => ExtInt
  | .ldQuery _ _ _ => ExtInt
  | .reachQuery _ _ _ _ => Bool
  | .addLabel _ _ => Unit
  | .delLabel _ _ => Unit

/-- Pure abstract transition function for `staticForestHLDSpec F`. -/
@[expose] noncomputable def staticForestHLDStep {F : RootedForest V}
    (S : StaticTemporalForestState F) :
    (o : StaticForestHLDOp V) → StaticTemporalForestState F × o.Result
  | .eaQuery u v t => (S, EA S.toTemporalForest u v t)
  | .ldQuery u v t => (S, LD S.toTemporalForest u v t)
  | .reachQuery u v t_d t_a =>
    (S, @decide (TemporalReachable S.toTemporalForest u v t_d t_a) (Classical.propDecidable _))
  | .addLabel u ℓ => (S.addLabel u ℓ, ())
  | .delLabel u ℓ => (S.delLabel u ℓ, ())

/-- Admissibility precondition for `staticForestHLDSpec F`. -/
@[expose] def staticForestHLDValid {F : RootedForest V} (S : StaticTemporalForestState F) :
    StaticForestHLDOp V → Prop
  | .addLabel u ℓ => F.parent u ≠ none ∧ ℓ ∉ S.labels u
  | .delLabel u ℓ => F.parent u ≠ none ∧ ℓ ∈ S.labels u
  | _ => True

/-- Abstract `StateTransitionSpec` for Appendix A. -/
noncomputable abbrev staticForestHLDSpec (F : RootedForest V) :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := StaticTemporalForestState F) (Op := StaticForestHLDOp V)
    (Result := StaticForestHLDOp.Result) staticForestHLDStep staticForestHLDValid

/-- Indexed family of independent Theorem 1 (`staticPathSpec`) oracles, one `𝒪_h` per extended
heavy path `P_h` (`main.tex:632`). -/
@[expose] noncomputable def hldOracleStep (F : RootedForest V)
    (s : ∀ h : HLDHead F, TemporalPathState (F.extPathLen h.1)) :
    (o : Σ h : HLDHead F, StaticPathOp (F.extPathLen h.1)) →
      (∀ h : HLDHead F, TemporalPathState (F.extPathLen h.1)) × o.2.Result
  | ⟨h, op⟩ => (Function.update s h (staticPathStep (s h) op).1, (staticPathStep (s h) op).2)

/-- Validity on the indexed family of Theorem 1 static-path oracles. -/
@[expose] def hldOracleValid (F : RootedForest V)
    (s : ∀ h : HLDHead F, TemporalPathState (F.extPathLen h.1)) :
    (Σ h : HLDHead F, StaticPathOp (F.extPathLen h.1)) → Prop
  | ⟨h, op⟩ => staticPathValid (s h) op

/-- Lower `StateTransitionSpec`: family `{𝒪_h}_{h ∈ HLDHead F}` of `staticPathSpec` instances. -/
noncomputable abbrev hldOracleSpec (F : RootedForest V) : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn
    (State := ∀ h : HLDHead F, TemporalPathState (F.extPathLen h.1))
    (Op := Σ h : HLDHead F, StaticPathOp (F.extPathLen h.1))
    (Result := fun o => o.2.Result) (hldOracleStep F) (hldOracleValid F)

/-- Lower charge on `hldOracleSpec F`: Theorem 1's `staticPathUpperCharge` (`210 * logBound M_h`).
-/
@[expose] noncomputable def hldOracleCharge (F : RootedForest V) :
    (hldOracleSpec F).State → (hldOracleSpec F).Op → ℕ :=
  fun s ⟨h, op⟩ => staticPathUpperCharge (s h) op

/-- Concrete native execution for `hldOracleSpec F` obtained directly by plugging in Theorem 1's
realized `staticPathRefinement` on every extended heavy path `P_h`. -/
noncomputable def hldOracleExec (F : RootedForest V) :
    Execution (hldOracleSpec F)
      (∀ h : HLDHead F, (staticPathLowerSpec (F.extPathLen h.1)).State) (List ℕ) :=
  fun c ⟨h, op⟩ a c' ts =>
    ∃ ch',
      Executes (Execution.ofStep (productExecStep (productExecStep
        (productExecStep (dwfExecStep (K := AuxNode (Fin (F.extPathLen h.1))))
          (avlDictExecStep (I := Fin (F.extPathLen h.1)) (K := ℤ)))
        (productExecStep (dwfExecStep (K := AuxNode (Fin (F.extPathLen h.1))))
          (avlDictExecStep (I := Fin (F.extPathLen h.1)) (K := ℤ))))
        (productExecStep
          (productExecStep (dwfExecStep (K := AuxNode (Fin (F.extPathLen h.1))))
            (avlDictExecStep (I := Fin (F.extPathLen h.1)) (K := ℤ)))
          (productExecStep (dwfExecStep (K := AuxNode (Fin (F.extPathLen h.1))))
            (avlDictExecStep (I := Fin (F.extPathLen h.1)) (K := ℤ))))))
        ((staticPathRefinement (F.extPathLen h.1)).toModule.methods op) (c h) a ch' ts ∧
      c' = Function.update c h ch'

/-- Concrete `StateTransitionImpl` for `hldOracleSpec F` realizing every `𝒪_h` via
`thm_static_path`. -/
noncomputable def hldOracleImpl (F : RootedForest V) :
    StateTransitionImpl (hldOracleSpec F) (hldOracleExec F) where
  rep s c :=
    ∀ h : HLDHead F,
      ((staticPathRefinement (F.extPathLen h.1)).toModule.realize
        (staticPathLowerImpl (F.extPathLen h.1))).rep (s h) (c h)
  total {s c} o hr hv := by
    rcases o with ⟨h, op⟩
    obtain ⟨a, ch', ts, hex⟩ :=
      ((staticPathRefinement (F.extPathLen h.1)).toModule.realize
        (staticPathLowerImpl (F.extPathLen h.1))).total op (hr h) hv
    exact ⟨a, Function.update c h ch', ts, ch', hex, rfl⟩
  correct {s c} o {a c' ts} hr hv hex := by
    rcases o with ⟨h, op⟩
    rcases hex with ⟨ch', hex_h, rfl⟩
    obtain ⟨sh', hstep, hrep'⟩ :=
      ((staticPathRefinement (F.extPathLen h.1)).toModule.realize
        (staticPathLowerImpl (F.extPathLen h.1))).correct (hr h) hv hex_h
    have heq : (sh', a) = staticPathStep (s h) op :=
      ((staticPathSpec (F.extPathLen h.1)).step_iff_stepFn (s h) op sh' a).mp hstep
    refine ⟨Function.update s h (staticPathStep (s h) op).1, ?_, fun h' => ?_⟩
    · refine ((hldOracleSpec F).step_iff_stepFn s ⟨h, op⟩ _ a).mpr ?_
      have ha : a = (staticPathStep (s h) op).2 := congrArg Prod.snd heq
      change (Function.update s h (staticPathStep (s h) op).1, a) =
        (Function.update s h (staticPathStep (s h) op).1, (staticPathStep (s h) op).2)
      exact Prod.ext rfl ha
    · by_cases heqh : h' = h
      · subst heqh; simp only [Function.update_self]
        rw [← congrArg Prod.fst heq]; exact hrep'
      · simp only [Function.update_of_ne heqh]; exact hr h'

/-- Direct worst-case `Bound` for `hldOracleImpl F`, inherited in one line from `thm_static_path`.
-/
theorem hldOracleImpl_bound (F : RootedForest V) :
    Bound (hldOracleImpl F) (total id) (hldOracleCharge F) := by
  rintro s c ⟨h, op⟩ a c' ts hr hv ⟨ch', hex, rfl⟩
  exact (thm_static_path (F.extPathLen h.1)).2.2.2 (hr h) hv hex

/-- Worst-case upper charge for Appendix A (`apx:heavy_light_decomposition`):
- `addLabel` / `delLabel`: `210 * logBound M = O(log M)`
- `eaQuery` / `ldQuery` / `reachQuery`: `(2 * Nat.log 2 n + 2) * (210 * logBound M) =
  O(log n · log M)`. -/
@[expose] noncomputable def hldUpperCharge {F : RootedForest V} (S : StaticTemporalForestState F) :
    StaticForestHLDOp V → ℕ
  | .eaQuery _ _ _ =>
    (2 * Nat.log 2 F.verts.card + 2) * (210 * logBound S.toTemporalForest.totalLabels)
  | .ldQuery _ _ _ =>
    (2 * Nat.log 2 F.verts.card + 2) * (210 * logBound S.toTemporalForest.totalLabels)
  | .reachQuery _ _ _ _ =>
    (2 * Nat.log 2 F.verts.card + 2) * (210 * logBound S.toTemporalForest.totalLabels)
  | .addLabel _ _ => 210 * logBound S.toTemporalForest.totalLabels
  | .delLabel _ _ => 210 * logBound S.toTemporalForest.totalLabels

/-! ### Client Methods, Refinement, Space, and Build Cost -/

/-- Fold `EA` queries across a list of HLD segments (`main.tex:648`). -/
noncomputable def hldFoldEA (F : RootedForest V) :
    List (HLDSegment F) → ExtInt → (hldOracleSpec F).Client ExtInt
  | [], t => pure t
  | s :: rest, t =>
    ((hldOracleSpec F).call
      ⟨⟨s.head, (mem_hldHeadsFinset_iff F s.head).mpr ⟨s.head_mem, s.head_isHead⟩⟩,
        .eaQuery s.src s.dst t⟩).bind fun t' =>
      hldFoldEA F rest t'

/-- Fold `LD` queries in reverse across a list of HLD segments (`main.tex:648` dual). -/
noncomputable def hldFoldLD (F : RootedForest V) :
    List (HLDSegment F) → ExtInt → (hldOracleSpec F).Client ExtInt
  | [], t => pure t
  | s :: rest, t =>
    (hldFoldLD F rest t).bind fun t' =>
      (hldOracleSpec F).call
        ⟨⟨s.head, (mem_hldHeadsFinset_iff F s.head).mpr ⟨s.head_mem, s.head_isHead⟩⟩,
          .ldQuery s.src s.dst t'⟩

/-- Full HLD segment list from `u` to `v` via `w = lca u v` (`main.tex:655-656`). -/
@[expose] noncomputable def hldSegmentsBetween (F : RootedForest V) {u v w : V}
    (hu : u ∈ F.verts) (hv : v ∈ F.verts) (hw : F.lca u v = some w) : List (HLDSegment F) :=
  let hwu := (F.lca_eq_some_iff.mp hw).1
  let hwv := (F.lca_eq_some_iff.mp hw).2.1
  hldDecomposeUp F w u hu hwu ++ (hldDecomposeUp F w v hv hwv).reverse.map HLDSegment.rev

theorem hldSegmentsBetween_eq (F : RootedForest V) {u v w : V}
    (hu : u ∈ F.verts) (hv : v ∈ F.verts) (hw : F.lca u v = some w) :
    hldSegmentsBetween F hu hv hw =
      hldDecomposeUp F w u hu (F.lca_eq_some_iff.mp hw).1 ++
        (hldDecomposeUp F w v hv (F.lca_eq_some_iff.mp hw).2.1).reverse.map HLDSegment.rev := rfl

/-- Methods implementing `staticForestHLDSpec F` on `hldOracleSpec F` (`main.tex:639-656`). -/
noncomputable def staticForestHLDMethods (F : RootedForest V) :
    Methods (staticForestHLDSpec F) (hldOracleSpec F)
  | .eaQuery u v t =>
    if u = v then pure t
    else if hmem : u ∈ F.verts ∧ v ∈ F.verts then
      match hw : F.lca u v with
      | none => pure ⊤
      | some w => hldFoldEA F (hldSegmentsBetween F hmem.1 hmem.2 hw) t
    else pure ⊤
  | .ldQuery u v t =>
    if u = v then pure t
    else if hmem : u ∈ F.verts ∧ v ∈ F.verts then
      match hw : F.lca u v with
      | none => pure ⊥
      | some w => hldFoldLD F (hldSegmentsBetween F hmem.1 hmem.2 hw) t
    else pure ⊥
  | .reachQuery u v t_d t_a =>
    if u = v then pure (decide (t_d ≤ t_a))
    else if hmem : u ∈ F.verts ∧ v ∈ F.verts then
      match hw : F.lca u v with
      | none => pure false
      | some w =>
        (hldFoldEA F (hldSegmentsBetween F hmem.1 hmem.2 hw) t_d).bind fun ea =>
          pure (decide (ea ≤ t_a ∧ ea ≠ ⊤))
    else pure false
  | .addLabel u ℓ =>
    if hp : F.parent u ≠ none then
      let h := F.chainHead u
      have hspec := F.chainHead_spec u
      have hu : u ∈ F.verts := by
        cases hpu : F.parent u with
        | none => exact (hp hpu).elim
        | some p => exact F.mem_of_parent_some hpu
      have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
      (hldOracleSpec F).call
        ⟨⟨h, (mem_hldHeadsFinset_iff F h).mpr ⟨hspec.2.2 hu, hspec.1⟩⟩,
          .addLabel (F.extPathIdx h u hu_mem) ℓ⟩
    else pure ()
  | .delLabel u ℓ =>
    if hp : F.parent u ≠ none then
      let h := F.chainHead u
      have hspec := F.chainHead_spec u
      have hu : u ∈ F.verts := by
        cases hpu : F.parent u with
        | none => exact (hp hpu).elim
        | some p => exact F.mem_of_parent_some hpu
      have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
      (hldOracleSpec F).call
        ⟨⟨h, (mem_hldHeadsFinset_iff F h).mpr ⟨hspec.2.2 hu, hspec.1⟩⟩,
          .delLabel (F.extPathIdx h u hu_mem) ℓ⟩
    else pure ()

/-- Lower oracle-family state corresponding to `S : StaticTemporalForestState F`. -/
noncomputable def hldOracleStateOf {F : RootedForest V} (S : StaticTemporalForestState F) :
    (hldOracleSpec F).State :=
  fun h => hldRestrictPath S.toTemporalForest h.1

/-- Abstraction extracting `StaticTemporalForestState F` from `hldOracleSpec F`. -/
noncomputable def staticForestHLDAbs (F : RootedForest V) (s : (hldOracleSpec F).State) :
    StaticTemporalForestState F where
  labels u :=
    if hp : F.parent u ≠ none then
      let h := F.chainHead u
      have hspec := F.chainHead_spec u
      have hu : u ∈ F.verts := by
        cases hpu : F.parent u with
        | none => exact (hp hpu).elim
        | some p => exact F.mem_of_parent_some hpu
      have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
      (s ⟨h, (mem_hldHeadsFinset_iff F h).mpr ⟨hspec.2.2 hu, hspec.1⟩⟩).labels
        (F.extPathIdx h u hu_mem)
    else ∅
  labels_empty_of_root u hu := by simp [hu]

/-- Lower-state invariant: `s = hldOracleStateOf (staticForestHLDAbs F s)`. -/
def staticForestHLDInv (F : RootedForest V) (s : (hldOracleSpec F).State) : Prop :=
  s = hldOracleStateOf (staticForestHLDAbs F s)

theorem staticForestHLDAbs_of_stateOf {F : RootedForest V} (S : StaticTemporalForestState F) :
    staticForestHLDAbs F (hldOracleStateOf S) = S := by
  apply StaticTemporalForestState.ext; funext u
  dsimp only [staticForestHLDAbs, hldOracleStateOf, StaticTemporalForestState.toTemporalForest]
  by_cases hp : F.parent u ≠ none
  · rw [dite_eq_left_of_eq_true (eq_true hp), hldRestrictPath_labels]
    have hspec := F.chainHead_spec u
    have hu_mem : u ∈ F.extPathVerts (F.chainHead u) :=
      (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
    obtain ⟨i, hi, hget⟩ := (F.extPathVerts_nonLast_iff hspec.1 u).mpr ⟨hp, rfl⟩
    have hidx_eq : (F.extPathIdx (F.chainHead u) u hu_mem).val = i.val := by
      have hnd := F.extPathVerts_nodup (F.chainHead u)
      exact Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnd)
        ((F.extPathVerts_get_idx hu_mem).trans hget.symm))
    have hlt : (F.extPathIdx (F.chainHead u) u hu_mem).val + 1 < F.extPathLen (F.chainHead u) := by
      omega
    simp only [hlt, ↓reduceIte]
    exact congrArg S.labels (F.extPathVerts_get_idx _)
  · push Not at hp
    rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hp))]
    exact (S.labels_empty_of_root u hp).symm

/-! ### Sum of Labels and Vertices Across Extended Heavy Paths -/

theorem hld_sum_totalLabels {F : RootedForest V} (S : StaticTemporalForestState F) :
    (hldHeadsFinset F).sum (fun h => (hldRestrictPath S.toTemporalForest h).totalLabels) =
      S.toTemporalForest.totalLabels := by
  classical
  have hpath_sum : ∀ h ∈ hldHeadsFinset F,
      (hldRestrictPath S.toTemporalForest h).totalLabels =
      (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = h)).sum
        (fun u => (S.labels u).card) := by
    intro h hh
    obtain ⟨_, hhd⟩ := (mem_hldHeadsFinset_iff F h).mp hh
    rw [TemporalPathState.totalLabels_eq]
    simp only [hldRestrictPath_labels]
    dsimp only [StaticTemporalForestState.toTemporalForest]
    let A : Finset (Fin (F.extPathLen h)) :=
      Finset.univ.filter (fun i => i.val + 1 < F.extPathLen h)
    have h1 : Finset.univ.sum (fun i : Fin (F.extPathLen h) =>
        (if i.val + 1 < F.extPathLen h then S.labels ((F.extPathVerts h)[i.val]) else ∅).card) =
        A.sum (fun i => (S.labels ((F.extPathVerts h)[i.val])).card) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    change Finset.univ.sum (fun i : Fin (F.extPathLen h) =>
        (if i.val + 1 < F.extPathLen h then S.labels ((F.extPathVerts h)[i.val]) else ∅).card) = _
    rw [h1]
    refine Finset.sum_nbij (fun i => (F.extPathVerts h)[i.val]) ?_ ?_ ?_ ?_
    · intro i hi
      have hilt : i.val + 1 < F.extPathLen h := (Finset.mem_filter.mp hi).2
      have hnl := (F.extPathVerts_nonLast_iff hhd _).mp ⟨i, hilt, rfl⟩
      have hu : (F.extPathVerts h)[i.val] ∈ F.verts := by
        cases hp : F.parent ((F.extPathVerts h)[i.val]) with
        | none => exact (hnl.1 hp).elim
        | some p => exact F.mem_of_parent_some hp
      exact Finset.mem_filter.mpr ⟨hu, hnl⟩
    · intro i₁ _ i₂ _ heq
      exact (List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup h)) heq
    · intro u hu
      obtain ⟨_, hpu, hch⟩ := Finset.mem_filter.mp hu
      obtain ⟨i, hilt, hget⟩ := (F.extPathVerts_nonLast_iff hhd u).mpr ⟨hpu, hch⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩, hget⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl hpath_sum]
  have hdisj : ∀ x ∈ hldHeadsFinset F, ∀ y ∈ hldHeadsFinset F, x ≠ y →
      Disjoint (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = x))
        (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = y)) := by
    intro x _ y _ hxy; rw [Finset.disjoint_left]; intro u hu1 hu2
    exact hxy ((Finset.mem_filter.mp hu1).2.2.symm.trans (Finset.mem_filter.mp hu2).2.2)
  rw [← Finset.sum_biUnion hdisj, TemporalForest.totalLabels_eq]
  have hsub : (hldHeadsFinset F).biUnion
      (fun h => F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = h)) =
      F.verts.filter (fun u => F.parent u ≠ none) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_hldHeadsFinset_iff]
    constructor
    · rintro ⟨_, _, hu, hpu, _⟩; exact ⟨hu, hpu⟩
    · rintro ⟨hu, hpu⟩
      exact ⟨F.chainHead u, ⟨(F.chainHead_spec u).2.2 hu, (F.chainHead_spec u).1⟩, hu, hpu, rfl⟩
  rw [hsub]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
  have hpu : F.parent u = none := by
    by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
  change (S.labels u).card = 0
  rw [S.labels_empty_of_root u hpu, Finset.card_empty]

theorem hld_path_totalLabels_le {F : RootedForest V} (S : StaticTemporalForestState F)
    (h : HLDHead F) :
    (hldRestrictPath S.toTemporalForest h.1).totalLabels ≤ S.toTemporalForest.totalLabels := by
  rw [← hld_sum_totalLabels S]
  exact Finset.single_le_sum (f := fun x => (hldRestrictPath S.toTemporalForest x).totalLabels)
    (fun _ _ => Nat.zero_le _) h.2

theorem hld_path_maxEdgeLabels_le {F : RootedForest V} (S : StaticTemporalForestState F)
    (h : HLDHead F) :
    (hldRestrictPath S.toTemporalForest h.1).maxEdgeLabels ≤ S.toTemporalForest.maxEdgeLabels := by
  rw [TemporalPathState.maxEdgeLabels_eq, TemporalForest.maxEdgeLabels_eq]
  simp only [hldRestrictPath_labels]
  refine Finset.sup_le fun i _ => ?_
  dsimp only [StaticTemporalForestState.toTemporalForest]
  by_cases hilt : i.val + 1 < F.extPathLen h.1
  · simp only [hilt, ↓reduceIte]
    have hhp := F.extPathVerts_parent h.1 i.val hilt
    exact Finset.le_sup (f := fun x => (S.labels x).card) (F.mem_of_parent_some hhp)
  · simp only [hilt, ↓reduceIte, Finset.card_empty, Nat.zero_le]

theorem hld_sum_extPathLen_le (F : RootedForest V) :
    (hldHeadsFinset F).sum (fun h => F.extPathLen h) ≤ 2 * F.verts.card := by
  classical
  have hlen : ∀ h ∈ hldHeadsFinset F,
      F.extPathLen h =
        (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = h)).card + 1 := by
    intro h hh
    obtain ⟨_, hhd⟩ := (mem_hldHeadsFinset_iff F h).mp hh
    have hpos := F.extPathVerts_pos h
    have hcard : (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = h)).card =
        (Finset.univ.filter (fun i : Fin (F.extPathLen h) => i.val + 1 < F.extPathLen h)).card := by
      symm
      refine Finset.card_nbij (fun i => (F.extPathVerts h)[i.val]) ?_ ?_ ?_
      · intro i hi
        have hilt : i.val + 1 < F.extPathLen h := (Finset.mem_filter.mp hi).2
        have hnl := (F.extPathVerts_nonLast_iff hhd _).mp ⟨i, hilt, rfl⟩
        have hu : (F.extPathVerts h)[i.val] ∈ F.verts := by
          cases hp : F.parent ((F.extPathVerts h)[i.val]) with
          | none => exact (hnl.1 hp).elim
          | some p => exact F.mem_of_parent_some hp
        exact Finset.mem_filter.mpr ⟨hu, hnl⟩
      · intro i₁ _ i₂ _ heq
        exact (List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup h)) heq
      · intro u hu
        obtain ⟨_, hpu, hch⟩ := Finset.mem_filter.mp hu
        obtain ⟨i, hilt, hget⟩ := (F.extPathVerts_nonLast_iff hhd u).mpr ⟨hpu, hch⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩, hget⟩
    have hfin : (Finset.univ.filter (fun i : Fin (F.extPathLen h) =>
        i.val + 1 < F.extPathLen h)).card = F.extPathLen h - 1 := by
      have hlast_eq : Finset.univ.filter (fun i : Fin (F.extPathLen h) =>
          i.val + 1 < F.extPathLen h) =
          Finset.univ.erase ⟨F.extPathLen h - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.mk.injEq, and_true]
        omega
      rw [hlast_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  rw [Finset.sum_congr rfl hlen, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hdisj : ∀ x ∈ hldHeadsFinset F, ∀ y ∈ hldHeadsFinset F, x ≠ y →
      Disjoint (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = x))
        (F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = y)) := by
    intro x _ y _ hxy; rw [Finset.disjoint_left]; intro u hu1 hu2
    exact hxy ((Finset.mem_filter.mp hu1).2.2.symm.trans (Finset.mem_filter.mp hu2).2.2)
  rw [← Finset.card_biUnion hdisj]
  have h1 : ((hldHeadsFinset F).biUnion
      (fun h => F.verts.filter (fun u => F.parent u ≠ none ∧ F.chainHead u = h))).card ≤
      F.verts.card :=
    Finset.card_le_card fun u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨_, _, hfu⟩; exact (Finset.mem_filter.mp hfu).1
  have h2 : (hldHeadsFinset F).card ≤ F.verts.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-! ### Segment-Fold `CostHoare` Verification and Main HLD Theorem -/

private theorem hldOracle_query_costHoare {F : RootedForest V} (S : StaticTemporalForestState F)
    (hSub : HLDHead F) (op : StaticPathOp (F.extPathLen hSub.1))
    (hval : staticPathValid (hldOracleStateOf S hSub) op)
    (res : op.Result)
    (hstep : staticPathStep (hldOracleStateOf S hSub) op = (hldOracleStateOf S hSub, res)) :
    StateTransitionSpec.CostHoare (hldOracleCharge F)
      (fun s => s = hldOracleStateOf S)
      ((hldOracleSpec F).call ⟨hSub, op⟩)
      (fun r s' => r = res ∧ s' = hldOracleStateOf S)
      (fun _ => 210 * logBound S.toTemporalForest.totalLabels) :=
  (StateTransitionSpec.CostHoare.call_ofFn (D := hldOracleSpec F) (charge := hldOracleCharge F)
    ⟨hSub, op⟩ fun s hs => by
      subst hs
      refine ⟨hval, ?_, ?_⟩
      · dsimp only [StateTransitionSpec.stepFn, hldOracleStep]
        exact congrArg Prod.snd hstep
      · dsimp only [StateTransitionSpec.stepFn, hldOracleStep]
        have h1 : (staticPathStep (hldOracleStateOf S hSub) op).1 = hldOracleStateOf S hSub :=
          congrArg Prod.fst hstep
        rw [h1]; exact Function.update_eq_self _ _).consequence
    (fun _ h => h) (fun _ _ h => h) fun s hs => by
      subst hs
      dsimp only [hldOracleCharge]
      rw [staticPathUpperCharge_eq]
      dsimp only [hldOracleStateOf]
      exact Nat.mul_le_mul_left 210 (logBound_mono (hld_path_totalLabels_le S hSub))

private theorem hldFoldEA_up_spec {F : RootedForest V} (S : StaticTemporalForestState F) :
    ∀ (segs : List (HLDSegment F)) (u w : V) (t : ExtInt),
      hldChainValid F u w segs →
      StateTransitionSpec.CostHoare (hldOracleCharge F)
        (fun s => s = hldOracleStateOf S)
        (hldFoldEA F segs t)
        (fun r s' => r = EA S.toTemporalForest u w t ∧ s' = hldOracleStateOf S)
        (fun _ => segs.length * (210 * logBound S.toTemporalForest.totalLabels)) := by
  intro segs
  induction segs with
  | nil =>
    intro u w t hval
    have heq : u = w := hval
    subst heq
    exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
      ⟨(EA_self S.toTemporalForest u t).symm, hs⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | cons seg rest ih =>
    intro u w t ⟨hsrc, hanc1, hanc2, hrest⟩
    let hSub : HLDHead F := ⟨seg.head, (mem_hldHeadsFinset_iff F seg.head).mpr
      ⟨seg.head_mem, seg.head_isHead⟩⟩
    have hstep := hldOracle_query_costHoare S hSub (.eaQuery seg.src seg.dst t) trivial
      (EA S.toTemporalForest u seg.dstVert t) (by
        rw [staticPathStep_eaQuery]
        dsimp only [hldOracleStateOf, hSub]
        exact Prod.ext rfl
          ((EA_hldRestrictPath S.toTemporalForest seg.head seg.src seg.dst t).trans
            (by rw [← hsrc]; rfl)))
    refine costHoare_bind_val hstep
      (next := fun _ => rest.length * (210 * logBound S.toTemporalForest.totalLabels)) ?_
      (fun _ _ _ _ => by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    exact (ih seg.dstVert w (EA S.toTemporalForest u seg.dstVert t) hrest).consequence
      (fun _ h => h)
      (fun r s' ⟨hr, hs'⟩ =>
        ⟨hr.trans (EA_split_ancestor S.toTemporalForest hanc1 hanc2 t).symm, hs'⟩)
      (fun _ _ => le_rfl)

private theorem hldFoldEA_down_spec {F : RootedForest V} (S : StaticTemporalForestState F) :
    ∀ (segs : List (HLDSegment F)) (v w : V) (t : ExtInt),
      hldChainValid F v w segs →
      StateTransitionSpec.CostHoare (hldOracleCharge F)
        (fun s => s = hldOracleStateOf S)
        (hldFoldEA F (segs.reverse.map HLDSegment.rev) t)
        (fun r s' => r = EA S.toTemporalForest w v t ∧ s' = hldOracleStateOf S)
        (fun _ => segs.length * (210 * logBound S.toTemporalForest.totalLabels)) := by
  intro segs
  induction segs with
  | nil =>
    intro v w t hval
    have heq : v = w := hval
    subst heq
    exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
      ⟨(EA_self S.toTemporalForest v t).symm, hs⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | cons seg rest ih =>
    intro v w t ⟨hsrc, hanc1, hanc2, hrest⟩
    have hfold_append : ∀ (l₁ l₂ : List (HLDSegment F)) (t₀ : ExtInt),
        hldFoldEA F (l₁ ++ l₂) t₀ = (hldFoldEA F l₁ t₀).bind (fun t₁ => hldFoldEA F l₂ t₁) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ t₀; simp [hldFoldEA]
      | cons a as iha =>
        intro l₂ t₀
        simp only [List.cons_append, hldFoldEA]
        rw [PFunctor.FreeM.bind_assoc]
        congr 1; funext x; exact iha l₂ x
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [hfold_append]
    let hSub : HLDHead F := ⟨seg.head, (mem_hldHeadsFinset_iff F seg.head).mpr
      ⟨seg.head_mem, seg.head_isHead⟩⟩
    refine costHoare_bind_val (ih seg.dstVert w t hrest)
      (next := fun _ => 210 * logBound S.toTemporalForest.totalLabels) ?_
      (fun _ _ _ _ => by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    unfold hldFoldEA
    have hstep := hldOracle_query_costHoare S hSub
      (.eaQuery seg.dst seg.src (EA S.toTemporalForest w seg.dstVert t)) trivial
      (EA S.toTemporalForest w v t) (by
        rw [staticPathStep_eaQuery]
        dsimp only [hldOracleStateOf, hSub]
        refine Prod.ext rfl
          ((EA_hldRestrictPath S.toTemporalForest seg.head seg.dst seg.src _).trans ?_)
        change EA S.toTemporalForest seg.dstVert seg.srcVert _ = _
        rw [hsrc]
        exact (EA_split_descendant S.toTemporalForest hanc2 hanc1 t).symm)
    refine costHoare_bind_val hstep (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
    exact StateTransitionSpec.CostHoare.pure _ fun _ hs => ⟨rfl, hs⟩

private theorem hldFoldLD_up_spec {F : RootedForest V} (S : StaticTemporalForestState F) :
    ∀ (segs : List (HLDSegment F)) (u w : V) (t : ExtInt),
      hldChainValid F u w segs →
      StateTransitionSpec.CostHoare (hldOracleCharge F)
        (fun s => s = hldOracleStateOf S)
        (hldFoldLD F segs t)
        (fun r s' => r = LD S.toTemporalForest u w t ∧ s' = hldOracleStateOf S)
        (fun _ => segs.length * (210 * logBound S.toTemporalForest.totalLabels)) := by
  intro segs
  induction segs with
  | nil =>
    intro u w t hval
    have heq : u = w := hval
    subst heq
    exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
      ⟨(LD_self S.toTemporalForest u t).symm, hs⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | cons seg rest ih =>
    intro u w t ⟨hsrc, hanc1, hanc2, hrest⟩
    let hSub : HLDHead F := ⟨seg.head, (mem_hldHeadsFinset_iff F seg.head).mpr
      ⟨seg.head_mem, seg.head_isHead⟩⟩
    unfold hldFoldLD
    refine costHoare_bind_val (ih seg.dstVert w t hrest)
      (next := fun _ => 210 * logBound S.toTemporalForest.totalLabels) ?_
      (fun _ _ _ _ => by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    exact hldOracle_query_costHoare S hSub
      (.ldQuery seg.src seg.dst (LD S.toTemporalForest seg.dstVert w t)) trivial
      (LD S.toTemporalForest u w t) (by
        rw [staticPathStep_ldQuery]
        dsimp only [hldOracleStateOf, hSub]
        refine Prod.ext rfl
          ((LD_hldRestrictPath S.toTemporalForest seg.head seg.src seg.dst _).trans ?_)
        change LD S.toTemporalForest seg.srcVert seg.dstVert _ = _
        rw [hsrc]
        exact (LD_split_ancestor S.toTemporalForest hanc1 hanc2 t).symm)

private theorem hldFoldLD_down_spec {F : RootedForest V} (S : StaticTemporalForestState F) :
    ∀ (segs : List (HLDSegment F)) (v w : V) (t : ExtInt),
      hldChainValid F v w segs →
      StateTransitionSpec.CostHoare (hldOracleCharge F)
        (fun s => s = hldOracleStateOf S)
        (hldFoldLD F (segs.reverse.map HLDSegment.rev) t)
        (fun r s' => r = LD S.toTemporalForest w v t ∧ s' = hldOracleStateOf S)
        (fun _ => segs.length * (210 * logBound S.toTemporalForest.totalLabels)) := by
  intro segs
  induction segs with
  | nil =>
    intro v w t hval
    have heq : v = w := hval
    subst heq
    exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
      ⟨(LD_self S.toTemporalForest v t).symm, hs⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | cons seg rest ih =>
    intro v w t ⟨hsrc, hanc1, hanc2, hrest⟩
    have hfold_append : ∀ (l₁ l₂ : List (HLDSegment F)) (t₀ : ExtInt),
        hldFoldLD F (l₁ ++ l₂) t₀ = (hldFoldLD F l₂ t₀).bind (fun t₁ => hldFoldLD F l₁ t₁) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ t₀; simp [hldFoldLD]
      | cons a as iha =>
        intro l₂ t₀
        simp only [List.cons_append, hldFoldLD]
        rw [iha l₂ t₀, PFunctor.FreeM.bind_assoc]
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [hfold_append]
    let hSub : HLDHead F := ⟨seg.head, (mem_hldHeadsFinset_iff F seg.head).mpr
      ⟨seg.head_mem, seg.head_isHead⟩⟩
    have hstep : StateTransitionSpec.CostHoare (hldOracleCharge F)
        (fun s => s = hldOracleStateOf S)
        (hldFoldLD F [seg.rev] t)
        (fun r s' => r = LD S.toTemporalForest seg.dstVert v t ∧ s' = hldOracleStateOf S)
        (fun _ => 210 * logBound S.toTemporalForest.totalLabels) := by
      unfold hldFoldLD
      refine costHoare_bind_val (StateTransitionSpec.CostHoare.pure t fun _ hs => ⟨rfl, hs⟩)
        (next := fun _ => 210 * logBound S.toTemporalForest.totalLabels) ?_
        (fun _ _ _ _ => by omega)
      exact hldOracle_query_costHoare S hSub (.ldQuery seg.dst seg.src t) trivial
        (LD S.toTemporalForest seg.dstVert v t) (by
          rw [staticPathStep_ldQuery]
          dsimp only [hldOracleStateOf, hSub]
          exact Prod.ext rfl
            ((LD_hldRestrictPath S.toTemporalForest seg.head seg.dst seg.src t).trans
              (by rw [← hsrc]; rfl)))
    refine costHoare_bind_val hstep
      (next := fun _ => rest.length * (210 * logBound S.toTemporalForest.totalLabels)) ?_
      (fun _ _ _ _ => by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    exact (ih seg.dstVert w (LD S.toTemporalForest seg.dstVert v t) hrest).consequence
      (fun _ h => h)
      (fun r s' ⟨hr, hs'⟩ =>
        ⟨hr.trans (LD_split_descendant S.toTemporalForest hanc2 hanc1 t).symm, hs'⟩)
      (fun _ _ => le_rfl)

private theorem hldFoldEA_between_spec {F : RootedForest V} (S : StaticTemporalForestState F)
    {u v w : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) (hw : F.lca u v = some w) (t : ExtInt) :
    StateTransitionSpec.CostHoare (hldOracleCharge F)
      (fun s => s = hldOracleStateOf S)
      (hldFoldEA F (hldSegmentsBetween F hu hv hw) t)
      (fun r s' => r = EA S.toTemporalForest u v t ∧ s' = hldOracleStateOf S)
      (fun _ => (2 * Nat.log 2 F.verts.card + 2) *
        (210 * logBound S.toTemporalForest.totalLabels)) := by
  have hfold_append : ∀ (l₁ l₂ : List (HLDSegment F)) (t₀ : ExtInt),
      hldFoldEA F (l₁ ++ l₂) t₀ = (hldFoldEA F l₁ t₀).bind (fun t₁ => hldFoldEA F l₂ t₁) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ t₀; simp [hldFoldEA]
    | cons a as iha =>
      intro l₂ t₀; simp only [List.cons_append, hldFoldEA]
      rw [PFunctor.FreeM.bind_assoc]; congr 1; funext x; exact iha l₂ x
  have hwu := (F.lca_eq_some_iff.mp hw).1
  have hwv := (F.lca_eq_some_iff.mp hw).2.1
  have hr : F.rootOf u = F.rootOf v := by
    by_contra hne; have hnone := F.lca_eq_none_iff.mpr hne; rw [hw] at hnone; cases hnone
  have hw_mem : w ∈ (F.pathBetween hr).support := F.lca_mem_pathBetween_support hw hr
  unfold hldSegmentsBetween
  rw [hfold_append]
  have h1 := hldFoldEA_up_spec S (hldDecomposeUp F w u hu hwu) u w t
    (hldDecomposeUp_spec F w u hu hwu).1
  have hlen1 := hldDecomposeUp_length_le F w u hu hwu
  have hlen2 := hldDecomposeUp_length_le F w v hv hwv
  refine costHoare_bind_val h1
    (next := fun _ => (hldDecomposeUp F w v hv hwv).length *
      (210 * logBound S.toTemporalForest.totalLabels)) ?_ (fun _ _ _ _ => by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega))
  exact (hldFoldEA_down_spec S (hldDecomposeUp F w v hv hwv) v w (EA S.toTemporalForest u w t)
    (hldDecomposeUp_spec F w v hv hwv).1).consequence (fun _ h => h)
    (fun r s' ⟨hr', hs'⟩ => ⟨hr'.trans (EA_split S.toTemporalForest hr hw_mem t).symm, hs'⟩)
    (fun _ _ => le_rfl)

private theorem hldFoldLD_between_spec {F : RootedForest V} (S : StaticTemporalForestState F)
    {u v w : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) (hw : F.lca u v = some w) (t : ExtInt) :
    StateTransitionSpec.CostHoare (hldOracleCharge F)
      (fun s => s = hldOracleStateOf S)
      (hldFoldLD F (hldSegmentsBetween F hu hv hw) t)
      (fun r s' => r = LD S.toTemporalForest u v t ∧ s' = hldOracleStateOf S)
      (fun _ => (2 * Nat.log 2 F.verts.card + 2) *
        (210 * logBound S.toTemporalForest.totalLabels)) := by
  have hfold_append : ∀ (l₁ l₂ : List (HLDSegment F)) (t₀ : ExtInt),
      hldFoldLD F (l₁ ++ l₂) t₀ = (hldFoldLD F l₂ t₀).bind (fun t₁ => hldFoldLD F l₁ t₁) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ t₀; simp [hldFoldLD]
    | cons a as iha =>
      intro l₂ t₀; simp only [List.cons_append, hldFoldLD]
      rw [iha l₂ t₀, PFunctor.FreeM.bind_assoc]
  have hwu := (F.lca_eq_some_iff.mp hw).1
  have hwv := (F.lca_eq_some_iff.mp hw).2.1
  have hr : F.rootOf u = F.rootOf v := by
    by_contra hne; have hnone := F.lca_eq_none_iff.mpr hne; rw [hw] at hnone; cases hnone
  have hw_mem : w ∈ (F.pathBetween hr).support := F.lca_mem_pathBetween_support hw hr
  unfold hldSegmentsBetween
  rw [hfold_append]
  have h1 := hldFoldLD_down_spec S (hldDecomposeUp F w v hv hwv) v w t
    (hldDecomposeUp_spec F w v hv hwv).1
  have hlen1 := hldDecomposeUp_length_le F w u hu hwu
  have hlen2 := hldDecomposeUp_length_le F w v hv hwv
  refine costHoare_bind_val h1
    (next := fun _ => (hldDecomposeUp F w u hu hwu).length *
      (210 * logBound S.toTemporalForest.totalLabels)) ?_ (fun _ _ _ _ => by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega))
  exact (hldFoldLD_up_spec S (hldDecomposeUp F w u hu hwu) u w (LD S.toTemporalForest w v t)
    (hldDecomposeUp_spec F w u hu hwu).1).consequence (fun _ h => h)
    (fun r s' ⟨hr', hs'⟩ => ⟨hr'.trans (LD_split S.toTemporalForest hr hw_mem t).symm, hs'⟩)
    (fun _ _ => le_rfl)

private theorem staticForestHLD_step_costHoare {F : RootedForest V}
    (S : StaticTemporalForestState F) (o : StaticForestHLDOp V) (hv : staticForestHLDValid S o) :
    StateTransitionSpec.CostHoare (hldOracleCharge F)
      (fun s => s = hldOracleStateOf S)
      (staticForestHLDMethods F o)
      (fun a s' => a = (staticForestHLDStep S o).2 ∧
        s' = hldOracleStateOf (staticForestHLDStep S o).1)
      (fun _ => hldUpperCharge S o) := by
  have hEA_top_notMem : ∀ u v t, u ≠ v → (¬(u ∈ F.verts ∧ v ∈ F.verts) ∨ F.lca u v = none) →
      EA S.toTemporalForest u v t = ⊤ := by
    intro u v t huv hcond
    rw [EA_eq_latEA_toLatency, latEA_eq_top_iff S.toTemporalForest.toLatency huv t]
    intro π
    have hr : F.rootOf u = F.rootOf v := F.reachable_iff_rootOf_eq.mp ⟨π.walk⟩
    rcases hcond with hnm | hnone
    · cases hwalk : π.walk with
      | nil => exact (huv rfl).elim
      | @cons _ b _ hadj _ =>
        have hu : u ∈ F.verts := by
          rcases F.toSimpleGraph_adj_iff.mp hadj with h1 | h2
          · exact F.mem_of_parent_some h1
          · exact F.parent_mem h2
        have hv_m : v ∈ F.verts := by
          cases hrev : π.walk.reverse with
          | nil => exact (huv rfl).elim
          | @cons _ c _ hadj2 _ =>
            rcases F.toSimpleGraph_adj_iff.mp hadj2 with h1 | h2
            · exact F.mem_of_parent_some h1
            · exact F.parent_mem h2
        exact (hnm ⟨hu, hv_m⟩).elim
    · exact ((F.lca_eq_none_iff.mp hnone) hr).elim
  have hLD_bot_notMem : ∀ u v t, u ≠ v → (¬(u ∈ F.verts ∧ v ∈ F.verts) ∨ F.lca u v = none) →
      LD S.toTemporalForest u v t = ⊥ := by
    intro u v t huv hcond
    rw [lemma_LD_eq_minusEA]
    have htop : EA S.toTemporalForest.neg v u (negExtInt t) = ⊤ := by
      have hcond' : ¬(v ∈ F.verts ∧ u ∈ F.verts) ∨ F.lca v u = none := by
        rcases hcond with h1 | h2
        · exact Or.inl fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        · exact Or.inr (F.lca_eq_none_iff.mpr (Ne.symm (F.lca_eq_none_iff.mp h2)))
      rw [EA_eq_latEA_toLatency,
        latEA_eq_top_iff S.toTemporalForest.neg.toLatency (Ne.symm huv)]
      intro π
      have hr : F.rootOf v = F.rootOf u := F.reachable_iff_rootOf_eq.mp ⟨π.walk⟩
      rcases hcond' with hnm | hnone
      · cases hwalk : π.walk with
        | nil => exact ((Ne.symm huv) rfl).elim
        | @cons _ b _ hadj _ =>
          have hv_m : v ∈ F.verts := by
            rcases F.toSimpleGraph_adj_iff.mp hadj with h1 | h2
            · exact F.mem_of_parent_some h1
            · exact F.parent_mem h2
          have hu_m : u ∈ F.verts := by
            cases hrev : π.walk.reverse with
            | nil => exact ((Ne.symm huv) rfl).elim
            | @cons _ c _ hadj2 _ =>
              rcases F.toSimpleGraph_adj_iff.mp hadj2 with h1 | h2
              · exact F.mem_of_parent_some h1
              · exact F.parent_mem h2
          exact (hnm ⟨hv_m, hu_m⟩).elim
      · exact ((F.lca_eq_none_iff.mp hnone) hr).elim
    rw [htop]; rfl
  cases o with
  | eaQuery u v t =>
    dsimp only [staticForestHLDMethods, staticForestHLDStep, hldUpperCharge]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
        ⟨(EA_self S.toTemporalForest u t).symm, hs⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    · simp only [huv, ↓reduceIte]
      by_cases hmem : u ∈ F.verts ∧ v ∈ F.verts
      · rw [dite_eq_left_of_eq_true (eq_true hmem)]
        split
        · rename_i hw
          exact (StateTransitionSpec.CostHoare.pure ⊤ fun _ hs =>
            ⟨(hEA_top_notMem u v t huv (Or.inr hw)).symm, hs⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · rename_i w hw
          exact hldFoldEA_between_spec S hmem.1 hmem.2 hw t
      · rw [dite_eq_right_of_eq_false (eq_false hmem)]
        exact (StateTransitionSpec.CostHoare.pure ⊤ fun _ hs =>
          ⟨(hEA_top_notMem u v t huv (Or.inl hmem)).symm, hs⟩).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | ldQuery u v t =>
    dsimp only [staticForestHLDMethods, staticForestHLDStep, hldUpperCharge]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure t fun _ hs =>
        ⟨(LD_self S.toTemporalForest u t).symm, hs⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    · simp only [huv, ↓reduceIte]
      by_cases hmem : u ∈ F.verts ∧ v ∈ F.verts
      · rw [dite_eq_left_of_eq_true (eq_true hmem)]
        split
        · rename_i hw
          exact (StateTransitionSpec.CostHoare.pure ⊥ fun _ hs =>
            ⟨(hLD_bot_notMem u v t huv (Or.inr hw)).symm, hs⟩).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · rename_i w hw
          exact hldFoldLD_between_spec S hmem.1 hmem.2 hw t
      · rw [dite_eq_right_of_eq_false (eq_false hmem)]
        exact (StateTransitionSpec.CostHoare.pure ⊥ fun _ hs =>
          ⟨(hLD_bot_notMem u v t huv (Or.inl hmem)).symm, hs⟩).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | reachQuery u v t_d t_a =>
    dsimp only [staticForestHLDMethods, staticForestHLDStep, hldUpperCharge]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      exact (StateTransitionSpec.CostHoare.pure _ fun _ hs => by
        refine ⟨Bool.eq_iff_iff.mpr ?_, hs⟩
        simp only [decide_eq_true_eq, temporalReachable_iff_toLatency,
          latencyTemporalReachable_iff, ↓reduceIte]).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    · simp only [huv, ↓reduceIte]
      by_cases hmem : u ∈ F.verts ∧ v ∈ F.verts
      · rw [dite_eq_left_of_eq_true (eq_true hmem)]
        split
        · rename_i hw
          exact (StateTransitionSpec.CostHoare.pure false fun _ hs => by
            refine ⟨Bool.eq_iff_iff.mpr ?_, hs⟩
            simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff,
              temporalReachable_iff_toLatency, latTemporalReachable_iff_latEA_le _ huv,
              ← EA_eq_latEA_toLatency]
            intro h; exact h.2 (hEA_top_notMem u v t_d huv (Or.inr hw))).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        · rename_i w hw
          refine costHoare_bind_val (hldFoldEA_between_spec S hmem.1 hmem.2 hw t_d)
            (next := fun _ => 0) ?_ (fun _ _ _ _ => by omega)
          exact StateTransitionSpec.CostHoare.pure _ fun _ hs => by
            refine ⟨Bool.eq_iff_iff.mpr ?_, hs⟩
            simp only [decide_eq_true_eq, temporalReachable_iff_toLatency,
              latTemporalReachable_iff_latEA_le _ huv, ← EA_eq_latEA_toLatency]
      · rw [dite_eq_right_of_eq_false (eq_false hmem)]
        exact (StateTransitionSpec.CostHoare.pure false fun _ hs => by
          refine ⟨Bool.eq_iff_iff.mpr ?_, hs⟩
          simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff,
            temporalReachable_iff_toLatency, latTemporalReachable_iff_latEA_le _ huv,
            ← EA_eq_latEA_toLatency]
          intro h; exact h.2 (hEA_top_notMem u v t_d huv (Or.inl hmem))).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | addLabel u ℓ =>
    obtain ⟨hp, hnot⟩ := hv
    dsimp only [staticForestHLDMethods, staticForestHLDStep, hldUpperCharge]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    have hspec := F.chainHead_spec u
    have hu : u ∈ F.verts := by
      cases hpu : F.parent u with
      | none => exact (hp hpu).elim
      | some p => exact F.mem_of_parent_some hpu
    have hu_mem : u ∈ F.extPathVerts (F.chainHead u) :=
      (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
    let hSub : HLDHead F := ⟨F.chainHead u,
      (mem_hldHeadsFinset_iff F (F.chainHead u)).mpr ⟨hspec.2.2 hu, hspec.1⟩⟩
    let idx := F.extPathIdx (F.chainHead u) u hu_mem
    have hidx_lt : idx.val + 1 < F.extPathLen (F.chainHead u) := by
      obtain ⟨i, hi, hget⟩ := (F.extPathVerts_nonLast_iff hspec.1 u).mpr ⟨hp, rfl⟩
      have heq : idx.val = i.val :=
        Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup _))
          ((F.extPathVerts_get_idx hu_mem).trans hget.symm))
      omega
    exact (StateTransitionSpec.CostHoare.call_ofFn (D := hldOracleSpec F)
      (charge := hldOracleCharge F) ⟨hSub, .addLabel idx ℓ⟩
      fun s hs => by
        subst hs
        refine ⟨⟨hidx_lt, ?_⟩, rfl, ?_⟩
        · dsimp only [hldOracleStateOf, StaticTemporalForestState.toTemporalForest, hSub]
          rw [hldRestrictPath_labels]
          simp only [hidx_lt, ↓reduceIte, idx]
          exact (F.extPathVerts_get_idx hu_mem).symm ▸ hnot
        · funext h'
          dsimp only [StateTransitionSpec.stepFn, hldOracleStep]
          rw [staticPathStep_addLabel]
          dsimp only [hldOracleStateOf]
          by_cases heqh : h' = hSub
          · subst heqh; simp only [Function.update_self]
            apply TemporalPathState.ext; funext i
            dsimp only [hldOracleStateOf, StaticTemporalForestState.addLabel,
              StaticTemporalForestState.toTemporalForest, hSub]
            simp only [TemporalPathState.addLabel_labels, hldRestrictPath_labels]
            rw [dite_eq_left_of_eq_true (eq_true hp)]; simp only [hidx_lt, ↓reduceIte]
            by_cases hi : i = idx
            · subst hi
              simp only [↓reduceIte, hidx_lt]
              rw [F.extPathVerts_get_idx hu_mem]; simp
            · have hne_v : (F.extPathVerts (F.chainHead u))[i.val] ≠ u := fun h =>
                hi ((List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup (F.chainHead u)))
                  (h.trans (F.extPathVerts_get_idx hu_mem).symm))
              by_cases hilt : i.val + 1 < F.extPathLen (F.chainHead u)
              · simp [hi, hilt, hne_v]
              · simp [hi, hilt]
          · simp only [Function.update_of_ne heqh]
            apply TemporalPathState.ext; funext i
            dsimp only [hldOracleStateOf, StaticTemporalForestState.addLabel,
              StaticTemporalForestState.toTemporalForest]
            simp only [hldRestrictPath_labels]
            rw [dite_eq_left_of_eq_true (eq_true hp)]
            by_cases hilt : i.val + 1 < F.extPathLen h'.1
            · have hne_v : (F.extPathVerts h'.1)[i.val] ≠ u := fun h => by
                have hhd' := (mem_hldHeadsFinset_iff F h'.1).mp h'.2
                have hch := ((F.extPathVerts_nonLast_iff hhd'.2 u).mp ⟨i, hilt, h⟩).2
                exact heqh (Subtype.ext hch.symm)
              simp [hilt, hne_v]
            · simp [hilt]).consequence
      (fun _ h => h) (fun _ _ h => h) fun s hs => by
        subst hs; dsimp only [hldOracleCharge]
        rw [staticPathUpperCharge_eq]; dsimp only [hldOracleStateOf]
        exact Nat.mul_le_mul_left 210 (logBound_mono (hld_path_totalLabels_le S hSub))
  | delLabel u ℓ =>
    obtain ⟨hp, hmem_ℓ⟩ := hv
    dsimp only [staticForestHLDMethods, staticForestHLDStep, hldUpperCharge]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    have hspec := F.chainHead_spec u
    have hu : u ∈ F.verts := by
      cases hpu : F.parent u with
      | none => exact (hp hpu).elim
      | some p => exact F.mem_of_parent_some hpu
    have hu_mem : u ∈ F.extPathVerts (F.chainHead u) :=
      (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
    let hSub : HLDHead F := ⟨F.chainHead u,
      (mem_hldHeadsFinset_iff F (F.chainHead u)).mpr ⟨hspec.2.2 hu, hspec.1⟩⟩
    let idx := F.extPathIdx (F.chainHead u) u hu_mem
    have hidx_lt : idx.val + 1 < F.extPathLen (F.chainHead u) := by
      obtain ⟨i, hi, hget⟩ := (F.extPathVerts_nonLast_iff hspec.1 u).mpr ⟨hp, rfl⟩
      have heq : idx.val = i.val :=
        Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup _))
          ((F.extPathVerts_get_idx hu_mem).trans hget.symm))
      omega
    exact (StateTransitionSpec.CostHoare.call_ofFn (D := hldOracleSpec F)
      (charge := hldOracleCharge F) ⟨hSub, .delLabel idx ℓ⟩
      fun s hs => by
        subst hs
        refine ⟨⟨hidx_lt, ?_⟩, rfl, ?_⟩
        · dsimp only [hldOracleStateOf, StaticTemporalForestState.toTemporalForest, hSub]
          rw [hldRestrictPath_labels]
          simp only [hidx_lt, ↓reduceIte, idx]
          exact (F.extPathVerts_get_idx hu_mem).symm ▸ hmem_ℓ
        · funext h'
          dsimp only [StateTransitionSpec.stepFn, hldOracleStep]
          rw [staticPathStep_delLabel]
          dsimp only [hldOracleStateOf]
          by_cases heqh : h' = hSub
          · subst heqh; simp only [Function.update_self]
            apply TemporalPathState.ext; funext i
            dsimp only [hldOracleStateOf, StaticTemporalForestState.delLabel,
              StaticTemporalForestState.toTemporalForest, hSub]
            simp only [TemporalPathState.delLabel_labels, hldRestrictPath_labels]
            rw [dite_eq_left_of_eq_true (eq_true hp)]; simp only [hidx_lt, ↓reduceIte]
            by_cases hi : i = idx
            · subst hi
              simp only [↓reduceIte, hidx_lt]
              rw [F.extPathVerts_get_idx hu_mem]; simp
            · have hne_v : (F.extPathVerts (F.chainHead u))[i.val] ≠ u := fun h =>
                hi ((List.nodup_iff_injective_getElem.mp (F.extPathVerts_nodup (F.chainHead u)))
                  (h.trans (F.extPathVerts_get_idx hu_mem).symm))
              by_cases hilt : i.val + 1 < F.extPathLen (F.chainHead u)
              · simp [hi, hilt, hne_v]
              · simp [hi, hilt]
          · simp only [Function.update_of_ne heqh]
            apply TemporalPathState.ext; funext i
            dsimp only [hldOracleStateOf, StaticTemporalForestState.delLabel,
              StaticTemporalForestState.toTemporalForest]
            simp only [hldRestrictPath_labels]
            rw [dite_eq_left_of_eq_true (eq_true hp)]
            by_cases hilt : i.val + 1 < F.extPathLen h'.1
            · have hne_v : (F.extPathVerts h'.1)[i.val] ≠ u := fun h => by
                have hhd' := (mem_hldHeadsFinset_iff F h'.1).mp h'.2
                have hch := ((F.extPathVerts_nonLast_iff hhd'.2 u).mp ⟨i, hilt, h⟩).2
                exact heqh (Subtype.ext hch.symm)
              simp [hilt, hne_v]
            · simp [hilt]).consequence
      (fun _ h => h) (fun _ _ h => h) fun s hs => by
        subst hs; dsimp only [hldOracleCharge]
        rw [staticPathUpperCharge_eq]; dsimp only [hldOracleStateOf]
        exact Nat.mul_le_mul_left 210 (logBound_mono (hld_path_totalLabels_le S hSub))

private theorem staticForestHLD_step_all {F : RootedForest V} {s : (hldOracleSpec F).State}
    (o : StaticForestHLDOp V) (hi : staticForestHLDInv F s)
    (hv : (staticForestHLDSpec F).valid (staticForestHLDAbs F s) o) :
    (hldOracleSpec F).ValidHistory s
      ((hldOracleSpec F).clientHistory s (staticForestHLDMethods F o)) ∧
    (staticForestHLDSpec F).stepFn (staticForestHLDAbs F s) o =
      (staticForestHLDAbs F ((hldOracleSpec F).clientState s (staticForestHLDMethods F o)),
        (hldOracleSpec F).clientResult s (staticForestHLDMethods F o)) ∧
    staticForestHLDInv F ((hldOracleSpec F).clientState s (staticForestHLDMethods F o)) ∧
    (hldOracleSpec F).totalCost (hldOracleCharge F) s
      ((hldOracleSpec F).clientHistory s (staticForestHLDMethods F o)) ≤
      hldUpperCharge (staticForestHLDAbs F s) o := by
  have hch := staticForestHLD_step_costHoare (staticForestHLDAbs F s) o hv
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
  obtain ⟨hvh, ha, hs'⟩ := hch.1 s hi
  have habs' : staticForestHLDAbs F
      ((hldOracleSpec F).clientState s (staticForestHLDMethods F o)) =
      (staticForestHLDStep (staticForestHLDAbs F s) o).1 := by
    rw [hs']; exact staticForestHLDAbs_of_stateOf _
  refine ⟨hvh, Prod.ext habs'.symm ha.symm, ?_, hch.2 s hi⟩
  unfold staticForestHLDInv; rw [habs']; exact hs'

/-- Verified HLD `Cslib.DataStructure.Refinement` composing `staticForestHLDSpec F` over the
indexed family of Theorem 1 (`thm_static_path`) oracles (`apx:heavy_light_decomposition`). -/
noncomputable def staticForestHLDRefinement (F : RootedForest V) :
    Refinement (staticForestHLDSpec F) (hldOracleSpec F) :=
  Refinement.ofFn (staticForestHLDMethods F) (staticForestHLDInv F) (staticForestHLDAbs F)
    (fun o hi hv => (staticForestHLD_step_all o hi hv).1)
    (fun o hi hv => ⟨(staticForestHLD_step_all o hi hv).2.1,
      (staticForestHLD_step_all o hi hv).2.2.1⟩)

/-- Worst-case `Module.ChargeBound` for `staticForestHLDRefinement F`. -/
theorem staticForestHLD_chargeBound (F : RootedForest V) :
    (staticForestHLDRefinement F).toModule.ChargeBound
      (hldOracleCharge F) (hldUpperCharge (F := F)) :=
  (Refinement.Amortized.ofFn (M := staticForestHLDRefinement F)
    (lower := hldOracleCharge F) (upper := hldUpperCharge (F := F))
    (potential := fun _ => 0) fun o hi hv => by
      dsimp only [staticForestHLDRefinement, Refinement.ofFn] at hi hv ⊢
      simpa using (staticForestHLD_step_all o hi hv).2.2.2).chargeBound

/-- Concrete initial state built by running `buildStaticPath` on every extended heavy path `P_h`.
-/
noncomputable def buildStaticForestHLD {F : RootedForest V} (S : StaticTemporalForestState F) :
    ∀ h : HLDHead F, (staticPathLowerSpec (F.extPathLen h.1)).State :=
  fun h => buildStaticPath (hldRestrictPath S.toTemporalForest h.1)

/-- Linear space of the HLD static-forest structure (`n` HLD/LCA metadata + sum of `staticPathSpace`
across all `𝒪_h`, `main.tex:635`). -/
noncomputable def hldSpace (F : RootedForest V)
    (c : ∀ h : HLDHead F, (staticPathLowerSpec (F.extPathLen h.1)).State) : ℕ :=
  F.verts.card + (hldHeadsFinset F).attach.sum (fun h => staticPathSpace (F.extPathLen h.1) (c h))

/-- Construction cost (`O(n)` HLD/LCA + sum of `buildStaticPathCost` across all `𝒪_h`). -/
noncomputable def hldBuildCost {F : RootedForest V} (S : StaticTemporalForestState F) : ℕ :=
  F.verts.card + (hldHeadsFinset F).sum
    (fun h => buildStaticPathCost (hldRestrictPath S.toTemporalForest h))

/-- **Appendix A Theorem (`\label{apx:heavy_light_decomposition}`, `main.tex:619-658`)**:
For any static rooted temporal forest `F` on `n = |V(F)|` vertices, the heavy-light decomposition
data structure composed directly over Theorem 1 (`thm_static_path`) uses linear space `≤ n + 8M`,
builds in `O(n + M log L)` time (`≤ 9n + 4M(2⌊log₂(L+1)⌋ + 1)`), and realizes
`staticForestHLDSpec F` on `hldOracleImpl F` with worst-case `O(log M)` label updates and
worst-case `O(log n · log M)` EA, LD, and reachability queries. -/
theorem thm_heavy_light_static_forest (F : RootedForest V) :
    (∀ S : StaticTemporalForestState F,
      ((staticForestHLDRefinement F).toModule.realize (hldOracleImpl F)).rep S
        (buildStaticForestHLD S) ∧
      hldSpace F (buildStaticForestHLD S) ≤ F.verts.card + 8 * S.toTemporalForest.totalLabels ∧
      hldBuildCost S ≤
        9 * F.verts.card +
        4 * S.toTemporalForest.totalLabels *
          (2 * Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) + 1)) ∧
    (∀ S c,
      ((staticForestHLDRefinement F).toModule.realize (hldOracleImpl F)).rep S c →
      hldSpace F c ≤ F.verts.card + 8 * S.toTemporalForest.totalLabels) ∧
    (staticForestHLDRefinement F).toModule.ChargeBound
      (hldOracleCharge F) (hldUpperCharge (F := F)) ∧
    Bound ((staticForestHLDRefinement F).toModule.realize (hldOracleImpl F))
      (total (total id)) (hldUpperCharge (F := F)) := by
  have hspace_rep : ∀ S c,
      ((staticForestHLDRefinement F).toModule.realize (hldOracleImpl F)).rep S c →
      hldSpace F c ≤ F.verts.card + 8 * S.toTemporalForest.totalLabels := by
    intro S c ⟨s, ⟨hinv, habs⟩, hrep⟩
    have hs_eq : s = hldOracleStateOf S := by rw [← habs]; exact hinv
    unfold hldSpace
    have hsum : (hldHeadsFinset F).attach.sum
        (fun h => staticPathSpace (F.extPathLen h.1) (c h)) ≤
        8 * S.toTemporalForest.totalLabels := by
      rw [← hld_sum_totalLabels S, Finset.mul_sum, ← Finset.sum_attach (hldHeadsFinset F)]
      refine Finset.sum_le_sum fun h _ => ?_
      obtain ⟨e_h, ⟨hinv_h, habs_h⟩, hrep_h⟩ := hrep h
      have he_eq : e_h = c h := (staticPathLowerImpl_rep_iff (F.extPathLen h.1)).mp hrep_h
      rw [← he_eq]
      have hsp := (thm_static_path (F.extPathLen h.1)).2.1 e_h
        (staticPathRefinement_inv_iff.mp hinv_h)
      rw [← staticPathRefinement_abs_eq] at hsp
      rwa [habs_h, hs_eq] at hsp
    omega
  refine ⟨fun S => ?_, hspace_rep, staticForestHLD_chargeBound F,
    Cslib.DataStructure.Module.ChargeBound.realize (staticForestHLD_chargeBound F)
      (R := hldOracleImpl F) (hldOracleImpl_bound F)⟩
  have hrep_build : ((staticForestHLDRefinement F).toModule.realize (hldOracleImpl F)).rep S
      (buildStaticForestHLD S) := by
    refine ⟨hldOracleStateOf S, ⟨?_, staticForestHLDAbs_of_stateOf S⟩, fun h => ?_⟩
    · dsimp only [staticForestHLDRefinement, Refinement.ofFn]
      unfold staticForestHLDInv; rw [staticForestHLDAbs_of_stateOf S]
    · refine ⟨buildStaticPath (hldRestrictPath S.toTemporalForest h.1),
        ((thm_static_path (F.extPathLen h.1)).1 _).1, ?_⟩
      exact (staticPathLowerImpl_rep_iff (F.extPathLen h.1)).mpr rfl
  have hcost : hldBuildCost S ≤
      9 * F.verts.card +
      4 * S.toTemporalForest.totalLabels *
        (2 * Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) + 1) := by
    unfold hldBuildCost
    have hsum_le : (hldHeadsFinset F).sum
        (fun h => buildStaticPathCost (hldRestrictPath S.toTemporalForest h)) ≤
        4 * (hldHeadsFinset F).sum (fun h => F.extPathLen h) +
        4 * S.toTemporalForest.totalLabels *
          (2 * Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) + 1) := by
      rw [← hld_sum_totalLabels S, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h hh => ?_
      have h1 := ((thm_static_path (F.extPathLen h)).1
        (hldRestrictPath S.toTemporalForest h)).2.2
      have hL : (hldRestrictPath S.toTemporalForest h).maxEdgeLabels ≤
          S.toTemporalForest.maxEdgeLabels := hld_path_maxEdgeLabels_le S ⟨h, hh⟩
      have hlog : Nat.log 2 ((hldRestrictPath S.toTemporalForest h).maxEdgeLabels + 1) ≤
          Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hL 1)
      have hmul : 4 * (hldRestrictPath S.toTemporalForest h).totalLabels *
            (2 * Nat.log 2 ((hldRestrictPath S.toTemporalForest h).maxEdgeLabels + 1) + 1) ≤
          4 * (hldRestrictPath S.toTemporalForest h).totalLabels *
            (2 * Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc buildStaticPathCost (hldRestrictPath S.toTemporalForest h)
          ≤ 4 * F.extPathLen h + 4 * (hldRestrictPath S.toTemporalForest h).totalLabels *
              (2 * Nat.log 2 ((hldRestrictPath S.toTemporalForest h).maxEdgeLabels + 1) + 1) := h1
        _ ≤ 4 * F.extPathLen h + 4 * (hldRestrictPath S.toTemporalForest h).totalLabels *
              (2 * Nat.log 2 (S.toTemporalForest.maxEdgeLabels + 1) + 1) :=
            Nat.add_le_add_left hmul _
    have hlen_le := hld_sum_extPathLen_le F
    omega
  exact ⟨hrep_build, hspace_rep S _ hrep_build, hcost⟩

end HeavyLightDataStructure

end Papers.arxiv_2409_18750
