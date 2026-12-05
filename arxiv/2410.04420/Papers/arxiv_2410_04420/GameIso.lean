module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04420.ATS
public import Papers.arxiv_2410_04420.AsynGame

/-!
# Isomorphism Invariance of Traces, Asynchronous Games, and ATS Safety Games

This module establishes functorial transport of finite Mazurkiewicz traces (`FinTrace`),
possibly infinite plays (`TraceIdeal`), deadlock-free global safety asynchronous games
(`AsynGame.deadlockFreeSafety`), and global safety ATS games (`ATSGame.safety`) along bijections
of action alphabets and local state spaces preserving process locations, transition relations,
initial states, action ownership, and safe state sets.

These invariance theorems allow the computability reductions in `Undecidability.lean` to work
directly on concrete `Primcodable` finite-integer encodings while inheriting all semantic
equivalences established on the typed constructions in `GridGame.lean` and `AsynReduction.lean`.

## Main results

* `FinTrace.mapLoc`, `FinTrace.mapEquiv`: transport of finite Mazurkiewicz traces along
  location-preserving maps and bijections of actions, preserving projections, prefix order, and
  causal views (`FinTrace.view_mapEquiv`).
* `TraceIdeal.mapEquiv`: transport of trace ideals along action bijections.
* `AsynGame.hasWinningStrategy_deadlockFree_iff_of_equiv`: isomorphism invariance of winning
  strategy existence for deadlock-free global safety asynchronous games.
* `ATSGame.hasWinningStrategy_safety_iff_of_equiv`: isomorphism invariance of winning strategy
  existence for global safety ATS games.
-/

namespace Papers.arxiv_2410_04420

public section

universe u v₁ v₂ w₁ w₂

/-! ### Transport of Finite Traces and Trace Ideals -/

namespace FinTrace

section MapLoc

variable {P : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂}
variable {L₁ : DistAlphabet P Act₁} {L₂ : DistAlphabet P Act₂}

/-- Functorial map of finite Mazurkiewicz traces induced by a location-preserving action map. -/
def mapLoc (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a) :
    FinTrace L₁ → FinTrace L₂ :=
  FinTrace.liftOnSwap (fun w => FinTrace.ofList (w.map f)) fun u v {a b} hab => by
    simp only [List.map_append, List.map_cons, FinTrace.ofList_append, FinTrace.ofList_cons]
    have hab' : L₂.Indep (f a) (f b) := by
      rw [DistAlphabet.indep_iff] at hab ⊢
      rw [hloc a, hloc b]
      exact hab
    rw [← mul_assoc (FinTrace.of (L := L₂) (f a)), FinTrace.of_mul_of_comm hab', mul_assoc]

@[simp]
theorem mapLoc_ofList (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a) (w : List Act₁) :
    mapLoc f hloc (ofList (L := L₁) w) = ofList (L := L₂) (w.map f) := by
  exact liftOnSwap_ofList _ _ w

@[simp]
theorem mapLoc_one (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a) :
    mapLoc f hloc (1 : FinTrace L₁) = 1 := by
  rw [← ofList_nil, mapLoc_ofList, List.map_nil, ofList_nil]

@[simp]
theorem mapLoc_of (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a) (a : Act₁) :
    mapLoc f hloc (of (L := L₁) a) = of (L := L₂) (f a) := by
  rw [← ofList_singleton, mapLoc_ofList, List.map_singleton, ofList_singleton]

theorem mapLoc_mul (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a)
    (t₁ t₂ : FinTrace L₁) :
    mapLoc f hloc (t₁ * t₂) = mapLoc f hloc t₁ * mapLoc f hloc t₂ := by
  obtain ⟨w₁, rfl⟩ := exists_ofList t₁
  obtain ⟨w₂, rfl⟩ := exists_ofList t₂
  rw [← ofList_append, mapLoc_ofList, List.map_append, ofList_append, mapLoc_ofList, mapLoc_ofList]

private theorem projList_map (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a) (p : P) :
    ∀ w : List Act₁, projList L₂ p (w.map f) = (projList L₁ p w).map f
  | [] => by rw [List.map_nil, projList_nil, projList_nil, List.map_nil]
  | a :: w => by
    rw [List.map_cons]
    by_cases hp : p ∈ L₁.loc a
    · have hp' : p ∈ L₂.loc (f a) := by rw [hloc]; exact hp
      rw [projList_cons_mem hp', projList_cons_mem hp, List.map_cons, projList_map f hloc p w]
    · have hp' : p ∉ L₂.loc (f a) := by rw [hloc]; exact hp
      rw [projList_cons_not_mem hp', projList_cons_not_mem hp, projList_map f hloc p w]

theorem proj_mapLoc (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a)
    (p : P) (t : FinTrace L₁) :
    proj p (mapLoc f hloc t) = (proj p t).map f := by
  obtain ⟨w, rfl⟩ := exists_ofList t
  rw [mapLoc_ofList, proj_ofList, proj_ofList, projList_map f hloc p w]

theorem mapLoc_mono (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a)
    {u v : FinTrace L₁} (h : u ≤ v) : mapLoc f hloc u ≤ mapLoc f hloc v := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨mapLoc f hloc r, (mapLoc_mul f hloc u r).symm⟩

end MapLoc

section MapEquiv

variable {P : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂}
variable {L₁ : DistAlphabet P Act₁} {L₂ : DistAlphabet P Act₂}

private theorem hloc_symm (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) :
    ∀ b, L₁.loc (e.symm b) = L₂.loc b := fun b => by
  simpa only [Equiv.apply_symm_apply] using (hloc (e.symm b)).symm

/-- Equivalence of finite trace monoids induced by a location-preserving action bijection. -/
def mapEquiv (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) :
    FinTrace L₁ ≃ FinTrace L₂ where
  toFun := mapLoc e hloc
  invFun := mapLoc e.symm (hloc_symm e hloc)
  left_inv t := by
    obtain ⟨w, rfl⟩ := exists_ofList t
    rw [mapLoc_ofList, mapLoc_ofList, List.map_map]
    have hcomp : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hcomp, List.map_id]
  right_inv t := by
    obtain ⟨w, rfl⟩ := exists_ofList t
    rw [mapLoc_ofList, mapLoc_ofList, List.map_map]
    have hcomp : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [hcomp, List.map_id]

theorem mapEquiv_one (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) :
    mapEquiv e hloc 1 = 1 :=
  mapLoc_one e hloc

theorem mapEquiv_of (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) (a : Act₁) :
    mapEquiv e hloc (of a) = of (e a) :=
  mapLoc_of e hloc a

theorem mapEquiv_mul (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (t₁ t₂ : FinTrace L₁) :
    mapEquiv e hloc (t₁ * t₂) = mapEquiv e hloc t₁ * mapEquiv e hloc t₂ :=
  mapLoc_mul e hloc t₁ t₂

theorem mapEquiv_symm_one (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) :
    (mapEquiv e hloc).symm 1 = 1 :=
  mapLoc_one e.symm (hloc_symm e hloc)

theorem mapEquiv_symm_of (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) (b : Act₂) :
    (mapEquiv e hloc).symm (of b) = of (e.symm b) :=
  mapLoc_of e.symm (hloc_symm e hloc) b

theorem mapEquiv_symm_mul (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (t₁ t₂ : FinTrace L₂) :
    (mapEquiv e hloc).symm (t₁ * t₂) = (mapEquiv e hloc).symm t₁ * (mapEquiv e hloc).symm t₂ :=
  mapLoc_mul e.symm (hloc_symm e hloc) t₁ t₂

theorem proj_mapEquiv (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (p : P) (t : FinTrace L₁) :
    proj p (mapEquiv e hloc t) = (proj p t).map e :=
  proj_mapLoc e hloc p t

theorem mapEquiv_le_iff (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    {u v : FinTrace L₁} :
    mapEquiv e hloc u ≤ mapEquiv e hloc v ↔ u ≤ v := by
  constructor
  · intro h
    have h' : (mapEquiv e hloc).symm (mapEquiv e hloc u) ≤
        (mapEquiv e hloc).symm (mapEquiv e hloc v) :=
      mapLoc_mono e.symm (hloc_symm e hloc) h
    simpa only [Equiv.symm_apply_apply] using h'
  · exact mapLoc_mono e hloc

theorem mapEquiv_symm_le_iff (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    {u v : FinTrace L₂} :
    (mapEquiv e hloc).symm u ≤ (mapEquiv e hloc).symm v ↔ u ≤ v := by
  rw [← mapEquiv_le_iff e hloc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem view_mapLoc_le (f : Act₁ → Act₂) (hloc : ∀ a, L₂.loc (f a) = L₁.loc a)
    (S : Set P) (t : FinTrace L₁) :
    (mapLoc f hloc t).view S ≤ mapLoc f hloc (t.view S) := by
  obtain ⟨r, hr, hdisj⟩ := exists_mul_disjoint_of_view S t
  have hmr : mapLoc f hloc t = mapLoc f hloc (t.view S) * mapLoc f hloc r := by
    rw [← mapLoc_mul, hr]
  rw [hmr, view_mul_of_disjoint]
  · exact view_le S _
  · intro p hp
    rw [proj_mapLoc, hdisj p hp, List.map_nil]

/-- Causal views commute with trace isomorphism. -/
theorem view_mapEquiv (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (S : Set P) (t : FinTrace L₁) :
    (mapEquiv e hloc t).view S = mapEquiv e hloc (t.view S) := by
  apply le_antisymm
  · exact view_mapLoc_le e hloc S t
  · have hback : ((mapEquiv e hloc).symm (mapEquiv e hloc t)).view S ≤
        (mapEquiv e hloc).symm ((mapEquiv e hloc t).view S) :=
      view_mapLoc_le e.symm (hloc_symm e hloc) S (mapEquiv e hloc t)
    rw [Equiv.symm_apply_apply] at hback
    have hfwd := (mapEquiv_le_iff e hloc).2 hback
    simpa only [Equiv.apply_symm_apply] using hfwd

theorem view_mapEquiv_symm (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (S : Set P) (t : FinTrace L₂) :
    ((mapEquiv e hloc).symm t).view S = (mapEquiv e hloc).symm (t.view S) := by
  apply (mapEquiv e hloc).injective
  rw [← view_mapEquiv e hloc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end MapEquiv

end FinTrace

namespace TraceIdeal

variable {P : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂}
variable {L₁ : DistAlphabet P Act₁} {L₂ : DistAlphabet P Act₂}

/-- Transport of a trace ideal along a location-preserving action bijection. -/
def mapEquiv (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a) :
    TraceIdeal L₁ ≃ TraceIdeal L₂ where
  toFun T :=
    { mem := {t : FinTrace L₂ | (FinTrace.mapEquiv e hloc).symm t ∈ T.mem}
      one_mem := by
        rw [Set.mem_ofPred_eq, FinTrace.mapEquiv_symm_one]
        exact T.one_mem
      down_closed := fun {u v} hv huv =>
        T.down_closed hv ((FinTrace.mapEquiv_symm_le_iff e hloc).2 huv)
      directed := fun {u v} hu hv => by
        obtain ⟨w, hw, huw, hvw⟩ := T.directed hu hv
        refine ⟨FinTrace.mapEquiv e hloc w, ?_, ?_, ?_⟩
        · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hw
        · exact (FinTrace.mapEquiv_symm_le_iff e hloc).1 (by
            simpa only [Equiv.symm_apply_apply] using huw)
        · exact (FinTrace.mapEquiv_symm_le_iff e hloc).1 (by
            simpa only [Equiv.symm_apply_apply] using hvw) }
  invFun T :=
    { mem := {t : FinTrace L₁ | FinTrace.mapEquiv e hloc t ∈ T.mem}
      one_mem := by
        rw [Set.mem_ofPred_eq, FinTrace.mapEquiv_one]
        exact T.one_mem
      down_closed := fun {u v} hv huv =>
        T.down_closed hv ((FinTrace.mapEquiv_le_iff e hloc).2 huv)
      directed := fun {u v} hu hv => by
        obtain ⟨w, hw, huw, hvw⟩ := T.directed hu hv
        refine ⟨(FinTrace.mapEquiv e hloc).symm w, ?_, ?_, ?_⟩
        · simpa only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] using hw
        · exact (FinTrace.mapEquiv_le_iff e hloc).1 (by
            simpa only [Equiv.apply_symm_apply] using huw)
        · exact (FinTrace.mapEquiv_le_iff e hloc).1 (by
            simpa only [Equiv.apply_symm_apply] using hvw) }
  left_inv T := by
    ext t
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  right_inv T := by
    ext t
    simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply]

theorem mem_mapEquiv_iff (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (T : TraceIdeal L₁) (t : FinTrace L₂) :
    t ∈ (mapEquiv e hloc T).mem ↔ (FinTrace.mapEquiv e hloc).symm t ∈ T.mem :=
  Iff.rfl

theorem mem_mapEquiv_symm_iff (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (T : TraceIdeal L₂) (t : FinTrace L₁) :
    t ∈ ((mapEquiv e hloc).symm T).mem ↔ FinTrace.mapEquiv e hloc t ∈ T.mem :=
  Iff.rfl

theorem mapEquiv_principal (e : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (e a) = L₁.loc a)
    (t : FinTrace L₁) :
    mapEquiv e hloc (principal t) = principal (FinTrace.mapEquiv e hloc t) := by
  ext u
  rw [mem_mapEquiv_iff, mem_principal_iff, mem_principal_iff, ← FinTrace.mapEquiv_le_iff e hloc,
    Equiv.apply_symm_apply]

end TraceIdeal

/-! ### Isomorphism Invariance of Deadlock-Free Safety Asynchronous Games -/

section AsynIso

variable {P : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂}
variable {L₁ : DistAlphabet P Act₁} {L₂ : DistAlphabet P Act₂}

private theorem runTrace_mapEquiv_iff {B₁ : DAA.{u, v₁, w₁} L₁} {B₂ : DAA.{u, v₂, w₂} L₂}
    (eAct : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (eAct a) = L₁.loc a)
    (eS : ∀ p, B₁.LocalState p ≃ B₂.LocalState p)
    (hstep : ∀ a s s', B₁.globalStep a s = some s' ↔
      B₂.globalStep (eAct a) (fun p => eS p (s p)) = some (fun p => eS p (s' p)))
    (init₁ : B₁.GlobalState) (t : FinTrace L₁) (s : B₁.GlobalState) :
    B₁.runTrace init₁ t = some s ↔
      B₂.runTrace (fun p => eS p (init₁ p)) (FinTrace.mapEquiv eAct hloc t) =
        some (fun p => eS p (s p)) := by
  let eG : B₁.GlobalState ≃ B₂.GlobalState :=
    { toFun := fun q p => eS p (q p)
      invFun := fun q p => (eS p).symm (q p)
      left_inv := fun q => funext fun p => (eS p).symm_apply_apply (q p)
      right_inv := fun q => funext fun p => (eS p).apply_symm_apply (q p) }
  change B₁.runTrace init₁ t = some s ↔
    B₂.runTrace (eG init₁) (FinTrace.mapEquiv eAct hloc t) = some (eG s)
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    rw [FinTrace.ofList_nil, FinTrace.mapEquiv_one, B₁.runTrace_one, B₂.runTrace_one,
      Option.some.injEq, Option.some.injEq]
    exact ⟨fun h => congrArg eG h, fun h => eG.injective h⟩
  | append_singleton w a ih =>
    rw [FinTrace.ofList_append_singleton, FinTrace.mapEquiv_mul, FinTrace.mapEquiv_of,
      B₁.runTrace_mul_of, B₂.runTrace_mul_of]
    constructor
    · intro h
      cases h1 : B₁.runTrace init₁ (FinTrace.ofList w) with
      | none => rw [h1] at h; cases h
      | some s₁ =>
        rw [h1] at h
        rw [(ih s₁).1 h1]
        exact (hstep a s₁ s).1 h
    · intro h
      cases h2 : B₂.runTrace (eG init₁) (FinTrace.mapEquiv eAct hloc (FinTrace.ofList w)) with
      | none => rw [h2] at h; cases h
      | some s₂ =>
        rw [h2] at h
        have h1 : B₁.runTrace init₁ (FinTrace.ofList w) = some (eG.symm s₂) :=
          (ih (eG.symm s₂)).2 (by simpa only [Equiv.apply_symm_apply] using h2)
        rw [h1]
        have heq : (fun p => eS p ((eG.symm s₂) p)) = s₂ := eG.apply_symm_apply s₂
        exact (hstep a (eG.symm s₂) s).2 (by rw [heq]; exact h)

private theorem enabled_iff_of_equiv {B₁ : DAA.{u, v₁, w₁} L₁} {B₂ : DAA.{u, v₂, w₂} L₂}
    (eAct : Act₁ ≃ Act₂)
    (eS : ∀ p, B₁.LocalState p ≃ B₂.LocalState p)
    (hstep : ∀ a s s', B₁.globalStep a s = some s' ↔
      B₂.globalStep (eAct a) (fun p => eS p (s p)) = some (fun p => eS p (s' p)))
    (s : B₁.GlobalState) (a : Act₁) :
    B₁.enabled s a ↔ B₂.enabled (fun p => eS p (s p)) (eAct a) := by
  rw [B₁.enabled_iff_exists_globalStep, B₂.enabled_iff_exists_globalStep]
  constructor
  · rintro ⟨s', hs'⟩
    exact ⟨fun p => eS p (s' p), (hstep a s s').1 hs'⟩
  · rintro ⟨s₂', hs₂'⟩
    refine ⟨fun p => (eS p).symm (s₂' p), (hstep a s _).2 ?_⟩
    convert hs₂' using 2
    funext p
    exact (eS p).apply_symm_apply (s₂' p)

private theorem hasWinningStrategy_deadlockFree_mp {B₁ : DAA.{u, v₁, w₁} L₁}
    {B₂ : DAA.{u, v₂, w₂} L₂} {init₁ : B₁.GlobalState} {init₂ : B₂.GlobalState}
    {isEnv₁ : Act₁ → Prop} {isEnv₂ : Act₂ → Prop}
    {Safe₁ : Set B₁.GlobalState} {Safe₂ : Set B₂.GlobalState}
    (eAct : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (eAct a) = L₁.loc a)
    (eS : ∀ p, B₁.LocalState p ≃ B₂.LocalState p)
    (hstep : ∀ a s s', B₁.globalStep a s = some s' ↔
      B₂.globalStep (eAct a) (fun p => eS p (s p)) = some (fun p => eS p (s' p)))
    (hinit : init₂ = fun p => eS p (init₁ p))
    (henv : ∀ a, isEnv₂ (eAct a) ↔ isEnv₁ a)
    (hsafe : ∀ s, (fun p => eS p (s p)) ∈ Safe₂ ↔ s ∈ Safe₁)
    (hwin : (AsynGame.deadlockFreeSafety B₁ init₁ isEnv₁ Safe₁).HasWinningStrategy) :
    (AsynGame.deadlockFreeSafety B₂ init₂ isEnv₂ Safe₂).HasWinningStrategy := by
  let eG : B₁.GlobalState ≃ B₂.GlobalState :=
    { toFun := fun q p => eS p (q p)
      invFun := fun q p => (eS p).symm (q p)
      left_inv := fun q => funext fun p => (eS p).symm_apply_apply (q p)
      right_inv := fun q => funext fun p => (eS p).apply_symm_apply (q p) }
  obtain ⟨σ₁, hσ₁⟩ := (AsynGame.hasWinningStrategy_iff _).1 hwin
  let G₁ := AsynGame.deadlockFreeSafety B₁ init₁ isEnv₁ Safe₁
  let G₂ := AsynGame.deadlockFreeSafety B₂ init₂ isEnv₂ Safe₂
  let σ₂ : AsynStrategy G₂ :=
    { choose := fun p t => eAct '' (σ₁.choose p ((FinTrace.mapEquiv eAct hloc).symm t))
      choose_subset := fun p t b hb => by
        obtain ⟨a, ha, rfl⟩ := hb
        rw [hloc]
        exact σ₁.choose_subset p _ a ha
      choose_view := fun p t => by
        rw [← FinTrace.view_mapEquiv_symm eAct hloc, ← σ₁.choose_view p] }
  have hcons_iff : ∀ t : FinTrace L₁,
      σ₁.IsConsistent t ↔ σ₂.IsConsistent (FinTrace.mapEquiv eAct hloc t) := by
    intro t
    constructor
    · intro h
      induction h with
      | one =>
        rw [FinTrace.mapEquiv_one]
        exact AsynStrategy.IsConsistent.one
      | @step u a s s' hu hrun hst hallow ih =>
        rw [FinTrace.mapEquiv_mul, FinTrace.mapEquiv_of]
        refine AsynStrategy.IsConsistent.step ih ?_ ((hstep a s s').1 hst) ?_
        · change B₂.runTrace init₂ (FinTrace.mapEquiv eAct hloc u) = some (fun p => eS p (s p))
          rw [hinit]
          exact (runTrace_mapEquiv_iff eAct hloc eS hstep init₁ u s).1 hrun
        · rcases hallow with he | hs
          · exact Or.inl ((henv a).2 he)
          · refine Or.inr fun i hi => ?_
            have hi₁ : i ∈ L₁.loc a := by rw [← hloc]; exact hi
            refine ⟨a, ?_, rfl⟩
            rw [FinTrace.view_mapEquiv eAct hloc, Equiv.symm_apply_apply]
            exact hs i hi₁
    · intro h
      generalize hEq : FinTrace.mapEquiv eAct hloc t = t₂ at h
      induction h generalizing t with
      | one =>
        have ht1 : t = 1 :=
          (FinTrace.mapEquiv eAct hloc).injective (hEq.trans (FinTrace.mapEquiv_one eAct hloc).symm)
        subst ht1
        exact AsynStrategy.IsConsistent.one
      | @step u₂ b s₂ s₂' hu₂ hrun₂ hst₂ hallow₂ ih =>
        let u₁ := (FinTrace.mapEquiv eAct hloc).symm u₂
        let a := eAct.symm b
        have ht_eq : t = u₁ * FinTrace.of a := by
          apply (FinTrace.mapEquiv eAct hloc).injective
          rw [hEq, FinTrace.mapEquiv_mul, FinTrace.mapEquiv_of, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
        subst ht_eq
        have hu₁ : σ₁.IsConsistent u₁ := ih u₁ (Equiv.apply_symm_apply _ _)
        change B₂.runTrace init₂ u₂ = some s₂ at hrun₂
        change B₂.globalStep b s₂ = some s₂' at hst₂
        have hs₂_eq : (fun p => eS p ((eG.symm s₂) p)) = s₂ := eG.apply_symm_apply s₂
        have hs₂'_eq : (fun p => eS p ((eG.symm s₂') p)) = s₂' := eG.apply_symm_apply s₂'
        have hrun₁ : B₁.runTrace init₁ u₁ = some (eG.symm s₂) := by
          refine (runTrace_mapEquiv_iff eAct hloc eS hstep init₁ u₁ (eG.symm s₂)).2 ?_
          rw [← hinit, hs₂_eq, Equiv.apply_symm_apply]
          exact hrun₂
        have hst₁ : B₁.globalStep a (eG.symm s₂) = some (eG.symm s₂') := by
          refine (hstep a (eG.symm s₂) (eG.symm s₂')).2 ?_
          rw [eAct.apply_symm_apply, hs₂_eq, hs₂'_eq]
          exact hst₂
        refine AsynStrategy.IsConsistent.step hu₁ hrun₁ hst₁ ?_
        rcases hallow₂ with he₂ | hs₂
        · change isEnv₂ b at he₂
          exact Or.inl ((henv a).1 (by rwa [eAct.apply_symm_apply]))
        · refine Or.inr fun i hi => ?_
          have hi₂ : i ∈ L₂.loc b := by rw [← eAct.apply_symm_apply b, hloc]; exact hi
          obtain ⟨a', ha', ha'b⟩ := hs₂ i hi₂
          have ha'eq : a' = a := eAct.injective (ha'b.trans (eAct.apply_symm_apply b).symm)
          subst ha'eq
          simpa only [u₁, FinTrace.view_mapEquiv_symm eAct hloc] using ha'
  have hconf_iff : ∀ T : TraceIdeal L₁,
      σ₁.Conforms T ↔ σ₂.Conforms (TraceIdeal.mapEquiv eAct hloc T) := by
    intro T
    rw [AsynStrategy.conforms_iff, AsynStrategy.conforms_iff]
    constructor
    · intro hconf t₂ ht₂
      have h1 := hconf ((FinTrace.mapEquiv eAct hloc).symm t₂) ht₂
      have h2 := (hcons_iff _).1 h1
      simpa only [Equiv.apply_symm_apply] using h2
    · intro hconf t₁ ht₁
      have h2 := hconf (FinTrace.mapEquiv eAct hloc t₁) (by
        rw [TraceIdeal.mem_mapEquiv_iff, Equiv.symm_apply_apply]; exact ht₁)
      exact (hcons_iff t₁).2 h2
  refine (AsynGame.hasWinningStrategy_iff G₂).2
    ⟨σ₂, (AsynGame.isWinningStrategy_iff G₂ σ₂).2 fun T₂ hmax₂ => ?_⟩
  obtain ⟨hconf₂, hmax₂_sub⟩ := (AsynStrategy.isMaximalConforming_iff σ₂ T₂).1 hmax₂
  let T₁ := (TraceIdeal.mapEquiv eAct hloc).symm T₂
  have hT₂_eq : TraceIdeal.mapEquiv eAct hloc T₁ = T₂ := Equiv.apply_symm_apply _ _
  have hmax₁ : σ₁.IsMaximalConforming T₁ := by
    refine (AsynStrategy.isMaximalConforming_iff σ₁ T₁).2
      ⟨(hconf_iff T₁).2 (hT₂_eq.symm ▸ hconf₂), fun T₁' hconf₁' hsub₁ t₁ ht₁ => ?_⟩
    have hconf₂' : σ₂.Conforms (TraceIdeal.mapEquiv eAct hloc T₁') := (hconf_iff T₁').1 hconf₁'
    have hsub₂ : T₂.mem ⊆ (TraceIdeal.mapEquiv eAct hloc T₁').mem := by
      intro t₂ ht₂
      exact hsub₁ (by simpa only [T₁, TraceIdeal.mem_mapEquiv_symm_iff,
        Equiv.apply_symm_apply] using ht₂)
    exact hmax₂_sub _ hconf₂' hsub₂ (by
      rw [TraceIdeal.mem_mapEquiv_iff, Equiv.symm_apply_apply]; exact ht₁)
  obtain ⟨hwin_safe, hwin_term⟩ := (AsynGame.isWinningStrategy_iff G₁ σ₁).1 hσ₁ T₁ hmax₁
  constructor
  · intro t₂ ht₂ s₂ hrun₂
    let t₁ := (FinTrace.mapEquiv eAct hloc).symm t₂
    have ht₁ : t₁ ∈ T₁.mem := by
      simpa only [T₁, t₁, TraceIdeal.mem_mapEquiv_symm_iff, Equiv.apply_symm_apply] using ht₂
    have hrun₁ : B₁.runTrace init₁ t₁ = some (eG.symm s₂) := by
      refine (runTrace_mapEquiv_iff eAct hloc eS hstep init₁ t₁ (eG.symm s₂)).2 ?_
      simpa only [t₁, eG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply,
        ← hinit] using hrun₂
    have hs₁ : eG.symm s₂ ∈ Safe₁ := hwin_safe t₁ ht₁ (eG.symm s₂) hrun₁
    have hs₂ : eG (eG.symm s₂) ∈ Safe₂ := (hsafe (eG.symm s₂)).2 hs₁
    simpa only [Equiv.apply_symm_apply] using hs₂
  · intro t₂ hT₂_prin s₂ hrun₂ b hen₂
    let t₁ := (FinTrace.mapEquiv eAct hloc).symm t₂
    have hT₁_prin : T₁ = TraceIdeal.principal t₁ := by
      apply (TraceIdeal.mapEquiv eAct hloc).injective
      rw [hT₂_eq, TraceIdeal.mapEquiv_principal, Equiv.apply_symm_apply, hT₂_prin]
    have hrun₁ : B₁.runTrace init₁ t₁ = some (eG.symm s₂) := by
      refine (runTrace_mapEquiv_iff eAct hloc eS hstep init₁ t₁ (eG.symm s₂)).2 ?_
      simpa only [t₁, eG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply,
        ← hinit] using hrun₂
    have hen₁ : B₁.enabled (eG.symm s₂) (eAct.symm b) := by
      refine (enabled_iff_of_equiv eAct eS hstep (eG.symm s₂) (eAct.symm b)).2 ?_
      simpa only [eG, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply] using hen₂
    exact hwin_term t₁ hT₁_prin (eG.symm s₂) hrun₁ (eAct.symm b) hen₁

/-- Winning strategy existence for deadlock-free global safety asynchronous games is invariant
under isomorphism of action alphabets and local state spaces. -/
theorem AsynGame.hasWinningStrategy_deadlockFree_iff_of_equiv
    {B₁ : DAA.{u, v₁, w₁} L₁} {B₂ : DAA.{u, v₂, w₂} L₂}
    {init₁ : B₁.GlobalState} {init₂ : B₂.GlobalState}
    {isEnv₁ : Act₁ → Prop} {isEnv₂ : Act₂ → Prop}
    {Safe₁ : Set B₁.GlobalState} {Safe₂ : Set B₂.GlobalState}
    (eAct : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (eAct a) = L₁.loc a)
    (eS : ∀ p, B₁.LocalState p ≃ B₂.LocalState p)
    (hstep : ∀ a s s', B₁.globalStep a s = some s' ↔
      B₂.globalStep (eAct a) (fun p => eS p (s p)) = some (fun p => eS p (s' p)))
    (hinit : init₂ = fun p => eS p (init₁ p))
    (henv : ∀ a, isEnv₂ (eAct a) ↔ isEnv₁ a)
    (hsafe : ∀ s, (fun p => eS p (s p)) ∈ Safe₂ ↔ s ∈ Safe₁) :
    (AsynGame.deadlockFreeSafety B₁ init₁ isEnv₁ Safe₁).HasWinningStrategy ↔
      (AsynGame.deadlockFreeSafety B₂ init₂ isEnv₂ Safe₂).HasWinningStrategy := by
  constructor
  · exact hasWinningStrategy_deadlockFree_mp eAct hloc eS hstep hinit henv hsafe
  · refine hasWinningStrategy_deadlockFree_mp eAct.symm
      (fun b => by simpa only [Equiv.apply_symm_apply] using (hloc (eAct.symm b)).symm)
      (fun p => (eS p).symm) ?_ ?_ ?_ ?_
    · intro b s₂ s₂'
      have h := hstep (eAct.symm b) (fun p => (eS p).symm (s₂ p)) (fun p => (eS p).symm (s₂' p))
      simpa only [Equiv.apply_symm_apply] using h.symm
    · funext p
      rw [hinit]
      exact ((eS p).symm_apply_apply (init₁ p)).symm
    · intro b
      simpa only [Equiv.apply_symm_apply] using (henv (eAct.symm b)).symm
    · intro s₂
      have h := hsafe (fun p => (eS p).symm (s₂ p))
      simpa only [Equiv.apply_symm_apply] using h.symm

end AsynIso

/-! ### Isomorphism Invariance of Global Safety ATS Games -/

section ATSIso

variable {P : Type u} {Act₁ : Type v₁} {Act₂ : Type v₂}
variable {L₁ : DistAlphabet P Act₁} {L₂ : DistAlphabet P Act₂}

private theorem hasWinningStrategy_safety_mp
    {A₁ : ATS.{u, v₁, w₁} L₁} {A₂ : ATS.{u, v₂, w₂} L₂}
    {init₁ : A₁.GlobalState} {init₂ : A₂.GlobalState}
    {Safe₁ : Set A₁.GlobalState} {Safe₂ : Set A₂.GlobalState}
    (eAct : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (eAct a) = L₁.loc a)
    (eS : ∀ p, A₁.LocalState p ≃ A₂.LocalState p)
    (hdelta : ∀ a s s', A₁.globalDelta a s s' ↔
      A₂.globalDelta (eAct a) (fun p => eS p (s p)) (fun p => eS p (s' p)))
    (hinit : init₂ = fun p => eS p (init₁ p))
    (hsafe : ∀ s, (fun p => eS p (s p)) ∈ Safe₂ ↔ s ∈ Safe₁)
    (hwin : (ATSGame.safety A₁ init₁ Safe₁).HasWinningStrategy) :
    (ATSGame.safety A₂ init₂ Safe₂).HasWinningStrategy := by
  obtain ⟨σ₁, hσ₁⟩ := (ATSGame.hasWinningStrategy_iff _).1 hwin
  have hσ₁_safe : ∀ t ∈ σ₁.dom, σ₁.val t ∈ Safe₁ :=
    (ATSGame.isWinning_safety_iff σ₁).1 hσ₁
  let σ₂ : DistStrategy A₂ init₂ :=
    { dom := {t₂ : FinTrace L₂ | (FinTrace.mapEquiv eAct hloc).symm t₂ ∈ σ₁.dom}
      val := fun t₂ p => eS p (σ₁.val ((FinTrace.mapEquiv eAct hloc).symm t₂) p)
      one_mem := by
        rw [Set.mem_ofPred_eq, FinTrace.mapEquiv_symm_one]
        exact σ₁.one_mem
      init := by
        rw [hinit]
        funext p
        rw [FinTrace.mapEquiv_symm_one]
        exact congrArg (eS p) (congrFun σ₁.init p)
      down_closed := fun {u₂ v₂} hv₂ huv₂ =>
        σ₁.down_closed hv₂ ((FinTrace.mapEquiv_symm_le_iff eAct hloc).2 huv₂)
      enabled_mem := fun {t₂ b} ht₂ hen₂ => by
        obtain ⟨s₂', hs₂'⟩ := (A₂.enabled_iff _ _).1 hen₂
        have hen₁ : A₁.enabled (σ₁.val ((FinTrace.mapEquiv eAct hloc).symm t₂)) (eAct.symm b) := by
          refine (A₁.enabled_iff _ _).2
            ⟨fun p => (eS p).symm (s₂' p), (hdelta (eAct.symm b) _ _).2 ?_⟩
          simpa only [Equiv.apply_symm_apply] using hs₂'
        have hmem₁ := σ₁.enabled_mem ht₂ hen₁
        simpa only [Set.mem_ofPred_eq, FinTrace.mapEquiv_symm_mul, FinTrace.mapEquiv_symm_of]
          using hmem₁
      step := fun {t₂ b} ht₂ htb₂ => by
        have htb₁ : (FinTrace.mapEquiv eAct hloc).symm t₂ * FinTrace.of (eAct.symm b) ∈ σ₁.dom := by
          simpa only [Set.mem_ofPred_eq, FinTrace.mapEquiv_symm_mul, FinTrace.mapEquiv_symm_of]
            using htb₂
        have hst₁ := σ₁.step ht₂ htb₁
        have hst₂ := (hdelta (eAct.symm b) _ _).1 hst₁
        simpa only [Equiv.apply_symm_apply, FinTrace.mapEquiv_symm_mul, FinTrace.mapEquiv_symm_of]
          using hst₂ }
  refine (ATSGame.hasWinningStrategy_iff _).2
    ⟨σ₂, (ATSGame.isWinning_safety_iff σ₂).2 fun t₂ ht₂ => ?_⟩
  exact (hsafe _).2 (hσ₁_safe _ ht₂)

/-- Winning strategy existence for global safety ATS games is invariant under isomorphism of
action alphabets and local state spaces. -/
theorem ATSGame.hasWinningStrategy_safety_iff_of_equiv
    {A₁ : ATS.{u, v₁, w₁} L₁} {A₂ : ATS.{u, v₂, w₂} L₂}
    {init₁ : A₁.GlobalState} {init₂ : A₂.GlobalState}
    {Safe₁ : Set A₁.GlobalState} {Safe₂ : Set A₂.GlobalState}
    (eAct : Act₁ ≃ Act₂) (hloc : ∀ a, L₂.loc (eAct a) = L₁.loc a)
    (eS : ∀ p, A₁.LocalState p ≃ A₂.LocalState p)
    (hdelta : ∀ a s s', A₁.globalDelta a s s' ↔
      A₂.globalDelta (eAct a) (fun p => eS p (s p)) (fun p => eS p (s' p)))
    (hinit : init₂ = fun p => eS p (init₁ p))
    (hsafe : ∀ s, (fun p => eS p (s p)) ∈ Safe₂ ↔ s ∈ Safe₁) :
    (ATSGame.safety A₁ init₁ Safe₁).HasWinningStrategy ↔
      (ATSGame.safety A₂ init₂ Safe₂).HasWinningStrategy := by
  constructor
  · exact hasWinningStrategy_safety_mp eAct hloc eS hdelta hinit hsafe
  · refine hasWinningStrategy_safety_mp eAct.symm
      (fun b => by simpa only [Equiv.apply_symm_apply] using (hloc (eAct.symm b)).symm)
      (fun p => (eS p).symm) ?_ ?_ ?_
    · intro b s₂ s₂'
      have h := hdelta (eAct.symm b) (fun p => (eS p).symm (s₂ p)) (fun p => (eS p).symm (s₂' p))
      simpa only [Equiv.apply_symm_apply] using h.symm
    · funext p
      rw [hinit]
      exact ((eS p).symm_apply_apply (init₁ p)).symm
    · intro s₂
      have h := hsafe (fun p => (eS p).symm (s₂ p))
      simpa only [Equiv.apply_symm_apply] using h.symm

end ATSIso

end

end Papers.arxiv_2410_04420
