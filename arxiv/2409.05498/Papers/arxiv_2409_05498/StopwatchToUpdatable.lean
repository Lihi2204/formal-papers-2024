module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Dima, Mariem Hammami, Youssouf
   Oualhadj, Régine Laleau, "Deciding the synthesis problem for hybrid games through
   bisimulation", arXiv:2409.05498, https://arxiv.org/abs/2409.05498. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05498.AlternatingSimulation

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 4: From Initialized Stopwatch Games to Updatable Timed Games

Formalizes Section 4 (`main.tex:703-845`) of Dima, Hammami, Oualhadj, and Laleau
(`arXiv:2409.05498`), covering:

1. **Step 1 (verbatim from `main.tex:724-810`)**:
   - The memory-augmented stopwatch game `toAugmentedStopwatch` (`\overline{\mathcal{G}_W}`) and
     the relation `beta1Rel` (`β₁`, `main.tex:771-777`).
   - **Lemma (`\label{first}`, `main.tex:782-784`)**: `beta1_witnessesSim` (`β₁` witnesses
     `T(𝒢_W) ⪯_s T(\overline{𝒢_W})`).
   - **Lemma (`main.tex:807-809`)**: `beta1Inv_witnessesSim` (`β₁⁻¹` witnesses
     `T(\overline{𝒢_W}) ⪯_s T(𝒢_W)`).
2. **Step 2 (literal construction & counterexamples to literal Lemma `\label{bijec}` and
   Corollary `\label{cor1}`, `main.tex:752-766`, `829-844`)**:
   - In `main.tex:755-765`, `𝒢_U` keeps the guards `φ` of `\overline{𝒢_W}` unchanged while setting
     all flows to `1`, and Lemma `\label{bijec}` (`main.tex:833-835`) claims that the identity
     `β₂` is a bisimulation between `T(\overline{𝒢_W})` and `T(𝒢_U)`.
   - `literal_counterexample_reverse` (1 variable, flow `0`, guard `[1, 1]`) proves that
     `¬ Simulates (toUpdatableTimedLiteral G) (toAugmentedStopwatch G)` (refuting literal
     Lemma `\label{bijec}` and Corollary `\label{cor1}` in the reverse direction for *every*
     relation).
   - `literal_counterexample_forward` (2 variables, flows `0` and `1`, guard
     `x ∈ [0, 0] ∧ y ∈ [1, 1]`) proves
     `¬ Simulates (toAugmentedStopwatch G) (toUpdatableTimedLiteral G)` and
     `¬ Simulates G (toUpdatableTimedLiteral G)` (refuting literal Lemma `\label{bijec}` and
     Corollary `\label{cor1}` in the forward direction for *every* relation).
3. **Sharp compact-interval repair (`toAugmentedStopwatchRep`, `toUpdatableTimedRep`)**:
   - Initializes `f_{l₀}(x) = ⊥` when `flow(l₀, x) = 1` and `some 0` when `flow(l₀, x) = 0`.
   - Statically checks `c_x ∈ φ(x)` for stopped variables (`flow(l₁, x) = 0`), pruning edges
     violating the stopped guard, and replaces stopped-variable guards by `[c_x, c_x + B]` where
     `B = maxConst G - minConst G ≥ 0`.
   - Proves `beta1Rep_witnessesBisim`, `beta2Rep_witnessesBisim` (repaired Lemma `\label{bijec}`),
     and `betaRep_witnessesBisim` (repaired Corollary `\label{cor1}`), preserving finiteness and
     syntactic edge determinism (`toUpdatableTimedRep_edgeDeterministic`).
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

section AugmentedHelpers

variable {L₁ L₂ X Act Obs : Type*}

/-- Memory function `f : X → K_⊥` recording the value of stopped variables (`main.tex:729-731`). -/
public abbrev MemFun (G : InitializedSingularGame L₁ L₂ X Act Obs) : Type _ :=
  X → Option G.UsedConst

/-- `MemFun G` is finite whenever `X` is finite. -/
public theorem memFun_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Finite (MemFun G) := by
  have : Finite G.UsedConst := G.usedConst_finite
  infer_instance

/-- Projection of an augmented location `(l, f)` to the base location `l`. -/
@[expose]
public def projAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ × MemFun G) ⊕ (L₂ × MemFun G) → L₁ ⊕ L₂
  | Sum.inl p => Sum.inl p.1
  | Sum.inr p => Sum.inr p.1

/-- Memory component `f` of an augmented location `(l, f)`. -/
@[expose]
public def memOfAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ × MemFun G) ⊕ (L₂ × MemFun G) → MemFun G
  | Sum.inl p => p.2
  | Sum.inr p => p.2

/-- Pairing a base location `l : L₁ ⊕ L₂` with a memory function `f : MemFun G`. -/
@[expose]
public def pairAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ ⊕ L₂) → MemFun G → (L₁ × MemFun G) ⊕ (L₂ × MemFun G)
  | Sum.inl l, f => Sum.inl (l, f)
  | Sum.inr l, f => Sum.inr (l, f)

@[simp]
public theorem projAugLoc_pairAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (l : L₁ ⊕ L₂) (f : MemFun G) :
    projAugLoc (pairAugLoc l f) = l := by
  cases l <;> rfl

@[simp]
public theorem memOfAugLoc_pairAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (l : L₁ ⊕ L₂) (f : MemFun G) :
    memOfAugLoc (pairAugLoc l f) = f := by
  cases l <;> rfl

@[simp]
public theorem pairAugLoc_proj_mem {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (lbar : (L₁ × MemFun G) ⊕ (L₂ × MemFun G)) :
    pairAugLoc (projAugLoc lbar) (memOfAugLoc lbar) = lbar := by
  cases lbar with
  | inl p => rfl
  | inr p => rfl

@[simp]
public theorem isLeft_projAugLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (lbar : (L₁ × MemFun G) ⊕ (L₂ × MemFun G)) :
    (projAugLoc lbar).isLeft = lbar.isLeft := by
  cases lbar <;> rfl

/-- Literal initial memory function `f_{l₀} : X → {0}` (`main.tex:727`). -/
@[expose]
public def initMemFun (G : InitializedSingularGame L₁ L₂ X Act Obs) : MemFun G :=
  fun _ ↦ some ⟨0, G.zero_mem_usedConstants⟩

/-- Target memory update `f_{l₂}` along an edge `e ∈ G.edges` from memory `f₁`
(`main.tex:738-746`, `\eqref{transformation-2}`). -/
@[expose]
public def nextMemFun (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G) : MemFun G :=
  fun x ↦
    if G.flow e.dst x = 1 then none
    else match h : e.rst x with
      | some q => some ⟨q, G.rst_mem_usedConstants he h⟩
      | none => f₁ x

/-- `nextMemFun` clears the memory of any variable with target flow `1`. -/
@[simp]
public theorem nextMemFun_of_flow_one {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {he : e ∈ G.edges} {f₁ : MemFun G} {x : X}
    (h1 : G.flow e.dst x = 1) :
    nextMemFun G e he f₁ x = none := by
  simp [nextMemFun, h1]

/-- `nextMemFun` records the reset constant `q` when target flow is not `1` and
`e.rst x = some q`. -/
public theorem nextMemFun_of_rst_some {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {he : e ∈ G.edges} {f₁ : MemFun G} {x : X} {q : ℚ}
    (h0 : G.flow e.dst x ≠ 1) (hr : e.rst x = some q) :
    nextMemFun G e he f₁ x = some ⟨q, G.rst_mem_usedConstants he hr⟩ := by
  simp only [nextMemFun, h0, ↓reduceIte]
  split
  · rename_i q' hq'
    have hqq : q' = q := Option.some.inj (hq'.symm.trans hr)
    subst hqq
    rfl
  · rename_i hnone
    simp [hr] at hnone

/-- `nextMemFun` preserves `f₁ x` when target flow is not `1` and `e.rst x = none`. -/
public theorem nextMemFun_of_rst_none {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {he : e ∈ G.edges} {f₁ : MemFun G} {x : X}
    (h0 : G.flow e.dst x ≠ 1) (hr : e.rst x = none) :
    nextMemFun G e he f₁ x = f₁ x := by
  simp only [nextMemFun, h0, ↓reduceIte]
  split
  · rename_i q' hq'
    simp [hr] at hq'
  · rfl

/-- Edge `\overline{e}` in `\overline{𝒢_W}` obtained from `e ∈ G.edges` and `f₁ : MemFun G`
(`main.tex:734-746`). -/
public def augEdge (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G) :
    HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act where
  src := pairAugLoc e.src f₁
  act := e.act
  guard := e.guard
  rst := e.rst
  dst := pairAugLoc e.dst (nextMemFun G e he f₁)

private lemma augEdges_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
      ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
        e' = augEdge G e he f₁}.Finite := by
  have : Finite G.edges := G.edges_finite.to_subtype
  have : Finite (MemFun G) := memFun_finite G
  have hsub :
      {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
        ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
          e' = augEdge G e he f₁} ⊆
      Set.range (fun p : G.edges × MemFun G ↦ augEdge G p.1.1 p.1.2 p.2) := by
    rintro e' ⟨e, he, f₁, rfl⟩
    exact ⟨(⟨e, he⟩, f₁), rfl⟩
  exact (Set.finite_range _).subset hsub

end AugmentedHelpers

section LiteralSection4

variable {L₁ L₂ X Act Obs : Type*}

/-- Literal Step 1 construction `\overline{𝒢_W}` (`main.tex:725-747`). -/
public def toAugmentedStopwatch [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (L₁ × MemFun G) (L₂ × MemFun G) X Act Obs where
  initLoc := (G.initLoc, initMemFun G)
  lbl := fun lbar ↦ G.lbl (projAugLoc lbar)
  flow := fun lbar x ↦ G.flow (projAugLoc lbar) x
  edges := {e' | ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
    e' = augEdge G e he f₁}
  edges_finite := augEdges_finite G
  initialized := by
    rintro _ ⟨e, he, f₁, rfl⟩ x hne
    exact G.initialized e he x (by simpa [augEdge] using hne)

/-- `toAugmentedStopwatch G` is an initialized stopwatch game whenever `G` is. -/
public theorem toAugmentedStopwatch_isStopwatchGame [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    (toAugmentedStopwatch G).IsStopwatchGame := by
  rw [InitializedSingularGame.isStopwatchGame_iff]
  intro lbar x
  exact (G.isStopwatchGame_iff.mp hW) (projAugLoc lbar) x

/-- Relation `β₁ ⊆ Q(𝒢_W) × Q(\overline{𝒢_W})` (`main.tex:771-773`). -/
public def beta1Rel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p : Config L₁ L₂ X) (q : Config (L₁ × MemFun G) (L₂ × MemFun G) X) : Prop :=
  p.1 = projAugLoc q.1 ∧ p.2 = q.2

private lemma delayVal_toAugmentedStopwatch [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (lbar : (L₁ × MemFun G) ⊕ (L₂ × MemFun G)) (v : X → ℝ) (t : NNReal) :
    (toAugmentedStopwatch G).delayVal lbar v t = G.delayVal (projAugLoc lbar) v t :=
  rfl

private lemma toAugmentedStopwatch_step_forward [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {p p' : Config L₁ L₂ X} {q : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hrel : beta1Rel G p q) (htr : G.lts.Tr p m p') :
    ∃ q', (toAugmentedStopwatch G).lts.Tr q m q' ∧ beta1Rel G p' q' := by
  rcases hrel with ⟨hl, hv⟩
  rcases G.lts_tr_iff.mp htr with ⟨e, hstep⟩
  rcases (G.stepWithEdge_iff).mp hstep with ⟨he, hsrc, hact, hdst, hgrd, hv'⟩
  let f₁ : MemFun G := memOfAugLoc q.1
  let ebar := augEdge G e he f₁
  let q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X :=
    (pairAugLoc e.dst (nextMemFun G e he f₁), p'.2)
  refine ⟨q', (toAugmentedStopwatch G).lts_tr_iff.mpr
    ⟨ebar, ((toAugmentedStopwatch G).stepWithEdge_iff).mpr ?_⟩, ?_⟩
  · refine ⟨⟨e, he, f₁, rfl⟩, ?_, hact, rfl, ?_, ?_⟩
    · simp only [ebar, augEdge, f₁, hsrc, hl, pairAugLoc_proj_mem]
    · intro x
      rw [delayVal_toAugmentedStopwatch, ← hl, ← hv]
      exact hgrd x
    · rw [delayVal_toAugmentedStopwatch, ← hl, ← hv]
      exact hv'
  · exact ⟨by simp [q', hdst], rfl⟩

private lemma toAugmentedStopwatch_step_backward [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {p : Config L₁ L₂ X} {q q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hrel : beta1Rel G p q)
    (htr : (toAugmentedStopwatch G).lts.Tr q m q') :
    ∃ p', G.lts.Tr p m p' ∧ beta1Rel G p' q' := by
  rcases hrel with ⟨hl, hv⟩
  rcases (toAugmentedStopwatch G).lts_tr_iff.mp htr with ⟨ebar, hstep⟩
  rcases ((toAugmentedStopwatch G).stepWithEdge_iff).mp hstep with
    ⟨⟨e, he, f₁, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
  have hsrc' : e.src = p.1 := by
    have h := congrArg projAugLoc hsrc
    simpa [augEdge, hl] using h
  have hdst' : e.dst = projAugLoc q'.1 := by
    have h := congrArg projAugLoc hdst
    simpa [augEdge] using h
  let p' : Config L₁ L₂ X := (projAugLoc q'.1, q'.2)
  refine ⟨p', G.lts_tr_iff.mpr ⟨e, (G.stepWithEdge_iff).mpr ?_⟩, rfl, rfl⟩
  refine ⟨he, hsrc', hact, hdst', ?_, ?_⟩
  · intro x
    have hx := hgrd x
    rw [delayVal_toAugmentedStopwatch, ← hl, ← hv] at hx
    exact hx
  · rw [delayVal_toAugmentedStopwatch, ← hl, ← hv] at hv'
    exact hv'

/-- **Lemma (`\label{first}`, `main.tex:782-784`)**: `β₁` witnesses
`T(𝒢_W) ⪯_s T(\overline{𝒢_W})`. -/
public theorem beta1_witnessesSim [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesSim G (toAugmentedStopwatch G) (beta1Rel G) where
  sim := {
    same_player := fun _ _ h ↦ by simp [h.1]
    lbl_eq := fun _ _ h ↦ by
      simp [toAugmentedStopwatch, h.1]
    p1_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨q', htr', hrel'⟩ := toAugmentedStopwatch_step_forward G h htr
      exact ⟨m, q', htr', hrel'⟩
    p2_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨p', htr', hrel'⟩ := toAugmentedStopwatch_step_backward G h htr
      exact ⟨m, p', htr', hrel'⟩
  }
  init_rel := ⟨rfl, rfl⟩

/-- **Lemma (`main.tex:807-809`)**: `β₁⁻¹` witnesses `T(\overline{𝒢_W}) ⪯_s T(𝒢_W)`. -/
public theorem beta1Inv_witnessesSim [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesSim (toAugmentedStopwatch G) G (flip (beta1Rel G)) where
  sim := {
    same_player := fun _ _ h ↦ by simp [h.1]
    lbl_eq := fun _ _ h ↦ by
      simp [toAugmentedStopwatch, h.1]
    p1_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨p', htr', hrel'⟩ := toAugmentedStopwatch_step_backward G h htr
      exact ⟨m, p', htr', hrel'⟩
    p2_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨q', htr', hrel'⟩ := toAugmentedStopwatch_step_forward G h htr
      exact ⟨m, q', htr', hrel'⟩
  }
  init_rel := ⟨rfl, rfl⟩

/-- `β₁` witnesses alternating bisimilarity between `T(𝒢_W)` and `T(\overline{𝒢_W})`. -/
public theorem beta1_witnessesBisim [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesBisim G (toAugmentedStopwatch G) (beta1Rel G) :=
  ⟨beta1_witnessesSim G, beta1Inv_witnessesSim G⟩

/-- Literal Step 2 edge transformation (`main.tex:755-765`): keeps guards `φ` unchanged and updates
resets via `\eqref{overline.post}` using the target location's memory `f_{l₂}`. -/
public def updatableLiteralEdge (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G) :
    HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act where
  src := pairAugLoc e.src f₁
  act := e.act
  guard := e.guard
  rst := fun x ↦ match nextMemFun G e he f₁ x with
    | some c => some c.1
    | none => e.rst x
  dst := pairAugLoc e.dst (nextMemFun G e he f₁)

private lemma updatableLiteralEdges_finite [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
      ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
        e' = updatableLiteralEdge G e he f₁}.Finite := by
  have : Finite G.edges := G.edges_finite.to_subtype
  have : Finite (MemFun G) := memFun_finite G
  have hsub :
      {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
        ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
          e' = updatableLiteralEdge G e he f₁} ⊆
      Set.range (fun p : G.edges × MemFun G ↦ updatableLiteralEdge G p.1.1 p.1.2 p.2) := by
    rintro e' ⟨e, he, f₁, rfl⟩
    exact ⟨(⟨e, he⟩, f₁), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Literal Step 2 updatable timed game `𝒢_U` from `main.tex:752-766`, which sets all flows to `1`
while leaving all guards `φ` unchanged. -/
public def toUpdatableTimedLiteral [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (L₁ × MemFun G) (L₂ × MemFun G) X Act Obs where
  initLoc := (G.initLoc, initMemFun G)
  lbl := fun lbar ↦ G.lbl (projAugLoc lbar)
  flow := fun _ _ ↦ 1
  edges := {e' | ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
    e' = updatableLiteralEdge G e he f₁}
  edges_finite := updatableLiteralEdges_finite G
  initialized := fun _ _ _ hne ↦ (hne rfl).elim

/-- Literal identity relation `β₂` (`main.tex:830-831`). -/
public def beta2Rel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p q : Config (L₁ × MemFun G) (L₂ × MemFun G) X) : Prop :=
  p = q

/-- Literal composite relation `β = β₁ ∘ β₂` (`main.tex:840`). -/
public def betaRel (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Config L₁ L₂ X → Config (L₁ × MemFun G) (L₂ × MemFun G) X → Prop :=
  Relation.Comp (beta1Rel G) (beta2Rel G)

/-- 1-variable stopwatch game counterexample to literal Lemma `\label{bijec}` (`main.tex:833-835`)
and Corollary `\label{cor1}` (`main.tex:842-844`) in the reverse direction: one stopped variable
`x` (`flow = 0`) with guard `x ∈ [1, 1]`. -/
public def counterexampleGameReverse :
    InitializedSingularGame Unit Empty Unit Unit Unit where
  initLoc := ()
  lbl := fun _ ↦ ()
  flow := fun _ _ ↦ 0
  edges := {⟨Sum.inl (), (), fun _ ↦ RatInterval.singleton 1, fun _ ↦ none, Sum.inl ()⟩}
  edges_finite := Set.finite_singleton _
  initialized := fun _ _ _ hne ↦ (hne rfl).elim

/-- `counterexampleGameReverse` is an edge-deterministic initialized stopwatch game. -/
public theorem counterexampleGameReverse_valid :
    counterexampleGameReverse.IsStopwatchGame ∧ counterexampleGameReverse.EdgeDeterministic := by
  constructor
  · rw [InitializedSingularGame.isStopwatchGame_iff]
    intro _ _; exact Or.inl rfl
  · rw [InitializedSingularGame.edgeDeterministic_iff]
    rintro e₁ he₁ e₂ he₂ _ _ _
    have h₁ : e₁ = ⟨Sum.inl (), (), fun _ ↦ RatInterval.singleton 1,
        fun _ ↦ none, Sum.inl ()⟩ := he₁
    have h₂ : e₂ = ⟨Sum.inl (), (), fun _ ↦ RatInterval.singleton 1,
        fun _ ↦ none, Sum.inl ()⟩ := he₂
    subst h₁; subst h₂
    exact ⟨rfl, rfl⟩

/-- **Counterexample to literal Lemma `\label{bijec}` (`main.tex:833-835`) and Corollary
`\label{cor1}` (`main.tex:842-844`) (reverse direction)**:
in `counterexampleGameReverse`, `T(\overline{𝒢_W})` has no transition out of the initial
configuration (since `0 + t · 0 = 0 ∉ [1, 1]`), whereas `T(𝒢_U)` has the transition at delay
`t = 1` (since `flow_U = 1` gives `0 + 1 · 1 = 1 ∈ [1, 1]`). Hence no alternating simulation
exists from `T(𝒢_U)` to `T(\overline{𝒢_W})` or `T(𝒢_W)`. -/
public theorem literal_counterexample_reverse :
    ¬ Simulates (toUpdatableTimedLiteral counterexampleGameReverse)
        (toAugmentedStopwatch counterexampleGameReverse) ∧
    ¬ WitnessesBisim (toAugmentedStopwatch counterexampleGameReverse)
        (toUpdatableTimedLiteral counterexampleGameReverse) (beta2Rel counterexampleGameReverse) ∧
    ¬ WitnessesBisim counterexampleGameReverse
        (toUpdatableTimedLiteral counterexampleGameReverse)
        (betaRel counterexampleGameReverse) := by
  let G := counterexampleGameReverse
  let e₀ : HybridEdge (Unit ⊕ Empty) Unit Unit :=
    ⟨Sum.inl (), (), fun _ ↦ RatInterval.singleton 1, fun _ ↦ none, Sum.inl ()⟩
  have he₀ : e₀ ∈ G.edges := rfl
  -- Step 1: `toUpdatableTimedLiteral G` has a transition from `initConfig` at move `((), 1)`.
  have htrU : ∃ q', (toUpdatableTimedLiteral G).lts.Tr
      (toUpdatableTimedLiteral G).initConfig ((), (1 : NNReal)) q' := by
    let eU := updatableLiteralEdge G e₀ he₀ (initMemFun G)
    refine ⟨(eU.dst, resetApply eU.rst
      ((toUpdatableTimedLiteral G).delayVal (toUpdatableTimedLiteral G).initConfig.1
        (toUpdatableTimedLiteral G).initConfig.2 1)),
      (toUpdatableTimedLiteral G).lts_tr_iff.mpr
        ⟨eU, ((toUpdatableTimedLiteral G).stepWithEdge_iff).mpr ?_⟩⟩
    refine ⟨⟨e₀, he₀, initMemFun G, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
    intro _
    rw [InitializedSingularGame.delayVal_apply]
    simp [toUpdatableTimedLiteral, eU, updatableLiteralEdge, e₀]
  -- Step 2: `toAugmentedStopwatch G` has NO transition from `initConfig`.
  have hnoW : ∀ m q', ¬ (toAugmentedStopwatch G).lts.Tr
      (toAugmentedStopwatch G).initConfig m q' := by
    intro m q' htr
    rcases (toAugmentedStopwatch G).lts_tr_iff.mp htr with ⟨ebar, hstep⟩
    rcases ((toAugmentedStopwatch G).stepWithEdge_iff).mp hstep with
      ⟨⟨e, he, f₁, rfl⟩, _, _, _, hgrd, _⟩
    have heq : e = e₀ := he
    have hx : (toAugmentedStopwatch G).delayVal (toAugmentedStopwatch G).initConfig.1
        (toAugmentedStopwatch G).initConfig.2 m.2 () ∈ (e.guard ()).toSet := hgrd ()
    rw [heq, InitializedSingularGame.delayVal_apply] at hx
    simp [toAugmentedStopwatch, e₀, G, counterexampleGameReverse] at hx
  have hnotSim : ¬ Simulates (toUpdatableTimedLiteral G) (toAugmentedStopwatch G) := by
    intro hsim
    rcases simulates_iff.mp hsim with ⟨R, hR⟩
    obtain ⟨q', htr'⟩ := htrU
    obtain ⟨m', p', htrW, _⟩ := hR.sim.p1_step _ _ hR.init_rel
      (toUpdatableTimedLiteral G).initConfig_isPlayerOne ((), (1 : NNReal)) q' htr'
    exact hnoW m' p' htrW
  refine ⟨hnotSim, fun hbis ↦ hnotSim (simulates_iff.mpr ⟨_, hbis.backward⟩), ?_⟩
  intro hbis
  have hsim1 : Simulates (toUpdatableTimedLiteral G) G := simulates_iff.mpr ⟨_, hbis.backward⟩
  have hsim2 : Simulates G (toAugmentedStopwatch G) :=
    simulates_iff.mpr ⟨beta1Rel G, beta1_witnessesSim G⟩
  exact hnotSim (hsim1.trans hsim2)

/-- 2-variable stopwatch game counterexample to literal Lemma `\label{bijec}` (`main.tex:833-835`)
and Corollary `\label{cor1}` (`main.tex:842-844`) in the forward direction: variable `0` is stopped
(`flow = 0`, guard `[0, 0]`) while variable `1` is running (`flow = 1`, guard `[1, 1]`). -/
public def counterexampleGameForward :
    InitializedSingularGame Unit Empty (Fin 2) Unit Unit where
  initLoc := ()
  lbl := fun _ ↦ ()
  flow := fun _ x ↦ if x = 0 then 0 else 1
  edges := {⟨Sum.inl (), (),
    fun x ↦ if x = 0 then RatInterval.singleton 0 else RatInterval.singleton 1,
    fun x ↦ if x = 0 then none else some 0,
    Sum.inl ()⟩}
  edges_finite := Set.finite_singleton _
  initialized := fun _ _ _ hne ↦ (hne rfl).elim

/-- `counterexampleGameForward` is an edge-deterministic initialized stopwatch game. -/
public theorem counterexampleGameForward_valid :
    counterexampleGameForward.IsStopwatchGame ∧ counterexampleGameForward.EdgeDeterministic := by
  constructor
  · rw [InitializedSingularGame.isStopwatchGame_iff]
    intro _ x
    change (if x = 0 then (0 : ℚ) else 1) = 0 ∨ (if x = 0 then (0 : ℚ) else 1) = 1
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [InitializedSingularGame.edgeDeterministic_iff]
    rintro e₁ he₁ e₂ he₂ _ _ _
    have h₁ : e₁ = ⟨Sum.inl (), (),
        fun x ↦ if x = 0 then RatInterval.singleton 0 else RatInterval.singleton 1,
        fun x ↦ if x = 0 then none else some 0, Sum.inl ()⟩ := he₁
    have h₂ : e₂ = ⟨Sum.inl (), (),
        fun x ↦ if x = 0 then RatInterval.singleton 0 else RatInterval.singleton 1,
        fun x ↦ if x = 0 then none else some 0, Sum.inl ()⟩ := he₂
    subst h₁; subst h₂
    exact ⟨rfl, rfl⟩

/-- **Counterexample to literal Lemma `\label{bijec}` (`main.tex:833-835`) and Corollary
`\label{cor1}` (`main.tex:842-844`) (forward direction)**:
in `counterexampleGameForward`, `T(𝒢_W)` and `T(\overline{𝒢_W})` take `((), 1)` from the initial
configuration (`0 + 1 · 0 = 0 ∈ [0, 0]` and `0 + 1 · 1 = 1 ∈ [1, 1]`), whereas `T(𝒢_U)` has no
transition from its initial configuration because `flow_U = 1` forces `t = 0` and `t = 1`
simultaneously. Hence no alternating simulation exists from `T(\overline{𝒢_W})` or `T(𝒢_W)` to
`T(𝒢_U)`. -/
public theorem literal_counterexample_forward :
    ¬ Simulates (toAugmentedStopwatch counterexampleGameForward)
        (toUpdatableTimedLiteral counterexampleGameForward) ∧
    ¬ Simulates counterexampleGameForward
        (toUpdatableTimedLiteral counterexampleGameForward) := by
  let G := counterexampleGameForward
  let e₀ : HybridEdge (Unit ⊕ Empty) (Fin 2) Unit :=
    ⟨Sum.inl (), (),
      fun x ↦ if x = 0 then RatInterval.singleton 0 else RatInterval.singleton 1,
      fun x ↦ if x = 0 then none else some 0,
      Sum.inl ()⟩
  have he₀ : e₀ ∈ G.edges := rfl
  -- Step 1: `toAugmentedStopwatch G` has a transition from `initConfig` at delay `t = 1`.
  have htrW : ∃ q', (toAugmentedStopwatch G).lts.Tr
      (toAugmentedStopwatch G).initConfig ((), (1 : NNReal)) q' := by
    let ebar := augEdge G e₀ he₀ (initMemFun G)
    refine ⟨(ebar.dst, resetApply ebar.rst
      ((toAugmentedStopwatch G).delayVal (toAugmentedStopwatch G).initConfig.1
        (toAugmentedStopwatch G).initConfig.2 1)),
      (toAugmentedStopwatch G).lts_tr_iff.mpr
        ⟨ebar, ((toAugmentedStopwatch G).stepWithEdge_iff).mpr ?_⟩⟩
    refine ⟨⟨e₀, he₀, initMemFun G, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
    intro x
    rw [InitializedSingularGame.delayVal_apply]
    match x with
    | ⟨0, _⟩ =>
      simp [toAugmentedStopwatch, augEdge, ebar, e₀, G, counterexampleGameForward]
    | ⟨1, _⟩ =>
      simp [toAugmentedStopwatch, augEdge, ebar, e₀, G, counterexampleGameForward]
  -- Step 2: `toUpdatableTimedLiteral G` has NO transition from `initConfig`.
  have hnoU : ∀ m q', ¬ (toUpdatableTimedLiteral G).lts.Tr
      (toUpdatableTimedLiteral G).initConfig m q' := by
    intro m q' htr
    rcases (toUpdatableTimedLiteral G).lts_tr_iff.mp htr with ⟨eU, hstep⟩
    rcases ((toUpdatableTimedLiteral G).stepWithEdge_iff).mp hstep with
      ⟨⟨e, he, f₁, rfl⟩, _, _, _, hgrd, _⟩
    have heq : e = e₀ := he
    have h0 : (toUpdatableTimedLiteral G).delayVal (toUpdatableTimedLiteral G).initConfig.1
        (toUpdatableTimedLiteral G).initConfig.2 m.2 0 ∈ (e.guard 0).toSet := hgrd 0
    have h1 : (toUpdatableTimedLiteral G).delayVal (toUpdatableTimedLiteral G).initConfig.1
        (toUpdatableTimedLiteral G).initConfig.2 m.2 1 ∈ (e.guard 1).toSet := hgrd 1
    rw [heq, InitializedSingularGame.delayVal_apply] at h0 h1
    have h0' : (m.2 : ℝ) = 0 := by
      simpa [toUpdatableTimedLiteral, e₀] using h0
    have h1' : (m.2 : ℝ) = 1 := by
      simpa [toUpdatableTimedLiteral, e₀] using h1
    linarith
  have hnotAug : ¬ Simulates (toAugmentedStopwatch G) (toUpdatableTimedLiteral G) := by
    intro hsim
    rcases simulates_iff.mp hsim with ⟨R, hR⟩
    obtain ⟨q', htr'⟩ := htrW
    obtain ⟨m', p', htrU, _⟩ := hR.sim.p1_step _ _ hR.init_rel
      (toAugmentedStopwatch G).initConfig_isPlayerOne ((), (1 : NNReal)) q' htr'
    exact hnoU m' p' htrU
  refine ⟨hnotAug, fun hsim ↦ hnotAug ?_⟩
  have hback : Simulates (toAugmentedStopwatch G) G :=
    simulates_iff.mpr ⟨flip (beta1Rel G), beta1Inv_witnessesSim G⟩
  exact hback.trans hsim

end LiteralSection4

section RepairedSection4

variable {L₁ L₂ X Act Obs : Type*}

/-- Minimum rational constant occurring in `G` (always `≤ 0`, since `0 ∈ usedConstants G`). -/
public noncomputable def minConst [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) : ℚ :=
  G.usedConstants_finite.toFinset.min' (by simpa using G.usedConstants_nonempty)

/-- Maximum rational constant occurring in `G` (always `≥ 0`, since `0 ∈ usedConstants G`). -/
public noncomputable def maxConst [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) : ℚ :=
  G.usedConstants_finite.toFinset.max' (by simpa using G.usedConstants_nonempty)

/-- Uniform compact delay bound `B = maxConst G - minConst G ≥ 0` bounding the maximum delay on
any edge that has at least one running variable (`flow = 1`). -/
public noncomputable def delayBound [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) : ℚ :=
  maxConst G - minConst G

/-- Every constant used in `G` is at least `minConst G`. -/
public theorem minConst_le_of_mem [Finite X] {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {q : ℚ} (hq : q ∈ G.usedConstants) :
    minConst G ≤ q :=
  Finset.min'_le _ q (G.usedConstants_finite.mem_toFinset.mpr hq)

/-- Every constant used in `G` is at most `maxConst G`. -/
public theorem le_maxConst_of_mem [Finite X] {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {q : ℚ} (hq : q ∈ G.usedConstants) :
    q ≤ maxConst G :=
  Finset.le_max' _ q (G.usedConstants_finite.mem_toFinset.mpr hq)

/-- `minConst G ≤ 0`. -/
public theorem minConst_le_zero [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    minConst G ≤ 0 :=
  minConst_le_of_mem G.zero_mem_usedConstants

/-- `0 ≤ delayBound G`. -/
public theorem delayBound_nonneg [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    0 ≤ delayBound G := by
  have hmin : minConst G ≤ 0 := minConst_le_zero G
  have hmax : 0 ≤ maxConst G := le_maxConst_of_mem G.zero_mem_usedConstants
  simp only [delayBound]
  linarith

/-- Repaired initial memory function: `none` for running variables (`flow = 1`) and `some 0` for
stopped variables (`flow = 0`). -/
@[expose]
public def initMemFunRep (G : InitializedSingularGame L₁ L₂ X Act Obs) : MemFun G :=
  fun x ↦ if G.flow (Sum.inl G.initLoc) x = 1 then none else some ⟨0, G.zero_mem_usedConstants⟩

/-- Repaired Step 1 intermediate stopwatch game `\overline{𝒢_W}^{\mathrm{rep}}`: identical to
`toAugmentedStopwatch G` except for the flow-consistent initial memory `initMemFunRep G`. -/
public def toAugmentedStopwatchRep [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (L₁ × MemFun G) (L₂ × MemFun G) X Act Obs where
  initLoc := (G.initLoc, initMemFunRep G)
  lbl := fun lbar ↦ G.lbl (projAugLoc lbar)
  flow := fun lbar x ↦ G.flow (projAugLoc lbar) x
  edges := {e' | ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
    e' = augEdge G e he f₁}
  edges_finite := augEdges_finite G
  initialized := by
    rintro _ ⟨e, he, f₁, rfl⟩ x hne
    exact G.initialized e he x (by simpa [augEdge] using hne)

/-- `toAugmentedStopwatchRep G` is an initialized stopwatch game whenever `G` is. -/
public theorem toAugmentedStopwatchRep_isStopwatchGame [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    (toAugmentedStopwatchRep G).IsStopwatchGame := by
  rw [InitializedSingularGame.isStopwatchGame_iff]
  intro lbar x
  exact (G.isStopwatchGame_iff.mp hW) (projAugLoc lbar) x

/-- Reachability invariant satisfied along all runs of `\overline{𝒢_W}^{\mathrm{rep}}` and
`𝒢_U^{\mathrm{rep}}`:
1. Every variable valuation is bounded below by `minConst G`.
2. Running variables (`flow = 1`) have memory `none`.
3. Stopped variables (`flow = 0`) have memory `some c` with `v(x) = c`. -/
public def RepInvariant [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config (L₁ × MemFun G) (L₂ × MemFun G) X) : Prop :=
  (∀ x, (minConst G : ℝ) ≤ q.2 x) ∧
  (∀ x, G.flow (projAugLoc q.1) x = 1 → memOfAugLoc q.1 x = none) ∧
  (∀ x, G.flow (projAugLoc q.1) x = 0 →
    ∃ c : G.UsedConst, memOfAugLoc q.1 x = some c ∧ q.2 x = (c.1 : ℝ))

/-- Static guard admissibility condition for an edge `e` at memory `f₁`: every variable stopped at
`e.src` has a recorded constant `c` satisfying `c ∈ e.guard x`. -/
public def StoppedGuardSat (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (f₁ : MemFun G) : Prop :=
  ∀ x, G.flow e.src x = 0 → ∃ c : G.UsedConst, f₁ x = some c ∧ (c.1 : ℝ) ∈ (e.guard x).toSet

/-- Repaired Step 2 edge transformation: replaces stopped-variable guards by `[c, c + delayBound G]`
and updates resets via `\eqref{overline.post}`. -/
public noncomputable def updatableRepEdge [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G) :
    HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act where
  src := pairAugLoc e.src f₁
  act := e.act
  guard := fun x ↦
    if G.flow e.src x = 0 then
      match f₁ x with
      | some c => ⟨c.1, c.1 + delayBound G, by linarith [delayBound_nonneg G]⟩
      | none => e.guard x
    else e.guard x
  rst := fun x ↦
    match nextMemFun G e he f₁ x with
    | some c => some c.1
    | none => e.rst x
  dst := pairAugLoc e.dst (nextMemFun G e he f₁)

private lemma updatableRepEdges_finite [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
      ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
        StoppedGuardSat G e f₁ ∧ e' = updatableRepEdge G e he f₁}.Finite := by
  have : Finite G.edges := G.edges_finite.to_subtype
  have : Finite (MemFun G) := memFun_finite G
  have hsub :
      {e' : HybridEdge ((L₁ × MemFun G) ⊕ (L₂ × MemFun G)) X Act |
        ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
          StoppedGuardSat G e f₁ ∧ e' = updatableRepEdge G e he f₁} ⊆
      Set.range (fun p : G.edges × MemFun G ↦ updatableRepEdge G p.1.1 p.1.2 p.2) := by
    rintro e' ⟨e, he, f₁, _, rfl⟩
    exact ⟨(⟨e, he⟩, f₁), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Repaired Step 2 updatable timed game `𝒢_U^{\mathrm{rep}}`: stays strictly within the class of
compact-interval updatable timed games (`flow = 1` everywhere, finite location sets). -/
public noncomputable def toUpdatableTimedRep [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (L₁ × MemFun G) (L₂ × MemFun G) X Act Obs where
  initLoc := (G.initLoc, initMemFunRep G)
  lbl := fun lbar ↦ G.lbl (projAugLoc lbar)
  flow := fun _ _ ↦ 1
  edges := {e' | ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (f₁ : MemFun G),
    StoppedGuardSat G e f₁ ∧ e' = updatableRepEdge G e he f₁}
  edges_finite := updatableRepEdges_finite G
  initialized := fun _ _ _ hne ↦ (hne rfl).elim

/-- `toUpdatableTimedRep G` is an updatable timed game (`main.tex:705-709`). -/
public theorem toUpdatableTimedRep_isUpdatableTimedGame [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    (toUpdatableTimedRep G).IsUpdatableTimedGame := by
  rw [InitializedSingularGame.isUpdatableTimedGame_iff]
  intro _ _; rfl

/-- Repaired `β₁` relation carrying the reachability invariant `RepInvariant`. -/
public def beta1RepRel [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p : Config L₁ L₂ X) (q : Config (L₁ × MemFun G) (L₂ × MemFun G) X) : Prop :=
  p.1 = projAugLoc q.1 ∧ p.2 = q.2 ∧ RepInvariant G q

/-- Repaired `β₂` relation: identity restricted to invariant-satisfying configurations. -/
public def beta2RepRel [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p q : Config (L₁ × MemFun G) (L₂ × MemFun G) X) : Prop :=
  p = q ∧ RepInvariant G p

/-- Repaired composite relation `β^{\mathrm{rep}} = β₁^{\mathrm{rep}} ∘ β₂^{\mathrm{rep}}`. -/
public def betaRepRel [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Config L₁ L₂ X → Config (L₁ × MemFun G) (L₂ × MemFun G) X → Prop :=
  Relation.Comp (beta1RepRel G) (beta2RepRel G)

private lemma delayVal_toAugmentedStopwatchRep [Finite X]
    (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (lbar : (L₁ × MemFun G) ⊕ (L₂ × MemFun G)) (v : X → ℝ) (t : NNReal) :
    (toAugmentedStopwatchRep G).delayVal lbar v t = G.delayVal (projAugLoc lbar) v t :=
  rfl

private lemma repInvariant_init [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (_ : G.IsStopwatchGame) :
    RepInvariant G (toAugmentedStopwatchRep G).initConfig := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change (minConst G : ℝ) ≤ (0 : ℝ)
    exact_mod_cast minConst_le_zero G
  · intro x hx
    simp only [InitializedSingularGame.initConfig_fst, toAugmentedStopwatchRep,
      memOfAugLoc, initMemFunRep]
    have hx' : G.flow (Sum.inl G.initLoc) x = 1 := hx
    simp [hx']
  · intro x hx
    have hx' : G.flow (Sum.inl G.initLoc) x = 0 := hx
    refine ⟨⟨0, G.zero_mem_usedConstants⟩, ?_, by simp⟩
    simp only [InitializedSingularGame.initConfig_fst, toAugmentedStopwatchRep,
      memOfAugLoc, initMemFunRep]
    simp [hx']

private lemma repInvariant_preserved_aug [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {q : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges)
    (hsrc : e.src = projAugLoc q.1) (t : NNReal)
    (hinv : RepInvariant G q) :
    let f₁ := memOfAugLoc q.1
    let q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X :=
      (pairAugLoc e.dst (nextMemFun G e he f₁),
        resetApply e.rst (G.delayVal e.src q.2 t))
    RepInvariant G q' := by
  rcases hinv with ⟨hmin, hrun, hstop⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only
    cases hrst : e.rst x with
    | some c =>
      rw [resetApply_some hrst]
      exact_mod_cast minConst_le_of_mem (G.rst_mem_usedConstants he hrst)
    | none =>
      rw [resetApply_none hrst, InitializedSingularGame.delayVal_apply]
      have hflow_nonneg : (0 : ℝ) ≤ (G.flow e.src x : ℝ) := by
        rcases (G.isStopwatchGame_iff.mp hW) e.src x with h0 | h1
        · simp [h0]
        · simp [h1]
      have hmul : (0 : ℝ) ≤ (t : ℝ) * (G.flow e.src x : ℝ) :=
        mul_nonneg t.coe_nonneg hflow_nonneg
      linarith [hmin x]
  · intro x hx
    dsimp only at hx ⊢
    rw [projAugLoc_pairAugLoc] at hx
    rw [memOfAugLoc_pairAugLoc, nextMemFun_of_flow_one hx]
  · intro x hx
    dsimp only at hx ⊢
    rw [projAugLoc_pairAugLoc] at hx
    have hne1 : G.flow e.dst x ≠ 1 := by rw [hx]; norm_num
    cases hrst : e.rst x with
    | some c =>
      refine ⟨⟨c, G.rst_mem_usedConstants he hrst⟩, ?_, ?_⟩
      · rw [memOfAugLoc_pairAugLoc, nextMemFun_of_rst_some hne1 hrst]
      · rw [resetApply_some hrst]
    | none =>
      have hflow_eq : G.flow e.src x = G.flow e.dst x := by
        by_contra hne
        exact G.initialized e he x hne hrst
      have hsrc0 : G.flow (projAugLoc q.1) x = 0 := by rw [← hsrc, hflow_eq, hx]
      obtain ⟨c, hc_mem, hc_val⟩ := hstop x hsrc0
      refine ⟨c, ?_, ?_⟩
      · rw [memOfAugLoc_pairAugLoc, nextMemFun_of_rst_none hne1 hrst, hc_mem]
      · rw [resetApply_none hrst, InitializedSingularGame.delayVal_apply]
        simp [hflow_eq, hx, hc_val]

private lemma toAugmentedStopwatchRep_step_forward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {p p' : Config L₁ L₂ X} {q : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hrel : beta1RepRel G p q) (htr : G.lts.Tr p m p') :
    ∃ q', (toAugmentedStopwatchRep G).lts.Tr q m q' ∧ beta1RepRel G p' q' := by
  rcases hrel with ⟨hl, hv, hinv⟩
  rcases G.lts_tr_iff.mp htr with ⟨e, hstep⟩
  rcases (G.stepWithEdge_iff).mp hstep with ⟨he, hsrc, hact, hdst, hgrd, hv'⟩
  let f₁ : MemFun G := memOfAugLoc q.1
  let ebar := augEdge G e he f₁
  let q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X :=
    (pairAugLoc e.dst (nextMemFun G e he f₁), p'.2)
  have hinv' : RepInvariant G q' := by
    have h := repInvariant_preserved_aug hW he (hsrc.trans hl) m.2 hinv
    have hv_eq : p'.2 = resetApply e.rst (G.delayVal e.src q.2 m.2) := by
      simpa [hsrc, hv] using hv'
    simpa [q', f₁, hv_eq] using h
  refine ⟨q', (toAugmentedStopwatchRep G).lts_tr_iff.mpr
    ⟨ebar, ((toAugmentedStopwatchRep G).stepWithEdge_iff).mpr ?_⟩, ?_⟩
  · refine ⟨⟨e, he, f₁, rfl⟩, ?_, hact, rfl, ?_, ?_⟩
    · simp only [ebar, augEdge, f₁, hsrc, hl, pairAugLoc_proj_mem]
    · intro x
      rw [delayVal_toAugmentedStopwatchRep, ← hl, ← hv]
      exact hgrd x
    · rw [delayVal_toAugmentedStopwatchRep, ← hl, ← hv]
      exact hv'
  · exact ⟨by simp [q', hdst], rfl, hinv'⟩

private lemma toAugmentedStopwatchRep_step_backward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {p : Config L₁ L₂ X} {q q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hrel : beta1RepRel G p q)
    (htr : (toAugmentedStopwatchRep G).lts.Tr q m q') :
    ∃ p', G.lts.Tr p m p' ∧ beta1RepRel G p' q' := by
  rcases hrel with ⟨hl, hv, hinv⟩
  rcases (toAugmentedStopwatchRep G).lts_tr_iff.mp htr with ⟨ebar, hstep⟩
  rcases ((toAugmentedStopwatchRep G).stepWithEdge_iff).mp hstep with
    ⟨⟨e, he, f₁, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
  have hsrc' : e.src = projAugLoc q.1 := by
    have h := congrArg projAugLoc hsrc
    simpa [augEdge] using h
  have hf₁ : f₁ = memOfAugLoc q.1 := by
    have h := congrArg memOfAugLoc hsrc
    simpa [augEdge] using h
  have hdst' : e.dst = projAugLoc q'.1 := by
    have h := congrArg projAugLoc hdst
    simpa [augEdge] using h
  have hv'' : q'.2 = resetApply e.rst (G.delayVal e.src q.2 m.2) := by
    rw [delayVal_toAugmentedStopwatchRep, ← hsrc'] at hv'
    exact hv'
  have hinv' : RepInvariant G q' := by
    have h := repInvariant_preserved_aug hW he hsrc' m.2 hinv
    have hq'_eq : q' = (pairAugLoc e.dst (nextMemFun G e he (memOfAugLoc q.1)),
        resetApply e.rst (G.delayVal e.src q.2 m.2)) := by
      ext
      · rw [← hdst, ← hf₁]; rfl
      · exact congrFun hv'' _
    rw [hq'_eq]
    exact h
  let p' : Config L₁ L₂ X := (projAugLoc q'.1, q'.2)
  refine ⟨p', G.lts_tr_iff.mpr ⟨e, (G.stepWithEdge_iff).mpr ?_⟩, rfl, rfl, hinv'⟩
  refine ⟨he, hsrc'.trans hl.symm, hact, hdst', ?_, ?_⟩
  · intro x
    have hx := hgrd x
    rw [delayVal_toAugmentedStopwatchRep, ← hl, ← hv] at hx
    exact hx
  · rw [delayVal_toAugmentedStopwatchRep, ← hl, ← hv] at hv'
    exact hv'

/-- Repaired Step 1 bisimulation between `T(𝒢_W)` and `T(\overline{𝒢_W}^{\mathrm{rep}})`. -/
public theorem beta1Rep_witnessesBisim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    WitnessesBisim G (toAugmentedStopwatchRep G) (beta1RepRel G) where
  forward := {
    sim := {
      same_player := fun _ _ h ↦ by simp [h.1]
      lbl_eq := fun _ _ h ↦ by
        simp [toAugmentedStopwatchRep, h.1]
      p1_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨q', htr', hrel'⟩ := toAugmentedStopwatchRep_step_forward hW h htr
        exact ⟨m, q', htr', hrel'⟩
      p2_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨p', htr', hrel'⟩ := toAugmentedStopwatchRep_step_backward hW h htr
        exact ⟨m, p', htr', hrel'⟩
    }
    init_rel := ⟨rfl, rfl, repInvariant_init hW⟩
  }
  backward := {
    sim := {
      same_player := fun _ _ h ↦ by simp [h.1]
      lbl_eq := fun _ _ h ↦ by
        simp [toAugmentedStopwatchRep, h.1]
      p1_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨p', htr', hrel'⟩ := toAugmentedStopwatchRep_step_backward hW h htr
        exact ⟨m, p', htr', hrel'⟩
      p2_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨q', htr', hrel'⟩ := toAugmentedStopwatchRep_step_forward hW h htr
        exact ⟨m, q', htr', hrel'⟩
    }
    init_rel := ⟨rfl, rfl, repInvariant_init hW⟩
  }

/-- Key post-valuation identity equating the reset result of `updatableRepEdge` (under clock flow
`1`) with that of `augEdge` (under stopwatch flow `G.flow`) on invariant-satisfying states. -/
private lemma postVal_updatableRep_eq [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {q : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges)
    (hsrc : e.src = projAugLoc q.1) (t tU : NNReal)
    (ht_run : ∀ x, G.flow e.src x = 1 → tU = t)
    (hinv : RepInvariant G q) :
    resetApply (updatableRepEdge G e he (memOfAugLoc q.1)).rst
      ((toUpdatableTimedRep G).delayVal q.1 q.2 tU) =
    resetApply e.rst (G.delayVal e.src q.2 t) := by
  rcases hinv with ⟨_, _, hstop⟩
  funext x
  rcases (G.isStopwatchGame_iff.mp hW) e.dst x with hdst0 | hdst1
  · have hne1 : G.flow e.dst x ≠ 1 := by rw [hdst0]; norm_num
    cases hrst : e.rst x with
    | some c =>
      have hnext := nextMemFun_of_rst_some (f₁ := memOfAugLoc q.1) (he := he) hne1 hrst
      have hrstU : (updatableRepEdge G e he (memOfAugLoc q.1)).rst x = some c := by
        simp [updatableRepEdge, hnext]
      rw [resetApply_some hrstU, resetApply_some hrst]
    | none =>
      have hflow_eq : G.flow e.src x = G.flow e.dst x := by
        by_contra hne
        exact G.initialized e he x hne hrst
      have hsrc0 : G.flow (projAugLoc q.1) x = 0 := by rw [← hsrc, hflow_eq, hdst0]
      obtain ⟨c, hc_mem, hc_val⟩ := hstop x hsrc0
      have hnext := nextMemFun_of_rst_none (f₁ := memOfAugLoc q.1) (he := he) hne1 hrst
      have hrstU : (updatableRepEdge G e he (memOfAugLoc q.1)).rst x = some c.1 := by
        simp [updatableRepEdge, hnext, hc_mem]
      rw [resetApply_some hrstU, resetApply_none hrst, InitializedSingularGame.delayVal_apply]
      simp [hflow_eq, hdst0, hc_val]
  · have hnext : nextMemFun G e he (memOfAugLoc q.1) x = none :=
      nextMemFun_of_flow_one hdst1
    have hrstU : (updatableRepEdge G e he (memOfAugLoc q.1)).rst x = e.rst x := by
      simp [updatableRepEdge, hnext]
    cases hrst : e.rst x with
    | some c =>
      rw [resetApply_some (hrstU.trans hrst), resetApply_some hrst]
    | none =>
      have hflow_eq : G.flow e.src x = G.flow e.dst x := by
        by_contra hne
        exact G.initialized e he x hne hrst
      have hsrc1 : G.flow e.src x = 1 := hflow_eq.trans hdst1
      have ht_eq : tU = t := ht_run x hsrc1
      rw [resetApply_none (hrstU.trans hrst), resetApply_none hrst,
        InitializedSingularGame.delayVal_apply, InitializedSingularGame.delayVal_apply]
      simp [toUpdatableTimedRep, hsrc1, ht_eq]

private lemma toUpdatableTimedRep_step_forward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {p p' : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hinv : RepInvariant G p)
    (htr : (toAugmentedStopwatchRep G).lts.Tr p m p') :
    ∃ m' q', (toUpdatableTimedRep G).lts.Tr p m' q' ∧ p' = q' ∧ RepInvariant G p' := by
  classical
  rcases (toAugmentedStopwatchRep G).lts_tr_iff.mp htr with ⟨ebar, hstep⟩
  rcases ((toAugmentedStopwatchRep G).stepWithEdge_iff).mp hstep with
    ⟨⟨e, he, f₁, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
  have hsrc' : e.src = projAugLoc p.1 := by
    have h := congrArg projAugLoc hsrc
    simpa [augEdge] using h
  have hf₁ : f₁ = memOfAugLoc p.1 := by
    have h := congrArg memOfAugLoc hsrc
    simpa [augEdge] using h
  -- Static stopped-guard satisfaction at `p`.
  have hsat : StoppedGuardSat G e f₁ := by
    intro x hx0
    have hsrc0 : G.flow (projAugLoc p.1) x = 0 := hsrc' ▸ hx0
    obtain ⟨c, hc_mem, hc_val⟩ := hinv.2.2 x hsrc0
    refine ⟨c, hf₁.symm ▸ hc_mem, ?_⟩
    have hx := hgrd x
    rw [InitializedSingularGame.delayVal_apply] at hx
    simpa [toAugmentedStopwatchRep, augEdge, hsrc0, hc_val] using hx
  -- Choose delay `tU`: keep `m.2` if any variable runs at `e.src`, else use `0`.
  by_cases hrun_ex : ∃ y : X, G.flow e.src y = 1
  · -- Subcase A: some variable `y` has flow `1`, bounding `m.2 ≤ delayBound G`.
    obtain ⟨y, hy1⟩ := hrun_ex
    have ht_le : (m.2 : ℝ) ≤ (delayBound G : ℝ) := by
      have hy := hgrd y
      have hy_src : G.flow (projAugLoc p.1) y = 1 := hsrc' ▸ hy1
      rw [InitializedSingularGame.delayVal_apply] at hy
      simp only [toAugmentedStopwatchRep, augEdge, hy_src,
        Rat.cast_one, mul_one, RatInterval.mem_toSet_iff] at hy
      have hmin_y : (minConst G : ℝ) ≤ p.2 y := hinv.1 y
      have hmax_y : ((e.guard y).upper : ℝ) ≤ (maxConst G : ℝ) := by
        exact_mod_cast le_maxConst_of_mem (G.upper_mem_usedConstants he y)
      simp only [delayBound, Rat.cast_sub]
      linarith
    let eU := updatableRepEdge G e he f₁
    have hpost := postVal_updatableRep_eq hW he hsrc' m.2 m.2 (fun _ _ ↦ rfl) hinv
    have hv1 : p'.2 = resetApply e.rst (G.delayVal e.src p.2 m.2) := by
      rw [delayVal_toAugmentedStopwatchRep, ← hsrc'] at hv'
      exact hv'
    have hvU : p'.2 = resetApply eU.rst ((toUpdatableTimedRep G).delayVal p.1 p.2 m.2) := by
      rw [hv1, ← hpost, ← hf₁]
    have hinv' : RepInvariant G p' := by
      have h := repInvariant_preserved_aug hW he hsrc' m.2 hinv
      have hp'_eq : p' = (pairAugLoc e.dst (nextMemFun G e he (memOfAugLoc p.1)),
          resetApply e.rst (G.delayVal e.src p.2 m.2)) := by
        ext
        · rw [← hdst, ← hf₁]; rfl
        · exact congrFun hv1 _
      rw [hp'_eq]
      exact h
    refine ⟨m, p', (toUpdatableTimedRep G).lts_tr_iff.mpr
      ⟨eU, ((toUpdatableTimedRep G).stepWithEdge_iff).mpr ?_⟩, rfl, hinv'⟩
    refine ⟨⟨e, he, f₁, hsat, rfl⟩, hsrc, hact, hdst, ?_, hvU⟩
    intro x
    rcases (G.isStopwatchGame_iff.mp hW) e.src x with hx0 | hx1
    · have hsrc0 : G.flow (projAugLoc p.1) x = 0 := hsrc' ▸ hx0
      obtain ⟨c, hc_mem, hc_val⟩ := hinv.2.2 x hsrc0
      have hc_f₁ : f₁ x = some c := hf₁.symm ▸ hc_mem
      rw [InitializedSingularGame.delayVal_apply]
      simp only [toUpdatableTimedRep, eU, updatableRepEdge,
        hx0, ↓reduceIte, hc_f₁, Rat.cast_one, mul_one, RatInterval.mem_toSet_iff, Rat.cast_add,
        hc_val]
      exact ⟨by linarith [m.2.coe_nonneg], by linarith⟩
    · have hne0 : G.flow e.src x ≠ 0 := by rw [hx1]; norm_num
      have hx_src : G.flow (projAugLoc p.1) x = 1 := hsrc' ▸ hx1
      have hx := hgrd x
      rw [InitializedSingularGame.delayVal_apply] at hx ⊢
      simpa [toUpdatableTimedRep, toAugmentedStopwatchRep,
        eU, updatableRepEdge, augEdge, hne0, hx_src] using hx
  · -- Subcase B: all variables are stopped at `e.src`, so use delay `0`.
    let m' : Move Act := (m.1, 0)
    let eU := updatableRepEdge G e he f₁
    have ht_run : ∀ x, G.flow e.src x = 1 → (0 : NNReal) = m.2 := fun x hx1 ↦
      (hrun_ex ⟨x, hx1⟩).elim
    have hpost := postVal_updatableRep_eq hW he hsrc' m.2 0 ht_run hinv
    have hv1 : p'.2 = resetApply e.rst (G.delayVal e.src p.2 m.2) := by
      rw [delayVal_toAugmentedStopwatchRep, ← hsrc'] at hv'
      exact hv'
    have hvU : p'.2 = resetApply eU.rst ((toUpdatableTimedRep G).delayVal p.1 p.2 0) := by
      rw [hv1, ← hpost, ← hf₁]
    have hinv' : RepInvariant G p' := by
      have h := repInvariant_preserved_aug hW he hsrc' m.2 hinv
      have hp'_eq : p' = (pairAugLoc e.dst (nextMemFun G e he (memOfAugLoc p.1)),
          resetApply e.rst (G.delayVal e.src p.2 m.2)) := by
        ext
        · rw [← hdst, ← hf₁]; rfl
        · exact congrFun hv1 _
      rw [hp'_eq]
      exact h
    refine ⟨m', p', (toUpdatableTimedRep G).lts_tr_iff.mpr
      ⟨eU, ((toUpdatableTimedRep G).stepWithEdge_iff).mpr ?_⟩, rfl, hinv'⟩
    refine ⟨⟨e, he, f₁, hsat, rfl⟩, hsrc, hact, hdst, ?_, hvU⟩
    intro x
    have hx0 : G.flow e.src x = 0 := by
      rcases (G.isStopwatchGame_iff.mp hW) e.src x with h0 | h1
      · exact h0
      · exact (hrun_ex ⟨x, h1⟩).elim
    have hsrc0 : G.flow (projAugLoc p.1) x = 0 := hsrc' ▸ hx0
    obtain ⟨c, hc_mem, hc_val⟩ := hinv.2.2 x hsrc0
    have hc_f₁ : f₁ x = some c := hf₁.symm ▸ hc_mem
    have hB : (0 : ℝ) ≤ (delayBound G : ℝ) := by exact_mod_cast delayBound_nonneg G
    rw [InitializedSingularGame.delayVal_apply]
    simp only [toUpdatableTimedRep, eU, updatableRepEdge,
      hx0, ↓reduceIte, hc_f₁, m', NNReal.coe_zero, zero_mul, add_zero, RatInterval.mem_toSet_iff,
      Rat.cast_add, hc_val]
    exact ⟨le_rfl, by linarith⟩

private lemma toUpdatableTimedRep_step_backward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame)
    {p q' : Config (L₁ × MemFun G) (L₂ × MemFun G) X}
    {m : Move Act} (hinv : RepInvariant G p)
    (htr : (toUpdatableTimedRep G).lts.Tr p m q') :
    ∃ m' p', (toAugmentedStopwatchRep G).lts.Tr p m' p' ∧ p' = q' ∧ RepInvariant G p' := by
  rcases (toUpdatableTimedRep G).lts_tr_iff.mp htr with ⟨eU, hstep⟩
  rcases ((toUpdatableTimedRep G).stepWithEdge_iff).mp hstep with
    ⟨⟨e, he, f₁, hsat, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
  have hsrc' : e.src = projAugLoc p.1 := by
    have h := congrArg projAugLoc hsrc
    simpa [updatableRepEdge] using h
  have hf₁ : f₁ = memOfAugLoc p.1 := by
    have h := congrArg memOfAugLoc hsrc
    simpa [updatableRepEdge] using h
  let ebar := augEdge G e he f₁
  have hpost := postVal_updatableRep_eq hW he hsrc' m.2 m.2 (fun _ _ ↦ rfl) hinv
  have hv1 : q'.2 = resetApply e.rst (G.delayVal e.src p.2 m.2) := by
    have h1 : resetApply (updatableRepEdge G e he f₁).rst
        ((toUpdatableTimedRep G).delayVal p.1 p.2 m.2) =
        resetApply e.rst (G.delayVal e.src p.2 m.2) := by
      rw [hf₁]; exact hpost
    rw [hv', h1]
  have hvW : q'.2 = resetApply ebar.rst ((toAugmentedStopwatchRep G).delayVal p.1 p.2 m.2) := by
    rw [delayVal_toAugmentedStopwatchRep, ← hsrc']
    exact hv1
  have hinv' : RepInvariant G q' := by
    have h := repInvariant_preserved_aug hW he hsrc' m.2 hinv
    have hq'_eq : q' = (pairAugLoc e.dst (nextMemFun G e he (memOfAugLoc p.1)),
        resetApply e.rst (G.delayVal e.src p.2 m.2)) := by
      ext
      · rw [← hdst, ← hf₁]; rfl
      · exact congrFun hv1 _
    rw [hq'_eq]
    exact h
  refine ⟨m, q', (toAugmentedStopwatchRep G).lts_tr_iff.mpr
    ⟨ebar, ((toAugmentedStopwatchRep G).stepWithEdge_iff).mpr ?_⟩, rfl, hinv'⟩
  refine ⟨⟨e, he, f₁, rfl⟩, hsrc, hact, hdst, ?_, hvW⟩
  intro x
  rcases (G.isStopwatchGame_iff.mp hW) e.src x with hx0 | hx1
  · have hsrc0 : G.flow (projAugLoc p.1) x = 0 := hsrc' ▸ hx0
    obtain ⟨c, hc_mem, hc_val⟩ := hinv.2.2 x hsrc0
    obtain ⟨c', hc'_mem, hc'_grd⟩ := hsat x hx0
    have hceq : c = c' := Option.some.inj ((hf₁.symm ▸ hc_mem).symm.trans hc'_mem)
    rw [InitializedSingularGame.delayVal_apply]
    simpa [toAugmentedStopwatchRep, ebar, augEdge, hsrc0, hc_val, hceq] using hc'_grd
  · have hne0 : G.flow e.src x ≠ 0 := by rw [hx1]; norm_num
    have hx_src : G.flow (projAugLoc p.1) x = 1 := hsrc' ▸ hx1
    have hx := hgrd x
    rw [InitializedSingularGame.delayVal_apply] at hx ⊢
    simpa [toUpdatableTimedRep, toAugmentedStopwatchRep,
      updatableRepEdge, ebar, augEdge, hne0, hx_src] using hx

/-- **Repaired Lemma `\label{bijec}` (`main.tex:833-835`)**: `beta2RepRel G` witnesses alternating
bisimilarity between `T(\overline{𝒢_W}^{\mathrm{rep}})` and `T(𝒢_U^{\mathrm{rep}})`. -/
public theorem beta2Rep_witnessesBisim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    WitnessesBisim (toAugmentedStopwatchRep G) (toUpdatableTimedRep G) (beta2RepRel G) where
  forward := {
    sim := {
      same_player := fun _ _ h ↦ h.1 ▸ rfl
      lbl_eq := fun _ _ h ↦ by
        simp [toAugmentedStopwatchRep, toUpdatableTimedRep, h.1]
      p1_step := fun p q h _ m p' htr ↦ by
        rcases h with ⟨rfl, hinv⟩
        obtain ⟨m', q', htrU, heq, hinv'⟩ := toUpdatableTimedRep_step_forward hW hinv htr
        exact ⟨m', q', htrU, heq, hinv'⟩
      p2_step := fun p q h _ m' q' htr ↦ by
        rcases h with ⟨rfl, hinv⟩
        obtain ⟨m, p', htrW, heq, hinv'⟩ := toUpdatableTimedRep_step_backward hW hinv htr
        exact ⟨m, p', htrW, heq, hinv'⟩
    }
    init_rel := ⟨rfl, repInvariant_init hW⟩
  }
  backward := {
    sim := {
      same_player := fun _ _ h ↦ h.1 ▸ rfl
      lbl_eq := fun _ _ h ↦ by
        simp [toAugmentedStopwatchRep, toUpdatableTimedRep, h.1]
      p1_step := fun q p h _ m' q' htr ↦ by
        rcases h with ⟨rfl, hinv⟩
        obtain ⟨m, p', htrW, heq, hinv'⟩ := toUpdatableTimedRep_step_backward hW hinv htr
        exact ⟨m, p', htrW, heq, hinv'⟩
      p2_step := fun q p h _ m p' htr ↦ by
        rcases h with ⟨rfl, hinv⟩
        obtain ⟨m', q', htrU, heq, hinv'⟩ := toUpdatableTimedRep_step_forward hW hinv htr
        exact ⟨m', q', htrU, heq, hinv'⟩
    }
    init_rel := ⟨rfl, repInvariant_init hW⟩
  }

/-- **Repaired Corollary `\label{cor1}` (`main.tex:842-844`)**: `betaRepRel G` witnesses
alternating bisimilarity between `T(𝒢_W)` and `T(𝒢_U^{\mathrm{rep}})`. -/
public theorem betaRep_witnessesBisim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    WitnessesBisim G (toUpdatableTimedRep G) (betaRepRel G) :=
  (beta1Rep_witnessesBisim hW).comp (beta2Rep_witnessesBisim hW)

/-- Every initialized stopwatch game is alternating bisimilar to the compact-interval updatable
timed game `toUpdatableTimedRep G`. -/
public theorem stopwatch_bisimilar_updatableRep [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hW : G.IsStopwatchGame) :
    Bisimilar G (toUpdatableTimedRep G) :=
  bisimilar_iff.mpr ⟨betaRepRel G, betaRep_witnessesBisim hW⟩

/-- The repaired stopwatch-to-updatable transformation preserves syntactic edge determinism. -/
public theorem toUpdatableTimedRep_edgeDeterministic [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hdet : G.EdgeDeterministic) :
    (toUpdatableTimedRep G).EdgeDeterministic := by
  classical
  rw [InitializedSingularGame.edgeDeterministic_iff]
  rintro _ ⟨e₁, he₁, f₁, hsat₁, rfl⟩ _ ⟨e₂, he₂, f₂, hsat₂, rfl⟩ hsrc hact ⟨v, hv₁, hv₂⟩
  have hsrc' : e₁.src = e₂.src := by
    have h := congrArg projAugLoc hsrc
    simpa [updatableRepEdge] using h
  have hf_eq : f₁ = f₂ := by
    have h := congrArg memOfAugLoc hsrc
    simpa [updatableRepEdge] using h
  subst hf_eq
  change e₁.act = e₂.act at hact
  let vtilde : X → ℝ := fun x ↦
    if G.flow e₁.src x = 0 then
      match f₁ x with
      | some c => (c.1 : ℝ)
      | none => v x
    else v x
  have hvtilde₁ : ∀ x, vtilde x ∈ (e₁.guard x).toSet := by
    intro x
    by_cases h0 : G.flow e₁.src x = 0
    · obtain ⟨c, hc_mem, hc_grd⟩ := hsat₁ x h0
      simpa [vtilde, h0, hc_mem] using hc_grd
    · have hx := hv₁ x
      simpa [vtilde, updatableRepEdge, h0] using hx
  have hvtilde₂ : ∀ x, vtilde x ∈ (e₂.guard x).toSet := by
    intro x
    by_cases h0 : G.flow e₁.src x = 0
    · obtain ⟨c, hc_mem, hc_grd⟩ := hsat₂ x (hsrc' ▸ h0)
      simpa [vtilde, h0, hc_mem] using hc_grd
    · have hx := hv₂ x
      have h0' : G.flow e₂.src x ≠ 0 := hsrc' ▸ h0
      simpa [vtilde, updatableRepEdge, h0, h0'] using hx
  have ⟨hdst, hrst⟩ :=
    (G.edgeDeterministic_iff.mp hdet) e₁ he₁ e₂ he₂ hsrc' hact ⟨vtilde, hvtilde₁, hvtilde₂⟩
  have hnext_eq : nextMemFun G e₁ he₁ f₁ = nextMemFun G e₂ he₂ f₁ := by
    funext x
    by_cases h1 : G.flow e₁.dst x = 1
    · have h2 : G.flow e₂.dst x = 1 := hdst ▸ h1
      rw [nextMemFun_of_flow_one h1, nextMemFun_of_flow_one h2]
    · have h2 : G.flow e₂.dst x ≠ 1 := hdst ▸ h1
      cases hr₁ : e₁.rst x with
      | none =>
        have hr₂ : e₂.rst x = none := hrst ▸ hr₁
        rw [nextMemFun_of_rst_none h1 hr₁, nextMemFun_of_rst_none h2 hr₂]
      | some q =>
        have hr₂ : e₂.rst x = some q := hrst ▸ hr₁
        rw [nextMemFun_of_rst_some h1 hr₁, nextMemFun_of_rst_some h2 hr₂]
  refine ⟨by simp [updatableRepEdge, hdst, hnext_eq], ?_⟩
  funext x
  simp [updatableRepEdge, hnext_eq, hrst]

end RepairedSection4

end Papers.arxiv_2409_05498
