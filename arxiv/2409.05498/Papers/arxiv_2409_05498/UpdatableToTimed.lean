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
import Mathlib.Tactic.Linarith

/-!
# Section 5: From Updatable Timed Games to Timed Turn-Based Games

Formalizes Section 5 (`main.tex:846-1039`) of Dima, Hammami, Oualhadj, and Laleau
(`arXiv:2409.05498`):

- The offset-encoding transformation `toTimed` sending an updatable timed game `𝒢_U` to a timed
  turn-based game `𝒢_T` whose clocks are only reset to `0` (`main.tex:855-880`).
- The relations `gamma2Rel` (`γ₂`, `main.tex:885-889`) and `gamma2InvRel` (`γ₂⁻¹`,
  `main.tex:890-894`).
- **Lemma (`\label{lemma.gamma2}`, `main.tex:897-900`)**: `gamma2_witnessesSim` (`γ₂` witnesses
  `T(𝒢_U) ⪯_s T(𝒢_T)`).
- **Lemma (`main.tex:970-972`)**: `gamma2Inv_witnessesSim` (`γ₂⁻¹` witnesses
  `T(𝒢_T) ⪯_s T(𝒢_U)`).
- Finiteness of the constructed location sets (`offsetFun_finite`) and preservation of syntactic
  edge determinism (`toTimed_edgeDeterministic`).
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

section UpdatableToTimed

variable {L₁ L₂ X Act Obs : Type*}

/-- Offset function `g : X → K_U` recording the last rational update value of each clock
(`main.tex:864`). -/
public abbrev OffsetFun (G : InitializedSingularGame L₁ L₂ X Act Obs) : Type _ :=
  X → G.UsedConst

/-- `OffsetFun G` is finite whenever `X` is finite. -/
public theorem offsetFun_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Finite (OffsetFun G) := by
  have : Finite G.UsedConst := G.usedConst_finite
  infer_instance

/-- Projection of a timed-game location `(l, g)` to the base location `l`. -/
@[expose]
public def projTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G) → L₁ ⊕ L₂
  | Sum.inl p => Sum.inl p.1
  | Sum.inr p => Sum.inr p.1

/-- Offset component `g` of a timed-game location `(l, g)`. -/
@[expose]
public def offsetOfTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G) → OffsetFun G
  | Sum.inl p => p.2
  | Sum.inr p => p.2

/-- Pairing a base location `l : L₁ ⊕ L₂` with an offset function `g : OffsetFun G`. -/
@[expose]
public def pairTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs} :
    (L₁ ⊕ L₂) → OffsetFun G → (L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)
  | Sum.inl l, g => Sum.inl (l, g)
  | Sum.inr l, g => Sum.inr (l, g)

@[simp]
public theorem projTimedLoc_pairTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (l : L₁ ⊕ L₂) (g : OffsetFun G) :
    projTimedLoc (pairTimedLoc l g) = l := by
  cases l <;> rfl

@[simp]
public theorem offsetOfTimedLoc_pairTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (l : L₁ ⊕ L₂) (g : OffsetFun G) :
    offsetOfTimedLoc (pairTimedLoc l g) = g := by
  cases l <;> rfl

@[simp]
public theorem pairTimedLoc_proj_offset {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (lt : (L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)) :
    pairTimedLoc (projTimedLoc lt) (offsetOfTimedLoc lt) = lt := by
  cases lt with
  | inl p => rfl
  | inr p => rfl

@[simp]
public theorem isLeft_projTimedLoc {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (lt : (L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)) :
    (projTimedLoc lt).isLeft = lt.isLeft := by
  cases lt <;> rfl

/-- Initial offset function `g_{l₀} : X → {0}` (`main.tex:863`). -/
@[expose]
public def initOffsetFun (G : InitializedSingularGame L₁ L₂ X Act Obs) : OffsetFun G :=
  fun _ ↦ ⟨0, G.zero_mem_usedConstants⟩

/-- Target offset update `g_{l₂}` along an edge `e ∈ G.edges` (`main.tex:872-876`,
`\eqref{g.t}`). -/
@[expose]
public def nextOffsetFun (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (g₁ : OffsetFun G) : OffsetFun G :=
  fun x ↦ match h : e.rst x with
    | some q => ⟨q, G.rst_mem_usedConstants he h⟩
    | none => g₁ x

/-- `nextOffsetFun` updates the offset to `q` when `e.rst x = some q`. -/
public theorem nextOffsetFun_of_rst_some {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {he : e ∈ G.edges} {g₁ : OffsetFun G} {x : X} {q : ℚ}
    (hr : e.rst x = some q) :
    nextOffsetFun G e he g₁ x = ⟨q, G.rst_mem_usedConstants he hr⟩ := by
  simp only [nextOffsetFun]
  split
  · rename_i q' hq'
    have hqq : q' = q := Option.some.inj (hq'.symm.trans hr)
    subst hqq
    rfl
  · rename_i hnone
    simp [hr] at hnone

/-- `nextOffsetFun` preserves `g₁ x` when `e.rst x = none`. -/
public theorem nextOffsetFun_of_rst_none {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {he : e ∈ G.edges} {g₁ : OffsetFun G} {x : X}
    (hr : e.rst x = none) :
    nextOffsetFun G e he g₁ x = g₁ x := by
  simp only [nextOffsetFun]
  split
  · rename_i q' hq'
    simp [hr] at hq'
  · rfl

/-- Transformed edge `e^t` in `𝒢_T` corresponding to `e ∈ G.edges` and offset `g₁`
(`main.tex:867-879`). Clocks in `r = {x | e.rst x ≠ none}` are reset strictly to `0`. -/
public def timedEdge (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (g₁ : OffsetFun G) :
    HybridEdge ((L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)) X Act where
  src := pairTimedLoc e.src g₁
  act := e.act
  guard := fun x ↦ (e.guard x).shiftSub (g₁ x).1
  rst := fun x ↦ if (e.rst x).isSome then some 0 else none
  dst := pairTimedLoc e.dst (nextOffsetFun G e he g₁)

private lemma timedEdges_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    {e' : HybridEdge ((L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)) X Act |
      ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (g₁ : OffsetFun G),
        e' = timedEdge G e he g₁}.Finite := by
  have : Finite G.edges := G.edges_finite.to_subtype
  have : Finite (OffsetFun G) := offsetFun_finite G
  have hsub :
      {e' : HybridEdge ((L₁ × OffsetFun G) ⊕ (L₂ × OffsetFun G)) X Act |
        ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (g₁ : OffsetFun G),
          e' = timedEdge G e he g₁} ⊆
      Set.range (fun p : G.edges × OffsetFun G ↦ timedEdge G p.1.1 p.1.2 p.2) := by
    rintro e' ⟨e, he, g₁, rfl⟩
    exact ⟨(⟨e, he⟩, g₁), rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Section 5 transformation `𝒢_U ↦ 𝒢_T` producing a timed turn-based game
(`main.tex:857-880`). -/
public def toTimed [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame (L₁ × OffsetFun G) (L₂ × OffsetFun G) X Act Obs where
  initLoc := (G.initLoc, initOffsetFun G)
  lbl := fun lt ↦ G.lbl (projTimedLoc lt)
  flow := fun _ _ ↦ 1
  edges := {e' | ∃ (e : HybridEdge (L₁ ⊕ L₂) X Act) (he : e ∈ G.edges) (g₁ : OffsetFun G),
    e' = timedEdge G e he g₁}
  edges_finite := timedEdges_finite G
  initialized := fun _ _ _ hne ↦ (hne rfl).elim

/-- `toTimed G` is a timed turn-based game (`main.tex:847-850`). -/
public theorem toTimed_isTimedGame [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    (toTimed G).IsTimedGame := by
  rw [InitializedSingularGame.isTimedGame_iff]
  refine ⟨by rw [InitializedSingularGame.isUpdatableTimedGame_iff]; intro _ _; rfl, ?_⟩
  rintro _ ⟨e, he, g₁, rfl⟩ x q hq
  simp only [timedEdge] at hq
  split_ifs at hq
  exact (Option.some.inj hq).symm

/-- Relation `γ₂ ⊆ Q(𝒢_U) × Q(𝒢_T)` (`main.tex:885-889`):
`((l, v), ((l, g_l), v^t)) ∈ γ₂` iff `v^t(x) = v(x) - g_l(x)` for all `x`. -/
public def gamma2Rel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p : Config L₁ L₂ X) (q : Config (L₁ × OffsetFun G) (L₂ × OffsetFun G) X) : Prop :=
  p.1 = projTimedLoc q.1 ∧ ∀ x, q.2 x = p.2 x - ((offsetOfTimedLoc q.1 x).1 : ℝ)

/-- Inverse relation `γ₂⁻¹ ⊆ Q(𝒢_T) × Q(𝒢_U)` (`main.tex:890-894`):
`(((l, g_l), v^t), (l, v)) ∈ γ₂⁻¹` iff `v(x) = v^t(x) + g_l(x)` for all `x`. -/
public def gamma2InvRel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config (L₁ × OffsetFun G) (L₂ × OffsetFun G) X) (p : Config L₁ L₂ X) : Prop :=
  p.1 = projTimedLoc q.1 ∧ ∀ x, p.2 x = q.2 x + ((offsetOfTimedLoc q.1 x).1 : ℝ)

/-- `flip (gamma2Rel G)` coincides with `gamma2InvRel G`. -/
public theorem flip_gamma2Rel (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    flip (gamma2Rel G) = gamma2InvRel G := by
  funext q p
  exact propext ⟨fun ⟨hl, hv⟩ ↦ ⟨hl, fun x ↦ by linarith [hv x]⟩,
    fun ⟨hl, hv⟩ ↦ ⟨hl, fun x ↦ by linarith [hv x]⟩⟩

private lemma toTimed_step_forward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame)
    {p p' : Config L₁ L₂ X} {q : Config (L₁ × OffsetFun G) (L₂ × OffsetFun G) X}
    {m : Move Act} (hrel : gamma2Rel G p q) (htr : G.lts.Tr p m p') :
    ∃ q', (toTimed G).lts.Tr q m q' ∧ gamma2Rel G p' q' := by
  rcases hrel with ⟨hl, hv⟩
  rcases G.lts_tr_iff.mp htr with ⟨e, hstep⟩
  rcases (G.stepWithEdge_iff).mp hstep with ⟨he, hsrc, hact, hdst, hgrd, hv'⟩
  let g₁ : OffsetFun G := offsetOfTimedLoc q.1
  let eT := timedEdge G e he g₁
  let vT' : X → ℝ := resetApply eT.rst ((toTimed G).delayVal q.1 q.2 m.2)
  let q' : Config (L₁ × OffsetFun G) (L₂ × OffsetFun G) X :=
    (pairTimedLoc e.dst (nextOffsetFun G e he g₁), vT')
  refine ⟨q', (toTimed G).lts_tr_iff.mpr ⟨eT, ((toTimed G).stepWithEdge_iff).mpr ?_⟩, ?_⟩
  · refine ⟨⟨e, he, g₁, rfl⟩, ?_, hact, rfl, ?_, rfl⟩
    · simp only [eT, timedEdge, g₁, hsrc, hl, pairTimedLoc_proj_offset]
    · intro x
      have hx := hgrd x
      have h1 : G.flow p.1 x = 1 := (G.isUpdatableTimedGame_iff.mp hU) p.1 x
      have hshift : (toTimed G).delayVal q.1 q.2 m.2 x =
          G.delayVal p.1 p.2 m.2 x - ((g₁ x).1 : ℝ) := by
        rw [InitializedSingularGame.delayVal_apply, InitializedSingularGame.delayVal_apply]
        simp only [toTimed, h1, Rat.cast_one, mul_one, g₁]
        linarith [hv x]
      rw [hshift]
      exact ((e.guard x).sub_mem_shiftSub_iff (g₁ x).1 _).mpr hx
  · refine ⟨by simp [q', hdst], ?_⟩
    intro x
    have h1 : G.flow p.1 x = 1 := (G.isUpdatableTimedGame_iff.mp hU) p.1 x
    have hvp' : p'.2 x = resetApply e.rst (G.delayVal p.1 p.2 m.2) x := congrFun hv' x
    simp only [q', offsetOfTimedLoc_pairTimedLoc, vT']
    cases hrst : e.rst x with
    | none =>
      have hnext := nextOffsetFun_of_rst_none (he := he) (g₁ := g₁) hrst
      have hrstT : eT.rst x = none := by simp [eT, timedEdge, hrst]
      rw [hnext, resetApply_none hrstT, hvp', resetApply_none hrst,
        InitializedSingularGame.delayVal_apply, InitializedSingularGame.delayVal_apply]
      simp only [toTimed, h1, Rat.cast_one, mul_one, g₁]
      linarith [hv x]
    | some c =>
      have hnext := nextOffsetFun_of_rst_some (he := he) (g₁ := g₁) hrst
      have hrstT : eT.rst x = some 0 := by simp [eT, timedEdge, hrst]
      rw [hnext, resetApply_some hrstT, hvp', resetApply_some hrst]
      simp

private lemma toTimed_step_backward [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame)
    {p : Config L₁ L₂ X} {q q' : Config (L₁ × OffsetFun G) (L₂ × OffsetFun G) X}
    {m : Move Act} (hrel : gamma2Rel G p q) (htr : (toTimed G).lts.Tr q m q') :
    ∃ p', G.lts.Tr p m p' ∧ gamma2Rel G p' q' := by
  rcases hrel with ⟨hl, hv⟩
  rcases (toTimed G).lts_tr_iff.mp htr with ⟨eT, hstep⟩
  rcases ((toTimed G).stepWithEdge_iff).mp hstep with
    ⟨⟨e, he, g₁, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
  have hsrc' : e.src = p.1 := by
    have h := congrArg projTimedLoc hsrc
    simpa [timedEdge, hl] using h
  have hg₁ : g₁ = offsetOfTimedLoc q.1 := by
    have h := congrArg offsetOfTimedLoc hsrc
    simpa [timedEdge] using h
  have hdst' : e.dst = projTimedLoc q'.1 := by
    have h := congrArg projTimedLoc hdst
    simpa [timedEdge] using h
  have hg₂ : nextOffsetFun G e he g₁ = offsetOfTimedLoc q'.1 := by
    have h := congrArg offsetOfTimedLoc hdst
    simpa [timedEdge] using h
  let p' : Config L₁ L₂ X := (projTimedLoc q'.1, resetApply e.rst (G.delayVal p.1 p.2 m.2))
  refine ⟨p', G.lts_tr_iff.mpr ⟨e, (G.stepWithEdge_iff).mpr ?_⟩, rfl, ?_⟩
  · refine ⟨he, hsrc', hact, hdst', ?_, rfl⟩
    intro x
    have hx := hgrd x
    have h1 : G.flow p.1 x = 1 := (G.isUpdatableTimedGame_iff.mp hU) p.1 x
    have hshift : (toTimed G).delayVal q.1 q.2 m.2 x =
        G.delayVal p.1 p.2 m.2 x - ((g₁ x).1 : ℝ) := by
      rw [InitializedSingularGame.delayVal_apply, InitializedSingularGame.delayVal_apply]
      simp only [toTimed, h1, Rat.cast_one, mul_one, hg₁]
      linarith [hv x]
    rw [hshift] at hx
    exact ((e.guard x).sub_mem_shiftSub_iff (g₁ x).1 _).mp hx
  · intro x
    have h1 : G.flow p.1 x = 1 := (G.isUpdatableTimedGame_iff.mp hU) p.1 x
    have hvq' : q'.2 x =
        resetApply (timedEdge G e he g₁).rst ((toTimed G).delayVal q.1 q.2 m.2) x :=
      congrFun hv' x
    rw [← hg₂, hvq']
    cases hrst : e.rst x with
    | none =>
      have hnext := nextOffsetFun_of_rst_none (he := he) (g₁ := g₁) hrst
      have hrstT : (timedEdge G e he g₁).rst x = none := by simp [timedEdge, hrst]
      rw [hnext, resetApply_none hrstT]
      change (toTimed G).delayVal q.1 q.2 m.2 x =
        resetApply e.rst (G.delayVal p.1 p.2 m.2) x - ((g₁ x).1 : ℝ)
      rw [resetApply_none hrst, InitializedSingularGame.delayVal_apply,
        InitializedSingularGame.delayVal_apply]
      simp only [toTimed, h1, Rat.cast_one, mul_one, hg₁]
      linarith [hv x]
    | some c =>
      have hnext := nextOffsetFun_of_rst_some (he := he) (g₁ := g₁) hrst
      have hrstT : (timedEdge G e he g₁).rst x = some 0 := by simp [timedEdge, hrst]
      rw [hnext, resetApply_some hrstT]
      change ((0 : ℚ) : ℝ) = resetApply e.rst (G.delayVal p.1 p.2 m.2) x - (c : ℝ)
      rw [resetApply_some hrst]
      simp

/-- **Lemma (`\label{lemma.gamma2}`, `main.tex:897-900`)**: `γ₂` witnesses
`T(𝒢_U) ⪯_s T(𝒢_T)`. -/
public theorem gamma2_witnessesSim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame) :
    WitnessesSim G (toTimed G) (gamma2Rel G) where
  sim := {
    same_player := fun _ _ h ↦ by simp [h.1]
    lbl_eq := fun _ _ h ↦ by
      simp [toTimed, h.1]
    p1_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨q', htr', hrel'⟩ := toTimed_step_forward hU h htr
      exact ⟨m, q', htr', hrel'⟩
    p2_step := fun _ _ h _ m _ htr ↦ by
      obtain ⟨p', htr', hrel'⟩ := toTimed_step_backward hU h htr
      exact ⟨m, p', htr', hrel'⟩
  }
  init_rel := ⟨rfl, fun _ ↦ by
    simp [toTimed, offsetOfTimedLoc, initOffsetFun]⟩

/-- **Lemma (`main.tex:970-972`)**: `γ₂⁻¹` witnesses `T(𝒢_T) ⪯_s T(𝒢_U)`. -/
public theorem gamma2Inv_witnessesSim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame) :
    WitnessesSim (toTimed G) G (gamma2InvRel G) := by
  rw [← flip_gamma2Rel]
  exact {
    sim := {
      same_player := fun _ _ h ↦ by simp [h.1]
      lbl_eq := fun _ _ h ↦ by
        simp [toTimed, h.1]
      p1_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨p', htr', hrel'⟩ := toTimed_step_backward hU h htr
        exact ⟨m, p', htr', hrel'⟩
      p2_step := fun _ _ h _ m _ htr ↦ by
        obtain ⟨q', htr', hrel'⟩ := toTimed_step_forward hU h htr
        exact ⟨m, q', htr', hrel'⟩
    }
    init_rel := ⟨rfl, fun _ ↦ by
      simp [toTimed, offsetOfTimedLoc, initOffsetFun]⟩
  }

/-- `γ₂` witnesses alternating bisimilarity between `T(𝒢_U)` and `T(𝒢_T)`. -/
public theorem gamma2_witnessesBisim [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame) :
    WitnessesBisim G (toTimed G) (gamma2Rel G) where
  forward := gamma2_witnessesSim hU
  backward := by
    rw [flip_gamma2Rel]
    exact gamma2Inv_witnessesSim hU

/-- Every updatable timed game is alternating bisimilar to the timed turn-based game
`toTimed G`. -/
public theorem updatable_bisimilar_timed [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hU : G.IsUpdatableTimedGame) :
    Bisimilar G (toTimed G) :=
  bisimilar_iff.mpr ⟨gamma2Rel G, gamma2_witnessesBisim hU⟩

/-- The updatable-to-timed transformation preserves syntactic edge determinism. -/
public theorem toTimed_edgeDeterministic [Finite X]
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hdet : G.EdgeDeterministic) :
    (toTimed G).EdgeDeterministic := by
  rw [InitializedSingularGame.edgeDeterministic_iff]
  rintro _ ⟨e₁, he₁, g₁, rfl⟩ _ ⟨e₂, he₂, g₂, rfl⟩ hsrc hact ⟨v, hv₁, hv₂⟩
  have hsrc' : e₁.src = e₂.src := by
    have h := congrArg projTimedLoc hsrc
    simpa [timedEdge] using h
  have hg_eq : g₁ = g₂ := by
    have h := congrArg offsetOfTimedLoc hsrc
    simpa [timedEdge] using h
  subst hg_eq
  change e₁.act = e₂.act at hact
  let v₀ : X → ℝ := fun x ↦ v x + ((g₁ x).1 : ℝ)
  have hv₀₁ : ∀ x, v₀ x ∈ (e₁.guard x).toSet := fun x ↦
    ((e₁.guard x).mem_shiftSub_iff (g₁ x).1 (v x)).mp (hv₁ x)
  have hv₀₂ : ∀ x, v₀ x ∈ (e₂.guard x).toSet := fun x ↦
    ((e₂.guard x).mem_shiftSub_iff (g₁ x).1 (v x)).mp (hv₂ x)
  have ⟨hdst, hrst⟩ :=
    (G.edgeDeterministic_iff.mp hdet) e₁ he₁ e₂ he₂ hsrc' hact ⟨v₀, hv₀₁, hv₀₂⟩
  have hnext_eq : nextOffsetFun G e₁ he₁ g₁ = nextOffsetFun G e₂ he₂ g₁ := by
    funext x
    cases hr₁ : e₁.rst x with
    | none =>
      have hr₂ : e₂.rst x = none := hrst ▸ hr₁
      rw [nextOffsetFun_of_rst_none hr₁, nextOffsetFun_of_rst_none hr₂]
    | some q =>
      have hr₂ : e₂.rst x = some q := hrst ▸ hr₁
      rw [nextOffsetFun_of_rst_some hr₁, nextOffsetFun_of_rst_some hr₂]
  refine ⟨by simp [timedEdge, hdst, hnext_eq], ?_⟩
  funext x
  simp [timedEdge, hrst]

end UpdatableToTimed

end Papers.arxiv_2409_05498
