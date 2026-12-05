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

public import Papers.arxiv_2409_05498.Defs

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Alternating Simulation Composition and Strategy Transfer

Formalizes Section 2.1 of Dima, Hammami, Oualhadj, and Laleau (`arXiv:2409.05498`):

- **Lemma 1 (`\label{compo}`, `main.tex:321-325`)**: Composition of alternating simulations
  (`IsAlternatingSimulation.comp`, `WitnessesSim.comp`, `Simulates.trans`) and the induced
  equivalence properties of alternating bisimilarity (`WitnessesBisim.comp`, `Bisimilar.refl`,
  `Bisimilar.symm`, `Bisimilar.trans`).
- **Lemma 2 (`\label{lemme-transfert-strategies}`, `main.tex:344-351`)**: Strategy transfer under
  alternating simulation (`strategy_transfer`) and preservation of trace-property satisfaction
  (`satisfiesProperty_of_simulates`).
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

section Composition

variable {L₁ L₂ X₁ Act₁ M₁ M₂ X₂ Act₂ N₁ N₂ X₃ Act₃ Obs : Type*}
variable {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
variable {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
variable {G₃ : InitializedSingularGame N₁ N₂ X₃ Act₃ Obs}

/-- The identity relation is an alternating simulation on any game. -/
public theorem isAlternatingSimulation_eq (G : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs) :
    IsAlternatingSimulation G G Eq where
  same_player _ _ h := h ▸ rfl
  lbl_eq _ _ h := h ▸ rfl
  p1_step _ _ h _ m p' htr := ⟨m, p', h ▸ htr, rfl⟩
  p2_step _ _ h _ m' q' htr := ⟨m', q', h ▸ htr, rfl⟩

/-- Every game simulates itself via `Eq`. -/
public theorem witnessesSim_eq (G : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs) :
    WitnessesSim G G Eq :=
  ⟨isAlternatingSimulation_eq G, rfl⟩

/-- Reflexivity of alternating simulation. -/
public theorem Simulates.refl (G : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs) :
    Simulates G G :=
  simulates_iff.mpr ⟨Eq, witnessesSim_eq G⟩

/-- Reflexivity of alternating bisimilarity. -/
public theorem Bisimilar.refl (G : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs) :
    Bisimilar G G := by
  rw [bisimilar_iff]
  refine ⟨Eq, witnessesSim_eq G, ?_⟩
  have hflip : flip (Eq : Config L₁ L₂ X₁ → Config L₁ L₂ X₁ → Prop) = Eq := by
    funext p q
    exact propext eq_comm
  rw [hflip]
  exact witnessesSim_eq G

/-- Symmetry of `WitnessesBisim`. -/
public theorem WitnessesBisim.symm {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    (h : WitnessesBisim G₁ G₂ R) :
    WitnessesBisim G₂ G₁ (flip R) :=
  ⟨h.backward, h.forward⟩

/-- Symmetry of alternating bisimilarity. -/
public theorem Bisimilar.symm (h : Bisimilar G₁ G₂) : Bisimilar G₂ G₁ := by
  rcases bisimilar_iff.mp h with ⟨R, hR⟩
  exact bisimilar_iff.mpr ⟨flip R, hR.symm⟩

/-- **Simulation Composition (relation level)** (`main.tex:321-325`):
if `α` is an alternating simulation between `T(G₁)` and `T(G₂)` and `β` is an alternating
simulation between `T(G₂)` and `T(G₃)`, then `Relation.Comp α β` is an alternating simulation
between `T(G₁)` and `T(G₃)`. -/
public theorem IsAlternatingSimulation.comp
    {α : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {β : Config M₁ M₂ X₂ → Config N₁ N₂ X₃ → Prop}
    (hα : IsAlternatingSimulation G₁ G₂ α)
    (hβ : IsAlternatingSimulation G₂ G₃ β) :
    IsAlternatingSimulation G₁ G₃ (Relation.Comp α β) where
  same_player p r hpr := by
    rcases hpr with ⟨q, hpq, hqr⟩
    exact (hα.same_player p q hpq).trans (hβ.same_player q r hqr)
  lbl_eq p r hpr := by
    rcases hpr with ⟨q, hpq, hqr⟩
    exact (hα.lbl_eq p q hpq).trans (hβ.lbl_eq q r hqr)
  p1_step p r hpr hp1 m p' htr := by
    rcases hpr with ⟨q, hpq, hqr⟩
    obtain ⟨m₂, q', htr₂, hp'q'⟩ := hα.p1_step p q hpq hp1 m p' htr
    have hq1 : InitializedSingularGame.isPlayerOne q := (hα.isPlayerOne_iff hpq).mp hp1
    obtain ⟨m₃, r', htr₃, hq'r'⟩ := hβ.p1_step q r hqr hq1 m₂ q' htr₂
    exact ⟨m₃, r', htr₃, q', hp'q', hq'r'⟩
  p2_step p r hpr hp2 m₃ r' htr₃ := by
    rcases hpr with ⟨q, hpq, hqr⟩
    have hq2 : InitializedSingularGame.isPlayerTwo q := (hα.isPlayerTwo_iff hpq).mp hp2
    obtain ⟨m₂, q', htr₂, hq'r'⟩ := hβ.p2_step q r hqr hq2 m₃ r' htr₃
    obtain ⟨m₁, p', htr₁, hp'q'⟩ := hα.p2_step p q hpq hp2 m₂ q' htr₂
    exact ⟨m₁, p', htr₁, q', hp'q', hq'r'⟩

/-- **Lemma (Simulation Composition)** (`main.tex:321-325`):
if `α` witnesses `T(G₁) ⪯_s T(G₂)` and `β` witnesses `T(G₂) ⪯_s T(G₃)`, then
`Relation.Comp α β` witnesses `T(G₁) ⪯_s T(G₃)`. -/
public theorem WitnessesSim.comp
    {α : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {β : Config M₁ M₂ X₂ → Config N₁ N₂ X₃ → Prop}
    (hα : WitnessesSim G₁ G₂ α) (hβ : WitnessesSim G₂ G₃ β) :
    WitnessesSim G₁ G₃ (Relation.Comp α β) where
  sim := hα.sim.comp hβ.sim
  init_rel := ⟨G₂.initConfig, hα.init_rel, hβ.init_rel⟩

/-- Transitivity of `Simulates` (`T(G₁) ⪯_s T(G₂)` and `T(G₂) ⪯_s T(G₃)` imply
`T(G₁) ⪯_s T(G₃)`). -/
public theorem Simulates.trans (h₁₂ : Simulates G₁ G₂) (h₂₃ : Simulates G₂ G₃) :
    Simulates G₁ G₃ := by
  rcases simulates_iff.mp h₁₂ with ⟨α, hα⟩
  rcases simulates_iff.mp h₂₃ with ⟨β, hβ⟩
  exact simulates_iff.mpr ⟨Relation.Comp α β, hα.comp hβ⟩

/-- Composition of alternating bisimulation witnesses. -/
public theorem WitnessesBisim.comp
    {α : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {β : Config M₁ M₂ X₂ → Config N₁ N₂ X₃ → Prop}
    (hα : WitnessesBisim G₁ G₂ α) (hβ : WitnessesBisim G₂ G₃ β) :
    WitnessesBisim G₁ G₃ (Relation.Comp α β) := by
  refine ⟨hα.forward.comp hβ.forward, ?_⟩
  have hflip : flip (Relation.Comp α β) = Relation.Comp (flip β) (flip α) := by
    funext r p
    exact propext ⟨fun ⟨q, hpq, hqr⟩ ↦ ⟨q, hqr, hpq⟩, fun ⟨q, hqr, hpq⟩ ↦ ⟨q, hpq, hqr⟩⟩
  rw [hflip]
  exact hβ.backward.comp hα.backward

/-- Transitivity of alternating bisimilarity. -/
public theorem Bisimilar.trans (h₁₂ : Bisimilar G₁ G₂) (h₂₃ : Bisimilar G₂ G₃) :
    Bisimilar G₁ G₃ := by
  rcases bisimilar_iff.mp h₁₂ with ⟨α, hα⟩
  rcases bisimilar_iff.mp h₂₃ with ⟨β, hβ⟩
  exact bisimilar_iff.mpr ⟨Relation.Comp α β, hα.comp hβ⟩

end Composition

section StrategyTransfer

variable {L₁ L₂ X₁ Act₁ M₁ M₂ X₂ Act₂ Obs : Type*}

/-- Non-dependent state tracked inductively along reversed finite histories of `G₂`. -/
private structure SimHistoryState
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs)
    (R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop)
    (σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁) where
  hs₁ : List (Config L₁ L₂ X₁)
  last₁ : Config L₁ L₂ X₁
  last₂ : Config M₁ M₂ X₂
  hcons₁ : G₁.IsP1ConsistentHistory σ₁ hs₁
  hlast₁ : hs₁.getLast? = some last₁
  hrel : R last₁ last₂

private lemma SimHistoryState.hne₁
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (st : SimHistoryState G₁ G₂ R σ₁) : st.hs₁ ≠ [] := by
  intro h
  have hlast := st.hlast₁
  rw [h] at hlast
  simp at hlast

private lemma SimHistoryState.getLast_eq
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (st : SimHistoryState G₁ G₂ R σ₁) : st.hs₁.getLast st.hne₁ = st.last₁ := by
  have h := st.hlast₁
  rw [List.getLast?_eq_some_getLast st.hne₁] at h
  exact Option.some.inj h

/-- Canonical Player 1 choice witness at a simulated `G₂` configuration `st.last₂ ∈ Q₁(G₂)`. -/
private noncomputable def p1SimChoice
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁)
    (st : SimHistoryState G₁ G₂ R σ₁)
    (hq1 : InitializedSingularGame.isPlayerOne st.last₂) :
    {t : Move Act₂ × Config L₁ L₂ X₁ × Config M₁ M₂ X₂ //
      G₁.lts.Tr st.last₁ (σ₁ st.hs₁) t.2.1 ∧
      G₂.lts.Tr st.last₂ t.1 t.2.2 ∧
      R t.2.1 t.2.2} := by
  classical
  have hp1 : InitializedSingularGame.isPlayerOne st.last₁ :=
    (hR.sim.isPlayerOne_iff st.hrel).mpr hq1
  have hex : ∃ t : Move Act₂ × Config L₁ L₂ X₁ × Config M₁ M₂ X₂,
      G₁.lts.Tr st.last₁ (σ₁ st.hs₁) t.2.1 ∧
      G₂.lts.Tr st.last₂ t.1 t.2.2 ∧
      R t.2.1 t.2.2 := by
    have hp1' : InitializedSingularGame.isPlayerOne (st.hs₁.getLast st.hne₁) := by
      rwa [st.getLast_eq]
    obtain ⟨p', htr₁⟩ := G₁.isAdmissibleP1Strategy_iff.mp hadm st.hs₁ st.hcons₁ st.hne₁ hp1'
    rw [st.getLast_eq] at htr₁
    obtain ⟨m', q', htr₂, hrel'⟩ := hR.sim.p1_step _ _ st.hrel hp1 _ _ htr₁
    exact ⟨(m', p', q'), htr₁, htr₂, hrel'⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Canonical Player 2 backward-simulation witness for a `G₂` step `st.last₂ → q₂'`. -/
private noncomputable def p2SimChoice
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R)
    (st : SimHistoryState G₁ G₂ R σ₁) (q₂' : Config M₁ M₂ X₂)
    (hq2 : InitializedSingularGame.isPlayerTwo st.last₂)
    (htr₂ : ∃ m', G₂.lts.Tr st.last₂ m' q₂') :
    {t : Move Act₁ × Config L₁ L₂ X₁ //
      G₁.lts.Tr st.last₁ t.1 t.2 ∧ R t.2 q₂'} := by
  classical
  have hp2 : InitializedSingularGame.isPlayerTwo st.last₁ :=
    (hR.sim.isPlayerTwo_iff st.hrel).mpr hq2
  have hex : ∃ t : Move Act₁ × Config L₁ L₂ X₁,
      G₁.lts.Tr st.last₁ t.1 t.2 ∧ R t.2 q₂' := by
    obtain ⟨m', htr⟩ := htr₂
    obtain ⟨m, p', htr₁, hrel'⟩ := hR.sim.p2_step _ _ st.hrel hp2 m' q₂' htr
    exact ⟨(m, p'), htr₁, hrel'⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Structural recursion on a reversed non-empty history `rev₂` of `G₂`, tracking the canonical
simulated `G₁`-history together with its invariants. -/
private noncomputable def simRev
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [hdet₂ : G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    List (Config M₁ M₂ X₂) → Option (SimHistoryState G₁ G₂ R σ₁)
  | [] => none
  | [q₂] => by
      classical
      exact if h : q₂ = G₂.initConfig then
        some {
          hs₁ := [G₁.initConfig]
          last₁ := G₁.initConfig
          last₂ := q₂
          hcons₁ := G₁.isP1ConsistentHistory_singleton σ₁
          hlast₁ := rfl
          hrel := by simpa [h] using hR.init_rel
        }
      else none
  | q₂' :: q₂ :: tail₂ => by
      classical
      exact match simRev hR hadm (q₂ :: tail₂) with
      | none => none
      | some st =>
        if hq1 : InitializedSingularGame.isPlayerOne st.last₂ then
          let c := p1SimChoice hR hadm st hq1
          if htr : G₂.lts.Tr st.last₂ c.1.1 q₂' then
            some {
              hs₁ := st.hs₁ ++ [c.1.2.1]
              last₁ := c.1.2.1
              last₂ := q₂'
              hcons₁ := G₁.isP1ConsistentHistory_append_singleton st.hcons₁ (hne := st.hne₁)
                (by rw [st.getLast_eq]; exact c.2.1) (fun _ ↦ rfl)
              hlast₁ := by simp
              hrel := by
                have hqeq : q₂' = c.1.2.2 := hdet₂.eq_of_tr htr c.2.2.1
                simpa [hqeq] using c.2.2.2
            }
          else none
        else
          have hq2 : InitializedSingularGame.isPlayerTwo st.last₂ := by
            rcases InitializedSingularGame.isPlayerOne_or_isPlayerTwo st.last₂ with h | h
            · exact (hq1 h).elim
            · exact h
          if hex : ∃ m', G₂.lts.Tr st.last₂ m' q₂' then
            let c := p2SimChoice hR st q₂' hq2 hex
            have hp2 : InitializedSingularGame.isPlayerTwo st.last₁ :=
              (hR.sim.isPlayerTwo_iff st.hrel).mpr hq2
            some {
              hs₁ := st.hs₁ ++ [c.1.2]
              last₁ := c.1.2
              last₂ := q₂'
              hcons₁ := G₁.isP1ConsistentHistory_append_singleton st.hcons₁ (hne := st.hne₁)
                (by rw [st.getLast_eq]; exact c.2.1) (fun hp1 ↦ by
                  rw [st.getLast_eq] at hp1
                  exact (InitializedSingularGame.not_isPlayerOne_and_isPlayerTwo _
                    ⟨hp1, hp2⟩).elim)
              hlast₁ := by simp
              hrel := c.2.2
            }
          else none

/-- Default move in `G₂`, obtained from admissibility of `σ₁` at the initial state and condition 2
of alternating simulation. -/
private noncomputable def defaultMove₂
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    Move Act₂ := by
  let st₀ : SimHistoryState G₁ G₂ R σ₁ := {
    hs₁ := [G₁.initConfig]
    last₁ := G₁.initConfig
    last₂ := G₂.initConfig
    hcons₁ := G₁.isP1ConsistentHistory_singleton σ₁
    hlast₁ := rfl
    hrel := hR.init_rel
  }
  exact (p1SimChoice hR hadm st₀ G₂.initConfig_isPlayerOne).1.1

/-- Translated Player 1 strategy `σ₁'` in `G₂` built from `σ₁` via `simRev`. -/
private noncomputable def translatedStrategy
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    InitializedSingularGame.Strategy M₁ M₂ X₂ Act₂ :=
  fun hs₂ ↦ by
    classical
    exact match simRev hR hadm hs₂.reverse with
    | none => defaultMove₂ hR hadm
    | some st =>
      if hq1 : InitializedSingularGame.isPlayerOne st.last₂ then
        (p1SimChoice hR hadm st hq1).1.1
      else
        defaultMove₂ hR hadm

private lemma simRev_last₂_eq
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁)
    {q₂ : Config M₁ M₂ X₂} {tail₂ : List (Config M₁ M₂ X₂)}
    {st : SimHistoryState G₁ G₂ R σ₁}
    (h : simRev hR hadm (q₂ :: tail₂) = some st) :
    st.last₂ = q₂ := by
  classical
  cases tail₂ with
  | nil =>
    simp only [simRev] at h
    split_ifs at h with hinit
    cases h; rfl
  | cons q₂' tail₂' =>
    simp only [simRev] at h
    cases hprev : simRev hR hadm (q₂' :: tail₂') with
    | none => simp [hprev] at h
    | some st₀ =>
      simp only [hprev] at h
      split_ifs at h
      · cases h; rfl
      · cases h; rfl

private lemma simRev_singleton_init
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    ∃ st, simRev hR hadm [G₂.initConfig] = some st ∧
      st.hs₁ = [G₁.initConfig] ∧ st.last₁ = G₁.initConfig ∧ st.last₂ = G₂.initConfig := by
  classical
  simp only [simRev, ↓reduceDIte]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private lemma simRev_step
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁)
    {q₂ q₂' : Config M₁ M₂ X₂} {tail₂ : List (Config M₁ M₂ X₂)}
    {st : SimHistoryState G₁ G₂ R σ₁}
    (hprev : simRev hR hadm (q₂ :: tail₂) = some st)
    {m₂ : Move Act₂} (htr₂ : G₂.lts.Tr q₂ m₂ q₂')
    (hp1 : InitializedSingularGame.isPlayerOne q₂ →
      m₂ = translatedStrategy hR hadm (q₂ :: tail₂).reverse) :
    ∃ (st' : SimHistoryState G₁ G₂ R σ₁) (m₁ : Move Act₁),
      simRev hR hadm (q₂' :: q₂ :: tail₂) = some st' ∧
      st'.hs₁ = st.hs₁ ++ [st'.last₁] ∧
      G₁.lts.Tr st.last₁ m₁ st'.last₁ ∧
      (InitializedSingularGame.isPlayerOne st.last₁ → m₁ = σ₁ st.hs₁) := by
  classical
  have hlast₂ : st.last₂ = q₂ := simRev_last₂_eq hR hadm hprev
  have hprev' : simRev hR hadm (st.last₂ :: tail₂) = some st := hlast₂.symm ▸ hprev
  rw [← hlast₂] at htr₂ hp1
  by_cases hq1 : InitializedSingularGame.isPlayerOne st.last₂
  · have hm₂ : m₂ = (p1SimChoice hR hadm st hq1).1.1 := by
      have h1 := hp1 hq1
      simp only [translatedStrategy, List.reverse_reverse, hprev', hq1, ↓reduceDIte] at h1
      exact h1
    rw [hm₂] at htr₂
    simp only [simRev, hprev, hq1, ↓reduceDIte, htr₂]
    let c := p1SimChoice hR hadm st hq1
    exact ⟨_, σ₁ st.hs₁, rfl, rfl, c.2.1, fun _ ↦ rfl⟩
  · have hq2 : InitializedSingularGame.isPlayerTwo st.last₂ := by
      rcases InitializedSingularGame.isPlayerOne_or_isPlayerTwo st.last₂ with h | h
      · exact (hq1 h).elim
      · exact h
    have hex : ∃ m', G₂.lts.Tr st.last₂ m' q₂' := ⟨m₂, htr₂⟩
    simp only [simRev, hprev, hq1, ↓reduceDIte, hex]
    let c := p2SimChoice hR st q₂' hq2 hex
    have hp2 : InitializedSingularGame.isPlayerTwo st.last₁ :=
      (hR.sim.isPlayerTwo_iff st.hrel).mpr hq2
    exact ⟨_, c.1.1, rfl, rfl, c.2.1, fun hp1' ↦
      (InitializedSingularGame.not_isPlayerOne_and_isPlayerTwo _ ⟨hp1', hp2⟩).elim⟩

private lemma simRev_isSome_of_consistent
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁)
    {hs₂ : List (Config M₁ M₂ X₂)}
    (hcons₂ : G₂.IsP1ConsistentHistory (translatedStrategy hR hadm) hs₂) :
    ∃ st, simRev hR hadm hs₂.reverse = some st := by
  rcases G₂.isP1ConsistentHistory_iff.mp hcons₂ with ⟨ms₂, q₂, hexec, hσ⟩
  suffices ∀ n (hn : n < hs₂.length),
      ∃ st, simRev hR hadm (hs₂.take (n + 1)).reverse = some st by
    have hpos := hexec.length_ss_pos
    have h := this (hs₂.length - 1) (by omega)
    rw [show hs₂.length - 1 + 1 = hs₂.length by omega, List.take_length] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro hn
    have h0 : hs₂.take 1 = [G₂.initConfig] := by
      cases hs₂ with
      | nil => simp at hn
      | cons a tl =>
        have ha : a = G₂.initConfig := hexec.start
        simp [ha]
    rw [h0]
    obtain ⟨st, hst, _⟩ := simRev_singleton_init hR hadm
    exact ⟨st, hst⟩
  | succ k ih =>
    intro hn
    have hk : k < hs₂.length := by omega
    obtain ⟨st, hst⟩ := ih hk
    have hlen : hs₂.length = ms₂.length + 1 := hexec.length
    have hk_ms : k < ms₂.length := by omega
    have htake_succ : hs₂.take (k + 2) = hs₂.take (k + 1) ++ [hs₂[k + 1]] :=
      List.take_succ_eq_append_getElem hn
    have htake_k : hs₂.take (k + 1) = hs₂.take k ++ [hs₂[k]] :=
      List.take_succ_eq_append_getElem hk
    have hrev_k : (hs₂.take (k + 1)).reverse = hs₂[k] :: (hs₂.take k).reverse := by
      rw [htake_k, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hrev_succ : (hs₂.take (k + 2)).reverse =
        hs₂[k + 1] :: hs₂[k] :: (hs₂.take k).reverse := by
      rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, hrev_k]
    rw [hrev_k] at hst
    have htr : G₂.lts.Tr hs₂[k] ms₂[k] hs₂[k + 1] := hexec.trans k hk_ms
    have hp1 : InitializedSingularGame.isPlayerOne hs₂[k] →
        ms₂[k] = translatedStrategy hR hadm (hs₂[k] :: (hs₂.take k).reverse).reverse := by
      intro h
      rw [← hrev_k, List.reverse_reverse]
      exact hσ k hk_ms h
    obtain ⟨st', _, hst', _, _, _⟩ := simRev_step hR hadm hst htr hp1
    rw [hrev_succ]
    exact ⟨st', hst'⟩

private lemma translatedStrategy_admissible
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    [G₂.lts.Deterministic]
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hR : WitnessesSim G₁ G₂ R) (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    G₂.IsAdmissibleP1Strategy (translatedStrategy hR hadm) := by
  classical
  rw [G₂.isAdmissibleP1Strategy_iff]
  intro hs₂ hcons₂ hne hlastP1
  obtain ⟨st, hst⟩ := simRev_isSome_of_consistent hR hadm hcons₂
  cases hrev : hs₂.reverse with
  | nil =>
    exact (hne (List.reverse_eq_nil_iff.mp hrev)).elim
  | cons q₂ tail₂ =>
    have hq₂ : q₂ = hs₂.getLast hne := by
      have h1 : hs₂.reverse.head (by simp [hrev]) = q₂ := by simp [hrev]
      rw [List.head_reverse] at h1
      exact h1.symm
    have hst' : simRev hR hadm (q₂ :: tail₂) = some st := hrev ▸ hst
    have hlast₂ : st.last₂ = hs₂.getLast hne :=
      (simRev_last₂_eq hR hadm hst').trans hq₂
    have hq1 : InitializedSingularGame.isPlayerOne st.last₂ := hlast₂ ▸ hlastP1
    have hmove : translatedStrategy hR hadm hs₂ = (p1SimChoice hR hadm st hq1).1.1 := by
      simp only [translatedStrategy, hst, hq1, ↓reduceDIte]
    rw [hmove, ← hlast₂]
    exact ⟨(p1SimChoice hR hadm st hq1).1.2.2, (p1SimChoice hR hadm st hq1).2.2.1⟩

/-- **Lemma (Strategy Transfer)** (`main.tex:344-351`):
if `T(G₁) ⪯_s T(G₂)` and `T(G₂)` is deterministic, then for every admissible Player 1 strategy
`σ₁` in `T(G₁)` there exists an admissible Player 1 strategy `σ₁'` in `T(G₂)` whose outcome traces
are included in those of `σ₁`:
`{ tr(ρ') | ρ' ∈ Out(σ₁') } ⊆ { tr(ρ) | ρ ∈ Out(σ₁) }`. -/
public theorem strategy_transfer
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    (hdet₂ : G₂.lts.Deterministic)
    (hsim : Simulates G₁ G₂)
    (σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁)
    (hadm : G₁.IsAdmissibleP1Strategy σ₁) :
    ∃ σ₁' : InitializedSingularGame.Strategy M₁ M₂ X₂ Act₂,
      G₂.IsAdmissibleP1Strategy σ₁' ∧
      G₂.OutcomeTraces σ₁' ⊆ G₁.OutcomeTraces σ₁ := by
  classical
  have : G₂.lts.Deterministic := hdet₂
  rcases simulates_iff.mp hsim with ⟨R, hR⟩
  refine ⟨translatedStrategy hR hadm, translatedStrategy_admissible hR hadm, ?_⟩
  intro t ht
  rcases G₂.mem_outcomeTraces_iff.mp ht with ⟨ρ₂, hρ₂, rfl⟩
  rcases G₂.mem_outcomeRuns_iff.mp hρ₂ with ⟨σ₂₂, hout₂⟩
  have hout₂' := G₂.isOutcomeOfPair_iff.mp hout₂
  -- Every finite prefix of `ρ₂` is tracked by `simRev`.
  have hprefix : ∀ i : ℕ, ∃ st,
      simRev hR hadm (ρ₂.configs.take (i + 1)).reverse = some st := by
    intro i
    induction i with
    | zero =>
      have h0 : ρ₂.configs.take 1 = [G₂.initConfig] := by
        rw [ωSequence.take_one, ρ₂.init_eq]
      rw [h0]
      obtain ⟨st, hst, _⟩ := simRev_singleton_init hR hadm
      exact ⟨st, hst⟩
    | succ k ih =>
      obtain ⟨st, hst⟩ := ih
      have htake_succ : ρ₂.configs.take (k + 2) =
          ρ₂.configs.take (k + 1) ++ [ρ₂.configs (k + 1)] :=
        ωSequence.take_succ' (k + 1)
      have htake_k : ρ₂.configs.take (k + 1) =
          ρ₂.configs.take k ++ [ρ₂.configs k] :=
        ωSequence.take_succ' k
      have hrev_k : (ρ₂.configs.take (k + 1)).reverse =
          ρ₂.configs k :: (ρ₂.configs.take k).reverse := by
        rw [htake_k, List.reverse_append, List.reverse_singleton, List.singleton_append]
      have hrev_succ : (ρ₂.configs.take (k + 2)).reverse =
          ρ₂.configs (k + 1) :: ρ₂.configs k :: (ρ₂.configs.take k).reverse := by
        rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, hrev_k]
      rw [hrev_k] at hst
      have hp1 : InitializedSingularGame.isPlayerOne (ρ₂.configs k) →
          ρ₂.moves k = translatedStrategy hR hadm
            (ρ₂.configs k :: (ρ₂.configs.take k).reverse).reverse := by
        intro h
        rw [← hrev_k, List.reverse_reverse]
        exact (hout₂' k).1 h
      obtain ⟨st', _, hst', _, _, _⟩ := simRev_step hR hadm hst (ρ₂.exec k) hp1
      rw [hrev_succ]
      exact ⟨st', hst'⟩
  let st : ℕ → SimHistoryState G₁ G₂ R σ₁ := fun i ↦ Classical.choose (hprefix i)
  have hst_eq : ∀ i : ℕ,
      simRev hR hadm (ρ₂.configs.take (i + 1)).reverse = some (st i) :=
    fun i ↦ Classical.choose_spec (hprefix i)
  have hst_last₂ : ∀ i : ℕ, (st i).last₂ = ρ₂.configs i := by
    intro i
    have htake : ρ₂.configs.take (i + 1) = ρ₂.configs.take i ++ [ρ₂.configs i] :=
      ωSequence.take_succ' i
    have hrev : (ρ₂.configs.take (i + 1)).reverse =
        ρ₂.configs i :: (ρ₂.configs.take i).reverse := by
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have h := hst_eq i
    rw [hrev] at h
    exact simRev_last₂_eq hR hadm h
  have hstep_all : ∀ i : ℕ,
      ∃ m₁ : Move Act₁,
        (st (i + 1)).hs₁ = (st i).hs₁ ++ [(st (i + 1)).last₁] ∧
        G₁.lts.Tr (st i).last₁ m₁ (st (i + 1)).last₁ ∧
        (InitializedSingularGame.isPlayerOne (st i).last₁ → m₁ = σ₁ (st i).hs₁) := by
    intro i
    have htake_succ : ρ₂.configs.take (i + 2) =
        ρ₂.configs.take (i + 1) ++ [ρ₂.configs (i + 1)] :=
      ωSequence.take_succ' (i + 1)
    have htake_i : ρ₂.configs.take (i + 1) =
        ρ₂.configs.take i ++ [ρ₂.configs i] :=
      ωSequence.take_succ' i
    have hrev_i : (ρ₂.configs.take (i + 1)).reverse =
        ρ₂.configs i :: (ρ₂.configs.take i).reverse := by
      rw [htake_i, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hrev_succ : (ρ₂.configs.take (i + 2)).reverse =
        ρ₂.configs (i + 1) :: ρ₂.configs i :: (ρ₂.configs.take i).reverse := by
      rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, hrev_i]
    have hprev := hst_eq i
    rw [hrev_i] at hprev
    have hp1 : InitializedSingularGame.isPlayerOne (ρ₂.configs i) →
        ρ₂.moves i = translatedStrategy hR hadm
          (ρ₂.configs i :: (ρ₂.configs.take i).reverse).reverse := by
      intro h
      rw [← hrev_i, List.reverse_reverse]
      exact (hout₂' i).1 h
    obtain ⟨st', m₁, hst', hhs', htr₁, hσ₁⟩ := simRev_step hR hadm hprev (ρ₂.exec i) hp1
    have hnext := hst_eq (i + 1)
    rw [hrev_succ] at hnext
    have hst'_eq : st' = st (i + 1) := Option.some.inj (hst'.symm.trans hnext)
    rw [hst'_eq] at hhs' htr₁
    exact ⟨m₁, hhs', htr₁, hσ₁⟩
  -- Build the matching infinite run `ρ₁` in `G₁`.
  let configs₁ : ωSequence (Config L₁ L₂ X₁) := ⟨fun i ↦ (st i).last₁⟩
  let moves₁ : ωSequence (Move Act₁) := ⟨fun i ↦ Classical.choose (hstep_all i)⟩
  have hst0 : (st 0).hs₁ = [G₁.initConfig] ∧ (st 0).last₁ = G₁.initConfig := by
    have h0 : (ρ₂.configs.take 1).reverse = [G₂.initConfig] := by
      rw [ωSequence.take_one, ρ₂.init_eq, List.reverse_singleton]
    obtain ⟨st₀, hst₀, hhs₀, hlast₀, _⟩ := simRev_singleton_init hR hadm
    have h := hst_eq 0
    rw [h0] at h
    have heq : st 0 = st₀ := Option.some.inj (h.symm.trans hst₀)
    exact ⟨heq ▸ hhs₀, heq ▸ hlast₀⟩
  have hinit₁ : configs₁ 0 = G₁.initConfig := hst0.2
  have hexec₁ : G₁.lts.OmegaExecution configs₁ moves₁ := fun i ↦
    (Classical.choose_spec (hstep_all i)).2.1
  have htake_eq : ∀ i : ℕ, configs₁.take (i + 1) = (st i).hs₁ := by
    intro i
    induction i with
    | zero =>
      rw [hst0.1, ωSequence.take_one, hinit₁]
    | succ k ih =>
      have hhs' := (Classical.choose_spec (hstep_all k)).1
      rw [ωSequence.take_succ', ih, hhs']
      rfl
  let ρ₁ : G₁.InfiniteRun := ⟨configs₁, moves₁, hinit₁, hexec₁⟩
  let σ₂₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁ :=
    fun hs₁ ↦ moves₁ (hs₁.length - 1)
  refine G₁.mem_outcomeTraces_iff.mpr
    ⟨ρ₁, G₁.mem_outcomeRuns_iff.mpr ⟨σ₂₁, G₁.isOutcomeOfPair_iff.mpr ?_⟩, ?_⟩
  · intro i
    constructor
    · intro hp1
      rw [htake_eq i]
      exact (Classical.choose_spec (hstep_all i)).2.2 hp1
    · intro _
      simp only [σ₂₁, ρ₁, ωSequence.length_take, Nat.add_sub_cancel]
  · ext i
    rw [InitializedSingularGame.InfiniteRun.trace_apply,
      InitializedSingularGame.InfiniteRun.trace_apply]
    have hrel_i : R (st i).last₁ (ρ₂.configs i) := hst_last₂ i ▸ (st i).hrel
    exact hR.sim.lbl_eq _ _ hrel_i

/-- Direct consequence of Lemma `\ref{lemme-transfert-strategies}` for controller synthesis
(`main.tex:284`, `main.tex:352-356`): if `T(G₁) ⪯_s T(G₂)` and `T(G₂)` is deterministic, then
any admissible Player 1 strategy in `T(G₁)` satisfying a trace property `P` can be translated to
an admissible Player 1 strategy in `T(G₂)` satisfying the same property `P`. -/
public theorem satisfiesProperty_of_simulates
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    (hdet₂ : G₂.lts.Deterministic)
    (hsim : Simulates G₁ G₂)
    {P : Set (ωSequence Obs)}
    {σ₁ : InitializedSingularGame.Strategy L₁ L₂ X₁ Act₁}
    (hadm : G₁.IsAdmissibleP1Strategy σ₁)
    (hsat : G₁.SatisfiesProperty σ₁ P) :
    ∃ σ₁' : InitializedSingularGame.Strategy M₁ M₂ X₂ Act₂,
      G₂.IsAdmissibleP1Strategy σ₁' ∧ G₂.SatisfiesProperty σ₁' P := by
  obtain ⟨σ₁', hadm', hsub⟩ := strategy_transfer hdet₂ hsim σ₁ hadm
  exact ⟨σ₁', hadm', G₂.satisfiesProperty_iff.mpr (hsub.trans (G₁.satisfiesProperty_iff.mp hsat))⟩

end StrategyTransfer

end Papers.arxiv_2409_05498
