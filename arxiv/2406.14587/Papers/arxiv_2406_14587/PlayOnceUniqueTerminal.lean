module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Butyrin, Vladimir Gurvich, Anton
   Lutsenko, Mariya Naumova, Maxim Peskin, "A counterexample to conjecture "Catch 22"",
   arXiv:2406.14587, https://arxiv.org/abs/2406.14587. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14587.UniqueTerminalExtension

import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.arxiv_2406_14587.SinkContraction

/-!
# Play-Once Unique-Terminal Extension and General Sink-SCC Reduction (Sections 6–7)

Formalizes Section 7 (`main.tex:1102-1126`) and the general dead-end reduction for arbitrary
finite NE-free deterministic graphical (DG) games (`main.tex:1074-1126`) under standard Lean axioms:

1. **Section 7 (`sec7Game`, `sec7Pref`)**: given a DG game `G` with dead-end terminals `V_T`
   (`TermVert G`), assigns a fresh distinct player `.inr t` to each `t ∈ V_T`, adding self-loops
   `l_v` and moves `v → v*`. Each new player prefers `l_v` to `v*` and `v*` above all other
   outcomes, while original players prefer `v*` above all. Preserves `IsPlayOnce`,
   `IsStrictPlayOnce`, and NE-freeness, while yielding a unique terminal outcome `v*` and a
   `(0, 1)` rank vector with `|V_T|` ones and `|ι|` zeros.
2. **General Sink-SCC Collapsing (`collapseSinks`)**: collapses every sink SCC `S` of an arbitrary
   finite NE-free DG game `G` into a dead-end vertex `.sink S hS`, preserving `IsPlayOnce`,
   `|terminalOutcomes|`, and NE-freeness while ensuring `AllTerminalsDeadEnd`.
3. **Unrestricted `Fin n` and `Fin (n + m)` Theorems**: combines `collapseSinks`, `sec6Game`,
   `sec7Game`, and `transportPlayers` to establish the full Section 6 and Section 7 constructions
   for arbitrary finite NE-free DG games on `Fin n`.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory GraphicalGame Relation

/-! ### 1. Section 7 Construction: Play-Once Unique-Terminal Extension -/

section Section7Construction

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- Dead-end terminal vertices `V_T` of a DG game structure `G`. -/
abbrev TermVert (_G : GraphicalGame ι V) : Type uV :=
  {v : V // IsEmpty (Σ w : V, v ⟶ w)}

noncomputable instance instFintypeTermVert [Fintype V] (G : GraphicalGame ι V) :
    Fintype (TermVert G) := by
  classical exact Subtype.fintype (fun v : V ↦ IsEmpty (Σ w : V, v ⟶ w))

private theorem card_terminalOutcomes_eq_card_subtype [Finite V] (G : GraphicalGame ι V)
    [Fintype {ω : G.Outcome // ω.IsTerminal}] :
    G.terminalOutcomes.card = Fintype.card {ω : G.Outcome // ω.IsTerminal} := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  have hfilt : G.terminalOutcomes = Finset.univ.filter Outcome.IsTerminal := by
    ext ω; simp [GraphicalGame.mem_terminalOutcomes]
  rw [hfilt, Fintype.card_subtype]

/-- Bijection between `TermVert G` and terminal outcomes of `G` when `AllTerminalsDeadEnd G`. -/
noncomputable def termVertEquivTerminalOutcomes (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) :
    TermVert G ≃ {ω : G.Outcome // ω.IsTerminal} where
  toFun t := ⟨G.toOutcomeOfTerminal t.1 t.2, G.toOutcomeOfTerminal_isTerminal t.1 t.2⟩
  invFun ω := ⟨(hdead ω.1 ω.2).choose, (hdead ω.1 ω.2).choose_spec.1⟩
  left_inv t := by
    apply Subtype.ext
    have hcar := (hdead (G.toOutcomeOfTerminal t.1 t.2)
      (G.toOutcomeOfTerminal_isTerminal t.1 t.2)).choose_spec.2
    have ht : t.1 ∈ (G.toOutcomeOfTerminal t.1 t.2).1.carrier := by
      rw [G.toOutcomeOfTerminal_val]; exact Digraph.SCC.mem_carrier_self G.toDigraph t.1
    rw [hcar, Set.mem_singleton_iff] at ht; exact ht.symm
  right_inv ω := by
    apply Subtype.ext; apply Subtype.ext; rw [G.toOutcomeOfTerminal_val]
    have hcar := (hdead ω.1 ω.2).choose_spec.2
    exact Digraph.SCC.mem_carrier.mp (hcar.symm ▸ Set.mem_singleton _)

theorem card_termVert_eq_card_terminalOutcomes [Fintype V] (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) :
    Fintype.card (TermVert G) = G.terminalOutcomes.card := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  let _ : Fintype {ω : G.Outcome // ω.IsTerminal} := Subtype.fintype _
  exact (Fintype.card_congr (termVertEquivTerminalOutcomes G hdead)).trans
    (card_terminalOutcomes_eq_card_subtype G).symm

/-- Section 7 (`main.tex:1114-1126`) unique-terminal extension of `G`: every dead-end vertex
`t ∈ TermVert G` receives its own distinct new player `.inr t` while preserving all original
player assignments on non-terminal positions. -/
@[expose] noncomputable def sec7Game (G : GraphicalGame ι V) :
    GraphicalGame (ι ⊕ TermVert G) (TermExtVertex G) where
  playerOf
    | ⟨.star, hne⟩ => False.elim ((isEmpty_outgoing_star G).elim hne.some)
    | ⟨.orig v, _⟩ => by
      classical exact
        if hv : Nonempty (Σ w : V, v ⟶ w) then Sum.inl (G.playerOf ⟨v, hv⟩)
        else Sum.inr ⟨v, not_nonempty_iff.mp hv⟩
  init := .orig G.init

@[simp]
theorem sec7Game_init (G : GraphicalGame ι V) : (sec7Game G).init = .orig G.init := rfl

private theorem sec7Game_playerOf_orig_nonempty (G : GraphicalGame ι V) (v : V)
    (hv : Nonempty (Σ w : V, v ⟶ w))
    (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)) :
    (sec7Game G).playerOf ⟨.orig v, hv'⟩ = Sum.inl (G.playerOf ⟨v, hv⟩) := by
  classical exact dite_eq_left_of_eq_true (eq_true hv)

private theorem sec7Game_playerOf_orig_isEmpty (G : GraphicalGame ι V) (v : V)
    (hv : IsEmpty (Σ w : V, v ⟶ w))
    (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)) :
    (sec7Game G).playerOf ⟨.orig v, hv'⟩ = Sum.inr ⟨v, hv⟩ := by
  classical exact dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr hv))

/-- `sec7Game G` preserves `IsPlayOnce`. -/
theorem sec7Game_isPlayOnce (G : GraphicalGame ι V) (hpo : G.IsPlayOnce) :
    (sec7Game G).IsPlayOnce := by
  rw [GraphicalGame.isPlayOnce_def] at hpo ⊢
  intro p
  cases p with
  | inl i =>
    refine ⟨fun a b ↦ ?_⟩
    rcases a with ⟨⟨za, hza⟩, hpa⟩
    rcases b with ⟨⟨zb, hzb⟩, hpb⟩
    cases za with
    | star => exact False.elim ((isEmpty_outgoing_star G).elim hza.some)
    | orig va =>
      cases zb with
      | star => exact False.elim ((isEmpty_outgoing_star G).elim hzb.some)
      | orig vb =>
        have hva : Nonempty (Σ w : V, va ⟶ w) := by
          by_contra h
          rw [sec7Game_playerOf_orig_isEmpty G va (not_nonempty_iff.mp h) hza] at hpa
          cases hpa
        have hvb : Nonempty (Σ w : V, vb ⟶ w) := by
          by_contra h
          rw [sec7Game_playerOf_orig_isEmpty G vb (not_nonempty_iff.mp h) hzb] at hpb
          cases hpb
        rw [sec7Game_playerOf_orig_nonempty G va hva hza] at hpa
        rw [sec7Game_playerOf_orig_nonempty G vb hvb hzb] at hpb
        have ha' : G.playerOf ⟨va, hva⟩ = i := Sum.inl.inj hpa
        have hb' : G.playerOf ⟨vb, hvb⟩ = i := Sum.inl.inj hpb
        have hsub := (hpo i).elim ⟨⟨va, hva⟩, ha'⟩ ⟨⟨vb, hvb⟩, hb'⟩
        have hvab : va = vb := congrArg (fun q ↦ q.1.1) hsub
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg TermExtVertex.orig hvab
  | inr t =>
    refine ⟨fun a b ↦ ?_⟩
    rcases a with ⟨⟨za, hza⟩, hpa⟩
    rcases b with ⟨⟨zb, hzb⟩, hpb⟩
    cases za with
    | star => exact False.elim ((isEmpty_outgoing_star G).elim hza.some)
    | orig va =>
      cases zb with
      | star => exact False.elim ((isEmpty_outgoing_star G).elim hzb.some)
      | orig vb =>
        have hva : IsEmpty (Σ w : V, va ⟶ w) := by
          by_contra h
          rw [not_isEmpty_iff] at h
          rw [sec7Game_playerOf_orig_nonempty G va h hza] at hpa
          cases hpa
        have hvb : IsEmpty (Σ w : V, vb ⟶ w) := by
          by_contra h
          rw [not_isEmpty_iff] at h
          rw [sec7Game_playerOf_orig_nonempty G vb h hzb] at hpb
          cases hpb
        rw [sec7Game_playerOf_orig_isEmpty G va hva hza] at hpa
        rw [sec7Game_playerOf_orig_isEmpty G vb hvb hzb] at hpb
        have ha' : va = t.1 := congrArg Subtype.val (Sum.inr.inj hpa)
        have hb' : vb = t.1 := congrArg Subtype.val (Sum.inr.inj hpb)
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg TermExtVertex.orig (ha'.trans hb'.symm)

/-- `sec7Game G` preserves `IsStrictPlayOnce`. -/
theorem sec7Game_isStrictPlayOnce (G : GraphicalGame ι V) (hspo : G.IsStrictPlayOnce) :
    (sec7Game G).IsStrictPlayOnce := by
  rw [GraphicalGame.isStrictPlayOnce_iff] at hspo ⊢
  intro p
  cases p with
  | inl i =>
    rcases hspo i with ⟨v, hv, huniq⟩
    rw [GraphicalGame.owner_eq_some_iff] at hv
    rcases hv with ⟨hvne, hpv⟩
    refine ⟨.orig v, ?_, ?_⟩
    · change (sec7Game G).owner (.orig v) = some (Sum.inl i)
      rw [GraphicalGame.owner_of_nonempty _ (nonempty_outgoing_orig G v),
        sec7Game_playerOf_orig_nonempty G v hvne _, hpv]
    · intro z hz
      rw [GraphicalGame.owner_eq_some_iff] at hz
      rcases hz with ⟨hzne, hpz⟩
      cases z with
      | star => exact False.elim ((isEmpty_outgoing_star G).elim hzne.some)
      | orig w =>
        have hwne : Nonempty (Σ u : V, w ⟶ u) := by
          by_contra h
          rw [sec7Game_playerOf_orig_isEmpty G w (not_nonempty_iff.mp h) hzne] at hpz
          cases hpz
        rw [sec7Game_playerOf_orig_nonempty G w hwne hzne] at hpz
        have hwo : G.owner w = some i := by
          rw [GraphicalGame.owner_of_nonempty _ hwne, Sum.inl.inj hpz]
        exact congrArg TermExtVertex.orig (huniq w hwo)
  | inr t =>
    refine ⟨.orig t.1, ?_, ?_⟩
    · change (sec7Game G).owner (.orig t.1) = some (Sum.inr t)
      rw [GraphicalGame.owner_of_nonempty _ (nonempty_outgoing_orig G t.1),
        sec7Game_playerOf_orig_isEmpty G t.1 t.2 _]
    · intro z hz
      rw [GraphicalGame.owner_eq_some_iff] at hz
      rcases hz with ⟨hzne, hpz⟩
      cases z with
      | star => exact False.elim ((isEmpty_outgoing_star G).elim hzne.some)
      | orig w =>
        have hwEmpty : IsEmpty (Σ u : V, w ⟶ u) := by
          by_contra h
          rw [not_isEmpty_iff] at h
          rw [sec7Game_playerOf_orig_nonempty G w h hzne] at hpz
          cases hpz
        rw [sec7Game_playerOf_orig_isEmpty G w hwEmpty hzne] at hpz
        exact congrArg TermExtVertex.orig (congrArg Subtype.val (Sum.inr.inj hpz))

@[instance_reducible]
private noncomputable def defaultOutcomeLinearOrder [Finite V] (G : GraphicalGame ι V) :
    LinearOrder G.Outcome := by
  classical
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  exact LinearOrder.lift' (Fintype.equivFin G.Outcome) (Fintype.equivFin G.Outcome).injective

/-- Preference profile of Section 7 (`main.tex:1120-1123`):
- Each original player `.inl i` preserves `pref i` on original outcomes and places `v*` on top.
- Each new terminal player `.inr t` ranks their own loop outcome `l_t` strictly above `v*`, and `v*`
  strictly above all other outcomes. -/
@[instance_reducible]
noncomputable def sec7Pref [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) :
    (ι ⊕ TermVert G) → LinearOrder (sec7Game G).Outcome
  | .inl i =>
    let _ : Nonempty G.Outcome := ⟨G.exists_terminalOutcome.choose⟩
    transferLinearOrder (termExtOutcomeEquiv (sec7Game G)).symm (withTopSumOrder (pref i))
  | .inr t =>
    let _ : DecidableEq G.Outcome := Classical.decEq G.Outcome
    let base := defaultOutcomeLinearOrder G
    transferLinearOrder (termExtOutcomeEquiv (sec7Game G)).symm
      (promoteTopWithSecondStarOrder base (G.toOutcomeOfTerminal t.1 t.2))

theorem sec7Pref_inl_orig_lt_orig [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (i : ι) (ω₁ ω₂ : G.Outcome) :
    (sec7Pref G pref (.inl i)).lt (origOutcome (sec7Game G) ω₁)
        (origOutcome (sec7Game G) ω₂) ↔
      (pref i).lt ω₁ ω₂ := by
  let _ : Nonempty G.Outcome := ⟨ω₁⟩
  unfold sec7Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec7Game G)).symm (origOutcome (sec7Game G) ω₁) =
      Sum.inl ω₁ := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inl ω₁)
  have h2 : (termExtOutcomeEquiv (sec7Game G)).symm (origOutcome (sec7Game G) ω₂) =
      Sum.inl ω₂ := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inl ω₂)
  rw [h1, h2]
  exact withTopSumOrder_inl_lt_iff (pref i) ω₁ ω₂

theorem sec7Pref_inl_orig_lt_star [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (i : ι) (ω : G.Outcome) :
    (sec7Pref G pref (.inl i)).lt (origOutcome (sec7Game G) ω)
      (starOutcome (sec7Game G)) := by
  let _ : Nonempty G.Outcome := ⟨ω⟩
  unfold sec7Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec7Game G)).symm (origOutcome (sec7Game G) ω) =
      Sum.inl ω := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inl ω)
  have h2 : (termExtOutcomeEquiv (sec7Game G)).symm (starOutcome (sec7Game G)) =
      Sum.inr () := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inr ())
  rw [h1, h2]
  exact withTopSumOrder_lt_inr (pref i) ω

theorem sec7Pref_inr_star_lt_loop [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (t : TermVert G) :
    (sec7Pref G pref (.inr t)).lt (starOutcome (sec7Game G))
      (origOutcome (sec7Game G) (G.toOutcomeOfTerminal t.1 t.2)) := by
  let _ : DecidableEq G.Outcome := Classical.decEq G.Outcome
  unfold sec7Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec7Game G)).symm (starOutcome (sec7Game G)) =
      Sum.inr () := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inr ())
  have h2 : (termExtOutcomeEquiv (sec7Game G)).symm
      (origOutcome (sec7Game G) (G.toOutcomeOfTerminal t.1 t.2)) =
      Sum.inl (G.toOutcomeOfTerminal t.1 t.2) :=
    (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inl _)
  rw [h1, h2]
  exact promoteTop_inr_lt_top (defaultOutcomeLinearOrder G) (G.toOutcomeOfTerminal t.1 t.2)

theorem sec7Pref_inr_orig_lt_star_of_ne [Finite V] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome) (t : TermVert G) {ω : G.Outcome}
    (hne : ω ≠ G.toOutcomeOfTerminal t.1 t.2) :
    (sec7Pref G pref (.inr t)).lt (origOutcome (sec7Game G) ω)
      (starOutcome (sec7Game G)) := by
  let _ : DecidableEq G.Outcome := Classical.decEq G.Outcome
  unfold sec7Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec7Game G)).symm (origOutcome (sec7Game G) ω) =
      Sum.inl ω := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inl ω)
  have h2 : (termExtOutcomeEquiv (sec7Game G)).symm (starOutcome (sec7Game G)) =
      Sum.inr () := (termExtOutcomeEquiv (sec7Game G)).symm_apply_apply (.inr ())
  rw [h1, h2]
  exact promoteTop_inl_lt_inr (defaultOutcomeLinearOrder G) hne

theorem sec7Game_terminalOutcomes_card [Finite V] (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) :
    (sec7Game G).terminalOutcomes.card = 1 :=
  termExt_card_terminalOutcomes (sec7Game G) hdead

theorem sec7Game_innerOutcomes_card [Finite V] (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) :
    (sec7Game G).innerOutcomes.card = Nat.card G.Outcome :=
  termExt_card_innerOutcomes (sec7Game G) hdead

/-- In `sec7Game G`, every original player `.inl i` has rank `0`. -/
theorem sec7Game_playerRank_inl [Finite V] (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) (pref : ι → LinearOrder G.Outcome) (i : ι) :
    (sec7Game G).playerRank (sec7Pref G pref) (.inl i) = 0 := by
  classical
  rw [GraphicalGame.playerRank_eq_card_filter]
  have hfilter : ((sec7Game G).terminalOutcomes.filter fun a ↦
      ∃ c ∈ (sec7Game G).innerOutcomes, (sec7Pref G pref (.inl i)).lt a c) = ∅ := by
    rw [termExt_terminalOutcomes_eq_singleton (sec7Game G) hdead]
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl ⟨c, hc, hlt⟩
    rw [termExt_innerOutcomes_eq_image (sec7Game G) hdead] at hc
    rw [@Finset.mem_image _ _ (Classical.decEq _)] at hc
    rcases hc with ⟨ω, _, rfl⟩
    exact @lt_asymm _ (sec7Pref G pref (.inl i)).toPreorder _ _ hlt
      (sec7Pref_inl_orig_lt_star G pref i ω)
  rw [hfilter, Finset.card_empty]

/-- In `sec7Game G`, every terminal player `.inr t` has rank `1`. -/
theorem sec7Game_playerRank_inr [Finite V] (G : GraphicalGame ι V)
    (hdead : AllTerminalsDeadEnd G) (pref : ι → LinearOrder G.Outcome) (t : TermVert G) :
    (sec7Game G).playerRank (sec7Pref G pref) (.inr t) = 1 := by
  classical
  rw [GraphicalGame.playerRank_eq_card_filter]
  have hfilter : ((sec7Game G).terminalOutcomes.filter fun a ↦
      ∃ c ∈ (sec7Game G).innerOutcomes, (sec7Pref G pref (.inr t)).lt a c) =
      {starOutcome (sec7Game G)} := by
    rw [termExt_terminalOutcomes_eq_singleton (sec7Game G) hdead]
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, origOutcome (sec7Game G) (G.toOutcomeOfTerminal t.1 t.2), ?_,
        sec7Pref_inr_star_lt_loop G pref t⟩
      rw [GraphicalGame.mem_innerOutcomes]
      exact origOutcome_isInner (sec7Game G) hdead _
  rw [hfilter, Finset.card_singleton]

/-- **Section 7 Main Theorem**: if `(G.normalForm, pref)` is NE-free, then
`(sec7Game G, sec7Pref G pref)` is NE-free. -/
theorem sec7Game_ne_free [Fintype V] [DecidableEq V] [DecidableEq ι] (G : GraphicalGame ι V)
    (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (sec7Game G).StrategyProfile,
      ¬ IsNashEquilibriumPref (sec7Game G).normalForm (sec7Pref G pref) x' := by
  intro x' hx'
  rw [isNashEquilibriumPref_iff] at hx'
  by_cases hstar : (sec7Game G).normalForm x' = starOutcome (sec7Game G)
  · obtain ⟨v, hv, hnf⟩ :=
      exists_terminal_loop_of_normalForm_eq_star (sec7Game G) (sec7Game_init G) x' hstar
    dsimp only at hnf
    have hv' := nonempty_outgoing_orig G v
    have hp : (sec7Game G).playerOf ⟨.orig v, hv'⟩ = Sum.inr ⟨v, hv⟩ :=
      sec7Game_playerOf_orig_isEmpty G v hv hv'
    set t : TermVert G := ⟨v, hv⟩
    set y' := loopAtTermStrategy (sec7Game G) x' v hv (.inr t)
    have hnf' : (sec7Game G).normalForm (Function.update x' (.inr t) y') =
        origOutcome (sec7Game G) (G.toOutcomeOfTerminal v hv) := by
      have hupd : ∀ (p : ι ⊕ TermVert G) (_ : p = .inr t),
          Function.update x' p (loopAtTermStrategy (sec7Game G) x' v hv p) =
            Function.update x' (.inr t) y' := by
        rintro p rfl; rfl
      rw [← hupd _ hp]
      exact hnf
    have hle := hx' (.inr t) y'
    rw [hstar, hnf'] at hle
    exact (@not_le_of_gt _ (sec7Pref G pref (.inr t)).toPreorder _ _
      (sec7Pref_inr_star_lt_loop G pref t)) hle
  · have hx_eq :=
      normalForm_eq_orig_of_ne_star (sec7Game G) (sec7Game_init G) Embedding.inl
        (sec7Game_playerOf_orig_nonempty G) x' hstar
    set x := restrictExtStrategy (sec7Game G) Embedding.inl
      (sec7Game_playerOf_orig_nonempty G) x'
    have hnx := hne x
    rw [isNashEquilibriumPref_iff] at hnx
    push Not at hnx
    rcases hnx with ⟨i, y, hlt⟩
    set y' := liftExtStrategy (sec7Game G) Embedding.inl
      (sec7Game_playerOf_orig_nonempty G) i y
    have hle := hx' (.inl i) y'
    rw [hx_eq] at hle
    rcases normalForm_update_lift_eq_or_star (sec7Game G) (sec7Game_init G)
        Embedding.inl (sec7Game_playerOf_orig_nonempty G) x' i y with hst | horig
    · change (sec7Pref G pref (.inl i)).le
        ((sec7Game G).normalForm (Function.update x' (Embedding.inl i) y')) _ at hle
      rw [hst] at hle
      exact (@not_le_of_gt _ (sec7Pref G pref (.inl i)).toPreorder _ _
        (sec7Pref_inl_orig_lt_star G pref i (G.normalForm x))) hle
    · change (sec7Pref G pref (.inl i)).le
        ((sec7Game G).normalForm (Function.update x' (Embedding.inl i) y')) _ at hle
      rw [horig] at hle
      have hlt' := (sec7Pref_inl_orig_lt_orig G pref i (G.normalForm x)
        (G.normalForm (Function.update x i y))).mpr hlt
      exact (@not_le_of_gt _ (sec7Pref G pref (.inl i)).toPreorder _ _ hlt') hle

/-- Real-payoff form of `sec7Game_ne_free`. -/
theorem sec7Game_payoff_ne_free [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (sec7Game G).StrategyProfile,
      ¬ IsNashEquilibrium (fun i z ↦
        let _ : Fintype (sec7Game G).Outcome := Fintype.ofFinite _
        prefUtility (sec7Pref G pref) i ((sec7Game G).normalForm z)) x' := by
  let _ : Fintype (sec7Game G).Outcome := Fintype.ofFinite _
  intro x' hx'
  exact sec7Game_ne_free G pref hne x'
    (isNashEquilibriumPref_iff_isNashEquilibrium.mpr hx')

end Section7Construction

/-! ### 2. Collapsing All Sink SCCs to Dead-End Terminals -/

section CollapseSinks

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- Vertex type obtained by collapsing every sink SCC `S` of `G.toDigraph` into a single dead-end
vertex `.sink S hS`, while retaining every vertex outside all sink SCCs as `.outside v hv`. -/
inductive CollapseVertex (G : GraphicalGame ι V) : Type uV
  | outside (v : V) (hv : ¬ (G.toDigraph.toSCC v).IsSink) : CollapseVertex G
  | sink (S : G.toDigraph.SCC) (hS : S.IsSink) : CollapseVertex G

/-- Explicit equivalence separating non-sink vertices and sink SCCs. -/
def collapseEquivSum (G : GraphicalGame ι V) :
    CollapseVertex G ≃
      {v : V // ¬ (G.toDigraph.toSCC v).IsSink} ⊕ {S : G.toDigraph.SCC // S.IsSink} where
  toFun | .outside v hv => Sum.inl ⟨v, hv⟩ | .sink S hS => Sum.inr ⟨S, hS⟩
  invFun | Sum.inl v => .outside v.1 v.2 | Sum.inr S => .sink S.1 S.2
  left_inv | .outside _ _ => rfl | .sink _ _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

noncomputable instance instFintypeCollapseVertex [Fintype V] (G : GraphicalGame ι V) :
    Fintype (CollapseVertex G) := by
  classical
  have _ : Finite G.toDigraph.SCC := Finite.of_surjective _ G.toDigraph.toSCC_surjective
  let _ : Fintype G.toDigraph.SCC := Fintype.ofFinite G.toDigraph.SCC
  exact Fintype.ofEquiv _ (collapseEquivSum G).symm

instance instFiniteCollapseVertex [Finite V] (G : GraphicalGame ι V) :
    Finite (CollapseVertex G) := by
  have _ : Finite G.toDigraph.SCC := Finite.of_surjective _ G.toDigraph.toSCC_surjective
  exact Finite.of_equiv _ (collapseEquivSum G).symm

/-- Directed edges in `CollapseVertex G`: edges outside sink SCCs are kept verbatim, edges entering
any sink SCC `G.toDigraph.toSCC w` are redirected to `.sink (G.toDigraph.toSCC w) hw`, and `.sink`
vertices have no outgoing edges. -/
inductive CollapseEdge (G : GraphicalGame ι V) :
    CollapseVertex G → CollapseVertex G → Type (max uV uE)
  | between {u v : V} (hu : ¬ (G.toDigraph.toSCC u).IsSink)
      (hv : ¬ (G.toDigraph.toSCC v).IsSink) (e : u ⟶ v) :
      CollapseEdge G (.outside u hu) (.outside v hv)
  | toSink {u : V} (hu : ¬ (G.toDigraph.toSCC u).IsSink) {w : V}
      (hw : (G.toDigraph.toSCC w).IsSink) (e : u ⟶ w) :
      CollapseEdge G (.outside u hu) (.sink (G.toDigraph.toSCC w) hw)

instance instQuiverCollapseVertex (G : GraphicalGame ι V) : Quiver (CollapseVertex G) where
  Hom := CollapseEdge G

theorem isEmpty_outgoing_collapseSink (G : GraphicalGame ι V) (S : G.toDigraph.SCC)
    (hS : S.IsSink) :
    IsEmpty (Σ w : CollapseVertex G, (CollapseVertex.sink S hS : CollapseVertex G) ⟶ w) :=
  ⟨fun ⟨_, e⟩ ↦ nomatch e⟩

private def collapseOutEdgeHom {G : GraphicalGame ι V} :
    {a b : CollapseVertex G} → CollapseEdge G a b →
      (match a with | .outside u _ => Σ w : V, u ⟶ w | .sink _ _ => PUnit.{max uV uE + 1})
  | _, _, .between _ _ e => ⟨_, e⟩
  | _, _, .toSink _ _ e => ⟨_, e⟩

/-- Map an outgoing edge from `.outside u hu` in `CollapseVertex G` back to an edge from `u`. -/
def collapseOutEdge {G : GraphicalGame ι V} {u : V} {hu : ¬ (G.toDigraph.toSCC u).IsSink}
    (p : Σ w' : CollapseVertex G, CollapseVertex.outside u hu ⟶ w') : Σ w : V, u ⟶ w :=
  collapseOutEdgeHom p.2

theorem collapseOutEdge_nonempty {G : GraphicalGame ι V} {u : V}
    {hu : ¬ (G.toDigraph.toSCC u).IsSink}
    (hne : Nonempty (Σ w' : CollapseVertex G, CollapseVertex.outside u hu ⟶ w')) :
    Nonempty (Σ w : V, u ⟶ w) :=
  ⟨collapseOutEdge hne.some⟩

/-- Lift an outgoing edge from `u` in `G` to an outgoing edge from `.outside u hu`. -/
noncomputable def collapseInEdge (G : GraphicalGame ι V) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (m : Σ w : V, u ⟶ w) :
    Σ w' : CollapseVertex G, CollapseVertex.outside u hu ⟶ w' := by
  classical
  exact if hm : (G.toDigraph.toSCC m.1).IsSink then
    ⟨.sink (G.toDigraph.toSCC m.1) hm, .toSink hu hm m.2⟩
  else
    ⟨.outside m.1 hm, .between hu hm m.2⟩

theorem collapseOutEdge_inEdge (G : GraphicalGame ι V) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (m : Σ w : V, u ⟶ w) :
    collapseOutEdge (collapseInEdge G hu m) = m := by
  classical
  dsimp only [collapseOutEdge, collapseInEdge, collapseOutEdgeHom]
  by_cases hm : (G.toDigraph.toSCC m.1).IsSink
  · rw [dite_eq_left hm]
  · rw [dite_eq_right hm]

theorem nonempty_outgoing_outside (G : GraphicalGame ι V) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) :
    Nonempty (Σ w' : CollapseVertex G, CollapseVertex.outside u hu ⟶ w') := by
  have hne : Nonempty (Σ w : V, u ⟶ w) := by
    by_contra h
    exact hu (G.isSink_toSCC_of_isEmpty u (not_nonempty_iff.mp h))
  exact ⟨collapseInEdge G hu hne.some⟩

/-- Sink-collapsed DG game structure `collapseSinks G hinit` in which every sink SCC is replaced
by a dead-end terminal vertex `.sink S hS`. -/
@[expose] noncomputable def collapseSinks (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) :
    GraphicalGame ι (CollapseVertex G) where
  playerOf
    | ⟨.sink S hS, hne⟩ => False.elim ((isEmpty_outgoing_collapseSink G S hS).elim hne.some)
    | ⟨.outside u _, hne⟩ => G.playerOf ⟨u, collapseOutEdge_nonempty hne⟩
  init := .outside G.init hinit

@[simp]
theorem collapseSinks_init (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) :
    (collapseSinks G hinit).init = .outside G.init hinit := rfl

/-- `collapseSinks` preserves `IsPlayOnce`. -/
theorem collapseSinks_isPlayOnce (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (hpo : G.IsPlayOnce) :
    (collapseSinks G hinit).IsPlayOnce := by
  rw [GraphicalGame.isPlayOnce_def] at hpo ⊢
  intro i
  refine ⟨fun a b ↦ ?_⟩
  rcases a with ⟨⟨za, hza⟩, hpa⟩
  rcases b with ⟨⟨zb, hzb⟩, hpb⟩
  cases za with
  | sink Sa hSa => exact False.elim ((isEmpty_outgoing_collapseSink G Sa hSa).elim hza.some)
  | outside ua hua =>
    cases zb with
    | sink Sb hSb => exact False.elim ((isEmpty_outgoing_collapseSink G Sb hSb).elim hzb.some)
    | outside ub hub =>
      have ha' : G.playerOf ⟨ua, collapseOutEdge_nonempty hza⟩ = i := hpa
      have hb' : G.playerOf ⟨ub, collapseOutEdge_nonempty hzb⟩ = i := hpb
      have hsub := (hpo i).elim ⟨⟨ua, _⟩, ha'⟩ ⟨⟨ub, _⟩, hb'⟩
      have huab : ua = ub := congrArg (fun q ↦ q.1.1) hsub
      apply Subtype.ext
      apply Subtype.ext
      subst huab
      rfl

private theorem reflTransGen_collapse_sink {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) {S : G.toDigraph.SCC} (hS : S.IsSink)
    {y : CollapseVertex G}
    (hreach : ReflTransGen (collapseSinks G hinit).toDigraph.Adj (.sink S hS) y) :
    y = .sink S hS := by
  induction hreach with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    rw [(collapseSinks G hinit).toDigraph_adj] at hs
    rcases hs with ⟨e⟩
    nomatch e

private theorem reflTransGen_outside_fwd {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) {u v : V}
    {hu : ¬ (G.toDigraph.toSCC u).IsSink} {hv : ¬ (G.toDigraph.toSCC v).IsSink}
    (h : ReflTransGen (collapseSinks G hinit).toDigraph.Adj (.outside u hu) (.outside v hv)) :
    ReflTransGen G.toDigraph.Adj u v := by
  suffices ∀ x y : CollapseVertex G,
      ReflTransGen (collapseSinks G hinit).toDigraph.Adj x y →
      ∀ a b ha hb, x = .outside a ha → y = .outside b hb → ReflTransGen G.toDigraph.Adj a b from
    this _ _ h u v hu hv rfl rfl
  intro x y hxy
  induction hxy with
  | refl =>
    intro a b _ _ ha hb
    cases ha.symm.trans hb
    exact .refl
  | @tail y z hyz hstep ih =>
    intro a b ha hb hx hz
    subst hz
    rw [(collapseSinks G hinit).toDigraph_adj] at hstep
    cases y with
    | sink S hS =>
      rcases hstep with ⟨e⟩
      nomatch e
    | outside m hm =>
      have ham := ih a m ha hm hx rfl
      rcases hstep with ⟨e⟩
      cases e with
      | between _ _ e => exact ham.tail (G.toDigraph_adj.mpr ⟨e⟩)

private theorem not_isSink_along_reflTransGen {G : GraphicalGame ι V} {x y : V}
    (h : ReflTransGen G.toDigraph.Adj x y) (hy : ¬ (G.toDigraph.toSCC y).IsSink) :
    ¬ (G.toDigraph.toSCC x).IsSink := by
  intro hx
  have hmem : y ∈ (G.toDigraph.toSCC x).carrier :=
    Digraph.SCC.IsSink.mem_carrier_of_reflTransGen hx (Digraph.SCC.mem_carrier_self _ _) h
  rw [Digraph.SCC.mem_carrier.mp hmem] at hy
  exact hy hx

private theorem reflTransGen_outside_bwd {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) {u v : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (hv : ¬ (G.toDigraph.toSCC v).IsSink)
    (h : ReflTransGen G.toDigraph.Adj u v) :
    ReflTransGen (collapseSinks G hinit).toDigraph.Adj (.outside u hu) (.outside v hv) := by
  induction h with
  | refl => exact .refl
  | @tail m z _ hmz ih =>
    have hm : ¬ (G.toDigraph.toSCC m).IsSink :=
      not_isSink_along_reflTransGen (Relation.ReflTransGen.single hmz) hv
    rw [G.toDigraph_adj] at hmz
    rcases hmz with ⟨e⟩
    exact (ih hm).tail ((collapseSinks G hinit).toDigraph_adj.mpr ⟨.between hm hv e⟩)

private theorem toSCC_outside_eq_iff {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) {u v : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (hv : ¬ (G.toDigraph.toSCC v).IsSink) :
    (collapseSinks G hinit).toDigraph.toSCC (.outside u hu) =
        (collapseSinks G hinit).toDigraph.toSCC (.outside v hv) ↔
      G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  simp only [Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨reflTransGen_outside_fwd hinit h1, reflTransGen_outside_fwd hinit h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨reflTransGen_outside_bwd hinit hu hv h1,
      reflTransGen_outside_bwd hinit hv hu h2⟩⟩

private theorem outside_not_mem_toSCC_sink {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (u : V)
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (S : G.toDigraph.SCC) (hS : S.IsSink) :
    (CollapseVertex.outside u hu : CollapseVertex G) ∉
      ((collapseSinks G hinit).toDigraph.toSCC (.sink S hS)).carrier := by
  intro hmem
  have hle : (collapseSinks G hinit).toDigraph.toSCC (.sink S hS) ≤
      (collapseSinks G hinit).toDigraph.toSCC (.outside u hu) :=
    (Digraph.SCC.mem_carrier.mp hmem).ge
  have heq := reflTransGen_collapse_sink hinit hS (Digraph.toSCC_le_iff.mp hle)
  cases heq

private theorem sink_not_mem_toSCC_outside {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (u : V)
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (S : G.toDigraph.SCC) (hS : S.IsSink) :
    (CollapseVertex.sink S hS : CollapseVertex G) ∉
      ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)).carrier := by
  intro hmem
  exact outside_not_mem_toSCC_sink hinit u hu S hS (Digraph.SCC.mem_carrier.mp hmem).symm

private theorem isTransientSCC_outside_iff {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (u : V)
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) :
    (collapseSinks G hinit).IsTransientSCC
        ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)) ↔
      G.IsTransientSCC (G.toDigraph.toSCC u) := by
  rw [GraphicalGame.isTransientSCC_iff, GraphicalGame.isTransientSCC_iff]
  constructor
  · rintro ⟨z, hcar, _, hnoLoop⟩
    have hmem : (CollapseVertex.outside u hu : CollapseVertex G) ∈
        ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)).carrier := rfl
    rw [hcar, Set.mem_singleton_iff] at hmem
    subst hmem
    have hne : Nonempty (Σ w : V, u ⟶ w) :=
      collapseOutEdge_nonempty (nonempty_outgoing_outside G hu)
    refine ⟨u, ?_, hne, ⟨fun e ↦ hnoLoop.elim (.between hu hu e)⟩⟩
    ext v
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    constructor
    · intro hv
      by_cases hvs : (G.toDigraph.toSCC v).IsSink
      · rw [hv] at hvs; exact False.elim (hu hvs)
      · have hv' : CollapseVertex.outside v hvs ∈
            ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)).carrier :=
          (toSCC_outside_eq_iff hinit hvs hu).mpr hv
        rw [hcar, Set.mem_singleton_iff] at hv'
        injection hv'
    · rintro rfl; rfl
  · rintro ⟨x, hcar, _, hnoLoop⟩
    have hx_mem : u ∈ (G.toDigraph.toSCC u).carrier := rfl
    rw [hcar, Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    refine ⟨.outside u hu, ?_, nonempty_outgoing_outside G hu, ⟨fun e ↦ ?_⟩⟩
    · ext z
      simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      constructor
      · intro hz
        cases z with
        | sink S hS => exact False.elim (sink_not_mem_toSCC_outside hinit u hu S hS hz)
        | outside v hv =>
          have hvu : v ∈ (G.toDigraph.toSCC u).carrier :=
            (toSCC_outside_eq_iff hinit hv hu).mp hz
          rw [hcar, Set.mem_singleton_iff] at hvu
          subst hvu; rfl
      · rintro rfl; rfl
    · cases e with
      | between _ _ e => exact hnoLoop.elim e

private theorem not_isSink_toSCC_outside {G : GraphicalGame ι V}
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (u : V)
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) :
    ¬ ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)).IsSink := by
  intro hsink
  have hu' := hu
  rw [Digraph.SCC.isSink_iff_forall_adj] at hu'
  push Not at hu'
  rcases hu' with ⟨x, hx_mem, y, hxy, hy_nmem⟩
  have hx_ns : ¬ (G.toDigraph.toSCC x).IsSink := by
    rw [Digraph.SCC.mem_carrier.mp hx_mem]; exact hu
  have hx' : (CollapseVertex.outside x hx_ns : CollapseVertex G) ∈
      ((collapseSinks G hinit).toDigraph.toSCC (.outside u hu)).carrier :=
    (toSCC_outside_eq_iff hinit hx_ns hu).mpr (Digraph.SCC.mem_carrier.mp hx_mem)
  rw [G.toDigraph_adj] at hxy
  by_cases hy_s : (G.toDigraph.toSCC y).IsSink
  · have hadj : (collapseSinks G hinit).toDigraph.Adj
        (.outside x hx_ns) (.sink (G.toDigraph.toSCC y) hy_s) :=
      (collapseSinks G hinit).toDigraph_adj.mpr ⟨.toSink hx_ns hy_s hxy.some⟩
    have hy' := Digraph.SCC.IsSink.mem_carrier_of_adj hsink hx' hadj
    exact sink_not_mem_toSCC_outside hinit u hu _ hy_s hy'
  · have hadj : (collapseSinks G hinit).toDigraph.Adj
        (.outside x hx_ns) (.outside y hy_s) :=
      (collapseSinks G hinit).toDigraph_adj.mpr ⟨.between hx_ns hy_s hxy.some⟩
    have hy' := Digraph.SCC.IsSink.mem_carrier_of_adj hsink hx' hadj
    rw [Digraph.SCC.mem_carrier, toSCC_outside_eq_iff hinit hy_s hu] at hy'
    exact hy_nmem (Digraph.SCC.mem_carrier.mpr hy')

private theorem exists_outside_mem_of_not_sink_mem {G : GraphicalGame ι V}
    {hinit : ¬ (G.toDigraph.toSCC G.init).IsSink} {ω' : (collapseSinks G hinit).Outcome}
    (hno : ¬ ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
      (CollapseVertex.sink S hS : CollapseVertex G) ∈ ω'.1.carrier) :
    ∃ (u : V) (hu : ¬ (G.toDigraph.toSCC u).IsSink),
      (CollapseVertex.outside u hu : CollapseVertex G) ∈ ω'.1.carrier := by
  obtain ⟨z, hz⟩ := ω'.1.carrier_nonempty
  cases z with
  | sink S hS => exact False.elim (hno ⟨S, hS, hz⟩)
  | outside u hu => exact ⟨u, hu, hz⟩

private noncomputable def collapseSinksOutcomeFwd (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink)
    (ω' : (collapseSinks G hinit).Outcome) : G.Outcome := by
  classical
  exact
    if hs : ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
        (CollapseVertex.sink S hS : CollapseVertex G) ∈ ω'.1.carrier then
      G.toOutcomeOfIsSink hs.choose hs.choose_spec.choose
    else
      let hu := exists_outside_mem_of_not_sink_mem hs
      ⟨G.toDigraph.toSCC hu.choose, by
        rw [← isTransientSCC_outside_iff hinit hu.choose hu.choose_spec.choose]
        have hEq := Digraph.SCC.mem_carrier.mp hu.choose_spec.choose_spec
        rw [hEq]
        exact ω'.2⟩

private noncomputable def collapseSinksOutcomeBwd (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink)
    (ω : G.Outcome) : (collapseSinks G hinit).Outcome := by
  classical
  exact
    if hs : ω.1.IsSink then
      (collapseSinks G hinit).toOutcomeOfTerminal (.sink ω.1 hs)
        (isEmpty_outgoing_collapseSink G ω.1 hs)
    else
      let u := ω.1.carrier_nonempty.some
      have hu : ¬ (G.toDigraph.toSCC u).IsSink := by
        rw [Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem]; exact hs
      ⟨(collapseSinks G hinit).toDigraph.toSCC (.outside u hu), by
        rw [isTransientSCC_outside_iff hinit u hu,
          Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem]
        exact ω.2⟩

/-- Canonical outcome bijection `(collapseSinks G hinit).Outcome ≃ G.Outcome`. -/
noncomputable def collapseSinksOutcomeEquiv (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) :
    (collapseSinks G hinit).Outcome ≃ G.Outcome where
  toFun := collapseSinksOutcomeFwd G hinit
  invFun := collapseSinksOutcomeBwd G hinit
  left_inv ω' := by
    classical
    by_cases hs : ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
        (CollapseVertex.sink S hS : CollapseVertex G) ∈ ω'.1.carrier
    · dsimp only [collapseSinksOutcomeFwd]
      rw [dite_eq_left hs]
      have hs1 : (G.toOutcomeOfIsSink hs.choose hs.choose_spec.choose).1.IsSink := by
        rw [G.toOutcomeOfIsSink_val]; exact hs.choose_spec.choose
      dsimp only [collapseSinksOutcomeBwd]
      rw [dite_eq_left hs1]
      apply Subtype.ext
      rw [(collapseSinks G hinit).toOutcomeOfTerminal_val]
      have hvs : CollapseVertex.sink (G.toOutcomeOfIsSink hs.choose hs.choose_spec.choose).1 hs1 =
          CollapseVertex.sink hs.choose hs.choose_spec.choose := by
        congr 1; exact G.toOutcomeOfIsSink_val _ _
      rw [hvs]
      exact Digraph.SCC.mem_carrier.mp hs.choose_spec.choose_spec
    · dsimp only [collapseSinksOutcomeFwd]
      rw [dite_eq_right hs]
      set huEx := exists_outside_mem_of_not_sink_mem hs
      set u := huEx.choose
      set hu_ns := huEx.choose_spec.choose
      have hu_mem : CollapseVertex.outside u hu_ns ∈ ω'.1.carrier := huEx.choose_spec.choose_spec
      have hns : ¬ (G.toDigraph.toSCC u).IsSink := hu_ns
      dsimp only [collapseSinksOutcomeBwd]
      rw [dite_eq_right hns]
      apply Subtype.ext
      set w := (G.toDigraph.toSCC u).carrier_nonempty.some
      have hwu : G.toDigraph.toSCC w = G.toDigraph.toSCC u :=
        Digraph.SCC.mem_carrier.mp (G.toDigraph.toSCC u).carrier_nonempty.some_mem
      exact ((toSCC_outside_eq_iff hinit _ hu_ns).mpr hwu).trans
        (Digraph.SCC.mem_carrier.mp hu_mem)
  right_inv ω := by
    classical
    by_cases hs : ω.1.IsSink
    · dsimp only [collapseSinksOutcomeBwd]
      rw [dite_eq_left hs]
      let ωc := (collapseSinks G hinit).toOutcomeOfTerminal (.sink ω.1 hs)
        (isEmpty_outgoing_collapseSink G ω.1 hs)
      have hcar : ωc.1 = (collapseSinks G hinit).toDigraph.toSCC (.sink ω.1 hs) :=
        (collapseSinks G hinit).toOutcomeOfTerminal_val _ _
      have hmem : (CollapseVertex.sink ω.1 hs : CollapseVertex G) ∈ ωc.1.carrier :=
        hcar.symm ▸ Digraph.SCC.mem_carrier_self _ _
      have hex : ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
          (CollapseVertex.sink S hS : CollapseVertex G) ∈ ωc.1.carrier := ⟨ω.1, hs, hmem⟩
      dsimp only [collapseSinksOutcomeFwd]
      rw [dite_eq_left hex]
      apply Subtype.ext
      rw [G.toOutcomeOfIsSink_val]
      have hsub : CollapseVertex.sink hex.choose hex.choose_spec.choose ∈
          ((collapseSinks G hinit).toDigraph.toSCC (.sink ω.1 hs)).carrier :=
        hcar ▸ hex.choose_spec.choose_spec
      have heq := reflTransGen_collapse_sink hinit hs
        (Digraph.toSCC_le_iff.mp (Digraph.SCC.mem_carrier.mp hsub).ge)
      injection heq
    · dsimp only [collapseSinksOutcomeBwd]
      rw [dite_eq_right hs]
      set u := ω.1.carrier_nonempty.some
      have hu_ns : ¬ (G.toDigraph.toSCC u).IsSink := by
        rw [Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem]; exact hs
      let ωc : (collapseSinks G hinit).Outcome :=
        ⟨(collapseSinks G hinit).toDigraph.toSCC (.outside u hu_ns), by
          rw [isTransientSCC_outside_iff hinit u hu_ns,
            Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem]
          exact ω.2⟩
      have hno : ¬ ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
          (CollapseVertex.sink S hS : CollapseVertex G) ∈ ωc.1.carrier := by
        rintro ⟨S, hS, hmem⟩
        exact sink_not_mem_toSCC_outside hinit u hu_ns S hS hmem
      dsimp only [collapseSinksOutcomeFwd]
      rw [dite_eq_right hno]
      apply Subtype.ext
      set huEx := exists_outside_mem_of_not_sink_mem (ω' := ωc) hno
      have hmem := huEx.choose_spec.choose_spec
      rw [Digraph.SCC.mem_carrier, toSCC_outside_eq_iff hinit _ hu_ns] at hmem
      exact hmem.trans (Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem)

theorem collapseSinksOutcomeEquiv_isTerminal_iff (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink)
    (ω' : (collapseSinks G hinit).Outcome) :
    (collapseSinksOutcomeEquiv G hinit ω').IsTerminal ↔ ω'.IsTerminal := by
  classical
  dsimp only [collapseSinksOutcomeEquiv, Equiv.coe_fn_mk, collapseSinksOutcomeFwd]
  by_cases hs : ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
      (CollapseVertex.sink S hS : CollapseVertex G) ∈ ω'.1.carrier
  · rw [dite_eq_left hs]
    constructor
    · intro _
      rcases hs with ⟨S, hS, hmem⟩
      rw [Outcome.isTerminal_iff, ← Digraph.SCC.mem_carrier.mp hmem]
      exact (collapseSinks G hinit).isSink_toSCC_of_isEmpty (.sink S hS)
        (isEmpty_outgoing_collapseSink G S hS)
    · intro _
      rw [Outcome.isTerminal_iff, G.toOutcomeOfIsSink_val]
      exact hs.choose_spec.choose
  · rw [dite_eq_right hs]
    set huEx := exists_outside_mem_of_not_sink_mem hs
    constructor
    · intro hterm
      rw [Outcome.isTerminal_iff] at hterm
      exact False.elim (huEx.choose_spec.choose hterm)
    · intro hterm
      have hns := huEx.choose_spec.choose
      rw [Outcome.isTerminal_iff,
        ← Digraph.SCC.mem_carrier.mp huEx.choose_spec.choose_spec] at hterm
      exact False.elim (not_isSink_toSCC_outside hinit _ hns hterm)

theorem allTerminalsDeadEnd_collapseSinks (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) :
    AllTerminalsDeadEnd (collapseSinks G hinit) := by
  intro ω' hterm
  rw [Outcome.isTerminal_iff] at hterm
  obtain ⟨z, hz⟩ := ω'.1.carrier_nonempty
  cases z with
  | outside u hu =>
    rw [← Digraph.SCC.mem_carrier.mp hz] at hterm
    exact False.elim (not_isSink_toSCC_outside hinit u hu hterm)
  | sink S hS =>
    refine ⟨.sink S hS, isEmpty_outgoing_collapseSink G S hS, ?_⟩
    ext w; simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      have hle : (collapseSinks G hinit).toDigraph.toSCC (.sink S hS) ≤
          (collapseSinks G hinit).toDigraph.toSCC w := by
        rw [Digraph.SCC.mem_carrier.mp hz, Digraph.SCC.mem_carrier.mp hw]
      exact reflTransGen_collapse_sink hinit hS (Digraph.toSCC_le_iff.mp hle)
    · rintro rfl; exact hz

theorem collapseSinks_terminalOutcomes_card [Finite V] (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) :
    (collapseSinks G hinit).terminalOutcomes.card = G.terminalOutcomes.card := by
  classical
  let _ : Fintype (collapseSinks G hinit).Outcome := Fintype.ofFinite _
  let _ : Fintype G.Outcome := Fintype.ofFinite _
  let _ : Fintype {ω' : (collapseSinks G hinit).Outcome // ω'.IsTerminal} := Subtype.fintype _
  let _ : Fintype {ω : G.Outcome // ω.IsTerminal} := Subtype.fintype _
  rw [card_terminalOutcomes_eq_card_subtype (collapseSinks G hinit),
    card_terminalOutcomes_eq_card_subtype G]
  exact Fintype.card_congr
    (Equiv.subtypeEquiv (collapseSinksOutcomeEquiv G hinit)
      (fun ω' ↦ (collapseSinksOutcomeEquiv_isTerminal_iff G hinit ω').symm))

/-- Project a strategy of `G` to `collapseSinks G hinit`. -/
noncomputable def projStrategyCollapseSinks (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (i : ι) (yi : G.Strategy i) :
    (collapseSinks G hinit).Strategy i
  | ⟨⟨.sink S hS, hne⟩, _⟩ => False.elim ((isEmpty_outgoing_collapseSink G S hS).elim hne.some)
  | ⟨⟨.outside u hu, hne⟩, hp⟩ =>
    have hp' : G.playerOf ⟨u, collapseOutEdge_nonempty hne⟩ = i := hp
    let p := collapseInEdge G hu (let m := yi ⟨⟨u, collapseOutEdge_nonempty hne⟩, hp'⟩; ⟨m.1, m.2⟩)
    ⟨p.1, p.2⟩

/-- Lift a strategy of `collapseSinks G hinit` back to `G` (arbitrarily on sink SCCs). -/
noncomputable def liftStrategyCollapseSinks (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (i : ι)
    (y'i : (collapseSinks G hinit).Strategy i) : G.Strategy i := by
  classical
  exact fun v ↦
    if hv : (G.toDigraph.toSCC v.1.1).IsSink then ⟨v.1.2.some.1, v.1.2.some.2⟩
    else
      let hne' := nonempty_outgoing_outside G hv
      let p := collapseOutEdge (let m := y'i ⟨⟨.outside v.1.1 hv, hne'⟩, v.2⟩; ⟨m.1, m.2⟩)
      ⟨p.1, p.2⟩

private theorem step_projStrategyCollapseSinks_sink (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (y : G.StrategyProfile) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (hs : (G.toDigraph.toSCC (G.step y u)).IsSink) :
    (collapseSinks G hinit).step (fun j ↦ projStrategyCollapseSinks G hinit j (y j))
        (.outside u hu) = .sink (G.toDigraph.toSCC (G.step y u)) hs := by
  classical
  have hne' := nonempty_outgoing_outside G hu
  have hne : Nonempty (Σ w : V, u ⟶ w) := collapseOutEdge_nonempty hne'
  have hs' : (G.toDigraph.toSCC (y (G.playerOf ⟨u, hne⟩) ⟨⟨u, hne⟩, rfl⟩).1).IsSink :=
    G.step_of_nonempty y hne ▸ hs
  rw [(collapseSinks G hinit).step_of_nonempty _ hne']
  dsimp only [projStrategyCollapseSinks, collapseInEdge, collapseSinks]; rw [dite_eq_left hs']
  revert hs' hs; rw [G.step_of_nonempty y hne]; intro _ _; rfl

private theorem step_projStrategyCollapseSinks_outside (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (y : G.StrategyProfile) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink) (hns : ¬ (G.toDigraph.toSCC (G.step y u)).IsSink) :
    (collapseSinks G hinit).step (fun j ↦ projStrategyCollapseSinks G hinit j (y j))
        (.outside u hu) = .outside (G.step y u) hns := by
  classical
  have hne' := nonempty_outgoing_outside G hu
  have hne : Nonempty (Σ w : V, u ⟶ w) := collapseOutEdge_nonempty hne'
  have hns' : ¬ (G.toDigraph.toSCC (y (G.playerOf ⟨u, hne⟩) ⟨⟨u, hne⟩, rfl⟩).1).IsSink :=
    G.step_of_nonempty y hne ▸ hns
  rw [(collapseSinks G hinit).step_of_nonempty _ hne']
  dsimp only [projStrategyCollapseSinks, collapseInEdge, collapseSinks]; rw [dite_eq_right hns']
  revert hns' hns; rw [G.step_of_nonempty y hne]; intro _ _; rfl

private theorem normalForm_projStrategyCollapseSinks [Fintype V] (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (y : G.StrategyProfile) :
    collapseSinksOutcomeEquiv G hinit
      ((collapseSinks G hinit).normalForm
        (fun j ↦ projStrategyCollapseSinks G hinit j (y j))) =
      G.normalForm y := by
  classical
  let Gc := collapseSinks G hinit
  let yc := fun j ↦ projStrategyCollapseSinks G hinit j (y j)
  have outside_eq : ∀ {a b : V} (ha : ¬ (G.toDigraph.toSCC a).IsSink)
      (hb : ¬ (G.toDigraph.toSCC b).IsSink), a = b →
      CollapseVertex.outside a ha = CollapseVertex.outside b hb := by rintro a b ha hb rfl; rfl
  have sink_eq : ∀ {a b : V} (ha : (G.toDigraph.toSCC a).IsSink)
      (hb : (G.toDigraph.toSCC b).IsSink), a = b →
      CollapseVertex.sink (G.toDigraph.toSCC a) ha =
        CollapseVertex.sink (G.toDigraph.toSCC b) hb := by rintro a b ha hb rfl; rfl
  by_cases hhit : ∃ t : ℕ, (G.toDigraph.toSCC (G.play y t)).IsSink
  · let t₀ := Nat.find hhit
    have ht₀ : (G.toDigraph.toSCC (G.play y t₀)).IsSink := Nat.find_spec hhit
    have hprefix : ∀ s < t₀,
        ∃ hs : ¬ (G.toDigraph.toSCC (G.play y s)).IsSink,
          Gc.play yc s = .outside (G.play y s) hs := by
      intro s hs; induction s with
      | zero =>
        have hns0 : ¬ (G.toDigraph.toSCC (G.play y 0)).IsSink := by
          rw [G.play_zero]; exact hinit
        exact ⟨hns0, by rw [Gc.play_zero]; exact outside_eq hinit hns0 (G.play_zero y).symm⟩
      | succ s ihs =>
        obtain ⟨hs', hplay⟩ := ihs (Nat.lt_of_succ_lt hs)
        have hns : ¬ (G.toDigraph.toSCC (G.play y (s + 1))).IsSink := Nat.find_min hhit hs
        have hns' : ¬ (G.toDigraph.toSCC (G.step y (G.play y s))).IsSink := by
          rw [← G.play_succ]; exact hns
        refine ⟨hns, ?_⟩
        rw [Gc.play_succ, hplay, step_projStrategyCollapseSinks_outside G hinit y hs' hns']
        exact outside_eq hns' hns (G.play_succ y s).symm
    have hpos : 0 < t₀ := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, G.play_zero] at ht₀; exact hinit ht₀
    obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, t₀ = t + 1 := ⟨t₀ - 1, by omega⟩
    have ht₀' : (G.toDigraph.toSCC (G.play y (t + 1))).IsSink := ht_eq ▸ ht₀
    obtain ⟨ht_ns, hplay_t⟩ := hprefix t (by omega)
    have hplay_t₀ : Gc.play yc (t + 1) = .sink (G.toDigraph.toSCC (G.play y (t + 1))) ht₀' := by
      have hs' : (G.toDigraph.toSCC (G.step y (G.play y t))).IsSink := by
        rw [← G.play_succ]; exact ht₀'
      rw [Gc.play_succ, hplay_t, step_projStrategyCollapseSinks_sink G hinit y ht_ns hs']
      exact sink_eq _ ht₀' (G.play_succ y t).symm
    have hnf_G : (G.normalForm y).1 = G.toDigraph.toSCC (G.play y (t + 1)) :=
      G.normalForm_eq_of_mem_sink y ht₀' (Digraph.SCC.mem_carrier_self _ _)
    have hnf_Gc : (Gc.normalForm yc).1 = Gc.toDigraph.toSCC (.sink _ ht₀') :=
      Gc.normalForm_eq_of_terminal yc (isEmpty_outgoing_collapseSink G _ ht₀') hplay_t₀
    have hex : ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
        (CollapseVertex.sink S hS : CollapseVertex G) ∈ (Gc.normalForm yc).1.carrier :=
      ⟨G.toDigraph.toSCC (G.play y (t + 1)), ht₀', hnf_Gc ▸ Digraph.SCC.mem_carrier_self _ _⟩
    dsimp only [collapseSinksOutcomeEquiv, Equiv.coe_fn_mk, collapseSinksOutcomeFwd]
    rw [dite_eq_left hex]; apply Subtype.ext; rw [G.toOutcomeOfIsSink_val, hnf_G]
    have hsub : CollapseVertex.sink hex.choose hex.choose_spec.choose ∈
        (Gc.toDigraph.toSCC (.sink _ ht₀')).carrier := by
      rw [← hnf_Gc]; exact hex.choose_spec.choose_spec
    have heq := reflTransGen_collapse_sink hinit ht₀'
      (Digraph.toSCC_le_iff.mp (Digraph.SCC.mem_carrier.mp hsub).ge)
    injection heq
  · push Not at hhit
    have hplay : ∀ t : ℕ, Gc.play yc t = .outside (G.play y t) (hhit t) := by
      intro t; induction t with
      | zero => rw [Gc.play_zero]; exact outside_eq hinit (hhit 0) (G.play_zero y).symm
      | succ t iht =>
        have hns' : ¬ (G.toDigraph.toSCC (G.step y (G.play y t))).IsSink := by
          rw [← G.play_succ]; exact hhit (t + 1)
        rw [Gc.play_succ, iht, step_projStrategyCollapseSinks_outside G hinit y (hhit t) hns']
        exact outside_eq hns' (hhit (t + 1)) (G.play_succ y t).symm
    have hno : ¬ ∃ (S : G.toDigraph.SCC) (hS : S.IsSink),
        (CollapseVertex.sink S hS : CollapseVertex G) ∈ (Gc.normalForm yc).1.carrier := by
      rintro ⟨S, hS, hmem⟩; rw [Gc.normalForm_val, hplay] at hmem
      exact sink_not_mem_toSCC_outside hinit _ (hhit _) S hS hmem
    dsimp only [collapseSinksOutcomeEquiv, Equiv.coe_fn_mk, collapseSinksOutcomeFwd]
    rw [dite_eq_right hno]; apply Subtype.ext
    set M := max (Fintype.card V) (Fintype.card (CollapseVertex G))
    set uEx := exists_outside_mem_of_not_sink_mem hno
    have hmem : CollapseVertex.outside uEx.choose uEx.choose_spec.choose ∈
        (Gc.toDigraph.toSCC (Gc.play yc M)).carrier := by
      rw [Gc.toSCC_play_eq_of_le yc (le_max_right _ _), ← Gc.normalForm_val]
      exact uEx.choose_spec.choose_spec
    rw [hplay M, Digraph.SCC.mem_carrier, toSCC_outside_eq_iff hinit _ (hhit M)] at hmem
    exact hmem.trans (by rw [G.normalForm_val, ← G.toSCC_play_eq_of_le y (le_max_left _ _)])

private theorem collapseInEdge_outEdge (G : GraphicalGame ι V) {u : V}
    (hu : ¬ (G.toDigraph.toSCC u).IsSink)
    (p : Σ w' : CollapseVertex G, CollapseVertex.outside u hu ⟶ w') :
    collapseInEdge G hu (collapseOutEdge p) = p := by
  classical
  rcases p with ⟨w', e⟩
  cases e with
  | between _ hv _ =>
    dsimp only [collapseOutEdge, collapseInEdge, collapseOutEdgeHom]; rw [dite_eq_right hv]
  | toSink _ hw _ =>
    dsimp only [collapseOutEdge, collapseInEdge, collapseOutEdgeHom]; rw [dite_eq_left hw]

private theorem psigma_eq_of_sigma_eq {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (h : (⟨a₁, b₁⟩ : Σ x, β x) = ⟨a₂, b₂⟩) :
    (⟨a₁, b₁⟩ : Σ' x, β x) = ⟨a₂, b₂⟩ := by
  cases h; rfl

/-- If `G` is NE-free under `pref`, then `collapseSinks G hinit` is NE-free under transferred
preferences. -/
theorem collapseSinks_ne_free [DecidableEq ι] [Fintype V] (G : GraphicalGame ι V)
    (hinit : ¬ (G.toDigraph.toSCC G.init).IsSink) (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (collapseSinks G hinit).StrategyProfile,
      ¬ IsNashEquilibriumPref (collapseSinks G hinit).normalForm
        (fun i ↦ transferLinearOrder (collapseSinksOutcomeEquiv G hinit) (pref i)) x' := by
  intro x' hx'
  rw [isNashEquilibriumPref_iff] at hx'
  set x : G.StrategyProfile := fun i ↦ liftStrategyCollapseSinks G hinit i (x' i)
  have hproj : (fun j ↦ projStrategyCollapseSinks G hinit j (x j)) = x' := by
    funext i v
    rcases v with ⟨⟨va, hne'⟩, hp⟩
    cases va with
    | sink S hS => exact False.elim ((isEmpty_outgoing_collapseSink G S hS).elim hne'.some)
    | outside u hu =>
      dsimp only [projStrategyCollapseSinks, x, liftStrategyCollapseSinks]
      rw [dite_eq_right_of_eq_false (eq_false hu)]
      exact psigma_eq_of_sigma_eq (collapseInEdge_outEdge G hu
        ⟨(x' i ⟨⟨.outside u hu, hne'⟩, hp⟩).1, (x' i ⟨⟨.outside u hu, hne'⟩, hp⟩).2⟩)
  have hnx := hne x
  rw [isNashEquilibriumPref_iff] at hnx
  push Not at hnx
  rcases hnx with ⟨i, y, hlt⟩
  set y' := projStrategyCollapseSinks G hinit i y
  have hupd_proj : (fun j ↦ projStrategyCollapseSinks G hinit j ((Function.update x i y) j)) =
      Function.update x' i y' := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [y']
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, congrFun hproj j]
  have h1 : collapseSinksOutcomeEquiv G hinit ((collapseSinks G hinit).normalForm x') =
      G.normalForm x := by
    rw [← hproj]; exact normalForm_projStrategyCollapseSinks G hinit x
  have h2 : collapseSinksOutcomeEquiv G hinit
      ((collapseSinks G hinit).normalForm (Function.update x' i y')) =
      G.normalForm (Function.update x i y) := by
    rw [← hupd_proj]; exact normalForm_projStrategyCollapseSinks G hinit (Function.update x i y)
  have hle := hx' i y'
  rw [transferLinearOrder_le_iff, h1, h2] at hle
  exact (@not_le_of_gt _ (pref i).toPreorder _ _ hlt) hle

theorem not_isSink_toSCC_init_of_ne_free [DecidableEq ι] [Fintype V]
    (G : GraphicalGame ι V) (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ¬ (G.toDigraph.toSCC G.init).IsSink := by
  intro hsink
  let x₀ : G.StrategyProfile := fun i ↦ (GraphicalGame.instNonemptyStrategy G i).some
  exact hne x₀ (isNashEquilibriumPref_of_init_mem_isSink G hsink
    (Digraph.SCC.mem_carrier_self G.toDigraph G.init) pref x₀)

end CollapseSinks

/-! ### 3. Player-Index Transport and Unrestricted `Fin n` / `Fin (n + m)` Theorems -/

section FinConstructions

universe uι uι' uV uE

variable {ι : Type uι} {ι' : Type uι'} {V : Type uV} [Quiver.{uE} V]

/-- Reindex the players of a DG game structure `G` along an equivalence `e : ι ≃ ι'`. -/
@[expose] def transportPlayers (G : GraphicalGame ι V) (e : ι ≃ ι') : GraphicalGame ι' V where
  playerOf v := e (G.playerOf v)
  init := G.init

@[simp]
theorem transportPlayers_playerOf (G : GraphicalGame ι V) (e : ι ≃ ι')
    (v : {v : V // Nonempty (Σ w : V, v ⟶ w)}) :
    (transportPlayers G e).playerOf v = e (G.playerOf v) := rfl

@[simp]
theorem transportPlayers_init (G : GraphicalGame ι V) (e : ι ≃ ι') :
    (transportPlayers G e).init = G.init := rfl

theorem transportPlayers_isPlayOnce (G : GraphicalGame ι V) (e : ι ≃ ι')
    (hpo : G.IsPlayOnce) : (transportPlayers G e).IsPlayOnce := by
  rw [GraphicalGame.isPlayOnce_def] at hpo ⊢
  intro i'
  refine ⟨fun a b ↦ ?_⟩
  rcases a with ⟨va, ha⟩
  rcases b with ⟨vb, hb⟩
  change e (G.playerOf va) = i' at ha
  change e (G.playerOf vb) = i' at hb
  have ha' : G.playerOf va = e.symm i' := by rw [← ha, e.symm_apply_apply]
  have hb' : G.playerOf vb = e.symm i' := by rw [← hb, e.symm_apply_apply]
  have heq : (⟨va, ha'⟩ : {v : _ // G.playerOf v = e.symm i'}) = ⟨vb, hb'⟩ :=
    (hpo (e.symm i')).elim _ _
  exact Subtype.ext (Subtype.mk.inj heq)

private theorem transportPlayers_reflTransGen (G : GraphicalGame ι V) (e : ι ≃ ι') {u v : V} :
    ReflTransGen (transportPlayers G e).toDigraph.Adj u v ↔ ReflTransGen G.toDigraph.Adj u v := by
  have hadj : ∀ a b : V, (transportPlayers G e).toDigraph.Adj a b ↔ G.toDigraph.Adj a b :=
    fun a b ↦ by rw [(transportPlayers G e).toDigraph_adj, G.toDigraph_adj]
  constructor <;> intro h
  · induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail ((hadj _ _).mp hs)
  · induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail ((hadj _ _).mpr hs)

private theorem transportPlayers_toSCC_eq_iff (G : GraphicalGame ι V) (e : ι ≃ ι') {u v : V} :
    (transportPlayers G e).toDigraph.toSCC u = (transportPlayers G e).toDigraph.toSCC v ↔
      G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  simp only [Digraph.toSCC_eq_iff, transportPlayers_reflTransGen]

private theorem transportPlayers_isSink_toSCC_iff (G : GraphicalGame ι V) (e : ι ≃ ι') (u : V) :
    ((transportPlayers G e).toDigraph.toSCC u).IsSink ↔ (G.toDigraph.toSCC u).IsSink := by
  simp only [Digraph.SCC.isSink_iff_forall_adj, Digraph.SCC.mem_carrier,
    transportPlayers_toSCC_eq_iff, (transportPlayers G e).toDigraph_adj, G.toDigraph_adj]

private theorem transportPlayers_isTransientSCC_iff (G : GraphicalGame ι V) (e : ι ≃ ι') (u : V) :
    (transportPlayers G e).IsTransientSCC ((transportPlayers G e).toDigraph.toSCC u) ↔
      G.IsTransientSCC (G.toDigraph.toSCC u) := by
  rw [GraphicalGame.isTransientSCC_iff, GraphicalGame.isTransientSCC_iff]
  constructor <;> rintro ⟨v, hcar, hne, hno⟩ <;> refine ⟨v, ?_, hne, hno⟩ <;> ext w
  · rw [Digraph.SCC.mem_carrier, ← transportPlayers_toSCC_eq_iff G e,
      ← Digraph.SCC.mem_carrier, hcar]
  · rw [Digraph.SCC.mem_carrier, transportPlayers_toSCC_eq_iff, ← Digraph.SCC.mem_carrier, hcar]

/-- Canonical outcome bijection between `transportPlayers G e` and `G`. -/
noncomputable def transportPlayersOutcomeEquiv (G : GraphicalGame ι V) (e : ι ≃ ι') :
    (transportPlayers G e).Outcome ≃ G.Outcome where
  toFun ω' :=
    ⟨G.toDigraph.toSCC ω'.1.carrier_nonempty.some, by
      rw [← transportPlayers_isTransientSCC_iff G e,
        Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.some_mem]
      exact ω'.2⟩
  invFun ω :=
    ⟨(transportPlayers G e).toDigraph.toSCC ω.1.carrier_nonempty.some, by
      rw [transportPlayers_isTransientSCC_iff G e,
        Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem]
      exact ω.2⟩
  left_inv ω' := by
    apply Subtype.ext; dsimp only
    exact ((transportPlayers_toSCC_eq_iff G e).mpr
      (Digraph.SCC.mem_carrier.mp (G.toDigraph.toSCC _).carrier_nonempty.some_mem)).trans
      (Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.some_mem)
  right_inv ω := by
    apply Subtype.ext; dsimp only
    exact ((transportPlayers_toSCC_eq_iff G e).mp (Digraph.SCC.mem_carrier.mp
      ((transportPlayers G e).toDigraph.toSCC _).carrier_nonempty.some_mem)).trans
      (Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem)

theorem transportPlayersOutcomeEquiv_isTerminal_iff (G : GraphicalGame ι V) (e : ι ≃ ι')
    (ω' : (transportPlayers G e).Outcome) :
    (transportPlayersOutcomeEquiv G e ω').IsTerminal ↔ ω'.IsTerminal := by
  rw [Outcome.isTerminal_iff, Outcome.isTerminal_iff]
  dsimp only [transportPlayersOutcomeEquiv, Equiv.coe_fn_mk]
  rw [← transportPlayers_isSink_toSCC_iff G e,
    Digraph.SCC.mem_carrier.mp ω'.1.carrier_nonempty.some_mem]

theorem transportPlayers_terminalOutcomes_card [Finite V] (G : GraphicalGame ι V) (e : ι ≃ ι') :
    (transportPlayers G e).terminalOutcomes.card = G.terminalOutcomes.card := by
  classical
  let _ : Fintype (transportPlayers G e).Outcome := Fintype.ofFinite _
  let _ : Fintype G.Outcome := Fintype.ofFinite _
  let _ : Fintype {ω' : (transportPlayers G e).Outcome // ω'.IsTerminal} := Subtype.fintype _
  let _ : Fintype {ω : G.Outcome // ω.IsTerminal} := Subtype.fintype _
  rw [card_terminalOutcomes_eq_card_subtype (transportPlayers G e),
    card_terminalOutcomes_eq_card_subtype G]
  exact Fintype.card_congr (Equiv.subtypeEquiv (transportPlayersOutcomeEquiv G e)
    (fun ω' ↦ (transportPlayersOutcomeEquiv_isTerminal_iff G e ω').symm))

theorem transportPlayers_playerRank [Finite V] (G : GraphicalGame ι V) (e : ι ≃ ι')
    (pref : ι → LinearOrder G.Outcome) (i' : ι') :
    (transportPlayers G e).playerRank
        (fun j' ↦ transferLinearOrder (transportPlayersOutcomeEquiv G e) (pref (e.symm j'))) i' =
      G.playerRank pref (e.symm i') := by
  classical
  let _ : Fintype (transportPlayers G e).Outcome := Fintype.ofFinite _
  let _ : Fintype G.Outcome := Fintype.ofFinite _
  let pref' : ι' → LinearOrder (transportPlayers G e).Outcome :=
    fun j' ↦ transferLinearOrder (transportPlayersOutcomeEquiv G e) (pref (e.symm j'))
  let P' : (transportPlayers G e).Outcome → Prop := fun a' ↦
    a' ∈ (transportPlayers G e).terminalOutcomes ∧
      ∃ c' ∈ (transportPlayers G e).innerOutcomes, (pref' i').lt a' c'
  let P : G.Outcome → Prop := fun a ↦
    a ∈ G.terminalOutcomes ∧ ∃ c ∈ G.innerOutcomes, (pref (e.symm i')).lt a c
  have h1 : (transportPlayers G e).playerRank pref' i' = Fintype.card {a' // P' a'} := by
    rw [GraphicalGame.playerRank_eq_card_filter,
      show ((transportPlayers G e).terminalOutcomes.filter fun a' ↦
          ∃ c' ∈ (transportPlayers G e).innerOutcomes, (pref' i').lt a' c') =
        Finset.univ.filter P' from by ext a'; simp [P'],
      Fintype.card_subtype]
  have h2 : G.playerRank pref (e.symm i') = Fintype.card {a // P a} := by
    rw [GraphicalGame.playerRank_eq_card_filter,
      show (G.terminalOutcomes.filter fun a ↦
          ∃ c ∈ G.innerOutcomes, (pref (e.symm i')).lt a c) =
        Finset.univ.filter P from by ext a; simp [P],
      Fintype.card_subtype]
  rw [h1, h2]
  refine Fintype.card_congr (Equiv.subtypeEquiv (transportPlayersOutcomeEquiv G e) fun a' ↦ ?_)
  simp only [P', P, GraphicalGame.mem_terminalOutcomes, GraphicalGame.mem_innerOutcomes]
  constructor
  · rintro ⟨ha', c', hc', hlt⟩
    refine ⟨(transportPlayersOutcomeEquiv_isTerminal_iff G e a').mpr ha',
      transportPlayersOutcomeEquiv G e c', ?_, ?_⟩
    · rw [Outcome.isInner_iff, ← Outcome.isTerminal_iff] at hc' ⊢
      exact fun ht ↦ hc' ((transportPlayersOutcomeEquiv_isTerminal_iff G e c').mp ht)
    · simpa [pref', transferLinearOrder_lt_iff] using hlt
  · rintro ⟨ha, c, hc, hlt⟩
    refine ⟨(transportPlayersOutcomeEquiv_isTerminal_iff G e a').mp ha,
      (transportPlayersOutcomeEquiv G e).symm c, ?_, ?_⟩
    · rw [Outcome.isInner_iff, ← Outcome.isTerminal_iff] at hc ⊢
      intro ht
      have hterm := (transportPlayersOutcomeEquiv_isTerminal_iff G e _).mpr ht
      rw [Equiv.apply_symm_apply] at hterm
      exact hc hterm
    · simpa [pref', transferLinearOrder_lt_iff] using hlt

private def transportStrategy (G : GraphicalGame ι V) (e : ι ≃ ι')
    (i : ι) (yi : G.Strategy i) : (transportPlayers G e).Strategy (e i) :=
  fun v ↦ yi ⟨v.1, e.injective v.2⟩

private def unttransportStrategy (G : GraphicalGame ι V) (e : ι ≃ ι')
    (i : ι) (y'i : (transportPlayers G e).Strategy (e i)) : G.Strategy i :=
  fun v ↦ y'i ⟨v.1, congrArg e v.2⟩

private theorem transportPlayers_step (G : GraphicalGame ι V) (e : ι ≃ ι')
    (x' : (transportPlayers G e).StrategyProfile) (v : V) :
    (transportPlayers G e).step x' v =
      G.step (fun i ↦ unttransportStrategy G e i (x' (e i))) v := by
  classical
  by_cases hv : Nonempty (Σ w : V, v ⟶ w)
  · rw [(transportPlayers G e).step_of_nonempty x' hv, G.step_of_nonempty _ hv]; rfl
  · rw [not_nonempty_iff] at hv
    rw [(transportPlayers G e).step_of_isEmpty x' hv, G.step_of_isEmpty _ hv]

private theorem transportPlayers_normalForm [Fintype V] (G : GraphicalGame ι V) (e : ι ≃ ι')
    (x' : (transportPlayers G e).StrategyProfile) :
    transportPlayersOutcomeEquiv G e ((transportPlayers G e).normalForm x') =
      G.normalForm (fun i ↦ unttransportStrategy G e i (x' (e i))) := by
  have hplay : ∀ t : ℕ, (transportPlayers G e).play x' t =
      G.play (fun i ↦ unttransportStrategy G e i (x' (e i))) t := by
    intro t; induction t with
    | zero => rw [(transportPlayers G e).play_zero, G.play_zero, transportPlayers_init]
    | succ t iht =>
      rw [(transportPlayers G e).play_succ, G.play_succ, iht]
      exact transportPlayers_step G e x' _
  apply Subtype.ext; dsimp only [transportPlayersOutcomeEquiv, Equiv.coe_fn_mk]
  set u := ((transportPlayers G e).normalForm x').1.carrier_nonempty.some
  have hu : (transportPlayers G e).toDigraph.toSCC u =
      (transportPlayers G e).toDigraph.toSCC
        ((transportPlayers G e).play x' (Fintype.card V)) := by
    rw [Digraph.SCC.mem_carrier.mp
      ((transportPlayers G e).normalForm x').1.carrier_nonempty.some_mem,
      (transportPlayers G e).normalForm_val]
  rw [transportPlayers_toSCC_eq_iff G e] at hu
  rw [hu, hplay (Fintype.card V), G.normalForm_val]

theorem transportPlayers_ne_free [DecidableEq ι] [DecidableEq ι'] [Fintype V]
    (G : GraphicalGame ι V) (e : ι ≃ ι') (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (transportPlayers G e).StrategyProfile,
      ¬ IsNashEquilibriumPref (transportPlayers G e).normalForm
        (fun j' ↦ transferLinearOrder (transportPlayersOutcomeEquiv G e)
          (pref (e.symm j'))) x' := by
  intro x' hx'
  rw [isNashEquilibriumPref_iff] at hx'
  set x : G.StrategyProfile := fun i ↦ unttransportStrategy G e i (x' (e i))
  have hnx := hne x; rw [isNashEquilibriumPref_iff] at hnx; push Not at hnx
  rcases hnx with ⟨i, y, hlt⟩
  set y' := transportStrategy G e i y
  have hupd_eq : (fun k ↦ unttransportStrategy G e k ((Function.update x' (e i) y') (e k))) =
      Function.update x i y := by
    funext k v; by_cases hk : k = i
    · subst hk; rw [Function.update_self, unttransportStrategy, Function.update_self]; rfl
    · have hne' : e k ≠ e i := fun h ↦ hk (e.injective h)
      rw [Function.update_of_ne hk, unttransportStrategy, Function.update_of_ne hne']
      rfl
  have hle := hx' (e i) y'
  rw [transferLinearOrder_le_iff, transportPlayers_normalForm, transportPlayers_normalForm,
    hupd_eq] at hle
  have hlt' : (pref (e.symm (e i))).lt (G.normalForm x) (G.normalForm (Function.update x i y)) := by
    rw [e.symm_apply_apply]; exact hlt
  exact (@not_le_of_gt _ (pref (e.symm (e i))).toPreorder _ _ hlt') hle

/-- **Section 6 Unrestricted `Fin n` Theorem (`main.tex:1074-1095`)**: every NE-free `n`-person
finite DG game structure `G` transforms into an NE-free `n`-person finite DG game structure `G'`
with a unique terminal outcome (`G'.terminalOutcomes.card = 1`) and rank vector `(0, …, 0, 1)`
having `1` at `i₀` and `0` elsewhere. -/
theorem exists_neFree_uniqueTerminal_rank_unit_of_neFree
    {n : ℕ} {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin n) V) (pref : Fin n → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x)
    (i₀ : Fin n) :
    ∃ (V' : Type uV) (_ : Quiver.{max uV uE} V') (_ : Fintype V')
      (G' : GraphicalGame (Fin n) V') (pref' : Fin n → LinearOrder G'.Outcome),
      G'.terminalOutcomes.card = 1 ∧
      G'.playerRank pref' i₀ = 1 ∧
      (∀ i : Fin n, i ≠ i₀ → G'.playerRank pref' i = 0) ∧
      (∀ x' : G'.StrategyProfile, ¬ IsNashEquilibriumPref G'.normalForm pref' x') ∧
      (∀ x' : G'.StrategyProfile,
        ¬ IsNashEquilibrium (fun i z ↦
          let _ : Fintype G'.Outcome := Fintype.ofFinite _
          prefUtility pref' i (G'.normalForm z)) x') := by
  have hinit : ¬ (G.toDigraph.toSCC G.init).IsSink :=
    not_isSink_toSCC_init_of_ne_free G pref hne
  let Gc := collapseSinks G hinit
  let prefc : Fin n → LinearOrder Gc.Outcome :=
    fun i ↦ transferLinearOrder (collapseSinksOutcomeEquiv G hinit) (pref i)
  have hdead : AllTerminalsDeadEnd Gc := allTerminalsDeadEnd_collapseSinks G hinit
  have hnec := collapseSinks_ne_free G hinit pref hne
  refine ⟨TermExtVertex Gc, inferInstance, inferInstance, sec6Game Gc i₀,
    sec6Pref Gc i₀ prefc, sec6Game_terminalOutcomes_card Gc i₀ hdead,
    sec6Game_playerRank_self Gc i₀ hdead prefc,
    fun i hi ↦ sec6Game_playerRank_ne Gc i₀ hdead prefc hi,
    sec6Game_ne_free Gc i₀ prefc hnec, sec6Game_payoff_ne_free Gc i₀ prefc hnec⟩

/-- **Section 7 Unrestricted `Fin (n + m)` Theorem (`main.tex:1102-1126`)**: every NE-free
play-once `n`-person finite DG game structure `G` with `m = G.terminalOutcomes.card` terminal
outcomes transforms into an NE-free play-once `(n + m)`-person finite DG game structure `G'` with a
unique terminal outcome (`G'.terminalOutcomes.card = 1`) and a `(0, 1)` rank vector having `m`
entries equal to `1` and `n` entries equal to `0`. -/
theorem exists_playOnce_neFree_uniqueTerminal_zeroOne_rank_of_neFree
    {n : ℕ} {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin n) V) (pref : Fin n → LinearOrder G.Outcome)
    (hpo : G.IsPlayOnce)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    let m := G.terminalOutcomes.card
    ∃ (V' : Type uV) (_ : Quiver.{max uV uE} V') (_ : Fintype V')
      (G' : GraphicalGame (Fin (n + m)) V') (pref' : Fin (n + m) → LinearOrder G'.Outcome),
      G'.IsPlayOnce ∧
      G'.terminalOutcomes.card = 1 ∧
      (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 1).card = m ∧
      (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 0).card = n ∧
      (∀ i : Fin (n + m), G'.playerRank pref' i = 0 ∨ G'.playerRank pref' i = 1) ∧
      (∀ x' : G'.StrategyProfile, ¬ IsNashEquilibriumPref G'.normalForm pref' x') ∧
      (∀ x' : G'.StrategyProfile,
        ¬ IsNashEquilibrium (fun i z ↦
          let _ : Fintype G'.Outcome := Fintype.ofFinite _
          prefUtility pref' i (G'.normalForm z)) x') := by
  classical
  intro m
  have hinit : ¬ (G.toDigraph.toSCC G.init).IsSink :=
    not_isSink_toSCC_init_of_ne_free G pref hne
  let Gc := collapseSinks G hinit
  let prefc : Fin n → LinearOrder Gc.Outcome :=
    fun i ↦ transferLinearOrder (collapseSinksOutcomeEquiv G hinit) (pref i)
  have hdead : AllTerminalsDeadEnd Gc := allTerminalsDeadEnd_collapseSinks G hinit
  have hnec := collapseSinks_ne_free G hinit pref hne
  have hm : Fintype.card (TermVert Gc) = m :=
    (card_termVert_eq_card_terminalOutcomes Gc hdead).trans
      (collapseSinks_terminalOutcomes_card G hinit)
  let eTerm : TermVert Gc ≃ Fin m := Fintype.equivFinOfCardEq hm
  let ePlayers : Fin n ⊕ TermVert Gc ≃ Fin (n + m) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) eTerm).trans finSumFinEquiv
  let G7 := sec7Game Gc
  let pref7 := sec7Pref Gc prefc
  let G' := transportPlayers G7 ePlayers
  let pref' : Fin (n + m) → LinearOrder G'.Outcome :=
    fun j' ↦ transferLinearOrder (transportPlayersOutcomeEquiv G7 ePlayers)
      (pref7 (ePlayers.symm j'))
  have hrank_eq : ∀ j' : Fin (n + m),
      G'.playerRank pref' j' = G7.playerRank pref7 (ePlayers.symm j') :=
    fun j' ↦ transportPlayers_playerRank G7 ePlayers pref7 j'
  have hrank_01 : ∀ j' : Fin (n + m), G'.playerRank pref' j' = 0 ∨ G'.playerRank pref' j' = 1 := by
    intro j'; rw [hrank_eq j']
    cases h : ePlayers.symm j' with
    | inl i => exact Or.inl (sec7Game_playerRank_inl Gc hdead prefc i)
    | inr t => exact Or.inr (sec7Game_playerRank_inr Gc hdead prefc t)
  have hcard1 : (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 1).card = m := by
    have heq : (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 1) =
        Finset.univ.image (fun t : TermVert Gc ↦ ePlayers (.inr t)) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hrank_eq j']
      constructor
      · intro h1; cases h : ePlayers.symm j' with
        | inl a => rw [h, sec7Game_playerRank_inl Gc hdead prefc a] at h1; omega
        | inr t => exact ⟨t, by rw [← h, ePlayers.apply_symm_apply]⟩
      · rintro ⟨t, rfl⟩
        rw [ePlayers.symm_apply_apply]
        exact sec7Game_playerRank_inr Gc hdead prefc t
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Sum.inr.inj (ePlayers.injective h)),
      Finset.card_univ, hm]
  have hcard0 : (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 0).card = n := by
    have heq : (Finset.univ.filter fun i : Fin (n + m) ↦ G'.playerRank pref' i = 0) =
        Finset.univ.image (fun i : Fin n ↦ ePlayers (.inl i)) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hrank_eq j']
      constructor
      · intro h0; cases h : ePlayers.symm j' with
        | inl a => exact ⟨a, by rw [← h, ePlayers.apply_symm_apply]⟩
        | inr t => rw [h, sec7Game_playerRank_inr Gc hdead prefc t] at h0; omega
      · rintro ⟨a, rfl⟩
        rw [ePlayers.symm_apply_apply]
        exact sec7Game_playerRank_inl Gc hdead prefc a
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Sum.inl.inj (ePlayers.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hne' : ∀ x' : G'.StrategyProfile, ¬ IsNashEquilibriumPref G'.normalForm pref' x' :=
    transportPlayers_ne_free G7 ePlayers pref7 (sec7Game_ne_free Gc prefc hnec)
  refine ⟨TermExtVertex Gc, inferInstance, inferInstance, G', pref',
    transportPlayers_isPlayOnce G7 ePlayers
      (sec7Game_isPlayOnce Gc (collapseSinks_isPlayOnce G hinit hpo)),
    (transportPlayers_terminalOutcomes_card G7 ePlayers).trans
      (sec7Game_terminalOutcomes_card Gc hdead),
    hcard1, hcard0, hrank_01, hne', ?_⟩
  intro x' hx'
  let _ : Fintype G'.Outcome := Fintype.ofFinite _
  exact hne' x' (isNashEquilibriumPref_iff_isNashEquilibrium.mpr hx')

end FinConstructions

end Papers.arxiv_2406_14587

end
