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

public import Papers.arxiv_2406_14587.MainExampleData

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Papers.arxiv_2406_14587.Catch22Counterexample

/-!
# Unique-Terminal Extension with Rank Vector `(0, …, 0, 1)` (Section 6)

Formalizes the common terminal-extension quiver and Section 6 of Butyrin, Gurvich, Lutsenko,
Naumova, and Peskin (`arXiv:2406.14587v2`, `main.tex:1074-1100`) under standard Lean axioms:

1. **Common terminal-extension quiver (`TermExtVertex`, `TermExtEdge`)**: adds a self-loop `l_v`
   and an arc `v → v*` to each dead-end terminal `v ∈ V_T`, turning every original outcome into
   an inner cyclic outcome and creating a unique new terminal outcome `v*`.
2. **Section 6 (`sec6Game`, `sec6Pref`)**: assigns all `v ∈ V_T` to a single player `i₀` (e.g.,
   player `n`), making `v*` worst for `i₀` and best for all other players, preserving NE-freeness
   and `n` players while achieving a unique terminal outcome and rank vector `(0, …, 0, 1)`.
3. **Specialization to `mainGame` (`sec6MainGame`, `sec6MainPref`)**: constructs an explicit
   `3`-person NE-free DG game with a unique terminal outcome, `5` non-terminal outcomes, rank
   vector `(0, 0, 1)`, and Nash-solvability after merging all non-terminal SCCs.
-/

public section

namespace Papers.arxiv_2406_14587

open Finset Function GameTheory GraphicalGame Relation

/-! ### 1. Common Terminal-Extension Quiver and SCC Classification -/

section TermExtQuiver

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- Every terminal outcome (sink SCC) of `G` consists of a single dead-end vertex `v ∈ G.terminals`
with no outgoing arcs. -/
@[expose] def AllTerminalsDeadEnd (G : GraphicalGame ι V) : Prop :=
  ∀ ω : G.Outcome, ω.IsTerminal → ∃ v : V, IsEmpty (Σ w : V, v ⟶ w) ∧ ω.1.carrier = {v}

/-- Vertex type obtained by adjoining a new terminal vertex `.star` (`v*`) to `V`. -/
inductive TermExtVertex (G : GraphicalGame ι V) : Type uV
  | orig (v : V) : TermExtVertex G
  | star : TermExtVertex G

/-- Equivalence `TermExtVertex G ≃ V ⊕ Unit`. -/
def termExtVertexEquivSum (G : GraphicalGame ι V) : TermExtVertex G ≃ V ⊕ Unit where
  toFun | .orig v => Sum.inl v | .star => Sum.inr ()
  invFun | Sum.inl v => .orig v | Sum.inr () => .star
  left_inv | .orig _ => rfl | .star => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr () => rfl

instance instDecidableEqTermExtVertex [DecidableEq V] (G : GraphicalGame ι V) :
    DecidableEq (TermExtVertex G) :=
  Equiv.decidableEq (termExtVertexEquivSum G)

noncomputable instance instFintypeTermExtVertex [Fintype V] (G : GraphicalGame ι V) :
    Fintype (TermExtVertex G) := by
  classical exact Fintype.ofEquiv _ (termExtVertexEquivSum G).symm

instance instFiniteTermExtVertex [Finite V] (G : GraphicalGame ι V) :
    Finite (TermExtVertex G) :=
  Finite.of_equiv _ (termExtVertexEquivSum G).symm

/-- Directed edges of the terminal-extended quiver: all original moves, plus a self-loop `loop v`
and an exit arc `toStar v` at every dead-end vertex `v ∈ G.terminals`. -/
inductive TermExtEdge (G : GraphicalGame ι V) :
    TermExtVertex G → TermExtVertex G → Type (max uV uE)
  | orig {u v : V} (e : u ⟶ v) : TermExtEdge G (.orig u) (.orig v)
  | loop (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)) : TermExtEdge G (.orig v) (.orig v)
  | toStar (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)) : TermExtEdge G (.orig v) .star

instance instQuiverTermExtVertex (G : GraphicalGame ι V) : Quiver (TermExtVertex G) where
  Hom := TermExtEdge G

/-- `.star` has no outgoing edges in `TermExtVertex G`. -/
theorem isEmpty_outgoing_star (G : GraphicalGame ι V) :
    IsEmpty (Σ w : TermExtVertex G, (TermExtVertex.star : TermExtVertex G) ⟶ w) :=
  ⟨fun ⟨_, e⟩ ↦ nomatch e⟩

/-- Every `.orig v` has at least one outgoing edge in `TermExtVertex G`: either an original move
or the new exit `toStar v` (and `loop v`). -/
theorem nonempty_outgoing_orig (G : GraphicalGame ι V) (v : V) :
    Nonempty (Σ w : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ w) := by
  classical
  by_cases hv : Nonempty (Σ w : V, v ⟶ w)
  · exact ⟨⟨.orig hv.some.1, .orig hv.some.2⟩⟩
  · exact ⟨⟨.star, .toStar v (not_nonempty_iff.mp hv)⟩⟩

private theorem eq_star_of_reflTransGen {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G))
    {y : TermExtVertex G} (hreach : ReflTransGen G'.toDigraph.Adj .star y) : y = .star := by
  induction hreach with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    rw [G'.toDigraph_adj] at hstep
    rcases hstep with ⟨e⟩
    nomatch e

private theorem reflTransGen_orig_iff {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) {u v : V} :
    ReflTransGen G'.toDigraph.Adj (.orig u) (.orig v) ↔ ReflTransGen G.toDigraph.Adj u v := by
  constructor
  · intro h
    suffices ∀ x y : TermExtVertex G, ReflTransGen G'.toDigraph.Adj x y →
        ∀ a b : V, x = .orig a → y = .orig b → ReflTransGen G.toDigraph.Adj a b from
      this _ _ h u v rfl rfl
    intro x y hxy
    induction hxy with
    | refl =>
      intro a b ha hb
      cases ha.symm.trans hb
      exact .refl
    | @tail y z hyz hstep ih =>
      intro a b ha hb
      subst hb
      rw [G'.toDigraph_adj] at hstep
      cases y with
      | star =>
        rcases hstep with ⟨e⟩
        nomatch e
      | orig m =>
        have ham : ReflTransGen G.toDigraph.Adj a m := ih a m ha rfl
        rcases hstep with ⟨e⟩
        cases e with
        | orig e => exact ham.tail (G.toDigraph_adj.mpr ⟨e⟩)
        | loop _ _ => exact ham
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      rw [G.toDigraph_adj] at hstep
      rcases hstep with ⟨e⟩
      exact ih.tail (G'.toDigraph_adj.mpr ⟨TermExtEdge.orig e⟩)

private theorem toSCC_orig_eq_iff {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) {u v : V} :
    G'.toDigraph.toSCC (.orig u) = G'.toDigraph.toSCC (.orig v) ↔
      G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  simp only [Digraph.toSCC_eq_iff, reflTransGen_orig_iff]

private theorem not_orig_mem_toSCC_star {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (u : V) :
    (TermExtVertex.orig u : TermExtVertex G) ∉ (G'.toDigraph.toSCC .star).carrier := by
  intro hu
  have hle : G'.toDigraph.toSCC .star ≤ G'.toDigraph.toSCC (.orig u) :=
    (Digraph.SCC.mem_carrier.mp hu).ge
  have heq := eq_star_of_reflTransGen G' (Digraph.toSCC_le_iff.mp hle)
  cases heq

private theorem star_not_mem_toSCC_orig {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (u : V) :
    (TermExtVertex.star : TermExtVertex G) ∉ (G'.toDigraph.toSCC (.orig u)).carrier := by
  intro hs
  have hu : TermExtVertex.orig u ∈ (G'.toDigraph.toSCC .star).carrier :=
    (Digraph.SCC.mem_carrier.mp hs).symm
  exact not_orig_mem_toSCC_star G' u hu

theorem toSCC_star_carrier {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) :
    (G'.toDigraph.toSCC .star).carrier = {.star} := by
  ext x
  simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact eq_star_of_reflTransGen G' (Digraph.toSCC_le_iff.mp hx.ge)
  · rintro rfl; rfl

private theorem isTransientSCC_orig_iff {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (u : V) :
    G'.IsTransientSCC (G'.toDigraph.toSCC (.orig u)) ↔
      G.IsTransientSCC (G.toDigraph.toSCC u) := by
  rw [GraphicalGame.isTransientSCC_iff, GraphicalGame.isTransientSCC_iff]
  constructor
  · rintro ⟨x, hcar, _, hnoLoop⟩
    have hx_mem : (TermExtVertex.orig u : TermExtVertex G) ∈
        (G'.toDigraph.toSCC (.orig u)).carrier := rfl
    rw [hcar, Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    have hne : Nonempty (Σ w : V, u ⟶ w) := by
      by_contra h
      exact hnoLoop.elim (.loop u (not_nonempty_iff.mp h))
    refine ⟨u, ?_, hne, ⟨fun e ↦ hnoLoop.elim (.orig e)⟩⟩
    ext v
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    constructor
    · intro hv
      have hv' : TermExtVertex.orig v ∈ (G'.toDigraph.toSCC (.orig u)).carrier :=
        (toSCC_orig_eq_iff G').mpr hv
      rw [hcar, Set.mem_singleton_iff] at hv'
      injection hv'
    · rintro rfl; rfl
  · rintro ⟨x, hcar, hne, hnoLoop⟩
    have hx_mem : u ∈ (G.toDigraph.toSCC u).carrier := rfl
    rw [hcar, Set.mem_singleton_iff] at hx_mem
    subst hx_mem
    refine ⟨.orig u, ?_, nonempty_outgoing_orig G u, ⟨fun e ↦ ?_⟩⟩
    · ext z
      simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
      constructor
      · intro hz
        cases z with
        | star => exact False.elim (star_not_mem_toSCC_orig G' u hz)
        | orig v =>
          have hv : v ∈ (G.toDigraph.toSCC u).carrier := (toSCC_orig_eq_iff G').mp hz
          rw [hcar, Set.mem_singleton_iff] at hv
          subst hv; rfl
      · rintro rfl; rfl
    · cases e with
      | orig e => exact hnoLoop.elim e
      | loop _ hv => exact hv.elim hne.some

/-- Unique terminal outcome `v*` in any `GraphicalGame ι' (TermExtVertex G)`. -/
@[expose] def starOutcome {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) : G'.Outcome :=
  G'.toOutcomeOfTerminal .star (isEmpty_outgoing_star G)

@[simp]
theorem starOutcome_val {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) :
    (starOutcome G').1 = G'.toDigraph.toSCC .star :=
  G'.toOutcomeOfTerminal_val .star (isEmpty_outgoing_star G)

theorem starOutcome_isTerminal {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) :
    (starOutcome G').IsTerminal :=
  G'.toOutcomeOfTerminal_isTerminal .star (isEmpty_outgoing_star G)

/-- Map an original outcome `ω : G.Outcome` to the corresponding outcome of `G'`. -/
@[expose] noncomputable def origOutcome {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (ω : G.Outcome) : G'.Outcome :=
  let u := ω.1.carrier_nonempty.some
  ⟨G'.toDigraph.toSCC (.orig u), by
    rw [isTransientSCC_orig_iff]
    have hu : G.toDigraph.toSCC u = ω.1 := ω.1.carrier_nonempty.some_mem
    rw [hu]
    exact ω.2⟩

theorem origOutcome_val_of_mem {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) {ω : G.Outcome} {v : V}
    (hv : v ∈ ω.1.carrier) :
    (origOutcome G' ω).1 = G'.toDigraph.toSCC (.orig v) := by
  dsimp only [origOutcome]
  rw [toSCC_orig_eq_iff]
  exact (Digraph.SCC.mem_carrier.mp ω.1.carrier_nonempty.some_mem).trans hv.symm

theorem origOutcome_injective {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) :
    Function.Injective (origOutcome G') := by
  intro ω₁ ω₂ h
  apply Subtype.ext
  have h1 := Digraph.SCC.mem_carrier.mp ω₁.1.carrier_nonempty.some_mem
  have h2 := Digraph.SCC.mem_carrier.mp ω₂.1.carrier_nonempty.some_mem
  have heq : (origOutcome G' ω₁).1 = (origOutcome G' ω₂).1 := congrArg Subtype.val h
  dsimp only [origOutcome] at heq
  rw [toSCC_orig_eq_iff, h1, h2] at heq
  exact heq

theorem origOutcome_ne_starOutcome {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (ω : G.Outcome) :
    origOutcome G' ω ≠ starOutcome G' := by
  intro h
  have heq : (origOutcome G' ω).1 = (starOutcome G').1 := congrArg Subtype.val h
  rw [starOutcome_val] at heq
  dsimp only [origOutcome] at heq
  exact star_not_mem_toSCC_orig G' ω.1.carrier_nonempty.some
    (Digraph.SCC.mem_carrier.mpr heq.symm)

private theorem exists_orig_mem_of_star_not_mem {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) {ω' : G'.Outcome}
    (hs : (TermExtVertex.star : TermExtVertex G) ∉ ω'.1.carrier) :
    ∃ u : V, TermExtVertex.orig u ∈ ω'.1.carrier := by
  obtain ⟨z, hz⟩ := ω'.1.carrier_nonempty
  cases z with
  | orig u => exact ⟨u, hz⟩
  | star => exact False.elim (hs hz)

/-- Inverse map sending each outcome of `G'` back to `G.Outcome ⊕ Unit`. -/
noncomputable def termExtOutcomeBwd {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) : G'.Outcome → G.Outcome ⊕ Unit := by
  classical
  exact fun ω' ↦
    if hs : (TermExtVertex.star : TermExtVertex G) ∈ ω'.1.carrier then Sum.inr ()
    else
      let u := (exists_orig_mem_of_star_not_mem G' hs).choose
      Sum.inl ⟨G.toDigraph.toSCC u, by
        rw [← isTransientSCC_orig_iff G']
        have hEq : G'.toDigraph.toSCC (.orig u) = ω'.1 :=
          (exists_orig_mem_of_star_not_mem G' hs).choose_spec
        rw [hEq]
        exact ω'.2⟩

/-- Canonical bijection `G.Outcome ⊕ Unit ≃ G'.Outcome` between original outcomes plus `v*` and
outcomes of any `GraphicalGame ι' (TermExtVertex G)`. -/
@[expose] noncomputable def termExtOutcomeEquiv {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) : G.Outcome ⊕ Unit ≃ G'.Outcome where
  toFun | .inl ω => origOutcome G' ω | .inr () => starOutcome G'
  invFun := termExtOutcomeBwd G'
  left_inv
    | .inl ω => by
      classical
      have hns : (TermExtVertex.star : TermExtVertex G) ∉ (origOutcome G' ω).1.carrier := by
        intro hs
        exact star_not_mem_toSCC_orig G' ω.1.carrier_nonempty.some hs
      simp only [termExtOutcomeBwd, dite_eq_right_of_eq_false (eq_false hns)]
      congr 1
      apply Subtype.ext
      have h1 : G'.toDigraph.toSCC (.orig (exists_orig_mem_of_star_not_mem G' hns).choose) =
          G'.toDigraph.toSCC (.orig ω.1.carrier_nonempty.some) :=
        (exists_orig_mem_of_star_not_mem G' hns).choose_spec
      exact ((toSCC_orig_eq_iff G').mp h1).trans ω.1.carrier_nonempty.some_mem
    | .inr () => by
      classical
      have hs : (TermExtVertex.star : TermExtVertex G) ∈ (starOutcome G').1.carrier := by
        rw [starOutcome_val]
        exact Digraph.SCC.mem_carrier_self _ _
      simp only [termExtOutcomeBwd, dite_eq_left_of_eq_true (eq_true hs)]
  right_inv ω' := by
    classical
    by_cases hs : (TermExtVertex.star : TermExtVertex G) ∈ ω'.1.carrier
    · simp only [termExtOutcomeBwd, dite_eq_left_of_eq_true (eq_true hs)]
      apply Subtype.ext
      rw [starOutcome_val]
      exact Digraph.SCC.mem_carrier.mp hs
    · simp only [termExtOutcomeBwd, dite_eq_right_of_eq_false (eq_false hs)]
      apply Subtype.ext
      have hcar :
          (origOutcome G' ⟨G.toDigraph.toSCC (exists_orig_mem_of_star_not_mem G' hs).choose,
            by
              rw [← isTransientSCC_orig_iff G']
              have hEq : G'.toDigraph.toSCC
                  (.orig (exists_orig_mem_of_star_not_mem G' hs).choose) = ω'.1 :=
                (exists_orig_mem_of_star_not_mem G' hs).choose_spec
              rw [hEq]
              exact ω'.2⟩).1 =
          G'.toDigraph.toSCC (.orig (exists_orig_mem_of_star_not_mem G' hs).choose) := by
        apply origOutcome_val_of_mem
        exact Digraph.SCC.mem_carrier_self G.toDigraph _
      exact hcar.trans
        (Digraph.SCC.mem_carrier.mp (exists_orig_mem_of_star_not_mem G' hs).choose_spec)

@[simp]
theorem termExtOutcomeEquiv_inl {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (ω : G.Outcome) :
    termExtOutcomeEquiv G' (Sum.inl ω) = origOutcome G' ω := rfl

@[simp]
theorem termExtOutcomeEquiv_inr {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) :
    termExtOutcomeEquiv G' (Sum.inr ()) = starOutcome G' := rfl

theorem origOutcome_not_isTerminal {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) (ω : G.Outcome) :
    ¬ (origOutcome G' ω).IsTerminal := by
  intro hsink
  rw [Outcome.isTerminal_iff] at hsink
  rcases G.outcome_isTerminal_or_isInner ω with hterm | hinner
  · rcases hdead ω hterm with ⟨v, hvEmpty, hcar⟩
    have hv_mem : v ∈ ω.1.carrier := by rw [hcar]; exact Set.mem_singleton v
    have hval := origOutcome_val_of_mem G' hv_mem
    have hmem : (TermExtVertex.orig v : TermExtVertex G) ∈ (origOutcome G' ω).1.carrier := by
      rw [hval]; rfl
    have hadj : G'.toDigraph.Adj (.orig v) .star := G'.toDigraph_adj.mpr ⟨.toStar v hvEmpty⟩
    have hstar : (TermExtVertex.star : TermExtVertex G) ∈ (origOutcome G' ω).1.carrier :=
      Digraph.SCC.IsSink.mem_carrier_of_adj hsink hmem hadj
    rw [hval] at hstar
    exact star_not_mem_toSCC_orig G' v hstar
  · rw [Outcome.isInner_iff, Digraph.SCC.isSink_iff_forall_adj] at hinner
    push Not at hinner
    rcases hinner with ⟨u, hu_mem, w, huw, hw_nmem⟩
    have hu' : (TermExtVertex.orig u : TermExtVertex G) ∈ (origOutcome G' ω).1.carrier := by
      rw [origOutcome_val_of_mem G' hu_mem]; rfl
    rw [G.toDigraph_adj] at huw
    have hadj : G'.toDigraph.Adj (.orig u) (.orig w) :=
      G'.toDigraph_adj.mpr ⟨TermExtEdge.orig huw.some⟩
    have hw' : (TermExtVertex.orig w : TermExtVertex G) ∈ (origOutcome G' ω).1.carrier :=
      Digraph.SCC.IsSink.mem_carrier_of_adj hsink hu' hadj
    rw [origOutcome_val_of_mem G' hu_mem, Digraph.SCC.mem_carrier, toSCC_orig_eq_iff] at hw'
    exact hw_nmem (hw'.trans (Digraph.SCC.mem_carrier.mp hu_mem))

theorem origOutcome_isInner {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) (ω : G.Outcome) :
    (origOutcome G' ω).IsInner :=
  Outcome.isInner_iff_not_isTerminal.mpr (origOutcome_not_isTerminal G' hdead ω)

theorem termExt_isTerminal_iff {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) (ω' : G'.Outcome) :
    ω'.IsTerminal ↔ ω' = starOutcome G' := by
  constructor
  · intro hterm
    obtain ⟨s, rfl⟩ := (termExtOutcomeEquiv G').surjective ω'
    rcases s with ω | ⟨⟩
    · exact False.elim (origOutcome_not_isTerminal G' hdead ω hterm)
    · rfl
  · rintro rfl
    exact starOutcome_isTerminal G'

theorem termExt_terminalOutcomes_eq_singleton [Finite V] {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) :
    G'.terminalOutcomes = {starOutcome G'} := by
  classical
  ext ω'
  simp only [GraphicalGame.mem_terminalOutcomes, Finset.mem_singleton]
  exact termExt_isTerminal_iff G' hdead ω'

theorem termExt_card_terminalOutcomes [Finite V] {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) :
    G'.terminalOutcomes.card = 1 := by
  rw [termExt_terminalOutcomes_eq_singleton G' hdead, Finset.card_singleton]

theorem termExt_innerOutcomes_eq_image [Finite V] {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) :
    G'.innerOutcomes =
      @Finset.image G.Outcome G'.Outcome (Classical.decEq G'.Outcome)
        (origOutcome G') (@Finset.univ G.Outcome (Fintype.ofFinite G.Outcome)) := by
  classical
  ext ω'
  simp only [GraphicalGame.mem_innerOutcomes, Outcome.isInner_iff_not_isTerminal,
    termExt_isTerminal_iff G' hdead, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hne
    obtain ⟨s, rfl⟩ := (termExtOutcomeEquiv G').surjective ω'
    rcases s with ω | ⟨⟩
    · exact ⟨ω, rfl⟩
    · exact False.elim (hne rfl)
  · rintro ⟨ω, rfl⟩
    exact origOutcome_ne_starOutcome G' ω

theorem termExt_card_innerOutcomes [Finite V] {G : GraphicalGame ι V} {ι' : Type*}
    (G' : GraphicalGame ι' (TermExtVertex G)) (hdead : AllTerminalsDeadEnd G) :
    G'.innerOutcomes.card = Nat.card G.Outcome := by
  rw [termExt_innerOutcomes_eq_image G' hdead]
  let _ : DecidableEq G'.Outcome := Classical.decEq G'.Outcome
  let _ : Fintype G.Outcome := Fintype.ofFinite G.Outcome
  rw [Finset.card_image_of_injective _ (origOutcome_injective G'), Finset.card_univ,
    Nat.card_eq_fintype_card]

end TermExtQuiver

/-! ### 2. Preference-Order Constructors on `α ⊕ Unit` -/

section SumLinearOrders

/-- Linear order on `α ⊕ Unit` placing `Unit` strictly above every element of `α`. -/
@[instance_reducible]
noncomputable def withTopSumOrder {α : Type*} [Nonempty α] (L : LinearOrder α) :
    LinearOrder (α ⊕ Unit) :=
  @LinearOrder.lift' (α ⊕ Unit) (Lex (Bool × α))
    (@Prod.Lex.instLinearOrder Bool α inferInstance L)
    (fun | .inl a => toLex (false, a) | .inr () => toLex (true, Classical.arbitrary α))
    (by
      intro x y h
      cases x <;> cases y <;> simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      · exact congrArg Sum.inl h.2
      · cases h.1
      · cases h.1
      · rfl)

theorem withTopSumOrder_lt_inr {α : Type*} [Nonempty α] (L : LinearOrder α) (a : α) :
    (withTopSumOrder L).lt (.inl a) (.inr ()) := by
  change @Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (false, a) (true, Classical.arbitrary α)
  exact Prod.Lex.left _ _ (by decide)

theorem withTopSumOrder_inl_lt_iff {α : Type*} [Nonempty α] (L : LinearOrder α)
    (a b : α) : (withTopSumOrder L).lt (.inl a) (.inl b) ↔ L.lt a b := by
  change (@Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (false, a) (false, b)) ↔ L.lt a b
  exact ⟨fun h ↦ by cases h with | left _ _ h' => cases h' | right _ h' => exact h',
    fun h ↦ Prod.Lex.right _ h⟩

/-- Linear order on `α ⊕ Unit` placing `Unit` strictly below every element of `α`. -/
@[instance_reducible]
noncomputable def withBotSumOrder {α : Type*} [Nonempty α] (L : LinearOrder α) :
    LinearOrder (α ⊕ Unit) :=
  @LinearOrder.lift' (α ⊕ Unit) (Lex (Bool × α))
    (@Prod.Lex.instLinearOrder Bool α inferInstance L)
    (fun | .inr () => toLex (false, Classical.arbitrary α) | .inl a => toLex (true, a))
    (by
      intro x y h
      cases x <;> cases y <;> simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      · exact congrArg Sum.inl h.2
      · cases h.1
      · cases h.1
      · rfl)

theorem withBotSumOrder_inr_lt {α : Type*} [Nonempty α] (L : LinearOrder α) (a : α) :
    (withBotSumOrder L).lt (.inr ()) (.inl a) := by
  change @Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (false, Classical.arbitrary α) (true, a)
  exact Prod.Lex.left _ _ (by decide)

theorem withBotSumOrder_inl_lt_iff {α : Type*} [Nonempty α] (L : LinearOrder α)
    (a b : α) : (withBotSumOrder L).lt (.inl a) (.inl b) ↔ L.lt a b := by
  change (@Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (true, a) (true, b)) ↔ L.lt a b
  exact ⟨fun h ↦ by cases h with | left _ _ h' => cases h' | right _ h' => exact h',
    fun h ↦ Prod.Lex.right _ h⟩

/-- Linear order on `α ⊕ Unit` placing `a₀` first, `()` second, and remaining `α` below. -/
@[instance_reducible]
noncomputable def promoteTopWithSecondStarOrder {α : Type*} [DecidableEq α]
    (L : LinearOrder α) (a₀ : α) : LinearOrder (α ⊕ Unit) :=
  @LinearOrder.lift' (α ⊕ Unit) (Lex (Fin 3 × α))
    (@Prod.Lex.instLinearOrder (Fin 3) α inferInstance L)
    (fun
      | .inl a => if a = a₀ then toLex (2, a₀) else toLex (0, a)
      | .inr () => toLex (1, a₀))
    (by
      intro x y h
      cases x with
      | inr ux =>
        cases y with
        | inr uy => rfl
        | inl b =>
          dsimp only at h
          split_ifs at h with hb <;> simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
          · exact False.elim (by cases h.1)
          · exact False.elim (by cases h.1)
      | inl a =>
        cases y with
        | inr uy =>
          dsimp only at h
          split_ifs at h with ha <;> simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
          · exact False.elim (by cases h.1)
          · exact False.elim (by cases h.1)
        | inl b =>
          dsimp only at h
          split_ifs at h with ha hb <;>
            simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
          · rw [ha, hb]
          · exact False.elim (by cases h.1)
          · exact False.elim (by cases h.1)
          · exact congrArg Sum.inl h.2)

theorem promoteTop_inr_lt_top {α : Type*} [DecidableEq α] (L : LinearOrder α) (a₀ : α) :
    (promoteTopWithSecondStarOrder L a₀).lt (.inr ()) (.inl a₀) := by
  change @Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (1, a₀) (if a₀ = a₀ then (2, a₀) else (0, a₀))
  split_ifs with h
  · exact Prod.Lex.left _ _ (by decide)
  · exact False.elim (h rfl)

theorem promoteTop_inl_lt_inr {α : Type*} [DecidableEq α] (L : LinearOrder α)
    {a₀ a : α} (hne : a ≠ a₀) :
    (promoteTopWithSecondStarOrder L a₀).lt (.inl a) (.inr ()) := by
  change @Prod.Lex _ _ _ (fun x y ↦ L.lt x y) (if a = a₀ then (2, a₀) else (0, a)) (1, a₀)
  split_ifs with h
  · exact False.elim (hne h)
  · exact Prod.Lex.left _ _ (by decide)

end SumLinearOrders

/-! ### 3. Strategy Restriction, Lifting, and Play Correspondence on `TermExtVertex` -/

section TermExtStrategy

universe uι uι' uV uE

variable {ι : Type uι} {ι' : Type uι'} {V : Type uV} [Quiver.{uE} V]
  {G : GraphicalGame ι V}

private def extractOrigMove {u : V} (hu : Nonempty (Σ w : V, u ⟶ w)) :
    ∀ {z : TermExtVertex G}, ((TermExtVertex.orig u : TermExtVertex G) ⟶ z) → Σ' w : V, u ⟶ w
  | _, .orig e => ⟨_, e⟩
  | _, .loop _ h => False.elim (h.elim hu.some)
  | _, .toStar _ h => False.elim (h.elim hu.some)

theorem out_orig_of_nonempty {u : V} (hu : Nonempty (Σ w : V, u ⟶ w))
    (m : Σ z : TermExtVertex G, (TermExtVertex.orig u : TermExtVertex G) ⟶ z) :
    ∃ (w : V) (e : u ⟶ w), m = ⟨.orig w, TermExtEdge.orig e⟩ := by
  rcases m with ⟨z, e⟩
  cases e with
  | orig e => exact ⟨_, e, rfl⟩
  | loop _ h => exact False.elim (h.elim hu.some)
  | toStar _ h => exact False.elim (h.elim hu.some)

/-- Restrict a strategy profile of `G'` on `TermExtVertex G` to non-terminal vertices of `G`. -/
noncomputable def restrictExtStrategy (G' : GraphicalGame ι' (TermExtVertex G))
    (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) : G.StrategyProfile :=
  fun i v ↦
    let hv' := nonempty_outgoing_orig G v.1.1
    let hp' : G'.playerOf ⟨.orig v.1.1, hv'⟩ = f i :=
      (hplayer v.1.1 v.1.2 hv').trans (congrArg f v.2)
    let m := x' (f i) ⟨⟨.orig v.1.1, hv'⟩, hp'⟩
    extractOrigMove v.1.2 m.2

private theorem extractOrigMove_fst {u : V} (hu : Nonempty (Σ w : V, u ⟶ w))
    {z : TermExtVertex G} (e : (TermExtVertex.orig u : TermExtVertex G) ⟶ z) :
    TermExtVertex.orig (extractOrigMove hu e).1 = z := by
  cases e with
  | orig _ => rfl
  | loop _ h => exact False.elim (h.elim hu.some)
  | toStar _ h => exact False.elim (h.elim hu.some)

theorem restrictExtStrategy_step
    (G' : GraphicalGame ι' (TermExtVertex G)) (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) {u : V} (hu : Nonempty (Σ w : V, u ⟶ w)) :
    G'.step x' (.orig u) = .orig (G.step (restrictExtStrategy G' f hplayer x') u) := by
  have hv' := nonempty_outgoing_orig G u
  have hp' : G'.playerOf ⟨.orig u, hv'⟩ = f (G.playerOf ⟨u, hu⟩) := hplayer u hu hv'
  rw [G'.step_eq_of_playerOf x' hv' hp', G.step_of_nonempty _ hu]
  dsimp only [restrictExtStrategy]
  exact (extractOrigMove_fst hu _).symm

private theorem play_orig_or_eq_star
    (G' : GraphicalGame ι' (TermExtVertex G)) (hinit : G'.init = .orig G.init)
    (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) (t : ℕ) :
    G'.play x' t = .orig (G.play (restrictExtStrategy G' f hplayer x') t) ∨
      G'.play x' t = .star := by
  classical
  induction t with
  | zero => exact Or.inl (by simp [hinit])
  | succ t ih =>
    rcases ih with ih | ih
    · rw [G'.play_succ, G.play_succ, ih]
      set u := G.play (restrictExtStrategy G' f hplayer x') t
      by_cases hu : Nonempty (Σ w : V, u ⟶ w)
      · exact Or.inl (restrictExtStrategy_step G' f hplayer x' hu)
      · have huEmpty : IsEmpty (Σ w : V, u ⟶ w) := not_nonempty_iff.mp hu
        rw [G.step_of_isEmpty _ huEmpty]
        have hv' := nonempty_outgoing_orig G u
        rw [G'.step_of_nonempty x' hv']
        set m := x' (G'.playerOf ⟨.orig u, hv'⟩) ⟨⟨.orig u, hv'⟩, rfl⟩
        rcases m with ⟨z, e⟩
        cases e with
        | orig e => exact False.elim (huEmpty.elim ⟨_, e⟩)
        | loop _ _ => exact Or.inl rfl
        | toStar _ _ => exact Or.inr rfl
    · rw [G'.play_succ, ih, G'.step_of_isEmpty _ (isEmpty_outgoing_star G)]
      exact Or.inr rfl

theorem normalForm_eq_orig_of_ne_star [Fintype V]
    (G' : GraphicalGame ι' (TermExtVertex G)) (hinit : G'.init = .orig G.init)
    (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) (hne : G'.normalForm x' ≠ starOutcome G') :
    G'.normalForm x' = origOutcome G' (G.normalForm (restrictExtStrategy G' f hplayer x')) := by
  have hnotStar : ∀ t : ℕ, G'.play x' t ≠ .star := by
    intro t ht
    apply hne
    apply Subtype.ext
    rw [starOutcome_val]
    exact G'.normalForm_eq_of_terminal x' (isEmpty_outgoing_star G) ht
  have hplay : ∀ t : ℕ, G'.play x' t = .orig (G.play (restrictExtStrategy G' f hplayer x') t) :=
    fun t ↦ (play_orig_or_eq_star G' hinit f hplayer x' t).resolve_right (hnotStar t)
  apply Subtype.ext
  have hle : Fintype.card V ≤ Fintype.card (TermExtVertex G) := by
    classical
    rw [Fintype.card_congr (termExtVertexEquivSum G), Fintype.card_sum, Fintype.card_unit]
    omega
  have hplay_orig := hplay (Fintype.card (TermExtVertex G))
  have hscc : (G'.normalForm x').1 =
      G'.toDigraph.toSCC
        (.orig (G.play (restrictExtStrategy G' f hplayer x') (Fintype.card V))) := by
    rw [G'.normalForm_val, hplay_orig, toSCC_orig_eq_iff]
    exact G.toSCC_play_eq_of_le (restrictExtStrategy G' f hplayer x') hle
  rw [hscc]
  symm
  exact origOutcome_val_of_mem G'
    (by rw [G.normalForm_val]; exact Digraph.SCC.mem_carrier_self G.toDigraph _)

/-- Modified strategy on `G'` that takes the self-loop at `.orig v`. -/
noncomputable def loopAtTermStrategy [DecidableEq V]
    (G' : GraphicalGame ι' (TermExtVertex G)) (x' : G'.StrategyProfile)
    (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)) (i' : ι') : G'.Strategy i' :=
  fun z ↦
    if hz : z.1.1 = .orig v then
      hz.symm ▸ (⟨.orig v, TermExtEdge.loop v hv⟩ :
        Σ' w : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ w)
    else x' i' z

theorem exists_terminal_loop_of_normalForm_eq_star [Fintype V] [DecidableEq V]
    [DecidableEq ι'] (G' : GraphicalGame ι' (TermExtVertex G)) (hinit : G'.init = .orig G.init)
    (x' : G'.StrategyProfile) (heq : G'.normalForm x' = starOutcome G') :
    ∃ (v : V) (hv : IsEmpty (Σ w : V, v ⟶ w)),
      let hv' := nonempty_outgoing_orig G v
      let i' := G'.playerOf ⟨.orig v, hv'⟩
      G'.normalForm (Function.update x' i' (loopAtTermStrategy G' x' v hv i')) =
        origOutcome G' (G.toOutcomeOfTerminal v hv) := by
  have hhit : ∃ t : ℕ, G'.play x' t = .star := by
    by_contra hno
    push Not at hno
    have hmem : G'.play x' (Fintype.card (TermExtVertex G)) ∈ (G'.normalForm x').1.carrier := by
      rw [G'.normalForm_val]
      exact Digraph.SCC.mem_carrier_self _ _
    rw [heq, starOutcome_val, toSCC_star_carrier, Set.mem_singleton_iff] at hmem
    exact hno _ hmem
  let t₀ := Nat.find hhit
  have ht₀ : G'.play x' t₀ = .star := Nat.find_spec hhit
  have hpos : 0 < t₀ := by
    by_contra h0
    have hz : t₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, G'.play_zero, hinit] at ht₀
    cases ht₀
  obtain ⟨t, ht_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [ht_succ] at ht₀
  have hprev_ne : G'.play x' t ≠ .star := by
    apply Nat.find_min hhit
    have hlt : t < t₀ := by rw [ht_succ]; exact Nat.lt_succ_self t
    exact hlt
  cases hprev : G'.play x' t with
  | star => exact False.elim (hprev_ne hprev)
  | orig v =>
    have hv' := nonempty_outgoing_orig G v
    have hstep_star : G'.step x' (.orig v) = .star := by
      rw [← hprev, ← G'.play_succ, ht₀]
    have hvEmpty : IsEmpty (Σ w : V, v ⟶ w) := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      rw [G'.step_of_nonempty x' hv'] at hstep_star
      set m := x' (G'.playerOf ⟨.orig v, hv'⟩) ⟨⟨.orig v, hv'⟩, rfl⟩
      rcases m with ⟨z, e⟩
      cases e with
      | orig _ => cases hstep_star
      | loop _ _ => cases hstep_star
      | toStar _ hvE => exact hvE.elim hne.some
    refine ⟨v, hvEmpty, ?_⟩
    set i' := G'.playerOf ⟨.orig v, hv'⟩
    set y' := loopAtTermStrategy G' x' v hvEmpty i'
    have hstep_ne : ∀ z : TermExtVertex G, z ≠ .orig v →
        G'.step (Function.update x' i' y') z = G'.step x' z := by
      intro z hz
      by_cases hzn : Nonempty (Σ w : TermExtVertex G, z ⟶ w)
      · by_cases hown : G'.playerOf ⟨z, hzn⟩ = i'
        · rw [G'.step_eq_of_playerOf _ hzn hown, G'.step_eq_of_playerOf _ hzn hown,
            Function.update_self]
          dsimp only [y', loopAtTermStrategy]
          rw [dite_eq_right_of_eq_false (eq_false hz)]
        · rw [G'.step_of_nonempty _ hzn, G'.step_of_nonempty _ hzn, Function.update_of_ne hown]
      · rw [not_nonempty_iff] at hzn
        rw [G'.step_of_isEmpty _ hzn, G'.step_of_isEmpty _ hzn]
    have hstep_v : G'.step (Function.update x' i' y') (.orig v) = .orig v := by
      rw [G'.step_eq_of_playerOf _ hv' rfl, Function.update_self]
      dsimp only [y', loopAtTermStrategy]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hplay_prefix : ∀ s ≤ t,
        G'.play (Function.update x' i' y') s = G'.play x' s := by
      intro s hs
      induction s with
      | zero => simp
      | succ s ihs =>
        have hlt : s < t := hs
        have hne_orig : G'.play x' s ≠ .orig v := by
          intro hvs
          have hstep1 : G'.play x' (s + 1) = .star := by
            rw [G'.play_succ, hvs, hstep_star]
          have hlt2 : s + 1 < t₀ := by rw [ht_succ]; exact Nat.succ_lt_succ hlt
          exact Nat.find_min hhit hlt2 hstep1
        rw [G'.play_succ, G'.play_succ, ihs (Nat.le_of_lt hlt)]
        exact hstep_ne _ hne_orig
    have hplay_t : G'.play (Function.update x' i' y') t = .orig v :=
      (hplay_prefix t (le_refl t)).trans hprev
    have hplay_ge : ∀ k : ℕ, G'.play (Function.update x' i' y') (t + k) = .orig v := by
      intro k
      induction k with
      | zero => simpa using hplay_t
      | succ k ihk =>
        rw [Nat.add_succ, G'.play_succ, ihk, hstep_v]
    apply Subtype.ext
    rw [G'.normalForm_val,
      ← G'.toSCC_play_eq_of_le (Function.update x' i' y') (Nat.le_add_left _ t),
      hplay_ge (Fintype.card (TermExtVertex G))]
    symm
    exact origOutcome_val_of_mem G'
      (by rw [G.toOutcomeOfTerminal_val]; exact Digraph.SCC.mem_carrier_self G.toDigraph v)

/-- Lift a strategy `y : G.Strategy i` to `G'`, choosing self-loops at dead-end vertices. -/
noncomputable def liftExtStrategy
    (G' : GraphicalGame ι' (TermExtVertex G)) (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (i : ι) (y : G.Strategy i) : G'.Strategy (f i)
  | ⟨⟨.star, hne⟩, _⟩ => False.elim ((isEmpty_outgoing_star G).elim hne.some)
  | ⟨⟨.orig v, _⟩, hp⟩ => by
    classical
    exact if hv : Nonempty (Σ w : V, v ⟶ w) then
      have hpeq : G.playerOf ⟨v, hv⟩ = i :=
        f.injective ((hplayer v hv _).symm.trans hp)
      let m := y ⟨⟨v, hv⟩, hpeq⟩
      ⟨.orig m.1, TermExtEdge.orig m.2⟩
    else
      ⟨.orig v, TermExtEdge.loop v (not_nonempty_iff.mp hv)⟩

private theorem restrictExtStrategy_update_lift [DecidableEq ι] [DecidableEq ι']
    (G' : GraphicalGame ι' (TermExtVertex G)) (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) (i : ι) (y : G.Strategy i) :
    restrictExtStrategy G' f hplayer
        (Function.update x' (f i) (liftExtStrategy G' f hplayer i y)) =
      Function.update (restrictExtStrategy G' f hplayer x') i y := by
  funext j v
  by_cases hj : j = i
  · subst hj
    dsimp only [restrictExtStrategy]
    rw [Function.update_self (f := x'),
      Function.update_self (f := restrictExtStrategy G' f hplayer x')]
    unfold liftExtStrategy
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true v.1.2)]
    rfl
  · have hne : f j ≠ f i := fun h ↦ hj (f.injective h)
    rw [Function.update_of_ne hj]
    dsimp only [restrictExtStrategy]
    rw [Function.update_of_ne hne]

theorem normalForm_update_lift_eq_or_star [Fintype V] [DecidableEq ι]
    [DecidableEq ι'] (G' : GraphicalGame ι' (TermExtVertex G)) (hinit : G'.init = .orig G.init)
    (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    (x' : G'.StrategyProfile) (i : ι) (y : G.Strategy i) :
    G'.normalForm (Function.update x' (f i) (liftExtStrategy G' f hplayer i y)) =
        starOutcome G' ∨
      G'.normalForm (Function.update x' (f i) (liftExtStrategy G' f hplayer i y)) =
        origOutcome G'
          (G.normalForm (Function.update (restrictExtStrategy G' f hplayer x') i y)) := by
  by_cases hstar :
      G'.normalForm (Function.update x' (f i) (liftExtStrategy G' f hplayer i y)) = starOutcome G'
  · exact Or.inl hstar
  · right
    rw [normalForm_eq_orig_of_ne_star G' hinit f hplayer _ hstar,
      restrictExtStrategy_update_lift]

theorem normalForm_update_lift_ne_star_of_owns_terminals [Fintype V]
    [DecidableEq ι'] (G' : GraphicalGame ι' (TermExtVertex G))
    (hinit : G'.init = .orig G.init) (f : ι ↪ ι')
    (hplayer : ∀ (v : V) (hv : Nonempty (Σ w : V, v ⟶ w))
      (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
      G'.playerOf ⟨.orig v, hv'⟩ = f (G.playerOf ⟨v, hv⟩))
    {i : ι}
    (hown : ∀ (v : V), IsEmpty (Σ w : V, v ⟶ w) →
      ∀ (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
        G'.playerOf ⟨.orig v, hv'⟩ = f i)
    (x' : G'.StrategyProfile) (y : G.Strategy i) :
    G'.normalForm (Function.update x' (f i) (liftExtStrategy G' f hplayer i y)) ≠
      starOutcome G' := by
  classical
  set z' := Function.update x' (f i) (liftExtStrategy G' f hplayer i y)
  have hnotStar : ∀ t : ℕ, G'.play z' t ≠ .star := by
    intro t
    induction t with
    | zero => simp [hinit]
    | succ t iht =>
      rw [G'.play_succ]
      cases hpt : G'.play z' t with
      | star => exact False.elim (iht hpt)
      | orig v =>
        have hv' := nonempty_outgoing_orig G v
        by_cases hv : Nonempty (Σ w : V, v ⟶ w)
        · rw [G'.step_of_nonempty z' hv']
          set m := z' (G'.playerOf ⟨.orig v, hv'⟩) ⟨⟨.orig v, hv'⟩, rfl⟩
          rcases out_orig_of_nonempty hv ⟨m.1, m.2⟩ with ⟨w, _, hme⟩
          have h1 : m.1 = .orig w := congrArg Sigma.fst hme
          rw [h1]
          intro h; cases h
        · have hvEmpty : IsEmpty (Σ w : V, v ⟶ w) := not_nonempty_iff.mp hv
          have hpv : G'.playerOf ⟨.orig v, hv'⟩ = f i := hown v hvEmpty hv'
          rw [G'.step_eq_of_playerOf z' hv' hpv]
          dsimp only [z']
          rw [Function.update_self]
          dsimp only [liftExtStrategy]
          rw [dite_eq_right_of_eq_false (eq_false hv)]
          intro h; cases h
  intro heq
  have hmem : G'.play z' (Fintype.card (TermExtVertex G)) ∈ (G'.normalForm z').1.carrier := by
    rw [G'.normalForm_val]
    exact Digraph.SCC.mem_carrier_self _ _
  rw [heq, starOutcome_val, toSCC_star_carrier, Set.mem_singleton_iff] at hmem
  exact hnotStar _ hmem

end TermExtStrategy

/-! ### 4. Section 6 Construction: Rank Vector `(0, …, 0, 1)` and `mainGame` Specialization -/

section Section6Construction

universe uι uV uE

variable {ι : Type uι} {V : Type uV} [Quiver.{uE} V]

/-- Section 6 (`main.tex:1074-1100`) unique-terminal extension `Γ'` of `G`: every dead-end
terminal `v ∈ G.terminals` gets a self-loop `l_v` and an exit move `v → v*`, and all `v ∈ V_T`
are controlled by the single distinguished player `i₀`. -/
@[expose] noncomputable def sec6Game (G : GraphicalGame ι V) (i₀ : ι) :
    GraphicalGame ι (TermExtVertex G) where
  playerOf
    | ⟨.star, hne⟩ => False.elim ((isEmpty_outgoing_star G).elim hne.some)
    | ⟨.orig v, _⟩ => by
      classical exact if hv : Nonempty (Σ w : V, v ⟶ w) then G.playerOf ⟨v, hv⟩ else i₀
  init := .orig G.init

@[simp]
theorem sec6Game_init (G : GraphicalGame ι V) (i₀ : ι) :
    (sec6Game G i₀).init = .orig G.init := rfl

private theorem sec6Game_playerOf_orig_nonempty (G : GraphicalGame ι V) (i₀ : ι) (v : V)
    (hv : Nonempty (Σ w : V, v ⟶ w))
    (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)) :
    (sec6Game G i₀).playerOf ⟨.orig v, hv'⟩ = G.playerOf ⟨v, hv⟩ := by
  classical exact dite_eq_left_of_eq_true (eq_true hv)

private theorem sec6Game_playerOf_orig_isEmpty (G : GraphicalGame ι V) (i₀ : ι) (v : V)
    (hv : IsEmpty (Σ w : V, v ⟶ w))
    (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)) :
    (sec6Game G i₀).playerOf ⟨.orig v, hv'⟩ = i₀ := by
  classical exact dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr hv))

/-- Preference profile of Section 6 (`main.tex:1089-1091`): `v*` is the worst outcome for `i₀`
and the best outcome for every `i ≠ i₀`, while all original outcomes preserve `pref i`. -/
@[instance_reducible]
noncomputable def sec6Pref [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (pref : ι → LinearOrder G.Outcome) (i : ι) : LinearOrder (sec6Game G i₀).Outcome :=
  have _ : Nonempty G.Outcome :=
    let ⟨ω, _⟩ := G.exists_terminalOutcome
    ⟨ω⟩
  let L := if i = i₀ then withBotSumOrder (pref i) else withTopSumOrder (pref i)
  transferLinearOrder (termExtOutcomeEquiv (sec6Game G i₀)).symm L

theorem sec6Pref_orig_lt_orig [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (pref : ι → LinearOrder G.Outcome) (i : ι) (ω₁ ω₂ : G.Outcome) :
    (sec6Pref G i₀ pref i).lt (origOutcome (sec6Game G i₀) ω₁)
        (origOutcome (sec6Game G i₀) ω₂) ↔
      (pref i).lt ω₁ ω₂ := by
  let _ : Nonempty G.Outcome := ⟨ω₁⟩
  unfold sec6Pref
  rw [transferLinearOrder_lt_iff]
  have heq : ∀ ω, (termExtOutcomeEquiv (sec6Game G i₀)).symm (origOutcome (sec6Game G i₀) ω) =
      Sum.inl ω := fun ω ↦ (termExtOutcomeEquiv (sec6Game G i₀)).symm_apply_apply (.inl ω)
  rw [heq ω₁, heq ω₂]
  by_cases h : i = i₀
  · rw [show (if i = i₀ then withBotSumOrder (pref i) else withTopSumOrder (pref i)) =
        withBotSumOrder (pref i) by simp [h]]
    exact withBotSumOrder_inl_lt_iff (pref i) ω₁ ω₂
  · rw [show (if i = i₀ then withBotSumOrder (pref i) else withTopSumOrder (pref i)) =
        withTopSumOrder (pref i) by simp [h]]
    exact withTopSumOrder_inl_lt_iff (pref i) ω₁ ω₂

theorem sec6Pref_star_lt_orig_self [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (pref : ι → LinearOrder G.Outcome) (ω : G.Outcome) :
    (sec6Pref G i₀ pref i₀).lt (starOutcome (sec6Game G i₀))
      (origOutcome (sec6Game G i₀) ω) := by
  let _ : Nonempty G.Outcome := ⟨ω⟩
  unfold sec6Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec6Game G i₀)).symm (starOutcome (sec6Game G i₀)) =
      Sum.inr () := (termExtOutcomeEquiv (sec6Game G i₀)).symm_apply_apply (.inr ())
  have h2 : (termExtOutcomeEquiv (sec6Game G i₀)).symm (origOutcome (sec6Game G i₀) ω) =
      Sum.inl ω := (termExtOutcomeEquiv (sec6Game G i₀)).symm_apply_apply (.inl ω)
  rw [h1, h2]
  rw [show (if i₀ = i₀ then withBotSumOrder (pref i₀) else withTopSumOrder (pref i₀)) =
      withBotSumOrder (pref i₀) by simp]
  exact withBotSumOrder_inr_lt (pref i₀) ω

theorem sec6Pref_orig_lt_star_ne [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (pref : ι → LinearOrder G.Outcome) {i : ι} (hne : i ≠ i₀) (ω : G.Outcome) :
    (sec6Pref G i₀ pref i).lt (origOutcome (sec6Game G i₀) ω)
      (starOutcome (sec6Game G i₀)) := by
  let _ : Nonempty G.Outcome := ⟨ω⟩
  unfold sec6Pref
  rw [transferLinearOrder_lt_iff]
  have h1 : (termExtOutcomeEquiv (sec6Game G i₀)).symm (origOutcome (sec6Game G i₀) ω) =
      Sum.inl ω := (termExtOutcomeEquiv (sec6Game G i₀)).symm_apply_apply (.inl ω)
  have h2 : (termExtOutcomeEquiv (sec6Game G i₀)).symm (starOutcome (sec6Game G i₀)) =
      Sum.inr () := (termExtOutcomeEquiv (sec6Game G i₀)).symm_apply_apply (.inr ())
  rw [h1, h2]
  rw [show (if i = i₀ then withBotSumOrder (pref i) else withTopSumOrder (pref i)) =
      withTopSumOrder (pref i) by simp [hne]]
  exact withTopSumOrder_lt_inr (pref i) ω

/-- `sec6Game G i₀` has a unique terminal outcome `v*` whenever every terminal outcome of `G` is
a dead-end vertex. -/
theorem sec6Game_terminalOutcomes_card [Finite V] (G : GraphicalGame ι V) (i₀ : ι)
    (hdead : AllTerminalsDeadEnd G) :
    (sec6Game G i₀).terminalOutcomes.card = 1 :=
  termExt_card_terminalOutcomes (sec6Game G i₀) hdead

/-- `sec6Game G i₀` has `|G.Outcome|` non-terminal (inner) outcomes. -/
theorem sec6Game_innerOutcomes_card [Finite V] (G : GraphicalGame ι V) (i₀ : ι)
    (hdead : AllTerminalsDeadEnd G) :
    (sec6Game G i₀).innerOutcomes.card = Nat.card G.Outcome :=
  termExt_card_innerOutcomes (sec6Game G i₀) hdead

/-- In `sec6Game G i₀`, player `i₀` has rank `1`. -/
theorem sec6Game_playerRank_self [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (hdead : AllTerminalsDeadEnd G) (pref : ι → LinearOrder G.Outcome) :
    (sec6Game G i₀).playerRank (sec6Pref G i₀ pref) i₀ = 1 := by
  classical
  rw [GraphicalGame.playerRank_eq_card_filter]
  have hfilter : ((sec6Game G i₀).terminalOutcomes.filter fun a ↦
      ∃ c ∈ (sec6Game G i₀).innerOutcomes, (sec6Pref G i₀ pref i₀).lt a c) =
      {starOutcome (sec6Game G i₀)} := by
    rw [termExt_terminalOutcomes_eq_singleton (sec6Game G i₀) hdead]
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl
      obtain ⟨ω₀, _⟩ := G.exists_terminalOutcome
      refine ⟨rfl, origOutcome (sec6Game G i₀) ω₀, ?_, sec6Pref_star_lt_orig_self G i₀ pref ω₀⟩
      rw [GraphicalGame.mem_innerOutcomes]
      exact origOutcome_isInner (sec6Game G i₀) hdead ω₀
  rw [hfilter, Finset.card_singleton]

/-- In `sec6Game G i₀`, every player `i ≠ i₀` has rank `0`. -/
theorem sec6Game_playerRank_ne [Finite V] [DecidableEq ι] (G : GraphicalGame ι V) (i₀ : ι)
    (hdead : AllTerminalsDeadEnd G) (pref : ι → LinearOrder G.Outcome) {i : ι} (hne : i ≠ i₀) :
    (sec6Game G i₀).playerRank (sec6Pref G i₀ pref) i = 0 := by
  classical
  rw [GraphicalGame.playerRank_eq_card_filter]
  have hfilter : ((sec6Game G i₀).terminalOutcomes.filter fun a ↦
      ∃ c ∈ (sec6Game G i₀).innerOutcomes, (sec6Pref G i₀ pref i).lt a c) = ∅ := by
    rw [termExt_terminalOutcomes_eq_singleton (sec6Game G i₀) hdead]
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl ⟨c, hc, hlt⟩
    rw [termExt_innerOutcomes_eq_image (sec6Game G i₀) hdead] at hc
    rw [@Finset.mem_image _ _ (Classical.decEq _)] at hc
    rcases hc with ⟨ω, _, rfl⟩
    exact @lt_asymm _ (sec6Pref G i₀ pref i).toPreorder _ _ hlt
      (sec6Pref_orig_lt_star_ne G i₀ pref hne ω)
  rw [hfilter, Finset.card_empty]

/-- **Section 6 Main Theorem**: if `(G.normalForm, pref)` is NE-free, then
`(sec6Game G i₀, sec6Pref G i₀ pref)` is NE-free. -/
theorem sec6Game_ne_free [Fintype V] [DecidableEq ι] (G : GraphicalGame ι V)
    (i₀ : ι) (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (sec6Game G i₀).StrategyProfile,
      ¬ IsNashEquilibriumPref (sec6Game G i₀).normalForm (sec6Pref G i₀ pref) x' := by
  let _ : DecidableEq V := Classical.decEq V
  intro x' hx'
  rw [isNashEquilibriumPref_iff] at hx'
  by_cases hstar : (sec6Game G i₀).normalForm x' = starOutcome (sec6Game G i₀)
  · obtain ⟨v, hv, hnf⟩ :=
      exists_terminal_loop_of_normalForm_eq_star (sec6Game G i₀) (sec6Game_init G i₀) x' hstar
    dsimp only at hnf
    have hv' := nonempty_outgoing_orig G v
    have hp : (sec6Game G i₀).playerOf ⟨.orig v, hv'⟩ = i₀ :=
      sec6Game_playerOf_orig_isEmpty G i₀ v hv hv'
    set y' := loopAtTermStrategy (sec6Game G i₀) x' v hv i₀
    have hnf' : (sec6Game G i₀).normalForm (Function.update x' i₀ y') =
        origOutcome (sec6Game G i₀) (G.toOutcomeOfTerminal v hv) := by
      have hupd : ∀ (p : ι) (_ : p = i₀),
          Function.update x' p (loopAtTermStrategy (sec6Game G i₀) x' v hv p) =
            Function.update x' i₀ y' := by
        rintro p rfl; rfl
      rw [← hupd _ hp]
      exact hnf
    have hle := hx' i₀ y'
    rw [hstar, hnf'] at hle
    exact (@not_le_of_gt _ (sec6Pref G i₀ pref i₀).toPreorder _ _
      (sec6Pref_star_lt_orig_self G i₀ pref (G.toOutcomeOfTerminal v hv))) hle
  · have hx_eq :=
      normalForm_eq_orig_of_ne_star (sec6Game G i₀) (sec6Game_init G i₀) (Embedding.refl ι)
        (sec6Game_playerOf_orig_nonempty G i₀) x' hstar
    set x := restrictExtStrategy (sec6Game G i₀) (Embedding.refl ι)
      (sec6Game_playerOf_orig_nonempty G i₀) x'
    have hnx := hne x
    rw [isNashEquilibriumPref_iff] at hnx
    push Not at hnx
    rcases hnx with ⟨i, y, hlt⟩
    set y' := liftExtStrategy (sec6Game G i₀) (Embedding.refl ι)
      (sec6Game_playerOf_orig_nonempty G i₀) i y
    have hle := hx' ((Embedding.refl ι) i) y'
    rw [hx_eq] at hle
    by_cases hi : i = i₀
    · have hown : ∀ (v : V), IsEmpty (Σ w : V, v ⟶ w) →
          ∀ (hv' : Nonempty (Σ z : TermExtVertex G, (TermExtVertex.orig v : TermExtVertex G) ⟶ z)),
            (sec6Game G i₀).playerOf ⟨.orig v, hv'⟩ = (Embedding.refl ι) i :=
        fun v hv hv' ↦ (sec6Game_playerOf_orig_isEmpty G i₀ v hv hv').trans hi.symm
      have hne_star := normalForm_update_lift_ne_star_of_owns_terminals (sec6Game G i₀)
        (sec6Game_init G i₀) (Embedding.refl ι) (sec6Game_playerOf_orig_nonempty G i₀)
        hown x' y
      have hupd_eq :=
        (normalForm_update_lift_eq_or_star (sec6Game G i₀) (sec6Game_init G i₀)
          (Embedding.refl ι) (sec6Game_playerOf_orig_nonempty G i₀) x' i y).resolve_left hne_star
      rw [hupd_eq] at hle
      have hlt' := (sec6Pref_orig_lt_orig G i₀ pref i (G.normalForm x)
        (G.normalForm (Function.update x i y))).mpr hlt
      exact (@not_le_of_gt _ (sec6Pref G i₀ pref i).toPreorder _ _ hlt') hle
    · rcases normalForm_update_lift_eq_or_star (sec6Game G i₀) (sec6Game_init G i₀)
          (Embedding.refl ι) (sec6Game_playerOf_orig_nonempty G i₀) x' i y with hst | horig
      · rw [hst] at hle
        exact (@not_le_of_gt _ (sec6Pref G i₀ pref i).toPreorder _ _
          (sec6Pref_orig_lt_star_ne G i₀ pref hi (G.normalForm x))) hle
      · rw [horig] at hle
        have hlt' := (sec6Pref_orig_lt_orig G i₀ pref i (G.normalForm x)
          (G.normalForm (Function.update x i y))).mpr hlt
        exact (@not_le_of_gt _ (sec6Pref G i₀ pref i).toPreorder _ _ hlt') hle

/-- Real-payoff form of `sec6Game_ne_free`. -/
theorem sec6Game_payoff_ne_free [Fintype V] [DecidableEq ι]
    (G : GraphicalGame ι V) (i₀ : ι) (pref : ι → LinearOrder G.Outcome)
    (hne : ∀ x : G.StrategyProfile, ¬ IsNashEquilibriumPref G.normalForm pref x) :
    ∀ x' : (sec6Game G i₀).StrategyProfile,
      ¬ IsNashEquilibrium (fun i z ↦
        let _ : Fintype (sec6Game G i₀).Outcome := Fintype.ofFinite _
        prefUtility (sec6Pref G i₀ pref) i ((sec6Game G i₀).normalForm z)) x' := by
  classical
  let _ : Fintype (sec6Game G i₀).Outcome := Fintype.ofFinite _
  intro x' hx'
  exact sec6Game_ne_free G i₀ pref hne x'
    (isNashEquilibriumPref_iff_isNashEquilibrium.mpr hx')

private theorem main_reach_fixed_of_terminal {x y : MainVertex}
    (h : ReflTransGen mainGame.toDigraph.Adj x y) :
    (x = .a1 → y = .a1) ∧ (x = .a2 → y = .a2) := by
  induction h with
  | refl => exact ⟨id, id⟩
  | tail _ hs ih =>
    rw [mainGame.toDigraph_adj] at hs
    rcases hs with ⟨⟨hs⟩⟩
    constructor
    · intro hx
      have h1 := ih.1 hx
      subst h1
      cases ‹MainVertex› <;> cases hs
    · intro hx
      have h1 := ih.2 hx
      subst h1
      cases ‹MainVertex› <;> cases hs

private theorem main_reach_a1_or_a2 (v : MainVertex) :
    ReflTransGen mainGame.toDigraph.Adj v .a1 ∨
      ReflTransGen mainGame.toDigraph.Adj v .a2 := by
  have h2a1 : ReflTransGen mainGame.toDigraph.Adj .v2 .a1 :=
    .single (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩)
  have h3a2 : ReflTransGen mainGame.toDigraph.Adj .v3 .a2 :=
    .single (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩)
  have hv1 : ReflTransGen mainGame.toDigraph.Adj .v1 .a1 :=
    .head (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩) h2a1
  have hu1 : ReflTransGen mainGame.toDigraph.Adj .u1 .a1 :=
    .head (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩) hv1
  have hu2 : ReflTransGen mainGame.toDigraph.Adj .u2 .a1 :=
    .head (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩) hu1
  have hu3 : ReflTransGen mainGame.toDigraph.Adj .u3 .a1 :=
    .head (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩) hv1
  cases v with
  | a1 => exact Or.inl .refl
  | a2 => exact Or.inr .refl
  | v2 => exact Or.inl h2a1
  | v3 => exact Or.inr h3a2
  | v1 => exact Or.inl hv1
  | u1 => exact Or.inl hu1
  | u2 => exact Or.inl hu2
  | u3 => exact Or.inl hu3
  | s1 => exact Or.inl (.head (mainGame.toDigraph_adj.mpr ⟨PLift.up (by decide)⟩) h2a1)

/-- `mainGame` satisfies `AllTerminalsDeadEnd` (its only terminal outcomes are
`{a1}` and `{a2}`). -/
theorem allTerminalsDeadEnd_mainGame : AllTerminalsDeadEnd mainGame := by
  intro ω hterm
  obtain ⟨v, hv⟩ := ω.1.carrier_nonempty
  have hsink : ω.1.IsSink := Outcome.isTerminal_iff.mp hterm
  rcases main_reach_a1_or_a2 v with h1 | h2
  · have ha1 : MainVertex.a1 ∈ ω.1.carrier :=
      Digraph.SCC.IsSink.mem_carrier_of_reflTransGen hsink hv h1
    have hreach : ReflTransGen mainGame.toDigraph.Adj .a1 v :=
      (Digraph.SCC.reflTransGen_of_mem_carrier ha1 hv)
    have hva1 : v = .a1 := (main_reach_fixed_of_terminal hreach).1 rfl
    subst hva1
    refine ⟨.a1, ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> cases hw⟩, ?_⟩
    ext z
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hr := Digraph.SCC.reflTransGen_of_mem_carrier ha1 hz
      exact (main_reach_fixed_of_terminal hr).1 rfl
    · rintro rfl; exact ha1
  · have ha2 : MainVertex.a2 ∈ ω.1.carrier :=
      Digraph.SCC.IsSink.mem_carrier_of_reflTransGen hsink hv h2
    have hreach : ReflTransGen mainGame.toDigraph.Adj .a2 v :=
      (Digraph.SCC.reflTransGen_of_mem_carrier ha2 hv)
    have hva2 : v = .a2 := (main_reach_fixed_of_terminal hreach).2 rfl
    subst hva2
    refine ⟨.a2, ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> cases hw⟩, ?_⟩
    ext z
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hr := Digraph.SCC.reflTransGen_of_mem_carrier ha2 hz
      exact (main_reach_fixed_of_terminal hr).2 rfl
    · rintro rfl; exact ha2

/-- Section 6 specialization to `mainGame` (`main.tex:1078-1100`): three-player DG game obtained
from `mainGame` by assigning `a1, a2` to player `2` (player `3` in 1-based numbering) with
self-loops and edges to `v*`. -/
noncomputable abbrev sec6MainGame :
    GraphicalGame (Fin 3) (TermExtVertex mainGame) :=
  sec6Game mainGame 2

/-- Preference profile of `sec6MainGame` (`v*` worst for player `2`, best for players `0, 1`). -/
noncomputable abbrev sec6MainPref : Fin 3 → LinearOrder sec6MainGame.Outcome :=
  sec6Pref mainGame 2 mainPref

theorem sec6MainGame_terminalOutcomes_card : sec6MainGame.terminalOutcomes.card = 1 :=
  sec6Game_terminalOutcomes_card mainGame 2 allTerminalsDeadEnd_mainGame

theorem sec6MainGame_innerOutcomes_card : sec6MainGame.innerOutcomes.card = 5 := by
  rw [sec6Game_innerOutcomes_card mainGame 2 allTerminalsDeadEnd_mainGame,
    Nat.card_congr mainOutcomeEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_congr mainOutcomeEquivFin, Fintype.card_fin]

theorem sec6MainGame_playerRank_vec :
    sec6MainGame.playerRank sec6MainPref 0 = 0 ∧
    sec6MainGame.playerRank sec6MainPref 1 = 0 ∧
    sec6MainGame.playerRank sec6MainPref 2 = 1 :=
  ⟨sec6Game_playerRank_ne mainGame 2 allTerminalsDeadEnd_mainGame mainPref (by decide),
   sec6Game_playerRank_ne mainGame 2 allTerminalsDeadEnd_mainGame mainPref (by decide),
   sec6Game_playerRank_self mainGame 2 allTerminalsDeadEnd_mainGame mainPref⟩

theorem sec6MainGame_ne_free :
    ∀ x' : sec6MainGame.StrategyProfile,
      ¬ IsNashEquilibriumPref sec6MainGame.normalForm sec6MainPref x' :=
  sec6Game_ne_free mainGame 2 mainPref mainGame_ne_free

theorem sec6MainGame_payoff_ne_free :
    ∀ x' : sec6MainGame.StrategyProfile,
      ¬ IsNashEquilibrium (fun i z ↦
        let _ : Fintype sec6MainGame.Outcome := Fintype.ofFinite _
        prefUtility sec6MainPref i (sec6MainGame.normalForm z)) x' :=
  sec6Game_payoff_ne_free mainGame 2 mainPref mainGame_ne_free

theorem not_conditionC22_sec6MainGame : ¬ sec6MainGame.ConditionC22 sec6MainPref :=
  not_conditionC22_of_card_terminalOutcomes_le_one
    (sec6MainGame_terminalOutcomes_card.le) sec6MainPref

/-- Lifted baseline profile `sec6MainNEZero` in `sec6MainGame`: agrees with `(0, 0, 0)` on all
non-terminal positions and loops at `a1, a2`. -/
noncomputable def sec6MainNEZero : sec6MainGame.StrategyProfile := fun i ↦
  liftExtStrategy sec6MainGame (Embedding.refl (Fin 3))
    (sec6Game_playerOf_orig_nonempty mainGame 2) i
    (mainStratEquiv.symm (0, 0, 0) i)

private theorem mainEval_update_zero_isInner_loc (i : Fin 3) (y : mainGame.Strategy i) :
    (mainGame.normalForm (Function.update (mainStratEquiv.symm (0, 0, 0)) i y)).IsInner := by
  have hres : ∃ m : MainOutcome,
      mainGame.normalForm (Function.update (mainStratEquiv.symm (0, 0, 0)) i y) =
        mainOutcomeEquiv m ∧ (m = .c1 ∨ m = .c2 ∨ m = .c3) := by
    refine ⟨mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) i y)), ?_, ?_⟩
    · rw [← mainGame_normalForm_eq]; simp
    · fin_cases i
      · revert y
        change ∀ y0 : mainGame.Strategy 0,
          mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 0 y0)) =
              .c1 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 0 y0)) =
              .c2 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 0 y0)) =
              .c3
        intro y0
        rw [mainStratEquiv_update_0, mainStratEquiv.apply_symm_apply]
        have h0 : ∀ q : Fin 12,
            mainEval (q, 0, 0) = .c1 ∨ mainEval (q, 0, 0) = .c2 ∨ mainEval (q, 0, 0) = .c3 := by
          decide
        exact h0 _
      · revert y
        change ∀ y1 : mainGame.Strategy 1,
          mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 1 y1)) =
              .c1 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 1 y1)) =
              .c2 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 1 y1)) =
              .c3
        intro y1
        rw [mainStratEquiv_update_1, mainStratEquiv.apply_symm_apply]
        have h1 : ∀ q : Fin 4,
            mainEval (0, q, 0) = .c1 ∨ mainEval (0, q, 0) = .c2 ∨ mainEval (0, q, 0) = .c3 := by
          decide
        exact h1 _
      · revert y
        change ∀ y2 : mainGame.Strategy 2,
          mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 2 y2)) =
              .c1 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 2 y2)) =
              .c2 ∨
            mainEval (mainStratEquiv (Function.update (mainStratEquiv.symm (0, 0, 0)) 2 y2)) =
              .c3
        intro y2
        rw [mainStratEquiv_update_2, mainStratEquiv.apply_symm_apply]
        have h2 : ∀ q : Fin 4,
            mainEval (0, 0, q) = .c1 ∨ mainEval (0, 0, q) = .c2 ∨ mainEval (0, 0, q) = .c3 := by
          decide
        exact h2 _
  rcases hres with ⟨m, heq, hm⟩
  rw [heq, mainOutcome_isInner_iff]
  exact hm

private theorem sec6MainGame_update_ne_zero_ne_star (i : Fin 3)
    (y' : sec6MainGame.Strategy i) :
    sec6MainGame.normalForm (Function.update sec6MainNEZero i y') ≠
      starOutcome sec6MainGame := by
  set z' := Function.update sec6MainNEZero i y'
  set z := restrictExtStrategy sec6MainGame (Embedding.refl (Fin 3))
    (fun v hv hv' ↦ sec6Game_playerOf_orig_nonempty mainGame 2 v hv hv') z'
  have hz_upd : ∃ y : mainGame.Strategy i,
      z = Function.update (mainStratEquiv.symm (0, 0, 0)) i y := by
    refine ⟨fun v ↦
      extractOrigMove v.1.2
        (y' ⟨⟨.orig v.1.1, nonempty_outgoing_orig mainGame v.1.1⟩,
          (sec6Game_playerOf_orig_nonempty mainGame 2 v.1.1 v.1.2 _).trans v.2⟩).2, ?_⟩
    funext j v
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      dsimp only [z, restrictExtStrategy, z']
      change extractOrigMove v.1.2
        ((Function.update sec6MainNEZero j y') j ⟨⟨TermExtVertex.orig v.1.1, _⟩, _⟩).2 = _
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      dsimp only [z, restrictExtStrategy, z']
      change extractOrigMove v.1.2
        ((Function.update sec6MainNEZero i y') j ⟨⟨TermExtVertex.orig v.1.1, _⟩, _⟩).2 = _
      rw [Function.update_of_ne hj]
      unfold sec6MainNEZero liftExtStrategy
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true v.1.2)]
      rfl
  rcases hz_upd with ⟨y, hzy⟩
  have hinner : (mainGame.normalForm z).IsInner := by
    rw [hzy]
    exact mainEval_update_zero_isInner_loc i y
  have hno_hit : ∀ t : ℕ, mainGame.play z t ≠ .a1 ∧ mainGame.play z t ≠ .a2 := by
    intro t
    constructor <;>
    · intro ht
      have hterm : (mainGame.normalForm z).IsTerminal := by
        have hval := mainGame.normalForm_eq_of_terminal z
          ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> cases hw⟩ ht
        rw [Outcome.isTerminal_iff, hval]
        first
        | exact mainGame.isSink_toSCC_of_isEmpty .a1 ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> cases hw⟩
        | exact mainGame.isSink_toSCC_of_isEmpty .a2 ⟨fun ⟨w, ⟨hw⟩⟩ ↦ by cases w <;> cases hw⟩
      exact (Outcome.isInner_iff_not_isTerminal.mp hinner) hterm
  have hplay : ∀ t : ℕ, sec6MainGame.play z' t = .orig (mainGame.play z t) := by
    intro t
    induction t with
    | zero => simp [sec6Game_init]
    | succ t iht =>
      rw [sec6MainGame.play_succ, mainGame.play_succ, iht]
      have hne1 := (hno_hit t).1
      have hne2 := (hno_hit t).2
      have hu : Nonempty (Σ w : MainVertex, mainGame.play z t ⟶ w) := by
        cases h : mainGame.play z t with
        | s1 => exact ⟨⟨.u2, PLift.up rfl⟩⟩
        | u1 => exact ⟨⟨.u2, PLift.up rfl⟩⟩
        | v1 => exact ⟨⟨.u3, PLift.up rfl⟩⟩
        | u2 => exact ⟨⟨.u1, PLift.up rfl⟩⟩
        | v2 => exact ⟨⟨.v3, PLift.up rfl⟩⟩
        | u3 => exact ⟨⟨.v1, PLift.up rfl⟩⟩
        | v3 => exact ⟨⟨.v2, PLift.up rfl⟩⟩
        | a1 => exact False.elim (hne1 h)
        | a2 => exact False.elim (hne2 h)
      exact restrictExtStrategy_step sec6MainGame (Embedding.refl (Fin 3))
        (sec6Game_playerOf_orig_nonempty mainGame 2) z' hu
  intro hstar
  have hmem : sec6MainGame.play z' (Fintype.card (TermExtVertex mainGame)) ∈
      (sec6MainGame.normalForm z').1.carrier := by
    rw [sec6MainGame.normalForm_val]
    exact Digraph.SCC.mem_carrier_self _ _
  rw [hstar, starOutcome_val, toSCC_star_carrier, Set.mem_singleton_iff, hplay] at hmem
  cases hmem

/-- Under every unilateral deviation from `sec6MainNEZero`, `sec6MainGame.mergedNormalForm`
evaluates to the unique merged cyclic outcome, so merging all non-terminal SCCs of `sec6MainGame`
yields a Nash-solvable game form (confirming `main.tex:1096-1100`). -/
theorem sec6MainGame_mergedNormalForm_const_at_zero (i : Fin 3)
    (y' : sec6MainGame.Strategy i) :
    sec6MainGame.mergedNormalForm (Function.update sec6MainNEZero i y') =
      sec6MainGame.mergedNormalForm sec6MainNEZero := by
  have h1 : (sec6MainGame.normalForm (Function.update sec6MainNEZero i y')).IsInner :=
    Outcome.isInner_iff_not_isTerminal.mpr
      ((termExt_isTerminal_iff sec6MainGame allTerminalsDeadEnd_mainGame _).not.mpr
        (sec6MainGame_update_ne_zero_ne_star i y'))
  have h0 : (sec6MainGame.normalForm sec6MainNEZero).IsInner := by
    have hupd := sec6MainGame_update_ne_zero_ne_star 0 (sec6MainNEZero 0)
    rw [Function.update_eq_self] at hupd
    exact Outcome.isInner_iff_not_isTerminal.mpr
      ((termExt_isTerminal_iff sec6MainGame allTerminalsDeadEnd_mainGame _).not.mpr hupd)
  rw [sec6MainGame.mergedNormalForm_apply, sec6MainGame.mergedNormalForm_apply,
    sec6MainGame.mergeCyclic_of_isInner h1, sec6MainGame.mergeCyclic_of_isInner h0]

theorem isNashSolvable_sec6MainGame_mergedNormalForm :
    IsNashSolvable sec6MainGame.mergedNormalForm := by
  rw [isNashSolvable_iff_forall_linearOrder]
  intro pref'
  refine ⟨sec6MainNEZero, ?_⟩
  rw [isNashEquilibriumPref_iff]
  intro i y'
  rw [sec6MainGame_mergedNormalForm_const_at_zero i y']
  exact (pref' i).le_refl _

theorem mergedCatch22Property_sec6MainGame : sec6MainGame.MergedCatch22Property := by
  rw [GraphicalGame.mergedCatch22Property_iff]
  intro pref' hne
  exfalso
  have hns :=
    (isNashSolvable_iff_forall_linearOrder _).mp isNashSolvable_sec6MainGame_mergedNormalForm
  obtain ⟨x', hx'⟩ := hns pref'
  exact hne x' hx'

theorem satisfiesMergedC0Property_sec6MainGame : sec6MainGame.SatisfiesMergedC0Property :=
  mergedCatch22Property_sec6MainGame.satisfiesMergedC0Property

end Section6Construction

end Papers.arxiv_2406_14587

end
