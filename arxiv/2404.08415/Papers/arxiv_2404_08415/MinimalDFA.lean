module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Computability.Automata.MyhillNerode
public import Papers.arxiv_2404_08415.AutomaticPaths
public import Papers.arxiv_2404_08415.OrderedDAG


/-!
# Minimal Deterministic Finite Automata, Postorder Relaxed Trees, and Automatic $B$-Paths

This module formalizes minimal deterministic finite automata (`IsMinimalDFA`), bundled DFA
isomorphisms (`DFAIso`) with state-minimality and Myhill–Nerode uniqueness characterizations,
minimal finite DFAs recognizing finite $k$-letter languages (`MinimalFiniteDFA`),
their canonical dead-sink relaxed $k$-ary tree structure and postorder-labeled classification
(`PostorderMinimalDFATree`), and the colored path-stack equivalence connecting
`AutomaticBPathAt` to `HorizDecoratedPathAt`.

## Main declarations

- `IsMinimalDFA`, `isMinimalDFA_def`, `isMinimalDFA_iff`, `isMinimalDFA_iff_forall_card_le`:
  reachability-and-observability definition of minimal DFAs and equivalence with global state-count
  minimality among all recognizing finite-state DFAs.
- `DFAIso`, `DFADFAIso.refl`, `DFAIso.symm`, `DFAIso.trans`,
  `DFAIso.subsingleton_of_isMinimal`, `DFAIso.nonempty_iso_iff_accepts_eq`:
  bundled state-bijection isomorphisms of DFAs, rigidity of minimal DFAs, and Myhill–Nerode
  uniqueness of minimal DFAs up to isomorphism.
- `MinimalFiniteDFA`, `MinimalFiniteDFAIsoClass`,
  `minimalFiniteDFAIsoClassEquivLanguage`:
  minimal finite DFAs recognizing finite languages over `Fin k`, their isomorphism classes of size
  `n + 1`, and canonical bijection with finite languages over `Fin k` of Nerode index `n + 1`.
- `MinimalFiniteDFA.deadState`, `MinimalFiniteDFA.toRelaxedTree`,
  `PostorderMinimalDFATree`,
  `minimalFiniteDFAIsoClassEquivPostorderTree`:
  existence and uniqueness of the absorbing dead sink state, acyclic ordered-DAG structure of
  non-sink transitions inducing a `RelaxedTree`, and canonical bijection between isomorphism
  classes of `(n + 1)`-state minimal finite DFAs and acceptance-colored postorder relaxed trees.
- `automaticBPathAtEquivHorizColored`,
  `isValidBEmitted_zip_ofFn_iff`,
  `singleLetterMinimalFiniteDFA`,
  `deadState_singleLetterMinimalFiniteDFA`:
  computable equivalence between automatic $B$-paths ending at `(n, m)` and valid `Bool`-colored
  horizontally $k$-decorated paths ending at `(n, m)`, plus a concrete 3-state minimal DFA witness.

## Source correspondence

- Section 2 (`\label{prop:minimalDFAs}`, `main.tex` lines 462--495):
  structural correspondence between minimal DFAs recognizing finite $k$-letter languages with
  `n + 1` states, acceptance-colored postorder relaxed $k$-ary trees, and automatic $B$-paths.

## Formalization Notes

None in this module (the boundary-condition adjustment for `\label{prop:minimalDFAs}` is recorded
in `Papers/arxiv_2404_08415/AutomaticPaths.lean`).
-/

public section

/-! ### Minimal Deterministic Finite Automata and Isomorphisms -/

namespace Papers.arxiv_2404_08415

section MinimalAndIso

variable {α Q Q₁ Q₂ Q₃ : Type*}

/-- A deterministic finite automaton `M` is *minimal* if every state is reachable from `M.start`
(`Function.Surjective M.eval`) and distinct states recognize distinct residual languages
(`Function.Injective M.acceptsFrom`). -/
@[expose] def IsMinimalDFA (M : DFA α Q) : Prop :=
  Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom

/-- Definitional unfolding of `IsMinimalDFA`. -/
theorem isMinimalDFA_def (M : DFA α Q) :
    IsMinimalDFA M = (Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom) := by rfl

/-- Characterization of `IsMinimalDFA` via surjectivity of `eval` and injectivity of
`acceptsFrom`. -/
@[simp, grind =]
theorem isMinimalDFA_iff {M : DFA α Q} :
    IsMinimalDFA M ↔ Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom := Iff.rfl

/-- Every state of a minimal DFA is reachable from `start`. -/
theorem IsMinimalDFA.surjective_eval {M : DFA α Q} (h : IsMinimalDFA M) :
    Function.Surjective M.eval := h.1

/-- Distinct states of a minimal DFA accept distinct languages. -/
theorem IsMinimalDFA.injective_acceptsFrom {M : DFA α Q} (h : IsMinimalDFA M) :
    Function.Injective M.acceptsFrom := h.2

/-- The canonical Myhill–Nerode quotient automaton `L.nerodeDFA` of any language `L` is minimal. -/
theorem isMinimalDFA_nerodeDFA (L : Language α) : IsMinimalDFA L.nerodeDFA := by
  refine ⟨L.nerodeDFA_eval_surjective, fun q₁ q₂ h ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := L.nerodeQuotientMk_surjective q₁
  obtain ⟨u₂, rfl⟩ := L.nerodeQuotientMk_surjective q₂
  rw [L.nerodeDFA_acceptsFrom, L.nerodeDFA_acceptsFrom] at h
  exact (L.nerodeQuotientMk_eq_iff).mpr ((L.nerodeCongruence_iff).mpr h)

/-- Bundled isomorphism between deterministic finite automata `M₁` and `M₂` over alphabet `α`:
a bijection on states preserving the start state, transition function, and accepting set. -/
@[ext]
structure DFAIso (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) where
  /-- Underlying state-space equivalence. -/
  toEquiv : Q₁ ≃ Q₂
  /-- Preservation of the initial state. -/
  map_start : toEquiv M₁.start = M₂.start
  /-- Equivariance with single-letter transitions. -/
  map_step : ∀ q a, toEquiv (M₁.step q a) = M₂.step (toEquiv q) a
  /-- Preservation and reflection of accepting states. -/
  mem_accept_iff : ∀ q, q ∈ M₁.accept ↔ toEquiv q ∈ M₂.accept

namespace DFAIso

/-- Coercion of a DFA isomorphism to a function on states. -/
instance instCoeFun {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} :
    CoeFun (DFAIso M₁ M₂) (fun _ ↦ Q₁ → Q₂) := ⟨fun e ↦ e.toEquiv⟩

@[simp, grind =] theorem map_start_eq {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) :
    e M₁.start = M₂.start := e.map_start

@[simp, grind =] theorem map_step_eq {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂)
    (q : Q₁) (a : α) : e (M₁.step q a) = M₂.step (e q) a := e.map_step q a

@[simp, grind =] theorem apply_mem_accept_iff {M₁ : DFA α Q₁} {M₂ : DFA α Q₂}
    (e : DFAIso M₁ M₂) (q : Q₁) : e q ∈ M₂.accept ↔ q ∈ M₁.accept := (e.mem_accept_iff q).symm

/-- Word-level transition equivariance of a DFA isomorphism from an arbitrary starting state. -/
@[simp, grind =] theorem map_evalFrom {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂)
    (q : Q₁) (w : List α) : e (M₁.evalFrom q w) = M₂.evalFrom (e q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Word-level evaluation equivariance of a DFA isomorphism from the initial state. -/
@[simp, grind =] theorem map_eval {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) (w : List α) :
    e (M₁.eval w) = M₂.eval w := by simp [DFA.eval]

/-- A DFA isomorphism preserves the residual language accepted from every state. -/
@[simp, grind =] theorem acceptsFrom_apply {M₁ : DFA α Q₁} {M₂ : DFA α Q₂}
    (e : DFAIso M₁ M₂) (q : Q₁) : M₂.acceptsFrom (e q) = M₁.acceptsFrom q := by
  ext w; rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, ← e.map_evalFrom, e.apply_mem_accept_iff]

/-- Isomorphic DFAs accept the same language. -/
theorem accepts_eq {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) :
    M₁.accepts = M₂.accepts := by
  simpa [DFA.accepts] using (e.acceptsFrom_apply M₁.start).symm

/-- Identity isomorphism of a DFA. -/
@[expose] def refl (M : DFA α Q) : DFAIso M M := ⟨Equiv.refl Q, rfl, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
@[grind =] theorem refl_apply (M : DFA α Q) (q : Q) : DFAIso.refl M q = q := by rfl
@[simp, grind =] theorem refl_toEquiv (M : DFA α Q) :
    (DFAIso.refl M).toEquiv = Equiv.refl Q := by rfl

/-- Inverse of a DFA isomorphism. -/
@[expose] def symm {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) : DFAIso M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_start := e.toEquiv.injective (by simp [e.map_start_eq])
  map_step q a := e.toEquiv.injective (by simp [e.map_step_eq])
  mem_accept_iff q := by simpa using (e.mem_accept_iff (e.toEquiv.symm q)).symm

@[simp, grind =] theorem symm_toEquiv {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) :
    e.symm.toEquiv = e.toEquiv.symm := by rfl
@[grind =] theorem symm_apply_apply {M₁ : DFA α Q₁} {M₂ : DFA α Q₂}
    (e : DFAIso M₁ M₂) (q : Q₁) : e.symm (e q) = q := e.toEquiv.symm_apply_apply q
@[grind =] theorem apply_symm_apply {M₁ : DFA α Q₁} {M₂ : DFA α Q₂}
    (e : DFAIso M₁ M₂) (q : Q₂) : e (e.symm q) = q := e.toEquiv.apply_symm_apply q

/-- Composition of DFA isomorphisms. -/
@[expose] def trans {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} {M₃ : DFA α Q₃}
    (e₁₂ : DFAIso M₁ M₂) (e₂₃ : DFAIso M₂ M₃) : DFAIso M₁ M₃ where
  toEquiv := e₁₂.toEquiv.trans e₂₃.toEquiv
  map_start := by simp
  map_step _ _ := by simp
  mem_accept_iff q := (e₁₂.mem_accept_iff q).trans (e₂₃.mem_accept_iff (e₁₂ q))

@[simp, grind =] theorem trans_toEquiv {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} {M₃ : DFA α Q₃}
    (e₁₂ : DFAIso M₁ M₂) (e₂₃ : DFAIso M₂ M₃) :
    (e₁₂.trans e₂₃).toEquiv = e₁₂.toEquiv.trans e₂₃.toEquiv := by rfl
@[grind =] theorem trans_apply {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} {M₃ : DFA α Q₃}
    (e₁₂ : DFAIso M₁ M₂) (e₂₃ : DFAIso M₂ M₃) (q : Q₁) :
    (e₁₂.trans e₂₃) q = e₂₃ (e₁₂ q) := by rfl

/-- Transfer of `IsMinimalDFA` along a DFA isomorphism. -/
protected theorem isMinimalDFA {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂)
    (h : IsMinimalDFA M₁) : IsMinimalDFA M₂ := by
  refine ⟨fun q₂ ↦ ?_, fun q₁ q₂ hacc ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h.surjective_eval (e.symm q₂)
    exact ⟨w, by rw [← e.map_eval, hw, e.apply_symm_apply]⟩
  · obtain ⟨p₁, rfl⟩ := e.toEquiv.surjective q₁
    obtain ⟨p₂, rfl⟩ := e.toEquiv.surjective q₂
    rw [e.acceptsFrom_apply, e.acceptsFrom_apply] at hacc
    exact congrArg e (h.injective_acceptsFrom hacc)

/-- Minimality of DFAs is preserved and reflected across DFA isomorphisms. -/
theorem isMinimalDFA_iff {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (e : DFAIso M₁ M₂) :
    IsMinimalDFA M₁ ↔ IsMinimalDFA M₂ :=
  ⟨e.isMinimalDFA, e.symm.isMinimalDFA⟩

/-- Rigidity of minimal DFAs: if `M₁` is minimal, at most one DFA isomorphism exists from `M₁` to
`M₂`. -/
theorem subsingleton_of_isMinimalDFA {M₁ : DFA α Q₁} {M₂ : DFA α Q₂} (h₁ : IsMinimalDFA M₁) :
    Subsingleton (DFAIso M₁ M₂) := by
  refine ⟨fun e₁ e₂ ↦ DFAIso.ext <| Equiv.ext fun q ↦ ?_⟩
  obtain ⟨w, rfl⟩ := h₁.surjective_eval q
  exact (e₁.map_eval w).trans (e₂.map_eval w).symm

/-- Canonical isomorphism from the Myhill–Nerode automaton `L.nerodeDFA` to any minimal DFA `M`
accepting `L`. -/
noncomputable def ofIsMinimalAcceptsEq {M : DFA α Q} {L : Language α}
    (hM : IsMinimalDFA M) (hL : M.accepts = L) : DFAIso L.nerodeDFA M := by
  let φ : L.NerodeQuotient → Q :=
    Quotient.lift (s := L.nerodeSetoid) M.eval fun u v huv ↦ by
      apply hM.injective_acceptsFrom
      rw [← Language.leftQuotient_accepts_apply, ← Language.leftQuotient_accepts_apply, hL]
      exact (L.nerodeCongruence_iff).mp huv
  have hφ_mk : ∀ u : List α, φ (L.nerodeQuotientMk u) = M.eval u := fun _ ↦ rfl
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨u₁, rfl⟩ := L.nerodeQuotientMk_surjective q₁
      obtain ⟨u₂, rfl⟩ := L.nerodeQuotientMk_surjective q₂
      exact (L.nerodeQuotientMk_eq_iff).mpr (Language.nerodeCongruence_of_eval_eq hL hq)
    · obtain ⟨u, rfl⟩ := hM.surjective_eval q
      exact ⟨L.nerodeQuotientMk u, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_start := by simp [Equiv.ofBijective_apply, hφ_mk]
      map_step := fun q a ↦ ?_
      mem_accept_iff := fun q ↦ ?_ }
  · obtain ⟨u, rfl⟩ := L.nerodeQuotientMk_surjective q
    simp [Equiv.ofBijective_apply, hφ_mk]
  · obtain ⟨u, rfl⟩ := L.nerodeQuotientMk_surjective q
    simp [Equiv.ofBijective_apply, hφ_mk, ← DFA.mem_accepts, hL]

@[simp, grind =] theorem ofIsMinimalAcceptsEq_apply_nerodeQuotientMk {M : DFA α Q}
    {L : Language α} (hM : IsMinimalDFA M) (hL : M.accepts = L) (u : List α) :
    ofIsMinimalAcceptsEq hM hL (L.nerodeQuotientMk u) = M.eval u := by rfl

/-- Myhill–Nerode uniqueness theorem: two minimal DFAs `M₁` and `M₂` are isomorphic if and only if
they recognize the same language. -/
theorem nonempty_iso_iff_accepts_eq (M₁ : DFA α Q₁) (M₂ : DFA α Q₂)
    (h₁ : IsMinimalDFA M₁) (h₂ : IsMinimalDFA M₂) :
    Nonempty (DFAIso M₁ M₂) ↔ M₁.accepts = M₂.accepts := by
  refine ⟨fun ⟨e⟩ ↦ e.accepts_eq, fun hacc ↦ ?_⟩
  exact ⟨(ofIsMinimalAcceptsEq h₁ rfl).symm.trans (ofIsMinimalAcceptsEq h₂ hacc.symm)⟩

end DFAIso

/-- Canonical DFA isomorphism between `M` and `M.reindex g` induced by a state equivalence `g`. -/
@[expose] def dfaIsoReindex (M : DFA α Q₁) (g : Q₁ ≃ Q₂) : DFAIso M (M.reindex g) where
  toEquiv := g
  map_start := rfl
  map_step q a := by simp
  mem_accept_iff q := by simp

@[grind =] theorem dfaIsoReindex_apply (M : DFA α Q₁) (g : Q₁ ≃ Q₂) (q : Q₁) :
    dfaIsoReindex M g q = g q := by rfl
@[simp, grind =] theorem dfaIsoReindex_toEquiv (M : DFA α Q₁) (g : Q₁ ≃ Q₂) :
    (dfaIsoReindex M g).toEquiv = g := by rfl

/-- Reindexing states along an equivalence preserves and reflects `IsMinimalDFA`. -/
theorem isMinimalDFA_reindex_iff (M : DFA α Q₁) (g : Q₁ ≃ Q₂) :
    IsMinimalDFA (M.reindex g) ↔ IsMinimalDFA M :=
  (dfaIsoReindex M g).isMinimalDFA_iff.symm

/-- Global state-count characterization of minimal finite-state DFAs: a finite-state DFA `M` is
minimal if and only if `Fintype.card Q ≤ Fintype.card Q'` for every finite-state DFA `M'` on a
`Type` state space `Q'` recognizing `M.accepts`. -/
theorem isMinimalDFA_iff_forall_card_le [Fintype Q] (M : DFA α Q) :
    IsMinimalDFA M ↔ ∀ (Q' : Type) [Fintype Q'] (M' : DFA α Q'),
      M'.accepts = M.accepts → Fintype.card Q ≤ Fintype.card Q' := by
  classical
  let ftN : Fintype M.accepts.NerodeQuotient :=
    Language.fintypeNerodeQuotientOfAcceptsEq (M := M) rfl
  refine ⟨fun hM Q' _ M' hM' ↦ ?_, fun hmin ↦ ?_⟩
  · let e := DFAIso.ofIsMinimalAcceptsEq hM rfl
    rw [← Fintype.card_congr e.toEquiv]
    exact Language.card_nerodeQuotient_le_of_accepts_eq hM'
  · let g : M.accepts.NerodeQuotient ≃ Fin (Fintype.card M.accepts.NerodeQuotient) :=
      Fintype.equivFin M.accepts.NerodeQuotient
    have hacc_g : (M.accepts.nerodeDFA.reindex g).accepts = M.accepts := by simp
    have hQ_le_N : Fintype.card Q ≤ Fintype.card M.accepts.NerodeQuotient := by
      simpa using hmin (Fin (Fintype.card M.accepts.NerodeQuotient))
        (M.accepts.nerodeDFA.reindex g) hacc_g
    have hsurj_reach :
        Function.Surjective (Language.reachableToNerodeQuotient M M.accepts) :=
      Language.reachableToNerodeQuotient_surjective rfl
    have hN_le_R : Fintype.card M.accepts.NerodeQuotient ≤ Fintype.card (Set.range M.eval) :=
      Fintype.card_le_of_surjective _ hsurj_reach
    have hR_le_Q : Fintype.card (Set.range M.eval) ≤ Fintype.card Q :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hbij_val : Function.Bijective (Subtype.val : Set.range M.eval → Q) :=
      (Fintype.bijective_iff_injective_and_card Subtype.val).mpr
        ⟨Subtype.val_injective, le_antisymm hR_le_Q (hQ_le_N.trans hN_le_R)⟩
    have hsurj_eval : Function.Surjective M.eval := fun q ↦ by
      obtain ⟨⟨_, hu⟩, hq⟩ := hbij_val.2 q
      exact hq ▸ hu
    have hbij_reach :
        Function.Bijective (Language.reachableToNerodeQuotient M M.accepts) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨hsurj_reach, le_antisymm (hR_le_Q.trans hQ_le_N) hN_le_R⟩
    refine ⟨hsurj_eval, fun q₁ q₂ hacc ↦ ?_⟩
    obtain ⟨u₁, rfl⟩ := hsurj_eval q₁
    obtain ⟨u₂, rfl⟩ := hsurj_eval q₂
    have hmk : M.accepts.nerodeQuotientMk u₁ = M.accepts.nerodeQuotientMk u₂ := by
      rw [Language.nerodeQuotientMk_eq_iff, Language.nerodeCongruence_iff,
        Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply]
      exact hacc
    have hr :
        Language.reachableToNerodeQuotient M M.accepts ⟨M.eval u₁, Set.mem_range_self u₁⟩ =
          Language.reachableToNerodeQuotient M M.accepts ⟨M.eval u₂, Set.mem_range_self u₂⟩ := by
      rw [Language.reachableToNerodeQuotient_apply rfl,
        Language.reachableToNerodeQuotient_apply rfl, hmk]
    exact congrArg Subtype.val (hbij_reach.1 hr)

end MinimalAndIso

/-! ### Minimal Finite DFAs Recognizing Finite Languages over `Fin k` -/

section MinimalFiniteDFA

/-- A minimal finite-state deterministic finite automaton over the alphabet `Fin k` whose accepted
language is finite. -/
structure MinimalFiniteDFA (k : ℕ) (Q : Type*) [Fintype Q] where
  /-- Underlying deterministic finite automaton on `Q` over `Fin k`. -/
  toDFA : DFA (Fin k) Q
  /-- State minimality (reachability of all states and injectivity of `acceptsFrom`). -/
  isMinimal : IsMinimalDFA toDFA
  /-- Finiteness of the accepted language of words over `Fin k`. -/
  finite_accepts : (toDFA.accepts : Set (List (Fin k))).Finite

namespace MinimalFiniteDFA

variable {k : ℕ} {Q Q₁ Q₂ : Type*} [Fintype Q] [Fintype Q₁] [Fintype Q₂]

/-- Two `MinimalFiniteDFA`s on `Q` are equal if and only if their underlying DFAs coincide. -/
@[ext]
theorem ext {M₁ M₂ : MinimalFiniteDFA k Q} (h : M₁.toDFA = M₂.toDFA) : M₁ = M₂ := by
  cases M₁; cases M₂; cases h; rfl

/-- Relabel the state space of a `MinimalFiniteDFA` across a bijection `g : Q₁ ≃ Q₂`. -/
@[expose] def relabel (M : MinimalFiniteDFA k Q₁) (g : Q₁ ≃ Q₂) : MinimalFiniteDFA k Q₂ where
  toDFA := M.toDFA.reindex g
  isMinimal := (isMinimalDFA_reindex_iff M.toDFA g).mpr M.isMinimal
  finite_accepts := by simpa using M.finite_accepts

/-- Definitional unfolding of `MinimalFiniteDFA.relabel`. -/
theorem relabel_def (M : MinimalFiniteDFA k Q₁) (g : Q₁ ≃ Q₂) :
    M.relabel g =
      { toDFA := M.toDFA.reindex g
        isMinimal := (isMinimalDFA_reindex_iff M.toDFA g).mpr M.isMinimal
        finite_accepts := by simpa using M.finite_accepts } := by rfl

@[simp, grind =]
theorem relabel_toDFA (M : MinimalFiniteDFA k Q₁) (g : Q₁ ≃ Q₂) :
    (M.relabel g).toDFA = M.toDFA.reindex g := by rfl

variable (k Q) in
/-- Isomorphism setoid on `MinimalFiniteDFA k Q` induced by `DFAIso`. -/
@[expose] def instSetoid : Setoid (MinimalFiniteDFA k Q) where
  r M₁ M₂ := Nonempty (DFAIso M₁.toDFA M₂.toDFA)
  iseqv := ⟨fun M ↦ ⟨DFAIso.refl M.toDFA⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

variable (k Q) in
/-- Finite cardinality instance on `MinimalFiniteDFA k Q`. -/
noncomputable instance instFintype : Fintype (MinimalFiniteDFA k Q) := by
  classical
  let encode : MinimalFiniteDFA k Q → (Q → Fin k → Q) × Q × (Q → Bool) := fun M ↦
    (M.toDFA.step, M.toDFA.start, fun q ↦ decide (q ∈ M.toDFA.accept))
  have henc : Function.Injective encode := fun M₁ M₂ h ↦ MinimalFiniteDFA.ext <| by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (Prod.fst ∘ Prod.snd) h
    have h₃ := congrArg (Prod.snd ∘ Prod.snd) h
    refine DFA.ext h₁ h₂ (Set.ext fun q ↦ ?_)
    have hq : decide (q ∈ M₁.toDFA.accept) = decide (q ∈ M₂.toDFA.accept) := congrFun h₃ q
    simpa using hq
  have hfin : Finite (MinimalFiniteDFA k Q) := Finite.of_injective encode henc
  exact Fintype.ofFinite (MinimalFiniteDFA k Q)

private theorem evalFrom_replicate_flatten {α σ : Type*} (d : DFA α σ) {q : σ} {y : List α}
    (hloop : d.evalFrom q y = q) :
    ∀ m : ℕ, d.evalFrom q (List.replicate m y).flatten = q
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, DFA.evalFrom_of_append, hloop]
    exact evalFrom_replicate_flatten d hloop m

private theorem length_replicate_flatten {α : Type*} (y : List α) :
    ∀ m : ℕ, (List.replicate m y).flatten.length = m * y.length
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append,
      length_replicate_flatten y m, Nat.succ_mul, Nat.add_comm]

private theorem false_of_reachable_loop_accepts (M : MinimalFiniteDFA k Q) {q : Q}
    {u y z : List (Fin k)} (hy : y ≠ []) (hu : M.toDFA.eval u = q)
    (hloop : M.toDFA.evalFrom q y = q) (hz : z ∈ M.toDFA.acceptsFrom q) : False := by
  let S : Set (List (Fin k)) := M.toDFA.accepts
  let w : ℕ → List (Fin k) := fun m ↦ u ++ (List.replicate m y).flatten ++ z
  have hw_mem : ∀ m : ℕ, w m ∈ S := fun m ↦ by
    change M.toDFA.eval (u ++ (List.replicate m y).flatten ++ z) ∈ M.toDFA.accept
    rw [M.toDFA.eval_append, M.toDFA.eval_append, hu, evalFrom_replicate_flatten M.toDFA hloop m]
    exact hz
  have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy
  have hw_inj : Function.Injective (fun m : ℕ ↦ (⟨w m, hw_mem m⟩ : S)) := by
    intro m₁ m₂ hm
    have hlen : (w m₁).length = (w m₂).length := congrArg (List.length ∘ Subtype.val) hm
    simp only [w, List.length_append, length_replicate_flatten] at hlen
    exact Nat.eq_of_mul_eq_mul_right hy_pos (by omega)
  have hfin_sub : Finite S := M.finite_accepts.to_subtype
  have hfin_nat : Finite ℕ := Finite.of_injective _ hw_inj
  exact Infinite.not_finite hfin_nat

/-- Every minimal finite DFA recognizing a finite language over a nonempty alphabet `Fin k`
(`1 ≤ k`) has a unique dead state `q₀` satisfying `M.toDFA.acceptsFrom q₀ = 0`. -/
theorem existsUnique_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    ∃! q₀ : Q, M.toDFA.acceptsFrom q₀ = 0 := by
  let a₀ : Fin k := ⟨0, hk⟩
  let f : Fin (Fintype.card Q + 1) → Q := fun m ↦ M.toDFA.eval (List.replicate m.1 a₀)
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hex_pair : ∃ i j : Fin (Fintype.card Q + 1), i ≠ j ∧ f i = f j := by
    by_contra hall; push Not at hall
    exact hnot_inj fun i j hij ↦ Classical.byContradiction fun hne ↦ hall i j hne hij
  obtain ⟨i, j, hij_ne, hij_eq⟩ := hex_pair
  have hex : ∃ m d : ℕ, 0 < d ∧
      M.toDFA.eval (List.replicate m a₀) = M.toDFA.eval (List.replicate (m + d) a₀) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
    · exact ⟨i.1, j.1 - i.1, by omega, by rwa [Nat.add_sub_of_le hlt.le]⟩
    · exact ⟨j.1, i.1 - j.1, by omega, (by rwa [Nat.add_sub_of_le hgt.le] :
        M.toDFA.eval (List.replicate (j.1 + (i.1 - j.1)) a₀) = _).symm⟩
  obtain ⟨m, d, hd_pos, hrep⟩ := hex
  let q₀ : Q := M.toDFA.eval (List.replicate m a₀)
  have hloop : M.toDFA.evalFrom q₀ (List.replicate d a₀) = q₀ := by
    have hsplit : List.replicate (m + d) a₀ = List.replicate m a₀ ++ List.replicate d a₀ :=
      List.replicate_add m d a₀
    rw [← M.toDFA.eval_append, ← hsplit]
    exact hrep.symm
  have hdead : M.toDFA.acceptsFrom q₀ = 0 := by
    ext z
    refine ⟨fun hz ↦ False.elim ?_, fun hz ↦ False.elim hz⟩
    exact M.false_of_reachable_loop_accepts
      (List.ne_nil_of_length_pos (by simp [hd_pos])) rfl hloop hz
  exact ⟨q₀, hdead, fun q' hq' ↦ M.isMinimal.injective_acceptsFrom (hq'.trans hdead.symm)⟩

/-- The unique dead sink state of `M : MinimalFiniteDFA k Q` (`1 ≤ k`). -/
noncomputable def deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) : Q :=
  (M.existsUnique_deadState hk).choose

/-- Definitional unfolding of `MinimalFiniteDFA.deadState`. -/
theorem deadState_def (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    M.deadState hk = (M.existsUnique_deadState hk).choose := by rfl

/-- No word is accepted by `M` starting from `M.deadState hk`. -/
@[simp, grind =] theorem acceptsFrom_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    M.toDFA.acceptsFrom (M.deadState hk) = 0 :=
  (M.existsUnique_deadState hk).choose_spec.1

/-- Characterization of `M.deadState hk` as the unique state with empty accepted language. -/
theorem eq_deadState_iff (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) {q : Q} :
    q = M.deadState hk ↔ M.toDFA.acceptsFrom q = 0 :=
  ⟨fun h ↦ h ▸ M.acceptsFrom_deadState hk, (M.existsUnique_deadState hk).choose_spec.2 q⟩

/-- Every state distinct from `M.deadState hk` accepts at least one word. -/
theorem exists_mem_acceptsFrom_of_ne_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) {q : Q}
    (hq : q ≠ M.deadState hk) : ∃ z : List (Fin k), z ∈ M.toDFA.acceptsFrom q := by
  by_contra hall; push Not at hall
  have hzero : M.toDFA.acceptsFrom q = 0 := by ext z; exact ⟨fun hz ↦ hall z hz, False.elim⟩
  exact hq ((M.eq_deadState_iff hk).mpr hzero)

/-- The dead sink `M.deadState hk` is not an accepting state. -/
@[simp] theorem deadState_notMem_accept (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    M.deadState hk ∉ M.toDFA.accept := fun hmem ↦ by
  have hnil : ([] : List (Fin k)) ∈ M.toDFA.acceptsFrom (M.deadState hk) := hmem
  rw [M.acceptsFrom_deadState hk] at hnil; exact hnil

/-- Every transition from `M.deadState hk` loops back to `M.deadState hk`. -/
@[simp, grind =] theorem step_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) (a : Fin k) :
    M.toDFA.step (M.deadState hk) a = M.deadState hk := by
  rw [M.eq_deadState_iff hk]; ext w; refine ⟨fun hw ↦ ?_, False.elim⟩
  have haw : a :: w ∈ M.toDFA.acceptsFrom (M.deadState hk) := hw
  rw [M.acceptsFrom_deadState hk] at haw; exact haw

/-- Evaluating any word from `M.deadState hk` stays at `M.deadState hk`. -/
@[simp, grind =] theorem evalFrom_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q)
    (w : List (Fin k)) : M.toDFA.evalFrom (M.deadState hk) w = M.deadState hk := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [M.step_deadState hk a, ih]

/-- Every DFA isomorphism between minimal finite DFAs preserves `deadState`. -/
@[simp, grind =] theorem map_deadState {M₁ : MinimalFiniteDFA k Q₁} {M₂ : MinimalFiniteDFA k Q₂}
    (hk : 1 ≤ k) (e : DFAIso M₁.toDFA M₂.toDFA) :
    e (M₁.deadState hk) = M₂.deadState hk := by
  rw [M₂.eq_deadState_iff hk, e.acceptsFrom_apply, M₁.acceptsFrom_deadState hk]

@[simp, grind =] theorem relabel_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q₁)
    (g : Q₁ ≃ Q₂) : (M.relabel g).deadState hk = g (M.deadState hk) := by
  simpa using (map_deadState (M₁ := M) (M₂ := M.relabel g) hk (dfaIsoReindex M.toDFA g)).symm

/-- Ordered child list of state `q` in the relaxed `k`-ary tree of `M`: empty at `M.deadState hk`
and `List.ofFn (M.toDFA.step q)` at every non-sink state. -/
noncomputable def dfaChildren (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) (q : Q) : List Q :=
  @dite _ (q = M.deadState hk) (Classical.propDecidable _)
    (fun _ ↦ []) (fun _ ↦ List.ofFn (M.toDFA.step q))

/-- Definitional unfolding of `MinimalFiniteDFA.dfaChildren`. -/
theorem dfaChildren_def (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) (q : Q) :
    M.dfaChildren hk q =
      @dite _ (q = M.deadState hk) (Classical.propDecidable _)
        (fun _ ↦ []) (fun _ ↦ List.ofFn (M.toDFA.step q)) := by rfl

@[simp, grind =] theorem dfaChildren_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    M.dfaChildren hk (M.deadState hk) = [] := by unfold dfaChildren; simp

@[simp, grind =] theorem dfaChildren_of_ne_deadState (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q)
    {q : Q} (hq : q ≠ M.deadState hk) :
    M.dfaChildren hk q = List.ofFn (M.toDFA.step q) := by unfold dfaChildren; simp [hq]

private theorem exists_word_of_transGen_dfaChildren (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q)
    {a b : Q} (h : Relation.TransGen (fun u v ↦ v ∈ M.dfaChildren hk u) a b) :
    a ≠ M.deadState hk ∧ ∃ y : List (Fin k), y ≠ [] ∧ M.toDFA.evalFrom a y = b := by
  induction h with
  | @single v hmem =>
    have ha : a ≠ M.deadState hk := fun hs ↦ by simp [hs] at hmem
    rw [M.dfaChildren_of_ne_deadState hk ha, List.mem_ofFn] at hmem
    obtain ⟨c, rfl⟩ := hmem
    exact ⟨ha, [c], List.cons_ne_nil _ _, rfl⟩
  | @tail c v _ hcv ih =>
    obtain ⟨ha, y, hy, heval⟩ := ih
    have hc : c ≠ M.deadState hk := fun hs ↦ by simp [hs] at hcv
    rw [M.dfaChildren_of_ne_deadState hk hc, List.mem_ofFn] at hcv
    obtain ⟨a₀, rfl⟩ := hcv
    exact ⟨ha, y ++ [a₀], List.append_ne_nil_of_left_ne_nil hy _,
      by rw [DFA.evalFrom_append_singleton, heval]⟩

private theorem exists_step_to_deadState_of_evalFrom (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    ∀ (w : List (Fin k)) {s : Q}, s ≠ M.deadState hk →
      M.toDFA.evalFrom s w = M.deadState hk →
      ∃ u : Q, u ≠ M.deadState hk ∧ ∃ a : Fin k, M.toDFA.step u a = M.deadState hk
  | [], _, hs, hev => absurd hev hs
  | a :: w, s, hs, hev => by
    by_cases hstep : M.toDFA.step s a = M.deadState hk
    · exact ⟨s, hs, a, hstep⟩
    · exact exists_step_to_deadState_of_evalFrom hk M w hstep hev

/-- Canonical relaxed `k`-ary tree (`1 ≤ k`) underlying a minimal finite DFA `M`: `source` is
`M.toDFA.start`, `sink` is `M.deadState hk`, and every non-sink state has ordered children
`List.ofFn (M.toDFA.step q)`. -/
noncomputable def toRelaxedTree (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) : RelaxedTree k Q where
  children := M.dfaChildren hk
  acyclic :=
    (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl (M.dfaChildren hk)).mpr fun x htr ↦ by
      obtain ⟨hx_ne, y, hy, hloop⟩ := M.exists_word_of_transGen_dfaChildren hk htr
      obtain ⟨u, hu⟩ := M.isMinimal.surjective_eval x
      obtain ⟨z, hz⟩ := M.exists_mem_acceptsFrom_of_ne_deadState hk hx_ne
      exact M.false_of_reachable_loop_accepts hy hu hloop hz
  source := M.toDFA.start
  eq_source_iff v := by
    refine ⟨fun hv u hmem ↦ ?_, fun hall ↦ ?_⟩
    · subst hv
      have hu_ne : u ≠ M.deadState hk := fun hs ↦ by simp [hs] at hmem
      rw [M.dfaChildren_of_ne_deadState hk hu_ne, List.mem_ofFn] at hmem
      obtain ⟨a, ha⟩ := hmem
      obtain ⟨w, hw⟩ := M.isMinimal.surjective_eval u
      obtain ⟨z, hz⟩ := M.exists_mem_acceptsFrom_of_ne_deadState hk hu_ne
      have hloop : M.toDFA.evalFrom u (a :: w) = u := by rw [DFA.evalFrom_cons, ha]; exact hw
      exact M.false_of_reachable_loop_accepts (List.cons_ne_nil a w) hw hloop hz
    · by_contra hv_ne
      obtain ⟨w, hw⟩ := M.isMinimal.surjective_eval v
      by_cases hv_dead : v = M.deadState hk
      · subst hv_dead
        have hs_ne : M.toDFA.start ≠ M.deadState hk := Ne.symm hv_ne
        obtain ⟨u, hu_ne, a, hstep⟩ := M.exists_step_to_deadState_of_evalFrom hk w hs_ne hw
        refine hall u ?_
        rw [M.dfaChildren_of_ne_deadState hk hu_ne, List.mem_ofFn]
        exact ⟨a, hstep⟩
      · have hw_ne : w ≠ [] := fun hnil ↦ hv_ne (by simpa [hnil] using hw.symm)
        have hsplit := (List.dropLast_append_getLast hw_ne).symm
        let u := M.toDFA.eval w.dropLast
        let a := w.getLast hw_ne
        have hstep : M.toDFA.step u a = v := by
          have hw' := hw
          rw [hsplit, DFA.eval_append_singleton] at hw'
          exact hw'
        have hu_ne : u ≠ M.deadState hk := fun hs ↦
          hv_dead (by rw [← hstep, hs, M.step_deadState hk a])
        refine hall u ?_
        rw [M.dfaChildren_of_ne_deadState hk hu_ne, List.mem_ofFn]
        exact ⟨a, hstep⟩
  sink := M.deadState hk
  eq_sink_iff v := by
    refine ⟨fun hv ↦ hv ▸ M.dfaChildren_deadState hk, fun hnil ↦ ?_⟩
    by_contra hv_ne
    rw [M.dfaChildren_of_ne_deadState hk hv_ne] at hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  length_children_of_ne_sink v hv := by
    rw [M.dfaChildren_of_ne_deadState hk hv, List.length_ofFn]

@[simp, grind =] theorem toRelaxedTree_source (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    (M.toRelaxedTree hk).source = M.toDFA.start := by rfl
@[simp, grind =] theorem toRelaxedTree_sink (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) :
    (M.toRelaxedTree hk).sink = M.deadState hk := by rfl
@[simp, grind =] theorem toRelaxedTree_children (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q) (q : Q) :
    (M.toRelaxedTree hk).children q = M.dfaChildren hk q := by rfl
@[grind =] theorem toRelaxedTree_children_of_ne_deadState (hk : 1 ≤ k)
    (M : MinimalFiniteDFA k Q) {q : Q} (hq : q ≠ M.deadState hk) :
    (M.toRelaxedTree hk).children q = List.ofFn (M.toDFA.step q) :=
  M.dfaChildren_of_ne_deadState hk hq

/-- Every DFA isomorphism between minimal finite DFAs induces an isomorphism of their underlying
relaxed `k`-ary trees with the same vertex bijection. -/
noncomputable def isoToRelaxedTree {M₁ : MinimalFiniteDFA k Q₁} {M₂ : MinimalFiniteDFA k Q₂}
    (hk : 1 ≤ k) (e : DFAIso M₁.toDFA M₂.toDFA) :
    (M₁.toRelaxedTree hk).Iso (M₂.toRelaxedTree hk) where
  toEquiv := e.toEquiv
  map_children u := by
    by_cases hu : u = M₁.deadState hk
    · subst hu; simp [map_deadState hk e]
    · have heu : e u ≠ M₂.deadState hk := fun hs ↦
        hu (e.toEquiv.injective (hs.trans (map_deadState hk e).symm))
      rw [M₁.toRelaxedTree_children_of_ne_deadState hk hu,
        M₂.toRelaxedTree_children_of_ne_deadState hk heu]
      apply List.ext_getElem (by simp)
      intro i hi₁ _; have hi : i < k := by simpa using hi₁
      simp [e.map_step_eq u ⟨i, hi⟩]

@[simp, grind =] theorem isoToRelaxedTree_toEquiv {M₁ : MinimalFiniteDFA k Q₁}
    {M₂ : MinimalFiniteDFA k Q₂} (hk : 1 ≤ k) (e : DFAIso M₁.toDFA M₂.toDFA) :
    (isoToRelaxedTree hk e).toEquiv = e.toEquiv := by rfl
@[grind =] theorem isoToRelaxedTree_apply {M₁ : MinimalFiniteDFA k Q₁}
    {M₂ : MinimalFiniteDFA k Q₂} (hk : 1 ≤ k) (e : DFAIso M₁.toDFA M₂.toDFA) (u : Q₁) :
    isoToRelaxedTree hk e u = e u := by rfl

@[simp, grind =] theorem relabel_toRelaxedTree (hk : 1 ≤ k) (M : MinimalFiniteDFA k Q₁)
    (g : Q₁ ≃ Q₂) : (M.relabel g).toRelaxedTree hk = (M.toRelaxedTree hk).relabel g := by
  refine RelaxedTree.ext fun v ↦ ?_
  let e : RelaxedTree.Iso (M.toRelaxedTree hk) ((M.relabel g).toRelaxedTree hk) :=
    isoToRelaxedTree (M₁ := M) (M₂ := M.relabel g) hk (dfaIsoReindex M.toDFA g)
  have h := e.map_children (g.symm v)
  have he : e.toEquiv = g := by rfl
  rw [he, g.apply_symm_apply] at h; simpa using h.symm

end MinimalFiniteDFA

/-- Isomorphism classes of minimal finite DFAs with `n + 1` states (`Fin (n + 1)`) recognizing
finite languages over `Fin k`. -/
@[expose] def MinimalFiniteDFAIsoClass (k n : ℕ) : Type :=
  Quotient (MinimalFiniteDFA.instSetoid k (Fin (n + 1)))

/-- Definitional unfolding of `MinimalFiniteDFAIsoClass`. -/
theorem minimalFiniteDFAIsoClass_def (k n : ℕ) :
    MinimalFiniteDFAIsoClass k n =
      Quotient (MinimalFiniteDFA.instSetoid k (Fin (n + 1))) := by rfl

/-- Finite cardinality instance on `MinimalFiniteDFAIsoClass k n`. -/
noncomputable instance instFintypeMinimalFiniteDFAIsoClass (k n : ℕ) :
    Fintype (MinimalFiniteDFAIsoClass k n) := by
  have hfin : Finite (MinimalFiniteDFAIsoClass k n) :=
    Finite.of_surjective (Quotient.mk (MinimalFiniteDFA.instSetoid k (Fin (n + 1))))
      Quotient.mk_surjective
  exact Fintype.ofFinite (MinimalFiniteDFAIsoClass k n)

/-- Canonical bijection between isomorphism classes of `(n + 1)`-state minimal finite DFAs
recognizing finite languages over `Fin k` and finite languages over `Fin k` whose Myhill–Nerode
quotient has cardinality `n + 1`. -/
noncomputable def minimalFiniteDFAIsoClassEquivLanguage (k n : ℕ) :
    MinimalFiniteDFAIsoClass k n ≃
      { L : Language (Fin k) //
          (L : Set (List (Fin k))).Finite ∧ Nat.card L.NerodeQuotient = n + 1 } where
  toFun := Quotient.lift (s := MinimalFiniteDFA.instSetoid k (Fin (n + 1)))
    (fun M ↦ ⟨M.toDFA.accepts, M.finite_accepts, by
      let e := DFAIso.ofIsMinimalAcceptsEq M.isMinimal rfl
      rw [Nat.card_congr e.toEquiv, Nat.card_fin]⟩)
    (fun _ _ ⟨e⟩ ↦ Subtype.ext e.accepts_eq)
  invFun L := by
    have hfin : Finite L.1.NerodeQuotient := Nat.finite_of_card_ne_zero (by omega)
    let ft : Fintype L.1.NerodeQuotient := Fintype.ofFinite L.1.NerodeQuotient
    have hcard : Fintype.card L.1.NerodeQuotient = n + 1 :=
      Nat.card_eq_fintype_card.symm.trans L.2.2
    let g : L.1.NerodeQuotient ≃ Fin (n + 1) :=
      (Fintype.equivFin L.1.NerodeQuotient).trans (finCongr hcard)
    exact Quotient.mk (MinimalFiniteDFA.instSetoid k (Fin (n + 1)))
      { toDFA := L.1.nerodeDFA.reindex g
        isMinimal := (isMinimalDFA_reindex_iff L.1.nerodeDFA g).mpr (isMinimalDFA_nerodeDFA L.1)
        finite_accepts := by simpa using L.2.1 }
  left_inv := Quotient.ind fun M ↦ by
    apply Quotient.sound
    exact (DFAIso.nonempty_iso_iff_accepts_eq _ M.toDFA
      ((isMinimalDFA_reindex_iff M.toDFA.accepts.nerodeDFA _).mpr
        (isMinimalDFA_nerodeDFA M.toDFA.accepts))
      M.isMinimal).mpr (by simp)
  right_inv L := Subtype.ext (by simp)

@[simp, grind =]
theorem minimalFiniteDFAIsoClassEquivLanguage_apply_mk {k n : ℕ}
    (M : MinimalFiniteDFA k (Fin (n + 1))) :
    (minimalFiniteDFAIsoClassEquivLanguage k n
      (Quotient.mk (MinimalFiniteDFA.instSetoid k (Fin (n + 1))) M)).1 = M.toDFA.accepts := by rfl

/-! ### Postorder Minimal DFA Trees and Equivalence -/

/-- Acceptance-colored canonical postorder relaxed `k`-ary trees of size `n + 1` corresponding to
minimal finite DFAs: every internal node `i.succ` carries an acceptance boolean `pa.2 i`, no
internal node is a non-accepting cherry `(List.replicate k 0, false)`, and distinct internal nodes
have distinct `(children, accept)` pairs. -/
@[expose] def PostorderMinimalDFATree (k n : ℕ) : Type :=
  { pa : PostorderRelaxedTree k n × (Fin n → Bool) //
      (∀ i : Fin n, ¬ (pa.1.1.children i.succ = List.replicate k 0 ∧ pa.2 i = false)) ∧
      Function.Injective (fun i : Fin n ↦ (pa.1.1.children i.succ, pa.2 i)) }

/-- Definitional unfolding of `PostorderMinimalDFATree`. -/
theorem postorderMinimalDFATree_def (k n : ℕ) :
    PostorderMinimalDFATree k n =
      { pa : PostorderRelaxedTree k n × (Fin n → Bool) //
          (∀ i : Fin n, ¬ (pa.1.1.children i.succ = List.replicate k 0 ∧ pa.2 i = false)) ∧
          Function.Injective (fun i : Fin n ↦ (pa.1.1.children i.succ, pa.2 i)) } := by rfl

/-- Finite cardinality instance on `PostorderMinimalDFATree k n`. -/
noncomputable instance instFintypePostorderMinimalDFATree (k n : ℕ) :
    Fintype (PostorderMinimalDFATree k n) := by
  classical
  exact Subtype.fintype _

private noncomputable def dfaOfPostorderPair {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) : DFA (Fin k) (Fin (n + 1)) where
  step q a :=
    if hq : q = 0 then 0
    else P.1.child (by rwa [P.sink_eq]) a
  start := Fin.last n
  accept := { q : Fin (n + 1) | ∃ hq : q ≠ 0, col (q.pred hq) = true }

private theorem dfaOfPostorderPair_step_zero {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) (a : Fin k) :
    (dfaOfPostorderPair P col).step 0 a = 0 := by
  simp [dfaOfPostorderPair]

private theorem dfaOfPostorderPair_step_ne_zero {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) {q : Fin (n + 1)} (hq : q ≠ 0)
    (a : Fin k) :
    (dfaOfPostorderPair P col).step q a = P.1.child (by rwa [P.sink_eq]) a := by
  simp [dfaOfPostorderPair, hq]

private theorem dfaOfPostorderPair_ofFn_step_succ {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) (i : Fin n) :
    List.ofFn ((dfaOfPostorderPair P col).step i.succ) = P.1.children i.succ := by
  have hne : i.succ ≠ P.1.sink := by rw [P.sink_eq]; exact Fin.succ_ne_zero i
  rw [P.1.children_eq_ofFn hne]
  exact congrArg List.ofFn (funext fun a ↦
    dfaOfPostorderPair_step_ne_zero P col (Fin.succ_ne_zero i) a)

private theorem dfaOfPostorderPair_step_lt {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) {q : Fin (n + 1)} (hq : q ≠ 0)
    (a : Fin k) :
    ((dfaOfPostorderPair P col).step q a).1 < q.1 := by
  rw [dfaOfPostorderPair_step_ne_zero P col hq a]
  have hne : q ≠ P.1.sink := by rwa [P.sink_eq]
  have hlt := P.1.postorder_lt_of_mem_children (P.1.child_mem_children hne a)
  rw [Fin.lt_def, P.postorder_val, P.postorder_val] at hlt
  exact hlt

private theorem dfaOfPostorderPair_zero_notMem_accept {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) :
    (0 : Fin (n + 1)) ∉ (dfaOfPostorderPair P col).accept := by
  simp [dfaOfPostorderPair]

private theorem dfaOfPostorderPair_succ_mem_accept_iff {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) (i : Fin n) :
    i.succ ∈ (dfaOfPostorderPair P col).accept ↔ col i = true := by
  simp [dfaOfPostorderPair, Fin.succ_ne_zero]

private theorem dfaOfPostorderPair_evalFrom_zero {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) (w : List (Fin k)) :
    (dfaOfPostorderPair P col).evalFrom 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [DFA.evalFrom_cons, dfaOfPostorderPair_step_zero, ih]

private theorem dfaOfPostorderPair_acceptsFrom_zero {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) :
    (dfaOfPostorderPair P col).acceptsFrom 0 = 0 := by
  ext w
  simp [DFA.mem_acceptsFrom, dfaOfPostorderPair_evalFrom_zero,
    dfaOfPostorderPair_zero_notMem_accept]

private theorem dfaOfPostorderPair_evalFrom_eq_zero_of_lt_length {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) :
    ∀ (w : List (Fin k)) (q : Fin (n + 1)), q.1 < w.length →
      (dfaOfPostorderPair P col).evalFrom q w = 0
  | [], _, hlt => absurd hlt (Nat.not_lt_zero _)
  | a :: w, q, hlt => by
    by_cases hq : q = 0
    · subst hq; exact dfaOfPostorderPair_evalFrom_zero P col (a :: w)
    · have hstep_lt : ((dfaOfPostorderPair P col).step q a).1 < w.length := by
        have := dfaOfPostorderPair_step_lt P col hq a
        simp only [List.length_cons] at hlt
        omega
      exact dfaOfPostorderPair_evalFrom_eq_zero_of_lt_length P col w _ hstep_lt

private theorem dfaOfPostorderPair_finite_accepts {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) :
    ((dfaOfPostorderPair P col).accepts : Set (List (Fin k))).Finite := by
  let S : Set (List (Fin k)) := { w : List (Fin k) | w.length ≤ n }
  let enc : S → Fin (n + 1) → Option (Fin k) := fun w i ↦ w.1[i.1]?
  have henc : Function.Injective enc := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h ↦ Subtype.ext <| by
    have hw₁' : w₁.length ≤ n := hw₁
    have hw₂' : w₂.length ≤ n := hw₂
    refine List.ext_getElem? fun j ↦ ?_
    by_cases hj : j ≤ n
    · exact congrFun h ⟨j, Nat.lt_succ_of_le hj⟩
    · have h₁ : w₁[j]? = none := List.getElem?_eq_none (by omega)
      have h₂ : w₂[j]? = none := List.getElem?_eq_none (by omega)
      exact h₁.trans h₂.symm
  have hfin_sub : Finite S := Finite.of_injective enc henc
  refine (Set.toFinite S).subset fun w hw ↦ ?_
  change w.length ≤ n
  by_contra hgt
  have hlt : (Fin.last n).1 < w.length := by simp only [Fin.val_last]; omega
  have hev := dfaOfPostorderPair_evalFrom_eq_zero_of_lt_length P col w (Fin.last n) hlt
  exact dfaOfPostorderPair_zero_notMem_accept P col (hev ▸ hw)

private theorem dfaOfPostorderPair_surjective_eval {k n : ℕ}
    (P : PostorderRelaxedTree k n) (col : Fin n → Bool) :
    Function.Surjective (dfaOfPostorderPair P col).eval := fun q ↦ by
  have hreach := P.1.reachable_from_source q
  induction hreach with
  | refl => exact ⟨[], P.source_eq.symm⟩
  | @tail u v _ huv ih =>
    obtain ⟨w, hw⟩ := ih
    have hu : u ≠ P.1.sink := fun hs ↦ by rw [hs, P.1.children_sink] at huv; cases huv
    have hu0 : u ≠ 0 := by rwa [P.sink_eq] at hu
    obtain ⟨a, rfl⟩ := (P.1.mem_children_iff_exists_child hu).mp huv
    refine ⟨w ++ [a], ?_⟩
    rw [DFA.eval_append_singleton, hw, dfaOfPostorderPair_step_ne_zero P col hu0 a]

private theorem dfaOfPostorderPair_acceptsFrom_succ_ne_zero {k n : ℕ}
    (T : PostorderMinimalDFATree k n) (i : Fin n) :
    (dfaOfPostorderPair T.1.1 T.1.2).acceptsFrom i.succ ≠ 0 := by
  let P := T.1.1
  let col := T.1.2
  suffices h : ∀ m : ℕ, ∀ j : Fin n, (j.succ).1 = m →
      (dfaOfPostorderPair P col).acceptsFrom j.succ ≠ 0 from h (i.succ).1 i rfl
  intro m
  refine Nat.strong_induction_on m fun m ih j hjm hzero ↦ ?_
  cases hcol : col j with
  | true =>
    have hnil : ([] : List (Fin k)) ∈ (dfaOfPostorderPair P col).acceptsFrom j.succ :=
      (dfaOfPostorderPair_succ_mem_accept_iff P col j).mpr hcol
    rw [hzero] at hnil; exact hnil
  | false =>
    have hch_ne : P.1.children j.succ ≠ List.replicate k 0 :=
      fun hrep ↦ T.2.1 j ⟨hrep, hcol⟩
    have hex_a : ∃ a : Fin k, (dfaOfPostorderPair P col).step j.succ a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hch_ne
      rw [← dfaOfPostorderPair_ofFn_step_succ P col j]
      exact List.ext_getElem (by simp) fun idx h₁ _ ↦ by
        simp [hall ⟨idx, by simpa using h₁⟩]
    obtain ⟨a, ha_ne⟩ := hex_a
    obtain ⟨j', hj'_eq⟩ := Fin.eq_succ_of_ne_zero ha_ne
    have hj'_lt : (j'.succ).1 < m := by
      rw [← hj'_eq, ← hjm]
      exact dfaOfPostorderPair_step_lt P col (Fin.succ_ne_zero j) a
    have hacc_j' : (dfaOfPostorderPair P col).acceptsFrom j'.succ = 0 := by
      ext w
      refine ⟨fun hw ↦ ?_, False.elim⟩
      have haw : a :: w ∈ (dfaOfPostorderPair P col).acceptsFrom j.succ := by
        change (dfaOfPostorderPair P col).evalFrom
          ((dfaOfPostorderPair P col).step j.succ a) w ∈ (dfaOfPostorderPair P col).accept
        rwa [hj'_eq]
      rw [hzero] at haw
      exact haw
    exact ih (j'.succ).1 hj'_lt j' rfl hacc_j'

private theorem dfaOfPostorderPair_injective_acceptsFrom {k n : ℕ}
    (T : PostorderMinimalDFATree k n) :
    Function.Injective (dfaOfPostorderPair T.1.1 T.1.2).acceptsFrom := by
  let P := T.1.1
  let col := T.1.2
  suffices h : ∀ M : ℕ, ∀ q₁ q₂ : Fin (n + 1), q₁.1 ≤ M → q₂.1 ≤ M →
      (dfaOfPostorderPair P col).acceptsFrom q₁ = (dfaOfPostorderPair P col).acceptsFrom q₂ →
      q₁ = q₂ from fun q₁ q₂ hacc ↦
    h n q₁ q₂ (Nat.le_of_lt_succ q₁.2) (Nat.le_of_lt_succ q₂.2) hacc
  intro M
  induction M with
  | zero =>
    intro q₁ q₂ h₁ h₂ _
    exact Fin.ext (by omega)
  | succ M ih =>
    intro q₁ q₂ h₁ h₂ hacc
    by_cases hq₁ : q₁ = 0
    · subst hq₁
      by_cases hq₂ : q₂ = 0
      · exact hq₂.symm
      · exfalso
        obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hq₂
        refine dfaOfPostorderPair_acceptsFrom_succ_ne_zero T i₂ ?_
        rw [← hacc, dfaOfPostorderPair_acceptsFrom_zero]
    · by_cases hq₂ : q₂ = 0
      · subst hq₂
        exfalso
        obtain ⟨i₁, rfl⟩ := Fin.eq_succ_of_ne_zero hq₁
        refine dfaOfPostorderPair_acceptsFrom_succ_ne_zero T i₁ ?_
        rw [hacc, dfaOfPostorderPair_acceptsFrom_zero]
      · obtain ⟨i₁, rfl⟩ := Fin.eq_succ_of_ne_zero hq₁
        obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero hq₂
        have hcol_eq : col i₁ = col i₂ := by
          have hnil : ([] : List (Fin k)) ∈ (dfaOfPostorderPair P col).acceptsFrom i₁.succ ↔
              ([] : List (Fin k)) ∈ (dfaOfPostorderPair P col).acceptsFrom i₂.succ := by rw [hacc]
          simp only [DFA.mem_acceptsFrom, DFA.evalFrom_nil,
            dfaOfPostorderPair_succ_mem_accept_iff] at hnil
          exact Bool.eq_iff_iff.mpr hnil
        have hstep_eq : ∀ a : Fin k,
            (dfaOfPostorderPair P col).step i₁.succ a =
              (dfaOfPostorderPair P col).step i₂.succ a := fun a ↦ by
          have hl₁ := dfaOfPostorderPair_step_lt P col (Fin.succ_ne_zero i₁) a
          have hl₂ := dfaOfPostorderPair_step_lt P col (Fin.succ_ne_zero i₂) a
          apply ih _ _ (by omega) (by omega)
          rw [← DFA.evalFrom_singleton, ← DFA.evalFrom_singleton,
            DFA.acceptsFrom_evalFrom, DFA.acceptsFrom_evalFrom, hacc]
        have hch_eq : P.1.children i₁.succ = P.1.children i₂.succ := by
          rw [← dfaOfPostorderPair_ofFn_step_succ P col i₁,
            ← dfaOfPostorderPair_ofFn_step_succ P col i₂, funext hstep_eq]
        exact congrArg Fin.succ (T.2.2 (Prod.ext hch_eq hcol_eq))

private noncomputable def toPostorderMinimalDFATree {k n : ℕ} (hk : 1 ≤ k)
    (M : MinimalFiniteDFA k (Fin (n + 1))) : PostorderMinimalDFATree k n := by
  classical
  let σ : Fin (n + 1) ≃ Fin (n + 1) :=
    (M.toRelaxedTree hk).postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  let M' : MinimalFiniteDFA k (Fin (n + 1)) := M.relabel σ
  have hP_post : ∀ x : Fin (n + 1),
      Fin.cast (Fintype.card_fin (n + 1)) ((M'.toRelaxedTree hk).postorder x) = x := fun x ↦ by
    apply Fin.ext
    rw [Fin.val_cast, M.relabel_toRelaxedTree hk σ]
    have h := ((M.toRelaxedTree hk).isoRelabel σ).postorder_val_apply (σ.symm x)
    rw [RelaxedTree.isoRelabel_apply, σ.apply_symm_apply] at h
    exact h.trans (by simpa [σ] using congrArg Fin.val (σ.apply_symm_apply x))
  let P : PostorderRelaxedTree k n := ⟨M'.toRelaxedTree hk, hP_post⟩
  let col : Fin n → Bool := fun i ↦ decide (i.succ ∈ M'.toDFA.accept)
  have hdead0 : M'.deadState hk = 0 := by
    rw [← M'.toRelaxedTree_sink hk]; exact P.sink_eq
  refine ⟨(P, col), ⟨fun i ⟨hrep, hfalse⟩ ↦ ?_, fun i₁ i₂ hpair ↦ ?_⟩⟩
  · have hi_ne : i.succ ≠ M'.deadState hk := by rw [hdead0]; exact Fin.succ_ne_zero i
    have hch : P.1.children i.succ = List.ofFn (M'.toDFA.step i.succ) :=
      M'.toRelaxedTree_children_of_ne_deadState hk hi_ne
    rw [hch] at hrep
    have hstep0 : ∀ a : Fin k, M'.toDFA.step i.succ a = 0 := fun a ↦ by
      have hg : (List.ofFn (M'.toDFA.step i.succ))[a.1]? =
          (List.replicate k (0 : Fin (n + 1)))[a.1]? := by rw [hrep]
      simpa [a.2] using hg
    have hnot_acc : i.succ ∉ M'.toDFA.accept := by simpa [col] using hfalse
    have hacc0 : M'.toDFA.acceptsFrom i.succ = 0 := by
      ext w; cases w with
      | nil => exact ⟨fun h ↦ hnot_acc h, False.elim⟩
      | cons a w =>
        simp only [DFA.mem_acceptsFrom, DFA.evalFrom_cons, hstep0 a, ← hdead0,
          M'.evalFrom_deadState hk w]
        exact ⟨fun h ↦ M'.deadState_notMem_accept hk h, False.elim⟩
    exact hi_ne ((M'.eq_deadState_iff hk).mpr hacc0)
  · have hi₁ : i₁.succ ≠ M'.deadState hk := by rw [hdead0]; exact Fin.succ_ne_zero i₁
    have hi₂ : i₂.succ ≠ M'.deadState hk := by rw [hdead0]; exact Fin.succ_ne_zero i₂
    have hch_eq : List.ofFn (M'.toDFA.step i₁.succ) = List.ofFn (M'.toDFA.step i₂.succ) := by
      have h₁ := M'.toRelaxedTree_children_of_ne_deadState hk hi₁
      have h₂ := M'.toRelaxedTree_children_of_ne_deadState hk hi₂
      exact h₁.symm.trans ((Prod.mk.inj hpair).1.trans h₂)
    have hstep_eq : ∀ a : Fin k, M'.toDFA.step i₁.succ a = M'.toDFA.step i₂.succ a := fun a ↦ by
      have hg : (List.ofFn (M'.toDFA.step i₁.succ))[a.1]? =
          (List.ofFn (M'.toDFA.step i₂.succ))[a.1]? := by rw [hch_eq]
      simpa [a.2] using hg
    have hmem_iff : i₁.succ ∈ M'.toDFA.accept ↔ i₂.succ ∈ M'.toDFA.accept := by
      simpa [col] using (Prod.mk.inj hpair).2
    have hacc_eq : M'.toDFA.acceptsFrom i₁.succ = M'.toDFA.acceptsFrom i₂.succ := by
      ext w; cases w with
      | nil => exact hmem_iff
      | cons a w => simp [DFA.mem_acceptsFrom, hstep_eq a]
    exact Fin.succ_injective _ (M'.isMinimal.injective_acceptsFrom hacc_eq)

private theorem toPostorderMinimalDFATree_eq_of_iso {k n : ℕ} (hk : 1 ≤ k)
    {M₁ M₂ : MinimalFiniteDFA k (Fin (n + 1))} (φ : DFAIso M₁.toDFA M₂.toDFA) :
    toPostorderMinimalDFATree hk M₁ = toPostorderMinimalDFATree hk M₂ := by
  classical
  let σ₁ : Fin (n + 1) ≃ Fin (n + 1) :=
    (M₁.toRelaxedTree hk).postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  let σ₂ : Fin (n + 1) ≃ Fin (n + 1) :=
    (M₂.toRelaxedTree hk).postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  let M₁' := M₁.relabel σ₁
  let M₂' := M₂.relabel σ₂
  let ψ : DFAIso M₁'.toDFA M₂'.toDFA :=
    (dfaIsoReindex M₁.toDFA σ₁).symm.trans (φ.trans (dfaIsoReindex M₂.toDFA σ₂))
  let T₁ := toPostorderMinimalDFATree hk M₁
  let T₂ := toPostorderMinimalDFATree hk M₂
  let ψR : T₁.1.1.1.Iso T₂.1.1.1 := MinimalFiniteDFA.isoToRelaxedTree hk ψ
  have hψ_id : ∀ x : Fin (n + 1), ψ x = x := fun x ↦ Fin.ext <| by
    have h := ψR.postorder_val_apply x
    rwa [T₂.1.1.postorder_val (ψR x), T₁.1.1.postorder_val x] at h
  apply Subtype.ext; apply Prod.ext
  · apply Subtype.ext; refine RelaxedTree.ext fun u ↦ ?_
    have hm := ψR.map_children_eq u
    have hfun : (ψR : Fin (n + 1) → Fin (n + 1)) = id := funext hψ_id
    rw [hfun, List.map_id] at hm
    simpa [MinimalFiniteDFA.isoToRelaxedTree_apply, hψ_id u] using hm
  · funext i
    have hm : i.succ ∈ M₁'.toDFA.accept ↔ ψ i.succ ∈ M₂'.toDFA.accept := ψ.mem_accept_iff i.succ
    rw [hψ_id i.succ] at hm
    change decide (i.succ ∈ M₁'.toDFA.accept) = decide (i.succ ∈ M₂'.toDFA.accept)
    exact decide_eq_decide.mpr hm

private theorem dfaOfPostorderPair_toPostorder_eq {k n : ℕ} (hk : 1 ≤ k)
    (M : MinimalFiniteDFA k (Fin (n + 1))) :
    let T := toPostorderMinimalDFATree hk M
    let σ := (M.toRelaxedTree hk).postorder.trans (finCongr (Fintype.card_fin (n + 1)))
    dfaOfPostorderPair T.1.1 T.1.2 = (M.relabel σ).toDFA := by
  classical
  intro T σ
  let M' := M.relabel σ
  have hdead0 : M'.deadState hk = 0 := by
    rw [← M'.toRelaxedTree_sink hk]; exact T.1.1.sink_eq
  refine DFA.ext ?_ ?_ ?_
  · funext q a
    by_cases hq : q = 0
    · subst hq
      rw [dfaOfPostorderPair_step_zero, ← hdead0, M'.step_deadState hk]
    · rw [dfaOfPostorderPair_step_ne_zero T.1.1 T.1.2 hq a]
      have hq_dead : q ≠ M'.deadState hk := hdead0 ▸ hq
      have hch := M'.toRelaxedTree_children_of_ne_deadState hk hq_dead
      have hg : (T.1.1.1.children q)[a.1]? = (List.ofFn (M'.toDFA.step q))[a.1]? :=
        congrArg (fun l ↦ l[a.1]?) hch
      have hlen : a.1 < (T.1.1.1.children q).length := by
        rw [T.1.1.1.length_children_of_ne_sink q (by rwa [T.1.1.sink_eq])]; exact a.2
      rw [List.getElem?_eq_getElem hlen] at hg
      rw [RelaxedTree.child_def]
      simpa [M', a.2] using hg
  · change Fin.last n = M'.toDFA.start
    rw [← T.1.1.source_eq]; rfl
  · ext q
    by_cases hq : q = 0
    · subst hq
      exact ⟨fun h ↦ absurd h (dfaOfPostorderPair_zero_notMem_accept T.1.1 T.1.2),
        fun h ↦ absurd (hdead0 ▸ h) (M'.deadState_notMem_accept hk)⟩
    · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hq
      rw [dfaOfPostorderPair_succ_mem_accept_iff]
      change decide (i.succ ∈ M'.toDFA.accept) = true ↔ i.succ ∈ M'.toDFA.accept
      exact decide_eq_true_iff

/-- Canonical bijection (`2 ≤ k`) between isomorphism classes of `(n + 1)`-state minimal finite
DFAs recognizing finite languages over `Fin k` and acceptance-colored postorder relaxed `k`-ary
trees `PostorderMinimalDFATree k n`. -/
noncomputable def minimalFiniteDFAIsoClassEquivPostorderTree {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    MinimalFiniteDFAIsoClass k n ≃ PostorderMinimalDFATree k n :=
  let hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  { toFun := Quotient.lift (s := MinimalFiniteDFA.instSetoid k (Fin (n + 1)))
      (toPostorderMinimalDFATree hk1)
      (fun _ _ ⟨φ⟩ ↦ toPostorderMinimalDFATree_eq_of_iso hk1 φ)
    invFun := fun T ↦ Quotient.mk (MinimalFiniteDFA.instSetoid k (Fin (n + 1)))
      { toDFA := dfaOfPostorderPair T.1.1 T.1.2
        isMinimal := ⟨dfaOfPostorderPair_surjective_eval T.1.1 T.1.2,
          dfaOfPostorderPair_injective_acceptsFrom T⟩
        finite_accepts := dfaOfPostorderPair_finite_accepts T.1.1 T.1.2 }
    left_inv := Quotient.ind fun M ↦ by
      apply Quotient.sound
      change Nonempty (DFAIso (dfaOfPostorderPair (toPostorderMinimalDFATree hk1 M).1.1
        (toPostorderMinimalDFATree hk1 M).1.2) M.toDFA)
      rw [dfaOfPostorderPair_toPostorder_eq hk1 M]
      exact ⟨(dfaIsoReindex M.toDFA _).symm⟩
    right_inv := fun T ↦ by
      classical
      rcases T with ⟨⟨P, col⟩, hT⟩
      let T' : PostorderMinimalDFATree k n := ⟨(P, col), hT⟩
      let N : MinimalFiniteDFA k (Fin (n + 1)) :=
        { toDFA := dfaOfPostorderPair P col
          isMinimal := ⟨dfaOfPostorderPair_surjective_eval P col,
            dfaOfPostorderPair_injective_acceptsFrom T'⟩
          finite_accepts := dfaOfPostorderPair_finite_accepts P col }
      have hdeadN : N.deadState hk1 = 0 :=
        ((N.eq_deadState_iff hk1).mpr (dfaOfPostorderPair_acceptsFrom_zero P col)).symm
      have htreeN : N.toRelaxedTree hk1 = P.1 := by
        refine RelaxedTree.ext fun q ↦ ?_
        by_cases hq : q = 0
        · subst hq
          have h₁ : (N.toRelaxedTree hk1).children 0 = [] :=
            hdeadN ▸ (N.dfaChildren_deadState hk1)
          have h₂ : P.1.children 0 = [] := P.sink_eq ▸ P.1.children_sink
          exact h₁.trans h₂.symm
        · have hqN : q ≠ N.deadState hk1 := hdeadN ▸ hq
          rw [N.toRelaxedTree_children_of_ne_deadState hk1 hqN]
          obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hq
          exact dfaOfPostorderPair_ofFn_step_succ P col i
      let σ : Fin (n + 1) ≃ Fin (n + 1) :=
        (N.toRelaxedTree hk1).postorder.trans (finCongr (Fintype.card_fin (n + 1)))
      have hσ_refl : σ = Equiv.refl (Fin (n + 1)) := by
        ext x
        have hx := P.postorder_val x
        rw [← htreeN] at hx
        simpa [σ] using hx
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        change (N.relabel σ).toRelaxedTree hk1 = P.1
        rw [N.relabel_toRelaxedTree hk1 σ, hσ_refl, htreeN]
        exact RelaxedTree.ext fun u ↦ by simp
      · funext i
        change decide (i.succ ∈ (N.relabel σ).toDFA.accept) = col i
        rw [MinimalFiniteDFA.relabel_toDFA, hσ_refl, DFA.reindex_refl]
        exact Bool.eq_iff_iff.mpr
          (decide_eq_true_iff.trans (dfaOfPostorderPair_succ_mem_accept_iff P col i)) }

end MinimalFiniteDFA

/-! ### Bridge from `AutomaticBPathAt` to Colored `HorizDecoratedPathAt` -/

section AutomaticBPathBridge

/-- Definitional unfolding of `evalBPathStack`. -/
theorem evalBPathStack_def (k : ℕ) (s : List BPathStep) :
    evalBPathStack k s = evalBPathStackFrom k 0 [0] [] s := by rfl

/-- Definitional unfolding of `AutomaticBPath.endX`. -/
theorem AutomaticBPath.endX_def {k : ℕ} (p : AutomaticBPath k) :
    p.endX = pathEndX (bStepsToPathSteps p.steps) := by rfl

/-- Definitional unfolding of `AutomaticBPath.endY`. -/
theorem AutomaticBPath.endY_def {k : ℕ} (p : AutomaticBPath k) :
    p.endY = pathEndY (bStepsToPathSteps p.steps) := by rfl

/-- Along any valid horizontally `k`-decorated path (`2 ≤ k`), the number of emitted child tuples
equals `p.endY`. -/
theorem evalPathStack_emitted_length {k : ℕ} (hk : 2 ≤ k) (p : HorizDecoratedPath k) :
    (evalPathStack k p.steps).2.length = p.endY := by
  have h := evalPathStackFrom_invariant hk [0] [] p.steps (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) p.decorated
  simpa [evalPathStack_def, HorizDecoratedPath.endY_def] using h.2.2.2.1

/-- Extract the sequence of acceptance booleans carried by upward steps of `s : List BPathStep`. -/
@[expose] def extractUpBools : List BPathStep → List Bool
  | [] => []
  | .horiz _ :: s => extractUpBools s
  | .up b :: s => b :: extractUpBools s

@[simp, grind =] theorem extractUpBools_nil : extractUpBools [] = [] := by rfl
@[simp, grind =] theorem extractUpBools_cons_horiz (c : ℕ) (s : List BPathStep) :
    extractUpBools (.horiz c :: s) = extractUpBools s := by rfl
@[simp, grind =] theorem extractUpBools_cons_up (b : Bool) (s : List BPathStep) :
    extractUpBools (.up b :: s) = b :: extractUpBools s := by rfl

/-- Pair the upward steps of an uncolored `List PathStep` with acceptance booleans from `bs`. -/
@[expose] def colorPathSteps : List PathStep → List Bool → List BPathStep
  | [], _ => []
  | .horiz c :: s, bs => .horiz c :: colorPathSteps s bs
  | .up :: s, b :: bs => .up b :: colorPathSteps s bs
  | .up :: s, [] => .up false :: colorPathSteps s []

private theorem colorPathSteps_bStepsToPathSteps (s : List BPathStep) :
    colorPathSteps (bStepsToPathSteps s) (extractUpBools s) = s := by
  induction s with
  | nil => rfl
  | cons step s ih => cases step <;> simp [colorPathSteps, ih]

private theorem bStepsToPathSteps_colorPathSteps :
    ∀ (s : List PathStep) (bs : List Bool),
      pathEndY s ≤ bs.length → bStepsToPathSteps (colorPathSteps s bs) = s
  | [], _, _ => rfl
  | .horiz _ :: s, bs, h => by
    simp [colorPathSteps, bStepsToPathSteps_colorPathSteps s bs h]
  | .up :: _, [], h => by simp at h
  | .up :: s, _ :: bs, h => by
    simp [colorPathSteps, bStepsToPathSteps_colorPathSteps s bs (by simp at h; omega)]

private theorem extractUpBools_colorPathSteps :
    ∀ (s : List PathStep) (bs : List Bool),
      pathEndY s = bs.length → extractUpBools (colorPathSteps s bs) = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | .horiz _ :: s, bs, h => extractUpBools_colorPathSteps s bs h
  | .up :: _, [], h => by simp at h
  | .up :: s, _ :: bs, h => by
    simp [colorPathSteps, extractUpBools_colorPathSteps s bs (by simp at h; omega)]

private theorem evalBPathStackFrom_eq_zip (k y : ℕ) (stk : List ℕ)
    (em : List (List ℕ)) (bs₀ : List Bool) (s : List BPathStep)
    (hlen : em.length = bs₀.length) :
    evalBPathStackFrom k y stk (em.zip bs₀) s =
      let res := evalPathStackFrom k y stk em (bStepsToPathSteps s)
      (res.1, res.2.zip (bs₀ ++ extractUpBools s)) := by
  induction s generalizing y stk em bs₀ with
  | nil => simp
  | cons step s ih =>
    cases step with
    | horiz c => exact ih y (c :: stk) em bs₀ hlen
    | up b =>
      simp only [evalBPathStackFrom_cons_up, bStepsToPathSteps_cons, BPathStep.toPathStep_up,
        evalPathStackFrom_cons_up, extractUpBools_cons_up]
      have hzip : em.zip bs₀ ++ [((stk.take k).reverse, b)] =
          (em ++ [(stk.take k).reverse]).zip (bs₀ ++ [b]) :=
        (@List.zip_append _ _ em [(stk.take k).reverse] bs₀ [b] hlen).symm
      have hlen' : (em ++ [(stk.take k).reverse]).length = (bs₀ ++ [b]).length := by
        simp [hlen]
      rw [hzip, ih (y + 1) ((y + 1) :: stk.drop k) _ _ hlen']
      simp [List.append_assoc]

/-- Evaluating `evalBPathStack k s` coincides with pairing
`(evalPathStack k (bStepsToPathSteps s)).1` and
`(evalPathStack k (bStepsToPathSteps s)).2.zip (extractUpBools s)`. -/
theorem evalBPathStack_eq_evalPathStack_zip (k : ℕ) (s : List BPathStep) :
    evalBPathStack k s =
      ((evalPathStack k (bStepsToPathSteps s)).1,
        (evalPathStack k (bStepsToPathSteps s)).2.zip (extractUpBools s)) := by
  simpa [evalBPathStack_def, evalPathStack_def] using
    evalBPathStackFrom_eq_zip k 0 [0] [] [] s rfl

private theorem evalBPathStackFrom_map_snd (k y : ℕ) (stk : List ℕ)
    (emB : List (List ℕ × Bool)) (s : List BPathStep) :
    (evalBPathStackFrom k y stk emB s).2.map Prod.snd =
      emB.map Prod.snd ++ extractUpBools s := by
  induction s generalizing y stk emB with
  | nil => simp
  | cons step s ih =>
    cases step with
    | horiz c => exact ih y (c :: stk) emB
    | up b =>
      simp only [evalBPathStackFrom_cons_up, extractUpBools_cons_up]
      rw [ih (y + 1) ((y + 1) :: stk.drop k) (emB ++ [((stk.take k).reverse, b)])]
      simp [List.append_assoc]

private theorem evalBPathStack_map_snd (k : ℕ) (s : List BPathStep) :
    (evalBPathStack k s).2.map Prod.snd = extractUpBools s := by
  simpa [evalBPathStack_def] using evalBPathStackFrom_map_snd k 0 [0] [] s

private theorem evalBPathStackFrom_map_fst' (k y : ℕ) (stk : List ℕ)
    (emB : List (List ℕ × Bool)) (s : List BPathStep) :
    (evalBPathStackFrom k y stk emB s).2.map Prod.fst =
      (evalPathStackFrom k y stk (emB.map Prod.fst) (bStepsToPathSteps s)).2 := by
  induction s generalizing y stk emB with
  | nil => rfl
  | cons step s ih =>
    cases step with
    | horiz c => exact ih y (c :: stk) emB
    | up b =>
      simpa using ih (y + 1) ((y + 1) :: stk.drop k) (emB ++ [((stk.take k).reverse, b)])

private theorem evalBPathStack_map_fst (k : ℕ) (s : List BPathStep) :
    (evalBPathStack k s).2.map Prod.fst = (evalPathStack k (bStepsToPathSteps s)).2 := by
  simpa [evalBPathStack_def, evalPathStack_def] using evalBPathStackFrom_map_fst' k 0 [0] [] s

/-- Computable bijection (`2 ≤ k`) between automatic $B$-paths ending at `(n, m)` and pairs
consisting of a horizontally `k`-decorated path ending at `(n, m)` and a length-`m` boolean color
word whose zipped emitted tuples satisfy `IsValidBEmitted k`. -/
def automaticBPathAtEquivHorizColored {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    AutomaticBPathAt k n m ≃
      { pc : HorizDecoratedPathAt k n m × { bs : List Bool // bs.length = m } //
          IsValidBEmitted k ((evalPathStack k pc.1.steps).2.zip pc.2.1) } where
  toFun p :=
    let hp_x : pathEndX (bStepsToPathSteps p.steps) = n := p.endX_def ▸ p.endX_eq
    let hp_y : pathEndY (bStepsToPathSteps p.steps) = m := p.endY_def ▸ p.endY_eq
    let hp : HorizDecoratedPathAt k n m :=
      ⟨⟨bStepsToPathSteps p.steps, p.decorated⟩, hp_x, hp_y⟩
    let bs : List Bool := (evalBPathStack k p.steps).2.map Prod.snd
    have hbs_len : bs.length = m := by
      have hlen_b : (evalBPathStack k p.steps).2.length =
          (evalPathStack k hp.steps).2.length := by
        simpa using congrArg List.length (evalBPathStack_map_fst k p.steps)
      rw [List.length_map, hlen_b, evalPathStack_emitted_length hk hp.toHorizDecoratedPath]
      exact hp.endY_eq
    ⟨(hp, ⟨bs, hbs_len⟩), by
      have hbs_eq : bs = extractUpBools p.steps := evalBPathStack_map_snd k p.steps
      have hev : (evalBPathStack k p.steps).2 =
          (evalPathStack k (bStepsToPathSteps p.steps)).2.zip (extractUpBools p.steps) :=
        congrArg Prod.snd (evalBPathStack_eq_evalPathStack_zip k p.steps)
      dsimp only [hp]
      rw [hbs_eq, ← hev]
      exact p.validEmitted⟩
  invFun pc :=
    let hp := pc.1.1
    let bs := pc.1.2.1
    have hy_eq : pathEndY hp.steps = bs.length := hp.endY_eq.trans pc.1.2.2.symm
    have hto : bStepsToPathSteps (colorPathSteps hp.steps bs) = hp.steps :=
      bStepsToPathSteps_colorPathSteps hp.steps bs hy_eq.le
    have hbools : extractUpBools (colorPathSteps hp.steps bs) = bs :=
      extractUpBools_colorPathSteps hp.steps bs hy_eq
    { steps := colorPathSteps hp.steps bs
      decorated := by rw [hto]; exact hp.decorated
      validEmitted := by
        rw [evalBPathStack_eq_evalPathStack_zip, hto, hbools]
        exact pc.2
      endX_eq := by rw [AutomaticBPath.endX_def, hto]; exact hp.endX_eq
      endY_eq := by rw [AutomaticBPath.endY_def, hto]; exact hp.endY_eq }
  left_inv p := by
    apply AutomaticBPathAt.ext
    dsimp only
    rw [evalBPathStack_map_snd, colorPathSteps_bStepsToPathSteps]
  right_inv pc := by
    rcases pc with ⟨⟨hp, ⟨bs, hbs⟩⟩, hval⟩
    have hy_eq : pathEndY hp.steps = bs.length := hp.endY_eq.trans hbs.symm
    apply Subtype.ext; apply Prod.ext
    · exact HorizDecoratedPathAt.ext (bStepsToPathSteps_colorPathSteps hp.steps bs hy_eq.le)
    · apply Subtype.ext
      dsimp only
      rw [evalBPathStack_map_snd, extractUpBools_colorPathSteps hp.steps bs hy_eq]

@[simp, grind =] theorem automaticBPathAtEquivHorizColored_apply_fst_steps {k : ℕ}
    (hk : 2 ≤ k) (n m : ℕ) (p : AutomaticBPathAt k n m) :
    ((automaticBPathAtEquivHorizColored hk n m p).1.1).steps = bStepsToPathSteps p.steps := by rfl
@[simp, grind =] theorem automaticBPathAtEquivHorizColored_apply_snd_val {k : ℕ}
    (hk : 2 ≤ k) (n m : ℕ) (p : AutomaticBPathAt k n m) :
    ((automaticBPathAtEquivHorizColored hk n m p).1.2).1 = extractUpBools p.steps :=
  evalBPathStack_map_snd k p.steps
@[simp, grind =] theorem automaticBPathAtEquivHorizColored_symm_apply_steps {k : ℕ}
    (hk : 2 ≤ k) (n m : ℕ)
    (pc : { pc : HorizDecoratedPathAt k n m × { bs : List Bool // bs.length = m } //
      IsValidBEmitted k ((evalPathStack k pc.1.steps).2.zip pc.2.1) }) :
    ((automaticBPathAtEquivHorizColored hk n m).symm pc).steps =
      colorPathSteps pc.1.1.steps pc.1.2.1 := by rfl

/-- Translates `IsValidBEmitted k` on a zipped `List.ofFn` family of `Fin (n + 1)` child lists and
acceptance booleans into the non-dead-cherry and pair-injectivity conditions defining
`PostorderMinimalDFATree k n`. -/
theorem isValidBEmitted_zip_ofFn_iff {k n : ℕ}
    (f : Fin n → List (Fin (n + 1))) (col : Fin n → Bool) :
    IsValidBEmitted k ((List.ofFn fun i ↦ (f i).map Fin.val).zip (List.ofFn col)) ↔
      (∀ i : Fin n, ¬ (f i = List.replicate k 0 ∧ col i = false)) ∧
        Function.Injective (fun i : Fin n ↦ (f i, col i)) := by
  have hzip : ((List.ofFn fun i ↦ (f i).map Fin.val).zip (List.ofFn col)) =
      List.ofFn (fun i : Fin n ↦ ((f i).map Fin.val, col i)) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    simp
  have hmap_inj : Function.Injective (List.map (Fin.val : Fin (n + 1) → ℕ)) :=
    List.map_injective_iff.mpr Fin.val_injective
  have hrep : (List.replicate k (0 : Fin (n + 1))).map Fin.val = List.replicate k 0 := by
    simp
  rw [hzip, isValidBEmitted_iff, List.mem_ofFn, List.nodup_ofFn]
  refine and_congr ?_ ?_
  · refine ⟨fun hnot i ⟨hf, hc⟩ ↦ hnot ⟨i, ?_⟩, fun hall ⟨i, hi⟩ ↦ hall i ?_⟩
    · exact Prod.ext (by rw [hf, hrep]) hc
    · exact ⟨hmap_inj (by rw [hrep]; exact (Prod.mk.inj hi).1), (Prod.mk.inj hi).2⟩
  · refine ⟨fun hinj i₁ i₂ h ↦ hinj ?_, fun hinj i₁ i₂ h ↦ hinj ?_⟩
    · exact Prod.ext (congrArg (List.map Fin.val) (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · exact Prod.ext (hmap_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

end AutomaticBPathBridge

/-! ### Non-Degenerate Concrete Benchmark (`k = 2`, `n = 2`) -/

section ConcreteBenchmark

private def twoBitStep : Fin 3 → Fin 2 → Fin 3
  | ⟨2, _⟩, _ => 1
  | ⟨1, _⟩, _ => 0
  | ⟨0, _⟩, _ => 0

private def twoBitDFA : DFA (Fin 2) (Fin 3) where
  step := twoBitStep
  start := 2
  accept := {1}

private theorem twoBitDFA_evalFrom_zero : ∀ w : List (Fin 2), twoBitDFA.evalFrom 0 w = 0
  | [] => rfl
  | _ :: w => twoBitDFA_evalFrom_zero w

/-- Concrete 3-state minimal finite DFA over `Fin 2` recognizing the two-word finite language
`{[0], [1]}` (`n = 2` non-sink states: initial state `2`, accepting state `1`, dead sink `0`). -/
def singleLetterMinimalFiniteDFA : MinimalFiniteDFA 2 (Fin 3) where
  toDFA := twoBitDFA
  isMinimal := by
    refine ⟨fun q ↦ ?_, fun q₁ q₂ hacc ↦ ?_⟩
    · match q with
      | ⟨0, _⟩ => exact ⟨[0, 0], rfl⟩
      | ⟨1, _⟩ => exact ⟨[0], rfl⟩
      | ⟨2, _⟩ => exact ⟨[], rfl⟩
    · have h0 : ([] : List (Fin 2)) ∈ twoBitDFA.acceptsFrom q₁ ↔
          ([] : List (Fin 2)) ∈ twoBitDFA.acceptsFrom q₂ := by rw [hacc]
      have h1 : ([0] : List (Fin 2)) ∈ twoBitDFA.acceptsFrom q₁ ↔
          ([0] : List (Fin 2)) ∈ twoBitDFA.acceptsFrom q₂ := by rw [hacc]
      match q₁, q₂ with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
        simp [DFA.mem_acceptsFrom, twoBitDFA] at h0
      | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ =>
        simp [DFA.mem_acceptsFrom, twoBitDFA, twoBitStep] at h1
  finite_accepts := by
    refine ((Set.finite_singleton [1]).insert [0]).subset fun w hw ↦ ?_
    match w with
    | [] => cases hw
    | [a] =>
      match a with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
    | _ :: _ :: rest =>
      change twoBitDFA.evalFrom 0 rest = 1 at hw
      rw [twoBitDFA_evalFrom_zero rest] at hw
      cases hw

/-- Sanity check: the absorbing dead sink of `singleLetterMinimalFiniteDFA` is state `0`. -/
theorem deadState_singleLetterMinimalFiniteDFA :
    singleLetterMinimalFiniteDFA.deadState (by decide) = 0 := by
  symm
  rw [singleLetterMinimalFiniteDFA.eq_deadState_iff (by decide)]
  ext w
  refine ⟨fun hw ↦ ?_, False.elim⟩
  change twoBitDFA.evalFrom 0 w = 1 at hw
  rw [twoBitDFA_evalFrom_zero w] at hw
  cases hw

end ConcreteBenchmark

end Papers.arxiv_2404_08415
