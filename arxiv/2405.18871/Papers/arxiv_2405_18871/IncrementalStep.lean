module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18871.IncrementalBuilder

import Mathlib.Tactic.Linarith

/-!
# Step Invariants and `replace_or_register` Correctness (`arXiv:2405.18871`)

Establishes the core automaton invariant (`BuilderCoreInv`), the active rightmost-spine invariant
(`BuilderSpineInv`), and full correctness of `replace_or_register` (`replaceOrRegisterAux_spine`)
for Algorithm 1 (Appendix A, `main.tex:588-618`) of Dell'Erba, Li, and Schewe,
*DFAMiner: Mining minimal separating DFAs from labelled samples* (`arXiv:2405.18871`).

## Main definitions

- `spineNodes`, `lastNode`, `pathSteps`, `freshChain`: spine path utilities.
- `BuilderCoreInv`: well-formedness, language recognition, reachability, non-deadness, and
  `Register` minimality invariant of `BuilderState`.
- `BuilderSpineInv`: active unregistered rightmost-path invariant of `BuilderState`.

## Main results

- `not_stateEquiv_of_evalFrom?_nonempty`: no state reaches an equivalent state along a non-empty
  word in a non-dead finite-sample builder.
- `replaceOrRegisterAux_spine`: `replace_or_register` collapses a spine suffix into `Register`
  bottom-up while preserving `BuilderCoreInv` and `BuilderSpineInv`.
-/

public section

namespace Papers.arxiv_2405_18871

universe u

section PathUtils

variable {α : Type u}

/-- List of state identifiers along a spine path starting from `0`. -/
@[expose] def spineNodes (path : List (α × ℕ)) : List ℕ :=
  0 :: path.map Prod.snd

theorem spineNodes_eq (path : List (α × ℕ)) : spineNodes path = 0 :: path.map Prod.snd := rfl

@[simp] theorem spineNodes_nil : spineNodes ([] : List (α × ℕ)) = [0] := rfl

theorem spineNodes_append (p₁ p₂ : List (α × ℕ)) :
    spineNodes (p₁ ++ p₂) = spineNodes p₁ ++ p₂.map Prod.snd := by
  simp [spineNodes]

/-- Last state identifier on a spine path (`0` for the empty path). -/
@[expose] def lastNode (path : List (α × ℕ)) : ℕ :=
  (spineNodes path).getLast (List.cons_ne_nil _ _)

@[simp] theorem lastNode_nil : lastNode ([] : List (α × ℕ)) = 0 := rfl

@[simp] theorem lastNode_append_singleton (p : List (α × ℕ)) (a : α) (r : ℕ) :
    lastNode (p ++ [(a, r)]) = r := by
  simp [lastNode, spineNodes]

theorem mem_spineNodes_lastNode (p : List (α × ℕ)) : lastNode p ∈ spineNodes p :=
  List.getLast_mem _

/-- Sequence of labelled directed edges `(u, a, v)` along a path starting from `start`. -/
@[expose] def pathSteps : ℕ → List (α × ℕ) → List (ℕ × α × ℕ)
  | _, [] => []
  | u, (a, v) :: rest => (u, a, v) :: pathSteps v rest

@[simp] theorem pathSteps_nil (u : ℕ) : pathSteps u ([] : List (α × ℕ)) = [] := rfl

@[simp] theorem pathSteps_cons (u : ℕ) (a : α) (v : ℕ) (rest : List (α × ℕ)) :
    pathSteps u ((a, v) :: rest) = (u, a, v) :: pathSteps v rest := rfl

theorem pathSteps_append (u : ℕ) (p₁ p₂ : List (α × ℕ)) :
    pathSteps u (p₁ ++ p₂) =
      pathSteps u p₁ ++ pathSteps (match p₁.getLast? with | none => u | some x => x.2) p₂ := by
  induction p₁ generalizing u with
  | nil => rfl
  | cons x p₁ ih =>
    rcases x with ⟨a, v⟩
    simp only [List.cons_append, pathSteps]
    cases p₁ with
    | nil => simp [pathSteps]
    | cons y p₁' =>
      have hgl : ((a, v) :: y :: p₁').getLast? =
          some ((y :: p₁').getLast (List.cons_ne_nil _ _)) := by
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      have hgl' : (y :: p₁').getLast? = some ((y :: p₁').getLast (List.cons_ne_nil _ _)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
      have hrec := ih v
      rw [hgl'] at hrec
      rw [hgl]
      exact congrArg ((u, a, v) :: ·) hrec

theorem pathSteps_append_from_zero (p₁ p₂ : List (α × ℕ)) :
    pathSteps 0 (p₁ ++ p₂) = pathSteps 0 p₁ ++ pathSteps (lastNode p₁) p₂ := by
  rw [pathSteps_append]
  congr 1
  cases p₁ with
  | nil => rfl
  | cons x p₁' =>
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x p₁')]
    dsimp only
    congr 1
    simp only [lastNode, spineNodes, List.map_cons, List.getLast_cons_cons]
    have hmap : ((x :: p₁').map Prod.snd).getLast (by simp) =
        ((x :: p₁').getLast (List.cons_ne_nil x p₁')).2 := List.getLast_map (by simp)
    simpa only [List.map_cons] using hmap.symm

theorem mem_pathSteps_nodes {start : ℕ} {p : List (α × ℕ)} {u v : ℕ} {a : α}
    (h : (u, a, v) ∈ pathSteps start p) :
    u ∈ start :: p.map Prod.snd ∧ v ∈ p.map Prod.snd := by
  induction p generalizing start with
  | nil => cases h
  | cons x p ih =>
    rcases x with ⟨b, w⟩
    simp only [pathSteps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · rcases ih h with ⟨hu, hv⟩
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

theorem fst_ne_last_of_mem_pathSteps {start : ℕ} {p : List (α × ℕ)}
    (hnd : (start :: p.map Prod.snd).Nodup) {u v : ℕ} {a : α}
    (h : (u, a, v) ∈ pathSteps start p) :
    u ≠ (start :: p.map Prod.snd).getLast (List.cons_ne_nil _ _) := by
  induction p generalizing start with
  | nil => cases h
  | cons x p ih =>
    rcases x with ⟨b, w⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [pathSteps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · rw [List.map_cons, List.getLast_cons_cons]
      intro hEq
      exact hnd.1 (hEq ▸ List.getLast_mem _)
    · rw [List.map_cons, List.getLast_cons_cons]
      exact ih hnd.2 h

/-- Fresh chain of `(letter, stateId)` pairs allocated by `addSuffix` starting at ID `base`. -/
@[expose] def freshChain (base : ℕ) : List α → List (α × ℕ)
  | [] => []
  | a :: rest => (a, base) :: freshChain (base + 1) rest

@[simp] theorem freshChain_nil (base : ℕ) : freshChain base ([] : List α) = [] := rfl

@[simp] theorem freshChain_cons (base : ℕ) (a : α) (rest : List α) :
    freshChain base (a :: rest) = (a, base) :: freshChain (base + 1) rest := rfl

@[simp] theorem freshChain_map_fst (base : ℕ) (y : List α) :
    (freshChain base y).map Prod.fst = y := by
  induction y generalizing base with
  | nil => rfl
  | cons a y ih => simp [freshChain, ih]

theorem freshChain_map_snd (base : ℕ) (y : List α) :
    (freshChain base y).map Prod.snd = (List.range y.length).map (base + ·) := by
  induction y generalizing base with
  | nil => rfl
  | cons a y ih =>
    simp only [freshChain, List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_map,
      add_zero]
    rw [ih (base + 1)]
    congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    omega

theorem mem_freshChain_snd_iff (base : ℕ) (y : List α) (s : ℕ) :
    s ∈ (freshChain base y).map Prod.snd ↔ base ≤ s ∧ s < base + y.length := by
  rw [freshChain_map_snd, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨s - base, List.mem_range.mpr (by omega), by omega⟩

theorem freshChain_nodup_snd (base : ℕ) (y : List α) :
    ((freshChain base y).map Prod.snd).Nodup := by
  rw [freshChain_map_snd]
  exact List.nodup_range.map (fun _ _ h ↦ Nat.add_left_cancel h)

theorem lastNode_freshChain_nonempty (p : List (α × ℕ)) (base : ℕ) (a : α) (rest : List α) :
    lastNode (p ++ freshChain base (a :: rest)) = base + rest.length := by
  induction rest generalizing p base a with
  | nil => simp [freshChain, lastNode_append_singleton]
  | cons b rest ih =>
    have h1 : p ++ freshChain base (a :: b :: rest) =
        (p ++ [(a, base)]) ++ freshChain (base + 1) (b :: rest) := by
      simp [freshChain]
    rw [h1, ih (p ++ [(a, base)]) (base + 1) b]
    simp only [List.length_cons]
    omega

theorem evalFrom?_mem_states {st : BuilderState α}
    (hclosed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states)
    {p q : ℕ} (hp : p ∈ st.states) {w : List α} (heval : st.evalFrom? p w = some q) :
    q ∈ st.states := by
  induction w generalizing p with
  | nil =>
    simp only [BuilderState.evalFrom?_nil, Option.some.injEq] at heval
    exact heval ▸ hp
  | cons a w ih =>
    rw [BuilderState.evalFrom?_cons] at heval
    cases hstep : st.trans p a with
    | none => simp [hstep] at heval
    | some p' =>
      simp only [hstep, Option.bind_some] at heval
      exact ih (hclosed p hp a p' hstep) heval

theorem eval?_path_eq {st : BuilderState α} {p : List (α × ℕ)}
    (hedges : ∀ u a v, (u, a, v) ∈ pathSteps 0 p → st.trans u a = some v) :
    st.eval? (p.map Prod.fst) = some (lastNode p) := by
  suffices ∀ (start : ℕ) (q : List (α × ℕ)),
      (∀ u a v, (u, a, v) ∈ pathSteps start q → st.trans u a = some v) →
      st.evalFrom? start (q.map Prod.fst) =
        some ((start :: q.map Prod.snd).getLast (List.cons_ne_nil _ _)) from
    this 0 p hedges
  intro start q
  induction q generalizing start with
  | nil => intro _; rfl
  | cons x q ih =>
    rcases x with ⟨a, v⟩
    intro h
    simp only [List.map_cons, BuilderState.evalFrom?_cons]
    have hstep : st.trans start a = some v := h start a v (by simp [pathSteps])
    rw [hstep, Option.bind_some]
    have htail : ∀ u b r, (u, b, r) ∈ pathSteps v q → st.trans u b = some r :=
      fun u b r hm ↦ h u b r (List.mem_cons_of_mem _ hm)
    simpa only [List.getLast_cons_cons] using ih v htail

end PathUtils

section InvariantDefs

variable {α : Type u} [LinearOrder α]

/-- Core automaton invariant maintained throughout Algorithm 1. -/
structure BuilderCoreInv (st : BuilderState α) (U : List (List α × Bool))
    (hU : SampleListSorted U) : Prop where
  /-- Initial state `0` is active. -/
  zero_mem : 0 ∈ st.states
  /-- `Register` is a subset of active states. -/
  reg_sub : st.register ⊆ st.states
  /-- Initial state `0` is never placed in `Register`. -/
  zero_not_reg : 0 ∉ st.register
  /-- Every active state identifier is strictly below `nextId`. -/
  lt_next : ∀ q ∈ st.states, q < st.nextId
  /-- Unallocated identifiers `≥ nextId` have `.dontCare` label and no outgoing transitions. -/
  fresh_clean : ∀ q, st.nextId ≤ q → st.label q = .dontCare ∧ ∀ a, st.trans q a = none
  /-- Active states are closed under transitions. -/
  closed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states
  /-- `Register` is closed under transitions. -/
  reg_closed : ∀ q ∈ st.register, ∀ a r, st.trans q a = some r → r ∈ st.register
  /-- Exact three-valued classification of `U`. -/
  recog : ∀ w : List α, st.classify w = (sampleOfList U hU).classify w
  /-- Every active state is reachable from `0`. -/
  reach : ∀ q ∈ st.states, ∃ w : List α, st.eval? w = some q
  /-- When `U ≠ []`, every active state reaches some classified (`+` or `-`) state. -/
  nonDead : U ≠ [] → ∀ q ∈ st.states, ∃ v : List α, st.classifyFrom q v ≠ .dontCare
  /-- Distinct states in `Register` have distinct suffix-classification functions. -/
  reg_min : ∀ q₁ ∈ st.register, ∀ q₂ ∈ st.register,
    (∀ v, st.classifyFrom q₁ v = st.classifyFrom q₂ v) → q₁ = q₂

/-- Spine invariant describing the unregistered rightmost path `path` of the last inserted word. -/
structure BuilderSpineInv (st : BuilderState α) (path : List (α × ℕ)) : Prop where
  /-- All nodes along the active spine are pairwise distinct. -/
  nodup : (spineNodes path).Nodup
  /-- Active states are the disjoint union of `Register` and the spine nodes. -/
  partition : st.states = st.register ∪ (spineNodes path).toFinset
  /-- `Register` is disjoint from the active spine nodes. -/
  disj : Disjoint st.register (spineNodes path).toFinset
  /-- Every edge of `path` is present in `st.trans`. -/
  edges : ∀ u a v, (u, a, v) ∈ pathSteps 0 path → st.trans u a = some v
  /-- No transition enters the initial state `0`. -/
  no_in_zero : ∀ q ∈ st.states, ∀ c, st.trans q c ≠ some 0
  /-- Each non-root spine node has its spine predecessor as its unique incoming transition. -/
  unique_in : ∀ u a v, (u, a, v) ∈ pathSteps 0 path →
    ∀ q ∈ st.states, ∀ c, st.trans q c = some v → q = u ∧ c = a
  /-- Outgoing transitions from a spine node either go to `Register` on a smaller letter or
  follow the spine edge on the maximal letter. -/
  children_order : ∀ u a v, (u, a, v) ∈ pathSteps 0 path →
    ∀ c r, st.trans u c = some r → (c < a ∧ r ∈ st.register) ∨ (c = a ∧ r = v)
  /-- Any outgoing transition from the leaf of `path` goes into `Register`. -/
  leaf_children_reg : ∀ c r, st.trans (lastNode path) c = some r → r ∈ st.register

theorem builderCoreInv_init :
    BuilderCoreInv (BuilderState.init (α := α)) [] sampleListSorted_nil where
  zero_mem := by simp [BuilderState.init_states]
  reg_sub := Finset.empty_subset _
  zero_not_reg := by simp [BuilderState.init_register]
  lt_next := by
    intro q hq
    simp only [BuilderState.init_states, Finset.mem_singleton] at hq
    subst hq
    exact Nat.zero_lt_one
  fresh_clean := fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩
  closed := fun _ _ _ _ h ↦ by cases h
  reg_closed := fun _ hq ↦ by simp [BuilderState.init_register] at hq
  recog := fun w ↦ by
    have hinit : (BuilderState.init (α := α)).classify w = .dontCare := by
      cases w <;> rfl
    rw [hinit]
    symm
    rw [LabelledSample.classify_eq_dontCare_iff, mem_sampleOfList_pos, mem_sampleOfList_neg]
    simp
  reach := fun q hq ↦ by
    simp only [BuilderState.init_states, Finset.mem_singleton] at hq
    exact ⟨[], by rw [hq]; rfl⟩
  nonDead := fun h ↦ absurd rfl h
  reg_min := fun _ hq ↦ by simp [BuilderState.init_register] at hq

theorem builderSpineInv_init : BuilderSpineInv (BuilderState.init (α := α)) [] where
  nodup := by simp [spineNodes]
  partition := by simp [BuilderState.init_states, BuilderState.init_register, spineNodes]
  disj := Finset.disjoint_empty_left _
  edges := fun _ _ _ h ↦ by cases h
  no_in_zero := fun _ _ _ h ↦ by cases h
  unique_in := fun _ _ _ h ↦ by cases h
  children_order := fun _ _ _ h ↦ by cases h
  leaf_children_reg := fun _ _ h ↦ by cases h

private theorem classifyFrom_len_le {st : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} (hCore : BuilderCoreInv st U hU) {q : ℕ} (hq : q ∈ st.states) :
    ∃ B : ℕ, ∀ v : List α, st.classifyFrom q v ≠ .dontCare → v.length ≤ B := by
  let B := ((sampleOfList U hU).words.image List.length).sup id
  refine ⟨B, fun v hv ↦ ?_⟩
  rcases hCore.reach q hq with ⟨u, hu⟩
  have hcl : (sampleOfList U hU).classify (u ++ v) ≠ .dontCare := by
    rw [← hCore.recog (u ++ v), BuilderState.classify_append, hu]
    exact hv
  rw [LabelledSample.classify_ne_dontCare_iff] at hcl
  have hmem : (u ++ v).length ∈ (sampleOfList U hU).words.image List.length :=
    Finset.mem_image_of_mem List.length hcl
  have hle : (u ++ v).length ≤ B := Finset.le_sup (f := id) hmem
  rw [List.length_append] at hle
  omega

/-- No state in a non-dead finite-sample builder can reach a language-equivalent state via a
non-empty path. -/
theorem not_stateEquiv_of_evalFrom?_nonempty {st : BuilderState α}
    {U : List (List α × Bool)} {hU : SampleListSorted U} (hCore : BuilderCoreInv st U hU)
    (hUne : U ≠ []) {p q : ℕ} (hp : p ∈ st.states) {w : List α} (hw : w ≠ [])
    (heval : st.evalFrom? p w = some q) :
    ¬ (∀ v : List α, st.classifyFrom p v = st.classifyFrom q v) := by
  intro heq
  rcases classifyFrom_len_le hCore hp with ⟨B, hB⟩
  have hq : q ∈ st.states := evalFrom?_mem_states hCore.closed hp heval
  rcases hCore.nonDead hUne q hq with ⟨v₀, hv₀⟩
  have hiter : ∀ k : ℕ, ∃ v : List α, v.length = k * w.length + v₀.length ∧
      st.classifyFrom p v ≠ .dontCare := by
    intro k
    induction k with
    | zero =>
      refine ⟨v₀, by simp, ?_⟩
      rw [heq v₀]
      exact hv₀
    | succ k ih =>
      rcases ih with ⟨v, hvlen, hvcl⟩
      refine ⟨w ++ v, ?_, ?_⟩
      · rw [List.length_append, hvlen, Nat.succ_mul]
        omega
      · rw [BuilderState.classifyFrom_append, heval]
        dsimp only
        rw [← heq v]
        exact hvcl
  rcases hiter (B + 1) with ⟨v, hvlen, hvcl⟩
  have hle := hB v hvcl
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  nlinarith

/-- In a `BuilderSpineInv` state, the unique word reaching `lastNode p` (for `p <+: path`) from
`0` is `p.map Prod.fst`. -/
theorem eq_prefix_of_eval?_eq_lastNode {st : BuilderState α} {path : List (α × ℕ)}
    (h0 : 0 ∈ st.states)
    (hclosed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states)
    (hSpine : BuilderSpineInv st path) :
    ∀ p : List (α × ℕ), p <+: path →
      ∀ w : List α, st.eval? w = some (lastNode p) → w = p.map Prod.fst := by
  intro p hp
  induction p using List.reverseRecOn with
  | nil =>
    intro w hw
    rw [lastNode_nil] at hw
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w' c =>
      rw [BuilderState.eval?_eq_evalFrom?, BuilderState.evalFrom?_append] at hw
      cases hev : st.evalFrom? 0 w' with
      | none => simp [hev] at hw
      | some s =>
        simp only [hev, Option.bind_some, BuilderState.evalFrom?_cons,
          BuilderState.evalFrom?_nil] at hw
        cases htr : st.trans s c with
        | none => simp [htr] at hw
        | some t =>
          simp only [htr, Option.bind_some, Option.some.injEq] at hw
          subst hw
          exact absurd htr (hSpine.no_in_zero s (evalFrom?_mem_states hclosed h0 hev) c)
  | append_singleton p' x ih =>
    rcases x with ⟨a, v⟩
    rcases hp with ⟨rest, hpath⟩
    intro w hw
    rw [lastNode_append_singleton] at hw
    have hstep_mem : (lastNode p', a, v) ∈ pathSteps 0 path := by
      rw [← hpath, List.append_assoc, pathSteps_append_from_zero]
      simp
    cases w using List.reverseRecOn with
    | nil =>
      simp only [BuilderState.eval?_nil, Option.some.injEq] at hw
      have hnd := hSpine.nodup
      rw [spineNodes, List.nodup_cons] at hnd
      have hv_in : v ∈ path.map Prod.snd := by rw [← hpath]; simp
      exact absurd (hw ▸ hv_in) hnd.1
    | append_singleton w' c =>
      rw [BuilderState.eval?_eq_evalFrom?, BuilderState.evalFrom?_append] at hw
      cases hev : st.evalFrom? 0 w' with
      | none => simp [hev] at hw
      | some s =>
        simp only [hev, Option.bind_some, BuilderState.evalFrom?_cons,
          BuilderState.evalFrom?_nil] at hw
        cases htr : st.trans s c with
        | none => simp [htr] at hw
        | some t =>
          simp only [htr, Option.bind_some, Option.some.injEq] at hw
          subst t
          have hs_mem : s ∈ st.states := evalFrom?_mem_states hclosed h0 hev
          rcases hSpine.unique_in (lastNode p') a v hstep_mem s hs_mem c htr with ⟨hsEq, hcEq⟩
          subst s; subst c
          have hp'_pre : p' <+: path :=
            (List.prefix_append p' [(a, v)]).trans ⟨rest, hpath⟩
          have hw' : w' = p'.map Prod.fst := ih hp'_pre w' hev
          simp [hw']

private theorem update_edge_preserves {st : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} (hCore : BuilderCoreInv st U hU) (hUne : U ≠ [])
    {p q r : ℕ} {a : α}
    (hr : r ∈ st.states) (hr0 : r ≠ 0)
    (hp_not_reg : p ∉ st.register) (hr_not_reg : r ∉ st.register)
    (hedge : st.trans p a = some r)
    (hunique : ∀ s ∈ st.states, ∀ c, st.trans s c = some r → s = p ∧ c = a)
    (hq_reg : q ∈ st.register)
    (hequiv : st.label q = st.label r ∧ ∀ c, st.trans q c = st.trans r c) :
    let st₂ : BuilderState α :=
      { st with
        states := st.states.erase r
        trans := fun s c ↦ if s = p ∧ c = a then some q else st.trans s c }
    (∀ s ∈ st.register, ∀ w, st₂.evalFrom? s w = st.evalFrom? s w) ∧
    (∀ s ∈ st₂.states, ∀ w, st₂.classifyFrom s w = st.classifyFrom s w) ∧
    (∀ s ∈ st₂.states, ∃ w, st₂.eval? w = some s) := by
  intro st₂
  have hreg_eval : ∀ s ∈ st.register, ∀ w, st₂.evalFrom? s w = st.evalFrom? s w := by
    intro s hs w
    induction w generalizing s with
    | nil => rfl
    | cons c w ih =>
      rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons]
      have hne : s ≠ p := fun h ↦ hp_not_reg (h ▸ hs)
      have htr : st₂.trans s c = st.trans s c := by simp [st₂, hne]
      rw [htr]
      cases hstep : st.trans s c with
      | none => rfl
      | some t => exact ih t (hCore.reg_closed s hs c t hstep)
  have hqr_cl : ∀ w, st.classifyFrom q w = st.classifyFrom r w := by
    intro w
    cases w with
    | nil => exact hequiv.1
    | cons c w =>
      rw [BuilderState.classifyFrom_cons, BuilderState.classifyFrom_cons, hequiv.2 c]
  have hqr_cl2 : ∀ w, st₂.classifyFrom q w = st.classifyFrom r w := by
    intro w
    rw [BuilderState.classifyFrom_eq_elim, hreg_eval q hq_reg w]
    exact hqr_cl w
  have hcl : ∀ w, ∀ s ∈ st₂.states, st₂.classifyFrom s w = st.classifyFrom s w := by
    intro w
    induction w with
    | nil => intro s _; rfl
    | cons c w ih =>
      intro s hs
      have hs_orig : s ∈ st.states := Finset.mem_of_mem_erase hs
      rw [BuilderState.classifyFrom_cons, BuilderState.classifyFrom_cons]
      by_cases hpa : s = p ∧ c = a
      · rcases hpa with ⟨hsEq, hcEq⟩
        subst s; subst c
        have htr : st₂.trans p a = some q := by simp [st₂]
        rw [htr, hedge]
        exact hqr_cl2 w
      · have htr : st₂.trans s c = st.trans s c := by simp [st₂, hpa]
        rw [htr]
        cases hstep : st.trans s c with
        | none => rfl
        | some t =>
          have ht_orig : t ∈ st.states := hCore.closed s hs_orig c t hstep
          have ht_ne : t ≠ r := fun htEq ↦ hpa (hunique s hs_orig c (htEq ▸ hstep))
          exact ih t (Finset.mem_erase.mpr ⟨ht_ne, ht_orig⟩)
  have hnot_r_to_q : ∀ w : List α, st.evalFrom? r w ≠ some q := by
    intro w hw
    cases w with
    | nil =>
      simp only [BuilderState.evalFrom?_nil, Option.some.injEq] at hw
      exact hr_not_reg (hw ▸ hq_reg)
    | cons c w' =>
      exact not_stateEquiv_of_evalFrom?_nonempty hCore hUne hr (List.cons_ne_nil c w') hw
        (fun v ↦ (hqr_cl v).symm)
  have havoid : ∀ (w : List α) (s t : ℕ), s ∈ st.states → s ≠ r →
      st.evalFrom? s w = some t →
      (∀ u₁ u₂, u₁ ++ u₂ = w → st.evalFrom? s u₁ ≠ some r) →
      st₂.evalFrom? s w = some t := by
    intro w
    induction w with
    | nil => intro s t _ _ hev _; exact hev
    | cons c w ih =>
      intro s t hs hsr hev hno
      rw [BuilderState.evalFrom?_cons] at hev ⊢
      cases hstep : st.trans s c with
      | none => simp [hstep] at hev
      | some s' =>
        simp only [hstep, Option.bind_some] at hev
        have hs'_ne : s' ≠ r := by
          intro hEq
          apply hno [c] w rfl
          rw [BuilderState.evalFrom?_cons, hstep, Option.bind_some, BuilderState.evalFrom?_nil, hEq]
        have hpa : ¬ (s = p ∧ c = a) := by
          rintro ⟨hsEq, hcEq⟩
          subst hsEq; subst hcEq
          rw [hedge, Option.some.injEq] at hstep
          exact hs'_ne hstep.symm
        have htr : st₂.trans s c = some s' := by simp [st₂, hpa, hstep]
        rw [htr, Option.bind_some]
        refine ih s' t (hCore.closed s hs c s' hstep) hs'_ne hev (fun u₁ u₂ hu ↦ ?_)
        intro hbad
        apply hno (c :: u₁) u₂ (by simp [hu])
        rw [BuilderState.evalFrom?_cons, hstep, Option.bind_some]
        exact hbad
  have hq_reach2 : ∃ wq : List α, st₂.eval? wq = some q := by
    rcases hCore.reach q (hCore.reg_sub hq_reg) with ⟨wq, hwq⟩
    refine ⟨wq, havoid wq 0 q hCore.zero_mem hr0.symm hwq (fun u₁ u₂ hu hbad ↦ ?_)⟩
    rw [← hu, BuilderState.eval?_eq_evalFrom?, BuilderState.evalFrom?_append, hbad,
      Option.bind_some] at hwq
    exact hnot_r_to_q u₂ hwq
  have hreach2 : ∀ s ∈ st₂.states, ∃ w, st₂.eval? w = some s := by
    intro s hs
    have hs_orig : s ∈ st.states := Finset.mem_of_mem_erase hs
    have hs_ne : s ≠ r := (Finset.mem_erase.mp hs).1
    rcases hCore.reach s hs_orig with ⟨ws, hws⟩
    by_cases hvisit : ∃ u₁ u₂, u₁ ++ u₂ = ws ∧ st.eval? u₁ = some r
    · rcases hvisit with ⟨u₁, u₂, hu, hu1⟩
      rw [BuilderState.eval?_eq_evalFrom?] at hu1 hws
      rw [← hu, BuilderState.evalFrom?_append, hu1, Option.bind_some] at hws
      cases u₂ with
      | nil =>
        simp only [BuilderState.evalFrom?_nil, Option.some.injEq] at hws
        exact absurd hws.symm hs_ne
      | cons c u₂' =>
        have hqs : st.evalFrom? q (c :: u₂') = some s := by
          rw [BuilderState.evalFrom?_cons, hequiv.2 c, ← BuilderState.evalFrom?_cons]
          exact hws
        rcases hq_reach2 with ⟨wq, hwq⟩
        rw [BuilderState.eval?_eq_evalFrom?] at hwq
        refine ⟨wq ++ c :: u₂', ?_⟩
        rw [BuilderState.eval?_eq_evalFrom?, BuilderState.evalFrom?_append, hwq, Option.bind_some,
          hreg_eval q hq_reg, hqs]
    · push Not at hvisit
      exact ⟨ws, havoid ws 0 s hCore.zero_mem hr0.symm hws hvisit⟩
  exact ⟨hreg_eval, fun s hs w ↦ hcl w s hs, hreach2⟩

private theorem replaceOrRegister_merge_step {st₁ : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} {p₁ : List (α × ℕ)} {a : α} {r q : ℕ}
    (hUne : U ≠ []) (hCore₁ : BuilderCoreInv st₁ U hU)
    (hSpine₁ : BuilderSpineInv st₁ (p₁ ++ [(a, r)]))
    (hq_reg : q ∈ st₁.register)
    (hequiv : st₁.label q = st₁.label r ∧ ∀ c, st₁.trans q c = st₁.trans r c) :
    let st₂ : BuilderState α :=
      { st₁ with
        states := st₁.states.erase r
        trans := fun s c ↦ if s = lastNode p₁ ∧ c = a then some q else st₁.trans s c }
    BuilderCoreInv st₂ U hU ∧ BuilderSpineInv st₂ p₁ ∧
    st₂.states.card ≤ st₁.states.card ∧
    (∀ c t, st₂.trans (lastNode p₁) c = some t → c ≤ a) := by
  intro st₂
  have hsn_eq : spineNodes (p₁ ++ [(a, r)]) = spineNodes p₁ ++ [r] := by simp [spineNodes]
  have hnd_app : (spineNodes p₁ ++ [r]).Nodup := hsn_eq ▸ hSpine₁.nodup
  have hnd₁ : (spineNodes p₁).Nodup := (List.nodup_append.mp hnd_app).1
  have hr_not_p₁ : r ∉ spineNodes p₁ := fun hr_in ↦
    (List.nodup_append.mp hnd_app).2.2 r hr_in r List.mem_cons_self rfl
  have hr0 : r ≠ 0 := fun h ↦ hr_not_p₁ (h ▸ List.mem_cons_self)
  have hr_in_sn : r ∈ (spineNodes (p₁ ++ [(a, r)])).toFinset := by rw [hsn_eq]; simp
  have hp_in_sn : lastNode p₁ ∈ (spineNodes (p₁ ++ [(a, r)])).toFinset := by
    rw [hsn_eq]; simp [mem_spineNodes_lastNode]
  have hr_states : r ∈ st₁.states := by
    rw [hSpine₁.partition]; exact Finset.mem_union_right _ hr_in_sn
  have hp_states : lastNode p₁ ∈ st₁.states := by
    rw [hSpine₁.partition]; exact Finset.mem_union_right _ hp_in_sn
  have hr_not_reg : r ∉ st₁.register := Finset.disjoint_right.mp hSpine₁.disj hr_in_sn
  have hp_not_reg : lastNode p₁ ∉ st₁.register := Finset.disjoint_right.mp hSpine₁.disj hp_in_sn
  have hstep₁ : (lastNode p₁, a, r) ∈ pathSteps 0 (p₁ ++ [(a, r)]) := by
    rw [pathSteps_append_from_zero]; simp [pathSteps]
  have hedge₁ : st₁.trans (lastNode p₁) a = some r := hSpine₁.edges _ _ _ hstep₁
  have hdisj₁ : Disjoint st₁.register (spineNodes p₁).toFinset := by
    refine Finset.disjoint_right.mpr (fun x hx ↦ Finset.disjoint_right.mp hSpine₁.disj ?_)
    rw [hsn_eq]; simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx
  have hpres := update_edge_preserves hCore₁ hUne hr_states hr0 hp_not_reg hr_not_reg
    hedge₁ (hSpine₁.unique_in _ _ _ hstep₁) hq_reg hequiv
  rcases hpres with ⟨_, hcl₂, hreach₂⟩
  have hpart₂ : st₂.states = st₁.register ∪ (spineNodes p₁).toFinset := by
    ext s
    simp only [st₂, Finset.mem_erase, hSpine₁.partition, hsn_eq, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsr, hreg | hp1 | rfl⟩
      · exact Or.inl hreg
      · exact Or.inr hp1
      · exact absurd rfl hsr
    · rintro (hreg | hp1)
      · exact ⟨fun h ↦ hr_not_reg (h ▸ hreg), Or.inl hreg⟩
      · exact ⟨fun h ↦ hr_not_p₁ (List.mem_toFinset.mp (h ▸ hp1)), Or.inr (Or.inl hp1)⟩
  have hCore₂ : BuilderCoreInv st₂ U hU :=
    { zero_mem := Finset.mem_erase.mpr ⟨hr0.symm, hCore₁.zero_mem⟩
      reg_sub := fun s hs ↦ Finset.mem_erase.mpr ⟨fun h ↦ hr_not_reg (h ▸ hs), hCore₁.reg_sub hs⟩
      zero_not_reg := hCore₁.zero_not_reg
      lt_next := fun s hs ↦ hCore₁.lt_next s (Finset.mem_of_mem_erase hs)
      fresh_clean := fun s hs ↦ by
        refine ⟨(hCore₁.fresh_clean s hs).1, fun c ↦ ?_⟩
        have hne : s ≠ lastNode p₁ := ne_of_gt (lt_of_lt_of_le (hCore₁.lt_next _ hp_states) hs)
        simp only [st₂, hne, false_and, ↓reduceIte]
        exact (hCore₁.fresh_clean s hs).2 c
      closed := fun s hs c t htr ↦ by
        dsimp only [st₂] at htr
        split_ifs at htr with hpa
        · simp only [Option.some.injEq] at htr
          subst htr
          exact Finset.mem_erase.mpr ⟨fun h ↦ hr_not_reg (h ▸ hq_reg), hCore₁.reg_sub hq_reg⟩
        · have hs₁ := Finset.mem_of_mem_erase hs
          have ht₁ := hCore₁.closed s hs₁ c t htr
          have htr_ne : t ≠ r := fun h ↦ hpa (hSpine₁.unique_in _ _ _ hstep₁ s hs₁ c (h ▸ htr))
          exact Finset.mem_erase.mpr ⟨htr_ne, ht₁⟩
      reg_closed := fun s hs c t htr ↦ by
        have hne : s ≠ lastNode p₁ := fun h ↦ hp_not_reg (h ▸ hs)
        simp only [st₂, hne, false_and, ↓reduceIte] at htr
        exact hCore₁.reg_closed s hs c t htr
      recog := fun w ↦ by
        rw [BuilderState.classify_eq_classifyFrom,
          hcl₂ 0 (Finset.mem_erase.mpr ⟨hr0.symm, hCore₁.zero_mem⟩) w]
        exact hCore₁.recog w
      reach := hreach₂
      nonDead := fun hne s hs ↦ by
        rcases hCore₁.nonDead hne s (Finset.mem_of_mem_erase hs) with ⟨v, hv⟩
        exact ⟨v, by rw [hcl₂ s hs v]; exact hv⟩
      reg_min := fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have hq₁_s : q₁ ∈ st₂.states :=
          Finset.mem_erase.mpr ⟨fun h ↦ hr_not_reg (h ▸ hq₁), hCore₁.reg_sub hq₁⟩
        have hq₂_s : q₂ ∈ st₂.states :=
          Finset.mem_erase.mpr ⟨fun h ↦ hr_not_reg (h ▸ hq₂), hCore₁.reg_sub hq₂⟩
        refine hCore₁.reg_min q₁ hq₁ q₂ hq₂ (fun v ↦ ?_)
        rw [← hcl₂ q₁ hq₁_s v, ← hcl₂ q₂ hq₂_s v]
        exact heq v }
  have hSpine₂ : BuilderSpineInv st₂ p₁ :=
    { nodup := hnd₁
      partition := hpart₂
      disj := hdisj₁
      edges := fun u c v hmem ↦ by
        have hne : u ≠ lastNode p₁ := fst_ne_last_of_mem_pathSteps hnd₁ hmem
        simp only [st₂, hne, false_and, ↓reduceIte]
        exact hSpine₁.edges u c v (by
          rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem)
      no_in_zero := fun s hs c htr ↦ by
        dsimp only [st₂] at htr
        split_ifs at htr with hpa
        · simp only [Option.some.injEq] at htr
          exact hCore₁.zero_not_reg (htr ▸ hq_reg)
        · exact hSpine₁.no_in_zero s (Finset.mem_of_mem_erase hs) c htr
      unique_in := fun u c v hmem s hs d htr ↦ by
        dsimp only [st₂] at htr
        split_ifs at htr with hpa
        · simp only [Option.some.injEq] at htr
          have hv_in : v ∈ (spineNodes p₁).toFinset := by
            rw [List.mem_toFinset, spineNodes]
            exact List.mem_cons_of_mem _ (mem_pathSteps_nodes hmem).2
          exact absurd (htr ▸ hq_reg) (Finset.disjoint_right.mp hdisj₁ hv_in)
        · exact hSpine₁.unique_in u c v
            (by rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem)
            s (Finset.mem_of_mem_erase hs) d htr
      children_order := fun u c v hmem d t htr ↦ by
        have hne : u ≠ lastNode p₁ := fst_ne_last_of_mem_pathSteps hnd₁ hmem
        simp only [st₂, hne, false_and, ↓reduceIte] at htr
        exact hSpine₁.children_order u c v
          (by rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem) d t htr
      leaf_children_reg := fun c t htr ↦ by
        dsimp only [st₂] at htr
        split_ifs at htr with hpa
        · simp only [Option.some.injEq] at htr
          exact htr ▸ hq_reg
        · rcases hSpine₁.children_order _ _ _ hstep₁ c t htr with ⟨_, ht⟩ | ⟨hc, _⟩
          · exact ht
          · exact absurd ⟨rfl, hc⟩ hpa }
  refine ⟨hCore₂, hSpine₂, Finset.card_erase_le, fun c t htr ↦ ?_⟩
  dsimp only [st₂] at htr
  split_ifs at htr with hpa
  · exact le_of_eq hpa.2
  · rcases hSpine₁.children_order _ _ _ hstep₁ c t htr with ⟨hlt, _⟩ | ⟨hc, _⟩
    · exact le_of_lt hlt
    · exact absurd ⟨rfl, hc⟩ hpa

private theorem replaceOrRegister_insert_step {st₁ : BuilderState α} {U : List (List α × Bool)}
    {hU : SampleListSorted U} {p₁ : List (α × ℕ)} {a : α} {r : ℕ}
    (hUne : U ≠ []) (hCore₁ : BuilderCoreInv st₁ U hU)
    (hSpine₁ : BuilderSpineInv st₁ (p₁ ++ [(a, r)]))
    (hnone : ∀ q ∈ st₁.register,
      ¬ (st₁.label q = st₁.label r ∧ ∀ c, st₁.trans q c = st₁.trans r c)) :
    let st₂ : BuilderState α := { st₁ with register := insert r st₁.register }
    BuilderCoreInv st₂ U hU ∧ BuilderSpineInv st₂ p₁ ∧
    (∀ c t, st₂.trans (lastNode p₁) c = some t → c ≤ a) := by
  intro st₂
  have hev_eq : ∀ s w, st₂.evalFrom? s w = st₁.evalFrom? s w := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons c w ih =>
      rw [BuilderState.evalFrom?_cons, BuilderState.evalFrom?_cons]
      change (st₁.trans s c).bind (fun q' ↦ st₂.evalFrom? q' w) = _
      cases st₁.trans s c with
      | none => rfl
      | some t => exact ih t
  have hcl_eq : ∀ s w, st₂.classifyFrom s w = st₁.classifyFrom s w := fun s w ↦ by
    rw [BuilderState.classifyFrom_eq_elim, BuilderState.classifyFrom_eq_elim, hev_eq]
  have hsn_eq : spineNodes (p₁ ++ [(a, r)]) = spineNodes p₁ ++ [r] := by simp [spineNodes]
  have hnd_app : (spineNodes p₁ ++ [r]).Nodup := hsn_eq ▸ hSpine₁.nodup
  have hnd₁ : (spineNodes p₁).Nodup := (List.nodup_append.mp hnd_app).1
  have hr_not_p₁ : r ∉ spineNodes p₁ := fun hr_in ↦
    (List.nodup_append.mp hnd_app).2.2 r hr_in r List.mem_cons_self rfl
  have hr0 : r ≠ 0 := fun h ↦ hr_not_p₁ (h ▸ List.mem_cons_self)
  have hr_states : r ∈ st₁.states := by
    rw [hSpine₁.partition]; exact Finset.mem_union_right _ (by rw [hsn_eq]; simp)
  have hstep₁ : (lastNode p₁, a, r) ∈ pathSteps 0 (p₁ ++ [(a, r)]) := by
    rw [pathSteps_append_from_zero]; simp [pathSteps]
  have hr_children_reg : ∀ c t, st₁.trans r c = some t → t ∈ st₁.register := by
    intro c t htr
    exact hSpine₁.leaf_children_reg c t (by rwa [lastNode_append_singleton])
  have hdisj₁ : Disjoint st₁.register (spineNodes p₁).toFinset := by
    refine Finset.disjoint_right.mpr (fun x hx ↦ Finset.disjoint_right.mp hSpine₁.disj ?_)
    rw [hsn_eq]; simp only [List.toFinset_append, Finset.mem_union]; exact Or.inl hx
  have hpart₂ : st₂.states = st₂.register ∪ (spineNodes p₁).toFinset := by
    ext s
    simp only [st₂, hSpine₁.partition, hsn_eq, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hdisj₂ : Disjoint st₂.register (spineNodes p₁).toFinset := by
    refine Finset.disjoint_left.mpr (fun s hs ↦ ?_)
    simp only [st₂, Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · simp [hr_not_p₁]
    · exact Finset.disjoint_left.mp hdisj₁ hs
  have hr_ineq : ∀ q ∈ st₁.register, ¬ (∀ v, st₁.classifyFrom q v = st₁.classifyFrom r v) := by
    intro q hq heq
    have hlbl : st₁.label q = st₁.label r := heq []
    have htr : ∀ c : α, st₁.trans q c = st₁.trans r c := by
      intro c
      cases hqc : st₁.trans q c with
      | none =>
        cases hrc : st₁.trans r c with
        | none => rfl
        | some t =>
          rcases hCore₁.nonDead hUne t (hCore₁.closed r hr_states c t hrc) with ⟨v, hv⟩
          have hcv := heq (c :: v)
          rw [BuilderState.classifyFrom_cons, BuilderState.classifyFrom_cons, hqc, hrc] at hcv
          exact absurd hcv.symm hv
      | some t₁ =>
        cases hrc : st₁.trans r c with
        | none =>
          rcases hCore₁.nonDead hUne t₁
            (hCore₁.closed q (hCore₁.reg_sub hq) c t₁ hqc) with ⟨v, hv⟩
          have hcv := heq (c :: v)
          rw [BuilderState.classifyFrom_cons, BuilderState.classifyFrom_cons, hqc, hrc] at hcv
          exact absurd hcv hv
        | some t₂ =>
          congr 1
          refine hCore₁.reg_min t₁ (hCore₁.reg_closed q hq c t₁ hqc) t₂
            (hr_children_reg c t₂ hrc) (fun v ↦ ?_)
          have hcv := heq (c :: v)
          rw [BuilderState.classifyFrom_cons, BuilderState.classifyFrom_cons, hqc, hrc] at hcv
          exact hcv
    exact hnone q hq ⟨hlbl, htr⟩
  have hCore₂ : BuilderCoreInv st₂ U hU :=
    { zero_mem := hCore₁.zero_mem
      reg_sub := Finset.insert_subset_iff.mpr ⟨hr_states, hCore₁.reg_sub⟩
      zero_not_reg := fun h ↦ by
        simp only [st₂, Finset.mem_insert] at h
        rcases h with h0r | h0reg
        · exact hr0 h0r.symm
        · exact hCore₁.zero_not_reg h0reg
      lt_next := hCore₁.lt_next
      fresh_clean := hCore₁.fresh_clean
      closed := hCore₁.closed
      reg_closed := fun s hs c t htr ↦ by
        simp only [st₂, Finset.mem_insert] at hs ⊢
        rcases hs with rfl | hs
        · exact Or.inr (hr_children_reg c t htr)
        · exact Or.inr (hCore₁.reg_closed s hs c t htr)
      recog := fun w ↦ by
        rw [BuilderState.classify_eq_classifyFrom, hcl_eq 0 w]
        exact hCore₁.recog w
      reach := fun s hs ↦ by
        rcases hCore₁.reach s hs with ⟨w, hw⟩
        exact ⟨w, (hev_eq 0 w).trans hw⟩
      nonDead := fun hne s hs ↦ by
        rcases hCore₁.nonDead hne s hs with ⟨v, hv⟩
        exact ⟨v, by rw [hcl_eq s v]; exact hv⟩
      reg_min := fun q₁ hq₁ q₂ hq₂ heq ↦ by
        have heq₁ : ∀ v, st₁.classifyFrom q₁ v = st₁.classifyFrom q₂ v := fun v ↦ by
          rw [← hcl_eq q₁ v, ← hcl_eq q₂ v]; exact heq v
        simp only [st₂, Finset.mem_insert] at hq₁ hq₂
        rcases hq₁ with rfl | hq₁ <;> rcases hq₂ with rfl | hq₂
        · rfl
        · exact absurd (fun v ↦ (heq₁ v).symm) (hr_ineq q₂ hq₂)
        · exact absurd heq₁ (hr_ineq q₁ hq₁)
        · exact hCore₁.reg_min q₁ hq₁ q₂ hq₂ heq₁ }
  have hSpine₂ : BuilderSpineInv st₂ p₁ :=
    { nodup := hnd₁
      partition := hpart₂
      disj := hdisj₂
      edges := fun u c v hmem ↦ hSpine₁.edges u c v
        (by rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem)
      no_in_zero := hSpine₁.no_in_zero
      unique_in := fun u c v hmem ↦ hSpine₁.unique_in u c v
        (by rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem)
      children_order := fun u c v hmem d t htr ↦ by
        rcases hSpine₁.children_order u c v
          (by rw [pathSteps_append_from_zero]; exact List.mem_append_left _ hmem) d t htr
          with ⟨hlt, ht⟩ | hEq
        · exact Or.inl ⟨hlt, Finset.mem_insert_of_mem ht⟩
        · exact Or.inr hEq
      leaf_children_reg := fun c t htr ↦ by
        rcases hSpine₁.children_order _ _ _ hstep₁ c t htr with ⟨_, ht⟩ | ⟨_, ht⟩
        · exact Finset.mem_insert_of_mem ht
        · exact ht ▸ Finset.mem_insert_self r _ }
  refine ⟨hCore₂, hSpine₂, fun c t htr ↦ ?_⟩
  rcases hSpine₁.children_order _ _ _ hstep₁ c t htr with ⟨hlt, _⟩ | ⟨hc, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq hc

/-- Core correctness lemma for `replace_or_register` (`main.tex:605-616`). -/
theorem replaceOrRegisterAux_spine [Fintype α] {U : List (List α × Bool)}
    {hU : SampleListSorted U} (hUne : U ≠ []) :
    ∀ (p₂ : List (α × ℕ)) (fuel : ℕ) (st : BuilderState α) (p₁ : List (α × ℕ))
      (hp₂ : p₂ ≠ []), p₂.length ≤ fuel →
      BuilderCoreInv st U hU → BuilderSpineInv st (p₁ ++ p₂) →
      (∀ c, st.trans (lastNode (p₁ ++ p₂)) c = none) →
      let st' := BuilderState.replaceOrRegisterAux fuel st (lastNode p₁)
      BuilderCoreInv st' U hU ∧
      BuilderSpineInv st' p₁ ∧
      st'.nextId = st.nextId ∧
      st'.states.card ≤ st.states.card ∧
      (∀ c r, st'.trans (lastNode p₁) c = some r → c ≤ (p₂.head hp₂).1) := by
  intro p₂
  induction p₂ with
  | nil => intro _ _ _ hp₂; exact absurd rfl hp₂
  | cons head rest ih =>
    rcases head with ⟨a, r⟩
    intro fuel st p₁ _ hfuel hCore hSpine hleaf
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hp_step : (lastNode p₁, a, r) ∈ pathSteps 0 (p₁ ++ (a, r) :: rest) := by
        rw [pathSteps_append_from_zero]; simp [pathSteps]
      have hedge : st.trans (lastNode p₁) a = some r := hSpine.edges _ _ _ hp_step
      have hlast : st.lastChild? (lastNode p₁) = some (a, r) := by
        refine st.lastChild?_eq_some_of_max hedge (fun c hc ↦ ?_)
        rcases Option.isSome_iff_exists.mp hc with ⟨t, ht⟩
        rcases hSpine.children_order _ _ _ hp_step c t ht with ⟨hlt, _⟩ | ⟨hc, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq hc
      let st₁ := if st.hasChildren r then BuilderState.replaceOrRegisterAux fuel' st r else st
      have hst₁_inv :
          BuilderCoreInv st₁ U hU ∧ BuilderSpineInv st₁ (p₁ ++ [(a, r)]) ∧
          st₁.nextId = st.nextId ∧ st₁.states.card ≤ st.states.card := by
        dsimp only [st₁]
        cases rest with
        | nil =>
          have hlast_r : lastNode (p₁ ++ [(a, r)]) = r := lastNode_append_singleton p₁ a r
          rw [hlast_r] at hleaf
          have hch : st.hasChildren r = false := (st.hasChildren_eq_false_iff r).mpr hleaf
          have hst₁_eq : (if st.hasChildren r = true then
              BuilderState.replaceOrRegisterAux fuel' st r else st) = st := by
            simp [hch]
          rw [hst₁_eq]
          exact ⟨hCore, hSpine, rfl, le_refl _⟩
        | cons next rest' =>
          have h1 : p₁ ++ (a, r) :: next :: rest' = (p₁ ++ [(a, r)]) ++ (next :: rest') := by simp
          have hr_step : (r, next.1, next.2) ∈ pathSteps 0 (p₁ ++ (a, r) :: next :: rest') := by
            rw [h1, pathSteps_append_from_zero, lastNode_append_singleton]; simp [pathSteps]
          have hr_ch : st.hasChildren r = true :=
            (st.hasChildren_eq_true_iff r).mpr ⟨next.1, next.2, hSpine.edges _ _ _ hr_step⟩
          simp only [hr_ch, ↓reduceIte]
          rw [h1] at hSpine hleaf
          have hlen' : (next :: rest').length ≤ fuel' := by
            simp only [List.length_cons] at hfuel ⊢; omega
          have hrec := ih fuel' st (p₁ ++ [(a, r)]) (List.cons_ne_nil _ _) hlen' hCore hSpine hleaf
          rw [lastNode_append_singleton] at hrec
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1⟩
      rcases hst₁_inv with ⟨hCore₁, hSpine₁, hnext₁, hcard₁⟩
      have hbody : BuilderState.replaceOrRegisterAux (fuel' + 1) st (lastNode p₁) =
          match st₁.findEquivInRegister r with
          | some q =>
            { st₁ with
              states := st₁.states.erase r
              trans := fun s c ↦ if s = lastNode p₁ ∧ c = a then some q else st₁.trans s c }
          | none =>
            { st₁ with register := insert r st₁.register } := by
        rw [BuilderState.replaceOrRegisterAux_succ, hlast]
        rfl
      dsimp only
      rw [hbody]
      cases hfind : st₁.findEquivInRegister r with
      | some q =>
        rcases st₁.findEquivInRegister_eq_some_iff hfind with ⟨hq_reg, hq_lbl, hq_tr⟩
        rcases replaceOrRegister_merge_step hUne hCore₁ hSpine₁ hq_reg ⟨hq_lbl, hq_tr⟩
          with ⟨hC, hS, hcard₂, hout⟩
        exact ⟨hC, hS, hnext₁, le_trans hcard₂ hcard₁, hout⟩
      | none =>
        have hnone := (st₁.findEquivInRegister_eq_none_iff r).mp hfind
        rcases replaceOrRegister_insert_step hUne hCore₁ hSpine₁ hnone with ⟨hC, hS, hout⟩
        exact ⟨hC, hS, hnext₁, hcard₁, hout⟩

end InvariantDefs

end Papers.arxiv_2405_18871
