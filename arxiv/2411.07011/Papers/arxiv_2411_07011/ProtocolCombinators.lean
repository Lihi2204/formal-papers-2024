module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.ClusterPrimitives

/-!
# Reusable `KT1Protocol` Combinators

Lightweight, message-preserving protocol combinators for composing multi-phase `KT1` LOCAL
algorithms across the neighborhood-cover, randomized BFS/leader-election, and deterministic
spanner/BFS/leader-election modules:

- `KT1Protocol.mapOutput`: post-compose outputs without changing communication.
- `KT1Protocol.preMap`: transform initial inputs using local `(myId, nbrIds, x)`.
- `KT1Protocol.postMap`: transform outputs using local `(myId, nbrIds, out)`.
- `KT1Protocol.carry`: thread an untouched local value alongside a protocol.
- `KT1Protocol.multiplexWithTags`: parallel passive-tag multiplexing exposing `knownTags`.
- `KT1Protocol.passive_all_run`: all-passive execution stays at initial state and sends zero
  messages.

## Main definitions

- `Papers.arxiv_2411_07011.KT1Protocol.mapOutput`
- `Papers.arxiv_2411_07011.KT1Protocol.preMap`
- `Papers.arxiv_2411_07011.KT1Protocol.postMap`
- `Papers.arxiv_2411_07011.KT1Protocol.carry`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplexWithTags`

## Main results

- `Papers.arxiv_2411_07011.KT1Protocol.multiplexWithTags_run_snd`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplexWithTags_mem_knownTags_of_output_ne`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplexWithTags_totalMessages_le`
- `Papers.arxiv_2411_07011.KT1Protocol.passive_all_run`
-/

public section

namespace Papers.arxiv_2411_07011

section Combinators

variable {I I' S M O O' C : Type*}

/-- Post-compose the output function of a `KT1Protocol` without changing communication. -/
def KT1Protocol.mapOutput (P : KT1Protocol I S M O) (f : O → O') : KT1Protocol I S M O' where
  init := P.init
  send := P.send
  recv := P.recv
  output s := f (P.output s)

theorem KT1Protocol.mapOutput_init (P : KT1Protocol I S M O) (f : O → O') (m : ℕ) (n : Finset ℕ)
    (x : I) : (P.mapOutput f).init m n x = P.init m n x := by rfl

theorem KT1Protocol.mapOutput_send (P : KT1Protocol I S M O) (f : O → O') (r : ℕ) (s : S)
    (dst : ℕ) : (P.mapOutput f).send r s dst = P.send r s dst := by rfl

theorem KT1Protocol.mapOutput_recv (P : KT1Protocol I S M O) (f : O → O') (r : ℕ) (s : S)
    (ms : Multiset (ℕ × M)) : (P.mapOutput f).recv r s ms = P.recv r s ms := by rfl

theorem KT1Protocol.mapOutput_output (P : KT1Protocol I S M O) (f : O → O') (s : S) :
    (P.mapOutput f).output s = f (P.output s) := by rfl

/-- Pre-compose the initial input of a `KT1Protocol` using local `(myId, nbrIds, x)`. -/
def KT1Protocol.preMap (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I) :
    KT1Protocol I' S M O where
  init myId nbrs x := P.init myId nbrs (g myId nbrs x)
  send := P.send
  recv := P.recv
  output := P.output

theorem KT1Protocol.preMap_init (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (m : ℕ) (n : Finset ℕ) (x : I') :
    (P.preMap g).init m n x = P.init m n (g m n x) := by rfl

theorem KT1Protocol.preMap_send (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (r : ℕ) (s : S) (dst : ℕ) : (P.preMap g).send r s dst = P.send r s dst := by rfl

theorem KT1Protocol.preMap_recv (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (r : ℕ) (s : S) (ms : Multiset (ℕ × M)) : (P.preMap g).recv r s ms = P.recv r s ms := by rfl

theorem KT1Protocol.preMap_output (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (s : S) : (P.preMap g).output s = P.output s := by rfl

/-- Post-compose the output of a `KT1Protocol` with access to local `(myId, nbrIds)`. -/
def KT1Protocol.postMap (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O') :
    KT1Protocol I (ℕ × Finset ℕ × S) M O' where
  init myId nbrs x := (myId, nbrs, P.init myId nbrs x)
  send r s dst := P.send r s.2.2 dst
  recv r s ms := (s.1, s.2.1, P.recv r s.2.2 ms)
  output s := f s.1 s.2.1 (P.output s.2.2)

theorem KT1Protocol.postMap_init (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (m : ℕ) (n : Finset ℕ) (x : I) :
    (P.postMap f).init m n x = (m, n, P.init m n x) := by rfl

theorem KT1Protocol.postMap_send (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (r : ℕ) (s : ℕ × Finset ℕ × S) (dst : ℕ) :
    (P.postMap f).send r s dst = P.send r s.2.2 dst := by rfl

theorem KT1Protocol.postMap_recv (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (r : ℕ) (s : ℕ × Finset ℕ × S) (ms : Multiset (ℕ × M)) :
    (P.postMap f).recv r s ms = (s.1, s.2.1, P.recv r s.2.2 ms) := by rfl

theorem KT1Protocol.postMap_output (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (s : ℕ × Finset ℕ × S) : (P.postMap f).output s = f s.1 s.2.1 (P.output s.2.2) := by rfl

/-- Carry an untouched local value `C` alongside a `KT1Protocol`. -/
def KT1Protocol.carry (P : KT1Protocol I S M O) (C : Type*) :
    KT1Protocol (I × C) (S × C) M (O × C) where
  init myId nbrs x := (P.init myId nbrs x.1, x.2)
  send r s dst := P.send r s.1 dst
  recv r s ms := (P.recv r s.1 ms, s.2)
  output s := (P.output s.1, s.2)

theorem KT1Protocol.carry_init (P : KT1Protocol I S M O) (C : Type*)
    (m : ℕ) (n : Finset ℕ) (x : I × C) :
    (P.carry C).init m n x = (P.init m n x.1, x.2) := by rfl

theorem KT1Protocol.carry_send (P : KT1Protocol I S M O) (C : Type*)
    (r : ℕ) (s : S × C) (dst : ℕ) : (P.carry C).send r s dst = P.send r s.1 dst := by rfl

theorem KT1Protocol.carry_recv (P : KT1Protocol I S M O) (C : Type*)
    (r : ℕ) (s : S × C) (ms : Multiset (ℕ × M)) :
    (P.carry C).recv r s ms = (P.recv r s.1 ms, s.2) := by rfl

theorem KT1Protocol.carry_output (P : KT1Protocol I S M O) (C : Type*) (s : S × C) :
    (P.carry C).output s = (P.output s.1, s.2) := by rfl

/-- Variant of `KT1Protocol.multiplex` that also outputs each node's finite set `knownTags` of
discovered tags alongside per-tag outputs. -/
def KT1Protocol.multiplexWithTags (P : KT1Protocol I S M O) :
    KT1Protocol (Finset ℕ × (ℕ → I) × I) (MultiplexState S) (Multiset (ℕ × M))
      (Finset ℕ × (ℕ → O)) where
  init := P.multiplex.init
  send := P.multiplex.send
  recv := P.multiplex.recv
  output s := (s.knownTags, fun k ↦ P.output (s.tagState k))

theorem KT1Protocol.multiplexWithTags_init (P : KT1Protocol I S M O) (m : ℕ) (n : Finset ℕ)
    (x : Finset ℕ × (ℕ → I) × I) :
    P.multiplexWithTags.init m n x = P.multiplex.init m n x := by rfl

theorem KT1Protocol.multiplexWithTags_send (P : KT1Protocol I S M O) (r : ℕ)
    (s : MultiplexState S) (dst : ℕ) :
    P.multiplexWithTags.send r s dst = P.multiplex.send r s dst := by rfl

theorem KT1Protocol.multiplexWithTags_recv (P : KT1Protocol I S M O) (r : ℕ)
    (s : MultiplexState S) (ms : Multiset (ℕ × Multiset (ℕ × M))) :
    P.multiplexWithTags.recv r s ms = P.multiplex.recv r s ms := by rfl

theorem KT1Protocol.multiplexWithTags_output (P : KT1Protocol I S M O) (s : MultiplexState S) :
    P.multiplexWithTags.output s = (s.knownTags, fun k ↦ P.output (s.tagState k)) := by rfl

section CombinatorLemmas

variable {V : Type*} [Fintype V]

theorem KT1Protocol.mapOutput_state (P : KT1Protocol I S M O) (f : O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (r : ℕ) :
    (P.mapOutput f).state G id x r = P.state G id x r := by
  induction r with
  | zero => funext u; rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl
  | succ r ih =>
    funext u
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, ih]
    simp only [KT1Protocol.inbox_eq, KT1Protocol.mapOutput_recv, KT1Protocol.mapOutput_send]

theorem KT1Protocol.mapOutput_run (P : KT1Protocol I S M O) (f : O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    (P.mapOutput f).run G id x r u = f (P.run G id x r u) := by
  rw [KT1Protocol.run_eq, KT1Protocol.run_eq, KT1Protocol.mapOutput_output,
    KT1Protocol.mapOutput_state]

theorem KT1Protocol.mapOutput_totalMessages (P : KT1Protocol I S M O) (f : O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (T : ℕ) :
    (P.mapOutput f).totalMessages G id x T = P.totalMessages G id x T := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq,
    KT1Protocol.mapOutput_state, KT1Protocol.mapOutput_send]

theorem KT1Protocol.mapOutput_isPassive (P : KT1Protocol I S M O) (f : O → O') (x₀ : I)
    (h : P.IsPassive x₀) : (P.mapOutput f).IsPassive x₀ := by
  rw [KT1Protocol.isPassive_iff] at h ⊢
  exact h

theorem KT1Protocol.preMap_state (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I') (r : ℕ) :
    (P.preMap g).state G id x r =
      P.state G id (fun v ↦ g (id v) (KT1Protocol.neighborIds G id v) (x v)) r := by
  induction r with
  | zero => funext u; rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl
  | succ r ih =>
    funext u
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, ih]
    simp only [KT1Protocol.inbox_eq, KT1Protocol.preMap_recv, KT1Protocol.preMap_send]

theorem KT1Protocol.preMap_run (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I') (r : ℕ) (u : V) :
    (P.preMap g).run G id x r u =
      P.run G id (fun v ↦ g (id v) (KT1Protocol.neighborIds G id v) (x v)) r u := by
  rw [KT1Protocol.run_eq, KT1Protocol.run_eq, KT1Protocol.preMap_output, KT1Protocol.preMap_state]

theorem KT1Protocol.preMap_totalMessages (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I') (T : ℕ) :
    (P.preMap g).totalMessages G id x T =
      P.totalMessages G id (fun v ↦ g (id v) (KT1Protocol.neighborIds G id v) (x v)) T := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq,
    KT1Protocol.preMap_state, KT1Protocol.preMap_send]

theorem KT1Protocol.preMap_isPassive (P : KT1Protocol I S M O) (g : ℕ → Finset ℕ → I' → I)
    (x₀ : I') (h : ∀ m n, P.IsPassive (g m n x₀)) : (P.preMap g).IsPassive x₀ := by
  rw [KT1Protocol.isPassive_iff]
  intro m n r
  exact (KT1Protocol.isPassive_iff P (g m n x₀)).mp (h m n) m n r

theorem KT1Protocol.postMap_state (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    (P.postMap f).state G id x r u =
      (id u, KT1Protocol.neighborIds G id u, P.state G id x r u) := by
  induction r generalizing u with
  | zero => rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl
  | succ r ih =>
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, ih u]
    simp only [KT1Protocol.postMap_recv, KT1Protocol.inbox_eq, KT1Protocol.postMap_send]
    refine Prod.ext rfl (Prod.ext rfl (congrArg (P.recv r (P.state G id x r u)) ?_))
    refine congrArg (fun fn ↦ Multiset.filterMap fn (G.neighborFinset u).val) ?_
    funext w
    rw [ih w]

theorem KT1Protocol.postMap_run (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    (P.postMap f).run G id x r u =
      f (id u) (KT1Protocol.neighborIds G id u) (P.run G id x r u) := by
  rw [KT1Protocol.run_eq, KT1Protocol.run_eq, KT1Protocol.postMap_output,
    KT1Protocol.postMap_state]

theorem KT1Protocol.postMap_totalMessages (P : KT1Protocol I S M O) (f : ℕ → Finset ℕ → O → O')
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I) (T : ℕ) :
    (P.postMap f).totalMessages G id x T = P.totalMessages G id x T := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq,
    KT1Protocol.postMap_state, KT1Protocol.postMap_send]

theorem KT1Protocol.carry_state (P : KT1Protocol I S M O) (C : Type*)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I × C) (r : ℕ) (u : V) :
    (P.carry C).state G id x r u = (P.state G id (fun v ↦ (x v).1) r u, (x u).2) := by
  induction r generalizing u with
  | zero => rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl
  | succ r ih =>
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, ih u]
    simp only [KT1Protocol.carry_recv, KT1Protocol.inbox_eq, KT1Protocol.carry_send]
    refine Prod.ext (congrArg (P.recv r (P.state G id (fun v ↦ (x v).1) r u)) ?_) rfl
    refine congrArg (fun fn ↦ Multiset.filterMap fn (G.neighborFinset u).val) ?_
    funext w
    rw [ih w]

theorem KT1Protocol.carry_run (P : KT1Protocol I S M O) (C : Type*)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I × C) (r : ℕ) (u : V) :
    (P.carry C).run G id x r u = (P.run G id (fun v ↦ (x v).1) r u, (x u).2) := by
  rw [KT1Protocol.run_eq, KT1Protocol.run_eq, KT1Protocol.carry_output, KT1Protocol.carry_state]

theorem KT1Protocol.carry_totalMessages (P : KT1Protocol I S M O) (C : Type*)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I × C) (T : ℕ) :
    (P.carry C).totalMessages G id x T = P.totalMessages G id (fun v ↦ (x v).1) T := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq,
    KT1Protocol.carry_state, KT1Protocol.carry_send]

theorem KT1Protocol.carry_isPassive (P : KT1Protocol I S M O) (C : Type*)
    {x₀ : I} (h : P.IsPassive x₀) (c : C) : (P.carry C).IsPassive (x₀, c) := by
  rw [KT1Protocol.isPassive_iff] at h ⊢
  intro m n r
  refine ⟨fun dst ↦ (h m n r).1 dst, ?_⟩
  simp only [KT1Protocol.carry_init, KT1Protocol.carry_recv, (h m n r).2]

theorem KT1Protocol.multiplexWithTags_state (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (r : ℕ) :
    P.multiplexWithTags.state G id x r = P.multiplex.state G id x r := by
  induction r with
  | zero => funext u; rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl
  | succ r ih =>
    funext u
    rw [KT1Protocol.state_succ, KT1Protocol.state_succ, ih]
    simp only [KT1Protocol.inbox_eq, KT1Protocol.multiplexWithTags_recv,
      KT1Protocol.multiplexWithTags_send]

theorem KT1Protocol.multiplexWithTags_run_snd (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (hpass : ∀ v, P.IsPassive (x v).2.2)
    (r : ℕ) (u : V) (k : ℕ) :
    (P.multiplexWithTags.run G id x r u).2 k =
      P.run G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r u := by
  rw [KT1Protocol.run_eq, KT1Protocol.multiplexWithTags_output,
    KT1Protocol.multiplexWithTags_state]
  dsimp only
  rw [← KT1Protocol.multiplex_output, ← KT1Protocol.run_eq]
  exact P.multiplex_run G id x hpass r u k

theorem KT1Protocol.multiplexWithTags_initTags_subset (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (r : ℕ) (u : V) :
    (x u).1 ⊆ (P.multiplexWithTags.run G id x r u).1 := by
  rw [KT1Protocol.run_eq, KT1Protocol.multiplexWithTags_output,
    KT1Protocol.multiplexWithTags_state]
  induction r with
  | zero =>
    rw [KT1Protocol.state_zero, KT1Protocol.multiplex_init]
  | succ r ih =>
    rw [KT1Protocol.state_succ, KT1Protocol.multiplex_recv]
    exact ih.trans Finset.subset_union_left

theorem KT1Protocol.multiplexWithTags_knownTags_subset (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (activeTags : Finset ℕ)
    (hsub : ∀ v, (x v).1 ⊆ activeTags) (r : ℕ) :
    ∀ u, (P.multiplexWithTags.run G id x r u).1 ⊆ activeTags := by
  have hst : ∀ r u, (P.multiplex.state G id x r u).knownTags ⊆ activeTags := by
    intro r
    induction r with
    | zero =>
      intro u
      rw [KT1Protocol.state_zero, KT1Protocol.multiplex_init]
      exact hsub u
    | succ r ih =>
      intro u k hk
      rw [KT1Protocol.state_succ, KT1Protocol.multiplex_recv] at hk
      rcases Finset.mem_union.mp hk with hk_old | hk_new
      · exact ih u hk_old
      · rw [Multiset.mem_toFinset, Multiset.mem_map] at hk_new
        rcases hk_new with ⟨⟨k', s', m⟩, hflat, rfl⟩
        rw [Multiset.mem_bind] at hflat
        rcases hflat with ⟨⟨sid, msgs⟩, hin, hmap⟩
        rw [Multiset.mem_map] at hmap
        rcases hmap with ⟨⟨k'', m''⟩, hkm, heq⟩
        have hk_eq : k'' = k' := congrArg Prod.fst heq
        subst hk_eq
        rw [KT1Protocol.mem_inbox_iff] at hin
        rcases hin with ⟨w, _, _, hsend⟩
        simp only [KT1Protocol.multiplex_send] at hsend
        split_ifs at hsend with h0
        have hms_eq := Option.some.inj hsend
        dsimp only at hkm
        rw [← hms_eq, Multiset.mem_filterMap] at hkm
        rcases hkm with ⟨j, hj, hjmap⟩
        cases hps : P.send r ((P.multiplex.state G id x r w).tagState j) (id u) with
        | none => simp [hps] at hjmap
        | some _ =>
          simp only [hps, Option.map_some, Option.some.injEq] at hjmap
          have hjk : j = k'' := congrArg Prod.fst hjmap
          exact ih w (hjk ▸ Finset.mem_val.mp hj)
  intro u
  rw [KT1Protocol.run_eq, KT1Protocol.multiplexWithTags_output,
    KT1Protocol.multiplexWithTags_state]
  exact hst r u

theorem KT1Protocol.multiplexWithTags_mem_knownTags_of_output_ne (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (hpass : ∀ v, P.IsPassive (x v).2.2)
    (r : ℕ) (u : V) (k : ℕ)
    (hne : P.run G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r u ≠
      P.output (P.init (id u) (KT1Protocol.neighborIds G id u) (x u).2.2)) :
    k ∈ (P.multiplexWithTags.run G id x r u).1 := by
  rw [KT1Protocol.run_eq, KT1Protocol.multiplexWithTags_output,
    KT1Protocol.multiplexWithTags_state]
  by_contra hnot
  have h1 := (P.multiplex_state G id x hpass r).1 u k
  have h2 := (P.multiplex_state G id x hpass r).2 u k hnot
  apply hne
  rw [KT1Protocol.run_eq, ← h1, h2]

theorem KT1Protocol.multiplexWithTags_totalMessages_le (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (x : V → Finset ℕ × (ℕ → I) × I) (hpass : ∀ v, P.IsPassive (x v).2.2)
    (activeTags : Finset ℕ) (hsub : ∀ v, (x v).1 ⊆ activeTags) (T : ℕ) :
    P.multiplexWithTags.totalMessages G id x T ≤
      ∑ k ∈ activeTags, P.totalMessages G id
        (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) T := by
  have heq : P.multiplexWithTags.totalMessages G id x T = P.multiplex.totalMessages G id x T := by
    simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq,
      KT1Protocol.multiplexWithTags_state, KT1Protocol.multiplexWithTags_send]
  rw [heq]
  exact P.multiplex_totalMessages_le G id x hpass activeTags hsub T

/-- Any passive protocol starting with all vertices on passive inputs keeps all vertices at their
initial state across all rounds. -/
theorem KT1Protocol.passive_all_run (P : KT1Protocol I S M O)
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (x : V → I)
    (hpass : ∀ v, P.IsPassive (x v)) (r : ℕ) :
    ∀ u, P.state G id x r u = P.init (id u) (KT1Protocol.neighborIds G id u) (x u) := by
  induction r with
  | zero => intro u; rw [KT1Protocol.state_zero]
  | succ r ih =>
    intro u
    rw [KT1Protocol.state_succ, ih u]
    have hinbox : P.inbox G id r (P.state G id x r) u = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      rintro ⟨k, m⟩ hmem
      rw [KT1Protocol.mem_inbox_iff] at hmem
      rcases hmem with ⟨w, _, _, hsend⟩
      have hpw := (KT1Protocol.isPassive_iff P (x w)).mp (hpass w)
      rw [ih w, (hpw (id w) (KT1Protocol.neighborIds G id w) r).1 (id u)] at hsend
      cases hsend
    rw [hinbox]
    have hpu := (KT1Protocol.isPassive_iff P (x u)).mp (hpass u)
    exact (hpu (id u) (KT1Protocol.neighborIds G id u) r).2

end CombinatorLemmas

end Combinators

end Papers.arxiv_2411_07011
