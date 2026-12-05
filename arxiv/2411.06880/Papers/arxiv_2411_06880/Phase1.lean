module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme Ramos, Diogo Poças, Sérgio
   Pequito, "Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in
   Multi-Agent Networks", arXiv:2411.06880v1, https://arxiv.org/abs/2411.06880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06880.Basic

/-!
# Phase 1: Edge Propagation, Local SCC Detection, and Seeded Initialization

Formalization of Phase 1 (Section 3) of Ramos, Poças, and Pequito, *"Distributed Graph
Augmentation Protocols to Achieve Strong Connectivity in Multi-Agent Networks"*
(`arXiv:2411.06880v1`), in Lean with standard Lean axioms, building on
`Papers.arxiv_2411_06880.Basic`:

1. **Original unseeded initialization (`Phase1OriginalAndCounterexample`)**: `phase1RawInitial`,
   `phase1RawStep`, `phase1RawState`, and `phase1_raw_singleton_target_counterexample` showing
   that omitting `(u, u)` leaves a singleton sink `1` in `Fin 2` halted at `k = 1` with an
   isolated local SCC.
2. **Repaired `(u, u)`-seeded propagation (`Phase1RepairedAndLocalKnowledge`)**:
   `phase1Propagate`, walk-length characterization (`phase1Propagate_mem_walk`), convergence and
   stabilization by step `Fintype.card V` (`phase1Propagate_converges`,
   `phase1Propagate_stabilizes`), reconstructed local digraph (`phase1LocalGraph`), exact cut and
   SCC classification (`phase1LocalInCut_eq`, `phase1LocalOutCut_eq`,
   `phase1Local_isSource_iff`–`phase1Local_isIsolated_iff`), and strict-source representatives
   (`phase1LocalStrictSourceReps`, `phase1Local_targetProposals_eq`).

## Source correspondence

- `root.tex`, Section 3, Phase 1: `phase1RawInitial`, `phase1RawStep`, `phase1Propagate`,
  `phase1LocalGraph`, `phase1Local_isSource_iff`–`phase1Local_isIsolated_iff`,
  `phase1LocalStrictSourceReps`, `phase1Local_targetProposals_eq`
  (see `README.md#formalization-notes` for details on the `(u, u)`-seeded initialization repair).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_06880

section Phase1OriginalAndCounterexample
variable {V : Type*}

/-- Raw Phase 1 initialization: outgoing arcs `{(u, v) | G.Adj u v}`. -/
noncomputable def phase1RawInitial (G : Digraph V) [Fintype V] (u : V) :
    Finset (V × V) := by
  classical exact (outNeighborsFinset G u).image (fun v ↦ (u, v))

/-- Definitional unfolding of `phase1RawInitial`. -/
lemma phase1RawInitial_def (G : Digraph V) [Fintype V] (u : V) :
    phase1RawInitial G u =
      @Finset.image V (V × V) (by classical exact inferInstance) (fun v ↦ (u, v))
        (outNeighborsFinset G u) := rfl

/-- Membership characterization for `phase1RawInitial`. -/
@[simp, grind =] theorem mem_phase1RawInitial_iff [Fintype V] {G : Digraph V} {u a b : V} :
    (a, b) ∈ phase1RawInitial G u ↔ a = u ∧ G.Adj u b := by
  classical
  simp only [phase1RawInitial, mem_image, mem_outNeighborsFinset_iff, Prod.mk.injEq]
  exact ⟨fun ⟨v, huv, ha, hb⟩ ↦ ⟨ha.symm, hb ▸ huv⟩, fun ⟨ha, hb⟩ ↦ ⟨b, hb, ha.symm, rfl⟩⟩

/-- One synchronous step of the unseeded Phase 1 loop. -/
noncomputable def phase1RawStep (G : Digraph V) [Fintype V]
    (xPrev xCurr : V → Finset (V × V)) (u : V) : Finset (V × V) := by
  classical
  exact if xPrev u = xCurr u then xCurr u
    else xCurr u ∪ (inNeighborsFinset G u).biUnion fun v ↦
      if xPrev v = xCurr v then ∅ else xCurr v \ xPrev v

/-- Definitional unfolding of `phase1RawStep`. -/
lemma phase1RawStep_def (G : Digraph V) [Fintype V]
    (xPrev xCurr : V → Finset (V × V)) (u : V) :
    phase1RawStep G xPrev xCurr u = by
      classical
      exact if xPrev u = xCurr u then xCurr u
        else xCurr u ∪ (inNeighborsFinset G u).biUnion fun v ↦
          if xPrev v = xCurr v then ∅ else xCurr v \ xPrev v := rfl

/-- Iterated synchronous states of the raw unseeded Phase 1 algorithm. -/
noncomputable def phase1RawState (G : Digraph V) [Fintype V] :
    ℕ → V → Finset (V × V)
  | 0 => fun _ ↦ ∅
  | 1 => phase1RawInitial G
  | k + 2 => phase1RawStep G (phase1RawState G k) (phase1RawState G (k + 1))

@[simp] theorem phase1RawState_zero (G : Digraph V) [Fintype V] (u : V) :
    phase1RawState G 0 u = ∅ := rfl

@[simp] theorem phase1RawState_one (G : Digraph V) [Fintype V] (u : V) :
    phase1RawState G 1 u = phase1RawInitial G u := rfl

/-- Step recurrence of `phase1RawState` at `k + 2`. -/
theorem phase1RawState_succ_succ (G : Digraph V) [Fintype V] (k : ℕ) (u : V) :
    phase1RawState G (k + 2) u =
      phase1RawStep G (phase1RawState G k) (phase1RawState G (k + 1)) u := rfl

/-- On a `Fin n` digraph whose arcs strictly increase vertex indices, SCCs are singletons. -/
lemma fin_toSCC_eq_iff_of_lt {n : ℕ} {D : Digraph (Fin n)}
    (hmono : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) (u v : Fin n) :
    D.toSCC u = D.toSCC v ↔ u = v := by
  have hle : ∀ ⦃a b : Fin n⦄, ReflTransGen D.Adj a b → a ≤ b := fun a b hab ↦ by
    induction hab with | refl => exact le_rfl | tail _ hbc ih => exact ih.trans (hmono hbc).le
  rw [Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (hle h1) (hle h2), fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

/-- A source vertex `u` has singleton SCC carrier `{u}`. -/
lemma toSCC_carrier_singleton_of_isSource {D : Digraph V} {u : V} (hsrc : D.IsSource u) :
    (D.toSCC u).carrier = {u} := by
  ext w; simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hwu, _⟩ ↦ hsrc.eq_of_reflTransGen hwu, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

/-- A sink vertex `v` has singleton SCC carrier `{v}`. -/
lemma toSCC_carrier_singleton_of_isSink {D : Digraph V} {v : V} (hsink : D.IsSink v) :
    (D.toSCC v).carrier = {v} := by
  ext w; simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hvw⟩ ↦ hsink.eq_of_reflTransGen hvw, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

/-- A source vertex with an arc to a distinct SCC spans a strict-source SCC. -/
lemma toSCC_isStrictSource_of_isSource_of_adj {D : Digraph V} {u v : V}
    (hsrc : D.IsSource u) (hadj : D.Adj u v) (hne : D.toSCC v ≠ D.toSCC u) :
    (D.toSCC u).IsStrictSource := by
  have hcar := toSCC_carrier_singleton_of_isSource hsrc
  refine ⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun w hw x hxu ↦ ?_,
    fun hsink ↦ hne (hsink.mem_carrier_of_adj rfl hadj)⟩
  rw [hcar, Set.mem_singleton_iff] at hw; subst hw; exact (hsrc.not_adj x hxu).elim

/-- A sink vertex with an incoming arc from a distinct SCC spans a strict-sink SCC. -/
lemma toSCC_isStrictSink_of_isSink_of_adj {D : Digraph V} {u v : V}
    (hsink : D.IsSink v) (hadj : D.Adj u v) (hne : D.toSCC u ≠ D.toSCC v) :
    (D.toSCC v).IsStrictSink := by
  have hcar := toSCC_carrier_singleton_of_isSink hsink
  refine ⟨Digraph.SCC.isSink_iff_forall_adj.mpr fun w hw x hwx ↦ ?_,
    fun hsrc ↦ hne (hsrc.mem_carrier_of_adj rfl hadj)⟩
  rw [hcar, Set.mem_singleton_iff] at hw; subst hw; exact (hsink.not_adj x hwx).elim

/-- **Phase 1 initialization counterexample**: on `Fin 2` with arc `(0, 1)`, `{1}` is a strict
sink yet `phase1RawInitial G 1 = ∅`, so the loop exits at `k = 1` and `{1}` appears isolated. -/
theorem phase1_raw_singleton_target_counterexample :
    ∃ G : Digraph (Fin 2),
      G.IsWeaklyConnected ∧ ¬ G.IsStronglyConnected ∧ (G.toSCC 1).IsStrictSink ∧
      phase1RawInitial G 1 = ∅ ∧ (∀ k ≥ 1, phase1RawState G k 1 = ∅) ∧
      ∀ k ≥ 1,
        ((Digraph.ofArcSet (phase1RawState G k 1 : Set (Fin 2 × Fin 2))).toSCC 1).IsIsolated := by
  classical
  let G : Digraph (Fin 2) := Digraph.ofArcSet {(0, 1)}
  have hadj : ∀ u v : Fin 2, G.Adj u v ↔ u = 0 ∧ v = 1 := fun u v ↦ by
    simp [G, Digraph.ofArcSet_adj, Prod.mk.injEq]
  have hW : G.IsWeaklyConnected := ⟨fun u v ↦ by
    have h01 : G.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl (by simp [hadj])⟩
    fin_cases u <;> fin_cases v; exacts [.rfl, h01.reachable, h01.reachable.symm, .rfl]⟩
  have hns : ¬ G.IsStronglyConnected := fun hsc ↦ by
    cases hsc 1 0 with | tail _ h => rw [hadj] at h; exact absurd h.2 (by decide)
  have hsink1 : (G.toSCC 1).IsStrictSink := toSCC_isStrictSink_of_isSink_of_adj
    (fun w hw ↦ by rw [hadj] at hw; exact absurd hw.1 (by decide)) ((hadj 0 1).mpr ⟨rfl, rfl⟩)
    (mt (fin_toSCC_eq_iff_of_lt (fun u v h ↦ by rw [hadj] at h; omega) 0 1).mp (by decide))
  have hinit1 : phase1RawInitial G 1 = ∅ := by ext ⟨a, b⟩; simp [mem_phase1RawInitial_iff, hadj]
  have hstate1_pair : ∀ m : ℕ,
      phase1RawState G (m + 1) 1 = ∅ ∧ phase1RawState G (m + 2) 1 = ∅ := fun m ↦ by
    induction m with
    | zero => exact ⟨hinit1, by
        change phase1RawStep G (phase1RawState G 0) (phase1RawState G 1) 1 = ∅
        simp [phase1RawStep, phase1RawState, hinit1]⟩
    | succ m ih => exact ⟨ih.2, by
        change phase1RawStep G (phase1RawState G (m + 1)) (phase1RawState G (m + 2)) 1 = ∅
        simp [phase1RawStep, ih.1, ih.2]⟩
  have hstate1 : ∀ k ≥ 1, phase1RawState G k 1 = ∅ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (hstate1_pair m).1
  refine ⟨G, hW, hns, hsink1, hinit1, hstate1, fun k hk ↦ ?_⟩
  rw [hstate1 k hk, show Digraph.ofArcSet ((∅ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) = ⊥
    from by ext; simp]
  exact ⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun _ _ _ h ↦ h.elim,
    Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ _ h ↦ h.elim⟩

end Phase1OriginalAndCounterexample

section Phase1RepairedAndLocalKnowledge
variable {V : Type*}

/-- Repaired Phase 1 edge-propagation state at step `k` and agent `u`, seeded with `(u, u)`. -/
noncomputable def phase1Propagate [Fintype V] (G : Digraph V) :
    ℕ → V → Finset (V × V)
  | 0 => fun _ ↦ ∅
  | 1 => fun u ↦ by
      classical exact insert (u, u) ((outNeighborsFinset G u).image (fun v ↦ (u, v)))
  | k + 2 => fun u ↦ by
      classical
      exact phase1Propagate G (k + 1) u ∪
        (inNeighborsFinset G u).biUnion fun v ↦
          phase1Propagate G (k + 1) v \ phase1Propagate G k v

@[simp] theorem phase1Propagate_zero [Fintype V] (G : Digraph V) (u : V) :
    phase1Propagate G 0 u = ∅ := rfl

@[simp] theorem phase1Propagate_one [Fintype V] (G : Digraph V) (u : V) :
    phase1Propagate G 1 u = by
      classical exact insert (u, u) ((outNeighborsFinset G u).image (fun v ↦ (u, v))) := rfl

/-- Step recurrence of `phase1Propagate` at `k + 2`. -/
theorem phase1Propagate_succ_succ [Fintype V] (G : Digraph V) (k : ℕ) (u : V) :
    phase1Propagate G (k + 2) u = by
      classical
      exact phase1Propagate G (k + 1) u ∪
        (inNeighborsFinset G u).biUnion fun v ↦
          phase1Propagate G (k + 1) v \ phase1Propagate G k v := rfl

/-- Monotonicity of `phase1Propagate` in the iteration index `k`. -/
theorem phase1Propagate_monotone [Fintype V] (G : Digraph V)
    {k k' : ℕ} (hkk' : k ≤ k') (u : V) :
    phase1Propagate G k u ⊆ phase1Propagate G k' u := by
  classical
  have hstep : ∀ n : ℕ, phase1Propagate G n u ⊆ phase1Propagate G (n + 1) u := fun n ↦ by
    cases n with
    | zero => simp
    | succ m => rw [phase1Propagate_succ_succ]; exact subset_union_left
  induction hkk' with | refl => exact Subset.rfl | step _ ih => exact ih.trans (hstep _)

private lemma arrowWalk_vertices_length {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : p.vertices.length = p.length + 1 := by
  induction p with | nil => rfl | cons p _ ih => simp [ih]

private lemma arrowWalk_cons_split {Q : V → V → Type*} {a u : V} {k : ℕ}
    (p : TauCeti.ArrowWalk Q a u) (hlen : p.length = k + 1) :
    ∃ (v : V) (q : TauCeti.ArrowWalk Q a v), Nonempty (Q v u) ∧ q.length = k := by
  let _ : Quiver V := ⟨Q⟩
  cases p with
  | nil => simp [TauCeti.ArrowWalk.length] at hlen
  | cons q e => exact ⟨_, q, ⟨e⟩, by simpa [TauCeti.ArrowWalk.length] using hlen⟩

private lemma phase1Propagate_mem_walk_iff [Fintype V] (G : Digraph V) :
    ∀ k : ℕ, 1 ≤ k → ∀ (u a b : V),
      (a, b) ∈ phase1Propagate G k u ↔
        (a = b ∨ G.Adj a b) ∧ ∃ p : TauCeti.ArrowWalk G.AdjHom a u, p.length < k := by
  classical
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro hk u a b; rcases k with _ | _ | k
  · omega
  · rw [phase1Propagate_one]; simp only [mem_insert, mem_image, mem_outNeighborsFinset_iff,
      Prod.mk.injEq]
    refine ⟨?_, fun ⟨hab, p, hp⟩ ↦ ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨v, huv, rfl, rfl⟩)
      exacts [⟨.inl rfl, TauCeti.ArrowWalk.nil _, Nat.zero_lt_one⟩,
        ⟨.inr huv, TauCeti.ArrowWalk.nil _, Nat.zero_lt_one⟩]
    · obtain rfl : a = u := @Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ a u p (Nat.lt_one_iff.mp hp)
      rcases hab with rfl | hab; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨b, hab, rfl, rfl⟩]
  · have hstep : ∀ (x y z : V), (x, y) ∈ phase1Propagate G (k + 1) z ↔
        (x = y ∨ G.Adj x y) ∧ ∃ p : TauCeti.ArrowWalk G.AdjHom x z, p.length < k + 1 :=
      fun x y z ↦ ih (k + 1) (by omega) (by omega) z x y
    rw [phase1Propagate_succ_succ, mem_union, mem_biUnion]; constructor
    · rintro (hprev | ⟨v, hv, hdiff⟩)
      · obtain ⟨hab, p, hp⟩ := (hstep a b u).mp hprev; exact ⟨hab, p, Nat.lt_succ_of_lt hp⟩
      · obtain ⟨hab, p, hp⟩ := (hstep a b v).mp (mem_sdiff.mp hdiff).1
        refine ⟨hab, p.cons ⟨mem_inNeighborsFinset_iff.mp hv⟩, ?_⟩
        change p.length + 1 < k + 2; omega
    · rintro ⟨hab, p, hp⟩
      by_cases hlt : p.length < k + 1
      · exact .inl ((hstep a b u).mpr ⟨hab, p, hlt⟩)
      · obtain ⟨v, q, ⟨e⟩, hq⟩ := arrowWalk_cons_split p (by omega : p.length = k + 1)
        have hv : v ∈ inNeighborsFinset G u := mem_inNeighborsFinset_iff.mpr e.down
        have hinv : (a, b) ∈ phase1Propagate G (k + 1) v := (hstep a b v).mpr ⟨hab, q, by omega⟩
        by_cases hk0 : k = 0
        · subst hk0; exact .inr ⟨v, hv, mem_sdiff.mpr ⟨hinv, by simp⟩⟩
        · by_cases hmemk : (a, b) ∈ phase1Propagate G k v
          · obtain ⟨_, q', hq'⟩ := (ih k (by omega) (by omega) v a b).mp hmemk
            refine .inl ((hstep a b u).mpr ⟨hab, q'.cons e, ?_⟩)
            change q'.length + 1 < k + 1; omega
          · exact .inr ⟨v, hv, mem_sdiff.mpr ⟨hinv, hmemk⟩⟩

/-- Exact walk-length characterization of repaired Phase 1 for `k ≥ 1`. -/
theorem phase1Propagate_mem_walk [Fintype V] (G : Digraph V)
    {k : ℕ} (hk : 1 ≤ k) (u a b : V) :
    (a, b) ∈ phase1Propagate G k u ↔
      (a = b ∧ ∃ p : TauCeti.ArrowWalk G.AdjHom a u, p.length < k) ∨
        (G.Adj a b ∧ ∃ p : TauCeti.ArrowWalk G.AdjHom a u, p.length < k) := by
  rw [phase1Propagate_mem_walk_iff G k hk u a b, or_and_right]

private lemma exists_arrowWalk_length_lt_card [Fintype V] {G : Digraph V} {a u : V}
    (h : ReflTransGen G.Adj a u) :
    ∃ p : TauCeti.ArrowWalk G.AdjHom a u, p.length < Fintype.card V := by
  obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  obtain ⟨p, hp, -⟩ := w.exists_isPath_arrows_subset
  have hlen := (TauCeti.ArrowWalk.isPath_def p |>.mp hp).length_le_card
  rw [arrowWalk_vertices_length] at hlen; exact ⟨p, by omega⟩

/-- Repaired Phase 1 convergence for `k ≥ Fintype.card V`. -/
theorem phase1Propagate_converges [Fintype V] (G : Digraph V)
    {k : ℕ} (hk : Fintype.card V ≤ k) (u a b : V) :
    (a, b) ∈ phase1Propagate G k u ↔ (a = b ∨ G.Adj a b) ∧ ReflTransGen G.Adj a u := by
  rw [phase1Propagate_mem_walk_iff G k (Nat.le_trans (Fintype.card_pos_iff.mpr ⟨u⟩) hk) u a b]
  exact and_congr_right fun _ ↦ ⟨fun ⟨p, _⟩ ↦ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩,
    fun h ↦ let ⟨p, hp⟩ := exists_arrowWalk_length_lt_card h; ⟨p, Nat.lt_of_lt_of_le hp hk⟩⟩

/-- Stability for all `k ≥ Fintype.card V`. -/
theorem phase1Propagate_eq_card [Fintype V] (G : Digraph V)
    {k : ℕ} (hk : Fintype.card V ≤ k) (u : V) :
    phase1Propagate G k u = phase1Propagate G (Fintype.card V) u := by
  ext ⟨a, b⟩; rw [phase1Propagate_converges G hk u a b, phase1Propagate_converges G le_rfl u a b]

/-- Phase 1 stabilization after step `Fintype.card V`. -/
theorem phase1Propagate_stabilizes [Fintype V] (G : Digraph V) (u : V) :
    phase1Propagate G (Fintype.card V + 1) u = phase1Propagate G (Fintype.card V) u :=
  phase1Propagate_eq_card G (Nat.le_succ _) u

/-- The local subdigraph reconstructed by agent `u` at the end of Phase 1. -/
noncomputable def phase1LocalGraph [Fintype V] (G : Digraph V) (u : V) : Digraph V :=
  Digraph.ofArcSet {e : V × V | e ∈ phase1Propagate G (Fintype.card V) u ∧ e.1 ≠ e.2}

/-- Definitional unfolding of `phase1LocalGraph`. -/
lemma phase1LocalGraph_def [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalGraph G u =
      Digraph.ofArcSet {e : V × V | e ∈ phase1Propagate G (Fintype.card V) u ∧ e.1 ≠ e.2} := rfl

/-- Adjacency characterization for `phase1LocalGraph`. -/
@[simp, grind =] theorem phase1LocalGraph_adj [Fintype V] (G : Digraph V) (u x y : V) :
    (phase1LocalGraph G u).Adj x y ↔ x ≠ y ∧ G.Adj x y ∧ ReflTransGen G.Adj x u := by
  simp only [phase1LocalGraph, Digraph.ofArcSet_adj, Set.mem_ofPred_eq,
    phase1Propagate_converges G le_rfl]; tauto

/-- `phase1LocalGraph G u` is a spanning subdigraph of `G`. -/
theorem phase1LocalGraph_le [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalGraph G u ≤ G := fun x y h ↦
  ((phase1LocalGraph_adj G u x y).mp h).2.1

private lemma reflTransGen_phase1LocalGraph_of_reflTransGen [Fintype V]
    {G : Digraph V} {u a b : V}
    (hab : ReflTransGen G.Adj a b) (hbu : ReflTransGen G.Adj b u) :
    ReflTransGen (phase1LocalGraph G u).Adj a b := by
  induction hab with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    have hyu := ReflTransGen.head hyz hbu
    by_cases heq : y = z
    · exact heq ▸ ih hyu
    · exact (ih hyu).tail ((phase1LocalGraph_adj G u y z).mpr ⟨heq, hyz, hyu⟩)

/-- Every vertex `w` reaching `u` in `G` has the same SCC carrier in `phase1LocalGraph G u`. -/
theorem phase1LocalGraph_toSCC_carrier_of_reachable [Fintype V] (G : Digraph V)
    {u w : V} (hwu : ReflTransGen G.Adj w u) :
    ((phase1LocalGraph G u).toSCC w).carrier = (G.toSCC w).carrier := by
  ext x; simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]
  exact ⟨fun ⟨hxw, hwx⟩ ↦ ⟨ReflTransGen.mono (phase1LocalGraph_le G u) _ _ hxw,
      ReflTransGen.mono (phase1LocalGraph_le G u) _ _ hwx⟩,
    fun ⟨hxw, hwx⟩ ↦ ⟨reflTransGen_phase1LocalGraph_of_reflTransGen hxw hwu,
      reflTransGen_phase1LocalGraph_of_reflTransGen hwx (hxw.trans hwu)⟩⟩

/-- Agent `u`'s local SCC in `phase1LocalGraph G u` has the same carrier as `G.toSCC u`. -/
theorem phase1LocalGraph_toSCC_carrier [Fintype V] (G : Digraph V) (u : V) :
    ((phase1LocalGraph G u).toSCC u).carrier = (G.toSCC u).carrier :=
  phase1LocalGraph_toSCC_carrier_of_reachable G .refl

/-- The local incoming cut set `A` computed by agent `u` at the end of Phase 1. -/
noncomputable def phase1LocalInCut [Fintype V] (G : Digraph V) (u : V) : Finset (V × V) := by
  classical
  let S := ((phase1LocalGraph G u).toSCC u).carrier
  exact (phase1Propagate G (Fintype.card V) u).filter fun e ↦ e.1 ∉ S ∧ e.2 ∈ S

/-- Definitional unfolding of `phase1LocalInCut`. -/
lemma phase1LocalInCut_def [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalInCut G u = by
      classical
      let S := ((phase1LocalGraph G u).toSCC u).carrier
      exact (phase1Propagate G (Fintype.card V) u).filter fun e ↦ e.1 ∉ S ∧ e.2 ∈ S := rfl

/-- The local outgoing cut set `B` computed by agent `u` at the end of Phase 1. -/
noncomputable def phase1LocalOutCut [Fintype V] (G : Digraph V) (u : V) : Finset (V × V) := by
  classical
  let S := ((phase1LocalGraph G u).toSCC u).carrier
  exact (phase1Propagate G (Fintype.card V) u).filter fun e ↦ e.1 ∈ S ∧ e.2 ∉ S

/-- Definitional unfolding of `phase1LocalOutCut`. -/
lemma phase1LocalOutCut_def [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalOutCut G u = by
      classical
      let S := ((phase1LocalGraph G u).toSCC u).carrier
      exact (phase1Propagate G (Fintype.card V) u).filter fun e ↦ e.1 ∈ S ∧ e.2 ∉ S := rfl

/-- Agent `u`'s local incoming cut set coincides with `inCutEdges G (G.toSCC u)`. -/
theorem phase1LocalInCut_eq [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalInCut G u = inCutEdges G (G.toSCC u) := by
  classical
  ext ⟨a, b⟩; simp only [phase1LocalInCut, phase1LocalGraph_toSCC_carrier, mem_filter,
    phase1Propagate_converges G le_rfl, mem_inCutEdges_iff]
  exact ⟨fun ⟨⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab.resolve_left fun h ↦ ha (h ▸ hb), ha, hb⟩,
    fun ⟨hab, ha, hb⟩ ↦ ⟨⟨.inr hab, ReflTransGen.head hab (Digraph.toSCC_eq_iff.mp hb).1⟩, ha, hb⟩⟩

/-- Agent `u`'s local outgoing cut set coincides with `outCutEdges G (G.toSCC u)`. -/
theorem phase1LocalOutCut_eq [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalOutCut G u = outCutEdges G (G.toSCC u) := by
  classical
  ext ⟨a, b⟩; simp only [phase1LocalOutCut, phase1LocalGraph_toSCC_carrier, mem_filter,
    phase1Propagate_converges G le_rfl, mem_outCutEdges_iff]
  exact ⟨fun ⟨⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab.resolve_left fun h ↦ hb (h ▸ ha), ha, hb⟩,
    fun ⟨hab, ha, hb⟩ ↦ ⟨⟨.inr hab, (Digraph.toSCC_eq_iff.mp ha).1⟩, ha, hb⟩⟩

/-- Local source detection in Phase 1 agrees with `(G.toSCC u).IsSource`. -/
theorem phase1Local_isSource_iff [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalInCut G u = ∅ ↔ (G.toSCC u).IsSource := by
  rw [phase1LocalInCut_eq, inCutEdges_eq_empty_iff_isSource]

/-- Local sink detection in Phase 1 agrees with `(G.toSCC u).IsSink`. -/
theorem phase1Local_isSink_iff [Fintype V] (G : Digraph V) (u : V) :
    phase1LocalOutCut G u = ∅ ↔ (G.toSCC u).IsSink := by
  rw [phase1LocalOutCut_eq, outCutEdges_eq_empty_iff_isSink]

/-- Local strict-source detection in Phase 1 agrees with `(G.toSCC u).IsStrictSource`. -/
theorem phase1Local_isStrictSource_iff [Fintype V] (G : Digraph V) (u : V) :
    ((phase1LocalOutCut G u).Nonempty ∧ phase1LocalInCut G u = ∅) ↔
      (G.toSCC u).IsStrictSource := by
  rw [phase1LocalOutCut_eq, phase1LocalInCut_eq, isStrictSource_iff_cutEdges]

/-- Local strict-sink detection in Phase 1 agrees with `(G.toSCC u).IsStrictSink`. -/
theorem phase1Local_isStrictSink_iff [Fintype V] (G : Digraph V) (u : V) :
    (phase1LocalOutCut G u = ∅ ∧ (phase1LocalInCut G u).Nonempty) ↔ (G.toSCC u).IsStrictSink := by
  rw [phase1LocalOutCut_eq, phase1LocalInCut_eq, isStrictSink_iff_cutEdges]

/-- Local isolated-SCC detection in Phase 1 agrees with `(G.toSCC u).IsIsolated`. -/
theorem phase1Local_isIsolated_iff [Fintype V] (G : Digraph V) (u : V) :
    (phase1LocalOutCut G u = ∅ ∧ phase1LocalInCut G u = ∅) ↔ (G.toSCC u).IsIsolated := by
  rw [phase1LocalOutCut_eq, phase1LocalInCut_eq, isIsolated_iff_cutEdges]

/-- Agent `u`'s local SCC in `phase1LocalGraph G u` is a source iff `G.toSCC u` is a source. -/
theorem phase1LocalGraph_isSource_iff [Fintype V] (G : Digraph V) (u : V) :
    ((phase1LocalGraph G u).toSCC u).IsSource ↔ (G.toSCC u).IsSource := by
  rw [Digraph.SCC.isSource_iff_forall_adj, Digraph.SCC.isSource_iff_forall_adj,
    phase1LocalGraph_toSCC_carrier]
  refine ⟨fun h v hv x hxv ↦ ?_, fun h v hv x hxv ↦ h v hv x (phase1LocalGraph_le G u hxv)⟩
  by_cases hx : x ∈ (G.toSCC u).carrier; · exact hx
  exact h v hv x ((phase1LocalGraph_adj G u x v).mpr ⟨fun heq ↦ hx (heq ▸ hv), hxv,
    ReflTransGen.head hxv (Digraph.toSCC_eq_iff.mp hv).1⟩)

/-- Agent `u`'s local SCC in `phase1LocalGraph G u` is a sink iff `G.toSCC u` is a sink. -/
theorem phase1LocalGraph_isSink_iff [Fintype V] (G : Digraph V) (u : V) :
    ((phase1LocalGraph G u).toSCC u).IsSink ↔ (G.toSCC u).IsSink := by
  rw [Digraph.SCC.isSink_iff_forall_adj, Digraph.SCC.isSink_iff_forall_adj,
    phase1LocalGraph_toSCC_carrier]
  refine ⟨fun h v hv x hvx ↦ ?_, fun h v hv x hvx ↦ h v hv x (phase1LocalGraph_le G u hvx)⟩
  by_cases hx : x ∈ (G.toSCC u).carrier; · exact hx
  exact h v hv x ((phase1LocalGraph_adj G u v x).mpr
    ⟨fun heq ↦ hx (heq ▸ hv), hvx, (Digraph.toSCC_eq_iff.mp hv).1⟩)

/-- Any strict-source SCC of `phase1LocalGraph G u` corresponds to a strict-source SCC `S ≤
G.toSCC u` in `G`. -/
theorem phase1LocalGraph_toSCC_isStrictSource_iff [Fintype V] (G : Digraph V) (u s : V) :
    ((phase1LocalGraph G u).toSCC s).IsStrictSource ↔
      (G.toSCC s).IsStrictSource ∧ G.toSCC s ≤ G.toSCC u := by
  let H := phase1LocalGraph G u
  constructor
  · rintro ⟨hsrc, hnsink⟩
    have hex : ∃ x ∈ (H.toSCC s).carrier, ∃ y, H.Adj x y ∧ y ∉ (H.toSCC s).carrier := by
      by_contra hn; push Not at hn; exact hnsink (Digraph.SCC.isSink_iff_forall_adj.mpr hn)
    obtain ⟨x, hx, y, hxy, -⟩ := hex
    have hsu := (ReflTransGen.mono (phase1LocalGraph_le G u) _ _
      (Digraph.toSCC_eq_iff.mp hx).2).trans ((phase1LocalGraph_adj G u x y).mp hxy).2.2
    have hcar := phase1LocalGraph_toSCC_carrier_of_reachable G hsu
    refine ⟨⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun v hv a hav ↦ ?_, fun hGsink ↦ ?_⟩,
      Digraph.toSCC_le_iff.mpr hsu⟩
    · by_cases ha : a ∈ (G.toSCC s).carrier; · exact ha
      exact hcar ▸ hsrc.mem_carrier_of_adj (hcar ▸ hv) ((phase1LocalGraph_adj G u a v).mpr
        ⟨fun h ↦ ha (h ▸ hv), hav,
          ReflTransGen.head hav ((Digraph.toSCC_eq_iff.mp hv).1.trans hsu)⟩)
    · apply hnsink; rw [Digraph.SCC.isSink_iff_forall_adj]; intro v hv b hvb
      rw [hcar] at hv ⊢; exact hGsink.mem_carrier_of_adj hv (phase1LocalGraph_le G u hvb)
  · rintro ⟨⟨hGsrc, hGnsink⟩, hle⟩
    have hsu := Digraph.toSCC_le_iff.mp hle
    have hcar := phase1LocalGraph_toSCC_carrier_of_reachable G hsu
    refine ⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun v hv a hav ↦ ?_, fun hHsink ↦ ?_⟩
    · rw [hcar] at hv ⊢; exact hGsrc.mem_carrier_of_adj hv (phase1LocalGraph_le G u hav)
    · apply hGnsink; rw [Digraph.SCC.isSink_iff_forall_adj]; intro v hv b hvb
      by_cases hb : b ∈ (G.toSCC s).carrier; · exact hb
      exact hcar ▸ hHsink.mem_carrier_of_adj (hcar ▸ hv) ((phase1LocalGraph_adj G u v b).mpr
        ⟨fun h ↦ hb (h ▸ hv), hvb, (Digraph.toSCC_eq_iff.mp hv).1.trans hsu⟩)

/-- The set `S_u^\star` of lowest-ID representatives of strict-source SCCs in
`phase1LocalGraph G u`. -/
noncomputable def phase1LocalStrictSourceReps [Fintype V] [LinearOrder V]
    (G : Digraph V) (u : V) : Finset V := by
  classical
  let H := phase1LocalGraph G u
  exact Finset.univ.filter fun s ↦
    (H.toSCC s).IsStrictSource ∧ s = agentIdMin (H.toSCC s).finset (H.toSCC s).finset_nonempty

/-- Definitional unfolding of `phase1LocalStrictSourceReps`. -/
lemma phase1LocalStrictSourceReps_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase1LocalStrictSourceReps G u = by
      classical
      let H := phase1LocalGraph G u
      exact Finset.univ.filter fun s ↦
        (H.toSCC s).IsStrictSource ∧
          s = agentIdMin (H.toSCC s).finset (H.toSCC s).finset_nonempty := rfl

/-- Global specification of strict-source representatives reaching `u` in `G`. -/
noncomputable def strictSourceRepsLe [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun s ↦
    (G.toSCC s).IsStrictSource ∧ G.toSCC s ≤ G.toSCC u ∧
      s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty

/-- Definitional unfolding of `strictSourceRepsLe`. -/
lemma strictSourceRepsLe_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    strictSourceRepsLe G u = by
      classical
      exact Finset.univ.filter fun s ↦
        (G.toSCC s).IsStrictSource ∧ G.toSCC s ≤ G.toSCC u ∧
          s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty := rfl

/-- Membership characterization for `phase1LocalStrictSourceReps`. -/
@[simp, grind =] theorem mem_phase1LocalStrictSourceReps_iff [Fintype V] [LinearOrder V]
    {G : Digraph V} {u s : V} :
    s ∈ phase1LocalStrictSourceReps G u ↔
      (G.toSCC s).IsStrictSource ∧ G.toSCC s ≤ G.toSCC u ∧
        s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty := by
  classical
  simp only [phase1LocalStrictSourceReps, mem_filter, mem_univ, true_and]
  have hfin_eq : ∀ hle : G.toSCC s ≤ G.toSCC u,
      ((phase1LocalGraph G u).toSCC s).finset = (G.toSCC s).finset := fun hle ↦ by
    ext x; simp only [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier,
      phase1LocalGraph_toSCC_carrier_of_reachable G (Digraph.toSCC_le_iff.mp hle)]
  exact ⟨fun ⟨hH, hs⟩ ↦ let ⟨hG, hle⟩ := (phase1LocalGraph_toSCC_isStrictSource_iff G u s).mp hH
      ⟨hG, hle, by simpa only [hfin_eq hle] using hs⟩,
    fun ⟨hG, hle, hs⟩ ↦ ⟨(phase1LocalGraph_toSCC_isStrictSource_iff G u s).mpr ⟨hG, hle⟩,
        by simpa only [hfin_eq hle] using hs⟩⟩

/-- Agent `u`'s local set of reachable strict-source representatives coincides with
`strictSourceRepsLe G u`. -/
theorem phase1Local_targetProposals_eq [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase1LocalStrictSourceReps G u = strictSourceRepsLe G u := by
  classical ext s; simp [strictSourceRepsLe, mem_phase1LocalStrictSourceReps_iff]

end Phase1RepairedAndLocalKnowledge

end Papers.arxiv_2411_06880
