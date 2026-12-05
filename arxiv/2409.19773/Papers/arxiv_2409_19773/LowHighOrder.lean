module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.Dominators
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Digraph.Menger

/-!
# Low-high orderings of flat flowgraphs

This module proves the low-high ordering existence theorem for finite flat flowgraphs (flowgraphs
on `Option α` rooted at `none` with no non-trivial dominators), used in `IndependentTrees.lean` to
construct two independent spanning out-arborescences (`GeorgiadisTarjan2005`).

## Main definitions

* `Papers.arxiv_2409_19773.IsFlatFlowgraph`: a flowgraph on `Option α` rooted at `none` in which
  every vertex `c : α` is reachable from `none` and remains reachable after deleting any `x ≠ c`.

## Main results

* `Papers.arxiv_2409_19773.exists_lowHighRank_of_isFlatFlowgraph`: every finite flat flowgraph
  `H` on `Option α` admits an injective ranking `rk : α → ℕ` such that every `c : α` either has an
  arc from `none` or has incoming neighbors in `α` both strictly below and strictly above `c`.
-/

public section

namespace Papers.arxiv_2409_19773

open Finset Relation Set TauCeti

/-- A flat flowgraph on `Option α` rooted at `none`: every `c : α` is reachable from `none`,
and remains reachable from `none` after deleting any other `some x` (`x ≠ c`). -/
def IsFlatFlowgraph {α : Type*} (H : Digraph (Option α)) : Prop :=
  (∀ c : α, Nonempty (ArrowWalk H.AdjHom none (some c))) ∧
    ∀ c x : α, x ≠ c → ReachableAvoiding H.AdjHom {some x} none (some c)

/-- Characterization of `IsFlatFlowgraph`. -/
theorem isFlatFlowgraph_iff {α : Type*} {H : Digraph (Option α)} :
    IsFlatFlowgraph H ↔
      (∀ c : α, Nonempty (ArrowWalk H.AdjHom none (some c))) ∧
        ∀ c x : α, x ≠ c → ReachableAvoiding H.AdjHom {some x} none (some c) :=
  Iff.rfl

private theorem exists_minimal_flatFlowgraph {α : Type*} [Finite α] {H : Digraph (Option α)}
    (hH : IsFlatFlowgraph H) :
    ∃ H₀ : Digraph (Option α), H₀ ≤ H ∧ IsFlatFlowgraph H₀ ∧
      ∀ u v : Option α, H₀.Adj u v → ¬ IsFlatFlowgraph (H₀ \ edgeDigraph u v) := by
  suffices ∀ k : ℕ, ∀ M : Digraph (Option α), arcCount M = k → M ≤ H → IsFlatFlowgraph M →
      ∃ H₀ : Digraph (Option α), H₀ ≤ H ∧ IsFlatFlowgraph H₀ ∧
        ∀ u v : Option α, H₀.Adj u v → ¬ IsFlatFlowgraph (H₀ \ edgeDigraph u v) by
    exact this (arcCount H) H rfl le_rfl hH
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hk hMH hM
    by_cases hmin : ∀ u v : Option α, M.Adj u v → ¬ IsFlatFlowgraph (M \ edgeDigraph u v)
    · exact ⟨M, hMH, hM, hmin⟩
    · push Not at hmin
      obtain ⟨u, v, huv, hM'⟩ := hmin
      have hlt : arcCount (M \ edgeDigraph u v) < k := by
        rw [← hk]
        exact arcCount_lt_of_lt (sdiff_edgeDigraph_lt huv)
      exact ih _ hlt (M \ edgeDigraph u v) rfl (sdiff_le.trans hMH) hM'

/-- Lift a walk avoiding a specific arc `(u, v)` into `G \ edgeDigraph u v`. -/
private def toSdiffEdgeWalk {W : Type*} {G : Digraph W} {u v : W} {s t : W}
    (p : ArrowWalk G.AdjHom s t)
    (h : ∀ a ∈ p.arrows, ¬(a.1 = u ∧ a.2.1 = v)) :
    ArrowWalk (G \ edgeDigraph u v).AdjHom s t :=
  @Quiver.Path.rec W ⟨G.AdjHom⟩ s
    (fun t p ↦ (∀ a ∈ ArrowWalk.arrows (Q := G.AdjHom) p, ¬(a.1 = u ∧ a.2.1 = v)) →
      ArrowWalk (G \ edgeDigraph u v).AdjHom s t)
    (fun _ ↦ ArrowWalk.nil s)
    (fun p e ih h' ↦
      have hp : ∀ a ∈ ArrowWalk.arrows (Q := G.AdjHom) p, ¬(a.1 = u ∧ a.2.1 = v) := fun a ha ↦
        h' a (by
          change a ∈ (ArrowWalk.cons p e).arrows
          rw [ArrowWalk.arrows_cons]
          exact List.mem_append_left _ ha)
      have he : ¬(_ = u ∧ _ = v) := h' ⟨_, _, e⟩ (by
        change ⟨_, _, e⟩ ∈ (ArrowWalk.cons p e).arrows
        rw [ArrowWalk.arrows_cons]
        exact List.mem_append_right _ (List.mem_singleton_self _))
      (ih hp).cons ⟨⟨e.down, he⟩⟩)
    t p h

private theorem vertices_toSdiffEdgeWalk {W : Type*} {G : Digraph W} {u v : W}
    {s t : W} (p : ArrowWalk G.AdjHom s t) (h : ∀ a ∈ p.arrows, ¬(a.1 = u ∧ a.2.1 = v)) :
    (toSdiffEdgeWalk p h).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (ArrowWalk.cons (toSdiffEdgeWalk p _) _).vertices = (ArrowWalk.cons p e).vertices
    rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ih]

/-- In a simple path ending at `t` via last edge `(a, t)`, every arrow of the path whose target
is `t` has source `a`. -/
private theorem eq_of_mem_arrows_target_eq_of_isPath {W : Type*} {G : Digraph W} {s a t : W}
    {q : ArrowWalk G.AdjHom s a} {e : G.AdjHom a t} (hp : (ArrowWalk.cons q e).IsPath)
    {x : W} {e' : G.AdjHom x t} (he' : ⟨x, t, e'⟩ ∈ (ArrowWalk.cons q e).arrows) :
    x = a := by
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he'
  rcases he' with hq | heq
  · exfalso
    have hnot : t ∉ q.vertices := ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
    have hmem : t ∈ q.vertices := by
      rw [q.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x, t, e'⟩, hq, rfl⟩)
    exact hnot hmem
  · exact congrArg Sigma.fst heq

/-- Structure of an edge-minimal flat flowgraph `H₀`. -/
private theorem minimal_flat_structure {α : Type*} [Fintype α]
    {H₀ : Digraph (Option α)} [DecidableRel H₀.Adj]
    (hflat : IsFlatFlowgraph H₀)
    (hmin : ∀ u v : Option α, H₀.Adj u v → ¬ IsFlatFlowgraph (H₀ \ edgeDigraph u v)) :
    (∀ u : Option α, ¬ H₀.Adj u u) ∧
    (∀ u : Option α, ¬ H₀.Adj u none) ∧
    (∀ v : α, H₀.Adj none (some v) → ∀ u : α, ¬ H₀.Adj (some u) (some v)) ∧
    (∀ v : α, ¬ H₀.Adj none (some v) → #{u : α | H₀.Adj (some u) (some v)} = 2) := by
  classical
  have hpath0 : ∀ c : α, ∃ p : ArrowWalk H₀.AdjHom none (some c), p.IsPath := fun c ↦ by
    obtain ⟨p0⟩ := hflat.1 c
    obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_vertices_subset p0
    exact ⟨p, hp⟩
  have hpath_av : ∀ (c x : α), x ≠ c →
      ∃ p : ArrowWalk H₀.AdjHom none (some c), p.IsPath ∧ some x ∉ p.vertices := by
    intro c x hxc
    obtain ⟨p0, hp0⟩ := TauCeti.reachableAvoiding_def.mp (hflat.2 c x hxc)
    obtain ⟨p, hp, hsub⟩ := ArrowWalk.exists_isPath_vertices_subset p0
    exact ⟨p, hp, fun hmem ↦ hp0 (some x) (hsub hmem) rfl⟩
  have hloop : ∀ u : Option α, ¬ H₀.Adj u u := by
    intro u huu
    apply hmin u u huu
    have hno_loop : ∀ {c : α} (p : ArrowWalk H₀.AdjHom none (some c)), p.IsPath →
        ∀ a ∈ p.arrows, ¬(a.1 = u ∧ a.2.1 = u) := by
      rintro c p hp ⟨a₁, a₂, e⟩ ha ⟨rfl, h2⟩
      dsimp only at h2
      subst h2
      obtain ⟨p₁, p₂, hcomp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
      have hnodup := (ArrowWalk.isPath_def p).mp hp
      rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp] at hnodup
      have hnd2 := (List.nodup_append.mp hnodup).2.1
      rw [List.nodup_cons] at hnd2
      exact hnd2.1 (by rw [p₂.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self)
    refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
    · obtain ⟨p, hp⟩ := hpath0 c
      exact ⟨toSdiffEdgeWalk p (hno_loop p hp)⟩
    · obtain ⟨p, hp, hnotx⟩ := hpath_av c x hxc
      rw [TauCeti.reachableAvoiding_def]
      refine ⟨toSdiffEdgeWalk p (hno_loop p hp), fun z hz heq ↦ ?_⟩
      rw [vertices_toSdiffEdgeWalk] at hz
      exact hnotx (heq ▸ hz)
  have hnone : ∀ u : Option α, ¬ H₀.Adj u none := by
    intro u hun
    apply hmin u none hun
    have hno_in : ∀ {c : α} (p : ArrowWalk H₀.AdjHom none (some c)), p.IsPath →
        ∀ a ∈ p.arrows, ¬(a.1 = u ∧ a.2.1 = none) := by
      rintro c p hp ⟨a₁, a₂, e⟩ ha ⟨rfl, h2⟩
      dsimp only at h2
      subst h2
      have hnodup := (ArrowWalk.isPath_def p).mp hp
      rw [p.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hnodup
      exact hnodup.1 (List.mem_map.mpr ⟨⟨a₁, none, e⟩, ha, rfl⟩)
    refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
    · obtain ⟨p, hp⟩ := hpath0 c
      exact ⟨toSdiffEdgeWalk p (hno_in p hp)⟩
    · obtain ⟨p, hp, hnotx⟩ := hpath_av c x hxc
      rw [TauCeti.reachableAvoiding_def]
      refine ⟨toSdiffEdgeWalk p (hno_in p hp), fun z hz heq ↦ ?_⟩
      rw [vertices_toSdiffEdgeWalk] at hz
      exact hnotx (heq ▸ hz)
  have hdirect : ∀ v : α, H₀.Adj none (some v) → ∀ u : α, ¬ H₀.Adj (some u) (some v) := by
    intro v hdv u huv
    apply hmin (some u) (some v) huv
    have hreroute : ∀ {c : α} (p : ArrowWalk H₀.AdjHom none (some c)), p.IsPath →
        ∃ q : ArrowWalk (H₀ \ edgeDigraph (some u) (some v)).AdjHom none (some c),
          ∀ z ∈ q.vertices, z = none ∨ z ∈ p.vertices := by
      intro c p hp
      by_cases huse : ∃ e : H₀.AdjHom (some u) (some v), ⟨some u, some v, e⟩ ∈ p.arrows
      · obtain ⟨e, he⟩ := huse
        obtain ⟨p₁, p₂, hcomp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
        have hnodup := (ArrowWalk.isPath_def p).mp hp
        rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp] at hnodup
        have hnd_p2 : p₂.vertices.Nodup :=
          (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).2
        have hno2 : ∀ a ∈ p₂.arrows, ¬(a.1 = some u ∧ a.2.1 = some v) := by
          intro a ha ⟨_, h2⟩
          rw [p₂.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hnd_p2
          exact hnd_p2.1 (List.mem_map.mpr ⟨a, ha, h2⟩)
        let step : ArrowWalk (H₀ \ edgeDigraph (some u) (some v)).AdjHom none (some v) :=
          ArrowWalk.cons (ArrowWalk.nil none) ⟨⟨hdv, by simp⟩⟩
        refine ⟨step.comp (toSdiffEdgeWalk p₂ hno2), fun z hz ↦ ?_⟩
        rw [ArrowWalk.vertices_nil_cons_comp, vertices_toSdiffEdgeWalk, List.mem_cons] at hz
        rcases hz with rfl | hz2
        · exact Or.inl rfl
        · right
          rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, List.mem_append,
            List.mem_cons]
          exact Or.inr (Or.inr hz2)
      · have hno : ∀ a ∈ p.arrows, ¬(a.1 = some u ∧ a.2.1 = some v) := by
          rintro ⟨a₁, a₂, e⟩ ha ⟨rfl, rfl⟩
          exact huse ⟨e, ha⟩
        refine ⟨toSdiffEdgeWalk p hno, fun z hz ↦ ?_⟩
        rw [vertices_toSdiffEdgeWalk] at hz
        exact Or.inr hz
    refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
    · obtain ⟨p, hp⟩ := hpath0 c
      obtain ⟨q, _⟩ := hreroute p hp
      exact ⟨q⟩
    · obtain ⟨p, hp, hnotx⟩ := hpath_av c x hxc
      obtain ⟨q, hq⟩ := hreroute p hp
      rw [TauCeti.reachableAvoiding_def]
      refine ⟨q, fun z hz heq ↦ ?_⟩
      subst heq
      rcases hq (some x) hz with h | h
      · cases h
      · exact hnotx h
  have hindeg : ∀ v : α, ¬ H₀.Adj none (some v) → #{u : α | H₀.Adj (some u) (some v)} = 2 := by
    intro v hndv
    have hreach2 : ∀ X : Finset (Option α), none ∉ X → some v ∉ X → #X < 2 →
        ReachableAvoiding H₀.AdjHom (X : Set (Option α)) none (some v) := by
      intro X hnoneX hvX hX
      have hcard : #X = 0 ∨ #X = 1 := by omega
      rcases hcard with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        subst h0
        rw [Finset.coe_empty, TauCeti.reachableAvoiding_empty_iff]
        exact hflat.1 v
      · obtain ⟨z, hXeq⟩ := Finset.card_eq_one.mp h1
        subst hXeq
        cases z with
        | none => exact (hnoneX (by simp)).elim
        | some x =>
          have hxv : x ≠ v := fun h ↦ hvX (by simp [h])
          simpa only [Finset.coe_singleton] using hflat.2 v x hxv
    obtain ⟨P, hPpath, hPdisj⟩ :=
      (Digraph.forall_reachableAvoiding_iff_exists_paths (D := H₀) (s := none) (t := some v) 2).mp
        hreach2
    have hpredP : ∀ i : Fin 2, ∃ a : α, H₀.Adj (some a) (some v) ∧
        some a ∈ (P i).vertices ∧ a ≠ v ∧
        ∀ b ∈ (P i).arrows, b.2.1 = some v → b.1 = some a := by
      intro i
      generalize hPi : P i = pi
      have hpi_path : ArrowWalk.IsPath pi := hPi ▸ hPpath i
      cases pi with
      | @cons u _ q e =>
        cases u with
        | none => exact (hndv e.down).elim
        | some a =>
          have hav : a ≠ v := fun h ↦ hloop (some v) (h ▸ e.down)
          refine ⟨a, e.down, ?_, hav, ?_⟩
          · change some a ∈ (ArrowWalk.cons q e).vertices
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? q))
          · rintro ⟨b₁, b₂, eb⟩ hb hb2
            dsimp only at hb2
            subst hb2
            exact eq_of_mem_arrows_target_eq_of_isPath hpi_path hb
    obtain ⟨a₀, ha₀_adj, ha₀_mem, ha₀_ne, ha₀_uniq⟩ := hpredP 0
    obtain ⟨a₁, ha₁_adj, ha₁_mem, ha₁_ne, ha₁_uniq⟩ := hpredP 1
    have hne01 : a₀ ≠ a₁ := by
      intro heq
      have hdis := (ArrowWalk.internallyDisjoint_def (p := P 0) (q := P 1)).mp
        (hPdisj (by decide : (0 : Fin 2) ≠ 1)) (some a₀) ha₀_mem (heq ▸ ha₁_mem)
      rcases hdis with h | h
      · cases h
      · exact ha₀_ne (Option.some.inj h)
    have hsub :
        ({a₀, a₁} : Finset α) = Finset.univ.filter fun u : α ↦ H₀.Adj (some u) (some v) := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ha₀_adj
        · exact ha₁_adj
      · intro huv
        by_contra hnot
        push Not at hnot
        obtain ⟨hu0, hu1⟩ := hnot
        apply hmin (some u) (some v) huv
        have hP_no : ∀ i : Fin 2, ∀ b ∈ (P i).arrows, ¬(b.1 = some u ∧ b.2.1 = some v) := by
          intro i b hb ⟨h1, h2⟩
          fin_cases i
          · exact hu0 (Option.some.inj (h1.symm.trans (ha₀_uniq b hb h2)))
          · exact hu1 (Option.some.inj (h1.symm.trans (ha₁_uniq b hb h2)))
        have hreroute : ∀ {c : α} (p : ArrowWalk H₀.AdjHom none (some c)) (i : Fin 2), p.IsPath →
            ∃ q : ArrowWalk (H₀ \ edgeDigraph (some u) (some v)).AdjHom none (some c),
              ∀ z ∈ q.vertices, z ∈ (P i).vertices ∨ z ∈ p.vertices := by
          intro c p i hp
          by_cases huse : ∃ e : H₀.AdjHom (some u) (some v), ⟨some u, some v, e⟩ ∈ p.arrows
          · obtain ⟨e, he⟩ := huse
            obtain ⟨p₁, p₂, hcomp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
            have hnodup := (ArrowWalk.isPath_def p).mp hp
            rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp] at hnodup
            have hnd_p2 : p₂.vertices.Nodup :=
              (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).2
            have hno2 : ∀ a ∈ p₂.arrows, ¬(a.1 = some u ∧ a.2.1 = some v) := by
              intro a ha ⟨_, h2⟩
              rw [p₂.vertices_eq_cons_map_target_arrows, List.nodup_cons] at hnd_p2
              exact hnd_p2.1 (List.mem_map.mpr ⟨a, ha, h2⟩)
            let q := (toSdiffEdgeWalk (P i) (hP_no i)).comp (toSdiffEdgeWalk p₂ hno2)
            refine ⟨q, fun z hz ↦ ?_⟩
            rw [ArrowWalk.vertices_comp, vertices_toSdiffEdgeWalk, vertices_toSdiffEdgeWalk,
              List.mem_append] at hz
            rcases hz with hz1 | hz2
            · exact Or.inl (List.mem_of_mem_dropLast hz1)
            · right
              rw [hcomp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp, List.mem_append,
                List.mem_cons]
              exact Or.inr (Or.inr hz2)
          · have hno : ∀ a ∈ p.arrows, ¬(a.1 = some u ∧ a.2.1 = some v) := by
              rintro ⟨a₁, a₂, e⟩ ha ⟨rfl, rfl⟩
              exact huse ⟨e, ha⟩
            refine ⟨toSdiffEdgeWalk p hno, fun z hz ↦ ?_⟩
            rw [vertices_toSdiffEdgeWalk] at hz
            exact Or.inr hz
        refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
        · obtain ⟨p, hp⟩ := hpath0 c
          obtain ⟨q, _⟩ := hreroute p 0 hp
          exact ⟨q⟩
        · obtain ⟨p, hp, hnotx⟩ := hpath_av c x hxc
          rw [TauCeti.reachableAvoiding_def]
          by_cases hx_eq_v : x = v
          · have hno : ∀ a ∈ p.arrows, ¬(a.1 = some u ∧ a.2.1 = some v) := by
              intro a ha ⟨_, h2⟩
              apply hnotx
              rw [hx_eq_v, p.vertices_eq_cons_map_target_arrows]
              exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, h2⟩)
            refine ⟨toSdiffEdgeWalk p hno, fun z hz heq ↦ ?_⟩
            rw [vertices_toSdiffEdgeWalk] at hz
            exact hnotx (heq ▸ hz)
          · have hex_i : ∃ i : Fin 2, some x ∉ (P i).vertices := by
              by_contra hall
              push Not at hall
              have hdis := (ArrowWalk.internallyDisjoint_def (p := P 0) (q := P 1)).mp
                (hPdisj (by decide : (0 : Fin 2) ≠ 1)) (some x) (hall 0) (hall 1)
              rcases hdis with h | h
              · cases h
              · exact hx_eq_v (Option.some.inj h)
            obtain ⟨i, hi⟩ := hex_i
            obtain ⟨q, hq⟩ := hreroute p i hp
            refine ⟨q, fun z hz heq ↦ ?_⟩
            subst heq
            rcases hq (some x) hz with h | h
            · exact hi h
            · exact hnotx h
    rw [← hsub, Finset.card_pair hne01]
  exact ⟨hloop, hnone, hdirect, hindeg⟩

/-- Insert `v` immediately after `p` in an injective ranking `rk' : {x : α // x ≠ v} → ℕ`. -/
private def rkAfter {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p : {x : α // x ≠ v}) (x : α) : ℕ :=
  if h : x = v then 2 * rk' p + 1 else 2 * rk' ⟨x, h⟩

/-- Insert `v` immediately before `p` in an injective ranking `rk' : {x : α // x ≠ v} → ℕ`. -/
private def rkBefore {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p : {x : α // x ≠ v}) (x : α) : ℕ :=
  if h : x = v then 2 * rk' p else 2 * rk' ⟨x, h⟩ + 1

private theorem rkAfter_self {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p : {x : α // x ≠ v}) : rkAfter v rk' p v = 2 * rk' p + 1 := by
  simp [rkAfter]

private theorem rkAfter_val {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p x : {x : α // x ≠ v}) : rkAfter v rk' p x.1 = 2 * rk' x := by
  simp only [rkAfter, x.2, ↓reduceDIte]

private theorem rkBefore_self {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p : {x : α // x ≠ v}) : rkBefore v rk' p v = 2 * rk' p := by
  simp [rkBefore]

private theorem rkBefore_val {α : Type*} [DecidableEq α] (v : α) (rk' : {x : α // x ≠ v} → ℕ)
    (p x : {x : α // x ≠ v}) : rkBefore v rk' p x.1 = 2 * rk' x + 1 := by
  simp only [rkBefore, x.2, ↓reduceDIte]

private theorem rkAfter_injective {α : Type*} [DecidableEq α] (v : α)
    {rk' : {x : α // x ≠ v} → ℕ} (hinj : Function.Injective rk') (p : {x : α // x ≠ v}) :
    Function.Injective (rkAfter v rk' p) := by
  intro x y h
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact hx.trans hy.symm
  · rw [hx, rkAfter_self, rkAfter_val v rk' p ⟨y, hy⟩] at h; omega
  · rw [hy, rkAfter_self, rkAfter_val v rk' p ⟨x, hx⟩] at h; omega
  · rw [rkAfter_val v rk' p ⟨x, hx⟩, rkAfter_val v rk' p ⟨y, hy⟩] at h
    exact congrArg Subtype.val (hinj (by omega : rk' ⟨x, hx⟩ = rk' ⟨y, hy⟩))

private theorem rkBefore_injective {α : Type*} [DecidableEq α] (v : α)
    {rk' : {x : α // x ≠ v} → ℕ} (hinj : Function.Injective rk') (p : {x : α // x ≠ v}) :
    Function.Injective (rkBefore v rk' p) := by
  intro x y h
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact hx.trans hy.symm
  · rw [hx, rkBefore_self, rkBefore_val v rk' p ⟨y, hy⟩] at h; omega
  · rw [hy, rkBefore_self, rkBefore_val v rk' p ⟨x, hx⟩] at h; omega
  · rw [rkBefore_val v rk' p ⟨x, hx⟩, rkBefore_val v rk' p ⟨y, hy⟩] at h
    exact congrArg Subtype.val (hinj (by omega : rk' ⟨x, hx⟩ = rk' ⟨y, hy⟩))

/-- Every finite flat flowgraph `H` on `Option α` admits an injective low-high ranking
`rk : α → ℕ` such that every `c : α` either has an arc from `none` or has incoming neighbors
`u₁, u₂ : α` with `rk u₁ < rk c < rk u₂`. -/
theorem exists_lowHighRank_of_isFlatFlowgraph {α : Type*} [Finite α]
    {H : Digraph (Option α)} (hflat : IsFlatFlowgraph H) :
    ∃ rk : α → ℕ, Function.Injective rk ∧
      ∀ c : α, H.Adj none (some c) ∨
        ∃ u₁ u₂ : α, H.Adj (some u₁) (some c) ∧ H.Adj (some u₂) (some c) ∧
          rk u₁ < rk c ∧ rk c < rk u₂ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  suffices ∀ (k : ℕ) {β : Type _} [Fintype β], Fintype.card β = k →
      ∀ (M : Digraph (Option β)), IsFlatFlowgraph M →
        ∃ rk : β → ℕ, Function.Injective rk ∧
          ∀ c : β, M.Adj none (some c) ∨
            ∃ u₁ u₂ : β, M.Adj (some u₁) (some c) ∧ M.Adj (some u₂) (some c) ∧
              rk u₁ < rk c ∧ rk c < rk u₂ by
    exact this (Fintype.card α) rfl H hflat
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro β _ hk M hM
    classical
    obtain ⟨H₀, hH₀le, hflat₀, hmin₀⟩ := exists_minimal_flatFlowgraph hM
    suffices ∃ rk : β → ℕ, Function.Injective rk ∧
        ∀ c : β, H₀.Adj none (some c) ∨
          ∃ u₁ u₂ : β, H₀.Adj (some u₁) (some c) ∧ H₀.Adj (some u₂) (some c) ∧
            rk u₁ < rk c ∧ rk c < rk u₂ by
      obtain ⟨rk, hinj, hLH⟩ := this
      refine ⟨rk, hinj, fun c ↦ ?_⟩
      rcases hLH c with h | ⟨u₁, u₂, h1, h2, hlt1, hlt2⟩
      · exact Or.inl (hH₀le h)
      · exact Or.inr ⟨u₁, u₂, hH₀le h1, hH₀le h2, hlt1, hlt2⟩
    obtain ⟨hloop, hno_in_none, hdirect, hindeg⟩ := minimal_flat_structure hflat₀ hmin₀
    let S : Finset β := Finset.univ.filter fun a : β ↦ H₀.Adj none (some a)
    by_cases hSall : S = Finset.univ
    · refine ⟨fun a ↦ (Fintype.equivFin β a).1,
        fun a b h ↦ (Fintype.equivFin β).injective (Fin.ext h), fun c ↦ Or.inl ?_⟩
      have hc : c ∈ S := by rw [hSall]; exact Finset.mem_univ c
      exact (Finset.mem_filter.mp hc).2
    · have hScompl : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hSall
        ext a
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot
        have : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩
        rw [hemp] at this
        exact Finset.notMem_empty a this
      have hScard : 2 ≤ #S := by
        obtain ⟨y, hy⟩ := hScompl
        have hyS : ¬ H₀.Adj none (some y) := by simpa [S] using (Finset.mem_sdiff.mp hy).2
        have hfirst : ∀ (p : ArrowWalk H₀.AdjHom none (some y)),
            ∃ s : β, s ∈ S ∧ some s ∈ p.vertices := by
          intro p
          have hstep : ∀ {t : Option β} (q : ArrowWalk H₀.AdjHom none t),
              t ≠ none → ∃ s : β, s ∈ S ∧ some s ∈ q.vertices := by
            intro t q
            induction q with
            | nil => intro h; exact (h rfl).elim
            | @cons a b q' e ihq =>
              intro hb
              cases a with
              | none =>
                cases b with
                | none => exact (hb rfl).elim
                | some s =>
                  refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.down⟩, ?_⟩
                  change some s ∈ (ArrowWalk.cons q' e).vertices
                  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                    List.mem_singleton]
                  exact Or.inr rfl
              | some a' =>
                obtain ⟨s, hsS, hsmem⟩ := ihq (Option.some_ne_none a')
                refine ⟨s, hsS, ?_⟩
                change some s ∈ (ArrowWalk.cons q' e).vertices
                rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
                exact Or.inl hsmem
          exact hstep p (Option.some_ne_none y)
        obtain ⟨p0⟩ := hflat₀.1 y
        obtain ⟨s₁, hs₁S, _⟩ := hfirst p0
        have hs₁y : s₁ ≠ y := fun h ↦ hyS (h ▸ (Finset.mem_filter.mp hs₁S).2)
        obtain ⟨p1, hp1⟩ := TauCeti.reachableAvoiding_def.mp (hflat₀.2 y s₁ hs₁y)
        obtain ⟨s₂, hs₂S, hs₂mem⟩ := hfirst p1
        have h12 : s₁ ≠ s₂ := fun h ↦ hp1 (some s₂) hs₂mem (by simp [h])
        have hpair : ({s₁, s₂} : Finset β) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        calc
          2 = #({s₁, s₂} : Finset β) := (Finset.card_pair h12).symm
          _ ≤ #S := Finset.card_le_card hpair
      -- Case A: some vertex `v : β` has out-degree 0 inside `β`.
      by_cases hsink : ∃ v : β, ∀ w : β, ¬ H₀.Adj (some v) (some w)
      · obtain ⟨v, hv_sink⟩ := hsink
        let β' := {x : β // x ≠ v}
        have hcard' : Fintype.card β' < k := by
          rw [← hk, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨v⟩
          omega
        let emb : Option β' → Option β := Option.map Subtype.val
        let H' : Digraph (Option β') := { Adj := fun a b ↦ H₀.Adj (emb a) (emb b) }
        have hlift_path : ∀ {c : β'}, ∀ (p : ArrowWalk H₀.AdjHom none (some c.1)), p.IsPath →
            ∃ q : ArrowWalk H'.AdjHom none (some c),
              ∀ z : Option β', z ∈ q.vertices → emb z ∈ p.vertices := by
          intro c p _
          have hno_v : some v ∉ p.vertices := by
            intro hvmem
            obtain ⟨_, p₂, _⟩ := exists_split_of_mem_vertices p hvmem
            have hfirst_out : ∀ {t : Option β} (r : ArrowWalk H₀.AdjHom (some v) t),
                t ≠ some v → ∃ w : Option β, H₀.Adj (some v) w := by
              intro t r
              induction r with
              | nil => intro h; exact (h rfl).elim
              | @cons x y r' er ihr =>
                intro _
                by_cases hx : x = some v
                · exact ⟨y, hx ▸ er.down⟩
                · exact ihr hx
            obtain ⟨w, hvw⟩ := hfirst_out p₂ (fun h ↦ c.2 (Option.some.inj h))
            cases w with
            | none => exact hno_in_none (some v) hvw
            | some w' => exact hv_sink w' hvw
          have hbuild : ∀ {t : Option β} (r : ArrowWalk H₀.AdjHom none t)
              (_ : ∀ z ∈ r.vertices, z ≠ some v) (t' : Option β'), emb t' = t →
                ∃ q : ArrowWalk H'.AdjHom none t',
                  ∀ z ∈ q.vertices, emb z ∈ r.vertices := by
            intro t r
            induction r with
            | nil =>
              intro _ t' ht'
              cases t' with
              | none =>
                exact ⟨ArrowWalk.nil none, fun z hz ↦ by
                  rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
                  subst hz
                  exact List.mem_singleton_self _⟩
              | some _ => cases ht'
            | @cons a b r' e ihr =>
              intro hno t' ht'
              have ha_ne : a ≠ some v := hno a (by
                change a ∈ (ArrowWalk.cons r' e).vertices
                rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
                exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? r')))
              have hno' : ∀ z ∈ ArrowWalk.vertices r', z ≠ some v := fun z hz ↦ hno z (by
                change z ∈ (ArrowWalk.cons r' e).vertices
                rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
                exact Or.inl hz)
              have hex_a' : ∃ a' : Option β', emb a' = a := by
                cases a with
                | none => exact ⟨none, rfl⟩
                | some a0 => exact ⟨some ⟨a0, fun h ↦ ha_ne (by simp [h])⟩, rfl⟩
              obtain ⟨a', ha'⟩ := hex_a'
              obtain ⟨q', hq'⟩ := ihr hno' a' ha'
              have hadj' : H'.Adj a' t' := by
                change H₀.Adj (emb a') (emb t')
                rw [ha', ht']
                exact e.down
              refine ⟨q'.cons ⟨hadj'⟩, fun z hz ↦ ?_⟩
              change z ∈ (ArrowWalk.cons q' _).vertices at hz
              change emb z ∈ (ArrowWalk.cons r' e).vertices
              rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                List.mem_singleton] at hz ⊢
              rcases hz with hz | rfl
              · exact Or.inl (hq' z hz)
              · exact Or.inr ht'
          exact hbuild p (fun z hz heq ↦ hno_v (heq ▸ hz)) (some c) rfl
        have hflat' : IsFlatFlowgraph H' := by
          refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
          · obtain ⟨p0⟩ := hflat₀.1 c.1
            obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_vertices_subset p0
            obtain ⟨q, _⟩ := hlift_path p hp
            exact ⟨q⟩
          · obtain ⟨p0, hp0⟩ := TauCeti.reachableAvoiding_def.mp
              (hflat₀.2 c.1 x.1 (fun h ↦ hxc (Subtype.ext h)))
            obtain ⟨p, hp, hsub⟩ := ArrowWalk.exists_isPath_vertices_subset p0
            obtain ⟨q, hq⟩ := hlift_path p hp
            rw [TauCeti.reachableAvoiding_def]
            refine ⟨q, fun z hz heq ↦ ?_⟩
            subst heq
            exact hp0 (some x.1) (hsub (hq (some x) hz)) rfl
        obtain ⟨rk', hinj', hLH'⟩ := ih (Fintype.card β') hcard' rfl H' hflat'
        by_cases hvS : H₀.Adj none (some v)
        · let rk : β → ℕ := fun x ↦ if h : x = v then 0 else rk' ⟨x, h⟩ + 1
          have hrk_val : ∀ x : β', rk x.1 = rk' x + 1 := fun ⟨x, hx⟩ ↦ by
            simp only [rk, hx, ↓reduceDIte]
          have hinj : Function.Injective rk := by
            intro x y h
            by_cases hx : x = v <;> by_cases hy : y = v
            · exact hx.trans hy.symm
            · simp only [rk, hx, hy, ↓reduceDIte] at h; omega
            · simp only [rk, hx, hy, ↓reduceDIte] at h; omega
            · rw [hrk_val ⟨x, hx⟩, hrk_val ⟨y, hy⟩] at h
              exact congrArg Subtype.val (hinj' (by omega : rk' ⟨x, hx⟩ = rk' ⟨y, hy⟩))
          refine ⟨rk, hinj, fun c ↦ ?_⟩
          by_cases hcv : c = v
          · exact Or.inl (hcv ▸ hvS)
          · rcases hLH' ⟨c, hcv⟩ with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
            · exact Or.inl h
            · refine Or.inr ⟨x₁.1, x₂.1, h1, h2, ?_, ?_⟩
              · rw [hrk_val x₁, hrk_val ⟨c, hcv⟩]; omega
              · rw [hrk_val ⟨c, hcv⟩, hrk_val x₂]; omega
        · obtain ⟨u₁, u₂, hu12, hpair⟩ := Finset.card_eq_two.mp (hindeg v hvS)
          have hu₁ : H₀.Adj (some u₁) (some v) := by
            have : u₁ ∈ Finset.univ.filter fun u : β ↦ H₀.Adj (some u) (some v) := by
              rw [hpair]; simp
            exact (Finset.mem_filter.mp this).2
          have hu₂ : H₀.Adj (some u₂) (some v) := by
            have : u₂ ∈ Finset.univ.filter fun u : β ↦ H₀.Adj (some u) (some v) := by
              rw [hpair]; simp
            exact (Finset.mem_filter.mp this).2
          have hu₁v : u₁ ≠ v := fun h ↦ hloop (some v) (h ▸ hu₁)
          have hu₂v : u₂ ≠ v := fun h ↦ hloop (some v) (h ▸ hu₂)
          let u₁' : β' := ⟨u₁, hu₁v⟩
          let u₂' : β' := ⟨u₂, hu₂v⟩
          have hrk_ne : rk' u₁' ≠ rk' u₂' := fun h ↦ hu12 (congrArg Subtype.val (hinj' h))
          let a : β' := if rk' u₁' < rk' u₂' then u₁' else u₂'
          let b : β' := if rk' u₁' < rk' u₂' then u₂' else u₁'
          have hab_lt : rk' a < rk' b := by dsimp only [a, b]; split_ifs <;> omega
          have ha_adj : H₀.Adj (some a.1) (some v) := by
            dsimp only [a]; split_ifs <;> assumption
          have hb_adj : H₀.Adj (some b.1) (some v) := by
            dsimp only [b]; split_ifs <;> assumption
          refine ⟨rkAfter v rk' a, rkAfter_injective v hinj' a, fun c ↦ ?_⟩
          by_cases hcv : c = v
          · subst hcv
            refine Or.inr ⟨a.1, b.1, ha_adj, hb_adj, ?_, ?_⟩
            · rw [rkAfter_val, rkAfter_self]; omega
            · rw [rkAfter_self, rkAfter_val]; omega
          · rcases hLH' ⟨c, hcv⟩ with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
            · exact Or.inl h
            · refine Or.inr ⟨x₁.1, x₂.1, h1, h2, ?_, ?_⟩
              · rw [rkAfter_val, rkAfter_val v rk' a ⟨c, hcv⟩]; omega
              · rw [rkAfter_val v rk' a ⟨c, hcv⟩, rkAfter_val]; omega
      · -- Case B: every vertex in `β` has out-degree ≥ 1 inside `β`.
        push Not at hsink
        have hsum_in : ∑ x : β, #{u : β | H₀.Adj (some u) (some x)} =
            2 * #(Finset.univ \ S) := by
          have hsplit : ∑ x : β, #{u : β | H₀.Adj (some u) (some x)} =
              ∑ x ∈ S, #{u : β | H₀.Adj (some u) (some x)} +
              ∑ x ∈ Finset.univ \ S, #{u : β | H₀.Adj (some u) (some x)} := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
              (Finset.subset_univ S)]
          rw [hsplit]
          have hS0 : ∑ x ∈ S, #{u : β | H₀.Adj (some u) (some x)} = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun u _ ↦ hdirect x (Finset.mem_filter.mp hx).2 u
          have hC2 : ∑ x ∈ Finset.univ \ S, #{u : β | H₀.Adj (some u) (some x)} =
              2 * #(Finset.univ \ S) := by
            calc
              ∑ x ∈ Finset.univ \ S, #{u : β | H₀.Adj (some u) (some x)}
                  = ∑ _x ∈ Finset.univ \ S, 2 := Finset.sum_congr rfl fun x hx ↦
                    hindeg x (by simpa [S] using (Finset.mem_sdiff.mp hx).2)
              _ = 2 * #(Finset.univ \ S) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hS0, zero_add, hC2]
        have hsum_eq : ∑ u : β, #{w : β | H₀.Adj (some u) (some w)} =
            ∑ x : β, #{u : β | H₀.Adj (some u) (some x)} := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        have hS_out : #S ≤ ∑ u ∈ S, #{w : β | H₀.Adj (some u) (some w)} := by
          calc
            #S = ∑ _u ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ u ∈ S, #{w : β | H₀.Adj (some u) (some w)} := Finset.sum_le_sum fun u _ ↦ by
                obtain ⟨w, huw⟩ := hsink u
                exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
        have hC_out_lt :
            ∑ v ∈ Finset.univ \ S, #{w : β | H₀.Adj (some v) (some w)} <
              2 * #(Finset.univ \ S) := by
          have hsplit : ∑ u : β, #{w : β | H₀.Adj (some u) (some w)} =
              ∑ u ∈ S, #{w : β | H₀.Adj (some u) (some w)} +
              ∑ v ∈ Finset.univ \ S, #{w : β | H₀.Adj (some v) (some w)} := by
            rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
              (Finset.subset_univ S)]
          omega
        have hex_v : ∃ v ∈ Finset.univ \ S, #{w : β | H₀.Adj (some v) (some w)} < 2 := by
          by_contra hall
          push Not at hall
          have hge : 2 * #(Finset.univ \ S) ≤
              ∑ v ∈ Finset.univ \ S, #{w : β | H₀.Adj (some v) (some w)} := by
            calc
              2 * #(Finset.univ \ S) = ∑ _v ∈ Finset.univ \ S, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ v ∈ Finset.univ \ S, #{w : β | H₀.Adj (some v) (some w)} :=
                Finset.sum_le_sum hall
          omega
        obtain ⟨v, hvC, hv_lt2⟩ := hex_v
        have hvS : ¬ H₀.Adj none (some v) := by simpa [S] using (Finset.mem_sdiff.mp hvC).2
        have hv_pos : 0 < #{w : β | H₀.Adj (some v) (some w)} := by
          obtain ⟨w, hvw⟩ := hsink v
          exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
        have hv_out1 : #{w : β | H₀.Adj (some v) (some w)} = 1 := by omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hv_out1
        have hvw : H₀.Adj (some v) (some w) := by
          have : w ∈ Finset.univ.filter fun y : β ↦ H₀.Adj (some v) (some y) := by
            rw [hw_eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hv_out_uniq : ∀ y : β, H₀.Adj (some v) (some y) → y = w := fun y hvy ↦ by
          have : y ∈ ({w} : Finset β) := by
            rw [← hw_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
          exact Finset.mem_singleton.mp this
        have hwv : w ≠ v := fun h ↦ hloop (some v) (h ▸ hvw)
        obtain ⟨u₁, u₂, hu12, hu_eq⟩ := Finset.card_eq_two.mp (hindeg v hvS)
        have hu₁ : H₀.Adj (some u₁) (some v) := by
          have : u₁ ∈ Finset.univ.filter fun u : β ↦ H₀.Adj (some u) (some v) := by
            rw [hu_eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hu₂ : H₀.Adj (some u₂) (some v) := by
          have : u₂ ∈ Finset.univ.filter fun u : β ↦ H₀.Adj (some u) (some v) := by
            rw [hu_eq]; simp
          exact (Finset.mem_filter.mp this).2
        have hv_in_mem : ∀ u : β, H₀.Adj (some u) (some v) → u = u₁ ∨ u = u₂ := fun u huv ↦ by
          have : u ∈ ({u₁, u₂} : Finset β) := by
            rw [← hu_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
          simpa using this
        have hu₁v : u₁ ≠ v := fun h ↦ hloop (some v) (h ▸ hu₁)
        have hu₂v : u₂ ≠ v := fun h ↦ hloop (some v) (h ▸ hu₂)
        let β' := {x : β // x ≠ v}
        have hcard' : Fintype.card β' < k := by
          rw [← hk, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨v⟩
          omega
        let emb : Option β' → Option β := Option.map Subtype.val
        let H' : Digraph (Option β') :=
          { Adj := fun a b ↦ H₀.Adj (emb a) (emb b) ∨
              (emb b = some w ∧ (emb a = some u₁ ∨ emb a = some u₂) ∧ emb a ≠ emb b) }
        have hbypass : ∀ {c : β'} (p : ArrowWalk H₀.AdjHom none (some c.1)), p.IsPath →
            ∃ q : ArrowWalk H'.AdjHom none (some c),
              ∀ z ∈ q.vertices, emb z ∈ p.vertices := by
          intro c p hp
          have hrec : ∀ (len : ℕ) {t : Option β} (r : ArrowWalk H₀.AdjHom none t),
              ArrowWalk.length r = len → ArrowWalk.IsPath r → ∀ (t' : Option β'), emb t' = t →
                ∃ q : ArrowWalk H'.AdjHom none t',
                  ∀ z ∈ q.vertices, emb z ∈ r.vertices := by
            intro len
            induction len using Nat.strong_induction_on with
            | _ len ihlen =>
              intro t r hlen hrp t' ht'
              cases r with
              | nil =>
                cases t' with
                | none =>
                  exact ⟨ArrowWalk.nil none, fun z hz ↦ by
                    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz
                    subst hz
                    exact List.mem_singleton_self _⟩
                | some _ => cases ht'
              | @cons a _ r' e =>
                by_cases hav : a = some v
                · subst hav
                  have htw : t = some w := by
                    cases t with
                    | none => exact (hno_in_none (some v) e.down).elim
                    | some b0 => exact congrArg some (hv_out_uniq b0 e.down)
                  cases r' with
                  | @cons a0 _ r'' e0 =>
                    have ha0_eq : a0 = some u₁ ∨ a0 = some u₂ := by
                      cases a0 with
                      | none => exact (hvS e0.down).elim
                      | some u =>
                        rcases hv_in_mem u e0.down with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr rfl
                    have ha0_ne_v : a0 ≠ some v := by
                      rcases ha0_eq with rfl | rfl
                      · exact fun h ↦ hu₁v (Option.some.inj h)
                      · exact fun h ↦ hu₂v (Option.some.inj h)
                    have hex_a0' : ∃ a0' : Option β', emb a0' = a0 := by
                      cases a0 with
                      | none => exact ⟨none, rfl⟩
                      | some u => exact ⟨some ⟨u, fun h ↦ ha0_ne_v (by simp [h])⟩, rfl⟩
                    obtain ⟨a0', ha0'⟩ := hex_a0'
                    have hlt_len : ArrowWalk.length r'' < len := by
                      rw [← hlen]
                      change ArrowWalk.length r'' < ArrowWalk.length r'' + 1 + 1
                      omega
                    have hr''_path : ArrowWalk.IsPath r'' :=
                      ArrowWalk.IsPath.of_cons (ArrowWalk.IsPath.of_cons hrp)
                    obtain ⟨q'', hq''⟩ :=
                      ihlen (ArrowWalk.length r'') hlt_len r'' rfl hr''_path a0' ha0'
                    have ha0_ne_t : a0 ≠ t := by
                      intro heq
                      have hnott : t ∉ (ArrowWalk.cons r'' e0).vertices :=
                        ArrowWalk.IsPath.target_notMem_vertices_of_cons hrp
                      apply hnott
                      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, ← heq]
                      exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? r''))
                    have hadj' : H'.Adj a0' t' := Or.inr ⟨ht'.trans htw, by rw [ha0']; exact ha0_eq,
                      by rw [ha0', ht']; exact ha0_ne_t⟩
                    refine ⟨q''.cons ⟨hadj'⟩, fun z hz ↦ ?_⟩
                    change z ∈ (ArrowWalk.cons q'' _).vertices at hz
                    change emb z ∈ (ArrowWalk.cons (ArrowWalk.cons r'' e0) e).vertices
                    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                      List.mem_singleton] at hz ⊢
                    rcases hz with hz | rfl
                    · left
                      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
                      exact Or.inl (hq'' z hz)
                    · exact Or.inr ht'
                · have hex_a' : ∃ a' : Option β', emb a' = a := by
                    cases a with
                    | none => exact ⟨none, rfl⟩
                    | some u => exact ⟨some ⟨u, fun h ↦ hav (by simp [h])⟩, rfl⟩
                  obtain ⟨a', ha'⟩ := hex_a'
                  have hlt_len : ArrowWalk.length r' < len := by
                    rw [← hlen]
                    change ArrowWalk.length r' < ArrowWalk.length r' + 1
                    omega
                  obtain ⟨q', hq'⟩ := ihlen (ArrowWalk.length r') hlt_len r' rfl
                    (ArrowWalk.IsPath.of_cons hrp) a' ha'
                  refine ⟨q'.cons ⟨Or.inl (by rw [ha', ht']; exact e.down)⟩, fun z hz ↦ ?_⟩
                  change z ∈ (ArrowWalk.cons q' _).vertices at hz
                  change emb z ∈ (ArrowWalk.cons r' e).vertices
                  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
                    List.mem_singleton] at hz ⊢
                  rcases hz with hz | rfl
                  · exact Or.inl (hq' z hz)
                  · exact Or.inr ht'
          exact hrec (ArrowWalk.length p) p rfl hp (some c) rfl
        have hflat' : IsFlatFlowgraph H' := by
          refine ⟨fun c ↦ ?_, fun c x hxc ↦ ?_⟩
          · obtain ⟨p0⟩ := hflat₀.1 c.1
            obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_vertices_subset p0
            obtain ⟨q, _⟩ := hbypass p hp
            exact ⟨q⟩
          · obtain ⟨p0, hp0⟩ := TauCeti.reachableAvoiding_def.mp
              (hflat₀.2 c.1 x.1 (fun h ↦ hxc (Subtype.ext h)))
            obtain ⟨p, hp, hsub⟩ := ArrowWalk.exists_isPath_vertices_subset p0
            obtain ⟨q, hq⟩ := hbypass p hp
            rw [TauCeti.reachableAvoiding_def]
            refine ⟨q, fun z hz heq ↦ ?_⟩
            subst heq
            exact hp0 (some x.1) (hsub (hq (some x) hz)) rfl
        obtain ⟨rk', hinj', hLH'⟩ := ih (Fintype.card β') hcard' rfl H' hflat'
        let u₁' : β' := ⟨u₁, hu₁v⟩
        let u₂' : β' := ⟨u₂, hu₂v⟩
        let w' : β' := ⟨w, hwv⟩
        have hrk_ne : rk' u₁' ≠ rk' u₂' := fun h ↦ hu12 (congrArg Subtype.val (hinj' h))
        let a : β' := if rk' u₁' < rk' u₂' then u₁' else u₂'
        let b : β' := if rk' u₁' < rk' u₂' then u₂' else u₁'
        have hab_lt : rk' a < rk' b := by dsimp only [a, b]; split_ifs <;> omega
        have ha_adj : H₀.Adj (some a.1) (some v) := by dsimp only [a]; split_ifs <;> assumption
        have hb_adj : H₀.Adj (some b.1) (some v) := by dsimp only [b]; split_ifs <;> assumption
        have hab_mem : ∀ x : β', (x.1 = u₁ ∨ x.1 = u₂) → x = a ∨ x = b := by
          intro x hx
          dsimp only [a, b]
          split_ifs
          · rcases hx with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          · rcases hx with h | h
            · exact Or.inr (Subtype.ext h)
            · exact Or.inl (Subtype.ext h)
        have hH'_real : ∀ (c : β') (_ : c.1 ≠ w) (x : β'),
            H'.Adj (some x) (some c) → H₀.Adj (some x.1) (some c.1) := by
          intro c hcw x h
          rcases h with h | ⟨hw_eq, _, _⟩
          · exact h
          · exact (hcw (Option.some.inj hw_eq)).elim
        have hH'_none : ∀ (c : β'), H'.Adj none (some c) → H₀.Adj none (some c.1) := by
          intro c h
          rcases h with h | ⟨_, hnone_eq, _⟩
          · exact h
          · rcases hnone_eq with h1 | h2
            · cases h1
            · cases h2
        have hAfter : ∀ (p : β'), rk' a ≤ rk' p → rk' p < rk' b →
            (H₀.Adj none (some w) ∨
              ∃ x₁ x₂ : β, H₀.Adj (some x₁) (some w) ∧ H₀.Adj (some x₂) (some w) ∧
                rkAfter v rk' p x₁ < rkAfter v rk' p w ∧
                rkAfter v rk' p w < rkAfter v rk' p x₂) →
            ∃ rk : β → ℕ, Function.Injective rk ∧
              ∀ c : β, H₀.Adj none (some c) ∨
                ∃ x₁ x₂ : β, H₀.Adj (some x₁) (some c) ∧ H₀.Adj (some x₂) (some c) ∧
                  rk x₁ < rk c ∧ rk c < rk x₂ := by
          intro p hap hpb hw_ok
          refine ⟨rkAfter v rk' p, rkAfter_injective v hinj' p, fun c ↦ ?_⟩
          by_cases hcv : c = v
          · subst hcv
            refine Or.inr ⟨a.1, b.1, ha_adj, hb_adj, ?_, ?_⟩
            · rw [rkAfter_val, rkAfter_self]; omega
            · rw [rkAfter_self, rkAfter_val]; omega
          · by_cases hcw : c = w
            · exact hcw ▸ hw_ok
            · rcases hLH' ⟨c, hcv⟩ with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
              · exact Or.inl (hH'_none ⟨c, hcv⟩ h)
              · refine Or.inr ⟨x₁.1, x₂.1, hH'_real ⟨c, hcv⟩ hcw x₁ h1,
                  hH'_real ⟨c, hcv⟩ hcw x₂ h2, ?_, ?_⟩
                · rw [rkAfter_val, rkAfter_val v rk' p ⟨c, hcv⟩]; omega
                · rw [rkAfter_val v rk' p ⟨c, hcv⟩, rkAfter_val]; omega
        have hBefore : ∀ (p : β'), rk' a < rk' p → rk' p ≤ rk' b →
            (H₀.Adj none (some w) ∨
              ∃ x₁ x₂ : β, H₀.Adj (some x₁) (some w) ∧ H₀.Adj (some x₂) (some w) ∧
                rkBefore v rk' p x₁ < rkBefore v rk' p w ∧
                rkBefore v rk' p w < rkBefore v rk' p x₂) →
            ∃ rk : β → ℕ, Function.Injective rk ∧
              ∀ c : β, H₀.Adj none (some c) ∨
                ∃ x₁ x₂ : β, H₀.Adj (some x₁) (some c) ∧ H₀.Adj (some x₂) (some c) ∧
                  rk x₁ < rk c ∧ rk c < rk x₂ := by
          intro p hap hpb hw_ok
          refine ⟨rkBefore v rk' p, rkBefore_injective v hinj' p, fun c ↦ ?_⟩
          by_cases hcv : c = v
          · subst hcv
            refine Or.inr ⟨a.1, b.1, ha_adj, hb_adj, ?_, ?_⟩
            · rw [rkBefore_val, rkBefore_self]; omega
            · rw [rkBefore_self, rkBefore_val]; omega
          · by_cases hcw : c = w
            · exact hcw ▸ hw_ok
            · rcases hLH' ⟨c, hcv⟩ with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
              · exact Or.inl (hH'_none ⟨c, hcv⟩ h)
              · refine Or.inr ⟨x₁.1, x₂.1, hH'_real ⟨c, hcv⟩ hcw x₁ h1,
                  hH'_real ⟨c, hcv⟩ hcw x₂ h2, ?_, ?_⟩
                · rw [rkBefore_val, rkBefore_val v rk' p ⟨c, hcv⟩]; omega
                · rw [rkBefore_val v rk' p ⟨c, hcv⟩, rkBefore_val]; omega
        by_cases hwa : rk' w' ≤ rk' a
        · refine hAfter a le_rfl hab_lt ?_
          rcases hLH' w' with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
          · exact Or.inl (hH'_none w' h)
          · have hx₁_real : H₀.Adj (some x₁.1) (some w) := by
              rcases h1 with h1 | ⟨_, hor, _⟩
              · exact h1
              · rcases hab_mem x₁ (by rcases hor with h | h <;> simp [Option.some.inj h]) with
                    rfl | rfl <;> omega
            rcases h2 with h2_real | _
            · refine Or.inr ⟨x₁.1, x₂.1, hx₁_real, h2_real, ?_, ?_⟩
              · rw [rkAfter_val, rkAfter_val v rk' a w']; omega
              · rw [rkAfter_val v rk' a w', rkAfter_val]; omega
            · refine Or.inr ⟨x₁.1, v, hx₁_real, hvw, ?_, ?_⟩
              · rw [rkAfter_val, rkAfter_val v rk' a w']; omega
              · rw [rkAfter_val v rk' a w', rkAfter_self]; omega
        · by_cases hbw : rk' b ≤ rk' w'
          · refine hBefore b hab_lt le_rfl ?_
            rcases hLH' w' with h | ⟨x₁, x₂, h1, h2, hlt1, hlt2⟩
            · exact Or.inl (hH'_none w' h)
            · have hx₂_real : H₀.Adj (some x₂.1) (some w) := by
                rcases h2 with h2 | ⟨_, hor, _⟩
                · exact h2
                · rcases hab_mem x₂ (by rcases hor with h | h <;> simp [Option.some.inj h]) with
                      rfl | rfl <;> omega
              rcases h1 with h1_real | _
              · refine Or.inr ⟨x₁.1, x₂.1, h1_real, hx₂_real, ?_, ?_⟩
                · rw [rkBefore_val, rkBefore_val v rk' b w']; omega
                · rw [rkBefore_val v rk' b w', rkBefore_val]; omega
              · refine Or.inr ⟨v, x₂.1, hvw, hx₂_real, ?_, ?_⟩
                · rw [rkBefore_self, rkBefore_val v rk' b w']; omega
                · rw [rkBefore_val v rk' b w', rkBefore_val]; omega
          · have haw : rk' a < rk' w' := by omega
            have hwb : rk' w' < rk' b := by omega
            by_cases hdw : H₀.Adj none (some w)
            · exact hAfter a le_rfl hab_lt (Or.inl hdw)
            · obtain ⟨pw, hpw⟩ := TauCeti.reachableAvoiding_def.mp (hflat₀.2 w v hwv.symm)
              have hex_z : ∃ z : β, z ≠ v ∧ z ≠ w ∧ H₀.Adj (some z) (some w) := by
                cases pw with
                | @cons prev _ q' ew =>
                  cases prev with
                  | none => exact (hdw ew.down).elim
                  | some z =>
                    have hzv : z ≠ v := fun h ↦ by
                      apply hpw (some v)
                      · change some v ∈ (ArrowWalk.cons q' ew).vertices
                        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, ← h]
                        exact Or.inl (List.mem_of_getLast? (ArrowWalk.vertices_getLast? q'))
                      · rfl
                    have hzw : z ≠ w := fun h ↦ hloop (some w) (h ▸ ew.down)
                    exact ⟨z, hzv, hzw, ew.down⟩
              obtain ⟨z, hzv, hzw, hzw_adj⟩ := hex_z
              let z' : β' := ⟨z, hzv⟩
              have hzw_rk : rk' z' ≠ rk' w' := fun h ↦ hzw (congrArg Subtype.val (hinj' h))
              by_cases hlt_zw : rk' z' < rk' w'
              · refine hAfter w' (le_of_lt haw) hwb (Or.inr ⟨z, v, hzw_adj, hvw, ?_, ?_⟩)
                · rw [rkAfter_val v rk' w' z', rkAfter_val v rk' w' w']; omega
                · rw [rkAfter_val v rk' w' w', rkAfter_self]; omega
              · refine hBefore w' haw (le_of_lt hwb) (Or.inr ⟨v, z, hvw, hzw_adj, ?_, ?_⟩)
                · rw [rkBefore_self, rkBefore_val v rk' w' w']; omega
                · rw [rkBefore_val v rk' w' w', rkBefore_val v rk' w' z']; omega

end Papers.arxiv_2409_19773
