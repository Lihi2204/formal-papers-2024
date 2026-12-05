module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16279.Configurations
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.PlanarSeparation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# Shared Boundary Helpers and $\mathbb{C}$-Configuration Case 2

Shared crossing-quadruple, path-peeling, and dummy-guarding helpers together with Section 4.2 Case 2
(`cycle_case2_step`) of Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali,
*On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`, `main.tex` lines 540–580), proved
under standard Lean axioms on `SimpleGraph`, `PlanarizedOnePlane`, `CycleDecomp`, and
`IterationState`.

## Main declarations

- Shared boundary, path-peeling, and guarding helpers:
  `isOpposite_unique_right`, `exists_kiteEdge_of_isOpposite`, `isOpposite_of_crossing_eq_some`,
  `crossed_both_of_ne`, `edgePair_of_fst_eq`, `edgePair_of_snd_eq`,
  `notMem_L_of_inl_mem_robber`, `notMem_L_of_inr_adj_robber`, `peel_first_of_isPath`,
  `peel_last_of_isPath`, `peel_both_ends_of_isPath`, `guard_dummy_on_liftWalk`.
- `cycle_case2_step` — Section 4.2, Case 2 (Cases 2.1, 2.2, and 2.3): when a single vertex `a` of
  $P_1$ and a single vertex `b` of $P_2$ have neighbors in $\mathcal{R}(D)$, the free team
  $\mathcal{U}_3$ transitions to guarding a path $Q$ in $\mathbb{P}$-configuration, frees
  $\mathcal{U}_1 \cup \mathcal{U}_2$, and strictly enlarges $L(\eta)$ to $L(\eta) \cup Q$.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph

universe u

/-! ### 1. Shared Boundary, Walk, and State-Transition Helpers -/

section SharedHelpers

variable {V : Type u} {G : SimpleGraph V}

private lemma exists_isConsecutive_of_mem_endpoints {q : CrossingQuad V} {x : V}
    (hx : x ∈ q.endpoints) : ∃ y : V, q.IsConsecutive x y := by
  rw [CrossingQuad.mem_endpoints_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨q.u₂, .inl ⟨.inl rfl, .inl rfl⟩⟩
  · exact ⟨q.u₂, .inl ⟨.inr rfl, .inl rfl⟩⟩
  · exact ⟨q.u₁, .inr ⟨.inl rfl, .inl rfl⟩⟩
  · exact ⟨q.u₁, .inr ⟨.inl rfl, .inr rfl⟩⟩

/-- Opposite endpoint uniqueness on the right in a `CrossingQuad`. -/
theorem isOpposite_unique_right {q : CrossingQuad V} {a b₁ b₂ : V}
    (h₁ : q.IsOpposite a b₁) (h₂ : q.IsOpposite a b₂) : b₁ = b₂ := by
  have := q.ne_u₁_v₁
  have := q.ne_u₁_u₂
  have := q.ne_u₁_v₂
  have := q.ne_v₁_u₂
  have := q.ne_v₁_v₂
  have := q.ne_u₂_v₂
  rw [CrossingQuad.isOpposite_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals grind
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals grind
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals grind
  · rcases h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals grind

/-- Construct a crossed `KiteEdge P` from an opposite endpoint pair of `P.quad d`. -/
theorem exists_kiteEdge_of_isOpposite {P : PlanarizedOnePlane G} {d : P.C} {a b : V}
    (hopp : (P.quad d).IsOpposite a b) :
    ∃ e : KiteEdge P, e.crossing? = some d ∧ e.edgePair = s(a, b) ∧
      (e = .crossedOne d ∨ e = .crossedTwo d) := by
  rw [CrossingQuad.isOpposite_iff] at hopp
  rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.crossedOne d, rfl, rfl, .inl rfl⟩
  · exact ⟨.crossedOne d, rfl, Sym2.eq_swap, .inl rfl⟩
  · exact ⟨.crossedTwo d, rfl, rfl, .inr rfl⟩
  · exact ⟨.crossedTwo d, rfl, Sym2.eq_swap, .inr rfl⟩

/-- Any kite edge with `e.crossing? = some d` has opposite endpoints in `P.quad d`. -/
theorem isOpposite_of_crossing_eq_some {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {d : P.C} (hc : e.crossing? = some d) : (P.quad d).IsOpposite e.fst e.snd := by
  cases e with
  | uncrossed => simp at hc
  | crossedOne c =>
    simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hc
    subst hc
    exact CrossingQuad.isOpposite_iff.mpr (.inl ⟨rfl, rfl⟩)
  | crossedTwo c =>
    simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hc
    subst hc
    exact CrossingQuad.isOpposite_iff.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))

/-- Distinct kite edges crossing at `d` cover both `crossedOne d` and `crossedTwo d`. -/
theorem crossed_both_of_ne {P : PlanarizedOnePlane G} {e₁ e₂ : KiteEdge P} {d : P.C}
    (hc₁ : e₁.crossing? = some d) (hc₂ : e₂.crossing? = some d) (hne : e₁ ≠ e₂)
    {E : Set (KiteEdge P)} (h₁ : e₁ ∈ E) (h₂ : e₂ ∈ E) :
    KiteEdge.crossedOne d ∈ E ∧ KiteEdge.crossedTwo d ∈ E := by
  cases e₁ with
  | uncrossed => simp at hc₁
  | crossedOne c₁ =>
    simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hc₁
    subst hc₁
    cases e₂ with
    | uncrossed => simp at hc₂
    | crossedOne c₂ =>
      simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hc₂
      subst hc₂
      exact (hne rfl).elim
    | crossedTwo c₂ =>
      simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hc₂
      subst hc₂
      exact ⟨h₁, h₂⟩
  | crossedTwo c₁ =>
    simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hc₁
    subst hc₁
    cases e₂ with
    | uncrossed => simp at hc₂
    | crossedOne c₂ =>
      simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hc₂
      subst hc₂
      exact ⟨h₂, h₁⟩
    | crossedTwo c₂ =>
      simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hc₂
      subst hc₂
      exact (hne rfl).elim

/-- Rewrite `e.edgePair` using `e.fst = a`. -/
theorem edgePair_of_fst_eq {P : PlanarizedOnePlane G} {e : KiteEdge P} {a : V}
    (h : e.fst = a) : e.edgePair = s(a, e.snd) := by
  rw [KiteEdge.edgePair_def, h]

/-- Rewrite `e.edgePair` using `e.snd = a`. -/
theorem edgePair_of_snd_eq {P : PlanarizedOnePlane G} {e : KiteEdge P} {a : V}
    (h : e.snd = a) : e.edgePair = s(a, e.fst) := by
  rw [KiteEdge.edgePair_def, h, Sym2.eq_swap]

private lemma boundary_edge_mem_union (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r_ref : V}
    (hr_not : .inl r_ref ∉ H) {A : Set V} {B : Set P.C}
    (hcov : ∀ x ∈ H, HasNeighborInRobber P H r_ref x →
      (∃ v ∈ A, x = .inl v) ∨ (∃ d ∈ B, x = .inr d))
    {r_prev r : V} (hr_prev : r_prev ∈ robberTerritoryVerts P H r_ref)
    {g : KiteEdge P} (hg : g.edgePair = s(r_prev, r)) :
    g ∈ robberTerritoryEdges P H r_ref ∪
      (⋃ v ∈ A, adjEdgesOrig P H r_ref v) ∪
      (⋃ d ∈ B, ({KiteEdge.crossedOne d, KiteEdge.crossedTwo d} : Set (KiteEdge P))) := by
  have hr_prev_not : .inl r_prev ∉ H := robberTerritoryVerts_disjoint_H P hr_not r_prev hr_prev
  by_cases hdummy : ∃ d : P.C, .inr d ∈ g.traceVerts ∩ H
  · obtain ⟨d, hd_tr, hdH⟩ := hdummy
    have hcross : g.crossing? = some d := (g.mem_traceVerts_inr_iff d).mp hd_tr
    have hadj : P.pGraph.Adj (.inr d) (.inl r_prev) := by
      rw [KiteEdge.edgePair_def] at hg
      rcases Sym2.eq_iff.mp hg with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact g.dummy_adj_fst hcross
      · exact g.dummy_adj_snd hcross
    have hnb : HasNeighborInRobber P H r_ref (.inr d) := ⟨hdH, r_prev, hr_prev, hadj⟩
    rcases hcov (.inr d) hdH hnb with ⟨_, _, h⟩ | ⟨d', hd'B, h⟩
    · cases h
    · injection h with h_eq
      subst h_eq
      refine .inr (Set.mem_biUnion hd'B ?_)
      cases g with
      | uncrossed => simp at hcross
      | crossedOne c =>
        simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcross
        subst hcross
        simp
      | crossedTwo c =>
        simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcross
        subst hcross
        simp
  · push Not at hdummy
    by_cases hdisj : Disjoint g.traceVerts H
    · have hr_mem : r ∈ robberTerritoryVerts P H r_ref :=
        mem_robberTerritoryVerts_of_adj P hr_prev ⟨g, hdisj, hg⟩
      refine .inl (.inl ?_)
      rw [mem_robberTerritoryEdges_iff]
      rw [KiteEdge.edgePair_def] at hg
      rcases Sym2.eq_iff.mp hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hdisj, hr_prev, hr_mem⟩
      · exact ⟨hdisj, hr_mem, hr_prev⟩
    · rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨y₀, hy₀_tr, hy₀_H⟩ := hdisj
      have hall : ∀ y ∈ g.traceVerts ∩ H, y = .inl r := by
        rintro (w | d) ⟨hy_tr, hyH⟩
        · have hw := (g.mem_traceVerts_inl_iff w).mp hy_tr
          rw [KiteEdge.edgePair_def] at hg
          have hw' : w = r_prev ∨ w = r := by
            rcases Sym2.eq_iff.mp hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hw
            · exact hw.symm
          rcases hw' with rfl | rfl
          · exact (hr_prev_not hyH).elim
          · rfl
        · exact (hdummy d ⟨hy_tr, hyH⟩).elim
      have hr_eq : y₀ = .inl r := hall y₀ ⟨hy₀_tr, hy₀_H⟩
      have hr_mem_inter : .inl r ∈ g.traceVerts ∩ H := hr_eq ▸ ⟨hy₀_tr, hy₀_H⟩
      have hinter : g.traceVerts ∩ H = {.inl r} :=
        Set.ext fun y ↦ ⟨hall y, fun hy ↦ hy ▸ hr_mem_inter⟩
      have hep : (g.fst = r ∧ g.snd ∈ robberTerritoryVerts P H r_ref) ∨
          (g.snd = r ∧ g.fst ∈ robberTerritoryVerts P H r_ref) := by
        rw [KiteEdge.edgePair_def] at hg
        rcases Sym2.eq_iff.mp hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, hr_prev⟩
        · exact .inl ⟨rfl, hr_prev⟩
      have hg_adj : g ∈ adjEdgesOrig P H r_ref r :=
        (mem_adjEdgesOrig_iff P H g).mpr ⟨hep, hinter⟩
      have hnb : HasNeighborInRobber P H r_ref (.inl r) := ⟨hr_mem_inter.2, g, hg_adj⟩
      rcases hcov (.inl r) hr_mem_inter.2 hnb with ⟨v, hvA, h⟩ | ⟨_, _, h⟩
      · injection h with h_eq
        subst h_eq
        exact .inl (.inr (Set.mem_biUnion hvA hg_adj))
      · cases h

/-- An original vertex inside `st.robberVerts` lies outside `st.L`. -/
theorem notMem_L_of_inl_mem_robber {P : PlanarizedOnePlane G} (st : IterationState P)
    {z : V} (hz : z ∈ st.robberVerts) : (.inl z : V ⊕ P.C) ∉ st.L := by
  have hzL : z ∈ robberTerritoryVerts P st.L st.r_ref := st.robberVerts_eq_L ▸ hz
  exact robberTerritoryVerts_disjoint_H P st.hr_not z hzL

/-- A dummy vertex outside `st.cfg.interface` that is adjacent to `st.robberVerts` lies outside
`st.L`. -/
theorem notMem_L_of_inr_adj_robber {P : PlanarizedOnePlane G} (st : IterationState P)
    {c : P.C} (hc_not : (.inr c : V ⊕ P.C) ∉ st.cfg.interface) {z : V} (hz : z ∈ st.robberVerts)
    (hadj : P.pGraph.Adj (.inr c) (.inl z)) : (.inr c : V ⊕ P.C) ∉ st.L := by
  intro hcL
  have hzL : z ∈ robberTerritoryVerts P st.L st.r_ref := st.robberVerts_eq_L ▸ hz
  exact st.hI3_no (.inr c) ⟨hcL, hc_not⟩ ⟨hcL, z, hzL, hadj⟩

private lemma isPath_append_edge {W : Type*} {H : SimpleGraph W} {s u v : W}
    {p : H.Walk s u} (hp : p.IsPath) (hadj : H.Adj u v) (hv : v ∉ p.support) :
    (p.append (.cons hadj .nil)).IsPath := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.nil_append]
    exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  | @cons s w u h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hv
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih hp.1 hadj hv.2, ?_⟩
    rw [SimpleGraph.Walk.mem_support_append_iff]
    rintro (hs | hs)
    · exact hp.2 hs
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hp.2 q.end_mem_support
      · exact hv.1 rfl

/-- Peel the first edge off a simple path between distinct endpoints `s ≠ t`. -/
theorem peel_first_of_isPath {W : Type*} {H : SimpleGraph W} {s t : W}
    (q : H.Walk s t) (hq : q.IsPath) (hst : s ≠ t) :
    ∃ (w_s : W) (_h_s : H.Adj s w_s) (tail : H.Walk w_s t),
      tail.IsPath ∧ ∀ x ∈ tail.support, x ∈ q.support ∧ x ≠ s := by
  cases q with
  | nil => exact (hst rfl).elim
  | @cons _ w_s _ h_s tail =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    exact ⟨w_s, h_s, tail, hq.1,
      fun x hx ↦ ⟨List.mem_cons_of_mem s hx, fun hxs ↦ hq.2 (hxs ▸ hx)⟩⟩

/-- Peel the last edge off a simple path between distinct endpoints `s ≠ t`. -/
theorem peel_last_of_isPath {W : Type*} {H : SimpleGraph W} {s t : W}
    (q : H.Walk s t) (hq : q.IsPath) (hst : s ≠ t) :
    ∃ (w_t : W) (_h_t : H.Adj t w_t) (init : H.Walk s w_t),
      init.IsPath ∧ ∀ x ∈ init.support, x ∈ q.support ∧ x ≠ t := by
  obtain ⟨w_t, h_t, tail_rev, htail_path, hsub⟩ :=
    peel_first_of_isPath q.reverse hq.reverse hst.symm
  refine ⟨w_t, h_t, tail_rev.reverse, htail_path.reverse, fun x hx ↦ ?_⟩
  have hx_rev : x ∈ tail_rev.support := by simpa using hx
  obtain ⟨hx_qrev, hne_t⟩ := hsub x hx_rev
  exact ⟨by simpa using hx_qrev, hne_t⟩

/-- Peel both end edges off a simple path between distinct non-adjacent endpoints `s ≠ t`. -/
theorem peel_both_ends_of_isPath {W : Type*} {H : SimpleGraph W} {s t : W}
    (q : H.Walk s t) (hq : q.IsPath) (hst : s ≠ t) (hno_edge : s(s, t) ∉ q.edges) :
    ∃ (w_s w_t : W) (_h_s : H.Adj s w_s) (_h_t : H.Adj t w_t) (mid : H.Walk w_s w_t),
      mid.IsPath ∧ ∀ x ∈ mid.support, x ∈ q.support ∧ x ≠ s ∧ x ≠ t := by
  cases q with
  | nil => exact (hst rfl).elim
  | @cons _ w_s _ h_s tail =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    have hws_ne_t : w_s ≠ t := by
      rintro rfl
      cases tail with
      | nil => exact hno_edge (by simp)
      | cons _ rest =>
        have hnd := hq.1.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 rest.end_mem_support
    obtain ⟨w_t, h_t, mid, hmid_path, hmid_sub⟩ := peel_last_of_isPath tail hq.1 hws_ne_t
    refine ⟨w_s, w_t, h_s, h_t, mid, hmid_path, fun x hx ↦ ?_⟩
    obtain ⟨hxtail, hne_t⟩ := hmid_sub x hx
    exact ⟨List.mem_cons_of_mem s hxtail, fun hxs ↦ hq.2 (hxs ▸ hxtail), hne_t⟩

private lemma lift_five_to_seven {c₇ : Fin 7 → V} {r : V}
    (h : CapturesImmediately G (fun slot : Fin 5 ↦ c₇ ⟨slot.1, by omega⟩) r) :
    CapturesImmediately G c₇ r :=
  let ⟨slot, hslot⟩ := h
  ⟨⟨slot.1, by omega⟩, hslot⟩

/-- Guarding a dummy vertex `d` traversed by a lifted shortest path `T.p` in
`T.H = graphOfEdges P E_H` whenever the robber's crossed edge `e_r` at `d` also lies in `E_H`. -/
theorem guard_dummy_on_liftWalk {P : PlanarizedOnePlane G} {E_H : Set (KiteEdge P)}
    {T : TeamSpec G} (hTH : T.H = graphOfEdges P E_H)
    {c₇ : Fin 7 → V} {r_prev r : V} (hsync : T.IsSyncedAt c₇ r_prev)
    (hr_prev_reach : T.H.Reachable T.u r_prev)
    {d : P.C} {e_p e_r : KiteEdge P}
    (hep_in : e_p ∈ E_H) (hcr_p : e_p.crossing? = some d) (hedge_p : e_p.edgePair ∈ T.p.edges)
    (her_in : e_r ∈ E_H) (hcr_r : e_r.crossing? = some d) (hp_er : e_r.edgePair = s(r_prev, r))
    (hopp_r : (P.quad d).IsOpposite r_prev r)
    (hcross_d : KiteEdge.crossedOne d ∈ E_H → KiteEdge.crossedTwo d ∈ E_H →
      (∃ x y : V, (P.quad d).IsConsecutive x y ∧ T.H.Adj x y) ∨
        (P.quad d).IsConsecutive T.u T.v) :
    CapturesImmediately G c₇ r := by
  have hadj_H : T.H.Adj r_prev r := hTH ▸ ⟨e_r, her_in, hp_er⟩
  have hedge_fst_snd : s(e_p.fst, e_p.snd) ∈ T.p.edges := by
    rwa [KiteEdge.edgePair_def] at hedge_p
  by_cases heq_e : e_r = e_p
  · subst heq_e
    have hr_mem : r ∈ T.p.support := by
      rw [KiteEdge.edgePair_def] at hp_er
      rcases Sym2.eq_iff.mp hp_er with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact T.p.snd_mem_support_of_mem_edges hedge_fst_snd
      · exact T.p.fst_mem_support_of_mem_edges hedge_fst_snd
    exact lift_five_to_seven ⟨⟨2, by decide⟩,
      lemma_five_cops_guard_path_vertex T.hle T.hp hr_prev_reach hsync.window_eq
        (.inr hadj_H) hr_mem⟩
  · obtain ⟨h1, h2⟩ := crossed_both_of_ne hcr_r hcr_p heq_e her_in hep_in
    rcases hcross_d h1 h2 with hcons_adj | hcons_uv
    · exact lift_five_to_seven (lemma_five_cops_guard_path_crossing T.hle T.hp hr_prev_reach
        hsync.window_eq hsync.no_adj_support hadj_H hedge_fst_snd
        (isOpposite_of_crossing_eq_some hcr_p) hopp_r hcons_adj)
    · exact obs_guarding_crossing_point_capture hcons_uv hopp_r
        (fun h ↦ hsync.notMem_support (h ▸ T.p.start_mem_support))
        (fun h ↦ hsync.notMem_support (h ▸ T.p.end_mem_support))
        (fun h ↦ lift_five_to_seven ⟨⟨2, by decide⟩,
          lemma_five_cops_guard_path_vertex T.hle T.hp hr_prev_reach hsync.window_eq
            (.inr hadj_H) (h ▸ T.p.start_mem_support)⟩)
        (fun h ↦ lift_five_to_seven ⟨⟨2, by decide⟩,
          lemma_five_cops_guard_path_vertex T.hle T.hp hr_prev_reach hsync.window_eq
            (.inr hadj_H) (h ▸ T.p.end_mem_support)⟩)

/-- Guarding a dummy vertex `d` when one endpoint `x₁` lies on `T.p` and a consecutive endpoint
`x₂` is occupied by a clean stationary cop at slot `s`. -/
private lemma guard_stationary_dummy {P : PlanarizedOnePlane G} {T : TeamSpec G}
    {c₇ : Fin 7 → V} {r_prev r : V} (hsync : T.IsSyncedAt c₇ r_prev)
    (hr_prev_reach : T.H.Reachable T.u r_prev) (hadj_H : T.H.Adj r_prev r)
    {d : P.C} {x₁ x₂ : V} (hcons : (P.quad d).IsConsecutive x₁ x₂)
    (hopp_r : (P.quad d).IsOpposite r_prev r)
    (hx₁_mem : x₁ ∈ T.p.support) (s : Fin 7) (hs_eq : c₇ s = x₂) (hr_prev_ne : r_prev ≠ x₂) :
    CapturesImmediately G c₇ r :=
  obs_guarding_crossing_point_capture hcons hopp_r
    (fun h ↦ hsync.notMem_support (h ▸ hx₁_mem))
    hr_prev_ne
    (fun h ↦ lift_five_to_seven ⟨⟨2, by decide⟩,
      lemma_five_cops_guard_path_vertex T.hle T.hp hr_prev_reach hsync.window_eq
        (.inr hadj_H) (h ▸ hx₁_mem)⟩)
    (fun h ↦ ⟨s, .inl (h.trans hs_eq.symm)⟩)

private lemma complete_path_transition (hconn : G.Connected) {P : PlanarizedOnePlane G}
    (st : IterationState P) (t₃ : Fin 3) (ht₃_free : t₃ ∉ st.cfg.activeTeams)
    (T₃ : TeamSpec G) (hval₃ : T₃.ValidOnStep st.robberVerts st.robberStep)
    {s_q t_q : V ⊕ P.C} (q_walk : P.pGraph.Walk s_q t_q) (hq_path : q_walk.IsPath)
    (hcov : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface st.r_ref x → x ∈ walkVerts q_walk)
    (hwitness_new : ∃ w ∈ walkVerts q_walk, w ∉ st.L)
    (hq_inl_sub : ∀ z : V, .inl z ∈ walkVerts q_walk → z ∈ T₃.p.support)
    (hprim_G : ∀ r_prev ∈ st.robberVerts, ∀ r : V, G.Adj r_prev r → .inl r ∈ walkVerts q_walk →
      r = retractVert T₃.H T₃.p r_prev ∨ G.Adj (retractVert T₃.H T₃.p r_prev) r)
    (hdummy_guard : ∀ r_prev ∈ st.robberVerts, ∀ r : V, G.Adj r_prev r →
      ∀ c₇ : Fin 7 → V, T₃.IsSyncedAt c₇ r_prev →
      (∃ d : P.C, .inr d ∈ walkVerts q_walk ∧ (P.quad d).IsOpposite r_prev r) →
      CapturesImmediately G c₇ r)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  refine st.sync_free_team hconn t₃ ht₃_free T₃ hval₃ hact₀ ?_
  intro c' r_prev' r' hr_prev' hr' hstep' hnocap' _ hsync₃
  have hnocap₃ : ¬ CapturesImmediately G (teamSub c' t₃) r' :=
    fun h ↦ hnocap' (capturesImmediately_of_teamSub h)
  have hr_prev'_notQ : (.inl r_prev' : V ⊕ P.C) ∉ walkVerts q_walk :=
    fun hmem ↦ hsync₃.notMem_support (hq_inl_sub r_prev' hmem)
  have hr'_notQ : (.inl r' : V ⊕ P.C) ∉ walkVerts q_walk := by
    intro hmem
    rcases hstep' with rfl | hst
    · exact hr_prev'_notQ hmem
    · have hadj : G.Adj r_prev' r' := st.robberStep_le hst
      exact hnocap₃ ⟨⟨2, by decide⟩,
        hsync₃.primary_eq ▸ hprim_G r_prev' hr_prev' r' hadj hmem⟩
  have hr'_notLQ : (.inl r' : V ⊕ P.C) ∉ st.L ∪ walkVerts q_walk :=
    fun h ↦ h.elim (notMem_L_of_inl_mem_robber st hr') hr'_notQ
  have hstep_LQ : r' = r_prev' ∨
      (robberAmbientGraph P (st.L ∪ walkVerts q_walk)).Adj r_prev' r' := by
    rcases hstep' with rfl | hst
    · exact .inl rfl
    · have hst_L : (robberTerritory P st.L st.r_ref).Adj r_prev' r' := by
        rwa [← st.robberStep_eq_L]
      obtain ⟨e, he_R, hp_e⟩ := (graphOfEdges_adj_iff P _).mp hst_L
      obtain ⟨he_disjL, _, _⟩ := (mem_robberTerritoryEdges_iff P st.L e).mp he_R
      refine .inr ((graphOfEdges_adj_iff P _).mpr ⟨e, ?_, hp_e⟩)
      rw [mem_nonCopEdges_iff, Set.disjoint_left]
      rintro x hxe (hxL | hxQ)
      · exact Set.disjoint_left.mp he_disjL hxe hxL
      · cases x with
        | inl z =>
          have hz := (e.mem_traceVerts_inl_iff z).mp hxe
          rw [KiteEdge.edgePair_def] at hp_e
          rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hz with rfl | rfl
            · exact hr_prev'_notQ (h1 ▸ hxQ)
            · exact hr'_notQ (h2 ▸ hxQ)
          · rcases hz with rfl | rfl
            · exact hr'_notQ (h1 ▸ hxQ)
            · exact hr_prev'_notQ (h2 ▸ hxQ)
        | inr d =>
          have hcr := (e.mem_traceVerts_inr_iff d).mp hxe
          have hopp0 := isOpposite_of_crossing_eq_some hcr
          rw [KiteEdge.edgePair_def] at hp_e
          have hopp : (P.quad d).IsOpposite r_prev' r' := by
            rcases Sym2.eq_iff.mp hp_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1 ▸ h2 ▸ hopp0
            · exact (h1 ▸ h2 ▸ hopp0).symm
          exact hnocap₃ (hdummy_guard r_prev' hr_prev' r' (st.robberStep_le hst)
            (teamSub c' t₃) hsync₃ ⟨d, hxQ, hopp⟩)
  have hr_prev'_L : r_prev' ∈ robberTerritoryVerts P st.L st.r_ref :=
    st.robberVerts_eq_L ▸ hr_prev'
  have hI3_no_prev : ∀ x ∈ st.L \ st.cfg.interface, ¬ HasNeighborInRobber P st.L r_prev' x := by
    intro x hx
    have hV := robberTerritoryVerts_eq_of_mem P hr_prev'_L
    cases x with
    | inl v =>
      have hE : adjEdgesOrig P st.L r_prev' v = adjEdgesOrig P st.L st.r_ref v := by
        simp only [adjEdgesOrig_def, hV]
      simpa only [hasNeighborInRobber_inl_iff, hE] using st.hI3_no (.inl v) hx
    | inr d =>
      have hD : adjVertsDummy P st.L r_prev' d = adjVertsDummy P st.L st.r_ref d := by
        simp only [adjVertsDummy_def, hV]
      simpa only [hasNeighborInRobber_inr_iff, hD] using st.hI3_no (.inr d) hx
  have hcov_prev : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface r_prev' x → x ∈ walkVerts q_walk := by
    intro x hx hnb
    have hV := robberTerritoryVerts_eq_of_mem P hr_prev'
    refine hcov x hx ?_
    cases x with
    | inl v =>
      have hE : adjEdgesOrig P st.cfg.interface r_prev' v =
          adjEdgesOrig P st.cfg.interface st.r_ref v := by simp only [adjEdgesOrig_def, hV]
      simpa only [hasNeighborInRobber_inl_iff, hE] using hnb
    | inr d =>
      have hD : adjVertsDummy P st.cfg.interface r_prev' d =
          adjVertsDummy P st.cfg.interface st.r_ref d := by simp only [adjVertsDummy_def, hV]
      simpa only [hasNeighborInRobber_inr_iff, hD] using hnb
  have hr'_mem_LQ : r' ∈ robberTerritoryVerts P (st.L ∪ walkVerts q_walk) r_prev' := by
    rcases hstep_LQ with rfl | hamb
    · exact mem_robberTerritoryVerts_self P _ _
    · exact hamb.reachable
  obtain ⟨hI3_eq_new, hI3_no_new⟩ := interface_update P st.hJ_sub hI3_no_prev hcov_prev
    hr'_mem_LQ hr'_notLQ
  have hR_sub : robberTerritoryVerts P (walkVerts q_walk) r' ⊆ st.robberVerts := by
    rw [← hI3_eq_new, robberTerritoryVerts_eq_of_mem P hr'_mem_LQ]
    exact (robberTerritoryVerts_anti P Set.subset_union_left r_prev').trans
      (by rw [robberTerritoryVerts_eq_of_mem P hr_prev'_L, st.robberVerts_eq_L])
  have hStep_sub : ∀ a ∈ robberTerritoryVerts P (walkVerts q_walk) r',
      ∀ b ∈ robberTerritoryVerts P (walkVerts q_walk) r',
      (robberTerritory P (walkVerts q_walk) r').Adj a b → st.robberStep a b := by
    intro a _ b _ hadj_Q
    have hEqG := robberTerritory_eq_of_no_extra_neighbor P Set.subset_union_right
      hr'_notLQ hI3_no_new
    have hadj_LQ : (robberTerritory P (st.L ∪ walkVerts q_walk) r').Adj a b := by
      rwa [hEqG]
    rw [robberTerritory_eq_of_mem P hr'_mem_LQ] at hadj_LQ
    have hadj_L : (robberTerritory P st.L r_prev').Adj a b :=
      robberTerritory_anti P Set.subset_union_left r_prev' hadj_LQ
    rw [robberTerritory_eq_of_mem P hr_prev'_L, ← st.robberGraph_eq_L] at hadj_L
    exact hadj_L
  have hcfg_new : IsPathConfig P T₃ q_walk r' :=
    { hr_not := hr'_notQ
      valid := hval₃.anti hR_sub hStep_sub
      primary_guards_G := fun r_p hr_p r hadj hmem ↦ hprim_G r_p (hR_sub hr_p) r hadj hmem
      team_guards_dummy := fun r_p hr_p r hadj c₇ hs hd ↦
        hdummy_guard r_p (hR_sub hr_p) r hadj c₇ hs hd }
  let st' : IterationState P :=
    { L := st.L ∪ walkVerts q_walk
      r_ref := r'
      cfg := .path t₃ T₃ q_walk hq_path hcfg_new
      hJ_sub := Set.subset_union_right
      hr_not := hr'_notLQ
      hI3_eq := hI3_eq_new
      hI3_no := hI3_no_new }
  have hssub : st.L ⊂ st'.L := by
    obtain ⟨w, hwQ, hw_notL⟩ := hwitness_new
    exact ⟨Set.subset_union_left, fun hsub ↦ hw_notL (hsub (.inr hwQ))⟩
  have hr_prev'_new : r_prev' ∈ st'.robberVerts := by
    rw [st'.robberVerts_def, GuardConfig.interface_path, ← hI3_eq_new]
    exact hr'_mem_LQ.symm
  have hstep_new : r' = r_prev' ∨ st'.robberStep r_prev' r' := by
    rcases hstep_LQ with rfl | hamb
    · exact .inl rfl
    · refine .inr ?_
      rw [st'.robberStep_def, GuardConfig.interface_path,
        ← robberTerritory_eq_of_no_extra_neighbor P Set.subset_union_right hr'_notLQ hI3_no_new]
      exact (robberTerritory_adj_iff P _).mpr
        ⟨hr'_mem_LQ.symm, mem_robberTerritoryVerts_self P _ r', hamb⟩
  exact hcont st' c' r' hssub ⟨r_prev', hr_prev'_new, hstep_new, hsync₃⟩

end SharedHelpers

/-! ### 2. Section 4.2 Case 2: Single Neighbor on Each Path of `D` -/

section CycleCase2

variable {V : Type u} {G : SimpleGraph V}

private lemma thirdTeam_notMem_activeTeams {P : PlanarizedOnePlane G} (st : IterationState P)
    {t₁ t₂ : Fin 3} {hne : t₁ ≠ t₂} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {hcfg : IsCycleConfig P T₁ T₂ D st.r_ref}
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg) :
    thirdTeam t₁ t₂ ∉ st.cfg.activeTeams := by
  simp only [hst_cfg, GuardConfig.activeTeams_cycle, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or]
  exact ⟨thirdTeam_ne_left t₁ t₂, thirdTeam_ne_right t₁ t₂⟩

private lemma reachable_of_adjEdgesOrig {P : PlanarizedOnePlane G} {D : CycleDecomp P}
    {r_ref a₀ : V} {E_H : Set (KiteEdge P)}
    (hR_le_H : robberTerritory P D.verts r_ref ≤ graphOfEdges P E_H)
    (ha_nb : HasNeighborInRobber P D.verts r_ref (.inl a₀))
    (hsub : adjEdgesOrig P D.verts r_ref a₀ ⊆ E_H) :
    ∀ r ∈ robberTerritoryVerts P D.verts r_ref, (graphOfEdges P E_H).Reachable a₀ r := by
  intro r hr
  obtain ⟨e_a, he_a⟩ := ha_nb.2
  have he_in : e_a ∈ E_H := hsub he_a
  rcases ((mem_adjEdgesOrig_iff P D.verts e_a).mp he_a).1 with ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
  · exact (show (graphOfEdges P E_H).Adj a₀ e_a.snd from
      ⟨e_a, he_in, edgePair_of_fst_eq hfst⟩).reachable.trans
      ((robberTerritory_reachable_of_mem P D.verts hsnd hr).mono hR_le_H)
  · exact (show (graphOfEdges P E_H).Adj a₀ e_a.fst from
      ⟨e_a, he_in, edgePair_of_snd_eq hsnd⟩).reachable.trans
      ((robberTerritory_reachable_of_mem P D.verts hfst hr).mono hR_le_H)

private lemma notMem_crossedPair_of_ne {P : PlanarizedOnePlane G} {d c : P.C} (hne : d ≠ c)
    {e : KiteEdge P} (hcr : e.crossing? = some d) :
    e ∉ ({KiteEdge.crossedOne c, KiteEdge.crossedTwo c} : Set (KiteEdge P)) := by
  rintro (rfl | rfl)
  · simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcr
    exact hne hcr.symm
  · simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcr
    exact hne hcr.symm

private lemma complete_case2_transition (hconn : G.Connected) {P : PlanarizedOnePlane G}
    (st : IterationState P) (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {E_H : Set (KiteEdge P)} (hR_le_H : robberTerritory P D.verts st.r_ref ≤ graphOfEdges P E_H)
    {u₀ v₀ : V} {p' : (graphOfEdges P E_H).Walk u₀ v₀}
    (hp' : IsShortestPath (graphOfEdges P E_H) p')
    (aux5 aux6 : CopTarget G) (haux5 : aux5.ValidOnStep st.robberVerts st.robberStep)
    (haux6 : aux6.ValidOnStep st.robberVerts st.robberStep)
    (hu_reach : ∀ r ∈ robberTerritoryVerts P D.verts st.r_ref,
      (graphOfEdges P E_H).Reachable u₀ r)
    (hbound : ∀ {r_prev r : V}, r_prev ∈ robberTerritoryVerts P D.verts st.r_ref →
      ∀ g : KiteEdge P, g.edgePair = s(r_prev, r) → g ∈ E_H)
    {s_q t_q : V ⊕ P.C} (q_walk : P.pGraph.Walk s_q t_q) (hq_path : q_walk.IsPath)
    {a b : V ⊕ P.C}
    (huniq : ∀ x ∈ D.verts, HasNeighborInRobber P D.verts st.r_ref x → x = a ∨ x = b)
    (ha_q : a ∈ walkVerts q_walk) (hb_q : b ∈ walkVerts q_walk)
    (hwitness_new : ∃ w ∈ walkVerts q_walk, w ∉ st.L)
    (hq_inl_sub : ∀ z : V, .inl z ∈ walkVerts q_walk → z ∈ p'.support)
    (hdummy_guard : ∀ r_prev ∈ robberTerritoryVerts P D.verts st.r_ref, ∀ r : V, G.Adj r_prev r →
      ∀ c₇ : Fin 7 → V,
      ({ H := graphOfEdges P E_H, hle := graphOfEdges_le P E_H, u := u₀, v := v₀,
         p := p', hp := hp', aux5 := aux5, aux6 := aux6 } : TeamSpec G).IsSyncedAt c₇ r_prev →
      ∀ d : P.C, .inr d ∈ walkVerts q_walk → (P.quad d).IsOpposite r_prev r →
      ∀ e_r : KiteEdge P, e_r.crossing? = some d → e_r.edgePair = s(r_prev, r) →
      e_r ∈ E_H → (graphOfEdges P E_H).Adj r_prev r → CapturesImmediately G c₇ r)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  let t₃ : Fin 3 := thirdTeam t₁ t₂
  have ht₃_free : t₃ ∉ st.cfg.activeTeams := thirdTeam_notMem_activeTeams st hst_cfg
  let T₃ : TeamSpec G :=
    { H := graphOfEdges P E_H, hle := graphOfEdges_le P E_H, u := u₀, v := v₀,
      p := p', hp := hp', aux5 := aux5, aux6 := aux6 }
  have hval₃ : T₃.ValidOnStep st.robberVerts st.robberStep := by
    rw [TeamSpec.validOnStep_iff]
    refine ⟨⟨fun r hr ↦ hu_reach r (hJ_eq ▸ hr), fun r₁ _ r₂ _ hst ↦ ?_⟩, haux5, haux6⟩
    rw [st.robberStep_def, hJ_eq] at hst
    exact hR_le_H hst
  refine complete_path_transition hconn st t₃ ht₃_free T₃ hval₃ q_walk hq_path
    (fun x hx hnb ↦ ?_) hwitness_new hq_inl_sub
    (fun r_prev hr_prev r hadj hr_mem ↦ ?_)
    (fun r_prev hr_prev r hadj c₇ hsync₃ ⟨d, hd_mem, hopp_r⟩ ↦ ?_)
    hact₀ hcont
  · rw [hJ_eq] at hx hnb
    rcases huniq x hx hnb with rfl | rfl
    · exact ha_q
    · exact hb_q
  · have hr_prev_D : r_prev ∈ robberTerritoryVerts P D.verts st.r_ref := hJ_eq ▸ hr_prev
    obtain ⟨g, -, hg⟩ :=
      (graphOfEdges_adj_iff P Set.univ).mp ((graphOfEdges_univ P).symm ▸ hadj)
    have hadj_H : (graphOfEdges P E_H).Adj r_prev r := ⟨g, hbound hr_prev_D g hg, hg⟩
    exact (primary_captures_of_mem_support hp' (hu_reach r_prev hr_prev_D)
      (.inr hadj_H) (hq_inl_sub r hr_mem)).imp id fun h ↦ T₃.hle h
  · have hr_prev_D : r_prev ∈ robberTerritoryVerts P D.verts st.r_ref := hJ_eq ▸ hr_prev
    obtain ⟨e_r, hcr_r, hp_er, _⟩ := exists_kiteEdge_of_isOpposite hopp_r
    have her_in : e_r ∈ E_H := hbound hr_prev_D e_r hp_er
    have hadj_H : (graphOfEdges P E_H).Adj r_prev r := ⟨e_r, her_in, hp_er⟩
    exact hdummy_guard r_prev hr_prev_D r hadj c₇ hsync₃ d hd_mem hopp_r e_r hcr_r hp_er
      her_in hadj_H

/-- Case 2.1 (`a = .inl a₀`, `b = .inl b₀`): five cops of the free team guard a shortest
`(a₀, b₀)`-path in $\mathcal{R}(D) \cup S_D(a_0) \cup S_D(b_0)$. -/
private lemma cycle_case2_1_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {a₀ b₀ : V} (ha_p₁ : .inl a₀ ∈ walkVerts D.p₁) (hb_p₂ : .inl b₀ ∈ walkVerts D.p₂)
    (ha_nb : HasNeighborInRobber P D.verts st.r_ref (.inl a₀))
    (hb_nb : HasNeighborInRobber P D.verts st.r_ref (.inl b₀))
    (huniq : ∀ x ∈ D.verts,
      HasNeighborInRobber P D.verts st.r_ref x → x = .inl a₀ ∨ x = .inl b₀)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  have hab_ne : a₀ ≠ b₀ := fun h ↦ D.disjoint ha_p₁ (h ▸ hb_p₂)
  have haD : (.inl a₀ : V ⊕ P.C) ∈ D.verts := .inl ha_p₁
  have hbD : (.inl b₀ : V ⊕ P.C) ∈ D.verts := .inr hb_p₂
  let E_H : Set (KiteEdge P) :=
    robberTerritoryEdges P D.verts st.r_ref ∪
      adjEdgesOrig P D.verts st.r_ref a₀ ∪ adjEdgesOrig P D.verts st.r_ref b₀
  let H : SimpleGraph V := graphOfEdges P E_H
  have hR_le_H : robberTerritory P D.verts st.r_ref ≤ H :=
    graphOfEdges_mono P (Set.subset_union_left.trans Set.subset_union_left)
  have ha_reach_R : ∀ r ∈ robberTerritoryVerts P D.verts st.r_ref, H.Reachable a₀ r :=
    reachable_of_adjEdgesOrig hR_le_H ha_nb fun _ he ↦ .inl (.inr he)
  have hab_reach : H.Reachable a₀ b₀ := by
    obtain ⟨e_b, he_b⟩ := hb_nb.2
    have he_in : e_b ∈ E_H := .inr he_b
    rcases ((mem_adjEdgesOrig_iff P D.verts e_b).mp he_b).1 with ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
    · exact (ha_reach_R e_b.snd hsnd).trans
        (show H.Adj b₀ e_b.snd from ⟨e_b, he_in, edgePair_of_fst_eq hfst⟩).symm.reachable
    · exact (ha_reach_R e_b.fst hfst).trans
        (show H.Adj b₀ e_b.fst from ⟨e_b, he_in, edgePair_of_snd_eq hsnd⟩).symm.reachable
  obtain ⟨p', hp'⟩ := exists_isShortestPath hab_reach
  let q_walk := shortcutLiftWalk P p'
  have hq_path : q_walk.IsPath := shortcutLiftWalk_isPath P p'
  have hbound : ∀ {r_prev r : V}, r_prev ∈ robberTerritoryVerts P D.verts st.r_ref →
      ∀ g : KiteEdge P, g.edgePair = s(r_prev, r) → g ∈ E_H := by
    intro r_prev r hr_prev g hg
    have hmem := boundary_edge_mem_union P hcfg.hr_not (A := {a₀, b₀}) (B := ∅)
      (fun x hx hnb ↦ by
        rcases huniq x hx hnb with rfl | rfl
        · exact .inl ⟨a₀, .inl rfl, rfl⟩
        · exact .inl ⟨b₀, .inr rfl, rfl⟩)
      hr_prev hg
    rcases hmem with (hR | hA) | hB
    · exact .inl (.inl hR)
    · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with ⟨v, rfl | rfl, hv⟩
      · exact .inl (.inr hv)
      · exact .inr hv
    · simp at hB
  have hE_R : ∀ e ∈ E_H,
      e.fst ∈ robberTerritoryVerts P D.verts st.r_ref ∨
        e.snd ∈ robberTerritoryVerts P D.verts st.r_ref := by
    rintro e ((he | he) | he)
    · exact .inl ((mem_robberTerritoryEdges_iff P D.verts e).mp he).2.1
    · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp he).1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact .inr h2
      · exact .inl h2
    · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp he).1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact .inr h2
      · exact .inl h2
  have hwitness_new : ∃ w ∈ walkVerts q_walk, w ∉ st.L := by
    have hno_ab : s((.inl a₀ : V ⊕ P.C), .inl b₀) ∉ q_walk.edges :=
      not_mem_shortcutLiftWalk_edges_inl_pair P hE_R
        (fun h ↦ robberTerritoryVerts_disjoint_H P hcfg.hr_not a₀ h haD)
        (fun h ↦ robberTerritoryVerts_disjoint_H P hcfg.hr_not b₀ h hbD) p'
    obtain ⟨w_s, _, _, _, mid, _, hmid_sub⟩ :=
      peel_both_ends_of_isPath q_walk hq_path (fun h ↦ hab_ne (Sum.inl.inj h)) hno_ab
    obtain ⟨hq_mem, hne_a, hne_b⟩ := hmid_sub w_s mid.start_mem_support
    refine ⟨w_s, hq_mem, ?_⟩
    have hw_not_D : w_s ∉ D.verts := fun hwD ↦
      (shortcutLiftWalk_add_two_vertices_inter_subset P hcfg.hr_not (.inr (.inl rfl)) p'
        w_s hq_mem hwD).elim hne_a hne_b
    cases w_s with
    | inl z =>
      rcases mem_liftWalk_support_imp_exists_edge P p'
        (shortcutLiftWalk_support_subset P p' (.inl z) hq_mem) with h | ⟨e, heE, htr, -, -, -⟩
      · exact (hne_a h).elim
      · have hzR : z ∈ robberTerritoryVerts P D.verts st.r_ref := by
          rcases (e.mem_traceVerts_inl_iff z).mp htr with rfl | rfl
          · rcases heE with (heR | heA) | heB
            · exact ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).2.1
            · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heA).1 with ⟨h1, _⟩ | ⟨_, h1⟩
              · exact (hne_a (congrArg Sum.inl h1)).elim
              · exact h1
            · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heB).1 with ⟨h1, _⟩ | ⟨_, h1⟩
              · exact (hne_b (congrArg Sum.inl h1)).elim
              · exact h1
          · rcases heE with (heR | heA) | heB
            · exact ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).2.2
            · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heA).1 with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact h2
              · exact (hne_a (congrArg Sum.inl h2)).elim
            · rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heB).1 with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact h2
              · exact (hne_b (congrArg Sum.inl h2)).elim
        exact notMem_L_of_inl_mem_robber st (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hzR)
    | inr c =>
      obtain ⟨e, heE, hcr, -, -, -⟩ :=
        exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hq_mem
      rcases hE_R e heE with hfstR | hsndR
      · exact notMem_L_of_inr_adj_robber st (hJ_eq.symm ▸ hw_not_D)
          (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hfstR) (e.dummy_adj_fst hcr)
      · exact notMem_L_of_inr_adj_robber st (hJ_eq.symm ▸ hw_not_D)
          (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hsndR) (e.dummy_adj_snd hcr)
  refine complete_case2_transition hconn st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg hR_le_H hp'
    .free .free trivial trivial ha_reach_R hbound q_walk hq_path huniq
    q_walk.start_mem_support q_walk.end_mem_support hwitness_new
    (fun _ hz ↦ mem_support_of_inl_mem_shortcutLiftWalk_support P p' hz)
    (fun r_prev hr_prev_D r _ c₇ hsync₃ d hd_mem hopp_r e_r hcr_r hp_er her_in _ ↦ ?_)
    hact₀ hcont
  obtain ⟨e_p, hep_in, hcr_p, _, _, hedge_p⟩ :=
    exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hd_mem
  exact guard_dummy_on_liftWalk rfl hsync₃ (ha_reach_R r_prev hr_prev_D)
    hep_in hcr_p hedge_p her_in hcr_r hp_er hopp_r
    fun h1 h2 ↦ by
      by_cases hno : ∃ x y : V, (P.quad d).IsConsecutive x y ∧ H.Adj x y
      · exact .inl hno
      · exact .inr (add_two_vertices_xCrossing_endpoints P hK D.verts hcfg.hr_not haD hbD
          d h1 h2 hno)

/-- Case 2.2 (`a = .inl a₀`, `b = .inr d_b`): five cops of the free team guard a shortest
`(a₀, b₁)`-path in $\mathcal{R}(D) \cup S_D(a_0) \cup \{f_1, f_2\}$ while one stationary cop
stands at a consecutive endpoint `b₂` of `P.quad d_b`. -/
private lemma cycle_case2_2_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {a₀ : V} {d_b : P.C} (ha_p₁ : .inl a₀ ∈ walkVerts D.p₁)
    (ha_nb : HasNeighborInRobber P D.verts st.r_ref (.inl a₀))
    (hb_nb : HasNeighborInRobber P D.verts st.r_ref (.inr d_b))
    (huniq : ∀ x ∈ D.verts,
      HasNeighborInRobber P D.verts st.r_ref x → x = .inl a₀ ∨ x = .inr d_b)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  classical
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  have haD : (.inl a₀ : V ⊕ P.C) ∈ D.verts := .inl ha_p₁
  obtain ⟨b₁, hb₁_mem⟩ := hb_nb.2
  obtain ⟨hb₁_R, hb₁_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp hb₁_mem
  obtain ⟨b₂, hb_cons⟩ := exists_isConsecutive_of_mem_endpoints
    ((P.dummy_adj_iff d_b b₁).mp hb₁_adj)
  let E_base : Set (KiteEdge P) :=
    robberTerritoryEdges P D.verts st.r_ref ∪ adjEdgesOrig P D.verts st.r_ref a₀
  let E_H : Set (KiteEdge P) := E_base ∪ {.crossedOne d_b, .crossedTwo d_b}
  let H : SimpleGraph V := graphOfEdges P E_H
  have hbase_le_H : graphOfEdges P E_base ≤ H := graphOfEdges_mono P Set.subset_union_left
  have hR_le_H : robberTerritory P D.verts st.r_ref ≤ H :=
    (graphOfEdges_mono P Set.subset_union_left).trans hbase_le_H
  have ha_reach_R : ∀ r ∈ robberTerritoryVerts P D.verts st.r_ref, H.Reachable a₀ r :=
    reachable_of_adjEdgesOrig hR_le_H ha_nb fun _ he ↦ .inl (.inr he)
  obtain ⟨p', hp'⟩ := exists_isShortestPath (ha_reach_R b₁ hb₁_R)
  have hbound : ∀ {r_prev r : V}, r_prev ∈ robberTerritoryVerts P D.verts st.r_ref →
      ∀ g : KiteEdge P, g.edgePair = s(r_prev, r) → g ∈ E_H := by
    intro r_prev r hr_prev g hg
    have hmem := boundary_edge_mem_union P hcfg.hr_not (A := {a₀}) (B := {d_b})
      (fun x hx hnb ↦ by
        rcases huniq x hx hnb with rfl | rfl
        · exact .inl ⟨a₀, rfl, rfl⟩
        · exact .inr ⟨d_b, rfl, rfl⟩)
      hr_prev hg
    rcases hmem with (hR | hA) | hB
    · exact .inl (.inl hR)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hA
      obtain ⟨_, rfl, hv⟩ := hA
      exact .inl (.inr hv)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hB
      obtain ⟨_, rfl, hd⟩ := hB
      exact .inr hd
  let q₀ := shortcutLiftWalk P p'
  have hq₀_path : q₀.IsPath := shortcutLiftWalk_isPath P p'
  let t_q : V ⊕ P.C := if (.inr d_b : V ⊕ P.C) ∈ q₀.support then .inl b₁ else .inr d_b
  let q_walk : P.pGraph.Walk (.inl a₀) t_q :=
    if hdb : (.inr d_b : V ⊕ P.C) ∈ q₀.support then
      q₀.copy rfl (ite_eq_left_of_eq_true _ _ (eq_true hdb)).symm
    else
      (q₀.append (.cons hb₁_adj.symm .nil)).copy rfl
        (ite_eq_right_of_eq_false _ _ (eq_false hdb)).symm
  have hq_path : q_walk.IsPath := by
    dsimp only [q_walk]
    split_ifs with hdb
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hq₀_path
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr
        (isPath_append_edge hq₀_path hb₁_adj.symm hdb)
  have hq_mem_iff : ∀ x : V ⊕ P.C,
      x ∈ walkVerts q_walk ↔ x ∈ q₀.support ∨ x = .inr d_b := by
    intro x
    rw [mem_walkVerts_iff]
    dsimp only [q_walk]
    split_ifs with hdb
    · rw [SimpleGraph.Walk.support_copy]
      exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun hx ↦ hx ▸ hdb⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_append_iff]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨fun h ↦ h.elim .inl fun h' ↦ h'.elim (fun hb ↦ .inl (hb ▸ q₀.end_mem_support)) .inr,
        fun h ↦ h.elim .inl fun hd ↦ .inr (.inr hd)⟩
  have hwitness_new : ∃ w ∈ walkVerts q_walk, w ∉ st.L :=
    ⟨.inl b₁, (hq_mem_iff _).mpr (.inl q₀.end_mem_support),
      notMem_L_of_inl_mem_robber st (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ hb₁_R)⟩
  refine complete_case2_transition hconn st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg hR_le_H hp'
    (.stationary b₂) .free trivial trivial ha_reach_R hbound q_walk hq_path huniq
    ((hq_mem_iff _).mpr (.inl q₀.start_mem_support)) ((hq_mem_iff _).mpr (.inr rfl))
    hwitness_new (fun z hz ↦ by
      rcases (hq_mem_iff (.inl z)).mp hz with hq0 | h
      · exact mem_support_of_inl_mem_shortcutLiftWalk_support P p' hq0
      · cases h)
    (fun r_prev hr_prev_D r _ c₇ hsync₃ d hd_mem hopp_r e_r hcr_r hp_er her_in hadj_H ↦ ?_)
    hact₀ hcont
  by_cases hddb : d = d_b
  · subst hddb
    exact guard_stationary_dummy hsync₃ (ha_reach_R r_prev hr_prev_D) hadj_H
      hb_cons hopp_r p'.end_mem_support 5 hsync₃.aux5_synced hsync₃.aux5_clean.1
  · have hd_q0 : (.inr d : V ⊕ P.C) ∈ q₀.support :=
      ((hq_mem_iff (.inr d)).mp hd_mem).resolve_right fun h ↦ hddb (Sum.inr.inj h)
    obtain ⟨e_p, hep_in, hcr_p, _, _, hedge_p⟩ :=
      exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hd_q0
    exact guard_dummy_on_liftWalk rfl hsync₃ (ha_reach_R r_prev hr_prev_D)
      hep_in hcr_p hedge_p her_in hcr_r hp_er hopp_r
      fun h1 h2 ↦ by
        have h1b : KiteEdge.crossedOne d ∈ E_base :=
          h1.resolve_right (notMem_crossedPair_of_ne hddb (KiteEdge.crossing?_crossedOne d))
        have h2b : KiteEdge.crossedTwo d ∈ E_base :=
          h2.resolve_right (notMem_crossedPair_of_ne hddb (KiteEdge.crossing?_crossedTwo d))
        obtain ⟨x, y, hcons, hxy⟩ :=
          (hasNoXCrossingIn_iff P E_base).mp
            (add_vertex_hasNoXCrossing P hK D.verts hcfg.hr_not haD) d h1b h2b
        exact .inl ⟨x, y, hcons, hbase_le_H hxy⟩

/-- Case 2.3 (`a = .inr d_a`, `b = .inr d_b`): five cops of the free team guard a shortest
`(a₁, b₁)`-path in $\mathcal{R}(D) \cup \{e_1, e_2, f_1, f_2\}$ while two stationary cops stand
at consecutive endpoints `a₂` and `b₂`. -/
private lemma cycle_case2_3_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {d_a d_b : P.C} (ha_p₁ : .inr d_a ∈ walkVerts D.p₁) (hb_p₂ : .inr d_b ∈ walkVerts D.p₂)
    (ha_nb : HasNeighborInRobber P D.verts st.r_ref (.inr d_a))
    (hb_nb : HasNeighborInRobber P D.verts st.r_ref (.inr d_b))
    (huniq : ∀ x ∈ D.verts,
      HasNeighborInRobber P D.verts st.r_ref x → x = .inr d_a ∨ x = .inr d_b)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  classical
  have hJ_eq : st.cfg.interface = D.verts := by simp [hst_cfg]
  have hd_ne : d_a ≠ d_b := fun h ↦ D.disjoint ha_p₁ (h ▸ hb_p₂)
  obtain ⟨a₁, ha₁_mem⟩ := ha_nb.2
  obtain ⟨ha₁_R, ha₁_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp ha₁_mem
  obtain ⟨a₂, ha_cons⟩ := exists_isConsecutive_of_mem_endpoints
    ((P.dummy_adj_iff d_a a₁).mp ha₁_adj)
  obtain ⟨b₁, hb₁_mem⟩ := hb_nb.2
  obtain ⟨hb₁_R, hb₁_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp hb₁_mem
  obtain ⟨b₂, hb_cons⟩ := exists_isConsecutive_of_mem_endpoints
    ((P.dummy_adj_iff d_b b₁).mp hb₁_adj)
  let E_base : Set (KiteEdge P) := robberTerritoryEdges P D.verts st.r_ref
  let E_H : Set (KiteEdge P) :=
    E_base ∪ {.crossedOne d_a, .crossedTwo d_a} ∪ {.crossedOne d_b, .crossedTwo d_b}
  let H : SimpleGraph V := graphOfEdges P E_H
  have hR_le_H : robberTerritory P D.verts st.r_ref ≤ H :=
    graphOfEdges_mono P (Set.subset_union_left.trans Set.subset_union_left)
  have ha_reach_R : ∀ r ∈ robberTerritoryVerts P D.verts st.r_ref, H.Reachable a₁ r :=
    fun r hr ↦ (robberTerritory_reachable_of_mem P D.verts ha₁_R hr).mono hR_le_H
  obtain ⟨p', hp'⟩ := exists_isShortestPath (ha_reach_R b₁ hb₁_R)
  have hbound : ∀ {r_prev r : V}, r_prev ∈ robberTerritoryVerts P D.verts st.r_ref →
      ∀ g : KiteEdge P, g.edgePair = s(r_prev, r) → g ∈ E_H := by
    intro r_prev r hr_prev g hg
    have hmem := boundary_edge_mem_union P hcfg.hr_not (A := ∅) (B := {d_a, d_b})
      (fun x hx hnb ↦ by
        rcases huniq x hx hnb with rfl | rfl
        · exact .inr ⟨d_a, .inl rfl, rfl⟩
        · exact .inr ⟨d_b, .inr rfl, rfl⟩)
      hr_prev hg
    rcases hmem with (hR | hA) | hB
    · exact .inl (.inl hR)
    · simp at hA
    · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with ⟨_, rfl | rfl, hd⟩
      · exact .inl (.inr hd)
      · exact .inr hd
  let q₀ := shortcutLiftWalk P p'
  have hq₀_path : q₀.IsPath := shortcutLiftWalk_isPath P p'
  let s_q : V ⊕ P.C := if (.inr d_a : V ⊕ P.C) ∈ q₀.support then .inl a₁ else .inr d_a
  let q₁ : P.pGraph.Walk s_q (.inl b₁) :=
    if hda : (.inr d_a : V ⊕ P.C) ∈ q₀.support then
      q₀.copy (ite_eq_left_of_eq_true _ _ (eq_true hda)).symm rfl
    else
      (SimpleGraph.Walk.cons ha₁_adj q₀).copy
        (ite_eq_right_of_eq_false _ _ (eq_false hda)).symm rfl
  have hq₁_path : q₁.IsPath := by
    dsimp only [q₁]
    split_ifs with hda
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hq₀_path
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr
        (SimpleGraph.Walk.IsPath.cons hq₀_path hda)
  have hq₁_mem_iff : ∀ x : V ⊕ P.C,
      x ∈ q₁.support ↔ x ∈ q₀.support ∨ x = .inr d_a := by
    intro x
    dsimp only [q₁]
    split_ifs with hda
    · rw [SimpleGraph.Walk.support_copy]
      exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun hx ↦ hx ▸ hda⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim .inr .inl, fun h ↦ h.elim .inr .inl⟩
  let t_q : V ⊕ P.C := if (.inr d_b : V ⊕ P.C) ∈ q₁.support then .inl b₁ else .inr d_b
  let q_walk : P.pGraph.Walk s_q t_q :=
    if hdb : (.inr d_b : V ⊕ P.C) ∈ q₁.support then
      q₁.copy rfl (ite_eq_left_of_eq_true _ _ (eq_true hdb)).symm
    else
      (q₁.append (.cons hb₁_adj.symm .nil)).copy rfl
        (ite_eq_right_of_eq_false _ _ (eq_false hdb)).symm
  have hq_path : q_walk.IsPath := by
    dsimp only [q_walk]
    split_ifs with hdb
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hq₁_path
    · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr
        (isPath_append_edge hq₁_path hb₁_adj.symm hdb)
  have hq_mem_iff : ∀ x : V ⊕ P.C,
      x ∈ walkVerts q_walk ↔ x ∈ q₀.support ∨ x = .inr d_a ∨ x = .inr d_b := by
    intro x
    rw [mem_walkVerts_iff]
    dsimp only [q_walk]
    split_ifs with hdb
    · rw [SimpleGraph.Walk.support_copy, hq₁_mem_iff]
      exact ⟨fun h ↦ h.elim .inl (.inr ∘ .inl),
        fun h ↦ h.elim .inl fun h' ↦ h'.elim .inr fun hx ↦ (hq₁_mem_iff x).mp (hx ▸ hdb)⟩
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_append_iff, hq₁_mem_iff]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro ((hq0 | hda) | (rfl | hdb'))
        · exact .inl hq0
        · exact .inr (.inl hda)
        · exact .inl q₀.end_mem_support
        · exact .inr (.inr hdb')
      · rintro (hq0 | hda | hdb')
        · exact .inl (.inl hq0)
        · exact .inl (.inr hda)
        · exact .inr (.inr hdb')
  have hwitness_new : ∃ w ∈ walkVerts q_walk, w ∉ st.L :=
    ⟨.inl a₁, (hq_mem_iff _).mpr (.inl q₀.start_mem_support),
      notMem_L_of_inl_mem_robber st (st.robberVerts_def.symm ▸ hJ_eq.symm ▸ ha₁_R)⟩
  refine complete_case2_transition hconn st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg hR_le_H hp'
    (.stationary a₂) (.stationary b₂) trivial trivial ha_reach_R hbound q_walk hq_path huniq
    ((hq_mem_iff _).mpr (.inr (.inl rfl))) ((hq_mem_iff _).mpr (.inr (.inr rfl)))
    hwitness_new (fun z hz ↦ by
      rcases (hq_mem_iff (.inl z)).mp hz with hq0 | h | h
      · exact mem_support_of_inl_mem_shortcutLiftWalk_support P p' hq0
      · cases h
      · cases h)
    (fun r_prev hr_prev_D r _ c₇ hsync₃ d hd_mem hopp_r e_r hcr_r hp_er her_in hadj_H ↦ ?_)
    hact₀ hcont
  by_cases hdda : d = d_a
  · subst hdda
    exact guard_stationary_dummy hsync₃ (ha_reach_R r_prev hr_prev_D) hadj_H
      ha_cons hopp_r p'.start_mem_support 5 hsync₃.aux5_synced hsync₃.aux5_clean.1
  · by_cases hddb : d = d_b
    · subst hddb
      exact guard_stationary_dummy hsync₃ (ha_reach_R r_prev hr_prev_D) hadj_H
        hb_cons hopp_r p'.end_mem_support 6 hsync₃.aux6_synced hsync₃.aux6_clean.1
    · have hd_q0 : (.inr d : V ⊕ P.C) ∈ q₀.support := by
        rcases (hq_mem_iff (.inr d)).mp hd_mem with hq0 | h1 | h2
        · exact hq0
        · exact (hdda (Sum.inr.inj h1)).elim
        · exact (hddb (Sum.inr.inj h2)).elim
      obtain ⟨e_p, hep_in, hcr_p, _, _, hedge_p⟩ :=
        exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hd_q0
      exact guard_dummy_on_liftWalk rfl hsync₃ (ha_reach_R r_prev hr_prev_D)
        hep_in hcr_p hedge_p her_in hcr_r hp_er hopp_r
        fun h1 h2 ↦ by
          have h1R : KiteEdge.crossedOne d ∈ E_base :=
            (h1.resolve_right (notMem_crossedPair_of_ne hddb
              (KiteEdge.crossing?_crossedOne d))).resolve_right
              (notMem_crossedPair_of_ne hdda (KiteEdge.crossing?_crossedOne d))
          have h2R : KiteEdge.crossedTwo d ∈ E_base :=
            (h2.resolve_right (notMem_crossedPair_of_ne hddb
              (KiteEdge.crossing?_crossedTwo d))).resolve_right
              (notMem_crossedPair_of_ne hdda (KiteEdge.crossing?_crossedTwo d))
          obtain ⟨x, y, hcons, hxy⟩ :=
            (hasNoXCrossingIn_iff P E_base).mp
              (robberTerritory_hasNoXCrossing P hK D.verts hcfg.hr_not) d h1R h2R
          exact .inl ⟨x, y, hcons, hR_le_H hxy⟩

/-- Case 2 of $\mathbb{C}$-configuration: when a single vertex `a` of `D.p₁` and a single vertex
`b` of `D.p₂` have neighbors in the robber territory, the remaining free team transitions to
guarding a path in $\mathbb{P}$-configuration while strictly enlarging the guarded set `st.L`. -/
theorem cycle_case2_step {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ t₂ : Fin 3) (hne : t₁ ≠ t₂) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (hcfg : IsCycleConfig P T₁ T₂ D st.r_ref)
    (hst_cfg : st.cfg = .cycle t₁ t₂ hne T₁ T₂ D hcfg)
    {a b : V ⊕ P.C} (ha_p₁ : a ∈ walkVerts D.p₁) (hb_p₂ : b ∈ walkVerts D.p₂)
    (ha_nb : HasNeighborInRobber P D.verts st.r_ref a)
    (hb_nb : HasNeighborInRobber P D.verts st.r_ref b)
    (huniq : ∀ x ∈ D.verts, HasNeighborInRobber P D.verts st.r_ref x → x = a ∨ x = b)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  cases a with
  | inl a₀ =>
    cases b with
    | inl b₀ =>
      exact cycle_case2_1_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
        ha_p₁ hb_p₂ ha_nb hb_nb huniq hact₀ hcont
    | inr d_b =>
      exact cycle_case2_2_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
        ha_p₁ ha_nb hb_nb huniq hact₀ hcont
  | inr d_a =>
    cases b with
    | inl b₀ =>
      let st_swap : IterationState P :=
        { L := st.L
          r_ref := st.r_ref
          cfg := .cycle t₂ t₁ hne.symm T₂ T₁ D.swap hcfg.swap
          hJ_sub := by
            simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hJ_sub
          hr_not := st.hr_not
          hI3_eq := by
            simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hI3_eq
          hI3_no := by
            simpa only [GuardConfig.interface_cycle, D.swap_verts, hst_cfg] using st.hI3_no }
      have hact_swap : st_swap.Active c₀ r₀ := by
        obtain ⟨r_prev, hr_prev, hstep, hsync⟩ := hact₀
        rw [hst_cfg, GuardConfig.synced_cycle] at hsync
        refine ⟨r_prev, ?_, ?_, hsync.2, hsync.1⟩
        · dsimp only [st_swap]
          simpa only [IterationState.robberVerts_def, GuardConfig.interface_cycle,
            D.swap_verts, hst_cfg] using hr_prev
        · dsimp only [st_swap]
          simpa only [IterationState.robberStep_def, GuardConfig.interface_cycle,
            D.swap_verts, hst_cfg] using hstep
      exact cycle_case2_2_step hconn P hK st_swap t₂ t₁ hne.symm T₂ T₁ D.swap hcfg.swap rfl
        hb_p₂ (by simpa only [D.swap_verts] using hb_nb)
        (by simpa only [D.swap_verts] using ha_nb)
        (fun x hx hnb ↦ (huniq x (D.swap_verts ▸ hx)
          (by simpa only [D.swap_verts] using hnb)).symm)
        hact_swap hcont
    | inr d_b =>
      exact cycle_case2_3_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hst_cfg
        ha_p₁ hb_p₂ ha_nb hb_nb huniq hact₀ hcont

end CycleCase2

end Papers.arxiv_2409_16279

end
