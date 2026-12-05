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
public import Papers.arxiv_2409_16279.CycleCase2
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.PlanarSeparation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# Section 4.2 Case 3 Crosscut Construction and $P_3$-Guarding Claims

Crosscut edge-set and `CrosscutData` construction together with the $G$-vertex and lockstep
dummy-vertex guarding claims for $P_3$ in Section 4.2 Case 3 of Prosenjit Bose, Jean-Lou De
Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar Graphs with Bounded Cop-Number*
(`arXiv:2409.16279`, `main.tex` lines 581–613), proved under standard Lean axioms on
`SimpleGraph`, `PlanarizedOnePlane`, `CycleDecomp`, and `CycleCrosscut`.

## Main declarations

- `crosscutEdgeSet`, `CrosscutData`, `CrosscutData.T₃`, `buildCrosscut` — Section 4.2, Case 3
  crosscut construction of $H$, $P_3$, $P_1^-$, $P_3^+$, $D_L$, and $D_R$.
- `claim_G_vertices_P3_guarded` — Section 4.2, Case 3: all $G$-vertices of $P_3$ are guarded by the
  primary cop of $\mathcal{U}_3$.
- `claim_lockstep_tertiary_cop_cycle_case` — Section 4.2, Case 3: with two auxiliary cops moving
  in lockstep
  with $\mathcal{U}_1^*$ and $\mathcal{U}_2^*$, all dummy vertices of $P_3$ are guarded by
  $\mathcal{U}_3$.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph

universe u

/-! ### 1. Section 4.2 Case 3: Crosscut Construction and Guarding of $P_3$ -/

section CycleCrosscutBuild

variable {V : Type u} {G : SimpleGraph V}

private lemma isPath_of_append_right {W : Type*} {H : SimpleGraph W} {s u t : W}
    (p₁ : H.Walk s u) {p₂ : H.Walk u t} (h : (p₁.append p₂).IsPath) : p₂.IsPath := by
  induction p₁ with
  | nil => simpa using h
  | cons _ q ih =>
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_isPath_iff] at h
    exact ih h.1

private lemma eq_nil_of_isPath_self {W : Type*} {H : SimpleGraph W} {u : W}
    {w : H.Walk u u} (hw : w.IsPath) : w = .nil := by
  cases w with
  | nil => rfl
  | cons _ rest =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    exact (hw.2 rest.end_mem_support).elim

private lemma split_first_on_walk {W : Type*} {H : SimpleGraph W} (Pred : W → Prop)
    {s t : W} (p : H.Walk s t) (hex : ∃ x ∈ p.support, Pred x) :
    ∃ (u : W) (p_pre : H.Walk s u) (p_rest : H.Walk u t),
      p = p_pre.append p_rest ∧ Pred u ∧ ∀ x ∈ p_pre.support, Pred x → x = u := by
  classical
  induction p with
  | nil =>
    obtain ⟨x, hx, hpx⟩ := hex
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨_, .nil, .nil, rfl, hpx, fun y hy _ ↦ by simpa using hy⟩
  | @cons s' w t' h q ih =>
    by_cases hs : Pred s'
    · exact ⟨s', .nil, .cons h q, rfl, hs, fun x hx _ ↦ by simpa using hx⟩
    · have hex' : ∃ x ∈ q.support, Pred x := by
        obtain ⟨x, hx, hpx⟩ := hex
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact (hs hpx).elim
        · exact ⟨x, hxq, hpx⟩
      obtain ⟨u, q_pre, p_rest, hq_eq, hu, hfirst⟩ := ih hex'
      refine ⟨u, .cons h q_pre, p_rest, by simp [hq_eq], hu, fun x hx hpx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq
      · exact (hs hpx).elim
      · exact hfirst x hxq hpx

private lemma split_first_last_on_path {W : Type*} {H : SimpleGraph W} (Pred : W → Prop)
    {s t : W} (p : H.Walk s t) (hp : p.IsPath)
    (hex₂ : ∃ x ∈ p.support, ∃ y ∈ p.support, x ≠ y ∧ Pred x ∧ Pred y) :
    ∃ (u v : W) (_ : u ≠ v) (p_pre : H.Walk s u) (p_mid : H.Walk u v) (p_post : H.Walk v t),
      p = p_pre.append (p_mid.append p_post) ∧ Pred u ∧ Pred v ∧
      (∀ x ∈ p_pre.support, Pred x → x = u) ∧
      (∀ x ∈ p_post.support, Pred x → x = v) := by
  classical
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy_ne, hpx₀, hpy₀⟩ := hex₂
  obtain ⟨u, p_pre, p_rest, hp_eq, hu, hfirst⟩ := split_first_on_walk Pred p ⟨x₀, hx₀, hpx₀⟩
  have hp_rest : p_rest.IsPath := isPath_of_append_right p_pre (hp_eq ▸ hp)
  let z : W := if x₀ = u then y₀ else x₀
  have hz_ne : z ≠ u := by
    dsimp only [z]
    split_ifs with h
    · exact h ▸ hxy_ne.symm
    · exact h
  have hpz : Pred z := by
    dsimp only [z]
    split_ifs <;> assumption
  have hz_p : z ∈ p.support := by
    dsimp only [z]
    split_ifs <;> assumption
  have hz_rest : z ∈ p_rest.support := by
    rw [hp_eq, SimpleGraph.Walk.mem_support_append_iff] at hz_p
    exact hz_p.resolve_left fun hz_pre ↦ hz_ne (hfirst z hz_pre hpz)
  have hz_rev : z ∈ p_rest.reverse.support := by simpa using hz_rest
  obtain ⟨v, r_pre, r_rest, hr_eq, hv, hlast_rev⟩ :=
    split_first_on_walk Pred p_rest.reverse ⟨z, hz_rev, hpz⟩
  have huv : u ≠ v := by
    rintro rfl
    have hr_rest_path : r_rest.IsPath :=
      isPath_of_append_right r_pre (hr_eq ▸ hp_rest.reverse)
    have hnil := eq_nil_of_isPath_self hr_rest_path
    rw [hnil, SimpleGraph.Walk.append_nil] at hr_eq
    exact hz_ne (hlast_rev z (hr_eq ▸ hz_rev) hpz)
  refine ⟨u, v, huv, p_pre, r_rest.reverse, r_pre.reverse, ?_, hu, hv, hfirst, fun x hx hpx ↦ ?_⟩
  · have hrest_eq : p_rest = r_rest.reverse.append r_pre.reverse := by
      have h1 := congrArg SimpleGraph.Walk.reverse hr_eq
      simpa [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_append] using h1
    rw [hp_eq, hrest_eq]
  · exact hlast_rev x (by simpa using hx) hpx

/-- Auxiliary kite-edge set forming the ambient shortest-path graph $H$ for a crosscut between
splitting vertices `u` and `v` of `D.p₁`. -/
@[expose] def crosscutEdgeSet (P : PlanarizedOnePlane G) (D : CycleDecomp P) (r_ref : V)
    (u v : V ⊕ P.C) : Set (KiteEdge P) :=
  robberTerritoryEdges P D.verts r_ref ∪
    (match u with | .inl u₀ => adjEdgesOrig P D.verts r_ref u₀ | .inr _ => ∅) ∪
    (match v with | .inl v₀ => adjEdgesOrig P D.verts r_ref v₀ | .inr _ => ∅)

/-- Definitional unfolding lemma for `crosscutEdgeSet`. -/
theorem crosscutEdgeSet_def (P : PlanarizedOnePlane G) (D : CycleDecomp P) (r_ref : V)
    (u v : V ⊕ P.C) :
    crosscutEdgeSet P D r_ref u v =
      robberTerritoryEdges P D.verts r_ref ∪
        (match u with | .inl u₀ => adjEdgesOrig P D.verts r_ref u₀ | .inr _ => ∅) ∪
        (match v with | .inl v₀ => adjEdgesOrig P D.verts r_ref v₀ | .inr _ => ∅) :=
  rfl

/-- Crosscut and tertiary-team data constructed when `D.p₁` has at least two distinct vertices
with neighbors in the robber territory of `D`. -/
structure CrosscutData (P : PlanarizedOnePlane G) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) (r_ref : V) where
  /-- Underlying cycle crosscut splitting `D.p₁` into `p₁_pre`, `p₁_mid`, `p₁_post` with
  interior crosscut path `p₃`. -/
  X : CycleCrosscut D
  /-- First-vertex minimality of `X.u` along `X.p₁_pre`. -/
  hu_first : ∀ x ∈ X.p₁_pre.support, HasNeighborInRobber P D.verts r_ref x → x = X.u
  /-- Last-vertex maximality of `X.v` along `X.p₁_post`. -/
  hv_last : ∀ x ∈ X.p₁_post.support, HasNeighborInRobber P D.verts r_ref x → x = X.v
  /-- `X.u` has a neighbor in the robber territory of `D`. -/
  hu_nb : HasNeighborInRobber P D.verts r_ref X.u
  /-- `X.v` has a neighbor in the robber territory of `D`. -/
  hv_nb : HasNeighborInRobber P D.verts r_ref X.v
  /-- Start vertex of the shortest path guarded by the tertiary team in `H`. -/
  s₀ : V
  /-- End vertex of the shortest path guarded by the tertiary team in `H`. -/
  t₀ : V
  /-- Shortest `(s₀, t₀)`-path in `graphOfEdges P (crosscutEdgeSet P D r_ref X.u X.v)`. -/
  p' : (graphOfEdges P (crosscutEdgeSet P D r_ref X.u X.v)).Walk s₀ t₀
  /-- Proof that `p'` is a shortest path. -/
  hp' : IsShortestPath (graphOfEdges P (crosscutEdgeSet P D r_ref X.u X.v)) p'
  /-- Every vertex of `X.p₃` comes from `shortcutLiftWalk P p'`. -/
  hp₃_sub : ∀ x ∈ X.p₃.support, x ∈ (shortcutLiftWalk P p').support
  /-- Characterization of `s₀` when `X.u` is an original vertex. -/
  hs₀_orig : ∀ u₀ : V, X.u = .inl u₀ → s₀ = u₀
  /-- Characterization of `t₀` when `X.v` is an original vertex. -/
  ht₀_orig : ∀ v₀ : V, X.v = .inl v₀ → t₀ = v₀
  /-- Characterization of `X.w_u` and `s₀` when `X.u` is a dummy crossing vertex. -/
  hu_dummy : ∀ d : P.C, X.u = .inr d →
    s₀ ∈ adjVertsDummy P D.verts r_ref d ∧ X.w_u = .inl s₀
  /-- Characterization of `X.w_v` and `t₀` when `X.v` is a dummy crossing vertex. -/
  hv_dummy : ∀ d : P.C, X.v = .inr d →
    t₀ ∈ adjVertsDummy P D.verts r_ref d ∧ X.w_v = .inl t₀

namespace CrosscutData

/-- The tertiary 7-cop team specification guarding `cd.p'` with auxiliary slots `5` and `6`
moving in lockstep with `T₁.primaryTarget` and `T₂.primaryTarget`. -/
@[expose] noncomputable def T₃ {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) : TeamSpec G where
  H := graphOfEdges P (crosscutEdgeSet P D r_ref cd.X.u cd.X.v)
  hle := graphOfEdges_le P _
  u := cd.s₀
  v := cd.t₀
  p := cd.p'
  hp := cd.hp'
  aux5 := T₁.primaryTarget
  aux6 := T₂.primaryTarget

/-- Definitional unfolding lemma for `CrosscutData.T₃`. -/
theorem T₃_def {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) :
    cd.T₃ =
      { H := graphOfEdges P (crosscutEdgeSet P D r_ref cd.X.u cd.X.v)
        hle := graphOfEdges_le P _
        u := cd.s₀
        v := cd.t₀
        p := cd.p'
        hp := cd.hp'
        aux5 := T₁.primaryTarget
        aux6 := T₂.primaryTarget } :=
  rfl

/-- The robber territory of `D` embeds as a spanning subgraph of `cd.T₃.H`. -/
theorem R_le_H {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) :
    robberTerritory P D.verts r_ref ≤ cd.T₃.H :=
  graphOfEdges_mono P (Set.subset_union_left.trans Set.subset_union_left)

/-- Every vertex of the robber territory of `D` is reachable in `cd.T₃.H` from `cd.s₀`. -/
theorem reachable_s₀ {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) {r : V}
    (hr : r ∈ robberTerritoryVerts P D.verts r_ref) :
    cd.T₃.H.Reachable cd.s₀ r := by
  cases hu : cd.X.u with
  | inl u₀ =>
    have hs := cd.hs₀_orig u₀ hu
    subst hs
    have hu_nb : HasNeighborInRobber P D.verts r_ref (.inl cd.s₀) := hu ▸ cd.hu_nb
    obtain ⟨e_u, he_u⟩ := hu_nb.2
    have he_in : e_u ∈ crosscutEdgeSet P D r_ref cd.X.u cd.X.v := by
      simp [crosscutEdgeSet, hu, he_u]
    rcases ((mem_adjEdgesOrig_iff P D.verts e_u).mp he_u).1 with ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
    · have hadj : cd.T₃.H.Adj cd.s₀ e_u.snd := ⟨e_u, he_in, edgePair_of_fst_eq hfst⟩
      exact hadj.reachable.trans
        ((robberTerritory_reachable_of_mem P D.verts hsnd hr).mono cd.R_le_H)
    · have hadj : cd.T₃.H.Adj cd.s₀ e_u.fst := ⟨e_u, he_in, edgePair_of_snd_eq hsnd⟩
      exact hadj.reachable.trans
        ((robberTerritory_reachable_of_mem P D.verts hfst hr).mono cd.R_le_H)
  | inr d_u =>
    have hsR := ((mem_adjVertsDummy_iff P D.verts).mp (cd.hu_dummy d_u hu).1).1
    exact (robberTerritory_reachable_of_mem P D.verts hsR hr).mono cd.R_le_H

/-- Team specification `cd.T₃` is valid on the robber territory and step relation of `D`. -/
theorem valid_on_D {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G} {D : CycleDecomp P}
    {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) (hcfg : IsCycleConfig P T₁ T₂ D r_ref) :
    cd.T₃.ValidOnStep (robberTerritoryVerts P D.verts r_ref)
      (robberTerritory P D.verts r_ref).Adj := by
  rw [TeamSpec.validOnStep_iff]
  exact ⟨⟨fun _ hr ↦ cd.reachable_s₀ hr, fun _ _ _ _ hst ↦ cd.R_le_H hst⟩,
    hcfg.valid₁.primaryTarget, hcfg.valid₂.primaryTarget⟩

/-- Every kite edge in `crosscutEdgeSet` has at least one endpoint in the robber territory. -/
theorem edge_has_R_endpoint {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G}
    {D : CycleDecomp P} {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref)
    {e : KiteEdge P} (he : e ∈ crosscutEdgeSet P D r_ref cd.X.u cd.X.v) :
    e.fst ∈ robberTerritoryVerts P D.verts r_ref ∨
      e.snd ∈ robberTerritoryVerts P D.verts r_ref := by
  rcases he with (heR | heU) | heV
  · exact .inl ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).2.1
  · cases hu : cd.X.u with
    | inl u₀ =>
      rw [hu] at heU
      rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heU).1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact .inr h2
      · exact .inl h2
    | inr _ => rw [hu] at heU; cases heU
  · cases hv : cd.X.v with
    | inl v₀ =>
      rw [hv] at heV
      rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heV).1 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact .inr h2
      · exact .inl h2
    | inr _ => rw [hv] at heV; cases heV

/-- Every original vertex `.inl z` on `cd.X.p₃` lies in the robber territory of `D` and on
`cd.p'.support`. -/
theorem inl_mem_p₃_mem_R {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G}
    {D : CycleDecomp P} {r_ref : V} (cd : CrosscutData P T₁ T₂ D r_ref) {z : V}
    (hz : .inl z ∈ walkVerts cd.X.p₃) :
    z ∈ robberTerritoryVerts P D.verts r_ref ∧ z ∈ cd.p'.support := by
  have hq : (.inl z : V ⊕ P.C) ∈ (shortcutLiftWalk P cd.p').support := cd.hp₃_sub (.inl z) hz
  have hz_p : z ∈ cd.p'.support := mem_support_of_inl_mem_shortcutLiftWalk_support P cd.p' hq
  have hz_notD : (.inl z : V ⊕ P.C) ∉ D.verts := cd.X.hdisj₃ (.inl z) hz
  refine ⟨?_, hz_p⟩
  rcases mem_liftWalk_support_imp_exists_edge P cd.p'
    (shortcutLiftWalk_support_subset P cd.p' (.inl z) hq) with h_eq | ⟨e, heE, htr, -, -, -⟩
  · injection h_eq with hzs
    subst hzs
    cases hu : cd.X.u with
    | inl u₀ =>
      have := cd.hs₀_orig u₀ hu
      subst this
      exact (hz_notD (hu ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.start_mem_support))).elim
    | inr d_u =>
      exact ((mem_adjVertsDummy_iff P D.verts).mp (cd.hu_dummy d_u hu).1).1
  · have hmem_vert : ∀ {w : V}, w = e.fst ∨ w = e.snd → (.inl w : V ⊕ P.C) ∉ D.verts →
        w ∈ robberTerritoryVerts P D.verts r_ref := by
      intro w hw hwD
      rcases heE with (heR | heU) | heV
      · obtain ⟨_, h1, h2⟩ := (mem_robberTerritoryEdges_iff P D.verts e).mp heR
        exact hw.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)
      · cases hu : cd.X.u with
        | inl u₀ =>
          rw [hu] at heU
          have huD : (.inl u₀ : V ⊕ P.C) ∈ D.verts :=
            hu ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.start_mem_support)
          rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heU).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hw.elim (fun h ↦ (hwD (h ▸ h1 ▸ huD)).elim) (fun h ↦ h ▸ h2)
          · exact hw.elim (fun h ↦ h ▸ h2) (fun h ↦ (hwD (h ▸ h1 ▸ huD)).elim)
        | inr _ => rw [hu] at heU; cases heU
      · cases hv : cd.X.v with
        | inl v₀ =>
          rw [hv] at heV
          have hvD : (.inl v₀ : V ⊕ P.C) ∈ D.verts :=
            hv ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.end_mem_support)
          rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heV).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hw.elim (fun h ↦ (hwD (h ▸ h1 ▸ hvD)).elim) (fun h ↦ h ▸ h2)
          · exact hw.elim (fun h ↦ h ▸ h2) (fun h ↦ (hwD (h ▸ h1 ▸ hvD)).elim)
        | inr _ => rw [hv] at heV; cases heV
    exact hmem_vert ((e.mem_traceVerts_inl_iff z).mp htr) hz_notD

end CrosscutData

/-- Construct `CrosscutData P T₁ T₂ D r_ref` whenever at least two distinct vertices of `D.p₁`
have neighbors in the robber territory of `D`. -/
theorem buildCrosscut (P : PlanarizedOnePlane G) (T₁ T₂ : TeamSpec G)
    (D : CycleDecomp P) {r_ref : V} (hr_not : .inl r_ref ∉ D.verts)
    (hmore : ∃ u ∈ walkVerts D.p₁, ∃ v ∈ walkVerts D.p₁, u ≠ v ∧
      HasNeighborInRobber P D.verts r_ref u ∧ HasNeighborInRobber P D.verts r_ref v) :
    Nonempty (CrosscutData P T₁ T₂ D r_ref) := by
  obtain ⟨u, v, huv, p₁_pre, p₁_mid, p₁_post, hp₁_eq, hu_nb, hv_nb, hu_first, hv_last⟩ :=
    split_first_last_on_path (HasNeighborInRobber P D.verts r_ref) D.p₁ D.hp₁ hmore
  let E_H := crosscutEdgeSet P D r_ref u v
  let H := graphOfEdges P E_H
  have hR_le_H : robberTerritory P D.verts r_ref ≤ H :=
    graphOfEdges_mono P (Set.subset_union_left.trans Set.subset_union_left)
  have huD : u ∈ D.verts := .inl (by
    rw [hp₁_eq, SimpleGraph.Walk.mem_support_append_iff]
    exact .inl p₁_pre.end_mem_support)
  have hvD : v ∈ D.verts := .inl (by
    rw [hp₁_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
    exact .inr (.inl p₁_mid.end_mem_support))
  have hinter_E : ∀ e ∈ E_H, ∀ y ∈ e.traceVerts ∩ D.verts, y = u ∨ y = v := by
    rintro e ((heR | heU) | heV) y ⟨hy_tr, hyD⟩
    · exact (Set.disjoint_left.mp ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).1
        hy_tr hyD).elim
    · cases hu_eq : u with
      | inl u₀ =>
        rw [hu_eq] at heU
        have : y ∈ e.traceVerts ∩ D.verts := ⟨hy_tr, hyD⟩
        rw [((mem_adjEdgesOrig_iff P D.verts e).mp heU).2, Set.mem_singleton_iff] at this
        exact .inl this
      | inr _ => rw [hu_eq] at heU; cases heU
    · cases hv_eq : v with
      | inl v₀ =>
        rw [hv_eq] at heV
        have : y ∈ e.traceVerts ∩ D.verts := ⟨hy_tr, hyD⟩
        rw [((mem_adjEdgesOrig_iff P D.verts e).mp heV).2, Set.mem_singleton_iff] at this
        exact .inr this
      | inr _ => rw [hv_eq] at heV; cases heV
  have hE_R : ∀ e ∈ E_H,
      e.fst ∈ robberTerritoryVerts P D.verts r_ref ∨
        e.snd ∈ robberTerritoryVerts P D.verts r_ref := by
    rintro e ((heR | heU) | heV)
    · exact .inl ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).2.1
    · cases hu_eq : u with
      | inl u₀ =>
        rw [hu_eq] at heU
        rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heU).1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact .inr h2
        · exact .inl h2
      | inr _ => rw [hu_eq] at heU; cases heU
    · cases hv_eq : v with
      | inl v₀ =>
        rw [hv_eq] at heV
        rcases ((mem_adjEdgesOrig_iff P D.verts e).mp heV).1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact .inr h2
        · exact .inl h2
      | inr _ => rw [hv_eq] at heV; cases heV
  cases u with
  | inl u₀ =>
    have hu_reach : ∀ r ∈ robberTerritoryVerts P D.verts r_ref, H.Reachable u₀ r := by
      intro r hr
      obtain ⟨e_u, he_u⟩ := hu_nb.2
      have he_in : e_u ∈ E_H := .inl (.inr he_u)
      rcases ((mem_adjEdgesOrig_iff P D.verts e_u).mp he_u).1 with ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
      · exact (show H.Adj u₀ e_u.snd from ⟨e_u, he_in, edgePair_of_fst_eq hfst⟩).reachable.trans
          ((robberTerritory_reachable_of_mem P D.verts hsnd hr).mono hR_le_H)
      · exact (show H.Adj u₀ e_u.fst from ⟨e_u, he_in, edgePair_of_snd_eq hsnd⟩).reachable.trans
          ((robberTerritory_reachable_of_mem P D.verts hfst hr).mono hR_le_H)
    cases v with
    | inl v₀ =>
      have huv₀ : u₀ ≠ v₀ := fun h ↦ huv (congrArg Sum.inl h)
      have hv_reach : H.Reachable u₀ v₀ := by
        obtain ⟨e_v, he_v⟩ := hv_nb.2
        have he_in : e_v ∈ E_H := .inr he_v
        rcases ((mem_adjEdgesOrig_iff P D.verts e_v).mp he_v).1 with
          ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
        · exact (hu_reach e_v.snd hsnd).trans
            (show H.Adj v₀ e_v.snd from ⟨e_v, he_in, edgePair_of_fst_eq hfst⟩).symm.reachable
        · exact (hu_reach e_v.fst hfst).trans
            (show H.Adj v₀ e_v.fst from ⟨e_v, he_in, edgePair_of_snd_eq hsnd⟩).symm.reachable
      obtain ⟨p', hp'⟩ := exists_isShortestPath hv_reach
      let q_full := shortcutLiftWalk P p'
      have hno_uv : s((.inl u₀ : V ⊕ P.C), .inl v₀) ∉ q_full.edges :=
        not_mem_shortcutLiftWalk_edges_inl_pair P hE_R
          (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not u₀ h huD)
          (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not v₀ h hvD) p'
      obtain ⟨w_u, w_v, h_u, h_v, p₃, hp₃, hp₃_sub⟩ :=
        peel_both_ends_of_isPath q_full (shortcutLiftWalk_isPath P p')
          (fun h ↦ huv₀ (Sum.inl.inj h)) hno_uv
      have hdisj₃ : ∀ x ∈ p₃.support, x ∉ D.verts := fun x hx hxD ↦ by
        obtain ⟨hq, hne_u, hne_v⟩ := hp₃_sub x hx
        exact (shortcutLiftWalk_support_inter_subset (T := {.inl u₀, .inl v₀}) P p'
          (fun _ ↦ .inl rfl) (fun e he y hy ↦ hinter_E e he y hy) x hq hxD).elim hne_u hne_v
      exact ⟨{
        X := { u := .inl u₀, v := .inl v₀, huv := huv, p₁_pre := p₁_pre, p₁_mid := p₁_mid,
               p₁_post := p₁_post, hp₁_eq := hp₁_eq, w_u := w_u, w_v := w_v, p₃ := p₃,
               hp₃ := hp₃, hdisj₃ := hdisj₃, h_u := h_u, h_v := h_v }
        hu_first := hu_first, hv_last := hv_last, hu_nb := hu_nb, hv_nb := hv_nb
        s₀ := u₀, t₀ := v₀, p' := p', hp' := hp'
        hp₃_sub := fun x hx ↦ (hp₃_sub x hx).1
        hs₀_orig := fun _ h ↦ Sum.inl.inj h
        ht₀_orig := fun _ h ↦ Sum.inl.inj h
        hu_dummy := fun _ h ↦ by cases h
        hv_dummy := fun _ h ↦ by cases h }⟩
    | inr d_v =>
      obtain ⟨b_nb, hb_mem⟩ := hv_nb.2
      obtain ⟨hb_R, hb_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp hb_mem
      obtain ⟨p', hp'⟩ := exists_isShortestPath (hu_reach b_nb hb_R)
      let q_full := shortcutLiftWalk P p'
      have hub_ne : (.inl u₀ : V ⊕ P.C) ≠ .inl b_nb := fun h ↦
        robberTerritoryVerts_disjoint_H P hr_not b_nb hb_R (Sum.inl.inj h ▸ huD)
      obtain ⟨w_u, h_u, p₃, hp₃, hp₃_sub⟩ :=
        peel_first_of_isPath q_full (shortcutLiftWalk_isPath P p') hub_ne
      have hdisj₃ : ∀ x ∈ p₃.support, x ∉ D.verts := fun x hx hxD ↦ by
        obtain ⟨hq, hne_u⟩ := hp₃_sub x hx
        rcases shortcutLiftWalk_support_inter_subset (T := {.inl u₀, .inr d_v}) P p'
          (fun _ ↦ .inl rfl) (fun e he y hy ↦ hinter_E e he y hy) x hq hxD with h1 | h2
        · exact hne_u h1
        · subst h2
          obtain ⟨e, heE, hcr, -, -, -⟩ :=
            exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hq
          have hdv_tr : (.inr d_v : V ⊕ P.C) ∈ e.traceVerts :=
            (e.mem_traceVerts_inr_iff d_v).mpr hcr
          rcases hinter_E e heE (.inr d_v) ⟨hdv_tr, hvD⟩ with h | _
          · cases h
          · rcases heE with (heR | heU) | heV
            · exact Set.disjoint_left.mp ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).1
                hdv_tr hvD
            · have : (.inr d_v : V ⊕ P.C) ∈ e.traceVerts ∩ D.verts := ⟨hdv_tr, hvD⟩
              rw [((mem_adjEdgesOrig_iff P D.verts e).mp heU).2, Set.mem_singleton_iff] at this
              cases this
            · cases heV
      exact ⟨{
        X := { u := .inl u₀, v := .inr d_v, huv := huv, p₁_pre := p₁_pre, p₁_mid := p₁_mid,
               p₁_post := p₁_post, hp₁_eq := hp₁_eq, w_u := w_u, w_v := .inl b_nb, p₃ := p₃,
               hp₃ := hp₃, hdisj₃ := hdisj₃, h_u := h_u, h_v := hb_adj }
        hu_first := hu_first, hv_last := hv_last, hu_nb := hu_nb, hv_nb := hv_nb
        s₀ := u₀, t₀ := b_nb, p' := p', hp' := hp'
        hp₃_sub := fun x hx ↦ (hp₃_sub x hx).1
        hs₀_orig := fun _ h ↦ Sum.inl.inj h
        ht₀_orig := fun _ h ↦ by cases h
        hu_dummy := fun _ h ↦ by cases h
        hv_dummy := fun _ h ↦ ⟨Sum.inr.inj h ▸ hb_mem, rfl⟩ }⟩
  | inr d_u =>
    obtain ⟨a_nb, ha_mem⟩ := hu_nb.2
    obtain ⟨ha_R, ha_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp ha_mem
    have ha_reach : ∀ r ∈ robberTerritoryVerts P D.verts r_ref, H.Reachable a_nb r :=
      fun r hr ↦ (robberTerritory_reachable_of_mem P D.verts ha_R hr).mono hR_le_H
    cases v with
    | inl v₀ =>
      have hv_reach : H.Reachable a_nb v₀ := by
        obtain ⟨e_v, he_v⟩ := hv_nb.2
        have he_in : e_v ∈ E_H := .inr he_v
        rcases ((mem_adjEdgesOrig_iff P D.verts e_v).mp he_v).1 with
          ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
        · exact (ha_reach e_v.snd hsnd).trans
            (show H.Adj v₀ e_v.snd from ⟨e_v, he_in, edgePair_of_fst_eq hfst⟩).symm.reachable
        · exact (ha_reach e_v.fst hfst).trans
            (show H.Adj v₀ e_v.fst from ⟨e_v, he_in, edgePair_of_snd_eq hsnd⟩).symm.reachable
      obtain ⟨p', hp'⟩ := exists_isShortestPath hv_reach
      let q_full := shortcutLiftWalk P p'
      have hav_ne : (.inl a_nb : V ⊕ P.C) ≠ .inl v₀ := fun h ↦
        robberTerritoryVerts_disjoint_H P hr_not a_nb ha_R (Sum.inl.inj h ▸ hvD)
      obtain ⟨w_v, h_v, p₃, hp₃, hp₃_sub⟩ :=
        peel_last_of_isPath q_full (shortcutLiftWalk_isPath P p') hav_ne
      have hdisj₃ : ∀ x ∈ p₃.support, x ∉ D.verts := fun x hx hxD ↦ by
        obtain ⟨hq, hne_v⟩ := hp₃_sub x hx
        rcases shortcutLiftWalk_support_inter_subset (T := {.inr d_u, .inl v₀}) P p'
          (fun haD ↦ (robberTerritoryVerts_disjoint_H P hr_not a_nb ha_R haD).elim)
          (fun e he y hy ↦ hinter_E e he y hy) x hq hxD with h1 | h2
        · subst h1
          obtain ⟨e, heE, hcr, -, -, -⟩ :=
            exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hq
          have hdu_tr : (.inr d_u : V ⊕ P.C) ∈ e.traceVerts :=
            (e.mem_traceVerts_inr_iff d_u).mpr hcr
          rcases heE with (heR | heU) | heV
          · exact Set.disjoint_left.mp ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).1
              hdu_tr huD
          · cases heU
          · have : (.inr d_u : V ⊕ P.C) ∈ e.traceVerts ∩ D.verts := ⟨hdu_tr, huD⟩
            rw [((mem_adjEdgesOrig_iff P D.verts e).mp heV).2, Set.mem_singleton_iff] at this
            cases this
        · exact hne_v h2
      exact ⟨{
        X := { u := .inr d_u, v := .inl v₀, huv := huv, p₁_pre := p₁_pre, p₁_mid := p₁_mid,
               p₁_post := p₁_post, hp₁_eq := hp₁_eq, w_u := .inl a_nb, w_v := w_v, p₃ := p₃,
               hp₃ := hp₃, hdisj₃ := hdisj₃, h_u := ha_adj, h_v := h_v }
        hu_first := hu_first, hv_last := hv_last, hu_nb := hu_nb, hv_nb := hv_nb
        s₀ := a_nb, t₀ := v₀, p' := p', hp' := hp'
        hp₃_sub := fun x hx ↦ (hp₃_sub x hx).1
        hs₀_orig := fun _ h ↦ by cases h
        ht₀_orig := fun _ h ↦ Sum.inl.inj h
        hu_dummy := fun _ h ↦ ⟨Sum.inr.inj h ▸ ha_mem, rfl⟩
        hv_dummy := fun _ h ↦ by cases h }⟩
    | inr d_v =>
      obtain ⟨b_nb, hb_mem⟩ := hv_nb.2
      obtain ⟨hb_R, hb_adj⟩ := (mem_adjVertsDummy_iff P D.verts).mp hb_mem
      obtain ⟨p', hp'⟩ := exists_isShortestPath (ha_reach b_nb hb_R)
      let p₃ := shortcutLiftWalk P p'
      have hdisj₃ : ∀ x ∈ p₃.support, x ∉ D.verts :=
        shortcutLiftWalk_disjoint_of_edges_disjoint P p'
          (robberTerritoryVerts_disjoint_H P hr_not a_nb ha_R)
          fun e he ↦ by
            rcases he with (heR | heU) | heV
            · exact ((mem_robberTerritoryEdges_iff P D.verts e).mp heR).1
            · cases heU
            · cases heV
      exact ⟨{
        X := { u := .inr d_u, v := .inr d_v, huv := huv, p₁_pre := p₁_pre, p₁_mid := p₁_mid,
               p₁_post := p₁_post, hp₁_eq := hp₁_eq, w_u := .inl a_nb, w_v := .inl b_nb,
               p₃ := p₃, hp₃ := shortcutLiftWalk_isPath P p', hdisj₃ := hdisj₃,
               h_u := ha_adj, h_v := hb_adj }
        hu_first := hu_first, hv_last := hv_last, hu_nb := hu_nb, hv_nb := hv_nb
        s₀ := a_nb, t₀ := b_nb, p' := p', hp' := hp'
        hp₃_sub := fun _ hx ↦ hx
        hs₀_orig := fun _ h ↦ by cases h
        ht₀_orig := fun _ h ↦ by cases h
        hu_dummy := fun _ h ↦ ⟨Sum.inr.inj h ▸ ha_mem, rfl⟩
        hv_dummy := fun _ h ↦ ⟨Sum.inr.inj h ▸ hb_mem, rfl⟩ }⟩

/-- Every original vertex `.inl z` on the crosscut path `cd.X.p₃` is guarded in `G` by the
primary cop of `cd.T₃`. -/
theorem claim_G_vertices_P3_guarded {P : PlanarizedOnePlane G} {T₁ T₂ : TeamSpec G}
    {D : CycleDecomp P} {r_ref : V} (hcfg : IsCycleConfig P T₁ T₂ D r_ref)
    (cd : CrosscutData P T₁ T₂ D r_ref)
    {r_prev z : V} (hr_prev : r_prev ∈ robberTerritoryVerts P D.verts r_ref)
    (hadj : G.Adj r_prev z) (hz : .inl z ∈ walkVerts cd.X.p₃) :
    z = retractVert cd.T₃.H cd.T₃.p r_prev ∨ G.Adj (retractVert cd.T₃.H cd.T₃.p r_prev) z := by
  obtain ⟨hzR, hz_p⟩ := cd.inl_mem_p₃_mem_R hz
  have hside := (D.robberTerritory_subset_jordanSide hcfg.hr_not).1
  obtain ⟨e, -, hp_e⟩ :=
    (graphOfEdges_adj_iff P Set.univ).mp ((graphOfEdges_univ P).symm ▸ hadj)
  have hdisj : Disjoint e.traceVerts D.verts :=
    claim_G_verts_P3_no_cross_D D (D.robberSide r_ref)
      (hside r_prev hr_prev) (hside z hzR) hp_e
  have he_R : e ∈ robberTerritoryEdges P D.verts r_ref := by
    rw [mem_robberTerritoryEdges_iff]
    rw [KiteEdge.edgePair_def] at hp_e
    rcases Sym2.eq_iff.mp hp_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hdisj, hr_prev, hzR⟩
    · exact ⟨hdisj, hzR, hr_prev⟩
  have hadj_H : cd.T₃.H.Adj r_prev z :=
    ⟨e, .inl (.inl he_R), hp_e⟩
  exact (primary_captures_of_mem_support cd.T₃.hp (cd.reachable_s₀ hr_prev)
    (.inr hadj_H) hz_p).imp id fun h ↦ cd.T₃.hle h

/-- With two auxiliary cops moving in lockstep with `T₁.primaryTarget` and `T₂.primaryTarget`,
every dummy crossing vertex `.inr d` on `cd.X.p₃` is guarded by `cd.T₃`. -/
theorem claim_lockstep_tertiary_cop_cycle_case {P : PlanarizedOnePlane G}
    (hK : P.HasAllKiteEdges) {T₁ T₂ : TeamSpec G} {D : CycleDecomp P} {r_ref : V}
    (hcfg : IsCycleConfig P T₁ T₂ D r_ref) (cd : CrosscutData P T₁ T₂ D r_ref)
    {r_prev r : V} (hr_prev : r_prev ∈ robberTerritoryVerts P D.verts r_ref)
    (hadj : G.Adj r_prev r) {c₇ : Fin 7 → V} (hsync₃ : cd.T₃.IsSyncedAt c₇ r_prev)
    {d : P.C} (hd : .inr d ∈ walkVerts cd.X.p₃) (hopp : (P.quad d).IsOpposite r_prev r) :
    CapturesImmediately G c₇ r := by
  have hd_notD : (.inr d : V ⊕ P.C) ∉ D.verts := cd.X.hdisj₃ (.inr d) hd
  have hr_prev_notD : (.inl r_prev : V ⊕ P.C) ∉ D.verts :=
    robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev
  obtain ⟨e_r, hcr_r, hp_er, _⟩ := exists_kiteEdge_of_isOpposite hopp
  by_cases hr_D : (.inl r : V ⊕ P.C) ∈ D.verts
  · rcases hr_D with hr_p₁ | hr_p₂
    · have hdisj₂ : Disjoint e_r.traceVerts (walkVerts D.p₂) := by
        rw [Set.disjoint_left]
        rintro (w | c') hw_tr hwp₂
        · have hw := (e_r.mem_traceVerts_inl_iff w).mp hw_tr
          rw [KiteEdge.edgePair_def] at hp_er
          rcases Sym2.eq_iff.mp hp_er with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hw with rfl | rfl
            · exact hr_prev_notD (.inr (h1 ▸ hwp₂))
            · exact D.disjoint hr_p₁ (h2 ▸ hwp₂)
          · rcases hw with rfl | rfl
            · exact D.disjoint hr_p₁ (h1 ▸ hwp₂)
            · exact hr_prev_notD (.inr (h2 ▸ hwp₂))
        · have hc' : c' = d := Option.some.inj
            (((e_r.mem_traceVerts_inr_iff c').mp hw_tr).symm.trans hcr_r)
          exact hd_notD (.inr (hc' ▸ hwp₂))
      have hguard := hcfg.primary₁_guards_G r_prev hr_prev r hadj e_r hp_er hr_p₁ hdisj₂
        fun d' hd' hopp' ↦ (hd_notD (.inl (P.crossed_edge_unique hopp' hopp ▸ hd'))).elim
      have hc5 : c₇ 5 = retractVert T₁.H T₁.p r_prev := hsync₃.aux5_synced
      exact ⟨5, hc5 ▸ hguard⟩
    · have hdisj₁ : Disjoint e_r.traceVerts (walkVerts D.p₁) := by
        rw [Set.disjoint_left]
        rintro (w | c') hw_tr hwp₁
        · have hw := (e_r.mem_traceVerts_inl_iff w).mp hw_tr
          rw [KiteEdge.edgePair_def] at hp_er
          rcases Sym2.eq_iff.mp hp_er with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hw with rfl | rfl
            · exact hr_prev_notD (.inl (h1 ▸ hwp₁))
            · exact D.disjoint (h2 ▸ hwp₁) hr_p₂
          · rcases hw with rfl | rfl
            · exact D.disjoint (h1 ▸ hwp₁) hr_p₂
            · exact hr_prev_notD (.inl (h2 ▸ hwp₁))
        · have hc' : c' = d := Option.some.inj
            (((e_r.mem_traceVerts_inr_iff c').mp hw_tr).symm.trans hcr_r)
          exact hd_notD (.inl (hc' ▸ hwp₁))
      have hguard := hcfg.primary₂_guards_G r_prev hr_prev r hadj e_r hp_er hr_p₂ hdisj₁
        fun d' hd' hopp' ↦ (hd_notD (.inr (P.crossed_edge_unique hopp' hopp ▸ hd'))).elim
      have hc6 : c₇ 6 = retractVert T₂.H T₂.p r_prev := hsync₃.aux6_synced
      exact ⟨6, hc6 ▸ hguard⟩
  · have hdisj_D : Disjoint e_r.traceVerts D.verts := by
      rw [Set.disjoint_left]
      rintro (w | c') hw_tr hwD
      · have hw := (e_r.mem_traceVerts_inl_iff w).mp hw_tr
        rw [KiteEdge.edgePair_def] at hp_er
        rcases Sym2.eq_iff.mp hp_er with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hw with rfl | rfl
          · exact hr_prev_notD (h1 ▸ hwD)
          · exact hr_D (h2 ▸ hwD)
        · rcases hw with rfl | rfl
          · exact hr_D (h1 ▸ hwD)
          · exact hr_prev_notD (h2 ▸ hwD)
      · have hc' : c' = d := Option.some.inj
          (((e_r.mem_traceVerts_inr_iff c').mp hw_tr).symm.trans hcr_r)
        exact hd_notD (hc' ▸ hwD)
    have hr_R : r ∈ robberTerritoryVerts P D.verts r_ref :=
      mem_robberTerritoryVerts_of_adj P hr_prev ⟨e_r, hdisj_D, hp_er⟩
    have her_R : e_r ∈ robberTerritoryEdges P D.verts r_ref := by
      rw [mem_robberTerritoryEdges_iff]
      rw [KiteEdge.edgePair_def] at hp_er
      rcases Sym2.eq_iff.mp hp_er with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hdisj_D, hr_prev, hr_R⟩
      · exact ⟨hdisj_D, hr_R, hr_prev⟩
    have her_in : e_r ∈ crosscutEdgeSet P D r_ref cd.X.u cd.X.v := .inl (.inl her_R)
    obtain ⟨e_p, hep_in, hcr_p, _, _, hedge_p⟩ :=
      exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P cd.p' (cd.hp₃_sub (.inr d) hd)
    exact guard_dummy_on_liftWalk rfl hsync₃ (cd.reachable_s₀ hr_prev)
      hep_in hcr_p hedge_p her_in hcr_r hp_er hopp
      fun h1 h2 ↦ by
        cases hu_eq : cd.X.u with
        | inl u₀ =>
          have huD : (.inl u₀ : V ⊕ P.C) ∈ D.verts :=
            hu_eq ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.start_mem_support)
          cases hv_eq : cd.X.v with
          | inl v₀ =>
            have hvD : (.inl v₀ : V ⊕ P.C) ∈ D.verts :=
              hv_eq ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.end_mem_support)
            have hs_eq := cd.hs₀_orig u₀ hu_eq
            have ht_eq := cd.ht₀_orig v₀ hv_eq
            have h1' : KiteEdge.crossedOne d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref u₀ ∪
                  adjEdgesOrig P D.verts r_ref v₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h1
            have h2' : KiteEdge.crossedTwo d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref u₀ ∪
                  adjEdgesOrig P D.verts r_ref v₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h2
            by_cases hno : ∃ x y : V, (P.quad d).IsConsecutive x y ∧ cd.T₃.H.Adj x y
            · exact .inl hno
            · have hno' : ¬ ∃ x y : V, (P.quad d).IsConsecutive x y ∧
                  (graphOfEdges P (robberTerritoryEdges P D.verts r_ref ∪
                    adjEdgesOrig P D.verts r_ref u₀ ∪
                    adjEdgesOrig P D.verts r_ref v₀)).Adj x y := by
                rintro ⟨x, y, hcons, hxy⟩
                exact hno ⟨x, y, hcons, graphOfEdges_mono P
                  (by simp [crosscutEdgeSet, hu_eq, hv_eq]) hxy⟩
              have hcons_uv := add_two_vertices_xCrossing_endpoints P hK D.verts hcfg.hr_not
                huD hvD d h1' h2' hno'
              exact .inr (by
                change (P.quad d).IsConsecutive cd.s₀ cd.t₀
                rw [hs_eq, ht_eq]
                exact hcons_uv)
          | inr _ =>
            have h1' : KiteEdge.crossedOne d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref u₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h1
            have h2' : KiteEdge.crossedTwo d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref u₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h2
            obtain ⟨x, y, hcons, hxy⟩ := (hasNoXCrossingIn_iff P _).mp
              (add_vertex_hasNoXCrossing P hK D.verts hcfg.hr_not huD) d h1' h2'
            exact .inl ⟨x, y, hcons, graphOfEdges_mono P
              (by simp [crosscutEdgeSet, hu_eq, hv_eq]) hxy⟩
        | inr _ =>
          cases hv_eq : cd.X.v with
          | inl v₀ =>
            have hvD : (.inl v₀ : V ⊕ P.C) ∈ D.verts :=
              hv_eq ▸ .inl (cd.X.mem_p₁_support_of_mid cd.X.p₁_mid.end_mem_support)
            have h1' : KiteEdge.crossedOne d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref v₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h1
            have h2' : KiteEdge.crossedTwo d ∈
                robberTerritoryEdges P D.verts r_ref ∪ adjEdgesOrig P D.verts r_ref v₀ := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h2
            obtain ⟨x, y, hcons, hxy⟩ := (hasNoXCrossingIn_iff P _).mp
              (add_vertex_hasNoXCrossing P hK D.verts hcfg.hr_not hvD) d h1' h2'
            exact .inl ⟨x, y, hcons, graphOfEdges_mono P
              (by simp [crosscutEdgeSet, hu_eq, hv_eq]) hxy⟩
          | inr _ =>
            have h1' : KiteEdge.crossedOne d ∈ robberTerritoryEdges P D.verts r_ref := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h1
            have h2' : KiteEdge.crossedTwo d ∈ robberTerritoryEdges P D.verts r_ref := by
              simpa [crosscutEdgeSet, hu_eq, hv_eq] using h2
            obtain ⟨x, y, hcons, hxy⟩ := (hasNoXCrossingIn_iff P _).mp
              (robberTerritory_hasNoXCrossing P hK D.verts hcfg.hr_not) d h1' h2'
            exact .inl ⟨x, y, hcons, cd.R_le_H hxy⟩

end CycleCrosscutBuild

end Papers.arxiv_2409_16279

end
