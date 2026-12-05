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

public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.Planarisation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# Multi-Round Planarised Shortest-Path Guarding

Proves the multi-round pursuit-evasion guarding theorems on shortest paths in planarised 1-plane
graphs for Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar
Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), formalized under standard Lean axioms.

## Main declarations

- Multi-round game-level planarisation guarding:
  `PerpetuallyGuards`, `GuardsFrom`, `CanGuardInPlanarized`,
  `CanGuardInPlanarized.isCopWin_of_univ`, `liftGraphWalk`,
  `lemma_five_cops_guard_shortest_path`, `cor_five_cops_guard_shortest_path_inGHat`,
  `cor_five_cops_guard_shortest_path_of_hasAllKiteEdges`,
  `cor_k_add_five_cops_guard_shortest_path`,
  `cor_five_cops_guard_shortest_path_two_boundary`,
  `exists_nontrivial_canGuardInPlanarized_witnessK4`.

## Source correspondence

- `main.tex`, `\label{lem: five cops guard a path}`
  (lines 305–335): `lemma_five_cops_guard_shortest_path`.
- `main.tex`, `\label{cor: main corollary of shortest path}`
  (lines 339–341): `cor_five_cops_guard_shortest_path_inGHat`,
  `cor_five_cops_guard_shortest_path_of_hasAllKiteEdges`.
- `main.tex`, `\label{cor: stationary cops on shortest paths}`
  (lines 348–355): `cor_k_add_five_cops_guard_shortest_path`.
- `main.tex`,
  `\label{cor: five cops guard a path with x-crossings}` (lines 357–363):
  `cor_five_cops_guard_shortest_path_two_boundary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph
open scoped unitInterval

universe u

section MultiRoundPathGuarding

variable {V : Type u} {G : SimpleGraph V}

/-- Perpetual multi-round guarding of a planarisation vertex set `S : Set (V ⊕ P.C)` in an arena
subgraph `I₀` (with cops moving in `G` and special cop `u_star : Fin m`): there is a
round-invariant holding at `(c, r)` under which in every round the cops have a legal move `c₁ → c₁'`
in `G` such that for every uncaptured 1-step robber move `r₁ → r₂` in `I₀`, landing on an
original vertex of `S` puts `u_star` at or `G`-adjacent to `r₂`, traversing opposite endpoints of a
dummy crossing in `S` yields immediate capture in `G`, and the round-invariant is preserved at
`(c₁', r₂)`. -/
def PerpetuallyGuards (P : PlanarizedOnePlane G) (I₀ : SimpleGraph V) (S : Set (V ⊕ P.C))
    {m : ℕ} (u_star : Fin m) (c : Fin m → V) (r : V) : Prop :=
  ∃ Inv : (Fin m → V) → V → Prop,
    Inv c r ∧
    ∀ (c₁ : Fin m → V) (r₁ : V), Inv c₁ r₁ →
      ∃ c₁' : Fin m → V, G.toDigraph.IsLegalCopMove c₁ c₁' ∧
        ∀ r₂ : V, I₀.toDigraph.RobberReachable 1 (Set.range c₁') r₁ r₂ →
          (.inl r₂ ∈ S → r₂ = c₁' u_star ∨ G.Adj (c₁' u_star) r₂) ∧
          ((∃ d : P.C, .inr d ∈ S ∧ (P.quad d).IsOpposite r₁ r₂) →
            CapturesImmediately G c₁' r₂) ∧
          Inv c₁' r₂

theorem perpetuallyGuards_def (P : PlanarizedOnePlane G) (I₀ : SimpleGraph V) (S : Set (V ⊕ P.C))
    {m : ℕ} (u_star : Fin m) (c : Fin m → V) (r : V) :
    PerpetuallyGuards P I₀ S u_star c r =
      (∃ Inv : (Fin m → V) → V → Prop,
        Inv c r ∧
        ∀ (c₁ : Fin m → V) (r₁ : V), Inv c₁ r₁ →
          ∃ c₁' : Fin m → V, G.toDigraph.IsLegalCopMove c₁ c₁' ∧
            ∀ r₂ : V, I₀.toDigraph.RobberReachable 1 (Set.range c₁') r₁ r₂ →
              (.inl r₂ ∈ S → r₂ = c₁' u_star ∨ G.Adj (c₁' u_star) r₂) ∧
              ((∃ d : P.C, .inr d ∈ S ∧ (P.quad d).IsOpposite r₁ r₂) →
                CapturesImmediately G c₁' r₂) ∧
              Inv c₁' r₂) := by
  rfl

@[simp]
theorem perpetuallyGuards_iff {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V} {S : Set (V ⊕ P.C)}
    {m : ℕ} {u_star : Fin m} {c : Fin m → V} {r : V} :
    PerpetuallyGuards P I₀ S u_star c r ↔
      ∃ Inv : (Fin m → V) → V → Prop,
        Inv c r ∧
        ∀ (c₁ : Fin m → V) (r₁ : V), Inv c₁ r₁ →
          ∃ c₁' : Fin m → V, G.toDigraph.IsLegalCopMove c₁ c₁' ∧
            ∀ r₂ : V, I₀.toDigraph.RobberReachable 1 (Set.range c₁') r₁ r₂ →
              (.inl r₂ ∈ S → r₂ = c₁' u_star ∨ G.Adj (c₁' u_star) r₂) ∧
              ((∃ d : P.C, .inr d ∈ S ∧ (P.quad d).IsOpposite r₁ r₂) →
                CapturesImmediately G c₁' r₂) ∧
              Inv c₁' r₂ := by
  rfl

/-- Immediate capture in `G` trivially satisfies `PerpetuallyGuards` since the capturing cop steps
onto the robber's vertex on the cops' turn. -/
theorem PerpetuallyGuards.of_capturesImmediately {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S : Set (V ⊕ P.C)} {m : ℕ} {u_star : Fin m} {c : Fin m → V} {r : V}
    (hcap : CapturesImmediately G c r) :
    PerpetuallyGuards P I₀ S u_star c r := by
  classical
  refine ⟨CapturesImmediately G, hcap, fun c₁ r₁ ⟨i, hi⟩ ↦ ?_⟩
  let c₁' : Fin m → V := Function.update c₁ i r₁
  have hmove : G.toDigraph.IsLegalCopMove c₁ c₁' := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [c₁'] using hi
    · exact .inl (Function.update_of_ne hji r₁ c₁)
  refine ⟨c₁', hmove, fun r₂ hr₂ ↦ ?_⟩
  exact (hr₂.left_notMem ⟨i, Function.update_self i r₁ c₁⟩).elim

/-- Finite-setup multi-round guarding game predicate from initial configuration `(c, r)`: after a
finite number of setup rounds in `G` against a robber moving in `I₀` (with immediate win if the
robber is captured during setup), the cops establish `PerpetuallyGuards P I₀ S u_star`. -/
inductive GuardsFrom (P : PlanarizedOnePlane G) (I₀ : SimpleGraph V) (S : Set (V ⊕ P.C))
    {m : ℕ} (u_star : Fin m) : (Fin m → V) → V → Prop
  | perpetual {c : Fin m → V} {r : V}
      (h : PerpetuallyGuards P I₀ S u_star c r) :
      GuardsFrom P I₀ S u_star c r
  | step {c : Fin m → V} {r : V} (c' : Fin m → V)
      (hmove : G.toDigraph.IsLegalCopMove c c')
      (hnext : ∀ r' : V, I₀.toDigraph.RobberReachable 1 (Set.range c') r r' →
        GuardsFrom P I₀ S u_star c' r') :
      GuardsFrom P I₀ S u_star c r

/-- Full game-level guarding predicate: a team of `m` cops in `G` with special cop `u_star` can
guard `S : Set (V ⊕ P.C)` against a robber moving in `I₀` if there exists an initial cop placement
`c₀ : Fin m → V` from which `GuardsFrom P I₀ S u_star c₀ r₀` holds for every initial robber
position `r₀ : V`. -/
def CanGuardInPlanarized (P : PlanarizedOnePlane G) (I₀ : SimpleGraph V) (S : Set (V ⊕ P.C))
    (m : ℕ) (u_star : Fin m) : Prop :=
  ∃ c₀ : Fin m → V, ∀ r₀ : V, GuardsFrom P I₀ S u_star c₀ r₀

theorem canGuardInPlanarized_def (P : PlanarizedOnePlane G) (I₀ : SimpleGraph V)
    (S : Set (V ⊕ P.C)) (m : ℕ) (u_star : Fin m) :
    CanGuardInPlanarized P I₀ S m u_star =
      (∃ c₀ : Fin m → V, ∀ r₀ : V, GuardsFrom P I₀ S u_star c₀ r₀) := by
  rfl

@[simp]
theorem canGuardInPlanarized_iff {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S : Set (V ⊕ P.C)} {m : ℕ} {u_star : Fin m} :
    CanGuardInPlanarized P I₀ S m u_star ↔
      ∃ c₀ : Fin m → V, ∀ r₀ : V, GuardsFrom P I₀ S u_star c₀ r₀ := by
  rfl

/-- Antitonicity of `PerpetuallyGuards` in the guarded set `S`. -/
theorem PerpetuallyGuards.anti_set {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S₁ S₂ : Set (V ⊕ P.C)} (hS : S₁ ⊆ S₂) {m : ℕ} {u_star : Fin m} {c : Fin m → V} {r : V}
    (h : PerpetuallyGuards P I₀ S₂ u_star c r) :
    PerpetuallyGuards P I₀ S₁ u_star c r := by
  rw [perpetuallyGuards_iff] at h ⊢
  obtain ⟨Inv, h0, hstep⟩ := h
  refine ⟨Inv, h0, fun c₁ r₁ hI ↦ ?_⟩
  obtain ⟨c₁', hmove, hnext⟩ := hstep c₁ r₁ hI
  refine ⟨c₁', hmove, fun r₂ hr₂ ↦ ?_⟩
  obtain ⟨hv, hd, hI'⟩ := hnext r₂ hr₂
  exact ⟨fun hx ↦ hv (hS hx), fun ⟨d, hdS, hopp⟩ ↦ hd ⟨d, hS hdS, hopp⟩, hI'⟩

/-- Antitonicity of `GuardsFrom` in the guarded set `S`. -/
theorem GuardsFrom.anti_set {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S₁ S₂ : Set (V ⊕ P.C)} (hS : S₁ ⊆ S₂) {m : ℕ} {u_star : Fin m} {c : Fin m → V} {r : V}
    (h : GuardsFrom P I₀ S₂ u_star c r) :
    GuardsFrom P I₀ S₁ u_star c r := by
  induction h with
  | perpetual hp => exact .perpetual (hp.anti_set hS)
  | step c' hmove _ ih => exact .step c' hmove fun r' hr' ↦ ih r' hr'

/-- Antitonicity of `CanGuardInPlanarized` in the guarded set `S`. -/
theorem CanGuardInPlanarized.anti_set {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S₁ S₂ : Set (V ⊕ P.C)} (hS : S₁ ⊆ S₂) {m : ℕ} {u_star : Fin m}
    (h : CanGuardInPlanarized P I₀ S₂ m u_star) :
    CanGuardInPlanarized P I₀ S₁ m u_star := by
  rw [canGuardInPlanarized_iff] at h ⊢
  obtain ⟨c₀, hc₀⟩ := h
  exact ⟨c₀, fun r₀ ↦ (hc₀ r₀).anti_set hS⟩

private lemma perpetuallyGuards_equiv {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S : Set (V ⊕ P.C)} {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) {u_star : Fin m₁}
    {c : Fin m₁ → V} {r : V} (h : PerpetuallyGuards P I₀ S u_star c r) :
    PerpetuallyGuards P I₀ S (e u_star) (c ∘ e.symm) r := by
  rw [perpetuallyGuards_iff] at h ⊢
  obtain ⟨Inv, h0, hstep⟩ := h
  refine ⟨fun d x ↦ Inv (d ∘ e) x, by simpa [Function.comp_def] using h0, fun d₁ r₁ hI ↦ ?_⟩
  obtain ⟨c₁', hmove, hnext⟩ := hstep (d₁ ∘ e) r₁ hI
  refine ⟨c₁' ∘ e.symm, fun j ↦ by simpa using hmove (e.symm j), fun r₂ hr₂ ↦ ?_⟩
  have hrange : Set.range (c₁' ∘ e.symm) = Set.range c₁' := e.symm.surjective.range_comp c₁'
  rw [hrange] at hr₂
  obtain ⟨hv, hd, hI'⟩ := hnext r₂ hr₂
  refine ⟨fun hx ↦ by simpa using hv hx,
    fun hcross ↦ let ⟨i, hi⟩ := hd hcross; ⟨e i, by simpa using hi⟩,
    by simpa [Function.comp_def] using hI'⟩

private lemma guardsFrom_equiv {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S : Set (V ⊕ P.C)} {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) {u_star : Fin m₁}
    {c : Fin m₁ → V} {r : V} (h : GuardsFrom P I₀ S u_star c r) :
    GuardsFrom P I₀ S (e u_star) (c ∘ e.symm) r := by
  induction h with
  | perpetual hp => exact .perpetual (perpetuallyGuards_equiv e hp)
  | step c' hmove _ ih =>
    refine .step (c' ∘ e.symm) (fun j ↦ hmove (e.symm j)) fun r' hr' ↦ ih r' ?_
    rwa [e.symm.surjective.range_comp c'] at hr'

private lemma canGuardInPlanarized_equiv {P : PlanarizedOnePlane G} {I₀ : SimpleGraph V}
    {S : Set (V ⊕ P.C)} {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) {u_star : Fin m₁}
    (h : CanGuardInPlanarized P I₀ S m₁ u_star) :
    CanGuardInPlanarized P I₀ S m₂ (e u_star) := by
  rw [canGuardInPlanarized_iff] at h ⊢
  obtain ⟨c₀, hc₀⟩ := h
  exact ⟨c₀ ∘ e.symm, fun r₀ ↦ guardsFrom_equiv e (hc₀ r₀)⟩

/-- Game-theoretic soundness of `CanGuardInPlanarized`: guarding `Set.univ` in `G` implies that `G`
is `m`-cop-win at speed `1`. -/
theorem CanGuardInPlanarized.isCopWin_of_univ {P : PlanarizedOnePlane G} {m : ℕ} {u_star : Fin m}
    (h : CanGuardInPlanarized P G Set.univ m u_star) :
    G.toDigraph.IsCopWin 1 m := by
  rw [canGuardInPlanarized_iff] at h
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀, fun r₀ ↦ ?_⟩
  have hconv : ∀ {c : Fin m → V} {r : V}, GuardsFrom P G Set.univ u_star c r →
      G.toDigraph.CopCapturesFrom 1 c r := by
    intro c r hg
    induction hg with
    | perpetual hp =>
      rw [perpetuallyGuards_iff] at hp
      obtain ⟨Inv, h0, hstep⟩ := hp
      obtain ⟨c₁', hmove, hnext⟩ := hstep _ _ h0
      refine .step c₁' hmove fun r₂ hr₂ ↦ ?_
      have hcap : r₂ = c₁' u_star ∨ G.Adj (c₁' u_star) r₂ := (hnext r₂ hr₂).1 trivial
      exact copCapturesFrom_of_capturesImmediately ⟨u_star, hcap⟩
    | step c' hmove _ ih =>
      exact .step c' hmove ih
  exact hconv (hc₀ r₀)

/-- Lift a walk `p : G.Walk u v` in `G` to its subdrawing walk in `P.pGraph` by viewing `G` via
`graphOfEdges_univ P`. -/
noncomputable def liftGraphWalk (P : PlanarizedOnePlane G) {u v : V} (p : G.Walk u v) :
    P.pGraph.Walk (.inl u) (.inl v) :=
  liftWalk P (p.map (SimpleGraph.Hom.ofLE (graphOfEdges_univ P).ge))

theorem liftGraphWalk_def (P : PlanarizedOnePlane G) {u v : V} (p : G.Walk u v) :
    liftGraphWalk P p = liftWalk P (p.map (SimpleGraph.Hom.ofLE (graphOfEdges_univ P).ge)) := by
  rfl

/-- An original vertex `.inl z` belongs to `(liftGraphWalk P p).support` iff `z ∈ p.support`. -/
@[simp]
theorem inl_mem_liftGraphWalk_support_iff (P : PlanarizedOnePlane G) {u v : V}
    (p : G.Walk u v) (z : V) :
    .inl z ∈ (liftGraphWalk P p).support ↔ z ∈ p.support := by
  rw [liftGraphWalk_def, inl_mem_liftWalk_support_iff]
  simp

/-- Every dummy vertex `.inr c` in `(liftGraphWalk P p).support` arises from an edge of `p` forming
an opposite pair of `P.quad c`. -/
theorem exists_isOpposite_of_inr_mem_liftGraphWalk_support (P : PlanarizedOnePlane G) {u v : V}
    (p : G.Walk u v) {c : P.C} (hc : .inr c ∈ (liftGraphWalk P p).support) :
    ∃ a b : V, s(a, b) ∈ p.edges ∧ (P.quad c).IsOpposite a b := by
  rw [liftGraphWalk_def] at hc
  obtain ⟨e, -, hcross, -, -, hedge⟩ := exists_crossed_edge_of_inr_mem_liftWalk_support P _ hc
  have hedge_p : e.edgePair ∈ p.edges := by
    simpa [SimpleGraph.Walk.edges_map] using hedge
  cases e with
  | uncrossed => simp at hcross
  | crossedOne c' =>
    simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcross
    subst hcross
    exact ⟨(P.quad c').u₁, (P.quad c').v₁, hedge_p, Or.inl ⟨rfl, rfl⟩⟩
  | crossedTwo c' =>
    simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcross
    subst hcross
    exact ⟨(P.quad c').u₂, (P.quad c').v₂, hedge_p, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

private def stepTowardIdx (idx goal : ℕ) : ℕ :=
  if idx < goal then idx + 1 else if goal < idx then idx - 1 else idx

private lemma stepTowardIdx_step (idx goal : ℕ) :
    idx ≤ stepTowardIdx idx goal + 1 ∧ stepTowardIdx idx goal ≤ idx + 1 := by
  simp only [stepTowardIdx]
  split_ifs <;> omega

private lemma stepTowardIdx_le_max (idx goal bound : ℕ) (hidx : idx ≤ bound)
    (hgoal : goal ≤ bound) :
    stepTowardIdx idx goal ≤ bound := by
  simp only [stepTowardIdx]
  split_ifs <;> omega

private lemma stepTowardIdx_eq_of_close {idx goal : ℕ} (h : idx ≤ goal + 1 ∧ goal ≤ idx + 1) :
    stepTowardIdx idx goal = goal := by
  simp only [stepTowardIdx]
  split_ifs <;> omega

private lemma reachable_of_mem_support {H : SimpleGraph V} {u v z : V} (p : H.Walk u v)
    (hz : z ∈ p.support) :
    H.Reachable u z := by
  obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  exact (p.take i).reachable

private lemma unreachable_consecutive_contra {H : SimpleGraph V} {u v : V} (p : H.Walk u v)
    {q : CrossingQuad V} {a b r₁ r₂ x y : V}
    (hnot_r₁ : ¬ H.Reachable u r₁) (hab : s(a, b) ∈ p.edges) (hopp_p : q.IsOpposite a b)
    (hadj_r : H.Adj r₁ r₂) (hopp_r : q.IsOpposite r₁ r₂)
    (hcons : q.IsConsecutive x y) (hxy : H.Adj x y) : False := by
  have ha_reach : H.Reachable u a :=
    reachable_of_mem_support p (Walk.fst_mem_support_of_mem_edges p hab)
  have hb_reach : H.Reachable u b :=
    reachable_of_mem_support p (Walk.snd_mem_support_of_mem_edges p hab)
  by_cases heq_e : s(r₁, r₂) = s(a, b)
  · rcases Sym2.eq_iff.mp heq_e with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [hnot_r₁ ha_reach, hnot_r₁ hb_reach]
  · have hsplit : ((x = r₁ ∨ x = r₂) ∧ (y = a ∨ y = b)) ∨
        ((y = r₁ ∨ y = r₂) ∧ (x = a ∨ x = b)) := by
      rcases hopp_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hopp_r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | exact (heq_e rfl).elim
        | exact (heq_e Sym2.eq_swap).elim
        | (rcases hcons with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> tauto)
    rcases hsplit with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
    · exact hnot_r₁ (ha_reach.trans hxy.symm.reachable)
    · exact hnot_r₁ (hb_reach.trans hxy.symm.reachable)
    · exact hnot_r₁ ((ha_reach.trans hxy.symm.reachable).trans hadj_r.symm.reachable)
    · exact hnot_r₁ ((hb_reach.trans hxy.symm.reachable).trans hadj_r.symm.reachable)
    · exact hnot_r₁ (ha_reach.trans hxy.reachable)
    · exact hnot_r₁ (hb_reach.trans hxy.reachable)
    · exact hnot_r₁ ((ha_reach.trans hxy.reachable).trans hadj_r.symm.reachable)
    · exact hnot_r₁ ((hb_reach.trans hxy.reachable).trans hadj_r.symm.reachable)

/-- Master multi-round shortest-path guarding engine with `5 + k` cops (`5` window cops tracking `p`
plus `k` stationary cops at `stat : Fin k → V`). -/
private theorem canGuardInPlanarized_shortest_path_engine (P : PlanarizedOnePlane G)
    {I₀ : SimpleGraph V} (hle : I₀ ≤ G) {u v : V} {p : I₀.Walk u v} (hp : IsShortestPath I₀ p)
    {S : Set (V ⊕ P.C)} {k : ℕ} (stat : Fin k → V)
    (hS_orig : ∀ z : V, .inl z ∈ S → z ∈ p.support)
    (hS_dummy : ∀ d : P.C, .inr d ∈ S → ∃ a b : V, s(a, b) ∈ p.edges ∧ (P.quad d).IsOpposite a b)
    (hcross_reach : ∀ (d : P.C), .inr d ∈ S → ∀ (a b r₁ r₂ : V),
      I₀.Reachable u r₁ → s(a, b) ∈ p.edges → (P.quad d).IsOpposite a b →
      I₀.Adj r₁ r₂ → (P.quad d).IsOpposite r₁ r₂ → s(a, b) ≠ s(r₁, r₂) →
      HasConsecutiveEdge I₀ (P.quad d).edgePair ∨ (P.quad d).IsConsecutive u v ∨
        ∃ m : Fin k, (P.quad d).IsConsecutive a (stat m))
    (hcross_unreach : ∀ (d : P.C), .inr d ∈ S → ∀ (a b r₁ r₂ : V),
      ¬ I₀.Reachable u r₁ → s(a, b) ∈ p.edges → (P.quad d).IsOpposite a b →
      I₀.Adj r₁ r₂ → (P.quad d).IsOpposite r₁ r₂ →
      ∃ m : Fin k, r₁ = stat m ∨ r₂ = stat m) :
    CanGuardInPlanarized P I₀ S (5 + k) (Fin.castAdd k ⟨2, by decide⟩) := by
  classical
  let u_star : Fin (5 + k) := Fin.castAdd k ⟨2, by decide⟩
  let c₀ : Fin (5 + k) → V := Fin.addCases (pathWindowPos p 0) stat
  rw [canGuardInPlanarized_iff]
  refine ⟨c₀, fun r₀ ↦ ?_⟩
  by_cases hreach₀ : I₀.Reachable u r₀
  · -- Reachable component: catch up along `p` in at most `p.length + 1` rounds, then perpetuate.
    let Inv₀ : (Fin (5 + k) → V) → V → Prop := fun c₁ r₁ ↦
      ∃ r_prev : V, I₀.Reachable u r_prev ∧ (r₁ = r_prev ∨ I₀.Adj r_prev r₁) ∧
        c₁ = Fin.addCases (pathWindowPos p (retractIdx I₀ p r_prev)) stat ∧
        I₀.Reachable u r₁ ∧ r₁ ∉ p.support ∧ ∀ z ∈ p.support, ¬ I₀.Adj r₁ z
    have hperp_of_inv₀ : ∀ {c₁ : Fin (5 + k) → V} {r₁ : V}, Inv₀ c₁ r₁ →
        PerpetuallyGuards P I₀ S u_star c₁ r₁ := by
      intro c₁ r₁ hInv₀
      rw [perpetuallyGuards_iff]
      refine ⟨fun d x ↦ CapturesImmediately G d x ∨ Inv₀ d x, Or.inr hInv₀,
        fun d₁ x₁ hstate ↦ ?_⟩
      rcases hstate with ⟨i, hi⟩ | ⟨r_prev, hr_prev, hstep_prev, rfl, hx₁, hx₁_not, hx₁_noadj⟩
      · let d₁' : Fin (5 + k) → V := Function.update d₁ i x₁
        have hmove : G.toDigraph.IsLegalCopMove d₁ d₁' := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa [d₁'] using hi
          · exact .inl (Function.update_of_ne hji x₁ d₁)
        exact ⟨d₁', hmove, fun x₂ hx₂ ↦
          (hx₂.left_notMem ⟨i, Function.update_self i x₁ d₁⟩).elim⟩
      · let c5' : Fin 5 → V := pathWindowPos p (retractIdx I₀ p x₁)
        let d₁' : Fin (5 + k) → V := Fin.addCases c5' stat
        have hstep_idx : retractIdx I₀ p r_prev ≤ retractIdx I₀ p x₁ + 1 ∧
            retractIdx I₀ p x₁ ≤ retractIdx I₀ p r_prev + 1 := by
          rcases hstep_prev with rfl | hadj
          · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
          · exact retractIdx_adj_step hr_prev hadj
        have hmove : G.toDigraph.IsLegalCopMove
            (Fin.addCases (pathWindowPos p (retractIdx I₀ p r_prev)) stat) d₁' := fun j ↦ by
          refine Fin.addCases (fun slot ↦ ?_) (fun m ↦ ?_) j
          · simp only [d₁', c5', Fin.addCases_left]
            exact (pathWindowPos_step_legal p hstep_idx slot).imp id fun h ↦ hle h
          · simp [d₁']
        refine ⟨d₁', hmove, fun x₂ hx₂ ↦ ?_⟩
        obtain ⟨hx₁_not_c, -, hstep₂⟩ := robberReachable_one_iff.mp hx₂
        have hx₂_reach : I₀.Reachable u x₂ := by
          rcases hstep₂ with rfl | hadj
          · exact hx₁
          · exact hx₁.trans hadj.reachable
        have hlift5 : CapturesImmediately G c5' x₂ → CapturesImmediately G d₁' x₂ :=
          fun ⟨slot, hslot⟩ ↦ ⟨Fin.castAdd k slot, by simpa [d₁'] using hslot⟩
        have hv : .inl x₂ ∈ S → x₂ = d₁' u_star ∨ G.Adj (d₁' u_star) x₂ := fun hxS ↦ by
          have hcap_v := lemma_five_cops_guard_path_vertex hle hp hx₁ rfl hstep₂ (hS_orig x₂ hxS)
          dsimp only [d₁', u_star, c5']
          rw [Fin.addCases_left]
          exact hcap_v
        have hd : (∃ d : P.C, .inr d ∈ S ∧ (P.quad d).IsOpposite x₁ x₂) →
            CapturesImmediately G d₁' x₂ := by
          rintro ⟨d, hdS, hopp_r⟩
          have hadj_r : I₀.Adj x₁ x₂ := hstep₂.resolve_left hopp_r.ne.symm
          obtain ⟨a, b, hab, hopp_p⟩ := hS_dummy d hdS
          by_cases hr₂_supp : x₂ ∈ p.support
          · exact hlift5 ⟨⟨2, by decide⟩,
              lemma_five_cops_guard_path_vertex hle hp hx₁ rfl hstep₂ hr₂_supp⟩
          · have hne_e : s(a, b) ≠ s(x₁, x₂) := fun heq ↦ hr₂_supp <| by
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact Walk.snd_mem_support_of_mem_edges p hab
              · exact Walk.fst_mem_support_of_mem_edges p hab
            rcases hcross_reach d hdS a b x₁ x₂ hx₁ hab hopp_p hadj_r hopp_r hne_e with
              hcons_I | hcons_uv | ⟨m, hm_cons⟩
            · exact hlift5 (lemma_five_cops_guard_path_crossing hle hp hx₁ rfl hx₁_noadj hadj_r
                hab hopp_p hopp_r (((P.quad d).hasConsecutiveEdge_iff I₀).mp hcons_I))
            · exact hlift5 (obs_guarding_crossing_point_capture hcons_uv hopp_r
                (fun h ↦ hx₁_not (h ▸ p.start_mem_support))
                (fun h ↦ hx₁_not (h ▸ p.end_mem_support))
                (fun h ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hx₁ rfl hstep₂
                  (h ▸ p.start_mem_support)⟩)
                (fun h ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp hx₁ rfl hstep₂
                  (h ▸ p.end_mem_support)⟩))
            · have ha_supp : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hab
              rcases (P.quad d).mem_pair_of_isConsecutive_of_isOpposite hm_cons hopp_r with
                (h1 | h2) | (h3 | h4)
              · exact (hx₁_not (h1 ▸ ha_supp)).elim
              · exact (hx₁_not_c ⟨Fin.natAdd 5 m, by simp [d₁', h2]⟩).elim
              · exact hlift5 ⟨⟨2, by decide⟩,
                  lemma_five_cops_guard_path_vertex hle hp hx₁ rfl hstep₂ (h3 ▸ ha_supp)⟩
              · exact ⟨Fin.natAdd 5 m, .inl (by simp [d₁', h4])⟩
        refine ⟨hv, hd, ?_⟩
        by_cases hcap' : CapturesImmediately G d₁' x₂
        · exact Or.inl hcap'
        · have hnocap5 : ¬ CapturesImmediately G c5' x₂ := fun h5 ↦ hcap' (hlift5 h5)
          obtain ⟨hx₂_not, hx₂_noadj⟩ :=
            lemma_five_cops_guard_path_next_invariant hle hp hx₁ rfl hstep₂ hnocap5
          exact Or.inr ⟨x₁, hx₁, hstep₂, rfl, hx₂_reach, hx₂_not, hx₂_noadj⟩
    -- Catch-up phase over `M := p.length + 1` rounds.
    let M : ℕ := p.length + 1
    have hcatchup : ∀ (rem m : ℕ), m + rem = M →
        ∀ (t : ℕ) (r : V), t ≤ p.length → I₀.Reachable u r →
          ((m = 0 ∧ t = 0) ∨
            (∃ r_prev : V, I₀.Reachable u r_prev ∧ (r = r_prev ∨ I₀.Adj r_prev r) ∧
              (t = retractIdx I₀ p r_prev ∨ (m ≤ t ∧ t ≤ retractIdx I₀ p r)))) →
          GuardsFrom P I₀ S u_star (Fin.addCases (pathWindowPos p t) stat) r := by
      intro rem
      induction rem with
      | zero =>
        intro m hm t r ht hr hmode
        rcases hmode with ⟨rfl, _⟩ | ⟨r_prev, hr_prev, hstep_prev, hsync_or⟩
        · omega
        · rcases hsync_or with rfl | ⟨hge, _⟩
          · let c_now : Fin (5 + k) → V :=
              Fin.addCases (pathWindowPos p (retractIdx I₀ p r_prev)) stat
            by_cases hcap : CapturesImmediately G c_now r
            · exact .perpetual (.of_capturesImmediately hcap)
            · have hnocap5 : ¬ CapturesImmediately G
                  (pathWindowPos p (retractIdx I₀ p r_prev)) r :=
                fun ⟨slot, hslot⟩ ↦ hcap ⟨Fin.castAdd k slot, by simpa [c_now] using hslot⟩
              obtain ⟨hr_not, hr_noadj⟩ :=
                lemma_five_cops_guard_path_next_invariant hle hp hr_prev rfl hstep_prev hnocap5
              exact .perpetual (hperp_of_inv₀ ⟨r_prev, hr_prev, hstep_prev, rfl, hr, hr_not,
                hr_noadj⟩)
          · omega
      | succ rem ih =>
        intro m hm t r ht hr hmode
        let t' : ℕ := stepTowardIdx t (retractIdx I₀ p r)
        have ht' : t' ≤ p.length :=
          stepTowardIdx_le_max t (retractIdx I₀ p r) p.length ht (retractIdx_le_length I₀ p r)
        let c' : Fin (5 + k) → V := Fin.addCases (pathWindowPos p t') stat
        have hmove : G.toDigraph.IsLegalCopMove (Fin.addCases (pathWindowPos p t) stat) c' :=
          fun j ↦ Fin.addCases
            (fun slot ↦ by
              simp only [c', Fin.addCases_left]
              exact (pathWindowPos_step_legal p (stepTowardIdx_step t (retractIdx I₀ p r))
                slot).imp id fun h ↦ hle h)
            (fun idx_s ↦ by simp [c']) j
        refine .step c' hmove fun r' hr' ↦ ?_
        obtain ⟨-, -, hstep'⟩ := robberReachable_one_iff.mp hr'
        have hr'_reach : I₀.Reachable u r' := by
          rcases hstep' with rfl | hadj
          · exact hr
          · exact hr.trans hadj.reachable
        refine ih (m + 1) (by omega) t' r' ht' hr'_reach (.inr ⟨r, hr, hstep', ?_⟩)
        by_cases heq_t : t' = retractIdx I₀ p r
        · exact Or.inl heq_t
        · right
          have hlt : m ≤ t ∧ t < retractIdx I₀ p r := by
            rcases hmode with ⟨rfl, rfl⟩ | ⟨r_prev, hr_prev, hstep_prev, hsync_or⟩
            · refine ⟨le_rfl, ?_⟩
              by_contra hnotlt
              have h0 : retractIdx I₀ p r = 0 := by omega
              exact heq_t (by simp [t', stepTowardIdx, h0])
            · rcases hsync_or with rfl | ⟨hge, hle_r⟩
              · have hclose : retractIdx I₀ p r_prev ≤ retractIdx I₀ p r + 1 ∧
                    retractIdx I₀ p r ≤ retractIdx I₀ p r_prev + 1 := by
                  rcases hstep_prev with rfl | hadj
                  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
                  · exact retractIdx_adj_step hr_prev hadj
                exact (heq_t (stepTowardIdx_eq_of_close hclose)).elim
              · refine ⟨hge, ?_⟩
                by_contra hnotlt
                have heq0 : t = retractIdx I₀ p r := by omega
                exact heq_t (by simp [t', stepTowardIdx, heq0])
          have ht'_eq : t' = t + 1 := by simp [t', stepTowardIdx, hlt.2]
          have hgap : t + 2 ≤ retractIdx I₀ p r := by
            by_contra hle1
            have heq1 : retractIdx I₀ p r = t + 1 := by omega
            exact heq_t (ht'_eq.trans heq1.symm)
          have hstep_rr' : retractIdx I₀ p r ≤ retractIdx I₀ p r' + 1 := by
            rcases hstep' with rfl | hadj
            · exact Nat.le_succ _
            · exact (retractIdx_adj_step hr hadj).1
          omega
    exact hcatchup M 0 (Nat.zero_add M) 0 r₀ (Nat.zero_le _) hreach₀ (Or.inl ⟨rfl, rfl⟩)
  · -- Unreachable component: `c₀` already perpetually guards `S` with 0 setup rounds.
    refine .perpetual ?_
    rw [perpetuallyGuards_iff]
    refine ⟨fun c₁ r₁ ↦ c₁ = c₀ ∧ ¬ I₀.Reachable u r₁, ⟨rfl, hreach₀⟩, ?_⟩
    rintro _ r₁ ⟨rfl, hnot_r₁⟩
    refine ⟨c₀, G.toDigraph.isLegalCopMove_iff.mpr fun _ ↦ .inl rfl, fun r₂ hr₂ ↦ ?_⟩
    obtain ⟨hr₁_not_c, hr₂_not_c, hstep₂⟩ := robberReachable_one_iff.mp hr₂
    have hnot_r₂ : ¬ I₀.Reachable u r₂ := fun hr₂_reach ↦ hnot_r₁ <| by
      rcases hstep₂ with rfl | hadj
      · exact hr₂_reach
      · exact hr₂_reach.trans hadj.symm.reachable
    refine ⟨fun hxS ↦ (hnot_r₂ (reachable_of_mem_support p (hS_orig r₂ hxS))).elim, ?_,
      ⟨rfl, hnot_r₂⟩⟩
    rintro ⟨d, hdS, hopp_r⟩
    have hadj_r : I₀.Adj r₁ r₂ := hstep₂.resolve_left hopp_r.ne.symm
    obtain ⟨a, b, hab, hopp_p⟩ := hS_dummy d hdS
    obtain ⟨m, hm⟩ := hcross_unreach d hdS a b r₁ r₂ hnot_r₁ hab hopp_p hadj_r hopp_r
    rcases hm with rfl | rfl
    · exact (hr₁_not_c ⟨Fin.natAdd 5 m, by simp [c₀]⟩).elim
    · exact (hr₂_not_c ⟨Fin.natAdd 5 m, by simp [c₀]⟩).elim

/-- On any 1-planar drawing of `G` and any shortest path `p` of `G`, a team of `5` cops with
special cop `2` guards the set `Q` of all $G$-vertices of $P^\times$ together with all dummy
crossing vertices of $P^\times$ that are not $\times$-crossings in `(G, ν, γ)`. -/
theorem lemma_five_cops_guard_shortest_path {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : IsOnePlanarDrawing G ν γ) {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) :
    CanGuardInPlanarized (planarizedOfDrawing hD) G
      {x | x ∈ (liftGraphWalk (planarizedOfDrawing hD) p).support ∧
        ∀ c, x = .inr c → ¬ IsXCrossing G ν γ c.1}
      5 ⟨2, by decide⟩ := by
  let P₀ := planarizedOfDrawing hD
  refine canGuardInPlanarized_shortest_path_engine P₀ le_rfl hp Fin.elim0
    (fun z hz ↦ (inl_mem_liftGraphWalk_support_iff P₀ p z).mp hz.1)
    (fun d hd ↦ exists_isOpposite_of_inr_mem_liftGraphWalk_support P₀ p hd.1)
    (fun d hd _ _ _ _ _ _ _ _ _ _ ↦ ?_)
    (fun d hd a b r₁ r₂ hnot_r₁ hab hopp_p hadj_r hopp_r ↦ ?_)
  · obtain ⟨x, y, hcons, hxy⟩ :=
      (not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing hD d).mp (hd.2 d rfl)
    exact Or.inl (((P₀.quad d).hasConsecutiveEdge_iff G).mpr ⟨x, y, hcons, hxy⟩)
  · exfalso
    obtain ⟨x, y, hcons, hxy⟩ :=
      (not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing hD d).mp (hd.2 d rfl)
    exact unreachable_consecutive_contra p hnot_r₁ hab hopp_p hadj_r hopp_r hcons hxy

/-- On any $\times$-crossing-free 1-planar drawing of `G` and any shortest path `p` of `G`, a team
of `5` cops with special cop `2` guards all of $P^\times$ in `G`. -/
theorem cor_five_cops_guard_shortest_path_inGHat {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : IsXCrossingFreeOnePlanarDrawing G ν γ) {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) :
    CanGuardInPlanarized (planarizedOfDrawing hD.1) G
      {x | x ∈ (liftGraphWalk (planarizedOfDrawing hD.1) p).support}
      5 ⟨2, by decide⟩ := by
  refine (lemma_five_cops_guard_shortest_path hD.1 hp).anti_set ?_
  exact fun _ hx ↦ ⟨hx, fun c _ ↦ hD.2 c.1⟩

/-- On any planarised 1-plane graph `P : PlanarizedOnePlane G` satisfying `P.HasAllKiteEdges` and
any shortest path `p` of `G`, a team of `5` cops with special cop `2` guards all of $P^\times$ in
`G`. -/
theorem cor_five_cops_guard_shortest_path_of_hasAllKiteEdges (P : PlanarizedOnePlane G)
    (hK : P.HasAllKiteEdges) {u v : V} {p : G.Walk u v} (hp : IsShortestPath G p) :
    CanGuardInPlanarized P G {x | x ∈ (liftGraphWalk P p).support} 5 ⟨2, by decide⟩ := by
  refine canGuardInPlanarized_shortest_path_engine P le_rfl hp Fin.elim0
    (fun z hz ↦ (inl_mem_liftGraphWalk_support_iff P p z).mp hz)
    (fun d hd ↦ exists_isOpposite_of_inr_mem_liftGraphWalk_support P p hd)
    (fun d _ _ _ _ _ _ _ _ _ _ _ ↦ Or.inl (hK d).hasConsecutiveEdge)
    (fun d _ a b r₁ r₂ hnot_r₁ hab hopp_p hadj_r hopp_r ↦ ?_)
  exfalso
  obtain ⟨x, y, hcons, hxy_p⟩ := hK d
  exact unreachable_consecutive_contra p hnot_r₁ hab hopp_p hadj_r hopp_r hcons
    (P.orig_adj_imp hxy_p)

/-- On any 1-planar drawing of `G` and any shortest path `p` of `G` in which at most `k` edges of
`p` participate in $\times$-crossings of `(G, ν, γ)`, a team of `k + 5` cops with special cop `2`
guards all of $P^\times$ in `G`. -/
theorem cor_k_add_five_cops_guard_shortest_path {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)}
    (hD : IsOnePlanarDrawing G ν γ) {u v : V} {p : G.Walk u v}
    (hp : IsShortestPath G p) {k : ℕ}
    (hk : {e : Sym2 V | e ∈ p.edges ∧ ∃ e' : Sym2 V, IsXCrossing G ν γ s(e, e')}.ncard ≤ k) :
    CanGuardInPlanarized (planarizedOfDrawing hD) G
      {x | x ∈ (liftGraphWalk (planarizedOfDrawing hD) p).support}
      (k + 5) ⟨2, by omega⟩ := by
  classical
  let P₀ := planarizedOfDrawing hD
  let Xp : Set (Sym2 V) := {e : Sym2 V | e ∈ p.edges ∧ ∃ e' : Sym2 V, IsXCrossing G ν γ s(e, e')}
  have hXp_fin : Xp.Finite := p.edges.finite_toSet.subset fun _ h ↦ h.1
  have : Finite ↥Xp := hXp_fin.to_subtype
  let m₀ : ℕ := Xp.ncard
  have hm₀_le : m₀ ≤ k := hk
  let φ : Fin m₀ ≃ ↥Xp := (Finite.equivFinOfCardEq (by simp [m₀, Set.ncard_def])).symm
  -- For each edge `e ∈ Xp`, select a consecutive endpoint at its unique crossing in `P₀`.
  let stat₀ : Fin m₀ → V := fun i ↦
    let e := (φ i).1
    let e' := (φ i).2.2.choose
    let hX := (φ i).2.2.choose_spec
    let c_i : P₀.C := ⟨s(e, e'), hX.1⟩
    if e = s((P₀.quad c_i).u₁, (P₀.quad c_i).v₁) then (P₀.quad c_i).u₂ else (P₀.quad c_i).u₁
  let stat : Fin k → V := fun j ↦
    if hj : j.1 < m₀ then stat₀ ⟨j.1, hj⟩ else u
  have hstat_spec : ∀ {d : P₀.C} {a b : V}, s(a, b) ∈ p.edges →
      (P₀.quad d).IsOpposite a b → ¬ HasConsecutiveEdge G (P₀.quad d).edgePair →
      ∃ j : Fin k,
        ((s(a, b) = s((P₀.quad d).u₁, (P₀.quad d).v₁) ∧ stat j = (P₀.quad d).u₂) ∨
         (s(a, b) = s((P₀.quad d).u₂, (P₀.quad d).v₂) ∧ stat j = (P₀.quad d).u₁)) := by
    intro d a b hab hopp_p hno_cons
    have hX_d : IsXCrossing G ν γ d.1 := by
      rw [isXCrossing_iff, ← planarizedOfDrawing_quad_edgePair hD d]
      exact ⟨by rw [planarizedOfDrawing_quad_edgePair hD d]; exact d.2, hno_cons⟩
    have hex_other : ∃ e' : Sym2 V, d.1 = s(s(a, b), e') := by
      rw [← planarizedOfDrawing_quad_edgePair hD d, CrossingQuad.edgePair_def]
      rcases ((P₀.quad d).isOpposite_iff_mk_eq a b).mp hopp_p with h1 | h2
      · exact ⟨s((P₀.quad d).u₂, (P₀.quad d).v₂), by rw [h1]⟩
      · exact ⟨s((P₀.quad d).u₁, (P₀.quad d).v₁), by rw [h2, Sym2.eq_swap]⟩
    obtain ⟨e_other, hd_eq⟩ := hex_other
    have hmem_Xp : s(a, b) ∈ Xp := ⟨hab, e_other, hd_eq ▸ hX_d⟩
    let i : Fin m₀ := φ.symm ⟨s(a, b), hmem_Xp⟩
    let j : Fin k := ⟨i.1, i.2.trans_le hm₀_le⟩
    have hφi : (φ i).1 = s(a, b) := by simp [i]
    let c_i : P₀.C := ⟨s((φ i).1, (φ i).2.2.choose), (φ i).2.2.choose_spec.1⟩
    have hopp_ci : (P₀.quad c_i).IsOpposite a b := by
      have hp_ci : (P₀.quad c_i).edgePair = s(s(a, b), (φ i).2.2.choose) := by
        rw [planarizedOfDrawing_quad_edgePair hD c_i]
        exact congrArg (fun x ↦ s(x, (φ i).2.2.choose)) hφi
      rw [CrossingQuad.edgePair_def] at hp_ci
      rcases Sym2.eq_iff.mp hp_ci with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ((P₀.quad c_i).isOpposite_iff_mk_eq a b).mpr (Or.inl h1.symm)
      · exact ((P₀.quad c_i).isOpposite_iff_mk_eq a b).mpr (Or.inr h2.symm)
    have hcd : c_i = d := P₀.crossed_edge_unique hopp_ci hopp_p
    have hstat_j : stat j =
        if s(a, b) = s((P₀.quad d).u₁, (P₀.quad d).v₁) then (P₀.quad d).u₂
        else (P₀.quad d).u₁ := by
      have hj_lt : j.1 < m₀ := i.2
      simp only [stat, hj_lt, ↓reduceDIte]
      change stat₀ i = _
      dsimp only [stat₀]
      rw [show (⟨s((φ i).1, (φ i).2.2.choose), (φ i).2.2.choose_spec.1⟩ : P₀.C) = d from hcd,
        hφi]
    refine ⟨j, ?_⟩
    rcases ((P₀.quad d).isOpposite_iff_mk_eq a b).mp hopp_p with h1 | h2
    · exact Or.inl ⟨h1, by rw [hstat_j]; simp [h1]⟩
    · have hnot1 : s(a, b) ≠ s((P₀.quad d).u₁, (P₀.quad d).v₁) := by
        rw [h2]; intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨h', _⟩
        · exact (P₀.quad d).ne_u₁_u₂ h'.symm
        · exact (P₀.quad d).ne_v₁_u₂ h'.symm
      exact Or.inr ⟨h2, by rw [hstat_j]; simp [hnot1]⟩
  have heng : CanGuardInPlanarized P₀ G
      {x | x ∈ (liftGraphWalk P₀ p).support} (5 + k) (Fin.castAdd k ⟨2, by decide⟩) := by
    refine canGuardInPlanarized_shortest_path_engine P₀ le_rfl hp stat
      (fun z hz ↦ (inl_mem_liftGraphWalk_support_iff P₀ p z).mp hz)
      (fun d hd ↦ exists_isOpposite_of_inr_mem_liftGraphWalk_support P₀ p hd)
      (fun d _ a b _ _ _ hab hopp_p _ _ _ ↦ ?_)
      (fun d _ a b r₁ r₂ hnot_r₁ hab hopp_p hadj_r hopp_r ↦ ?_)
    · by_cases hcons : HasConsecutiveEdge G (P₀.quad d).edgePair
      · exact Or.inl hcons
      · obtain ⟨j, hj⟩ := hstat_spec hab hopp_p hcons
        refine Or.inr (Or.inr ⟨j, ?_⟩)
        rcases hj with ⟨h1, hst⟩ | ⟨h2, hst⟩
        · rw [hst]
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rw [hst]
          rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · by_cases hcons : HasConsecutiveEdge G (P₀.quad d).edgePair
      · exfalso
        obtain ⟨x, y, hcons_xy, hxy⟩ := ((P₀.quad d).hasConsecutiveEdge_iff G).mp hcons
        exact unreachable_consecutive_contra p hnot_r₁ hab hopp_p hadj_r hopp_r hcons_xy hxy
      · have ha_reach : G.Reachable u a :=
          reachable_of_mem_support p (Walk.fst_mem_support_of_mem_edges p hab)
        have hb_reach : G.Reachable u b :=
          reachable_of_mem_support p (Walk.snd_mem_support_of_mem_edges p hab)
        have hne_e : s(r₁, r₂) ≠ s(a, b) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          exacts [hnot_r₁ ha_reach, hnot_r₁ hb_reach]
        obtain ⟨j, hj⟩ := hstat_spec hab hopp_p hcons
        refine ⟨j, ?_⟩
        rcases hj with ⟨h1, hst⟩ | ⟨h2, hst⟩
        · rw [hst]
          rcases ((P₀.quad d).isOpposite_iff_mk_eq r₁ r₂).mp hopp_r with hr1 | hr2
          · exact (hne_e (hr1.trans h1.symm)).elim
          · rcases Sym2.eq_iff.mp hr2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
            exacts [Or.inl rfl, Or.inr rfl]
        · rw [hst]
          rcases ((P₀.quad d).isOpposite_iff_mk_eq r₁ r₂).mp hopp_r with hr1 | hr2
          · rcases Sym2.eq_iff.mp hr1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
            exacts [Or.inl rfl, Or.inr rfl]
          · exact (hne_e (hr2.trans h2.symm)).elim
  exact canGuardInPlanarized_equiv (finCongr (Nat.add_comm 5 k)) heng

private lemma two_boundary_crossing_consecutive_or_endpoints (P : PlanarizedOnePlane G)
    (hK : P.HasAllKiteEdges) (H : Set (V ⊕ P.C)) {r_ref a b : V}
    (hr : .inl r_ref ∉ H) (ha : .inl a ∈ H) (hb : .inl b ∈ H) (d : P.C)
    {x₁ y₁ x₂ y₂ : V}
    (hadj₁ : (graphOfEdges P
      (robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
        adjEdgesOrig P H r_ref b)).Adj x₁ y₁)
    (hadj₂ : (graphOfEdges P
      (robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
        adjEdgesOrig P H r_ref b)).Adj x₂ y₂)
    (hopp₁ : (P.quad d).IsOpposite x₁ y₁) (hopp₂ : (P.quad d).IsOpposite x₂ y₂)
    (hne : s(x₁, y₁) ≠ s(x₂, y₂)) :
    let E := robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
      adjEdgesOrig P H r_ref b
    HasConsecutiveEdge (graphOfEdges P E) (P.quad d).edgePair ∨
      (P.quad d).IsConsecutive a b := by
  let E := robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪ adjEdgesOrig P H r_ref b
  let I₀ := graphOfEdges P E
  have hmem_adj : ∀ {u v : V}, I₀.Adj u v →
      (u ∈ robberTerritoryVerts P H r_ref ∨ u = a ∨ u = b) ∧
      (v ∈ robberTerritoryVerts P H r_ref ∨ v = a ∨ v = b) := by
    rintro u v ⟨e, ((he | he) | he), hp⟩
    · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨Or.inl he.2.1, Or.inl he.2.2⟩, ⟨Or.inl he.2.2, Or.inl he.2.1⟩]
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl h1), Or.inl h2⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inl h1)⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inl h1)⟩
      · exact ⟨Or.inr (Or.inl h1), Or.inl h2⟩
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inr (Or.inr h1), Or.inl h2⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inr h1)⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inr h1)⟩
      · exact ⟨Or.inr (Or.inr h1), Or.inl h2⟩
  have hmem_ep : ∀ z ∈ (P.quad d).endpoints,
      z ∈ robberTerritoryVerts P H r_ref ∨ z = a ∨ z = b := by
    intro z hz
    have hcov : z = x₁ ∨ z = y₁ ∨ z = x₂ ∨ z = y₂ := by
      rw [CrossingQuad.mem_endpoints_iff] at hz
      rcases hopp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hopp₂ with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        (rcases hz with rfl | rfl | rfl | rfl <;> grind)
    rcases hcov with rfl | rfl | rfl | rfl
    · exact (hmem_adj hadj₁).1
    · exact (hmem_adj hadj₁).2
    · exact (hmem_adj hadj₂).1
    · exact (hmem_adj hadj₂).2
  obtain ⟨x, y, hcons, hxy⟩ := hK d
  have hunc_R : ∀ {w₁ w₂ : V} (hw : P.pGraph.Adj (.inl w₁) (.inl w₂)),
      w₁ ∈ robberTerritoryVerts P H r_ref → w₂ ∈ robberTerritoryVerts P H r_ref →
      KiteEdge.uncrossed (P := P) w₁ w₂ hw ∈ robberTerritoryEdges P H r_ref := by
    intro w₁ w₂ hw hw₁ hw₂
    refine ⟨?_, hw₁, hw₂⟩
    rw [mem_nonCopEdges_iff, KiteEdge.traceVerts_uncrossed, Set.disjoint_left]
    rintro z (rfl | rfl) hzH
    · exact robberTerritoryVerts_disjoint_H P hr w₁ hw₁ hzH
    · exact robberTerritoryVerts_disjoint_H P hr w₂ hw₂ hzH
  have hunc_adjL : ∀ {v₀ w₂ : V} (hv₀ : .inl v₀ ∈ H) (hw : P.pGraph.Adj (.inl v₀) (.inl w₂)),
      w₂ ∈ robberTerritoryVerts P H r_ref →
      KiteEdge.uncrossed (P := P) v₀ w₂ hw ∈ adjEdgesOrig P H r_ref v₀ := by
    intro v₀ w₂ hv₀ hw hw₂
    refine ⟨Or.inl ⟨rfl, hw₂⟩, Set.ext fun z ↦ ?_⟩
    simp only [KiteEdge.traceVerts_uncrossed, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzH⟩ ↦ hz.elim id fun hzw ↦
        (robberTerritoryVerts_disjoint_H P hr w₂ hw₂ (hzw ▸ hzH)).elim,
      fun hz ↦ ⟨Or.inl hz, hz ▸ hv₀⟩⟩
  have hunc_adjR : ∀ {w₁ v₀ : V} (hv₀ : .inl v₀ ∈ H) (hw : P.pGraph.Adj (.inl w₁) (.inl v₀)),
      w₁ ∈ robberTerritoryVerts P H r_ref →
      KiteEdge.uncrossed (P := P) w₁ v₀ hw ∈ adjEdgesOrig P H r_ref v₀ := by
    intro w₁ v₀ hv₀ hw hw₁
    refine ⟨Or.inr ⟨rfl, hw₁⟩, Set.ext fun z ↦ ?_⟩
    simp only [KiteEdge.traceVerts_uncrossed, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hzH⟩ ↦ hz.elim
        (fun hzw ↦ (robberTerritoryVerts_disjoint_H P hr w₁ hw₁ (hzw ▸ hzH)).elim) id,
      fun hz ↦ ⟨Or.inr hz, hz ▸ hv₀⟩⟩
  have hcons_of_mem : KiteEdge.uncrossed (P := P) x y hxy ∈ E →
      HasConsecutiveEdge I₀ (P.quad d).edgePair := fun hmemE ↦
    ((P.quad d).hasConsecutiveEdge_iff I₀).mpr ⟨x, y, hcons, KiteEdge.uncrossed x y hxy, hmemE, rfl⟩
  rcases hmem_ep x hcons.left_mem_endpoints with hxR | rfl | rfl <;>
    rcases hmem_ep y hcons.right_mem_endpoints with hyR | rfl | rfl
  · exact Or.inl (hcons_of_mem (Or.inl (Or.inl (hunc_R hxy hxR hyR))))
  · exact Or.inl (hcons_of_mem (Or.inl (Or.inr (hunc_adjR ha hxy hxR))))
  · exact Or.inl (hcons_of_mem (Or.inr (hunc_adjR hb hxy hxR)))
  · exact Or.inl (hcons_of_mem (Or.inl (Or.inr (hunc_adjL ha hxy hyR))))
  · exact (hcons.ne rfl).elim
  · exact Or.inr hcons
  · exact Or.inl (hcons_of_mem (Or.inr (hunc_adjL hb hxy hyR)))
  · exact Or.inr hcons.symm
  · exact (hcons.ne rfl).elim

/-- In a planarised 1-plane graph `P : PlanarizedOnePlane G` satisfying `P.HasAllKiteEdges`, let
`a, b` be original vertices of `H` having neighbors in `robberTerritoryVerts P H r_ref` (with
`.inl r_ref ∉ H`), and let `p` be a shortest `(a, b)`-path in
`I₀ := \mathcal{R}(H) \cup S_H(a) \cup S_H(b)`. Then `5` cops in `G` with special cop `2` guard
`(liftWalk P p).support` against any robber confined to `I₀`. -/
theorem cor_five_cops_guard_shortest_path_two_boundary (P : PlanarizedOnePlane G)
    (hK : P.HasAllKiteEdges) (H : Set (V ⊕ P.C)) {r_ref : V} (hr : .inl r_ref ∉ H)
    {a b : V} (ha : HasNeighborInRobber P H r_ref (.inl a))
    (hb : HasNeighborInRobber P H r_ref (.inl b))
    {p : (graphOfEdges P
      (robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
        adjEdgesOrig P H r_ref b)).Walk a b}
    (hp : IsShortestPath
      (graphOfEdges P
        (robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
          adjEdgesOrig P H r_ref b)) p) :
    CanGuardInPlanarized P
      (graphOfEdges P
        (robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪
          adjEdgesOrig P H r_ref b))
      {x | x ∈ (liftWalk P p).support} 5 ⟨2, by decide⟩ := by
  let E := robberTerritoryEdges P H r_ref ∪ adjEdgesOrig P H r_ref a ∪ adjEdgesOrig P H r_ref b
  let I₀ := graphOfEdges P E
  refine canGuardInPlanarized_shortest_path_engine P (graphOfEdges_le P E) hp Fin.elim0
    (fun z hz ↦ (inl_mem_liftWalk_support_iff P p z).mp hz)
    (fun d hd ↦ ?_)
    (fun d _ x₁ y₁ r₁ r₂ _ hx₁y₁ hopp_p hadj_r hopp_r hne_e ↦ ?_)
    (fun d _ _ _ r₁ r₂ hnot_r₁ _ _ hadj_r _ ↦ ?_)
  · obtain ⟨e, -, hcross, -, -, hedge⟩ := exists_crossed_edge_of_inr_mem_liftWalk_support P p hd
    cases e with
    | uncrossed => simp at hcross
    | crossedOne c' =>
      simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcross
      subst hcross
      exact ⟨(P.quad c').u₁, (P.quad c').v₁, hedge, Or.inl ⟨rfl, rfl⟩⟩
    | crossedTwo c' =>
      simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcross
      subst hcross
      exact ⟨(P.quad c').u₂, (P.quad c').v₂, hedge, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · have hadj₁ : I₀.Adj x₁ y₁ := p.adj_of_mem_edges hx₁y₁
    rcases two_boundary_crossing_consecutive_or_endpoints P hK H hr ha.mem_H hb.mem_H d
      hadj₁ hadj_r hopp_p hopp_r hne_e with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · -- Every vertex incident to an edge of `I₀` is reachable in `I₀` from `a`.
    exfalso
    obtain ⟨e_a, he_a⟩ := ha.2
    have hreach_R : ∀ w ∈ robberTerritoryVerts P H r_ref, I₀.Reachable a w := by
      intro w hw
      have hsub_R : robberTerritory P H r_ref ≤ I₀ :=
        graphOfEdges_mono P (subset_union_left.trans subset_union_left)
      rcases he_a.1 with ⟨hfst_a, hsnd_R⟩ | ⟨hsnd_a, hfst_R⟩
      · have hadj_aw : I₀.Adj a e_a.snd :=
          ⟨e_a, Or.inl (Or.inr he_a), by rw [KiteEdge.edgePair_def, hfst_a]⟩
        exact hadj_aw.reachable.trans
          ((robberTerritory_reachable_of_mem P H hsnd_R hw).mono hsub_R)
      · have hadj_aw : I₀.Adj a e_a.fst :=
          ⟨e_a, Or.inl (Or.inr he_a), by rw [KiteEdge.edgePair_def, hsnd_a, Sym2.eq_swap]⟩
        exact hadj_aw.reachable.trans
          ((robberTerritory_reachable_of_mem P H hfst_R hw).mono hsub_R)
    have hreach_b : I₀.Reachable a b := by
      obtain ⟨e_b, he_b⟩ := hb.2
      rcases he_b.1 with ⟨hfst_b, hsnd_R⟩ | ⟨hsnd_b, hfst_R⟩
      · have hadj_bw : I₀.Adj e_b.snd b :=
          ⟨e_b, Or.inr he_b, by rw [KiteEdge.edgePair_def, hfst_b, Sym2.eq_swap]⟩
        exact (hreach_R e_b.snd hsnd_R).trans hadj_bw.reachable
      · have hadj_bw : I₀.Adj e_b.fst b :=
          ⟨e_b, Or.inr he_b, by rw [KiteEdge.edgePair_def, hsnd_b]⟩
        exact (hreach_R e_b.fst hfst_R).trans hadj_bw.reachable
    obtain ⟨e, ((he | he) | he), hp_e⟩ := hadj_r
    · rcases Sym2.eq_iff.mp hp_e with ⟨rfl, _⟩ | ⟨_, rfl⟩
      exacts [hnot_r₁ (hreach_R e.fst he.2.1), hnot_r₁ (hreach_R e.snd he.2.2)]
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Sym2.eq_iff.mp hp_e with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hnot_r₁ (by rw [h1])
      · exact hnot_r₁ (hreach_R e.snd h2)
      · exact hnot_r₁ (hreach_R e.fst h2)
      · exact hnot_r₁ (by rw [h1])
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases Sym2.eq_iff.mp hp_e with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hnot_r₁ (h1 ▸ hreach_b)
      · exact hnot_r₁ (hreach_R e.snd h2)
      · exact hnot_r₁ (hreach_R e.fst h2)
      · exact hnot_r₁ (h1 ▸ hreach_b)

/-- Non-vacuity witness for planarised shortest-path guarding on `K₄`: taking the 1-edge shortest
path `0 ~ 2` across the crossing `s(s(0, 2), s(1, 3))` in the square drawing
`(witnessK4Pos, witnessK4Arc)` of `K₄`, five cops with special cop `2` satisfy
`CanGuardInPlanarized` for `(liftGraphWalk P₀ p).support` while the dummy crossing vertex
`.inr c₀` genuinely belongs to `(liftGraphWalk P₀ p).support`. -/
theorem exists_nontrivial_canGuardInPlanarized_witnessK4 :
    let P₀ := planarizedOfDrawing isXCrossingFree_witnessK4.1
    let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 2 :=
      SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2) .nil
    ∃ c₀ : P₀.C, c₀.1 = s(s(0, 2), s(1, 3)) ∧
      .inr c₀ ∈ (liftGraphWalk P₀ p).support ∧
      CanGuardInPlanarized P₀ (⊤ : SimpleGraph (Fin 4))
        {x | x ∈ (liftGraphWalk P₀ p).support} 5 ⟨2, by decide⟩ := by
  intro P₀ p
  let c₀ : P₀.C := ⟨s(s(0, 2), s(1, 3)), edgePairCrosses_witnessK4⟩
  have hc₀_opp : (P₀.quad c₀).IsOpposite 0 2 := by
    rw [(P₀.quad c₀).isOpposite_iff_mk_eq]
    have hqp : s(s((P₀.quad c₀).u₁, (P₀.quad c₀).v₁), s((P₀.quad c₀).u₂, (P₀.quad c₀).v₂)) =
        s(s(0, 2), s(1, 3)) :=
      (planarizedOfDrawing_quad_edgePair isXCrossingFree_witnessK4.1 c₀).trans rfl
    rcases Sym2.eq_iff.mp hqp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have hp : IsShortestPath (⊤ : SimpleGraph (Fin 4)) p := by
    refine ⟨?_, fun q ↦ ?_⟩
    · rw [Walk.isPath_def]; simp [p]
    · cases q with
      | cons _ _ => simp [p]
  refine ⟨c₀, rfl, ?_, cor_five_cops_guard_shortest_path_inGHat isXCrossingFree_witnessK4 hp⟩
  rw [liftGraphWalk_def]
  set h02 := (SimpleGraph.Hom.ofLE (graphOfEdges_univ P₀).ge).map_adj
    (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
  set e := Classical.choose h02
  have hep : e.edgePair = s(0, 2) := (Classical.choose_spec h02).2
  have hmem_e : .inr c₀ ∈ (e.toWalk (Classical.choose_spec h02).2).support := by
    rw [KiteEdge.inr_mem_toWalk_support_iff]
    cases he : e with
    | uncrossed u v huv =>
      exfalso
      have h02_uv : s(u, v) = s(0, 2) := by simpa [he] using hep
      have huv_opp : (P₀.quad c₀).IsOpposite u v := by
        rw [(P₀.quad c₀).isOpposite_iff_mk_eq, h02_uv]
        exact ((P₀.quad c₀).isOpposite_iff_mk_eq 0 2).mp hc₀_opp
      exact huv.2 c₀ huv_opp
    | crossedOne c' =>
      have hopp' : (P₀.quad c').IsOpposite 0 2 := by
        rw [(P₀.quad c').isOpposite_iff_mk_eq]
        exact Or.inl (by simpa [he] using hep.symm)
      have hcc' : c' = c₀ := P₀.crossed_edge_unique hopp' hc₀_opp
      simp [hcc']
    | crossedTwo c' =>
      have hopp' : (P₀.quad c').IsOpposite 0 2 := by
        rw [(P₀.quad c').isOpposite_iff_mk_eq]
        exact Or.inr (by simpa [he] using hep.symm)
      have hcc' : c' = c₀ := P₀.crossed_edge_unique hopp' hc₀_opp
      simp [hcc']
  exact (Walk.mem_support_append_iff (liftEdge P₀ h02) .nil).mpr (Or.inl hmem_e)

end MultiRoundPathGuarding

end Papers.arxiv_2409_16279

end
