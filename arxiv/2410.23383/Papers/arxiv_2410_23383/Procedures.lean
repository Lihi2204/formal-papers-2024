module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amr Elmasry, "Breaking the Bellman-Ford
   Shortest-Path Bound", arXiv:2410.23383, https://arxiv.org/abs/2410.23383. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23383.Potentials

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expand, Connect, Adjust-Weights, Lemmas 2–5, and Snakes Algorithm Termination

Formalization of `Expand` (`main.tex:318–333`), `Connect` (`main.tex:369–385`), `Adjust-Weights`
(`main.tex:432–444`), Lemmas 2–5, Algorithms 7 and 8
(`main.tex:469–481, 539–553`), and unconditional `|V|`-iteration correctness and termination of
the Snakes Algorithm for `arXiv:2410.23383`.

## Main definitions

- `Papers.arxiv_2410_23383.expandPotential`, `Papers.arxiv_2410_23383.IsTopologicalOrder`,
  and `Papers.arxiv_2410_23383.expandTopo`: topological-sort expansion procedure `Expand(G)`.
- `Papers.arxiv_2410_23383.connectPotential` and `Papers.arxiv_2410_23383.connectDijkstra`:
  Extract-Min Dijkstra connection procedure `Connect(G)` on `G⁺`.
- `Papers.arxiv_2410_23383.snakesStep`, `Papers.arxiv_2410_23383.snakesIter`,
  `Papers.arxiv_2410_23383.snakesIterations`,
  `Papers.arxiv_2410_23383.improvedSnakesStepLiteral`, and
  `Papers.arxiv_2410_23383.improvedSnakesStepWithAdjust`: Algorithms 7 and 8.

## Main results

- `exists_topologicalOrder_of_isAcyclic`, `expandTopo_eq_expandPotential`,
  `lemma2_extend_shortest_admissible_nonneg`, `lemma2_extend_shortest_pos_of_zero`, and
  `lemma2_extend_shortest_snake_growth` (`\label{extend-shortest}`, `main.tex:338–359`).
- `connectDijkstra_eq_connectPotential` and `lemma4_remains_nonnegative`
  (`\label{remains-nonnegative}`, `main.tex:414–422`).
- `lemma3_connect_shortest_first_snake`, `lemma3_connect_shortest_nonneg_segment`, and
  `lemma3_connect_shortest_passive_cut` (`\label{connect-shortest}`, `main.tex:390–411`).
- `lemma5_change_weights` (`\label{change-weights}`, `main.tex:446–456`).
- `snakes_terminates_in_card_steps` and `snakesIterations_le_card`: unconditional correctness
  and `|V|`-iteration termination of the Snakes Algorithm.
-/

public section

namespace Papers.arxiv_2410_23383

/-! ### Expansion Procedure (`Expand`) and Lemma 2 (`\label{extend-shortest}`,
  `main.tex:311–359`) -/

section ExpandProcedure

variable {V : Type*}

/-- Potentials produced by the expansion procedure `Expand(G)`: shortest-walk values in `G⁻`
starting from `d = 0` (`main.tex:313–333`). -/
noncomputable def expandPotential [Fintype V] (G : WeightedDigraph V) : V → ℝ :=
  shortestDist G G.admissibleDigraph (fun _ ↦ 0)

/-- Relax all outgoing admissible arcs of vertex `u` (`main.tex:324–328`). -/
noncomputable def relaxOutAdmissible (G : WeightedDigraph V) (u : V) (d : V → ℝ) (v : V) : ℝ := by
  classical
  exact if G.admissibleDigraph.Adj u v then min (d v) (d u + G.weight u v) else d v

/-- Sequential scan loop of `Expand(G)` over a vertex queue `order` (`main.tex:322–329`). -/
noncomputable def expandTopoAux (G : WeightedDigraph V) : List V → (V → ℝ) → (V → ℝ)
  | [], d => d
  | u :: rest, d => expandTopoAux G rest (relaxOutAdmissible G u d)

/-- Literal topological-sort expansion algorithm `Expand(G)` (`main.tex:318–333`). -/
noncomputable def expandTopo (G : WeightedDigraph V) (order : List V) : V → ℝ :=
  expandTopoAux G order (fun _ ↦ 0)

/-- `order : List V` is a topological ordering of `D` if it lists every vertex once and no arc
points backward in `order` (`main.tex:169`). -/
def IsTopologicalOrder (D : Digraph V) (order : List V) : Prop :=
  order.Nodup ∧ (∀ v : V, v ∈ order) ∧ order.Pairwise (fun u v ↦ ¬ D.Adj v u)

/-- Characterization of `IsTopologicalOrder`. -/
theorem isTopologicalOrder_iff (D : Digraph V) (order : List V) :
    IsTopologicalOrder D order ↔
      order.Nodup ∧ (∀ v : V, v ∈ order) ∧ order.Pairwise (fun u v ↦ ¬ D.Adj v u) :=
  Iff.rfl

private theorem exists_source_in_finset [Finite V] {D : Digraph V} (hD : IsAcyclic D)
    {s : Finset V} (hs : s.Nonempty) : ∃ u ∈ s, ∀ x ∈ s, ¬ D.Adj x u := by
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hno
  push Not at hno
  classical
  have hpred : ∀ x : V, x ∈ s → ∃ y : V, y ∈ s ∧ D.Adj y x := hno
  let next : V → V := fun x ↦ if hx : x ∈ s then (hpred x hx).choose else x
  have hnext : ∀ x ∈ s, next x ∈ s ∧ D.Adj (next x) x := by
    intro x hx
    simp only [next, hx, ↓reduceDIte]
    exact (hpred x hx).choose_spec
  obtain ⟨v₀, hv₀⟩ := hs
  have hwalk : ∀ k : ℕ, ∃ u ∈ s, ∃ p : DirectedWalk D u v₀, p.length = k := by
    intro k
    induction k with
    | zero => exact ⟨v₀, hv₀, .nil, by simp only [DirectedWalk.length_nil]⟩
    | succ k ih =>
      obtain ⟨u, hu, p, hplen⟩ := ih
      obtain ⟨hmem, hadj⟩ := hnext u hu
      exact ⟨next u, hmem, .cons hadj p, by simp only [DirectedWalk.length_cons, hplen]⟩
  obtain ⟨_, _, p, hplen⟩ := hwalk (Fintype.card V)
  have hlt := p.length_lt_card_of_nodup (hD.support_nodup p)
  omega

/-- Every finite acyclic digraph admits a topological ordering (`main.tex:169`). -/
theorem exists_topologicalOrder_of_isAcyclic [Finite V] {D : Digraph V} (hD : IsAcyclic D) :
    ∃ order : List V, IsTopologicalOrder D order := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  suffices h : ∀ n : ℕ, ∀ s : Finset V, s.card = n →
      ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L ↔ v ∈ s) ∧ L.Pairwise (fun x y ↦ ¬ D.Adj y x) by
    obtain ⟨L, hnd, hmem, hpw⟩ := h (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨L, hnd, fun v ↦ (hmem v).mpr (Finset.mem_univ v), hpw⟩
  intro n
  induction n with
  | zero =>
    intro s hs
    have hsemp : s = ∅ := Finset.card_eq_zero.mp hs
    subst hsemp
    exact ⟨[], List.nodup_nil, fun v ↦ by simp, List.Pairwise.nil⟩
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu, hsrc⟩ := exists_source_in_finset hD hne
    have hcard' : (s.erase u).card = n := by
      rw [Finset.card_erase_of_mem hu, hs]
      omega
    obtain ⟨L, hnd, hmem, hpw⟩ := ih (s.erase u) hcard'
    refine ⟨u :: L, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun huL ↦ ?_, hnd⟩
      exact (Finset.mem_erase.mp ((hmem u).mp huL)).1 rfl
    · intro v
      rw [List.mem_cons, hmem]
      by_cases hvu : v = u
      · subst hvu; simp [hu]
      · simp [Finset.mem_erase, hvu]
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ hsrc y (Finset.mem_of_mem_erase ((hmem y).mp hy)), hpw⟩

private theorem expandTopoAux_le_init (G : WeightedDigraph V) :
    ∀ (L : List V) (d : V → ℝ) (v : V), expandTopoAux G L d v ≤ d v
  | [], _, _ => le_rfl
  | u :: rest, d, v => by
    have h1 := expandTopoAux_le_init G rest (relaxOutAdmissible G u d) v
    have h2 : relaxOutAdmissible G u d v ≤ d v := by
      classical
      simp only [relaxOutAdmissible]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    exact h1.trans h2

private theorem expandTopoAux_eq_of_no_inArc (G : WeightedDigraph V) :
    ∀ (L : List V) (d : V → ℝ) (w : V),
      (∀ x ∈ L, ¬ G.admissibleDigraph.Adj x w) → expandTopoAux G L d w = d w
  | [], _, _, _ => rfl
  | u :: rest, d, w, hno => by
    have h1 : relaxOutAdmissible G u d w = d w := by
      classical
      simp only [relaxOutAdmissible, hno u List.mem_cons_self, ↓reduceIte]
    rw [expandTopoAux, expandTopoAux_eq_of_no_inArc G rest _ w
      (fun x hx ↦ hno x (List.mem_cons_of_mem u hx)), h1]

private theorem expandTopoAux_triangle (G : WeightedDigraph V)
    (hloop : ∀ x : V, ¬ G.admissibleDigraph.Adj x x) :
    ∀ (L : List V) (d : V → ℝ),
      L.Pairwise (fun x y ↦ ¬ G.admissibleDigraph.Adj y x) →
      ∀ u ∈ L, ∀ v : V, G.admissibleDigraph.Adj u v →
        expandTopoAux G L d v ≤ expandTopoAux G L d u + G.weight u v
  | [], _, _, _, hu, _, _ => absurd hu List.not_mem_nil
  | a :: rest, d, hpw, u, hu, v, huv => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hu with rfl | hurest
    · have hu_fix : expandTopoAux G (u :: rest) d u = d u := by
        rw [expandTopoAux, expandTopoAux_eq_of_no_inArc G rest _ u hpw.1]
        classical
        simp only [relaxOutAdmissible, hloop u, ↓reduceIte]
      have hv_le : expandTopoAux G (u :: rest) d v ≤ relaxOutAdmissible G u d v :=
        expandTopoAux_le_init G rest _ v
      have hrel : relaxOutAdmissible G u d v ≤ d u + G.weight u v := by
        classical
        simp only [relaxOutAdmissible, huv, ↓reduceIte]
        exact min_le_right _ _
      rw [hu_fix]
      exact hv_le.trans hrel
    · exact expandTopoAux_triangle G hloop rest _ hpw.2 u hurest v huv

private theorem exists_first_neg_split (G : WeightedDigraph V) :
    ∀ {u v : V} (p : DirectedWalk G.admissibleDigraph u v),
      G.walkWeight (p.map (fun h ↦ h.1)) < 0 →
      ∃ (a : V) (p₂ : DirectedWalk G.admissibleDigraph a v),
        G.IsNegOrigin a ∧ 0 < p₂.length ∧
        G.walkWeight (p₂.map (fun h ↦ h.1)) = G.walkWeight (p.map (fun h ↦ h.1))
  | _, _, .nil, hneg => by simp at hneg
  | x, _, .cons (v := y) hxy q, hneg => by
    by_cases hlt : G.weight x y < 0
    · exact ⟨x, .cons hxy q, (G.isNegOrigin_iff x).mpr ⟨y, hxy.1, hlt⟩,
        by simp only [DirectedWalk.length_cons]; omega, rfl⟩
    · push Not at hlt
      have h0 : G.weight x y = 0 := le_antisymm hxy.2 hlt
      simp only [DirectedWalk.map_cons, WeightedDigraph.walkWeight_cons, h0, zero_add] at hneg
      obtain ⟨a, p₂, ha, hpos, heq⟩ := exists_first_neg_split G q hneg
      refine ⟨a, p₂, ha, hpos, ?_⟩
      simp only [DirectedWalk.map_cons, WeightedDigraph.walkWeight_cons, h0, zero_add, heq]

private theorem length_walk_cast {D : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂)
    (p : DirectedWalk D u v₁) : (h ▸ p).length = p.length := by
  subst h
  rfl

private theorem admissible_noNegCycle (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    ∀ (z : V) (c : DirectedWalk G.admissibleDigraph z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h.1)) := by
  intro z c hpos
  have h0 := (isAcyclic_iff _).mp (G.admissibleDigraph_isAcyclic_of_noNonposCycle hG) z c
  omega

variable [Fintype V]

/-- Uniqueness criterion for `expandPotential G`: any nonpositive potential satisfying the
triangle inequality on `G⁻` and attained by `G⁻`-walks equals `expandPotential G`. -/
theorem expandPotential_eq_of_feasible_attained (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    (g : V → ℝ) (hnonpos : ∀ v : V, g v ≤ 0)
    (htri : ∀ u v : V, G.admissibleDigraph.Adj u v → g v ≤ g u + G.weight u v)
    (hatt : ∀ v : V, ∃ (u : V) (p : DirectedWalk G.admissibleDigraph u v),
      g v = G.walkWeight (p.map (fun h ↦ h.1))) :
    g = expandPotential G :=
  shortestDist_eq_of_feasible_attained G G.admissibleDigraph (fun h ↦ h.1)
    (admissible_noNegCycle G hG) (fun _ ↦ 0) g hnonpos htri
    (fun v ↦ by obtain ⟨u, p, hp⟩ := hatt v; exact ⟨u, p, by linarith⟩)

/-- Every potential produced by `expandPotential G` is nonpositive (`main.tex:352`). -/
theorem expandPotential_nonpos (G : WeightedDigraph V) (v : V) :
    expandPotential G v ≤ 0 :=
  shortestDist_le_init G G.admissibleDigraph (fun _ ↦ 0) v

private theorem expandPotential_triangle (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u v : V} (huv : G.admissibleDigraph.Adj u v) :
    expandPotential G v ≤ expandPotential G u + G.weight u v :=
  shortestDist_triangle G G.admissibleDigraph (fun h ↦ h.1)
    (admissible_noNegCycle G hG) (fun _ ↦ 0) huv

private theorem expandPotential_le_walk (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u v : V} (p : DirectedWalk G.admissibleDigraph u v) :
    expandPotential G v ≤ G.walkWeight (p.map (fun h ↦ h.1)) := by
  unfold expandPotential
  simpa only [zero_add] using shortestDist_le_walk G G.admissibleDigraph (fun h ↦ h.1)
    (admissible_noNegCycle G hG) (fun _ ↦ 0) p

private theorem expandPotential_exists_walk (G : WeightedDigraph V) (v : V) :
    ∃ (u : V) (p : DirectedWalk G.admissibleDigraph u v),
      expandPotential G v = G.walkWeight (p.map (fun h ↦ h.1)) := by
  obtain ⟨u, p, hpw⟩ := shortestDist_exists_walk G G.admissibleDigraph (fun h ↦ h.1) (fun _ ↦ 0) v
  rw [zero_add] at hpw
  exact ⟨u, p, hpw⟩

/-- **Algorithm `Expand` equivalence (`main.tex:318–333`)**: for any topological ordering `order`
of `G⁻` on a graph with no nonpositive cycles, `expandTopo G order = expandPotential G`. -/
theorem expandTopo_eq_expandPotential (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    (order : List V) (hord : IsTopologicalOrder G.admissibleDigraph order) :
    expandTopo G order = expandPotential G := by
  have hloop := (G.admissibleDigraph_isAcyclic_of_noNonposCycle hG).not_adj_self
  have hlower : ∀ (L : List V) (d : V → ℝ),
      (∀ v : V, expandPotential G v ≤ d v) →
      ∀ v : V, expandPotential G v ≤ expandTopoAux G L d v := by
    intro L
    induction L with
    | nil => intro d hd v; exact hd v
    | cons u _ ih =>
      intro d hd v
      refine ih (relaxOutAdmissible G u d) (fun w ↦ ?_) v
      classical
      simp only [relaxOutAdmissible]
      split_ifs with huw
      · refine le_min (hd w) ?_
        have htri := expandPotential_triangle G hG huw
        linarith [hd u]
      · exact hd w
  funext v
  apply le_antisymm
  · refine le_shortestDist_of_feasible G G.admissibleDigraph (fun _ ↦ 0) (expandTopo G order)
      (fun w ↦ expandTopoAux_le_init G order (fun _ ↦ 0) w) ?_ v
    intro a b hab
    exact expandTopoAux_triangle G hloop order (fun _ ↦ 0) hord.2.2 a (hord.2.1 a) b hab
  · exact hlower order (fun _ ↦ 0) (expandPotential_nonpos G) v

/-- Repeating `Expand` without an intervening `Adjust-Weights` is idempotent. -/
theorem expandPotential_idempotent (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    shortestDist G G.admissibleDigraph (expandPotential G) = expandPotential G := by
  have hcyc := admissible_noNegCycle G hG
  symm
  refine shortestDist_eq_of_feasible_attained G G.admissibleDigraph (fun h ↦ h.1) hcyc
    (expandPotential G) (expandPotential G) (fun _ ↦ le_rfl) ?_ ?_
  · intro u v huv
    exact expandPotential_triangle G hG huv
  · intro v
    exact ⟨v, .nil, by simp⟩

/-- **Lemma 2, part 1 (`\label{extend-shortest}`, `main.tex:348`)**: after `Expand`, every arc
that belonged to `G⁻` attains nonnegative reduced weight. -/
theorem lemma2_extend_shortest_admissible_nonneg (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u v : V} (huv : G.admissibleDigraph.Adj u v) :
    0 ≤ (G.reweight (expandPotential G)).weight u v := by
  have htri := expandPotential_triangle G hG huv
  simp only [WeightedDigraph.reweight_weight]
  linarith

/-- **Lemma 2, part 2 (`\label{extend-shortest}`, `main.tex:351–352`)**: any positive arc `(u, v)`
with `expandPotential G u = 0` keeps reduced weight at least `G.weight u v > 0`. -/
theorem lemma2_extend_shortest_pos_of_zero (G : WeightedDigraph V) {u v : V}
    (hu : expandPotential G u = 0) :
    G.weight u v ≤ (G.reweight (expandPotential G)).weight u v := by
  simp only [WeightedDigraph.reweight_weight, hu, add_zero]
  linarith [expandPotential_nonpos G v]

private def admissible_walk_zero_reweight (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    ∀ {u v : V} (p : DirectedWalk G.admissibleDigraph u v),
      expandPotential G v = expandPotential G u + G.walkWeight (p.map (fun h ↦ h.1)) →
      DirectedWalk (G.reweight (expandPotential G)).zeroDigraph u v
  | _, _, .nil, _ => .nil
  | x, z, .cons (v := y) hxy q, heq => by
    have htri_xy := expandPotential_triangle G hG hxy
    have hle_q : expandPotential G z ≤
      expandPotential G y + G.walkWeight (q.map (fun h ↦ h.1)) := by
      obtain ⟨_, ps, hps⟩ := expandPotential_exists_walk G y
      have htot := expandPotential_le_walk G hG (ps.append q)
      rw [DirectedWalk.map_append, G.walkWeight_append] at htot
      linarith
    simp only [DirectedWalk.map_cons, WeightedDigraph.walkWeight_cons] at heq
    have hxy_eq : (G.reweight (expandPotential G)).weight x y = 0 := by
      simp only [WeightedDigraph.reweight_weight]
      linarith
    have hq_eq : expandPotential G z =
      expandPotential G y + G.walkWeight (q.map (fun h ↦ h.1)) := by
      linarith
    have hadj : (G.reweight (expandPotential G)).zeroDigraph.Adj x y := ⟨hxy.1, hxy_eq⟩
    exact .cons hadj (admissible_walk_zero_reweight G hG q hq_eq)

private theorem admissible_walk_length_preserve (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u v : V} (p : DirectedWalk G.admissibleDigraph u v)
    (heq : expandPotential G v = expandPotential G u + G.walkWeight (p.map (fun h ↦ h.1))) :
    (admissible_walk_zero_reweight G hG p heq).length = p.length := by
  induction p with
  | nil => simp only [admissible_walk_zero_reweight, DirectedWalk.length_nil]
  | cons _ _ ih =>
    rw [admissible_walk_zero_reweight]
    exact (DirectedWalk.length_cons _ _).trans
      ((congrArg (· + 1) (ih _)).trans (DirectedWalk.length_cons _ _).symm)

private theorem zero_walk_stays_zero_of_end_zero (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    ∀ {u v : V} (t : DirectedWalk G.zeroDigraph u v),
      expandPotential G v = 0 →
      ∃ t' : DirectedWalk (G.reweight (expandPotential G)).zeroDigraph u v, t'.length = t.length
  | _, _, .nil, _ => ⟨.nil, by simp only [DirectedWalk.length_nil]⟩
  | x, z, .cons (v := y) hxy q, hv0 => by
    have hy0 : expandPotential G y = 0 := by
      let hq_adm : DirectedWalk G.admissibleDigraph y z :=
        q.map (D₂ := G.admissibleDigraph) (fun h ↦ ⟨h.1, h.2.le⟩)
      obtain ⟨_, ps, hps⟩ := expandPotential_exists_walk G y
      have hle := expandPotential_le_walk G hG (ps.append hq_adm)
      rw [DirectedWalk.map_append, G.walkWeight_append] at hle
      have hq0 : G.walkWeight (hq_adm.map (fun h ↦ h.1)) = 0 := by
        have hm : hq_adm.map (fun h ↦ h.1) = q.map (fun h ↦ h.1) := DirectedWalk.map_map _ _ q
        rw [hm]
        exact G.walkWeight_eq_zero_of_zeroDigraph q
      linarith [expandPotential_nonpos G y]
    have hx0 : expandPotential G x = 0 := by
      have htri := expandPotential_triangle G hG ⟨hxy.1, hxy.2.le⟩
      linarith [hxy.2, expandPotential_nonpos G x]
    obtain ⟨q', hq'len⟩ := zero_walk_stays_zero_of_end_zero G hG q hv0
    have hadj : (G.reweight (expandPotential G)).zeroDigraph.Adj x y :=
      ⟨hxy.1, by simp only [WeightedDigraph.reweight_weight, hxy.2, hx0, hy0, add_zero, sub_zero]⟩
    exact ⟨.cons hadj q', by rw [DirectedWalk.length_cons, DirectedWalk.length_cons, hq'len]⟩

/-- **Lemma 2, part 3 (`\label{extend-shortest}`, `main.tex:338–359`)**: if every negative arc in
`G` is the head of a snake of length at least `L`, then every negative arc in
`G.reweight (expandPotential G)` is the head of a snake of length at least `L + 1` (every
surviving snake expands strictly by at least one arc). -/
theorem lemma2_extend_shortest_snake_growth (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    (L : ℕ) (hL : ∀ u v : V, G.digraph.Adj u v → G.weight u v < 0 →
      ∃ s : Snake G, s.mid = u ∧ s.stop = v ∧ L ≤ s.length)
    {u v : V} (huv : G.digraph.Adj u v)
    (hneg : (G.reweight (expandPotential G)).weight u v < 0) :
    ∃ s : Snake (G.reweight (expandPotential G)),
      s.mid = u ∧ s.stop = v ∧ L + 1 ≤ s.length := by
  have hu_neg : expandPotential G u < 0 := by
    by_contra hge
    push Not at hge
    have hu0 : expandPotential G u = 0 := le_antisymm (expandPotential_nonpos G u) hge
    have hpos : 0 < G.weight u v := by
      by_contra hnp
      push Not at hnp
      linarith [lemma2_extend_shortest_admissible_nonneg G hG ⟨huv, hnp⟩]
    linarith [lemma2_extend_shortest_pos_of_zero G (v := v) hu0]
  obtain ⟨_, p, hpu⟩ := expandPotential_exists_walk G u
  obtain ⟨a, p₂, ha_neg, hp₂_pos, hp₂_wt⟩ := exists_first_neg_split G p (by linarith)
  obtain ⟨b, hab, hab_neg⟩ := (G.isNegOrigin_iff a).mp ha_neg
  have ha0 : expandPotential G a = 0 := by
    by_contra hne
    have halt : expandPotential G a < 0 := lt_of_le_of_ne (expandPotential_nonpos G a) hne
    obtain ⟨_, pw, hpw⟩ := expandPotential_exists_walk G a
    have htot := expandPotential_le_walk G hG (pw.append p₂)
    rw [DirectedWalk.map_append, G.walkWeight_append] at htot
    linarith
  have hp₂_eq : expandPotential G u =
      expandPotential G a + G.walkWeight (p₂.map (fun h ↦ h.1)) := by
    linarith
  let tail₂ := admissible_walk_zero_reweight G hG p₂ hp₂_eq
  have htail₂_len : tail₂.length = p₂.length :=
    admissible_walk_length_preserve G hG p₂ hp₂_eq
  obtain ⟨s₀, hs₀_mid, _, hs₀_len⟩ := hL a b hab hab_neg
  let t₀ : DirectedWalk G.zeroDigraph s₀.start a := hs₀_mid ▸ s₀.tail
  have ht₀_len : t₀.length = s₀.tail.length := length_walk_cast hs₀_mid s₀.tail
  obtain ⟨tail₁, htail₁_len⟩ := zero_walk_stays_zero_of_end_zero G hG t₀ ha0
  refine ⟨⟨s₀.start, u, v, tail₁.append tail₂, huv, hneg⟩, rfl, rfl, ?_⟩
  rw [Snake.length_eq_tail_add_one, DirectedWalk.length_append, htail₁_len, ht₀_len, htail₂_len]
  have hs₀_tail : L ≤ s₀.tail.length + 1 := hs₀_len
  omega

end ExpandProcedure

/-! ### Connection Procedure (`Connect`), Lemma 4, and Lemma 3 (`main.tex:362–422`) -/

section ConnectProcedure

variable {V : Type*} [Fintype V]

/-- Shortest-walk potential over `G⁺` initialized at `d₀` (`main.tex:366`). -/
noncomputable def connectPotential (G : WeightedDigraph V) (d₀ : V → ℝ) : V → ℝ :=
  shortestDist G G.nonnegDigraph d₀

/-- One Extract-Min iteration of Dijkstra's algorithm on `G⁺` (`main.tex:373–381`). -/
noncomputable def dijkstraStep (G : WeightedDigraph V) (state : Finset V × (V → ℝ)) :
    Finset V × (V → ℝ) := by
  classical
  exact if h : state.1.Nonempty then
    let u := (Finset.exists_min_image state.1 state.2 h).choose
    let d' : V → ℝ := fun v ↦
      if G.nonnegDigraph.Adj u v then min (state.2 v) (state.2 u + G.weight u v) else state.2 v
    (state.1.erase u, d')
  else state

/-- Literal Extract-Min Dijkstra connection procedure `Connect(G)` initialized with potentials `d₀`
(`main.tex:369–385`). -/
noncomputable def connectDijkstra (G : WeightedDigraph V) (d₀ : V → ℝ) : V → ℝ :=
  ((dijkstraStep G)^[Fintype.card V] (Finset.univ, d₀)).2

omit [Fintype V] in
private theorem nonneg_noNegCycle (G : WeightedDigraph V) :
    ∀ (z : V) (c : DirectedWalk G.nonnegDigraph z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h.1)) :=
  fun _ c _ ↦ G.walkWeight_nonneg_of_nonnegDigraph c

private theorem connectPotential_triangle (G : WeightedDigraph V) (d₀ : V → ℝ) {u v : V}
    (huv : G.nonnegDigraph.Adj u v) :
    connectPotential G d₀ v ≤ connectPotential G d₀ u + G.weight u v :=
  shortestDist_triangle G G.nonnegDigraph (fun h ↦ h.1) (nonneg_noNegCycle G) d₀ huv

private theorem connectPotential_le_walk (G : WeightedDigraph V) (d₀ : V → ℝ) {u v : V}
    (p : DirectedWalk G.nonnegDigraph u v) :
    connectPotential G d₀ v ≤ d₀ u + G.walkWeight (p.map (fun h ↦ h.1)) :=
  shortestDist_le_walk G G.nonnegDigraph (fun h ↦ h.1) (nonneg_noNegCycle G) d₀ p

private theorem connectPotential_exists_walk (G : WeightedDigraph V) (d₀ : V → ℝ) (v : V) :
    ∃ (u : V) (p : DirectedWalk G.nonnegDigraph u v),
      connectPotential G d₀ v = d₀ u + G.walkWeight (p.map (fun h ↦ h.1)) :=
  shortestDist_exists_walk G G.nonnegDigraph (fun h ↦ h.1) d₀ v

private theorem dijkstraStep_invariant (G : WeightedDigraph V) (d₀ : V → ℝ) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      let st := (dijkstraStep G)^[k] (Finset.univ, d₀)
      st.1.card = Fintype.card V - k ∧
      (∀ v : V, connectPotential G d₀ v ≤ st.2 v) ∧
      (∀ v : V, st.2 v ≤ d₀ v) ∧
      (∀ s : V, s ∉ st.1 → ∀ v ∈ st.1, st.2 s ≤ st.2 v) ∧
      (∀ s : V, s ∉ st.1 → ∀ v : V, G.nonnegDigraph.Adj s v → st.2 v ≤ st.2 s + G.weight s v)
  | 0, _ => by
    refine ⟨by simp, fun v ↦ shortestDist_le_init G G.nonnegDigraph d₀ v, fun _ ↦ le_rfl,
      fun s hs ↦ absurd (Finset.mem_univ s) hs, fun s hs ↦ absurd (Finset.mem_univ s) hs⟩
  | k + 1, hk => by
    obtain ⟨hcard, hlow, hup, hmono, htri⟩ := dijkstraStep_invariant G d₀ k (Nat.le_of_succ_le hk)
    set st := (dijkstraStep G)^[k] (Finset.univ, d₀)
    have hne : st.1.Nonempty := Finset.card_pos.mp (by omega)
    classical
    have hstep_eq : (dijkstraStep G)^[k + 1] (Finset.univ, d₀) = dijkstraStep G st :=
      Function.iterate_succ_apply' (dijkstraStep G) k (Finset.univ, d₀)
    set u := (Finset.exists_min_image st.1 st.2 hne).choose
    have hu_mem : u ∈ st.1 := (Finset.exists_min_image st.1 st.2 hne).choose_spec.1
    have hu_min : ∀ w ∈ st.1, st.2 u ≤ st.2 w :=
      (Finset.exists_min_image st.1 st.2 hne).choose_spec.2
    let d' : V → ℝ := fun v ↦
      if G.nonnegDigraph.Adj u v then min (st.2 v) (st.2 u + G.weight u v) else st.2 v
    have hst' : (dijkstraStep G)^[k + 1] (Finset.univ, d₀) = (st.1.erase u, d') := by
      rw [hstep_eq]
      simp only [dijkstraStep, hne, ↓reduceDIte, u, d']
    have hd'_le : ∀ v : V, d' v ≤ st.2 v := by
      intro v
      simp only [d']
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hd'_scanned : ∀ s : V, s ∉ st.1.erase u → d' s = st.2 s := by
      intro s hs
      have hsu : st.2 s ≤ st.2 u := by
        by_cases heq : s = u
        · subst heq; exact le_rfl
        · have hsnot : s ∉ st.1 := fun hm ↦ hs (Finset.mem_erase.mpr ⟨heq, hm⟩)
          exact hmono s hsnot u hu_mem
      simp only [d']
      split_ifs with hus
      · exact min_eq_left (by linarith [hus.2])
      · rfl
    rw [hst']
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hu_mem, hcard]
      omega
    · intro v
      simp only [d']
      split_ifs with huv
      · refine le_min (hlow v) ?_
        have hctri := connectPotential_triangle G d₀ huv
        linarith [hlow u]
      · exact hlow v
    · intro v
      exact (hd'_le v).trans (hup v)
    · intro s hs v hv
      have hds : d' s = st.2 s := hd'_scanned s hs
      have hsu : st.2 s ≤ st.2 u := by
        by_cases heq : s = u
        · subst heq; exact le_rfl
        · exact hmono s (fun hm ↦ hs (Finset.mem_erase.mpr ⟨heq, hm⟩)) u hu_mem
      have huv_min : st.2 u ≤ st.2 v := hu_min v (Finset.mem_of_mem_erase hv)
      have hud' : st.2 u ≤ d' v := by
        simp only [d']
        split_ifs with huv
        · exact le_min huv_min (by linarith [huv.2])
        · exact huv_min
      linarith
    · intro s hs v hsv
      rw [hd'_scanned s hs]
      by_cases heq : s = u
      · subst heq
        simp only [d', hsv, ↓reduceIte]
        exact min_le_right _ _
      · have hsnot : s ∉ st.1 := fun hm ↦ hs (Finset.mem_erase.mpr ⟨heq, hm⟩)
        exact (hd'_le v).trans (htri s hsnot v hsv)

/-- **Algorithm `Connect` equivalence (`main.tex:369–385`)**: Extract-Min Dijkstra on `G⁺`
initialized with any potentials `d₀` equals `connectPotential G d₀`. -/
theorem connectDijkstra_eq_connectPotential (G : WeightedDigraph V) (d₀ : V → ℝ) :
    connectDijkstra G d₀ = connectPotential G d₀ := by
  obtain ⟨hcard, hlow, hup, _, htri⟩ := dijkstraStep_invariant G d₀ (Fintype.card V) le_rfl
  have hemp : ((dijkstraStep G)^[Fintype.card V] (Finset.univ, d₀)).1 = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  funext v
  apply le_antisymm
  · refine le_shortestDist_of_feasible G G.nonnegDigraph d₀ (connectDijkstra G d₀) hup ?_ v
    intro a b hab
    exact htri a (by rw [hemp]; exact Finset.notMem_empty a) b hab
  · exact hlow v

/-- Uniqueness criterion for `connectDijkstra G d₀`: any potential `g ≤ d₀` satisfying the
triangle inequality on `G⁺` and attained by `G⁺`-walks equals `connectDijkstra G d₀`. -/
theorem connectDijkstra_eq_of_feasible_attained (G : WeightedDigraph V) (d₀ g : V → ℝ)
    (hinit : ∀ v : V, g v ≤ d₀ v)
    (htri : ∀ u v : V, G.nonnegDigraph.Adj u v → g v ≤ g u + G.weight u v)
    (hatt : ∀ v : V, ∃ (u : V) (p : DirectedWalk G.nonnegDigraph u v),
      g v = d₀ u + G.walkWeight (p.map (fun h ↦ h.1))) :
    g = connectDijkstra G d₀ := by
  rw [connectDijkstra_eq_connectPotential]
  exact shortestDist_eq_of_feasible_attained G G.nonnegDigraph (fun h ↦ h.1)
    (nonneg_noNegCycle G) d₀ g hinit htri hatt

/-- **Lemma 4 (`\label{remains-nonnegative}`, `main.tex:414–422`)**: every arc with nonnegative
weight before `Connect` attains nonnegative reduced weight after `Connect`. -/
theorem lemma4_remains_nonnegative (G : WeightedDigraph V) (d₀ : V → ℝ) {u v : V}
    (huv : G.digraph.Adj u v) (hnn : 0 ≤ G.weight u v) :
    0 ≤ (G.reweight (connectDijkstra G d₀)).weight u v := by
  rw [connectDijkstra_eq_connectPotential]
  have htri := connectPotential_triangle G d₀ ⟨huv, hnn⟩
  simp only [WeightedDigraph.reweight_weight]
  linarith

/-- Potentials after `Expand` followed by `Connect` never fall below `min{δ[x], 0}`
(`main.tex:403`). -/
theorem capZero_deltaDist_le_connect_expand (G : WeightedDigraph V) (hG : G.NoNonposCycle) (v : V) :
    capZero (deltaDist G v) ≤ connectDijkstra G (expandPotential G) v := by
  rw [capZero_deltaDist_eq_shortestDist G hG.noNegativeCycle v, connectDijkstra_eq_connectPotential]
  obtain ⟨w, q, hqw⟩ := connectPotential_exists_walk G (expandPotential G) v
  obtain ⟨_, p, hpw⟩ := expandPotential_exists_walk G w
  have hcyc : ∀ (z : V) (c : DirectedWalk G.digraph z z),
      0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h)) := by
    intro z c hc
    rw [DirectedWalk.map_id]
    exact (G.noNegativeCycle_iff.mp hG.noNegativeCycle) z c hc
  have hwalk := shortestDist_le_walk G G.digraph (fun h ↦ h) hcyc (fun _ ↦ 0)
    ((p.map (fun h ↦ h.1)).append (q.map (fun h ↦ h.1)))
  rw [DirectedWalk.map_id, G.walkWeight_append, zero_add] at hwalk
  linarith

/-- Potentials after `Expand` followed by `Connect` are always nonpositive. -/
theorem connect_expand_nonpos (G : WeightedDigraph V) (v : V) :
    connectDijkstra G (expandPotential G) v ≤ 0 := by
  rw [connectDijkstra_eq_connectPotential]
  exact (shortestDist_le_init G G.nonnegDigraph (expandPotential G) v).trans
    (expandPotential_nonpos G v)

/-- **Lemma 3, part 1 (`\label{connect-shortest}`, `main.tex:397–400`)**: for any vertex `x`
reached by an optimal `G⁻`-prefix `p` from a negative origin in `G'` (in particular, every vertex
on the first snake of a path in `𝒯`), `d[x] = δ[x]` after `Expand` and `Connect`. -/
theorem lemma3_connect_shortest_first_snake (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u₀ x : V} (p : DirectedWalk G.admissibleDigraph u₀ x)
    (hopt : deltaDist G x = ((G.walkWeight (p.map (fun h ↦ h.1)) : ℝ) : WithTop ℝ)) :
    connectDijkstra G (expandPotential G) x = G.walkWeight (p.map (fun h ↦ h.1)) := by
  have hle_exp : expandPotential G x ≤ G.walkWeight (p.map (fun h ↦ h.1)) :=
    expandPotential_le_walk G hG p
  have hle_conn : connectDijkstra G (expandPotential G) x ≤ expandPotential G x := by
    rw [connectDijkstra_eq_connectPotential]
    exact shortestDist_le_init G G.nonnegDigraph (expandPotential G) x
  have hlow := capZero_deltaDist_le_connect_expand G hG x
  rw [hopt, capZero_coe, min_eq_left (G.walkWeight_nonpos_of_admissibleDigraph p)] at hlow
  linarith

/-- **Lemma 3, part 2 (`\label{connect-shortest}`, `main.tex:399–408`)**: walking along a
nonnegative segment `q` on `𝒯` from a settled vertex `x` (`d[x] = δ[x] ≤ 0`) to a vertex `y` with
`δ[y] ≤ 0`, `Connect` settles `d[y] = δ[y]` and drives every arc of `q` to reduced weight `0`,
connecting the first snake to the next snake. -/
theorem lemma3_connect_shortest_nonneg_segment (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {x y : V} {rx : ℝ} (q : DirectedWalk G.nonnegDigraph x y)
    (hdx : connectDijkstra G (expandPotential G) x = rx)
    (hopt : deltaDist G y = ((rx + G.walkWeight (q.map (fun h ↦ h.1)) : ℝ) : WithTop ℝ))
    (hry : rx + G.walkWeight (q.map (fun h ↦ h.1)) ≤ 0) :
    connectDijkstra G (expandPotential G) y = rx + G.walkWeight (q.map (fun h ↦ h.1)) ∧
      (G.reweight (connectDijkstra G (expandPotential G))).walkWeight (q.map (fun h ↦ h.1)) =
        0 := by
  set d := connectDijkstra G (expandPotential G)
  have hle_q : d y ≤ rx + G.walkWeight (q.map (fun h ↦ h.1)) := by
    have hd_eq : d = connectPotential G (expandPotential G) :=
      connectDijkstra_eq_connectPotential G (expandPotential G)
    rw [hd_eq] at hdx ⊢
    obtain ⟨w, pw, hpw⟩ := connectPotential_exists_walk G (expandPotential G) x
    have htot := connectPotential_le_walk G (expandPotential G) (pw.append q)
    rw [DirectedWalk.map_append, G.walkWeight_append] at htot
    linarith
  have hlow := capZero_deltaDist_le_connect_expand G hG y
  rw [hopt, capZero_coe, min_eq_left hry] at hlow
  have hdy : d y = rx + G.walkWeight (q.map (fun h ↦ h.1)) := le_antisymm hle_q hlow
  refine ⟨hdy, ?_⟩
  calc (G.reweight d).walkWeight (q.map (fun h ↦ h.1))
      = G.walkWeight (q.map (fun h ↦ h.1)) + d x - d y :=
        G.walkWeight_reweight d (q.map (fun h ↦ h.1))
    _ = 0 := by linarith

/-- **Lemma 3, part 3 (`\label{connect-shortest}`, `main.tex:410`)**: when `(u, v)` is an arc on
`𝒯` crossing from `δ[u] ≤ 0` (`d[u] = δ[u]`) to `δ[v] > 0`, `Connect` ends with `d[v] = 0` and
strictly positive reduced weight `ℓ_d(u, v) > 0` (converting the first snake into a passive
segment). -/
theorem lemma3_connect_shortest_passive_cut (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {u v : V} {ru : ℝ}
    (hdu : connectDijkstra G (expandPotential G) u = ru)
    (hopt : deltaDist G v = ((ru + G.weight u v : ℝ) : WithTop ℝ))
    (hpos : 0 < ru + G.weight u v) :
    connectDijkstra G (expandPotential G) v = 0 ∧
      0 < (G.reweight (connectDijkstra G (expandPotential G))).weight u v := by
  have hlow := capZero_deltaDist_le_connect_expand G hG v
  rw [hopt, capZero_coe, min_eq_right hpos.le] at hlow
  have hdv : connectDijkstra G (expandPotential G) v = 0 :=
    le_antisymm (connect_expand_nonpos G v) hlow
  refine ⟨hdv, ?_⟩
  simp only [WeightedDigraph.reweight_weight, hdu, hdv, sub_zero]
  linarith

end ConnectProcedure

/-! ### Adjust-Weights, Lemma 5, Snakes Algorithm, and Termination (`main.tex:425–481, 539–553`) -/

section SnakesAlgorithm

variable {V : Type*} [Fintype V]

/-- Potential computed in one iteration (`Expand` followed by `Connect`). -/
noncomputable def snakesStepPotential (G : WeightedDigraph V) : V → ℝ :=
  connectDijkstra G (expandPotential G)

/-- One full iteration of the Snakes Algorithm: `Expand`, `Connect`, and `Adjust-Weights`
(`main.tex:476–478`). -/
@[expose] noncomputable def snakesStep (G : WeightedDigraph V) : WeightedDigraph V :=
  G.reweight (snakesStepPotential G)

/-- Weight function after `r` iterations of the Snakes Algorithm. -/
noncomputable def snakesWeight (G : WeightedDigraph V) (r : ℕ) : V → V → ℝ :=
  (snakesStep^[r] G).weight

/-- Graph after `r` iterations of the Snakes Algorithm, keeping `G.digraph` definitionally. -/
@[expose] noncomputable def snakesIter (G : WeightedDigraph V) (r : ℕ) : WeightedDigraph V where
  digraph := G.digraph
  weight := snakesWeight G r

private theorem snakesStep_iterate_digraph (G : WeightedDigraph V) :
    ∀ r : ℕ, (snakesStep^[r] G).digraph = G.digraph
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact snakesStep_iterate_digraph G r

/-- `snakesIter G r` equals `snakesStep^[r] G`. -/
theorem snakesIter_eq_iterate (G : WeightedDigraph V) (r : ℕ) :
    snakesIter G r = snakesStep^[r] G :=
  WeightedDigraph.ext (snakesStep_iterate_digraph G r).symm rfl

/-- Zero iterations leave `G` unchanged. -/
@[simp]
theorem snakesIter_zero (G : WeightedDigraph V) : snakesIter G 0 = G := by
  rw [snakesIter_eq_iterate, Function.iterate_zero_apply]

/-- Arc weights after one `snakesStep` are reduced by `connectDijkstra G (expandPotential G)`. -/
theorem snakesStep_weight (G : WeightedDigraph V) (u v : V) :
    (snakesStep G).weight u v =
      G.weight u v + connectDijkstra G (expandPotential G) u -
        connectDijkstra G (expandPotential G) v := by
  rfl

/-- Stepping from iteration `r` to `r + 1`. -/
theorem snakesIter_succ (G : WeightedDigraph V) (r : ℕ) :
    snakesIter G (r + 1) = snakesStep (snakesIter G r) := by
  rw [snakesIter_eq_iterate, snakesIter_eq_iterate, Function.iterate_succ_apply']

/-- Arc weights after `r + 1` iterations satisfy the one-step reweighting identity. -/
theorem snakesIter_succ_weight (G : WeightedDigraph V) (r : ℕ) (u v : V) :
    (snakesIter G (r + 1)).weight u v =
      (snakesIter G r).weight u v +
        connectDijkstra (snakesIter G r) (expandPotential (snakesIter G r)) u -
        connectDijkstra (snakesIter G r) (expandPotential (snakesIter G r)) v := by
  rw [snakesIter_succ, snakesStep_weight]

/-- Number of directed arcs `m = |A|` of a finite weighted digraph `G`. -/
noncomputable def WeightedDigraph.arcCount (G : WeightedDigraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V ↦ G.digraph.Adj p.1 p.2).card

/-- Lower bound on `G.arcCount` via any injection from a finite index type `ι` into arcs of `G`. -/
theorem WeightedDigraph.card_le_arcCount {ι : Type*} [Fintype ι] (G : WeightedDigraph V)
    (f : ι → V × V) (hinj : Function.Injective f)
    (hadj : ∀ i : ι, G.digraph.Adj (f i).1 (f i).2) :
    Fintype.card ι ≤ G.arcCount := by
  classical
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun p : V × V ↦ G.digraph.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj i⟩
  calc Fintype.card ι = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ G.arcCount := Finset.card_le_card hsub

/-- Upper bound on `G.arcCount` via any surjection from a finite index type `ι` onto arcs of `G`. -/
theorem WeightedDigraph.arcCount_le_card {ι : Type*} [Fintype ι] (G : WeightedDigraph V)
    (f : ι → V × V) (hsurj : ∀ u v : V, G.digraph.Adj u v → ∃ i : ι, f i = (u, v)) :
    G.arcCount ≤ Fintype.card ι := by
  classical
  have hsub : (Finset.univ.filter fun p : V × V ↦ G.digraph.Adj p.1 p.2) ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨i, hi⟩ := hsurj p.1 p.2 (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  calc G.arcCount ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-- Cumulative potential applied during the first `r` iterations of the Snakes Algorithm. -/
noncomputable def snakesTotalPotential (G : WeightedDigraph V) : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | r + 1 => fun v ↦ snakesTotalPotential G r v + snakesStepPotential (snakesIter G r) v

/-- After `r` iterations, `snakesIter G r` is `G.reweight (snakesTotalPotential G r)`. -/
theorem snakesIter_eq_reweight (G : WeightedDigraph V) :
    ∀ r : ℕ, snakesIter G r = G.reweight (snakesTotalPotential G r)
  | 0 => by simp [snakesTotalPotential]
  | r + 1 =>
    calc snakesIter G (r + 1)
        = (snakesIter G r).reweight (snakesStepPotential (snakesIter G r)) := snakesIter_succ G r
      _ = (G.reweight (snakesTotalPotential G r)).reweight (snakesStepPotential (snakesIter G r)) :=
          congrArg (fun H ↦ H.reweight (snakesStepPotential (snakesIter G r)))
            (snakesIter_eq_reweight G r)
      _ = G.reweight (snakesTotalPotential G (r + 1)) := WeightedDigraph.reweight_reweight _ _ _

/-- **Lemma 5 (`\label{change-weights}`, `main.tex:446–456`)**: after `Expand`, `Connect`, and
`Adjust-Weights`, every arc that had nonnegative weight beforehand remains nonnegative. -/
theorem lemma5_change_weights (G : WeightedDigraph V) {u v : V}
    (huv : G.digraph.Adj u v) (hnn : 0 ≤ G.weight u v) :
    0 ≤ (snakesStep G).weight u v :=
  lemma4_remains_nonnegative G (expandPotential G) huv hnn

/-- Nonnegative arcs stay nonnegative across arbitrarily many iterations of the Snakes
Algorithm. -/
theorem snakesIter_nonneg_of_nonneg (G : WeightedDigraph V) {u v : V}
    (huv : G.digraph.Adj u v) (hnn : 0 ≤ G.weight u v) :
    ∀ r : ℕ, 0 ≤ (snakesIter G r).weight u v
  | 0 => hnn
  | r + 1 => by
    rw [snakesIter_succ]
    exact lemma5_change_weights (snakesIter G r) huv (snakesIter_nonneg_of_nonneg G huv hnn r)

/-- Absence of nonpositive cycles is preserved by every iteration of the Snakes Algorithm. -/
theorem snakesIter_noNonposCycle (G : WeightedDigraph V) (hG : G.NoNonposCycle) (r : ℕ) :
    (snakesIter G r).NoNonposCycle := by
  rw [snakesIter_eq_reweight]
  exact (G.noNonposCycle_reweight_iff _).mpr hG

end SnakesAlgorithm

section NegArcHelpers

variable {V : Type*}

private noncomputable def negArcIndicator (G : WeightedDigraph V) (u v : V) : ℕ := by
  classical
  exact if G.weight u v < 0 then 1 else 0

private theorem negArcIndicator_le_one (G : WeightedDigraph V) (u v : V) :
    negArcIndicator G u v ≤ 1 := by
  classical
  simp only [negArcIndicator]
  split_ifs <;> omega

private theorem negArcIndicator_eq_zero_iff (G : WeightedDigraph V) (u v : V) :
    negArcIndicator G u v = 0 ↔ 0 ≤ G.weight u v := by
  classical
  simp only [negArcIndicator]
  split_ifs with h
  · exact ⟨False.elim, fun hge ↦ absurd h (not_lt.mpr hge)⟩
  · push Not at h
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private noncomputable def negArcCount (G : WeightedDigraph V) :
    ∀ {u v : V}, DirectedWalk G.digraph u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ q => negArcIndicator G u w + negArcCount G q

private theorem negArcCount_le_length (G : WeightedDigraph V) :
    ∀ {u v : V} (p : DirectedWalk G.digraph u v), negArcCount G p ≤ p.length
  | _, _, .nil => by simp only [negArcCount, DirectedWalk.length_nil, le_refl]
  | u, _, .cons (v := w) _ q => by
    have ih := negArcCount_le_length G q
    have hind := negArcIndicator_le_one G u w
    simp only [negArcCount, DirectedWalk.length_cons]
    omega

private theorem walkWeight_nonneg_of_negArcCount_zero (G : WeightedDigraph V) :
    ∀ {u v : V} (p : DirectedWalk G.digraph u v), negArcCount G p = 0 → 0 ≤ G.walkWeight p
  | _, _, .nil, _ => by simp only [WeightedDigraph.walkWeight_nil, le_refl]
  | u, _, .cons (v := w) _ q, h0 => by
    simp only [negArcCount] at h0
    have hind0 : negArcIndicator G u w = 0 := by omega
    have hq0 : negArcCount G q = 0 := by omega
    have hnn : 0 ≤ G.weight u w := (negArcIndicator_eq_zero_iff G u w).mp hind0
    simp only [WeightedDigraph.walkWeight_cons]
    linarith [walkWeight_nonneg_of_negArcCount_zero G q hq0]

private theorem exists_last_neg_split (G : WeightedDigraph V) :
    ∀ {u v : V} (p : DirectedWalk G.digraph u v), 0 < negArcCount G p →
      ∃ (a b : V) (p₁ : DirectedWalk G.digraph u a), G.digraph.Adj a b ∧
        ∃ (p₂ : DirectedWalk G.nonnegDigraph b v),
          G.weight a b < 0 ∧
          negArcCount G p₁ < negArcCount G p ∧
          G.walkWeight p = G.walkWeight p₁ + G.weight a b + G.walkWeight (p₂.map (fun h ↦ h.1))
  | _, _, .nil, hpos => by simp [negArcCount] at hpos
  | u, _, .cons (v := w) huw q, hpos => by
    by_cases hqpos : 0 < negArcCount G q
    · obtain ⟨a, b, q₁, hab, p₂, hneg, hcnt, hwt⟩ := exists_last_neg_split G q hqpos
      refine ⟨a, b, .cons huw q₁, hab, p₂, hneg, ?_, ?_⟩
      · simp only [negArcCount]
        omega
      · simp only [WeightedDigraph.walkWeight_cons]
        linarith
    · have hq0 : negArcCount G q = 0 := Nat.eq_zero_of_not_pos hqpos
      have huw_neg : G.weight u w < 0 := by
        by_contra hge
        push Not at hge
        have hind0 : negArcIndicator G u w = 0 := (negArcIndicator_eq_zero_iff G u w).mpr hge
        simp only [negArcCount, hind0, hq0] at hpos
        omega
      have hq_nn : ∀ {x y : V} (r : DirectedWalk G.digraph x y), negArcCount G r = 0 →
          ∃ r' : DirectedWalk G.nonnegDigraph x y,
            G.walkWeight (r'.map (fun h ↦ h.1)) = G.walkWeight r := by
        intro x y r
        induction r with
        | nil =>
          intro _
          exact ⟨.nil, by simp only [DirectedWalk.map_nil, WeightedDigraph.walkWeight_nil]⟩
        | @cons x' y' z' hxy' r' ih =>
          intro hr0
          simp only [negArcCount] at hr0
          have hind0 : negArcIndicator G x' y' = 0 := by omega
          have hr'0 : negArcCount G r' = 0 := by omega
          have hnn' : 0 ≤ G.weight x' y' := (negArcIndicator_eq_zero_iff G x' y').mp hind0
          obtain ⟨q', hq'⟩ := ih hr'0
          let hadj' : G.nonnegDigraph.Adj x' y' := ⟨hxy', hnn'⟩
          refine ⟨.cons hadj' q', ?_⟩
          have hmc := DirectedWalk.map_cons
            (fun {_ _} (h : G.nonnegDigraph.Adj _ _) ↦ h.1) hadj' q'
          exact (congrArg G.walkWeight hmc).trans <|
            (G.walkWeight_cons hxy' _).trans <|
              (congrArg (G.weight x' y' + ·) hq').trans (G.walkWeight_cons hxy' r').symm
      obtain ⟨p₂, hp₂⟩ := hq_nn q hq0
      have hind_pos : 0 < negArcIndicator G u w := by
        by_contra h0
        have heq0 : negArcIndicator G u w = 0 := Nat.eq_zero_of_not_pos h0
        linarith [(negArcIndicator_eq_zero_iff G u w).mp heq0]
      refine ⟨u, w, .nil, huw, p₂, huw_neg, ?_, ?_⟩
      · simp only [negArcCount, hq0]; omega
      · simp only [WeightedDigraph.walkWeight_cons, WeightedDigraph.walkWeight_nil, zero_add, hp₂]

end NegArcHelpers

section SnakesTermination

variable {V : Type*} [Fintype V]

private theorem snakesTotalPotential_ge_shortestDist (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    :
    ∀ (r : ℕ) (v : V),
      shortestDist G G.digraph (fun _ ↦ 0) v ≤ snakesTotalPotential G r v
  | 0, v => shortestDist_le_init G G.digraph (fun _ ↦ 0) v
  | r + 1, v => by
    have hcyc : ∀ (z : V) (c : DirectedWalk G.digraph z z),
        0 < c.length → 0 ≤ G.walkWeight (c.map (fun h ↦ h)) := by
      intro z c hc
      rw [DirectedWalk.map_id]
      exact (G.noNegativeCycle_iff.mp hG.noNegativeCycle) z c hc
    have hlow : shortestDist (snakesIter G r) (snakesIter G r).digraph (fun _ ↦ 0) v ≤
        snakesStepPotential (snakesIter G r) v := by
      have h1 := capZero_deltaDist_le_connect_expand (snakesIter G r)
        (snakesIter_noNonposCycle G hG r) v
      rw [capZero_deltaDist_eq_shortestDist (snakesIter G r)
        (snakesIter_noNonposCycle G hG r).noNegativeCycle v] at h1
      exact h1
    obtain ⟨u, p, hpu⟩ := shortestDist_exists_walk (snakesIter G r) (snakesIter G r).digraph
      (fun h ↦ h) (fun _ ↦ 0) v
    rw [DirectedWalk.map_id, zero_add] at hpu
    let pG : DirectedWalk G.digraph u v := p
    have h1 : (snakesIter G r).walkWeight p =
        (G.reweight (snakesTotalPotential G r)).walkWeight pG :=
      ((snakesIter G r).walkWeight_eq_weightAux p).trans <|
        (congrArg (fun w ↦ pG.weightAux w)
          (congrArg WeightedDigraph.weight (snakesIter_eq_reweight G r))).trans
          ((G.reweight (snakesTotalPotential G r)).walkWeight_eq_weightAux pG).symm
    have hpu' : shortestDist (snakesIter G r) (snakesIter G r).digraph (fun _ ↦ 0) v =
        G.walkWeight pG + snakesTotalPotential G r u - snakesTotalPotential G r v :=
      hpu.trans (h1.trans (G.walkWeight_reweight (snakesTotalPotential G r) pG))
    have hih := snakesTotalPotential_ge_shortestDist G hG r u
    obtain ⟨_, pw, hpw⟩ := shortestDist_exists_walk G G.digraph (fun h ↦ h) (fun _ ↦ 0) u
    have htot := shortestDist_le_walk G G.digraph (fun h ↦ h) hcyc (fun _ ↦ 0) (pw.append pG)
    rw [DirectedWalk.map_id, G.walkWeight_append] at htot
    rw [DirectedWalk.map_id] at hpw
    simp only [snakesTotalPotential]
    linarith

private theorem snakesTotalPotential_antitone (G : WeightedDigraph V) (r : ℕ) (v : V) :
    snakesTotalPotential G (r + 1) v ≤ snakesTotalPotential G r v := by
  simp only [snakesTotalPotential, snakesStepPotential]
  linarith [connect_expand_nonpos (snakesIter G r) v]

private theorem snakesTotalPotential_settled_of_negArcCount (G : WeightedDigraph V)
    (hG : G.NoNonposCycle) :
    ∀ (k : ℕ) {u v : V} (p : DirectedWalk G.digraph u v),
      negArcCount G p ≤ k →
      snakesTotalPotential G k v ≤ G.walkWeight p
  | 0, _, _, p, hcnt => by
    have h0 : negArcCount G p = 0 := Nat.le_zero.mp hcnt
    simpa [snakesTotalPotential] using walkWeight_nonneg_of_negArcCount_zero G p h0
  | k + 1, _, v, p, hcnt => by
    by_cases hp0 : negArcCount G p = 0
    · have h0 := snakesTotalPotential_settled_of_negArcCount G hG k p (by omega)
      exact (snakesTotalPotential_antitone G k v).trans h0
    · obtain ⟨a, b, p₁, hab, p₂, _, hcnt₁, hwt⟩ :=
        exists_last_neg_split G p (Nat.pos_of_ne_zero hp0)
      have hih_a : snakesTotalPotential G k a ≤ G.walkWeight p₁ :=
        snakesTotalPotential_settled_of_negArcCount G hG k p₁ (by omega)
      set Gk := snakesIter G k
      have hGk_no : Gk.NoNonposCycle := snakesIter_noNonposCycle G hG k
      have hGk_rw : Gk = G.reweight (snakesTotalPotential G k) := snakesIter_eq_reweight G k
      have hstep_b : snakesStepPotential Gk b ≤ Gk.weight a b := by
        by_cases hneg : Gk.weight a b ≤ 0
        · have hexp : expandPotential Gk b ≤ Gk.weight a b := by
            have htri := expandPotential_triangle Gk hGk_no ⟨hab, hneg⟩
            linarith [expandPotential_nonpos Gk a]
          have hconn : snakesStepPotential Gk b ≤ expandPotential Gk b := by
            simp only [snakesStepPotential, connectDijkstra_eq_connectPotential]
            exact shortestDist_le_init Gk Gk.nonnegDigraph (expandPotential Gk) b
          linarith
        · push Not at hneg
          have hconn : snakesStepPotential Gk b ≤ snakesStepPotential Gk a + Gk.weight a b := by
            simp only [snakesStepPotential, connectDijkstra_eq_connectPotential]
            exact connectPotential_triangle Gk (expandPotential Gk) ⟨hab, hneg.le⟩
          have ha_np : snakesStepPotential Gk a ≤ 0 := connect_expand_nonpos Gk a
          linarith
      let hp₂_Gk : DirectedWalk Gk.nonnegDigraph b v :=
        p₂.map (D₂ := Gk.nonnegDigraph) (fun h ↦ ⟨h.1, snakesIter_nonneg_of_nonneg G h.1 h.2 k⟩)
      have hstep_v : snakesStepPotential Gk v ≤
          snakesStepPotential Gk b + Gk.walkWeight (hp₂_Gk.map (fun h ↦ h.1)) := by
        simp only [snakesStepPotential, connectDijkstra_eq_connectPotential]
        obtain ⟨_, pw, hpw⟩ := connectPotential_exists_walk Gk (expandPotential Gk) b
        have htot := connectPotential_le_walk Gk (expandPotential Gk) (pw.append hp₂_Gk)
        rw [DirectedWalk.map_append, Gk.walkWeight_append] at htot
        linarith
      have hwt_p₂ : Gk.walkWeight (hp₂_Gk.map (fun h ↦ h.1)) =
          G.walkWeight (p₂.map (fun h ↦ h.1)) +
            snakesTotalPotential G k b - snakesTotalPotential G k v :=
        (Gk.walkWeight_map_eq_weightAux (fun {_ _} (h : Gk.nonnegDigraph.Adj _ _) ↦ h.1)
          hp₂_Gk).trans <|
          (DirectedWalk.weightAux_map Gk.weight _ p₂).trans <|
            (congrArg (fun w ↦ p₂.weightAux w) (congrArg WeightedDigraph.weight hGk_rw)).trans <|
              ((G.reweight (snakesTotalPotential G k)).walkWeight_map_eq_weightAux
                (fun {_ _} (h : G.nonnegDigraph.Adj _ _) ↦ h.1) p₂).symm.trans
                (G.walkWeight_reweight (snakesTotalPotential G k) (p₂.map (fun h ↦ h.1)))
      have hwt_ab : Gk.weight a b =
          G.weight a b + snakesTotalPotential G k a - snakesTotalPotential G k b := by
        rw [hGk_rw, WeightedDigraph.reweight_weight]
      simp only [snakesTotalPotential]
      linarith

/-- **Unconditional correctness & `|V|`-iteration termination of the Snakes Algorithm**: on any
finite weighted digraph `G` without nonpositive cycles, after `Fintype.card V` iterations the
Snakes Algorithm produces an equivalent graph (`snakesIter G (Fintype.card V) = G.reweight Φ`)
whose arc weights are all nonnegative. -/
theorem snakes_terminates_in_card_steps (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    (snakesIter G (Fintype.card V)).AllNonneg := by
  have hphi : snakesTotalPotential G (Fintype.card V) = fun x ↦ capZero (deltaDist G x) := by
    funext v
    rw [capZero_deltaDist_eq_shortestDist G hG.noNegativeCycle v]
    apply le_antisymm
    · obtain ⟨_, p, hplen, hpw⟩ := shortestDist_exists_walk_le_card G G.digraph (fun h ↦ h)
        (fun _ ↦ 0) v
      rw [DirectedWalk.map_id, zero_add] at hpw
      rw [hpw]
      exact snakesTotalPotential_settled_of_negArcCount G hG (Fintype.card V) p
        ((negArcCount_le_length G p).trans hplen)
    · exact snakesTotalPotential_ge_shortestDist G hG (Fintype.card V) v
  rw [snakesIter_eq_reweight G (Fintype.card V), hphi]
  exact lemma1_potentials G hG.noNegativeCycle

/-- Exact number of `while (G still has negative arcs)` iterations executed by Algorithm 7
(The Snakes Algorithm, `main.tex:469–481`). -/
noncomputable def snakesIterations (G : WeightedDigraph V) (hG : G.NoNonposCycle) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card V, snakes_terminates_in_card_steps G hG⟩ :
    ∃ r : ℕ, (snakesIter G r).AllNonneg)

/-- After `snakesIterations G hG` iterations, all arcs have nonnegative weight. -/
theorem snakesIterations_spec (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    (snakesIter G (snakesIterations G hG)).AllNonneg := by
  classical
  exact Nat.find_spec (⟨Fintype.card V, snakes_terminates_in_card_steps G hG⟩ :
    ∃ r : ℕ, (snakesIter G r).AllNonneg)

/-- Before `snakesIterations G hG`, the graph still has at least one negative arc. -/
theorem snakesIterations_min (G : WeightedDigraph V) (hG : G.NoNonposCycle) {r : ℕ}
    (hr : r < snakesIterations G hG) : (snakesIter G r).HasNegativeArc := by
  classical
  have hnot := Nat.find_min (⟨Fintype.card V, snakes_terminates_in_card_steps G hG⟩ :
    ∃ k : ℕ, (snakesIter G k).AllNonneg) hr
  by_contra hno
  exact hnot ((WeightedDigraph.not_hasNegativeArc_iff_allNonneg _).mp hno)

/-- The Snakes Algorithm always executes at most `Fintype.card V` iterations. -/
theorem snakesIterations_le_card (G : WeightedDigraph V) (hG : G.NoNonposCycle) :
    snakesIterations G hG ≤ Fintype.card V := by
  classical
  exact Nat.find_min' _ (snakes_terminates_in_card_steps G hG)

/-- Exact characterization of `snakesIterations G hG = k`. -/
theorem snakesIterations_eq_iff (G : WeightedDigraph V) (hG : G.NoNonposCycle) (k : ℕ) :
    snakesIterations G hG = k ↔
      (snakesIter G k).AllNonneg ∧ ∀ r : ℕ, r < k → (snakesIter G r).HasNegativeArc := by
  constructor
  · intro heq
    subst heq
    exact ⟨snakesIterations_spec G hG, fun r hr ↦ snakesIterations_min G hG hr⟩
  · rintro ⟨hall, hneg⟩
    apply le_antisymm
    · classical exact Nat.find_min' _ hall
    · by_contra hlt
      push Not at hlt
      exact (WeightedDigraph.not_hasNegativeArc_iff_allNonneg _).mpr
        (snakesIterations_spec G hG) (hneg _ hlt)

/-- One iteration of the literal Improved Snakes Algorithm (Algorithm 8, `main.tex:539–553`),
repeating `Expand` `c` times without intermediate `Adjust-Weights`, followed by `Connect` and
`Adjust-Weights`. -/
noncomputable def improvedSnakesStepLiteral (G : WeightedDigraph V) (c : ℕ) :
    WeightedDigraph V :=
  let dExp := (shortestDist G G.admissibleDigraph)^[c] (fun _ ↦ 0)
  G.reweight (connectDijkstra G dExp)

/-- Because `Expand` without intermediate weight adjustment is idempotent, repeating it `c ≥ 1`
times in literal Algorithm 8 (`main.tex:546–550`) produces the exact same step as Algorithm 7. -/
theorem improvedSnakesStepLiteral_eq_snakesStep (G : WeightedDigraph V) (hG : G.NoNonposCycle)
    {c : ℕ} (hc : 1 ≤ c) :
    improvedSnakesStepLiteral G c = snakesStep G := by
  have hd : (shortestDist G G.admissibleDigraph)^[c] (fun _ ↦ 0) = expandPotential G := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hc
    clear hc
    induction m with
    | zero => rfl
    | succ _ ih =>
      rw [Function.iterate_succ_apply', ih]
      exact expandPotential_idempotent G hG
  simp only [improvedSnakesStepLiteral, hd, snakesStep, snakesStepPotential]

/-- One iteration of the weight-adjusting variant of the Improved Snakes Algorithm (Algorithm 8,
`main.tex:539–553`): performing `c - 1` preliminary `Expand` + `Adjust-Weights` passes, then one
final `Expand`, `Connect`, and `Adjust-Weights`. -/
noncomputable def improvedSnakesStepWithAdjust (G : WeightedDigraph V) (c : ℕ) :
    WeightedDigraph V :=
  let G' := (fun H : WeightedDigraph V ↦ H.reweight (expandPotential H))^[c - 1] G
  snakesStep G'

/-- When `c = 1`, the weight-adjusting Improved Snakes step coincides with `snakesStep`
(`main.tex:560`). -/
@[simp]
theorem improvedSnakesStepWithAdjust_one (G : WeightedDigraph V) :
    improvedSnakesStepWithAdjust G 1 = snakesStep G := by
  rfl

end SnakesTermination

end Papers.arxiv_2410_23383
