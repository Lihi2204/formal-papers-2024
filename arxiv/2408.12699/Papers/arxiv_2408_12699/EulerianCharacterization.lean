module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Silberger, "Eulerian Directed
   Multigraphs", arXiv:2408.12699v1, https://arxiv.org/abs/2408.12699. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.EulerianTrails
public import Papers.arxiv_2408_12699.Defs

import Mathlib.Tactic.FinCases

/-!
# Characterizations and Operations on Eulerian Directed Multigraphs

Formalizes the main theorems, propositions, corollaries, proof reductions, and counterexamples of
the Abstract and Section 2 of Donald Silberger, *Eulerian Directed Multigraphs*
(`arXiv:2408.12699v1`), under standard Lean axioms on `DirectedMultigraph V E` and `Graph V E`.

## Main declarations

- `Papers.«arxiv-2408.12699».isBalanced_twoWay`,
  `Papers.«arxiv-2408.12699».isStronglyConnected_twoWay`,
  `Papers.«arxiv-2408.12699».isCircuitEulerian_twoWay`,
  `Papers.«arxiv-2408.12699».IsTwoWay.isCircuitEulerian`: degree balance, strong connectivity,
  and circuit-Eulerianity of two-way multidigraphs $\overline{G}$ engendered by finite connected
  nontrivial multigraphs $G$.
- `Papers.«arxiv-2408.12699».isStronglyConnected_of_isConnected_of_outDegree_eq_inDegree`,
  `Papers.«arxiv-2408.12699».isCircuitEulerian_iff_isStronglyConnected_and_outDegree_eq_inDegree`,
  `Papers.«arxiv-2408.12699».isCircuitEulerian_iff_forall_outDegree_eq_inDegree`,
  `Papers.«arxiv-2408.12699».amalgamate_isEulerianDicircuit`,
  `Papers.«arxiv-2408.12699».clark_subdivision_card_and_isCircuitEulerian`: necessary and
  sufficient conditions for a finite connected nontrivial multidigraph to be circuit-Eulerian,
  dicircuit amalgamation across edge-disjoint unions, and Clark's barycentric arc-subdivision
  reduction to simple directed graphs.
- `Papers.«arxiv-2408.12699».corollary_6_pathEulerian_iff`,
  `Papers.«arxiv-2408.12699».corollary_6_pathEulerian_iff_add_one`,
  `Papers.«arxiv-2408.12699».isPathEulerian_iff_of_isConnected`,
  `Papers.«arxiv-2408.12699».isPathEulerian_iff_adjoin_return_edge`,
  `Papers.«arxiv-2408.12699».counterexample_abstract_item2_not_stronglyConnected`:
  characterizations of path-Eulerian multidigraphs under strong connectivity and under weak
  connectivity, equivalence with adjoining a return diedge $e \to b$, and the two-vertex single-arc
  counterexample $0 \to 1$ to the strong-connectivity clause in Abstract item 2.
- `Papers.«arxiv-2408.12699».outDegree_eq_sum_edgeMultiplicity_eq_inDegree_of_isSymm`,
  `Papers.«arxiv-2408.12699».nonempty_walk_iff_edgeMultiplicity_or_chain`,
  `Papers.«arxiv-2408.12699».proposition_9_isTwoWay_iff`: characterization of connected nontrivial
  two-way multidigraphs on `Fin n` via symmetry of $\mathbf{M}_\Gamma$ and positive multiplicity
  chains, together with the row/column sum degree identity.
- `Papers.«arxiv-2408.12699».proposition_10_disjointUnion_isPathEulerian`,
  `Papers.«arxiv-2408.12699».proposition_11_disjointUnion_isCircuitEulerian`,
  `Papers.«arxiv-2408.12699».disjointUnion_isCircuitEulerian_of_isEulerianDipath`,
  `Papers.«arxiv-2408.12699».counterexample_proposition_11_degree_typo`: transitions between
  circuit-Eulerian and path-Eulerian multidigraphs by adjoining edge-disjoint dipaths between
  distinct vertices, plus a strongly connected three-diedge counterexample to the unedited degree
  equation $\eta_\Gamma(e) - \tau_\Gamma(b) = 1$ in Proposition 11.
- `Papers.«arxiv-2408.12699».benchmark_section2_nonvacuity`: joint intended-domain witness on
  `Fin 4` with parallel edges and a self-loop simultaneously inhabiting all Section 2 results.

## Source correspondence

- Abstract, item 1 and Section 2, Theorem 5 (including dicircuits amalgamation and Clark's
  subdivision proof): `isCircuitEulerian_iff_isStronglyConnected_and_outDegree_eq_inDegree`,
  `isCircuitEulerian_iff_forall_outDegree_eq_inDegree`, `amalgamate_isEulerianDicircuit`,
  `clark_subdivision_card_and_isCircuitEulerian`, `isCircuitEulerian_via_clark_subdivision`.
- Abstract, item 2 and Section 2, Corollary 6: `corollary_6_pathEulerian_iff`,
  `corollary_6_pathEulerian_iff_add_one`, `isPathEulerian_iff_of_isConnected`,
  `isPathEulerian_iff_adjoin_return_edge`, `counterexample_abstract_item2_not_stronglyConnected`.
- Section 2, Proposition 3: `isBalanced_twoWay`, `isStronglyConnected_twoWay`,
  `isCircuitEulerian_twoWay`, `IsTwoWay.isCircuitEulerian`.
- Section 2, Proposition 9 and the displayed degree-sum identity following it:
  `outDegree_eq_sum_edgeMultiplicity_eq_inDegree_of_isSymm`,
  `nonempty_walk_iff_edgeMultiplicity_or_chain`, `proposition_9_isTwoWay_iff`,
  `proposition_9_isTwoWay_iff_symm_and_chain`.
- Section 2, Propositions 10 & 11: `proposition_10_disjointUnion_isPathEulerian`,
  `proposition_11_disjointUnion_isCircuitEulerian`,
  `proposition_11_disjointUnion_isCircuitEulerian_add_one`,
  `disjointUnion_isCircuitEulerian_of_isEulerianDipath`,
  `counterexample_proposition_11_degree_typo`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2408_12699

/-! ### Bridge to `DirectedMultigraph` Eulerian Trails and Dicircuit Amalgamation -/

section BridgeAndAmalgamation

variable {V E E₁ E₂ : Type*}

/-- A vertex `v` is non-isolated in `Δ` if and only if it is active in `Δ`. -/
theorem not_isIsolated_iff_isActive (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V]
    (v : V) : ¬ IsIsolated Δ v ↔ Δ.IsActive v := by
  rw [isIsolated_def, degree_def, outDegree_def, inDegree_def,
    Δ.isActive_iff_outdeg_add_indeg_pos]; omega

/-- Every finite connected multidigraph whose out-degree equals its in-degree at every vertex is
strongly connected. -/
theorem isStronglyConnected_of_isConnected_of_outDegree_eq_inDegree [Finite V] [Fintype E]
    [DecidableEq V] {Δ : DirectedMultigraph V E} (hconn : IsConnected Δ)
    (hdeg : ∀ x : V, outDegree Δ x = inDegree Δ x) : IsStronglyConnected Δ := by
  have hbal : Δ.IsBalanced := fun x ↦ by rw [← outDegree_def, ← inDegree_def, hdeg x]
  rw [isStronglyConnected_iff_forall_nonempty_walk]
  exact fun x y ↦ hbal.reaches_iff_toGraph_reachable.mpr
    (((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp))

/-- Every directed walk between distinct vertices `b ≠ e` has length at least `1`. -/
theorem one_le_length_of_ne {Δ : DirectedMultigraph V E} {b e : V} (hbe : b ≠ e)
    (p : Δ.Walk b e) : 1 ≤ p.length := by
  cases p with | nil => exact absurd rfl hbe | cons _ _ => exact Nat.succ_pos _

/-- Every Eulerian dipath has length at least `1`. -/
theorem IsEulerianDipath.one_le_length {Δ : DirectedMultigraph V E} {b e : V}
    {p : Δ.Walk b e} (hp : IsEulerianDipath Δ p) : 1 ≤ p.length :=
  one_le_length_of_ne ((isEulerianDipath_iff Δ p).mp hp).1 p

/-- Concatenating an Eulerian trail of `Γ₁` from `s` to `u` with an Eulerian trail of `Γ₂` from
`u` to `t` produces an Eulerian trail of `disjointUnion Γ₁ Γ₂` from `s` to `t`. -/
theorem isEulerianTrail_disjointUnion_comp {Γ₁ : DirectedMultigraph V E₁}
    {Γ₂ : DirectedMultigraph V E₂} {s u t : V} {p₁ : Γ₁.Walk s u} {p₂ : Γ₂.Walk u t}
    (hp₁ : Γ₁.IsEulerianTrail p₁) (hp₂ : Γ₂.IsEulerianTrail p₂) :
    (disjointUnion Γ₁ Γ₂).IsEulerianTrail
      ((liftWalkLeft Γ₁ Γ₂ p₁).comp (liftWalkRight Γ₁ Γ₂ p₂)) := by
  rw [DirectedMultigraph.isEulerianTrail_iff] at hp₁ hp₂ ⊢
  rw [DirectedMultigraph.Walk.edgeList_comp, edgeList_liftWalkLeft, edgeList_liftWalkRight]
  refine ⟨List.Nodup.append (hp₁.1.map Sum.inl_injective) (hp₂.1.map Sum.inr_injective) ?_, ?_⟩
  · intro x hx hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, -, hxy⟩ := List.mem_map.mp hy
    cases hxy
  · rintro (e₁ | e₂)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hp₁.2 e₁))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hp₂.2 e₂))

/-- Dicircuit amalgamation across an edge-disjoint union: if `c₁` is an Eulerian dicircuit of `Γ₁`
based at `v` and `c₂` is an Eulerian dicircuit of `Γ₂` visiting `v`, rotating `c₂` to `v` and
splicing yields an Eulerian dicircuit of `disjointUnion Γ₁ Γ₂` based at `v`. -/
theorem amalgamate_isEulerianDicircuit {Γ₁ : DirectedMultigraph V E₁}
    {Γ₂ : DirectedMultigraph V E₂} {v u : V} {c₁ : Γ₁.Walk v v} {c₂ : Γ₂.Walk u u}
    (hc₁ : IsEulerianDicircuit Γ₁ c₁) (hc₂ : IsEulerianDicircuit Γ₂ c₂)
    (hv : v ∈ c₂.vertices) :
    ∃ c : (disjointUnion Γ₁ Γ₂).Walk v v,
      IsEulerianDicircuit (disjointUnion Γ₁ Γ₂) c := by
  obtain ⟨c₂', hc₂'⟩ := hc₂.exists_at_of_mem_vertices hv
  refine ⟨(liftWalkLeft Γ₁ Γ₂ c₁).comp (liftWalkRight Γ₁ Γ₂ c₂'), ?_⟩
  rw [isEulerianDicircuit_iff] at hc₁ hc₂' ⊢
  exact isEulerianTrail_disjointUnion_comp hc₁ hc₂'

end BridgeAndAmalgamation

/-! ### Two-Way Multidigraphs and Proposition 3 -/

section TwoWayEulerian

variable {V E : Type*}

/-- Every vertex in a finite-edge two-way multidigraph has equal in-degree and out-degree. -/
theorem IsTwoWay.inDegree_eq_outDegree {Γ : DirectedMultigraph V E} [Fintype E] [DecidableEq V]
    (h : IsTwoWay Γ) (x : V) : inDegree Γ x = outDegree Γ x := by
  obtain ⟨σ, hinv, hsrc_σ, -⟩ := (isTwoWay_iff_exists_involution Γ).mp h
  have htgt_σ : ∀ e : E, Γ.tgt (σ e) = Γ.src e := fun e ↦ by
    have hs := hsrc_σ (σ e); rw [hinv] at hs; exact hs.symm
  rw [inDegree_def, outDegree_def, DirectedMultigraph.indeg_def, DirectedMultigraph.outdeg_def]
  refine Finset.card_bij (fun e _ ↦ σ e)
    (fun e he ↦ ?_) (fun _ _ _ _ hσ ↦ σ.injective hσ) (fun e he ↦ ⟨σ e, ?_, hinv e⟩)
  · rw [DirectedMultigraph.mem_inEdges] at he; rw [DirectedMultigraph.mem_outEdges, hsrc_σ, he]
  · rw [DirectedMultigraph.mem_outEdges] at he; rw [DirectedMultigraph.mem_inEdges, htgt_σ, he]

/-- At every vertex of the two-way multidigraph $\overline{G}$, in-degree equals out-degree. -/
theorem isBalanced_twoWay (G : Graph V E) [Fintype (TwoWayEdge G)] [DecidableEq V(G)]
    (x : V(G)) : inDegree (twoWay G) x = outDegree (twoWay G) x :=
  (isTwoWay_twoWay G).inDegree_eq_outDegree x

/-- The two-way multidigraph $\overline{G}$ satisfies `DirectedMultigraph.IsBalanced`. -/
theorem twoWay_isBalanced (G : Graph V E) [Fintype (TwoWayEdge G)] [DecidableEq V(G)] :
    (twoWay G).IsBalanced :=
  fun x ↦ by rw [← inDegree_def, ← outDegree_def]; exact isBalanced_twoWay G x

private theorem graph_walk_nonempty_twoWay_walk {G : Graph V E} {u v : V}
    (w : G.Walk u v) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    Nonempty ((twoWay G).Walk ⟨u, hu⟩ ⟨v, hv⟩) := by
  induction w with
  | nil => exact ⟨.nil _⟩
  | cons e hlink _ ih =>
    obtain ⟨p⟩ := ih hlink.right_mem hv
    let step : (twoWay G).Arrow ⟨_, hu⟩ ⟨_, hlink.right_mem⟩ :=
      (twoWayHomEquiv G ⟨_, hu⟩ ⟨_, hlink.right_mem⟩).symm ⟨e, hlink⟩
    exact ⟨((TauCeti.ArrowWalk.nil ⟨_, hu⟩).cons step).comp p⟩

/-- Whenever an undirected multigraph `G` is connected, its two-way multidigraph $\overline{G}$ is
strongly connected. -/
theorem isStronglyConnected_twoWay {G : Graph V E} (hconn : G.Connected) :
    IsStronglyConnected (twoWay G) := by
  rw [isStronglyConnected_iff_forall_nonempty_walk]; intro x y
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hconn.reachable x.2 y.2)
  exact graph_walk_nonempty_twoWay_walk w x.2 y.2

/-- Every finite connected nontrivial two-way multidigraph is circuit-Eulerian. -/
theorem IsTwoWay.isCircuitEulerian [Finite V] [Finite E] {Γ : DirectedMultigraph V E}
    (hconn : IsConnected Γ) (hnt : IsNontrivial Γ) (htw : IsTwoWay Γ) :
    IsCircuitEulerian Γ := by
  classical
  cases nonempty_fintype E
  obtain ⟨e₀⟩ := (isNontrivial_iff Γ).mp hnt
  have hbal : Γ.IsBalanced := fun x ↦ by
    rw [← inDegree_def, ← outDegree_def]; exact htw.inDegree_eq_outDegree x
  have hreach : ∀ u : V, Γ.IsActive u → Γ.toGraph.Reachable (Γ.src e₀) u :=
    fun u _ ↦ ((isConnected_iff Γ).mp hconn).reachable (by simp) (by simp)
  obtain ⟨p, hp⟩ := (Γ.exists_closed_isEulerianTrail_iff (Γ.src e₀)).mpr ⟨hbal, hreach⟩
  exact (isCircuitEulerian_def Γ).mpr ⟨Γ.src e₀, p, (isEulerianDicircuit_iff Γ p).mpr hp⟩

/-- For every finite connected nontrivial multigraph `G`, the two-way multidigraph $\overline{G}$
is circuit-Eulerian. -/
theorem isCircuitEulerian_twoWay (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hnt : IsNontrivialMultigraph G) : IsCircuitEulerian (twoWay G) :=
  (isTwoWay_twoWay G).isCircuitEulerian ((isConnected_twoWay_iff G).mpr hconn)
    ((isNontrivial_twoWay_iff G).mpr hnt)

end TwoWayEulerian

/-! ### Circuit-Eulerian Characterization and Clark's Subdivision Reduction -/

section CircuitEulerianCharacterization

variable {V E : Type*}

/-- A finite, connected, nontrivial multidigraph `Δ` is circuit-Eulerian if and only if it is
strongly connected and $\tau_\Delta(x) = \eta_\Delta(x)$ for every vertex `x`. -/
theorem isCircuitEulerian_iff_isStronglyConnected_and_outDegree_eq_inDegree
    [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) (hnt : IsNontrivial Δ) :
    IsCircuitEulerian Δ ↔
      IsStronglyConnected Δ ∧ ∀ x : V, outDegree Δ x = inDegree Δ x := by
  constructor
  · intro heul
    refine ⟨heul.isStronglyConnected_of_isConnected hconn, fun x ↦ ?_⟩
    obtain ⟨_, _, hc⟩ := (isCircuitEulerian_def Δ).mp heul
    exact hc.outDegree_eq_inDegree x
  · rintro ⟨-, hdeg⟩
    obtain ⟨e₀⟩ := (isNontrivial_iff Δ).mp hnt
    have hbal : Δ.IsBalanced := fun x ↦ by rw [← outDegree_def, ← inDegree_def, hdeg x]
    have hreach : ∀ u : V, Δ.IsActive u → Δ.toGraph.Reachable (Δ.src e₀) u :=
      fun u _ ↦ ((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp)
    obtain ⟨p, hp⟩ := (Δ.exists_closed_isEulerianTrail_iff (Δ.src e₀)).mpr ⟨hbal, hreach⟩
    exact (isCircuitEulerian_def Δ).mpr ⟨Δ.src e₀, p, (isEulerianDicircuit_iff Δ p).mpr hp⟩

/-- Strengthened circuit-Eulerian characterization on a finite connected multidigraph: degree
balance $\tau_\Delta(x) = \eta_\Delta(x)$ alone is equivalent to `IsCircuitEulerian Δ` (since
connectivity and balance already force strong connectivity). -/
theorem isCircuitEulerian_iff_forall_outDegree_eq_inDegree [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) :
    IsCircuitEulerian Δ ↔ ∀ x : V, outDegree Δ x = inDegree Δ x := by
  rw [isCircuitEulerian_def]
  constructor
  · rintro ⟨_, _, hc⟩ x; exact hc.outDegree_eq_inDegree x
  · intro hdeg
    obtain ⟨v₀⟩ := hconn.nonempty_vertex
    have hbal : Δ.IsBalanced := fun x ↦ by rw [← outDegree_def, ← inDegree_def, hdeg x]
    have hreach : ∀ u : V, Δ.IsActive u → Δ.toGraph.Reachable v₀ u :=
      fun u _ ↦ ((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp)
    obtain ⟨p, hp⟩ := (Δ.exists_closed_isEulerianTrail_iff v₀).mpr ⟨hbal, hreach⟩
    exact ⟨v₀, p, (isEulerianDicircuit_iff Δ p).mpr hp⟩

/-- The barycentric arc-subdivision digraph `Δ.subdivide` has $2 |\overrightarrow{E}_\Delta|$
directed arcs. -/
theorem subdivide_arcCount_eq_two_mul_card [Fintype V] [Fintype E] (Δ : DirectedMultigraph V E) :
    Δ.subdivide.arcCount = 2 * Fintype.card E := by
  rw [Digraph.arcCount_eq_card_sigmaAdjHom, Nat.card_congr Δ.subdivideArrowEquiv,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- A multidigraph `Δ` is circuit-Eulerian if and only if its barycentric arc-subdivision simple
digraph `Δ.subdivide` admits a closed Eulerian trail at some vertex `x : V ⊕ E`. -/
theorem isCircuitEulerian_iff_subdivide_exists_isEulerianTrail (Δ : DirectedMultigraph V E) :
    IsCircuitEulerian Δ ↔
      ∃ x : V ⊕ E, ∃ q : TauCeti.ArrowWalk Δ.subdivide.AdjHom x x,
        Δ.subdivide.IsEulerianTrail q := by
  rw [isCircuitEulerian_def]
  constructor
  · rintro ⟨v, p, hp⟩
    refine ⟨Sum.inl v, DirectedMultigraph.Walk.subdivide p, ?_⟩
    exact (DirectedMultigraph.Walk.subdivide_isEulerianTrail_iff p).mpr
      ((isEulerianDicircuit_iff Δ p).mp hp)
  · rintro ⟨v | e, q, hq⟩
    · refine ⟨v, (DirectedMultigraph.Walk.subdivideEquiv Δ v v).symm q, ?_⟩
      rw [isEulerianDicircuit_iff,
        ← DirectedMultigraph.Walk.subdivide_isEulerianTrail_iff,
        ← DirectedMultigraph.Walk.subdivideEquiv_apply, Equiv.apply_symm_apply]
      exact hq
    · have ha : (⟨Sum.inr e, Sum.inl (Δ.tgt e), ⟨rfl⟩⟩ :
          Σ x y, Δ.subdivide.AdjHom x y) ∈ q.arrows := hq.2 _
      have hmem : Sum.inl (Δ.tgt e) ∈ q.vertices := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
        exact List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun a : Σ x y, Δ.subdivide.AdjHom x y ↦ a.2.1) ha)
      obtain ⟨q₁, q₂, hq_eq⟩ :
          ∃ (q₁ : TauCeti.ArrowWalk Δ.subdivide.AdjHom (Sum.inr e) (Sum.inl (Δ.tgt e)))
            (q₂ : TauCeti.ArrowWalk Δ.subdivide.AdjHom (Sum.inl (Δ.tgt e)) (Sum.inr e)),
            q = q₁.comp q₂ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices (V ⊕ E) ⟨Δ.subdivide.AdjHom⟩ _ _ q _ hmem
      have hperm : (q₂.comp q₁).arrows.Perm q.arrows := by
        rw [hq_eq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp]
        exact List.perm_append_comm
      have hq' : Δ.subdivide.IsEulerianTrail (q₂.comp q₁) :=
        ⟨hperm.nodup_iff.mpr hq.1, fun a ↦ hperm.mem_iff.mpr (hq.2 a)⟩
      refine ⟨Δ.tgt e, (DirectedMultigraph.Walk.subdivideEquiv Δ (Δ.tgt e) (Δ.tgt e)).symm
        (q₂.comp q₁), ?_⟩
      rw [isEulerianDicircuit_iff,
        ← DirectedMultigraph.Walk.subdivide_isEulerianTrail_iff,
        ← DirectedMultigraph.Walk.subdivideEquiv_apply, Equiv.apply_symm_apply]
      exact hq'

/-- Clark's barycentric subdivision bridge for `Δ.subdivide`: the subdivided simple digraph is
loopless, has $|V_\Delta| + |\overrightarrow{E}_\Delta|$ vertices and
$2 |\overrightarrow{E}_\Delta|$ arcs, and admits a closed Eulerian trail if and only if `Δ` is
circuit-Eulerian. -/
theorem clark_subdivision_card_and_isCircuitEulerian [Fintype V] [Fintype E]
    (Δ : DirectedMultigraph V E) :
    Fintype.card (V ⊕ E) = Fintype.card V + Fintype.card E ∧
    Δ.subdivide.arcCount = 2 * Fintype.card E ∧
    (IsCircuitEulerian Δ ↔
      ∃ x : V ⊕ E, ∃ p : TauCeti.ArrowWalk Δ.subdivide.AdjHom x x,
        Δ.subdivide.IsEulerianTrail p) :=
  ⟨Fintype.card_sum, subdivide_arcCount_eq_two_mul_card Δ,
    isCircuitEulerian_iff_subdivide_exists_isEulerianTrail Δ⟩

/-- Clark's subdivision proof of sufficiency: when a finite connected nontrivial multidigraph `Δ`
is balanced, `Δ.subdivide` satisfies the hypotheses of Euler's directed circuit theorem on simple
digraphs, and contracting each subdivided length-2 dipath `a → e → b` back to `a → b` yields an
Eulerian dicircuit of `Δ`. -/
theorem isCircuitEulerian_via_clark_subdivision [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) (hnt : IsNontrivial Δ)
    (hdeg : ∀ x : V, outDegree Δ x = inDegree Δ x) :
    IsCircuitEulerian Δ := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨e₀⟩ := (isNontrivial_iff Δ).mp hnt
  have hbal_sub : Δ.subdivide.IsBalanced :=
    Δ.subdivide_isBalanced_iff.mpr fun x ↦ by rw [← outDegree_def, ← inDegree_def, hdeg x]
  have hreach_sub : ∀ z : V ⊕ E, Δ.subdivide.IsActive z →
      Δ.subdivide.toSimpleGraphInclusive.Reachable (Sum.inl (Δ.src e₀)) z :=
    (Δ.subdivide_forall_isActive_reachable_iff (Δ.src e₀)).mpr
      fun u _ ↦ ((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp)
  obtain ⟨q, hq⟩ :=
    (Δ.subdivide.exists_closed_isEulerianTrail_iff (Sum.inl (Δ.src e₀))).mpr ⟨hbal_sub, hreach_sub⟩
  exact (isCircuitEulerian_iff_subdivide_exists_isEulerianTrail Δ).mpr
    ⟨Sum.inl (Δ.src e₀), q, hq⟩

end CircuitEulerianCharacterization

/-! ### Path-Eulerian Characterizations, Return-Edge Splicing, and Abstract Item 2 Counterexample -/

section PathEulerianCharacterization

variable {V E E₁ E₂ : Type*}

/-- Equivalence between integer difference `1`, truncated natural difference `1`, and successor
equality for natural numbers, eliminating truncation ambiguity in degree-difference equations. -/
theorem int_sub_eq_one_iff_eq_add_one (a b : ℕ) :
    ((a : ℤ) - (b : ℤ) = 1 ↔ a = b + 1) ∧ (a - b = 1 ↔ a = b + 1) := by
  constructor <;> omega

/-- For a finite, nontrivial, strongly connected multidigraph `Δ`, `Δ` is path-Eulerian (and not
circuit-Eulerian) if and only if there exist distinct vertices `b ≠ e` with
$\tau_\Delta(b) - \eta_\Delta(b) = 1 = \eta_\Delta(e) - \tau_\Delta(e)$ and
$\tau_\Delta(x) = \eta_\Delta(x)$ for all $x \notin \{b, e\}$. -/
theorem corollary_6_pathEulerian_iff [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hnt : IsNontrivial Δ) (hstrong : IsStronglyConnected Δ) :
    (IsPathEulerian Δ ∧ ¬ IsCircuitEulerian Δ) ↔
      ∃ b e : V, b ≠ e ∧
        (outDegree Δ b : ℤ) - inDegree Δ b = 1 ∧
        (inDegree Δ e : ℤ) - outDegree Δ e = 1 ∧
        ∀ x : V, x ≠ b → x ≠ e → outDegree Δ x = inDegree Δ x := by
  constructor
  · rintro ⟨hpath, -⟩
    obtain ⟨b, e, p, hp⟩ := (isPathEulerian_def Δ).mp hpath
    obtain ⟨hb, he, hrest⟩ := hp.degree_conditions
    exact ⟨b, e, ((isEulerianDipath_iff Δ p).mp hp).1, by omega, by omega, hrest⟩
  · rintro ⟨b, e, hbe, hb, he, hrest⟩
    obtain ⟨e₀⟩ := (isNontrivial_iff Δ).mp hnt
    have : Nonempty V := ⟨Δ.src e₀⟩
    have hconn : IsConnected Δ := hstrong.isConnected
    have hreach : ∀ u : V, Δ.IsActive u → Δ.toGraph.Reachable b u :=
      fun u _ ↦ ((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp)
    obtain ⟨p, hp⟩ := (Δ.exists_open_isEulerianTrail_iff hbe).mpr
      ⟨by rw [← outDegree_def, ← inDegree_def]; omega,
       by rw [← inDegree_def, ← outDegree_def]; omega,
       fun v hvb hve ↦ by rw [← inDegree_def, ← outDegree_def, hrest v hvb hve],
       hreach⟩
    have hpath : IsPathEulerian Δ :=
      (isPathEulerian_def Δ).mpr ⟨b, e, p, (isEulerianDipath_iff Δ p).mpr ⟨hbe, hp⟩⟩
    exact ⟨hpath, not_isCircuitEulerian_of_isPathEulerian hpath⟩

/-- Additive degree-condition formulation of `corollary_6_pathEulerian_iff`. -/
theorem corollary_6_pathEulerian_iff_add_one [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hnt : IsNontrivial Δ) (hstrong : IsStronglyConnected Δ) :
    (IsPathEulerian Δ ∧ ¬ IsCircuitEulerian Δ) ↔
      ∃ b e : V, b ≠ e ∧
        outDegree Δ b = inDegree Δ b + 1 ∧
        inDegree Δ e = outDegree Δ e + 1 ∧
        ∀ x : V, x ≠ b → x ≠ e → outDegree Δ x = inDegree Δ x := by
  rw [corollary_6_pathEulerian_iff Δ hnt hstrong]
  refine exists_congr fun b ↦ exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [(int_sub_eq_one_iff_eq_add_one (outDegree Δ b) (inDegree Δ b)).1,
    (int_sub_eq_one_iff_eq_add_one (inDegree Δ e) (outDegree Δ e)).1]

/-- Exact characterization of path-Eulerianity for any finite connected multidigraph `Δ`:
`IsPathEulerian Δ` holds if and only if there exist distinct vertices `b ≠ e` with
`outDegree Δ b = inDegree Δ b + 1`, `inDegree Δ e = outDegree Δ e + 1`, and
`inDegree Δ x = outDegree Δ x` for all `x ∉ {b, e}` (without requiring `IsStronglyConnected Δ`). -/
theorem isPathEulerian_iff_of_isConnected [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) :
    IsPathEulerian Δ ↔
      ∃ b e : V, b ≠ e ∧
        outDegree Δ b = inDegree Δ b + 1 ∧
        inDegree Δ e = outDegree Δ e + 1 ∧
        ∀ x : V, x ≠ b → x ≠ e → inDegree Δ x = outDegree Δ x := by
  rw [isPathEulerian_def]
  constructor
  · rintro ⟨b, e, p, hp⟩
    obtain ⟨hb, he, hrest⟩ := hp.degree_conditions
    exact ⟨b, e, ((isEulerianDipath_iff Δ p).mp hp).1, hb, he,
      fun x hxb hxe ↦ (hrest x hxb hxe).symm⟩
  · rintro ⟨b, e, hbe, hb, he, hrest⟩
    have hreach : ∀ u : V, Δ.IsActive u → Δ.toGraph.Reachable b u :=
      fun u _ ↦ ((isConnected_iff Δ).mp hconn).reachable (by simp) (by simp)
    obtain ⟨p, hp⟩ := (Δ.exists_open_isEulerianTrail_iff hbe).mpr
      ⟨by rwa [← outDegree_def, ← inDegree_def],
       by rwa [← inDegree_def, ← outDegree_def],
       fun v hvb hve ↦ by rw [← inDegree_def, ← outDegree_def, hrest v hvb hve],
       hreach⟩
    exact ⟨b, e, p, (isEulerianDipath_iff Δ p).mpr ⟨hbe, hp⟩⟩

/-- Integer-difference formulation of `isPathEulerian_iff_of_isConnected` for finite connected
multidigraphs. -/
theorem isPathEulerian_iff_int_sub_of_isConnected [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) :
    IsPathEulerian Δ ↔
      ∃ b e : V, b ≠ e ∧
        (inDegree Δ e : ℤ) - outDegree Δ e = 1 ∧
        (outDegree Δ b : ℤ) - inDegree Δ b = 1 ∧
        ∀ x : V, x ≠ b → x ≠ e → inDegree Δ x = outDegree Δ x := by
  rw [isPathEulerian_iff_of_isConnected Δ hconn]
  refine exists_congr fun b ↦ exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [(int_sub_eq_one_iff_eq_add_one (inDegree Δ e) (outDegree Δ e)).1,
    (int_sub_eq_one_iff_eq_add_one (outDegree Δ b) (inDegree Δ b)).1]
  tauto

/-- Multidigraph on vertex type `V` having a single directed edge `() : Unit` from `u` to `v`. -/
def singleEdgeMultidigraph (u v : V) : DirectedMultigraph V Unit where
  src _ := u
  tgt _ := v

/-- Definitional expansion of `singleEdgeMultidigraph`. -/
theorem singleEdgeMultidigraph_def (u v : V) :
    singleEdgeMultidigraph u v = { src := fun _ ↦ u, tgt := fun _ ↦ v } := by rfl

@[simp, grind =] theorem singleEdgeMultidigraph_src (u v : V) (e : Unit) :
    (singleEdgeMultidigraph u v).src e = u := by rfl

@[simp, grind =] theorem singleEdgeMultidigraph_tgt (u v : V) (e : Unit) :
    (singleEdgeMultidigraph u v).tgt e = v := by rfl

/-- Out-degree in `singleEdgeMultidigraph u v` is the indicator of `u`. -/
theorem outDegree_singleEdgeMultidigraph [DecidableEq V] (u v x : V) :
    outDegree (singleEdgeMultidigraph u v) x = if u = x then 1 else 0 := by
  rw [outDegree_def, DirectedMultigraph.outdeg_def, DirectedMultigraph.outEdges_def]
  split_ifs with h <;> [subst h; skip] <;> simp [*]

/-- In-degree in `singleEdgeMultidigraph u v` is the indicator of `v`. -/
theorem inDegree_singleEdgeMultidigraph [DecidableEq V] (u v x : V) :
    inDegree (singleEdgeMultidigraph u v) x = if v = x then 1 else 0 := by
  rw [inDegree_def, DirectedMultigraph.indeg_def, DirectedMultigraph.inEdges_def]
  split_ifs with h <;> [subst h; skip] <;> simp [*]

/-- The single-step walk from `u` to `v` is an Eulerian trail of `singleEdgeMultidigraph u v`. -/
theorem isEulerianTrail_singleEdgeMultidigraph (u v : V) :
    (singleEdgeMultidigraph u v).IsEulerianTrail
      ((TauCeti.ArrowWalk.nil u).cons
        (⟨(), by simp, by simp⟩ : (singleEdgeMultidigraph u v).Arrow u v)) := by
  rw [DirectedMultigraph.isEulerianTrail_iff, DirectedMultigraph.Walk.edgeList_cons,
    DirectedMultigraph.Walk.edgeList_nil]
  exact ⟨by simp, fun ⟨⟩ ↦ by simp⟩

private theorem isConnected_disjointUnion_left {Γ₁ : DirectedMultigraph V E₁}
    (Γ₂ : DirectedMultigraph V E₂) (hconn : IsConnected Γ₁) :
    IsConnected (disjointUnion Γ₁ Γ₂) := by
  rw [isConnected_iff] at hconn ⊢
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨v₀, hv₀⟩, fun x y _ _ ↦ ?_⟩
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hconn.reachable (x := x) (y := y) (by simp) (by simp))
  clear hconn
  induction w with
  | nil => exact Graph.Reachable.refl (by simp)
  | @cons a b c e hlink _ ih =>
    have hstep : (disjointUnion Γ₁ Γ₂).toGraph.IsLink (Sum.inl e) a b := by
      rw [DirectedMultigraph.toGraph_isLink, disjointUnion_src_inl, disjointUnion_tgt_inl]
      exact (DirectedMultigraph.toGraph_isLink Γ₁ e a b).mp hlink
    exact hstep.reachable.trans (ih (by simp) (by simp))

/-- On a finite connected multidigraph `Δ`, `Δ` is path-Eulerian if and only if there exist
distinct vertices `b ≠ e` such that adjoining a new return diedge `e → b` produces a strongly
connected, balanced (and circuit-Eulerian) multidigraph. -/
theorem isPathEulerian_iff_adjoin_return_edge [Finite V] [Fintype E] [DecidableEq V]
    (Δ : DirectedMultigraph V E) (hconn : IsConnected Δ) :
    IsPathEulerian Δ ↔
      ∃ b e : V, b ≠ e ∧
        IsStronglyConnected (disjointUnion Δ (singleEdgeMultidigraph e b)) ∧
        ∀ x : V,
          outDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x =
            inDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x := by
  rw [isPathEulerian_iff_of_isConnected Δ hconn]
  refine exists_congr fun b ↦ exists_congr fun e ↦ and_congr_right fun hbe ↦ ?_
  have hdeg_eq (x : V) :
      (outDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x =
        inDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x) ↔
        outDegree Δ x + (if e = x then 1 else 0) = inDegree Δ x + (if b = x then 1 else 0) := by
    rw [outDegree_disjointUnion, inDegree_disjointUnion,
      outDegree_singleEdgeMultidigraph, inDegree_singleEdgeMultidigraph]
  constructor
  · rintro ⟨hb, he, hrest⟩
    have hbal : ∀ x : V,
        outDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x =
          inDegree (disjointUnion Δ (singleEdgeMultidigraph e b)) x := fun x ↦ by
      rw [hdeg_eq]
      by_cases hxb : x = b
      · subst hxb; simp [hbe.symm, hb]
      · by_cases hxe : x = e
        · subst hxe; simp [hbe, he]
        · simp [Ne.symm hxb, Ne.symm hxe, hrest x hxb hxe]
    exact ⟨isStronglyConnected_of_isConnected_of_outDegree_eq_inDegree
      (isConnected_disjointUnion_left (singleEdgeMultidigraph e b) hconn) hbal, hbal⟩
  · rintro ⟨-, hbal⟩
    have hb := (hdeg_eq b).mp (hbal b)
    have he := (hdeg_eq e).mp (hbal e)
    simp only [hbe.symm, hbe, ↓reduceIte] at hb he
    refine ⟨by omega, by omega, fun x hxb hxe ↦ ?_⟩
    have hx := (hdeg_eq x).mp (hbal x)
    simp only [Ne.symm hxe, Ne.symm hxb, ↓reduceIte] at hx; omega

/-- Concrete two-vertex, single-diedge multidigraph `0 → 1` on `Fin 2`, witnessing that a finite
connected nontrivial path-Eulerian multidigraph need not be strongly connected. -/
def abstractItem2Counterexample : DirectedMultigraph (Fin 2) Unit where
  src _ := 0
  tgt _ := 1

/-- Definitional expansion of `abstractItem2Counterexample`. -/
theorem abstractItem2Counterexample_def :
    abstractItem2Counterexample = { src := fun _ ↦ 0, tgt := fun _ ↦ 1 } := by rfl

@[simp, grind =] theorem abstractItem2Counterexample_src (e : Unit) :
    abstractItem2Counterexample.src e = 0 := by rfl

@[simp, grind =] theorem abstractItem2Counterexample_tgt (e : Unit) :
    abstractItem2Counterexample.tgt e = 1 := by rfl

/-- The multidigraph `0 → 1` on `Fin 2` is finite, connected, nontrivial, and path-Eulerian, yet
its distinct vertices `0` and `1` do not lie in a common dicircuit (`¬ IsStronglyConnected`). -/
theorem counterexample_abstract_item2_not_stronglyConnected :
    IsConnected abstractItem2Counterexample ∧
    IsNontrivial abstractItem2Counterexample ∧
    IsPathEulerian abstractItem2Counterexample ∧
    ¬ IsStronglyConnected abstractItem2Counterexample := by
  refine ⟨?_, (isNontrivial_iff _).mpr ⟨()⟩, ?_, ?_⟩
  · rw [isConnected_iff, Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
    have h01 : abstractItem2Counterexample.toGraph.IsLink () 0 1 := by
      rw [DirectedMultigraph.toGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
    fin_cases x <;> fin_cases y
    · exact Graph.Reachable.refl (by simp)
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact Graph.Reachable.refl (by simp)
  · rw [isPathEulerian_def]
    refine ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons ⟨(), by simp, by simp⟩,
      (isEulerianDipath_iff _ _).mpr ⟨by decide, ?_⟩⟩
    rw [DirectedMultigraph.isEulerianTrail_iff, DirectedMultigraph.Walk.edgeList_cons,
      DirectedMultigraph.Walk.edgeList_nil]
    exact ⟨by simp, fun ⟨⟩ ↦ by simp⟩
  · intro hstrong
    obtain ⟨q⟩ :=
      (isStronglyConnected_iff_forall_nonempty_walk abstractItem2Counterexample).mp hstrong 1 0
    cases q with
    | cons _ a =>
      have ht : abstractItem2Counterexample.tgt a.1 = 0 := a.2.2
      rw [abstractItem2Counterexample_tgt] at ht
      exact absurd ht (by decide)

end PathEulerianCharacterization

/-! ### Multiplicity Matrix Symmetry and Proposition 9 -/

section MatrixCharacterization

/-- When the multiplicity matrix $\mathbf{M}_\Gamma$ on `Fin n` is symmetric, summing
$\kappa_\Gamma(x, y)$ or $\kappa_\Gamma(y, x)$ over $y \in \mathrm{Fin}\,n$ equates
$\tau_\Gamma(x)$ and $\eta_\Gamma(x)$. -/
theorem outDegree_eq_sum_edgeMultiplicity_eq_inDegree_of_isSymm {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) (hsym : (adjMultMatrix Γ).IsSymm) (x : Fin n) :
    outDegree Γ x = ∑ y : Fin n, edgeMultiplicity Γ x y ∧
    ∑ y : Fin n, edgeMultiplicity Γ x y = ∑ y : Fin n, edgeMultiplicity Γ y x ∧
    ∑ y : Fin n, edgeMultiplicity Γ y x = inDegree Γ x := by
  have hsym' := (adjMultMatrix_isSymm_iff Γ).mp hsym
  exact ⟨(sum_edgeMultiplicity_right_eq_outDegree Γ x).symm,
    Finset.sum_congr rfl fun y _ ↦ hsym' x y,
    sum_edgeMultiplicity_left_eq_inDegree Γ x⟩

private lemma factor_pos_of_prod_pos {m : ℕ} {f : Fin m → ℕ} (hp : 0 < ∏ i : Fin m, f i)
    (i : Fin m) : 0 < f i := by
  by_contra hzero
  have hp0 := Finset.prod_eq_zero (Finset.mem_univ i) (Nat.eq_zero_of_not_pos hzero)
  omega

private theorem edgeMultiplicity_or_chain_of_walk_pos {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) {x y : Fin n} (p : Γ.Walk x y) (hpos : 0 < p.length) :
    0 < edgeMultiplicity Γ x y ∨
      ∃ (k : ℕ) (hk : 1 ≤ k) (xs : Fin k → Fin n),
        0 < edgeMultiplicity Γ x (xs ⟨0, by omega⟩) *
          (∏ i : Fin (k - 1),
            edgeMultiplicity Γ (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) *
          edgeMultiplicity Γ (xs ⟨k - 1, by omega⟩) y := by
  induction p with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | @cons u w q a ih =>
    change Γ.Arrow u w at a
    have huy : 0 < edgeMultiplicity Γ u w :=
      (edgeMultiplicity_pos_iff_nonempty_hom Γ u w).mpr ⟨a⟩
    cases q with
    | nil => exact Or.inl huy
    | cons q' a' =>
      rcases ih (Nat.succ_pos _) with hxu | ⟨k, hk, xs, hprod⟩
      · refine Or.inr ⟨1, le_rfl, fun _ ↦ u, ?_⟩
        simpa using Nat.mul_pos hxu huy
      · have hpos_left := Nat.pos_of_mul_pos_right hprod
        have hx0 := Nat.pos_of_mul_pos_right hpos_left
        have hmid := Nat.pos_of_mul_pos_left hpos_left
        have hlast := Nat.pos_of_mul_pos_left hprod
        let xs' : Fin (k + 1) → Fin n := fun j ↦
          if hj : j.1 < k then xs ⟨j.1, hj⟩ else u
        have hxs'_lt {j : ℕ} (hj : j < k) (hj' : j < k + 1) : xs' ⟨j, hj'⟩ = xs ⟨j, hj⟩ := by
          dsimp only [xs']; split_ifs; rfl
        have hxs'_eq {j : ℕ} (hj : ¬ j < k) (hj' : j < k + 1) : xs' ⟨j, hj'⟩ = u := by
          dsimp only [xs']; split_ifs; rfl
        refine Or.inr ⟨k + 1, by omega, xs', ?_⟩
        have hfirst' : 0 < edgeMultiplicity Γ x (xs' ⟨0, by omega⟩) := by
          rw [hxs'_lt (by omega) (by omega)]; exact hx0
        have hlast' : 0 < edgeMultiplicity Γ (xs' ⟨k + 1 - 1, by omega⟩) w := by
          rw [hxs'_eq (by omega) (by omega)]; exact huy
        have hmid' : 0 < ∏ i : Fin (k + 1 - 1),
            edgeMultiplicity Γ (xs' ⟨i.1, by omega⟩) (xs' ⟨i.1 + 1, by omega⟩) := by
          refine Finset.prod_pos fun i _ ↦ ?_
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hilt | hieq
          · rw [hxs'_lt (by omega) (by omega), hxs'_lt (by omega) (by omega)]
            exact factor_pos_of_prod_pos hmid ⟨i.1, hilt⟩
          · have heq_xs : xs ⟨i.1, i.2⟩ = xs ⟨k - 1, by omega⟩ := congrArg xs (Fin.ext hieq)
            rw [hxs'_lt i.2 (by omega), heq_xs, hxs'_eq (by omega) (by omega)]
            exact hlast
        exact Nat.mul_pos (Nat.mul_pos hfirst' hmid') hlast'

private theorem nonempty_walk_of_chain {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) {x y : Fin n} {k : ℕ} (hk : 1 ≤ k) (xs : Fin k → Fin n)
    (hprod : 0 < edgeMultiplicity Γ x (xs ⟨0, by omega⟩) *
      (∏ i : Fin (k - 1),
        edgeMultiplicity Γ (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) *
      edgeMultiplicity Γ (xs ⟨k - 1, by omega⟩) y) :
    Nonempty (Γ.Walk x y) := by
  have hpos_left := Nat.pos_of_mul_pos_right hprod
  have hx0 := Nat.pos_of_mul_pos_right hpos_left
  have hmid := Nat.pos_of_mul_pos_left hpos_left
  have hlast := Nat.pos_of_mul_pos_left hprod
  have hreach_xs : ∀ (m : ℕ) (hm : m < k), Nonempty (Γ.Walk x (xs ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨a₀⟩ := (edgeMultiplicity_pos_iff_nonempty_hom Γ x (xs ⟨0, by omega⟩)).mp hx0
      exact ⟨(TauCeti.ArrowWalk.nil x).cons a₀⟩
    | succ m ih =>
      intro hm
      obtain ⟨p⟩ := ih (by omega)
      obtain ⟨am⟩ :=
        (edgeMultiplicity_pos_iff_nonempty_hom Γ (xs ⟨m, by omega⟩) (xs ⟨m + 1, hm⟩)).mp
          (factor_pos_of_prod_pos hmid ⟨m, by omega⟩)
      exact ⟨p.cons am⟩
  obtain ⟨pk⟩ := hreach_xs (k - 1) (by omega)
  obtain ⟨ay⟩ := (edgeMultiplicity_pos_iff_nonempty_hom Γ (xs ⟨k - 1, by omega⟩) y).mp hlast
  exact ⟨pk.cons ay⟩

/-- For distinct vertices `x ≠ y` in `Fin n`, directed reachability `Nonempty (Γ.Walk x y)` holds
if and only if either $\kappa_\Gamma(x, y) > 0$ or there is an intermediate vertex sequence
$x_1, \dots, x_k$ with $\kappa_\Gamma(x, x_1) \prod_{i=1}^{k-1} \kappa_\Gamma(x_i, x_{i+1})
\kappa_\Gamma(x_k, y) > 0$. -/
theorem nonempty_walk_iff_edgeMultiplicity_or_chain {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) {x y : Fin n} (hxy : x ≠ y) :
    Nonempty (Γ.Walk x y) ↔
      0 < edgeMultiplicity Γ x y ∨
        ∃ (k : ℕ) (hk : 1 ≤ k) (xs : Fin k → Fin n),
          0 < edgeMultiplicity Γ x (xs ⟨0, by omega⟩) *
            (∏ i : Fin (k - 1),
              edgeMultiplicity Γ (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) *
            edgeMultiplicity Γ (xs ⟨k - 1, by omega⟩) y := by
  constructor
  · rintro ⟨p⟩
    exact edgeMultiplicity_or_chain_of_walk_pos Γ p
      (Nat.pos_of_ne_zero (by have := one_le_length_of_ne hxy p; omega))
  · rintro (hpos | ⟨k, hk, xs, hprod⟩)
    · obtain ⟨a⟩ := (edgeMultiplicity_pos_iff_nonempty_hom Γ x y).mp hpos
      exact ⟨(TauCeti.ArrowWalk.nil x).cons a⟩
    · exact nonempty_walk_of_chain Γ hk xs hprod

/-- For a connected nontrivial multidigraph `Γ` on `Fin n`, `Γ` is two-way (and hence
circuit-Eulerian) if and only if $\mathbf{M}_\Gamma$ is symmetric and every pair of distinct
vertices `x ≠ y` is joined either directly ($\kappa_\Gamma(x, y) > 0$) or by a sequence with
positive multiplicity product. -/
theorem proposition_9_isTwoWay_iff {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) (hconn : IsConnected Γ) (hnt : IsNontrivial Γ) :
    (IsTwoWay Γ ∧ IsCircuitEulerian Γ) ↔
      (adjMultMatrix Γ).IsSymm ∧
        ∀ x y : Fin n, x ≠ y →
          0 < edgeMultiplicity Γ x y ∨
            ∃ (k : ℕ) (hk : 1 ≤ k) (xs : Fin k → Fin n),
              0 < edgeMultiplicity Γ x (xs ⟨0, by omega⟩) *
                (∏ i : Fin (k - 1),
                  edgeMultiplicity Γ (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) *
                edgeMultiplicity Γ (xs ⟨k - 1, by omega⟩) y := by
  constructor
  · rintro ⟨htw, heul⟩
    refine ⟨(isTwoWay_iff_adjMultMatrix_isSymm Γ).mp htw, fun x y hxy ↦ ?_⟩
    have hstrong := heul.isStronglyConnected_of_isConnected hconn
    exact (nonempty_walk_iff_edgeMultiplicity_or_chain Γ hxy).mp
      ((isStronglyConnected_iff_forall_nonempty_walk Γ).mp hstrong x y)
  · rintro ⟨hsym, hchain⟩
    have htw : IsTwoWay Γ := (isTwoWay_iff_adjMultMatrix_isSymm Γ).mpr hsym
    have hstrong : IsStronglyConnected Γ := by
      rw [isStronglyConnected_iff_forall_nonempty_walk]
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact ⟨.nil x⟩
      · exact (nonempty_walk_iff_edgeMultiplicity_or_chain Γ hxy).mpr (hchain x y hxy)
    have hdeg : ∀ x : Fin n, outDegree Γ x = inDegree Γ x := fun x ↦ by
      obtain ⟨h1, h2, h3⟩ := outDegree_eq_sum_edgeMultiplicity_eq_inDegree_of_isSymm Γ hsym x
      exact h1.trans (h2.trans h3)
    exact ⟨htw,
      (isCircuitEulerian_iff_isStronglyConnected_and_outDegree_eq_inDegree Γ hconn hnt).mpr
        ⟨hstrong, hdeg⟩⟩

/-- `IsTwoWay Γ` formulation of `proposition_9_isTwoWay_iff` (since `IsTwoWay Γ` already implies
`IsCircuitEulerian Γ` on any connected nontrivial finite multidigraph). -/
theorem proposition_9_isTwoWay_iff_symm_and_chain {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) (hconn : IsConnected Γ) (hnt : IsNontrivial Γ) :
    IsTwoWay Γ ↔
      (adjMultMatrix Γ).IsSymm ∧
        ∀ x y : Fin n, x ≠ y →
          0 < edgeMultiplicity Γ x y ∨
            ∃ (k : ℕ) (hk : 1 ≤ k) (xs : Fin k → Fin n),
              0 < edgeMultiplicity Γ x (xs ⟨0, by omega⟩) *
                (∏ i : Fin (k - 1),
                  edgeMultiplicity Γ (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) *
                edgeMultiplicity Γ (xs ⟨k - 1, by omega⟩) y := by
  rw [← proposition_9_isTwoWay_iff Γ hconn hnt]
  exact ⟨fun htw ↦ ⟨htw, htw.isCircuitEulerian hconn hnt⟩, And.left⟩

end MatrixCharacterization

/-! ### Adjoining Edge-Disjoint Dipaths: Propositions 10 & 11 and Typo Counterexample -/

section DipathAugmentation

variable {V E₁ E₂ : Type*}

/-- If `Γ` is a connected circuit-Eulerian multidigraph, `b ≠ e` are two vertices of `Γ`, and `P`
is an edge-disjoint multidigraph consisting of a dipath `q` of distinct diedges from `b` to `e`,
then `disjointUnion Γ P` is path-Eulerian. -/
theorem proposition_10_disjointUnion_isPathEulerian {Γ : DirectedMultigraph V E₁}
    {P : DirectedMultigraph V E₂} {b e : V} (hconn : IsConnected Γ) (hc : IsCircuitEulerian Γ)
    (hbe : b ≠ e) {q : P.Walk b e} (hq : P.IsEulerianTrail q) :
    IsPathEulerian (disjointUnion Γ P) := by
  obtain ⟨v₀, c₀, hc₀⟩ := (isCircuitEulerian_def Γ).mp hc
  have hb_mem : b ∈ c₀.vertices :=
    isEulerianTrail_mem_vertices_of_isConnected ((isEulerianDicircuit_iff Γ c₀).mp hc₀) hconn b
  obtain ⟨cb, hcb⟩ := hc₀.exists_at_of_mem_vertices hb_mem
  rw [isPathEulerian_def]
  exact ⟨b, e, (liftWalkLeft Γ P cb).comp (liftWalkRight Γ P q),
    (isEulerianDipath_iff _ _).mpr
      ⟨hbe, isEulerianTrail_disjointUnion_comp ((isEulerianDicircuit_iff Γ cb).mp hcb) hq⟩⟩

/-- Specialization of `proposition_10_disjointUnion_isPathEulerian` taking an `IsEulerianDipath`
witness on `P`. -/
theorem proposition_10_disjointUnion_of_isEulerianDipath {Γ : DirectedMultigraph V E₁}
    {P : DirectedMultigraph V E₂} {b e : V} (hconn : IsConnected Γ) (hc : IsCircuitEulerian Γ)
    {q : P.Walk b e} (hq : IsEulerianDipath P q) :
    IsPathEulerian (disjointUnion Γ P) := by
  obtain ⟨hbe, hq'⟩ := (isEulerianDipath_iff P q).mp hq
  exact proposition_10_disjointUnion_isPathEulerian hconn hc hbe hq'

/-- If `Γ` has an Eulerian dipath `p` from `b` to `e` and `S` consists of an edge-disjoint dipath
`s` of distinct diedges from `e` back to `b`, then `disjointUnion Γ S` is circuit-Eulerian. -/
theorem disjointUnion_isCircuitEulerian_of_isEulerianDipath {Γ : DirectedMultigraph V E₁}
    {S : DirectedMultigraph V E₂} {b e : V} {p : Γ.Walk b e} (hp : IsEulerianDipath Γ p)
    {s : S.Walk e b} (hs : S.IsEulerianTrail s) :
    IsCircuitEulerian (disjointUnion Γ S) := by
  obtain ⟨-, hp'⟩ := (isEulerianDipath_iff Γ p).mp hp
  rw [isCircuitEulerian_def]
  exact ⟨b, (liftWalkLeft Γ S p).comp (liftWalkRight Γ S s),
    (isEulerianDicircuit_iff _ _).mpr (isEulerianTrail_disjointUnion_comp hp' hs)⟩

/-- If `Γ` is a finite-edge path-Eulerian multidigraph, `b ≠ e` are the two vertices satisfying
$\tau_\Gamma(b) - \eta_\Gamma(b) = 1$ and $\eta_\Gamma(e) - \tau_\Gamma(e) = 1$, and `S` consists
of an edge-disjoint dipath `s` of distinct diedges from `e` to `b`, then `disjointUnion Γ S` is
circuit-Eulerian. -/
theorem proposition_11_disjointUnion_isCircuitEulerian [Fintype E₁] [DecidableEq V]
    {Γ : DirectedMultigraph V E₁} {S : DirectedMultigraph V E₂}
    (hp : IsPathEulerian Γ) {b e : V} (hbe : b ≠ e)
    (hb : (outDegree Γ b : ℤ) - inDegree Γ b = 1)
    (he : (inDegree Γ e : ℤ) - outDegree Γ e = 1)
    {s : S.Walk e b} (hs : S.IsEulerianTrail s) :
    IsCircuitEulerian (disjointUnion Γ S) := by
  obtain ⟨b', e', p, hp'⟩ := (isPathEulerian_def Γ).mp hp
  obtain ⟨hb', he', hrest⟩ := hp'.degree_conditions
  have hbb' : b = b' := by
    by_contra hne
    by_cases hbe' : b = e'
    · subst hbe'; omega
    · have := hrest b hne hbe'; omega
  have hee' : e = e' := by
    by_contra hne
    by_cases heb' : e = b'
    · exact hbe (hbb'.trans heb'.symm)
    · have := hrest e heb' hne; omega
  subst hbb' hee'
  exact disjointUnion_isCircuitEulerian_of_isEulerianDipath hp' hs

/-- Additive degree-condition formulation of `proposition_11_disjointUnion_isCircuitEulerian`. -/
theorem proposition_11_disjointUnion_isCircuitEulerian_add_one [Fintype E₁] [DecidableEq V]
    {Γ : DirectedMultigraph V E₁} {S : DirectedMultigraph V E₂}
    (hp : IsPathEulerian Γ) {b e : V} (hbe : b ≠ e)
    (hb : outDegree Γ b = inDegree Γ b + 1)
    (he : inDegree Γ e = outDegree Γ e + 1)
    {s : S.Walk e b} (hs : S.IsEulerianTrail s) :
    IsCircuitEulerian (disjointUnion Γ S) :=
  proposition_11_disjointUnion_isCircuitEulerian hp hbe (by omega) (by omega) hs

/-- Three-diedge multidigraph on `Fin 2` (`0 → 1`, `1 → 0`, `0 → 1`) serving as a strongly
connected path-Eulerian counterexample to the unedited equation
$\eta_\Gamma(e) - \tau_\Gamma(b) = 1$. -/
def prop11TypoCounterexample : DirectedMultigraph (Fin 2) (Fin 3) where
  src := ![0, 1, 0]
  tgt := ![1, 0, 1]

/-- Definitional expansion of `prop11TypoCounterexample`. -/
theorem prop11TypoCounterexample_def :
    prop11TypoCounterexample = { src := ![0, 1, 0], tgt := ![1, 0, 1] } := by rfl

@[simp, grind =] theorem prop11TypoCounterexample_src (i : Fin 3) :
    prop11TypoCounterexample.src i = (![0, 1, 0] : Fin 3 → Fin 2) i := by rfl

@[simp, grind =] theorem prop11TypoCounterexample_tgt (i : Fin 3) :
    prop11TypoCounterexample.tgt i = (![1, 0, 1] : Fin 3 → Fin 2) i := by rfl

/-- Counterexample to the unedited degree formula $\eta_\Gamma(e) - \tau_\Gamma(b) = 1$:
`prop11TypoCounterexample` is finite, connected, strongly connected, nontrivial, and path-Eulerian,
yet no pair of distinct vertices `b ≠ e` satisfies `(inDegree Γ e : ℤ) - outDegree Γ b = 1` (nor
`inDegree Γ e - outDegree Γ b = 1` in `ℕ`). -/
theorem counterexample_proposition_11_degree_typo :
    IsConnected prop11TypoCounterexample ∧
    IsStronglyConnected prop11TypoCounterexample ∧
    IsNontrivial prop11TypoCounterexample ∧
    IsPathEulerian prop11TypoCounterexample ∧
    (¬ ∃ b e : Fin 2, b ≠ e ∧
      (inDegree prop11TypoCounterexample e : ℤ) -
        outDegree prop11TypoCounterexample b = 1) ∧
    (¬ ∃ b e : Fin 2, b ≠ e ∧
      inDegree prop11TypoCounterexample e -
        outDegree prop11TypoCounterexample b = 1) := by
  have hstrong : IsStronglyConnected prop11TypoCounterexample := by
    rw [isStronglyConnected_iff_forall_nonempty_walk]
    intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨.nil 0⟩
    · exact ⟨(TauCeti.ArrowWalk.nil 0).cons ⟨0, by decide, by decide⟩⟩
    · exact ⟨(TauCeti.ArrowWalk.nil 1).cons ⟨1, by decide, by decide⟩⟩
    · exact ⟨.nil 1⟩
  have hd : outDegree prop11TypoCounterexample 0 = 2 ∧
      outDegree prop11TypoCounterexample 1 = 1 ∧
      inDegree prop11TypoCounterexample 0 = 1 ∧
      inDegree prop11TypoCounterexample 1 = 2 := by
    simp only [outDegree_def, inDegree_def, DirectedMultigraph.outdeg_def,
      DirectedMultigraph.indeg_def, DirectedMultigraph.outEdges_def,
      DirectedMultigraph.inEdges_def]
    decide
  refine ⟨hstrong.isConnected, hstrong, (isNontrivial_iff _).mpr ⟨0⟩, ?_, ?_, ?_⟩
  · let w₁ : prop11TypoCounterexample.Walk 0 1 :=
      (TauCeti.ArrowWalk.nil 0).cons ⟨0, by decide, by decide⟩
    let w₂ : prop11TypoCounterexample.Walk 0 0 := w₁.cons ⟨1, by decide, by decide⟩
    let w₃ : prop11TypoCounterexample.Walk 0 1 := w₂.cons ⟨2, by decide, by decide⟩
    rw [isPathEulerian_def]
    refine ⟨0, 1, w₃, (isEulerianDipath_iff _ _).mpr ⟨by decide, ?_⟩⟩
    rw [DirectedMultigraph.isEulerianTrail_iff]
    have hed : DirectedMultigraph.Walk.edgeList w₃ = [0, 1, 2] := by
      dsimp only [w₃, w₂, w₁]
      rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
        DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_nil]
      rfl
    rw [hed]
    exact ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
  · rintro ⟨b, e, hbe, hdiff⟩; fin_cases b <;> fin_cases e <;> simp_all
  · rintro ⟨b, e, hbe, hdiff⟩; fin_cases b <;> fin_cases e <;> simp_all

end DipathAugmentation

/-! ### Intended-Domain Joint Non-Vacuity Benchmark on `Fin 4` -/

section NonVacuityBenchmark

private def benchmarkEndLeft : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 2]
private def benchmarkEndRight : Fin 6 → Fin 4 := ![1, 1, 2, 3, 0, 2]

/-- Four-vertex, six-edge undirected multigraph on `Fin 4` containing parallel edges between `0`
and `1`, a spanning 4-cycle `0 — 1 — 2 — 3 — 0`, and a self-loop at `2`. -/
def benchmarkMultigraph : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = benchmarkEndLeft e ∧ y = benchmarkEndRight e) ∨
      (x = benchmarkEndRight e ∧ y = benchmarkEndLeft e)
  isLink_symm _ _ :=
    ⟨by rintro _ _ (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [Or.inr ⟨h2, h1⟩, Or.inl ⟨h2, h1⟩]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y z w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨benchmarkEndLeft e, benchmarkEndRight e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Definitional vertex-set identity for `benchmarkMultigraph`. -/
@[simp, grind =] theorem benchmarkMultigraph_vertexSet : V(benchmarkMultigraph) = Set.univ := by rfl

/-- Definitional edge-set identity for `benchmarkMultigraph`. -/
@[simp, grind =] theorem benchmarkMultigraph_edgeSet : E(benchmarkMultigraph) = Set.univ := by rfl

/-- Eleven-diedge two-way multidigraph on `Fin 4` with parallel opposite pairs between `0` and `1`,
cycle pairs `1 ⇄ 2`, `2 ⇄ 3`, `3 ⇄ 0`, and a directed loop `2 → 2`. -/
def benchmarkTwoWay : DirectedMultigraph (Fin 4) (Fin 11) where
  src := ![0, 1, 0, 1, 1, 2, 2, 3, 3, 0, 2]
  tgt := ![1, 0, 1, 0, 2, 1, 3, 2, 0, 3, 2]

/-- Definitional expansion of `benchmarkTwoWay`. -/
theorem benchmarkTwoWay_def :
    benchmarkTwoWay =
      { src := ![0, 1, 0, 1, 1, 2, 2, 3, 3, 0, 2],
        tgt := ![1, 0, 1, 0, 2, 1, 3, 2, 0, 3, 2] } := by rfl

@[simp, grind =] theorem benchmarkTwoWay_src (i : Fin 11) :
    benchmarkTwoWay.src i = (![0, 1, 0, 1, 1, 2, 2, 3, 3, 0, 2] : Fin 11 → Fin 4) i := by rfl

@[simp, grind =] theorem benchmarkTwoWay_tgt (i : Fin 11) :
    benchmarkTwoWay.tgt i = (![1, 0, 1, 0, 2, 1, 3, 2, 0, 3, 2] : Fin 11 → Fin 4) i := by rfl

/-- Length-2 dipath `0 → 2 → 3` on `Fin 4` used to augment `benchmarkTwoWay` into a path-Eulerian
multidigraph. -/
def benchmarkForwardDipath : DirectedMultigraph (Fin 4) (Fin 2) where
  src := ![0, 2]
  tgt := ![2, 3]

/-- Definitional expansion of `benchmarkForwardDipath`. -/
theorem benchmarkForwardDipath_def :
    benchmarkForwardDipath = { src := ![0, 2], tgt := ![2, 3] } := by rfl

@[simp, grind =] theorem benchmarkForwardDipath_src (i : Fin 2) :
    benchmarkForwardDipath.src i = (![0, 2] : Fin 2 → Fin 4) i := by rfl

@[simp, grind =] theorem benchmarkForwardDipath_tgt (i : Fin 2) :
    benchmarkForwardDipath.tgt i = (![2, 3] : Fin 2 → Fin 4) i := by rfl

/-- Length-2 return dipath `3 → 1 → 0` on `Fin 4` restoring circuit-Eulerianity from
`disjointUnion benchmarkTwoWay benchmarkForwardDipath`. -/
def benchmarkReturnDipath : DirectedMultigraph (Fin 4) (Fin 2) where
  src := ![3, 1]
  tgt := ![1, 0]

/-- Definitional expansion of `benchmarkReturnDipath`. -/
theorem benchmarkReturnDipath_def :
    benchmarkReturnDipath = { src := ![3, 1], tgt := ![1, 0] } := by rfl

@[simp, grind =] theorem benchmarkReturnDipath_src (i : Fin 2) :
    benchmarkReturnDipath.src i = (![3, 1] : Fin 2 → Fin 4) i := by rfl

@[simp, grind =] theorem benchmarkReturnDipath_tgt (i : Fin 2) :
    benchmarkReturnDipath.tgt i = (![1, 0] : Fin 2 → Fin 4) i := by rfl

private theorem benchmarkMultigraph_connected : benchmarkMultigraph.Connected := by
  refine Graph.connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : benchmarkMultigraph.IsLink 0 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : benchmarkMultigraph.IsLink 2 1 2 := Or.inl ⟨rfl, rfl⟩
  have h23 : benchmarkMultigraph.IsLink 3 2 3 := Or.inl ⟨rfl, rfl⟩
  have hr0 (z : Fin 4) : benchmarkMultigraph.Reachable 0 z := by
    fin_cases z
    exacts [Graph.Reachable.refl trivial, h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable]
  exact (hr0 x).symm.trans (hr0 y)

private theorem benchmarkTwoWay_isConnected : IsConnected benchmarkTwoWay := by
  rw [isConnected_iff, Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
  have h01 : benchmarkTwoWay.toGraph.IsLink 0 0 1 :=
    (DirectedMultigraph.toGraph_isLink _ 0 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h12 : benchmarkTwoWay.toGraph.IsLink 4 1 2 :=
    (DirectedMultigraph.toGraph_isLink _ 4 1 2).mpr (Or.inl ⟨rfl, rfl⟩)
  have h23 : benchmarkTwoWay.toGraph.IsLink 6 2 3 :=
    (DirectedMultigraph.toGraph_isLink _ 6 2 3).mpr (Or.inl ⟨rfl, rfl⟩)
  have hr0 (z : Fin 4) : benchmarkTwoWay.toGraph.Reachable 0 z := by
    fin_cases z
    exacts [Graph.Reachable.refl (by simp), h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable]
  exact (hr0 x).symm.trans (hr0 y)

/-- Non-degenerate `Fin 4` benchmark with parallel edges ($\kappa(0, 1) = 2$), a self-loop
($\kappa(2, 2) = 1$), and length-2 augmenting dipaths, jointly inhabiting the hypotheses and
conclusions of all characterizations and operations proved in this module. -/
theorem benchmark_section2_nonvacuity :
    (benchmarkMultigraph.Connected ∧ IsNontrivialMultigraph benchmarkMultigraph ∧
      IsCircuitEulerian (twoWay benchmarkMultigraph)) ∧
    (edgeMultiplicity benchmarkTwoWay 0 1 = 2 ∧ edgeMultiplicity benchmarkTwoWay 2 2 = 1) ∧
    (IsConnected benchmarkTwoWay ∧ IsNontrivial benchmarkTwoWay ∧
      (adjMultMatrix benchmarkTwoWay).IsSymm ∧
      IsTwoWay benchmarkTwoWay ∧ IsStronglyConnected benchmarkTwoWay ∧
      IsCircuitEulerian benchmarkTwoWay ∧
      benchmarkTwoWay.subdivide.arcCount = 22) ∧
    (IsStronglyConnected (disjointUnion benchmarkTwoWay benchmarkForwardDipath) ∧
      IsPathEulerian (disjointUnion benchmarkTwoWay benchmarkForwardDipath) ∧
      ¬ IsCircuitEulerian (disjointUnion benchmarkTwoWay benchmarkForwardDipath)) ∧
    IsCircuitEulerian
      (disjointUnion (disjointUnion benchmarkTwoWay benchmarkForwardDipath)
        benchmarkReturnDipath) := by
  have hm_conn : benchmarkMultigraph.Connected := benchmarkMultigraph_connected
  have hm_nt : IsNontrivialMultigraph benchmarkMultigraph :=
    (isNontrivialMultigraph_iff _).mpr ⟨0, trivial⟩
  have htw_conn : IsConnected benchmarkTwoWay := benchmarkTwoWay_isConnected
  have htw_nt : IsNontrivial benchmarkTwoWay := (isNontrivial_iff _).mpr ⟨0⟩
  have htw_sym : (adjMultMatrix benchmarkTwoWay).IsSymm := by
    rw [adjMultMatrix_isSymm_iff]; intro i j
    simp only [edgeMultiplicity_def, DirectedMultigraph.outEdges_def]
    fin_cases i <;> fin_cases j <;> decide
  have htw : IsTwoWay benchmarkTwoWay :=
    (isTwoWay_iff_adjMultMatrix_isSymm benchmarkTwoWay).mpr htw_sym
  have htw_ce : IsCircuitEulerian benchmarkTwoWay := htw.isCircuitEulerian htw_conn htw_nt
  have _htw_p9 := (proposition_9_isTwoWay_iff benchmarkTwoWay htw_conn htw_nt).mp ⟨htw, htw_ce⟩
  have htw_sc : IsStronglyConnected benchmarkTwoWay :=
    htw_ce.isStronglyConnected_of_isConnected htw_conn
  let qFwd₁ : benchmarkForwardDipath.Walk 0 2 :=
    (TauCeti.ArrowWalk.nil 0).cons ⟨0, by decide, by decide⟩
  let qFwd : benchmarkForwardDipath.Walk 0 3 := qFwd₁.cons ⟨1, by decide, by decide⟩
  have hqFwd : benchmarkForwardDipath.IsEulerianTrail qFwd := by
    rw [DirectedMultigraph.isEulerianTrail_iff]
    have hed : DirectedMultigraph.Walk.edgeList qFwd = [0, 1] := by
      dsimp only [qFwd, qFwd₁]
      rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
        DirectedMultigraph.Walk.edgeList_nil]
      rfl
    rw [hed]; exact ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
  let ΓPath := disjointUnion benchmarkTwoWay benchmarkForwardDipath
  have hPath : IsPathEulerian ΓPath :=
    proposition_10_disjointUnion_isPathEulerian htw_conn htw_ce (by decide) hqFwd
  have hPath_sc : IsStronglyConnected ΓPath := by
    rw [isStronglyConnected_iff_forall_nonempty_walk]; intro x y
    obtain ⟨p⟩ := (isStronglyConnected_iff_forall_nonempty_walk benchmarkTwoWay).mp htw_sc x y
    exact ⟨liftWalkLeft benchmarkTwoWay benchmarkForwardDipath p⟩
  have hPath_deg : (outDegree ΓPath 0 : ℤ) - inDegree ΓPath 0 = 1 ∧
      (inDegree ΓPath 3 : ℤ) - outDegree ΓPath 3 = 1 := by
    dsimp only [ΓPath]
    rw [outDegree_disjointUnion, inDegree_disjointUnion,
      outDegree_disjointUnion, inDegree_disjointUnion]
    have hd : outDegree benchmarkTwoWay 0 = 3 ∧ inDegree benchmarkTwoWay 0 = 3 ∧
        outDegree benchmarkForwardDipath 0 = 1 ∧ inDegree benchmarkForwardDipath 0 = 0 ∧
        inDegree benchmarkTwoWay 3 = 2 ∧ outDegree benchmarkTwoWay 3 = 2 ∧
        inDegree benchmarkForwardDipath 3 = 1 ∧ outDegree benchmarkForwardDipath 3 = 0 := by
      simp only [outDegree_def, inDegree_def, DirectedMultigraph.outdeg_def,
        DirectedMultigraph.indeg_def, DirectedMultigraph.outEdges_def,
        DirectedMultigraph.inEdges_def]
      decide
    omega
  let sRet₁ : benchmarkReturnDipath.Walk 3 1 :=
    (TauCeti.ArrowWalk.nil 3).cons ⟨0, by decide, by decide⟩
  let sRet : benchmarkReturnDipath.Walk 3 0 := sRet₁.cons ⟨1, by decide, by decide⟩
  have hsRet : benchmarkReturnDipath.IsEulerianTrail sRet := by
    rw [DirectedMultigraph.isEulerianTrail_iff]
    have hed : DirectedMultigraph.Walk.edgeList sRet = [0, 1] := by
      dsimp only [sRet, sRet₁]
      rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
        DirectedMultigraph.Walk.edgeList_nil]
      rfl
    rw [hed]; exact ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
  have hRestore : IsCircuitEulerian (disjointUnion ΓPath benchmarkReturnDipath) :=
    proposition_11_disjointUnion_isCircuitEulerian hPath (by decide) hPath_deg.1 hPath_deg.2 hsRet
  refine ⟨⟨hm_conn, hm_nt, isCircuitEulerian_twoWay benchmarkMultigraph hm_conn hm_nt⟩,
    ⟨?_, ?_⟩,
    ⟨htw_conn, htw_nt, _htw_p9.1, htw, htw_sc, htw_ce, ?_⟩,
    ⟨hPath_sc, ((corollary_6_pathEulerian_iff ΓPath ((isNontrivial_iff _).mpr ⟨Sum.inl 0⟩)
      hPath_sc).mp ⟨hPath, not_isCircuitEulerian_of_isPathEulerian hPath⟩).elim fun _ _ ↦ hPath,
      not_isCircuitEulerian_of_isPathEulerian hPath⟩,
    hRestore⟩
  · simp only [edgeMultiplicity_def, DirectedMultigraph.outEdges_def]; decide
  · simp only [edgeMultiplicity_def, DirectedMultigraph.outEdges_def]; decide
  · rw [subdivide_arcCount_eq_two_mul_card]; decide

end NonVacuityBenchmark

end Papers.arxiv_2408_12699
