module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.ChrobakNishizeki
public import Papers.arxiv_2401_13839.Partition
public import Papers.arxiv_2401_13839.WeakEdges
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Quasilinear $\Delta$-Edge-Coloring Algorithm

Formalization of the deterministic parts of Lemma 13 (`lem:main`, `main.tex:724-775`) and
Theorem 1 (`thm:main`, `main.tex:193-200, 780-793`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Active-vertex restriction and weak-edge fraction bound on arbitrary subgraphs `H ≤ G`:
  `card_weakEdgeFinset_subgraph_ge`.
- Elementary harmonic and geometric-decay round bounds (`harmonic_le_log_add_one`,
  `det_rounds_le_log`).
- Deterministic recursive algorithm `recursiveColorDetM` (`lem:main` part 2) coloring any graph
  `H ≤ G` with `Δ(G) ≥ 2 * mad(G)` in time `O(m * Δ(G)^5 * (mad(G)^2 + Δ(G)) * log n)`.
- Disjoint-palette combination `combinePartitionColorings` for a `(Δ, c)`-partition.
- Deterministic main algorithm `mainColorDetM` (`thm:main` part 2) coloring any graph `G` with
  `Δ(G) ≥ 2 * mad(G)` in time `O(m * mad(G)^7 * log n)` (plus `O(n)` if isolated vertices are
  present in the input representation).
- Unconditional combinatorial consequences for all finite graphs `G` with `Δ(G) ≥ 2 * mad(G)`:
  `edgeColorable_maxDegree_of_two_mul_mad_le` and
  `chromaticIndex_eq_maxDegree_of_two_mul_mad_le`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section SubgraphHelpers

variable {V : Type*} [Fintype V]

/-- The finset of non-isolated (active) vertices of `H`. -/
def activeVerts (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ 0 < H.degree v

/-- Membership characterization for `activeVerts`. -/
@[simp]
theorem mem_activeVerts {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} :
    v ∈ activeVerts H ↔ 0 < H.degree v := by
  simp [activeVerts]

/-- Handshaking bound: `|activeVerts H| ≤ 2 * |E(H)|`. -/
theorem card_activeVerts_le_two_mul_edges (H : SimpleGraph V) [DecidableRel H.Adj] :
    (activeVerts H).card ≤ 2 * H.edgeFinset.card := by
  calc (activeVerts H).card
      = ∑ _v ∈ activeVerts H, 1 := by simp
    _ ≤ ∑ v ∈ activeVerts H, H.degree v :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, H.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges

/-- Every edge of `H` has both endpoints in `activeVerts H`. -/
theorem mem_activeVerts_of_adj {H : SimpleGraph V} [DecidableRel H.Adj] {u v : V}
    (huv : H.Adj u v) : u ∈ activeVerts H := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
  rw [← H.card_neighborFinset_eq_degree u]
  exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩

/-- If `H` has at least one edge, then `1 ≤ H.maxAverageDegree`. -/
theorem one_le_maxAverageDegree_of_edgeFinset_nonempty {H : SimpleGraph V} [DecidableRel H.Adj]
    (hne : H.edgeFinset.Nonempty) : (1 : ℝ) ≤ H.maxAverageDegree := by
  classical
  obtain ⟨e, he⟩ := hne
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := H.ne_of_adj he
    have hS_ne : ({u, v} : Finset V).Nonempty := ⟨u, Finset.mem_insert_self _ _⟩
    have hind := H.inducedAverageDegree_le_maxAverageDegree hS_ne
    have hind_ge : (1 : ℝ) ≤ H.inducedAverageDegree {u, v} := by
      rw [SimpleGraph.inducedAverageDegree_def]
      have hcard : (({u, v} : Finset V).card : ℝ) = 2 := by
        rw [Finset.card_pair huv]; norm_num
      have hsum : (∑ x ∈ ({u, v} : Finset V),
          ((({u, v} : Finset V).filter (H.Adj x)).card : ℝ)) = 2 := by
        rw [Finset.sum_pair huv]
        have hu : ({u, v} : Finset V).filter (H.Adj u) = {v} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hadj⟩
            · exact False.elim (H.loopless.irrefl w hadj)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, he⟩
        have hv : ({u, v} : Finset V).filter (H.Adj v) = {u} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hadj⟩
            · rfl
            · exact False.elim (H.loopless.irrefl w hadj)
          · rintro rfl; exact ⟨Or.inl rfl, he.symm⟩
        rw [hu, hv]; norm_num
      rw [hsum, hcard]; norm_num
    exact hind_ge.trans hind

/-- If `G` has at least one edge and `2 * G.maxAverageDegree ≤ G.maxDegree`, then
`2 ≤ G.maxDegree`, `3 ≤ Fintype.card V`, and `1 ≤ Real.log (Fintype.card V : ℝ)`. -/
theorem card_ge_three_and_one_le_log {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    2 ≤ G.maxDegree ∧ 3 ≤ Fintype.card V ∧ (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := by
  have hneV : Nonempty V := by
    obtain ⟨e, he⟩ := hne
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree :=
    one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hΔ2 : 2 ≤ G.maxDegree := by
    have : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by linarith
    exact_mod_cast this
  have hcard3 : 3 ≤ Fintype.card V := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  refine ⟨hΔ2, hcard3, ?_⟩
  have he : Real.exp 1 ≤ (3 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hle : Real.exp 1 ≤ (Fintype.card V : ℝ) :=
    he.trans (Nat.ofNat_le_cast.mpr hcard3)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Fintype.card V : ℝ) := Real.log_le_log (Real.exp_pos 1) hle

/-- **Subgraph weak-edge lower bound** (`main.tex:741, 764-767`):
if `H` is a finite simple graph with at least one edge, `H.maxDegree ≤ D`,
`H.maxAverageDegree ≤ M`, and `2 * M ≤ D`, then
`(H.edgeFinset.card : ℝ) / (2 * M ^ 2) ≤ ((weakEdgeFinset H D).card : ℝ)`. -/
theorem card_weakEdgeFinset_subgraph_ge {H : SimpleGraph V} [DecidableRel H.Adj]
    {D : ℕ} {M : ℝ} (hne : H.edgeFinset.Nonempty) (hHD : H.maxDegree ≤ D)
    (hHM : H.maxAverageDegree ≤ M) (hMD : 2 * M ≤ (D : ℝ)) :
    (H.edgeFinset.card : ℝ) / (2 * M ^ 2) ≤ ((weakEdgeFinset H D).card : ℝ) := by
  classical
  have hneV : Nonempty V := by
    obtain ⟨e, he⟩ := hne
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hmad1 : (1 : ℝ) ≤ H.maxAverageDegree :=
    one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hM1 : (1 : ℝ) ≤ M := hmad1.trans hHM
  by_cases hlt : H.maxDegree < D
  · rw [weakEdgeFinset_eq_edgeFinset_of_maxDegree_lt H hlt]
    have hden : (1 : ℝ) ≤ 2 * M ^ 2 := by nlinarith
    exact div_le_self (Nat.cast_nonneg _) hden
  · have hEq : H.maxDegree = D := by omega
    subst hEq
    -- Pass to the active-vertex induced subgraph `H_act = H.induce (activeVerts H : Set V)`!
    let S := activeVerts H
    have hS_ne : S.Nonempty := by
      obtain ⟨e, he⟩ := hne
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, mem_activeVerts_of_adj he⟩
    let H_act : SimpleGraph (S : Set V) := H.induce (S : Set V)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    -- Degrees of active vertices are identical in `H_act` and `H`.
    have hdeg_eq : ∀ u : (S : Set V), H_act.degree u = H.degree u.1 := by
      intro u
      rw [← H_act.card_neighborFinset_eq_degree u, ← H.card_neighborFinset_eq_degree u.1]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
      · intro w hw; exact (H.mem_neighborFinset u.1 w.1).mpr ((H_act.mem_neighborFinset u w).mp hw)
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        have hadj : H.Adj u.1 w := (H.mem_neighborFinset u.1 w).mp hw
        exact ⟨⟨w, mem_activeVerts_of_adj hadj.symm⟩,
          (H_act.mem_neighborFinset u _).mpr hadj, rfl⟩
    have hno_iso : ∀ u : (S : Set V), 0 < H_act.degree u := by
      intro u; rw [hdeg_eq u]; exact (Finset.mem_filter.mp u.2).2
    have hmax_eq : H_act.maxDegree = H.maxDegree := by
      refine le_antisymm ?_ ?_
      · obtain ⟨u, hu⟩ := H_act.exists_maximal_degree_vertex
        rw [hu, hdeg_eq u]; exact H.degree_le_maxDegree u.1
      · obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
        have hv_pos : 0 < H.degree v := by
          obtain ⟨e, he⟩ := hne
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ a b =>
            have ha : 0 < H.degree a := (Finset.mem_filter.mp (mem_activeVerts_of_adj he)).2
            have hle := H.degree_le_maxDegree a
            omega
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos⟩
        rw [hv, ← hdeg_eq ⟨v, hvS⟩]
        exact H_act.degree_le_maxDegree ⟨v, hvS⟩
    have had_le_M : H_act.averageDegree ≤ M := by
      have h1 : H_act.averageDegree ≤ H_act.maxAverageDegree :=
        H_act.averageDegree_le_maxAverageDegree
      have h2 : H_act.maxAverageDegree ≤ H.maxAverageDegree :=
        H.maxAverageDegree_induce_le (S : Set V)
      linarith
    have hΔ_act : 2 * H_act.averageDegree ≤ (H_act.maxDegree : ℝ) := by
      rw [hmax_eq]; linarith
    have hweak_act := card_weakEdgeFinset_ge H_act hno_iso hΔ_act
    -- Edge counts of `H_act` and `H` are identical, and weak edges inject from `H_act` to `H`!
    have hedges_eq : H_act.edgeFinset.card = H.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        rw [mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ a b => exact he
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          exact ⟨s(⟨a, mem_activeVerts_of_adj he⟩, ⟨b, mem_activeVerts_of_adj he.symm⟩),
            mem_edgeFinset.mpr he, rfl⟩
    have hweak_le : (weakEdgeFinset H_act H_act.maxDegree).card ≤
        (weakEdgeFinset H H.maxDegree).card := by
      refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
      · intro e he
        rw [Finset.mem_coe, mem_weakEdgeFinset] at he ⊢
        rw [hmax_eq] at he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, isWeakEdge_mk_iff] at he ⊢
          have hlift : ∀ x y : (S : Set V), IsWeakAt H_act H.maxDegree x y →
              IsWeakAt H H.maxDegree x.1 y.1 := by
            intro x y ⟨hxy, hbound⟩
            refine ⟨hxy, ?_⟩
            have hdc : degCount H_act H.maxDegree x = degCount H H.maxDegree x.1 := by
              rw [degCount_eq_card_filter, degCount_eq_card_filter]
              refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
              · intro w hw
                simp only [Finset.mem_filter, mem_neighborFinset] at hw ⊢
                exact ⟨hw.1, by rw [← hdeg_eq w]; exact hw.2⟩
              · intro w₁ _ w₂ _ h; exact Subtype.ext h
              · intro w hw
                simp only [Finset.mem_filter, mem_neighborFinset] at hw
                refine ⟨⟨w, mem_activeVerts_of_adj hw.1.symm⟩,
                  Finset.mem_filter.mpr ⟨(H_act.mem_neighborFinset x _).mpr hw.1, ?_⟩, rfl⟩
                rw [hdeg_eq]; exact hw.2
            rw [← hdc, ← hdeg_eq y]; exact hbound
          rcases he with h1 | h2
          · exact Or.inl (hlift a b h1)
          · exact Or.inr (hlift b a h2)
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
    have had1 : (1 : ℝ) ≤ H_act.averageDegree := one_le_averageDegree H_act hno_iso
    have hden_le : 2 * H_act.averageDegree ^ 2 ≤ 2 * M ^ 2 := by nlinarith
    have hdiv_le : (H.edgeFinset.card : ℝ) / (2 * M ^ 2) ≤
        (H_act.edgeFinset.card : ℝ) / (2 * H_act.averageDegree ^ 2) := by
      rw [hedges_eq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_le
    exact hdiv_le.trans (hweak_act.trans (Nat.cast_le.mpr hweak_le))

/-- Elementary harmonic number upper bound: `∑ i ∈ Icc 1 k, 1 / i ≤ log k + 1` (`main.tex:756`). -/
theorem harmonic_le_log_add_one : ∀ (k : ℕ), 1 ≤ k →
    ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ≤ Real.log (k : ℝ) + 1
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := harmonic_le_log_add_one (k + 1) (by omega)
    have hsplit : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : 1 / ((k + 2 : ℕ) : ℝ) ≤
      Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
      have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = - (1 / ((k + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hpos2.ne']; ring
      linarith
    linarith

/-- Lift a partial `D`-edge-coloring of a spanning subgraph `H' ≤ H` to a partial
`D`-edge-coloring of `H` with identical `color` function and `coloredEdges`. -/
def liftPartialColoring {H' H : SimpleGraph V} (hle : H' ≤ H) {D : ℕ}
    (π' : PartialEdgeColoring H' D) : PartialEdgeColoring H D where
  color := π'.color
  color_eq_none_of_notMem e he := π'.color_eq_none_of_notMem e fun h ↦ he (edgeSet_mono hle h)
  proper := π'.proper

/-- If `π'` colors all edges of `H' = graphOfEdges (H.edgeFinset \ Ew)` (where
`Ew ⊆ H.edgeFinset`), then `liftPartialColoring` has `uncoloredEdges = Ew`. -/
theorem uncoloredEdges_liftPartialColoring [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {Ew : Finset (Sym2 V)} (hEw : Ew ⊆ H.edgeFinset) {D : ℕ}
    (π' : PartialEdgeColoring (graphOfEdges (H.edgeFinset \ Ew)) D)
    (hfull : π'.uncoloredEdges = ∅) :
    (liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) π').uncoloredEdges =
      Ew := by
  have hsub : H.edgeFinset \ Ew ⊆ H.edgeFinset := Finset.sdiff_subset
  ext e
  rw [PartialEdgeColoring.mem_uncoloredEdges]
  simp only [liftPartialColoring]
  constructor
  · rintro ⟨heH, hnone⟩
    by_contra heEw
    have he_in : e ∈ (graphOfEdges (H.edgeFinset \ Ew)).edgeSet := by
      rw [← mem_edgeFinset, edgeFinset_graphOfEdges hsub]
      exact Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr heH, heEw⟩
    have hmem_u : e ∈ π'.uncoloredEdges := π'.mem_uncoloredEdges.mpr ⟨he_in, hnone⟩
    rw [hfull] at hmem_u
    exact Finset.notMem_empty e hmem_u
  · intro heEw
    refine ⟨mem_edgeFinset.mp (hEw heEw), ?_⟩
    apply π'.color_eq_none_of_notMem
    rw [← mem_edgeFinset, edgeFinset_graphOfEdges hsub]
    exact fun h ↦ (Finset.mem_sdiff.mp h).2 heEw

end SubgraphHelpers

section DeterministicMain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pick an orientation `(x, y)` of a `D`-weak edge `e` such that `IsWeakAt H D x y`. -/
noncomputable def orientWeakEdge (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (e : Sym2 V) (he : IsWeakEdge H D e) : { p : V × V // s(p.1, p.2) = e ∧
      IsWeakAt H D p.1 p.2 } :=
  have hex : ∃ p : V × V, s(p.1, p.2) = e ∧ IsWeakAt H D p.1 p.2 := by
    induction e using Sym2.ind with
    | _ u v =>
      rcases (isWeakEdge_mk_iff H D u v).mp he with h1 | h2
      · exact ⟨(u, v), rfl, h1⟩
      · exact ⟨(v, u), Sym2.eq_swap, h2⟩
  ⟨hex.choose, hex.choose_spec⟩

omit [DecidableEq V] in
private theorem weakEdgeFinset_subset_edgeFinset (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) : weakEdgeFinset H D ⊆ H.edgeFinset := by
  intro e he
  have hwk := (mem_weakEdgeFinset H).mp he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset]
    rcases (isWeakEdge_mk_iff H D u v).mp hwk with h1 | h2
    · exact h1.1
    · exact (H.adj_comm u v).mpr h2.1

omit [DecidableEq V] in
private theorem maxDegree_le_of_le {H' H : SimpleGraph V}
    [DecidableRel H'.Adj] [DecidableRel H.Adj] (hle : H' ≤ H) :
    H'.maxDegree ≤ H.maxDegree := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := H'.exists_maximal_degree_vertex
    rw [hv]
    have hdeg : H'.degree v ≤ H.degree v := by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦
        (H.mem_neighborFinset v u).mpr (hle ((H'.mem_neighborFinset v u).mp hu))
    exact hdeg.trans (H.degree_le_maxDegree v)
  · rw [not_nonempty_iff] at hV
    have h0 : H'.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext a b; exact hV.elim a
    omega

private theorem maxDegree_graphOfEdges_congr {E₁ E₂ : Finset (Sym2 V)} (h : E₁ = E₂) :
    (graphOfEdges E₁).maxDegree = (graphOfEdges E₂).maxDegree := by
  subst h; rfl

private noncomputable def detEwList (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (π : PartialEdgeColoring H D) (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) :
    List (V × V) :=
  π.uncoloredEdges.toList.attach.map fun ⟨e, he⟩ ↦
    (orientWeakEdge H e (hweak e (Finset.mem_toList.mp he))).1

omit [DecidableEq V] in
private theorem detEwList_length (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (π : PartialEdgeColoring H D) (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) :
    (detEwList H π hweak).length = π.uncoloredEdges.card := by
  simp [detEwList]

omit [DecidableEq V] in
private theorem detEwList_valid (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (π : PartialEdgeColoring H D) (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) :
    ∀ p ∈ detEwList H π hweak, IsWeakAt H D p.1 p.2 ∧ π.color s(p.1, p.2) = none := by
  intro p hp
  obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp hp
  have hs := (orientWeakEdge H e (hweak e (Finset.mem_toList.mp he))).2
  exact ⟨hs.2, hs.1.symm ▸ (π.mem_uncoloredEdges.mp (Finset.mem_toList.mp he)).2⟩

omit [DecidableEq V] in
private theorem detEwList_uniq (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (π : PartialEdgeColoring H D) (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) :
    ((detEwList H π hweak).map fun p ↦ s(p.1, p.2)).Nodup := by
  have hmap : (detEwList H π hweak).map (fun p ↦ s(p.1, p.2)) = π.uncoloredEdges.toList := by
    dsimp only [detEwList]
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply, List.getElem_attach]
    exact (orientWeakEdge H _ _).2.1
  rw [hmap]
  exact Finset.nodup_toList _

private theorem detBatchStep_weak (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD1 : 1 ≤ D)
    (π : PartialEdgeColoring H D) (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) :
    ∀ e ∈ (chrobakNishizekiM H hD hD1 π (detEwList H π hweak)
      (detEwList_valid H π hweak) (detEwList_uniq H π hweak)).ret.uncoloredEdges,
      IsWeakEdge H D e := by
  intro e he
  set π₁ := (chrobakNishizekiM H hD hD1 π (detEwList H π hweak)
    (detEwList_valid H π hweak) (detEwList_uniq H π hweak)).ret
  have hspec := chrobakNishizekiM_spec H hD hD1 π (detEwList H π hweak)
    (detEwList_valid H π hweak) (detEwList_uniq H π hweak)
  apply hweak e
  rw [π.mem_uncoloredEdges]
  rw [π₁.mem_uncoloredEdges] at he
  refine ⟨he.1, ?_⟩
  by_contra hne
  have hcol : e ∈ π.coloredEdges :=
    π.mem_coloredEdges.mpr ⟨he.1, Option.isSome_iff_ne_none.mpr hne⟩
  have hcol₁ : e ∈ π₁.coloredEdges := hspec.1 hcol
  have his := (π₁.mem_coloredEdges.mp hcol₁).2
  simp [he.2] at his

/-- Iteratively invoke `chrobakNishizekiM` until all remaining uncolored `D`-weak edges are
colored (`main.tex:749, 758-761`). -/
private noncomputable def detBatchColorLoop (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD1 : 1 ≤ D) :
    (fuel : ℕ) → (π : PartialEdgeColoring H D) →
    (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e) →
    TimeM ℕ (PartialEdgeColoring H D)
  | 0, π, _ => pure π
  | fuel + 1, π, hweak =>
    if _hemp : π.uncoloredEdges = ∅ then
      pure π
    else do
      let cnM := chrobakNishizekiM H hD hD1 π (detEwList H π hweak)
        (detEwList_valid H π hweak) (detEwList_uniq H π hweak)
      TimeM.tick cnM.time
      detBatchColorLoop H hD hD1 fuel cnM.ret (detBatchStep_weak H hD hD1 π hweak)

/-- Helper: count of rounds in `detBatchColorLoop` satisfies `rounds ≤ 9 * D^5 * log k + 1`
(and `= 1` when `k = 1`, `= 0` when `k = 0`). -/
private theorem detBatchColorLoop_spec (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hD : H.maxDegree ≤ D) (hD1 : 1 ≤ D) :
    ∀ (fuel : ℕ) (π : PartialEdgeColoring H D)
      (hweak : ∀ e ∈ π.uncoloredEdges, IsWeakEdge H D e),
      π.uncoloredEdges.card ≤ fuel →
      let res := detBatchColorLoop H hD hD1 fuel π hweak
      res.ret.uncoloredEdges = ∅ ∧
      (π.uncoloredEdges.card = 0 → res.time = 0) ∧
      (π.uncoloredEdges.card = 1 →
        res.time ≤ 6 * H.edgeFinset.card + (15 * D + 21) + 1) ∧
      (∀ (k : ℕ), 1 ≤ k → π.uncoloredEdges.card ≤ k →
        (res.time : ℝ) ≤ (9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) + 1) *
          (6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (k : ℝ) + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro π hweak hle
    have h0 : π.uncoloredEdges.card = 0 := Nat.eq_zero_of_le_zero hle
    have hemp : π.uncoloredEdges = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨hemp, fun _ ↦ rfl, fun h ↦ by omega, fun k hk _ ↦ ?_⟩
    simp only [detBatchColorLoop, TimeM.time_pure, Nat.cast_zero]
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
    positivity
  | succ fuel ih =>
    intro π hweak hle
    by_cases hemp : π.uncoloredEdges = ∅
    · have hrun : detBatchColorLoop H hD hD1 (fuel + 1) π hweak = pure π := by
        unfold detBatchColorLoop
        exact dite_eq_left hemp
      have h0 : π.uncoloredEdges.card = 0 := Finset.card_eq_zero.mpr hemp
      dsimp only
      rw [hrun]
      refine ⟨hemp, fun _ ↦ rfl, fun h ↦ by omega, fun k hk _ ↦ ?_⟩
      simp only [TimeM.time_pure, Nat.cast_zero]
      have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
      positivity
    · set EwList := detEwList H π hweak
      set cnM := chrobakNishizekiM H hD hD1 π EwList
        (detEwList_valid H π hweak) (detEwList_uniq H π hweak)
      set π₁ := cnM.ret
      set hweak₁ := detBatchStep_weak H hD hD1 π hweak
      have hrun : detBatchColorLoop H hD hD1 (fuel + 1) π hweak =
          (do TimeM.tick cnM.time; detBatchColorLoop H hD hD1 fuel π₁ hweak₁) := by
        conv_lhs => unfold detBatchColorLoop
        exact dite_eq_right hemp
      dsimp only
      rw [hrun]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hlen_Ew : EwList.length = π.uncoloredEdges.card := detEwList_length H π hweak
      have hpos_u : 1 ≤ π.uncoloredEdges.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
      have hcn : π.coloredEdges ⊆ π₁.coloredEdges ∧
          π₁.coloredEdges \ π.coloredEdges ⊆
            (EwList.map fun p ↦ s(p.1, p.2)).toFinset ∧
          EwList.length ≤ 9 * D ^ 5 * (π₁.coloredEdges \ π.coloredEdges).card ∧
          cnM.time ≤ 6 * H.edgeFinset.card + (15 * D + 21) * EwList.length + 1 :=
        chrobakNishizekiM_spec H hD hD1 π EwList
          (detEwList_valid H π hweak) (detEwList_uniq H π hweak)
      have hnew_pos : 1 ≤ (π₁.coloredEdges \ π.coloredEdges).card := by
        have h1 := hcn.2.2.1
        rw [hlen_Ew] at h1
        by_contra h0
        have hz : (π₁.coloredEdges \ π.coloredEdges).card = 0 := by omega
        rw [hz, mul_zero] at h1
        omega
      have hu_drop : π₁.uncoloredEdges.card + (π₁.coloredEdges \ π.coloredEdges).card =
          π.uncoloredEdges.card := by
        have h1 := π.card_coloredEdges_add_uncoloredEdges
        have h2 := π₁.card_coloredEdges_add_uncoloredEdges
        have hcard_diff := Finset.card_sdiff_add_card_eq_card hcn.1
        omega
      have hu₁_lt : π₁.uncoloredEdges.card < π.uncoloredEdges.card := by omega
      have hih := ih π₁ hweak₁ (by omega)
      refine ⟨hih.1, fun h0 ↦ by omega, ?_, ?_⟩
      · intro h1
        have hu₁0 : π₁.uncoloredEdges.card = 0 := by omega
        have ht0 := hih.2.1 hu₁0
        have hct := hcn.2.2.2
        rw [hlen_Ew, h1, mul_one] at hct
        omega
      · intro k hk hu_le_k
        set stepCost : ℝ := 6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (k : ℝ) + 1
        have hstep_pos : 0 ≤ stepCost := by positivity
        have hct_le : (cnM.time : ℝ) ≤ stepCost := by
          have h1 : cnM.time ≤ 6 * H.edgeFinset.card + (15 * D + 21) * k + 1 := by
            have := hcn.2.2.2; rw [hlen_Ew] at this
            have : (15 * D + 21) * π.uncoloredEdges.card ≤ (15 * D + 21) * k :=
              Nat.mul_le_mul_left _ hu_le_k
            omega
          dsimp only [stepCost]
          exact_mod_cast h1
        by_cases hu₁0 : π₁.uncoloredEdges.card = 0
        · rw [hih.2.1 hu₁0, add_zero]
          have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
          have hfac : (1 : ℝ) ≤ 9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) + 1 := by
            have : 0 ≤ 9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) := by positivity
            linarith
          calc (cnM.time : ℝ)
              ≤ stepCost := hct_le
            _ = 1 * stepCost := (one_mul _).symm
            _ ≤ (9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) + 1) * stepCost :=
                mul_le_mul_of_nonneg_right hfac hstep_pos
        · have hu₁_pos : 1 ≤ π₁.uncoloredEdges.card := by omega
          have hih_k₁ := hih.2.2.2 π₁.uncoloredEdges.card hu₁_pos le_rfl
          have hstep₁_le : (6 * (H.edgeFinset.card : ℝ) +
              (15 * (D : ℝ) + 21) * (π₁.uncoloredEdges.card : ℝ) + 1) ≤ stepCost := by
            have hle_r : (π₁.uncoloredEdges.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
            dsimp only [stepCost]; nlinarith
          have hih_le : ((detBatchColorLoop H hD hD1 fuel π₁ hweak₁).time : ℝ) ≤
              (9 * (D : ℝ) ^ 5 * Real.log (π₁.uncoloredEdges.card : ℝ) + 1) * stepCost :=
            hih_k₁.trans (mul_le_mul_of_nonneg_left hstep₁_le (by
              have : 0 ≤ Real.log (π₁.uncoloredEdges.card : ℝ) :=
                Real.log_nonneg (Nat.one_le_cast.mpr hu₁_pos)
              positivity))
          -- Key logarithmic decrease: `9 * D^5 * log u₁ + 1 ≤ 9 * D^5 * log k`!
          have hratio : (π₁.uncoloredEdges.card : ℝ) / (k : ℝ) ≤ 1 - 1 / (9 * (D : ℝ) ^ 5) := by
            have hD5_pos : (0 : ℝ) < 9 * (D : ℝ) ^ 5 := by
              have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
              positivity
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            have hu_pos_r : (0 : ℝ) < (π.uncoloredEdges.card : ℝ) := Nat.cast_pos.mpr hpos_u
            have hprog : (π.uncoloredEdges.card : ℝ) ≤
                9 * (D : ℝ) ^ 5 * ((π₁.coloredEdges \ π.coloredEdges).card : ℝ) := by
              have := hcn.2.2.1; rw [hlen_Ew] at this; exact_mod_cast this
            have hdrop_r : (π₁.uncoloredEdges.card : ℝ) +
                ((π₁.coloredEdges \ π.coloredEdges).card : ℝ) = (π.uncoloredEdges.card : ℝ) := by
              exact_mod_cast hu_drop
            have hu₁_le_u : (π₁.uncoloredEdges.card : ℝ) ≤
                (1 - 1 / (9 * (D : ℝ) ^ 5)) * (π.uncoloredEdges.card : ℝ) := by
              have hdiv_p : (π.uncoloredEdges.card : ℝ) / (9 * (D : ℝ) ^ 5) ≤
                  ((π₁.coloredEdges \ π.coloredEdges).card : ℝ) :=
                (div_le_iff₀ hD5_pos).mpr (by linarith)
              have hrew : (1 - 1 / (9 * (D : ℝ) ^ 5)) * (π.uncoloredEdges.card : ℝ) =
                  (π.uncoloredEdges.card : ℝ) -
                    (π.uncoloredEdges.card : ℝ) / (9 * (D : ℝ) ^ 5) := by
                ring
              linarith
            have hfac_nn : 0 ≤ 1 - 1 / (9 * (D : ℝ) ^ 5) := by
              have h1 : (1 : ℝ) ≤ 9 * (D : ℝ) ^ 5 := by
                have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
                have : (1 : ℝ) ≤ (D : ℝ) ^ 5 := one_le_pow₀ this
                linarith
              rw [sub_nonneg, div_le_one hD5_pos]; exact h1
            have hu_le_k_r : (π.uncoloredEdges.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hu_le_k
            rw [div_le_iff₀ hk_pos]
            exact hu₁_le_u.trans (mul_le_mul_of_nonneg_left hu_le_k_r hfac_nn)
          have hlog_drop : 9 * (D : ℝ) ^ 5 * Real.log (π₁.uncoloredEdges.card : ℝ) + 1 ≤
              9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) := by
            have hu₁_pos_r : (0 : ℝ) < (π₁.uncoloredEdges.card : ℝ) := Nat.cast_pos.mpr hu₁_pos
            have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            have hD5_pos : (0 : ℝ) < 9 * (D : ℝ) ^ 5 := by
              have : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
              positivity
            have h1 := Real.log_le_sub_one_of_pos (div_pos hu₁_pos_r hk_pos_r)
            rw [Real.log_div hu₁_pos_r.ne' hk_pos_r.ne'] at h1
            have h2 : Real.log (π₁.uncoloredEdges.card : ℝ) - Real.log (k : ℝ) ≤
                -(1 / (9 * (D : ℝ) ^ 5)) := by linarith
            have h3 := mul_le_mul_of_nonneg_left h2 hD5_pos.le
            have hcancel : 9 * (D : ℝ) ^ 5 * (-(1 / (9 * (D : ℝ) ^ 5))) = -1 := by
              field_simp [hD5_pos.ne']
            linarith
          push_cast
          calc (cnM.time : ℝ) + ((detBatchColorLoop H hD hD1 fuel π₁ hweak₁).time : ℝ)
              ≤ stepCost + (9 * (D : ℝ) ^ 5 * Real.log (π₁.uncoloredEdges.card : ℝ) +
                1) * stepCost :=
                add_le_add hct_le hih_le
            _ = (9 * (D : ℝ) ^ 5 * Real.log (π₁.uncoloredEdges.card : ℝ) + 1 + 1) * stepCost := by
              ring
            _ ≤ (9 * (D : ℝ) ^ 5 * Real.log (k : ℝ) + 1) * stepCost :=
                mul_le_mul_of_nonneg_right (by linarith) hstep_pos

private noncomputable def detPeelEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : Finset (Sym2 V) :=
  if H.maxDegree < D then H.edgeFinset
  else ((weakEdgeFinset H D).toList.take
    (Nat.ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2)))).toFinset

private theorem detPeelEdges_subset_weak (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : detPeelEdges H D M ⊆ weakEdgeFinset H D := by
  dsimp only [detPeelEdges]
  split_ifs with hlt
  · rw [weakEdgeFinset_eq_edgeFinset_of_maxDegree_lt H hlt]
  · intro e he
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp he))

private theorem detPeelEdges_subset_edges (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : detPeelEdges H D M ⊆ H.edgeFinset :=
  (detPeelEdges_subset_weak H D M).trans (weakEdgeFinset_subset_edgeFinset H D)

private theorem detRecH'_maxDegree_le (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (M : ℝ) (hHD : H.maxDegree ≤ D) :
    (graphOfEdges (H.edgeFinset \ detPeelEdges H D M)).maxDegree ≤ D :=
  (maxDegree_le_of_le (graphOfEdges_le_of_subset Finset.sdiff_subset)).trans hHD

private theorem detRecH'_maxAverageDegree_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) {M : ℝ} (hHM : H.maxAverageDegree ≤ M) :
    (graphOfEdges (H.edgeFinset \ detPeelEdges H D M)).maxAverageDegree ≤ M :=
  (SimpleGraph.maxAverageDegree_mono (graphOfEdges_le_of_subset Finset.sdiff_subset)).trans hHM

omit [DecidableEq V] in
private theorem detD1_of_nonempty {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} {M : ℝ}
    (hne : H.edgeFinset.Nonempty) (hHM : H.maxAverageDegree ≤ M) (hMD : 2 * M ≤ (D : ℝ)) :
    1 ≤ D := by
  have hmad1 : (1 : ℝ) ≤ H.maxAverageDegree :=
    one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hM1 : (1 : ℝ) ≤ M := hmad1.trans hHM
  exact_mod_cast (show (1 : ℝ) ≤ (D : ℝ) by linarith)

/-- **Deterministic recursive algorithm (Lemma 13, part 2)** (`lem:main`, `main.tex:724-775`):
given a subgraph `H` (`H.maxDegree ≤ D`, `H.maxAverageDegree ≤ M`, `2 * M ≤ D`), recursively
peels `Ew` (all of `H` when `H.maxDegree < D`, else `⌈|E(H)| / (2 * M^2)⌉` weak edges), colors
`H' = H - Ew` recursively, and extends the coloring across `Ew` via `detBatchColorLoop`. -/
noncomputable def recursiveColorDetM (D : ℕ) (M : ℝ) :
    (fuel : ℕ) → (H : SimpleGraph V) → [DecidableRel H.Adj] →
    (hHD : H.maxDegree ≤ D) → (hHM : H.maxAverageDegree ≤ M) → (hMD : 2 * M ≤ (D : ℝ)) →
    TimeM ℕ (PartialEdgeColoring H D)
  | 0, H, _, _, _, _ => pure (PartialEdgeColoring.empty H D)
  | fuel + 1, H, _, hHD, hHM, hMD =>
    if hne : H.edgeFinset.Nonempty then do
      -- Finding non-isolated vertices, degrees, `d^D`, and `Ew` takes `O(|E(H)|)` ticks.
      TimeM.tick (4 * H.edgeFinset.card + 1)
      let Ew := detPeelEdges H D M
      let H' := graphOfEdges (H.edgeFinset \ Ew)
      let recM := recursiveColorDetM D M fuel H'
        (detRecH'_maxDegree_le H M hHD) (detRecH'_maxAverageDegree_le H D hHM) hMD
      TimeM.tick recM.time
      let π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) recM.ret
      if hfull' : recM.ret.uncoloredEdges = ∅ then
        have hD1 : 1 ≤ D := detD1_of_nonempty hne hHM hMD
        have hu_eq : π_lift.uncoloredEdges = Ew :=
          uncoloredEdges_liftPartialColoring (detPeelEdges_subset_edges H D M) recM.ret hfull'
        detBatchColorLoop H hHD hD1 Ew.card π_lift (fun e he ↦ by
          have he' : e ∈ Ew := hu_eq ▸ he
          exact (mem_weakEdgeFinset H).mp (detPeelEdges_subset_weak H D M he'))
      else
        pure π_lift
    else
      pure (PartialEdgeColoring.empty H D)

/-- **Lemma 13 (part 2, deterministic)** (`lem:main`, `main.tex:724-731, 758-773`):
for every finite simple graph `H` (`H.maxDegree ≤ D`, `H.maxAverageDegree ≤ M`, `2 * M ≤ D`,
`H.edgeFinset.card ≤ fuel`, and `1 ≤ Real.log (Fintype.card V : ℝ)`), `recursiveColorDetM` returns
a total `PartialEdgeColoring H D` (`uncoloredEdges = ∅`) in deterministic time at most
`1200 * |E(H)| * D^5 * (M^2 + D) * log |V|`. -/
theorem recursiveColorDetM_spec (D : ℕ) (M : ℝ) :
    ∀ (fuel : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
      (hHD : H.maxDegree ≤ D) (hHM : H.maxAverageDegree ≤ M) (hMD : 2 * M ≤ (D : ℝ)),
      H.edgeFinset.card ≤ fuel →
      (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) →
      let res := recursiveColorDetM D M fuel H hHD hHM hMD
      res.ret.uncoloredEdges = ∅ ∧
      (res.time : ℝ) ≤
        1200 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
          Real.log (Fintype.card V : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H _ hHD hHM hMD hle hlog
    have h0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨?_, ?_⟩
    · rw [recursiveColorDetM, TimeM.ret_pure, PartialEdgeColoring.uncoloredEdges_empty, h0]
    · simp [recursiveColorDetM, h0]
  | succ fuel ih =>
    intro H _ hHD hHM hMD hle hlog
    by_cases hne : H.edgeFinset.Nonempty
    · have hmad1 : (1 : ℝ) ≤ H.maxAverageDegree :=
        one_le_maxAverageDegree_of_edgeFinset_nonempty hne
      have hM1 : (1 : ℝ) ≤ M := hmad1.trans hHM
      have hD2_r : (2 : ℝ) ≤ (D : ℝ) := by linarith
      have hD1 : 1 ≤ D := detD1_of_nonempty hne hHM hMD
      have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
      have hm_pos : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr hne
      have hm_pos_r : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr hm_pos
      -- Bound `Real.log |E(H)| ≤ 2 * Real.log |V|`.
      have hlog_m : Real.log (H.edgeFinset.card : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) := by
        have hm_le_sq : (H.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          have h1 : 2 * H.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
            rw [← H.sum_degrees_eq_twice_card_edges]
            calc ∑ v : V, H.degree v ≤ ∑ _v : V, Fintype.card V :=
                  Finset.sum_le_sum fun v _ ↦ (H.degree_lt_card_verts v).le
              _ = Fintype.card V * Fintype.card V := by simp
          have h2 : H.edgeFinset.card ≤ Fintype.card V ^ 2 := by rw [sq]; omega
          exact_mod_cast h2
        calc Real.log (H.edgeFinset.card : ℝ)
            ≤ Real.log ((Fintype.card V : ℝ) ^ 2) :=
              Real.log_le_log (Nat.cast_pos.mpr hm_pos) hm_le_sq
          _ = 2 * Real.log (Fintype.card V : ℝ) := by rw [Real.log_pow]; norm_num
      set allWeak := weakEdgeFinset H D
      have hweak_ge := card_weakEdgeFinset_subgraph_ge hne hHD hHM hMD
      set cap : ℕ := Nat.ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2))
      have hcap_le_weak : cap ≤ allWeak.card := Nat.ceil_le.mpr hweak_ge
      have hcap_pos : 1 ≤ cap :=
        Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity))
      set Ew : Finset (Sym2 V) := detPeelEdges H D M
      have hEw_sub_weak : Ew ⊆ allWeak := detPeelEdges_subset_weak H D M
      have hEw_sub_edges : Ew ⊆ H.edgeFinset := detPeelEdges_subset_edges H D M
      have hEw_pos : 1 ≤ Ew.card := by
        dsimp only [Ew, detPeelEdges]
        split_ifs with hlt
        · exact hm_pos
        · rw [List.toFinset_card_of_nodup
            ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
            List.length_take, Finset.length_toList]
          omega
      set H' := graphOfEdges (H.edgeFinset \ Ew)
      have hH'_edges : H'.edgeFinset.card + Ew.card = H.edgeFinset.card := by
        rw [edgeFinset_graphOfEdges Finset.sdiff_subset]
        exact Finset.card_sdiff_add_card_eq_card hEw_sub_edges
      have hH'_le_fuel : H'.edgeFinset.card ≤ fuel := by omega
      set recM := recursiveColorDetM D M fuel H'
        (detRecH'_maxDegree_le H M hHD) (detRecH'_maxAverageDegree_le H D hHM) hMD
      have hih := ih H' (detRecH'_maxDegree_le H M hHD)
        (detRecH'_maxAverageDegree_le H D hHM) hMD hH'_le_fuel hlog
      have hfull' : recM.ret.uncoloredEdges = ∅ := hih.1
      set π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) recM.ret
      have hu_eq : π_lift.uncoloredEdges = Ew :=
        uncoloredEdges_liftPartialColoring hEw_sub_edges recM.ret hfull'
      set hweak_lift : ∀ e ∈ π_lift.uncoloredEdges, IsWeakEdge H D e :=
        fun e he ↦ (mem_weakEdgeFinset H).mp (hEw_sub_weak (hu_eq ▸ he))
      have hrun : recursiveColorDetM D M (fuel + 1) H hHD hHM hMD =
          (do TimeM.tick (4 * H.edgeFinset.card + 1)
              TimeM.tick recM.time
              detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift) := by
        conv_lhs => unfold recursiveColorDetM
        rw [dite_eq_left hne]
        dsimp only
        congr 1; funext _; congr 1; funext _
        exact dite_eq_left hfull'
      dsimp only
      rw [hrun]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hbatch := detBatchColorLoop_spec H hHD hD1 Ew.card π_lift hweak_lift (by rw [hu_eq])
      refine ⟨hbatch.1, ?_⟩
      -- Bound `4 * m + 1 + recTime + batchTime` using our telescoping potential!
      have hrec_t : (recM.time : ℝ) ≤
          1200 * (H'.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
            Real.log (Fintype.card V : ℝ) := hih.2
      have hEw_le_m : Ew.card ≤ H.edgeFinset.card := Finset.card_le_card hEw_sub_edges
      have hlog_Ew : Real.log (Ew.card : ℝ) ≤ 2 * Real.log (Fintype.card V : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr hEw_pos) (Nat.cast_le.mpr hEw_le_m)).trans hlog_m
      have hrounds_le : 9 * (D : ℝ) ^ 5 * Real.log (Ew.card : ℝ) + 1 ≤
          19 * (D : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ) := by
        have hD5_ge : (1 : ℝ) ≤ (D : ℝ) ^ 5 := one_le_pow₀ (by linarith)
        nlinarith only [hlog_Ew, hD5_ge, hlog]
      by_cases hlt : H.maxDegree < D
      · -- Bottom level: `Ew = H.edgeFinset`, `H'.edgeFinset = ∅`, NO recursive cost!
        have hH'0 : H'.edgeFinset.card = 0 := by
          have hcard_eq : Ew.card = H.edgeFinset.card :=
            congrArg Finset.card (by simp only [Ew, detPeelEdges, hlt, ↓reduceIte])
          omega
        rw [hH'0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul] at hrec_t
        have hbt := hbatch.2.2.2 Ew.card hEw_pos (by rw [hu_eq])
        have hstep_le : 6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (Ew.card : ℝ) + 1 ≤
            32 * (D : ℝ) * (H.edgeFinset.card : ℝ) := by
          have hEw_r : (Ew.card : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_le.mpr hEw_le_m
          nlinarith only [hEw_r, hm_pos_r, hD2_r]
        have hbt_le : ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ) ≤
            608 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 6 * Real.log (Fintype.card V : ℝ) := by
          calc ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ)
              ≤ (9 * (D : ℝ) ^ 5 * Real.log (Ew.card : ℝ) + 1) *
                  (6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (Ew.card : ℝ) + 1) := hbt
            _ ≤ (19 * (D : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ)) *
                  (32 * (D : ℝ) * (H.edgeFinset.card : ℝ)) :=
                mul_le_mul hrounds_le hstep_le (by positivity) (by positivity)
            _ = 608 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 6 * Real.log (Fintype.card V : ℝ) := by
              ring
        have hprep_le : (4 * (H.edgeFinset.card : ℝ) + 1) ≤
            5 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) := by
          have hD5 : (1 : ℝ) ≤ (D : ℝ) ^ 5 := one_le_pow₀ (by linarith)
          have hMD_ge : (1 : ℝ) ≤ M ^ 2 + (D : ℝ) := by nlinarith only [hM1, hD2_r]
          have hprod1 : (1 : ℝ) ≤ (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) := by nlinarith only [hD5, hMD_ge]
          have hprod : (1 : ℝ) ≤
              (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) * Real.log (Fintype.card V : ℝ) := by
            nlinarith only [hprod1, hlog]
          nlinarith only [hm_pos_r, hprod]
        have hD6_le : (D : ℝ) ^ 6 ≤ (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) := by
          have : (D : ℝ) ^ 6 = (D : ℝ) ^ 5 * (D : ℝ) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hM1]) (by positivity)
        have hbt_final : ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ) ≤
            608 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hD6_le (show 0 ≤
            608 * (H.edgeFinset.card : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (Fintype.card V : ℝ))
          linarith only [hbt_le, h2]
        have h0_le : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
            Real.log (Fintype.card V : ℝ) := by positivity
        push_cast
        linarith only [hprep_le, hrec_t, hbt_final, h0_le]
      · -- Main recursive level (`H.maxDegree = D`): `Ew.card = cap = ⌈m / (2 * M^2)⌉`!
        have hEw_eq_cap : Ew.card = cap := by
          have hEw_def : Ew = (allWeak.toList.take cap).toFinset := by
            simp only [Ew, detPeelEdges, hlt, ↓reduceIte, allWeak, cap]
          rw [hEw_def, List.toFinset_card_of_nodup
            ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
            List.length_take, Finset.length_toList]
          omega
        have hEw_ge_frac : (H.edgeFinset.card : ℝ) / (2 * M ^ 2) ≤ (Ew.card : ℝ) := by
          rw [hEw_eq_cap]; exact Nat.le_ceil _
        have hm_le_tele : (H.edgeFinset.card : ℝ) ≤ 2 * M ^ 2 * (Ew.card : ℝ) := by
          have h := (div_le_iff₀ (show (0 : ℝ) < 2 * M ^ 2 by positivity)).mp hEw_ge_frac
          linarith only [h]
        have hH'_r : (H'.edgeFinset.card : ℝ) + (Ew.card : ℝ) = (H.edgeFinset.card : ℝ) := by
          exact_mod_cast hH'_edges
        -- Show `prep + batchTime ≤ 1200 * Ew.card * D^5 * (M^2 + D) * log n`!
        have hlevel_le : (4 * (H.edgeFinset.card : ℝ) + 1) +
            ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ) ≤
            1200 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) := by
          have hD5 : (1 : ℝ) ≤ (D : ℝ) ^ 5 := one_le_pow₀ (by linarith)
          have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith only [hM1]
          have hEw1 : (1 : ℝ) ≤ (Ew.card : ℝ) := Nat.one_le_cast.mpr hEw_pos
          have hD5log : (1 : ℝ) ≤ (D : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ) := by
            nlinarith only [hD5, hlog]
          have hprep : 4 * (H.edgeFinset.card : ℝ) + 1 ≤
              10 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                Real.log (Fintype.card V : ℝ) := by
            have h1 : 4 * (H.edgeFinset.card : ℝ) + 1 ≤ 10 * (Ew.card : ℝ) * M ^ 2 := by
              nlinarith only [hm_le_tele, hEw1, hM2]
            have h2 : M ^ 2 ≤ (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) * Real.log (Fintype.card V : ℝ) := by
              have hle_sum : M ^ 2 ≤ M ^ 2 + (D : ℝ) := by linarith only [hD2_r]
              have hmul := mul_le_mul_of_nonneg_left hD5log (show (0 : ℝ) ≤ M ^ 2 + (D : ℝ) by
                linarith only [hM2, hD2_r])
              nlinarith only [hle_sum, hmul]
            nlinarith only [h1, h2, hEw1]
          by_cases hcap1 : cap = 1
          · -- `Ew.card = 1`: ONLY ONE round of Chrobak–Nishizeki!
            have hbt1 : ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ) ≤
                6 * (H.edgeFinset.card : ℝ) + 15 * (D : ℝ) + 22 := by
              have h := hbatch.2.2.1 (by rw [hu_eq, hEw_eq_cap, hcap1])
              exact_mod_cast h
            have hEw1_eq : (Ew.card : ℝ) = 1 := by rw [hEw_eq_cap, hcap1]; norm_num
            have h1 : 6 * (H.edgeFinset.card : ℝ) + 15 * (D : ℝ) + 22 ≤
                40 * (M ^ 2 + (D : ℝ)) := by
              have hm2M : (H.edgeFinset.card : ℝ) ≤ 2 * M ^ 2 := by
                rw [hEw1_eq, mul_one] at hm_le_tele; exact hm_le_tele
              linarith only [hm2M, hM2, hD2_r]
            have h2 : 40 * (M ^ 2 + (D : ℝ)) ≤
                40 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                  Real.log (Fintype.card V : ℝ) := by
              rw [hEw1_eq, mul_one]
              have hmul := mul_le_mul_of_nonneg_left hD5log
                (show (0 : ℝ) ≤ 40 * (M ^ 2 + (D : ℝ)) by linarith only [hM2, hD2_r])
              linarith only [hmul]
            have h0_le : (0 : ℝ) ≤ (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                Real.log (Fintype.card V : ℝ) := by positivity
            linarith only [hprep, hbt1, h1, h2, h0_le]
          · -- `Ew.card = cap ≥ 2`: use `hm_le_tele` directly!
            have hstep_le : 6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (Ew.card : ℝ) + 1 ≤
                50 * (Ew.card : ℝ) * (M ^ 2 + (D : ℝ)) := by
              nlinarith only [hm_le_tele, hEw1, hM2, hD2_r]
            have hbt := hbatch.2.2.2 Ew.card hEw_pos (by rw [hu_eq])
            have hbt_le : ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ) ≤
                950 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                  Real.log (Fintype.card V : ℝ) := by
              calc ((detBatchColorLoop H hHD hD1 Ew.card π_lift hweak_lift).time : ℝ)
                  ≤ (9 * (D : ℝ) ^ 5 * Real.log (Ew.card : ℝ) + 1) *
                      (6 * (H.edgeFinset.card : ℝ) + (15 * (D : ℝ) + 21) * (Ew.card : ℝ) + 1) := hbt
                _ ≤ (19 * (D : ℝ) ^ 5 * Real.log (Fintype.card V : ℝ)) *
                      (50 * (Ew.card : ℝ) * (M ^ 2 + (D : ℝ))) :=
                    mul_le_mul hrounds_le hstep_le (by positivity) (by positivity)
                _ = 950 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                      Real.log (Fintype.card V : ℝ) := by ring
            have h0_le : (0 : ℝ) ≤ (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
                Real.log (Fintype.card V : ℝ) := by positivity
            linarith only [hprep, hbt_le, h0_le]
        -- Telescoping sum!
        push_cast
        have htele : 1200 * (Ew.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) +
            1200 * (H'.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) =
            1200 * (H.edgeFinset.card : ℝ) * (D : ℝ) ^ 5 * (M ^ 2 + (D : ℝ)) *
              Real.log (Fintype.card V : ℝ) := by
          rw [← hH'_r]; ring
        linarith only [hlevel_le, hrec_t, htele]
    · have hrun : recursiveColorDetM D M (fuel + 1) H hHD hHM hMD =
          pure (PartialEdgeColoring.empty H D) := by
        conv_lhs => unfold recursiveColorDetM
        exact dite_eq_right hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      dsimp only
      rw [hrun]
      refine ⟨?_, ?_⟩
      · rw [TimeM.ret_pure, PartialEdgeColoring.uncoloredEdges_empty, hne]
      · simp [hne]

/-- Combine total edge colorings of a list of pairwise-disjoint edge finsets covering
`G.edgeFinset` into a single `G.EdgeColoring (Fin G.maxDegree)` using disjoint color palettes
(`(P1)` of `IsDeltaCPartition`, `main.tex:792`). -/
def combinePartitionColorings {G : SimpleGraph V} [DecidableRel G.Adj]
    (Es : List (Finset (Sym2 V)))
    (hsub : ∀ E ∈ Es, E ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ E ∈ Es, e ∈ E)
    (hsum : G.maxDegree = (Es.map fun E ↦ (graphOfEdges E).maxDegree).sum)
    (cols : ∀ i : Fin Es.length,
      (graphOfEdges (Es[i.1]'i.2)).EdgeColoring (Fin (graphOfEdges (Es[i.1]'i.2)).maxDegree)) :
    G.EdgeColoring (Fin G.maxDegree) :=
  let offset : ℕ → ℕ := fun k ↦ ((Es.take k).map fun E ↦ (graphOfEdges E).maxDegree).sum
  have hmem_idx : ∀ e : G.edgeSet, ∃ i : Fin Es.length, e.1 ∈ Es[i.1]'i.2 := by
    intro e
    obtain ⟨E, hE, heE⟩ := hcov e.1 (mem_edgeFinset.mpr e.2)
    rw [List.mem_iff_getElem] at hE
    obtain ⟨i, hi, rfl⟩ := hE
    exact ⟨⟨i, hi⟩, heE⟩
  have hoffset_bound : ∀ (i : Fin Es.length) (c : Fin (graphOfEdges (Es[i.1]'i.2)).maxDegree),
      offset i.1 + c.1 < G.maxDegree := by
    intro i c
    rw [hsum]
    have hsplit : Es = Es.take i.1 ++ Es[i.1]'i.2 :: Es.drop (i.1 + 1) := by
      have h1 := List.take_append_drop i.1 Es
      have h2 : Es.drop i.1 = Es[i.1]'i.2 :: Es.drop (i.1 + 1) :=
        List.drop_eq_getElem_cons i.2
      rw [← h2]; exact h1.symm
    conv_rhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, offset]
    omega
  -- Choose the first part containing `e` via `List.find?`.
  let idxOpt : G.edgeSet → Option (Fin Es.length) := fun e ↦
    (List.finRange Es.length).find? (fun k ↦ decide (e.1 ∈ Es[k.1]'k.2))
  have hidx_some : ∀ e : G.edgeSet, (idxOpt e).isSome := by
    intro e
    obtain ⟨i₀, hi₀⟩ := hmem_idx e
    rw [Option.isSome_iff_exists]
    cases hf : idxOpt e with
    | none =>
      have hall := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀)
      simp [hi₀] at hall
    | some k => exact ⟨k, rfl⟩
  let idxOf : G.edgeSet → Fin Es.length := fun e ↦ (idxOpt e).get (hidx_some e)
  have hidx_mem : ∀ e : G.edgeSet, e.1 ∈ (graphOfEdges (Es[(idxOf e).1]'(idxOf e).2)).edgeSet := by
    intro e
    rw [← mem_edgeFinset, edgeFinset_graphOfEdges (hsub _ (List.getElem_mem (idxOf e).2))]
    have hf := List.find?_some (Option.some_get (hidx_some e)).symm
    exact decide_eq_true_eq.mp hf
  have hproper_aux : ∀ (e₁ e₂ : G.edgeSet) (x : V) (i₁ i₂ : Fin Es.length)
      (hi₁_mem : e₁.1 ∈ (graphOfEdges (Es[i₁.1]'i₁.2)).edgeSet)
      (hi₂_mem : e₂.1 ∈ (graphOfEdges (Es[i₂.1]'i₂.2)).edgeSet),
      e₁ ≠ e₂ → x ∈ e₁.1 → x ∈ e₂.1 →
      offset i₁.1 + (cols i₁ ⟨e₁.1, hi₁_mem⟩).1 = offset i₂.1 + (cols i₂ ⟨e₂.1, hi₂_mem⟩).1 →
      False := by
    intro e₁ e₂ x i₁ i₂ hi₁_mem hi₂_mem hne hx₁ hx₂ heq
    have hi_eq : i₁ = i₂ := by
      by_contra hne_i
      have hlt_imp : ∀ a b : Fin Es.length, a.1 < b.1 →
          offset a.1 + (graphOfEdges (Es[a.1]'a.2)).maxDegree ≤ offset b.1 := by
        intro a b hab
        have htake : Es.take b.1 =
            Es.take a.1 ++ Es[a.1]'a.2 :: (Es.take b.1).drop (a.1 + 1) := by
          have h1 := (List.take_append_drop a.1 (Es.take b.1)).symm
          rw [List.take_take, Nat.min_eq_left hab.le] at h1
          have ha_lt : a.1 < (Es.take b.1).length := by rw [List.length_take]; omega
          have h2 := List.drop_eq_getElem_cons ha_lt
          rw [List.getElem_take] at h2
          rw [h2] at h1
          exact h1
        dsimp only [offset]
        conv_rhs => rw [htake]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      rcases lt_or_gt_of_ne (fun h ↦ hne_i (Fin.ext h)) with hlt | hgt
      · have h1 := hlt_imp i₁ i₂ hlt
        have h2 := (cols i₁ ⟨e₁.1, hi₁_mem⟩).2
        omega
      · have h1 := hlt_imp i₂ i₁ hgt
        have h2 := (cols i₂ ⟨e₂.1, hi₂_mem⟩).2
        omega
    subst hi_eq
    have hcol_eq : cols i₁ ⟨e₁.1, hi₁_mem⟩ = cols i₁ ⟨e₂.1, hi₂_mem⟩ := Fin.ext (by omega)
    have hsub_ne : (⟨e₁.1, hi₁_mem⟩ : (graphOfEdges (Es[i₁.1]'i₁.2)).edgeSet) ≠
        ⟨e₂.1, hi₂_mem⟩ := fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))
    exact (cols i₁).ne_of_mem hsub_ne hx₁ hx₂ hcol_eq
  SimpleGraph.EdgeColoring.mk
    (fun e ↦ ⟨offset (idxOf e).1 + (cols (idxOf e) ⟨e.1, hidx_mem e⟩).1, hoffset_bound _ _⟩)
    (fun e₁ e₂ x hne hx₁ hx₂ heq ↦ by
      simp only [Fin.mk.injEq] at heq
      exact hproper_aux e₁ e₂ x (idxOf e₁) (idxOf e₂) (hidx_mem e₁) (hidx_mem e₂)
        hne hx₁ hx₂ heq)

private theorem part_maxAverageDegree_le {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {Es : List (Finset (Sym2 V))} (hP : IsDeltaCPartition G c Es) (i : Fin Es.length) :
    (graphOfEdges (Es[i.1]'i.2)).maxAverageDegree ≤ G.maxAverageDegree :=
  SimpleGraph.maxAverageDegree_mono
    (graphOfEdges_le_of_subset (hP.subset_edges _ (List.getElem_mem i.2)))

private theorem part_two_mul_mad_le {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {Es : List (Finset (Sym2 V))} (hP : IsDeltaCPartition G c Es)
    (hc_ge : 2 * G.maxAverageDegree ≤ (c : ℝ)) (i : Fin Es.length) :
    2 * G.maxAverageDegree ≤ ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) := by
  have hc_le : c ≤ (graphOfEdges (Es[i.1]'i.2)).maxDegree := by
    by_cases hlast : i.1 + 1 < Es.length
    · rw [hP.init_maxDegree i.1 hlast]
    · have hieq : Es[i.1]'i.2 = Es.getLast hP.nonempty := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [maxDegree_graphOfEdges_congr hieq]; exact hP.last_maxDegree.1
  exact hc_ge.trans (Nat.cast_le.mpr hc_le)

/-- Helper: run `recursiveColorDetM` on each part `E ∈ Es` of a `(Δ, c)`-partition and sum the
running times (`main.tex:789-792`). -/
private noncomputable def colorPartsDetM (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (Es : List (Finset (Sym2 V))) (hP : IsDeltaCPartition G c Es)
    (hc_ge : 2 * G.maxAverageDegree ≤ (c : ℝ)) :
    TimeM ℕ (G.EdgeColoring (Fin G.maxDegree)) := do
  -- Sum the times of running `recursiveColorDetM` on each part `Es[i]`!
  let totalPartTime : ℕ := ∑ i : Fin Es.length,
    let Hi := graphOfEdges (Es[i.1]'i.2)
    (recursiveColorDetM Hi.maxDegree G.maxAverageDegree Hi.edgeFinset.card Hi le_rfl
      (part_maxAverageDegree_le hP i) (part_two_mul_mad_le hP hc_ge i)).time
  TimeM.tick totalPartTime
  TimeM.tick (G.edgeFinset.card + 1)
  have hcols : ∀ i : Fin Es.length,
      (graphOfEdges (Es[i.1]'i.2)).EdgeColoring (Fin (graphOfEdges (Es[i.1]'i.2)).maxDegree) := by
    intro i
    let Hi := graphOfEdges (Es[i.1]'i.2)
    let πi := (recursiveColorDetM Hi.maxDegree G.maxAverageDegree Hi.edgeFinset.card
      Hi le_rfl (part_maxAverageDegree_le hP i) (part_two_mul_mad_le hP hc_ge i)).ret
    refine πi.toEdgeColoring fun e he ↦ ?_
    by_contra hns
    have hnone : πi.color e = none := Option.not_isSome_iff_eq_none.mp hns
    have hmem : e ∈ πi.uncoloredEdges := πi.mem_uncoloredEdges.mpr ⟨he, hnone⟩
    have hcard_ge : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := by
      have hneG : G.edgeFinset.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := hP.subset_edges _ (List.getElem_mem i.2)
        have hHi0 : Hi.edgeFinset = ∅ := by
          rw [edgeFinset_graphOfEdges this]
          exact Finset.subset_empty.mp (hemp ▸ this)
        exact Finset.notMem_empty e (hHi0 ▸ mem_edgeFinset.mpr he)
      have hGΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ) := by
        have hc_le : c ≤ (graphOfEdges (Es.getLast hP.nonempty)).maxDegree := hP.last_maxDegree.1
        have hle_sum : (graphOfEdges (Es.getLast hP.nonempty)).maxDegree ≤ G.maxDegree := by
          rw [hP.sum_maxDegree]
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getLast_mem hP.nonempty, rfl⟩)
        exact hc_ge.trans (Nat.cast_le.mpr (hc_le.trans hle_sum))
      exact (card_ge_three_and_one_le_log hneG hGΔ).2.2
    have hspec := recursiveColorDetM_spec Hi.maxDegree G.maxAverageDegree Hi.edgeFinset.card
      Hi le_rfl (part_maxAverageDegree_le hP i) (part_two_mul_mad_le hP hc_ge i) le_rfl hcard_ge
    rw [hspec.1] at hmem
    exact Finset.notMem_empty e hmem
  pure (combinePartitionColorings Es hP.subset_edges hP.cover hP.sum_maxDegree hcols)

/-- **Theorem 1 (part 2, deterministic)** (`thm:main`, `main.tex:193-200, 780-793`):
for every finite simple graph `G` with `2 * G.maxAverageDegree ≤ G.maxDegree`, computes a
`G.EdgeColoring (Fin G.maxDegree)` deterministically via `(Δ, ⌈2 mad(G)⌉)`-partitioning and
`recursiveColorDetM`. -/
noncomputable def mainColorDetM (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    TimeM ℕ (G.EdgeColoring (Fin G.maxDegree)) :=
  if hne : G.edgeFinset.Nonempty then do
    let c : ℕ := Nat.ceil (2 * G.maxAverageDegree)
    have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree :=
      one_le_maxAverageDegree_of_edgeFinset_nonempty hne
    have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
    have hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
    have hdeg_le : G.degeneracy ≤ c := by
      have h1 : G.degeneracy ≤ Nat.ceil G.maxAverageDegree :=
        SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil G.maxAverageDegree)
      have h2 : Nat.ceil G.maxAverageDegree ≤ c :=
        Nat.ceil_mono (by linarith)
      exact h1.trans h2
    let partM := deltaCPartitionM G hc1 hcΔ
    TimeM.tick partM.time
    have hP := (deltaCPartitionM_spec G hdeg_le hc1 hcΔ).1
    colorPartsDetM G partM.ret hP (Nat.le_ceil _)
  else
    pure (SimpleGraph.EdgeColoring.mk
      (fun e ↦ False.elim (Finset.notMem_empty e.1 ((Finset.not_nonempty_iff_eq_empty.mp hne) ▸
        mem_edgeFinset.mpr e.2)))
      (fun e _ _ _ _ _ ↦ False.elim (Finset.notMem_empty e.1
        ((Finset.not_nonempty_iff_eq_empty.mp hne) ▸ mem_edgeFinset.mpr e.2))))

/-- **Theorem 1 (part 2, deterministic running time)** (`thm:main`, `main.tex:193-200, 780-793`):
for every graph `G` with `n = |V|` vertices, `m = |E|` edges, no isolated vertices (`n ≤ 2 * m`
and `m ≥ 1`), and `Δ(G) ≥ 2 * mad(G)`, `mainColorDetM` produces a `G.EdgeColoring (Fin Δ(G))`
in deterministic time `O(m * mad(G)^7 * log n)` (explicitly `≤ 66000000 * m * mad(G)^7 * log n`).
For graphs that may contain isolated vertices, the same bound holds with `+ 5 * n` for reading
the vertex set (`mainColorDetM_time_le_general`). -/
theorem mainColorDetM_time_le_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    ((mainColorDetM G hΔ).time : ℝ) ≤
      5 * (Fintype.card V : ℝ) +
      66000000 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
        Real.log (Fintype.card V : ℝ) := by
  unfold mainColorDetM
  rw [dite_eq_left hne]
  simp only [TimeM.time_bind, TimeM.time_tick]
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree :=
    one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
    (card_ge_three_and_one_le_log hne hΔ).2.2
  have hm1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  set c := Nat.ceil (2 * G.maxAverageDegree)
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
  have hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
  have hdeg_le : G.degeneracy ≤ c :=
    (SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (by linarith))
  have hpart := deltaCPartitionM_spec G hdeg_le hc1 hcΔ
  set Es := (deltaCPartitionM G hc1 hcΔ).ret
  have hP := hpart.1
  -- For every part `i`, `Δ(H_i) < 2 * c < 4 * mad(G) + 2 ≤ 6 * mad(G)`!
  have hc_lt : (c : ℝ) < 2 * G.maxAverageDegree + 1 := Nat.ceil_lt_add_one (by linarith)
  have hpart_Δ_le : ∀ i : Fin Es.length,
      ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) ≤ 6 * G.maxAverageDegree := by
    intro i
    have hlt2c : (graphOfEdges (Es[i.1]'i.2)).maxDegree < 2 * c := by
      by_cases hlast : i.1 + 1 < Es.length
      · rw [hP.init_maxDegree i.1 hlast]; omega
      · have hieq : Es[i.1]'i.2 = Es.getLast hP.nonempty := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [maxDegree_graphOfEdges_congr hieq]; exact hP.last_maxDegree.2
    have hlt_r : ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) < 2 * (c : ℝ) := by
      exact_mod_cast hlt2c
    linarith
  -- Sum of edge counts across parts equals `|E(G)|`!
  have hsum_edges : ∑ i : Fin Es.length, (graphOfEdges (Es[i.1]'i.2)).edgeFinset.card =
      G.edgeFinset.card := by
    have heq : ∀ i : Fin Es.length,
        (graphOfEdges (Es[i.1]'i.2)).edgeFinset = Es[i.1]'i.2 := fun i ↦
      edgeFinset_graphOfEdges (hP.subset_edges _ (List.getElem_mem i.2))
    simp_rw [heq]
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin Es.length)) : Set (Fin Es.length))
        (fun i : Fin Es.length ↦ Es[i.1]'i.2) := by
      intro i _ j _ hne_ij
      rcases lt_or_gt_of_ne (fun h ↦ hne_ij (Fin.ext h)) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hP.pairwise_disjoint i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hP.pairwise_disjoint j.1 i.1 j.2 i.2 hgt).symm
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact hP.subset_edges _ (List.getElem_mem i.2) hi
    · intro he
      obtain ⟨E, hE, heE⟩ := hP.cover e he
      rw [List.mem_iff_getElem] at hE
      obtain ⟨i, hi, rfl⟩ := hE
      exact ⟨⟨i, hi⟩, heE⟩
  -- Bound the sum of `recursiveColorDetM` times across parts!
  have hcolor_time : ((colorPartsDetM G Es hP (Nat.le_ceil _)).time : ℝ) ≤
      65500000 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
        Real.log (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) + 1 := by
    simp only [colorPartsDetM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    push_cast
    have hsum_le : (∑ i : Fin Es.length,
        ((recursiveColorDetM (graphOfEdges (Es[i.1]'i.2)).maxDegree G.maxAverageDegree
          (graphOfEdges (Es[i.1]'i.2)).edgeFinset.card (graphOfEdges (Es[i.1]'i.2))
          le_rfl (part_maxAverageDegree_le hP i)
          (part_two_mul_mad_le hP (Nat.le_ceil _) i)).time : ℝ)) ≤
        65500000 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
          Real.log (Fintype.card V : ℝ) := by
      calc ∑ i : Fin Es.length,
              ((recursiveColorDetM (graphOfEdges (Es[i.1]'i.2)).maxDegree G.maxAverageDegree
                (graphOfEdges (Es[i.1]'i.2)).edgeFinset.card (graphOfEdges (Es[i.1]'i.2))
                le_rfl (part_maxAverageDegree_le hP i)
                (part_two_mul_mad_le hP (Nat.le_ceil _) i)).time : ℝ)
          ≤ ∑ i : Fin Es.length,
              (1200 * ((graphOfEdges (Es[i.1]'i.2)).edgeFinset.card : ℝ) *
                ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) ^ 5 *
                (G.maxAverageDegree ^ 2 + ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ)) *
                Real.log (Fintype.card V : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (recursiveColorDetM_spec _ _ _ _ _ _ _ le_rfl hlog).2
        _ ≤ ∑ i : Fin Es.length,
              (65500000 * ((graphOfEdges (Es[i.1]'i.2)).edgeFinset.card : ℝ) *
                G.maxAverageDegree ^ 7 * Real.log (Fintype.card V : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hDi := hpart_Δ_le i
            have hDi5 : ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) ^ 5 ≤
                (6 * G.maxAverageDegree) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hDi 5
            have hsum_fac : G.maxAverageDegree ^ 2 + ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) ≤
                7 * G.maxAverageDegree ^ 2 := by nlinarith
            have hprod_le : ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ) ^ 5 *
                (G.maxAverageDegree ^ 2 + ((graphOfEdges (Es[i.1]'i.2)).maxDegree : ℝ)) ≤
                (6 * G.maxAverageDegree) ^ 5 * (7 * G.maxAverageDegree ^ 2) :=
              mul_le_mul hDi5 hsum_fac (by positivity) (by positivity)
            have hconst : 1200 * ((6 * G.maxAverageDegree) ^ 5 * (7 * G.maxAverageDegree ^ 2)) ≤
                65500000 * G.maxAverageDegree ^ 7 := by
              have : 1200 * ((6 * G.maxAverageDegree) ^ 5 * (7 * G.maxAverageDegree ^ 2)) =
                  65318400 * G.maxAverageDegree ^ 7 := by ring
              rw [this]; nlinarith [pow_nonneg (show 0 ≤ G.maxAverageDegree by linarith) 7]
            have h0 : 0 ≤ ((graphOfEdges (Es[i.1]'i.2)).edgeFinset.card : ℝ) *
                Real.log (Fintype.card V : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤
                1200 by norm_num) |>.trans hconst) h0
            linarith
        _ = 65500000 * (∑ i : Fin Es.length,
              ((graphOfEdges (Es[i.1]'i.2)).edgeFinset.card : ℝ)) *
              G.maxAverageDegree ^ 7 * Real.log (Fintype.card V : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ = 65500000 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
              Real.log (Fintype.card V : ℝ) := by
            have hcast : (∑ i : Fin Es.length, ((graphOfEdges (Es[i.1]'i.2)).edgeFinset.card : ℝ)) =
                (G.edgeFinset.card : ℝ) := by exact_mod_cast hsum_edges
            rw [hcast]
    linarith
  have hpt : ((deltaCPartitionM G hc1 hcΔ).time : ℝ) ≤
      5 * (Fintype.card V : ℝ) + 5 * (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast hpart.2
  have hmad7 : (1 : ℝ) ≤ G.maxAverageDegree ^ 7 := one_le_pow₀ hmad1
  have htail : 6 * (G.edgeFinset.card : ℝ) + 2 ≤
      500000 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
        Real.log (Fintype.card V : ℝ) := by
    have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 7 * Real.log (Fintype.card V : ℝ) := by nlinarith
    nlinarith
  push_cast
  linarith

/-- **Theorem 1 (part 2, exact `O(m * mad(G)^7 * log n)` bound)** (`thm:main`, `main.tex:198`):
when `G` has no isolated vertices (and at least one edge), `mainColorDetM` produces a
`G.EdgeColoring (Fin Δ(G))` in deterministic time at most
`66000010 * m * mad(G)^7 * log n`. -/
theorem mainColorDetM_time_le (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hno_iso : ∀ v : V, 0 < G.degree v) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    ((mainColorDetM G hΔ).time : ℝ) ≤
      66000010 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 7 *
        Real.log (Fintype.card V : ℝ) := by
  have hne : G.edgeFinset.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg := hno_iso v
    rw [← G.card_neighborFinset_eq_degree v, Finset.card_pos] at hdeg
    obtain ⟨u, hu⟩ := hdeg
    exact ⟨s(v, u), mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu)⟩
  have hact : activeVerts G = Finset.univ := by
    ext v; simp [activeVerts, hno_iso v]
  have hn_le : (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have := card_activeVerts_le_two_mul_edges G
    rw [hact, Finset.card_univ] at this
    exact_mod_cast this
  have hgen := mainColorDetM_time_le_general G hne hΔ
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hmad7 : (1 : ℝ) ≤ G.maxAverageDegree ^ 7 := one_le_pow₀ hmad1
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
    (card_ge_three_and_one_le_log hne hΔ).2.2
  have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 7 * Real.log (Fintype.card V : ℝ) := by nlinarith
  nlinarith

/-- **Combinatorial Corollary of Theorem 1** (`thm:main`, `main.tex:195`):
every finite simple graph `G` with `Δ(G) ≥ 2 * mad(G)` is `Δ(G)`-edge-colorable. -/
theorem edgeColorable_maxDegree_of_two_mul_mad_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    G.EdgeColorable G.maxDegree := by
  classical
  exact ⟨(mainColorDetM G hΔ).ret⟩

/-- **Chromatic Index Corollary of Theorem 1** (`thm:main`, `main.tex:131, 195`):
every finite simple graph `G` with `Δ(G) ≥ 2 * mad(G)` is Class 1 (`χ'(G) = Δ(G)`). -/
theorem chromaticIndex_eq_maxDegree_of_two_mul_mad_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    G.chromaticIndex = G.maxDegree := by
  classical
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.chromaticIndex_le_iff_edgeColorable]
    exact edgeColorable_maxDegree_of_two_mul_mad_le G hΔ
  · -- Lower bound `Δ(G) ≤ χ'(G)`: edges incident to a max-degree vertex get distinct colors.
    by_cases hV : Nonempty W
    · cases hχ : G.chromaticIndex with
      | top => exact le_top
      | coe n =>
        rw [Nat.cast_le]
        have hcol : G.EdgeColorable n :=
          (SimpleGraph.chromaticIndex_le_iff_edgeColorable G).mp hχ.le
        obtain ⟨c⟩ := hcol
        obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
        rw [hv]
        have hinj : Function.Injective fun u : G.neighborFinset v ↦
            c ⟨s(v, u.1), (G.mem_neighborFinset v u.1).mp u.2⟩ := by
          intro u₁ u₂ heq
          by_contra hne
          have hsub_ne : (⟨s(v, u₁.1), (G.mem_neighborFinset v u₁.1).mp u₁.2⟩ : G.edgeSet) ≠
              ⟨s(v, u₂.1), (G.mem_neighborFinset v u₂.1).mp u₂.2⟩ := by
            intro h
            have hs : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val h
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hne (Subtype.ext h2)
            · have hadj := (G.mem_neighborFinset v u₁.1).mp u₁.2
              rw [h2] at hadj
              exact G.loopless.irrefl v hadj
          exact SimpleGraph.EdgeColoring.ne_of_mem c hsub_ne
            (Sym2.mem_mk_left v u₁.1) (Sym2.mem_mk_left v u₂.1) heq
        have hle := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_coe, G.card_neighborFinset_eq_degree v, Fintype.card_fin] at hle
        exact hle
    · rw [not_nonempty_iff] at hV
      have h0 : G.maxDegree = 0 := by
        rw [SimpleGraph.maxDegree_eq_zero_iff]
        ext a b; exact hV.elim a
      rw [h0]; simp

end DeterministicMain

end Papers.arxiv_2401_13839
