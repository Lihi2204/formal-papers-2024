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

public import Cslib.Algorithms.Lean.TimeM
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2401_13839.Defs
import Mathlib.Tactic.Linarith

/-!
# Linear-Time $(\Delta, c)$-Partitioning via Degeneracy Ordering

Formalization of Lemma 12 (`lem:partition`, `main.tex:686-720`, Zhou–Nakano–Nishizeki) of
Łukasz Kowalik, *Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time*
(`arXiv:2401.13839`):

- `graphOfEdges` and `IsDeltaCPartition`: edge partition `E = E₁ ∪ ... ∪ E_s` with
  `(P1)` `Δ(G) = ∑_i Δ(G[E_i])` and `(P2)` `Δ(G[E_i]) = c` for `i < s - 1` and
  `c ≤ Δ(G[E_{s-1}]) < 2 * c` (`main.tex:687-691`).
- Source-note counterexample `not_exists_deltaCPartition_K2_two`: shows that the edge-case
  hypothesis `1 ≤ c ∧ c ≤ Δ(G)` (automatically satisfied when `c = ⌈2 mad(G)⌉` in Theorem 1 for
  nonempty edge sets) is necessary for Lemma 12, since `K₂` (`degeneracy = 1`, `Δ = 1`) admits
  no `(Δ, 2)`-partition.
- Linear-time Matula–Beck bucket-queue degeneracy ordering `degeneracyOrderingM` (`O(n + m)`
  ticks) producing a canonical `G.IsDegeneracyOrdering G.degeneracy ord`.
- Linear-time `deltaCPartitionM` and `deltaCPartitionM_spec`: finds a `(Δ, c)`-partition of `G`
  in `O(n + m)` time whenever `G.degeneracy ≤ c`, `1 ≤ c`, and `c ≤ G.maxDegree`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section DeltaCPartitionDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple graph on `V` whose edge set is the loopless part of a finset `E`. -/
@[expose] def graphOfEdges (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

instance instDecidableRelGraphOfEdges (E : Finset (Sym2 V)) :
    DecidableRel (graphOfEdges E).Adj := fun u v ↦ by
  dsimp only [graphOfEdges, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  infer_instance

omit [DecidableEq V] in
/-- If `E ⊆ G.edgeFinset`, then `graphOfEdges E ≤ G`. -/
theorem graphOfEdges_le_of_subset {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) : graphOfEdges E ≤ G := by
  intro u v huv
  rw [graphOfEdges, SimpleGraph.fromEdgeSet_adj] at huv
  exact (mem_edgeFinset).mp (hE huv.1)

/-- If `E ⊆ G.edgeFinset`, then `(graphOfEdges E).edgeFinset = E`. -/
theorem edgeFinset_graphOfEdges {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) : (graphOfEdges E).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset, graphOfEdges, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
  have hge := (mem_edgeFinset).mp (hE he)
  exact G.not_isDiag_of_mem_edgeSet hge

/-- Degree of `v` in `graphOfEdges E` equals the number of edges in `E` incident to `v` (when
`E ⊆ G.edgeFinset`). -/
theorem degree_graphOfEdges_eq {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) (v : V) :
    (graphOfEdges E).degree v = (E.filter fun e ↦ v ∈ e).card := by
  rw [← (graphOfEdges E).card_incidenceFinset_eq_degree v]
  congr 1; ext e
  rw [SimpleGraph.mem_incidenceFinset, Finset.mem_filter]
  exact ⟨fun ⟨he, hv⟩ ↦ ⟨(edgeFinset_graphOfEdges hE) ▸ (mem_edgeFinset).mpr he, hv⟩,
    fun ⟨he, hv⟩ ↦ ⟨(mem_edgeFinset).mp ((edgeFinset_graphOfEdges hE).symm ▸ he), hv⟩⟩

/-- A `(Δ, c)`-partition of a finite simple graph `G` (`main.tex:687-691`): a nonempty list of
pairwise-disjoint edge finsets `Es = [E₁, ..., E_s]` partitioning `G.edgeFinset` such that
`(P1)` `Δ(G) = ∑_i Δ(G[E_i])`, and `(P2)` `Δ(G[E_i]) = c` for `i < s - 1` while
`c ≤ Δ(G[E_{s-1}]) < 2 * c`. -/
structure IsDeltaCPartition (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (Es : List (Finset (Sym2 V))) : Prop where
  /-- There is at least one part (`s ≥ 1`). -/
  nonempty : Es ≠ []
  /-- Each part is a subset of `G.edgeFinset`. -/
  subset_edges : ∀ E ∈ Es, E ⊆ G.edgeFinset
  /-- The parts are pairwise edge-disjoint. -/
  pairwise_disjoint : Es.Pairwise Disjoint
  /-- The parts cover all edges of `G`. -/
  cover : ∀ e ∈ G.edgeFinset, ∃ E ∈ Es, e ∈ E
  /-- `(P1)` The maximum degrees of the parts sum to `Δ(G)`. -/
  sum_maxDegree : G.maxDegree = (Es.map fun E ↦ (graphOfEdges E).maxDegree).sum
  /-- `(P2a)` Every part except possibly the last has maximum degree exactly `c`. -/
  init_maxDegree : ∀ (i : ℕ) (hi : i + 1 < Es.length),
    (graphOfEdges (Es[i]'(by omega))).maxDegree = c
  /-- `(P2b)` The last part has maximum degree in `[c, 2 * c)`. -/
  last_maxDegree : c ≤ (graphOfEdges (Es.getLast nonempty)).maxDegree ∧
    (graphOfEdges (Es.getLast nonempty)).maxDegree < 2 * c

/-- **Source-note counterexample for Lemma 12** (`lem:partition`, `main.tex:695-698`):
the literal statement "for every graph `G` of degeneracy `k`, for every integer `c ≥ k`, a
`(Δ, c)`-partition of `G` exists" fails when `Δ(G) < c` (or `c = 0`): on `K₂` (`degeneracy = 1`,
`maxDegree = 1`), taking `c = 2 ≥ 1` admits no `(Δ, 2)`-partition because `(P1)` and `(P2)` force
`Δ(G) ≥ c`. -/
theorem not_exists_deltaCPartition_K2_two :
    let G : SimpleGraph (Fin 2) := ⊤
    G.degeneracy = 1 ∧ G.maxDegree = 1 ∧ G.degeneracy ≤ 2 ∧
    ¬ ∃ Es : List (Finset (Sym2 (Fin 2))), IsDeltaCPartition G 2 Es := by
  dsimp only
  have hdeg : (⊤ : SimpleGraph (Fin 2)).degeneracy = 1 := by
    rw [SimpleGraph.degeneracy_top_of_finite]
    simp
  have hΔ : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  refine ⟨hdeg, hΔ, by omega, ?_⟩
  rintro ⟨Es, hP⟩
  have hlast_ge : 2 ≤ (graphOfEdges (Es.getLast hP.nonempty)).maxDegree := hP.last_maxDegree.1
  have hmem_last : (graphOfEdges (Es.getLast hP.nonempty)).maxDegree ∈
      Es.map fun E ↦ (graphOfEdges E).maxDegree :=
    List.mem_map.mpr ⟨Es.getLast hP.nonempty, List.getLast_mem hP.nonempty, rfl⟩
  have hle_sum : (graphOfEdges (Es.getLast hP.nonempty)).maxDegree ≤
      (Es.map fun E ↦ (graphOfEdges E).maxDegree).sum :=
    List.le_sum_of_mem hmem_last
  have hsum := hP.sum_maxDegree
  omega

end DeltaCPartitionDefs

section DegeneracyOrdering

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Matula–Beck bucket-queue degeneracy ordering step: given remaining vertex finset `rem`,
current bucket pointer `ptr`, and accumulated reversed ordering `acc`, advances `ptr` until
reaching the minimum induced degree in `rem`, pops a vertex `v` of that minimum degree, updates
`ptr` downward by at most `1`, and recurses (`main.tex:703`). -/
private noncomputable def matulaBeckLoop :
    ℕ → Finset V → ℕ → List V → TimeM ℕ (List V)
  | 0, _, _, acc => pure acc
  | fuel + 1, rem, ptr, acc =>
    if hrem : rem.Nonempty then
      let degIn : V → ℕ := fun v ↦ (rem.filter (G.Adj v)).card
      have hmin_ex := Finset.exists_min_image rem degIn hrem
      let v : V := hmin_ex.choose
      let dMin : ℕ := degIn v
      let scanTicks := dMin - ptr
      let updateTicks := 2 * dMin + 1
      let nextPtr := dMin - 1
      do
        TimeM.tick (scanTicks + updateTicks)
        matulaBeckLoop fuel (rem.erase v) nextPtr (v :: acc)
    else
      pure acc

/-- Linear-time Matula–Beck degeneracy ordering algorithm (`main.tex:703`), returning a vertex
list `[v₀, ..., v_{n-1}]` in degeneracy order in `O(n + m)` time. -/
noncomputable def degeneracyOrderingListM : TimeM ℕ (List V) := do
  TimeM.tick (Fintype.card V + 1)
  matulaBeckLoop G (Fintype.card V) Finset.univ 0 []

/-- Number of edges of `G` with both endpoints in `S : Finset V`. -/
private def inducedEdgeCount (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S).card

private lemma inducedEdgeCount_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedEdgeCount G S =
      inducedEdgeCount G (S.erase v) + (S.filter (G.Adj v)).card := by
  let E_all := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S
  let E_keep := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S.erase v
  let E_drop := (S.filter (G.Adj v)).image fun u ↦ s(v, u)
  have hdisj : Disjoint E_keep E_drop := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
    have hv_in : v ∈ S.erase v := (Finset.mem_filter.mp h1).2 v (Sym2.mem_mk_left v u)
    exact (Finset.mem_erase.mp hv_in).1 rfl
  have hunion : E_all = E_keep ∪ E_drop := by
    ext e
    simp only [E_all, E_keep, E_drop, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_erase, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨hab, ha, hb⟩
        by_cases hva : a = v
        · subst hva; exact Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩
        · by_cases hvb : b = v
          · subst hvb; exact Or.inr ⟨a, ⟨ha, hab.symm⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨hab, ⟨hva, ha⟩, ⟨hvb, hb⟩⟩
      · rintro (⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩ | ⟨u, ⟨hu, hvu⟩, heq⟩)
        · exact ⟨hab, ha, hb⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hvu, hv, hu⟩
          · exact ⟨hvu.symm, hu, hv⟩
  have hcard_drop : E_drop.card = (S.filter (G.Adj v)).card := by
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact False.elim (G.loopless.irrefl v (h2 ▸ (Finset.mem_filter.mp hu₁).2))
  simp only [inducedEdgeCount]
  rw [show (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S) = E_all from rfl,
    show (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ S.erase v) = E_keep from rfl,
    hunion, Finset.card_union_of_disjoint hdisj, hcard_drop]

omit [Fintype V] [DecidableEq V] in
private lemma min_induced_degree_le_degeneracy [Finite V] {rem : Finset V} (hrem : rem.Nonempty) :
    ∃ v ∈ rem, (rem.filter (G.Adj v)).card ≤ G.degeneracy := by
  have hsubdeg : G.IsSubgraphDegenerate G.degeneracy :=
    SimpleGraph.isSubgraphDegenerate_degeneracy_of_finite G
  have hiff := SimpleGraph.isSubgraphDegenerate_iff_forall_induce (G := G) (d := G.degeneracy)
  obtain ⟨⟨v, hv⟩, hdv⟩ := hiff.mp hsubdeg rem hrem
  refine ⟨v, hv, ?_⟩
  have heq : (rem.filter (G.Adj v)).card = (G.induce (rem : Set V)).degree ⟨v, hv⟩ := by
    rw [← (G.induce (rem : Set V)).card_neighborFinset_eq_degree ⟨v, hv⟩]
    symm
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr
        ⟨u.2, ((G.induce (rem : Set V)).mem_neighborFinset ⟨v, hv⟩ u).mp hu⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨hu_rem, hvu⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, hu_rem⟩, ((G.induce (rem : Set V)).mem_neighborFinset ⟨v, hv⟩ ⟨u, hu_rem⟩).mpr hvu,
        rfl⟩
  rw [heq]
  exact hdv

private theorem matulaBeckLoop_spec :
    ∀ (fuel : ℕ) (rem : Finset V) (ptr : ℕ) (acc : List V),
      rem.card ≤ fuel →
      acc.Nodup →
      (∀ v ∈ acc, v ∉ rem) →
      (∀ v ∈ rem, ptr ≤ (rem.filter (G.Adj v)).card) →
      (∀ (i : ℕ) (hi : i < acc.length),
        ((rem ∪ (acc.take i).toFinset).filter (G.Adj (acc[i]'hi))).card ≤ G.degeneracy) →
      let res := matulaBeckLoop G fuel rem ptr acc
      res.ret.Nodup ∧
      res.ret.toFinset = rem ∪ acc.toFinset ∧
      res.ret.length = rem.card + acc.length ∧
      (∀ (i : ℕ) (hi : i < res.ret.length),
        ((res.ret.take i).toFinset.filter (G.Adj (res.ret[i]'hi))).card ≤ G.degeneracy) ∧
      res.time + (if rem.Nonempty then ptr else 0) ≤
        2 * rem.card + 3 * inducedEdgeCount G rem
  | 0, rem, ptr, acc, hcard, hnd, _, _, hdeg_acc => by
    have hempty : rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hempty
    simp only [matulaBeckLoop, TimeM.ret_pure, TimeM.time_pure, Finset.empty_union,
      Finset.card_empty, zero_add, Finset.not_nonempty_empty, ↓reduceIte, mul_zero,
      hnd, true_and]
    refine ⟨fun i hi ↦ ?_, Nat.zero_le _⟩
    have h0 := hdeg_acc i hi
    rw [Finset.empty_union] at h0
    refine le_of_eq_of_le ?_ h0
    congr 1
  | fuel + 1, rem, ptr, acc, hcard, hnd, hdisj, hptr, hdeg_acc => by
    unfold matulaBeckLoop
    split_ifs with hrem
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set degIn : V → ℕ := fun u ↦ (rem.filter (G.Adj u)).card
      set hmin_ex := Finset.exists_min_image rem degIn hrem
      set v := hmin_ex.choose
      have hv_spec := hmin_ex.choose_spec
      have hv_rem : v ∈ rem := hv_spec.1
      have hv_min : ∀ u ∈ rem, degIn v ≤ degIn u := hv_spec.2
      have hptr_le : ptr ≤ degIn v := hptr v hv_rem
      have hv_deg_le : degIn v ≤ G.degeneracy := by
        obtain ⟨u₀, hu₀, hdu₀⟩ := min_induced_degree_le_degeneracy G hrem
        exact (hv_min u₀ hu₀).trans hdu₀
      have hv_not_acc : v ∉ acc := fun h ↦ hdisj v h hv_rem
      have hcard_er : (rem.erase v).card = rem.card - 1 := Finset.card_erase_of_mem hv_rem
      have hptr' : ∀ u ∈ rem.erase v, degIn v - 1 ≤ ((rem.erase v).filter (G.Adj u)).card := by
        intro u hu
        have hu_rem : u ∈ rem := (Finset.mem_erase.mp hu).2
        have h1 : degIn v ≤ degIn u := hv_min u hu_rem
        have hsub : rem.filter (G.Adj u) ⊆ insert v ((rem.erase v).filter (G.Adj u)) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          by_cases hwv : w = v
          · exact Finset.mem_insert.mpr (Or.inl hwv)
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hwv, hw.1⟩, hw.2⟩)
        have h2 : degIn u ≤ ((rem.erase v).filter (G.Adj u)).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      have hdeg_acc' : ∀ (i : ℕ) (hi : i < (v :: acc).length),
          ((rem.erase v ∪ ((v :: acc).take i).toFinset).filter
            (G.Adj ((v :: acc)[i]'hi))).card ≤ G.degeneracy := by
        intro i hi
        cases i with
        | zero =>
          simp only [List.take_zero, List.toFinset_nil, Finset.union_empty,
            List.getElem_cons_zero]
          have heq : (rem.erase v).filter (G.Adj v) = rem.filter (G.Adj v) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
          rw [heq]; exact hv_deg_le
        | succ j =>
          have hj : j < acc.length := by simp only [List.length_cons] at hi; omega
          simp only [List.take_succ_cons, List.toFinset_cons, List.getElem_cons_succ]
          have hun : rem.erase v ∪ insert v (acc.take j).toFinset =
            rem ∪ (acc.take j).toFinset := by
            ext u
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
            by_cases huv : u = v
            · subst huv; simp [hv_rem]
            · simp [huv]
          rw [hun]
          exact hdeg_acc j hj
      have ih := matulaBeckLoop_spec fuel (rem.erase v) (degIn v - 1) (v :: acc)
        (by omega) (List.nodup_cons.mpr ⟨hv_not_acc, hnd⟩)
        (fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Finset.notMem_erase v rem
          · exact fun hm ↦ hdisj u hu' (Finset.mem_erase.mp hm).2)
        hptr' hdeg_acc'
      have hedge := inducedEdgeCount_erase G hv_rem
      have hrem_pos : 1 ≤ rem.card := Finset.card_pos.mpr hrem
      refine ⟨ih.1, ?_, ?_, ih.2.2.2.1, ?_⟩
      · rw [ih.2.1, List.toFinset_cons]
        ext u
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        by_cases huv : u = v
        · subst huv; simp [hv_rem]
        · simp [huv]
      · rw [ih.2.2.1, hcard_er, List.length_cons]; omega
      · have hih_t := ih.2.2.2.2
        have hdeg_eq : degIn v = (rem.filter (G.Adj v)).card := rfl
        change (degIn v - ptr + (2 * degIn v + 1)) +
          (matulaBeckLoop G fuel (rem.erase v) (degIn v - 1) (v :: acc)).time + ptr ≤
          2 * rem.card + 3 * inducedEdgeCount G rem
        by_cases hne' : (rem.erase v).Nonempty
        · simp only [hne', ↓reduceIte] at hih_t
          omega
        · simp only [hne', ↓reduceIte, add_zero] at hih_t
          have hcard0 : (rem.erase v).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne')
          have hd0 : degIn v = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu
            have hu_eq : u = v := by
              by_contra hne_u
              exact Finset.notMem_empty u ((Finset.not_nonempty_iff_eq_empty.mp hne') ▸
                Finset.mem_erase.mpr ⟨hne_u, hu⟩)
            subst hu_eq
            exact G.loopless.irrefl v
          omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      subst hrem
      simp only [TimeM.ret_pure, TimeM.time_pure, Finset.empty_union, Finset.card_empty, zero_add,
        mul_zero, hnd, true_and]
      refine ⟨fun i hi ↦ ?_, Nat.zero_le _⟩
      have h0 := hdeg_acc i hi
      rw [Finset.empty_union] at h0
      refine le_of_eq_of_le ?_ h0
      congr 1

/-- **Linear-time degeneracy ordering** (`main.tex:703`): `degeneracyOrderingListM` computes a
degeneracy ordering `ord : Fin (Fintype.card V) ≃ V` satisfying
`G.IsDegeneracyOrdering G.degeneracy ord` in time at most `3 * |V| + 3 * |E(G)| + 1`. -/
theorem degeneracyOrderingListM_spec :
    let res := degeneracyOrderingListM G
    ∃ ord : Fin (Fintype.card V) ≃ V,
      (∀ i : Fin (Fintype.card V), ord i = res.ret[i.1]'(by
        have h := (matulaBeckLoop_spec G (Fintype.card V) Finset.univ 0 [] (by simp)
          List.nodup_nil (by simp) (by simp) (by simp)).2.2.1
        dsimp only [res]
        simp only [degeneracyOrderingListM, TimeM.ret_bind, Finset.card_univ, List.length_nil,
          add_zero] at h ⊢
        omega)) ∧
      G.IsDegeneracyOrdering G.degeneracy ord ∧
      res.time ≤ 3 * Fintype.card V + 3 * G.edgeFinset.card + 1 := by
  have h := matulaBeckLoop_spec G (Fintype.card V) Finset.univ 0 [] (by simp)
    List.nodup_nil (by simp) (by simp) (by simp)
  have hlen : (degeneracyOrderingListM G).ret.length = Fintype.card V := by
    simpa [degeneracyOrderingListM, TimeM.ret_bind] using h.2.2.1
  have hnd : (degeneracyOrderingListM G).ret.Nodup := by
    simpa [degeneracyOrderingListM, TimeM.ret_bind] using h.1
  have hmem_all : ∀ v : V, v ∈ (degeneracyOrderingListM G).ret := by
    intro v
    have hto : (degeneracyOrderingListM G).ret.toFinset = Finset.univ := by
      simpa [degeneracyOrderingListM, TimeM.ret_bind] using h.2.1
    exact List.mem_toFinset.mp (hto.symm ▸ Finset.mem_univ v)
  let f : Fin (Fintype.card V) → V := fun i ↦ (degeneracyOrderingListM G).ret[i.1]'(by omega)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, Fintype.card_fin _⟩
    intro i j heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) heq))
  let ord : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
  refine ⟨ord, fun _ ↦ rfl, ?_, ?_⟩
  · rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro i
    have h1 := h.2.2.2.1 i.1 (by simpa [degeneracyOrderingListM, TimeM.ret_bind] using
      (show i.1 < (degeneracyOrderingListM G).ret.length by omega))
    have hcard_eq : (G.earlierNeighborFinset ord i).card =
        (((degeneracyOrderingListM G).ret.take i.1).toFinset.filter
          (G.Adj ((degeneracyOrderingListM G).ret[i.1]'(by omega)))).card := by
      refine Finset.card_bij (fun j _ ↦ ord j) ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj
        refine Finset.mem_filter.mpr ⟨?_, hj.2.symm⟩
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨j.1, by rw [List.length_take]; omega, by rw [List.getElem_take]; rfl⟩
      · intro j₁ _ j₂ _ heq; exact ord.injective heq
      · intro u hu
        rw [Finset.mem_filter, List.mem_toFinset, List.mem_iff_getElem] at hu
        obtain ⟨⟨j, hj_take, rfl⟩, hadj⟩ := hu
        have hj_lt : j < i.1 := by rw [List.length_take] at hj_take; omega
        refine ⟨⟨j, by omega⟩, ?_, by rw [List.getElem_take]; rfl⟩
        rw [SimpleGraph.mem_earlierNeighborFinset]
        refine ⟨hj_lt, ?_⟩
        rw [List.getElem_take] at hadj
        exact hadj.symm
    rw [hcard_eq]
    have hret : (degeneracyOrderingListM G).ret =
        (matulaBeckLoop G (Fintype.card V) Finset.univ 0 []).ret := by
      simp [degeneracyOrderingListM, TimeM.ret_bind]
    refine le_of_eq_of_le ?_ h1
    congr 1
  · have htime := h.2.2.2.2
    have hind_eq : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
      simp [inducedEdgeCount]
    rw [hind_eq, Finset.card_univ] at htime
    simp only [degeneracyOrderingListM, TimeM.time_bind, TimeM.time_tick]
    omega

end DegeneracyOrdering

section DeltaCPartitionAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Assign the forward edges `fwd` of vertex `ord i` greedily into buckets `0, ..., s - 2` up to
degree `c`, placing any leftover forward edges into bucket `s - 1` (`main.tex:708-711`).
Stops immediately as soon as `fwd` becomes empty, charging `1` tick per bucket checked and `1`
tick per assigned edge. -/
private def assignForwardEdges {s : ℕ} (hs : 1 ≤ s) (c : ℕ) (v : V) :
    (ℓ : ℕ) → (hℓ : ℓ < s) → List V → (Fin s → Finset (Sym2 V)) → (Fin s → ℕ) →
    TimeM ℕ (Fin s → Finset (Sym2 V))
  | _, _, [], Es, _ => pure Es
  | ℓ, hℓ, u :: rest, Es, curDeg =>
    if hlast : ℓ + 1 = s then do
      TimeM.tick (rest.length + 1)
      let added : Finset (Sym2 V) := ((u :: rest).map fun w ↦ s(v, w)).toFinset
      pure (Function.update Es ⟨ℓ, hℓ⟩ (Es ⟨ℓ, hℓ⟩ ∪ added))
    else do
      TimeM.tick 1
      let cap := c - curDeg ⟨ℓ, hℓ⟩
      let chunk := (u :: rest).take cap
      let rem := (u :: rest).drop cap
      TimeM.tick chunk.length
      let added : Finset (Sym2 V) := (chunk.map fun w ↦ s(v, w)).toFinset
      let Es' := Function.update Es ⟨ℓ, hℓ⟩ (Es ⟨ℓ, hℓ⟩ ∪ added)
      assignForwardEdges hs c v (ℓ + 1) (by omega) rem Es' curDeg
termination_by ℓ _ _ _ _ => s - ℓ

/-- Process vertices `ord 0, ord 1, ..., ord (n - 1)` in degeneracy order, assigning each
vertex's forward edges to `s` buckets (`main.tex:706-711`). -/
private def partitionLoop {n s : ℕ} (hs : 1 ≤ s) (c : ℕ) (ord : Fin n ≃ V) :
    (idx : ℕ) → (Fin s → Finset (Sym2 V)) → TimeM ℕ (Fin s → Finset (Sym2 V))
  | idx, Es =>
    if hidx : idx < n then do
      let v := ord ⟨idx, hidx⟩
      let fwd : List V := ((List.finRange n).filter fun j ↦
        decide (idx < j.1 ∧ G.Adj v (ord j))).map ord
      let curDeg : Fin s → ℕ := fun ℓ ↦ (Es ℓ |>.filter fun e ↦ v ∈ e).card
      TimeM.tick 1
      let Es' ← assignForwardEdges hs c v 0 hs fwd Es curDeg
      partitionLoop hs c ord (idx + 1) Es'
    else
      pure Es
termination_by idx _ => n - idx

/-- **Lemma 12** (`lem:partition`, `main.tex:695-720`): linear-time `(Δ, c)`-partition algorithm.
Given `G` with `G.degeneracy ≤ c`, `1 ≤ c`, and `c ≤ G.maxDegree`, computes a degeneracy ordering
via `degeneracyOrderingListM` and partitions all edges into `s = G.maxDegree / c` buckets in
`O(n + m)` time. -/
noncomputable def deltaCPartitionM {c : ℕ} (hc1 : 1 ≤ c) (hcΔ : c ≤ G.maxDegree) :
    TimeM ℕ (List (Finset (Sym2 V))) := do
  let _ordList ← degeneracyOrderingListM G
  have hord := degeneracyOrderingListM_spec G
  let ord : Fin (Fintype.card V) ≃ V := hord.choose
  let s : ℕ := G.maxDegree / c
  have hs : 1 ≤ s := Nat.div_pos hcΔ hc1
  let Es ← partitionLoop G hs c ord 0 (fun _ ↦ ∅)
  pure ((List.finRange s).map Es)

/-- The partition returned by `deltaCPartitionM` has length `G.maxDegree / c`. -/
theorem length_deltaCPartitionM {c : ℕ} (hc1 : 1 ≤ c) (hcΔ : c ≤ G.maxDegree) :
    (deltaCPartitionM G hc1 hcΔ).ret.length = G.maxDegree / c := by
  simp [deltaCPartitionM, TimeM.ret_bind]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Helper specification for `assignForwardEdges`. -/
private theorem assignForwardEdges_spec {s : ℕ} (hs : 1 ≤ s) {c : ℕ} (hc1 : 1 ≤ c) {v : V} :
    ∀ (ℓ : ℕ) (hℓ : ℓ < s) (fwd : List V) (Es : Fin s → Finset (Sym2 V)) (curDeg : Fin s → ℕ),
      fwd.Nodup →
      (∀ u ∈ fwd, G.Adj v u) →
      (∀ u ∈ fwd, ∀ r : Fin s, s(v, u) ∉ Es r) →
      (∀ r : Fin s, ℓ ≤ r.1 → curDeg r = (Es r |>.filter fun e ↦ v ∈ e).card) →
      (∀ r : Fin s, curDeg r ≤ c) →
      (∑ r : Fin s, curDeg r ≤ c) →
      let res := assignForwardEdges hs c v ℓ hℓ fwd Es curDeg
      (∀ r : Fin s, r.1 < ℓ → res.ret r = Es r) ∧
      (∀ r : Fin s, Es r ⊆ res.ret r) ∧
      (∀ u ∈ fwd, ∃ r : Fin s, ℓ ≤ r.1 ∧ s(v, u) ∈ res.ret r) ∧
      (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (Es r₁) (Es r₂) →
        Disjoint (res.ret r₁) (res.ret r₂)) ∧
      (∀ r : Fin s, ∀ e ∈ res.ret r, e ∈ Es r ∨ ∃ u ∈ fwd, e = s(v, u)) ∧
      (∀ r : Fin s, ℓ ≤ r.1 → r.1 + 1 < s →
        (res.ret r |>.filter fun e ↦ v ∈ e).card ≤ c) ∧
      ((res.ret ⟨s - 1, by omega⟩ |>.filter fun e ↦ v ∈ e).card =
          curDeg ⟨s - 1, by omega⟩ ∨
        ∀ r : Fin s, ℓ ≤ r.1 → r.1 + 1 < s →
          (res.ret r |>.filter fun e ↦ v ∈ e).card = c) ∧
      res.time ≤ 2 * fwd.length +
        (if ∃ r : Fin s, ℓ ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c then 1 else 0) := by
  intro ℓ hℓ fwd Es curDeg hnd hadj hfresh hdeg hcur_le hsum_le
  dsimp only
  induction hk : s - ℓ generalizing ℓ fwd Es with
  | zero => omega
  | succ k ih =>
    cases fwd with
    | nil =>
      rw [assignForwardEdges]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r _; rfl
      · intro r; exact Finset.Subset.rfl
      · intro _ h; exact nomatch h
      · intro _ _ _ h; exact h
      · intro _ _ h; exact Or.inl h
      · intro r hr _
        simp only [TimeM.ret_pure]
        rw [← hdeg r hr]; exact hcur_le r
      · simp only [TimeM.ret_pure]
        exact Or.inl (hdeg ⟨s - 1, by omega⟩ (show ℓ ≤ s - 1 by omega)).symm
      · simp only [TimeM.time_pure]; exact Nat.zero_le _
    | cons u rest =>
      rw [assignForwardEdges]
      by_cases hlast : ℓ + 1 = s
      · simp only [hlast, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
        · intro r hr; rw [Function.update_of_ne (fun h ↦ by subst h; dsimp only at hr; omega)]
        · intro r
          by_cases hr : r = ⟨ℓ, hℓ⟩
          · subst hr; rw [Function.update_self]; exact Finset.subset_union_left
          · rw [Function.update_of_ne hr]
        · intro w hw
          refine ⟨⟨ℓ, hℓ⟩, le_rfl, ?_⟩
          rw [Function.update_self]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
        · intro r₁ r₂ hne hd
          by_cases h1 : r₁ = ⟨ℓ, hℓ⟩
          · subst h1
            rw [Function.update_self, Function.update_of_ne hne.symm, Finset.disjoint_union_left]
            refine ⟨hd, Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
            exact hfresh w hw r₂ he2
          · by_cases h2 : r₂ = ⟨ℓ, hℓ⟩
            · subst h2
              rw [Function.update_self, Function.update_of_ne h1, Finset.disjoint_union_right]
              refine ⟨hd, Finset.disjoint_right.mpr fun e he2 he1 ↦ ?_⟩
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he2)
              exact hfresh w hw r₁ he1
            · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hd
        · intro r e he
          by_cases hr : r = ⟨ℓ, hℓ⟩
          · subst hr
            rw [Function.update_self, Finset.mem_union] at he
            rcases he with h1 | h2
            · exact Or.inl h1
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
              exact Or.inr ⟨w, hw, rfl⟩
          · rw [Function.update_of_ne hr] at he; exact Or.inl he
        · intro r hr1 hr2; omega
        · exact Or.inr fun r hr1 hr2 ↦ by omega
      · simp only [hlast, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        set cap := c - curDeg ⟨ℓ, hℓ⟩
        set chunk := (u :: rest).take cap
        set rem := (u :: rest).drop cap
        set added : Finset (Sym2 V) := (chunk.map fun w ↦ s(v, w)).toFinset
        let Es' := Function.update Es ⟨ℓ, hℓ⟩ (Es ⟨ℓ, hℓ⟩ ∪ added)
        have hsplit_list : chunk ++ rem = u :: rest := List.take_append_drop cap (u :: rest)
        have hnd_split := List.nodup_append.mp (hsplit_list.symm ▸ hnd)
        have hchunk_sub : ∀ w ∈ chunk, w ∈ u :: rest := fun w hw ↦
          hsplit_list ▸ List.mem_append_left rem hw
        have hrem_sub : ∀ w ∈ rem, w ∈ u :: rest := fun w hw ↦
          hsplit_list ▸ List.mem_append_right chunk hw
        have hadded_card : added.card = chunk.length := by
          rw [List.toFinset_card_of_nodup, List.length_map]
          refine List.Nodup.map_on (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) hnd_split.1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
          · exact h
          · exact False.elim (G.loopless.irrefl v (h2 ▸ hadj w₁ (hchunk_sub w₁ hw₁)))
        have hadded_disj : Disjoint (Es ⟨ℓ, hℓ⟩) added := by
          rw [Finset.disjoint_right]
          intro e he1 he2
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
          exact hfresh w (hchunk_sub w hw) ⟨ℓ, hℓ⟩ he2
        have hdeg_ℓ' : (Es' ⟨ℓ, hℓ⟩ |>.filter fun e ↦ v ∈ e).card =
            curDeg ⟨ℓ, hℓ⟩ + chunk.length := by
          dsimp only [Es']
          rw [Function.update_self, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hadded_disj),
            ← hdeg ⟨ℓ, hℓ⟩ le_rfl]
          congr 1
          have hfilt_eq : (added.filter fun e ↦ v ∈ e) = added := by
            rw [Finset.filter_eq_self]
            intro e he
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            exact Sym2.mem_mk_left v w
          rw [hfilt_eq, hadded_card]
        have hrem_fresh : ∀ w ∈ rem, ∀ r : Fin s, s(v, w) ∉ Es' r := by
          intro w hw r hm
          dsimp only [Es'] at hm
          by_cases hr : r = ⟨ℓ, hℓ⟩
          · subst hr
            rw [Function.update_self, Finset.mem_union] at hm
            rcases hm with h1 | h2
            · exact hfresh w (hrem_sub w hw) ⟨ℓ, hℓ⟩ h1
            · obtain ⟨w', hw', heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
              · exact hnd_split.2.2 w' hw' w hw h
              · exact G.loopless.irrefl w (h1 ▸ hadj w (hrem_sub w hw))
          · rw [Function.update_of_ne hr] at hm
            exact hfresh w (hrem_sub w hw) r hm
        have hdeg' : ∀ r : Fin s, ℓ + 1 ≤ r.1 →
          curDeg r = (Es' r |>.filter fun e ↦ v ∈ e).card := by
          intro r hr
          dsimp only [Es']
          rw [Function.update_of_ne (fun h ↦ by subst h; dsimp only at hr; omega)]
          exact hdeg r (by omega)
        have hih := ih (ℓ + 1) (by omega) rem Es' hnd_split.2.1
          (fun w hw ↦ hadj w (hrem_sub w hw)) hrem_fresh hdeg' (by omega)
        have hlen_split : chunk.length + rem.length = rest.length + 1 := by
          have := congrArg List.length hsplit_list
          simpa only [List.length_append, List.length_cons] using this
        have hchunk_le : chunk.length ≤ cap := List.length_take_le cap (u :: rest)
        have hEs'_disj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (Es r₁) (Es r₂) →
            Disjoint (Es' r₁) (Es' r₂) := by
          intro r₁ r₂ hne hd
          dsimp only [Es']
          by_cases h1 : r₁ = ⟨ℓ, hℓ⟩
          · subst h1
            rw [Function.update_self, Function.update_of_ne hne.symm, Finset.disjoint_union_left]
            refine ⟨hd, Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he1)
            exact hfresh w (hchunk_sub w hw) r₂ he2
          · by_cases h2 : r₂ = ⟨ℓ, hℓ⟩
            · subst h2
              rw [Function.update_self, Function.update_of_ne h1, Finset.disjoint_union_right]
              refine ⟨hd, Finset.disjoint_right.mpr fun e he2 he1 ↦ ?_⟩
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he2)
              exact hfresh w (hchunk_sub w hw) r₁ he1
            · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hd
        have hret_ℓ : (assignForwardEdges hs c v (ℓ + 1) (by omega) rem Es' curDeg).ret ⟨ℓ, hℓ⟩ =
            Es' ⟨ℓ, hℓ⟩ := hih.1 ⟨ℓ, hℓ⟩ (Nat.lt_succ_self ℓ)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rw [hih.1 r (by omega)]
          dsimp only [Es']
          rw [Function.update_of_ne (fun h ↦ by subst h; dsimp only at hr; omega)]
        · intro r
          refine Finset.Subset.trans ?_ (hih.2.1 r)
          dsimp only [Es']
          by_cases hr : r = ⟨ℓ, hℓ⟩
          · subst hr; rw [Function.update_self]; exact Finset.subset_union_left
          · rw [Function.update_of_ne hr]
        · intro w hw
          rw [← hsplit_list, List.mem_append] at hw
          rcases hw with hw1 | hw2
          · refine ⟨⟨ℓ, hℓ⟩, le_rfl, ?_⟩
            rw [hret_ℓ]
            dsimp only [Es']
            rw [Function.update_self]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw1, rfl⟩))
          · obtain ⟨r, hr, hmem⟩ := hih.2.2.1 w hw2
            exact ⟨r, by omega, hmem⟩
        · intro r₁ r₂ hne hd
          exact hih.2.2.2.1 r₁ r₂ hne (hEs'_disj r₁ r₂ hne hd)
        · intro r e he
          rcases hih.2.2.2.2.1 r e he with he1 | ⟨w, hw, rfl⟩
          · dsimp only [Es'] at he1
            by_cases hr : r = ⟨ℓ, hℓ⟩
            · subst hr
              rw [Function.update_self, Finset.mem_union] at he1
              rcases he1 with h1 | h2
              · exact Or.inl h1
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
                exact Or.inr ⟨w, hchunk_sub w hw, rfl⟩
            · rw [Function.update_of_ne hr] at he1; exact Or.inl he1
          · exact Or.inr ⟨w, hrem_sub w hw, rfl⟩
        · intro r hr1 hr2
          by_cases hreq : r.1 = ℓ
          · have : r = ⟨ℓ, hℓ⟩ := Fin.ext hreq
            subst this
            rw [hret_ℓ, hdeg_ℓ']
            have hle := hcur_le ⟨ℓ, hℓ⟩
            omega
          · exact hih.2.2.2.2.2.1 r (by omega) hr2
        · rcases hih.2.2.2.2.2.2.1 with hlast_eq | hall_c
          · exact Or.inl hlast_eq
          · -- If `rem` was nonempty, then `chunk.length = cap`, so bucket `ℓ` is also full (`= c`)!
            by_cases hrem_nil : rem = []
            · -- When `rem = []`, `assignForwardEdges` returns `Es'` immediately.
              have hres_eq : (assignForwardEdges hs c v (ℓ + 1) (by omega) rem Es' curDeg).ret =
                Es' := by
                rw [hrem_nil, assignForwardEdges]; rfl
              refine Or.inl ?_
              rw [hres_eq]
              dsimp only [Es']
              rw [Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; dsimp only at this; omega)]
              exact (hdeg ⟨s - 1, by omega⟩ (show ℓ ≤ s - 1 by omega)).symm
            · refine Or.inr fun r hr1 hr2 ↦ ?_
              by_cases hreq : r.1 = ℓ
              · have : r = ⟨ℓ, hℓ⟩ := Fin.ext hreq
                subst this
                rw [hret_ℓ, hdeg_ℓ']
                have hcap_le : cap ≤ (u :: rest).length := by
                  by_contra hgt
                  push Not at hgt
                  have hnil : rem = [] := List.drop_eq_nil_iff.mpr hgt.le
                  exact hrem_nil hnil
                have hcl : chunk.length = cap := by
                  simp only [chunk, List.length_take]; omega
                have hle := hcur_le ⟨ℓ, hℓ⟩
                omega
              · exact hall_c r (by omega) hr2
        · -- Linear-time potential argument!
          have hih_t := hih.2.2.2.2.2.2.2
          dsimp only [Es'] at hih_t
          simp only [List.length_cons]
          by_cases hfull : curDeg ⟨ℓ, hℓ⟩ = c
          · -- `curDeg ℓ = c`, so `cap = 0`, `chunk = []`, and no `r ≥ ℓ + 1` has `curDeg r = c`.
            have hcap0 : cap = 0 := by omega
            have hchunk0 : chunk.length = 0 := by simp [chunk, hcap0]
            have hno_later : ¬ ∃ r : Fin s, ℓ + 1 ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c := by
              rintro ⟨r, hr1, _, hrc⟩
              have hne_r : r ≠ ⟨ℓ, hℓ⟩ := fun h ↦ by subst h; dsimp only at hr1; omega
              have htwo : curDeg ⟨ℓ, hℓ⟩ + curDeg r ≤ ∑ t : Fin s, curDeg t := by
                have hsub : ({⟨ℓ, hℓ⟩, r} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
                calc curDeg ⟨ℓ, hℓ⟩ + curDeg r
                    = ∑ t ∈ ({⟨ℓ, hℓ⟩, r} : Finset (Fin s)), curDeg t := by
                      rw [Finset.sum_pair hne_r.symm]
                  _ ≤ ∑ t : Fin s, curDeg t := Finset.sum_le_sum_of_subset hsub
              omega
            have hex_now : ∃ r : Fin s, ℓ ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c :=
              ⟨⟨ℓ, hℓ⟩, le_rfl, show ℓ + 1 < s by omega, hfull⟩
            simp only [hno_later, ↓reduceIte, add_zero] at hih_t
            simp only [hex_now, ↓reduceIte]
            omega
          · -- `curDeg ℓ < c`, so `1 ≤ cap`, hence `1 ≤ chunk.length` and `1 + len ≤ 2 * len`.
            have hle := hcur_le ⟨ℓ, hℓ⟩
            have hcap1 : 1 ≤ cap := by omega
            have hchunk1 : 1 ≤ chunk.length := by
              simp only [chunk, List.length_take, List.length_cons]
              omega
            split_ifs at hih_t with hlat
            · obtain ⟨r, hr1, hr2, hrc⟩ := hlat
              have hex_now : ∃ r : Fin s, ℓ ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c :=
                ⟨r, by omega, hr2, hrc⟩
              simp only [hex_now, ↓reduceIte]
              omega
            · have hnn : (0 : ℕ) ≤ if ∃ r : Fin s, ℓ ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c
                then 1 else 0 := Nat.zero_le _
              omega

/-- Specification of `partitionLoop`: processes vertices `idx .. n - 1`, assigning every edge
`s(ord i, ord j)` (`idx ≤ i < j`) to a unique bucket while maintaining all degree invariants
and total time `≤ 3 * (n - idx) + 2 * (#remaining forward edges)`. -/
private theorem partitionLoop_spec {n s : ℕ} (hs : 1 ≤ s) {c : ℕ} (hc1 : 1 ≤ c)
    {ord : Fin n ≃ V} (hord_deg : G.IsDegeneracyOrdering c ord)
    (_hΔ_lt : G.maxDegree < (s + 1) * c) :
    ∀ (idx : ℕ) (Es : Fin s → Finset (Sym2 V)),
      (∀ r : Fin s, Es r ⊆ G.edgeFinset) →
      (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (Es r₁) (Es r₂)) →
      -- Every edge assigned so far has its smaller endpoint `< idx`, and EVERY edge with smaller
      -- endpoint `< idx` is assigned!
      (∀ r : Fin s, ∀ e ∈ Es r, ∃ i j : Fin n, i.1 < idx ∧ i.1 < j.1 ∧ e = s(ord i, ord j)) →
      (∀ i j : Fin n, i.1 < idx → i.1 < j.1 → G.Adj (ord i) (ord j) →
        ∃ r : Fin s, s(ord i, ord j) ∈ Es r) →
      -- Already-processed vertices `< idx` satisfy the final degree bounds!
      (∀ i : Fin n, i.1 < idx →
        (∀ r : Fin s, r.1 + 1 < s → (Es r |>.filter fun e ↦ ord i ∈ e).card ≤ c) ∧
        ((Es ⟨s - 1, by omega⟩ |>.filter fun e ↦ ord i ∈ e).card ≤ c ∨
          ∀ r : Fin s, r.1 + 1 < s → (Es r |>.filter fun e ↦ ord i ∈ e).card = c)) →
      let res := partitionLoop G hs c ord idx Es
      (∀ r : Fin s, res.ret r ⊆ G.edgeFinset) ∧
      (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (res.ret r₁) (res.ret r₂)) ∧
      (∀ e ∈ G.edgeFinset, ∃ r : Fin s, e ∈ res.ret r) ∧
      (∀ v : V, (∀ r : Fin s, r.1 + 1 < s → (res.ret r |>.filter fun e ↦ v ∈ e).card ≤ c) ∧
        ((res.ret ⟨s - 1, by omega⟩ |>.filter fun e ↦ v ∈ e).card ≤ c ∨
          ∀ r : Fin s, r.1 + 1 < s → (res.ret r |>.filter fun e ↦ v ∈ e).card = c)) ∧
      res.time ≤ 2 * (n - idx) + 2 * (Finset.univ.filter fun p : Fin n × Fin n ↦
        idx ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)).card := by
  intro idx Es hsub hdisj hbound hcov hdone
  induction hrem : n - idx generalizing idx Es with
  | zero =>
    have hge : ¬ idx < n := by omega
    unfold partitionLoop
    simp only [hge, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, Nat.zero_le, and_true]
    refine ⟨hsub, hdisj, ?_, ?_⟩
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hne : ord.symm a ≠ ord.symm b :=
          fun h ↦ G.loopless.irrefl a ((ord.symm.injective h) ▸ he)
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · obtain ⟨r, hr⟩ := hcov (ord.symm a) (ord.symm b) (by omega) hlt (by simpa using he)
          exact ⟨r, by simpa using hr⟩
        · obtain ⟨r, hr⟩ := hcov (ord.symm b) (ord.symm a) (by omega) hgt (by simpa using he.symm)
          exact ⟨r, by simpa [Sym2.eq_swap] using hr⟩
    · intro v
      have h := hdone (ord.symm v) (by omega)
      simpa using h
  | succ k ih =>
    have hidx : idx < n := by omega
    unfold partitionLoop
    simp only [hidx, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    set v := ord ⟨idx, hidx⟩
    set fwd : List V := ((List.finRange n).filter fun j ↦
      decide (idx < j.1 ∧ G.Adj v (ord j))).map ord
    set curDeg : Fin s → ℕ := fun ℓ ↦ (Es ℓ |>.filter fun e ↦ v ∈ e).card
    have hfwd_nd : fwd.Nodup :=
      ((List.nodup_finRange n).filter _).map ord.injective
    have hfwd_adj : ∀ u ∈ fwd, G.Adj v u := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      exact (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).2
    have hfwd_fresh : ∀ u ∈ fwd, ∀ r : Fin s, s(v, u) ∉ Es r := by
      intro u hu r hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      have hj_gt : idx < j.1 := (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).1
      obtain ⟨i₁, j₁, hi₁, hij₁, heq⟩ := hbound r s(v, ord j) hm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := congrArg Fin.val (ord.injective h1); dsimp only at this; omega
      · have := congrArg Fin.val (ord.injective h2); omega
    -- Show `∑ r : Fin s, curDeg r ≤ c` because all edges incident to `v` currently in `⋃ Es r`
    -- go to earlier neighbors `{i < idx}`!
    have hsum_cur : ∑ r : Fin s, curDeg r ≤ c := by
      have hdisj_f : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s))
          (fun r ↦ Es r |>.filter fun e ↦ v ∈ e) := by
        intro r₁ _ r₂ _ hne
        exact Finset.disjoint_filter_filter (hdisj r₁ r₂ hne)
      rw [← Finset.card_biUnion hdisj_f]
      have hcard_le : (Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e).card ≤
          (G.earlierNeighborFinset ord ⟨idx, hidx⟩).card := by
        have hpre : ∀ e ∈ (Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e),
            ∃ i : Fin n, i ∈ G.earlierNeighborFinset ord ⟨idx, hidx⟩ ∧ e = s(ord i, v) := by
          intro e he
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp he
          obtain ⟨he_r, hve⟩ := Finset.mem_filter.mp hr
          obtain ⟨i₁, j₁, hi₁, hij₁, rfl⟩ := hbound r e he_r
          have hadj_ij : G.Adj (ord i₁) (ord j₁) := (mem_edgeFinset).mp (hsub r he_r)
          rw [Sym2.mem_iff] at hve
          rcases hve with h1 | h2
          · have := congrArg Fin.val (ord.injective h1); simp at this; omega
          · have hj_eq : j₁ = ⟨idx, hidx⟩ := ord.injective h2.symm
            subst hj_eq
            exact ⟨i₁, (SimpleGraph.mem_earlierNeighborFinset).mpr ⟨hi₁, hadj_ij⟩, rfl⟩
        refine Finset.card_le_card_of_injOn
          (fun e ↦ if h : e ∈ (Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e)
            then (hpre e h).choose else ⟨idx, hidx⟩) ?_ ?_
        · intro e he
          have he' : e ∈ Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e :=
            Finset.mem_coe.mp he
          simp only [he', ↓reduceDIte]
          exact (hpre e he').choose_spec.1
        · intro e₁ he₁ e₂ he₂ heq
          have he₁' : e₁ ∈ Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e :=
            Finset.mem_coe.mp he₁
          have he₂' : e₂ ∈ Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e :=
            Finset.mem_coe.mp he₂
          simp only [he₁', he₂', ↓reduceDIte] at heq
          rw [(hpre e₁ he₁').choose_spec.2, (hpre e₂ he₂').choose_spec.2, heq]
      exact hcard_le.trans
        ((SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord_deg)
          ⟨idx, hidx⟩)
    have hcur_le : ∀ r : Fin s, curDeg r ≤ c := fun r ↦
      (Finset.single_le_sum (f := curDeg) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans
        hsum_cur
    have hass := assignForwardEdges_spec G hs hc1 0 hs fwd Es curDeg hfwd_nd hfwd_adj hfwd_fresh
      (fun r _ ↦ rfl) hcur_le hsum_cur
    set Es' := (assignForwardEdges hs c v 0 hs fwd Es curDeg).ret
    have hsub' : ∀ r : Fin s, Es' r ⊆ G.edgeFinset := by
      intro r e he
      rcases hass.2.2.2.2.1 r e he with h1 | ⟨u, hu, rfl⟩
      · exact hsub r h1
      · exact (mem_edgeFinset).mpr (hfwd_adj u hu)
    have hdisj' : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (Es' r₁) (Es' r₂) :=
      fun r₁ r₂ hne ↦ hass.2.2.2.1 r₁ r₂ hne (hdisj r₁ r₂ hne)
    have hbound' : ∀ r : Fin s, ∀ e ∈ Es' r,
        ∃ i j : Fin n, i.1 < idx + 1 ∧ i.1 < j.1 ∧ e = s(ord i, ord j) := by
      intro r e he
      rcases hass.2.2.2.2.1 r e he with h1 | ⟨u, hu, rfl⟩
      · obtain ⟨i, j, hi, hij, rfl⟩ := hbound r e h1
        exact ⟨i, j, by omega, hij, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        have hj_gt : idx < j.1 := (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).1
        exact ⟨⟨idx, hidx⟩, j, Nat.lt_succ_self idx, hj_gt, rfl⟩
    have hcov' : ∀ i j : Fin n, i.1 < idx + 1 → i.1 < j.1 → G.Adj (ord i) (ord j) →
        ∃ r : Fin s, s(ord i, ord j) ∈ Es' r := by
      intro i j hi hij hadj_ij
      by_cases hilt : i.1 < idx
      · obtain ⟨r, hr⟩ := hcov i j hilt hij hadj_ij
        exact ⟨r, hass.2.1 r hr⟩
      · have hieq : i = ⟨idx, hidx⟩ := Fin.ext (show i.1 = idx by omega)
        subst hieq
        have hj_in : ord j ∈ fwd := List.mem_map.mpr ⟨j, List.mem_filter.mpr
          ⟨List.mem_finRange j, decide_eq_true_eq.mpr ⟨hij, hadj_ij⟩⟩, rfl⟩
        obtain ⟨r, _, hr⟩ := hass.2.2.1 (ord j) hj_in
        exact ⟨r, hr⟩
    have hdone' : ∀ i : Fin n, i.1 < idx + 1 →
        (∀ r : Fin s, r.1 + 1 < s → (Es' r |>.filter fun e ↦ ord i ∈ e).card ≤ c) ∧
        ((Es' ⟨s - 1, by omega⟩ |>.filter fun e ↦ ord i ∈ e).card ≤ c ∨
          ∀ r : Fin s, r.1 + 1 < s → (Es' r |>.filter fun e ↦ ord i ∈ e).card = c) := by
      intro i hi
      by_cases hilt : i.1 < idx
      · -- No newly added edge `s(v, u)` (`u ∈ fwd`) can touch `ord i` since `i < idx < j`!
        have hsame_i : ∀ r : Fin s, (Es' r |>.filter fun e ↦ ord i ∈ e) =
            (Es r |>.filter fun e ↦ ord i ∈ e) := by
          intro r
          ext e
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨he, hme⟩ ↦ ⟨?_, hme⟩, fun ⟨he, hme⟩ ↦ ⟨hass.2.1 r he, hme⟩⟩
          rcases hass.2.2.2.2.1 r e he with h1 | ⟨u, hu, rfl⟩
          · exact h1
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
            have hj_gt : idx < j.1 := (decide_eq_true_eq.mp (List.mem_filter.mp hj).2).1
            rw [Sym2.mem_iff] at hme
            rcases hme with h1 | h2
            · have := congrArg Fin.val (ord.injective h1); dsimp only at this; omega
            · have := congrArg Fin.val (ord.injective h2); omega
        simp_rw [hsame_i]
        exact hdone i hilt
      · have hieq : i = ⟨idx, hidx⟩ := Fin.ext (show i.1 = idx by omega)
        subst hieq
        refine ⟨fun r hr ↦ hass.2.2.2.2.2.1 r (Nat.zero_le _) hr, ?_⟩
        rcases hass.2.2.2.2.2.2.1 with hlast | hall
        · exact Or.inl (hlast.le.trans (hcur_le _))
        · exact Or.inr fun r hr ↦ hall r (Nat.zero_le _) hr
    have hih := ih (idx + 1) Es' hsub' hdisj' hbound' hcov' hdone' (by omega)
    refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_⟩
    -- Count remaining forward pairs: split at `p.1.1 = idx` vs `idx + 1 ≤ p.1.1`!
    have hfwd_card : fwd.length +
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          idx + 1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          idx ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)).card := by
      let A := Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1.1 = idx ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)
      let B := Finset.univ.filter fun p : Fin n × Fin n ↦
        idx + 1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)
      have hdisj_AB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2.1
        have h2 := (Finset.mem_filter.mp hp2).2.1
        omega
      have hunion_AB : A ∪ B = Finset.univ.filter fun p : Fin n × Fin n ↦
          idx ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2) := by
        ext p
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases heq : p.1.1 = idx
          · exact Or.inl ⟨heq, h2, h3⟩
          · exact Or.inr ⟨by omega, h2, h3⟩
      have hA_card : fwd.length = A.card := by
        rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        refine Finset.card_bij (fun j _ ↦ (⟨idx, hidx⟩, j)) ?_ ?_ ?_
        · intro j hj
          have h := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h.1, h.2⟩
        · intro j₁ _ j₂ _ h; exact (Prod.mk.inj h).2
        · intro p hp
          obtain ⟨hp1, hp2, hp3⟩ := (Finset.mem_filter.mp hp).2
          have hp_eq : p.1 = ⟨idx, hidx⟩ := Fin.ext hp1
          refine ⟨p.2, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_finRange _, decide_eq_true_eq.mpr ⟨hp1 ▸ hp2,
              show G.Adj (ord ⟨idx, hidx⟩) (ord p.2) from hp_eq ▸ hp3⟩⟩),
            Prod.ext hp_eq.symm rfl⟩
      rw [hA_card, ← Finset.card_union_of_disjoint hdisj_AB, hunion_AB]
    have hass_t := hass.2.2.2.2.2.2.2
    have hif_le : (if ∃ r : Fin s, 0 ≤ r.1 ∧ r.1 + 1 < s ∧ curDeg r = c then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have hih_t := hih.2.2.2.2
    omega

/-- **Lemma 12** (`lem:partition`, `main.tex:695-720`):
for every finite simple graph `G` with `G.degeneracy ≤ c`, `1 ≤ c`, and `c ≤ G.maxDegree`,
`deltaCPartitionM` finds a `(Δ, c)`-partition of `G` in linear time (`≤ 5 * |V| + 5 * |E(G)| +
  1`). -/
theorem deltaCPartitionM_spec {c : ℕ} (hdeg : G.degeneracy ≤ c) (hc1 : 1 ≤ c)
    (hcΔ : c ≤ G.maxDegree) :
    let res := deltaCPartitionM G hc1 hcΔ
    IsDeltaCPartition G c res.ret ∧
    res.time ≤ 5 * Fintype.card V + 5 * G.edgeFinset.card + 1 := by
  unfold deltaCPartitionM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  set hord := degeneracyOrderingListM_spec G
  set ord := hord.choose
  have hord_spec := hord.choose_spec
  have hord_c : G.IsDegeneracyOrdering c ord := hord_spec.2.1.mono hdeg
  set s := G.maxDegree / c
  have hs : 1 ≤ s := Nat.div_pos hcΔ hc1
  have hsc_le : s * c ≤ G.maxDegree := Nat.div_mul_le_self G.maxDegree c
  have hΔ_lt : G.maxDegree < (s + 1) * c := by
    have h : G.maxDegree < s * c + c := Nat.lt_div_mul_add (a := G.maxDegree) (b := c) (by omega)
    linarith
  have hloop := partitionLoop_spec G hs hc1 hord_c hΔ_lt 0 (fun _ ↦ ∅) (by simp)
    (fun _ _ _ ↦ Finset.disjoint_empty_left _) (by simp) (by intro i _ hi; omega)
    (by intro i hi; omega)
  set Es := (partitionLoop G hs c ord 0 (fun _ ↦ ∅)).ret
  -- Prove exact degree decomposition at every vertex `v`!
  have hdeg_sum_v : ∀ v : V, G.degree v = ∑ r : Fin s, (graphOfEdges (Es r)).degree v := by
    intro v
    have hdisj_f : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s))
        (fun r ↦ Es r |>.filter fun e ↦ v ∈ e) := by
      intro r₁ _ r₂ _ hne
      exact Finset.disjoint_filter_filter (hloop.2.1 r₁ r₂ hne)
    have hunion : (Finset.univ.biUnion fun r : Fin s ↦ Es r |>.filter fun e ↦ v ∈ e) =
        G.edgeFinset.filter fun e ↦ v ∈ e := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨r, hr, hve⟩; exact ⟨hloop.1 r hr, hve⟩
      · rintro ⟨he, hve⟩
        obtain ⟨r, hr⟩ := hloop.2.2.1 e he
        exact ⟨r, hr, hve⟩
    have hGdeg : G.degree v = (G.edgeFinset.filter fun e ↦ v ∈ e).card := by
      rw [← G.card_incidenceFinset_eq_degree v]
      congr 1; ext e
      rw [SimpleGraph.mem_incidenceFinset, Finset.mem_filter]
      exact ⟨fun ⟨he, hv⟩ ↦ ⟨(mem_edgeFinset).mpr he, hv⟩,
        fun ⟨he, hv⟩ ↦ ⟨(mem_edgeFinset).mp he, hv⟩⟩
    rw [hGdeg, ← hunion, Finset.card_biUnion hdisj_f]
    refine Finset.sum_congr rfl fun r _ ↦ (degree_graphOfEdges_eq (hloop.1 r) v).symm
  -- `V` is nonempty because `G.maxDegree ≥ c ≥ 1`.
  have hneV : Nonempty V := by
    by_contra h0; rw [not_nonempty_iff] at h0
    have hzero : G.maxDegree = 0 := by
      simp [SimpleGraph.maxDegree, Finset.univ_eq_empty]
    omega
  -- Upper bounds on `Δ(G[Es r])` for all `r`!
  have hmax_init_le : ∀ r : Fin s, r.1 + 1 < s → (graphOfEdges (Es r)).maxDegree ≤ c := by
    intro r hr
    obtain ⟨v, hv⟩ := (graphOfEdges (Es r)).exists_maximal_degree_vertex
    rw [hv, degree_graphOfEdges_eq (hloop.1 r) v]
    exact (hloop.2.2.2.1 v).1 r hr
  have hmax_last_lt : (graphOfEdges (Es ⟨s - 1, by omega⟩)).maxDegree < 2 * c := by
    by_contra hge
    push Not at hge
    obtain ⟨v, hv⟩ := (graphOfEdges (Es ⟨s - 1, by omega⟩)).exists_maximal_degree_vertex
    rw [hv] at hge
    rcases (hloop.2.2.2.1 v).2 with hle_c | hall_c
    · rw [degree_graphOfEdges_eq (hloop.1 _) v] at hge; omega
    · have hsum_init : ∑ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
          (graphOfEdges (Es r)).degree v = (s - 1) * c := by
        have hterm : ∀ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
            (graphOfEdges (Es r)).degree v = c := by
          intro r hr
          have hne_r : r.1 ≠ s - 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          rw [degree_graphOfEdges_eq (hloop.1 r) v]
          exact hall_c r (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      have hdv := hdeg_sum_v v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s -
        1, by omega⟩ : Fin s)), hsum_init] at hdv
      have hdv_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
      have : (s + 1) * c = 2 * c + (s - 1) * c := by
        calc (s + 1) * c = (2 + (s - 1)) * c := by congr 1; omega
          _ = 2 * c + (s - 1) * c := add_mul 2 (s - 1) c
      omega
  -- Now inspect a vertex `vMax` achieving `G.degree vMax = G.maxDegree` (`main.tex:717-719`)!
  obtain ⟨vMax, hvMax⟩ := G.exists_maximal_degree_vertex
  have hvMax_all_c : ∀ r : Fin s, r.1 + 1 < s → (graphOfEdges (Es r)).degree vMax = c := by
    rcases (hloop.2.2.2.1 vMax).2 with hle_c | hall_c
    · -- Contradiction if any `r < s - 1` had degree `< c`; otherwise all have degree `c`.
      intro r hr
      by_contra hne_c
      have hlt_c : (graphOfEdges (Es r)).degree vMax ≤ c - 1 := by
        have hle := (hloop.2.2.2.1 vMax).1 r hr
        rw [degree_graphOfEdges_eq (hloop.1 r) vMax] at hne_c ⊢
        omega
      have hsum_le : ∑ t : Fin s, (graphOfEdges (Es t)).degree vMax ≤ s * c - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hrest : ∑ t ∈ Finset.univ.erase r, (graphOfEdges (Es t)).degree vMax ≤
          (s - 1) * c := by
          calc ∑ t ∈ Finset.univ.erase r, (graphOfEdges (Es t)).degree vMax
              ≤ ∑ _t ∈ Finset.univ.erase r, c := by
                refine Finset.sum_le_sum fun t _ ↦ ?_
                rw [degree_graphOfEdges_eq (hloop.1 t) vMax]
                by_cases htl : t.1 + 1 < s
                · exact (hloop.2.2.2.1 vMax).1 t htl
                · have hteq : t = ⟨s - 1, by omega⟩ := Fin.ext (show t.1 = s - 1 by omega)
                  rw [hteq]; exact hle_c
            _ = (s - 1) * c := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hmul : s * c = c + (s - 1) * c := by
          calc s * c = (1 + (s - 1)) * c := by congr 1; omega
            _ = c + (s - 1) * c := by rw [add_mul, one_mul]
        omega
      have hdv := hdeg_sum_v vMax
      omega
    · intro r hr
      rw [degree_graphOfEdges_eq (hloop.1 r) vMax]
      exact hall_c r hr
  have hmax_init_eq : ∀ r : Fin s, r.1 + 1 < s → (graphOfEdges (Es r)).maxDegree = c := by
    intro r hr
    refine le_antisymm (hmax_init_le r hr) ?_
    rw [← hvMax_all_c r hr]
    exact (graphOfEdges (Es r)).degree_le_maxDegree vMax
  have hmax_last_eq : (graphOfEdges (Es ⟨s - 1, by omega⟩)).maxDegree =
    G.maxDegree - (s - 1) * c := by
    have hvMax_last : (graphOfEdges (Es ⟨s - 1, by omega⟩)).degree vMax =
      G.maxDegree - (s - 1) * c := by
      have hdv := hdeg_sum_v vMax
      rw [← hvMax, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin s))] at hdv
      have hsum_init : ∑ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
          (graphOfEdges (Es r)).degree vMax = (s - 1) * c := by
        have hterm : ∀ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
            (graphOfEdges (Es r)).degree vMax = c := fun r hr ↦
          hvMax_all_c r (by have : r.1 ≠ s - 1 :=
            fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h); omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      omega
    refine le_antisymm ?_ (hvMax_last ▸ (graphOfEdges (Es ⟨s -
      1, by omega⟩)).degree_le_maxDegree vMax)
    obtain ⟨v, hv⟩ := (graphOfEdges (Es ⟨s - 1, by omega⟩)).exists_maximal_degree_vertex
    rw [hv]
    rcases (hloop.2.2.2.1 v).2 with hle_c | hall_c
    · rw [degree_graphOfEdges_eq (hloop.1 _) v]
      have hmul : s * c = c + (s - 1) * c := by
        calc s * c = (1 + (s - 1)) * c := by congr 1; omega
          _ = c + (s - 1) * c := by rw [add_mul, one_mul]
      omega
    · have hdv := hdeg_sum_v v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin s))] at hdv
      have hsum_init : ∑ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
          (graphOfEdges (Es r)).degree v = (s - 1) * c := by
        have hterm : ∀ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
            (graphOfEdges (Es r)).degree v = c := fun r hr ↦ by
          have hne_r : r.1 ≠ s - 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          rw [degree_graphOfEdges_eq (hloop.1 r) v]; exact hall_c r (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      have hdv_le := G.degree_le_maxDegree v
      omega
  -- Assemble `IsDeltaCPartition` and the linear time bound!
  refine ⟨?_, ?_⟩
  · have hne_list : ((List.finRange s).map Es) ≠ [] := by
      intro h; have hl := congrArg List.length h; simp at hl; omega
    refine ⟨hne_list, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hE
      exact hloop.1 r
    · rw [List.pairwise_map]
      exact (List.nodup_finRange s).imp fun hne ↦ hloop.2.1 _ _ hne
    · intro e he
      obtain ⟨r, hr⟩ := hloop.2.2.1 e he
      exact ⟨Es r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, hr⟩
    · rw [List.map_map, ← Fin.sum_univ_def]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin s))]
      have hsum_init : ∑ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
          (graphOfEdges (Es r)).maxDegree = (s - 1) * c := by
        have hterm : ∀ r ∈ Finset.univ.erase (⟨s - 1, by omega⟩ : Fin s),
            (graphOfEdges (Es r)).maxDegree = c := fun r hr ↦
          hmax_init_eq r (by have : r.1 ≠ s - 1 :=
            fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h); omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      simp only [Function.comp_apply]
      rw [hsum_init, hmax_last_eq]
      have hmul : (s - 1) * c ≤ G.maxDegree := by
        have : (s - 1) * c ≤ s * c := Nat.mul_le_mul_right c (Nat.sub_le s 1)
        omega
      omega
    · intro i hi
      simp only [List.length_map, List.length_finRange] at hi
      simp only [List.getElem_map, List.getElem_finRange]
      exact hmax_init_eq ⟨i, by omega⟩ hi
    · have hlast_eq : ((List.finRange s).map Es).getLast hne_list = Es ⟨s - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        rfl
      rw [hlast_eq]
      refine ⟨?_, hmax_last_lt⟩
      rw [hmax_last_eq]
      have hmul : s * c = c + (s - 1) * c := by
        calc s * c = (1 + (s - 1)) * c := by congr 1; omega
          _ = c + (s - 1) * c := by rw [add_mul, one_mul]
      omega
  · -- Linear time: `degeneracyOrderingListM` (`≤ 3n + 3m + 1`) + `partitionLoop` (`≤ 2n + 2m`)!
    have hpairs_eq : (Finset.univ.filter fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦
        0 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ G.Adj (ord p.1) (ord p.2)).card = G.edgeFinset.card := by
      refine Finset.card_bij (fun p _ ↦ s(ord p.1, ord p.2)) ?_ ?_ ?_
      · intro p hp
        exact (mem_edgeFinset).mpr (Finset.mem_filter.mp hp).2.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2.2.1
        have h2 := (Finset.mem_filter.mp hp₂).2.2.1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext (ord.injective ha) (ord.injective hb)
        · have := congrArg Fin.val (ord.injective ha)
          have := congrArg Fin.val (ord.injective hb)
          omega
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hne : ord.symm a ≠ ord.symm b :=
            fun h ↦ G.loopless.irrefl a ((ord.symm.injective h) ▸ he)
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · exact ⟨(ord.symm a, ord.symm b), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.zero_le _, hlt, by simpa using he⟩, by simp⟩
          · exact ⟨(ord.symm b, ord.symm a), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.zero_le _, hgt, by simpa using he.symm⟩,
              by simp [Sym2.eq_swap]⟩
    have ht1 := hord_spec.2.2
    have ht2 := hloop.2.2.2.2
    rw [Nat.sub_zero, hpairs_eq] at ht2
    change (degeneracyOrderingListM G).time +
      (partitionLoop G hs c ord 0 (fun _ ↦ ∅)).time ≤ _
    omega

end DeltaCPartitionAlgorithm

end Papers.arxiv_2401_13839
