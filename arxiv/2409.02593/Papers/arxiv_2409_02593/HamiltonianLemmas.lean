module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "The First Zagreb Index Conditions
   for Some Hamiltonian Properties of Graphs", arXiv:2409.02593,
   https://arxiv.org/abs/2409.02593v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan
import TauCeti.Combinatorics.SimpleGraph.Connectivity.PrescribedCycle
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Hamiltonian, Traceable, and Bipartite Preliminaries

This module proves under standard Lean axioms the graph-theoretic lemmas and bipartite structural
characterizations used to establish first Zagreb index conditions for Hamiltonian and traceable
graphs:

* **Chvátal–Erdős Hamiltonian cycle theorem**: every $k$-vertex-connected simple graph on at least
  three vertices whose independence number is at most $k$ is Hamiltonian.
* **Chvátal–Erdős traceability theorem**: every $k$-vertex-connected simple graph whose
  independence number is at most $k + 1$ has a Hamiltonian path, deduced via the apex-cone join
  construction.
* **Moon–Moser Hamiltonian bipartite theorem**: every balanced bipartite graph with parts of size
  $n \ge 2$ in which every non-adjacent cross-part pair has degree sum at least $n + 1$ is
  Hamiltonian, proved via bipartite Bondy–Chvátal single-edge stability, together with an explicit
  $K_{1, 1}$ counterexample witnessing that $n \ge 2$ is required.
* **Complete bipartite and traceability helpers**: isomorphism characterizations and numerical
  invariants of complete bipartite graphs $K_{r, s}$, conversion of cycles of length at least
  $|V| - 1$ in connected graphs into Hamiltonian paths, and Dirac's minimum-degree criterion for
  traceability.

## Main declarations

* `Papers.arxiv_2409_02593.chvatal_erdos_isHamiltonian`: Chvátal–Erdős theorem for Hamiltonian
  cycles.
* `Papers.arxiv_2409_02593.chvatal_erdos_hasHamiltonianPath`: Chvátal–Erdős theorem for
  Hamiltonian paths.
* `Papers.arxiv_2409_02593.moon_moser_isHamiltonian`: Moon–Moser theorem for balanced bipartite
  graphs with part size $n \ge 2$.
* `Papers.arxiv_2409_02593.moon_moser_counterexample_n_eq_one`: explicit $K_{1, 1}$
  counterexample on `Fin 2` at $n = 1$.
* `Papers.arxiv_2409_02593.iso_completeBipartiteGraph_of_isBipartiteWith`,
  `Papers.arxiv_2409_02593.iso_completeBipartiteGraph_of_degree_eq`,
  `Papers.arxiv_2409_02593.exists_isBipartiteWith_of_iso_completeBipartiteGraph`,
  `Papers.arxiv_2409_02593.invariants_of_iso_completeBipartiteGraph`: complete bipartite graph
  isomorphism criteria and degree, edge, and independence-number invariants.
* `Papers.arxiv_2409_02593.hasHamiltonianPath_of_isConnected_of_cycle_length_ge`: a connected
  graph containing a cycle of length at least $|V| - 1$ has a Hamiltonian path.
* `Papers.arxiv_2409_02593.hasHamiltonianPath_of_minDegree_ge`: Dirac's minimum-degree condition
  for Hamiltonian paths.

## Source correspondence

* `arXiv:2409.02593v1`, Section 2, Lemma 1 (`main.tex`, line 68):
  `Papers.arxiv_2409_02593.chvatal_erdos_isHamiltonian`
* `arXiv:2409.02593v1`, Section 2, Lemma 2 (`main.tex`, line 70):
  `Papers.arxiv_2409_02593.chvatal_erdos_hasHamiltonianPath`
* `arXiv:2409.02593v1`, Section 2, Lemma 4 (`main.tex`,
  lines 84–85):
  `Papers.arxiv_2409_02593.moon_moser_isHamiltonian`,
  `Papers.arxiv_2409_02593.moon_moser_counterexample_n_eq_one`
* `arXiv:2409.02593v1`, Section 3, complete bipartite and traceability reductions
  (`main.tex`, lines 97–99, 120–136, 145–147, 169–190, 214–228):
  `Papers.arxiv_2409_02593.iso_completeBipartiteGraph_of_isBipartiteWith`,
  `Papers.arxiv_2409_02593.iso_completeBipartiteGraph_of_degree_eq`,
  `Papers.arxiv_2409_02593.exists_isBipartiteWith_of_iso_completeBipartiteGraph`,
  `Papers.arxiv_2409_02593.invariants_of_iso_completeBipartiteGraph`,
  `Papers.arxiv_2409_02593.hasHamiltonianPath_of_isConnected_of_cycle_length_ge`,
  `Papers.arxiv_2409_02593.hasHamiltonianPath_of_minDegree_ge`

## Formalization Notes

In `arXiv:2409.02593v1`, Section 2, Lemma 4 (`main.tex`,
lines 84–85), the balanced bipartite degree-sum criterion from Moon and Moser is stated without the
hypothesis $n \ge 2$ on the part size. For $n = 1$, the complete graph $K_2$ ($K_{1, 1}$) has
balanced bipartition $(\{0\}, \{1\})$ and vacuously satisfies the non-adjacent degree-sum condition
since its two vertices are adjacent, yet has no Hamiltonian cycle; see
`Papers.arxiv_2409_02593.moon_moser_counterexample_n_eq_one`. In Section 3
(`main.tex`, lines 124, 135, 174, 186), this criterion is invoked
only for $n = k + 1$ with $k \ge 2$ and for $n = k + 2$ with $k \ge 3$, where $n \ge 2$ holds
automatically.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2409_02593

/-! ### Cycle support and isomorphism preliminaries -/

section CyclePreliminaries

private lemma card_toFinset_support_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r : V} {c : G.Walk r r} (hc : c.IsCycle) :
    #c.support.toFinset = c.length := by
  have hmem : r ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
  have hto : c.support.toFinset = c.support.tail.toFinset := by
    conv_lhs => rw [← c.cons_tail_support]
    rw [List.toFinset_cons, insert_eq_of_mem (List.mem_toFinset.mpr hmem)]
  rw [hto, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    Nat.add_sub_cancel]

private lemma length_le_card_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : V} {c : G.Walk r r} (hc : c.IsCycle) :
    c.length ≤ Fintype.card V := by
  have hlt := hc.isPath_tail.length_lt
  have hadd := c.length_tail_add_one hc.not_nil
  omega

private lemma isHamiltonian_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsHamiltonian) : G.IsHamiltonian := by
  intro hcard
  have hcardW : Fintype.card W ≠ 1 := by
    rwa [← Fintype.card_congr e.toEquiv]
  obtain ⟨a, c, hc⟩ := hH hcardW
  exact ⟨e.symm a, c.map e.symm.toHom, hc.map e.symm.bijective⟩

end CyclePreliminaries

/-! ### Chvátal–Erdős theorems for Hamiltonian cycles and paths -/

section ChvatalErdos

private lemma exists_longer_cycle_of_lt_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hconn : G.IsVertexConnected k)
    (hβ : G.indepNum ≤ k) {r : V} {c : G.Walk r r} (hc : c.IsCycle)
    (hlen : c.length < Fintype.card V) :
    ∃ (r' : V) (c' : G.Walk r' r'), c'.IsCycle ∧ c.length < c'.length := by
  classical
  let U : Finset V := c.support.toFinset
  have hcardU : #U = c.length := card_toFinset_support_of_isCycle hc
  have hU_lt : #U < #(Finset.univ : Finset V) := by
    rw [hcardU, card_univ]
    exact hlen
  obtain ⟨x, -, hxU⟩ := exists_mem_notMem_of_card_lt_card hU_lt
  have hx_not_supp : x ∉ c.support := by simpa [U] using hxU
  -- Helper: any cycle covering `U` and `x` is strictly longer than `c`.
  have hlonger : ∀ {r' : V} (c' : G.Walk r' r'), c'.IsCycle → x ∈ c'.support →
      (∀ v ∈ c.support, v ∈ c'.support) → c.length < c'.length := by
    intro r' c' hc' hx' hsub
    have hins : insert x U ⊆ c'.support.toFinset := by
      intro v hv
      rw [List.mem_toFinset]
      rcases mem_insert.mp hv with rfl | hvU
      · exact hx'
      · exact hsub v (List.mem_toFinset.mp hvU)
    have hle := card_le_card hins
    rw [card_insert_of_notMem hxU, hcardU, card_toFinset_support_of_isCycle hc'] at hle
    omega
  -- If `#U < k`, Dirac's prescribed-cycle extension absorbs `x` directly.
  by_cases hUk : #U < k
  · obtain ⟨r', c', hc', hmem'⟩ :=
      hc.exists_isCycle_forall_mem_support_insert hk
        (fun y _ ↦ hconn.isVertexReachable x y) (T := U) (fun v hv ↦ List.mem_toFinset.mp hv) hUk
    exact ⟨r', c', hc', hlonger c' hc' (hmem' x (mem_insert_self x U))
      fun v hv ↦ hmem' v (mem_insert_of_mem (List.mem_toFinset.mpr hv))⟩
  -- Otherwise `k ≤ #U`; build a fan of `k` internally disjoint paths from `x` to `U`.
  have hkU : k ≤ #U := Nat.not_lt.mp hUk
  obtain ⟨u, P, hinj, huU, hP, hint, hdisj⟩ := hconn.exists_fan hxU hkU
  have hu_supp : ∀ i : Fin k, u i ∈ c.support := fun i ↦ List.mem_toFinset.mp (huU i)
  let cRot : ∀ i : Fin k, G.Walk (u i) (u i) := fun i ↦ c.rotate (u i) (hu_supp i)
  have hcRot : ∀ i : Fin k, (cRot i).IsCycle := fun i ↦ hc.rotate (hu_supp i)
  let w : Fin k → V := fun i ↦ (cRot i).snd
  let R : ∀ i : Fin k, G.Walk (w i) (u i) := fun i ↦ (cRot i).tail
  have hR_path : ∀ i : Fin k, (R i).IsPath := fun i ↦ (hcRot i).isPath_tail
  have hw_ne : ∀ i : Fin k, u i ≠ w i := fun i ↦ ((cRot i).adj_snd (hcRot i).not_nil).ne
  have hR_supp : ∀ (i : Fin k) (v : V), v ∈ (R i).support ↔ v ∈ c.support := by
    intro i v
    rw [← c.mem_support_rotate_iff (u i) (hu_supp i)]
    change v ∈ (R i).support ↔ v ∈ (cRot i).support
    rw [← (cRot i).cons_support_tail (hcRot i).not_nil, List.mem_cons]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hvu ↦ hvu ▸ (R i).end_mem_support) id⟩
  have hw_supp : ∀ i : Fin k, w i ∈ c.support := fun i ↦
    (hR_supp i (w i)).mp (R i).start_mem_support
  have hwU : ∀ i : Fin k, w i ∈ U := fun i ↦ List.mem_toFinset.mpr (hw_supp i)
  -- Subcase 1: `x` is directly adjacent to some successor `w i`.
  by_cases hadj_xw : ∃ i : Fin k, G.Adj x (w i)
  · obtain ⟨i, hxw⟩ := hadj_xw
    let Q : G.Walk x (w i) := hxw.toWalk
    have hcyc' : ((Q.append (R i)).append (P i).reverse).IsCycle := by
      refine (hP i).isCycle_append_append_reverse hxw.isPath_toWalk (hR_path i) (hw_ne i)
        (fun v hvP hvQ ↦ ?_) (fun v hvP hvR ↦ ?_) (fun v hvQ hvR ↦ ?_)
      · simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hvQ
        rcases hvQ with rfl | rfl
        · rfl
        · exact (hint i (w i) hvP (hw_ne i).symm (hwU i)).elim
      · by_contra hne
        exact hint i v hvP hne (List.mem_toFinset.mpr ((hR_supp i v).mp hvR))
      · simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hvQ
        rcases hvQ with rfl | rfl
        · exact (hx_not_supp ((hR_supp i v).mp hvR)).elim
        · rfl
    refine ⟨x, (Q.append (R i)).append (P i).reverse, hcyc',
      hlonger _ hcyc' (Walk.start_mem_support _) fun v hv ↦ ?_⟩
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact .inl (.inr ((hR_supp i v).mpr hv))
  -- Subcase 2: `x` is non-adjacent to every `w i`.
  push Not at hadj_xw
  -- Each `w i` has unique predecessor `u i` along `c`, so `w` is injective.
  have hw_inj : Function.Injective w := by
    intro i j hij
    let di : G.Dart := (cRot i).firstDart (hcRot i).not_nil
    let dj : G.Dart := (cRot j).firstDart (hcRot j).not_nil
    have hdi_c : di ∈ c.darts :=
      (c.rotate_darts (u i) (hu_supp i)).mem_iff.mp ((cRot i).firstDart_mem_darts (hcRot i).not_nil)
    have hdj_c : dj ∈ c.darts :=
      (c.rotate_darts (u j) (hu_supp j)).mem_iff.mp ((cRot j).firstDart_mem_darts (hcRot j).not_nil)
    let cw := c.rotate (w i) (hw_supp i)
    have hcw : cw.IsCycle := hc.rotate (hw_supp i)
    have hdi_cw : di ∈ cw.darts := (c.rotate_darts (w i) (hw_supp i)).mem_iff.mpr hdi_c
    have hdj_cw : dj ∈ cw.darts := (c.rotate_darts (w i) (hw_supp i)).mem_iff.mpr hdj_c
    have hui : cw.penultimate = u i :=
      hcw.isPath_tail.penultimate_eq_of_mem_darts hdi_cw rfl
    have huj : cw.penultimate = u j :=
      hcw.isPath_tail.penultimate_eq_of_mem_darts hdj_cw hij
    exact hinj (hui.symm.trans huj)
  -- Since `#(insert x (image w univ)) = k + 1 > G.indepNum`, two `w i, w j` must be adjacent.
  let S : Finset V := insert x (Finset.univ.image w)
  have hx_not_img : x ∉ Finset.univ.image w := by
    intro hx_img
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx_img
    exact hx_not_supp (hw_supp i)
  have hcardS : #S = k + 1 := by
    rw [card_insert_of_notMem hx_not_img, card_image_of_injective _ hw_inj, card_univ,
      Fintype.card_fin]
  have hnot_indep : ¬ G.IsIndepSet (S : Set V) := by
    intro hInd
    have hle := hInd.card_le_indepNum
    omega
  rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot_indep
  push Not at hnot_indep
  obtain ⟨a, haS, b, hbS, hab_ne, hadj_ab⟩ := hnot_indep
  have ha_ne_x : a ≠ x := by
    rintro rfl
    rcases mem_insert.mp hbS with rfl | hb_img
    · exact hab_ne rfl
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hb_img
      exact hadj_xw j hadj_ab
  have hb_ne_x : b ≠ x := by
    rintro rfl
    rcases mem_insert.mp haS with rfl | ha_img
    · exact hab_ne rfl
    · obtain ⟨i, -, rfl⟩ := mem_image.mp ha_img
      exact hadj_xw i hadj_ab.symm
  obtain ⟨i, -, rfl⟩ := mem_image.mp ((mem_insert.mp haS).resolve_left ha_ne_x)
  obtain ⟨j, -, rfl⟩ := mem_image.mp ((mem_insert.mp hbS).resolve_left hb_ne_x)
  have hij : i ≠ j := fun h ↦ hab_ne (congrArg w h)
  -- Locate the dart `u j → w j` inside the path `R i : G.Walk (w i) (u i)`.
  have huj_R : u j ∈ (R i).support := (hR_supp i (u j)).mpr (hu_supp j)
  let Q₁ : G.Walk (w i) (u j) := (R i).takeUntil (u j) huj_R
  let D : G.Walk (u j) (u i) := (R i).dropUntil (u j) huj_R
  have hQ₁_path : Q₁.IsPath := (hR_path i).takeUntil huj_R
  have hD_path : D.IsPath := (hR_path i).dropUntil huj_R
  have hR_eq : Q₁.append D = R i := (R i).take_spec huj_R
  let dj : G.Dart := (cRot j).firstDart (hcRot j).not_nil
  have hdj_cRot_i : dj ∈ (cRot i).darts := by
    have hdj_c : dj ∈ c.darts :=
      (c.rotate_darts (u j) (hu_supp j)).mem_iff.mp ((cRot j).firstDart_mem_darts (hcRot j).not_nil)
    exact (c.rotate_darts (u i) (hu_supp i)).mem_iff.mpr hdj_c
  have hdj_R : dj ∈ (R i).darts := by
    have hc_eq := (cRot i).cons_tail_eq (hcRot i).not_nil
    have hmem : dj ∈ (Walk.cons ((cRot i).adj_snd (hcRot i).not_nil) (R i)).darts := by
      rwa [hc_eq]
    rw [Walk.darts_cons, List.mem_cons] at hmem
    rcases hmem with hfirst | htail
    · have heq : u j = u i := congrArg (fun d : G.Dart ↦ d.fst) hfirst
      exact (hinj.ne hij.symm heq).elim
    · exact htail
  have hdj_not_Q₁ : dj ∉ Q₁.darts := by
    intro hmem
    obtain ⟨t, ht, hdt⟩ := List.mem_iff_getElem.mp hmem
    have ht_len : t < Q₁.length := by rwa [Walk.length_darts] at ht
    have hfst : Q₁.getVert t = u j := by
      have h1 := congrArg (fun d : G.Dart ↦ d.fst) (Q₁.darts_getElem_eq_getVert t ht)
      rw [hdt] at h1
      exact h1.symm
    have hinj_t := hQ₁_path.getVert_injOn (Set.mem_ofPred.mpr ht_len.le) (Set.mem_ofPred.mpr le_rfl)
      (hfst.trans Q₁.getVert_length.symm)
    omega
  have hdj_D : dj ∈ D.darts := by
    rw [← hR_eq, Walk.darts_append, List.mem_append] at hdj_R
    exact hdj_R.resolve_left hdj_not_Q₁
  have hD_not_nil : ¬ D.Nil := by
    intro hnil
    rw [Walk.darts_eq_nil.mpr hnil] at hdj_D
    exact List.not_mem_nil hdj_D
  have hDsnd : D.snd = w j :=
    hD_path.dropLast.snd_eq_of_mem_darts hdj_D rfl
  let Q₂ : G.Walk (w j) (u i) := D.tail.copy hDsnd rfl
  -- `R i` decomposes into vertex-disjoint paths `Q₁` and `Q₂`, which we reconnect via `w i ~ w j`.
  have hsupp_split : (R i).support = Q₁.support ++ Q₂.support := by
    rw [← hR_eq, Walk.support_append, ← Walk.support_tail_of_not_nil D hD_not_nil]
    simp [Q₂]
  have hnd_split : (Q₁.support ++ Q₂.support).Nodup := hsupp_split ▸ (hR_path i).support_nodup
  let Rnew : G.Walk (u j) (u i) := Q₁.reverse.append (Walk.cons hadj_ab Q₂)
  have hRnew_supp : Rnew.support = Q₁.reverse.support ++ Q₂.support := by
    simp [Rnew, Walk.support_append]
  have hRnew_path : Rnew.IsPath := by
    rw [Walk.isPath_def, hRnew_supp, List.nodup_append']
    rw [List.nodup_append'] at hnd_split
    refine ⟨hQ₁_path.reverse.support_nodup, hnd_split.2.1, fun v hv₁ hv₂ ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hv₁
    exact hnd_split.2.2 hv₁ hv₂
  have hRnew_mem : ∀ v : V, v ∈ Rnew.support ↔ v ∈ c.support := by
    intro v
    rw [hRnew_supp, List.mem_append, Walk.support_reverse, List.mem_reverse, ← List.mem_append,
      ← hsupp_split, hR_supp i v]
  -- Close up `P i`, `P j`, and `Rnew` into a strictly longer cycle through `x` and `U`.
  have hcyc' : (((P j).append Rnew).append (P i).reverse).IsCycle := by
    refine (hP i).isCycle_append_append_reverse (hP j) hRnew_path (hinj.ne hij) (hdisj hij)
      (fun v hvP hvR ↦ ?_) (fun v hvP hvR ↦ ?_)
    · by_contra hne
      exact hint i v hvP hne (List.mem_toFinset.mpr ((hRnew_mem v).mp hvR))
    · by_contra hne
      exact hint j v hvP hne (List.mem_toFinset.mpr ((hRnew_mem v).mp hvR))
  refine ⟨x, ((P j).append Rnew).append (P i).reverse, hcyc',
    hlonger _ hcyc' (Walk.start_mem_support _) fun v hv ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
  exact .inl (.inr ((hRnew_mem v).mpr hv))

/-- **Chvátal–Erdős Hamiltonian cycle theorem**: if a simple graph `G` on `3 ≤ Fintype.card V`
vertices is `k`-vertex-connected and satisfies `G.indepNum ≤ k`, then `G` is Hamiltonian. -/
theorem chvatal_erdos_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected k) (hn : 3 ≤ Fintype.card V)
    (hβ : G.indepNum ≤ k) : G.IsHamiltonian := by
  rcases k with _ | _ | k'
  · -- `k = 0`: impossible since any singleton vertex is an independent set of size `1`.
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
    have hle := hind.card_le_indepNum
    simp only [card_singleton] at hle
    omega
  · -- `k = 1`: `G.indepNum ≤ 1` forces every two distinct vertices to be adjacent, so `G = ⊤`.
    have htop : G = ⊤ := by
      ext u v
      simp only [top_adj]
      refine ⟨Adj.ne, fun huv ↦ ?_⟩
      by_contra hnot
      have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hnot
        · exact fun h ↦ hnot h.symm
        · exact (hab rfl).elim
      have hle := hind.card_le_indepNum
      rw [card_pair huv] at hle
      omega
    rw [htop]
    exact isHamiltonian_top hn
  · -- `2 ≤ k`: start from any cycle and iteratively extend until length reaches `Fintype.card V`.
    let k := k' + 2
    have hk : 2 ≤ k := by omega
    obtain ⟨r₀, c₀, hc₀, -⟩ := hconn.exists_isCycle_forall_mem_support hk (S := ∅) (by simp)
    suffices ∀ (d : ℕ) (r : V) (c : G.Walk r r), c.IsCycle → Fintype.card V - c.length ≤ d →
        G.IsHamiltonian from
      this (Fintype.card V - c₀.length) r₀ c₀ hc₀ le_rfl
    intro d
    induction d with
    | zero =>
      intro r c hc hd
      have hle := length_le_card_of_isCycle hc
      have hlen : c.length = Fintype.card V := by omega
      exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen⟩).isHamiltonian
    | succ d ih =>
      intro r c hc hd
      have hle := length_le_card_of_isCycle hc
      rcases hle.eq_or_lt with hlen | hlt
      · exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen⟩).isHamiltonian
      · obtain ⟨r', c', hc', hgt⟩ := exists_longer_cycle_of_lt_card hk hconn hβ hc hlt
        have hle' := length_le_card_of_isCycle hc'
        exact ih r' c' hc' (by omega)

private lemma isVertexConnected_apexCone {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected k) :
    (apexCone G).IsVertexConnected (k + 1 : ℕ) := by
  cases nonempty_fintype V
  classical
  rw [isVertexConnected_def]
  refine ⟨?_, fun a b ↦ ?_⟩
  · have hcard : k + 1 ≤ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hconn.add_one_le_natCard
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_option]
    exact_mod_cast (show (k + 1) + 1 ≤ Fintype.card V + 1 by omega)
  · rw [isVertexReachable_iff_exists_walk]
    intro s hs ha hb
    cases a with
    | none =>
      cases b with
      | none => exact ⟨.nil, by simp [ha]⟩
      | some y =>
        exact ⟨(show (apexCone G).Adj none (some y) from trivial).toWalk, by simp [ha, hb]⟩
    | some x =>
      cases b with
      | none =>
        exact ⟨(show (apexCone G).Adj (some x) none from trivial).toWalk, by simp [ha, hb]⟩
      | some y =>
        by_cases hnone : none ∈ s
        · let s' : Set V := Option.some ⁻¹' s
          have hsub : insert none (Option.some '' s') ⊆ s := by
            intro z hz
            rcases hz with rfl | ⟨w, hw, rfl⟩
            · exact hnone
            · exact hw
          have hnot : none ∉ Option.some '' s' := by simp
          have henc : s'.encard + 1 ≤ s.encard := by
            calc s'.encard + 1
              _ = (Option.some '' s').encard + 1 := by
                rw [(Option.some_injective V).encard_image]
              _ = (insert none (Option.some '' s')).encard :=
                (Set.encard_insert_of_notMem hnot).symm
              _ ≤ s.encard := Set.encard_le_encard hsub
          have hs'_fin : s'.Finite := Set.toFinite s'
          have hs'_lt : s'.encard < (k : ℕ∞) := by
            rw [hs'_fin.encard_eq_coe_toFinset_card] at henc ⊢
            have hlt : ((#hs'_fin.toFinset : ℕ∞) + 1) < ((k + 1 : ℕ) : ℕ∞) :=
              henc.trans_lt hs
            have hnat : #hs'_fin.toFinset + 1 < k + 1 := by exact_mod_cast hlt
            exact_mod_cast (show #hs'_fin.toFinset < k by omega)
          obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.mp (hconn.isVertexReachable x y)
            hs'_lt (by simpa [s'] using ha) (by simpa [s'] using hb)
          let φ : G →g apexCone G := ⟨Option.some, fun h ↦ h⟩
          refine ⟨q.map φ, ?_⟩
          intro z hz
          rw [Walk.support_map, List.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact hq w hw
        · let p : (apexCone G).Walk (some x) (some y) :=
            Walk.cons (show (apexCone G).Adj (some x) none from trivial)
              (Walk.cons (show (apexCone G).Adj none (some y) from trivial) .nil)
          refine ⟨p, ?_⟩
          intro z hz
          simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption

private lemma indepNum_apexCone_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hβ : G.indepNum ≤ k + 1) :
    (apexCone G).indepNum ≤ k + 1 := by
  cases nonempty_fintype V
  classical
  obtain ⟨S, hS⟩ := (apexCone G).exists_isNIndepSet_indepNum
  rw [← hS.card_eq]
  by_cases hnone : none ∈ S
  · have hsub : S ⊆ {none} := by
      intro z hz
      rw [mem_singleton]
      cases z with
      | none => rfl
      | some v =>
        exact (hS.isIndepSet hnone hz (by simp) trivial).elim
    exact (card_le_card hsub).trans (by simp)
  · let S' : Finset V := Finset.univ.filter fun v ↦ some v ∈ S
    have hmap : S'.map ⟨Option.some, Option.some_injective V⟩ = S := by
      ext z
      simp only [S', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun hz ↦ ?_⟩
      cases z with
      | none => exact (hnone hz).elim
      | some v => exact ⟨v, hz, rfl⟩
    have hind' : G.IsIndepSet (S' : Set V) := by
      intro u hu v hv huv hadj
      have huS : some u ∈ (S : Set (Option V)) := (mem_filter.mp hu).2
      have hvS : some v ∈ (S : Set (Option V)) := (mem_filter.mp hv).2
      exact hS.isIndepSet huS hvS (Option.some_injective V |>.ne huv) hadj
    calc #S = #S' := by rw [← hmap, card_map]
      _ ≤ G.indepNum := hind'.card_le_indepNum
      _ ≤ k + 1 := hβ

/-- **Chvátal–Erdős traceability theorem**: if a finite simple graph `G` is `k`-vertex-connected
and satisfies `G.indepNum ≤ k + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_hasHamiltonianPath {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hconn : G.IsVertexConnected k)
    (hβ : G.indepNum ≤ k + 1) : G.HasHamiltonianPath := by
  cases nonempty_fintype V
  have hcard1 : 1 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    omega
  rcases hcard1.eq_or_lt with h1 | h2
  · obtain ⟨v, -⟩ := Fintype.card_eq_one_iff.mp h1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    exact ⟨v, v, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · have hopt : 3 ≤ Fintype.card (Option V) := by
      rw [Fintype.card_option]
      omega
    have hH : (apexCone G).IsHamiltonian :=
      chvatal_erdos_isHamiltonian (isVertexConnected_apexCone hconn) hopt (indepNum_apexCone_le hβ)
    exact (hasHamiltonianPath_iff_apexCone_isHamiltonian h2).mpr hH

end ChvatalErdos

/-! ### Complete bipartite graph characterizations and invariants -/

section CompleteBipartiteHelpers

/-- If `G` is bipartite with covering parts `A` and `B` of sizes `r` and `s` and every vertex in
`A` is adjacent to every vertex in `B`, then `G` is isomorphic to
`completeBipartiteGraph (Fin r) (Fin s)`. -/
theorem iso_completeBipartiteGraph_of_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {r s : ℕ}
    (hBip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ) (hA : #A = r) (hB : #B = s)
    (hadj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s)) := by
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hBip.disjoint
  have hmem_B_of_not_A : ∀ v : V, v ∉ A → v ∈ B := by
    intro v hvA
    have hmem : v ∈ A ∪ B := hcov ▸ mem_univ v
    exact (mem_union.mp hmem).resolve_left hvA
  let eA : A ≃ Fin r := A.equivFinOfCardEq hA
  let eB : B ≃ Fin s := B.equivFinOfCardEq hB
  let e : V ≃ Fin r ⊕ Fin s :=
    { toFun := fun v ↦ if hv : v ∈ A then .inl (eA ⟨v, hv⟩) else .inr (eB ⟨v, hmem_B_of_not_A v hv⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).val) (fun j ↦ (eB.symm j).val)
      left_inv := fun v ↦ by
        dsimp only
        split_ifs with hv <;> simp
      right_inv := fun p ↦ by
        cases p with
        | inl i =>
          have hi : (eA.symm i).val ∈ A := (eA.symm i).2
          simp [hi]
        | inr j =>
          have hj : (eB.symm j).val ∉ A := Finset.disjoint_right.mp hdisj (eB.symm j).2
          simp [hj] }
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  constructor
  · intro huv
    have hub := e.symm_apply_apply u
    have hvb := e.symm_apply_apply v
    cases hu : e u with
    | inl i =>
      cases hv : e v with
      | inl i' =>
        rw [hu, hv] at huv
        simp at huv
      | inr j =>
        rw [hu] at hub
        rw [hv] at hvb
        exact hub ▸ hvb ▸ hadj _ (eA.symm i).2 _ (eB.symm j).2
    | inr j =>
      cases hv : e v with
      | inl i =>
        rw [hu] at hub
        rw [hv] at hvb
        exact hub ▸ hvb ▸ (hadj _ (eA.symm i).2 _ (eB.symm j).2).symm
      | inr j' =>
        rw [hu, hv] at huv
        simp at huv
  · intro huv
    rcases hBip.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have huA' : u ∈ A := mem_coe.mp huA
      have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
      simp [e, huA', hv_notA]
    · have hu_notA : u ∉ A := Finset.disjoint_right.mp hdisj huB
      have hvA' : v ∈ A := mem_coe.mp hvA
      simp [e, hu_notA, hvA']

/-- If `G` is bipartite with covering parts `A` and `B` of sizes `r` and `s` and every vertex in
`A` has degree `s`, then `G` is isomorphic to `completeBipartiteGraph (Fin r) (Fin s)`. -/
theorem iso_completeBipartiteGraph_of_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ}
    (hBip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ) (hA : #A = r) (hB : #B = s)
    (hdeg : ∀ x ∈ A, G.degree x = s) :
    Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s)) := by
  refine iso_completeBipartiteGraph_of_isBipartiteWith hBip hcov hA hB fun x hx y hy ↦ ?_
  have hsub : G.neighborFinset x ⊆ B := isBipartiteWith_neighborFinset_subset hBip hx
  have hcard : #B ≤ #(G.neighborFinset x) := by
    rw [card_neighborFinset_eq_degree, hdeg x hx, hB]
  have heq : G.neighborFinset x = B := eq_of_subset_of_card_le hsub hcard
  exact (G.mem_neighborFinset x y).mp (heq ▸ hy)

/-- If `G` is isomorphic to `completeBipartiteGraph (Fin r) (Fin s)`, then `V` admits a covering
bipartition `(A, B)` of sizes `r` and `s` that is complete between `A` and `B`, with constant part
degrees `s` on `A` and `r` on `B`. -/
theorem exists_isBipartiteWith_of_iso_completeBipartiteGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ}
    (hiso : Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s))) :
    ∃ A B : Finset V,
      G.IsBipartiteWith (A : Set V) (B : Set V) ∧
        A ∪ B = Finset.univ ∧
        #A = r ∧
        #B = s ∧
        (∀ x ∈ A, ∀ y ∈ B, G.Adj x y) ∧
        (∀ x ∈ A, G.degree x = s) ∧
        (∀ y ∈ B, G.degree y = r) := by
  obtain ⟨e⟩ := hiso
  let A : Finset V := Finset.univ.image fun i : Fin r ↦ e.symm (.inl i)
  let B : Finset V := Finset.univ.image fun j : Fin s ↦ e.symm (.inr j)
  have hdisj : Disjoint (A : Set V) (B : Set V) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i, -, rfl⟩ := mem_image.mp hvA
    obtain ⟨j, -, heq⟩ := mem_image.mp hvB
    exact Sum.inl_ne_inr (e.symm.injective heq.symm)
  have hBip : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨hdisj, fun u v huv ↦ ?_⟩
    have hadj : (completeBipartiteGraph (Fin r) (Fin s)).Adj (e u) (e v) := e.map_rel_iff.mpr huv
    cases hu : e u with
    | inl i =>
      cases hv : e v with
      | inl i' => rw [hu, hv] at hadj; simp at hadj
      | inr j =>
        left
        refine ⟨?_, ?_⟩
        · exact mem_coe.mpr (mem_image.mpr ⟨i, mem_univ i, by simp [← hu]⟩)
        · exact mem_coe.mpr (mem_image.mpr ⟨j, mem_univ j, by simp [← hv]⟩)
    | inr j =>
      cases hv : e v with
      | inl i =>
        right
        refine ⟨?_, ?_⟩
        · exact mem_coe.mpr (mem_image.mpr ⟨j, mem_univ j, by simp [← hu]⟩)
        · exact mem_coe.mpr (mem_image.mpr ⟨i, mem_univ i, by simp [← hv]⟩)
      | inr j' => rw [hu, hv] at hadj; simp at hadj
  have hcov : A ∪ B = Finset.univ := by
    ext v
    simp only [mem_union, mem_univ, iff_true]
    cases hv : e v with
    | inl i => exact .inl (mem_image.mpr ⟨i, mem_univ i, by simp [← hv]⟩)
    | inr j => exact .inr (mem_image.mpr ⟨j, mem_univ j, by simp [← hv]⟩)
  have hA : #A = r := by
    dsimp only [A]
    rw [card_image_of_injective _ (fun _ _ h ↦ Sum.inl_injective (e.symm.injective h)), card_univ,
      Fintype.card_fin]
  have hB : #B = s := by
    dsimp only [B]
    rw [card_image_of_injective _ (fun _ _ h ↦ Sum.inr_injective (e.symm.injective h)), card_univ,
      Fintype.card_fin]
  have hadj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    exact e.map_rel_iff.mp (by simp)
  have hdegA : ∀ x ∈ A, G.degree x = s := by
    intro x hx
    have hsub : G.neighborFinset x ⊆ B := isBipartiteWith_neighborFinset_subset hBip hx
    have hsup : B ⊆ G.neighborFinset x :=
      fun y hy ↦ (G.mem_neighborFinset x y).mpr (hadj x hx y hy)
    rw [← card_neighborFinset_eq_degree, Subset.antisymm hsub hsup, hB]
  have hdegB : ∀ y ∈ B, G.degree y = r := by
    intro y hy
    have hsub : G.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset' hBip hy
    have hsup : A ⊆ G.neighborFinset y :=
      fun x hx ↦ (G.mem_neighborFinset y x).mpr (hadj x hx y hy).symm
    rw [← card_neighborFinset_eq_degree, Subset.antisymm hsub hsup, hA]
  exact ⟨A, B, hBip, hcov, hA, hB, hadj, hdegA, hdegB⟩

/-- Order, edge count, minimum degree, maximum degree, and independence number of a graph
isomorphic to `completeBipartiteGraph (Fin r) (Fin s)` with `0 < r` and `0 < s`. -/
theorem invariants_of_iso_completeBipartiteGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hiso : Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s))) :
    Fintype.card V = r + s ∧
      #G.edgeFinset = r * s ∧
      G.minDegree = min r s ∧
      G.maxDegree = max r s ∧
      G.indepNum = max r s := by
  classical
  obtain ⟨A, B, hBip, hcov, hA, hB, hadj, hdegA, hdegB⟩ :=
    exists_isBipartiteWith_of_iso_completeBipartiteGraph hiso
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hBip.disjoint
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (hA ▸ hr)
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (hB ▸ hs)
  have hne : Nonempty V := ⟨x₀⟩
  have hcard : Fintype.card V = r + s := by
    rw [← card_univ, ← hcov, card_union_of_disjoint hdisj, hA, hB]
  have hedges : #G.edgeFinset = r * s := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hBip, sum_congr rfl hdegA, sum_const, hA,
      smul_eq_mul]
  have hmin : G.minDegree = min r s := by
    refine le_antisymm ?_ ?_
    · exact le_min (hdegB y₀ hy₀ ▸ G.minDegree_le_degree y₀)
        (hdegA x₀ hx₀ ▸ G.minDegree_le_degree x₀)
    · refine G.le_minDegree_of_forall_le_degree _ fun v ↦ ?_
      have hv : v ∈ A ∪ B := hcov ▸ mem_univ v
      rcases mem_union.mp hv with hvA | hvB
      · rw [hdegA v hvA]; exact min_le_right r s
      · rw [hdegB v hvB]; exact min_le_left r s
  have hmax : G.maxDegree = max r s := by
    refine le_antisymm ?_ ?_
    · refine G.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
      have hv : v ∈ A ∪ B := hcov ▸ mem_univ v
      rcases mem_union.mp hv with hvA | hvB
      · rw [hdegA v hvA]; exact le_max_right r s
      · rw [hdegB v hvB]; exact le_max_left r s
    · exact max_le (hdegB y₀ hy₀ ▸ G.degree_le_maxDegree y₀)
        (hdegA x₀ hx₀ ▸ G.degree_le_maxDegree x₀)
  have hindA : G.IsIndepSet (A : Set V) := by
    intro u hu v hv _ huv
    exact Finset.disjoint_left.mp hdisj hv (hBip.mem_of_mem_adj hu huv)
  have hindB : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ huv
    exact Finset.disjoint_right.mp hdisj hu (hBip.mem_of_mem_adj' hv huv)
  have hβ : G.indepNum = max r s := by
    refine le_antisymm ?_ (max_le (hA ▸ hindA.card_le_indepNum) (hB ▸ hindB.card_le_indepNum))
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_cases hSB : S ⊆ B
    · exact (card_le_card hSB).trans (hB ▸ le_max_right r s)
    · obtain ⟨x, hxS, hxnotB⟩ := not_subset.mp hSB
      have hxA : x ∈ A := (mem_union.mp (hcov ▸ mem_univ x)).resolve_right hxnotB
      have hSA : S ⊆ A := by
        intro y hyS
        rcases mem_union.mp (hcov ▸ mem_univ y) with hyA | hyB
        · exact hyA
        · have hadj_xy : G.Adj x y := hadj x hxA y hyB
          exact (hS.isIndepSet hxS hyS hadj_xy.ne hadj_xy).elim
      exact (card_le_card hSA).trans (hA ▸ le_max_left r s)
  exact ⟨hcard, hedges, hmin, hmax, hβ⟩

end CompleteBipartiteHelpers

/-! ### Moon–Moser theorem for balanced bipartite graphs and `n = 1` counterexample -/

section MoonMoser

private lemma fin_sub_eq_one_parity {n : ℕ} {u v : Fin (2 * n)}
    (h : (u - v).val = 1) : u.val % 2 ≠ v.val % 2 := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases hle : v.val ≤ u.val
  · rw [Fin.sub_val_of_le hle] at h
    omega
  · rw [Fin.sub_def] at h
    dsimp only at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma isHamiltonian_completeBipartiteGraph_same {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsHamiltonian := by
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  let f : Fin (2 * n) → Fin n ⊕ Fin n := fun k ↦
    if k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨k.val / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp only [f, hi, hj, ↓reduceIte] at hij
    · have hi2 := congrArg Fin.val (Sum.inl.inj hij)
      dsimp only at hi2
      exact Fin.ext (by omega)
    · nomatch hij
    · nomatch hij
    · have hi2 := congrArg Fin.val (Sum.inr.inj hij)
      dsimp only at hi2
      exact Fin.ext (by omega)
  refine ⟨⟨⟨f, fun {i j} hadj ↦ ?_⟩, hfinj⟩⟩
  rw [cycleGraph_adj'] at hadj
  have hpar : i.val % 2 ≠ j.val % 2 :=
    hadj.elim fin_sub_eq_one_parity fun h ↦ (fin_sub_eq_one_parity h).symm
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · exact (hpar (hi.trans hj.symm)).elim
  · simp [f, hi, hj]
  · simp [f, hi, hj]
  · omega

private lemma edges_subset_of_notMem_sup_edge {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : (G ⊔ SimpleGraph.edge u v).Walk a b) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | h w z =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hwz | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact hwz
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep
      exact (he hep).elim

private lemma isHamiltonian_or_exists_walk_of_sup_edge_bipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {u v : V} (hn : 3 ≤ Fintype.card V)
    (hH : (G ⊔ SimpleGraph.edge u v).IsHamiltonian) :
    G.IsHamiltonian ∨ ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨a, c, hc⟩ := hH (by omega)
  by_cases he : s(u, v) ∈ c.edges
  · right
    have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem
    have he' : s(v, u) ∈ c'.edges := by
      rw [Sym2.eq_swap]
      exact (c.rotate_edges v hv_mem).mem_iff.mpr he
    rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
      hsnd | hpen
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
      have hnotmem : s(u, v) ∉ c'.tail.edges :=
        (show s(u, v) = s(v, c'.snd) by rw [← hsnd, Sym2.eq_swap]) ▸ hnd.1
      let p₀ : (G ⊔ SimpleGraph.edge u v).Walk u v := c'.tail.copy hsnd.symm rfl
      have htr := edges_subset_of_notMem_sup_edge p₀ (by rwa [Walk.edges_copy])
      exact ⟨p₀.transfer G htr, (hc'.isHamiltonian_tail.copy hsnd.symm rfl).transfer htr⟩
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
        List.nodup_concat] at hnd
      have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
        (show s(u, v) = s(c'.penultimate, v) by rw [← hpen]) ▸ hnd.1
      let p₀ : (G ⊔ SimpleGraph.edge u v).Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
      have htr := edges_subset_of_notMem_sup_edge p₀
        (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
      exact ⟨p₀.transfer G htr,
        (hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl).transfer htr⟩
  · exact .inl ((hc.transfer (edges_subset_of_notMem_sup_edge c he)).isHamiltonian)

private lemma isHamiltonian_of_sup_edge_isBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {n : ℕ} (hn : 2 ≤ n)
    (hBip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ) (hA : #A = n) (hB : #B = n)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hdeg : n + 1 ≤ G.degree x + G.degree y)
    (hH : (G ⊔ SimpleGraph.edge x y).IsHamiltonian) : G.IsHamiltonian := by
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hBip.disjoint
  have hcardV : Fintype.card V = 2 * n := by
    rw [← card_univ, ← hcov, card_union_of_disjoint hdisj, hA, hB]
    omega
  rcases isHamiltonian_or_exists_walk_of_sup_edge_bipartite (by omega) hH with hG | ⟨p, hp⟩
  · exact hG
  · have hpath : p.IsPath := hp.isPath
    have hlen : p.length = 2 * n - 1 := by rw [hp.length_eq, hcardV]
    -- Along `p : G.Walk x y`, even-index vertices lie in `A` and odd-index vertices lie in `B`.
    have hpar : ∀ k ≤ p.length, (k % 2 = 0 → p.getVert k ∈ A) ∧ (k % 2 = 1 → p.getVert k ∈ B) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [hx]
      | succ k ih =>
        intro hk
        obtain ⟨ihA, ihB⟩ := ih (by omega)
        have hadj_step : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
        refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
        · have hk1 : k % 2 = 1 := by omega
          exact hBip.mem_of_mem_adj' (ihB hk1) hadj_step.symm
        · have hk0 : k % 2 = 0 := by omega
          exact hBip.mem_of_mem_adj (ihA hk0) hadj_step
    let Sx : Finset (Fin n) := Finset.univ.filter fun i ↦ G.Adj x (p.getVert (2 * i.val + 1))
    let Sy : Finset (Fin n) := Finset.univ.filter fun i ↦ G.Adj (p.getVert (2 * i.val)) y
    have hcardSx : G.degree x = #Sx := by
      rw [← card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun i _ ↦ p.getVert (2 * i.val + 1))
        (fun i hi ↦ (G.mem_neighborFinset x _).mpr (mem_filter.mp hi).2)
        (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
      · have h1 : 2 * i.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
        have h2 : 2 * j.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
        have heq := hpath.getVert_injOn h1 h2 hij
        exact Fin.ext (by omega)
      · rw [mem_neighborFinset] at hw
        have hwB : w ∈ B := hBip.mem_of_mem_adj hx hw
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
        have hk1 : k % 2 = 1 := by
          by_contra hk0
          have hev : k % 2 = 0 := by omega
          exact Finset.disjoint_left.mp hdisj ((hpar k hk).1 hev) hwB
        refine ⟨⟨k / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          have hk_eq : 2 * (k / 2) + 1 = k := by omega
          rwa [hk_eq]
        · dsimp only
          congr 1
          omega
    have hcardSy : G.degree y = #Sy := by
      rw [← card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun i _ ↦ p.getVert (2 * i.val))
        (fun i hi ↦ (G.mem_neighborFinset y _).mpr (mem_filter.mp hi).2.symm)
        (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
      · have h1 : 2 * i.val ∈ {k | k ≤ p.length} := by dsimp; omega
        have h2 : 2 * j.val ∈ {k | k ≤ p.length} := by dsimp; omega
        have heq := hpath.getVert_injOn h1 h2 hij
        exact Fin.ext (by omega)
      · rw [mem_neighborFinset] at hw
        have hwA : w ∈ A := hBip.mem_of_mem_adj' hy hw.symm
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
        have hk0 : k % 2 = 0 := by
          by_contra hk1
          have hod : k % 2 = 1 := by omega
          exact Finset.disjoint_left.mp hdisj hwA ((hpar k hk).2 hod)
        refine ⟨⟨k / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only
          have hk_eq : 2 * (k / 2) = k := by omega
          rw [hk_eq]
          exact hw.symm
        · dsimp only
          congr 1
          omega
    have hinter_pos : 0 < #(Sx ∩ Sy) := by
      have hunion : #(Sx ∪ Sy) ≤ n := (card_le_univ (Sx ∪ Sy)).trans_eq (Fintype.card_fin n)
      have hsum := card_union_add_card_inter Sx Sy
      omega
    obtain ⟨i, hiS⟩ := card_pos.mp hinter_pos
    rw [mem_inter, mem_filter, mem_filter] at hiS
    let m := 2 * i.val
    have hm_le : m ≤ p.length := by omega
    have hmp1_le : m + 1 ≤ p.length := by omega
    have hdisj_supp : (p.take m).support.Disjoint (p.drop (m + 1)).support := by
      have hnd := hpath.support_nodup
      rw [← List.take_append_drop (m + 1) p.support, List.nodup_append'] at hnd
      intro w hwP hwQ
      rw [Walk.support_take] at hwP
      rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hmp1_le] at hwQ
      exact hnd.2.2 hwP hwQ
    have hne_sym : s(x, p.getVert (m + 1)) ≠ s(y, p.getVert m) := fun hsym ↦ by
      rcases Sym2.eq_iff.mp hsym with ⟨hxy_eq, -⟩ | ⟨hx_eq, hy_eq⟩
      · exact Finset.disjoint_left.mp hdisj hx (hxy_eq ▸ hy)
      · have h0 := (hpath.getVert_eq_start_iff hm_le).mp hx_eq.symm
        have hl := (hpath.getVert_eq_end_iff hmp1_le).mp hy_eq
        omega
    let cyc : G.Walk x x := Walk.cons hiS.1.2
      ((p.drop (m + 1)).append (Walk.cons hiS.2.2.symm (p.take m).reverse))
    have hcyc : cyc.IsCycle :=
      (hpath.take m).isCycle_cons_append_cons_reverse (hpath.drop (m + 1)) hdisj_supp
        hiS.1.2 hiS.2.2.symm hne_sym
    have hcyc_len : cyc.length = Fintype.card V := by
      simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length]
      have hmin : m ⊓ p.length = m := Nat.min_eq_left hm_le
      omega
    exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩).isHamiltonian

/-- **Moon–Moser Hamiltonian bipartite theorem**: if `G` is a balanced bipartite graph with
covering parts `A` and `B` of size `n ≥ 2` such that `n + 1 ≤ G.degree x + G.degree y` for every
`x ∈ A` and `y ∈ B` with `¬ G.Adj x y`, then `G` is Hamiltonian. -/
theorem moon_moser_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {n : ℕ} (hn : 2 ≤ n)
    (hBip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcov : A ∪ B = Finset.univ) (hA : #A = n) (hB : #B = n)
    (hdeg : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y → n + 1 ≤ G.degree x + G.degree y) :
    G.IsHamiltonian := by
  let N : ℕ := (Set.univ : Set (Sym2 V)).ncard
  have hdeg_ncard : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y →
      n + 1 ≤ (G.neighborSet x).ncard + (G.neighborSet y).ncard := by
    intro x hx y hy hxy
    rw [ncard_neighborSet, ncard_neighborSet]
    exact hdeg x hx y hy hxy
  suffices ∀ (d : ℕ) (H : SimpleGraph V),
      H.IsBipartiteWith (A : Set V) (B : Set V) →
      (∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y →
        n + 1 ≤ (H.neighborSet x).ncard + (H.neighborSet y).ncard) →
      N - H.edgeSet.ncard ≤ d → H.IsHamiltonian from
    this (N - G.edgeSet.ncard) G hBip hdeg_ncard le_rfl
  intro d
  induction d with
  | zero =>
    intro H hHBip _ hd
    by_cases hnot : ∃ x ∈ A, ∃ y ∈ B, ¬ H.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnot
      let H' : SimpleGraph V := H ⊔ SimpleGraph.edge x y
      have hne_xy : x ≠ y :=
        ne_of_mem_of_not_mem hx (Finset.disjoint_right.mp (disjoint_coe.mp hHBip.disjoint) hy)
      have hssub : H.edgeSet ⊂ H'.edgeSet :=
        ⟨edgeSet_mono (le_sup_left : H ≤ H'),
          fun hsub ↦ hxy (@hsub s(x, y) (by simp [H', hne_xy]))⟩
      have hcard_lt : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hle' : H'.edgeSet.ncard ≤ N :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      omega
    · push Not at hnot
      obtain ⟨e⟩ := iso_completeBipartiteGraph_of_isBipartiteWith hHBip hcov hA hB hnot
      exact isHamiltonian_of_iso e (isHamiltonian_completeBipartiteGraph_same hn)
  | succ d ih =>
    intro H hHBip hHdeg hd
    by_cases hnot : ∃ x ∈ A, ∃ y ∈ B, ¬ H.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hnot
      let H' : SimpleGraph V := H ⊔ SimpleGraph.edge x y
      have hH'Bip : H'.IsBipartiteWith (A : Set V) (B : Set V) := by
        refine ⟨hHBip.disjoint, fun u v huv ↦ ?_⟩
        rw [sup_adj, edge_adj] at huv
        rcases huv with huvH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · exact hHBip.mem_of_adj huvH
        · exact .inl ⟨hx, hy⟩
        · exact .inr ⟨hy, hx⟩
      have hne_xy : x ≠ y :=
        ne_of_mem_of_not_mem hx (Finset.disjoint_right.mp (disjoint_coe.mp hHBip.disjoint) hy)
      have hssub : H.edgeSet ⊂ H'.edgeSet :=
        ⟨edgeSet_mono (le_sup_left : H ≤ H'),
          fun hsub ↦ hxy (@hsub s(x, y) (by simp [H', hne_xy]))⟩
      have hcard_lt : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hle' : H'.edgeSet.ncard ≤ N :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have hH'deg : ∀ u ∈ A, ∀ v ∈ B, ¬ H'.Adj u v →
          n + 1 ≤ (H'.neighborSet u).ncard + (H'.neighborSet v).ncard := by
        intro u hu v hv huv'
        have huvH : ¬ H.Adj u v := fun h ↦ huv' ((le_sup_left : H ≤ H') h)
        have hdu : (H.neighborSet u).ncard ≤ (H'.neighborSet u).ncard :=
          Set.ncard_le_ncard (neighborSet_mono (le_sup_left : H ≤ H') u) (Set.toFinite _)
        have hdv : (H.neighborSet v).ncard ≤ (H'.neighborSet v).ncard :=
          Set.ncard_le_ncard (neighborSet_mono (le_sup_left : H ≤ H') v) (Set.toFinite _)
        have hsum := hHdeg u hu v hv huvH
        omega
      have hH'Ham : H'.IsHamiltonian := ih H' hH'Bip hH'deg (by omega)
      classical
      have hxy_deg : n + 1 ≤ H.degree x + H.degree y := by
        rw [← ncard_neighborSet, ← ncard_neighborSet]
        exact hHdeg x hx y hy hxy
      exact isHamiltonian_of_sup_edge_isBipartiteWith hn hHBip hcov hA hB hx hy hxy_deg hH'Ham
    · push Not at hnot
      obtain ⟨e⟩ := iso_completeBipartiteGraph_of_isBipartiteWith hHBip hcov hA hB hnot
      exact isHamiltonian_of_iso e (isHamiltonian_completeBipartiteGraph_same hn)

/-- Explicit counterexample at `n = 1` showing that `K_2` (`⊤` on `Fin 2`, i.e., `K_{1, 1}`) has a
balanced bipartition `({0}, {1})` of part size `1` and vacuously satisfies the non-adjacent
cross-part degree-sum condition `1 + 1 ≤ G.degree x + G.degree y`, yet is not Hamiltonian. -/
theorem moon_moser_counterexample_n_eq_one :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Finset (Fin 2) := {0}
    let B : Finset (Fin 2) := {1}
    G.IsBipartiteWith (A : Set (Fin 2)) (B : Set (Fin 2)) ∧
      A ∪ B = Finset.univ ∧
      #A = 1 ∧
      #B = 1 ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y → 1 + 1 ≤ G.degree x + G.degree y) ∧
      ¬ G.IsHamiltonian := by
  refine ⟨⟨by simp, fun u v huv ↦ ?_⟩, by decide, by simp, by simp, by decide,
    not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2)⟩
  fin_cases u <;> fin_cases v <;> simp_all

end MoonMoser

/-! ### Cycle-to-path and minimum-degree traceability helpers -/

section TraceabilityHelpers

/-- If a connected finite graph `G` contains a cycle `c` of length at least `Fintype.card V - 1`,
then `G` has a Hamiltonian path. -/
theorem hasHamiltonianPath_of_isConnected_of_cycle_length_ge {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected) {r : V} {c : G.Walk r r}
    (hc : c.IsCycle) (hlen : Fintype.card V - 1 ≤ c.length) : G.HasHamiltonianPath := by
  have hle : c.length ≤ Fintype.card V := length_le_card_of_isCycle hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  rcases (show c.length = Fintype.card V ∨ c.length = Fintype.card V - 1 by omega) with
    heq | hsub1
  · exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, heq⟩).isHamiltonian
      |>.hasHamiltonianPath
  · let U : Finset V := c.support.toFinset
    have hcardU : #U = Fintype.card V - 1 := by
      rw [card_toFinset_support_of_isCycle hc, hsub1]
    have hU_lt : #U < #(Finset.univ : Finset V) := by
      rw [hcardU, card_univ]
      omega
    obtain ⟨x, -, hxU⟩ := exists_mem_notMem_of_card_lt_card hU_lt
    have hx_not_supp : x ∉ c.support := by simpa [U] using hxU
    have huniv : insert x U = Finset.univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_insert_of_notMem hxU, hcardU, card_univ]
      omega
    obtain ⟨q₀⟩ := hconn.preconnected x r
    let q : G.Walk x r := q₀.bypass
    cases q with
    | nil => exact (hx_not_supp c.start_mem_support).elim
    | @cons _ v _ hadj _ =>
      have hv_ne_x : v ≠ x := hadj.ne.symm
      have hv_mem : v ∈ c.support := by
        have hv_ins : v ∈ insert x U := huniv ▸ mem_univ v
        exact List.mem_toFinset.mp ((mem_insert.mp hv_ins).resolve_left hv_ne_x)
      let c' := c.rotate v hv_mem
      have hc' : c'.IsCycle := hc.rotate hv_mem
      let p : G.Walk x c'.snd := Walk.cons hadj c'.tail.reverse
      have hp_path : p.IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨hc'.isPath_tail.reverse, fun hx_tail ↦ hx_not_supp ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hx_tail
        have hx_c' : x ∈ c'.support :=
          List.mem_of_mem_tail (Walk.support_tail_of_not_nil c' hc'.not_nil ▸ hx_tail)
        exact (c.mem_support_rotate_iff v hv_mem).mp hx_c'
      have hp_len : p.length = Fintype.card V - 1 := by
        rw [Walk.length_cons, Walk.length_reverse, Walk.length_tail_add_one hc'.not_nil,
          Walk.length_rotate, hsub1]
      exact ⟨x, c'.snd, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

/-- **Dirac's minimum-degree path criterion**: if `1 ≤ Fintype.card V` and
`Fintype.card V - 1 ≤ 2 * G.minDegree`, then `G` has a Hamiltonian path. -/
theorem hasHamiltonianPath_of_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hdeg : Fintype.card V - 1 ≤ 2 * G.minDegree) : G.HasHamiltonianPath :=
  exists_isHamiltonian_walk_of_ore hn fun u v _ _ ↦ by
    have hu := G.minDegree_le_degree u
    have hv := G.minDegree_le_degree v
    omega

end TraceabilityHelpers

end Papers.arxiv_2409_02593
