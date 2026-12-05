module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v1), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18815.GraphDecomp
public import Papers.arxiv_2405_18815.SahAnalytic

/-!
# Sah–Sawhney–Stoner–Zhao Lower Bounds for $P_G(\lambda)$ and $i(G)$

Formalizes the general vertex-degree lower bound on the hard-core partition function
$P_G(\lambda)$ and its unweighted specialization $i(G)$ in `arXiv:2405.18815v1`, together with
full equality characterization: equality holds if and only if $G$ is a disjoint union of cliques.

## Main declarations

- **Complete-graph evaluation**: `aeval_independencePolynomial_top`.
- **Weighted lower bound ($\lambda > 0$)**: `sah_lower_general_le`, `sah_lower_general_eq_iff`,
  `sah_lower_general`, `sah_lower_general_prod_degree`, `sah_lower_general_prod_degree_eq_iff`.
- **Unweighted lower bound ($\lambda = 1$)**: `sah_lower_le`, `sah_lower_eq_iff`, `sah_lower`,
  `sah_lower_prod_degree`, `sah_lower_prod_degree_eq_iff`.

## Source correspondence

- `main.tex:461-467`: Theorem `thm:sah-lower` giving
  $i(G) \ge \prod_{v \in V(G)} (d_v + 2)^{1 / (d_v + 1)}$ with equality iff $G$ is a disjoint
  union of cliques.
- `main.tex:476-484`: Theorem `thm:sah-lower-general` giving
  $P_G(\lambda) \ge \prod_{v \in V(G)} ((d_v + 1)\lambda + 1)^{1 / (d_v + 1)}$ for $\lambda > 0$
  with equality iff $G$ is a disjoint union of cliques.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Complete-Graph Independence Polynomial and Helper Lemmas -/

section Helpers

/-- Evaluating `SimpleGraph.independencePolynomial` on a complete graph `⊤` gives `|V| * lam + 1`.
-/
lemma aeval_independencePolynomial_top {V : Type*} [Fintype V] (lam : ℝ) :
    Polynomial.aeval lam (⊤ : SimpleGraph V).independencePolynomial =
      (Fintype.card V : ℝ) * lam + 1 := by
  classical
  rw [aeval_independencePolynomial_eq_sum_indepFinsets]
  have hsub : (⊤ : SimpleGraph V).indepFinsets =
      insert ∅ ((Finset.univ : Finset V).image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hI
      by_cases h0 : I = ∅
      · exact Or.inl h0
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        refine Or.inr ⟨v, ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        exact ⟨fun h ↦ h ▸ hv, fun hw ↦ by_contra fun hne ↦ hI hw hv hne hne⟩
    · rintro (rfl | ⟨v, rfl⟩)
      · simp
      · simp [IsIndepSet]
  rw [hsub, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  simp [add_comm]

private lemma prod_lt_prod_of_pos {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i₀, hi₀, hlt₀⟩ := hlt
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hf i (Finset.erase_subset i₀ s hi)
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf i (Finset.erase_subset i₀ s hi)).le)
      fun i hi ↦ hle i (Finset.erase_subset i₀ s hi)
  exact (mul_lt_mul_of_pos_right hlt₀ hrest_pos).trans_le
    (mul_le_mul_of_nonneg_left hrest_le ((hf i₀ hi₀).le.trans hlt₀.le))

private lemma prod_eq_prod_imp_forall_eq {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, g i = ∏ i ∈ s, f i) :
    ∀ i ∈ s, g i = f i := by
  intro i hi
  by_contra hne
  exact (prod_lt_prod_of_pos s hf hle ⟨i, hi, lt_of_le_of_ne (hle i hi) (Ne.symm hne)⟩).ne
    heq.symm

private lemma walk_lift_toSimpleGraph {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    ∀ {u v : V}, G.Walk u v → ∀ (hu : u ∈ C) (hv : v ∈ C),
      C.toSimpleGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro u v p
  induction p with
  | nil =>
    intro _ _
    exact Reachable.refl _
  | @cons x y z hadj q ih =>
    intro hx hz
    have hy : y ∈ C := C.mem_supp_of_adj_mem_supp hx hadj
    exact (Adj.reachable ((C.toSimpleGraph_adj hx hy).mpr hadj)).trans (ih hy hz)

private lemma toSimpleGraph_connected {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) : C.toSimpleGraph.Connected := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  have : Nonempty C := ⟨⟨u₀, hu₀⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach : G.Reachable x.1 y.1 := by
    rw [← ConnectedComponent.eq]
    have hx : G.connectedComponentMk x.1 = C := x.2
    have hy : G.connectedComponentMk y.1 = C := y.2
    exact hx.trans hy.symm
  obtain ⟨p⟩ := hreach
  exact walk_lift_toSimpleGraph C p x.2 y.2

private lemma isDisjointUnionOfCliques_top {V : Type*} :
    IsDisjointUnionOfCliques (⊤ : SimpleGraph V) := by
  rw [isDisjointUnionOfCliques_iff]
  intro C x _ y _ hne
  exact hne

private lemma eq_top_of_connected_isDisjointUnionOfCliques {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hclq : IsDisjointUnionOfCliques G) : G = ⊤ := by
  rw [isDisjointUnionOfCliques_iff] at hclq
  ext u v
  refine ⟨fun h ↦ G.ne_of_adj h, fun hne ↦ ?_⟩
  let C := G.connectedComponentMk u
  have hu : u ∈ C := ConnectedComponent.connectedComponentMk_mem
  have hv : v ∈ C := by
    change G.connectedComponentMk v = G.connectedComponentMk u
    rw [ConnectedComponent.eq]
    exact hconn.preconnected v u
  exact hclq C hu hv hne

private lemma aeval_eq_sahLowerProd_of_isDisjointUnionOfCliques {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hclq : IsDisjointUnionOfCliques G) {lam : ℝ} (hlam : 0 ≤ lam) :
    Polynomial.aeval lam G.independencePolynomial = sahLowerProd G lam := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have htop := isDisjointUnionOfCliques_iff_toSimpleGraph_eq_top.mp hclq
  rw [aeval_independencePolynomial_eq_prod_connectedComponent,
    sahLowerProd_eq_prod_connectedComponent]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have : Nonempty C := ⟨⟨x, hx⟩⟩
  rw [htop C, aeval_independencePolynomial_top, sahLowerProd_top hlam]

end Helpers

/-! ### 2. Connected-Component and Vertex-Deletion Induction -/

section Induction

private lemma sahLowerProd_eq_sahPhi_prod {U : Type*} [Fintype U] (G : SimpleGraph U) (lam : ℝ) :
    sahLowerProd G lam =
      ∏ u : U, sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1) := by
  rw [sahLowerProd_def]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [sahPhi_def, add_comm 1]

private lemma sahLowerProd_deleteVertex_eq {U : Type*} [Fintype U] (G : SimpleGraph U) (w : U)
    [Fintype {x : U // x ≠ w}]
    [DecidablePred fun x : U ↦ x ∉ G.closedNeighborSet w]
    [DecidablePred fun x : U ↦ G.Adj w x] (lam : ℝ) :
    sahLowerProd (G.deleteVertex w) lam =
      (∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
          sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1)) *
        (∏ v ∈ Finset.univ.filter (fun x : U ↦ G.Adj w x),
          sahPhi lam (Nat.card (G.neighborSet v) : ℝ)) := by
  classical
  rw [sahLowerProd_eq_sahPhi_prod,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset {x : U // x ≠ w})
      (fun x ↦ G.Adj w x.1), mul_comm]
  congr 1
  · refine Finset.prod_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_closedNeighborSet, not_or]
        at hx ⊢
      exact ⟨x.2, hx⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_closedNeighborSet, not_or]
        at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
    · intro x hx
      have hnadj : ¬ G.Adj w x.1 := (Finset.mem_filter.mp hx).2
      rw [deleteVertex_neighborSet_card]
      simp [hnadj]
  · refine Finset.prod_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro v hv
      have hadj : G.Adj w v := (Finset.mem_filter.mp hv).2
      exact ⟨⟨v, (G.ne_of_adj hadj).symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    · intro x hx
      have hadj : G.Adj w x.1 := (Finset.mem_filter.mp hx).2
      have hpos : 1 ≤ Nat.card (G.neighborSet x.1) := by
        have : Nonempty (G.neighborSet x.1) := ⟨⟨w, hadj.symm⟩⟩
        exact Nat.card_pos
      rw [deleteVertex_neighborSet_card]
      split_ifs
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]

private lemma sahLowerProd_split_vertex {U : Type*} [Fintype U] (G : SimpleGraph U) (w : U)
    [DecidablePred fun x : U ↦ x ∉ G.closedNeighborSet w]
    [DecidablePred fun x : U ↦ G.Adj w x] (lam : ℝ) :
    sahLowerProd G lam =
      (∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
          sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1)) *
        (sahPhi lam ((Nat.card (G.neighborSet w) : ℝ) + 1) *
          ∏ v ∈ Finset.univ.filter (fun x : U ↦ G.Adj w x),
            sahPhi lam ((Nat.card (G.neighborSet v) : ℝ) + 1)) := by
  classical
  rw [sahLowerProd_eq_sahPhi_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase w) (fun x ↦ G.Adj w x)]
  have hs : (Finset.univ.erase w).filter (fun x ↦ G.Adj w x) =
      Finset.univ.filter (fun x ↦ G.Adj w x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  have hcl : (Finset.univ.erase w).filter (fun x ↦ ¬ G.Adj w x) =
      Finset.univ.filter (fun x ↦ x ∉ G.closedNeighborSet w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, true_and,
      mem_closedNeighborSet, not_or]
  rw [hs, hcl]
  ring

private lemma prod_closedCompl_eq_subtype {U : Type*} [Fintype U] (G : SimpleGraph U) (w : U)
    [Fintype {x : U // x ∉ G.closedNeighborSet w}]
    [DecidablePred fun x : U ↦ x ∉ G.closedNeighborSet w] (lam : ℝ) :
    ∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
        sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1) =
      ∏ u : {x : U // x ∉ G.closedNeighborSet w},
        sahPhi lam ((Nat.card (G.neighborSet u.1) : ℝ) + 1) := by
  classical
  refine (Finset.prod_bij (fun (u : {x : U // x ∉ G.closedNeighborSet w}) _ ↦ u.1)
    ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)).symm
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
  · intro u hu
    exact ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩

private lemma prod_closedCompl_le_deleteClosedNeighborhood {U : Type*} [Fintype U]
    (G : SimpleGraph U) (w : U) [Fintype {x : U // x ∉ G.closedNeighborSet w}]
    [DecidablePred fun x : U ↦ x ∉ G.closedNeighborSet w] {lam : ℝ} (hlam : 0 < lam) :
    ∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
        sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1) ≤
      sahLowerProd (G.deleteClosedNeighborhood w) lam := by
  classical
  rw [prod_closedCompl_eq_subtype, sahLowerProd_eq_sahPhi_prod]
  refine Finset.prod_le_prod₀ (fun u _ ↦ (sahPhi_pos hlam.le (by positivity)).le) fun u _ ↦ ?_
  have hle := deleteClosedNeighborhood_neighborSet_card_le G w u
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq]
  · exact (sahPhi_strictAntiOn hlam (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)
      (by linarith [Nat.cast_lt (α := ℝ).mpr hlt])).le

private lemma prod_closedCompl_lt_deleteClosedNeighborhood_of_nonempty {U : Type*} [Fintype U]
    {G : SimpleGraph U} (hconn : G.Connected) (w : U)
    [Fintype {x : U // x ∉ G.closedNeighborSet w}]
    [DecidablePred fun x : U ↦ x ∉ G.closedNeighborSet w] {lam : ℝ} (hlam : 0 < lam)
    (hne : Nonempty {x : U // x ∉ G.closedNeighborSet w}) :
    ∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
        sahPhi lam ((Nat.card (G.neighborSet u) : ℝ) + 1) <
      sahLowerProd (G.deleteClosedNeighborhood w) lam := by
  classical
  obtain ⟨⟨u₀, hu₀⟩⟩ := hne
  have hdist : 2 ≤ G.dist w u₀ := (notMem_closedNeighborSet_iff_two_le_dist hconn w u₀).mp hu₀
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w u₀
  cases p with
  | nil =>
    rw [dist_self] at hdist
    omega
  | @cons _ y _ hadj₁ p₁ =>
    cases p₁ with
    | nil =>
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj₁] at hdist
      omega
    | @cons _ x _ hadj₂ q =>
      have hqlen : q.length + 2 = G.dist w u₀ := by simpa using hp
      have hx_not_cl : x ∉ G.closedNeighborSet w := by
        rw [mem_closedNeighborSet, not_or]
        refine ⟨?_, ?_⟩
        · rintro rfl
          have hle := SimpleGraph.dist_le q
          omega
        · intro hadj_wx
          have hle := SimpleGraph.dist_le (Walk.cons hadj_wx q)
          rw [Walk.length_cons] at hle
          omega
      let ux : {z : U // z ∉ G.closedNeighborSet w} := ⟨x, hx_not_cl⟩
      have hcard_lt : Nat.card ((G.deleteClosedNeighborhood w).neighborSet ux) <
          Nat.card (G.neighborSet ux.1) :=
        (deleteClosedNeighborhood_neighborSet_card_lt_iff G w ux).mpr ⟨y, hadj₂.symm, hadj₁⟩
      rw [prod_closedCompl_eq_subtype, sahLowerProd_eq_sahPhi_prod]
      refine prod_lt_prod_of_pos Finset.univ (fun u _ ↦ sahPhi_pos hlam.le (by positivity))
        (fun u _ ↦ ?_) ⟨ux, Finset.mem_univ _, ?_⟩
      · have hle := deleteClosedNeighborhood_neighborSet_card_le G w u
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact (sahPhi_strictAntiOn hlam (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)
            (by linarith [Nat.cast_lt (α := ℝ).mpr hlt])).le
      · exact sahPhi_strictAntiOn hlam (Nat.cast_add_one_pos _) (Nat.cast_add_one_pos _)
          (by linarith [Nat.cast_lt (α := ℝ).mpr hcard_lt])

private lemma sah_lower_aux.{u} {lam : ℝ} (hlam : 0 < lam) :
    ∀ (n : ℕ) {U : Type u} [Fintype U], Fintype.card U ≤ n → ∀ (G : SimpleGraph U),
      sahLowerProd G lam ≤ Polynomial.aeval lam G.independencePolynomial ∧
        (Polynomial.aeval lam G.independencePolynomial = sahLowerProd G lam →
          IsDisjointUnionOfCliques G) := by
  intro n
  induction n with
  | zero =>
    intro U _ hcard G
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    rw [sahLowerProd_isEmpty, independencePolynomial_isEmpty, map_one]
    exact ⟨le_rfl, fun _ ↦ isDisjointUnionOfCliques_iff.mpr fun C ↦ by
      obtain ⟨x, _⟩ := C.nonempty_supp
      exact isEmptyElim x⟩
  | succ n ih =>
    intro U _ hcard G
    classical
    by_cases hempty : IsEmpty U
    · rw [sahLowerProd_isEmpty, independencePolynomial_isEmpty, map_one]
      exact ⟨le_rfl, fun _ ↦ isDisjointUnionOfCliques_iff.mpr fun C ↦ by
        obtain ⟨x, _⟩ := C.nonempty_supp
        exact isEmptyElim x⟩
    rw [not_isEmpty_iff] at hempty
    by_cases hconn : G.Connected
    · by_cases hcard1 : Fintype.card U ≤ 1
      · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hcard1
        have hGtop : G = ⊤ := by
          ext x y
          have hxy : x = y := Subsingleton.elim x y
          subst hxy
          simp
        rw [hGtop, sahLowerProd_top hlam.le, aeval_independencePolynomial_top]
        exact ⟨le_rfl, fun _ ↦ isDisjointUnionOfCliques_top⟩
      · have hcard2 : 2 ≤ Fintype.card U := by omega
        have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset U)
          (fun x ↦ Nat.card (G.neighborSet x)) Finset.univ_nonempty
        let deg : U → ℕ := fun x ↦ Nat.card (G.neighborSet x)
        set d : ℕ := deg w
        have hdeg_le : ∀ x : U, deg x ≤ d := fun x ↦ hwmax x (Finset.mem_univ x)
        have hdeg_ge : ∀ x : U, 1 ≤ deg x := fun x ↦ by
          obtain ⟨z, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial x
          have : Nonempty (G.neighborSet x) := ⟨⟨z, hadj⟩⟩
          exact Nat.card_pos
        have hd_pos : 0 < d := hdeg_ge w
        let s : Finset U := Finset.univ.filter (fun x ↦ G.Adj w x)
        have hs : s.card = d := by
          change (Finset.univ.filter (fun x ↦ G.Adj w x)).card = Nat.card (G.neighborSet w)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rfl
        have hcard_del : Fintype.card {x : U // x ≠ w} ≤ n := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          omega
        have hcard_cl : Fintype.card {x : U // x ∉ G.closedNeighborSet w} ≤ n := by
          have hlt : Fintype.card {x : U // x ∉ G.closedNeighborSet w} < Fintype.card U := by
            rw [Fintype.card_subtype]
            refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
            have hmem : w ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w) :=
              hsub (Finset.mem_univ w)
            exact (Finset.mem_filter.mp hmem).2 (G.self_mem_closedNeighborSet w)
          omega
        obtain ⟨ih_del_le, _⟩ := ih hcard_del (G.deleteVertex w)
        obtain ⟨ih_cl_le, _⟩ := ih hcard_cl (G.deleteClosedNeighborhood w)
        let R : ℝ := ∏ u ∈ Finset.univ.filter (fun x : U ↦ x ∉ G.closedNeighborSet w),
          sahPhi lam ((deg u : ℝ) + 1)
        let S : ℝ := ∏ v ∈ s, sahPhi lam ((deg v : ℝ) + 1)
        let T : ℝ := ∏ v ∈ s, sahPhi lam (deg v)
        have hR_pos : 0 < R := Finset.prod_pos fun _ _ ↦ sahPhi_pos hlam.le (by positivity)
        have hL_G : sahLowerProd G lam = R * (sahPhi lam ((d : ℝ) + 1) * S) :=
          sahLowerProd_split_vertex G w lam
        have hL_del : sahLowerProd (G.deleteVertex w) lam = R * T :=
          sahLowerProd_deleteVertex_eq G w lam
        have hprod_le : sahPhi lam ((d : ℝ) + 1) * S ≤ T + lam :=
          sahPhi_neighborhood_prod_le hlam s hs hd_pos deg
            (fun v _ ↦ hdeg_ge v) (fun v _ ↦ hdeg_le v)
        have hR_cl : R ≤ sahLowerProd (G.deleteClosedNeighborhood w) lam :=
          prod_closedCompl_le_deleteClosedNeighborhood G w hlam
        have hP_G : Polynomial.aeval lam G.independencePolynomial =
            Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
              lam * Polynomial.aeval lam (G.deleteClosedNeighborhood w).independencePolynomial :=
          aeval_independencePolynomial_eq_deleteVertex_add_mul_deleteClosedNeighborhood G w lam
        have hle_main : sahLowerProd G lam ≤ Polynomial.aeval lam G.independencePolynomial := by
          rw [hL_G, hP_G]
          calc R * (sahPhi lam ((d : ℝ) + 1) * S)
              ≤ R * (T + lam) := mul_le_mul_of_nonneg_left hprod_le hR_pos.le
            _ = R * T + lam * R := by ring
            _ ≤ Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                  lam * sahLowerProd (G.deleteClosedNeighborhood w) lam := by
                rw [← hL_del]
                exact add_le_add ih_del_le (mul_le_mul_of_nonneg_left hR_cl hlam.le)
            _ ≤ Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                  lam * Polynomial.aeval lam
                    (G.deleteClosedNeighborhood w).independencePolynomial :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left ih_cl_le hlam.le)
        refine ⟨hle_main, fun heq ↦ ?_⟩
        have h_cl_empty : IsEmpty {x : U // x ∉ G.closedNeighborSet w} := by
          rw [isEmpty_iff]
          intro u₀
          have hR_lt : R < sahLowerProd (G.deleteClosedNeighborhood w) lam :=
            prod_closedCompl_lt_deleteClosedNeighborhood_of_nonempty hconn w hlam ⟨u₀⟩
          have hlt_main : sahLowerProd G lam < Polynomial.aeval lam G.independencePolynomial := by
            rw [hL_G, hP_G]
            calc R * (sahPhi lam ((d : ℝ) + 1) * S)
                ≤ R * (T + lam) := mul_le_mul_of_nonneg_left hprod_le hR_pos.le
              _ = R * T + lam * R := by ring
              _ < Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                    lam * sahLowerProd (G.deleteClosedNeighborhood w) lam := by
                  rw [← hL_del]
                  exact add_lt_add_of_le_of_lt ih_del_le (mul_lt_mul_of_pos_left hR_lt hlam)
              _ ≤ Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                    lam * Polynomial.aeval lam
                      (G.deleteClosedNeighborhood w).independencePolynomial :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left ih_cl_le hlam.le)
          exact hlt_main.ne heq.symm
        have h_deg_s : ∀ v ∈ s, deg v = d := by
          intro v hv
          by_contra hne
          have hlt_v : deg v < d := lt_of_le_of_ne (hdeg_le v) hne
          have hprod_lt : sahPhi lam ((d : ℝ) + 1) * S < T + lam :=
            sahPhi_neighborhood_prod_lt hlam s hs deg
              (fun x _ ↦ hdeg_ge x) (fun x _ ↦ hdeg_le x) ⟨v, hv, hlt_v⟩
          have hlt_main : sahLowerProd G lam < Polynomial.aeval lam G.independencePolynomial := by
            rw [hL_G, hP_G]
            calc R * (sahPhi lam ((d : ℝ) + 1) * S)
                < R * (T + lam) := mul_lt_mul_of_pos_left hprod_lt hR_pos
              _ = R * T + lam * R := by ring
              _ ≤ Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                    lam * sahLowerProd (G.deleteClosedNeighborhood w) lam := by
                  rw [← hL_del]
                  exact add_le_add ih_del_le (mul_le_mul_of_nonneg_left hR_cl hlam.le)
              _ ≤ Polynomial.aeval lam (G.deleteVertex w).independencePolynomial +
                    lam * Polynomial.aeval lam
                      (G.deleteClosedNeighborhood w).independencePolynomial :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left ih_cl_le hlam.le)
          exact hlt_main.ne heq.symm
        have hall_mem : ∀ x : U, x = w ∨ x ∈ s := fun x ↦ by
          by_contra hnot
          rw [not_or] at hnot
          have hx_cl : x ∉ G.closedNeighborSet w := by
            rw [mem_closedNeighborSet, not_or]
            exact ⟨hnot.1, fun hadj ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
          exact h_cl_empty.false ⟨x, hx_cl⟩
        have h_univ : insert w s = Finset.univ := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
          exact hall_mem x
        have hw_not_s : w ∉ s := fun hw ↦
          G.loopless.irrefl w (Finset.mem_filter.mp hw).2
        have hd_full : d = Fintype.card U - 1 := by
          have hc := congrArg Finset.card h_univ
          rw [Finset.card_insert_of_notMem hw_not_s, hs, Finset.card_univ] at hc
          omega
        have h_all_full : ∀ x : U, deg x = Fintype.card U - 1 := fun x ↦ by
          rcases hall_mem x with rfl | hxs
          · exact hd_full
          · exact (h_deg_s x hxs).trans hd_full
        have hGtop : G = ⊤ := by
          ext x y
          refine ⟨fun h ↦ G.ne_of_adj h, fun hne ↦ ?_⟩
          let A_x : Finset U := Finset.univ.filter (fun z ↦ G.Adj x z)
          let B_x : Finset U := Finset.univ.erase x
          have hsub : A_x ⊆ B_x := fun z hz ↦
            Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm, Finset.mem_univ _⟩
          have hcard_eq : B_x.card ≤ A_x.card := by
            have hA : A_x.card = deg x := by
              change (Finset.univ.filter (fun z ↦ G.Adj x z)).card = Nat.card (G.neighborSet x)
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              rfl
            have hB : B_x.card = Fintype.card U - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            rw [hA, hB, h_all_full x]
          have heq_set : A_x = B_x := Finset.eq_of_subset_of_card_le hsub hcard_eq
          have hyB : y ∈ B_x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          rw [← heq_set] at hyB
          exact (Finset.mem_filter.mp hyB).2
        rw [hGtop]
        exact isDisjointUnionOfCliques_top
    · have hnt_cc : Nontrivial G.ConnectedComponent := by
        have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hconn ⟨hpre⟩
        rw [Preconnected] at hnot_pre
        push Not at hnot_pre
        obtain ⟨u, v, huv⟩ := hnot_pre
        exact ⟨⟨G.connectedComponentMk u, G.connectedComponentMk v,
          fun h ↦ huv (ConnectedComponent.eq.mp h)⟩⟩
      let : Fintype G.ConnectedComponent := Fintype.ofFinite _
      have hC_card : ∀ C : G.ConnectedComponent, Fintype.card C ≤ n := fun C ↦ by
        obtain ⟨C', hC'⟩ := exists_ne C
        obtain ⟨y, hyC'⟩ := C'.nonempty_supp
        have hyC : y ∉ C.supp := fun hyC ↦ hC' (ConnectedComponent.eq_of_common_vertex hyC' hyC)
        have hlt : Fintype.card C < Fintype.card U := by
          rw [Fintype.card_subtype]
          refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ hyC ?_⟩
          exact (Finset.mem_filter.mp (hsub (Finset.mem_univ y))).2
        omega
      have hih : ∀ C : G.ConnectedComponent,
          sahLowerProd C.toSimpleGraph lam ≤
              Polynomial.aeval lam C.toSimpleGraph.independencePolynomial ∧
            (Polynomial.aeval lam C.toSimpleGraph.independencePolynomial =
                sahLowerProd C.toSimpleGraph lam →
              IsDisjointUnionOfCliques C.toSimpleGraph) :=
        fun C ↦ ih (hC_card C) C.toSimpleGraph
      rw [sahLowerProd_eq_prod_connectedComponent,
        aeval_independencePolynomial_eq_prod_connectedComponent]
      have hle_prod : ∏ C : G.ConnectedComponent, sahLowerProd C.toSimpleGraph lam ≤
          ∏ C : G.ConnectedComponent,
            Polynomial.aeval lam C.toSimpleGraph.independencePolynomial :=
        Finset.prod_le_prod₀ (fun C _ ↦ (sahLowerProd_pos C.toSimpleGraph hlam.le).le)
          fun C _ ↦ (hih C).1
      refine ⟨hle_prod, fun heq ↦ ?_⟩
      have hall_eq : ∀ C ∈ (Finset.univ : Finset G.ConnectedComponent),
          Polynomial.aeval lam C.toSimpleGraph.independencePolynomial =
            sahLowerProd C.toSimpleGraph lam :=
        prod_eq_prod_imp_forall_eq Finset.univ
          (fun C _ ↦ sahLowerProd_pos C.toSimpleGraph hlam.le)
          (fun C _ ↦ (hih C).1) heq
      rw [isDisjointUnionOfCliques_iff_toSimpleGraph_eq_top]
      intro C
      exact eq_top_of_connected_isDisjointUnionOfCliques (toSimpleGraph_connected G C)
        ((hih C).2 (hall_eq C (Finset.mem_univ C)))

end Induction

/-! ### 3. Public Lower Bounds and Equality Characterizations -/

section MainTheorems

/-- Weighted Sah–Sawhney–Stoner–Zhao lower bound on the hard-core partition function:
for any finite graph `G` and `lam > 0`,
`sahLowerProd G lam ≤ Polynomial.aeval lam G.independencePolynomial`. -/
theorem sah_lower_general_le {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) :
    sahLowerProd G lam ≤ Polynomial.aeval lam G.independencePolynomial :=
  (sah_lower_aux hlam (Fintype.card V) le_rfl G).1

/-- Equality characterization for the weighted Sah–Sawhney–Stoner–Zhao lower bound:
for `lam > 0`, `Polynomial.aeval lam G.independencePolynomial = sahLowerProd G lam` iff
`G` is a disjoint union of cliques. -/
theorem sah_lower_general_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) :
    Polynomial.aeval lam G.independencePolynomial = sahLowerProd G lam ↔
      IsDisjointUnionOfCliques G :=
  ⟨(sah_lower_aux hlam (Fintype.card V) le_rfl G).2,
    fun h ↦ aeval_eq_sahLowerProd_of_isDisjointUnionOfCliques h hlam.le⟩

/-- Combined weighted Sah–Sawhney–Stoner–Zhao lower bound and equality characterization. -/
theorem sah_lower_general {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) :
    sahLowerProd G lam ≤ Polynomial.aeval lam G.independencePolynomial ∧
      (Polynomial.aeval lam G.independencePolynomial = sahLowerProd G lam ↔
        IsDisjointUnionOfCliques G) :=
  ⟨sah_lower_general_le G hlam, sah_lower_general_eq_iff G hlam⟩

/-- Degree-explicit product form of the weighted Sah–Sawhney–Stoner–Zhao lower bound. -/
theorem sah_lower_general_prod_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {lam : ℝ} (hlam : 0 < lam) :
    ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)) ≤
      Polynomial.aeval lam G.independencePolynomial := by
  rw [← sahLowerProd_eq_prod_degree G lam]
  exact sah_lower_general_le G hlam

/-- Degree-explicit equality characterization for the weighted Sah–Sawhney–Stoner–Zhao lower
bound. -/
theorem sah_lower_general_prod_degree_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {lam : ℝ} (hlam : 0 < lam) :
    Polynomial.aeval lam G.independencePolynomial =
        ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)) ↔
      IsDisjointUnionOfCliques G := by
  rw [← sahLowerProd_eq_prod_degree G lam]
  exact sah_lower_general_eq_iff G hlam

/-- Unweighted Sah–Sawhney–Stoner–Zhao lower bound on the Merrifield–Simmons index `i(G)`. -/
theorem sah_lower_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sahLowerProd G 1 ≤ (G.merrifieldSimmonsIndex : ℝ) := by
  simpa [aeval_one_independencePolynomial] using sah_lower_general_le G zero_lt_one

/-- Equality characterization for the unweighted Sah–Sawhney–Stoner–Zhao lower bound:
`i(G) = sahLowerProd G 1` iff `G` is a disjoint union of cliques. -/
theorem sah_lower_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.merrifieldSimmonsIndex : ℝ) = sahLowerProd G 1 ↔ IsDisjointUnionOfCliques G := by
  simpa [aeval_one_independencePolynomial] using sah_lower_general_eq_iff G zero_lt_one

/-- Combined unweighted Sah–Sawhney–Stoner–Zhao lower bound and equality characterization. -/
theorem sah_lower {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sahLowerProd G 1 ≤ (G.merrifieldSimmonsIndex : ℝ) ∧
      ((G.merrifieldSimmonsIndex : ℝ) = sahLowerProd G 1 ↔ IsDisjointUnionOfCliques G) :=
  ⟨sah_lower_le G, sah_lower_eq_iff G⟩

private lemma prod_degree_one_eq_sahLowerProd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] :
    ∏ v : V, ((G.degree v : ℝ) + 2) ^ (1 / ((G.degree v : ℝ) + 1)) = sahLowerProd G 1 := by
  rw [sahLowerProd_eq_prod_degree G 1]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  ring_nf

/-- Degree-explicit product form of the unweighted Sah–Sawhney–Stoner–Zhao lower bound:
$\prod_{v \in V(G)} (d_v + 2)^{1/(d_v + 1)} \le i(G)$. -/
theorem sah_lower_prod_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    ∏ v : V, ((G.degree v : ℝ) + 2) ^ (1 / ((G.degree v : ℝ) + 1)) ≤
      (G.merrifieldSimmonsIndex : ℝ) := by
  rw [prod_degree_one_eq_sahLowerProd]
  exact sah_lower_le G

/-- Degree-explicit equality characterization for the unweighted Sah–Sawhney–Stoner–Zhao lower
bound. -/
theorem sah_lower_prod_degree_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] :
    (G.merrifieldSimmonsIndex : ℝ) =
        ∏ v : V, ((G.degree v : ℝ) + 2) ^ (1 / ((G.degree v : ℝ) + 1)) ↔
      IsDisjointUnionOfCliques G := by
  rw [prod_degree_one_eq_sahLowerProd]
  exact sah_lower_eq_iff G

end MainTheorems

end Papers.arxiv_2405_18815
