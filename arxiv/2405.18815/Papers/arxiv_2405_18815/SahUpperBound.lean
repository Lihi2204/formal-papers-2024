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
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.BipartiteLift

/-!
# Sah–Sawhney–Stoner–Zhao Upper Bound via BFS Layer Induction

Formalization of the inductive proof of the Sah–Sawhney–Stoner–Zhao upper bound on the
biweighted independent-set partition function $P_G(\lambda, \mu)$, the specialization to
$P_G(\lambda)$ and the Merrifield–Simmons index $i(G)$ via Zhao's bipartite double cover
`G.bipartiteDoubleCover`, and exact characterization of equality by disjoint unions of complete
bipartite graphs (and isolated vertices).

## Main declarations

- **Bigraph & isomorphism bridges**: `biweightedIndepSum_swap`, `bigraphUpperProd_congr_iso`,
  `bigraphUpperWithIso_congr_iso`, `bigraphUpperWithIso_completeBipartiteGraph_eq`,
  `isDisjointUnionOfCompleteBipartiteOrIsolated_sum_iff`.
- **BFS layer inequality step**: `bigraph_layer_ineq_step`.
- **Main upper-bound theorems**: `bigraph_upper_with_iso`, `sah_general`, `sah_main`,
  `sah_main_no_iso`, `sah_main_general`.

## Source correspondence

- `main.tex:103-120` (`thm:main`, `thm:main-general`): general-graph upper bounds for $i(G)$ and
  $P_G(\lambda)$ without isolated vertices.
- `main.tex:331-449` (`thm:sah-main`): double-cover reduction to connected bipartite graphs and
  BFS layer inequality (`eq:j-inequality`) with equality characterization.
- `main.tex:497-505` (`thm:sah-general`): biweighted bigraph theorem $P_G(\lambda, \mu) \le
  \prod_{uv \in E, u \in A, v \in B} ((1 + \lambda)^{d_v} + (1 + \mu)^{d_u} - 1)^{1/(d_u d_v)}$.

## Formalization Notes

- `main.tex:507` states that `thm:sah-general` extends to all bigraphs by adding a factor of
  $2^{\mathrm{iso}(G)}$, which fails for $(\lambda, \mu) \ne (1, 1)$ (refuted on
  $K_{1,2} \oplus K_1$ at $(\lambda, \mu) = (2, 1)$ by `errata_main_tex_507_counterexample` in
  `MainTheorems.lean`). `bigraph_upper_with_iso` proves the sharp repair via
  `bigraphUpperWithIso`, weighting isolated vertices by
  $(1 + \lambda)^{\mathrm{iso}_A(G)} (1 + \mu)^{\mathrm{iso}_B(G)}$.
- See `GraphDecomp.lean` and `README.md#formalization-notes` for the Section 4 layer
  expansion and inequality errata at `main.tex:413-415, 435`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Local Bigraph & Isomorphism Bridges -/

section BigraphAndIsoBridges

variable {V W U : Type*}

/-- Swapping the two parts `(A, B)` and parameters `(lam, mu)` preserves `biweightedIndepSum`. -/
lemma biweightedIndepSum_swap [Fintype V] (G : SimpleGraph V) (A B : Set V) (lam mu : ℝ) :
    biweightedIndepSum G B A mu lam = biweightedIndepSum G A B lam mu := by
  classical
  rw [biweightedIndepSum_def, biweightedIndepSum_def]
  refine Finset.sum_congr (by ext I; simp) fun I _ ↦ mul_comm _ _

private lemma natCard_neighborSet_congr_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (e v)) :=
  Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, e.map_adj_iff.mpr hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }

private lemma bigraphPairFactor_congr_set {A B : Set V} {A' B' : Set W} {f : V → W}
    (hA : ∀ v : V, v ∈ A ↔ f v ∈ A') (hB : ∀ v : V, v ∈ B ↔ f v ∈ B')
    (lam mu : ℝ) (du dv : ℕ) (u v : V) :
    bigraphPairFactor A B lam mu du dv u v =
      bigraphPairFactor A' B' lam mu du dv (f u) (f v) := by
  classical
  simp only [bigraphPairFactor_def, hA u, hB v, hA v, hB u]

/-- Graph isomorphisms matching vertex parts preserve `bigraphUpperProd`. -/
lemma bigraphUpperProd_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {A B : Set V} {A' B' : Set W}
    (hA : ∀ v : V, v ∈ A ↔ e v ∈ A') (hB : ∀ v : V, v ∈ B ↔ e v ∈ B') (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu = bigraphUpperProd H A' B' lam mu := by
  classical
  rw [bigraphUpperProd_def, bigraphUpperProd_def]
  refine Finset.prod_bij (fun x _ ↦ Sym2.map e x) ?_ ?_ ?_ ?_
  · intro x hx
    induction x with | h u v =>
    exact H.mem_edgeFinset.mpr (e.map_adj_iff.mpr (G.mem_edgeFinset.mp hx))
  · intro x₁ _ x₂ _ heq
    exact (Sym2.map.injective e.injective) heq
  · intro y hy
    induction y with | h a b =>
    refine ⟨s(e.symm a, e.symm b), G.mem_edgeFinset.mpr (e.map_adj_iff.mp ?_), ?_⟩
    · simpa using H.mem_edgeFinset.mp hy
    · simp
  · intro x _
    induction x with | h u v =>
    simp only [Sym2.map_mk, Sym2.lift_mk]
    rw [natCard_neighborSet_congr_iso e u, natCard_neighborSet_congr_iso e v]
    exact bigraphPairFactor_congr_set hA hB lam mu _ _ u v

private lemma isolatedCountIn_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {S : Set V} {S' : Set W}
    (hS : ∀ v : V, v ∈ S ↔ e v ∈ S') :
    isolatedCountIn G S = isolatedCountIn H S' := by
  classical
  rw [isolatedCountIn_def, isolatedCountIn_def]
  have hset : ∀ v : V, G.neighborSet v = ∅ ↔ H.neighborSet (e v) = ∅ := fun v ↦ by
    simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
    refine ⟨fun h w hw ↦ h (e.symm w) (e.map_rel_iff.mp (by simpa using hw)),
      fun h u hu ↦ h (e u) (e.map_adj_iff.mpr hu)⟩
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨(hset v).mp hv.1, (hS v).mp hv.2⟩
  · exact fun _ _ _ _ h ↦ e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply w⟩
    · exact (hset (e.symm w)).mpr (by simpa using hw.1)
    · exact (hS (e.symm w)).mpr (by simpa using hw.2)

/-- Graph isomorphisms matching vertex parts preserve `bigraphUpperWithIso`. -/
lemma bigraphUpperWithIso_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {A B : Set V} {A' B' : Set W}
    (hA : ∀ v : V, v ∈ A ↔ e v ∈ A') (hB : ∀ v : V, v ∈ B ↔ e v ∈ B') (lam mu : ℝ) :
    bigraphUpperWithIso G A B lam mu = bigraphUpperWithIso H A' B' lam mu := by
  rw [bigraphUpperWithIso_def, bigraphUpperWithIso_def,
    isolatedCountIn_congr_iso e hA, isolatedCountIn_congr_iso e hB,
    bigraphUpperProd_congr_iso e hA hB]

private lemma bigraphUpperWithIso_completeBipartiteGraph_inl_case [Fintype U]
    {H : SimpleGraph U} {A B : Set U} (hbip : H.IsBipartiteWith A B)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (e : H ≃g completeBipartiteGraph (Fin a) (Fin b))
    (hu0 : e.symm (Sum.inl ⟨0, ha⟩) ∈ A) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    biweightedIndepSum H A B lam mu = bigraphUpperWithIso H A B lam mu := by
  classical
  let K := completeBipartiteGraph (Fin a) (Fin b)
  let u₀ : U := e.symm (Sum.inl ⟨0, ha⟩)
  let v₀ : U := e.symm (Sum.inr ⟨0, hb⟩)
  have huv₀ : H.Adj u₀ v₀ := e.map_adj_iff.mp (by simp [u₀, v₀])
  have hv0 : v₀ ∈ B := hbip.mem_of_mem_adj hu0 huv₀
  have hinl_A : ∀ i : Fin a, e.symm (Sum.inl i) ∈ A := fun i ↦ by
    have hadj : H.Adj (e.symm (Sum.inl i)) v₀ := e.map_adj_iff.mp (by simp [v₀])
    exact hbip.mem_of_mem_adj' hv0 hadj
  have hinr_B : ∀ j : Fin b, e.symm (Sum.inr j) ∈ B := fun j ↦ by
    have hadj : H.Adj u₀ (e.symm (Sum.inr j)) := e.map_adj_iff.mp (by simp [u₀])
    exact hbip.mem_of_mem_adj hu0 hadj
  have hA : ∀ u : U, u ∈ A ↔ e u ∈ Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b) := fun u ↦ by
    cases h : e u with
    | inl i =>
      have hu_eq : u = e.symm (Sum.inl i) := (e.symm_apply_eq.mpr h.symm).symm
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ hu_eq ▸ hinl_A i⟩
    | inr j =>
      have hu_eq : u = e.symm (Sum.inr j) := (e.symm_apply_eq.mpr h.symm).symm
      have huB : u ∈ B := hu_eq ▸ hinr_B j
      exact ⟨fun huA ↦ False.elim (Set.disjoint_left.mp hbip.disjoint huA huB),
        by rintro ⟨i, hi⟩; cases hi⟩
  have hB : ∀ u : U, u ∈ B ↔ e u ∈ Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b) := fun u ↦ by
    cases h : e u with
    | inl i =>
      have hu_eq : u = e.symm (Sum.inl i) := (e.symm_apply_eq.mpr h.symm).symm
      have huA : u ∈ A := hu_eq ▸ hinl_A i
      exact ⟨fun huB ↦ False.elim (Set.disjoint_left.mp hbip.disjoint huA huB),
        by rintro ⟨j, hj⟩; cases hj⟩
    | inr j =>
      have hu_eq : u = e.symm (Sum.inr j) := (e.symm_apply_eq.mpr h.symm).symm
      exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ hu_eq ▸ hinr_B j⟩
  have hno_iso : ∀ x : Fin a ⊕ Fin b, 0 < K.degree x := fun x ↦ by
    rcases x with i | j
    · rw [degree_completeBipartiteGraph_inl]; exact hb
    · rw [degree_completeBipartiteGraph_inr]; exact ha
  rw [biweightedIndepSum_congr_iso e hA hB lam mu,
    bigraphUpperWithIso_congr_iso e hA hB lam mu,
    bigraphUpperWithIso_def,
    isolatedCountIn_eq_zero_of_no_iso hno_iso _,
    isolatedCountIn_eq_zero_of_no_iso hno_iso _,
    pow_zero, pow_zero, mul_one, one_mul,
    biweightedIndepSum_completeBipartiteGraph_unbalanced,
    bigraphUpperProd_completeBipartiteGraph ha hb lam mu hlam hmu]

/-- On any graph isomorphic to $K_{a,b}$ ($a, b \ge 1$) with bipartition `(A, B)` covering `V`,
`biweightedIndepSum` equals `bigraphUpperWithIso`. -/
lemma bigraphUpperWithIso_completeBipartiteGraph_eq [Fintype U] {H : SimpleGraph U} {A B : Set U}
    (hbip : H.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hiso : Nonempty (H ≃g completeBipartiteGraph (Fin a) (Fin b)))
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    biweightedIndepSum H A B lam mu = bigraphUpperWithIso H A B lam mu := by
  obtain ⟨e⟩ := hiso
  have hmem : e.symm (Sum.inl ⟨0, ha⟩) ∈ A ∨ e.symm (Sum.inl ⟨0, ha⟩) ∈ B :=
    (Set.mem_union _ A B).mp (hcov ▸ Set.mem_univ _)
  rcases hmem with hA | hB
  · exact bigraphUpperWithIso_completeBipartiteGraph_inl_case hbip ha hb e hA hlam hmu
  · rw [← biweightedIndepSum_swap, ← bigraphUpperWithIso_swap hbip]
    exact bigraphUpperWithIso_completeBipartiteGraph_inl_case hbip.symm ha hb e hB hmu hlam

private lemma subsingleton_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Subsingleton V ↔ Subsingleton W :=
  ⟨fun _ ↦ ⟨fun x y ↦ e.apply_symm_apply x ▸ e.apply_symm_apply y ▸
    congrArg e (Subsingleton.elim (e.symm x) (e.symm y))⟩,
   fun _ ↦ ⟨fun x y ↦ e.injective (Subsingleton.elim (e x) (e y))⟩⟩

private lemma isDisjointUnionOfCompleteBipartiteOrIsolated_imp_of_iso
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (hG : IsDisjointUnionOfCompleteBipartiteOrIsolated G) :
    IsDisjointUnionOfCompleteBipartiteOrIsolated H := by
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_iff] at hG ⊢
  intro K
  let C : G.ConnectedComponent := K.map φ.symm.toHom
  have hmap : C.map φ.toHom = K := by
    rw [ConnectedComponent.map_comp]
    have hid : φ.toHom.comp φ.symm.toHom = Hom.id := by
      ext x; exact φ.apply_symm_apply x
    rw [hid, ConnectedComponent.map_id]
  have hcomp : C.toSimpleGraph ≃g (C.map φ.toHom).toSimpleGraph :=
    { toEquiv := ConnectedComponent.isoEquivSupp φ C
      map_rel_iff' := by intro x y; exact φ.map_rel_iff }
  have isoCK : C.toSimpleGraph ≃g K.toSimpleGraph := by
    rw [hmap] at hcomp; exact hcomp
  rcases hG C with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
  · exact Or.inl ((subsingleton_iff_of_iso isoCK).mp hsub)
  · exact Or.inr ⟨a, b, ha, hb, ⟨isoCK.symm.trans ψ⟩⟩

/-- Graph isomorphisms preserve `IsDisjointUnionOfCompleteBipartiteOrIsolated`. -/
lemma isDisjointUnionOfCompleteBipartiteOrIsolated_congr_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsDisjointUnionOfCompleteBipartiteOrIsolated G ↔
      IsDisjointUnionOfCompleteBipartiteOrIsolated H :=
  ⟨isDisjointUnionOfCompleteBipartiteOrIsolated_imp_of_iso e,
    isDisjointUnionOfCompleteBipartiteOrIsolated_imp_of_iso e.symm⟩

private lemma reachable_sum_inl_iff {G : SimpleGraph V} {u v : V} :
    (G ⊕g G).Reachable (Sum.inl u) (Sum.inl v) ↔ G.Reachable u v := by
  constructor
  · rintro ⟨p⟩
    have aux : ∀ {x y : V ⊕ V} (q : (G ⊕g G).Walk x y) (a : V),
        x = Sum.inl a → ∃ b : V, y = Sum.inl b ∧ G.Reachable a b := by
      intro x y q
      induction q with
      | nil => intro a ha; exact ⟨a, ha, Reachable.refl a⟩
      | @cons x z y hadj _ ih =>
        intro a ha
        subst ha
        cases z with
        | inl b =>
          have hadjG : G.Adj a b := by simpa using hadj
          obtain ⟨c, hc, hbc⟩ := ih b rfl
          exact ⟨c, hc, hadjG.reachable.trans hbc⟩
        | inr b => simp at hadj
    obtain ⟨b, hb, hab⟩ := aux p u rfl
    cases hb
    exact hab
  · intro hr; exact hr.map Embedding.sumInl.toHom

private def componentSumInlIso (G : SimpleGraph V) (v : V) :
    (G.connectedComponentMk v).toSimpleGraph ≃g
      ((G ⊕g G).connectedComponentMk (Sum.inl v)).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨Sum.inl u, by
        have h := (ConnectedComponent.mem_supp_iff _ _).mp hu
        exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr
          (reachable_sum_inl_iff.mpr (ConnectedComponent.eq.mp h)))⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | Sum.inl u, hu => ⟨u, by
            have h := (ConnectedComponent.mem_supp_iff _ _).mp hu
            exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr
              (reachable_sum_inl_iff.mp (ConnectedComponent.eq.mp h)))⟩
        | Sum.inr u, hu => False.elim (by
            have h := (ConnectedComponent.mem_supp_iff _ _).mp hu
            exact not_reachable_sum_inl_inr v u (ConnectedComponent.eq.mp h).symm)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | u
        · rfl
        · exfalso
          have h := (ConnectedComponent.mem_supp_iff _ _).mp hx
          exact not_reachable_sum_inl_inr v u (ConnectedComponent.eq.mp h).symm }
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    simp [ConnectedComponent.toSimpleGraph_adj]

/-- Disjoint sum `G ⊕g G` is a disjoint union of complete bipartite graphs and isolated vertices
iff `G` is. -/
lemma isDisjointUnionOfCompleteBipartiteOrIsolated_sum_iff {G : SimpleGraph V} :
    IsDisjointUnionOfCompleteBipartiteOrIsolated (G ⊕g G) ↔
      IsDisjointUnionOfCompleteBipartiteOrIsolated G := by
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_iff,
    isDisjointUnionOfCompleteBipartiteOrIsolated_iff]
  constructor
  · intro h K
    refine K.ind (fun v ↦ ?_)
    have iso := componentSumInlIso G v
    rcases h ((G ⊕g G).connectedComponentMk (Sum.inl v)) with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
    · exact Or.inl ((subsingleton_iff_of_iso iso).mpr hsub)
    · exact Or.inr ⟨a, b, ha, hb, ⟨iso.trans ψ⟩⟩
  · intro h K
    refine K.ind (fun x ↦ ?_)
    have hsum : ∀ v : V, (∀ C : G.ConnectedComponent, Subsingleton C ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin a) (Fin b))) →
        Subsingleton ((G ⊕g G).connectedComponentMk (Sum.inl v)) ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          Nonempty (((G ⊕g G).connectedComponentMk (Sum.inl v)).toSimpleGraph ≃g
            completeBipartiteGraph (Fin a) (Fin b)) := fun v hv ↦ by
      have iso := componentSumInlIso G v
      rcases hv (G.connectedComponentMk v) with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
      · exact Or.inl ((subsingleton_iff_of_iso iso).mp hsub)
      · exact Or.inr ⟨a, b, ha, hb, ⟨iso.symm.trans ψ⟩⟩
    rcases x with v | v
    · exact hsum v h
    · have isoC : ((G ⊕g G).connectedComponentMk (Sum.inl v)).toSimpleGraph ≃g
          ((G ⊕g G).connectedComponentMk (Sum.inr v)).toSimpleGraph := by
        have hmap : ((G ⊕g G).connectedComponentMk (Sum.inl v)).map (Iso.sumComm (G := G)).toHom =
            (G ⊕g G).connectedComponentMk (Sum.inr v) := rfl
        rw [← hmap]
        exact { toEquiv := ConnectedComponent.isoEquivSupp Iso.sumComm _
                map_rel_iff' := fun {_ _} ↦ (Iso.sumComm (G := G)).map_rel_iff }
      rcases hsum v h with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
      · exact Or.inl ((subsingleton_iff_of_iso isoC).mp hsub)
      · exact Or.inr ⟨a, b, ha, hb, ⟨isoC.symm.trans ψ⟩⟩

end BigraphAndIsoBridges

/-! ### 2. BFS Layer Inequality and Connected Induction Step -/

section BFSLayerStep

variable {V : Type*}

private lemma bigraphUpperWithIso_layer_eq_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    [Fintype {x : V // x ≠ w}] [Fintype {x : V // x ∉ G.closedNeighborSet w}]
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
        lam * bigraphUpperWithIso (G.deleteClosedNeighborhood w)
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
        bigraphUpperWithIso G A B lam mu ↔
      (1 + mu) ^ (layerDeadVertices G w 1).card *
        (∏ p ∈ layerAdjPairs G w 2 1,
          ((1 + lam) ^ (Nat.card (G.neighborSet p.2) - 1) +
              (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
            (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
              ((Nat.card (G.neighborSet p.2) - 1 : ℕ) : ℝ)))) +
        lam * (1 + lam) ^ (layerDeadVertices G w 2).card *
          (∏ p ∈ layerAdjPairs G w 2 3,
            (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
                (1 + mu) ^ fwdDegree G w p.1 - 1) ^
              (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) /
            (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
                (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
              (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
                (Nat.card (G.neighborSet p.2) : ℝ))))) =
        (∏ v ∈ distLayer G w 1,
          ((1 + lam) ^ Nat.card (G.neighborSet v) + (1 + mu) ^ Nat.card (G.neighborSet w) - 1) ^
            (1 / ((Nat.card (G.neighborSet w) : ℝ) * (Nat.card (G.neighborSet v) : ℝ)))) *
        (∏ p ∈ layerAdjPairs G w 2 1,
          ((1 + lam) ^ Nat.card (G.neighborSet p.2) +
              (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
            (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
              (Nat.card (G.neighborSet p.2) : ℝ)))) := by
  let P3 : ℝ := ∏ p ∈ layerAdjPairs G w 2 3,
    ((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
      (1 / ((Nat.card (G.neighborSet p.1) : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))
  let P3' : ℝ := ∏ p ∈ layerAdjPairs G w 2 3,
    ((1 + lam) ^ Nat.card (G.neighborSet p.2) + (1 + mu) ^ fwdDegree G w p.1 - 1) ^
      (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))
  let Pge3 : ℝ := ∏ e ∈ tailEdgeFinset G w 3, bigraphEdgeWeight G A B lam mu e
  let Pge4 : ℝ := ∏ e ∈ tailEdgeFinset G w 4, bigraphEdgeWeight G A B lam mu e
  have hPge3_pos : 0 < Pge3 := Finset.prod_pos fun e _ ↦ bigraphEdgeWeight_pos G A B hlam hmu e
  have hP3_pos : 0 < P3 := Finset.prod_pos fun p _ ↦ Real.rpow_pos_of_pos (by
    linarith [one_le_pow₀ (by linarith : 1 ≤ 1 + lam) (n := Nat.card (G.neighborSet p.2)),
      one_le_pow₀ (by linarith : 1 ≤ 1 + mu) (n := Nat.card (G.neighborSet p.1))]) _
  have hsplit : Pge3 = P3 * Pge4 := prod_tailEdgeFinset_three_eq hconn hbip hw lam mu
  rw [bigraphUpperWithIso_deleteVertex_eq_layer_prod hconn hbip hw lam mu,
    bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod hconn hbip hw lam mu,
    bigraphUpperWithIso_eq_layer_prod hconn hbip hw lam mu]
  change _ * Pge3 + lam * ((1 + lam) ^ (layerDeadVertices G w 2).card * P3' * Pge4) = _ * Pge3 ↔ _
  let Q3 : ℝ := ∏ p ∈ layerAdjPairs G w 2 3,
    (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
        (1 + mu) ^ fwdDegree G w p.1 - 1) ^
      (1 / ((fwdDegree G w p.1 : ℝ) * (Nat.card (G.neighborSet p.2) : ℝ)))) /
    (((1 + lam) ^ Nat.card (G.neighborSet p.2) +
        (1 + mu) ^ Nat.card (G.neighborSet p.1) - 1) ^
      (1 / ((Nat.card (G.neighborSet p.1) : ℝ) *
        (Nat.card (G.neighborSet p.2) : ℝ))))
  have hterm2 : (lam * (1 + lam) ^ (layerDeadVertices G w 2).card * Q3) * Pge3 =
      lam * ((1 + lam) ^ (layerDeadVertices G w 2).card * P3' * Pge4) := by
    dsimp only [Q3]; rw [Finset.prod_div_distrib]
    change (lam * (1 + lam) ^ (layerDeadVertices G w 2).card * (P3' / P3)) * Pge3 = _
    rw [hsplit]; field_simp [hP3_pos.ne']
  have hcancel : ∀ a b : ℝ, a * Pge3 = b * Pge3 ↔ a = b := fun a b ↦ mul_left_inj' hPge3_pos.ne'
  conv_rhs => rw [← hcancel _ _, add_mul, hterm2]

private lemma distLayer_one_card [Fintype V] (G : SimpleGraph V) (w : V) :
    (distLayer G w 1).card = Nat.card (G.neighborSet w) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext v; simp

private lemma one_le_natCard_neighborSet_of_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : 1 ≤ Nat.card (G.neighborSet u) := by
  classical
  let _ : Fintype (G.neighborSet u) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hadj⟩⟩

private lemma two_le_natCard_neighborSet_of_mem_E2 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    {p : V × V} (hp : p ∈ layerAdjPairs G w 2 1) :
    2 ≤ Nat.card (G.neighborSet p.2) := by
  classical
  rw [mem_layerAdjPairs] at hp
  have hfwd : 1 ≤ fwdDegree G w p.2 := by
    rw [fwdDegree_def]
    exact Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp.2.2.symm, by omega⟩⟩
  rw [fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one hconn hbip hw hp.2.1] at hfwd
  omega

private lemma one_le_fwdDegree_of_mem_E3 [Fintype V] {G : SimpleGraph V} {w : V}
    {p : V × V} (hp : p ∈ layerAdjPairs G w 2 3) : 1 ≤ fwdDegree G w p.1 := by
  classical
  rw [mem_layerAdjPairs] at hp
  rw [fwdDegree_def]
  exact Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2, by omega⟩⟩

private lemma prod_layerAdjPairs_eq_prod_V2 [Fintype V] (G : SimpleGraph V) (w : V)
    (k : ℕ) (deg : V → ℕ) (f : V → ℝ)
    (hdeg : ∀ u : V, G.dist w u = 2 →
      deg u = by
        classical exact (Finset.univ.filter fun z : V ↦ G.Adj u z ∧ G.dist w z = k).card) :
    (∏ p ∈ layerAdjPairs G w 2 k, f p.1) = ∏ u ∈ distLayer G w 2, f u ^ deg u := by
  classical
  have hmaps : ∀ p ∈ layerAdjPairs G w 2 k, p.1 ∈ distLayer G w 2 := fun p hp ↦ by
    rw [mem_layerAdjPairs] at hp; exact (mem_distLayer G w 2 p.1).mpr hp.1
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have hu2 : G.dist w u = 2 := (mem_distLayer G w 2 u).mp hu
  have hcongr : ∏ p ∈ (layerAdjPairs G w 2 k).filter (fun p ↦ p.1 = u), f p.1 =
      ∏ _p ∈ (layerAdjPairs G w 2 k).filter (fun p ↦ p.1 = u), f u :=
    Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.prod_const, hdeg u hu2]
  congr 1
  refine Finset.card_bij (fun (p : V × V) _ ↦ p.2) (fun (p : V × V) hp ↦ ?_) ?_ fun z hz ↦ ?_
  · rcases Finset.mem_filter.mp hp with ⟨hpE, hpu⟩
    rw [mem_layerAdjPairs] at hpE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu ▸ hpE.2.2, hpE.2.1⟩
  · intro (p₁ : V × V) hp₁ (p₂ : V × V) hp₂ h2
    exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
  · rcases Finset.mem_filter.mp hz with ⟨_, hadj, hdz⟩
    exact ⟨(u, z), Finset.mem_filter.mpr
      ⟨(mem_layerAdjPairs G w 2 k (u, z)).mpr ⟨hu2, hdz, hadj⟩, rfl⟩, rfl⟩

private lemma prod_layerAdjPairs_2_3_eq_prod_V2 [Fintype V] (G : SimpleGraph V) (w : V)
    (f : V → ℝ) :
    (∏ p ∈ layerAdjPairs G w 2 3, f p.1) =
      ∏ u ∈ distLayer G w 2, f u ^ fwdDegree G w u :=
  prod_layerAdjPairs_eq_prod_V2 G w 3 (fwdDegree G w) f fun u hu ↦ by
    rw [fwdDegree_def, hu]

private lemma prod_layerAdjPairs_2_1_eq_prod_V2 [Fintype V] (G : SimpleGraph V) (w : V)
    (f : V → ℝ) :
    (∏ p ∈ layerAdjPairs G w 2 1, f p.1) =
      ∏ u ∈ distLayer G w 2, f u ^ bwdDegree G w u :=
  prod_layerAdjPairs_eq_prod_V2 G w 1 (bwdDegree G w) f fun u hu ↦ by
    rw [bwdDegree_def, hu]; congr 1

private lemma card_fiber_layerAdjPairs_2_1_snd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    {v : V} (hv : v ∈ distLayer G w 1) :
    ((layerAdjPairs G w 2 1).filter (fun (p : V × V) ↦ p.2 = v)).card =
      Nat.card (G.neighborSet v) - 1 := by
  classical
  have hv1 : G.dist w v = 1 := (mem_distLayer G w 1 v).mp hv
  rw [← fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one hconn hbip hw hv1, fwdDegree_def]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun (p : V × V) hp ↦ ?_) ?_ fun u hu ↦ ?_
  · rcases Finset.mem_filter.mp hp with ⟨hpE, hpv⟩
    rw [mem_layerAdjPairs] at hpE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv ▸ hpE.2.2.symm, by omega⟩
  · intro (p₁ : V × V) hp₁ (p₂ : V × V) hp₂ h1
    exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  · rcases Finset.mem_filter.mp hu with ⟨_, hadj, hdu⟩
    exact ⟨(u, v), Finset.mem_filter.mpr
      ⟨(mem_layerAdjPairs G w 2 1 (u, v)).mpr ⟨by dsimp only; omega, hv1, hadj.symm⟩, rfl⟩, rfl⟩

private lemma maps_to_V1_sdiff_I1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) :
    ∀ p ∈ layerAdjPairs G w 2 1, p.2 ∈ distLayer G w 1 \ layerDeadVertices G w 1 := by
  intro p hp
  rw [mem_layerAdjPairs] at hp
  rw [Finset.mem_sdiff, mem_distLayer, mem_layerDeadVertices]
  refine ⟨hp.2.1, fun ⟨_, hfwd0⟩ ↦ ?_⟩
  have hpos : 0 < fwdDegree G w p.2 := by
    classical
    rw [fwdDegree_def]
    exact Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp.2.2.symm, by omega⟩⟩
  omega

private lemma prod_layerAdjPairs_2_1_eq_prod_V1_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B)
    {w : V} (hw : w ∈ A) (g : V → ℝ) :
    (∏ p ∈ layerAdjPairs G w 2 1, g p.2) =
      ∏ v ∈ distLayer G w 1 \ layerDeadVertices G w 1,
        g v ^ (Nat.card (G.neighborSet v) - 1) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (maps_to_V1_sdiff_I1 G w)]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv1 := (Finset.mem_sdiff.mp hv).1
  have hcongr : ∏ p ∈ (layerAdjPairs G w 2 1).filter (fun p ↦ p.2 = v), g p.2 =
      ∏ _p ∈ (layerAdjPairs G w 2 1).filter (fun p ↦ p.2 = v), g v :=
    Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.prod_const, card_fiber_layerAdjPairs_2_1_snd hconn hbip hw hv1]

private lemma sum_layerAdjPairs_2_1_eq_sum_V1_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B)
    {w : V} (hw : w ∈ A) (g : V → ℝ) :
    (∑ p ∈ layerAdjPairs G w 2 1, g p.2) =
      ∑ v ∈ distLayer G w 1 \ layerDeadVertices G w 1,
        ((Nat.card (G.neighborSet v) - 1 : ℕ) : ℝ) * g v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (maps_to_V1_sdiff_I1 G w)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv1 := (Finset.mem_sdiff.mp hv).1
  have hcongr : ∑ p ∈ (layerAdjPairs G w 2 1).filter (fun p ↦ p.2 = v), g p.2 =
      ∑ _p ∈ (layerAdjPairs G w 2 1).filter (fun p ↦ p.2 = v), g v :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_layerAdjPairs_2_1_snd hconn hbip hw hv1]

private noncomputable def uFac (a b : ℝ) (D fwd d : ℕ) : ℝ :=
  (a ^ D + b ^ fwd - 1) ^ (1 / (D : ℝ)) / F_edge a b d D ^ fwd

private lemma uFac_pos {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (D fwd d : ℕ) :
    0 < uFac a b D fwd d := by
  dsimp only [uFac]
  have h1 : 1 ≤ a ^ D := one_le_pow₀ ha.le
  have h2 : 1 ≤ b ^ fwd := one_le_pow₀ hb.le
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (pow_pos (F_edge_pos ha.le hb.le (Nat.cast_nonneg d) (Nat.cast_nonneg D)) fwd)

private lemma uFac_zero_fwd {a b : ℝ} (ha : 1 < a) {D : ℕ} (hD : 1 ≤ D) (d : ℕ) :
    uFac a b D 0 d = a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uFac, pow_zero, add_sub_cancel_right, div_one, ← Real.rpow_natCast a D,
    ← Real.rpow_mul ha0.le, mul_one_div_cancel hD0, Real.rpow_one]

private lemma uFac_pos_fwd {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {D fwd : ℕ}
    (hD : 1 ≤ D) (hfwd : 1 ≤ fwd) (d : ℕ) :
    uFac a b D fwd d = (F_edge a b fwd D / F_edge a b d D) ^ fwd := by
  have hbase : 0 < a ^ D + b ^ fwd - 1 := by
    linarith [one_lt_pow₀ ha (by omega : D ≠ 0), one_lt_pow₀ hb (by omega : fwd ≠ 0)]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfwd0 : (fwd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uFac, div_pow]
  congr 1
  rw [F_edge_def, Real.rpow_natCast, Real.rpow_natCast,
    ← Real.rpow_natCast ((a ^ D + b ^ fwd - 1) ^ _) fwd, ← Real.rpow_mul hbase.le]
  congr 1; field_simp [hD0, hfwd0]

private lemma rpow_inv_mul_eq_x2 {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C)
    {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    (((A / B) ^ k / C) ^ D) ^ (1 / ((D : ℝ) * (k : ℝ))) = (A / B) / C ^ (1 / (k : ℝ)) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAB : 0 ≤ A / B := div_nonneg hA hB.le
  have hq : 0 ≤ (A / B) ^ k / C := by positivity
  rw [← Real.rpow_natCast _ D, ← Real.rpow_mul hq,
    show (D : ℝ) * (1 / ((D : ℝ) * (k : ℝ))) = 1 / (k : ℝ) by field_simp [hD0, hk0],
    Real.div_rpow (pow_nonneg hAB k) hC.le,
    ← Real.rpow_natCast (A / B) k, ← Real.rpow_mul hAB, mul_one_div_cancel hk0, Real.rpow_one]

private lemma rpow_inv_mul_eq_y2 {c U E B : ℝ} (hc : 0 < c) (hU : 0 < U) (hE : 0 < E)
    (hB : 0 < B) {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    (c * ((U ^ (k : ℝ)) / (E ^ k * B)) ^ D) ^ (1 / ((D : ℝ) * (k : ℝ))) =
      c ^ (1 / ((D : ℝ) * (k : ℝ))) * (U / (E * B ^ (1 / (k : ℝ)))) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : 0 ≤ (U ^ (k : ℝ)) / (E ^ k * B) := by positivity
  rw [Real.mul_rpow hc.le (pow_nonneg hq D)]
  congr 1
  rw [← Real.rpow_natCast _ D, ← Real.rpow_mul hq,
    show (D : ℝ) * (1 / ((D : ℝ) * (k : ℝ))) = 1 / (k : ℝ) by field_simp [hD0, hk0],
    Real.div_rpow (Real.rpow_nonneg hU.le _) (mul_pos (pow_pos hE k) hB).le,
    ← Real.rpow_mul hU.le, mul_one_div_cancel hk0, Real.rpow_one,
    Real.mul_rpow (pow_pos hE k).le hB.le, ← Real.rpow_natCast E k, ← Real.rpow_mul hE.le,
    mul_one_div_cancel hk0, Real.rpow_one]

private lemma exists_E2_of_two_le_dist {G : SimpleGraph V} {w x : V} (hx : 2 ≤ G.dist w x) :
    ∃ u v : V, G.dist w u = 2 ∧ G.dist w v = 1 ∧ G.Adj u v := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist w x ≠ 0)
  cases p with
  | nil => simp at hx
  | @cons _ v _ hwv q =>
    cases q with
    | nil => simp [Walk.length_cons] at hp; omega
    | @cons _ u _ hvu q' =>
      have hv1 : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hwv
      have hu_le : G.dist w u ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons hwv (Walk.cons hvu Walk.nil))
      have hx_le : G.dist w x ≤ G.dist w u + q'.length := by
        have htri := (Walk.cons hwv (Walk.cons hvu Walk.nil)).reachable.dist_triangle_left x
        have hux : G.dist u x ≤ q'.length := SimpleGraph.dist_le q'
        omega
      simp only [Walk.length_cons] at hp
      exact ⟨u, v, by omega, hv1, hvu.symm⟩

private lemma exists_E3_of_three_le_dist {G : SimpleGraph V} {w x : V} (hx : 3 ≤ G.dist w x) :
    ∃ u z : V, G.dist w u = 2 ∧ G.dist w z = 3 ∧ G.Adj u z := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (by omega : G.dist w x ≠ 0)
  cases p with
  | nil => simp at hx
  | @cons _ v _ hwv q =>
    cases q with
    | nil => simp [Walk.length_cons] at hp; omega
    | @cons _ u _ hvu q' =>
      cases q' with
      | nil => simp [Walk.length_cons] at hp; omega
      | @cons _ z _ huz q'' =>
        have hu_le : G.dist w u ≤ 2 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwv (Walk.cons hvu Walk.nil))
        have hz_le : G.dist w z ≤ 3 := by
          simpa using SimpleGraph.dist_le (Walk.cons hwv (Walk.cons hvu (Walk.cons huz Walk.nil)))
        have hx_le_z : G.dist w x ≤ G.dist w z + q''.length := by
          have htri :=
            (Walk.cons hwv (Walk.cons hvu (Walk.cons huz Walk.nil))).reachable.dist_triangle_left x
          have hzx : G.dist z x ≤ q''.length := SimpleGraph.dist_le q''
          omega
        simp only [Walk.length_cons] at hp
        have hz3 : G.dist w z = 3 := by omega
        have htri_uz : G.dist w z ≤ G.dist w u + G.dist u z :=
          (Walk.cons hwv (Walk.cons hvu Walk.nil)).reachable.dist_triangle_left z
        have huz1 : G.dist u z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huz
        exact ⟨u, z, by omega, hz3, huz⟩

private noncomputable def completeBipartiteIsoOfLayers [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V} (hw : w ∈ A)
    (hdist : ∀ x : V, G.dist w x ≤ 2)
    (hadj_all : ∀ u ∈ distLayer G w 2, ∀ v ∈ distLayer G w 1, G.Adj u v) :
    G ≃g completeBipartiteGraph
      (Fin (1 + (distLayer G w 2).card)) (Fin (distLayer G w 1).card) := by
  classical
  let V1 := distLayer G w 1
  let V2 := distLayer G w 2
  let L : Finset V := insert w V2
  have hwV2 : w ∉ V2 := by simp [V2]
  have hLcard : L.card = 1 + V2.card := by rw [Finset.card_insert_of_notMem hwV2, add_comm]
  let eL : L ≃ Fin (1 + V2.card) := Fintype.equivFinOfCardEq (by simp [hLcard])
  let eR : V1 ≃ Fin V1.card := Fintype.equivFinOfCardEq (by simp)
  have hdisjLR : ∀ x : V, x ∈ L → x ∉ V1 := fun x hxL hx1 ↦ by
    dsimp only [L, V1, V2] at hxL hx1; rw [Finset.mem_insert, mem_distLayer] at hxL
    rw [mem_distLayer] at hx1; rcases hxL with rfl | hx2 <;> [simp at hx1; omega]
  have hcovLR : ∀ x : V, x ∈ L ∨ x ∈ V1 := fun x ↦ by
    have hle := hdist x
    rcases eq_or_lt_of_le hle with h2 | hlt
    · exact Or.inl (Finset.mem_insert_of_mem ((mem_distLayer G w 2 x).mpr h2))
    · have h01 : G.dist w x = 0 ∨ G.dist w x = 1 := by omega
      rcases h01 with h0 | h1
      · exact Or.inl (Finset.mem_insert.mpr (Or.inl (hconn.dist_eq_zero_iff.mp h0).symm))
      · exact Or.inr ((mem_distLayer G w 1 x).mpr h1)
  let toFun : V → Fin (1 + V2.card) ⊕ Fin V1.card := fun x ↦
    if hx : x ∈ L then Sum.inl (eL ⟨x, hx⟩)
    else Sum.inr (eR ⟨x, (hcovLR x).resolve_left hx⟩)
  let invFun : Fin (1 + V2.card) ⊕ Fin V1.card → V := fun y ↦
    match y with | Sum.inl i => (eL.symm i).1 | Sum.inr j => (eR.symm j).1
  refine
    { toEquiv :=
        { toFun := toFun, invFun := invFun
          left_inv := fun x ↦ by dsimp only [toFun, invFun]; by_cases hx : x ∈ L <;> simp [hx]
          right_inv := fun y ↦ by
            dsimp only [toFun, invFun]; rcases y with i | j
            · simp [(eL.symm i).2]
            · have hnot : (eR.symm j).1 ∉ L := fun h ↦ hdisjLR _ h (eR.symm j).2
              simp [hnot] }
      map_rel_iff' := ?_ }
  intro x y
  dsimp only [Equiv.coe_fn_mk, toFun]
  have hLA : ∀ z ∈ L, z ∈ A := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact hw
    · exact (dist_mod_two_eq_zero_iff hconn hbip hw z).mp (by rw [(mem_distLayer G w 2 z).mp hz2])
  have hRB : ∀ z ∈ V1, z ∈ B := fun z hz ↦
    (dist_mod_two_eq_one_iff hconn hbip hw z).mp (by rw [(mem_distLayer G w 1 z).mp hz])
  have hadjLR : ∀ a ∈ L, ∀ b ∈ V1, G.Adj a b := fun a ha b hb ↦ by
    rcases Finset.mem_insert.mp ha with haw | ha2
    · exact haw ▸ (mem_distLayer_one_iff G w b).mp hb
    · exact hadj_all a ha2 b hb
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp only [hx, hy, ↓reduceDIte]
  · exact ⟨fun h ↦ by simp at h, fun hadj ↦ False.elim (Set.disjoint_left.mp hbip.disjoint
      (hLA x hx) (hbip.mem_of_mem_adj (hLA y hy) hadj.symm))⟩
  · exact ⟨fun _ ↦ hadjLR x hx y ((hcovLR y).resolve_left hy), fun _ ↦ by simp⟩
  · exact ⟨fun _ ↦ (hadjLR y hy x ((hcovLR x).resolve_left hx)).symm, fun _ ↦ by simp⟩
  · exact ⟨fun h ↦ by simp at h, fun hadj ↦ False.elim (Set.disjoint_left.mp hbip.disjoint
      (hbip.mem_of_mem_adj' (hRB y ((hcovLR y).resolve_left hy)) hadj)
      (hRB x ((hcovLR x).resolve_left hx)))⟩

private lemma prod_rpow_const {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 < c) (w : α → ℝ) :
    ∏ i ∈ s, c ^ w i = c ^ ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hc]

/-- **BFS Layer Inequality (`eq:j-inequality`) & Equality Criterion**: in a connected nontrivial
bipartite graph `G` with `w ∈ A` maximizing `Nat.card (G.neighborSet ·)`,
`j(G - w) + lam * j(G - N[w]) ≤ j(G)`, and equality forces `G ≃g K_{a,b}` with `a, b ≥ 1`. -/
theorem bigraph_layer_ineq_step [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {w : V}
    (hw_max : ∀ v : V, Nat.card (G.neighborSet v) ≤ Nat.card (G.neighborSet w))
    (hw : w ∈ A) [Fintype {x : V // x ≠ w}] [Fintype {x : V // x ∉ G.closedNeighborSet w}]
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
        lam * bigraphUpperWithIso (G.deleteClosedNeighborhood w)
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ≤
        bigraphUpperWithIso G A B lam mu ∧
      (bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
          lam * bigraphUpperWithIso (G.deleteClosedNeighborhood w)
            (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
          bigraphUpperWithIso G A B lam mu →
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b))) := by
  classical
  let a : ℝ := 1 + lam
  let b : ℝ := 1 + mu
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hF_pos : ∀ x y : ℕ, 0 < F_edge a b x y := fun _ _ ↦
    F_edge_pos ha.le hb.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let d : V → ℕ := fun u ↦ Nat.card (G.neighborSet u)
  let D : ℕ := d w
  obtain ⟨v₀, hv₀⟩ := hconn.preconnected.exists_adj_of_nontrivial w
  have hD : 1 ≤ D := one_le_natCard_neighborSet_of_adj hv₀
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hV1_card : (distLayer G w 1).card = D := distLayer_one_card G w
  let s₁ : Finset V := layerDeadVertices G w 1
  let s₂ : Finset (V × V) := layerAdjPairs G w 2 1
  have hs1_sub : s₁ ⊆ distLayer G w 1 := fun v hv ↦ by
    rw [mem_layerDeadVertices] at hv; exact (mem_distLayer G w 1 v).mpr hv.1
  have hd1_sdiff_ne : ∀ v ∈ distLayer G w 1 \ s₁, ((d v - 1 : ℕ) : ℝ) ≠ 0 := fun v hv ↦ by
    have hv1d : G.dist w v = 1 := (mem_distLayer G w 1 v).mp (Finset.mem_sdiff.mp hv).1
    refine Nat.cast_ne_zero.mpr fun h0 ↦ (Finset.mem_sdiff.mp hv).2 ?_
    rw [mem_layerDeadVertices,
      fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one hconn hbip hw hv1d]
    exact ⟨hv1d, h0⟩
  let w₁ : V → ℝ := fun _ ↦ 1 / (D : ℝ)
  let w₂ : V × V → ℝ := fun p ↦ 1 / ((D : ℝ) * ((d p.2 - 1 : ℕ) : ℝ))
  have hw1_pos : ∀ v ∈ s₁, 0 < w₁ v := fun _ _ ↦ div_pos zero_lt_one hD_pos
  have hw2_pos : ∀ p ∈ s₂, 0 < w₂ p := fun p hp ↦ by
    have hs2 : 2 ≤ d p.2 := two_le_natCard_neighborSet_of_mem_E2 hconn hbip hw hp
    exact div_pos zero_lt_one (mul_pos hD_pos (Nat.cast_pos.mpr (by omega)))
  have hw_sum : ∑ v ∈ s₁, w₁ v + ∑ p ∈ s₂, w₂ p = 1 := by
    rw [sum_layerAdjPairs_2_1_eq_sum_V1_sdiff hconn hbip hw
      fun v ↦ 1 / ((D : ℝ) * ((d v - 1 : ℕ) : ℝ))]
    have hsdiff_eq : ∑ v ∈ distLayer G w 1 \ s₁,
        ((d v - 1 : ℕ) : ℝ) * (1 / ((D : ℝ) * ((d v - 1 : ℕ) : ℝ))) =
        ∑ v ∈ distLayer G w 1 \ s₁, w₁ v :=
      Finset.sum_congr rfl fun v hv ↦ by
        have hsub_ne := hd1_sdiff_ne v hv
        dsimp only [w₁]; field_simp [hD_pos.ne', hsub_ne]
    rw [hsdiff_eq, add_comm, Finset.sum_sdiff hs1_sub, Finset.sum_const, hV1_card, nsmul_eq_mul]
    field_simp [hD_pos.ne']
  have hbD_gt : 1 < b ^ D := one_lt_pow₀ hb (by omega)
  have hden1_pos : 0 < a + b ^ D - 1 := by linarith
  let x₁ : V → ℝ := fun _ ↦ b ^ D / (a + b ^ D - 1)
  let x₂ : V × V → ℝ := fun p ↦
    ((F_edge a b (d p.1) (d p.2 - 1 : ℕ) / F_edge a b (d p.1) (d p.2)) ^ (d p.2 - 1) /
      F_edge a b D (d p.2)) ^ D
  let y₁ : V → ℝ := fun _ ↦ (a - 1) / (a + b ^ D - 1)
  let y₂ : V × V → ℝ := fun p ↦ (a - 1) *
    (uFac a b D (fwdDegree G w p.1) (d p.1) ^ (((d p.2 : ℝ) - 1) / bwdDegree G w p.1) /
      (F_edge a b (d p.1) (d p.2) ^ (d p.2 - 1) * F_edge a b D (d p.2))) ^ D
  have hx1_nn : ∀ v ∈ s₁, 0 ≤ x₁ v := fun _ _ ↦ by positivity
  have hy1_nn : ∀ v ∈ s₁, 0 ≤ y₁ v := fun _ _ ↦ div_nonneg (by linarith) hden1_pos.le
  have hx2_nn : ∀ p ∈ s₂, 0 ≤ x₂ p := fun p _ ↦ pow_nonneg (div_nonneg
    (pow_nonneg (div_nonneg (hF_pos _ _).le (hF_pos _ _).le) _) (hF_pos _ _).le) D
  have hy2_nn : ∀ p ∈ s₂, 0 ≤ y₂ p := fun p _ ↦ mul_nonneg (by linarith) (pow_nonneg
    (div_nonneg (Real.rpow_nonneg (uFac_pos ha hb D _ _).le _)
      (mul_nonneg (pow_nonneg (hF_pos _ _).le _) (hF_pos _ _).le)) D)
  have hp_deg : ∀ p ∈ s₂, 2 ≤ d p.2 ∧ 1 ≤ bwdDegree G w p.1 ∧ bwdDegree G w p.1 ≤ d p.1 ∧
      d p.1 ≤ D ∧ d p.1 - bwdDegree G w p.1 = fwdDegree G w p.1 := fun p hp ↦ by
    have hpE := (mem_layerAdjPairs G w 2 1 p).mp hp
    have hs2 := two_le_natCard_neighborSet_of_mem_E2 hconn hbip hw hp
    have hrm1 := one_le_bwdDegree_of_one_le_dist hconn (by omega : 1 ≤ G.dist w p.1)
    have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw p.1
    change fwdDegree G w p.1 + bwdDegree G w p.1 = d p.1 at hsum
    exact ⟨hs2, hrm1, by omega, hw_max p.1, by omega⟩
  have hxy1 : ∀ v ∈ s₁, x₁ v + y₁ v = 1 := fun _ _ ↦ by
    dsimp only [x₁, y₁]; rw [← add_div]; field_simp [hden1_pos.ne']; ring
  have hxy2 : ∀ p ∈ s₂, x₂ p + y₂ p ≤ 1 := fun p hp ↦ by
    rcases hp_deg p hp with ⟨hs2, hrm1, hrmr, hrD, hrp⟩
    have hloc := edge_local_ineq_le ha hb hs2 hrm1 hrmr hrD
    dsimp only at hloc; dsimp only [x₂, y₂, uFac]; rwa [hrp] at hloc
  let T1 : ℝ := b ^ s₁.card * ∏ p ∈ s₂, F_edge a b (d p.1) (d p.2 - 1 : ℕ)
  let T2 : ℝ := lam * a ^ (layerDeadVertices G w 2).card *
    ∏ p ∈ layerAdjPairs G w 2 3,
      (F_edge a b (fwdDegree G w p.1) (d p.2) / F_edge a b (d p.1) (d p.2))
  let R : ℝ := (∏ v ∈ distLayer G w 1, F_edge a b D (d v)) *
    (∏ p ∈ s₂, F_edge a b (d p.1) (d p.2))
  have hR_pos : 0 < R :=
    mul_pos (Finset.prod_pos fun _ _ ↦ hF_pos _ _) (Finset.prod_pos fun _ _ ↦ hF_pos _ _)
  have hI1_deg : ∀ v ∈ s₁, d v = 1 := fun v hv ↦ by
    rw [mem_layerDeadVertices] at hv
    have hfwd := fwdDegree_eq_natCard_neighborSet_sub_one_of_dist_eq_one hconn hbip hw hv.1
    have hge1 : 1 ≤ d v :=
      one_le_natCard_neighborSet_of_adj (SimpleGraph.dist_eq_one_iff_adj.mp hv.1).symm
    change fwdDegree G w v = d v - 1 at hfwd; omega
  have hF_I1 : ∀ v ∈ s₁, F_edge a b D (d v) = (a + b ^ D - 1) ^ (1 / (D : ℝ)) := fun v hv ↦ by
    rw [hI1_deg v hv, F_edge_def]; simp
  have hV1_sdiff_eq : ∏ p ∈ s₂, F_edge a b D (d p.2) ^ (1 / ((d p.2 - 1 : ℕ) : ℝ)) =
      ∏ v ∈ distLayer G w 1 \ s₁, F_edge a b D (d v) := by
    rw [prod_layerAdjPairs_2_1_eq_prod_V1_sdiff hconn hbip hw
      fun v ↦ F_edge a b D (d v) ^ (1 / ((d v - 1 : ℕ) : ℝ))]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [← Real.rpow_natCast _ (d v - 1), ← Real.rpow_mul (hF_pos D (d v)).le,
      one_div_mul_cancel (hd1_sdiff_ne v hv), Real.rpow_one]
  have hP_V1 : (∏ v ∈ s₁, F_edge a b D (d v)) * (∏ v ∈ distLayer G w 1 \ s₁, F_edge a b D (d v)) =
      ∏ v ∈ distLayer G w 1, F_edge a b D (d v) := by
    rw [mul_comm, Finset.prod_sdiff hs1_sub]
  have hne_s1 : (∏ v ∈ s₁, F_edge a b D (d v)) ≠ 0 := (Finset.prod_pos fun _ _ ↦ hF_pos _ _).ne'
  have hne_sdiff : (∏ v ∈ distLayer G w 1 \ s₁, F_edge a b D (d v)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ hF_pos _ _).ne'
  have hne_E2 : (∏ p ∈ s₂, F_edge a b (d p.1) (d p.2)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ hF_pos _ _).ne'
  have hT1_div_R : T1 / R = (∏ v ∈ s₁, x₁ v ^ w₁ v) * (∏ p ∈ s₂, x₂ p ^ w₂ p) := by
    have hx1_pow : ∀ v ∈ s₁, x₁ v ^ w₁ v = b / F_edge a b D (d v) := fun v hv ↦ by
      dsimp only [x₁, w₁]
      rw [hF_I1 v hv, Real.div_rpow (pow_nonneg hb0.le D) hden1_pos.le,
        ← Real.rpow_natCast b D, ← Real.rpow_mul hb0.le, mul_one_div_cancel hD_pos.ne',
        Real.rpow_one]
    have hx2_pow : ∀ p ∈ s₂, x₂ p ^ w₂ p =
        (F_edge a b (d p.1) (d p.2 - 1 : ℕ) / F_edge a b (d p.1) (d p.2)) /
          F_edge a b D (d p.2) ^ (1 / ((d p.2 - 1 : ℕ) : ℝ)) := fun p hp ↦
      rpow_inv_mul_eq_x2 (hF_pos _ _).le (hF_pos _ _) (hF_pos _ _) hD
        (Nat.le_sub_one_of_lt (hp_deg p hp).1)
    rw [Finset.prod_congr rfl hx1_pow, Finset.prod_congr rfl hx2_pow, Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_div_distrib, Finset.prod_div_distrib, hV1_sdiff_eq]
    dsimp only [T1, R]; rw [← hP_V1]; field_simp [hne_s1, hne_sdiff, hne_E2]
  have hT2_stepA : T2 ≤ (a - 1) * ∏ u ∈ distLayer G w 2, uFac a b D (fwdDegree G w u) (d u) := by
    have hprod_E3 : ∏ p ∈ layerAdjPairs G w 2 3,
          (F_edge a b (fwdDegree G w p.1) (d p.2) / F_edge a b (d p.1) (d p.2)) ≤
        ∏ p ∈ layerAdjPairs G w 2 3,
          (F_edge a b (fwdDegree G w p.1) D / F_edge a b (d p.1) D) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (hF_pos _ _).le (hF_pos _ _).le)
        fun p hp ↦ ?_
      have hpE := (mem_layerAdjPairs G w 2 3 p).mp hp
      have hfwd1 := one_le_fwdDegree_of_mem_E3 hp
      have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw p.1
      change fwdDegree G w p.1 + bwdDegree G w p.1 = d p.1 at hsum
      have hdz1 := one_le_natCard_neighborSet_of_adj hpE.2.2.symm
      exact F_edge_ratio_le_right ha hb (Nat.cast_pos.mpr hfwd1)
        (Nat.cast_le.mpr (by omega : fwdDegree G w p.1 ≤ d p.1))
        (Nat.cast_pos.mpr hdz1) (Nat.cast_le.mpr (hw_max p.2))
    rw [prod_layerAdjPairs_2_3_eq_prod_V2 G w
      (fun u ↦ F_edge a b (fwdDegree G w u) D / F_edge a b (d u) D)] at hprod_E3
    have hI2_sub : layerDeadVertices G w 2 ⊆ distLayer G w 2 := fun u hu ↦ by
      rw [mem_layerDeadVertices] at hu; exact (mem_distLayer G w 2 u).mpr hu.1
    have hsplit_V2 : a ^ (layerDeadVertices G w 2).card *
        ∏ u ∈ distLayer G w 2,
          (F_edge a b (fwdDegree G w u) D / F_edge a b (d u) D) ^ fwdDegree G w u =
        ∏ u ∈ distLayer G w 2, uFac a b D (fwdDegree G w u) (d u) := by
      rw [← Finset.prod_sdiff hI2_sub]
      have hprod_I2 : ∏ u ∈ layerDeadVertices G w 2,
          (F_edge a b (fwdDegree G w u) D / F_edge a b (d u) D) ^ fwdDegree G w u = 1 :=
        Finset.prod_eq_one fun u hu ↦ by
          rw [(mem_layerDeadVertices G w 2 u).mp hu |>.2, pow_zero]
      have ha_prod : a ^ (layerDeadVertices G w 2).card =
          ∏ u ∈ layerDeadVertices G w 2, uFac a b D (fwdDegree G w u) (d u) := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun u hu ↦ by
          rw [(mem_layerDeadVertices G w 2 u).mp hu |>.2, uFac_zero_fwd ha hD]
      have hsdiff_eq : ∏ u ∈ distLayer G w 2 \ layerDeadVertices G w 2,
            (F_edge a b (fwdDegree G w u) D / F_edge a b (d u) D) ^ fwdDegree G w u =
          ∏ u ∈ distLayer G w 2 \ layerDeadVertices G w 2,
            uFac a b D (fwdDegree G w u) (d u) :=
        Finset.prod_congr rfl fun u hu ↦ by
          have hu2 := (mem_distLayer G w 2 u).mp (Finset.mem_sdiff.mp hu).1
          have hfwd1 : 1 ≤ fwdDegree G w u := by
            by_contra h0
            exact (Finset.mem_sdiff.mp hu).2 ((mem_layerDeadVertices G w 2 u).mpr ⟨hu2, by omega⟩)
          exact (uFac_pos_fwd ha hb hD hfwd1 (d u)).symm
      rw [hprod_I2, mul_one, hsdiff_eq, mul_comm, ha_prod, Finset.prod_sdiff hI2_sub]
    have hlam_eq : lam = a - 1 := by dsimp [a]; ring
    dsimp only [T2]; rw [hlam_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_E3 (pow_nonneg ha0.le _))
      (by linarith)).trans_eq (by rw [hsplit_V2])
  let rhs_y : ℝ := (∏ v ∈ s₁, y₁ v ^ w₁ v) * (∏ p ∈ s₂, y₂ p ^ w₂ p)
  have hT2_ub_div_R :
      ((a - 1) * ∏ u ∈ distLayer G w 2, uFac a b D (fwdDegree G w u) (d u)) / R = rhs_y := by
    have ha1_pos : 0 < a - 1 := by linarith
    have ha1_split : a - 1 = (∏ v ∈ s₁, (a - 1) ^ w₁ v) * (∏ p ∈ s₂, (a - 1) ^ w₂ p) := by
      rw [prod_rpow_const s₁ ha1_pos w₁, prod_rpow_const s₂ ha1_pos w₂,
        ← Real.rpow_add ha1_pos, hw_sum, Real.rpow_one]
    have hu_split : ∏ u ∈ distLayer G w 2, uFac a b D (fwdDegree G w u) (d u) =
        ∏ p ∈ s₂, uFac a b D (fwdDegree G w p.1) (d p.1) ^ (1 / (bwdDegree G w p.1 : ℝ)) := by
      rw [prod_layerAdjPairs_2_1_eq_prod_V2 G w
        (fun u ↦ uFac a b D (fwdDegree G w u) (d u) ^ (1 / (bwdDegree G w u : ℝ)))]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hu2 := (mem_distLayer G w 2 u).mp hu
      have hb1 := one_le_bwdDegree_of_one_le_dist hconn (by omega : 1 ≤ G.dist w u)
      rw [← Real.rpow_natCast _ (bwdDegree G w u), ← Real.rpow_mul (uFac_pos ha hb D _ _).le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hy1_pow : ∀ v ∈ s₁, y₁ v ^ w₁ v = (a - 1) ^ w₁ v / F_edge a b D (d v) := fun v hv ↦ by
      dsimp only [y₁, w₁]; rw [Real.div_rpow ha1_pos.le hden1_pos.le, hF_I1 v hv]
    have hy2_pow : ∀ p ∈ s₂, y₂ p ^ w₂ p = (a - 1) ^ w₂ p *
        (uFac a b D (fwdDegree G w p.1) (d p.1) ^ (1 / (bwdDegree G w p.1 : ℝ)) /
          (F_edge a b (d p.1) (d p.2) * F_edge a b D (d p.2) ^ (1 / ((d p.2 - 1 : ℕ) : ℝ)))) :=
      fun p hp ↦ by
        rcases hp_deg p hp with ⟨hs2, _, _, _, _⟩
        have hU_pos : 0 < uFac a b D (fwdDegree G w p.1) (d p.1) ^
            (1 / (bwdDegree G w p.1 : ℝ)) :=
          Real.rpow_pos_of_pos (uFac_pos ha hb D _ _) _
        have hU_pow : (uFac a b D (fwdDegree G w p.1) (d p.1) ^
            (1 / (bwdDegree G w p.1 : ℝ))) ^ ((d p.2 - 1 : ℕ) : ℝ) =
            uFac a b D (fwdDegree G w p.1) (d p.1) ^ (((d p.2 : ℝ) - 1) / bwdDegree G w p.1) := by
          rw [← Real.rpow_mul (uFac_pos ha hb D _ _).le, Nat.cast_sub (by omega), Nat.cast_one]
          congr 1; ring
        dsimp only [y₂, w₂]; rw [← hU_pow]
        exact rpow_inv_mul_eq_y2 ha1_pos hU_pos (hF_pos _ _) (hF_pos _ _) hD (by omega)
    dsimp only [rhs_y, R]
    rw [Finset.prod_congr rfl hy1_pow, Finset.prod_congr rfl hy2_pow, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_mul_distrib, hV1_sdiff_eq,
      ← hP_V1, hu_split]
    conv_lhs => rw [ha1_split]
    field_simp [hne_s1, hne_sdiff, hne_E2]
  have ham1 : (∏ v ∈ s₁, x₁ v ^ w₁ v) * (∏ p ∈ s₂, x₂ p ^ w₂ p) ≤
      ∑ v ∈ s₁, w₁ v * x₁ v + ∑ p ∈ s₂, w₂ p * x₂ p :=
    weighted_am_gm_finset s₁ s₂ w₁ w₂ x₁ x₂ (fun v hv ↦ (hw1_pos v hv).le)
      (fun p hp ↦ (hw2_pos p hp).le) hw_sum hx1_nn hx2_nn
  have ham2 : rhs_y ≤ ∑ v ∈ s₁, w₁ v * y₁ v + ∑ p ∈ s₂, w₂ p * y₂ p :=
    weighted_am_gm_finset s₁ s₂ w₁ w₂ y₁ y₂ (fun v hv ↦ (hw1_pos v hv).le)
      (fun p hp ↦ (hw2_pos p hp).le) hw_sum hy1_nn hy2_nn
  have hsum_le : (∑ v ∈ s₁, w₁ v * x₁ v + ∑ p ∈ s₂, w₂ p * x₂ p) +
      (∑ v ∈ s₁, w₁ v * y₁ v + ∑ p ∈ s₂, w₂ p * y₂ p) ≤ 1 := by
    have hrew : (∑ v ∈ s₁, w₁ v * x₁ v + ∑ p ∈ s₂, w₂ p * x₂ p) +
        (∑ v ∈ s₁, w₁ v * y₁ v + ∑ p ∈ s₂, w₂ p * y₂ p) =
        ∑ v ∈ s₁, w₁ v * (x₁ v + y₁ v) + ∑ p ∈ s₂, w₂ p * (x₂ p + y₂ p) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    rw [hrew]
    refine (add_le_add (Finset.sum_le_sum fun v hv ↦ by rw [hxy1 v hv])
      (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hxy2 p hp)
        (hw2_pos p hp).le)).trans_eq ?_
    simp only [mul_one]; exact hw_sum
  have hT2_div : T2 / R ≤ rhs_y := hT2_ub_div_R ▸ div_le_div_of_nonneg_right hT2_stepA hR_pos.le
  have hT_le : T1 + T2 ≤ R := (div_le_one hR_pos).mp (by rw [add_div, hT1_div_R]; linarith)
  have hlayer_le :
      bigraphUpperWithIso (G.deleteVertex w) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu +
        lam * bigraphUpperWithIso (G.deleteClosedNeighborhood w)
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ≤
        bigraphUpperWithIso G A B lam mu := by
    rw [bigraphUpperWithIso_layer_le_iff hconn hbip hw hlam.le hmu.le]
    have h := hT_le; dsimp only [T1, T2, R, a, b, d, D, s₁, s₂] at h
    simpa only [F_edge_def, Real.rpow_natCast] using h
  refine ⟨hlayer_le, fun heq ↦ ?_⟩
  rw [bigraphUpperWithIso_layer_eq_iff hconn hbip hw hlam.le hmu.le] at heq
  have hT_eq : T1 + T2 = R := by
    dsimp only [T1, T2, R, a, b, d, D, s₁, s₂]; simpa only [F_edge_def, Real.rpow_natCast] using heq
  have hT_div_eq : (T1 + T2) / R = 1 := by rw [hT_eq, div_self hR_pos.ne']
  rw [add_div, hT1_div_R] at hT_div_eq
  have ham2_eq : rhs_y = ∑ v ∈ s₁, w₁ v * y₁ v + ∑ p ∈ s₂, w₂ p * y₂ p := by linarith
  have hsum_s2_eq : ∑ p ∈ s₂, w₂ p * (x₂ p + y₂ p) = ∑ p ∈ s₂, w₂ p * 1 := by
    have hsum1 : ∑ v ∈ s₁, w₁ v * (x₁ v + y₁ v) = ∑ v ∈ s₁, w₁ v * 1 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hxy1 v hv]
    have htot : (∑ v ∈ s₁, w₁ v * (x₁ v + y₁ v)) + ∑ p ∈ s₂, w₂ p * (x₂ p + y₂ p) =
        ∑ v ∈ s₁, w₁ v * 1 + ∑ p ∈ s₂, w₂ p * 1 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hhw : ∑ v ∈ s₁, w₁ v * 1 + ∑ p ∈ s₂, w₂ p * 1 = 1 := by
        simp only [mul_one]; exact hw_sum
      linarith
    linarith
  have h_s2_one : ∀ p ∈ s₂, d p.1 = D ∧ bwdDegree G w p.1 = D := fun p hp ↦ by
    have hpt := (Finset.sum_eq_sum_iff_of_le (s := s₂)
      (fun q hq ↦ mul_le_mul_of_nonneg_left (hxy2 q hq) (hw2_pos q hq).le)).mp hsum_s2_eq p hp
    have hxy_eq : x₂ p + y₂ p = 1 := mul_left_cancel₀ (hw2_pos p hp).ne' hpt
    rcases hp_deg p hp with ⟨hs2, hrm1, hrmr, hrD, hrp⟩
    have hiff := edge_local_ineq_eq_one_iff ha hb hs2 hrm1 hrmr hrD
    dsimp only at hiff; dsimp only [x₂, y₂, uFac] at hxy_eq; rw [hrp] at hiff
    exact hiff.mp hxy_eq
  have h_not_both : s₂ = ∅ ∨ s₁ = ∅ := by
    by_contra hboth
    rcases not_or.mp hboth with ⟨hs2_ne, hs1_ne⟩
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hs2_ne
    obtain ⟨v₁, hv1⟩ := Finset.nonempty_iff_ne_empty.mpr hs1_ne
    have hconst := (weighted_am_gm_finset_eq_iff s₁ s₂ w₁ w₂ y₁ y₂
      hw1_pos hw2_pos hw_sum hy1_nn hy2_nn).mp ham2_eq
    rcases h_s2_one p hp with ⟨hd_eq, hbwd_eq⟩
    have hfwd_eq : fwdDegree G w p.1 = 0 := by
      have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw p.1
      change fwdDegree G w p.1 + bwdDegree G w p.1 = d p.1 at hsum; omega
    have hs2 : 2 ≤ d p.2 := (hp_deg p hp).1
    set s : ℕ := d p.2 with hs_def
    have hden2_pos : 0 < a ^ s + b ^ D - 1 := by
      linarith [one_lt_pow₀ ha (by omega : s ≠ 0), hbD_gt]
    have hF_pow : (F_edge a b D s ^ (s - 1) * F_edge a b D s) ^ D = a ^ s + b ^ D - 1 := by
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hpow_sd : (s - 1) * D + D = s * D := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (by omega))]
      rw [mul_pow, ← pow_mul, ← pow_add, hpow_sd, F_edge_def, Real.rpow_natCast, Real.rpow_natCast,
        ← Real.rpow_natCast ((a ^ s + b ^ D - 1) ^ _) (s * D), ← Real.rpow_mul hden2_pos.le,
        Nat.cast_mul, mul_comm (D : ℝ), one_div_mul_cancel (mul_ne_zero hs_pos.ne' hD_pos.ne'),
        Real.rpow_one]
    have hu_pow : (a ^ (((s : ℝ) - 1) / D)) ^ D = a ^ (s - 1 : ℕ) := by
      rw [← Real.rpow_natCast _ D, ← Real.rpow_mul ha0.le, div_mul_cancel₀ _ hD_pos.ne',
        ← Nat.cast_one, ← Nat.cast_sub (by omega), Real.rpow_natCast]
    have hy2_val : y₂ p = (a - 1) * a ^ (s - 1 : ℕ) / (a ^ s + b ^ D - 1) := by
      dsimp only [y₂]
      rw [← hs_def, hfwd_eq, uFac_zero_fwd ha hD, hd_eq, hbwd_eq, div_pow, hu_pow, hF_pow,
        mul_div_assoc']
    have hpow : a ^ s = a ^ (s - 1 : ℕ) * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have has_gt : 1 < a ^ (s - 1 : ℕ) := one_lt_pow₀ ha (by omega : s - 1 ≠ 0)
    have hnum_lt : (a - 1) * (a ^ s + b ^ D - 1) <
        ((a - 1) * a ^ (s - 1 : ℕ)) * (a + b ^ D - 1) := by
      have hdiff : ((a - 1) * a ^ (s - 1 : ℕ)) * (a + b ^ D - 1) - (a - 1) * (a ^ s + b ^ D - 1) =
          (a - 1) * (a ^ (s - 1 : ℕ) - 1) * (b ^ D - 1) := by rw [hpow]; ring
      have hpos : 0 < (a - 1) * (a ^ (s - 1 : ℕ) - 1) * (b ^ D - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have hlt_y : y₁ v₁ < y₂ p := by
      rw [show y₁ v₁ = (a - 1) / (a + b ^ D - 1) from rfl, hy2_val,
        div_lt_div_iff₀ hden1_pos hden2_pos]
      exact hnum_lt
    exact hlt_y.ne (hconst.2.2 v₁ hv1 p hp)
  have hex_e2 : ∀ u ∈ distLayer G w 2, ∃ v, (u, v) ∈ s₂ := fun u hu ↦ by
    have hu2 := (mem_distLayer G w 2 u).mp hu
    have hb1 := one_le_bwdDegree_of_one_le_dist hconn (by omega : 1 ≤ G.dist w u)
    rw [bwdDegree_def] at hb1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)
    rcases Finset.mem_filter.mp hv with ⟨_, huv, hv1⟩
    exact ⟨v, (mem_layerAdjPairs G w 2 1 (u, v)).mpr ⟨hu2, by dsimp only; omega, huv⟩⟩
  rcases h_not_both with hs2_empty | _
  · have hdist1 : ∀ x : V, G.dist w x ≤ 2 := fun x ↦ by
      by_contra hx
      obtain ⟨u, v, hu2, hv1, huv⟩ := exists_E2_of_two_le_dist (by omega : 2 ≤ G.dist w x)
      have hmem : (u, v) ∈ s₂ := (mem_layerAdjPairs G w 2 1 (u, v)).mpr ⟨hu2, hv1, huv⟩
      rw [hs2_empty] at hmem; simp at hmem
    have hadj_all : ∀ u ∈ distLayer G w 2, ∀ v ∈ distLayer G w 1, G.Adj u v := fun u hu ↦ by
      obtain ⟨v, hv⟩ := hex_e2 u hu; rw [hs2_empty] at hv; simp at hv
    refine ⟨1 + (distLayer G w 2).card, (distLayer G w 1).card, by omega,
      hV1_card.symm ▸ hD, ⟨completeBipartiteIsoOfLayers hconn hbip hw hdist1 hadj_all⟩⟩
  · have hV2_deg : ∀ u ∈ distLayer G w 2, bwdDegree G w u = D ∧ fwdDegree G w u = 0 :=
      fun u hu ↦ by
        obtain ⟨v, hv⟩ := hex_e2 u hu
        rcases h_s2_one (u, v) hv with ⟨hd_eq, hbwd_eq⟩
        have hsum := fwdDegree_add_bwdDegree_eq_natCard_neighborSet hconn hbip hw u
        change fwdDegree G w u + bwdDegree G w u = d u at hsum
        exact ⟨hbwd_eq, by dsimp only at hd_eq hbwd_eq; omega⟩
    have hdist2 : ∀ x : V, G.dist w x ≤ 2 := fun x ↦ by
      by_contra hx
      obtain ⟨u, z, hu2, hz3, huz⟩ := exists_E3_of_three_le_dist (by omega : 3 ≤ G.dist w x)
      have hfwd_pos : 1 ≤ fwdDegree G w u := one_le_fwdDegree_of_mem_E3
        ((mem_layerAdjPairs G w 2 3 (u, z)).mpr ⟨hu2, hz3, huz⟩)
      have hfwd0 := (hV2_deg u ((mem_distLayer G w 2 u).mpr hu2)).2
      omega
    have hadj_all : ∀ u ∈ distLayer G w 2, ∀ v ∈ distLayer G w 1, G.Adj u v := fun u hu ↦ by
      let S_u := Finset.univ.filter fun v : V ↦ G.Adj u v ∧ G.dist w v + 1 = G.dist w u
      have hsub : S_u ⊆ distLayer G w 1 := fun v hv ↦ by
        have hu2 := (mem_distLayer G w 2 u).mp hu
        rcases Finset.mem_filter.mp hv with ⟨_, _, hv1⟩
        exact (mem_distLayer G w 1 v).mpr (by omega)
      have hcard : (distLayer G w 1).card ≤ S_u.card := by
        have hS_eq : S_u.card = bwdDegree G w u := by rw [bwdDegree_def]
        rw [hV1_card, hS_eq, (hV2_deg u hu).1]
      intro v hv
      rw [← Finset.eq_of_subset_of_card_le hsub hcard] at hv
      exact (Finset.mem_filter.mp hv).2.1
    refine ⟨1 + (distLayer G w 2).card, (distLayer G w 1).card, by omega,
      hV1_card.symm ▸ hD, ⟨completeBipartiteIsoOfLayers hconn hbip hw hdist2 hadj_all⟩⟩

end BFSLayerStep

/-! ### 3. Main Sah–Sawhney–Stoner–Zhao Upper-Bound Theorems -/

section MainUpperBounds

variable {V : Type*}

private lemma indepFinsets_eq_filter_powerset [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun I : Finset V ↦ G.IsIndepSet (I : Set V)] :
    (Finset.univ : Finset V).powerset.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V)) =
      G.indepFinsets := by
  ext I; simp

private lemma biweightedIndepSum_pos [Fintype V] (G : SimpleGraph V) (A B : Set V)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 < biweightedIndepSum G A B lam mu := by
  classical
  rw [biweightedIndepSum_def, indepFinsets_eq_filter_powerset]
  have h1 : (1 : ℝ) ≤ ∑ I ∈ G.indepFinsets,
      lam ^ (I.filter (· ∈ A)).card * mu ^ (I.filter (· ∈ B)).card := by
    simpa using Finset.single_le_sum (f := fun I : Finset V ↦
      lam ^ (I.filter (· ∈ A)).card * mu ^ (I.filter (· ∈ B)).card)
      (fun I _ ↦ mul_nonneg (pow_nonneg hlam _) (pow_nonneg hmu _))
      (by simp : (∅ : Finset V) ∈ G.indepFinsets)
  linarith

private lemma biweightedIndepSum_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (A B : Set V) (lam mu : ℝ) : biweightedIndepSum G A B lam mu = 1 := by
  classical
  rw [biweightedIndepSum_def, indepFinsets_eq_filter_powerset]
  have hind : G.indepFinsets = {∅} := by ext I; simp [Finset.eq_empty_of_isEmpty I]
  rw [hind, Finset.sum_singleton]; simp

private lemma bigraphUpperWithIso_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (A B : Set V) (lam mu : ℝ) : bigraphUpperWithIso G A B lam mu = 1 := by
  rw [bigraphUpperWithIso_def, isolatedCountIn_def, isolatedCountIn_def,
    Finset.univ_eq_empty, Finset.filter_empty, Finset.filter_empty, Finset.card_empty,
    pow_zero, pow_zero, mul_one, one_mul, bigraphUpperProd_isEmpty]

private lemma isDisjointUnionOfCompleteBipartiteOrIsolated_isEmpty [IsEmpty V]
    (G : SimpleGraph V) : IsDisjointUnionOfCompleteBipartiteOrIsolated G := by
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_iff]
  exact fun C ↦ C.ind isEmptyElim

private def connectedIsoComponent {G : SimpleGraph V} (hconn : G.Connected) (v₀ : V) :
    G ≃g (G.connectedComponentMk v₀).toSimpleGraph where
  toEquiv :=
    { toFun := fun u ↦ ⟨u, (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hconn.preconnected u v₀))⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by intro x y; simp [ConnectedComponent.toSimpleGraph_adj]

private lemma isDisjointUnionOfCompleteBipartiteOrIsolated_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsDisjointUnionOfCompleteBipartiteOrIsolated G ↔
      Subsingleton V ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_iff]
  constructor
  · intro h
    obtain ⟨v₀⟩ := hconn.nonempty
    have iso := connectedIsoComponent hconn v₀
    rcases h (G.connectedComponentMk v₀) with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
    · exact Or.inl ((subsingleton_iff_of_iso iso).mpr hsub)
    · exact Or.inr ⟨a, b, ha, hb, ⟨iso.trans ψ⟩⟩
  · intro h K
    refine K.ind (fun v₀ ↦ ?_)
    have iso := connectedIsoComponent hconn v₀
    rcases h with hsub | ⟨a, b, ha, hb, ⟨ψ⟩⟩
    · exact Or.inl ((subsingleton_iff_of_iso iso).mp hsub)
    · exact Or.inr ⟨a, b, ha, hb, ⟨iso.symm.trans ψ⟩⟩

private lemma isDisjointUnionOfCompleteBipartiteOrIsolated_iff_forall_component
    {G : SimpleGraph V} :
    IsDisjointUnionOfCompleteBipartiteOrIsolated G ↔
      ∀ C : G.ConnectedComponent, IsDisjointUnionOfCompleteBipartiteOrIsolated C.toSimpleGraph := by
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_iff]
  refine forall_congr' fun C ↦ ?_
  rw [isDisjointUnionOfCompleteBipartiteOrIsolated_of_connected C.connected_toSimpleGraph]

private lemma biweightedIndepSum_eq_bigraphUpperWithIso_of_subsingleton [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hsub : Subsingleton V) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) (lam mu : ℝ) :
    biweightedIndepSum G A B lam mu = bigraphUpperWithIso G A B lam mu := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hmemA : ∀ {A' B' : Set V} {lam' mu' : ℝ}, G.IsBipartiteWith A' B' → v₀ ∈ A' →
      biweightedIndepSum G A' B' lam' mu' = bigraphUpperWithIso G A' B' lam' mu' := by
    intro A' B' lam' mu' hbip' hvA
    have hvB : v₀ ∉ B' := Set.disjoint_left.mp hbip'.disjoint hvA
    have huniv : (Finset.univ : Finset V) = {v₀} := by ext v; simp [Subsingleton.elim v v₀]
    have hind : G.indepFinsets = {∅, {v₀}} := by
      ext I; simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Finset.subset_singleton_iff.mp fun x _ ↦
          Finset.mem_singleton.mpr (Subsingleton.elim x v₀), ?_⟩
      rintro (rfl | rfl) x hx y hy hxy
      · simp at hx
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy
    have hbw : biweightedIndepSum G A' B' lam' mu' = 1 + lam' := by
      rw [biweightedIndepSum_def, indepFinsets_eq_filter_powerset, hind,
        Finset.sum_pair (fun h ↦ Finset.singleton_ne_empty v₀ h.symm)]
      have hAfilt : ({v₀} : Finset V).filter (· ∈ A') = {v₀} := by
        rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hvA h)]
      have hBfilt : ({v₀} : Finset V).filter (· ∈ B') = ∅ := by
        rw [Finset.filter_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hvB)]
      simp [hAfilt, hBfilt]
    have hns : G.neighborSet v₀ = ∅ := by
      ext x; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ G.ne_of_adj hadj (Subsingleton.elim v₀ x)
    have hisoA : isolatedCountIn G A' = 1 := by
      rw [isolatedCountIn_def, huniv, Finset.filter_singleton,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hns, hvA⟩ h), Finset.card_singleton]
    have hisoB : isolatedCountIn G B' = 0 := by
      rw [isolatedCountIn_def, huniv, Finset.filter_singleton,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hvB), Finset.card_empty]
    have hedge : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he; induction e with | h x y =>
      exact G.ne_of_adj (G.mem_edgeFinset.mp he) (Subsingleton.elim x y)
    rw [hbw, bigraphUpperWithIso_def, hisoA, hisoB, bigraphUpperProd_def, hedge,
      Finset.prod_empty, pow_one, pow_zero, mul_one, mul_one]
  rcases (Set.mem_union v₀ A B).mp (hcov ▸ Set.mem_univ v₀) with hvA | hvB
  · exact hmemA hbip hvA
  · rw [← biweightedIndepSum_swap, ← bigraphUpperWithIso_swap hbip]
    exact hmemA hbip.symm hvB

private lemma prod_le_prod_iff_of_pos {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hle : ∀ i, f i ≤ g i) :
    ∏ i, f i ≤ ∏ i, g i ∧ (∏ i, f i = ∏ i, g i ↔ ∀ i, f i = g i) := by
  classical
  have hprod_le : ∏ i, f i ≤ ∏ i, g i :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hf i).le) (fun i _ ↦ hle i)
  refine ⟨hprod_le, ⟨fun heq i₀ ↦ ?_, fun hall ↦ Finset.prod_congr rfl fun i _ ↦ hall i⟩⟩
  by_contra hne
  have hlt : f i₀ < g i₀ := lt_of_le_of_ne (hle i₀) hne
  have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, f i := Finset.prod_pos fun i _ ↦ hf i
  have hrest_le : ∏ i ∈ Finset.univ.erase i₀, f i ≤ ∏ i ∈ Finset.univ.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hf i).le) (fun i _ ↦ hle i)
  have hprod_lt : ∏ i, f i < ∏ i, g i := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₀)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le ((hf i₀).trans hlt).le)
  exact hprod_lt.ne heq

private lemma bigraph_upper_with_iso_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Set V},
      Fintype.card V ≤ n → G.IsBipartiteWith A B → A ∪ B = Set.univ →
      ∀ {lam mu : ℝ}, 0 < lam → 0 < mu →
        biweightedIndepSum G A B lam mu ≤ bigraphUpperWithIso G A B lam mu ∧
          (biweightedIndepSum G A B lam mu = bigraphUpperWithIso G A B lam mu ↔
            IsDisjointUnionOfCompleteBipartiteOrIsolated G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G A B hn hbip hcov lam mu hlam hmu
    by_cases hemp : IsEmpty V
    · rw [biweightedIndepSum_isEmpty, bigraphUpperWithIso_isEmpty]
      exact ⟨le_rfl, ⟨fun _ ↦ isDisjointUnionOfCompleteBipartiteOrIsolated_isEmpty G, fun _ ↦ rfl⟩⟩
    have _ : Nonempty V := not_isEmpty_iff.mp hemp
    by_cases hconn : G.Connected
    · by_cases hsub : Subsingleton V
      · have heq := biweightedIndepSum_eq_bigraphUpperWithIso_of_subsingleton
          hconn hsub hbip hcov lam mu
        exact ⟨heq.le, ⟨fun _ ↦ (isDisjointUnionOfCompleteBipartiteOrIsolated_of_connected
          hconn).mpr (Or.inl hsub), fun _ ↦ heq⟩⟩
      · have _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
        classical
        obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image Finset.univ
          (fun v : V ↦ Nat.card (G.neighborSet v)) Finset.univ_nonempty
        have hstep : ∀ {A' B' : Set V} {lam' mu' : ℝ},
            G.IsBipartiteWith A' B' → A' ∪ B' = Set.univ →
            0 < lam' → 0 < mu' → w ∈ A' →
            biweightedIndepSum G A' B' lam' mu' ≤ bigraphUpperWithIso G A' B' lam' mu' ∧
              (biweightedIndepSum G A' B' lam' mu' = bigraphUpperWithIso G A' B' lam' mu' ↔
                IsDisjointUnionOfCompleteBipartiteOrIsolated G) := by
          intro A' B' lam' mu' hbip' hcov' hlam' hmu' hw'
          have h1 := ih _ (Nat.lt_of_lt_of_le (Fintype.card_subtype_lt (x := w) (by simp)) hn)
            le_rfl (isBipartiteWith_deleteVertex hbip' w) (preimage_val_union_eq_univ hcov' _)
            hlam' hmu'
          have h2 := ih _ (Nat.lt_of_lt_of_le (Fintype.card_subtype_lt (x := w) (by simp)) hn)
            le_rfl (isBipartiteWith_deleteClosedNeighborhood hbip' w)
            (preimage_val_union_eq_univ hcov' _) hlam' hmu'
          have hrec := biweightedIndepSum_eq_deleteVertex_add_mul_deleteClosedNeighborhood
            G w hbip' hw' lam' mu'
          have hlay := bigraph_layer_ineq_step hconn hbip' (fun v ↦ hw_max v (Finset.mem_univ v))
            hw' hlam' hmu'
          have h2m := mul_le_mul_of_nonneg_left h2.1 hlam'.le
          refine ⟨by linarith [hrec, h1.1, h2m, hlay.1], ⟨fun heq ↦ ?_, fun hdisj ↦ ?_⟩⟩
          · obtain ⟨a, b, ha, hb, hiso⟩ := hlay.2 (by linarith [hrec, h1.1, h2m, hlay.1])
            exact (isDisjointUnionOfCompleteBipartiteOrIsolated_of_connected hconn).mpr
              (Or.inr ⟨a, b, ha, hb, hiso⟩)
          · rcases (isDisjointUnionOfCompleteBipartiteOrIsolated_of_connected hconn).mp hdisj with
              hsub' | ⟨a, b, ha, hb, hiso⟩
            · exact absurd hsub' hsub
            · exact bigraphUpperWithIso_completeBipartiteGraph_eq hbip' hcov' ha hb hiso
                hlam'.le hmu'.le
        rcases (Set.mem_union w A B).mp (hcov ▸ Set.mem_univ w) with hwA | hwB
        · exact hstep hbip hcov hlam hmu hwA
        · rw [← biweightedIndepSum_swap, ← bigraphUpperWithIso_swap hbip]
          exact hstep hbip.symm (Set.union_comm A B ▸ hcov) hmu hlam hwB
    · classical
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
      have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C < Fintype.card V := fun C ↦ by
        by_contra hle
        have hs : (Finset.univ.image (Subtype.val : C → V)).card = Fintype.card C := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
        have hle_univ : (Finset.univ.image (Subtype.val : C → V)).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        have huniv : Finset.univ.image (Subtype.val : C → V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by omega)
        have hsurj : ∀ v : V, v ∈ C := fun v ↦ by
          have hv : v ∈ Finset.univ.image (Subtype.val : C → V) := huniv ▸ Finset.mem_univ v
          rcases Finset.mem_image.mp hv with ⟨⟨y, hy⟩, _, rfl⟩
          exact hy
        exact hconn ⟨fun x y ↦ C.reachable_of_mem_supp (hsurj x) (hsurj y)⟩
      have hcomp : ∀ C : G.ConnectedComponent,
          biweightedIndepSum C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ≤
            bigraphUpperWithIso C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ∧
          (biweightedIndepSum C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu =
              bigraphUpperWithIso C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu ↔
            IsDisjointUnionOfCompleteBipartiteOrIsolated C.toSimpleGraph) := fun C ↦
        ih _ (Nat.lt_of_lt_of_le (hcomp_lt C) hn) le_rfl (isBipartiteWith_toSimpleGraph hbip C)
          (preimage_val_union_eq_univ hcov _) hlam hmu
      have hprod := prod_le_prod_iff_of_pos
        (f := fun C : G.ConnectedComponent ↦
          biweightedIndepSum C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu)
        (g := fun C : G.ConnectedComponent ↦
          bigraphUpperWithIso C.toSimpleGraph (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) lam mu)
        (fun C ↦ biweightedIndepSum_pos C.toSimpleGraph _ _ hlam.le hmu.le)
        (fun C ↦ (hcomp C).1)
      rw [← biweightedIndepSum_eq_prod_connectedComponent G A B lam mu,
        ← bigraphUpperWithIso_eq_prod_connectedComponent G A B lam mu] at hprod
      refine ⟨hprod.1, hprod.2.trans ?_⟩
      simp_rw [fun C ↦ (hcomp C).2]
      exact isDisjointUnionOfCompleteBipartiteOrIsolated_iff_forall_component.symm

/-- **General Biweighted Bigraph Upper Bound (`thm:sah-general` with isolated vertices)**:
for any finite bipartite graph `G` with parts `(A, B)` covering `V` and positive fugacities
`0 < lam`, `0 < mu`,
$P_G(\lambda, \mu) \le (1 + \lambda)^{\mathrm{iso}_A(G)} (1 + \mu)^{\mathrm{iso}_B(G)}
\prod_{uv \in E, u \in A, v \in B} ((1+\lambda)^{d_v} + (1+\mu)^{d_u} - 1)^{1/(d_u d_v)}$,
with equality iff `G` is a disjoint union of complete bipartite graphs and isolated vertices. -/
theorem bigraph_upper_with_iso [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    biweightedIndepSum G A B lam mu ≤ bigraphUpperWithIso G A B lam mu ∧
      (biweightedIndepSum G A B lam mu = bigraphUpperWithIso G A B lam mu ↔
        IsDisjointUnionOfCompleteBipartiteOrIsolated G) :=
  bigraph_upper_with_iso_aux (Fintype.card V) le_rfl hbip hcov hlam hmu

/-- **Sah–Sawhney–Stoner–Zhao Biweighted Bigraph Theorem (`thm:sah-general`)**:
for any finite bipartite graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`) and positive
fugacities `0 < lam`, `0 < mu`, $P_G(\lambda, \mu) \le \mathrm{bigraphUpperProd}(G, A, B,
\lambda, \mu)$, with equality iff `G` is a disjoint union of complete bipartite graphs
$K_{a,b}$ ($a, b \ge 1$). -/
theorem sah_general [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hno : ∀ v : V, 0 < G.degree v) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    biweightedIndepSum G A B lam mu ≤ bigraphUpperProd G A B lam mu ∧
      (biweightedIndepSum G A B lam mu = bigraphUpperProd G A B lam mu ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  have h := bigraph_upper_with_iso hbip hcov hlam hmu
  have hprod : bigraphUpperWithIso G A B lam mu = bigraphUpperProd G A B lam mu := by
    rw [bigraphUpperWithIso_def, isolatedCountIn_eq_zero_of_no_iso hno A,
      isolatedCountIn_eq_zero_of_no_iso hno B, pow_zero, pow_zero, mul_one, one_mul]
  rwa [hprod, ← isDisjointUnionOfCompleteBipartite_iff_or_iso hno] at h

private lemma isBipartite_of_isDisjointUnionOfCompleteBipartiteOrIsolated {G : SimpleGraph V}
    (hG : IsDisjointUnionOfCompleteBipartiteOrIsolated G) : G.IsBipartite := by
  have hC : ∀ C : G.ConnectedComponent, C.toSimpleGraph.IsBipartite := fun C ↦ by
    rcases isDisjointUnionOfCompleteBipartiteOrIsolated_iff.mp hG C with
      hsub | ⟨a, b, _, _, ⟨ψ⟩⟩
    · exact ⟨Coloring.mk (fun _ ↦ 0) fun hadj ↦
        False.elim (C.toSimpleGraph.ne_of_adj hadj (Subsingleton.elim _ _))⟩
    · obtain ⟨c⟩ := isBipartite_completeBipartiteGraph (Fin a) (Fin b)
      exact ⟨c.comp ψ.toHom⟩
  let col : ∀ C : G.ConnectedComponent, C.toSimpleGraph.Coloring (Fin 2) := fun C ↦ (hC C).some
  have hval : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) {v : V} (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂),
      col C₁ ⟨v, hv₁⟩ = col C₂ ⟨v, hv₂⟩ := by rintro C _ rfl v _ _; rfl
  refine ⟨Coloring.mk (fun v ↦ col (G.connectedComponentMk v)
      ⟨v, ConnectedComponent.connectedComponentMk_mem⟩) fun {u v} hadj ↦ ?_⟩
  have hu : u ∈ G.connectedComponentMk u := ConnectedComponent.connectedComponentMk_mem
  have hv : v ∈ G.connectedComponentMk u :=
    (G.connectedComponentMk u).mem_supp_of_adj_mem_supp hu hadj
  rw [hval (ConnectedComponent.eq.mpr hadj.symm.reachable) _ hv]
  exact (col (G.connectedComponentMk u)).valid
    (((G.connectedComponentMk u).toSimpleGraph_adj hu hv).mpr hadj)

private lemma sah_main_with_iso_general [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) :
    Polynomial.aeval lam G.independencePolynomial ≤
        (1 + lam) ^ isolatedCount G * sahUpperProd G lam ∧
      (Polynomial.aeval lam G.independencePolynomial =
          (1 + lam) ^ isolatedCount G * sahUpperProd G lam ↔
        IsDisjointUnionOfCompleteBipartiteOrIsolated G) := by
  let D := G.bipartiteDoubleCover
  let A : Set (V ⊕ V) := Set.range Sum.inl
  let B : Set (V ⊕ V) := Set.range Sum.inr
  have hbip : D.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩; simp at hv
    · rintro (u | u) (v | v) hadj <;> simp [D, A, B] at hadj ⊢
  have hcov : A ∪ B = Set.univ := by ext x; rcases x with v | v <;> simp [A, B]
  have hbws : biweightedIndepSum D A B lam lam = Polynomial.aeval lam D.independencePolynomial :=
    biweightedIndepSum_same_eq_aeval_independencePolynomial D hbip.disjoint hcov lam
  have hupper : bigraphUpperWithIso D A B lam lam =
      ((1 + lam) ^ isolatedCount G * sahUpperProd G lam) ^ 2 := by
    rw [bigraphUpperWithIso_def, ← pow_add,
      isolatedCountIn_add_isolatedCountIn D hbip.disjoint hcov,
      isolatedCount_bipartiteDoubleCover, bigraphUpperProd_same hbip lam,
      sahUpperProd_bipartiteDoubleCover, mul_comm 2 (isolatedCount G), pow_mul, mul_pow]
  have hmain := bigraph_upper_with_iso hbip hcov hlam hlam
  have hdbl := sq_aeval_independencePolynomial_le_bipartiteDoubleCover G hlam.le
  set L : ℝ := Polynomial.aeval lam G.independencePolynomial
  set R : ℝ := (1 + lam) ^ isolatedCount G * sahUpperProd G lam
  have hL_nn : 0 ≤ L := aeval_independencePolynomial_nonneg G hlam.le
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity) (sahUpperProd_pos G hlam.le).le
  have hsq_le : L ^ 2 ≤ R ^ 2 := by linarith [hdbl, hbws, hmain.1, hupper]
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hG ↦ ?_⟩⟩
  · have hsq_eq : L ^ 2 = R ^ 2 := by rw [heq]
    have hbipG : G.IsBipartite :=
      (sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff G hlam).mp
        (by linarith [hdbl, hbws, hmain.1, hupper])
    obtain ⟨φ⟩ := nonempty_bipartiteDoubleCover_iso_sum hbipG
    exact isDisjointUnionOfCompleteBipartiteOrIsolated_sum_iff.mp
      ((isDisjointUnionOfCompleteBipartiteOrIsolated_congr_iso φ).mp
        (hmain.2.mp (by linarith [hdbl, hbws, hmain.1, hupper])))
  · have hbipG : G.IsBipartite := isBipartite_of_isDisjointUnionOfCompleteBipartiteOrIsolated hG
    obtain ⟨φ⟩ := nonempty_bipartiteDoubleCover_iso_sum hbipG
    have hD_eq := hmain.2.mpr ((isDisjointUnionOfCompleteBipartiteOrIsolated_congr_iso φ.symm).mp
      (isDisjointUnionOfCompleteBipartiteOrIsolated_sum_iff.mpr hG))
    have hdbl_eq := (sq_aeval_independencePolynomial_eq_bipartiteDoubleCover_iff G hlam).mpr hbipG
    exact (sq_eq_sq₀ hL_nn hR_nn).mp (by rw [hdbl_eq, ← hbws, hD_eq, hupper])

/-- **Sah–Sawhney–Stoner–Zhao Main Theorem with Isolated Vertices (`thm:sah-main`)**:
for every finite graph `G`, `i(G) ≤ sahUpperWithIso G`, with equality iff `G` is a disjoint union
of complete bipartite graphs and isolated vertices. -/
theorem sah_main [Fintype V] (G : SimpleGraph V) :
    (G.merrifieldSimmonsIndex : ℝ) ≤ sahUpperWithIso G ∧
      ((G.merrifieldSimmonsIndex : ℝ) = sahUpperWithIso G ↔
        IsDisjointUnionOfCompleteBipartiteOrIsolated G) := by
  have h := sah_main_with_iso_general G zero_lt_one
  have hrhs : (1 + (1 : ℝ)) ^ isolatedCount G * sahUpperProd G 1 = sahUpperWithIso G := by
    rw [sahUpperWithIso_def]; norm_num
  rwa [aeval_one_independencePolynomial, hrhs] at h

/-- **General-Fugacity Sah–Sawhney–Stoner–Zhao Theorem (`thm:main-general`)**:
for any finite graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`) and any `0 < lam`,
`Polynomial.aeval lam G.independencePolynomial ≤ sahUpperProd G lam`, with equality iff `G` is a
disjoint union of complete bipartite graphs $K_{a,b}$ ($a, b \ge 1$). -/
theorem sah_main_general [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hno : ∀ v : V, 0 < G.degree v) {lam : ℝ} (hlam : 0 < lam) :
    Polynomial.aeval lam G.independencePolynomial ≤ sahUpperProd G lam ∧
      (Polynomial.aeval lam G.independencePolynomial = sahUpperProd G lam ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  have h := sah_main_with_iso_general G hlam
  rwa [(isolatedCount_eq_zero_iff G).mpr hno, pow_zero, one_mul,
    ← isDisjointUnionOfCompleteBipartite_iff_or_iso hno] at h

/-- **Sah–Sawhney–Stoner–Zhao Main Theorem without Isolated Vertices (`thm:main`)**:
for any finite graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`),
`(G.merrifieldSimmonsIndex : ℝ) ≤ sahUpperProd G 1`, with equality iff `G` is a disjoint union of
complete bipartite graphs $K_{a,b}$ ($a, b \ge 1$). -/
theorem sah_main_no_iso [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hno : ∀ v : V, 0 < G.degree v) :
    (G.merrifieldSimmonsIndex : ℝ) ≤ sahUpperProd G 1 ∧
      ((G.merrifieldSimmonsIndex : ℝ) = sahUpperProd G 1 ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  have h := sah_main_general hno zero_lt_one
  rwa [aeval_one_independencePolynomial] at h

end MainUpperBounds

end Papers.arxiv_2405_18815

