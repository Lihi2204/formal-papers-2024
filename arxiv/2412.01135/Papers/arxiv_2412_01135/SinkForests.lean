module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.Basic
public import PaperLib.Probability.LargeDeviations.WentzellGraph.Basic

/-!
# Wentzell Sink Sets, Weight Matrices, and Incoming-Forest Correspondences

Bridging infrastructure between `LinearCompartmentalModel` (`Basic.lean`) and Freidlin--Wentzell
$W$-graphs (`PaperLib.Probability.WentzellGraph.Basic`) for Cashous Bortner, John Gilliana,
Dev Patel, and Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental
Models* (`arXiv:2412.01135`, submitted 2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.assocWeightMatrix`,
  `LinearCompartmentalModel.assocWeightStarMatrix`,
  `LinearCompartmentalModel.neg_universalMatrix_transpose_eq`,
  `LinearCompartmentalModel.neg_universalMatrix_transpose_apply_of_notMem`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.sinkSet`,
  `LinearCompartmentalModel.notMemSinkSetEquiv`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.image_isIncomingForest_of_isWGraph`,
  `LinearCompartmentalModel.card_filter_fst_eq_card_of_isIncomingForest`,
  `LinearCompartmentalModel.wGraphSink_eq_of_reachesIn`,
  `LinearCompartmentalModel.reachesIn_of_wGraphSink_eq`,
  `LinearCompartmentalModel.sum_sigma_wGraph_eq_sum_incomingForests`

## Source correspondence

- `indist-ug.tex`:
  - Combinatorial $W$-graph / incoming-forest bijection supporting Theorem 2.2 / Theorem 3.1 from
    `\cite{aim}`.

## Formalization Notes

- None.
-/

public section

open scoped BigOperators Graph Matrix
open PaperLib

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

section MatrixSetup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal weight matrix on `Option V` built from `M.associatedEdgeWeight R`. -/
noncomputable def assocWeightMatrix (M : LinearCompartmentalModel V) (R : Type*)
    [CommRing R] : Matrix (Option V) (Option V) (MvPolynomial M.Param R) :=
  Matrix.of fun x y ↦ if x = y then 0 else M.associatedEdgeWeight R (x, y)

lemma assocWeightMatrix_def (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] :
    M.assocWeightMatrix R =
      Matrix.of fun x y ↦ if x = y then 0 else M.associatedEdgeWeight R (x, y) := by
  unfold assocWeightMatrix; rfl

/-- Off-diagonal entry `(x, y)` (`x ≠ y`) of `M.assocWeightMatrix R`. -/
theorem assocWeightMatrix_ne {M : LinearCompartmentalModel V} {R : Type*} [CommRing R]
    {x y : Option V} (hxy : x ≠ y) :
    M.assocWeightMatrix R x y = M.associatedEdgeWeight R (x, y) := by
  simp [assocWeightMatrix_def, hxy]

@[simp]
theorem assocWeightMatrix_self (M : LinearCompartmentalModel V) (R : Type*) [CommRing R]
    (x : Option V) : M.assocWeightMatrix R x x = 0 := by
  simp [assocWeightMatrix_def]

/-- Off-diagonal weight matrix on `Option V` zeroed on rows leaving `M.outputs`. -/
noncomputable def assocWeightStarMatrix (M : LinearCompartmentalModel V) (R : Type*)
    [CommRing R] : Matrix (Option V) (Option V) (MvPolynomial M.Param R) :=
  Matrix.of fun x y ↦
    if x = y ∨ ∃ v ∈ M.outputs, x = some v then 0 else M.associatedEdgeWeight R (x, y)

lemma assocWeightStarMatrix_def (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] :
    M.assocWeightStarMatrix R = Matrix.of fun x y ↦
      if x = y ∨ ∃ v ∈ M.outputs, x = some v then 0 else M.associatedEdgeWeight R (x, y) := by
  unfold assocWeightStarMatrix; rfl

/-- Off-diagonal entry `(x, y)` (`x ≠ y`) of `M.assocWeightStarMatrix R` away from `M.outputs`. -/
theorem assocWeightStarMatrix_ne {M : LinearCompartmentalModel V} {R : Type*} [CommRing R]
    {x y : Option V} (hxy : x ≠ y) (hx : ∀ v ∈ M.outputs, x ≠ some v) :
    M.assocWeightStarMatrix R x y = M.associatedEdgeWeight R (x, y) := by
  have hnot : ¬ (x = y ∨ ∃ v ∈ M.outputs, x = some v) := by
    rintro (rfl | ⟨v, hv, hxv⟩)
    · exact hxy rfl
    · exact hx v hv hxv
  simp [assocWeightStarMatrix_def, hnot]

@[simp]
theorem assocWeightStarMatrix_self (M : LinearCompartmentalModel V) (R : Type*) [CommRing R]
    (x : Option V) : M.assocWeightStarMatrix R x x = 0 := by
  simp [assocWeightStarMatrix_def]

/-- Row `(some v, y)` of `M.assocWeightStarMatrix R` vanishes when `v ∈ M.outputs`. -/
theorem assocWeightStarMatrix_apply_of_mem {M : LinearCompartmentalModel V} (R : Type*)
    [CommRing R] {v : V} (hv : v ∈ M.outputs) (y : Option V) :
    M.assocWeightStarMatrix R (some v) y = 0 := by
  simp [assocWeightStarMatrix_def, hv]

/-- `-((M.universalMatrix R)ᵀ)` is the `Option.some`-principal submatrix of the directed
out-degree Laplacian of `M.assocWeightMatrix R`. -/
theorem neg_universalMatrix_transpose_eq (M : LinearCompartmentalModel V) (R : Type*)
    [CommRing R] :
    -((M.universalMatrix R)ᵀ) =
      (ProbabilityTheory.directedLaplacian (M.assocWeightMatrix R)).submatrix
        Option.some Option.some := by
  refine Matrix.ext fun u v ↦ ?_
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Matrix.submatrix_apply, universalMatrix_def,
    compartmentalMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, ProbabilityTheory.directedLaplacian_apply_same]
    have hnone : (none : Option V) ∈ Finset.univ.erase (some u) :=
      Finset.mem_erase.mpr ⟨(Option.some_ne_none u).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hnone]
    have hsplit_V : ∑ k : V, (@dite (MvPolynomial M.Param R) (M.graph.Adj u k) (Classical.dec _)
          (fun hik ↦ MvPolynomial.X ⟨.edge u k, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)) =
        (@dite (MvPolynomial M.Param R) (M.graph.Adj u u) (Classical.dec _)
          (fun hik ↦ MvPolynomial.X ⟨.edge u u, M.edge_mem_paramFinset.mpr hik⟩) (fun _ ↦ 0)) +
          ∑ k ∈ Finset.univ.erase u, (@dite (MvPolynomial M.Param R) (M.graph.Adj u k)
            (Classical.dec _)
            (fun hik ↦ MvPolynomial.X ⟨.edge u k, M.edge_mem_paramFinset.mpr hik⟩)
            (fun _ ↦ 0)) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)).symm
    have hsum_eq : ∑ y ∈ (Finset.univ.erase (some u)).erase none,
          M.assocWeightMatrix R (some u) y =
        ∑ k ∈ Finset.univ.erase u, (@dite (MvPolynomial M.Param R) (M.graph.Adj u k)
          (Classical.dec _)
          (fun hik ↦ MvPolynomial.X ⟨.edge u k, M.edge_mem_paramFinset.mpr hik⟩)
          (fun _ ↦ 0)) := by
      refine (Finset.sum_bij (fun k _ ↦ some k) ?_ (fun _ _ _ _ h ↦ Option.some.inj h) ?_ ?_).symm
      · intro k hk
        exact Finset.mem_erase.mpr ⟨Option.some_ne_none k, Finset.mem_erase.mpr
          ⟨(Option.some_injective V).ne (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩⟩
      · rintro (_ | w) hw
        · exact ((Finset.mem_erase.mp hw).1 rfl).elim
        · have hw' := Finset.mem_erase.mp (Finset.mem_erase.mp hw).2
          exact ⟨w, Finset.mem_erase.mpr ⟨fun h ↦ hw'.1 (congrArg some h), Finset.mem_univ _⟩, rfl⟩
      · intro k hk
        have hne : some u ≠ some k := fun h ↦ (Finset.mem_erase.mp hk).1 (Option.some.inj h).symm
        rw [assocWeightMatrix_ne hne]
        by_cases hadj : M.graph.Adj u k <;> simp [hadj]
    have hleak : M.assocWeightMatrix R (some u) none =
        @dite (MvPolynomial M.Param R) (u ∈ M.leaks) (Classical.dec _)
          (fun hi ↦ MvPolynomial.X ⟨.leak u, M.leak_mem_paramFinset.mpr hi⟩) (fun _ ↦ 0) := by
      rw [assocWeightMatrix_ne (Option.some_ne_none u)]
      by_cases hu : u ∈ M.leaks <;> simp [hu]
    rw [hsplit_V, ← hsum_eq, hleak]; ring
  · have hne : some u ≠ some v := fun h ↦ huv (Option.some.inj h)
    rw [ite_eq_right (Ne.symm huv), sub_zero,
      ProbabilityTheory.directedLaplacian_apply_ne _ hne, assocWeightMatrix_ne hne]
    by_cases hadj : M.graph.Adj u v <;> simp [hadj]

/-- Away from `M.outputs`, `-((M.universalMatrix R)ᵀ) u v` agrees with the directed Laplacian
entry of `M.assocWeightStarMatrix R` at `(some u, some v)`. -/
theorem neg_universalMatrix_transpose_apply_of_notMem (M : LinearCompartmentalModel V)
    (R : Type*) [CommRing R] {u v : V} (hu : ∀ w ∈ M.outputs, u ≠ w) :
    (-((M.universalMatrix R)ᵀ)) u v =
      ProbabilityTheory.directedLaplacian (M.assocWeightStarMatrix R) (some u) (some v) := by
  have h1 := congrArg (fun Q : Matrix V V (MvPolynomial M.Param R) ↦ Q u v)
    (neg_universalMatrix_transpose_eq M R)
  rw [Matrix.submatrix_apply] at h1; rw [h1]
  have hstar : ∀ y : Option V, M.assocWeightStarMatrix R (some u) y =
      M.assocWeightMatrix R (some u) y := fun y ↦ by
    by_cases huy : some u = y
    · subst huy; simp
    · rw [assocWeightStarMatrix_ne huy (fun w hw h ↦ hu w hw (Option.some.inj h)),
        assocWeightMatrix_ne huy]
  by_cases huv : u = v
  · subst huv
    simp only [ProbabilityTheory.directedLaplacian_apply_same]
    exact Finset.sum_congr rfl fun y _ ↦ (hstar y).symm
  · have hne : some u ≠ some v := fun h ↦ huv (Option.some.inj h)
    simp only [ProbabilityTheory.directedLaplacian_apply_ne _ hne, (hstar _).symm]

end MatrixSetup

section SinkAndForestCorrespondence

/-- Sink set in `Option V` complementary to `S.image Option.some` (always containing `none`). -/
def sinkSet {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (Option V) :=
  insert none ((Finset.univ \ S).image Option.some)

lemma sinkSet_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    sinkSet S = insert none ((Finset.univ \ S).image Option.some) := by
  unfold sinkSet; rfl

@[simp]
theorem mem_sinkSet_none {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    none ∈ sinkSet S := by
  rw [sinkSet_def]; exact Finset.mem_insert_self _ _

@[simp]
theorem mem_sinkSet_some {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (u : V) :
    some u ∈ sinkSet S ↔ u ∉ S := by
  simp [sinkSet_def]

/-- The complement of `sinkSet S` in `Option V` is `S.image Option.some`. -/
theorem compl_sinkSet {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (sinkSet S)ᶜ = S.image Option.some := by
  ext (_ | u) <;> simp

/-- The non-sink cardinality `(sinkSet S)ᶜ.card` equals `S.card`. -/
theorem card_compl_sinkSet {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (sinkSet S)ᶜ.card = S.card := by
  rw [compl_sinkSet, Finset.card_image_of_injective _ (Option.some_injective V)]

/-- Inserting `some v` into `sinkSet (insert v T)` (for `v ∉ T`) yields `sinkSet T`. -/
theorem insert_some_sinkSet_insert {V : Type*} [Fintype V] [DecidableEq V] {v : V}
    {T : Finset V} (hv : v ∉ T) :
    insert (some v) (sinkSet (insert v T)) = sinkSet T := by
  ext (_ | w)
  · simp
  · simp only [Finset.mem_insert, Option.some.injEq, mem_sinkSet_some, not_or]
    by_cases hw : w = v <;> simp [hw, hv]

/-- Canonical equivalence between non-sink states `{x : Option V // x ∉ sinkSet S}` and `S`. -/
def notMemSinkSetEquiv {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    {x : Option V // x ∉ sinkSet S} ≃ S where
  toFun x := match hx : x.1 with
    | some u => ⟨u, not_not.mp ((mem_sinkSet_some S u).not.mp (hx ▸ x.2))⟩
    | none => False.elim (x.2 (hx ▸ mem_sinkSet_none S))
  invFun u := ⟨some u.1, (mem_sinkSet_some S u.1).not.mpr (not_not.mpr u.2)⟩
  left_inv x := by
    rcases x with ⟨_ | u, hx⟩
    · exact (hx (mem_sinkSet_none S)).elim
    · rfl
  right_inv _ := rfl

lemma notMemSinkSetEquiv_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    notMemSinkSetEquiv S =
      { toFun := fun x ↦ match hx : x.1 with
          | some u => ⟨u, not_not.mp ((mem_sinkSet_some S u).not.mp (hx ▸ x.2))⟩
          | none => False.elim (x.2 (hx ▸ mem_sinkSet_none S))
        invFun := fun u ↦ ⟨some u.1, (mem_sinkSet_some S u.1).not.mpr (not_not.mpr u.2)⟩
        left_inv := fun x ↦ by
          rcases x with ⟨_ | u, hx⟩
          · exact (hx (mem_sinkSet_none S)).elim
          · rfl
        right_inv := fun _ ↦ rfl } := by
  unfold notMemSinkSetEquiv; rfl

@[simp]
theorem notMemSinkSetEquiv_symm_val {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (u : S) : ((notMemSinkSetEquiv S).symm u).1 = some u.1 := by
  rw [notMemSinkSetEquiv_def]; rfl

@[simp]
theorem some_notMemSinkSetEquiv_val {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (x : {x : Option V // x ∉ sinkSet S}) : some (notMemSinkSetEquiv S x).1 = x.1 := by
  rcases x with ⟨_ | u, hx⟩
  · exact (hx (mem_sinkSet_none S)).elim
  · rw [notMemSinkSetEquiv_def]; rfl

private lemma isForest_restrictGraph_image_of_isWGraph {V : Type*} {W : Finset (Option V)}
    {g : Option V → Option V} (hg : ProbabilityTheory.IsWGraph W g)
    (F : Finset (Option V × Option V)) (hF : ∀ e ∈ F, e.1 ∉ W ∧ e.2 = g e.1) :
    ((pairMultigraph (Option V)).restrictGraph F).IsForest := by
  classical
  set G := (pairMultigraph (Option V)).restrictGraph F
  refine Graph.isForest_iff_forall_isBridge.mpr fun e heG ↦ ?_
  have heF : e ∈ F := by simpa [G] using heG
  have hlink : G.IsLink e e.1 e.2 :=
    ((pairMultigraph (Option V)).restrictGraph_isLink F e e.1 e.2).mpr
      ⟨heF, .inl ⟨pairMultigraph_src _ e, pairMultigraph_tgt _ e⟩⟩
  rw [hlink.isBridge_iff_forall_walk_mem_edges]
  intro p; by_contra he_not
  let side : Option V → Bool := fun z ↦ decide (∃ m : ℕ, g^[m] z = e.1)
  have he_spec := hF e heF
  have hside₁ : side e.1 = true := by simp only [side, decide_eq_true_eq]; exact ⟨0, rfl⟩
  have hside₂ : side e.2 = false := by
    by_contra hne
    have ht : side e.2 = true := Bool.eq_true_of_not_eq_false hne
    rw [show side e.2 = decide (∃ m : ℕ, g^[m] e.2 = e.1) from rfl, decide_eq_true_eq] at ht
    obtain ⟨m, hm⟩ := ht
    have hcyc : g^[m + 1] e.1 = e.1 := by
      rw [Function.iterate_succ_apply, ← he_spec.2]; exact hm
    exact hg.iterate_ne_self_of_pos he_spec.1 (Nat.succ_pos m) hcyc
  have hwalk : ∀ {u v : Option V} (w : G.Walk u v), e ∉ w.edges → side u = side v := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ rfl
    | @cons x y z f hf tail ih =>
      intro hnot; simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      obtain ⟨hfF, hends⟩ := ((pairMultigraph (Option V)).restrictGraph_isLink F f x y).mp hf
      have hfe : f ≠ e := fun h ↦ hnot.1 h.symm
      have hf_spec := hF f hfF
      have hf_ne₁ : f.1 ≠ e.1 := fun heq ↦
        hfe (Prod.ext heq (hf_spec.2.trans (heq ▸ he_spec.2.symm)))
      have hsame : side f.1 = side f.2 := by
        simp only [side, decide_eq_decide, hf_spec.2]
        refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, by
          rwa [Function.iterate_succ_apply]⟩⟩
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact (hf_ne₁ hm).elim
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          exact ⟨k, by rwa [Function.iterate_succ_apply] at hm⟩
      have hxy : side x = side y := by
        simp only [pairMultigraph_src, pairMultigraph_tgt] at hends
        rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
        · rw [← hsrc, ← htgt]; exact hsame
        · rw [← hsrc, ← htgt]; exact hsame.symm
      exact hxy.trans (ih hnot.2)
  exact Bool.noConfusion (hside₁.symm.trans ((hwalk p he_not).trans hside₂))

private lemma walk_edges_cast {α β : Type*} {G : Graph α β} {u v₁ v₂ : α} (h : v₁ = v₂)
    (w : G.Walk u v₁) : (h ▸ w).edges = w.edges := by
  subst h; rfl

private lemma walk_iterate_of_forall_mem {V : Type*} {W : Finset (Option V)}
    {g : Option V → Option V} {F : Finset (Option V × Option V)}
    (hmem : ∀ x ∉ W, (x, g x) ∈ F) (x₀ : Option V) (hx₀ : ∀ m : ℕ, g^[m] x₀ ∉ W)
    (e₀ : Option V × Option V) :
    ∀ m k : ℕ, (∀ j < m, g^[k + j] x₀ ≠ e₀.1) →
      ∃ w : ((pairMultigraph (Option V)).restrictGraph F).Walk (g^[k] x₀) (g^[k + m] x₀),
        e₀ ∉ w.edges := fun m ↦ by
  induction m with
  | zero => intro k _; exact ⟨.nil, by simp⟩
  | succ m ih =>
    intro k hne
    obtain ⟨w, hw⟩ := ih (k + 1) fun j hj ↦ by
      rw [Nat.add_right_comm]; exact hne (j + 1) (Nat.succ_lt_succ hj)
    have hf : (g^[k] x₀, g^[k + 1] x₀) ∈ F := by
      rw [Function.iterate_succ_apply']; exact hmem _ (hx₀ k)
    have hlink : ((pairMultigraph (Option V)).restrictGraph F).IsLink
        (g^[k] x₀, g^[k + 1] x₀) (g^[k] x₀) (g^[k + 1] x₀) :=
      ((pairMultigraph (Option V)).restrictGraph_isLink F _ _ _).mpr
        ⟨hf, .inl ⟨pairMultigraph_src _ _, pairMultigraph_tgt _ _⟩⟩
    have hadd : k + 1 + m = k + (m + 1) := by omega
    have hcast : g^[k + 1 + m] x₀ = g^[k + (m + 1)] x₀ := congrArg (fun t ↦ g^[t] x₀) hadd
    refine ⟨.cons (g^[k] x₀, g^[k + 1] x₀) hlink (hcast ▸ w), fun hmem_e ↦ ?_⟩
    rw [Graph.Walk.edges_cons, List.mem_cons] at hmem_e
    rcases hmem_e with heq | hw_mem
    · exact hne 0 (Nat.succ_pos m) (congrArg Prod.fst heq).symm
    · exact hw (walk_edges_cast hcast w ▸ hw_mem)

private lemma isWGraph_of_isIncomingForest {V : Type*} [Finite V] {W : Finset (Option V)}
    {g : Option V → Option V} {F : Finset (Option V × Option V)} (hF : IsIncomingForest F)
    (hfix : ∀ x ∈ W, g x = x) (hmem : ∀ x ∉ W, (x, g x) ∈ F) :
    ProbabilityTheory.IsWGraph W g := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨hfix, fun i₀ ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hinj : ¬ Function.Injective (fun k : Fin (Fintype.card (Option V) + 1) ↦ g^[k.val] i₀) :=
    fun hinj ↦ by have := Fintype.card_le_of_injective _ hinj; simp at this
  rw [Function.Injective] at hinj; push Not at hinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hinj
  have hper : ∃ x₀ : Option V, (∀ m, g^[m] x₀ ∉ W) ∧ ∃ p : ℕ, 0 < p ∧ g^[p] x₀ = x₀ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · exact ⟨g^[a.val] i₀, fun m ↦ by rw [← Function.iterate_add_apply]; exact hnot _,
        b.val - a.val, Nat.sub_pos_of_lt hlt, by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab_eq]⟩
    · exact ⟨g^[b.val] i₀, fun m ↦ by rw [← Function.iterate_add_apply]; exact hnot _,
        a.val - b.val, Nat.sub_pos_of_lt hgt, by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hab_eq]⟩
  obtain ⟨x₀, hx₀, hex⟩ := hper
  let p := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_eq : g^[p] x₀ = x₀ := (Nat.find_spec hex).2
  have he₀ : (x₀, g x₀) ∈ F := hmem x₀ (hx₀ 0)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_pos) with hp1 | hp_gt
  · have hfix₀ : g x₀ = x₀ := by simpa [← hp1] using hp_eq
    exact hF.ne_of_mem he₀ hfix₀.symm
  · have hbridge := (isIncomingForest_iff.mp hF).1.isBridge
      (by simpa [DirectedMultigraph.restrictGraph_edgeSet] using he₀)
    have hlink₀ : ((pairMultigraph (Option V)).restrictGraph F).IsLink (x₀, g x₀) x₀ (g x₀) :=
      ((pairMultigraph (Option V)).restrictGraph_isLink F _ _ _).mpr
        ⟨he₀, .inl ⟨pairMultigraph_src _ _, pairMultigraph_tgt _ _⟩⟩
    obtain ⟨w, hw_not⟩ := walk_iterate_of_forall_mem hmem x₀ hx₀ (x₀, g x₀) (p - 1) 1
      fun j hj heqj ↦ (Nat.find_min hex (by omega : 1 + j < p)) ⟨by omega, heqj⟩
    have hw_end : g^[1 + (p - 1)] x₀ = x₀ := by rw [Nat.add_sub_cancel' hp_pos, hp_eq]
    have he_mem : (x₀, g x₀) ∈ (hw_end ▸ w).reverse.edges :=
      (hlink₀.isBridge_iff_forall_walk_mem_edges.mp hbridge) (hw_end ▸ w).reverse
    rw [Graph.Walk.edges_reverse, List.mem_reverse, walk_edges_cast hw_end w] at he_mem
    exact hw_not he_mem

private lemma iterate_eq_of_reachesIn {V : Type*} {g : Option V → Option V}
    {F : Finset (Option V × Option V)} (hF : ∀ e ∈ F, e.2 = g e.1) {x y : Option V}
    (hreach : (pairMultigraph (Option V)).ReachesIn F x y) : ∃ m : ℕ, g^[m] x = y := by
  have hrt := (DirectedMultigraph.reachesIn_def _ F x y).mp hreach
  clear hreach
  induction hrt with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨e, heF, hs, ht⟩ := hbc
    simp only [pairMultigraph_src, pairMultigraph_tgt] at hs ht
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm, ← hs, ← ht, hF e heF]

/-- Terminal sink `ProbabilityTheory.wGraphSink g x` equals `y ∈ W` whenever `x` reaches `y` in a
subset `F` of `g`'s functional edges. -/
theorem wGraphSink_eq_of_reachesIn {V : Type*} [Fintype V] {W : Finset (Option V)}
    {g : Option V → Option V} (hg : ProbabilityTheory.IsWGraph W g)
    {F : Finset (Option V × Option V)} (hF : ∀ e ∈ F, e.2 = g e.1) {x y : Option V} (hy : y ∈ W)
    (hreach : (pairMultigraph (Option V)).ReachesIn F x y) :
    ProbabilityTheory.wGraphSink g x = y :=
  (hg.exists_iterate_eq_iff_wGraphSink_eq x hy).mp (iterate_eq_of_reachesIn hF hreach)

/-- If `ProbabilityTheory.wGraphSink g x = y ∈ W` and every non-sink edge `(z, g z)` lies in `F`,
then `x` reaches `y` inside `F`. -/
theorem reachesIn_of_wGraphSink_eq {V : Type*} [Fintype V] {W : Finset (Option V)}
    {g : Option V → Option V} (hg : ProbabilityTheory.IsWGraph W g)
    {F : Finset (Option V × Option V)} (hmem : ∀ x ∉ W, (x, g x) ∈ F) {x y : Option V}
    (hy : y ∈ W) (hsink : ProbabilityTheory.wGraphSink g x = y) :
    (pairMultigraph (Option V)).ReachesIn F x y := by
  classical
  obtain ⟨m, hm⟩ := (hg.exists_iterate_eq_iff_wGraphSink_eq x hy).mpr hsink
  have hex : ∃ k : ℕ, g^[k] x = y := ⟨m, hm⟩
  let m₀ := Nat.find hex
  have hstep : ∀ k ≤ m₀, (pairMultigraph (Option V)).ReachesIn F x (g^[k] x) := fun k hk ↦ by
    induction k with
    | zero => exact DirectedMultigraph.ReachesIn.refl _ _ _
    | succ k ih =>
      have hk_lt : k < m₀ := Nat.lt_of_succ_le hk
      have hnotW : g^[k] x ∉ W := fun hW ↦ by
        have hk_eq : g^[k] x = y := by
          have := hg.iterate_eq_wGraphSink_of_mem hW
          rw [this] at *; exact hsink
        exact Nat.find_min hex hk_lt hk_eq
      have hsingle : (pairMultigraph (Option V)).ReachesIn F (g^[k] x) (g^[k + 1] x) := by
        simpa [pairMultigraph_src, pairMultigraph_tgt, Function.iterate_succ_apply'] using
          DirectedMultigraph.ReachesIn.single (G := pairMultigraph (Option V)) (hmem _ hnotW)
      exact (ih (Nat.le_of_succ_le hk)).trans hsingle
  exact (Nat.find_spec hex) ▸ hstep m₀ le_rfl

private noncomputable def canonicalWGraph {V : Type*} (F : Finset (Option V × Option V)) :
    Option V → Option V :=
  fun x ↦ @dite _ (∃ y : Option V, (x, y) ∈ F) (Classical.dec _) Classical.choose (fun _ ↦ x)

private lemma canonicalWGraph_spec {V : Type*} (F : Finset (Option V × Option V)) {x y : Option V}
    (hxy : (x, y) ∈ F) (hout : ∀ u v₁ v₂ : Option V, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂) :
    canonicalWGraph F x = y := by
  have hex : ∃ z, (x, z) ∈ F := ⟨y, hxy⟩
  have hchoose : canonicalWGraph F x = Classical.choose hex := by
    simp only [canonicalWGraph, hex, ↓reduceDIte]
  rw [hchoose]
  exact hout x _ y (Classical.choose_spec hex) hxy

/-- The edge image of a `sinkSet S`-graph whose non-sink edges lie in `D` belongs to
`incomingForests D S.card`. -/
theorem image_isIncomingForest_of_isWGraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph (Option V)) {k : ℕ} {S : Finset V} (hS : S.card = k) {g : Option V → Option V}
    (hgW : ProbabilityTheory.IsWGraph (sinkSet S) g)
    (hadj : ∀ x ∉ sinkSet S, D.Adj x (g x)) :
    ((sinkSet S)ᶜ.image (fun x ↦ (x, g x))) ∈ incomingForests D k := by
  refine mem_incomingForests.mpr ⟨?_, ?_, ?_⟩
  · intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact mem_arcFinset.mpr (hadj x (Finset.mem_compl.mp hx))
  · rw [isIncomingForest_iff]
    refine ⟨isForest_restrictGraph_image_of_isWGraph hgW _ (fun e he ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      exact ⟨Finset.mem_compl.mp hx, rfl⟩), fun x y₁ y₂ h₁ h₂ ↦ ?_⟩
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp h₂
    rcases Prod.mk.inj hx₁ with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hx₂ with ⟨rfl, rfl⟩
    rfl
  · rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ (Prod.mk.inj h).1),
      card_compl_sinkSet, hS]

/-- In a `k`-edge incoming forest of a digraph `D` having no arcs out of `none`, exactly `k`
vertices `u : V` have an outgoing arc `(some u, y)` in `F`. -/
theorem card_filter_fst_eq_card_of_isIncomingForest {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph (Option V)} (hD_none : ∀ y, ¬ D.Adj none y) {k : ℕ}
    {F : Finset (Option V × Option V)} (hF : F ∈ incomingForests D k) :
    (Finset.univ.filter (fun u : V ↦ ∃ y : Option V, (some u, y) ∈ F)).card = k := by
  obtain ⟨hFsub, hF_in, hF_card⟩ := mem_incomingForests.mp hF
  rw [← hF_card]
  refine Finset.card_bij (fun u _ ↦ (some u, canonicalWGraph F (some u)))
    (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Option.some.inj (Prod.mk.inj h).1)
    (fun e he ↦ ?_)
  · obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hu).2
    rwa [canonicalWGraph_spec F hy (isIncomingForest_iff.mp hF_in).2]
  · rcases e with ⟨_ | u, y⟩
    · exact (hD_none y (mem_arcFinset.mp (hFsub he))).elim
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, he⟩⟩, Prod.ext rfl ?_⟩
      exact canonicalWGraph_spec F he (isIncomingForest_iff.mp hF_in).2

/-- General sigma-sum bijection converting sums of `ProbabilityTheory.wGraphWeight P (sinkSet S)`
over `(S, g)` into sums of `productivity w F` over `k`-edge incoming forests `F ∈ Q_F`. -/
theorem sum_sigma_wGraph_eq_sum_incomingForests {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph (Option V)) (hD_none : ∀ y, ¬ D.Adj none y) {R' : Type*} [CommRing R']
    (w : Option V × Option V → R') (P : Matrix (Option V) (Option V) R')
    (hP : ∀ x y, x ≠ y → (D.Adj x y → P x y = w (x, y)) ∧ (¬ D.Adj x y → P x y = 0))
    (k : ℕ) (sDom : Finset (Finset V))
    (Q_g : Finset V → Finset (Option V → Option V))
    (hQ_sub : ∀ S, Q_g S ⊆ ProbabilityTheory.wGraphFinset (sinkSet S))
    (Q_F : Finset (Finset (Option V × Option V)))
    (hQF_sub : ∀ F ∈ Q_F, F ∈ incomingForests D k)
    (hmap_mem : ∀ S ∈ sDom, ∀ g ∈ ProbabilityTheory.wGraphFinset (sinkSet S),
      (∀ x ∉ sinkSet S, D.Adj x (g x)) →
      (g ∈ Q_g S ↔ (sinkSet S)ᶜ.image (fun x ↦ (x, g x)) ∈ Q_F))
    (hback_S : ∀ F ∈ Q_F,
      Finset.univ.filter (fun u : V ↦ ∃ y : Option V, (some u, y) ∈ F) ∈ sDom) :
    ∑ S ∈ sDom, ∑ g ∈ Q_g S, ProbabilityTheory.wGraphWeight P (sinkSet S) g =
      ∑ F ∈ Q_F, productivity w F := by
  classical
  let Q_good : Finset V → Finset (Option V → Option V) := fun S ↦
    (Q_g S).filter (fun g ↦ ∀ x ∉ sinkSet S, D.Adj x (g x))
  have hfilt : ∀ S ∈ sDom, ∑ g ∈ Q_g S, ProbabilityTheory.wGraphWeight P (sinkSet S) g =
      ∑ g ∈ Q_good S, ProbabilityTheory.wGraphWeight P (sinkSet S) g := fun S _ ↦ by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot ↦ ?_
    have hgW := ProbabilityTheory.mem_wGraphFinset.mp (hQ_sub S hg)
    simp only [Q_good, Finset.mem_filter, hg, true_and, not_forall] at hnot
    obtain ⟨x, hx, hnot_adj⟩ := hnot
    have hne : x ≠ g x := (hgW.apply_ne_self hx).symm
    have hP0 : P x (g x) = 0 := (hP x (g x) hne).2 hnot_adj
    rw [ProbabilityTheory.wGraphWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_compl.mpr hx) hP0
  rw [Finset.sum_congr rfl hfilt]
  trans ∑ p ∈ sDom.sigma Q_good, ProbabilityTheory.wGraphWeight P (sinkSet p.1) p.2
  · exact (Finset.sum_sigma (s := sDom) (t := Q_good)
      (f := fun p ↦ ProbabilityTheory.wGraphWeight P (sinkSet p.1) p.2)).symm
  · refine Finset.sum_bij (fun p _ ↦ (sinkSet p.1)ᶜ.image (fun x ↦ (x, p.2 x))) ?_ ?_ ?_ ?_
    · rintro ⟨S, g⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      rcases hp with ⟨hS, hgQ, hadj⟩
      exact (hmap_mem S hS g (hQ_sub S hgQ) hadj).mp hgQ
    · rintro ⟨S₁, g₁⟩ hp₁ ⟨S₂, g₂⟩ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hg₁ := ProbabilityTheory.mem_wGraphFinset.mp (hQ_sub S₁ hp₁.2.1)
      have hg₂ := ProbabilityTheory.mem_wGraphFinset.mp (hQ_sub S₂ hp₂.2.1)
      have hfst : (sinkSet S₁)ᶜ = (sinkSet S₂)ᶜ := by
        have him := congrArg (Finset.image Prod.fst) heq
        simpa [Finset.image_image, Function.comp_def] using him
      have hS : S₁ = S₂ := by
        ext u; have hu := congrArg (some u ∈ ·) hfst
        simpa [compl_sinkSet] using hu
      subst hS
      have hg_eq : g₁ = g₂ := funext fun x ↦ by
        by_cases hx : x ∈ sinkSet S₁
        · exact (hg₁.1 x hx).trans (hg₂.1 x hx).symm
        · have hmem : (x, g₁ x) ∈ (sinkSet S₁)ᶜ.image (fun z ↦ (z, g₂ z)) := by
            rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hx)
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
          rcases Prod.mk.inj hz with ⟨rfl, hg_val⟩
          exact hg_val.symm
      subst hg_eq; rfl
    · intro F hQF
      have hF_mem := mem_incomingForests.mp (hQF_sub F hQF)
      rcases hF_mem with ⟨hFsub, hF_in, _⟩
      let S : Finset V := Finset.univ.filter fun u : V ↦ ∃ y : Option V, (some u, y) ∈ F
      have hS_dom : S ∈ sDom := hback_S F hQF
      have hnotW_iff : ∀ x : Option V, x ∉ sinkSet S ↔ ∃ y : Option V, (x, y) ∈ F := fun x ↦ by
        rcases x with _ | u
        · simp only [mem_sinkSet_none, not_true_eq_false, false_iff, not_exists]
          intro y hy; exact hD_none y (mem_arcFinset.mp (hFsub hy))
        · simp [S, mem_sinkSet_some]
      let g := canonicalWGraph F
      have hfix : ∀ x ∈ sinkSet S, g x = x := fun x hx ↦ by
        have hno : ¬ ∃ y, (x, y) ∈ F := (hnotW_iff x).not.mp (not_not.mpr hx)
        simp [g, canonicalWGraph, hno]
      have hmem_F : ∀ x ∉ sinkSet S, (x, g x) ∈ F := fun x hx ↦ by
        have hex := (hnotW_iff x).mp hx
        simpa [g, canonicalWGraph, hex] using Classical.choose_spec hex
      have hgW : ProbabilityTheory.IsWGraph (sinkSet S) g :=
        isWGraph_of_isIncomingForest hF_in hfix hmem_F
      have hadj : ∀ x ∉ sinkSet S, D.Adj x (g x) := fun x hx ↦
        mem_arcFinset.mp (hFsub (hmem_F x hx))
      have him : (sinkSet S)ᶜ.image (fun x ↦ (x, g x)) = F := by
        ext ⟨x, y⟩; simp only [Finset.mem_image, Finset.mem_compl]
        refine ⟨?_, fun hxy ↦ ?_⟩
        · rintro ⟨z, hz, heqz⟩
          rcases Prod.mk.inj heqz with ⟨rfl, rfl⟩
          exact hmem_F z hz
        · have hx : x ∉ sinkSet S := (hnotW_iff x).mpr ⟨y, hxy⟩
          have hgy : g x = y := canonicalWGraph_spec F hxy (isIncomingForest_iff.mp hF_in).2
          exact ⟨x, hx, Prod.ext rfl hgy⟩
      have hgQ : g ∈ Q_g S := (hmap_mem S hS_dom g (ProbabilityTheory.mem_wGraphFinset.mpr hgW)
        hadj).mpr (him ▸ hQF)
      refine ⟨⟨S, g⟩, Finset.mem_sigma.mpr ⟨hS_dom, Finset.mem_filter.mpr ⟨hgQ, hadj⟩⟩, him⟩
    · rintro ⟨S, g⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      have hgW := ProbabilityTheory.mem_wGraphFinset.mp (hQ_sub S hp.2.1)
      rw [ProbabilityTheory.wGraphWeight_def, productivity_def, Finset.prod_image]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxW := Finset.mem_compl.mp hx
        exact (hP x (g x) (hgW.apply_ne_self hxW).symm).1 (hp.2.2 x hxW)
      · intro x₁ _ x₂ _ heq; exact (Prod.mk.inj heq).1

end SinkAndForestCorrespondence

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
