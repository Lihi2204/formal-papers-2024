module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03569.Transforms

/-!
# Auxiliary Mesh Decomposition and Adaptive Multifidelity Training

This module formalizes the auxiliary intermediate mesh construction, the two-step decomposition of
the general Graph Feedforward Network (GFN) weight and bias transforms into an expansive step
followed by an agglomerative step, the general GFN transform algorithm, and the adaptive
multifidelity master-mesh properties of Morrison, Pichi, and Hesthaven (`arXiv:2406.03569`,
Sections 4.2.3 and 6.2, Algorithms 3 and 4, and Appendix A.5). All results are proved under
standard Lean axioms.

## Main declarations

- Auxiliary mesh construction: `Papers.arxiv_2406_03569.extraNodeFinset`,
  `Papers.arxiv_2406_03569.auxMeshCard`, `Papers.arxiv_2406_03569.neZero_auxMeshCard`,
  `Papers.arxiv_2406_03569.extraNodeEquiv`, `Papers.arxiv_2406_03569.auxMeshInl`,
  `Papers.arxiv_2406_03569.auxMeshInr`, `Papers.arxiv_2406_03569.auxMesh`,
  `Papers.arxiv_2406_03569.auxMesh_nodes_eq`, `Papers.arxiv_2406_03569.nodes_subset_auxMesh`,
  `Papers.arxiv_2406_03569.isExpansive_auxMesh`,
  `Papers.arxiv_2406_03569.hasUniqueLeftNN_auxMesh`,
  `Papers.arxiv_2406_03569.hasUniqueRightNN_auxMesh`.
- Cardinality bijections and general GFN decomposition:
  `Papers.arxiv_2406_03569.card_auxLeftOutFinset_eq_card_eitherRight`,
  `Papers.arxiv_2406_03569.card_auxRightInFinset_eq_card_eitherLeft`,
  `Papers.arxiv_2406_03569.gfnEncWeight_eq_agglomerative_comp_expansive`,
  `Papers.arxiv_2406_03569.gfnEncLayer_eq_agglomerative_comp_expansive`,
  `Papers.arxiv_2406_03569.gfnDecWeight_eq_agglomerative_comp_expansive`,
  `Papers.arxiv_2406_03569.gfnDecBias_eq_agglomerative_comp_expansive`,
  `Papers.arxiv_2406_03569.gfnDecLayer_eq_agglomerative_comp_expansive`.
- General GFN algorithm: `Papers.arxiv_2406_03569.gfnAlgo`,
  `Papers.arxiv_2406_03569.gfnAlgo_eq_gfn`.
- Adaptive multifidelity master-mesh properties:
  `Papers.arxiv_2406_03569.auxMeshCard_le_card_union`,
  `Papers.arxiv_2406_03569.auxMeshCard_lt_card_union_of_mutual_not_mem`,
  `Papers.arxiv_2406_03569.adaptive_step_expansive_and_self_consistent`,
  `Papers.arxiv_2406_03569.adaptiveMeshStep`, `Papers.arxiv_2406_03569.adaptiveMeshSeq`,
  `Papers.arxiv_2406_03569.adaptiveMeshSeq_nodes_mono`,
  `Papers.arxiv_2406_03569.adaptiveMeshSeq_isExpansive_succ`,
  `Papers.arxiv_2406_03569.adaptiveMeshSeq_isExpansive_of_le`.

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 4.2.3 (`\label{eq:master_mesh}`, lines 443–463) and Appendix A.5
  (`\label{app:gfn_decomp}`, lines 1078–1133): `extraNodeFinset`, `auxMeshCard`, `auxMesh`,
  `auxMesh_nodes_eq`, `isExpansive_auxMesh`, `hasUniqueLeftNN_auxMesh`,
  `hasUniqueRightNN_auxMesh`, `card_auxLeftOutFinset_eq_card_eitherRight`,
  `card_auxRightInFinset_eq_card_eitherLeft`, `gfnEncWeight_eq_agglomerative_comp_expansive`,
  `gfnEncLayer_eq_agglomerative_comp_expansive`, `gfnDecWeight_eq_agglomerative_comp_expansive`,
  `gfnDecBias_eq_agglomerative_comp_expansive`, `gfnDecLayer_eq_agglomerative_comp_expansive`.
- Algorithm 3 (`\label{alg:gfn_general}`, lines 467–478): `gfnAlgo`, `gfnAlgo_eq_gfn`.
- Section 6.2 (`\label{sec:adaptive_training}`, lines 623–662) and Algorithm 4
  (`\label{alg:gfn_train}`, lines 641–662): `auxMeshCard_le_card_union`,
  `auxMeshCard_lt_card_union_of_mutual_not_mem`, `adaptive_step_expansive_and_self_consistent`,
  `adaptiveMeshStep`, `adaptiveMeshSeq`, and monotonicity/expansivity theorems.

## Formalization Notes

While the two-step composition of the simplified expansive formula (`M_o → M`) and the simplified
agglomerative formula (`M → M_n`) matches the general GFN transform `M_o → M_n` identically, the
second transition `M → M_n` need not itself satisfy `IsAgglomerative M M_n`, so composing two
general GFN transforms `M_o → M → M_n` can differ from the direct transform `M_o → M_n`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork

/-! ### Auxiliary Intermediate Mesh Construction -/

section AuxiliaryMesh

variable {X : Type*} [MetricSpace X] {N_o N_n : ℕ}

/-- Node indices in `M_n` that receive a leftward arrow from some node in `M_o` without a
matching rightward arrow from that same node. -/
noncomputable def extraNodeFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) : Finset (Fin N_n) := by
  classical
  exact Finset.univ.filter fun i ↦
    ∃ j : Fin N_o, LeftArrow M_o M_n j i ∧ ¬ RightArrow M_o M_n j i

@[simp]
lemma mem_extraNodeFinset (M_o : Mesh X N_o) (M_n : Mesh X N_n) (i : Fin N_n) :
    i ∈ extraNodeFinset M_o M_n ↔
      ∃ j : Fin N_o, LeftArrow M_o M_n j i ∧ ¬ RightArrow M_o M_n j i := by
  classical simp [extraNodeFinset]

/-- Under unique left nearest neighbours, `i` belongs to `extraNodeFinset M_o M_n` if and only if
its unique nearest neighbour in `M_o` does not have a rightward arrow to `i`. -/
theorem mem_extraNodeFinset_iff_not_rightArrow {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (i : Fin N_n) :
    i ∈ extraNodeFinset M_o M_n ↔ ¬ RightArrow M_o M_n (nnLeft M_o M_n hL i) i := by
  rw [mem_extraNodeFinset]
  constructor
  · rintro ⟨j, hjl, hjnr⟩
    rwa [← (leftArrow_iff_eq_nnLeft M_o M_n hL j i).mp hjl]
  · intro hnr
    exact ⟨nnLeft M_o M_n hL i, nnLeft_spec M_o M_n hL i, hnr⟩

/-- No node in `extraNodeFinset M_o M_n` shares a coordinate with any node of `M_o`. -/
theorem extraNodeFinset_pos_ne (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    {i : Fin N_n} (hi : i ∈ extraNodeFinset M_o M_n) (k : Fin N_o) :
    M_n.pos i ≠ M_o.pos k := by
  intro heq
  obtain ⟨j, hjl, hjnr⟩ := (mem_extraNodeFinset M_o M_n i).mp hi
  have hjk : j = k := by
    rw [leftArrow_iff, heq, isNearestIn_pos_iff] at hjl
    exact hjl
  subst hjk
  apply hjnr
  rw [rightArrow_iff, ← heq, isNearestIn_pos_iff]

/-- Coordinates of nodes in `extraNodeFinset M_o M_n` lie outside `M_o.nodes`. -/
theorem extraNodeFinset_pos_not_mem_nodes (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    {i : Fin N_n} (hi : i ∈ extraNodeFinset M_o M_n) :
    M_n.pos i ∉ M_o.nodes := by
  intro hmem
  obtain ⟨k, hk⟩ := (Mesh.mem_nodes M_o).mp hmem
  exact extraNodeFinset_pos_ne M_o M_n hi k hk.symm

/-- Number of nodes in the auxiliary intermediate mesh built from `M_o` and `M_n`. -/
noncomputable def auxMeshCard (M_o : Mesh X N_o) (M_n : Mesh X N_n) : ℕ :=
  N_o + (extraNodeFinset M_o M_n).card

lemma auxMeshCard_def (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    auxMeshCard M_o M_n = N_o + (extraNodeFinset M_o M_n).card := by rfl

/-- The auxiliary mesh has at least as many nodes as `M_o`. -/
theorem le_auxMeshCard (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    N_o ≤ auxMeshCard M_o M_n :=
  Nat.le_add_right N_o _

/-- If `M_o` is nonempty, then the auxiliary mesh cardinality is positive. -/
theorem neZero_auxMeshCard [NeZero N_o] (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    NeZero (auxMeshCard M_o M_n) := by
  rw [auxMeshCard_def]
  have hpos : 0 < N_o := NeZero.pos N_o
  exact ⟨by omega⟩

/-- Enumeration equivalence between `Fin (extraNodeFinset M_o M_n).card` and the subtype of extra
node indices in `M_n`. -/
noncomputable def extraNodeEquiv (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    Fin (extraNodeFinset M_o M_n).card ≃ { i : Fin N_n // i ∈ extraNodeFinset M_o M_n } :=
  (extraNodeFinset M_o M_n).equivFin.symm

/-- Index in `Fin (auxMeshCard M_o M_n)` corresponding to an original node `k : Fin N_o`. -/
noncomputable def auxMeshInl (M_o : Mesh X N_o) (M_n : Mesh X N_n) (k : Fin N_o) :
    Fin (auxMeshCard M_o M_n) :=
  Fin.castAdd (extraNodeFinset M_o M_n).card k

/-- Index in `Fin (auxMeshCard M_o M_n)` corresponding to an extra node index `r`. -/
noncomputable def auxMeshInr (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (r : Fin (extraNodeFinset M_o M_n).card) : Fin (auxMeshCard M_o M_n) :=
  Fin.natAdd N_o r

lemma auxMeshInl_injective (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    Function.Injective (auxMeshInl M_o M_n) :=
  Fin.castAdd_injective _ _

lemma auxMeshInr_injective (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    Function.Injective (auxMeshInr M_o M_n) :=
  Fin.natAdd_injective _ _

lemma auxMeshInl_ne_auxMeshInr (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (k : Fin N_o) (r : Fin (extraNodeFinset M_o M_n).card) :
    auxMeshInl M_o M_n k ≠ auxMeshInr M_o M_n r := by
  intro h
  have hval : k.val = N_o + r.val := congrArg Fin.val h
  omega

/-- Every index in `Fin (auxMeshCard M_o M_n)` arises either from `auxMeshInl` or from
`auxMeshInr`. -/
theorem eq_auxMeshInl_or_auxMeshInr (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (l : Fin (auxMeshCard M_o M_n)) :
    (∃ k : Fin N_o, l = auxMeshInl M_o M_n k) ∨
      (∃ r : Fin (extraNodeFinset M_o M_n).card, l = auxMeshInr M_o M_n r) := by
  refine Fin.addCases (m := N_o) (n := (extraNodeFinset M_o M_n).card)
    (motive := fun x ↦
      (∃ k : Fin N_o, x = auxMeshInl M_o M_n k) ∨
        (∃ r : Fin (extraNodeFinset M_o M_n).card, x = auxMeshInr M_o M_n r))
    (fun k ↦ Or.inl ⟨k, rfl⟩) (fun r ↦ Or.inr ⟨r, rfl⟩) l

private lemma auxMeshPos_injective (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    Function.Injective (Fin.addCases M_o.pos (fun r ↦ M_n.pos (extraNodeEquiv M_o M_n r).1)) := by
  intro a b hab
  rcases eq_auxMeshInl_or_auxMeshInr M_o M_n a with ⟨k₁, rfl⟩ | ⟨r₁, rfl⟩ <;>
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n b with ⟨k₂, rfl⟩ | ⟨r₂, rfl⟩
  · exact congrArg (auxMeshInl M_o M_n) (M_o.injective (by simpa [auxMeshInl] using hab))
  · exact absurd (by simpa [auxMeshInl, auxMeshInr] using hab.symm)
      (extraNodeFinset_pos_ne M_o M_n (extraNodeEquiv M_o M_n r₂).2 k₁)
  · exact absurd (by simpa [auxMeshInl, auxMeshInr] using hab)
      (extraNodeFinset_pos_ne M_o M_n (extraNodeEquiv M_o M_n r₁).2 k₂)
  · have hval : (extraNodeEquiv M_o M_n r₁).1 = (extraNodeEquiv M_o M_n r₂).1 :=
      M_n.injective (by simpa [auxMeshInr] using hab)
    exact congrArg (auxMeshInr M_o M_n) ((extraNodeEquiv M_o M_n).injective (Subtype.ext hval))

private lemma extraNodeFinset_pos_ne_of_unique {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) {i : Fin N_n} (hi : i ∈ extraNodeFinset M_o M_n)
    (k : Fin N_o) : M_n.pos i ≠ M_o.pos k := by
  intro heq
  have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL i).mp hi
  have hl : LeftArrow M_o M_n k i := by rw [leftArrow_iff, heq, isNearestIn_pos_iff]
  rw [← (leftArrow_iff_eq_nnLeft M_o M_n hL k i).mp hl] at hnr
  exact hnr (by rw [rightArrow_iff, ← heq, isNearestIn_pos_iff])

/-- Auxiliary intermediate mesh combining all nodes of `M_o` with the extra nodes of `M_n` that
have a leftward arrow from `M_o` without a matching rightward arrow. -/
noncomputable def auxMesh (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (hL : HasUniqueLeftNN M_o M_n) : Mesh X (auxMeshCard M_o M_n) where
  pos := Fin.addCases M_o.pos (fun r ↦ M_n.pos (extraNodeEquiv M_o M_n r).1)
  injective := by
    intro a b hab
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n a with ⟨k₁, rfl⟩ | ⟨r₁, rfl⟩ <;>
      rcases eq_auxMeshInl_or_auxMeshInr M_o M_n b with ⟨k₂, rfl⟩ | ⟨r₂, rfl⟩
    · exact congrArg (auxMeshInl M_o M_n) (M_o.injective (by simpa [auxMeshInl] using hab))
    · exact absurd (by simpa [auxMeshInl, auxMeshInr] using hab.symm)
        (extraNodeFinset_pos_ne_of_unique hL (extraNodeEquiv M_o M_n r₂).2 k₁)
    · exact absurd (by simpa [auxMeshInl, auxMeshInr] using hab)
        (extraNodeFinset_pos_ne_of_unique hL (extraNodeEquiv M_o M_n r₁).2 k₂)
    · have hval : (extraNodeEquiv M_o M_n r₁).1 = (extraNodeEquiv M_o M_n r₂).1 :=
        M_n.injective (by simpa [auxMeshInr] using hab)
      exact congrArg (auxMeshInr M_o M_n) ((extraNodeEquiv M_o M_n).injective (Subtype.ext hval))

@[simp]
lemma auxMesh_pos_inl {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (k : Fin N_o) :
    (auxMesh M_o M_n hL).pos (auxMeshInl M_o M_n k) = M_o.pos k := by
  simp [auxMesh, auxMeshInl]

@[simp]
lemma auxMesh_pos_inr {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (r : Fin (extraNodeFinset M_o M_n).card) :
    (auxMesh M_o M_n hL).pos (auxMeshInr M_o M_n r) = M_n.pos (extraNodeEquiv M_o M_n r).1 := by
  simp [auxMesh, auxMeshInr]

/-- Node set of the auxiliary mesh: `M_o.nodes` together with coordinates of all extra nodes. -/
theorem auxMesh_nodes_eq {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) :
    (auxMesh M_o M_n hL).nodes =
      M_o.nodes ∪ { x | ∃ i ∈ extraNodeFinset M_o M_n, M_n.pos i = x } := by
  ext x
  rw [Mesh.mem_nodes, Set.mem_union, Mesh.mem_nodes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, rfl⟩
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl ⟨k, (auxMesh_pos_inl hL k).symm⟩
    · exact Or.inr ⟨(extraNodeEquiv M_o M_n r).1, (extraNodeEquiv M_o M_n r).2,
        (auxMesh_pos_inr hL r).symm⟩
  · rintro (⟨k, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨auxMeshInl M_o M_n k, auxMesh_pos_inl hL k⟩
    · refine ⟨auxMeshInr M_o M_n ((extraNodeEquiv M_o M_n).symm ⟨i, hi⟩), ?_⟩
      simp [auxMesh_pos_inr]

/-- Every node of `M_o` belongs to the auxiliary mesh. -/
theorem nodes_subset_auxMesh {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) :
    M_o.nodes ⊆ (auxMesh M_o M_n hL).nodes := by
  rw [auxMesh_nodes_eq hL]
  exact Set.subset_union_left

/-- The transition `M_o → auxMesh M_o M_n hL` is expansive. -/
theorem isExpansive_auxMesh {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) :
    IsExpansive M_o (auxMesh M_o M_n hL) :=
  isExpansive_of_nodes_subset (nodes_subset_auxMesh hL)

/-- Every node of the auxiliary mesh has a unique nearest neighbour in `M_o`. -/
theorem hasUniqueLeftNN_auxMesh {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) :
    HasUniqueLeftNN M_o (auxMesh M_o M_n hL) := by
  rw [hasUniqueLeftNN_iff]
  intro l
  rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, auxMesh_pos_inl, isNearestIn_pos_iff]
    · dsimp only at hk'
      rw [leftArrow_iff, auxMesh_pos_inl, isNearestIn_pos_iff] at hk'
      exact hk'
  · refine ⟨nnLeft M_o M_n hL (extraNodeEquiv M_o M_n r).1, ?_, fun k' hk' ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, auxMesh_pos_inr, ← leftArrow_iff]
      exact nnLeft_spec M_o M_n hL (extraNodeEquiv M_o M_n r).1
    · dsimp only at hk'
      rw [leftArrow_iff, auxMesh_pos_inr, ← leftArrow_iff] at hk'
      exact (leftArrow_iff_eq_nnLeft M_o M_n hL k' (extraNodeEquiv M_o M_n r).1).mp hk'

@[simp]
lemma nnLeft_auxMesh_inl {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (k : Fin N_o) :
    nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) (auxMeshInl M_o M_n k) = k := by
  symm
  refine (leftArrow_iff_eq_nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) k _).mp ?_
  rw [leftArrow_iff, auxMesh_pos_inl, isNearestIn_pos_iff]

@[simp]
lemma nnLeft_auxMesh_inr {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (r : Fin (extraNodeFinset M_o M_n).card) :
    nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) (auxMeshInr M_o M_n r) =
      nnLeft M_o M_n hL (extraNodeEquiv M_o M_n r).1 := by
  symm
  refine (leftArrow_iff_eq_nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) _ _).mp ?_
  rw [leftArrow_iff, auxMesh_pos_inr, ← leftArrow_iff]
  exact nnLeft_spec M_o M_n hL (extraNodeEquiv M_o M_n r).1

/-- Every node of the auxiliary mesh has a unique nearest neighbour in `M_n`. -/
theorem hasUniqueRightNN_auxMesh {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) :
    HasUniqueRightNN (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) M_n := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp h).1
  have hR := ((hasUniqueNN_iff M_o M_n).mp h).2
  rw [hasUniqueRightNN_iff]
  intro l
  rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l with ⟨k, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨nnRight M_o M_n hR k, ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [rightArrow_iff, auxMesh_pos_inl, ← rightArrow_iff]
      exact nnRight_spec M_o M_n hR k
    · dsimp only at hj
      rw [rightArrow_iff, auxMesh_pos_inl, ← rightArrow_iff] at hj
      exact (rightArrow_iff_eq_nnRight M_o M_n hR k j).mp hj
  · refine ⟨(extraNodeEquiv M_o M_n r).1, ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [rightArrow_iff, auxMesh_pos_inr, isNearestIn_pos_iff]
    · dsimp only at hj
      rw [rightArrow_iff, auxMesh_pos_inr, isNearestIn_pos_iff] at hj
      exact hj

@[simp]
lemma nnRight_auxMesh_inl {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) (k : Fin N_o) :
    nnRight (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) M_n
        (hasUniqueRightNN_auxMesh h) (auxMeshInl M_o M_n k) =
      nnRight M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).2 k := by
  symm
  refine (rightArrow_iff_eq_nnRight _ M_n (hasUniqueRightNN_auxMesh h) _ _).mp ?_
  rw [rightArrow_iff, auxMesh_pos_inl, ← rightArrow_iff]
  exact nnRight_spec M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).2 k

@[simp]
lemma nnRight_auxMesh_inr {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) (r : Fin (extraNodeFinset M_o M_n).card) :
    nnRight (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) M_n
        (hasUniqueRightNN_auxMesh h) (auxMeshInr M_o M_n r) =
      (extraNodeEquiv M_o M_n r).1 := by
  symm
  refine (rightArrow_iff_eq_nnRight _ M_n (hasUniqueRightNN_auxMesh h) _ _).mp ?_
  rw [rightArrow_iff, auxMesh_pos_inr, isNearestIn_pos_iff]

end AuxiliaryMesh

/-! ### Cardinality Bijections and General GFN Decomposition -/

section GeneralDecomposition

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

private lemma rightArrow_auxMesh_inl_iff {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (k : Fin N_o) (j : Fin N_n) :
    RightArrow (auxMesh M_o M_n hL) M_n (auxMeshInl M_o M_n k) j ↔ RightArrow M_o M_n k j := by
  rw [rightArrow_iff, auxMesh_pos_inl, rightArrow_iff]

private lemma rightArrow_auxMesh_inr_iff {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (r : Fin (extraNodeFinset M_o M_n).card) (j : Fin N_n) :
    RightArrow (auxMesh M_o M_n hL) M_n (auxMeshInr M_o M_n r) j ↔
      j = (extraNodeEquiv M_o M_n r).1 := by
  rw [rightArrow_iff, auxMesh_pos_inr, isNearestIn_pos_iff]

/-- First cardinality bijection of the general GFN decomposition: the number of nodes in the
auxiliary mesh pointing leftward to `k` equals the either-arrow degree of `k` in `M_n`. -/
theorem card_auxLeftOutFinset_eq_card_eitherRight {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) (k : Fin N_o) :
    (leftOutFinset M_o (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) k).card =
      (eitherRightFinset M_o M_n k).card := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp h).1
  have hR := ((hasUniqueNN_iff M_o M_n).mp h).2
  let M := auxMesh M_o M_n hL
  let φ : Fin (auxMeshCard M_o M_n) → Fin N_n :=
    Fin.addCases (fun _ ↦ nnRight M_o M_n hR k) (fun r ↦ (extraNodeEquiv M_o M_n r).1)
  have hφ_inl : ∀ k', φ (auxMeshInl M_o M_n k') = nnRight M_o M_n hR k := fun k' ↦
    Fin.addCases_left k'
  have hφ_inr : ∀ r, φ (auxMeshInr M_o M_n r) = (extraNodeEquiv M_o M_n r).1 := fun r ↦
    Fin.addCases_right r
  refine Finset.card_bij (fun l _ ↦ φ l) ?_ ?_ ?_
  · intro l hl
    rw [mem_leftOutFinset, leftArrow_iff_eq_nnLeft M_o M (hasUniqueLeftNN_auxMesh hL)] at hl
    rw [mem_eitherRightFinset, eitherArrow_iff]
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l with ⟨k', rfl⟩ | ⟨r, rfl⟩
    · rw [hφ_inl]
      exact Or.inr (nnRight_spec M_o M_n hR k)
    · rw [hφ_inr]
      rw [nnLeft_auxMesh_inr] at hl
      exact Or.inl ((leftArrow_iff_eq_nnLeft M_o M_n hL k _).mpr hl)
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_leftOutFinset, leftArrow_iff_eq_nnLeft M_o M (hasUniqueLeftNN_auxMesh hL)] at hl₁ hl₂
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l₁ with ⟨k₁, rfl⟩ | ⟨r₁, rfl⟩ <;>
      rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l₂ with ⟨k₂, rfl⟩ | ⟨r₂, rfl⟩
    · rw [nnLeft_auxMesh_inl] at hl₁ hl₂
      rw [← hl₁, ← hl₂]
    · rw [hφ_inl, hφ_inr] at heq
      rw [nnLeft_auxMesh_inr] at hl₂
      have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL _).mp (extraNodeEquiv M_o M_n r₂).2
      rw [← hl₂, ← heq] at hnr
      exact absurd (nnRight_spec M_o M_n hR k) hnr
    · rw [hφ_inr, hφ_inl] at heq
      rw [nnLeft_auxMesh_inr] at hl₁
      have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL _).mp (extraNodeEquiv M_o M_n r₁).2
      rw [← hl₁, heq] at hnr
      exact absurd (nnRight_spec M_o M_n hR k) hnr
    · rw [hφ_inr, hφ_inr] at heq
      exact congrArg (auxMeshInr M_o M_n) ((extraNodeEquiv M_o M_n).injective (Subtype.ext heq))
  · intro i hi
    rw [mem_eitherRightFinset, eitherArrow_iff] at hi
    by_cases hri : RightArrow M_o M_n k i
    · refine ⟨auxMeshInl M_o M_n k, ?_, ?_⟩
      · rw [mem_leftOutFinset, leftArrow_iff_eq_nnLeft M_o M (hasUniqueLeftNN_auxMesh hL),
          nnLeft_auxMesh_inl]
      · rw [hφ_inl]
        exact ((rightArrow_iff_eq_nnRight M_o M_n hR k i).mp hri).symm
    · have hli : LeftArrow M_o M_n k i := hi.resolve_right hri
      have hiE : i ∈ extraNodeFinset M_o M_n :=
        (mem_extraNodeFinset M_o M_n i).mpr ⟨k, hli, hri⟩
      let r := (extraNodeEquiv M_o M_n).symm ⟨i, hiE⟩
      refine ⟨auxMeshInr M_o M_n r, ?_, ?_⟩
      · rw [mem_leftOutFinset, leftArrow_iff_eq_nnLeft M_o M (hasUniqueLeftNN_auxMesh hL),
          nnLeft_auxMesh_inr]
        simpa [r] using (leftArrow_iff_eq_nnLeft M_o M_n hL k i).mp hli
      · rw [hφ_inr]
        simp [r]

private lemma sum_rightInFinset_auxMesh_eq_sum_eitherLeft {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (j : Fin N_n) (f : Fin N_o → ℝ) :
    ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n j,
        f (nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) l) =
      ∑ k ∈ eitherLeftFinset M_o M_n j, f k := by
  let M := auxMesh M_o M_n hL
  let hL_aux := hasUniqueLeftNN_auxMesh hL
  refine Finset.sum_bij (fun l _ ↦ nnLeft M_o M hL_aux l) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl
    rw [mem_rightInFinset] at hl
    rw [mem_eitherLeftFinset, eitherArrow_iff]
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · rw [nnLeft_auxMesh_inl]
      exact Or.inr ((rightArrow_auxMesh_inl_iff hL k j).mp hl)
    · have hj : j = (extraNodeEquiv M_o M_n r).1 := (rightArrow_auxMesh_inr_iff hL r j).mp hl
      rw [nnLeft_auxMesh_inr, ← hj]
      exact Or.inl (nnLeft_spec M_o M_n hL j)
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_rightInFinset] at hl₁ hl₂
    rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l₁ with ⟨k₁, rfl⟩ | ⟨r₁, rfl⟩ <;>
      rcases eq_auxMeshInl_or_auxMeshInr M_o M_n l₂ with ⟨k₂, rfl⟩ | ⟨r₂, rfl⟩
    · rw [nnLeft_auxMesh_inl, nnLeft_auxMesh_inl] at heq
      rw [heq]
    · rw [nnLeft_auxMesh_inl, nnLeft_auxMesh_inr] at heq
      have hr₁ : RightArrow M_o M_n k₁ j := (rightArrow_auxMesh_inl_iff hL k₁ j).mp hl₁
      have hj₂ : j = (extraNodeEquiv M_o M_n r₂).1 := (rightArrow_auxMesh_inr_iff hL r₂ j).mp hl₂
      have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL _).mp (extraNodeEquiv M_o M_n r₂).2
      rw [← heq, ← hj₂] at hnr
      exact absurd hr₁ hnr
    · rw [nnLeft_auxMesh_inr, nnLeft_auxMesh_inl] at heq
      have hr₂ : RightArrow M_o M_n k₂ j := (rightArrow_auxMesh_inl_iff hL k₂ j).mp hl₂
      have hj₁ : j = (extraNodeEquiv M_o M_n r₁).1 := (rightArrow_auxMesh_inr_iff hL r₁ j).mp hl₁
      have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL _).mp (extraNodeEquiv M_o M_n r₁).2
      rw [heq, ← hj₁] at hnr
      exact absurd hr₂ hnr
    · have hj₁ : j = (extraNodeEquiv M_o M_n r₁).1 := (rightArrow_auxMesh_inr_iff hL r₁ j).mp hl₁
      have hj₂ : j = (extraNodeEquiv M_o M_n r₂).1 := (rightArrow_auxMesh_inr_iff hL r₂ j).mp hl₂
      exact congrArg (auxMeshInr M_o M_n)
        ((extraNodeEquiv M_o M_n).injective (Subtype.ext (hj₁.symm.trans hj₂)))
  · intro k hk
    rw [mem_eitherLeftFinset, eitherArrow_iff] at hk
    by_cases hrk : RightArrow M_o M_n k j
    · refine ⟨auxMeshInl M_o M_n k, ?_, nnLeft_auxMesh_inl hL k⟩
      rw [mem_rightInFinset]
      exact (rightArrow_auxMesh_inl_iff hL k j).mpr hrk
    · have hlk : LeftArrow M_o M_n k j := hk.resolve_right hrk
      have hjE : j ∈ extraNodeFinset M_o M_n :=
        (mem_extraNodeFinset M_o M_n j).mpr ⟨k, hlk, hrk⟩
      let r := (extraNodeEquiv M_o M_n).symm ⟨j, hjE⟩
      refine ⟨auxMeshInr M_o M_n r, ?_, ?_⟩
      · rw [mem_rightInFinset, rightArrow_auxMesh_inr_iff]
        simp [r]
      · rw [nnLeft_auxMesh_inr]
        simpa [r] using ((leftArrow_iff_eq_nnLeft M_o M_n hL k j).mp hlk).symm

/-- Second cardinality bijection of the general GFN decomposition: the number of nodes in the
auxiliary mesh pointing rightward to `j` equals the either-arrow neighbourhood size of `j` in
`M_o`. -/
theorem card_auxRightInFinset_eq_card_eitherLeft {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (j : Fin N_n) :
    (rightInFinset (auxMesh M_o M_n hL) M_n j).card = (eitherLeftFinset M_o M_n j).card := by
  have hsum := sum_rightInFinset_auxMesh_eq_sum_eitherLeft hL j (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact Nat.cast_injective hsum

/-- General GFN encoder weight decomposition: applying the simplified expansive step to the
auxiliary mesh followed by the simplified agglomerative step to `M_n` equals the direct general
GFN encoder weight transform. -/
theorem gfnEncWeight_eq_agglomerative_comp_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) (W_e : Matrix (Fin L) (Fin N_o) ℝ) :
    agglomerativeEncWeight (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) M_n
        (expansiveEncWeight M_o (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1)
          (hasUniqueLeftNN_auxMesh ((hasUniqueNN_iff M_o M_n).mp h).1) W_e) =
      gfnEncWeight M_o M_n W_e := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp h).1
  ext i j
  rw [agglomerativeEncWeight_apply, gfnEncWeight_apply]
  have hrew :
      ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n j,
          expansiveEncWeight M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) W_e i l =
        ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n j,
          (W_e i (nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) l) /
            ((eitherRightFinset M_o M_n
              (nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) l)).card : ℝ)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [expansiveEncWeight_apply, card_auxLeftOutFinset_eq_card_eitherRight h]
  rw [hrew]
  exact sum_rightInFinset_auxMesh_eq_sum_eitherLeft hL j
    (fun k ↦ W_e i k / ((eitherRightFinset M_o M_n k).card : ℝ))

/-- General GFN encoder layer decomposition into an expansive step followed by an agglomerative
step via the auxiliary mesh. -/
theorem gfnEncLayer_eq_agglomerative_comp_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (h : HasUniqueNN M_o M_n) (enc : AffineLayer N_o L) :
    agglomerativeEncLayer (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1) M_n
        (expansiveEncLayer M_o (auxMesh M_o M_n ((hasUniqueNN_iff M_o M_n).mp h).1)
          (hasUniqueLeftNN_auxMesh ((hasUniqueNN_iff M_o M_n).mp h).1) enc) =
      gfnEncLayer M_o M_n enc := by
  ext i j
  · simp [gfnEncWeight_eq_agglomerative_comp_expansive h]
  · simp

/-- General GFN decoder weight decomposition into an expansive step followed by an agglomerative
step via the auxiliary mesh. -/
theorem gfnDecWeight_eq_agglomerative_comp_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (W_d : Matrix (Fin N_o) (Fin L) ℝ) :
    agglomerativeDecWeight (auxMesh M_o M_n hL) M_n
        (expansiveDecWeight M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) W_d) =
      gfnDecWeight M_o M_n W_d := by
  ext i j
  rw [agglomerativeDecWeight_apply, gfnDecWeight_apply,
    card_auxRightInFinset_eq_card_eitherLeft hL i]
  congr 1
  have hrew :
      ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n i,
          expansiveDecWeight M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) W_d l j =
        ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n i,
          W_d (nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) l) j :=
    Finset.sum_congr rfl fun l _ ↦ expansiveDecWeight_apply _ _ _ _ _ _
  rw [hrew]
  exact sum_rightInFinset_auxMesh_eq_sum_eitherLeft hL i (fun k ↦ W_d k j)

/-- General GFN decoder bias decomposition into an expansive step followed by an agglomerative
step via the auxiliary mesh. -/
theorem gfnDecBias_eq_agglomerative_comp_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (b_d : Fin N_o → ℝ) :
    agglomerativeDecBias (auxMesh M_o M_n hL) M_n
        (expansiveDecBias M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) b_d) =
      gfnDecBias M_o M_n b_d := by
  ext i
  rw [agglomerativeDecBias_apply, gfnDecBias_apply,
    card_auxRightInFinset_eq_card_eitherLeft hL i]
  congr 1
  have hrew :
      ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n i,
          expansiveDecBias M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) b_d l =
        ∑ l ∈ rightInFinset (auxMesh M_o M_n hL) M_n i,
          b_d (nnLeft M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) l) :=
    Finset.sum_congr rfl fun l _ ↦ expansiveDecBias_apply _ _ _ _ _
  rw [hrew]
  exact sum_rightInFinset_auxMesh_eq_sum_eitherLeft hL i b_d

/-- General GFN decoder layer decomposition into an expansive step followed by an agglomerative
step via the auxiliary mesh. -/
theorem gfnDecLayer_eq_agglomerative_comp_expansive {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) (dec : AffineLayer L N_o) :
    agglomerativeDecLayer (auxMesh M_o M_n hL) M_n
        (expansiveDecLayer M_o (auxMesh M_o M_n hL) (hasUniqueLeftNN_auxMesh hL) dec) =
      gfnDecLayer M_o M_n dec := by
  ext i j
  · simp [gfnDecWeight_eq_agglomerative_comp_expansive hL]
  · simp [gfnDecBias_eq_agglomerative_comp_expansive hL]

/-- General GFN transform algorithm: constructs the auxiliary intermediate mesh, applies
`expandAlgo` from `M_o` to the auxiliary mesh, and then applies `agglomerateAlgo` to `M_n`. -/
noncomputable def gfnAlgo (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    Matrix (Fin L) (Fin N_n) ℝ × Matrix (Fin N_n) (Fin L) ℝ × (Fin N_n → ℝ) :=
  let hL := ((hasUniqueNN_iff M_o M_n).mp h).1
  let M := auxMesh M_o M_n hL
  let res := expandAlgo M_o M (hasUniqueLeftNN_auxMesh hL) W_e W_d b_d
  agglomerateAlgo M M_n (hasUniqueRightNN_auxMesh h) res.1 res.2.1 res.2.2

lemma gfnAlgo_def (M_o : Mesh X N_o) (M_n : Mesh X N_n) (h : HasUniqueNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    gfnAlgo M_o M_n h W_e W_d b_d =
      let hL := ((hasUniqueNN_iff M_o M_n).mp h).1
      let M := auxMesh M_o M_n hL
      let res := expandAlgo M_o M (hasUniqueLeftNN_auxMesh hL) W_e W_d b_d
      agglomerateAlgo M M_n (hasUniqueRightNN_auxMesh h) res.1 res.2.1 res.2.2 := by rfl

/-- Correctness of the general GFN transform algorithm: composing `expandAlgo` and
`agglomerateAlgo` through the auxiliary mesh computes the general GFN weight and bias
transforms. -/
theorem gfnAlgo_eq_gfn (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (h : HasUniqueNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    gfnAlgo M_o M_n h W_e W_d b_d =
      (gfnEncWeight M_o M_n W_e, gfnDecWeight M_o M_n W_d, gfnDecBias M_o M_n b_d) := by
  have hL := ((hasUniqueNN_iff M_o M_n).mp h).1
  rw [gfnAlgo_def]
  simp only [expandAlgo_eq_expansive, agglomerateAlgo_eq_agglomerative,
    gfnEncWeight_eq_agglomerative_comp_expansive h,
    gfnDecWeight_eq_agglomerative_comp_expansive hL,
    gfnDecBias_eq_agglomerative_comp_expansive hL]

end GeneralDecomposition

/-! ### Adaptive Multifidelity Training Master Mesh Properties -/

section AdaptiveTraining

variable {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}

private lemma disjoint_nodeFinset_extraImage [DecidableEq X]
    (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    Disjoint M_o.nodeFinset ((extraNodeFinset M_o M_n).image M_n.pos) := by
  rw [Finset.disjoint_left]
  intro x hx₀ hxE
  obtain ⟨k, hk⟩ := (Mesh.mem_nodeFinset M_o).mp hx₀
  obtain ⟨i, hiE, hi⟩ := Finset.mem_image.mp hxE
  exact extraNodeFinset_pos_ne M_o M_n hiE k (hi.trans hk.symm)

private lemma card_union_extraImage [DecidableEq X] (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    (M_o.nodeFinset ∪ (extraNodeFinset M_o M_n).image M_n.pos).card = auxMeshCard M_o M_n := by
  rw [Finset.card_union_of_disjoint (disjoint_nodeFinset_extraImage M_o M_n),
    Mesh.card_nodeFinset, Finset.card_image_of_injective _ M_n.injective, auxMeshCard_def]

private lemma union_extraImage_subset_union [DecidableEq X]
    (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    M_o.nodeFinset ∪ (extraNodeFinset M_o M_n).image M_n.pos ⊆
      M_o.nodeFinset ∪ M_n.nodeFinset := by
  refine Finset.union_subset_union_right ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (Mesh.mem_nodeFinset M_n).mpr ⟨i, rfl⟩

/-- The auxiliary master mesh never contains more nodes than the naive union `M_o ∪ M_n`. -/
theorem auxMeshCard_le_card_union [DecidableEq X] (M_o : Mesh X N_o) (M_n : Mesh X N_n) :
    auxMeshCard M_o M_n ≤ (M_o.nodeFinset ∪ M_n.nodeFinset).card := by
  rw [← card_union_extraImage M_o M_n]
  exact Finset.card_le_card (union_extraImage_subset_union M_o M_n)

/-- If some node `i_n` of `M_n` lies outside `M_o.nodes` and forms a mutual nearest-neighbour pair
with its unique nearest neighbour in `M_o`, then the auxiliary master mesh is strictly smaller
than the naive union `M_o ∪ M_n`. -/
theorem auxMeshCard_lt_card_union_of_mutual_not_mem [DecidableEq X]
    {M_o : Mesh X N_o} {M_n : Mesh X N_n} (hL : HasUniqueLeftNN M_o M_n)
    (i_n : Fin N_n) (hnot : M_n.pos i_n ∉ M_o.nodes)
    (hboth : BothArrow M_o M_n (nnLeft M_o M_n hL i_n) i_n) :
    auxMeshCard M_o M_n < (M_o.nodeFinset ∪ M_n.nodeFinset).card := by
  rw [← card_union_extraImage M_o M_n]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨union_extraImage_subset_union M_o M_n, fun heq ↦ ?_⟩)
  have hmem : M_n.pos i_n ∈ M_o.nodeFinset ∪ (extraNodeFinset M_o M_n).image M_n.pos := by
    rw [heq]
    exact Finset.mem_union_right _ ((Mesh.mem_nodeFinset M_n).mpr ⟨i_n, rfl⟩)
  rcases Finset.mem_union.mp hmem with h₀ | hE
  · exact hnot ((Mesh.mem_nodes M_o).mpr ((Mesh.mem_nodeFinset M_o).mp h₀))
  · obtain ⟨i, hiE, hi⟩ := Finset.mem_image.mp hE
    have hieq : i = i_n := M_n.injective hi
    subst hieq
    have hnr := (mem_extraNodeFinset_iff_not_rightArrow hL i).mp hiE
    exact hnr ((bothArrow_iff M_o M_n (nnLeft M_o M_n hL i) i).mp hboth).2

/-- Each adaptive master-mesh update `M_o → auxMesh M_o M_n hL` is expansive and self-consistent:
transforming encoder weights, decoder weights, and decoder biases forward to the auxiliary mesh
and back to `M_o` recovers them with zero information loss. -/
theorem adaptive_step_expansive_and_self_consistent [NeZero N_o]
    {M_o : Mesh X N_o} {M_n : Mesh X N_n} (hL : HasUniqueLeftNN M_o M_n)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (W_d : Matrix (Fin N_o) (Fin L) ℝ)
    (b_d : Fin N_o → ℝ) :
    IsExpansive M_o (auxMesh M_o M_n hL) ∧
      gfnEncWeight (auxMesh M_o M_n hL) M_o (gfnEncWeight M_o (auxMesh M_o M_n hL) W_e) = W_e ∧
      gfnDecWeight (auxMesh M_o M_n hL) M_o (gfnDecWeight M_o (auxMesh M_o M_n hL) W_d) = W_d ∧
      gfnDecBias (auxMesh M_o M_n hL) M_o (gfnDecBias M_o (auxMesh M_o M_n hL) b_d) = b_d := by
  have _ : NeZero (auxMeshCard M_o M_n) := neZero_auxMeshCard M_o M_n
  have hexp : IsExpansive M_o (auxMesh M_o M_n hL) := isExpansive_auxMesh hL
  have hL_aux : HasUniqueLeftNN M_o (auxMesh M_o M_n hL) := hasUniqueLeftNN_auxMesh hL
  exact ⟨hexp,
    gfnEncWeight_self_consistent hexp hL_aux W_e,
    gfnDecWeight_self_consistent hexp hL_aux W_d,
    gfnDecBias_self_consistent hexp hL_aux b_d⟩

/-- Single adaptive master-mesh update step on variable-size meshes, adding the nodes of `M_n`
that have a leftward arrow from `M_o` without a matching rightward arrow. -/
noncomputable def adaptiveMeshStep (M_o M_n : Σ N : ℕ, Mesh X N) : Σ N : ℕ, Mesh X N :=
  ⟨auxMeshCard M_o.2 M_n.2,
   ⟨Fin.addCases M_o.2.pos (fun r ↦ M_n.2.pos (extraNodeEquiv M_o.2 M_n.2 r).1),
    auxMeshPos_injective M_o.2 M_n.2⟩⟩

@[simp]
lemma adaptiveMeshStep_fst (M_o M_n : Σ N : ℕ, Mesh X N) :
    (adaptiveMeshStep M_o M_n).1 = auxMeshCard M_o.2 M_n.2 := by rfl

/-- When `HasUniqueLeftNN M_o M_n` holds, `adaptiveMeshStep` produces the pair
`⟨auxMeshCard M_o M_n, auxMesh M_o M_n hL⟩`. -/
lemma adaptiveMeshStep_eq_auxMesh {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hL : HasUniqueLeftNN M_o M_n) :
    adaptiveMeshStep ⟨N_o, M_o⟩ ⟨N_n, M_n⟩ = ⟨auxMeshCard M_o M_n, auxMesh M_o M_n hL⟩ := by rfl

/-- Node set of `adaptiveMeshStep M_o M_n`. -/
theorem adaptiveMeshStep_nodes_eq (M_o M_n : Σ N : ℕ, Mesh X N) :
    (adaptiveMeshStep M_o M_n).2.nodes =
      M_o.2.nodes ∪ { x | ∃ i ∈ extraNodeFinset M_o.2 M_n.2, M_n.2.pos i = x } := by
  ext x
  rw [Mesh.mem_nodes, Set.mem_union, Mesh.mem_nodes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨l, rfl⟩
    rcases eq_auxMeshInl_or_auxMeshInr M_o.2 M_n.2 l with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl ⟨k, by simp [adaptiveMeshStep, auxMeshInl]⟩
    · exact Or.inr ⟨(extraNodeEquiv M_o.2 M_n.2 r).1, (extraNodeEquiv M_o.2 M_n.2 r).2,
        by simp [adaptiveMeshStep, auxMeshInr]⟩
  · rintro (⟨k, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨auxMeshInl M_o.2 M_n.2 k, by simp [adaptiveMeshStep, auxMeshInl]⟩
    · refine ⟨auxMeshInr M_o.2 M_n.2 ((extraNodeEquiv M_o.2 M_n.2).symm ⟨i, hi⟩), ?_⟩
      simp [adaptiveMeshStep, auxMeshInr]

/-- Every node of `M_o` is preserved by `adaptiveMeshStep`. -/
theorem nodes_subset_adaptiveMeshStep (M_o M_n : Σ N : ℕ, Mesh X N) :
    M_o.2.nodes ⊆ (adaptiveMeshStep M_o M_n).2.nodes := by
  rw [adaptiveMeshStep_nodes_eq]
  exact Set.subset_union_left

/-- Every single adaptive master-mesh update is expansive. -/
theorem isExpansive_adaptiveMeshStep (M_o M_n : Σ N : ℕ, Mesh X N) :
    IsExpansive M_o.2 (adaptiveMeshStep M_o M_n).2 :=
  isExpansive_of_nodes_subset (nodes_subset_adaptiveMeshStep M_o M_n)

/-- Iterative sequence of adaptive master meshes `M^0, M^1, ...` generated from an initial master
mesh `M₀` and a stream of training meshes `train`. -/
noncomputable def adaptiveMeshSeq (M₀ : Σ N : ℕ, Mesh X N)
    (train : ℕ → Σ N : ℕ, Mesh X N) : ℕ → Σ N : ℕ, Mesh X N
  | 0 => M₀
  | t + 1 => adaptiveMeshStep (adaptiveMeshSeq M₀ train t) (train t)

@[simp]
lemma adaptiveMeshSeq_zero (M₀ : Σ N : ℕ, Mesh X N) (train : ℕ → Σ N : ℕ, Mesh X N) :
    adaptiveMeshSeq M₀ train 0 = M₀ := by rfl

@[simp]
lemma adaptiveMeshSeq_succ (M₀ : Σ N : ℕ, Mesh X N) (train : ℕ → Σ N : ℕ, Mesh X N) (t : ℕ) :
    adaptiveMeshSeq M₀ train (t + 1) =
      adaptiveMeshStep (adaptiveMeshSeq M₀ train t) (train t) := by
  rfl

/-- One-step inclusion `M^t.nodes ⊆ M^{t+1}.nodes` for the adaptive master-mesh sequence. -/
theorem adaptiveMeshSeq_nodes_subset_succ (M₀ : Σ N : ℕ, Mesh X N)
    (train : ℕ → Σ N : ℕ, Mesh X N) (t : ℕ) :
    (adaptiveMeshSeq M₀ train t).2.nodes ⊆ (adaptiveMeshSeq M₀ train (t + 1)).2.nodes :=
  nodes_subset_adaptiveMeshStep (adaptiveMeshSeq M₀ train t) (train t)

/-- Hierarchical monotonicity `M^s.nodes ⊆ M^t.nodes` for all `s ≤ t` in the adaptive master-mesh
sequence. -/
theorem adaptiveMeshSeq_nodes_mono (M₀ : Σ N : ℕ, Mesh X N) (train : ℕ → Σ N : ℕ, Mesh X N)
    {s t : ℕ} (hst : s ≤ t) :
    (adaptiveMeshSeq M₀ train s).2.nodes ⊆ (adaptiveMeshSeq M₀ train t).2.nodes := by
  induction t, hst using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k _ ih => exact ih.trans (adaptiveMeshSeq_nodes_subset_succ M₀ train k)

/-- Every single-step transition `M^t → M^{t+1}` of the adaptive master-mesh sequence is
expansive. -/
theorem adaptiveMeshSeq_isExpansive_succ (M₀ : Σ N : ℕ, Mesh X N)
    (train : ℕ → Σ N : ℕ, Mesh X N) (t : ℕ) :
    IsExpansive (adaptiveMeshSeq M₀ train t).2 (adaptiveMeshSeq M₀ train (t + 1)).2 :=
  isExpansive_of_nodes_subset (adaptiveMeshSeq_nodes_subset_succ M₀ train t)

/-- Every multi-step transition `M^s → M^t` (`s ≤ t`) of the adaptive master-mesh sequence is
expansive. -/
theorem adaptiveMeshSeq_isExpansive_of_le (M₀ : Σ N : ℕ, Mesh X N)
    (train : ℕ → Σ N : ℕ, Mesh X N) {s t : ℕ} (hst : s ≤ t) :
    IsExpansive (adaptiveMeshSeq M₀ train s).2 (adaptiveMeshSeq M₀ train t).2 :=
  isExpansive_of_nodes_subset (adaptiveMeshSeq_nodes_mono M₀ train hst)

/-- The node count of the adaptive master-mesh sequence is nondecreasing. -/
theorem adaptiveMeshSeq_card_mono (M₀ : Σ N : ℕ, Mesh X N) (train : ℕ → Σ N : ℕ, Mesh X N)
    {s t : ℕ} (hst : s ≤ t) :
    (adaptiveMeshSeq M₀ train s).1 ≤ (adaptiveMeshSeq M₀ train t).1 := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (le_auxMeshCard (adaptiveMeshSeq M₀ train k).2 (train k).2)

/-- Nonemptiness of the initial master mesh is preserved along the entire adaptive sequence. -/
theorem adaptiveMeshSeq_neZero (M₀ : Σ N : ℕ, Mesh X N) (train : ℕ → Σ N : ℕ, Mesh X N)
    [NeZero M₀.1] (t : ℕ) :
    NeZero (adaptiveMeshSeq M₀ train t).1 := by
  induction t with
  | zero => assumption
  | succ k ih => exact neZero_auxMeshCard (adaptiveMeshSeq M₀ train k).2 (train k).2

/-- Every node in the adaptive master mesh at step `t` belongs either to the initial mesh `M₀` or
to one of the training meshes `train k` for `k < t`. -/
theorem adaptiveMeshSeq_nodes_subset_union (M₀ : Σ N : ℕ, Mesh X N)
    (train : ℕ → Σ N : ℕ, Mesh X N) (t : ℕ) :
    (adaptiveMeshSeq M₀ train t).2.nodes ⊆ M₀.2.nodes ∪ ⋃ k < t, (train k).2.nodes := by
  induction t with
  | zero =>
    rw [adaptiveMeshSeq_zero]
    exact Set.subset_union_left
  | succ k ih =>
    intro x hx
    rw [adaptiveMeshSeq_succ, adaptiveMeshStep_nodes_eq] at hx
    rcases hx with hx_prev | ⟨i, _, rfl⟩
    · rcases ih hx_prev with hx0 | hxU
      · exact Or.inl hx0
      · refine Or.inr ?_
        obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hxU
        exact Set.mem_iUnion₂.mpr ⟨m, Nat.lt_succ_of_lt hm, hxm⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, Mesh.pos_mem_nodes (train k).2 i⟩)

end AdaptiveTraining

end Papers.arxiv_2406_03569
