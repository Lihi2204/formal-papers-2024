module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Hypercubes,
   $n$-groupoids, and mixtures", arXiv:2409.10730, https://arxiv.org/abs/2409.10730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10730.HypercubeSkeleton

/-!
# Oriented Hypercube Skeletons, Generation Independence, and Binary Ordering

This module formalizes the oriented skeleton $S_n$ of $Q_n$, directed adjacency, non-constancy
of vertex degrees, inductive generation of $S_{n + 1}$ from opposite $X_I$-facets and
facet-class independence (with the $Q_4$ tesseract witness), and big-endian binary vertex ordering
from Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures* (`arXiv:2409.10730`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_10730.AdjFromAt`, `Papers.arxiv_2409_10730.AdjFrom`,
  `Papers.arxiv_2409_10730.AdjTo`, `Papers.arxiv_2409_10730.originVertex`,
  `Papers.arxiv_2409_10730.onesVertex`, `Papers.arxiv_2409_10730.outDegree`,
  `Papers.arxiv_2409_10730.inDegree`: directed adjacency, unit-vector realization, asymmetry,
  source/sink corners, and degree non-constancy.
- `Papers.arxiv_2409_10730.insertCoord`, `Papers.arxiv_2409_10730.orientedSkeletonEdges`,
  `Papers.arxiv_2409_10730.generatedSkeletonEdges`,
  `Papers.arxiv_2409_10730.generatedSkeletonEdges_eq_orientedSkeletonEdges`,
  `Papers.arxiv_2409_10730.generatedSkeletonEdges_indep`,
  `Papers.arxiv_2409_10730.tesseract_generatedSkeletonEdges_eq`,
  `Papers.arxiv_2409_10730.ncard_connectingSkeletonEdges_tesseract`: inductive generation of
  $S_{n + 1}$, facet-class independence, and the $Q_4$ tesseract example.
- `Papers.arxiv_2409_10730.binaryOrderEquiv`,
  `Papers.arxiv_2409_10730.binaryOrderEquiv_zero`,
  `Papers.arxiv_2409_10730.lt_of_adjFrom_binaryOrderEquiv`,
  `Papers.arxiv_2409_10730.exists_lt_and_adjFrom_binaryOrderEquiv_of_ne_zero`: big-endian
  binary ordering `Fin (2 ^ n) ≃ (Fin n → Bool)`, $S_3$ values, and predecessor existence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2409.10730`):
`\label{sec:hypercubes}`, `\label{fig:binary}`. Errata: none.
-/

public section

open Function

namespace Papers.arxiv_2409_10730

section OrientedSkeleton

/-- Directed adjacency along coordinate `I : Fin n`: `v` is adjacent from `u` in coordinate class
`I` when `u I = false`, `v I = true`, and `u` and `v` agree at all `J ≠ I`. -/
def AdjFromAt {n : ℕ} (I : Fin n) (u v : Fin n → Bool) : Prop :=
  u I = false ∧ v I = true ∧ ∀ J ≠ I, u J = v J

/-- Definitional expansion of `AdjFromAt`. -/
theorem adjFromAt_def {n : ℕ} (I : Fin n) (u v : Fin n → Bool) :
    AdjFromAt I u v = (u I = false ∧ v I = true ∧ ∀ J ≠ I, u J = v J) := by rfl

@[simp, grind =]
theorem adjFromAt_iff {n : ℕ} {I : Fin n} {u v : Fin n → Bool} :
    AdjFromAt I u v ↔ u I = false ∧ v I = true ∧ ∀ J ≠ I, u J = v J := Iff.rfl

/-- `AdjFromAt I` is decidable. -/
instance instDecidableRelAdjFromAt {n : ℕ} (I : Fin n) : DecidableRel (@AdjFromAt n I) :=
  fun u v ↦ inferInstanceAs (Decidable (u I = false ∧ v I = true ∧ ∀ J ≠ I, u J = v J))

/-- Update characterization of `AdjFromAt`: `AdjFromAt I u v` holds iff `u I = false` and `v` is
obtained from `u` by updating coordinate `I` to `true`. -/
theorem adjFromAt_iff_eq_update {n : ℕ} {I : Fin n} {u v : Fin n → Bool} :
    AdjFromAt I u v ↔ u I = false ∧ v = Function.update u I true := by
  rw [adjFromAt_iff]
  refine ⟨fun ⟨huI, hvI, heq⟩ ↦ ⟨huI, funext fun J ↦ ?_⟩, fun ⟨huI, h⟩ ↦ ?_⟩
  · by_cases hJI : J = I
    · subst hJI; simp [hvI]
    · simp [Function.update_of_ne hJI, heq J hJI]
  · subst h
    exact ⟨huI, Function.update_self I true u, fun J hJ ↦ (Function.update_of_ne hJ true u).symm⟩

/-- Updating a `false` coordinate `I` of `u` to `true` yields an `AdjFromAt I` successor. -/
theorem adjFromAt_update {n : ℕ} {I : Fin n} {u : Fin n → Bool} (hu : u I = false) :
    AdjFromAt I u (Function.update u I true) :=
  adjFromAt_iff_eq_update.mpr ⟨hu, rfl⟩

/-- Directed adjacency in the oriented skeleton $S_n$: `v` is adjacent from `u` when `v` is
obtained from `u` by changing a single `false` coordinate to `true`. -/
def AdjFrom {n : ℕ} (u v : Fin n → Bool) : Prop := ∃ I : Fin n, AdjFromAt I u v

/-- Definitional expansion of `AdjFrom`. -/
theorem adjFrom_def {n : ℕ} (u v : Fin n → Bool) : AdjFrom u v = ∃ I, AdjFromAt I u v := by rfl

/-- Characterization of `AdjFrom` as existence of a coordinate `I` with `AdjFromAt I u v`. -/
theorem adjFrom_iff {n : ℕ} {u v : Fin n → Bool} : AdjFrom u v ↔ ∃ I, AdjFromAt I u v := Iff.rfl

/-- `AdjFrom` is decidable. -/
instance instDecidableRelAdjFrom {n : ℕ} : DecidableRel (@AdjFrom n) :=
  fun u v ↦ inferInstanceAs (Decidable (∃ I : Fin n, AdjFromAt I u v))

/-- Converse directed adjacency relation (`AdjTo u v := AdjFrom v u`), expressing that `v` is
adjacent to `u` when `u` is adjacent from `v`. -/
def AdjTo {n : ℕ} (u v : Fin n → Bool) : Prop := AdjFrom v u

/-- Definitional expansion of `AdjTo`. -/
theorem adjTo_def {n : ℕ} (u v : Fin n → Bool) : AdjTo u v = AdjFrom v u := by rfl

@[simp, grind =]
theorem adjTo_iff_adjFrom {n : ℕ} {u v : Fin n → Bool} : AdjTo u v ↔ AdjFrom v u := Iff.rfl

/-- Geometric unit-vector characterization of `AdjFromAt`: `AdjFromAt I u v` holds if and only if
`vertexPoint v` is displaced from `vertexPoint u` by `EuclideanSpace.single I (1 : ℝ)`. -/
theorem adjFromAt_iff_vertexPoint_eq_add_single {n : ℕ} {I : Fin n} {u v : Fin n → Bool} :
    AdjFromAt I u v ↔ vertexPoint v = vertexPoint u + EuclideanSpace.single I (1 : ℝ) := by
  rw [adjFromAt_iff]
  constructor
  · rintro ⟨huI, hvI, heq⟩; ext J; by_cases hJI : J = I
    · subst hJI; simp [huI, hvI]
    · simp [hJI, heq J hJI]
  · intro h
    have hI : vertexPoint v I = (vertexPoint u + EuclideanSpace.single I (1 : ℝ)) I :=
      congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x I) h
    simp only [vertexPoint_apply, PiLp.add_apply, PiLp.single_apply, ↓reduceIte] at hI
    refine ⟨?_, ?_, fun J hJI ↦ ?_⟩
    · cases huI : u I <;> cases hvI : v I <;> first | rfl | norm_num [huI, hvI] at hI
    · cases huI : u I <;> cases hvI : v I <;> first | rfl | norm_num [huI, hvI] at hI
    · have hJ : vertexPoint v J = (vertexPoint u + EuclideanSpace.single I (1 : ℝ)) J :=
        congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x J) h
      simp only [vertexPoint_apply, PiLp.add_apply, PiLp.single_apply, hJI, ↓reduceIte,
        add_zero, ite_bool_real_inj] at hJ
      exact hJ.symm

/-- `AdjFromAt I u v` uniquely determines the coordinate index `I`. -/
theorem adjFromAt_unique {n : ℕ} {I J : Fin n} {u v : Fin n → Bool}
    (hI : AdjFromAt I u v) (hJ : AdjFromAt J u v) : I = J := by
  by_contra hne
  have heq := (adjFromAt_iff.mp hI).2.2 J (Ne.symm hne)
  rw [(adjFromAt_iff.mp hJ).1, (adjFromAt_iff.mp hJ).2.1] at heq
  exact Bool.false_ne_true heq

/-- Undirected vertex adjacency splits into the two opposite orientations of `AdjFrom`. -/
theorem vertexAdj_iff_adjFrom_or_symm {n : ℕ} {u v : Fin n → Bool} :
    VertexAdj u v ↔ AdjFrom u v ∨ AdjFrom v u := by
  rw [vertexAdj_def, SimpleGraph.hypercubeGraph_adj, adjFrom_iff, adjFrom_iff]
  constructor
  · rintro ⟨I, hne, heq⟩
    cases hu : u I <;> cases hv : v I
    · exact absurd (hu.trans hv.symm) hne
    · exact Or.inl ⟨I, adjFromAt_iff.mpr ⟨hu, hv, heq⟩⟩
    · exact Or.inr ⟨I, adjFromAt_iff.mpr ⟨hv, hu, fun J hJ ↦ (heq J hJ).symm⟩⟩
    · exact absurd (hu.trans hv.symm) hne
  · rintro (⟨I, hI⟩ | ⟨I, hI⟩)
    · obtain ⟨hu, hv, heq⟩ := adjFromAt_iff.mp hI
      exact ⟨I, by rw [hu, hv]; exact Bool.false_ne_true, heq⟩
    · obtain ⟨hv, hu, heq⟩ := adjFromAt_iff.mp hI
      exact ⟨I, by rw [hu, hv]; exact Bool.false_ne_true.symm, fun J hJ ↦ (heq J hJ).symm⟩

/-- `AdjFrom` is asymmetric: if `v` is adjacent from `u`, then `u` is not adjacent from `v`. -/
theorem adjFrom_asymm {n : ℕ} {u v : Fin n → Bool} (h : AdjFrom u v) : ¬ AdjFrom v u := by
  rintro ⟨J, hJ'⟩
  obtain ⟨hvJ, huJ, _⟩ := adjFromAt_iff.mp hJ'
  obtain ⟨I, hI'⟩ := adjFrom_iff.mp h
  obtain ⟨_, hvI, heq⟩ := adjFromAt_iff.mp hI'
  by_cases hJI : J = I
  · subst hJI; exact Bool.false_ne_true (hvJ.symm.trans hvI)
  · have hJ := heq J hJI; rw [huJ, hvJ] at hJ; exact Bool.false_ne_true hJ.symm

/-- `AdjFrom` is irreflexive. -/
theorem not_adjFrom_self {n : ℕ} (v : Fin n → Bool) : ¬ AdjFrom v v :=
  fun h ↦ adjFrom_asymm h h

/-- For `1 ≤ n`, `AdjFrom` is not a symmetric relation (`¬ Std.Symm`). -/
theorem not_symm_adjFrom {n : ℕ} (hn : 1 ≤ n) : ¬ Std.Symm (@AdjFrom n) := by
  intro hsym
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → Bool := fun _ ↦ false
  have hadj : AdjFrom u (Function.update u i₀ true) := ⟨i₀, adjFromAt_update rfl⟩
  exact adjFrom_asymm hadj (hsym.symm _ _ hadj)

/-- The origin vertex `(0, ..., 0)` of $S_n$. -/
def originVertex (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `originVertex`. -/
theorem originVertex_def (n : ℕ) : originVertex n = fun _ ↦ false := by rfl

@[simp, grind =]
theorem originVertex_apply (n : ℕ) (i : Fin n) : originVertex n i = false := by rfl

/-- The all-ones corner `(1, ..., 1)` of $S_n$. -/
def onesVertex (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- Definitional expansion of `onesVertex`. -/
theorem onesVertex_def (n : ℕ) : onesVertex n = fun _ ↦ true := by rfl

@[simp, grind =]
theorem onesVertex_apply (n : ℕ) (i : Fin n) : onesVertex n i = true := by rfl

/-- The origin vertex is not adjacent from any vertex of $S_n$. -/
theorem not_adjFrom_originVertex {n : ℕ} (u : Fin n → Bool) : ¬ AdjFrom u (originVertex n) := by
  rintro ⟨I, hI⟩
  exact Bool.false_ne_true ((originVertex_apply n I).symm.trans (adjFromAt_iff.mp hI).2.1)

/-- No vertex of $S_n$ is adjacent from `onesVertex n`. -/
theorem not_adjFrom_of_onesVertex {n : ℕ} (v : Fin n → Bool) : ¬ AdjFrom (onesVertex n) v := by
  rintro ⟨I, hI⟩
  exact Bool.false_ne_true ((adjFromAt_iff.mp hI).1.symm.trans (onesVertex_apply n I))

/-- Out-degree of `u` in the oriented skeleton $S_n$, counting vertices adjacent from `u`. -/
def outDegree {n : ℕ} (u : Fin n → Bool) : ℕ := (Finset.univ.filter (AdjFrom u)).card

/-- Definitional expansion of `outDegree`. -/
theorem outDegree_def {n : ℕ} (u : Fin n → Bool) :
    outDegree u = (Finset.univ.filter (AdjFrom u)).card := by rfl

/-- In-degree of `v` in $S_n$, counting vertices from which `v` is adjacent. -/
def inDegree {n : ℕ} (v : Fin n → Bool) : ℕ := (Finset.univ.filter fun u ↦ AdjFrom u v).card

/-- Definitional expansion of `inDegree`. -/
theorem inDegree_def {n : ℕ} (v : Fin n → Bool) :
    inDegree v = (Finset.univ.filter fun u ↦ AdjFrom u v).card := by rfl

/-- The out-degree of `u` in $S_n$ equals the number of `false` coordinates of `u`. -/
theorem outDegree_eq_card_false {n : ℕ} (u : Fin n → Bool) :
    outDegree u = (Finset.univ.filter fun I : Fin n ↦ u I = false).card := by
  rw [outDegree_def]; symm
  refine Finset.card_bij (fun I _ ↦ Function.update u I true) ?_ ?_ ?_
  · exact fun I hI ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨I, adjFromAt_update (Finset.mem_filter.mp hI).2⟩⟩
  · intro I₁ hI₁ I₂ _ heq; by_contra hne
    have hval := congrFun heq I₁
    rw [Function.update_self, Function.update_of_ne hne, (Finset.mem_filter.mp hI₁).2] at hval
    exact Bool.false_ne_true hval.symm
  · intro v hv
    obtain ⟨I, hI⟩ := adjFrom_iff.mp (Finset.mem_filter.mp hv).2
    obtain ⟨huI, rfl⟩ := adjFromAt_iff_eq_update.mp hI
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI⟩, rfl⟩

/-- The in-degree of `v` in $S_n$ equals the number of `true` coordinates of `v`. -/
theorem inDegree_eq_card_true {n : ℕ} (v : Fin n → Bool) :
    inDegree v = (Finset.univ.filter fun I : Fin n ↦ v I = true).card := by
  rw [inDegree_def]; symm
  refine Finset.card_bij (fun I _ ↦ Function.update v I false) ?_ ?_ ?_
  · exact fun I hI ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨I, adjFromAt_iff.mpr ⟨Function.update_self I false v, (Finset.mem_filter.mp hI).2,
        fun J hJ ↦ Function.update_of_ne hJ false v⟩⟩⟩
  · intro I₁ hI₁ I₂ _ heq; by_contra hne
    have hval := congrFun heq I₁
    rw [Function.update_self, Function.update_of_ne hne, (Finset.mem_filter.mp hI₁).2] at hval
    exact Bool.false_ne_true hval
  · intro u hu
    obtain ⟨I, hI⟩ := adjFrom_iff.mp (Finset.mem_filter.mp hu).2
    obtain ⟨huI, hvI, heq⟩ := adjFromAt_iff.mp hI
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩, funext fun J ↦ ?_⟩
    by_cases hJI : J = I
    · subst hJI; simp [huI]
    · simp [Function.update_of_ne hJI, (heq J hJI).symm]

/-- At every vertex `u` of $S_n$, `outDegree u + inDegree u = n`. -/
theorem outDegree_add_inDegree {n : ℕ} (u : Fin n → Bool) : outDegree u + inDegree u = n := by
  rw [outDegree_eq_card_false, inDegree_eq_card_true]
  have hdisj : Disjoint (Finset.univ.filter fun I : Fin n ↦ u I = false)
      (Finset.univ.filter fun I : Fin n ↦ u I = true) :=
    Finset.disjoint_left.mpr fun I h₁ h₂ ↦
      Bool.false_ne_true ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hunion : (Finset.univ.filter fun I : Fin n ↦ u I = false) ∪
      (Finset.univ.filter fun I : Fin n ↦ u I = true) = Finset.univ := by
    ext I; cases u I <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- The origin vertex has in-degree `0`. -/
@[simp] theorem inDegree_originVertex (n : ℕ) : inDegree (originVertex n) = 0 := by
  simp [inDegree_eq_card_true]

/-- The origin vertex has out-degree `n`. -/
@[simp] theorem outDegree_originVertex (n : ℕ) : outDegree (originVertex n) = n := by
  simp [outDegree_eq_card_false]

/-- The all-ones vertex `onesVertex n` has in-degree `n`. -/
@[simp] theorem inDegree_onesVertex (n : ℕ) : inDegree (onesVertex n) = n := by
  simp [inDegree_eq_card_true]

/-- The all-ones vertex `onesVertex n` has out-degree `0`. -/
@[simp] theorem outDegree_onesVertex (n : ℕ) : outDegree (onesVertex n) = 0 := by
  simp [outDegree_eq_card_false]

/-- For `1 ≤ n`, neither out-degree nor in-degree is constant across the vertices of $S_n$. -/
theorem exists_outDegree_ne_and_inDegree_ne {n : ℕ} (hn : 1 ≤ n) :
    (∃ u v : Fin n → Bool, outDegree u ≠ outDegree v) ∧
      (∃ u v : Fin n → Bool, inDegree u ≠ inDegree v) :=
  ⟨⟨originVertex n, onesVertex n, by simp; omega⟩,
    ⟨originVertex n, onesVertex n, by simp; omega⟩⟩

/-- Embedding of an $n$-cube vertex `u : Fin n → Bool` into the `(I, b)`-facet of the
$(n + 1)$-cube via `Fin.insertNth I b u`. -/
def insertCoord {n : ℕ} (I : Fin (n + 1)) (b : Bool) (u : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth I b u

/-- Definitional expansion of `insertCoord`. -/
theorem insertCoord_def {n : ℕ} (I : Fin (n + 1)) (b : Bool) (u : Fin n → Bool) :
    insertCoord I b u = Fin.insertNth I b u := by rfl

@[simp, grind =]
theorem insertCoord_apply_self {n : ℕ} (I : Fin (n + 1)) (b : Bool) (u : Fin n → Bool) :
    insertCoord I b u I = b := by
  rw [insertCoord_def]; exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) I b u

@[simp, grind =]
theorem insertCoord_apply_succAbove {n : ℕ} (I : Fin (n + 1)) (b : Bool) (u : Fin n → Bool)
    (j : Fin n) :
    insertCoord I b u (I.succAbove j) = u j := by
  rw [insertCoord_def]; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) I b u j

/-- `insertCoord I b` is injective on `Fin n → Bool`. -/
theorem insertCoord_injective {n : ℕ} (I : Fin (n + 1)) (b : Bool) :
    Function.Injective (insertCoord I b) := fun _ _ h ↦
  funext fun j ↦ by simpa using congrFun h (I.succAbove j)

/-- Every vertex `x : Fin (n + 1) → Bool` equals `insertCoord I (x I)` applied to its remaining
coordinates `fun j ↦ x (I.succAbove j)`. -/
theorem eq_insertCoord_self {n : ℕ} (I : Fin (n + 1)) (x : Fin (n + 1) → Bool) :
    insertCoord I (x I) (fun j ↦ x (I.succAbove j)) = x := by
  ext K
  rcases Fin.eq_self_or_eq_succAbove I K with hIK | ⟨j, rfl⟩
  · subst K; simp
  · simp

/-- Inserting `false` at coordinate `I` never equals inserting `true` at coordinate `I`. -/
theorem insertCoord_false_ne_true {n : ℕ} (I : Fin (n + 1)) (u v : Fin n → Bool) :
    insertCoord I false u ≠ insertCoord I true v := by
  intro h
  have hI := congrFun h I
  simp only [insertCoord_apply_self] at hI
  exact Bool.false_ne_true hI

/-- Connecting `insertCoord I false u` to `insertCoord I true u` gives an `AdjFromAt I` edge. -/
theorem adjFromAt_insertCoord_self {n : ℕ} (I : Fin (n + 1)) (u : Fin n → Bool) :
    AdjFromAt I (insertCoord I false u) (insertCoord I true u) := by
  refine adjFromAt_iff.mpr
    ⟨insertCoord_apply_self I false u, insertCoord_apply_self I true u, fun K hK ↦ ?_⟩
  rcases Fin.eq_self_or_eq_succAbove I K with hIK | ⟨j, rfl⟩
  · exact absurd hIK hK
  · simp only [insertCoord_apply_succAbove]

/-- Directed adjacency along `I.succAbove j` in the `(I, b)`-facet coincides with directed
adjacency along `j` in $S_n$. -/
theorem adjFromAt_insertCoord_succAbove {n : ℕ} {I : Fin (n + 1)} {b : Bool}
    {j : Fin n} {u v : Fin n → Bool} :
    AdjFromAt (I.succAbove j) (insertCoord I b u) (insertCoord I b v) ↔ AdjFromAt j u v := by
  rw [adjFromAt_iff, adjFromAt_iff, insertCoord_apply_succAbove, insertCoord_apply_succAbove]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k hkj ↦ ?_, fun h K hK ↦ ?_⟩
  · simpa only [insertCoord_apply_succAbove] using
      h (I.succAbove k) (Fin.succAbove_right_injective.ne hkj)
  · rcases Fin.eq_self_or_eq_succAbove I K with rfl | ⟨k, rfl⟩
    · simp only [insertCoord_apply_self]
    · simpa only [insertCoord_apply_succAbove] using h k fun hkj ↦ hK (congrArg I.succAbove hkj)

/-- Inserting `u` and `v` into the same `(I, b)`-facet preserves `AdjFrom`. -/
theorem adjFrom_insertCoord_of_adjFrom {n : ℕ} (I : Fin (n + 1)) (b : Bool)
    {u v : Fin n → Bool} (h : AdjFrom u v) :
    AdjFrom (insertCoord I b u) (insertCoord I b v) := by
  obtain ⟨j, hj⟩ := adjFrom_iff.mp h
  exact adjFrom_iff.mpr ⟨I.succAbove j, adjFromAt_insertCoord_succAbove.mpr hj⟩

/-- The set of oriented edges `(u, v)` of the $n$-skeleton $S_n$. -/
def orientedSkeletonEdges (n : ℕ) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {p | AdjFrom p.1 p.2}

/-- Definitional expansion of `orientedSkeletonEdges`. -/
theorem orientedSkeletonEdges_def (n : ℕ) :
    orientedSkeletonEdges n = {p | AdjFrom p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_orientedSkeletonEdges_iff {n : ℕ} {p : (Fin n → Bool) × (Fin n → Bool)} :
    p ∈ orientedSkeletonEdges n ↔ AdjFrom p.1 p.2 := Iff.rfl

/-- Inductive generation of the $(n + 1)$-skeleton along coordinate class `I : Fin (n + 1)` from
the lower and upper $X_I$-facet $n$-skeletons and the `2 ^ n` connecting $X_I$-edges. -/
def generatedSkeletonEdges (n : ℕ) (I : Fin (n + 1)) :
    Set ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
  ((fun p ↦ (insertCoord I false p.1, insertCoord I false p.2)) '' orientedSkeletonEdges n) ∪
    ((fun p ↦ (insertCoord I true p.1, insertCoord I true p.2)) '' orientedSkeletonEdges n) ∪
    Set.range (fun u : Fin n → Bool ↦ (insertCoord I false u, insertCoord I true u))

/-- Definitional expansion of `generatedSkeletonEdges`. -/
theorem generatedSkeletonEdges_def (n : ℕ) (I : Fin (n + 1)) :
    generatedSkeletonEdges n I =
      ((fun p ↦ (insertCoord I false p.1, insertCoord I false p.2)) '' orientedSkeletonEdges n) ∪
        ((fun p ↦ (insertCoord I true p.1, insertCoord I true p.2)) '' orientedSkeletonEdges n) ∪
        Set.range (fun u : Fin n → Bool ↦ (insertCoord I false u, insertCoord I true u)) := by rfl

/-- Membership characterization of `generatedSkeletonEdges`. -/
theorem mem_generatedSkeletonEdges_iff {n : ℕ} {I : Fin (n + 1)}
    {p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)} :
    p ∈ generatedSkeletonEdges n I ↔
      (∃ u v : Fin n → Bool, AdjFrom u v ∧
        p = (insertCoord I false u, insertCoord I false v)) ∨
      (∃ u v : Fin n → Bool, AdjFrom u v ∧
        p = (insertCoord I true u, insertCoord I true v)) ∨
      (∃ u : Fin n → Bool, p = (insertCoord I false u, insertCoord I true u)) := by
  rw [generatedSkeletonEdges_def]
  simp only [Set.mem_union, Set.mem_image, mem_orientedSkeletonEdges_iff, Prod.exists,
    Set.mem_range, eq_comm, or_assoc]

/-- There are `2 ^ n` oriented connecting $X_I$-edges joining corresponding vertices of the lower
and upper $X_I$-facets of $Q_{n + 1}$. -/
theorem ncard_connectingSkeletonEdges (n : ℕ) (I : Fin (n + 1)) :
    (Set.range (fun u : Fin n → Bool ↦ (insertCoord I false u, insertCoord I true u))).ncard =
      2 ^ n := by
  have hinj : Function.Injective
      (fun u : Fin n → Bool ↦ (insertCoord I false u, insertCoord I true u)) :=
    fun _ _ h ↦ insertCoord_injective I false (Prod.mk.inj h).1
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Generating the $(n + 1)$-skeleton from the two parallel $X_I$-facets and their connecting
$X_I$-edges recovers `orientedSkeletonEdges (n + 1)`. -/
theorem generatedSkeletonEdges_eq_orientedSkeletonEdges (n : ℕ) (I : Fin (n + 1)) :
    generatedSkeletonEdges n I = orientedSkeletonEdges (n + 1) := by
  ext ⟨x, y⟩
  simp only [generatedSkeletonEdges_def, Set.mem_union, Set.mem_image,
    mem_orientedSkeletonEdges_iff, Prod.exists, Prod.mk.injEq, Set.mem_range]
  constructor
  · rintro ((⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩) | ⟨u, rfl, rfl⟩)
    · exact adjFrom_insertCoord_of_adjFrom I false huv
    · exact adjFrom_insertCoord_of_adjFrom I true huv
    · exact adjFrom_iff.mpr ⟨I, adjFromAt_insertCoord_self I u⟩
  · intro hxy
    obtain ⟨K, hK⟩ := adjFrom_iff.mp hxy
    obtain ⟨hxK, hyK, heq⟩ := adjFromAt_iff.mp hK
    rcases Fin.eq_self_or_eq_succAbove I K with hIK | ⟨j, rfl⟩
    · subst K; right
      refine ⟨fun j ↦ x (I.succAbove j), ?_, ?_⟩
      · conv_rhs => rw [← eq_insertCoord_self I x, hxK]
      · have hslice : (fun j ↦ x (I.succAbove j)) = (fun j ↦ y (I.succAbove j)) :=
          funext fun j ↦ heq (I.succAbove j) (Fin.succAbove_ne I j)
        rw [hslice]; conv_rhs => rw [← eq_insertCoord_self I y, hyK]
    · left
      have hxIyI : x I = y I := heq I (Fin.succAbove_ne I j).symm
      have hadj : AdjFrom (fun k ↦ x (I.succAbove k)) (fun k ↦ y (I.succAbove k)) :=
        adjFrom_iff.mpr ⟨j, adjFromAt_iff.mpr
          ⟨hxK, hyK, fun k hkj ↦ heq (I.succAbove k) (Fin.succAbove_right_injective.ne hkj)⟩⟩
      have hx : insertCoord I (x I) (fun k ↦ x (I.succAbove k)) = x := eq_insertCoord_self I x
      have hy : insertCoord I (x I) (fun k ↦ y (I.succAbove k)) = y := by
        rw [hxIyI, eq_insertCoord_self]
      cases hxI : x I
      · exact Or.inl ⟨_, _, hadj, hxI ▸ hx, hxI ▸ hy⟩
      · exact Or.inr ⟨_, _, hadj, hxI ▸ hx, hxI ▸ hy⟩

/-- The $(n + 1)$-skeleton generated from a pair of parallel $n$-skeletons is independent of the
coordinate class `I` of the facets of departure. -/
theorem generatedSkeletonEdges_indep (n : ℕ) (I J : Fin (n + 1)) :
    generatedSkeletonEdges n I = generatedSkeletonEdges n J := by
  rw [generatedSkeletonEdges_eq_orientedSkeletonEdges,
    generatedSkeletonEdges_eq_orientedSkeletonEdges]

/-- Generation of the tesseract skeleton $S_4$ along the fourth coordinate axis $X^4$ (`I = 3`)
and along the second coordinate axis $X^2$ (`I = 1`) both yield `orientedSkeletonEdges 4`. -/
theorem tesseract_generatedSkeletonEdges_eq :
    generatedSkeletonEdges 3 3 = orientedSkeletonEdges 4 ∧
      generatedSkeletonEdges 3 1 = orientedSkeletonEdges 4 ∧
      generatedSkeletonEdges 3 3 = generatedSkeletonEdges 3 1 :=
  ⟨generatedSkeletonEdges_eq_orientedSkeletonEdges 3 3,
    generatedSkeletonEdges_eq_orientedSkeletonEdges 3 1,
    generatedSkeletonEdges_indep 3 3 1⟩

/-- Generating the tesseract skeleton $S_4$ along the fourth coordinate axis adds `8` connecting
$X^4$-edges between the two opposite $3$-cubes. -/
theorem ncard_connectingSkeletonEdges_tesseract :
    (Set.range (fun u : Fin 3 → Bool ↦
      (insertCoord (3 : Fin 4) false u, insertCoord (3 : Fin 4) true u))).ncard = 8 :=
  (ncard_connectingSkeletonEdges 3 3).trans (by norm_num)

end OrientedSkeleton

section BinaryOrdering

open PaperLib

/-- Big-endian binary bijection `Fin (2 ^ n) ≃ (Fin n → Bool)` ordering the `2 ^ n` vertices of
$S_n$ by interpreting `(v 0, ..., v (n - 1))` as the binary expansion of `0, ..., 2 ^ n - 1`. -/
def binaryOrderEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Nat.finTwoPowEquivBoolVec n).trans (Equiv.piCongrLeft' (fun _ : Fin n ↦ Bool) Fin.revPerm)

/-- Definitional expansion of `binaryOrderEquiv`. -/
theorem binaryOrderEquiv_def (n : ℕ) :
    binaryOrderEquiv n =
      (Nat.finTwoPowEquivBoolVec n).trans
        (Equiv.piCongrLeft' (fun _ : Fin n ↦ Bool) Fin.revPerm) := by rfl

@[simp, grind =]
theorem binaryOrderEquiv_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    binaryOrderEquiv n k i = k.1.testBit (n - 1 - i.1) := by
  change Nat.finTwoPowEquivBoolVec n k (Fin.revPerm.symm i) = k.1.testBit (n - 1 - i.1)
  rw [Fin.revPerm_symm, Fin.revPerm_apply, Nat.finTwoPowEquivBoolVec_apply, Nat.binVec_apply,
    Fin.val_rev]
  congr 1; omega

/-- Evaluating `(binaryOrderEquiv n).symm` recovers `Nat.ofBoolVec (v ∘ Fin.rev)`. -/
@[simp, grind =]
theorem coe_binaryOrderEquiv_symm_apply {n : ℕ} (v : Fin n → Bool) :
    (((binaryOrderEquiv n).symm v : Fin (2 ^ n)) : ℕ) = Nat.ofBoolVec (v ∘ Fin.rev) := by
  simp only [binaryOrderEquiv_def, Equiv.symm_trans_apply,
    Nat.coe_finTwoPowEquivBoolVec_symm_apply]
  congr 1; ext r; simp

/-- Vertex `0` in the binary ordering of $S_n$ is `originVertex n`. -/
@[simp]
theorem binaryOrderEquiv_zero (n : ℕ) : binaryOrderEquiv n 0 = originVertex n := by
  ext i; simp

/-- Vertex `2 ^ n - 1` in the binary ordering of $S_n$ is `onesVertex n`. -/
theorem binaryOrderEquiv_last (n : ℕ) :
    binaryOrderEquiv n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ =
      onesVertex n := by
  ext i
  rw [binaryOrderEquiv_apply, onesVertex_apply]
  have hlt : n - 1 - i.1 < n := by omega
  simpa using Nat.testBit_two_pow_sub_one (n := n) (i := n - 1 - i.1) |>.trans (decide_eq_true hlt)

/-- Binary ordering value `0 ↦ (0, 0, 0)` on $S_3$. -/
theorem binaryOrderEquiv_three_zero : binaryOrderEquiv 3 0 = ![false, false, false] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `1 ↦ (0, 0, 1)` on $S_3$. -/
theorem binaryOrderEquiv_three_one : binaryOrderEquiv 3 1 = ![false, false, true] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `2 ↦ (0, 1, 0)` on $S_3$. -/
theorem binaryOrderEquiv_three_two : binaryOrderEquiv 3 2 = ![false, true, false] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `3 ↦ (0, 1, 1)` on $S_3$. -/
theorem binaryOrderEquiv_three_three : binaryOrderEquiv 3 3 = ![false, true, true] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `4 ↦ (1, 0, 0)` on $S_3$. -/
theorem binaryOrderEquiv_three_four : binaryOrderEquiv 3 4 = ![true, false, false] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `5 ↦ (1, 0, 1)` on $S_3$. -/
theorem binaryOrderEquiv_three_five : binaryOrderEquiv 3 5 = ![true, false, true] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `6 ↦ (1, 1, 0)` on $S_3$. -/
theorem binaryOrderEquiv_three_six : binaryOrderEquiv 3 6 = ![true, true, false] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Binary ordering value `7 ↦ (1, 1, 1)` on $S_3$. -/
theorem binaryOrderEquiv_three_seven : binaryOrderEquiv 3 7 = ![true, true, true] := by
  ext i; rw [binaryOrderEquiv_apply]; fin_cases i <;> decide

/-- Directed edges in $S_n$ strictly increase the binary vertex index: if `binaryOrderEquiv n b`
is adjacent from `binaryOrderEquiv n a`, then `a < b`. -/
theorem lt_of_adjFrom_binaryOrderEquiv {n : ℕ} {a b : Fin (2 ^ n)}
    (h : AdjFrom (binaryOrderEquiv n a) (binaryOrderEquiv n b)) : a < b := by
  have hne : a ≠ b := fun hab ↦ not_adjFrom_self _ (hab ▸ h)
  obtain ⟨I, hI⟩ := adjFrom_iff.mp h; obtain ⟨_, hvI, heq⟩ := adjFromAt_iff.mp hI
  have hle : a.1 ≤ b.1 := by
    rw [← (binaryOrderEquiv n).symm_apply_apply a, ← (binaryOrderEquiv n).symm_apply_apply b,
      coe_binaryOrderEquiv_symm_apply, coe_binaryOrderEquiv_symm_apply]
    refine Nat.ofBoolVec_mono fun r hr ↦ ?_
    by_cases hrI : r.rev = I
    · simpa [Function.comp_apply, hrI] using hvI
    · simpa [Function.comp_apply, heq r.rev hrI] using hr
  exact Fin.lt_def.mpr (lt_of_le_of_ne hle (Fin.val_ne_of_ne hne))

/-- Every nonzero entry `b : Fin (2 ^ n)` (`b.1 ≠ 0`) is adjacent from at least one strictly
smaller entry `a : Fin (2 ^ n)` (`a < b`) in the binary ordering of $S_n$. -/
theorem exists_lt_and_adjFrom_binaryOrderEquiv_of_ne_zero {n : ℕ} {b : Fin (2 ^ n)}
    (hb : b.1 ≠ 0) :
    ∃ a : Fin (2 ^ n), a < b ∧ AdjFrom (binaryOrderEquiv n a) (binaryOrderEquiv n b) := by
  let v := binaryOrderEquiv n b
  have hv_ne : v ≠ originVertex n := by
    rw [← binaryOrderEquiv_zero n]
    exact (binaryOrderEquiv n).injective.ne fun h ↦ hb ((congrArg Fin.val h).trans (Fin.val_zero _))
  have hex : ∃ I : Fin n, v I = true := by
    by_contra hall; push Not at hall; apply hv_ne; ext I
    cases hvI : v I
    · rw [originVertex_apply]
    · exact absurd hvI (hall I)
  obtain ⟨I, hvI⟩ := hex
  let u : Fin n → Bool := Function.update v I false
  have hadj : AdjFrom u v :=
    adjFrom_iff.mpr ⟨I, adjFromAt_iff.mpr ⟨Function.update_self I false v, hvI,
      fun J hJ ↦ Function.update_of_ne hJ false v⟩⟩
  let a : Fin (2 ^ n) := (binaryOrderEquiv n).symm u
  have hadj' : AdjFrom (binaryOrderEquiv n a) (binaryOrderEquiv n b) := by
    simpa only [a, v, Equiv.apply_symm_apply] using hadj
  exact ⟨a, lt_of_adjFrom_binaryOrderEquiv hadj', hadj'⟩

/-- Every nonzero entry `b : Fin (2 ^ n)` (`b.1 ≠ 0`) is adjacent from at least one entry
`a : Fin (2 ^ n)` in the binary ordering of $S_n$. -/
theorem exists_adjFrom_binaryOrderEquiv_of_ne_zero {n : ℕ} {b : Fin (2 ^ n)} (hb : b.1 ≠ 0) :
    ∃ a : Fin (2 ^ n), AdjFrom (binaryOrderEquiv n a) (binaryOrderEquiv n b) :=
  let ⟨a, _, hadj⟩ := exists_lt_and_adjFrom_binaryOrderEquiv_of_ne_zero hb
  ⟨a, hadj⟩

end BinaryOrdering

end Papers.arxiv_2409_10730
