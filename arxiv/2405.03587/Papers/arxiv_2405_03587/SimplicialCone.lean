module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, "Non-detectable Patterns
Hidden within Sequences of Bits", arXiv:2405.03587 (v1), https://arxiv.org/abs/2405.03587.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# Simplicial Complexes, Iterated Cones, and $f$-Vector Recurrences

Formalizes Section 3 (*Simplicial Complexes and Iterated Cones*), Section 4 Lemma 4.13
(`\label{f vector cone}`), and the cone $f$-vector algorithm of Section 6 of David Allen,
José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, *Non-detectable Patterns Hidden within
Sequences of Bits* (`arXiv:2405.03587v1`, `part_2_prng.tex`).

Building on `PreAbstractSimplicialComplex`, `PreAbstractSimplicialComplex.dimension`,
`PreAbstractSimplicialComplex.cone`, and `PreAbstractSimplicialComplex.faceCount`, this module
develops:
- finite-set simplex complexes `fullSimplexComplex` ($\widehat{\Delta}^m$),
- the graph-to-simplicial-complex embedding `SimpleGraph.toSimplicialComplex`,
- iterated coning `iterCone` ($C^j(\mathcal{K})$) on vertex type `IterConeVert α j`,
- exact dimension growth `dimension_iterCone` and
  `SimpleGraph.dimension_iterCone_toSimplicialComplex` ($\dim(C^j(G)) = j + 1$),
- the one-step $f$-vector cone recurrence (`faceCount_cone_zero`, `faceCount_cone_succ`, and the
  top-face invariance `faceCount_iterCone_top`),
- the iterated cone vertex, edge, and top-simplex formulas for graphs
  (`SimpleGraph.faceCount_iterCone_zero`, `SimpleGraph.faceCount_iterCone_one_succ`,
  `SimpleGraph.faceCount_iterCone_one_eq_sum`, and `SimpleGraph.faceCount_iterCone_top`),
- the concrete one-dimensional example $\mathcal{K} = \{\emptyset, \{1\}, \{2\}, \{3\}, \{1, 2\}\}$
  (`exampleOneComplex`, with $\vec{f}(\mathcal{K}) = (3, 1)$),
- the exact $f$-vector step algorithm on `List ℕ` (`coneFVectorStep`, `coneFVectorIter`) and its
  correctness theorem agreeing with `PreAbstractSimplicialComplex.faceCount`, together with a
  discrepancy witness for the Section 6 pseudocode (`not_printedConeStep_eq_faceCount`).

## Main declarations

- `PreAbstractSimplicialComplex.fullSimplexComplex`: full abstract simplicial complex
  $\widehat{\Delta}^m$ on `Fin m`.
- `SimpleGraph.toSimplicialComplex`: canonical 1-dimensional simplicial complex associated to a
  simple graph `G` on vertex type `V`.
- `PreAbstractSimplicialComplex.IterConeVert`, `PreAbstractSimplicialComplex.iterCone`:
  iterated cone $C^j(\mathcal{K})$ obtained by adjoining $j$ fresh cone apex vertices.
- `PreAbstractSimplicialComplex.dimension_cone`,
  `PreAbstractSimplicialComplex.dimension_iterCone`,
  `SimpleGraph.dimension_iterCone_toSimplicialComplex`: dimension of $C^j(\mathcal{K})$ and
  $C^j(G)$.
- `PreAbstractSimplicialComplex.faceCount_cone_zero`,
  `PreAbstractSimplicialComplex.faceCount_cone_succ`,
  `PreAbstractSimplicialComplex.faceCount_iterCone_zero`,
  `PreAbstractSimplicialComplex.faceCount_iterCone_top`: $f$-vector cone recurrences and
  preservation of top-dimensional simplex count.
- `SimpleGraph.faceCount_iterCone_zero`,
  `SimpleGraph.faceCount_iterCone_one_succ`,
  `SimpleGraph.faceCount_iterCone_one_eq_sum`,
  `SimpleGraph.faceCount_iterCone_top`: vertex, edge, and top-simplex formulas for $C^j(G)$.
- `PreAbstractSimplicialComplex.exampleOneComplex`: concrete example on `Fin 3` with
  $f$-vector $(3, 1)$.
- `PreAbstractSimplicialComplex.coneFVectorStep`,
  `PreAbstractSimplicialComplex.coneFVectorIter`,
  `PreAbstractSimplicialComplex.coneFVectorStep_getElem`,
  `PreAbstractSimplicialComplex.coneFVectorIter_eq_ofFn`,
  `PreAbstractSimplicialComplex.not_printedConeStep_eq_faceCount`: $f$-vector cone algorithm.

## Source correspondence

- `part_2_prng.tex` (`arXiv:2405.03587v1`):
  - Section 3, Definition 3.1 (lines 124–128): `PreAbstractSimplicialComplex`,
    `PreAbstractSimplicialComplex.dimension`.
  - Section 3, Example 3.3 (`\label{E1}`, lines 134–145) & Example 3.8 (lines 218–220):
    `PreAbstractSimplicialComplex.exampleOneComplex`,
    `PreAbstractSimplicialComplex.dimension_exampleOneComplex`,
    `PreAbstractSimplicialComplex.faceCount_exampleOneComplex_zero`,
    `PreAbstractSimplicialComplex.faceCount_exampleOneComplex_one`.
  - Section 3, Notation 3.4 (lines 147–149): `PreAbstractSimplicialComplex.fullSimplexComplex`.
  - Section 3, Definition 3.5 (`\label{Cone}`, lines 164–171): `PreAbstractSimplicialComplex.cone`,
    `PreAbstractSimplicialComplex.iterCone`.
  - Section 3, Lemma 3.6 (`\label{Dim of n cone}`, lines 205–207):
    `SimpleGraph.dimension_iterCone_toSimplicialComplex`.
  - Section 3, Definition 3.7 (`\label{fvector}`, lines 211–215):
    `PreAbstractSimplicialComplex.faceCount`, `PreAbstractSimplicialComplex.augFaceCount`.
  - Section 3, Lemma 3.9 (`\label{Count on Cone}`, lines 222–224):
    `SimpleGraph.faceCount_iterCone_zero`, `SimpleGraph.faceCount_iterCone_one_succ`.
  - Section 3, Corollary 3.10 (`\label{recursion}`, lines 228–230):
    `SimpleGraph.faceCount_iterCone_one_eq_sum`.
  - Section 3 (lines 262–268) & Section 6 (lines 757–792):
    `PreAbstractSimplicialComplex.coneFVectorStep`, `PreAbstractSimplicialComplex.coneFVectorIter`,
    `PreAbstractSimplicialComplex.coneFVectorStep_getElem`,
    `PreAbstractSimplicialComplex.coneFVectorIter_eq_ofFn`,
    `PreAbstractSimplicialComplex.not_printedConeStep_eq_faceCount`.
  - Section 4, Lemma 4.13 (`\label{f vector cone}`, lines 608–616) & Remark 4.14 (lines 618–620):
    `PreAbstractSimplicialComplex.faceCount_iterCone_top`,
    `SimpleGraph.faceCount_iterCone_top`.

-/

@[expose] public section

namespace Papers.arxiv_2405_03587

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-! ### 1. Full simplex complex $\widehat{\Delta}^m$ and a 1-dimensional example -/

section FullSimplexAndExample

/-- The full simplicial complex $\widehat{\Delta}^m = \mathcal{P}([m]) \setminus \{\emptyset\}$ on
`Fin m`, consisting of all nonempty subsets of `Fin m`. -/
def fullSimplexComplex (m : ℕ) : _root_.PreAbstractSimplicialComplex (Fin m) :=
  simplex (Finset.univ : Finset (Fin m))

/-- Definitional unfolding of `fullSimplexComplex`. -/
theorem fullSimplexComplex_def (m : ℕ) :
    fullSimplexComplex m = simplex (Finset.univ : Finset (Fin m)) := rfl

/-- Membership in `fullSimplexComplex m` holds iff a finite subset of `Fin m` is nonempty. -/
@[simp, grind =]
theorem mem_fullSimplexComplex_iff {m : ℕ} {σ : Finset (Fin m)} :
    σ ∈ fullSimplexComplex m ↔ σ.Nonempty := by
  rw [fullSimplexComplex_def, mem_simplex]
  simp

/-- For `1 ≤ m`, the dimension of `fullSimplexComplex m` is `m - 1`. -/
theorem dimension_fullSimplexComplex {m : ℕ} (hm : 1 ≤ m) :
    (fullSimplexComplex m).dimension = ((m - 1 : ℕ) : WithBot ℕ∞) := by
  have hpos : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  rw [fullSimplexComplex_def, dimension_simplex hpos]
  simp

/-- The `k`-dimensional face count of `fullSimplexComplex m` is `m.choose (k + 1)`. -/
theorem faceCount_fullSimplexComplex (m k : ℕ) :
    (fullSimplexComplex m).faceCount k = m.choose (k + 1) := by
  rw [fullSimplexComplex_def, faceCount_simplex, Finset.card_univ, Fintype.card_fin]

/-- The 1-dimensional simplicial complex $\{\emptyset, \{0\}, \{1\}, \{2\}, \{0, 1\}\}$ on `Fin 3`
consisting of one edge and one isolated vertex. -/
def exampleOneComplex : _root_.PreAbstractSimplicialComplex (Fin 3) :=
  simplex ({0, 1} : Finset (Fin 3)) ⊔ point (2 : Fin 3)

/-- Definitional unfolding of `exampleOneComplex`. -/
theorem exampleOneComplex_def :
    exampleOneComplex = simplex ({0, 1} : Finset (Fin 3)) ⊔ point (2 : Fin 3) := rfl

/-- Membership in `exampleOneComplex`: nonempty subsets of `{0, 1}` together with `{2}`. -/
@[simp, grind =]
theorem mem_exampleOneComplex_iff {σ : Finset (Fin 3)} :
    σ ∈ exampleOneComplex ↔ (σ.Nonempty ∧ σ ⊆ {0, 1}) ∨ σ = {2} := by
  rw [exampleOneComplex_def, mem_sup, mem_simplex, mem_point]

/-- `exampleOneComplex` has dimension `1`. -/
theorem dimension_exampleOneComplex :
    exampleOneComplex.dimension = ((1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [dimension_le_iff]
    intro σ hσ
    rcases mem_exampleOneComplex_iff.mp hσ with ⟨_, hsub⟩ | rfl
    · have hc : σ.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
      exact_mod_cast (by omega : σ.card - 1 ≤ 1)
    · simp
  · have hmem : ({0, 1} : Finset (Fin 3)) ∈ exampleOneComplex :=
      mem_exampleOneComplex_iff.mpr (Or.inl ⟨by simp, Finset.Subset.rfl⟩)
    simpa using le_dimension hmem

private theorem faceCount_exampleOneComplex_eq (k : ℕ) :
    exampleOneComplex.faceCount k =
      ((Finset.univ : Finset (Finset (Fin 3))).filter fun σ ↦
        ((σ.Nonempty ∧ σ ⊆ {0, 1}) ∨ σ = {2}) ∧ σ.card = k + 1).card := by
  have heq : {σ : Finset (Fin 3) | σ ∈ exampleOneComplex ∧ σ.card = k + 1} =
      (((Finset.univ : Finset (Finset (Fin 3))).filter fun σ ↦
        ((σ.Nonempty ∧ σ ⊆ {0, 1}) ∨ σ = {2}) ∧ σ.card = k + 1) : Set (Finset (Fin 3))) := by
    ext σ; simp
  rw [faceCount_def, heq, Set.ncard_coe_finset]

/-- `exampleOneComplex` has `3` vertices ($f_0(\mathcal{K}) = 3$). -/
theorem faceCount_exampleOneComplex_zero : exampleOneComplex.faceCount 0 = 3 := by
  rw [faceCount_exampleOneComplex_eq]; decide

/-- `exampleOneComplex` has `1` edge ($f_1(\mathcal{K}) = 1$). -/
theorem faceCount_exampleOneComplex_one : exampleOneComplex.faceCount 1 = 1 := by
  rw [faceCount_exampleOneComplex_eq]; decide

end FullSimplexAndExample

/-! ### 2. One-step cone dimension and $f$-vector recurrences -/

section ConeStep

variable {α : Type*}

/-- Every face of `cone K` has cardinality at most `d + 1` whenever every face of `K` has
cardinality at most `d`. -/
theorem card_le_succ_of_mem_cone {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) {τ : Finset (α ⊕ PUnit)} (hτ : τ ∈ cone K) :
    τ.card ≤ d + 1 := by
  obtain ⟨_, hleft⟩ := mem_cone_iff.mp hτ
  have hcard : τ.card = τ.toLeft.card + τ.toRight.card := by
    conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := τ), Finset.card_disjSum]
  have hr : τ.toRight.card ≤ 1 := Finset.card_le_univ τ.toRight
  have hl : τ.toLeft.card ≤ d := hleft.elim (fun h ↦ by simp [h]) (hd _)
  omega

/-- Coning a finite-dimensional nonempty simplicial precomplex raises its dimension by `1`. -/
theorem dimension_cone {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hdim : K.dimension = (d : WithBot ℕ∞)) :
    (cone K).dimension = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [dimension_le_iff]
    intro τ hτ
    have hd : ∀ σ ∈ K, σ.card ≤ d + 1 := fun σ hσ ↦ by
      have hle := le_dimension hσ
      rw [hdim] at hle
      have hnat : σ.card - 1 ≤ d := by exact_mod_cast hle
      have hpos : 0 < σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
      omega
    have hτle := card_le_succ_of_mem_cone hd hτ
    exact_mod_cast (by omega : τ.card - 1 ≤ d + 1)
  · obtain ⟨σ, hσK, hσcard⟩ := exists_face_card_eq_of_dimension_eq hdim
    have hmem : σ.disjSum {PUnit.unit} ∈ cone K := disjSum_singleton_mem_cone hσK
    have hcard : (σ.disjSum ({PUnit.unit} : Finset PUnit)).card = d + 2 := by
      rw [Finset.card_disjSum, Finset.card_singleton, hσcard]
    have hle := le_dimension hmem
    rw [hcard, show d + 2 - 1 = d + 1 by omega] at hle
    exact hle

/-- The cone over the void complex `⊥` has dimension `0`. -/
theorem dimension_cone_bot :
    (cone (⊥ : _root_.PreAbstractSimplicialComplex α)).dimension = ((0 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [dimension_le_iff]
    intro τ hτ
    have hτle : τ.card ≤ 1 :=
      card_le_succ_of_mem_cone (d := 0) (fun _ h ↦ False.elim h) hτ
    exact_mod_cast (by omega : τ.card - 1 ≤ 0)
  · simpa using le_dimension (apex_mem_cone (K := (⊥ : _root_.PreAbstractSimplicialComplex α)))

/-- Coning a finite precomplex adds `1` vertex: `f_0(C(K)) = f_0(K) + 1`. -/
theorem faceCount_cone_zero {K : _root_.PreAbstractSimplicialComplex α} (hK : K.faces.Finite) :
    (cone K).faceCount 0 = K.faceCount 0 + 1 := by
  let S₁ : Set (Finset (α ⊕ PUnit)) :=
    (fun s : Finset α ↦ s.map Function.Embedding.inl) '' {s : Finset α | s ∈ K ∧ s.card = 1}
  have hfin1 : {s : Finset α | s ∈ K ∧ s.card = 1}.Finite := hK.subset fun _ h ↦ h.1
  have hnotMem : ({Sum.inr PUnit.unit} : Finset (α ⊕ PUnit)) ∉ S₁ := by
    rintro ⟨s, _, hs⟩
    dsimp only at hs
    have hmem : Sum.inr PUnit.unit ∈ s.map Function.Embedding.inl := by
      rw [hs]; exact Finset.mem_singleton_self _
    simp at hmem
  have hset : {τ : Finset (α ⊕ PUnit) | τ ∈ cone K ∧ τ.card = 1} =
      insert {Sum.inr PUnit.unit} S₁ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, S₁]
    constructor
    · rintro ⟨hτ, hcard⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      cases x with
      | inr u =>
        exact Or.inl (congrArg (fun z : α ⊕ PUnit ↦ ({z} : Finset (α ⊕ PUnit)))
          (congrArg Sum.inr (Subsingleton.elim u PUnit.unit)))
      | inl a =>
        refine Or.inr ⟨{a}, ⟨?_, Finset.card_singleton a⟩, by simp⟩
        exact map_inl_mem_cone_iff.mp (by simpa using hτ)
    · rintro (rfl | ⟨s, ⟨hsK, hscard⟩, rfl⟩)
      · exact ⟨apex_mem_cone, Finset.card_singleton _⟩
      · exact ⟨map_inl_mem_cone hsK, by rw [Finset.card_map, hscard]⟩
  rw [faceCount_def, hset, Set.ncard_insert_of_notMem hnotMem (hfin1.image _),
    Set.ncard_image_of_injective _ (Finset.map_injective _), faceCount_def]

/-- For every `k : ℕ`, the `(k + 1)`-simplices of `cone K` satisfy
`f_{k + 1}(C(K)) = f_k(K) + f_{k + 1}(K)`. -/
theorem faceCount_cone_succ {K : _root_.PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (k : ℕ) : (cone K).faceCount (k + 1) = K.faceCount k + K.faceCount (k + 1) := by
  let A₁ : Set (Finset α) := {s : Finset α | s ∈ K ∧ s.card = k + 1}
  let A₂ : Set (Finset α) := {s : Finset α | s ∈ K ∧ s.card = k + 2}
  let S₁ : Set (Finset (α ⊕ PUnit)) := (fun s : Finset α ↦ s.disjSum {PUnit.unit}) '' A₁
  let S₂ : Set (Finset (α ⊕ PUnit)) := (fun s : Finset α ↦ s.map Function.Embedding.inl) '' A₂
  have hfinA₁ : A₁.Finite := hK.subset fun _ h ↦ h.1
  have hfinA₂ : A₂.Finite := hK.subset fun _ h ↦ h.1
  have hfin1 : S₁.Finite := hfinA₁.image _
  have hfin2 : S₂.Finite := hfinA₂.image _
  have hdis : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun τ h₁ h₂ ↦ by
    obtain ⟨s₁, _, rfl⟩ := h₁
    obtain ⟨s₂, _, hs₂⟩ := h₂
    dsimp only at hs₂
    have hmem : Sum.inr PUnit.unit ∈ s₂.map Function.Embedding.inl := by
      rw [hs₂]; simp
    simp at hmem
  have hset : {τ : Finset (α ⊕ PUnit) | τ ∈ cone K ∧ τ.card = k + 2} = S₁ ∪ S₂ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, S₁, S₂, A₁, A₂]
    constructor
    · rintro ⟨hτ, hcard⟩
      obtain ⟨_, hleft⟩ := mem_cone_iff.mp hτ
      have hsplit : τ.card = τ.toLeft.card + τ.toRight.card := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := τ), Finset.card_disjSum]
      rcases Finset.eq_empty_or_nonempty τ.toRight with hr0 | hrne
      · have hlcard : τ.toLeft.card = k + 2 := by rw [hr0, Finset.card_empty] at hsplit; omega
        have hlK : τ.toLeft ∈ K := hleft.elim (fun h0 ↦ by simp [h0] at hlcard) id
        refine Or.inr ⟨τ.toLeft, ⟨hlK, hlcard⟩, ?_⟩
        conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := τ), hr0, Finset.disjSum_empty]
      · have hruniv : τ.toRight = {PUnit.unit} := by
          ext u
          refine ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim u PUnit.unit), fun hu ↦ ?_⟩
          obtain ⟨v, hv⟩ := hrne
          have hvu : u = v := Subsingleton.elim u v
          rwa [hvu]
        have hlcard : τ.toLeft.card = k + 1 := by
          rw [hruniv, Finset.card_singleton] at hsplit; omega
        have hlK : τ.toLeft ∈ K := hleft.elim (fun h0 ↦ by simp [h0] at hlcard) id
        refine Or.inl ⟨τ.toLeft, ⟨hlK, hlcard⟩, ?_⟩
        conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := τ), hruniv]
    · rintro (⟨s, ⟨hsK, hscard⟩, rfl⟩ | ⟨s, ⟨hsK, hscard⟩, rfl⟩)
      · exact ⟨disjSum_singleton_mem_cone hsK, by
          rw [Finset.card_disjSum, Finset.card_singleton, hscard]⟩
      · exact ⟨map_inl_mem_cone hsK, by rw [Finset.card_map, hscard]⟩
  have hinj1 : Function.Injective (fun s : Finset α ↦ s.disjSum ({PUnit.unit} : Finset PUnit)) :=
    fun s₁ s₂ h ↦ by
      have := congrArg Finset.toLeft h
      simpa using this
  rw [faceCount_def, hset, Set.ncard_union_eq hdis hfin1 hfin2,
    Set.ncard_image_of_injective _ hinj1,
    Set.ncard_image_of_injective _ (Finset.map_injective _), faceCount_def, faceCount_def]

/-- Augmented face-count recurrence for coning:
`\tilde{f}_{i + 1}(C(K)) = \tilde{f}_i(K) + \tilde{f}_{i + 1}(K)`. -/
theorem augFaceCount_cone_succ {K : _root_.PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (i : ℕ) : (cone K).augFaceCount (i + 1) = K.augFaceCount i + K.augFaceCount (i + 1) := by
  cases i with
  | zero => simpa [add_comm] using faceCount_cone_zero hK
  | succ k => simpa using faceCount_cone_succ hK k

/-- If every face of `K` has cardinality at most `d`, then `f_d(C(K)) = f_{d - 1}(K)` for `1 ≤ d`.
-/
theorem faceCount_cone_top {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (hdpos : 1 ≤ d) :
    (cone K).faceCount d = K.faceCount (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [faceCount_cone_succ hK m, faceCount_eq_zero_of_bound hd le_rfl, add_zero, Nat.succ_sub_one]

end ConeStep

/-! ### 3. Iterated cones $C^j(\mathcal{K})$ -/

section IterCone

/-- The vertex type of the `j`-th iterated cone $C^j(\mathcal{K})$ over a base vertex type `α`. -/
abbrev IterConeVert (α : Type*) : ℕ → Type _
  | 0 => α
  | j + 1 => IterConeVert α j ⊕ PUnit

/-- The `j`-th iterated cone $C^j(\mathcal{K})$ on a simplicial precomplex `K`. -/
def iterCone {α : Type*} (K : _root_.PreAbstractSimplicialComplex α) :
    (j : ℕ) → _root_.PreAbstractSimplicialComplex (IterConeVert α j)
  | 0 => K
  | j + 1 => cone (iterCone K j)

/-- Definitional base case `iterCone K 0 = K`. -/
@[simp, grind =]
theorem iterCone_zero {α : Type*} (K : _root_.PreAbstractSimplicialComplex α) :
    iterCone K 0 = K := rfl

/-- Definitional successor step `iterCone K (j + 1) = cone (iterCone K j)`. -/
@[simp, grind =]
theorem iterCone_succ {α : Type*} (K : _root_.PreAbstractSimplicialComplex α) (j : ℕ) :
    iterCone K (j + 1) = cone (iterCone K j) := rfl

/-- Iterated coning preserves finiteness of the face set. -/
theorem finite_faces_iterCone {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) : (iterCone K j).faces.Finite := by
  induction j with
  | zero => exact hK
  | succ j ih => exact finite_faces_cone ih

/-- Every face of `iterCone K j` has cardinality at most `d + j` whenever every face of `K` has
cardinality at most `d`. -/
theorem card_le_of_mem_iterCone {α : Type*} {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (j : ℕ) :
    ∀ τ ∈ iterCone K j, τ.card ≤ d + j := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    intro τ hτ
    simpa [Nat.add_assoc] using card_le_succ_of_mem_cone ih hτ

/-- Iterating the cone `j` times raises the dimension of a `d`-dimensional complex to `d + j`. -/
theorem dimension_iterCone {α : Type*} {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hdim : K.dimension = (d : WithBot ℕ∞)) (j : ℕ) :
    (iterCone K j).dimension = ((d + j : ℕ) : WithBot ℕ∞) := by
  induction j with
  | zero => simpa using hdim
  | succ j ih =>
    rw [iterCone_succ, dimension_cone ih, Nat.add_assoc]

/-- Vertex count of an iterated cone: `f_0(C^j(K)) = f_0(K) + j`. -/
theorem faceCount_iterCone_zero {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) :
    (iterCone K j).faceCount 0 = K.faceCount 0 + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterCone_succ, faceCount_cone_zero (finite_faces_iterCone hK j), ih, Nat.add_assoc]

/-- One-step edge recurrence for an iterated cone:
`f_1(C^{j + 1}(K)) = f_0(C^j(K)) + f_1(C^j(K))`. -/
theorem faceCount_iterCone_one_succ {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) :
    (iterCone K (j + 1)).faceCount 1 =
      (iterCone K j).faceCount 0 + (iterCone K j).faceCount 1 := by
  rw [iterCone_succ, faceCount_cone_succ (finite_faces_iterCone hK j) 0]

/-- Unraveled edge sum for an iterated cone:
`f_1(C^j(K)) = f_1(K) + ∑ k ∈ Finset.range j, f_0(C^k(K))`. -/
theorem faceCount_iterCone_one_eq_sum {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) :
    (iterCone K j).faceCount 1 =
      K.faceCount 1 + ∑ k ∈ Finset.range j, (iterCone K k).faceCount 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [faceCount_iterCone_one_succ hK j, ih, Finset.sum_range_succ]
    omega

/-- Closed-form edge count of an iterated cone:
`f_1(C^j(K)) = f_1(K) + j * f_0(K) + j * (j - 1) / 2`. -/
theorem faceCount_iterCone_one_closed {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    (hK : K.faces.Finite) (j : ℕ) :
    (iterCone K j).faceCount 1 = K.faceCount 1 + j * K.faceCount 0 + j * (j - 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [faceCount_iterCone_one_succ hK j, ih, faceCount_iterCone_zero hK j]
    have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
      cases j with
      | zero => simp
      | succ m =>
        have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.succ_sub_one, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [Nat.succ_sub_one, htri]
    ring

/-- For a finite simplicial complex with `1 ≤ n` and every face of cardinality at most `n`, the
top-dimensional simplex count is invariant under iterated coning:
`f_{n + j - 1}(C^j(K)) = f_{n - 1}(K)`. -/
theorem faceCount_iterCone_top {α : Type*} {K : _root_.PreAbstractSimplicialComplex α} {n : ℕ}
    (hK : K.faces.Finite) (hn : 1 ≤ n) (hd : ∀ σ ∈ K, σ.card ≤ n) (j : ℕ) :
    (iterCone K j).faceCount (n + j - 1) = K.faceCount (n - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcard := card_le_of_mem_iterCone hd j
    have hfin := finite_faces_iterCone hK j
    have htop := faceCount_cone_top hfin hcard (by omega : 1 ≤ n + j)
    rw [show n + (j + 1) - 1 = n + j by omega, iterCone_succ, htop, ih]

/-- Iterated coning preserves the `h`-polynomial when raising the rank by `j`. -/
theorem hPolynomial_iterCone {α : Type*} {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (j : ℕ) :
    (iterCone K j).hPolynomial (d + j) = K.hPolynomial d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show d + (j + 1) = (d + j) + 1 by omega, iterCone_succ,
      hPolynomial_cone (finite_faces_iterCone hK j) (card_le_of_mem_iterCone hd j), ih]

end IterCone

/-! ### 4. $f$-vector cone recurrence algorithm on `List ℕ` -/

section ConeAlgorithm

/-- Single-step $f$-vector cone map `(x_0, ..., x_{n-1}) ↦ (y_0, ..., y_n)` where
`y_0 = x_0 + 1`, `y_i = x_{i-1} + x_i` for `1 ≤ i < n`, and `y_n = x_{n-1}` (with `[] ↦ [1]`). -/
def coneFVectorStep (xs : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin (xs.length + 1) ↦
    if h0 : i.val = 0 then
      match xs with
      | [] => 1
      | x :: _ => x + 1
    else if hlast : i.val = xs.length then
      xs[xs.length - 1]'(by omega)
    else
      xs[i.val - 1]'(by omega) + xs[i.val]'(by omega)

/-- Definitional unfolding of `coneFVectorStep`. -/
theorem coneFVectorStep_def (xs : List ℕ) :
    coneFVectorStep xs =
      List.ofFn fun i : Fin (xs.length + 1) ↦
        if h0 : i.val = 0 then
          match xs with
          | [] => 1
          | x :: _ => x + 1
        else if hlast : i.val = xs.length then
          xs[xs.length - 1]'(by omega)
        else
          xs[i.val - 1]'(by omega) + xs[i.val]'(by omega) := rfl

/-- Length of `coneFVectorStep xs` is `xs.length + 1`. -/
@[simp, grind =]
theorem length_coneFVectorStep (xs : List ℕ) : (coneFVectorStep xs).length = xs.length + 1 := by
  simp [coneFVectorStep]

/-- Elementwise formula for `coneFVectorStep`: at `i = 0` it adds `1` to `xs[0]`, at interior
indices `0 < i < xs.length` it gives `xs[i - 1] + xs[i]`, and at `i = xs.length` it gives
`xs[xs.length - 1]`. -/
theorem coneFVectorStep_getElem (xs : List ℕ) (hxs : 0 < xs.length) (i : ℕ)
    (hi : i < xs.length + 1) :
    (coneFVectorStep xs)[i]'(by rw [length_coneFVectorStep]; exact hi) =
      if h0 : i = 0 then xs[0]'hxs + 1
      else if hlast : i = xs.length then xs[xs.length - 1]'(by omega)
      else xs[i - 1]'(by omega) + xs[i]'(by omega) := by
  cases xs with
  | nil => simp at hxs
  | cons x tl =>
    simp only [coneFVectorStep, List.getElem_ofFn]
    split_ifs <;> rfl

/-- `j`-fold iteration of the $f$-vector cone step `coneFVectorStep`. -/
def coneFVectorIter : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | j + 1, xs => coneFVectorStep (coneFVectorIter j xs)

/-- Base case `coneFVectorIter 0 xs = xs`. -/
@[simp, grind =]
theorem coneFVectorIter_zero (xs : List ℕ) : coneFVectorIter 0 xs = xs := rfl

/-- Successor step `coneFVectorIter (j + 1) xs = coneFVectorStep (coneFVectorIter j xs)`. -/
@[simp, grind =]
theorem coneFVectorIter_succ (j : ℕ) (xs : List ℕ) :
    coneFVectorIter (j + 1) xs = coneFVectorStep (coneFVectorIter j xs) := rfl

/-- Length of `coneFVectorIter j xs` is `xs.length + j`. -/
@[simp, grind =]
theorem length_coneFVectorIter (j : ℕ) (xs : List ℕ) :
    (coneFVectorIter j xs).length = xs.length + j := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih, Nat.add_assoc]

/-- Correctness of one cone step: applying `coneFVectorStep` to `(f_0(K), ..., f_{d-1}(K))`
produces `(f_0(C(K)), ..., f_d(C(K)))` whenever every face of `K` has cardinality at most `d`. -/
theorem coneFVectorStep_ofFn_faceCount {α : Type*} {K : _root_.PreAbstractSimplicialComplex α}
    {d : ℕ} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (hdpos : 1 ≤ d) :
    coneFVectorStep (List.ofFn fun i : Fin d ↦ K.faceCount i.val) =
      List.ofFn fun i : Fin (d + 1) ↦ (cone K).faceCount i.val := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hid : i < d + 1 := by simpa using hi₂
  have hlen : (List.ofFn fun i : Fin d ↦ K.faceCount i.val).length = d := List.length_ofFn
  have hlen_pos : 0 < (List.ofFn fun i : Fin d ↦ K.faceCount i.val).length := by omega
  rw [coneFVectorStep_getElem _ hlen_pos i (by omega)]
  have hrhs : (List.ofFn fun i : Fin (d + 1) ↦ (cone K).faceCount i.val)[i]'hi₂ =
      (cone K).faceCount i := List.getElem_ofFn hi₂
  rw [hrhs]
  split_ifs with h0 hlast
  · subst h0
    simp only [List.getElem_ofFn]
    exact (faceCount_cone_zero hK).symm
  · have hid_eq : i = d := by omega
    simp only [List.getElem_ofFn, hlen]
    rw [hid_eq, faceCount_cone_top hK hd hdpos]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp only [List.getElem_ofFn, Nat.succ_sub_one]
    exact (faceCount_cone_succ hK k).symm

/-- Correctness of `coneFVectorIter`: iterating `coneFVectorStep` `j` times on the $f$-vector of
a finite complex `K` of max face cardinality `≤ d` (`1 ≤ d`) computes the $f$-vector of
`iterCone K j`. -/
theorem coneFVectorIter_eq_ofFn {α : Type*} {K : _root_.PreAbstractSimplicialComplex α} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (hdpos : 1 ≤ d) (j : ℕ) :
    coneFVectorIter j (List.ofFn fun i : Fin d ↦ K.faceCount i.val) =
      List.ofFn fun i : Fin (d + j) ↦ (iterCone K j).faceCount i.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [coneFVectorIter_succ, ih, coneFVectorStep_ofFn_faceCount (finite_faces_iterCone hK j)
      (card_le_of_mem_iterCone hd j) (by omega)]
    rfl

/-- Concrete discrepancy witness for the shifted-index recurrence $y_i = x_i + x_{i + 1}$:
on the 2-dimensional complex `iterCone exampleOneComplex 1` (which has $f$-vector $(4, 4, 1)$),
computing $f_1(C^2(\mathcal{K}))$ via `f_1 + f_2 = 5` disagrees with the true edge count
`f_0 + f_1 = 8`. -/
theorem not_printedConeStep_eq_faceCount :
    (iterCone exampleOneComplex 1).faceCount 1 + (iterCone exampleOneComplex 1).faceCount 2 ≠
      (iterCone exampleOneComplex 2).faceCount 1 := by
  have hfin0 : exampleOneComplex.faces.Finite := Set.toFinite _
  have hd0 : ∀ σ ∈ exampleOneComplex, σ.card ≤ 2 := fun σ hσ ↦ by
    rcases mem_exampleOneComplex_iff.mp hσ with ⟨_, hsub⟩ | rfl
    · exact (Finset.card_le_card hsub).trans (by decide)
    · simp
  have h0 : (iterCone exampleOneComplex 1).faceCount 0 = 4 := by
    rw [faceCount_iterCone_zero hfin0 1, faceCount_exampleOneComplex_zero]
  have h1 : (iterCone exampleOneComplex 1).faceCount 1 = 4 := by
    rw [faceCount_iterCone_one_succ hfin0 0, iterCone_zero,
      faceCount_exampleOneComplex_zero, faceCount_exampleOneComplex_one]
  have h2 : (iterCone exampleOneComplex 1).faceCount 2 = 1 := by
    simpa [faceCount_exampleOneComplex_one] using
      faceCount_iterCone_top hfin0 (by decide : 1 ≤ 2) hd0 1
  rw [faceCount_iterCone_one_succ hfin0 1, h0, h1, h2]
  decide

end ConeAlgorithm

end PreAbstractSimplicialComplex

/-! ### 5. Simple graphs as 1-dimensional simplicial complexes -/

namespace SimpleGraph

open _root_.SimpleGraph

section ToSimplicialComplex

variable {V : Type*}

/-- Canonical 1-dimensional simplicial precomplex associated to a simple graph `G`:
its simplices are all vertex singletons `{v}` and all edge pairs `{u, v}` with `G.Adj u v`. -/
def toSimplicialComplex (G : _root_.SimpleGraph V) : _root_.PreAbstractSimplicialComplex V where
  faces := {σ : Finset V |
    (∃ v : V, (σ : Set V) = {v}) ∨ (∃ u v : V, G.Adj u v ∧ (σ : Set V) = {u, v})}
  isRelLowerSet_faces := by
    classical
    rintro σ (⟨v, hv⟩ | ⟨u, v, huv, huvset⟩)
    · have hσ : σ = {v} := Finset.coe_inj.mp (by simpa using hv)
      subst hσ
      refine ⟨Finset.singleton_nonempty v, fun {τ} hτ hτne ↦ Or.inl ?_⟩
      obtain ⟨x, hx⟩ := hτne
      have hxv : x = v := Finset.mem_singleton.mp (hτ hx)
      have hτeq : τ = {v} :=
        Finset.Subset.antisymm hτ (Finset.singleton_subset_iff.mpr (hxv ▸ hx))
      exact ⟨v, by simp [hτeq]⟩
    · have hσ : σ = {u, v} := Finset.coe_inj.mp (by simpa using huvset)
      subst hσ
      refine ⟨Finset.insert_nonempty u {v}, fun {τ} hτ hτne ↦ ?_⟩
      by_cases hu : u ∈ τ <;> by_cases hv : v ∈ τ
      · have hτeq : τ = {u, v} :=
          Finset.Subset.antisymm hτ
            (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
        exact Or.inr ⟨u, v, huv, by simp [hτeq]⟩
      · have hτeq : τ = {u} := Finset.Subset.antisymm (fun x hx ↦ by
          rcases Finset.mem_insert.mp (hτ hx) with hxu | hx'
          · exact Finset.mem_singleton.mpr hxu
          · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hv) (Finset.singleton_subset_iff.mpr hu)
        exact Or.inl ⟨u, by simp [hτeq]⟩
      · have hτeq : τ = {v} := Finset.Subset.antisymm (fun x hx ↦ by
          rcases Finset.mem_insert.mp (hτ hx) with hxu | hx'
          · exact absurd (hxu ▸ hx) hu
          · exact hx') (Finset.singleton_subset_iff.mpr hv)
        exact Or.inl ⟨v, by simp [hτeq]⟩
      · obtain ⟨x, hx⟩ := hτne
        rcases Finset.mem_insert.mp (hτ hx) with hxu | hx'
        · exact absurd (hxu ▸ hx) hu
        · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hv

/-- Definitional unfolding of `SimpleGraph.toSimplicialComplex`. -/
theorem toSimplicialComplex_def (G : _root_.SimpleGraph V) :
    (toSimplicialComplex G).faces =
      {σ : Finset V |
        (∃ v : V, (σ : Set V) = {v}) ∨ (∃ u v : V, G.Adj u v ∧ (σ : Set V) = {u, v})} := rfl

/-- Membership characterization for `toSimplicialComplex G` over `[DecidableEq V]`. -/
@[simp, grind =]
theorem mem_toSimplicialComplex_iff [DecidableEq V] {G : _root_.SimpleGraph V} {σ : Finset V} :
    σ ∈ toSimplicialComplex G ↔
      (∃ v : V, σ = {v}) ∨ (∃ u v : V, G.Adj u v ∧ σ = {u, v}) := by
  change (∃ v : V, (σ : Set V) = {v}) ∨ (∃ u v : V, G.Adj u v ∧ (σ : Set V) = {u, v}) ↔ _
  constructor
  · rintro (⟨v, hv⟩ | ⟨u, v, huv, huvset⟩)
    · exact Or.inl ⟨v, Finset.coe_inj.mp (by simpa using hv)⟩
    · exact Or.inr ⟨u, v, huv, Finset.coe_inj.mp (by simpa using huvset)⟩
  · rintro (⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · exact Or.inl ⟨v, by simp⟩
    · exact Or.inr ⟨u, v, huv, by simp⟩

/-- Every face of `toSimplicialComplex G` has cardinality at most `2`. -/
theorem card_le_two_of_mem_toSimplicialComplex {G : _root_.SimpleGraph V} {σ : Finset V}
    (hσ : σ ∈ toSimplicialComplex G) : σ.card ≤ 2 := by
  classical
  rcases mem_toSimplicialComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩
  · simp
  · exact Finset.card_le_two

/-- Every vertex singleton belongs to `toSimplicialComplex G`. -/
theorem singleton_mem_toSimplicialComplex (G : _root_.SimpleGraph V) (v : V) :
    ({v} : Finset V) ∈ toSimplicialComplex G :=
  Or.inl ⟨v, by simp⟩

/-- Adjacent pairs `{u, v}` belong to `toSimplicialComplex G`. -/
theorem pair_mem_toSimplicialComplex [DecidableEq V] {G : _root_.SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : ({u, v} : Finset V) ∈ toSimplicialComplex G :=
  mem_toSimplicialComplex_iff.mpr (Or.inr ⟨u, v, huv, rfl⟩)

/-- On a finite vertex type, `toSimplicialComplex G` has finitely many faces. -/
theorem finite_faces_toSimplicialComplex [Finite V] (G : _root_.SimpleGraph V) :
    (toSimplicialComplex G).faces.Finite :=
  Set.toFinite _

/-- The vertex count `f_0` of `toSimplicialComplex G` equals `Fintype.card V`. -/
theorem faceCount_toSimplicialComplex_zero [Fintype V] (G : _root_.SimpleGraph V) :
    (toSimplicialComplex G).faceCount 0 = Fintype.card V := by
  have hset : {σ : Finset V | σ ∈ toSimplicialComplex G ∧ σ.card = 1} =
      Set.range (fun v : V ↦ ({v} : Finset V)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, hc⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨singleton_mem_toSimplicialComplex G v, Finset.card_singleton v⟩
  rw [_root_.PreAbstractSimplicialComplex.faceCount_def, hset,
    Set.ncard_range_of_injective Finset.singleton_injective, Nat.card_eq_fintype_card]

/-- The edge count `f_1` of `toSimplicialComplex G` equals `G.edgeSet.ncard`. -/
theorem faceCount_toSimplicialComplex_one (G : _root_.SimpleGraph V) :
    (toSimplicialComplex G).faceCount 1 = G.edgeSet.ncard := by
  classical
  let φ : Sym2 V → Finset V := Sym2.toFinset
  have hbij : {σ : Finset V | σ ∈ toSimplicialComplex G ∧ σ.card = 2} = φ '' G.edgeSet := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_image, φ]
    constructor
    · rintro ⟨hσ, hc⟩
      rcases mem_toSimplicialComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
      · simp at hc
      · refine ⟨s(u, v), huv, ?_⟩
        ext x; simp [Sym2.mem_toFinset]
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        have hne : u ≠ v := G.ne_of_adj huv
        have hpair : (s(u, v) : Sym2 V).toFinset = {u, v} := by
          ext x; simp [Sym2.mem_toFinset]
        rw [hpair]
        exact ⟨pair_mem_toSimplicialComplex huv, Finset.card_pair hne⟩
  have hinj : Set.InjOn φ G.edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : (s(u₁, v₁) : Sym2 V).toFinset = {u₁, v₁} := by
          ext x; simp [Sym2.mem_toFinset]
        have h2 : (s(u₂, v₂) : Sym2 V).toFinset = {u₂, v₂} := by
          ext x; simp [Sym2.mem_toFinset]
        dsimp only [φ] at heq
        rw [h1, h2] at heq
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
          simpa using this
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Finset V) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
          simpa using this
        have hne₁ : u₁ ≠ v₁ := G.ne_of_adj he₁
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact absurd rfl hne₁
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne₁
  rw [_root_.PreAbstractSimplicialComplex.faceCount_def, hbij, Set.InjOn.ncard_image hinj]

/-- Every simple graph has simplicial dimension at most `1`. -/
theorem dimension_toSimplicialComplex_le_one (G : _root_.SimpleGraph V) :
    (toSimplicialComplex G).dimension ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  rw [_root_.PreAbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  have hc := card_le_two_of_mem_toSimplicialComplex hσ
  exact_mod_cast (by omega : σ.card - 1 ≤ 1)

/-- A simple graph with at least one edge (`f_1(G) ≠ 0`) has simplicial dimension `1`. -/
theorem dimension_toSimplicialComplex_eq_one {G : _root_.SimpleGraph V}
    (hEdge : (toSimplicialComplex G).faceCount 1 ≠ 0) :
    (toSimplicialComplex G).dimension = ((1 : ℕ) : WithBot ℕ∞) := by
  classical
  apply le_antisymm (dimension_toSimplicialComplex_le_one G)
  have hne : {σ : Finset V | σ ∈ toSimplicialComplex G ∧ σ.card = 2}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hEdge
      (by rw [_root_.PreAbstractSimplicialComplex.faceCount_def, hemp, Set.ncard_empty])
  obtain ⟨σ, hσ, hc⟩ := hne
  simpa [hc] using _root_.PreAbstractSimplicialComplex.le_dimension hσ

/-- An edgeless graph on a nonempty vertex type has simplicial dimension `0`. -/
theorem dimension_toSimplicialComplex_bot [Nonempty V] :
    (toSimplicialComplex (⊥ : _root_.SimpleGraph V)).dimension = ((0 : ℕ) : WithBot ℕ∞) := by
  classical
  apply le_antisymm
  · rw [_root_.PreAbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    rcases mem_toSimplicialComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨_, _, hbot, _⟩
    · simp
    · exact False.elim hbot
  · obtain ⟨v⟩ := ‹Nonempty V›
    simpa using
      _root_.PreAbstractSimplicialComplex.le_dimension (singleton_mem_toSimplicialComplex ⊥ v)

/-- For a simple graph `G` with `f_1(G) ≠ 0`, the `j`-th iterated cone $C^j(G)$ has
dimension `j + 1`. -/
theorem dimension_iterCone_toSimplicialComplex {G : _root_.SimpleGraph V}
    (hEdge : (toSimplicialComplex G).faceCount 1 ≠ 0) (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).dimension =
      ((j + 1 : ℕ) : WithBot ℕ∞) := by
  rw [PreAbstractSimplicialComplex.dimension_iterCone
    (dimension_toSimplicialComplex_eq_one hEdge) j, Nat.add_comm]

/-- Hypothesis-sharpness witness: for an edgeless graph `⊥` on a nonempty vertex type,
`dim(C^j(⊥)) = j ≠ j + 1`. -/
theorem dimension_iterCone_bot_ne_succ [Nonempty V] (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone
      (toSimplicialComplex (⊥ : _root_.SimpleGraph V)) j).dimension ≠
      ((j + 1 : ℕ) : WithBot ℕ∞) := by
  rw [PreAbstractSimplicialComplex.dimension_iterCone dimension_toSimplicialComplex_bot j,
    Nat.zero_add]
  intro h
  have hnat : j = j + 1 := by exact_mod_cast h
  omega

/-- Vertex count of an iterated cone on a finite simple graph:
`f_0(C^j(G)) = f_0(G) + j`. -/
theorem faceCount_iterCone_zero [Finite V] (G : _root_.SimpleGraph V) (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).faceCount 0 =
      (toSimplicialComplex G).faceCount 0 + j :=
  PreAbstractSimplicialComplex.faceCount_iterCone_zero (finite_faces_toSimplicialComplex G) j

/-- One-step edge recurrence for an iterated cone on a finite simple graph:
`f_1(C^{j + 1}(G)) = f_1(C^j(G)) + f_0(C^j(G))`. -/
theorem faceCount_iterCone_one_succ [Finite V] (G : _root_.SimpleGraph V) (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) (j + 1)).faceCount 1 =
      (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).faceCount 1 +
        (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).faceCount 0 := by
  rw [PreAbstractSimplicialComplex.faceCount_iterCone_one_succ
    (finite_faces_toSimplicialComplex G) j, Nat.add_comm]

/-- Unraveled edge-count sum for an iterated cone on a finite simple graph:
`f_1(C^j(G)) = f_1(G) + ∑_{k = 0}^{j - 1} f_0(C^k(G))`. -/
theorem faceCount_iterCone_one_eq_sum [Finite V] (G : _root_.SimpleGraph V) (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).faceCount 1 =
      (toSimplicialComplex G).faceCount 1 +
        ∑ k ∈ Finset.range j,
          (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) k).faceCount 0 :=
  PreAbstractSimplicialComplex.faceCount_iterCone_one_eq_sum
    (finite_faces_toSimplicialComplex G) j

/-- Top-dimensional simplex count of an iterated cone on a finite simple graph:
`f_{j + 1}(C^j(G)) = f_1(G)`. -/
theorem faceCount_iterCone_top [Finite V] (G : _root_.SimpleGraph V) (j : ℕ) :
    (PreAbstractSimplicialComplex.iterCone (toSimplicialComplex G) j).faceCount (j + 1) =
      (toSimplicialComplex G).faceCount 1 := by
  have h := PreAbstractSimplicialComplex.faceCount_iterCone_top
    (finite_faces_toSimplicialComplex G) (by decide : 1 ≤ 2)
    (fun _ hσ ↦ card_le_two_of_mem_toSimplicialComplex hσ) j
  simpa [Nat.add_comm, show 2 + j - 1 = j + 1 by omega] using h

end ToSimplicialComplex

end SimpleGraph

end Papers.arxiv_2405_03587
