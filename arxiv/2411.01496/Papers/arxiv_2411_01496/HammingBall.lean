module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "The Width of Hamming
   Balls", arXiv:2411.01496, https://arxiv.org/abs/2411.01496. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2411_01496.BlockSubposet

import Mathlib.Tactic.FinCases

/-!
# Hamming Balls, Convex Subposets, and the LYM Property

Formalization of Section 3 of Kada Williams, "The Width of Hamming Balls" (`arXiv:2411.01496`):
the hypercube graph on `Finset α` bridged to `SimpleGraph.indexedHypercubeGraph` and
`SimpleGraph.hypercubeGraph`, Hamming ball subposets `HammingBallSubposet` and `HammingBallPoset`
($B_\rho[p, q]$), the LYM and Sperner properties for every Hamming ball $B_\rho[p, q]$, convex
subposets (`Set.OrdConnected`), the minimal convex hull $\bigcup_{i,j \le \rho} B_{i,j}$ and its
LYM/Sperner property, plus concrete non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2411_01496.finsetHypercubeGraph`,
  `Papers.arxiv_2411_01496.finsetHypercubeGraphIso`,
  `Papers.arxiv_2411_01496.finsetHypercubeGraphFinIso`,
  `Papers.arxiv_2411_01496.dist_finsetHypercubeGraph`: hypercube graph on finite subsets with
  graph distance equal to symmetric-difference cardinality.
- `Papers.arxiv_2411_01496.HammingBallSubposet`,
  `Papers.arxiv_2411_01496.HammingBallPoset`,
  `Papers.arxiv_2411_01496.hammingBallSubposetOrderIso`: Hamming ball posets $B_\rho[p, q]$ and
  order-isomorphism reduction from arbitrary finite ground types.
- `Papers.arxiv_2411_01496.hammingBallPoset_isLYMPoset`,
  `Papers.arxiv_2411_01496.hammingBallPoset_isSpernerPoset`,
  `Papers.arxiv_2411_01496.hammingBallSubposet_isLYMPoset`,
  `Papers.arxiv_2411_01496.hammingBallSubposet_isSpernerPoset`: Hamming balls are LYM and
  Sperner posets.
- `Papers.arxiv_2411_01496.IsConvexSubposet`,
  `Papers.arxiv_2411_01496.isConvexSubposet_iff_ordConnected`,
  `Papers.arxiv_2411_01496.mem_hammingBallSet`,
  `Papers.arxiv_2411_01496.mem_hammingBallSet_iff_dist`,
  `Papers.arxiv_2411_01496.mem_convexHullHammingBallSet`,
  `Papers.arxiv_2411_01496.ConvexHullHammingBallPoset`,
  `Papers.arxiv_2411_01496.isConvexSubposet_convexHullHammingBallSet`,
  `Papers.arxiv_2411_01496.convexHullHammingBallSet_subset_of_isConvexSubposet`,
  `Papers.arxiv_2411_01496.convexHullHammingBallPoset_isLYMPoset`: convex subposets, minimal
  convex hull of a Hamming ball, and its LYM/Sperner properties.
- `Papers.arxiv_2411_01496.exists_hammingBallPoset_witness`,
  `Papers.arxiv_2411_01496.not_isConvexSubposet_hammingBallSet_one_one_one`,
  `Papers.arxiv_2411_01496.exists_nonDownwardClosed_blockSubposet_not_lym`: positive benchmark,
  non-convexity witness, and downward-closure sharpness witness.

## Source correspondence

- `main.tex`, Section 3 (Hamming balls are LYM posets):
  - Hypercube graph and Hamming ball $B_\rho[p, n - p]$ (Definition 10):
    `finsetHypercubeGraph`, `dist_finsetHypercubeGraph`, `HammingBallSubposet`,
    `HammingBallPoset`, `hammingBallSubposetOrderIso`, `mem_hammingBallSet_iff_dist`.
  - Hamming balls are LYM posets (Theorem 11):
    `hammingBallPoset_isLYMPoset`, `hammingBallPoset_isSpernerPoset`,
    `hammingBallSubposet_isLYMPoset`, `hammingBallSubposet_isSpernerPoset`.
  - Convex subposet and minimal convex hull (Definition 12 and closing remark):
    `IsConvexSubposet`, `isConvexSubposet_iff_ordConnected`, `ConvexHullHammingBallPoset`,
    `isConvexSubposet_convexHullHammingBallSet`,
    `convexHullHammingBallSet_subset_of_isConvexSubposet`,
    `convexHullHammingBallPoset_isLYMPoset`, `convexHullHammingBallPoset_isSpernerPoset`.
-/

@[expose] public section

namespace Papers.arxiv_2411_01496

/-! ### Hypercube graph on `Finset` and Hamming ball posets -/

section HypercubeAndBalls

/-- The hypercube graph on `Finset α`: two subsets are adjacent if and only if their symmetric
difference has cardinality `1`. -/
def finsetHypercubeGraph (α : Type*) [DecidableEq α] : SimpleGraph (Finset α) where
  Adj S T := (symmDiff S T).card = 1
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Definitional expansion of `finsetHypercubeGraph`. -/
theorem finsetHypercubeGraph_def (α : Type*) [DecidableEq α] :
    finsetHypercubeGraph α =
      { Adj := fun S T ↦ (symmDiff S T).card = 1
        symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } :=
  rfl

/-- Adjacency characterization in `finsetHypercubeGraph`. -/
@[simp, grind =]
theorem finsetHypercubeGraph_adj {α : Type*} [DecidableEq α] (S T : Finset α) :
    (finsetHypercubeGraph α).Adj S T ↔ (symmDiff S T).card = 1 := Iff.rfl

/-- Graph isomorphism between `finsetHypercubeGraph α` and `SimpleGraph.indexedHypercubeGraph α`
sending each subset to its Boolean indicator function. -/
def finsetHypercubeGraphIso (α : Type*) [Fintype α] [DecidableEq α] :
    finsetHypercubeGraph α ≃g SimpleGraph.indexedHypercubeGraph α where
  toFun S a := decide (a ∈ S)
  invFun f := Finset.univ.filter fun a ↦ f a = true
  left_inv S := by ext a; simp
  right_inv f := by ext a; simp
  map_rel_iff' := by
    intro S T
    rw [finsetHypercubeGraph_adj, SimpleGraph.indexedHypercubeGraph_eq_hammingGraph,
      SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one, hammingDist]
    suffices h : (Finset.univ.filter fun a ↦ decide (a ∈ S) ≠ decide (a ∈ T)) = symmDiff S T by
      simp only [Equiv.coe_fn_mk, h]
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide,
      Finset.mem_symmDiff]; tauto

/-- Graph isomorphism between `finsetHypercubeGraph (Fin n)` and `SimpleGraph.hypercubeGraph n`. -/
def finsetHypercubeGraphFinIso (n : ℕ) :
    finsetHypercubeGraph (Fin n) ≃g SimpleGraph.hypercubeGraph n :=
  finsetHypercubeGraphIso (Fin n)

/-- Extended graph distance in `finsetHypercubeGraph α` equals `(symmDiff S T).card`. -/
theorem edist_finsetHypercubeGraph {α : Type*} [Finite α] [DecidableEq α] (S T : Finset α) :
    (finsetHypercubeGraph α).edist S T = (symmDiff S T).card := by
  let _ := Fintype.ofFinite α
  let fS : α → Bool := (finsetHypercubeGraphIso α) S
  let fT : α → Bool := (finsetHypercubeGraphIso α) T
  have hed : (SimpleGraph.indexedHypercubeGraph α).edist fS fT =
      (hammingDist fS fT : ℕ∞) := by
    rw [SimpleGraph.indexedHypercubeGraph_eq_hammingGraph, SimpleGraph.edist_hammingGraph]
  rw [← (finsetHypercubeGraphIso α).edist_eq S T]
  change (SimpleGraph.indexedHypercubeGraph α).edist fS fT = _
  rw [hed]
  congr 1; unfold hammingDist
  suffices h : (Finset.univ.filter fun a ↦ fS a ≠ fT a) = symmDiff S T by rw [h]
  ext a
  simp only [fS, fT, finsetHypercubeGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
    Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide, Finset.mem_symmDiff]
  tauto

/-- Graph distance in `finsetHypercubeGraph α` equals `(symmDiff S T).card`. -/
@[simp, grind =]
theorem dist_finsetHypercubeGraph {α : Type*} [Finite α] [DecidableEq α] (S T : Finset α) :
    (finsetHypercubeGraph α).dist S T = (symmDiff S T).card := by
  simp [SimpleGraph.dist, edist_finsetHypercubeGraph]

/-- The **Hamming ball poset** centered at `S₀ : Finset α` of radius `ρ` in the hypercube graph
`finsetHypercubeGraph α`, ordered by subset inclusion. -/
def HammingBallSubposet {α : Type*} [DecidableEq α] (S₀ : Finset α) (ρ : ℕ) :
    Type _ :=
  {S : Finset α // (finsetHypercubeGraph α).dist S S₀ ≤ ρ}

/-- Induced `PartialOrder` on `HammingBallSubposet S₀ ρ`. -/
instance {α : Type*} [DecidableEq α] (S₀ : Finset α) (ρ : ℕ) :
    PartialOrder (HammingBallSubposet S₀ ρ) :=
  inferInstanceAs (PartialOrder {S : Finset α // (finsetHypercubeGraph α).dist S S₀ ≤ ρ})

/-- Induced `Fintype` instance on `HammingBallSubposet S₀ ρ`. -/
noncomputable instance {α : Type*} [Fintype α] [DecidableEq α] (S₀ : Finset α) (ρ : ℕ) :
    Fintype (HammingBallSubposet S₀ ρ) := by
  classical
  exact inferInstanceAs (Fintype {S : Finset α // (finsetHypercubeGraph α).dist S S₀ ≤ ρ})

/-- Induced `DecidableEq` instance on `HammingBallSubposet S₀ ρ`. -/
noncomputable instance {α : Type*} [DecidableEq α] (S₀ : Finset α) (ρ : ℕ) :
    DecidableEq (HammingBallSubposet S₀ ρ) := by
  classical
  exact inferInstanceAs (DecidableEq {S : Finset α // (finsetHypercubeGraph α).dist S S₀ ≤ ρ})

/-- `HammingBallSubposet S₀ ρ` is inhabited by its center `S₀`. -/
instance {α : Type*} [DecidableEq α] (S₀ : Finset α) (ρ : ℕ) :
    Nonempty (HammingBallSubposet S₀ ρ) :=
  ⟨⟨S₀, by simp⟩⟩

/-- Standard Hamming ball poset `B_ρ[p, q]` inside `2^(Fin p ⊕ Fin q)`. -/
abbrev HammingBallPoset (p q ρ : ℕ) : Type := HammingBallSubposet (leftCenter p q) ρ

private lemma card_map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (S T : Finset α) :
    (symmDiff (S.map e.toEmbedding) (T.map e.toEmbedding)).card = (symmDiff S T).card := by
  have heq : symmDiff (S.map e.toEmbedding) (T.map e.toEmbedding) =
      (symmDiff S T).map e.toEmbedding := by
    ext b; obtain ⟨a, rfl⟩ := e.surjective b
    simp [Finset.mem_symmDiff]
  rw [heq, Finset.card_map]

/-- Any Hamming ball subposet around a `p`-element center `S₀` with `q`-element complement is
order-isomorphic to `HammingBallPoset p q ρ`. -/
noncomputable def hammingBallSubposetOrderIso {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ : Finset α) {p q : ℕ} (hp : S₀.card = p) (hq : (Finset.univ \ S₀).card = q) (ρ : ℕ) :
    HammingBallSubposet S₀ ρ ≃o HammingBallPoset p q ρ :=
  let eL : {a : α // a ∈ S₀} ≃ Fin p := Fintype.equivFinOfCardEq (by simpa using hp)
  let eR : {a : α // a ∉ S₀} ≃ Fin q := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ← Finset.card_univ,
      ← Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    exact hq)
  let e : α ≃ Fin p ⊕ Fin q := (Equiv.sumCompl (· ∈ S₀)).symm.trans (Equiv.sumCongr eL eR)
  have hS₀_img : S₀.map e.toEmbedding = leftCenter p q := by
    ext x; rcases x with i | j
    · obtain ⟨⟨a, ha⟩, rfl⟩ := eL.surjective i
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_leftCenter, Sum.inl.injEq]
      exact ⟨fun _ ↦ ⟨eL ⟨a, ha⟩, rfl⟩, fun _ ↦ ⟨a, ha, by simp [e, ha]⟩⟩
    · simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_leftCenter, reduceCtorEq,
        exists_false, iff_false, not_exists, not_and]
      intro a ha heq
      have hval : e a = Sum.inl (eL ⟨a, ha⟩) := by simp [e, ha]
      rw [hval] at heq; cases heq
  have hS₀_back : (leftCenter p q).map e.symm.toEmbedding = S₀ := by
    rw [← hS₀_img]; ext a; simp
  { toFun := fun S ↦ ⟨S.1.map e.toEmbedding, by
      have h := S.2
      rwa [dist_finsetHypercubeGraph, ← card_map_symmDiff e, hS₀_img,
        ← dist_finsetHypercubeGraph] at h⟩
    invFun := fun T ↦ ⟨T.1.map e.symm.toEmbedding, by
      have hT := T.2
      rw [dist_finsetHypercubeGraph] at hT ⊢
      rw [← hS₀_back, card_map_symmDiff e.symm]; exact hT⟩
    left_inv := fun S ↦ Subtype.ext (by ext a; simp)
    right_inv := fun T ↦ Subtype.ext (by ext b; simp)
    map_rel_iff' := @fun _ _ ↦ Finset.map_subset_map }

/-- Specialization of `hammingBallSubposetOrderIso` to `Finset (Fin (p + q))`. -/
noncomputable def hammingBallPosetFinIso (p q ρ : ℕ) (S₀ : Finset (Fin (p + q)))
    (hp : S₀.card = p) :
    HammingBallSubposet S₀ ρ ≃o HammingBallPoset p q ρ :=
  hammingBallSubposetOrderIso S₀ hp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hp]; omega) ρ

/-- Order isomorphism identifying `HammingBallPoset p q ρ` with `BlockSubposet p q` for the
predicate `i + j ≤ ρ`. -/
def hammingBallPosetOrderIsoBlock (p q ρ : ℕ) :
    HammingBallPoset p q ρ ≃o BlockSubposet p q (fun ij ↦ ij.1 + ij.2 ≤ ρ) where
  toFun S := ⟨S.1, by have h := S.2; rwa [dist_finsetHypercubeGraph, card_symmDiff_leftCenter] at h⟩
  invFun S := ⟨S.1, by have h := S.2; rwa [dist_finsetHypercubeGraph, card_symmDiff_leftCenter]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end HypercubeAndBalls

/-! ### LYM and Sperner theorems for Hamming balls -/

section HammingBallLYM

/-- **Williams's theorem**: the standard Hamming ball poset `HammingBallPoset p q ρ` is a LYM
poset. -/
theorem hammingBallPoset_isLYMPoset (p q ρ : ℕ) : IsLYMPoset (HammingBallPoset p q ρ) := by
  rw [OrderIso.isLYMPoset_iff (hammingBallPosetOrderIsoBlock p q ρ)]
  exact blockSubposet_isLYMPoset fun _ _ _ _ ha hb h ↦ by omega

/-- Corollary: `HammingBallPoset p q ρ` is a Sperner poset (`posetWidth = maxLayerSize`). -/
theorem hammingBallPoset_isSpernerPoset (p q ρ : ℕ) :
    IsSpernerPoset (HammingBallPoset p q ρ) :=
  (hammingBallPoset_isLYMPoset p q ρ).isSpernerPoset

/-- Width formula for `HammingBallPoset p q ρ`: `posetWidth = maxLayerSize`. -/
theorem posetWidth_hammingBallPoset (p q ρ : ℕ) :
    posetWidth (HammingBallPoset p q ρ) = maxLayerSize (HammingBallPoset p q ρ) :=
  hammingBallPoset_isSpernerPoset p q ρ

/-- **General Hamming ball LYM theorem**: for any finite type `α`, center `S₀ : Finset α`, and
radius `ρ`, the Hamming ball poset `HammingBallSubposet S₀ ρ` is a LYM poset. -/
theorem hammingBallSubposet_isLYMPoset {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ : Finset α) (ρ : ℕ) : IsLYMPoset (HammingBallSubposet S₀ ρ) := by
  rw [OrderIso.isLYMPoset_iff (hammingBallSubposetOrderIso S₀ rfl rfl ρ)]
  exact hammingBallPoset_isLYMPoset _ _ ρ

/-- General Hamming ball Sperner theorem: `HammingBallSubposet S₀ ρ` is a Sperner poset. -/
theorem hammingBallSubposet_isSpernerPoset {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ : Finset α) (ρ : ℕ) : IsSpernerPoset (HammingBallSubposet S₀ ρ) :=
  (hammingBallSubposet_isLYMPoset S₀ ρ).isSpernerPoset

/-- General Hamming ball width theorem: `posetWidth (HammingBallSubposet S₀ ρ) = maxLayerSize ...`.
-/
theorem posetWidth_hammingBallSubposet {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ : Finset α) (ρ : ℕ) :
    posetWidth (HammingBallSubposet S₀ ρ) = maxLayerSize (HammingBallSubposet S₀ ρ) :=
  hammingBallSubposet_isSpernerPoset S₀ ρ

end HammingBallLYM

/-! ### Convex subposets and minimal convex hull of a Hamming ball -/

section ConvexHull

/-- A subset `Q : Set P` of a partial order `P` is a **convex subposet** if whenever `x < z < y`
with `x, y ∈ Q`, also `z ∈ Q`. -/
def IsConvexSubposet {P : Type*} [PartialOrder P] (Q : Set P) : Prop :=
  ∀ ⦃x y z : P⦄, x ∈ Q → y ∈ Q → x < z → z < y → z ∈ Q

/-- Definitional expansion of `IsConvexSubposet`. -/
theorem isConvexSubposet_def {P : Type*} [PartialOrder P] (Q : Set P) :
    IsConvexSubposet Q ↔ ∀ ⦃x y z : P⦄, x ∈ Q → y ∈ Q → x < z → z < y → z ∈ Q :=
  Iff.rfl

/-- `IsConvexSubposet Q` is equivalent to Mathlib's `Q.OrdConnected`. -/
@[simp, grind =]
theorem isConvexSubposet_iff_ordConnected {P : Type*} [PartialOrder P] (Q : Set P) :
    IsConvexSubposet Q ↔ Q.OrdConnected := by
  constructor
  · intro h; refine ⟨fun x hx y hy z hz ↦ ?_⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hxz
    · exact hx
    · rcases eq_or_lt_of_le hz.2 with rfl | hzy
      · exact hy
      · exact h hx hy hxz hzy
  · intro h x y z hx hy hxz hzy
    exact h.out hx hy ⟨hxz.le, hzy.le⟩

/-- Underlying set of the Hamming ball `B_ρ[p, q]` inside `Finset (Fin p ⊕ Fin q)`. -/
def hammingBallSet (p q ρ : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  Finset.univ.filter fun S ↦ remCount p S + addCount S ≤ ρ

/-- Definitional characterization of `hammingBallSet`. -/
theorem hammingBallSet_def (p q ρ : ℕ) :
    hammingBallSet p q ρ = Finset.univ.filter fun S ↦ remCount p S + addCount S ≤ ρ :=
  rfl

/-- Underlying set of the minimal convex hull `⋃_{i, j ≤ ρ} B_{i, j}` inside
`Finset (Fin p ⊕ Fin q)`. -/
def convexHullHammingBallSet (p q ρ : ℕ) : Finset (Finset (Fin p ⊕ Fin q)) :=
  Finset.univ.filter fun S ↦ remCount p S ≤ ρ ∧ addCount S ≤ ρ

/-- Definitional characterization of `convexHullHammingBallSet`. -/
theorem convexHullHammingBallSet_def (p q ρ : ℕ) :
    convexHullHammingBallSet p q ρ =
      Finset.univ.filter fun S ↦ remCount p S ≤ ρ ∧ addCount S ≤ ρ :=
  rfl

/-- Membership characterization for `hammingBallSet`. -/
@[simp, grind =]
theorem mem_hammingBallSet {p q ρ : ℕ} {S : Finset (Fin p ⊕ Fin q)} :
    S ∈ hammingBallSet p q ρ ↔ remCount p S + addCount S ≤ ρ := by
  simp [hammingBallSet_def]

/-- Distance characterization of membership in `hammingBallSet`. -/
theorem mem_hammingBallSet_iff_dist {p q ρ : ℕ} {S : Finset (Fin p ⊕ Fin q)} :
    S ∈ hammingBallSet p q ρ ↔
      (finsetHypercubeGraph (Fin p ⊕ Fin q)).dist S (leftCenter p q) ≤ ρ := by
  rw [mem_hammingBallSet, dist_finsetHypercubeGraph, card_symmDiff_leftCenter]

/-- Membership characterization for `convexHullHammingBallSet`. -/
@[simp, grind =]
theorem mem_convexHullHammingBallSet {p q ρ : ℕ} {S : Finset (Fin p ⊕ Fin q)} :
    S ∈ convexHullHammingBallSet p q ρ ↔ remCount p S ≤ ρ ∧ addCount S ≤ ρ := by
  simp [convexHullHammingBallSet_def]

/-- The poset `⋃_{i, j ≤ ρ} B_{i, j}` ordered by subset inclusion. -/
abbrev ConvexHullHammingBallPoset (p q ρ : ℕ) : Type :=
  BlockSubposet p q (fun ij ↦ ij.1 ≤ ρ ∧ ij.2 ≤ ρ)

/-- The Hamming ball `hammingBallSet p q ρ` is a subset of its minimal convex hull
`convexHullHammingBallSet p q ρ`. -/
theorem hammingBallSet_subset_convexHull (p q ρ : ℕ) :
    hammingBallSet p q ρ ⊆ convexHullHammingBallSet p q ρ := by
  intro S hS
  rw [mem_hammingBallSet] at hS
  rw [mem_convexHullHammingBallSet]
  exact ⟨by omega, by omega⟩

/-- `convexHullHammingBallSet p q ρ` is a convex subposet of `Finset (Fin p ⊕ Fin q)`. -/
theorem isConvexSubposet_convexHullHammingBallSet (p q ρ : ℕ) :
    IsConvexSubposet (convexHullHammingBallSet p q ρ : Set (Finset (Fin p ⊕ Fin q))) := by
  intro X Y Z hX hY hXZ hZY
  simp only [Finset.mem_coe, mem_convexHullHammingBallSet] at hX hY ⊢
  have hL := (subset_iff_leftPart_rightPart.mp hXZ.le).1
  have hR := (subset_iff_leftPart_rightPart.mp hZY.le).2
  have hcL := Finset.card_le_card hL
  have hcR := Finset.card_le_card hR
  simp only [remCount_def, addCount_def] at *; omega

/-- `convexHullHammingBallSet p q ρ` is the **smallest** convex subposet of
`Finset (Fin p ⊕ Fin q)` containing `hammingBallSet p q ρ`. -/
theorem convexHullHammingBallSet_subset_of_isConvexSubposet {p q ρ : ℕ}
    {K : Set (Finset (Fin p ⊕ Fin q))} (hK : IsConvexSubposet K)
    (hsub : (hammingBallSet p q ρ : Set (Finset (Fin p ⊕ Fin q))) ⊆ K) :
    (convexHullHammingBallSet p q ρ : Set (Finset (Fin p ⊕ Fin q))) ⊆ K := by
  intro S hS
  simp only [Finset.mem_coe, mem_convexHullHammingBallSet] at hS
  let X : Finset (Fin p ⊕ Fin q) := (leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩
  let Y : Finset (Fin p ⊕ Fin q) := leftCenter p q ∪
    (rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩
  have hLX : leftPart X = leftPart S := by ext i; simp [X]
  have hRX : rightPart X = ∅ := by ext j; simp [X]
  have hX_mem : X ∈ (hammingBallSet p q ρ : Set (Finset (Fin p ⊕ Fin q))) := by
    rw [Finset.mem_coe, mem_hammingBallSet, remCount_def, addCount_def, hLX, hRX,
      Finset.card_empty, add_zero]
    exact hS.1
  have hLY : leftPart Y = Finset.univ := by ext i; simp [Y]
  have hRY : rightPart Y = rightPart S := by ext j; simp [Y]
  have hY_mem : Y ∈ (hammingBallSet p q ρ : Set (Finset (Fin p ⊕ Fin q))) := by
    rw [Finset.mem_coe, mem_hammingBallSet, remCount_def, addCount_def, hLY, hRY,
      Finset.card_univ, Fintype.card_fin, Nat.sub_self, zero_add]
    exact hS.2
  have hXS : X ≤ S := subset_iff_leftPart_rightPart.mpr ⟨hLX.subset, by rw [hRX]; simp⟩
  have hSY : S ≤ Y := subset_iff_leftPart_rightPart.mpr ⟨by rw [hLY]; simp, hRY.symm.subset⟩
  exact ((isConvexSubposet_iff_ordConnected K).mp hK).out (hsub hX_mem) (hsub hY_mem) ⟨hXS, hSY⟩

/-- The minimal convex hull `ConvexHullHammingBallPoset p q ρ` is a LYM poset. -/
theorem convexHullHammingBallPoset_isLYMPoset (p q ρ : ℕ) :
    IsLYMPoset (ConvexHullHammingBallPoset p q ρ) :=
  blockSubposet_isLYMPoset fun _ _ _ _ ha hb h ↦ ⟨ha.trans h.1, hb.trans h.2⟩

/-- The minimal convex hull `ConvexHullHammingBallPoset p q ρ` is a Sperner poset. -/
theorem convexHullHammingBallPoset_isSpernerPoset (p q ρ : ℕ) :
    IsSpernerPoset (ConvexHullHammingBallPoset p q ρ) :=
  (convexHullHammingBallPoset_isLYMPoset p q ρ).isSpernerPoset

end ConvexHull

/-! ### Non-vacuity, non-convexity, and sharpness witnesses -/

section Witnesses

/-- Positive benchmark: `HammingBallPoset 2 3 2` and `ConvexHullHammingBallPoset 2 3 2` are both
LYM and Sperner posets. -/
theorem exists_hammingBallPoset_witness :
    IsLYMPoset (HammingBallPoset 2 3 2) ∧ IsSpernerPoset (HammingBallPoset 2 3 2) ∧
      IsLYMPoset (ConvexHullHammingBallPoset 2 3 2) ∧
      IsSpernerPoset (ConvexHullHammingBallPoset 2 3 2) :=
  ⟨hammingBallPoset_isLYMPoset 2 3 2, hammingBallPoset_isSpernerPoset 2 3 2,
    convexHullHammingBallPoset_isLYMPoset 2 3 2, convexHullHammingBallPoset_isSpernerPoset 2 3 2⟩

/-- Positive benchmark on `Fin 5`: the Hamming ball around `{0, 1}` of radius `2` is LYM and
Sperner. -/
theorem exists_hammingBallSubposet_fin5_witness :
    let S₀ : Finset (Fin 5) := {0, 1}
    IsLYMPoset (HammingBallSubposet S₀ 2) ∧ IsSpernerPoset (HammingBallSubposet S₀ 2) :=
  ⟨hammingBallSubposet_isLYMPoset _ 2, hammingBallSubposet_isSpernerPoset _ 2⟩

/-- Non-convexity witness: `hammingBallSet 1 1 1` fails to be convex in `Finset (Fin 1 ⊕ Fin 1)`,
since `∅ < {Sum.inr 0} < {Sum.inl 0, Sum.inr 0}` with both endpoints in `hammingBallSet 1 1 1`
while `{Sum.inr 0}` lies outside it. -/
theorem not_isConvexSubposet_hammingBallSet_one_one_one :
    ¬ IsConvexSubposet (hammingBallSet 1 1 1 : Set (Finset (Fin 1 ⊕ Fin 1))) := by
  intro hconv
  let X : Finset (Fin 1 ⊕ Fin 1) := ∅
  let Z : Finset (Fin 1 ⊕ Fin 1) := {Sum.inr 0}
  let Y : Finset (Fin 1 ⊕ Fin 1) := {Sum.inl 0, Sum.inr 0}
  have hX : X ∈ (hammingBallSet 1 1 1 : Set (Finset (Fin 1 ⊕ Fin 1))) := by
    rw [Finset.mem_coe, mem_hammingBallSet]; decide
  have hY : Y ∈ (hammingBallSet 1 1 1 : Set (Finset (Fin 1 ⊕ Fin 1))) := by
    have hL : leftPart Y = {0} := by ext i; fin_cases i; simp [Y]
    have hR : rightPart Y = {0} := by ext j; fin_cases j; simp [Y]
    rw [Finset.mem_coe, mem_hammingBallSet, remCount_def, addCount_def, hL, hR]; decide
  have hXZ : X < Z := by decide
  have hZY : Z < Y := by decide
  have hZ := hconv hX hY hXZ hZY
  rw [Finset.mem_coe, mem_hammingBallSet] at hZ
  have hZL : leftPart Z = ∅ := by ext i; simp [Z]
  have hZR : rightPart Z = {0} := by ext j; fin_cases j; simp [Z]
  rw [remCount_def, addCount_def, hZL, hZR] at hZ
  norm_num at hZ

/-- Sharpness witness for `blockSubposet_isLYMPoset`: downward closure of the block predicate
`P` cannot be omitted, as `BlockSubposet 2 1 P` with `P (i, j) ↔ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1)
∨ (i = 0 ∧ j = 0)` fails to be a LYM poset. -/
theorem exists_nonDownwardClosed_blockSubposet_not_lym :
    ∃ P : ℕ × ℕ → Prop, ¬ IsDownwardClosedBlock P ∧ ¬ IsLYMPoset (BlockSubposet 2 1 P) := by
  let P : ℕ × ℕ → Prop := fun ij ↦ (ij.1 = 1 ∧ ij.2 = 0) ∨ (ij.1 = 2 ∧ ij.2 = 1) ∨
    (ij.1 = 0 ∧ ij.2 = 0)
  refine ⟨P, ?_, ?_⟩
  · intro hP; have h := hP (a := 2) (b := 1) (a' := 2) (b' := 0) le_rfl (by omega)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
    simp [P] at h
  · intro hLYM
    let u₁ : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 0}
    let u₂ : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 1}
    let w : Finset (Fin 2 ⊕ Fin 1) := {Sum.inr 0}
    let v : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 0, Sum.inl 1}
    have hu₁P : P (remCount 2 u₁, addCount u₁) := by
      have hL : leftPart u₁ = {0} := by ext i; fin_cases i <;> simp [u₁]
      have hR : rightPart u₁ = ∅ := by ext j; simp [u₁]
      simp [P, remCount_def, addCount_def, hL, hR]
    have hu₂P : P (remCount 2 u₂, addCount u₂) := by
      have hL : leftPart u₂ = {1} := by ext i; fin_cases i <;> simp [u₂]
      have hR : rightPart u₂ = ∅ := by ext j; simp [u₂]
      simp [P, remCount_def, addCount_def, hL, hR]
    have hwP : P (remCount 2 w, addCount w) := by
      have hL : leftPart w = ∅ := by ext i; simp [w]
      have hR : rightPart w = {0} := by ext j; fin_cases j; simp [w]
      simp [P, remCount_def, addCount_def, hL, hR]
    have hvP : P (remCount 2 v, addCount v) := by
      have hL : leftPart v = {0, 1} := by ext i; fin_cases i <;> simp [v]
      have hR : rightPart v = ∅ := by ext j; simp [v]
      simp [P, remCount_def, addCount_def, hL, hR]
    let B₁ : BlockSubposet 2 1 P := ⟨u₁, hu₁P⟩
    let B₂ : BlockSubposet 2 1 P := ⟨u₂, hu₂P⟩
    let Bw : BlockSubposet 2 1 P := ⟨w, hwP⟩
    let Bv : BlockSubposet 2 1 P := ⟨v, hvP⟩
    have h12 : B₁ ≠ B₂ := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [B₁, B₂, u₁, u₂] at h'
      exact absurd h' (by decide)
    have h1w : B₁ ≠ Bw := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [B₁, Bw, u₁, w] at h'
      exact absurd h' (by decide)
    have h1v : B₁ ≠ Bv := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [B₁, Bv, u₁, v] at h'
      exact absurd h' (by decide)
    have h2w : B₂ ≠ Bw := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [B₂, Bw, u₂, w] at h'
      exact absurd h' (by decide)
    have h2v : B₂ ≠ Bv := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [B₂, Bv, u₂, v] at h'
      exact absurd h' (by decide)
    have hwv : Bw ≠ Bv := fun h ↦ by
      have h' := congrArg Subtype.val h; dsimp only [Bw, Bv, w, v] at h'
      exact absurd h' (by decide)
    have huniv : (Finset.univ : Finset (BlockSubposet 2 1 P)) = {B₁, B₂, Bw, Bv} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases S.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hR : rightPart S.1 = ∅ := Finset.card_eq_zero.mp (addCount_def S.1 ▸ h2)
        have hL : (leftPart S.1).card = 1 := by
          have := leftPart_card_le S.1; rw [remCount_def] at h1; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hL
        have hSeq : S.1 = {Sum.inl x} := by
          ext z; rcases z with i | j
          · simp [← mem_leftPart, hx]
          · simp [← mem_rightPart, hR]
        fin_cases x
        · left; exact Subtype.ext hSeq
        · right; left; exact Subtype.ext hSeq
      · have hL : leftPart S.1 = ∅ := Finset.card_eq_zero.mp (by
          have := leftPart_card_le S.1; rw [remCount_def] at h1; omega)
        have hR : (rightPart S.1).card = 1 := addCount_def S.1 ▸ h2
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hR
        have hSeq : S.1 = {Sum.inr y} := by
          ext z; rcases z with i | j
          · simp [← mem_leftPart, hL]
          · simp [← mem_rightPart, hy]
        fin_cases y
        right; right; left; exact Subtype.ext hSeq
      · have hR : rightPart S.1 = ∅ := Finset.card_eq_zero.mp (addCount_def S.1 ▸ h2)
        have hL : leftPart S.1 = Finset.univ := Finset.eq_univ_of_card _ (by
          have := leftPart_card_le S.1; rw [remCount_def] at h1; rw [Fintype.card_fin]; omega)
        have hSeq : S.1 = v := by
          ext z; rcases z with i | j
          · fin_cases i <;> simp [v, ← mem_leftPart, hL]
          · simp [v, ← mem_rightPart, hR]
        right; right; right; exact Subtype.ext hSeq
    have hlt1 : B₁ < Bv := Subtype.mk_lt_mk.mpr (by dsimp only [u₁, v]; decide)
    have hrank : ∀ S : BlockSubposet 2 1 P,
        posetRank S = if S = Bv then 1 else 0 := by
      refine posetRank_eq_of_graded (fun S ↦ if S = Bv then 1 else 0) ?_ ?_
      · intro S hmin
        by_cases heq : S = Bv
        · subst heq; exact absurd (hmin hlt1.le) (not_le_of_gt hlt1)
        · simp [heq]
      · intro S₁ S₂ ⟨hlt, _⟩
        have h1mem : S₁ ∈ ({B₁, B₂, Bw, Bv} : Finset _) := huniv ▸ Finset.mem_univ S₁
        have h2mem : S₂ ∈ ({B₁, B₂, Bw, Bv} : Finset _) := huniv ▸ Finset.mem_univ S₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
        rcases h1mem with rfl | rfl | rfl | rfl <;> rcases h2mem with rfl | rfl | rfl | rfl
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, u₁]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, B₂, u₁, u₂]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, Bw, u₁, w]; decide)
        · simp [h1v]
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, B₂, u₁, u₂]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₂, u₂]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₂, Bw, u₂, w]; decide)
        · simp [h2v]
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, Bw, u₁, w]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₂, Bw, u₂, w]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [Bw, w]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [Bw, Bv, w, v]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₁, Bv, u₁, v]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [B₂, Bv, u₂, v]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [Bw, Bv, w, v]; decide)
        · exact absurd (Subtype.mk_lt_mk.mp hlt) (by dsimp only [Bv, v]; decide)
    have hL0 : layerSize (BlockSubposet 2 1 P) 0 = 3 := by
      have hs : rankLayer (BlockSubposet 2 1 P) 0 = {B₁, B₂, Bw} := by
        ext S; rw [mem_rankLayer_iff, hrank]
        have hmem : S ∈ ({B₁, B₂, Bw, Bv} : Finset _) := huniv ▸ Finset.mem_univ S
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · simp [h1v]
        · simp [h2v]
        · simp [hwv]
        · simp [h1v.symm, h2v.symm, hwv.symm]
      rw [layerSize_def, hs,
        Finset.card_insert_of_notMem (by simp [h12, h1w]),
        Finset.card_insert_of_notMem (by simp [h2w]), Finset.card_singleton]
    have hL1 : layerSize (BlockSubposet 2 1 P) 1 = 1 := by
      have hs : rankLayer (BlockSubposet 2 1 P) 1 = {Bv} := by
        ext S; rw [mem_rankLayer_iff, hrank]
        have hmem : S ∈ ({B₁, B₂, Bw, Bv} : Finset _) := huniv ▸ Finset.mem_univ S
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with rfl | rfl | rfl | rfl
        · simp [h1v]
        · simp [h2v]
        · simp [hwv]
        · simp
      rw [layerSize_def, hs, Finset.card_singleton]
    let A : Finset (BlockSubposet 2 1 P) := {Bw, Bv}
    have hanti : IsAntichain (· ≤ ·) (A : Set (BlockSubposet 2 1 P)) := by
      intro x hx y hy hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact absurd (Subtype.mk_le_mk.mp hle) (by dsimp only [Bw, Bv, w, v]; decide)
      · exact absurd (Subtype.mk_le_mk.mp hle) (by dsimp only [Bw, Bv, w, v]; decide)
      · exact (hne rfl).elim
    have hineq := hLYM A hanti
    have hsum : ∑ S ∈ A, (1 : ℚ) / layerSize (BlockSubposet 2 1 P) (posetRank S) =
        (1 : ℚ) / 3 + 1 := by
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr hwv), Finset.sum_singleton, hrank, hrank,
        ite_eq_right_iff.mpr fun h ↦ (hwv h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        hL0, hL1]
      norm_num
    rw [hsum] at hineq; norm_num at hineq

end Witnesses

end Papers.arxiv_2411_01496
