module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.SetNotation
public import Papers.arxiv_2411_04572.ElementaryPaths
import Mathlib.Data.Fintype.Card

/-!
# Path Complexes and Ordered Simplicial Complexes

Formalization of combinatorial path complexes, regular path complexes, ordered simplicial
complexes, their weak, triangle-collapsing, and strong morphisms, `k`-skeletons, and
regularisation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_04572.PathComplex`, `Papers.arxiv_2411_04572.OrderedSimplicialComplex`:
  path complexes, regular path complexes, ordered simplicial complexes, arbitrary intersections,
  and `OrderedSimplicialComplex.toPathComplex`.
- `Papers.arxiv_2411_04572.IsWeakPathMorphism`,
  `Papers.arxiv_2411_04572.IsStrongPathMorphism`,
  `Papers.arxiv_2411_04572.IsWeakSimplicialMorphism`,
  `Papers.arxiv_2411_04572.IsTriangleCollapsingSimplicialMorphism`,
  `Papers.arxiv_2411_04572.IsStrongSimplicialMorphism`: morphism predicates,
  `isStrongSimplicialMorphism_iff_isStrongPathMorphism`,
  `weakSimplicial_not_weakPath_counterexample`, and
  `isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism`.
- `Papers.arxiv_2411_04572.PathComplex.skeleton`,
  `Papers.arxiv_2411_04572.OrderedSimplicialComplex.skeleton`: `k`-skeleton subcomplexes and
  preservation of all five morphism classes.
- `Papers.arxiv_2411_04572.PathComplex.regularize`: maximal regular sub-path complex,
  preservation of weak path morphisms, `isStrongPathMorphism_regularize_iff`, and
  `not_isStrongPathMorphism_regularize_counterexample`.

## Source correspondence

- `arXiv:2411.04572v1`, Section 2.1 (`sec:path_comp`), including `def:rpc`, `def:osc`, and
  `lem:osc_weak_path_iff_tc`.

## Formalization Notes

- In `arXiv:2411.04572v1`, Section 2.1 (regularisation definition, line 302), regularisation is
  stated to induce morphisms both on weak path morphisms and on strong path morphisms. While
  `IsWeakPathMorphism.regularize` holds unconditionally, a strong path morphism can map a regular
  path to an irregular path in the codomain, which is removed upon regularisation
  (`not_isStrongPathMorphism_regularize_counterexample`). Preservation of strong path morphisms
  under regularisation is characterized sharply by `isStrongPathMorphism_regularize_iff` (and
  holds whenever the vertex map is injective via `IsStrongPathMorphism.regularize_of_injective`).
-/

public section

namespace Papers.arxiv_2411_04572

universe u v w

/-! ### Path complexes and ordered simplicial complexes -/

/-- A path complex on a vertex type `V` is a graded collection of elementary paths containing all
singletons and closed under truncating initial and terminal vertices. -/
structure PathComplex (V : Type u) : Type u where
  /-- The set of elementary `k`-paths belonging to the path complex in each degree `k`. -/
  paths : ∀ k : ℕ, Set (ElementaryPath V k)
  /-- Every singleton `0`-path belongs to `paths 0`. -/
  singleton_mem : ∀ v : V, ElementaryPath.singleton v ∈ paths 0
  /-- Truncating the initial vertex preserves membership. -/
  dropFirst_mem : ∀ {k : ℕ} {p : ElementaryPath V (k + 1)},
    p ∈ paths (k + 1) → p.dropFirst ∈ paths k
  /-- Truncating the terminal vertex preserves membership. -/
  dropLast_mem : ∀ {k : ℕ} {p : ElementaryPath V (k + 1)},
    p ∈ paths (k + 1) → p.dropLast ∈ paths k

namespace PathComplex

variable {V : Type u}

@[ext]
lemma ext {P₁ P₂ : PathComplex V}
    (h : ∀ k (p : ElementaryPath V k), p ∈ P₁.paths k ↔ p ∈ P₂.paths k) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; ext k p; exact h k p

/-- Inclusion order on path complexes over a fixed vertex type `V`. -/
instance instPartialOrder : PartialOrder (PathComplex V) where
  le P₁ P₂ := ∀ k (p : ElementaryPath V k), p ∈ P₁.paths k → p ∈ P₂.paths k
  le_refl _ _ _ hp := hp
  le_trans _ _ _ h₁ h₂ k p hp := h₂ k p (h₁ k p hp)
  le_antisymm _ _ h₁ h₂ := ext fun k p ↦ ⟨h₁ k p, h₂ k p⟩

lemma le_def {P₁ P₂ : PathComplex V} :
    P₁ ≤ P₂ ↔ ∀ k (p : ElementaryPath V k), p ∈ P₁.paths k → p ∈ P₂.paths k := Iff.rfl

@[simp]
lemma zero_mem (P : PathComplex V) (p : ElementaryPath V 0) : p ∈ P.paths 0 :=
  p.eq_singleton ▸ P.singleton_mem (p 0)

/-- A path complex is closed under arbitrary contiguous sub-paths. -/
theorem mem_of_isSubpath (P : PathComplex V) {l k : ℕ} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} (hp : p ∈ P.paths k) (hsub : p'.IsSubpath p) : p' ∈ P.paths l := by
  rw [ElementaryPath.isSubpath_iff_isIteratedTruncate] at hsub
  induction hsub with
  | refl => exact hp
  | dropFirst _ ih => exact ih (P.dropFirst_mem hp)
  | dropLast _ ih => exact ih (P.dropLast_mem hp)

/-- A path complex is regular if every constituent path is regular. -/
@[expose] def IsRegular (P : PathComplex V) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃p : ElementaryPath V k⦄, p ∈ P.paths k → p.IsRegular

lemma isRegular_iff {P : PathComplex V} :
    P.IsRegular ↔ ∀ ⦃k : ℕ⦄ ⦃p : ElementaryPath V k⦄, p ∈ P.paths k → p.IsRegular := Iff.rfl

lemma IsRegular.mono {P₁ P₂ : PathComplex V} (h : P₁ ≤ P₂) (hP₂ : P₂.IsRegular) :
    P₁.IsRegular :=
  fun k p hp ↦ hP₂ (h k p hp)

end PathComplex

/-- An ordered simplicial complex on `V` is a graded collection of simplicial elementary paths
containing all singletons and closed under deleting any vertex. -/
structure OrderedSimplicialComplex (V : Type u) : Type u where
  /-- The set of `k`-simplices in each degree `k`. -/
  simplices : ∀ k : ℕ, Set (ElementaryPath V k)
  /-- Every simplex in `simplices k` has pairwise distinct vertices. -/
  isSimplicial : ∀ {k : ℕ} {p : ElementaryPath V k}, p ∈ simplices k → p.IsSimplicial
  /-- Every singleton `0`-path belongs to `simplices 0`. -/
  singleton_mem : ∀ v : V, ElementaryPath.singleton v ∈ simplices 0
  /-- Deleting any vertex of a `(k + 1)`-simplex yields a `k`-simplex. -/
  deleteVertex_mem : ∀ {k : ℕ} {p : ElementaryPath V (k + 1)} (i : Fin (k + 2)),
    p ∈ simplices (k + 1) → p.deleteVertex i ∈ simplices k

namespace OrderedSimplicialComplex

variable {V : Type u}

@[ext]
lemma ext {K₁ K₂ : OrderedSimplicialComplex V}
    (h : ∀ k (p : ElementaryPath V k), p ∈ K₁.simplices k ↔ p ∈ K₂.simplices k) : K₁ = K₂ := by
  cases K₁; cases K₂; simp only [mk.injEq]; ext k p; exact h k p

lemma dropFirst_mem (K : OrderedSimplicialComplex V) {k : ℕ} {p : ElementaryPath V (k + 1)}
    (hp : p ∈ K.simplices (k + 1)) : p.dropFirst ∈ K.simplices k :=
  K.deleteVertex_mem 0 hp

lemma dropLast_mem (K : OrderedSimplicialComplex V) {k : ℕ} {p : ElementaryPath V (k + 1)}
    (hp : p ∈ K.simplices (k + 1)) : p.dropLast ∈ K.simplices k :=
  K.deleteVertex_mem (Fin.last (k + 1)) hp

@[simp]
lemma zero_mem (K : OrderedSimplicialComplex V) (p : ElementaryPath V 0) : p ∈ K.simplices 0 :=
  p.eq_singleton ▸ K.singleton_mem (p 0)

/-- An ordered simplicial complex is closed under taking arbitrary faces. -/
theorem mem_of_isFace (K : OrderedSimplicialComplex V) {l k : ℕ} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} (hp : p ∈ K.simplices k) (hface : p'.IsFace p) :
    p' ∈ K.simplices l := by
  rw [ElementaryPath.isFace_iff_isIteratedDelete] at hface
  induction hface with
  | refl => exact hp
  | deleteVertex i _ ih => exact ih (K.deleteVertex_mem i hp)

/-- Inclusion order on ordered simplicial complexes over a fixed vertex type `V`. -/
instance instPartialOrder : PartialOrder (OrderedSimplicialComplex V) where
  le K₁ K₂ := ∀ k (p : ElementaryPath V k), p ∈ K₁.simplices k → p ∈ K₂.simplices k
  le_refl _ _ _ hp := hp
  le_trans _ _ _ h₁ h₂ k p hp := h₂ k p (h₁ k p hp)
  le_antisymm _ _ h₁ h₂ := ext fun k p ↦ ⟨h₁ k p, h₂ k p⟩

lemma le_def {K₁ K₂ : OrderedSimplicialComplex V} :
    K₁ ≤ K₂ ↔ ∀ k (p : ElementaryPath V k), p ∈ K₁.simplices k → p ∈ K₂.simplices k := Iff.rfl

/-- Greatest ordered simplicial complex on `V`, consisting of all simplicial paths on `V`. -/
instance instOrderTop : OrderTop (OrderedSimplicialComplex V) where
  top :=
    { simplices := fun _ ↦ {p | p.IsSimplicial}
      isSimplicial := fun hp ↦ hp
      singleton_mem := ElementaryPath.isSimplicial_singleton
      deleteVertex_mem := fun i hp ↦ hp.deleteVertex i }
  le_top K _ _ hp := K.isSimplicial hp

@[simp, grind =]
lemma mem_top_simplices {k : ℕ} {p : ElementaryPath V k} :
    p ∈ (⊤ : OrderedSimplicialComplex V).simplices k ↔ p.IsSimplicial := Iff.rfl

/-- Arbitrary intersection of ordered simplicial complexes on `V` (greatest lower bound, including
for the empty family where it equals `⊤`). -/
instance instInfSet : InfSet (OrderedSimplicialComplex V) where
  sInf 𝒮 :=
    { simplices := fun k ↦ {p | p.IsSimplicial ∧ ∀ K ∈ 𝒮, p ∈ K.simplices k}
      isSimplicial := fun hp ↦ hp.1
      singleton_mem := fun v ↦
        ⟨ElementaryPath.isSimplicial_singleton v, fun K _ ↦ K.singleton_mem v⟩
      deleteVertex_mem := fun i hp ↦
        ⟨hp.1.deleteVertex i, fun K hK ↦ K.deleteVertex_mem i (hp.2 K hK)⟩ }

@[simp, grind =]
lemma mem_sInf_simplices {𝒮 : Set (OrderedSimplicialComplex V)} {k : ℕ}
    {p : ElementaryPath V k} :
    p ∈ (sInf 𝒮).simplices k ↔ p.IsSimplicial ∧ ∀ K ∈ 𝒮, p ∈ K.simplices k := Iff.rfl

lemma sInf_le {𝒮 : Set (OrderedSimplicialComplex V)} {K : OrderedSimplicialComplex V}
    (hK : K ∈ 𝒮) : sInf 𝒮 ≤ K :=
  fun _ _ hp ↦ hp.2 K hK

lemma le_sInf {𝒮 : Set (OrderedSimplicialComplex V)} {L : OrderedSimplicialComplex V}
    (h : ∀ K ∈ 𝒮, L ≤ K) : L ≤ sInf 𝒮 :=
  fun k p hp ↦ ⟨L.isSimplicial hp, fun K hK ↦ h K hK k p hp⟩

lemma le_sInf_iff {𝒮 : Set (OrderedSimplicialComplex V)} {L : OrderedSimplicialComplex V} :
    L ≤ sInf 𝒮 ↔ ∀ K ∈ 𝒮, L ≤ K :=
  ⟨fun hL _ hK ↦ hL.trans (sInf_le hK), le_sInf⟩

/-- Underlying regular path complex of an ordered simplicial complex. -/
@[expose] def toPathComplex (K : OrderedSimplicialComplex V) : PathComplex V where
  paths := K.simplices
  singleton_mem := K.singleton_mem
  dropFirst_mem := K.dropFirst_mem
  dropLast_mem := K.dropLast_mem

@[simp, grind =]
lemma toPathComplex_paths (K : OrderedSimplicialComplex V) (k : ℕ) :
    K.toPathComplex.paths k = K.simplices k := rfl

lemma toPathComplex_injective :
    Function.Injective (@OrderedSimplicialComplex.toPathComplex V) :=
  fun _ _ h ↦ ext fun k p ↦ by rw [← toPathComplex_paths, h, toPathComplex_paths]

@[simp]
lemma toPathComplex_inj {K₁ K₂ : OrderedSimplicialComplex V} :
    K₁.toPathComplex = K₂.toPathComplex ↔ K₁ = K₂ :=
  toPathComplex_injective.eq_iff

@[simp]
lemma toPathComplex_le_toPathComplex {K₁ K₂ : OrderedSimplicialComplex V} :
    K₁.toPathComplex ≤ K₂.toPathComplex ↔ K₁ ≤ K₂ := Iff.rfl

/-- Every ordered simplicial complex is a regular path complex. -/
theorem isRegular_toPathComplex (K : OrderedSimplicialComplex V) : K.toPathComplex.IsRegular :=
  fun _ _ hp ↦ (K.isSimplicial hp).isRegular

end OrderedSimplicialComplex

/-! ### Path morphisms, simplicial morphisms, and characterizations -/

section Morphisms

variable {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}

/-- A map `f : V₁ → V₂` is a weak path morphism `P₁ → P₂` if every `p ∈ P₁` maps either to an
irregular path or to a path in `P₂`. -/
@[expose] def IsWeakPathMorphism (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : Prop :=
  ∀ k (p : ElementaryPath V₁ k), p ∈ P₁.paths k → (p.map f).IsIrregular ∨ p.map f ∈ P₂.paths k

lemma isWeakPathMorphism_iff {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂} :
    IsWeakPathMorphism P₁ P₂ f ↔
      ∀ k (p : ElementaryPath V₁ k), p ∈ P₁.paths k →
        (p.map f).IsIrregular ∨ p.map f ∈ P₂.paths k := Iff.rfl

/-- A map `f : V₁ → V₂` is a strong path morphism `P₁ → P₂` if `f(p) ∈ P₂` for all `p ∈ P₁`. -/
@[expose] def IsStrongPathMorphism (P₁ : PathComplex V₁) (P₂ : PathComplex V₂)
    (f : V₁ → V₂) : Prop :=
  ∀ k (p : ElementaryPath V₁ k), p ∈ P₁.paths k → p.map f ∈ P₂.paths k

lemma isStrongPathMorphism_iff {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂} :
    IsStrongPathMorphism P₁ P₂ f ↔
      ∀ k (p : ElementaryPath V₁ k), p ∈ P₁.paths k → p.map f ∈ P₂.paths k := Iff.rfl

/-- A map `f : V₁ → V₂` is a weak simplicial morphism `K₁ → K₂` if every simplex `p ∈ K₁` maps
either to a non-simplicial path or to a simplex in `K₂`. -/
@[expose] def IsWeakSimplicialMorphism (K₁ : OrderedSimplicialComplex V₁)
    (K₂ : OrderedSimplicialComplex V₂) (f : V₁ → V₂) : Prop :=
  ∀ k (p : ElementaryPath V₁ k), p ∈ K₁.simplices k →
    ¬ (p.map f).IsSimplicial ∨ p.map f ∈ K₂.simplices k

lemma isWeakSimplicialMorphism_iff {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂} :
    IsWeakSimplicialMorphism K₁ K₂ f ↔
      ∀ k (p : ElementaryPath V₁ k), p ∈ K₁.simplices k →
        ¬ (p.map f).IsSimplicial ∨ p.map f ∈ K₂.simplices k := Iff.rfl

/-- A map `f : V₁ → V₂` is a triangle-collapsing simplicial morphism `K₁ → K₂` if it is a weak
simplicial morphism and collapses any `2`-simplex `(v₀, v₁, v₂) ∈ K₁` with `f v₀ = f v₂` to a
single vertex `f v₀ = f v₁ = f v₂`. -/
@[expose] def IsTriangleCollapsingSimplicialMorphism (K₁ : OrderedSimplicialComplex V₁)
    (K₂ : OrderedSimplicialComplex V₂) (f : V₁ → V₂) : Prop :=
  IsWeakSimplicialMorphism K₁ K₂ f ∧
    ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ K₁.simplices 2 →
      f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂

lemma isTriangleCollapsingSimplicialMorphism_iff {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂} :
    IsTriangleCollapsingSimplicialMorphism K₁ K₂ f ↔
      IsWeakSimplicialMorphism K₁ K₂ f ∧
        ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ K₁.simplices 2 →
          f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂ := Iff.rfl

/-- A map `f : V₁ → V₂` is a strong simplicial morphism `K₁ → K₂` if `f(p) ∈ K₂` for every
simplex `p ∈ K₁`. -/
@[expose] def IsStrongSimplicialMorphism (K₁ : OrderedSimplicialComplex V₁)
    (K₂ : OrderedSimplicialComplex V₂) (f : V₁ → V₂) : Prop :=
  ∀ k (p : ElementaryPath V₁ k), p ∈ K₁.simplices k → p.map f ∈ K₂.simplices k

lemma isStrongSimplicialMorphism_iff {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂} :
    IsStrongSimplicialMorphism K₁ K₂ f ↔
      ∀ k (p : ElementaryPath V₁ k), p ∈ K₁.simplices k → p.map f ∈ K₂.simplices k := Iff.rfl

lemma IsStrongPathMorphism.isWeakPathMorphism {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) : IsWeakPathMorphism P₁ P₂ f :=
  fun k p hp ↦ Or.inr (hf k p hp)

lemma IsTriangleCollapsingSimplicialMorphism.isWeakSimplicialMorphism
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) : IsWeakSimplicialMorphism K₁ K₂ f :=
  hf.1

lemma IsStrongSimplicialMorphism.isWeakSimplicialMorphism {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongSimplicialMorphism K₁ K₂ f) : IsWeakSimplicialMorphism K₁ K₂ f :=
  fun k p hp ↦ Or.inr (hf k p hp)

lemma IsStrongSimplicialMorphism.isTriangleCollapsingSimplicialMorphism
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism K₁ K₂ f := by
  refine ⟨hf.isWeakSimplicialMorphism, fun v₀ v₁ v₂ hp h02 ↦ ?_⟩
  have hsim := K₂.isSimplicial (hf 2 _ hp)
  exact absurd (@hsim 0 2 h02) (by decide)

/-- Under a triangle-collapsing simplicial morphism `f`, if two vertices `p i` and `p j` of a
simplex `p ∈ K₁` have the same image under `f`, then every intermediate vertex `p m` (`i ≤ m ≤ j`)
also maps to `f (p i)`. -/
theorem IsTriangleCollapsingSimplicialMorphism.apply_eq_of_le_of_le
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) {k : ℕ} {p : ElementaryPath V₁ k}
    (hp : p ∈ K₁.simplices k) {i m j : Fin (k + 1)} (him : i ≤ m) (hmj : m ≤ j)
    (hij : f (p i) = f (p j)) : f (p m) = f (p i) := by
  rcases eq_or_lt_of_le him with rfl | him'
  · rfl
  · rcases eq_or_lt_of_le hmj with rfl | hmj'
    · exact hij.symm
    · let g : Fin 3 → Fin (k + 1) := Fin.cases i (Fin.cases m (fun _ ↦ j))
      have hg : StrictMono g := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : a < b := hab
        match a, ha, b, hb with
        | 0, _, 1, _ => exact him'
        | 0, _, 2, _ => exact him'.trans hmj'
        | 1, _, 2, _ => exact hmj'
        | 1, _, 0, _ | 2, _, 0, _ | 2, _, 1, _ => omega
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => omega
      have hface : (ElementaryPath.triple (p i) (p m) (p j)).IsFace p := by
        refine ⟨OrderEmbedding.ofStrictMono g hg, ?_⟩
        ext ⟨a, ha⟩; match a, ha with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      exact (hf.2 (p i) (p m) (p j) (K₁.mem_of_isFace hp hface) hij).1.symm

lemma isWeakPathMorphism_id (P : PathComplex V₁) : IsWeakPathMorphism P P id :=
  fun _ p (hp : p ∈ P.paths _) ↦ Or.inr (by simpa using hp)

lemma IsWeakPathMorphism.comp {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {P₃ : PathComplex V₃}
    {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsWeakPathMorphism P₂ P₃ g)
    (hf : IsWeakPathMorphism P₁ P₂ f) : IsWeakPathMorphism P₁ P₃ (g ∘ f) := by
  intro k p hp
  rcases hf k p hp with hirr | hmem
  · exact Or.inl (by simpa using hirr.map g)
  · simpa using hg k (p.map f) hmem

lemma isStrongPathMorphism_id (P : PathComplex V₁) : IsStrongPathMorphism P P id :=
  fun _ p (hp : p ∈ P.paths _) ↦ by simpa using hp

lemma IsStrongPathMorphism.comp {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {P₃ : PathComplex V₃} {g : V₂ → V₃} {f : V₁ → V₂}
    (hg : IsStrongPathMorphism P₂ P₃ g) (hf : IsStrongPathMorphism P₁ P₂ f) :
    IsStrongPathMorphism P₁ P₃ (g ∘ f) :=
  fun k p hp ↦ by simpa using hg k (p.map f) (hf k p hp)

lemma isWeakSimplicialMorphism_id (K : OrderedSimplicialComplex V₁) :
    IsWeakSimplicialMorphism K K id :=
  fun _ p (hp : p ∈ K.simplices _) ↦ Or.inr (by simpa using hp)

lemma IsWeakSimplicialMorphism.comp {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {K₃ : OrderedSimplicialComplex V₃}
    {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsWeakSimplicialMorphism K₂ K₃ g)
    (hf : IsWeakSimplicialMorphism K₁ K₂ f) : IsWeakSimplicialMorphism K₁ K₃ (g ∘ f) := by
  intro k p hp
  rcases hf k p hp with hns | hmem
  · exact Or.inl fun hsim ↦ hns (Function.Injective.of_comp (f := g) hsim)
  · simpa using hg k (p.map f) hmem

lemma isStrongSimplicialMorphism_id (K : OrderedSimplicialComplex V₁) :
    IsStrongSimplicialMorphism K K id :=
  fun _ p (hp : p ∈ K.simplices _) ↦ by simpa using hp

lemma IsStrongSimplicialMorphism.comp {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {K₃ : OrderedSimplicialComplex V₃}
    {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsStrongSimplicialMorphism K₂ K₃ g)
    (hf : IsStrongSimplicialMorphism K₁ K₂ f) : IsStrongSimplicialMorphism K₁ K₃ (g ∘ f) :=
  fun k p hp ↦ by simpa using hg k (p.map f) (hf k p hp)

/-- Between ordered simplicial complexes, strong simplicial morphisms coincide with strong path
morphisms on the underlying regular path complexes. -/
theorem isStrongSimplicialMorphism_iff_isStrongPathMorphism {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂} :
    IsStrongSimplicialMorphism K₁ K₂ f ↔
      IsStrongPathMorphism K₁.toPathComplex K₂.toPathComplex f :=
  Iff.rfl

/-- Concrete counterexample on `Fin 3` and `Fin 2`: `K₁ = {0, 1, 2, 01, 02, 12, 012}` and
`K₂ = {0, 1, 01, 10}` with `f(0) = 0, f(1) = 1, f(2) = 0` satisfy
`IsWeakSimplicialMorphism K₁ K₂ f`, while `f(012) = 010` is regular and outside `K₂`, refuting
`IsWeakPathMorphism`. -/
theorem weakSimplicial_not_weakPath_counterexample :
    ∃ (K₁ : OrderedSimplicialComplex (Fin 3)) (K₂ : OrderedSimplicialComplex (Fin 2))
      (f : Fin 3 → Fin 2),
      K₁.simplices 1 =
        {ElementaryPath.pair 0 1, ElementaryPath.pair 0 2, ElementaryPath.pair 1 2} ∧
      K₁.simplices 2 = {ElementaryPath.triple 0 1 2} ∧
      K₂.simplices 1 = {ElementaryPath.pair 0 1, ElementaryPath.pair 1 0} ∧
      K₂.simplices 2 = ∅ ∧
      IsWeakSimplicialMorphism K₁ K₂ f ∧
      ¬ IsWeakPathMorphism K₁.toPathComplex K₂.toPathComplex f := by
  let K₁ : OrderedSimplicialComplex (Fin 3) :=
    { simplices := fun _ ↦ {p | StrictMono p}
      isSimplicial := fun hp ↦ hp.injective
      singleton_mem := fun _ a b hab ↦
        absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm ▸ hab) (lt_irrefl _)
      deleteVertex_mem := fun i hp ↦ hp.comp (Fin.strictMono_succAbove i) }
  let K₂ : OrderedSimplicialComplex (Fin 2) := ⊤
  let f : Fin 3 → Fin 2 := fun x ↦ if x = 1 then 1 else 0
  have htr : StrictMono (ElementaryPath.triple (0 : Fin 3) 1 2) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a < b := hab
    match a, ha, b, hb with
    | 0, _, 1, _ => change (0 : Fin 3) < 1; decide
    | 0, _, 2, _ => change (0 : Fin 3) < 2; decide
    | 1, _, 2, _ => change (1 : Fin 3) < 2; decide
    | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega
  refine ⟨K₁, K₂, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [ElementaryPath.eq_pair p]
    simp only [K₁, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      ElementaryPath.pair_inj]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have h01 : p 0 < p 1 := by simpa using hp (show (0 : Fin 2) < 1 by decide)
      match h0 : p 0, h1 : p 1 with
      | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
      | 0, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | 1, 2 => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => simp [h0, h1] at h01
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) ⟨a, ha⟩ ⟨b, hb⟩ hab <;>
        (have hab' : a < b := hab
         match a, ha, b, hb with
         | 0, _, 1, _ => simp [h0, h1]
         | 0, _, 0, _ | 1, _, 1, _ | 1, _, 0, _ => omega)
  · ext p
    rw [ElementaryPath.eq_triple p]
    simp only [K₁, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ htr⟩
    have h01 : p 0 < p 1 := by simpa using hp (show (0 : Fin 3) < 1 by decide)
    have h12 : p 1 < p 2 := by simpa using hp (show (1 : Fin 3) < 2 by decide)
    have h01' : (p 0).1 < (p 1).1 := h01
    have h12' : (p 1).1 < (p 2).1 := h12
    have hp2lt := (p 2).2
    have hp0 : p 0 = 0 := Fin.ext (by dsimp; omega)
    have hp1 : p 1 = 1 := Fin.ext (by dsimp; omega)
    have hp2 : p 2 = 2 := Fin.ext (by dsimp; omega)
    rw [hp0, hp1, hp2]
  · ext p
    rw [ElementaryPath.eq_pair p]
    simp only [K₂, OrderedSimplicialComplex.mem_top_simplices,
      ElementaryPath.isSimplicial_pair_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      ElementaryPath.pair_inj]
    match h0 : p 0, h1 : p 1 with
    | 0, 0 | 1, 1 => simp
    | 0, 1 | 1, 0 => decide
  · ext p
    simp only [K₂, OrderedSimplicialComplex.mem_top_simplices, Set.mem_empty_iff_false, iff_false]
    intro hp
    have := Fintype.card_le_of_injective p hp
    simp at this
  · intro k p _
    exact Classical.em ((p.map f).IsSimplicial) |>.symm
  · intro hwk
    rcases hwk 2 _ htr with ⟨i, hi, heq⟩ | hsim
    · match i with
      | 0 => change f 0 = f 1 at heq; simp [f] at heq
      | 1 => change f 1 = f 2 at heq; simp [f] at heq
      | n + 2 => omega
    · exact absurd (@hsim 0 2 (by simp [f])) (by decide)

/-- A map between ordered simplicial complexes is a weak path morphism on underlying regular path
complexes if and only if it is a triangle-collapsing simplicial morphism. -/
theorem isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂} :
    IsWeakPathMorphism K₁.toPathComplex K₂.toPathComplex f ↔
      IsTriangleCollapsingSimplicialMorphism K₁ K₂ f := by
  refine ⟨fun hwk ↦ ⟨fun k p hp ↦ ?_, fun v₀ v₁ v₂ hp h02 ↦ ?_⟩, fun htc k p hp ↦ ?_⟩
  · rcases hwk k p hp with hirr | hmem
    · exact Or.inl fun hsim ↦ ElementaryPath.not_isRegular_iff_isIrregular.mpr hirr hsim.isRegular
    · exact Or.inr hmem
  · rcases hwk 2 (ElementaryPath.triple v₀ v₁ v₂) hp with ⟨i, hi, heq⟩ | hmem
    · match i with
      | 0 =>
        have h01 : f v₀ = f v₁ := by simpa using heq
        exact ⟨h01, h01.symm.trans h02⟩
      | 1 =>
        have h12 : f v₁ = f v₂ := by simpa using heq
        exact ⟨h02.trans h12.symm, h12⟩
      | n + 2 => omega
    · have hsim := K₂.isSimplicial hmem
      exact absurd (@hsim 0 2 (by simpa using h02)) (by decide)
  · rcases htc.1 k p hp with hns | hmem
    · refine Or.inl ?_
      rw [ElementaryPath.isSimplicial_iff, Function.Injective] at hns
      push Not at hns
      rcases hns with ⟨a, b, hab, hne⟩
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      have hlt' : a.1 < b.1 := hlt
      have hb := b.2
      refine ⟨a.1, by omega, ?_⟩
      have hm := htc.apply_eq_of_le_of_le hp (m := ⟨a.1 + 1, by omega⟩)
        (Nat.le_succ a.1) hlt hab
      simpa using hm.symm
    · exact Or.inr hmem

/-- Specialization of
`isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism` to a weak simplicial
morphism `f`. -/
theorem IsWeakSimplicialMorphism.isWeakPathMorphism_toPathComplex_iff
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsWeakSimplicialMorphism K₁ K₂ f) :
    IsWeakPathMorphism K₁.toPathComplex K₂.toPathComplex f ↔
      ∀ v₀ v₁ v₂ : V₁, ElementaryPath.triple v₀ v₁ v₂ ∈ K₁.simplices 2 →
        f v₀ = f v₂ → f v₀ = f v₁ ∧ f v₁ = f v₂ := by
  rw [isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism,
    isTriangleCollapsingSimplicialMorphism_iff, and_iff_right hf]

lemma isTriangleCollapsingSimplicialMorphism_id (K : OrderedSimplicialComplex V₁) :
    IsTriangleCollapsingSimplicialMorphism K K id :=
  (isStrongSimplicialMorphism_id K).isTriangleCollapsingSimplicialMorphism

lemma IsTriangleCollapsingSimplicialMorphism.comp {K₁ : OrderedSimplicialComplex V₁}
    {K₂ : OrderedSimplicialComplex V₂} {K₃ : OrderedSimplicialComplex V₃}
    {g : V₂ → V₃} {f : V₁ → V₂} (hg : IsTriangleCollapsingSimplicialMorphism K₂ K₃ g)
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) :
    IsTriangleCollapsingSimplicialMorphism K₁ K₃ (g ∘ f) := by
  rw [← isWeakPathMorphism_toPathComplex_iff_isTriangleCollapsingSimplicialMorphism] at hg hf ⊢
  exact hg.comp hf

end Morphisms

/-! ### `k`-skeleton and regularisation -/

/-- The `k`-skeleton `Sk_k(P)` of a path complex, retaining elementary `l`-paths with `l ≤ k`. -/
@[expose] def PathComplex.skeleton (k : ℕ) {V : Type u} (P : PathComplex V) : PathComplex V where
  paths l := {p | p ∈ P.paths l ∧ l ≤ k}
  singleton_mem v := ⟨P.singleton_mem v, Nat.zero_le k⟩
  dropFirst_mem hp := ⟨P.dropFirst_mem hp.1, Nat.le_of_succ_le hp.2⟩
  dropLast_mem hp := ⟨P.dropLast_mem hp.1, Nat.le_of_succ_le hp.2⟩

@[simp, grind =]
lemma PathComplex.mem_skeleton_paths {V : Type u} {k l : ℕ} {P : PathComplex V}
    {p : ElementaryPath V l} : p ∈ (P.skeleton k).paths l ↔ p ∈ P.paths l ∧ l ≤ k := Iff.rfl

lemma PathComplex.skeleton_le (k : ℕ) {V : Type u} (P : PathComplex V) : P.skeleton k ≤ P :=
  fun _ _ (hp : _ ∈ (P.skeleton k).paths _) ↦ hp.1

lemma PathComplex.IsRegular.skeleton {V : Type u} {P : PathComplex V} (hP : P.IsRegular)
    (k : ℕ) : (P.skeleton k).IsRegular :=
  fun _ _ hp ↦ hP hp.1

/-- The `k`-skeleton `Sk_k(K)` of an ordered simplicial complex. -/
@[expose] def OrderedSimplicialComplex.skeleton (k : ℕ) {V : Type u}
    (K : OrderedSimplicialComplex V) : OrderedSimplicialComplex V where
  simplices l := {p | p ∈ K.simplices l ∧ l ≤ k}
  isSimplicial hp := K.isSimplicial hp.1
  singleton_mem v := ⟨K.singleton_mem v, Nat.zero_le k⟩
  deleteVertex_mem i hp := ⟨K.deleteVertex_mem i hp.1, Nat.le_of_succ_le hp.2⟩

@[simp, grind =]
lemma OrderedSimplicialComplex.mem_skeleton_simplices {V : Type u} {k l : ℕ}
    {K : OrderedSimplicialComplex V} {p : ElementaryPath V l} :
    p ∈ (K.skeleton k).simplices l ↔ p ∈ K.simplices l ∧ l ≤ k := Iff.rfl

@[simp, grind =]
lemma OrderedSimplicialComplex.toPathComplex_skeleton (k : ℕ) {V : Type u}
    (K : OrderedSimplicialComplex V) :
    (K.skeleton k).toPathComplex = K.toPathComplex.skeleton k := rfl

lemma IsWeakPathMorphism.skeleton {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) (k : ℕ) :
    IsWeakPathMorphism (P₁.skeleton k) (P₂.skeleton k) f :=
  fun l p hp ↦ (hf l p hp.1).imp id fun h ↦ ⟨h, hp.2⟩

lemma IsStrongPathMorphism.skeleton {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) (k : ℕ) :
    IsStrongPathMorphism (P₁.skeleton k) (P₂.skeleton k) f :=
  fun l p hp ↦ ⟨hf l p hp.1, hp.2⟩

lemma IsWeakSimplicialMorphism.skeleton {V₁ : Type u} {V₂ : Type v}
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsWeakSimplicialMorphism K₁ K₂ f) (k : ℕ) :
    IsWeakSimplicialMorphism (K₁.skeleton k) (K₂.skeleton k) f :=
  fun l p hp ↦ (hf l p hp.1).imp id fun h ↦ ⟨h, hp.2⟩

lemma IsTriangleCollapsingSimplicialMorphism.skeleton {V₁ : Type u} {V₂ : Type v}
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsTriangleCollapsingSimplicialMorphism K₁ K₂ f) (k : ℕ) :
    IsTriangleCollapsingSimplicialMorphism (K₁.skeleton k) (K₂.skeleton k) f :=
  ⟨hf.1.skeleton k, fun v₀ v₁ v₂ hp ↦ hf.2 v₀ v₁ v₂ hp.1⟩

lemma IsStrongSimplicialMorphism.skeleton {V₁ : Type u} {V₂ : Type v}
    {K₁ : OrderedSimplicialComplex V₁} {K₂ : OrderedSimplicialComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongSimplicialMorphism K₁ K₂ f) (k : ℕ) :
    IsStrongSimplicialMorphism (K₁.skeleton k) (K₂.skeleton k) f :=
  fun l p hp ↦ ⟨hf l p hp.1, hp.2⟩

/-- Regularisation `reg(P)` of a path complex, obtained by removing all irregular paths. -/
@[expose] def PathComplex.regularize {V : Type u} (P : PathComplex V) : PathComplex V where
  paths k := {p | p ∈ P.paths k ∧ p.IsRegular}
  singleton_mem v := ⟨P.singleton_mem v, ElementaryPath.isRegular_singleton v⟩
  dropFirst_mem hp := ⟨P.dropFirst_mem hp.1, hp.2.dropFirst⟩
  dropLast_mem hp := ⟨P.dropLast_mem hp.1, hp.2.dropLast⟩

@[simp, grind =]
lemma PathComplex.mem_regularize_paths {V : Type u} {k : ℕ} {P : PathComplex V}
    {p : ElementaryPath V k} :
    p ∈ P.regularize.paths k ↔ p ∈ P.paths k ∧ p.IsRegular := Iff.rfl

/-- Regularisation produces a regular path complex. -/
theorem PathComplex.isRegular_regularize {V : Type u} (P : PathComplex V) :
    P.regularize.IsRegular :=
  fun _ _ (hp : _ ∈ P.regularize.paths _) ↦ hp.2

lemma PathComplex.regularize_le {V : Type u} (P : PathComplex V) : P.regularize ≤ P :=
  fun _ _ (hp : _ ∈ P.regularize.paths _) ↦ hp.1

/-- Universal property of `P.regularize` as the maximal regular sub-path complex of `P`. -/
theorem PathComplex.le_regularize_iff {V : Type u} {Q P : PathComplex V} (hQ : Q.IsRegular) :
    Q ≤ P.regularize ↔ Q ≤ P :=
  ⟨fun h ↦ h.trans P.regularize_le, fun h k p hp ↦ ⟨h k p hp, hQ hp⟩⟩

lemma PathComplex.IsRegular.regularize_eq {V : Type u} {P : PathComplex V} (hP : P.IsRegular) :
    P.regularize = P :=
  le_antisymm P.regularize_le ((PathComplex.le_regularize_iff hP).mpr le_rfl)

lemma IsWeakPathMorphism.regularize {V₁ : Type u} {V₂ : Type v} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) :
    IsWeakPathMorphism P₁.regularize P₂.regularize f := by
  intro k p hp
  rcases hf k p hp.1 with hirr | hmem
  · exact Or.inl hirr
  · by_cases hreg : (p.map f).IsRegular
    · exact Or.inr ⟨hmem, hreg⟩
    · exact Or.inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)

/-- Sharp characterization: a strong path morphism `f : P₁ → P₂` induces a strong path morphism
`P₁.regularize → P₂.regularize` if and only if `f` preserves regularity of regular paths in
`P₁`. -/
theorem isStrongPathMorphism_regularize_iff {V₁ : Type u} {V₂ : Type v}
    {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongPathMorphism P₁ P₂ f) :
    IsStrongPathMorphism P₁.regularize P₂.regularize f ↔
      ∀ ⦃k : ℕ⦄ ⦃p : ElementaryPath V₁ k⦄, p ∈ P₁.paths k → p.IsRegular → (p.map f).IsRegular :=
  ⟨fun h _ p hp hreg ↦ (h _ p ⟨hp, hreg⟩).2,
    fun h k p hp ↦ ⟨hf k p hp.1, h hp.1 hp.2⟩⟩

lemma IsStrongPathMorphism.regularize_of_injective {V₁ : Type u} {V₂ : Type v}
    {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongPathMorphism P₁ P₂ f) (hinj : Function.Injective f) :
    IsStrongPathMorphism P₁.regularize P₂.regularize f :=
  (isStrongPathMorphism_regularize_iff hf).mpr fun _ _ _ hreg ↦ hreg.map_of_injective hinj

/-- Two-vertex counterexample on `Bool`: the constant map `fun _ ↦ false` is a strong path
morphism from the regular path complex `{false, true, (false, true)}` to
`{false, true, (false, false)}`, but fails to be a strong path morphism between their
regularisations. -/
theorem not_isStrongPathMorphism_regularize_counterexample :
    ∃ (P₁ P₂ : PathComplex Bool) (f : Bool → Bool),
      P₁.IsRegular ∧ IsStrongPathMorphism P₁ P₂ f ∧
      ¬ IsStrongPathMorphism P₁.regularize P₂.regularize f := by
  let P₁ : PathComplex Bool :=
    { paths := fun k ↦ match k with
        | 0 => Set.univ
        | 1 => {ElementaryPath.pair false true}
        | _ + 2 => ∅
      singleton_mem := fun _ ↦ Set.mem_univ _
      dropFirst_mem := fun {k} _ hp ↦ match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp
      dropLast_mem := fun {k} _ hp ↦ match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp }
  let P₂ : PathComplex Bool :=
    { paths := fun k ↦ match k with
        | 0 => Set.univ
        | 1 => {ElementaryPath.pair false false}
        | _ + 2 => ∅
      singleton_mem := fun _ ↦ Set.mem_univ _
      dropFirst_mem := fun {k} _ hp ↦ match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp
      dropLast_mem := fun {k} _ hp ↦ match k with | 0 => Set.mem_univ _ | _ + 1 => False.elim hp }
  refine ⟨P₁, P₂, fun _ ↦ false, ?_, ?_, ?_⟩
  · intro k p hp
    match k with
    | 0 => exact ElementaryPath.isRegular_zero p
    | 1 =>
      rw [Set.mem_singleton_iff.mp hp]
      exact ElementaryPath.isRegular_pair_iff.mpr (by decide)
    | _ + 2 => exact False.elim hp
  · intro k p hp
    match k with
    | 0 => exact Set.mem_univ _
    | 1 =>
      rw [Set.mem_singleton_iff.mp hp]
      exact Set.mem_singleton_iff.mpr (ElementaryPath.map_pair _ _ _)
    | _ + 2 => exact False.elim hp
  · intro hst
    have hmem : ElementaryPath.pair false true ∈ P₁.regularize.paths 1 :=
      ⟨rfl, ElementaryPath.isRegular_pair_iff.mpr (by decide)⟩
    have hreg := (hst 1 _ hmem).2
    rw [ElementaryPath.map_pair, ElementaryPath.isRegular_pair_iff] at hreg
    exact hreg rfl

end Papers.arxiv_2411_04572
