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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.RelIso.Basic
import Mathlib.Data.Fintype.Card

/-!
# Elementary Paths

Formalization of elementary `k`-paths on an arbitrary vertex type `V`, vertex deletion, initial
and terminal truncation, functorial vertex pushforward, order-homomorphism precomposition,
regularity, simpliciality, faces, and contiguous sub-paths under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_04572.ElementaryPath`: sequences of `k + 1` vertices on `V`, together with
  `singleton`, `pair`, `triple`, `deleteVertex`, `dropFirst`, `dropLast`, `map`, and
  `compOrderHom`.
- `Papers.arxiv_2411_04572.ElementaryPath.IsIrregular`,
  `Papers.arxiv_2411_04572.ElementaryPath.IsRegular`,
  `Papers.arxiv_2411_04572.ElementaryPath.IsSimplicial`: regularity and pairwise-distinctness
  predicates on elementary paths.
- `Papers.arxiv_2411_04572.ElementaryPath.IsFace`,
  `Papers.arxiv_2411_04572.ElementaryPath.IsIteratedDelete`,
  `Papers.arxiv_2411_04572.ElementaryPath.isFace_iff_isIteratedDelete`: faces of elementary
  paths and equivalence with iterated single-vertex deletion.
- `Papers.arxiv_2411_04572.ElementaryPath.IsSubpath`,
  `Papers.arxiv_2411_04572.ElementaryPath.IsIteratedTruncate`,
  `Papers.arxiv_2411_04572.ElementaryPath.isSubpath_iff_isIteratedTruncate`: contiguous
  sub-paths and equivalence with iterated endpoint truncation.
- `Papers.arxiv_2411_04572.example_elementaryPaths_bool`: concrete two-vertex benchmark
  separating regularity from simpliciality and faces from sub-paths.

## Source correspondence

- `arXiv:2411.04572v1`, Section 2.1 (`sec:path_comp`), elementary `k`-path definitions and
  two-vertex example.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

universe u v w

/-- An elementary `k`-path on a vertex type `V` is a sequence `(v₀, …, vₖ)` of `k + 1`
vertices. -/
structure ElementaryPath (V : Type u) (k : ℕ) : Type u where
  /-- The underlying vertex tuple `Fin (k + 1) → V`. -/
  vertex : Fin (k + 1) → V

/-- Coercion of an elementary `k`-path to its vertex indexing function `Fin (k + 1) → V`. -/
instance instCoeFunElementaryPath {V : Type u} {k : ℕ} :
    CoeFun (ElementaryPath V k) (fun _ ↦ Fin (k + 1) → V) :=
  ⟨ElementaryPath.vertex⟩

namespace ElementaryPath

section Basic

variable {V : Type u} {W : Type v} {U : Type w}

@[ext]
lemma ext {k : ℕ} {p q : ElementaryPath V k} (h : ∀ i : Fin (k + 1), p i = q i) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact funext h

@[simp]
lemma mk_apply {k : ℕ} (f : Fin (k + 1) → V) (i : Fin (k + 1)) :
    (⟨f⟩ : ElementaryPath V k) i = f i := rfl

/-- Canonical equivalence between `ElementaryPath V k` and `(Fin (k + 1) → V)`. -/
@[expose] def equivFun (V : Type u) (k : ℕ) : ElementaryPath V k ≃ (Fin (k + 1) → V) where
  toFun := vertex
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `ElementaryPath V k` inherited from `V`. -/
instance instDecidableEq [DecidableEq V] {k : ℕ} : DecidableEq (ElementaryPath V k) :=
  (equivFun V k).decidableEq

/-- Finiteness of `ElementaryPath V k` when `V` is finite. -/
instance instFintype [Fintype V] {k : ℕ} : Fintype (ElementaryPath V k) :=
  Fintype.ofEquiv (Fin (k + 1) → V) (equivFun V k).symm

/-- The singleton `0`-path `(v)` on `V`. -/
@[expose] def singleton (v : V) : ElementaryPath V 0 := ⟨fun _ ↦ v⟩

lemma singleton_def (v : V) : singleton v = ⟨fun _ ↦ v⟩ := rfl

@[simp, grind =]
lemma singleton_apply (v : V) (i : Fin 1) : singleton v i = v := rfl

@[simp]
lemma singleton_inj {u v : V} : singleton u = singleton v ↔ u = v :=
  ⟨fun h ↦ congrArg (fun p ↦ p 0) h, fun h ↦ h ▸ rfl⟩

lemma eq_singleton (p : ElementaryPath V 0) : p = singleton (p 0) := by
  ext i; exact congrArg p (Fin.eq_zero i)

/-- The elementary `1`-path `(u, v)` on `V`. -/
@[expose] def pair (u v : V) : ElementaryPath V 1 := ⟨Fin.cases u (fun _ ↦ v)⟩

lemma pair_def (u v : V) : pair u v = ⟨Fin.cases u (fun _ ↦ v)⟩ := rfl

@[simp, grind =]
lemma pair_zero (u v : V) : pair u v 0 = u := rfl

@[simp, grind =]
lemma pair_one (u v : V) : pair u v 1 = v := rfl

@[simp]
lemma pair_inj {u₁ v₁ u₂ v₂ : V} : pair u₁ v₁ = pair u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun p ↦ p 0) h, by simpa using congrArg (fun p ↦ p 1) h⟩,
    fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

lemma eq_pair (p : ElementaryPath V 1) : p = pair (p 0) (p 1) := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

/-- The elementary `2`-path `(u, v, w)` on `V`. -/
@[expose] def triple (u v w : V) : ElementaryPath V 2 := ⟨Fin.cases u (Fin.cases v (fun _ ↦ w))⟩

lemma triple_def (u v w : V) : triple u v w = ⟨Fin.cases u (Fin.cases v (fun _ ↦ w))⟩ := rfl

@[simp, grind =]
lemma triple_zero (u v w : V) : triple u v w 0 = u := rfl

@[simp, grind =]
lemma triple_one (u v w : V) : triple u v w 1 = v := rfl

@[simp, grind =]
lemma triple_two (u v w : V) : triple u v w 2 = w := rfl

lemma eq_triple (p : ElementaryPath V 2) : p = triple (p 0) (p 1) (p 2) := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

/-- The `k`-path `v₀ … v̂ᵢ … vₖ₊₁` obtained by deleting the `i`-th vertex. -/
@[expose] def deleteVertex {k : ℕ} (p : ElementaryPath V (k + 1)) (i : Fin (k + 2)) :
    ElementaryPath V k :=
  ⟨p ∘ i.succAbove⟩

lemma deleteVertex_def {k : ℕ} (p : ElementaryPath V (k + 1)) (i : Fin (k + 2)) :
    p.deleteVertex i = ⟨p ∘ i.succAbove⟩ := rfl

@[simp, grind =]
lemma deleteVertex_apply {k : ℕ} (p : ElementaryPath V (k + 1)) (i : Fin (k + 2))
    (j : Fin (k + 1)) : p.deleteVertex i j = p (i.succAbove j) := rfl

/-- Truncating the initial vertex `v₀` from an elementary `(k + 1)`-path. -/
@[expose] def dropFirst {k : ℕ} (p : ElementaryPath V (k + 1)) : ElementaryPath V k :=
  p.deleteVertex 0

lemma dropFirst_def {k : ℕ} (p : ElementaryPath V (k + 1)) : p.dropFirst = p.deleteVertex 0 := rfl

@[simp, grind =]
lemma dropFirst_apply {k : ℕ} (p : ElementaryPath V (k + 1)) (j : Fin (k + 1)) :
    p.dropFirst j = p j.succ := rfl

/-- Truncating the terminal vertex `vₖ₊₁` from an elementary `(k + 1)`-path. -/
@[expose] def dropLast {k : ℕ} (p : ElementaryPath V (k + 1)) : ElementaryPath V k :=
  p.deleteVertex (Fin.last (k + 1))

lemma dropLast_def {k : ℕ} (p : ElementaryPath V (k + 1)) :
    p.dropLast = p.deleteVertex (Fin.last (k + 1)) := rfl

@[simp, grind =]
lemma dropLast_apply {k : ℕ} (p : ElementaryPath V (k + 1)) (j : Fin (k + 1)) :
    p.dropLast j = p j.castSucc := by
  simp [dropLast_def]

/-- Pushforward `f(p) = f(v₀) … f(vₖ)` of an elementary `k`-path along `f : V → W`. -/
@[expose] def map (f : V → W) {k : ℕ} (p : ElementaryPath V k) : ElementaryPath W k := ⟨f ∘ p⟩

lemma map_def (f : V → W) {k : ℕ} (p : ElementaryPath V k) : p.map f = ⟨f ∘ p⟩ := rfl

@[simp, grind =]
lemma map_apply (f : V → W) {k : ℕ} (p : ElementaryPath V k) (i : Fin (k + 1)) :
    p.map f i = f (p i) := rfl

@[simp, grind =]
lemma map_id {k : ℕ} (p : ElementaryPath V k) : p.map id = p := by ext; rfl

@[simp, grind =]
lemma map_comp (g : W → U) (f : V → W) {k : ℕ} (p : ElementaryPath V k) :
    (p.map f).map g = p.map (g ∘ f) := rfl

@[simp, grind =]
lemma map_singleton (f : V → W) (v : V) : (singleton v).map f = singleton (f v) := rfl

@[simp, grind =]
lemma map_pair (f : V → W) (u v : V) : (pair u v).map f = pair (f u) (f v) := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

@[simp, grind =]
lemma map_triple (f : V → W) (u v w : V) :
    (triple u v w).map f = triple (f u) (f v) (f w) := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

@[simp, grind =]
lemma map_deleteVertex (f : V → W) {k : ℕ} (p : ElementaryPath V (k + 1)) (i : Fin (k + 2)) :
    (p.deleteVertex i).map f = (p.map f).deleteVertex i := rfl

@[simp, grind =]
lemma map_dropFirst (f : V → W) {k : ℕ} (p : ElementaryPath V (k + 1)) :
    p.dropFirst.map f = (p.map f).dropFirst := rfl

@[simp, grind =]
lemma map_dropLast (f : V → W) {k : ℕ} (p : ElementaryPath V (k + 1)) :
    p.dropLast.map f = (p.map f).dropLast := rfl

/-- Precomposition of an elementary `k`-path with an order homomorphism
`Fin (l + 1) →o Fin (k + 1)` (used for simplicial-set operators). -/
@[expose] def compOrderHom {l k : ℕ} (p : ElementaryPath V k) (α : Fin (l + 1) →o Fin (k + 1)) :
    ElementaryPath V l :=
  ⟨p ∘ α⟩

lemma compOrderHom_def {l k : ℕ} (p : ElementaryPath V k) (α : Fin (l + 1) →o Fin (k + 1)) :
    p.compOrderHom α = ⟨p ∘ α⟩ := rfl

@[simp, grind =]
lemma compOrderHom_apply {l k : ℕ} (p : ElementaryPath V k) (α : Fin (l + 1) →o Fin (k + 1))
    (i : Fin (l + 1)) : p.compOrderHom α i = p (α i) := rfl

@[simp, grind =]
lemma map_compOrderHom (f : V → W) {l k : ℕ} (p : ElementaryPath V k)
    (α : Fin (l + 1) →o Fin (k + 1)) :
    (p.compOrderHom α).map f = (p.map f).compOrderHom α := rfl

/-! ### Regularity, simpliciality, faces, and sub-paths -/

/-- An elementary `k`-path is irregular if two consecutive vertices coincide: `vᵢ = vᵢ₊₁`. -/
@[expose] def IsIrregular {k : ℕ} (p : ElementaryPath V k) : Prop :=
  ∃ (i : ℕ) (_ : i + 1 ≤ k), p ⟨i, by omega⟩ = p ⟨i + 1, by omega⟩

lemma isIrregular_iff {k : ℕ} {p : ElementaryPath V k} :
    p.IsIrregular ↔ ∃ (i : ℕ) (_ : i + 1 ≤ k), p ⟨i, by omega⟩ = p ⟨i + 1, by omega⟩ := Iff.rfl

lemma isIrregular_iff_exists_fin {k : ℕ} {p : ElementaryPath V k} :
    p.IsIrregular ↔ ∃ i : Fin k, p i.castSucc = p i.succ :=
  ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ ↦ ⟨i, hi, h⟩⟩

/-- An elementary `k`-path is regular if all consecutive vertices are distinct: `vᵢ ≠ vᵢ₊₁`. -/
@[expose] def IsRegular {k : ℕ} (p : ElementaryPath V k) : Prop :=
  ∀ (i : ℕ) (_ : i + 1 ≤ k), p ⟨i, by omega⟩ ≠ p ⟨i + 1, by omega⟩

lemma isRegular_iff {k : ℕ} {p : ElementaryPath V k} :
    p.IsRegular ↔ ∀ (i : ℕ) (_ : i + 1 ≤ k), p ⟨i, by omega⟩ ≠ p ⟨i + 1, by omega⟩ := Iff.rfl

lemma isRegular_iff_forall_fin {k : ℕ} {p : ElementaryPath V k} :
    p.IsRegular ↔ ∀ i : Fin k, p i.castSucc ≠ p i.succ :=
  ⟨fun h ⟨i, hi⟩ ↦ h i hi, fun h i hi ↦ h ⟨i, hi⟩⟩

@[simp]
lemma not_isRegular_iff_isIrregular {k : ℕ} {p : ElementaryPath V k} :
    ¬ p.IsRegular ↔ p.IsIrregular := by
  simp only [isRegular_iff, isIrregular_iff]
  push Not
  rfl

@[simp]
lemma not_isIrregular_iff_isRegular {k : ℕ} {p : ElementaryPath V k} :
    ¬ p.IsIrregular ↔ p.IsRegular := by
  rw [← not_isRegular_iff_isIrregular, Classical.not_not]

lemma isRegular_zero (p : ElementaryPath V 0) : p.IsRegular :=
  fun _ hi ↦ by omega

@[simp]
lemma isRegular_singleton (v : V) : (singleton v).IsRegular :=
  isRegular_zero _

@[simp]
lemma isRegular_pair_iff {u v : V} : (pair u v).IsRegular ↔ u ≠ v :=
  ⟨fun h ↦ by simpa using h 0 (by omega),
    fun huv i hi ↦ by
      obtain rfl : i = 0 := by omega
      change pair u v 0 ≠ pair u v 1
      simpa using huv⟩

@[simp]
lemma isIrregular_pair_iff {u v : V} : (pair u v).IsIrregular ↔ u = v := by
  rw [← not_isRegular_iff_isIrregular, isRegular_pair_iff, Classical.not_not]

lemma IsIrregular.map {k : ℕ} {p : ElementaryPath V k} (hp : p.IsIrregular) (f : V → W) :
    (p.map f).IsIrregular :=
  let ⟨i, hi, h⟩ := hp; ⟨i, hi, congrArg f h⟩

lemma IsRegular.of_map {f : V → W} {k : ℕ} {p : ElementaryPath V k} (hp : (p.map f).IsRegular) :
    p.IsRegular :=
  fun i hi h ↦ hp i hi (congrArg f h)

lemma IsRegular.map_of_injective {f : V → W} (hf : Function.Injective f) {k : ℕ}
    {p : ElementaryPath V k} (hp : p.IsRegular) : (p.map f).IsRegular :=
  fun i hi h ↦ hp i hi (hf h)

lemma IsRegular.dropFirst {k : ℕ} {p : ElementaryPath V (k + 1)} (hp : p.IsRegular) :
    p.dropFirst.IsRegular :=
  fun i hi ↦ hp (i + 1) (by omega)

lemma IsRegular.dropLast {k : ℕ} {p : ElementaryPath V (k + 1)} (hp : p.IsRegular) :
    p.dropLast.IsRegular :=
  fun i hi ↦ by simpa [dropLast_apply] using hp i (by omega)

/-- An elementary `k`-path is simplicial if all of its vertices are pairwise distinct. -/
@[expose] def IsSimplicial {k : ℕ} (p : ElementaryPath V k) : Prop :=
  Function.Injective p

lemma isSimplicial_iff {k : ℕ} {p : ElementaryPath V k} :
    p.IsSimplicial ↔ Function.Injective p := Iff.rfl

lemma IsSimplicial.isRegular {k : ℕ} {p : ElementaryPath V k} (hp : p.IsSimplicial) :
    p.IsRegular :=
  fun _ _ h ↦ by have := hp h; simp at this

@[simp]
lemma isSimplicial_singleton (v : V) : (singleton v).IsSimplicial :=
  fun i j _ ↦ (Fin.eq_zero i).trans (Fin.eq_zero j).symm

@[simp]
lemma isSimplicial_pair_iff {u v : V} : (pair u v).IsSimplicial ↔ u ≠ v := by
  refine ⟨fun h huv ↦ ?_, fun huv ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
  · exact absurd (@h 0 1 huv) (by decide)
  · match i, hi, j, hj with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 0, _, 1, _ => exact absurd hij huv
    | 1, _, 0, _ => exact absurd hij.symm huv

lemma IsSimplicial.deleteVertex {k : ℕ} {p : ElementaryPath V (k + 1)} (hp : p.IsSimplicial)
    (i : Fin (k + 2)) : (p.deleteVertex i).IsSimplicial :=
  hp.comp Fin.succAbove_right_injective

lemma IsSimplicial.compOrderEmbedding {l k : ℕ} {p : ElementaryPath V k} (hp : p.IsSimplicial)
    (α : Fin (l + 1) ↪o Fin (k + 1)) : (⟨p ∘ α⟩ : ElementaryPath V l).IsSimplicial :=
  hp.comp α.injective

/-- An elementary `l`-path `p'` is a face of a `k`-path `p` if `p'` is obtained by restricting `p`
along a strictly increasing index map `Fin (l + 1) ↪o Fin (k + 1)`. -/
@[expose] def IsFace {l k : ℕ} (p' : ElementaryPath V l) (p : ElementaryPath V k) : Prop :=
  ∃ α : Fin (l + 1) ↪o Fin (k + 1), p' = ⟨p ∘ α⟩

lemma isFace_iff {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V k} :
    p'.IsFace p ↔ ∃ α : Fin (l + 1) ↪o Fin (k + 1), p' = ⟨p ∘ α⟩ := Iff.rfl

@[refl]
lemma isFace_refl {k : ℕ} (p : ElementaryPath V k) : p.IsFace p :=
  ⟨RelEmbedding.refl _, rfl⟩

lemma IsFace.trans {m l k : ℕ} {p'' : ElementaryPath V m} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} (h₁ : p''.IsFace p') (h₂ : p'.IsFace p) : p''.IsFace p := by
  rcases h₁ with ⟨α, rfl⟩
  rcases h₂ with ⟨β, rfl⟩
  exact ⟨α.trans β, rfl⟩

lemma deleteVertex_isFace {k : ℕ} (p : ElementaryPath V (k + 1)) (i : Fin (k + 2)) :
    (p.deleteVertex i).IsFace p :=
  ⟨Fin.succAboveOrderEmb i, rfl⟩

/-- Inductive characterization of faces via iterated single-vertex deletions. -/
inductive IsIteratedDelete {V : Type u} :
    ∀ {l k : ℕ}, ElementaryPath V l → ElementaryPath V k → Prop
  /-- Zero vertex deletions yield the same path. -/
  | refl {k : ℕ} (p : ElementaryPath V k) : IsIteratedDelete p p
  /-- Deleting vertex `i` after an iterated deletion yields another iterated deletion. -/
  | deleteVertex {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V (k + 1)}
      (i : Fin (k + 2)) (h : IsIteratedDelete p' (p.deleteVertex i)) : IsIteratedDelete p' p

private lemma orderEmbedding_fin_eq_id {n : ℕ} (α : Fin n ↪o Fin n) : ∀ i : Fin n, α i = i := by
  have hle : ∀ (m : ℕ) (hm : m < n), m ≤ (α ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (α ⟨m, by omega⟩).1 < (α ⟨m + 1, hm⟩).1 :=
        α.strictMono (show (⟨m, by omega⟩ : Fin n) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
      have := ih (by omega)
      omega
  have hge : ∀ (d m : ℕ) (hm : m < n), m + d = n - 1 → (α ⟨m, hm⟩).1 + d ≤ n - 1 := by
    intro d
    induction d with
    | zero => intro m hm _; have := (α ⟨m, hm⟩).2; omega
    | succ d ih =>
      intro m hm hmd
      have hlt : (α ⟨m, hm⟩).1 < (α ⟨m + 1, by omega⟩).1 :=
        α.strictMono (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, by omega⟩ from Nat.lt_succ_self m)
      have := ih (m + 1) (by omega) (by omega)
      omega
  intro ⟨i, hi⟩
  apply Fin.ext
  change (α ⟨i, hi⟩).1 = i
  have h₁ := hle i hi
  have h₂ := hge (n - 1 - i) i hi (by omega)
  omega

/-- Equivalence of `IsFace` with iterated single-vertex deletion. -/
theorem isFace_iff_isIteratedDelete {l k : ℕ} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} : p'.IsFace p ↔ IsIteratedDelete p' p := by
  refine ⟨?_, fun h ↦ ?_⟩
  · revert p
    induction k with
    | zero =>
      rintro p ⟨α, hα⟩
      have hl : l + 1 ≤ 1 := by simpa using Fintype.card_le_of_injective α α.injective
      obtain rfl : l = 0 := by omega
      have hid := orderEmbedding_fin_eq_id α
      obtain rfl : p' = p := by ext i; simp [hα, hid i]
      exact .refl p'
    | succ k ih =>
      rintro p ⟨α, hα⟩
      have hl : l + 1 ≤ k + 2 := by simpa using Fintype.card_le_of_injective α α.injective
      rcases Nat.eq_or_lt_of_le hl with hlk | hlt
      · obtain rfl : l = k + 1 := by omega
        have hid := orderEmbedding_fin_eq_id α
        obtain rfl : p' = p := by ext i; simp [hα, hid i]
        exact .refl p'
      · classical
        have hcard : (Finset.univ.image α).card < (Finset.univ : Finset (Fin (k + 2))).card := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (l + 1)))) (f := α)
          simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
          omega
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hj' : ∀ x : Fin (l + 1), α x ≠ j := fun x hx ↦
          hj (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
        have hex : ∀ x : Fin (l + 1), ∃ y : Fin (k + 1), j.succAbove y = α x :=
          fun x ↦ Fin.exists_succAbove_eq (hj' x)
        choose g hg using hex
        have hmono : StrictMono g := fun a b hab ↦
          (Fin.succAboveOrderEmb j).lt_iff_lt.mp (by
            change j.succAbove (g a) < j.succAbove (g b)
            rw [hg a, hg b]
            exact α.strictMono hab)
        let β : Fin (l + 1) ↪o Fin (k + 1) := OrderEmbedding.ofStrictMono g hmono
        refine .deleteVertex j (ih ⟨β, ?_⟩)
        ext x
        simp [hα, β, hg x]
  · induction h with
    | refl q => exact isFace_refl q
    | deleteVertex i _ ih => exact ih.trans (deleteVertex_isFace _ i)

/-- An elementary `l`-path `p'` is a sub-path of a `k`-path `p` if `p'` occurs as a contiguous
slice `v_d … v_{d+l}` of `p`. -/
@[expose] def IsSubpath {l k : ℕ} (p' : ElementaryPath V l) (p : ElementaryPath V k) : Prop :=
  ∃ (d : ℕ) (hd : d + l ≤ k), ∀ i : Fin (l + 1), p' i = p ⟨d + i.1, by omega⟩

lemma isSubpath_iff {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V k} :
    p'.IsSubpath p ↔
      ∃ (d : ℕ) (hd : d + l ≤ k), ∀ i : Fin (l + 1), p' i = p ⟨d + i.1, by omega⟩ := Iff.rfl

@[refl]
lemma isSubpath_refl {k : ℕ} (p : ElementaryPath V k) : p.IsSubpath p :=
  ⟨0, by omega, fun i ↦ by simp⟩

lemma IsSubpath.trans {m l k : ℕ} {p'' : ElementaryPath V m} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} (h₁ : p''.IsSubpath p') (h₂ : p'.IsSubpath p) :
    p''.IsSubpath p := by
  rcases h₁ with ⟨d₁, hd₁, h₁⟩
  rcases h₂ with ⟨d₂, hd₂, h₂⟩
  refine ⟨d₂ + d₁, by omega, fun i ↦ ?_⟩
  rw [h₁ i, h₂ ⟨d₁ + i.1, by omega⟩]
  exact congrArg p (Fin.ext (by dsimp; omega))

lemma dropFirst_isSubpath {k : ℕ} (p : ElementaryPath V (k + 1)) : p.dropFirst.IsSubpath p :=
  ⟨1, by omega, fun i ↦ by
    rw [dropFirst_apply]
    exact congrArg p (Fin.ext (by simp; omega))⟩

lemma dropLast_isSubpath {k : ℕ} (p : ElementaryPath V (k + 1)) : p.dropLast.IsSubpath p :=
  ⟨0, by omega, fun i ↦ by
    rw [dropLast_apply]
    exact congrArg p (Fin.ext (by simp))⟩

lemma IsSubpath.isFace {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V k}
    (h : p'.IsSubpath p) : p'.IsFace p := by
  rcases h with ⟨d, hd, h⟩
  refine ⟨OrderEmbedding.ofStrictMono (fun i : Fin (l + 1) ↦ (⟨d + i.1, by omega⟩ : Fin (k + 1)))
    (fun a b hab ↦ ?_), ?_⟩
  · exact Nat.add_lt_add_left hab d
  · ext i; exact h i

/-- Inductive characterization of sub-paths via iterated initial/terminal truncations. -/
inductive IsIteratedTruncate {V : Type u} :
    ∀ {l k : ℕ}, ElementaryPath V l → ElementaryPath V k → Prop
  /-- Zero truncations yield the same path. -/
  | refl {k : ℕ} (p : ElementaryPath V k) : IsIteratedTruncate p p
  /-- Truncating the initial vertex after an iterated truncation. -/
  | dropFirst {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V (k + 1)}
      (h : IsIteratedTruncate p' p.dropFirst) : IsIteratedTruncate p' p
  /-- Truncating the terminal vertex after an iterated truncation. -/
  | dropLast {l k : ℕ} {p' : ElementaryPath V l} {p : ElementaryPath V (k + 1)}
      (h : IsIteratedTruncate p' p.dropLast) : IsIteratedTruncate p' p

/-- Equivalence of `IsSubpath` with iterated initial and terminal vertex truncations. -/
theorem isSubpath_iff_isIteratedTruncate {l k : ℕ} {p' : ElementaryPath V l}
    {p : ElementaryPath V k} : p'.IsSubpath p ↔ IsIteratedTruncate p' p := by
  refine ⟨?_, fun h ↦ ?_⟩
  · revert p
    induction k with
    | zero =>
      rintro p ⟨d, hd, hp⟩
      obtain rfl : l = 0 := by omega
      obtain rfl : d = 0 := by omega
      obtain rfl : p' = p := by
        ext i; rw [hp i]; exact congrArg p (Fin.ext (by simp))
      exact .refl p'
    | succ k ih =>
      rintro p ⟨d, hd, hp⟩
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · rcases Nat.eq_or_lt_of_le (show l ≤ k + 1 by omega) with rfl | hlt
        · obtain rfl : p' = p := by
            ext i; rw [hp i]; exact congrArg p (Fin.ext (by simp))
          exact .refl p'
        · refine .dropLast (ih ⟨0, by omega, fun i ↦ ?_⟩)
          rw [dropLast_apply, hp i]
          exact congrArg p (Fin.ext (by simp))
      · refine .dropFirst (ih ⟨d - 1, by omega, fun i ↦ ?_⟩)
        rw [hp i, dropFirst_apply]
        exact congrArg p (Fin.ext (by simp; omega))
  · induction h with
    | refl q => exact isSubpath_refl q
    | dropFirst _ ih => exact ih.trans (dropFirst_isSubpath _)
    | dropLast _ ih => exact ih.trans (dropLast_isSubpath _)

end Basic

end ElementaryPath

/-- Concrete benchmark on `Bool` (`false = a`, `true = b`): `p₁ = aab` is irregular and
non-simplicial, `p₂ = aba` is regular and non-simplicial, `p₃ = aa` is both a sub-path and a face
of `p₁`, and `p₃` is a face of `p₂` but not a sub-path of `p₂`. -/
theorem example_elementaryPaths_bool :
    let p₁ := ElementaryPath.triple false false true
    let p₂ := ElementaryPath.triple false true false
    let p₃ := ElementaryPath.pair false false
    p₁.IsIrregular ∧ ¬ p₁.IsSimplicial ∧
    p₂.IsRegular ∧ ¬ p₂.IsSimplicial ∧
    p₃.IsSubpath p₁ ∧ p₃.IsFace p₁ ∧
    p₃.IsFace p₂ ∧ ¬ p₃.IsSubpath p₂ := by
  dsimp only
  have hp₃₁ : (ElementaryPath.pair false false).IsSubpath
      (ElementaryPath.triple false false true) := by
    refine ⟨0, by omega, fun ⟨i, hi⟩ ↦ ?_⟩
    match i, hi with | 0, _ => rfl | 1, _ => rfl
  refine ⟨⟨0, by omega, rfl⟩, fun h ↦ ?_, ?_, fun h ↦ ?_, hp₃₁, hp₃₁.isFace, ?_, ?_⟩
  · exact absurd (@h 0 1 rfl) (by decide)
  · intro i hi
    match i with
    | 0 => simp
    | 1 => simp
    | n + 2 => omega
  · exact absurd (@h 0 2 rfl) (by decide)
  · refine ⟨Fin.succAboveOrderEmb 1, ?_⟩
    ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
  · rintro ⟨d, hd, h⟩
    have h0 := h 0
    have h1 := h 1
    match d with
    | 0 => simp at h1
    | 1 => simp at h0
    | d + 2 => omega

end Papers.arxiv_2411_04572
