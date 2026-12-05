module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv, "Nearly
   Orthogonal Sets over Finite Fields", arXiv:2402.08274, https://arxiv.org/abs/2402.08274.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Nearly Orthogonal Sets: Definitions, Ramsey Bounds, and Extremal Cardinality

This module formalizes the introductory definitions, elementary upper and lower bounds, and
finiteness / extremal-cardinality properties from Section 1 of Dror Chawin and Ishay Haviv,
*Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`). All proofs use only standard
Lean axioms.

## Main declarations

- `AreOrthogonalVec`, `IsSelfOrthogonalVec`, `IsNonSelfOrthogonalVec`,
  `instDecidableIsNonSelfOrthogonalVec`: orthogonality and self-orthogonality for `⬝ᵥ` on
  `Fin d → F`.
- `IsNearlyOrthogonalSet`, `IsNearlyOrthogonalFinset`, `IsBipartiteNearlyOrthogonalSet`,
  `IsBipartiteNearlyOrthogonalFinset`, `padZeroVec`: `k`-nearly orthogonal sets, bipartite
  analogues, monotonicity, zero-padding, injective ring-homomorphism transfer, and the
  bipartite-to-ordinary bridge.
- `nonOrthogonalityGraph`, `nearlyOrthogonalMaxCard`,
  `card_le_of_pairwise_orthogonal_nonSelfOrthogonal`, `nearlyOrthogonalMaxCard_lt_cliqueRamsey`,
  `cliqueRamsey_le_choose_add`, `nearlyOrthogonalMaxCard_lt_choose`,
  `IsNearlyOrthogonalSet.finite`, `IsNearlyOrthogonalSet.ncard_le_nearlyOrthogonalMaxCard`,
  `isNearlyOrthogonalFinset_standardBasis`, `nearlyOrthogonalMaxCard_one`,
  `mul_le_nearlyOrthogonalMaxCard_of_charZero`, `mul_le_nearlyOrthogonalMaxCard_real`:
  Ramsey upper bound, finiteness of `Set`-based sets, `k = 1` evaluation, and `k * d` lower bound.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 1:
orthogonality definitions, `k = 1` evaluation, Ramsey upper bound, `k * d`
lower bound, and bipartite nearly orthogonal sets (Section 1.1 &
Theorem 4.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Orthogonality, Self-Orthogonality, and Nearly Orthogonal Sets -/

section OrthogonalityDefs

/-- Two vectors `x, y : Fin d → F` are orthogonal when their standard dot product `x ⬝ᵥ y`
equals `0`. -/
def AreOrthogonalVec {d : ℕ} {F : Type*} [Semiring F] (x y : Fin d → F) : Prop :=
  x ⬝ᵥ y = 0

/-- Definitional unfolding of `AreOrthogonalVec`. -/
lemma areOrthogonalVec_def {d : ℕ} {F : Type*} [Semiring F] (x y : Fin d → F) :
    AreOrthogonalVec x y = (x ⬝ᵥ y = 0) := by rfl

/-- Characterization of `AreOrthogonalVec` via the dot product. -/
@[simp, grind =]
lemma areOrthogonalVec_iff {d : ℕ} {F : Type*} [Semiring F] (x y : Fin d → F) :
    AreOrthogonalVec x y ↔ x ⬝ᵥ y = 0 := by rfl

/-- Symmetry of orthogonality over a commutative semiring. -/
theorem AreOrthogonalVec.symm {d : ℕ} {F : Type*} [CommSemiring F] {x y : Fin d → F}
    (h : AreOrthogonalVec x y) : AreOrthogonalVec y x := by
  rwa [areOrthogonalVec_iff, dotProduct_comm]

/-- A vector `x : Fin d → F` is self-orthogonal when `x ⬝ᵥ x = 0`. -/
def IsSelfOrthogonalVec {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) : Prop :=
  x ⬝ᵥ x = 0

/-- Definitional unfolding of `IsSelfOrthogonalVec`. -/
lemma isSelfOrthogonalVec_def {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) :
    IsSelfOrthogonalVec x = (x ⬝ᵥ x = 0) := by rfl

/-- Characterization of `IsSelfOrthogonalVec` via the dot product. -/
@[simp, grind =]
lemma isSelfOrthogonalVec_iff {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) :
    IsSelfOrthogonalVec x ↔ x ⬝ᵥ x = 0 := by rfl

/-- A vector `x : Fin d → F` is non-self-orthogonal when `x ⬝ᵥ x ≠ 0`. -/
def IsNonSelfOrthogonalVec {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) : Prop :=
  x ⬝ᵥ x ≠ 0

/-- Definitional unfolding of `IsNonSelfOrthogonalVec`. -/
lemma isNonSelfOrthogonalVec_def {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) :
    IsNonSelfOrthogonalVec x = (x ⬝ᵥ x ≠ 0) := by rfl

/-- Characterization of `IsNonSelfOrthogonalVec` via the dot product. -/
@[simp, grind =]
lemma isNonSelfOrthogonalVec_iff {d : ℕ} {F : Type*} [Semiring F] (x : Fin d → F) :
    IsNonSelfOrthogonalVec x ↔ x ⬝ᵥ x ≠ 0 := by rfl

/-- Decidability of `IsNonSelfOrthogonalVec` over a semiring with decidable equality. -/
instance instDecidableIsNonSelfOrthogonalVec {d : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (v : Fin d → F) : Decidable (IsNonSelfOrthogonalVec v) :=
  decidable_of_iff _ (isNonSelfOrthogonalVec_iff v).symm

/-- Any non-self-orthogonal vector is nonzero. -/
theorem IsNonSelfOrthogonalVec.ne_zero {d : ℕ} {F : Type*} [Semiring F] {x : Fin d → F}
    (hx : IsNonSelfOrthogonalVec x) : x ≠ 0 := by
  intro h0
  apply hx
  rw [h0, zero_dotProduct]

/-- A set `G : Set (Fin d → F)` is `k`-nearly orthogonal if every vector in `G` is
non-self-orthogonal and every `(k + 1)`-element subset of `G` contains a pair of distinct
orthogonal vectors. -/
def IsNearlyOrthogonalSet {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) : Prop :=
  (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
    ∀ S : Finset (Fin d → F), (S : Set (Fin d → F)) ⊆ G → S.card = k + 1 →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ⬝ᵥ y = 0

/-- Definitional unfolding of `IsNearlyOrthogonalSet`. -/
lemma isNearlyOrthogonalSet_def {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) :
    IsNearlyOrthogonalSet k G =
      ((∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ S : Finset (Fin d → F), (S : Set (Fin d → F)) ⊆ G → S.card = k + 1 →
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ⬝ᵥ y = 0) := by rfl

/-- Characterization of `IsNearlyOrthogonalSet`. -/
@[simp, grind =]
lemma isNearlyOrthogonalSet_iff {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) :
    IsNearlyOrthogonalSet k G ↔
      (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ S : Finset (Fin d → F), (S : Set (Fin d → F)) ⊆ G → S.card = k + 1 →
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ⬝ᵥ y = 0 := by rfl

/-- Finset version of `IsNearlyOrthogonalSet`. -/
def IsNearlyOrthogonalFinset {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) : Prop :=
  IsNearlyOrthogonalSet k (G : Set (Fin d → F))

/-- Definitional unfolding of `IsNearlyOrthogonalFinset`. -/
lemma isNearlyOrthogonalFinset_def {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) :
    IsNearlyOrthogonalFinset k G = IsNearlyOrthogonalSet k (G : Set (Fin d → F)) := by rfl

/-- Characterization of `IsNearlyOrthogonalFinset`. -/
@[simp, grind =]
lemma isNearlyOrthogonalFinset_iff {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) :
    IsNearlyOrthogonalFinset k G ↔
      (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ S : Finset (Fin d → F), S ⊆ G → S.card = k + 1 →
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ⬝ᵥ y = 0 := by
  simp [IsNearlyOrthogonalFinset]

/-- Subset monotonicity of `IsNearlyOrthogonalSet`. -/
theorem IsNearlyOrthogonalSet.mono_set {d : ℕ} {F : Type*} [Semiring F] {k : ℕ}
    {G₁ G₂ : Set (Fin d → F)} (hsub : G₁ ⊆ G₂) (h : IsNearlyOrthogonalSet k G₂) :
    IsNearlyOrthogonalSet k G₁ :=
  ⟨fun x hx ↦ h.1 x (hsub hx), fun S hS hcard ↦ h.2 S (hS.trans hsub) hcard⟩

/-- Subset monotonicity of `IsNearlyOrthogonalFinset`. -/
theorem IsNearlyOrthogonalFinset.mono_finset {d : ℕ} {F : Type*} [Semiring F] {k : ℕ}
    {G₁ G₂ : Finset (Fin d → F)} (hsub : G₁ ⊆ G₂) (h : IsNearlyOrthogonalFinset k G₂) :
    IsNearlyOrthogonalFinset k G₁ :=
  IsNearlyOrthogonalSet.mono_set (Finset.coe_subset.mpr hsub) h

/-- Monotonicity of `IsNearlyOrthogonalSet` in the parameter `k`. -/
theorem IsNearlyOrthogonalSet.mono_k {d : ℕ} {F : Type*} [Semiring F] {k k' : ℕ}
    (hk : k ≤ k') {G : Set (Fin d → F)} (h : IsNearlyOrthogonalSet k G) :
    IsNearlyOrthogonalSet k' G := by
  refine ⟨h.1, fun S hS hcard ↦ ?_⟩
  obtain ⟨T, hTS, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := k + 1) (by rw [hcard]; omega)
  obtain ⟨x, hx, y, hy, hxy, hdot⟩ := h.2 T ((Finset.coe_subset.mpr hTS).trans hS) hTcard
  exact ⟨x, hTS hx, y, hTS hy, hxy, hdot⟩

/-- Monotonicity of `IsNearlyOrthogonalFinset` in the parameter `k`. -/
theorem IsNearlyOrthogonalFinset.mono_k {d : ℕ} {F : Type*} [Semiring F] {k k' : ℕ}
    (hk : k ≤ k') {G : Finset (Fin d → F)} (h : IsNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset k' G :=
  IsNearlyOrthogonalSet.mono_k hk h

/-- Zero-padding embedding from `Fin d → F` to `Fin d' → F` when `d ≤ d'`, appending zeros at
coordinates `≥ d`. -/
def padZeroVec {d d' : ℕ} {F : Type*} [Zero F] (_hle : d ≤ d') (v : Fin d → F) :
    Fin d' → F :=
  fun i ↦ if hi : i.1 < d then v ⟨i.1, hi⟩ else 0

/-- Definitional unfolding of `padZeroVec`. -/
lemma padZeroVec_def {d d' : ℕ} {F : Type*} [Zero F] (hle : d ≤ d') (v : Fin d → F) :
    padZeroVec hle v = fun i ↦ if hi : i.1 < d then v ⟨i.1, hi⟩ else 0 := by rfl

/-- Evaluation of `padZeroVec` on coordinates `< d` via `Fin.castLE`. -/
@[simp, grind =]
lemma padZeroVec_castLE {d d' : ℕ} {F : Type*} [Zero F] (hle : d ≤ d') (v : Fin d → F)
    (i : Fin d) : padZeroVec hle v (Fin.castLE hle i) = v i := by
  simp [padZeroVec, i.isLt]

/-- Evaluation of `padZeroVec` on coordinates `≥ d`. -/
@[simp, grind =]
lemma padZeroVec_of_ge {d d' : ℕ} {F : Type*} [Zero F] (hle : d ≤ d') (v : Fin d → F)
    {i : Fin d'} (hi : d ≤ i.1) : padZeroVec hle v i = 0 := by
  simp [padZeroVec, Nat.not_lt_of_ge hi]

/-- Injectivity of `padZeroVec hle`. -/
theorem padZeroVec_injective {d d' : ℕ} {F : Type*} [Zero F] (hle : d ≤ d') :
    Function.Injective (padZeroVec (F := F) hle) := by
  intro u v huv
  ext i
  have h := congrFun huv (Fin.castLE hle i)
  simpa using h

/-- `padZeroVec` preserves the standard dot product. -/
@[simp, grind =]
theorem dotProduct_padZeroVec {d d' : ℕ} {F : Type*} [Semiring F] (hle : d ≤ d')
    (u v : Fin d → F) :
    padZeroVec hle u ⬝ᵥ padZeroVec hle v = u ⬝ᵥ v := by
  classical
  simp only [dotProduct]
  have hsub : (∑ i : Fin d', padZeroVec hle u i * padZeroVec hle v i) =
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle), padZeroVec hle u i * padZeroVec hle v i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply,
      Fin.ext_iff, Fin.val_castLE] at hi
    have hge : d ≤ i.1 := by
      by_contra hlt
      exact hi ⟨⟨i.1, Nat.lt_of_not_ge hlt⟩, rfl⟩
    rw [padZeroVec_of_ge hle u hge, zero_mul]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma exists_preimage_finset_of_subset_map {α β : Type*} (emb : α ↪ β)
    {G : Finset α} {S : Finset β} (hS : S ⊆ G.map emb) :
    ∃ T : Finset α, T ⊆ G ∧ T.map emb = S ∧ T.card = S.card := by
  classical
  let T : Finset α := G.filter (fun v ↦ emb v ∈ S)
  have hmap : T.map emb = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, T]
    constructor
    · rintro ⟨v, ⟨_, hvS⟩, rfl⟩
      exact hvS
    · intro hx
      obtain ⟨v, hvG, hvx⟩ := Finset.mem_map.mp (hS hx)
      exact ⟨v, ⟨hvG, hvx ▸ hx⟩, hvx⟩
  exact ⟨T, Finset.filter_subset _ G, hmap, by rw [← hmap, Finset.card_map]⟩

private lemma IsNearlyOrthogonalFinset.map_of_dotProduct_zero_iff {d d' : ℕ} {F K : Type*}
    [Semiring F] [Semiring K] (emb : (Fin d → F) ↪ (Fin d' → K))
    (hdot : ∀ u v : Fin d → F, emb u ⬝ᵥ emb v = 0 ↔ u ⬝ᵥ v = 0)
    {k : ℕ} {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset k (G.map emb) := by
  rw [isNearlyOrthogonalFinset_iff] at hG ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    rw [isNonSelfOrthogonalVec_iff, ne_eq, hdot]
    exact hG.1 v hv
  · intro S hS hcard
    obtain ⟨T, hTsub, hTmap, hTcard⟩ := exists_preimage_finset_of_subset_map emb hS
    obtain ⟨u, hu, v, hv, huv, h0⟩ := hG.2 T hTsub (hTcard.trans hcard)
    have huS : emb u ∈ S := hTmap ▸ Finset.mem_map_of_mem emb hu
    have hvS : emb v ∈ S := hTmap ▸ Finset.mem_map_of_mem emb hv
    exact ⟨emb u, huS, emb v, hvS, emb.injective.ne huv, (hdot u v).mpr h0⟩

/-- Zero-padding preserves `IsNearlyOrthogonalFinset`. -/
theorem IsNearlyOrthogonalFinset.map_padZeroVec {d d' : ℕ} {F : Type*} [Semiring F]
    (hle : d ≤ d') {k : ℕ} {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset k
      (G.map ⟨padZeroVec hle, padZeroVec_injective hle⟩) :=
  hG.map_of_dotProduct_zero_iff ⟨padZeroVec hle, padZeroVec_injective hle⟩
    (fun u v ↦ by simp)

/-- Transfer of `IsNearlyOrthogonalFinset` along an injective ring homomorphism `f : F →+* K`. -/
theorem IsNearlyOrthogonalFinset.map_ringHom {d : ℕ} {F K : Type*} [Semiring F] [Semiring K]
    (f : F →+* K) (hf : Function.Injective f) {k : ℕ} {G : Finset (Fin d → F)}
    (hG : IsNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset k
      (G.map ⟨fun v ↦ f ∘ v, fun _ _ h ↦ funext fun i ↦ hf (congrFun h i)⟩) :=
  hG.map_of_dotProduct_zero_iff
    ⟨fun v ↦ f ∘ v, fun _ _ h ↦ funext fun i ↦ hf (congrFun h i)⟩
    (fun u v ↦ by
      change (f ∘ u) ⬝ᵥ (f ∘ v) = 0 ↔ u ⬝ᵥ v = 0
      rw [← RingHom.map_dotProduct]
      exact ⟨fun h0 ↦ hf (h0.trans f.map_zero.symm), fun h0 ↦ by rw [h0, f.map_zero]⟩)

/-- Bipartite `k`-nearly orthogonal sets: every vector in `G` is non-self-orthogonal and every
two `k`-element subsets `G₁, G₂ ⊆ G` contain an orthogonal pair `(v₁, v₂)` with `v₁ ∈ G₁` and
`v₂ ∈ G₂`. -/
def IsBipartiteNearlyOrthogonalSet {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) : Prop :=
  (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
    ∀ G₁ G₂ : Finset (Fin d → F), (G₁ : Set (Fin d → F)) ⊆ G →
      (G₂ : Set (Fin d → F)) ⊆ G → G₁.card = k → G₂.card = k →
      ∃ v₁ ∈ G₁, ∃ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ = 0

/-- Definitional unfolding of `IsBipartiteNearlyOrthogonalSet`. -/
lemma isBipartiteNearlyOrthogonalSet_def {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) :
    IsBipartiteNearlyOrthogonalSet k G =
      ((∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ G₁ G₂ : Finset (Fin d → F), (G₁ : Set (Fin d → F)) ⊆ G →
          (G₂ : Set (Fin d → F)) ⊆ G → G₁.card = k → G₂.card = k →
          ∃ v₁ ∈ G₁, ∃ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ = 0) := by rfl

/-- Characterization of `IsBipartiteNearlyOrthogonalSet`. -/
@[simp, grind =]
lemma isBipartiteNearlyOrthogonalSet_iff {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Set (Fin d → F)) :
    IsBipartiteNearlyOrthogonalSet k G ↔
      (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ G₁ G₂ : Finset (Fin d → F), (G₁ : Set (Fin d → F)) ⊆ G →
          (G₂ : Set (Fin d → F)) ⊆ G → G₁.card = k → G₂.card = k →
          ∃ v₁ ∈ G₁, ∃ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ = 0 := by rfl

/-- Finset version of `IsBipartiteNearlyOrthogonalSet`. -/
def IsBipartiteNearlyOrthogonalFinset {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) : Prop :=
  IsBipartiteNearlyOrthogonalSet k (G : Set (Fin d → F))

/-- Definitional unfolding of `IsBipartiteNearlyOrthogonalFinset`. -/
lemma isBipartiteNearlyOrthogonalFinset_def {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) :
    IsBipartiteNearlyOrthogonalFinset k G =
      IsBipartiteNearlyOrthogonalSet k (G : Set (Fin d → F)) := by rfl

/-- Characterization of `IsBipartiteNearlyOrthogonalFinset`. -/
@[simp, grind =]
lemma isBipartiteNearlyOrthogonalFinset_iff {d : ℕ} {F : Type*} [Semiring F] (k : ℕ)
    (G : Finset (Fin d → F)) :
    IsBipartiteNearlyOrthogonalFinset k G ↔
      (∀ x ∈ G, IsNonSelfOrthogonalVec x) ∧
        ∀ G₁ G₂ : Finset (Fin d → F), G₁ ⊆ G → G₂ ⊆ G → G₁.card = k → G₂.card = k →
          ∃ v₁ ∈ G₁, ∃ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ = 0 := by
  simp [IsBipartiteNearlyOrthogonalFinset]

private lemma IsBipartiteNearlyOrthogonalFinset.map_of_dotProduct_zero_iff {d d' : ℕ}
    {F K : Type*} [Semiring F] [Semiring K] (emb : (Fin d → F) ↪ (Fin d' → K))
    (hdot : ∀ u v : Fin d → F, emb u ⬝ᵥ emb v = 0 ↔ u ⬝ᵥ v = 0)
    {k : ℕ} {G : Finset (Fin d → F)} (hG : IsBipartiteNearlyOrthogonalFinset k G) :
    IsBipartiteNearlyOrthogonalFinset k (G.map emb) := by
  rw [isBipartiteNearlyOrthogonalFinset_iff] at hG ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    rw [isNonSelfOrthogonalVec_iff, ne_eq, hdot]
    exact hG.1 v hv
  · intro S₁ S₂ hS₁ hS₂ hc₁ hc₂
    obtain ⟨T₁, hT₁sub, hT₁map, hT₁card⟩ := exists_preimage_finset_of_subset_map emb hS₁
    obtain ⟨T₂, hT₂sub, hT₂map, hT₂card⟩ := exists_preimage_finset_of_subset_map emb hS₂
    obtain ⟨v₁, hv₁, v₂, hv₂, h0⟩ :=
      hG.2 T₁ T₂ hT₁sub hT₂sub (hT₁card.trans hc₁) (hT₂card.trans hc₂)
    exact ⟨emb v₁, hT₁map ▸ Finset.mem_map_of_mem emb hv₁,
      emb v₂, hT₂map ▸ Finset.mem_map_of_mem emb hv₂, (hdot v₁ v₂).mpr h0⟩

/-- Zero-padding preserves `IsBipartiteNearlyOrthogonalFinset`. -/
theorem IsBipartiteNearlyOrthogonalFinset.map_padZeroVec {d d' : ℕ} {F : Type*} [Semiring F]
    (hle : d ≤ d') {k : ℕ} {G : Finset (Fin d → F)}
    (hG : IsBipartiteNearlyOrthogonalFinset k G) :
    IsBipartiteNearlyOrthogonalFinset k
      (G.map ⟨padZeroVec hle, padZeroVec_injective hle⟩) :=
  hG.map_of_dotProduct_zero_iff ⟨padZeroVec hle, padZeroVec_injective hle⟩
    (fun u v ↦ by simp)

/-- Transfer of `IsBipartiteNearlyOrthogonalFinset` along an injective ring homomorphism
`f : F →+* K`. -/
theorem IsBipartiteNearlyOrthogonalFinset.map_ringHom {d : ℕ} {F K : Type*} [Semiring F]
    [Semiring K] (f : F →+* K) (hf : Function.Injective f) {k : ℕ} {G : Finset (Fin d → F)}
    (hG : IsBipartiteNearlyOrthogonalFinset k G) :
    IsBipartiteNearlyOrthogonalFinset k
      (G.map ⟨fun v ↦ f ∘ v, fun _ _ h ↦ funext fun i ↦ hf (congrFun h i)⟩) :=
  hG.map_of_dotProduct_zero_iff
    ⟨fun v ↦ f ∘ v, fun _ _ h ↦ funext fun i ↦ hf (congrFun h i)⟩
    (fun u v ↦ by
      change (f ∘ u) ⬝ᵥ (f ∘ v) = 0 ↔ u ⬝ᵥ v = 0
      rw [← RingHom.map_dotProduct]
      exact ⟨fun h0 ↦ hf (h0.trans f.map_zero.symm), fun h0 ↦ by rw [h0, f.map_zero]⟩)

/-- For `1 ≤ k`, every bipartite `k`-nearly orthogonal set is `(k - 1)`-nearly orthogonal. -/
theorem IsBipartiteNearlyOrthogonalSet.isNearlyOrthogonalSet_sub_one {d : ℕ} {F : Type*}
    [Semiring F] {k : ℕ} (hk : 1 ≤ k) {G : Set (Fin d → F)}
    (hG : IsBipartiteNearlyOrthogonalSet k G) :
    IsNearlyOrthogonalSet (k - 1) G := by
  refine ⟨hG.1, fun S hS hcard ↦ ?_⟩
  have hSk : S.card = k := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hdot⟩ := hG.2 S S hS hS hSk hSk
  refine ⟨v₁, hv₁, v₂, hv₂, ?_, hdot⟩
  intro heq
  subst heq
  exact hG.1 v₁ (hS hv₁) hdot

/-- Every bipartite `k`-nearly orthogonal set is `k`-nearly orthogonal. -/
theorem IsBipartiteNearlyOrthogonalSet.isNearlyOrthogonalSet {d : ℕ} {F : Type*} [Semiring F]
    {k : ℕ} {G : Set (Fin d → F)} (hG : IsBipartiteNearlyOrthogonalSet k G) :
    IsNearlyOrthogonalSet k G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨hG.1, fun S hS hcard ↦ ?_⟩
    obtain ⟨u₁, hu₁, -, -, -⟩ := hG.2 ∅ ∅ (by simp) (by simp) rfl rfl
    exact False.elim (Finset.notMem_empty u₁ hu₁)
  · exact (hG.isNearlyOrthogonalSet_sub_one hk).mono_k (Nat.sub_le k 1)

/-- For `1 ≤ k`, every bipartite `k`-nearly orthogonal finset is `(k - 1)`-nearly orthogonal. -/
theorem IsBipartiteNearlyOrthogonalFinset.isNearlyOrthogonalFinset_sub_one {d : ℕ} {F : Type*}
    [Semiring F] {k : ℕ} (hk : 1 ≤ k) {G : Finset (Fin d → F)}
    (hG : IsBipartiteNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset (k - 1) G :=
  IsBipartiteNearlyOrthogonalSet.isNearlyOrthogonalSet_sub_one hk hG

/-- Every bipartite `k`-nearly orthogonal finset is `k`-nearly orthogonal. -/
theorem IsBipartiteNearlyOrthogonalFinset.isNearlyOrthogonalFinset {d : ℕ} {F : Type*}
    [Semiring F] {k : ℕ} {G : Finset (Fin d → F)}
    (hG : IsBipartiteNearlyOrthogonalFinset k G) :
    IsNearlyOrthogonalFinset k G :=
  IsBipartiteNearlyOrthogonalSet.isNearlyOrthogonalSet hG

end OrthogonalityDefs

/-! ### 2. Linear Independence, Ramsey Upper Bound, and `α(d, k, F)` -/

section BoundsAndMaxCard

/-- Any finite set of pairwise orthogonal non-self-orthogonal vectors in `Fin d → F` over a field
`F` is linearly independent over `F`. -/
theorem linearIndependent_of_pairwise_orthogonal_nonSelfOrthogonal {d : ℕ} {F : Type*} [Field F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ⬝ᵥ y = 0) :
    LinearIndependent F (fun x : S ↦ (x : Fin d → F)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hdot : (∑ j : S, c j • (j : Fin d → F)) ⬝ᵥ (i : Fin d → F) = 0 := by
    rw [hc, zero_dotProduct]
  have hsum : (∑ j : S, c j • (j : Fin d → F)) ⬝ᵥ (i : Fin d → F) =
      c i * ((i : Fin d → F) ⬝ᵥ i) := by
    rw [sum_dotProduct]
    rw [Finset.sum_eq_single (a := i) (f := fun j : S ↦ (c j • (j : Fin d → F)) ⬝ᵥ (i : Fin d → F))
      (fun j _ hji ↦ by
        rw [smul_dotProduct, smul_eq_mul,
          horth j.1 j.2 i.1 i.2 (Subtype.coe_ne_coe.mpr hji), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [smul_dotProduct, smul_eq_mul]
  rw [hsum, mul_eq_zero] at hdot
  exact hdot.resolve_right (hns i.1 i.2)

/-- Any finite set of pairwise orthogonal non-self-orthogonal vectors in `Fin d → F` over a field
`F` has cardinality at most `d`. -/
theorem card_le_of_pairwise_orthogonal_nonSelfOrthogonal {d : ℕ} {F : Type*} [Field F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ⬝ᵥ y = 0) :
    S.card ≤ d := by
  have hli := linearIndependent_of_pairwise_orthogonal_nonSelfOrthogonal hns horth
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun F] using hle

/-- The non-orthogonality simple graph on a finite set `G : Finset (Fin d → F)`: two distinct
vertices `u, v : G` are adjacent iff `u.1 ⬝ᵥ v.1 ≠ 0` and `v.1 ⬝ᵥ u.1 ≠ 0` (which reduces to
`u.1 ⬝ᵥ v.1 ≠ 0` over any `CommSemiring F`). -/
def nonOrthogonalityGraph {d : ℕ} {F : Type*} [Semiring F] (G : Finset (Fin d → F)) :
    SimpleGraph G where
  Adj u v := u ≠ v ∧ u.1 ⬝ᵥ v.1 ≠ 0 ∧ v.1 ⬝ᵥ u.1 ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `nonOrthogonalityGraph` over a commutative semiring. -/
@[simp, grind =]
lemma nonOrthogonalityGraph_adj {d : ℕ} {F : Type*} [CommSemiring F] (G : Finset (Fin d → F))
    (u v : G) :
    (nonOrthogonalityGraph G).Adj u v ↔ u ≠ v ∧ u.1 ⬝ᵥ v.1 ≠ 0 := by
  simp only [nonOrthogonalityGraph, dotProduct_comm u.1 v.1]
  tauto

/-- Every `IsNearlyOrthogonalFinset k G` over a field `F` has no `(d + 1)`-independent set and
no `(k + 1)`-clique in `nonOrthogonalityGraph G`. -/
theorem isNearlyOrthogonalFinset_cliqueFree {d k : ℕ} {F : Type*} [Field F]
    {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    (nonOrthogonalityGraph G)ᶜ.CliqueFree (d + 1) ∧
      (nonOrthogonalityGraph G).CliqueFree (k + 1) := by
  rw [isNearlyOrthogonalFinset_iff] at hG
  refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · let S : Finset (Fin d → F) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSsub : S ⊆ G := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
    have hSle : S.card ≤ d := card_le_of_pairwise_orthogonal_nonSelfOrthogonal
      (fun x hx ↦ hG.1 x (hSsub hx)) fun x hx y hy hxy ↦ by
        obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hy
        have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
        have hadj := (SimpleGraph.compl_adj _ _ _).mp (hT.isClique huT hvT huv)
        rw [nonOrthogonalityGraph_adj] at hadj
        by_contra hne
        exact hadj.2 ⟨huv, hne⟩
    have hScard : S.card = d + 1 := by rw [Finset.card_map, hT.card_eq]
    omega
  · let S : Finset (Fin d → F) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSsub : S ⊆ G := fun x hx ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
    obtain ⟨x, hxS, y, hyS, hxy, hdot⟩ := hG.2 S hSsub (by rw [Finset.card_map, hT.card_eq])
    obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hxS
    obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hyS
    have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
    exact ((nonOrthogonalityGraph_adj G u v).mp (hT.isClique huT hvT huv)).2 hdot

/-- Ramsey upper bound for any finite `k`-nearly orthogonal set `G : Finset (Fin d → F)` over a
field `F`: `G.card < SimpleGraph.cliqueRamsey (d + 1) (k + 1)`. -/
theorem card_lt_cliqueRamsey_of_isNearlyOrthogonalFinset {d k : ℕ} {F : Type*} [Field F]
    {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    G.card < SimpleGraph.cliqueRamsey (d + 1) (k + 1) := by
  classical
  have ⟨hindep, hclique⟩ := isNearlyOrthogonalFinset_cliqueFree hG
  rw [SimpleGraph.lt_cliqueRamsey_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph G).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin (d + 1))) (⊤ : SimpleGraph (Fin (k + 1))) := by
    let e : Fin G.card ≃ G := (finCongr (Fintype.card_coe G).symm).trans (Fintype.equivFin G).symm
    exact (SimpleGraph.Iso.completeGraph e).isContained.isEdgeRamsey₂ hR
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp hR'
      (nonOrthogonalityGraph G).toTopEdgeLabeling with h0 | h1
  · rw [SimpleGraph.toTopEdgeLabeling_labelGraph_compl,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h0
    exact h0 hindep
  · rw [SimpleGraph.toTopEdgeLabeling_labelGraph,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
    exact h1 hclique

/-- The Erdős–Szekeres binomial upper bound written with `k` in the denominator:
`SimpleGraph.cliqueRamsey (d + 1) (k + 1) ≤ (d + k).choose k`. -/
theorem cliqueRamsey_le_choose_add (d k : ℕ) :
    SimpleGraph.cliqueRamsey (d + 1) (k + 1) ≤ (d + k).choose k := by
  have hle := SimpleGraph.cliqueRamsey_le_choose (s := d + 1) (t := k + 1)
    (Nat.succ_pos d) (Nat.succ_pos k)
  have hsum : d + 1 + (k + 1) - 2 = d + k := by omega
  have hsub : d + 1 - 1 = d := Nat.succ_sub_one d
  rw [hsum, hsub, ← Nat.choose_symm (Nat.le_add_right d k),
    Nat.add_sub_cancel_left d k] at hle
  exact hle

/-- Binomial upper bound for any finite `k`-nearly orthogonal set `G : Finset (Fin d → F)` over a
field `F`: `G.card < (d + k).choose k`. -/
theorem card_lt_choose_of_isNearlyOrthogonalFinset {d k : ℕ} {F : Type*} [Field F]
    {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    G.card < (d + k).choose k :=
  lt_of_lt_of_le (card_lt_cliqueRamsey_of_isNearlyOrthogonalFinset hG)
    (cliqueRamsey_le_choose_add d k)

/-- The maximum cardinality `α(d, k, F)` of a finite `k`-nearly orthogonal subset of
`Fin d → F`. -/
noncomputable def nearlyOrthogonalMaxCard (F : Type*) [Field F] (d k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ G : Finset (Fin d → F), IsNearlyOrthogonalFinset k G ∧ G.card = n}

/-- Definitional unfolding of `nearlyOrthogonalMaxCard`. -/
lemma nearlyOrthogonalMaxCard_def (F : Type*) [Field F] (d k : ℕ) :
    nearlyOrthogonalMaxCard F d k =
      sSup {n : ℕ | ∃ G : Finset (Fin d → F), IsNearlyOrthogonalFinset k G ∧ G.card = n} := by
  rfl

/-- The set of cardinalities of finite `k`-nearly orthogonal sets in `Fin d → F` is bounded above
by `(d + k).choose k`. -/
theorem bddAbove_nearlyOrthogonalMaxCard_set (F : Type*) [Field F] (d k : ℕ) :
    BddAbove {n : ℕ | ∃ G : Finset (Fin d → F), IsNearlyOrthogonalFinset k G ∧ G.card = n} := by
  refine ⟨(d + k).choose k, ?_⟩
  rintro n ⟨G, hG, rfl⟩
  exact (card_lt_choose_of_isNearlyOrthogonalFinset hG).le

/-- Any finite `k`-nearly orthogonal set `G : Finset (Fin d → F)` has cardinality at most
`nearlyOrthogonalMaxCard F d k`. -/
theorem le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset {d k : ℕ} {F : Type*} [Field F]
    {G : Finset (Fin d → F)} (hG : IsNearlyOrthogonalFinset k G) :
    G.card ≤ nearlyOrthogonalMaxCard F d k :=
  le_csSup (bddAbove_nearlyOrthogonalMaxCard_set F d k) ⟨G, hG, rfl⟩

/-- Every `nearlyOrthogonalMaxCard F d k` is attained by a finite `k`-nearly orthogonal set
`G : Finset (Fin d → F)`. -/
theorem exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard (F : Type*) [Field F]
    (d k : ℕ) :
    ∃ G : Finset (Fin d → F),
      IsNearlyOrthogonalFinset k G ∧ G.card = nearlyOrthogonalMaxCard F d k := by
  have hempty : IsNearlyOrthogonalFinset k (∅ : Finset (Fin d → F)) := by
    rw [isNearlyOrthogonalFinset_iff]
    refine ⟨fun x hx ↦ False.elim (Finset.notMem_empty x hx), fun S hS hcard ↦ ?_⟩
    rw [Finset.subset_empty.mp hS, Finset.card_empty] at hcard
    exact absurd hcard (Nat.succ_ne_zero k).symm
  have hne : {n : ℕ | ∃ G : Finset (Fin d → F),
      IsNearlyOrthogonalFinset k G ∧ G.card = n}.Nonempty :=
    ⟨0, ∅, hempty, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_nearlyOrthogonalMaxCard_set F d k)

/-- Every `k`-nearly orthogonal set `G : Set (Fin d → F)` over a field `F` is finite, since
every finite subset of `G` has cardinality strictly below `(d + k).choose k`. -/
theorem IsNearlyOrthogonalSet.finite {d k : ℕ} {F : Type*} [Field F] {G : Set (Fin d → F)}
    (hG : IsNearlyOrthogonalSet k G) : G.Finite := by
  by_contra hinf
  obtain ⟨S, hSG, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf ((d + k).choose k)
  have hS : IsNearlyOrthogonalFinset k S := hG.mono_set hSG
  have hlt := card_lt_choose_of_isNearlyOrthogonalFinset hS
  omega

/-- Every `k`-nearly orthogonal set `G : Set (Fin d → F)` over a field `F` has cardinality at
most `nearlyOrthogonalMaxCard F d k`, showing that the `Set`-based definition has the same finite
maximum as `nearlyOrthogonalMaxCard`. -/
theorem IsNearlyOrthogonalSet.ncard_le_nearlyOrthogonalMaxCard {d k : ℕ} {F : Type*} [Field F]
    {G : Set (Fin d → F)} (hG : IsNearlyOrthogonalSet k G) :
    G.ncard ≤ nearlyOrthogonalMaxCard F d k := by
  have hfin : G.Finite := hG.finite
  rw [Set.ncard_eq_toFinset_card G hfin]
  have hto : IsNearlyOrthogonalFinset k hfin.toFinset := by
    rw [isNearlyOrthogonalFinset_def, Set.Finite.coe_toFinset]
    exact hG
  exact le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hto

/-- Monotonicity of `nearlyOrthogonalMaxCard F d k` in the dimension `d`. -/
theorem nearlyOrthogonalMaxCard_mono_left (F : Type*) [Field F] {d d' : ℕ} (hle : d ≤ d')
    (k : ℕ) : nearlyOrthogonalMaxCard F d k ≤ nearlyOrthogonalMaxCard F d' k := by
  obtain ⟨G, hG, hcard⟩ := exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard F d k
  rw [← hcard]
  have hG' := hG.map_padZeroVec hle
  have hle' := le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hG'
  simpa [Finset.card_map] using hle'

/-- Monotonicity of `nearlyOrthogonalMaxCard F d k` in the parameter `k`. -/
theorem nearlyOrthogonalMaxCard_mono_right (F : Type*) [Field F] (d : ℕ) {k k' : ℕ}
    (hk : k ≤ k') : nearlyOrthogonalMaxCard F d k ≤ nearlyOrthogonalMaxCard F d k' := by
  obtain ⟨G, hG, hcard⟩ := exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard F d k
  rw [← hcard]
  exact le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset (hG.mono_k hk)

/-- Field-homomorphism monotonicity: for any ring homomorphism `f : F →+* K` between fields,
`nearlyOrthogonalMaxCard F d k ≤ nearlyOrthogonalMaxCard K d k`. -/
theorem nearlyOrthogonalMaxCard_le_of_ringHom {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (d k : ℕ) : nearlyOrthogonalMaxCard F d k ≤ nearlyOrthogonalMaxCard K d k := by
  obtain ⟨G, hG, hcard⟩ := exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard F d k
  rw [← hcard]
  have hG' := hG.map_ringHom f f.injective
  have hle := le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hG'
  simpa [Finset.card_map] using hle

/-- Prime-field lower bound: if a field `F` has prime characteristic `p`, then
`nearlyOrthogonalMaxCard (ZMod p) d k ≤ nearlyOrthogonalMaxCard F d k`. -/
theorem nearlyOrthogonalMaxCard_zmod_le_of_charP {p : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] (d k : ℕ) :
    nearlyOrthogonalMaxCard (ZMod p) d k ≤ nearlyOrthogonalMaxCard F d k :=
  nearlyOrthogonalMaxCard_le_of_ringHom (ZMod.castHom (dvd_refl p) F) d k

/-- Ramsey upper bound on `α(d, k, F)`:
`nearlyOrthogonalMaxCard F d k < SimpleGraph.cliqueRamsey (d + 1) (k + 1)`. -/
theorem nearlyOrthogonalMaxCard_lt_cliqueRamsey (F : Type*) [Field F] (d k : ℕ) :
    nearlyOrthogonalMaxCard F d k < SimpleGraph.cliqueRamsey (d + 1) (k + 1) := by
  obtain ⟨G, hG, hcard⟩ := exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard F d k
  rw [← hcard]
  exact card_lt_cliqueRamsey_of_isNearlyOrthogonalFinset hG

/-- Binomial upper bound on `α(d, k, F)`: `nearlyOrthogonalMaxCard F d k < (d + k).choose k`. -/
theorem nearlyOrthogonalMaxCard_lt_choose (F : Type*) [Field F] (d k : ℕ) :
    nearlyOrthogonalMaxCard F d k < (d + k).choose k :=
  lt_of_lt_of_le (nearlyOrthogonalMaxCard_lt_cliqueRamsey F d k)
    (cliqueRamsey_le_choose_add d k)

/-- The standard basis vectors in `Fin d → F` over any nontrivial semiring `F` form a `1`-nearly
orthogonal finset of cardinality `d`, providing a concrete non-vacuity witness. -/
theorem isNearlyOrthogonalFinset_standardBasis (F : Type*) [Semiring F] [Nontrivial F] (d : ℕ) :
    ∃ G : Finset (Fin d → F), IsNearlyOrthogonalFinset 1 G ∧ G.card = d := by
  classical
  let e : Fin d ↪ (Fin d → F) :=
    ⟨fun i ↦ Pi.single i (1 : F), fun i j hij ↦ by
      by_contra hne
      have h := congrFun hij i
      simp [Pi.single_eq_same, Pi.single_eq_of_ne' (Ne.symm hne)] at h⟩
  refine ⟨Finset.univ.map e, (isNearlyOrthogonalFinset_iff 1 _).mpr ⟨?_, ?_⟩, by simp⟩
  · rintro _ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    rw [isNonSelfOrthogonalVec_iff]
    change Pi.single i (1 : F) ⬝ᵥ Pi.single i (1 : F) ≠ 0
    rw [single_dotProduct, Pi.single_eq_same, mul_one]
    exact one_ne_zero
  · intro S hS hcard
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (hS (Finset.mem_insert_self x {y}))
    obtain ⟨j, -, rfl⟩ :=
      Finset.mem_map.mp (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
    refine ⟨e i, Finset.mem_insert_self _ _,
      e j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hxy, ?_⟩
    change Pi.single i (1 : F) ⬝ᵥ Pi.single j (1 : F) = 0
    rw [single_dotProduct, Pi.single_eq_of_ne' (Ne.symm hij), mul_zero]

/-- Concrete non-vacuity witness on `Fin 2 → ZMod 2`: there exists a `1`-nearly orthogonal finset
of cardinality `2`. -/
theorem exists_isNearlyOrthogonalFinset_zmod_two :
    ∃ G : Finset (Fin 2 → ZMod 2), IsNearlyOrthogonalFinset 1 G ∧ G.card = 2 :=
  isNearlyOrthogonalFinset_standardBasis (ZMod 2) 2

/-- Exact evaluation at `k = 1`: `nearlyOrthogonalMaxCard F d 1 = d` for every field `F` and
every dimension `d : ℕ`. -/
theorem nearlyOrthogonalMaxCard_one (F : Type*) [Field F] (d : ℕ) :
    nearlyOrthogonalMaxCard F d 1 = d := by
  classical
  apply le_antisymm
  · obtain ⟨G, hG, hcard⟩ := exists_isNearlyOrthogonalFinset_card_eq_nearlyOrthogonalMaxCard F d 1
    rw [← hcard]
    rw [isNearlyOrthogonalFinset_iff] at hG
    refine card_le_of_pairwise_orthogonal_nonSelfOrthogonal hG.1 fun x hx y hy hxy ↦ ?_
    obtain ⟨u, hu, v, hv, huv, hdot⟩ :=
      hG.2 {x, y} (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
        (Finset.card_pair hxy)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hdot
    · rwa [dotProduct_comm]
    · exact absurd rfl huv
  · obtain ⟨B, hB, hcard⟩ := isNearlyOrthogonalFinset_standardBasis F d
    exact hcard.ge.trans (le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hB)

/-- Lower bound `k * d ≤ nearlyOrthogonalMaxCard F d k` over any field `F` of characteristic
zero, constructed from `k` disjoint scaled copies of the standard basis. -/
theorem mul_le_nearlyOrthogonalMaxCard_of_charZero (F : Type*) [Field F] [CharZero F]
    (d k : ℕ) : k * d ≤ nearlyOrthogonalMaxCard F d k := by
  classical
  let f : Fin k × Fin d → (Fin d → F) := fun p ↦ ((p.1.1 + 1 : ℕ) : F) • Pi.single p.2 (1 : F)
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have h : ((j₁.1 : F) + 1) = 0 := by
        simpa [f, Pi.single_eq_same, Pi.single_eq_of_ne' (Ne.symm hne)] using congrFun heq i₁
      exact Nat.cast_add_one_ne_zero j₁.1 h
    subst hi
    have hj : ((j₁.1 + 1 : ℕ) : F) = ((j₂.1 + 1 : ℕ) : F) := by
      simpa [f] using congrFun heq i₁
    exact Prod.ext (Fin.ext (Nat.succ.inj (Nat.cast_injective hj))) rfl
  let emb : (Fin k × Fin d) ↪ (Fin d → F) := ⟨f, hf_inj⟩
  let G : Finset (Fin d → F) := Finset.univ.map emb
  have hG : IsNearlyOrthogonalFinset k G := by
    rw [isNearlyOrthogonalFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_map.mp hx
      have hne : ((j.1 + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)
      simpa [isNonSelfOrthogonalVec_iff, emb, f, smul_dotProduct, dotProduct_smul,
        single_dotProduct] using mul_ne_zero hne hne
    · intro S hS hcard
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        rw [hx] at hS
        obtain ⟨⟨j, _⟩, -, _⟩ := Finset.mem_map.mp (hS (Finset.mem_singleton_self x))
        exact Fin.elim0 j
      · let label : (Fin d → F) → Fin k := fun v ↦
          if hv : ∃ p : Fin k × Fin d, emb p = v then hv.choose.1 else ⟨0, hk⟩
        have hlt : (Finset.univ : Finset (Fin k)).card * 1 < S.card := by
          rw [Finset.card_univ, Fintype.card_fin, mul_one, hcard]; exact Nat.lt_succ_self k
        obtain ⟨j, -, hjcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (f := label) (fun _ _ ↦ Finset.mem_univ _) hlt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hjcard
        have hxf := Finset.mem_filter.mp hx
        have hyf := Finset.mem_filter.mp hy
        obtain ⟨px, -, hpx⟩ := Finset.mem_map.mp (hS hxf.1)
        obtain ⟨py, -, hpy⟩ := Finset.mem_map.mp (hS hyf.1)
        have hlab : ∀ p v, emb p = v → label v = p.1 := fun p v hpv ↦ by
          dsimp only [label]
          split_ifs with hv
          · exact congrArg Prod.fst (hf_inj (hv.choose_spec.trans hpv.symm))
          · exact absurd ⟨p, hpv⟩ hv
        have hcoord : px.2 ≠ py.2 := fun heq ↦ hxy <| by
          rw [← hpx, ← hpy]
          exact congrArg emb (Prod.ext
            (((hlab px x hpx).symm.trans hxf.2).trans ((hlab py y hpy).symm.trans hyf.2).symm) heq)
        refine ⟨x, hxf.1, y, hyf.1, hxy, ?_⟩
        rw [← hpx, ← hpy]
        simp [emb, f, dotProduct_smul, Pi.single_eq_of_ne hcoord.symm]
  simpa [G, Fintype.card_prod, Fintype.card_fin] using
    le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hG

/-- Real specialization of the `k * d` lower bound: `k * d ≤ nearlyOrthogonalMaxCard ℝ d k`. -/
theorem mul_le_nearlyOrthogonalMaxCard_real (d k : ℕ) :
    k * d ≤ nearlyOrthogonalMaxCard ℝ d k :=
  mul_le_nearlyOrthogonalMaxCard_of_charZero ℝ d k

end BoundsAndMaxCard

end Papers.arxiv_2402_08274
