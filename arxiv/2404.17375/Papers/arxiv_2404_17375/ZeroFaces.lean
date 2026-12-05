module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17375.AppendixA
public import Papers.arxiv_2404_17375.Cones

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Normalized Zero Set $T_a(X^0)$, Maximal Compatibility Covers, and Faces

This module formalizes the normalized zero set $T_a(X^0)$, its Kostyukova–Tchemisova finite
polyhedral decomposition and vertex set, zero-compatibility cliques, maximal cover conditions
a)–c), and Proposition 3.1 from Section 3 of O. I. Kostyukova, *Properties of the complementarity
set for the cone of copositive matrices* (`arXiv:2404.17375v1`), working over arbitrary finite
index types `P` (`[Fintype P]`) without requiring decidable equality in `P`-indexed public
signatures:

1. **Normalized zero set $T_a(X^0)$, polyhedral decomposition, and vertices**: `normZeroSet X₀`,
   interior characterization `normZeroSet_eq_empty_iff_mem_interior`, Kostyukova–Tchemisova finite
   polyhedral decomposition `normZeroSet_eq_iUnion_normZeroCell`, finiteness and convex-hull
   generation of the vertex set `zeroVertexSet X₀` (`zeroVertices X₀`), vertex indexings
   `IsZeroVertexIndexing`, and the zero annihilator sets `zeroAnnihilator X₀ v`.
2. **Zero-compatibility cliques, maximal covers, and face decomposition of $T_a(X^0)$**: symmetry
   and reflexivity of `ZeroCompatible`, cover conditions `IsZeroCover` and maximal-cardinality
   covers `IsMaximalZeroCover`, exact characterization via maximal compatibility cliques
   `isMaximalZeroCover_iff_maximalCliques`, canonical `ℕ`-indexed existence
   `exists_maximalZeroCover_nat`, and union decomposition `normZeroSet_eq_biUnion_normZeroFace`.

## Main declarations

- `Papers.arxiv_2404_17375.normZeroSet`,
  `Papers.arxiv_2404_17375.normZeroSet_eq_empty_iff_mem_interior`,
  `Papers.arxiv_2404_17375.normZeroCell`,
  `Papers.arxiv_2404_17375.normZeroSet_eq_iUnion_normZeroCell`,
  `Papers.arxiv_2404_17375.zeroVertexSet`, `Papers.arxiv_2404_17375.zeroVertices`,
  `Papers.arxiv_2404_17375.IsZeroVertexIndexing`, `Papers.arxiv_2404_17375.zeroAnnihilator`.
- `Papers.arxiv_2404_17375.ZeroCompatible`, `Papers.arxiv_2404_17375.IsZeroClique`,
  `Papers.arxiv_2404_17375.IsMaximalZeroClique`, `Papers.arxiv_2404_17375.IsZeroCover`,
  `Papers.arxiv_2404_17375.IsMaximalZeroCover`,
  `Papers.arxiv_2404_17375.isMaximalZeroCover_iff_maximalCliques`,
  `Papers.arxiv_2404_17375.exists_maximalZeroCover_nat`,
  `Papers.arxiv_2404_17375.normZeroFace`,
  `Papers.arxiv_2404_17375.normZeroSet_eq_biUnion_normZeroFace`.

## Source correspondence

`Complement.tex`, Section 3 (`\label{S-3}`, lines 259–285):
- Normalized zero set $T_a(X^0)$, finite polyhedral union, vertices $\tau(j)$, and sets $M(j)$
  (`\label{def-M(j)}`, lines 260–268): `normZeroSet`, `normZeroSet_eq_iUnion_normZeroCell`,
  `zeroVertexSet`, `zeroVertices`, `IsZeroVertexIndexing`, `zeroAnnihilator`.
- Maximal cover $\{J(s) : s \in S\}$ satisfying conditions a)–c) and Proposition 3.1
  (`\label{P1}`, lines 269–284): `IsZeroCover`, `IsMaximalZeroCover`,
  `isMaximalZeroCover_iff_maximalCliques`, `exists_maximalZeroCover_nat`, `normZeroFace`,
  `normZeroSet_eq_biUnion_normZeroFace`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Normalized zero set $T_a(X^0)$, polyhedral decomposition, vertices, and $M(j)$ -/

section NormZeroSet

lemma mem_convexHull_image_finset_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {I : Finset ι} {τ : ι → E} {x : E} :
    x ∈ convexHull ℝ (τ '' (I : Set ι)) ↔
      ∃ w : ι → ℝ, (∀ j ∈ I, 0 ≤ w j) ∧ ∑ j ∈ I, w j = 1 ∧ ∑ j ∈ I, w j • τ j = x := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨w, hw₀, hw₁, hsum⟩ ↦ ?_⟩
  · have hsub : τ '' (I : Set ι) ⊆
        { y : E | ∃ w : ι → ℝ,
          (∀ j ∈ I, 0 ≤ w j) ∧ ∑ j ∈ I, w j = 1 ∧ ∑ j ∈ I, w j • τ j = y } := by
      rintro _ ⟨j₀, hj₀, rfl⟩
      have hj₀I : j₀ ∈ I := Finset.mem_coe.mp hj₀
      refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j _ ↦ ?_, ?_, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · simp [hj₀I]
      · simp [hj₀I]
    have hconv : Convex ℝ
        { y : E | ∃ w : ι → ℝ,
          (∀ j ∈ I, 0 ≤ w j) ∧ ∑ j ∈ I, w j = 1 ∧ ∑ j ∈ I, w j • τ j = y } := by
      rintro y₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ y₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨fun j ↦ a * w₁ j + b * w₂ j,
        fun j hj ↦ add_nonneg (mul_nonneg ha (hw₁0 j hj)) (mul_nonneg hb (hw₂0 j hj)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rw [← hsum, ← Finset.centerMass_eq_of_sum_1 I τ hw₁]
    exact I.centerMass_mem_convexHull hw₀ (hw₁.symm ▸ zero_lt_one)
      fun j hj ↦ ⟨j, Finset.mem_coe.mpr hj, rfl⟩

variable {P : Type*} [Fintype P]

/-- The normalized zero set $T_a(X^0) = \{t \in T : t^\top X^0 t = 0\}$ of a symmetric matrix
`X₀ : Matrix.SymmFrobenius P` on `Optimization.piStdSimplex P`. -/
def normZeroSet (X₀ : Matrix.SymmFrobenius P) : Set (P → ℝ) :=
  { t ∈ Optimization.piStdSimplex P | t ⬝ᵥ (X₀.toMatrix *ᵥ t) = 0 }

/-- Definitional equality for `normZeroSet`. -/
lemma normZeroSet_def (X₀ : Matrix.SymmFrobenius P) :
    normZeroSet X₀ = { t ∈ Optimization.piStdSimplex P | t ⬝ᵥ (X₀.toMatrix *ᵥ t) = 0 } := rfl

/-- Membership characterization for `normZeroSet X₀`. -/
@[simp, grind =] lemma mem_normZeroSet_iff {X₀ : Matrix.SymmFrobenius P} {t : P → ℝ} :
    t ∈ normZeroSet X₀ ↔
      t ∈ Optimization.piStdSimplex P ∧ t ⬝ᵥ (X₀.toMatrix *ᵥ t) = 0 := .rfl

/-- `normZeroSet X₀` is contained in `Optimization.piStdSimplex P`. -/
theorem normZeroSet_subset_piStdSimplex (X₀ : Matrix.SymmFrobenius P) :
    normZeroSet X₀ ⊆ Optimization.piStdSimplex P := fun _ ht ↦ ht.1

private lemma continuous_quadForm (A : Matrix P P ℝ) :
    Continuous (fun t : P → ℝ ↦ t ⬝ᵥ (A *ᵥ t)) := by
  change Continuous (fun t : P → ℝ ↦ ∑ i : P, t i * ∑ j : P, A i j * t j)
  fun_prop

/-- `normZeroSet X₀` is closed in `P → ℝ`. -/
theorem isClosed_normZeroSet (X₀ : Matrix.SymmFrobenius P) : IsClosed (normZeroSet X₀) :=
  (Optimization.isClosed_piStdSimplex).inter
    (isClosed_eq (continuous_quadForm X₀.toMatrix) continuous_const)

/-- `normZeroSet X₀` is compact in `P → ℝ`. -/
theorem isCompact_normZeroSet (X₀ : Matrix.SymmFrobenius P) : IsCompact (normZeroSet X₀) :=
  (Optimization.isCompact_piStdSimplex).of_isClosed_subset (isClosed_normZeroSet X₀)
    (normZeroSet_subset_piStdSimplex X₀)

/-- `convexHull ℝ (normZeroSet X₀)` is compact in `P → ℝ`. -/
theorem isCompact_convexHull_normZeroSet (X₀ : Matrix.SymmFrobenius P) :
    IsCompact (convexHull ℝ (normZeroSet X₀)) :=
  IsCompact.convexHull (𝕜 := ℝ) (isCompact_normZeroSet X₀)

/-- For `X₀ ∈ copositiveCone P`, `normZeroSet X₀` is empty if and only if `X₀` lies in the
topological interior of `copositiveCone P`. -/
theorem normZeroSet_eq_empty_iff_mem_interior {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) :
    normZeroSet X₀ = ∅ ↔ X₀ ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) := by
  rw [Set.eq_empty_iff_forall_notMem, mem_interior_copositiveCone_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ (h t ht.1).ne' ht.2⟩
  have hnn : 0 ≤ t ⬝ᵥ (X₀.toMatrix *ᵥ t) := hX₀ t ht.1
  exact lt_of_le_of_ne hnn fun h0 ↦ h t ⟨ht, h0.symm⟩

/-- For `X₀ ∈ copositiveCone P`, `normZeroSet X₀` is nonempty if and only if `X₀` lies outside
`interior (copositiveCone P)`. -/
theorem normZeroSet_nonempty_iff_notMem_interior {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) :
    (normZeroSet X₀).Nonempty ↔
      X₀ ∉ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, normZeroSet_eq_empty_iff_mem_interior hX₀]

/-- Support-indexed polyhedral cell
$\{t \in T : (\forall k \notin Q,\, t_k = 0) \wedge (\forall k \in Q,\, (X^0 t)_k = 0)\}$ of
`normZeroSet X₀`. -/
def normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) : Set (P → ℝ) :=
  { t ∈ Optimization.piStdSimplex P |
    (∀ k, k ∉ Q → t k = 0) ∧ (∀ k ∈ Q, (X₀.toMatrix *ᵥ t) k = 0) }

/-- Definitional equality for `normZeroCell`. -/
lemma normZeroCell_def (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    normZeroCell X₀ Q =
      { t ∈ Optimization.piStdSimplex P |
        (∀ k, k ∉ Q → t k = 0) ∧ (∀ k ∈ Q, (X₀.toMatrix *ᵥ t) k = 0) } :=
  rfl

/-- Membership characterization for `normZeroCell X₀ Q`. -/
@[simp, grind =] lemma mem_normZeroCell_iff {X₀ : Matrix.SymmFrobenius P} {Q : Finset P}
    {t : P → ℝ} :
    t ∈ normZeroCell X₀ Q ↔
      t ∈ Optimization.piStdSimplex P ∧
        (∀ k, k ∉ Q → t k = 0) ∧ (∀ k ∈ Q, (X₀.toMatrix *ᵥ t) k = 0) :=
  .rfl

/-- **Kostyukova–Tchemisova polyhedral decomposition**: for `X₀ ∈ copositiveCone P`,
`normZeroSet X₀` equals the finite union over `Q : Finset P` of `normZeroCell X₀ Q`. -/
theorem normZeroSet_eq_iUnion_normZeroCell {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) :
    normZeroSet X₀ = ⋃ Q : Finset P, normZeroCell X₀ Q := by
  ext t
  rw [mem_normZeroSet_iff, mem_iUnion]
  refine ⟨fun ⟨ht, hzero⟩ ↦ ⟨vecSupp t, ht, fun k hk ↦ notMem_vecSupp_iff.mp hk,
    fun k hk ↦ mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_mem_vecSupp hX₀ ht.1
      hzero hk⟩, ?_⟩
  rintro ⟨Q, ht, hout, hin⟩
  refine ⟨ht, ?_⟩
  change ∑ k : P, t k * (X₀.toMatrix *ᵥ t) k = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k ∈ Q
  · rw [hin k hk, mul_zero]
  · rw [hout k hk, zero_mul]

/-- Realization of each `normZeroCell X₀ Q` as a `TauCeti.polyhedron` cut out by finitely many
linear inequalities. -/
theorem exists_polyhedron_eq_normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    ∃ (f : (P ⊕ P ⊕ P ⊕ P ⊕ Bool) → Module.Dual ℝ (P → ℝ))
      (c : (P ⊕ P ⊕ P ⊕ P ⊕ Bool) → ℝ),
      normZeroCell X₀ Q = TauCeti.polyhedron f c := by
  classical
  let sumDual : Module.Dual ℝ (P → ℝ) := ∑ k : P, LinearMap.proj k
  let rowDual (k : P) : Module.Dual ℝ (P → ℝ) :=
    (LinearMap.proj k).comp (Matrix.mulVecLin X₀.toMatrix)
  let f : (P ⊕ P ⊕ P ⊕ P ⊕ Bool) → Module.Dual ℝ (P → ℝ)
    | .inl k => LinearMap.proj k
    | .inr (.inl k) => if k ∈ Q then 0 else -LinearMap.proj k
    | .inr (.inr (.inl k)) => if k ∈ Q then rowDual k else 0
    | .inr (.inr (.inr (.inl k))) => if k ∈ Q then -rowDual k else 0
    | .inr (.inr (.inr (.inr true))) => sumDual
    | .inr (.inr (.inr (.inr false))) => -sumDual
  let c : (P ⊕ P ⊕ P ⊕ P ⊕ Bool) → ℝ
    | .inr (.inr (.inr (.inr true))) => 1
    | .inr (.inr (.inr (.inr false))) => -1
    | _ => 0
  have hsum : ∀ x : P → ℝ, sumDual x = ∑ k : P, x k := fun x ↦ by
    simp [sumDual, LinearMap.sum_apply]
  refine ⟨f, c, Set.ext fun t ↦ ?_⟩
  rw [mem_normZeroCell_iff, mem_piStdSimplex_iff_nonneg_sum, TauCeti.mem_polyhedron]
  refine ⟨fun ⟨⟨hnn, hs⟩, hout, hin⟩ j ↦ ?_, fun h ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rcases j with k | k | k | k | (_ | _)
    · exact hnn k
    · dsimp [f, c]; split_ifs with hk
      · norm_num
      · simp [hout k hk]
    · dsimp [f, c, rowDual]; split_ifs with hk
      · simp [hin k hk]
      · norm_num
    · dsimp [f, c, rowDual]; split_ifs with hk
      · simp [hin k hk]
      · norm_num
    · simp [f, c, hsum, hs]
    · simp [f, c, hsum, hs]
  · intro k; exact h (.inl k)
  · have h1 : 1 ≤ ∑ k : P, t k := by simpa [f, c, hsum] using h (.inr (.inr (.inr (.inr true))))
    have h2 : -1 ≤ -(∑ k : P, t k) := by
      simpa [f, c, hsum] using h (.inr (.inr (.inr (.inr false))))
    linarith
  · intro k hk
    have h1 : 0 ≤ t k := h (.inl k)
    have h2 : 0 ≤ -t k := by
      simpa [f, c, hk] using h (.inr (.inl k))
    linarith
  · intro k hk
    have h1 : 0 ≤ (X₀.toMatrix *ᵥ t) k := by
      simpa [f, c, rowDual, hk] using h (.inr (.inr (.inl k)))
    have h2 : 0 ≤ -((X₀.toMatrix *ᵥ t) k) := by
      simpa [f, c, rowDual, hk] using h (.inr (.inr (.inr (.inl k))))
    linarith

/-- Each `normZeroCell X₀ Q` is convex. -/
theorem convex_normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    Convex ℝ (normZeroCell X₀ Q) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_normZeroCell X₀ Q
  exact hfc ▸ TauCeti.convex_polyhedron

/-- Each `normZeroCell X₀ Q` is compact in `P → ℝ`. -/
theorem isCompact_normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    IsCompact (normZeroCell X₀ Q) := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_normZeroCell X₀ Q
  have hclosed : IsClosed (normZeroCell X₀ Q) := by
    rw [hfc]
    have hEq : TauCeti.polyhedron f c = ⋂ j, { t : P → ℝ | c j ≤ f j t } := by
      ext t; simp [TauCeti.mem_polyhedron]
    rw [hEq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional (f j))
  exact (Optimization.isCompact_piStdSimplex).of_isClosed_subset hclosed fun _ ht ↦ ht.1

/-- Each `normZeroCell X₀ Q` has finitely many extreme points. -/
theorem finite_extremePoints_normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    ((normZeroCell X₀ Q).extremePoints ℝ).Finite := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_normZeroCell X₀ Q
  exact hfc ▸ finite_extremePoints_polyhedron f c

/-- Each `normZeroCell X₀ Q` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_normZeroCell (X₀ : Matrix.SymmFrobenius P) (Q : Finset P) :
    convexHull ℝ ((normZeroCell X₀ Q).extremePoints ℝ) = normZeroCell X₀ Q := by
  obtain ⟨f, c, hfc⟩ := exists_polyhedron_eq_normZeroCell X₀ Q
  have hcomp : IsCompact (TauCeti.polyhedron f c) := hfc ▸ isCompact_normZeroCell X₀ Q
  exact hfc ▸ convexHull_extremePoints_polyhedron_of_isCompact hcomp

/-- The set of vertices (extreme points) of $\mathrm{conv}\,T_a(X^0)$. -/
def zeroVertexSet (X₀ : Matrix.SymmFrobenius P) : Set (P → ℝ) :=
  (convexHull ℝ (normZeroSet X₀)).extremePoints ℝ

/-- Definitional equality for `zeroVertexSet`. -/
lemma zeroVertexSet_def (X₀ : Matrix.SymmFrobenius P) :
    zeroVertexSet X₀ = (convexHull ℝ (normZeroSet X₀)).extremePoints ℝ := rfl

/-- Membership characterization for `zeroVertexSet X₀`. -/
@[simp, grind =] lemma mem_zeroVertexSet_iff {X₀ : Matrix.SymmFrobenius P} {v : P → ℝ} :
    v ∈ zeroVertexSet X₀ ↔ v ∈ (convexHull ℝ (normZeroSet X₀)).extremePoints ℝ := .rfl

/-- Every vertex of `convexHull ℝ (normZeroSet X₀)` belongs to `normZeroSet X₀`. -/
theorem zeroVertexSet_subset_normZeroSet (X₀ : Matrix.SymmFrobenius P) :
    zeroVertexSet X₀ ⊆ normZeroSet X₀ :=
  extremePoints_convexHull_subset

/-- For `X₀ ∈ copositiveCone P`, `zeroVertexSet X₀` is finite. -/
theorem zeroVertexSet_finite {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    (zeroVertexSet X₀).Finite := by
  classical
  let E : Set (P → ℝ) := ⋃ Q : Finset P, (normZeroCell X₀ Q).extremePoints ℝ
  have hE_fin : E.Finite := Set.finite_iUnion fun Q ↦ finite_extremePoints_normZeroCell X₀ Q
  have hE_sub : E ⊆ normZeroSet X₀ := by
    rw [normZeroSet_eq_iUnion_normZeroCell hX₀]
    exact Set.iUnion_mono fun Q ↦ extremePoints_subset
  have hconv_eq : convexHull ℝ E = convexHull ℝ (normZeroSet X₀) := by
    refine Subset.antisymm (convexHull_mono hE_sub)
      (convexHull_min (fun t ht ↦ ?_) (convex_convexHull ℝ E))
    rw [normZeroSet_eq_iUnion_normZeroCell hX₀, mem_iUnion] at ht
    obtain ⟨Q, htQ⟩ := ht
    rw [← convexHull_extremePoints_normZeroCell X₀ Q] at htQ
    exact convexHull_mono (Set.subset_iUnion _ Q) htQ
  refine hE_fin.subset ?_
  rw [zeroVertexSet_def, ← hconv_eq]
  exact extremePoints_convexHull_subset

/-- For `X₀ ∈ copositiveCone P`, the convex hull of `zeroVertexSet X₀` equals
`convexHull ℝ (normZeroSet X₀)`. -/
theorem convexHull_zeroVertexSet {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    convexHull ℝ (zeroVertexSet X₀) = convexHull ℝ (normZeroSet X₀) := by
  have hclosed : IsClosed (convexHull ℝ (zeroVertexSet X₀)) :=
    (zeroVertexSet_finite hX₀).isClosed_convexHull ℝ
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (isCompact_convexHull_normZeroSet X₀)
    (convex_convexHull ℝ (normZeroSet X₀))

/-- For `X₀ ∈ copositiveCone P`, `zeroVertexSet X₀` is nonempty iff `normZeroSet X₀` is
nonempty. -/
theorem zeroVertexSet_nonempty_iff {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    (zeroVertexSet X₀).Nonempty ↔ (normZeroSet X₀).Nonempty := by
  refine ⟨fun h ↦ h.mono (zeroVertexSet_subset_normZeroSet X₀), fun ⟨t, ht⟩ ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hmem : t ∈ convexHull ℝ (zeroVertexSet X₀) := by
    rw [convexHull_zeroVertexSet hX₀]; exact subset_convexHull ℝ _ ht
  simp [hemp] at hmem

/-- Canonical finite set of vertices of $\mathrm{conv}\,T_a(X^0)$. -/
noncomputable def zeroVertices (X₀ : Matrix.SymmFrobenius P) : Finset (P → ℝ) :=
  let _ := Classical.propDecidable
  if h : (zeroVertexSet X₀).Finite then h.toFinset else ∅

/-- Definitional formula for `zeroVertices`. -/
lemma zeroVertices_def (X₀ : Matrix.SymmFrobenius P) :
    zeroVertices X₀ =
      (let _ := Classical.propDecidable
       if h : (zeroVertexSet X₀).Finite then h.toFinset else ∅) := rfl

/-- Membership in `zeroVertices X₀` for `X₀ ∈ copositiveCone P`. -/
@[simp, grind =] theorem mem_zeroVertices_iff {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {v : P → ℝ} :
    v ∈ zeroVertices X₀ ↔ v ∈ zeroVertexSet X₀ := by
  have hfin := zeroVertexSet_finite hX₀
  simp [zeroVertices, hfin]

/-- Coercion of `zeroVertices X₀` to `Set (P → ℝ)` for `X₀ ∈ copositiveCone P`. -/
theorem coe_zeroVertices {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    (zeroVertices X₀ : Set (P → ℝ)) = zeroVertexSet X₀ := by
  ext v; exact mem_zeroVertices_iff hX₀

/-- Convex hull of `zeroVertices X₀` equals `convexHull ℝ (normZeroSet X₀)` for
`X₀ ∈ copositiveCone P`. -/
theorem convexHull_zeroVertices {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    convexHull ℝ (zeroVertices X₀ : Set (P → ℝ)) = convexHull ℝ (normZeroSet X₀) := by
  rw [coe_zeroVertices hX₀, convexHull_zeroVertexSet hX₀]

/-- `zeroVertices X₀` is nonempty iff `normZeroSet X₀` is nonempty for `X₀ ∈ copositiveCone P`. -/
theorem zeroVertices_nonempty_iff {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) :
    (zeroVertices X₀).Nonempty ↔ (normZeroSet X₀).Nonempty := by
  rw [← Finset.coe_nonempty, coe_zeroVertices hX₀, zeroVertexSet_nonempty_iff hX₀]

/-- Predicate asserting that `(J, τ)` bijectively indexes the vertex set `zeroVertexSet X₀` of
$\mathrm{conv}\,T_a(X^0)$. -/
def IsZeroVertexIndexing {ι : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι)
    (τ : ι → P → ℝ) : Prop :=
  Set.InjOn τ (J : Set ι) ∧ τ '' (J : Set ι) = zeroVertexSet X₀

/-- Definitional equality for `IsZeroVertexIndexing`. -/
lemma isZeroVertexIndexing_def {ι : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι)
    (τ : ι → P → ℝ) :
    IsZeroVertexIndexing X₀ J τ =
      (Set.InjOn τ (J : Set ι) ∧ τ '' (J : Set ι) = zeroVertexSet X₀) := rfl

/-- Characterization of `IsZeroVertexIndexing`. -/
@[simp, grind =] lemma isZeroVertexIndexing_iff {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} :
    IsZeroVertexIndexing X₀ J τ ↔
      Set.InjOn τ (J : Set ι) ∧ τ '' (J : Set ι) = zeroVertexSet X₀ := .rfl

/-- Every indexed vertex `τ j` (`j ∈ J`) lies in `normZeroSet X₀`. -/
theorem IsZeroVertexIndexing.mem_normZeroSet {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ) {j : ι} (hj : j ∈ J) :
    τ j ∈ normZeroSet X₀ :=
  zeroVertexSet_subset_normZeroSet X₀ (hJ.2 ▸ ⟨j, Finset.mem_coe.mpr hj, rfl⟩)

/-- Every indexed vertex `τ j` (`j ∈ J`) lies in `Optimization.piStdSimplex P`. -/
theorem IsZeroVertexIndexing.mem_piStdSimplex {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ) {j : ι} (hj : j ∈ J) :
    τ j ∈ Optimization.piStdSimplex P :=
  (hJ.mem_normZeroSet hj).1

/-- For `X₀ ∈ copositiveCone P`, `J.Nonempty` holds iff `(normZeroSet X₀).Nonempty`. -/
theorem IsZeroVertexIndexing.nonempty_iff {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) :
    J.Nonempty ↔ (normZeroSet X₀).Nonempty := by
  rw [← Finset.coe_nonempty, ← Set.image_nonempty (f := τ), hJ.2, zeroVertexSet_nonempty_iff hX₀]

/-- Canonical self-indexing `(zeroVertices X₀, id)` of `zeroVertexSet X₀`. -/
theorem isZeroVertexIndexing_zeroVertices {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) :
    IsZeroVertexIndexing X₀ (zeroVertices X₀) id :=
  ⟨Set.injOn_id _, by rw [Set.image_id, coe_zeroVertices hX₀]⟩

/-- Canonical `ℕ`-indexed presentation `(J : Finset ℕ) (τ : ℕ → P → ℝ)` of `zeroVertexSet X₀`. -/
theorem exists_nat_zeroVertexIndexing {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) :
    ∃ (J : Finset ℕ) (τ : ℕ → P → ℝ), IsZeroVertexIndexing X₀ J τ := by
  classical
  let V := zeroVertices X₀
  let e : ↥V ≃ Fin V.card := (Fintype.equivFin ↥V).trans (finCongr (Fintype.card_coe V))
  let J : Finset ℕ := Finset.range V.card
  let τ : ℕ → P → ℝ := fun n ↦ if hn : n < V.card then (e.symm ⟨n, hn⟩).1 else 0
  refine ⟨J, τ, ?_, ?_⟩
  · intro i hi j hj hij
    have hi' : i < V.card := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < V.card := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    simp only [τ, hi', hj', ↓reduceDIte] at hij
    have heq : e.symm ⟨i, hi'⟩ = e.symm ⟨j, hj'⟩ := Subtype.ext hij
    exact congrArg Fin.val (e.symm.injective heq)
  · rw [← coe_zeroVertices hX₀]
    ext v
    simp only [Set.mem_image, Finset.mem_coe, J, Finset.mem_range, τ]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨n, hn, rfl⟩
      simp only [hn, ↓reduceDIte]
      exact (e.symm ⟨n, hn⟩).2
    · refine ⟨(e ⟨v, hv⟩).1, (e ⟨v, hv⟩).2, ?_⟩
      simp [(e ⟨v, hv⟩).2]

/-- The zero annihilator index set $M(v) = \{k \in P : (X^0 v)_k = 0\}$ of `v : P → ℝ` with
respect to `X₀ : Matrix.SymmFrobenius P`. -/
noncomputable def zeroAnnihilator (X₀ : Matrix.SymmFrobenius P) (v : P → ℝ) : Finset P :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun k ↦ (X₀.toMatrix *ᵥ v) k = 0

/-- Definitional filter formula for `zeroAnnihilator`. -/
lemma zeroAnnihilator_def (X₀ : Matrix.SymmFrobenius P) (v : P → ℝ) :
    zeroAnnihilator X₀ v =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun k ↦ (X₀.toMatrix *ᵥ v) k = 0) := rfl

/-- Membership characterization for `zeroAnnihilator X₀ v`:
`k ∈ zeroAnnihilator X₀ v ↔ (X₀.toMatrix *ᵥ v) k = 0`. -/
@[simp, grind =] lemma mem_zeroAnnihilator_iff {X₀ : Matrix.SymmFrobenius P} {v : P → ℝ}
    {k : P} :
    k ∈ zeroAnnihilator X₀ v ↔ (X₀.toMatrix *ᵥ v) k = 0 := by
  classical simp [zeroAnnihilator]

/-- Non-membership characterization for `zeroAnnihilator X₀ v`. -/
lemma notMem_zeroAnnihilator_iff {X₀ : Matrix.SymmFrobenius P} {v : P → ℝ} {k : P} :
    k ∉ zeroAnnihilator X₀ v ↔ (X₀.toMatrix *ᵥ v) k ≠ 0 := by
  rw [mem_zeroAnnihilator_iff]

/-- For `X₀ ∈ copositiveCone P` and `v ∈ normZeroSet X₀`, `vecSupp v ⊆ zeroAnnihilator X₀ v`. -/
theorem vecSupp_subset_zeroAnnihilator {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {v : P → ℝ} (hv : v ∈ normZeroSet X₀) :
    vecSupp v ⊆ zeroAnnihilator X₀ v := fun _ hk ↦
  mem_zeroAnnihilator_iff.mpr <|
    mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_mem_vecSupp hX₀ hv.1.1 hv.2 hk

end NormZeroSet

/-! ### 2. Zero-compatibility cliques, maximal covers, and face union of $T_a(X^0)$ -/

section MaximalZeroCover

/-- Convex polyhedral face $T_a(s, X^0) = \mathrm{conv}\{\tau(j) : j \in J(s)\}$ of
`normZeroSet X₀`. -/
def normZeroFace {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    Set (P → ℝ) :=
  convexHull ℝ (τ '' (J_part s : Set ι))

/-- Definitional equality for `normZeroFace`. -/
lemma normZeroFace_def {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    normZeroFace τ J_part s = convexHull ℝ (τ '' (J_part s : Set ι)) := rfl

/-- `normZeroFace τ J_part s` is convex. -/
theorem convex_normZeroFace {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) (s : σ) :
    Convex ℝ (normZeroFace τ J_part s) :=
  convex_convexHull ℝ _

/-- `normZeroFace τ J_part s` is compact in `P → ℝ`. -/
theorem isCompact_normZeroFace {P ι σ : Type*} (τ : ι → P → ℝ)
    (J_part : σ → Finset ι) (s : σ) :
    IsCompact (normZeroFace τ J_part s) :=
  ((J_part s).finite_toSet.image τ).isCompact_convexHull ℝ

/-- Every vertex `τ j` (`j ∈ J_part s`) lies in `normZeroFace τ J_part s`. -/
theorem tau_mem_normZeroFace {P ι σ : Type*} (τ : ι → P → ℝ) (J_part : σ → Finset ι) {s : σ}
    {j : ι} (hj : j ∈ J_part s) : τ j ∈ normZeroFace τ J_part s :=
  subset_convexHull ℝ _ ⟨j, Finset.mem_coe.mpr hj, rfl⟩

variable {P : Type*} [Fintype P]

private lemma dotProduct_symm_comm (X : Matrix.SymmFrobenius P) (u v : P → ℝ) :
    u ⬝ᵥ (X.toMatrix *ᵥ v) = v ⬝ᵥ (X.toMatrix *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [X.toMatrix_apply_comm j i]; ring

/-- Compatibility relation $\mathrm{supp}(v) \subseteq M(u)$ between zero vectors of `X₀`. -/
def ZeroCompatible (X₀ : Matrix.SymmFrobenius P) (u v : P → ℝ) : Prop :=
  vecSupp v ⊆ zeroAnnihilator X₀ u

/-- Definitional equality for `ZeroCompatible`. -/
lemma zeroCompatible_def (X₀ : Matrix.SymmFrobenius P) (u v : P → ℝ) :
    ZeroCompatible X₀ u v = (vecSupp v ⊆ zeroAnnihilator X₀ u) := rfl

/-- Coordinatewise characterization of `ZeroCompatible X₀ u v`. -/
@[simp, grind =] lemma zeroCompatible_iff {X₀ : Matrix.SymmFrobenius P} {u v : P → ℝ} :
    ZeroCompatible X₀ u v ↔ ∀ k ∈ vecSupp v, (X₀.toMatrix *ᵥ u) k = 0 := by
  simp [ZeroCompatible, Finset.subset_iff]

/-- Bilinear-form characterization of `ZeroCompatible`: for `X₀ ∈ copositiveCone P`,
`u ∈ normZeroSet X₀`, and `v ≥ 0`, `ZeroCompatible X₀ u v ↔ v ⬝ᵥ (X₀.toMatrix *ᵥ u) = 0`. -/
theorem zeroCompatible_iff_dotProduct_eq_zero_of_nonneg {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {u v : P → ℝ} (hu : u ∈ normZeroSet X₀)
    (hv : ∀ k, 0 ≤ v k) :
    ZeroCompatible X₀ u v ↔ v ⬝ᵥ (X₀.toMatrix *ᵥ u) = 0 := by
  have hXu : ∀ k, 0 ≤ (X₀.toMatrix *ᵥ u) k :=
    mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀ hu.1.1 hu.2
  rw [zeroCompatible_iff]
  change (∀ k ∈ vecSupp v, (X₀.toMatrix *ᵥ u) k = 0) ↔ ∑ k : P, v k * (X₀.toMatrix *ᵥ u) k = 0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hv k) (hXu k)]
  refine ⟨fun h k _ ↦ ?_, fun h k hk ↦ ?_⟩
  · by_cases hk : k ∈ vecSupp v
    · rw [h k hk, mul_zero]
    · rw [notMem_vecSupp_iff.mp hk, zero_mul]
  · exact (mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left (mem_vecSupp_iff.mp hk)

/-- Symmetric bilinear characterization of `ZeroCompatible` on `normZeroSet X₀`:
`ZeroCompatible X₀ u v ↔ u ⬝ᵥ (X₀.toMatrix *ᵥ v) = 0`. -/
theorem zeroCompatible_iff_dotProduct_eq_zero {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {u v : P → ℝ} (hu : u ∈ normZeroSet X₀)
    (hv : v ∈ normZeroSet X₀) :
    ZeroCompatible X₀ u v ↔ u ⬝ᵥ (X₀.toMatrix *ᵥ v) = 0 := by
  rw [zeroCompatible_iff_dotProduct_eq_zero_of_nonneg hX₀ hu hv.1.1, dotProduct_symm_comm]

/-- Symmetry of `ZeroCompatible` on `normZeroSet X₀`. -/
theorem zeroCompatible_comm {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    {u v : P → ℝ} (hu : u ∈ normZeroSet X₀) (hv : v ∈ normZeroSet X₀) :
    ZeroCompatible X₀ u v ↔ ZeroCompatible X₀ v u := by
  rw [zeroCompatible_iff_dotProduct_eq_zero hX₀ hu hv,
    zeroCompatible_iff_dotProduct_eq_zero hX₀ hv hu, dotProduct_symm_comm]

/-- Reflexivity of `ZeroCompatible` on `normZeroSet X₀`. -/
theorem zeroCompatible_refl {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    {u : P → ℝ} (hu : u ∈ normZeroSet X₀) : ZeroCompatible X₀ u u :=
  vecSupp_subset_zeroAnnihilator hX₀ hu

/-- Nonempty pairwise `ZeroCompatible` subset `C ⊆ J`. -/
def IsZeroClique {ι : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι) (τ : ι → P → ℝ)
    (C : Finset ι) : Prop :=
  C ⊆ J ∧ C.Nonempty ∧ ∀ i ∈ C, ∀ j ∈ C, ZeroCompatible X₀ (τ i) (τ j)

/-- Inclusion-maximal `IsZeroClique` in `J`. -/
def IsMaximalZeroClique {ι : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι) (τ : ι → P → ℝ)
    (C : Finset ι) : Prop :=
  IsZeroClique X₀ J τ C ∧ ∀ C' : Finset ι, IsZeroClique X₀ J τ C' → C ⊆ C' → C = C'

/-- Every `IsZeroClique` extends to an `IsMaximalZeroClique`. -/
theorem IsZeroClique.exists_maximal {ι : Type*} {X₀ : Matrix.SymmFrobenius P} {J : Finset ι}
    {τ : ι → P → ℝ} {C : Finset ι} (hC : IsZeroClique X₀ J τ C) :
    ∃ M : Finset ι, C ⊆ M ∧ IsMaximalZeroClique X₀ J τ M := by
  classical
  let fam : Finset (Finset ι) :=
    J.powerset.filter fun C' ↦ IsZeroClique X₀ J τ C' ∧ C ⊆ C'
  have hC_mem : C ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1, hC, Subset.rfl⟩
  obtain ⟨M, hM_mem, hM_max⟩ := fam.exists_max_image Finset.card ⟨C, hC_mem⟩
  obtain ⟨_, hM_cl, hCM⟩ := Finset.mem_filter.mp hM_mem
  refine ⟨M, hCM, hM_cl, fun C' hC' hMC' ↦ ?_⟩
  have hC'_mem : C' ∈ fam :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'.1, hC', hCM.trans hMC'⟩
  exact Finset.eq_of_subset_of_card_le hMC' (hM_max C' hC'_mem)

/-- Cover conditions **a)**, **b)**, and **c)** for a finite family `{J_part s : s ∈ S}` of
subsets of `J`. -/
def IsZeroCover {ι σ : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι) (τ : ι → P → ℝ)
    (S : Finset σ) (J_part : σ → Finset ι) : Prop :=
  S.Nonempty ∧
  (J : Set ι) = (⋃ s ∈ S, (J_part s : Set ι)) ∧
  (∀ s ∈ S, ∀ i ∈ J_part s, ∀ j ∈ J_part s, ZeroCompatible X₀ (τ i) (τ j)) ∧
  (2 ≤ S.card → ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
    ((J_part s : Set ι) \ (J_part s' : Set ι)).Nonempty ∧
    ((J_part s' : Set ι) \ (J_part s : Set ι)).Nonempty ∧
    ∀ i₀ ∈ J_part s, i₀ ∉ J_part s' →
      ∃ j₀ ∈ J_part s', j₀ ∉ J_part s ∧
        ∃ k₀ ∈ vecSupp (τ i₀), k₀ ∉ zeroAnnihilator X₀ (τ j₀))

/-- Definitional equality for `IsZeroCover`. -/
lemma isZeroCover_def {ι σ : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι) (τ : ι → P → ℝ)
    (S : Finset σ) (J_part : σ → Finset ι) :
    IsZeroCover X₀ J τ S J_part =
      (S.Nonempty ∧
       (J : Set ι) = (⋃ s ∈ S, (J_part s : Set ι)) ∧
       (∀ s ∈ S, ∀ i ∈ J_part s, ∀ j ∈ J_part s, ZeroCompatible X₀ (τ i) (τ j)) ∧
       (2 ≤ S.card → ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
         ((J_part s : Set ι) \ (J_part s' : Set ι)).Nonempty ∧
         ((J_part s' : Set ι) \ (J_part s : Set ι)).Nonempty ∧
         ∀ i₀ ∈ J_part s, i₀ ∉ J_part s' →
           ∃ j₀ ∈ J_part s', j₀ ∉ J_part s ∧
             ∃ k₀ ∈ vecSupp (τ i₀), k₀ ∉ zeroAnnihilator X₀ (τ j₀))) := rfl

/-- Characterization of `IsZeroCover`. -/
@[simp, grind =] lemma isZeroCover_iff {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} :
    IsZeroCover X₀ J τ S J_part ↔
      S.Nonempty ∧
      (J : Set ι) = (⋃ s ∈ S, (J_part s : Set ι)) ∧
      (∀ s ∈ S, ∀ i ∈ J_part s, ∀ j ∈ J_part s, ZeroCompatible X₀ (τ i) (τ j)) ∧
      (2 ≤ S.card → ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' →
        ((J_part s : Set ι) \ (J_part s' : Set ι)).Nonempty ∧
        ((J_part s' : Set ι) \ (J_part s : Set ι)).Nonempty ∧
        ∀ i₀ ∈ J_part s, i₀ ∉ J_part s' →
          ∃ j₀ ∈ J_part s', j₀ ∉ J_part s ∧
            ∃ k₀ ∈ vecSupp (τ i₀), k₀ ∉ zeroAnnihilator X₀ (τ j₀)) := .rfl

/-- Every part `J_part s` (`s ∈ S`) of an `IsZeroCover` is a subset of `J`. -/
theorem IsZeroCover.part_subset {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P} {J : Finset ι}
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} (hcov : IsZeroCover X₀ J τ S J_part)
    {s : σ} (hs : s ∈ S) : J_part s ⊆ J := by
  rw [← Finset.coe_subset, hcov.2.1]
  exact Set.subset_biUnion_of_mem (u := fun s ↦ (J_part s : Set ι)) hs

/-- When `J.Nonempty`, every part `J_part s` (`s ∈ S`) of an `IsZeroCover` is nonempty. -/
theorem IsZeroCover.part_nonempty {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P} {J : Finset ι}
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} (hcov : IsZeroCover X₀ J τ S J_part)
    (hJne : J.Nonempty) {s : σ} (hs : s ∈ S) : (J_part s).Nonempty := by
  classical
  by_cases hcard : 2 ≤ S.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hex : ∃ s' ∈ S, s' ≠ s := by
      by_cases h : a = s
      · exact ⟨b, hb, fun hb_eq ↦ hab (h.trans hb_eq.symm)⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨s', hs', hne⟩ := hex
    obtain ⟨x, hx⟩ := (hcov.2.2.2 hcard s hs s' hs' hne.symm).1
    exact ⟨x, Finset.mem_coe.mp hx.1⟩
  · have hcard1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hcov.1
      omega
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hcard1
    subst hs₀
    have hs_eq : s = s₀ := Finset.mem_singleton.mp hs
    subst hs_eq
    have hJ_eq : (J : Set ι) = (J_part s : Set ι) := by simp [hcov.2.1]
    exact Finset.coe_nonempty.mp (hJ_eq ▸ Finset.coe_nonempty.mpr hJne)

/-- When `J.Nonempty`, every part `J_part s` (`s ∈ S`) of an `IsZeroCover` is an `IsZeroClique`. -/
theorem IsZeroCover.isZeroClique {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P} {J : Finset ι}
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} (hcov : IsZeroCover X₀ J τ S J_part)
    (hJne : J.Nonempty) {s : σ} (hs : s ∈ S) : IsZeroClique X₀ J τ (J_part s) :=
  ⟨hcov.part_subset hs, hcov.part_nonempty hJne hs, hcov.2.2.1 s hs⟩

/-- Maximal cover `{J_part s : s ∈ S}` of `J` having the maximum number of subsets `|S| ≥ 1`
among all covers satisfying conditions **a)**–**c)**. -/
def IsMaximalZeroCover {ι σ : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι)
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) : Prop :=
  IsZeroCover X₀ J τ S J_part ∧
  ∀ (S' : Finset ℕ) (J_part' : ℕ → Finset ι), IsZeroCover X₀ J τ S' J_part' → S'.card ≤ S.card

/-- Definitional equality for `IsMaximalZeroCover`. -/
lemma isMaximalZeroCover_def {ι σ : Type*} (X₀ : Matrix.SymmFrobenius P) (J : Finset ι)
    (τ : ι → P → ℝ) (S : Finset σ) (J_part : σ → Finset ι) :
    IsMaximalZeroCover X₀ J τ S J_part =
      (IsZeroCover X₀ J τ S J_part ∧
       ∀ (S' : Finset ℕ) (J_part' : ℕ → Finset ι),
         IsZeroCover X₀ J τ S' J_part' → S'.card ≤ S.card) := rfl

/-- Characterization of `IsMaximalZeroCover`. -/
@[simp, grind =] lemma isMaximalZeroCover_iff {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι} :
    IsMaximalZeroCover X₀ J τ S J_part ↔
      IsZeroCover X₀ J τ S J_part ∧
      ∀ (S' : Finset ℕ) (J_part' : ℕ → Finset ι),
        IsZeroCover X₀ J τ S' J_part' → S'.card ≤ S.card := .rfl

private lemma exists_nat_reindex_zeroCover {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    {J : Finset ι} {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι}
    (hcov : IsZeroCover X₀ J τ S J_part) :
    ∃ (S' : Finset ℕ) (J_part' : ℕ → Finset ι),
      S'.card = S.card ∧ IsZeroCover X₀ J τ S' J_part' := by
  classical
  let e : ↥S ≃ Fin S.card := (Fintype.equivFin ↥S).trans (finCongr (Fintype.card_coe S))
  let S' : Finset ℕ := Finset.range S.card
  let J_part' : ℕ → Finset ι :=
    fun n ↦ if hn : n < S.card then J_part (e.symm ⟨n, hn⟩).1 else ∅
  have hcard : S'.card = S.card := Finset.card_range S.card
  refine ⟨S', J_part', hcard, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_pos, hcard, Finset.card_pos]; exact hcov.1
  · rw [hcov.2.1]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_coe, S', Finset.mem_range, J_part']
    refine ⟨fun ⟨s, hs, hx⟩ ↦ ⟨(e ⟨s, hs⟩).1, (e ⟨s, hs⟩).2, by simp [(e ⟨s, hs⟩).2, hx]⟩, ?_⟩
    rintro ⟨n, hn, hx⟩
    simp only [hn, ↓reduceDIte] at hx
    exact ⟨(e.symm ⟨n, hn⟩).1, (e.symm ⟨n, hn⟩).2, hx⟩
  · intro n hn i hi j hj
    have hn' : n < S.card := Finset.mem_range.mp hn
    simp only [J_part', hn', ↓reduceDIte] at hi hj
    exact hcov.2.2.1 _ (e.symm ⟨n, hn'⟩).2 i hi j hj
  · intro h2 n₁ hn₁ n₂ hn₂ hne
    have hn₁' : n₁ < S.card := Finset.mem_range.mp hn₁
    have hn₂' : n₂ < S.card := Finset.mem_range.mp hn₂
    simp only [J_part', hn₁', hn₂', ↓reduceDIte]
    have hs_ne : (e.symm ⟨n₁, hn₁'⟩).1 ≠ (e.symm ⟨n₂, hn₂'⟩).1 := fun heq ↦
      hne (congrArg Fin.val (e.symm.injective (Subtype.ext heq)))
    exact hcov.2.2.2 (hcard ▸ h2) _ (e.symm ⟨n₁, hn₁'⟩).2 _ (e.symm ⟨n₂, hn₂'⟩).2 hs_ne

/-- Any `IsZeroCover` over an arbitrary index type `σ'` has cardinality at most that of an
`IsMaximalZeroCover`. -/
theorem IsMaximalZeroCover.card_ge {ι σ σ' : Type*} {X₀ : Matrix.SymmFrobenius P} {J : Finset ι}
    {τ : ι → P → ℝ} {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) {S' : Finset σ'} {J_part' : σ' → Finset ι}
    (hcov' : IsZeroCover X₀ J τ S' J_part') : S'.card ≤ S.card := by
  obtain ⟨Sn, Jn, hcard, hcovn⟩ := exists_nat_reindex_zeroCover hcov'
  exact hcard ▸ hmax.2 Sn Jn hcovn

private lemma isZeroCover_maximalCliques {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) (hJne : J.Nonempty) :
    IsZeroCover X₀ J τ
      (let _ := Classical.propDecidable; J.powerset.filter (IsMaximalZeroClique X₀ J τ)) id := by
  classical
  let M : Finset (Finset ι) := J.powerset.filter (IsMaximalZeroClique X₀ J τ)
  change IsZeroCover X₀ J τ M id
  have hmem_M : ∀ C : Finset ι, C ∈ M ↔ IsMaximalZeroClique X₀ J τ C := fun C ↦ by
    simp only [M, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩
  have hcover_vertex : ∀ j ∈ J, ∃ C ∈ M, j ∈ C := fun j hj ↦ by
    have hsing : IsZeroClique X₀ J τ {j} :=
      ⟨Finset.singleton_subset_iff.mpr hj, Finset.singleton_nonempty j, fun a ha b hb ↦ by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact zeroCompatible_refl hX₀ (hτ j hj)⟩
    obtain ⟨C, hjC, hCmax⟩ := hsing.exists_maximal
    exact ⟨C, (hmem_M C).mpr hCmax, hjC (Finset.mem_singleton_self j)⟩
  obtain ⟨j₀, hj₀⟩ := hJne
  obtain ⟨C₀, hC₀M, -⟩ := hcover_vertex j₀ hj₀
  refine ⟨⟨C₀, hC₀M⟩, ?_, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_coe, Set.mem_iUnion, id_eq]
    refine ⟨fun hj ↦ ?_, fun ⟨C, hCM, hjC⟩ ↦ ((hmem_M C).mp hCM).1.1 hjC⟩
    obtain ⟨C, hCM, hjC⟩ := hcover_vertex j hj
    exact ⟨C, hCM, hjC⟩
  · intro C hCM i hi j hj
    exact ((hmem_M C).mp hCM).1.2.2 i hi j hj
  · intro _ C hCM C' hC'M hne
    have hCmax := (hmem_M C).mp hCM
    have hC'max := (hmem_M C').mp hC'M
    have hnot1 : ¬ C ⊆ C' := fun hsub ↦ hne (hCmax.2 C' hC'max.1 hsub)
    have hnot2 : ¬ C' ⊆ C := fun hsub ↦ hne (hC'max.2 C hCmax.1 hsub).symm
    obtain ⟨x₁, hx₁C, hx₁n⟩ := Finset.not_subset.mp hnot1
    obtain ⟨x₂, hx₂C', hx₂n⟩ := Finset.not_subset.mp hnot2
    refine ⟨⟨x₁, hx₁C, hx₁n⟩, ⟨x₂, hx₂C', hx₂n⟩, fun i₀ hi₀C hi₀n ↦ ?_⟩
    have hi₀J : i₀ ∈ J := hCmax.1.1 hi₀C
    have hnot_cl : ¬ IsZeroClique X₀ J τ (insert i₀ C') := fun hcl ↦
      hi₀n <| (hC'max.2 (insert i₀ C') hcl (Finset.subset_insert i₀ C')) ▸
        Finset.mem_insert_self i₀ C'
    have hex_incomp : ∃ j₀ ∈ C', ¬ ZeroCompatible X₀ (τ j₀) (τ i₀) := by
      by_contra! hall
      apply hnot_cl
      refine ⟨Finset.insert_subset hi₀J hC'max.1.1, Finset.insert_nonempty i₀ C',
        fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with haeq | ha' <;>
        rcases Finset.mem_insert.mp hb with hbeq | hb'
      · rw [haeq, hbeq]; exact zeroCompatible_refl hX₀ (hτ i₀ hi₀J)
      · rw [haeq]
        exact (zeroCompatible_comm hX₀ (hτ i₀ hi₀J) (hτ b (hC'max.1.1 hb'))).mpr (hall b hb')
      · rw [hbeq]; exact hall a ha'
      · exact hC'max.1.2.2 a ha' b hb'
    obtain ⟨j₀, hj₀C', hnot_comp⟩ := hex_incomp
    have hj₀n : j₀ ∉ C := fun hj₀C ↦ hnot_comp (hCmax.1.2.2 j₀ hj₀C i₀ hi₀C)
    rw [zeroCompatible_iff] at hnot_comp
    push Not at hnot_comp
    obtain ⟨k₀, hk₀, hne0⟩ := hnot_comp
    exact ⟨j₀, hj₀C', hj₀n, k₀, hk₀, notMem_zeroAnnihilator_iff.mpr hne0⟩

/-- **Exact maximal-clique characterization of `IsMaximalZeroCover`**: for `X₀ ∈ copositiveCone P`
and nonempty `J` with `∀ j ∈ J, τ j ∈ normZeroSet X₀`, `{J_part s : s ∈ S}` is a maximal cover iff
`J_part` is injective on `S` and its image on `S` is precisely the set of all maximal
zero-compatibility cliques `IsMaximalZeroClique X₀ J τ`. -/
theorem isMaximalZeroCover_iff_maximalCliques {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) (hJne : J.Nonempty) {S : Finset σ}
    {J_part : σ → Finset ι} :
    IsMaximalZeroCover X₀ J τ S J_part ↔
      Set.InjOn J_part (S : Set σ) ∧
      (∀ s ∈ S, IsMaximalZeroClique X₀ J τ (J_part s)) ∧
      (∀ C : Finset ι, IsMaximalZeroClique X₀ J τ C → ∃ s ∈ S, J_part s = C) := by
  classical
  let M : Finset (Finset ι) := J.powerset.filter (IsMaximalZeroClique X₀ J τ)
  have hmem_M : ∀ C : Finset ι, C ∈ M ↔ IsMaximalZeroClique X₀ J τ C := fun C ↦ by
    simp only [M, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩
  have hM_cov : IsZeroCover X₀ J τ M id := isZeroCover_maximalCliques hX₀ hτ hJne
  refine ⟨fun hmax ↦ ?_, fun ⟨hinj, hall_max, hsurj⟩ ↦ ?_⟩
  · have hcov := hmax.1
    choose f hf_sub hf_max using fun s : ↥S ↦ (hcov.isZeroClique hJne s.2).exists_maximal
    have hf_mem : ∀ s : ↥S, f s ∈ M := fun s ↦ (hmem_M (f s)).mpr (hf_max s)
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ hfeq
      by_contra hne
      have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
      have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨s₁.1, s₁.2, s₂.1, s₂.2, hs_ne⟩
      obtain ⟨⟨i₀, hi₀1, hi₀2⟩, -, hsep⟩ := hcov.2.2.2 hcard2 s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
      obtain ⟨j₀, hj₀2, -, k₀, hk₀, hnotM⟩ :=
        hsep i₀ (Finset.mem_coe.mp hi₀1) (Finset.mem_coe.not.mp hi₀2)
      have hi₀_f : i₀ ∈ f s₁ := hf_sub s₁ (Finset.mem_coe.mp hi₀1)
      have hj₀_f : j₀ ∈ f s₁ := hfeq ▸ hf_sub s₂ hj₀2
      exact hnotM ((hf_max s₁).1.2.2 j₀ hj₀_f i₀ hi₀_f hk₀)
    have hle_M : S.card ≤ M.card := by
      rw [← Fintype.card_coe S, ← Fintype.card_coe M]
      exact Fintype.card_le_of_injective (fun s ↦ ⟨f s, hf_mem s⟩) fun s₁ s₂ h ↦
        hf_inj (congrArg Subtype.val h)
    have hge_M : M.card ≤ S.card := hmax.card_ge hM_cov
    have hcard_eq : S.card = M.card := le_antisymm hle_M hge_M
    have hpart_eq_f : ∀ s : ↥S, J_part s.1 = f s := fun s' ↦ by
      refine Finset.Subset.antisymm (hf_sub s') fun x hx_f ↦ ?_
      by_contra hx_not
      have hx_J : x ∈ (J : Set ι) := Finset.mem_coe.mpr ((hf_max s').1.1 hx_f)
      rw [hcov.2.1, Set.mem_iUnion₂] at hx_J
      obtain ⟨s, hsS, hxs⟩ := hx_J
      have hs_ne : s ≠ s'.1 := fun heq ↦ hx_not (heq ▸ Finset.mem_coe.mp hxs)
      have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨s, hsS, s'.1, s'.2, hs_ne⟩
      obtain ⟨-, -, hsep⟩ := hcov.2.2.2 hcard2 s hsS s'.1 s'.2 hs_ne
      obtain ⟨j₀, hj₀s', -, k₀, hk₀, hnotM⟩ := hsep x (Finset.mem_coe.mp hxs) hx_not
      exact hnotM ((hf_max s').1.2.2 j₀ (hf_sub s' hj₀s') x hx_f hk₀)
    have himg_eq : S.image J_part = M := by
      refine Finset.eq_of_subset_of_card_le (fun C hC ↦ ?_) ?_
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hC
        rw [hpart_eq_f ⟨s, hs⟩]
        exact hf_mem ⟨s, hs⟩
      · have hinj_part : Set.InjOn J_part (S : Set σ) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
          have h1 := hpart_eq_f ⟨s₁, hs₁⟩
          have h2 := hpart_eq_f ⟨s₂, hs₂⟩
          exact congrArg Subtype.val (hf_inj (h1.symm.trans (heq.trans h2)))
        rw [Finset.card_image_of_injOn hinj_part, hcard_eq]
    refine ⟨fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun s hs ↦ hpart_eq_f ⟨s, hs⟩ ▸ hf_max ⟨s, hs⟩,
      fun C hC ↦ ?_⟩
    · have h1 := hpart_eq_f ⟨s₁, hs₁⟩
      have h2 := hpart_eq_f ⟨s₂, hs₂⟩
      exact congrArg Subtype.val (hf_inj (h1.symm.trans (heq.trans h2)))
    · have hCM : C ∈ S.image J_part := himg_eq ▸ (hmem_M C).mpr hC
      exact Finset.mem_image.mp hCM
  · have himg : S.image J_part = M := by
      ext C
      rw [Finset.mem_image, hmem_M]
      exact ⟨fun ⟨s, hs, hEq⟩ ↦ hEq ▸ hall_max s hs, hsurj C⟩
    have hcard_eq : S.card = M.card := by
      rw [← himg, Finset.card_image_of_injOn hinj]
    have hcov_S : IsZeroCover X₀ J τ S J_part := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Finset.card_pos, hcard_eq, Finset.card_pos]; exact hM_cov.1
      · rw [hM_cov.2.1]
        ext x
        simp only [Set.mem_iUnion, Finset.mem_coe, id_eq]
        refine ⟨?_, fun ⟨s, hs, hxs⟩ ↦
          ⟨J_part s, himg ▸ Finset.mem_image_of_mem J_part hs, hxs⟩⟩
        rintro ⟨C, hCM, hxC⟩
        obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp (himg ▸ hCM)
        exact ⟨s, hs, hEq ▸ hxC⟩
      · intro s hs i hi j hj
        exact (hall_max s hs).1.2.2 i hi j hj
      · intro h2 s hs s' hs' hne
        have hJs_M : J_part s ∈ M := (hmem_M _).mpr (hall_max s hs)
        have hJs'_M : J_part s' ∈ M := (hmem_M _).mpr (hall_max s' hs')
        have hJne' : J_part s ≠ J_part s' := fun heq ↦ hne (hinj hs hs' heq)
        exact hM_cov.2.2.2 (hcard_eq ▸ h2) (J_part s) hJs_M (J_part s') hJs'_M hJne'
    refine ⟨hcov_S, fun S' J_part' hcov' ↦ ?_⟩
    choose g hg_sub hg_max using fun s : ↥S' ↦ (hcov'.isZeroClique hJne s.2).exists_maximal
    have hg_inj : Function.Injective (fun s : ↥S' ↦ (⟨g s, (hmem_M _).mpr (hg_max s)⟩ : ↥M)) := by
      intro s₁ s₂ hgeq
      have hgeq' : g s₁ = g s₂ := congrArg Subtype.val hgeq
      by_contra hne
      have hs_ne : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
      have hcard2 : 2 ≤ S'.card := Finset.one_lt_card.mpr ⟨s₁.1, s₁.2, s₂.1, s₂.2, hs_ne⟩
      obtain ⟨⟨i₀, hi₀1, hi₀2⟩, -, hsep⟩ := hcov'.2.2.2 hcard2 s₁.1 s₁.2 s₂.1 s₂.2 hs_ne
      obtain ⟨j₀, hj₀2, -, k₀, hk₀, hnotM⟩ :=
        hsep i₀ (Finset.mem_coe.mp hi₀1) (Finset.mem_coe.not.mp hi₀2)
      exact hnotM ((hg_max s₁).1.2.2 j₀ (hgeq' ▸ hg_sub s₂ hj₀2) i₀
        (hg_sub s₁ (Finset.mem_coe.mp hi₀1)) hk₀)
    rw [hcard_eq, ← Fintype.card_coe S', ← Fintype.card_coe M]
    exact Fintype.card_le_of_injective _ hg_inj

/-- Every nonempty vertex indexing of `normZeroSet X₀` (`X₀ ∈ copositiveCone P`) admits a
canonical `ℕ`-indexed maximal cover satisfying conditions **a)**–**c)**. -/
theorem exists_maximalZeroCover_nat {ι : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) (hne : (normZeroSet X₀).Nonempty) :
    ∃ (S : Finset ℕ) (J_part : ℕ → Finset ι), IsMaximalZeroCover X₀ J τ S J_part := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  let M : Finset (Finset ι) := J.powerset.filter (IsMaximalZeroClique X₀ J τ)
  have hM_cov : IsZeroCover X₀ J τ M id := isZeroCover_maximalCliques hX₀ hτ hJne
  have hM_max : IsMaximalZeroCover X₀ J τ M id := by
    rw [isMaximalZeroCover_iff_maximalCliques hX₀ hτ hJne]
    refine ⟨Set.injOn_id _, fun C hCM ↦ (Finset.mem_filter.mp hCM).2, fun C hC ↦ ⟨C, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1.1, hC⟩
  obtain ⟨S, J_part, hcard, hcov⟩ := exists_nat_reindex_zeroCover hM_cov
  exact ⟨S, J_part, hcov, fun S' J_part' hcov' ↦ hcard ▸ hM_max.2 S' J_part' hcov'⟩

/-- Every `IsZeroClique` is contained in `J_part s` for some `s ∈ S` of an `IsMaximalZeroCover`. -/
theorem IsMaximalZeroCover.exists_subset_part_of_isZeroClique {ι σ : Type*}
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) {C : Finset ι} (hC : IsZeroClique X₀ J τ C) :
    ∃ s ∈ S, C ⊆ J_part s := by
  have hJne : J.Nonempty := hC.2.1.mono hC.1
  obtain ⟨M, hCM, hMmax⟩ := hC.exists_maximal
  obtain ⟨-, -, hsurj⟩ := (isMaximalZeroCover_iff_maximalCliques hX₀ hτ hJne).mp hmax
  obtain ⟨s, hs, rfl⟩ := hsurj M hMmax
  exact ⟨s, hs, hCM⟩

/-- Every face `normZeroFace τ J_part s` (`s ∈ S`) of an `IsZeroCover` is contained in
`normZeroSet X₀`. -/
theorem normZeroFace_subset_normZeroSet {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι} {τ : ι → P → ℝ}
    (hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀) {S : Finset σ} {J_part : σ → Finset ι}
    (hcov : IsZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S) :
    normZeroFace τ J_part s ⊆ normZeroSet X₀ := by
  intro t ht
  obtain ⟨w, hw₀, hw₁, rfl⟩ := mem_convexHull_image_finset_iff.mp ht
  have hsubJ : J_part s ⊆ J := hcov.part_subset hs
  have htsimp : (∑ j ∈ J_part s, w j • τ j) ∈ Optimization.piStdSimplex P := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw₀ j hj) ((hτ j (hsubJ hj)).1.1 k)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ j ∈ J_part s, ∑ k : P, w j * τ j k
        _ = ∑ j ∈ J_part s, w j * ∑ k : P, τ j k :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j ∈ J_part s, w j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [(hτ j (hsubJ hj)).1.2, mul_one]
        _ = 1 := hw₁
  refine ⟨htsimp, ?_⟩
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [sum_dotProduct]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcomp : ZeroCompatible X₀ (τ i) (τ j) := hcov.2.2.1 s hs i hi j hj
  rw [(zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ i (hsubJ hi)) (hτ j (hsubJ hj))).mp hcomp,
    mul_zero, mul_zero]

/-- **Face union decomposition of $T_a(X^0)$**: for `X₀ ∈ copositiveCone P`, vertex indexing
`(J, τ)`, and maximal cover `(S, J_part)`, `normZeroSet X₀` equals
$\bigcup_{s \in S} T_a(s, X^0)$. -/
theorem normZeroSet_eq_biUnion_normZeroFace {ι σ : Type*} {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) {J : Finset ι}
    {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) :
    normZeroSet X₀ = ⋃ s ∈ S, normZeroFace τ J_part s := by
  classical
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  refine Subset.antisymm (fun t ht ↦ ?_)
    (Set.iUnion₂_subset fun s hs ↦ normZeroFace_subset_normZeroSet hX₀ hτ hmax.1 hs)
  have ht_conv : t ∈ convexHull ℝ (τ '' (J : Set ι)) := by
    rw [hJ.2, convexHull_zeroVertexSet hX₀]
    exact subset_convexHull ℝ _ ht
  obtain ⟨w, hw₀, hw₁, hw_eq⟩ := mem_convexHull_image_finset_iff.mp ht_conv
  let J₀ : Finset ι := J.filter fun j ↦ 0 < w j
  have hw_sum_J₀ : ∑ j ∈ J₀, w j = 1 := by
    rw [← hw₁]
    refine Finset.sum_subset (Finset.filter_subset _ J) fun j hj hj0 ↦ ?_
    have hle : w j ≤ 0 := not_lt.mp fun hpos ↦ hj0 (Finset.mem_filter.mpr ⟨hj, hpos⟩)
    exact le_antisymm hle (hw₀ j hj)
  have hJ₀_ne : J₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw_sum_J₀
  have ht_eq_J₀ : ∑ j ∈ J₀, w j • τ j = t := by
    rw [← hw_eq]
    refine Finset.sum_subset (Finset.filter_subset _ J) fun j hj hj0 ↦ ?_
    have hle : w j ≤ 0 := not_lt.mp fun hpos ↦ hj0 (Finset.mem_filter.mpr ⟨hj, hpos⟩)
    rw [le_antisymm hle (hw₀ j hj), zero_smul]
  have hJ₀_cl : IsZeroClique X₀ J τ J₀ := by
    refine ⟨Finset.filter_subset _ J, hJ₀_ne, fun i hi j hj ↦ ?_⟩
    obtain ⟨hiJ, hwi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjJ, hwj⟩ := Finset.mem_filter.mp hj
    rw [zeroCompatible_iff_dotProduct_eq_zero hX₀ (hτ i hiJ) (hτ j hjJ)]
    have hexp : ∑ a ∈ J₀, ∑ b ∈ J₀, (w a * w b) * (τ a ⬝ᵥ (X₀.toMatrix *ᵥ τ b)) = 0 := by
      rw [← ht.2, ← ht_eq_J₀, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_symm_comm X₀ (τ b) (τ a)]
      ring
    have hnonneg : ∀ a ∈ J₀, ∀ b ∈ J₀,
        0 ≤ (w a * w b) * (τ a ⬝ᵥ (X₀.toMatrix *ᵥ τ b)) := fun a ha b hb ↦ by
      have haJ := (Finset.mem_filter.mp ha).1
      have hbJ := (Finset.mem_filter.mp hb).1
      have hXb := mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
        (hτ b hbJ).1.1 (hτ b hbJ).2
      exact mul_nonneg (mul_nonneg (hw₀ a haJ) (hw₀ b hbJ))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg ((hτ a haJ).1.1 k) (hXb k))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      Finset.sum_nonneg fun b hb ↦ hnonneg a ha b hb).mp hexp i hi
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦ hnonneg i hi b hb).mp hall j hj
    exact (mul_eq_zero.mp hij).resolve_left (mul_pos hwi hwj).ne'
  obtain ⟨s, hs, hJ₀_sub⟩ := hmax.exists_subset_part_of_isZeroClique hX₀ hτ hJ₀_cl
  refine Set.mem_iUnion₂.mpr ⟨s, hs, mem_convexHull_image_finset_iff.mpr ?_⟩
  refine ⟨fun j ↦ if j ∈ J₀ then w j else 0, fun j _ ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hj0
    · exact (Finset.mem_filter.mp hj0).2.le
    · exact le_rfl
  · rw [← hw_sum_J₀, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ₀_sub]
  · rw [← ht_eq_J₀]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hJ₀_sub]

end MaximalZeroCover

end Papers.arxiv_2404_17375
