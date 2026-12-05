module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2403_17028.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic Affine Spaces, Hulls, Subspaces, and the Affine Group `GA(n, D)`

This file builds the affine $\mathbb{D}$-space infrastructure on $\mathbb{D}^n = \text{Fin } n \to
\text{DyadicRat}$ and embeds it faithfully into $\mathbb{R}^n$:

1. **Faithful embedding $\mathbb{D}^n \hookrightarrow \mathbb{R}^n$ (`dyadicToRealVec`)**:
   injectivity, linearity/affinity over $\mathbb{D}$, preservation of midpoint combinations,
   linear independence invariance (`linearIndependent_dyadicToRealVec_iff`), and affine
   independence invariance (`affineIndependent_dyadicToRealVec_iff`).
2. **Dyadic affine subspaces and affine $\mathbb{D}$-hulls (`dyadicAffineHull`)**:
   affine $\mathbb{D}$-subspaces of $\mathbb{D}^n$, affine $\mathbb{D}$-hulls vs. affine
   $\mathbb{R}$-hulls, classification of 1-dimensional affine $\mathbb{D}$-subspaces of
   $\mathbb{D}$ as $m\mathbb{D} + c$ with $2^k\mathbb{D} = \mathbb{D}$ and
   $2^k(2l+1)\mathbb{D} = (2l+1)\mathbb{D}$ (Section 2.1), and PID-basis freeness of every
   submodule of $\mathbb{D}^n$ (`Submodule.basisOfPid`).
3. **Algebraic vs. geometric dyadic convex sets**:
   the real convex hull $\mathrm{conv}_{\mathbb{R}}(C)$ (`realConvHull`), the dyadic
   convex hull $\mathrm{conv}_{\mathbb{D}}(C) = \mathrm{conv}_{\mathbb{R}}(C) \cap
   \mathbb{D}^n$ (`dyadicConvHull`), the $A$-convex hull $\mathrm{conv}_A(C) =
   \mathrm{conv}_{\mathbb{R}}(C) \cap A$ (`subspaceConvHull`), and the dimension of an
   algebraic dyadic convex set (`dyadicDim`).
4. **The dyadic affine group $\mathrm{GA}(n, \mathbb{D})$**:
   affine equivalences of $\mathbb{D}^n$, unique extension to affine automorphisms of
   $\mathbb{R}^n$ (`dyadicAffineEquivToReal`), preservation of midpoint operations, real convex
   hulls, and geometricity, together with algebraic and geometric dyadic simplices.

## Main declarations

- `dyadicToRealVec`, `dyadicToRealAffine`, `realConvHull`, `dyadicConvHull`, `subspaceConvHull`
- `dyadicAffineHull`, `dyadicDim`
- `dyadicAffineEquivToReal`, `exists_affineEquiv_dyadicSubspace`
- `exists_two_pow_mul_odd`, `submodule_dyadicRat_eq_span_odd`
- `stdDyadicSimplex`, `algebraicSimplexMap`, `realAffineEquiv_of_dyadicSimplex`

## Source correspondence

Formalizes Section 2.1, Section 2.2, Section 2.4 (`L:subsimpl`, `C:subsimpl`, `L:simp`,
`C:geomsiml`), and Section 2.5 of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Embedding `Fin n → DyadicRat` into `Fin n → ℝ` -/

/-- `FaithfulSMul DyadicRat ℝ`, since `dyadicToReal` is injective. -/
instance instFaithfulSMulDyadicRatReal : FaithfulSMul DyadicRat ℝ :=
  (faithfulSMul_iff_algebraMap_injective DyadicRat ℝ).mpr dyadicToReal_injective

/-- Coordinatewise embedding of $\mathbb{D}^n$ into $\mathbb{R}^n$ as a $\mathbb{D}$-linear
map. -/
noncomputable def dyadicToRealVec (n : ℕ) : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin n → ℝ) where
  toFun x i := dyadicToReal (x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    change dyadicToReal (r * x i) = r • dyadicToReal (x i)
    rw [map_mul, Algebra.smul_def]
    rfl

/-- Unfolding `dyadicToRealVec`. -/
theorem dyadicToRealVec_def (n : ℕ) (x : Fin n → DyadicRat) (i : Fin n) :
    dyadicToRealVec n x i = dyadicToReal (x i) := rfl

@[simp, grind =]
theorem dyadicToRealVec_apply (n : ℕ) (x : Fin n → DyadicRat) (i : Fin n) :
    dyadicToRealVec n x i = dyadicToReal (x i) := rfl

/-- `dyadicToRealVec n` is injective. -/
theorem dyadicToRealVec_injective (n : ℕ) : Function.Injective (dyadicToRealVec n) := by
  intro x y h
  ext i
  exact congrArg (fun d : DyadicRat ↦ (d : ℚ)) (dyadicToReal_injective (congrFun h i))

/-- Reinterpret `dyadicToRealVec n` as a $\mathbb{D}$-affine map. -/
noncomputable def dyadicToRealAffine (n : ℕ) : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin n → ℝ) :=
  (dyadicToRealVec n).toAffineMap

@[simp, grind =]
theorem dyadicToRealAffine_apply (n : ℕ) (x : Fin n → DyadicRat) :
    dyadicToRealAffine n x = dyadicToRealVec n x := rfl

theorem dyadicToRealAffine_injective (n : ℕ) :
    Function.Injective (dyadicToRealAffine n) :=
  dyadicToRealVec_injective n

/-- `dyadicToRealVec n` commutes with `dyadicMid` (which agrees with `midpoint ℝ` in `ℝ^n`). -/
theorem dyadicToRealVec_map_dyadicMid {n : ℕ} (x y : Fin n → DyadicRat) :
    let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
    dyadicToRealVec n (dyadicMid x y) =
      midpoint ℝ (dyadicToRealVec n x) (dyadicToRealVec n y) := by
  let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
  ext i
  exact dyadicToRealVec_dyadicMid x y i

/-- A `DyadicGroupoid` in `Fin n → ℝ` induced by `convex ℝ`. -/
noncomputable def convexRealToDyadicGroupoid {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) : DyadicGroupoid (Fin n → ℝ) where
  carrier := C
  mid_mem' {x y} hx hy := by
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    have hmem := hC hx hy h12 h12 hsum
    change dyadicHalf • (x + y) ∈ C
    have hhalf : (algebraMap DyadicRat ℝ) dyadicHalf = 1 / 2 := by
      change ((dyadicHalf : ℚ) : ℝ) = 1 / 2
      rw [coe_dyadicHalf]
      norm_num
    have hsm : dyadicHalf • (x + y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      ext i
      change (algebraMap DyadicRat ℝ) dyadicHalf * (x i + y i) =
        (1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * y i
      rw [hhalf]
      ring
    rwa [hsm]

/-- Linear independence over `DyadicRat` in `Fin n → DyadicRat` is equivalent to linear
independence over `ℝ` in `Fin n → ℝ`. -/
theorem linearIndependent_dyadicToRealVec_iff {n : ℕ} {ι : Type*}
    (v : ι → Fin n → DyadicRat) :
    LinearIndependent ℝ (fun i ↦ dyadicToRealVec n (v i)) ↔ LinearIndependent DyadicRat v := by
  have hcomp : (fun i ↦ dyadicToRealVec n (v i)) = (fun i ↦ algebraMap DyadicRat ℝ ∘ v i) := by
    ext i j
    rfl
  rw [hcomp]
  exact linearIndependent_algebraMap_comp_iff (R := DyadicRat) (S := ℝ)

/-- Affine independence over `DyadicRat` in `Fin n → DyadicRat` is equivalent to affine
independence over `ℝ` in `Fin n → ℝ`. -/
theorem affineIndependent_dyadicToRealVec_iff {n : ℕ} {ι : Type*}
    (p : ι → Fin n → DyadicRat) :
    AffineIndependent ℝ (fun i ↦ dyadicToRealVec n (p i)) ↔ AffineIndependent DyadicRat p := by
  constructor
  · intro h
    by_cases hι : IsEmpty ι
    · exact affineIndependent_of_subsingleton DyadicRat p
    · rw [not_isEmpty_iff] at hι
      obtain ⟨i₀⟩ := hι
      rw [affineIndependent_iff_linearIndependent_vsub DyadicRat p i₀]
      rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i ↦ dyadicToRealVec n (p i)) i₀] at h
      have hsub : (fun i : {x // x ≠ i₀} ↦ dyadicToRealVec n (p i -ᵥ p i₀)) =
          (fun i : {x // x ≠ i₀} ↦ dyadicToRealVec n (p i) -ᵥ dyadicToRealVec n (p i₀)) := by
        ext i j
        simp [vsub_eq_sub]
      rw [← hsub] at h
      exact (linearIndependent_dyadicToRealVec_iff _).mp h
  · intro h
    by_cases hι : IsEmpty ι
    · exact affineIndependent_of_subsingleton ℝ _
    · rw [not_isEmpty_iff] at hι
      obtain ⟨i₀⟩ := hι
      rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun i ↦ dyadicToRealVec n (p i)) i₀]
      rw [affineIndependent_iff_linearIndependent_vsub DyadicRat p i₀] at h
      have hsub : (fun i : {x // x ≠ i₀} ↦ dyadicToRealVec n (p i -ᵥ p i₀)) =
          (fun i : {x // x ≠ i₀} ↦ dyadicToRealVec n (p i) -ᵥ dyadicToRealVec n (p i₀)) := by
        ext i j
        simp [vsub_eq_sub]
      rw [← hsub]
      exact (linearIndependent_dyadicToRealVec_iff _).mpr h

/-! ### Affine subspaces of `Fin n → DyadicRat`, 1D ideals, and PID bases -/

/-- The affine $\mathbb{D}$-hull of $S \subseteq \mathbb{D}^n$. -/
abbrev dyadicAffineHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    AffineSubspace DyadicRat (Fin n → DyadicRat) :=
  affineSpan DyadicRat S

/-- The real convex hull $\mathrm{conv}_{\mathbb{R}}(S) \subseteq \mathbb{R}^n$ of a subset
$S \subseteq \mathbb{D}^n$. -/
noncomputable def realConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) : Set (Fin n → ℝ) :=
  convexHull ℝ (dyadicToRealVec n '' S)

theorem realConvHull_def {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    realConvHull S = convexHull ℝ (dyadicToRealVec n '' S) := rfl

/-- The geometric dyadic convex hull $\mathrm{conv}_{\mathbb{D}}(S) =
\mathrm{conv}_{\mathbb{R}}(S) \cap \mathbb{D}^n$ inside $\mathbb{D}^n$. -/
noncomputable def dyadicConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    Set (Fin n → DyadicRat) :=
  (dyadicToRealVec n) ⁻¹' realConvHull S

theorem dyadicConvHull_def {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    dyadicConvHull S = (dyadicToRealVec n) ⁻¹' realConvHull S := rfl

@[simp, grind =]
theorem mem_dyadicConvHull_iff {n : ℕ} {S : Set (Fin n → DyadicRat)} {x : Fin n → DyadicRat} :
    x ∈ dyadicConvHull S ↔ dyadicToRealVec n x ∈ realConvHull S := Iff.rfl

/-- The $A$-convex hull $\mathrm{conv}_A(S) = \mathrm{conv}_{\mathbb{R}}(S) \cap A$
for an affine $\mathbb{D}$-subspace $A \le \mathbb{D}^n$. -/
noncomputable def subspaceConvHull {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (S : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat) :=
  dyadicConvHull S ∩ (A : Set (Fin n → DyadicRat))

theorem subspaceConvHull_def {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (S : Set (Fin n → DyadicRat)) :
    subspaceConvHull A S = dyadicConvHull S ∩ (A : Set (Fin n → DyadicRat)) := rfl

@[simp, grind =]
theorem mem_subspaceConvHull_iff {n : ℕ} {A : AffineSubspace DyadicRat (Fin n → DyadicRat)}
    {S : Set (Fin n → DyadicRat)} {x : Fin n → DyadicRat} :
    x ∈ subspaceConvHull A S ↔ x ∈ dyadicConvHull S ∧ x ∈ A := Iff.rfl

/-- Every element of `dyadicClosure S` lies in `dyadicConvHull S` and in `dyadicAffineHull S`. -/
theorem dyadicClosure_subset_dyadicConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    (dyadicClosure S : Set (Fin n → DyadicRat)) ⊆ dyadicConvHull S := by
  intro x hx
  rw [mem_dyadicConvHull_iff, realConvHull_def]
  refine dyadicClosure_induction (S := S)
    (p := fun y ↦ dyadicToRealVec n y ∈ convexHull ℝ (dyadicToRealVec n '' S))
    (fun y hy ↦ subset_convexHull ℝ _ ⟨y, hy, rfl⟩)
    (fun a b ha hb ↦ ?_) hx
  let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
  rw [dyadicToRealVec_map_dyadicMid, midpoint_eq_smul_add (R := ℝ), invOf_eq_inv]
  have hsm : (2⁻¹ : ℝ) • (dyadicToRealVec n a + dyadicToRealVec n b) =
      (1 / 2 : ℝ) • dyadicToRealVec n a + (1 / 2 : ℝ) • dyadicToRealVec n b := by
    ext i; simp; ring
  rw [hsm]
  exact (convex_convexHull ℝ (dyadicToRealVec n '' S)) ha hb (by norm_num) (by norm_num)
    (by norm_num)

theorem dyadicClosure_subset_dyadicAffineHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    (dyadicClosure S : Set (Fin n → DyadicRat)) ⊆
      (dyadicAffineHull S : Set (Fin n → DyadicRat)) := by
  intro x hx
  refine dyadicClosure_induction (S := S)
    (p := fun y ↦ y ∈ dyadicAffineHull S)
    (fun y hy ↦ subset_affineSpan DyadicRat S hy)
    (fun a b ha hb ↦ ?_) hx
  rw [dyadicMid_eq_affineCombo]
  have h : (1 - dyadicHalf) • a + dyadicHalf • b = AffineMap.lineMap a b dyadicHalf := by
    rw [AffineMap.lineMap_apply_module]
  rw [h]
  exact AffineMap.lineMap_mem dyadicHalf ha hb

/-- In `Fin n → DyadicRat`, `dyadicConvHull S` is itself a `DyadicGroupoid`. -/
noncomputable def dyadicConvHullGroupoid {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    DyadicGroupoid (Fin n → DyadicRat) where
  carrier := dyadicConvHull S
  mid_mem' {x y} hx hy := by
    change dyadicToRealVec n (dyadicMid x y) ∈ convexHull ℝ (dyadicToRealVec n '' S)
    have hx' : dyadicToRealVec n x ∈ convexHull ℝ (dyadicToRealVec n '' S) := hx
    have hy' : dyadicToRealVec n y ∈ convexHull ℝ (dyadicToRealVec n '' S) := hy
    let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
    rw [dyadicToRealVec_map_dyadicMid, midpoint_eq_smul_add (R := ℝ), invOf_eq_inv]
    have hsm : (2⁻¹ : ℝ) • (dyadicToRealVec n x + dyadicToRealVec n y) =
        (1 / 2 : ℝ) • dyadicToRealVec n x + (1 / 2 : ℝ) • dyadicToRealVec n y := by
      ext i; simp; ring
    rw [hsm]
    exact (convex_convexHull ℝ (dyadicToRealVec n '' S)) hx' hy'
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Every `subspaceConvHull A S` is a `DyadicGroupoid` inside `Fin n → DyadicRat`. -/
noncomputable def subspaceConvHullGroupoid {n : ℕ}
    (A : AffineSubspace DyadicRat (Fin n → DyadicRat)) (S : Set (Fin n → DyadicRat)) :
    DyadicGroupoid (Fin n → DyadicRat) where
  carrier := subspaceConvHull A S
  mid_mem' {x y} hx hy := by
    have hx1 : x ∈ dyadicConvHullGroupoid S := hx.1
    have hy1 : y ∈ dyadicConvHullGroupoid S := hy.1
    refine ⟨(dyadicConvHullGroupoid S).mid_mem hx1 hy1, ?_⟩
    rw [dyadicMid_eq_affineCombo]
    have h : (1 - dyadicHalf) • x + dyadicHalf • y = AffineMap.lineMap x y dyadicHalf := by
      rw [AffineMap.lineMap_apply_module]
    rw [h]
    exact AffineMap.lineMap_mem dyadicHalf hx.2 hy.2

/-- A subset `C` of `Fin n → DyadicRat` is **geometric** if `C = dyadicConvHull C`. -/
def IsGeometricDyadic {n : ℕ} (C : Set (Fin n → DyadicRat)) : Prop :=
  C = dyadicConvHull C

theorem isGeometricDyadic_def {n : ℕ} (C : Set (Fin n → DyadicRat)) :
    IsGeometricDyadic C = (C = dyadicConvHull C) := rfl

@[simp, grind =]
theorem isGeometricDyadic_iff {n : ℕ} {C : Set (Fin n → DyadicRat)} :
    IsGeometricDyadic C ↔ C = dyadicConvHull C := Iff.rfl

/-- `IsGeometricDyadic C` is equivalent to `C = (dyadicToRealVec n) ⁻¹' K` for some real convex
set `K ⊆ Fin n → ℝ`. -/
theorem isGeometricDyadic_iff_exists_convex {n : ℕ} {C : Set (Fin n → DyadicRat)} :
    IsGeometricDyadic C ↔ ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧ C = (dyadicToRealVec n) ⁻¹' K := by
  constructor
  · intro hC
    exact ⟨realConvHull C, convex_convexHull ℝ (dyadicToRealVec n '' C), hC⟩
  · rintro ⟨K, hK, rfl⟩
    apply Set.Subset.antisymm
    · intro x hx
      rw [mem_dyadicConvHull_iff, realConvHull_def]
      exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    · intro x hx
      rw [mem_dyadicConvHull_iff, realConvHull_def] at hx
      have hsub : dyadicToRealVec n '' ((dyadicToRealVec n) ⁻¹' K) ⊆ K :=
        Set.image_preimage_subset _ K
      have hconv : convexHull ℝ (dyadicToRealVec n '' ((dyadicToRealVec n) ⁻¹' K)) ⊆ K :=
        convexHull_min hsub hK
      exact hconv hx

/-- Every geometric dyadic convex set is closed under `dyadicMid`, hence forms a `DyadicGroupoid`.
-/
theorem IsGeometricDyadic.mid_mem {n : ℕ} {C : Set (Fin n → DyadicRat)}
    (hC : IsGeometricDyadic C) {x y : Fin n → DyadicRat} (hx : x ∈ C) (hy : y ∈ C) :
    dyadicMid x y ∈ C := by
  have hx' : x ∈ dyadicConvHullGroupoid C := by change x ∈ dyadicConvHull C; rwa [← hC]
  have hy' : y ∈ dyadicConvHullGroupoid C := by change y ∈ dyadicConvHull C; rwa [← hC]
  have hmid : dyadicMid x y ∈ dyadicConvHullGroupoid C :=
    (dyadicConvHullGroupoid C).mid_mem hx' hy'
  change dyadicMid x y ∈ dyadicConvHull C at hmid
  rwa [hC]

/-- Every `dyadicConvHull S` is geometric (since
`realConvHull (dyadicConvHull S) = realConvHull S`). -/
theorem realConvHull_dyadicConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    realConvHull (dyadicConvHull S) = realConvHull S := by
  apply Set.Subset.antisymm
  · rw [realConvHull_def]
    refine convexHull_min ?_ (convex_convexHull ℝ (dyadicToRealVec n '' S))
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  · rw [realConvHull_def, realConvHull_def]
    refine convexHull_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_convexHull ℝ _ ⟨x, hx, rfl⟩, rfl⟩

theorem isGeometricDyadic_dyadicConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    IsGeometricDyadic (dyadicConvHull S) := by
  rw [isGeometricDyadic_def, dyadicConvHull_def]
  change dyadicConvHull S = dyadicToRealVec n ⁻¹' realConvHull (dyadicConvHull S)
  rw [realConvHull_dyadicConvHull]
  rfl

/-- For a `DyadicGroupoid` `C` in `Fin n → DyadicRat`, `realConvHull C` equals the real convex
hull of any generating set `S` when `C = dyadicClosure S`. -/
theorem realConvHull_dyadicClosure {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    realConvHull (dyadicClosure S : Set (Fin n → DyadicRat)) = realConvHull S := by
  apply Set.Subset.antisymm
  · rw [realConvHull_def]
    refine convexHull_min ?_ (convex_convexHull ℝ (dyadicToRealVec n '' S))
    rintro _ ⟨x, hx, rfl⟩
    exact dyadicClosure_subset_dyadicConvHull S hx
  · rw [realConvHull_def, realConvHull_def]
    exact convexHull_mono (Set.image_mono (subset_dyadicClosure S))

theorem dyadicConvHull_dyadicClosure {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    dyadicConvHull (dyadicClosure S : Set (Fin n → DyadicRat)) = dyadicConvHull S := by
  rw [dyadicConvHull_def, dyadicConvHull_def, realConvHull_dyadicClosure]

/-! ### Ideals and affine subspaces of `DyadicRat` (Section 2.1) -/

/-- Every positive natural number factors as $2^k (2l + 1)$. -/
theorem exists_two_pow_mul_odd {m : ℕ} (hm : 0 < m) :
    ∃ k l : ℕ, m = 2 ^ k * (2 * l + 1) := by
  let k := Nat.factorization m 2
  have hdvd : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this; simp at hq; omega
  have hnot2 : ¬ 2 ∣ q := by
    intro h2
    have hpow : 2 ^ (k + 1) ∣ m := by
      rw [hq, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm.ne').mp hpow
    omega
  have hodd : q % 2 = 1 := by omega
  have hq_eq : q = 2 * (q / 2) + 1 := by omega
  refine ⟨k, q / 2, ?_⟩
  calc m = 2 ^ k * q := hq
    _ = 2 ^ k * (2 * (q / 2) + 1) := by rw [← hq_eq]

/-- Multiplying `DyadicRat` by $2^k$ is surjective on `DyadicRat`, i.e., $2^k \mathbb{D} =
\mathbb{D}$. -/
theorem two_pow_smul_dyadicRat_eq_top (k : ℕ) :
    (Submodule.span DyadicRat {((2 : DyadicRat) ^ k)} : Submodule DyadicRat DyadicRat) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Submodule.mem_span_singleton]
  refine ⟨x * dyadicHalf ^ k, ?_⟩
  rw [smul_eq_mul, mul_assoc, mul_comm (dyadicHalf ^ k), ← mul_pow, two_mul_dyadicHalf,
    one_pow, mul_one]

/-- In `DyadicRat`, $(2^k (2l + 1)) \mathbb{D} = (2l + 1) \mathbb{D}$. -/
theorem two_pow_mul_odd_span_eq (k l : ℕ) :
    (Submodule.span DyadicRat {(((2 ^ k * (2 * l + 1) : ℕ) : DyadicRat))} :
      Submodule DyadicRat DyadicRat) =
    Submodule.span DyadicRat {(((2 * l + 1 : ℕ) : DyadicRat))} := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨((2 : DyadicRat) ^ k), ?_⟩
    push_cast
    rw [smul_eq_mul]
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨dyadicHalf ^ k, ?_⟩
    push_cast
    rw [smul_eq_mul, ← mul_assoc, ← mul_pow, dyadicHalf_mul_two, one_pow, one_mul]

/-- Every nonzero submodule (ideal) of `DyadicRat` is generated by a positive odd integer $m$. -/
theorem submodule_dyadicRat_eq_span_odd (I : Submodule DyadicRat DyadicRat) (hI : I ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 1 ∧ I = Submodule.span DyadicRat {(m : DyadicRat)} := by
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  have hg0 : g ≠ 0 := by
    intro h0
    apply hI
    rw [hg, h0, Submodule.span_zero_singleton]
  obtain ⟨a, k, ha⟩ := exists_int_div_two_pow g
  have ha0 : a ≠ 0 := by
    intro h0
    apply hg0
    apply Subtype.ext
    rw [ha, h0]
    simp
  let m0 : ℕ := a.natAbs
  have hm0_pos : 0 < m0 := Int.natAbs_pos.mpr ha0
  obtain ⟨r, l, hm0_eq⟩ := exists_two_pow_mul_odd hm0_pos
  refine ⟨2 * l + 1, by omega, by omega, ?_⟩
  rw [hg]
  have hgen_unit : (Submodule.span DyadicRat {g} : Submodule DyadicRat DyadicRat) =
      Submodule.span DyadicRat {((m0 : ℕ) : DyadicRat)} := by
    let u0 : DyadicRatˣ := ⟨dyadicHalf, 2, dyadicHalf_mul_two, two_mul_dyadicHalf⟩
    let sgn : DyadicRatˣ := if 0 ≤ a then 1 else -1
    let u : DyadicRatˣ := sgn * u0 ^ k
    have hg_eq : g = (u : DyadicRat) * (m0 : DyadicRat) := by
      apply Subtype.ext
      change (g : ℚ) = ((u : DyadicRat) : ℚ) * ((m0 : ℕ) : ℚ)
      rw [ha]
      by_cases h : 0 ≤ a
      · have hsgn : (sgn : DyadicRat) = 1 := by simp [sgn, ite_eq_left h]
        have hm0q : ((m0 : ℕ) : ℚ) = (a : ℚ) := by
          have : (m0 : ℤ) = a := Int.natAbs_of_nonneg h
          exact_mod_cast this
        simp only [u, Units.val_mul, Units.val_pow_eq_pow_val, hsgn, one_mul]
        push_cast
        rw [show (u0 : DyadicRat) = dyadicHalf from rfl, coe_dyadicHalf, one_div, inv_pow,
          hm0q, div_eq_mul_inv, mul_comm]
      · have hlt : a < 0 := lt_of_not_ge h
        have hsgn : (sgn : DyadicRat) = -1 := by simp [sgn, ite_eq_right h]
        have hm0q : ((m0 : ℕ) : ℚ) = -(a : ℚ) := by
          have : (m0 : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hlt.le
          exact_mod_cast this
        simp only [u, Units.val_mul, Units.val_pow_eq_pow_val, hsgn]
        push_cast
        rw [show (u0 : DyadicRat) = dyadicHalf from rfl, coe_dyadicHalf, one_div, inv_pow,
          hm0q, div_eq_mul_inv]
        ring
    rw [hg_eq]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨(u : DyadicRat), rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨(u⁻¹ : DyadicRatˣ), ?_⟩
      rw [smul_eq_mul, ← mul_assoc]
      have hinv : ((u⁻¹ : DyadicRatˣ) : DyadicRat) * (u : DyadicRat) = 1 := Units.inv_mul u
      rw [hinv, one_mul]
  rw [hgen_unit, hm0_eq, two_pow_mul_odd_span_eq]

/-! ### Dimension and basis of submodules and affine subspaces of `Fin n → DyadicRat` -/

/-- The **dyadic dimension** of a subset $C \subseteq \mathbb{D}^n$, defined as the rank of
the direction of its real affine span (`Module.finrank ℝ (vectorSpan ℝ ...)`). -/
noncomputable def dyadicDim {n : ℕ} (S : Set (Fin n → DyadicRat)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (dyadicToRealVec n '' S))

theorem dyadicDim_def {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    dyadicDim S = Module.finrank ℝ (vectorSpan ℝ (dyadicToRealVec n '' S)) := rfl

/-- `dyadicDim` is invariant under passing to `dyadicClosure` and `dyadicConvHull`. -/
theorem dyadicDim_dyadicClosure {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    dyadicDim (dyadicClosure S : Set (Fin n → DyadicRat)) = dyadicDim S := by
  rw [dyadicDim_def, dyadicDim_def]
  have hspan : vectorSpan ℝ (dyadicToRealVec n '' (dyadicClosure S : Set (Fin n → DyadicRat))) =
      vectorSpan ℝ (dyadicToRealVec n '' S) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hx' : dyadicToRealVec n x ∈ affineSpan ℝ (dyadicToRealVec n '' S) := by
        have h1 : dyadicToRealVec n x ∈ convexHull ℝ (dyadicToRealVec n '' S) :=
          dyadicClosure_subset_dyadicConvHull S hx
        exact convexHull_subset_affineSpan (dyadicToRealVec n '' S) h1
      have hy' : dyadicToRealVec n y ∈ affineSpan ℝ (dyadicToRealVec n '' S) := by
        have h2 : dyadicToRealVec n y ∈ convexHull ℝ (dyadicToRealVec n '' S) :=
          dyadicClosure_subset_dyadicConvHull S hy
        exact convexHull_subset_affineSpan (dyadicToRealVec n '' S) h2
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx' hy'
    · exact vectorSpan_mono ℝ (Set.image_mono (subset_dyadicClosure S))
  rw [hspan]

theorem dyadicDim_le {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    dyadicDim S ≤ n := by
  rw [dyadicDim_def]
  exact (Submodule.finrank_le _).trans (by simp)

/-- Every nonempty affine $\mathbb{D}$-subspace $A \le \mathbb{D}^p$ has a finite affine
$\mathbb{D}$-basis of cardinality $k + 1$ with $k = \dim(A) \le p$, realizing an affine
$\mathbb{D}$-equivalence between $(\text{Fin } k \to \mathbb{D})$ and $A$. -/
theorem exists_affineEquiv_dyadicSubspace {p : ℕ}
    (A : AffineSubspace DyadicRat (Fin p → DyadicRat))
    (hAne : (A : Set (Fin p → DyadicRat)).Nonempty) :
    ∃ (k : ℕ) (f : (Fin k → DyadicRat) →ᵃ[DyadicRat] (Fin p → DyadicRat)),
      k ≤ p ∧ Function.Injective f ∧ Set.range f = (A : Set (Fin p → DyadicRat)) := by
  classical
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun DyadicRat (Fin p)) A.direction
  have hk_le : k ≤ p := by
    have hfr := Submodule.finrank_le (R := DyadicRat) A.direction
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin,
      Module.finrank_eq_card_basis (Pi.basisFun DyadicRat (Fin p)), Fintype.card_fin] at hfr
    exact hfr
  obtain ⟨a₀, ha₀⟩ := hAne
  let lin : (Fin k → DyadicRat) →ₗ[DyadicRat] (Fin p → DyadicRat) :=
    A.direction.subtype.comp b.equivFun.symm.toLinearMap
  let f : (Fin k → DyadicRat) →ᵃ[DyadicRat] (Fin p → DyadicRat) :=
    { toFun := fun x ↦ lin x + a₀
      linear := lin
      map_vadd' := fun q v ↦ by
        simp only [vadd_eq_add, map_add]
        abel }
  refine ⟨k, f, hk_le, ?_, ?_⟩
  · intro x y hxy
    have hlin : lin x = lin y := add_right_cancel hxy
    have hinj : Function.Injective lin :=
      (Submodule.injective_subtype A.direction).comp b.equivFun.symm.injective
    exact hinj hlin
  · ext y
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hdir : lin x ∈ A.direction := (b.equivFun.symm x).2
      exact AffineSubspace.vadd_mem_of_mem_direction hdir ha₀
    · intro hyA
      let d : A.direction := ⟨y - a₀, AffineSubspace.vsub_mem_direction hyA ha₀⟩
      refine ⟨b.equivFun d, ?_⟩
      change (b.equivFun.symm (b.equivFun d)).1 + a₀ = y
      rw [b.equivFun.symm_apply_apply]
      simp [d]

/-! ### The dyadic affine group `GA(n, D)` and extensions to `ℝ^n` -/

/-- The dyadic affine group $\mathrm{GA}(n, \mathbb{D})$ of affine automorphisms of $\mathbb{D}^n$.
-/
abbrev DyadicAffineEquiv (n : ℕ) : Type :=
  (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin n → DyadicRat)

/-- Canonical extension of a $\mathbb{D}$-linear map $\mathbb{D}^n \to \mathbb{D}^m$ to an
$\mathbb{R}$-linear map $\mathbb{R}^n \to \mathbb{R}^m$ via its standard basis matrix. -/
noncomputable def dyadicLinearMapToReal {n m : ℕ}
    (L : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin m → DyadicRat)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    dyadicToReal (L (Pi.single j 1) i)
  Matrix.toLin' M

@[simp]
theorem dyadicLinearMapToReal_comp_vec {n m : ℕ}
    (L : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin m → DyadicRat))
    (x : Fin n → DyadicRat) :
    dyadicLinearMapToReal L (dyadicToRealVec n x) = dyadicToRealVec m (L x) := by
  ext i
  rw [dyadicLinearMapToReal, Matrix.toLin'_apply]
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : DyadicRat) := by
    ext k
    simp [Pi.single_apply]
  have hLx : L x = ∑ j : Fin n, x j • L (Pi.single j (1 : DyadicRat)) := by
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  rw [dyadicToRealVec_apply, hLx, Finset.sum_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, dyadicToRealVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, mul_comm]

theorem dyadicLinearMapToReal_id (n : ℕ) :
    dyadicLinearMapToReal
      (LinearMap.id : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin n → DyadicRat)) = LinearMap.id := by
  ext j i
  simp [dyadicLinearMapToReal, Pi.single_apply]

theorem dyadicLinearMapToReal_comp {n m k : ℕ}
    (L₁ : (Fin m → DyadicRat) →ₗ[DyadicRat] (Fin k → DyadicRat))
    (L₂ : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin m → DyadicRat)) :
    dyadicLinearMapToReal (L₁.comp L₂) =
      (dyadicLinearMapToReal L₁).comp (dyadicLinearMapToReal L₂) := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ j : Fin n, x j • dyadicToRealVec n (Pi.single j (1 : DyadicRat)) := by
    ext i
    simp [Pi.single_apply]
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.comp_apply, map_smul, dyadicLinearMapToReal_comp_vec]

/-- Extension of a $\mathbb{D}$-affine map $f : \mathbb{D}^n \to \mathbb{D}^m$ to an
$\mathbb{R}$-affine map $\mathbb{R}^n \to \mathbb{R}^m$. -/
noncomputable def dyadicAffineMapToReal {n m : ℕ}
    (f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat)) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) where
  toFun x := dyadicLinearMapToReal f.linear x + dyadicToRealVec m (f 0)
  linear := dyadicLinearMapToReal f.linear
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

@[simp]
theorem dyadicAffineMapToReal_comp_vec {n m : ℕ}
    (f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat))
    (x : Fin n → DyadicRat) :
    dyadicAffineMapToReal f (dyadicToRealVec n x) = dyadicToRealVec m (f x) := by
  change dyadicLinearMapToReal f.linear (dyadicToRealVec n x) + dyadicToRealVec m (f 0) =
    dyadicToRealVec m (f x)
  rw [dyadicLinearMapToReal_comp_vec, ← map_add]
  congr 1
  have hv := f.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at hv
  rw [hv, add_comm]

theorem dyadicAffineMapToReal_comp {n m k : ℕ}
    (f : (Fin m → DyadicRat) →ᵃ[DyadicRat] (Fin k → DyadicRat))
    (g : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat)) :
    dyadicAffineMapToReal (f.comp g) =
      (dyadicAffineMapToReal f).comp (dyadicAffineMapToReal g) := by
  ext x
  have h1 : (dyadicAffineMapToReal (f.comp g)) x =
      dyadicLinearMapToReal (f.linear.comp g.linear) x + dyadicToRealVec k (f (g 0)) := rfl
  have h2 : ((dyadicAffineMapToReal f).comp (dyadicAffineMapToReal g)) x =
      dyadicLinearMapToReal f.linear
        (dyadicLinearMapToReal g.linear x + dyadicToRealVec m (g 0)) +
      dyadicToRealVec k (f 0) := rfl
  rw [h1, h2, dyadicLinearMapToReal_comp, map_add, dyadicLinearMapToReal_comp_vec,
    LinearMap.comp_apply, add_assoc, ← map_add]
  have hv := f.map_vadd 0 (g 0)
  simp only [vadd_eq_add, add_zero] at hv
  rw [hv, add_comm]

private theorem dyadicLinearEquivToReal_left_inv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat)) (x : Fin n → ℝ) :
    dyadicLinearMapToReal e.symm.linear.toLinearMap
      (dyadicLinearMapToReal e.linear.toLinearMap x) = x := by
  have hlin : (dyadicLinearMapToReal e.symm.linear.toLinearMap).comp
        (dyadicLinearMapToReal e.linear.toLinearMap) = LinearMap.id := by
    rw [← dyadicLinearMapToReal_comp]
    have hcomp : e.symm.linear.toLinearMap.comp e.linear.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro y
      exact e.linear.symm_apply_apply y
    rw [hcomp, dyadicLinearMapToReal_id]
  exact LinearMap.congr_fun hlin x

private theorem dyadicLinearEquivToReal_right_inv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat)) (x : Fin m → ℝ) :
    dyadicLinearMapToReal e.linear.toLinearMap
      (dyadicLinearMapToReal e.symm.linear.toLinearMap x) = x := by
  have hlin : (dyadicLinearMapToReal e.linear.toLinearMap).comp
        (dyadicLinearMapToReal e.symm.linear.toLinearMap) = LinearMap.id := by
    rw [← dyadicLinearMapToReal_comp]
    have hcomp : e.linear.toLinearMap.comp e.symm.linear.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro y
      exact e.linear.apply_symm_apply y
    rw [hcomp, dyadicLinearMapToReal_id]
  exact LinearMap.congr_fun hlin x

private theorem dyadicAffineEquivToReal_left_inv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat)) (x : Fin n → ℝ) :
    dyadicAffineMapToReal e.symm.toAffineMap (dyadicAffineMapToReal e.toAffineMap x) = x := by
  change dyadicLinearMapToReal e.symm.linear.toLinearMap
      (dyadicLinearMapToReal e.linear.toLinearMap x + dyadicToRealVec m (e 0)) +
      dyadicToRealVec n (e.symm 0) = x
  rw [map_add, dyadicLinearEquivToReal_left_inv, dyadicLinearMapToReal_comp_vec, add_assoc,
    ← map_add]
  have h0 : (e.symm.linear : (Fin m → DyadicRat) →ₗ[DyadicRat] (Fin n → DyadicRat)) (e 0) +
      e.symm 0 = 0 := by
    have hv := e.symm.map_vadd 0 (e 0)
    simp only [vadd_eq_add, add_zero, AffineEquiv.symm_apply_apply] at hv
    exact hv.symm
  rw [h0, map_zero, add_zero]

private theorem dyadicAffineEquivToReal_right_inv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat)) (x : Fin m → ℝ) :
    dyadicAffineMapToReal e.toAffineMap (dyadicAffineMapToReal e.symm.toAffineMap x) = x := by
  change dyadicLinearMapToReal e.linear.toLinearMap
      (dyadicLinearMapToReal e.symm.linear.toLinearMap x + dyadicToRealVec n (e.symm 0)) +
      dyadicToRealVec m (e 0) = x
  rw [map_add, dyadicLinearEquivToReal_right_inv, dyadicLinearMapToReal_comp_vec, add_assoc,
    ← map_add]
  have h0 : (e.linear : (Fin n → DyadicRat) →ₗ[DyadicRat] (Fin m → DyadicRat)) (e.symm 0) +
      e 0 = 0 := by
    have hv := e.map_vadd 0 (e.symm 0)
    simp only [vadd_eq_add, add_zero, AffineEquiv.apply_symm_apply] at hv
    exact hv.symm
  rw [h0, map_zero, add_zero]

/-- Extension of a dyadic affine equivalence $e : \mathbb{D}^n \simeq \mathbb{D}^m$ to a real
affine equivalence $\mathbb{R}^n \simeq \mathbb{R}^m$. -/
noncomputable def dyadicAffineEquivToReal {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat)) :
    (Fin n → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ) where
  toFun := dyadicAffineMapToReal e.toAffineMap
  invFun := dyadicAffineMapToReal e.symm.toAffineMap
  left_inv x := by exact dyadicAffineEquivToReal_left_inv e x
  right_inv x := by exact dyadicAffineEquivToReal_right_inv e x
  linear :=
    { toLinearMap := dyadicLinearMapToReal e.linear.toLinearMap
      invFun := dyadicLinearMapToReal e.symm.linear.toLinearMap
      left_inv x := by exact dyadicLinearEquivToReal_left_inv e x
      right_inv x := by exact dyadicLinearEquivToReal_right_inv e x }
  map_vadd' p v := by
    simp only [vadd_eq_add]
    exact (dyadicAffineMapToReal e.toAffineMap).map_vadd p v

@[simp]
theorem dyadicAffineEquivToReal_comp_vec {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    (x : Fin n → DyadicRat) :
    dyadicAffineEquivToReal e (dyadicToRealVec n x) = dyadicToRealVec m (e x) :=
  dyadicAffineMapToReal_comp_vec e.toAffineMap x

@[simp]
theorem dyadicAffineEquivToReal_symm_comp_vec {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    (y : Fin m → DyadicRat) :
    (dyadicAffineEquivToReal e).symm (dyadicToRealVec m y) = dyadicToRealVec n (e.symm y) :=
  dyadicAffineMapToReal_comp_vec e.symm.toAffineMap y

/-- Every dyadic affine equivalence $e : \mathbb{D}^n \simeq \mathbb{D}^m$ carries `realConvHull S`
onto `realConvHull (e '' S)`. -/
theorem dyadicAffineEquivToReal_image_realConvHull {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    (S : Set (Fin n → DyadicRat)) :
    dyadicAffineEquivToReal e '' realConvHull S = realConvHull (e '' S) := by
  rw [realConvHull_def, realConvHull_def]
  have himg := AffineMap.image_convexHull (dyadicAffineEquivToReal e).toAffineMap
    (dyadicToRealVec n '' S)
  change (dyadicAffineEquivToReal e).toAffineMap '' convexHull ℝ (dyadicToRealVec n '' S) =
      convexHull ℝ ((dyadicAffineEquivToReal e).toAffineMap '' (dyadicToRealVec n '' S)) at himg
  rw [show dyadicAffineEquivToReal e '' convexHull ℝ (dyadicToRealVec n '' S) =
      (dyadicAffineEquivToReal e).toAffineMap '' convexHull ℝ (dyadicToRealVec n '' S) from rfl,
    himg]
  congr 1
  ext y
  simp only [Set.mem_image, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    exact ⟨e x, ⟨x, hxS, rfl⟩, (dyadicAffineEquivToReal_comp_vec e x).symm⟩
  · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
    exact ⟨dyadicToRealVec n x, ⟨x, hxS, rfl⟩, dyadicAffineEquivToReal_comp_vec e x⟩

/-- Every dyadic affine equivalence preserves `dyadicConvHull` and `IsGeometricDyadic`. -/
theorem image_dyadicConvHull_of_affineEquiv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    (S : Set (Fin n → DyadicRat)) :
    e '' dyadicConvHull S = dyadicConvHull (e '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_dyadicConvHull_iff] at hx ⊢
    rw [← dyadicAffineEquivToReal_comp_vec, ← dyadicAffineEquivToReal_image_realConvHull]
    exact Set.mem_image_of_mem _ hx
  · intro hy
    rw [mem_dyadicConvHull_iff, ← dyadicAffineEquivToReal_image_realConvHull] at hy
    obtain ⟨z, hz, hzeq⟩ := hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_dyadicConvHull_iff]
    have hinv := congrArg (dyadicAffineEquivToReal e).symm hzeq
    rw [(dyadicAffineEquivToReal e).symm_apply_apply, dyadicAffineEquivToReal_symm_comp_vec] at hinv
    rwa [← hinv]

theorem IsGeometricDyadic.image_affineEquiv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    {C : Set (Fin n → DyadicRat)} (hC : IsGeometricDyadic C) :
    IsGeometricDyadic (e '' C) := by
  rw [isGeometricDyadic_def] at hC ⊢
  conv_lhs => rw [hC]
  exact image_dyadicConvHull_of_affineEquiv e C

/-- Every dyadic affine equivalence $e : \mathbb{D}^n \simeq \mathbb{D}^m$ preserves `dyadicMid`
and `dyadicClosure`. -/
theorem image_dyadicClosure_of_affineEquiv {n m : ℕ}
    (e : (Fin n → DyadicRat) ≃ᵃ[DyadicRat] (Fin m → DyadicRat))
    (S : Set (Fin n → DyadicRat)) :
    e '' (dyadicClosure S : Set (Fin n → DyadicRat)) =
      (dyadicClosure (e '' S) : Set (Fin m → DyadicRat)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine dyadicClosure_induction (S := S) (p := fun z ↦ e z ∈ dyadicClosure (e '' S))
      (fun z hz ↦ subset_dyadicClosure _ ⟨z, hz, rfl⟩)
      (fun a b ha hb ↦ ?_) hx
    have heq : (e.toAffineMap) (dyadicMid a b) = dyadicMid (e.toAffineMap a) (e.toAffineMap b) :=
      affineMap_dyadicMid e.toAffineMap a b
    change (e.toAffineMap) (dyadicMid a b) ∈ dyadicClosure (e '' S)
    rw [heq]
    exact (dyadicClosure (e '' S)).mid_mem ha hb
  · intro y hy
    have hmem : e.symm y ∈ dyadicClosure S := by
      refine dyadicClosure_induction (S := e '' S)
        (p := fun w ↦ e.symm w ∈ dyadicClosure S)
        (fun w ⟨z, hz, hzw⟩ ↦ by rw [← hzw, e.symm_apply_apply]; exact subset_dyadicClosure S hz)
        (fun a b ha hb ↦ ?_) hy
      have heq : (e.symm.toAffineMap) (dyadicMid a b) =
          dyadicMid (e.symm.toAffineMap a) (e.symm.toAffineMap b) :=
        affineMap_dyadicMid e.symm.toAffineMap a b
      change (e.symm.toAffineMap) (dyadicMid a b) ∈ dyadicClosure S
      rw [heq]
      exact (dyadicClosure S).mid_mem ha hb
    exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-! ### Standard dyadic simplex and free generators -/

/-- The standard vertices $e_0 = (0, \dots, 0), e_1 = (1, 0, \dots, 0), \dots,
$e_n = (0, \dots, 0, 1)$ in $\mathbb{D}^n$, indexed by `Fin (n + 1)`. -/
def stdDyadicSimplexVerts (n : ℕ) : Fin (n + 1) → Fin n → DyadicRat :=
  Fin.cases 0 (fun j ↦ Pi.single j 1)

@[simp]
theorem stdDyadicSimplexVerts_zero (n : ℕ) : stdDyadicSimplexVerts n 0 = 0 := rfl

@[simp]
theorem stdDyadicSimplexVerts_succ (n : ℕ) (j : Fin n) :
    stdDyadicSimplexVerts n j.succ = Pi.single j 1 := rfl

/-- The standard vertices `stdDyadicSimplexVerts n` are affinely independent over `DyadicRat`. -/
theorem affineIndependent_stdDyadicSimplexVerts (n : ℕ) :
    AffineIndependent DyadicRat (stdDyadicSimplexVerts n) := by
  rw [affineIndependent_iff_linearIndependent_vsub DyadicRat (stdDyadicSimplexVerts n) 0]
  have hpi : (fun i : {x : Fin (n + 1) // x ≠ 0} ↦
      stdDyadicSimplexVerts n i -ᵥ stdDyadicSimplexVerts n 0) =
      fun i : {x : Fin (n + 1) // x ≠ 0} ↦ Pi.single (Fin.pred i.1 i.2) (1 : DyadicRat) := by
    ext ⟨i, hi⟩ k
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    simp [vsub_eq_sub]
  rw [hpi]
  let f : {x : Fin (n + 1) // x ≠ 0} → Fin n := fun i ↦ Fin.pred i.1 i.2
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq
    obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr h₁
    obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr h₂
    simp only [f, Fin.pred_succ] at heq
    subst heq
    rfl
  have hcomp : (fun i : {x : Fin (n + 1) // x ≠ 0} ↦
      Pi.single (Fin.pred i.1 i.2) (1 : DyadicRat)) =
      (Pi.basisFun DyadicRat (Fin n)) ∘ f := by
    ext ⟨i, hi⟩ k
    simp [f]
  rw [hcomp]
  exact (Pi.basisFun DyadicRat (Fin n)).linearIndependent.comp f hf_inj

/-- The standard geometric dyadic simplex $\mathbf{S}_n \subseteq \mathbb{D}^n$: the subgroupoid
generated by `stdDyadicSimplexVerts n`. -/
def stdDyadicSimplex (n : ℕ) : DyadicGroupoid (Fin n → DyadicRat) :=
  dyadicClosure (Set.range (stdDyadicSimplexVerts n))

theorem stdDyadicSimplex_def (n : ℕ) :
    stdDyadicSimplex n = dyadicClosure (Set.range (stdDyadicSimplexVerts n)) := rfl

/-- Characterization of points in the standard dyadic simplex $\mathbf{S}_n$:
$x \in \mathbf{S}_n \iff \forall i,\, 0 \le x_i$ and $\sum_i x_i \le 1$.
In particular, $\mathbf{S}_n$ is geometric (`IsGeometricDyadic`). -/
theorem mem_stdDyadicSimplex_iff {n : ℕ} {x : Fin n → DyadicRat} :
    x ∈ stdDyadicSimplex n ↔ (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1 := by
  constructor
  · intro hx
    rw [stdDyadicSimplex, mem_dyadicClosure_iff_exists_sum] at hx
    obtain ⟨s, w, hsS, hw0, hw1, rfl⟩ := hx
    have hpts : ∀ y ∈ s, (∀ i : Fin n, 0 ≤ y i) ∧ ∑ i : Fin n, y i ≤ 1 := by
      intro y hy
      obtain ⟨j, rfl⟩ := hsS hy
      cases j using Fin.cases with
      | zero => simp [stdDyadicSimplexVerts_zero]
      | succ k =>
        simp only [stdDyadicSimplexVerts_succ]
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hik : i = k
          · subst hik; simp
          · simp [Pi.single_eq_of_ne hik]
        · simp
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw0 y hy) ((hpts y hy).1 i)
    · calc ∑ i : Fin n, (∑ y ∈ s, w y • y) i
          = ∑ i : Fin n, ∑ y ∈ s, w y * y i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Finset.sum_apply, smul_eq_mul]
        _ = ∑ y ∈ s, ∑ i : Fin n, w y * y i := Finset.sum_comm
        _ = ∑ y ∈ s, w y * ∑ i : Fin n, y i := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ ∑ y ∈ s, w y * 1 := by
            refine Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hpts y hy).2 (hw0 y hy)
        _ = 1 := by simpa using hw1
  · rintro ⟨hx0, hxsum⟩
    rw [stdDyadicSimplex, mem_dyadicClosure_iff_exists_sum]
    let wt : Fin (n + 1) → DyadicRat := Fin.cases (1 - ∑ i : Fin n, x i) x
    have hwt0 : ∀ j : Fin (n + 1), 0 ≤ wt j := by
      intro j
      cases j using Fin.cases with
      | zero => simpa [wt] using sub_nonneg.mpr hxsum
      | succ i => exact hx0 i
    have hwt1 : ∑ j : Fin (n + 1), wt j = 1 := by
      rw [Fin.sum_univ_succ]
      simp [wt]
    have hcomb : ∑ j : Fin (n + 1), wt j • stdDyadicSimplexVerts n j = x := by
      rw [Fin.sum_univ_succ, stdDyadicSimplexVerts_zero, smul_zero, zero_add]
      ext k
      rw [Finset.sum_apply]
      simp [wt, Pi.single_apply]
    classical
    let s : Finset (Fin n → DyadicRat) := Finset.univ.image (stdDyadicSimplexVerts n)
    let w : (Fin n → DyadicRat) → DyadicRat := fun y ↦
      ∑ j ∈ Finset.univ.filter (fun j ↦ stdDyadicSimplexVerts n j = y), wt j
    refine ⟨s, w, by simp [s], fun y _ ↦ Finset.sum_nonneg fun j _ ↦ hwt0 j, ?_, ?_⟩
    · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s)
        (g := stdDyadicSimplexVerts n) (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        wt
      simpa [w] using hpart.trans hwt1
    · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s)
        (g := stdDyadicSimplexVerts n) (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun j ↦ wt j • stdDyadicSimplexVerts n j)
      have heq : ∑ y ∈ s, ∑ j ∈ Finset.univ.filter (fun j ↦ stdDyadicSimplexVerts n j = y),
          wt j • stdDyadicSimplexVerts n j = ∑ y ∈ s, w y • y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [← heq, hpart]
      exact hcomb

theorem isGeometricDyadic_stdDyadicSimplex (n : ℕ) :
    IsGeometricDyadic (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
  rw [isGeometricDyadic_iff_exists_convex]
  refine ⟨{x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    calc ∑ i : Fin n, (a • x + b • y) i
        = a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hx.2
          · exact hy.2
      _ = 1 := by linarith
  · ext x
    simp only [SetLike.mem_coe, mem_stdDyadicSimplex_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      dyadicToRealVec_apply, ← dyadicToReal_le_iff, map_zero, map_sum, map_one]

/-- Every affinely independent family of $n + 1$ points $x_0, \dots, x_n \in \mathbb{D}^n$ over
$\mathbb{D}$ whose difference vectors $x_i - x_0$ form a $\mathbb{D}$-basis of $\mathbb{D}^n$
induces a dyadic affine equivalence $e \in \mathrm{GA}(n, \mathbb{D})$ mapping
`stdDyadicSimplexVerts n` to $x$. -/
noncomputable def dyadicAffineEquivOfBasis {n : ℕ} (x₀ : Fin n → DyadicRat)
    (b : Module.Basis (Fin n) DyadicRat (Fin n → DyadicRat)) :
    DyadicAffineEquiv n where
  toFun v := b.equivFun.symm v + x₀
  invFun y := b.equivFun (y - x₀)
  left_inv v := by
    simp only [add_sub_cancel_right, b.equivFun.apply_symm_apply]
  right_inv y := by
    simp only [b.equivFun.symm_apply_apply, sub_add_cancel]
  linear := b.equivFun.symm
  map_vadd' p v := by
    simp only [vadd_eq_add]
    change b.equivFun.symm (v + p) + x₀ = b.equivFun.symm v + (b.equivFun.symm p + x₀)
    rw [map_add, add_assoc]

@[simp]
theorem dyadicAffineEquivOfBasis_std {n : ℕ} (x₀ : Fin n → DyadicRat)
    (b : Module.Basis (Fin n) DyadicRat (Fin n → DyadicRat)) (j : Fin (n + 1)) :
    dyadicAffineEquivOfBasis x₀ b (stdDyadicSimplexVerts n j) =
      Fin.cases x₀ (fun i ↦ b i + x₀) j := by
  cases j using Fin.cases with
  | zero => simp [dyadicAffineEquivOfBasis]
  | succ i =>
    simp only [dyadicAffineEquivOfBasis, stdDyadicSimplexVerts_succ, AffineEquiv.coe_mk,
      Equiv.coe_fn_mk, Fin.cases_succ]
    congr 1
    rw [b.equivFun_symm_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp

/-- For any $x_0, \dots, x_n \in \mathbb{D}^n$ affinely independent over $\mathbb{D}$,
the affine $\mathbb{R}$-equivalence mapping `stdDyadicSimplexVerts n` to `dyadicToRealVec n ∘ x`. -/
theorem realAffineEquiv_of_dyadicSimplex {n : ℕ} (x : Fin (n + 1) → Fin n → DyadicRat)
    (hx : AffineIndependent DyadicRat x) :
    ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
      ∀ j : Fin (n + 1), e (dyadicToRealVec n (stdDyadicSimplexVerts n j)) =
        dyadicToRealVec n (x j) := by
  have hxR := (affineIndependent_dyadicToRealVec_iff x).mpr hx
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℝ (Fin n → ℝ) + 1 := by simp
  let b : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) :=
    AffineBasis.mk (fun j ↦ dyadicToRealVec n (x j)) hxR
      (hxR.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard)
  let hstd : AffineIndependent ℝ (fun j ↦ dyadicToRealVec n (stdDyadicSimplexVerts n j)) :=
    (affineIndependent_dyadicToRealVec_iff _).mpr (affineIndependent_stdDyadicSimplexVerts n)
  let bstd : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) :=
    AffineBasis.mk (fun j ↦ dyadicToRealVec n (stdDyadicSimplexVerts n j)) hstd
      (hstd.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard)
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (bstd.basisOf 0).equiv (b.basisOf 0) (Equiv.refl _)
  let e : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
    AffineEquiv.mk' (fun v ↦ L (v - dyadicToRealVec n (stdDyadicSimplexVerts n 0)) +
        dyadicToRealVec n (x 0)) L
      (dyadicToRealVec n (stdDyadicSimplexVerts n 0))
      (fun _ ↦ by simp [vsub_eq_sub, vadd_eq_add])
  refine ⟨e, fun j ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · change L (dyadicToRealVec n (stdDyadicSimplexVerts n 0) -
        dyadicToRealVec n (stdDyadicSimplexVerts n 0)) + dyadicToRealVec n (x 0) =
      dyadicToRealVec n (x 0)
    simp
  · have h1 : dyadicToRealVec n (stdDyadicSimplexVerts n j) -
        dyadicToRealVec n (stdDyadicSimplexVerts n 0) =
        bstd.basisOf 0 (⟨j, hj⟩ : {i : Fin (n + 1) // i ≠ 0}) := by
      rw [AffineBasis.basisOf_apply]
      rfl
    have h2 : b.basisOf 0 (⟨j, hj⟩ : {i : Fin (n + 1) // i ≠ 0}) =
        dyadicToRealVec n (x j) - dyadicToRealVec n (x 0) := by
      rw [AffineBasis.basisOf_apply]
      rfl
    change L (dyadicToRealVec n (stdDyadicSimplexVerts n j) -
        dyadicToRealVec n (stdDyadicSimplexVerts n 0)) + dyadicToRealVec n (x 0) =
      dyadicToRealVec n (x j)
    rw [h1]
    change (bstd.basisOf 0).equiv (b.basisOf 0) (Equiv.refl _)
      (bstd.basisOf 0 (⟨j, hj⟩ : {i : Fin (n + 1) // i ≠ 0})) +
      dyadicToRealVec n (x 0) = dyadicToRealVec n (x j)
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, h2, sub_add_cancel]

/-- Every dyadic convex combination of $x_0, \dots, x_n \in \mathbb{D}^n$ corresponds to
an element of `stdDyadicSimplex n` under the affine map $e_j \mapsto x_j$:
specifically, the subgroupoid generated by any affinely independent $(n+1)$-tuple is
isomorphic as a `DyadicGroupoid` (via an injective affine map of $\mathbb{D}^n$) to
`stdDyadicSimplex n` (Section 2.4). -/
noncomputable def algebraicSimplexMap {n : ℕ} (x : Fin (n + 1) → Fin n → DyadicRat) :
    (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin n → DyadicRat) where
  toFun v := (∑ i : Fin n, v i • (x i.succ - x 0)) + x 0
  linear :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • (x i.succ - x 0)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel

@[simp]
theorem algebraicSimplexMap_std {n : ℕ} (x : Fin (n + 1) → Fin n → DyadicRat) (j : Fin (n + 1)) :
    algebraicSimplexMap x (stdDyadicSimplexVerts n j) = x j := by
  cases j using Fin.cases with
  | zero => simp [algebraicSimplexMap]
  | succ i =>
    simp only [algebraicSimplexMap, stdDyadicSimplexVerts_succ, AffineMap.coe_mk]
    have hsum : ∑ k : Fin n, ((Pi.single i (1 : DyadicRat) : Fin n → DyadicRat) k) •
        (x k.succ - x 0) = x i.succ - x 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · simp
    rw [hsum, sub_add_cancel]

theorem algebraicSimplexMap_injective {n : ℕ} {x : Fin (n + 1) → Fin n → DyadicRat}
    (hx : AffineIndependent DyadicRat x) :
    Function.Injective (algebraicSimplexMap x) := by
  intro u v huv
  have hlin : (algebraicSimplexMap x).linear (u - v) = 0 := by
    have h1 := (algebraicSimplexMap x).linear_apply_vsub u v
    rw [huv, vsub_self] at h1
    change (algebraicSimplexMap x).linear (u -ᵥ v) = 0
    have h0 : algebraicSimplexMap x v -ᵥ algebraicSimplexMap x v = 0 := vsub_self _
    rw [← h1]
  have hsub : ∑ i : Fin n, (u i - v i) • (x i.succ - x 0) = 0 := hlin
  have hlinind := (affineIndependent_iff_linearIndependent_vsub DyadicRat x 0).mp hx
  let w : {j : Fin (n + 1) // j ≠ 0} → DyadicRat :=
    fun j ↦ u (Fin.pred j.1 j.2) - v (Fin.pred j.1 j.2)
  have hsumw : ∑ j : {j : Fin (n + 1) // j ≠ 0}, w j • (x j.1 -ᵥ x 0) = 0 := by
    let e : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j ↦ Fin.pred j.1 j.2
        left_inv := fun i ↦ Fin.pred_succ i
        right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.succ_pred j hj) }
    rw [← Equiv.sum_comp e]
    simpa [e, w, vsub_eq_sub] using hsub
  have hw0 := linearIndependent_iff'.mp hlinind Finset.univ w (by simpa using hsumw)
  ext i
  have hi := hw0 ⟨i.succ, Fin.succ_ne_zero i⟩ (Finset.mem_univ _)
  simp only [w, Fin.pred_succ, sub_eq_zero] at hi
  exact congrArg (fun d : DyadicRat ↦ (d : ℚ)) hi

theorem algebraicSimplexMap_image_stdDyadicSimplex {n : ℕ}
    (x : Fin (n + 1) → Fin n → DyadicRat) :
    algebraicSimplexMap x '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) =
      (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine dyadicClosure_induction (S := Set.range (stdDyadicSimplexVerts n))
      (p := fun u ↦ algebraicSimplexMap x u ∈ dyadicClosure (Set.range x))
      (fun u ⟨j, hj⟩ ↦ ?_) (fun a b ha hb ↦ ?_) hv
    · rw [← hj, algebraicSimplexMap_std]
      exact subset_dyadicClosure _ (Set.mem_range_self j)
    · rw [affineMap_dyadicMid (algebraicSimplexMap x)]
      exact (dyadicClosure (Set.range x)).mid_mem ha hb
  · intro y hy
    refine dyadicClosure_induction (S := Set.range x)
      (p := fun z ↦ z ∈ algebraicSimplexMap x '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)))
      (fun z ⟨j, hj⟩ ↦ ?_) (fun a b ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩ ↦ ?_) hy
    · exact ⟨stdDyadicSimplexVerts n j,
        subset_dyadicClosure _ (Set.mem_range_self j), by rw [algebraicSimplexMap_std, hj]⟩
    · refine ⟨dyadicMid u v, (stdDyadicSimplex n).mid_mem hu hv, ?_⟩
      rw [affineMap_dyadicMid (algebraicSimplexMap x), hua, hvb]

/-- Image of `dyadicClosure S` under any `DyadicRat`-affine map `f`. -/
theorem image_dyadicClosure_of_affineMap {n m : ℕ}
    (f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat))
    (S : Set (Fin n → DyadicRat)) :
    (dyadicClosure (f '' S) : Set (Fin m → DyadicRat)) =
      f '' (dyadicClosure S : Set (Fin n → DyadicRat)) := by
  apply Set.Subset.antisymm
  · intro y hy
    refine dyadicClosure_induction (S := f '' S)
      (p := fun z ↦ z ∈ f '' (dyadicClosure S : Set (Fin n → DyadicRat)))
      (fun z ⟨a, haS, haz⟩ ↦ ⟨a, subset_dyadicClosure S haS, haz⟩)
      (fun a b ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩ ↦ ⟨dyadicMid u v,
        (dyadicClosure S).mid_mem hu hv, by
          rw [affineMap_dyadicMid f, hua, hvb]⟩) hy
  · rintro _ ⟨x, hx, rfl⟩
    refine dyadicClosure_induction (S := S)
      (p := fun z ↦ f z ∈ dyadicClosure (f '' S))
      (fun z hzS ↦ subset_dyadicClosure _ ⟨z, hzS, rfl⟩)
      (fun a b ha hb ↦ by
        rw [affineMap_dyadicMid f]
        exact (dyadicClosure _).mid_mem ha hb) hx

/-- If `f` is an injective `DyadicRat`-affine map, then `dyadicLinearMapToReal f.linear` is
injective on `Fin n → ℝ`. -/
theorem dyadicLinearMapToReal_injective {n m : ℕ}
    {f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat)} (hf : Function.Injective f) :
    Function.Injective (dyadicLinearMapToReal f.linear) := by
  classical
  have hf_lin_inj : Function.Injective f.linear := by
    intro u₁ u₂ hu
    have h1 := f.linear_apply_vsub u₁ u₂
    rw [vsub_eq_sub, map_sub, hu, sub_self, vsub_eq_sub] at h1
    exact hf (sub_eq_zero.mp h1.symm)
  let gQ : (Fin n → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun v i ↦ ∑ j : Fin n, v j * (f.linear (Pi.single j 1) i : ℚ)
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hgQ_inj : Function.Injective gQ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let N : ℕ := Finset.univ.prod (fun j : Fin n ↦ (v j).den)
    have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ (v j).pos
    let w : Fin n → DyadicRat := fun j ↦
      (((v j).num * ((N / (v j).den : ℕ) : ℤ) : ℤ) : DyadicRat)
    have hw_eq : ∀ j : Fin n, (w j : ℚ) = (N : ℚ) * v j := fun j ↦ by
      have hdvd : (v j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hden_pos : (0 : ℚ) < ((v j).den : ℚ) := by exact_mod_cast (v j).pos
      have hN_eq : (N : ℚ) = ((v j).den : ℚ) * ((N / (v j).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hwj : (w j : ℚ) = ((v j).num : ℚ) * ((N / (v j).den : ℕ) : ℚ) := by
        change (((v j).num * ((N / (v j).den : ℕ) : ℤ) : ℤ) : ℚ) =
          ((v j).num : ℚ) * ((N / (v j).den : ℕ) : ℚ)
        push_cast; rfl
      have hq_mul : ((v j).num : ℚ) = v j * ((v j).den : ℚ) :=
        (div_eq_iff hden_pos.ne').mp (Rat.num_div_den (v j))
      rw [hwj, hq_mul, hN_eq]
      ring
    have hfl_w : f.linear w = 0 := by
      ext i
      have hfw : f.linear w = ∑ j : Fin n, w j • f.linear (Pi.single j 1) := by
        have hw_sum : w = ∑ j : Fin n, w j • Pi.single j (1 : DyadicRat) := by
          ext k; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
      rw [hfw]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change ((∑ j : Fin n, w j * f.linear (Pi.single j 1) i : DyadicRat) : ℚ) =
        ((0 : DyadicRat) : ℚ)
      have hsum_q : ((∑ j : Fin n, w j * f.linear (Pi.single j 1) i : DyadicRat) : ℚ) =
          (N : ℚ) * gQ v i := by
        push_cast
        simp only [gQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hw_eq j, mul_assoc]
      rw [hsum_q, congrFun hv i, Pi.zero_apply, mul_zero]
      rfl
    have hw0 : w = 0 := hf_lin_inj (by simpa using hfl_w)
    ext j
    have h0 := congrArg (fun d : DyadicRat ↦ (d : ℚ)) (congrFun hw0 j)
    change (w j : ℚ) = ((0 : DyadicRat) : ℚ) at h0
    rw [hw_eq j, show ((0 : DyadicRat) : ℚ) = 0 from rfl] at h0
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left hN0
  obtain ⟨hQ, hhQ⟩ := gQ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hgQ_inj)
  let hR : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j ↦ ∑ i : Fin m, x i * ((hQ (Pi.single i 1) j : ℚ) : ℝ)
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hcomp : hR.comp (dyadicLinearMapToReal f.linear) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hx_sum : x = ∑ k : Fin n, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx_sum, map_sum]
    conv_rhs => rw [LinearMap.id_apply, hx_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    ext j
    have hfk : dyadicLinearMapToReal f.linear (Pi.single k 1) =
        dyadicToRealVec m (f.linear (Pi.single k 1)) := by
      have hsing : Pi.single k (1 : ℝ) = dyadicToRealVec n (Pi.single k 1) := by
        ext i; by_cases hik : i = k <;> simp [hik]
      rw [hsing, dyadicLinearMapToReal_comp_vec]
    rw [LinearMap.comp_apply, hfk]
    simp only [hR, LinearMap.coe_mk, AddHom.coe_mk, dyadicToRealVec_apply, dyadicToReal_apply]
    have hq_id : (hQ (gQ (Pi.single k 1))) j = (Pi.single k (1 : ℚ) : Fin n → ℚ) j := by
      have := LinearMap.congr_fun hhQ (Pi.single k 1)
      exact congrFun this j
    have hgq_k : gQ (Pi.single k 1) = ∑ i : Fin m, (f.linear (Pi.single k 1) i : ℚ) •
        Pi.single i (1 : ℚ) := by
      ext i
      simp only [gQ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Pi.single_eq_of_ne hi'.symm]
        · simp
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
      · simp
    have hhQ_sum : (∑ i : Fin m, ((f.linear (Pi.single k 1) i : ℚ) : ℝ) *
        ((hQ (Pi.single i 1) j : ℚ) : ℝ)) = (((hQ (gQ (Pi.single k 1)) j : ℚ)) : ℝ) := by
      rw [hgq_k, map_sum, Finset.sum_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [hhQ_sum, hq_id]
    by_cases hjk : j = k <;> simp [hjk]
  exact Function.HasLeftInverse.injective ⟨hR, fun x ↦ LinearMap.congr_fun hcomp x⟩

/-- If `f` is an injective `DyadicRat`-affine map, then `dyadicAffineMapToReal f` is
injective on `Fin n → ℝ`. -/
theorem dyadicAffineMapToReal_injective {n m : ℕ}
    {f : (Fin n → DyadicRat) →ᵃ[DyadicRat] (Fin m → DyadicRat)} (hf : Function.Injective f) :
    Function.Injective (dyadicAffineMapToReal f) := by
  intro x y hxy
  have hlin : (dyadicAffineMapToReal f).linear x = (dyadicAffineMapToReal f).linear y := by
    have hx := (dyadicAffineMapToReal f).linear_apply_vsub x y
    rw [hxy, vsub_self, vsub_eq_sub, map_sub] at hx
    exact sub_eq_zero.mp hx
  exact dyadicLinearMapToReal_injective hf hlin

end Papers.arxiv_2403_17028
