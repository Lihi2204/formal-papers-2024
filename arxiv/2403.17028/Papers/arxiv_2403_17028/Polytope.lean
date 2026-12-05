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

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2403_17028.Affine
public import Papers.arxiv_2403_17028.Interval

import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Dyadic Polytopes, Walls, Relative Interiors, and Subsimplices

This file develops the polytope, wall, and simplex theory of Section 2.2–2.4 of the paper on
canonical carriers (`Convex.IsPolytope`, `Convex.IsFace`, `intrinsicInterior ℝ`):

1. **Dyadic polytopes (`IsDyadicPolytope`, `IsDyadicPolytopeIn`)**:
   a dyadic polytope $P \subseteq \mathbb{D}^n$ is the preimage `dyadicToRealVec n ⁻¹' C`
   of a nonempty real polytope $C \subseteq \mathbb{R}^n$ whose extreme points lie in
   `dyadicToRealVec n '' P`.
2. **Dyadic walls (`IsDyadicWall`)**:
   We prove `isDyadicWall_inter_face` (`P:drwalls`), the full wall-face correspondence
   `isDyadicWall_realConvHull_isFace` (`P:rdwalls`) and its corollary that every nonempty wall
   of a dyadic polytope is a dyadic polytope (`IsDyadicWall.isDyadicPolytope`, `C:wallsdp`).
3. **Subsimplices and simplex characterizations**:
   - `exists_subsimplex_of_dyadicDim_eq` (`L:subsimpl`) and
     `exists_geometric_subsimplex_of_mem_interior` (`C:subsimpl`): any $n$-dimensional
     algebraic/geometric dyadic convex set contains $n$-simplices.
   - `algebraicSimplex_of_generators` (`L:simp`, `C:geomsiml`).

## Main declarations

- `IsDyadicPolytope`, `IsDyadicPolytopeIn`, `dyadicInterior`
- `isDyadicWall_inter_face` (`P:drwalls`), `isDyadicWall_realConvHull_isFace` (`P:rdwalls`),
  `IsDyadicWall.isDyadicPolytope` (`C:wallsdp`)
- `exists_subsimplex_of_dyadicDim_eq` (`L:subsimpl`),
  `exists_geometric_subsimplex_of_mem_interior` (`C:subsimpl`)
- `algebraicSimplex_of_generators` (`L:simp`, `C:geomsiml`)

## Source correspondence

Formalizes Section 2.3 (`P:drwalls`, `P:rdwalls`, `C:wallsdp`) and Section 2.4
(`L:subsimpl`, `C:subsimpl`, `L:simp`, `C:geomsiml`) of K. Matczak, A. Mućka, and
A. B. Romanowska, *Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Dyadic polytopes and relative interiors -/

/-- A subset $P \subseteq \mathbb{D}^n$ is a **dyadic polytope** if it is nonempty, equals
`dyadicConvHull P` (i.e. $P = \mathrm{conv}_{\mathbb{R}}(P) \cap \mathbb{D}^n$), and
$\mathrm{conv}_{\mathbb{R}}(P)$ is a finite convex hull of dyadic points. -/
def IsDyadicPolytope {n : ℕ} (P : Set (Fin n → DyadicRat)) : Prop :=
  P.Nonempty ∧ IsGeometricDyadic P ∧
    ∃ S : Finset (Fin n → DyadicRat), (S : Set (Fin n → DyadicRat)) ⊆ P ∧
      realConvHull P = convexHull ℝ (dyadicToRealVec n '' (S : Set (Fin n → DyadicRat)))

theorem isDyadicPolytope_def {n : ℕ} (P : Set (Fin n → DyadicRat)) :
    IsDyadicPolytope P = (P.Nonempty ∧ IsGeometricDyadic P ∧
      ∃ S : Finset (Fin n → DyadicRat), (S : Set (Fin n → DyadicRat)) ⊆ P ∧
        realConvHull P = convexHull ℝ (dyadicToRealVec n '' (S : Set (Fin n → DyadicRat)))) := rfl

theorem IsDyadicPolytope.isPolytope_realConvHull {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) : Convex.IsPolytope (realConvHull P) := by
  classical
  obtain ⟨_, _, S, _, hS⟩ := hP
  refine ⟨S.image (dyadicToRealVec n), ?_⟩
  rw [hS]
  simp [Finset.coe_image]

theorem IsDyadicPolytope.isCompactPolyhedron_realConvHull {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) : Convex.IsCompactPolyhedron (realConvHull P) := by
  rw [Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope]
  obtain ⟨x₀, hx₀⟩ := hP.1
  refine ⟨⟨dyadicToRealVec n x₀, subset_convexHull ℝ _ ⟨x₀, hx₀, rfl⟩⟩, hP.isPolytope_realConvHull⟩

theorem IsDyadicPolytope.extremePoints_subset_dyadic {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) :
    (realConvHull P).extremePoints ℝ ⊆ dyadicToRealVec n '' P := by
  obtain ⟨_, _, S, hSP, hS⟩ := hP
  rw [hS]
  intro y hy
  have hsub := extremePoints_convexHull_subset hy
  obtain ⟨x, hxS, rfl⟩ := hsub
  exact ⟨x, hSP hxS, rfl⟩

/-- Every real polytope $C \subseteq \mathbb{R}^n$ whose extreme points lie in
`Set.range (dyadicToRealVec n)` cuts out a dyadic polytope $P = \text{dyadicToRealVec } n^{-1}(C)$
with `realConvHull P = C`. -/
theorem isDyadicPolytope_of_realPolytope {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCpoly : Convex.IsPolytope C)
    (hCverts : C.extremePoints ℝ ⊆ Set.range (dyadicToRealVec n)) :
    IsDyadicPolytope ((dyadicToRealVec n) ⁻¹' C) ∧
      realConvHull ((dyadicToRealVec n) ⁻¹' C) = C := by
  classical
  have hCconv : Convex ℝ C := hCpoly.convex
  have hCeq : C = convexHull ℝ (C.extremePoints ℝ) := hCpoly.convexHull_extremePoints
  have hfin : (C.extremePoints ℝ).Finite := hCpoly.extremePoints_finite
  choose v hv using fun y : C.extremePoints ℝ ↦ hCverts y.2
  let S : Finset (Fin n → DyadicRat) :=
    hfin.toFinset.attach.image (fun y ↦ v ⟨y.1, hfin.mem_toFinset.mp y.2⟩)
  have hSP : (S : Set (Fin n → DyadicRat)) ⊆ (dyadicToRealVec n) ⁻¹' C := by
    rintro x hx
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Set.mem_preimage, hv ⟨y, hfin.mem_toFinset.mp hy⟩]
    exact (hfin.mem_toFinset.mp hy).1
  have hSim : dyadicToRealVec n '' (S : Set (Fin n → DyadicRat)) = C.extremePoints ℝ := by
    ext z
    constructor
    · rintro ⟨x, hxS, rfl⟩
      simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists] at hxS
      obtain ⟨y, hy, rfl⟩ := hxS
      rw [hv ⟨y, hfin.mem_toFinset.mp hy⟩]
      exact hfin.mem_toFinset.mp hy
    · intro hz
      refine ⟨v ⟨z, hz⟩, ?_, hv ⟨z, hz⟩⟩
      simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩
  have hrc : realConvHull ((dyadicToRealVec n) ⁻¹' C) = C := by
    apply Set.Subset.antisymm
    · rw [realConvHull_def]
      exact convexHull_min (Set.image_preimage_subset _ C) hCconv
    · conv_lhs => rw [hCeq, ← hSim]
      rw [realConvHull_def]
      exact convexHull_mono (Set.image_mono hSP)
  have hne : ((dyadicToRealVec n) ⁻¹' C).Nonempty := by
    have hextne : (C.extremePoints ℝ).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, convexHull_empty] at hCeq
      obtain ⟨c, hc⟩ := hCne
      rw [hCeq] at hc
      exact hc
    obtain ⟨y, hy⟩ := hextne
    exact ⟨v ⟨y, hy⟩, by rw [Set.mem_preimage, hv ⟨y, hy⟩]; exact hy.1⟩
  refine ⟨⟨hne, ?_, S, hSP, ?_⟩, hrc⟩
  · exact isGeometricDyadic_iff_exists_convex.mpr ⟨C, hCconv, rfl⟩
  · rw [hrc, hSim, ← hCeq]

/-- A dyadic polytope is always a `DyadicGroupoid` (since it is geometric). -/
noncomputable def IsDyadicPolytope.toDyadicGroupoid {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) : DyadicGroupoid (Fin n → DyadicRat) where
  carrier := P
  mid_mem' {_ _} hx hy := hP.2.1.mid_mem hx hy

/-- A subset $P \subseteq A$ of an affine $\mathbb{D}$-subspace $A \le \mathbb{D}^n$ is an
**$A$-polytope** (`IsDyadicPolytopeIn A P`) if $P = \mathrm{conv}_{\mathbb{R}}(P) \cap A$
and $\mathrm{conv}_{\mathbb{R}}(P)$ is generated by finitely many vertices in $P$. -/
def IsDyadicPolytopeIn {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (P : Set (Fin n → DyadicRat)) : Prop :=
  P.Nonempty ∧ P = subspaceConvHull A P ∧
    ∃ S : Finset (Fin n → DyadicRat), (S : Set (Fin n → DyadicRat)) ⊆ P ∧
      realConvHull P = convexHull ℝ (dyadicToRealVec n '' (S : Set (Fin n → DyadicRat)))

theorem isDyadicPolytopeIn_def {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (P : Set (Fin n → DyadicRat)) :
    IsDyadicPolytopeIn A P = (P.Nonempty ∧ P = subspaceConvHull A P ∧
      ∃ S : Finset (Fin n → DyadicRat), (S : Set (Fin n → DyadicRat)) ⊆ P ∧
        realConvHull P = convexHull ℝ (dyadicToRealVec n '' (S : Set (Fin n → DyadicRat)))) :=
  rfl

theorem IsDyadicPolytopeIn.subset {n : ℕ}
    {A : AffineSubspace DyadicRat (Fin n → DyadicRat)}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytopeIn A P) :
    P ⊆ (A : Set (Fin n → DyadicRat)) :=
  fun _ hx ↦ (mem_subspaceConvHull_iff.mp (hP.2.1 ▸ hx)).2

/-- Every $A$-polytope is closed under `dyadicMid`, hence forms a `DyadicGroupoid`. -/
noncomputable def IsDyadicPolytopeIn.toDyadicGroupoid {n : ℕ}
    {A : AffineSubspace DyadicRat (Fin n → DyadicRat)}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytopeIn A P) :
    DyadicGroupoid (Fin n → DyadicRat) where
  carrier := P
  mid_mem' {x y} hx hy := by
    have hx' : x ∈ subspaceConvHullGroupoid A P := by
      change x ∈ subspaceConvHull A P
      rwa [← hP.2.1]
    have hy' : y ∈ subspaceConvHullGroupoid A P := by
      change y ∈ subspaceConvHull A P
      rwa [← hP.2.1]
    have hmid := (subspaceConvHullGroupoid A P).mid_mem hx' hy'
    change dyadicMid x y ∈ subspaceConvHull A P at hmid
    exact hP.2.1 ▸ hmid

@[simp]
theorem IsDyadicPolytopeIn.coe_toDyadicGroupoid {n : ℕ}
    {A : AffineSubspace DyadicRat (Fin n → DyadicRat)}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytopeIn A P) :
    (hP.toDyadicGroupoid : Set (Fin n → DyadicRat)) = P :=
  rfl

theorem IsDyadicPolytope.isDyadicPolytopeIn_top {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) :
    IsDyadicPolytopeIn (⊤ : AffineSubspace DyadicRat (Fin n → DyadicRat)) P := by
  refine ⟨hP.1, ?_, hP.2.2⟩
  ext x
  simp only [mem_subspaceConvHull_iff, AffineSubspace.mem_top, and_true]
  exact ⟨fun hx ↦ by rw [hP.2.1] at hx; exact hx, fun hx ↦ by rw [← hP.2.1] at hx; exact hx⟩

/-- The **relative interior** $\mathrm{int}(C)$ of a subset $C \subseteq \mathbb{D}^n$
(Section 2.2):
$\mathrm{int}(C) = \mathrm{aff}_{\mathbb{D}}(C) \cap
\mathrm{int}_{\mathrm{aff}_{\mathbb{R}}(C)}(\mathrm{conv}_{\mathbb{R}}(C))$.
-/
def dyadicInterior {n : ℕ} (C : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat) :=
  {x ∈ dyadicAffineHull C | dyadicToRealVec n x ∈ intrinsicInterior ℝ (realConvHull C)}

theorem dyadicInterior_def {n : ℕ} (C : Set (Fin n → DyadicRat)) :
    dyadicInterior C =
      {x ∈ dyadicAffineHull C | dyadicToRealVec n x ∈ intrinsicInterior ℝ (realConvHull C)} := rfl

@[simp, grind =]
theorem mem_dyadicInterior_iff {n : ℕ} {C : Set (Fin n → DyadicRat)} {x : Fin n → DyadicRat} :
    x ∈ dyadicInterior C ↔
      x ∈ dyadicAffineHull C ∧ dyadicToRealVec n x ∈ intrinsicInterior ℝ (realConvHull C) := by
  simp [dyadicInterior]

/-- For a geometric dyadic convex set $C$, $\mathrm{int}(C) \subseteq C$. -/
theorem dyadicInterior_subset_of_isGeometric {n : ℕ} {C : Set (Fin n → DyadicRat)}
    (hC : IsGeometricDyadic C) : dyadicInterior C ⊆ C := by
  intro x hx
  rw [mem_dyadicInterior_iff] at hx
  rw [hC, mem_dyadicConvHull_iff]
  exact intrinsicInterior_subset hx.2

/-- Every standard dyadic simplex `stdDyadicSimplex n` is a dyadic polytope. -/
theorem isDyadicPolytope_stdDyadicSimplex (n : ℕ) :
    IsDyadicPolytope (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
  classical
  refine ⟨⟨0, subset_dyadicClosure _ ⟨0, rfl⟩⟩, isGeometricDyadic_stdDyadicSimplex n,
    Finset.univ.image (stdDyadicSimplexVerts n), ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    obtain ⟨j, rfl⟩ := hy
    exact subset_dyadicClosure _ ⟨j, rfl⟩
  · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [stdDyadicSimplex_def, realConvHull_dyadicClosure, realConvHull_def]

/-! ### Wall–face correspondence (`P:drwalls`, `P:rdwalls`, `C:wallsdp`) -/

/-- **Proposition 2.6 (`P:drwalls`)**: If $P$ is a dyadic polytope with
$C = \mathrm{conv}_{\mathbb{R}}(P)$, and $F$ is a face (`Convex.IsFace`) of $C$, then
`(dyadicToRealVec n) ⁻¹' F` is a wall of $P$. -/
theorem isDyadicWall_inter_face {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) {F : Set (Fin n → ℝ)} (hF : Convex.IsFace (realConvHull P) F) :
    IsDyadicWall hP.toDyadicGroupoid ((dyadicToRealVec n) ⁻¹' F) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    change x ∈ P
    rw [hP.2.1, mem_dyadicConvHull_iff]
    exact hF.subset hx
  · intro a ha b hb
    have haP : a ∈ P := ha
    have hbP : b ∈ P := hb
    have haR : dyadicToRealVec n a ∈ realConvHull P := by
      rw [hP.2.1, mem_dyadicConvHull_iff] at haP; exact haP
    have hbR : dyadicToRealVec n b ∈ realConvHull P := by
      rw [hP.2.1, mem_dyadicConvHull_iff] at hbP; exact hbP
    simp only [Set.mem_preimage]
    let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
    rw [dyadicToRealVec_map_dyadicMid, midpoint_eq_smul_add (R := ℝ), invOf_eq_inv]
    have hsm : (2⁻¹ : ℝ) • (dyadicToRealVec n a + dyadicToRealVec n b) =
        (1 - (1 / 2 : ℝ)) • dyadicToRealVec n a + (1 / 2 : ℝ) • dyadicToRealVec n b := by
      ext i; simp; ring
    rw [hsm]
    constructor
    · intro hmid
      exact ⟨hF.mem_left_of_open_combo haR hbR ⟨by norm_num, by norm_num⟩ hmid,
        hF.mem_right_of_open_combo haR hbR ⟨by norm_num, by norm_num⟩ hmid⟩
    · rintro ⟨haF, hbF⟩
      exact (hF.convex (convex_convexHull ℝ _)) haF hbF (by norm_num) (by norm_num) (by norm_num)

private lemma dyadicPolytope_wall_eq_all_of_mem_intrinsicInterior {n : ℕ}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P)
    {W : Set (Fin n → DyadicRat)} (hW : IsDyadicWall hP.toDyadicGroupoid W)
    {d : Fin n → DyadicRat} (hdW : d ∈ W)
    (hdint : dyadicToRealVec n d ∈ intrinsicInterior ℝ (realConvHull P)) :
    W = P := by
  apply Set.Subset.antisymm hW.subset
  intro x hxP
  rcases eq_or_ne x d with rfl | _
  · exact hdW
  · have hdP : d ∈ P := hW.subset hdW
    have hdR : dyadicToRealVec n d ∈ realConvHull P := by
      rw [hP.2.1, mem_dyadicConvHull_iff] at hdP; exact hdP
    have hxR : dyadicToRealVec n x ∈ realConvHull P := by
      change x ∈ P at hxP
      rw [hP.2.1, mem_dyadicConvHull_iff] at hxP; exact hxP
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hdint
    have hdir : ContinuousAt (fun t : ℝ ↦ dyadicToRealVec n d +
        t • (dyadicToRealVec n d - dyadicToRealVec n x)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hnhds : ∀ᶠ t : ℝ in nhds (0 : ℝ),
        dyadicToRealVec n d + t • (dyadicToRealVec n d - dyadicToRealVec n x) ∈ realConvHull P := by
      have hpre : ∀ᶠ t : ℝ in nhds (0 : ℝ),
          dyadicToRealVec n d + t • (dyadicToRealVec n d - dyadicToRealVec n x) ∈
            affineSpan ℝ (realConvHull P) →
          dyadicToRealVec n d + t • (dyadicToRealVec n d - dyadicToRealVec n x) ∈
            realConvHull P :=
        hdir.tendsto.eventually (by simpa using hdint.2)
      filter_upwards [hpre] with t ht
      refine ht ?_
      have hsub : dyadicToRealVec n d - dyadicToRealVec n x ∈
          (affineSpan ℝ (realConvHull P)).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hdR hxR
      have hadd := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t hsub) hdint.1
      simpa [vadd_eq_add, add_comm] using hadd
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hεpos
    have h2k_lt : (1 : ℝ) / (2 : ℝ) ^ (k + 1) < ε := by
      have hle : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
        have hnat : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le
        exact_mod_cast hnat
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hk
    let r0 : DyadicRat := dyadicHalf ^ (k + 1)
    have hr0_le : r0 ≤ 1 := by
      rw [← dyadicToReal_le_iff, map_one, map_pow, dyadicToReal_dyadicHalf]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hr0R : dyadicToReal r0 = (1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [map_pow, dyadicToReal_dyadicHalf, one_div, inv_pow, ← one_div]
    let u0 : Fin n → DyadicRat := (1 - r0) • d + r0 • x
    let v0 : Fin n → DyadicRat := d + r0 • (d - x)
    have hv0P : v0 ∈ P := by
      rw [hP.2.1, mem_dyadicConvHull_iff]
      have hv0R : dyadicToRealVec n v0 = dyadicToRealVec n d +
          dyadicToReal r0 • (dyadicToRealVec n d - dyadicToRealVec n x) := by
        ext i
        simp only [v0, dyadicToRealVec_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        rw [map_add, map_mul, map_sub]
      rw [hv0R]
      refine hεsub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by rw [hr0R]; positivity), hr0R]
      exact h2k_lt
    have hu0P : u0 ∈ P := by
      rw [hP.2.1, mem_dyadicConvHull_iff]
      have hu0R : dyadicToRealVec n u0 =
          (1 - dyadicToReal r0) • dyadicToRealVec n d + dyadicToReal r0 • dyadicToRealVec n x := by
        ext i
        simp only [u0, dyadicToRealVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [map_add, map_mul, map_mul, map_sub, map_one]
      rw [hu0R]
      have hr0_nn : 0 ≤ dyadicToReal r0 := by rw [hr0R]; positivity
      have hr0_le1 : dyadicToReal r0 ≤ 1 := by simpa using dyadicToReal_le_iff.mpr hr0_le
      exact (convex_convexHull ℝ _) hdR hxR (sub_nonneg.mpr hr0_le1) hr0_nn (sub_add_cancel 1 _)
    have hmid0 : dyadicMid u0 v0 = d := by
      ext i
      simp only [dyadicMid_def, Pi.smul_apply, Pi.add_apply, u0, v0, Pi.sub_apply, smul_eq_mul]
      have hcalc : dyadicHalf * ((1 - r0) * d i + r0 * x i + (d i + r0 * (d i - x i))) =
          (dyadicHalf * 2) * d i := by ring
      rw [hcalc, dyadicHalf_mul_two, one_mul]
    have hu0W : u0 ∈ W := ((hW.mid_mem_iff hu0P hv0P).mp (by rwa [hmid0])).1
    let u : ℕ → Fin n → DyadicRat := fun j ↦
      (1 - dyadicHalf ^ (k + 1 - j)) • d + (dyadicHalf ^ (k + 1 - j)) • x
    have hu_ind : ∀ j : ℕ, j ≤ k + 1 → u j ∈ W := by
      intro j hj
      induction j with
      | zero => exact hu0W
      | succ m ih =>
        have hm_in : u m ∈ W := ih (Nat.le_of_succ_le hj)
        have hm1P : u (m + 1) ∈ P := by
          rw [hP.2.1, mem_dyadicConvHull_iff]
          let t : DyadicRat := dyadicHalf ^ (k + 1 - (m + 1))
          have htR : dyadicToRealVec n (u (m + 1)) =
              (1 - dyadicToReal t) • dyadicToRealVec n d +
              dyadicToReal t • dyadicToRealVec n x := by
            ext i
            simp only [u, t, dyadicToRealVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            change dyadicToReal ((1 - t) * d i + t * x i) =
              (1 - dyadicToReal t) * dyadicToReal (d i) + dyadicToReal t * dyadicToReal (x i)
            rw [map_add, map_mul, map_mul, map_sub, map_one]
          rw [htR]
          have ht0 : 0 ≤ dyadicToReal t := by rw [map_pow, dyadicToReal_dyadicHalf]; positivity
          have ht1 : dyadicToReal t ≤ 1 := by
            rw [map_pow, dyadicToReal_dyadicHalf]
            exact pow_le_one₀ (by norm_num) (by norm_num)
          exact (convex_convexHull ℝ _) hdR hxR (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
        have hmid_m : dyadicMid d (u (m + 1)) = u m := by
          have hpow : k + 1 - m = (k + 1 - (m + 1)) + 1 := by omega
          ext i
          simp only [dyadicMid_def, u, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [hpow, pow_succ']
          set q := dyadicHalf ^ (k + 1 - (m + 1))
          have hcalc : dyadicHalf * (d i + ((1 - q) * d i + q * x i)) =
              (dyadicHalf * 2) * d i - (dyadicHalf * q) * d i + (dyadicHalf * q) * x i := by ring
          rw [hcalc, dyadicHalf_mul_two, one_mul]
          have hcalc2 : d i - dyadicHalf * q * d i + dyadicHalf * q * x i =
              (1 - dyadicHalf * q) * d i + dyadicHalf * q * x i := by ring
          rw [hcalc2]
        exact ((hW.mid_mem_iff hdP hm1P).mp (by rwa [hmid_m])).2
    have hfinal := hu_ind (k + 1) le_rfl
    have heq : u (k + 1) = x := by simp [u]
    rwa [heq] at hfinal

/-- Helper: every point in `convexHull ℝ (dyadicToRealVec n '' W)` for a `DyadicGroupoid` `W`
is approximated arbitrarily closely in `ℝ^n` by points of `dyadicToRealVec n '' W`. -/
theorem exists_mem_dyadicGroupoid_near_convexHull {n : ℕ}
    {W : DyadicGroupoid (Fin n → DyadicRat)} {p₀ : Fin n → ℝ}
    (hp₀ : p₀ ∈ convexHull ℝ (dyadicToRealVec n '' (W : Set (Fin n → DyadicRat))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ W, dist (dyadicToRealVec n d) p₀ < ε := by
  classical
  rw [_root_.convexHull_eq] at hp₀
  obtain ⟨ι, t, w, z, hw0, hw1, htz, rfl⟩ := hp₀
  choose pts hptsW hpts_eq using fun i : {i // i ∈ t} ↦ htz i.1 i.2
  have ht_ne : t.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hw1
    linarith
  have hex_pos : ∃ i₀ ∈ t, 0 < w i₀ := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i ∈ t, w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnone i hi) (hw0 i hi)
    linarith
  obtain ⟨i₀, hi₀t, _⟩ := hex_pos
  let p : ι → Fin n → DyadicRat := fun i ↦ if hi : i ∈ t then pts ⟨i, hi⟩ else pts ⟨i₀, hi₀t⟩
  have hpW : ∀ i ∈ t, p i ∈ W := fun i hi ↦ by
    dsimp only [p]
    split_ifs
    exact hptsW ⟨i, hi⟩
  have hp_eq : ∀ i ∈ t, dyadicToRealVec n (p i) = z i := fun i hi ↦ by
    dsimp only [p]
    split_ifs
    exact hpts_eq ⟨i, hi⟩
  let M : ℝ := 1 + ∑ i ∈ t, ‖z i‖
  have hMpos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let δ : ℝ := ε / (2 * (t.card : ℝ) * M)
  have hcard_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht_ne.card_pos
  have hδ_pos : 0 < δ := by positivity
  have hd_ex : ∀ j ∈ t.erase i₀,
      ∃ d : DyadicRat, 0 ≤ d ∧ dyadicToReal d ≤ w j ∧ w j - dyadicToReal d < δ := by
    intro j hj
    by_cases hwj : w j = 0
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · simp [hwj]
      · simpa [hwj] using hδ_pos
    · have hwj_pos : 0 < w j := lt_of_le_of_ne (hw0 j (Finset.mem_of_mem_erase hj)) (Ne.symm hwj)
      let lo : ℝ := max 0 (w j - δ)
      have hlo_lt : lo < w j := max_lt hwj_pos (sub_lt_self _ hδ_pos)
      obtain ⟨d, hd1, hd2⟩ := exists_dyadicRat_between hlo_lt
      have hd0 : 0 ≤ d := by
        rw [← dyadicToReal_le_iff, map_zero]
        exact le_trans (le_max_left _ _) hd1.le
      refine ⟨d, hd0, hd2.le, ?_⟩
      have hlo_ge : w j - δ ≤ lo := le_max_right _ _
      linarith
  choose d_fn hd0 hd_le hd_lt using hd_ex
  let d : ι → DyadicRat := fun i ↦
    if hi : i ∈ t.erase i₀ then d_fn i hi
    else if i = i₀ then 1 - ∑ j ∈ (t.erase i₀).attach, d_fn j.1 j.2
    else 0
  have hd_nonneg : ∀ i ∈ t, 0 ≤ d i := by
    intro i hi
    by_cases hio : i = i₀
    · subst hio
      simp only [d, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceDIte, ↓reduceIte]
      rw [← dyadicToReal_le_iff, map_zero, map_sub, map_one, map_sum]
      have hsum_le : ∑ j ∈ (t.erase i).attach, dyadicToReal (d_fn j.1 j.2) ≤
          ∑ j ∈ (t.erase i).attach, w j.1 :=
        Finset.sum_le_sum fun j _ ↦ hd_le j.1 j.2
      have hsum_w : ∑ j ∈ (t.erase i).attach, w j.1 = 1 - w i := by
        rw [Finset.sum_attach (t.erase i) w]
        have := Finset.add_sum_erase t w hi
        linarith
      linarith
    · have hie : i ∈ t.erase i₀ := Finset.mem_erase.mpr ⟨hio, hi⟩
      simp only [d, hie, ↓reduceDIte]
      exact hd0 i hie
  have hd_sum1 : ∑ i ∈ t, d i = 1 := by
    rw [← Finset.add_sum_erase t d hi₀t]
    have hi₀_val : d i₀ = 1 - ∑ j ∈ (t.erase i₀).attach, d_fn j.1 j.2 := by simp [d]
    have hrest : ∑ j ∈ t.erase i₀, d j = ∑ j ∈ (t.erase i₀).attach, d_fn j.1 j.2 := by
      rw [← Finset.sum_attach (t.erase i₀) d]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j : ι) ∈ t.erase i₀ := j.2
      simp only [d, hj, ↓reduceDIte]
    rw [hi₀_val, hrest]
    ring
  have hd_memW : ∑ i ∈ t, d i • p i ∈ W := W.sum_mem hd_nonneg hd_sum1 hpW
  refine ⟨∑ i ∈ t, d i • p i, hd_memW, ?_⟩
  have hvec_eq : dyadicToRealVec n (∑ i ∈ t, d i • p i) =
      ∑ i ∈ t, dyadicToReal (d i) • z i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, hp_eq i hi]
    rfl
  rw [hvec_eq, t.centerMass_eq_of_sum_1 _ hw1, dist_eq_norm, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ t, ‖dyadicToReal (d i) • z i - w i • z i‖ ≤
      (t.card : ℝ) * δ * ‖z i‖ := by
    intro i hi
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have habs : |dyadicToReal (d i) - w i| ≤ (t.card : ℝ) * δ := by
      by_cases hio : i = i₀
      · subst hio
        have heq_diff : dyadicToReal (d i) - w i =
            ∑ j ∈ (t.erase i).attach, (w j.1 - dyadicToReal (d_fn j.1 j.2)) := by
          have hd_sumR : ∑ j ∈ t, dyadicToReal (d j) = 1 := by
            rw [← map_sum, hd_sum1, map_one]
          have hd_split := Finset.add_sum_erase t (fun j ↦ dyadicToReal (d j)) hi
          have hw_split := Finset.add_sum_erase t w hi
          have hrest : ∑ j ∈ t.erase i, dyadicToReal (d j) =
              ∑ j ∈ (t.erase i).attach, dyadicToReal (d_fn j.1 j.2) := by
            rw [← Finset.sum_attach (t.erase i) (fun j ↦ dyadicToReal (d j))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj : (j : ι) ∈ t.erase i := j.2
            simp only [d, hj, ↓reduceDIte]
          have hrest_w : ∑ j ∈ t.erase i, w j = ∑ j ∈ (t.erase i).attach, w j.1 :=
            (Finset.sum_attach (t.erase i) w).symm
          rw [Finset.sum_sub_distrib, ← hrest, ← hrest_w]
          linarith
        rw [heq_diff, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hd_le j.1 j.2))]
        calc ∑ j ∈ (t.erase i).attach, (w j.1 - dyadicToReal (d_fn j.1 j.2))
            ≤ ∑ _j ∈ (t.erase i).attach, δ := Finset.sum_le_sum fun j _ ↦ (hd_lt j.1 j.2).le
          _ = ((t.erase i).card : ℝ) * δ := by simp [Finset.card_attach]
          _ ≤ (t.card : ℝ) * δ := by
              gcongr
              exact Finset.erase_subset i t
      · have hie : i ∈ t.erase i₀ := Finset.mem_erase.mpr ⟨hio, hi⟩
        have hdi : dyadicToReal (d i) = dyadicToReal (d_fn i hie) := by
          simp only [d, hie, ↓reduceDIte]
        rw [hdi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hd_le i hie))]
        have h1 : (1 : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast ht_ne.card_pos
        calc w i - dyadicToReal (d_fn i hie) ≤ δ := (hd_lt i hie).le
          _ = 1 * δ := (one_mul δ).symm
          _ ≤ (t.card : ℝ) * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  calc ‖∑ i ∈ t, (dyadicToReal (d i) • z i - w i • z i)‖
      ≤ ∑ i ∈ t, ‖dyadicToReal (d i) • z i - w i • z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ t, (t.card : ℝ) * δ * ‖z i‖ := Finset.sum_le_sum hterm
    _ = (t.card : ℝ) * δ * ∑ i ∈ t, ‖z i‖ := by rw [← Finset.mul_sum]
    _ < (t.card : ℝ) * δ * M := by
        have hsum_lt : ∑ i ∈ t, ‖z i‖ < M := by simp [M]
        exact mul_lt_mul_of_pos_left hsum_lt (mul_pos hcard_pos hδ_pos)
    _ = ε / 2 := by
        dsimp [δ]
        field_simp
    _ < ε := half_lt_self hε

/-- **Proposition 2.8 (`P:rdwalls`)**:
For any dyadic polytope $P \subseteq \mathbb{D}^n$ and any wall $W$ of $P$, the real polytope
$F := \mathrm{conv}_{\mathbb{R}}(W)$ is a face (`Convex.IsFace`) of
$\mathrm{conv}_{\mathbb{R}}(P)$, and $W = (\text{dyadicToRealVec } n)^{-1}(F)$. -/
theorem isDyadicWall_realConvHull_isFace {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) {W : Set (Fin n → DyadicRat)}
    (hW : IsDyadicWall hP.toDyadicGroupoid W) :
    Convex.IsFace (realConvHull P) (realConvHull W) ∧
      W = (dyadicToRealVec n) ⁻¹' realConvHull W := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simp [realConvHull_def, isExposed_empty]
  have hPoly : Convex.IsPolytope (realConvHull P) := hP.isPolytope_realConvHull
  let S_faces : Set (Set (Fin n → ℝ)) :=
    {G : Set (Fin n → ℝ) | Convex.IsFace (realConvHull P) G ∧ realConvHull W ⊆ G}
  have hS_fin : S_faces.Finite := hPoly.finite_faces.subset fun _ h ↦ h.1
  let F : Set (Fin n → ℝ) := ⋂₀ S_faces
  have hF_face : Convex.IsFace (realConvHull P) F := by
    change IsExposed ℝ (realConvHull P) (⋂₀ S_faces)
    rw [← hS_fin.coe_toFinset]
    exact IsExposed.sInter ⟨realConvHull P, hS_fin.mem_toFinset.mpr
      ⟨Convex.isFace_self _, convexHull_mono (Set.image_mono hW.subset)⟩⟩
      fun _ hG ↦ (hS_fin.mem_toFinset.mp hG).1
  have hW_sub_F : realConvHull W ⊆ F := fun _ hx _ hG ↦ hG.2 hx
  have hF_ne : F.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hWne
    exact ⟨dyadicToRealVec n w₀, hW_sub_F (subset_convexHull ℝ _ ⟨w₀, hw₀, rfl⟩)⟩
  have hFP_sub : F ⊆ realConvHull P := hF_face.subset
  have hF_poly : Convex.IsPolytope F := hPoly.of_isFace hF_face
  have hF_verts : F.extremePoints ℝ ⊆ Set.range (dyadicToRealVec n) := by
    intro y hy
    rw [hF_face.extremePoints_eq] at hy
    obtain ⟨x, _, rfl⟩ := hP.extremePoints_subset_dyadic hy.1
    exact ⟨x, rfl⟩
  obtain ⟨hPF_dp, hPF_rc⟩ := isDyadicPolytope_of_realPolytope hF_ne hF_poly hF_verts
  let PF : Set (Fin n → DyadicRat) := (dyadicToRealVec n) ⁻¹' F
  have hPF_sub_P : PF ⊆ P := fun x hx ↦ by
    rw [hP.2.1, mem_dyadicConvHull_iff]
    exact hFP_sub hx
  have hW_sub_PF : W ⊆ PF := fun x hx ↦ hW_sub_F (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  have hW_wall_PF : IsDyadicWall hPF_dp.toDyadicGroupoid W :=
    ⟨hW_sub_PF, fun a ha b hb ↦ hW.mid_mem_iff (hPF_sub_P ha) (hPF_sub_P hb)⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  have hrcW_ne : (realConvHull W).Nonempty :=
    ⟨dyadicToRealVec n w₀, subset_convexHull ℝ _ ⟨w₀, hw₀, rfl⟩⟩
  obtain ⟨p₀, hp₀int⟩ := hrcW_ne.intrinsicInterior (convex_convexHull ℝ _)
  have hp₀F : p₀ ∈ F := hW_sub_F (intrinsicInterior_subset hp₀int)
  let G : Set (Fin n → ℝ) := Convex.minimalFace F p₀
  have hG_faceF : Convex.IsFace F G := Convex.isFace_minimalFace hF_poly hp₀F
  have hG_faceP : Convex.IsFace (realConvHull P) G := hF_face.trans hPoly hG_faceF
  have hW_sub_G : realConvHull W ⊆ G := by
    intro y hyW
    by_cases hyp : y = p₀
    · rw [hyp]; exact Convex.mem_minimalFace F p₀
    · have hp₀_mem : p₀ ∈ realConvHull W := intrinsicInterior_subset hp₀int
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀int
      have hdir : ContinuousAt (fun t : ℝ ↦ p₀ + t • (p₀ - y)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hnhds : ∀ᶠ t : ℝ in nhds (0 : ℝ), p₀ + t • (p₀ - y) ∈ realConvHull W := by
        have hpre : ∀ᶠ t : ℝ in nhds (0 : ℝ),
            p₀ + t • (p₀ - y) ∈ affineSpan ℝ (realConvHull W) →
            p₀ + t • (p₀ - y) ∈ realConvHull W := by
          have h0 : p₀ + (0 : ℝ) • (p₀ - y) = p₀ := by simp
          exact hdir.tendsto.eventually (by rw [h0]; exact hp₀int.2)
        filter_upwards [hpre] with t ht
        refine ht ?_
        have hsub : p₀ - y ∈ (affineSpan ℝ (realConvHull W)).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hp₀_mem hyW
        have hadd := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hsub)
          (by simpa [realConvHull_def] using hp₀int.1)
        simpa [realConvHull_def, vadd_eq_add, add_comm] using hadd
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
      let t0 : ℝ := ε / 2
      have ht0_pos : 0 < t0 := by positivity
      let z : Fin n → ℝ := p₀ + t0 • (p₀ - y)
      have hzW : z ∈ realConvHull W := hεsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]
        dsimp [t0]; linarith)
      have hzF : z ∈ F := hW_sub_F hzW
      have hyF : y ∈ F := hW_sub_F hyW
      have hcombo : (1 - (1 / (1 + t0))) • y + (1 / (1 + t0)) • z = p₀ := by
        simp only [z]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      have hp₀G : (1 - (1 / (1 + t0))) • y + (1 / (1 + t0)) • z ∈ G := by
        rw [hcombo]
        exact Convex.mem_minimalFace F p₀
      have hden_pos : 0 < 1 + t0 := by linarith
      exact hG_faceF.mem_left_of_open_combo hyF hzF
        ⟨by positivity, (div_lt_one hden_pos).mpr (by linarith)⟩ hp₀G
  have hF_sub_G : F ⊆ G := Set.sInter_subset_of_mem ⟨hG_faceP, hW_sub_G⟩
  have hGF : G = F := Set.Subset.antisymm hG_faceF.subset hF_sub_G
  have hp₀intF : p₀ ∈ intrinsicInterior ℝ F := by
    rw [← hGF]
    exact Convex.mem_intrinsicInterior_minimalFace hF_poly hp₀F
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀intF
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hp₀intF.2
  obtain ⟨d, hdW, hdist⟩ := exists_mem_dyadicGroupoid_near_convexHull
    (W := hW_wall_PF.toDyadicGroupoid) (intrinsicInterior_subset hp₀int) hδpos
  have hd_intF : dyadicToRealVec n d ∈ intrinsicInterior ℝ F := by
    have hdF : dyadicToRealVec n d ∈ F := hW_sub_F (subset_convexHull ℝ _ ⟨d, hdW, rfl⟩)
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hdF, ?_⟩
    have hball_nhds : Metric.ball p₀ δ ∈ nhds (dyadicToRealVec n d) :=
      Metric.isOpen_ball.mem_nhds hdist
    filter_upwards [hball_nhds] with y hy
    exact hball hy
  have hW_eq_PF : W = PF :=
    dyadicPolytope_wall_eq_all_of_mem_intrinsicInterior hPF_dp hW_wall_PF hdW
      (hPF_rc.symm ▸ hd_intF)
  have hrcW_eq_F : realConvHull W = F := by
    rw [hW_eq_PF]
    exact hPF_rc
  refine ⟨hrcW_eq_F.symm ▸ hF_face, ?_⟩
  rw [hrcW_eq_F]
  exact hW_eq_PF

/-- **Corollary 2.9 (`C:wallsdp`)**: Every nonempty wall of a dyadic polytope is a dyadic polytope.
-/
theorem IsDyadicWall.isDyadicPolytope {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) {W : Set (Fin n → DyadicRat)}
    (hW : IsDyadicWall hP.toDyadicGroupoid W) (hWne : W.Nonempty) :
    IsDyadicPolytope W := by
  obtain ⟨hF, hWpre⟩ := isDyadicWall_realConvHull_isFace hP hW
  have hFne : (realConvHull W).Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    exact ⟨dyadicToRealVec n w, subset_convexHull ℝ _ ⟨w, hw, rfl⟩⟩
  have hFpoly : Convex.IsPolytope (realConvHull W) :=
    hP.isPolytope_realConvHull.of_isFace hF
  have hFverts : (realConvHull W).extremePoints ℝ ⊆ Set.range (dyadicToRealVec n) := by
    intro y hy
    rw [hF.extremePoints_eq] at hy
    obtain ⟨x, _, rfl⟩ := hP.extremePoints_subset_dyadic hy.1
    exact ⟨x, rfl⟩
  obtain ⟨hdp, _⟩ := isDyadicPolytope_of_realPolytope hFne hFpoly hFverts
  rwa [← hWpre] at hdp

/-- **Corollary 2.9 (`C:wallsdp`) for $A$-polytopes (`L:fingenalg` (e))**: Every nonempty wall
of an $A$-polytope is again an $A$-polytope. -/
theorem IsDyadicPolytopeIn.isDyadicPolytopeIn_wall {n : ℕ}
    {A : AffineSubspace DyadicRat (Fin n → DyadicRat)}
    {P : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytopeIn A P)
    {W : Set (Fin n → DyadicRat)}
    (hW : IsDyadicWall hP.toDyadicGroupoid W) (hWne : W.Nonempty) :
    IsDyadicPolytopeIn A W := by
  classical
  obtain ⟨p₀, hp₀P⟩ := hP.1
  have hPA : P ⊆ (A : Set (Fin n → DyadicRat)) := hP.subset
  have hAne : (A : Set (Fin n → DyadicRat)).Nonempty := ⟨p₀, hPA hp₀P⟩
  obtain ⟨k, f, _, hf_inj, hf_range⟩ := exists_affineEquiv_dyadicSubspace A hAne
  let fR : (Fin k → ℝ) →ᵃ[ℝ] (Fin n → ℝ) := dyadicAffineMapToReal f
  have hfR_inj : Function.Injective fR := dyadicAffineMapToReal_injective hf_inj
  have h_rc_img : ∀ U : Set (Fin k → DyadicRat),
      fR '' realConvHull U = realConvHull (f '' U) := by
    intro U
    rw [realConvHull_def, realConvHull_def]
    have himg := AffineMap.image_convexHull fR (dyadicToRealVec k '' U)
    rw [himg]
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨f u, ⟨u, hu, rfl⟩, (dyadicAffineMapToReal_comp_vec f u).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨dyadicToRealVec k u, ⟨u, hu, rfl⟩, dyadicAffineMapToReal_comp_vec f u⟩
  let P_k : Set (Fin k → DyadicRat) := f ⁻¹' P
  let W_k : Set (Fin k → DyadicRat) := f ⁻¹' W
  have hfPk : f '' P_k = P := by
    rw [Set.image_preimage_eq_iff, hf_range]
    exact hPA
  have hWP : W ⊆ P := hW.subset
  have hfWk : f '' W_k = W := by
    rw [Set.image_preimage_eq_iff, hf_range]
    exact hWP.trans hPA
  have hPk_ne : P_k.Nonempty := by
    obtain ⟨u₀, hu₀⟩ : p₀ ∈ Set.range f := hf_range ▸ hPA hp₀P
    exact ⟨u₀, by rw [Set.mem_preimage, hu₀]; exact hp₀P⟩
  obtain ⟨S, hSP, hS_rc⟩ := hP.2.2
  choose g hg using fun s : S ↦ (hf_range ▸ hPA (hSP s.2) : s.1 ∈ Set.range f)
  let S_k : Finset (Fin k → DyadicRat) := S.attach.image g
  have hSk_sub : (S_k : Set (Fin k → DyadicRat)) ⊆ P_k := by
    intro u hu
    simp only [S_k, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists] at hu
    obtain ⟨s, hs, rfl⟩ := hu
    rw [Set.mem_preimage, hg ⟨s, hs⟩]
    exact hSP hs
  have hfSk : f '' (S_k : Set (Fin k → DyadicRat)) = (S : Set (Fin n → DyadicRat)) := by
    ext y
    simp only [S_k, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rw [hg ⟨s, hs⟩]
      exact hs
    · intro hy
      exact ⟨g ⟨y, hy⟩, ⟨y, hy, rfl⟩, hg ⟨y, hy⟩⟩
  have hPk_rc : realConvHull P_k =
      convexHull ℝ (dyadicToRealVec k '' (S_k : Set (Fin k → DyadicRat))) := by
    rw [← realConvHull_def]
    apply hfR_inj.image_injective
    rw [h_rc_img, hfPk, h_rc_img, hfSk]
    simpa [realConvHull_def] using hS_rc
  have hPk_geom : IsGeometricDyadic P_k := by
    apply Set.Subset.antisymm
    · intro u hu
      rw [mem_dyadicConvHull_iff, realConvHull_def]
      exact subset_convexHull ℝ _ ⟨u, hu, rfl⟩
    · intro u hu
      rw [mem_dyadicConvHull_iff] at hu
      have hfu_rc : dyadicToRealVec n (f u) ∈ realConvHull P := by
        rw [← hfPk, ← h_rc_img, ← dyadicAffineMapToReal_comp_vec]
        exact ⟨dyadicToRealVec k u, hu, rfl⟩
      have hfu_sub : f u ∈ subspaceConvHull A P := ⟨hfu_rc, hf_range ▸ Set.mem_range_self u⟩
      rw [← hP.2.1] at hfu_sub
      exact hfu_sub
  have hPk : IsDyadicPolytope P_k := ⟨hPk_ne, hPk_geom, S_k, hSk_sub, hPk_rc⟩
  have hWk_wall : IsDyadicWall hPk.toDyadicGroupoid W_k := by
    refine ⟨Set.preimage_mono hWP, fun a ha b hb ↦ ?_⟩
    have haP : f a ∈ hP.toDyadicGroupoid := ha
    have hbP : f b ∈ hP.toDyadicGroupoid := hb
    simp only [W_k, Set.mem_preimage, affineMap_dyadicMid f]
    exact hW.mid_mem_iff haP hbP
  have hWk_ne : W_k.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hWne
    obtain ⟨u₀, hu₀⟩ : w₀ ∈ Set.range f := hf_range ▸ hPA (hWP hw₀)
    exact ⟨u₀, by rw [Set.mem_preimage, hu₀]; exact hw₀⟩
  obtain ⟨_, hWk_geom, T, hTWk, hT_rc⟩ :=
    IsDyadicWall.isDyadicPolytope hPk hWk_wall hWk_ne
  let S_W : Finset (Fin n → DyadicRat) := T.image f
  have hSW_sub : (S_W : Set (Fin n → DyadicRat)) ⊆ W := by
    rw [Finset.coe_image, ← hfWk]
    exact Set.image_mono hTWk
  have hSW_rc : realConvHull W =
      convexHull ℝ (dyadicToRealVec n '' (S_W : Set (Fin n → DyadicRat))) := by
    rw [← hfWk, ← h_rc_img, hT_rc, ← realConvHull_def, h_rc_img, Finset.coe_image,
      realConvHull_def]
  refine ⟨hWne, ?_, S_W, hSW_sub, hSW_rc⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨subset_convexHull ℝ _ ⟨y, hy, rfl⟩, hPA (hWP hy)⟩
  · rintro y ⟨hy_rc, hyA⟩
    obtain ⟨u, rfl⟩ : y ∈ Set.range f := hf_range ▸ hyA
    have hu_rc : dyadicToRealVec k u ∈ realConvHull W_k := by
      apply hfR_inj.mem_set_image.mp
      rw [h_rc_img, hfWk, dyadicAffineMapToReal_comp_vec]
      exact hy_rc
    have hu_Wk : u ∈ W_k := by
      rw [hWk_geom, mem_dyadicConvHull_iff]
      exact hu_rc
    exact hu_Wk

/-! ### Subsimplices and simplex characterizations
(`L:subsimpl`, `C:subsimpl`, `L:simp`, `C:geomsiml`) -/

/-- **Lemma 2.11 (`L:subsimpl`)**: Every algebraic dyadic convex set $C \subseteq \mathbb{D}^n$
of full dimension $n > 0$ contains a subgroupoid affinely isomorphic to `stdDyadicSimplex n`. -/
theorem exists_subsimplex_of_dyadicDim_eq {n : ℕ} (hn : 0 < n)
    (C : DyadicGroupoid (Fin n → DyadicRat))
    (hdim : dyadicDim (C : Set (Fin n → DyadicRat)) = n) :
    ∃ x : Fin (n + 1) → Fin n → DyadicRat,
      AffineIndependent DyadicRat x ∧
      (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) ⊆ C ∧
      algebraicSimplexMap x '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) =
        (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) := by
  classical
  have hsp : vectorSpan ℝ (dyadicToRealVec n '' (C : Set (Fin n → DyadicRat))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← dyadicDim_def, hdim, Module.finrank_fin_fun]
  have hneC : (C : Set (Fin n → DyadicRat)).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hem, Set.image_empty, vectorSpan_empty] at hsp
    have hnt : Nontrivial (Fin n → ℝ) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact inferInstance
    exact bot_ne_top hsp
  have hspan_top : affineSpan ℝ (dyadicToRealVec n '' (C : Set (Fin n → DyadicRat))) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) (hneC.image (dyadicToRealVec n))]
    exact hsp
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_affineIndependent ℝ (Fin n → ℝ)
    (dyadicToRealVec n '' (C : Set (Fin n → DyadicRat)))
  rw [hspan_top] at hs_span
  have hs_fin : Finite s := by
    have hne_s : s.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem] at hs_span
      simp at hs_span
    obtain ⟨p₀, hp₀⟩ := hne_s
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ (fun q : s ↦ (q : Fin n → ℝ))
      ⟨p₀, hp₀⟩).mp hs_ind
    have hfin_sub : Finite {x : s // x ≠ ⟨p₀, hp₀⟩} := hlin.finite
    let e_sub : s ≃ Option {x : s // x ≠ ⟨p₀, hp₀⟩} :=
      { toFun := fun q ↦ if h : q = ⟨p₀, hp₀⟩ then none else some ⟨q, h⟩
        invFun := fun o ↦ match o with | none => ⟨p₀, hp₀⟩ | some q => q.1
        left_inv := fun q ↦ by dsimp; split_ifs with h <;> simp [h]
        right_inv := fun o ↦ by
          rcases o with _ | q
          · simp
          · dsimp; split_ifs with h
            · exact absurd h q.2
            · rfl }
    exact Finite.of_equiv _ e_sub.symm
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = n + 1 := by
    have hs_span' : affineSpan ℝ (Set.range (fun q : s ↦ (q : Fin n → ℝ))) = ⊤ := by
      simpa using hs_span
    have h1 := hs_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hs_span'
    simpa using h1
  let e : Fin (n + 1) ≃ s := Fintype.equivFinOfCardEq hcard |>.symm
  let pR : Fin (n + 1) → Fin n → ℝ := fun j ↦ (e j : Fin n → ℝ)
  have hpR_in : ∀ j : Fin (n + 1), pR j ∈ dyadicToRealVec n '' (C : Set (Fin n → DyadicRat)) :=
    fun j ↦ hs_sub (e j).2
  choose x hxC hx_eq using hpR_in
  have hx_ind : AffineIndependent DyadicRat x := by
    rw [← affineIndependent_dyadicToRealVec_iff]
    have hfun : (fun j ↦ dyadicToRealVec n (x j)) = (fun j ↦ ((e j : s) : Fin n → ℝ)) := by
      ext j i
      exact congrFun (hx_eq j) i
    rw [hfun]
    exact hs_ind.comp_embedding e.toEmbedding
  refine ⟨x, hx_ind, ?_, algebraicSimplexMap_image_stdDyadicSimplex x⟩
  intro y hy
  refine dyadicClosure_induction (S := Set.range x) (p := fun z ↦ z ∈ C)
    (fun z ⟨j, hj⟩ ↦ hj ▸ hxC j) (fun a b ha hb ↦ C.mid_mem ha hb) hy

/-- **Corollary 2.12 (`C:subsimpl`)**: Every geometric dyadic convex set $C \subseteq \mathbb{D}^n$
of dimension $n > 0$ contains infinitely many geometric subsimplices (translates of
$2^{-k} \mathbf{S}_n$ around any interior point $a \in \mathrm{int}(C)$). -/
theorem exists_geometric_subsimplex_of_mem_interior {n : ℕ} (_hn : 0 < n)
    {C : Set (Fin n → DyadicRat)} (hCgeom : IsGeometricDyadic C)
    (hCdim : dyadicDim C = n) {a : Fin n → DyadicRat} (ha : a ∈ dyadicInterior C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      let verts : Fin (n + 1) → Fin n → DyadicRat :=
        fun j ↦ a + dyadicHalf ^ k • stdDyadicSimplexVerts n j
      AffineIndependent DyadicRat verts ∧
      IsGeometricDyadic (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ∧
      (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ⊆ C := by
  classical
  rw [mem_dyadicInterior_iff, TauCeti.mem_intrinsicInterior_iff_eventually] at ha
  have hsp : affineSpan ℝ (realConvHull C) = ⊤ := by
    have hne : (realConvHull C).Nonempty := ⟨dyadicToRealVec n a, intrinsicInterior_subset
      (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ha.2)⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) hne,
      ← direction_affineSpan, realConvHull_def, affineSpan_convexHull, direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    rw [← dyadicDim_def, hCdim, Module.finrank_fin_fun]
  have hnhds : ∀ᶠ y : Fin n → ℝ in nhds (dyadicToRealVec n a), y ∈ realConvHull C := by
    filter_upwards [ha.2.2] with y hy
    exact hy (by rw [hsp]; trivial)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  let verts : Fin (n + 1) → Fin n → DyadicRat :=
    fun j ↦ a + dyadicHalf ^ k • stdDyadicSimplexVerts n j
  have hk_lt : (1 : ℝ) / (2 : ℝ) ^ k < ε / 2 := by
    have hle1 : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by
      have hnat : K + 1 ≤ 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K + 1)).le
      exact_mod_cast hnat
    have hle2 : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (hle1.trans hle2)
    exact lt_of_le_of_lt hdiv hK
  let e : DyadicAffineEquiv n :=
    { toFun := fun v ↦ a + dyadicHalf ^ k • v
      invFun := fun v ↦ (2 : DyadicRat) ^ k • (v - a)
      left_inv := fun v ↦ by
        ext i
        simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_pow, two_mul_dyadicHalf, one_pow, one_mul]
      right_inv := fun v ↦ by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_pow, dyadicHalf_mul_two, one_pow, one_mul, add_sub_cancel]
      linear :=
        { toFun := fun v ↦ dyadicHalf ^ k • v
          invFun := fun v ↦ (2 : DyadicRat) ^ k • v
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            rw [smul_comm]
          left_inv := fun v ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_pow, two_mul_dyadicHalf, one_pow, one_mul]
          right_inv := fun v ↦ by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_pow, dyadicHalf_mul_two, one_pow, one_mul] }
      map_vadd' := fun p v ↦ by
        change a + dyadicHalf ^ k • (v + p) = dyadicHalf ^ k • v + (a + dyadicHalf ^ k • p)
        rw [smul_add]
        abel }
  have hind : AffineIndependent DyadicRat verts := by
    rw [show verts = fun j ↦ e (stdDyadicSimplexVerts n j) from rfl]
    exact (affineIndependent_stdDyadicSimplexVerts n).map' e.toAffineMap e.injective
  have hrange : Set.range verts = e '' Set.range (stdDyadicSimplexVerts n) := by
    ext y
    simp [verts, e]
  have hcl_eq : (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) =
      e '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
    rw [hrange, stdDyadicSimplex_def, image_dyadicClosure_of_affineEquiv e]
  have hgeom : IsGeometricDyadic (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) := by
    rw [hcl_eq]
    exact (isGeometricDyadic_stdDyadicSimplex n).image_affineEquiv e
  have hverts_in : ∀ j : Fin (n + 1), verts j ∈ C := by
    intro j
    rw [hCgeom, mem_dyadicConvHull_iff]
    refine hεsub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : dyadicToRealVec n (verts j) - dyadicToRealVec n a =
        (1 / (2 : ℝ) ^ k) • dyadicToRealVec n (stdDyadicSimplexVerts n j) := by
      ext i
      simp only [verts, dyadicToRealVec_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [map_add, map_mul, map_pow, dyadicToReal_dyadicHalf, one_div, inv_pow]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm_le : ‖dyadicToRealVec n (stdDyadicSimplexVerts n j)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      cases j using Fin.cases with
      | zero => simp [stdDyadicSimplexVerts_zero]
      | succ l =>
        simp only [stdDyadicSimplexVerts_succ, dyadicToRealVec_apply]
        by_cases hil : i = l
        · subst hil; simp
        · simp [Pi.single_eq_of_ne hil]
    have hmul_le : (1 / (2 : ℝ) ^ k) * ‖dyadicToRealVec n (stdDyadicSimplexVerts n j)‖ ≤
        (1 / (2 : ℝ) ^ k) * 1 := by
      gcongr
    linarith [hk_lt]
  have hsubC : (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ⊆ C := by
    intro y hy
    refine dyadicClosure_induction (S := Set.range verts) (p := fun z ↦ z ∈ C)
      (fun z ⟨j, hj⟩ ↦ hj ▸ hverts_in j)
      (fun x₁ x₂ hx₁ hx₂ ↦ hCgeom.mid_mem hx₁ hx₂) hy
  exact ⟨hind, hgeom, hsubC⟩

/-- **Lemma 2.13 & Corollary 2.14 (`L:simp`, `C:geomsiml`)**:
Let $C \subseteq \mathbb{D}^n$ be an algebraic dyadic convex set of dimension $n$
generated by $n + 1$ points $x_0, \dots, x_n$. Then $x$ is affinely independent,
$C = \text{algebraicSimplexMap } x '' \text{stdDyadicSimplex } n$, and $C$ is geometric
iff $C = \text{dyadicConvHull } C$. -/
theorem algebraicSimplex_of_generators {n : ℕ}
    (x : Fin (n + 1) → Fin n → DyadicRat)
    (hdim : dyadicDim (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) = n) :
    AffineIndependent DyadicRat x ∧
    (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) =
      algebraicSimplexMap x '' (stdDyadicSimplex n : Set (Fin n → DyadicRat)) ∧
    (IsGeometricDyadic (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) ↔
      (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat)) =
        dyadicConvHull (dyadicClosure (Set.range x) : Set (Fin n → DyadicRat))) := by
  have hx_ind : AffineIndependent DyadicRat x := by
    rw [← affineIndependent_dyadicToRealVec_iff]
    rw [dyadicDim_dyadicClosure, dyadicDim_def] at hdim
    have himg : dyadicToRealVec n '' Set.range x =
        Set.range (fun j ↦ dyadicToRealVec n (x j)) := by
      ext y; simp
    rw [himg] at hdim
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun j ↦ dyadicToRealVec n (x j))
      (Fintype.card_fin (n + 1))]
    exact hdim
  refine ⟨hx_ind, (algebraicSimplexMap_image_stdDyadicSimplex x).symm, Iff.rfl⟩

/-- Non-vacuity witness for `IsDyadicPolytopeIn` and `IsDyadicPolytopeIn.isDyadicPolytopeIn_wall`
on a proper affine subspace $A \subsetneq \mathbb{D}^2$ (`x 1 = 0`). -/
theorem nonvacuity_isDyadicPolytopeIn :
    ∃ (A : AffineSubspace DyadicRat (Fin 2 → DyadicRat))
      (P W : Set (Fin 2 → DyadicRat)) (hP : IsDyadicPolytopeIn A P),
      A ≠ ⊤ ∧ IsDyadicWall hP.toDyadicGroupoid W ∧ W.Nonempty ∧ W ≠ P ∧
        IsDyadicPolytopeIn A W := by
  let A : AffineSubspace DyadicRat (Fin 2 → DyadicRat) :=
    dyadicAffineHull ({![0, 0], ![1, 0]} : Set (Fin 2 → DyadicRat))
  let P : Set (Fin 2 → DyadicRat) :=
    {p : Fin 2 → DyadicRat | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 0}
  let W : Set (Fin 2 → DyadicRat) := {![0, 0]}
  have hA_sub : ∀ p ∈ A, p 1 = 0 := by
    let L : AffineSubspace DyadicRat (Fin 2 → DyadicRat) :=
      AffineSubspace.mk' (0 : Fin 2 → DyadicRat)
        (LinearMap.proj 1 : (Fin 2 → DyadicRat) →ₗ[DyadicRat] DyadicRat).ker
    have hAL : A ≤ L := by
      rw [affineSpan_le]
      rintro p (rfl | rfl) <;>
        simp [L, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub]
    intro p hp
    have hpL := hAL hp
    simpa [L, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub] using hpL
  have hAne_top : A ≠ ⊤ := by
    intro htop
    have h01 : (![0, 1] : Fin 2 → DyadicRat) ∈ A := by rw [htop]; trivial
    have h1 : (![0, 1] : Fin 2 → DyadicRat) 1 = 0 := hA_sub _ h01
    norm_num at h1
  let S : Finset (Fin 2 → DyadicRat) := {![0, 0], ![1, 0]}
  have hSP : (S : Set (Fin 2 → DyadicRat)) ⊆ P := by
    rintro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> simp [P]
  have hS_rc : realConvHull P =
      convexHull ℝ (dyadicToRealVec 2 '' (S : Set (Fin 2 → DyadicRat))) := by
    apply Set.Subset.antisymm
    · rw [realConvHull_def]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨p, ⟨hp0, hp1, hp_snd⟩, rfl⟩
      have hpR0 : (0 : ℝ) ≤ dyadicToReal (p 0) := by
        simpa using dyadicToReal_le_iff.mpr hp0
      have hpR1 : dyadicToReal (p 0) ≤ 1 := by
        simpa using dyadicToReal_le_iff.mpr hp1
      have hcombo : dyadicToRealVec 2 p =
          (1 - dyadicToReal (p 0)) • dyadicToRealVec 2 ![0, 0] +
            dyadicToReal (p 0) • dyadicToRealVec 2 ![1, 0] := by
        ext i
        fin_cases i <;> simp [hp_snd]
      rw [hcombo]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ (dyadicToRealVec 2 '' (S : Set (Fin 2 → DyadicRat)))
          ⟨![0, 0], by simp [S], rfl⟩)
        (subset_convexHull ℝ (dyadicToRealVec 2 '' (S : Set (Fin 2 → DyadicRat)))
          ⟨![1, 0], by simp [S], rfl⟩)
        (sub_nonneg.mpr hpR1) hpR0 (sub_add_cancel 1 _)
    · rw [realConvHull_def]
      exact convexHull_mono (Set.image_mono hSP)
  have hP_eq : P = subspaceConvHull A P := by
    apply Set.Subset.antisymm
    · intro p hp
      refine ⟨subset_convexHull ℝ (dyadicToRealVec 2 '' P) ⟨p, hp, rfl⟩, ?_⟩
      have hp_line : p =
          AffineMap.lineMap (![0, 0] : Fin 2 → DyadicRat) ![1, 0] (p 0) := by
        ext i
        fin_cases i <;> simp [AffineMap.lineMap_apply_module, hp.2.2]
      rw [hp_line]
      exact AffineMap.lineMap_mem (p 0)
        (subset_affineSpan _ _ (by simp)) (subset_affineSpan _ _ (by simp))
    · rintro p ⟨hp_rc, hpA⟩
      have hp1 : p 1 = 0 := hA_sub p hpA
      rw [mem_dyadicConvHull_iff, hS_rc] at hp_rc
      have himg : dyadicToRealVec 2 '' (S : Set (Fin 2 → DyadicRat)) =
          {dyadicToRealVec 2 ![0, 0], dyadicToRealVec 2 ![1, 0]} := by
        ext y
        simp [S]
      rw [himg, convexHull_pair] at hp_rc
      obtain ⟨a, b, ha0, hb0, hab1, hcomb⟩ := hp_rc
      have h0 : dyadicToReal (p 0) = b := by
        have hcomb0 := congrFun hcomb 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
          Matrix.cons_val_zero, map_zero, mul_zero, map_one, mul_one, zero_add] at hcomb0
        exact hcomb0.symm
      refine ⟨dyadicToReal_le_iff.mp (by rw [map_zero, h0]; exact hb0),
        dyadicToReal_le_iff.mp (by rw [map_one, h0]; linarith), hp1⟩
  have hP : IsDyadicPolytopeIn A P := ⟨⟨![0, 0], by simp [P]⟩, hP_eq, S, hSP, hS_rc⟩
  have hWne : W.Nonempty := ⟨![0, 0], rfl⟩
  have hWneP : W ≠ P := fun h ↦ by
    have h10 : (![1, 0] : Fin 2 → DyadicRat) ∈ P := by simp [P]
    rw [← h] at h10
    have h0 := congrFun h10 0
    norm_num at h0
  have hW : IsDyadicWall hP.toDyadicGroupoid W := by
    refine ⟨?_, fun a ha b hb ↦ ?_⟩
    · rintro _ rfl
      simp [P]
    · simp only [W, Set.mem_singleton_iff]
      constructor
      · intro hmid
        have hmid0 : dyadicToReal (dyadicMid a b 0) = 0 := by rw [hmid]; simp
        rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul,
          dyadicToReal_dyadicHalf, map_add] at hmid0
        have ha0 : 0 ≤ dyadicToReal (a 0) := by
          simpa using dyadicToReal_le_iff.mpr ha.1
        have hb0 : 0 ≤ dyadicToReal (b 0) := by
          simpa using dyadicToReal_le_iff.mpr hb.1
        have ha0' : a 0 = 0 := dyadicToReal_injective (by rw [map_zero]; linarith)
        have hb0' : b 0 = 0 := dyadicToReal_injective (by rw [map_zero]; linarith)
        exact ⟨by ext i; fin_cases i <;> simp [ha0', ha.2.2],
          by ext i; fin_cases i <;> simp [hb0', hb.2.2]⟩
      · rintro ⟨rfl, rfl⟩
        simp
  exact ⟨A, P, W, hP, hAne_top, hW, hWne, hWneP, hP.isDyadicPolytopeIn_wall hW hWne⟩

end Papers.arxiv_2403_17028
