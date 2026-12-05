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

public import Papers.arxiv_2403_17028.GroupoidInterior

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Dyadic Semipolytopes, Walls, and Finite Generation

This file formalizes Section 4 of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`):

1. **Semipolytopes and $A$-semipolytopes (`IsDyadicSemipolytope`, `IsDyadicSemipolytopeIn`)**:
   subgroupoids of a dyadic polytope (or $A$-polytope) sharing the same extreme points and
   relative interior, together with convex-hull, dimension, and vertex APIs.
2. **Walls of semipolytopes (`P:wallsepol`)**: characterization of walls as intersections with walls
   of $\mathrm{conv}_{\mathbb{D}}(S)$, and proof that each nonempty wall is an $A$-semipolytope in
   its affine $\mathbb{D}$-hull.
3. **Finitely generated algebraic dyadic convex sets (`L:fingenalg`, `P:fingencon`)**: proof that
   every nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ is an $A$-semipolytope in its
   affine $\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(C)$ and is isomorphic as a
   `DyadicGroupoid` to a semipolytope in $\mathbb{D}^n$ ($n = \dim C$).
4. **Finite generation of semipolytopes (`L:Slines`, `P:spolfing`)**: line-intersection lemma into
   maximal walls of a semipolytope and proof that every semipolytope (and every $A$-semipolytope)
   is finitely generated as a `DyadicGroupoid`.

## Main declarations

- `IsDyadicSemipolytopeIn`, `IsDyadicSemipolytope`
- `isDyadicWall_semipolytope_iff`, `IsDyadicWall.isDyadicSemipolytopeIn` (`P:wallsepol`)
- `isDyadicPolytopeIn_subspaceConvHull_of_finset_dyadicClosure` (`L:fingenalg`)
- `isDyadicSemipolytopeIn_of_finset_dyadicClosure` (`L:fingenalg`)
- `isDyadicWall_finset_dyadicClosure_iff` (`L:fingenalg`)
- `exists_semipolytope_equiv_of_finset_dyadicClosure` (`P:fingencon`)
- `isMaximalProperWall_inter_facet`, `exists_mem_wall_and_interior_between` (`L:Slines`)
- `IsDyadicSemipolytope.finite_generating`,
  `IsDyadicSemipolytopeIn.finite_generating` (`P:spolfing`)

## Source correspondence

Formalizes Section 4 (`D:qpol`, `E:Aconv`, `P:wallsepol`, `L:fingenalg`, `P:fingencon`, `L:Slines`,
`P:spolfing`) of `arXiv:2403.17028v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Semipolytopes and $A$-semipolytopes -/

/-- A subset $D \subseteq A$ of an affine $\mathbb{D}$-subspace $A \le \mathbb{D}^n$ is an
**$A$-semipolytope** (`IsDyadicSemipolytopeIn A D`) if $D$ is a subgroupoid of an $A$-polytope
$C$ (`IsDyadicPolytopeIn A C`) having the same extreme points and the same relative interior. -/
def IsDyadicSemipolytopeIn {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (D : Set (Fin n → DyadicRat)) : Prop :=
  (∀ a b, a ∈ D → b ∈ D → dyadicMid a b ∈ D) ∧
    ∃ C : Set (Fin n → DyadicRat), IsDyadicPolytopeIn A C ∧ D ⊆ C ∧
      (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' D ∧
      dyadicInterior D = dyadicInterior C

theorem isDyadicSemipolytopeIn_def {n : ℕ} (A : AffineSubspace DyadicRat (Fin n → DyadicRat))
    (D : Set (Fin n → DyadicRat)) :
    IsDyadicSemipolytopeIn A D =
      ((∀ a b, a ∈ D → b ∈ D → dyadicMid a b ∈ D) ∧
        ∃ C : Set (Fin n → DyadicRat), IsDyadicPolytopeIn A C ∧ D ⊆ C ∧
          (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' D ∧
          dyadicInterior D = dyadicInterior C) := rfl

/-- The underlying `DyadicGroupoid` of an $A$-semipolytope `D`. -/
def IsDyadicSemipolytopeIn.toDyadicGroupoid {n : ℕ}
    {A : AffineSubspace DyadicRat (Fin n → DyadicRat)} {D : Set (Fin n → DyadicRat)}
    (hD : IsDyadicSemipolytopeIn A D) : DyadicGroupoid (Fin n → DyadicRat) where
  carrier := D
  mid_mem' {_ _} ha hb := hD.1 _ _ ha hb

private theorem subset_dyadicConvHull {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    S ⊆ dyadicConvHull S := fun x hx ↦
  mem_dyadicConvHull_iff.mpr (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)

/-- A subset $S \subseteq \mathbb{D}^n$ is a **dyadic semipolytope** (`IsDyadicSemipolytope S`) if
it is a subgroupoid of a dyadic polytope $C$ (`IsDyadicPolytope C`) having the same extreme
points and the same relative interior $\mathrm{int}(S) = \mathrm{int}(C)$. -/
def IsDyadicSemipolytope {n : ℕ} (S : Set (Fin n → DyadicRat)) : Prop :=
  (∀ a b, a ∈ S → b ∈ S → dyadicMid a b ∈ S) ∧
    ∃ C : Set (Fin n → DyadicRat), IsDyadicPolytope C ∧ S ⊆ C ∧
      (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' S ∧
      dyadicInterior S = dyadicInterior C

theorem isDyadicSemipolytope_def {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    IsDyadicSemipolytope S =
      ((∀ a b, a ∈ S → b ∈ S → dyadicMid a b ∈ S) ∧
        ∃ C : Set (Fin n → DyadicRat), IsDyadicPolytope C ∧ S ⊆ C ∧
          (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' S ∧
          dyadicInterior S = dyadicInterior C) := rfl

/-- The underlying `DyadicGroupoid` of a semipolytope `S`. -/
def IsDyadicSemipolytope.toDyadicGroupoid {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : DyadicGroupoid (Fin n → DyadicRat) where
  carrier := S
  mid_mem' {_ _} ha hb := hS.1 _ _ ha hb

/-- For a semipolytope `S` and its bounding polytope `C`, `realConvHull C = realConvHull S`. -/
theorem IsDyadicSemipolytope.realConvHull_eq_of_witness {n : ℕ} {S C : Set (Fin n → DyadicRat)}
    (hC : IsDyadicPolytope C) (hSC : S ⊆ C)
    (hVerts : (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' S) :
    realConvHull C = realConvHull S :=
  Set.Subset.antisymm
    (by conv_lhs => rw [hC.isPolytope_realConvHull.convexHull_extremePoints]
        exact convexHull_min (hVerts.trans fun _ ⟨x, hx, h⟩ ↦
          subset_convexHull ℝ _ ⟨x, hx, h⟩) (convex_convexHull ℝ _))
    (convexHull_mono (Set.image_mono hSC))

/-- Any bounding polytope `C` of a semipolytope `S` equals `dyadicConvHull S`. -/
theorem IsDyadicSemipolytope.witness_eq_dyadicConvHull {n : ℕ} {S C : Set (Fin n → DyadicRat)}
    (hC : IsDyadicPolytope C) (hSC : S ⊆ C)
    (hVerts : (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' S) :
    C = dyadicConvHull S := by
  have hrc := IsDyadicSemipolytope.realConvHull_eq_of_witness hC hSC hVerts
  rw [hC.2.1]; ext x; simp only [mem_dyadicConvHull_iff, hrc]

/-- The convex $\mathbb{D}$-hull $\mathrm{conv}_{\mathbb{D}}(S)$ of a semipolytope $S$ is a
dyadic polytope. -/
theorem IsDyadicSemipolytope.isDyadicPolytope_convHull {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : IsDyadicPolytope (dyadicConvHull S) := by
  obtain ⟨_, C, hC, hSC, hVerts, _⟩ := hS
  rwa [← IsDyadicSemipolytope.witness_eq_dyadicConvHull hC hSC hVerts]

/-- Every semipolytope $S$ is nonempty. -/
theorem IsDyadicSemipolytope.nonempty {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : S.Nonempty := by
  obtain ⟨_, C, hC, hSC, hVerts, _⟩ := hS
  have hrc := IsDyadicSemipolytope.realConvHull_eq_of_witness hC hSC hVerts
  obtain ⟨c, hc⟩ := hC.1
  have hc_rc : dyadicToRealVec n c ∈ realConvHull S := hrc ▸ subset_convexHull ℝ _ ⟨c, hc, rfl⟩
  by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
  rw [hem, realConvHull_def, Set.image_empty, convexHull_empty] at hc_rc; exact hc_rc

/-- Every semipolytope has the same relative interior as its convex $\mathbb{D}$-hull. -/
theorem IsDyadicSemipolytope.dyadicInterior_eq {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) :
    dyadicInterior S = dyadicInterior (dyadicConvHull S) := by
  obtain ⟨_, C, hC, hSC, hVerts, hint⟩ := hS
  rwa [← IsDyadicSemipolytope.witness_eq_dyadicConvHull hC hSC hVerts]

/-- Every semipolytope is contained in its convex $\mathbb{D}$-hull. -/
theorem IsDyadicSemipolytope.subset_convHull {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : S ⊆ dyadicConvHull S := by
  obtain ⟨_, C, hC, hSC, hVerts, _⟩ := hS
  rwa [← IsDyadicSemipolytope.witness_eq_dyadicConvHull hC hSC hVerts]

/-- A semipolytope has the same dyadic dimension as its convex $\mathbb{D}$-hull. -/
theorem IsDyadicSemipolytope.dyadicDim_eq {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (_hS : IsDyadicSemipolytope S) : dyadicDim S = dyadicDim (dyadicConvHull S) := by
  rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← realConvHull_def,
    ← realConvHull_dyadicConvHull, realConvHull_def, affineSpan_convexHull, direction_affineSpan,
    ← dyadicDim_def]

/-- All extreme points of `realConvHull S` lie in the image of `S`. -/
theorem IsDyadicSemipolytope.extremePoints_subset {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) :
    (realConvHull S).extremePoints ℝ ⊆ dyadicToRealVec n '' S := by
  obtain ⟨_, C, hC, hSC, hVerts, _⟩ := hS
  rwa [← IsDyadicSemipolytope.realConvHull_eq_of_witness hC hSC hVerts]

/-- Every semipolytope contains its own relative interior. -/
theorem IsDyadicSemipolytope.dyadicInterior_subset {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : dyadicInterior S ⊆ S :=
  dyadicInterior_subset_of_dyadicGroupoid hS.toDyadicGroupoid

/-- Every semipolytope in $\mathbb{D}^n$ is a semipolytope in the top subspace `⊤`. -/
theorem IsDyadicSemipolytope.isDyadicSemipolytopeIn_top {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) :
    IsDyadicSemipolytopeIn (⊤ : AffineSubspace DyadicRat (Fin n → DyadicRat)) S := by
  obtain ⟨hmid, C, hC, hSC, hVerts, hint⟩ := hS
  exact ⟨hmid, C, hC.isDyadicPolytopeIn_top, hSC, hVerts, hint⟩

/-- Every $A$-semipolytope in the top subspace `⊤` is a semipolytope. -/
theorem isDyadicSemipolytope_iff_top {n : ℕ} {S : Set (Fin n → DyadicRat)} :
    IsDyadicSemipolytope S ↔
      IsDyadicSemipolytopeIn (⊤ : AffineSubspace DyadicRat (Fin n → DyadicRat)) S := by
  constructor
  · exact IsDyadicSemipolytope.isDyadicSemipolytopeIn_top
  · rintro ⟨hmid, C, hC, hSC, hVerts, hint⟩
    refine ⟨hmid, C, ⟨hC.1, ?_, hC.2.2⟩, hSC, hVerts, hint⟩
    ext x
    have := congrArg (x ∈ ·) hC.2.1
    simpa [mem_subspaceConvHull_iff] using this

/-! ### Walls of semipolytopes (`P:wallsepol`) -/

/-- Characterization of walls of a semipolytope: $W \subseteq S$ is a wall of $S$ if and only
if $W = S \cap W'$ for some wall $W'$ of $\mathrm{conv}_{\mathbb{D}}(S)$. -/
theorem isDyadicWall_semipolytope_iff {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) (W : Set (Fin n → DyadicRat)) :
    IsDyadicWall hS.toDyadicGroupoid W ↔
      ∃ W' : Set (Fin n → DyadicRat),
        IsDyadicWall hS.isDyadicPolytope_convHull.toDyadicGroupoid W' ∧ W = S ∩ W' := by
  classical
  constructor
  · intro hW
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · refine ⟨∅, ⟨Set.empty_subset _, fun a ha b hb ↦ by simp⟩, by simp⟩
    · have hPoly : Convex.IsPolytope (realConvHull (dyadicConvHull S)) :=
        hS.isDyadicPolytope_convHull.isPolytope_realConvHull
      have hrcS : realConvHull (dyadicConvHull S) = realConvHull S := realConvHull_dyadicConvHull S
      let S_faces : Set (Set (Fin n → ℝ)) :=
        {G : Set (Fin n → ℝ) | Convex.IsFace (realConvHull S) G ∧ realConvHull W ⊆ G}
      have hS_fin : S_faces.Finite := (hrcS ▸ hPoly).finite_faces.subset fun _ h ↦ h.1
      let F : Set (Fin n → ℝ) := ⋂₀ S_faces
      have hF_face : Convex.IsFace (realConvHull S) F := by
        change IsExposed ℝ (realConvHull S) (⋂₀ S_faces)
        rw [← hS_fin.coe_toFinset]
        exact IsExposed.sInter ⟨realConvHull S, hS_fin.mem_toFinset.mpr
          ⟨Convex.isFace_self _, convexHull_mono (Set.image_mono hW.subset)⟩⟩
          fun _ hG ↦ (hS_fin.mem_toFinset.mp hG).1
      have hW_sub_F : realConvHull W ⊆ F := fun _ hx _ hG ↦ hG.2 hx
      have hF_ne : F.Nonempty := by
        obtain ⟨w₀, hw₀⟩ := hWne
        exact ⟨dyadicToRealVec n w₀, hW_sub_F (subset_convexHull ℝ _ ⟨w₀, hw₀, rfl⟩)⟩
      have hF_poly : Convex.IsPolytope F := (hrcS ▸ hPoly).of_isFace hF_face
      obtain ⟨w₀, hw₀⟩ := hWne
      have hrcW_ne : (realConvHull W).Nonempty :=
        ⟨dyadicToRealVec n w₀, subset_convexHull ℝ _ ⟨w₀, hw₀, rfl⟩⟩
      obtain ⟨p₀, hp₀int⟩ := hrcW_ne.intrinsicInterior (convex_convexHull ℝ _)
      have hp₀F : p₀ ∈ F := hW_sub_F (intrinsicInterior_subset hp₀int)
      let G : Set (Fin n → ℝ) := Convex.minimalFace F p₀
      have hG_faceF : Convex.IsFace F G := Convex.isFace_minimalFace hF_poly hp₀F
      have hG_faceS : Convex.IsFace (realConvHull S) G :=
        hF_face.trans (hrcS ▸ hPoly) hG_faceF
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
            rw [hcombo]; exact Convex.mem_minimalFace F p₀
          have hden_pos : 0 < 1 + t0 := by linarith
          exact hG_faceF.mem_left_of_open_combo hyF hzF
            ⟨by positivity, (div_lt_one hden_pos).mpr (by linarith)⟩ hp₀G
      have hF_sub_G : F ⊆ G := Set.sInter_subset_of_mem ⟨hG_faceS, hW_sub_G⟩
      have hGF : G = F := Set.Subset.antisymm hG_faceF.subset hF_sub_G
      have hp₀intF : p₀ ∈ intrinsicInterior ℝ F := by
        rw [← hGF]; exact Convex.mem_intrinsicInterior_minimalFace hF_poly hp₀F
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀intF
      obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hp₀intF.2
      obtain ⟨d, hdW, hdist⟩ := exists_mem_dyadicGroupoid_near_convexHull
        (W := hW.toDyadicGroupoid) (intrinsicInterior_subset hp₀int) hδpos
      have hd_intF : dyadicToRealVec n d ∈ intrinsicInterior ℝ F := by
        have hdF : dyadicToRealVec n d ∈ F := hW_sub_F (subset_convexHull ℝ _ ⟨d, hdW, rfl⟩)
        rw [TauCeti.mem_intrinsicInterior_iff_eventually]
        refine ⟨subset_affineSpan ℝ _ hdF, ?_⟩
        have hball_nhds : Metric.ball p₀ δ ∈ nhds (dyadicToRealVec n d) :=
          Metric.isOpen_ball.mem_nhds hdist
        filter_upwards [hball_nhds] with y hy
        exact hball hy
      let W' : Set (Fin n → DyadicRat) := (dyadicToRealVec n) ⁻¹' F
      have hW'_wall : IsDyadicWall hS.isDyadicPolytope_convHull.toDyadicGroupoid W' :=
        isDyadicWall_inter_face hS.isDyadicPolytope_convHull (hrcS.symm ▸ hF_face)
      refine ⟨W', hW'_wall, Set.Subset.antisymm ?_ ?_⟩
      · intro x hxW
        exact ⟨hW.subset hxW, hW_sub_F (subset_convexHull ℝ _ ⟨x, hxW, rfl⟩)⟩
      · rintro x ⟨hxS, hxW'⟩
        let G_grp : DyadicGroupoid (Fin n → DyadicRat) :=
          { carrier := S ∩ W'
            mid_mem' := fun {a b} ⟨haS, haW'⟩ ⟨hbS, hbW'⟩ ↦
              ⟨hS.1 a b haS hbS, hW'_wall.toDyadicGroupoid.mid_mem haW' hbW'⟩ }
        have hrcG : realConvHull (G_grp : Set (Fin n → DyadicRat)) = F := by
          apply Set.Subset.antisymm
          · refine convexHull_min ?_ hF_poly.convex
            rintro _ ⟨x, ⟨_, hxW'⟩, rfl⟩
            exact hxW'
          · conv_lhs => rw [hF_poly.convexHull_extremePoints]
            refine convexHull_mono fun y hyF ↦ ?_
            rw [hF_face.extremePoints_eq] at hyF
            obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset hyF.1
            exact ⟨z, ⟨hzS, hyF.2⟩, rfl⟩
        have hdG : d ∈ G_grp := ⟨hW.subset hdW, hW_sub_F (subset_convexHull ℝ _ ⟨d, hdW, rfl⟩)⟩
        have hxG : x ∈ G_grp := ⟨hxS, hxW'⟩
        rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hd_intF
        obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hd_intF.2
        let N_dx : ℝ := 1 + ‖dyadicToRealVec n (d - x)‖
        have hN_pos : 0 < N_dx := by positivity
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (ε / 2) / N_dx by positivity)
        have hk_lt : (1 / 2 : ℝ) ^ (k + 1) * N_dx < ε / 2 := by
          have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
          have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := by
            have hinv : (1 / 2 : ℝ) ^ (k + 1) = (2 ^ (k + 1) : ℝ)⁻¹ := by
              rw [one_div, inv_pow]
            rw [hinv]
            simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
          calc (1 / 2 : ℝ) ^ (k + 1) * N_dx
              < ((ε / 2) / N_dx) * N_dx :=
                mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 hk) hN_pos
            _ = ε / 2 := div_mul_cancel₀ _ hN_pos.ne'
        let y_k : Fin n → DyadicRat := d + dyadicHalf ^ (k + 1) • (d - x)
        have hyk_aff : y_k ∈ dyadicAffineHull (G_grp : Set (Fin n → DyadicRat)) := by
          have hsub : d -ᵥ x ∈ (dyadicAffineHull (G_grp : Set (Fin n → DyadicRat))).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan DyadicRat _ hdG)
              (subset_affineSpan DyadicRat _ hxG)
          have hv := AffineSubspace.vadd_mem_of_mem_direction
            (Submodule.smul_mem _ (dyadicHalf ^ (k + 1)) hsub)
            (subset_affineSpan DyadicRat _ hdG)
          simpa [y_k, vadd_eq_add, vsub_eq_sub, add_comm] using hv
        have hyk_intF : dyadicToRealVec n y_k ∈ intrinsicInterior ℝ F := by
          have hdist_yk : dist (dyadicToRealVec n y_k) (dyadicToRealVec n d) < ε / 2 := by
            rw [dist_eq_norm]
            have hdiff : dyadicToRealVec n y_k - dyadicToRealVec n d =
                ((1 / 2 : ℝ) ^ (k + 1)) • dyadicToRealVec n (d - x) := by
              ext i
              simp only [y_k, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow,
                dyadicToReal_dyadicHalf]
              ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hle : ‖dyadicToRealVec n (d - x)‖ ≤ N_dx := by simp [N_dx]
            calc (1 / 2 : ℝ) ^ (k + 1) * ‖dyadicToRealVec n (d - x)‖
                ≤ (1 / 2 : ℝ) ^ (k + 1) * N_dx := by gcongr
              _ < ε / 2 := hk_lt
          have hyk_span : dyadicToRealVec n y_k ∈ affineSpan ℝ F := by
            have hsub : dyadicToRealVec n d -ᵥ dyadicToRealVec n x ∈
                (affineSpan ℝ F).direction := by
              rw [direction_affineSpan]
              exact vsub_mem_vectorSpan ℝ hdG.2 hxW'
            have hv := AffineSubspace.vadd_mem_of_mem_direction
              (Submodule.smul_mem _ ((1 / 2 : ℝ) ^ (k + 1)) hsub)
              (subset_affineSpan ℝ _ hdG.2)
            have heq : ((1 / 2 : ℝ) ^ (k + 1)) • (dyadicToRealVec n d -ᵥ dyadicToRealVec n x) +ᵥ
                dyadicToRealVec n d = dyadicToRealVec n y_k := by
              ext i
              simp only [y_k, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                smul_eq_mul, dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow,
                dyadicToReal_dyadicHalf]
              ring
            rwa [← heq]
          rw [TauCeti.mem_intrinsicInterior_iff_eventually]
          refine ⟨hyk_span, Metric.mem_nhds_iff.mpr ⟨ε / 2, by positivity, fun z hz ↦ ?_⟩⟩
          exact hεball (Metric.mem_ball.mpr ((dist_triangle z (dyadicToRealVec n y_k)
            (dyadicToRealVec n d)).trans_lt (by linarith [Metric.mem_ball.mp hz])))
        have hyk_G : y_k ∈ G_grp := by
          apply dyadicInterior_subset_of_dyadicGroupoid G_grp
          rw [mem_dyadicInterior_iff, hrcG]
          exact ⟨hyk_aff, hyk_intF⟩
        let m : ℕ → Fin n → DyadicRat := fun j ↦ d + dyadicHalf ^ j • (x - d)
        have hm0 : m 0 = x := by simp [m]
        have hm_succ : ∀ j : ℕ, m (j + 1) = dyadicMid d (m j) := fun j ↦ by
          funext i
          simp only [m, dyadicMid_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [pow_succ]
          calc d i + (dyadicHalf ^ j * dyadicHalf) * (x i - d i)
              = dyadicHalf * (d i + (d i + dyadicHalf ^ j * (x i - d i))) -
                  (2 * dyadicHalf - 1) * d i := by ring
            _ = dyadicHalf * (d i + (d i + dyadicHalf ^ j * (x i - d i))) := by
                  rw [two_mul_dyadicHalf, sub_self, zero_mul, sub_zero]
        have hm_S : ∀ j : ℕ, m j ∈ S := by
          intro j
          induction j with
          | zero => rw [hm0]; exact hxS
          | succ j ih => rw [hm_succ]; exact hS.1 _ _ (hW.subset hdW) ih
        have hmid_d : dyadicMid (m (k + 1)) y_k = d := by
          funext i
          simp only [m, y_k, dyadicMid_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          calc dyadicHalf * (d i + dyadicHalf ^ (k + 1) * (x i - d i) +
                  (d i + dyadicHalf ^ (k + 1) * (d i - x i)))
              = (2 * dyadicHalf) * d i := by ring
            _ = d i := by rw [two_mul_dyadicHalf, one_mul]
        have hmk1_W : m (k + 1) ∈ W := by
          have := (hW.mid_mem_iff (hm_S (k + 1)) hyk_G.1).mp (hmid_d ▸ hdW)
          exact this.1
        have hdesc : ∀ s : ℕ, s ≤ k + 1 → m (k + 1 - s) ∈ W := by
          intro s hs
          induction s with
          | zero => simpa using hmk1_W
          | succ s ih =>
            have hs' : s ≤ k + 1 := by omega
            have hstep := ih hs'
            have heq : k + 1 - s = (k + 1 - (s + 1)) + 1 := by omega
            rw [heq, hm_succ] at hstep
            exact ((hW.mid_mem_iff (hW.subset hdW) (hm_S _)).mp hstep).2
        rw [← hm0]
        simpa using hdesc (k + 1) le_rfl
  · rintro ⟨W', hW', rfl⟩
    refine ⟨Set.inter_subset_left, fun a haS b hbS ↦ ?_⟩
    have haC : a ∈ dyadicConvHull S := hS.subset_convHull haS
    have hbC : b ∈ dyadicConvHull S := hS.subset_convHull hbS
    constructor
    · rintro ⟨_, hmid⟩
      exact ⟨⟨haS, ((hW'.mid_mem_iff haC hbC).mp hmid).1⟩,
        ⟨hbS, ((hW'.mid_mem_iff haC hbC).mp hmid).2⟩⟩
    · rintro ⟨⟨_, haW'⟩, ⟨_, hbW'⟩⟩
      exact ⟨hS.1 a b haS hbS, (hW'.mid_mem_iff haC hbC).mpr ⟨haW', hbW'⟩⟩

/-- Every nonempty wall $W$ of a semipolytope $S$ is an $A$-semipolytope in its affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(W)$ (`P:wallsepol` (b)). -/
theorem IsDyadicWall.isDyadicSemipolytopeIn {n : ℕ} {S : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) {W : Set (Fin n → DyadicRat)}
    (hW : IsDyadicWall hS.toDyadicGroupoid W) (hWne : W.Nonempty) :
    IsDyadicSemipolytopeIn (dyadicAffineHull W) W := by
  classical
  obtain ⟨W', hW', rfl⟩ := (isDyadicWall_semipolytope_iff hS W).mp hW
  have hW'ne : W'.Nonempty := hWne.mono Set.inter_subset_right
  have hW'dp : IsDyadicPolytope W' := IsDyadicWall.isDyadicPolytope hS.isDyadicPolytope_convHull hW'
    hW'ne
  obtain ⟨hF_face, _⟩ := isDyadicWall_realConvHull_isFace hS.isDyadicPolytope_convHull hW'
  have hrcS : realConvHull (dyadicConvHull S) = realConvHull S := realConvHull_dyadicConvHull S
  have hF_poly : Convex.IsPolytope (realConvHull W') :=
    hS.isDyadicPolytope_convHull.isPolytope_realConvHull.of_isFace hF_face
  have hrc_eq : realConvHull (S ∩ W') = realConvHull W' := by
    apply Set.Subset.antisymm
    · exact convexHull_mono (Set.image_mono Set.inter_subset_right)
    · conv_lhs => rw [hF_poly.convexHull_extremePoints]
      refine convexHull_mono fun y hy ↦ ?_
      rw [hF_face.extremePoints_eq] at hy
      obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset (by simpa [hrcS] using hy.1)
      have hzW' : z ∈ W' := by
        rw [hW'dp.2.1, mem_dyadicConvHull_iff]
        exact hy.2
      exact ⟨z, ⟨hzS, hzW'⟩, rfl⟩
  let A : AffineSubspace DyadicRat (Fin n → DyadicRat) := dyadicAffineHull (S ∩ W')
  let C : Set (Fin n → DyadicRat) := subspaceConvHull A (S ∩ W')
  have hC_rc : realConvHull C = realConvHull (S ∩ W') := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨x, hxC, rfl⟩
      exact (mem_subspaceConvHull_iff.mp hxC).1
    · refine convexHull_mono (Set.image_mono fun x hx ↦ ?_)
      rw [mem_subspaceConvHull_iff]
      exact ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  have hC_aff : dyadicAffineHull C = A := by
    apply le_antisymm
    · change affineSpan DyadicRat C ≤ A
      rw [affineSpan_le]
      intro x hxC
      exact (mem_subspaceConvHull_iff.mp hxC).2
    · exact affineSpan_mono DyadicRat fun x hx ↦
        mem_subspaceConvHull_iff.mpr
          ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  have hVerts_sub : (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec n '' (S ∩ W') := by
    rw [hC_rc, hrc_eq]
    intro y hy
    rw [hF_face.extremePoints_eq] at hy
    obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset (by simpa [hrcS] using hy.1)
    have hzW' : z ∈ W' := by
      rw [hW'dp.2.1, mem_dyadicConvHull_iff]
      exact hy.2
    exact ⟨z, ⟨hzS, hzW'⟩, rfl⟩
  have hSv_fin : (realConvHull C).extremePoints ℝ |>.Finite := by
    rw [hC_rc, hrc_eq]
    exact hF_poly.extremePoints_finite
  have hSv_ex : ∃ S_v : Finset (Fin n → DyadicRat),
      (S_v : Set (Fin n → DyadicRat)) ⊆ C ∧
      realConvHull C = convexHull ℝ (dyadicToRealVec n '' (S_v : Set (Fin n → DyadicRat))) := by
    have hverts_in : ∀ y : (realConvHull C).extremePoints ℝ,
        ∃ z ∈ S ∩ W', dyadicToRealVec n z = y.1 := fun y ↦ hVerts_sub y.2
    choose v hv_mem hv_eq using hverts_in
    let _ : Fintype ((realConvHull C).extremePoints ℝ) := hSv_fin.fintype
    refine ⟨Finset.univ.image v, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact mem_subspaceConvHull_iff.mpr
        ⟨subset_convexHull ℝ _ ⟨v y, hv_mem y, rfl⟩, subset_affineSpan DyadicRat _ (hv_mem y)⟩
    · have h_ex : realConvHull C = convexHull ℝ ((realConvHull C).extremePoints ℝ) := by
        rw [hC_rc, hrc_eq]
        exact hF_poly.convexHull_extremePoints
      apply Set.Subset.antisymm
      · conv_lhs => rw [h_ex]
        refine convexHull_mono fun y hy ↦ ?_
        refine ⟨v ⟨y, hy⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          hv_eq ⟨y, hy⟩⟩
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨z, hz, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hz
        obtain ⟨y, _, rfl⟩ := hz
        exact subset_convexHull ℝ _ ⟨v y, mem_subspaceConvHull_iff.mpr
          ⟨subset_convexHull ℝ _ ⟨v y, hv_mem y, rfl⟩,
            subset_affineSpan DyadicRat _ (hv_mem y)⟩, rfl⟩
  refine ⟨fun a b ha hb ↦ hW.toDyadicGroupoid.mid_mem ha hb, C, ?_, ?_, hVerts_sub, ?_⟩
  · refine ⟨hWne.mono fun x hx ↦ mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩, ?_, hSv_ex⟩
    ext x
    simp only [C, mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, hC_rc]
    rfl
  · intro x hx
    exact mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  · ext x
    simp only [mem_dyadicInterior_iff, hC_aff, hC_rc]
    rfl

/-! ### Finitely generated subgroupoids: `L:fingenalg` and `P:fingencon` -/

/-- Pull back a nonempty `IsDyadicSemipolytopeIn (dyadicAffineHull D) D` along an affine
embedding `Fin d →ᵃ Fin p` with range `dyadicAffineHull D` to obtain a full-dimensional
semipolytope in `Fin d → DyadicRat`, and identify `f '' dyadicConvHull (f ⁻¹' D)` with
`subspaceConvHull (dyadicAffineHull D) D`. -/
private theorem isDyadicSemipolytope_pullback_of_isDyadicSemipolytopeIn {p : ℕ}
    {D : Set (Fin p → DyadicRat)}
    (hD : IsDyadicSemipolytopeIn (dyadicAffineHull D) D) (hDne : D.Nonempty) :
    ∃ (d : ℕ) (f : (Fin d → DyadicRat) →ᵃ[DyadicRat] (Fin p → DyadicRat))
      (Q : Set (Fin d → DyadicRat)),
      d = dyadicDim D ∧ Function.Injective f ∧
        Set.range f = (dyadicAffineHull D : Set (Fin p → DyadicRat)) ∧
        f '' Q = D ∧ IsDyadicSemipolytope Q ∧ dyadicDim Q = d ∧
        f '' dyadicConvHull Q = subspaceConvHull (dyadicAffineHull D) D := by
  classical
  let A : AffineSubspace DyadicRat (Fin p → DyadicRat) := dyadicAffineHull D
  have hAne : (A : Set (Fin p → DyadicRat)).Nonempty :=
    ⟨hDne.some, subset_affineSpan DyadicRat _ hDne.some_mem⟩
  obtain ⟨d, f, _, hf_inj, hf_range⟩ := exists_affineEquiv_dyadicSubspace A hAne
  obtain ⟨hmidD, C, hC, hDC, hVerts, _⟩ := hD
  let Q : Set (Fin d → DyadicRat) := f ⁻¹' D
  let C_Q : Set (Fin d → DyadicRat) := f ⁻¹' C
  have hD_sub : D ⊆ Set.range f := fun y hy ↦ hf_range ▸ subset_affineSpan DyadicRat _ hy
  have hfQ : f '' Q = D := Set.image_preimage_eq_iff.mpr hD_sub
  have hC_sub : C ⊆ Set.range f := fun y hy ↦ by
    have hyC := hy; rw [hC.2.1, mem_subspaceConvHull_iff] at hyC; exact hf_range ▸ hyC.2
  have hfCQ : f '' C_Q = C := Set.image_preimage_eq_iff.mpr hC_sub
  have hCQ_ne : C_Q.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hC.1; obtain ⟨u₀, hu₀⟩ := hC_sub hx₀
    exact ⟨u₀, show f u₀ ∈ C from hu₀ ▸ hx₀⟩
  have hrc_CQ : (dyadicAffineMapToReal f) '' realConvHull C_Q = realConvHull C := by
    rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
      show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
        (dyadicToRealVec p) ∘ f from funext (fun u ↦ dyadicAffineMapToReal_comp_vec f u),
      Set.image_comp, hfCQ]
  have hCQ_geom : IsGeometricDyadic C_Q := by
    refine Set.Subset.antisymm (subset_dyadicConvHull C_Q) fun u hu ↦ ?_
    rw [mem_dyadicConvHull_iff] at hu; change f u ∈ C; rw [hC.2.1, mem_subspaceConvHull_iff]
    exact ⟨by rw [mem_dyadicConvHull_iff, ← hrc_CQ]; exact ⟨_, hu,
      dyadicAffineMapToReal_comp_vec f u⟩,
      by change f u ∈ (A : Set _); rw [← hf_range]; exact ⟨u, rfl⟩⟩
  have hCQ_verts : ∃ X_Q : Finset (Fin d → DyadicRat),
      (X_Q : Set (Fin d → DyadicRat)) ⊆ C_Q ∧
      realConvHull C_Q = convexHull ℝ (dyadicToRealVec d '' (X_Q : Set (Fin d → DyadicRat))) := by
    obtain ⟨XC, hXC_sub, hXC_rc⟩ := hC.2.2
    have hXC_pre : ∀ x : XC, ∃ u : Fin d → DyadicRat, f u = x.1 := fun x ↦ hC_sub (hXC_sub x.2)
    let XQ : Finset (Fin d → DyadicRat) := XC.attach.image fun x ↦ (hXC_pre x).choose
    have hXQ_sub : (XQ : Set (Fin d → DyadicRat)) ⊆ C_Q := by
      intro u hu; rw [Finset.mem_coe, Finset.mem_image] at hu; obtain ⟨x, _, rfl⟩ := hu
      change f (hXC_pre x).choose ∈ C; rw [(hXC_pre x).choose_spec]; exact hXC_sub x.2
    have hfXQ : f '' (XQ : Set (Fin d → DyadicRat)) = (XC : Set (Fin p → DyadicRat)) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; rw [Finset.mem_coe, Finset.mem_image] at hu
        obtain ⟨x, _, rfl⟩ := hu; rw [(hXC_pre x).choose_spec]; exact x.2
      · intro hy; refine ⟨(hXC_pre ⟨y, hy⟩).choose, ?_, (hXC_pre ⟨y, hy⟩).choose_spec⟩
        rw [Finset.mem_coe, Finset.mem_image]; exact ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
    refine ⟨XQ, hXQ_sub, (dyadicAffineMapToReal_injective hf_inj).image_injective ?_⟩
    rw [hrc_CQ, hXC_rc, AffineMap.image_convexHull, ← Set.image_comp,
      show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
        (dyadicToRealVec p) ∘ f from funext (fun u ↦ dyadicAffineMapToReal_comp_vec f u),
      Set.image_comp, hfXQ]
  have hCQ_dp : IsDyadicPolytope C_Q := ⟨hCQ_ne, hCQ_geom, hCQ_verts⟩
  have hQ_aff : dyadicAffineHull Q = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hfw : f w ∈ (A : Set (Fin p → DyadicRat)) := hf_range ▸ ⟨w, rfl⟩
    change f w ∈ (affineSpan DyadicRat D : Set (Fin p → DyadicRat)) at hfw
    rw [← hfQ, ← AffineSubspace.map_span, AffineSubspace.coe_map] at hfw
    obtain ⟨w', hw', hww'⟩ := hfw; rwa [← hf_inj hww']
  have hCQ_aff : dyadicAffineHull C_Q = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hwQ : w ∈ dyadicAffineHull Q := by rw [hQ_aff]; exact AffineSubspace.mem_top _ _ _
    exact affineSpan_mono DyadicRat (Set.preimage_mono hDC) hwQ
  have hQ_verts : (realConvHull C_Q).extremePoints ℝ ⊆ dyadicToRealVec d '' Q := by
    intro y hy
    rw [mem_extremePoints] at hy
    have hfy_ext : dyadicAffineMapToReal f y ∈ (realConvHull C).extremePoints ℝ := by
      rw [mem_extremePoints]
      refine ⟨hrc_CQ ▸ ⟨y, hy.1, rfl⟩, fun a ha b hb hab ↦ ?_⟩
      obtain ⟨a₁, ha₁, rfl⟩ := hrc_CQ ▸ ha; obtain ⟨b₁, hb₁, rfl⟩ := hrc_CQ ▸ hb
      obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ := hab
      have hline : c₁ • dyadicAffineMapToReal f a₁ + c₂ • dyadicAffineMapToReal f b₁ =
          dyadicAffineMapToReal f (AffineMap.lineMap a₁ b₁ c₂) := by
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, show 1 - c₂ = c₁ by linarith]
      have hy_eq : AffineMap.lineMap a₁ b₁ c₂ = y :=
        (dyadicAffineMapToReal_injective hf_inj) (hline.symm.trans hcomb)
      have h12 := hy.2 a₁ ha₁ b₁ hb₁ ⟨c₁, c₂, hc₁, hc₂, hc12, by
        rw [← hy_eq, AffineMap.lineMap_apply_module, show 1 - c₂ = c₁ by linarith]⟩
      exact ⟨congrArg (dyadicAffineMapToReal f) h12.1, congrArg (dyadicAffineMapToReal f) h12.2⟩
    obtain ⟨z, hzD, hzy⟩ := hVerts hfy_ext; obtain ⟨u, rfl⟩ := hD_sub hzD
    exact ⟨u, hzD, dyadicAffineMapToReal_injective hf_inj
      (by rw [dyadicAffineMapToReal_comp_vec, hzy])⟩
  have hrc_eq : realConvHull C_Q = realConvHull Q :=
    IsDyadicSemipolytope.realConvHull_eq_of_witness hCQ_dp (Set.preimage_mono hDC) hQ_verts
  have hCQ_eq_conv : C_Q = dyadicConvHull Q :=
    IsDyadicSemipolytope.witness_eq_dyadicConvHull hCQ_dp (Set.preimage_mono hDC) hQ_verts
  have hC_eq_sub : C = subspaceConvHull A D := by
    have hC_poly : Convex.IsPolytope (realConvHull C) := by
      obtain ⟨XC, _, hXC_rc⟩ := hC.2.2
      exact ⟨XC.image (dyadicToRealVec p), by simpa [Finset.coe_image] using hXC_rc.symm⟩
    have hrc_CD : realConvHull C = realConvHull D := Set.Subset.antisymm
      (by conv_lhs => rw [hC_poly.convexHull_extremePoints]
          exact convexHull_min (hVerts.trans fun _ ⟨x, hx, h⟩ ↦
            subset_convexHull ℝ _ ⟨x, hx, h⟩) (convex_convexHull ℝ _))
      (convexHull_mono (Set.image_mono hDC))
    ext x; rw [show C = subspaceConvHull A C from hC.2.1]
    simp only [mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, hrc_CD]
  have hQ_semi : IsDyadicSemipolytope Q :=
    ⟨fun a b ha hb ↦ by
        change f (dyadicMid a b) ∈ D; rw [affineMap_dyadicMid f]; exact hmidD _ _ ha hb,
      C_Q, hCQ_dp, Set.preimage_mono hDC, hQ_verts,
      by ext u; simp only [mem_dyadicInterior_iff, hQ_aff, hCQ_aff, hrc_eq]⟩
  have hQ_dim : dyadicDim Q = d := dyadicDim_eq_of_dyadicAffineHull_top Q hQ_aff
  have hdim_eq : d = dyadicDim D := by
    rw [← hQ_dim, dyadicDim_def, dyadicDim_def]
    have himg : dyadicToRealVec p '' D = (dyadicAffineMapToReal f) '' (dyadicToRealVec d '' Q) := by
      rw [← Set.image_comp, show ((dyadicAffineMapToReal f) ∘ (dyadicToRealVec d)) =
        (dyadicToRealVec p) ∘ f from funext (dyadicAffineMapToReal_comp_vec f),
        Set.image_comp, hfQ]
    rw [himg, ← AffineMap.map_vectorSpan]
    have hlin_inj := dyadicLinearMapToReal_injective hf_inj
    have hcomp : (dyadicAffineMapToReal f).linear =
        (dyadicAffineMapToReal f).linear.range.subtype.comp
          (LinearEquiv.ofInjective (dyadicAffineMapToReal f).linear hlin_inj).toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    rw [hcomp, Submodule.map_comp, Submodule.finrank_map_subtype_eq,
      (LinearEquiv.ofInjective (dyadicAffineMapToReal f).linear hlin_inj).finrank_map_eq]
  exact ⟨d, f, Q, hdim_eq, hf_inj, hf_range, hfQ, hQ_semi, hQ_dim,
    by rw [← hCQ_eq_conv, hfCQ, hC_eq_sub]⟩

private lemma realConvHull_subspaceConvHull_eq {p : ℕ} (C : Set (Fin p → DyadicRat)) :
    realConvHull (subspaceConvHull (dyadicAffineHull C) C) = realConvHull C := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨x, hx, rfl⟩; exact (mem_subspaceConvHull_iff.mp hx).1
  · exact convexHull_mono (Set.image_mono fun x hx ↦ mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩)

/-- For any nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ with affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(C)$, $\mathrm{conv}_A(C)$ is an $A$-polytope
(`L:fingenalg` (e)). -/
theorem isDyadicPolytopeIn_subspaceConvHull_of_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) (hX : X.Nonempty) :
    let C : Set (Fin p → DyadicRat) := (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set _)
    IsDyadicPolytopeIn (dyadicAffineHull C) (subspaceConvHull (dyadicAffineHull C) C) := by
  classical
  intro C
  let A : AffineSubspace DyadicRat (Fin p → DyadicRat) := dyadicAffineHull C
  have hCne : C.Nonempty := ⟨hX.choose, subset_dyadicClosure _ hX.choose_spec⟩
  let K : Set (Fin p → DyadicRat) := subspaceConvHull A C
  have hCK : C ⊆ K := fun x hx ↦ mem_subspaceConvHull_iff.mpr
    ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  have hrcK : realConvHull K = realConvHull C := realConvHull_subspaceConvHull_eq C
  refine ⟨hCne.mono hCK, ?_, X,
    (subset_dyadicClosure (X : Set (Fin p → DyadicRat))).trans hCK, ?_⟩
  · ext x; change x ∈ K ↔ dyadicToRealVec p x ∈ realConvHull K ∧ x ∈ A
    rw [mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, hrcK]
  · rw [hrcK]; exact realConvHull_dyadicClosure (X : Set (Fin p → DyadicRat))

/-- For any nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ with affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(C)$, $\mathrm{int}(C) =
\mathrm{int}(\mathrm{conv}_A(C))$ (`L:fingenalg` (c)). -/
theorem dyadicInterior_eq_subspaceConvHull_of_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) :
    let C : Set (Fin p → DyadicRat) := (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set _)
    dyadicInterior C = dyadicInterior (subspaceConvHull (dyadicAffineHull C) C) := by
  intro C
  let A : AffineSubspace DyadicRat (Fin p → DyadicRat) := dyadicAffineHull C
  let K : Set (Fin p → DyadicRat) := subspaceConvHull A C
  have hCK : C ⊆ K := fun x hx ↦ mem_subspaceConvHull_iff.mpr
    ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  have haffK : dyadicAffineHull K = A := le_antisymm
    (by change affineSpan DyadicRat K ≤ A; rw [affineSpan_le]
        exact fun x hx ↦ (mem_subspaceConvHull_iff.mp hx).2)
    (affineSpan_mono DyadicRat hCK)
  change dyadicInterior C = dyadicInterior K
  ext x
  rw [mem_dyadicInterior_iff, mem_dyadicInterior_iff, haffK, realConvHull_subspaceConvHull_eq]

/-- For any finitely generated subgroupoid $C \le \mathbb{D}^p$ with affine $\mathbb{D}$-hull $A$,
$C$, $\mathrm{conv}_A(C)$, $\mathrm{conv}_{\mathbb{D}}(C)$, and $\mathrm{conv}_{\mathbb{R}}(C)$
share the same extreme points (`L:fingenalg` (d)). -/
theorem extremePoints_eq_of_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) :
    let C : Set (Fin p → DyadicRat) := (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set _)
    let A : AffineSubspace DyadicRat (Fin p → DyadicRat) := dyadicAffineHull C
    (realConvHull C).extremePoints ℝ =
        (realConvHull (subspaceConvHull A C)).extremePoints ℝ ∧
      (realConvHull C).extremePoints ℝ =
        (realConvHull (dyadicConvHull C)).extremePoints ℝ ∧
      (realConvHull C).extremePoints ℝ ⊆ dyadicToRealVec p '' C := by
  intro C A
  refine ⟨by rw [realConvHull_subspaceConvHull_eq], by rw [realConvHull_dyadicConvHull], ?_⟩
  rw [realConvHull_dyadicClosure, realConvHull_def]
  intro y hy; obtain ⟨x, hx, rfl⟩ := extremePoints_convexHull_subset hy
  exact ⟨x, subset_dyadicClosure _ hx, rfl⟩

/-- Every nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ is an $A$-semipolytope
in $A = \mathrm{aff}_{\mathbb{D}}(C)$ (`L:fingenalg` (f)). -/
theorem isDyadicSemipolytopeIn_of_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) (hX : X.Nonempty) :
    let C : Set (Fin p → DyadicRat) := (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set _)
    IsDyadicSemipolytopeIn (dyadicAffineHull C) C := by
  intro C
  refine ⟨fun a b ha hb ↦ (dyadicClosure _).mid_mem ha hb,
    subspaceConvHull (dyadicAffineHull C) C,
    isDyadicPolytopeIn_subspaceConvHull_of_finset_dyadicClosure X hX,
    fun x hx ↦ mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩,
    ?_, dyadicInterior_eq_subspaceConvHull_of_finset_dyadicClosure X⟩
  have ⟨h1, _, h3⟩ := extremePoints_eq_of_finset_dyadicClosure X; rw [← h1]; exact h3

/-- Every nonempty finitely generated subgroupoid of $\mathbb{D}^p$ is isomorphic as a
`DyadicGroupoid` to a semipolytope in $\mathbb{D}^n$, where $n = \mathrm{dyadicDim}(C)$
(`P:fingencon`). -/
theorem exists_semipolytope_equiv_of_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) (hX : X.Nonempty) :
    ∃ (n : ℕ) (S : Set (Fin n → DyadicRat)) (hS : IsDyadicSemipolytope S),
      n = dyadicDim (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) ∧
      Nonempty (DyadicGroupoidEquiv (dyadicClosure (X : Set (Fin p → DyadicRat)))
        hS.toDyadicGroupoid) := by
  let C_grp := dyadicClosure (X : Set (Fin p → DyadicRat))
  have hCne : (C_grp : Set _).Nonempty := ⟨hX.choose, subset_dyadicClosure _ hX.choose_spec⟩
  obtain ⟨d, f, S_pre, hdim_eq, hf_inj, _, hfS, hS_semi, _, _⟩ :=
    isDyadicSemipolytope_pullback_of_isDyadicSemipolytopeIn
      (isDyadicSemipolytopeIn_of_finset_dyadicClosure X hX) hCne
  exact ⟨d, S_pre, hS_semi, hdim_eq,
    ⟨(DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj hfS).symm⟩⟩

/-- For a nonempty finitely generated subgroupoid $C \le \mathbb{D}^p$ with affine
$\mathbb{D}$-hull $A$, the walls of $C$ are precisely the intersections with $C$ of the walls
of $\mathrm{conv}_A(C)$ (`L:fingenalg` (a)). -/
theorem isDyadicWall_finset_dyadicClosure_iff {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) (hX : X.Nonempty) (W : Set (Fin p → DyadicRat)) :
    let C_grp := dyadicClosure (X : Set (Fin p → DyadicRat))
    let K_grp := subspaceConvHullGroupoid
      (dyadicAffineHull (C_grp : Set (Fin p → DyadicRat))) (C_grp : Set (Fin p → DyadicRat))
    IsDyadicWall C_grp W ↔ ∃ W' : Set (Fin p → DyadicRat), IsDyadicWall K_grp W' ∧
      W = (C_grp : Set (Fin p → DyadicRat)) ∩ W' := by
  classical
  intro C_grp K_grp
  let C : Set (Fin p → DyadicRat) := (C_grp : Set _)
  have hCne : C.Nonempty := ⟨hX.choose, subset_dyadicClosure _ hX.choose_spec⟩
  obtain ⟨d, f, S_pre, _, hf_inj, hf_range, hfS, hS_semi, _, hf_conv⟩ :=
    isDyadicSemipolytope_pullback_of_isDyadicSemipolytopeIn
      (isDyadicSemipolytopeIn_of_finset_dyadicClosure X hX) hCne
  have hC_sub : C ⊆ Set.range f := fun y hy ↦ hf_range ▸ subset_affineSpan DyadicRat _ hy
  let e_C : DyadicGroupoidEquiv hS_semi.toDyadicGroupoid C_grp :=
    DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj hfS
  let e_K : DyadicGroupoidEquiv hS_semi.isDyadicPolytope_convHull.toDyadicGroupoid K_grp :=
    DyadicGroupoidEquiv.ofInjectiveAffineMap f hf_inj hf_conv
  constructor
  · intro hW
    have hW_sub_range : W ⊆ Set.range f := hW.subset.trans hC_sub
    let W_pre : Set (Fin d → DyadicRat) := f ⁻¹' W
    have hfW : f '' W_pre = W := Set.image_preimage_eq_iff.mpr hW_sub_range
    have hW_pre_wall : IsDyadicWall hS_semi.toDyadicGroupoid W_pre := by
      let W_sub : Set hS_semi.toDyadicGroupoid := {x | x.1 ∈ W_pre}
      have hval : Subtype.val '' W_sub = W_pre := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hu
          have hmem : f u ∈ f '' S_pre := hfS.symm ▸ hW.subset (hfW ▸ ⟨u, hu, rfl⟩)
          obtain ⟨u', hu', heq⟩ := hmem
          exact ⟨⟨u, hf_inj heq ▸ hu'⟩, hu, rfl⟩
      have himg : (fun x : hS_semi.toDyadicGroupoid ↦ (e_C x).1) '' W_sub = W := by
        have heC : ∀ x : hS_semi.toDyadicGroupoid, (e_C x).1 = f x.1 := fun _ ↦ rfl
        ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, W_sub, heC]
        constructor
        · rintro ⟨u, _, huW, rfl⟩; exact huW
        · intro hy; obtain ⟨u, rfl⟩ := hW_sub_range hy
          have hmem : f u ∈ f '' S_pre := hfS.symm ▸ hW.subset hy
          obtain ⟨u', hu', heq⟩ := hmem
          exact ⟨u, hf_inj heq ▸ hu', hy, rfl⟩
      rw [← hval]; exact (e_C.isDyadicWall_image_iff (W := W_sub)).mp (himg.symm ▸ hW)
    obtain ⟨W'_pre, hW'_pre_wall, hW_inter⟩ :=
      (isDyadicWall_semipolytope_iff hS_semi W_pre).mp hW_pre_wall
    refine ⟨f '' W'_pre, ?_, ?_⟩
    · let W'_sub : Set hS_semi.isDyadicPolytope_convHull.toDyadicGroupoid := {x | x.1 ∈ W'_pre}
      have hval : Subtype.val '' W'_sub = W'_pre := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hu; exact ⟨⟨u, hW'_pre_wall.subset hu⟩, hu, rfl⟩
      have himg : (fun x : hS_semi.isDyadicPolytope_convHull.toDyadicGroupoid ↦ (e_K x).1) ''
          W'_sub = f '' W'_pre := by
        have heK : ∀ x : hS_semi.isDyadicPolytope_convHull.toDyadicGroupoid,
            (e_K x).1 = f x.1 := fun _ ↦ rfl
        ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, W'_sub, heK]
        constructor
        · rintro ⟨u, _, hu, rfl⟩; exact ⟨u, hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u, hW'_pre_wall.subset hu, hu, rfl⟩
      rw [← himg]; exact (e_K.isDyadicWall_image_iff (W := W'_sub)).mpr (hval.symm ▸ hW'_pre_wall)
    · rw [← hfW, hW_inter, Set.image_inter hf_inj, hfS]
  · rintro ⟨W', hW', rfl⟩
    refine ⟨Set.inter_subset_left, fun a haC b hbC ↦ ?_⟩
    have haK : a ∈ K_grp := mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨a, haC, rfl⟩, subset_affineSpan DyadicRat _ haC⟩
    have hbK : b ∈ K_grp := mem_subspaceConvHull_iff.mpr
      ⟨subset_convexHull ℝ _ ⟨b, hbC, rfl⟩, subset_affineSpan DyadicRat _ hbC⟩
    exact ⟨fun ⟨_, hmid⟩ ↦ ⟨⟨haC, ((hW'.mid_mem_iff haK hbK).mp hmid).1⟩,
        ⟨hbC, ((hW'.mid_mem_iff haK hbK).mp hmid).2⟩⟩,
      fun ⟨⟨_, haW'⟩, ⟨_, hbW'⟩⟩ ↦ ⟨C_grp.mid_mem haC hbC,
        (hW'.mid_mem_iff haK hbK).mpr ⟨haW', hbW'⟩⟩⟩

/-- The union of all proper walls of a finitely generated subgroupoid $C \le \mathbb{D}^p$
generates a subgroupoid of $C$ (`L:fingenalg` (b)). -/
theorem maximalWalls_subset_finset_dyadicClosure {p : ℕ}
    (X : Finset (Fin p → DyadicRat)) :
    let C_grp := dyadicClosure (X : Set (Fin p → DyadicRat))
    let M : Set (Fin p → DyadicRat) :=
      ⋃ (W : Set (Fin p → DyadicRat))
        (_ : IsDyadicWall C_grp W ∧ W ≠ (C_grp : Set _)), W
    dyadicClosure M ≤ C_grp := by
  intro C_grp M
  rw [dyadicClosure_le]
  intro x hx
  simp only [M, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨W, ⟨hW, _⟩, hxW⟩ := hx
  exact hW.subset hxW

/-! ### Line intersection and finite generation of semipolytopes: `L:Slines` and `P:spolfing` -/

/-- Helper: in a convex polytope, any face `G` containing a facet `F` equals `F` or the polytope. -/
private theorem isFace_eq_or_eq_of_isFacet_subset {n : ℕ} {Q F G : Set (Fin n → ℝ)}
    (_hQ : Convex.IsPolytope Q) (hF : Convex.IsFacet Q F) (hG : Convex.IsFace Q G)
    (hFG : F ⊆ G) : G = F ∨ G = Q := by
  by_cases hGF : G = F; · exact Or.inl hGF
  right; by_contra hGQ
  have hdim_strict : ∀ {P₁ P₂ : Set (Fin n → ℝ)},
      Convex.IsFace P₁ P₂ → P₂.Nonempty → P₂ ≠ P₁ →
      Convex.affineDim P₂ < Convex.affineDim P₁ := by
    intro P₁ P₂ hP₁₂ ⟨y₀, hy₀⟩ hne
    obtain ⟨l, hl⟩ := hP₁₂ ⟨y₀, hy₀⟩
    have hy₀' : y₀ ∈ P₁ ∧ ∀ y ∈ P₁, l y ≤ l y₀ := by rw [hl] at hy₀; exact hy₀
    have hhex : ∃ z ∈ P₁, z ∉ P₂ := by
      by_contra hall; push Not at hall; exact hne (Set.Subset.antisymm hP₁₂.subset hall)
    obtain ⟨z, hzP₁, hznot⟩ := hhex
    have hz_lt : l z < l y₀ := lt_of_le_of_ne (hy₀'.2 z hzP₁) fun heq ↦
      hznot (hl.symm ▸ ⟨hzP₁, fun y hy ↦ by rw [heq]; exact hy₀'.2 y hy⟩)
    have hl_ker : vectorSpan ℝ P₂ ≤ LinearMap.ker l.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' := hl ▸ ha; have hb' := hl ▸ hb
      change l (a -ᵥ b) = 0
      rw [vsub_eq_sub, map_sub, le_antisymm (hb'.2 a ha'.1) (ha'.2 b hb'.1), sub_self]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ hP₁₂.subset)
      fun heq ↦ ?_)
    have h0 := LinearMap.mem_ker.mp (hl_ker (heq ▸ vsub_mem_vectorSpan ℝ hzP₁ hy₀'.1))
    rw [vsub_eq_sub, map_sub] at h0; change l z - l y₀ = 0 at h0; linarith
  have h1 := hdim_strict (hF.1.mono hG.subset hFG) hF.2.1 (fun h ↦ hGF h.symm)
  have h2 := hdim_strict hG (hF.2.1.mono hFG) hGQ
  have h3 := hF.2.2.2; omega

/-- For a full-dimensional semipolytope $S \subseteq \mathbb{D}^n$ and any facet $F$ of
$\mathrm{conv}_{\mathbb{R}}(S)$, $W = S \cap (\text{dyadicToRealVec } n)^{-1}(F)$ is a maximal
proper wall of $S$. -/
theorem isMaximalProperWall_inter_facet {n : ℕ} (_hn : 0 < n)
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S)
    {F : Set (Fin n → ℝ)} (hF : Convex.IsFacet (realConvHull S) F) :
    IsDyadicWall hS.toDyadicGroupoid (S ∩ (dyadicToRealVec n) ⁻¹' F) ∧
      S ∩ (dyadicToRealVec n) ⁻¹' F ≠ S ∧
      ∀ W' : Set (Fin n → DyadicRat), IsDyadicWall hS.toDyadicGroupoid W' →
        S ∩ (dyadicToRealVec n) ⁻¹' F ⊆ W' →
        W' = S ∩ (dyadicToRealVec n) ⁻¹' F ∨ W' = S := by
  let P := dyadicConvHull S; have hP := hS.isDyadicPolytope_convHull
  have hrcS : realConvHull P = realConvHull S := realConvHull_dyadicConvHull S
  let W := S ∩ (dyadicToRealVec n) ⁻¹' F
  have hW : IsDyadicWall hS.toDyadicGroupoid W := (isDyadicWall_semipolytope_iff hS W).mpr
    ⟨_, isDyadicWall_inter_face hP (hrcS.symm ▸ hF.1), rfl⟩
  have hF_poly := (hrcS ▸ hP.isPolytope_realConvHull).of_isFace hF.1
  have hW_ne_S : W ≠ S := fun hWS ↦ hF.2.2.1 (Set.Subset.antisymm hF.1.subset
    (convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact (hWS ▸ hx).2) hF_poly.convex))
  refine ⟨hW, hW_ne_S, fun W' hW' hWW' ↦ ?_⟩
  obtain ⟨W'_P, hW'_P, rfl⟩ := (isDyadicWall_semipolytope_iff hS W').mp hW'
  obtain ⟨hG_face, hW'_eq⟩ := isDyadicWall_realConvHull_isFace hP hW'_P
  have hFG : F ⊆ realConvHull W'_P := by
    conv_lhs => rw [hF_poly.convexHull_extremePoints]
    refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
    rw [hF.1.extremePoints_eq] at hy
    obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset hy.1
    exact subset_convexHull ℝ _ ⟨z, (hWW' ⟨hzS, hy.2⟩).2, rfl⟩
  rcases isFace_eq_or_eq_of_isFacet_subset (hrcS ▸ hP.isPolytope_realConvHull) hF
      (hrcS ▸ hG_face) hFG with hGF | hGQ
  · left; ext x; refine ⟨fun ⟨hxS, hxW'⟩ ↦ ⟨hxS, ?_⟩, fun hx ↦ hWW' hx⟩
    change dyadicToRealVec n x ∈ F
    have hx' : dyadicToRealVec n x ∈ realConvHull W'_P := by rw [hW'_eq] at hxW'; exact hxW'
    rw [← hGF]; exact hx'
  · right; ext x; exact ⟨fun hx ↦ hx.1, fun hxS ↦ ⟨hxS,
      by rw [hW'_eq, hGQ]; exact subset_convexHull ℝ _ ⟨x, hxS, rfl⟩⟩⟩

/-- **Line intersection into maximal walls (`L:Slines`)**: for an $n$-dimensional semipolytope
$S \subseteq \mathbb{D}^n$ ($0 < n$), an $n$-dimensional subpolytope $K \subseteq S$, and an
interior point $A \in \mathrm{int}(S)$, there exist a facet $F$ of $\mathrm{conv}_{\mathbb{R}}(S)$
(inducing a maximal proper wall $S \cap (\text{dyadicToRealVec } n)^{-1}(F)$), a point $B$ in that
wall, and $C \in \mathrm{int}(K)$ with $A$ strictly between $B$ and $C$. -/
theorem exists_mem_wall_and_interior_between {n : ℕ} (hn : 0 < n)
    {S K : Set (Fin n → DyadicRat)}
    (hS : IsDyadicSemipolytope S) (hSdim : dyadicDim S = n)
    (hK : IsDyadicPolytope K) (hKdim : dyadicDim K = n) (hKS : K ⊆ S)
    {A : Fin n → DyadicRat} (hA : A ∈ dyadicInterior S) :
    ∃ (F : Set (Fin n → ℝ)), Convex.IsFacet (realConvHull S) F ∧
      ∃ B ∈ S ∩ (dyadicToRealVec n) ⁻¹' F, ∃ C ∈ dyadicInterior K,
        dyadicToRealVec n A ∈ openSegment ℝ (dyadicToRealVec n B) (dyadicToRealVec n C) := by
  classical
  let P := dyadicConvHull S; have hP := hS.isDyadicPolytope_convHull
  obtain ⟨F, hFP, B₀, hB₀F, C₁, hC₁int, a₀, b₀, ha₀, hb₀, hab₀, hcomb₀⟩ :=
    exists_mem_facet_and_interior_between hn hP (hS.dyadicDim_eq.symm.trans hSdim) hK hKdim
      (hKS.trans hS.subset_convHull) (hS.dyadicInterior_eq ▸ hA)
  have hrcS : realConvHull P = realConvHull S := realConvHull_dyadicConvHull S
  have hFS : Convex.IsFacet (realConvHull S) F := hrcS ▸ hFP
  let lam : ℝ := a₀; have hlam_pos : 0 < lam := ha₀; have hlam_lt1 : lam < 1 := by linarith
  have hF_poly := (hrcS ▸ hP.isPolytope_realConvHull).of_isFace hFS.1
  let W_grp : DyadicGroupoid (Fin n → DyadicRat) :=
    { carrier := S ∩ (dyadicToRealVec n) ⁻¹' F
      mid_mem' := fun {x y} hx hy ↦ ⟨hS.1 _ _ hx.1 hy.1, by
        change dyadicToRealVec n (dyadicMid x y) ∈ F
        let _ : Invertible (2 : ℝ) := ⟨2⁻¹, by norm_num, by norm_num⟩
        rw [dyadicToRealVec_map_dyadicMid, midpoint_eq_smul_add (R := ℝ), invOf_eq_inv]
        have hsm : (2⁻¹ : ℝ) • (dyadicToRealVec n x + dyadicToRealVec n y) =
            (1 / 2 : ℝ) • dyadicToRealVec n x + (1 / 2 : ℝ) • dyadicToRealVec n y := by
          ext i; simp; ring
        exact hsm ▸ hF_poly.convex hx.2 hy.2 (by norm_num) (by norm_num) (by norm_num)⟩ }
  have hrcW : realConvHull (W_grp : Set (Fin n → DyadicRat)) = F := by
    have hsub : dyadicToRealVec n '' (W_grp : Set (Fin n → DyadicRat)) ⊆ F := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    refine Set.Subset.antisymm (convexHull_min hsub hF_poly.convex) ?_
    conv_lhs => rw [hF_poly.convexHull_extremePoints]
    refine convexHull_mono fun y hy ↦ ?_
    rw [hFS.1.extremePoints_eq] at hy
    obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset hy.1; exact ⟨z, ⟨hzS, hy.2⟩, rfl⟩
  let R₁ := dyadicToRealVec n B₀
  obtain ⟨k₀, hk₀⟩ := hK.1
  have hrcK_ne : (realConvHull K).Nonempty := ⟨_, subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩⟩
  have hKspan : affineSpan ℝ (realConvHull K) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) hrcK_ne, ← direction_affineSpan, realConvHull_def, affineSpan_convexHull,
      direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hKdim, Module.finrank_fin_fun])
  obtain ⟨δC₁, hδC₁pos, hδC₁ball⟩ := Metric.isOpen_iff.mp isOpen_interior (dyadicToRealVec n C₁)
    ((mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hKspan).mp
      (mem_dyadicInterior_iff.mp hC₁int).2)
  let k_fac := lam / (1 - lam)
  have hk_fac_pos : 0 < k_fac := div_pos hlam_pos (sub_pos.mpr hlam_lt1)
  let η_B := δC₁ / (4 * (k_fac + 1))
  obtain ⟨B, hBW, hB_dist⟩ := exists_mem_dyadicGroupoid_near_convexHull
    (W := W_grp) (hrcW ▸ hB₀F) (by positivity : 0 < η_B)
  let C' := dyadicToRealVec n C₁ + k_fac • (R₁ - dyadicToRealVec n B)
  have hC'_dist : dist C' (dyadicToRealVec n C₁) < δC₁ / 2 := by
    rw [dist_eq_norm, show C' - dyadicToRealVec n C₁ = k_fac • (R₁ - dyadicToRealVec n B) by
      simp [C'], norm_smul, Real.norm_eq_abs, abs_of_pos hk_fac_pos]
    have hdist' : ‖R₁ - dyadicToRealVec n B‖ < η_B := by rwa [← dist_eq_norm, dist_comm]
    calc k_fac * ‖R₁ - dyadicToRealVec n B‖ ≤ k_fac * η_B := by gcongr
      _ < (k_fac + 1) * η_B := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = δC₁ / 4 := by dsimp [η_B]; field_simp
      _ < δC₁ / 2 := by linarith
  have hA_comb : dyadicToRealVec n A = (1 - lam) • C' + lam • dyadicToRealVec n B := by
    rw [← hcomb₀, show b₀ = 1 - lam by linarith]; ext i
    simp only [C', R₁, lam, k_fac, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1m : 1 - a₀ ≠ 0 := (sub_pos.mpr hlam_lt1).ne'; field_simp; ring
  have hC'_expr : C' = dyadicToRealVec n B +
      (1 / (1 - lam)) • (dyadicToRealVec n A - dyadicToRealVec n B) := by
    rw [hA_comb]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1m : 1 - lam ≠ 0 := (sub_pos.mpr hlam_lt1).ne'; field_simp; ring
  let u₀ := 1 / (1 - lam)
  have hu₀_gt1 : 1 < u₀ := (one_lt_div (sub_pos.mpr hlam_lt1)).mpr (by linarith)
  let N_AB := 1 + ‖dyadicToRealVec n A - dyadicToRealVec n B‖
  have hNAB_pos : 0 < N_AB := by positivity
  let η_u := min ((u₀ - 1) / 2) (δC₁ / (4 * N_AB))
  obtain ⟨u_d, hu1, hu2⟩ := exists_dyadicRat_between (show u₀ - η_u < u₀ + η_u by
    have : 0 < η_u := lt_min (by linarith) (by positivity); linarith)
  have hud_gt1 : 1 < dyadicToReal u_d :=
    lt_of_le_of_lt (by linarith [min_le_left ((u₀ - 1) / 2) (δC₁ / (4 * N_AB))]) hu1
  let C := B + u_d • (A - B)
  have hC_real : dyadicToRealVec n C = dyadicToRealVec n B +
      (dyadicToReal u_d) • (dyadicToRealVec n A - dyadicToRealVec n B) := by
    ext i; simp only [C, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      dyadicToRealVec_apply, map_add, map_mul, map_sub]
  have hC_dist : dist (dyadicToRealVec n C) (dyadicToRealVec n C₁) < δC₁ := by
    have hC_C' : dist (dyadicToRealVec n C) C' < δC₁ / 2 := by
      rw [dist_eq_norm, hC_real, hC'_expr, show (dyadicToRealVec n B +
        dyadicToReal u_d • (dyadicToRealVec n A - dyadicToRealVec n B)) -
        (dyadicToRealVec n B + u₀ • (dyadicToRealVec n A - dyadicToRealVec n B)) =
        (dyadicToReal u_d - u₀) • (dyadicToRealVec n A - dyadicToRealVec n B) by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs]
      have habs : |dyadicToReal u_d - u₀| < η_u := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc |dyadicToReal u_d - u₀| * ‖dyadicToRealVec n A - dyadicToRealVec n B‖
          ≤ |dyadicToReal u_d - u₀| * N_AB := by gcongr; simp [N_AB]
        _ < η_u * N_AB := mul_lt_mul_of_pos_right habs hNAB_pos
        _ ≤ (δC₁ / (4 * N_AB)) * N_AB := by gcongr; exact min_le_right _ _
        _ = δC₁ / 4 := by field_simp
        _ < δC₁ / 2 := by linarith
    exact (dist_triangle _ C' _).trans_lt (by linarith)
  have hC_intK : C ∈ dyadicInterior K := by
    rw [mem_dyadicInterior_iff, mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hKspan]
    exact ⟨subset_affineSpan DyadicRat K (by
      rw [hK.2.1, mem_dyadicConvHull_iff]; exact interior_subset (hδC₁ball hC_dist)),
      hδC₁ball hC_dist⟩
  refine ⟨F, hFS, B, hBW, C, hC_intK, ⟨1 - 1 / dyadicToReal u_d, 1 / dyadicToReal u_d,
    sub_pos.mpr ((div_lt_one (by linarith)).mpr hud_gt1), by positivity, by ring, ?_⟩⟩
  rw [hC_real]; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hud0 : dyadicToReal u_d ≠ 0 := by linarith
  field_simp; ring

/-- Full-dimensional strong induction helper for `IsDyadicSemipolytope.finite_generating`. -/
private theorem isDyadicSemipolytope_finite_generating_fullDim :
    ∀ n : ℕ, ∀ (S : Set (Fin n → DyadicRat)),
      IsDyadicSemipolytope S → dyadicDim S = n →
      ∃ X : Finset (Fin n → DyadicRat),
        (dyadicClosure (X : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) = S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hSdim
    by_cases hn0 : n = 0
    · have hsub : Subsingleton (Fin n → DyadicRat) :=
        ⟨fun u v ↦ funext fun i ↦ absurd i.isLt (by omega)⟩
      refine ⟨{0}, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        refine dyadicClosure_induction
          (S := (({0} : Finset (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)))
          (p := fun w ↦ w ∈ S) ?_ (fun a b ha hb ↦ hS.1 _ _ ha hb) hz
        intro w _
        obtain ⟨s₀, hs₀⟩ := hS.nonempty
        rwa [Subsingleton.elim w s₀]
      · intro z _
        rw [Subsingleton.elim z 0]
        exact subset_dyadicClosure _ (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))
    · by_cases hn1 : n = 1
      · let P : Set (Fin n → DyadicRat) := dyadicConvHull S
        have hP : IsDyadicPolytope P := hS.isDyadicPolytope_convHull
        have hPdim : dyadicDim P = n := hS.dyadicDim_eq.symm.trans hSdim
        have hSP : S = P := by
          apply Set.Subset.antisymm hS.subset_convHull
          let j₀ : Fin n := ⟨0, by omega⟩
          have hj₀ : ∀ i : Fin n, i = j₀ := fun i ↦ Fin.ext (by omega)
          obtain ⟨S_v, hSv_sub, hSv_rc⟩ := hP.2.2
          have hSv_ne : S_v.Nonempty := by
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            rw [hem, Finset.coe_empty, Set.image_empty, convexHull_empty] at hSv_rc
            obtain ⟨p₀, hp₀⟩ := hP.1
            have : dyadicToRealVec n p₀ ∈ (∅ : Set (Fin n → ℝ)) :=
              hSv_rc ▸ subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩
            exact this
          let T : Finset DyadicRat := S_v.image (fun x ↦ x j₀)
          have hT_ne : T.Nonempty := hSv_ne.image _
          let a : DyadicRat := T.min' hT_ne
          let b : DyadicRat := T.max' hT_ne
          have hab_lt : a < b := by
            refine lt_of_le_of_ne (Finset.min'_le T b (Finset.max'_mem T hT_ne)) fun heq ↦ ?_
            have hSv_sub1 : S_v.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ funext fun i ↦ by
              have := Finset.min'_le T _ (Finset.mem_image_of_mem _ hx)
              have := Finset.le_max' T _ (Finset.mem_image_of_mem _ hx)
              have := Finset.min'_le T _ (Finset.mem_image_of_mem _ hy)
              have := Finset.le_max' T _ (Finset.mem_image_of_mem _ hy)
              rw [hj₀ i]; exact le_antisymm (by linarith) (by linarith)
            obtain ⟨x₀, hx₀⟩ := hSv_ne
            have hS_eq : (S_v : Set (Fin n → DyadicRat)) = {x₀} := by
              ext y; simp only [Finset.mem_coe, Set.mem_singleton_iff]
              exact ⟨fun hy ↦ Finset.card_le_one.mp hSv_sub1 y hy x₀ hx₀, fun hy ↦ hy ▸ hx₀⟩
            have hdim0 : dyadicDim P = 0 := by
              rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull,
                ← realConvHull_def, hSv_rc, hS_eq, Set.image_singleton, convexHull_singleton,
                direction_affineSpan, vectorSpan_singleton, finrank_bot]
            omega
          let pa : Fin n → DyadicRat := fun _ ↦ a
          let pb : Fin n → DyadicRat := fun _ ↦ b
          have hpt_ext : ∀ c : DyadicRat, c ∈ T →
              ((∀ t ∈ T, c ≤ t) ∨ (∀ t ∈ T, t ≤ c)) → (fun _ : Fin n ↦ c) ∈ S := by
            intro c hcT hord
            let pc : Fin n → DyadicRat := fun _ ↦ c
            have hc_ext : dyadicToRealVec n pc ∈ (realConvHull P).extremePoints ℝ := by
              rw [mem_extremePoints, hSv_rc]; refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
              · obtain ⟨x, hxSv, hxc⟩ := Finset.mem_image.mp hcT
                have hxpc : x = pc := funext fun i ↦ (hj₀ i).symm ▸ hxc
                exact subset_convexHull ℝ _ ⟨pc, hxpc ▸ hxSv, rfl⟩
              · obtain ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ := huv
                have hcb : c₁ * u j₀ + c₂ * v j₀ = dyadicToReal c := by
                  simpa [pc] using congrFun hcomb j₀
                have hcomb_diff : c₁ * (u j₀ - dyadicToReal c) +
                    c₂ * (v j₀ - dyadicToReal c) = 0 := by
                  linear_combination hcb - dyadicToReal c * hc12
                have hfin : u j₀ = dyadicToReal c ∧ v j₀ = dyadicToReal c := by
                  rcases hord with hmin | hmax
                  · have hbd : ∀ w ∈ convexHull ℝ (dyadicToRealVec n '' (S_v : Set _)),
                        dyadicToReal c ≤ w j₀ := by
                      intro w hw
                      refine convexHull_min (fun _ hmem ↦ ?_)
                        ((convex_Ici (dyadicToReal c)).affine_preimage (AffineMap.proj j₀)) hw
                      obtain ⟨s, hs, rfl⟩ := hmem
                      exact dyadicToReal_le_iff.mpr (hmin _ (Finset.mem_image_of_mem _ hs))
                    have h1u : 0 ≤ c₁ * (u j₀ - dyadicToReal c) :=
                      mul_nonneg hc₁.le (sub_nonneg.mpr (hbd u hu))
                    have h1v : 0 ≤ c₂ * (v j₀ - dyadicToReal c) :=
                      mul_nonneg hc₂.le (sub_nonneg.mpr (hbd v hv))
                    have hu0 : c₁ * (u j₀ - dyadicToReal c) = 0 := by linarith
                    have hv0 : c₂ * (v j₀ - dyadicToReal c) = 0 := by linarith
                    exact ⟨eq_of_sub_eq_zero ((mul_eq_zero.mp hu0).resolve_left hc₁.ne'),
                      eq_of_sub_eq_zero ((mul_eq_zero.mp hv0).resolve_left hc₂.ne')⟩
                  · have hbd : ∀ w ∈ convexHull ℝ (dyadicToRealVec n '' (S_v : Set _)),
                        w j₀ ≤ dyadicToReal c := by
                      intro w hw
                      refine convexHull_min (fun _ hmem ↦ ?_)
                        ((convex_Iic (dyadicToReal c)).affine_preimage (AffineMap.proj j₀)) hw
                      obtain ⟨s, hs, rfl⟩ := hmem
                      exact dyadicToReal_le_iff.mpr (hmax _ (Finset.mem_image_of_mem _ hs))
                    have h1u : 0 ≤ c₁ * (dyadicToReal c - u j₀) :=
                      mul_nonneg hc₁.le (sub_nonneg.mpr (hbd u hu))
                    have h1v : 0 ≤ c₂ * (dyadicToReal c - v j₀) :=
                      mul_nonneg hc₂.le (sub_nonneg.mpr (hbd v hv))
                    have hu0 : c₁ * (dyadicToReal c - u j₀) = 0 := by linarith
                    have hv0 : c₂ * (dyadicToReal c - v j₀) = 0 := by linarith
                    exact ⟨(eq_of_sub_eq_zero ((mul_eq_zero.mp hu0).resolve_left hc₁.ne')).symm,
                      (eq_of_sub_eq_zero ((mul_eq_zero.mp hv0).resolve_left hc₂.ne')).symm⟩
                refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
                · rw [hj₀ i, hfin.1]; simp [pc]
                · rw [hj₀ i, hfin.2]; simp [pc]
            obtain ⟨pc', hpc'S, hpc'eq⟩ :=
              hS.extremePoints_subset (realConvHull_dyadicConvHull S ▸ hc_ext)
            have hpc_eq : pc' = pc := dyadicToRealVec_injective n hpc'eq
            change pc ∈ S; rw [← hpc_eq]; exact hpc'S
          have haS : pa ∈ S := hpt_ext a (Finset.min'_mem T hT_ne) (Or.inl (Finset.min'_le T))
          have hbS : pb ∈ S := hpt_ext b (Finset.max'_mem T hT_ne) (Or.inr (Finset.le_max' T))
          intro x hxP
          have hxr : dyadicToReal a ≤ dyadicToReal (x j₀) ∧
              dyadicToReal (x j₀) ≤ dyadicToReal b := by
            have hmem : dyadicToRealVec n x ∈ realConvHull P := subset_convexHull ℝ _ ⟨x, hxP, rfl⟩
            rw [hSv_rc] at hmem
            refine convexHull_min ?_ ((convex_Icc (dyadicToReal a)
              (dyadicToReal b)).affine_preimage (AffineMap.proj j₀)) hmem
            rintro _ ⟨s, hs, rfl⟩
            exact ⟨dyadicToReal_le_iff.mpr (Finset.min'_le T _ (Finset.mem_image_of_mem _ hs)),
              dyadicToReal_le_iff.mpr (Finset.le_max' T _ (Finset.mem_image_of_mem _ hs))⟩
          have hx_le_ab : a ≤ x j₀ ∧ x j₀ ≤ b :=
            ⟨dyadicToReal_le_iff.mp hxr.1, dyadicToReal_le_iff.mp hxr.2⟩
          by_cases hxa : x j₀ = a
          · rwa [show x = pa from funext fun i ↦ by rw [hj₀ i, hxa]]
          · by_cases hxb : x j₀ = b
            · rwa [show x = pb from funext fun i ↦ by rw [hj₀ i, hxb]]
            · obtain ⟨_, _, _, _, hPaff, _, _, _, _⟩ :=
                exists_dyadicInterior_simplex (by omega : 0 < n) hP hPdim
              have hPspan : affineSpan ℝ (realConvHull P) = ⊤ := by
                obtain ⟨p₀, hp₀⟩ := hP.1
                have hrcP_ne : (realConvHull P).Nonempty :=
                  ⟨_, subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩⟩
                rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
                  (Fin n → ℝ) (Fin n → ℝ) hrcP_ne, ← direction_affineSpan, realConvHull_def,
                  affineSpan_convexHull, direction_affineSpan]
                exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hPdim,
                  Module.finrank_fin_fun])
              apply hS.dyadicInterior_subset
              rw [hS.dyadicInterior_eq, mem_dyadicInterior_iff,
                mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hPspan]
              refine ⟨hPaff ▸ AffineSubspace.mem_top _ _ _, ?_⟩
              let U : Set (Fin n → ℝ) := (fun y : Fin n → ℝ ↦ y j₀) ⁻¹'
                Set.Ioo (dyadicToReal a) (dyadicToReal b)
              have hU_open : IsOpen U := isOpen_Ioo.preimage (continuous_apply j₀)
              have hU_sub : U ⊆ realConvHull P := fun y hy ↦ by
                have hy' : dyadicToReal a < y j₀ ∧ y j₀ < dyadicToReal b := hy
                have hdiff : 0 < dyadicToReal b - dyadicToReal a := by
                  rw [sub_pos, dyadicToReal_lt_iff]; exact hab_lt
                let lam : ℝ := (y j₀ - dyadicToReal a) / (dyadicToReal b - dyadicToReal a)
                have hy_seg : y = (1 - lam) • dyadicToRealVec n pa +
                    lam • dyadicToRealVec n pb := by
                  ext i; rw [hj₀ i]
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dyadicToRealVec_apply,
                    pa, pb, lam]
                  have hdn : dyadicToReal b - dyadicToReal a ≠ 0 := hdiff.ne'; field_simp; ring
                have hpa : dyadicToRealVec n pa ∈ realConvHull P :=
                  subset_convexHull ℝ _ ⟨pa, hS.subset_convHull haS, rfl⟩
                have hpb : dyadicToRealVec n pb ∈ realConvHull P :=
                  subset_convexHull ℝ _ ⟨pb, hS.subset_convHull hbS, rfl⟩
                rw [hy_seg]
                exact (convex_convexHull ℝ _) hpa hpb
                  (sub_nonneg.mpr ((div_le_one hdiff).mpr (by linarith [hy'.2])))
                  (div_nonneg (by linarith [hy'.1]) hdiff.le) (by ring)
              have hxU : dyadicToRealVec n x ∈ interior U := by
                rw [hU_open.interior_eq]
                exact ⟨dyadicToReal_lt_iff.mpr (lt_of_le_of_ne hx_le_ab.1 (Ne.symm hxa)),
                  dyadicToReal_lt_iff.mpr (lt_of_le_of_ne hx_le_ab.2 hxb)⟩
              exact interior_mono hU_sub hxU
        obtain ⟨X, hXP⟩ := hP.finite_generating
        exact ⟨X, hXP.trans hSP.symm⟩
      · have hn : 0 < n := by omega
        let P : Set (Fin n → DyadicRat) := dyadicConvHull S
        have hP : IsDyadicPolytope P := hS.isDyadicPolytope_convHull
        have hPdim : dyadicDim P = n := hS.dyadicDim_eq.symm.trans hSdim
        have hrcS : realConvHull P = realConvHull S := realConvHull_dyadicConvHull S
        obtain ⟨verts, _, hKgeom, _, hP_aff, hKdp, hKdim, hK_intP, _⟩ :=
          exists_dyadicInterior_simplex hn hP hPdim
        let K : Set (Fin n → DyadicRat) := (dyadicClosure (Set.range verts) : Set _)
        have hKS : K ⊆ S := fun y hyK ↦
          hS.dyadicInterior_subset (hS.dyadicInterior_eq ▸ hK_intP hyK)
        let Facets : Finset (Set (Fin n → ℝ)) :=
          (hrcS ▸ hP.isPolytope_realConvHull).finite_faces.toFinset.filter
            (fun F ↦ Convex.IsFacet (realConvHull S) F)
        have hfacet_gen : ∀ F ∈ Facets,
            ∃ S_F : Finset (Fin n → DyadicRat),
              (dyadicClosure (S_F : Set (Fin n → DyadicRat)) : Set (Fin n → DyadicRat)) =
                S ∩ (dyadicToRealVec n) ⁻¹' F := by
          intro F hFmem
          have hFS : Convex.IsFacet (realConvHull S) F := (Finset.mem_filter.mp hFmem).2
          obtain ⟨hW, _, _⟩ := isMaximalProperWall_inter_facet hn hS hFS
          let W : Set (Fin n → DyadicRat) := S ∩ (dyadicToRealVec n) ⁻¹' F
          have hW_ne : W.Nonempty := by
            obtain ⟨y₀, hy₀F⟩ := hFS.2.1
            have hF_poly := (hrcS ▸ hP.isPolytope_realConvHull).of_isFace hFS.1
            have hF_ext_ne : (F.extremePoints ℝ).Nonempty := by
              by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
              have hFe : F = ∅ := by
                rw [hF_poly.convexHull_extremePoints, hem, convexHull_empty]
              rw [hFe] at hy₀F; exact hy₀F
            obtain ⟨y₁, hy₁⟩ := hF_ext_ne; rw [hFS.1.extremePoints_eq] at hy₁
            obtain ⟨z, hzS, rfl⟩ := hS.extremePoints_subset hy₁.1; exact ⟨z, ⟨hzS, hy₁.2⟩⟩
          obtain ⟨d, f, Q, hdim_eq, _, _, hfQ, hQsemi, hQdim, _⟩ :=
            isDyadicSemipolytope_pullback_of_isDyadicSemipolytopeIn
              (hW.isDyadicSemipolytopeIn hS hW_ne) hW_ne
          have hWdim_lt : dyadicDim W < n := by
            have hF_poly := (hrcS ▸ hP.isPolytope_realConvHull).of_isFace hFS.1
            have hWF_sub : realConvHull W ⊆ F := by
              refine convexHull_min (fun y hy ↦ ?_) hF_poly.convex
              obtain ⟨x, hx, rfl⟩ := hy; exact hx.2
            have hle : dyadicDim W ≤ Convex.affineDim F := by
              rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull,
                direction_affineSpan, ← realConvHull_def, Convex.affineDim_def]
              exact Submodule.finrank_mono (vectorSpan_mono ℝ hWF_sub)
            have hS_affdim : Convex.affineDim (realConvHull S) = n := by
              rw [Convex.affineDim_def, ← direction_affineSpan, realConvHull_def,
                affineSpan_convexHull, direction_affineSpan, ← dyadicDim_def]; exact hSdim
            have hFdim := hFS.2.2.2; omega
          obtain ⟨SQ, hSQ⟩ := ih d (by rw [hdim_eq]; exact hWdim_lt) Q hQsemi hQdim
          exact ⟨SQ.image f, by rw [Finset.coe_image, image_dyadicClosure_of_affineMap, hSQ, hfQ]⟩
        choose gen hgen using hfacet_gen
        let S_all : Finset (Fin n → DyadicRat) :=
          (Finset.univ.image verts) ∪ (Facets.attach.biUnion fun F ↦ gen F.1 F.2)
        refine ⟨S_all, Set.Subset.antisymm ?_ ?_⟩
        · intro x hx
          refine dyadicClosure_induction (S := (S_all : Set (Fin n → DyadicRat)))
            (p := fun z ↦ z ∈ S) ?_ (fun a b ha hb ↦ hS.1 _ _ ha hb) hx
          intro z hz; rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hz
          rcases hz with ⟨j, _, rfl⟩ | hzF
          · exact hKS (subset_dyadicClosure _ ⟨j, rfl⟩)
          · rw [Finset.mem_coe, Finset.mem_biUnion] at hzF
            obtain ⟨⟨F, hFmem⟩, _, hzgen⟩ := hzF
            exact ((hgen F hFmem).symm ▸ subset_dyadicClosure _ hzgen).1
        · intro x hxS
          by_cases hxint : x ∈ dyadicInterior S
          · obtain ⟨F, hFS, B, hBW, C, hCint, hseg⟩ :=
              exists_mem_wall_and_interior_between hn hS hSdim hKdp hKdim hKS hxint
            have hKspan : affineSpan ℝ (realConvHull K) = ⊤ := by
              obtain ⟨k₀, hk₀⟩ := hKdp.1
              have hrcK_ne : (realConvHull K).Nonempty :=
                ⟨_, subset_convexHull ℝ _ ⟨k₀, hk₀, rfl⟩⟩
              rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
                (Fin n → ℝ) (Fin n → ℝ) hrcK_ne, ← direction_affineSpan, realConvHull_def,
                affineSpan_convexHull, direction_affineSpan]
              exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hKdim,
                Module.finrank_fin_fun])
            obtain ⟨D, hDK, hx_cl⟩ := dyadicClosure_collinear_mem_of_unit_step hKgeom hseg hCint
              hKspan
            have hFmem : F ∈ Facets := Finset.mem_filter.mpr
              ⟨(hrcS ▸ hP.isPolytope_realConvHull).finite_faces.mem_toFinset.mpr hFS.1, hFS⟩
            have hBW_cl : B ∈ (dyadicClosure (gen F hFmem : Set (Fin n → DyadicRat)) :
                Set (Fin n → DyadicRat)) := by rw [hgen F hFmem]; exact hBW
            have hB_cl : B ∈ dyadicClosure (S_all : Set (Fin n → DyadicRat)) :=
              dyadicClosure_mono (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨⟨F, hFmem⟩, Finset.mem_attach _ _, hy⟩))) hBW_cl
            have hK_sub : K ⊆ (dyadicClosure (S_all : Set (Fin n → DyadicRat)) :
                Set (Fin n → DyadicRat)) := dyadicClosure_mono fun y ⟨j, h⟩ ↦
              h ▸ Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            refine (dyadicClosure_le.mpr ?_) hx_cl
            rintro y (rfl | rfl | rfl)
            · exact hB_cl
            · exact hK_sub hDK
            · exact hK_sub (dyadicInterior_subset_of_isGeometric hKgeom hCint)
          · have hx_not_intP : x ∉ dyadicInterior P := hS.dyadicInterior_eq ▸ hxint
            have hxP : x ∈ P := hS.subset_convHull hxS
            have hnot_intR : dyadicToRealVec n x ∉ intrinsicInterior ℝ (realConvHull P) := fun hm ↦
              hx_not_intP ((mem_dyadicInterior_iff).mpr ⟨hP_aff ▸ AffineSubspace.mem_top _ _ _, hm⟩)
            have hrxP : dyadicToRealVec n x ∈ realConvHull P := subset_convexHull ℝ _ ⟨x, hxP, rfl⟩
            have hM_ne : Convex.minimalFace (realConvHull P) (dyadicToRealVec n x) ≠
                realConvHull P := fun heq ↦ hnot_intR (heq ▸
                (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP.isPolytope_realConvHull
                  (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP) hrxP).mp rfl)
            obtain ⟨F, hFP_fac, hMF⟩ := Convex.exists_isFacet_superset hP.isPolytope_realConvHull
              (Convex.isFace_minimalFace hP.isPolytope_realConvHull hrxP)
              (Convex.minimalFace_nonempty (realConvHull P) (dyadicToRealVec n x)) hM_ne
            have hFS : Convex.IsFacet (realConvHull S) F := hrcS ▸ hFP_fac
            have hFmem : F ∈ Facets := Finset.mem_filter.mpr
              ⟨(hrcS ▸ hP.isPolytope_realConvHull).finite_faces.mem_toFinset.mpr hFS.1, hFS⟩
            have hxW_cl : x ∈ (dyadicClosure (gen F hFmem : Set (Fin n → DyadicRat)) :
                Set (Fin n → DyadicRat)) := by
              rw [hgen F hFmem]
              exact ⟨hxS, hMF (Convex.mem_minimalFace (realConvHull P) (dyadicToRealVec n x))⟩
            exact dyadicClosure_mono (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨F, hFmem⟩, Finset.mem_attach _ _, hy⟩))) hxW_cl

/-- Every semipolytope $S \subseteq \mathbb{D}^p$ is an $A$-semipolytope in its affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(S)$. -/
theorem IsDyadicSemipolytope.to_isDyadicSemipolytopeIn {p : ℕ} {S : Set (Fin p → DyadicRat)}
    (hS : IsDyadicSemipolytope S) : IsDyadicSemipolytopeIn (dyadicAffineHull S) S := by
  classical
  let P := dyadicConvHull S; have hP := hS.isDyadicPolytope_convHull
  obtain ⟨d, f, Q, _, hf_inj, hfQ, hQdp, hQdim⟩ := isDyadicPolytope_pullback_affine hP
  have hP_aff_eq : dyadicAffineHull P = dyadicAffineHull S := by
    refine le_antisymm ?_ (affineSpan_mono DyadicRat hS.subset_convHull)
    by_cases hd0 : d = 0
    · have hsubQ : Subsingleton (Fin d → DyadicRat) :=
        ⟨fun u v ↦ funext fun i ↦ absurd i.isLt (by omega)⟩
      obtain ⟨s₀, hs₀⟩ := hS.nonempty
      have hPQ : P = {s₀} := by
        ext y; constructor
        · intro hy
          have hy' : y ∈ f '' Q := hfQ.symm ▸ hy
          have hs₀' : s₀ ∈ f '' Q := hfQ.symm ▸ (hS.subset_convHull hs₀)
          obtain ⟨u, _, rfl⟩ := hy'; obtain ⟨u₁, _, hu₁⟩ := hs₀'
          rw [Subsingleton.elim u u₁, hu₁]; exact Set.mem_singleton s₀
        · rintro rfl; exact hS.subset_convHull hs₀
      rw [hPQ]; exact affineSpan_mono DyadicRat (Set.singleton_subset_iff.mpr hs₀)
    · have hd : 0 < d := by omega
      obtain ⟨verts, _, _, hK_aff, _, _, _, hK_intQ, _⟩ :=
        exists_dyadicInterior_simplex hd hQdp hQdim
      let f_R := dyadicAffineMapToReal f
      have hrc_img : f_R '' realConvHull Q = realConvHull P := by
        rw [realConvHull_def, realConvHull_def, AffineMap.image_convexHull, ← Set.image_comp,
          show (f_R ∘ (dyadicToRealVec d)) = (dyadicToRealVec p) ∘ f from
            funext (dyadicAffineMapToReal_comp_vec f), Set.image_comp, hfQ]
      have hQspan : affineSpan ℝ (realConvHull Q) = ⊤ := by
        obtain ⟨q₀, hq₀⟩ := hQdp.1
        have hrcQ_ne : (realConvHull Q).Nonempty := ⟨_, subset_convexHull ℝ _ ⟨q₀, hq₀, rfl⟩⟩
        rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin d → ℝ)
          (Fin d → ℝ) hrcQ_ne, ← direction_affineSpan, realConvHull_def, affineSpan_convexHull,
          direction_affineSpan]
        exact Submodule.eq_top_of_finrank_eq (by rw [← dyadicDim_def, hQdim,
          Module.finrank_fin_fun])
      obtain ⟨g_R, hg_R⟩ := f_R.linear.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (dyadicLinearMapToReal_injective hf_inj))
      have hf_int : ∀ j : Fin (d + 1), f (verts j) ∈ dyadicInterior P := fun j ↦ by
        have hvQ : verts j ∈ dyadicInterior Q := hK_intQ (subset_dyadicClosure _ ⟨j, rfl⟩)
        have hv_intR : dyadicToRealVec d (verts j) ∈ interior (realConvHull Q) := by
          rw [← mem_intrinsicInterior_iff_mem_interior_of_affineSpan_eq_top hQspan]
          exact (mem_dyadicInterior_iff.mp hvQ).2
        obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hv_intR
        obtain ⟨ε, hεpos, hεball⟩ := Metric.continuousAt_iff.mp
          (continuousAt_const.add ((g_R.continuous_of_finiteDimensional).continuousAt.comp
            (continuousAt_id.sub continuousAt_const)) :
            ContinuousAt (fun y : Fin p → ℝ ↦ dyadicToRealVec d (verts j) +
              g_R (y - f_R (dyadicToRealVec d (verts j)))) (f_R (dyadicToRealVec d (verts j))))
          δ hδpos
        have hdist0 : ∀ y : Fin p → ℝ, dist y (f_R (dyadicToRealVec d (verts j))) < ε →
            dist (dyadicToRealVec d (verts j) +
              g_R (y - f_R (dyadicToRealVec d (verts j)))) (dyadicToRealVec d (verts j)) < δ := by
          simpa using hεball
        have hvQ_mem : verts j ∈ Q := by
          rw [hQdp.2.1]; exact mem_dyadicConvHull_iff.mpr (interior_subset hv_intR)
        have hfvP : f (verts j) ∈ P := by dsimp [P]; rw [← hfQ]; exact ⟨verts j, hvQ_mem, rfl⟩
        refine (mem_dyadicInterior_iff).mpr ⟨subset_affineSpan DyadicRat P hfvP, ?_⟩
        rw [← dyadicAffineMapToReal_comp_vec f (verts j),
          TauCeti.mem_intrinsicInterior_iff_eventually]
        have hPspan_range : (affineSpan ℝ (realConvHull P) : Set (Fin p → ℝ)) = Set.range f_R := by
          rw [← hrc_img, ← AffineSubspace.map_span, AffineSubspace.coe_map, hQspan]; ext y; simp
        refine ⟨subset_affineSpan ℝ _ (hrc_img ▸ ⟨dyadicToRealVec d (verts j),
          interior_subset hv_intR, rfl⟩), Metric.mem_nhds_iff.mpr ⟨ε, hεpos, fun y hy hy_aff ↦ ?_⟩⟩
        change y ∈ (affineSpan ℝ (realConvHull P) : Set (Fin p → ℝ)) at hy_aff
        rw [hPspan_range] at hy_aff; obtain ⟨u, rfl⟩ := hy_aff
        have hu_eq : u = dyadicToRealVec d (verts j) +
            g_R (f_R u - f_R (dyadicToRealVec d (verts j))) := by
          have hlin : g_R (f_R.linear (u - dyadicToRealVec d (verts j))) =
              u - dyadicToRealVec d (verts j) := LinearMap.congr_fun hg_R _
          rw [← vsub_eq_sub, ← f_R.linear_apply_vsub, vsub_eq_sub, hlin]; abel
        exact hrc_img ▸ ⟨u, interior_subset (hu_eq ▸ hδball (Metric.mem_ball.mpr
          (hdist0 _ (Metric.mem_ball.mp hy)))), rfl⟩
      have hverts_aff : dyadicAffineHull (Set.range verts) = ⊤ := by
        rw [← hK_aff]; refine le_antisymm (affineSpan_mono DyadicRat (subset_dyadicClosure _)) ?_
        rw [affineSpan_le]; intro v hv
        refine dyadicClosure_induction (S := Set.range verts)
          (p := fun w ↦ w ∈ affineSpan DyadicRat (Set.range verts))
          (fun w hw ↦ subset_affineSpan DyadicRat _ hw) (fun a b ha hb ↦ by
            rw [dyadicMid_eq_affineCombo]
            have hline : (1 - dyadicHalf) • a + dyadicHalf • b = AffineMap.lineMap a b dyadicHalf :=
              by rw [AffineMap.lineMap_apply_module]
            exact hline ▸ AffineMap.lineMap_mem dyadicHalf ha hb) hv
      have hf_verts_S : f '' Set.range verts ⊆ S := by
        rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩
        exact hS.dyadicInterior_subset (hS.dyadicInterior_eq ▸ hf_int j)
      rw [affineSpan_le]; intro y hyP
      have haff : dyadicAffineHull P ≤ AffineSubspace.map f ⊤ := by
        rw [affineSpan_le]; intro z hz
        obtain ⟨u, _, rfl⟩ := (hfQ.symm ▸ hz : z ∈ f '' Q)
        exact ⟨u, AffineSubspace.mem_top _ _ _, rfl⟩
      obtain ⟨w, _, rfl⟩ := haff (subset_affineSpan DyadicRat P hyP)
      have hw_top : w ∈ affineSpan DyadicRat (Set.range verts) := by
        change w ∈ dyadicAffineHull (Set.range verts)
        rw [hverts_aff]; exact AffineSubspace.mem_top _ _ _
      have hmap : f w ∈ (AffineSubspace.map f (affineSpan DyadicRat (Set.range verts)) :
          Set (Fin p → DyadicRat)) := ⟨w, hw_top, rfl⟩
      rw [AffineSubspace.map_span] at hmap; exact affineSpan_mono DyadicRat hf_verts_S hmap
  refine ⟨hS.1, P, ⟨hP.1, ?_, hP.2.2⟩, hS.subset_convHull, ?_, hS.dyadicInterior_eq⟩
  · ext x; rw [mem_subspaceConvHull_iff]
    exact ⟨fun hx ↦ ⟨subset_dyadicConvHull P hx, hP_aff_eq ▸ subset_affineSpan DyadicRat P hx⟩,
      fun ⟨hx, _⟩ ↦ by change x ∈ dyadicConvHull P at hx; rwa [← hP.2.1] at hx⟩
  · exact (realConvHull_dyadicConvHull S).symm ▸ hS.extremePoints_subset

/-- Every $A$-semipolytope in its affine $\mathbb{D}$-hull is finitely generated (`P:spolfing`). -/
theorem IsDyadicSemipolytopeIn.finite_generating {p : ℕ} {D : Set (Fin p → DyadicRat)}
    (hD : IsDyadicSemipolytopeIn (dyadicAffineHull D) D) :
    ∃ X : Finset (Fin p → DyadicRat),
      (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) = D := by
  have hDne : D.Nonempty := by
    obtain ⟨_, C, hC, _, hVerts, _⟩ := hD
    have hCpoly : Convex.IsPolytope (realConvHull C) := by
      obtain ⟨S_v, _, hrc⟩ := hC.2.2
      exact ⟨S_v.image (dyadicToRealVec p), by simpa [Finset.coe_image] using hrc.symm⟩
    have hCext : ((realConvHull C).extremePoints ℝ).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have hCe : realConvHull C = ∅ := by
        rw [hCpoly.convexHull_extremePoints, hem, convexHull_empty]
      obtain ⟨c, hc⟩ := hC.1
      exact (hCe ▸ subset_convexHull ℝ _ ⟨c, hc, rfl⟩ : dyadicToRealVec p c ∈ (∅ : Set _))
    obtain ⟨y, hy⟩ := hCext; obtain ⟨x, hxD, _⟩ := hVerts hy; exact ⟨x, hxD⟩
  obtain ⟨d, f, Q, _, _, _, hfQ, hQsemi, hQdim, _⟩ :=
    isDyadicSemipolytope_pullback_of_isDyadicSemipolytopeIn hD hDne
  obtain ⟨XQ, hXQ⟩ := isDyadicSemipolytope_finite_generating_fullDim d Q hQsemi hQdim
  exact ⟨XQ.image f, by rw [Finset.coe_image, image_dyadicClosure_of_affineMap, hXQ, hfQ]⟩

/-- Every dyadic semipolytope $S \subseteq \mathbb{D}^p$ is finitely generated as a
`DyadicGroupoid` (`P:spolfing`). -/
theorem IsDyadicSemipolytope.finite_generating {p : ℕ} {S : Set (Fin p → DyadicRat)}
    (hS : IsDyadicSemipolytope S) :
    ∃ X : Finset (Fin p → DyadicRat),
      (dyadicClosure (X : Set (Fin p → DyadicRat)) : Set (Fin p → DyadicRat)) = S :=
  hS.to_isDyadicSemipolytopeIn.finite_generating

end Papers.arxiv_2403_17028
