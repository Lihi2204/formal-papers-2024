module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.GeneralizedPrisms
public import Papers.arxiv_2408_07112.HexastixExample
public import Papers.arxiv_2408_07112.LineArrangement
public import Papers.arxiv_2408_07112.PrimePowerFamily
public import Papers.arxiv_2408_07112.PrismDefs
public import Papers.arxiv_2408_07112.PrismExamplesFour

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Generalized Prism Non-Overlapping and Asymptotic Ball Coverage Density

Formalization of the symmetry lift to generalized prisms, pairwise almost-everywhere disjointness,
and the asymptotic ball coverage density formula $(n + 1)\sqrt{n}\lambda(V)$ together with its
$n = 3$ hexastix ($3/4$) and $n = 4$ ($20/27$) evaluations (Section 4 of Jan Kristian Haugland,
*"A generalization of the hexastix arrangement to higher dimensions"*, `arXiv:2408.07112v1`,
verified under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2408_07112.prismLine_ne_of_ne_direction`,
  `Papers.arxiv_2408_07112.mem_generalizedPrism_iff_halfspaces`
* `Papers.arxiv_2408_07112.exists_image_primePowerDirectionIsometry_generalizedPrism`,
  `Papers.arxiv_2408_07112.image_primePowerDirectionIsometry_prismDirectionUnion`,
  `Papers.arxiv_2408_07112.exists_isometryEquiv_prismDirectionUnion_primePower`
* `Papers.arxiv_2408_07112.aedisjoint_generalizedPrism_of_prismLine_ne`,
  `Papers.arxiv_2408_07112.primePowerAnchor_skewLineMinDist_pos`,
  `Papers.arxiv_2408_07112.pairwise_aedisjoint_prismDirectionUnion`
* `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismDirectionUnion_last`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_of_isometryEquiv`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismArrangement_of_isometric_directions`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_prismArrangement_primePower`
* `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_hexastix`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_four`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_galoisFourAnchor`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 1 ($n = 3$ coverage
  $3/4$) and Section 4 ("Generalized prisms"): generalized-prism symmetry lift, pairwise
  almost-everywhere disjointness, Corollary 4.1.1 (coverage proportion $(n + 1)\sqrt{n}\lambda(V)$),
  and Example 4.1 ($n = 4$ coverage $20/27$).
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-! ### 1. Symmetry lift to generalized prisms and pairwise almost-everywhere disjointness -/

section SymmetryLiftAndDisjointness

private lemma two_inner_eq_of_isom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : E ≃ᵃⁱ[ℝ] E) (x y z : E) :
    ⟪Φ x - Φ y, Φ z - Φ y⟫ = ⟪x - y, z - y⟫ ∧ ‖Φ z - Φ y‖ = ‖z - y‖ := by
  have h1 := Φ.isometry.dist_eq x y; have h2 := Φ.isometry.dist_eq z y
  have h3 := Φ.isometry.dist_eq x z
  rw [dist_eq_norm, dist_eq_norm] at h1 h2 h3
  have hsq : ‖(Φ x - Φ y) - (Φ z - Φ y)‖ ^ 2 = ‖(x - y) - (z - y)‖ ^ 2 := by
    rw [show (Φ x - Φ y) - (Φ z - Φ y) = Φ x - Φ z by abel,
      show (x - y) - (z - y) = x - z by abel, h3]
  have hsub1 : ‖Φ x - Φ y‖ ^ 2 - 2 * ⟪Φ x - Φ y, Φ z - Φ y⟫ + ‖Φ z - Φ y‖ ^ 2 =
      ‖(Φ x - Φ y) - (Φ z - Φ y)‖ ^ 2 := (norm_sub_sq_real _ _).symm
  have hsub2 : ‖x - y‖ ^ 2 - 2 * ⟪x - y, z - y⟫ + ‖z - y‖ ^ 2 =
      ‖(x - y) - (z - y)‖ ^ 2 := (norm_sub_sq_real _ _).symm
  rw [hsq, h1, h2] at hsub1
  exact ⟨by linarith, h2⟩

private lemma proj_inner_eq_of_orth_coord {n : ℕ} [NeZero n] (i : Fin (n + 1))
    {w z : Euclidean.zeroSumHyperplane n}
    (hwi : (w : EuclideanSpace ℝ (Fin (n + 1))) i = 0) :
    ⟪Euclidean.projectAlongShortestVec n i z,
      Euclidean.projectAlongShortestVec n i w⟫ = ⟪z, w⟫ ∧
      ‖Euclidean.projectAlongShortestVec n i w‖ ^ 2 = ‖w‖ ^ 2 := by
  have hsq1 := Euclidean.norm_sq_projectAlongShortestVec n i (z + w)
  have hsq2 := Euclidean.norm_sq_projectAlongShortestVec n i (z - w)
  have hsqw := Euclidean.norm_sq_projectAlongShortestVec n i w
  rw [map_add, norm_add_sq_real, norm_add_sq_real] at hsq1
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at hsq2
  simp only [Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply, PiLp.sub_apply, hwi,
    add_zero, sub_zero] at hsq1 hsq2 hsqw
  exact ⟨by linarith, by linarith⟩

private lemma exists_nearest_parallel_pair {n : ℕ} [NeZero n]
    (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) (a b : Euclidean.rootLatticeA n) :
    ∃ p ∈ prismLine n u i b,
      Euclidean.projectAlongShortestVec n i (p - (u + a)) =
        Euclidean.projectAlongShortestVec n i ((b : Euclidean.zeroSumHyperplane n) - a) ∧
      ((p - (u + a) : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i = 0 ∧
      ∀ p' ∈ prismLine n u i b, ∀ q' ∈ prismLine n u i a, ‖p - (u + a)‖ ≤ ‖p' - q'‖ := by
  let t₀ : ℝ := -(((n : ℝ) + 1) / (n : ℝ)) *
    ((((u + b : Euclidean.zeroSumHyperplane n) - (u + a)) :
      EuclideanSpace ℝ (Fin (n + 1))) i)
  let p := u + (b : Euclidean.zeroSumHyperplane n) +
    t₀ • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  have hdiff : p - (u + a) = ((b : Euclidean.zeroSumHyperplane n) - a) +
      t₀ • (Euclidean.permutohedralLatticeShortestVec n i : _) := by simp only [p]; module
  have hproj : Euclidean.projectAlongShortestVec n i (p - (u + a)) =
      Euclidean.projectAlongShortestVec n i ((b : Euclidean.zeroSumHyperplane n) - a) := by
    rw [hdiff, map_add, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero,
      add_zero]
  have hpi : ((p - (u + a) : Euclidean.zeroSumHyperplane n) :
      EuclideanSpace ℝ (Fin (n + 1))) i = 0 := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show p - (u + a) = ((u + b : Euclidean.zeroSumHyperplane n) - (u + a)) +
        t₀ • (Euclidean.permutohedralLatticeShortestVec n i : _) by simp only [p]; module]
    simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Euclidean.coe_permutohedralLatticeShortestVec_apply, ↓reduceIte]
    dsimp only [t₀]; simp only [Submodule.coe_add, PiLp.add_apply, PiLp.sub_apply]
    field_simp; ring
  refine ⟨p, mem_prismLine_iff.2 ⟨t₀, rfl⟩, hproj, hpi, fun p' hp' q' hq' ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hp'; obtain ⟨s, rfl⟩ := mem_prismLine_iff.1 hq'
  have hdiff' : (u + (b : Euclidean.zeroSumHyperplane n) +
      t • (Euclidean.permutohedralLatticeShortestVec n i : _)) -
      (u + (a : Euclidean.zeroSumHyperplane n) +
      s • (Euclidean.permutohedralLatticeShortestVec n i : _)) =
      ((b : Euclidean.zeroSumHyperplane n) - a) +
      (t - s) • (Euclidean.permutohedralLatticeShortestVec n i : _) := by module
  have hproj' : Euclidean.projectAlongShortestVec n i (p - (u + a)) =
      Euclidean.projectAlongShortestVec n i (((b : Euclidean.zeroSumHyperplane n) - a) +
        (t - s) • (Euclidean.permutohedralLatticeShortestVec n i : _)) := by
    rw [hproj, map_add, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero,
      add_zero]
  rw [hdiff', ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 := Euclidean.norm_sq_projectAlongShortestVec n i (p - (u + a))
  have h2 := Euclidean.norm_sq_projectAlongShortestVec n i
    (((b : Euclidean.zeroSumHyperplane n) - a) +
      (t - s) • (Euclidean.permutohedralLatticeShortestVec n i : _))
  rw [hpi, zero_pow two_ne_zero, mul_zero, sub_zero, hproj'] at h1
  have hnonneg : 0 ≤ ((n : ℝ) + 1) / (n : ℝ) *
      ((((b : Euclidean.zeroSumHyperplane n) - a + (t - s) •
        (Euclidean.permutohedralLatticeShortestVec n i : _) :
        Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i) ^ 2 := by positivity
  linarith

/-- Any two lines in `lineFamily` with distinct direction indices are distinct sets. -/
theorem prismLine_ne_of_ne_direction {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) {i j : Fin (n + 1)} (hij : i ≠ j)
    (a b : Euclidean.rootLatticeA n) :
    prismLine n (u i) i a ≠ prismLine n (u j) j b := by
  intro heq
  let p₀ := u i + (a : Euclidean.zeroSumHyperplane n)
  let p₁ := p₀ + (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  have hp₀ : p₀ ∈ prismLine n (u j) j b := by
    rw [← heq]; exact mem_prismLine_iff.2 ⟨0, by simp [p₀]⟩
  have hp₁ : p₁ ∈ prismLine n (u j) j b := by
    rw [← heq]; exact mem_prismLine_iff.2 ⟨1, by simp [p₁, p₀]⟩
  obtain ⟨t₀, ht₀⟩ := mem_prismLine_iff.1 hp₀
  obtain ⟨t₁, ht₁⟩ := mem_prismLine_iff.1 hp₁
  have hdiff : (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n) =
      (t₁ - t₀) • (Euclidean.permutohedralLatticeShortestVec n j : _) := by
    calc (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
        = p₁ - p₀ := by simp [p₁]
      _ = _ := by rw [ht₁, ht₀]; module
  have hker := congrArg (Euclidean.projectAlongShortestVec n j) hdiff
  rw [map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero] at hker
  have hn_pos : 0 < n := NeZero.pos n
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : Fin (n - 1 + 1),
      j.succAbove (Fin.cast (Nat.sub_add_cancel hn_pos) r) = i := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨Fin.cast (Nat.sub_add_cancel hn_pos).symm (i.castPred (Fin.ne_of_lt
        (Nat.lt_of_lt_of_le hlt j.le_last))), by simp [Fin.succAbove_castPred_of_lt j i hlt]⟩
    · exact ⟨Fin.cast (Nat.sub_add_cancel hn_pos).symm (i.pred (Fin.ne_of_gt
        (Fin.lt_of_le_of_lt j.zero_le hgt))), by simp [Fin.succAbove_pred_of_lt j i hgt]⟩
  have hval := congrArg (fun v : Euclidean.zeroSumHyperplane (n - 1) ↦
    (v : EuclideanSpace ℝ (Fin (n - 1 + 1))) r) hker
  simp only [Euclidean.coe_projectAlongShortestVec_apply,
    Euclidean.coe_permutohedralLatticeShortestVec_apply, hr, ↓reduceIte,
    ZeroMemClass.coe_zero, PiLp.zero_apply] at hval
  have hji : j ≠ i := hij.symm
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji] at hval
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp at hval; nlinarith

private lemma norm_le_norm_sub_iff_two_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z y : E) : ‖z‖ ≤ ‖z - y‖ ↔ 2 * ⟪z, y⟫ ≤ ‖y‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z - y)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma skew_halfspace_iff_proj_halfspace {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i j : Fin (n + 1)}
    {a b : Euclidean.rootLatticeA n} {p q x : Euclidean.zeroSumHyperplane n}
    (hp : p ∈ prismLine n (u j) j b) (hq : q ∈ prismLine n (u i) i a)
    (hmin : ∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) :
    2 * ⟪Euclidean.projectAlongShortestVec n i (x - (u i + a)),
        Euclidean.projectAlongShortestVec n i (p - q)⟫ ≤
      ‖Euclidean.projectAlongShortestVec n i (p - q)‖ ^ 2 ↔
    2 * ⟪x - q, p - q⟫ ≤ ‖p - q‖ ^ 2 := by
  obtain ⟨-, hpi⟩ := (prismLine_skew_min_iff n (u j) (u i) j i b a hp hq).1 hmin
  have hproj_i : Euclidean.projectAlongShortestVec n i (x - q) =
      Euclidean.projectAlongShortestVec n i (x - (u i + a)) := by
    obtain ⟨s, rfl⟩ := mem_prismLine_iff.1 hq
    rw [show x - (u i + (a : Euclidean.zeroSumHyperplane n) + s •
        (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)) =
      (x - (u i + a)) - s • (Euclidean.permutohedralLatticeShortestVec n i : _) by module,
      map_sub, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero, sub_zero]
  obtain ⟨hinner, hnorm_pq⟩ := proj_inner_eq_of_orth_coord i (z := x - q) hpi
  rw [← hproj_i, hinner, hnorm_pq]

/-- Half-space characterization of `generalizedPrism n u i a`: `x ∈ generalizedPrism n u i a` iff
both the projected parallel-lattice half-space inequalities (`A*_{n-1} \ {0}`) and all skew
bisector inequalities `2 ⟪x - q, p - q⟫ ≤ ‖p - q‖ ^ 2` (`j ≠ i`) hold. -/
theorem mem_generalizedPrism_iff_halfspaces {n : ℕ} [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) (x : Euclidean.zeroSumHyperplane n) :
    x ∈ generalizedPrism n u i a ↔
      (∀ c : Euclidean.rootLatticeA n,
        Euclidean.projectAlongShortestVec n i ((c : Euclidean.zeroSumHyperplane n) - a) ≠ 0 →
        2 * ⟪Euclidean.projectAlongShortestVec n i (x - (u i + a)),
          Euclidean.projectAlongShortestVec n i
            ((c : Euclidean.zeroSumHyperplane n) - a)⟫ ≤
          ‖Euclidean.projectAlongShortestVec n i
            ((c : Euclidean.zeroSumHyperplane n) - a)‖ ^ 2) ∧
      ∀ (j : Fin (n + 1)), j ≠ i → ∀ (b : Euclidean.rootLatticeA n)
        (p q : Euclidean.zeroSumHyperplane n),
        p ∈ prismLine n (u j) j b → q ∈ prismLine n (u i) i a →
        (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) →
        2 * ⟪x - q, p - q⟫ ≤ ‖p - q‖ ^ 2 := by
  rw [mem_generalizedPrism_iff]
  constructor
  · intro hx; refine ⟨fun c hc ↦ ?_, fun j hji b p q hp hq hmin ↦ ?_⟩
    · have hlat : Euclidean.projectAlongShortestVec n i
          ((c : Euclidean.zeroSumHyperplane n) - a) ∈ Euclidean.permutohedralLattice (n - 1) := by
        rw [← SetLike.mem_coe, ← projectAlongShortestVec_image_rootLatticeA n i]
        exact ⟨_, (Euclidean.rootLatticeA n).sub_mem c.2 a.2, rfl⟩
      exact (norm_le_norm_sub_iff_two_inner_le _ _).1
        (hx _ (mem_prismProjectedCompetitors_iff.2 (Or.inl ⟨hlat, hc⟩)))
    · exact (skew_halfspace_iff_proj_halfspace hp hq hmin).1
        ((norm_le_norm_sub_iff_two_inner_le _ _).1
          (hx _ (mem_prismProjectedCompetitors_iff.2 (Or.inr ⟨j, hji, b, p, q, hp, hq, hmin,
            rfl⟩))))
  · rintro ⟨hpar, hskew⟩ y hy
    rcases mem_prismProjectedCompetitors_iff.1 hy with ⟨hy_lat, hy0⟩ |
        ⟨j, hji, b, p, q, hp, hq, hmin, rfl⟩
    · have hy_img := hy_lat
      rw [← SetLike.mem_coe, ← projectAlongShortestVec_image_rootLatticeA n i] at hy_img
      obtain ⟨d, hd_mem, hd_eq⟩ := hy_img
      let c : Euclidean.rootLatticeA n := ⟨d, hd_mem⟩ + a
      have hproj_eq : Euclidean.projectAlongShortestVec n i
          ((c : Euclidean.zeroSumHyperplane n) - a) = y := by
        simpa [c, Submodule.coe_add] using hd_eq
      exact (norm_le_norm_sub_iff_two_inner_le _ _).2 (hproj_eq ▸ hpar c (hproj_eq.symm ▸ hy0))
    · exact (norm_le_norm_sub_iff_two_inner_le _ _).2
        ((skew_halfspace_iff_proj_halfspace hp hq hmin).2 (hskew j hji b p q hp hq hmin))

private lemma generalizedPrism_image_subset {n : ℕ} [NeZero n]
    (Φ : Euclidean.zeroSumHyperplane n ≃ᵃⁱ[ℝ] Euclidean.zeroSumHyperplane n)
    {u u' : Fin (n + 1) → Euclidean.zeroSumHyperplane n} (τ : Equiv.Perm (Fin (n + 1)))
    (mapA : Fin (n + 1) → Euclidean.rootLatticeA n → Euclidean.rootLatticeA n)
    (hline : ∀ j c, Φ '' prismLine n (u j) j c = prismLine n (u' (τ j)) (τ j) (mapA j c))
    (hsurj : ∀ j c', ∃ c, mapA j c = c')
    (k : Fin (n + 1)) (b : Euclidean.rootLatticeA n) :
    Φ '' generalizedPrism n u k b ⊆ generalizedPrism n u' (τ k) (mapA k b) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_generalizedPrism_iff_halfspaces] at hx ⊢
  refine ⟨fun c' hc' ↦ ?_, fun j' hj' d' p' q' hp' hq' hmin' ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hsurj k c'
    have hc_ne : Euclidean.projectAlongShortestVec n k
        ((c : Euclidean.zeroSumHyperplane n) - b) ≠ 0 := by
      intro h0
      have heq0 : prismLine n (u k) k c = prismLine n (u k) k b := by
        by_contra hne
        exact (prismLine_ne_iff_projectAlongShortestVec_ne n (u k) k c b).1 hne h0
      have heq := congrArg (Φ '' ·) heq0
      rw [hline k c, hline k b] at heq
      exact (prismLine_ne_iff_projectAlongShortestVec_ne n (u' (τ k)) (τ k)
        (mapA k c) (mapA k b)).2 hc' heq
    obtain ⟨p, hp_mem, hproj_k, -, hmin_k⟩ := exists_nearest_parallel_pair (u k) k b c
    let q₀ := u k + (b : Euclidean.zeroSumHyperplane n)
    have hq₀ : q₀ ∈ prismLine n (u k) k b := mem_prismLine_iff.2 ⟨0, by simp [q₀]⟩
    have hΦp : Φ p ∈ prismLine n (u' (τ k)) (τ k) (mapA k c) := hline k c ▸ ⟨p, hp_mem, rfl⟩
    have hΦq : Φ q₀ ∈ prismLine n (u' (τ k)) (τ k) (mapA k b) := hline k b ▸ ⟨q₀, hq₀, rfl⟩
    have hmin_img : ∀ p' ∈ prismLine n (u' (τ k)) (τ k) (mapA k c),
        ∀ q' ∈ prismLine n (u' (τ k)) (τ k) (mapA k b), ‖Φ p - Φ q₀‖ ≤ ‖p' - q'‖ := by
      intro p' hp' q' hq'
      obtain ⟨p₁, hp₁, rfl⟩ := hline k c ▸ hp'; obtain ⟨q₁, hq₁, rfl⟩ := hline k b ▸ hq'
      rw [← dist_eq_norm, ← dist_eq_norm, Φ.isometry.dist_eq, Φ.isometry.dist_eq,
        dist_eq_norm, dist_eq_norm]
      exact hmin_k p₁ hp₁ q₁ hq₁
    have hL := (skew_halfspace_iff_proj_halfspace hp_mem hq₀ hmin_k).1
      (hproj_k.symm ▸ hx.1 c hc_ne)
    obtain ⟨s', hs'⟩ := mem_prismLine_iff.1 hΦp; obtain ⟨r', hr'⟩ := mem_prismLine_iff.1 hΦq
    have hproj_k' : Euclidean.projectAlongShortestVec n (τ k) (Φ p - Φ q₀) =
        Euclidean.projectAlongShortestVec n (τ k) ((mapA k c : Euclidean.zeroSumHyperplane n) -
          mapA k b) := by
      rw [hs', hr', show (u' (τ k) + (mapA k c : Euclidean.zeroSumHyperplane n) + s' •
          (Euclidean.permutohedralLatticeShortestVec n (τ k) : _)) -
          (u' (τ k) + (mapA k b : Euclidean.zeroSumHyperplane n) + r' •
            (Euclidean.permutohedralLatticeShortestVec n (τ k) : _)) =
          ((mapA k c : Euclidean.zeroSumHyperplane n) - mapA k b) + (s' - r') •
            (Euclidean.permutohedralLatticeShortestVec n (τ k) : _) by module,
        map_add, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero, add_zero]
    rw [← hproj_k', skew_halfspace_iff_proj_halfspace hΦp hΦq hmin_img,
      (two_inner_eq_of_isom Φ x q₀ p).1, (two_inner_eq_of_isom Φ x q₀ p).2]
    exact hL
  · obtain ⟨j, rfl⟩ := τ.surjective j'; obtain ⟨d, rfl⟩ := hsurj j d'
    have hj_ne : j ≠ k := fun h ↦ hj' (h ▸ rfl)
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ prismLine n (u j) j d, Φ p = p' := by
      simpa [← hline j d] using hp'
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ prismLine n (u k) k b, Φ q = q' := by
      simpa [← hline k b] using hq'
    have hmin : ∀ r₁ ∈ prismLine n (u j) j d, ∀ r₂ ∈ prismLine n (u k) k b,
        ‖p - q‖ ≤ ‖r₁ - r₂‖ := fun r₁ hr₁ r₂ hr₂ ↦ by
      have h := hmin' (Φ r₁) (hline j d ▸ ⟨r₁, hr₁, rfl⟩) (Φ r₂) (hline k b ▸ ⟨r₂, hr₂, rfl⟩)
      rw [← dist_eq_norm, ← dist_eq_norm, Φ.isometry.dist_eq, Φ.isometry.dist_eq, dist_eq_norm,
        dist_eq_norm] at h
      exact h
    rw [(two_inner_eq_of_isom Φ x q p).1, (two_inner_eq_of_isom Φ x q p).2]
    exact hx.2 j hj_ne d p q hp hq hmin

/-- Every projective direction isometry `primePowerDirectionIsometry a α hα idx` maps each
generalized prism `generalizedPrism n u k b` onto `generalizedPrism n u (τ k) b'`. -/
theorem exists_image_primePowerDirectionIsometry_generalizedPrism {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    let n := Fintype.card F; let τ := primePowerDirectionInvolution a idx
    let u := primePowerAnchor a α hα
    ∃ b₀ : Euclidean.rootLatticeA n, ∀ b : Euclidean.rootLatticeA n,
      primePowerDirectionIsometry a α hα idx '' generalizedPrism n u k b =
        generalizedPrism n u (τ k) (b₀ + ⟨coordPermLinearIsometry n τ b,
          coordPermLinearIsometry_mem_rootLatticeA n τ b.2⟩) := by
  intro n τ u
  let map₀ := fun j ↦
    Classical.choose (exists_image_primePowerDirectionIsometry_prismLine a α hα idx j)
  let mapA : ∀ j, Euclidean.rootLatticeA n → Euclidean.rootLatticeA n := fun j c ↦
    map₀ j + ⟨coordPermLinearIsometry n τ c, coordPermLinearIsometry_mem_rootLatticeA n τ c.2⟩
  let Φ := primePowerDirectionIsometry a α hα idx
  have hline : ∀ j c, Φ '' prismLine n (u j) j c = prismLine n (u (τ j)) (τ j) (mapA j c) :=
    fun j c ↦
      Classical.choose_spec (exists_image_primePowerDirectionIsometry_prismLine a α hα idx j) c
  have hsurj : ∀ j c', ∃ c, mapA j c = c' := fun j c' ↦ by
    refine ⟨⟨coordPermLinearIsometry n τ (c' - map₀ j : _),
      coordPermLinearIsometry_mem_rootLatticeA n τ (c' - map₀ j).2⟩, ?_⟩
    ext r; simp only [mapA, Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply, PiLp.sub_apply,
      coe_coordPermLinearIsometry_apply, τ, primePowerDirectionInvolution_apply_apply]; ring
  have hΦ_inv : ∀ j c, Φ.symm '' prismLine n (u (τ j)) (τ j) c =
      prismLine n (u j) j ⟨coordPermLinearIsometry n τ (c - map₀ j : _),
        coordPermLinearIsometry_mem_rootLatticeA n τ (c - map₀ j).2⟩ := fun j c ↦ by
    obtain ⟨d, hd⟩ := hsurj j c
    have hd_eq : d = ⟨coordPermLinearIsometry n τ (c - map₀ j : _),
        coordPermLinearIsometry_mem_rootLatticeA n τ (c - map₀ j).2⟩ := by
      rw [← hd]; ext r; simp only [mapA, Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply,
        PiLp.sub_apply, coe_coordPermLinearIsometry_apply, τ,
        primePowerDirectionInvolution_apply_apply]; ring
    have h1 : Φ.symm '' (Φ '' prismLine n (u j) j d) = prismLine n (u j) j d := by
      rw [Set.image_image]; simp_rw [Φ.symm_apply_apply]; rw [Set.image_id']
    rwa [hline j d, hd, hd_eq] at h1
  refine ⟨map₀ k, fun b ↦ Set.Subset.antisymm
    (generalizedPrism_image_subset Φ τ mapA hline hsurj k b) ?_⟩
  intro z hz
  have hz' : Φ.symm z ∈ generalizedPrism n u k b := by
    let invA : ∀ j, Euclidean.rootLatticeA n → Euclidean.rootLatticeA n := fun j c ↦
      ⟨coordPermLinearIsometry n τ (c - map₀ (τ j) : _),
        coordPermLinearIsometry_mem_rootLatticeA n τ (c - map₀ (τ j)).2⟩
    have hline' : ∀ j c, Φ.symm '' prismLine n (u j) j c =
        prismLine n (u (τ j)) (τ j) (invA j c) := fun j c ↦ by
      have h1 := hΦ_inv (τ j) c
      rwa [primePowerDirectionInvolution_apply_apply] at h1
    have hsurj' : ∀ j c', ∃ c, invA j c = c' := fun j c' ↦
      ⟨mapA (τ j) c', by
        ext r; simp only [invA, mapA, Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply,
          PiLp.sub_apply, coe_coordPermLinearIsometry_apply, τ,
          primePowerDirectionInvolution_apply_apply]; ring⟩
    have hsub := generalizedPrism_image_subset Φ.symm τ invA hline' hsurj' (τ k) (mapA k b)
      ⟨z, hz, rfl⟩
    have hinv_b : invA (τ k) (mapA k b) = b := by
      ext r
      simp only [invA, mapA, primePowerDirectionInvolution_apply_apply, Submodule.coe_add,
        Submodule.coe_sub, PiLp.add_apply, PiLp.sub_apply, coe_coordPermLinearIsometry_apply, τ]
      ring
    have hk_eq : τ (τ k) = k := primePowerDirectionInvolution_apply_apply a idx k
    rw [hinv_b, hk_eq] at hsub; exact hsub
  exact ⟨Φ.symm z, hz', Φ.apply_symm_apply z⟩

/-- `primePowerDirectionIsometry a α hα idx` maps `prismDirectionUnion _ u k` onto
`prismDirectionUnion _ u (τ k)`. -/
theorem image_primePowerDirectionIsometry_prismDirectionUnion {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    primePowerDirectionIsometry a α hα idx ''
      prismDirectionUnion (Fintype.card F) (primePowerAnchor a α hα) k =
      prismDirectionUnion (Fintype.card F) (primePowerAnchor a α hα)
        (primePowerDirectionInvolution a idx k) := by
  let n := Fintype.card F; let τ := primePowerDirectionInvolution a idx
  obtain ⟨b₀, hb₀⟩ := exists_image_primePowerDirectionIsometry_generalizedPrism a α hα idx k
  rw [prismDirectionUnion_def, prismDirectionUnion_def, Set.image_iUnion]
  ext y; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨b, hy⟩ ↦ ⟨_, hb₀ b ▸ hy⟩, fun ⟨c, hy⟩ ↦ ?_⟩
  let d : Euclidean.rootLatticeA n := ⟨coordPermLinearIsometry n τ (c - b₀ : _),
    coordPermLinearIsometry_mem_rootLatticeA n τ (c - b₀).2⟩
  have hd : b₀ + ⟨coordPermLinearIsometry n τ d,
      coordPermLinearIsometry_mem_rootLatticeA n τ d.2⟩ = c := by
    ext r; simp only [d, Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply, PiLp.sub_apply,
      coe_coordPermLinearIsometry_apply, τ, primePowerDirectionInvolution_apply_apply]; ring
  exact ⟨d, by rwa [hb₀ d, hd]⟩

/-- For every direction `i₀ : Fin (|F| + 1)`, there is an `IsometryEquiv` of `H_{|F|}` mapping
`prismDirectionUnion _ u (Fin.last |F|)` onto `prismDirectionUnion _ u i₀`. -/
theorem exists_isometryEquiv_prismDirectionUnion_primePower {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤)
    (i₀ : Fin (Fintype.card F + 1)) :
    ∃ Φ : Euclidean.zeroSumHyperplane (Fintype.card F) ≃ᵢ
        Euclidean.zeroSumHyperplane (Fintype.card F),
      Φ '' prismDirectionUnion (Fintype.card F) (primePowerAnchor a α hα)
          (Fin.last (Fintype.card F)) =
        prismDirectionUnion (Fintype.card F) (primePowerAnchor a α hα) i₀ := by
  by_cases hi : i₀ = Fin.last (Fintype.card F)
  · subst hi; exact ⟨IsometryEquiv.refl _, Set.image_id _⟩
  · obtain ⟨idx, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    refine ⟨(primePowerDirectionIsometry a α hα idx).toIsometryEquiv, ?_⟩
    simpa [primePowerDirectionInvolution_last] using
      image_primePowerDirectionIsometry_prismDirectionUnion a α hα idx (Fin.last (Fintype.card F))

/-- Any two generalized prisms whose central lines are distinct (`prismLine n (u i) i a ≠
prismLine n (u j) j b`), with `2 ≤ n` and strictly positive nearest-point distance between
distinct skew lines, are almost everywhere disjoint (`AEDisjoint volume`). -/
theorem aedisjoint_generalizedPrism_of_prismLine_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hpos : ∀ {i j : Fin (n + 1)}, i ≠ j → ∀ (a b : Euclidean.rootLatticeA n)
      (p : Euclidean.zeroSumHyperplane n), p ∈ prismLine n (u j) j b →
      ∀ (q : Euclidean.zeroSumHyperplane n), q ∈ prismLine n (u i) i a →
      (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) →
      p ≠ q)
    {i j : Fin (n + 1)} {a b : Euclidean.rootLatticeA n}
    (hne : prismLine n (u i) i a ≠ prismLine n (u j) j b) :
    AEDisjoint volume (generalizedPrism n u i a) (generalizedPrism n u j b) := by
  rw [AEDisjoint]
  have hhyper : ∀ (q w : Euclidean.zeroSumHyperplane n), w ≠ 0 →
      (volume : Measure (Euclidean.zeroSumHyperplane n))
        {x | 2 * ⟪x - q, w⟫ = ‖w‖ ^ 2} = 0 := fun q w hw ↦ by
    have hset : {x : Euclidean.zeroSumHyperplane n | 2 * ⟪x - q, w⟫ = ‖w‖ ^ 2} =
        q +ᵥ {y : Euclidean.zeroSumHyperplane n | ⟪y, w⟫ = ‖w‖ ^ 2 / 2} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_eq_sub]
      constructor <;> intro h <;> linarith
    rw [hset, measure_vadd]
    exact MeasureTheory.Measure.addHaar_setOf_inner_eq volume hw (‖w‖ ^ 2 / 2)
  by_cases hij : i = j
  · subst hij
    have hne_proj : Euclidean.projectAlongShortestVec n i
        ((b : Euclidean.zeroSumHyperplane n) - a) ≠ 0 := by
      rw [← prismLine_ne_iff_projectAlongShortestVec_ne n (u i) i b a]; exact hne.symm
    obtain ⟨p, -, hproj_eq, hpi, -⟩ := exists_nearest_parallel_pair (u i) i a b
    let q₀ := u i + (a : Euclidean.zeroSumHyperplane n)
    have hw_ne : p - q₀ ≠ 0 := fun h ↦ hne_proj (by rw [← hproj_eq, h, map_zero])
    refine measure_mono_null (fun x ⟨hxa, hxb⟩ ↦ ?_) (hhyper q₀ (p - q₀) hw_ne)
    rw [mem_generalizedPrism_iff_halfspaces] at hxa hxb
    have hne_proj' : Euclidean.projectAlongShortestVec n i
        ((a : Euclidean.zeroSumHyperplane n) - b) ≠ 0 := by
      rw [show (a : Euclidean.zeroSumHyperplane n) - b = -(b - a) by abel, map_neg, neg_ne_zero]
      exact hne_proj
    have hproj_sub : Euclidean.projectAlongShortestVec n i (x - (u i + a)) -
        Euclidean.projectAlongShortestVec n i ((b : Euclidean.zeroSumHyperplane n) - a) =
        Euclidean.projectAlongShortestVec n i (x - (u i + b)) := by rw [← map_sub]; congr 1; module
    have h1 := hxa.1 b hne_proj
    have h2 := hxb.1 a hne_proj'
    rw [← hproj_sub, show ((a : Euclidean.zeroSumHyperplane n) - b) = -(b - a) by abel, map_neg,
      inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, norm_neg] at h2
    obtain ⟨hinner_lift, hnorm_pq⟩ := proj_inner_eq_of_orth_coord i (z := x - q₀) hpi
    rw [Set.mem_ofPred_eq, ← hinner_lift, ← hnorm_pq, hproj_eq]
    simpa [q₀] using show 2 * ⟪Euclidean.projectAlongShortestVec n i (x - (u i + a)),
        Euclidean.projectAlongShortestVec n i ((b : Euclidean.zeroSumHyperplane n) - a)⟫ =
      ‖Euclidean.projectAlongShortestVec n i ((b : Euclidean.zeroSumHyperplane n) - a)‖ ^ 2 by
      linarith
  · have hji : j ≠ i := Ne.symm hij
    obtain ⟨p, hp0, q, hq0, -, -, hmin0⟩ :=
      prismLine_pair_min_dist n hn (u j + b) (u i + a) j i hji
    have hp : p ∈ prismLine n (u j) j b := by rwa [prismLine_eq_zero_offset]
    have hq : q ∈ prismLine n (u i) i a := by rwa [prismLine_eq_zero_offset]
    have hmin : ∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a,
        ‖p - q‖ ≤ ‖p' - q'‖ :=
      fun p' hp' q' hq' ↦ hmin0 p' (prismLine_eq_zero_offset _ _ _ _ ▸ hp') q'
        (prismLine_eq_zero_offset _ _ _ _ ▸ hq')
    have hmin_sym : ∀ q' ∈ prismLine n (u i) i a, ∀ p' ∈ prismLine n (u j) j b,
        ‖q - p‖ ≤ ‖q' - p'‖ := fun q' hq' p' hp' ↦ by
      rw [norm_sub_rev q p, norm_sub_rev q' p']; exact hmin p' hp' q' hq'
    refine measure_mono_null (fun x ⟨hxa, hxb⟩ ↦ ?_)
      (hhyper q (p - q) (sub_ne_zero.mpr (hpos hij a b p hp q hq hmin)))
    rw [mem_generalizedPrism_iff_halfspaces] at hxa hxb
    have h1 := hxa.2 j hji b p q hp hq hmin
    have h2 := hxb.2 i hij a q p hq hp hmin_sym
    rw [show x - p = (x - q) - (p - q) by abel, show q - p = -(p - q) by abel, inner_neg_right,
      inner_sub_left, real_inner_self_eq_norm_sq, norm_neg] at h2
    rw [Set.mem_ofPred_eq]; linarith

/-- For a prime-power anchor family with `3 ≤ |F|`, skew line pairs have strictly positive
distance, hence distinct lines have `p ≠ q` at nearest points. -/
theorem primePowerAnchor_skewLineMinDist_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h3 : 3 ≤ Fintype.card F) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) {i j : Fin (Fintype.card F + 1)} (hij : i ≠ j) :
    0 < skewLineMinDist (Fintype.card F) Fintype.one_lt_card
      (primePowerAnchor a α hα) i j hij := by
  rw [primePowerAnchor_skewLineMinDist_eq]
  have hn3 : (3 : ℝ) ≤ Fintype.card F := by exact_mod_cast h3
  exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-- Pairwise almost-everywhere disjointness of `prismDirectionUnion n u i` across distinct
directions `i ≠ j` whenever `2 ≤ n` and every skew line distance is strictly positive. -/
theorem pairwise_aedisjoint_prismDirectionUnion {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hpos : ∀ {i j : Fin (n + 1)} (hij : i ≠ j), 0 < skewLineMinDist n hn u i j hij) :
    Pairwise (fun i j ↦ AEDisjoint volume (prismDirectionUnion n u i)
      (prismDirectionUnion n u j)) := by
  have hpos' : ∀ {i j : Fin (n + 1)} (hij : i ≠ j), ∀ (a b : Euclidean.rootLatticeA n)
      (p : Euclidean.zeroSumHyperplane n), p ∈ prismLine n (u j) j b →
      ∀ (q : Euclidean.zeroSumHyperplane n), q ∈ prismLine n (u i) i a →
      (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) →
      p ≠ q := fun {i j} hij a b p hp q hq hmin heq ↦ by
    have hp_mem : p ∈ lineFamily n u j := mem_lineFamily_iff.2 (by
      obtain ⟨t, ht⟩ := mem_prismLine_iff.1 hp; exact ⟨b, t, ht⟩)
    have hq_mem : q ∈ lineFamily n u i := mem_lineFamily_iff.2 (by
      obtain ⟨s, hs⟩ := mem_prismLine_iff.1 hq; exact ⟨a, s, hs⟩)
    have hd_zero : sInf {d : ℝ | ∃ p' ∈ lineFamily n u j, ∃ q' ∈ lineFamily n u i,
        d = ‖p' - q'‖} = 0 := by
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩
        ⟨p, hp_mem, q, hq_mem, (by simp [heq] : (0 : ℝ) = ‖p - q‖)⟩)
        (Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _))
    rw [← skewLineMinDist_eq_sInf n hn u j i hij.symm] at hd_zero
    exact (hpos hij.symm).ne' hd_zero
  intro i j hij
  rw [AEDisjoint, prismDirectionUnion_def, prismDirectionUnion_def]
  simp_rw [Set.iUnion_inter, Set.inter_iUnion]
  exact measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦
    aedisjoint_generalizedPrism_of_prismLine_ne hn u hpos'
      (prismLine_ne_of_ne_direction hn u hij a b)

end SymmetryLiftAndDisjointness

/-! ### 2. Asymptotic ball coverage density (`Corollary 4.1.1`) and `n = 3, 4` evaluations -/

section AsymptoticDensity

private lemma tendsto_add_div_pow_atTop (c : ℝ) (k : ℕ) :
    Filter.Tendsto (fun R : ℝ ↦ ((R + c) / R) ^ k) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun R : ℝ ↦ (1 + c / R) ^ k) Filter.atTop (nhds ((1 + 0) ^ k)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)).pow k
  rw [add_zero, one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with R hR
  rw [show (R + c) / R = 1 + c / R by field_simp]

private lemma closedBall_one_measureReal_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < (volume : Measure E).real (Metric.closedBall (0 : E) 1) := by
  have hpos : 0 < (volume : Measure E) (Metric.closedBall (0 : E) 1) :=
    (Metric.measure_ball_pos volume (0 : E) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hlt : (volume : Measure E) (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hlt

private noncomputable def orthHyperplaneProdEquiv (n : ℕ) [NeZero n] :
    Euclidean.zeroSumHyperplane n ≃ₗᵢ[ℝ]
      WithLp 2 (Euclidean.zeroSumHyperplane (n - 1) × ℝ) :=
  let v : Euclidean.zeroSumHyperplane n :=
    (Euclidean.permutohedralLatticeShortestVec n (Fin.last n) : _)
  have hv_ne : v ≠ 0 := Euclidean.permutohedralLatticeShortestVec_ne_zero n (Fin.last n)
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  let w : Euclidean.zeroSumHyperplane n := (1 / ‖v‖) • v
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hnv_pos.ne']
  have hπw : Euclidean.projectAlongShortestVec n (Fin.last n) w = 0 := by
    dsimp only [w]
    rw [map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero]
  have hinner_v_w : ⟪v, w⟫ = ‖v‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp
  have hinner_orth_w : ∀ z : (ℝ ∙ v)ᗮ, ⟪(z : Euclidean.zeroSumHyperplane n), w⟫ = 0 :=
    fun z ↦ by
      have hz := Submodule.mem_orthogonal_singleton_iff_inner_left.1 z.2
      simp [w, inner_smul_right, hz]
  let π := Euclidean.projectAlongShortestVec n (Fin.last n)
  let π₀ := Euclidean.projectAlongShortestVecEquiv n (Fin.last n)
  { toFun := fun x ↦ WithLp.toLp 2 (π x, ⟪x, w⟫)
    map_add' := fun x y ↦ by
      apply WithLp.ofLp_injective; ext <;> simp [π, map_add, inner_add_left]
    map_smul' := fun r x ↦ by
      apply WithLp.ofLp_injective; ext <;> simp [π, map_smul, inner_smul_left]
    invFun := fun p ↦ (π₀.symm p.ofLp.1 : Euclidean.zeroSumHyperplane n) + p.ofLp.2 • w
    left_inv := fun x ↦ by
      let x' : Euclidean.zeroSumHyperplane n :=
        (π₀.symm (π x) : Euclidean.zeroSumHyperplane n) + ⟪x, w⟫ • w
      have hker : x' - x ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, map_add, map_smul]
        change π (π₀.symm (π x) : _) + ⟪x, w⟫ • π w - π x = 0
        rw [hπw, smul_zero, add_zero, ← Euclidean.projectAlongShortestVecEquiv_apply,
          LinearIsometryEquiv.apply_symm_apply, sub_self]
      rw [Euclidean.ker_projectAlongShortestVec n (Fin.last n),
        Submodule.mem_span_singleton] at hker
      obtain ⟨c, hc⟩ := hker
      have hinner0 : ⟪x' - x, w⟫ = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          hinner_orth_w, real_inner_self_eq_norm_sq, hw_norm]
        ring
      have hcv : ⟪c • v, w⟫ = c * ‖v‖ := by
        rw [inner_smul_left, RCLike.conj_to_real, hinner_v_w]
      rw [← hc, hcv] at hinner0
      have hc0 : c = 0 := (mul_eq_zero.1 hinner0).resolve_right hnv_pos.ne'
      have hsub0 : x' - x = 0 := by rw [← hc, hc0, zero_smul]
      exact sub_eq_zero.1 hsub0
    right_inv := fun p ↦ by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · dsimp only
        rw [map_add, map_smul, hπw, smul_zero, add_zero,
          ← Euclidean.projectAlongShortestVecEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
      · dsimp only
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
          hinner_orth_w, real_inner_self_eq_norm_sq, hw_norm]
        ring
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hπ_sq := Euclidean.norm_sq_projectAlongShortestVec n (Fin.last n) x
      have hv_sq : ‖v‖ ^ 2 = (n : ℝ) / ((n : ℝ) + 1) :=
        Euclidean.norm_coe_permutohedralLatticeShortestVec_sq n (Fin.last n)
      have hxw : ⟪x, w⟫ = (1 / ‖v‖) * (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) := by
        rw [inner_smul_right, Euclidean.inner_permutohedralLatticeShortestVec]
      have hxw_sq : ⟪x, w⟫ ^ 2 =
          ((n : ℝ) + 1) / (n : ℝ) * (x : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) ^ 2 := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hn1R : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [hxw, mul_pow, div_pow, one_pow, hv_sq]
        field_simp
      have h1 : ‖π x‖ ^ 2 + ⟪x, w⟫ ^ 2 = ‖x‖ ^ 2 := by linarith
      simpa [Real.norm_eq_abs, sq_abs] using h1 }

private lemma orthHyperplaneProdEquiv_apply (n : ℕ) [NeZero n]
    (x : Euclidean.zeroSumHyperplane n) :
    (orthHyperplaneProdEquiv n x).fst =
      Euclidean.projectAlongShortestVec n (Fin.last n) x := rfl

private lemma voronoiCell_permutohedral_measure_pos (d : ℕ) :
    0 < (volume : Measure (Euclidean.zeroSumHyperplane d))
      (ZLattice.voronoiCell (Euclidean.permutohedralLattice d)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 (ZLattice.zero_mem_interior_voronoiCell
      (Euclidean.permutohedralLattice d)))
  exact (Metric.measure_ball_pos volume (0 : Euclidean.zeroSumHyperplane d) hε).trans_le
    (measure_mono hball)

private lemma voronoiCell_permutohedral_measure_ne_top (d : ℕ) :
    (volume : Measure (Euclidean.zeroSumHyperplane d))
      (ZLattice.voronoiCell (Euclidean.permutohedralLattice d)) ≠ ⊤ :=
  (ZLattice.isCompact_voronoiCell (Euclidean.permutohedralLattice d)).measure_lt_top.ne

private lemma measure_permutohedral_vadd_union_inter_closedBall_le (d : ℕ)
    (V : Set (Euclidean.zeroSumHyperplane d))
    (hV_sub : V ⊆ ZLattice.voronoiCell (Euclidean.permutohedralLattice d)) (r : ℝ) :
    volume ((⋃ y : Euclidean.permutohedralLattice d,
        (y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r) ≤
      (volume V / volume (ZLattice.voronoiCell (Euclidean.permutohedralLattice d))) *
        volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d)
          (r + 2 * ZLattice.coveringRadius (Euclidean.permutohedralLattice d)
            (ConvexBody.closedBall (0 : Euclidean.zeroSumHyperplane d) 1 zero_le_one))) := by
  set L := Euclidean.permutohedralLattice d
  set F₀ := ZLattice.voronoiCell L
  set C := ZLattice.coveringRadius L (ConvexBody.closedBall (0 : Euclidean.zeroSumHyperplane d) 1
    zero_le_one)
  set ρ : ENNReal := volume V / volume F₀
  have hF₀_cov : F₀ ⊆ Metric.closedBall 0 C :=
    ZLattice.voronoiCell_subset_closedBall_coveringRadius L
  have hF₀_ne0 : volume F₀ ≠ 0 := (voronoiCell_permutohedral_measure_pos d).ne'
  have hF₀_ne_top : volume F₀ ≠ ⊤ := voronoiCell_permutohedral_measure_ne_top d
  have hρ_mul : ρ * volume F₀ = volume V := ENNReal.div_mul_cancel hF₀_ne0 hF₀_ne_top
  rw [Set.iUnion_inter]
  refine (measure_iUnion_le _).trans ?_
  have hterm : ∀ y : L,
      volume (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r) ≤
        ρ * volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r + 2 * C) ∩
          ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀)) := fun y ↦ by
    by_cases hne : (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩
        Metric.closedBall 0 r).Nonempty
    · obtain ⟨z, hzV, hzr⟩ := hne
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hzV
      rw [Metric.mem_closedBall, dist_zero_right] at hzr
      have hzy : ‖z - (y : Euclidean.zeroSumHyperplane d)‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hF₀_cov (hV_sub hzV)
      have hsub : (y : Euclidean.zeroSumHyperplane d) +ᵥ F₀ ⊆ Metric.closedBall 0 (r + 2 * C) := by
        intro w hw
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hw
        have hwy : ‖w - (y : Euclidean.zeroSumHyperplane d)‖ ≤ C := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hF₀_cov hw
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖w‖ = ‖(w - (y : Euclidean.zeroSumHyperplane d)) -
              (z - (y : Euclidean.zeroSumHyperplane d)) + z‖ := by
              congr 1; abel
          _ ≤ ‖w - (y : Euclidean.zeroSumHyperplane d)‖ +
              ‖z - (y : Euclidean.zeroSumHyperplane d)‖ + ‖z‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ C + C + r := add_le_add (add_le_add hwy hzy) hzr
          _ = r + 2 * C := by ring
      have hinter : Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r + 2 * C) ∩
          ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀) =
          (y : Euclidean.zeroSumHyperplane d) +ᵥ F₀ := Set.inter_eq_right.2 hsub
      rw [hinter, measure_vadd, hρ_mul]
      calc volume (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r)
          ≤ volume ((y : Euclidean.zeroSumHyperplane d) +ᵥ V) :=
            measure_mono Set.inter_subset_left
        _ = volume V := measure_vadd volume (y : Euclidean.zeroSumHyperplane d) V
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
      exact bot_le
  have htsum := tsum_le_tsum hterm
  rw [ENNReal.tsum_mul_left] at htsum
  have hinv : MeasureTheory.VAddInvariantMeasure L (Euclidean.zeroSumHyperplane d) volume :=
    ⟨fun c _ _ ↦ measure_preimage_add volume (c : Euclidean.zeroSumHyperplane d) _⟩
  have hfund := @MeasureTheory.IsAddFundamentalDomain.measure_eq_tsum'
    L (Euclidean.zeroSumHyperplane d) _ _ _ F₀ volume _ hinv _
    (ZLattice.isAddFundamentalDomain_voronoiCell L volume)
    (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r + 2 * C))
  change _ ≤ ρ * ∑' y : L, volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d)
    (r + 2 * C) ∩ (y +ᵥ F₀)) at htsum
  rwa [← hfund] at htsum

private lemma le_measure_permutohedral_vadd_union_inter_closedBall (d : ℕ)
    (V : Set (Euclidean.zeroSumHyperplane d))
    (hV_sub : V ⊆ ZLattice.voronoiCell (Euclidean.permutohedralLattice d))
    (hV_meas : MeasurableSet V) (r : ℝ) :
    (volume V / volume (ZLattice.voronoiCell (Euclidean.permutohedralLattice d))) *
        volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d)
          (r - 2 * ZLattice.coveringRadius (Euclidean.permutohedralLattice d)
            (ConvexBody.closedBall (0 : Euclidean.zeroSumHyperplane d) 1 zero_le_one))) ≤
      volume ((⋃ y : Euclidean.permutohedralLattice d,
        (y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r) := by
  set L := Euclidean.permutohedralLattice d
  set F₀ := ZLattice.voronoiCell L
  set C := ZLattice.coveringRadius L (ConvexBody.closedBall (0 : Euclidean.zeroSumHyperplane d) 1
    zero_le_one)
  set ρ : ENNReal := volume V / volume F₀
  have hF₀_cov : F₀ ⊆ Metric.closedBall 0 C :=
    ZLattice.voronoiCell_subset_closedBall_coveringRadius L
  have hF₀_ne0 : volume F₀ ≠ 0 := (voronoiCell_permutohedral_measure_pos d).ne'
  have hF₀_ne_top : volume F₀ ≠ ⊤ := voronoiCell_permutohedral_measure_ne_top d
  have hρ_mul : ρ * volume F₀ = volume V := ENNReal.div_mul_cancel hF₀_ne0 hF₀_ne_top
  have hterm : ∀ y : L,
      ρ * volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r - 2 * C) ∩
          ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀)) ≤
        volume (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r) := fun y ↦ by
    by_cases hne : (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r - 2 * C) ∩
        ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀)).Nonempty
    · obtain ⟨z, hzr, hzF⟩ := hne
      rw [Metric.mem_closedBall, dist_zero_right] at hzr
      change z ∈ (y : Euclidean.zeroSumHyperplane d) +ᵥ F₀ at hzF
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hzF
      have hzy : ‖z - (y : Euclidean.zeroSumHyperplane d)‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hF₀_cov hzF
      have hsub : (y : Euclidean.zeroSumHyperplane d) +ᵥ V ⊆ Metric.closedBall 0 r := by
        intro w hw
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hw
        have hwy : ‖w - (y : Euclidean.zeroSumHyperplane d)‖ ≤ C := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hF₀_cov (hV_sub hw)
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖w‖ = ‖(w - (y : Euclidean.zeroSumHyperplane d)) -
              (z - (y : Euclidean.zeroSumHyperplane d)) + z‖ := by
              congr 1; abel
          _ ≤ ‖w - (y : Euclidean.zeroSumHyperplane d)‖ +
              ‖z - (y : Euclidean.zeroSumHyperplane d)‖ + ‖z‖ := by
              exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ C + C + (r - 2 * C) := add_le_add (add_le_add hwy hzy) hzr
          _ = r := by ring
      have hinter : ((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r =
          (y : Euclidean.zeroSumHyperplane d) +ᵥ V := Set.inter_eq_left.2 hsub
      rw [hinter, measure_vadd]
      calc ρ * volume (Metric.closedBall 0 (r - 2 * C) ∩
            ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀))
          ≤ ρ * volume ((y : Euclidean.zeroSumHyperplane d) +ᵥ F₀) :=
            mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_right) bot_le
        _ = ρ * volume F₀ := by rw [measure_vadd]
        _ = volume V := hρ_mul
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty, mul_zero]
      exact bot_le
  have hinv : MeasureTheory.VAddInvariantMeasure L (Euclidean.zeroSumHyperplane d) volume :=
    ⟨fun c _ _ ↦ measure_preimage_add volume (c : Euclidean.zeroSumHyperplane d) _⟩
  have hfund := @MeasureTheory.IsAddFundamentalDomain.measure_eq_tsum'
    L (Euclidean.zeroSumHyperplane d) _ _ _ F₀ volume _ hinv _
    (ZLattice.isAddFundamentalDomain_voronoiCell L volume)
    (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d) (r - 2 * C))
  have haedisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun y : L ↦ (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r)) := by
    intro y₁ y₂ hne
    have hdisj := (ZLattice.isAddFundamentalDomain_voronoiCell L volume).aedisjoint hne
    have hsub : ∀ y : L,
        ((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r ⊆ y +ᵥ F₀ :=
      fun y _ hz ↦ Set.vadd_set_mono hV_sub hz.1
    exact hdisj.mono (hsub y₁) (hsub y₂)
  have hmeas : ∀ y : L, NullMeasurableSet
      (((y : Euclidean.zeroSumHyperplane d) +ᵥ V) ∩ Metric.closedBall 0 r) volume := fun y ↦
    ((MeasurableSet.const_vadd hV_meas (y : Euclidean.zeroSumHyperplane d)).inter
      measurableSet_closedBall).nullMeasurableSet
  rw [Set.iUnion_inter, measure_iUnion₀ haedisj hmeas]
  have htsum := tsum_le_tsum hterm
  rw [ENNReal.tsum_mul_left] at htsum
  change ρ * ∑' y : L, volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane d)
    (r - 2 * C) ∩ (y +ᵥ F₀)) ≤ _ at htsum
  rwa [← hfund] at htsum

/-- **Section 4 single-direction asymptotic density**: `prismDirectionUnion n u (Fin.last n)` has
asymptotic Euclidean ball density `√n * volume.real (prismCrossSection n hn u)` in `H_n`. -/
theorem hasAsymptoticBallDensity_prismDirectionUnion_last {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0) :
    HasAsymptoticBallDensity (prismDirectionUnion n u (Fin.last n))
      (Real.sqrt (n : ℝ) * volume.real (prismCrossSection n hn u)) := by
  set V := prismCrossSection n hn u
  set L := Euclidean.permutohedralLattice (n - 1)
  set F₀ := ZLattice.voronoiCell L
  set π := Euclidean.projectAlongShortestVec n (Fin.last n)
  set U : Set (Euclidean.zeroSumHyperplane (n - 1)) :=
    ⋃ y : L, (y : Euclidean.zeroSumHyperplane (n - 1)) +ᵥ V
  have hV_sub : V ⊆ F₀ := by
    rw [show V = prismCrossSection n hn u from rfl, prismCrossSection_def]
    exact Set.inter_subset_right
  have hV_meas : MeasurableSet V := measurableSet_prismCrossSection n hn u
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun y ↦ MeasurableSet.const_vadd hV_meas _
  have hT_eq : prismDirectionUnion n u (Fin.last n) = π ⁻¹' U := by
    rw [prismDirectionUnion_def]
    have h0 := generalizedPrism_last_zero_eq_centralPrism n hn u hdiag hlast_col hlast_row
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, U]
    constructor
    · rintro ⟨a, ha⟩
      rw [generalizedPrism_eq_vadd_zero_offset, h0, centralPrism_def,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, Set.mem_preimage] at ha
      have ha' : π x - π a ∈ V := by rwa [← map_sub]
      have hlat : π a ∈ L := by
        rw [← SetLike.mem_coe, ← projectAlongShortestVec_image_rootLatticeA n (Fin.last n)]
        exact ⟨a, a.2, rfl⟩
      exact ⟨⟨π a, hlat⟩, Set.mem_vadd_set_iff_neg_vadd_mem.2
        (by simpa [vadd_eq_add, neg_add_eq_sub] using ha')⟩
    · rintro ⟨y, hy⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hy
      have hy_img : (y : Euclidean.zeroSumHyperplane (n - 1)) ∈ (L : Set _) := y.2
      rw [← projectAlongShortestVec_image_rootLatticeA n (Fin.last n)] at hy_img
      obtain ⟨a, ha_mem, ha_eq⟩ := hy_img
      refine ⟨⟨a, ha_mem⟩, ?_⟩
      rw [generalizedPrism_eq_vadd_zero_offset, h0, centralPrism_def,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, Set.mem_preimage]
      change π (x - a) ∈ V
      rwa [map_sub, ha_eq]
  set Ψ := orthHyperplaneProdEquiv n
  let Φ : Euclidean.zeroSumHyperplane n → Euclidean.zeroSumHyperplane (n - 1) × ℝ :=
    WithLp.ofLp ∘ Ψ
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (WithLp.volume_preserving_ofLp (Euclidean.zeroSumHyperplane (n - 1)) ℝ).comp
      Ψ.measurePreserving
  have hΦ_ball : ∀ (R : ℝ), 0 ≤ R →
      Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R =
        Φ ⁻¹' {p : Euclidean.zeroSumHyperplane (n - 1) × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ R ^ 2} :=
    fun R hR ↦ by
      ext x
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) hR,
        ← Ψ.norm_map x, WithLp.prod_norm_sq_eq_of_L2]
      simp [Φ]
  have hΦ_T : prismDirectionUnion n u (Fin.last n) = Φ ⁻¹' (U ×ˢ Set.univ) := by
    rw [hT_eq]; ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    change π x ∈ U ↔ (orthHyperplaneProdEquiv n x).fst ∈ U
    rw [orthHyperplaneProdEquiv_apply]
  let B (R : ℝ) : Set (Euclidean.zeroSumHyperplane (n - 1) × ℝ) :=
    {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ R ^ 2}
  have hB_meas : ∀ R : ℝ, MeasurableSet (B R) := fun R ↦
    isClosed_le ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)) continuous_const
      |>.measurableSet
  have hslice_B : ∀ (R : ℝ), 0 ≤ R → ∀ t : ℝ,
      (fun q ↦ (q, t)) ⁻¹' B R =
        if |t| ≤ R then Metric.closedBall 0 (Real.sqrt (R ^ 2 - t ^ 2)) else ∅ :=
    fun R hR t ↦ by
      split_ifs with ht
      · ext q
        have hnonneg : 0 ≤ R ^ 2 - t ^ 2 := by
          have := sq_le_sq₀ (abs_nonneg t) hR |>.2 ht
          rw [sq_abs] at this; linarith
        simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        rw [← sq_le_sq₀ (norm_nonneg q) (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
        constructor <;> intro h <;> linarith
      · ext q
        simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_le]
        have hlt : R < |t| := lt_of_not_ge ht
        have hsq : R ^ 2 < t ^ 2 := by
          have := sq_lt_sq' (by linarith [abs_nonneg t]) hlt
          simpa [sq_abs] using this
        nlinarith [sq_nonneg ‖q‖]
  have hslice_T : ∀ (R : ℝ), 0 ≤ R → ∀ t : ℝ,
      (fun q ↦ (q, t)) ⁻¹' ((U ×ˢ Set.univ) ∩ B R) =
        U ∩ ((fun q ↦ (q, t)) ⁻¹' B R) := fun _ _ _ ↦ by
    ext q; simp
  set C := ZLattice.coveringRadius L
    (ConvexBody.closedBall (0 : Euclidean.zeroSumHyperplane (n - 1)) 1 zero_le_one)
  have hC : 0 ≤ C := ZLattice.coveringRadius_nonneg L _
  set ρ : ENNReal := volume V / volume F₀
  have hρ_ne_top : ρ ≠ ⊤ :=
    ENNReal.div_ne_top (isCompact_prismCrossSection n hn u).measure_lt_top.ne
      (voronoiCell_permutohedral_measure_pos (n - 1)).ne'
  have hvol_upper : ∀ R : ℝ, 0 ≤ R →
      volume (prismDirectionUnion n u (Fin.last n) ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) ≤
        ρ * volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) (R + 2 * C)) :=
    fun R hR ↦ by
      have hRC : 0 ≤ R + 2 * C := by linarith
      have hmeas_int : MeasurableSet ((U ×ˢ Set.univ) ∩ B R) :=
        (hU_meas.prod MeasurableSet.univ).inter (hB_meas R)
      rw [hΦ_T, hΦ_ball R hR, hΦ_ball (R + 2 * C) hRC, ← Set.preimage_inter,
        hΦ_mp.measure_preimage hmeas_int.nullMeasurableSet,
        hΦ_mp.measure_preimage (hB_meas (R + 2 * C)).nullMeasurableSet]
      change (volume.prod volume) ((U ×ˢ Set.univ) ∩ B R) ≤
        ρ * (volume.prod volume) (B (R + 2 * C))
      rw [Measure.prod_apply_symm hmeas_int,
        Measure.prod_apply_symm (hB_meas (R + 2 * C)), ← lintegral_const_mul' ρ _ hρ_ne_top]
      refine lintegral_mono fun t ↦ ?_
      rw [hslice_T R hR t, hslice_B R hR t, hslice_B (R + 2 * C) hRC t]
      split_ifs with ht1 ht2
      · have hrad : Real.sqrt (R ^ 2 - t ^ 2) + 2 * C ≤
            Real.sqrt ((R + 2 * C) ^ 2 - t ^ 2) := by
          refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
          have hnonneg1 : 0 ≤ R ^ 2 - t ^ 2 := by
            have := sq_le_sq₀ (abs_nonneg t) hR |>.2 ht1; rw [sq_abs] at this; linarith
          have hnonneg2 : 0 ≤ (R + 2 * C) ^ 2 - t ^ 2 := by
            have := sq_le_sq₀ (abs_nonneg t) hRC |>.2 ht2; rw [sq_abs] at this; linarith
          rw [add_sq, Real.sq_sqrt hnonneg1, Real.sq_sqrt hnonneg2]
          have hsqrt_le : Real.sqrt (R ^ 2 - t ^ 2) ≤ R := by
            refine (sq_le_sq₀ (Real.sqrt_nonneg _) hR).1 ?_
            rw [Real.sq_sqrt hnonneg1]; nlinarith [sq_nonneg t]
          nlinarith
        exact (measure_permutohedral_vadd_union_inter_closedBall_le (n - 1) V hV_sub
          (Real.sqrt (R ^ 2 - t ^ 2))).trans
          (mul_le_mul_of_nonneg_left (measure_mono (Metric.closedBall_subset_closedBall hrad))
            bot_le)
      · exact False.elim (ht2 (ht1.trans (by linarith)))
      · simp
      · simp
  have hvol_lower : ∀ R : ℝ, 2 * C ≤ R →
      ρ * volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) (R - 2 * C)) ≤
        volume (prismDirectionUnion n u (Fin.last n) ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) :=
    fun R hR ↦ by
      have hRC : 0 ≤ R - 2 * C := by linarith
      have hR0 : 0 ≤ R := by linarith
      have hmeas_int : MeasurableSet ((U ×ˢ Set.univ) ∩ B R) :=
        (hU_meas.prod MeasurableSet.univ).inter (hB_meas R)
      rw [hΦ_T, hΦ_ball R hR0, hΦ_ball (R - 2 * C) hRC, ← Set.preimage_inter,
        hΦ_mp.measure_preimage hmeas_int.nullMeasurableSet,
        hΦ_mp.measure_preimage (hB_meas (R - 2 * C)).nullMeasurableSet]
      change ρ * (volume.prod volume) (B (R - 2 * C)) ≤
        (volume.prod volume) ((U ×ˢ Set.univ) ∩ B R)
      rw [Measure.prod_apply_symm hmeas_int,
        Measure.prod_apply_symm (hB_meas (R - 2 * C)), ← lintegral_const_mul' ρ _ hρ_ne_top]
      refine lintegral_mono fun t ↦ ?_
      rw [hslice_T R hR0 t, hslice_B R hR0 t, hslice_B (R - 2 * C) hRC t]
      split_ifs with ht2 ht1
      · have hrad : Real.sqrt ((R - 2 * C) ^ 2 - t ^ 2) + 2 * C ≤
            Real.sqrt (R ^ 2 - t ^ 2) := by
          refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
          have hnonneg2 : 0 ≤ (R - 2 * C) ^ 2 - t ^ 2 := by
            have := sq_le_sq₀ (abs_nonneg t) hRC |>.2 ht2; rw [sq_abs] at this; linarith
          have hnonneg1 : 0 ≤ R ^ 2 - t ^ 2 := by
            have := sq_le_sq₀ (abs_nonneg t) hR0 |>.2 ht1; rw [sq_abs] at this; linarith
          rw [add_sq, Real.sq_sqrt hnonneg2, Real.sq_sqrt hnonneg1]
          have hsqrt_le : Real.sqrt ((R - 2 * C) ^ 2 - t ^ 2) ≤ R - 2 * C := by
            refine (sq_le_sq₀ (Real.sqrt_nonneg _) hRC).1 ?_
            rw [Real.sq_sqrt hnonneg2]; nlinarith [sq_nonneg t]
          nlinarith
        exact (mul_le_mul_of_nonneg_left
          (measure_mono (Metric.closedBall_subset_closedBall (by linarith))) bot_le).trans
          (le_measure_permutohedral_vadd_union_inter_closedBall (n - 1) V hV_sub hV_meas
            (Real.sqrt (R ^ 2 - t ^ 2)))
      · exact False.elim (ht1 (ht2.trans (by linarith)))
      · simp
      · simp
  have hρ_real : ρ.toReal = Real.sqrt (n : ℝ) * volume.real V := by
    rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
      volume_voronoiCell_permutohedralLattice_sub_one n, div_div_eq_mul_div, div_one, mul_comm]
  have hbound_fin : ∀ R : ℝ, 0 ≤ R →
      volume (prismDirectionUnion n u (Fin.last n) ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) ≠ ⊤ := fun R _ ↦
    ((isCompact_closedBall (0 : Euclidean.zeroSumHyperplane n) R).measure_lt_top.trans_le'
      (measure_mono Set.inter_subset_right)).ne
  have hball_one_pos : 0 < volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1) :=
    closedBall_one_measureReal_pos
  have hupper_tendsto : Filter.Tendsto (fun R : ℝ ↦
      ((R + 2 * C) / R) ^ n * (Real.sqrt (n : ℝ) * volume.real V)) Filter.atTop
      (nhds (Real.sqrt (n : ℝ) * volume.real V)) := by
    simpa using (tendsto_add_div_pow_atTop (2 * C) n).mul_const
      (Real.sqrt (n : ℝ) * volume.real V)
  have hlower_tendsto : Filter.Tendsto (fun R : ℝ ↦
      ((R - 2 * C) / R) ^ n * (Real.sqrt (n : ℝ) * volume.real V)) Filter.atTop
      (nhds (Real.sqrt (n : ℝ) * volume.real V)) := by
    simpa [sub_eq_add_neg] using (tendsto_add_div_pow_atTop (-(2 * C)) n).mul_const
      (Real.sqrt (n : ℝ) * volume.real V)
  rw [hasAsymptoticBallDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * C))] with R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2C : 2 * C ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := by linarith
    have hRC0 : 0 ≤ R - 2 * C := by linarith
    have hlow := ENNReal.toReal_mono (hbound_fin R hR0.le) (hvol_lower R hR2C)
    rw [ENNReal.toReal_mul, hρ_real, ← measureReal_def, ← measureReal_def,
      Measure.addHaar_real_closedBall' volume (0 : Euclidean.zeroSumHyperplane n) hRC0,
      Euclidean.finrank_zeroSumHyperplane] at hlow
    rw [Measure.addHaar_real_closedBall' volume (0 : Euclidean.zeroSumHyperplane n) hR0.le,
      Euclidean.finrank_zeroSumHyperplane]
    have hball_pos : 0 < R ^ n *
        volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1) :=
      mul_pos (pow_pos hR0 n) hball_one_pos
    rw [le_div_iff₀ hball_pos]
    calc ((R - 2 * C) / R) ^ n * (Real.sqrt (n : ℝ) * volume.real V) *
          (R ^ n * volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1))
        = Real.sqrt (n : ℝ) * volume.real V *
            ((R - 2 * C) ^ n *
              volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1)) := by
          have hRn : R ^ n ≠ 0 := (pow_pos hR0 n).ne'
          rw [div_pow]; field_simp
      _ ≤ volume.real (prismDirectionUnion n u (Fin.last n) ∩
            Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) := hlow
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := by linarith
    have hRC0 : 0 ≤ R + 2 * C := by linarith
    have hmul_ne_top :
        ρ * volume (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) (R + 2 * C)) ≠ ⊤ :=
      ENNReal.mul_ne_top hρ_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    have hup := ENNReal.toReal_mono hmul_ne_top (hvol_upper R hR0.le)
    rw [ENNReal.toReal_mul, hρ_real, ← measureReal_def, ← measureReal_def,
      Measure.addHaar_real_closedBall' volume (0 : Euclidean.zeroSumHyperplane n) hRC0,
      Euclidean.finrank_zeroSumHyperplane] at hup
    rw [Measure.addHaar_real_closedBall' volume (0 : Euclidean.zeroSumHyperplane n) hR0.le,
      Euclidean.finrank_zeroSumHyperplane]
    have hball_pos : 0 < R ^ n *
        volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1) :=
      mul_pos (pow_pos hR0 n) hball_one_pos
    rw [div_le_iff₀ hball_pos]
    calc volume.real (prismDirectionUnion n u (Fin.last n) ∩
            Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R)
        ≤ Real.sqrt (n : ℝ) * volume.real V *
            ((R + 2 * C) ^ n *
              volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1)) := hup
      _ = ((R + 2 * C) / R) ^ n * (Real.sqrt (n : ℝ) * volume.real V) *
            (R ^ n * volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) 1)) := by
          have hRn : R ^ n ≠ 0 := (pow_pos hR0 n).ne'
          rw [div_pow]; field_simp

/-- Isometry invariance of `HasAsymptoticBallDensity` on any finite-dimensional real inner product
space. -/
theorem hasAsymptoticBallDensity_of_isometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {δ : ℝ} (Φ : E ≃ᵢ E) (hS : HasAsymptoticBallDensity S δ) :
    HasAsymptoticBallDensity (Φ '' S) δ := by
  let c : ℝ := dist (Φ 0) 0
  have hΦ_mp : MeasurePreserving Φ volume volume := Φ.toRealAffineIsometryEquiv.measurePreserving
  have hΦ_emb : MeasurableEmbedding Φ := Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hvol_eq : ∀ R : ℝ,
      volume ((Φ '' S) ∩ Metric.closedBall 0 R) =
        volume (S ∩ Φ ⁻¹' Metric.closedBall (0 : E) R) := fun R ↦ by
    have hpre : Φ ⁻¹' ((Φ '' S) ∩ Metric.closedBall 0 R) = S ∩ Φ ⁻¹' Metric.closedBall 0 R := by
      ext x; simp [Φ.injective.mem_set_image]
    rw [← hpre, hΦ_mp.measure_preimage_emb hΦ_emb]
  have hball_sub_upper : ∀ R : ℝ, Φ ⁻¹' Metric.closedBall (0 : E) R ⊆ Metric.closedBall 0 (R + c) :=
    fun R x hx ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall] at hx
      rw [Metric.mem_closedBall]
      have htri : dist x 0 ≤ dist (Φ x) 0 + dist 0 (Φ 0) := by
        simpa [Φ.dist_eq x 0] using dist_triangle (Φ x) 0 (Φ 0)
      have hcomm : dist 0 (Φ 0) = c := dist_comm 0 (Φ 0)
      linarith
  have hball_sub_lower : ∀ R : ℝ, Metric.closedBall (0 : E) (R - c) ⊆ Φ ⁻¹' Metric.closedBall 0 R :=
    fun R x hx ↦ by
      rw [Metric.mem_closedBall] at hx
      rw [Set.mem_preimage, Metric.mem_closedBall]
      have htri : dist (Φ x) 0 ≤ dist x 0 + c := by
        simpa [Φ.dist_eq x 0, c] using dist_triangle (Φ x) (Φ 0) 0
      linarith
  let d : ℕ := Module.finrank ℝ E
  have hball_one_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    closedBall_one_measureReal_pos
  have hS_lim : Filter.Tendsto (fun R : ℝ ↦
      volume.real (S ∩ Metric.closedBall (0 : E) R) / volume.real (Metric.closedBall (0 : E) R))
      Filter.atTop (nhds δ) := (hasAsymptoticBallDensity_iff.1 hS)
  have hupper_tendsto : Filter.Tendsto (fun R : ℝ ↦
      (volume.real (S ∩ Metric.closedBall (0 : E) (R + c)) /
        volume.real (Metric.closedBall (0 : E) (R + c))) * ((R + c) / R) ^ d)
      Filter.atTop (nhds δ) := by
    have hcomp : Filter.Tendsto (fun R : ℝ ↦
        volume.real (S ∩ Metric.closedBall (0 : E) (R + c)) /
          volume.real (Metric.closedBall (0 : E) (R + c))) Filter.atTop (nhds δ) :=
      hS_lim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop c Filter.tendsto_id)
    simpa using hcomp.mul (tendsto_add_div_pow_atTop c d)
  have hlower_tendsto : Filter.Tendsto (fun R : ℝ ↦
      (volume.real (S ∩ Metric.closedBall (0 : E) (R - c)) /
        volume.real (Metric.closedBall (0 : E) (R - c))) * ((R - c) / R) ^ d)
      Filter.atTop (nhds δ) := by
    have hcomp : Filter.Tendsto (fun R : ℝ ↦
        volume.real (S ∩ Metric.closedBall (0 : E) (R - c)) /
          volume.real (Metric.closedBall (0 : E) (R - c))) Filter.atTop (nhds δ) :=
      hS_lim.comp (by
        simpa [sub_eq_add_neg] using
          Filter.tendsto_atTop_add_const_right Filter.atTop (-c) Filter.tendsto_id)
    simpa [sub_eq_add_neg] using hcomp.mul (tendsto_add_div_pow_atTop (-c) d)
  rw [hasAsymptoticBallDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (c + 1))] with R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hRc1 : c + 1 ≤ R := (le_max_right _ _).trans hR
    have hR0 : 0 < R := by linarith
    have hRc0 : 0 < R - c := by linarith
    have hmeas_le : volume.real (S ∩ Metric.closedBall (0 : E) (R - c)) ≤
        volume.real ((Φ '' S) ∩ Metric.closedBall (0 : E) R) := by
      rw [measureReal_def, measureReal_def, hvol_eq R]
      exact ENNReal.toReal_mono ((isCompact_closedBall (0 : E) (R + c)).measure_lt_top.trans_le'
        (measure_mono (Set.inter_subset_right.trans (hball_sub_upper R)))).ne
        (measure_mono (Set.inter_subset_inter_right S (hball_sub_lower R)))
    have hdiv_eq :
        (volume.real (S ∩ Metric.closedBall (0 : E) (R - c)) /
          volume.real (Metric.closedBall (0 : E) (R - c))) * ((R - c) / R) ^ d =
        volume.real (S ∩ Metric.closedBall (0 : E) (R - c)) /
          volume.real (Metric.closedBall (0 : E) R) := by
      rw [Measure.addHaar_real_closedBall' volume (0 : E) hRc0.le,
        Measure.addHaar_real_closedBall' volume (0 : E) hR0.le]
      change (_ / ((R - c) ^ d * _)) * ((R - c) / R) ^ d = _ / (R ^ d * _)
      have h1 : (R - c) ^ d ≠ 0 := (pow_pos hRc0 d).ne'
      have h2 : R ^ d ≠ 0 := (pow_pos hR0 d).ne'
      have h3 : volume.real (Metric.closedBall (0 : E) 1) ≠ 0 := hball_one_pos.ne'
      rw [div_pow]; field_simp
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hmeas_le measureReal_nonneg
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := by linarith
    have hc : 0 ≤ c := dist_nonneg
    have hRc0 : 0 < R + c := by linarith
    have hmeas_le : volume.real ((Φ '' S) ∩ Metric.closedBall (0 : E) R) ≤
        volume.real (S ∩ Metric.closedBall (0 : E) (R + c)) := by
      rw [measureReal_def, measureReal_def, hvol_eq R]
      exact ENNReal.toReal_mono ((isCompact_closedBall (0 : E) (R + c)).measure_lt_top.trans_le'
        (measure_mono Set.inter_subset_right)).ne
        (measure_mono (Set.inter_subset_inter_right S (hball_sub_upper R)))
    have hdiv_eq :
        (volume.real (S ∩ Metric.closedBall (0 : E) (R + c)) /
          volume.real (Metric.closedBall (0 : E) (R + c))) * ((R + c) / R) ^ d =
        volume.real (S ∩ Metric.closedBall (0 : E) (R + c)) /
          volume.real (Metric.closedBall (0 : E) R) := by
      rw [Measure.addHaar_real_closedBall' volume (0 : E) hRc0.le,
        Measure.addHaar_real_closedBall' volume (0 : E) hR0.le]
      change (_ / ((R + c) ^ d * _)) * ((R + c) / R) ^ d = _ / (R ^ d * _)
      have h1 : (R + c) ^ d ≠ 0 := (pow_pos hRc0 d).ne'
      have h2 : R ^ d ≠ 0 := (pow_pos hR0 d).ne'
      have h3 : volume.real (Metric.closedBall (0 : E) 1) ≠ 0 := hball_one_pos.ne'
      rw [div_pow]; field_simp
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hmeas_le measureReal_nonneg

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun R ↦ ∑ i ∈ s, f i R) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Corollary 4.1.1 (full arrangement density)**: if the `(n + 1)` direction unions are pairwise
almost-everywhere disjoint and congruent by Euclidean isometries to `prismDirectionUnion n u
(Fin.last n)`, then `prismArrangement n u` has asymptotic ball coverage density
`(n + 1) * √n * volume.real (prismCrossSection n hn u)`. -/
theorem hasAsymptoticBallDensity_prismArrangement_of_isometric_directions
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0)
    (hpos : ∀ {i j : Fin (n + 1)} (hij : i ≠ j), 0 < skewLineMinDist n hn u i j hij)
    (hiso : ∀ i : Fin (n + 1),
      ∃ Φ : Euclidean.zeroSumHyperplane n ≃ᵢ Euclidean.zeroSumHyperplane n,
        Φ '' prismDirectionUnion n u (Fin.last n) = prismDirectionUnion n u i) :
    HasAsymptoticBallDensity (prismArrangement n u)
      (((n : ℝ) + 1) * Real.sqrt (n : ℝ) * volume.real (prismCrossSection n hn u)) := by
  have hpair := pairwise_aedisjoint_prismDirectionUnion hn u hpos
  have hdir_last := hasAsymptoticBallDensity_prismDirectionUnion_last hn u hdiag hlast_col hlast_row
  have hdir : ∀ i : Fin (n + 1), HasAsymptoticBallDensity (prismDirectionUnion n u i)
      (Real.sqrt (n : ℝ) * volume.real (prismCrossSection n hn u)) := fun i ↦ by
    obtain ⟨Φ, hΦ⟩ := hiso i
    exact hΦ ▸ hasAsymptoticBallDensity_of_isometryEquiv Φ hdir_last
  have hmeas_dir : ∀ i : Fin (n + 1), MeasurableSet (prismDirectionUnion n u i) := fun i ↦ by
    rw [prismDirectionUnion_def]
    exact MeasurableSet.iUnion fun a ↦ measurableSet_generalizedPrism n u i a
  have hsum_ratio : Filter.Tendsto (fun R : ℝ ↦ ∑ i : Fin (n + 1),
      volume.real (prismDirectionUnion n u i ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) /
        volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R))
      Filter.atTop
      (nhds (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) * volume.real (prismCrossSection n hn u)))) := by
    have hs := tendsto_finset_sum_nhds (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦
      (hasAsymptoticBallDensity_iff.1 (hdir i))
    simpa [Finset.sum_const, nsmul_eq_mul] using hs
  rw [hasAsymptoticBallDensity_iff]
  have hcongr : ∀ R : ℝ,
      volume.real (prismArrangement n u ∩ Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) /
        volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) =
      ∑ i : Fin (n + 1),
        volume.real (prismDirectionUnion n u i ∩
          Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) /
        volume.real (Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) := fun R ↦ by
    rw [← Finset.sum_div]
    congr 1
    have hset : prismArrangement n u ∩ Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R =
        ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          (prismDirectionUnion n u i ∩
            Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) := by
      rw [prismArrangement_def, Set.iUnion_inter]
      simp
    have haedisj : (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).Pairwise
        (Function.onFun (AEDisjoint volume) fun i ↦
          prismDirectionUnion n u i ∩
            Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R) :=
      fun i _ j _ hij ↦ by
        dsimp only [Function.onFun]
        exact (hpair hij).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_ball : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), NullMeasurableSet
        (prismDirectionUnion n u i ∩ Metric.closedBall (0 : Euclidean.zeroSumHyperplane n) R)
        volume :=
      fun i _ ↦ ((hmeas_dir i).inter measurableSet_closedBall).nullMeasurableSet
    rw [measureReal_def, hset, measure_biUnion_finset₀ haedisj hmeas_ball,
      ENNReal.toReal_sum fun i _ ↦
        ((isCompact_closedBall (0 : Euclidean.zeroSumHyperplane n) R).measure_lt_top.trans_le'
          (measure_mono Set.inter_subset_right)).ne]
    rfl
  simp_rw [hcongr]
  simpa [mul_assoc] using hsum_ratio

/-- Asymptotic Euclidean ball coverage density `(n + 1) √n λ(V)` for the prime-power arrangement
when `3 ≤ |F|`. -/
theorem hasAsymptoticBallDensity_prismArrangement_primePower
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h3 : 3 ≤ Fintype.card F) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) :
    HasAsymptoticBallDensity
      (prismArrangement (Fintype.card F) (primePowerAnchor a α hα))
      (((Fintype.card F : ℝ) + 1) * Real.sqrt (Fintype.card F) *
        volume.real (prismCrossSection (Fintype.card F) Fintype.one_lt_card
          (primePowerAnchor a α hα))) :=
  hasAsymptoticBallDensity_prismArrangement_of_isometric_directions Fintype.one_lt_card
    (primePowerAnchor a α hα) (primePowerAnchor_diag_eq_zero a α hα)
    (coe_primePowerAnchor_last_right a α hα) (primePowerAnchor_last_eq_zero a α hα)
    (fun hij ↦ primePowerAnchor_skewLineMinDist_pos h3 a α hα hij)
    (exists_isometryEquiv_prismDirectionUnion_primePower a α hα)

private lemma hasAsymptoticBallDensity_prismArrangement_congr {n m : ℕ}
    (instN : NeZero n) (instM : NeZero m) (hnm : n = m)
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {v : Fin (m + 1) → Euclidean.zeroSumHyperplane m}
    (huv : ∀ i j, (u i : EuclideanSpace ℝ (Fin (n + 1))) j =
      (v (i.cast (congrArg (· + 1) hnm)) : EuclideanSpace ℝ (Fin (m + 1)))
        (j.cast (congrArg (· + 1) hnm)))
    {δ : ℝ} (h : @HasAsymptoticBallDensity (Euclidean.zeroSumHyperplane n) _ _ _ _ _
      (@prismArrangement n instN u) δ) :
    @HasAsymptoticBallDensity (Euclidean.zeroSumHyperplane m) _ _ _ _ _
      (@prismArrangement m instM v) δ := by
  subst hnm
  rcases Subsingleton.elim instN instM with rfl
  have heq : u = v := by ext i j; exact huv i j
  rwa [← heq]

/-- The `3`-dimensional hexastix arrangement covers asymptotic ball proportion `3 / 4` of `H_3`. -/
theorem hasAsymptoticBallDensity_hexastix :
    HasAsymptoticBallDensity (prismArrangement 3 hexastixAnchor) (3 / 4) := by
  have h := hasAsymptoticBallDensity_prismArrangement_primePower (F := ZMod 3)
    (by decide) finEquivZMod3 zmodThreePrimitiveRoot zmodThreePrimitiveRoot_zpowers
  rw [primePowerAnchor_zmodThree_eq_hexastixAnchor] at h
  have h' := hasAsymptoticBallDensity_prismArrangement_congr
    (@instNeZeroCardFiniteField (ZMod 3) _ _) inferInstance (ZMod.card 3)
    (fun _ _ ↦ rfl) h
  have hdens :
      ((Fintype.card (ZMod 3) : ℝ) + 1) * Real.sqrt (Fintype.card (ZMod 3)) *
        volume.real (prismCrossSection (Fintype.card (ZMod 3)) Fintype.one_lt_card
          hexastixAnchor) = 3 / 4 := by
    change ((3 : ℝ) + 1) * Real.sqrt 3 *
      volume.real (prismCrossSection 3 (by decide) hexastixAnchor) = 3 / 4
    exact coverageFormula_hexastix
  rwa [hdens] at h'

/-- For every finite field `F` of cardinality `4`, the generalized prism arrangement for
`fourDimAnchor hF a α hα` covers asymptotic ball proportion `20 / 27` of `H_4`. -/
theorem hasAsymptoticBallDensity_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 4) (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) :
    HasAsymptoticBallDensity (prismArrangement 4 (fourDimAnchor hF a α hα)) (20 / 27) := by
  have h := hasAsymptoticBallDensity_prismArrangement_primePower
    (by rw [hF]; decide) a α hα
  have h' := hasAsymptoticBallDensity_prismArrangement_congr
    (@instNeZeroCardFiniteField F _ _) inferInstance hF (v := fourDimAnchor hF a α hα)
    (fun i j ↦ by simp [coe_primePowerAnchor_apply]) h
  have hvol :
      ((Fintype.card F : ℝ) + 1) * Real.sqrt (Fintype.card F) *
        volume.real (prismCrossSection (Fintype.card F) Fintype.one_lt_card
          (primePowerAnchor a α hα)) = 20 / 27 :=
    coverageFormula_primePowerAnchor_of_card_four hF Fintype.one_lt_card a α hα
  rwa [hvol] at h'

/-- The concrete `4`-dimensional arrangement for `galoisFourAnchor` over `GaloisField 2 2` covers
asymptotic ball proportion `20 / 27` of `H_4`. -/
theorem hasAsymptoticBallDensity_galoisFourAnchor :
    HasAsymptoticBallDensity (prismArrangement 4 galoisFourAnchor) (20 / 27) := by
  obtain ⟨inst, dec, hF, a, α, hα, heq⟩ := galoisFourAnchor_def
  rw [heq]
  exact @hasAsymptoticBallDensity_four _ _ inst dec hF a α hα

end AsymptoticDensity

end Papers.arxiv_2408_07112

end
