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
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.HexastixExample
public import Papers.arxiv_2408_07112.LineArrangement
public import Papers.arxiv_2408_07112.PrimePowerFamily
public import Papers.arxiv_2408_07112.PrismDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Generalized Prisms, Projective Line Symmetry, and Permutohedral Voronoi Volume

Formalization of the nearest-point projection identity, the projective $\mathrm{PGL}_2(F)$
congruence symmetry across all $n + 1$ line directions, and the Voronoi cell volume of $A^*_{n-1}$
from Section 4 ("Generalized prisms") of Jan Kristian Haugland, *"A generalization of the hexastix
arrangement to higher dimensions"*, `arXiv:2408.07112v1`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_07112.prismProjectedCompetitors_last_zero_eq`,
  `Papers.arxiv_2408_07112.generalizedPrism_last_zero_eq_centralPrism`,
  `Papers.arxiv_2408_07112.image_projectAlongShortestVec_generalizedPrism_last_zero`
* `Papers.arxiv_2408_07112.primePowerDirectionInvolution`,
  `Papers.arxiv_2408_07112.primePowerDirectionIsometry`,
  `Papers.arxiv_2408_07112.image_primePowerDirectionIsometry_lineFamily`
* `Papers.arxiv_2408_07112.volume_voronoiCell_permutohedralLattice_sub_one`,
  `Papers.arxiv_2408_07112.volume_scaled_voronoiCell_permutohedralLattice_rpow`,
  `Papers.arxiv_2408_07112.meanCenterProj_image_stdEuclideanLattice`,
  `Papers.arxiv_2408_07112.volume_voronoiCell_stdEuclideanLattice`,
  `Papers.arxiv_2408_07112.dist_consecutive_meanCenterProj_fiber`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 4 ("Generalized
  prisms"): nearest-point projection identity, $\mathrm{PGL}_2(F)$ direction symmetry, and Lemma
  4.1 (Voronoi cell $(n - 1)$-volume $1 / \sqrt{n}$, scaled Voronoi volume, and $\mathbb{Z}^n$
  projection fiber spacing).
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-- Scoped `NeZero` instance for the cardinality of a finite field. -/
scoped instance instNeZeroCardFiniteField {F : Type*} [Field F] [Fintype F] :
    NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩

/-! ### 1. Nearest-point projection identity -/

section NearestPointProjection

/-- The last coordinate of every `hexastixAnchor` vector vanishes. -/
theorem coe_hexastixAnchor_last_right (i : Fin 4) :
    (hexastixAnchor i : EuclideanSpace ℝ (Fin 4)) (Fin.last 3) = 0 := by
  change (hexastixAnchor i : EuclideanSpace ℝ (Fin 4)) 3 = 0; fin_cases i <;> simp
/-- `hexastixAnchor (Fin.last 3)` equals zero. -/
@[simp, grind =] theorem hexastixAnchor_last_eq_zero : hexastixAnchor (Fin.last 3) = 0 :=
  hexastixAnchor_three_eq_zero
private lemma doubleDeleteEmb_castSucc_last_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (r : Fin (n - 2 + 1)) :
    doubleDeleteEmb n hn i.castSucc (Fin.last n) (Fin.ne_of_lt (Fin.castSucc_lt_last i)) r =
      (((i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm).succAbove
        (r.cast (by omega : n - 2 + 1 = n - 1))).cast
        (Nat.sub_add_cancel (by omega : 1 ≤ n))).castSucc := by
  let hij := Fin.ne_of_lt (Fin.castSucc_lt_last i)
  let h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  let h2 : n - 2 + 1 = n - 1 := by omega
  let i' : Fin (n - 1 + 1) := i.cast h1.symm
  let g : Fin (n - 2 + 1) → Fin (n + 1) := fun s ↦ ((i'.succAbove (s.cast h2)).cast h1).castSucc
  have hg_mono : StrictMono g := fun _ _ hs ↦ i'.strictMono_succAbove (Fin.mk_lt_mk.2 hs)
  have hg_mem : ∀ s, g s ∈ (Finset.univ.erase i.castSucc).erase (Fin.last n) := fun s ↦ by
    refine Finset.mem_erase.2 ⟨Fin.castSucc_ne_last _, Finset.mem_erase.2 ⟨fun heq ↦ ?_,
      Finset.mem_univ _⟩⟩
    exact Fin.succAbove_ne i' (s.cast h2) (Fin.ext (congrArg Fin.val heq :))
  exact (congrFun (doubleDeleteEmb_def n hn i.castSucc (Fin.last n) hij ▸
    Finset.orderEmbOfFin_unique (card_erase_erase_eq hn hij) hg_mem hg_mono) r).symm
private lemma doubleDeleteProj_shortestVec_eq_zero {n : ℕ} (hn : 2 ≤ n) {i j k : Fin (n + 1)}
    (hij : i ≠ j) (hk : k = i ∨ k = j) : doubleDeleteProj n hn i j hij
      (Euclidean.permutohedralLatticeShortestVec n k : _) = 0 := by
  have : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  ext r; rw [coe_doubleDeleteProj_apply, ZeroMemClass.coe_zero, PiLp.zero_apply]
  rcases hk with rfl | rfl <;>
    simp only [Euclidean.coe_permutohedralLatticeShortestVec_apply,
      doubleDeleteEmb_ne_left hn hij, doubleDeleteEmb_ne_right hn hij,
      hij, hij.symm, ↓reduceIte] <;> field_simp <;> ring
/-- Under the zero conditions on `u`, `prismProjectedCompetitors n u (Fin.last n) 0` equals
`(A*_{n-1} \ {0}) ∪ skewCompetitorUnion n hn u`. -/
theorem prismProjectedCompetitors_last_zero_eq (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0) :
    prismProjectedCompetitors n u (Fin.last n) 0 =
      ((Euclidean.permutohedralLattice (n - 1) : Set (Euclidean.zeroSumHyperplane (n - 1))) \
        {0}) ∪ skewCompetitorUnion n hn u := by
  let h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  let h2 : n - 2 + 1 = n - 1 := by omega
  ext y; rw [mem_prismProjectedCompetitors_iff, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff, SetLike.mem_coe, mem_skewCompetitorUnion_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨j, hj_ne, b, p, q, hp, hq, hmin, rfl⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj_ne
    let hij := Fin.ne_of_lt (Fin.castSucc_lt_last i)
    obtain ⟨hpi_zero, hplast_zero⟩ := (prismLine_skew_min_iff n (u i.castSucc) (u (Fin.last n))
      i.castSucc (Fin.last n) b 0 hp hq).1 hmin
    have hcoord_proj : ∀ k : Fin (n - 1 + 1),
        (Euclidean.projectAlongShortestVec n (Fin.last n) (p - q) : EuclideanSpace ℝ _) k =
          ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ _)
            ((k.cast h1).castSucc) := fun k ↦ by
      rw [coe_projectAlongShortestVec_of_coord_zero n (p - q) (Fin.last n) hplast_zero k,
        Euclidean.deleteCoord_apply, Fin.succAbove_last_apply]
    refine ⟨i, mem_skewCompetitorSlice_iff_coords.2 ⟨by rw [hcoord_proj]; simpa using hpi_zero,
      doubleDeleteProj n hn i.castSucc (Fin.last n) hij b,
      doubleDeleteProj_mem_permutohedralLattice n hn i.castSucc (Fin.last n) hij b.2, fun r ↦ ?_⟩⟩
    rw [Euclidean.deleteCoord_apply, hcoord_proj, ← doubleDeleteEmb_castSucc_last_eq hn i r]
    have hpq_dd : ((p - q : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1)))
        (doubleDeleteEmb n hn i.castSucc (Fin.last n) hij r) =
        (doubleDeleteProj n hn i.castSucc (Fin.last n) hij (p - q) : EuclideanSpace ℝ _) r := by
      rw [coe_doubleDeleteProj_apply, hpi_zero, hplast_zero, add_zero, zero_div, add_zero]
    obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hp; obtain ⟨s, rfl⟩ := mem_prismLine_iff.1 hq
    rw [hpq_dd, hlast_row, ZeroMemClass.coe_zero, zero_add, zero_add, map_sub, map_add, map_add,
      map_smul, map_smul, doubleDeleteProj_shortestVec_eq_zero hn hij (Or.inl rfl),
      doubleDeleteProj_shortestVec_eq_zero hn hij (Or.inr rfl), smul_zero, smul_zero, add_zero,
      sub_zero, Submodule.coe_add, PiLp.add_apply,
      coe_doubleDeleteProj_eq_doubleDelete_of_coords_zero n hn i.castSucc (Fin.last n) hij
        (u i.castSucc) (hdiag i.castSucc) (hlast_col i.castSucc)]; ring
  · rintro ⟨i, hy⟩
    let hij := Fin.ne_of_lt (Fin.castSucc_lt_last i)
    obtain ⟨hy_i, P, hP, hy_coords⟩ := mem_skewCompetitorSlice_iff_coords.1 hy
    obtain ⟨b, hb⟩ := exists_rootLatticeA_doubleDeleteProj_eq n hn i.castSucc (Fin.last n) hij hP
    obtain ⟨p, hp0, q, hq0, -, hpq_emb, hmin0⟩ :=
      prismLine_pair_min_dist n hn (u i.castSucc + b) 0 i.castSucc (Fin.last n) hij
    have hp : p ∈ prismLine n (u i.castSucc) i.castSucc b := by rwa [prismLine_eq_zero_offset]
    have hq : q ∈ prismLine n (u (Fin.last n)) (Fin.last n) 0 := by
      rwa [hlast_row, prismLine_eq_zero_offset, ZeroMemClass.coe_zero, add_zero]
    have hmin : ∀ p' ∈ prismLine n (u i.castSucc) i.castSucc b,
        ∀ q' ∈ prismLine n (u (Fin.last n)) (Fin.last n) 0, ‖p - q‖ ≤ ‖p' - q'‖ :=
      fun p' hp' q' hq' ↦ hmin0 p' (prismLine_eq_zero_offset _ _ _ _ ▸ hp') q'
        (by rwa [hlast_row, prismLine_eq_zero_offset, ZeroMemClass.coe_zero, add_zero] at hq')
    obtain ⟨hpi_zero, hplast_zero⟩ := (prismLine_skew_min_iff n (u i.castSucc) (u (Fin.last n))
      i.castSucc (Fin.last n) b 0 hp hq).1 hmin
    refine ⟨i.castSucc, hij, b, p, q, hp, hq, hmin, ?_⟩; ext k
    rw [coe_projectAlongShortestVec_of_coord_zero n (p - q) (Fin.last n) hplast_zero k,
      Euclidean.deleteCoord_apply, Fin.succAbove_last_apply]
    let i' : Fin (n - 1 + 1) := i.cast h1.symm
    by_cases hki : k = i'
    · subst hki; rw [hy_i, show (Fin.cast h1 i').castSucc = i.castSucc by ext; rfl, hpi_zero]
    · obtain ⟨s, hs⟩ : ∃ s : Fin (n - 1), i'.succAbove s = k := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact ⟨⟨k.val, by have := i'.isLt; omega⟩,
            Fin.succAbove_of_castSucc_lt i' _ (Fin.mk_lt_mk.2 hlt)⟩
        · refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
          rw [Fin.succAbove_of_le_castSucc i' _
            (Fin.mk_le_mk.2 (by change i'.val ≤ k.val - 1; omega))]
          ext; change k.val - 1 + 1 = k.val; omega
      let r : Fin (n - 2 + 1) := s.cast h2.symm
      have hy_r := hy_coords r; rw [Euclidean.deleteCoord_apply] at hy_r
      rw [← show i'.succAbove (r.cast h2) = k by simpa [r] using hs, hy_r,
        ← doubleDeleteEmb_castSucc_last_eq hn i r, hpq_emb r, sub_zero, map_add, hb,
        Submodule.coe_add, PiLp.add_apply, coe_doubleDeleteProj_eq_doubleDelete_of_coords_zero
          n hn i.castSucc (Fin.last n) hij (u i.castSucc) (hdiag i.castSucc)
          (hlast_col i.castSucc)]; ring
/-- Under the zero conditions on `u`, `generalizedPrism n u (Fin.last n) 0` coincides with
`centralPrism n hn u`. -/
theorem generalizedPrism_last_zero_eq_centralPrism (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0) :
    generalizedPrism n u (Fin.last n) 0 = centralPrism n hn u := by
  ext x; rw [mem_generalizedPrism_iff, prismProjectedCompetitors_last_zero_eq n hn u hdiag
    hlast_col hlast_row, hlast_row, ZeroMemClass.coe_zero, add_zero, sub_zero,
    mem_centralPrism_iff, show @Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n) =
      Euclidean.projectAlongShortestVec n (Fin.last n) from rfl,
    mem_prismCrossSection_iff, mem_unclippedPrismCrossSection_iff, ZLattice.mem_voronoiCell_iff]
  refine ⟨fun hx ↦ ⟨fun y hy ↦ hx y (Or.inr hy), fun y hy ↦ ?_⟩,
    fun ⟨hskew, hlat⟩ y hy ↦ hy.elim (fun h ↦ hlat y h.1) (hskew y)⟩
  by_cases hy0 : y = 0
  · subst hy0; simp
  · exact hx y (Or.inl ⟨hy, hy0⟩)
/-- Projecting `generalizedPrism n u (Fin.last n) 0` along `v^{(n+1)}` gives
`prismCrossSection n hn u`. -/
theorem image_projectAlongShortestVec_generalizedPrism_last_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0) :
    Euclidean.projectAlongShortestVec n (Fin.last n) '' generalizedPrism n u (Fin.last n) 0 =
      prismCrossSection n hn u := by
  rw [generalizedPrism_last_zero_eq_centralPrism n hn u hdiag hlast_col hlast_row,
    centralPrism_def]
  exact Set.image_preimage_eq _ fun y ↦
    ⟨((Euclidean.projectAlongShortestVecEquiv n (Fin.last n)).symm y : _), by
      rw [← Euclidean.projectAlongShortestVecEquiv_apply, LinearIsometryEquiv.apply_symm_apply]⟩
/-- The linear isometry `projectAlongShortestVecEquiv n (Fin.last n)` maps the orthogonal slice of
`generalizedPrism n u (Fin.last n) 0` onto `prismCrossSection n hn u`. -/
theorem image_projectAlongShortestVecEquiv_generalizedPrism_last_zero (n : ℕ) [NeZero n]
    (hn : 2 ≤ n) (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
    (hdiag : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hlast_col : ∀ i : Fin (n + 1), (u i : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 0)
    (hlast_row : u (Fin.last n) = 0) :
    Euclidean.projectAlongShortestVecEquiv n (Fin.last n) ''
      {x : (ℝ ∙ (Euclidean.permutohedralLatticeShortestVec n (Fin.last n) :
          Euclidean.zeroSumHyperplane n))ᗮ |
        (x : Euclidean.zeroSumHyperplane n) ∈ generalizedPrism n u (Fin.last n) 0} =
      prismCrossSection n hn u := by
  rw [generalizedPrism_last_zero_eq_centralPrism n hn u hdiag hlast_col hlast_row]
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_centralPrism_iff]
  rw [show @Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n) =
    Euclidean.projectAlongShortestVec n (Fin.last n) from rfl]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, Euclidean.projectAlongShortestVecEquiv_apply],
    fun hy ↦ ⟨(Euclidean.projectAlongShortestVecEquiv n (Fin.last n)).symm y, ?_,
      LinearIsometryEquiv.apply_symm_apply _ y⟩⟩
  rwa [← Euclidean.projectAlongShortestVecEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
/-- Central generalized prism identity for `primePowerAnchor a α hα`. -/
theorem generalizedPrism_primePowerAnchor_last_zero_eq_centralPrism
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Fin (Fintype.card F) ≃ F) (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) :
    generalizedPrism (Fintype.card F) (primePowerAnchor a α hα) (Fin.last (Fintype.card F)) 0 =
      centralPrism (Fintype.card F) Fintype.one_lt_card (primePowerAnchor a α hα) :=
  generalizedPrism_last_zero_eq_centralPrism (Fintype.card F) Fintype.one_lt_card
    (primePowerAnchor a α hα) (primePowerAnchor_diag_eq_zero a α hα)
    (coe_primePowerAnchor_last_right a α hα) (primePowerAnchor_last_eq_zero a α hα)
/-- `centralPrism 3 (by decide) hexastixAnchor` coincides with `hexastixCentralPrism`. -/
theorem centralPrism_hexastixAnchor_eq_hexastixCentralPrism :
    centralPrism 3 (by decide) hexastixAnchor = hexastixCentralPrism := by
  have hcomp : prismProjectedCompetitors 3 hexastixAnchor (Fin.last 3) 0 =
      hexastixProjectedCompetitors := by
    rw [show (Fin.last 3 : Fin 4) = 3 from rfl]; ext y
    rw [mem_prismProjectedCompetitors_iff, mem_hexastixProjectedCompetitors_iff]
    refine or_congr_right ⟨fun ⟨j, hj, b, p, q, hp, hq, hmin, hy⟩ ↦ ?_,
      fun ⟨i, b, p, q, hp, hq, hmin, hy⟩ ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj; obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hq
      refine ⟨i, b, p, _, hp, mem_prismLine_iff.2 ⟨t, rfl⟩, hmin, hy.trans ?_⟩
      rw [hexastixAnchor_three_eq_zero, ZeroMemClass.coe_zero, add_zero, zero_add, map_sub,
        map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero, sub_zero]
    · obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hq
      refine ⟨i.castSucc, Fin.castSucc_ne_last i, b, p, _, hp, mem_prismLine_iff.2 ⟨t, rfl⟩,
        hmin, hy.trans ?_⟩
      rw [hexastixAnchor_three_eq_zero, ZeroMemClass.coe_zero, add_zero, zero_add, map_sub,
        map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero, sub_zero]
  rw [← generalizedPrism_last_zero_eq_centralPrism 3 (by decide) hexastixAnchor
    hexastixAnchor_diag_eq_zero coe_hexastixAnchor_last_right hexastixAnchor_last_eq_zero]
  ext x; rw [mem_generalizedPrism_iff, hcomp, hexastixAnchor_last_eq_zero, ZeroMemClass.coe_zero,
    add_zero, sub_zero, mem_hexastixCentralPrism_iff]; rfl
end NearestPointProjection

/-! ### 2. Projective $\mathrm{PGL}_2(F)$ congruence symmetry across all $n + 1$ directions -/

section ProjectiveDirectionSymmetry
variable {F : Type*} [Field F] [Fintype F]
private def primePowerDirectionInvolutionFun (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) : Fin (Fintype.card F + 1) :=
  if hk : k = Fin.last (Fintype.card F) then idx.castSucc
  else if k.castPred hk = idx then Fin.last (Fintype.card F)
  else (a.symm (a idx + (a (k.castPred hk) - a idx)⁻¹)).castSucc

private lemma primePowerDirectionInvolutionFun_involutive (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) : Function.Involutive (primePowerDirectionInvolutionFun a idx) :=
  fun k ↦ by
    classical
    by_cases hk : k = Fin.last (Fintype.card F)
    · subst hk; simp [primePowerDirectionInvolutionFun, Fin.castSucc_ne_last]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hk
      by_cases hj : j = idx
      · subst hj; simp [primePowerDirectionInvolutionFun, Fin.castSucc_ne_last]
      · set j' : Fin (Fintype.card F) := a.symm (a idx + (a j - a idx)⁻¹)
        have hj'_ne : j' ≠ idx := fun h ↦ hj (a.injective
          (by simpa [j', add_eq_left, inv_eq_zero, sub_eq_zero] using congrArg a h))
        rw [show primePowerDirectionInvolutionFun a idx j.castSucc = j'.castSucc by
          simp [primePowerDirectionInvolutionFun, Fin.castSucc_ne_last, hj, j']]
        simp only [primePowerDirectionInvolutionFun, Fin.castSucc_ne_last, ↓reduceDIte,
          Fin.castPred_castSucc, hj'_ne, ↓reduceIte]
        exact congrArg Fin.castSucc (a.injective (by simp [j']))

/-- Projective involution on `Fin (|F| + 1) ≃ F ∪ {∞}` swapping `idx.castSucc` and `Fin.last |F|`
and sending `j.castSucc` (`j ≠ idx`) to `(a⁻¹(a_idx + (a_j - a_idx)⁻¹)).castSucc`. -/
def primePowerDirectionInvolution (a : Fin (Fintype.card F) ≃ F) (idx : Fin (Fintype.card F)) :
    Equiv.Perm (Fin (Fintype.card F + 1)) :=
  ⟨primePowerDirectionInvolutionFun a idx, primePowerDirectionInvolutionFun a idx,
    primePowerDirectionInvolutionFun_involutive a idx,
    primePowerDirectionInvolutionFun_involutive a idx⟩

/-- Definitional unfolding of `primePowerDirectionInvolution`. -/
theorem primePowerDirectionInvolution_def (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    primePowerDirectionInvolution a idx k =
      if hk : k = Fin.last (Fintype.card F) then idx.castSucc
      else if k.castPred hk = idx then Fin.last (Fintype.card F)
      else (a.symm (a idx + (a (k.castPred hk) - a idx)⁻¹)).castSucc := by rfl

/-- `primePowerDirectionInvolution` maps `Fin.last |F|` to `idx.castSucc`. -/
@[simp, grind =] theorem primePowerDirectionInvolution_last (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) :
    primePowerDirectionInvolution a idx (Fin.last (Fintype.card F)) = idx.castSucc := by
  simp [primePowerDirectionInvolution_def]

/-- `primePowerDirectionInvolution` maps `idx.castSucc` to `Fin.last |F|`. -/
@[simp, grind =] theorem primePowerDirectionInvolution_idx (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) :
    primePowerDirectionInvolution a idx idx.castSucc = Fin.last (Fintype.card F) := by
  simp [primePowerDirectionInvolution_def, Fin.castSucc_ne_last]

/-- Formula for `primePowerDirectionInvolution` on `j.castSucc` when `j ≠ idx`. -/
theorem primePowerDirectionInvolution_castSucc_ne (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) {j : Fin (Fintype.card F)} (hj : j ≠ idx) :
    primePowerDirectionInvolution a idx j.castSucc =
      (a.symm (a idx + (a j - a idx)⁻¹)).castSucc := by
  simp [primePowerDirectionInvolution_def, Fin.castSucc_ne_last, hj]

/-- `primePowerDirectionInvolution` is an involution. -/
@[simp] theorem primePowerDirectionInvolution_apply_apply (a : Fin (Fintype.card F) ≃ F)
    (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    primePowerDirectionInvolution a idx (primePowerDirectionInvolution a idx k) = k :=
  primePowerDirectionInvolutionFun_involutive a idx k

private def coordPermLinearEquiv (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Euclidean.zeroSumHyperplane n ≃ₗ[ℝ] Euclidean.zeroSumHyperplane n where
  toFun x := ⟨WithLp.toLp 2 fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) (σ k), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    exact (Equiv.sum_comp σ fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k).trans
      (Euclidean.sum_coe_zeroSumHyperplane x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨WithLp.toLp 2 fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) (σ.symm k), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    exact (Equiv.sum_comp σ.symm fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k).trans
      (Euclidean.sum_coe_zeroSumHyperplane x)⟩
  left_inv x := by
    ext k; exact congrArg (fun r ↦ (x : EuclideanSpace ℝ _) r) (σ.apply_symm_apply k)
  right_inv x := by
    ext k; exact congrArg (fun r ↦ (x : EuclideanSpace ℝ _) r) (σ.symm_apply_apply k)
/-- Orthogonal coordinate-permutation linear isometry `(U_σ x)_k = x_{σ k}` on `H_n`. -/
noncomputable def coordPermLinearIsometry (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Euclidean.zeroSumHyperplane n ≃ₗᵢ[ℝ] Euclidean.zeroSumHyperplane n :=
  { coordPermLinearEquiv n σ with
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      change ‖WithLp.toLp 2 (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) (σ k))‖ ^ 2 =
        ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp σ fun k ↦ ((x : EuclideanSpace ℝ (Fin (n + 1))) k) ^ 2 }
/-- Coordinate formula for `coordPermLinearIsometry`. -/
@[simp, grind =] theorem coe_coordPermLinearIsometry_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (x : Euclidean.zeroSumHyperplane n) (k : Fin (n + 1)) :
    (coordPermLinearIsometry n σ x : EuclideanSpace ℝ (Fin (n + 1))) k =
      (x : EuclideanSpace ℝ (Fin (n + 1))) (σ k) := by rfl
/-- `coordPermLinearIsometry` preserves `Euclidean.rootLatticeA n`. -/
theorem coordPermLinearIsometry_mem_rootLatticeA (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    {x : Euclidean.zeroSumHyperplane n} (hx : x ∈ Euclidean.rootLatticeA n) :
    coordPermLinearIsometry n σ x ∈ Euclidean.rootLatticeA n :=
  Euclidean.mem_rootLatticeA_iff.2 fun k ↦ Euclidean.mem_rootLatticeA_iff.1 hx (σ k)
/-- `coordPermLinearIsometry` maps `v^{(k)}` to `v^{(σ.symm k)}`. -/
theorem coordPermLinearIsometry_shortestVec (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    coordPermLinearIsometry n σ (Euclidean.permutohedralLatticeShortestVec n k : _) =
      (Euclidean.permutohedralLatticeShortestVec n (σ.symm k) : _) := by
  ext r; simp only [coe_coordPermLinearIsometry_apply,
    Euclidean.coe_permutohedralLatticeShortestVec_apply]
  congr 1; exact if_congr ⟨fun h ↦ by rw [← h, σ.symm_apply_apply],
    fun h ↦ by rw [h, σ.apply_symm_apply]⟩ rfl rfl
variable [DecidableEq F]
/-- Translation shift vector `u^{(idx)} + (1 / (|F| - 1)) • v^{(idx)}` in `H_{|F|}`. -/
noncomputable def primePowerDirectionShift (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) :
    Euclidean.zeroSumHyperplane (Fintype.card F) :=
  primePowerAnchor a α hα idx.castSucc + (1 / ((Fintype.card F : ℝ) - 1)) •
    (Euclidean.permutohedralLatticeShortestVec (Fintype.card F) idx.castSucc : _)
/-- Definitional unfolding of `primePowerDirectionShift`. -/
theorem primePowerDirectionShift_def (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) :
    primePowerDirectionShift a α hα idx = primePowerAnchor a α hα idx.castSucc +
      (1 / ((Fintype.card F : ℝ) - 1)) •
        (Euclidean.permutohedralLatticeShortestVec (Fintype.card F) idx.castSucc : _) := by rfl
/-- Affine Euclidean isometry `x ↦ U_τ x + primePowerDirectionShift` of `H_{|F|}`. -/
noncomputable def primePowerDirectionIsometry (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) :
    Euclidean.zeroSumHyperplane (Fintype.card F) ≃ᵃⁱ[ℝ]
      Euclidean.zeroSumHyperplane (Fintype.card F) :=
  (coordPermLinearIsometry (Fintype.card F)
      (primePowerDirectionInvolution a idx)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (primePowerDirectionShift a α hα idx))
/-- Evaluation formula for `primePowerDirectionIsometry`. -/
@[simp, grind =] theorem primePowerDirectionIsometry_apply (a : Fin (Fintype.card F) ≃ F)
    (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F))
    (x : Euclidean.zeroSumHyperplane (Fintype.card F)) :
    primePowerDirectionIsometry a α hα idx x =
      coordPermLinearIsometry (Fintype.card F) (primePowerDirectionInvolution a idx) x +
        primePowerDirectionShift a α hα idx := by
  simp [primePowerDirectionIsometry, vadd_eq_add, add_comm]
private lemma exists_rootLatticeA_add_smul_of_const_mod_one {n : ℕ}
    (w : Euclidean.zeroSumHyperplane n) (m : Fin (n + 1)) (γ : ℝ)
    (hmod : ∀ r : Fin (n + 1), r ≠ m →
      ∃ z : ℤ, (w : EuclideanSpace ℝ (Fin (n + 1))) r - γ = (z : ℝ)) :
    ∃ (b : Euclidean.rootLatticeA n) (t : ℝ),
      w = (b : Euclidean.zeroSumHyperplane n) +
        t • (Euclidean.permutohedralLatticeShortestVec n m : _) := by
  let t : ℝ := -((n : ℝ) + 1) * γ
  let b_vec : Euclidean.zeroSumHyperplane n :=
    w - t • (Euclidean.permutohedralLatticeShortestVec n m : _)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  choose zf hzf using fun r : {r : Fin (n + 1) // r ≠ m} ↦ show
      ∃ z : ℤ, (b_vec : EuclideanSpace ℝ (Fin (n + 1))) r.1 = (z : ℝ) from by
    obtain ⟨z, hz⟩ := hmod r.1 r.2; refine ⟨z, ?_⟩
    simp only [b_vec, Submodule.coe_sub, SetLike.val_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Euclidean.coe_permutohedralLatticeShortestVec_apply, r.2, ↓reduceIte]
    dsimp only [t]; field_simp; linarith
  have hb_mem : b_vec ∈ Euclidean.rootLatticeA n := Euclidean.mem_rootLatticeA_iff.2 fun r ↦ by
    by_cases hrm : r = m
    · subst hrm; refine ⟨-∑ s : {s : Fin (n + 1) // s ≠ r}, zf s, ?_⟩
      have hsum := Euclidean.sum_coe_zeroSumHyperplane b_vec
      have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
        (fun k ↦ (b_vec : EuclideanSpace ℝ (Fin (n + 1))) k) (Finset.mem_univ r)
      have hsub_sum : ∑ k ∈ Finset.univ.erase r, (b_vec : EuclideanSpace ℝ (Fin (n + 1))) k =
          ∑ s : {s : Fin (n + 1) // s ≠ r}, (zf s : ℝ) := by
        rw [Finset.sum_subtype (Finset.univ.erase r) (p := fun k ↦ k ≠ r) (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun s _ ↦ hzf s
      rw [Int.cast_neg, Int.cast_sum]; linarith
    · exact ⟨zf ⟨r, hrm⟩, hzf ⟨r, hrm⟩⟩
  exact ⟨⟨b_vec, hb_mem⟩, t, by simp only [b_vec]; module⟩
private lemma dlog_four_div_mem_int (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {x₁ x₂ y₁ y₂ : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (heq : x₁ * x₂ = y₁ * y₂) :
    ∃ z : ℤ, ((discreteLog α hα x₁ hx₁ : ℝ) + (discreteLog α hα x₂ hx₂ : ℝ) -
      (discreteLog α hα y₁ hy₁ : ℝ) - (discreteLog α hα y₂ hy₂ : ℝ)) /
      ((Fintype.card F : ℝ) - 1) = (z : ℝ) := by
  have hn2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let q : ℕ := Fintype.card F - 1
  let D : ℤ := (discreteLog α hα x₁ hx₁ : ℤ) + (discreteLog α hα x₂ hx₂ : ℤ) -
    (discreteLog α hα y₁ hy₁ : ℤ) - (discreteLog α hα y₂ hy₂ : ℤ)
  have hzpow : α ^ D = 1 := by
    dsimp only [D]; rw [zpow_sub, zpow_sub, zpow_add, zpow_discreteLog, zpow_discreteLog,
      zpow_discreteLog, zpow_discreteLog]
    ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
    field_simp; exact heq
  have hord : orderOf α = q := by
    rw [← Nat.card_zpowers, hα, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_units,
      Nat.card_eq_fintype_card]
  obtain ⟨m, hm⟩ : (q : ℤ) ∣ D := hord ▸ orderOf_dvd_iff_zpow_eq_one.2 hzpow
  have hqR : (q : ℝ) = (Fintype.card F : ℝ) - 1 := by
    dsimp only [q]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨m, ?_⟩
  rw [← hqR, show ((discreteLog α hα x₁ hx₁ : ℝ) + (discreteLog α hα x₂ hx₂ : ℝ) -
    (discreteLog α hα y₁ hy₁ : ℝ) - (discreteLog α hα y₂ hy₂ : ℝ)) = (D : ℝ) by simp [D],
    show (D : ℝ) = (q : ℝ) * (m : ℝ) by exact_mod_cast hm]; field_simp
private lemma dlog_sum_div_mem_int (α : Fˣ) (hα : Subgroup.zpowers α = ⊤) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hprod : x * y = 1) :
    ∃ z : ℤ, ((discreteLog α hα x hx : ℝ) + (discreteLog α hα y hy : ℝ)) /
      ((Fintype.card F : ℝ) - 1) = (z : ℝ) := by
  obtain ⟨z, hz⟩ := dlog_four_div_mem_int α hα hx hy one_ne_zero one_ne_zero (by simp [hprod])
  exact ⟨z, by simpa [discreteLog_one] using hz⟩
private lemma primePowerDirectionIsometry_anchor_cocycle (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    ∃ (b : Euclidean.rootLatticeA (Fintype.card F)) (t : ℝ),
      coordPermLinearIsometry (Fintype.card F) (primePowerDirectionInvolution a idx)
          (primePowerAnchor a α hα k) + primePowerDirectionShift a α hα idx -
          primePowerAnchor a α hα (primePowerDirectionInvolution a idx k) =
        (b : Euclidean.zeroSumHyperplane (Fintype.card F)) +
          t • (Euclidean.permutohedralLatticeShortestVec (Fintype.card F)
            (primePowerDirectionInvolution a idx k) : _) := by
  let τ := primePowerDirectionInvolution a idx
  have hn1_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card F := Nat.cast_le.2 Fintype.one_lt_card; linarith
  have hn_plus_ne : (Fintype.card F : ℝ) + 1 ≠ 0 := by positivity
  let δ : ℝ := -1 / (((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) + 1))
  have hshift_ne : ∀ r : Fin (Fintype.card F + 1), r ≠ idx.castSucc →
      (primePowerDirectionShift a α hα idx : EuclideanSpace ℝ _) r =
        (primePowerAnchor a α hα idx.castSucc : EuclideanSpace ℝ _) r + δ := fun r hr ↦ by
    simp only [primePowerDirectionShift_def, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Euclidean.coe_permutohedralLatticeShortestVec_apply, hr,
      ↓reduceIte, δ]; field_simp; ring
  have hshift_idx : (primePowerDirectionShift a α hα idx : EuclideanSpace ℝ _) idx.castSucc =
      1 / ((Fintype.card F : ℝ) - 1) + δ := by
    simp only [primePowerDirectionShift_def, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, primePowerAnchor_diag_eq_zero,
      Euclidean.coe_permutohedralLatticeShortestVec_apply, ↓reduceIte, δ]; field_simp; ring
  by_cases hk_last : k = Fin.last (Fintype.card F)
  · subst hk_last; refine exists_rootLatticeA_add_smul_of_const_mod_one _
      (τ (Fin.last (Fintype.card F))) δ fun r hr ↦ ⟨0, ?_⟩
    dsimp only [τ] at hr ⊢; rw [primePowerDirectionInvolution_last a idx] at hr ⊢
    simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
      coe_coordPermLinearIsometry_apply, hshift_ne r hr, coe_primePowerAnchor_apply,
      primePowerAnchorFun_last_left, Int.cast_zero]; ring
  · obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.2 hk_last
    by_cases hk_idx : k₀ = idx
    · subst hk_idx
      have hτk : primePowerDirectionInvolution a k₀ k₀.castSucc = Fin.last (Fintype.card F) :=
        primePowerDirectionInvolution_idx a k₀
      refine exists_rootLatticeA_add_smul_of_const_mod_one _ (τ k₀.castSucc)
        (1 / ((Fintype.card F : ℝ) - 1) + δ) fun r hr ↦ ?_
      dsimp only [τ] at hr ⊢; rw [hτk] at hr; obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hr
      by_cases hj : j = k₀
      · subst hj; refine ⟨0, ?_⟩
        simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
          coe_coordPermLinearIsometry_apply, hτk, hshift_idx, coe_primePowerAnchor_apply,
          primePowerAnchorFun_last_left, primePowerAnchorFun_last_right, Int.cast_zero]; ring
      · let j' : Fin (Fintype.card F) := a.symm (a k₀ + (a j - a k₀)⁻¹)
        have hτj : primePowerDirectionInvolution a k₀ j.castSucc = j'.castSucc :=
          primePowerDirectionInvolution_castSucc_ne a k₀ hj
        have hj'_ne : j' ≠ k₀ := fun heq ↦ hj (a.injective
          (by simpa [j', add_eq_left, inv_eq_zero, sub_eq_zero] using congrArg a heq))
        obtain ⟨z, hz⟩ := dlog_sum_div_mem_int α hα
          (sub_ne_zero.mpr (a.injective.ne (Ne.symm hj'_ne)))
          (sub_ne_zero.mpr (a.injective.ne (Ne.symm hj))) (by
            rw [show a j' = a k₀ + (a j - a k₀)⁻¹ from a.apply_symm_apply _,
              show a k₀ - (a k₀ + (a j - a k₀)⁻¹) = -(a j - a k₀)⁻¹ by ring,
              show a k₀ - a j = -(a j - a k₀) by ring, neg_mul_neg,
              inv_mul_cancel₀ (sub_ne_zero.mpr (a.injective.ne hj))])
        refine ⟨z - 1, ?_⟩
        simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
          coe_coordPermLinearIsometry_apply, hτk, hτj,
          hshift_ne j.castSucc ((Fin.castSucc_injective _).ne hj), coe_primePowerAnchor_apply,
          primePowerAnchorFun_last_left, primePowerAnchorFun_castSucc a α hα (Ne.symm hj'_ne),
          primePowerAnchorFun_castSucc a α hα (Ne.symm hj), Int.cast_sub, Int.cast_one]
        rw [← hz]; field_simp; ring
    · let m₀ : Fin (Fintype.card F) := a.symm (a idx + (a k₀ - a idx)⁻¹)
      have hτk : primePowerDirectionInvolution a idx k₀.castSucc = m₀.castSucc :=
        primePowerDirectionInvolution_castSucc_ne a idx hk_idx
      have hm₀_ne : m₀ ≠ idx := fun heq ↦ hk_idx (a.injective
        (by simpa [m₀, add_eq_left, inv_eq_zero, sub_eq_zero] using congrArg a heq))
      let γ₃ : ℝ := (primePowerAnchor a α hα k₀.castSucc : EuclideanSpace ℝ _) idx.castSucc + δ
      refine exists_rootLatticeA_add_smul_of_const_mod_one _ (τ k₀.castSucc) γ₃ fun r hr ↦ ?_
      dsimp only [τ, γ₃] at hr ⊢; rw [hτk] at hr ⊢
      by_cases hr_last : r = Fin.last (Fintype.card F)
      · subst hr_last; refine ⟨0, ?_⟩
        simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
          coe_coordPermLinearIsometry_apply, primePowerDirectionInvolution_last a idx,
          hshift_ne (Fin.last (Fintype.card F)) (Fin.castSucc_ne_last idx).symm,
          coe_primePowerAnchor_apply, primePowerAnchorFun_last_right, Int.cast_zero]; ring
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hr_last
        have hjm₀ : j ≠ m₀ := fun h ↦ hr (congrArg Fin.castSucc h)
        by_cases hj_idx : j = idx
        · subst hj_idx
          obtain ⟨z, hz⟩ := dlog_sum_div_mem_int α hα (sub_ne_zero.mpr (a.injective.ne hm₀_ne))
            (sub_ne_zero.mpr (a.injective.ne hk_idx)) (by
              rw [show a m₀ = a j + (a k₀ - a j)⁻¹ from a.apply_symm_apply _, add_sub_cancel_left,
                inv_mul_cancel₀ (sub_ne_zero.mpr (a.injective.ne hk_idx))])
          refine ⟨1 - z, ?_⟩
          simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
            coe_coordPermLinearIsometry_apply, primePowerDirectionInvolution_idx a j, hshift_idx,
            coe_primePowerAnchor_apply, primePowerAnchorFun_last_right,
            primePowerAnchorFun_castSucc a α hα hm₀_ne,
            primePowerAnchorFun_castSucc a α hα hk_idx, Int.cast_sub, Int.cast_one]
          rw [← hz]; field_simp; ring
        · let j' : Fin (Fintype.card F) := a.symm (a idx + (a j - a idx)⁻¹)
          have hτj : primePowerDirectionInvolution a idx j.castSucc = j'.castSucc :=
            primePowerDirectionInvolution_castSucc_ne a idx hj_idx
          have hk₀j' : k₀ ≠ j' := fun heq ↦ hjm₀ <| by
            have h1 := congrArg (primePowerDirectionInvolution a idx) (congrArg Fin.castSucc heq)
            rw [hτk, ← hτj, primePowerDirectionInvolution_apply_apply] at h1
            exact (Fin.castSucc_injective _ h1).symm
          obtain ⟨z, hz⟩ := dlog_four_div_mem_int α hα (sub_ne_zero.mpr (a.injective.ne hk₀j'))
            (sub_ne_zero.mpr (a.injective.ne (Ne.symm hj_idx)))
            (sub_ne_zero.mpr (a.injective.ne (Ne.symm hjm₀)))
            (sub_ne_zero.mpr (a.injective.ne hk_idx)) (by
              have hne1 : a j - a idx ≠ 0 := sub_ne_zero.mpr (a.injective.ne hj_idx)
              have hne2 : a k₀ - a idx ≠ 0 := sub_ne_zero.mpr (a.injective.ne hk_idx)
              rw [show a j' = a idx + (a j - a idx)⁻¹ from a.apply_symm_apply _,
                show a m₀ = a idx + (a k₀ - a idx)⁻¹ from a.apply_symm_apply _]; field_simp; ring)
          refine ⟨z, ?_⟩
          simp only [Submodule.coe_sub, Submodule.coe_add, PiLp.sub_apply, PiLp.add_apply,
            coe_coordPermLinearIsometry_apply, hτj,
            hshift_ne j.castSucc ((Fin.castSucc_injective _).ne hj_idx),
            coe_primePowerAnchor_apply, primePowerAnchorFun_castSucc a α hα hk₀j',
            primePowerAnchorFun_castSucc a α hα (Ne.symm hj_idx),
            primePowerAnchorFun_castSucc a α hα (Ne.symm hjm₀),
            primePowerAnchorFun_castSucc a α hα hk_idx]
          rw [← hz]; field_simp; ring
/-- `primePowerDirectionIsometry a α hα idx` maps each line `prismLine _ u k b` onto
`prismLine _ u (τ k) b'`, hence maps `lineFamily _ u k` onto `lineFamily _ u (τ k)`. -/
theorem exists_image_primePowerDirectionIsometry_prismLine (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    let n := Fintype.card F; let τ := primePowerDirectionInvolution a idx
    let u := primePowerAnchor a α hα
    ∃ b₀ : Euclidean.rootLatticeA n, ∀ b : Euclidean.rootLatticeA n,
      primePowerDirectionIsometry a α hα idx '' prismLine n (u k) k b =
        prismLine n (u (τ k)) (τ k) (b₀ + ⟨coordPermLinearIsometry n τ b,
          coordPermLinearIsometry_mem_rootLatticeA n τ b.2⟩) := by
  intro n τ u
  obtain ⟨b₀, t₀, hcocycle⟩ := primePowerDirectionIsometry_anchor_cocycle a α hα idx k
  have hv : coordPermLinearIsometry n τ (Euclidean.permutohedralLatticeShortestVec n k : _) =
      (Euclidean.permutohedralLatticeShortestVec n (τ k) : _) := by
    rw [coordPermLinearIsometry_shortestVec, show τ.symm k = τ k from τ.injective (by simp [τ])]
  have hstep : ∀ (b : Euclidean.rootLatticeA n) (t : ℝ), primePowerDirectionIsometry a α hα idx
      (u k + b + t • (Euclidean.permutohedralLatticeShortestVec n k : _)) =
      u (τ k) + ((b₀ : Euclidean.zeroSumHyperplane n) + coordPermLinearIsometry n τ b) +
        (t₀ + t) • (Euclidean.permutohedralLatticeShortestVec n (τ k) : _) := fun b t ↦ by
    rw [primePowerDirectionIsometry_apply, map_add, map_add, map_smul, hv,
      show coordPermLinearIsometry n τ (u k) + coordPermLinearIsometry n τ b +
          t • (Euclidean.permutohedralLatticeShortestVec n (τ k) : _) +
          primePowerDirectionShift a α hα idx =
        (coordPermLinearIsometry n τ (u k) + primePowerDirectionShift a α hα idx) +
          coordPermLinearIsometry n τ b +
          t • (Euclidean.permutohedralLatticeShortestVec n (τ k) : _) by module,
      eq_add_of_sub_eq hcocycle]; module
  refine ⟨b₀, fun b ↦ ?_⟩; ext y; simp only [Set.mem_image, mem_prismLine_iff, Submodule.coe_add]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t₀ + t, hstep b t⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, ⟨s - t₀, rfl⟩, by simpa using hstep b (s - t₀)⟩
/-- `primePowerDirectionIsometry a α hα idx` maps `lineFamily _ u k` onto `lineFamily _ u (τ k)`
for every direction `k`. -/
theorem image_primePowerDirectionIsometry_lineFamily (a : Fin (Fintype.card F) ≃ F) (α : Fˣ)
    (hα : Subgroup.zpowers α = ⊤) (idx : Fin (Fintype.card F)) (k : Fin (Fintype.card F + 1)) :
    primePowerDirectionIsometry a α hα idx ''
      lineFamily (Fintype.card F) (primePowerAnchor a α hα) k =
      lineFamily (Fintype.card F) (primePowerAnchor a α hα)
        (primePowerDirectionInvolution a idx k) := by
  let n := Fintype.card F; let τ := primePowerDirectionInvolution a idx
  obtain ⟨b₀, hb₀⟩ := exists_image_primePowerDirectionIsometry_prismLine a α hα idx k
  rw [lineFamily_def, lineFamily_def, Set.image_iUnion]; ext y; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨b, hy⟩ ↦ ⟨_, hb₀ b ▸ hy⟩, fun ⟨c, hy⟩ ↦ ?_⟩
  let d : Euclidean.rootLatticeA n := ⟨coordPermLinearIsometry n τ (c - b₀ : _),
    coordPermLinearIsometry_mem_rootLatticeA n τ (c - b₀).2⟩
  have hd : b₀ + ⟨coordPermLinearIsometry n τ d,
      coordPermLinearIsometry_mem_rootLatticeA n τ d.2⟩ = c := by
    ext r; simp only [d, Submodule.coe_add, Submodule.coe_sub, PiLp.add_apply, PiLp.sub_apply,
      coe_coordPermLinearIsometry_apply, τ, primePowerDirectionInvolution_apply_apply]; ring
  exact ⟨d, by rwa [hb₀ d, hd]⟩

end ProjectiveDirectionSymmetry

/-! ### 3. Volume of each Voronoi cell of $A^*_{n-1}$ and $\mathbb{Z}^n$ fiber spacing -/

section PermutohedralVoronoiVolume
/-- The `(n - 1)`-volume of the Voronoi cell of the origin in `A*_{n-1}` is `1 / √n`. -/
theorem volume_voronoiCell_permutohedralLattice_sub_one (n : ℕ) [NeZero n] :
    volume.real (ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1))) =
      1 / Real.sqrt (n : ℝ) :=
  Euclidean.volume_voronoiCell_permutohedralLattice_pred n
/-- Every Voronoi cell `Metric.voronoiCell (A*_{n-1}) y` (`y ∈ A*_{n-1}`) has `(n - 1)`-volume
`1 / √n`. -/
theorem volume_metricVoronoiCell_permutohedralLattice_sub_one (n : ℕ) [NeZero n]
    {y : Euclidean.zeroSumHyperplane (n - 1)} (hy : y ∈ Euclidean.permutohedralLattice (n - 1)) :
    volume.real (Metric.voronoiCell (Euclidean.permutohedralLattice (n - 1) : Set _) y) =
      1 / Real.sqrt (n : ℝ) := by
  have hvadd : y +ᵥ ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1)) =
      (fun z ↦ -y + z) ⁻¹' ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1)) := by
    ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [ZLattice.metric_voronoiCell_eq_vadd_voronoiCell hy, hvadd, measureReal_def,
    measure_preimage_add, ← measureReal_def]
  exact volume_voronoiCell_permutohedralLattice_sub_one n
/-- Scaling the Voronoi cell of `A*_d` by `d + 1` yields a `d`-volume of `(d + 1) ^ (d - 1/2)`. -/
theorem volume_scaled_voronoiCell_permutohedralLattice_rpow (d : ℕ) :
    volume.real (((d : ℝ) + 1) • ZLattice.voronoiCell (Euclidean.permutohedralLattice d)) =
      ((d : ℝ) + 1) ^ ((d : ℝ) - 1 / 2) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [Euclidean.volume_smul_voronoiCell_permutohedralLattice d ((d : ℝ) + 1) hd1_pos.le,
    Real.rpow_sub hd1_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
/-- Scaling the Voronoi cell of `A*_{n-1}` (`n ≥ 1`) by `n` yields an `(n - 1)`-volume of
`n ^ (n - 1) / √n = n ^ (n - 3/2)`. -/
theorem volume_natCast_smul_voronoiCell_permutohedralLattice_sub_one (n : ℕ) [NeZero n] :
    volume.real ((n : ℝ) • ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1))) =
      (n : ℝ) ^ (n - 1) / Real.sqrt (n : ℝ) ∧
    volume.real ((n : ℝ) • ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1))) =
      (n : ℝ) ^ ((n : ℝ) - 3 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
  refine ⟨by have h := Euclidean.volume_smul_voronoiCell_permutohedralLattice (n - 1) (n : ℝ)
               hn_pos.le; rwa [hn_sub] at h, ?_⟩
  have h2 := volume_scaled_voronoiCell_permutohedralLattice_rpow (n - 1)
  rw [hn_sub] at h2; rw [h2]; congr 1; linarith
/-- `A*_{n-1}` is the image of `ℤ^n` under `T_n = meanCenterProj (n - 1)`. -/
theorem meanCenterProj_image_stdEuclideanLattice (n : ℕ) :
    Euclidean.meanCenterProj (n - 1) '' (ZLattice.stdEuclideanLattice (n - 1 + 1) : Set _) =
      (Euclidean.permutohedralLattice (n - 1) : Set _) := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · choose m hm using ZLattice.mem_stdEuclideanLattice_iff.1 hx
    rw [← hxy, show x = WithLp.toLp 2 (fun i ↦ (m i : ℝ)) by ext i; exact hm i]
    exact Euclidean.meanCenterProj_intCast_mem_permutohedralLattice (n - 1) m
  · obtain ⟨m, hm⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq hy
    exact ⟨WithLp.toLp 2 (fun i ↦ (m i : ℝ)),
      ZLattice.mem_stdEuclideanLattice_iff.2 (fun i ↦ ⟨m i, rfl⟩),
      by ext i; rw [Euclidean.coe_meanCenterProj_apply, hm i]⟩
/-- Each Voronoi cell of the standard integer lattice `ℤ^n` in `ℝ^n` has `n`-volume `1`. -/
theorem volume_voronoiCell_stdEuclideanLattice (n : ℕ) :
    volume.real (ZLattice.voronoiCell (ZLattice.stdEuclideanLattice n)) = 1 := by
  rw [ZLattice.volume_voronoiCell_eq_covolume]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hspan : ZLattice.stdEuclideanLattice n = Submodule.span ℤ (Set.range b) := by
    rw [ZLattice.stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis]
  let bZ : Module.Basis (Fin n) ℤ (ZLattice.stdEuclideanLattice n) :=
    (Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ hspan.symm)
  have hgram : Matrix.gram ℝ (fun i : Fin n ↦ (bZ i : EuclideanSpace ℝ (Fin n))) = 1 := by
    ext i j; simp only [bZ, Matrix.gram_apply, Module.Basis.map_apply,
      LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply, Matrix.one_apply]
    exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j
  have hsq : ZLattice.covolume (ZLattice.stdEuclideanLattice n) ^ 2 = 1 := by
    rw [ZLattice.covolume_sq_eq_det_gram (ZLattice.stdEuclideanLattice n) bZ, hgram,
      Matrix.det_one]
  nlinarith [ZLattice.covolume_pos (ZLattice.stdEuclideanLattice n) volume]
/-- Two integer lattice points `x, y ∈ ℤ^n` project to the same point in `A*_{n-1}` under `T_n`
iff `x - y` is an integer multiple of `(1, ..., 1)`. -/
theorem meanCenterProj_eq_iff_sub_eq_zsmul_ones (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin (n - 1 + 1))}
    (hx : x ∈ ZLattice.stdEuclideanLattice (n - 1 + 1))
    (hy : y ∈ ZLattice.stdEuclideanLattice (n - 1 + 1)) :
    Euclidean.meanCenterProj (n - 1) x = Euclidean.meanCenterProj (n - 1) y ↔
      ∃ k : ℤ, x - y = (k : ℝ) • WithLp.toLp 2 (fun _ : Fin (n - 1 + 1) ↦ (1 : ℝ)) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Euclidean.ker_meanCenterProj,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(k : ℝ), hk.symm⟩⟩
  obtain ⟨k, hk⟩ := (ZLattice.mem_stdEuclideanLattice_iff.1
    ((ZLattice.stdEuclideanLattice (n - 1 + 1)).sub_mem hx hy)) 0
  have hc0 : (x - y) 0 = c := by rw [← hc]; simp [PiLp.smul_apply]
  exact ⟨k, by rw [← hc, show c = (k : ℝ) by linarith]⟩
/-- Consecutive points `z` and `z + (1, ..., 1)` in the same `T_n`-fiber of `ℤ^n` sit at
Euclidean distance `√n`. -/
theorem dist_consecutive_meanCenterProj_fiber (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖(z + WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) - z‖ = Real.sqrt (n : ℝ) := by
  rw [add_sub_cancel_left, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp [Finset.sum_const, nsmul_eq_mul]

end PermutohedralVoronoiVolume
end Papers.arxiv_2408_07112
end
