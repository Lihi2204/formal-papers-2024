module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "The Dyn–Farkhi conjecture and
   the convex hull of a sumset in two dimensions", arXiv:2407.07033,
   https://arxiv.org/abs/2407.07033, DOI: https://doi.org/10.1090/proc/17313. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Measures of Non-Convexity and Classic Bounds (Sections 1, 3, and 4)

This module establishes the core definitions, basic API, and preliminary inequalities from Mark
Meyer's paper *"The Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions"*
(`arXiv:2407.07033`):

- The Hausdorff distance from a set to its convex hull, `hullHausdorffDist` ($d(A)$), built on
  `Metric.directedHausdorffDist`, together with basic identities (nonnegativity, convex sets,
  two-point sets, affine-isometry and scaling invariance, sumset subadditivity).
- The smallest enclosing radius `minEnclosingRadius` ($\mathrm{rad}(A)$) built on
  `Metric.circumradius` and `Metric.circumcenter`.
- Cassels's effective variance `effectivePointVariance`, `effectiveVariance` ($v^2(A)$), and
  effective standard deviation `effectiveStdDev` ($v(A)$), together with **Cassels's Theorem**
  and **Starr's Theorem** ($d(A) \le v(A) \le \mathrm{rad}(A)$ and
  $d^2(A + B) \le \mathrm{rad}^2(A) + \mathrm{rad}^2(B)$).
- **Lemma 3.4** and **Remark 3.2** for `conv(A) + B`.
- The **Section 4** equivalence of centrally symmetric convex bodies with
  `Convex.IsCenteredSymmetricConvexBody` and the generalized Hausdorff distance
  `genHullHausdorffDist` ($d^{(K)}(A)$) gauge representation.

## Main declarations

- `Papers.arxiv_2407_07033.hullHausdorffDist`, `hullHausdorffDist_def`,
  `hullHausdorffDist_eq_hausdorffDist`, `hullHausdorffDist_pair`, `hullHausdorffDist_add_le`.
- `Papers.arxiv_2407_07033.minEnclosingRadius`, `minEnclosingRadius_def`,
  `minEnclosingRadius_eq_circumradius_circumcenter`.
- `Papers.arxiv_2407_07033.effectivePointVariance`, `effectiveVariance`, `effectiveStdDev`,
  `cassels_theorem`, `hullHausdorffDist_le_effectiveStdDev`,
  `effectiveStdDev_le_minEnclosingRadius`, `starr_theorem`.
- `Papers.arxiv_2407_07033.infDist_add_le_hullHausdorffDist`,
  `Papers.arxiv_2407_07033.hullHausdorffDist_add_le_of_convex`.
- `Papers.arxiv_2407_07033.isCenteredSymmetricConvexBody_iff_compact`,
  `Papers.arxiv_2407_07033.genHullHausdorffDist`, `genHullHausdorffDist_eq_sSup_sInf_gauge`.

## Source correspondence

- Section 1 (`main.tex:50–80`): `hullHausdorffDist`, `effectivePointVariance`,
  `effectiveVariance`, `effectiveStdDev`, `minEnclosingRadius`, `cassels_theorem`, `starr_theorem`.
- Section 3 (`main.tex:322–345`): `infDist_add_le_hullHausdorffDist`,
  `hullHausdorffDist_add_le_of_convex` (Remark 3.2).
- Section 4 (`main.tex:455–463`): `isCenteredSymmetricConvexBody_iff_compact`,
  `genHullHausdorffDist`, `genHullHausdorffDist_eq_sSup_sInf_gauge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07033

open Filter Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### Hausdorff Distance to the Convex Hull -/

section HullHausdorffDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hausdorff distance from `A` to its convex hull `convexHull ℝ A`, defined as
`Metric.directedHausdorffDist (convexHull ℝ A) A`. For empty or unbounded sets, `sSup` evaluates
to the totalized default `0`. -/
noncomputable def hullHausdorffDist (A : Set E) : ℝ :=
  Metric.directedHausdorffDist (convexHull ℝ A) A

/-- Definitional unfolding of `hullHausdorffDist`. -/
theorem hullHausdorffDist_def (A : Set E) :
    hullHausdorffDist A = Metric.directedHausdorffDist (convexHull ℝ A) A := by
  rfl

/-- The Hausdorff distance to the convex hull is always nonnegative. -/
theorem hullHausdorffDist_nonneg {A : Set E} : 0 ≤ hullHausdorffDist A :=
  Metric.directedHausdorffDist_nonneg

@[simp]
theorem hullHausdorffDist_empty : hullHausdorffDist (∅ : Set E) = 0 := by
  simp [hullHausdorffDist_def]

@[simp]
theorem hullHausdorffDist_singleton (a : E) : hullHausdorffDist ({a} : Set E) = 0 := by
  simp [hullHausdorffDist_def, convexHull_singleton]

/-- A convex set has zero Hausdorff distance to its convex hull. -/
theorem hullHausdorffDist_of_convex {A : Set E} (hA : Convex ℝ A) :
    hullHausdorffDist A = 0 := by
  simp [hullHausdorffDist_def, hA.convexHull_eq]

private lemma bddAbove_infDist_convexHull {A : Set E} (hbdd : Bornology.IsBounded A)
    (hAne : A.Nonempty) :
    BddAbove ((fun x ↦ Metric.infDist x A) '' convexHull ℝ A) := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall a₀
  have hconv : convexHull ℝ A ⊆ Metric.closedBall a₀ R :=
    convexHull_min hR (convex_closedBall a₀ R)
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle : Metric.infDist x A ≤ dist x a₀ := Metric.infDist_le_dist_of_mem ha₀
  exact hle.trans ((Metric.mem_closedBall.mp (hconv hx)).trans (le_max_left R 0))

/-- For any bounded subset `A` and `x ∈ convexHull ℝ A`, `Metric.infDist x A` is bounded above by
`hullHausdorffDist A`. -/
theorem infDist_le_hullHausdorffDist {A : Set E} (hbdd : Bornology.IsBounded A) {x : E}
    (hx : x ∈ convexHull ℝ A) : Metric.infDist x A ≤ hullHausdorffDist A := by
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at hx
    exact hx
  exact le_csSup (bddAbove_infDist_convexHull hbdd hAne) ⟨x, hx, rfl⟩

/-- On a nonempty bounded set `A`, `hullHausdorffDist A ≤ c` holds if and only if
`Metric.infDist x A ≤ c` for all `x ∈ convexHull ℝ A`. -/
theorem hullHausdorffDist_le_iff {A : Set E} (hbdd : Bornology.IsBounded A) (hAne : A.Nonempty)
    {c : ℝ} :
    hullHausdorffDist A ≤ c ↔ ∀ x ∈ convexHull ℝ A, Metric.infDist x A ≤ c := by
  rw [hullHausdorffDist_def, Metric.directedHausdorffDist_def,
    csSup_le_iff (bddAbove_infDist_convexHull hbdd hAne) (hAne.convexHull.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Upper bound `hullHausdorffDist A ≤ c` for bounded `A` whenever `0 ≤ c` and every point of
`convexHull ℝ A` lies within distance `c` of `A`. -/
theorem hullHausdorffDist_le_of_nonneg {A : Set E} (hbdd : Bornology.IsBounded A) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∈ convexHull ℝ A, Metric.infDist x A ≤ c) :
    hullHausdorffDist A ≤ c := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa using hc
  · exact (hullHausdorffDist_le_iff hbdd hAne).mpr h

/-- On a nonempty compact set `A` in a finite-dimensional space, `hullHausdorffDist A` is
attained at some `x ∈ convexHull ℝ A`. -/
theorem exists_mem_convexHull_infDist_eq_hullHausdorffDist [FiniteDimensional ℝ E] {A : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ x ∈ convexHull ℝ A, Metric.infDist x A = hullHausdorffDist A :=
  Metric.exists_mem_infDist_eq_directedHausdorffDist (hA.convexHull (𝕜 := ℝ)) hAne.convexHull

/-- For a compact set `A` in a finite-dimensional normed space, `hullHausdorffDist A` coincides
with the symmetric Hausdorff distance `Metric.hausdorffDist (convexHull ℝ A) A`. -/
theorem hullHausdorffDist_eq_hausdorffDist [FiniteDimensional ℝ E] {A : Set E}
    (hA : IsCompact A) :
    hullHausdorffDist A = Metric.hausdorffDist (convexHull ℝ A) A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have hAconv : Metric.directedHausdorffDist A (convexHull ℝ A) = 0 :=
      (Metric.directedHausdorffDist_eq_zero_iff_subset hA
        (hA.convexHull (𝕜 := ℝ)).isClosed hAne.convexHull).mpr (subset_convexHull ℝ A)
    have hmax := Metric.max_directedHausdorffDist_eq_hausdorffDist
      (hA.convexHull (𝕜 := ℝ)) hAne.convexHull hA hAne
    rw [hAconv, max_eq_left Metric.directedHausdorffDist_nonneg] at hmax
    exact hmax

/-- The Hausdorff distance from a two-point set `{a, b}` to its convex hull `segment ℝ a b`
equals `dist a b / 2`. -/
theorem hullHausdorffDist_pair (a b : E) :
    hullHausdorffDist ({a, b} : Set E) = dist a b / 2 := by
  have hcomp : IsCompact ({a, b} : Set E) := (Set.finite_singleton b |>.insert a).isCompact
  have hne : ({a, b} : Set E).Nonempty := ⟨a, by simp⟩
  have hconv : convexHull ℝ ({a, b} : Set E) = segment ℝ a b := convexHull_pair a b
  refine le_antisymm ?_ ?_
  · rw [hullHausdorffDist_le_iff hcomp.isBounded hne, hconv]
    intro x hx
    rw [segment_eq_image_lineMap] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have hda : dist (AffineMap.lineMap a b t) a = t * dist a b := by
      rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg ht.1, dist_comm, dist_eq_norm]
    have hdb : dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
      rw [← AffineMap.lineMap_apply_one_sub b a t, dist_eq_norm,
        AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), dist_eq_norm]
    rcases le_total t (1 / 2 : ℝ) with ht1 | ht1
    · refine (Metric.infDist_le_dist_of_mem (by simp : a ∈ ({a, b} : Set E))).trans ?_
      rw [hda]
      nlinarith [dist_nonneg (x := a) (y := b)]
    · refine (Metric.infDist_le_dist_of_mem (by simp : b ∈ ({a, b} : Set E))).trans ?_
      rw [hdb]
      nlinarith [dist_nonneg (x := a) (y := b)]
  · have hm : midpoint ℝ a b ∈ convexHull ℝ ({a, b} : Set E) := by
      rw [hconv]
      exact midpoint_mem_segment a b
    refine le_trans ?_ (infDist_le_hullHausdorffDist hcomp.isBounded hm)
    have hle : ∀ y ∈ ({a, b} : Set E), dist a b / 2 ≤ dist (midpoint ℝ a b) y := by
      rintro y (rfl | rfl)
      · rw [dist_midpoint_left, dist_comm, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
      · rw [dist_midpoint_right, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact (Metric.le_infDist hne).mpr hle

/-- Invariance of `hullHausdorffDist` under affine isometries. -/
theorem hullHausdorffDist_image_affineIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E →ᵃⁱ[ℝ] F) (A : Set E) :
    hullHausdorffDist (f '' A) = hullHausdorffDist A := by
  have himg : convexHull ℝ (f '' A) = f '' convexHull ℝ A := by
    simpa only [AffineIsometry.coe_toAffineMap] using
      (f.toAffineMap.image_convexHull A).symm
  rw [hullHausdorffDist_def, hullHausdorffDist_def, himg]
  exact Metric.directedHausdorffDist_image_isometry f.isometry _ _

/-- Invariance of `hullHausdorffDist` under linear isometries. -/
theorem hullHausdorffDist_image_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) (A : Set E) :
    hullHausdorffDist (f '' A) = hullHausdorffDist A :=
  hullHausdorffDist_image_affineIsometry f.toAffineIsometry A

/-- Translation invariance of `hullHausdorffDist` under right addition. -/
theorem hullHausdorffDist_image_add_right (A : Set E) (c : E) :
    hullHausdorffDist ((· + c) '' A) = hullHausdorffDist A := by
  simpa [AffineIsometryEquiv.coe_vaddConst, add_comm] using
    hullHausdorffDist_image_affineIsometry
      (AffineIsometryEquiv.vaddConst ℝ c).toAffineIsometry A

/-- Translation invariance of `hullHausdorffDist` under right-addition preimages. -/
@[simp]
theorem hullHausdorffDist_preimage_add_right (A : Set E) (c : E) :
    hullHausdorffDist ((· + c) ⁻¹' A) = hullHausdorffDist A := by
  have heq : (· + c) ⁻¹' A = (· + -c) '' A := by
    ext x; simp [add_comm]
  rw [heq]
  exact hullHausdorffDist_image_add_right A (-c)

/-- Translation invariance of `hullHausdorffDist` under left addition. -/
theorem hullHausdorffDist_image_add_left (c : E) (A : Set E) :
    hullHausdorffDist ((c + ·) '' A) = hullHausdorffDist A := by
  have heq : (c + ·) '' A = (· + c) '' A := by ext x; simp [add_comm]
  rw [heq]
  exact hullHausdorffDist_image_add_right A c

/-- Translation invariance of `hullHausdorffDist` under left-addition preimages. -/
@[simp]
theorem hullHausdorffDist_preimage_add_left (c : E) (A : Set E) :
    hullHausdorffDist ((c + ·) ⁻¹' A) = hullHausdorffDist A := by
  have heq : (c + ·) ⁻¹' A = (· + c) ⁻¹' A := by ext x; simp [add_comm]
  rw [heq]
  exact hullHausdorffDist_preimage_add_right A c

/-- Invariance of `hullHausdorffDist` under pointwise singleton addition `A + {b}`. -/
theorem hullHausdorffDist_add_singleton (A : Set E) (b : E) :
    hullHausdorffDist (A + {b}) = hullHausdorffDist A := by
  rw [Set.add_singleton]
  exact hullHausdorffDist_image_add_right A b

/-- Invariance of `hullHausdorffDist` under pointwise singleton addition `{a} + B`. -/
theorem hullHausdorffDist_singleton_add (a : E) (B : Set E) :
    hullHausdorffDist ({a} + B) = hullHausdorffDist B := by
  rw [Set.singleton_add]
  exact hullHausdorffDist_image_add_left a B

/-- Invariance of `hullHausdorffDist` under negation. -/
@[simp]
theorem hullHausdorffDist_neg (A : Set E) : hullHausdorffDist (-A) = hullHausdorffDist A := by
  simpa [Set.image_neg_eq_neg] using
    hullHausdorffDist_image_linearIsometry ⟨-LinearMap.id, fun x ↦ by simp⟩ A

private lemma sSup_image_mul_of_pos {S : Set ℝ} {r : ℝ} (hr : 0 < r) :
    sSup ((fun t ↦ r * t) '' S) = r * sSup S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  by_cases hbdd : BddAbove S
  · refine le_antisymm ?_ ?_
    · refine csSup_le (hSne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ht) hr.le
    · rw [← le_div_iff₀' hr]
      refine csSup_le hSne fun t ht ↦ ?_
      rw [le_div_iff₀' hr]
      have hbdd' : BddAbove ((fun x ↦ r * x) '' S) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨r * M, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hx) hr.le⟩
      exact le_csSup hbdd' ⟨t, ht, rfl⟩
  · have hnbdd : ¬ BddAbove ((fun t ↦ r * t) '' S) := by
      rintro ⟨M, hM⟩
      refine hbdd ⟨M / r, fun t ht ↦ ?_⟩
      rw [le_div_iff₀ hr, mul_comm]
      exact hM ⟨t, ht, rfl⟩
    rw [Real.sSup_of_not_bddAbove hnbdd, Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Scaling homogeneity of `hullHausdorffDist`: $d(r A) = |r| \, d(A)$. -/
theorem hullHausdorffDist_smul (r : ℝ) (A : Set E) :
    hullHausdorffDist (r • A) = |r| * hullHausdorffDist A := by
  rcases eq_or_ne r 0 with rfl | hr
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · rw [Set.zero_smul_set hAne, show (0 : Set E) = {0} from rfl,
        hullHausdorffDist_singleton, abs_zero, zero_mul]
  · have himg : convexHull ℝ (r • A) = r • convexHull ℝ A := by
      have h0 : r • A = (LinearMap.lsmul ℝ E r).toAffineMap '' A := by
        ext x; simp [Set.mem_smul_set]
      have h1 : r • convexHull ℝ A = (LinearMap.lsmul ℝ E r).toAffineMap '' convexHull ℝ A := by
        ext x; simp [Set.mem_smul_set]
      rw [h0, h1]
      exact ((LinearMap.lsmul ℝ E r).toAffineMap.image_convexHull A).symm
    have hinf : ∀ x : E, Metric.infDist (r • x) (r • A) = |r| * Metric.infDist x A := by
      intro x
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp
      · have hr_pos : 0 < |r| := abs_pos.mpr hr
        have hsmul_ne : (r • A).Nonempty := ⟨r • hAne.some, Set.smul_mem_smul_set hAne.some_mem⟩
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨a, ha, hda⟩ := (Metric.infDist_lt_iff hAne).mp
            (lt_add_of_pos_right (Metric.infDist x A) (div_pos hε hr_pos))
          have hmem : r • a ∈ r • A := Set.smul_mem_smul_set ha
          refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
          have hdist : dist (r • x) (r • a) = |r| * dist x a := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
          rw [hdist]
          calc |r| * dist x a ≤ |r| * (Metric.infDist x A + ε / |r|) :=
                mul_le_mul_of_nonneg_left hda.le hr_pos.le
            _ = |r| * Metric.infDist x A + ε := by rw [mul_add, mul_div_cancel₀ _ hr_pos.ne']
        · refine (Metric.le_infDist hsmul_ne).mpr ?_
          rintro _ ⟨a, ha, rfl⟩
          have hdist : dist (r • x) (r • a) = |r| * dist x a := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
          rw [hdist]
          exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem ha) hr_pos.le
    rw [hullHausdorffDist_def, hullHausdorffDist_def, Metric.directedHausdorffDist_def,
      Metric.directedHausdorffDist_def, himg]
    have himg2 : (fun y ↦ Metric.infDist y (r • A)) '' (r • convexHull ℝ A) =
        (fun t ↦ |r| * t) '' ((fun x ↦ Metric.infDist x A) '' convexHull ℝ A) := by
      ext t
      simp only [mem_image, mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨Metric.infDist x A, ⟨x, hx, rfl⟩, (hinf x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r • x, ⟨x, hx, rfl⟩, hinf x⟩
    rw [himg2, sSup_image_mul_of_pos (abs_pos.mpr hr)]

/-- Triangle inequality for `hullHausdorffDist` under Minkowski addition of bounded sets:
$d(A + B) \le d(A) + d(B)$. -/
theorem hullHausdorffDist_add_le {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) :
    hullHausdorffDist (A + B) ≤ hullHausdorffDist A + hullHausdorffDist B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [hullHausdorffDist_nonneg]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp [hullHausdorffDist_nonneg]
  have hAB : Bornology.IsBounded (A + B) := hA.add hB
  rw [hullHausdorffDist_le_iff hAB (hAne.add hBne)]
  intro z hz
  rw [convexHull_add] at hz
  rcases hz with ⟨a, ha, b, hb, rfl⟩
  have h1 : Metric.infDist (a + b) (A + B) ≤ Metric.infDist a A + Metric.infDist b B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a', ha', hda⟩ :=
      (Metric.infDist_lt_iff hAne).mp (lt_add_of_pos_right (Metric.infDist a A) (half_pos hε))
    obtain ⟨b', hb', hdb⟩ :=
      (Metric.infDist_lt_iff hBne).mp (lt_add_of_pos_right (Metric.infDist b B) (half_pos hε))
    have htri : Metric.infDist (a + b) (A + B) ≤ dist (a + b) (a' + b') :=
      Metric.infDist_le_dist_of_mem (Set.add_mem_add ha' hb')
    have hdist : dist (a + b) (a' + b') ≤ dist a a' + dist b b' := by
      simpa [dist_eq_norm, add_sub_add_comm] using norm_add_le (a - a') (b - b')
    linarith
  exact h1.trans (add_le_add (infDist_le_hullHausdorffDist hA ha)
    (infDist_le_hullHausdorffDist hB hb))

/-! ### Sumset Distance Bound for Convex Summands -/

/-- If $x \in \mathrm{conv}(A) + B$ and $A$ is bounded, then $d(x, A + B) \le d(A)$. -/
theorem infDist_add_le_hullHausdorffDist {A B : Set E} (hA : Bornology.IsBounded A) {x : E}
    (hx : x ∈ convexHull ℝ A + B) :
    Metric.infDist x (A + B) ≤ hullHausdorffDist A := by
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at ha
    exact ha
  have hsub : (· + b) '' A ⊆ A + B := by
    rintro _ ⟨a', ha', rfl⟩
    exact Set.add_mem_add ha' hb
  have himg_ne : ((· + b) '' A).Nonempty := hAne.image _
  have hmono : Metric.infDist (a + b) (A + B) ≤ Metric.infDist (a + b) ((· + b) '' A) :=
    Metric.infDist_le_infDist_of_subset hsub himg_ne
  have hiso : Isometry (fun y : E ↦ y + b) := fun y z ↦ by simp
  rw [Metric.infDist_image hiso] at hmono
  exact hmono.trans (infDist_le_hullHausdorffDist hA ha)

/-- If $A$ and $B$ are bounded and $B$ is convex, then $d(A + B) \le d(A)$. -/
theorem hullHausdorffDist_add_le_of_convex {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) (hBconv : Convex ℝ B) :
    hullHausdorffDist (A + B) ≤ hullHausdorffDist A := by
  refine hullHausdorffDist_le_of_nonneg (hA.add hB) hullHausdorffDist_nonneg fun x hx ↦ ?_
  rw [convexHull_add, hBconv.convexHull_eq] at hx
  exact infDist_add_le_hullHausdorffDist hA hx

end HullHausdorffDist

/-! ### Smallest Enclosing Radius -/

section MinEnclosingRadius

variable {E : Type*} [PseudoMetricSpace E]

/-- The smallest enclosing ball radius $\mathrm{rad}(A) = \inf_{x \in E} \sup_{a \in A} |x - a|$,
defined as `sInf (Set.range (Metric.circumradius A))`. -/
noncomputable def minEnclosingRadius (A : Set E) : ℝ :=
  sInf (Set.range (Metric.circumradius A))

/-- Definitional unfolding of `minEnclosingRadius`. -/
theorem minEnclosingRadius_def (A : Set E) :
    minEnclosingRadius A = sInf (Set.range (Metric.circumradius A)) := by
  rfl

/-- The smallest enclosing radius is always nonnegative. -/
theorem minEnclosingRadius_nonneg {A : Set E} : 0 ≤ minEnclosingRadius A := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, rfl⟩
  exact Metric.circumradius_nonneg A x

/-- For every point `x : E`, `minEnclosingRadius A ≤ Metric.circumradius A x`. -/
theorem minEnclosingRadius_le_circumradius (A : Set E) (x : E) :
    minEnclosingRadius A ≤ Metric.circumradius A x :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact Metric.circumradius_nonneg A y⟩ ⟨x, rfl⟩

@[simp]
theorem minEnclosingRadius_empty : minEnclosingRadius (∅ : Set E) = 0 := by
  refine le_antisymm ?_ minEnclosingRadius_nonneg
  by_cases hE : Nonempty E
  · obtain ⟨x⟩ := hE
    exact (minEnclosingRadius_le_circumradius ∅ x).trans (by simp)
  · have hE' : IsEmpty E := not_nonempty_iff.mp hE
    simp [minEnclosingRadius_def, Set.range_eq_empty]

@[simp]
theorem minEnclosingRadius_singleton (a : E) : minEnclosingRadius ({a} : Set E) = 0 := by
  refine le_antisymm ?_ minEnclosingRadius_nonneg
  exact (minEnclosingRadius_le_circumradius ({a} : Set E) a).trans (by simp)

/-- In a complete real inner product space, the smallest enclosing radius of a nonempty bounded
set `A` equals `Metric.circumradius A (Metric.circumcenter hA hbdd)`. -/
theorem minEnclosingRadius_eq_circumradius_circumcenter {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : Set F} (hA : A.Nonempty)
    (hbdd : Bornology.IsBounded A) :
    minEnclosingRadius A = Metric.circumradius A (Metric.circumcenter hA hbdd) := by
  refine le_antisymm (minEnclosingRadius_le_circumradius A _) ?_
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact (Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hA hbdd)) x

end MinEnclosingRadius

/-! ### Effective Variance, Cassels's Theorem, and Starr's Theorem -/

section EffectiveVariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise effective variance at $x$: the infimum of $\sum_{a \in s} w(a)\, d(a, x)^2$ over
strictly positive convex combinations $x = \sum_{a \in s} w(a) a$ of finite subsets $s \subseteq A$.
-/
noncomputable def effectivePointVariance (A : Set E) (x : E) : ℝ :=
  sInf {v : ℝ | ∃ (s : Finset E) (w : E → ℝ),
    (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
      (∑ a ∈ s, w a • a = x) ∧ v = ∑ a ∈ s, w a * dist a x ^ 2}

/-- Definitional unfolding of `effectivePointVariance`. -/
theorem effectivePointVariance_def (A : Set E) (x : E) :
    effectivePointVariance A x =
      sInf {v : ℝ | ∃ (s : Finset E) (w : E → ℝ),
        (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
          (∑ a ∈ s, w a • a = x) ∧ v = ∑ a ∈ s, w a * dist a x ^ 2} := by
  rfl

/-- Pointwise effective variance is nonnegative. -/
theorem effectivePointVariance_nonneg {A : Set E} {x : E} : 0 ≤ effectivePointVariance A x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨s, w, _, hw, _, _, rfl⟩
  exact Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha).le (sq_nonneg _)

private lemma bddBelow_effectivePointVariance_set (A : Set E) (x : E) :
    BddBelow {v : ℝ | ∃ (s : Finset E) (w : E → ℝ),
      (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
        (∑ a ∈ s, w a • a = x) ∧ v = ∑ a ∈ s, w a * dist a x ^ 2} :=
  ⟨0, by rintro _ ⟨s, w, _, hw, _, _, rfl⟩; exact Finset.sum_nonneg fun a ha ↦
    mul_nonneg (hw a ha).le (sq_nonneg _)⟩

/-- Upper bound on `effectivePointVariance A x` from any finite strictly-positive convex
representation of `x` in `A`. -/
theorem effectivePointVariance_le_sum {A : Set E} {x : E} {s : Finset E} {w : E → ℝ}
    (hs : (s : Set E) ⊆ A) (hw : ∀ a ∈ s, 0 < w a) (hsum : ∑ a ∈ s, w a = 1)
    (hx : ∑ a ∈ s, w a • a = x) :
    effectivePointVariance A x ≤ ∑ a ∈ s, w a * dist a x ^ 2 :=
  csInf_le (bddBelow_effectivePointVariance_set A x) ⟨s, w, hs, hw, hsum, hx, rfl⟩

/-- Grouping lemma: any indexed nonnegative convex combination `x = ∑ i ∈ t, p i • z i` with
`z i ∈ A` (possibly with duplicate targets or zero weights) bounds `effectivePointVariance A x`
above by `∑ i ∈ t, p i * dist (z i) x ^ 2`. -/
theorem effectivePointVariance_le_sum_indexed {ι : Type*} {A : Set E} {x : E} {t : Finset ι}
    {p : ι → ℝ} {z : ι → E} (hz : ∀ i ∈ t, z i ∈ A) (hp : ∀ i ∈ t, 0 ≤ p i)
    (hsum : ∑ i ∈ t, p i = 1) (hx : ∑ i ∈ t, p i • z i = x) :
    effectivePointVariance A x ≤ ∑ i ∈ t, p i * dist (z i) x ^ 2 := by
  classical
  let tpos : Finset ι := t.filter (fun i ↦ 0 < p i)
  let s : Finset E := tpos.image z
  let w : E → ℝ := fun c ↦ ∑ i ∈ tpos with z i = c, p i
  have hsub_t : ∀ i ∈ t, i ∉ tpos → p i = 0 := by
    intro i hi hni
    simp only [tpos, Finset.mem_filter, not_and, not_lt] at hni
    exact le_antisymm (hni hi) (hp i hi)
  have hsum_pos_real : ∀ (f : ι → ℝ),
      (∀ i ∈ t, p i = 0 → f i = 0) → ∑ i ∈ tpos, f i = ∑ i ∈ t, f i := by
    intro f hf
    rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < p i) t)]
    intro i hi hni
    exact hf i hi (hsub_t i hi hni)
  have hsum_pos_vec : ∀ (f : ι → E),
      (∀ i ∈ t, p i = 0 → f i = 0) → ∑ i ∈ tpos, f i = ∑ i ∈ t, f i := by
    intro f hf
    rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < p i) t)]
    intro i hi hni
    exact hf i hi (hsub_t i hi hni)
  have hs_sub : (s : Set E) ⊆ A := by
    intro c hc
    rw [Finset.mem_coe, Finset.mem_image] at hc
    rcases hc with ⟨i, hi, rfl⟩
    exact hz i (Finset.filter_subset (fun i ↦ 0 < p i) t hi)
  have hw_pos : ∀ c ∈ s, 0 < w c := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨i, hi, rfl⟩
    have hi_mem : i ∈ tpos.filter (fun j ↦ z j = z i) := Finset.mem_filter.mpr ⟨hi, rfl⟩
    refine lt_of_lt_of_le (Finset.mem_filter.mp hi).2 ?_
    exact Finset.single_le_sum
      (fun j hj ↦ (Finset.mem_filter.mp (Finset.filter_subset _ _ hj)).2.le) hi_mem
  have hw_sum : ∑ c ∈ s, w c = 1 := by
    have hfib : ∑ c ∈ s, w c = ∑ c ∈ s, ∑ i ∈ tpos with z i = c, p i := rfl
    rw [hfib, Finset.sum_fiberwise_of_maps_to (s := tpos) (t := s) (g := z)
      (fun i hi ↦ Finset.mem_image_of_mem z hi) p,
      hsum_pos_real p (fun _ _ hi0 ↦ hi0), hsum]
  have hw_center : ∑ c ∈ s, w c • c = x := by
    have hfib : ∑ c ∈ s, w c • c = ∑ c ∈ s, ∑ i ∈ tpos with z i = c, p i • z i := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (s := tpos) (t := s) (g := z)
      (fun i hi ↦ Finset.mem_image_of_mem z hi) (fun i ↦ p i • z i),
      hsum_pos_vec (fun i ↦ p i • z i) (fun i _ hi0 ↦ by rw [hi0, zero_smul]), hx]
  have hvar_eq : ∑ c ∈ s, w c * dist c x ^ 2 = ∑ i ∈ t, p i * dist (z i) x ^ 2 := by
    have hfib : ∑ c ∈ s, w c * dist c x ^ 2 =
        ∑ c ∈ s, ∑ i ∈ tpos with z i = c, p i * dist (z i) x ^ 2 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (s := tpos) (t := s) (g := z)
      (fun i hi ↦ Finset.mem_image_of_mem z hi) (fun i ↦ p i * dist (z i) x ^ 2)]
    exact hsum_pos_real (fun i ↦ p i * dist (z i) x ^ 2) (fun i _ hi0 ↦ by rw [hi0, zero_mul])
  rw [← hvar_eq]
  exact effectivePointVariance_le_sum hs_sub hw_pos hw_sum hw_center

/-- Every point `x ∈ convexHull ℝ A` can be written as a finite strictly-positive convex
combination of elements of `A`. -/
theorem exists_positive_combo_of_mem_convexHull {A : Set E} {x : E} (hx : x ∈ convexHull ℝ A) :
    ∃ (s : Finset E) (w : E → ℝ),
      (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
        (∑ a ∈ s, w a • a = x) := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨t, htA, hxt⟩
  rw [Finset.mem_convexHull'] at hxt
  rcases hxt with ⟨w, hw0, hw1, hwx⟩
  let s := t.filter (fun a ↦ 0 < w a)
  have hzero : ∀ a ∈ t, a ∉ s → w a = 0 := by
    intro a ha hna
    simp only [s, Finset.mem_filter, not_and, not_lt] at hna
    exact le_antisymm (hna ha) (hw0 a ha)
  refine ⟨s, w, (Finset.coe_subset.mpr (Finset.filter_subset (fun a ↦ 0 < w a) t)).trans htA,
    fun a ha ↦ (Finset.mem_filter.mp ha).2, ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.filter_subset (fun a ↦ 0 < w a) t) hzero] at hw1
    exact hw1
  · rw [← Finset.sum_subset (Finset.filter_subset (fun a ↦ 0 < w a) t)
      (fun a ha hna ↦ by simp [hzero a ha hna])] at hwx
    exact hwx

private lemma exists_finset_lt_of_effectivePointVariance_lt {A : Set E} {x : E} {r : ℝ}
    (hx : x ∈ convexHull ℝ A) (hr : effectivePointVariance A x < r) :
    ∃ (s : Finset E) (w : E → ℝ),
      (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
        (∑ a ∈ s, w a • a = x) ∧ ∑ a ∈ s, w a * dist a x ^ 2 < r := by
  obtain ⟨s₀, w₀, hs₀, hw₀, h1, hx0⟩ := exists_positive_combo_of_mem_convexHull hx
  have hne : {v : ℝ | ∃ (s : Finset E) (w : E → ℝ),
      (s : Set E) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
        (∑ a ∈ s, w a • a = x) ∧ v = ∑ a ∈ s, w a * dist a x ^ 2}.Nonempty :=
    ⟨∑ a ∈ s₀, w₀ a * dist a x ^ 2, s₀, w₀, hs₀, hw₀, h1, hx0, rfl⟩
  obtain ⟨v, ⟨s, w, hs, hw, hsum, hxw, rfl⟩, hvr⟩ :=
    (csInf_lt_iff (bddBelow_effectivePointVariance_set A x) hne).mp hr
  exact ⟨s, w, hs, hw, hsum, hxw, hvr⟩

/-- In a real inner product space, `effectivePointVariance A x + dist x c ^ 2` is bounded above by
`Metric.circumradius A c ^ 2` for every bounded `A`, `x ∈ convexHull ℝ A`, and `c`. -/
theorem effectivePointVariance_add_dist_sq_le_circumradius_sq {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : Set F} (hbdd : Bornology.IsBounded A)
    {x : F} (hx : x ∈ convexHull ℝ A) (c : F) :
    effectivePointVariance A x + dist x c ^ 2 ≤ Metric.circumradius A c ^ 2 := by
  obtain ⟨s, w, hs, hw, hsum, hxw⟩ := exists_positive_combo_of_mem_convexHull hx
  have hcenter : ∑ a ∈ s, w a • (a - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hxw, ← Finset.sum_smul, hsum, one_smul, sub_self]
  have hid : ∑ a ∈ s, w a * dist a c ^ 2 =
      ∑ a ∈ s, w a * dist a x ^ 2 + dist x c ^ 2 := by
    have hpt : ∀ a ∈ s, w a * dist a c ^ 2 =
        w a * dist a x ^ 2 + 2 * inner ℝ (w a • (a - x)) (x - c) + w a * dist x c ^ 2 := by
      intro a _
      have heq : a - c = (a - x) + (x - c) := by abel
      rw [dist_eq_norm, heq, norm_add_sq_real, real_inner_smul_left]
      simp only [dist_eq_norm]
      ring
    calc ∑ a ∈ s, w a * dist a c ^ 2
        = ∑ a ∈ s, (w a * dist a x ^ 2 + 2 * inner ℝ (w a • (a - x)) (x - c) +
            w a * dist x c ^ 2) := Finset.sum_congr rfl hpt
      _ = (∑ a ∈ s, w a * dist a x ^ 2) +
            2 * inner ℝ (∑ a ∈ s, w a • (a - x)) (x - c) +
            (∑ a ∈ s, w a) * dist x c ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, Finset.sum_mul]
      _ = ∑ a ∈ s, w a * dist a x ^ 2 + dist x c ^ 2 := by
          rw [hcenter, inner_zero_left, hsum, mul_zero, add_zero, one_mul]
  have hle_rad : ∑ a ∈ s, w a * dist a c ^ 2 ≤ Metric.circumradius A c ^ 2 := by
    have hpt : ∀ a ∈ s, w a * dist a c ^ 2 ≤ w a * Metric.circumradius A c ^ 2 := by
      intro a ha
      refine mul_le_mul_of_nonneg_left ?_ (hw a ha).le
      rw [dist_comm]
      exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_circumradius hbdd (hs ha) c) 2
    calc ∑ a ∈ s, w a * dist a c ^ 2
        ≤ ∑ a ∈ s, w a * Metric.circumradius A c ^ 2 := Finset.sum_le_sum hpt
      _ = Metric.circumradius A c ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have heff : effectivePointVariance A x ≤ ∑ a ∈ s, w a * dist a x ^ 2 :=
    effectivePointVariance_le_sum hs hw hsum hxw
  linarith

/-- Cassels's effective variance $v^2(A) = \sup_{x \in \mathrm{conv}(A)} v_A^2(x)$. -/
noncomputable def effectiveVariance (A : Set E) : ℝ :=
  sSup (effectivePointVariance A '' convexHull ℝ A)

/-- Definitional unfolding of `effectiveVariance`. -/
theorem effectiveVariance_def (A : Set E) :
    effectiveVariance A = sSup (effectivePointVariance A '' convexHull ℝ A) := by
  rfl

/-- Effective variance is always nonnegative. -/
theorem effectiveVariance_nonneg {A : Set E} : 0 ≤ effectiveVariance A := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact effectivePointVariance_nonneg

@[simp]
theorem effectiveVariance_empty : effectiveVariance (∅ : Set E) = 0 := by
  simp [effectiveVariance_def]

private lemma bddAbove_effectivePointVariance_image {A : Set E} (hbdd : Bornology.IsBounded A) :
    BddAbove (effectivePointVariance A '' convexHull ℝ A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall a₀
  have hconv : convexHull ℝ A ⊆ Metric.closedBall a₀ R :=
    convexHull_min hR (convex_closedBall a₀ R)
  refine ⟨(max R 0 * 2) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, w, hs, hw, hsum, hxw⟩ := exists_positive_combo_of_mem_convexHull hx
  refine (effectivePointVariance_le_sum hs hw hsum hxw).trans ?_
  have hle : ∀ a ∈ s, w a * dist a x ^ 2 ≤ w a * (max R 0 * 2) ^ 2 := by
    intro a ha
    refine mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have hda : dist a a₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR (hs ha))).trans (le_max_left R 0)
    have hdx : dist x a₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hconv hx)).trans (le_max_left R 0)
    have htri : dist a x ≤ max R 0 * 2 := by
      calc dist a x ≤ dist a a₀ + dist a₀ x := dist_triangle a a₀ x
        _ = dist a a₀ + dist x a₀ := by rw [dist_comm a₀ x]
        _ ≤ max R 0 + max R 0 := add_le_add hda hdx
        _ = max R 0 * 2 := by ring
    exact pow_le_pow_left₀ dist_nonneg htri 2
  calc ∑ a ∈ s, w a * dist a x ^ 2
      ≤ ∑ a ∈ s, w a * (max R 0 * 2) ^ 2 := Finset.sum_le_sum hle
    _ = (max R 0 * 2) ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- For any bounded set `A` and `x ∈ convexHull ℝ A`,
`effectivePointVariance A x ≤ effectiveVariance A`. -/
theorem effectivePointVariance_le_effectiveVariance {A : Set E} (hbdd : Bornology.IsBounded A)
    {x : E} (hx : x ∈ convexHull ℝ A) :
    effectivePointVariance A x ≤ effectiveVariance A :=
  le_csSup (bddAbove_effectivePointVariance_image hbdd) ⟨x, hx, rfl⟩

/-- The effective standard deviation $v(A) = \sqrt{v^2(A)}$. -/
noncomputable def effectiveStdDev (A : Set E) : ℝ :=
  Real.sqrt (effectiveVariance A)

/-- Definitional unfolding of `effectiveStdDev`. -/
theorem effectiveStdDev_def (A : Set E) :
    effectiveStdDev A = Real.sqrt (effectiveVariance A) := by
  rfl

/-- Effective standard deviation is always nonnegative. -/
theorem effectiveStdDev_nonneg {A : Set E} : 0 ≤ effectiveStdDev A :=
  Real.sqrt_nonneg _

@[simp]
theorem effectiveStdDev_sq (A : Set E) : effectiveStdDev A ^ 2 = effectiveVariance A :=
  Real.sq_sqrt effectiveVariance_nonneg

/-- Cassels's subadditivity of effective variance: for bounded sets $A, B$ in a real inner product
space, $v^2(A + B) \le v^2(A) + v^2(B)$. -/
theorem cassels_theorem {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A B : Set F} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    effectiveVariance (A + B) ≤ effectiveVariance A + effectiveVariance B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [Set.empty_add, effectiveVariance_empty]
    linarith [effectiveVariance_nonneg (A := (∅ : Set F)), effectiveVariance_nonneg (A := B)]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · rw [Set.add_empty, effectiveVariance_empty]
    linarith [effectiveVariance_nonneg (A := A), effectiveVariance_nonneg (A := (∅ : Set F))]
  rw [effectiveVariance_def]
  refine csSup_le ((hAne.add hBne).convexHull.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [convexHull_add] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, p, hs, hp, hp1, hpx, hps⟩ := exists_finset_lt_of_effectivePointVariance_lt hx
    (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨t, q, ht, hq, hq1, hqy, hqt⟩ := exists_finset_lt_of_effectivePointVariance_lt hy
    (lt_add_of_pos_right _ (half_pos hε))
  let idx : Finset (F × F) := s ×ˢ t
  let w : F × F → ℝ := fun ab ↦ p ab.1 * q ab.2
  let pts : F × F → F := fun ab ↦ ab.1 + ab.2
  have hpts : ∀ ab ∈ idx, pts ab ∈ A + B := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact Set.add_mem_add (hs hab.1) (ht hab.2)
  have hw0 : ∀ ab ∈ idx, 0 ≤ w ab := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact mul_nonneg (hp a hab.1).le (hq b hab.2).le
  have hw1 : ∑ ab ∈ idx, w ab = 1 := by
    simp only [idx, w, Finset.sum_product, ← Finset.mul_sum, hq1, mul_one, hp1]
  have hwx : ∑ ab ∈ idx, w ab • pts ab = x + y := by
    simp only [idx, w, pts, Finset.sum_product, smul_add, Finset.sum_add_distrib]
    have h1 : ∑ a ∈ s, ∑ b ∈ t, (p a * q b) • a = x := by
      have h' : ∀ a ∈ s, ∑ b ∈ t, (p a * q b) • a = p a • a := fun a _ ↦ by
        simp_rw [mul_comm (p a), mul_smul, ← Finset.sum_smul, hq1, one_smul]
      rw [Finset.sum_congr rfl h', hpx]
    have h2 : ∑ a ∈ s, ∑ b ∈ t, (p a * q b) • b = y := by
      have h' : ∀ a ∈ s, ∑ b ∈ t, (p a * q b) • b = p a • y := fun a _ ↦ by
        simp_rw [mul_smul, ← Finset.smul_sum, hqy]
      rw [Finset.sum_congr rfl h', ← Finset.sum_smul, hp1, one_smul]
    rw [h1, h2]
  have hzero1 : ∑ a ∈ s, p a • (a - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hpx, ← Finset.sum_smul, hp1, one_smul, sub_self]
  have hzero2 : ∑ b ∈ t, q b • (b - y) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hqy, ← Finset.sum_smul, hq1, one_smul, sub_self]
  have hmid : ∑ a ∈ s, ∑ b ∈ t, 2 * inner ℝ (p a • (a - x)) (q b • (b - y)) = 0 := by
    calc ∑ a ∈ s, ∑ b ∈ t, 2 * inner ℝ (p a • (a - x)) (q b • (b - y))
        = 2 * ∑ a ∈ s, ∑ b ∈ t, inner ℝ (p a • (a - x)) (q b • (b - y)) := by
          simp_rw [← Finset.mul_sum]
      _ = 2 * inner ℝ (∑ a ∈ s, p a • (a - x)) (∑ b ∈ t, q b • (b - y)) := by
          simp_rw [sum_inner, inner_sum]
      _ = 0 := by rw [hzero1, inner_zero_left, mul_zero]
  have hvar : ∑ ab ∈ idx, w ab * dist (pts ab) (x + y) ^ 2 =
      (∑ a ∈ s, p a * dist a x ^ 2) + (∑ b ∈ t, q b * dist b y ^ 2) := by
    have hpt : ∀ a ∈ s, ∀ b ∈ t, (p a * q b) * dist (a + b) (x + y) ^ 2 =
        q b * (p a * dist a x ^ 2) +
          2 * inner ℝ (p a • (a - x)) (q b • (b - y)) +
          p a * (q b * dist b y ^ 2) := by
      intro a _ b _
      have heq : (a + b) - (x + y) = (a - x) + (b - y) := by abel
      rw [dist_eq_norm, heq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
      simp only [dist_eq_norm]
      ring
    calc ∑ ab ∈ idx, w ab * dist (pts ab) (x + y) ^ 2
        = ∑ a ∈ s, ∑ b ∈ t, (p a * q b) * dist (a + b) (x + y) ^ 2 := by
          rw [Finset.sum_product]
      _ = ∑ a ∈ s, ∑ b ∈ t, (q b * (p a * dist a x ^ 2) +
            2 * inner ℝ (p a • (a - x)) (q b • (b - y)) +
            p a * (q b * dist b y ^ 2)) :=
          Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hpt a ha b hb
      _ = (∑ a ∈ s, ∑ b ∈ t, q b * (p a * dist a x ^ 2)) +
            (∑ a ∈ s, ∑ b ∈ t, 2 * inner ℝ (p a • (a - x)) (q b • (b - y))) +
            (∑ a ∈ s, ∑ b ∈ t, p a * (q b * dist b y ^ 2)) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ a ∈ s, p a * dist a x ^ 2) + (∑ b ∈ t, q b * dist b y ^ 2) := by
          rw [hmid, add_zero]
          have hA_sum : ∑ a ∈ s, ∑ b ∈ t, q b * (p a * dist a x ^ 2) =
              ∑ a ∈ s, p a * dist a x ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
            rw [← Finset.sum_mul, hq1, one_mul]
          have hB_sum : ∑ a ∈ s, ∑ b ∈ t, p a * (q b * dist b y ^ 2) =
              ∑ b ∈ t, q b * dist b y ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
          rw [hA_sum, hB_sum]
  have hle_sum : effectivePointVariance (A + B) (x + y) ≤
      (∑ a ∈ s, p a * dist a x ^ 2) + (∑ b ∈ t, q b * dist b y ^ 2) := by
    rw [← hvar]
    exact effectivePointVariance_le_sum_indexed hpts hw0 hw1 hwx
  have heffA : effectivePointVariance A x ≤ effectiveVariance A :=
    effectivePointVariance_le_effectiveVariance hA hx
  have heffB : effectivePointVariance B y ≤ effectiveVariance B :=
    effectivePointVariance_le_effectiveVariance hB hy
  linarith

/-- For any bounded set `A`, $d(A) \le v(A)$. -/
theorem hullHausdorffDist_le_effectiveStdDev {A : Set E} (hbdd : Bornology.IsBounded A) :
    hullHausdorffDist A ≤ effectiveStdDev A := by
  refine hullHausdorffDist_le_of_nonneg hbdd effectiveStdDev_nonneg fun x hx ↦ ?_
  have hsq : Metric.infDist x A ^ 2 ≤ effectiveVariance A := by
    refine le_trans ?_ (effectivePointVariance_le_effectiveVariance hbdd hx)
    refine le_csInf ?_ ?_
    · obtain ⟨s, w, hs, hw, hsum, hxw⟩ := exists_positive_combo_of_mem_convexHull hx
      exact ⟨∑ a ∈ s, w a * dist a x ^ 2, s, w, hs, hw, hsum, hxw, rfl⟩
    · rintro _ ⟨s, w, hs, hw, hsum, _, rfl⟩
      have hpt : ∀ a ∈ s, w a * Metric.infDist x A ^ 2 ≤ w a * dist a x ^ 2 := by
        intro a ha
        refine mul_le_mul_of_nonneg_left ?_ (hw a ha).le
        rw [dist_comm]
        exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (hs ha)) 2
      calc Metric.infDist x A ^ 2
          = (∑ a ∈ s, w a) * Metric.infDist x A ^ 2 := by rw [hsum, one_mul]
        _ = ∑ a ∈ s, w a * Metric.infDist x A ^ 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ a ∈ s, w a * dist a x ^ 2 := Finset.sum_le_sum hpt
  exact Real.le_sqrt_of_sq_le hsq

/-- In a real inner product space, $v(A) \le \mathrm{rad}(A)$ for every bounded set `A`. -/
theorem effectiveStdDev_le_minEnclosingRadius {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : Set F} (hbdd : Bornology.IsBounded A) :
    effectiveStdDev A ≤ minEnclosingRadius A := by
  rw [effectiveStdDev_def, Real.sqrt_le_iff]
  refine ⟨minEnclosingRadius_nonneg, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  rw [effectiveVariance_def]
  refine csSup_le (hAne.convexHull.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hle_rad : Real.sqrt (effectivePointVariance A x) ≤ minEnclosingRadius A := by
    rw [minEnclosingRadius_def]
    refine le_csInf (Set.range_nonempty (Metric.circumradius A)) ?_
    rintro _ ⟨c, rfl⟩
    have h2 := effectivePointVariance_add_dist_sq_le_circumradius_sq hbdd hx c
    exact Real.sqrt_le_iff.mpr
      ⟨Metric.circumradius_nonneg A c, by nlinarith [sq_nonneg (dist x c)]⟩
  calc effectivePointVariance A x
      = Real.sqrt (effectivePointVariance A x) ^ 2 :=
        (Real.sq_sqrt effectivePointVariance_nonneg).symm
    _ ≤ minEnclosingRadius A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_rad 2

/-- For any bounded set `A` in a real inner product space, $d(A) \le \mathrm{rad}(A)$. -/
theorem hullHausdorffDist_le_minEnclosingRadius {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : Set F} (hbdd : Bornology.IsBounded A) :
    hullHausdorffDist A ≤ minEnclosingRadius A :=
  (hullHausdorffDist_le_effectiveStdDev hbdd).trans (effectiveStdDev_le_minEnclosingRadius hbdd)

/-- Starr's bound for two-summand Minkowski sums: for bounded sets $A, B$ in a real inner product
space, $d^2(A + B) \le \mathrm{rad}^2(A) + \mathrm{rad}^2(B)$. -/
theorem starr_theorem {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A B : Set F} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    hullHausdorffDist (A + B) ^ 2 ≤ minEnclosingRadius A ^ 2 + minEnclosingRadius B ^ 2 := by
  have hd : hullHausdorffDist (A + B) ≤ effectiveStdDev (A + B) :=
    hullHausdorffDist_le_effectiveStdDev (hA.add hB)
  have hd_sq : hullHausdorffDist (A + B) ^ 2 ≤ effectiveVariance (A + B) := by
    calc hullHausdorffDist (A + B) ^ 2
        ≤ effectiveStdDev (A + B) ^ 2 :=
          pow_le_pow_left₀ hullHausdorffDist_nonneg hd 2
      _ = effectiveVariance (A + B) := effectiveStdDev_sq _
  have hcas := cassels_theorem hA hB
  have hradA : effectiveVariance A ≤ minEnclosingRadius A ^ 2 := by
    rw [← effectiveStdDev_sq A]
    exact pow_le_pow_left₀ effectiveStdDev_nonneg (effectiveStdDev_le_minEnclosingRadius hA) 2
  have hradB : effectiveVariance B ≤ minEnclosingRadius B ^ 2 := by
    rw [← effectiveStdDev_sq B]
    exact pow_le_pow_left₀ effectiveStdDev_nonneg (effectiveStdDev_le_minEnclosingRadius hB) 2
  linarith

end EffectiveVariance

/-! ### Generalized Hausdorff Distance with Respect to a Centrally Symmetric Convex Body -/

section GeneralizedHausdorff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a finite-dimensional real normed space, compactness, convexity, nonempty interior, and
central symmetry are jointly equivalent to `Convex.IsCenteredSymmetricConvexBody K`. -/
theorem isCenteredSymmetricConvexBody_iff_compact [FiniteDimensional ℝ E] {K : Set E} :
    Convex.IsCenteredSymmetricConvexBody K ↔
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ (∀ x ∈ K, -x ∈ K) := by
  rw [Convex.isCenteredSymmetricConvexBody_iff]
  constructor
  · rintro ⟨hconv, hclosed, hbdd, h0int, hsymm⟩
    exact ⟨isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩, hconv, ⟨0, h0int⟩, hsymm⟩
  · rintro ⟨hcomp, hconv, ⟨x₀, hx₀⟩, hsymm⟩
    have hclosed_bdd := isCompact_iff_isClosed_bounded.mp hcomp
    have hneg_mem_int : -x₀ ∈ interior K := by
      have himg : (Homeomorph.neg E : E → E) '' K = K := by
        ext x
        simp only [mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hsymm y hy,
          fun hx ↦ ⟨-x, hsymm x hx, by simp [Homeomorph.neg]⟩⟩
      have hmem : -x₀ ∈ (Homeomorph.neg E : E → E) '' interior K := ⟨x₀, hx₀, rfl⟩
      rw [(Homeomorph.neg E).image_interior, himg] at hmem
      exact hmem
    have h0int : (0 : E) ∈ interior K := by
      have hmid := hconv.interior hx₀ hneg_mem_int (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa [smul_neg] using hmid
    exact ⟨hconv, hclosed_bdd.1, hclosed_bdd.2, h0int, hsymm⟩

/-- The generalized Hausdorff distance
$d^{(K)}(A) = \inf \{r \ge 0 \mid \mathrm{conv}(A) \subseteq A + r K\}$
with respect to a convex body $K$. -/
noncomputable def genHullHausdorffDist (K A : Set E) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ convexHull ℝ A ⊆ A + r • K}

/-- Definitional unfolding of `genHullHausdorffDist`. -/
theorem genHullHausdorffDist_def (K A : Set E) :
    genHullHausdorffDist K A = sInf {r : ℝ | 0 ≤ r ∧ convexHull ℝ A ⊆ A + r • K} := by
  rfl

/-- The generalized Hausdorff distance `genHullHausdorffDist K A` is nonnegative. -/
theorem genHullHausdorffDist_nonneg {K A : Set E} : 0 ≤ genHullHausdorffDist K A :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- For any centered symmetric convex body `K` and bounded set `A`,
$d^{(K)}(A) = \sup_{a \in \mathrm{conv}(A)} \inf_{x \in A} \|x - a\|_K$. -/
theorem genHullHausdorffDist_eq_sSup_sInf_gauge {K A : Set E}
    (hK : Convex.IsCenteredSymmetricConvexBody K) (hA : Bornology.IsBounded A) :
    genHullHausdorffDist K A =
      sSup ((fun a ↦ sInf ((fun x ↦ gauge K (x - a)) '' A)) '' convexHull ℝ A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h0 : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ convexHull ℝ (∅ : Set E) ⊆ ∅ + r • K} := by
      simp
    have hle : genHullHausdorffDist K ∅ ≤ 0 := by
      rw [genHullHausdorffDist_def]
      exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩ h0
    simp [le_antisymm hle genHullHausdorffDist_nonneg]
  obtain ⟨_, C, _, hCpos, hC⟩ := hK.exists_gauge_equiv_norm
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨M, hM⟩ := hA.subset_closedBall a₀
  have hconv_sub : convexHull ℝ A ⊆ Metric.closedBall a₀ M :=
    convexHull_min hM (convex_closedBall a₀ M)
  let f : E → ℝ := fun a ↦ sInf ((fun x ↦ gauge K (x - a)) '' A)
  let R : ℝ := sSup (f '' convexHull ℝ A)
  have hR_bdd : BddAbove (f '' convexHull ℝ A) := by
    refine ⟨C * max M 0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hinf_le : f a ≤ gauge K (a₀ - a) :=
      csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact gauge_nonneg _⟩ ⟨a₀, ha₀, rfl⟩
    refine hinf_le.trans ((hC (a₀ - a)).2.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hCpos.le
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.mem_closedBall.mp (hconv_sub ha)).trans (le_max_left M 0)
  have hR_nonneg : 0 ≤ R :=
    Real.sSup_nonneg fun _ ⟨a, _, ha_eq⟩ ↦
      ha_eq ▸ Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ gauge_nonneg _
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hr_pos : 0 < R + ε := by linarith
    have hsub : convexHull ℝ A ⊆ A + (R + ε) • K := by
      intro a ha
      have hinf_lt : f a < R + ε :=
        lt_of_le_of_lt (le_csSup hR_bdd ⟨a, ha, rfl⟩) (lt_add_of_pos_right R hε)
      have hne_im : ((fun x ↦ gauge K (x - a)) '' A).Nonempty := ⟨gauge K (a₀ - a), a₀, ha₀, rfl⟩
      obtain ⟨_, ⟨x, hxA, rfl⟩, hgx⟩ :=
        (csInf_lt_iff ⟨0, by rintro _ ⟨y, _, rfl⟩; exact gauge_nonneg _⟩ hne_im).mp hinf_lt
      let k : E := (R + ε)⁻¹ • (a - x)
      have hk_gauge : gauge K k ≤ 1 := by
        dsimp [k]
        rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hr_pos), ← neg_sub x a, hK.gauge_neg]
        calc (R + ε)⁻¹ * gauge K (x - a)
            ≤ (R + ε)⁻¹ * (R + ε) := mul_le_mul_of_nonneg_left hgx.le (inv_pos.mpr hr_pos).le
          _ = 1 := inv_mul_cancel₀ hr_pos.ne'
      have hk_mem : k ∈ K := hK.mem_iff_gauge_le_one.mpr hk_gauge
      have ha_eq : a = x + (R + ε) • k := by
        dsimp [k]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        abel
      rw [ha_eq]
      exact Set.add_mem_add hxA (Set.smul_mem_smul_set hk_mem)
    rw [genHullHausdorffDist_def]
    exact csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨hr_pos.le, hsub⟩
  · have hnonempty : {r : ℝ | 0 ≤ r ∧ convexHull ℝ A ⊆ A + r • K}.Nonempty := by
      refine ⟨C * max M 0 + 1, by positivity, fun a ha ↦ ?_⟩
      let k : E := (C * max M 0 + 1)⁻¹ • (a - a₀)
      have hk_pos : 0 < C * max M 0 + 1 := by positivity
      have hk_gauge : gauge K k ≤ 1 := by
        dsimp [k]
        rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hk_pos)]
        have hna : ‖a - a₀‖ ≤ max M 0 := by
          rw [← dist_eq_norm]
          exact (Metric.mem_closedBall.mp (hconv_sub ha)).trans (le_max_left M 0)
        calc (C * max M 0 + 1)⁻¹ * gauge K (a - a₀)
            ≤ (C * max M 0 + 1)⁻¹ * (C * ‖a - a₀‖) :=
              mul_le_mul_of_nonneg_left (hC (a - a₀)).2 (inv_pos.mpr hk_pos).le
          _ ≤ (C * max M 0 + 1)⁻¹ * (C * max M 0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hna hCpos.le)
                (inv_pos.mpr hk_pos).le
          _ ≤ (C * max M 0 + 1)⁻¹ * (C * max M 0 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hk_pos).le
          _ = 1 := inv_mul_cancel₀ hk_pos.ne'
      have ha_eq : a = a₀ + (C * max M 0 + 1) • k := by
        dsimp [k]; rw [smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]; abel
      rw [ha_eq]
      exact Set.add_mem_add ha₀ (Set.smul_mem_smul_set (hK.mem_iff_gauge_le_one.mpr hk_gauge))
    rw [genHullHausdorffDist_def]
    refine le_csInf hnonempty ?_
    rintro r ⟨hr0, hrsub⟩
    refine csSup_le ⟨f a₀, a₀, subset_convexHull ℝ A ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hxA, y, ⟨k, hkK, rfl⟩, hxy⟩ := Set.mem_add.mp (hrsub ha)
    have hdist : gauge K (x - a) ≤ r := by
      have heq : x - a = -(r • k) := by rw [← hxy]; abel
      rw [heq, hK.gauge_neg, hK.gauge_smul, abs_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 (hK.mem_iff_gauge_le_one.mp hkK)
    have hinf_le : f a ≤ gauge K (x - a) :=
      csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact gauge_nonneg _⟩ ⟨x, hxA, rfl⟩
    exact hinf_le.trans hdist

end GeneralizedHausdorff

end Papers.arxiv_2407_07033
