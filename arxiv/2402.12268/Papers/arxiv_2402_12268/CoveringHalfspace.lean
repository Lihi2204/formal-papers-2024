module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.QuantitativeHelly

import PaperLib.Geometry.Convex.Blaschke
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Covering Halfspaces, Blaschke Interior Nets, and `(2d + 1)`-Helly Thresholds

This module formalizes the geometric ingredients of Section 3 of Nóra Frankl, Attila Jung, and
István Tomon, *The quantitative fractional Helly theorem* (`arXiv:2402.12268`), inside
`namespace Papers.arxiv_2402_12268`:

1. **Coordinate covering halfspaces** (`coordHalfspace`, `coveringHalfspaceParam`,
   `coveringHalfspace`, `volume_inter_coveringHalfspace`,
   `coveringHalfspaceParam_unique_of_one_lt_volume`): for `1 ≤ d` and any bounded convex set
   `K ⊆ EuclideanSpace ℝ (Fin d)` of volume at least `1`, there is a canonical minimum real
   parameter `t` (unique whenever `1 < volume K`) such that `volume (K ∩ {x | x_{d-1} ≤ t}) = 1`.
2. **Blaschke finite interior-covering net** (`exists_finite_interior_cover_closedBall`):
   compactness of convex bodies in `closedBall 0 R` of volume at least `w` under the Hausdorff
   metric yields a finite family of `m'(d, R, w, θ)` convex bodies of volume at least `θ * w`
   whose interiors cover the family.
3. **Volume-preserving John normalization** (`exists_volume_preserving_subset_closedBall_sq`):
   every bounded convex set `L ⊆ EuclideanSpace ℝ (Fin d)` of volume `1` admits a volume-preserving
   affine equivalence sending `closure L` into `closedBall 0 (d ^ 2)`.
4. **Optimal `(2d + 1)`-set Helly volume threshold** (`IsHellyVolume2dPlus1Bound`,
   `hellyVolume2dPlus1`, `isGreatest_hellyVolume2dPlus1`,
   `rpow_neg_four_mul_le_hellyVolume2dPlus1`): exact supremum volume bound `w(d) ≥ d ^ (-4 * d)`
   for `(2d + 1)`-tuples whose `(2d)`-subtuples intersect in volume at least `1`.

## Main declarations

- `Papers.arxiv_2402_12268.coordHalfspace`,
  `Papers.arxiv_2402_12268.coordHalfspace_def`,
  `Papers.arxiv_2402_12268.mem_coordHalfspace_iff`,
  `Papers.arxiv_2402_12268.convex_coordHalfspace`,
  `Papers.arxiv_2402_12268.isClosed_coordHalfspace`,
  `Papers.arxiv_2402_12268.coordHalfspace_mono`
- `Papers.arxiv_2402_12268.coveringHalfspaceParam`,
  `Papers.arxiv_2402_12268.coveringHalfspaceParam_def`,
  `Papers.arxiv_2402_12268.coveringHalfspace`,
  `Papers.arxiv_2402_12268.coveringHalfspace_def`,
  `Papers.arxiv_2402_12268.volume_inter_coveringHalfspace`,
  `Papers.arxiv_2402_12268.coveringHalfspace_mono_of_param_le`,
  `Papers.arxiv_2402_12268.coveringHalfspaceParam_unique_of_one_lt_volume`
- `Papers.arxiv_2402_12268.exists_finite_interior_cover_closedBall`
- `Papers.arxiv_2402_12268.exists_volume_preserving_subset_closedBall_sq`
- `Papers.arxiv_2402_12268.IsHellyVolume2dPlus1Bound`,
  `Papers.arxiv_2402_12268.isHellyVolume2dPlus1Bound_def`,
  `Papers.arxiv_2402_12268.isHellyVolume2dPlus1Bound_iff`,
  `Papers.arxiv_2402_12268.hellyVolume2dPlus1`,
  `Papers.arxiv_2402_12268.hellyVolume2dPlus1_def`,
  `Papers.arxiv_2402_12268.isGreatest_hellyVolume2dPlus1`,
  `Papers.arxiv_2402_12268.rpow_neg_four_mul_le_hellyVolume2dPlus1`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`), Section 3:
- Covering halfspace `H(t)` (line 188): `coordHalfspace`, `coveringHalfspaceParam`,
  `coveringHalfspace`, `volume_inter_coveringHalfspace`,
  `coveringHalfspaceParam_unique_of_one_lt_volume`.
- Blaschke Hausdorff compactness covering argument (line 213):
  `exists_finite_interior_cover_closedBall`, `exists_volume_preserving_subset_closedBall_sq`.
- Optimal `(2d + 1)`-tuple volume bound `w(d)` (lines 216–217):
  `IsHellyVolume2dPlus1Bound`, `hellyVolume2dPlus1`, `isGreatest_hellyVolume2dPlus1`,
  `rpow_neg_four_mul_le_hellyVolume2dPlus1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Finset InnerProductSpace Pointwise RealInnerProductSpace

/-! ### 1. Coordinate Halfspaces and Covering Halfspace Parameters -/

private lemma volume_box_pi_Icc {d : ℕ} (a b : Fin d → ℝ) :
    volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun k : Fin d ↦ Set.Icc (a k) (b k))) =
    ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]

/-- The closed coordinate halfspace `{x : EuclideanSpace ℝ (Fin d) | x (d - 1) ≤ t}` (`1 ≤ d`). -/
def coordHalfspace {d : ℕ} (hd : 1 ≤ d) (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ t}

/-- Definitional unfolding of `coordHalfspace`. -/
theorem coordHalfspace_def {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    coordHalfspace hd t = {x | x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ t} :=
  rfl

/-- Membership characterization for `coordHalfspace`. -/
@[simp, grind =]
theorem mem_coordHalfspace_iff {d : ℕ} {hd : 1 ≤ d} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordHalfspace hd t ↔ x ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ ≤ t :=
  Iff.rfl

/-- Every coordinate halfspace `coordHalfspace hd t` is convex. -/
theorem convex_coordHalfspace {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    Convex ℝ (coordHalfspace hd t) := by
  let k₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  intro x hx y hy a b ha hb hab
  have hx' : x k₀ ≤ t := hx
  have hy' : y k₀ ≤ t := hy
  change a * x k₀ + b * y k₀ ≤ t
  have hsum : (a + b) * t = t := by rw [hab, one_mul]
  nlinarith

/-- Every coordinate halfspace `coordHalfspace hd t` is closed. -/
theorem isClosed_coordHalfspace {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    IsClosed (coordHalfspace hd t) :=
  isClosed_le
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d)).continuous
    continuous_const

/-- Monotonicity of `coordHalfspace` with respect to the threshold `t`. -/
theorem coordHalfspace_mono {d : ℕ} (hd : 1 ≤ d) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    coordHalfspace hd t₁ ⊆ coordHalfspace hd t₂ :=
  fun _ hx ↦ le_trans hx ht

private lemma continuous_toReal_volume_inter_coordHalfspace {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    {R : ℝ} (hR : 0 < R) (hKR : K ⊆ closedBall 0 R) :
    Continuous (fun t : ℝ ↦ (volume (K ∩ coordHalfspace hd t)).toReal) := by
  let k₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  set g : ℝ → ℝ := fun t ↦ (volume (K ∩ coordHalfspace hd t)).toReal
  have hfin (t : ℝ) : volume (K ∩ coordHalfspace hd t) ≠ ⊤ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.trans_le'
      (measure_mono (inter_subset_left.trans hKR))).ne
  have hcoord_bd {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (j : Fin d) :
      x j ∈ Set.Icc (-R) R := by
    have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact abs_le.mp (h1.trans (mem_closedBall_zero_iff.mp (hKR hx)))
  have hdiff_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
      0 ≤ g t₂ - g t₁ ∧ g t₂ - g t₁ ≤ (t₂ - t₁) * (2 * R) ^ (d - 1) := by
    set A₁ := K ∩ coordHalfspace hd t₁
    set A₂ := K ∩ coordHalfspace hd t₂
    have hsub : A₁ ⊆ A₂ := inter_subset_inter_right K (coordHalfspace_mono hd hle)
    have hnull : NullMeasurableSet A₁ volume :=
      (hK_conv.inter (convex_coordHalfspace hd t₁)).nullMeasurableSet volume
    have hadd : volume A₁ + volume (A₂ \ A₁) = volume A₂ := by
      simpa [inter_eq_right.mpr hsub] using measure_inter_add_sdiff₀ A₂ hnull
    have hfin_diff : volume (A₂ \ A₁) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hfin t₂).lt_top).ne
    have htoReal : g t₂ - g t₁ = (volume (A₂ \ A₁)).toReal := by
      dsimp only [g]
      rw [← hadd, ENNReal.toReal_add (hfin t₁) hfin_diff, add_sub_cancel_left]
    rw [htoReal]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    let a : Fin d → ℝ := fun j ↦ if j = k₀ then t₁ else -R
    let b : Fin d → ℝ := fun j ↦ if j = k₀ then t₂ else R
    have hbox : A₂ \ A₁ ⊆ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi (fun j : Fin d ↦ Set.Icc (a j) (b j)) := by
      intro x ⟨⟨hxK, hx2⟩, hx1⟩
      rw [mem_preimage, mem_univ_pi]
      intro j
      by_cases hj : j = k₀
      · subst hj
        simp only [a, b, ↓reduceIte]
        exact ⟨le_of_not_ge (fun h ↦ hx1 ⟨hxK, h⟩), hx2⟩
      · simp only [a, b, hj, ↓reduceIte]
        exact hcoord_bd hxK j
    have hprod_eq : ∏ j : Fin d, ENNReal.ofReal (b j - a j) =
        ENNReal.ofReal ((t₂ - t₁) * (2 * R) ^ (d - 1)) := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hk₀_term : b k₀ - a k₀ = t₂ - t₁ := by simp [a, b]
      have hrest : ∀ j ∈ Finset.univ.erase k₀,
          ENNReal.ofReal (b j - a j) = ENNReal.ofReal (2 * R) := fun j hj ↦ by
        have hne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
        simp only [a, b, hne, ↓reduceIte]
        congr 1; ring
      rw [hk₀_term, Finset.prod_congr rfl hrest, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sub_nonneg.mpr hle)]
    have hvol_le : volume (A₂ \ A₁) ≤ ENNReal.ofReal ((t₂ - t₁) * (2 * R) ^ (d - 1)) :=
      (measure_mono hbox).trans_eq ((volume_box_pi_Icc a b).trans hprod_eq)
    have hrhs_nn : 0 ≤ (t₂ - t₁) * (2 * R) ^ (d - 1) :=
      mul_nonneg (sub_nonneg.mpr hle) (pow_nonneg (by positivity) _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
      (ENNReal.toReal_ofReal hrhs_nn)
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal ((2 * R) ^ (d - 1))) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, hbd⟩ := hdiff_le hxy
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  · obtain ⟨h0, hbd⟩ := hdiff_le hyx
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith

/-- The covering halfspace parameter of `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`): the infimum of
all thresholds `t : ℝ` satisfying `volume (K ∩ coordHalfspace hd t) = 1`. -/
noncomputable def coveringHalfspaceParam {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1}

/-- Definitional unfolding of `coveringHalfspaceParam`. -/
theorem coveringHalfspaceParam_def {d : ℕ} (hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    coveringHalfspaceParam hd K = sInf {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1} :=
  rfl

/-- The covering halfspace of `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), given by
`coordHalfspace hd (coveringHalfspaceParam hd K)`. -/
noncomputable def coveringHalfspace {d : ℕ} (hd : 1 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  coordHalfspace hd (coveringHalfspaceParam hd K)

/-- Definitional unfolding of `coveringHalfspace`. -/
theorem coveringHalfspace_def {d : ℕ} (hd : 1 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    coveringHalfspace hd K = coordHalfspace hd (coveringHalfspaceParam hd K) :=
  rfl

/-- Monotonicity of `coveringHalfspace` with respect to `coveringHalfspaceParam`. -/
theorem coveringHalfspace_mono_of_param_le {d : ℕ} (hd : 1 ≤ d)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hle : coveringHalfspaceParam hd K₁ ≤ coveringHalfspaceParam hd K₂) :
    coveringHalfspace hd K₁ ⊆ coveringHalfspace hd K₂ :=
  coordHalfspace_mono hd hle

/-- **Existence of the covering halfspace.** For `1 ≤ d` and every bounded convex set
`K ⊆ EuclideanSpace ℝ (Fin d)` with `1 ≤ volume K`, the covering halfspace satisfies
`volume (K ∩ coveringHalfspace hd K) = 1`. -/
theorem volume_inter_coveringHalfspace {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) (hK_vol : 1 ≤ volume K) :
    volume (K ∩ coveringHalfspace hd K) = 1 := by
  obtain ⟨R₀, hR₀⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hKR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  have hK_fin : volume K ≠ ⊤ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top.trans_le'
      (measure_mono hKR)).ne
  have hfin (t : ℝ) : volume (K ∩ coordHalfspace hd t) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hK_fin.lt_top).ne
  set g : ℝ → ℝ := fun t ↦ (volume (K ∩ coordHalfspace hd t)).toReal
  have hg_cont : Continuous g :=
    continuous_toReal_volume_inter_coordHalfspace hd hK_conv hR_pos hKR
  let k₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have h_empty_below {t : ℝ} (ht : t < -R) : K ∩ coordHalfspace hd t = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxK, hxt⟩
    have hnorm : |x k₀| ≤ R :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k₀ : |x k₀| ≤ ‖x‖).trans
        (mem_closedBall_zero_iff.mp (hKR hxK))
    have hx_le : x k₀ ≤ t := hxt
    linarith [(abs_le.mp hnorm).1]
  have hg_left : g (-R - 1) = 0 := by
    dsimp only [g]
    rw [h_empty_below (by linarith), measure_empty, ENNReal.toReal_zero]
  have hg_right : 1 ≤ g R := by
    have hsub : K ∩ coordHalfspace hd R = K := inter_eq_left.mpr fun x hxK ↦ by
      rw [mem_coordHalfspace_iff]
      exact ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k₀ : |x k₀| ≤ ‖x‖)).trans
        (mem_closedBall_zero_iff.mp (hKR hxK))
    dsimp only [g]
    rw [hsub]
    simpa using ENNReal.toReal_mono hK_fin hK_vol
  have hset_eq : {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1} = g ⁻¹' {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff, g]
    refine ⟨fun h ↦ by rw [h, ENNReal.toReal_one], fun h ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hfin t), h, ENNReal.ofReal_one]
  have hclosed : IsClosed {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1} := by
    rw [hset_eq]
    exact isClosed_singleton.preimage hg_cont
  have hne : {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1}.Nonempty := by
    have hmem : (1 : ℝ) ∈ g '' Set.Icc (-R - 1) R :=
      intermediate_value_Icc (by linarith) hg_cont.continuousOn ⟨by linarith, hg_right⟩
    obtain ⟨t, _, ht⟩ := hmem
    exact ⟨t, by rw [hset_eq]; exact ht⟩
  have hbdd : BddBelow {t : ℝ | volume (K ∩ coordHalfspace hd t) = 1} := by
    refine ⟨-R - 1, fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hempty := h_empty_below (by linarith : t < -R)
    have h1 : volume (K ∩ coordHalfspace hd t) = 1 := ht
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  exact hclosed.csInf_mem hne hbdd

/-- **Uniqueness of the covering halfspace parameter when `1 < volume K`.** For a bounded convex
set `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `1 < volume K`, `coveringHalfspaceParam hd K` is
the unique real threshold `t` satisfying `volume (K ∩ coordHalfspace hd t) = 1`. -/
theorem coveringHalfspaceParam_unique_of_one_lt_volume {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K)
    (hK_bdd : Bornology.IsBounded K) (hK_gt : 1 < volume K) {t : ℝ}
    (ht : volume (K ∩ coordHalfspace hd t) = 1) :
    t = coveringHalfspaceParam hd K := by
  let k₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have h0 := volume_inter_coveringHalfspace hd hK_conv hK_bdd hK_gt.le
  rw [coveringHalfspace_def] at h0
  set t₀ := coveringHalfspaceParam hd K
  suffices hanti : ∀ {a b : ℝ}, a < b →
      volume (K ∩ coordHalfspace hd a) = 1 → volume (K ∩ coordHalfspace hd b) = 1 → False by
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · exact False.elim (hanti hlt ht h0)
    · exact heq
    · exact False.elim (hanti hgt h0 ht)
  intro a b hab ha hb
  have h1_ne_top : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  obtain ⟨x₁, hx₁⟩ :=
    (Convex.addHaar_pos_iff_interior_nonempty
      (hK_conv.inter (convex_coordHalfspace hd a)) (μ := volume)).mp
      (by rw [ha]; exact zero_lt_one)
  rw [interior_inter] at hx₁
  have hx₁_intK : x₁ ∈ interior K := hx₁.1
  have hx₁_coord : x₁ k₀ ≤ a := interior_subset hx₁.2
  have hdiff_pos : 0 < volume (K \ coordHalfspace hd b) := by
    by_contra hle0
    have h0' : volume (K \ coordHalfspace hd b) = 0 := le_antisymm (not_lt.mp hle0) bot_le
    have hnull : NullMeasurableSet (coordHalfspace hd b) volume :=
      (isClosed_coordHalfspace hd b).measurableSet.nullMeasurableSet
    have htot := measure_inter_add_sdiff₀ K hnull
    rw [hb, h0', add_zero] at htot
    exact hK_gt.ne htot
  have hconv_upper : Convex ℝ (K \ coordHalfspace hd b) := by
    have heq : K \ coordHalfspace hd b = K ∩ {x | b < x k₀} := by
      ext x; simp [coordHalfspace, k₀]
    rw [heq]
    refine hK_conv.inter fun u hu v hv α β hα hβ hαβ ↦ ?_
    have hu' : b < u k₀ := hu
    have hv' : b < v k₀ := hv
    change b < α * u k₀ + β * v k₀
    rcases hα.eq_or_lt with rfl | hα_pos
    · rw [zero_add] at hαβ; subst hαβ; simpa using hv'
    · have h1 : α * b < α * u k₀ := mul_lt_mul_of_pos_left hu' hα_pos
      have h2 : β * b ≤ β * v k₀ := mul_le_mul_of_nonneg_left hv'.le hβ
      have hsum : (α + β) * b = b := by rw [hαβ, one_mul]
      linarith
  obtain ⟨x₂, hx₂_int⟩ :=
    (Convex.addHaar_pos_iff_interior_nonempty hconv_upper (μ := volume)).mp hdiff_pos
  have hx₂ : x₂ ∈ K \ coordHalfspace hd b := interior_subset hx₂_int
  have hx₂K : x₂ ∈ K := hx₂.1
  have hx₂_coord : b < x₂ k₀ := not_le.mp hx₂.2
  set mid : ℝ := (a + b) / 2
  have hmid_gt : a < mid := by dsimp only [mid]; linarith
  have hmid_lt : mid < b := by dsimp only [mid]; linarith
  have hden_pos : 0 < x₂ k₀ - x₁ k₀ := by linarith
  set lam : ℝ := (mid - x₁ k₀) / (x₂ k₀ - x₁ k₀)
  have hlam_pos : 0 < lam := div_pos (by linarith) hden_pos
  have hlam_lt : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
  set z : EuclideanSpace ℝ (Fin d) := (1 - lam) • x₁ + lam • x₂
  have hz_intK : z ∈ interior K :=
    hK_conv.combo_interior_self_mem_interior hx₁_intK hx₂K (sub_pos.mpr hlam_lt) hlam_pos.le
      (by ring)
  have hz_coord : z k₀ = mid := by
    change (1 - lam) * x₁ k₀ + lam * x₂ k₀ = mid
    have hrew : (1 - lam) * x₁ k₀ + lam * x₂ k₀ = x₁ k₀ + lam * (x₂ k₀ - x₁ k₀) := by ring
    rw [hrew, div_mul_cancel₀ _ hden_pos.ne']
    ring
  let U : Set (EuclideanSpace ℝ (Fin d)) := interior K ∩ {x | a < x k₀ ∧ x k₀ < b}
  have hU_open : IsOpen U :=
    isOpen_interior.inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k₀).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k₀).continuous continuous_const))
  have hzU : z ∈ U :=
    ⟨hz_intK, hmid_gt.trans_eq hz_coord.symm, hz_coord.trans_lt hmid_lt⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨z, hzU⟩
  have hU_sub : U ⊆ (K ∩ coordHalfspace hd b) \ (K ∩ coordHalfspace hd a) :=
    fun x ⟨hx_int, hxa, hxb⟩ ↦ ⟨⟨interior_subset hx_int, hxb.le⟩,
      fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hxa⟩
  have hnull_a : NullMeasurableSet (K ∩ coordHalfspace hd a) volume :=
    (hK_conv.inter (convex_coordHalfspace hd a)).nullMeasurableSet volume
  have hsub_ab : K ∩ coordHalfspace hd a ⊆ K ∩ coordHalfspace hd b :=
    inter_subset_inter_right K (coordHalfspace_mono hd hab.le)
  have hadd := measure_inter_add_sdiff₀ (K ∩ coordHalfspace hd b) hnull_a
  rw [inter_eq_right.mpr hsub_ab, ha, hb] at hadd
  have hgt1 : (1 : ℝ≥0∞) < 1 + volume ((K ∩ coordHalfspace hd b) \ (K ∩ coordHalfspace hd a)) := by
    have hpos_diff : 0 < volume ((K ∩ coordHalfspace hd b) \ (K ∩ coordHalfspace hd a)) :=
      hU_pos.trans_le (measure_mono hU_sub)
    exact ENNReal.lt_add_right h1_ne_top hpos_diff.ne'
  rw [hadd] at hgt1
  exact lt_irrefl _ hgt1

/-! ### 2. Blaschke Finite Interior-Cover Net -/

private lemma subset_of_add_closedBall_subset_thickening {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} {K' : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x ∈ M + closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r),
      ∃ y ∈ (K' : Set (EuclideanSpace ℝ (Fin d))), dist x y < r) :
    M ⊆ (K' : Set (EuclideanSpace ℝ (Fin d))) := by
  intro z hz
  by_contra hz_not
  obtain ⟨f, α, hfK', hfz⟩ := geometric_hahn_banach_closed_point
    K'.convex K'.isCompact.isClosed hz_not
  set w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
  have hfw (x : EuclideanSpace ℝ (Fin d)) : f x = ⟪w, x⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨y₀, hy₀⟩ := K'.nonempty
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 := hfK' y₀ hy₀
    rw [hfw, h0, inner_zero_left] at h1
    rw [hfw, h0, inner_zero_left] at hfz
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hp_mem : z + (2 * r) • u ∈ M + closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r) :=
    ⟨z, hz, (2 * r) • u, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm,
        mul_one], rfl⟩
  obtain ⟨y, hyK', hpy⟩ := hdist _ hp_mem
  have huy_lt : ⟪u, y⟫_ℝ < ⟪u, z⟫_ℝ := by
    have hwy : ⟪w, y⟫_ℝ < ⟪w, z⟫_ℝ := by
      have h1 := hfK' y hyK'
      rw [hfw] at h1 hfz
      exact h1.trans hfz
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left hwy (inv_pos.mpr hw_pos)
  have hlhs : ⟪u, z + (2 * r) • u⟫_ℝ = ⟪u, z⟫_ℝ + 2 * r := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one]
  have hrhs : ⟪u, z + (2 * r) • u⟫_ℝ < ⟪u, z⟫_ℝ + r := by
    have hsplit : z + (2 * r) • u = y + ((z + (2 * r) • u) - y) := by abel
    rw [hsplit, inner_add_right]
    have hcs : ⟪u, (z + (2 * r) • u) - y⟫_ℝ ≤ r := by
      calc ⟪u, (z + (2 * r) • u) - y⟫_ℝ
          ≤ ‖u‖ * ‖(z + (2 * r) • u) - y‖ := real_inner_le_norm _ _
        _ = dist (z + (2 * r) • u) y := by rw [hu_norm, one_mul, dist_eq_norm]
        _ ≤ r := hpy.le
    linarith
  linarith

private lemma volume_image_affineEquiv_ch {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (e '' S) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume S := by
  have himg : e '' S = e 0 +ᵥ (e.linear.toLinearMap '' S) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩
      have h := e.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h; rw [h, add_comm]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have h := e.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
      rw [h, add_comm]; rfl
  rw [himg, measure_vadd, Measure.addHaar_image_linearMap]

/-- **Blaschke finite interior-covering net.** For `1 ≤ d`, any radius `R > 0`, any volume
threshold `w > 0`, and any `θ ∈ Set.Ioo (0 : ℝ) 1`, there exist `m' ≥ 1` and a family
`M : Fin m' → Set (EuclideanSpace ℝ (Fin d))` such that every compact convex subset
`K ⊆ closedBall 0 R` with `ENNReal.ofReal w ≤ volume K` contains some `M j` inside `interior K`
with `IsConvexBody (M j)` and `ENNReal.ofReal (θ * w) ≤ volume (M j)`. -/
theorem exists_finite_interior_cover_closedBall {d : ℕ} (hd : 1 ≤ d) {R w θ : ℝ}
    (hR : 0 < R) (hw : 0 < w) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (m' : ℕ) (M : Fin m' → Set (EuclideanSpace ℝ (Fin d))), 1 ≤ m' ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ K → IsCompact K → K ⊆ closedBall 0 R → ENNReal.ofReal w ≤ volume K →
        ∃ j : Fin m', IsConvexBody (M j) ∧
          ENNReal.ofReal (θ * w) ≤ volume (M j) ∧ M j ⊆ interior K := by
  classical
  have _ := hR
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let ℬ : Set (ConvexBody (EuclideanSpace ℝ (Fin d))) :=
    {B | (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall 0 R ∧
      ENNReal.ofReal w ≤ volume (B : Set (EuclideanSpace ℝ (Fin d)))}
  rcases ℬ.eq_empty_or_nonempty with hℬ_emp | hℬ_ne
  · refine ⟨1, fun _ ↦ closedBall 0 1, le_rfl, fun K hK_conv hK_comp hKR hKw ↦ ?_⟩
    exfalso
    have hKne : K.Nonempty :=
      nonempty_of_measure_ne_zero (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw) hKw).ne'
    let B : ConvexBody (EuclideanSpace ℝ (Fin d)) := ⟨K, hK_conv, hK_comp, hKne⟩
    have hmem : B ∈ ℬ := ⟨hKR, hKw⟩
    rw [hℬ_emp] at hmem
    exact hmem
  have hclosed_vol : IsClosed
      {B : ConvexBody (EuclideanSpace ℝ (Fin d)) |
        ENNReal.ofReal w ≤ volume (B : Set (EuclideanSpace ℝ (Fin d)))} := by
    rw [← isSeqClosed_iff_isClosed]
    intro Bseq B hBseq hlim
    rw [Metric.tendsto_nhds] at hlim
    have hle_thick : ∀ m : ℕ, ENNReal.ofReal w ≤
        volume ((B : Set (EuclideanSpace ℝ (Fin d))) +
          closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m + 1 : ℝ)⁻¹)) := fun m ↦ by
      have hδ_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨n, hn⟩ := (hlim ((m + 1 : ℝ)⁻¹) hδ_pos).exists
      have hsub : (Bseq n : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (B : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 ((m + 1 : ℝ)⁻¹) := by
        intro x hx
        have hd_lt : dist (Bseq n).toNonemptyCompacts B.toNonemptyCompacts < (m + 1 : ℝ)⁻¹ := by
          rwa [ConvexBody.dist_toNonemptyCompacts]
        obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt
          (ConvexBody.mem_toNonemptyCompacts.mpr hx) hd_lt
          (edist_ne_top (Bseq n).toNonemptyCompacts B.toNonemptyCompacts)
        exact ⟨y, ConvexBody.mem_toNonemptyCompacts.mp hy, x - y,
          by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact hxy.le,
          add_sub_cancel y x⟩
      exact (hBseq n).trans (measure_mono hsub)
    let T : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun m ↦ (B : Set (EuclideanSpace ℝ (Fin d))) + closedBall 0 ((m + 1 : ℝ)⁻¹)
    have hT_inter : (⋂ m : ℕ, T m) = (B : Set (EuclideanSpace ℝ (Fin d))) := by
      refine subset_antisymm ?_ (subset_iInter fun m x hx ↦
        ⟨x, hx, 0, mem_closedBall_self (by positivity), add_zero x⟩)
      intro y hy
      have hym : ∀ m : ℕ, ∃ z ∈ (B : Set _), dist y z ≤ (m + 1 : ℝ)⁻¹ := fun m ↦ by
        obtain ⟨z, hz, u, hu, rfl⟩ := mem_iInter.mp hy m
        exact ⟨z, hz, by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact mem_closedBall_zero_iff.mp hu⟩
      choose z hz hdist using hym
      have htend : Tendsto z atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_comm]
        calc dist y (z m) ≤ (m + 1 : ℝ)⁻¹ := hdist m
          _ ≤ (N + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
          _ < δ := by simpa [one_div] using hN
      exact B.isCompact.isClosed.mem_of_tendsto htend (Eventually.of_forall hz)
    have hT0_fin : volume (T 0) ≠ ⊤ :=
      (B.isCompact.add (isCompact_closedBall 0 _)).measure_lt_top.ne
    have htend_vol : Tendsto (fun m : ℕ ↦ volume (T m)) atTop
        (𝓝 (volume (B : Set (EuclideanSpace ℝ (Fin d))))) := by
      rw [← hT_inter]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ (B.isCompact.add
          (isCompact_closedBall 0 _)).isClosed.measurableSet.nullMeasurableSet)
        (fun a b hab ↦ add_subset_add Subset.rfl
          (closedBall_subset_closedBall (inv_anti₀ (by positivity) (by gcongr))))
        ⟨0, hT0_fin⟩
    exact ge_of_tendsto htend_vol (Eventually.of_forall hle_thick)
  have hℬ_comp : IsCompact ℬ :=
    (ConvexBody.isCompact_setOf_subset (isCompact_closedBall 0 R)).inter_right hclosed_vol
  set r : ℝ := θ ^ ((d : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hθ.1 _
  have hr_lt : r < 1 := Real.rpow_lt_one hθ.1.le hθ.2 (inv_pos.mpr hd_pos)
  have hr_pow : r ^ d = θ := by
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow hθ.1.le hd_pos.ne']
  have hex_local : ∀ B : ℬ,
      ∃ (M : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ),
        0 < δ ∧ IsConvexBody M ∧ ENNReal.ofReal (θ * w) ≤ volume M ∧
        ∀ B' : ConvexBody (EuclideanSpace ℝ (Fin d)), dist B' B.1 < δ →
          M ⊆ interior (B' : Set (EuclideanSpace ℝ (Fin d))) := by
    intro B
    have hB_pos : 0 < volume (B.1 : Set (EuclideanSpace ℝ (Fin d))) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw) B.2.2
    obtain ⟨x₀, hx₀⟩ :=
      (Convex.addHaar_pos_iff_interior_nonempty B.1.convex (μ := volume)).mp hB_pos
    obtain ⟨ρ₀, hρ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    set ρ : ℝ := ρ₀ / 2
    have hρ_pos : 0 < ρ := half_pos hρ₀_pos
    have hcl_sub : closedBall x₀ ρ ⊆ (B.1 : Set (EuclideanSpace ℝ (Fin d))) :=
      (closedBall_subset_ball (half_lt_self hρ₀_pos)).trans (hball₀.trans interior_subset)
    let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.homothetyUnitsMulHom x₀ (Units.mk0 r hr_pos.ne')
    set M_B : Set (EuclideanSpace ℝ (Fin d)) := e '' (B.1 : Set (EuclideanSpace ℝ (Fin d)))
    have hB_body : IsConvexBody (B.1 : Set (EuclideanSpace ℝ (Fin d))) :=
      ⟨B.1.convex, B.1.isCompact, ⟨x₀, hx₀⟩⟩
    have hM_body : IsConvexBody M_B := hB_body.image_affineEquiv e
    have hdet : LinearMap.det e.linear.toLinearMap = r ^ d := by
      have hlin : e.linear.toLinearMap = r • LinearMap.id := by
        ext x k
        have h1 : e.linear x = e (x + x₀) - e x₀ := by
          have h := e.map_vadd x₀ x
          simp only [vadd_eq_add] at h
          exact eq_sub_of_add_eq h.symm
        change (e.linear x) k = r * x k
        rw [h1]; simp [e, AffineMap.homothety_apply]
      rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hM_vol : ENNReal.ofReal (θ * w) ≤ volume M_B := by
      rw [volume_image_affineEquiv_ch e (B.1 : Set (EuclideanSpace ℝ (Fin d))), hdet,
        abs_of_pos (pow_pos hr_pos d), hr_pow, ENNReal.ofReal_mul hθ.1.le]
      exact mul_le_mul_of_nonneg_left B.2.2 (by positivity)
    set δ₀ : ℝ := (1 - r) * ρ
    have hδ₀_pos : 0 < δ₀ := mul_pos (sub_pos.mpr hr_lt) hρ_pos
    have hM_thick : M_B + closedBall 0 δ₀ ⊆ (B.1 : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨z, ⟨y, hy, rfl⟩, u, hu, rfl⟩
      have he_y : e y = r • y + (1 - r) • x₀ := by
        simp only [e, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply,
          Units.val_mk0, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
        abel
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
      have hw_mem : x₀ + (1 - r)⁻¹ • u ∈ closedBall x₀ ρ := by
        rw [mem_closedBall, dist_self_add_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr h1r_pos.le)]
        exact (inv_mul_le_iff₀ h1r_pos).mpr (mem_closedBall_zero_iff.mp hu)
      have hcomb : (fun x1 x2 ↦ x1 + x2) (e y) u = r • y + (1 - r) • (x₀ + (1 - r)⁻¹ • u) := by
        change e y + u = _
        rw [he_y, smul_add, smul_smul, mul_inv_cancel₀ h1r_pos.ne', one_smul]
        abel
      rw [hcomb]
      exact B.1.convex hy (hcl_sub hw_mem) hr_pos.le h1r_pos.le (by ring)
    set δ : ℝ := δ₀ / 3
    have hδ_pos : 0 < δ := div_pos hδ₀_pos (by norm_num)
    refine ⟨M_B, δ, hδ_pos, hM_body, hM_vol, fun B' hdist ↦ ?_⟩
    have hthick_B' : M_B + closedBall 0 δ ⊆ (B' : Set (EuclideanSpace ℝ (Fin d))) := by
      refine subset_of_add_closedBall_subset_thickening hδ_pos fun x hx ↦ ?_
      obtain ⟨p, ⟨z, hz, u₁, hu₁, rfl⟩, u₂, hu₂, rfl⟩ := hx
      have h_in_B : z + (u₁ + u₂) ∈ M_B + closedBall 0 δ₀ := by
        refine ⟨z, hz, u₁ + u₂, mem_closedBall_zero_iff.mpr ?_, rfl⟩
        have h1 := mem_closedBall_zero_iff.mp hu₁
        have h2 := mem_closedBall_zero_iff.mp hu₂
        calc ‖u₁ + u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le _ _
          _ ≤ δ + 2 * δ := add_le_add h1 h2
          _ = δ₀ := by dsimp only [δ]; ring
      have hx_in_B : z + u₁ + u₂ ∈ (B.1 : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [add_assoc]
        exact hM_thick h_in_B
      have hd_comm : dist B.1.toNonemptyCompacts B'.toNonemptyCompacts < δ := by
        rwa [ConvexBody.dist_toNonemptyCompacts, dist_comm]
      obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt
        (ConvexBody.mem_toNonemptyCompacts.mpr hx_in_B) hd_comm
        (edist_ne_top B.1.toNonemptyCompacts B'.toNonemptyCompacts)
      exact ⟨y, ConvexBody.mem_toNonemptyCompacts.mp hy, hxy⟩
    intro z hz
    refine mem_interior.mpr ⟨ball z δ, ?_, isOpen_ball, mem_ball_self hδ_pos⟩
    intro y hy
    exact hthick_B' ⟨z, hz, y - z,
      by rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.mp hy).le,
      add_sub_cancel z y⟩
  choose Mloc δloc hδloc hMloc_body hMloc_vol hMloc_sub using hex_local
  obtain ⟨S_net, hcover⟩ := hℬ_comp.elim_finite_subcover
    (fun B : ℬ ↦ Metric.ball B.1 (δloc B))
    (fun B ↦ Metric.isOpen_ball)
    (fun X hX ↦ mem_iUnion.mpr ⟨⟨X, hX⟩, mem_ball_self (hδloc ⟨X, hX⟩)⟩)
  have hS_ne : S_net.Nonempty := by
    obtain ⟨X₀, hX₀⟩ := hℬ_ne
    have hmem := hcover hX₀
    rw [mem_iUnion₂] at hmem
    obtain ⟨B, hBS, _⟩ := hmem
    exact ⟨B, hBS⟩
  let eNet : Fin #S_net ≃ S_net := S_net.equivFin.symm
  refine ⟨#S_net, fun j ↦ Mloc (eNet j).1, Finset.card_pos.mpr hS_ne,
    fun K hK_conv hK_comp hKR hKw ↦ ?_⟩
  have hKne : K.Nonempty :=
    nonempty_of_measure_ne_zero (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw) hKw).ne'
  let BK : ConvexBody (EuclideanSpace ℝ (Fin d)) := ⟨K, hK_conv, hK_comp, hKne⟩
  have hBK : BK ∈ ℬ := ⟨hKR, hKw⟩
  have hmem := hcover hBK
  rw [mem_iUnion₂] at hmem
  obtain ⟨B, hBS, hBK_ball⟩ := hmem
  let j := eNet.symm ⟨B, hBS⟩
  have hj_eq : (eNet j).1 = B := by simp [j]
  refine ⟨j, ?_, ?_, ?_⟩
  · dsimp only; rw [hj_eq]; exact hMloc_body B
  · dsimp only; rw [hj_eq]; exact hMloc_vol B
  · dsimp only; rw [hj_eq]; exact hMloc_sub B BK hBK_ball

/-! ### 3. Volume-Preserving John Normalization -/

/-- **Volume-preserving John normalization.** For `1 ≤ d` and every bounded convex set
`L ⊆ EuclideanSpace ℝ (Fin d)` of volume `1`, there exists an affine equivalence `f` with
`|det(f.linear)| = 1` mapping `closure L` into `closedBall 0 (d ^ 2)`. -/
theorem exists_volume_preserving_subset_closedBall_sq {d : ℕ} (hd : 1 ≤ d)
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL_conv : Convex ℝ L)
    (hL_bdd : Bornology.IsBounded L) (hL_vol : volume L = 1) :
    ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
      |LinearMap.det f.linear.toLinearMap| = 1 ∧
      f '' closure L ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩; norm_num at this⟩⟩
  have hL_int : (interior L).Nonempty :=
    (Convex.addHaar_pos_iff_interior_nonempty hL_conv (μ := volume)).mp
      (by rw [hL_vol]; exact zero_lt_one)
  have hcl_conv : Convex ℝ (closure L) := hL_conv.closure
  have hcl_comp : IsCompact (closure L) := hL_bdd.isCompact_closure
  have hcl_int : (interior (closure L)).Nonempty := hL_int.mono (interior_mono subset_closure)
  have hcl_vol : volume (closure L) = 1 := by
    rw [measure_congr (closure_ae_eq_of_null_frontier (hL_conv.addHaar_frontier volume)), hL_vol]
  obtain ⟨e, hball_sub, houter, -⟩ := exists_affineEquiv_john_ellipsoid hcl_conv hcl_comp hcl_int
  rw [finrank_euclideanSpace_fin] at houter
  set Δ : ℝ := |LinearMap.det e.linear.toLinearMap|
  have hΔ_pos : 0 < Δ := abs_pos.mpr e.linear.isUnit_det'.ne_zero
  have hcube_sub : (1 / 2 : ℝ) • symmUnitCube d ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hx_norm : ‖x‖ ≤ Real.sqrt d :=
      mem_closedBall_zero_iff.mp (symmUnitCube_subset_closedBall d hx)
    have hsqrt_le : Real.sqrt d ≤ d :=
      Real.sqrt_le_iff.mpr ⟨hd_pos.le, by nlinarith⟩
    linarith
  have hcube_vol : volume ((1 / 2 : ℝ) • symmUnitCube d) = 1 := by
    rw [Measure.addHaar_smul_of_nonneg volume (by positivity), finrank_euclideanSpace_fin,
      volume_symmUnitCube, ENNReal.ofReal_pow (by positivity)]
    have h12 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [← mul_pow, h12, one_pow]
  have hball_d_eq : closedBall (0 : EuclideanSpace ℝ (Fin d)) d =
      (d : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext x
    simp only [mem_closedBall_zero_iff, mem_smul_set]
    refine ⟨fun hx ↦ ⟨(d : ℝ)⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]⟩,
      fun ⟨y, hy, hyx⟩ ↦ by
        rw [← hyx, norm_smul, Real.norm_of_nonneg hd_pos.le]
        exact mul_le_of_le_one_right hd_pos.le hy⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    exact (inv_mul_le_one₀ hd_pos).mpr hx
  have hvol_ball_le : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ENNReal.ofReal Δ := by
    calc volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        ≤ volume (e '' closure L) := measure_mono hball_sub
      _ = ENNReal.ofReal Δ * volume (closure L) :=
          volume_image_affineEquiv_ch e (closure L)
      _ = ENNReal.ofReal Δ := by rw [hcl_vol, mul_one]
  have h1_le_ofReal : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ d * Δ) := by
    calc (1 : ℝ≥0∞) = volume ((1 / 2 : ℝ) • symmUnitCube d) := hcube_vol.symm
      _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) d) := measure_mono hcube_sub
      _ = ENNReal.ofReal ((d : ℝ) ^ d) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [hball_d_eq, Measure.addHaar_smul_of_nonneg volume hd_pos.le,
            finrank_euclideanSpace_fin]
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ d) * ENNReal.ofReal Δ := by gcongr
      _ = ENNReal.ofReal ((d : ℝ) ^ d * Δ) :=
          (ENNReal.ofReal_mul (pow_nonneg hd_pos.le d)).symm
  have h1_le_prod : 1 ≤ (d : ℝ) ^ d * Δ := by
    rw [← ENNReal.ofReal_one] at h1_le_ofReal
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hd_pos.le d) hΔ_pos.le)).mp
      h1_le_ofReal
  set lam : ℝ := Δ ^ (-(d : ℝ)⁻¹)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hΔ_pos _
  have hlam_pow : lam ^ d = Δ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le, neg_mul,
      inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
  have hlam_le_d : lam ≤ d := by
    have hpow_le : lam ^ d ≤ (d : ℝ) ^ d := by
      rw [hlam_pow]
      exact (inv_le_iff_one_le_mul₀' hΔ_pos).mpr (mul_comm ((d : ℝ) ^ d) Δ ▸ h1_le_prod)
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hpow_le (pow_lt_pow_left₀ hgt hd_pos.le (by omega))
  let s : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 lam hlam_pos.ne')
  let f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := e.trans s
  have hs_apply (y : EuclideanSpace ℝ (Fin d)) : s y = lam • y := by
    simp [s, AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply]
  have hs_det : LinearMap.det s.linear.toLinearMap = lam ^ d := by
    have hlin : s.linear.toLinearMap = lam • LinearMap.id := by
      ext y k
      have h1 : s.linear y = s (y + 0) - s 0 := by
        have h := s.map_vadd 0 y; simp only [vadd_eq_add] at h; exact eq_sub_of_add_eq h.symm
      change (s.linear y) k = lam * y k
      rw [h1, add_zero, hs_apply, hs_apply, smul_zero, sub_zero]; rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  refine ⟨f, ?_, ?_⟩
  · have hcomp_det : LinearMap.det f.linear.toLinearMap =
        LinearMap.det s.linear.toLinearMap * LinearMap.det e.linear.toLinearMap :=
      LinearMap.det_comp _ _
    rw [hcomp_det, abs_mul, hs_det, abs_of_pos (pow_pos hlam_pos d), hlam_pow]
    exact inv_mul_cancel₀ hΔ_pos.ne'
  · rintro _ ⟨x, hx, rfl⟩
    have hex : e x ∈ closedBall 0 d := houter ⟨x, hx, rfl⟩
    change s (e x) ∈ closedBall 0 ((d : ℝ) ^ 2)
    rw [hs_apply, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam_pos.le, sq]
    exact mul_le_mul hlam_le_d (mem_closedBall_zero_iff.mp hex) (norm_nonneg _) hd_pos.le

/-! ### 4. Optimal `(2d + 1)`-Tuple Helly Volume Threshold -/

/-- `IsHellyVolume2dPlus1Bound d w` holds when every `(2 * d + 1)`-tuple `G` of convex subsets of
`EuclideanSpace ℝ (Fin d)` whose `2 * d`-subtuples each intersect in volume at least `1` satisfies
`ENNReal.ofReal w ≤ volume (⋂ j, G j)`. -/
def IsHellyVolume2dPlus1Bound (d : ℕ) (w : ℝ) : Prop :=
  ∀ G : Fin (2 * d + 1) → Set (EuclideanSpace ℝ (Fin d)),
    (∀ j, Convex ℝ (G j)) →
    (∀ k : Fin (2 * d + 1), 1 ≤ volume (⋂ j ≠ k, G j)) →
    ENNReal.ofReal w ≤ volume (⋂ j, G j)

/-- Definitional unfolding of `IsHellyVolume2dPlus1Bound`. -/
theorem isHellyVolume2dPlus1Bound_def (d : ℕ) (w : ℝ) :
    IsHellyVolume2dPlus1Bound d w =
      ∀ G : Fin (2 * d + 1) → Set (EuclideanSpace ℝ (Fin d)),
        (∀ j, Convex ℝ (G j)) →
        (∀ k : Fin (2 * d + 1), 1 ≤ volume (⋂ j ≠ k, G j)) →
        ENNReal.ofReal w ≤ volume (⋂ j, G j) :=
  rfl

/-- Characterization of `IsHellyVolume2dPlus1Bound`. -/
@[simp, grind =]
theorem isHellyVolume2dPlus1Bound_iff {d : ℕ} {w : ℝ} :
    IsHellyVolume2dPlus1Bound d w ↔
      ∀ G : Fin (2 * d + 1) → Set (EuclideanSpace ℝ (Fin d)),
        (∀ j, Convex ℝ (G j)) →
        (∀ k : Fin (2 * d + 1), 1 ≤ volume (⋂ j ≠ k, G j)) →
        ENNReal.ofReal w ≤ volume (⋂ j, G j) :=
  Iff.rfl

/-- The largest real number `w = w(d)` with the property that every `(2 * d + 1)`-tuple of convex
sets in `EuclideanSpace ℝ (Fin d)` whose `2 * d`-subtuples intersect in volume at least `1` has
total intersection volume at least `w`. -/
noncomputable def hellyVolume2dPlus1 (d : ℕ) : ℝ :=
  sSup {w : ℝ | IsHellyVolume2dPlus1Bound d w}

/-- Definitional unfolding of `hellyVolume2dPlus1`. -/
theorem hellyVolume2dPlus1_def (d : ℕ) :
    hellyVolume2dPlus1 d = sSup {w : ℝ | IsHellyVolume2dPlus1Bound d w} :=
  rfl

private lemma isHellyVolume2dPlus1Bound_rpow {d : ℕ} (hd : 1 ≤ d) :
    IsHellyVolume2dPlus1Bound d ((d : ℝ) ^ (-(4 : ℝ) * d)) := by
  intro G hconv hsub
  refine quantitative_helly_volume hd hconv fun f ↦ ?_
  classical
  have hlt : #(Finset.univ.image f) < #(Finset.univ : Finset (Fin (2 * d + 1))) :=
    Finset.card_image_le.trans_lt (by simp)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine (hsub k₀).trans (measure_mono ?_)
  intro x hx
  refine mem_iInter.mpr fun j ↦ ?_
  have hne : f j ≠ k₀ := fun h ↦ hk₀ (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
  exact mem_iInter₂.mp hx (f j) hne

/-- Every admissible `(2 * d + 1)`-tuple Helly volume lower bound `w` satisfies `w ≤ 1`. -/
theorem le_one_of_isHellyVolume2dPlus1Bound {d : ℕ} {w : ℝ}
    (hw : IsHellyVolume2dPlus1Bound d w) : w ≤ 1 := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := (1 / 2 : ℝ) • symmUnitCube d
  have hC_conv : Convex ℝ C := ((isConvexBody_symmUnitCube d).convex).smul (1 / 2 : ℝ)
  have hC_vol : volume C = 1 := by
    rw [Measure.addHaar_smul_of_nonneg volume (by positivity), finrank_euclideanSpace_fin,
      volume_symmUnitCube, ENNReal.ofReal_pow (by positivity)]
    have h12 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [← mul_pow, h12, one_pow]
  have hle := hw (fun _ ↦ C) (fun _ ↦ hC_conv) fun k ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hsub : C ⊆ ⋂ j ≠ k, (fun _ : Fin 1 ↦ C) j := fun x hx ↦
        mem_iInter₂.mpr fun _ _ ↦ hx
      exact (le_of_eq hC_vol.symm).trans (measure_mono hsub)
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (2 * d + 1), j₀ ≠ k := by
        by_cases hk0 : k = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp [hk0] at this⟩
        · exact ⟨0, Ne.symm hk0⟩
      have heq : (⋂ j ≠ k, (fun _ : Fin (2 * d + 1) ↦ C) j) = C :=
        subset_antisymm (fun x hx ↦ mem_iInter₂.mp hx j₀ hj₀) (fun x hx ↦ by simp [hx])
      rw [heq, hC_vol]
  have hall : (⋂ _ : Fin (2 * d + 1), C) = C := by ext x; simp
  rw [hall, hC_vol] at hle
  exact ENNReal.ofReal_le_one.mp hle

/-- For `1 ≤ d`, `hellyVolume2dPlus1 d` is the greatest element of
`{w : ℝ | IsHellyVolume2dPlus1Bound d w}`. -/
theorem isGreatest_hellyVolume2dPlus1 {d : ℕ} (hd : 1 ≤ d) :
    IsGreatest {w : ℝ | IsHellyVolume2dPlus1Bound d w} (hellyVolume2dPlus1 d) := by
  set S : Set ℝ := {w : ℝ | IsHellyVolume2dPlus1Bound d w}
  have hne : S.Nonempty := ⟨(d : ℝ) ^ (-(4 : ℝ) * d), isHellyVolume2dPlus1Bound_rpow hd⟩
  have hbdd : BddAbove S := ⟨1, fun _ hw ↦ le_one_of_isHellyVolume2dPlus1Bound hw⟩
  refine ⟨fun G hconv hsub ↦ ?_, fun w hw ↦ le_csSup hbdd hw⟩
  have hseq : ∀ m : ℕ,
      ENNReal.ofReal (hellyVolume2dPlus1 d - (m + 1 : ℝ)⁻¹) ≤ volume (⋂ j, G j) := fun m ↦ by
    have hlt : hellyVolume2dPlus1 d - (m + 1 : ℝ)⁻¹ < sSup S := by
      rw [← hellyVolume2dPlus1_def]
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
    obtain ⟨w, hwS, hw_gt⟩ := exists_lt_of_lt_csSup hne hlt
    exact (ENNReal.ofReal_le_ofReal hw_gt.le).trans (hwS G hconv hsub)
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (hellyVolume2dPlus1 d - (m + 1 : ℝ)⁻¹))
      atTop (𝓝 (ENNReal.ofReal (hellyVolume2dPlus1 d))) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ ↦ hellyVolume2dPlus1 d - (m + 1 : ℝ)⁻¹)
        atTop (𝓝 (hellyVolume2dPlus1 d - 0)) := tendsto_const_nhds.sub h1
    rw [sub_zero] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  exact le_of_tendsto htend (Eventually.of_forall hseq)

/-- For `1 ≤ d`, `d ^ (-4 * d) ≤ hellyVolume2dPlus1 d`. -/
theorem rpow_neg_four_mul_le_hellyVolume2dPlus1 {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(4 : ℝ) * d) ≤ hellyVolume2dPlus1 d :=
  (isGreatest_hellyVolume2dPlus1 hd).2 (isHellyVolume2dPlus1Bound_rpow hd)

end Papers.arxiv_2402_12268

end
