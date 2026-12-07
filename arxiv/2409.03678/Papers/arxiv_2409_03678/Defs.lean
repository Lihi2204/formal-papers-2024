module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v2, https://arxiv.org/abs/2409.03678v2, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Basic
public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Chart
public import PaperLib.MeasureTheory.Geometric.PackingBox

/-!
# Shared Euclidean Affine Geometry and Separation Helpers (`arXiv:2409.03678v2`)

Shared affine scaling-and-translation maps, isometric line parameterizations, basepoint projection
approximations, Grassmannian finite covers, and separated-net extraction lemmas for the
formalization of Jonathan M. Fraser, *On variants of the Furstenberg set problem*
(`arXiv:2409.03678v2`).

## Main declarations

- `Papers.arxiv_2409_03678.scaleTranslateImg`: affine image `λ X + v` in
  `EuclideanSpace ℝ (Fin d)`, with bi-Lipschitz, Hausdorff/box/packing dimension, and covering
  invariance lemmas.
- `Papers.arxiv_2409_03678.lineParam`, `isometry_lineParam`,
  `exists_mem_ball_of_dist_affineGrassmannian_le`: isometric parameterization of affine lines and
  quantitative closest-point estimates under the `d₁` metric on `AffineGrassmannian d 1`.
- `Papers.arxiv_2409_03678.exists_finset_isSeparated_lt_upperBoxDim`,
  `Papers.arxiv_2409_03678.exists_finset_isSeparated_lt_lowerBoxDim`: separated finite net
  extraction from strict dimension lower bounds.
- `Papers.arxiv_2409_03678.exists_finset_cover_withGap_one`,
  `Papers.arxiv_2409_03678.exists_mem_cover_subset_card_ge`: finite ball covers of
  `WithGap ℝ 1 d` and Finset fiber pigeonhole bounds.

## Source correspondence

- `main.tex`: Section 1.1, scaling
  identity `\label{scaling}`, and shared covering/separation tools for Sections 2–5.

## Formalization notes

None.
-/

@[expose] public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

/-! ### 1. Affine Scaling and Translation in Euclidean Space -/

section ScaleTranslate

variable {d : ℕ}

/-- The scaled and translated subset `c X + v = {c • x + v | x ∈ X}` in
`EuclideanSpace ℝ (Fin d)`. -/
def scaleTranslateImg (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ c • x + v) '' S

/-- Definitional unfolding of `scaleTranslateImg`. -/
theorem scaleTranslateImg_def (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    scaleTranslateImg c v S = (fun x ↦ c • x + v) '' S := rfl

/-- Membership characterization for `scaleTranslateImg`. -/
@[simp, grind =]
theorem mem_scaleTranslateImg_iff {c : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ scaleTranslateImg c v S ↔ ∃ x ∈ S, c • x + v = y := Iff.rfl

/-- `scaleTranslateImg` preserves boundedness. -/
theorem isBounded_scaleTranslateImg {c : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (scaleTranslateImg c v S) := by
  have hlip : LipschitzWith (Real.toNNReal |c|) (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x + v) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, Real.coe_toNNReal _ (abs_nonneg c)]
  exact hlip.isBounded_image hS

/-- For `c ≠ 0`, `x ↦ c • x + v` is `(|c|⁻¹, |c|)`-bi-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem biLipschitzWith_scaleTranslate {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    BiLipschitzWith (Real.toNNReal |c|⁻¹) (Real.toNNReal |c|)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x + v) := by
  have hca : 0 < |c| := abs_pos.mpr hc
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ⟨?_, ?_⟩
  · rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, Real.coe_toNNReal _ (inv_nonneg.mpr hca.le),
      inv_mul_cancel_left₀ hca.ne']
  · rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, Real.coe_toNNReal _ hca.le]

/-- For `c ≠ 0`, `scaleTranslateImg c v S` has the same Hausdorff dimension as `S`. -/
theorem dimH_scaleTranslateImg {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) : dimH (scaleTranslateImg c v S) = dimH S := by
  have h1 := (biLipschitzWith_scaleTranslate hc v).lipschitzWith.dimH_image_le S
  have hinv_lip : LipschitzWith (Real.toNNReal |c⁻¹|)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ • (y - v)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← smul_sub, show (x - v) - (y - v) = x - y by abel, norm_smul,
        Real.norm_eq_abs, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
  have h2 := hinv_lip.dimH_image_le (scaleTranslateImg c v S)
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ • (y - v)) '' scaleTranslateImg c v S = S := by
    ext x; simp only [mem_image, mem_scaleTranslateImg_iff]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa [add_sub_cancel_right, smul_smul, hc] using hz
    · intro hx; exact ⟨c • x + v, ⟨x, hx, rfl⟩, by simp [add_sub_cancel_right, smul_smul, hc]⟩
  rw [heq] at h2
  exact le_antisymm h1 h2

/-- For `c ≠ 0`, `scaleTranslateImg c v S` has the same upper box dimension as `S`. -/
theorem upperBoxDim_scaleTranslateImg {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.upperBoxDim (scaleTranslateImg c v S) = Metric.upperBoxDim S :=
  (biLipschitzWith_scaleTranslate hc v).biLipschitzOnWith.upperBoxDim_image

/-- For `c ≠ 0`, `scaleTranslateImg c v S` has the same lower box dimension as `S`. -/
theorem lowerBoxDim_scaleTranslateImg {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.lowerBoxDim (scaleTranslateImg c v S) = Metric.lowerBoxDim S :=
  (biLipschitzWith_scaleTranslate hc v).biLipschitzOnWith.lowerBoxDim_image

/-- For `c ≠ 0`, `scaleTranslateImg c v S` has the same packing dimension as `S`. -/
theorem packingDim_scaleTranslateImg {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Metric.packingDim (scaleTranslateImg c v S) = Metric.packingDim S :=
  (biLipschitzWith_scaleTranslate hc v).packingDim_image S

/-- Covering-number scaling estimate `N_δ(c S + v) ≤ N_{δ / c}(S)` for `c > 0`. -/
theorem coveringNumber_scaleTranslateImg_le {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ≥0) :
    Metric.coveringNumber δ (scaleTranslateImg c v S) ≤
      Metric.coveringNumber (δ / Real.toNNReal c) S := by
  have hc_nn : (Real.toNNReal c : ℝ) = c := Real.coe_toNNReal c hc.le
  have hlip : LipschitzWith (Real.toNNReal c) (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x + v) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, hc_nn]
  have hmul : Real.toNNReal c * (δ / Real.toNNReal c) = δ :=
    mul_div_cancel₀ δ (Real.toNNReal_pos.mpr hc).ne'
  rw [scaleTranslateImg_def]
  nth_rw 1 [← hmul]
  exact Metric.coveringNumber_image_le_of_lipschitzOnWith (hlip.lipschitzOnWith (s := S))

end ScaleTranslate

/-! ### 2. Isometric Line Parameterizations and Projection Separation -/

section LineGeometry

variable {d : ℕ}

/-- Affine line parameterization `τ ↦ τ • u + p` in `EuclideanSpace ℝ (Fin d)`. -/
def lineParam (p u : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  τ • u + p

/-- Definitional unfolding of `lineParam`. -/
theorem lineParam_def (p u : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    lineParam p u τ = τ • u + p := rfl

/-- When `‖u‖ = 1`, `lineParam p u` is an isometry from `ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_lineParam {p u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    Isometry (lineParam p u) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [lineParam_def, lineParam_def, dist_add_right, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hu, mul_one, Real.dist_eq]

/-- Points of `lineParam p u` remain on `L` whenever `p ∈ L` and `u ∈ L.direction`. -/
theorem lineParam_mem {L : AffineGrassmannian d 1} {p u : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ L) (hu : u ∈ L.direction) (τ : ℝ) : lineParam p u τ ∈ L := by
  rw [AffineGrassmannian.mem_iff_standardForm] at hp ⊢
  rw [lineParam_def, show (τ • u + p) - L.basePoint = τ • u + (p - L.basePoint) by abel]
  exact L.direction.add_mem (L.direction.smul_mem τ hu) hp

/-- Membership characterization for an affine line `L` via `lineParam p u`. -/
theorem mem_iff_exists_lineParam {L : AffineGrassmannian d 1} {p u : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ L) (hu : u ∈ L.direction) (hu_norm : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ L ↔ ∃ τ : ℝ, lineParam p u τ = x := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hdir : L.direction = Submodule.span ℝ {u} := by
    refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr hu)) ?_).symm
    rw [finrank_span_singleton hu_ne, L.finrank_direction_eq]
  constructor
  · intro hx
    have hdiff : x - p ∈ L.direction := by
      rw [AffineGrassmannian.mem_iff_standardForm] at hp hx
      simpa [sub_sub_sub_cancel_right] using L.direction.sub_mem hx hp
    rw [hdir, Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨τ, hτ⟩
    exact ⟨τ, by rw [lineParam_def, hτ, sub_add_cancel]⟩
  · rintro ⟨τ, rfl⟩; exact lineParam_mem hp hu τ

/-- Closest-point projection estimate: if `dist L L' ≤ r` and `x ∈ L'`, then
`y := L.directionProj x + L.basePoint` lies on `L` with `‖y - x‖ ≤ max ‖x‖ 1 * r`. -/
theorem exists_mem_ball_of_dist_affineGrassmannian_le {L L' : AffineGrassmannian d 1}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ L') {r : ℝ} (hdist : dist L L' ≤ r) :
    ∃ y ∈ L, ‖y - x‖ ≤ max ‖x‖ 1 * r := by
  let y : EuclideanSpace ℝ (Fin d) := L.directionProj x + L.basePoint
  have hy_orth : L.directionᗮ.starProjection (L.directionProj x) = 0 := by
    rw [AffineGrassmannian.directionProj_def, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact L.direction.starProjection_apply_mem x
  have hyL : y ∈ L := by
    rw [AffineGrassmannian.mem_iff_starProjection_orthogonal, map_add, hy_orth, zero_add,
      Submodule.starProjection_eq_self_iff.mpr L.basePoint_mem_orthogonal]
  have hx_eq : x = L'.directionProj x + L'.basePoint := by
    have hb := AffineGrassmannian.basePoint_eq_starProjection_of_mem hx
    rw [Submodule.starProjection_orthogonal_val, ← AffineGrassmannian.directionProj_def] at hb
    rw [hb]; abel
  have hdiff : y - x = (L.directionProj - L'.directionProj) x + (L.basePoint - L'.basePoint) := by
    dsimp [y]; nth_rw 2 [hx_eq]; rw [sub_apply]; abel
  have hnorm : ‖y - x‖ ≤ max ‖x‖ 1 * r := by
    rw [hdiff]
    have h1 := norm_add_le ((L.directionProj - L'.directionProj) x) (L.basePoint - L'.basePoint)
    have h2 := ContinuousLinearMap.le_opNorm (L.directionProj - L'.directionProj) x
    have h3 : ‖L.directionProj - L'.directionProj‖ * ‖x‖ + ‖L.basePoint - L'.basePoint‖ ≤
        max ‖x‖ 1 * (‖L.directionProj - L'.directionProj‖ + ‖L.basePoint - L'.basePoint‖) := by
      have hx_le : ‖x‖ ≤ max ‖x‖ 1 := le_max_left _ _
      have h1_le : (1 : ℝ) ≤ max ‖x‖ 1 := le_max_right _ _
      nlinarith [norm_nonneg (L.directionProj - L'.directionProj),
        norm_nonneg (L.basePoint - L'.basePoint)]
    have h4 : max ‖x‖ 1 * dist L L' ≤ max ‖x‖ 1 * r :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    rw [← AffineGrassmannian.dist_eq] at h3
    exact h1.trans ((add_le_add h2 le_rfl).trans (h3.trans h4))
  exact ⟨y, hyL, hnorm⟩

end LineGeometry

/-! ### 3. Separated-Net Extraction and Grassmannian Covering Helpers -/

section SeparationAndCovering

private lemma exists_finset_isSeparated_of_lt_coveringNumber {X : Type*} [MetricSpace X]
    {A : Set X} (hA_tb : TotallyBounded A) {q : ℝ} {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hcov_gt : ENNReal.ofReal ((δ : ℝ) ^ (-q)) < (Metric.coveringNumber δ A : ℝ≥0∞)) :
    ∃ S : Finset X, (S : Set X) ⊆ A ∧ Metric.IsSeparated (δ : ℝ≥0∞) (S : Set X) ∧
      (δ : ℝ) ^ (-q) ≤ (S.card : ℝ) := by
  have hε0 : 0 < δ / 2 := half_pos hδ0
  have hcov_fin : Metric.coveringNumber (δ / 2) A ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hε0 hA_tb)
  have h2ε : 2 * (δ / 2) = δ := mul_div_cancel₀ δ two_ne_zero
  have hpack_fin : Metric.packingNumber δ A ≠ ⊤ :=
    ne_top_of_le_ne_top hcov_fin
      ((h2ε ▸ Metric.packingNumber_two_mul_le_externalCoveringNumber (δ / 2) A).trans
        (Metric.externalCoveringNumber_le_coveringNumber (δ / 2) A))
  obtain ⟨B, hBA, hB_fin, hB_sep, hB_card⟩ := Metric.exists_set_encard_eq_packingNumber hpack_fin
  let S : Finset X := hB_fin.toFinset
  have hS_coe : (S : Set X) = B := hB_fin.coe_toFinset
  have hcov_le : (Metric.coveringNumber δ A : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) := by
    have h1 : Metric.coveringNumber δ A ≤ S.card := by
      calc Metric.coveringNumber δ A
        _ ≤ Metric.packingNumber δ A := Metric.coveringNumber_le_packingNumber δ A
        _ = B.encard := hB_card.symm
        _ = (S : Set X).encard := by rw [hS_coe]
        _ = S.card := Set.encard_coe_eq_coe_finsetCard S
    simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono h1
  have hlt : ENNReal.ofReal ((δ : ℝ) ^ (-q)) < (S.card : ℝ≥0∞) := hcov_gt.trans_le hcov_le
  rw [← ENNReal.ofReal_natCast] at hlt
  have hcard_pos : (0 : ℝ) < S.card := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hδ0) (-q))).trans hlt)
  exact ⟨S, hS_coe ▸ hBA, hS_coe ▸ hB_sep,
    ((ENNReal.ofReal_lt_ofReal_iff hcard_pos).mp hlt).le⟩

/-- Frequent separated finite net extraction from a strict upper box dimension lower bound. -/
theorem exists_finset_isSeparated_lt_upperBoxDim {X : Type*} [MetricSpace X] {A : Set X}
    (hA_tb : TotallyBounded A) {q : ℝ} (hq : ENNReal.ofReal q < Metric.upperBoxDim A)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ) < δ₀ ∧
      ∃ S : Finset X, (S : Set X) ⊆ A ∧ Metric.IsSeparated (δ : ℝ≥0∞) (S : Set X) ∧
        (δ : ℝ) ^ (-q) ≤ (S.card : ℝ) := by
  have hnot : ¬ ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < min δ₀ 1 →
      (Metric.coveringNumber δ A : ℝ≥0∞) ≤ ENNReal.ofReal ((δ : ℝ) ^ (-q)) := by
    intro hall
    have hub : Metric.upperBoxDim A ≤ ENNReal.ofReal q := by
      refine Metric.upperBoxDim_le_of_eventually_coveringNumber hA_tb.isBounded fun ε _ ↦ ?_
      refine ⟨1, zero_lt_one, min δ₀ 1, lt_min hδ₀ zero_lt_one, fun δ hδ0 hδ1 ↦ ?_⟩
      refine (hall δ hδ0 hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [one_mul]
      have hδ_le1 : (δ : ℝ) ≤ 1 := hδ1.le.trans (min_le_right _ _)
      exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hδ0) hδ_le1 (by linarith)
    exact hq.not_ge hub
  push Not at hnot
  rcases hnot with ⟨δ, hδ0, hδ_lt, hcov_gt⟩
  obtain ⟨S, hSA, hS_sep, hS_card⟩ :=
    exists_finset_isSeparated_of_lt_coveringNumber hA_tb hδ0 hcov_gt
  exact ⟨δ, hδ0, hδ_lt.trans_le (min_le_left _ _), S, hSA, hS_sep, hS_card⟩

/-- Eventual separated finite net extraction from a strict lower box dimension lower bound. -/
theorem exists_finset_isSeparated_lt_lowerBoxDim {X : Type*} [MetricSpace X] {A : Set X}
    (hA_tb : TotallyBounded A) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ENNReal.ofReal q < Metric.lowerBoxDim A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < δ₀ →
      ∃ S : Finset X, (S : Set X) ⊆ A ∧ Metric.IsSeparated (δ : ℝ≥0∞) (S : Set X) ∧
        (δ : ℝ) ^ (-q) ≤ (S.card : ℝ) := by
  let q_nn : ℝ≥0 := Real.toNNReal q
  have hq_eq : (q_nn : ℝ) = q := Real.coe_toNNReal q hq0
  have hnot_low : ¬ Metric.HasLowerBoxScaling 1 q_nn A := fun hlow ↦
    hq.not_ge ((Metric.lowerBoxDim_le_of_hasLowerBoxScaling hlow).trans_eq
      (by rw [← ENNReal.ofReal_coe_nnreal, hq_eq]))
  rw [Metric.hasLowerBoxScaling_iff] at hnot_low
  push Not at hnot_low
  obtain ⟨δ₀, hδ₀_pos, hcov_gt⟩ := hnot_low hA_tb.isBounded
  refine ⟨δ₀, NNReal.coe_pos.mpr hδ₀_pos, fun δ hδ0 hδ_lt ↦ ?_⟩
  have hδ_le : δ ≤ δ₀ := NNReal.coe_le_coe.mp hδ_lt.le
  have hgt := hcov_gt δ hδ0 hδ_le
  have hpow_eq : ((1 * δ⁻¹ ^ (q_nn : ℝ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((δ : ℝ) ^ (-q)) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast
    rw [one_mul, hq_eq, Real.inv_rpow (NNReal.coe_nonneg δ), Real.rpow_neg (NNReal.coe_nonneg δ)]
  rw [hpow_eq] at hgt
  exact exists_finset_isSeparated_of_lt_coveringNumber hA_tb hδ0 hgt

/-- Finite `δ`-ball covers of the full Grassmannian `WithGap ℝ 1 d` of size
`≤ C * δ^{-(d - 1)}` for all `0 < δ ≤ 1`. -/
theorem exists_finset_cover_withGap_one (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 →
        ∃ G : Finset (TauCeti.finiteGrassmannian.WithGap ℝ 1 d),
          (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) ⊆
            ⋃ g ∈ G, Metric.closedBall g (δ : ℝ) ∧
          (G.card : ℝ) ≤ (C : ℝ) * (δ : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := hasBoxScaling_univ_withGap_one d hd
  let C : ℝ≥0 := max C₀ 1
  refine ⟨C, zero_lt_one.trans_le (le_max_right C₀ 1), fun δ hδ0 hδ1 ↦ ?_⟩
  have hcov := (hC₀.mono_const (le_max_left C₀ 1)).2 hδ0 hδ1
  have hcov_ne : Metric.coveringNumber δ
      (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hcov
    exact ENNReal.coe_ne_top (top_le_iff.mp hcov)
  obtain ⟨D, _, hD_fin, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
  let G : Finset (TauCeti.finiteGrassmannian.WithGap ℝ 1 d) := hD_fin.toFinset
  have hG_coe : (G : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) = D := hD_fin.coe_toFinset
  have hG_sub : (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) ⊆
      ⋃ g ∈ G, Metric.closedBall g (δ : ℝ) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov
    simpa only [Finset.mem_coe, ← hG_coe] using hD_cov
  have hG_card : (G.card : ℝ≥0∞) ≤ ↑(C * δ⁻¹ ^ ((d - 1 : ℕ) : ℝ)) := by
    have henc : (G.card : ℕ∞) = Metric.coveringNumber δ
        (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) := by
      rw [← hD_card, ← Set.encard_coe_eq_coe_finsetCard, hG_coe]
    calc (G.card : ℝ≥0∞)
      _ = ((G.card : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_coe G.card).symm
      _ ≤ (Metric.coveringNumber δ
            (Set.univ : Set (TauCeti.finiteGrassmannian.WithGap ℝ 1 d)) : ℝ≥0∞) :=
          ENat.toENNReal_mono henc.le
      _ ≤ ↑(C * δ⁻¹ ^ ((d - 1 : ℕ) : ℝ)) := hcov
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hG_card
  push_cast at hG_card
  rw [Real.inv_rpow (NNReal.coe_nonneg δ), ← Real.rpow_neg (NNReal.coe_nonneg δ)] at hG_card
  exact ⟨G, hG_sub, hG_card⟩

/-- Finset pigeonhole principle over a finite family of sets covering `φ '' S`: some fiber has
cardinality at least `S.card / G.card`. -/
theorem exists_mem_cover_subset_card_ge {α β γ : Type*}
    {S : Finset α} (hS : S.Nonempty) {G : Finset β} {cov : β → Set γ} {φ : α → γ}
    (hcov : ∀ a ∈ S, ∃ g ∈ G, φ a ∈ cov g) :
    ∃ g ∈ G, ∃ S₀ ⊆ S, (∀ a ∈ S₀, φ a ∈ cov g) ∧
      (S.card : ℝ) ≤ (G.card : ℝ) * (S₀.card : ℝ) := by
  classical
  have hG_ne : G.Nonempty := by
    obtain ⟨a, ha⟩ := hS; obtain ⟨g, hg, _⟩ := hcov a ha; exact ⟨g, hg⟩
  choose g_map hg_mem hg_cov using fun a : {a : α // a ∈ S} ↦ hcov a.1 a.2
  let f : α → β := fun a ↦ if ha : a ∈ S then g_map ⟨a, ha⟩ else hG_ne.choose
  have hf_mem : ∀ a ∈ S, f a ∈ G := fun a ha ↦ by simp [f, ha, hg_mem]
  have hf_cov : ∀ a ∈ S, φ a ∈ cov (f a) := fun a ha ↦ by simp [f, ha, hg_cov]
  have hsum : S.card = ∑ g ∈ G, (S.filter (fun a ↦ f a = g)).card := by
    simpa only [Finset.card_filter] using
      Finset.card_eq_sum_card_fiberwise hf_mem
  obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image G
    (fun g ↦ (S.filter (fun a ↦ f a = g)).card) hG_ne
  let S₀ : Finset α := S.filter (fun a ↦ f a = g₀)
  have hcard_le : S.card ≤ G.card * S₀.card := by
    rw [hsum]
    exact (Finset.sum_le_sum fun g hg ↦ hmax g hg).trans_eq
      (by simp [S₀, Finset.sum_const])
  refine ⟨g₀, hg₀, S₀, Finset.filter_subset _ _, fun a ha ↦ ?_, by exact_mod_cast hcard_le⟩
  obtain ⟨haS, rfl⟩ := Finset.mem_filter.mp ha
  exact hf_cov a haS

end SeparationAndCovering

end

end Papers.arxiv_2409_03678
