module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Fraser, "On variants of the
   Furstenberg set problem", arXiv:2409.03678v1, https://arxiv.org/abs/2409.03678v1, DOI:
   https://doi.org/10.1090/proc/17521. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Basic
public import PaperLib.Geometry.Euclidean.AffineGrassmannian.Chart
public import PaperLib.MeasureTheory.Geometric.PackingBox

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import PaperLib.MeasureTheory.Geometric.CantorRealization
import Papers.arxiv_2409_03678.BoxBounds

/-!
# Sharpness for Box-Dimension Furstenberg Sets (`arXiv:2409.03678v1`, Section 3)

Formalizes Theorem 1.2 of Jonathan M. Fraser, *On variants of the Furstenberg
set problem* (`arXiv:2409.03678v1`), constructing for every $d \ge 2$, $s \in [0, 1]$, and
$t \in [0, 2(d - 1)]$ a bounded set $X \subseteq \mathbb{R}^d$ with
$\underline{\dim}_{\mathrm{B}}(X) = \overline{\dim}_{\mathrm{B}}(X) = \max\{s, t + 1 - d\}$
and a nonempty line family $\mathcal{L} \subseteq \mathcal{A}(d, 1)$ with
$\underline{\dim}_{\mathrm{B}}(\mathcal{L}) = \overline{\dim}_{\mathrm{B}}(\mathcal{L}) = t$
such that every $L \in \mathcal{L}$ intersects $X$ in a nonempty set of Hausdorff dimension at
least $s$.

## Main declarations

- `exists_bounded_set_boxDim_eq_max`: Theorem 1.2, sharpness construction for upper and lower
  box dimensions.

## Source correspondence

- `main.tex`: Theorem 1.2 and Section 3.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section Helpers

private lemma coveringNumber_union_le {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (A B : Set X) :
    Metric.coveringNumber ε (A ∪ B) ≤
      Metric.coveringNumber ε A + Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : Metric.coveringNumber ε B = ⊤
  · simp [hB]
  obtain ⟨D₁, hD₁A, _, hD₁_cov, hD₁_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA
  obtain ⟨D₂, hD₂B, _, hD₂_cov, hD₂_card⟩ := Metric.exists_set_encard_eq_coveringNumber hB
  have hcov : Metric.IsCover ε (A ∪ B) (D₁ ∪ D₂) := by
    rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hD₁_cov hD₂_cov ⊢
    rintro x (hxA | hxB)
    · rcases mem_iUnion₂.mp (hD₁_cov hxA) with ⟨d, hd, hxd⟩
      exact mem_iUnion₂.mpr ⟨d, Or.inl hd, hxd⟩
    · rcases mem_iUnion₂.mp (hD₂_cov hxB) with ⟨d, hd, hxd⟩
      exact mem_iUnion₂.mpr ⟨d, Or.inr hd, hxd⟩
  calc Metric.coveringNumber ε (A ∪ B)
    _ ≤ (D₁ ∪ D₂).encard := hcov.coveringNumber_le_encard (union_subset_union hD₁A hD₂B)
    _ ≤ D₁.encard + D₂.encard := encard_union_le D₁ D₂
    _ = Metric.coveringNumber ε A + Metric.coveringNumber ε B := by rw [hD₁_card, hD₂_card]

private lemma coveringNumber_biUnion_finset_toENNReal_le {X ι : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (F : Finset ι) (S : ι → Set X) :
    (Metric.coveringNumber ε (⋃ i ∈ F, S i) : ℝ≥0∞) ≤
      ∑ i ∈ F, (Metric.coveringNumber ε (S i) : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact ((ENat.toENNReal_mono (coveringNumber_union_le ε _ _)).trans_eq
      (ENat.toENNReal_add _ _)).trans (add_le_add le_rfl ih)

private lemma isometry_smul_unit {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    Isometry (fun r : ℝ ↦ r • w) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hw, mul_one, Real.dist_eq]

private lemma exists_seq_subset_closedBall_boxDim_eq (k : ℕ) (hk : 1 ≤ k) {α R : ℝ}
    (hα0 : 0 ≤ α) (hαk : α ≤ k) (hR : 0 < R) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin k),
      (∀ n, u n ∈ Metric.closedBall 0 R) ∧
      Metric.lowerBoxDim (Set.range u) = ENNReal.ofReal α ∧
      Metric.upperBoxDim (Set.range u) = ENNReal.ofReal α := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · refine ⟨fun _ ↦ 0, fun _ ↦ Metric.mem_closedBall_self hR.le, ?_, ?_⟩
    · rw [Set.range_const, Metric.lowerBoxDim_singleton, ENNReal.ofReal_zero]
    · rw [Set.range_const, Metric.upperBoxDim_singleton, ENNReal.ofReal_zero]
  · obtain ⟨u₀, _, hu₀_mem, hu₀_lo, hu₀_up⟩ :=
      Metric.exists_countable_subset_unitCube_boxDim_eq hk hα_pos hαk
    let c : ℝ := R / (k : ℝ)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hc_pos : 0 < c := div_pos hR hk_pos
    let u : ℕ → EuclideanSpace ℝ (Fin k) := fun n ↦ c • u₀ n
    have hnorm : ∀ n, ‖u₀ n‖ ≤ k := fun n ↦ by
      have hsq : ‖u₀ n‖ ^ 2 ≤ (k : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin k, u₀ n i ^ 2
          _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hi := hu₀_mem n i
              nlinarith [hi.1, hi.2]
          _ = k := by simp
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hsq2 : ‖u₀ n‖ ^ 2 ≤ (k : ℝ) ^ 2 := hsq.trans (by nlinarith)
      exact (sq_le_sq₀ (norm_nonneg _) hk_pos.le).mp hsq2
    have hmem : ∀ n, u n ∈ Metric.closedBall 0 R := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      calc c * ‖u₀ n‖ ≤ (R / (k : ℝ)) * k := mul_le_mul_of_nonneg_left (hnorm n) hc_pos.le
        _ = R := div_mul_cancel₀ R hk_pos.ne'
    have hrange : Set.range u = scaleTranslateImg c 0 (Set.range u₀) := by
      ext y; simp only [Set.mem_range, mem_scaleTranslateImg_iff, u]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨u₀ n, ⟨n, rfl⟩, by simp⟩
      · rintro ⟨x, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp⟩
    refine ⟨u, hmem, ?_, ?_⟩
    · rw [hrange, lowerBoxDim_scaleTranslateImg hc_pos.ne', hu₀_lo]
    · rw [hrange, upperBoxDim_scaleTranslateImg hc_pos.ne', hu₀_up]

private lemma graphAffineLine_boxDim_eq (d : ℕ) (hd : 2 ≤ d)
    {Vset Wset : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (hV_ne : Vset.Nonempty) (hW_ne : Wset.Nonempty)
    (hV_sub : Vset ⊆ Metric.closedBall 0 (1 / 4))
    (hW_sub : Wset ⊆ Metric.closedBall 0 1)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hV_lo : Metric.lowerBoxDim Vset = ENNReal.ofReal t₁)
    (hV_up : Metric.upperBoxDim Vset = ENNReal.ofReal t₁)
    (hW_lo : Metric.lowerBoxDim Wset = ENNReal.ofReal t₂)
    (hW_up : Metric.upperBoxDim Wset = ENNReal.ofReal t₂) :
    let Lset : Set (AffineGrassmannian d 1) :=
      (fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
        graphAffineLine d (by omega) p.1 p.2) '' (Vset ×ˢ Wset)
    Lset.Nonempty ∧
      Metric.lowerBoxDim Lset = ENNReal.ofReal (t₁ + t₂) ∧
      Metric.upperBoxDim Lset = ENNReal.ofReal (t₁ + t₂) := by
  intro Lset
  have hprod := Metric.lowerBoxDim_and_upperBoxDim_prod_eq_add hV_ne hW_ne
    (hV_lo.trans hV_up.symm) (hW_lo.trans hW_up.symm)
  have hbi := (biLipschitzOnWith_graphAffineLine d (by omega) 1).mono
    (Set.prod_mono hV_sub hW_sub)
  have hsum : Metric.upperBoxDim Vset + Metric.upperBoxDim Wset = ENNReal.ofReal (t₁ + t₂) := by
    rw [hV_up, hW_up, ENNReal.ofReal_add ht₁ ht₂]
  refine ⟨?_, ?_, ?_⟩
  · rcases hV_ne with ⟨v₀, hv₀⟩; rcases hW_ne with ⟨w₀, hw₀⟩
    exact ⟨_, ⟨(v₀, w₀), ⟨hv₀, hw₀⟩, rfl⟩⟩
  · rw [hbi.lowerBoxDim_image, hprod.1, hsum]
  · rw [hbi.upperBoxDim_image, hprod.2, hsum]

private def embedUnit (d : ℕ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin (d - 1)))
    (E : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun r : ℝ ↦ r • graphUnitVec d hd v) '' E

private def branchY (d : ℕ) (hd : 1 ≤ d) (v : ℕ → EuclideanSpace ℝ (Fin (d - 1)))
    (E : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ n : ℕ, scaleTranslateImg ((1 / 2 : ℝ) ^ n) 0 (embedUnit d hd (v n) E)

private def fullX (d : ℕ) (hd : 1 ≤ d) (v u : ℕ → EuclideanSpace ℝ (Fin (d - 1)))
    (E : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ m : ℕ, scaleTranslateImg ((1 / 2 : ℝ) ^ m) (coordTailEmb d hd (u m)) (branchY d hd v E)

private lemma embedUnit_subset_closedBall_one {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) {E : Set ℝ} (hE : E ⊆ Icc 0 1) :
    embedUnit d hd v E ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨r, hr, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_graphUnitVec, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (hE hr).1]
  exact (hE hr).2

private lemma branchY_subset_closedBall_one {d : ℕ} (hd : 1 ≤ d)
    (v : ℕ → EuclideanSpace ℝ (Fin (d - 1))) {E : Set ℝ} (hE : E ⊆ Icc 0 1) :
    branchY d hd v E ⊆ Metric.closedBall 0 1 := by
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
  rcases mem_scaleTranslateImg_iff.mp hn with ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by norm_num) n)]
  have hz_norm : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      embedUnit_subset_closedBall_one hd (v n) hE hz
  calc (1 / 2 : ℝ) ^ n * ‖z‖ ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hz_norm (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma fullX_subset_closedBall_two {d : ℕ} (hd : 1 ≤ d)
    (v u : ℕ → EuclideanSpace ℝ (Fin (d - 1))) {E : Set ℝ} (hE : E ⊆ Icc 0 1)
    (hu : ∀ m, u m ∈ Metric.closedBall 0 1) :
    fullX d hd v u E ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
  rcases mem_scaleTranslateImg_iff.mp hm with ⟨y, hy, rfl⟩
  have hy_norm : ‖y‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using branchY_subset_closedBall_one hd v hE hy
  have hu_norm : ‖coordTailEmb d hd (u m)‖ ≤ 1 := by
    rw [(coordTailEmb d hd).norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hu m
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖(1 / 2 : ℝ) ^ m • y + coordTailEmb d hd (u m)‖
    _ ≤ ‖(1 / 2 : ℝ) ^ m • y‖ + ‖coordTailEmb d hd (u m)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) ^ m * ‖y‖ + ‖coordTailEmb d hd (u m)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) m)]
    _ ≤ 1 * 1 + 1 := add_le_add
        (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hy_norm (norm_nonneg _) zero_le_one)
        hu_norm
    _ = 2 := by norm_num

private lemma line_inter_fullX_dimH_ge {d : ℕ} (hd : 1 ≤ d)
    (v u : ℕ → EuclideanSpace ℝ (Fin (d - 1))) {E : Set ℝ} (hE_ne : E.Nonempty)
    {s : ℝ} (hE_dim : _root_.dimH E = ENNReal.ofReal s) (n m : ℕ) :
    ((graphAffineLine d hd (v n) (u m) : Set (EuclideanSpace ℝ (Fin d))) ∩
        fullX d hd v u E).Nonempty ∧
      ENNReal.ofReal s ≤
        _root_.dimH ((graphAffineLine d hd (v n) (u m) : Set (EuclideanSpace ℝ (Fin d))) ∩
          fullX d hd v u E) := by
  let piece : Set (EuclideanSpace ℝ (Fin d)) :=
    scaleTranslateImg ((1 / 2 : ℝ) ^ m) (coordTailEmb d hd (u m))
      (scaleTranslateImg ((1 / 2 : ℝ) ^ n) 0 (embedUnit d hd (v n) E))
  have hsub_X : piece ⊆ fullX d hd v u E := by
    rintro x ⟨y, hy, rfl⟩
    exact Set.mem_iUnion.mpr ⟨m, mem_scaleTranslateImg_iff.mpr
      ⟨y, Set.mem_iUnion.mpr ⟨n, hy⟩, rfl⟩⟩
  have hsub_L : piece ⊆ (graphAffineLine d hd (v n) (u m) : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨_, ⟨_, ⟨r, _, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, AffineGrassmannian.mem_iff_starProjection_orthogonal,
      basePoint_graphAffineLine, direction_graphAffineLine]
    have hzero : (graphDirSubmodule d hd (v n))ᗮ.starProjection (graphUnitVec d hd (v n)) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span (Set.mem_singleton _)
    dsimp only
    rw [map_add, add_zero, map_smul, map_smul, map_smul, hzero, smul_zero, smul_zero, smul_zero,
      zero_add]
  have hsub : piece ⊆ (graphAffineLine d hd (v n) (u m) : Set (EuclideanSpace ℝ (Fin d))) ∩
      fullX d hd v u E := Set.subset_inter hsub_L hsub_X
  have hpiece_ne : piece.Nonempty := by
    rcases hE_ne with ⟨r₀, hr₀⟩
    exact ⟨_, ⟨_, ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩, rfl⟩⟩
  have hcm : (1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hcn : (1 / 2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpiece_dim : _root_.dimH piece = ENNReal.ofReal s := by
    dsimp [piece]
    rw [dimH_scaleTranslateImg hcm, dimH_scaleTranslateImg hcn, embedUnit,
      (isometry_smul_unit (norm_graphUnitVec d hd (v n))).dimH_image, hE_dim]
  exact ⟨hpiece_ne.mono hsub, hpiece_dim ▸ dimH_mono hsub⟩

private lemma coveringNumber_branchY_le {d : ℕ} (hd : 1 ≤ d)
    (v : ℕ → EuclideanSpace ℝ (Fin (d - 1))) {E : Set ℝ} (hE_sub : E ⊆ Icc 0 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE_scale : Metric.HasBoxScaling 2 ⟨s, hs0.le⟩ E) :
    let q : ℝ := (1 / 2 : ℝ) ^ s
    let CY : ℝ := 1 + 2 * (1 - q)⁻¹
    0 < CY ∧ ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < 1 →
      (Metric.coveringNumber δ (branchY d hd v E) : ℝ≥0∞) ≤
        ENNReal.ofReal (CY * (δ : ℝ) ^ (-s)) := by
  intro q CY
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) s
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hCY_pos : 0 < CY := by positivity
  refine ⟨hCY_pos, fun δ hδ0 hδ1 ↦ ?_⟩
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
  obtain ⟨l', hl'_le, hl'_lt⟩ :=
    Dynamics.exists_pow_le_and_lt_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hδ_pos hδ1
  let l : ℕ := l' + 2
  let piece : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    scaleTranslateImg ((1 / 2 : ℝ) ^ n) 0 (embedUnit d hd (v n) E)
  let Y_head : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n ∈ Finset.range l, piece n
  let Y_tail : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n ∈ {n : ℕ | l ≤ n}, piece n
  have hY_eq : branchY d hd v E = Y_head ∪ Y_tail := by
    ext y; simp only [branchY, Y_head, Y_tail, Set.mem_iUnion, Set.mem_union, Finset.mem_range,
      Set.mem_ofPred_eq, piece]
    constructor
    · rintro ⟨n, hn⟩
      rcases lt_or_ge n l with hlt | hge
      · exact Or.inl ⟨n, hlt, hn⟩
      · exact Or.inr ⟨n, hge, hn⟩
    · rintro (⟨n, _, hn⟩ | ⟨n, _, hn⟩) <;> exact ⟨n, hn⟩
  have htail_ediam : Metric.ediam Y_tail ≤ δ := by
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    have hnorm_half : ∀ z ∈ Y_tail, ‖z‖ ≤ (δ : ℝ) / 2 := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨n, hn_ge, hz_piece⟩
      rcases mem_scaleTranslateImg_iff.mp hz_piece with ⟨w, hw_emb, rfl⟩
      have hw_norm : ‖w‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          embedUnit_subset_closedBall_one hd (v n) hE_sub hw_emb
      rw [add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) n)]
      calc (1 / 2 : ℝ) ^ n * ‖w‖
        _ ≤ (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hw_norm (pow_nonneg (by norm_num) n)
        _ = (1 / 2 : ℝ) ^ n := mul_one _
        _ ≤ (1 / 2 : ℝ) ^ l := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_ge
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (l' + 1) := by dsimp [l]; rw [pow_succ']
        _ ≤ (1 / 2 : ℝ) * (δ : ℝ) := mul_le_mul_of_nonneg_left hl'_le (by norm_num)
        _ = (δ : ℝ) / 2 := by ring
    have hdist : dist x y ≤ (δ : ℝ) := (dist_triangle x 0 y).trans (by
      rw [dist_zero_right, dist_zero_left]; linarith [hnorm_half x hx, hnorm_half y hy])
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hdist
  have htail_cov : (Metric.coveringNumber δ Y_tail : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by
    simpa only [ENat.toENNReal_one, ENNReal.ofReal_one] using
      ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le htail_ediam)
  have hpiece_cov : ∀ n ∈ Finset.range l,
      (Metric.coveringNumber δ (piece n) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * (δ : ℝ) ^ (-s) * q ^ n) := by
    intro n hn
    have hn_le : n ≤ l' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hcn_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    let cn : ℝ≥0 := Real.toNNReal ((1 / 2 : ℝ) ^ n)
    have hcn_coe : (cn : ℝ) = (1 / 2 : ℝ) ^ n := Real.coe_toNNReal _ hcn_pos.le
    let r : ℝ≥0 := δ / cn
    have hr_pos : 0 < r := div_pos hδ0 (Real.toNNReal_pos.mpr hcn_pos)
    have hr_coe : (r : ℝ) = (δ : ℝ) * (2 : ℝ) ^ n := by
      calc (r : ℝ) = (δ : ℝ) / (cn : ℝ) := NNReal.coe_div δ cn
        _ = (δ : ℝ) * (2 : ℝ) ^ n := by rw [hcn_coe, one_div, inv_pow, div_inv_eq_mul]
    have hr_pos_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
    have hcov_r : Metric.coveringNumber δ (piece n) ≤ Metric.coveringNumber r E := by
      refine (coveringNumber_scaleTranslateImg_le hcn_pos 0 _ δ).trans_eq ?_
      rw [embedUnit, (isometry_smul_unit (norm_graphUnitVec d hd (v n))).coveringNumber_image]
    have hr_lt_two : (r : ℝ) < 2 := by
      rw [hr_coe]
      calc (δ : ℝ) * (2 : ℝ) ^ n
        _ ≤ (δ : ℝ) * (2 : ℝ) ^ (l' + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn_le) hδ_pos.le
        _ < (1 / 2 : ℝ) ^ l' * (2 : ℝ) ^ (l' + 1) :=
            mul_lt_mul_of_pos_right hl'_lt (by positivity)
        _ = 2 := by rw [one_div, inv_pow, pow_succ]; field_simp
    have hr_pow : (Metric.coveringNumber r E : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (r : ℝ) ^ (-s)) := by
      rcases le_or_gt r 1 with hr1 | hr1
      · have hbox := (Metric.hasBoxScaling_iff.mp hE_scale).2 hr_pos hr1
        refine hbox.trans_eq ?_
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1
        rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow, NNReal.coe_inv,
          Real.inv_rpow hr_pos_real.le, Real.rpow_neg hr_pos_real.le]; rfl
      · have hed : Metric.ediam E ≤ r := by
          have hed1 : Metric.ediam E ≤ 1 := by
            refine Metric.ediam_le fun a ha b hb ↦ ?_
            have ha' := hE_sub ha; have hb' := hE_sub hb
            rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (abs_le.mpr
              ⟨by linarith [ha'.1, hb'.2], by linarith [ha'.2, hb'.1]⟩)
          exact hed1.trans (ENNReal.coe_le_coe.mpr hr1.le)
        have hcov1 : (Metric.coveringNumber r E : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by
          simpa only [ENat.toENNReal_one, ENNReal.ofReal_one] using
            ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hed)
        have h2s : (1 : ℝ) ≤ 2 * (r : ℝ) ^ (-s) := by
          have hr_s : (r : ℝ) ^ s ≤ (2 : ℝ) ^ s :=
            Real.rpow_le_rpow hr_pos_real.le hr_lt_two.le hs0.le
          have h2_s : (2 : ℝ) ^ s ≤ 2 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          have hinv : (2 : ℝ)⁻¹ ≤ (r : ℝ) ^ (-s) := by
            rw [Real.rpow_neg hr_pos_real.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos_real s) (hr_s.trans h2_s)
          linarith
        exact hcov1.trans (ENNReal.ofReal_le_ofReal h2s)
    have hrpow_eq : (r : ℝ) ^ (-s) = (δ : ℝ) ^ (-s) * q ^ n := by
      rw [hr_coe, Real.mul_rpow hδ_pos.le (by positivity),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast q n,
        show q = (2 : ℝ) ^ (-s) by
          dsimp [q]; rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul],
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    exact (ENat.toENNReal_mono hcov_r).trans (hr_pow.trans_eq (by rw [hrpow_eq, mul_assoc]))
  have hhead_cov : (Metric.coveringNumber δ Y_head : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * (1 - q)⁻¹ * (δ : ℝ) ^ (-s)) := by
    have hsum1 : (Metric.coveringNumber δ Y_head : ℝ≥0∞) ≤
        ∑ n ∈ Finset.range l, ENNReal.ofReal (2 * (δ : ℝ) ^ (-s) * q ^ n) :=
      (coveringNumber_biUnion_finset_toENNReal_le δ (Finset.range l) piece).trans
        (Finset.sum_le_sum hpiece_cov)
    have hsum_real : ∑ n ∈ Finset.range l, 2 * (δ : ℝ) ^ (-s) * q ^ n ≤
        2 * (1 - q)⁻¹ * (δ : ℝ) ^ (-s) := by
      have hgeo : ∑ n ∈ Finset.range l, q ^ n ≤ (1 - q)⁻¹ :=
        ((summable_geometric_of_lt_one hq_pos.le hq_lt1).sum_le_tsum (Finset.range l)
          (fun _ _ ↦ pow_nonneg hq_pos.le _)).trans_eq (tsum_geometric_of_lt_one hq_pos.le hq_lt1)
      rw [← Finset.mul_sum]
      calc 2 * (δ : ℝ) ^ (-s) * ∑ n ∈ Finset.range l, q ^ n
        _ ≤ 2 * (δ : ℝ) ^ (-s) * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 2 * (1 - q)⁻¹ * (δ : ℝ) ^ (-s) := by ring
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hsum1
    exact hsum1.trans (ENNReal.ofReal_le_ofReal hsum_real)
  have hone_le_rpow : (1 : ℝ) ≤ (δ : ℝ) ^ (-s) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos s)]
    exact Real.rpow_le_one hδ_pos.le hδ1.le hs0.le
  calc (Metric.coveringNumber δ (branchY d hd v E) : ℝ≥0∞)
    _ ≤ (Metric.coveringNumber δ Y_head : ℝ≥0∞) + (Metric.coveringNumber δ Y_tail : ℝ≥0∞) := by
        rw [hY_eq, ← ENat.toENNReal_add]
        exact ENat.toENNReal_mono (coveringNumber_union_le δ Y_head Y_tail)
    _ ≤ ENNReal.ofReal (2 * (1 - q)⁻¹ * (δ : ℝ) ^ (-s)) + ENNReal.ofReal 1 :=
        add_le_add hhead_cov htail_cov
    _ = ENNReal.ofReal (2 * (1 - q)⁻¹ * (δ : ℝ) ^ (-s) + 1) :=
        (ENNReal.ofReal_add (by positivity) zero_le_one).symm
    _ ≤ ENNReal.ofReal (CY * (δ : ℝ) ^ (-s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [CY]; nlinarith

private lemma upperBoxDim_fullX_le {d : ℕ} (hd : 1 ≤ d)
    (v u : ℕ → EuclideanSpace ℝ (Fin (d - 1)))
    {E : Set ℝ} (hE_sub : E ⊆ Icc 0 1)
    {s t₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE_scale : Metric.HasBoxScaling 2 ⟨s, hs0.le⟩ E)
    (hu_mem : ∀ m, u m ∈ Metric.closedBall 0 1)
    (ht₂ : 0 ≤ t₂) (hu_up : Metric.upperBoxDim (Set.range u) = ENNReal.ofReal t₂) :
    Metric.upperBoxDim (fullX d hd v u E) ≤ ENNReal.ofReal (max s t₂) := by
  have hX_bdd : Bornology.IsBounded (fullX d hd v u E) :=
    (Metric.isBounded_closedBall).subset (fullX_subset_closedBall_two hd v u hE_sub hu_mem)
  refine Metric.upperBoxDim_le_of_eventually_coveringNumber hX_bdd fun ε hε ↦ ?_
  let q : ℝ := (1 / 2 : ℝ) ^ s
  let CY : ℝ := 1 + 2 * (1 - q)⁻¹
  obtain ⟨hCY_pos, hcov_Y⟩ := coveringNumber_branchY_le hd v hE_sub hs0 hs1 hE_scale
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) s
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hu_lt : Metric.upperBoxDim (Set.range u) < ENNReal.ofReal (t₂ + ε) := by
    rw [hu_up]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨su, hsu_lt, Cu, hCu⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hu_lt
  have hsu_le : (su : ℝ) ≤ t₂ + ε := by
    rw [← ENNReal.ofReal_coe_nnreal] at hsu_lt
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hsu_lt).le
  let C_head : ℝ := 8 * CY * (1 - q)⁻¹
  let C_tail : ℝ := (Cu : ℝ) * (4 : ℝ) ^ (su : ℝ)
  let C_tot : ℝ := C_head + C_tail + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, 1, zero_lt_one, fun δ hδ0 hδ1 ↦ ?_⟩
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
  obtain ⟨k', hk'_le, hk'_lt⟩ :=
    Dynamics.exists_pow_le_and_lt_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hδ_pos hδ1
  let k : ℕ := k' + 3
  let piece : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    scaleTranslateImg ((1 / 2 : ℝ) ^ m) (coordTailEmb d hd (u m)) (branchY d hd v E)
  let X_head : Set (EuclideanSpace ℝ (Fin d)) := ⋃ m ∈ Finset.range k, piece m
  let X_tail : Set (EuclideanSpace ℝ (Fin d)) := ⋃ m ∈ {m : ℕ | k ≤ m}, piece m
  have hX_eq : fullX d hd v u E = X_head ∪ X_tail := by
    ext x; simp only [fullX, X_head, X_tail, Set.mem_iUnion, Set.mem_union, Finset.mem_range,
      Set.mem_ofPred_eq, piece]
    constructor
    · rintro ⟨m, hm⟩
      rcases lt_or_ge m k with hlt | hge
      · exact Or.inl ⟨m, hlt, hm⟩
      · exact Or.inr ⟨m, hge, hm⟩
    · rintro (⟨m, _, hm⟩ | ⟨m, _, hm⟩) <;> exact ⟨m, hm⟩
  have hpiece_cov : ∀ m ∈ Finset.range k,
      (Metric.coveringNumber δ (piece m) : ℝ≥0∞) ≤
        ENNReal.ofReal (8 * CY * (δ : ℝ) ^ (-s) * q ^ m) := by
    intro m hm
    have hm_le : m ≤ k' + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcm_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    let cm : ℝ≥0 := Real.toNNReal ((1 / 2 : ℝ) ^ m)
    have hcm_coe : (cm : ℝ) = (1 / 2 : ℝ) ^ m := Real.coe_toNNReal _ hcm_pos.le
    let r : ℝ≥0 := δ / cm
    have hr_pos : 0 < r := div_pos hδ0 (Real.toNNReal_pos.mpr hcm_pos)
    have hr_coe : (r : ℝ) = (δ : ℝ) * (2 : ℝ) ^ m := by
      calc (r : ℝ) = (δ : ℝ) / (cm : ℝ) := NNReal.coe_div δ cm
        _ = (δ : ℝ) * (2 : ℝ) ^ m := by rw [hcm_coe, one_div, inv_pow, div_inv_eq_mul]
    have hr_pos_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
    have hcov_r : Metric.coveringNumber δ (piece m) ≤ Metric.coveringNumber r (branchY d hd v E) :=
      coveringNumber_scaleTranslateImg_le hcm_pos (coordTailEmb d hd (u m)) (branchY d hd v E) δ
    have hr_lt_four : (r : ℝ) < 4 := by
      rw [hr_coe]
      calc (δ : ℝ) * (2 : ℝ) ^ m
        _ ≤ (δ : ℝ) * (2 : ℝ) ^ (k' + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm_le) hδ_pos.le
        _ < (1 / 2 : ℝ) ^ k' * (2 : ℝ) ^ (k' + 2) :=
            mul_lt_mul_of_pos_right hk'_lt (by positivity)
        _ = 4 := by rw [one_div, inv_pow, pow_add]; field_simp; norm_num
    have hcov_Y_r : (Metric.coveringNumber r (branchY d hd v E) : ℝ≥0∞) ≤
        ENNReal.ofReal (8 * CY * (r : ℝ) ^ (-s)) := by
      rcases lt_or_ge (r : ℝ) 1 with hr1 | hr1
      · refine (hcov_Y r hr_pos hr1).trans (ENNReal.ofReal_le_ofReal ?_)
        have hCYr : 0 ≤ CY * (r : ℝ) ^ (-s) := by positivity
        linarith
      · have hhalf_le : (1 / 2 : ℝ≥0) ≤ r := by
          rw [← NNReal.coe_le_coe]; norm_num; linarith
        have hcov_half := ENat.toENNReal_mono
          (Metric.coveringNumber_anti (A := branchY d hd v E) hhalf_le)
        have hY_half := hcov_Y (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
        have h2s : (1 / 2 : ℝ) ^ (-s) ≤ 2 := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg]
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        have h4s : (1 : ℝ) ≤ 4 * (r : ℝ) ^ (-s) := by
          have hr_s : (r : ℝ) ^ s ≤ (4 : ℝ) ^ s :=
            Real.rpow_le_rpow hr_pos_real.le hr_lt_four.le hs0.le
          have h4_s : (4 : ℝ) ^ s ≤ 4 := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
          have hinv : (4 : ℝ)⁻¹ ≤ (r : ℝ) ^ (-s) := by
            rw [Real.rpow_neg hr_pos_real.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos_real s) (hr_s.trans h4_s)
          linarith
        refine (hcov_half.trans hY_half).trans (ENNReal.ofReal_le_ofReal ?_)
        calc CY * ((1 / 2 : ℝ≥0) : ℝ) ^ (-s)
          _ ≤ CY * 2 := by
              push_cast; exact mul_le_mul_of_nonneg_left h2s hCY_pos.le
          _ = 2 * CY * 1 := by ring
          _ ≤ 2 * CY * (4 * (r : ℝ) ^ (-s)) :=
              mul_le_mul_of_nonneg_left h4s (by positivity)
          _ = 8 * CY * (r : ℝ) ^ (-s) := by ring
    have hrpow_eq : (r : ℝ) ^ (-s) = (δ : ℝ) ^ (-s) * q ^ m := by
      rw [hr_coe, Real.mul_rpow hδ_pos.le (by positivity),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast q m,
        show q = (2 : ℝ) ^ (-s) by
          dsimp [q]; rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul],
        ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    exact (ENat.toENNReal_mono hcov_r).trans (hcov_Y_r.trans_eq (by rw [hrpow_eq]; ring_nf))
  have hhead_cov : (Metric.coveringNumber δ X_head : ℝ≥0∞) ≤
      ENNReal.ofReal (C_head * (δ : ℝ) ^ (-s)) := by
    have hsum1 : (Metric.coveringNumber δ X_head : ℝ≥0∞) ≤
        ∑ m ∈ Finset.range k, ENNReal.ofReal (8 * CY * (δ : ℝ) ^ (-s) * q ^ m) :=
      (coveringNumber_biUnion_finset_toENNReal_le δ (Finset.range k) piece).trans
        (Finset.sum_le_sum hpiece_cov)
    have hsum_real : ∑ m ∈ Finset.range k, 8 * CY * (δ : ℝ) ^ (-s) * q ^ m ≤
        C_head * (δ : ℝ) ^ (-s) := by
      have hgeo : ∑ m ∈ Finset.range k, q ^ m ≤ (1 - q)⁻¹ :=
        ((summable_geometric_of_lt_one hq_pos.le hq_lt1).sum_le_tsum (Finset.range k)
          (fun _ _ ↦ pow_nonneg hq_pos.le _)).trans_eq (tsum_geometric_of_lt_one hq_pos.le hq_lt1)
      rw [← Finset.mul_sum]
      calc 8 * CY * (δ : ℝ) ^ (-s) * ∑ m ∈ Finset.range k, q ^ m
        _ ≤ 8 * CY * (δ : ℝ) ^ (-s) * (1 - q)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = C_head * (δ : ℝ) ^ (-s) := by dsimp [C_head]; ring
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hsum1
    exact hsum1.trans (ENNReal.ofReal_le_ofReal hsum_real)
  have htail_cov : (Metric.coveringNumber δ X_tail : ℝ≥0∞) ≤
      ENNReal.ofReal (C_tail * (δ : ℝ) ^ (-(t₂ + ε))) := by
    let δ4 : ℝ≥0 := δ / 4
    have hδ4_pos : 0 < δ4 := div_pos hδ0 (by norm_num)
    have hδ4_le1 : δ4 ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
      linarith [show (δ : ℝ) < 1 from hδ1]
    have hU_tb : TotallyBounded (coordTailEmb d hd '' Set.range u) := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded.subset ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, (coordTailEmb d hd).norm_map]
      simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem m
    have hcov_ne : Metric.coveringNumber δ4 (coordTailEmb d hd '' Set.range u) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hδ4_pos hU_tb)
    obtain ⟨D, _, _, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
    have hD_ext : Metric.IsCover (δ / 2) X_tail D := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm_ge, hx_piece⟩
      rcases mem_scaleTranslateImg_iff.mp hx_piece with ⟨y, hy, rfl⟩
      have hy_norm : ‖y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          branchY_subset_closedBall_one hd v hE_sub hy
      have hcm_le : (1 / 2 : ℝ) ^ m ≤ (δ : ℝ) / 4 := by
        calc (1 / 2 : ℝ) ^ m
          _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) := by
              dsimp [k]; rw [show k' + 3 = (k' + 1) + 2 by omega, pow_add]; norm_num; ring
          _ ≤ (1 / 4 : ℝ) * (δ : ℝ) := mul_le_mul_of_nonneg_left hk'_le (by norm_num)
          _ = (δ : ℝ) / 4 := by ring
      have hu_cov := hD_cov (Set.mem_image_of_mem _ (Set.mem_range_self m))
      rcases Set.mem_iUnion₂.mp hu_cov with ⟨d₀, hd₀, hd₀_dist⟩
      rw [Metric.mem_closedBall] at hd₀_dist
      refine Set.mem_iUnion₂.mpr ⟨d₀, hd₀, Metric.mem_closedBall.mpr ?_⟩
      have hdist_u : dist ((1 / 2 : ℝ) ^ m • y + coordTailEmb d hd (u m))
          (coordTailEmb d hd (u m)) ≤ (δ : ℝ) / 4 := by
        rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (by norm_num) m)]
        calc (1 / 2 : ℝ) ^ m * ‖y‖ ≤ (1 / 2 : ℝ) ^ m * 1 :=
              mul_le_mul_of_nonneg_left hy_norm (pow_nonneg (by norm_num) m)
          _ = (1 / 2 : ℝ) ^ m := mul_one _
          _ ≤ (δ : ℝ) / 4 := hcm_le
      have hδ4_coe : (δ4 : ℝ) = (δ : ℝ) / 4 := by simp [δ4]
      have h2_coe : ((δ / 2 : ℝ≥0) : ℝ) = (δ : ℝ) / 2 := by simp
      rw [hδ4_coe] at hd₀_dist
      rw [h2_coe]
      exact (dist_triangle _ (coordTailEmb d hd (u m)) d₀).trans (by linarith)
    have hcov_ext : Metric.coveringNumber δ X_tail ≤
        Metric.coveringNumber δ4 (Set.range u) := by
      have h2eq : 2 * (δ / 2) = δ := mul_div_cancel₀ δ two_ne_zero
      calc Metric.coveringNumber δ X_tail
        _ = Metric.coveringNumber (2 * (δ / 2)) X_tail := by rw [h2eq]
        _ ≤ Metric.externalCoveringNumber (δ / 2) X_tail :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber (δ / 2) X_tail
        _ ≤ D.encard := hD_ext.externalCoveringNumber_le_encard
        _ = Metric.coveringNumber δ4 (coordTailEmb d hd '' Set.range u) := hD_card
        _ = Metric.coveringNumber δ4 (Set.range u) :=
            (coordTailEmb d hd).isometry.coveringNumber_image
    have hbox := (Metric.hasBoxScaling_iff.mp hCu).2 hδ4_pos hδ4_le1
    rw [← ENNReal.ofReal_coe_nnreal] at hbox
    refine (ENat.toENNReal_mono hcov_ext).trans (hbox.trans (ENNReal.ofReal_le_ofReal ?_))
    have hpow_eq : ((Cu * δ4⁻¹ ^ (su : ℝ) : ℝ≥0) : ℝ) = C_tail * (δ : ℝ) ^ (-(su : ℝ)) := by
      have hδ4_coe : (δ4 : ℝ) = (δ : ℝ) / 4 := by simp [δ4]
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hδ4_coe, div_eq_mul_inv, mul_inv,
        inv_inv, Real.mul_rpow (inv_nonneg.mpr hδ_pos.le) zero_le_four,
        Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
      dsimp [C_tail]; ring
    rw [hpow_eq]
    have hrpow_mono : (δ : ℝ) ^ (-(su : ℝ)) ≤ (δ : ℝ) ^ (-(t₂ + ε)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1.le (by linarith)
    exact mul_le_mul_of_nonneg_left hrpow_mono (by positivity)
  have hrpow_s : (δ : ℝ) ^ (-s) ≤ (δ : ℝ) ^ (-(max s t₂ + ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1.le (by linarith [le_max_left s t₂])
  have hrpow_t : (δ : ℝ) ^ (-(t₂ + ε)) ≤ (δ : ℝ) ^ (-(max s t₂ + ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1.le (by linarith [le_max_right s t₂])
  calc (Metric.coveringNumber δ (fullX d hd v u E) : ℝ≥0∞)
    _ ≤ (Metric.coveringNumber δ X_head : ℝ≥0∞) + (Metric.coveringNumber δ X_tail : ℝ≥0∞) := by
        rw [hX_eq, ← ENat.toENNReal_add]
        exact ENat.toENNReal_mono (coveringNumber_union_le δ X_head X_tail)
    _ ≤ ENNReal.ofReal (C_head * (δ : ℝ) ^ (-s)) +
          ENNReal.ofReal (C_tail * (δ : ℝ) ^ (-(t₂ + ε))) := add_le_add hhead_cov htail_cov
    _ = ENNReal.ofReal (C_head * (δ : ℝ) ^ (-s) + C_tail * (δ : ℝ) ^ (-(t₂ + ε))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (C_tot * (δ : ℝ) ^ (-(max s t₂ + ε))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : C_head * (δ : ℝ) ^ (-s) ≤ C_head * (δ : ℝ) ^ (-(max s t₂ + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_s (by positivity)
        have h2 : C_tail * (δ : ℝ) ^ (-(t₂ + ε)) ≤ C_tail * (δ : ℝ) ^ (-(max s t₂ + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_t (by positivity)
        have h3 : (0 : ℝ) ≤ (δ : ℝ) ^ (-(max s t₂ + ε)) := Real.rpow_nonneg hδ_pos.le _
        dsimp [C_tot]; nlinarith

end Helpers

/-- Sharpness construction for box-dimension Furstenberg sets: for every
`d ≥ 2`, `s ∈ [0, 1]`, and `t ∈ [0, 2(d - 1)]`, there exist a bounded set `X ⊆ ℝ^d` and a
nonempty line family `Lset ⊆ AffineGrassmannian d 1` such that `X` has exact lower and upper box
dimensions `max s (t + 1 - d)`, `Lset` has exact lower and upper box dimensions `t`, and every
line `L ∈ Lset` intersects `X` in a nonempty set of Hausdorff dimension at least `s`. -/
theorem exists_bounded_set_boxDim_eq_max {d : ℕ} (hd : 2 ≤ d) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht_le : t ≤ 2 * (d - 1 : ℝ)) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin d))) (Lset : Set (AffineGrassmannian d 1)),
      Bornology.IsBounded X ∧
      Lset.Nonempty ∧
      Metric.lowerBoxDim X = ENNReal.ofReal (max s (t + 1 - (d : ℝ))) ∧
      Metric.upperBoxDim X = ENNReal.ofReal (max s (t + 1 - (d : ℝ))) ∧
      Metric.lowerBoxDim Lset = ENNReal.ofReal t ∧
      Metric.upperBoxDim Lset = ENNReal.ofReal t ∧
      ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
        ENNReal.ofReal s ≤ _root_.dimH ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  let t₁ : ℝ := min t ((d : ℝ) - 1)
  let t₂ : ℝ := max 0 (t - ((d : ℝ) - 1))
  have ht₁_nonneg : 0 ≤ t₁ := le_min ht0 (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
  have ht₁_le : t₁ ≤ ((d - 1 : ℕ) : ℝ) := by rw [hd_cast]; exact min_le_right _ _
  have ht₂_nonneg : 0 ≤ t₂ := le_max_left _ _
  have ht₂_le : t₂ ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [hd_cast]
    exact max_le (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) (by linarith)
  have ht_sum : t₁ + t₂ = t := by
    dsimp [t₁, t₂]
    rcases le_total t ((d : ℝ) - 1) with hle | hge
    · rw [min_eq_left hle, max_eq_left (by linarith), add_zero]
    · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
  have hmax_eq : max s t₂ = max s (t + 1 - (d : ℝ)) := by
    dsimp [t₂]
    rw [show t - ((d : ℝ) - 1) = t + 1 - (d : ℝ) by ring]
    rcases le_total (t + 1 - (d : ℝ)) 0 with hle | hge
    · rw [max_eq_left hle, max_eq_left hs0, max_eq_left (hle.trans hs0)]
    · rw [max_eq_right hge]
  obtain ⟨v, hv_mem, hv_lo, hv_up⟩ := exists_seq_subset_closedBall_boxDim_eq
    (d - 1) hd1 ht₁_nonneg ht₁_le (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨u, hu_mem, hu_lo, hu_up⟩ :=
    exists_seq_subset_closedBall_boxDim_eq (d - 1) hd1 ht₂_nonneg ht₂_le zero_lt_one
  let Lset : Set (AffineGrassmannian d 1) :=
    (fun p : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) ↦
      graphAffineLine d (by omega) p.1 p.2) '' (Set.range v ×ˢ Set.range u)
  obtain ⟨hL_ne, hL_lo, hL_up⟩ :=
    graphAffineLine_boxDim_eq d hd (Set.range_nonempty v) (Set.range_nonempty u)
      (Set.range_subset_iff.mpr hv_mem) (Set.range_subset_iff.mpr hu_mem)
      ht₁_nonneg ht₂_nonneg hv_lo hv_up hu_lo hu_up
  rw [ht_sum] at hL_lo hL_up
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · let X : Set (EuclideanSpace ℝ (Fin d)) := coordTailEmb d (by omega) '' Set.range u
    have hX_bdd : Bornology.IsBounded X :=
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).subset (by
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, (coordTailEmb d (by omega)).norm_map]
        simpa [Metric.mem_closedBall, dist_zero_right] using hu_mem m)
    have ht₂_max : t₂ = max 0 (t + 1 - (d : ℝ)) := (max_eq_right ht₂_nonneg).symm.trans hmax_eq
    have hX_lo : Metric.lowerBoxDim X = ENNReal.ofReal (max 0 (t + 1 - (d : ℝ))) := by
      dsimp [X]
      rw [(coordTailEmb d (by omega)).isometry.biLipschitzOnWith.lowerBoxDim_image, hu_lo, ht₂_max]
    have hX_up : Metric.upperBoxDim X = ENNReal.ofReal (max 0 (t + 1 - (d : ℝ))) := by
      dsimp [X]
      rw [(coordTailEmb d (by omega)).isometry.biLipschitzOnWith.upperBoxDim_image, hu_up, ht₂_max]
    refine ⟨X, Lset, hX_bdd, hL_ne, hX_lo, hX_up, hL_lo, hL_up, fun L hL ↦ ?_⟩
    rcases hL with ⟨⟨v₀, w₀⟩, ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩
    refine ⟨⟨coordTailEmb d (by omega) (u m), ?_, Set.mem_image_of_mem _ (Set.mem_range_self m)⟩,
      by simp⟩
    exact AffineGrassmannian.point_mem_mkOfDirectionPoint _ _ _
  · obtain ⟨E, _, hE_ne, hE_sub, hE_dim, hE_scale⟩ :=
      Metric.exists_compact_subset_Icc_dimH_and_hasBoxScaling hs_pos hs1
    let X : Set (EuclideanSpace ℝ (Fin d)) := fullX d (by omega) v u E
    have hX_bdd : Bornology.IsBounded X :=
      Metric.isBounded_closedBall.subset (fullX_subset_closedBall_two (by omega) v u hE_sub hu_mem)
    have hinter : ∀ L ∈ Lset, ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X).Nonempty ∧
        ENNReal.ofReal s ≤ _root_.dimH ((L : Set (EuclideanSpace ℝ (Fin d))) ∩ X) := by
      rintro L ⟨⟨v₀, w₀⟩, ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩
      exact line_inter_fullX_dimH_ge (by omega) v u hE_ne hE_dim n m
    have hX_lo_ge : ENNReal.ofReal (max s (t + 1 - (d : ℝ))) ≤ Metric.lowerBoxDim X :=
      lowerBoxDim_ge_max_of_line_cover hd hX_bdd hL_ne hL_lo fun L hL ↦
        ⟨(hinter L hL).1, (hinter L hL).2.trans (Metric.dimH_le_lowerBoxDim _)⟩
    have hX_up_le : Metric.upperBoxDim X ≤ ENNReal.ofReal (max s (t + 1 - (d : ℝ))) :=
      hmax_eq ▸ upperBoxDim_fullX_le (by omega) v u hE_sub hs_pos hs1 hE_scale hu_mem
        ht₂_nonneg hu_up
    have hmid : Metric.lowerBoxDim X ≤ Metric.upperBoxDim X := Metric.lowerBoxDim_le_upperBoxDim X
    refine ⟨X, Lset, hX_bdd, hL_ne,
      le_antisymm (hmid.trans hX_up_le) hX_lo_ge,
      le_antisymm hX_up_le (hX_lo_ge.trans hmid),
      hL_lo, hL_up, hinter⟩

end

end Papers.arxiv_2409_03678
