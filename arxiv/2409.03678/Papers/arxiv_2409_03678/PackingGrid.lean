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

public import Papers.arxiv_2409_03678.Defs

/-!
# Covering Estimates and Separated Euclidean Grids (`arXiv:2409.03678v1`, Section 5)

Provides quantitative covering-number estimates on finite unions, Cartesian products, and
closed-ball neighborhoods in metric and Euclidean spaces, together with explicit separated grid
finsets `gridFinset`, collapsed rational-combination cardinality bounds
`gridFinset_add_rat_smul_card_le`, and canonical unit line directions `lineUnitDir` for the
Section 5 Cantor-tree construction of Jonathan M. Fraser, *On variants of the Furstenberg set
problem* (`arXiv:2409.03678v1`).

## Main declarations

- `Papers.arxiv_2409_03678.euclidBallCovConst`: dimension-dependent Euclidean ball covering
  constant `(2 * √m + 1) ^ m`.
- `Papers.arxiv_2409_03678.coveringNumber_closedBall_euclideanSpace_real_ne_top`,
  `Papers.arxiv_2409_03678.coveringNumber_closedBall_real_ne_top`,
  `Papers.arxiv_2409_03678.coveringNumber_biUnion_finset_toReal_le`,
  `Papers.arxiv_2409_03678.coveringNumber_le_one_of_ediam_le_toReal`,
  `Papers.arxiv_2409_03678.coveringNumber_prod_le`,
  `Papers.arxiv_2409_03678.coveringNumber_euclidean_closedBall_nhds_le`,
  `Papers.arxiv_2409_03678.coveringNumber_finset_card_le`,
  `Papers.arxiv_2409_03678.coveringNumber_biUnion_closedBall_le_of_four_mul_le`:
  covering-number finiteness and upper bounds.
- `Papers.arxiv_2409_03678.gridFinset`, `Papers.arxiv_2409_03678.gridFinset_spec`,
  `Papers.arxiv_2409_03678.gridFinset_add_rat_smul_card_le`: separated coordinate grids in
  `EuclideanSpace ℝ (Fin m)` and collapsed sumset cardinality bounds.
- `Papers.arxiv_2409_03678.lineUnitDir`, `norm_lineUnitDir`, `lineUnitDir_mem`,
  `mem_line_iff_exists_smul_lineUnitDir`, `abs_inner_lineUnitDir_le_norm`: canonical unit
  direction vector along `L' : AffineGrassmannian d 1`.

## Source correspondence

- `main.tex`: Section 5 covering and grid discretization
  estimates supporting Option (A) and Option (B) in Theorem 1.4.

## Formalization notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2409_03678

open EuclideanGeometry

noncomputable section

section CoveringHelpers

/-- Dimension-dependent Euclidean ball covering constant `(2 * √m + 1) ^ m`. -/
def euclidBallCovConst (m : ℕ) : ℝ :=
  (2 * Real.sqrt m + 1) ^ m

/-- Unfolding formula for `euclidBallCovConst`. -/
theorem euclidBallCovConst_eq (m : ℕ) :
    euclidBallCovConst m = (2 * Real.sqrt m + 1) ^ m := by
  unfold euclidBallCovConst; rfl

/-- `euclidBallCovConst m` is at least `1`. -/
theorem one_le_euclidBallCovConst (m : ℕ) : 1 ≤ euclidBallCovConst m := by
  rw [euclidBallCovConst_eq]
  exact one_le_pow₀ (by linarith [Real.sqrt_nonneg (m : ℝ)])

/-- Quantitative finiteness and upper bound for covering a closed ball in `ℝ^m` when `0 < r ≤ R`.
-/
theorem coveringNumber_closedBall_euclideanSpace_real_ne_top (m : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Metric.coveringNumber (Real.toNNReal r) (Metric.closedBall x₀ R) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal r) (Metric.closedBall x₀ R)).toNat : ℝ) ≤
        euclidBallCovConst m * (R / r) ^ m := by
  have hr_nn : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr
  have hle : Real.toNNReal r ≤ Real.toNNReal R := Real.toNNReal_le_toNNReal hrR
  have hcov := coveringNumber_closedBall_euclideanSpace_le m x₀ hr_nn hle
  rw [Real.coe_toNNReal R (hr.le.trans hrR)] at hcov
  have hcov_ne : Metric.coveringNumber (Real.toNNReal r) (Metric.closedBall x₀ R) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top] at hcov
    exact ENNReal.coe_ne_top (top_le_iff.mp hcov)
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hcov_ne
  rw [← hN, ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at hcov
  push_cast at hcov
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg m), Real.coe_toNNReal R (hr.le.trans hrR),
    Real.coe_toNNReal r hr.le, Real.rpow_natCast] at hcov
  exact ⟨hcov_ne, by rw [← hN, ENat.toNat_natCast, euclidBallCovConst_eq]; exact hcov⟩

/-- Quantitative finiteness and upper bound for covering a closed interval in `ℝ` when `0 < r ≤ R`.
-/
theorem coveringNumber_closedBall_real_ne_top (c : ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    Metric.coveringNumber (Real.toNNReal r) (Metric.closedBall c R) ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal r) (Metric.closedBall c R)).toNat : ℝ) ≤
        3 * (R / r) := by
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have he_iso : Isometry e := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [e, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have he_img : e '' Metric.closedBall c R = Metric.closedBall (e c) R := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, he_iso.dist_eq]
      exact Metric.mem_closedBall.mp ht
    · intro hy
      have hy_eq : e (y 0) = y := by ext i; fin_cases i; rfl
      refine ⟨y 0, Metric.mem_closedBall.mpr ?_, hy_eq⟩
      rw [Metric.mem_closedBall, ← hy_eq, he_iso.dist_eq] at hy
      exact hy
  rw [← he_iso.coveringNumber_image, he_img]
  obtain ⟨hne, hle⟩ := coveringNumber_closedBall_euclideanSpace_real_ne_top 1 (e c) hr hrR
  refine ⟨hne, hle.trans_eq ?_⟩
  rw [euclidBallCovConst_eq]
  norm_num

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

/-- Subadditivity of finite covering numbers over a `Finset` union in `ℝ`. -/
theorem coveringNumber_biUnion_finset_toReal_le {X ι : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (F : Finset ι) (S : ι → Set X)
    (hfin : ∀ i ∈ F, Metric.coveringNumber ε (S i) ≠ ⊤) :
    Metric.coveringNumber ε (⋃ i ∈ F, S i) ≠ ⊤ ∧
      ((Metric.coveringNumber ε (⋃ i ∈ F, S i)).toNat : ℝ) ≤
        ∑ i ∈ F, ((Metric.coveringNumber ε (S i)).toNat : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    obtain ⟨hF_ne, hF_le⟩ := ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have ha_ne : Metric.coveringNumber ε (S a) ≠ ⊤ := hfin a (Finset.mem_insert_self a F)
    obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp ha_ne
    obtain ⟨nF, hnF⟩ := ENat.ne_top_iff_exists.mp hF_ne
    have hcov : Metric.coveringNumber ε (⋃ i ∈ insert a F, S i) ≤ ((na + nF : ℕ) : ℕ∞) := by
      rw [Finset.set_biUnion_insert]
      refine (coveringNumber_union_le ε _ _).trans_eq ?_
      rw [← hna, ← hnF, Nat.cast_add]
    have hne : Metric.coveringNumber ε (⋃ i ∈ insert a F, S i) ≠ ⊤ :=
      (hcov.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨nU, hnU⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hnU] at hcov
    have hnU_le : nU ≤ na + nF := Nat.cast_le.mp hcov
    refine ⟨hne, ?_⟩
    rw [Finset.sum_insert ha]
    have hna_to : (Metric.coveringNumber ε (S a)).toNat = na := by
      rw [← hna, ENat.toNat_natCast]
    have hnF_to : (Metric.coveringNumber ε (⋃ i ∈ F, S i)).toNat = nF := by
      rw [← hnF, ENat.toNat_natCast]
    have hnU_to : (Metric.coveringNumber ε (⋃ i ∈ insert a F, S i)).toNat = nU := by
      rw [← hnU, ENat.toNat_natCast]
    rw [hnU_to, hna_to]
    have hle_real : (nU : ℝ) ≤ (na : ℝ) + (nF : ℝ) := by exact_mod_cast hnU_le
    linarith [hnF_to ▸ hF_le]

/-- Finiteness and `≤ 1` bound for the covering number when `Metric.ediam A ≤ ε`. -/
theorem coveringNumber_le_one_of_ediam_le_toReal {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) {A : Set X} (h : Metric.ediam A ≤ ε) :
    Metric.coveringNumber ε A ≠ ⊤ ∧ ((Metric.coveringNumber ε A).toNat : ℝ) ≤ 1 := by
  have hle := Metric.coveringNumber_le_one_of_ediam_le h
  have hne : Metric.coveringNumber ε A ≠ ⊤ := (hle.trans_lt (by simp)).ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨hne, ?_⟩
  rw [← hn] at hle ⊢
  simp only [ENat.toNat_natCast]
  exact_mod_cast (show n ≤ 1 by exact_mod_cast hle)

/-- Multiplicative covering-number upper bound on a Cartesian product `A ×ˢ B`. -/
theorem coveringNumber_prod_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ≥0) (A : Set X) (B : Set Y)
    (hA : Metric.coveringNumber ε A ≠ ⊤) (hB : Metric.coveringNumber ε B ≠ ⊤) :
    Metric.coveringNumber ε (A ×ˢ B) ≠ ⊤ ∧
      ((Metric.coveringNumber ε (A ×ˢ B)).toNat : ℝ) ≤
        ((Metric.coveringNumber ε A).toNat : ℝ) * ((Metric.coveringNumber ε B).toNat : ℝ) := by
  obtain ⟨D₁, hD₁A, _, hD₁_cov, hD₁_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA
  obtain ⟨D₂, hD₂B, _, hD₂_cov, hD₂_card⟩ := Metric.exists_set_encard_eq_coveringNumber hB
  have hcov : Metric.IsCover ε (A ×ˢ B) (D₁ ×ˢ D₂) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD₁_cov hD₂_cov ⊢
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases mem_iUnion₂.mp (hD₁_cov hx) with ⟨d₁, hd₁, hxd₁⟩
    rcases mem_iUnion₂.mp (hD₂_cov hy) with ⟨d₂, hd₂, hyd₂⟩
    refine mem_iUnion₂.mpr ⟨(d₁, d₂), ⟨hd₁, hd₂⟩, ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_closedBall.mp hxd₁) (Metric.mem_closedBall.mp hyd₂)
  have hcard_le : Metric.coveringNumber ε (A ×ˢ B) ≤
      Metric.coveringNumber ε A * Metric.coveringNumber ε B := by
    calc Metric.coveringNumber ε (A ×ˢ B)
      _ ≤ (D₁ ×ˢ D₂).encard := hcov.coveringNumber_le_encard (Set.prod_mono hD₁A hD₂B)
      _ = D₁.encard * D₂.encard := Set.encard_prod
      _ = Metric.coveringNumber ε A * Metric.coveringNumber ε B := by rw [hD₁_card, hD₂_card]
  obtain ⟨nA, hnA⟩ := ENat.ne_top_iff_exists.mp hA
  obtain ⟨nB, hnB⟩ := ENat.ne_top_iff_exists.mp hB
  rw [← hnA, ← hnB, ← Nat.cast_mul] at hcard_le
  have hne : Metric.coveringNumber ε (A ×ˢ B) ≠ ⊤ :=
    (hcard_le.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨nP, hnP⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hnP] at hcard_le
  have hle : nP ≤ nA * nB := Nat.cast_le.mp hcard_le
  refine ⟨hne, ?_⟩
  rw [← hnP, ← hnA, ← hnB]
  simp only [ENat.toNat_natCast]
  exact_mod_cast hle

/-- Covering-number bound for a subset `B` of the `R`-neighborhood of `M` in `ℝ^d` in terms of
`coveringNumber (δ / 2) M`. -/
theorem coveringNumber_euclidean_closedBall_nhds_le {d : ℕ}
    (B M : Set (EuclideanSpace ℝ (Fin d))) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hsub : B ⊆ ⋃ y ∈ M, Metric.closedBall y R)
    (hM_fin : Metric.coveringNumber (Real.toNNReal (δ / 2)) M ≠ ⊤) :
    Metric.coveringNumber (Real.toNNReal δ) B ≠ ⊤ ∧
      ((Metric.coveringNumber (Real.toNNReal δ) B).toNat : ℝ) ≤
        euclidBallCovConst d * ((δ / 2 + R) / (δ / 2)) ^ d *
          ((Metric.coveringNumber (Real.toNNReal (δ / 2)) M).toNat : ℝ) := by
  classical
  let δ2 : ℝ≥0 := Real.toNNReal (δ / 2)
  have hδ2_coe : (δ2 : ℝ) = δ / 2 := Real.coe_toNNReal _ (half_pos hδ).le
  have hδ_coe : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  obtain ⟨D, _, hD_fin, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hM_fin
  let DF : Finset (EuclideanSpace ℝ (Fin d)) := hD_fin.toFinset
  have hDF_coe : (DF : Set (EuclideanSpace ℝ (Fin d))) = D := hD_fin.coe_toFinset
  have hB_sub_D : B ⊆ ⋃ c ∈ DF, Metric.closedBall c (δ / 2 + R) := by
    intro z hz
    rcases mem_iUnion₂.mp (hsub hz) with ⟨y, hyM, hzy⟩
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov
    rcases mem_iUnion₂.mp (hD_cov hyM) with ⟨c, hcD, hyc⟩
    rw [Metric.mem_closedBall] at hzy hyc
    rw [hδ2_coe] at hyc
    rw [← hDF_coe] at hcD
    refine mem_iUnion₂.mpr ⟨c, Finset.mem_coe.mp hcD, Metric.mem_closedBall.mpr ?_⟩
    exact (dist_triangle z y c).trans (by linarith)
  have hball_fin : ∀ c ∈ DF,
      Metric.coveringNumber δ2 (Metric.closedBall c (δ / 2 + R)) ≠ ⊤ := fun c _ ↦
    (coveringNumber_closedBall_euclideanSpace_real_ne_top d c (half_pos hδ) (by linarith)).1
  obtain ⟨hU_ne, hU_le⟩ := coveringNumber_biUnion_finset_toReal_le δ2 DF
    (fun c ↦ Metric.closedBall c (δ / 2 + R)) hball_fin
  obtain ⟨DU, _, _, hDU_cov, hDU_card⟩ := Metric.exists_set_encard_eq_coveringNumber hU_ne
  have hB_cov : Metric.IsCover δ2 B DU := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hDU_cov ⊢
    exact hB_sub_D.trans hDU_cov
  have h2eq : 2 * δ2 = Real.toNNReal δ := by
    ext; rw [NNReal.coe_mul, NNReal.coe_ofNat, hδ2_coe, hδ_coe]; ring
  have hcovB_le : Metric.coveringNumber (Real.toNNReal δ) B ≤
      Metric.coveringNumber δ2 (⋃ c ∈ DF, Metric.closedBall c (δ / 2 + R)) := by
    calc Metric.coveringNumber (Real.toNNReal δ) B
      _ = Metric.coveringNumber (2 * δ2) B := by rw [h2eq]
      _ ≤ Metric.externalCoveringNumber δ2 B :=
          Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ DU.encard := hB_cov.externalCoveringNumber_le_encard
      _ = Metric.coveringNumber δ2 (⋃ c ∈ DF, Metric.closedBall c (δ / 2 + R)) := hDU_card
  have hB_ne : Metric.coveringNumber (Real.toNNReal δ) B ≠ ⊤ :=
    (lt_of_le_of_lt hcovB_le hU_ne.lt_top).ne
  obtain ⟨nB, hnB⟩ := ENat.ne_top_iff_exists.mp hB_ne
  obtain ⟨nU, hnU⟩ := ENat.ne_top_iff_exists.mp hU_ne
  obtain ⟨nM, hnM⟩ := ENat.ne_top_iff_exists.mp hM_fin
  rw [← hnB, ← hnU] at hcovB_le
  have hnB_le : (nB : ℝ) ≤ nU := by exact_mod_cast Nat.cast_le.mp hcovB_le
  have hball_bd : ∀ c ∈ DF,
      ((Metric.coveringNumber δ2 (Metric.closedBall c (δ / 2 + R))).toNat : ℝ) ≤
        euclidBallCovConst d * ((δ / 2 + R) / (δ / 2)) ^ d := fun c _ ↦
    (coveringNumber_closedBall_euclideanSpace_real_ne_top d c (half_pos hδ) (by linarith)).2
  have hDF_card : (DF.card : ℝ) = nM := by
    have henc : (DF.card : ℕ∞) = (nM : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard DF, hDF_coe, hD_card, ← hnM]
    exact_mod_cast Nat.cast_injective henc
  refine ⟨hB_ne, ?_⟩
  rw [← hnB, ← hnM, ENat.toNat_natCast, ENat.toNat_natCast]
  calc (nB : ℝ)
    _ ≤ nU := hnB_le
    _ = ((Metric.coveringNumber δ2 (⋃ c ∈ DF, Metric.closedBall c (δ / 2 + R))).toNat : ℝ) := by
        rw [← hnU, ENat.toNat_natCast]
    _ ≤ ∑ c ∈ DF, ((Metric.coveringNumber δ2 (Metric.closedBall c (δ / 2 + R))).toNat : ℝ) :=
        hU_le
    _ ≤ ∑ _c ∈ DF, euclidBallCovConst d * ((δ / 2 + R) / (δ / 2)) ^ d :=
        Finset.sum_le_sum hball_bd
    _ = (DF.card : ℝ) * (euclidBallCovConst d * ((δ / 2 + R) / (δ / 2)) ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = euclidBallCovConst d * ((δ / 2 + R) / (δ / 2)) ^ d * (nM : ℝ) := by
        rw [hDF_card]; ring

/-- Every finite set `F` has finite covering number bounded above by `F.card`. -/
theorem coveringNumber_finset_card_le {X : Type*} [PseudoMetricSpace X]
    (ε : ℝ≥0) (F : Finset X) :
    Metric.coveringNumber ε (F : Set X) ≠ ⊤ ∧
      ((Metric.coveringNumber ε (F : Set X)).toNat : ℝ) ≤ (F.card : ℝ) := by
  have hcov : Metric.coveringNumber ε (F : Set X) ≤ (F.card : ℕ∞) := by
    have h1 : Metric.IsCover ε (F : Set X) (F : Set X) :=
      Metric.isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦
        mem_iUnion₂.mpr ⟨x, hx, Metric.mem_closedBall_self ε.coe_nonneg⟩
    exact (h1.coveringNumber_le_encard Subset.rfl).trans_eq (Set.encard_coe_eq_coe_finsetCard F)
  have hne : Metric.coveringNumber ε (F : Set X) ≠ ⊤ :=
    (hcov.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨hne, ?_⟩
  rw [← hn] at hcov ⊢
  simp only [ENat.toNat_natCast]
  exact_mod_cast Nat.cast_le.mp hcov

/-- Coarse-scale covering reduction: if `B` lies in the `R`-neighborhood of `M` with `4 * R ≤ δ`,
then `coveringNumber δ B ≤ coveringNumber (δ / 4) M`. -/
theorem coveringNumber_biUnion_closedBall_le_of_four_mul_le {X : Type*} [PseudoMetricSpace X]
    {B M : Set X} {R δ : ℝ} (hδ : 0 < δ) (h4R : 4 * R ≤ δ)
    (hsub : B ⊆ ⋃ y ∈ M, Metric.closedBall y R)
    (hM_fin : Metric.coveringNumber (Real.toNNReal (δ / 4)) M ≠ ⊤) :
    Metric.coveringNumber (Real.toNNReal δ) B ≤
      Metric.coveringNumber (Real.toNNReal (δ / 4)) M := by
  let δ2 : ℝ≥0 := Real.toNNReal (δ / 2)
  let δ4 : ℝ≥0 := Real.toNNReal (δ / 4)
  have hδ2_coe : (δ2 : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hδ4_coe : (δ4 : ℝ) = δ / 4 := Real.coe_toNNReal _ (by positivity)
  have hδ_coe : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  obtain ⟨D, _, _, hD_cov, hD_card⟩ := Metric.exists_set_encard_eq_coveringNumber hM_fin
  have hB_cov : Metric.IsCover δ2 B D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
    intro z hz
    rcases mem_iUnion₂.mp (hsub hz) with ⟨y, hyM, hzy⟩
    rcases mem_iUnion₂.mp (hD_cov hyM) with ⟨d, hdD, hyd⟩
    rw [Metric.mem_closedBall] at hzy hyd
    rw [hδ4_coe] at hyd
    refine mem_iUnion₂.mpr ⟨d, hdD, Metric.mem_closedBall.mpr ?_⟩
    rw [hδ2_coe]
    exact (dist_triangle z y d).trans (by linarith)
  have h2eq : 2 * δ2 = Real.toNNReal δ := by
    ext; rw [NNReal.coe_mul, NNReal.coe_ofNat, hδ2_coe, hδ_coe]; ring
  calc Metric.coveringNumber (Real.toNNReal δ) B
    _ = Metric.coveringNumber (2 * δ2) B := by rw [h2eq]
    _ ≤ Metric.externalCoveringNumber δ2 B :=
        Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ D.encard := hB_cov.externalCoveringNumber_le_encard
    _ = Metric.coveringNumber δ4 M := hD_card

end CoveringHelpers

section GridFinset

private def gridStepN (m : ℕ) (g ρ : ℝ) : ℕ :=
  ⌊ρ / (g * Real.sqrt m)⌋₊

private def gridCoord (m : ℕ) (g ρ : ℝ) (k : ℕ) : ℝ :=
  -(ρ / Real.sqrt m) + 2 * g * (k : ℝ)

private def gridPoint (m : ℕ) (g ρ : ℝ) (f : Fin m → ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ gridCoord m g ρ (f i)

/-- Explicit `g`-separated finite grid inside `Metric.closedBall 0 ρ ⊆ EuclideanSpace ℝ (Fin m)`. -/
def gridFinset (m : ℕ) (g ρ : ℝ) : Finset (EuclideanSpace ℝ (Fin m)) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (gridStepN m g ρ + 1)).image
    (gridPoint m g ρ)

private lemma gridPoint_injective {m : ℕ} {g ρ : ℝ} (hg : 0 < g) :
    Function.Injective (gridPoint m g ρ) := fun f₁ f₂ hEq ↦ funext fun i ↦ by
  have hi : gridCoord m g ρ (f₁ i) = gridCoord m g ρ (f₂ i) := by
    simpa [gridPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) hEq
  dsimp [gridCoord] at hi
  have hmul : 2 * g * (f₁ i : ℝ) = 2 * g * (f₂ i : ℝ) := by linarith
  exact_mod_cast mul_left_cancel₀ (mul_ne_zero two_ne_zero hg.ne') hmul

/-- Containment, `g`-separation, and upper/lower cardinality bounds for `gridFinset m g ρ`. -/
theorem gridFinset_spec (m : ℕ) (hm : 1 ≤ m) {g ρ : ℝ} (hg : 0 < g) (hgρ : g ≤ ρ) :
    let S := gridFinset m g ρ
    (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.closedBall 0 ρ ∧
      Metric.IsSeparated (Real.toNNReal g) (S : Set (EuclideanSpace ℝ (Fin m))) ∧
      (1 / (Real.sqrt m) ^ m) * (ρ / g) ^ m ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ (2 * (ρ / g)) ^ m := by
  intro S
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm_ge1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hρ0 : 0 ≤ ρ := hg.le.trans hgρ
  let n : ℕ := gridStepN m g ρ
  let s : ℝ := ρ / Real.sqrt m
  have hcard : S.card = (n + 1) ^ m := by
    dsimp [S, gridFinset]
    rw [Finset.card_image_of_injective _ (gridPoint_injective hg),
      Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe] at hx
    dsimp [S, gridFinset] at hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hc_bd : ∀ k : ℕ, k ≤ n → |gridCoord m g ρ k| ≤ s := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ ρ / (g * Real.sqrt m) :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
      have h2gk : 2 * g * (k : ℝ) ≤ 2 * s :=
        (mul_le_mul_of_nonneg_left hk_le (by positivity)).trans_eq
          (by dsimp [s]; field_simp [hg.ne', hsm_pos.ne'])
      rw [abs_le]; dsimp [gridCoord]
      constructor <;> linarith [show (0 : ℝ) ≤ 2 * g * (k : ℝ) by positivity]
    have hsq : ‖gridPoint m g ρ f‖ ^ 2 ≤ ρ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin m, gridPoint m g ρ f i ^ 2
        _ ≤ ∑ _i : Fin m, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hfi : f i ≤ n :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
            exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hc_bd _ hfi) 2)
        _ = ρ ^ 2 := by
            simp [s, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            field_simp [hm_pos.ne']
    exact (sq_le_sq₀ (norm_nonneg _) hρ0).mp hsq
  · intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.mem_coe] at hx₁ hx₂
    dsimp [S, gridFinset] at hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨f₁, _, rfl⟩
    rcases hx₂ with ⟨f₂, _, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg (gridPoint m g ρ) h))
    have hdiff : (1 : ℝ) ≤ |(f₁ i : ℝ) - (f₂ i : ℝ)| := by
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have h1 : (f₁ i : ℝ) + 1 ≤ (f₂ i : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h1 : (f₂ i : ℝ) + 1 ≤ (f₁ i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hc_diff : 2 * g ≤ |gridCoord m g ρ (f₁ i) - gridCoord m g ρ (f₂ i)| := by
      rw [show gridCoord m g ρ (f₁ i) - gridCoord m g ρ (f₂ i) =
        2 * g * ((f₁ i : ℝ) - (f₂ i : ℝ)) by dsimp [gridCoord]; ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * g)]
      exact le_mul_of_one_le_right (by positivity) hdiff
    have hcoord : (2 * g) ^ 2 ≤ dist (gridPoint m g ρ f₁) (gridPoint m g ρ f₂) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      have hgi : (2 * g) ^ 2 ≤ dist (gridPoint m g ρ f₁ i) (gridPoint m g ρ f₂ i) ^ 2 := by
        simpa [gridPoint, Real.dist_eq] using pow_le_pow_left₀ (by positivity) hc_diff 2
      exact hgi.trans (Finset.single_le_sum
        (fun j _ ↦ sq_nonneg (dist (gridPoint m g ρ f₁ j) (gridPoint m g ρ f₂ j)))
        (Finset.mem_univ i))
    have h2g_le : 2 * g ≤ dist (gridPoint m g ρ f₁) (gridPoint m g ρ f₂) :=
      (sq_le_sq₀ (by positivity) dist_nonneg).mp hcoord
    change (Real.toNNReal g : ℝ≥0∞) < edist (gridPoint m g ρ f₁) (gridPoint m g ρ f₂)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal g hg.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (hg.trans_le (by linarith))).mpr (by linarith)
  · rw [hcard, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hmul : (1 / Real.sqrt m) * (ρ / g) ≤ (n : ℝ) + 1 :=
      (by field_simp [hg.ne', hsm_pos.ne'] :
        (1 / Real.sqrt m) * (ρ / g) = ρ / (g * Real.sqrt m)) ▸ (Nat.lt_floor_add_one _).le
    rw [← one_div_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hmul m
  · rw [hcard, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hn_le : (n : ℝ) ≤ ρ / (g * Real.sqrt m) := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ ρ / g := (one_le_div hg).mpr hgρ
    have hdiv_le : ρ / (g * Real.sqrt m) ≤ ρ / g := by
      rw [← div_div]
      exact div_le_self (div_nonneg hρ0 hg.le) hsm_ge1
    exact pow_le_pow_left₀ (by positivity) (by linarith) m

/-- Rational linear combination collapse bound on `gridFinset m g ρ`: when `τ = mInt / Q` with
`|mInt| ≤ 2 * Q`, the image `{p.2 + τ • p.1 | p ∈ S ×ˢ S}` has cardinality at most
`(10 * Q * (ρ / g)) ^ m`. -/
theorem gridFinset_add_rat_smul_card_le (m : ℕ) (hm : 1 ≤ m) {g ρ : ℝ}
    (hg : 0 < g) (hgρ : g ≤ ρ) {Q : ℕ} (hQ : 1 ≤ Q) {mInt : ℤ}
    (hmInt : |mInt| ≤ 2 * (Q : ℤ)) :
    let S := gridFinset m g ρ
    let τ : ℝ := (mInt : ℝ) / (Q : ℝ)
    (((S ×ˢ S).image fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      p.2 + τ • p.1).card : ℝ) ≤ (10 * (Q : ℝ) * (ρ / g)) ^ m := by
  classical
  intro S τ
  let n : ℕ := gridStepN m g ρ
  let N_lim : ℕ := 5 * Q * n + 1
  let s : ℝ := ρ / Real.sqrt m
  let collapsePt : (Fin m → Fin N_lim) → EuclideanSpace ℝ (Fin m) := fun z ↦
    WithLp.toLp 2 fun i ↦
      -(1 + τ) * s + (2 * g / (Q : ℝ)) * (((z i).1 : ℝ) - ((2 * Q * n : ℕ) : ℝ))
  have hsub : ((S ×ˢ S).image fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      p.2 + τ • p.1) ⊆ Finset.univ.image collapsePt := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨v, w⟩, hvw, rfl⟩
    rw [Finset.mem_product] at hvw
    rcases hvw with ⟨hv, hw⟩
    dsimp [S, gridFinset] at hv hw
    rw [Finset.mem_image] at hv hw
    rcases hv with ⟨f₁, hf₁, rfl⟩
    rcases hw with ⟨f₂, hf₂, rfl⟩
    have hf₁_le : ∀ i, f₁ i ≤ n := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf₁ i))
    have hf₂_le : ∀ i, f₂ i ≤ n := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf₂ i))
    have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    have hk_bound : ∀ i : Fin m,
        0 ≤ (Q : ℤ) * (f₂ i : ℤ) + mInt * (f₁ i : ℤ) + 2 * (Q : ℤ) * (n : ℤ) ∧
          (Q : ℤ) * (f₂ i : ℤ) + mInt * (f₁ i : ℤ) + 2 * (Q : ℤ) * (n : ℤ) < (N_lim : ℤ) := by
      intro i
      have hm_mul : |mInt * (f₁ i : ℤ)| ≤ 2 * (Q : ℤ) * (n : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (f₁ i))]
        exact mul_le_mul hmInt (by exact_mod_cast hf₁_le i) (Nat.cast_nonneg _) (by positivity)
      obtain ⟨h1, h2⟩ := abs_le.mp hm_mul
      have h3 : 0 ≤ (Q : ℤ) * (f₂ i : ℤ) := by positivity
      have h4 : (Q : ℤ) * (f₂ i : ℤ) ≤ (Q : ℤ) * (n : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hf₂_le i) (by positivity)
      have hqn_nn : 0 ≤ (Q : ℤ) * (n : ℤ) := by positivity
      dsimp [N_lim]; constructor <;> linarith
    let z : Fin m → Fin N_lim := fun i ↦
      ⟨((Q : ℤ) * (f₂ i : ℤ) + mInt * (f₁ i : ℤ) + 2 * (Q : ℤ) * (n : ℤ)).toNat,
        by
          have hk := hk_bound i
          omega⟩
    refine Finset.mem_image.mpr ⟨z, Finset.mem_univ z, ?_⟩
    ext i
    simp only [collapsePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPoint, gridCoord, τ]
    have hz_eq : ((z i).1 : ℤ) =
        (Q : ℤ) * (f₂ i : ℤ) + mInt * (f₁ i : ℤ) + 2 * (Q : ℤ) * (n : ℤ) :=
      Int.toNat_of_nonneg (hk_bound i).1
    have hz_real : ((z i).1 : ℝ) - ((2 * Q * n : ℕ) : ℝ) =
        (Q : ℝ) * (f₂ i : ℝ) + (mInt : ℝ) * (f₁ i : ℝ) := by
      have h_int : ((z i).1 : ℤ) - ((2 * Q * n : ℕ) : ℤ) =
          (Q : ℤ) * (f₂ i : ℤ) + mInt * (f₁ i : ℤ) := by
        push_cast; linarith [hz_eq]
      exact_mod_cast h_int
    rw [hz_real]
    dsimp [s]
    field_simp [hQ_pos.ne']
    ring
  have hcard_le : (((S ×ˢ S).image fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      p.2 + τ • p.1).card : ℝ) ≤ (N_lim : ℝ) ^ m := by
    have hnat : ((S ×ˢ S).image fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        p.2 + τ • p.1).card ≤ N_lim ^ m :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
    exact_mod_cast hnat
  have hn_le : (n : ℝ) ≤ ρ / g := by
    have hsm_ge1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
    have hρ0 : 0 ≤ ρ := hg.le.trans hgρ
    have h1 : (n : ℝ) ≤ ρ / (g * Real.sqrt m) := Nat.floor_le (by positivity)
    rw [← div_div] at h1
    exact h1.trans (div_le_self (div_nonneg hρ0 hg.le) hsm_ge1)
  have h1_le : (1 : ℝ) ≤ 5 * (Q : ℝ) * (ρ / g) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hρg1 : 1 ≤ ρ / g := (one_le_div hg).mpr hgρ
    nlinarith
  have hN_le : (N_lim : ℝ) ≤ 10 * (Q : ℝ) * (ρ / g) := by
    dsimp [N_lim]; push_cast
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
    nlinarith
  exact hcard_le.trans (pow_le_pow_left₀ (by positivity) hN_le m)

end GridFinset

section LineFrame

/-- Canonical unit direction vector along an affine line `L' : AffineGrassmannian d 1`. -/
def lineUnitDir {d : ℕ} (L' : AffineGrassmannian d 1) : EuclideanSpace ℝ (Fin d) :=
  L'.exists_unitDir_of_affineLine.choose

/-- `lineUnitDir L'` has norm `1`. -/
theorem norm_lineUnitDir {d : ℕ} (L' : AffineGrassmannian d 1) :
    ‖lineUnitDir L'‖ = 1 :=
  L'.exists_unitDir_of_affineLine.choose_spec.1

private lemma direction_eq_span_lineUnitDir {d : ℕ} (L' : AffineGrassmannian d 1) :
    L'.direction = Submodule.span ℝ {lineUnitDir L'} :=
  L'.exists_unitDir_of_affineLine.choose_spec.2

/-- `lineUnitDir L'` lies in `L'.direction`. -/
theorem lineUnitDir_mem {d : ℕ} (L' : AffineGrassmannian d 1) :
    lineUnitDir L' ∈ L'.direction := by
  rw [direction_eq_span_lineUnitDir]
  exact Submodule.mem_span_singleton_self _

/-- Membership characterization for `L'` in terms of `L'.basePoint` and `lineUnitDir L'`. -/
theorem mem_line_iff_exists_smul_lineUnitDir {d : ℕ} (L' : AffineGrassmannian d 1)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ L' ↔ x = L'.basePoint + ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ • lineUnitDir L' := by
  constructor
  · intro hx
    rw [AffineGrassmannian.mem_iff_standardForm, direction_eq_span_lineUnitDir,
      Submodule.mem_span_singleton] at hx
    rcases hx with ⟨τ, hτ⟩
    have hτ_eq : ⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ = τ := by
      rw [← hτ, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_lineUnitDir, one_pow,
        mul_one]
    rw [hτ_eq, hτ, add_sub_cancel]
  · intro h
    rw [AffineGrassmannian.mem_iff_standardForm, h, add_sub_cancel_left]
    exact L'.direction.smul_mem _ (lineUnitDir_mem L')

/-- For any point `x ∈ L'`, the line coordinate `|⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ|` is at
most `‖x‖`. -/
theorem abs_inner_lineUnitDir_le_norm {d : ℕ} {L' : AffineGrassmannian d 1}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ L') :
    |⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ| ≤ ‖x‖ := by
  have hnorm_eq : |⟪x - L'.basePoint, lineUnitDir L'⟫_ℝ| = ‖x - L'.basePoint‖ := by
    conv_rhs => rw [(mem_line_iff_exists_smul_lineUnitDir L').mp hx]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_lineUnitDir, mul_one]
  have hproj : x - L'.basePoint = L'.directionProj x := by
    rw [AffineGrassmannian.basePoint_eq_starProjection_of_mem hx,
      Submodule.starProjection_orthogonal_val, AffineGrassmannian.directionProj_def]
    abel
  rw [hnorm_eq, hproj, AffineGrassmannian.directionProj_def]
  exact L'.direction.norm_starProjection_apply_le x

/-- Linear isometry frame mapping `coordHeadVec d hd` to `lineUnitDir L'`. -/
def lineFrame {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (exists_linearIsometryEquiv_coordHeadVec d hd (lineUnitDir L') (norm_lineUnitDir L')).choose

/-- `lineFrame hd L'` sends `coordHeadVec d hd` to `lineUnitDir L'`. -/
theorem lineFrame_coordHeadVec {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1) :
    lineFrame hd L' (coordHeadVec d hd) = lineUnitDir L' :=
  (exists_linearIsometryEquiv_coordHeadVec d hd (lineUnitDir L')
    (norm_lineUnitDir L')).choose_spec

/-- `lineFrame hd L' (coordHeadVec d hd)` lies in `L'.direction`. -/
theorem lineFrame_coordHeadVec_mem {d : ℕ} (hd : 1 ≤ d) (L' : AffineGrassmannian d 1) :
    lineFrame hd L' (coordHeadVec d hd) ∈ L'.direction :=
  lineFrame_coordHeadVec hd L' ▸ lineUnitDir_mem L'

end LineFrame

end

end Papers.arxiv_2409_03678
