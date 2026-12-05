module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.StripGeometry

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Cylindrical Beurling Densities and Beurling Subsequence / Augmentation Theorems

Formalization of lower and upper cylindrical Beurling densities on `[0, 1) × ℝ` from
`arXiv:2412.21094v2`:
1. Minimum and maximum strip-rectangle counting functions `cylinderMinRectCount`,
   `cylinderMaxRectCount` and lower/upper cylindrical Beurling densities
   `cylinderLowerBeurlingDensity` (`D⁻(Z)`), `cylinderUpperBeurlingDensity` (`D⁺(Z)`).
2. Monotonicity, vertical translation invariance, conjugation invariance, and exact vertical
   lattice densities `D⁻(vertStripLattice x₀ β) = D⁺(vertStripLattice x₀ β) = β⁻¹`.
3. Beurling subsequence extraction (`D⁻(Z) > α / π`) and separated augmentation
   (`D⁺(Z) < α / π`) into sequences uniformly close to `i (π / α) ℤ` (`\label{UniClose}`).

## Main declarations

- `cylinderMinRectCount`, `cylinderMaxRectCount`, `cylinderLowerBeurlingDensity`,
  `cylinderUpperBeurlingDensity`, `cylinderLowerBeurlingDensity_def`,
  `cylinderUpperBeurlingDensity_def`, `cylinderMinRectCount_le_ncard`,
  `le_cylinderMinRectCount_iff`, `ncard_le_cylinderMaxRectCount`, `cylinderMaxRectCount_le_iff`,
  `cylinderLowerBeurlingDensity_nonneg`, `cylinderLowerBeurlingDensity_le_upper`,
  `cylinderLowerBeurlingDensity_mono`, `cylinderUpperBeurlingDensity_mono`,
  `cylinderLowerBeurlingDensity_vadd_im`, `cylinderUpperBeurlingDensity_vadd_im`,
  `cylinderLowerBeurlingDensity_reduceStrip_star`,
  `cylinderUpperBeurlingDensity_reduceStrip_star`
- `vertStripLattice`, `isCylinderSeparated_vertStripLattice`,
  `cylinderLowerBeurlingDensity_vertStripLattice`,
  `cylinderUpperBeurlingDensity_vertStripLattice`
- `IsUniformlyCloseToStripLattice`, `exists_uniformlyClose_subseq_of_gt_lowerBeurlingDensity`,
  `exists_uniformlyClose_superseq_of_lt_upperBeurlingDensity`

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Definition 3 (`L571`–`L584`): `cylinderMinRectCount`, `cylinderMaxRectCount`,
  `cylinderLowerBeurlingDensity`, `cylinderUpperBeurlingDensity`.
- Uniformly close sequences (`L1056`–`L1062`, `L1266`–`L1268`, `L1337`–`L1340`):
  `IsUniformlyCloseToStripLattice`, `exists_uniformlyClose_subseq_of_gt_lowerBeurlingDensity`,
  `exists_uniformlyClose_superseq_of_lt_upperBeurlingDensity`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology Complex
open scoped Real ENNReal NNReal Pointwise

namespace Papers.arxiv_2412_21094

/-! ### 1. Lower and Upper Cylindrical Beurling Densities -/

/-- Minimum strip-rectangle point count
`n⁻_cyl(Z, r) = inf_{w ∈ cylinderStrip} #(Z ∩ I_{w, r})`. -/
def cylinderMinRectCount (Z : Set ℂ) (r : ℝ) : ℕ :=
  sInf ((fun w : cylinderStrip ↦ (Z ∩ stripRect w.1 r).ncard) '' Set.univ)

/-- Maximum strip-rectangle point count
`n⁺_cyl(Z, r) = sup_{w ∈ cylinderStrip} #(Z ∩ I_{w, r})`. -/
def cylinderMaxRectCount (Z : Set ℂ) (r : ℝ) : ℕ :=
  sSup ((fun w : cylinderStrip ↦ (Z ∩ stripRect w.1 r).ncard) '' Set.univ)

/-- Lower cylindrical Beurling density
`D⁻(Z) = liminf_{r → ∞} n⁻_cyl(Z, r) / r`. -/
def cylinderLowerBeurlingDensity (Z : Set ℂ) : ℝ :=
  liminf (fun r : ℝ ↦ (cylinderMinRectCount Z r : ℝ) / r) atTop

/-- Upper cylindrical Beurling density
`D⁺(Z) = limsup_{r → ∞} n⁺_cyl(Z, r) / r`. -/
def cylinderUpperBeurlingDensity (Z : Set ℂ) : ℝ :=
  limsup (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) atTop

/-- Definitional equation for `cylinderLowerBeurlingDensity`. -/
theorem cylinderLowerBeurlingDensity_def (Z : Set ℂ) :
    cylinderLowerBeurlingDensity Z =
      liminf (fun r : ℝ ↦ (cylinderMinRectCount Z r : ℝ) / r) atTop := by
  simp only [cylinderLowerBeurlingDensity]

/-- Definitional equation for `cylinderUpperBeurlingDensity`. -/
theorem cylinderUpperBeurlingDensity_def (Z : Set ℂ) :
    cylinderUpperBeurlingDensity Z =
      limsup (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) atTop := by
  simp only [cylinderUpperBeurlingDensity]

/-- `cylinderMinRectCount Z r` bounds `(Z ∩ stripRect w r).ncard` from below for every
`w ∈ cylinderStrip`. -/
theorem cylinderMinRectCount_le_ncard (Z : Set ℂ) (r : ℝ) {w : ℂ} (hw : w ∈ cylinderStrip) :
    cylinderMinRectCount Z r ≤ (Z ∩ stripRect w r).ncard :=
  Nat.sInf_le ⟨⟨w, hw⟩, mem_univ _, rfl⟩

/-- Characterization of `k ≤ cylinderMinRectCount Z r`. -/
theorem le_cylinderMinRectCount_iff {Z : Set ℂ} {r : ℝ} {k : ℕ} :
    k ≤ cylinderMinRectCount Z r ↔ ∀ w ∈ cylinderStrip, k ≤ (Z ∩ stripRect w r).ncard := by
  have hne : Nonempty cylinderStrip := ⟨⟨0, mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩⟩⟩
  rw [cylinderMinRectCount, le_csInf_iff (OrderBot.bddBelow _) (univ_nonempty.image _)]
  constructor
  · intro h w hw; exact h _ ⟨⟨w, hw⟩, mem_univ _, rfl⟩
  · rintro h _ ⟨⟨w, hw⟩, -, rfl⟩; exact h w hw

private lemma bddAbove_stripRectCount_image {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) {r : ℝ}
    (hr : 0 < r) :
    BddAbove ((fun w : cylinderStrip ↦ (Z ∩ stripRect w.1 r).ncard) '' Set.univ) := by
  obtain ⟨K, hK⟩ := hZ.hasBoundedDiskCounts.forall_radius (by positivity : 0 < 1 + r / 2)
  refine ⟨K, ?_⟩
  rintro _ ⟨w, -, rfl⟩
  exact (Set.ncard_le_ncard (inter_subset_inter_right Z (stripRect_subset_closedBall w.2 r))
    (hK w.1).1).trans (hK w.1).2

/-- Under `HasBoundedStripCounts Z` and `0 < r`, `(Z ∩ stripRect w r).ncard` is bounded above by
`cylinderMaxRectCount Z r`. -/
theorem ncard_le_cylinderMaxRectCount {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) {r : ℝ}
    (hr : 0 < r) {w : ℂ} (hw : w ∈ cylinderStrip) :
    (Z ∩ stripRect w r).ncard ≤ cylinderMaxRectCount Z r :=
  le_csSup (bddAbove_stripRectCount_image hZ hr) ⟨⟨w, hw⟩, mem_univ _, rfl⟩

/-- Characterization of `cylinderMaxRectCount Z r ≤ k` under `HasBoundedStripCounts Z`. -/
theorem cylinderMaxRectCount_le_iff {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) {r : ℝ}
    (hr : 0 < r) {k : ℕ} :
    cylinderMaxRectCount Z r ≤ k ↔ ∀ w ∈ cylinderStrip, (Z ∩ stripRect w r).ncard ≤ k := by
  have hne : Nonempty cylinderStrip := ⟨⟨0, mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩⟩⟩
  rw [cylinderMaxRectCount,
    csSup_le_iff (bddAbove_stripRectCount_image hZ hr) (univ_nonempty.image _)]
  constructor
  · intro h w hw; exact h _ ⟨⟨w, hw⟩, mem_univ _, rfl⟩
  · rintro h _ ⟨⟨w, hw⟩, -, rfl⟩; exact h w hw

/-- Uniform upper bound on `(cylinderMaxRectCount Z r : ℝ) / r` for `r ≥ 1` under
`HasBoundedStripCounts Z`. -/
theorem HasBoundedStripCounts.exists_ratio_bound_on_Ici_one {Z : Set ℂ}
    (hZ : HasBoundedStripCounts Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → (cylinderMaxRectCount Z r : ℝ) / r ≤ C := by
  classical
  obtain ⟨K, hK⟩ := hZ.hasBoundedDiskCounts.forall_radius zero_lt_two
  refine ⟨(K : ℝ) * 2, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hle_count : cylinderMaxRectCount Z r ≤ K * ⌈r⌉₊ := by
    refine (cylinderMaxRectCount_le_iff hZ hr_pos).mpr fun w hw ↦ ?_
    have hw_strip := mem_cylinderStrip_iff.mp hw
    let n : ℕ := ⌈r⌉₊
    let center : Fin n → ℂ := fun j ↦
      ((w.re : ℝ) : ℂ) + (((w.im - r / 2 + (j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Complex.I
    have hcov : Z ∩ stripRect w r ⊆ ⋃ j : Fin n, (Z ∩ Metric.closedBall (center j) 2) := by
      intro z ⟨hzZ, hzr⟩
      obtain ⟨hzs, hlo, hhi⟩ := mem_stripRect_iff.mp hzr
      have hzs_strip := mem_cylinderStrip_iff.mp hzs
      have hnonneg : 0 ≤ z.im - (w.im - r / 2) := by linarith
      have hn_pos : 0 < n := Nat.ceil_pos.mpr hr_pos
      let k : ℕ := min ⌊z.im - (w.im - r / 2)⌋₊ (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn_pos zero_lt_one)
      refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hzZ, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hc_re : (center ⟨k, hk_lt⟩).re = w.re := by simp [center]
      have hc_im : (center ⟨k, hk_lt⟩).im = w.im - r / 2 + (k : ℝ) + 1 / 2 := by simp [center]
      have hre : |(z - center ⟨k, hk_lt⟩).re| ≤ 1 := by
        rw [sub_re, hc_re, abs_le]
        constructor <;> linarith [hw_strip.1, hw_strip.2, hzs_strip.1, hzs_strip.2]
      have him : |(z - center ⟨k, hk_lt⟩).im| ≤ 1 := by
        rw [sub_im, hc_im, abs_le]
        have hk1 : (k : ℝ) ≤ z.im - (w.im - r / 2) :=
          (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hnonneg)
        have hk2 : z.im - (w.im - r / 2) ≤ (k : ℝ) + 1 := by
          rcases le_total ⌊z.im - (w.im - r / 2)⌋₊ (n - 1) with hle | hge
          · have hk_eq : k = ⌊z.im - (w.im - r / 2)⌋₊ := Nat.min_eq_left hle
            rw [hk_eq]
            exact (Nat.lt_floor_add_one _).le
          · have hk_eq : k = n - 1 := Nat.min_eq_right hge
            have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn_pos.ne'), Nat.cast_one]; ring
            have hle_n : z.im - (w.im - r / 2) ≤ (n : ℝ) := by
              have : r ≤ (n : ℝ) := Nat.le_ceil r
              linarith [hhi]
            rw [hk_eq, hn_cast]
            exact hle_n
        constructor <;> linarith
      calc ‖z - center ⟨k, hk_lt⟩‖ ≤
            |(z - center ⟨k, hk_lt⟩).re| + |(z - center ⟨k, hk_lt⟩).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + 1 := add_le_add hre him
        _ = 2 := by norm_num
    have hfin_u : (⋃ j : Fin n, (Z ∩ Metric.closedBall (center j) 2)).Finite :=
      finite_iUnion fun j ↦ (hK (center j)).1
    have htoFin : hfin_u.toFinset =
        Finset.univ.biUnion fun j : Fin n ↦ (hK (center j)).1.toFinset := by
      ext u; simp [Finite.mem_toFinset]
    have hcard_u : (⋃ j : Fin n, (Z ∩ Metric.closedBall (center j) 2)).ncard ≤
        ∑ j : Fin n, (Z ∩ Metric.closedBall (center j) 2).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_u, htoFin]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hcj : (hK (center j)).1.toFinset.card = (Z ∩ Metric.closedBall (center j) 2).ncard :=
        (Set.ncard_eq_toFinset_card _ (hK (center j)).1).symm
      exact hcj.le
    calc (Z ∩ stripRect w r).ncard
        ≤ (⋃ j : Fin n, (Z ∩ Metric.closedBall (center j) 2)).ncard :=
          Set.ncard_le_ncard hcov hfin_u
      _ ≤ ∑ j : Fin n, (Z ∩ Metric.closedBall (center j) 2).ncard := hcard_u
      _ ≤ ∑ _j : Fin n, K := Finset.sum_le_sum fun j _ ↦ (hK (center j)).2
      _ = K * n := by simp [Nat.mul_comm]
  have hceil_le : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr_pos.le).le
  have hceil_le_two : (⌈r⌉₊ : ℝ) ≤ 2 * r := by linarith
  calc (cylinderMaxRectCount Z r : ℝ) / r
      ≤ ((K * ⌈r⌉₊ : ℕ) : ℝ) / r :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_count) hr_pos.le
    _ = (K : ℝ) * ((⌈r⌉₊ : ℝ) / r) := by push_cast; ring
    _ ≤ (K : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [div_le_iff₀ hr_pos]; linarith

private lemma isBoundedUnder_le_maxRectRatio {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) :=
  let ⟨C, _, hC⟩ := hZ.exists_ratio_bound_on_Ici_one
  isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop 1).mono hC)

private lemma isBoundedUnder_ge_maxRectRatio (Z : Set ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ div_nonneg (Nat.cast_nonneg _) (by linarith))

private lemma isBoundedUnder_ge_minRectRatio (Z : Set ℂ) :
    IsBoundedUnder (· ≥ ·) atTop (fun r : ℝ ↦ (cylinderMinRectCount Z r : ℝ) / r) :=
  isBoundedUnder_of_eventually_ge (a := 0)
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ div_nonneg (Nat.cast_nonneg _) (by linarith))

private lemma isBoundedUnder_le_minRectRatio {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (cylinderMinRectCount Z r : ℝ) / r) :=
  let ⟨C, _, hC⟩ := hZ.exists_ratio_bound_on_Ici_one
  isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
    have hr_pos : 0 < r := by linarith
    have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
    have hle : cylinderMinRectCount Z r ≤ cylinderMaxRectCount Z r :=
      (cylinderMinRectCount_le_ncard Z r h0).trans (ncard_le_cylinderMaxRectCount hZ hr_pos h0)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hle) hr_pos.le).trans (hC r hr))

/-- Nonnegativity of `cylinderLowerBeurlingDensity Z` under `HasBoundedStripCounts Z`. -/
theorem cylinderLowerBeurlingDensity_nonneg {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    0 ≤ cylinderLowerBeurlingDensity Z := by
  rw [cylinderLowerBeurlingDensity_def]
  refine le_liminf_of_le (isBoundedUnder_le_minRectRatio hZ).isCobounded_flip ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

/-- Ordering `cylinderLowerBeurlingDensity Z ≤ cylinderUpperBeurlingDensity Z` under
`HasBoundedStripCounts Z`. -/
theorem cylinderLowerBeurlingDensity_le_upper {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    cylinderLowerBeurlingDensity Z ≤ cylinderUpperBeurlingDensity Z := by
  refine (liminf_le_liminf ?_ (isBoundedUnder_ge_minRectRatio Z)
    (isBoundedUnder_le_maxRectRatio hZ).isCobounded_flip).trans
      (liminf_le_limsup (isBoundedUnder_le_maxRectRatio hZ) (isBoundedUnder_ge_maxRectRatio Z))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := by linarith
  have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
  have hle : cylinderMinRectCount Z r ≤ cylinderMaxRectCount Z r :=
    (cylinderMinRectCount_le_ncard Z r h0).trans (ncard_le_cylinderMaxRectCount hZ hr_pos h0)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hr_pos.le

/-- Monotonicity of `cylinderLowerBeurlingDensity` on sets with bounded strip counts. -/
theorem cylinderLowerBeurlingDensity_mono {Z₁ Z₂ : Set ℂ} (hsub : Z₁ ⊆ Z₂)
    (hZ₂ : HasBoundedStripCounts Z₂) :
    cylinderLowerBeurlingDensity Z₁ ≤ cylinderLowerBeurlingDensity Z₂ := by
  obtain ⟨hZ₂sub, K, hK⟩ := (hasBoundedStripCounts_def Z₂).mp hZ₂
  have hZ₁ : HasBoundedStripCounts Z₁ :=
    (hasBoundedStripCounts_def Z₁).mpr ⟨hsub.trans hZ₂sub, K, fun w hw ↦
      ⟨(hK w hw).1.subset (inter_subset_inter_left _ hsub),
        (Set.ncard_le_ncard (inter_subset_inter_left _ hsub) (hK w hw).1).trans (hK w hw).2⟩⟩
  refine liminf_le_liminf ?_ (isBoundedUnder_ge_minRectRatio Z₁)
    (isBoundedUnder_le_minRectRatio hZ₂).isCobounded_flip
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hle : cylinderMinRectCount Z₁ r ≤ cylinderMinRectCount Z₂ r :=
    le_cylinderMinRectCount_iff.mpr fun w hw ↦
      (cylinderMinRectCount_le_ncard Z₁ r hw).trans
        (Set.ncard_le_ncard (inter_subset_inter_left _ hsub)
          (hZ₂.finite_inter_stripRect w r))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

/-- Monotonicity of `cylinderUpperBeurlingDensity` on sets with bounded strip counts. -/
theorem cylinderUpperBeurlingDensity_mono {Z₁ Z₂ : Set ℂ} (hsub : Z₁ ⊆ Z₂)
    (hZ₂ : HasBoundedStripCounts Z₂) :
    cylinderUpperBeurlingDensity Z₁ ≤ cylinderUpperBeurlingDensity Z₂ := by
  obtain ⟨hZ₂sub, K, hK⟩ := (hasBoundedStripCounts_def Z₂).mp hZ₂
  have hZ₁ : HasBoundedStripCounts Z₁ :=
    (hasBoundedStripCounts_def Z₁).mpr ⟨hsub.trans hZ₂sub, K, fun w hw ↦
      ⟨(hK w hw).1.subset (inter_subset_inter_left _ hsub),
        (Set.ncard_le_ncard (inter_subset_inter_left _ hsub) (hK w hw).1).trans (hK w hw).2⟩⟩
  refine limsup_le_limsup ?_ (isBoundedUnder_ge_maxRectRatio Z₁).isCobounded_flip
    (isBoundedUnder_le_maxRectRatio hZ₂)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := by linarith
  have hle : cylinderMaxRectCount Z₁ r ≤ cylinderMaxRectCount Z₂ r :=
    (cylinderMaxRectCount_le_iff hZ₁ hr_pos).mpr fun w hw ↦
      (Set.ncard_le_ncard (inter_subset_inter_left _ hsub)
        (hZ₂.finite_inter_stripRect w r)).trans (ncard_le_cylinderMaxRectCount hZ₂ hr_pos hw)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hr_pos.le

/-- Vertical translation invariance of `cylinderLowerBeurlingDensity`. -/
theorem cylinderLowerBeurlingDensity_vadd_im (Z : Set ℂ) (y : ℝ) :
    cylinderLowerBeurlingDensity ((fun z : ℂ ↦ z + (y : ℂ) * Complex.I) '' Z) =
      cylinderLowerBeurlingDensity Z := by
  have hcount : ∀ r : ℝ,
      cylinderMinRectCount ((fun z : ℂ ↦ z + (y : ℂ) * Complex.I) '' Z) r =
        cylinderMinRectCount Z r := by
    intro r
    refine congrArg sInf ?_
    ext n
    constructor
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨w.1 - (y : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      have hsh : stripRect w.1 r =
            (fun z : ℂ ↦ z + (y : ℂ) * Complex.I) ''
              stripRect (w.1 - (y : ℂ) * Complex.I) r := by
        simpa using stripRect_vadd_im (w.1 - (y : ℂ) * Complex.I) r y
      dsimp only
      rw [hsh, ← Set.image_inter (add_left_injective _),
        Set.ncard_image_of_injective _ (add_left_injective _)]
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨w.1 + (y : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [stripRect_vadd_im, ← Set.image_inter (add_left_injective _),
        Set.ncard_image_of_injective _ (add_left_injective _)]
  simp only [cylinderLowerBeurlingDensity_def, hcount]

/-- Vertical translation invariance of `cylinderUpperBeurlingDensity`. -/
theorem cylinderUpperBeurlingDensity_vadd_im (Z : Set ℂ) (y : ℝ) :
    cylinderUpperBeurlingDensity ((fun z : ℂ ↦ z + (y : ℂ) * Complex.I) '' Z) =
      cylinderUpperBeurlingDensity Z := by
  have hcount : ∀ r : ℝ,
      cylinderMaxRectCount ((fun z : ℂ ↦ z + (y : ℂ) * Complex.I) '' Z) r =
        cylinderMaxRectCount Z r := by
    intro r
    refine congrArg sSup ?_
    ext n
    constructor
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨w.1 - (y : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      have hsh : stripRect w.1 r =
            (fun z : ℂ ↦ z + (y : ℂ) * Complex.I) ''
              stripRect (w.1 - (y : ℂ) * Complex.I) r := by
        simpa using stripRect_vadd_im (w.1 - (y : ℂ) * Complex.I) r y
      dsimp only
      rw [hsh, ← Set.image_inter (add_left_injective _),
        Set.ncard_image_of_injective _ (add_left_injective _)]
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨w.1 + (y : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [stripRect_vadd_im, ← Set.image_inter (add_left_injective _),
        Set.ncard_image_of_injective _ (add_left_injective _)]
  simp only [cylinderUpperBeurlingDensity_def, hcount]

private lemma preimage_reduceStrip_star_stripRect (w : ℂ) (r : ℝ) :
    cylinderStrip ∩ (fun z : ℂ ↦ reduceStrip (star z)) ⁻¹' stripRect w r =
      stripRect (star w) r := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_stripRect_iff, reduceStrip_mem_cylinderStrip,
    true_and, reduceStrip_im, Complex.star_def, conj_im]
  constructor
  · rintro ⟨hz, hlo, hhi⟩; exact ⟨hz, by linarith, by linarith⟩
  · rintro ⟨hz, hlo, hhi⟩; exact ⟨hz, by linarith, by linarith⟩

private lemma injOn_reduceStrip_star_cylinderStrip :
    Set.InjOn (fun z : ℂ ↦ reduceStrip (star z)) cylinderStrip := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : reduceStrip (star z₁) = star z₁ :=
    reduceStrip_eq_self_of_mem (by simpa [Complex.star_def] using hz₁)
  have h2 : reduceStrip (star z₂) = star z₂ :=
    reduceStrip_eq_self_of_mem (by simpa [Complex.star_def] using hz₂)
  change reduceStrip (star z₁) = reduceStrip (star z₂) at heq
  rw [h1, h2] at heq
  exact star_injective heq

/-- Invariance of `cylinderLowerBeurlingDensity` under complex conjugation modulo `1`. -/
theorem cylinderLowerBeurlingDensity_reduceStrip_star {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    cylinderLowerBeurlingDensity ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) =
      cylinderLowerBeurlingDensity Z := by
  have hncard : ∀ (w : ℂ) (r : ℝ),
      (((fun z : ℂ ↦ reduceStrip (star z)) '' Z) ∩ stripRect w r).ncard =
        (Z ∩ stripRect (star w) r).ncard := by
    intro w r
    have hset : ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) ∩ stripRect w r =
        (fun z : ℂ ↦ reduceStrip (star z)) '' (Z ∩ stripRect (star w) r) := by
      rw [← preimage_reduceStrip_star_stripRect w r, ← inter_assoc,
        inter_eq_left.mpr hZ, Set.image_inter_preimage]
    rw [hset, (injOn_reduceStrip_star_cylinderStrip.mono (inter_subset_left.trans hZ)).ncard_image]
  have hcount : ∀ r : ℝ,
      cylinderMinRectCount ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) r =
        cylinderMinRectCount Z r := by
    intro r
    refine congrArg sInf ?_
    ext n
    constructor
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [hncard]
      have hstar : star w.1 = ((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hstar]
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [hncard]
      have hstar : star (((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I) = w.1 := by
        apply Complex.ext <;> simp
      rw [hstar]
  simp only [cylinderLowerBeurlingDensity_def, hcount]

/-- Invariance of `cylinderUpperBeurlingDensity` under complex conjugation modulo `1`. -/
theorem cylinderUpperBeurlingDensity_reduceStrip_star {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    cylinderUpperBeurlingDensity ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) =
      cylinderUpperBeurlingDensity Z := by
  have hncard : ∀ (w : ℂ) (r : ℝ),
      (((fun z : ℂ ↦ reduceStrip (star z)) '' Z) ∩ stripRect w r).ncard =
        (Z ∩ stripRect (star w) r).ncard := by
    intro w r
    have hset : ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) ∩ stripRect w r =
        (fun z : ℂ ↦ reduceStrip (star z)) '' (Z ∩ stripRect (star w) r) := by
      rw [← preimage_reduceStrip_star_stripRect w r, ← inter_assoc,
        inter_eq_left.mpr hZ, Set.image_inter_preimage]
    rw [hset, (injOn_reduceStrip_star_cylinderStrip.mono (inter_subset_left.trans hZ)).ncard_image]
  have hcount : ∀ r : ℝ,
      cylinderMaxRectCount ((fun z : ℂ ↦ reduceStrip (star z)) '' Z) r =
        cylinderMaxRectCount Z r := by
    intro r
    refine congrArg sSup ?_
    ext n
    constructor
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [hncard]
      have hstar : star w.1 = ((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hstar]
    · rintro ⟨w, -, rfl⟩
      have hw := mem_cylinderStrip_iff.mp w.2
      refine ⟨⟨((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I,
        mem_cylinderStrip_iff.mpr ⟨by simp [hw.1], by simp [hw.2]⟩⟩, mem_univ _, ?_⟩
      dsimp only
      rw [hncard]
      have hstar : star (((w.1.re : ℝ) : ℂ) + ((-w.1.im : ℝ) : ℂ) * Complex.I) = w.1 := by
        apply Complex.ext <;> simp
      rw [hstar]
  simp only [cylinderUpperBeurlingDensity_def, hcount]

/-! ### 2. Uniformly Close Sequences and Vertical Lattice Densities -/

/-- A sequence `Z : ℤ → ℂ` in `cylinderStrip` is `Q`-uniformly close to `Λ_α = i (π / α) ℤ` if
`0 < α`, `0 ≤ Q`, and `|Im(Z k) - (π / α) k| ≤ Q` for every `k : ℤ`. -/
def IsUniformlyCloseToStripLattice (α Q : ℝ) (Z : ℤ → ℂ) : Prop :=
  0 < α ∧ 0 ≤ Q ∧ ∀ k : ℤ, Z k ∈ cylinderStrip ∧ |(Z k).im - (Real.pi / α) * (k : ℝ)| ≤ Q

/-- Definitional equation for `IsUniformlyCloseToStripLattice`. -/
theorem isUniformlyCloseToStripLattice_def (α Q : ℝ) (Z : ℤ → ℂ) :
    IsUniformlyCloseToStripLattice α Q Z =
      (0 < α ∧ 0 ≤ Q ∧
        ∀ k : ℤ, Z k ∈ cylinderStrip ∧ |(Z k).im - (Real.pi / α) * (k : ℝ)| ≤ Q) := by
  simp only [IsUniformlyCloseToStripLattice]

/-- Translation invariance of `IsUniformlyCloseToStripLattice` under vertical lattice shifts
`k * (π / α)`. -/
theorem IsUniformlyCloseToStripLattice.vadd_int_mul {α Q : ℝ} {Z : ℤ → ℂ}
    (hZ : IsUniformlyCloseToStripLattice α Q Z) (m : ℤ) :
    IsUniformlyCloseToStripLattice α Q
      (fun k : ℤ ↦ Z (k - m) + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hα, hQ, hk⟩ := hZ
  refine ⟨hα, hQ, fun k ↦ ?_⟩
  obtain ⟨hstrip, hdist⟩ := hk (k - m)
  refine ⟨⟨by simpa using hstrip.1, by simpa using hstrip.2⟩, ?_⟩
  have him : (Z (k - m) + (((m : ℝ) * (Real.pi / α) : ℝ) : ℂ) * Complex.I).im -
      (Real.pi / α) * (k : ℝ) = (Z (k - m)).im - (Real.pi / α) * ((k - m : ℤ) : ℝ) := by
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      Int.cast_sub]
    ring
  rw [him]; exact hdist

/-- Vertical lattice `{(x₀, β n) : n ∈ ℤ}` in `cylinderStrip`. -/
def vertStripLattice (x₀ β : ℝ) : Set ℂ :=
  {z : ℂ | ∃ n : ℤ, z = (x₀ : ℂ) + (((β * (n : ℝ)) : ℝ) : ℂ) * Complex.I}

/-- Membership characterization for `vertStripLattice`. -/
@[simp, grind =]
theorem mem_vertStripLattice_iff {x₀ β : ℝ} {z : ℂ} :
    z ∈ vertStripLattice x₀ β ↔ ∃ n : ℤ, z = (x₀ : ℂ) + (((β * (n : ℝ)) : ℝ) : ℂ) * Complex.I :=
  Iff.rfl

/-- `vertStripLattice x₀ β` lies in `cylinderStrip` whenever `0 ≤ x₀` and `x₀ < 1`. -/
theorem vertStripLattice_subset_cylinderStrip {x₀ β : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1) :
    vertStripLattice x₀ β ⊆ cylinderStrip := by
  rintro _ ⟨n, rfl⟩; simp [hx₀, hx₁]

/-- `vertStripLattice x₀ β` is cylindrically separated for `0 ≤ x₀ < 1` and `0 < β`. -/
theorem isCylinderSeparated_vertStripLattice {x₀ β : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hβ : 0 < β) : IsCylinderSeparated (vertStripLattice x₀ β) := by
  rw [isCylinderSeparated_def]
  refine ⟨vertStripLattice_subset_cylinderStrip hx₀ hx₁, ⟨min β (1 / 2), by positivity, ?_⟩⟩
  rintro _ h1 _ h2 hne
  obtain ⟨_, ⟨n₁, rfl⟩, k₁, rfl⟩ := mem_cylinderLift_iff.mp h1
  obtain ⟨_, ⟨n₂, rfl⟩, k₂, rfl⟩ := mem_cylinderLift_iff.mp h2
  by_cases hn : n₁ = n₂
  · subst hn
    have hk : k₁ ≠ k₂ := fun h ↦ by apply hne; rw [h]
    have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    calc min β (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
      _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
      _ = |((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ) -
            ((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).re| := by
          congr 1; simp
      _ ≤ dist ((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ))
            ((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ)) := by
          rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
  · have h1 : (1 : ℝ) ≤ |((n₁ - n₂ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
    calc min β (1 / 2) ≤ β := min_le_left _ _
      _ ≤ β * |((n₁ - n₂ : ℤ) : ℝ)| := le_mul_of_one_le_right hβ.le h1
      _ = |((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ) -
            ((x₀ : ℂ) + (((β * (n₂ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).im| := by
          have him : ((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ) -
              ((x₀ : ℂ) + (((β * (n₂ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).im =
              β * ((n₁ - n₂ : ℤ) : ℝ) := by simp; ring
          rw [him, abs_mul, abs_of_pos hβ]
      _ ≤ dist ((x₀ : ℂ) + (((β * (n₁ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ))
            ((x₀ : ℂ) + (((β * (n₂ : ℝ)) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ)) := by
          rw [dist_eq_norm]; exact Complex.abs_im_le_norm _

private lemma ncard_vertStripLattice_inter_stripRect {x₀ β : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hβ : 0 < β) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    r / β - 1 ≤ ((vertStripLattice x₀ β ∩ stripRect w r).ncard : ℝ) ∧
      ((vertStripLattice x₀ β ∩ stripRect w r).ncard : ℝ) ≤ r / β + 1 := by
  let a : ℤ := ⌈(w.im - r / 2) / β⌉
  let b : ℤ := ⌊(w.im + r / 2) / β⌋
  have hset : vertStripLattice x₀ β ∩ stripRect w r =
      (fun n : ℤ ↦ (x₀ : ℂ) + (((β * (n : ℝ)) : ℝ) : ℂ) * Complex.I) ''
        (Finset.Icc a b : Set ℤ) := by
    ext z
    simp only [mem_inter_iff, mem_vertStripLattice_iff, mem_stripRect_iff, mem_cylinderStrip_iff,
      mem_image, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨n, rfl⟩, _, hlo, hhi⟩
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        at hlo hhi
      refine ⟨n, ⟨Int.ceil_le.mpr ((div_le_iff₀ hβ).mpr (by linarith)),
        Int.le_floor.mpr ((le_div_iff₀ hβ).mpr (by linarith))⟩, rfl⟩
    · rintro ⟨n, ⟨ha, hb⟩, rfl⟩
      refine ⟨⟨n, rfl⟩, ⟨by simp [hx₀], by simp [hx₁]⟩, ?_, ?_⟩
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        have := (div_le_iff₀ hβ).mp (Int.ceil_le.mp ha); linarith
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        have := (le_div_iff₀ hβ).mp (Int.le_floor.mp hb); linarith
  have hinj :
      Function.Injective (fun n : ℤ ↦ (x₀ : ℂ) + (((β * (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    intro n₁ n₂ heq
    have him := congrArg Complex.im heq
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      zero_add] at him
    exact Int.cast_injective (mul_left_cancel₀ hβ.ne' him)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Int.card_Icc]
  have ha_lt : (a : ℝ) < (w.im - r / 2) / β + 1 := Int.ceil_lt_add_one _
  have ha_ge : (w.im - r / 2) / β ≤ (a : ℝ) := Int.le_ceil _
  have hb_gt : (w.im + r / 2) / β - 1 < (b : ℝ) := Int.sub_one_lt_floor _
  have hb_le : (b : ℝ) ≤ (w.im + r / 2) / β := Int.floor_le _
  have hdiv : (w.im + r / 2) / β - (w.im - r / 2) / β = r / β := by
    rw [← sub_div]; congr 1; ring
  have hdiff_gt : r / β - 1 < ((b + 1 - a : ℤ) : ℝ) := by
    push_cast; linarith
  have hdiff_lt : ((b + 1 - a : ℤ) : ℝ) < r / β + 2 := by
    push_cast; linarith
  have hneg1 : (-1 : ℝ) < ((b + 1 - a : ℤ) : ℝ) := by
    have hpos : 0 ≤ r / β := by positivity
    linarith
  have hneg1z : (-1 : ℤ) < b + 1 - a := by exact_mod_cast hneg1
  have hnonneg_z : (0 : ℤ) ≤ b + 1 - a := by omega
  have htoNat : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg_z
  rw [htoNat]
  push_cast
  have hreal_lo : r / β - 1 ≤ (b : ℝ) + 1 - (a : ℝ) := by
    by_cases h0 : b + 1 - a = 0
    · have h0r : (b : ℝ) + 1 - (a : ℝ) = 0 := by
        have := congrArg (Int.cast (R := ℝ)) h0; push_cast at this; exact this
      linarith [show r / β ≤ 1 by linarith]
    · have : (1 : ℤ) ≤ b + 1 - a := by omega
      have h1 : (1 : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr this; push_cast at this; exact this
      linarith
  have hreal_hi : (b : ℝ) + 1 - (a : ℝ) ≤ r / β + 1 := by
    have hz_lt : b + 1 - a < ⌈r / β⌉ + 2 := by
      have : ((b + 1 - a : ℤ) : ℝ) < ((⌈r / β⌉ + 2 : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil (r / β)]
      exact_mod_cast this
    have hz_le : (b : ℝ) + 1 - (a : ℝ) ≤ (⌈r / β⌉ : ℝ) + 1 := by
      have := (Int.cast_le (R := ℝ)).mpr
        (Int.lt_add_one_iff.mp (by omega : b + 1 - a < ⌈r / β⌉ + 1 + 1))
      push_cast at this; exact this
    linarith [Int.ceil_lt_add_one (r / β)]
  exact ⟨hreal_lo, hreal_hi⟩

/-- Exact lower cylindrical Beurling density `D⁻(vertStripLattice x₀ β) = β⁻¹`. -/
theorem cylinderLowerBeurlingDensity_vertStripLattice {x₀ β : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hβ : 0 < β) : cylinderLowerBeurlingDensity (vertStripLattice x₀ β) = β⁻¹ := by
  have hlim : Tendsto (fun r : ℝ ↦ (cylinderMinRectCount (vertStripLattice x₀ β) r : ℝ) / r)
      atTop (𝓝 β⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r : ℝ ↦ (r / β - 1) / r) (h := fun r : ℝ ↦ (r / β + 1) / r) ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ ↦ β⁻¹ - r⁻¹) atTop (𝓝 (β⁻¹ - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne', hβ.ne']
    · have h1 : Tendsto (fun r : ℝ ↦ β⁻¹ + r⁻¹) atTop (𝓝 (β⁻¹ + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne', hβ.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine div_le_div_of_nonneg_right ?_ hr.le
      have hle : ⌈r / β - 1⌉₊ ≤ cylinderMinRectCount (vertStripLattice x₀ β) r :=
        le_cylinderMinRectCount_iff.mpr fun w _ ↦ by
          have := (ncard_vertStripLattice_inter_stripRect hx₀ hx₁ hβ w hr).1
          exact Nat.ceil_le.mpr this
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine div_le_div_of_nonneg_right ?_ hr.le
      have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
      exact (Nat.cast_le.mpr (cylinderMinRectCount_le_ncard (vertStripLattice x₀ β) r h0)).trans
        (ncard_vertStripLattice_inter_stripRect hx₀ hx₁ hβ 0 hr).2
  exact hlim.liminf_eq

/-- Exact upper cylindrical Beurling density `D⁺(vertStripLattice x₀ β) = β⁻¹`. -/
theorem cylinderUpperBeurlingDensity_vertStripLattice {x₀ β : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ < 1)
    (hβ : 0 < β) : cylinderUpperBeurlingDensity (vertStripLattice x₀ β) = β⁻¹ := by
  have hB := (isCylinderSeparated_vertStripLattice hx₀ hx₁ hβ).hasBoundedStripCounts
  have hlim : Tendsto (fun r : ℝ ↦ (cylinderMaxRectCount (vertStripLattice x₀ β) r : ℝ) / r)
      atTop (𝓝 β⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r : ℝ ↦ (r / β - 1) / r) (h := fun r : ℝ ↦ (r / β + 1) / r) ?_ ?_ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ ↦ β⁻¹ - r⁻¹) atTop (𝓝 (β⁻¹ - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne', hβ.ne']
    · have h1 : Tendsto (fun r : ℝ ↦ β⁻¹ + r⁻¹) atTop (𝓝 (β⁻¹ + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne', hβ.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine div_le_div_of_nonneg_right ?_ hr.le
      have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
      exact (ncard_vertStripLattice_inter_stripRect hx₀ hx₁ hβ 0 hr).1.trans
        (Nat.cast_le.mpr (ncard_le_cylinderMaxRectCount hB hr h0))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine div_le_div_of_nonneg_right ?_ hr.le
      have hle : cylinderMaxRectCount (vertStripLattice x₀ β) r ≤ ⌊r / β + 1⌋₊ :=
        (cylinderMaxRectCount_le_iff hB hr).mpr fun w _ ↦
          Nat.le_floor (ncard_vertStripLattice_inter_stripRect hx₀ hx₁ hβ w hr).2
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  exact hlim.limsup_eq

/-! ### 3. Beurling Subsequence Extraction and Augmentation Theorems -/

/-- **Beurling strip subsequence theorem**: if `Z` has bounded strip counts and
`α / π < cylinderLowerBeurlingDensity Z` (`0 < α`), then there exist `β > α`, `Q ≥ 0`, and an
injective sequence `ζ : ℤ → ℂ` with `Set.range ζ ⊆ Z` and
`IsUniformlyCloseToStripLattice β Q ζ`. -/
theorem exists_uniformlyClose_subseq_of_gt_lowerBeurlingDensity {Z : Set ℂ}
    (_hZ : HasBoundedStripCounts Z) {α : ℝ} (hα : 0 < α)
    (hdens : α / Real.pi < cylinderLowerBeurlingDensity Z) :
    ∃ (β Q : ℝ) (ζ : ℤ → ℂ), α < β ∧ Function.Injective ζ ∧ Set.range ζ ⊆ Z ∧
      IsUniformlyCloseToStripLattice β Q ζ := by
  classical
  let β : ℝ := (α + Real.pi * cylinderLowerBeurlingDensity Z) / 2
  have hαβ : α < β := by
    have : α < cylinderLowerBeurlingDensity Z * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hdens
    dsimp [β]; linarith
  have hβ_pos : 0 < β := hα.trans hαβ
  have hβ_lt : β / Real.pi < cylinderLowerBeurlingDensity Z := by
    rw [div_lt_iff₀ Real.pi_pos]; dsimp [β]
    have : α < cylinderLowerBeurlingDensity Z * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hdens
    linarith
  have hev : ∀ᶠ r : ℝ in atTop, β / Real.pi < (cylinderMinRectCount Z r : ℝ) / r :=
    eventually_lt_of_lt_liminf hβ_lt (hu := isBoundedUnder_ge_minRectRatio Z)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let δ₀ : ℝ := (1 / 2) * (Real.pi / β)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let M : ℕ := max 1 (Nat.ceil ((max R₀ 1 + δ₀ + 1) * (β / Real.pi)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let L : ℝ := (M : ℝ) * (Real.pi / β)
  have hL_ge : max R₀ 1 + δ₀ + 1 ≤ L := by
    have h1 : (max R₀ 1 + δ₀ + 1) * (β / Real.pi) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.pi / β)
    have hcancel : (max R₀ 1 + δ₀ + 1) * (β / Real.pi) * (Real.pi / β) =
        max R₀ 1 + δ₀ + 1 := by
      field_simp [hβ_pos.ne', Real.pi_pos.ne']
    rwa [hcancel] at h2
  let r : ℝ := L - δ₀
  have hr_ge : R₀ ≤ r := by dsimp [r]; linarith [le_max_left R₀ 1]
  have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_right R₀ 1]
  have hM_le_rect : ∀ w ∈ cylinderStrip, M ≤ (Z ∩ stripRect w r).ncard := by
    intro w hw
    have hlt := hR₀ r hr_ge
    have hmul : (β / Real.pi) * r < (cylinderMinRectCount Z r : ℝ) :=
      (lt_div_iff₀ hr_pos).mp hlt
    have hβr : (β / Real.pi) * r = (M : ℝ) - 1 / 2 := by
      dsimp [r, L, δ₀]; field_simp [hβ_pos.ne', Real.pi_pos.ne']
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hM_pos.ne'), Nat.cast_one]
    have hM_lt : ((M - 1 : ℕ) : ℝ) < (Z ∩ stripRect w r).ncard := by
      have hle_cnt : (cylinderMinRectCount Z r : ℝ) ≤ (Z ∩ stripRect w r).ncard := by
        exact_mod_cast cylinderMinRectCount_le_ncard Z r hw
      linarith
    have hM_lt_nat : M - 1 < (Z ∩ stripRect w r).ncard := by exact_mod_cast hM_lt
    omega
  let slab (m : ℤ) : Set ℂ :=
    {z ∈ cylinderStrip | (m : ℝ) * L ≤ z.im ∧ z.im < ((m + 1 : ℤ) : ℝ) * L}
  have hslab_sub : ∀ m : ℤ,
      stripRect (((((m : ℝ) * L + r / 2 : ℝ)) : ℂ) * Complex.I) r ⊆ slab m := by
    intro m z hzr
    obtain ⟨hzs, hlo, hhi⟩ := mem_stripRect_iff.mp hzr
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero] at hlo hhi
    refine ⟨hzs, by linarith, ?_⟩
    push_cast
    have : r < L := by dsimp [r]; linarith
    linarith
  have hS_ex : ∀ m : ℤ, ∃ S : Finset ℂ, (S : Set ℂ) ⊆ Z ∩ slab m ∧ S.card = M := by
    intro m
    let wm : ℂ := ((((m : ℝ) * L + r / 2 : ℝ)) : ℂ) * Complex.I
    have hwm : wm ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨by simp [wm], by simp [wm]⟩
    have hsub : Z ∩ stripRect wm r ⊆ Z ∩ slab m := inter_subset_inter_right Z (hslab_sub m)
    by_cases hfin : (Z ∩ slab m).Finite
    · have hle : M ≤ (Z ∩ slab m).ncard :=
        (hM_le_rect wm hwm).trans (Set.ncard_le_ncard hsub hfin)
      rw [Set.ncard_eq_toFinset_card _ hfin] at hle
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨S, fun x hx ↦ hfin.mem_toFinset.mp (hSsub hx), hScard⟩
    · obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hfin M
      exact ⟨S, hSsub, hScard⟩
  choose S hS_sub hS_card using hS_ex
  let enum (m : ℤ) : Fin M ≃ S m := ((S m).equivFin.trans (finCongr (hS_card m))).symm
  let ζ : ℤ → ℂ := fun k ↦
    let m : ℤ := k / (M : ℤ)
    let j : Fin M := ⟨(k % (M : ℤ)).toNat, by
      have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hmod_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hM_z.ne'
      have hmod_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hM_z
      omega⟩
    (enum m j).1
  refine ⟨β, L, ζ, hαβ, ?_, ?_, ?_⟩
  · intro k₁ k₂ heq
    let m₁ : ℤ := k₁ / (M : ℤ)
    let m₂ : ℤ := k₂ / (M : ℤ)
    have hmem1 : ζ k₁ ∈ slab m₁ := (hS_sub m₁ (enum m₁ _).2).2
    have hmem2 : ζ k₂ ∈ slab m₂ := (hS_sub m₂ (enum m₂ _).2).2
    rw [heq] at hmem1
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases lt_trichotomy m₁ m₂ with hlt | heq_m | hgt
      · have hm1_le : m₁ + 1 ≤ m₂ := hlt
        have h1 : (ζ k₂).im < ((m₁ + 1 : ℤ) : ℝ) * L := hmem1.2.2
        have h2 : ((m₁ + 1 : ℤ) : ℝ) * L ≤ (m₂ : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_le) (by positivity)
        linarith [hmem2.2.1]
      · exact hne heq_m
      · have hm2_le : m₂ + 1 ≤ m₁ := hgt
        have h1 : (ζ k₂).im < ((m₂ + 1 : ℤ) : ℝ) * L := hmem2.2.2
        have h2 : ((m₂ + 1 : ℤ) : ℝ) * L ≤ (m₁ : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm2_le) (by positivity)
        linarith [hmem1.2.1]
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hmod1_nn : 0 ≤ k₁ % (M : ℤ) := Int.emod_nonneg k₁ hM_z.ne'
    have hmod2_nn : 0 ≤ k₂ % (M : ℤ) := Int.emod_nonneg k₂ hM_z.ne'
    let j₁ : Fin M := ⟨(k₁ % (M : ℤ)).toNat, by
      have hmod_lt : k₁ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k₁ hM_z
      omega⟩
    let j₂ : Fin M := ⟨(k₂ % (M : ℤ)).toNat, by
      have hmod_lt : k₂ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k₂ hM_z
      omega⟩
    have hfin_eq : j₁ = j₂ := by
      apply (enum m₁).injective
      apply Subtype.ext
      change ((enum m₁ j₁ : S m₁) : ℂ) = ((enum m₂ j₂ : S m₂) : ℂ) at heq
      rw [← hm_eq] at heq
      exact heq
    have hmod_nat : (k₁ % (M : ℤ)).toNat = (k₂ % (M : ℤ)).toNat := congrArg Fin.val hfin_eq
    have hmod_z : k₁ % (M : ℤ) = k₂ % (M : ℤ) := by
      have := congrArg Int.ofNat hmod_nat
      simpa [Int.toNat_of_nonneg hmod1_nn, Int.toNat_of_nonneg hmod2_nn] using this
    have hk1 : (M : ℤ) * m₁ + k₁ % (M : ℤ) = k₁ := by
      have := Int.emod_def k₁ (M : ℤ); dsimp [m₁]; linarith
    have hk2 : (M : ℤ) * m₂ + k₂ % (M : ℤ) = k₂ := by
      have := Int.emod_def k₂ (M : ℤ); dsimp [m₂]; linarith
    rw [← hk1, ← hk2, hm_eq, hmod_z]
  · rintro _ ⟨k, rfl⟩
    exact (hS_sub (k / (M : ℤ)) (enum _ _).2).1
  · rw [isUniformlyCloseToStripLattice_def]
    refine ⟨hβ_pos, by positivity, fun k ↦ ?_⟩
    let m : ℤ := k / (M : ℤ)
    have hmem : ζ k ∈ slab m := (hS_sub m (enum m _).2).2
    refine ⟨hmem.1, ?_⟩
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hk_eq : (k : ℝ) = (m : ℝ) * (M : ℝ) + ((k % (M : ℤ) : ℤ) : ℝ) := by
      have hmd := Int.emod_def k (M : ℤ)
      have hcast : ((M : ℤ) * m + k % (M : ℤ) : ℤ) = k := by dsimp [m]; linarith
      have hreal : (((M : ℤ) * m + k % (M : ℤ) : ℤ) : ℝ) = (k : ℝ) := congrArg Int.cast hcast
      push_cast at hreal; linarith
    have hmod_nn : (0 : ℝ) ≤ ((k % (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg k hM_z.ne'
    have hmod_le : ((k % (M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Int.emod_lt_of_pos k hM_z).le
    have hlat_lo : (m : ℝ) * L ≤ (Real.pi / β) * (k : ℝ) := by
      rw [hk_eq, mul_add]
      have h1 : (Real.pi / β) * ((m : ℝ) * (M : ℝ)) = (m : ℝ) * L := by dsimp [L]; ring
      have h2 : 0 ≤ (Real.pi / β) * ((k % (M : ℤ) : ℤ) : ℝ) := by positivity
      linarith
    have hlat_hi : (Real.pi / β) * (k : ℝ) ≤ ((m + 1 : ℤ) : ℝ) * L := by
      rw [hk_eq, mul_add]
      have h1 : (Real.pi / β) * ((m : ℝ) * (M : ℝ)) = (m : ℝ) * L := by dsimp [L]; ring
      have h2 : (Real.pi / β) * ((k % (M : ℤ) : ℤ) : ℝ) ≤ (Real.pi / β) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hmod_le (by positivity)
      have h3 : (Real.pi / β) * (M : ℝ) = L := by dsimp [L]; ring
      push_cast; linarith
    have hz_lo : (m : ℝ) * L ≤ (ζ k).im := hmem.2.1
    have hz_hi : (ζ k).im ≤ ((m + 1 : ℤ) : ℝ) * L := hmem.2.2.le
    push_cast at hlat_hi hz_hi
    rw [abs_le]; constructor <;> linarith

/-- **Beurling strip augmentation theorem**: if `Z` is cylindrically separated and
`cylinderUpperBeurlingDensity Z < α / π` (`0 < α`), then there exist `β ∈ (0, α)`, `Q ≥ 0`, and an
injective sequence `ζ : ℤ → ℂ` with `Z ⊆ Set.range ζ`, `IsCylinderSeparated (Set.range ζ)`, and
`IsUniformlyCloseToStripLattice β Q ζ`. -/
theorem exists_uniformlyClose_superseq_of_lt_upperBeurlingDensity {Z : Set ℂ}
    (hZ : IsCylinderSeparated Z) {α : ℝ} (hα : 0 < α)
    (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) :
    ∃ (β Q : ℝ) (ζ : ℤ → ℂ), 0 < β ∧ β < α ∧ Function.Injective ζ ∧ Z ⊆ Set.range ζ ∧
      IsCylinderSeparated (Set.range ζ) ∧ IsUniformlyCloseToStripLattice β Q ζ := by
  classical
  obtain ⟨hZ_sub, hZ_ud⟩ := (isCylinderSeparated_def Z).mp hZ
  have hB : HasBoundedStripCounts Z := hZ.hasBoundedStripCounts
  let d₀ : ℝ := max 0 (cylinderUpperBeurlingDensity Z)
  have hd₀_nn : 0 ≤ d₀ := le_max_left 0 _
  have hd₀_lt : d₀ < α / Real.pi := max_lt (by positivity) hdens
  let γ : ℝ := (Real.pi * d₀ + α) / 2
  have hγ_pos : 0 < γ := by
    have : 0 ≤ Real.pi * d₀ := by positivity
    dsimp [γ]; linarith
  have hγα : γ < α := by
    have : d₀ * Real.pi < α := (lt_div_iff₀ Real.pi_pos).mp hd₀_lt
    dsimp [γ]; linarith
  have hd_lt_γ : cylinderUpperBeurlingDensity Z < γ / Real.pi := by
    refine (le_max_right 0 _).trans_lt ?_
    rw [lt_div_iff₀ Real.pi_pos]; dsimp [γ]
    have : d₀ * Real.pi < α := (lt_div_iff₀ Real.pi_pos).mp hd₀_lt
    linarith
  let β : ℝ := (γ + α) / 2
  have hγβ : γ < β := by dsimp [β]; linarith
  have hβα : β < α := by dsimp [β]; linarith
  have hβ_pos : 0 < β := hγ_pos.trans hγβ
  have hev : ∀ᶠ r : ℝ in atTop, (cylinderMaxRectCount Z r : ℝ) / r < γ / Real.pi :=
    eventually_lt_of_limsup_lt hd_lt_γ (hu := isBoundedUnder_le_maxRectRatio hB)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let M : ℕ := max 4 (Nat.ceil ((max R₀ 1 + 1) * (β / Real.pi)))
  have hM4 : 4 ≤ M := le_max_left 4 _
  have hM_pos : 0 < M := by omega
  let L : ℝ := (M : ℝ) * (Real.pi / β)
  have hL_ge : max R₀ 1 + 1 ≤ L := by
    have h1 : (max R₀ 1 + 1) * (β / Real.pi) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.pi / β)
    have hcancel : (max R₀ 1 + 1) * (β / Real.pi) * (Real.pi / β) = max R₀ 1 + 1 := by
      field_simp [hβ_pos.ne', Real.pi_pos.ne']
    rwa [hcancel] at h2
  have hL_pos : 0 < L := by linarith [le_max_right R₀ 1]
  let slab (m : ℤ) : Set ℂ :=
    {z ∈ cylinderStrip | (m : ℝ) * L ≤ z.im ∧ z.im < ((m + 1 : ℤ) : ℝ) * L}
  have hslab_sub : ∀ m : ℤ,
      slab m ⊆ stripRect (((((m : ℝ) * L + L / 2 : ℝ)) : ℂ) * Complex.I) L := by
    intro m z ⟨hzs, hlo, hhi⟩
    refine mem_stripRect_iff.mpr ⟨hzs, ?_, ?_⟩
    · simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linarith
    · simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      push_cast at hhi; linarith
  have hcard_lt : ∀ m : ℤ, (Z ∩ slab m).ncard < M := by
    intro m
    let wm : ℂ := ((((m : ℝ) * L + L / 2 : ℝ)) : ℂ) * Complex.I
    have hwm : wm ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨by simp [wm], by simp [wm]⟩
    have hfin : (Z ∩ stripRect wm L).Finite := hB.finite_inter_stripRect wm L
    have hle1 : (Z ∩ slab m).ncard ≤ (Z ∩ stripRect wm L).ncard :=
      Set.ncard_le_ncard (inter_subset_inter_right Z (hslab_sub m)) hfin
    have hle2 : (Z ∩ stripRect wm L).ncard ≤ cylinderMaxRectCount Z L :=
      ncard_le_cylinderMaxRectCount hB hL_pos hwm
    have hlt3 : (cylinderMaxRectCount Z L : ℝ) / L < γ / Real.pi :=
      hR₀ L (by linarith [le_max_left R₀ 1])
    have hlt4 : (cylinderMaxRectCount Z L : ℝ) < (M : ℝ) := by
      have h1 : (cylinderMaxRectCount Z L : ℝ) < (γ / Real.pi) * L :=
        (div_lt_iff₀ hL_pos).mp hlt3
      have h2 : (γ / Real.pi) * L < (β / Real.pi) * L :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hγβ Real.pi_pos) hL_pos
      have h3 : (β / Real.pi) * L = (M : ℝ) := by
        dsimp [L]; field_simp [hβ_pos.ne', Real.pi_pos.ne']
      linarith
    exact lt_of_le_of_lt (hle1.trans hle2) (by exact_mod_cast hlt4)
  let h : ℝ := L / ((M : ℝ) ^ 2)
  have hh_pos : 0 < h := by positivity
  let subPt (m : ℤ) (s : Fin (M ^ 2)) : ℂ :=
    ((1 / 2 : ℝ) : ℂ) +
      ((((m : ℝ) * L + ((s.1 : ℝ) + 1 / 2) * h : ℝ)) : ℂ) * Complex.I
  have hsubPt_mem : ∀ (m : ℤ) (s : Fin (M ^ 2)), subPt m s ∈ slab m := by
    intro m s
    refine ⟨mem_cylinderStrip_iff.mpr ⟨by simp [subPt], by simp [subPt]; norm_num⟩, ?_, ?_⟩
    · simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add]
      have hpos_s : 0 ≤ ((s.1 : ℝ) + 1 / 2) * h := by positivity
      linarith
    · simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add]
      have hs_lt : (s.1 : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by exact_mod_cast s.2
      have hstep : ((s.1 : ℝ) + 1 / 2) * h < L := by
        dsimp [h]
        rw [show ((s.1 : ℝ) + 1 / 2) * (L / (M : ℝ) ^ 2) =
            (((s.1 : ℝ) + 1 / 2) * L) * ((M : ℝ) ^ 2)⁻¹ by ring,
          mul_inv_lt_iff₀ (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)]
        nlinarith [show (0 : ℝ) < (M : ℝ) ^ 2 by positivity]
      push_cast; linarith
  have hclean : ∀ m : ℤ, ∃ T : Finset (Fin (M ^ 2)),
      T.card = M - (Z ∩ slab m).ncard ∧
        ∀ s ∈ T, ∀ z ∈ Z, h / 2 ≤ |z.im - (subPt m s).im| := by
    intro m
    have hfin_m : (Z ∩ slab m).Finite :=
      (hB.finite_inter_stripRect (((((m : ℝ) * L + L / 2 : ℝ)) : ℂ) * Complex.I) L).subset
        (inter_subset_inter_right Z (hslab_sub m))
    let bad : Finset (Fin (M ^ 2)) :=
      Finset.univ.filter fun s ↦ ∃ z ∈ hfin_m.toFinset, |z.im - (subPt m s).im| < h / 2
    have hbad_le : bad.card ≤ (Z ∩ slab m).ncard := by
      have hex : ∀ s ∈ bad, ∃ z ∈ hfin_m.toFinset, |z.im - (subPt m s).im| < h / 2 :=
        fun s hs ↦ (Finset.mem_filter.mp hs).2
      let f : Fin (M ^ 2) → ℂ := fun s ↦ if hs : s ∈ bad then Classical.choose (hex s hs) else 0
      have hf_mem : ∀ s ∈ bad, f s ∈ hfin_m.toFinset := fun s hs ↦ by
        simp only [f, hs, ↓reduceDIte]; exact (Classical.choose_spec (hex s hs)).1
      have hf_dist : ∀ s ∈ bad, |(f s).im - (subPt m s).im| < h / 2 := fun s hs ↦ by
        simp only [f, hs, ↓reduceDIte]; exact (Classical.choose_spec (hex s hs)).2
      have hinj : Set.InjOn f (bad : Set (Fin (M ^ 2))) := by
        intro s₁ hs₁ s₂ hs₂ hfeq
        by_contra hne
        have hs_diff : (1 : ℝ) ≤ |(s₁.1 : ℝ) - (s₂.1 : ℝ)| := by
          have : (1 : ℤ) ≤ |(s₁.1 : ℤ) - (s₂.1 : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr (fun h ↦ hne (Fin.ext (Int.ofNat.inj h))))
          exact_mod_cast this
        have him_diff : h ≤ |(subPt m s₁).im - (subPt m s₂).im| := by
          have heq : (subPt m s₁).im - (subPt m s₂).im = ((s₁.1 : ℝ) - (s₂.1 : ℝ)) * h := by
            simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one,
              mul_zero, add_zero, zero_add]; ring
          rw [heq, abs_mul, abs_of_pos hh_pos]
          nlinarith
        have htri : |(subPt m s₁).im - (subPt m s₂).im| ≤
            |(f s₁).im - (subPt m s₁).im| + |(f s₂).im - (subPt m s₂).im| := by
          rw [hfeq, show (subPt m s₁).im - (subPt m s₂).im =
            ((f s₂).im - (subPt m s₂).im) - ((f s₂).im - (subPt m s₁).im) by ring]
          linarith [abs_sub ((f s₂).im - (subPt m s₂).im) ((f s₂).im - (subPt m s₁).im)]
        linarith [hf_dist s₁ hs₁, hf_dist s₂ hs₂]
      calc bad.card ≤ hfin_m.toFinset.card := Finset.card_le_card_of_injOn f hf_mem hinj
        _ = (Z ∩ slab m).ncard := (Set.ncard_eq_toFinset_card _ hfin_m).symm
    have hcomp_ge : M - (Z ∩ slab m).ncard ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hsq : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcomp_ge
    refine ⟨T, hT_card, fun s hs z hzZ ↦ ?_⟩
    have hs_not_bad : s ∉ bad := (Finset.mem_sdiff.mp (hT_sub hs)).2
    by_cases hz_slab : z ∈ slab m
    · have hz_fin : z ∈ hfin_m.toFinset := hfin_m.mem_toFinset.mpr ⟨hzZ, hz_slab⟩
      by_contra hlt; push Not at hlt
      exact hs_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ s, z, hz_fin, hlt⟩)
    · have hzs := hZ_sub hzZ
      have him_out : z.im < (m : ℝ) * L ∨ ((m + 1 : ℤ) : ℝ) * L ≤ z.im := by
        by_contra hnot; push Not at hnot; exact hz_slab ⟨hzs, hnot.1, hnot.2⟩
      have hsp := hsubPt_mem m s
      simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add] at hsp ⊢
      rcases him_out with hlo | hhi
      · have : (0 : ℝ) ≤ (s.1 : ℝ) * h := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      · have hs_le : ((s.1 : ℝ) + 1) * h ≤ L := by
          dsimp [h]
          rw [show ((s.1 : ℝ) + 1) * (L / (M : ℝ) ^ 2) =
              (((s.1 : ℝ) + 1) * L) * ((M : ℝ) ^ 2)⁻¹ by ring,
            mul_inv_le_iff₀ (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)]
          have : ((s.1 : ℝ) + 1) ≤ (M : ℝ) ^ 2 := by exact_mod_cast s.2
          nlinarith [show (0 : ℝ) < (M : ℝ) ^ 2 by positivity]
        push_cast at hhi
        rw [abs_of_nonneg (by linarith)]; linarith
  choose T hT_card hT_sep using hclean
  let extra : Set ℂ := {w : ℂ | ∃ (m : ℤ) (s : Fin (M ^ 2)), s ∈ T m ∧ w = subPt m s}
  let Z' : Set ℂ := Z ∪ extra
  have hdisj_extra : Disjoint Z extra := by
    rw [Set.disjoint_left]; rintro z hzZ ⟨m, s, hsT, hEq⟩
    subst hEq
    have := hT_sep m s hsT _ hzZ
    simp only [sub_self, abs_zero] at this; linarith
  have hZ'_sep : IsCylinderSeparated Z' := by
    rw [isCylinderSeparated_def]
    refine ⟨union_subset hZ_sub ?_, ?_⟩
    · rintro _ ⟨m, s, _, rfl⟩; exact (hsubPt_mem m s).1
    obtain ⟨δ, hδpos, hδ⟩ := hZ_ud
    refine ⟨min δ (min (h / 2) (1 / 2)), by positivity, fun ζ₁ hζ₁ ζ₂ hζ₂ hne ↦ ?_⟩
    obtain ⟨w₁, hw₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hζ₁
    obtain ⟨w₂, hw₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hζ₂
    rcases hw₁ with hw₁Z | ⟨m₁, s₁, hs₁T, rfl⟩ <;> rcases hw₂ with hw₂Z | ⟨m₂, s₂, hs₂T, rfl⟩
    · exact (min_le_left _ _).trans
        (hδ (mem_cylinderLift_iff.mpr ⟨w₁, hw₁Z, k₁, rfl⟩)
          (mem_cylinderLift_iff.mpr ⟨w₂, hw₂Z, k₂, rfl⟩) hne)
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [dist_eq_norm]
      calc h / 2 ≤ |w₁.im - (subPt m₂ s₂).im| := hT_sep m₂ s₂ hs₂T w₁ hw₁Z
        _ = |((w₁ + (k₁ : ℂ)) - (subPt m₂ s₂ + (k₂ : ℂ))).im| := by simp
        _ ≤ ‖(w₁ + (k₁ : ℂ)) - (subPt m₂ s₂ + (k₂ : ℂ))‖ := Complex.abs_im_le_norm _
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [dist_eq_norm]
      calc h / 2 ≤ |w₂.im - (subPt m₁ s₁).im| := hT_sep m₁ s₁ hs₁T w₂ hw₂Z
        _ = |((subPt m₁ s₁ + (k₁ : ℂ)) - (w₂ + (k₂ : ℂ))).im| := by
              rw [abs_sub_comm]; simp
        _ ≤ ‖(subPt m₁ s₁ + (k₁ : ℂ)) - (w₂ + (k₂ : ℂ))‖ := Complex.abs_im_le_norm _
    · by_cases hms : m₁ = m₂ ∧ s₁ = s₂
      · obtain ⟨rfl, rfl⟩ := hms
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
        have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| :=
          by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
        refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
        calc (1 / 2 : ℝ) ≤ 1 := by norm_num
          _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
          _ = |((subPt m₁ s₁ + (k₁ : ℂ)) - (subPt m₁ s₁ + (k₂ : ℂ))).re| := by
                congr 1; simp
          _ ≤ dist (subPt m₁ s₁ + (k₁ : ℂ)) (subPt m₁ s₁ + (k₂ : ℂ)) := by
                rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
      · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        have him_diff : h ≤ |(subPt m₁ s₁).im - (subPt m₂ s₂).im| := by
          by_cases hm : m₁ = m₂
          · subst hm
            have hs_ne : s₁ ≠ s₂ := fun h ↦ hms ⟨rfl, h⟩
            have h1 : (1 : ℝ) ≤ |(s₁.1 : ℝ) - (s₂.1 : ℝ)| := by
              have : (1 : ℤ) ≤ |(s₁.1 : ℤ) - (s₂.1 : ℤ)| :=
                Int.one_le_abs (sub_ne_zero.mpr (fun h ↦ hs_ne (Fin.ext (Int.ofNat.inj h))))
              exact_mod_cast this
            have heq : (subPt m₁ s₁).im - (subPt m₁ s₂).im = ((s₁.1 : ℝ) - (s₂.1 : ℝ)) * h := by
              simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one,
                mul_zero, add_zero, zero_add]; ring
            rw [heq, abs_mul, abs_of_pos hh_pos]; nlinarith
          · have hsubPt_bds : ∀ (m : ℤ) (s : Fin (M ^ 2)),
                (m : ℝ) * L + h / 2 ≤ (subPt m s).im ∧
                  (subPt m s).im + h / 2 ≤ ((m + 1 : ℤ) : ℝ) * L := by
              intro m s
              simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one,
                mul_zero, add_zero, zero_add]
              have hs_nn : (0 : ℝ) ≤ (s.1 : ℝ) * h := by positivity
              have hs_le : ((s.1 : ℝ) + 1) * h ≤ L := by
                dsimp [h]
                rw [show ((s.1 : ℝ) + 1) * (L / (M : ℝ) ^ 2) =
                    (((s.1 : ℝ) + 1) * L) * ((M : ℝ) ^ 2)⁻¹ by ring,
                  mul_inv_le_iff₀ (show (0 : ℝ) < (M : ℝ) ^ 2 by positivity)]
                have : ((s.1 : ℝ) + 1) ≤ (M : ℝ) ^ 2 := by exact_mod_cast s.2
                nlinarith [show (0 : ℝ) < (M : ℝ) ^ 2 by positivity]
              push_cast
              exact ⟨by linarith, by linarith⟩
            rcases lt_trichotomy m₁ m₂ with hlt | heq_m | hgt
            · have hm12 : ((m₁ + 1 : ℤ) : ℝ) * L ≤ (m₂ : ℝ) * L :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hL_pos.le
              have hb1 := (hsubPt_bds m₁ s₁).2
              have hb2 := (hsubPt_bds m₂ s₂).1
              rw [abs_of_neg (by linarith)]
              linarith
            · exact absurd heq_m hm
            · have hm21 : ((m₂ + 1 : ℤ) : ℝ) * L ≤ (m₁ : ℝ) * L :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hL_pos.le
              have hb1 := (hsubPt_bds m₁ s₁).1
              have hb2 := (hsubPt_bds m₂ s₂).2
              rw [abs_of_nonneg (by linarith)]
              linarith
        calc h / 2 ≤ h := by linarith
          _ ≤ |(subPt m₁ s₁).im - (subPt m₂ s₂).im| := him_diff
          _ = |((subPt m₁ s₁ + (k₁ : ℂ)) - (subPt m₂ s₂ + (k₂ : ℂ))).im| := by simp
          _ ≤ dist (subPt m₁ s₁ + (k₁ : ℂ)) (subPt m₂ s₂ + (k₂ : ℂ)) := by
                rw [dist_eq_norm]; exact Complex.abs_im_le_norm _
  have hextra_slab : ∀ m : ℤ,
      extra ∩ slab m = (subPt m) '' (T m : Set (Fin (M ^ 2))) := by
    intro m; ext z
    simp only [extra, mem_inter_iff, mem_ofPred_eq, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨m', s, hsT, rfl⟩, hz_slab⟩
      have hm_eq : m' = m := by
        by_contra hne
        rcases lt_trichotomy m' m with hlt | heq_m | hgt
        · have : ((m' + 1 : ℤ) : ℝ) * L ≤ (m : ℝ) * L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hL_pos.le
          linarith [(hsubPt_mem m' s).2.2, hz_slab.2.1]
        · exact hne heq_m
        · have : ((m + 1 : ℤ) : ℝ) * L ≤ (m' : ℝ) * L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hL_pos.le
          linarith [(hsubPt_mem m' s).2.1, hz_slab.2.2]
      subst hm_eq; exact ⟨s, hsT, rfl⟩
    · rintro ⟨s, hsT, rfl⟩; exact ⟨⟨m, s, hsT, rfl⟩, hsubPt_mem m s⟩
  have hsubPt_inj : ∀ m : ℤ, Function.Injective (subPt m) := by
    intro m s₁ s₂ heq
    have him := congrArg Complex.im heq
    simp only [subPt, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
      add_zero, zero_add] at him
    have h1 : (s₁.1 : ℝ) = (s₂.1 : ℝ) := by
      have := mul_right_cancel₀ hh_pos.ne'
        (by linarith : ((s₁.1 : ℝ) + 1 / 2) * h = ((s₂.1 : ℝ) + 1 / 2) * h)
      linarith
    exact Fin.ext (Nat.cast_injective h1)
  have hZ'_card : ∀ m : ℤ, (Z' ∩ slab m).ncard = M := by
    intro m
    have hfin1 : (Z ∩ slab m).Finite :=
      (hB.finite_inter_stripRect (((((m : ℝ) * L + L / 2 : ℝ)) : ℂ) * Complex.I) L).subset
        (inter_subset_inter_right Z (hslab_sub m))
    have hfin2 : (extra ∩ slab m).Finite := by
      rw [hextra_slab]; exact (T m).finite_toSet.image _
    rw [show Z' ∩ slab m = (Z ∩ slab m) ∪ (extra ∩ slab m) by ext z; simp [Z', or_and_right],
      Set.ncard_union_eq (hdisj_extra.mono inter_subset_left inter_subset_left) hfin1 hfin2,
      hextra_slab, Set.ncard_image_of_injective _ (hsubPt_inj m), Set.ncard_coe_finset, hT_card m]
    exact Nat.add_sub_of_le (hcard_lt m).le
  have hZ'_fin : ∀ m : ℤ, (Z' ∩ slab m).Finite := fun m ↦
    (hZ'_sep.hasBoundedStripCounts.finite_inter_stripRect
      (((((m : ℝ) * L + L / 2 : ℝ)) : ℂ) * Complex.I) L).subset
      (inter_subset_inter_right Z' (hslab_sub m))
  let enum (m : ℤ) : Fin M ≃ ↑(Z' ∩ slab m) :=
    ((hZ'_fin m).equivFin.trans (finCongr (hZ'_card m))).symm
  let ζ : ℤ → ℂ := fun k ↦
    let m : ℤ := k / (M : ℤ)
    let j : Fin M := ⟨(k % (M : ℤ)).toNat, by
      have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hmod_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hM_z.ne'
      have hmod_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hM_z
      omega⟩
    (enum m j).1
  have hrange : Set.range ζ = Z' := by
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact (enum _ _).2.1
    · intro hzZ'
      have hzs : z ∈ cylinderStrip := ((isCylinderSeparated_def Z').mp hZ'_sep).1 hzZ'
      let m : ℤ := ⌊z.im / L⌋
      have hz_slab : z ∈ slab m := by
        refine ⟨hzs, ?_, ?_⟩
        · exact (le_div_iff₀ hL_pos).mp (Int.floor_le (z.im / L))
        · push_cast; exact (div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one (z.im / L))
      let j : Fin M := (enum m).symm ⟨z, hzZ', hz_slab⟩
      refine ⟨(M : ℤ) * m + (j.1 : ℤ), ?_⟩
      have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hdiv : ((M : ℤ) * m + (j.1 : ℤ)) / (M : ℤ) = m := by
        rw [Int.mul_add_ediv_left m (j.1 : ℤ) hM_z.ne',
          Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.2), add_zero]
      have hmod : (((M : ℤ) * m + (j.1 : ℤ)) % (M : ℤ)).toNat = j.1 := by
        rw [Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2), Int.toNat_natCast]
      let j' : Fin M := ⟨(((M : ℤ) * m + (j.1 : ℤ)) % (M : ℤ)).toNat, by
        have hmod_lt : ((M : ℤ) * m + (j.1 : ℤ)) % (M : ℤ) < (M : ℤ) :=
          Int.emod_lt_of_pos _ hM_z
        omega⟩
      have hj_eq : j' = j := Fin.ext hmod
      change ((enum (((M : ℤ) * m + (j.1 : ℤ)) / (M : ℤ)) j' : ↑(Z' ∩ slab _)) : ℂ) = z
      rw [hj_eq]
      revert hdiv
      generalize ((M : ℤ) * m + (j.1 : ℤ)) / (M : ℤ) = m'
      rintro rfl
      exact congrArg Subtype.val (Equiv.apply_symm_apply (enum m) ⟨z, hzZ', hz_slab⟩)
  refine ⟨β, L, ζ, hβ_pos, hβα, ?_, hrange ▸ subset_union_left, hrange ▸ hZ'_sep, ?_⟩
  · intro k₁ k₂ heq
    let m₁ : ℤ := k₁ / (M : ℤ)
    let m₂ : ℤ := k₂ / (M : ℤ)
    have hmem1 : ζ k₁ ∈ slab m₁ := (enum m₁ _).2.2
    have hmem2 : ζ k₂ ∈ slab m₂ := (enum m₂ _).2.2
    rw [heq] at hmem1
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases lt_trichotomy m₁ m₂ with hlt | heq_m | hgt
      · have h2 : ((m₁ + 1 : ℤ) : ℝ) * L ≤ (m₂ : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        linarith [hmem1.2.2, hmem2.2.1]
      · exact hne heq_m
      · have h2 : ((m₂ + 1 : ℤ) : ℝ) * L ≤ (m₁ : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) (by positivity)
        linarith [hmem2.2.2, hmem1.2.1]
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hmod1_nn : 0 ≤ k₁ % (M : ℤ) := Int.emod_nonneg k₁ hM_z.ne'
    have hmod2_nn : 0 ≤ k₂ % (M : ℤ) := Int.emod_nonneg k₂ hM_z.ne'
    let j₁ : Fin M := ⟨(k₁ % (M : ℤ)).toNat, by
      have hmod_lt : k₁ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k₁ hM_z
      omega⟩
    let j₂ : Fin M := ⟨(k₂ % (M : ℤ)).toNat, by
      have hmod_lt : k₂ % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k₂ hM_z
      omega⟩
    have hfin_eq : j₁ = j₂ := by
      apply (enum m₁).injective
      apply Subtype.ext
      change ((enum m₁ j₁ : ↑(Z' ∩ slab m₁)) : ℂ) = ((enum m₂ j₂ : ↑(Z' ∩ slab m₂)) : ℂ) at heq
      rw [← hm_eq] at heq
      exact heq
    have hmod_nat : (k₁ % (M : ℤ)).toNat = (k₂ % (M : ℤ)).toNat := congrArg Fin.val hfin_eq
    have hmod_z : k₁ % (M : ℤ) = k₂ % (M : ℤ) := by
      have := congrArg Int.ofNat hmod_nat
      simpa [Int.toNat_of_nonneg hmod1_nn, Int.toNat_of_nonneg hmod2_nn] using this
    have hk1 : (M : ℤ) * m₁ + k₁ % (M : ℤ) = k₁ := by
      have := Int.emod_def k₁ (M : ℤ); dsimp [m₁]; linarith
    have hk2 : (M : ℤ) * m₂ + k₂ % (M : ℤ) = k₂ := by
      have := Int.emod_def k₂ (M : ℤ); dsimp [m₂]; linarith
    rw [← hk1, ← hk2, hm_eq, hmod_z]
  · rw [isUniformlyCloseToStripLattice_def]
    refine ⟨hβ_pos, by positivity, fun k ↦ ?_⟩
    let m : ℤ := k / (M : ℤ)
    have hmem : ζ k ∈ slab m := (enum m _).2.2
    refine ⟨hmem.1, ?_⟩
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hk_eq : (k : ℝ) = (m : ℝ) * (M : ℝ) + ((k % (M : ℤ) : ℤ) : ℝ) := by
      have hmd := Int.emod_def k (M : ℤ)
      have hcast : ((M : ℤ) * m + k % (M : ℤ) : ℤ) = k := by dsimp [m]; linarith
      have hreal : (((M : ℤ) * m + k % (M : ℤ) : ℤ) : ℝ) = (k : ℝ) := congrArg Int.cast hcast
      push_cast at hreal; linarith
    have hmod_nn : (0 : ℝ) ≤ ((k % (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg k hM_z.ne'
    have hmod_le : ((k % (M : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Int.emod_lt_of_pos k hM_z).le
    have hlat_lo : (m : ℝ) * L ≤ (Real.pi / β) * (k : ℝ) := by
      rw [hk_eq, mul_add]
      have h1 : (Real.pi / β) * ((m : ℝ) * (M : ℝ)) = (m : ℝ) * L := by dsimp [L]; ring
      have h2 : 0 ≤ (Real.pi / β) * ((k % (M : ℤ) : ℤ) : ℝ) := by positivity
      linarith
    have hlat_hi : (Real.pi / β) * (k : ℝ) ≤ ((m + 1 : ℤ) : ℝ) * L := by
      rw [hk_eq, mul_add]
      have h1 : (Real.pi / β) * ((m : ℝ) * (M : ℝ)) = (m : ℝ) * L := by dsimp [L]; ring
      have h2 : (Real.pi / β) * ((k % (M : ℤ) : ℤ) : ℝ) ≤ (Real.pi / β) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hmod_le (by positivity)
      have h3 : (Real.pi / β) * (M : ℝ) = L := by dsimp [L]; ring
      push_cast; linarith
    have hz_lo : (m : ℝ) * L ≤ (ζ k).im := hmem.2.1
    have hz_hi : (ζ k).im ≤ ((m + 1 : ℤ) : ℝ) * L := hmem.2.2.le
    push_cast at hlat_hi hz_hi
    rw [abs_le]; constructor <;> linarith

end Papers.arxiv_2412_21094
