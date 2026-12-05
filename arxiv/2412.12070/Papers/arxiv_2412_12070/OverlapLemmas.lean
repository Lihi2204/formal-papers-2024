module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Periodic Rectangles, Annuli, and Overlap Estimates (§2.4)

This module develops the geometric and arithmetic overlap estimates underlying the Lebesgue
second-moment bound in Section 2.4 of Chow–Yu, *Simultaneous and multiplicative Diophantine
approximation on missing-digit fractals* (`arXiv:2412.12070`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **1D and $k$D periodic intervals and annuli (`ball1D`, `annulus1D`, `approxRect`,
   `approxAnnulus`)**: measurability and exact product-measure identities
   (`unitCubeLebesgue_approxRect`, `unitCubeLebesgue_approxAnnulus`).
2. **Elementary Pollington–Vaughan 1D and $k$D overlap bounds**: pairwise intersection measure
   upper bounds `volume_ball1D_inter_le`, `volume_annulus1D_inter_le`,
   `unitCubeLebesgue_approxRect_inter_le`, and `unitCubeLebesgue_approxAnnulus_inter_le`.
3. **Dyadic GCD sums and multiplicative box overlap sum**: `dyadic_gcd_pow_sum_le`,
   `offdiag_interval_gcd_pow_sum_le`, `dyadic_gcd_div_pow_sum_le`,
   `offdiag_interval_gcd_div_pow_sum_le`, `dyadicBoxSide`, `prod_dyadicBoxSide`, and
   `sum_prod_min_dyadic_rpow_le`.

## Main declarations

- `Papers.arxiv_2412_12070.ball1D`, `Papers.arxiv_2412_12070.annulus1D`,
  `Papers.arxiv_2412_12070.approxRect`, `Papers.arxiv_2412_12070.approxAnnulus`.
- `Papers.arxiv_2412_12070.unitCubeLebesgue_approxRect`,
  `Papers.arxiv_2412_12070.unitCubeLebesgue_approxAnnulus`.
- `Papers.arxiv_2412_12070.volume_ball1D_inter_le`,
  `Papers.arxiv_2412_12070.volume_annulus1D_inter_le`,
  `Papers.arxiv_2412_12070.unitCubeLebesgue_approxRect_inter_le`,
  `Papers.arxiv_2412_12070.unitCubeLebesgue_approxAnnulus_inter_le`.
- `Papers.arxiv_2412_12070.dyadic_gcd_pow_sum_le`,
  `Papers.arxiv_2412_12070.offdiag_interval_gcd_pow_sum_le`,
  `Papers.arxiv_2412_12070.dyadic_gcd_div_pow_sum_le`,
  `Papers.arxiv_2412_12070.offdiag_interval_gcd_div_pow_sum_le`,
  `Papers.arxiv_2412_12070.dyadicBoxSide`, `Papers.arxiv_2412_12070.prod_dyadicBoxSide`,
  `Papers.arxiv_2412_12070.sum_prod_min_dyadic_rpow_le`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1083–1297 (§2.4
`\label{sec: rectangle}`, definitions of $A_n(\mathbf{d})$ and $A_n^\circ(\mathbf{d})$, and
the Lebesgue second-moment estimate `\label{LebesgueEstimate}`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### 1D and $k$D periodic intervals and annuli -/

/-- One-dimensional periodic approximation interval $\{x \in [0, 1] : \|n x - y\| < n d\}$. -/
@[expose] def ball1D (y : ℝ) (n : ℕ) (d : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d}

/-- One-dimensional periodic approximation annulus
$\{x \in [0, 1] : n d / 2 < \|n x - y\| < n d\}$. -/
@[expose] def annulus1D (y : ℝ) (n : ℕ) (d : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 |
    (n : ℝ) * d / 2 < Real.distInt ((n : ℝ) * x - y) ∧
      Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d}

/-- $k$-dimensional periodic approximation rectangle
$A_n(\mathbf{d}) = \{\mathbf{x} \in [0, 1]^k : \|n x_j - y_j\| < n d_j\;\forall j\}$. -/
@[expose] def approxRect {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x ∈ Set.Icc (0 : Fin k → ℝ) 1 | ∀ j, Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) * d j}

/-- $k$-dimensional periodic approximation annulus
$A_n^\circ(\mathbf{d}) =
\{\mathbf{x} \in [0, 1]^k : n d_j / 2 < \|n x_j - y_j\| < n d_j\;\forall j\}$. -/
@[expose] def approxAnnulus {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {x ∈ Set.Icc (0 : Fin k → ℝ) 1 |
    ∀ j, (n : ℝ) * d j / 2 < Real.distInt ((n : ℝ) * x j - y j) ∧
      Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) * d j}

/-- Membership characterization for `approxRect`. -/
theorem mem_approxRect_iff {k : ℕ} {y : Fin k → ℝ} {n : ℕ} {d : Fin k → ℝ} {x : Fin k → ℝ} :
    x ∈ approxRect y n d ↔
      x ∈ Set.Icc (0 : Fin k → ℝ) 1 ∧ ∀ j, Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) * d j :=
  Iff.rfl

/-- Borel measurability of `ball1D`. -/
theorem measurableSet_ball1D (y : ℝ) (n : ℕ) (d : ℝ) : MeasurableSet (ball1D y n d) :=
  have hc : Continuous (fun x : ℝ ↦ Real.distInt ((n : ℝ) * x - y)) := by fun_prop
  isClosed_Icc.measurableSet.inter (isOpen_Iio.preimage hc).measurableSet

/-- Borel measurability of `annulus1D`. -/
theorem measurableSet_annulus1D (y : ℝ) (n : ℕ) (d : ℝ) : MeasurableSet (annulus1D y n d) :=
  have hc : Continuous (fun x : ℝ ↦ Real.distInt ((n : ℝ) * x - y)) := by fun_prop
  isClosed_Icc.measurableSet.inter
    ((isOpen_Ioi.preimage hc).measurableSet.inter (isOpen_Iio.preimage hc).measurableSet)

/-- Product decomposition of `approxRect`. -/
theorem approxRect_eq_pi {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) :
    approxRect y n d = Set.pi Set.univ (fun j ↦ ball1D (y j) n (d j)) := by
  ext x; simp only [approxRect, ball1D, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  exact ⟨fun ⟨⟨h0, h1⟩, hd⟩ j ↦ ⟨⟨h0 j, h1 j⟩, hd j⟩,
    fun h ↦ ⟨⟨fun j ↦ (h j).1.1, fun j ↦ (h j).1.2⟩, fun j ↦ (h j).2⟩⟩

/-- Product decomposition of `approxAnnulus`. -/
theorem approxAnnulus_eq_pi {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) :
    approxAnnulus y n d = Set.pi Set.univ (fun j ↦ annulus1D (y j) n (d j)) := by
  ext x; simp only [approxAnnulus, annulus1D, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_pi,
    Set.mem_univ, forall_true_left]
  exact ⟨fun ⟨⟨h0, h1⟩, hd⟩ j ↦ ⟨⟨h0 j, h1 j⟩, hd j⟩,
    fun h ↦ ⟨⟨fun j ↦ (h j).1.1, fun j ↦ (h j).1.2⟩, fun j ↦ (h j).2⟩⟩

/-- Borel measurability of `approxRect`. -/
theorem measurableSet_approxRect {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) :
    MeasurableSet (approxRect y n d) :=
  approxRect_eq_pi y n d ▸ MeasurableSet.univ_pi fun j ↦ measurableSet_ball1D (y j) n (d j)

/-- Borel measurability of `approxAnnulus`. -/
theorem measurableSet_approxAnnulus {k : ℕ} (y : Fin k → ℝ) (n : ℕ) (d : Fin k → ℝ) :
    MeasurableSet (approxAnnulus y n d) :=
  approxAnnulus_eq_pi y n d ▸ MeasurableSet.univ_pi fun j ↦ measurableSet_annulus1D (y j) n (d j)

private lemma unitCubeLebesgue_pi_of_subset_Icc {k : ℕ} (S : Fin k → Set ℝ)
    (hS_meas : ∀ j, MeasurableSet (S j)) (hS : ∀ j, S j ⊆ Set.Icc (0 : ℝ) 1) :
    unitCubeLebesgue k (Set.pi Set.univ S) = ∏ j : Fin k, volume (S j) := by
  have hsub : Set.pi Set.univ S ⊆ Set.Icc (0 : Fin k → ℝ) 1 := fun x hx ↦
    ⟨fun j ↦ (hS j (hx j (Set.mem_univ j))).1, fun j ↦ (hS j (hx j (Set.mem_univ j))).2⟩
  rw [unitCubeLebesgue_def, Measure.restrict_apply (MeasurableSet.univ_pi hS_meas),
    Set.inter_eq_left.mpr hsub]
  exact Measure.pi_pi (fun _ : Fin k ↦ (volume : Measure ℝ)) S

/-! ### Exact 1D and $k$D volumes of periodic balls and annuli -/

private lemma volume_Ico_periodic_Ioo (c L : ℝ) (_hL0 : 0 < L) (hL1 : L ≤ 1) :
    volume ({u ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo c (c + L)}) =
      ENNReal.ofReal L := by
  let S : Set ℝ := {u ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo c (c + L)}
  let B : Set ℝ := Set.Ioo c (c + L)
  let piece : ℤ → Set ℝ := fun k ↦ B ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (piece k₁) (piece k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro v ⟨⟨_, hv1⟩, ⟨_, hv2⟩⟩
    rw [Set.mem_Ico] at hv1 hv2
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hv1.2, hv2.1, (by exact_mod_cast h : (k₁ : ℝ) + 1 ≤ k₂)]
    · linarith [hv1.1, hv2.2, (by exact_mod_cast h : (k₂ : ℝ) + 1 ≤ k₁)]
  have hmeas : ∀ k : ℤ, MeasurableSet (piece k) := fun _ ↦ measurableSet_Ioo.inter measurableSet_Ico
  have hB_union : B = ⋃ k : ℤ, piece k := by
    ext v; simp only [piece, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    exact ⟨fun hv ↦ ⟨⌊v⌋, hv, Int.floor_le v, Int.lt_floor_add_one v⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hS_union : S = ⋃ k : ℤ, (fun v : ℝ ↦ v - (k : ℝ)) '' piece k := by
    ext u; simp only [S, piece, B, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo, Set.mem_iUnion,
      Set.mem_image, Set.mem_inter_iff]
    refine ⟨fun ⟨⟨hu0, hu1⟩, z, hz1, hz2⟩ ↦ ⟨-z, u - (z : ℝ),
        ⟨⟨hz1, hz2⟩, by push_cast; linarith, by push_cast; linarith⟩, by push_cast; ring⟩,
      fun ⟨k, v, ⟨⟨_, _⟩, _, _⟩, huv⟩ ↦ ?_⟩
    subst huv
    exact ⟨⟨by linarith, by linarith⟩, -k, by push_cast; linarith, by push_cast; linarith⟩
  have hS_disj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint ((fun v : ℝ ↦ v - (k₁ : ℝ)) '' piece k₁)
      ((fun v : ℝ ↦ v - (k₂ : ℝ)) '' piece k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro u ⟨⟨v₁, ⟨hv₁B, _⟩, rfl⟩, ⟨v₂, ⟨hv₂B, _⟩, hv12⟩⟩
    rw [Set.mem_Ioo] at hv₁B hv₂B
    have habs_lt : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by
      rw [show ((k₁ - k₂ : ℤ) : ℝ) = v₁ - v₂ by push_cast; linarith, abs_lt]
      exact ⟨by linarith [hv₁B.1, hv₂B.2], by linarith [hv₁B.2, hv₂B.1]⟩
    rw [← Int.cast_abs] at habs_lt
    exact hne (sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast habs_lt)))
  have himg_eq : ∀ k : ℤ, (fun v : ℝ ↦ v - (k : ℝ)) '' piece k =
      (fun u : ℝ ↦ u + (k : ℝ)) ⁻¹' piece k := fun k ↦ by ext u; simp [sub_eq_iff_eq_add]
  have hS_meas : ∀ k : ℤ, MeasurableSet ((fun v : ℝ ↦ v - (k : ℝ)) '' piece k) := fun k ↦ by
    rw [himg_eq k]; exact (measurable_id.add_const _) (hmeas k)
  calc volume S = ∑' k : ℤ, volume ((fun v : ℝ ↦ v - (k : ℝ)) '' piece k) := by
        rw [hS_union, measure_iUnion hS_disj hS_meas]
    _ = ∑' k : ℤ, volume (piece k) := by
        congr 1; funext k; rw [himg_eq k, measure_preimage_add_right]
    _ = volume B := by rw [← measure_iUnion hdisj hmeas, ← hB_union]
    _ = ENNReal.ofReal L := by rw [Real.volume_Ioo]; congr 1; ring

private lemma volume_distInt_sub_lt_inter_Ico_eq (y r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    volume ({u ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (u - y) < r}) = ENNReal.ofReal (2 * r) := by
  have heq : {u ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (u - y) < r} =
      {u ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo (y - r) (y - r + 2 * r)} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]; intro _
    refine ⟨fun hd ↦ ⟨round (u - y), ?_, ?_⟩, fun ⟨z, hz1, hz2⟩ ↦
      (Real.distInt_le_abs_sub_int (u - y) z).trans_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    · rw [Real.distInt_def, abs_lt] at hd; linarith [hd.1]
    · rw [Real.distInt_def, abs_lt] at hd; linarith [hd.2]
  rw [heq]; exact volume_Ico_periodic_Ioo (y - r) (2 * r) (by positivity) (by linarith)

private lemma Ico_eq_biUnion_div {a : ℕ} (ha : 1 ≤ a) :
    Set.Ico (0 : ℝ) 1 =
      ⋃ p ∈ Finset.range a, Set.Ico ((p : ℝ) / (a : ℝ)) (((p : ℝ) + 1) / (a : ℝ)) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  ext x; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, fun ⟨p, hp, hp0, hp1⟩ ↦ ?_⟩
  · let k : ℤ := ⌊(a : ℝ) * x⌋
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg haR.le hx0)
    have hka : k < a := Int.floor_lt.mpr (by exact_mod_cast (mul_lt_of_lt_one_right haR hx1))
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    exact ⟨k.toNat, by omega, by rw [div_le_iff₀ haR, hcast, mul_comm]; exact Int.floor_le _,
      by rw [lt_div_iff₀ haR, hcast, mul_comm]; exact Int.lt_floor_add_one _⟩
  · exact ⟨(by positivity : 0 ≤ (p : ℝ) / (a : ℝ)).trans hp0,
      hp1.trans_le ((div_le_one haR).mpr (by exact_mod_cast (show p + 1 ≤ a by omega)))⟩

private lemma pairwiseDisjoint_Ico_div (a : ℕ) :
    (Finset.range a : Set ℕ).PairwiseDisjoint
      (fun p : ℕ ↦ Set.Ico ((p : ℝ) / (a : ℝ)) (((p : ℝ) + 1) / (a : ℝ))) := by
  intro p₁ _ p₂ _ hne
  change Disjoint (Set.Ico ((p₁ : ℝ) / (a : ℝ)) (((p₁ : ℝ) + 1) / (a : ℝ)))
    (Set.Ico ((p₂ : ℝ) / (a : ℝ)) (((p₂ : ℝ) + 1) / (a : ℝ)))
  rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩; simp only [Set.mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((p₁ : ℝ) + 1) / (a : ℝ) ≤ (p₂ : ℝ) / (a : ℝ) := by
      gcongr; exact_mod_cast (show p₁ + 1 ≤ p₂ by omega)
    linarith [hx₁.2, hx₂.1]
  · have : ((p₂ : ℝ) + 1) / (a : ℝ) ≤ (p₁ : ℝ) / (a : ℝ) := by
      gcongr; exact_mod_cast (show p₂ + 1 ≤ p₁ by omega)
    linarith [hx₁.1, hx₂.2]

/-- Exact Lebesgue measure of `ball1D y n d` when `1 ≤ n`, `0 < d`, and `n * d ≤ 1 / 2`. -/
theorem volume_ball1D (y : ℝ) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : 0 < d)
    (hd1 : (n : ℝ) * d ≤ 1 / 2) :
    volume (ball1D y n d) = ENNReal.ofReal (2 * (n : ℝ) * d) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let B₀ : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d}
  have hae : ball1D y n d =ᵐ[volume] B₀ := by
    have hdiff : ball1D y n d \ B₀ ⊆ {1} := fun x ⟨hx1, hx2⟩ ↦ by
      simp only [ball1D, B₀, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico] at hx1 hx2
      exact Set.mem_singleton_iff.mpr
        (le_antisymm hx1.1.2 (not_lt.mp fun hlt ↦ hx2 ⟨⟨hx1.1.1, hlt⟩, hx1.2⟩))
    have hdiff2 : B₀ \ ball1D y n d = ∅ := by
      ext x; simp only [ball1D, B₀, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨⟨h0, h1⟩, hd⟩ hnot; exact hnot ⟨h0, h1.le⟩ hd
    rw [ae_eq_set]; exact ⟨measure_mono_null hdiff (measure_singleton 1), by simp [hdiff2]⟩
  let S : Set ℝ := {u ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (u - y) < (n : ℝ) * d}
  let P : ℕ → Set ℝ := fun j ↦ (fun x : ℝ ↦ (n : ℝ) * x - (j : ℝ)) ⁻¹' S
  have hB₀_union : B₀ = ⋃ j ∈ Finset.range n, P j := by
    ext x; simp only [B₀, P, S, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_iUnion, Finset.mem_range,
      Set.mem_preimage]
    refine ⟨fun ⟨⟨hx0, hx1⟩, hdist⟩ ↦ ?_, fun ⟨j, hj, ⟨hu0, hu1⟩, hdist⟩ ↦ ?_⟩
    · let k : ℤ := ⌊(n : ℝ) * x⌋
      have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg hnR.le hx0)
      have hkn : k < n := Int.floor_lt.mpr (by exact_mod_cast (mul_lt_of_lt_one_right hnR hx1))
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
      refine ⟨k.toNat, by omega, ⟨by rw [hcast, sub_nonneg]; exact Int.floor_le _,
        by rw [hcast, sub_lt_iff_lt_add']; exact Int.lt_floor_add_one _⟩, ?_⟩
      rwa [show (n : ℝ) * x - (k.toNat : ℝ) - y = ((n : ℝ) * x - y) - ((k.toNat : ℤ) : ℝ) by
        push_cast; ring, Real.distInt_sub_intCast]
    · have hj1_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
      refine ⟨⟨nonneg_of_mul_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hnR,
        (mul_lt_mul_iff_of_pos_left hnR).mp (by linarith)⟩, ?_⟩
      rwa [show (n : ℝ) * x - (j : ℝ) - y = ((n : ℝ) * x - y) - ((j : ℤ) : ℝ) by
        push_cast; ring, Real.distInt_sub_intCast] at hdist
  have hP_disj : (Finset.range n : Set ℕ).PairwiseDisjoint P := by
    intro j₁ _ j₂ _ hne; change Disjoint (P j₁) (P j₂); rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
    simp only [P, S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ j₂ by omega)
      linarith [hx₁.1.2, hx₂.1.1]
    · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast (show j₂ + 1 ≤ j₁ by omega)
      linarith [hx₁.1.1, hx₂.1.2]
  have hcont : Continuous (fun u : ℝ ↦ Real.distInt (u - y)) := by fun_prop
  have hP_meas : ∀ j ∈ Finset.range n, MeasurableSet (P j) := fun j _ ↦
    ((measurable_id.const_mul (n : ℝ)).sub_const (j : ℝ))
      (measurableSet_Ico.inter (isOpen_Iio.preimage hcont).measurableSet)
  have hP_vol : ∀ j : ℕ, volume (P j) = ENNReal.ofReal ((n : ℝ)⁻¹) * volume S := fun j ↦ by
    have hcomp : P j = ((n : ℝ) • ·) ⁻¹' ((fun u : ℝ ↦ u - (j : ℝ)) ⁻¹' S) := by
      ext x; simp [P, smul_eq_mul]
    rw [hcomp, Measure.addHaar_preimage_smul volume hnR.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hnR)]; congr 1; simp [sub_eq_add_neg]
  calc volume (ball1D y n d) = ∑ j ∈ Finset.range n, volume (P j) := by
        rw [measure_congr hae, hB₀_union, measure_biUnion_finset hP_disj hP_meas]
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal ((n : ℝ)⁻¹) * volume S) := by
        simp [hP_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = volume S := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnR.le,
          mul_inv_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (2 * ((n : ℝ) * d)) :=
        volume_distInt_sub_lt_inter_Ico_eq y ((n : ℝ) * d) (mul_pos hnR hd0) hd1
    _ = ENNReal.ofReal (2 * (n : ℝ) * d) := by ring_nf

/-- Exact Lebesgue measure of `annulus1D y n d` when `1 ≤ n`, `0 < d`, and `n * d ≤ 1 / 2`. -/
theorem volume_annulus1D (y : ℝ) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : 0 < d)
    (hd1 : (n : ℝ) * d ≤ 1 / 2) :
    volume (annulus1D y n d) = ENNReal.ofReal ((n : ℝ) * d) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | Real.distInt ((n : ℝ) * x - y) = (n : ℝ) * d / 2}
  have hE_null : volume E = 0 := by
    let lo : ℤ := ⌊-y - (n : ℝ) * d / 2⌋ - 1; let hi : ℤ := ⌈(n : ℝ) - y + (n : ℝ) * d / 2⌉ + 1
    have hsub : E ⊆ ⋃ m ∈ Finset.Icc lo hi,
        ({((m : ℝ) + y + (n : ℝ) * d / 2) / (n : ℝ)} ∪
          {((m : ℝ) + y - (n : ℝ) * d / 2) / (n : ℝ)}) := by
      intro x ⟨⟨hx0, hx1⟩, hdist⟩
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((n : ℝ) * x - y); rw [hdist] at hm
      have hm_lo : -y - (n : ℝ) * d / 2 ≤ (m : ℝ) := by
        rcases (abs_eq (by positivity : 0 ≤ (n : ℝ) * d / 2)).mp hm.symm with h | h <;> nlinarith
      have hm_hi : (m : ℝ) ≤ (n : ℝ) - y + (n : ℝ) * d / 2 := by
        rcases (abs_eq (by positivity : 0 ≤ (n : ℝ) * d / 2)).mp hm.symm with h | h <;> nlinarith
      refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 := Int.floor_le (-y - (n : ℝ) * d / 2)
        have hcast : ((⌊-y - (n : ℝ) * d / 2⌋ - 1 : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
        exact_mod_cast hcast
      · have hcl : m ≤ ⌈(n : ℝ) - y + (n : ℝ) * d / 2⌉ := by
          exact_mod_cast hm_hi.trans (Int.le_ceil _)
        dsimp only [hi]; omega
      · rcases (abs_eq (by positivity : 0 ≤ (n : ℝ) * d / 2)).mp hm.symm with h | h
        · left; simp only [Set.mem_singleton_iff]; field_simp [hnR.ne']; linarith
        · right; simp only [Set.mem_singleton_iff]; field_simp [hnR.ne']; linarith
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      fun m _ ↦ measure_union_null (measure_singleton _) (measure_singleton _))
  have hunion : ball1D y n d = (ball1D y n (d / 2) ∪ E) ∪ annulus1D y n d := by
    ext x; simp only [ball1D, annulus1D, E, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy (Real.distInt ((n : ℝ) * x - y)) ((n : ℝ) * d / 2) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hx, by linarith⟩)
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h3, hlt⟩
    · rintro ((⟨hx, hlt⟩ | ⟨hx, heq⟩) | ⟨hx, _, hlt⟩)
      · exact ⟨hx, by linarith [mul_pos hnR hd0]⟩
      · exact ⟨hx, by linarith [mul_pos hnR hd0]⟩
      · exact ⟨hx, hlt⟩
  have hdisj : Disjoint (ball1D y n (d / 2) ∪ E) (annulus1D y n d) := by
    rw [Set.disjoint_iff]; rintro x ⟨h1 | h2, h3⟩
    · simp only [ball1D, annulus1D, Set.mem_ofPred_eq] at h1 h3; linarith
    · simp only [E, annulus1D, Set.mem_ofPred_eq] at h2 h3; linarith
  have hvol_half : volume (ball1D y n (d / 2)) = ENNReal.ofReal ((n : ℝ) * d) := by
    convert volume_ball1D y hn (half_pos hd0) (by linarith) using 2; ring
  have hsum : ENNReal.ofReal ((n : ℝ) * d) + ENNReal.ofReal ((n : ℝ) * d) =
      ENNReal.ofReal ((n : ℝ) * d) + volume (annulus1D y n d) := calc
    _ = ENNReal.ofReal (2 * (n : ℝ) * d) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ = volume (ball1D y n (d / 2) ∪ E) + volume (annulus1D y n d) := by
          rw [← volume_ball1D y hn hd0 hd1, hunion,
            measure_union hdisj (measurableSet_annulus1D y n d)]
    _ = ENNReal.ofReal ((n : ℝ) * d) + volume (annulus1D y n d) := by
          rw [← hvol_half]; congr 1
          exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hE_null, add_zero]))
            (measure_mono Set.subset_union_left)
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum.symm

/-- Exact unit-cube Lebesgue measure of `approxRect y n d`. -/
theorem unitCubeLebesgue_approxRect {k : ℕ} (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {d : Fin k → ℝ} (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, (n : ℝ) * d j ≤ 1 / 2) :
    unitCubeLebesgue k (approxRect y n d) = ENNReal.ofReal (∏ j : Fin k, 2 * (n : ℝ) * d j) := by
  rw [approxRect_eq_pi, unitCubeLebesgue_pi_of_subset_Icc _
    (fun j ↦ measurableSet_ball1D (y j) n (d j)) (fun _ _ hx ↦ hx.1)]
  simp_rw [fun j ↦ volume_ball1D (y j) hn (hd0 j) (hd1 j)]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by have := hd0 j; positivity).symm

/-- Exact unit-cube Lebesgue measure of `approxAnnulus y n d`. -/
theorem unitCubeLebesgue_approxAnnulus {k : ℕ} (y : Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {d : Fin k → ℝ} (hd0 : ∀ j, 0 < d j) (hd1 : ∀ j, (n : ℝ) * d j ≤ 1 / 2) :
    unitCubeLebesgue k (approxAnnulus y n d) = ENNReal.ofReal (∏ j : Fin k, (n : ℝ) * d j) := by
  rw [approxAnnulus_eq_pi, unitCubeLebesgue_pi_of_subset_Icc _
    (fun j ↦ measurableSet_annulus1D (y j) n (d j)) (fun _ _ hx ↦ hx.1)]
  simp_rw [fun j ↦ volume_annulus1D (y j) hn (hd0 j) (hd1 j)]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by have := hd0 j; positivity).symm

/-! ### Pollington–Vaughan 1D and $k$D overlap bounds -/

private noncomputable def arcInd (c L : ℝ) (k : ℕ) (x : ℝ) : ℝ := by
  classical exact if ∃ z : ℤ, (k : ℝ) * x - (z : ℝ) ∈ Set.Ioo c (c + L) then 1 else 0

private lemma arcInd_nonneg (c L : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ arcInd c L k x := by
  dsimp only [arcInd]; split_ifs <;> norm_num

private lemma arcInd_le_one (c L : ℝ) (k : ℕ) (x : ℝ) : arcInd c L k x ≤ 1 := by
  dsimp only [arcInd]; split_ifs <;> norm_num

private lemma arcInd_add_intCast (c L : ℝ) (k : ℕ) (x : ℝ) (m : ℤ) :
    arcInd c L k (x + (m : ℝ)) = arcInd c L k x := by
  dsimp only [arcInd]; congr 1
  exact propext ⟨fun ⟨z, hz⟩ ↦ ⟨z - (k : ℤ) * m, by convert hz using 1; push_cast; ring⟩,
    fun ⟨z, hz⟩ ↦ ⟨z + (k : ℤ) * m, by convert hz using 1; push_cast; ring⟩⟩

private lemma arcInd_mul_eq (c L : ℝ) (g a : ℕ) (x : ℝ) :
    arcInd c L (g * a) x = arcInd c L a ((g : ℝ) * x) := by
  dsimp only [arcInd]; congr 1
  exact propext (exists_congr fun _ ↦ by simp only [Nat.cast_mul]; ring_nf)

private lemma measurable_arcInd (c L : ℝ) (k : ℕ) : Measurable (arcInd c L k) := by
  classical
  have hset : {x : ℝ | ∃ z : ℤ, (k : ℝ) * x - (z : ℝ) ∈ Set.Ioo c (c + L)} =
      ⋃ z : ℤ, (fun x : ℝ ↦ (k : ℝ) * x - (z : ℝ)) ⁻¹' Set.Ioo c (c + L) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  refine Measurable.ite ?_ measurable_const measurable_const; rw [hset]
  exact MeasurableSet.iUnion fun z ↦
    ((measurable_id.const_mul (k : ℝ)).sub_const (z : ℝ)) measurableSet_Ioo

private lemma integral_Ico_arcInd_one (c L : ℝ) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    ∫ u in Set.Ico (0 : ℝ) 1, arcInd c L 1 u = L := by
  classical
  let S : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ {u : ℝ | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo c (c + L)}
  have hmeasS : MeasurableSet S := by
    refine (measurableSet_Ico (a := (0 : ℝ)) (b := 1)).inter ?_
    rw [show {u : ℝ | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo c (c + L)} =
        ⋃ z : ℤ, (fun u : ℝ ↦ u - (z : ℝ)) ⁻¹' Set.Ioo c (c + L) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]]
    exact MeasurableSet.iUnion fun z ↦
      (measurable_id.sub_const (z : ℝ)) (measurableSet_Ioo (a := c) (b := c + L))
  have hcongr : Set.EqOn (arcInd c L 1) (S.indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := by
    intro u hu; dsimp only [arcInd]; split_ifs with h
    · exact (Set.indicator_of_mem (s := S) ⟨hu, by simpa using h⟩ (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := S)
        (fun huS ↦ h (by simpa using huS.2)) (fun _ ↦ (1 : ℝ))).symm
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, integral_indicator hmeasS]
  simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one,
    Measure.restrict_apply_univ, Measure.restrict_apply hmeasS,
    Set.inter_eq_left.mpr (fun (u : ℝ) (hu : u ∈ S) ↦ hu.1)]
  rw [show S = {u ∈ Set.Ico (0 : ℝ) 1 | ∃ z : ℤ, u - (z : ℝ) ∈ Set.Ioo c (c + L)} from rfl,
    volume_Ico_periodic_Ioo c L hL0 hL1, ENNReal.toReal_ofReal hL0.le]

private lemma sum_arcInd_coprime_le (c L : ℝ) (hL0 : 0 < L) {a b : ℕ} (ha : 1 ≤ a)
    (hab : Nat.Coprime a b) (u : ℝ) :
    ∑ p ∈ Finset.range a, arcInd c L 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ)) ≤
      (a : ℝ) * L + 1 := by
  classical
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hshift : ∀ p : ℕ, arcInd c L 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ)) =
      arcInd c L 1 ((((b * p) % a : ℕ) : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ)) := fun p ↦ by
    have hdivR : (b : ℝ) * (p : ℝ) = (a : ℝ) * ((b * p / a : ℕ) : ℝ) + (((b * p) % a : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (b * p) a).symm
    rw [show (b : ℝ) * ((p : ℝ) + u) / (a : ℝ) =
        (((b * p) % a : ℕ) : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ) + ((b * p / a : ℕ) : ℤ) by
      rw [mul_add, hdivR]; push_cast only [Int.cast_natCast]; field_simp [haR.ne']; ring,
      arcInd_add_intCast]
  have hbij : ∑ p ∈ Finset.range a,
      arcInd c L 1 ((((b * p) % a : ℕ) : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ)) =
      ∑ r ∈ Finset.range a, arcInd c L 1 ((r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ)) := by
    let _ : NeZero a := ⟨by omega⟩
    let u_b : (ZMod a)ˣ := ZMod.unitOfCoprime b hab.symm
    refine Finset.sum_bij (fun p _ ↦ (b * p) % a) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ ha))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hp₁ hp₂
      have hmod : ((b * p₁ : ℕ) : ZMod a) = ((b * p₂ : ℕ) : ZMod a) := by
        rw [← ZMod.natCast_mod (b * p₁) a, ← ZMod.natCast_mod (b * p₂) a, heq]
      push_cast at hmod
      have hmul := congrArg (fun z : ZMod a ↦ ((u_b⁻¹ : (ZMod a)ˣ) : ZMod a) * z)
        (show (u_b : ZMod a) * (p₁ : ZMod a) = (u_b : ZMod a) * (p₂ : ZMod a) by
          simpa [u_b] using hmod)
      change ((u_b⁻¹ : (ZMod a)ˣ) : ZMod a) * ((u_b : ZMod a) * (p₁ : ZMod a)) =
        ((u_b⁻¹ : (ZMod a)ˣ) : ZMod a) * ((u_b : ZMod a) * (p₂ : ZMod a)) at hmul
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        one_mul] at hmul
      have hval := congrArg ZMod.val hmul
      rwa [ZMod.val_natCast_of_lt hp₁, ZMod.val_natCast_of_lt hp₂] at hval
    · rw [Finset.mem_range] at hr
      let p₀ : ℕ := ((u_b⁻¹ : (ZMod a)ˣ) * (r : ZMod a)).val
      refine ⟨p₀, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hcast : ((b * p₀ : ℕ) : ZMod a) = (r : ZMod a) := by
        push_cast; rw [show (p₀ : ZMod a) = (u_b⁻¹ : (ZMod a)ˣ) * (r : ZMod a) from
          ZMod.natCast_zmod_val _]
        change (u_b : ZMod a) * ((u_b⁻¹ : (ZMod a)ˣ) * (r : ZMod a)) = (r : ZMod a)
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at hval
  simp_rw [hshift]; rw [hbij]
  let A : ℝ := (a : ℝ) * c - (b : ℝ) * u; let B : ℝ := (a : ℝ) * (c + L) - (b : ℝ) * u
  let F : Finset ℕ := (Finset.range a).filter
    (fun r ↦ ∃ z : ℤ, (1 : ℕ) * ((r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ)) - (z : ℝ) ∈
      Set.Ioo c (c + L))
  rw [show (∑ r ∈ Finset.range a, arcInd c L 1 ((r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ))) =
      (F.card : ℝ) by dsimp only [arcInd, F]; rw [← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]]
  have hcard_le : F.card ≤ (Finset.Icc (⌊A⌋ + 1) (⌈B⌉ - 1)).card := by
    let g : ℕ → ℤ := fun r ↦
      if hr : ∃ z : ℤ, (1 : ℕ) * ((r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ)) - (z : ℝ) ∈
          Set.Ioo c (c + L) then (r : ℤ) - (a : ℤ) * Classical.choose hr else 0
    refine Finset.card_le_card_of_injOn g (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
    · have hr' := (Finset.mem_filter.mp hr).2; dsimp only [g]; rw [dite_eq_left hr']
      let z : ℤ := Classical.choose hr'
      have hz : c < (r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ) - (z : ℝ) ∧
          (r : ℝ) / (a : ℝ) + (b : ℝ) * u / (a : ℝ) - (z : ℝ) < c + L := by
        simpa [z] using Classical.choose_spec hr'
      have hmul1 : A < (((r : ℤ) - (a : ℤ) * z : ℤ) : ℝ) := by
        dsimp only [A]; push_cast
        have := mul_lt_mul_of_pos_left hz.1 haR; field_simp [haR.ne'] at this; linarith
      have hmul2 : (((r : ℤ) - (a : ℤ) * z : ℤ) : ℝ) < B := by
        dsimp only [B]; push_cast
        have := mul_lt_mul_of_pos_left hz.2 haR; field_simp [haR.ne'] at this; linarith
      have := Int.floor_lt.mpr hmul1; have := Int.lt_ceil.mpr hmul2
      change (r : ℤ) - (a : ℤ) * z ∈ Finset.Icc (⌊A⌋ + 1) (⌈B⌉ - 1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hr₁_m := Finset.mem_filter.mp hr₁; have hr₂_m := Finset.mem_filter.mp hr₂
      dsimp only [g] at heq; rw [dite_eq_left hr₁_m.2, dite_eq_left hr₂_m.2] at heq
      have hlt₁ : (r₁ : ℤ) < (a : ℤ) := by exact_mod_cast Finset.mem_range.mp hr₁_m.1
      have hlt₂ : (r₂ : ℤ) < (a : ℤ) := by exact_mod_cast Finset.mem_range.mp hr₂_m.1
      have hmod1 : ((r₁ : ℤ) - (a : ℤ) * Classical.choose hr₁_m.2) % (a : ℤ) = (r₁ : ℤ) := by
        rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hlt₁]
      have hmod2 : ((r₂ : ℤ) - (a : ℤ) * Classical.choose hr₂_m.2) % (a : ℤ) = (r₂ : ℤ) := by
        rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hlt₂]
      rw [heq] at hmod1; exact Int.ofNat_inj.mp (hmod1.symm.trans hmod2)
  refine (Nat.cast_le.mpr hcard_le).trans ?_; rw [Int.card_Icc]
  by_cases h : (⌈B⌉ - 1) + 1 - (⌊A⌋ + 1) ≤ 0
  · rw [Int.toNat_of_nonpos h]; norm_num; positivity
  · rw [show ((⌈B⌉ - 1) + 1 - (⌊A⌋ + 1) : ℤ) = ⌈B⌉ - ⌊A⌋ - 1 by ring,
      show (((⌈B⌉ - ⌊A⌋ - 1).toNat : ℕ) : ℝ) = ((⌈B⌉ - ⌊A⌋ - 1 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.ceil_lt_add_one B, Int.sub_one_lt_floor A,
      show B - A = (a : ℝ) * L by dsimp only [A, B]; ring]

private lemma setIntegral_Ico_div_rescale {a : ℕ} (ha : 1 ≤ a) (p : ℕ) (f : ℝ → ℝ) :
    ∫ x in Set.Ico ((p : ℝ) / (a : ℝ)) (((p : ℝ) + 1) / (a : ℝ)), f x =
      (a : ℝ)⁻¹ * ∫ u in Set.Ico (0 : ℝ) 1, f (((p : ℝ) + u) / (a : ℝ)) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  let φ : ℝ → ℝ := fun u ↦ ((p : ℝ) + u) / (a : ℝ)
  let φ_homeo : ℝ ≃ₜ ℝ :=
    (Homeomorph.addLeft (p : ℝ)).trans (Homeomorph.mulRight₀ (a : ℝ)⁻¹ (inv_ne_zero haR.ne'))
  have hφ_emb : MeasurableEmbedding φ :=
    (show (φ_homeo : ℝ → ℝ) = φ by ext u; simp [φ_homeo, φ, div_eq_mul_inv]) ▸
      φ_homeo.measurableEmbedding
  have hmap : (volume : Measure ℝ).map φ = ENNReal.ofReal (a : ℝ) • (volume : Measure ℝ) := by
    ext S hS; rw [Measure.map_apply hφ_emb.measurable hS, _root_.smul_apply, smul_eq_mul,
      show φ ⁻¹' S = ((a : ℝ)⁻¹ • ·) ⁻¹' ((fun v : ℝ ↦ v + (p : ℝ) / (a : ℝ)) ⁻¹' S) by
        ext u; simp only [φ, Set.mem_preimage, smul_eq_mul]
        rw [show ((p : ℝ) + u) / (a : ℝ) = (a : ℝ)⁻¹ * u + (p : ℝ) / (a : ℝ) by ring],
      Measure.addHaar_preimage_smul volume (inv_ne_zero haR.ne'), Module.finrank_self,
      pow_one, inv_inv, abs_of_pos haR, measure_preimage_add_right]
  have hpre_ico : φ ⁻¹' Set.Ico ((p : ℝ) / (a : ℝ)) (((p : ℝ) + 1) / (a : ℝ)) = Set.Ico 0 1 := by
    ext u; simp only [φ, Set.mem_preimage, Set.mem_Ico]
    rw [div_le_div_iff_of_pos_right haR, div_lt_div_iff_of_pos_right haR]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap_int := hφ_emb.setIntegral_map (μ := volume) f
    (Set.Ico ((p : ℝ) / (a : ℝ)) (((p : ℝ) + 1) / (a : ℝ)))
  rw [hpre_ico, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal haR.le, smul_eq_mul] at hmap_int
  rw [hmap_int.symm, ← mul_assoc, inv_mul_cancel₀ haR.ne', one_mul]

private lemma integrableOn_Ico_arcInd_mul (c₁ L₁ : ℝ) (m : ℕ) (c₂ L₂ : ℝ) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ arcInd c₁ L₁ m x * arcInd c₂ L₂ n x) (Set.Ico (0 : ℝ) 1) :=
  IntegrableOn.of_bound (by simp [Real.volume_Ico])
    ((measurable_arcInd c₁ L₁ m).mul (measurable_arcInd c₂ L₂ n)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (arcInd_nonneg _ _ _ _) (arcInd_nonneg _ _ _ _))]
      exact (mul_le_of_le_one_left (arcInd_nonneg _ _ _ _) (arcInd_le_one _ _ _ _)).trans
        (arcInd_le_one _ _ _ _))

private lemma integral_Ico_arcInd_mul_coprime_le (c₁ L₁ c₂ L₂ : ℝ)
    (hL₁0 : 0 < L₁) (hL₁1 : L₁ ≤ 1) (hL₂0 : 0 < L₂)
    {a b : ℕ} (ha : 1 ≤ a) (hab : Nat.Coprime a b) :
    ∫ x in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ a x * arcInd c₂ L₂ b x ≤ L₁ * L₂ + L₁ / (a : ℝ) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hprod_int := integrableOn_Ico_arcInd_mul c₁ L₁ a c₂ L₂ b
  have hterm_int : ∀ p : ℕ, IntegrableOn (fun u : ℝ ↦
      arcInd c₁ L₁ 1 u * arcInd c₂ L₂ 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ)))
      (Set.Ico (0 : ℝ) 1) := fun p ↦ by
    have hm : Measurable (fun u : ℝ ↦
        arcInd c₁ L₁ 1 u * arcInd c₂ L₂ 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ))) :=
      (measurable_arcInd c₁ L₁ 1).mul ((measurable_arcInd c₂ L₂ 1).comp (by fun_prop))
    refine IntegrableOn.of_bound (by simp [Real.volume_Ico]) hm.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (arcInd_nonneg _ _ _ _) (arcInd_nonneg _ _ _ _))]
    exact (mul_le_of_le_one_left (arcInd_nonneg _ _ _ _) (arcInd_le_one _ _ _ _)).trans
      (arcInd_le_one _ _ _ _)
  have hrhs_int : IntegrableOn (fun u : ℝ ↦ arcInd c₁ L₁ 1 u * ((a : ℝ) * L₂ + 1))
      (Set.Ico (0 : ℝ) 1) :=
    IntegrableOn.of_bound (by simp [Real.volume_Ico])
      ((measurable_arcInd c₁ L₁ 1).mul measurable_const).aestronglyMeasurable ((a : ℝ) * L₂ + 1)
      (Eventually.of_forall fun _ ↦ by
        have hnn : 0 ≤ (a : ℝ) * L₂ + 1 := by positivity
        rw [Real.norm_of_nonneg (mul_nonneg (arcInd_nonneg _ _ _ _) hnn)]
        exact mul_le_of_le_one_left hnn (arcInd_le_one _ _ _ _))
  have hrewrite : ∫ x in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ a x * arcInd c₂ L₂ b x =
      (a : ℝ)⁻¹ * ∫ u in Set.Ico (0 : ℝ) 1,
        ∑ p ∈ Finset.range a,
          arcInd c₁ L₁ 1 u * arcInd c₂ L₂ 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ)) := by
    conv_lhs =>
      rw [Ico_eq_biUnion_div ha, integral_biUnion_finset (Finset.range a)
        (fun _ _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div a)
        (fun p hp ↦ (Ico_eq_biUnion_div ha ▸ hprod_int).mono_set
          (Set.subset_iUnion₂_of_subset p hp Subset.rfl)),
        Finset.sum_congr rfl fun p _ ↦ setIntegral_Ico_div_rescale ha p
          (fun x ↦ arcInd c₁ L₁ a x * arcInd c₂ L₂ b x)]
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl fun p _ ↦ setIntegral_congr_fun measurableSet_Ico fun u _ ↦ by
        have ha_mul : (a : ℝ) * (((p : ℝ) + u) / (a : ℝ)) = u + (p : ℤ) := by
          field_simp [haR.ne']; push_cast; ring
        have harc1 : arcInd c₁ L₁ a (((p : ℝ) + u) / (a : ℝ)) = arcInd c₁ L₁ 1 u :=
          (by dsimp only [arcInd]; congr 1; refine propext (exists_congr fun _ ↦ ?_)
              simp only [Nat.cast_one]; rw [ha_mul]; ring_nf :
            arcInd c₁ L₁ a (((p : ℝ) + u) / (a : ℝ)) = arcInd c₁ L₁ 1 (u + (p : ℤ))).trans
            (arcInd_add_intCast c₁ L₁ 1 u (p : ℤ))
        have harc2 : arcInd c₂ L₂ b (((p : ℝ) + u) / (a : ℝ)) =
            arcInd c₂ L₂ 1 ((b : ℝ) * ((p : ℝ) + u) / (a : ℝ)) := by
          dsimp only [arcInd]; congr 1
          exact propext (exists_congr fun _ ↦ by simp only [Nat.cast_one]; ring_nf)
        rw [harc1, harc2],
      ← integral_finsetSum (Finset.range a) fun p _ ↦ hterm_int p]
  rw [hrewrite]
  calc _ ≤ (a : ℝ)⁻¹ * ∫ u in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ 1 u * ((a : ℝ) * L₂ + 1) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (integrable_finsetSum _ fun p _ ↦ hterm_int p) hrhs_int measurableSet_Ico fun u _ ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_arcInd_coprime_le c₂ L₂ hL₂0 ha hab u)
              (arcInd_nonneg _ _ _ _)) (by positivity)
    _ = L₁ * L₂ + L₁ / (a : ℝ) := by
        rw [integral_mul_const, integral_Ico_arcInd_one c₁ L₁ hL₁0 hL₁1]; field_simp [haR.ne']

private lemma integral_Ico_arcInd_mul_le (c₁ L₁ c₂ L₂ : ℝ)
    (hL₁0 : 0 < L₁) (hL₁1 : L₁ ≤ 1) (hL₂0 : 0 < L₂) (hL₂1 : L₂ ≤ 1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ m x * arcInd c₂ L₂ n x ≤
      L₁ * L₂ + (Nat.gcd m n : ℝ) * min (L₁ / (m : ℝ)) (L₂ / (n : ℝ)) := by
  let g : ℕ := Nat.gcd m n; let a : ℕ := m / g; let b : ℕ := n / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left n hm
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hm_eq : g * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : g * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have ha : 1 ≤ a := by nlinarith
  have hb : 1 ≤ b := by nlinarith
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hprod_int := integrableOn_Ico_arcInd_mul c₁ L₁ m c₂ L₂ n
  have hreduce : ∫ x in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ m x * arcInd c₂ L₂ n x =
      ∫ u in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ a u * arcInd c₂ L₂ b u := by
    conv_lhs =>
      rw [Ico_eq_biUnion_div hg, integral_biUnion_finset (Finset.range g)
        (fun _ _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div g)
        (fun q hq ↦ (Ico_eq_biUnion_div hg ▸ hprod_int).mono_set
          (Set.subset_iUnion₂_of_subset q hq Subset.rfl)),
        Finset.sum_congr rfl fun q _ ↦ setIntegral_Ico_div_rescale hg q
          (fun x ↦ arcInd c₁ L₁ m x * arcInd c₂ L₂ n x)]
    rw [Finset.sum_congr rfl fun q _ ↦ congrArg ((g : ℝ)⁻¹ * ·)
        (setIntegral_congr_fun measurableSet_Ico fun u _ ↦ by
          have hg_mul : (g : ℝ) * (((q : ℝ) + u) / (g : ℝ)) = u + (q : ℤ) := by
            field_simp [hgR.ne']; push_cast; ring
          rw [← hm_eq, ← hn_eq, arcInd_mul_eq, arcInd_mul_eq, hg_mul, arcInd_add_intCast,
            arcInd_add_intCast]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hgR.ne', one_mul]
  rw [hreduce]
  have hbound1 := integral_Ico_arcInd_mul_coprime_le c₁ L₁ c₂ L₂ hL₁0 hL₁1 hL₂0 ha hab
  have hbound2 : ∫ u in Set.Ico (0 : ℝ) 1, arcInd c₁ L₁ a u * arcInd c₂ L₂ b u ≤
      L₁ * L₂ + L₂ / (b : ℝ) := by
    rw [show (fun u : ℝ ↦ arcInd c₁ L₁ a u * arcInd c₂ L₂ b u) =
        fun u : ℝ ↦ arcInd c₂ L₂ b u * arcInd c₁ L₁ a u from funext fun _ ↦ mul_comm _ _,
      mul_comm L₁ L₂]
    exact integral_Ico_arcInd_mul_coprime_le c₂ L₂ c₁ L₁ hL₂0 hL₂1 hL₁0 hb hab.symm
  rw [mul_min_of_nonneg (L₁ / (m : ℝ)) (L₂ / (n : ℝ)) hgR.le,
    show (g : ℝ) * (L₁ / (m : ℝ)) = L₁ / (a : ℝ) by
      rw [show (m : ℝ) = (g : ℝ) * (a : ℝ) by exact_mod_cast hm_eq.symm]; field_simp [hgR.ne'],
    show (g : ℝ) * (L₂ / (n : ℝ)) = L₂ / (b : ℝ) by
      rw [show (n : ℝ) = (g : ℝ) * (b : ℝ) by exact_mod_cast hn_eq.symm]; field_simp [hgR.ne']]
  rcases le_total (L₁ / (a : ℝ)) (L₂ / (b : ℝ)) with hle | hle
  · rw [min_eq_left hle]; exact hbound1
  · rw [min_eq_right hle]; exact hbound2

private lemma ball1D_ae_arcInd (y : ℝ) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : 0 < d) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, (ball1D y n d).indicator (1 : ℝ → ℝ) x =
      arcInd (y - (n : ℝ) * d) (2 * (n : ℝ) * d) n x := by
  have hr0 : 0 < (n : ℝ) * d := mul_pos (Nat.cast_pos.mpr hn) hd0
  intro x hx
  have hiff : Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d ↔
      ∃ z : ℤ, (n : ℝ) * x - (z : ℝ) ∈
        Set.Ioo (y - (n : ℝ) * d) (y - (n : ℝ) * d + 2 * (n : ℝ) * d) := by
    refine ⟨fun hdist ↦ ⟨round ((n : ℝ) * x - y), ?_, ?_⟩, fun ⟨z, hz1, hz2⟩ ↦
      (Real.distInt_le_abs_sub_int ((n : ℝ) * x - y) z).trans_lt
        (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    · rw [Real.distInt_def, abs_lt] at hdist; linarith [hdist.1]
    · rw [Real.distInt_def, abs_lt] at hdist; linarith [hdist.2]
  dsimp only [arcInd]; split_ifs with h
  · exact Set.indicator_of_mem (s := ball1D y n d) ⟨⟨hx.1, hx.2.le⟩, hiff.mpr h⟩ (fun _ ↦ (1 : ℝ))
  · exact Set.indicator_of_notMem (s := ball1D y n d)
      (fun hxB ↦ h (hiff.mp hxB.2)) (fun _ ↦ (1 : ℝ))

private lemma annulus1D_ae_arcInd (y : ℝ) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : 0 < d)
    (hd1 : (n : ℝ) * d ≤ 1 / 2) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, (annulus1D y n d).indicator (1 : ℝ → ℝ) x =
      arcInd (y - (n : ℝ) * d) ((n : ℝ) * d / 2) n x +
        arcInd (y + (n : ℝ) * d / 2) ((n : ℝ) * d / 2) n x := by
  have hr0 : 0 < (n : ℝ) * d := mul_pos (Nat.cast_pos.mpr hn) hd0
  intro x hx
  set P1 : Prop := ∃ z : ℤ, (n : ℝ) * x - (z : ℝ) ∈
    Set.Ioo (y - (n : ℝ) * d) (y - (n : ℝ) * d + (n : ℝ) * d / 2)
  set P2 : Prop := ∃ z : ℤ, (n : ℝ) * x - (z : ℝ) ∈
    Set.Ioo (y + (n : ℝ) * d / 2) (y + (n : ℝ) * d / 2 + (n : ℝ) * d / 2)
  have hdisj : ¬(P1 ∧ P2) := by
    rintro ⟨⟨z₁, hz₁a, hz₁b⟩, ⟨z₂, hz₂a, hz₂b⟩⟩
    have hdiff_lt : |((z₁ - z₂ : ℤ) : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    rw [← Int.cast_abs] at hdiff_lt
    have hz_eq : z₁ = z₂ := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff_lt))
    subst hz_eq; linarith
  have hdist_of_sub : ∀ z : ℤ, (n : ℝ) * d / 2 < |((n : ℝ) * x - y) - (z : ℝ)| →
      |((n : ℝ) * x - y) - (z : ℝ)| < (n : ℝ) * d →
      (n : ℝ) * d / 2 < Real.distInt ((n : ℝ) * x - y) ∧
        Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d := fun z hlo hhi ↦ by
    refine ⟨?_, (Real.distInt_le_abs_sub_int _ z).trans_lt hhi⟩
    let w := round ((n : ℝ) * x - y); rw [Real.distInt_def]
    by_cases hwz : w = z
    · simpa [w, hwz] using hlo
    · have hwz_ge : (1 : ℝ) ≤ |(w : ℝ) - (z : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hwz)
      have htri : |(w : ℝ) - (z : ℝ)| ≤
          |((n : ℝ) * x - y) - (z : ℝ)| + |((n : ℝ) * x - y) - (w : ℝ)| := by
        rw [show (w : ℝ) - (z : ℝ) =
          (((n : ℝ) * x - y) - (z : ℝ)) - (((n : ℝ) * x - y) - (w : ℝ)) by ring]
        exact abs_sub _ _
      linarith
  have hiff : ((n : ℝ) * d / 2 < Real.distInt ((n : ℝ) * x - y) ∧
      Real.distInt ((n : ℝ) * x - y) < (n : ℝ) * d) ↔ P1 ∨ P2 := by
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, ?_⟩
    · let z := round ((n : ℝ) * x - y); rw [Real.distInt_def] at hlo hhi
      rcases lt_or_ge ((n : ℝ) * x - y - (z : ℝ)) 0 with hneg | hpos
      · left; rw [abs_of_neg hneg] at hlo hhi; exact ⟨z, by linarith, by linarith⟩
      · right; rw [abs_of_nonneg hpos] at hlo hhi; exact ⟨z, by linarith, by linarith⟩
    · rintro (⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩)
      · exact hdist_of_sub z (lt_abs.mpr (Or.inr (by linarith)))
          (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact hdist_of_sub z (lt_abs.mpr (Or.inl (by linarith)))
          (abs_lt.mpr ⟨by linarith, by linarith⟩)
  dsimp only [arcInd]; split_ifs with h1 h2 h2
  · exact absurd ⟨h1, h2⟩ hdisj
  · rw [add_zero]
    exact Set.indicator_of_mem (s := annulus1D y n d) ⟨⟨hx.1, hx.2.le⟩, hiff.mpr (Or.inl h1)⟩
      (fun _ ↦ (1 : ℝ))
  · rw [zero_add]
    exact Set.indicator_of_mem (s := annulus1D y n d) ⟨⟨hx.1, hx.2.le⟩, hiff.mpr (Or.inr h2)⟩
      (fun _ ↦ (1 : ℝ))
  · rw [add_zero]
    refine Set.indicator_of_notMem (s := annulus1D y n d) (fun hxA ↦ ?_) (fun _ ↦ (1 : ℝ))
    rcases hiff.mp hxA.2 with h | h
    · exact h1 h
    · exact h2 h

private lemma volume_inter_Icc_le_of_setIntegral_Ico {A B : Set ℝ}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1)
    {bound : ℝ} (hint : ∫ x in Set.Ico (0 : ℝ) 1,
      A.indicator (1 : ℝ → ℝ) x * B.indicator (1 : ℝ → ℝ) x ≤ bound) :
    volume (A ∩ B) ≤ ENNReal.ofReal bound := by
  have hmeas_inter : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
  have hne_top : volume ((A ∩ B) ∩ Set.Ico (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
  have hae_Ico : volume (A ∩ B) = volume ((A ∩ B) ∩ Set.Ico (0 : ℝ) 1) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) (measure_singleton 1)
      have hx01 := hA_sub hx.1
      exact Set.mem_singleton_iff.mpr
        (le_antisymm hx01.2 (not_lt.mp fun hlt ↦ hnot ⟨hx, hx01.1, hlt⟩))
    · rw [show ((A ∩ B) ∩ Set.Ico (0 : ℝ) 1) \ (A ∩ B) = ∅ by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
          not_and]; intro h1 h2; exact h2 h1.1.1 h1.1.2, measure_empty]
  rw [hae_Ico, ← ENNReal.ofReal_toReal hne_top]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hint)
  rw [show (volume ((A ∩ B) ∩ Set.Ico (0 : ℝ) 1)).toReal =
      ∫ x in Set.Ico (0 : ℝ) 1, (A ∩ B).indicator (1 : ℝ → ℝ) x by
    rw [integral_indicator hmeas_inter]
    simp only [Pi.one_apply, integral_const, Measure.real, smul_eq_mul, mul_one,
      Measure.restrict_apply_univ, Measure.restrict_apply hmeas_inter]]
  exact (setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
    by_cases hx1 : x ∈ A <;> by_cases hx2 : x ∈ B <;> simp [hx1, hx2]).le

/-- **1D Pollington–Vaughan overlap bound for periodic balls**. -/
theorem volume_ball1D_inter_le (y : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁1 : (m : ℝ) * d₁ ≤ 1 / 2)
    (hd₂0 : 0 < d₂) (hd₂1 : (n : ℝ) * d₂ ≤ 1 / 2) :
    volume (ball1D y m d₁ ∩ ball1D y n d₂) ≤
      ENNReal.ofReal ((2 * (m : ℝ) * d₁) * (2 * (n : ℝ) * d₂) +
        2 * (Nat.gcd m n : ℝ) * min d₁ d₂) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine volume_inter_Icc_le_of_setIntegral_Ico
    (measurableSet_ball1D y m d₁) (measurableSet_ball1D y n d₂) (fun _ hx ↦ hx.1) ?_
  rw [setIntegral_congr_fun measurableSet_Ico (g := fun x ↦
      arcInd (y - (m : ℝ) * d₁) (2 * (m : ℝ) * d₁) m x *
        arcInd (y - (n : ℝ) * d₂) (2 * (n : ℝ) * d₂) n x)
    (fun x hx ↦ by
      dsimp only; rw [ball1D_ae_arcInd y hm hd₁0 x hx, ball1D_ae_arcInd y hn hd₂0 x hx])]
  have hov := integral_Ico_arcInd_mul_le (y - (m : ℝ) * d₁) (2 * (m : ℝ) * d₁)
    (y - (n : ℝ) * d₂) (2 * (n : ℝ) * d₂)
    (by positivity) (by linarith) (by positivity) (by linarith) hm hn
  rw [show 2 * (m : ℝ) * d₁ / (m : ℝ) = 2 * d₁ by field_simp [hmR.ne'],
    show 2 * (n : ℝ) * d₂ / (n : ℝ) = 2 * d₂ by field_simp [hnR.ne'],
    ← mul_min_of_nonneg _ _ zero_le_two] at hov
  linarith

/-- **1D Pollington–Vaughan overlap bound for periodic annuli**. -/
theorem volume_annulus1D_inter_le (y : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {d₁ d₂ : ℝ} (hd₁0 : 0 < d₁) (hd₁1 : (m : ℝ) * d₁ ≤ 1 / 2)
    (hd₂0 : 0 < d₂) (hd₂1 : (n : ℝ) * d₂ ≤ 1 / 2) :
    volume (annulus1D y m d₁ ∩ annulus1D y n d₂) ≤
      ENNReal.ofReal (((m : ℝ) * d₁) * ((n : ℝ) * d₂) +
        2 * (Nat.gcd m n : ℝ) * min d₁ d₂) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine volume_inter_Icc_le_of_setIntegral_Ico
    (measurableSet_annulus1D y m d₁) (measurableSet_annulus1D y n d₂) (fun _ hx ↦ hx.1) ?_
  let f11 : ℝ → ℝ := fun x ↦ arcInd (y - (m : ℝ) * d₁) ((m : ℝ) * d₁ / 2) m x *
    arcInd (y - (n : ℝ) * d₂) ((n : ℝ) * d₂ / 2) n x
  let f12 : ℝ → ℝ := fun x ↦ arcInd (y - (m : ℝ) * d₁) ((m : ℝ) * d₁ / 2) m x *
    arcInd (y + (n : ℝ) * d₂ / 2) ((n : ℝ) * d₂ / 2) n x
  let f21 : ℝ → ℝ := fun x ↦ arcInd (y + (m : ℝ) * d₁ / 2) ((m : ℝ) * d₁ / 2) m x *
    arcInd (y - (n : ℝ) * d₂) ((n : ℝ) * d₂ / 2) n x
  let f22 : ℝ → ℝ := fun x ↦ arcInd (y + (m : ℝ) * d₁ / 2) ((m : ℝ) * d₁ / 2) m x *
    arcInd (y + (n : ℝ) * d₂ / 2) ((n : ℝ) * d₂ / 2) n x
  have hint_p : ∀ c₁ c₂, IntegrableOn
      (fun x : ℝ ↦ arcInd c₁ ((m : ℝ) * d₁ / 2) m x * arcInd c₂ ((n : ℝ) * d₂ / 2) n x)
      (Set.Ico (0 : ℝ) 1) := fun c₁ c₂ ↦
    integrableOn_Ico_arcInd_mul c₁ ((m : ℝ) * d₁ / 2) m c₂ ((n : ℝ) * d₂ / 2) n
  have h12 : IntegrableOn (fun x ↦ f11 x + f12 x) (Set.Ico (0 : ℝ) 1) :=
    (hint_p _ _).add (hint_p _ _)
  have h34 : IntegrableOn (fun x ↦ f21 x + f22 x) (Set.Ico (0 : ℝ) 1) :=
    (hint_p _ _).add (hint_p _ _)
  rw [setIntegral_congr_fun measurableSet_Ico (g := fun x ↦ (f11 x + f12 x) + (f21 x + f22 x))
      (fun x hx ↦ by dsimp only [f11, f12, f21, f22]; rw [annulus1D_ae_arcInd y hm hd₁0 hd₁1 x hx,
        annulus1D_ae_arcInd y hn hd₂0 hd₂1 x hx]; ring),
    integral_add h12 h34, integral_add (hint_p _ _) (hint_p _ _),
    integral_add (hint_p _ _) (hint_p _ _)]
  have hb_each : ∀ c₁ c₂ : ℝ, ∫ x in Set.Ico (0 : ℝ) 1,
        arcInd c₁ ((m : ℝ) * d₁ / 2) m x * arcInd c₂ ((n : ℝ) * d₂ / 2) n x ≤
      ((m : ℝ) * d₁ / 2) * ((n : ℝ) * d₂ / 2) + (Nat.gcd m n : ℝ) * (min d₁ d₂ / 2) :=
    fun c₁ c₂ ↦ by
    have hov := integral_Ico_arcInd_mul_le c₁ ((m : ℝ) * d₁ / 2) c₂ ((n : ℝ) * d₂ / 2)
      (by positivity) (by linarith) (by positivity) (by linarith) hm hn
    rwa [show ((m : ℝ) * d₁ / 2) / (m : ℝ) = d₁ / 2 by field_simp [hmR.ne'],
      show ((n : ℝ) * d₂ / 2) / (n : ℝ) = d₂ / 2 by field_simp [hnR.ne'],
      min_div_div_right (zero_le_two : (0 : ℝ) ≤ 2)] at hov
  linarith [hb_each (y - (m : ℝ) * d₁) (y - (n : ℝ) * d₂),
    hb_each (y - (m : ℝ) * d₁) (y + (n : ℝ) * d₂ / 2),
    hb_each (y + (m : ℝ) * d₁ / 2) (y - (n : ℝ) * d₂),
    hb_each (y + (m : ℝ) * d₁ / 2) (y + (n : ℝ) * d₂ / 2)]

/-- **$k$-dimensional Pollington–Vaughan overlap bound for periodic rectangles**. -/
theorem unitCubeLebesgue_approxRect_inter_le {k : ℕ} (y : Fin k → ℝ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {d₁ d₂ : Fin k → ℝ}
    (hd₁0 : ∀ j, 0 < d₁ j) (hd₁1 : ∀ j, (m : ℝ) * d₁ j ≤ 1 / 2)
    (hd₂0 : ∀ j, 0 < d₂ j) (hd₂1 : ∀ j, (n : ℝ) * d₂ j ≤ 1 / 2) :
    unitCubeLebesgue k (approxRect y m d₁ ∩ approxRect y n d₂) ≤
      ENNReal.ofReal (∏ j : Fin k, ((2 * (m : ℝ) * d₁ j) * (2 * (n : ℝ) * d₂ j) +
        2 * (Nat.gcd m n : ℝ) * min (d₁ j) (d₂ j))) := by
  rw [show approxRect y m d₁ ∩ approxRect y n d₂ =
      Set.pi Set.univ (fun j ↦ ball1D (y j) m (d₁ j) ∩ ball1D (y j) n (d₂ j)) by
        ext x; simp only [approxRect_eq_pi, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          forall_true_left]
        exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩,
    unitCubeLebesgue_pi_of_subset_Icc _
      (fun j ↦ (measurableSet_ball1D (y j) m (d₁ j)).inter (measurableSet_ball1D (y j) n (d₂ j)))
      (fun _ _ hx ↦ hx.1.1),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by have := hd₁0 j; have := hd₂0 j; positivity]
  gcongr with j _; exact volume_ball1D_inter_le (y j) hm hn (hd₁0 j) (hd₁1 j) (hd₂0 j) (hd₂1 j)

/-- **$k$-dimensional Pollington–Vaughan overlap bound for periodic annuli**. -/
theorem unitCubeLebesgue_approxAnnulus_inter_le {k : ℕ} (y : Fin k → ℝ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {d₁ d₂ : Fin k → ℝ}
    (hd₁0 : ∀ j, 0 < d₁ j) (hd₁1 : ∀ j, (m : ℝ) * d₁ j ≤ 1 / 2)
    (hd₂0 : ∀ j, 0 < d₂ j) (hd₂1 : ∀ j, (n : ℝ) * d₂ j ≤ 1 / 2) :
    unitCubeLebesgue k (approxAnnulus y m d₁ ∩ approxAnnulus y n d₂) ≤
      ENNReal.ofReal (∏ j : Fin k, (((m : ℝ) * d₁ j) * ((n : ℝ) * d₂ j) +
        2 * (Nat.gcd m n : ℝ) * min (d₁ j) (d₂ j))) := by
  rw [show approxAnnulus y m d₁ ∩ approxAnnulus y n d₂ =
      Set.pi Set.univ (fun j ↦ annulus1D (y j) m (d₁ j) ∩ annulus1D (y j) n (d₂ j)) by
        ext x; simp only [approxAnnulus_eq_pi, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
          forall_true_left]
        exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩,
    unitCubeLebesgue_pi_of_subset_Icc _
      (fun j ↦ (measurableSet_annulus1D (y j) m (d₁ j)).inter
        (measurableSet_annulus1D (y j) n (d₂ j))) (fun _ _ hx ↦ hx.1.1),
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by have := hd₁0 j; have := hd₂0 j; positivity]
  gcongr with j _; exact volume_annulus1D_inter_le (y j) hm hn (hd₁0 j) (hd₁1 j) (hd₂0 j) (hd₂1 j)

/-! ### Dyadic GCD sums and asymmetric geometric index-sum bound -/

private lemma card_dvd_Icc_one_le (M g : ℕ) (hg : 1 ≤ g) :
    ((Finset.Icc (1 : ℕ) M).filter (fun n ↦ g ∣ n)).card ≤ M / g := by
  calc ((Finset.Icc (1 : ℕ) M).filter (fun n ↦ g ∣ n)).card
      ≤ (Finset.Icc (1 : ℕ) (M / g)).card :=
        Finset.card_le_card_of_injOn (fun n ↦ n / g)
          (fun n hn ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hg, Nat.div_le_div_right hn.1.2⟩)
          (fun n₁ hn₁ n₂ hn₂ heq ↦ by
            dsimp only at heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
            rw [← h1, ← h2, heq])
    _ = M / g := by simp [Nat.card_Icc]

private lemma card_dvd_Icc_le (a b g : ℕ) (hg : 1 ≤ g) :
    ((Finset.Icc a b).filter (fun n ↦ g ∣ n)).card ≤ (b + 1 - a) / g + 1 := by
  by_cases hab : b < a
  · simp [Finset.Icc_eq_empty_of_lt hab]
  · push Not at hab
    let q₀ : ℕ := (a + g - 1) / g
    calc ((Finset.Icc a b).filter (fun n ↦ g ∣ n)).card
        ≤ (Finset.range ((b + 1 - a) / g + 1)).card :=
          Finset.card_le_card_of_injOn (fun n ↦ n / g - q₀)
            (fun n hn ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
              obtain ⟨k, rfl⟩ := hn.2
              have hk_eq : (g * k) / g = k := Nat.mul_div_cancel_left k hg
              have hq0_le : q₀ ≤ k := by
                dsimp only [q₀]; rw [Nat.div_le_iff_le_mul_add_pred hg]; omega
              have hk_le : g * k ≤ g * q₀ + (b - a) := by
                have h1 : a ≤ g * q₀ := by
                  dsimp only [q₀]
                  have hdiv := Nat.div_add_mod (a + g - 1) g
                  have hmod := Nat.mod_lt (a + g - 1) hg
                  omega
                omega
              have hdiff_le : k - q₀ ≤ (b - a) / g := by
                rw [Nat.le_div_iff_mul_le hg]
                have hsub : (k - q₀) * g = g * k - g * q₀ := by
                  rw [Nat.sub_mul, mul_comm k g, mul_comm q₀ g]
                omega
              have hmono : (b - a) / g ≤ (b + 1 - a) / g := Nat.div_le_div_right (by omega)
              simp only [Finset.mem_coe, Finset.mem_range]; omega)
            (fun n₁ hn₁ n₂ hn₂ heq ↦ by
              have hdvd1 := (Finset.mem_filter.mp hn₁).2
              have hdvd2 := (Finset.mem_filter.mp hn₂).2
              have hn1_ge : q₀ ≤ n₁ / g := by
                have hn1_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
                dsimp only [q₀]; rw [Nat.div_le_iff_le_mul_add_pred hg]
                have := Nat.mul_div_cancel' hdvd1; omega
              have hn2_ge : q₀ ≤ n₂ / g := by
                have hn2_a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
                dsimp only [q₀]; rw [Nat.div_le_iff_le_mul_add_pred hg]
                have := Nat.mul_div_cancel' hdvd2; omega
              have hsub_eq : n₁ / g - q₀ = n₂ / g - q₀ := heq
              have h1 : g * (n₁ / g) = n₁ := Nat.mul_div_cancel' hdvd1
              have h2 : g * (n₂ / g) = n₂ := Nat.mul_div_cancel' hdvd2
              have hdiv_eq : n₁ / g = n₂ / g := by omega
              rw [← h1, ← h2, hdiv_eq])
      _ = (b + 1 - a) / g + 1 := Finset.card_range _

private lemma card_dyadic_gcd_eq_le (r s g : ℕ) (hg1 : 1 ≤ g) :
    (((Finset.Ico (2 ^ (r - 1)) (2 ^ r) ×ˢ Finset.Ico (2 ^ (s - 1)) (2 ^ s)).filter
        (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) ≤
      ((2 : ℝ) ^ r / (g : ℝ)) * ((2 : ℝ) ^ s / (g : ℝ)) := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
  let Mr := (Finset.Icc (1 : ℕ) (2 ^ r)).filter (fun m ↦ g ∣ m)
  let Ms := (Finset.Icc (1 : ℕ) (2 ^ s)).filter (fun n ↦ g ∣ n)
  have hsub : (Finset.Ico (2 ^ (r - 1)) (2 ^ r) ×ˢ Finset.Ico (2 ^ (s - 1)) (2 ^ s)).filter
      (fun p ↦ Nat.gcd p.1 p.2 = g) ⊆ Mr ×ˢ Ms := by
    intro p hp
    obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    rw [Finset.mem_Ico] at hp1 hp2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_trans Nat.one_le_two_pow hp1.1, hp1.2.le⟩, hgcd ▸ Nat.gcd_dvd_left p.1 p.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_trans Nat.one_le_two_pow hp2.1, hp2.2.le⟩, hgcd ▸ Nat.gcd_dvd_right p.1 p.2⟩⟩
  have h1 : ((Finset.Ico (2 ^ (r - 1)) (2 ^ r) ×ˢ Finset.Ico (2 ^ (s - 1)) (2 ^ s)).filter
      (fun p ↦ Nat.gcd p.1 p.2 = g)).card ≤ (2 ^ r / g) * (2 ^ s / g) := by
    calc _ ≤ (Mr ×ˢ Ms).card := Finset.card_le_card hsub
      _ = Mr.card * Ms.card := Finset.card_product Mr Ms
      _ ≤ (2 ^ r / g) * (2 ^ s / g) :=
          Nat.mul_le_mul (card_dvd_Icc_one_le (2 ^ r) g hg1) (card_dvd_Icc_one_le (2 ^ s) g hg1)
  have h1R : ((((Finset.Ico (2 ^ (r - 1)) (2 ^ r) ×ˢ Finset.Ico (2 ^ (s - 1)) (2 ^ s)).filter
      (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℕ) : ℝ) ≤
      ((2 ^ r / g : ℕ) : ℝ) * ((2 ^ s / g : ℕ) : ℝ) := by exact_mod_cast h1
  have hdiv_r : ((2 ^ r / g : ℕ) : ℝ) ≤ (2 : ℝ) ^ r / (g : ℝ) := by
    rw [le_div_iff₀ hgR]; exact_mod_cast Nat.div_mul_le_self (2 ^ r) g
  have hdiv_s : ((2 ^ s / g : ℕ) : ℝ) ≤ (2 : ℝ) ^ s / (g : ℝ) := by
    rw [le_div_iff₀ hgR]; exact_mod_cast Nat.div_mul_le_self (2 ^ s) g
  exact h1R.trans (mul_le_mul hdiv_r hdiv_s (Nat.cast_nonneg _) (by positivity))

private lemma card_offdiag_gcd_eq_le {a b g : ℕ} (hg1 : 1 ≤ g)
    (hglt : g < (Finset.Icc a b).card) :
    (((Finset.Icc a b).offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) ≤
      4 * ((Finset.Icc a b).card : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
  let B := Finset.Icc a b
  let L := B.card
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
  let M := B.filter (fun m ↦ g ∣ m)
  have hsub : B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g) ⊆ M ×ˢ M := by
    intro p hp
    obtain ⟨hpP, hgcd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hpP
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, hgcd ▸ Nat.gcd_dvd_left p.1 p.2⟩,
      Finset.mem_filter.mpr ⟨hp2, hgcd ▸ Nat.gcd_dvd_right p.1 p.2⟩⟩
  have hM_card : (M.card : ℝ) ≤ 2 * (L : ℝ) / (g : ℝ) := by
    have h1R : ((M.card : ℕ) : ℝ) ≤ ((L / g : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show M.card ≤ L / g + 1 by
        have hL_eq : L = b + 1 - a := Nat.card_Icc a b
        rw [hL_eq]; exact card_dvd_Icc_le a b g hg1)
    have hdiv : ((L / g : ℕ) : ℝ) ≤ (L : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hgR]; exact_mod_cast Nat.div_mul_le_self L g
    have hge1 : 1 ≤ (L : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hgR, one_mul]; exact_mod_cast hglt.le
    linarith [show 2 * (L : ℝ) / (g : ℝ) = (L : ℝ) / (g : ℝ) + (L : ℝ) / (g : ℝ) by ring]
  have h1 : ((B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) ≤ (M.card : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_product M M).le
  calc ((B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) ≤ (M.card : ℝ) ^ 2 := h1
    _ ≤ (2 * (L : ℝ) / (g : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_card 2
    _ = 4 * (L : ℝ) ^ 2 / (g : ℝ) ^ 2 := by ring

private lemma sum_offDiag_eq {α : Type*} [DecidableEq α] (B : Finset α) (f : α → α → ℝ) :
    ∑ m ∈ B, ∑ n ∈ B.erase m, f m n = ∑ p ∈ B.offDiag, f p.1 p.2 := by
  have hsub : B.offDiag = (B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
  rw [hsub, Finset.sum_filter, Finset.sum_product' (f := fun m n ↦ if m ≠ n then f m n else 0)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← show B.filter (fun n ↦ m ≠ n) = B.erase m by ext n; simp [ne_comm, and_comm],
    Finset.sum_filter]

private lemma gcd_mem_Ico_offDiag {a b : ℕ} (ha : 1 ≤ a) {p : ℕ × ℕ}
    (hp : p ∈ (Finset.Icc a b).offDiag) :
    Nat.gcd p.1 p.2 ∈ Finset.Ico (1 : ℕ) (Finset.Icc a b).card := by
  obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
  simp only [Finset.mem_Icc] at hp1 hp2
  refine Finset.mem_Ico.mpr ⟨Nat.gcd_pos_of_pos_left p.2 (by omega), ?_⟩
  rw [Nat.card_Icc]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.gcd_dvd_right p.1 p.2) (Nat.gcd_dvd_left p.1 p.2)); omega
  · have := Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.gcd_dvd_left p.1 p.2) (Nat.gcd_dvd_right p.1 p.2)); omega

private lemma sum_inv_Ico_one_two_pow_le (r : ℕ) :
    ∑ g ∈ Finset.Ico (1 : ℕ) (2 ^ r), (g : ℝ)⁻¹ ≤ (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let A := Finset.Ico (1 : ℕ) (2 ^ r)
    let B := Finset.Ico (2 ^ r) (2 ^ (r + 1))
    have hunion : Finset.Ico (1 : ℕ) (2 ^ (r + 1)) = A ∪ B := by
      ext g; simp only [A, B, Finset.mem_Ico, Finset.mem_union]
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro g h1 h2; simp only [A, B, Finset.mem_Ico] at h1 h2; omega
    have hblock : ∑ g ∈ B, (g : ℝ)⁻¹ ≤ 1 := by
      have hcard : B.card = 2 ^ r := by simp [B, Nat.card_Ico, pow_succ]; omega
      calc ∑ g ∈ B, (g : ℝ)⁻¹
          ≤ ∑ _g ∈ B, ((2 : ℝ) ^ r)⁻¹ := Finset.sum_le_sum fun g hg ↦
            inv_anti₀ (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hg).1)
        _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ r)⁻¹ := by simp [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = 1 := mul_inv_cancel₀ (by positivity)
    rw [hunion, Finset.sum_union hdisj]; push_cast; linarith

/-- Dyadic GCD power sum bound for `k ≥ 2` and `1 ≤ r ≤ s`:
$\sum_{m \in D_r} \sum_{n \in D_s} \gcd(m, n)^k \le 2^{k r + s}$. -/
theorem dyadic_gcd_pow_sum_le {k r s : ℕ} (hk : 2 ≤ k) (_hr : 1 ≤ r) (_hrs : r ≤ s) :
    ∑ m ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r),
      ∑ n ∈ Finset.Ico (2 ^ (s - 1)) (2 ^ s), ((Nat.gcd m n : ℝ) ^ k) ≤
        (2 : ℝ) ^ (k * r + s) := by
  let P := Finset.Ico (2 ^ (r - 1)) (2 ^ r) ×ˢ Finset.Ico (2 ^ (s - 1)) (2 ^ s)
  have hgcd_mem : ∀ p ∈ P, Nat.gcd p.1 p.2 ∈ Finset.Ico (1 : ℕ) (2 ^ r) := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    have hm1 : 1 ≤ p.1 := le_trans Nat.one_le_two_pow hp.1.1
    exact Finset.mem_Ico.mpr ⟨Nat.gcd_pos_of_pos_left p.2 hm1,
      (Nat.gcd_le_left p.2 hm1).trans_lt hp.1.2⟩
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to hgcd_mem _]
  have hterm : ∀ g ∈ Finset.Ico (1 : ℕ) (2 ^ r),
      (∑ p ∈ P.filter (fun p ↦ Nat.gcd p.1 p.2 = g), ((Nat.gcd p.1 p.2 : ℝ) ^ k)) ≤
        (2 : ℝ) ^ (r + s) * (2 : ℝ) ^ (r * (k - 2)) := fun g hg ↦ by
    have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
    have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
    have hgk2 : (g : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ (r * (k - 2)) :=
      (pow_le_pow_left₀ hgR.le (by exact_mod_cast (Finset.mem_Ico.mp hg).2.le) _).trans_eq
        (pow_mul (2 : ℝ) r (k - 2)).symm
    calc ((P.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ) ^ k
        ≤ (((2 : ℝ) ^ r / (g : ℝ)) * ((2 : ℝ) ^ s / (g : ℝ))) *
            ((g : ℝ) ^ 2 * (2 : ℝ) ^ (r * (k - 2))) := by
          rw [show (g : ℝ) ^ k = (g : ℝ) ^ 2 * (g : ℝ) ^ (k - 2) by
            rw [← pow_add, show 2 + (k - 2) = k by omega]]
          exact mul_le_mul (card_dyadic_gcd_eq_le r s g hg1)
            (mul_le_mul_of_nonneg_left hgk2 (sq_nonneg _)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (r + s) * (2 : ℝ) ^ (r * (k - 2)) := by rw [pow_add]; field_simp [hgR.ne']
  calc ∑ g ∈ Finset.Ico (1 : ℕ) (2 ^ r),
        ∑ p ∈ P.filter (fun p ↦ Nat.gcd p.1 p.2 = g), ((Nat.gcd p.1 p.2 : ℝ) ^ k)
      ≤ ∑ _g ∈ Finset.Ico (1 : ℕ) (2 ^ r), (2 : ℝ) ^ (r + s) * (2 : ℝ) ^ (r * (k - 2)) :=
        Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ (r + s) * (2 : ℝ) ^ (r * (k - 2))) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ r) 1) (by positivity)
    _ = (2 : ℝ) ^ (k * r + s) := by
        rw [← pow_add, ← pow_add]; congr 1
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk; simp only [Nat.add_sub_cancel_left]; ring

/-- Off-diagonal interval GCD power sum bound for `k ≥ 2` and `B = Finset.Icc a b` (`1 ≤ a`):
$\sum_{m \in B} \sum_{n \in B \setminus \{m\}} \gcd(m, n)^k \le 4 |B|^{k + 1}$. -/
theorem offdiag_interval_gcd_pow_sum_le {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) :
    let B := Finset.Icc a b
    ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) ^ k) ≤ 4 * (B.card : ℝ) ^ (k + 1) := by
  intro B
  by_cases hL : B.card ≤ 1
  · have hzero : ∀ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) ^ k) = 0 := fun m hm ↦ by
      simp [Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hm]; omega)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; positivity
  · push Not at hL
    let L : ℕ := B.card
    rw [sum_offDiag_eq, ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ gcd_mem_Ico_offDiag ha hp) _]
    have hterm : ∀ g ∈ Finset.Ico (1 : ℕ) L,
        (∑ p ∈ B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g), ((Nat.gcd p.1 p.2 : ℝ) ^ k)) ≤
          4 * (L : ℝ) ^ k := fun g hg ↦ by
      have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
      have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
      have hgk2 : (g : ℝ) ^ (k - 2) ≤ (L : ℝ) ^ (k - 2) :=
        pow_le_pow_left₀ hgR.le (by exact_mod_cast (Finset.mem_Ico.mp hg).2.le) _
      calc ((B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ) ^ k
          ≤ (4 * (L : ℝ) ^ 2 / (g : ℝ) ^ 2) * ((g : ℝ) ^ 2 * (L : ℝ) ^ (k - 2)) := by
            rw [show (g : ℝ) ^ k = (g : ℝ) ^ 2 * (g : ℝ) ^ (k - 2) by
              rw [← pow_add, show 2 + (k - 2) = k by omega]]
            exact mul_le_mul (card_offdiag_gcd_eq_le hg1 (Finset.mem_Ico.mp hg).2)
              (mul_le_mul_of_nonneg_left hgk2 (sq_nonneg _)) (by positivity) (by positivity)
        _ = 4 * (L : ℝ) ^ k := by
            field_simp [hgR.ne']; rw [← pow_add, show 2 + (k - 2) = k by omega]
    calc ∑ g ∈ Finset.Ico (1 : ℕ) L,
          ∑ p ∈ B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g), ((Nat.gcd p.1 p.2 : ℝ) ^ k)
        ≤ ∑ _g ∈ Finset.Ico (1 : ℕ) L, 4 * (L : ℝ) ^ k := Finset.sum_le_sum hterm
      _ ≤ (L : ℝ) * (4 * (L : ℝ) ^ k) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) (by positivity)
      _ = 4 * (L : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

/-- Dyadic GCD-ratio power sum bound for `1 ≤ t` and `1 ≤ r ≤ s`. -/
theorem dyadic_gcd_div_pow_sum_le {t r s : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hrs : r ≤ s) :
    ∑ m ∈ Finset.Ico (2 ^ (r - 1)) (2 ^ r),
      ∑ n ∈ Finset.Ico (2 ^ (s - 1)) (2 ^ s), ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t ≤
        if t = 1 then 4 * (r + 1 : ℝ) * (2 : ℝ) ^ r
        else (2 : ℝ) ^ t * ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s)) := by
  let Dr : Finset ℕ := Finset.Ico (2 ^ (r - 1)) (2 ^ r)
  let Ds : Finset ℕ := Finset.Ico (2 ^ (s - 1)) (2 ^ s)
  have hinv_le : ∀ n ∈ Ds, ((n : ℝ)⁻¹) ^ t ≤ (2 : ℝ) ^ t / (2 : ℝ) ^ (t * s) := fun n hn ↦ by
    have hn_ge : (2 : ℝ) ^ (s - 1) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have h1 : (n : ℝ)⁻¹ ≤ (2 : ℝ) / (2 : ℝ) ^ s := by
      have hs_eq : (2 : ℝ) ^ s = (2 : ℝ) * (2 : ℝ) ^ (s - 1) := by
        rw [← pow_succ', show s - 1 + 1 = s by omega]
      rw [hs_eq, show (2 : ℝ) / ((2 : ℝ) * (2 : ℝ) ^ (s - 1)) = ((2 : ℝ) ^ (s - 1))⁻¹ by
        field_simp [(by positivity : (2 : ℝ) ^ (s - 1) ≠ 0)]]
      exact inv_anti₀ (by positivity) hn_ge
    calc ((n : ℝ)⁻¹) ^ t ≤ ((2 : ℝ) / (2 : ℝ) ^ s) ^ t :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg n)) h1 t
      _ = (2 : ℝ) ^ t / (2 : ℝ) ^ (t * s) := by rw [div_pow, ← pow_mul, mul_comm s t]
  split_ifs with ht1
  · subst ht1; simp only [pow_one, div_eq_mul_inv]
    let P := Dr ×ˢ Ds
    have hstep1 : (∑ m ∈ Dr, ∑ n ∈ Ds, (Nat.gcd m n : ℝ) * (n : ℝ)⁻¹) ≤
        ((2 : ℝ) / (2 : ℝ) ^ s) * ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) := by
      dsimp only [P]
      rw [Finset.sum_product' (f := fun m n ↦ (Nat.gcd m n : ℝ)), Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have h := hinv_le n hn; simp only [pow_one, one_mul] at h
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
    have hgcd_mem : ∀ p ∈ P, Nat.gcd p.1 p.2 ∈ Finset.Ico (1 : ℕ) (2 ^ r) := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
      have hm1 : 1 ≤ p.1 := le_trans Nat.one_le_two_pow hp.1.1
      exact Finset.mem_Ico.mpr ⟨Nat.gcd_pos_of_pos_left p.2 hm1,
        (Nat.gcd_le_left p.2 hm1).trans_lt hp.1.2⟩
    have hgcd_sum : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) ≤
        (2 : ℝ) ^ (r + s) * ∑ g ∈ Finset.Ico (1 : ℕ) (2 ^ r), (g : ℝ)⁻¹ := by
      rw [← Finset.sum_fiberwise_of_maps_to hgcd_mem _, Finset.mul_sum]
      refine Finset.sum_le_sum fun g hg ↦ ?_
      have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
      have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
      calc ((P.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ)
          ≤ (((2 : ℝ) ^ r / (g : ℝ)) * ((2 : ℝ) ^ s / (g : ℝ))) * (g : ℝ) :=
            mul_le_mul_of_nonneg_right (card_dyadic_gcd_eq_le r s g hg1) hgR.le
        _ = (2 : ℝ) ^ (r + s) * (g : ℝ)⁻¹ := by rw [pow_add]; field_simp [hgR.ne']
    calc (∑ m ∈ Dr, ∑ n ∈ Ds, (Nat.gcd m n : ℝ) * (n : ℝ)⁻¹)
        ≤ ((2 : ℝ) / (2 : ℝ) ^ s) * ((2 : ℝ) ^ (r + s) *
            ∑ g ∈ Finset.Ico (1 : ℕ) (2 ^ r), (g : ℝ)⁻¹) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hgcd_sum (by positivity))
      _ ≤ ((2 : ℝ) / (2 : ℝ) ^ s) * ((2 : ℝ) ^ (r + s) * (r : ℝ)) := by
          gcongr; exact sum_inv_Ico_one_two_pow_le r
      _ = 2 * (r : ℝ) * (2 : ℝ) ^ r := by
          rw [pow_add]; field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
      _ ≤ 4 * (r + 1 : ℝ) * (2 : ℝ) ^ r := by
          have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
  · calc ∑ m ∈ Dr, ∑ n ∈ Ds, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t
        ≤ ∑ m ∈ Dr, ∑ n ∈ Ds, ((Nat.gcd m n : ℝ) ^ t * ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * s))) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
          rw [div_eq_mul_inv, mul_pow]
          exact mul_le_mul_of_nonneg_left (hinv_le n hn) (by positivity)
      _ = ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * s)) * ∑ m ∈ Dr, ∑ n ∈ Ds, ((Nat.gcd m n : ℝ) ^ t) := by
          simp_rw [← Finset.sum_mul, mul_comm _ ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * s))]
      _ ≤ ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * s)) * (2 : ℝ) ^ (t * r + s) :=
          mul_le_mul_of_nonneg_left (dyadic_gcd_pow_sum_le (by omega) hr hrs) (by positivity)
      _ = (2 : ℝ) ^ t * ((2 : ℝ) ^ (t * r + s) / (2 : ℝ) ^ (t * s)) := by ring

/-- Off-diagonal partial-block GCD-ratio power sum bound for `1 ≤ t`, `1 ≤ R`, and
`B = Finset.Icc a b ⊆ Finset.Ico (2 ^ (R - 1)) (2 ^ R)`. -/
theorem offdiag_interval_gcd_div_pow_sum_le {t R a b : ℕ} (ht : 1 ≤ t) (_hR : 1 ≤ R)
    (hB_sub : Finset.Icc a b ⊆ Finset.Ico (2 ^ (R - 1)) (2 ^ R)) :
    let B := Finset.Icc a b
    ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t ≤
      8 * (2 : ℝ) ^ t * (R + 1 : ℝ) * (B.card : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℤ)) := by
  intro B
  by_cases hL : B.card ≤ 1
  · have hzero : ∀ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t = 0 := fun m hm ↦ by
      simp [Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hm]; omega)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; positivity
  · push Not at hL
    have hab : a ≤ b := by
      by_contra hlt; push Not at hlt; simp [B, Finset.Icc_eq_empty_of_lt hlt] at hL
    have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow
      (Finset.mem_Ico.mp (hB_sub (Finset.left_mem_Icc.mpr hab))).1
    let L : ℕ := B.card
    have hL_le_2R : L ≤ 2 ^ R :=
      (Finset.card_le_card hB_sub).trans ((Nat.card_Ico _ _).trans_le (Nat.sub_le _ _))
    have hinv_le : ∀ n ∈ B, ((n : ℝ)⁻¹) ^ t ≤ (2 : ℝ) ^ t / (2 : ℝ) ^ (t * R) := fun n hn ↦ by
      have hn_ge : (2 : ℝ) ^ (R - 1) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (hB_sub hn)).1
      have h1 : (n : ℝ)⁻¹ ≤ (2 : ℝ) / (2 : ℝ) ^ R := by
        have hR_eq : (2 : ℝ) ^ R = (2 : ℝ) * (2 : ℝ) ^ (R - 1) := by
          rw [← pow_succ', show R - 1 + 1 = R by omega]
        rw [hR_eq, show (2 : ℝ) / ((2 : ℝ) * (2 : ℝ) ^ (R - 1)) = ((2 : ℝ) ^ (R - 1))⁻¹ by
          field_simp [(by positivity : (2 : ℝ) ^ (R - 1) ≠ 0)]]
        exact inv_anti₀ (by positivity) hn_ge
      calc ((n : ℝ)⁻¹) ^ t ≤ ((2 : ℝ) / (2 : ℝ) ^ R) ^ t :=
            pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg n)) h1 t
        _ = (2 : ℝ) ^ t / (2 : ℝ) ^ (t * R) := by rw [div_pow, ← pow_mul, mul_comm R t]
    by_cases ht1 : t = 1
    · subst ht1; rw [sum_offDiag_eq]
      have hstep1 : ∑ p ∈ B.offDiag, ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) ^ 1 ≤
          ((2 : ℝ) / (2 : ℝ) ^ R) * ∑ p ∈ B.offDiag, (Nat.gcd p.1 p.2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
        have h := hinv_le p.2 (Finset.mem_offDiag.mp hp).2.1
        simp only [pow_one, one_mul, div_eq_mul_inv] at h ⊢
        exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
      have hgcd_sum : ∑ p ∈ B.offDiag, (Nat.gcd p.1 p.2 : ℝ) ≤
          4 * (L : ℝ) ^ 2 * ∑ g ∈ Finset.Ico (1 : ℕ) L, (g : ℝ)⁻¹ := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ gcd_mem_Ico_offDiag ha1 hp) _,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hg1 : 1 ≤ g := (Finset.mem_Ico.mp hg).1
        have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
        rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
          Finset.sum_const, nsmul_eq_mul]
        calc ((B.offDiag.filter (fun p ↦ Nat.gcd p.1 p.2 = g)).card : ℝ) * (g : ℝ)
            ≤ (4 * (L : ℝ) ^ 2 / (g : ℝ) ^ 2) * (g : ℝ) :=
              mul_le_mul_of_nonneg_right
                (card_offdiag_gcd_eq_le hg1 (Finset.mem_Ico.mp hg).2) hgR.le
          _ = 4 * (L : ℝ) ^ 2 * (g : ℝ)⁻¹ := by field_simp [hgR.ne']
      have hharm : ∑ g ∈ Finset.Ico (1 : ℕ) L, (g : ℝ)⁻¹ ≤ (R + 1 : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hL_le_2R)
          fun _ _ _ ↦ by positivity).trans ((sum_inv_Ico_one_two_pow_le R).trans (by linarith))
      calc ∑ p ∈ B.offDiag, ((Nat.gcd p.1 p.2 : ℝ) / (p.2 : ℝ)) ^ 1
          ≤ ((2 : ℝ) / (2 : ℝ) ^ R) * (4 * (L : ℝ) ^ 2 * (R + 1 : ℝ)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left
              (hgcd_sum.trans (mul_le_mul_of_nonneg_left hharm (by positivity))) (by positivity))
        _ ≤ 8 * (2 : ℝ) ^ 1 * (R + 1 : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℤ)) := by
            rw [zpow_neg, zpow_natCast, pow_one]
            have hnn : 0 ≤ (R + 1 : ℝ) * (L : ℝ) ^ 2 * ((2 : ℝ) ^ R)⁻¹ := by positivity
            linarith [show ((2 : ℝ) / (2 : ℝ) ^ R) * (4 * (L : ℝ) ^ 2 * (R + 1 : ℝ)) =
                8 * ((R + 1 : ℝ) * (L : ℝ) ^ 2 * ((2 : ℝ) ^ R)⁻¹) by ring,
              show 8 * (2 : ℝ) * (R + 1 : ℝ) * (L : ℝ) ^ 2 * ((2 : ℝ) ^ R)⁻¹ =
                16 * ((R + 1 : ℝ) * (L : ℝ) ^ 2 * ((2 : ℝ) ^ R)⁻¹) by ring]
    · have hpow_le : ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t ≤
          ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R)) * (4 * (L : ℝ) ^ (t + 1)) := by
        calc ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t
            ≤ ∑ m ∈ B, ∑ n ∈ B.erase m,
                ((Nat.gcd m n : ℝ) ^ t * ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R))) := by
              refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
              rw [div_eq_mul_inv, mul_pow]
              exact mul_le_mul_of_nonneg_left (hinv_le n (Finset.mem_of_mem_erase hn))
                (by positivity)
          _ = ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R)) *
                ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) ^ t) := by
              simp_rw [← Finset.sum_mul, mul_comm _ ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R))]
          _ ≤ ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R)) * (4 * (L : ℝ) ^ (t + 1)) :=
              mul_le_mul_of_nonneg_left
                (offdiag_interval_gcd_pow_sum_le (by omega) ha1) (by positivity)
      have hL_pow : (L : ℝ) ^ (t + 1) ≤ (L : ℝ) ^ 2 * (2 : ℝ) ^ ((t - 1) * R) := by
        calc (L : ℝ) ^ (t + 1) = (L : ℝ) ^ 2 * (L : ℝ) ^ (t - 1) := by
              rw [← pow_add, show 2 + (t - 1) = t + 1 by omega]
          _ ≤ (L : ℝ) ^ 2 * ((2 : ℝ) ^ R) ^ (t - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast hL_le_2R) _) (sq_nonneg _)
          _ = (L : ℝ) ^ 2 * (2 : ℝ) ^ ((t - 1) * R) := by rw [← pow_mul, mul_comm R (t - 1)]
      calc ∑ m ∈ B, ∑ n ∈ B.erase m, ((Nat.gcd m n : ℝ) / (n : ℝ)) ^ t
          ≤ ((2 : ℝ) ^ t / (2 : ℝ) ^ (t * R)) * (4 * ((L : ℝ) ^ 2 * (2 : ℝ) ^ ((t - 1) * R))) :=
            hpow_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL_pow zero_le_four) (by positivity))
        _ = 4 * (2 : ℝ) ^ t * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℤ)) := by
            have htR : (2 : ℝ) ^ (t * R) = (2 : ℝ) ^ R * (2 : ℝ) ^ ((t - 1) * R) := by
              rw [← pow_add]; congr 1
              obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
              simp only [Nat.add_sub_cancel_left]; ring
            rw [htR, zpow_neg, zpow_natCast]
            field_simp [(by positivity : (2 : ℝ) ^ R ≠ 0),
              (by positivity : (2 : ℝ) ^ ((t - 1) * R) ≠ 0)]
        _ ≤ 8 * (2 : ℝ) ^ t * (R + 1 : ℝ) * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℤ)) := by
            have : (1 : ℝ) ≤ R + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
            nlinarith [(by positivity : 0 ≤ (2 : ℝ) ^ t * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(R : ℤ)))]

end Papers.arxiv_2412_12070
