module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Euclidean.DiskUnionEuler

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disk Union Area `V_n`, Polar Ray-Envelope Integral, and Closed-Form `W_n` Definitions

Exact Lebesgue area `V_n` of the union of closed disks centered at `r_i` of radius `‖r_i‖` in
`EuclideanSpace ℝ (Fin 2)`, rotation invariance and quadratic radial scaling to the unit-normalized
area `W_n`, the polar-coordinate ray-envelope formula, and the closed-form function `closedFormW`
with its specializations for `n = 2`, `n = 3`, and the interior all-acute regime (`n ≥ 4`).

## Main declarations

* `Papers.«arxiv-2409.06068».sniperDisk`, `Papers.«arxiv-2409.06068».sniperDiskUnion`,
  `Papers.«arxiv-2409.06068».diskUnionVol`, `Papers.«arxiv-2409.06068».diskUnionVol_planarRot`,
  `Papers.«arxiv-2409.06068».diskUnionVol_smul`.
* `Papers.«arxiv-2409.06068».unitTuple`, `Papers.«arxiv-2409.06068».paramTuple`,
  `Papers.«arxiv-2409.06068».diskUnionUnitArea`,
  `Papers.«arxiv-2409.06068».diskUnionVol_paramTuple`.
* `Papers.«arxiv-2409.06068».maxRayBound`, `Papers.«arxiv-2409.06068».diskUnionVol_eq_integral`,
  `Papers.«arxiv-2409.06068».diskUnionVol_eq_integral_shift`.
* `Papers.«arxiv-2409.06068».alphaAngle`, `Papers.«arxiv-2409.06068».betaAngle`,
  `Papers.«arxiv-2409.06068».closedFormW`, `Papers.«arxiv-2409.06068».closedFormW_two`,
  `Papers.«arxiv-2409.06068».closedFormW_three_of_lt_pi`,
  `Papers.«arxiv-2409.06068».closedFormW_three_of_pi_le`,
  `Papers.«arxiv-2409.06068».closedFormW_of_all_lt_pi`.

## Source correspondence

* `main.tex`, Section 2 (`W_n` / `V_n`) and Section 3 (triangle
  partition and closed-form `W_n` for `n = 2`, `n = 3`, and
  `\label{eq.n=3 with all angles interior}`, extended to `n \in \{4, 5\}`).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped Real InnerProductSpace Pointwise

/-! ### Section 1: Sniper Disks, Unions, Symmetries, and Scaling -/

section DiskVol

/-- The closed disk centered at `p : EuclideanSpace ℝ (Fin 2)` of radius `‖p‖`, whose boundary
passes through the origin. -/
noncomputable def sniperDisk (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall p ‖p‖

/-- Definitional unfolding of `sniperDisk`. -/
theorem sniperDisk_def (p : EuclideanSpace ℝ (Fin 2)) :
    sniperDisk p = Metric.closedBall p ‖p‖ := rfl

/-- Membership characterization for `sniperDisk`. -/
@[simp, grind =]
theorem mem_sniperDisk_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ sniperDisk p ↔ dist q p ≤ ‖p‖ :=
  Metric.mem_closedBall

/-- Inner-product characterization of `sniperDisk`: `q ∈ sniperDisk p` iff
`‖q‖ ^ 2 ≤ 2 * ⟪q, p⟫_ℝ`. -/
theorem mem_sniperDisk_iff_norm_sq {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ sniperDisk p ↔ ‖q‖ ^ 2 ≤ 2 * ⟪q, p⟫_ℝ := by
  rw [mem_sniperDisk_iff, ← sq_le_sq₀ dist_nonneg (norm_nonneg p), dist_eq_norm,
    norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- Every `sniperDisk p` contains the origin `0`. -/
theorem zero_mem_sniperDisk (p : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ sniperDisk p := by
  simp [mem_sniperDisk_iff]

/-- Every `sniperDisk p` is closed in `ℝ²`. -/
theorem isClosed_sniperDisk (p : EuclideanSpace ℝ (Fin 2)) : IsClosed (sniperDisk p) :=
  Metric.isClosed_closedBall

/-- Every `sniperDisk p` is compact in `ℝ²`. -/
theorem isCompact_sniperDisk (p : EuclideanSpace ℝ (Fin 2)) : IsCompact (sniperDisk p) :=
  isCompact_closedBall p ‖p‖

/-- Every `sniperDisk p` is Borel measurable. -/
theorem measurableSet_sniperDisk (p : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (sniperDisk p) :=
  (isClosed_sniperDisk p).measurableSet

/-- Image of `sniperDisk p` under planar rotation `planarRot θ`. -/
theorem planarRot_image_sniperDisk (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRot θ '' sniperDisk p = sniperDisk (planarRot θ p) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sniperDisk_iff, (planarRot θ).isometry.dist_eq, (planarRot θ).norm_map]
    exact mem_sniperDisk_iff.mp hx
  · intro hq
    refine ⟨(planarRot θ).symm q, ?_, (planarRot θ).apply_symm_apply q⟩
    rw [mem_sniperDisk_iff] at hq ⊢
    rw [← (planarRot θ).isometry.dist_eq, (planarRot θ).apply_symm_apply,
      ← (planarRot θ).norm_map]
    exact hq

/-- Scaling `sniperDisk` by a positive scalar `0 < c`. -/
theorem smul_image_sniperDisk {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin 2)) :
    (c • ·) '' sniperDisk p = sniperDisk (c • p) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sniperDisk_iff, dist_eq_norm, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (mem_sniperDisk_iff.mp hx) hc.le
  · intro hq
    refine ⟨c⁻¹ • q, ?_, ?_⟩
    · rw [mem_sniperDisk_iff, dist_eq_norm] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg hc.le] at hq
      have hq' : ‖c • (c⁻¹ • q - p)‖ ≤ c * ‖p‖ := by
        simpa [smul_sub, smul_smul, hc.ne'] using hq
      rw [norm_smul, Real.norm_of_nonneg hc.le] at hq'
      exact le_of_mul_le_mul_left hq' hc
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The union `⋃ i, sniperDisk (r i)` of the sniper disks associated to `r : Fin n → ℝ²`. -/
noncomputable def sniperDiskUnion {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i, sniperDisk (r i)

/-- Definitional unfolding of `sniperDiskUnion`. -/
theorem sniperDiskUnion_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    sniperDiskUnion r = ⋃ i, sniperDisk (r i) := rfl

/-- Membership characterization for `sniperDiskUnion`. -/
@[simp, grind =]
theorem mem_sniperDiskUnion_iff {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ sniperDiskUnion r ↔ ∃ i, dist q (r i) ≤ ‖r i‖ := by
  simp [sniperDiskUnion_def]

/-- When all centers share the same radius `R`, `sniperDiskUnion` coincides with
`EuclideanGeometry.diskUnion R (Finset.univ.image r)`. -/
theorem sniperDiskUnion_eq_diskUnion_of_norm_eq {n : ℕ} {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    {R : ℝ} (hR : ∀ i, ‖r i‖ = R) :
    sniperDiskUnion r = EuclideanGeometry.diskUnion R (Finset.univ.image r) := by
  ext q
  simp only [mem_sniperDiskUnion_iff, EuclideanGeometry.mem_diskUnion, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨r i, ⟨i, rfl⟩, by simpa [hR i] using hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, by simpa [hR i] using hi⟩

/-- Every `sniperDiskUnion r` is closed in `ℝ²`. -/
theorem isClosed_sniperDiskUnion {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsClosed (sniperDiskUnion r) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_sniperDisk (r i)

/-- Every `sniperDiskUnion r` is compact in `ℝ²`. -/
theorem isCompact_sniperDiskUnion {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (sniperDiskUnion r) :=
  isCompact_iUnion fun i ↦ isCompact_sniperDisk (r i)

/-- Every `sniperDiskUnion r` is Borel measurable. -/
theorem measurableSet_sniperDiskUnion {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (sniperDiskUnion r) :=
  (isClosed_sniperDiskUnion r).measurableSet

/-- Area `V_n(r)` of the union of closed disks `⋃ i, closedBall (r i) ‖r i‖`. -/
noncomputable def diskUnionVol {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  volume.real (sniperDiskUnion r)

/-- Definitional unfolding of `diskUnionVol`. -/
theorem diskUnionVol_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    diskUnionVol r = volume.real (sniperDiskUnion r) := rfl

/-- `diskUnionVol r` is always nonnegative. -/
theorem diskUnionVol_nonneg {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diskUnionVol r :=
  measureReal_nonneg

/-- Planar rotation invariance of `diskUnionVol`. -/
theorem diskUnionVol_planarRot {n : ℕ} (θ : ℝ) (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    diskUnionVol (fun i ↦ planarRot θ (r i)) = diskUnionVol r := by
  rw [diskUnionVol_def, diskUnionVol_def, measureReal_def, measureReal_def]
  have hpre : planarRot θ ⁻¹' sniperDiskUnion (fun i ↦ planarRot θ (r i)) =
      sniperDiskUnion r := by
    ext q
    simp only [mem_preimage, mem_sniperDiskUnion_iff, (planarRot θ).isometry.dist_eq,
      (planarRot θ).norm_map]
  rw [← hpre, (planarRot θ).measurePreserving.measure_preimage
    (measurableSet_sniperDiskUnion _).nullMeasurableSet]

/-- Quadratic radial scaling `diskUnionVol (fun i ↦ c • r i) = c ^ 2 * diskUnionVol r` for
`0 ≤ c`. -/
theorem diskUnionVol_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    diskUnionVol (fun i ↦ c • r i) = c ^ 2 * diskUnionVol r := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    rw [diskUnionVol_def, measureReal_def]
    have hfun : (fun i : Fin n ↦ (0 : ℝ) • r i) = fun _ ↦ 0 := funext fun _ ↦ zero_smul ℝ _
    rw [hfun]
    have hsub : sniperDiskUnion (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin 2))) ⊆
        ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro q hq
      rcases mem_sniperDiskUnion_iff.mp hq with ⟨_, hi⟩
      rw [norm_zero, dist_zero_right] at hi
      exact Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp hi)
    have hvol : volume (sniperDiskUnion (fun _ : Fin n ↦
        (0 : EuclideanSpace ℝ (Fin 2)))) = 0 :=
      measure_mono_null hsub (measure_singleton 0)
    simpa using congrArg ENNReal.toReal hvol
  · rw [diskUnionVol_def, diskUnionVol_def, measureReal_def, measureReal_def]
    have hset : sniperDiskUnion (fun i ↦ c • r i) = c • sniperDiskUnion r := by
      rw [sniperDiskUnion_def, sniperDiskUnion_def, Set.smul_set_iUnion]
      refine Set.iUnion_congr fun i ↦ ?_
      exact (smul_image_sniperDisk hcpos (r i)).symm
    rw [hset, Measure.addHaar_smul volume c (sniperDiskUnion r),
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hc 2), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc 2)]

end DiskVol

/-! ### Section 2: Polar Parametrization `unitTuple`, `paramTuple`, and `W_n` -/

section UnitTuple

/-- Cumulative angle `∑_{k < i} θs k` for `i : Fin n`. -/
def cumAngle {n : ℕ} (θs : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (·.1 < i.1), θs k

/-- Cumulative radius factor `∏_{k < i} ts k` for `i : Fin n`. -/
def cumRad {n : ℕ} (ts : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (·.1 < i.1), ts k

/-- Canonical unit-normalized `n`-tuple of planar snipers from angle gaps `θs` and radial ratios
`ts`, placing sniper `0` at `(1, 0)`. -/
noncomputable def unitTuple {n : ℕ} (θs ts : Fin (n - 1) → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ cumRad ts i • unitDir (cumAngle θs i)

/-- Full `2n`-parameter tuple `F(θ, θs, r, ts)` rotated by `θ` and scaled by `r`. -/
noncomputable def paramTuple {n : ℕ} (θ r : ℝ) (θs ts : Fin (n - 1) → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (r * cumRad ts i) • unitDir (θ + cumAngle θs i)

/-- Unit-normalized disk union area `W_n(θs, ts) = V_n(unitTuple θs ts)`. -/
noncomputable def diskUnionUnitArea {n : ℕ} (θs ts : Fin (n - 1) → ℝ) : ℝ :=
  diskUnionVol (unitTuple θs ts)

/-- Definitional unfolding of `cumAngle`. -/
theorem cumAngle_def {n : ℕ} (θs : Fin (n - 1) → ℝ) (i : Fin n) :
    cumAngle θs i = ∑ k ∈ Finset.univ.filter (·.1 < i.1), θs k := rfl

/-- Definitional unfolding of `cumRad`. -/
theorem cumRad_def {n : ℕ} (ts : Fin (n - 1) → ℝ) (i : Fin n) :
    cumRad ts i = ∏ k ∈ Finset.univ.filter (·.1 < i.1), ts k := rfl

/-- Definitional unfolding of `unitTuple`. -/
theorem unitTuple_def {n : ℕ} (θs ts : Fin (n - 1) → ℝ) (i : Fin n) :
    unitTuple θs ts i = cumRad ts i • unitDir (cumAngle θs i) := rfl

/-- Definitional unfolding of `paramTuple`. -/
theorem paramTuple_def {n : ℕ} (θ r : ℝ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) :
    paramTuple θ r θs ts i = (r * cumRad ts i) • unitDir (θ + cumAngle θs i) := rfl

/-- Definitional unfolding of `diskUnionUnitArea`. -/
theorem diskUnionUnitArea_def {n : ℕ} (θs ts : Fin (n - 1) → ℝ) :
    diskUnionUnitArea θs ts = diskUnionVol (unitTuple θs ts) := rfl

@[simp]
theorem cumAngle_zero {n : ℕ} [NeZero n] (θs : Fin (n - 1) → ℝ) :
    cumAngle θs 0 = 0 := by
  simp [cumAngle_def]

@[simp]
theorem cumRad_zero {n : ℕ} [NeZero n] (ts : Fin (n - 1) → ℝ) :
    cumRad ts 0 = 1 := by
  simp [cumRad_def]

theorem cumAngle_mk_zero {n : ℕ} (hn : 0 < n) (θs : Fin (n - 1) → ℝ) :
    cumAngle θs ⟨0, hn⟩ = 0 := by
  simp [cumAngle_def]

theorem cumRad_mk_zero {n : ℕ} (hn : 0 < n) (ts : Fin (n - 1) → ℝ) :
    cumRad ts ⟨0, hn⟩ = 1 := by
  simp [cumRad_def]

@[simp]
theorem unitTuple_zero {n : ℕ} [NeZero n] (θs ts : Fin (n - 1) → ℝ) :
    unitTuple θs ts 0 = planarPoint 1 0 := by
  simp [unitTuple_def, unitDir_zero]

/-- Positivity of `cumRad ts i` when all ratios `ts k` are positive. -/
theorem cumRad_pos {n : ℕ} {ts : Fin (n - 1) → ℝ} (ht : ∀ k, 0 < ts k) (i : Fin n) :
    0 < cumRad ts i :=
  Finset.prod_pos fun k _ ↦ ht k

/-- Norm of `unitTuple θs ts i` when `0 < ts k` for all `k`. -/
theorem norm_unitTuple {n : ℕ} {θs ts : Fin (n - 1) → ℝ} (ht : ∀ k, 0 < ts k) (i : Fin n) :
    ‖unitTuple θs ts i‖ = cumRad ts i := by
  rw [unitTuple_def, norm_smul, Real.norm_of_nonneg (cumRad_pos ht i).le, norm_unitDir, mul_one]

/-- Decomposition of `paramTuple` into scaling by `r` and rotation by `θ` applied to
`unitTuple`. -/
theorem paramTuple_eq_smul_planarRot {n : ℕ} (θ r : ℝ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) :
    paramTuple θ r θs ts i = r • planarRot θ (unitTuple θs ts i) := by
  rw [paramTuple_def, unitTuple_def, map_smul, planarRot_unitDir, smul_smul]

/-- Quadratic/rotation scaling law `V_n(F(θ, θs, r, ts)) = r^2 * W_n(θs, ts)` for `0 ≤ r`. -/
theorem diskUnionVol_paramTuple {n : ℕ} (θ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (θs ts : Fin (n - 1) → ℝ) :
    diskUnionVol (paramTuple θ r θs ts) = r ^ 2 * diskUnionUnitArea θs ts := by
  have hfun : paramTuple θ r θs ts = fun i ↦ r • planarRot θ (unitTuple θs ts i) :=
    funext (paramTuple_eq_smul_planarRot θ r θs ts)
  rw [hfun, diskUnionVol_smul hr, diskUnionVol_planarRot, diskUnionUnitArea_def]

end UnitTuple

/-! ### Section 3: Polar Ray-Envelope Integral Formula -/

section PolarRayEnvelope

/-- Nonnegative polar ray envelope `max_{i} max 0 (2 * ⟪unitDir φ, r i⟫_ℝ)` in direction `φ`. -/
noncomputable def maxRayBound {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ max 0 (2 * ⟪unitDir φ, r i⟫_ℝ)
  else 0

/-- Definitional unfolding of `maxRayBound`. -/
theorem maxRayBound_def {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    maxRayBound r φ =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h fun i ↦ max 0 (2 * ⟪unitDir φ, r i⟫_ℝ)
      else 0 := rfl

/-- `maxRayBound r φ` is always nonnegative. -/
theorem maxRayBound_nonneg {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    0 ≤ maxRayBound r φ := by
  rw [maxRayBound_def]
  split_ifs with h
  · rcases h with ⟨i, hi⟩
    exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (fun j ↦ max 0 (2 * ⟪unitDir φ, r j⟫_ℝ)) hi)
  · exact le_rfl

/-- Lower bound `2 * ⟪unitDir φ, r i⟫_ℝ ≤ maxRayBound r φ` for every center `r i`. -/
theorem two_mul_inner_le_maxRayBound {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : ℝ) (i : Fin n) :
    2 * ⟪unitDir φ, r i⟫_ℝ ≤ maxRayBound r φ := by
  rw [maxRayBound_def]
  split_ifs with h
  · exact le_trans (le_max_right 0 _)
      (Finset.le_sup' (fun j ↦ max 0 (2 * ⟪unitDir φ, r j⟫_ℝ)) (Finset.mem_univ i))
  · exact (h ⟨i, Finset.mem_univ i⟩).elim

/-- Upper bound: if `∀ k, 2 * ⟪unitDir φ, r k⟫_ℝ ≤ M` and `0 ≤ M`, then `maxRayBound r φ ≤ M`. -/
theorem maxRayBound_le {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) (φ M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ k : Fin n, 2 * ⟪unitDir φ, r k⟫_ℝ ≤ M) :
    maxRayBound r φ ≤ M := by
  rw [maxRayBound_def]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact fun k _ ↦ max_le hM (hle k)
  · exact hM

/-- Equivalence between `0 < ρ` ray membership in `sniperDiskUnion r` and `ρ ≤ maxRayBound r φ`. -/
theorem smul_unitDir_mem_sniperDiskUnion_iff {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2))
    {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ρ • unitDir φ ∈ sniperDiskUnion r ↔ ρ ≤ maxRayBound r φ := by
  rw [sniperDiskUnion_def, Set.mem_iUnion]
  have hnorm : ‖ρ • unitDir φ‖ ^ 2 = ρ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_unitDir, mul_one]
  have heq : (∃ i, ρ • unitDir φ ∈ sniperDisk (r i)) ↔ ∃ i, ρ ≤ 2 * ⟪unitDir φ, r i⟫_ℝ := by
    refine exists_congr fun i ↦ ?_
    rw [mem_sniperDisk_iff_norm_sq, hnorm, inner_smul_left, starRingEnd_apply, star_trivial,
      show 2 * (ρ * ⟪unitDir φ, r i⟫_ℝ) = ρ * (2 * ⟪unitDir φ, r i⟫_ℝ) by ring,
      sq, mul_le_mul_iff_right₀ hρ]
  rw [heq, maxRayBound_def]
  split_ifs with h
  · rw [Finset.le_sup'_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, le_max_of_le_right hi⟩
    · rintro ⟨i, _, hi⟩
      rcases le_max_iff.mp hi with h0 | hi'
      · linarith
      · exact ⟨i, hi'⟩
  · constructor
    · rintro ⟨i, _⟩
      exact (h ⟨i, Finset.mem_univ i⟩).elim
    · intro h0
      linarith

/-- `maxRayBound r` is `2 * π`-periodic in the angle `φ`. -/
theorem maxRayBound_periodic {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (maxRayBound r) (2 * Real.pi) := fun φ ↦ by
  simp only [maxRayBound_def, unitDir_add_two_pi]

private lemma continuous_unitDir : Continuous unitDir := by
  have h : unitDir = fun θ ↦ planarPoint (Real.cos θ) (Real.sin θ) := rfl
  rw [h]
  refine continuous_planarPoint.comp (Real.continuous_cos.prodMk Real.continuous_sin)

/-- `maxRayBound r` is continuous in the angle `φ`. -/
theorem continuous_maxRayBound {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Continuous (maxRayBound r) := by
  rw [show maxRayBound r = fun φ ↦
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h fun i ↦ max 0 (2 * ⟪unitDir φ, r i⟫_ℝ)
      else 0 from rfl]
  split_ifs with h
  · have hterm : ∀ i : Fin n, Continuous fun φ ↦ max (0 : ℝ) (2 * ⟪unitDir φ, r i⟫_ℝ) := fun i ↦
      continuous_const.max (continuous_const.mul (continuous_unitDir.inner continuous_const))
    have hsup : ∀ s : Finset (Fin n), ∀ hs : s.Nonempty,
        Continuous fun φ ↦ s.sup' hs fun i ↦ max 0 (2 * ⟪unitDir φ, r i⟫_ℝ) := by
      intro s
      refine Finset.induction_on s (fun hs ↦ (Finset.not_nonempty_empty hs).elim) ?_
      intro a s ha ih _
      by_cases hs : s.Nonempty
      · simp only [Finset.sup'_insert hs]
        exact (hterm a).max (ih hs)
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        change Continuous fun φ ↦
          ({a} : Finset (Fin n)).sup' (Finset.singleton_nonempty a) fun i ↦
            max 0 (2 * ⟪unitDir φ, r i⟫_ℝ)
        simp only [Finset.sup'_singleton]
        exact hterm a
    exact hsup Finset.univ h
  · exact continuous_const

private lemma planeToComplexL2_symm_polarCoord_symm (p : ℝ × ℝ) :
    planeToComplexL2.symm (Complex.polarCoord.symm p) = p.1 • unitDir p.2 := by
  ext j
  fin_cases j
  · change (planeToComplexL2.symm (Complex.polarCoord.symm p)).ofLp 0 =
      (p.1 • unitDir p.2).ofLp 0
    rw [planeToComplexL2_symm_apply_zero, Complex.polarCoord_symm_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_zero, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · change (planeToComplexL2.symm (Complex.polarCoord.symm p)).ofLp 1 =
      (p.1 • unitDir p.2).ofLp 1
    rw [planeToComplexL2_symm_apply_one, Complex.polarCoord_symm_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_one, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- **Polar area identity for `diskUnionVol`**: for any `n : ℕ` and centers
`r : Fin n → EuclideanSpace ℝ (Fin 2)`,
`diskUnionVol r = ∫ φ in -π..π, (maxRayBound r φ) ^ 2 / 2`. -/
theorem diskUnionVol_eq_integral {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    diskUnionVol r = ∫ φ in -Real.pi..Real.pi, (maxRayBound r φ) ^ 2 / 2 := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := sniperDiskUnion r
  let B : Set ℂ := planeToComplexL2.symm ⁻¹' A
  have hA_meas : MeasurableSet A := measurableSet_sniperDiskUnion r
  have hB_meas : MeasurableSet B := hA_meas.preimage planeToComplexL2.symm.continuous.measurable
  have hvolAB : volume A = volume B := by
    simpa [B] using
      (measurePreserving_planeToComplexL2_symm.measure_preimage hA_meas.nullMeasurableSet).symm
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < p.1 ∧ p.1 ≤ maxRayBound r p.2}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-Real.pi) Real.pi} :=
      measurableSet_Ioo.preimage measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ maxRayBound r p.2} :=
      (isClosed_le continuous_fst ((continuous_maxRayBound r).comp continuous_snd)).measurableSet
    exact h1.inter (h2.inter h3)
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hind_eq :
      polarCoord.target.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • B.indicator (1 : ℂ → ENNReal)
            (Complex.polarCoord.symm p)) =
        S.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 := by
    ext ⟨ρ, φ⟩
    by_cases hp : (ρ, φ) ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      rw [polarCoord_target, Set.mem_prod] at hp
      have hmemB : Complex.polarCoord.symm (ρ, φ) ∈ B ↔ ρ ≤ maxRayBound r φ := by
        change planeToComplexL2.symm (Complex.polarCoord.symm (ρ, φ)) ∈ A ↔ _
        rw [planeToComplexL2_symm_polarCoord_symm]
        exact smul_unitDir_mem_sniperDiskUnion_iff r hp.1 φ
      by_cases hρ_le : ρ ≤ maxRayBound r φ
      · have hS_mem : (ρ, φ) ∈ S := ⟨hp.2, hp.1, hρ_le⟩
        have hB_mem : Complex.polarCoord.symm (ρ, φ) ∈ B := hmemB.mpr hρ_le
        rw [Set.indicator_of_mem hB_mem, Set.indicator_of_mem hS_mem]
        simp
      · have hS_nmem : (ρ, φ) ∉ S := fun h ↦ hρ_le h.2.2
        have hB_nmem : Complex.polarCoord.symm (ρ, φ) ∉ B := fun h ↦ hρ_le (hmemB.mp h)
        rw [Set.indicator_of_notMem hB_nmem, Set.indicator_of_notMem hS_nmem]
        simp
    · rw [Set.indicator_of_notMem hp]
      have hS_nmem : (ρ, φ) ∉ S := by
        intro h
        apply hp
        rw [polarCoord_target, Set.mem_prod]
        exact ⟨h.2.1, h.1⟩
      rw [Set.indicator_of_notMem hS_nmem]
  have hmeas_fun : Measurable fun p : ℝ × ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) p :=
    (ENNReal.measurable_ofReal.comp measurable_fst).indicator hS_meas
  have hvol_eq :
      volume A = ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((maxRayBound r φ) ^ 2 / 2) := by
    rw [hvolAB, ← lintegral_indicator_one hB_meas, ← Complex.lintegral_comp_polarCoord_symm,
      ← lintegral_indicator htarget_meas, hind_eq]
    change (∫⁻ p : ℝ × ℝ, S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) p
        ∂(volume.prod volume)) = _
    rw [lintegral_prod_symm _ hmeas_fun.aemeasurable]
    have hslice : ∀ φ : ℝ,
        (∫⁻ ρ : ℝ, S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, φ)) =
          (Set.Ioo (-Real.pi) Real.pi).indicator
            (fun ψ ↦ ENNReal.ofReal ((maxRayBound r ψ) ^ 2 / 2)) φ := by
      intro φ
      by_cases hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hφ]
        have hfun : (fun ρ : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, φ)) =
            (Set.Ioc 0 (maxRayBound r φ)).indicator fun ρ ↦ ENNReal.ofReal ρ := by
          ext ρ
          by_cases hρ : ρ ∈ Set.Ioc 0 (maxRayBound r φ)
          · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem (⟨hφ, hρ.1, hρ.2⟩ : (ρ, φ) ∈ S)]
          · rw [Set.indicator_of_notMem hρ,
              Set.indicator_of_notMem (fun h : (ρ, φ) ∈ S ↦ hρ ⟨h.2.1, h.2.2⟩)]
        rw [hfun, lintegral_indicator measurableSet_Ioc]
        have hnn : ∀ᵐ ρ ∂volume.restrict (Set.Ioc 0 (maxRayBound r φ)), 0 ≤ ρ := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Filter.Eventually.of_forall fun ρ hρ ↦ hρ.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x)
            continuous_id.integrableOn_Ioc hnn,
          ← intervalIntegral.integral_of_le (maxRayBound_nonneg r φ), integral_id]
        congr 1
        ring
      · rw [Set.indicator_of_notMem hφ]
        have hzero : (fun ρ : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, φ)) =
            fun _ ↦ 0 := by
          ext ρ
          exact Set.indicator_of_notMem (fun h : (ρ, φ) ∈ S ↦ hφ h.1) _
        rw [hzero]
        simp
    simp_rw [hslice]
    exact lintegral_indicator measurableSet_Ioo _
  have hint_pos : ∀ᵐ φ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      0 ≤ (maxRayBound r φ) ^ 2 / 2 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun _ _ ↦ by positivity
  have hint_fn : IntegrableOn (fun φ ↦ (maxRayBound r φ) ^ 2 / 2)
      (Set.Ioo (-Real.pi) Real.pi) := by
    have hcont : Continuous fun φ ↦ (maxRayBound r φ) ^ 2 / 2 :=
      ((continuous_maxRayBound r).pow 2).div_const 2
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [diskUnionVol_def, measureReal_def, hvol_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_fn hint_pos,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity),
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

/-- Shifted polar area identity: for any starting angle `a : ℝ`,
`diskUnionVol r = ∫ φ in a..(a + 2 * π), (maxRayBound r φ) ^ 2 / 2`. -/
theorem diskUnionVol_eq_integral_shift {n : ℕ} (r : Fin n → EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    diskUnionVol r = ∫ φ in a..(a + 2 * Real.pi), (maxRayBound r φ) ^ 2 / 2 := by
  rw [diskUnionVol_eq_integral]
  have hper : Function.Periodic (fun φ ↦ (maxRayBound r φ) ^ 2 / 2) (2 * Real.pi) := fun φ ↦ by
    simp [maxRayBound_periodic r φ]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) a
  have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h2] at h1
  exact h1

end PolarRayEnvelope

/-! ### Section 4: Triangle Angles and Closed-Form `closedFormW` -/

section ClosedForm

/-- Cyclic predecessor in `Fin n` (without requiring `[NeZero n]`). -/
def cyclicPrev {n : ℕ} (i : Fin n) : Fin n :=
  if _ : i.1 = 0 then ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) zero_lt_one⟩
  else ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

/-- Cyclic successor in `Fin n` (without requiring `[NeZero n]`). -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.2⟩

/-- Value of `cyclicPrev i`. -/
theorem cyclicPrev_val {n : ℕ} (i : Fin n) :
    (cyclicPrev i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  rw [cyclicPrev]
  split_ifs <;> rfl

/-- Value of `cyclicNext i`. -/
theorem cyclicNext_val {n : ℕ} (i : Fin n) :
    (cyclicNext i).1 = if i.1 + 1 < n then i.1 + 1 else 0 := by
  rw [cyclicNext]
  split_ifs <;> rfl

theorem cyclicPrev_cyclicNext {n : ℕ} (i : Fin n) : cyclicPrev (cyclicNext i) = i := by
  rcases i with ⟨i, hi⟩
  apply Fin.ext
  change (cyclicPrev (cyclicNext ⟨i, hi⟩)).1 = i
  rw [cyclicPrev_val, cyclicNext_val]
  dsimp only
  by_cases h : i + 1 < n
  · simp [h]
  · simp [h]
    omega

theorem cyclicNext_cyclicPrev {n : ℕ} (i : Fin n) : cyclicNext (cyclicPrev i) = i := by
  rcases i with ⟨i, hi⟩
  apply Fin.ext
  change (cyclicNext (cyclicPrev ⟨i, hi⟩)).1 = i
  rw [cyclicNext_val, cyclicPrev_val]
  dsimp only
  by_cases h : i = 0
  · simp [h, show ¬ (n - 1 + 1 < n) by omega]
  · simp [h, show i - 1 + 1 < n by omega]
    omega

theorem cyclicNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cyclicNext_val] at hv
  split_ifs at hv <;> omega

theorem cyclicPrev_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicPrev i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cyclicPrev_val] at hv
  split_ifs at hv <;> omega

/-- Full cycle of angle gaps `(θ_0, ..., θ_{n-1})` with `θ_{n-1} = 2 * π - ∑_{k < n-1} θ_k`. -/
noncomputable def thetaFull (n : ℕ) (θs : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 < n - 1 then θs ⟨i.1, h⟩ else 2 * Real.pi - ∑ k : Fin (n - 1), θs k

/-- Full cycle of radial ratios `(t_0, ..., t_{n-1})` with `t_{n-1} = (∏_{k < n-1} t_k)⁻¹`. -/
noncomputable def tFull (n : ℕ) (ts : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 < n - 1 then ts ⟨i.1, h⟩ else (∏ k : Fin (n - 1), ts k)⁻¹

/-- Triangle angle `α(θ, t)` opposite side `t` in the `(1, t, s)` triangle with interior angle
`min θ (2 * π - θ)` at the origin. -/
noncomputable def alphaAngle (θ t : ℝ) : ℝ :=
  let θ' := min θ (2 * Real.pi - θ)
  Real.arcsin (t * Real.sin θ' / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ'))

/-- Triangle angle `β(θ, t)` opposite side `1` in the `(1, t, s)` triangle with interior angle
`min θ (2 * π - θ)` at the origin. -/
noncomputable def betaAngle (θ t : ℝ) : ℝ :=
  let θ' := min θ (2 * Real.pi - θ)
  Real.arcsin (Real.sin θ' / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ'))

/-- Right sector cutoff angle for disk `i` (nonzero only when `thetaFull n θs i < π`). -/
noncomputable def sectorAlpha (n : ℕ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if thetaFull n θs i < Real.pi then alphaAngle (thetaFull n θs i) (tFull n ts i) else 0

/-- Left sector cutoff angle for disk `i` (nonzero only when `thetaFull n θs (cyclicPrev i) < π`).
-/
noncomputable def sectorBeta (n : ℕ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if thetaFull n θs (cyclicPrev i) < Real.pi then
    betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i))
  else 0

/-- Unified closed-form disk-union area `W_n(θs, ts)` for `n ≥ 2`. -/
noncomputable def closedFormW (n : ℕ) (θs ts : Fin (n - 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.pi - sectorAlpha n θs ts i - sectorBeta n θs ts i +
      Real.cos (sectorAlpha n θs ts i) * Real.sin (sectorAlpha n θs ts i) +
      Real.cos (sectorBeta n θs ts i) * Real.sin (sectorBeta n θs ts i)) *
      (cumRad ts i) ^ 2

/-- Definitional unfolding of `thetaFull`. -/
theorem thetaFull_def (n : ℕ) (θs : Fin (n - 1) → ℝ) (i : Fin n) :
    thetaFull n θs i =
      if h : i.1 < n - 1 then θs ⟨i.1, h⟩ else 2 * Real.pi - ∑ k : Fin (n - 1), θs k := rfl

/-- Definitional unfolding of `tFull`. -/
theorem tFull_def (n : ℕ) (ts : Fin (n - 1) → ℝ) (i : Fin n) :
    tFull n ts i =
      if h : i.1 < n - 1 then ts ⟨i.1, h⟩ else (∏ k : Fin (n - 1), ts k)⁻¹ := rfl

/-- Definitional unfolding of `alphaAngle`. -/
theorem alphaAngle_def (θ t : ℝ) :
    alphaAngle θ t =
      Real.arcsin (t * Real.sin (min θ (2 * Real.pi - θ)) /
        Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (min θ (2 * Real.pi - θ)))) := rfl

/-- Definitional unfolding of `betaAngle`. -/
theorem betaAngle_def (θ t : ℝ) :
    betaAngle θ t =
      Real.arcsin (Real.sin (min θ (2 * Real.pi - θ)) /
        Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (min θ (2 * Real.pi - θ)))) := rfl

/-- Definitional unfolding of `sectorAlpha`. -/
theorem sectorAlpha_def (n : ℕ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) :
    sectorAlpha n θs ts i =
      if thetaFull n θs i < Real.pi then alphaAngle (thetaFull n θs i) (tFull n ts i) else 0 := rfl

/-- Definitional unfolding of `sectorBeta`. -/
theorem sectorBeta_def (n : ℕ) (θs ts : Fin (n - 1) → ℝ) (i : Fin n) :
    sectorBeta n θs ts i =
      if thetaFull n θs (cyclicPrev i) < Real.pi then
        betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i))
      else 0 := rfl

/-- Definitional unfolding of `closedFormW`. -/
theorem closedFormW_def (n : ℕ) (θs ts : Fin (n - 1) → ℝ) :
    closedFormW n θs ts =
      ∑ i : Fin n,
        (Real.pi - sectorAlpha n θs ts i - sectorBeta n θs ts i +
          Real.cos (sectorAlpha n θs ts i) * Real.sin (sectorAlpha n θs ts i) +
          Real.cos (sectorBeta n θs ts i) * Real.sin (sectorBeta n θs ts i)) *
          (cumRad ts i) ^ 2 := rfl

private lemma sum_fin_eq_init_add_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ k : Fin (n - 1), f ⟨k.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    congr 1

private lemma prod_fin_eq_init_mul_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∏ i : Fin n, f i =
      (∏ k : Fin (n - 1), f ⟨k.1, by omega⟩) * f ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_castSucc]
    congr 1

/-- Sum of `thetaFull n θs` over `Fin n` equals `2 * π` when `0 < n`. -/
theorem sum_thetaFull {n : ℕ} (hn : 0 < n) (θs : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, thetaFull n θs i = 2 * Real.pi := by
  rw [sum_fin_eq_init_add_last hn]
  have hinit : ∀ k : Fin (n - 1), thetaFull n θs ⟨k.1, by omega⟩ = θs k := fun k ↦ by
    rw [thetaFull_def]
    split_ifs with h
    · rfl
    · exact (h k.2).elim
  have hlast : thetaFull n θs ⟨n - 1, by omega⟩ = 2 * Real.pi - ∑ k : Fin (n - 1), θs k := by
    rw [thetaFull_def]
    split_ifs with h
    · exact (Nat.lt_irrefl _ h).elim
    · rfl
  simp_rw [hinit, hlast]
  ring

/-- Product of `tFull n ts` over `Fin n` equals `1` when `0 < n` and all `ts k ≠ 0`. -/
theorem prod_tFull {n : ℕ} (hn : 0 < n) {ts : Fin (n - 1) → ℝ} (ht : ∀ k, ts k ≠ 0) :
    ∏ i : Fin n, tFull n ts i = 1 := by
  rw [prod_fin_eq_init_mul_last hn]
  have hinit : ∀ k : Fin (n - 1), tFull n ts ⟨k.1, by omega⟩ = ts k := fun k ↦ by
    rw [tFull_def]
    split_ifs with h
    · rfl
    · exact (h k.2).elim
  have hlast : tFull n ts ⟨n - 1, by omega⟩ = (∏ k : Fin (n - 1), ts k)⁻¹ := by
    rw [tFull_def]
    split_ifs with h
    · exact (Nat.lt_irrefl _ h).elim
    · rfl
  simp_rw [hinit, hlast]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ht k)

/-- Positivity of `tFull n ts i` when all `ts k > 0`. -/
theorem tFull_pos {n : ℕ} {ts : Fin (n - 1) → ℝ} (ht : ∀ k, 0 < ts k) (i : Fin n) :
    0 < tFull n ts i := by
  rw [tFull_def]
  split_ifs
  · exact ht _
  · exact inv_pos.mpr (Finset.prod_pos fun k _ ↦ ht k)

private lemma alphaAngle_swap_eq_betaAngle {θ t : ℝ} (ht : 0 < t) :
    alphaAngle (2 * Real.pi - θ) t⁻¹ = betaAngle θ t := by
  rw [alphaAngle_def, betaAngle_def]
  have hmin : min (2 * Real.pi - θ) (2 * Real.pi - (2 * Real.pi - θ)) =
      min θ (2 * Real.pi - θ) := by
    rw [show 2 * Real.pi - (2 * Real.pi - θ) = θ by ring, min_comm]
  rw [hmin]
  set θ' := min θ (2 * Real.pi - θ)
  have hrad : Real.sqrt (1 + (t⁻¹) ^ 2 - 2 * t⁻¹ * Real.cos θ') =
      t⁻¹ * Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ') := by
    have hnonneg : 0 ≤ 1 + t ^ 2 - 2 * t * Real.cos θ' := by
      have hc : -1 ≤ Real.cos θ' ∧ Real.cos θ' ≤ 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      nlinarith [sq_nonneg (t - 1), ht]
    have hmul : (t⁻¹) ^ 2 * (1 + t ^ 2 - 2 * t * Real.cos θ') =
        1 + (t⁻¹) ^ 2 - 2 * t⁻¹ * Real.cos θ' := by
      field_simp [ht.ne']
      ring
    rw [← hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht.le)]
  rw [hrad]
  congr 1
  field_simp [ht.ne']

private lemma betaAngle_swap_eq_alphaAngle {θ t : ℝ} (ht : 0 < t) :
    betaAngle (2 * Real.pi - θ) t⁻¹ = alphaAngle θ t := by
  rw [← alphaAngle_swap_eq_betaAngle (inv_pos.mpr ht), inv_inv,
    show 2 * Real.pi - (2 * Real.pi - θ) = θ by ring]

/-- Explicit evaluation of `closedFormW 2 ![θ₁] ![t₁]` for `0 < θ₁ < 2 * π` and `0 < t₁` (matching
the paper's `W_2` formula across all quadrants). -/
theorem closedFormW_two_of_pos {θ₁ t₁ : ℝ} (hθ₁ : θ₁ < Real.pi ∨ (Real.pi < θ₁ ∧ 0 < t₁)) :
    closedFormW 2 ![θ₁] ![t₁] =
      (Real.pi - alphaAngle θ₁ t₁) + (Real.pi - betaAngle θ₁ t₁) * t₁ ^ 2 +
        Real.cos (alphaAngle θ₁ t₁) * Real.sin (alphaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (betaAngle θ₁ t₁) * Real.sin (betaAngle θ₁ t₁) := by
  have h01 : cyclicPrev (0 : Fin 2) = 1 := by ext; rw [cyclicPrev_val]; simp
  have h11 : cyclicPrev (1 : Fin 2) = 0 := by ext; rw [cyclicPrev_val]; simp
  have hθf0 : thetaFull 2 ![θ₁] 0 = θ₁ := by simp [thetaFull_def]
  have hθf1 : thetaFull 2 ![θ₁] 1 = 2 * Real.pi - θ₁ := by simp [thetaFull_def]
  have htf0 : tFull 2 ![t₁] 0 = t₁ := by simp [tFull_def]
  have htf1 : tFull 2 ![t₁] 1 = t₁⁻¹ := by simp [tFull_def]
  have hcr0 : cumRad ![t₁] (0 : Fin 2) = 1 := by simp [cumRad_def]
  have hcr1 : cumRad ![t₁] (1 : Fin 2) = t₁ := by
    rw [cumRad_def]
    have hf : Finset.univ.filter (fun k : Fin 1 ↦ k.1 < (1 : Fin 2).1) = {0} := by
      ext k; fin_cases k; simp
    rw [hf, Finset.prod_singleton]
    rfl
  rw [closedFormW_def, Fin.sum_univ_two, sectorAlpha_def, sectorAlpha_def, sectorBeta_def,
    sectorBeta_def, h01, h11, hθf0, hθf1, htf0, htf1, hcr0, hcr1]
  rcases hθ₁ with hlt | ⟨_, htpos⟩
  · have hnlt : ¬ (2 * Real.pi - θ₁ < Real.pi) := by linarith
    simp only [hlt, hnlt, ↓reduceIte, one_pow, mul_one, sub_zero, Real.cos_zero,
      Real.sin_zero, mul_zero, add_zero]
    ring
  · have hnlt : ¬ (θ₁ < Real.pi) := by linarith
    have hlt2 : 2 * Real.pi - θ₁ < Real.pi := by linarith
    simp only [hnlt, hlt2, ↓reduceIte, one_pow, mul_one, sub_zero, Real.cos_zero,
      Real.sin_zero, mul_zero, add_zero, alphaAngle_swap_eq_betaAngle htpos,
      betaAngle_swap_eq_alphaAngle htpos]
    ring

/-- Explicit evaluation of `closedFormW 2 ![θ₁] ![t₁]` when `θ₁ < π`. -/
theorem closedFormW_two {θ₁ t₁ : ℝ} (hθ₁ : θ₁ < Real.pi) :
    closedFormW 2 ![θ₁] ![t₁] =
      (Real.pi - alphaAngle θ₁ t₁) + (Real.pi - betaAngle θ₁ t₁) * t₁ ^ 2 +
        Real.cos (alphaAngle θ₁ t₁) * Real.sin (alphaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (betaAngle θ₁ t₁) * Real.sin (betaAngle θ₁ t₁) :=
  closedFormW_two_of_pos (Or.inl hθ₁)

private lemma cumRad_three_two (t₁ t₂ : ℝ) : cumRad ![t₁, t₂] (2 : Fin 3) = t₁ * t₂ := by
  rw [cumRad_def]
  have hf : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (2 : Fin 3).1) = Finset.univ := by
    ext k; fin_cases k <;> simp
  rw [hf, Fin.prod_univ_two]
  rfl

private lemma cumRad_three_one (t₁ t₂ : ℝ) : cumRad ![t₁, t₂] (1 : Fin 3) = t₁ := by
  rw [cumRad_def]
  have hf : Finset.univ.filter (fun k : Fin 2 ↦ k.1 < (1 : Fin 3).1) = {0} := by
    ext k; fin_cases k <;> simp
  rw [hf, Finset.prod_singleton]
  rfl

/-- Explicit `W_3` formula when all three angle gaps `θ₁, θ₂, 2π - (θ₁ + θ₂)` lie in `(0, π)`. -/
theorem closedFormW_three_of_lt_pi {θ₁ θ₂ t₁ t₂ : ℝ} (h₁ : θ₁ < Real.pi) (h₂ : θ₂ < Real.pi)
    (h₃ : 2 * Real.pi - (θ₁ + θ₂) < Real.pi) :
    closedFormW 3 ![θ₁, θ₂] ![t₁, t₂] =
      (Real.pi - alphaAngle θ₁ t₁ - betaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹) +
        (Real.pi - alphaAngle θ₂ t₂ - betaAngle θ₁ t₁) * t₁ ^ 2 +
        (Real.pi - alphaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹ - betaAngle θ₂ t₂) *
          (t₁ * t₂) ^ 2 +
        Real.cos (alphaAngle θ₁ t₁) * Real.sin (alphaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (betaAngle θ₁ t₁) * Real.sin (betaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (alphaAngle θ₂ t₂) * Real.sin (alphaAngle θ₂ t₂) +
        (t₁ * t₂) ^ 2 * Real.cos (betaAngle θ₂ t₂) * Real.sin (betaAngle θ₂ t₂) +
        (t₁ * t₂) ^ 2 * Real.cos (alphaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹) *
          Real.sin (alphaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹) +
        Real.cos (betaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹) *
          Real.sin (betaAngle (2 * Real.pi - (θ₁ + θ₂)) (t₁ * t₂)⁻¹) := by
  have hp0 : cyclicPrev (0 : Fin 3) = 2 := by ext; rw [cyclicPrev_val]; simp
  have hp1 : cyclicPrev (1 : Fin 3) = 0 := by ext; rw [cyclicPrev_val]; simp
  have hp2 : cyclicPrev (2 : Fin 3) = 1 := by ext; rw [cyclicPrev_val]; simp
  have hθ0 : thetaFull 3 ![θ₁, θ₂] 0 = θ₁ := by simp [thetaFull_def]
  have hθ1 : thetaFull 3 ![θ₁, θ₂] 1 = θ₂ := by simp [thetaFull_def]
  have hθ2 : thetaFull 3 ![θ₁, θ₂] 2 = 2 * Real.pi - (θ₁ + θ₂) := by
    simp [thetaFull_def, Fin.sum_univ_two]
  have ht0 : tFull 3 ![t₁, t₂] 0 = t₁ := by simp [tFull_def]
  have ht1 : tFull 3 ![t₁, t₂] 1 = t₂ := by simp [tFull_def]
  have ht2 : tFull 3 ![t₁, t₂] 2 = (t₁ * t₂)⁻¹ := by
    simp [tFull_def, Fin.prod_univ_two]
  rw [closedFormW_def, Fin.sum_univ_three]
  simp only [sectorAlpha_def, sectorBeta_def, hp0, hp1, hp2, hθ0, hθ1, hθ2, ht0, ht1, ht2,
    h₁, h₂, h₃, ↓reduceIte, cumRad_zero, cumRad_three_one, cumRad_three_two]
  ring

/-- Explicit `W_3` formula when `θ₁, θ₂ < π` and `π ≤ 2π - (θ₁ + θ₂)`. -/
theorem closedFormW_three_of_pi_le {θ₁ θ₂ t₁ t₂ : ℝ} (h₁ : θ₁ < Real.pi) (h₂ : θ₂ < Real.pi)
    (h₃ : Real.pi ≤ 2 * Real.pi - (θ₁ + θ₂)) :
    closedFormW 3 ![θ₁, θ₂] ![t₁, t₂] =
      (Real.pi - alphaAngle θ₁ t₁) +
        (Real.pi - alphaAngle θ₂ t₂ - betaAngle θ₁ t₁) * t₁ ^ 2 +
        (Real.pi - betaAngle θ₂ t₂) * (t₁ * t₂) ^ 2 +
        Real.cos (alphaAngle θ₁ t₁) * Real.sin (alphaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (betaAngle θ₁ t₁) * Real.sin (betaAngle θ₁ t₁) +
        t₁ ^ 2 * Real.cos (alphaAngle θ₂ t₂) * Real.sin (alphaAngle θ₂ t₂) +
        (t₁ * t₂) ^ 2 * Real.cos (betaAngle θ₂ t₂) * Real.sin (betaAngle θ₂ t₂) := by
  have hp0 : cyclicPrev (0 : Fin 3) = 2 := by ext; rw [cyclicPrev_val]; simp
  have hp1 : cyclicPrev (1 : Fin 3) = 0 := by ext; rw [cyclicPrev_val]; simp
  have hp2 : cyclicPrev (2 : Fin 3) = 1 := by ext; rw [cyclicPrev_val]; simp
  have hθ0 : thetaFull 3 ![θ₁, θ₂] 0 = θ₁ := by simp [thetaFull_def]
  have hθ1 : thetaFull 3 ![θ₁, θ₂] 1 = θ₂ := by simp [thetaFull_def]
  have hθ2 : thetaFull 3 ![θ₁, θ₂] 2 = 2 * Real.pi - (θ₁ + θ₂) := by
    simp [thetaFull_def, Fin.sum_univ_two]
  have hnot : ¬ (2 * Real.pi - (θ₁ + θ₂) < Real.pi) := not_lt.mpr h₃
  have ht0 : tFull 3 ![t₁, t₂] 0 = t₁ := by simp [tFull_def]
  have ht1 : tFull 3 ![t₁, t₂] 1 = t₂ := by simp [tFull_def]
  rw [closedFormW_def, Fin.sum_univ_three]
  simp only [sectorAlpha_def, sectorBeta_def, hp0, hp1, hp2, hθ0, hθ1, hθ2, ht0, ht1,
    h₁, h₂, hnot, ↓reduceIte, cumRad_zero, cumRad_three_one, cumRad_three_two,
    Real.cos_zero, Real.sin_zero]
  ring

/-- Explicit general `W_n` formula when `thetaFull n θs i < π` for all `i : Fin n` (covering
`n = 4` and `n = 5`, as well as interior `n = 3`). -/
theorem closedFormW_of_all_lt_pi {n : ℕ} {θs ts : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin n, thetaFull n θs i < Real.pi) :
    closedFormW n θs ts =
      ∑ i : Fin n,
        (Real.pi - alphaAngle (thetaFull n θs i) (tFull n ts i) -
            betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i)) +
          Real.cos (alphaAngle (thetaFull n θs i) (tFull n ts i)) *
            Real.sin (alphaAngle (thetaFull n θs i) (tFull n ts i)) +
          Real.cos (betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i))) *
            Real.sin (betaAngle (thetaFull n θs (cyclicPrev i)) (tFull n ts (cyclicPrev i)))) *
          (cumRad ts i) ^ 2 := by
  rw [closedFormW_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sectorAlpha_def, sectorBeta_def, hθ i, hθ (cyclicPrev i), ↓reduceIte]

end ClosedForm

end Papers.arxiv_2409_06068
