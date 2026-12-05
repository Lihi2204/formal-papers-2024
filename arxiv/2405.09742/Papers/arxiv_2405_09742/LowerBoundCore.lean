module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.Optimization.FirstOrder.ZeroChainExt
public import Papers.arxiv_2405_09742.LowerBoundSpline

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth-Ball Penalized Hard Objective Core (`LowerBoundCore`)

Constructs the Arjevani–Cutkosky–style smooth radial contraction `ballMap`, the smooth Huber
radial penalty `huberPenalty`, the coordinate-reversed penalized zero-chain `penalizedCore`, and
the orthogonally rotated rescaled objective `smoothHardObjective` on `EuclideanSpace ℝ (Fin d)`.
Unlike the quintic truncation `zeroChainTruncated`, `penalizedCore` enforces `‖∇F(y)‖ ≥ 1 / 60`
unconditionally across all of `EuclideanSpace ℝ (Fin d)` whenever at least one compressed
coordinate `i < T` satisfies `|yHat_i| ≤ 1 / 2`, including queries with arbitrarily large norm.

## Main declarations

- `revEquiv`, `revChainIdx`: coordinate-reversal linear isometry aligning chain index `0` with
  the last basis vector (`northPole d`) stabilized by `Matrix.SpecialOrthogonalGroup.stabilizerEmb`.
- `ballScale`, `ballMap`, `ballMapDeriv`, `huberPenalty`: $C^2$ radial ball map (`‖ρ‖ ≤ R`,
  `1`-Lipschitz, `4 / R`-smooth derivative) and `α`-smooth Huber radial penalty (`≥ 0`).
- `penalizedCore`, `smoothHardObjective`: `96 * H0`-smooth, `(30 * H0 * lam * √T)`-Lipschitz
  objectives with suboptimality `≤ H0 * lam^2 * T` and unconditional stationary lower bound.

## Source correspondence

- `lower.tex`: `Corollary \ref{cor:lower-bound}` (Arjevani–Carmon–Duchi–Foster–Srebro 2019 and
  Cutkosky–Mehta–Orabona 2023 construction).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### 1. Coordinate-Reversal Isometry and Chain Indexing -/

section Reversal

/-- Linear isometry reversing coordinates on `EuclideanSpace ℝ (Fin d)`, aligning zero-chain
coordinate `0` with `northPole d` (`d - 1`) for `stabilizerEmb`. -/
def revEquiv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (Fin.rev i))
  invFun x := WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (Fin.rev i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    let e : Fin d ≃ Fin d := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    have hsq :
        ‖WithLp.toLp 2 (fun i : Fin d ↦ x.ofLp (Fin.rev i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact Fintype.sum_equiv e
        (fun i : Fin d ↦ (x.ofLp (Fin.rev i)) ^ 2)
        (fun j : Fin d ↦ (x.ofLp j) ^ 2) (fun _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp hsq

@[simp]
theorem revEquiv_apply_ofLp (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (revEquiv d x).ofLp i = x.ofLp (Fin.rev i) := by
  unfold revEquiv; rfl

@[simp]
theorem revEquiv_symm (d : ℕ) : (revEquiv d).symm = revEquiv d := by
  ext x; unfold revEquiv; rfl

@[simp]
theorem revEquiv_revEquiv (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    revEquiv d (revEquiv d x) = x := by
  ext i; simp

@[simp]
theorem revEquiv_single (d : ℕ) (i : Fin d) (r : ℝ) :
    revEquiv d (EuclideanSpace.single i r) = EuclideanSpace.single (Fin.rev i) r := by
  ext j
  simp only [revEquiv_apply_ofLp, EuclideanSpace.single, PiLp.ofLp_single]
  simp only [Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.rev_injective (by rw [← h1, Fin.rev_rev])) h2
  · exact absurd (by rw [h2, Fin.rev_rev]) h1
  · rfl

/-- Reversed chain index `d - 1 - i` for `i < T ≤ d`. -/
def revChainIdx {d T : ℕ} (hTd : T ≤ d) {i : ℕ} (hi : i < T) : Fin d :=
  Fin.rev ⟨i, Nat.lt_of_lt_of_le hi hTd⟩

theorem revChainIdx_def {d T : ℕ} (hTd : T ≤ d) {i : ℕ} (hi : i < T) :
    revChainIdx hTd hi = Fin.rev ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ := by
  unfold revChainIdx; rfl

@[simp]
theorem rev_revChainIdx {d T : ℕ} (hTd : T ≤ d) {i : ℕ} (hi : i < T) :
    Fin.rev (revChainIdx hTd hi) = ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ := by
  simp [revChainIdx]

theorem revChainIdx_val {d T : ℕ} (hTd : T ≤ d) {i : ℕ} (hi : i < T) :
    (revChainIdx hTd hi).val = d - 1 - i := by
  simp only [revChainIdx, Fin.val_rev]; omega

theorem le_revChainIdx_of_lt {d T m i : ℕ} (hTd : T ≤ d) (hi : i < T) (him : i < m) :
    d - m ≤ (revChainIdx hTd hi).val := by
  rw [revChainIdx_val]
  omega

end Reversal

/-! ### 2. Smooth Ball Map `ballMap` and Huber Penalty `huberPenalty` -/

section BallMap

/-- Smooth radial denominator `√(1 + ‖y‖ ^ 2 / R ^ 2)`. -/
def ballScale {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖y‖ ^ 2 / R ^ 2)

theorem ballScale_def {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballScale R y = Real.sqrt (1 + ‖y‖ ^ 2 / R ^ 2) := by
  unfold ballScale; rfl

@[simp]
theorem ballScale_zero {d : ℕ} (R : ℝ) : ballScale (d := d) R 0 = 1 := by
  simp [ballScale]

theorem one_le_ballScale {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    1 ≤ ballScale R y := by
  rw [ballScale_def]
  exact Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg ‖y‖) (sq_nonneg R)])

theorem ballScale_pos {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < ballScale R y :=
  lt_of_lt_of_le zero_lt_one (one_le_ballScale R y)

theorem ballScale_sq {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballScale R y ^ 2 = 1 + ‖y‖ ^ 2 / R ^ 2 := by
  rw [ballScale_def, Real.sq_sqrt (by positivity)]

theorem ballScale_inv_le_one {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (ballScale R y)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_ballScale R y)

theorem ballScale_lt_sqrt_two_of_norm_lt {d : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < R) :
    ballScale R y < Real.sqrt 2 := by
  rw [ballScale_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hsq : ‖y‖ ^ 2 < R ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR]; exact hy)
  have hdiv : ‖y‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hR)).mpr hsq
  linarith

/-- Smooth ball contraction `y / √(1 + ‖y‖ ^ 2 / R ^ 2)`, equal to
`Optimization.radialCompression R y`. -/
abbrev ballMap {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.radialCompression R y

@[simp]
theorem ballMap_eq_radialCompression {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballMap R y = Optimization.radialCompression R y :=
  rfl

theorem ballMap_def {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ballMap R y = (ballScale R y)⁻¹ • y := by
  rw [ballMap_eq_radialCompression, Optimization.radialCompression_def, ballScale_def]

theorem ballMap_zero {d : ℕ} (R : ℝ) : ballMap (d := d) R 0 = 0 :=
  Optimization.radialCompression_zero R

theorem norm_ballMap_le {d : ℕ} {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin d)) :
    ‖ballMap R y‖ ≤ R :=
  Optimization.norm_radialCompression_le hR y

theorem norm_ballMap_ge_of_norm_ge {d : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : R ≤ ‖y‖) :
    R / Real.sqrt 2 ≤ ‖ballMap R y‖ := by
  rw [ballMap_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ballScale_pos R y).le)]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hy2 : R ^ 2 ≤ ‖y‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)]; exact hy)
  have h1 : 1 ≤ ‖y‖ ^ 2 / R ^ 2 := (one_le_div hR2).mpr hy2
  have hsq : ballScale R y ^ 2 ≤ 2 * (‖y‖ ^ 2 / R ^ 2) := by
    rw [ballScale_sq]; linarith
  have hsc : ballScale R y ≤ Real.sqrt 2 * (‖y‖ / R) := by
    have hmul : (Real.sqrt 2 * (‖y‖ / R)) ^ 2 = 2 * (‖y‖ ^ 2 / R ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow]
    rw [← hmul] at hsq
    exact (sq_le_sq₀ (ballScale_pos R y).le (by positivity)).mp hsq
  have hdiv : R / Real.sqrt 2 * ballScale R y ≤ ‖y‖ := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc R / Real.sqrt 2 * ballScale R y
        ≤ R / Real.sqrt 2 * (Real.sqrt 2 * (‖y‖ / R)) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = ‖y‖ := by field_simp [hR.ne', h2.ne']
  rw [inv_mul_eq_div, le_div_iff₀ (ballScale_pos R y)]
  exact hdiv

/-- Exact Fréchet derivative of `ballMap R` at `y`, equal to
`Optimization.radialCompressionFDeriv R y`. -/
abbrev ballMapDeriv {d : ℕ} (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Optimization.radialCompressionFDeriv R y

@[simp]
theorem ballMapDeriv_eq_radialCompressionFDeriv {d : ℕ} (R : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ballMapDeriv R y = Optimization.radialCompressionFDeriv R y :=
  rfl

theorem ballMapDeriv_apply {d : ℕ} (R : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    ballMapDeriv R y v =
      (ballScale R y)⁻¹ • v - ((R ^ 2 * ballScale R y ^ 3)⁻¹ * ⟪y, v⟫_ℝ) • y := by
  simp only [ballMapDeriv_eq_radialCompressionFDeriv, Optimization.radialCompressionFDeriv_apply,
    ballScale_def]
  congr 2
  rw [div_eq_mul_inv, mul_inv, mul_comm (R ^ 2)⁻¹, ← inv_pow, ← inv_pow]

theorem inner_ballMapDeriv_self_adjoint {d : ℕ} (R : ℝ)
    (y u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ballMapDeriv R y u, v⟫_ℝ = ⟪u, ballMapDeriv R y v⟫_ℝ := by
  simp only [ballMapDeriv_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm y u]
  ring

theorem hasFDerivAt_ballMap {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ballMap R) (ballMapDeriv R y) y := by
  rcases lt_trichotomy R 0 with hneg | rfl | hpos
  · have hrc : Optimization.radialCompression (H := EuclideanSpace ℝ (Fin d)) (-R) =
        Optimization.radialCompression R := by
      ext z; simp [Optimization.radialCompression_def]
    have hrcd : Optimization.radialCompressionFDeriv (H := EuclideanSpace ℝ (Fin d)) (-R) y =
        Optimization.radialCompressionFDeriv R y := by
      ext v; simp [Optimization.radialCompressionFDeriv_apply]
    simpa only [ballMap_eq_radialCompression, ballMapDeriv_eq_radialCompressionFDeriv,
      hrc, hrcd] using Optimization.hasFDerivAt_radialCompression (neg_pos.mpr hneg) y
  · exact absurd rfl hR
  · exact Optimization.hasFDerivAt_radialCompression hpos y

theorem norm_ballMapDeriv_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖ballMapDeriv R y‖ ≤ 1 :=
  Optimization.norm_radialCompressionFDeriv_le_one hR y

theorem norm_ballMap_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖ballMap R x - ballMap R y‖ ≤ ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := Optimization.radialCompression (H := EuclideanSpace ℝ (Fin d)) R)
    (fun z _ ↦ (Optimization.hasFDerivAt_radialCompression hR z).differentiableAt)
    (fun z _ ↦ by
      rw [Optimization.fderiv_radialCompression hR z]
      exact Optimization.norm_radialCompressionFDeriv_le_one hR z)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [dist_eq_norm, norm_sub_rev] using h

theorem norm_ballMapDeriv_sub_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖ballMapDeriv R x - ballMapDeriv R y‖ ≤ (4 / R) * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ (Optimization.radialCompression (H := EuclideanSpace ℝ (Fin d)) R))
    (fun z _ ↦ (Optimization.hasFDerivAt_fderiv_radialCompression hR z).differentiableAt)
    (fun z _ ↦ Optimization.norm_fderiv_fderiv_radialCompression_le hR z)
    convex_univ (mem_univ y) (mem_univ x)
  simp only [Optimization.fderiv_radialCompression hR] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) hR.le) (norm_nonneg _))

private lemma hasFDerivAt_ballScale {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (ballScale R)
      (innerSL ℝ (((R ^ 2 * ballScale R y)⁻¹) • y)) y := by
  have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ y) y :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y
  have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2 / R ^ 2)
      ((2 / R ^ 2) • innerSL ℝ y) y := by
    have hmul := (hnsq.const_mul (2 / R ^ 2)).const_add (1 : ℝ)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    field_simp [hR]
  have hpos : 1 + ‖y‖ ^ 2 / R ^ 2 ≠ 0 := by
    have hnn : 0 ≤ ‖y‖ ^ 2 / R ^ 2 := by positivity
    linarith
  have hs := (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt y harg
  refine hs.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul, ballScale_def]
  field_simp [hR, (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hpos.symm)).ne']

/-- Smooth nonnegative Huber radial penalty `α * R ^ 2 * (√(1 + ‖y‖ ^ 2 / R ^ 2) - 1)`. -/
def huberPenalty {d : ℕ} (R α : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * R ^ 2 * (ballScale R y - 1)

theorem huberPenalty_def {d : ℕ} (R α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    huberPenalty R α y = α * R ^ 2 * (ballScale R y - 1) := by
  unfold huberPenalty; rfl

@[simp]
theorem huberPenalty_zero {d : ℕ} (R α : ℝ) : huberPenalty (d := d) R α 0 = 0 := by
  simp [huberPenalty]

theorem huberPenalty_nonneg {d : ℕ} (R : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ huberPenalty R α y := by
  rw [huberPenalty_def]
  exact mul_nonneg (mul_nonneg hα (sq_nonneg R)) (sub_nonneg.mpr (one_le_ballScale R y))

theorem hasFDerivAt_huberPenalty {d : ℕ} {R : ℝ} (hR : R ≠ 0) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (huberPenalty R α) (innerSL ℝ (α • ballMap R y)) y := by
  have hsub := ((hasFDerivAt_ballScale hR y).sub_const 1).const_mul (α * R ^ 2)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul, ballMap_def]
  field_simp [hR, (ballScale_pos R y).ne']

end BallMap

/-! ### 3. Penalized Core `penalizedCore` and Rescaled `smoothHardObjective` -/

section SmoothHardObjective

/-- Standard radius `2000 * √T` for the smooth-ball penalized zero-chain. -/
def chainBallRadius (T : ℕ) : ℝ := 2000 * Real.sqrt T

theorem chainBallRadius_def (T : ℕ) : chainBallRadius T = 2000 * Real.sqrt T := by
  unfold chainBallRadius; rfl

theorem chainBallRadius_pos {T : ℕ} (hT : 0 < T) : 0 < chainBallRadius T := by
  rw [chainBallRadius_def]
  positivity

/-- Penalized smooth-ball zero-chain objective on `EuclideanSpace ℝ (Fin d)`:
`zeroChainBase T (revEquiv d (ballMap (2000 √T) y)) + huberPenalty (2000 √T) (1 / 100) y`. -/
def penalizedCore {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if T = 0 then 0 else
    zeroChainBase T (revEquiv d (ballMap (chainBallRadius T) y)) +
      huberPenalty (chainBallRadius T) (1 / 100) y

theorem penalizedCore_def {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedCore T y =
      if T = 0 then 0 else
        zeroChainBase T (revEquiv d (ballMap (chainBallRadius T) y)) +
          huberPenalty (chainBallRadius T) (1 / 100) y := by
  unfold penalizedCore; rfl

@[simp]
theorem penalizedCore_zero_steps {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    penalizedCore 0 y = 0 := by
  simp [penalizedCore]

/-- Explicit gradient vector of `penalizedCore T` at `y`. -/
def penalizedCoreGrad {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if T = 0 then 0 else
    let R := chainBallRadius T
    let gBase := revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap R y)))
    ballMapDeriv R y gBase + ((1 : ℝ) / 100) • ballMap R y

theorem penalizedCoreGrad_def {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedCoreGrad T y =
      if T = 0 then 0 else
        let R := chainBallRadius T
        let gBase := revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap R y)))
        ballMapDeriv R y gBase + ((1 : ℝ) / 100) • ballMap R y := by
  unfold penalizedCoreGrad; rfl

theorem hasFDerivAt_penalizedCore {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (penalizedCore T) (innerSL ℝ (penalizedCoreGrad T y)) y := by
  by_cases hT : T = 0
  · subst hT
    have hf : penalizedCore (d := d) 0 = fun _ ↦ 0 := funext fun _ ↦ penalizedCore_zero_steps _
    rw [hf, show penalizedCoreGrad (d := d) 0 y = 0 by simp [penalizedCoreGrad], map_zero]
    exact hasFDerivAt_const (0 : ℝ) y
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hR : chainBallRadius T ≠ 0 := (chainBallRadius_pos hTpos).ne'
    have hfun : penalizedCore (d := d) T = fun z ↦
        zeroChainBase T (revEquiv d (ballMap (chainBallRadius T) z)) +
          huberPenalty (chainBallRadius T) (1 / 100) z := by
      ext z; simp [penalizedCore_def, hT]
    rw [hfun]
    have hc1 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦ revEquiv d (ballMap (chainBallRadius T) z))
        ((revEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ballMapDeriv (chainBallRadius T) y)) y :=
      (revEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
        (hasFDerivAt_ballMap hR y)
    have hzb := hasFDerivAt_zeroChainBase T (revEquiv d (ballMap (chainBallRadius T) y))
    rw [← gradient_zeroChainBase_eq] at hzb
    have hchain := hzb.comp y hc1
    have hpen := hasFDerivAt_huberPenalty hR (1 / 100) y
    refine (hchain.add hpen).congr_fderiv ?_
    ext v
    simp only [penalizedCoreGrad_def, hT, ↓reduceIte, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, innerSL_apply_apply, inner_add_left]
    congr 1
    calc ⟪gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y)),
            revEquiv d (ballMapDeriv (chainBallRadius T) y v)⟫_ℝ
        = ⟪revEquiv d (revEquiv d
              (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y)))),
            revEquiv d (ballMapDeriv (chainBallRadius T) y v)⟫_ℝ := by
          rw [revEquiv_revEquiv]
      _ = ⟪revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y))),
            ballMapDeriv (chainBallRadius T) y v⟫_ℝ :=
          (revEquiv d).inner_map_map _ _
      _ = ⟪ballMapDeriv (chainBallRadius T) y (revEquiv d
              (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y)))),
            v⟫_ℝ := (inner_ballMapDeriv_self_adjoint _ _ _ _).symm

theorem gradient_penalizedCore_eq {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (penalizedCore T) y = penalizedCoreGrad T y :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_penalizedCore T y)

theorem differentiable_penalizedCore {d : ℕ} (T : ℕ) :
    Differentiable ℝ (penalizedCore (d := d) T) :=
  fun y ↦ (hasFDerivAt_penalizedCore T y).differentiableAt

theorem penalizedCore_sub_le {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedCore (d := d) T 0 - penalizedCore T y ≤ (T : ℝ) := by
  by_cases hT : T = 0
  · subst hT; simp
  · rw [penalizedCore_def, penalizedCore_def]
    simp only [hT, ↓reduceIte, ballMap_zero, map_zero,
      huberPenalty_zero, add_zero, zeroChainBase_zero_at_origin]
    have h0 : (if 0 < T ∧ T ≤ d then -(1 / 2 : ℝ) else 0) ≤ 0 := by split_ifs <;> norm_num
    have hbase := (abs_le.mp (abs_zeroChainBase_le T
      (revEquiv d (ballMap (chainBallRadius T) y)))).1
    have hpen := huberPenalty_nonneg (chainBallRadius T) (by norm_num : (0 : ℝ) ≤ 1 / 100) y
    linarith

theorem norm_gradient_penalizedCore_le {d : ℕ} (T : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (penalizedCore T) y‖ ≤ 30 * Real.sqrt T := by
  rw [gradient_penalizedCore_eq, penalizedCoreGrad_def]
  split_ifs with hT
  · simp
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hR : 0 < chainBallRadius T := chainBallRadius_pos hTpos
    dsimp only
    have ht1 :
        ‖ballMapDeriv (chainBallRadius T) y
          (revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y))))‖ ≤
          10 * Real.sqrt T := by
      have hop := ContinuousLinearMap.le_opNorm
        (ballMapDeriv (chainBallRadius T) y)
        (revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y))))
      have hd := norm_ballMapDeriv_le hR y
      have hg :
          ‖revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap (chainBallRadius T) y)))‖ ≤
            10 * Real.sqrt T := by
        rw [(revEquiv d).norm_map]
        exact norm_gradient_zeroChainBase_le T _
      calc ‖ballMapDeriv (chainBallRadius T) y _‖
          ≤ ‖ballMapDeriv (chainBallRadius T) y‖ * ‖revEquiv d _‖ := hop
        _ ≤ 1 * (10 * Real.sqrt T) :=
            mul_le_mul hd hg (norm_nonneg _) zero_le_one
        _ = 10 * Real.sqrt T := one_mul _
    have ht2 : ‖((1 : ℝ) / 100) • ballMap (chainBallRadius T) y‖ ≤ 20 * Real.sqrt T := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc ((1 : ℝ) / 100) * ‖ballMap (chainBallRadius T) y‖
          ≤ ((1 : ℝ) / 100) * chainBallRadius T :=
            mul_le_mul_of_nonneg_left (norm_ballMap_le hR y) (by norm_num)
        _ = 20 * Real.sqrt T := by rw [chainBallRadius_def]; ring
    exact (norm_add_le _ _).trans (by linarith)

theorem hasLipschitzGrad_penalizedCore {d : ℕ} (T : ℕ) :
    TauCeti.HasLipschitzGrad 96 (penalizedCore (d := d) T)
      (gradient (penalizedCore (d := d) T)) := by
  refine ⟨by norm_num, fun y ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_penalizedCore_eq]; exact hasFDerivAt_penalizedCore T y
  · by_cases hT : T = 0
    · subst hT
      simp [gradient_penalizedCore_eq, penalizedCoreGrad_def]
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
      have hR : 0 < chainBallRadius T := chainBallRadius_pos hTpos
      rw [gradient_penalizedCore_eq, gradient_penalizedCore_eq,
        penalizedCoreGrad_def, penalizedCoreGrad_def]
      simp only [hT, ↓reduceIte]
      set R := chainBallRadius T
      set gx := revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap R x)))
      set gy := revEquiv d (gradient (zeroChainBase T) (revEquiv d (ballMap R y)))
      have hdiff_id :
          (ballMapDeriv R x gx + ((1 : ℝ) / 100) • ballMap R x) -
            (ballMapDeriv R y gy + ((1 : ℝ) / 100) • ballMap R y) =
          ballMapDeriv R x (gx - gy) + (ballMapDeriv R x - ballMapDeriv R y) gy +
            ((1 : ℝ) / 100) • (ballMap R x - ballMap R y) := by
        rw [map_sub, sub_apply, smul_sub]
        abel
      rw [hdiff_id]
      have hlip_base : ‖gx - gy‖ ≤ 95 * ‖x - y‖ := by
        dsimp [gx, gy]
        rw [← map_sub, (revEquiv d).norm_map]
        have huc : untruncatedHardObjective (d := d) 1 T 1 1 = zeroChainBase T := by
          ext z
          simp [untruncatedHardObjective_def]; rfl
        have hlip_uc := (hasLipschitzGrad_untruncatedHardObjective (d := d) 1 T
          zero_lt_one zero_le_one).lipschitz
          (revEquiv d (ballMap R x)) (revEquiv d (ballMap R y))
        rw [huc, mul_one] at hlip_uc
        calc ‖gradient (zeroChainBase T) (revEquiv d (ballMap R x)) -
                gradient (zeroChainBase T) (revEquiv d (ballMap R y))‖
            ≤ 95 * ‖revEquiv d (ballMap R x) - revEquiv d (ballMap R y)‖ := hlip_uc
          _ = 95 * ‖ballMap R x - ballMap R y‖ := by
              rw [← map_sub, (revEquiv d).norm_map]
          _ ≤ 95 * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_ballMap_sub_le hR x y) (by norm_num)
      have h1 : ‖ballMapDeriv R x (gx - gy)‖ ≤ 95 * ‖x - y‖ := by
        calc ‖ballMapDeriv R x (gx - gy)‖
            ≤ ‖ballMapDeriv R x‖ * ‖gx - gy‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (95 * ‖x - y‖) :=
              mul_le_mul (norm_ballMapDeriv_le hR x) hlip_base (norm_nonneg _) zero_le_one
          _ = 95 * ‖x - y‖ := one_mul _
      have hgy : ‖gy‖ ≤ 10 * Real.sqrt T := by
        dsimp [gy]; rw [(revEquiv d).norm_map]; exact norm_gradient_zeroChainBase_le T _
      have h2 : ‖(ballMapDeriv R x - ballMapDeriv R y) gy‖ ≤ (1 / 50 : ℝ) * ‖x - y‖ := by
        calc ‖(ballMapDeriv R x - ballMapDeriv R y) gy‖
            ≤ ‖ballMapDeriv R x - ballMapDeriv R y‖ * ‖gy‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((4 / R) * ‖x - y‖) * (10 * Real.sqrt T) :=
              mul_le_mul (norm_ballMapDeriv_sub_le hR x y) hgy (norm_nonneg _) (by positivity)
          _ = (4 / (2000 * Real.sqrt T) * (10 * Real.sqrt T)) * ‖x - y‖ := by
              rw [show R = 2000 * Real.sqrt T from chainBallRadius_def T]; ring
          _ = (1 / 50 : ℝ) * ‖x - y‖ := by
              have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTpos)).ne'
              field_simp [hsqT]; ring
      have h3 : ‖((1 : ℝ) / 100) • (ballMap R x - ballMap R y)‖ ≤ (1 / 100 : ℝ) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_ballMap_sub_le hR x y) (by norm_num)
      calc ‖ballMapDeriv R x (gx - gy) + (ballMapDeriv R x - ballMapDeriv R y) gy +
            ((1 : ℝ) / 100) • (ballMap R x - ballMap R y)‖
          ≤ ‖ballMapDeriv R x (gx - gy)‖ + ‖(ballMapDeriv R x - ballMapDeriv R y) gy‖ +
              ‖((1 : ℝ) / 100) • (ballMap R x - ballMap R y)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 95 * ‖x - y‖ + (1 / 50 : ℝ) * ‖x - y‖ + (1 / 100 : ℝ) * ‖x - y‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ ≤ 96 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]

private lemma abs_zeroChainBaseGradCoord_ge_of_exists_abs_le_three_quarters {d T : ℕ}
    (hTd : T ≤ d) {z : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T, |z.ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 1 / 2) :
    ∃ j₁ : ℕ, ∃ hj₁ : j₁ < T,
      |z.ofLp ⟨j₁, Nat.lt_of_lt_of_le hj₁ hTd⟩| ≤ 3 / 4 ∧
        (1 : ℝ) / 24 ≤ |zeroChainBaseGradCoord T z ⟨j₁, Nat.lt_of_lt_of_le hj₁ hTd⟩| := by
  classical
  have hex34 : ∃ i : ℕ, ∃ hi : i < T, |z.ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 3 / 4 := by
    rcases hex with ⟨i, hi, hle⟩; exact ⟨i, hi, by linarith⟩
  let j₁ : ℕ := Nat.find hex34
  rcases Nat.find_spec hex34 with ⟨hj₁T, hj₁_le⟩
  have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hj₁T
  let k₁ : Fin d := ⟨j₁, Nat.lt_of_lt_of_le hj₁T hTd⟩
  refine ⟨j₁, hj₁T, hj₁_le, ?_⟩
  have ha_nn : 0 ≤ if k₁.val = 0 then
      deriv phiChain (z.ofLp ⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩) else 0 := by
    split_ifs <;> [exact deriv_phiChain_nonneg _; exact le_rfl]
  have hb_nn : 0 ≤ if h1 : 1 ≤ k₁.val ∧ k₁.val < T then
      psiChain (-z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (-z.ofLp k₁) +
        psiChain (z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (z.ofLp k₁) else 0 := by
    split_ifs
    · exact add_nonneg (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
        (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
    · exact le_rfl
  have hc_nn : 0 ≤ if h2 : k₁.val < T - 1 then
      deriv psiChain (-z.ofLp k₁) * phiChain (-z.ofLp ⟨k₁.val + 1, by omega⟩) +
        deriv psiChain (z.ofLp k₁) * phiChain (z.ofLp ⟨k₁.val + 1, by omega⟩) else 0 := by
    split_ifs
    · exact add_nonneg (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
        (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
    · exact le_rfl
  have hneg_eq : -zeroChainBaseGradCoord T z k₁ =
      (if k₁.val = 0 then deriv phiChain (z.ofLp ⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩) else 0) +
      (if h1 : 1 ≤ k₁.val ∧ k₁.val < T then
        psiChain (-z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (-z.ofLp k₁) +
          psiChain (z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (z.ofLp k₁) else 0) +
      (if h2 : k₁.val < T - 1 then
        deriv psiChain (-z.ofLp k₁) * phiChain (-z.ofLp ⟨k₁.val + 1, by omega⟩) +
          deriv psiChain (z.ofLp k₁) * phiChain (z.ofLp ⟨k₁.val + 1, by omega⟩) else 0) := by
    rw [zeroChainBaseGradCoord_def]
    simp only [hTpos, hTd, and_self, ↓reduceDIte, neg_neg]
  rw [abs_of_nonpos (by linarith), hneg_eq]
  by_cases hj₁0 : j₁ = 0
  · have hk0 : k₁.val = 0 := hj₁0
    have ha_ge : (1 : ℝ) / 12 ≤ if k₁.val = 0 then
        deriv phiChain (z.ofLp ⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩) else 0 := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
      have h0eq : (⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩ : Fin d) = k₁ := Fin.ext hk0.symm
      rw [h0eq]; exact deriv_phiChain_ge_twelfth_of_abs_le_three_quarters hj₁_le
    linarith
  · have h1k : 1 ≤ k₁.val ∧ k₁.val < T := ⟨by dsimp [k₁]; omega, hj₁T⟩
    have hprev_gt : 3 / 4 < |z.ofLp ⟨j₁ - 1, by omega⟩| := by
      by_contra hle_prev; push Not at hle_prev
      exact Nat.find_min hex34 (by omega : j₁ - 1 < j₁) ⟨by omega, hle_prev⟩
    have hphi_neg : 1 / 12 ≤ deriv phiChain (-z.ofLp k₁) :=
      deriv_phiChain_ge_twelfth_of_abs_le_three_quarters (by rw [abs_neg]; exact hj₁_le)
    have hphi_pos : 1 / 12 ≤ deriv phiChain (z.ofLp k₁) :=
      deriv_phiChain_ge_twelfth_of_abs_le_three_quarters hj₁_le
    have hb_ge : (1 : ℝ) / 24 ≤ if h1 : 1 ≤ k₁.val ∧ k₁.val < T then
        psiChain (-z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (-z.ofLp k₁) +
          psiChain (z.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (z.ofLp k₁) else 0 := by
      rw [dite_eq_left h1k]
      have hkeq : (⟨k₁.val - 1, by omega⟩ : Fin d) = ⟨j₁ - 1, by omega⟩ := rfl
      rw [hkeq]
      rcases lt_or_ge (z.ofLp ⟨j₁ - 1, by omega⟩) 0 with hneg | hpos
      · have hgt : 3 / 4 ≤ -z.ofLp ⟨j₁ - 1, by omega⟩ := by
          rw [abs_of_neg hneg] at hprev_gt; linarith
        have hpsi : 1 / 2 ≤ psiChain (-z.ofLp ⟨j₁ - 1, by omega⟩) :=
          psiChain_ge_half_of_three_quarters_le hgt
        nlinarith [hpsi, hphi_neg, psiChain_nonneg (z.ofLp ⟨j₁ - 1, by omega⟩),
          deriv_phiChain_nonneg (z.ofLp k₁)]
      · have hgt : 3 / 4 ≤ z.ofLp ⟨j₁ - 1, by omega⟩ := by
          rw [abs_of_nonneg hpos] at hprev_gt; linarith
        have hpsi : 1 / 2 ≤ psiChain (z.ofLp ⟨j₁ - 1, by omega⟩) :=
          psiChain_ge_half_of_three_quarters_le hgt
        nlinarith [hpsi, hphi_pos, psiChain_nonneg (-z.ofLp ⟨j₁ - 1, by omega⟩),
          deriv_phiChain_nonneg (-z.ofLp k₁)]
    linarith

/-- Unconditional gradient lower bound for `penalizedCore T`: holds across all `y` (without any
norm upper bound on `y`) whenever at least one compressed chain coordinate `i < T` has
magnitude `≤ 1 / 2`. -/
theorem norm_gradient_penalizedCore_ge {d T : ℕ} (hTd : T ≤ d)
    {y : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T,
      |(ballMap (chainBallRadius T) y).ofLp (revChainIdx hTd hi)| ≤ 1 / 2) :
    (1 : ℝ) / 60 ≤ ‖gradient (penalizedCore T) y‖ := by
  have ⟨i₀, hi₀, _⟩ := hex
  have hTpos : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le i₀) hi₀
  have hTne : T ≠ 0 := hTpos.ne'
  have hR : 0 < chainBallRadius T := chainBallRadius_pos hTpos
  set R := chainBallRadius T
  set xHat := ballMap R y
  set gBase := revEquiv d (gradient (zeroChainBase T) (revEquiv d xHat))
  have hgBase_norm : ‖gBase‖ ≤ 10 * Real.sqrt T := by
    dsimp [gBase]; rw [(revEquiv d).norm_map]; exact norm_gradient_zeroChainBase_le T _
  have hderiv_norm : ‖ballMapDeriv R y gBase‖ ≤ 10 * Real.sqrt T := by
    calc ‖ballMapDeriv R y gBase‖
        ≤ ‖ballMapDeriv R y‖ * ‖gBase‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (10 * Real.sqrt T) :=
          mul_le_mul (norm_ballMapDeriv_le hR y) hgBase_norm (norm_nonneg _) zero_le_one
      _ = 10 * Real.sqrt T := one_mul _
  rw [gradient_penalizedCore_eq, penalizedCoreGrad_def]
  simp only [hTne, ↓reduceIte]
  change (1 : ℝ) / 60 ≤ ‖ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat‖
  by_cases hnorm : R ≤ ‖y‖
  · have hbm_ge : R / Real.sqrt 2 ≤ ‖xHat‖ := norm_ballMap_ge_of_norm_ge hR hnorm
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpen_ge : 14 * Real.sqrt T ≤ ‖((1 : ℝ) / 100) • xHat‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h14 : 14 * Real.sqrt 2 ≤ 20 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      calc 14 * Real.sqrt T
          = (14 * Real.sqrt 2 / Real.sqrt 2) * Real.sqrt T := by field_simp [hsqrt2.ne']
        _ ≤ (20 / Real.sqrt 2) * Real.sqrt T :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h14 hsqrt2.le)
              (Real.sqrt_nonneg T)
        _ = ((1 : ℝ) / 100) * (R / Real.sqrt 2) := by
            rw [show R = 2000 * Real.sqrt T from rfl]; ring
        _ ≤ ((1 : ℝ) / 100) * ‖xHat‖ := mul_le_mul_of_nonneg_left hbm_ge (by norm_num)
    have hrev := norm_sub_norm_le (((1 : ℝ) / 100) • xHat) (-ballMapDeriv R y gBase)
    rw [sub_neg_eq_add, norm_neg, add_comm] at hrev
    have hsqrtT_ge : 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hTpos)
    linarith
  · have hy_lt : ‖y‖ < R := lt_of_not_ge hnorm
    have hsc_lt : ballScale R y < Real.sqrt 2 := ballScale_lt_sqrt_two_of_norm_lt hR hy_lt
    have hex_rev :
        ∃ i : ℕ, ∃ hi : i < T, |(revEquiv d xHat).ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 1 / 2 := by
      rcases hex with ⟨i, hi, hle⟩
      refine ⟨i, hi, ?_⟩
      simpa [revEquiv_apply_ofLp, revChainIdx] using hle
    rcases abs_zeroChainBaseGradCoord_ge_of_exists_abs_le_three_quarters hTd hex_rev with
      ⟨j₁, hj₁, hj₁_le, hcoord_ge⟩
    let k₁ : Fin d := revChainIdx hTd hj₁
    have hxHat_k1 : |xHat.ofLp k₁| ≤ 3 / 4 := by
      simpa [revEquiv_apply_ofLp, revChainIdx, k₁] using hj₁_le
    have hgBase_k1 : (1 : ℝ) / 24 ≤ |gBase.ofLp k₁| := by
      dsimp [gBase]
      rw [revEquiv_apply_ofLp, rev_revChainIdx, gradient_zeroChainBase_eq, zeroChainBaseGrad_apply]
      exact hcoord_ge
    have hsc_pos : 0 < ballScale R y := ballScale_pos R y
    have hterm1 : (1 : ℝ) / 35 ≤ |(ballScale R y)⁻¹ * gBase.ofLp k₁| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsc_pos)]
      have h24 : 24 * ballScale R y ≤ 35 := by
        have h1 : 24 * ballScale R y ≤ 24 * Real.sqrt 2 := by linarith
        have h2 : 24 * Real.sqrt 2 ≤ 35 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        linarith
      have hinv_ge : (24 : ℝ) / 35 ≤ (ballScale R y)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hsc_pos]
        linarith
      calc (1 : ℝ) / 35 = (24 / 35) * (1 / 24) := by norm_num
        _ ≤ (ballScale R y)⁻¹ * |gBase.ofLp k₁| :=
            mul_le_mul hinv_ge hgBase_k1 (by norm_num) (by positivity)
    have hterm2 : |((R ^ 2 * ballScale R y ^ 3)⁻¹ * ⟪y, gBase⟫_ℝ) * y.ofLp k₁| ≤ 3 / 800 := by
      have hid : ((R ^ 2 * ballScale R y ^ 3)⁻¹ * ⟪y, gBase⟫_ℝ) * y.ofLp k₁ =
          (ballScale R y ^ 2)⁻¹ * (⟪y, gBase⟫_ℝ / R) * (xHat.ofLp k₁ / R) := by
        simp only [xHat, ballMap_def, PiLp.smul_apply, smul_eq_mul]
        field_simp [hR.ne', hsc_pos.ne']
      rw [hid, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hsc_pos)),
        abs_div, abs_div, abs_of_pos hR]
      have hsc2 : (ballScale R y ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [one_le_ballScale R y])
      have hcs : |⟪y, gBase⟫_ℝ| / R ≤ 10 * Real.sqrt T := by
        rw [div_le_iff₀ hR]
        calc |⟪y, gBase⟫_ℝ| ≤ ‖y‖ * ‖gBase‖ := abs_real_inner_le_norm _ _
          _ ≤ R * (10 * Real.sqrt T) :=
              mul_le_mul hy_lt.le hgBase_norm (norm_nonneg _) hR.le
          _ = 10 * Real.sqrt T * R := by ring
      have hdiv_le : |xHat.ofLp k₁| / R ≤ (3 / 4) / (2000 * Real.sqrt T) := by
        rw [show R = 2000 * Real.sqrt T from rfl]
        exact div_le_div_of_nonneg_right hxHat_k1 (by positivity)
      calc (ballScale R y ^ 2)⁻¹ * (|⟪y, gBase⟫_ℝ| / R) * (|xHat.ofLp k₁| / R)
          ≤ 1 * (10 * Real.sqrt T) * ((3 / 4) / (2000 * Real.sqrt T)) :=
            mul_le_mul (mul_le_mul hsc2 hcs (by positivity) zero_le_one)
              hdiv_le (by positivity) (by positivity)
        _ = 3 / 800 := by
            have hsqT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hTpos)).ne'
            field_simp [hsqT]; norm_num
    have hterm3 : |((1 : ℝ) / 100) * xHat.ofLp k₁| ≤ 3 / 400 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      linarith
    have hcoord_eq :
        (ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat).ofLp k₁ =
          (ballScale R y)⁻¹ * gBase.ofLp k₁ -
            ((R ^ 2 * ballScale R y ^ 3)⁻¹ * ⟪y, gBase⟫_ℝ) * y.ofLp k₁ +
            ((1 : ℝ) / 100) * xHat.ofLp k₁ := by
      rw [PiLp.add_apply, ballMapDeriv_apply]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have habs_ge : (1 : ℝ) / 60 ≤
        |(ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat).ofLp k₁| := by
      rw [hcoord_eq]
      set A := (ballScale R y)⁻¹ * gBase.ofLp k₁
      set B := ((R ^ 2 * ballScale R y ^ 3)⁻¹ * ⟪y, gBase⟫_ℝ) * y.ofLp k₁
      set C := ((1 : ℝ) / 100) * xHat.ofLp k₁
      have h1 : |A| ≤ |A - B| + |B| := by
        simpa [sub_add_cancel] using abs_add_le (A - B) B
      have h2 : |A - B| ≤ |(A - B) + C| + |C| := by
        simpa [add_sub_cancel_right] using abs_add_le ((A - B) + C) (-C)
      linarith
    calc (1 : ℝ) / 60
        ≤ |(ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat).ofLp k₁| := habs_ge
      _ = ‖(ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat).ofLp k₁‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ ‖ballMapDeriv R y gBase + ((1 : ℝ) / 100) • xHat‖ :=
          PiLp.norm_apply_le _ k₁

/-- Smooth, `G`-Lipschitz, bounded-below, and $SO(d)$-rotated hard objective:
`H0 * lam^2 * penalizedCore T (lam⁻¹ • U⁻¹ x)`. -/
def smoothHardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H0 * lam ^ 2) * penalizedCore T
    ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)

theorem smoothHardObjective_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothHardObjective U T lam H0 x =
      (H0 * lam ^ 2) * penalizedCore T
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) := by
  unfold smoothHardObjective; rfl

theorem hasFDerivAt_smoothHardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothHardObjective U T lam H0)
      (innerSL ℝ ((H0 * lam) •
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
          (gradient (penalizedCore T)
            ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)))) x := by
  let L := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam⁻¹) • L.symm z)
      ((lam⁻¹) • L.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    ((L.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt).const_smul (lam⁻¹)
  have hf := (hasFDerivAt_penalizedCore T ((lam⁻¹) • L.symm x)).comp x hlin
  rw [← gradient_penalizedCore_eq] at hf
  convert hf.const_mul (H0 * lam ^ 2) using 1
  · ext v; rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    have hadj : ⟪L (gradient (penalizedCore T) (lam⁻¹ • L.symm x)), v⟫_ℝ =
        ⟪gradient (penalizedCore T) (lam⁻¹ • L.symm x), L.symm v⟫_ℝ := by
      rw [← L.inner_map_map _ (L.symm v), LinearIsometryEquiv.apply_symm_apply]
    rw [hadj, inner_smul_right]; field_simp [hlam]

theorem gradient_smoothHardObjective_eq {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H0 : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (smoothHardObjective U T lam H0) x =
      (H0 * lam) • Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (gradient (penalizedCore T)
          ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)) :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_smoothHardObjective U T hlam H0 x)

theorem differentiable_smoothHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H0 : ℝ) :
    Differentiable ℝ (smoothHardObjective U T lam H0) :=
  fun x ↦ (hasFDerivAt_smoothHardObjective U T hlam H0 x).differentiableAt

theorem hasLipschitzGrad_smoothHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H0 : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0) :
    TauCeti.HasLipschitzGrad (96 * H0) (smoothHardObjective U T lam H0)
      (gradient (smoothHardObjective U T lam H0)) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_smoothHardObjective_eq U T hlam.ne' H0 x]
    exact hasFDerivAt_smoothHardObjective U T hlam.ne' H0 x
  · rw [gradient_smoothHardObjective_eq U T hlam.ne' H0 x,
      gradient_smoothHardObjective_eq U T hlam.ne' H0 y,
      ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hH0 hlam.le), LinearIsometryEquiv.norm_map]
    have hlip := (hasLipschitzGrad_penalizedCore (d := d) T).lipschitz
      ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)
      ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y)
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam,
      LinearIsometryEquiv.norm_map] at hlip
    calc H0 * lam * ‖gradient (penalizedCore T)
            (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) -
            gradient (penalizedCore T)
            (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y)‖
        ≤ H0 * lam * (96 * (lam⁻¹ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hH0 hlam.le)
      _ = 96 * H0 * ‖x - y‖ := by field_simp [hlam.ne']

theorem isLipschitzObjective_smoothHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H0 : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0) :
    IsLipschitzObjective (30 * H0 * lam * Real.sqrt T)
      (smoothHardObjective U T lam H0) := by
  rw [isLipschitzObjective_iff_norm_gradient_le
    (differentiable_smoothHardObjective U T hlam.ne' H0)]
  refine ⟨by positivity, fun x ↦ ?_⟩
  rw [gradient_smoothHardObjective_eq U T hlam.ne' H0 x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH0 hlam.le), LinearIsometryEquiv.norm_map]
  calc H0 * lam * ‖gradient (penalizedCore T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)‖
      ≤ H0 * lam * (30 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (norm_gradient_penalizedCore_le T _) (mul_nonneg hH0 hlam.le)
    _ = 30 * H0 * lam * Real.sqrt T := by ring

theorem hasBoundedSuboptimality_smoothHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H0 : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0) :
    HasBoundedSuboptimality (smoothHardObjective U T lam H0) 0 (H0 * lam ^ 2 * (T : ℝ)) := by
  rw [hasBoundedSuboptimality_def]
  intro x
  rw [smoothHardObjective_def, smoothHardObjective_def, map_zero, smul_zero, ← mul_sub, sq]
  exact mul_le_mul_of_nonneg_left (penalizedCore_sub_le T _)
    (mul_nonneg hH0 (mul_nonneg hlam.le hlam.le))

theorem norm_gradient_smoothHardObjective_ge {d T : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (hTd : T ≤ d)
    {lam H0 : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0)
    {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T,
      |(ballMap (chainBallRadius T)
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)).ofLp
          (revChainIdx hTd hi)| ≤ 1 / 2) :
    ((1 : ℝ) / 60) * H0 * lam ≤ ‖gradient (smoothHardObjective U T lam H0) x‖ := by
  rw [gradient_smoothHardObjective_eq U T hlam.ne' H0 x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH0 hlam.le), LinearIsometryEquiv.norm_map]
  calc ((1 : ℝ) / 60) * H0 * lam = H0 * lam * ((1 : ℝ) / 60) := by ring
    _ ≤ H0 * lam * ‖gradient (penalizedCore T)
          ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)‖ :=
        mul_le_mul_of_nonneg_left (norm_gradient_penalizedCore_ge hTd hex)
          (mul_nonneg hH0 hlam.le)

end SmoothHardObjective

end Papers.arxiv_2405_09742

end

end
