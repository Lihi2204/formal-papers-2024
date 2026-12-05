module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Homography
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import Papers.arxiv_2411_10324.PatternAbabcb.CipraThresholds
public import Papers.arxiv_2411_10324.PatternAbabcb.AbcabSpectrum

import PaperLib.Algebra.Polynomial.SturmInterval

/-!
# Five-Step Trajectory, Homography, and Elimination Cubic `abcabFixedPtK` for `abcab`

Symbolic 5-step trajectory `abcabStepQ0..5`, `abcabStepP0..5`, rational homography `(a, b, c, d)`,
five-step homography identity `abcabStepP5_homog`, Sylvester resultant elimination yielding
`abcabFixedPtK`, impossibility of nonnegative fixed points on `[cipraMaxR2, 1)`, and unique
continuous positive fixed point `abcabPosX` on `(0, cipraMaxR2)`.

All results hold under standard Lean axioms.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  Remark on the infeasibility of self-similar `abcab` trajectories (lines 321–326).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

section AbcabTrajectoryAndHomography

/-- Initial relative velocity `!₂[-1, u, v]` for the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ0 (u v : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-1, u, v]
@[simp] theorem abcabStepQ0_zero (u v : ℝ) : abcabStepQ0 u v 0 = -1 := by rfl
@[simp] theorem abcabStepQ0_one (u v : ℝ) : abcabStepQ0 u v 1 = u := by rfl
@[simp] theorem abcabStepQ0_two (u v : ℝ) : abcabStepQ0 u v 2 = v := by rfl

/-- Relative velocity after step 1 (`.a`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ1 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .a (abcabStepQ0 u v)
/-- Relative velocity after step 2 (`.b`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ2 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .b (abcabStepQ1 r u v)
/-- Relative velocity after step 3 (`.c`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ3 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .c (abcabStepQ2 r u v)
/-- Relative velocity after step 4 (`.a`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ4 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .a (abcabStepQ3 r u v)
/-- Relative velocity after step 5 (`.b`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepQ5 (r u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  collisionOp r .b (abcabStepQ4 r u v)

theorem abcabStepQ1_def (r u v : ℝ) :
    abcabStepQ1 r u v = collisionOp r .a (abcabStepQ0 u v) := by rfl
theorem abcabStepQ2_def (r u v : ℝ) :
    abcabStepQ2 r u v = collisionOp r .b (abcabStepQ1 r u v) := by rfl
theorem abcabStepQ3_def (r u v : ℝ) :
    abcabStepQ3 r u v = collisionOp r .c (abcabStepQ2 r u v) := by rfl
theorem abcabStepQ4_def (r u v : ℝ) :
    abcabStepQ4 r u v = collisionOp r .a (abcabStepQ3 r u v) := by rfl
theorem abcabStepQ5_def (r u v : ℝ) :
    abcabStepQ5 r u v = collisionOp r .b (abcabStepQ4 r u v) := by rfl

/-- Initial relative position `!₂[1, 0, x]` for the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP0 (x : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, x]
@[simp] theorem abcabStepP0_zero (x : ℝ) : abcabStepP0 x 0 = 1 := by rfl
@[simp] theorem abcabStepP0_one (x : ℝ) : abcabStepP0 x 1 = 0 := by rfl
@[simp] theorem abcabStepP0_two (x : ℝ) : abcabStepP0 x 2 = x := by rfl

/-- Relative position at step 1 (`.a`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP1 (_r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abcabStepP0 x + (-abcabStepP0 x 0 / abcabStepQ0 u v 0) • abcabStepQ0 u v
/-- Relative position at step 2 (`.b`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP2 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abcabStepP1 r u v x + (-abcabStepP1 r u v x 1 / abcabStepQ1 r u v 1) • abcabStepQ1 r u v
/-- Relative position at step 3 (`.c`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP3 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abcabStepP2 r u v x + (-abcabStepP2 r u v x 2 / abcabStepQ2 r u v 2) • abcabStepQ2 r u v
/-- Relative position at step 4 (`.a`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP4 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abcabStepP3 r u v x + (-abcabStepP3 r u v x 0 / abcabStepQ3 r u v 0) • abcabStepQ3 r u v
/-- Relative position at step 5 (`.b`) of the 5-step `abcab` trajectory. -/
noncomputable def abcabStepP5 (r u v x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abcabStepP4 r u v x + (-abcabStepP4 r u v x 1 / abcabStepQ4 r u v 1) • abcabStepQ4 r u v

theorem abcabStepP1_def (_r u v x : ℝ) : abcabStepP1 _r u v x =
    abcabStepP0 x + (-abcabStepP0 x 0 / abcabStepQ0 u v 0) • abcabStepQ0 u v := by rfl
theorem abcabStepP2_def (r u v x : ℝ) : abcabStepP2 r u v x =
    abcabStepP1 r u v x + (-abcabStepP1 r u v x 1 / abcabStepQ1 r u v 1) • abcabStepQ1 r u v :=
  by rfl
theorem abcabStepP3_def (r u v x : ℝ) : abcabStepP3 r u v x =
    abcabStepP2 r u v x + (-abcabStepP2 r u v x 2 / abcabStepQ2 r u v 2) • abcabStepQ2 r u v :=
  by rfl
theorem abcabStepP4_def (r u v x : ℝ) : abcabStepP4 r u v x =
    abcabStepP3 r u v x + (-abcabStepP3 r u v x 0 / abcabStepQ3 r u v 0) • abcabStepQ3 r u v :=
  by rfl
theorem abcabStepP5_def (r u v x : ℝ) : abcabStepP5 r u v x =
    abcabStepP4 r u v x + (-abcabStepP4 r u v x 1 / abcabStepQ4 r u v 1) • abcabStepQ4 r u v :=
  by rfl

/-- Homography coefficient `a(r, λ)` for the 5-step `abcab` position map. -/
noncomputable def abcabA (r lam : ℝ) : ℝ :=
  -2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 32 * r ^ 4
@[simp, grind =] theorem abcabA_apply (r lam : ℝ) : abcabA r lam =
    -2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam + 32 * r ^ 4 := by rfl

/-- Homography coefficient `b(r, λ)` for the 5-step `abcab` position map. -/
noncomputable def abcabB (r lam : ℝ) : ℝ :=
  8 * (r ^ 2 - 6 * r + 1) * lam ^ 2 -
    (r ^ 6 - 12 * r ^ 5 + 31 * r ^ 4 - 40 * r ^ 3 + 31 * r ^ 2 - 12 * r + 1) * lam +
    16 * r ^ 4 * (r - 1) ^ 2
@[simp, grind =] theorem abcabB_apply (r lam : ℝ) : abcabB r lam =
    8 * (r ^ 2 - 6 * r + 1) * lam ^ 2 -
      (r ^ 6 - 12 * r ^ 5 + 31 * r ^ 4 - 40 * r ^ 3 + 31 * r ^ 2 - 12 * r + 1) * lam +
      16 * r ^ 4 * (r - 1) ^ 2 := by rfl

/-- Homography coefficient `c(r, λ)` for the 5-step `abcab` position map. -/
noncomputable def abcabC (r lam : ℝ) : ℝ := 2 * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam
@[simp, grind =] theorem abcabC_apply (r lam : ℝ) : abcabC r lam =
    2 * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam := by rfl

/-- Homography coefficient `d(r, λ)` for the 5-step `abcab` position map. -/
noncomputable def abcabD (r lam : ℝ) : ℝ :=
  -8 * (r - 1) ^ 2 * lam ^ 2 + (r ^ 6 - 8 * r ^ 5 + 7 * r ^ 4 + 7 * r ^ 2 - 8 * r + 1) * lam
@[simp, grind =] theorem abcabD_apply (r lam : ℝ) : abcabD r lam =
    -8 * (r - 1) ^ 2 * lam ^ 2 + (r ^ 6 - 8 * r ^ 5 + 7 * r ^ 4 + 7 * r ^ 2 - 8 * r + 1) * lam :=
  by rfl

/-- Numerator `-16 λ^2 + (r^4 - 12 r^3 + 6 r^2 - 12 r + 1) λ - 16 r^4` of `q2[2]`. -/
noncomputable def abcabQ2_2Num (r lam : ℝ) : ℝ :=
  -16 * lam ^ 2 + (r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1) * lam - 16 * r ^ 4
@[simp, grind =] theorem abcabQ2_2Num_apply (r lam : ℝ) : abcabQ2_2Num r lam =
    -16 * lam ^ 2 + (r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1) * lam - 16 * r ^ 4 := by rfl

/-- Positive denominator `2 (r + 1)^2 (λ + r^2) ((r - 1)^2 λ + 4 r^3)` for `p3[0]`. -/
noncomputable def abcabP2Den (r lam : ℝ) : ℝ :=
  2 * (r + 1) ^ 2 * (lam + r ^ 2) * ((r - 1) ^ 2 * lam + 4 * r ^ 3)
@[simp, grind =] theorem abcabP2Den_apply (r lam : ℝ) : abcabP2Den r lam =
    2 * (r + 1) ^ 2 * (lam + r ^ 2) * ((r - 1) ^ 2 * lam + 4 * r ^ 3) := by rfl

theorem abcabP2Den_pos {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) : 0 < abcabP2Den r lam := by
  rw [abcabP2Den_apply]; positivity

/-- Numerator of `p3[0] * q2[2] * 4 * abcabP2Den`. -/
noncomputable def abcabGapNum (r lam x : ℝ) : ℝ :=
  2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) * abcabQ2_2Num r lam +
    (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam *
      (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam)
@[simp, grind =] theorem abcabGapNum_apply (r lam x : ℝ) : abcabGapNum r lam x =
    2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) * abcabQ2_2Num r lam +
      (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam *
        (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam) := by rfl

/-- Exact rational formulas for `q1[1]`, `q2[0]`, `q2[2]`, `q3[0]`, `q4[1]`, `p2[0]`, `p2[2]`. -/
theorem abcabStep_coords {r lam x : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    let u := abcabU r lam; let v := abcabV r lam
    abcabStepQ1 r u v 1 = -((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) ∧
    abcabStepQ2 r u v 0 = -(r ^ 2 - 6 * r + 1) * lam / (4 * (lam + r ^ 2)) ∧
    abcabStepQ2 r u v 2 = abcabQ2_2Num r lam / (4 * (r + 1) ^ 2 * (lam + r ^ 2)) ∧
    abcabStepQ3 r u v 0 = -(r ^ 2 - 6 * r + 1) * lam / (4 * (lam + r ^ 2)) ∧
    abcabStepQ4 r u v 1 = -lam * (4 * lam + r * (r - 1) ^ 2) / (2 * (r + 1) * (lam + r ^ 2)) ∧
    abcabStepP2 r u v x 0 =
      r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) / ((r - 1) ^ 2 * lam + 4 * r ^ 3) ∧
    abcabStepP2 r u v x 2 =
      (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam) /
        (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) := by
  dsimp only
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlr : lam + r ^ 2 ≠ 0 := by positivity
  have hcore : (r - 1) ^ 2 * lam + 4 * r ^ 3 ≠ 0 := by positivity
  have hq11 : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 1 =
      -((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) := by
    simp only [abcabStepQ1_def, collisionOp_a_one, abcabStepQ0_zero, abcabStepQ0_one, abcabU_apply]
    field_simp [hr1, hlr]; ring
  have hq20 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0 =
      -(r ^ 2 - 6 * r + 1) * lam / (4 * (lam + r ^ 2)) := by
    simp only [abcabStepQ2_def, collisionOp_b_zero, hq11]
    have hq10 : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 0 = r := by simp [abcabStepQ1_def]
    rw [hq10]; field_simp [hr1, hlr]; ring
  have hq22 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 =
      abcabQ2_2Num r lam / (4 * (r + 1) ^ 2 * (lam + r ^ 2)) := by
    simp only [abcabStepQ2_def, collisionOp_b_two, hq11]
    have hq12 : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 2 = abcabV r lam := by
      simp [abcabStepQ1_def]
    rw [hq12, abcabV_apply, abcabVNum_apply, abcabQ2_2Num_apply]
    field_simp [hr1, hlr]; ring
  have hq30 : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 0 =
      -(r ^ 2 - 6 * r + 1) * lam / (4 * (lam + r ^ 2)) := by
    simp only [abcabStepQ3_def, collisionOp_c_zero, hq20]
  have hq41 : abcabStepQ4 r (abcabU r lam) (abcabV r lam) 1 =
      -lam * (4 * lam + r * (r - 1) ^ 2) / (2 * (r + 1) * (lam + r ^ 2)) := by
    have hq21 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 =
        r * ((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) := by
      simp only [abcabStepQ2_def, collisionOp_b_one, hq11]; ring
    have hq31 : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 1 =
        abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 +
          (1 + r) / 2 * abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 := by
      simp only [abcabStepQ3_def, collisionOp_c_one]
    simp only [abcabStepQ4_def, collisionOp_a_one, hq30, hq31, hq21, hq22, abcabQ2_2Num_apply]
    field_simp [hr1, hlr]; ring
  have hp20 : abcabStepP2 r (abcabU r lam) (abcabV r lam) x 0 =
      r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) / ((r - 1) ^ 2 * lam + 4 * r ^ 3) := by
    have hq10 : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 0 = r := by simp [abcabStepQ1_def]
    simp only [abcabStepP2_def, abcabStepP1_def, abcabStepP0_zero, abcabStepP0_one,
      abcabStepQ0_zero, abcabStepQ0_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hq10, hq11, abcabU_apply]
    field_simp [hr1, hlr, hcore]; ring
  have hp22 : abcabStepP2 r (abcabU r lam) (abcabV r lam) x 2 =
      (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam) /
        (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) := by
    have hq12 : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 2 = abcabV r lam := by
      simp [abcabStepQ1_def]
    simp only [abcabStepP2_def, abcabStepP1_def, abcabStepP0_zero, abcabStepP0_one,
      abcabStepP0_two, abcabStepQ0_zero, abcabStepQ0_one, abcabStepQ0_two, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hq12, hq11, abcabU_apply, abcabV_apply, abcabVNum_apply]
    field_simp [hr1, hlr, hcore]; ring
  exact ⟨hq11, hq20, hq22, hq30, hq41, hp20, hp22⟩

/-- Exact formula `p3[0] = abcabGapNum r lam x / (q2[2] * 4 * abcabP2Den r lam)`. -/
theorem abcabStepP3_0_eq {r lam x : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hq22 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 ≠ 0) :
    abcabStepP3 r (abcabU r lam) (abcabV r lam) x 0 =
      abcabGapNum r lam x /
        (abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 * 4 * abcabP2Den r lam) := by
  obtain ⟨_, hq20, hq22_eq, _, _, hp20, hp22⟩ := abcabStep_coords (x := x) hr hlam
  have hden_ne : (r - 1) ^ 2 * lam + 4 * r ^ 3 ≠ 0 := by positivity
  have hlr : lam + r ^ 2 ≠ 0 := by positivity
  have hr1 : r + 1 ≠ 0 := by linarith
  simp only [abcabStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hp20, hp22, hq20, hq22_eq]
  have hq22n : abcabQ2_2Num r lam ≠ 0 := by
    intro h0; apply hq22; rw [hq22_eq, h0, zero_div]
  simp only [abcabP2Den_apply, abcabGapNum_apply]
  field_simp [hr1, hlr, hden_ne, hq22n]

/-- Five-step `abcab` position homography identity `p5[2] * (c x + d) = p5[0] * (a x + b)`. -/
theorem abcabStepP5_homog {r lam x : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hq22 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 ≠ 0)
    (hq30 : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 0 ≠ 0) :
    let u := abcabU r lam; let v := abcabV r lam
    abcabStepP5 r u v x 2 * (abcabC r lam * x + abcabD r lam) =
      abcabStepP5 r u v x 0 * (abcabA r lam * x + abcabB r lam) := by
  dsimp only
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlr : lam + r ^ 2 ≠ 0 := by positivity
  have hcore : (r - 1) ^ 2 * lam + 4 * r ^ 3 ≠ 0 := by positivity
  obtain ⟨hq11, hq20, hq22_eq, hq30_eq, hq41, hp20, hp22⟩ := abcabStep_coords (x := x) hr hlam
  have hq11_ne : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 1 ≠ 0 := by
    rw [hq11]
    exact div_ne_zero (neg_ne_zero.mpr hcore) (mul_ne_zero (mul_ne_zero two_ne_zero hr1) hlr)
  have hq22n : abcabQ2_2Num r lam ≠ 0 := fun h0 ↦ hq22 (by rw [hq22_eq, h0, zero_div])
  have hq6_r : r ^ 2 - 6 * r + 1 ≠ 0 := fun h0 ↦ hq30 (by rw [hq30_eq, h0]; simp)
  have hq31 : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 1 =
      ((r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1) * lam - 16 * lam ^ 2) /
        (8 * (r + 1) * (lam + r ^ 2)) := by
    have hq21 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 =
        r * ((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) := by
      simp only [abcabStepQ2_def, collisionOp_b_one, hq11]; ring
    simp only [abcabStepQ3_def, collisionOp_c_one, hq21, hq22_eq, abcabQ2_2Num_apply]
    field_simp [hr1, hlr]; ring
  have hq32 : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 2 =
      -r * abcabQ2_2Num r lam / (4 * (r + 1) ^ 2 * (lam + r ^ 2)) := by
    simp only [abcabStepQ3_def, collisionOp_c_two, hq22_eq]; ring
  have hq40 : abcabStepQ4 r (abcabU r lam) (abcabV r lam) 0 =
      r * (r ^ 2 - 6 * r + 1) * lam / (4 * (lam + r ^ 2)) := by
    simp only [abcabStepQ4_def, collisionOp_a_zero, hq30_eq]; ring
  have hq42 : abcabStepQ4 r (abcabU r lam) (abcabV r lam) 2 =
      -r * abcabQ2_2Num r lam / (4 * (r + 1) ^ 2 * (lam + r ^ 2)) := by
    simp only [abcabStepQ4_def, collisionOp_a_two, hq32]
  have hp21 : abcabStepP2 r (abcabU r lam) (abcabV r lam) x 1 = 0 := by
    simp only [abcabStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq11_ne]; ring
  have hp32 : abcabStepP3 r (abcabU r lam) (abcabV r lam) x 2 = 0 := by
    simp only [abcabStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq22]; ring
  have hp30 : abcabStepP3 r (abcabU r lam) (abcabV r lam) x 0 =
      abcabGapNum r lam x /
        (abcabQ2_2Num r lam / (4 * (r + 1) ^ 2 * (lam + r ^ 2)) * 4 * abcabP2Den r lam) := by
    rw [abcabStepP3_0_eq hr hlam hq22, hq22_eq]
  have hp31 : abcabStepP3 r (abcabU r lam) (abcabV r lam) x 1 =
      -abcabStepP2 r (abcabU r lam) (abcabV r lam) x 2 /
        abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 *
        abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 := by
    simp only [abcabStepP3_def, hp21, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq21 : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 =
      r * ((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) := by
    simp only [abcabStepQ2_def, collisionOp_b_one, hq11]; ring
  have hp31' : abcabStepP3 r (abcabU r lam) (abcabV r lam) x 1 =
      (-r * (r + 1) * (-8 * lam ^ 2 + lam * r ^ 4 - 6 * lam * r ^ 3 +
        2 * lam * r ^ 2 * x + 2 * lam * r ^ 2 - 4 * lam * r * x - 6 * lam * r +
        2 * lam * x + lam + 2 * r ^ 5 - 4 * r ^ 4 + 8 * r ^ 3 * x + 2 * r ^ 3)) /
        abcabQ2_2Num r lam := by
    rw [hp31, hp22, hq22_eq, hq21, abcabVNum_apply]
    field_simp [hr1, hlr, hcore, hq22n]; ring
  have hp40 : abcabStepP4 r (abcabU r lam) (abcabV r lam) x 0 = 0 := by
    simp only [abcabStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq30]; ring
  have hq6_h : r * (r - 6) + 1 ≠ 0 := fun h0 ↦ hq6_r (by linear_combination h0)
  have hp41' : abcabStepP4 r (abcabU r lam) (abcabV r lam) x 1 =
      (-8 * lam * r ^ 2 + 16 * lam * r - 8 * lam + r ^ 6 - 8 * r ^ 5 + 2 * r ^ 4 * x +
        7 * r ^ 4 - 8 * r ^ 3 * x - 20 * r ^ 2 * x + 7 * r ^ 2 - 8 * r * x - 8 * r +
        2 * x + 1) / (4 * (r + 1) * (r ^ 2 - 6 * r + 1)) := by
    simp only [abcabStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp31', hp30, hq30_eq, hq31, abcabP2Den_apply, abcabGapNum_apply, abcabVNum_apply]
    field_simp [hr1, hlr, hcore, hq22n, hq6_r, hq6_h, hlam.ne']
    rw [abcabQ2_2Num_apply]; ring
  have hp42' : abcabStepP4 r (abcabU r lam) (abcabV r lam) x 2 =
      (-r * (-8 * lam ^ 2 * r ^ 2 + 16 * lam ^ 2 * r - 8 * lam ^ 2 + lam * r ^ 6 -
        8 * lam * r ^ 5 + 2 * lam * r ^ 4 * x + 7 * lam * r ^ 4 - 8 * lam * r ^ 3 * x -
        32 * lam * r ^ 3 - 20 * lam * r ^ 2 * x + 7 * lam * r ^ 2 - 8 * lam * r * x -
        8 * lam * r + 2 * lam * x + lam - 8 * r ^ 6 + 16 * r ^ 5 - 8 * r ^ 4)) /
        (2 * lam * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1)) := by
    simp only [abcabStepP4_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp32, hp30, hq30_eq, hq32, abcabP2Den_apply, abcabGapNum_apply, abcabVNum_apply]
    field_simp [hr1, hlr, hcore, hq22n, hq6_r, hq6_h, hlam.ne']
    rw [abcabQ2_2Num_apply]; ring
  have h4l' : 4 * lam + r * (r - 1) ^ 2 ≠ 0 := by positivity
  have h4l_eq : 4 * lam + r ^ 3 - 2 * r ^ 2 + r = 4 * lam + r * (r - 1) ^ 2 := by ring
  have h4l : 4 * lam + r ^ 3 - 2 * r ^ 2 + r ≠ 0 := h4l_eq.symm ▸ h4l'
  have hp50' : abcabStepP5 r (abcabU r lam) (abcabV r lam) x 0 =
      (r * (-8 * lam * r ^ 2 + 16 * lam * r - 8 * lam + r ^ 6 - 8 * r ^ 5 +
        2 * r ^ 4 * x + 7 * r ^ 4 - 8 * r ^ 3 * x - 20 * r ^ 2 * x + 7 * r ^ 2 -
        8 * r * x - 8 * r + 2 * x + 1)) / (8 * (4 * lam + r ^ 3 - 2 * r ^ 2 + r)) := by
    simp only [abcabStepP5_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp40, hp41', hq41, hq40, h4l_eq]
    field_simp [hr1, hlr, hq6_r, hq6_h, hlam.ne', h4l']; ring
  have hp52' : abcabStepP5 r (abcabU r lam) (abcabV r lam) x 2 =
      (-r * (-8 * lam ^ 2 * r ^ 2 + 48 * lam ^ 2 * r - 8 * lam ^ 2 + lam * r ^ 6 -
        12 * lam * r ^ 5 + 2 * lam * r ^ 4 * x + 31 * lam * r ^ 4 -
        16 * lam * r ^ 3 * x - 40 * lam * r ^ 3 - 4 * lam * r ^ 2 * x +
        31 * lam * r ^ 2 - 16 * lam * r * x - 12 * lam * r + 2 * lam * x + lam -
        16 * r ^ 6 + 32 * r ^ 5 - 32 * r ^ 4 * x - 16 * r ^ 4)) /
        (8 * lam * (4 * lam + r ^ 3 - 2 * r ^ 2 + r)) := by
    simp only [abcabStepP5_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp42', hp41', hq41, hq42, abcabQ2_2Num_apply, h4l_eq]
    field_simp [hr1, hlr, hq6_r, hq6_h, hlam.ne', h4l']; ring
  have hP5 : abcabStepP5 r (abcabU r lam) (abcabV r lam) x 2 * (abcabC r lam * x + abcabD r lam) -
      abcabStepP5 r (abcabU r lam) (abcabV r lam) x 0 * (abcabA r lam * x + abcabB r lam) = 0 := by
    rw [hp50', hp52', abcabA_apply, abcabB_apply, abcabC_apply, abcabD_apply]
    field_simp [hlam.ne', h4l]; ring
  exact sub_eq_zero.mp hP5

end AbcabTrajectoryAndHomography

section AbcabFixedPointAndElimination

/-- Fixed-point elimination cubic `K(r, x)` for the `abcab` pattern. -/
noncomputable def abcabFixedPtK (r x : ℝ) : ℝ :=
  2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * x ^ 3 +
    (r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 - 15 * r + 1) * x ^ 2 +
    (-4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2) * x +
    (-5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1)
theorem abcabFixedPtK_def : abcabFixedPtK = fun r x : ℝ ↦
    2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * x ^ 3 +
      (r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 - 15 * r + 1) *
        x ^ 2 +
      (-4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2) * x +
      (-5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1) :=
  by rfl
@[simp, grind =] theorem abcabFixedPtK_apply (r x : ℝ) : abcabFixedPtK r x =
    2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * x ^ 3 +
      (r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 - 15 * r + 1) *
        x ^ 2 +
      (-4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2) * x +
      (-5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1) :=
  by rfl

/-- Resultant identity eliminating `λ` between `abcabCp32 r lam = 0` and
`c x^2 + (d - a) x - b = 0`. -/
theorem abcabCp32_fixedPt_resultant {r lam x : ℝ} (hcp : abcabCp32 r lam = 0)
    (hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0) :
    -2048 * r ^ 5 * (r ^ 2 - 6 * r + 1) * abcabFixedPtK r x ^ 2 = 0 := by
  let b2 := -8 * ((r - 1) ^ 2 * x + (r ^ 2 - 6 * r + 1))
  let b1 := 2 * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * x ^ 2 +
    (r ^ 6 - 8 * r ^ 5 + 7 * r ^ 4 + 7 * r ^ 2 - 8 * r + 1 +
      2 * (r ^ 4 - 8 * r ^ 3 - 2 * r ^ 2 - 8 * r + 1)) * x +
    (r ^ 6 - 12 * r ^ 5 + 31 * r ^ 4 - 40 * r ^ 3 + 31 * r ^ 2 - 12 * r + 1)
  let b0 := -32 * r ^ 4 * x - 16 * r ^ 4 * (r - 1) ^ 2
  have hfix_q : b2 * lam ^ 2 + b1 * lam + b0 = 0 := by
    have hid : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam =
        b2 * lam ^ 2 + b1 * lam + b0 := by
      simp only [b2, b1, b0, abcabA_apply, abcabB_apply, abcabC_apply, abcabD_apply]; ring
    rwa [← hid]
  have hcp' : 32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 = 0 := by
    rw [abcabCp32_apply] at hcp; exact hcp
  have hres := sylvester32_eq_zero hcp' hfix_q
  simp only [sylvester32Poly_def, b2, b1, b0, abcabFixedPtK_apply] at hres ⊢
  linear_combination hres

/-- On `r ∈ (0, 1)`, `(r ^ 2 - 6 * r + 1) * abcabFixedPtK r x = 0` from `abcabCp32 = 0` and
the fixed-point quadratic. -/
theorem abcabFixedPtK_eq_zero_of_mem_Ioo {r lam x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hcp : abcabCp32 r lam = 0)
    (hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0) :
    (r ^ 2 - 6 * r + 1) * abcabFixedPtK r x = 0 := by
  have hres := abcabCp32_fixedPt_resultant hcp hfix
  have hne : -2048 * r ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hr.1.ne')
  have hq : (r ^ 2 - 6 * r + 1) * abcabFixedPtK r x ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hres)).resolve_left hne
  rcases mul_eq_zero.mp hq with h0 | hk
  · rw [h0, zero_mul]
  · rw [sq_eq_zero_iff.mp hk, mul_zero]

/-- At `r = cipraMaxR2`, `c = 0`, `a - d > 0`, and `b > 0` for all `lam ≥ 0`, so no `x ≥ 0`
solves the fixed-point equation. -/
theorem abcabFixedPt_no_nonneg_at_cipraMaxR2 {lam x : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    abcabC cipraMaxR2 lam = 0 ∧
      0 < abcabA cipraMaxR2 lam - abcabD cipraMaxR2 lam ∧
      0 < abcabB cipraMaxR2 lam ∧
      abcabC cipraMaxR2 lam * x ^ 2 +
        (abcabD cipraMaxR2 lam - abcabA cipraMaxR2 lam) * x - abcabB cipraMaxR2 lam ≠ 0 := by
  have hq := cipraMaxR2_sq_sub_six_add_one
  have hc : abcabC cipraMaxR2 lam = 0 := by rw [abcabC_apply, hq]; ring
  have hr_tight : (1715728 : ℝ) / 10000000 < cipraMaxR2 := by
    rw [cipraMaxR2_def]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    by_contra h; push Not at h; nlinarith
  have had_eq : abcabA cipraMaxR2 lam - abcabD cipraMaxR2 lam =
      32 * cipraMaxR2 * lam ^ 2 + (1312 * cipraMaxR2 - 224) * lam +
        (6528 * cipraMaxR2 - 1120) := by
    rw [abcabA_apply, abcabD_apply]
    linear_combination (8 * lam ^ 2 + lam * (-cipraMaxR2 ^ 4 + 2 * cipraMaxR2 ^ 3 +
        4 * cipraMaxR2 ^ 2 + 38 * cipraMaxR2 + 221) +
      (32 * cipraMaxR2 ^ 2 + 192 * cipraMaxR2 + 1120)) * hq
  have had : 0 < abcabA cipraMaxR2 lam - abcabD cipraMaxR2 lam := by
    rw [had_eq]; nlinarith [cipraMaxR2_pos, sq_nonneg lam]
  have hb_eq : abcabB cipraMaxR2 lam =
      (2240 * cipraMaxR2 - 384) * lam + (76096 * cipraMaxR2 - 13056) := by
    rw [abcabB_apply]
    linear_combination (8 * lam ^ 2 + lam * (-cipraMaxR2 ^ 4 + 6 * cipraMaxR2 ^ 3 +
        6 * cipraMaxR2 ^ 2 + 70 * cipraMaxR2 + 383) +
      16 * (cipraMaxR2 ^ 4 + 4 * cipraMaxR2 ^ 3 + 24 * cipraMaxR2 ^ 2 +
        140 * cipraMaxR2 + 816)) * hq
  have hb : 0 < abcabB cipraMaxR2 lam := by rw [hb_eq]; nlinarith
  exact ⟨hc, had, hb, fun h0 ↦ by rw [hc] at h0; nlinarith⟩

private lemma polyNeg_on_Icc (cs : List ℚ) (a b : ℚ) (f : ℝ → ℝ)
    (heval : ∀ t : ℝ, ((Polynomial.ratListToPoly cs).map (Rat.castHom ℝ)).eval t = f t)
    (hbool : Polynomial.polyNegOnIccBool cs a b = true)
    {r : ℝ} (hr : r ∈ Set.Icc (a : ℝ) b) : f r < 0 := by
  rw [← heval]; exact (Polynomial.polyNegOnIccBool_eq_true_iff cs a b).mp hbool r hr

/-- For `r ∈ (cipraMaxR2, 1)`, all four coefficients of `abcabFixedPtK r` are strictly negative,
hence `abcabFixedPtK r x < 0` for all `x ≥ 0`. -/
theorem abcabFixedPtK_neg_of_gt_cipraMaxR2 {r x : ℝ} (hr : r ∈ Set.Ioo cipraMaxR2 1) (hx : 0 ≤ x) :
    abcabFixedPtK r x < 0 := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨cipraMaxR2_pos.trans hr.1, hr.2⟩
  have hcc : r ∈ Set.Icc ((Rat.divInt 17157 100000 : ℚ) : ℝ) (1 : ℚ) := by
    simpa only [Rat.cast_divInt, Rat.cast_one, Int.cast_ofNat] using
      ⟨(cipraMaxR2_bounds.1.trans hr.1).le, hr.2.le⟩
  have hc3 : 2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) < 0 := by
    have hr_pos : 0 < r := hr01.1
    have h1 : 0 < 2 * (r + 1) ^ 3 := by positivity
    have h2 : r ^ 2 - 6 * r + 1 < 0 := (quadTwo_neg_iff hr01).mpr hr.1
    nlinarith
  have hc2 : r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 - 15 * r + 1 < 0 :=
    polyNeg_on_Icc [1, -15, -33, -9, 7, -9, -7, 1] (Rat.divInt 17157 100000) 1
      (fun t ↦ t ^ 7 - 7 * t ^ 6 - 9 * t ^ 5 + 7 * t ^ 4 - 9 * t ^ 3 - 33 * t ^ 2 - 15 * t + 1)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc
  have hc1 : -4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2 < 0 :=
    polyNeg_on_Icc [-2, 6, 0, -40, -34, 6, 4, -4] (Rat.divInt 17157 100000) 1
      (fun t ↦ -4 * t ^ 7 + 4 * t ^ 6 + 6 * t ^ 5 - 34 * t ^ 4 - 40 * t ^ 3 + 6 * t - 2)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc
  have hc0 : -5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 +
      7 * r - 1 < 0 :=
    polyNeg_on_Icc [-1, 7, -3, -43, -31, 9, 3, -5] (Rat.divInt 17157 100000) 1
      (fun t ↦ -5 * t ^ 7 + 3 * t ^ 6 + 9 * t ^ 5 - 31 * t ^ 4 - 43 * t ^ 3 - 3 * t ^ 2 + 7 * t - 1)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc
  rw [abcabFixedPtK_apply]
  nlinarith [pow_nonneg hx 3, sq_nonneg x]

/-- No nonnegative fixed point exists for `r ∈ [cipraMaxR2, 1)`. -/
theorem abcab_no_fixedPt_of_ge_cipraMaxR2 {r lam x : ℝ} (hr : r ∈ Set.Ico cipraMaxR2 1)
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hcp : abcabCp32 r lam = 0)
    (hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0) :
    False := by
  rcases hr.1.eq_or_lt with rfl | hgt
  · exact (abcabFixedPt_no_nonneg_at_cipraMaxR2 hlam hx).2.2.2 hfix
  · have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨cipraMaxR2_pos.trans hgt, hr.2⟩
    have hq : r ^ 2 - 6 * r + 1 < 0 := (quadTwo_neg_iff hr01).mpr hgt
    have hk := abcabFixedPtK_eq_zero_of_mem_Ioo hr01 hcp hfix
    have hk0 : abcabFixedPtK r x = 0 := (mul_eq_zero.mp hk).resolve_left hq.ne
    linarith [abcabFixedPtK_neg_of_gt_cipraMaxR2 ⟨hgt, hr.2⟩ hx]

/-- On `r ∈ (0, cipraMaxR2)`, `abcabFixedPtK r` has `c3 > 0`, `c1 < 0`, `c0 < 0`. -/
theorem abcabFixedPtK_coeffs_of_lt_cipraMaxR2 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < 2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) ∧
      -4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2 < 0 ∧
      -5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1 < 0 := by
  have hr_pos : 0 < r := hr.1
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hcc : r ∈ Set.Icc ((0 : ℚ) : ℝ) (Rat.divInt 17158 100000) := by
    simpa only [Rat.cast_zero, Rat.cast_divInt, Int.cast_ofNat] using
      ⟨hr.1.le, (hr.2.trans cipraMaxR2_bounds.2).le⟩
  refine ⟨mul_pos (by positivity) ((quadTwo_pos_iff hr01).mpr hr.2), ?_, ?_⟩
  · exact polyNeg_on_Icc [-2, 6, 0, -40, -34, 6, 4, -4] 0 (Rat.divInt 17158 100000)
      (fun t ↦ -4 * t ^ 7 + 4 * t ^ 6 + 6 * t ^ 5 - 34 * t ^ 4 - 40 * t ^ 3 + 6 * t - 2)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc
  · exact polyNeg_on_Icc [-1, 7, -3, -43, -31, 9, 3, -5] 0 (Rat.divInt 17158 100000)
      (fun t ↦ -5 * t ^ 7 + 3 * t ^ 6 + 9 * t ^ 5 - 31 * t ^ 4 - 43 * t ^ 3 - 3 * t ^ 2 + 7 * t - 1)
      (fun t ↦ by simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring)
      (by decide) hcc

private lemma continuous_abcabFixedPtK_r (x : ℝ) :
    Continuous (fun r : ℝ ↦ abcabFixedPtK r x) := by
  simp only [abcabFixedPtK_apply]; fun_prop

private lemma continuous_abcabFixedPtK_x (r : ℝ) :
    Continuous (fun x : ℝ ↦ abcabFixedPtK r x) := by
  simp only [abcabFixedPtK_apply]; fun_prop

private lemma abcabFixedPtK_strictMono_above {r x y : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2)
    (hx : 0 < x) (hxy : x < y) (hkx : 0 ≤ abcabFixedPtK r x) :
    abcabFixedPtK r x < abcabFixedPtK r y := by
  obtain ⟨hc3, hc1, hc0⟩ := abcabFixedPtK_coeffs_of_lt_cipraMaxR2 hr
  set c3 := 2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1)
  set c1 := -4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2
  set c0 := -5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1
  have hid : x ^ 2 * (abcabFixedPtK r y - abcabFixedPtK r x) =
      (y - x) * (c3 * x ^ 2 * y ^ 2 + abcabFixedPtK r x * (y + x) +
        (-c1) * x * y + (-c0) * (y + x)) := by
    simp only [c3, c1, c0, abcabFixedPtK_apply]; ring
  have hy : 0 < y := hx.trans hxy
  have hpos : 0 < x ^ 2 * (abcabFixedPtK r y - abcabFixedPtK r x) := by
    rw [hid]
    have h1 : 0 < c3 * x ^ 2 * y ^ 2 := mul_pos (mul_pos hc3 (sq_pos_of_pos hx)) (sq_pos_of_pos hy)
    have h2 : 0 ≤ abcabFixedPtK r x * (y + x) := mul_nonneg hkx (by linarith)
    have h3 : 0 < (-c1) * x * y := mul_pos (mul_pos (neg_pos.mpr hc1) hx) hy
    have h4 : 0 < (-c0) * (y + x) := mul_pos (neg_pos.mpr hc0) (add_pos hy hx)
    exact mul_pos (sub_pos.mpr hxy) (by linarith)
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  nlinarith

private lemma abcabFixedPtK_upper_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabFixedPtK r (1 + 200 / (r ^ 2 - 6 * r + 1)) := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hq : 0 < r ^ 2 - 6 * r + 1 := (quadTwo_pos_iff hr01).mpr hr.2
  have hr1 : 1 ≤ r + 1 := by linarith [hr.1]
  have hp : ∀ k : ℕ, 0 ≤ r ^ k ∧ r ^ k ≤ 1 := fun k ↦
    ⟨pow_nonneg hr01.1.le k, pow_le_one₀ hr01.1.le hr01.2.le⟩
  have h2 := hp 2; have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
  have h6 := hp 6; have h7 := hp 7
  set y := 1 + 200 / (r ^ 2 - 6 * r + 1)
  have hy1 : 1 < y := by dsimp [y]; linarith [div_pos (by norm_num : (0 : ℝ) < 200) hq]
  have hy_mul : 2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * y ≥ 400 := by
    have h200 : (r ^ 2 - 6 * r + 1) * y = r ^ 2 - 6 * r + 1 + 200 := by
      dsimp [y]; rw [mul_add, mul_one, mul_div_cancel₀ _ hq.ne']
    have hcub : 1 ≤ (r + 1) ^ 3 := one_le_pow₀ hr1
    nlinarith
  have hc2 : -72 ≤ r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 -
      15 * r + 1 := by linarith
  have hc1 : -84 ≤ -4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2 := by
    linarith
  have hc0 : -90 ≤ -5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 +
      7 * r - 1 := by linarith
  rw [abcabFixedPtK_apply]
  nlinarith [sq_pos_of_pos (zero_lt_one.trans hy1)]

/-- Unique positive root `abcabPosX r` of `abcabFixedPtK r` on `(0, cipraMaxR2)`. -/
noncomputable def abcabPosX (r : ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ abcabFixedPtK r x = 0}
theorem abcabPosX_def (r : ℝ) :
    abcabPosX r = sInf {x : ℝ | 0 < x ∧ abcabFixedPtK r x = 0} := by rfl

/-- On `(0, cipraMaxR2)`, `abcabPosX r` is the unique nonnegative root of `abcabFixedPtK r`,
with `abcabFixedPtK r x < 0` on `[0, abcabPosX r)` and `> 0` on `(abcabPosX r, ∞)`. -/
theorem abcabPosX_spec {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabPosX r ∧ abcabPosX r < 1 + 200 / (r ^ 2 - 6 * r + 1) ∧
      abcabFixedPtK r (abcabPosX r) = 0 ∧
      (∀ x : ℝ, 0 ≤ x → abcabFixedPtK r x = 0 → x = abcabPosX r) ∧
      (∀ x : ℝ, 0 ≤ x → x < abcabPosX r → abcabFixedPtK r x < 0) ∧
      (∀ x : ℝ, abcabPosX r < x → 0 < abcabFixedPtK r x) := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hq : 0 < r ^ 2 - 6 * r + 1 := (quadTwo_pos_iff hr01).mpr hr.2
  have hc0 : abcabFixedPtK r 0 < 0 := by
    have := (abcabFixedPtK_coeffs_of_lt_cipraMaxR2 hr).2.2
    rw [abcabFixedPtK_apply]; simpa using this
  set hi := 1 + 200 / (r ^ 2 - 6 * r + 1)
  have hhi_pos : 0 < hi := by dsimp [hi]; positivity
  have hhi : 0 < abcabFixedPtK r hi := abcabFixedPtK_upper_pos hr
  obtain ⟨x₀, ⟨hx0_ge, hx0_le⟩, hx0_z⟩ := intermediate_value_Icc hhi_pos.le
    (continuous_abcabFixedPtK_x r).continuousOn ⟨hc0.le, hhi.le⟩
  have hx0_pos : 0 < x₀ := lt_of_le_of_ne hx0_ge fun h ↦ by rw [← h] at hx0_z; linarith
  have hx0_lt : x₀ < hi := lt_of_le_of_ne hx0_le fun h ↦ by rw [h] at hx0_z; linarith
  have huniq : ∀ x : ℝ, 0 ≤ x → abcabFixedPtK r x = 0 → x = x₀ := by
    intro x hx hxz
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · have hx_pos : 0 < x := lt_of_le_of_ne hx fun h ↦ by rw [← h] at hxz; linarith
      exfalso; linarith [abcabFixedPtK_strictMono_above hr hx_pos hlt hxz.symm.le]
    · rfl
    · exfalso; linarith [abcabFixedPtK_strictMono_above hr hx0_pos hgt hx0_z.symm.le]
  have hset : {x : ℝ | 0 < x ∧ abcabFixedPtK r x = 0} = {x₀} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hz⟩ ↦ huniq x hx.le hz, fun h ↦ h ▸ ⟨hx0_pos, hx0_z⟩⟩
  have heq : abcabPosX r = x₀ := by rw [abcabPosX_def, hset, csInf_singleton]
  rw [heq]
  refine ⟨hx0_pos, hx0_lt, hx0_z, huniq, fun x hx hlt ↦ ?_, fun x hgt ↦ ?_⟩
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · linarith
    · linarith [abcabFixedPtK_strictMono_above hr hx_pos hlt hge]
  · exact hx0_z ▸ abcabFixedPtK_strictMono_above hr hx0_pos hgt hx0_z.symm.le

private lemma continuousOn_uniqueRoot_Ioo' {F : ℝ → ℝ → ℝ} {a₀ b₀ : ℝ}
    (hFr : ∀ y, Continuous (fun r : ℝ ↦ F r y))
    (hFy : ∀ r, Continuous (fun y : ℝ ↦ F r y))
    {lo hi branch : ℝ → ℝ}
    (hlo : ContinuousOn lo (Set.Ioo a₀ b₀)) (hhi : ContinuousOn hi (Set.Ioo a₀ b₀))
    (hmem : ∀ r ∈ Set.Ioo a₀ b₀, lo r < branch r ∧ branch r < hi r)
    (hsign : ∀ r ∈ Set.Ioo a₀ b₀, ∀ a b : ℝ,
      lo r < a → a < branch r → branch r < b → b < hi r → F r a * F r b < 0)
    (huniq : ∀ r ∈ Set.Ioo a₀ b₀, ∀ y : ℝ,
      lo r < y → y < hi r → F r y = 0 → y = branch r) :
    ContinuousOn branch (Set.Ioo a₀ b₀) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  obtain ⟨hlo₀, hhi₀⟩ := hmem r₀ hr₀
  set a : ℝ := max ((lo r₀ + branch r₀) / 2) (branch r₀ - ε / 2)
  set b : ℝ := min ((branch r₀ + hi r₀) / 2) (branch r₀ + ε / 2)
  have hla : lo r₀ < a := lt_max_of_lt_left (by linarith)
  have ha_y : a < branch r₀ := max_lt (by linarith) (by linarith)
  have hy_b : branch r₀ < b := lt_min (by linarith) (by linarith)
  have hbh : b < hi r₀ := min_lt_of_left_lt (by linarith)
  have hprod₀ : F r₀ a * F r₀ b < 0 := hsign r₀ hr₀ a b hla ha_y hy_b hbh
  obtain ⟨δ₀, hδ₀_pos, _⟩ := Metric.isOpen_iff.mp isOpen_Ioo r₀ hr₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hlo r₀ hr₀ (a - lo r₀) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hhi r₀ hr₀ (hi r₀ - b) (by linarith)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp ((hFr a).mul (hFr b)).continuousAt
    (-(F r₀ a * F r₀ b) / 2) (by linarith)
  refine ⟨min (min δ₀ δ₁) (min δ₂ δ₃), by positivity, fun r hr hdist ↦ ?_⟩
  have hdist1 : dist r r₀ < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdist2 : dist r r₀ < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist3 : dist r r₀ < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlor : lo r < a := by
    have h1 := hδ₁ r hr hdist1; rw [Real.dist_eq, abs_lt] at h1; linarith
  have hhir : b < hi r := by
    have h2 := hδ₂ r hr hdist2; rw [Real.dist_eq, abs_lt] at h2; linarith
  have hprod : F r a * F r b < 0 := by
    have h3 := hδ₃ hdist3; dsimp at h3; rw [Real.dist_eq, abs_lt] at h3; linarith
  obtain ⟨y, hy_mem, hy_root⟩ : ∃ y ∈ Set.Icc a b, F r y = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with ha_neg | ha_pos
    · exact intermediate_value_Icc (ha_y.trans hy_b).le (hFy r).continuousOn
        ⟨ha_neg.le, (by nlinarith : 0 < F r b).le⟩
    · exact intermediate_value_Icc' (ha_y.trans hy_b).le (hFy r).continuousOn
        ⟨(by nlinarith : F r b < 0).le, ha_pos.le⟩
  have hy_eq : y = branch r :=
    huniq r hr y (lt_of_lt_of_le hlor hy_mem.1) (lt_of_le_of_lt hy_mem.2 hhir) hy_root
  rw [← hy_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy_mem.1, le_max_right ((lo r₀ + branch r₀) / 2) (branch r₀ - ε / 2)],
    by linarith [hy_mem.2, min_le_right ((branch r₀ + hi r₀) / 2) (branch r₀ + ε / 2)]⟩

/-- Continuity of `abcabPosX` on `(0, cipraMaxR2)`. -/
theorem continuousOn_abcabPosX : ContinuousOn abcabPosX (Set.Ioo (0 : ℝ) cipraMaxR2) := by
  have hhi_cont : ContinuousOn (fun r : ℝ ↦ 1 + 200 / (r ^ 2 - 6 * r + 1))
      (Set.Ioo (0 : ℝ) cipraMaxR2) := by
    refine continuousOn_const.add (continuousOn_const.div (by fun_prop) fun r hr ↦ ?_)
    exact ((quadTwo_pos_iff ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩).mpr hr.2).ne'
  refine continuousOn_uniqueRoot_Ioo' continuous_abcabFixedPtK_r continuous_abcabFixedPtK_x
    continuousOn_const hhi_cont
    (fun r hr ↦ ⟨(abcabPosX_spec hr).1, (abcabPosX_spec hr).2.1⟩)
    (fun r hr a b ha hax hxb hb ↦ ?_)
    (fun r hr y hy _ hyz ↦ (abcabPosX_spec hr).2.2.2.1 y hy.le hyz)
  exact mul_neg_of_neg_of_pos ((abcabPosX_spec hr).2.2.2.2.1 a ha.le hax)
    ((abcabPosX_spec hr).2.2.2.2.2 b hxb)

end AbcabFixedPointAndElimination

end Papers.arxiv_2411_10324
