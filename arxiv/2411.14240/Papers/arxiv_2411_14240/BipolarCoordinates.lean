module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Martínez, J. Vidarte, and J. L. Zapata,
"Modeling and dynamics near irregular elongated asteroids", arXiv:2411.14240 (v1),
https://arxiv.org/abs/2411.14240. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bipolar Distance Geometry, Cylindrical Bijection, and Scaled Segment Potential

This module formalizes the bipolar distance geometry, the cylindrical-to-bipolar coordinate
bijection, the scaled gravitational potential of a straight segment with linear density, its
smoothness and exact gradient off the segment, and sharp logarithmic bounds from Sections 3–4 of
E. Martínez, J. Vidarte, and J. L. Zapata, *Modeling and dynamics near irregular elongated
asteroids*, `arXiv:2411.14240v1`
(`StraightSementLinearDensityEnvio.tex`, lines 214–274 and 321–334).

## Main declarations

* **Scaled segment & endpoint distances**:
  - `scaledSegment`, `isClosed_scaledSegment`,
    `scaledRightEndpoint`, `scaledLeftEndpoint`
  - `scaledDistRight` ($R_1$), `scaledDistLeft` ($R_2$),
    `scaledDistSum` ($s = R_1 + R_2$), `scaledDistDiff` ($d = R_1 - R_2$)
  - `scaledDistSum_sq_sub_scaledDistDiff_sq`: $s^2 - d^2 = 4 R_1 R_2$
* **Bipolar distance bounds and segment/axis characterizations**:
  - `two_lt_scaledDistSum_of_notMem`, `scaledDistDiff_mem_Icc`,
    `scaledDistSum_eq_two_iff_mem_scaledSegment`,
    `scaledDistDiff_eq_neg_two_iff`, `scaledDistDiff_eq_neg_two_iff_global`,
    `scaledDistDiff_eq_two_iff`, `scaledDistDiff_eq_two_iff_global`,
    `scaledDist_properties`, `scaledDistDiff_mem_Ioo_of_offAxis`
* **Cylindrical-bipolar coordinate bijection**:
  - `cylindricalDistSum`, `cylindricalDistDiff`, `radiusOfSD`,
    `axialOfSD`, `bipolarCylindricalEquiv`
  - `radiusOfSD_cylindrical`, `axialOfSD_cylindrical`,
    `cylindricalDistSum_of_sd`, `cylindricalDistDiff_of_sd`
* **Scaled potential, smoothness, exact gradient, and logarithmic bounds**:
  - `bipolarPotentialFormula`, `scaledSegmentPotential`,
    `cylindricalPotential`, `scaledSegmentPotentialGrad`
  - `scaledSegmentPotential_cylindrical`, `contDiffAt_scaledSegmentPotential`,
    `hasFDerivAt_scaledSegmentPotential`, `hasDerivAt_cylindricalPotential_r`,
    `hasDerivAt_cylindricalPotential_x`, `contDiffAt_cylindricalPotential`
  - `four_lt_mul_log_div_of_two_lt`,
    `four_mul_sub_sq_sub_four_mul_log_mem_Ioo`,
    `scaledSegmentPotentialGrad_ne_zero`

## Source correspondence

* Scaled potential (Section 3, eq. (8), lines 214–218):
  `bipolarPotentialFormula`, `scaledSegmentPotential`
* Auxiliary bipolar variables (Section 3, eq. (9), lines 221–225):
  `scaledDistRight`, `scaledDistLeft`, `scaledDistSum`,
  `scaledDistDiff`
* Lemma 3.1 (Section 3, lines 231–245):
  `two_lt_scaledDistSum_of_notMem`, `scaledDistDiff_mem_Icc`,
  `scaledDistSum_eq_two_iff_mem_scaledSegment`,
  `scaledDistDiff_eq_neg_two_iff`, `scaledDistDiff_eq_two_iff`,
  `scaledDist_properties`
* Scaled Cartesian equations of motion (Section 3, eq. (10), lines 266–273):
  `scaledSegmentPotentialGrad`, `hasFDerivAt_scaledSegmentPotential`
* Proposition 3.2 (Section 3, lines 301–309):
  `scaledSegmentPotentialGrad_ne_zero`
* Cylindrical-bipolar relations (Section 4, eqs. (14)–(15),
  lines 322–333): `cylindricalDistSum`, `cylindricalDistDiff`,
  `radiusOfSD`, `axialOfSD`, `bipolarCylindricalEquiv`

## Formalization notes

* In eq. (10) (line 269 of `arXiv:2411.14240v1`), the numerator of
  the first term in $\dot{p}_\xi = -\partial_\xi U$ is written as $4(4d + 12As) = 16(d + 3As)$
  (likewise in eq. (12), line 296, and eq. (13), line 318), whereas differentiating
  $U(Q; A)$ in eq. (8) yields $-\partial_\xi U = 4(d + 3As)/(s^2 - d^2) -
  3A \ln((s + 2)/(s - 2))$, matching the factor-of-$4$-smaller equilibrium numerator $F_2$ in
  eq. (16) (line 340). Theorem
  `hasFDerivAt_scaledSegmentPotential` proves the exact Fréchet derivative, and
  `exists_paperAxialForce_ne_negGrad` exhibits a concrete counterexample to the printed factor.
-/

@[expose] public section

open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2411_14240

/-! ### 1. Scaled Segment and Auxiliary Bipolar Variables -/

section SegmentAndDistances

/-- The scaled straight segment $\mathcal{S} = [-1 - A, 1 - A] \times \{0\} \times \{0\}$ in
$\mathbb{R}^3$. -/
def scaledSegment (A : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {Q | Q 0 ∈ Set.Icc (-1 - A) (1 - A) ∧ Q 1 = 0 ∧ Q 2 = 0}

/-- Definitional unfolding of `scaledSegment`. -/
theorem scaledSegment_def (A : ℝ) :
    scaledSegment A = {Q | Q 0 ∈ Set.Icc (-1 - A) (1 - A) ∧ Q 1 = 0 ∧ Q 2 = 0} :=
  rfl

@[simp, grind =]
theorem mem_scaledSegment_iff {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)} :
    Q ∈ scaledSegment A ↔ Q 0 ∈ Set.Icc (-1 - A) (1 - A) ∧ Q 1 = 0 ∧ Q 2 = 0 :=
  Iff.rfl

/-- The scaled straight segment $\mathcal{S}$ is a closed subset of $\mathbb{R}^3$. -/
theorem isClosed_scaledSegment (A : ℝ) : IsClosed (scaledSegment A) := by
  have h0 : Continuous fun Q : EuclideanSpace ℝ (Fin 3) ↦ Q 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous
  have h1 : Continuous fun Q : EuclideanSpace ℝ (Fin 3) ↦ Q 1 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous
  have h2 : Continuous fun Q : EuclideanSpace ℝ (Fin 3) ↦ Q 2 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
  exact (isClosed_Icc.preimage h0).inter
    ((isClosed_singleton.preimage h1).inter (isClosed_singleton.preimage h2))

/-- The right endpoint $(1 - A, 0, 0)$ of the scaled segment in $\mathbb{R}^3$. -/
noncomputable def scaledRightEndpoint (A : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - A, 0, 0]

/-- Definitional unfolding of `scaledRightEndpoint`. -/
theorem scaledRightEndpoint_def (A : ℝ) :
    scaledRightEndpoint A = !₂[1 - A, 0, 0] :=
  rfl

@[simp, grind =]
theorem scaledRightEndpoint_apply_zero (A : ℝ) : scaledRightEndpoint A 0 = 1 - A := rfl

@[simp, grind =]
theorem scaledRightEndpoint_apply_one (A : ℝ) : scaledRightEndpoint A 1 = 0 := rfl

@[simp, grind =]
theorem scaledRightEndpoint_apply_two (A : ℝ) : scaledRightEndpoint A 2 = 0 := rfl

/-- The right endpoint belongs to the scaled segment. -/
theorem scaledRightEndpoint_mem_scaledSegment (A : ℝ) :
    scaledRightEndpoint A ∈ scaledSegment A := by
  simp only [mem_scaledSegment_iff, Set.mem_Icc, scaledRightEndpoint_apply_zero,
    scaledRightEndpoint_apply_one, scaledRightEndpoint_apply_two, and_self, and_true]
  constructor <;> linarith

/-- The left endpoint $(-1 - A, 0, 0)$ of the scaled segment in $\mathbb{R}^3$. -/
noncomputable def scaledLeftEndpoint (A : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1 - A, 0, 0]

/-- Definitional unfolding of `scaledLeftEndpoint`. -/
theorem scaledLeftEndpoint_def (A : ℝ) :
    scaledLeftEndpoint A = !₂[-1 - A, 0, 0] :=
  rfl

@[simp, grind =]
theorem scaledLeftEndpoint_apply_zero (A : ℝ) : scaledLeftEndpoint A 0 = -1 - A := rfl

@[simp, grind =]
theorem scaledLeftEndpoint_apply_one (A : ℝ) : scaledLeftEndpoint A 1 = 0 := rfl

@[simp, grind =]
theorem scaledLeftEndpoint_apply_two (A : ℝ) : scaledLeftEndpoint A 2 = 0 := rfl

/-- The left endpoint belongs to the scaled segment. -/
theorem scaledLeftEndpoint_mem_scaledSegment (A : ℝ) :
    scaledLeftEndpoint A ∈ scaledSegment A := by
  simp only [mem_scaledSegment_iff, Set.mem_Icc, scaledLeftEndpoint_apply_zero,
    scaledLeftEndpoint_apply_one, scaledLeftEndpoint_apply_two, and_self, and_true]
  constructor <;> linarith

/-- The Euclidean distance between the right and left endpoints of the scaled segment is $2$. -/
theorem dist_scaledRightEndpoint_scaledLeftEndpoint (A : ℝ) :
    dist (scaledRightEndpoint A) (scaledLeftEndpoint A) = 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, scaledRightEndpoint_apply_zero, scaledLeftEndpoint_apply_zero,
    scaledRightEndpoint_apply_one, scaledLeftEndpoint_apply_one,
    scaledRightEndpoint_apply_two, scaledLeftEndpoint_apply_two, sub_zero, sq_abs]
  rw [show (1 - A - (-1 - A)) ^ 2 + 0 ^ 2 + 0 ^ 2 = (2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

/-- Distance $R_1 = \sqrt{(-1 + A + Q_0)^2 + Q_1^2 + Q_2^2}$ from $Q$ to the right endpoint
$(1 - A, 0, 0)$ of the scaled segment. -/
noncomputable def scaledDistRight (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)

/-- Definitional unfolding of `scaledDistRight`. -/
theorem scaledDistRight_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistRight A Q = √((-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) :=
  rfl

/-- Distance $R_2 = \sqrt{(1 + A + Q_0)^2 + Q_1^2 + Q_2^2}$ from $Q$ to the left endpoint
$(-1 - A, 0, 0)$ of the scaled segment. -/
noncomputable def scaledDistLeft (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)

/-- Definitional unfolding of `scaledDistLeft`. -/
theorem scaledDistLeft_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistLeft A Q = √((1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) :=
  rfl

/-- `scaledDistRight A Q` equals the Euclidean distance from $Q$ to `scaledRightEndpoint A`. -/
theorem scaledDistRight_eq_dist (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistRight A Q = dist Q (scaledRightEndpoint A) := by
  rw [scaledDistRight_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, scaledRightEndpoint_apply_zero, scaledRightEndpoint_apply_one,
    scaledRightEndpoint_apply_two, sub_zero, sq_abs]
  exact congrArg Real.sqrt (by ring)

/-- `scaledDistLeft A Q` equals the Euclidean distance from $Q$ to `scaledLeftEndpoint A`. -/
theorem scaledDistLeft_eq_dist (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistLeft A Q = dist Q (scaledLeftEndpoint A) := by
  rw [scaledDistLeft_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, scaledLeftEndpoint_apply_zero, scaledLeftEndpoint_apply_one,
    scaledLeftEndpoint_apply_two, sub_zero, sq_abs]
  exact congrArg Real.sqrt (by ring)

/-- `scaledDistRight A Q` is nonnegative for every $Q \in \mathbb{R}^3$. -/
theorem scaledDistRight_nonneg (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ scaledDistRight A Q :=
  Real.sqrt_nonneg _

/-- `scaledDistLeft A Q` is nonnegative for every $Q \in \mathbb{R}^3$. -/
theorem scaledDistLeft_nonneg (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ scaledDistLeft A Q :=
  Real.sqrt_nonneg _

/-- Squared formula for `scaledDistRight`. -/
theorem sq_scaledDistRight (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistRight A Q ^ 2 = (-1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Squared formula for `scaledDistLeft`. -/
theorem sq_scaledDistLeft (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistLeft A Q ^ 2 = (1 + A + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Off the scaled segment, the distance $R_1$ to the right endpoint is strictly positive. -/
theorem scaledDistRight_pos_of_notMem {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) : 0 < scaledDistRight A Q := by
  rw [scaledDistRight_eq_dist, dist_pos]
  rintro rfl
  exact hQ (scaledRightEndpoint_mem_scaledSegment A)

/-- Off the scaled segment, the distance $R_2$ to the left endpoint is strictly positive. -/
theorem scaledDistLeft_pos_of_notMem {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) : 0 < scaledDistLeft A Q := by
  rw [scaledDistLeft_eq_dist, dist_pos]
  rintro rfl
  exact hQ (scaledLeftEndpoint_mem_scaledSegment A)

/-- Auxiliary bipolar sum $s = R_1 + R_2$ of distances to the two endpoints of the scaled
segment. -/
noncomputable def scaledDistSum (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  scaledDistRight A Q + scaledDistLeft A Q

/-- Definitional unfolding of `scaledDistSum`. -/
theorem scaledDistSum_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistSum A Q = scaledDistRight A Q + scaledDistLeft A Q :=
  rfl

/-- Auxiliary bipolar difference $d = R_1 - R_2$ of distances to the two endpoints of the scaled
segment. -/
noncomputable def scaledDistDiff (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  scaledDistRight A Q - scaledDistLeft A Q

/-- Definitional unfolding of `scaledDistDiff`. -/
theorem scaledDistDiff_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistDiff A Q = scaledDistRight A Q - scaledDistLeft A Q :=
  rfl

/-- Algebraic identity $s^2 - d^2 = 4 R_1 R_2$ relating the bipolar sum and difference to the
product of endpoint distances. -/
theorem scaledDistSum_sq_sub_scaledDistDiff_sq (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2 =
      4 * scaledDistRight A Q * scaledDistLeft A Q := by
  rw [scaledDistSum_def, scaledDistDiff_def]
  ring

/-- Off the scaled segment, $s^2 - d^2$ is strictly positive. -/
theorem scaledDistSum_sq_sub_scaledDistDiff_sq_pos_of_notMem {A : ℝ}
    {Q : EuclideanSpace ℝ (Fin 3)} (hQ : Q ∉ scaledSegment A) :
    0 < scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2 := by
  rw [scaledDistSum_sq_sub_scaledDistDiff_sq]
  have h1 := scaledDistRight_pos_of_notMem hQ
  have h2 := scaledDistLeft_pos_of_notMem hQ
  positivity

/-- Algebraic identity $s \cdot d = R_1^2 - R_2^2 = -4 (A + Q_0)$. -/
theorem scaledDistSum_mul_scaledDistDiff (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistSum A Q * scaledDistDiff A Q = -4 * (A + Q 0) := by
  calc
    scaledDistSum A Q * scaledDistDiff A Q =
        scaledDistRight A Q ^ 2 - scaledDistLeft A Q ^ 2 := by
      rw [scaledDistSum_def, scaledDistDiff_def]; ring
    _ = -4 * (A + Q 0) := by
      rw [sq_scaledDistRight, sq_scaledDistLeft]; ring

end SegmentAndDistances

/-! ### 2. Bipolar Distance Bounds and Segment/Axis Characterizations -/

section BipolarBounds

/-- For every $Q \in \mathbb{R}^3$, the sum $s = R_1 + R_2$ satisfies $2 \le s$. -/
theorem two_le_scaledDistSum (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    2 ≤ scaledDistSum A Q := by
  rw [scaledDistSum_def, scaledDistRight_eq_dist, scaledDistLeft_eq_dist]
  calc
    (2 : ℝ) = dist (scaledRightEndpoint A) (scaledLeftEndpoint A) :=
      (dist_scaledRightEndpoint_scaledLeftEndpoint A).symm
    _ ≤ dist (scaledRightEndpoint A) Q + dist Q (scaledLeftEndpoint A) :=
      dist_triangle _ _ _
    _ = dist Q (scaledRightEndpoint A) + dist Q (scaledLeftEndpoint A) := by
      rw [dist_comm]

/-- For every $Q \in \mathbb{R}^3$, the difference $d = R_1 - R_2$ lies in $[-2, 2]$. -/
theorem scaledDistDiff_mem_Icc (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledDistDiff A Q ∈ Set.Icc (-2) 2 := by
  rw [Set.mem_Icc, ← abs_le, scaledDistDiff_def, scaledDistRight_eq_dist, scaledDistLeft_eq_dist]
  have htri := abs_dist_sub_le (scaledRightEndpoint A) (scaledLeftEndpoint A) Q
  rwa [dist_comm (scaledRightEndpoint A) Q, dist_comm (scaledLeftEndpoint A) Q,
    dist_scaledRightEndpoint_scaledLeftEndpoint] at htri

/-- The bipolar sum $s = R_1 + R_2$ equals $2$ if and only if $Q$ lies on the scaled segment. -/
theorem scaledDistSum_eq_two_iff_mem_scaledSegment {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)} :
    scaledDistSum A Q = 2 ↔ Q ∈ scaledSegment A := by
  constructor
  · intro hs
    have hprod := scaledDistSum_mul_scaledDistDiff A Q
    rw [hs] at hprod
    have hd : scaledDistDiff A Q = -2 * (A + Q 0) := by linarith
    have hR1 : scaledDistRight A Q = 1 - A - Q 0 := by
      linarith [scaledDistSum_def A Q, scaledDistDiff_def A Q]
    have hR2 : scaledDistLeft A Q = 1 + A + Q 0 := by
      linarith [scaledDistSum_def A Q, scaledDistDiff_def A Q]
    have h1_nonneg : 0 ≤ 1 - A - Q 0 := hR1 ▸ scaledDistRight_nonneg A Q
    have h2_nonneg : 0 ≤ 1 + A + Q 0 := hR2 ▸ scaledDistLeft_nonneg A Q
    have hsq := sq_scaledDistRight A Q
    rw [hR1] at hsq
    rw [mem_scaledSegment_iff, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩,
      by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)],
      by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)]⟩
  · rintro ⟨⟨hlo, hhi⟩, hQ1, hQ2⟩
    rw [scaledDistSum_def, scaledDistRight_def, scaledDistLeft_def, hQ1, hQ2,
      show (-1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 - A - Q 0) ^ 2 by ring,
      show (1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + A + Q 0) ^ 2 by ring,
      Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    ring

/-- For every point $Q$ outside the scaled segment, $2 < s$. -/
theorem two_lt_scaledDistSum_of_notMem {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) : 2 < scaledDistSum A Q :=
  lt_of_le_of_ne (two_le_scaledDistSum A Q) fun h ↦
    hQ (scaledDistSum_eq_two_iff_mem_scaledSegment.mp h.symm)

/-- Global characterization of $d = -2$: $R_1 - R_2 = -2$ holds if and only if $Q_1 = Q_2 = 0$ and
$1 - A \le Q_0$ (the ray from the right endpoint to $+\infty$, including the endpoint). -/
theorem scaledDistDiff_eq_neg_two_iff_global {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)} :
    scaledDistDiff A Q = -2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ 1 - A ≤ Q 0 := by
  constructor
  · intro hd
    have hprod := scaledDistSum_mul_scaledDistDiff A Q
    rw [hd] at hprod
    have hs : scaledDistSum A Q = 2 * (A + Q 0) := by linarith
    have hR1 : scaledDistRight A Q = A + Q 0 - 1 := by
      linarith [scaledDistSum_def A Q, scaledDistDiff_def A Q]
    have h1_nonneg : 0 ≤ A + Q 0 - 1 := hR1 ▸ scaledDistRight_nonneg A Q
    have hsq := sq_scaledDistRight A Q
    rw [hR1] at hsq
    exact ⟨by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)],
      by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)], by linarith⟩
  · rintro ⟨hQ1, hQ2, hQ0⟩
    rw [scaledDistDiff_def, scaledDistRight_def, scaledDistLeft_def, hQ1, hQ2,
      show (-1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (A + Q 0 - 1) ^ 2 by ring,
      show (1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 + A + Q 0) ^ 2 by ring,
      Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    ring

/-- Off the scaled segment, $d = -2$ holds if and only if $Q_1 = Q_2 = 0$ and $1 - A < Q_0$
(strictly to the right of the segment along the symmetry axis). -/
theorem scaledDistDiff_eq_neg_two_iff {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) :
    scaledDistDiff A Q = -2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ 1 - A < Q 0 := by
  rw [scaledDistDiff_eq_neg_two_iff_global]
  refine ⟨fun ⟨h1, h2, hle⟩ ↦ ⟨h1, h2, lt_of_le_of_ne hle fun heq ↦ hQ ?_⟩,
    fun ⟨h1, h2, hlt⟩ ↦ ⟨h1, h2, hlt.le⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

/-- Global characterization of $d = 2$: $R_1 - R_2 = 2$ holds if and only if $Q_1 = Q_2 = 0$ and
$Q_0 \le -1 - A$ (the ray from the left endpoint to $-\infty$, including the endpoint). -/
theorem scaledDistDiff_eq_two_iff_global {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)} :
    scaledDistDiff A Q = 2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ Q 0 ≤ -1 - A := by
  constructor
  · intro hd
    have hprod := scaledDistSum_mul_scaledDistDiff A Q
    rw [hd] at hprod
    have hs : scaledDistSum A Q = -2 * (A + Q 0) := by linarith
    have hR2 : scaledDistLeft A Q = -1 - A - Q 0 := by
      linarith [scaledDistSum_def A Q, scaledDistDiff_def A Q]
    have h2_nonneg : 0 ≤ -1 - A - Q 0 := hR2 ▸ scaledDistLeft_nonneg A Q
    have hsq := sq_scaledDistLeft A Q
    rw [hR2] at hsq
    exact ⟨by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)],
      by nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 2)], by linarith⟩
  · rintro ⟨hQ1, hQ2, hQ0⟩
    rw [scaledDistDiff_def, scaledDistRight_def, scaledDistLeft_def, hQ1, hQ2,
      show (-1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 - A - Q 0) ^ 2 by ring,
      show (1 + A + Q 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = (-1 - A - Q 0) ^ 2 by ring,
      Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
    ring

/-- Off the scaled segment, $d = 2$ holds if and only if $Q_1 = Q_2 = 0$ and $Q_0 < -1 - A$
(strictly to the left of the segment along the symmetry axis). -/
theorem scaledDistDiff_eq_two_iff {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) :
    scaledDistDiff A Q = 2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ Q 0 < -1 - A := by
  rw [scaledDistDiff_eq_two_iff_global]
  refine ⟨fun ⟨h1, h2, hle⟩ ↦ ⟨h1, h2, lt_of_le_of_ne hle fun heq ↦ hQ ?_⟩,
    fun ⟨h1, h2, hlt⟩ ↦ ⟨h1, h2, hlt.le⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩

/-- Combined geometric properties of the auxiliary bipolar variables $(s, d)$:
(i) $2 < s$ off the segment and $d \in [-2, 2]$ everywhere;
(ii) $s = 2$ if and only if $Q$ lies on the scaled segment;
(iii) off the segment, $d = -2$ if and only if $Q$ lies strictly to the right on the symmetry axis;
(iv) off the segment, $d = 2$ if and only if $Q$ lies strictly to the left on the symmetry axis. -/
theorem scaledDist_properties (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    (Q ∉ scaledSegment A → 2 < scaledDistSum A Q) ∧
      scaledDistDiff A Q ∈ Set.Icc (-2) 2 ∧
      (scaledDistSum A Q = 2 ↔ Q ∈ scaledSegment A) ∧
      (Q ∉ scaledSegment A →
        (scaledDistDiff A Q = -2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ 1 - A < Q 0)) ∧
      (Q ∉ scaledSegment A →
        (scaledDistDiff A Q = 2 ↔ Q 1 = 0 ∧ Q 2 = 0 ∧ Q 0 < -1 - A)) :=
  ⟨two_lt_scaledDistSum_of_notMem, scaledDistDiff_mem_Icc A Q,
    scaledDistSum_eq_two_iff_mem_scaledSegment,
    scaledDistDiff_eq_neg_two_iff, scaledDistDiff_eq_two_iff⟩

/-- Whenever $Q$ lies off the $\xi$-axis ($Q_1 \neq 0$ or $Q_2 \neq 0$), the bipolar difference
satisfies the strict inequality $d \in (-2, 2)$. -/
theorem scaledDistDiff_mem_Ioo_of_offAxis {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (h : Q 1 ≠ 0 ∨ Q 2 ≠ 0) : scaledDistDiff A Q ∈ Set.Ioo (-2) 2 := by
  obtain ⟨hlo, hhi⟩ := scaledDistDiff_mem_Icc A Q
  refine ⟨lt_of_le_of_ne hlo fun heq ↦ ?_, lt_of_le_of_ne hhi fun heq ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ := scaledDistDiff_eq_neg_two_iff_global.mp heq.symm
    exact h.elim (· h1) (· h2)
  · obtain ⟨h1, h2, _⟩ := scaledDistDiff_eq_two_iff_global.mp heq
    exact h.elim (· h1) (· h2)

end BipolarBounds

/-! ### 3. Cylindrical-to-Bipolar Coordinate Bijection -/

section CylindricalBijection

/-- Bipolar distance sum $s(r, x) = \sqrt{(A + x - 1)^2 + r^2} + \sqrt{(A + x + 1)^2 + r^2}$ in
meridional cylindrical coordinates $(r, x)$. -/
noncomputable def cylindricalDistSum (A r x : ℝ) : ℝ :=
  √((A + x - 1) ^ 2 + r ^ 2) + √((A + x + 1) ^ 2 + r ^ 2)

/-- Definitional unfolding of `cylindricalDistSum`. -/
theorem cylindricalDistSum_def (A r x : ℝ) :
    cylindricalDistSum A r x = √((A + x - 1) ^ 2 + r ^ 2) + √((A + x + 1) ^ 2 + r ^ 2) :=
  rfl

/-- Bipolar distance difference $d(r, x) = \sqrt{(A + x - 1)^2 + r^2} - \sqrt{(A + x + 1)^2 + r^2}$
in meridional cylindrical coordinates $(r, x)$. -/
noncomputable def cylindricalDistDiff (A r x : ℝ) : ℝ :=
  √((A + x - 1) ^ 2 + r ^ 2) - √((A + x + 1) ^ 2 + r ^ 2)

/-- Definitional unfolding of `cylindricalDistDiff`. -/
theorem cylindricalDistDiff_def (A r x : ℝ) :
    cylindricalDistDiff A r x = √((A + x - 1) ^ 2 + r ^ 2) - √((A + x + 1) ^ 2 + r ^ 2) :=
  rfl

/-- Cylindrical radius $r(s, d) = \frac{1}{4}\sqrt{(s^2 - 4)(4 - d^2)}$ recovered from bipolar
coordinates $(s, d)$. -/
noncomputable def radiusOfSD (s d : ℝ) : ℝ :=
  √((s ^ 2 - 4) * (4 - d ^ 2)) / 4

/-- Definitional unfolding of `radiusOfSD`. -/
theorem radiusOfSD_def (s d : ℝ) :
    radiusOfSD s d = √((s ^ 2 - 4) * (4 - d ^ 2)) / 4 :=
  rfl

/-- Axial coordinate $x(s, d) = -A - \frac{d s}{4}$ recovered from bipolar coordinates $(s, d)$. -/
noncomputable def axialOfSD (A s d : ℝ) : ℝ :=
  -A - d * s / 4

/-- Definitional unfolding of `axialOfSD`. -/
theorem axialOfSD_def (A s d : ℝ) :
    axialOfSD A s d = -A - d * s / 4 :=
  rfl

private lemma cylindrical_radicand_eq (c r θ x : ℝ) :
    (c + (!₂[x, r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      (!₂[x, r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (!₂[x, r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      (c + x) ^ 2 + r ^ 2 := by
  change (c + x) ^ 2 + (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = (c + x) ^ 2 + r ^ 2
  calc
    (c + x) ^ 2 + (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
        (c + x) ^ 2 + r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (c + x) ^ 2 + r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Compatibility between Cartesian and cylindrical bipolar sums on
$(x, r \cos\theta, r \sin\theta)$. -/
theorem scaledDistSum_cylindrical (A r θ x : ℝ) :
    scaledDistSum A !₂[x, r * Real.cos θ, r * Real.sin θ] = cylindricalDistSum A r x := by
  rw [scaledDistSum_def, scaledDistRight_def, scaledDistLeft_def, cylindricalDistSum_def,
    cylindrical_radicand_eq (-1 + A) r θ x, cylindrical_radicand_eq (1 + A) r θ x,
    show (-1 + A + x) ^ 2 = (A + x - 1) ^ 2 by ring,
    show (1 + A + x) ^ 2 = (A + x + 1) ^ 2 by ring]

/-- Compatibility between Cartesian and cylindrical bipolar differences on
$(x, r \cos\theta, r \sin\theta)$. -/
theorem scaledDistDiff_cylindrical (A r θ x : ℝ) :
    scaledDistDiff A !₂[x, r * Real.cos θ, r * Real.sin θ] = cylindricalDistDiff A r x := by
  rw [scaledDistDiff_def, scaledDistRight_def, scaledDistLeft_def, cylindricalDistDiff_def,
    cylindrical_radicand_eq (-1 + A) r θ x, cylindrical_radicand_eq (1 + A) r θ x,
    show (-1 + A + x) ^ 2 = (A + x - 1) ^ 2 by ring,
    show (1 + A + x) ^ 2 = (A + x + 1) ^ 2 by ring]

/-- For every $r \neq 0$, the cylindrical bipolar sum satisfies $2 < s(r, x)$. -/
theorem two_lt_cylindricalDistSum {A r x : ℝ} (hr : r ≠ 0) :
    2 < cylindricalDistSum A r x := by
  rw [← scaledDistSum_cylindrical A r 0 x]
  refine two_lt_scaledDistSum_of_notMem fun hmem ↦ hr ?_
  simpa using (hmem.2.1 : r * Real.cos 0 = 0)

/-- For every $0 < r$, the cylindrical bipolar sum satisfies $2 < s(r, x)$. -/
theorem two_lt_cylindricalDistSum_of_pos {A r x : ℝ} (hr : 0 < r) :
    2 < cylindricalDistSum A r x :=
  two_lt_cylindricalDistSum hr.ne'

/-- For every $r \neq 0$, the cylindrical bipolar difference lies strictly in $(-2, 2)$. -/
theorem cylindricalDistDiff_mem_Ioo {A r x : ℝ} (hr : r ≠ 0) :
    cylindricalDistDiff A r x ∈ Set.Ioo (-2) 2 := by
  rw [← scaledDistDiff_cylindrical A r 0 x]
  refine scaledDistDiff_mem_Ioo_of_offAxis (Or.inl ?_)
  change r * Real.cos 0 ≠ 0
  simpa using hr

/-- For every $0 < r$, the cylindrical bipolar difference lies strictly in $(-2, 2)$. -/
theorem cylindricalDistDiff_mem_Ioo_of_pos {A r x : ℝ} (hr : 0 < r) :
    cylindricalDistDiff A r x ∈ Set.Ioo (-2) 2 :=
  cylindricalDistDiff_mem_Ioo hr.ne'

/-- Algebraic identity $s(r, x)^2 - d(r, x)^2 = 4 \sqrt{(A+x-1)^2+r^2}\sqrt{(A+x+1)^2+r^2}$. -/
theorem cylindricalDistSum_sq_sub_cylindricalDistDiff_sq (A r x : ℝ) :
    cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2 =
      4 * √((A + x - 1) ^ 2 + r ^ 2) * √((A + x + 1) ^ 2 + r ^ 2) := by
  rw [cylindricalDistSum_def, cylindricalDistDiff_def]
  ring

/-- For every $r \neq 0$, $s(r, x)^2 - d(r, x)^2$ is strictly positive. -/
theorem cylindricalDistSum_sq_sub_cylindricalDistDiff_sq_pos {A r x : ℝ} (hr : r ≠ 0) :
    0 < cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2 := by
  rw [cylindricalDistSum_sq_sub_cylindricalDistDiff_sq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  positivity

/-- For $2 < s$ and $d \in (-2, 2)$, the cylindrical radius $r(s, d)$ is strictly positive. -/
theorem radiusOfSD_pos {s d : ℝ} (hs : 2 < s) (hd : d ∈ Set.Ioo (-2) 2) :
    0 < radiusOfSD s d := by
  rw [radiusOfSD_def]
  have hs2 : 0 < s ^ 2 - 4 := by nlinarith
  have hd2 : 0 < 4 - d ^ 2 := by nlinarith [hd.1, hd.2]
  positivity

/-- Recovering the axial coordinate $x$ from $(s(r, x), d(r, x))$ holds for all $A, r, x$. -/
@[simp, grind =]
theorem axialOfSD_cylindrical (A r x : ℝ) :
    axialOfSD A (cylindricalDistSum A r x) (cylindricalDistDiff A r x) = x := by
  rw [axialOfSD_def]
  have hprod : cylindricalDistDiff A r x * cylindricalDistSum A r x =
      ((A + x - 1) ^ 2 + r ^ 2) - ((A + x + 1) ^ 2 + r ^ 2) := by
    calc
      cylindricalDistDiff A r x * cylindricalDistSum A r x =
          √((A + x - 1) ^ 2 + r ^ 2) ^ 2 - √((A + x + 1) ^ 2 + r ^ 2) ^ 2 := by
        rw [cylindricalDistSum_def, cylindricalDistDiff_def]; ring
      _ = ((A + x - 1) ^ 2 + r ^ 2) - ((A + x + 1) ^ 2 + r ^ 2) := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith [show ((A + x - 1) ^ 2 + r ^ 2) - ((A + x + 1) ^ 2 + r ^ 2) = -4 * (A + x) by ring]

/-- Recovering the cylindrical radius $r \ge 0$ from $(s(r, x), d(r, x))$. -/
theorem radiusOfSD_cylindrical {A r x : ℝ} (hr : 0 ≤ r) :
    radiusOfSD (cylindricalDistSum A r x) (cylindricalDistDiff A r x) = r := by
  rw [radiusOfSD_def]
  set R₁ := √((A + x - 1) ^ 2 + r ^ 2)
  set R₂ := √((A + x + 1) ^ 2 + r ^ 2)
  have hR₁_sq : R₁ ^ 2 = (A + x - 1) ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hR₂_sq : R₂ ^ 2 = (A + x + 1) ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : ((R₁ + R₂) ^ 2 - 4) * (4 - (R₁ - R₂) ^ 2) = (4 * r) ^ 2 := by
    have h1 : ((R₁ + R₂) ^ 2 - 4) * (4 - (R₁ - R₂) ^ 2) =
        8 * (R₁ ^ 2 + R₂ ^ 2) - (R₁ ^ 2 - R₂ ^ 2) ^ 2 - 16 := by ring
    rw [h1, hR₁_sq, hR₂_sq]
    ring
  change √(((R₁ + R₂) ^ 2 - 4) * (4 - (R₁ - R₂) ^ 2)) / 4 = r
  rw [hprod, Real.sqrt_sq (by positivity)]
  ring

private lemma sqrt_of_sd_pair (A : ℝ) {s d : ℝ} (hs : 2 < s) (hd₁ : -2 < d) (hd₂ : d < 2) :
    √((A + axialOfSD A s d - 1) ^ 2 + radiusOfSD s d ^ 2) = (s + d) / 2 ∧
      √((A + axialOfSD A s d + 1) ^ 2 + radiusOfSD s d ^ 2) = (s - d) / 2 := by
  rw [radiusOfSD_def, axialOfSD_def]
  have hrad_nonneg : 0 ≤ (s ^ 2 - 4) * (4 - d ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hsq_rad : (√((s ^ 2 - 4) * (4 - d ^ 2)) / 4) ^ 2 =
      (s ^ 2 - 4) * (4 - d ^ 2) / 16 := by
    rw [div_pow, Real.sq_sqrt hrad_nonneg]
    norm_num
  constructor
  · rw [show (A + (-A - d * s / 4) - 1) ^ 2 + (√((s ^ 2 - 4) * (4 - d ^ 2)) / 4) ^ 2 =
        ((s + d) / 2) ^ 2 by rw [hsq_rad]; ring,
      Real.sqrt_sq (by linarith)]
  · rw [show (A + (-A - d * s / 4) + 1) ^ 2 + (√((s ^ 2 - 4) * (4 - d ^ 2)) / 4) ^ 2 =
        ((s - d) / 2) ^ 2 by rw [hsq_rad]; ring,
      Real.sqrt_sq (by linarith)]

/-- Recovering the bipolar sum $s$ from $(r(s, d), x(s, d))$ for $2 < s$ and $-2 < d < 2$. -/
theorem cylindricalDistSum_of_sd {A s d : ℝ} (hs : 2 < s) (hd₁ : -2 < d) (hd₂ : d < 2) :
    cylindricalDistSum A (radiusOfSD s d) (axialOfSD A s d) = s := by
  obtain ⟨h1, h2⟩ := sqrt_of_sd_pair A hs hd₁ hd₂
  rw [cylindricalDistSum_def, h1, h2]
  ring

/-- Recovering the bipolar difference $d$ from $(r(s, d), x(s, d))$ for $2 < s$ and
$-2 < d < 2$. -/
theorem cylindricalDistDiff_of_sd {A s d : ℝ} (hs : 2 < s) (hd₁ : -2 < d) (hd₂ : d < 2) :
    cylindricalDistDiff A (radiusOfSD s d) (axialOfSD A s d) = d := by
  obtain ⟨h1, h2⟩ := sqrt_of_sd_pair A hs hd₁ hd₂
  rw [cylindricalDistDiff_def, h1, h2]
  ring

/-- Exact bijection between off-axis meridional cylindrical coordinates
$\{(r, x) \in \mathbb{R}^2 : 0 < r\}$ and bipolar coordinates
$\{(s, d) \in \mathbb{R}^2 : 2 < s \text{ and } d \in (-2, 2)\}$. -/
noncomputable def bipolarCylindricalEquiv (A : ℝ) :
    {p : ℝ × ℝ // 0 < p.1} ≃ {sd : ℝ × ℝ // 2 < sd.1 ∧ sd.2 ∈ Set.Ioo (-2) 2} where
  toFun p :=
    ⟨(cylindricalDistSum A p.1.1 p.1.2, cylindricalDistDiff A p.1.1 p.1.2),
      ⟨two_lt_cylindricalDistSum p.2.ne', cylindricalDistDiff_mem_Ioo p.2.ne'⟩⟩
  invFun sd :=
    ⟨(radiusOfSD sd.1.1 sd.1.2, axialOfSD A sd.1.1 sd.1.2),
      radiusOfSD_pos sd.2.1 sd.2.2⟩
  left_inv p := by
    ext
    · exact radiusOfSD_cylindrical p.2.le
    · exact axialOfSD_cylindrical A p.1.1 p.1.2
  right_inv sd := by
    ext
    · exact cylindricalDistSum_of_sd sd.2.1 sd.2.2.1 sd.2.2.2
    · exact cylindricalDistDiff_of_sd sd.2.1 sd.2.2.1 sd.2.2.2

@[simp, grind =]
theorem bipolarCylindricalEquiv_apply (A : ℝ) (p : {p : ℝ × ℝ // 0 < p.1}) :
    (bipolarCylindricalEquiv A p : ℝ × ℝ) =
      (cylindricalDistSum A p.1.1 p.1.2, cylindricalDistDiff A p.1.1 p.1.2) :=
  rfl

@[simp, grind =]
theorem bipolarCylindricalEquiv_symm_apply (A : ℝ)
    (sd : {sd : ℝ × ℝ // 2 < sd.1 ∧ sd.2 ∈ Set.Ioo (-2) 2}) :
    ((bipolarCylindricalEquiv A).symm sd : ℝ × ℝ) =
      (radiusOfSD sd.1.1 sd.1.2, axialOfSD A sd.1.1 sd.1.2) :=
  rfl

end CylindricalBijection

/-! ### 4. Scaled Potential, Smoothness, Exact Gradient, and Logarithmic Bounds -/

section PotentialAndGradient

/-- Closed-form potential formula $3 A d - \frac{1}{4}(3 A d s + 4)\ln\frac{s + 2}{s - 2}$ in terms
of bipolar coordinates $(s, d)$ and linear density parameter $A$. -/
noncomputable def bipolarPotentialFormula (A s d : ℝ) : ℝ :=
  3 * A * d - (1 / 4) * (3 * A * d * s + 4) * Real.log ((s + 2) / (s - 2))

/-- Definitional unfolding of `bipolarPotentialFormula`. -/
theorem bipolarPotentialFormula_def (A s d : ℝ) :
    bipolarPotentialFormula A s d =
      3 * A * d - (1 / 4) * (3 * A * d * s + 4) * Real.log ((s + 2) / (s - 2)) :=
  rfl

/-- Scaled gravitational potential $U(Q; A)$ of the non-homogeneous straight segment on
$\mathbb{R}^3$. -/
noncomputable def scaledSegmentPotential (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bipolarPotentialFormula A (scaledDistSum A Q) (scaledDistDiff A Q)

/-- Definitional unfolding of `scaledSegmentPotential`. -/
theorem scaledSegmentPotential_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotential A Q =
      bipolarPotentialFormula A (scaledDistSum A Q) (scaledDistDiff A Q) :=
  rfl

/-- Scaled gravitational potential expressed in meridional cylindrical coordinates $(r, x)$. -/
noncomputable def cylindricalPotential (A r x : ℝ) : ℝ :=
  bipolarPotentialFormula A (cylindricalDistSum A r x) (cylindricalDistDiff A r x)

/-- Definitional unfolding of `cylindricalPotential`. -/
theorem cylindricalPotential_def (A r x : ℝ) :
    cylindricalPotential A r x =
      bipolarPotentialFormula A (cylindricalDistSum A r x) (cylindricalDistDiff A r x) :=
  rfl

/-- Rotational invariance of the scaled potential in cylindrical coordinates:
$U(x, r \cos\theta, r \sin\theta; A)$ is independent of $\theta$ and equals
`cylindricalPotential A r x`. -/
theorem scaledSegmentPotential_cylindrical (A r θ x : ℝ) :
    scaledSegmentPotential A !₂[x, r * Real.cos θ, r * Real.sin θ] =
      cylindricalPotential A r x := by
  rw [scaledSegmentPotential_def, cylindricalPotential_def,
    scaledDistSum_cylindrical, scaledDistDiff_cylindrical]

private lemma contDiffAt_shiftedNorm (c : ℝ) {Q : EuclideanSpace ℝ (Fin 3)}
    (hpos : (c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞
      (fun P : EuclideanSpace ℝ (Fin 3) ↦ √((c + P 0) ^ 2 + P 1 ^ 2 + P 2 ^ 2)) Q := by
  have h0 : ContDiffAt ℝ ∞ (fun P : EuclideanSpace ℝ (Fin 3) ↦ P 0) Q := contDiffAt_piLp_apply 2
  have h1 : ContDiffAt ℝ ∞ (fun P : EuclideanSpace ℝ (Fin 3) ↦ P 1) Q := contDiffAt_piLp_apply 2
  have h2 : ContDiffAt ℝ ∞ (fun P : EuclideanSpace ℝ (Fin 3) ↦ P 2) Q := contDiffAt_piLp_apply 2
  exact ((((contDiffAt_const.add h0).pow 2).add (h1.pow 2)).add (h2.pow 2)).sqrt hpos

private lemma contDiffAt_bipolarPotentialFormula_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ} {s d : E → ℝ} {x : E}
    (hs : ContDiffAt ℝ ∞ s x) (hd : ContDiffAt ℝ ∞ d x) (hs_gt : 2 < s x) :
    ContDiffAt ℝ ∞ (fun y ↦ bipolarPotentialFormula A (s y) (d y)) x := by
  have hsub_ne : s x - 2 ≠ 0 := by linarith
  have hdiv : ContDiffAt ℝ ∞ (fun y ↦ (s y + 2) / (s y - 2)) x :=
    (hs.add contDiffAt_const).div (hs.sub contDiffAt_const) hsub_ne
  have hlog : ContDiffAt ℝ ∞ (fun y ↦ Real.log ((s y + 2) / (s y - 2))) x :=
    hdiv.log (div_ne_zero (by linarith) hsub_ne)
  exact (contDiffAt_const.mul hd).sub
    ((contDiffAt_const.mul (((contDiffAt_const.mul hd).mul hs).add contDiffAt_const)).mul hlog)

/-- Smoothness ($C^\infty$) of the scaled segment potential $U(\cdot; A)$ at every point outside
the scaled segment. -/
theorem contDiffAt_scaledSegmentPotential {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) :
    ContDiffAt ℝ ∞ (scaledSegmentPotential A) Q := by
  have hR1 : ContDiffAt ℝ ∞ (scaledDistRight A) Q :=
    contDiffAt_shiftedNorm (-1 + A) <| by
      rw [← sq_scaledDistRight]; exact pow_ne_zero 2 (scaledDistRight_pos_of_notMem hQ).ne'
  have hR2 : ContDiffAt ℝ ∞ (scaledDistLeft A) Q :=
    contDiffAt_shiftedNorm (1 + A) <| by
      rw [← sq_scaledDistLeft]; exact pow_ne_zero 2 (scaledDistLeft_pos_of_notMem hQ).ne'
  exact contDiffAt_bipolarPotentialFormula_comp (hR1.add hR2) (hR1.sub hR2)
    (two_lt_scaledDistSum_of_notMem hQ)

/-- Smoothness ($C^\infty$) of the meridional cylindrical potential $(r, x) \mapsto U(r, x; A)$ at
every off-axis point $p = (r, x)$ with $r \neq 0$. -/
theorem contDiffAt_cylindricalPotential {A : ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ cylindricalPotential A q.1 q.2) p := by
  have hr2_pos : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp
  have hR1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ √((A + q.2 - 1) ^ 2 + q.1 ^ 2)) p :=
    ((((contDiffAt_const.add contDiffAt_snd).sub contDiffAt_const).pow 2).add
      (contDiffAt_fst.pow 2)).sqrt (by positivity)
  have hR2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ √((A + q.2 + 1) ^ 2 + q.1 ^ 2)) p :=
    ((((contDiffAt_const.add contDiffAt_snd).add contDiffAt_const).pow 2).add
      (contDiffAt_fst.pow 2)).sqrt (by positivity)
  exact contDiffAt_bipolarPotentialFormula_comp (hR1.add hR2) (hR1.sub hR2)
    (two_lt_cylindricalDistSum hp)

/-- Exact Euclidean gradient vector $\nabla_Q U(Q; A)$ of the scaled segment potential in
$\mathbb{R}^3$. -/
noncomputable def scaledSegmentPotentialGrad (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := scaledDistSum A Q
  let d := scaledDistDiff A Q
  !₂[-4 * (d + 3 * A * s) / (s ^ 2 - d ^ 2) + 3 * A * Real.log ((s + 2) / (s - 2)),
    16 * Q 1 * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2)),
    16 * Q 2 * (3 * A * d + s) / ((s ^ 2 - 4) * (s ^ 2 - d ^ 2))]

/-- Definitional unfolding of `scaledSegmentPotentialGrad`. -/
theorem scaledSegmentPotentialGrad_def (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotentialGrad A Q =
      !₂[-4 * (scaledDistDiff A Q + 3 * A * scaledDistSum A Q) /
          (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2) +
          3 * A * Real.log ((scaledDistSum A Q + 2) / (scaledDistSum A Q - 2)),
        16 * Q 1 * (3 * A * scaledDistDiff A Q + scaledDistSum A Q) /
          ((scaledDistSum A Q ^ 2 - 4) * (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2)),
        16 * Q 2 * (3 * A * scaledDistDiff A Q + scaledDistSum A Q) /
          ((scaledDistSum A Q ^ 2 - 4) * (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2))] :=
  rfl

@[simp, grind =]
theorem scaledSegmentPotentialGrad_apply_zero (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotentialGrad A Q 0 =
      -4 * (scaledDistDiff A Q + 3 * A * scaledDistSum A Q) /
        (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2) +
        3 * A * Real.log ((scaledDistSum A Q + 2) / (scaledDistSum A Q - 2)) :=
  rfl

@[simp, grind =]
theorem scaledSegmentPotentialGrad_apply_one (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotentialGrad A Q 1 =
      16 * Q 1 * (3 * A * scaledDistDiff A Q + scaledDistSum A Q) /
        ((scaledDistSum A Q ^ 2 - 4) * (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2)) :=
  rfl

@[simp, grind =]
theorem scaledSegmentPotentialGrad_apply_two (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)) :
    scaledSegmentPotentialGrad A Q 2 =
      16 * Q 2 * (3 * A * scaledDistDiff A Q + scaledDistSum A Q) /
        ((scaledDistSum A Q ^ 2 - 4) * (scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2)) :=
  rfl

private lemma hasDerivAt_log_bipolar_ratio {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t ↦ Real.log ((t + 2) / (t - 2))) (-4 / (s ^ 2 - 4)) s := by
  have hsub_ne : s - 2 ≠ 0 := by linarith
  have hdiv : HasDerivAt (fun t ↦ (t + 2) / (t - 2))
      ((1 * (s - 2) - (s + 2) * 1) / (s - 2) ^ 2) s :=
    ((hasDerivAt_id s).add_const 2).div ((hasDerivAt_id s).sub_const 2) hsub_ne
  convert hdiv.log (div_ne_zero (by linarith) hsub_ne) using 1
  have hs2 : s ^ 2 - 4 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma hasFDerivAt_bipolarPotentialFormula_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ} {s d : E → ℝ} {s' d' : E →L[ℝ] ℝ} {x : E}
    (hs : HasFDerivAt s s' x) (hd : HasFDerivAt d d' x) (hs_gt : 2 < s x) :
    HasFDerivAt (fun y ↦ bipolarPotentialFormula A (s y) (d y))
      (((3 * A * d x * s x + 4) / (s x ^ 2 - 4) -
          (3 * A * d x / 4) * Real.log ((s x + 2) / (s x - 2))) • s' +
        (3 * A - (3 * A * s x / 4) * Real.log ((s x + 2) / (s x - 2))) • d') x := by
  have hlog : HasFDerivAt (fun y ↦ Real.log ((s y + 2) / (s y - 2)))
      ((-4 / (s x ^ 2 - 4)) • s') x :=
    (hasDerivAt_log_bipolar_ratio hs_gt).comp_hasFDerivAt x hs
  have hlin : HasFDerivAt (fun y ↦ 3 * A * d y) ((3 * A) • d') x :=
    hd.const_mul (3 * A)
  have hpoly : HasFDerivAt (fun y ↦ (1 / 4) * (3 * A * (d y * s y) + 4))
      (((3 * A * d x / 4) • s') + ((3 * A * s x / 4) • d')) x := by
    refine ((((hd.fun_mul hs).const_mul (3 * A)).add_const 4).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfun : (fun y ↦ bipolarPotentialFormula A (s y) (d y)) =
      (fun y ↦ 3 * A * d y -
        (1 / 4) * (3 * A * (d y * s y) + 4) * Real.log ((s y + 2) / (s y - 2))) := by
    ext y; rw [bipolarPotentialFormula_def]; ring
  rw [hfun]
  refine (hlin.sub (hpoly.fun_mul hlog)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hs2 : s x ^ 2 - 4 ≠ 0 := by nlinarith
  set L := Real.log ((s x + 2) / (s x - 2))
  field_simp
  ring

private lemma hasFDerivAt_shiftedNorm (c : ℝ) {Q : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < √((c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)) :
    HasFDerivAt (fun P : EuclideanSpace ℝ (Fin 3) ↦ √((c + P 0) ^ 2 + P 1 ^ 2 + P 2 ^ 2))
      ((√((c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2))⁻¹ •
        ((c + Q 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
          Q 1 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 +
          Q 2 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2)) Q := by
  have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 Q 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 Q 1
  have hp2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 Q 2
  have hrad : HasFDerivAt
      (fun P : EuclideanSpace ℝ (Fin 3) ↦ (c + P 0) ^ 2 + P 1 ^ 2 + P 2 ^ 2)
      ((2 * (c + Q 0)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * Q 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 +
        (2 * Q 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) Q := by
    refine ((((hp0.const_add c).pow 2).add (hp1.pow 2)).add (hp2.pow 2)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hpos : (c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 ≠ 0 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2)]
    exact pow_ne_zero 2 hR.ne'
  refine (hrad.sqrt hpos).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  have hR_ne : √((c + Q 0) ^ 2 + Q 1 ^ 2 + Q 2 ^ 2) ≠ 0 := hR.ne'
  field_simp

/-- Exact Fréchet derivative of the scaled segment potential $U(\cdot; A)$ at every point $Q$
outside the scaled segment, represented via the inner product with
`scaledSegmentPotentialGrad A Q`. -/
theorem hasFDerivAt_scaledSegmentPotential {A : ℝ} {Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∉ scaledSegment A) :
    HasFDerivAt (scaledSegmentPotential A) (innerSL ℝ (scaledSegmentPotentialGrad A Q)) Q := by
  have hR₁_pos := scaledDistRight_pos_of_notMem hQ
  have hR₂_pos := scaledDistLeft_pos_of_notMem hQ
  have hR1 : HasFDerivAt (scaledDistRight A) _ Q := hasFDerivAt_shiftedNorm (-1 + A) hR₁_pos
  have hR2 : HasFDerivAt (scaledDistLeft A) _ Q := hasFDerivAt_shiftedNorm (1 + A) hR₂_pos
  have hs : HasFDerivAt (scaledDistSum A) _ Q := hR1.fun_add hR2
  have hd : HasFDerivAt (scaledDistDiff A) _ Q := hR1.fun_sub hR2
  have hs_gt := two_lt_scaledDistSum_of_notMem hQ
  refine (hasFDerivAt_bipolarPotentialFormula_comp (A := A) hs hd hs_gt).congr_fderiv ?_
  ext v
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial,
    scaledSegmentPotentialGrad_apply_zero, scaledSegmentPotentialGrad_apply_one,
    scaledSegmentPotentialGrad_apply_two, add_apply, sub_apply, smul_apply, smul_eq_mul,
    PiLp.proj_apply]
  rw [← scaledDistRight_def A Q, ← scaledDistLeft_def A Q]
  set R₁ := scaledDistRight A Q
  set R₂ := scaledDistLeft A Q
  set L := Real.log ((scaledDistSum A Q + 2) / (scaledDistSum A Q - 2))
  have hR₁_ne : R₁ ≠ 0 := hR₁_pos.ne'
  have hR₂_ne : R₂ ≠ 0 := hR₂_pos.ne'
  have hs_def : scaledDistSum A Q = R₁ + R₂ := rfl
  have hd_def : scaledDistDiff A Q = R₁ - R₂ := rfl
  have hs2_ne : (R₁ + R₂) ^ 2 - 4 ≠ 0 := by nlinarith [hs_gt]
  have hsd_eq : scaledDistSum A Q ^ 2 - scaledDistDiff A Q ^ 2 = 4 * R₁ * R₂ :=
    scaledDistSum_sq_sub_scaledDistDiff_sq A Q
  have h4R_ne : 4 * R₁ * R₂ ≠ 0 := by positivity
  have hQ0 : Q 0 = -A - (R₁ + R₂) * (R₁ - R₂) / 4 := by
    have hmul := scaledDistSum_mul_scaledDistDiff A Q
    rw [hs_def, hd_def] at hmul
    linarith
  rw [hsd_eq, hs_def, hd_def, hQ0]
  field_simp
  ring

/-- **Counterexample** (Section 3, eqs. (10) and (12), lines 269 and 296;
Section 4, eq. (13), line 318):
The printed axial force formula
$4(4 d + 12 A s)/(s^2 - d^2) - 3 A \ln((s + 2)/(s - 2))$ has a spurious factor of $4$ in the
first numerator term and disagrees with the true axial force $(-\nabla_Q U(Q; A))_0$ at
$A = 0$ and $Q = (2, 0, 0) \notin \mathcal{S}$, where the printed expression equals $-8/3$ while
$(-\nabla_Q U(Q; 0))_0 = -2/3$. -/
theorem exists_paperAxialForce_ne_negGrad :
    ∃ (A : ℝ) (Q : EuclideanSpace ℝ (Fin 3)),
      A ∈ Set.Icc (0 : ℝ) (1 / 3) ∧
      Q ∉ scaledSegment A ∧
      let s := scaledDistSum A Q
      let d := scaledDistDiff A Q
      4 * (4 * d + 12 * A * s) / (s ^ 2 - d ^ 2) - 3 * A * Real.log ((s + 2) / (s - 2)) ≠
        (-scaledSegmentPotentialGrad A Q) 0 := by
  refine ⟨0, !₂[2, 0, 0], ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · intro hmem
    rw [mem_scaledSegment_iff] at hmem
    norm_num at hmem
  · dsimp only
    have hR₁ : scaledDistRight 0 !₂[2, 0, 0] = 1 := by
      rw [scaledDistRight_def]
      norm_num
    have hR₂ : scaledDistLeft 0 !₂[2, 0, 0] = 3 := by
      rw [scaledDistLeft_def]
      norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs : scaledDistSum 0 !₂[2, 0, 0] = 4 := by
      rw [scaledDistSum_def, hR₁, hR₂]; norm_num
    have hd : scaledDistDiff 0 !₂[2, 0, 0] = -2 := by
      rw [scaledDistDiff_def, hR₁, hR₂]; norm_num
    rw [PiLp.neg_apply, scaledSegmentPotentialGrad_apply_zero, hs, hd]
    norm_num

/-- Exact partial derivative of the cylindrical potential with respect to the cylindrical radius $r$
for $r \neq 0$. -/
theorem hasDerivAt_cylindricalPotential_r {A r x : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ cylindricalPotential A ρ x)
      (16 * r * (3 * A * cylindricalDistDiff A r x + cylindricalDistSum A r x) /
        ((cylindricalDistSum A r x ^ 2 - 4) *
          (cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2))) r := by
  have hQ_notMem : (!₂[x, r, 0] : EuclideanSpace ℝ (Fin 3)) ∉ scaledSegment A := fun hmem ↦
    hr hmem.2.1
  have hemb : HasDerivAt (fun ρ : ℝ ↦ (!₂[x, ρ, 0] : EuclideanSpace ℝ (Fin 3))) !₂[0, 1, 0] r := by
    have hpi : HasDerivAt (fun ρ : ℝ ↦ (![x, ρ, 0] : Fin 3 → ℝ)) ![0, 1, 0] r := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hasDerivAt_const r x
      · exact hasDerivAt_id r
      · exact hasDerivAt_const r (0 : ℝ)
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![x, r, 0]).comp_hasDerivAt r hpi
  have hcomp := (hasFDerivAt_scaledSegmentPotential (A := A) hQ_notMem).comp_hasDerivAt r hemb
  have hfun : (fun ρ ↦ cylindricalPotential A ρ x) =
      (scaledSegmentPotential A ∘ fun ρ ↦ !₂[x, ρ, 0]) := by
    ext ρ; simpa [Function.comp_apply] using (scaledSegmentPotential_cylindrical A ρ 0 x).symm
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hs_eq : scaledDistSum A !₂[x, r, 0] = cylindricalDistSum A r x := by
    simpa using scaledDistSum_cylindrical A r 0 x
  have hd_eq : scaledDistDiff A !₂[x, r, 0] = cylindricalDistDiff A r x := by
    simpa using scaledDistDiff_cylindrical A r 0 x
  simp only [RCLike.inner_apply, conj_trivial,
    scaledSegmentPotentialGrad_apply_zero, scaledSegmentPotentialGrad_apply_one,
    scaledSegmentPotentialGrad_apply_two, hs_eq, hd_eq]
  change (0 : ℝ) * _ + 1 * (16 * r * (3 * A * cylindricalDistDiff A r x +
      cylindricalDistSum A r x) / ((cylindricalDistSum A r x ^ 2 - 4) *
      (cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2))) + 0 * _ = _
  ring

/-- Exact partial derivative of the cylindrical potential with respect to the axial coordinate $x$
for $r \neq 0$. -/
theorem hasDerivAt_cylindricalPotential_x {A r x : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ξ ↦ cylindricalPotential A r ξ)
      (-4 * (cylindricalDistDiff A r x + 3 * A * cylindricalDistSum A r x) /
        (cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2) +
        3 * A * Real.log ((cylindricalDistSum A r x + 2) / (cylindricalDistSum A r x - 2))) x := by
  have hQ_notMem : (!₂[x, r, 0] : EuclideanSpace ℝ (Fin 3)) ∉ scaledSegment A := fun hmem ↦
    hr hmem.2.1
  have hemb : HasDerivAt (fun ξ : ℝ ↦ (!₂[ξ, r, 0] : EuclideanSpace ℝ (Fin 3))) !₂[1, 0, 0] x := by
    have hpi : HasDerivAt (fun ξ : ℝ ↦ (![ξ, r, 0] : Fin 3 → ℝ)) ![1, 0, 0] x := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hasDerivAt_id x
      · exact hasDerivAt_const x r
      · exact hasDerivAt_const x (0 : ℝ)
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![x, r, 0]).comp_hasDerivAt x hpi
  have hcomp := (hasFDerivAt_scaledSegmentPotential (A := A) hQ_notMem).comp_hasDerivAt x hemb
  have hfun : (fun ξ ↦ cylindricalPotential A r ξ) =
      (scaledSegmentPotential A ∘ fun ξ ↦ !₂[ξ, r, 0]) := by
    ext ξ; simpa [Function.comp_apply] using (scaledSegmentPotential_cylindrical A r 0 ξ).symm
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
  have hs_eq : scaledDistSum A !₂[x, r, 0] = cylindricalDistSum A r x := by
    simpa using scaledDistSum_cylindrical A r 0 x
  have hd_eq : scaledDistDiff A !₂[x, r, 0] = cylindricalDistDiff A r x := by
    simpa using scaledDistDiff_cylindrical A r 0 x
  simp only [RCLike.inner_apply, conj_trivial,
    scaledSegmentPotentialGrad_apply_zero, scaledSegmentPotentialGrad_apply_one,
    scaledSegmentPotentialGrad_apply_two, hs_eq, hd_eq]
  change (1 : ℝ) * (-4 * (cylindricalDistDiff A r x + 3 * A * cylindricalDistSum A r x) /
      (cylindricalDistSum A r x ^ 2 - cylindricalDistDiff A r x ^ 2) +
      3 * A * Real.log ((cylindricalDistSum A r x + 2) / (cylindricalDistSum A r x - 2))) +
      0 * _ + 0 * _ = _
  ring

/-- Sharp lower bound $4 < s \ln\frac{s + 2}{s - 2}$ for every $2 < s$. -/
theorem four_lt_mul_log_div_of_two_lt {s : ℝ} (hs : 2 < s) :
    4 < s * Real.log ((s + 2) / (s - 2)) := by
  have hs_pos : 0 < s := by linarith
  have hsub_pos : 0 < s - 2 := by linarith
  set x : ℝ := 2 / s
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hs_pos).mpr hs
  have hx_pos : 0 < x := by positivity
  have hsum := Real.sum_range_le_log_div hx0 hx1 2
  have hrat : (1 + x) / (1 - x) = (s + 2) / (s - 2) := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hsub_ne : s - 2 ≠ 0 := hsub_pos.ne'
    have h1x_ne : 1 - x ≠ 0 := by linarith
    dsimp [x]; field_simp
  rw [Finset.sum_range_succ, Finset.sum_range_one, hrat] at hsum
  have hcube_pos : 0 < x ^ 3 := pow_pos hx_pos 3
  have hstrict : x < 1 / 2 * Real.log ((s + 2) / (s - 2)) := by norm_num at hsum; linarith
  have hmul := mul_lt_mul_of_pos_left hstrict (show (0 : ℝ) < 2 * s by positivity)
  have h2sx : 2 * s * x = 4 := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    dsimp [x]; field_simp; ring
  linarith

/-- Sharp two-sided bound $0 < 4 s - (s^2 - 4) \ln\frac{s + 2}{s - 2} < 8$ for every $2 < s$. -/
theorem four_mul_sub_sq_sub_four_mul_log_mem_Ioo {s : ℝ} (hs : 2 < s) :
    4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2)) ∈ Set.Ioo 0 8 := by
  have hs_pos : 0 < s := by linarith
  have hsub_pos : 0 < s - 2 := by linarith
  have hs2_pos : 0 < s ^ 2 - 4 := by nlinarith
  set x : ℝ := 2 / s
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hs_pos).mpr hs
  have hx_pos : 0 < x := by positivity
  have hrat : (1 + x) / (1 - x) = (s + 2) / (s - 2) := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hsub_ne : s - 2 ≠ 0 := hsub_pos.ne'
    have h1x_ne : 1 - x ≠ 0 := by linarith
    dsimp [x]; field_simp
  constructor
  · have hub := Real.log_div_le_sum_range_add hx0 hx1 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hrat] at hub
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    have hub' : 1 / 2 * Real.log ((s + 2) / (s - 2)) ≤
        x + x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2) := by norm_num at hub; exact hub
    have hstrict : x + x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2) < x / (1 - x ^ 2) := by
      have hdiff : x / (1 - x ^ 2) - (x + x ^ 3 / 3 + x ^ 5 / (1 - x ^ 2)) =
          2 * x ^ 3 * (1 - x ^ 2) / (3 * (1 - x ^ 2)) := by field_simp [h1x2.ne']; ring
      have hpos_rhs : 0 < 2 * x ^ 3 * (1 - x ^ 2) / (3 * (1 - x ^ 2)) := by positivity
      linarith
    have hlt := lt_of_le_of_lt hub' hstrict
    have hxr : x / (1 - x ^ 2) = 2 * s / (s ^ 2 - 4) := by
      rw [div_eq_div_iff h1x2.ne' hs2_pos.ne']
      have hs_ne : s ≠ 0 := hs_pos.ne'
      dsimp [x]; field_simp; ring
    rw [hxr, lt_div_iff₀ hs2_pos] at hlt
    linarith
  · have hlb := four_lt_mul_log_div_of_two_lt hs
    have hlog_pos : 0 < Real.log ((s + 2) / (s - 2)) :=
      Real.log_pos ((one_lt_div hsub_pos).mpr (by linarith))
    nlinarith [hlb, hlog_pos]

/-- For every density parameter $A \in [-1/3, 1/3]$ and every point $Q$ outside the scaled segment,
the gradient $\nabla_Q U(Q; A)$ never vanishes (so the fixed-segment system has no equilibria). -/
theorem scaledSegmentPotentialGrad_ne_zero {A : ℝ} (hA : A ∈ Set.Icc (-(1 / 3)) (1 / 3))
    {Q : EuclideanSpace ℝ (Fin 3)} (hQ : Q ∉ scaledSegment A) :
    scaledSegmentPotentialGrad A Q ≠ 0 := by
  intro hzero
  have h0 : scaledSegmentPotentialGrad A Q 0 = 0 := by rw [hzero]; rfl
  have h1 : scaledSegmentPotentialGrad A Q 1 = 0 := by rw [hzero]; rfl
  have h2 : scaledSegmentPotentialGrad A Q 2 = 0 := by rw [hzero]; rfl
  rw [scaledSegmentPotentialGrad_apply_zero] at h0
  rw [scaledSegmentPotentialGrad_apply_one] at h1
  rw [scaledSegmentPotentialGrad_apply_two] at h2
  set s := scaledDistSum A Q
  set d := scaledDistDiff A Q
  have hs_gt : 2 < s := two_lt_scaledDistSum_of_notMem hQ
  have hd_mem : d ∈ Set.Icc (-2) 2 := scaledDistDiff_mem_Icc A Q
  have hs2_pos : 0 < s ^ 2 - 4 := by nlinarith
  have hsd_pos : 0 < s ^ 2 - d ^ 2 := scaledDistSum_sq_sub_scaledDistDiff_sq_pos_of_notMem hQ
  have h3Ad_s_pos : 0 < 3 * A * d + s := by
    have hAd : -2 ≤ 3 * A * d := by nlinarith [hA.1, hA.2, hd_mem.1, hd_mem.2]
    linarith
  have hdenom_ne : (s ^ 2 - 4) * (s ^ 2 - d ^ 2) ≠ 0 := by positivity
  by_cases hoff : Q 1 ≠ 0 ∨ Q 2 ≠ 0
  · rcases hoff with hQ1 | hQ2
    · exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hQ1) h3Ad_s_pos.ne')
        hdenom_ne) h1
    · exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hQ2) h3Ad_s_pos.ne')
        hdenom_ne) h2
  · push Not at hoff
    obtain ⟨hQ1, hQ2⟩ := hoff
    have haxis : 1 - A < Q 0 ∨ Q 0 < -1 - A := by
      by_contra hmid
      push Not at hmid
      exact hQ ⟨⟨hmid.2, hmid.1⟩, hQ1, hQ2⟩
    obtain ⟨hrem_pos, hrem_lt⟩ := four_mul_sub_sq_sub_four_mul_log_mem_Ioo hs_gt
    rcases haxis with hright | hleft
    · have hd_eq : d = -2 := (scaledDistDiff_eq_neg_two_iff hQ).mpr ⟨hQ1, hQ2, hright⟩
      rw [hd_eq, show s ^ 2 - (-2 : ℝ) ^ 2 = s ^ 2 - 4 by ring] at h0
      have h0' := congrArg (· * (s ^ 2 - 4)) h0
      dsimp at h0'
      rw [add_mul, div_mul_cancel₀ _ hs2_pos.ne', zero_mul] at h0'
      nlinarith [hA.1, hA.2, hrem_pos, hrem_lt, h0']
    · have hd_eq : d = 2 := (scaledDistDiff_eq_two_iff hQ).mpr ⟨hQ1, hQ2, hleft⟩
      rw [hd_eq, show s ^ 2 - (2 : ℝ) ^ 2 = s ^ 2 - 4 by ring] at h0
      have h0' := congrArg (· * (s ^ 2 - 4)) h0
      dsimp at h0'
      rw [add_mul, div_mul_cancel₀ _ hs2_pos.ne', zero_mul] at h0'
      nlinarith [hA.1, hA.2, hrem_pos, hrem_lt, h0']

end PotentialAndGradient

end Papers.arxiv_2411_14240

end
