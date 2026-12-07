module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes

/-!
# Punctured Cusped Lens Geometry and Planar Divergence Theorem

This module develops, in Lean under standard Lean axioms, the planar geometry, polar
parameterizations, boundary-intersection asymptotics, and outward-flux divergence theorem for the
cusped lens domain `\Omega(c_2, c_1)` and its origin-punctured counterpart `\Omega_a(c_2, c_1)`
studied by Gimperlein, Grinfeld, Knops, and Slemrod (`arXiv:2409.07954v2`).

## Main declarations

* `Papers.arxiv_2409_07954.circlePsi`, `Papers.arxiv_2409_07954.circleSet`,
  `Papers.arxiv_2409_07954.circleParam`: the contiguous circle family
  `\psi_c(x) = ((x_1 - c)^2 + x_2^2) / c^2 = 1` tangent to the vertical axis at the origin, its
  unique common intersection `{(0, 0)}`, and the foliation parameter `(x_1^2 + x_2^2) / (2 x_1)`.
* `Papers.arxiv_2409_07954.lensRegion`, `Papers.arxiv_2409_07954.closedLens`,
  `Papers.arxiv_2409_07954.omegaDomain`: the open and closed cusped lens regions bounded between
  `\psi_{c_2} = 1` and `\psi_{c_1} = 1`, together with openness, nonemptiness, boundedness, and
  right half-plane foliation characterizations.
* `Papers.arxiv_2409_07954.polarRadius`, `Papers.arxiv_2409_07954.polarAngle`,
  `Papers.arxiv_2409_07954.circleCurve`, `Papers.arxiv_2409_07954.ballCurve`: origin-based and
  circle-centred polar parameterizations of the circle family and puncturing disk boundary.
* `Papers.arxiv_2409_07954.closedDiskOrigin`, `Papers.arxiv_2409_07954.omegaPunctured`,
  `Papers.arxiv_2409_07954.puncturedCircleArc`, `Papers.arxiv_2409_07954.ballCircle`,
  `Papers.arxiv_2409_07954.upperBallArc`, `Papers.arxiv_2409_07954.lowerBallArc`: the
  punctured lens `\Omega_a(c_2, c_1)` and its four smooth boundary arcs.
* `Papers.arxiv_2409_07954.intersectPointPos`, `Papers.arxiv_2409_07954.intersectPointNeg`,
  `Papers.arxiv_2409_07954.pointA`, `Papers.arxiv_2409_07954.pointD`,
  `Papers.arxiv_2409_07954.pointB`, `Papers.arxiv_2409_07954.pointC`,
  `Papers.arxiv_2409_07954.thetaIntersect`, `Papers.arxiv_2409_07954.thetaA`,
  `Papers.arxiv_2409_07954.thetaD`, `Papers.arxiv_2409_07954.thetaB`,
  `Papers.arxiv_2409_07954.thetaC`: exact Cartesian coordinates, polar angles, trigonometric
  identities, angle ordering, and `a \to 0^+` asymptotic limits (including
  `|\tan\theta - 2c/a| \to 0`).
* `Papers.arxiv_2409_07954.circleOutwardNormal`,
  `Papers.arxiv_2409_07954.innerCircleOutwardNormal`,
  `Papers.arxiv_2409_07954.ballOutwardNormal`,
  `Papers.arxiv_2409_07954.integral_planarDiv_omegaPunctured`: outward unit normals and the
  two-dimensional divergence theorem on `\Omega_a(c_2, c_1)` for `C^1` vector fields on the open
  right half-plane.

## Source correspondence

* Section 3 (`\eqref{phidef}`) and Section 4 (`\eqref{x1r}`–`\eqref{famy}`): contiguous circles,
  unique foliation of `\Omega`, and polar coordinate systems `(r, \theta)` and `(\rho, \phi)`.
* Section 6.1 (`\eqref{bdef}`–`\eqref{Bdown}`, Figures `\ref{figomega}` and `\ref{fig1}`, Table
  `\ref{intersect}`) and Section 6.2 (`\eqref{tanlim}`–`\eqref{tanDlim}`): punctured lens
  `\Omega_a(c_2, c_1)`, boundary intersection points `A, D, B, C`, trigonometric table entries, and
  `a \to 0^+` limits.
* Sections 6.2 and 7 (`\eqref{n1c1}`–`\eqref{n2c2}`, `\eqref{enboundar}`–`\eqref{decomint}`,
  `\eqref{nball}`): outward normal boundary flux decomposition of the planar divergence integral on
  `\Omega_a(c_2, c_1)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2409_07954

/-! ### 1. Contiguous circle family and cusped lens region -/

/-- Level function `\psi_c(x) = ((x_1 - c)^2 + x_2^2) / c^2` whose unit level set is the circle
centred at `(c, 0)` of radius `|c|` passing through the origin. -/
def circlePsi (c : ℝ) (x : ℝ × ℝ) : ℝ := ((x.1 - c) ^ 2 + x.2 ^ 2) / c ^ 2
theorem circlePsi_def (c : ℝ) (x : ℝ × ℝ) :
    circlePsi c x = ((x.1 - c) ^ 2 + x.2 ^ 2) / c ^ 2 := rfl

/-- The circle `\{x \in \mathbb{R}^2 \mid \psi_c(x) = 1\}` centred at `(c, 0)` of radius `|c|`. -/
def circleSet (c : ℝ) : Set (ℝ × ℝ) := {x | circlePsi c x = 1}
theorem circleSet_def (c : ℝ) : circleSet c = {x | circlePsi c x = 1} := rfl
@[simp, grind =]
theorem mem_circleSet {c : ℝ} {x : ℝ × ℝ} : x ∈ circleSet c ↔ circlePsi c x = 1 := Iff.rfl

/-- Every circle `\psi_c = 1` with `c \neq 0` passes through the origin `(0, 0)`. -/
theorem zero_mem_circleSet {c : ℝ} (hc : c ≠ 0) : (0, 0) ∈ circleSet c := by
  simp [circleSet_def, circlePsi_def, div_self (pow_ne_zero 2 hc)]

/-- Algebraic characterization of `\psi_c(x) = 1` for `c \neq 0`. -/
theorem mem_circleSet_iff {c : ℝ} {x : ℝ × ℝ} (hc : c ≠ 0) :
    x ∈ circleSet c ↔ x.1 ^ 2 - 2 * c * x.1 + x.2 ^ 2 = 0 := by
  rw [mem_circleSet, circlePsi_def, div_eq_iff (pow_ne_zero 2 hc), one_mul]
  constructor <;> intro h <;> linarith

/-- Distinct nonzero circles in the family `\psi_c = 1` intersect exclusively at the origin. -/
theorem circleSet_inter_circleSet {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂) :
    circleSet c₁ ∩ circleSet c₂ = {(0, 0)} := by
  ext ⟨x₁, x₂⟩
  simp only [mem_inter_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [mem_circleSet_iff hc₁] at h₁
    rw [mem_circleSet_iff hc₂] at h₂
    have hx₁ : x₁ = 0 := by
      rcases mul_eq_zero.mp (by linarith : 2 * (c₂ - c₁) * x₁ = 0) with h | hx₁
      · exact False.elim (hne (by linarith))
      · exact hx₁
    exact ⟨hx₁, by rw [hx₁] at h₁; nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨zero_mem_circleSet hc₁, zero_mem_circleSet hc₂⟩

/-- Foliation parameter `c(x) = (x_1^2 + x_2^2) / (2 x_1)` assigning to each point in the open
right half-plane the radius and horizontal centre of the unique contiguous circle through `x`. -/
def circleParam (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / (2 * x.1)
theorem circleParam_def (x : ℝ × ℝ) : circleParam x = (x.1 ^ 2 + x.2 ^ 2) / (2 * x.1) := rfl

private theorem normSq_pos_of_ne_zero {x : ℝ × ℝ} (hx : x ≠ (0, 0)) :
    0 < x.1 ^ 2 + x.2 ^ 2 := by
  by_contra hle; push Not at hle
  exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
    (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))

/-- Unique circle foliation away from the origin: for `c > 0` and `x \neq (0, 0)`, `x` lies on
`\psi_c = 1` if and only if `x_1 > 0` and `circleParam x = c`. -/
theorem mem_circleSet_iff_circleParam {c : ℝ} {x : ℝ × ℝ} (hx : x ≠ (0, 0)) (hc : 0 < c) :
    x ∈ circleSet c ↔ 0 < x.1 ∧ circleParam x = c := by
  rw [mem_circleSet_iff hc.ne', circleParam_def]
  constructor
  · intro h
    have hx₁ : 0 < x.1 := by nlinarith [normSq_pos_of_ne_zero hx]
    exact ⟨hx₁, (div_eq_iff (by positivity)).mpr (by linarith)⟩
  · rintro ⟨hx₁, hparam⟩
    rw [div_eq_iff (by positivity)] at hparam; linarith

/-- If a nonzero point lies on both `circleSet c₁` and `circleSet c₂` with `c₁, c₂ > 0`, then
`c₁ = c₂`. -/
theorem eq_of_mem_circleSet {c₁ c₂ : ℝ} {x : ℝ × ℝ} (hx : x ≠ (0, 0)) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : x ∈ circleSet c₁) (h₂ : x ∈ circleSet c₂) : c₁ = c₂ :=
  (((mem_circleSet_iff_circleParam hx hc₁).mp h₁).2).symm.trans
    (((mem_circleSet_iff_circleParam hx hc₂).mp h₂).2)

/-- Open cusped lens region
`\Omega(c_2, c_1) = \{x \mid 1 < \psi_{c_2}(x) \land \psi_{c_1}(x) < 1\}` bounded internally by
`\psi_{c_2} = 1` and externally by `\psi_{c_1} = 1`. -/
def lensRegion (c₂ c₁ : ℝ) : Set (ℝ × ℝ) := {x | 1 < circlePsi c₂ x ∧ circlePsi c₁ x < 1}
theorem lensRegion_def (c₂ c₁ : ℝ) :
    lensRegion c₂ c₁ = {x | 1 < circlePsi c₂ x ∧ circlePsi c₁ x < 1} := rfl
@[simp, grind =]
theorem mem_lensRegion {c₂ c₁ : ℝ} {x : ℝ × ℝ} :
    x ∈ lensRegion c₂ c₁ ↔ 1 < circlePsi c₂ x ∧ circlePsi c₁ x < 1 := Iff.rfl

/-- Closed cusped lens region `\{x \mid 1 \le \psi_{c_2}(x) \land \psi_{c_1}(x) \le 1\}`. -/
def closedLens (c₂ c₁ : ℝ) : Set (ℝ × ℝ) := {x | 1 ≤ circlePsi c₂ x ∧ circlePsi c₁ x ≤ 1}
theorem closedLens_def (c₂ c₁ : ℝ) :
    closedLens c₂ c₁ = {x | 1 ≤ circlePsi c₂ x ∧ circlePsi c₁ x ≤ 1} := rfl
@[simp, grind =]
theorem mem_closedLens {c₂ c₁ : ℝ} {x : ℝ × ℝ} :
    x ∈ closedLens c₂ c₁ ↔ 1 ≤ circlePsi c₂ x ∧ circlePsi c₁ x ≤ 1 := Iff.rfl

/-- Normalized open cusped lens region `\Omega = \Omega(1, R)` with inner circle radius `1` and
outer circle radius `R`. -/
def omegaDomain (R : ℝ) : Set (ℝ × ℝ) := lensRegion 1 R
theorem omegaDomain_def (R : ℝ) : omegaDomain R = lensRegion 1 R := rfl
@[simp, grind =]
theorem mem_omegaDomain {R : ℝ} {x : ℝ × ℝ} : x ∈ omegaDomain R ↔ x ∈ lensRegion 1 R := Iff.rfl

/-- Foliation characterization of the open lens: for `0 < c₂` and `c₂ < c₁`, `x` belongs to
`lensRegion c₂ c₁` if and only if `0 < x.1` and `c₂ < circleParam x < c₁`. -/
theorem mem_lensRegion_iff_circleParam {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    x ∈ lensRegion c₂ c₁ ↔ 0 < x.1 ∧ c₂ < circleParam x ∧ circleParam x < c₁ := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  rw [mem_lensRegion, circlePsi_def, circlePsi_def, lt_div_iff₀ (sq_pos_of_ne_zero hc₂.ne'),
    div_lt_iff₀ (sq_pos_of_ne_zero hc₁.ne'), one_mul, one_mul, circleParam_def]
  constructor
  · rintro ⟨h₂, h₁⟩
    have hx₁ : 0 < x.1 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact ⟨hx₁, (lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  · rintro ⟨hx₁, h₂, h₁⟩
    rw [lt_div_iff₀ (by positivity)] at h₂
    rw [div_lt_iff₀ (by positivity)] at h₁
    exact ⟨by linarith, by linarith⟩

/-- Every point of `lensRegion c₂ c₁` (`0 < c₂ < c₁`) lies strictly in the right half-plane. -/
theorem fst_pos_of_mem_lensRegion {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hx : x ∈ lensRegion c₂ c₁) : 0 < x.1 :=
  ((mem_lensRegion_iff_circleParam hc₂ hc).mp hx).1

/-- No point of the open lens `lensRegion c₂ c₁` (`0 < c₂ < c₁`) equals the origin `(0, 0)`. -/
theorem ne_zero_of_mem_lensRegion {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hx : x ∈ lensRegion c₂ c₁) : x ≠ (0, 0) := by
  rintro rfl; exact lt_irrefl 0 (fst_pos_of_mem_lensRegion hc₂ hc hx)

/-- For every point in `lensRegion c₂ c₁` (`0 < c₂ < c₁`), the foliation parameter lies in
`(c₂, c₁)`. -/
theorem circleParam_mem_Ioo_of_mem_lensRegion {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) (hx : x ∈ lensRegion c₂ c₁) :
    c₂ < circleParam x ∧ circleParam x < c₁ :=
  ((mem_lensRegion_iff_circleParam hc₂ hc).mp hx).2

/-- Every point of the open lens `lensRegion c₂ c₁` (`0 < c₂ < c₁`) belongs to a unique positive
circle `circleSet c`, with parameter `c = circleParam x`. -/
theorem existsUnique_circleSet_of_mem_lensRegion {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) (hx : x ∈ lensRegion c₂ c₁) :
    ∃! c : ℝ, 0 < c ∧ x ∈ circleSet c := by
  have hx0 : x ≠ (0, 0) := ne_zero_of_mem_lensRegion hc₂ hc hx
  have hx₁ : 0 < x.1 := fst_pos_of_mem_lensRegion hc₂ hc hx
  have hcpos : 0 < circleParam x := hc₂.trans (circleParam_mem_Ioo_of_mem_lensRegion hc₂ hc hx).1
  refine ⟨circleParam x, ⟨hcpos, (mem_circleSet_iff_circleParam hx0 hcpos).mpr ⟨hx₁, rfl⟩⟩, ?_⟩
  rintro c' ⟨hc'pos, hc'mem⟩
  exact ((mem_circleSet_iff_circleParam hx0 hc'pos).mp hc'mem).2.symm

/-- Foliation characterization of the punctured closed lens: for `0 < c₂ < c₁`, `x` belongs to
`closedLens c₂ c₁ \ {(0, 0)}` if and only if `0 < x.1` and `c₂ ≤ circleParam x ≤ c₁`. -/
theorem mem_closedLens_diff_zero_iff {c₂ c₁ : ℝ} {x : ℝ × ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    x ∈ closedLens c₂ c₁ \ {(0, 0)} ↔
      0 < x.1 ∧ c₂ ≤ circleParam x ∧ circleParam x ≤ c₁ := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  rw [Set.mem_sdiff, mem_closedLens, mem_singleton_iff, circlePsi_def, circlePsi_def,
    le_div_iff₀ (sq_pos_of_ne_zero hc₂.ne'), div_le_iff₀ (sq_pos_of_ne_zero hc₁.ne'), one_mul,
    one_mul, circleParam_def]
  constructor
  · rintro ⟨⟨h₂, h₁⟩, hx0⟩
    have hx₁ : 0 < x.1 := by nlinarith [normSq_pos_of_ne_zero hx0]
    exact ⟨hx₁, (le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · rintro ⟨hx₁, h₂, h₁⟩
    rw [le_div_iff₀ (by positivity)] at h₂
    rw [div_le_iff₀ (by positivity)] at h₁
    exact ⟨⟨by linarith, by linarith⟩, by rintro rfl; exact lt_irrefl 0 hx₁⟩

/-- Every point of `closedLens c₂ c₁ \ {(0, 0)}` (`0 < c₂ < c₁`) satisfies `0 < x.1` and
`c₂ ≤ circleParam x ≤ c₁`. -/
theorem fst_pos_and_circleParam_mem_Icc_of_mem_closedLens_diff_zero {c₂ c₁ : ℝ} {x : ℝ × ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hx : x ∈ closedLens c₂ c₁ \ {(0, 0)}) :
    0 < x.1 ∧ c₂ ≤ circleParam x ∧ circleParam x ≤ c₁ :=
  (mem_closedLens_diff_zero_iff hc₂ hc).mp hx

private theorem continuous_circlePsi (c : ℝ) : Continuous (circlePsi c) := by
  unfold circlePsi; fun_prop

/-- The cusped lens `lensRegion c₂ c₁` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_lensRegion (c₂ c₁ : ℝ) : IsOpen (lensRegion c₂ c₁) :=
  (isOpen_lt continuous_const (continuous_circlePsi c₂)).inter
    (isOpen_lt (continuous_circlePsi c₁) continuous_const)

/-- The closed cusped lens `closedLens c₂ c₁` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_closedLens (c₂ c₁ : ℝ) : IsClosed (closedLens c₂ c₁) :=
  (isClosed_le continuous_const (continuous_circlePsi c₂)).inter
    (isClosed_le (continuous_circlePsi c₁) continuous_const)

/-- For `0 < c₂ < c₁`, the open lens `lensRegion c₂ c₁` is nonempty (containing `(c₂ + c₁, 0)`). -/
theorem lensRegion_nonempty {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    (lensRegion c₂ c₁).Nonempty := by
  refine ⟨(c₂ + c₁, 0), (mem_lensRegion_iff_circleParam hc₂ hc).mpr ?_⟩
  have hsum : 0 < c₂ + c₁ := by linarith
  have hparam : circleParam (c₂ + c₁, 0) = (c₂ + c₁) / 2 := by
    rw [circleParam_def]; dsimp only; field_simp; ring
  rw [hparam]; exact ⟨hsum, by linarith, by linarith⟩

/-- For `0 < c₂ < c₁`, the open lens `lensRegion c₂ c₁` is bounded in `ℝ × ℝ`. -/
theorem isBounded_lensRegion {c₂ c₁ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁) :
    Bornology.IsBounded (lensRegion c₂ c₁) := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  refine Bornology.IsBounded.subset (Metric.isBounded_ball (x := (c₁, (0 : ℝ))) (r := c₁)) ?_
  intro x hx
  have h₁ : (x.1 - c₁) ^ 2 + x.2 ^ 2 < c₁ ^ 2 := by
    have hlt := hx.2
    rwa [circlePsi_def, div_lt_iff₀ (by positivity), one_mul] at hlt
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have habs₁ : |x.1 - c₁| < c₁ :=
    lt_of_pow_lt_pow_left₀ 2 hc₁.le (by nlinarith [sq_abs (x.1 - c₁), sq_nonneg x.2])
  have habs₂ : |x.2| < c₁ :=
    lt_of_pow_lt_pow_left₀ 2 hc₁.le (by nlinarith [sq_abs x.2, sq_nonneg (x.1 - c₁)])
  simpa [Real.dist_eq] using ⟨habs₁, habs₂⟩

/-! ### 2. Origin-based and circle-centred polar parameterizations -/

/-- Euclidean distance `r = \sqrt{x_1^2 + x_2^2}` from the origin. -/
def polarRadius (x : ℝ × ℝ) : ℝ := √(x.1 ^ 2 + x.2 ^ 2)

theorem polarRadius_def (x : ℝ × ℝ) : polarRadius x = √(x.1 ^ 2 + x.2 ^ 2) := rfl

/-- Origin-based polar angle `\theta = \arctan(x_2 / x_1)` on the open right half-plane, taking
values in `(-\pi/2, \pi/2)`. -/
def polarAngle (x : ℝ × ℝ) : ℝ := Real.arctan (x.2 / x.1)

theorem polarAngle_def (x : ℝ × ℝ) : polarAngle x = Real.arctan (x.2 / x.1) := rfl

/-- For `x` with `0 < x.1`, `polarRadius x` is strictly positive. -/
theorem polarRadius_pos_of_fst_pos {x : ℝ × ℝ} (hx : 0 < x.1) : 0 < polarRadius x :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg x.2])

/-- The polar angle `polarAngle x` always lies in `(-\pi/2, \pi/2)`. -/
theorem polarAngle_mem_Ioo (x : ℝ × ℝ) :
    polarAngle x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
  ⟨by simpa [polarAngle_def, neg_div] using Real.neg_pi_div_two_lt_arctan (x.2 / x.1),
    Real.arctan_lt_pi_div_two (x.2 / x.1)⟩

private theorem sqrt_one_add_div_sq_of_fst_pos {x : ℝ × ℝ} (hx : 0 < x.1) :
    √(1 + (x.2 / x.1) ^ 2) = polarRadius x / x.1 := by
  have h1 : 1 + (x.2 / x.1) ^ 2 = (x.1 ^ 2 + x.2 ^ 2) / x.1 ^ 2 := by field_simp
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le, polarRadius_def]

/-- On `0 < x.1`, `polarRadius x * cos (polarAngle x) = x.1`. -/
theorem polarRadius_mul_cos_polarAngle {x : ℝ × ℝ} (hx : 0 < x.1) :
    polarRadius x * Real.cos (polarAngle x) = x.1 := by
  rw [polarAngle_def, Real.cos_arctan, sqrt_one_add_div_sq_of_fst_pos hx, one_div_div,
    mul_div_cancel₀ _ (polarRadius_pos_of_fst_pos hx).ne']

/-- On `0 < x.1`, `polarRadius x * sin (polarAngle x) = x.2`. -/
theorem polarRadius_mul_sin_polarAngle {x : ℝ × ℝ} (hx : 0 < x.1) :
    polarRadius x * Real.sin (polarAngle x) = x.2 := by
  have hr : polarRadius x ≠ 0 := (polarRadius_pos_of_fst_pos hx).ne'
  have hx1 : x.1 ≠ 0 := hx.ne'
  rw [polarAngle_def, Real.sin_arctan, sqrt_one_add_div_sq_of_fst_pos hx]
  field_simp

/-- On the open right half-plane `0 < x.1`, `polarAngle x` coincides with `Complex.arg`. -/
theorem polarAngle_eq_arg {x : ℝ × ℝ} (hx : 0 < x.1) :
    polarAngle x = Complex.arg (Complex.equivRealProd.symm x) := by
  have hr : 0 < polarRadius x := polarRadius_pos_of_fst_pos hx
  have hθ := polarAngle_mem_Ioo x
  have hθ_Ioc : polarAngle x ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hz : Complex.equivRealProd.symm x =
      (polarRadius x : ℂ) *
        (Complex.cos (polarAngle x) + Complex.sin (polarAngle x) * Complex.I) := by
    apply Complex.ext
    · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, (polarRadius_mul_cos_polarAngle hx).symm]
    · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, (polarRadius_mul_sin_polarAngle hx).symm]
  rw [hz, Complex.arg_mul_cos_add_sin_mul_I hr hθ_Ioc]

/-- On `0 < x.1`, `polarCoord x` equals `(polarRadius x, polarAngle x)`. -/
theorem polarCoord_eq_polarRadius_polarAngle {x : ℝ × ℝ} (hx : 0 < x.1) :
    polarCoord x = (polarRadius x, polarAngle x) :=
  Prod.ext rfl (polarAngle_eq_arg hx).symm

/-- Parameterized circle curve `\theta \mapsto (c (1 + \cos(2\theta)), c \sin(2\theta))` tracing
`\psi_c = 1` via the circle-centred angle `\phi = 2\theta`. -/
def circleCurve (c θ : ℝ) : ℝ × ℝ := (c * (1 + Real.cos (2 * θ)), c * Real.sin (2 * θ))

theorem circleCurve_def (c θ : ℝ) :
    circleCurve c θ = (c * (1 + Real.cos (2 * θ)), c * Real.sin (2 * θ)) := rfl

@[simp, grind =]
theorem circleCurve_fst (c θ : ℝ) : (circleCurve c θ).1 = c * (1 + Real.cos (2 * θ)) := rfl

@[simp, grind =]
theorem circleCurve_snd (c θ : ℝ) : (circleCurve c θ).2 = c * Real.sin (2 * θ) := rfl

/-- Double-angle identity expressing `circleCurve c θ` as
`(2 c \cos^2 \theta, 2 c \cos \theta \sin \theta)`. -/
theorem circleCurve_eq_two_mul_cos (c θ : ℝ) :
    circleCurve c θ = (2 * c * Real.cos θ ^ 2, 2 * c * Real.cos θ * Real.sin θ) := by
  ext
  · rw [circleCurve_fst, Real.cos_two_mul]; ring
  · rw [circleCurve_snd, Real.sin_two_mul]; ring

/-- Every point `circleCurve c θ` with `c \neq 0` lies on `circleSet c`. -/
theorem circleCurve_mem_circleSet {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    circleCurve c θ ∈ circleSet c := by
  rw [mem_circleSet, circlePsi_def, circleCurve_fst, circleCurve_snd, div_eq_iff (pow_ne_zero 2 hc),
    one_mul]
  nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]

/-- Parameterized origin-centred circle curve `\theta \mapsto (a \cos \theta, a \sin \theta)`. -/
def ballCurve (a θ : ℝ) : ℝ × ℝ := (a * Real.cos θ, a * Real.sin θ)

theorem ballCurve_def (a θ : ℝ) : ballCurve a θ = (a * Real.cos θ, a * Real.sin θ) := rfl

@[simp, grind =]
theorem ballCurve_fst (a θ : ℝ) : (ballCurve a θ).1 = a * Real.cos θ := rfl

@[simp, grind =]
theorem ballCurve_snd (a θ : ℝ) : (ballCurve a θ).2 = a * Real.sin θ := rfl

/-- Polar equation `r = 2 c \cos \theta` on the punctured circle `circleSet c \ {(0, 0)}`
(`c > 0`). -/
theorem polarRadius_eq_two_mul_cos_polarAngle {c : ℝ} {x : ℝ × ℝ} (hc : 0 < c)
    (hx : x ∈ circleSet c \ {(0, 0)}) :
    polarRadius x = 2 * c * Real.cos (polarAngle x) := by
  rcases hx with ⟨hmem, hx0⟩
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx0 hc).mp hmem).1
  have hrpos : 0 < polarRadius x := polarRadius_pos_of_fst_pos hx₁
  have hr_sq : polarRadius x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [(mem_circleSet_iff hc.ne').mp hmem, polarRadius_mul_cos_polarAngle hx₁]

/-- Horizontal coordinate formulas `x_1 = 2 c \cos^2 \theta = c (1 + \cos(2\theta))` on
`circleSet c \ {(0, 0)}` (`c > 0`). -/
theorem fst_eq_circleCurve_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ} (hc : 0 < c)
    (hx : x ∈ circleSet c \ {(0, 0)}) :
    x.1 = 2 * c * Real.cos (polarAngle x) ^ 2 ∧
      x.1 = c * (1 + Real.cos (2 * polarAngle x)) := by
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
  have h1 : x.1 = 2 * c * Real.cos (polarAngle x) ^ 2 := by
    rw [← polarRadius_mul_cos_polarAngle hx₁, polarRadius_eq_two_mul_cos_polarAngle hc hx]; ring
  exact ⟨h1, by rw [h1, Real.cos_two_mul]; ring⟩

/-- Vertical coordinate formulas `x_2 = 2 c \cos \theta \sin \theta = c \sin(2\theta)` on
`circleSet c \ {(0, 0)}` (`c > 0`). -/
theorem snd_eq_circleCurve_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ} (hc : 0 < c)
    (hx : x ∈ circleSet c \ {(0, 0)}) :
    x.2 = 2 * c * Real.cos (polarAngle x) * Real.sin (polarAngle x) ∧
      x.2 = c * Real.sin (2 * polarAngle x) := by
  have hx₁ : 0 < x.1 := ((mem_circleSet_iff_circleParam hx.2 hc).mp hx.1).1
  have h2 : x.2 = 2 * c * Real.cos (polarAngle x) * Real.sin (polarAngle x) := by
    rw [← polarRadius_mul_sin_polarAngle hx₁, polarRadius_eq_two_mul_cos_polarAngle hc hx]
  exact ⟨h2, by rw [h2, Real.sin_two_mul]; ring⟩

/-- Every point `x \in circleSet c \setminus \{(0, 0)\}` (`c > 0`) equals
`circleCurve c (polarAngle x)`. -/
theorem eq_circleCurve_polarAngle_of_mem_circleSet {c : ℝ} {x : ℝ × ℝ} (hc : 0 < c)
    (hx : x ∈ circleSet c \ {(0, 0)}) :
    x = circleCurve c (polarAngle x) :=
  Prod.ext (fst_eq_circleCurve_of_mem_circleSet hc hx).2
    (snd_eq_circleCurve_of_mem_circleSet hc hx).2

/-! ### 3. Punctured lens, boundary arcs, intersection points, and `a → 0⁺` limits -/

/-- Closed disk `B(0, a) = \{x \in \mathbb{R}^2 \mid x_1^2 + x_2^2 \le a^2\}` centred at the
origin. -/
def closedDiskOrigin (a : ℝ) : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ a ^ 2}
theorem closedDiskOrigin_def (a : ℝ) :
    closedDiskOrigin a = {x | x.1 ^ 2 + x.2 ^ 2 ≤ a ^ 2} := rfl
@[simp, grind =]
theorem mem_closedDiskOrigin {a : ℝ} {x : ℝ × ℝ} :
    x ∈ closedDiskOrigin a ↔ x.1 ^ 2 + x.2 ^ 2 ≤ a ^ 2 := Iff.rfl

/-- Punctured cusped lens region
`\Omega_a(c_2, c_1) = \Omega(c_2, c_1) \setminus (\Omega(c_2, c_1) \cap B(0, a))`. -/
def omegaPunctured (c₂ c₁ a : ℝ) : Set (ℝ × ℝ) :=
  lensRegion c₂ c₁ \ (lensRegion c₂ c₁ ∩ closedDiskOrigin a)
theorem omegaPunctured_def (c₂ c₁ a : ℝ) :
    omegaPunctured c₂ c₁ a = lensRegion c₂ c₁ \ (lensRegion c₂ c₁ ∩ closedDiskOrigin a) := rfl
theorem omegaPunctured_eq_diff (c₂ c₁ a : ℝ) :
    omegaPunctured c₂ c₁ a = lensRegion c₂ c₁ \ closedDiskOrigin a := Set.sdiff_self_inter
@[simp, grind =]
theorem mem_omegaPunctured {c₂ c₁ a : ℝ} {x : ℝ × ℝ} :
    x ∈ omegaPunctured c₂ c₁ a ↔ x ∈ lensRegion c₂ c₁ ∧ a ^ 2 < x.1 ^ 2 + x.2 ^ 2 := by
  rw [omegaPunctured_eq_diff, Set.mem_sdiff, mem_closedDiskOrigin, not_le]

/-- The punctured lens `omegaPunctured c₂ c₁ a` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_omegaPunctured (c₂ c₁ a : ℝ) : IsOpen (omegaPunctured c₂ c₁ a) := by
  rw [omegaPunctured_eq_diff]
  exact (isOpen_lensRegion c₂ c₁).sdiff (isClosed_le (by fun_prop) continuous_const)

/-- Punctured circle boundary arc
`\partial \Omega_a^c = \partial \Omega_c \setminus (\partial \Omega_c \cap B(0, a))`. -/
def puncturedCircleArc (c a : ℝ) : Set (ℝ × ℝ) :=
  circleSet c \ (circleSet c ∩ closedDiskOrigin a)
theorem puncturedCircleArc_def (c a : ℝ) :
    puncturedCircleArc c a = circleSet c \ (circleSet c ∩ closedDiskOrigin a) := rfl
theorem puncturedCircleArc_eq_diff (c a : ℝ) :
    puncturedCircleArc c a = circleSet c \ closedDiskOrigin a := Set.sdiff_self_inter
@[simp, grind =]
theorem mem_puncturedCircleArc {c a : ℝ} {x : ℝ × ℝ} :
    x ∈ puncturedCircleArc c a ↔ x ∈ circleSet c ∧ a ^ 2 < x.1 ^ 2 + x.2 ^ 2 := by
  rw [puncturedCircleArc_eq_diff, Set.mem_sdiff, mem_closedDiskOrigin, not_le]

/-- Boundary circle `\partial B(0, a) = \{x \in \mathbb{R}^2 \mid x_1^2 + x_2^2 = a^2\}` of the
puncturing disk. -/
def ballCircle (a : ℝ) : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 = a ^ 2}
theorem ballCircle_def (a : ℝ) : ballCircle a = {x | x.1 ^ 2 + x.2 ^ 2 = a ^ 2} := rfl
@[simp, grind =]
theorem mem_ballCircle {a : ℝ} {x : ℝ × ℝ} :
    x ∈ ballCircle a ↔ x.1 ^ 2 + x.2 ^ 2 = a ^ 2 := Iff.rfl

/-- Upper circular arc
`\partial_{AD} B(0, a) = \{x \in \partial B(0, a) \cap \Omega(c_2, c_1) \mid x_2 > 0\}`. -/
def upperBallArc (c₂ c₁ a : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ 0 < x.2}
theorem upperBallArc_def (c₂ c₁ a : ℝ) :
    upperBallArc c₂ c₁ a = {x | x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ 0 < x.2} := rfl
@[simp, grind =]
theorem mem_upperBallArc {c₂ c₁ a : ℝ} {x : ℝ × ℝ} :
    x ∈ upperBallArc c₂ c₁ a ↔ x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ 0 < x.2 := Iff.rfl

/-- Lower circular arc
`\partial_{CB} B(0, a) = \{x \in \partial B(0, a) \cap \Omega(c_2, c_1) \mid x_2 < 0\}`. -/
def lowerBallArc (c₂ c₁ a : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ x.2 < 0}
theorem lowerBallArc_def (c₂ c₁ a : ℝ) :
    lowerBallArc c₂ c₁ a = {x | x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ x.2 < 0} := rfl
@[simp, grind =]
theorem mem_lowerBallArc {c₂ c₁ a : ℝ} {x : ℝ × ℝ} :
    x ∈ lowerBallArc c₂ c₁ a ↔ x ∈ ballCircle a ∩ lensRegion c₂ c₁ ∧ x.2 < 0 := Iff.rfl

/-- Upper-half-plane intersection point of `ballCircle a` and `circleSet c`:
`(a^2 / (2 c), (a / (2 c)) \sqrt{4 c^2 - a^2})`. -/
def intersectPointPos (c a : ℝ) : ℝ × ℝ :=
  (a ^ 2 / (2 * c), (a / (2 * c)) * √(4 * c ^ 2 - a ^ 2))
theorem intersectPointPos_def (c a : ℝ) :
    intersectPointPos c a = (a ^ 2 / (2 * c), (a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) := rfl

/-- Lower-half-plane intersection point of `ballCircle a` and `circleSet c`:
`(a^2 / (2 c), -(a / (2 c)) \sqrt{4 c^2 - a^2})`. -/
def intersectPointNeg (c a : ℝ) : ℝ × ℝ :=
  (a ^ 2 / (2 * c), -(a / (2 * c)) * √(4 * c ^ 2 - a ^ 2))
theorem intersectPointNeg_def (c a : ℝ) :
    intersectPointNeg c a = (a ^ 2 / (2 * c), -(a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) := rfl

/-- Upper intersection point `A` of `\partial B(0, a)` with the outer circle `\psi_{c_1} = 1`. -/
def pointA (c₁ a : ℝ) : ℝ × ℝ := intersectPointPos c₁ a
theorem pointA_def (c₁ a : ℝ) : pointA c₁ a = intersectPointPos c₁ a := rfl

/-- Upper intersection point `D` of `\partial B(0, a)` with the inner circle `\psi_{c_2} = 1`. -/
def pointD (c₂ a : ℝ) : ℝ × ℝ := intersectPointPos c₂ a
theorem pointD_def (c₂ a : ℝ) : pointD c₂ a = intersectPointPos c₂ a := rfl

/-- Lower intersection point `B` of `\partial B(0, a)` with the outer circle `\psi_{c_1} = 1`. -/
def pointB (c₁ a : ℝ) : ℝ × ℝ := intersectPointNeg c₁ a
theorem pointB_def (c₁ a : ℝ) : pointB c₁ a = intersectPointNeg c₁ a := rfl

/-- Lower intersection point `C` of `\partial B(0, a)` with the inner circle `\psi_{c_2} = 1`. -/
def pointC (c₂ a : ℝ) : ℝ × ℝ := intersectPointNeg c₂ a
theorem pointC_def (c₂ a : ℝ) : pointC c₂ a = intersectPointNeg c₂ a := rfl

/-- Origin-based polar angle `\arccos(a / (2 c))` of the upper intersection point of
`\partial B(0, a)` with `\psi_c = 1`. -/
def thetaIntersect (c a : ℝ) : ℝ := Real.arccos (a / (2 * c))
theorem thetaIntersect_def (c a : ℝ) : thetaIntersect c a = Real.arccos (a / (2 * c)) := rfl

/-- Polar angle `\theta_A = \arccos(a / (2 c_1))` of intersection point `A`. -/
def thetaA (c₁ a : ℝ) : ℝ := thetaIntersect c₁ a
theorem thetaA_def (c₁ a : ℝ) : thetaA c₁ a = thetaIntersect c₁ a := rfl

/-- Polar angle `\theta_D = \arccos(a / (2 c_2))` of intersection point `D`. -/
def thetaD (c₂ a : ℝ) : ℝ := thetaIntersect c₂ a
theorem thetaD_def (c₂ a : ℝ) : thetaD c₂ a = thetaIntersect c₂ a := rfl

/-- Polar angle `\theta_B = -\arccos(a / (2 c_1))` of intersection point `B`. -/
def thetaB (c₁ a : ℝ) : ℝ := -thetaIntersect c₁ a
theorem thetaB_def (c₁ a : ℝ) : thetaB c₁ a = -thetaIntersect c₁ a := rfl

/-- Polar angle `\theta_C = -\arccos(a / (2 c_2))` of intersection point `C`. -/
def thetaC (c₂ a : ℝ) : ℝ := -thetaIntersect c₂ a
theorem thetaC_def (c₂ a : ℝ) : thetaC c₂ a = -thetaIntersect c₂ a := rfl

@[simp, grind =]
theorem thetaB_eq_neg_thetaA (c₁ a : ℝ) : thetaB c₁ a = -thetaA c₁ a := rfl

@[simp, grind =]
theorem thetaC_eq_neg_thetaD (c₂ a : ℝ) : thetaC c₂ a = -thetaD c₂ a := rfl

/-- Reflection symmetry `\theta_A = -\theta_B`. -/
theorem thetaA_eq_neg_thetaB (c₁ a : ℝ) : thetaA c₁ a = -thetaB c₁ a := by simp

/-- Reflection symmetry `\theta_D = -\theta_C`. -/
theorem thetaD_eq_neg_thetaC (c₂ a : ℝ) : thetaD c₂ a = -thetaC c₂ a := by simp

/-- For `0 < a < 2 c`, the unique upper-half-plane intersection point of `ballCircle a` and
`circleSet c` is `intersectPointPos c a`. -/
theorem ballCircle_inter_circleSet_pos {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    {x ∈ ballCircle a ∩ circleSet c | 0 < x.2} = {intersectPointPos c a} := by
  have hc : 0 < c := by linarith
  have hdisc : 0 < 4 * c ^ 2 - a ^ 2 := by nlinarith
  have hrhs : 0 < (a / (2 * c)) * √(4 * c ^ 2 - a ^ 2) :=
    mul_pos (div_pos ha (by positivity)) (Real.sqrt_pos.mpr hdisc)
  have hsq_rhs : ((a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) ^ 2 =
      (a / (2 * c)) ^ 2 * (4 * c ^ 2 - a ^ 2) := by rw [mul_pow, Real.sq_sqrt hdisc.le]
  ext ⟨x₁, x₂⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_ballCircle, mem_circleSet_iff hc.ne',
    mem_singleton_iff, intersectPointPos_def, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hb, hcirc⟩, hx₂⟩
    have hx₁ : x₁ = a ^ 2 / (2 * c) := (eq_div_iff (by positivity)).mpr (by linarith)
    have hsq : x₂ ^ 2 = ((a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) ^ 2 := by
      rw [hsq_rhs]; rw [hx₁] at hb; field_simp at hb ⊢; linarith
    exact ⟨hx₁, by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by rw [hsq_rhs]; field_simp; ring, by rw [hsq_rhs]; field_simp; ring⟩, hrhs⟩

/-- For `0 < a < 2 c`, the unique lower-half-plane intersection point of `ballCircle a` and
`circleSet c` is `intersectPointNeg c a`. -/
theorem ballCircle_inter_circleSet_neg {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    {x ∈ ballCircle a ∩ circleSet c | x.2 < 0} = {intersectPointNeg c a} := by
  have hc : 0 < c := by linarith
  have hdisc : 0 < 4 * c ^ 2 - a ^ 2 := by nlinarith
  have hrhs : 0 < (a / (2 * c)) * √(4 * c ^ 2 - a ^ 2) :=
    mul_pos (div_pos ha (by positivity)) (Real.sqrt_pos.mpr hdisc)
  have hsq_rhs : (-(a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) ^ 2 =
      (a / (2 * c)) ^ 2 * (4 * c ^ 2 - a ^ 2) := by
    rw [neg_mul, neg_sq, mul_pow, Real.sq_sqrt hdisc.le]
  ext ⟨x₁, x₂⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_ballCircle, mem_circleSet_iff hc.ne',
    mem_singleton_iff, intersectPointNeg_def, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hb, hcirc⟩, hx₂⟩
    have hx₁ : x₁ = a ^ 2 / (2 * c) := (eq_div_iff (by positivity)).mpr (by linarith)
    have hsq : x₂ ^ 2 = (-(a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) ^ 2 := by
      rw [hsq_rhs]; rw [hx₁] at hb; field_simp at hb ⊢; linarith
    exact ⟨hx₁, by nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by rw [hsq_rhs]; field_simp; ring, by rw [hsq_rhs]; field_simp; ring⟩, by linarith⟩

/-- Cosine identity `\cos(\theta(c, a)) = a / (2 c)` for `0 < a < 2 c`. -/
theorem cos_thetaIntersect {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    Real.cos (thetaIntersect c a) = a / (2 * c) := by
  have hc : 0 < c := by linarith
  exact Real.cos_arccos (by linarith [div_pos ha (by positivity : 0 < 2 * c)])
    ((div_lt_one (by positivity)).mpr hac).le

/-- Sine identity `\sin(\theta(c, a)) = \sqrt{4 c^2 - a^2} / (2 c)` for `0 < a < 2 c`. -/
theorem sin_thetaIntersect {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    Real.sin (thetaIntersect c a) = √(4 * c ^ 2 - a ^ 2) / (2 * c) := by
  have hc : 0 < c := by linarith
  have hc2 : 0 < 2 * c := by positivity
  have h1 : 1 - (a / (2 * c)) ^ 2 = (4 * c ^ 2 - a ^ 2) / (2 * c) ^ 2 := by field_simp; ring
  rw [thetaIntersect_def, Real.sin_arccos, h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hc2.le]

/-- Tangent identity `\tan(\theta(c, a)) = \sqrt{4 c^2 - a^2} / a` for `0 < a < 2 c`. -/
theorem tan_thetaIntersect {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    Real.tan (thetaIntersect c a) = √(4 * c ^ 2 - a ^ 2) / a := by
  have hc : 0 < c := by linarith
  rw [Real.tan_eq_sin_div_cos, sin_thetaIntersect ha hac, cos_thetaIntersect ha hac]
  field_simp

/-- For `0 < a < 2 c`, `thetaIntersect c a` lies strictly in `(0, \pi / 2)`. -/
theorem thetaIntersect_mem_Ioo {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    thetaIntersect c a ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hc2 : 0 < 2 * c := by linarith
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hc2).mpr hac),
    Real.arccos_lt_pi_div_two.mpr (div_pos ha hc2)⟩

/-- Polar radius of `intersectPointPos c a` equals `a` (`0 < a < 2 c`). -/
theorem polarRadius_intersectPointPos {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    polarRadius (intersectPointPos c a) = a := by
  have hmem : intersectPointPos c a ∈ {x ∈ ballCircle a ∩ circleSet c | 0 < x.2} := by
    rw [ballCircle_inter_circleSet_pos ha hac]; rfl
  rw [polarRadius_def, hmem.1.1, Real.sqrt_sq ha.le]

/-- Polar radius of `intersectPointNeg c a` equals `a` (`0 < a < 2 c`). -/
theorem polarRadius_intersectPointNeg {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    polarRadius (intersectPointNeg c a) = a := by
  have hmem : intersectPointNeg c a ∈ {x ∈ ballCircle a ∩ circleSet c | x.2 < 0} := by
    rw [ballCircle_inter_circleSet_neg ha hac]; rfl
  rw [polarRadius_def, hmem.1.1, Real.sqrt_sq ha.le]

/-- Polar angle of `intersectPointPos c a` equals `thetaIntersect c a` (`0 < a < 2 c`). -/
theorem polarAngle_intersectPointPos {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    polarAngle (intersectPointPos c a) = thetaIntersect c a := by
  have hc : 0 < c := by linarith
  have hθ := thetaIntersect_mem_Ioo ha hac
  have hdiv : (a / (2 * c) * √(4 * c ^ 2 - a ^ 2)) / (a ^ 2 / (2 * c)) =
      Real.tan (thetaIntersect c a) := by rw [tan_thetaIntersect ha hac]; field_simp
  rw [polarAngle_def, intersectPointPos_def, hdiv]
  exact Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2

/-- Polar angle of `intersectPointNeg c a` equals `-thetaIntersect c a` (`0 < a < 2 c`). -/
theorem polarAngle_intersectPointNeg {c a : ℝ} (ha : 0 < a) (hac : a < 2 * c) :
    polarAngle (intersectPointNeg c a) = -thetaIntersect c a := by
  have hc : 0 < c := by linarith
  have hθ := thetaIntersect_mem_Ioo ha hac
  have hdiv : (-(a / (2 * c)) * √(4 * c ^ 2 - a ^ 2)) / (a ^ 2 / (2 * c)) =
      -Real.tan (thetaIntersect c a) := by rw [tan_thetaIntersect ha hac]; field_simp
  rw [polarAngle_def, intersectPointNeg_def, hdiv, Real.arctan_neg,
    Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2]

/-- Trigonometric evaluations at `\theta_A` and `\theta_B` for `0 < a < 2 c_1`. -/
theorem trig_thetaA_thetaB {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    Real.cos (thetaA c₁ a) = a / (2 * c₁) ∧
      Real.sin (thetaA c₁ a) = √(4 * c₁ ^ 2 - a ^ 2) / (2 * c₁) ∧
      Real.tan (thetaA c₁ a) = √(4 * c₁ ^ 2 - a ^ 2) / a ∧
      Real.cos (thetaB c₁ a) = a / (2 * c₁) ∧
      Real.sin (thetaB c₁ a) = -(√(4 * c₁ ^ 2 - a ^ 2) / (2 * c₁)) ∧
      Real.tan (thetaB c₁ a) = -(√(4 * c₁ ^ 2 - a ^ 2) / a) :=
  ⟨cos_thetaIntersect ha hac₁, sin_thetaIntersect ha hac₁, tan_thetaIntersect ha hac₁,
    by rw [thetaB_eq_neg_thetaA, Real.cos_neg]; exact cos_thetaIntersect ha hac₁,
    by rw [thetaB_eq_neg_thetaA, Real.sin_neg]; exact congrArg Neg.neg (sin_thetaIntersect ha hac₁),
    by rw [thetaB_eq_neg_thetaA, Real.tan_neg]; exact congrArg Neg.neg (tan_thetaIntersect ha hac₁)⟩

/-- Trigonometric evaluations at `\theta_D` and `\theta_C` for `0 < a < 2 c_2`. -/
theorem trig_thetaD_thetaC {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    Real.cos (thetaD c₂ a) = a / (2 * c₂) ∧
      Real.sin (thetaD c₂ a) = √(4 * c₂ ^ 2 - a ^ 2) / (2 * c₂) ∧
      Real.tan (thetaD c₂ a) = √(4 * c₂ ^ 2 - a ^ 2) / a ∧
      Real.cos (thetaC c₂ a) = a / (2 * c₂) ∧
      Real.sin (thetaC c₂ a) = -(√(4 * c₂ ^ 2 - a ^ 2) / (2 * c₂)) ∧
      Real.tan (thetaC c₂ a) = -(√(4 * c₂ ^ 2 - a ^ 2) / a) :=
  trig_thetaA_thetaB ha hac₂

/-- Strict positivity `0 < \theta_D` when `0 < a < 2 c_2`. -/
theorem thetaD_pos {c₂ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) : 0 < thetaD c₂ a :=
  (thetaIntersect_mem_Ioo ha hac₂).1

/-- Strict monotonicity `\theta_D < \theta_A` when `0 < a < 2 c_2` and `c_2 < c_1`. -/
theorem thetaD_lt_thetaA {c₂ c₁ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) (hc : c₂ < c₁) :
    thetaD c₂ a < thetaA c₁ a := by
  have hc₂ : 0 < c₂ := by linarith
  have hc₁ : 0 < c₁ := hc₂.trans hc
  exact Real.strictAntiOn_arccos
    ⟨by linarith [div_pos ha (by positivity : 0 < 2 * c₁)],
      ((div_lt_one (by positivity)).mpr (by linarith)).le⟩
    ⟨by linarith [div_pos ha (by positivity : 0 < 2 * c₂)],
      ((div_lt_one (by positivity)).mpr hac₂).le⟩
    (div_lt_div_of_pos_left ha (by positivity) (by linarith))

/-- Strict upper bound `\theta_A < \pi / 2` when `0 < a < 2 c_1`. -/
theorem thetaA_lt_pi_div_two {c₁ a : ℝ} (ha : 0 < a) (hac₁ : a < 2 * c₁) :
    thetaA c₁ a < Real.pi / 2 :=
  (thetaIntersect_mem_Ioo ha hac₁).2

/-- Combined ordering `0 < \theta_D < \theta_A < \pi / 2` for `0 < a < 2 c_2` and `c_2 < c_1`. -/
theorem thetaD_thetaA_order {c₂ c₁ a : ℝ} (ha : 0 < a) (hac₂ : a < 2 * c₂) (hc : c₂ < c₁) :
    0 < thetaD c₂ a ∧ thetaD c₂ a < thetaA c₁ a ∧ thetaA c₁ a < Real.pi / 2 :=
  ⟨thetaD_pos ha hac₂, thetaD_lt_thetaA ha hac₂ hc, thetaA_lt_pi_div_two ha (by linarith)⟩

/-- As `a \to 0^+`, `intersectPointPos c a \to (0, 0)` for `0 < c`. -/
theorem tendsto_intersectPointPos_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (intersectPointPos c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) := by
  have hcont : Continuous (intersectPointPos c) := by unfold intersectPointPos; fun_prop
  have hsqrt : √(4 * c ^ 2 - (0 : ℝ) ^ 2) = 2 * c := by
    rw [show 4 * c ^ 2 - (0 : ℝ) ^ 2 = (2 * c) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg zero_le_two hc.le)]
  have h0 : intersectPointPos c 0 = (0, 0) := by
    rw [intersectPointPos_def, hsqrt]; ext <;> field_simp [hc.ne']; ring
  exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `a \to 0^+`, `intersectPointNeg c a \to (0, 0)` for `0 < c`. -/
theorem tendsto_intersectPointNeg_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (intersectPointNeg c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) := by
  have hcont : Continuous (intersectPointNeg c) := by unfold intersectPointNeg; fun_prop
  have hsqrt : √(4 * c ^ 2 - (0 : ℝ) ^ 2) = 2 * c := by
    rw [show 4 * c ^ 2 - (0 : ℝ) ^ 2 = (2 * c) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg zero_le_two hc.le)]
  have h0 : intersectPointNeg c 0 = (0, 0) := by
    rw [intersectPointNeg_def, hsqrt]; ext <;> field_simp [hc.ne'] <;> ring
  exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `a \to 0^+`, `pointA c₁ a \to (0, 0)` (`0 < c₁`). -/
theorem tendsto_pointA {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (pointA c₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) :=
  tendsto_intersectPointPos_nhdsWithin_zero hc₁

/-- As `a \to 0^+`, `pointD c₂ a \to (0, 0)` (`0 < c₂`). -/
theorem tendsto_pointD {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (pointD c₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) :=
  tendsto_intersectPointPos_nhdsWithin_zero hc₂

/-- As `a \to 0^+`, `pointB c₁ a \to (0, 0)` (`0 < c₁`). -/
theorem tendsto_pointB {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (pointB c₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) :=
  tendsto_intersectPointNeg_nhdsWithin_zero hc₁

/-- As `a \to 0^+`, `pointC c₂ a \to (0, 0)` (`0 < c₂`). -/
theorem tendsto_pointC {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (pointC c₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, 0)) :=
  tendsto_intersectPointNeg_nhdsWithin_zero hc₂

/-- As `a \to 0^+`, `thetaIntersect c a \to \pi / 2` (`0 < c`). -/
theorem tendsto_thetaIntersect_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (thetaIntersect c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  have hcont : Continuous (thetaIntersect c) := by unfold thetaIntersect; fun_prop
  have hdiv : (0 : ℝ) / (2 * c) = 0 :=
    (div_eq_iff (mul_ne_zero two_ne_zero hc.ne')).mpr (zero_mul (2 * c)).symm
  have h0 : thetaIntersect c 0 = Real.pi / 2 := by rw [thetaIntersect_def, hdiv, Real.arccos_zero]
  exact (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `a \to 0^+`, `thetaA c₁ a \to \pi / 2` (`0 < c₁`). -/
theorem tendsto_thetaA {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (thetaA c₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
  tendsto_thetaIntersect_nhdsWithin_zero hc₁

/-- As `a \to 0^+`, `thetaD c₂ a \to \pi / 2` (`0 < c₂`). -/
theorem tendsto_thetaD {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (thetaD c₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
  tendsto_thetaIntersect_nhdsWithin_zero hc₂

/-- As `a \to 0^+`, `thetaB c₁ a \to -\pi / 2` (`0 < c₁`). -/
theorem tendsto_thetaB {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (thetaB c₁) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.pi / 2)) := by
  rw [neg_div]; exact (tendsto_thetaIntersect_nhdsWithin_zero hc₁).neg

/-- As `a \to 0^+`, `thetaC c₂ a \to -\pi / 2` (`0 < c₂`). -/
theorem tendsto_thetaC {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (thetaC c₂) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.pi / 2)) := by
  rw [neg_div]; exact (tendsto_thetaIntersect_nhdsWithin_zero hc₂).neg

/-- Signed tangent asymptotic `\tan(\theta(c, a)) - 2 c / a \to 0` as `a \to 0^+` for `0 < c`. -/
theorem tendsto_tan_thetaIntersect_sub_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a ↦ Real.tan (thetaIntersect c a) - 2 * c / a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun a ↦ -a / (√(4 * c ^ 2 - a ^ 2) + 2 * c)
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have hsq : 4 * c ^ 2 - (0 : ℝ) ^ 2 = (2 * c) ^ 2 := by ring
    have hsqrt : √(4 * c ^ 2 - (0 : ℝ) ^ 2) = 2 * c := by rw [hsq, Real.sqrt_sq (by positivity)]
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  refine ((hg0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * c)] with a ha
  rw [tan_thetaIntersect ha.1 ha.2]
  have hdisc : 0 ≤ 4 * c ^ 2 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hden : √(4 * c ^ 2 - a ^ 2) + 2 * c ≠ 0 := by positivity
  have ha_ne : a ≠ 0 := ha.1.ne'
  have hsq : √(4 * c ^ 2 - a ^ 2) ^ 2 = 4 * c ^ 2 - a ^ 2 := Real.sq_sqrt hdisc
  dsimp only [g]; field_simp; nlinarith

/-- Absolute-value tangent asymptotic `|\tan(\theta(c, a)) - 2 c / a| \to 0` as `a \to 0^+` for
`0 < c`. -/
theorem tendsto_abs_tan_thetaIntersect_sub_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a ↦ |Real.tan (thetaIntersect c a) - 2 * c / a|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa using (tendsto_tan_thetaIntersect_sub_nhdsWithin_zero hc).abs

/-- Outer-circle tangent asymptotic `|\tan \theta_A - 2 c_1 / a| \to 0` as `a \to 0^+`. -/
theorem tendsto_abs_tan_thetaA_sub {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun a ↦ |Real.tan (thetaA c₁ a) - 2 * c₁ / a|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_abs_tan_thetaIntersect_sub_nhdsWithin_zero hc₁

/-- Inner-circle tangent asymptotic `|\tan \theta_D - 2 c_2 / a| \to 0` as `a \to 0^+`. -/
theorem tendsto_abs_tan_thetaD_sub {c₂ : ℝ} (hc₂ : 0 < c₂) :
    Tendsto (fun a ↦ |Real.tan (thetaD c₂ a) - 2 * c₂ / a|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_abs_tan_thetaIntersect_sub_nhdsWithin_zero hc₂

/-! ### 4. Outward unit normals and general 2D Divergence Theorem on `\Omega_a(c_2, c_1)` -/

/-- Outward unit normal `((x_1 - c) / c, x_2 / c)` to `\Omega_a(c_2, c_1)` along the outer circle
`\psi_c = 1`. -/
def circleOutwardNormal (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := ((x.1 - c) / c, x.2 / c)
theorem circleOutwardNormal_def (c : ℝ) (x : ℝ × ℝ) :
    circleOutwardNormal c x = ((x.1 - c) / c, x.2 / c) := rfl

/-- Outward unit normal `(-(x_1 - c) / c, -x_2 / c)` to `\Omega_a(c_2, c_1)` along the inner
circle `\psi_c = 1`. -/
def innerCircleOutwardNormal (c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (-(x.1 - c) / c, -x.2 / c)
theorem innerCircleOutwardNormal_def (c : ℝ) (x : ℝ × ℝ) :
    innerCircleOutwardNormal c x = (-(x.1 - c) / c, -x.2 / c) := rfl

/-- Outward unit normal `(-x_1 / a, -x_2 / a)` to `\Omega_a(c_2, c_1)` along the puncturing disk
boundary `\partial B(0, a)` (pointing toward the origin). -/
def ballOutwardNormal (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (-x.1 / a, -x.2 / a)
theorem ballOutwardNormal_def (a : ℝ) (x : ℝ × ℝ) :
    ballOutwardNormal a x = (-x.1 / a, -x.2 / a) := rfl

/-- Along `circleCurve c θ` (`c \neq 0`), `circleOutwardNormal` equals
`(\cos(2\theta), \sin(2\theta))`. -/
@[simp]
theorem circleOutwardNormal_circleCurve {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    circleOutwardNormal c (circleCurve c θ) = (Real.cos (2 * θ), Real.sin (2 * θ)) := by
  ext
  · simp [circleOutwardNormal_def, circleCurve_def]; field_simp; ring
  · simp [circleOutwardNormal_def, circleCurve_def]; field_simp

/-- Along `circleCurve c θ` (`c \neq 0`), `innerCircleOutwardNormal` equals
`(-\cos(2\theta), -\sin(2\theta))`. -/
@[simp]
theorem innerCircleOutwardNormal_circleCurve {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    innerCircleOutwardNormal c (circleCurve c θ) = (-Real.cos (2 * θ), -Real.sin (2 * θ)) := by
  ext
  · simp [innerCircleOutwardNormal_def, circleCurve_def]; field_simp; ring
  · simp [innerCircleOutwardNormal_def, circleCurve_def]; field_simp

/-- Along `ballCurve a θ` (`a \neq 0`), `ballOutwardNormal` equals `(-\cos\theta, -\sin\theta)`. -/
@[simp]
theorem ballOutwardNormal_ballCurve {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    ballOutwardNormal a (ballCurve a θ) = (-Real.cos θ, -Real.sin θ) := by
  ext <;> simp [ballOutwardNormal_def, ballCurve_def] <;> field_simp

/-! #### Private polar-divergence and polar-trapezoid Green helpers -/

private def polarHalfPlane : Set (ℝ × ℝ) :=
  Set.Ioi 0 ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

private theorem isOpen_polarHalfPlane : IsOpen polarHalfPlane := isOpen_Ioi.prod isOpen_Ioo

private theorem mapsTo_polarCoord_symm_rightHalfPlane :
    MapsTo polarCoord.symm polarHalfPlane {x : ℝ × ℝ | 0 < x.1} := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩; exact mul_pos hr (Real.cos_pos_of_mem_Ioo hθ)

private theorem contDiff_polarCoord_symm {n : WithTop ℕ∞} :
    ContDiff ℝ n polarCoord.symm := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)); fun_prop

private def polarFluxR (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * ((X (polarCoord.symm p)).1 * Real.cos p.2 + (X (polarCoord.symm p)).2 * Real.sin p.2)

private def polarFluxTheta (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  -(X (polarCoord.symm p)).1 * Real.sin p.2 + (X (polarCoord.symm p)).2 * Real.cos p.2

private theorem contDiffOn_polarFluxR {X : ℝ × ℝ → ℝ × ℝ}
    (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1}) :
    ContDiffOn ℝ 1 (polarFluxR X) polarHalfPlane := by
  have hcomp := hX.comp contDiff_polarCoord_symm.contDiffOn mapsTo_polarCoord_symm_rightHalfPlane
  exact contDiffOn_fst.mul
    (((contDiff_fst.contDiffOn.comp hcomp (mapsTo_univ _ _)).mul
        (Real.contDiff_cos.comp contDiff_snd).contDiffOn).add
      ((contDiff_snd.contDiffOn.comp hcomp (mapsTo_univ _ _)).mul
        (Real.contDiff_sin.comp contDiff_snd).contDiffOn))

private theorem contDiffOn_polarFluxTheta {X : ℝ × ℝ → ℝ × ℝ}
    (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1}) :
    ContDiffOn ℝ 1 (polarFluxTheta X) polarHalfPlane := by
  have hcomp := hX.comp contDiff_polarCoord_symm.contDiffOn mapsTo_polarCoord_symm_rightHalfPlane
  exact ((contDiff_fst.contDiffOn.comp hcomp (mapsTo_univ _ _)).neg.mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn).add
    ((contDiff_snd.contDiffOn.comp hcomp (mapsTo_univ _ _)).mul
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn)

private theorem polarDiv_identity {X : ℝ × ℝ → ℝ × ℝ}
    (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1}) {p : ℝ × ℝ} (hp : p ∈ polarHalfPlane) :
    fderiv ℝ (polarFluxR X) p (1, 0) + fderiv ℝ (polarFluxTheta X) p (0, 1) =
      p.1 * ((fderiv ℝ X (polarCoord.symm p) (1, 0)).1 +
        (fderiv ℝ X (polarCoord.symm p) (0, 1)).2) := by
  have hx_open : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hx_mem := mapsTo_polarCoord_symm_rightHalfPlane hp
  let L := fderiv ℝ X (polarCoord.symm p)
  have hfX : HasFDerivAt X L (polarCoord.symm p) :=
    ((hX.contDiffAt (hx_open.mem_nhds hx_mem)).differentiableAt one_ne_zero).hasFDerivAt
  have hX_pol := hfX.comp p (hasFDerivAt_polarCoord_symm p)
  have hX₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hX_pol
  have hX₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hX_pol
  have π₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have π₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have hcos := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p π₂
  have hsin := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p π₂
  have hPr := (π₁.mul ((hX₁.mul hcos).add (hX₂.mul hsin))).fderiv
  have hPθ := ((hX₁.neg.mul hsin).add (hX₂.mul hcos)).fderiv
  change fderiv ℝ (polarFluxR X) p = _ at hPr
  change fderiv ℝ (polarFluxTheta X) p = _ at hPθ
  rw [hPr, hPθ]
  have hfd_r : fderivPolarCoordSymm p (1, 0) = Real.cos p.2 • (1, 0) + Real.sin p.2 • (0, 1) := by
    ext <;> simp [fderivPolarCoordSymm, Matrix.toLin_finTwoProd_apply]
  have hfd_θ : fderivPolarCoordSymm p (0, 1) =
      (-p.1 * Real.sin p.2) • (1, 0) + (p.1 * Real.cos p.2) • (0, 1) := by
    ext <;> simp [fderivPolarCoordSymm, Matrix.toLin_finTwoProd_apply]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.add_apply,
    Pi.mul_apply, Pi.neg_apply, hfd_r, hfd_θ, map_add, map_smul, smul_eq_mul]
  have htrig := Real.cos_sq_add_sin_sq p.2
  dsimp only [L]
  linear_combination p.1 * ((fderiv ℝ X (polarCoord.symm p) (1, 0)).1 +
    (fderiv ℝ X (polarCoord.symm p) (0, 1)).2) * htrig

private theorem clm_det_finTwoProd (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) L.toLinearMap,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr]

private def trapezoidMap (ρ₁ ρ₂ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - q.1) * ρ₁ q.2 + q.1 * ρ₂ q.2, q.2)

private def trapezoidFDeriv (ρ₁ ρ₂ : ℝ → ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ρ₂ q.2 - ρ₁ q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((1 - q.1) * deriv ρ₁ q.2 + q.1 * deriv ρ₂ q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasFDerivAt_trapezoidMap {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁)
    (hρ₂ : ContDiff ℝ 2 ρ₂) (q : ℝ × ℝ) :
    HasFDerivAt (trapezoidMap ρ₁ ρ₂) (trapezoidFDeriv ρ₁ ρ₂ q) q := by
  have π₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
  have π₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
  have hd₁ := ((hρ₁.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt q π₂
  have hd₂ := ((hρ₂.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt q π₂
  refine (((((hasFDerivAt_const (1 : ℝ) q).sub π₁).mul hd₁).add
    (π₁.mul hd₂)).prodMk π₂).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨ds, dθ⟩
  ext
  · simp [trapezoidFDeriv]; ring
  · simp [trapezoidFDeriv]

private theorem det_trapezoidFDeriv (ρ₁ ρ₂ : ℝ → ℝ) (q : ℝ × ℝ) :
    (trapezoidFDeriv ρ₁ ρ₂ q).det = ρ₂ q.2 - ρ₁ q.2 := by
  rw [clm_det_finTwoProd]; simp [trapezoidFDeriv]

private theorem integral_trapezoid_fderiv_add {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F₁ F₂ : ℝ × ℝ → ℝ} (hF₁ : ContDiffOn ℝ 1 F₁ U) (hF₂ : ContDiffOn ℝ 1 F₂ U)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : ContDiff ℝ 2 ρ₁) (hρ₂ : ContDiff ℝ 2 ρ₂)
    {α β : ℝ} (hαβ : α ≤ β) (hle : ∀ θ ∈ Set.Ioo α β, ρ₁ θ < ρ₂ θ)
    (hU_sub : ∀ q ∈ Set.Icc ((0 : ℝ), α) (1, β), trapezoidMap ρ₁ ρ₂ q ∈ U) :
    ∫ p in {p : ℝ × ℝ | p.2 ∈ Set.Ioo α β ∧ ρ₁ p.2 < p.1 ∧ p.1 < ρ₂ p.2},
        (fderiv ℝ F₁ p (1, 0) + fderiv ℝ F₂ p (0, 1)) =
      (∫ s in (0 : ℝ)..1, -F₂ (trapezoidMap ρ₁ ρ₂ (s, α)) * (ρ₂ α - ρ₁ α)) +
        (∫ θ in α..β, (F₁ (ρ₂ θ, θ) - F₂ (ρ₂ θ, θ) * deriv ρ₂ θ)) -
        (∫ s in (0 : ℝ)..1, -F₂ (trapezoidMap ρ₁ ρ₂ (s, β)) * (ρ₂ β - ρ₁ β)) -
        (∫ θ in α..β, (F₁ (ρ₁ θ, θ) - F₂ (ρ₁ θ, θ) * deriv ρ₁ θ)) := by
  let Φ := trapezoidMap ρ₁ ρ₂
  have hΦ_cd : ContDiff ℝ 2 Φ := by unfold Φ trapezoidMap; fun_prop
  let R_open : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo α β
  have hR_meas : MeasurableSet R_open := measurableSet_Ioo.prod measurableSet_Ioo
  have hΦ_inj : InjOn Φ R_open := by
    rintro ⟨s₁, θ₁⟩ ⟨_, hθ₁⟩ ⟨s₂, θ₂⟩ ⟨_, _⟩ heq
    simp only [Φ, trapezoidMap, Prod.mk.injEq] at heq
    rcases heq with ⟨hr, rfl⟩
    exact Prod.ext (by nlinarith [hle θ₁ hθ₁]) rfl
  have hΦ_img : Φ '' R_open =
      {p : ℝ × ℝ | p.2 ∈ Set.Ioo α β ∧ ρ₁ p.2 < p.1 ∧ p.1 < ρ₂ p.2} := by
    ext ⟨r, θ⟩
    simp only [mem_image, R_open, mem_prod, mem_Ioo, mem_ofPred_eq, Φ, trapezoidMap, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨s, θ', ⟨⟨hs0, hs1⟩, hθ'⟩, ⟨rfl, rfl⟩⟩
      exact ⟨hθ', by nlinarith [hle θ' hθ'], by nlinarith [hle θ' hθ']⟩
    · rintro ⟨hθ, hr1, hr2⟩
      have hdiff : 0 < ρ₂ θ - ρ₁ θ := sub_pos.mpr (hle θ hθ)
      exact ⟨(r - ρ₁ θ) / (ρ₂ θ - ρ₁ θ), θ, ⟨⟨div_pos (sub_pos.mpr hr1) hdiff,
        (div_lt_one hdiff).mpr (sub_lt_sub_right hr2 _)⟩, hθ⟩, by field_simp; ring, rfl⟩
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure (ℝ × ℝ)))
    hR_meas (fun q _ ↦ (hasFDerivAt_trapezoidMap hρ₁ hρ₂ q).hasFDerivWithinAt) hΦ_inj
    (fun p ↦ fderiv ℝ F₁ p (1, 0) + fderiv ℝ F₂ p (0, 1))
  rw [hΦ_img] at hcov
  have hR_ae : R_open =ᵐ[volume] Set.Icc ((0 : ℝ), α) (1, β) := by
    rw [Set.Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hcov_pos : ∫ q in R_open, |(trapezoidFDeriv ρ₁ ρ₂ q).det| •
      (fderiv ℝ F₁ (Φ q) (1, 0) + fderiv ℝ F₂ (Φ q) (0, 1)) =
      ∫ q in Set.Icc ((0 : ℝ), α) (1, β), (ρ₂ q.2 - ρ₁ q.2) *
        (fderiv ℝ F₁ (Φ q) (1, 0) + fderiv ℝ F₂ (Φ q) (0, 1)) := by
    rw [← setIntegral_congr_set hR_ae]
    exact setIntegral_congr_fun hR_meas fun q hq ↦ by
      rw [det_trapezoidFDeriv, abs_of_pos (sub_pos.mpr (hle q.2 hq.2)), smul_eq_mul]
  rw [hcov, hcov_pos]
  let W : Set (ℝ × ℝ) := Φ ⁻¹' U
  have hW_open : IsOpen W := hU.preimage hΦ_cd.continuous
  let fs : ℝ × ℝ → ℝ := fun q ↦ -F₂ (Φ q) * (ρ₂ q.2 - ρ₁ q.2)
  let ft : ℝ × ℝ → ℝ := fun q ↦
    F₁ (Φ q) - F₂ (Φ q) * ((1 - q.1) * deriv ρ₁ q.2 + q.1 * deriv ρ₂ q.2)
  have hdρ₁_cd : ContDiff ℝ 1 (deriv ρ₁) := hρ₁.deriv'
  have hdρ₂_cd : ContDiff ℝ 1 (deriv ρ₂) := hρ₂.deriv'
  have hF₁Φ := hF₁.comp (hΦ_cd.of_le (by norm_num)).contDiffOn (mapsTo_preimage Φ U)
  have hF₂Φ := hF₂.comp (hΦ_cd.of_le (by norm_num)).contDiffOn (mapsTo_preimage Φ U)
  have hfs : ContDiffOn ℝ 1 fs W :=
    hF₂Φ.neg.mul (((hρ₂.of_le (by norm_num)).comp contDiff_snd).contDiffOn.sub
      ((hρ₁.of_le (by norm_num)).comp contDiff_snd).contDiffOn)
  have hft : ContDiffOn ℝ 1 ft W :=
    hF₁Φ.sub (hF₂Φ.mul
      (((contDiffOn_const.sub contDiffOn_fst).mul (hdρ₁_cd.comp contDiff_snd).contDiffOn).add
        (contDiffOn_fst.mul (hdρ₂_cd.comp contDiff_snd).contDiffOn)))
  have hcurl : ∀ q ∈ Set.Icc ((0 : ℝ), α) (1, β),
      (ρ₂ q.2 - ρ₁ q.2) * (fderiv ℝ F₁ (Φ q) (1, 0) + fderiv ℝ F₂ (Φ q) (0, 1)) =
        fderiv ℝ ft q (1, 0) - fderiv ℝ fs q (0, 1) := by
    intro q hq
    have hUq : Φ q ∈ U := hU_sub q hq
    have hdF₁ := ((hF₁.contDiffAt (hU.mem_nhds hUq)).differentiableAt one_ne_zero).hasFDerivAt
    have hdF₂ := ((hF₂.contDiffAt (hU.mem_nhds hUq)).differentiableAt one_ne_zero).hasFDerivAt
    have π₁ := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
    have π₂ := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
    have hΦ_q := hasFDerivAt_trapezoidMap hρ₁ hρ₂ q
    have hdF₁_q := hdF₁.comp q hΦ_q
    have hdF₂_q := hdF₂.comp q hΦ_q
    have hdρ₁_q := ((hρ₁.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt
      q π₂
    have hdρ₂_q := ((hρ₂.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt
      q π₂
    have hddρ₁_q := ((hdρ₁_cd.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      |>.comp_hasFDerivAt q π₂
    have hddρ₂_q := ((hdρ₂_cd.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      |>.comp_hasFDerivAt q π₂
    have hfs_f := (hdF₂_q.neg.mul (hdρ₂_q.sub hdρ₁_q)).fderiv
    have hft_f := (hdF₁_q.sub (hdF₂_q.mul
      ((((hasFDerivAt_const (1 : ℝ) q).sub π₁).mul hddρ₁_q).add (π₁.mul hddρ₂_q)))).fderiv
    change fderiv ℝ fs q = _ at hfs_f
    change fderiv ℝ ft q = _ at hft_f
    rw [hft_f, hfs_f]
    have hT_s : trapezoidFDeriv ρ₁ ρ₂ q (1, 0) = (ρ₂ q.2 - ρ₁ q.2) • (1, 0) := by
      ext <;> simp [trapezoidFDeriv]
    have hT_θ : trapezoidFDeriv ρ₁ ρ₂ q (0, 1) =
        ((1 - q.1) * deriv ρ₁ q.2 + q.1 * deriv ρ₂ q.2) • (1, 0) + (0, 1) := by
      ext <;> simp [trapezoidFDeriv]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, zero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
      hT_s, hT_θ, map_add, map_smul, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hcurl,
    TauCeti.integral_fderiv_sub_fderiv_Icc hW_open hfs hft ⟨zero_le_one, hαβ⟩ hU_sub]
  have hft1 : ∀ θ, ft (1, θ) = F₁ (ρ₂ θ, θ) - F₂ (ρ₂ θ, θ) * deriv ρ₂ θ := fun θ ↦ by
    simp [ft, Φ, trapezoidMap]
  have hft0 : ∀ θ, ft (0, θ) = F₁ (ρ₁ θ, θ) - F₂ (ρ₁ θ, θ) * deriv ρ₁ θ := fun θ ↦ by
    simp [ft, Φ, trapezoidMap]
  simp_rw [hft1, hft0]; rfl

private theorem cos_pos_iff_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.cos θ ↔ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨fun hcos ↦ ⟨?_, ?_⟩, Real.cos_pos_of_mem_Ioo⟩
  · by_contra hle; push Not at hle
    have hnonpos := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ)
      (by linarith) (by linarith [hθ.1, Real.pi_pos])
    rw [Real.cos_neg] at hnonpos; linarith
  · by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hθ.2, Real.pi_pos])]

private theorem cos_gt_iff_mem_Ioo_thetaIntersect {c a θ : ℝ} (ha : 0 < a) (hac : a < 2 * c)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    a < 2 * c * Real.cos θ ↔ θ ∈ Set.Ioo (-thetaIntersect c a) (thetaIntersect c a) := by
  have h2c : 0 < 2 * c := by linarith
  have hθ_int := thetaIntersect_mem_Ioo ha hac
  have habs_mem : |θ| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg θ, by linarith [abs_lt.mpr hθ, Real.pi_pos]⟩
  have hti_mem : thetaIntersect c a ∈ Set.Icc 0 Real.pi :=
    ⟨hθ_int.1.le, by linarith [hθ_int.2, Real.pi_pos]⟩
  have h1 : a < 2 * c * Real.cos θ ↔ Real.cos (thetaIntersect c a) < Real.cos |θ| := by
    rw [cos_thetaIntersect ha hac, Real.cos_abs, div_lt_iff₀ h2c, mul_comm]
  rw [h1, Real.strictAntiOn_cos.lt_iff_gt hti_mem habs_mem, abs_lt, mem_Ioo]

private theorem polarPreimage_omegaPunctured {c₂ c₁ a : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (ha : 0 < a) (hac₂ : a < 2 * c₂) :
    polarCoord.target ∩ polarCoord.symm ⁻¹' omegaPunctured c₂ c₁ a =
      {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-thetaA c₁ a) (thetaA c₁ a) ∧
        max a (2 * c₂ * Real.cos p.2) < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2} := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hac₁ : a < 2 * c₁ := by linarith
  ext ⟨r, θ⟩
  simp only [polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_preimage,
    mem_omegaPunctured, mem_lensRegion_iff_circleParam hc₂ hc, polarCoord_symm_apply,
    circleParam_def, mem_ofPred_eq, max_lt_iff, thetaA_def]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  constructor
  · rintro ⟨⟨hr, hθ_pi⟩, ⟨hx₁, hp₂, hp₁⟩, ha_lt⟩
    have hθ_half := (cos_pos_iff_mem_Ioo_of_mem_Ioo hθ_pi).mp (pos_of_mul_pos_right hx₁ hr.le)
    rw [hsq] at hp₂ hp₁ ha_lt
    have hr_gt_a : a < r := lt_of_pow_lt_pow_left₀ 2 hr.le ha_lt
    have hr_gt_c₂ : 2 * c₂ * Real.cos θ < r := by rw [lt_div_iff₀ (by positivity)] at hp₂; nlinarith
    have hr_lt_c₁ : r < 2 * c₁ * Real.cos θ := by rw [div_lt_iff₀ (by positivity)] at hp₁; nlinarith
    exact ⟨(cos_gt_iff_mem_Ioo_thetaIntersect ha hac₁ hθ_half).mp (hr_gt_a.trans hr_lt_c₁),
      ⟨hr_gt_a, hr_gt_c₂⟩, hr_lt_c₁⟩
  · rintro ⟨hθ_A, ⟨hr_gt_a, hr_gt_c₂⟩, hr_lt_c₁⟩
    have hθ_int := thetaIntersect_mem_Ioo ha hac₁
    have hθ_half : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ_A.1, hθ_int.2], by linarith [hθ_A.2, hθ_int.2]⟩
    have hr : 0 < r := ha.trans hr_gt_a
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_half
    have hx₁ : 0 < r * Real.cos θ := mul_pos hr hcos_pos
    rw [hsq]
    exact ⟨⟨hr, ⟨by linarith [hθ_half.1, Real.pi_pos], by linarith [hθ_half.2, Real.pi_pos]⟩⟩,
      ⟨hx₁, (lt_div_iff₀ (by positivity)).mpr (by nlinarith),
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩,
      pow_lt_pow_left₀ hr_gt_a ha.le two_ne_zero⟩

private theorem measurableSet_polarSlice (α β : ℝ) (ρ₁ ρ₂ : ℝ → ℝ)
    (h₁ : Continuous ρ₁) (h₂ : Continuous ρ₂) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo α β ∧ ρ₁ p.2 < p.1 ∧ p.1 < ρ₂ p.2} := by
  have hsnd : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
  have hfst : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
  exact ((isOpen_Ioo (a := α) (b := β) |>.preimage hsnd).inter
    ((isOpen_lt (h₁.comp hsnd) hfst).inter (isOpen_lt hfst (h₂.comp hsnd)))).measurableSet

private theorem integral_omegaPunctured_eq_trapezoids {X : ℝ × ℝ → ℝ × ℝ} {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂)
    (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1}) :
    ∫ x in omegaPunctured c₂ c₁ a, ((fderiv ℝ X x (1, 0)).1 + (fderiv ℝ X x (0, 1)).2) =
      (∫ p in {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-thetaA c₁ a) (-thetaD c₂ a) ∧
          a < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2},
          (fderiv ℝ (polarFluxR X) p (1, 0) + fderiv ℝ (polarFluxTheta X) p (0, 1))) +
        (∫ p in {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-thetaD c₂ a) (thetaD c₂ a) ∧
          2 * c₂ * Real.cos p.2 < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2},
          (fderiv ℝ (polarFluxR X) p (1, 0) + fderiv ℝ (polarFluxTheta X) p (0, 1))) +
        (∫ p in {p : ℝ × ℝ | p.2 ∈ Set.Ioo (thetaD c₂ a) (thetaA c₁ a) ∧
          a < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2},
          (fderiv ℝ (polarFluxR X) p (1, 0) + fderiv ℝ (polarFluxTheta X) p (0, 1))) := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hord := thetaD_thetaA_order ha hac₂ hc
  rw [thetaD_def, thetaA_def] at hord ⊢
  set θA := thetaIntersect c₁ a
  set θD := thetaIntersect c₂ a
  let divX : ℝ × ℝ → ℝ := fun x ↦ (fderiv ℝ X x (1, 0)).1 + (fderiv ℝ X x (0, 1)).2
  let g : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (polarFluxR X) p (1, 0) +
    fderiv ℝ (polarFluxTheta X) p (0, 1)
  let S_pol : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-θA) θA ∧
    max a (2 * c₂ * Real.cos p.2) < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2}
  have hS_sub_half : S_pol ⊆ polarHalfPlane := fun ⟨_, θ⟩ ⟨hθ, hr1, _⟩ ↦
    ⟨ha.trans ((le_max_left _ _).trans_lt hr1),
      ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩⟩
  have hS_sub_target : S_pol ⊆ polarCoord.target := fun p hp ↦
    ⟨(hS_sub_half hp).1, ⟨by linarith [(hS_sub_half hp).2.1, Real.pi_pos],
      by linarith [(hS_sub_half hp).2.2, Real.pi_pos]⟩⟩
  have hS_meas : MeasurableSet S_pol :=
    measurableSet_polarSlice (-θA) θA (fun θ ↦ max a (2 * c₂ * Real.cos θ))
      (fun θ ↦ 2 * c₁ * Real.cos θ) (by fun_prop) (by fun_prop)
  have hpolar_cov : ∫ x in omegaPunctured c₂ c₁ a, divX x = ∫ p in S_pol, g p := by
    rw [← integral_indicator (isOpen_omegaPunctured c₂ c₁ a).measurableSet,
      ← integral_comp_polarCoord_symm]
    have hpre := polarPreimage_omegaPunctured hc₂ hc ha hac₂
    rw [thetaA_def] at hpre
    have hind : EqOn (fun p : ℝ × ℝ ↦ p.1 • (omegaPunctured c₂ c₁ a).indicator divX
        (polarCoord.symm p))
        (S_pol.indicator (fun p : ℝ × ℝ ↦ p.1 * divX (polarCoord.symm p))) polarCoord.target := by
      intro p hp; dsimp only
      have hiff : polarCoord.symm p ∈ omegaPunctured c₂ c₁ a ↔ p ∈ S_pol := by
        constructor
        · intro hmem
          have h' : p ∈ polarCoord.target ∩ polarCoord.symm ⁻¹' omegaPunctured c₂ c₁ a := ⟨hp, hmem⟩
          rwa [hpre] at h'
        · intro hpS
          have h' : p ∈ polarCoord.target ∩ polarCoord.symm ⁻¹' omegaPunctured c₂ c₁ a := by
            rwa [hpre]
          exact h'.2
      by_cases hpS : p ∈ S_pol
      · rw [indicator_of_mem (hiff.mpr hpS), indicator_of_mem hpS, smul_eq_mul]
      · rw [indicator_of_notMem (fun h ↦ hpS (hiff.mp h)), indicator_of_notMem hpS, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hind,
      setIntegral_indicator hS_meas, inter_eq_self_of_subset_right hS_sub_target]
    exact setIntegral_congr_fun hS_meas fun p hp ↦ (polarDiv_identity hX (hS_sub_half hp)).symm
  rw [hpolar_cov]
  let T₁ : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioo (-θA) (-θD) ∧ a < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2}
  let T₂ : Set (ℝ × ℝ) :=
    {p | p.2 ∈ Set.Ioo (-θD) θD ∧ 2 * c₂ * Real.cos p.2 < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2}
  let T₃ : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioo θD θA ∧ a < p.1 ∧ p.1 < 2 * c₁ * Real.cos p.2}
  have hT₂_meas : MeasurableSet T₂ := measurableSet_polarSlice (-θD) θD
    (fun θ ↦ 2 * c₂ * Real.cos θ) (fun θ ↦ 2 * c₁ * Real.cos θ) (by fun_prop) (by fun_prop)
  have hT₃_meas : MeasurableSet T₃ := measurableSet_polarSlice θD θA
    (fun _ ↦ a) (fun θ ↦ 2 * c₁ * Real.cos θ) (by fun_prop) (by fun_prop)
  let K : Set (ℝ × ℝ) := Set.Icc a (2 * c₁) ×ˢ Set.Icc (-θA) θA
  have hK_sub : K ⊆ polarHalfPlane := fun ⟨_, θ⟩ ⟨hr, hθ⟩ ↦
    ⟨ha.trans_le hr.1, ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩⟩
  have hg_cont : ContinuousOn g polarHalfPlane :=
    (((contDiffOn_polarFluxR hX).continuousOn_fderiv_of_isOpen isOpen_polarHalfPlane
      le_rfl).clm_apply continuousOn_const).add
      (((contDiffOn_polarFluxTheta hX).continuousOn_fderiv_of_isOpen isOpen_polarHalfPlane
        le_rfl).clm_apply continuousOn_const)
  have hg_intK : IntegrableOn g K :=
    (hg_cont.mono hK_sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hT₁_sub_S : T₁ ⊆ S_pol := fun ⟨_, θ⟩ ⟨hθ, hr1, hr2⟩ ↦ by
    have hle_a : 2 * c₂ * Real.cos θ ≤ a := not_lt.mp fun hgt ↦ by
      have hm := (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₂
        ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.1, hord.2.2]⟩).mp hgt
      linarith [hm.1, hθ.2]
    exact ⟨⟨hθ.1, by linarith [hθ.2, hord.1, hord.2.1]⟩, (max_eq_left hle_a).symm ▸ hr1, hr2⟩
  have hT₂_sub_S : T₂ ⊆ S_pol := fun ⟨_, θ⟩ ⟨hθ, hr1, hr2⟩ ↦ by
    have hgt_a : a < 2 * c₂ * Real.cos θ := (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₂
      ⟨by linarith [hθ.1, hord.2.1, hord.2.2], by linarith [hθ.2, hord.2.1, hord.2.2]⟩).mpr hθ
    exact ⟨⟨by linarith [hθ.1, hord.2.1], by linarith [hθ.2, hord.2.1]⟩,
      (max_eq_right hgt_a.le).symm ▸ hr1, hr2⟩
  have hT₃_sub_S : T₃ ⊆ S_pol := fun ⟨_, θ⟩ ⟨hθ, hr1, hr2⟩ ↦ by
    have hle_a : 2 * c₂ * Real.cos θ ≤ a := not_lt.mp fun hgt ↦ by
      have hm := (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₂
        ⟨by linarith [hθ.1, hord.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩).mp hgt
      linarith [hm.2, hθ.1]
    exact ⟨⟨by linarith [hθ.1, hord.1, hord.2.1], hθ.2⟩, (max_eq_left hle_a).symm ▸ hr1, hr2⟩
  have hS_sub_K : S_pol ⊆ K := fun ⟨_, θ⟩ ⟨hθ, hr1, hr2⟩ ↦
    ⟨⟨((le_max_left _ _).trans_lt hr1).le,
      hr2.le.trans (mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ))⟩,
      ⟨hθ.1.le, hθ.2.le⟩⟩
  have hS_ae : T₁ ∪ T₂ ∪ T₃ =ᵐ[volume] S_pol := by
    have hsub : T₁ ∪ T₂ ∪ T₃ ⊆ S_pol := union_subset (union_subset hT₁_sub_S hT₂_sub_S) hT₃_sub_S
    have hdiff_sub : S_pol \ (T₁ ∪ T₂ ∪ T₃) ⊆
        (univ ×ˢ ({-θD} : Set ℝ)) ∪ (univ ×ˢ ({θD} : Set ℝ)) := by
      rintro ⟨r, θ⟩ ⟨⟨hθ, hr1, hr2⟩, hnot⟩
      rcases lt_trichotomy θ (-θD) with hlt | rfl | hgt
      · exact False.elim (hnot (Or.inl (Or.inl ⟨⟨hθ.1, hlt⟩, (le_max_left _ _).trans_lt hr1, hr2⟩)))
      · exact Or.inl ⟨trivial, rfl⟩
      · rcases lt_trichotomy θ θD with hlt2 | rfl | hgt2
        · exfalso
          have hgt_a := (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₂
            ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩).mpr ⟨hgt, hlt2⟩
          rw [max_eq_right hgt_a.le] at hr1
          exact hnot (Or.inl (Or.inr ⟨⟨hgt, hlt2⟩, hr1, hr2⟩))
        · exact Or.inr ⟨trivial, rfl⟩
        · exact False.elim (hnot (Or.inr ⟨⟨hgt2, hθ.2⟩, (le_max_left _ _).trans_lt hr1, hr2⟩))
    have hline_null : ∀ t : ℝ, volume ((univ : Set ℝ) ×ˢ ({t} : Set ℝ)) = 0 := fun t ↦ by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hempty : (T₁ ∪ T₂ ∪ T₃) \ S_pol = ∅ := by
      ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hx ↦ hsub hx
    refine ae_eq_set.mpr ⟨?_, measure_mono_null hdiff_sub
      (measure_union_null (hline_null (-θD)) (hline_null θD))⟩
    rw [hempty, measure_empty]
  have hdisj₁₂ : Disjoint T₁ T₂ :=
    disjoint_left.mpr fun p hp1 hp2 ↦ lt_irrefl p.2 (hp1.1.2.trans hp2.1.1)
  have hdisj₁₂_₃ : Disjoint (T₁ ∪ T₂) T₃ := disjoint_left.mpr fun p hp12 hp3 ↦ by
    rcases hp12 with hp1 | hp2
    · linarith [hp1.1.2, hp3.1.1, hord.1]
    · exact lt_irrefl p.2 (hp2.1.2.trans hp3.1.1)
  rw [← setIntegral_congr_set hS_ae,
    setIntegral_union hdisj₁₂_₃ hT₃_meas
      (hg_intK.mono_set (union_subset (hT₁_sub_S.trans hS_sub_K) (hT₂_sub_S.trans hS_sub_K)))
      (hg_intK.mono_set (hT₃_sub_S.trans hS_sub_K)),
    setIntegral_union hdisj₁₂ hT₂_meas
      (hg_intK.mono_set (hT₁_sub_S.trans hS_sub_K))
      (hg_intK.mono_set (hT₂_sub_S.trans hS_sub_K))]

private theorem circleFlux_integrand_eq {X : ℝ × ℝ → ℝ × ℝ} {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    polarFluxR X (2 * c * Real.cos θ, θ) -
        polarFluxTheta X (2 * c * Real.cos θ, θ) * deriv (fun t ↦ 2 * c * Real.cos t) θ =
      ((X (circleCurve c θ)).1 * (circleOutwardNormal c (circleCurve c θ)).1 +
        (X (circleCurve c θ)).2 * (circleOutwardNormal c (circleCurve c θ)).2) * (2 * c) := by
  have hpt : polarCoord.symm (2 * c * Real.cos θ, θ) = circleCurve c θ := by
    rw [circleCurve_eq_two_mul_cos]
    ext
    · simp [polarCoord_symm_apply]; ring
    · simp [polarCoord_symm_apply]
  have hder : deriv (fun t ↦ 2 * c * Real.cos t) θ = -(2 * c * Real.sin θ) := by
    rw [((Real.hasDerivAt_cos θ).const_mul (2 * c)).deriv, mul_neg]
  rw [polarFluxR, polarFluxTheta, hpt, hder, circleOutwardNormal_circleCurve hc,
    Real.cos_two_mul', Real.sin_two_mul]
  ring

private theorem innerCircleFlux_integrand_eq {X : ℝ × ℝ → ℝ × ℝ} {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    -(polarFluxR X (2 * c * Real.cos θ, θ) -
        polarFluxTheta X (2 * c * Real.cos θ, θ) * deriv (fun t ↦ 2 * c * Real.cos t) θ) =
      ((X (circleCurve c θ)).1 * (innerCircleOutwardNormal c (circleCurve c θ)).1 +
        (X (circleCurve c θ)).2 * (innerCircleOutwardNormal c (circleCurve c θ)).2) * (2 * c) := by
  rw [circleFlux_integrand_eq hc, circleOutwardNormal_circleCurve hc,
    innerCircleOutwardNormal_circleCurve hc]
  ring

private theorem ballFlux_integrand_eq {X : ℝ × ℝ → ℝ × ℝ} {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    -(polarFluxR X (a, θ) - polarFluxTheta X (a, θ) * deriv (fun _ : ℝ ↦ a) θ) =
      ((X (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
        (X (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a := by
  have hpt : polarCoord.symm (a, θ) = ballCurve a θ := rfl
  rw [deriv_const, mul_zero, sub_zero, polarFluxR, hpt, ballOutwardNormal_ballCurve ha]
  ring

/-- **Outward Boundary Flux Divergence Theorem on `\Omega_a(c_2, c_1)`.**
For any `C^1` planar vector field `X : \mathbb{R}^2 \to \mathbb{R}^2` on the open right half-plane
`\{x \mid 0 < x_1\}` and geometric parameters `0 < c_2 < c_1` and `0 < a < 2 c_2`, the integral of
`\mathrm{div}\, X` over the punctured lens `omegaPunctured c₂ c₁ a` equals the sum of the outward
normal flux line integrals along the outer circle arc (`\theta \in [\theta_B, \theta_A]`), inner
circle arc (`\theta \in [\theta_C, \theta_D]`), upper ball arc (`\theta \in [\theta_D, \theta_A]`),
and lower ball arc (`\theta \in [\theta_B, \theta_C]`). -/
theorem integral_planarDiv_omegaPunctured
    {X : ℝ × ℝ → ℝ × ℝ} {c₂ c₁ a : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ < c₁) (ha : 0 < a) (hac₂ : a < 2 * c₂)
    (hX : ContDiffOn ℝ 1 X {x : ℝ × ℝ | 0 < x.1}) :
    ∫ x in omegaPunctured c₂ c₁ a, ((fderiv ℝ X x (1, 0)).1 + (fderiv ℝ X x (0, 1)).2) =
      (∫ θ in thetaB c₁ a..thetaA c₁ a,
        ((X (circleCurve c₁ θ)).1 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).1 +
          (X (circleCurve c₁ θ)).2 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).2) * (2 * c₁)) +
      (∫ θ in thetaC c₂ a..thetaD c₂ a,
        ((X (circleCurve c₂ θ)).1 * (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).1 +
          (X (circleCurve c₂ θ)).2 * (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).2) *
            (2 * c₂)) +
      (∫ θ in thetaD c₂ a..thetaA c₁ a,
        ((X (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
          (X (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a) +
      (∫ θ in thetaB c₁ a..thetaC c₂ a,
        ((X (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
          (X (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a) := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hac₁ : a < 2 * c₁ := by linarith
  have hord := thetaD_thetaA_order ha hac₂ hc
  rw [integral_omegaPunctured_eq_trapezoids hc₂ hc ha hac₂ hX, thetaB_eq_neg_thetaA,
    thetaC_eq_neg_thetaD]
  rw [thetaA_def, thetaD_def] at hord ⊢
  set θA := thetaIntersect c₁ a
  set θD := thetaIntersect c₂ a
  let ρ_a : ℝ → ℝ := fun _ ↦ a
  let ρ_c₂ : ℝ → ℝ := fun θ ↦ 2 * c₂ * Real.cos θ
  let ρ_c₁ : ℝ → ℝ := fun θ ↦ 2 * c₁ * Real.cos θ
  have hρ_a : ContDiff ℝ 2 ρ_a := contDiff_const
  have hρ_c₂ : ContDiff ℝ 2 ρ_c₂ := contDiff_const.mul Real.contDiff_cos
  have hρ_c₁ : ContDiff ℝ 2 ρ_c₁ := contDiff_const.mul Real.contDiff_cos
  have hF₁ := contDiffOn_polarFluxR hX
  have hF₂ := contDiffOn_polarFluxTheta hX
  have hcos_θA : ρ_c₁ θA = a := by dsimp [ρ_c₁, θA]; rw [cos_thetaIntersect ha hac₁]; field_simp
  have hcos_neg_θA : ρ_c₁ (-θA) = a := by dsimp [ρ_c₁]; rw [Real.cos_neg]; exact hcos_θA
  have hcos_θD : ρ_c₂ θD = a := by dsimp [ρ_c₂, θD]; rw [cos_thetaIntersect ha hac₂]; field_simp
  have hcos_neg_θD : ρ_c₂ (-θD) = a := by dsimp [ρ_c₂]; rw [Real.cos_neg]; exact hcos_θD
  have hρ_c₁_ge_a : ∀ θ ∈ Set.Icc (-θA) θA, a ≤ ρ_c₁ θ := fun θ hθ ↦ by
    have habs : |θ| ≤ θA := abs_le.mpr hθ
    have hcos_le := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg θ, by linarith [habs, hord.2.2, Real.pi_pos]⟩
      ⟨by linarith [hord.1, hord.2.1], by linarith [hord.2.2, Real.pi_pos]⟩ habs
    rw [Real.cos_abs] at hcos_le
    exact hcos_θA.symm.trans_le (mul_le_mul_of_nonneg_left hcos_le (by positivity))
  have htrap_mem_a : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ 1 → q.2 ∈ Set.Icc (-θA) θA →
      trapezoidMap ρ_a ρ_c₁ q ∈ polarHalfPlane := fun q h0 _ hθ_A ↦ by
    have hge := hρ_c₁_ge_a q.2 hθ_A
    have heq : (1 - q.1) * a + q.1 * ρ_c₁ q.2 = a + q.1 * (ρ_c₁ q.2 - a) := by ring
    dsimp only [trapezoidMap, ρ_a, polarHalfPlane, mem_prod, mem_Ioi, mem_Ioo]
    exact ⟨by rw [heq]; exact add_pos_of_pos_of_nonneg ha (mul_nonneg h0 (sub_nonneg.mpr hge)),
      ⟨by linarith [hθ_A.1, hord.2.2], by linarith [hθ_A.2, hord.2.2]⟩⟩
  have hT₁_eq := integral_trapezoid_fderiv_add isOpen_polarHalfPlane hF₁ hF₂ hρ_a hρ_c₁
    (by linarith [hord.2.1] : -θA ≤ -θD)
    (fun θ hθ ↦ (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₁
      ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.1, hord.2.2]⟩).mpr
      ⟨hθ.1, by linarith [hθ.2, hord.1, hord.2.1]⟩)
    (fun q hq ↦ htrap_mem_a q hq.1.1 hq.2.1 ⟨hq.1.2, by linarith [hq.2.2, hord.1, hord.2.1]⟩)
  have hT₂_eq := integral_trapezoid_fderiv_add isOpen_polarHalfPlane hF₁ hF₂ hρ_c₂ hρ_c₁
    (by linarith [hord.1] : -θD ≤ θD)
    (fun θ hθ ↦ mul_lt_mul_of_pos_right (by linarith) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, hord.2.1, hord.2.2], by linarith [hθ.2, hord.2.1, hord.2.2]⟩))
    (fun q hq ↦ by
      have hθ_half : q.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hq.1.2, hord.2.1, hord.2.2], by linarith [hq.2.2, hord.2.1, hord.2.2]⟩
      have hcpos : 0 < Real.cos q.2 := Real.cos_pos_of_mem_Ioo hθ_half
      have hpos₂ : 0 < 2 * c₂ * Real.cos q.2 := mul_pos (by positivity) hcpos
      have hle₁₂ : 2 * c₂ * Real.cos q.2 ≤ 2 * c₁ * Real.cos q.2 :=
        mul_le_mul_of_nonneg_right (by linarith) hcpos.le
      have heq : (1 - q.1) * (2 * c₂ * Real.cos q.2) + q.1 * (2 * c₁ * Real.cos q.2) =
          2 * c₂ * Real.cos q.2 + q.1 * (2 * c₁ * Real.cos q.2 - 2 * c₂ * Real.cos q.2) := by ring
      have hpos_r : 0 < (1 - q.1) * (2 * c₂ * Real.cos q.2) + q.1 * (2 * c₁ * Real.cos q.2) := by
        rw [heq]
        exact add_pos_of_pos_of_nonneg hpos₂ (mul_nonneg hq.1.1 (sub_nonneg.mpr hle₁₂))
      exact ⟨hpos_r, hθ_half⟩)
  have hT₃_eq := integral_trapezoid_fderiv_add isOpen_polarHalfPlane hF₁ hF₂ hρ_a hρ_c₁
    hord.2.1.le
    (fun θ hθ ↦ (cos_gt_iff_mem_Ioo_thetaIntersect ha hac₁
      ⟨by linarith [hθ.1, hord.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩).mpr
      ⟨by linarith [hθ.1, hord.1, hord.2.1], hθ.2⟩)
    (fun q hq ↦ htrap_mem_a q hq.1.1 hq.2.1 ⟨by linarith [hq.1.2, hord.1, hord.2.1], hq.2.2⟩)
  rw [hT₁_eq, hT₂_eq, hT₃_eq]
  have hseam_negA : (∫ s in (0 : ℝ)..1,
      -polarFluxTheta X (trapezoidMap ρ_a ρ_c₁ (s, -θA)) * (ρ_c₁ (-θA) - ρ_a (-θA))) = 0 := by
    dsimp only [ρ_a]; simp only [hcos_neg_θA, sub_self, mul_zero, intervalIntegral.integral_zero]
  have hseam_posA : (∫ s in (0 : ℝ)..1,
      -polarFluxTheta X (trapezoidMap ρ_a ρ_c₁ (s, θA)) * (ρ_c₁ θA - ρ_a θA)) = 0 := by
    dsimp only [ρ_a]; simp only [hcos_θA, sub_self, mul_zero, intervalIntegral.integral_zero]
  have hseam_negD : (∫ s in (0 : ℝ)..1,
      -polarFluxTheta X (trapezoidMap ρ_c₂ ρ_c₁ (s, -θD)) * (ρ_c₁ (-θD) - ρ_c₂ (-θD))) =
      ∫ s in (0 : ℝ)..1,
        -polarFluxTheta X (trapezoidMap ρ_a ρ_c₁ (s, -θD)) * (ρ_c₁ (-θD) - ρ_a (-θD)) :=
    intervalIntegral.integral_congr fun s _ ↦ by dsimp only [trapezoidMap, ρ_a]; rw [hcos_neg_θD]
  have hseam_posD : (∫ s in (0 : ℝ)..1,
      -polarFluxTheta X (trapezoidMap ρ_a ρ_c₁ (s, θD)) * (ρ_c₁ θD - ρ_a θD)) =
      ∫ s in (0 : ℝ)..1,
        -polarFluxTheta X (trapezoidMap ρ_c₂ ρ_c₁ (s, θD)) * (ρ_c₁ θD - ρ_c₂ θD) :=
    intervalIntegral.integral_congr fun s _ ↦ by dsimp only [trapezoidMap, ρ_a]; rw [hcos_θD]
  rw [hseam_negA, hseam_posA, hseam_negD, hseam_posD]
  let f_c₁ : ℝ → ℝ := fun θ ↦
    ((X (circleCurve c₁ θ)).1 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).1 +
      (X (circleCurve c₁ θ)).2 * (circleOutwardNormal c₁ (circleCurve c₁ θ)).2) * (2 * c₁)
  dsimp only [ρ_c₁]
  simp_rw [circleFlux_integrand_eq hc₁.ne']
  have hf_c₁_cont : ContinuousOn f_c₁ (Set.Icc (-θA) θA) := by
    have hmaps : MapsTo (circleCurve c₁) (Set.Icc (-θA) θA) {x : ℝ × ℝ | 0 < x.1} := fun θ hθ ↦ by
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, hord.2.2], by linarith [hθ.2, hord.2.2]⟩
      rw [mem_ofPred_eq, congrArg Prod.fst (circleCurve_eq_two_mul_cos c₁ θ)]; positivity
    have hcc : Continuous (circleCurve c₁) := by unfold circleCurve; fun_prop
    have hX_cont := hX.continuousOn.comp hcc.continuousOn hmaps
    have hn_cont : Continuous (fun θ ↦ circleOutwardNormal c₁ (circleCurve c₁ θ)) := by
      unfold circleOutwardNormal circleCurve; fun_prop
    exact (((continuous_fst.comp_continuousOn hX_cont).mul
        (continuous_fst.comp hn_cont).continuousOn).add
      ((continuous_snd.comp_continuousOn hX_cont).mul
        (continuous_snd.comp hn_cont).continuousOn)).mul continuousOn_const
  have hsub₁ : uIcc (-θA) (-θD) ⊆ Set.Icc (-θA) θA := by
    rw [uIcc_of_le (by linarith [hord.2.1])]
    exact Icc_subset_Icc_right (by linarith [hord.1, hord.2.1])
  have hsub₂ : uIcc (-θD) θD ⊆ Set.Icc (-θA) θA := by
    rw [uIcc_of_le (by linarith [hord.1])]
    exact Icc_subset_Icc (by linarith [hord.2.1]) hord.2.1.le
  have hsub₃ : uIcc θD θA ⊆ Set.Icc (-θA) θA := by
    rw [uIcc_of_le hord.2.1.le]
    exact Icc_subset_Icc_left (by linarith [hord.1, hord.2.1])
  have hint₁ : IntervalIntegrable f_c₁ volume (-θA) (-θD) :=
    (hf_c₁_cont.mono hsub₁).intervalIntegrable
  have hint₂ : IntervalIntegrable f_c₁ volume (-θD) θD :=
    (hf_c₁_cont.mono hsub₂).intervalIntegrable
  have hint₃ : IntervalIntegrable f_c₁ volume θD θA :=
    (hf_c₁_cont.mono hsub₃).intervalIntegrable
  have hout_total : (∫ θ in -θA..-θD, f_c₁ θ) + (∫ θ in -θD..θD, f_c₁ θ) +
      (∫ θ in θD..θA, f_c₁ θ) = ∫ θ in -θA..θA, f_c₁ θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
      intervalIntegral.integral_add_adjacent_intervals (hint₁.trans hint₂) hint₃]
  have hin_c₂ : (-(∫ θ in -θD..θD,
      (polarFluxR X (ρ_c₂ θ, θ) - polarFluxTheta X (ρ_c₂ θ, θ) * deriv ρ_c₂ θ))) =
      ∫ θ in -θD..θD,
        ((X (circleCurve c₂ θ)).1 * (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).1 +
          (X (circleCurve c₂ θ)).2 * (innerCircleOutwardNormal c₂ (circleCurve c₂ θ)).2) *
            (2 * c₂) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ innerCircleFlux_integrand_eq hc₂.ne' θ
  have hin_ball_up : (-(∫ θ in θD..θA,
      (polarFluxR X (ρ_a θ, θ) - polarFluxTheta X (ρ_a θ, θ) * deriv ρ_a θ))) =
      ∫ θ in θD..θA,
        ((X (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
          (X (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ ballFlux_integrand_eq ha.ne' θ
  have hin_ball_low : (-(∫ θ in -θA..-θD,
      (polarFluxR X (ρ_a θ, θ) - polarFluxTheta X (ρ_a θ, θ) * deriv ρ_a θ))) =
      ∫ θ in -θA..-θD,
        ((X (ballCurve a θ)).1 * (ballOutwardNormal a (ballCurve a θ)).1 +
          (X (ballCurve a θ)).2 * (ballOutwardNormal a (ballCurve a θ)).2) * a := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ ballFlux_integrand_eq ha.ne' θ
  linarith [hin_c₂, hin_ball_up, hin_ball_low, hout_total]

end Papers.arxiv_2409_07954
