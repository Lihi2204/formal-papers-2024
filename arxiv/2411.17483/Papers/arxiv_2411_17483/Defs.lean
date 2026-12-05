module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for SOFA Exact Similarity Search (`arXiv:2411.17483`)

Formalizes Section 2 (`sec:background`, `main.tex:106-150`) and the Tightness of Lower Bound (TLB)
metric of Section 4.5 (`sec:experiments_ablation`, `main.tex:730-733`) of Schäfer, Brand, Leser,
Peng, and Palpanas, *Fast and Exact Similarity Search in less than a Blink of an Eye*
(`arXiv:2411.17483`).

## Main definitions

- `TimedDataSeries` and `DataSeries`: Definition 1 (`main.tex:110-114`), modeling univariate data
  series of length `n` on the canonical carrier `EuclideanSpace ℝ (Fin n)`.
- `seriesMean`, `seriesVar`, `seriesStd`, `zNormalize`: empirical mean (via `TauCeti.finiteMean`),
  variance, standard deviation, and z-normalization (`main.tex:116-122`).
- `edSq`, `ed`, `zEdSq`, `zEd`: Euclidean distance and Definition 2 z-normalized Euclidean distance
  (`main.tex:116-122`).
- `IsNearestNeighbor` and `IsKNearestNeighbors`: exact 1-NN (`main.tex:124`) and `k`-NN
  (`main.tex:215`) specifications.
- `Summarization`, `IsLowerBoundingDistance`, and `IsAsymLowerBoundingDistance`: Definitions 3–4
  (`main.tex:128-139`) and asymmetric query/summary lower-bounding distances (`main.tex:305-310`).
- `tightnessOfLowerBound`: Tightness of Lower Bound (TLB) ratio (`main.tex:732`).

## Main results

- `sum_zNormalize_eq_zero`, `seriesMean_zNormalize`, `seriesVar_zNormalize`,
  `zNormalize_affine_invariant`: core invariants of z-normalization (establishing in particular
  that the DC component of a z-normalized series vanishes, `main.tex:304, 312`).
- `zEd_eq_sqrt_zEdSq`, `zEd_triangle`, `zEd_affine_invariant`: metric and invariance laws for z-ED.
- `not_isNearestNeighbor_of_literal_tex_ineq`: concrete counterexample on three pairwise distinct
  non-constant z-normalized series in `DataSeries 4` to the literal `d(S_o, S_c)` right-hand side
  of `main.tex:124`.
- `tightnessOfLowerBound_mem_Icc`, `tightnessOfLowerBound_eq_one_iff`,
  `tightnessOfLowerBound_mono`: bounds and monotonicity of TLB (`main.tex:732`).
-/

public section

namespace Papers.arxiv_2411_17483

/-! ### Definition 1: Data Series (`main.tex:110-114`) -/

/-- Definition 1 (`main.tex:110-112`): a positioned univariate data series of length `n`,
consisting of positions `pos i : ℕ` and real values `val i : ℝ` carried by
`EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure TimedDataSeries (n : ℕ) where
  /-- Position indices `t_1, …, t_n ∈ ℕ`. -/
  pos : Fin n → ℕ
  /-- Ordered real values `a_1, …, a_n ∈ ℝ` in Euclidean `L²` space. -/
  val : EuclideanSpace ℝ (Fin n)

/-- Value-only univariate data series of length `n` (`main.tex:114`), represented directly on
Mathlib's canonical carrier `EuclideanSpace ℝ (Fin n)`. -/
abbrev DataSeries (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Constant data series taking the value `c` at every index. -/
noncomputable def constSeries {n : ℕ} (c : ℝ) : DataSeries n :=
  WithLp.toLp 2 (fun _ : Fin n ↦ c)

@[simp]
theorem constSeries_apply {n : ℕ} (c : ℝ) (t : Fin n) : constSeries c t = c := by
  rfl

/-! ### Mean, Variance, Standard Deviation, and z-Normalization (`main.tex:116-122`) -/

/-- Empirical mean `μ_A = (1 / n) ∑_{t=1}^n a_t` of a data series `A`, reusing
`TauCeti.finiteMean`. -/
noncomputable def seriesMean {n : ℕ} (A : DataSeries n) : ℝ :=
  TauCeti.finiteMean ℝ A.ofLp

/-- `seriesMean` equals `TauCeti.finiteMean` on the underlying coordinate function. -/
theorem seriesMean_eq_finiteMean {n : ℕ} (A : DataSeries n) :
    seriesMean A = TauCeti.finiteMean ℝ A.ofLp := by
  rfl

/-- Explicit sum formula `μ_A = n⁻¹ * ∑ t, A t`. -/
theorem seriesMean_eq_inv_mul_sum {n : ℕ} (A : DataSeries n) :
    seriesMean A = (n : ℝ)⁻¹ * ∑ t : Fin n, A t := by
  rw [seriesMean, TauCeti.finiteMean_eq_inv_smul_sum]
  simp [smul_eq_mul]

/-- The sum of coordinates equals `n * seriesMean A`. -/
theorem sum_eq_card_mul_seriesMean {n : ℕ} (A : DataSeries n) :
    ∑ t : Fin n, A t = (n : ℝ) * seriesMean A := by
  have h := TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) A.ofLp
  simpa [seriesMean, smul_eq_mul] using h

/-- Centered coordinates sum to zero: `∑ t, (A t - seriesMean A) = 0`. -/
theorem sum_sub_seriesMean {n : ℕ} (A : DataSeries n) :
    ∑ t : Fin n, (A t - seriesMean A) = 0 :=
  TauCeti.sum_sub_finiteMean (R := ℝ) A.ofLp

/-- Mean of a constant series of positive length. -/
theorem seriesMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    seriesMean (constSeries (n := n) c) = c := by
  rw [seriesMean_eq_inv_mul_sum]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  simp [hn']

/-- Mean of a sum of data series. -/
theorem seriesMean_add {n : ℕ} (A B : DataSeries n) :
    seriesMean (A + B) = seriesMean A + seriesMean B := by
  rw [seriesMean_eq_inv_mul_sum, seriesMean_eq_inv_mul_sum, seriesMean_eq_inv_mul_sum]
  have hsum : ∑ t : Fin n, (A + B) t = (∑ t : Fin n, A t) + ∑ t : Fin n, B t := by
    rw [← Finset.sum_add_distrib]
    rfl
  rw [hsum, mul_add]

/-- Mean scales linearly under scalar multiplication. -/
theorem seriesMean_smul {n : ℕ} (c : ℝ) (A : DataSeries n) :
    seriesMean (c • A) = c * seriesMean A := by
  rw [seriesMean_eq_inv_mul_sum, seriesMean_eq_inv_mul_sum]
  have hsum : ∑ t : Fin n, (c • A) t = c * ∑ t : Fin n, A t := by
    rw [Finset.mul_sum]
    rfl
  rw [hsum]
  ring

/-- Adding a constant series shifts the mean by that constant when `0 < n`. -/
theorem seriesMean_add_const {n : ℕ} (hn : 0 < n) (A : DataSeries n) (c : ℝ) :
    seriesMean (A + constSeries c) = seriesMean A + c := by
  rw [seriesMean_add, seriesMean_const hn]

/-- Empirical population variance `σ_A^2 = (1 / n) ∑_{t=1}^n (a_t - μ_A)^2`. -/
noncomputable def seriesVar {n : ℕ} (A : DataSeries n) : ℝ :=
  TauCeti.finiteMean ℝ (fun t : Fin n ↦ (A t - seriesMean A) ^ 2)

/-- Explicit sum formula for `seriesVar`. -/
theorem seriesVar_eq_inv_mul_sum {n : ℕ} (A : DataSeries n) :
    seriesVar A = (n : ℝ)⁻¹ * ∑ t : Fin n, (A t - seriesMean A) ^ 2 := by
  rw [seriesVar, TauCeti.finiteMean_eq_inv_smul_sum]
  simp [smul_eq_mul]

/-- Empirical variance is always nonnegative. -/
theorem seriesVar_nonneg {n : ℕ} (A : DataSeries n) : 0 ≤ seriesVar A := by
  rw [seriesVar_eq_inv_mul_sum]
  positivity

/-- For a nonempty series, `seriesVar A = 0` iff `A` is constant (equals its mean everywhere). -/
theorem seriesVar_eq_zero_iff {n : ℕ} (hn : 0 < n) (A : DataSeries n) :
    seriesVar A = 0 ↔ ∀ t : Fin n, A t = seriesMean A := by
  rw [seriesVar_eq_inv_mul_sum]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn_pos.ne'
  rw [mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg _)]
  constructor
  · intro h t
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h t (Finset.mem_univ t)))
  · intro h t _
    rw [h t, sub_self, zero_pow two_ne_zero]

/-- Adding a constant shifts every entry and the mean identically, leaving variance unchanged. -/
theorem seriesVar_add_const {n : ℕ} (hn : 0 < n) (A : DataSeries n) (c : ℝ) :
    seriesVar (A + constSeries c) = seriesVar A := by
  rw [seriesVar_eq_inv_mul_sum, seriesVar_eq_inv_mul_sum, seriesMean_add_const hn]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hcoord : (A + constSeries (n := n) c) t = A t + c := rfl
  rw [hcoord]
  ring

/-- Scaling a series by `c` scales its variance by `c ^ 2`. -/
theorem seriesVar_smul {n : ℕ} (c : ℝ) (A : DataSeries n) :
    seriesVar (c • A) = c ^ 2 * seriesVar A := by
  rw [seriesVar_eq_inv_mul_sum, seriesVar_eq_inv_mul_sum, seriesMean_smul]
  have hsum : ∑ t : Fin n, ((c • A) t - c * seriesMean A) ^ 2 =
      c ^ 2 * ∑ t : Fin n, (A t - seriesMean A) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcoord : (c • A) t = c * A t := rfl
    rw [hcoord]
    ring
  rw [hsum]
  ring

/-- Empirical standard deviation `σ_A = √(seriesVar A)`. -/
noncomputable def seriesStd {n : ℕ} (A : DataSeries n) : ℝ :=
  Real.sqrt (seriesVar A)

/-- Formula relating `seriesStd` to `Real.sqrt (seriesVar A)`. -/
theorem seriesStd_eq_sqrt_seriesVar {n : ℕ} (A : DataSeries n) :
    seriesStd A = Real.sqrt (seriesVar A) := by
  rfl

/-- Standard deviation is always nonnegative. -/
theorem seriesStd_nonneg {n : ℕ} (A : DataSeries n) : 0 ≤ seriesStd A :=
  Real.sqrt_nonneg _

/-- Squaring `seriesStd A` recovers `seriesVar A`. -/
theorem seriesStd_sq {n : ℕ} (A : DataSeries n) : seriesStd A ^ 2 = seriesVar A :=
  Real.sq_sqrt (seriesVar_nonneg A)

/-- For `0 < n`, `seriesStd A > 0` iff `A` is non-constant (differs from its mean somewhere). -/
theorem seriesStd_pos_iff {n : ℕ} (hn : 0 < n) (A : DataSeries n) :
    0 < seriesStd A ↔ ∃ t : Fin n, A t ≠ seriesMean A := by
  rw [seriesStd, Real.sqrt_pos, lt_iff_le_and_ne, and_iff_right (seriesVar_nonneg A),
    ne_comm, ne_eq, seriesVar_eq_zero_iff hn]
  push Not
  rfl

/-- Adding a constant leaves standard deviation unchanged. -/
theorem seriesStd_add_const {n : ℕ} (hn : 0 < n) (A : DataSeries n) (c : ℝ) :
    seriesStd (A + constSeries c) = seriesStd A := by
  rw [seriesStd, seriesStd, seriesVar_add_const hn]

/-- Scaling by a nonnegative scalar `c` scales `seriesStd` by `c`. -/
theorem seriesStd_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (A : DataSeries n) :
    seriesStd (c • A) = c * seriesStd A := by
  rw [seriesStd, seriesStd, seriesVar_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- z-normalization `((a_t - μ_A) / σ_A)_{t=1}^n` (`main.tex:120`).
By Lean's division convention `x / 0 = 0`, constant series map to `0`; all theorems
requiring unit variance carry the explicit non-degeneracy hypothesis `0 < seriesStd A`. -/
noncomputable def zNormalize {n : ℕ} (A : DataSeries n) : DataSeries n :=
  WithLp.toLp 2 (fun t : Fin n ↦ (A t - seriesMean A) / seriesStd A)

/-- Coordinate evaluation of `zNormalize`. -/
@[simp]
theorem zNormalize_apply {n : ℕ} (A : DataSeries n) (t : Fin n) :
    zNormalize A t = (A t - seriesMean A) / seriesStd A := by
  rfl

/-- Coordinates of any z-normalized series sum to zero (`main.tex:304, 312`). -/
theorem sum_zNormalize_eq_zero {n : ℕ} (A : DataSeries n) :
    ∑ t : Fin n, zNormalize A t = 0 := by
  simp_rw [zNormalize_apply, div_eq_mul_inv, ← Finset.sum_mul, sum_sub_seriesMean, zero_mul]

/-- The empirical mean of `zNormalize A` is `0`. -/
theorem seriesMean_zNormalize {n : ℕ} (A : DataSeries n) :
    seriesMean (zNormalize A) = 0 := by
  rw [seriesMean_eq_inv_mul_sum, sum_zNormalize_eq_zero, mul_zero]

/-- A non-constant series has unit variance after z-normalization. -/
theorem seriesVar_zNormalize {n : ℕ} {A : DataSeries n} (hstd : 0 < seriesStd A) :
    seriesVar (zNormalize A) = 1 := by
  rw [seriesVar_eq_inv_mul_sum, seriesMean_zNormalize]
  have hsum : ∑ t : Fin n, (zNormalize A t - 0) ^ 2 =
      (∑ t : Fin n, (A t - seriesMean A) ^ 2) / seriesStd A ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sub_zero, zNormalize_apply, div_pow]
  rw [hsum, seriesStd_sq, div_eq_mul_inv, ← mul_assoc, ← seriesVar_eq_inv_mul_sum]
  have hvar : seriesVar A ≠ 0 := by
    rw [← seriesStd_sq]
    exact pow_ne_zero 2 hstd.ne'
  exact mul_inv_cancel₀ hvar

/-- A non-constant series has unit standard deviation after z-normalization. -/
theorem seriesStd_zNormalize {n : ℕ} {A : DataSeries n} (hstd : 0 < seriesStd A) :
    seriesStd (zNormalize A) = 1 := by
  rw [seriesStd, seriesVar_zNormalize hstd, Real.sqrt_one]

/-- Positive affine transformations leave `zNormalize` invariant. -/
theorem zNormalize_affine_invariant {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (b : ℝ) (A : DataSeries n) :
    zNormalize (c • A + constSeries b) = zNormalize A := by
  ext t
  simp only [zNormalize_apply]
  have hcoord : (c • A + constSeries (n := n) b) t = c * A t + b := rfl
  rw [hcoord, seriesMean_add_const hn, seriesMean_smul, seriesStd_add_const hn,
    seriesStd_smul hc.le]
  have hnum : c * A t + b - (c * seriesMean A + b) = c * (A t - seriesMean A) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Predicate stating that a data series is already z-normalized (`μ = 0` and `σ = 1`). -/
def IsZNormalized {n : ℕ} (A : DataSeries n) : Prop :=
  seriesMean A = 0 ∧ seriesStd A = 1

/-- Characterization of `IsZNormalized`. -/
theorem isZNormalized_iff {n : ℕ} (A : DataSeries n) :
    IsZNormalized A ↔ seriesMean A = 0 ∧ seriesStd A = 1 := by
  rfl

/-- `zNormalize A` satisfies `IsZNormalized` whenever `0 < seriesStd A`. -/
theorem isZNormalized_zNormalize {n : ℕ} {A : DataSeries n} (hstd : 0 < seriesStd A) :
    IsZNormalized (zNormalize A) :=
  ⟨seriesMean_zNormalize A, seriesStd_zNormalize hstd⟩

/-- z-normalization is the identity on already z-normalized series. -/
theorem zNormalize_eq_self_of_isZNormalized {n : ℕ} {A : DataSeries n} (hA : IsZNormalized A) :
    zNormalize A = A := by
  ext t
  rw [zNormalize_apply, hA.1, hA.2, sub_zero, div_one]

/-- z-normalization is idempotent on every non-constant series. -/
theorem zNormalize_idempotent {n : ℕ} {A : DataSeries n} (hstd : 0 < seriesStd A) :
    zNormalize (zNormalize A) = zNormalize A :=
  zNormalize_eq_self_of_isZNormalized (isZNormalized_zNormalize hstd)

/-! ### Definition 2: Euclidean Distance (ED) & z-normalized ED (`main.tex:116-122`) -/

/-- Squared Euclidean distance `d_{ED}^2(A, B) = ∑_{t=1}^n (a_t - b_t)^2`. -/
noncomputable def edSq {n : ℕ} (A B : DataSeries n) : ℝ :=
  ∑ t : Fin n, (A t - B t) ^ 2

/-- Sum expansion of squared Euclidean distance. -/
theorem edSq_eq_sum {n : ℕ} (A B : DataSeries n) :
    edSq A B = ∑ t : Fin n, (A t - B t) ^ 2 := by
  rfl

/-- Euclidean distance `d_{ED}(A, B)` on `DataSeries n`, reusing `EuclideanSpace` `dist`. -/
noncomputable def ed {n : ℕ} (A B : DataSeries n) : ℝ :=
  dist A B

/-- Squared Euclidean distance is nonnegative. -/
theorem edSq_nonneg {n : ℕ} (A B : DataSeries n) : 0 ≤ edSq A B :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean distance from a series to itself is zero. -/
@[simp]
theorem edSq_self {n : ℕ} (A : DataSeries n) : edSq A A = 0 := by
  simp [edSq]

/-- Squared Euclidean distance is symmetric. -/
theorem edSq_comm {n : ℕ} (A B : DataSeries n) : edSq A B = edSq B A := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Euclidean distance is nonnegative. -/
theorem ed_nonneg {n : ℕ} (A B : DataSeries n) : 0 ≤ ed A B :=
  dist_nonneg

/-- `ed A B = √(edSq A B)`. -/
theorem ed_eq_sqrt_edSq {n : ℕ} (A B : DataSeries n) : ed A B = Real.sqrt (edSq A B) := by
  rw [ed, EuclideanSpace.dist_eq, edSq]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- `ed A B ^ 2 = edSq A B`. -/
theorem ed_sq_eq_edSq {n : ℕ} (A B : DataSeries n) : ed A B ^ 2 = edSq A B := by
  rw [ed_eq_sqrt_edSq, Real.sq_sqrt (edSq_nonneg A B)]

/-- Squared z-normalized Euclidean distance (`main.tex:118-120`). -/
noncomputable def zEdSq {n : ℕ} (A B : DataSeries n) : ℝ :=
  edSq (zNormalize A) (zNormalize B)

/-- Definition 2 (`main.tex:116-122`): z-normalized Euclidean distance (z-ED). -/
noncomputable def zEd {n : ℕ} (A B : DataSeries n) : ℝ :=
  ed (zNormalize A) (zNormalize B)

/-- `zEd` equals Euclidean distance between the z-normalized series. -/
theorem zEd_eq_ed_zNormalize {n : ℕ} (A B : DataSeries n) :
    zEd A B = ed (zNormalize A) (zNormalize B) := by
  rfl

/-- Explicit sum expansion of `zEdSq` matching the radicand in `main.tex:120`. -/
theorem zEdSq_eq_sum {n : ℕ} (A B : DataSeries n) :
    zEdSq A B =
      ∑ t : Fin n, ((A t - seriesMean A) / seriesStd A - (B t - seriesMean B) / seriesStd B) ^ 2 :=
  by rfl

/-- Explicit square-root formula for `zEd` matching Definition 2 (`main.tex:120`) verbatim. -/
theorem zEd_eq_sqrt_zEdSq {n : ℕ} (A B : DataSeries n) : zEd A B = Real.sqrt (zEdSq A B) :=
  ed_eq_sqrt_edSq (zNormalize A) (zNormalize B)

/-- `zEd A B ^ 2 = zEdSq A B`. -/
theorem zEd_sq_eq_zEdSq {n : ℕ} (A B : DataSeries n) : zEd A B ^ 2 = zEdSq A B :=
  ed_sq_eq_edSq (zNormalize A) (zNormalize B)

/-- z-ED is nonnegative. -/
theorem zEd_nonneg {n : ℕ} (A B : DataSeries n) : 0 ≤ zEd A B :=
  ed_nonneg _ _

/-- z-ED from a series to itself is zero. -/
@[simp]
theorem zEd_self {n : ℕ} (A : DataSeries n) : zEd A A = 0 :=
  dist_self _

/-- z-ED is symmetric. -/
theorem zEd_comm {n : ℕ} (A B : DataSeries n) : zEd A B = zEd B A :=
  dist_comm _ _

/-- z-ED satisfies the triangle inequality. -/
theorem zEd_triangle {n : ℕ} (A B C : DataSeries n) : zEd A C ≤ zEd A B + zEd B C :=
  dist_triangle _ _ _

/-- z-ED is invariant under independent positive affine rescalings of either series. -/
theorem zEd_affine_invariant {n : ℕ} (hn : 0 < n) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (b₁ b₂ : ℝ) (A B : DataSeries n) :
    zEd (c₁ • A + constSeries b₁) (c₂ • B + constSeries b₂) = zEd A B := by
  rw [zEd, zNormalize_affine_invariant hn hc₁, zNormalize_affine_invariant hn hc₂, zEd]

/-- On already z-normalized series, `zEd` coincides with `ed`. -/
theorem zEd_eq_ed_of_isZNormalized {n : ℕ} {A B : DataSeries n}
    (hA : IsZNormalized A) (hB : IsZNormalized B) :
    zEd A B = ed A B := by
  rw [zEd, zNormalize_eq_self_of_isZNormalized hA, zNormalize_eq_self_of_isZNormalized hB]

/-! ### Exact Nearest Neighbor & `k`-NN Specifications (`main.tex:124, 215`) -/

/-- Exact 1-nearest-neighbor specification (`main.tex:124`): `c ∈ S` minimizes `d · q` over `S`. -/
def IsNearestNeighbor {α : Type*} (d : α → α → ℝ) (S : Finset α) (q c : α) : Prop :=
  c ∈ S ∧ ∀ o ∈ S, d c q ≤ d o q

/-- Characterization of `IsNearestNeighbor`. -/
theorem isNearestNeighbor_iff {α : Type*} (d : α → α → ℝ) (S : Finset α) (q c : α) :
    IsNearestNeighbor d S q c ↔ c ∈ S ∧ ∀ o ∈ S, d c q ≤ d o q := by
  rfl

/-- Exact `k`-nearest-neighbor specification (`main.tex:215`): a subset `K ⊆ S` of size
`min k S.card` whose elements are all at least as close to `q` as every element of `S` outside
`K`. -/
def IsKNearestNeighbors {α : Type*} (d : α → α → ℝ) (S : Finset α) (q : α) (k : ℕ)
    (K : Finset α) : Prop :=
  K ⊆ S ∧ K.card = min k S.card ∧ ∀ x ∈ K, ∀ y ∈ S, y ∉ K → d x q ≤ d y q

/-- Characterization of `IsKNearestNeighbors`. -/
theorem isKNearestNeighbors_iff {α : Type*} (d : α → α → ℝ) (S : Finset α) (q : α) (k : ℕ)
    (K : Finset α) :
    IsKNearestNeighbors d S q k K ↔
      K ⊆ S ∧ K.card = min k S.card ∧ ∀ x ∈ K, ∀ y ∈ S, y ∉ K → d x q ≤ d y q := by
  rfl

/-- A singleton `{c}` is an exact 1-NN set iff `c` is an exact nearest neighbor. -/
theorem isKNearestNeighbors_singleton_iff {α : Type*} (d : α → α → ℝ)
    (S : Finset α) (q c : α) :
    IsKNearestNeighbors d S q 1 {c} ↔ IsNearestNeighbor d S q c := by
  constructor
  · rintro ⟨hsub, _, hmin⟩
    have hc : c ∈ S := Finset.singleton_subset_iff.mp hsub
    refine ⟨hc, fun o ho ↦ ?_⟩
    by_cases hoc : o = c
    · subst hoc; exact le_rfl
    · exact hmin c (Finset.mem_singleton_self c) o ho (by simp [hoc])
  · rintro ⟨hc, hmin⟩
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨c, hc⟩
    refine ⟨Finset.singleton_subset_iff.mpr hc, by simp [Nat.min_eq_left hcard], ?_⟩
    intro x hx y hy _
    rw [Finset.mem_singleton.mp hx]
    exact hmin y hy

/-- Counterexample for the literal inequality `∀ S_o ∈ S, S_o ≠ S_c → d(S_c, S_q) ≤ d(S_o, S_c)`
printed in `main.tex:124` (where the right-hand side reads `d(S_o, S_c)` rather than `d(S_o, S_q)`):
there exist three pairwise distinct non-constant z-normalized series `S_q, S_c, S_o ∈ DataSeries 4`
satisfying the literal inequality on `S = {S_c, S_o}`, yet `S_c` is strictly farther from `S_q`
than `S_o` is (so `¬ IsNearestNeighbor zEd S S_q S_c`). -/
theorem not_isNearestNeighbor_of_literal_tex_ineq :
    ∃ (S_q S_c S_o : DataSeries 4),
      S_q ≠ S_c ∧ S_q ≠ S_o ∧ S_c ≠ S_o ∧
      IsZNormalized S_q ∧ IsZNormalized S_c ∧ IsZNormalized S_o ∧
      (∀ o ∈ ({S_c, S_o} : Finset (DataSeries 4)), o ≠ S_c → zEd S_c S_q ≤ zEd o S_c) ∧
      ¬ IsNearestNeighbor zEd ({S_c, S_o} : Finset (DataSeries 4)) S_q S_c := by
  let S_q : DataSeries 4 := WithLp.toLp 2 ![1, 1, -1, -1]
  let S_c : DataSeries 4 := WithLp.toLp 2 ![-1, 1, -1, 1]
  let S_o : DataSeries 4 := WithLp.toLp 2 ![7 / 5, -1 / 5, 1 / 5, -7 / 5]
  have hqc : S_q ≠ S_c := fun h ↦ by
    have h0 := congrArg (fun x : DataSeries 4 ↦ x 0) h
    norm_num [S_q, S_c] at h0
  have hqo : S_q ≠ S_o := fun h ↦ by
    have h0 := congrArg (fun x : DataSeries 4 ↦ x 0) h
    norm_num [S_q, S_o] at h0
  have hco : S_c ≠ S_o := fun h ↦ by
    have h0 := congrArg (fun x : DataSeries 4 ↦ x 0) h
    norm_num [S_c, S_o] at h0
  have hmean_q : seriesMean S_q = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_q]
  have hmean_c : seriesMean S_c = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_c]
  have hmean_o : seriesMean S_o = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_o]
  have hz_q : IsZNormalized S_q := ⟨hmean_q, by
    rw [seriesStd, seriesVar_eq_inv_mul_sum, hmean_q, Fin.sum_univ_four]; norm_num [S_q]⟩
  have hz_c : IsZNormalized S_c := ⟨hmean_c, by
    rw [seriesStd, seriesVar_eq_inv_mul_sum, hmean_c, Fin.sum_univ_four]; norm_num [S_c]⟩
  have hz_o : IsZNormalized S_o := ⟨hmean_o, by
    rw [seriesStd, seriesVar_eq_inv_mul_sum, hmean_o, Fin.sum_univ_four]; norm_num [S_o]⟩
  have hed_cq : edSq S_c S_q = 8 := by
    rw [edSq, Fin.sum_univ_four]; norm_num [S_c, S_q]
  have hed_oc : edSq S_o S_c = 72 / 5 := by
    rw [edSq, Fin.sum_univ_four]; norm_num [S_o, S_c]
  have hed_oq : edSq S_o S_q = 16 / 5 := by
    rw [edSq, Fin.sum_univ_four]; norm_num [S_o, S_q]
  refine ⟨S_q, S_c, S_o, hqc, hqo, hco, hz_q, hz_c, hz_o, ?_, ?_⟩
  · intro o ho hne
    have hoo : o = S_o := by
      rcases Finset.mem_insert.mp ho with rfl | ho'
      · exact absurd rfl hne
      · exact Finset.mem_singleton.mp ho'
    subst hoo
    rw [zEd_eq_ed_of_isZNormalized hz_c hz_q, zEd_eq_ed_of_isZNormalized hz_o hz_c,
      ed_eq_sqrt_edSq, ed_eq_sqrt_edSq, hed_cq, hed_oc]
    exact Real.sqrt_le_sqrt (by norm_num)
  · intro ⟨_, hmin⟩
    have hle := hmin S_o (by simp)
    rw [zEd_eq_ed_of_isZNormalized hz_c hz_q, zEd_eq_ed_of_isZNormalized hz_o hz_q,
      ed_eq_sqrt_edSq, ed_eq_sqrt_edSq, hed_cq, hed_oq] at hle
    have hsq : (8 : ℝ) ≤ 16 / 5 :=
      (Real.sqrt_le_sqrt_iff (x := (8 : ℝ)) (show (0 : ℝ) ≤ 16 / 5 by norm_num)).mp hle
    norm_num at hsq

/-! ### Definitions 3 & 4: Summarization and Lower Bounding Distance (`main.tex:128-139`) -/

/-- Definition 3 (`main.tex:128-130`): a real-valued summarization mapping `ℝ^n → ℝ^l`. -/
abbrev Summarization (n l : ℕ) := DataSeries n → DataSeries l

/-- Definition 4 (`main.tex:134-137`): `d'` is a lower bounding distance (LBD) for `d` under
summarization `E` if `d' (E A) (E B) ≤ d A B` for all `A, B`. -/
def IsLowerBoundingDistance {α β : Type*} (E : α → β) (d : α → α → ℝ) (d' : β → β → ℝ) : Prop :=
  ∀ A B : α, d' (E A) (E B) ≤ d A B

/-- Characterization of `IsLowerBoundingDistance`. -/
theorem isLowerBoundingDistance_iff {α β : Type*} (E : α → β) (d : α → α → ℝ) (d' : β → β → ℝ) :
    IsLowerBoundingDistance E d d' ↔ ∀ A B : α, d' (E A) (E B) ≤ d A B := by
  rfl

/-- Asymmetric lower bounding distance (`main.tex:209, 305-310`), used by iSAX and SFA where
indexed series are mapped to symbolic summaries `E_idx A` while queries use numerical summaries
`E_q B` (PAA or DFT). -/
def IsAsymLowerBoundingDistance {α β γ : Type*} (E_idx : α → β) (E_q : α → γ)
    (d : α → α → ℝ) (d' : β → γ → ℝ) : Prop :=
  ∀ A B : α, d' (E_idx A) (E_q B) ≤ d A B

/-- Characterization of `IsAsymLowerBoundingDistance`. -/
theorem isAsymLowerBoundingDistance_iff {α β γ : Type*} (E_idx : α → β) (E_q : α → γ)
    (d : α → α → ℝ) (d' : β → γ → ℝ) :
    IsAsymLowerBoundingDistance E_idx E_q d d' ↔ ∀ A B : α, d' (E_idx A) (E_q B) ≤ d A B := by
  rfl

/-- Every symmetric LBD is an asymmetric LBD with `E_idx = E_q = E`. -/
theorem isAsymLowerBoundingDistance_of_symm {α β : Type*} {E : α → β} {d : α → α → ℝ}
    {d' : β → β → ℝ} (h : IsLowerBoundingDistance E d d') :
    IsAsymLowerBoundingDistance E E d d' :=
  h

/-! ### Tightness of Lower Bound (TLB, `main.tex:732`) -/

/-- Tightness of Lower Bound (`main.tex:732`): ratio `d_lb / d_true` of a lower bounding distance
to the true distance. -/
noncomputable def tightnessOfLowerBound (dLb dTrue : ℝ) : ℝ :=
  dLb / dTrue

/-- Explicit ratio formula for `tightnessOfLowerBound`. -/
theorem tightnessOfLowerBound_eq_div (dLb dTrue : ℝ) :
    tightnessOfLowerBound dLb dTrue = dLb / dTrue := by
  rfl

/-- TLB lies in `[0, 1]` whenever `0 ≤ dLb ≤ dTrue` and `0 < dTrue`. -/
theorem tightnessOfLowerBound_mem_Icc {dLb dTrue : ℝ} (h0 : 0 ≤ dLb) (hle : dLb ≤ dTrue)
    (hpos : 0 < dTrue) :
    tightnessOfLowerBound dLb dTrue ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr hle⟩

/-- For positive true distance, TLB reaches `1` iff the lower bound equals the true distance
(`main.tex:732`). -/
theorem tightnessOfLowerBound_eq_one_iff {dLb dTrue : ℝ} (hpos : 0 < dTrue) :
    tightnessOfLowerBound dLb dTrue = 1 ↔ dLb = dTrue := by
  rw [tightnessOfLowerBound, div_eq_one_iff_eq hpos.ne']

/-- A larger (tighter) lower bound yields a larger TLB. -/
@[gcongr]
theorem tightnessOfLowerBound_mono {dLb₁ dLb₂ dTrue : ℝ} (hle : dLb₁ ≤ dLb₂) (hpos : 0 < dTrue) :
    tightnessOfLowerBound dLb₁ dTrue ≤ tightnessOfLowerBound dLb₂ dTrue :=
  div_le_div_of_nonneg_right hle hpos.le

end Papers.arxiv_2411_17483
