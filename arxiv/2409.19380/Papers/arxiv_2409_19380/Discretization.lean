module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Basic
public import Papers.arxiv_2409_19380.SRVF

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Curve Partitions, Trapezoidal Quadrature, Cubic Spline Interpolation, and Discrete Energies

Discretization infrastructure for computing elastic registrations and shape distances between
curves in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Unit-interval partitions, trapezoidal quadrature, and partition rescaling**: strictly
   increasing `N`-node partitions `UnitPartition` of `[0, 1]`, uniform partitions
   `uniformUnitPartition` with shift-uniformity characterization `eq_uniformUnitPartition_of_shift`,
   rescaling `rescaleToUnitPartition` of partitions on `[0, T]` (`T > 0`) to `[0, 1]`, positive
   trapezoidal weights `UnitPartition.trapWeight` summing to `1`, panelwise-to-nodal trapezoidal
   reorganization `UnitPartition.sum_trapezoidal_eq_sum_trapWeight`, and closed-curve uniform
   trapezoidal reduction `sum_uniform_trapWeight_of_closed`.
2. **Polygonal arc-length normalization, finite differences, and `C^2` cubic spline interpolation**:
   polygonal chord-sum length `polygonalLength`, unit-length nodal scaling `normalizeCurveNodes`
   (`polygonalLength_normalizeCurveNodes`), discrete forward-difference derivatives
   `UnitPartition.discreteDeriv` with periodic terminal wrap-around, centered finite differences
   `centeredFiniteDiff` and `discreteSRVF`, and coordinatewise `C^2` clamped cubic spline
   interpolation `cubicSplineInterp` with nodal interpolation and exact affine reproduction.
3. **Discretized registration and mismatch energies**: the trapezoidal diffeomorphism registration
   energy `discrDiffeoEnergy` and its exact agreement `sum_panel_diffeoEnergy_eq_discrDiffeoEnergy`
   with the panelwise trapezoidal sum, the full discrete mismatch energies `discrMismatchEnergy₁`
   and `discrMismatchEnergy₂`, and the literal second-energy display
   `discrMismatchEnergy₂LiteralEq9` together with its orthogonal rotational invariance and
   injective unit-length `SO(2)` counterexample.

## Main declarations

* `UnitPartition`, `UnitPartition.pts_mem_Icc`, `uniformUnitPartition`, `uniformUnitPartition_pts`,
  `eq_uniformUnitPartition_of_shift`, `rescaleToUnitPartition`, `rescaleToUnitPartition_pts`,
  `rescaleToUnitPartition_stepSize`
* `UnitPartition.stepSize`, `UnitPartition.stepSize_def`, `UnitPartition.stepSize_pos`,
  `UnitPartition.sum_stepSize`, `uniformUnitPartition_stepSize`
* `UnitPartition.trapWeight`, `UnitPartition.trapWeight_def`, `UnitPartition.trapWeight_pos`,
  `UnitPartition.sum_trapezoidal_eq_sum_trapWeight`, `UnitPartition.sum_trapWeight_eq_one`,
  `sum_uniform_trapWeight_of_closed`
* `polygonalLength`, `polygonalLength_def`, `polygonalLength_nonneg`, `polygonalLength_smul_nonneg`,
  `normalizeCurveNodes`, `normalizeCurveNodes_def`, `normalizeCurveNodes_apply`,
  `polygonalLength_normalizeCurveNodes`
* `UnitPartition.discreteDeriv`, `UnitPartition.discreteDeriv_def`,
  `UnitPartition.discreteDeriv_last`, `UnitPartition.discreteDeriv_pos`,
  `UnitPartition.discreteDeriv_pts`, `centeredFiniteDiff`, `centeredFiniteDiff_def`,
  `centeredFiniteDiff_affine`, `discreteSRVF`, `discreteSRVF_def`, `discreteSRVF_orthogonal`
* `cubicSplineInterp`, `cubicSplineInterp_def`, `contDiff_two_cubicSplineInterp`,
  `contDiffOn_two_cubicSplineInterp`, `cubicSplineInterp_pts`, `cubicSplineInterp_affine`,
  `cubicSplineInterp_const`
* `discrDiffeoEnergy`, `discrDiffeoEnergy_def`, `discrDiffeoEnergy_nonneg`,
  `sum_panel_diffeoEnergy_eq_discrDiffeoEnergy`, `discrMismatchEnergy₁`,
  `discrMismatchEnergy₁_def`, `discrMismatchEnergy₂`, `discrMismatchEnergy₂_def`,
  `discrMismatchEnergy₂_zero_one_eq_discrDiffeoEnergy`, `discrMismatchEnergy₂LiteralEq9`,
  `discrMismatchEnergy₂LiteralEq9_def`, `discrMismatchEnergy₂LiteralEq9_eq_one_of_orthogonal`,
  `exists_so2_discrMismatchEnergy₂_lt_literalEq9`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 2, lines 218–256: unit-interval partitions, centered finite differences, discrete SRVF,
    discrete diffeomorphism derivatives, clamped cubic spline interpolation, and trapezoidal
    diffeomorphism energy `E(\vec{γ})`.
  - Section 3, lines 606–628: trapezoidal reorganization into nodal weights `h_l'`.
  - Section 4, lines 997–1005, 1131–1146, 1203–1205, and Section 5, lines 1288–1294: shift
    characterization of uniform partitions, discrete mismatch energies
    (`\label{E:discr-energy}`, Procedure 2), and closed-curve uniform trapezoidal reduction.
  - Section 6, lines 1478–1490: polygonal chord-length normalization of discretized curves and
    scaling `[0, T]` partitions (`T > 0`) to partitions of `[0, 1]`.

## Formalization Notes

* Display equation `\label{E:discr2-energy}` (Section 4, line 1136 of arXiv:2409.19380v1) writes
  `∑_{l=1}^N h_l' ‖R q_1(t_0 + t_l) - √(γ̇_l) R q_2(γ_l)‖^2` with an extra factor of `R` on the
  second term, whereas `\label{E:dist2-energy}` (line 966) and Procedure 2 (line 1204) omit the
  second `R`. Formalized literally as `discrMismatchEnergy₂LiteralEq9` alongside
  `discrMismatchEnergy₂`; for orthogonal `R`, `discrMismatchEnergy₂LiteralEq9` is independent of
  `R` (`discrMismatchEnergy₂LiteralEq9_eq_one_of_orthogonal`), as witnessed on injective
  unit-length curves and `SO(2)` in `exists_so2_discrMismatchEnergy₂_lt_literalEq9`.
-/

public section

open Set
open scoped ContDiff Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. Unit-Interval Partitions, Rescaling, & Trapezoidal Quadrature Weights -/

/-- Strictly increasing `N`-node partition `0 = t_0 < t_1 < ... < t_{N-1} = 1` of `[0, 1]`. -/
@[ext]
structure UnitPartition (N : ℕ) where
  /-- Every partition of `[0, 1]` has at least `2` nodes. -/
  hN : 2 ≤ N
  /-- Node coordinates `t_0, ..., t_{N-1}`. -/
  pts : Fin N → ℝ
  /-- Node coordinates are strictly increasing. -/
  strictMono : StrictMono pts
  /-- Initial node coordinate `t_0 = 0`. -/
  pts_zero : pts ⟨0, by omega⟩ = 0
  /-- Terminal node coordinate `t_{N-1} = 1`. -/
  pts_last : pts ⟨N - 1, by omega⟩ = 1

/-- Every node of a `UnitPartition` belongs to `[0, 1]`. -/
theorem UnitPartition.pts_mem_Icc {N : ℕ} (P : UnitPartition N) (l : Fin N) :
    P.pts l ∈ Icc 0 1 := by
  have := P.hN
  exact ⟨P.pts_zero ▸ P.strictMono.monotone (Fin.le_def.mpr (Nat.zero_le l.1)),
    P.pts_last ▸ P.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))⟩

/-- Uniform `N`-node partition `t_l = l / (N - 1)` of `[0, 1]` for `2 ≤ N`. -/
@[expose] noncomputable def uniformUnitPartition {N : ℕ} (hN : 2 ≤ N) : UnitPartition N where
  hN := hN
  pts l := (l : ℝ) / ((N - 1 : ℕ) : ℝ)
  strictMono _ _ hij :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij)
      (by exact_mod_cast (by omega : 0 < N - 1))
  pts_zero := by simp
  pts_last := div_self (by exact_mod_cast (by omega : N - 1 ≠ 0))

/-- Node evaluation of `uniformUnitPartition`. -/
@[simp, grind =]
theorem uniformUnitPartition_pts {N : ℕ} (hN : 2 ≤ N) (l : Fin N) :
    (uniformUnitPartition hN).pts l = (l : ℝ) / ((N - 1 : ℕ) : ℝ) := rfl

/-- Shift-invariance characterization of uniformity: if `t_m + t_1 = t_{m+1}` for every
`m : Fin (N - 1)`, then `P` equals `uniformUnitPartition P.hN`. -/
theorem eq_uniformUnitPartition_of_shift {N : ℕ} (P : UnitPartition N)
    (hshift : ∀ m : Fin (N - 1),
      P.pts ⟨m.1, by have := P.hN; omega⟩ + P.pts ⟨1, P.hN⟩ =
        P.pts ⟨m.1 + 1, by have := P.hN; omega⟩) :
    P = uniformUnitPartition P.hN := by
  have hN := P.hN
  have hmul : ∀ k : ℕ, (hk : k < N) → P.pts ⟨k, hk⟩ = (k : ℝ) * P.pts ⟨1, P.hN⟩ := by
    intro k; induction k with
    | zero => intro _; simpa using P.pts_zero
    | succ k ih =>
      intro hk; rw [← hshift ⟨k, by omega⟩, ih (by omega), Nat.cast_add, Nat.cast_one]; ring
  have hlast := hmul (N - 1) (by omega)
  rw [P.pts_last] at hlast
  have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
  have h1 : P.pts ⟨1, P.hN⟩ = 1 / ((N - 1 : ℕ) : ℝ) := by field_simp [hne]; linarith
  ext l; rw [hmul l.1 l.2, h1, uniformUnitPartition_pts]; ring

/-- Panel step size `h_l = t_{l+1} - t_l` of `P : UnitPartition N` for `l : Fin (N - 1)`. -/
@[expose] def UnitPartition.stepSize {N : ℕ} (P : UnitPartition N) (l : Fin (N - 1)) : ℝ :=
  P.pts ⟨l.1 + 1, by have := P.hN; omega⟩ - P.pts ⟨l.1, by have := P.hN; omega⟩

/-- Definitional unfolding of `UnitPartition.stepSize`. -/
theorem UnitPartition.stepSize_def {N : ℕ} (P : UnitPartition N) (l : Fin (N - 1)) :
    P.stepSize l =
      P.pts ⟨l.1 + 1, by have := P.hN; omega⟩ - P.pts ⟨l.1, by have := P.hN; omega⟩ := rfl

/-- Strict positivity of every panel step size `0 < P.stepSize l`. -/
theorem UnitPartition.stepSize_pos {N : ℕ} (P : UnitPartition N) (l : Fin (N - 1)) :
    0 < P.stepSize l :=
  sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by simp)))

/-- Telescoping sum of panel step sizes across `[0, 1]`: `∑ l, P.stepSize l = 1`. -/
@[simp, grind =]
theorem UnitPartition.sum_stepSize {N : ℕ} (P : UnitPartition N) :
    (∑ l : Fin (N - 1), P.stepSize l) = 1 := by
  have hN := P.hN
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  change (∑ l : Fin K, P.stepSize l) = 1
  have hstep : ∀ l : Fin K, P.stepSize l = P.pts l.succ - P.pts l.castSucc := fun _ ↦ rfl
  simp_rw [hstep, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_castSucc P.pts
  have h2 := Fin.sum_univ_succ P.pts
  have hp0 : P.pts 0 = 0 := P.pts_zero
  have hpK : P.pts (Fin.last K) = 1 := P.pts_last
  linarith

/-- Constant step size `1 / (N - 1)` of `uniformUnitPartition hN`. -/
@[simp, grind =]
theorem uniformUnitPartition_stepSize {N : ℕ} (hN : 2 ≤ N) (l : Fin (N - 1)) :
    (uniformUnitPartition hN).stepSize l = 1 / ((N - 1 : ℕ) : ℝ) := by
  simp only [UnitPartition.stepSize_def, uniformUnitPartition_pts, Nat.cast_add, Nat.cast_one]
  ring

/-- Rescales a strictly increasing `N`-node partition `0 = s_0 < s_1 < ... < s_{N-1} = T` of
`[0, T]` (`0 < T`, `2 ≤ N`) to a `UnitPartition N` of `[0, 1]` via `t_l = s_l / T`. -/
@[expose] noncomputable def rescaleToUnitPartition {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T)
    (s : Fin N → ℝ) (hs : StrictMono s) (hs0 : s ⟨0, by omega⟩ = 0)
    (hslast : s ⟨N - 1, by omega⟩ = T) : UnitPartition N where
  hN := hN
  pts l := s l / T
  strictMono _ _ hij := div_lt_div_of_pos_right (hs hij) hT
  pts_zero := by simp [hs0]
  pts_last := by rw [hslast, div_self hT.ne']

/-- Node evaluation `(rescaleToUnitPartition ...).pts l = s l / T`. -/
@[simp, grind =]
theorem rescaleToUnitPartition_pts {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T)
    (s : Fin N → ℝ) (hs : StrictMono s) (hs0 : s ⟨0, by omega⟩ = 0)
    (hslast : s ⟨N - 1, by omega⟩ = T) (l : Fin N) :
    (rescaleToUnitPartition hN hT s hs hs0 hslast).pts l = s l / T := rfl

/-- Step size of `rescaleToUnitPartition` equals the original panel length divided by `T`. -/
@[simp, grind =]
theorem rescaleToUnitPartition_stepSize {N : ℕ} (hN : 2 ≤ N) {T : ℝ} (hT : 0 < T)
    (s : Fin N → ℝ) (hs : StrictMono s) (hs0 : s ⟨0, by omega⟩ = 0)
    (hslast : s ⟨N - 1, by omega⟩ = T) (l : Fin (N - 1)) :
    (rescaleToUnitPartition hN hT s hs hs0 hslast).stepSize l =
      (s ⟨l.1 + 1, by omega⟩ - s ⟨l.1, by omega⟩) / T := by
  simp only [UnitPartition.stepSize_def, rescaleToUnitPartition_pts, sub_div]

/-- Nodal trapezoidal quadrature weight `h_l'` on `P : UnitPartition N`:
`(t_1 - t_0)/2` at `l = 0`, `(t_{N-1} - t_{N-2})/2` at `l = N - 1`, and
`(t_{l+1} - t_{l-1})/2` for `0 < l < N - 1`. -/
@[expose] noncomputable def UnitPartition.trapWeight {N : ℕ} (P : UnitPartition N)
    (l : Fin N) : ℝ :=
  if _ : l.1 = 0 then
    (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩) / 2
  else if _ : l.1 = N - 1 then
    (P.pts ⟨N - 1, by have := P.hN; omega⟩ - P.pts ⟨N - 2, by have := P.hN; omega⟩) / 2
  else
    (P.pts ⟨l.1 + 1, by omega⟩ - P.pts ⟨l.1 - 1, by omega⟩) / 2

/-- Definitional unfolding of `UnitPartition.trapWeight`. -/
theorem UnitPartition.trapWeight_def {N : ℕ} (P : UnitPartition N) (l : Fin N) :
    P.trapWeight l =
      if _ : l.1 = 0 then
        (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩) / 2
      else if _ : l.1 = N - 1 then
        (P.pts ⟨N - 1, by have := P.hN; omega⟩ - P.pts ⟨N - 2, by have := P.hN; omega⟩) / 2
      else
        (P.pts ⟨l.1 + 1, by omega⟩ - P.pts ⟨l.1 - 1, by omega⟩) / 2 := rfl

private lemma trapWeight_eq_add_ite {N : ℕ} (P : UnitPartition N) (l : Fin N) :
    P.trapWeight l =
      (if hl : l.1 < N - 1 then P.stepSize ⟨l.1, hl⟩ / 2 else 0) +
        (if _ : 0 < l.1 then P.stepSize ⟨l.1 - 1, by omega⟩ / 2 else 0) := by
  have hN := P.hN
  rw [UnitPartition.trapWeight_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals try omega
  · simp [UnitPartition.stepSize_def, h1]
  · simp only [UnitPartition.stepSize_def, zero_add]
    have ha : (⟨l.1 - 1 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hb : (⟨l.1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ha, hb]
  · simp only [UnitPartition.stepSize_def]
    have hp : (⟨l.1 - 1 + 1, by omega⟩ : Fin N) = ⟨l.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp]; ring

/-- Strict positivity of every trapezoidal weight `0 < P.trapWeight l`. -/
theorem UnitPartition.trapWeight_pos {N : ℕ} (P : UnitPartition N) (l : Fin N) :
    0 < P.trapWeight l := by
  have hN := P.hN
  rw [UnitPartition.trapWeight_def]
  split_ifs
  · exact div_pos (sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by simp)))) two_pos
  · exact div_pos (sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by dsimp; omega)))) two_pos
  · exact div_pos (sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by dsimp; omega)))) two_pos

/-- Trapezoidal reorganization identity: the panelwise trapezoidal rule equals the nodal
`trapWeight`-weighted sum. -/
theorem UnitPartition.sum_trapezoidal_eq_sum_trapWeight {N : ℕ} (P : UnitPartition N)
    (f : Fin N → ℝ) :
    (∑ l : Fin (N - 1),
      (1 / 2 : ℝ) * P.stepSize l *
        (f ⟨l.1, by have := P.hN; omega⟩ + f ⟨l.1 + 1, by have := P.hN; omega⟩)) =
      ∑ l : Fin N, P.trapWeight l * f l := by
  have hN := P.hN
  simp_rw [trapWeight_eq_add_ite, add_mul, Finset.sum_add_distrib]
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hsumL : (∑ l : Fin (K + 1),
      (if hl : l.1 < K then P.stepSize ⟨l.1, hl⟩ / 2 else 0) * f l) =
      ∑ m : Fin K, P.stepSize m / 2 * f m.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_irrefl, dite_false,
      zero_mul, add_zero]
    rfl
  have hsumR : (∑ l : Fin (K + 1),
      (if _ : 0 < l.1 then P.stepSize ⟨l.1 - 1, by omega⟩ / 2 else 0) * f l) =
      ∑ m : Fin K, P.stepSize m / 2 * f m.succ := by
    rw [Fin.sum_univ_succ]
    have h0 : (if _ : 0 < (0 : Fin (K + 1)).1 then
        P.stepSize ⟨(0 : Fin (K + 1)).1 - 1, by omega⟩ / 2 else 0) * f 0 = 0 := by simp
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hm : (0 : ℕ) < (m.succ : Fin (K + 1)).1 := by simp
      have hidx : (⟨(m.succ : Fin (K + 1)).1 - 1, by simp⟩ : Fin K) = m := by
        ext; simp
      rw [dite_eq_left_of_eq_true (eq_true hm), hidx]
  change (∑ l : Fin K, (1 / 2 : ℝ) * P.stepSize l * (f l.castSucc + f l.succ)) = _
  simp only [Nat.add_sub_cancel]
  rw [hsumL, hsumR, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- The trapezoidal weights on `[0, 1]` sum to `1`. -/
@[simp, grind =]
theorem UnitPartition.sum_trapWeight_eq_one {N : ℕ} (P : UnitPartition N) :
    (∑ l : Fin N, P.trapWeight l) = 1 := by
  have h := P.sum_trapezoidal_eq_sum_trapWeight (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [← h]
  have h2 : ∀ l : Fin (N - 1), (1 / 2 : ℝ) * P.stepSize l * (1 + 1) = P.stepSize l :=
    fun _ ↦ by ring
  simp_rw [h2]; exact P.sum_stepSize

/-- Closed-curve uniform trapezoidal reduction: if `f` agrees at the two endpoints
(`f_{N-1} = f_0`), the uniform trapezoidal rule reduces to `(1 / (N - 1)) * ∑_{l=0}^{N-2} f_l`. -/
theorem sum_uniform_trapWeight_of_closed {N : ℕ} (hN : 2 ≤ N) {f : Fin N → ℝ}
    (hf : f ⟨N - 1, by omega⟩ = f ⟨0, by omega⟩) :
    (∑ l : Fin N, (uniformUnitPartition hN).trapWeight l * f l) =
      (1 / ((N - 1 : ℕ) : ℝ)) * ∑ l : Fin (N - 1), f ⟨l.1, by omega⟩ := by
  rw [← (uniformUnitPartition hN).sum_trapezoidal_eq_sum_trapWeight f]
  simp_rw [uniformUnitPartition_stepSize]
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hf ⊢
  have hshift : (∑ l : Fin K, f l.succ) = ∑ l : Fin K, f l.castSucc := by
    have h1 := Fin.sum_univ_castSucc f
    have h2 := Fin.sum_univ_succ f
    have hf' : f (Fin.last K) = f 0 := hf
    linarith
  have hcast : (∑ l : Fin K, f ⟨l.1 + 1, by omega⟩) = ∑ l : Fin K, f ⟨l.1, by omega⟩ := hshift
  calc (∑ l : Fin K, (1 / 2 : ℝ) * (1 / (K : ℝ)) * (f ⟨l.1, by omega⟩ + f ⟨l.1 + 1, by omega⟩))
      = (1 / 2 : ℝ) * (1 / (K : ℝ)) *
          ((∑ l : Fin K, f ⟨l.1, by omega⟩) + ∑ l : Fin K, f ⟨l.1 + 1, by omega⟩) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 / (K : ℝ)) * ∑ l : Fin K, f ⟨l.1, by omega⟩ := by rw [hcast]; ring

/-! ### 2. Polygonal Arc-Length Normalization, Finite Differences, & Cubic Spline Interpolation -/

/-- Polygonal chord-sum length `∑_{l=0}^{N-2} ‖β_{l+1} - β_l‖` of a discretized `N`-node curve
`β : Fin N → EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def polygonalLength {d N : ℕ}
    (β : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ l : Fin (N - 1), ‖β ⟨l.1 + 1, by omega⟩ - β ⟨l.1, by omega⟩‖

/-- Definitional unfolding of `polygonalLength`. -/
theorem polygonalLength_def {d N : ℕ} (β : Fin N → EuclideanSpace ℝ (Fin d)) :
    polygonalLength β = ∑ l : Fin (N - 1), ‖β ⟨l.1 + 1, by omega⟩ - β ⟨l.1, by omega⟩‖ := rfl

/-- Nonnegativity of the polygonal chord-sum length `0 ≤ polygonalLength β`. -/
theorem polygonalLength_nonneg {d N : ℕ} (β : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ polygonalLength β :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Positive-homogeneous scaling of `polygonalLength` by nonnegative scalars `0 ≤ c`. -/
theorem polygonalLength_smul_nonneg {d N : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) :
    polygonalLength (fun l ↦ c • β l) = c * polygonalLength β := by
  rw [polygonalLength_def, polygonalLength_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

/-- Nodal scaling `l ↦ (polygonalLength β)⁻¹ • β l` normalizing a discretized curve to unit
polygonal length. -/
@[expose] noncomputable def normalizeCurveNodes {d N : ℕ}
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (polygonalLength β)⁻¹ • β l

/-- Definitional unfolding of `normalizeCurveNodes` as a nodal sequence. -/
theorem normalizeCurveNodes_def {d N : ℕ} (β : Fin N → EuclideanSpace ℝ (Fin d)) :
    normalizeCurveNodes β = fun l ↦ (polygonalLength β)⁻¹ • β l := rfl

/-- Nodal evaluation of `normalizeCurveNodes`. -/
@[simp, grind =]
theorem normalizeCurveNodes_apply {d N : ℕ} (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    normalizeCurveNodes β l = (polygonalLength β)⁻¹ • β l := rfl

/-- Whenever `0 < polygonalLength β`, the normalized nodal curve `normalizeCurveNodes β` has exact
unit polygonal length `polygonalLength (normalizeCurveNodes β) = 1`. -/
theorem polygonalLength_normalizeCurveNodes {d N : ℕ}
    {β : Fin N → EuclideanSpace ℝ (Fin d)} (hpos : 0 < polygonalLength β) :
    polygonalLength (normalizeCurveNodes β) = 1 := by
  rw [normalizeCurveNodes_def, polygonalLength_smul_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Discrete forward-difference derivative `γ̇_l = (γ_{l+1} - γ_l) / h_l` for `l < N - 1`, with
periodic terminal assignment `γ̇_{N-1} = γ̇_0` at `l = N - 1`. -/
@[expose] noncomputable def UnitPartition.discreteDeriv {N : ℕ} (P : UnitPartition N)
    (γ : Fin N → ℝ) (l : Fin N) : ℝ :=
  if hl : l.1 < N - 1 then
    (γ ⟨l.1 + 1, by omega⟩ - γ l) / P.stepSize ⟨l.1, hl⟩
  else
    (γ ⟨1, P.hN⟩ - γ ⟨0, by have := P.hN; omega⟩) /
      P.stepSize ⟨0, by have := P.hN; omega⟩

/-- Definitional unfolding of `UnitPartition.discreteDeriv`. -/
theorem UnitPartition.discreteDeriv_def {N : ℕ} (P : UnitPartition N) (γ : Fin N → ℝ)
    (l : Fin N) :
    P.discreteDeriv γ l =
      if hl : l.1 < N - 1 then
        (γ ⟨l.1 + 1, by omega⟩ - γ l) / P.stepSize ⟨l.1, hl⟩
      else
        (γ ⟨1, P.hN⟩ - γ ⟨0, by have := P.hN; omega⟩) /
          P.stepSize ⟨0, by have := P.hN; omega⟩ := rfl

/-- Terminal wrap-around `P.discreteDeriv γ ⟨N - 1, _⟩ = P.discreteDeriv γ ⟨0, _⟩`. -/
@[simp, grind =]
theorem UnitPartition.discreteDeriv_last {N : ℕ} (P : UnitPartition N) (γ : Fin N → ℝ) :
    P.discreteDeriv γ ⟨N - 1, by have := P.hN; omega⟩ =
      P.discreteDeriv γ ⟨0, by have := P.hN; omega⟩ := by
  have h0 : (0 : ℕ) < N - 1 := by have := P.hN; omega
  simp [UnitPartition.discreteDeriv_def, h0]

/-- Strictly increasing nodal sequences have strictly positive `discreteDeriv` everywhere. -/
theorem UnitPartition.discreteDeriv_pos {N : ℕ} (P : UnitPartition N) {γ : Fin N → ℝ}
    (hγ : StrictMono γ) (l : Fin N) : 0 < P.discreteDeriv γ l := by
  rw [UnitPartition.discreteDeriv_def]
  split_ifs <;> exact div_pos (sub_pos.mpr (hγ (Fin.lt_def.mpr (by simp)))) (P.stepSize_pos _)

/-- Discrete derivative of the identity nodal diffeomorphism `P.pts` equals `1` at every node. -/
@[simp, grind =]
theorem UnitPartition.discreteDeriv_pts {N : ℕ} (P : UnitPartition N) (l : Fin N) :
    P.discreteDeriv P.pts l = 1 := by
  rw [UnitPartition.discreteDeriv_def]
  split_ifs with hl
  · exact div_self (P.stepSize_pos ⟨l.1, hl⟩).ne'
  · exact div_self (P.stepSize_pos ⟨0, by have := P.hN; omega⟩).ne'

/-- Centered finite-difference velocity approximation on `P : UnitPartition N` (with one-sided
secant differences at the two endpoints `l = 0` and `l = N - 1`). -/
@[expose] noncomputable def centeredFiniteDiff {d N : ℕ} (P : UnitPartition N)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if _ : l.1 = 0 then
    (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩)⁻¹ •
      (β ⟨1, P.hN⟩ - β ⟨0, by have := P.hN; omega⟩)
  else if _ : l.1 = N - 1 then
    (P.pts ⟨N - 1, by have := P.hN; omega⟩ - P.pts ⟨N - 2, by have := P.hN; omega⟩)⁻¹ •
      (β ⟨N - 1, by have := P.hN; omega⟩ - β ⟨N - 2, by have := P.hN; omega⟩)
  else
    (P.pts ⟨l.1 + 1, by omega⟩ - P.pts ⟨l.1 - 1, by omega⟩)⁻¹ •
      (β ⟨l.1 + 1, by omega⟩ - β ⟨l.1 - 1, by omega⟩)

/-- Definitional unfolding of `centeredFiniteDiff`. -/
theorem centeredFiniteDiff_def {d N : ℕ} (P : UnitPartition N)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    centeredFiniteDiff P β l =
      if _ : l.1 = 0 then
        (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩)⁻¹ •
          (β ⟨1, P.hN⟩ - β ⟨0, by have := P.hN; omega⟩)
      else if _ : l.1 = N - 1 then
        (P.pts ⟨N - 1, by have := P.hN; omega⟩ - P.pts ⟨N - 2, by have := P.hN; omega⟩)⁻¹ •
          (β ⟨N - 1, by have := P.hN; omega⟩ - β ⟨N - 2, by have := P.hN; omega⟩)
      else
        (P.pts ⟨l.1 + 1, by omega⟩ - P.pts ⟨l.1 - 1, by omega⟩)⁻¹ •
          (β ⟨l.1 + 1, by omega⟩ - β ⟨l.1 - 1, by omega⟩) := rfl

/-- Exactness of `centeredFiniteDiff` on affine curves `t ↦ c + t • v`. -/
theorem centeredFiniteDiff_affine {d N : ℕ} (P : UnitPartition N)
    (c v : EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    centeredFiniteDiff P (fun j ↦ c + P.pts j • v) l = v := by
  have hN := P.hN
  have hsub : ∀ i j : Fin N, i < j →
      (P.pts j - P.pts i)⁻¹ • ((c + P.pts j • v) - (c + P.pts i • v)) = v := fun i j hij ↦ by
    have hne : P.pts j - P.pts i ≠ 0 := (sub_pos.mpr (P.strictMono hij)).ne'
    have hdiff : (c + P.pts j • v) - (c + P.pts i • v) = (P.pts j - P.pts i) • v := by
      rw [sub_smul]; abel
    rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [centeredFiniteDiff_def]
  split_ifs
  · exact hsub _ _ (Fin.lt_def.mpr (by simp))
  · exact hsub _ _ (Fin.lt_def.mpr (by dsimp; omega))
  · exact hsub _ _ (Fin.lt_def.mpr (by dsimp; omega))

/-- Discrete nodal SRVF `q_l = srvfVec (centeredFiniteDiff P β l)` computed from nodal samples. -/
@[expose] noncomputable def discreteSRVF {d N : ℕ} (P : UnitPartition N)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) : EuclideanSpace ℝ (Fin d) :=
  srvfVec (centeredFiniteDiff P β l)

/-- Definitional unfolding of `discreteSRVF`. -/
theorem discreteSRVF_def {d N : ℕ} (P : UnitPartition N)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    discreteSRVF P β l = srvfVec (centeredFiniteDiff P β l) := rfl

/-- Orthogonal equivariance of `discreteSRVF` on nodal curve lists. -/
theorem discreteSRVF_orthogonal {d N : ℕ} (P : UnitPartition N)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (β : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    discreteSRVF P (fun j ↦ Matrix.toEuclideanLin R (β j)) l =
      Matrix.toEuclideanLin R (discreteSRVF P β l) := by
  have hcfd : centeredFiniteDiff P (fun j ↦ Matrix.toEuclideanLin R (β j)) l =
      Matrix.toEuclideanLin R (centeredFiniteDiff P β l) := by
    rw [centeredFiniteDiff_def, centeredFiniteDiff_def]; split_ifs <;> simp [map_smul, map_sub]
  rw [discreteSRVF_def, hcfd, srvfVec_orthogonal hR, discreteSRVF_def]

/-- Coordinatewise `C^2` clamped cubic spline interpolant of `y : Fin M → EuclideanSpace ℝ (Fin d)`
on `P : UnitPartition M`, using the endpoint secant slopes `(y_1 - y_0) / (t_1 - t_0)` and
`(y_{M-1} - y_{M-2}) / (t_{M-1} - t_{M-2})`. -/
@[expose] noncomputable def cubicSplineInterp {d M : ℕ} (P : UnitPartition M)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) (x : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    NumericalAnalysis.clampedCubicSpline (N := M - 1)
      (fun j ↦ P.pts ⟨j.1, by have := P.hN; omega⟩)
      (fun j ↦ y ⟨j.1, by have := P.hN; omega⟩ k)
      ((y ⟨1, P.hN⟩ k - y ⟨0, by have := P.hN; omega⟩ k) /
        (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩))
      ((y ⟨M - 1, by have := P.hN; omega⟩ k - y ⟨M - 2, by have := P.hN; omega⟩ k) /
        (P.pts ⟨M - 1, by have := P.hN; omega⟩ - P.pts ⟨M - 2, by have := P.hN; omega⟩))
      x

/-- Definitional unfolding of `cubicSplineInterp`. -/
theorem cubicSplineInterp_def {d M : ℕ} (P : UnitPartition M)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    cubicSplineInterp P y x =
      WithLp.toLp 2 fun k : Fin d ↦
        NumericalAnalysis.clampedCubicSpline (N := M - 1)
          (fun j ↦ P.pts ⟨j.1, by have := P.hN; omega⟩)
          (fun j ↦ y ⟨j.1, by have := P.hN; omega⟩ k)
          ((y ⟨1, P.hN⟩ k - y ⟨0, by have := P.hN; omega⟩ k) /
            (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩))
          ((y ⟨M - 1, by have := P.hN; omega⟩ k - y ⟨M - 2, by have := P.hN; omega⟩ k) /
            (P.pts ⟨M - 1, by have := P.hN; omega⟩ - P.pts ⟨M - 2, by have := P.hN; omega⟩))
          x := rfl

private lemma strictMono_reindexed_pts {M : ℕ} (P : UnitPartition M) :
    StrictMono (fun j : Fin ((M - 1) + 1) ↦ P.pts ⟨j.1, by have := P.hN; omega⟩) :=
  fun _ _ hij ↦ P.strictMono (Fin.lt_def.mpr hij)

/-- Global `C^2` smoothness of `cubicSplineInterp P y` on `ℝ`. -/
theorem contDiff_two_cubicSplineInterp {d M : ℕ} (P : UnitPartition M)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 2 (cubicSplineInterp P y) := by
  have hK : 1 ≤ M - 1 := by have := P.hN; omega
  exact contDiff_piLp' (p := 2) fun k ↦ by
    simpa [cubicSplineInterp_def] using
      NumericalAnalysis.contDiff_two_clampedCubicSpline hK (strictMono_reindexed_pts P)
        (fun j ↦ y ⟨j.1, by have := P.hN; omega⟩ k)
        ((y ⟨1, P.hN⟩ k - y ⟨0, by have := P.hN; omega⟩ k) /
          (P.pts ⟨1, P.hN⟩ - P.pts ⟨0, by have := P.hN; omega⟩))
        ((y ⟨M - 1, by have := P.hN; omega⟩ k - y ⟨M - 2, by have := P.hN; omega⟩ k) /
          (P.pts ⟨M - 1, by have := P.hN; omega⟩ - P.pts ⟨M - 2, by have := P.hN; omega⟩))

/-- `C^2` smoothness of `cubicSplineInterp P y` on `[0, 1]`. -/
theorem contDiffOn_two_cubicSplineInterp {d M : ℕ} (P : UnitPartition M)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ 2 (cubicSplineInterp P y) (Icc 0 1) :=
  (contDiff_two_cubicSplineInterp P y).contDiffOn

/-- Nodal interpolation property `cubicSplineInterp P y (P.pts j) = y j`. -/
@[simp, grind =]
theorem cubicSplineInterp_pts {d M : ℕ} (P : UnitPartition M)
    (y : Fin M → EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    cubicSplineInterp P y (P.pts j) = y j := by
  have hK : 1 ≤ M - 1 := by have := P.hN; omega
  ext k
  simpa [cubicSplineInterp_def] using
    NumericalAnalysis.clampedCubicSpline_node hK (strictMono_reindexed_pts P)
      (fun i ↦ y ⟨i.1, by have := P.hN; omega⟩ k) _ _ ⟨j.1, by have := P.hN; omega⟩

/-- Exact reproduction of affine functions `x ↦ c + x • v` by `cubicSplineInterp` on all of `ℝ`. -/
theorem cubicSplineInterp_affine {d M : ℕ} (P : UnitPartition M)
    (c v : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    cubicSplineInterp P (fun j ↦ c + P.pts j • v) x = c + x • v := by
  have hM := P.hN
  have hK : 1 ≤ M - 1 := by omega
  have hxK := strictMono_reindexed_pts P
  ext k
  let xK : Fin ((M - 1) + 1) → ℝ := fun j ↦ P.pts ⟨j.1, by omega⟩
  let yK : Fin ((M - 1) + 1) → ℝ := fun j ↦ c.ofLp k + P.pts ⟨j.1, by omega⟩ * v.ofLp k
  change NumericalAnalysis.clampedCubicSpline xK yK
      (((c.ofLp k + P.pts ⟨1, hM⟩ * v.ofLp k) - (c.ofLp k + P.pts ⟨0, by omega⟩ * v.ofLp k)) /
        (P.pts ⟨1, hM⟩ - P.pts ⟨0, by omega⟩))
      (((c.ofLp k + P.pts ⟨M - 1, by omega⟩ * v.ofLp k) -
          (c.ofLp k + P.pts ⟨M - 2, by omega⟩ * v.ofLp k)) /
        (P.pts ⟨M - 1, by omega⟩ - P.pts ⟨M - 2, by omega⟩)) x = c.ofLp k + x * v.ofLp k
  have hne0 : P.pts ⟨1, hM⟩ - P.pts ⟨0, by omega⟩ ≠ 0 :=
    (sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by simp)))).ne'
  have hneN : P.pts ⟨M - 1, by omega⟩ - P.pts ⟨M - 2, by omega⟩ ≠ 0 :=
    (sub_pos.mpr (P.strictMono (Fin.lt_def.mpr (by dsimp; omega)))).ne'
  have hdf0 : ((c.ofLp k + P.pts ⟨1, hM⟩ * v.ofLp k) -
      (c.ofLp k + P.pts ⟨0, by omega⟩ * v.ofLp k)) /
      (P.pts ⟨1, hM⟩ - P.pts ⟨0, by omega⟩) = v.ofLp k := by field_simp [hne0]; ring
  have hdfN : ((c.ofLp k + P.pts ⟨M - 1, by omega⟩ * v.ofLp k) -
      (c.ofLp k + P.pts ⟨M - 2, by omega⟩ * v.ofLp k)) /
      (P.pts ⟨M - 1, by omega⟩ - P.pts ⟨M - 2, by omega⟩) = v.ofLp k := by field_simp [hneN]; ring
  rw [hdf0, hdfN]
  let p : Polynomial ℝ := Polynomial.C (c.ofLp k) + Polynomial.X * Polynomial.C (v.ofLp k)
  have hpdeg : p.natDegree ≤ 3 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_C_le Polynomial.X _).trans (by simp)))
  have hpd : p.derivative = Polynomial.C (v.ofLp k) := by simp [p]
  have hpanel_eq : ∀ i₁ i₂ : Fin ((M - 1) + 1), i₁ < i₂ →
      NumericalAnalysis.hermiteCubicPanelPoly (xK i₁) (xK i₂) (yK i₁) (yK i₂)
        (v.ofLp k) (v.ofLp k) = p := fun i₁ i₂ hi ↦
    (NumericalAnalysis.eq_hermiteCubicPanelPoly_of_natDegree_le_three (hxK hi).ne hpdeg
      (by simp [p, yK]; ring) (by simp [p, yK]; ring)
      (by simp [hpd]) (by simp [hpd])).symm
  have hmInt : NumericalAnalysis.splineSlopes xK yK (v.ofLp k) (v.ofLp k) = fun _ ↦ v.ofLp k := by
    symm; apply NumericalAnalysis.eq_splineSlopes_of_splineSlopeOperator_eq hxK
    rw [NumericalAnalysis.splineSlopeOperator_eq_splineSlopeRHS_iff hxK]
    intro j
    have hext : NumericalAnalysis.extendSlopes (v.ofLp k) (v.ofLp k)
        (fun _ : Fin (M - 1 - 1) ↦ v.ofLp k) = fun _ ↦ v.ofLp k := by
      ext i; simp only [NumericalAnalysis.extendSlopes_def]; split_ifs <;> rfl
    dsimp only
    rw [hext, hpanel_eq ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.lt_def.mpr (by simp)),
      hpanel_eq ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ (Fin.lt_def.mpr (by simp))]
  have hext_all : NumericalAnalysis.extendSlopes (v.ofLp k) (v.ofLp k)
      (NumericalAnalysis.splineSlopes xK yK (v.ofLp k) (v.ofLp k)) = fun _ ↦ v.ofLp k := by
    rw [hmInt]; ext i; simp only [NumericalAnalysis.extendSlopes_def]; split_ifs <;> rfl
  rw [NumericalAnalysis.clampedCubicSpline_def, hext_all,
    NumericalAnalysis.piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hK)]
  set idx := NumericalAnalysis.activeCubicPanel hK xK x
  simp [NumericalAnalysis.hermiteCubicPanel_def, hpanel_eq _ _ idx.castSucc_lt_succ, p]; ring

/-- Exact reproduction of constant vectors by `cubicSplineInterp` on all of `ℝ`. -/
theorem cubicSplineInterp_const {d M : ℕ} (P : UnitPartition M)
    (c : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    cubicSplineInterp P (fun _ ↦ c) x = c := by
  simpa using cubicSplineInterp_affine P c 0 x

/-! ### 3. Discretized Diffeomorphism and Mismatch Energies -/

/-- Discretized diffeomorphism registration energy
`∑_{l=0}^{N-1} h_l' ‖q₁(t_l) - √(γ̇_l) • q₂Interp(γ_l)‖^2` on `P : UnitPartition N`. -/
@[expose] noncomputable def discrDiffeoEnergy {d N : ℕ} (P : UnitPartition N)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N → ℝ) : ℝ :=
  ∑ l : Fin N, P.trapWeight l * ‖q₁ l - Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)‖ ^ 2

/-- Definitional unfolding of `discrDiffeoEnergy`. -/
theorem discrDiffeoEnergy_def {d N : ℕ} (P : UnitPartition N)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N → ℝ) :
    discrDiffeoEnergy P q₁ q₂Interp γ =
      ∑ l : Fin N, P.trapWeight l *
        ‖q₁ l - Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)‖ ^ 2 := rfl

/-- Nonnegativity of `discrDiffeoEnergy`. -/
theorem discrDiffeoEnergy_nonneg {d N : ℕ} (P : UnitPartition N)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N → ℝ) :
    0 ≤ discrDiffeoEnergy P q₁ q₂Interp γ :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.trapWeight_pos l).le (sq_nonneg _)

/-- Exact equality between the panelwise trapezoidal discretization
`∑_{i=0}^{N-2} (1/2) h_i (F_{i+1} + F_i)` and the nodal-weight energy `discrDiffeoEnergy`. -/
theorem sum_panel_diffeoEnergy_eq_discrDiffeoEnergy {d N : ℕ} (P : UnitPartition N)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (γ : Fin N → ℝ) :
    let F : Fin N → ℝ :=
      fun l ↦ ‖q₁ l - Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)‖ ^ 2
    (∑ i : Fin (N - 1),
      (1 / 2 : ℝ) * P.stepSize i *
        (F ⟨i.1 + 1, by have := P.hN; omega⟩ + F ⟨i.1, by have := P.hN; omega⟩)) =
      discrDiffeoEnergy P q₁ q₂Interp γ := by
  intro F
  rw [discrDiffeoEnergy_def, ← P.sum_trapezoidal_eq_sum_trapWeight F]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First discrete mismatch energy `∑_{l=0}^{N-1} h_l' ‖√(γ̇_l) • R q₁(t₀ + γ_l) - q₂(t_l)‖^2`. -/
@[expose] noncomputable def discrMismatchEnergy₁ {d N : ℕ} (P : UnitPartition N)
    (q₁Interp : ℝ → EuclideanSpace ℝ (Fin d)) (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) : ℝ :=
  ∑ l : Fin N, P.trapWeight l *
    ‖Real.sqrt (P.discreteDeriv γ l) • Matrix.toEuclideanLin R (q₁Interp (t₀ + γ l)) - q₂ l‖ ^ 2

/-- Definitional unfolding of `discrMismatchEnergy₁`. -/
theorem discrMismatchEnergy₁_def {d N : ℕ} (P : UnitPartition N)
    (q₁Interp : ℝ → EuclideanSpace ℝ (Fin d)) (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    discrMismatchEnergy₁ P q₁Interp q₂ t₀ R γ =
      ∑ l : Fin N, P.trapWeight l *
        ‖Real.sqrt (P.discreteDeriv γ l) • Matrix.toEuclideanLin R (q₁Interp (t₀ + γ l)) -
          q₂ l‖ ^ 2 := rfl

/-- Second discrete mismatch energy
`∑_{l=0}^{N-1} h_l' ‖R q₁(t₀ + t_l) - √(γ̇_l) • q₂Interp(γ_l)‖^2` used in Procedure 2. -/
@[expose] noncomputable def discrMismatchEnergy₂ {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) : ℝ :=
  ∑ l : Fin N, P.trapWeight l *
    ‖Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) -
      Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)‖ ^ 2

/-- Definitional unfolding of `discrMismatchEnergy₂`. -/
theorem discrMismatchEnergy₂_def {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    discrMismatchEnergy₂ P q₁ q₂Interp t₀ R γ =
      ∑ l : Fin N, P.trapWeight l *
        ‖Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) -
          Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)‖ ^ 2 := rfl

/-- At zero shift `t₀ = 0` and identity rotation `R = 1`, `discrMismatchEnergy₂` specializes to
`discrDiffeoEnergy` on the sampled nodal sequence `l ↦ q₁ (P.pts l)`. -/
theorem discrMismatchEnergy₂_zero_one_eq_discrDiffeoEnergy {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) (γ : Fin N → ℝ) :
    discrMismatchEnergy₂ P q₁ q₂Interp 0 1 γ =
      discrDiffeoEnergy P (fun l ↦ q₁ (P.pts l)) q₂Interp γ := by
  simp [discrMismatchEnergy₂_def, discrDiffeoEnergy_def]

/-- Literal display formula of the second discrete mismatch energy with `R` applied to both terms:
`∑_{l=0}^{N-1} h_l' ‖R q₁(t₀ + t_l) - √(γ̇_l) • R q₂Interp(γ_l)‖^2`. -/
@[expose] noncomputable def discrMismatchEnergy₂LiteralEq9 {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) : ℝ :=
  ∑ l : Fin N, P.trapWeight l *
    ‖Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) -
      Real.sqrt (P.discreteDeriv γ l) • Matrix.toEuclideanLin R (q₂Interp (γ l))‖ ^ 2

/-- Definitional unfolding of `discrMismatchEnergy₂LiteralEq9`. -/
theorem discrMismatchEnergy₂LiteralEq9_def {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    discrMismatchEnergy₂LiteralEq9 P q₁ q₂Interp t₀ R γ =
      ∑ l : Fin N, P.trapWeight l *
        ‖Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) -
          Real.sqrt (P.discreteDeriv γ l) • Matrix.toEuclideanLin R (q₂Interp (γ l))‖ ^ 2 := rfl

private lemma norm_toEuclideanLin_of_orthogonal_discr {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin R v‖ = ‖v‖ := by
  have hRtR : Rᵀ * R = 1 := hR.1
  have hsq : ‖Matrix.toEuclideanLin R v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := fun w ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm, hnorm]
    change dotProduct (R *ᵥ v.ofLp) (R *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin R v), norm_nonneg v]

/-- For every orthogonal matrix `R`, `discrMismatchEnergy₂LiteralEq9` factors `R` out of the
Euclidean norm and reduces to the unrotated value `discrMismatchEnergy₂ P q₁ q₂Interp t₀ 1 γ`,
making it independent of `R`. -/
theorem discrMismatchEnergy₂LiteralEq9_eq_one_of_orthogonal {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (γ : Fin N → ℝ) :
    discrMismatchEnergy₂LiteralEq9 P q₁ q₂Interp t₀ R γ =
      discrMismatchEnergy₂ P q₁ q₂Interp t₀ 1 γ := by
  rw [discrMismatchEnergy₂LiteralEq9_def, discrMismatchEnergy₂_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlin : Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) -
      Real.sqrt (P.discreteDeriv γ l) • Matrix.toEuclideanLin R (q₂Interp (γ l)) =
      Matrix.toEuclideanLin R
        (q₁ (t₀ + P.pts l) - Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)) := by
    rw [map_sub, map_smul]
  have hone : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (q₁ (t₀ + P.pts l)) =
      q₁ (t₀ + P.pts l) := by simp
  rw [hlin, norm_toEuclideanLin_of_orthogonal_discr hR, hone]

/-- Concrete 2D counterexample on injective unit-length planar line-segment curves witnessing that
under a `90°` rotation `R ∈ SO(2)` aligning `q₁ = (1, 0)` with `q₂ = (0, 1)`, the intended
`discrMismatchEnergy₂` achieves `0` whereas `discrMismatchEnergy₂LiteralEq9` remains `2`. -/
theorem exists_so2_discrMismatchEnergy₂_lt_literalEq9 :
    ∃ (P : UnitPartition 2) (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin 2))
      (R : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnitLengthACCurve β₁ ∧ IsUnitLengthACCurve β₂ ∧
      Set.InjOn β₁ (Icc 0 1) ∧ Set.InjOn β₂ (Icc 0 1) ∧
      R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      discrMismatchEnergy₂ P (srvf β₁) (cubicSplineInterp P (fun l ↦ srvf β₂ (P.pts l)))
        0 R P.pts = 0 ∧
      discrMismatchEnergy₂LiteralEq9 P (srvf β₁)
        (cubicSplineInterp P (fun l ↦ srvf β₂ (P.pts l))) 0 R P.pts = 2 := by
  let P := uniformUnitPartition (le_rfl : 2 ≤ 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let β₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
  let β₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₁
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hdβ₁ : ∀ t, deriv β₁ t = e₀ := fun t ↦ by
    simpa [β₁] using ((hasDerivAt_id t).smul_const e₀).deriv
  have hdβ₂ : ∀ t, deriv β₂ t = e₁ := fun t ↦ by
    simpa [β₂] using ((hasDerivAt_id t).smul_const e₁).deriv
  have hsrvf₁ : srvf β₁ = fun _ ↦ e₀ := by
    ext t i; simp [srvf_apply, hdβ₁, srvfVec_def, he₀_norm]
  have hsrvf₂ : srvf β₂ = fun _ ↦ e₁ := by
    ext t i; simp [srvf_apply, hdβ₂, srvfVec_def, he₁_norm]
  have hcd₁ : ContDiff ℝ 1 β₁ := contDiff_id.smul_const e₀
  have hcd₂ : ContDiff ℝ 1 β₂ := contDiff_id.smul_const e₁
  have hac₁ : IsUnitLengthACCurve β₁ :=
    ⟨hcd₁.contDiffOn.absolutelyContinuousOnInterval, by simp [curveLength_def, hdβ₁, he₀_norm]⟩
  have hac₂ : IsUnitLengthACCurve β₂ :=
    ⟨hcd₂.contDiffOn.absolutelyContinuousOnInterval, by simp [curveLength_def, hdβ₂, he₁_norm]⟩
  have hinj₁ : Set.InjOn β₁ (Icc 0 1) := fun s _ t _ hst ↦ by
    simpa [β₁, e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
  have hinj₂ : Set.InjOn β₂ (Icc 0 1) := fun s _ t _ hst ↦ by
    simpa [β₂, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
  have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    refine ⟨⟨?_, ?_⟩, by simp [R, Matrix.det_fin_two]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hRe₀ : Matrix.toEuclideanLin R e₀ = e₁ := by
    ext i; fin_cases i <;> simp [R, e₀, e₁, Matrix.toEuclideanLin, Matrix.toLpLin]
  have hdiff_norm : ‖e₀ - e₁‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [e₀, e₁]; norm_num
  refine ⟨P, β₁, β₂, R, hac₁, hac₂, hinj₁, hinj₂, hR, ?_, ?_⟩
  · simp [discrMismatchEnergy₂_def, hsrvf₁, hsrvf₂, hRe₀]
  · rw [discrMismatchEnergy₂LiteralEq9_eq_one_of_orthogonal P _ _ 0 hR.1 P.pts]
    simp only [discrMismatchEnergy₂_def, hsrvf₁, hsrvf₂, cubicSplineInterp_const,
      UnitPartition.discreteDeriv_pts, Real.sqrt_one, one_smul]
    have hone_e₀ : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) e₀ = e₀ := by simp
    simp_rw [hone_e₀, hdiff_norm, ← Finset.sum_mul, P.sum_trapWeight_eq_one, one_mul]

end Papers.arxiv_2409_19380
