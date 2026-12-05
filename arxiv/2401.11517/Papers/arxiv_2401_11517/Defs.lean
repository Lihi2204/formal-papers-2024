module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.InverseSecant
public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.NumericalAnalysis.Approximation.ClenshawExt
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Core Definitions for the Schläfli Function and Chebyshev Recurrence Algorithm

This module defines the real and angular Schläfli functions, regular spherical simplex content,
geometric packing/kissing/quantizer quantities, the branch-regularized Schläfli functions and ODE
weights, the shifted Chebyshev-interval functions, Clenshaw's backward three-term ODE solver, and
the recursive Chebyshev--Clenshaw approximation algorithm studied in A. A. Shoom, *Computation of
the Schläfli Function* (`arXiv:2401.11517`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_11517.schlafliFn`, `Papers.arxiv_2401_11517.schlafliAngleFn`,
  `Papers.arxiv_2401_11517.regularSphericalSimplexVolume`: real Schläfli function $f_n(x)$,
  dihedral-angle Schläfli function $F_n(\alpha)$, and regular spherical simplex content
  $V_n(\alpha) = 2^{-n} n! S_n F_n(\alpha)$.
* `Papers.arxiv_2401_11517.rogersSpherePackingBound`,
  `Papers.arxiv_2401_11517.coxeterKissingBound`,
  `Papers.arxiv_2401_11517.conwaySloaneQuantizerBound`: Rogers sphere-packing density quantity,
  Coxeter kissing-number bound quantity, and Conway--Sloane quantizer bound quantity.
* `Papers.arxiv_2401_11517.schlafliRegFactor`, `Papers.arxiv_2401_11517.schlafliRegFn`,
  `Papers.arxiv_2401_11517.schlafliWeightFn`, `Papers.arxiv_2401_11517.affineShift`,
  `Papers.arxiv_2401_11517.shiftedRegFn`, `Papers.arxiv_2401_11517.shiftedWeightFn`:
  branch-point normalization factor, regularized Schläfli function $q_n(x)$, ODE weight $g_n(x)$,
  affine map $x_n(y) = y + n$, and shifted functions $Q_n(y)$, $G_n(y)$.
* `Papers.arxiv_2401_11517.clenshawOdeSolve`, `Papers.arxiv_2401_11517.shoomChebyshevCoeffs`,
  `Papers.arxiv_2401_11517.shoomShiftedApprox`, `Papers.arxiv_2401_11517.shoomRegApprox`,
  `Papers.arxiv_2401_11517.shoomSchlafliApprox`, `Papers.arxiv_2401_11517.chebyshevTailError`:
  Clenshaw backward three-term recurrence solver, recursive Chebyshev coefficient generator,
  Clenshaw series evaluators on $[-1, 1]$ and $[n - 1, n + 1]$, and Chebyshev tail truncation
  quantity.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`):
  - `\label{0.0}`, `\label{0.3}` (`main.tex:46-62`): `schlafliAngleFn`,
    `regularSphericalSimplexVolume`, `schlafliFn`.
  - `\label{0.4}`--`\label{0.6}` (`main.tex:65-80`): `rogersSpherePackingBound`,
    `coxeterKissingBound`, `conwaySloaneQuantizerBound`.
  - `\label{1.1a}`, `\label{1.6}` (`main.tex:118-140`): `schlafliFn`,
    `schlafliFn_zero`, `schlafliFn_one`, `schlafliFn_add_two_of_le_neg_one`,
    `schlafliFn_add_two_of_gt_neg_one`.
  - `\label{2.1a}`, `\label{2.5}` (`main.tex:171-190`):
    `schlafliRegFactor`, `schlafliRegFn`, `schlafliWeightFn`.
  - `\label{2.8}`, `\label{2.11}` (`main.tex:203-217`): `affineShift`,
    `shiftedRegFn`, `shiftedWeightFn`.
  - `\label{2.20}`, Appendix (`main.tex:257-262, 287-289, 305-330`):
    `clenshawOdeSolve`, `chebyshevTailError`, `shoomChebyshevCoeffs`, `shoomShiftedApprox`,
    `shoomRegApprox`, `shoomSchlafliApprox`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for statement
discrepancies verified in downstream proof modules.
-/

public section

namespace Papers.arxiv_2401_11517

open Polynomial.Chebyshev
open scoped Nat

/-! ### Real and angular Schläfli functions and geometric quantities -/

/-- The real Schläfli function $f_n(x)$ for dimension index $n \in \mathbb{N}$ and secant parameter
$x \in \mathbb{R}$, defined by $f_0(x) = f_1(x) = 1$ and the recursive integral representations on
$(-\infty, -1]$ and $(-1, +\infty)$. -/
noncomputable def schlafliFn : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | n + 2 => fun x ↦
      if x ≤ -1 then
        (2 : ℝ) ^ (n + 1) / ((n + 2).factorial : ℝ) -
          (1 / Real.pi) *
            ∫ z in x..(-1 : ℝ), schlafliFn n (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1))
      else
        (1 / Real.pi) *
          ∫ z in ((n + 1 : ℕ) : ℝ)..x, schlafliFn n (z - 2) / (z * Real.sqrt (z ^ 2 - 1))

/-- Unapplied definitional unfolding of `schlafliFn` at $n = 0$. -/
theorem schlafliFn_zero_def : schlafliFn 0 = fun _ ↦ 1 := by rfl

/-- Unapplied definitional unfolding of `schlafliFn` at $n = 1$. -/
theorem schlafliFn_one_def : schlafliFn 1 = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem schlafliFn_zero (x : ℝ) : schlafliFn 0 x = 1 := by rfl

@[simp, grind =]
theorem schlafliFn_one (x : ℝ) : schlafliFn 1 x = 1 := by rfl

/-- Recursive unfolding of `schlafliFn (n + 2) x`. -/
theorem schlafliFn_add_two_apply (n : ℕ) (x : ℝ) :
    schlafliFn (n + 2) x =
      if x ≤ -1 then
        (2 : ℝ) ^ (n + 1) / ((n + 2).factorial : ℝ) -
          (1 / Real.pi) *
            ∫ z in x..(-1 : ℝ), schlafliFn n (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1))
      else
        (1 / Real.pi) *
          ∫ z in ((n + 1 : ℕ) : ℝ)..x, schlafliFn n (z - 2) / (z * Real.sqrt (z ^ 2 - 1)) := by
  rfl

/-- Recursive integral formula for `schlafliFn (n + 2) x` on the branch $x \le -1$. -/
theorem schlafliFn_add_two_of_le_neg_one (n : ℕ) {x : ℝ} (hx : x ≤ -1) :
    schlafliFn (n + 2) x =
      (2 : ℝ) ^ (n + 1) / ((n + 2).factorial : ℝ) -
        (1 / Real.pi) *
          ∫ z in x..(-1 : ℝ), schlafliFn n (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)) := by
  rw [schlafliFn_add_two_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Recursive integral formula for `schlafliFn (n + 2) x` on the branch $-1 < x$. -/
theorem schlafliFn_add_two_of_gt_neg_one (n : ℕ) {x : ℝ} (hx : -1 < x) :
    schlafliFn (n + 2) x =
      (1 / Real.pi) *
        ∫ z in ((n + 1 : ℕ) : ℝ)..x, schlafliFn n (z - 2) / (z * Real.sqrt (z ^ 2 - 1)) := by
  rw [schlafliFn_add_two_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- Recursive integral formula for `schlafliFn n x` when $n \ge 2$ and $x \le -1$. -/
theorem schlafliFn_of_ge_two_of_le_neg_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ≤ -1) :
    schlafliFn n x =
      (2 : ℝ) ^ (n - 1) / (n.factorial : ℝ) -
        (1 / Real.pi) *
          ∫ z in x..(-1 : ℝ), schlafliFn (n - 2) (z - 2) / (|z| * Real.sqrt (z ^ 2 - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact schlafliFn_add_two_of_le_neg_one m hx

/-- Recursive integral formula for `schlafliFn n x` when $n \ge 2$ and $-1 < x$. -/
theorem schlafliFn_of_ge_two_of_gt_neg_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : -1 < x) :
    schlafliFn n x =
      (1 / Real.pi) *
        ∫ z in (((n - 1 : ℕ) : ℝ))..x,
          schlafliFn (n - 2) (z - 2) / (z * Real.sqrt (z ^ 2 - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact schlafliFn_add_two_of_gt_neg_one m hx

/-- The angular Schläfli function $F_n(\alpha)$ associated with dihedral angle $2\alpha$, equal to
$1 / n!$ when $\cos(2\alpha) = 0$ (the orthant limit $2\alpha = \pi / 2$) and to
$f_n(\mathrm{sec}(2\alpha))$ otherwise. -/
noncomputable def schlafliAngleFn (n : ℕ) (α : ℝ) : ℝ :=
  if Real.cos (2 * α) = 0 then 1 / (n.factorial : ℝ) else schlafliFn n (Real.sec (2 * α))

/-- Unapplied definitional unfolding of `schlafliAngleFn`. -/
theorem schlafliAngleFn_def (n : ℕ) :
    schlafliAngleFn n = fun α ↦
      if Real.cos (2 * α) = 0 then 1 / (n.factorial : ℝ) else schlafliFn n (Real.sec (2 * α)) := by
  rfl

/-- Pointwise unfolding of `schlafliAngleFn`. -/
theorem schlafliAngleFn_apply (n : ℕ) (α : ℝ) :
    schlafliAngleFn n α =
      if Real.cos (2 * α) = 0 then 1 / (n.factorial : ℝ) else schlafliFn n (Real.sec (2 * α)) := by
  rfl

/-- Evaluation of `schlafliAngleFn n α` when $\cos(2\alpha) = 0$. -/
theorem schlafliAngleFn_of_cos_eq_zero (n : ℕ) {α : ℝ} (hcos : Real.cos (2 * α) = 0) :
    schlafliAngleFn n α = 1 / (n.factorial : ℝ) := by
  rw [schlafliAngleFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcos h]

/-- Evaluation of `schlafliAngleFn n α` when $\cos(2\alpha) \ne 0$. -/
theorem schlafliAngleFn_of_cos_ne_zero (n : ℕ) {α : ℝ} (hcos : Real.cos (2 * α) ≠ 0) :
    schlafliAngleFn n α = schlafliFn n (Real.sec (2 * α)) := by
  rw [schlafliAngleFn_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcos]

/-- Spatial $(n - 1)$-dimensional content $V_n(\alpha) = 2^{-n} n! S_n F_n(\alpha)$ of a regular
spherical simplex of dihedral angle $2\alpha$ on the unit $(n - 1)$-sphere in $\mathbb{R}^n$, where
$S_n = \mathrm{unitSphereArea}(n)$. -/
noncomputable def regularSphericalSimplexVolume (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * (n.factorial : ℝ) * Metric.unitSphereArea n * schlafliAngleFn n α

/-- Unapplied definitional unfolding of `regularSphericalSimplexVolume`. -/
theorem regularSphericalSimplexVolume_def (n : ℕ) :
    regularSphericalSimplexVolume n = fun α ↦
      (2 : ℝ) ^ (-(n : ℤ)) * (n.factorial : ℝ) * Metric.unitSphereArea n *
        schlafliAngleFn n α := by
  rfl

@[simp, grind =]
theorem regularSphericalSimplexVolume_apply (n : ℕ) (α : ℝ) :
    regularSphericalSimplexVolume n α =
      (2 : ℝ) ^ (-(n : ℤ)) * (n.factorial : ℝ) * Metric.unitSphereArea n *
        schlafliAngleFn n α := by
  rfl

/-- Rogers upper-bound quantity $2^{-3n/2} (n + 1)^{1/2} (n!)^2 f_n(n) V_n$ for unit-sphere packing
density in $\mathbb{R}^n$, where $V_n = \mathrm{unitBallVolume}(n)$. -/
noncomputable def rogersSpherePackingBound (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n.factorial : ℝ) ^ 2) *
    schlafliFn n n * Metric.unitBallVolume n

/-- Unapplied definitional unfolding of `rogersSpherePackingBound`. -/
theorem rogersSpherePackingBound_def :
    rogersSpherePackingBound = fun n : ℕ ↦
      (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n.factorial : ℝ) ^ 2) *
        schlafliFn n n * Metric.unitBallVolume n := by
  rfl

@[simp, grind =]
theorem rogersSpherePackingBound_apply (n : ℕ) :
    rogersSpherePackingBound n =
      (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n.factorial : ℝ) ^ 2) *
        schlafliFn n n * Metric.unitBallVolume n := by
  rfl

/-- Coxeter kissing-number upper-bound quantity $\lfloor 2 f_{n-1}(n) / f_n(n) \rfloor$. -/
noncomputable def coxeterKissingBound (n : ℕ) : ℤ :=
  ⌊2 * schlafliFn (n - 1) n / schlafliFn n n⌋

/-- Unapplied definitional unfolding of `coxeterKissingBound`. -/
theorem coxeterKissingBound_def :
    coxeterKissingBound = fun n : ℕ ↦ ⌊2 * schlafliFn (n - 1) n / schlafliFn n n⌋ := by
  rfl

@[simp, grind =]
theorem coxeterKissingBound_apply (n : ℕ) :
    coxeterKissingBound n = ⌊2 * schlafliFn (n - 1) n / schlafliFn n n⌋ := by
  rfl

/-- Conway--Sloane dimensional quantizer bound quantity
$\frac{n + 3 - 2 H_{n + 2}}{4 n (n + 1)} (n + 1)^{1/n} (n!)^{4/n} f_n(n)^{2/n}$, where
$H_m = \sum_{i=1}^m 1 / i$ is the $m$-th harmonic number `harmonic m`. -/
noncomputable def conwaySloaneQuantizerBound (n : ℕ) : ℝ :=
  (((n : ℝ) + 3 - 2 * (harmonic (n + 2) : ℝ)) / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
    ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) ^ ((4 : ℝ) / (n : ℝ))) *
    (schlafliFn n n) ^ ((2 : ℝ) / (n : ℝ))

/-- Unapplied definitional unfolding of `conwaySloaneQuantizerBound`. -/
theorem conwaySloaneQuantizerBound_def :
    conwaySloaneQuantizerBound = fun n : ℕ ↦
      (((n : ℝ) + 3 - 2 * (harmonic (n + 2) : ℝ)) / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) ^ ((4 : ℝ) / (n : ℝ))) *
        (schlafliFn n n) ^ ((2 : ℝ) / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem conwaySloaneQuantizerBound_apply (n : ℕ) :
    conwaySloaneQuantizerBound n =
      (((n : ℝ) + 3 - 2 * (harmonic (n + 2) : ℝ)) / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) ^ ((4 : ℝ) / (n : ℝ))) *
        (schlafliFn n n) ^ ((2 : ℝ) / (n : ℝ)) := by
  rfl

/-! ### Branch-point regularization and affine Chebyshev-interval shift -/

/-- Leading branch-point normalization constant relating $f_n(x)$ and
$(x - n + 1)^{(n - 1)/2} q_n(x)$ for even and odd $n$. -/
noncomputable def schlafliRegFactor (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    (2 : ℝ) ^ n * Real.sqrt n * ((n / 2).factorial : ℝ) /
      (Real.pi ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) ^ 2))
  else
    Real.sqrt n /
      (Real.pi ^ (((n : ℝ) - 1) / 2) * (n.factorial : ℝ) * (((n - 1) / 2).factorial : ℝ))

/-- Unapplied definitional unfolding of `schlafliRegFactor`. -/
theorem schlafliRegFactor_def :
    schlafliRegFactor = fun n : ℕ ↦
      if n % 2 = 0 then
        (2 : ℝ) ^ n * Real.sqrt n * ((n / 2).factorial : ℝ) /
          (Real.pi ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) ^ 2))
      else
        Real.sqrt n /
          (Real.pi ^ (((n : ℝ) - 1) / 2) * (n.factorial : ℝ) *
            (((n - 1) / 2).factorial : ℝ)) := by
  rfl

/-- Formula for `schlafliRegFactor n` when $n$ is even. -/
theorem schlafliRegFactor_of_even {n : ℕ} (hn : Even n) :
    schlafliRegFactor n =
      (2 : ℝ) ^ n * Real.sqrt n * ((n / 2).factorial : ℝ) /
        (Real.pi ^ ((n : ℝ) / 2) * ((n.factorial : ℝ) ^ 2)) := by
  dsimp [schlafliRegFactor]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.even_iff.mp hn) h

/-- Formula for `schlafliRegFactor n` when $n$ is odd. -/
theorem schlafliRegFactor_of_odd {n : ℕ} (hn : Odd n) :
    schlafliRegFactor n =
      Real.sqrt n /
        (Real.pi ^ (((n : ℝ) - 1) / 2) * (n.factorial : ℝ) *
          (((n - 1) / 2).factorial : ℝ)) := by
  dsimp [schlafliRegFactor]
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  exact ite_eq_right_iff.mpr (by omega)

/-- The regularized Schläfli function $q_n(x)$ on $[n - 1, +\infty)$, normalized by
$q_n(n - 1) = 1$ and $f_n(x) = C_n (x - n + 1)^{(n - 1)/2} q_n(x)$ for $x > n - 1$. -/
noncomputable def schlafliRegFn (n : ℕ) (x : ℝ) : ℝ :=
  if x = (n : ℝ) - 1 then 1
  else schlafliFn n x / (schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2))

/-- Unapplied definitional unfolding of `schlafliRegFn`. -/
theorem schlafliRegFn_def (n : ℕ) :
    schlafliRegFn n = fun x ↦
      if x = (n : ℝ) - 1 then 1
      else schlafliFn n x / (schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) := by
  rfl

@[simp, grind =]
theorem schlafliRegFn_self_sub_one (n : ℕ) : schlafliRegFn n ((n : ℝ) - 1) = 1 := by
  simp [schlafliRegFn]

/-- Pointwise formula for `schlafliRegFn n x` away from $x = n - 1$. -/
theorem schlafliRegFn_of_ne (n : ℕ) {x : ℝ} (hx : x ≠ (n : ℝ) - 1) :
    schlafliRegFn n x =
      schlafliFn n x / (schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2)) := by
  dsimp [schlafliRegFn]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Differential-recurrence weight $g_n(x) = \frac{(n - 1)^2 \sqrt{n(n - 2)}}{x \sqrt{x^2 - 1}}$. -/
noncomputable def schlafliWeightFn (n : ℕ) (x : ℝ) : ℝ :=
  (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) / (x * Real.sqrt (x ^ 2 - 1))

/-- Unapplied definitional unfolding of `schlafliWeightFn`. -/
theorem schlafliWeightFn_def (n : ℕ) :
    schlafliWeightFn n = fun x ↦
      (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) /
        (x * Real.sqrt (x ^ 2 - 1)) := by
  rfl

@[simp, grind =]
theorem schlafliWeightFn_apply (n : ℕ) (x : ℝ) :
    schlafliWeightFn n x =
      (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) /
        (x * Real.sqrt (x ^ 2 - 1)) := by
  rfl

/-- Affine coordinate map $x_n(y) = y + n$ sending $y \in [-1, 1]$ onto $x \in [n - 1, n + 1]$. -/
def affineShift (n : ℕ) (y : ℝ) : ℝ := y + (n : ℝ)

/-- Unapplied definitional unfolding of `affineShift`. -/
theorem affineShift_def (n : ℕ) : affineShift n = fun y ↦ y + (n : ℝ) := by rfl

@[simp, grind =]
theorem affineShift_apply (n : ℕ) (y : ℝ) : affineShift n y = y + (n : ℝ) := by rfl

/-- Shifted regularized Schläfli function $Q_n(y) = (q_n \circ x_n)(y) = q_n(y + n)$. -/
noncomputable def shiftedRegFn (n : ℕ) (y : ℝ) : ℝ := schlafliRegFn n (affineShift n y)

/-- Unapplied definitional unfolding of `shiftedRegFn`. -/
theorem shiftedRegFn_def (n : ℕ) :
    shiftedRegFn n = fun y ↦ schlafliRegFn n (affineShift n y) := by
  rfl

/-- Pointwise unfolding of `shiftedRegFn`. -/
theorem shiftedRegFn_apply (n : ℕ) (y : ℝ) :
    shiftedRegFn n y = schlafliRegFn n (y + (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem shiftedRegFn_neg_one (n : ℕ) : shiftedRegFn n (-1) = 1 := by
  rw [shiftedRegFn_apply, show (-1 : ℝ) + (n : ℝ) = (n : ℝ) - 1 by ring, schlafliRegFn_self_sub_one]

/-- Shifted ODE weight function
$G_n(y) = \frac{(n - 1)^2 \sqrt{n(n - 2)}}{(y + n) \sqrt{(y + n)^2 - 1}}$. -/
noncomputable def shiftedWeightFn (n : ℕ) (y : ℝ) : ℝ :=
  (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) /
    ((y + (n : ℝ)) * Real.sqrt ((y + (n : ℝ)) ^ 2 - 1))

/-- Unapplied definitional unfolding of `shiftedWeightFn`. -/
theorem shiftedWeightFn_def (n : ℕ) :
    shiftedWeightFn n = fun y ↦
      (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) /
        ((y + (n : ℝ)) * Real.sqrt ((y + (n : ℝ)) ^ 2 - 1)) := by
  rfl

@[simp, grind =]
theorem shiftedWeightFn_apply (n : ℕ) (y : ℝ) :
    shiftedWeightFn n y =
      (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 2))) /
        ((y + (n : ℝ)) * Real.sqrt ((y + (n : ℝ)) ^ 2 - 1)) := by
  rfl

/-! ### Clenshaw backward ODE recurrence solver and Chebyshev algorithm -/

/-- Backward three-term recurrence solver computing the $1$-indexed Chebyshev coefficients
$a_N, a_{N-1}, \dots, a_1$ of the polynomial solution to
$2(1 + y) Q'_n(y) + (n - 1) Q_n(y) \approx D_n(y)$ from right-hand-side Chebyshev coefficients $d$,
with zero-padding for $k = 0$ and $k > N$. -/
noncomputable def clenshawOdeSolve (N n : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ N < k then 0
  else if k = N then
    d N / (2 * (N : ℝ) + (n : ℝ) - 3)
  else if k + 1 = N then
    (d (N - 1) - 4 * ((N : ℝ) - 1) * clenshawOdeSolve N n d N) /
      (2 * (N : ℝ) + (n : ℝ) - 5)
  else
    (d k - d (k + 2) + ((n : ℝ) - 2 * (k : ℝ) - 3) * clenshawOdeSolve N n d (k + 2) -
        4 * (k : ℝ) * clenshawOdeSolve N n d (k + 1)) /
      (2 * (k : ℝ) + (n : ℝ) - 3)
termination_by N + 1 - k
decreasing_by all_goals omega

@[simp, grind =]
theorem clenshawOdeSolve_zero_right (N n : ℕ) (d : ℕ → ℝ) :
    clenshawOdeSolve N n d 0 = 0 := by
  rw [clenshawOdeSolve]; simp

/-- Vanishing of `clenshawOdeSolve N n d k` above truncation order $N$. -/
theorem clenshawOdeSolve_of_gt {N k : ℕ} (hk : N < k) (n : ℕ) (d : ℕ → ℝ) :
    clenshawOdeSolve N n d k = 0 := by
  rw [clenshawOdeSolve, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hk) h]

@[simp, grind =]
theorem clenshawOdeSolve_zero_left (n : ℕ) (d : ℕ → ℝ) (k : ℕ) :
    clenshawOdeSolve 0 n d k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact clenshawOdeSolve_zero_right 0 n d
  · exact clenshawOdeSolve_of_gt (Nat.pos_of_ne_zero hk) n d

/-- Top-mode formula $a_N = d_N / (2N + n - 3)$ for $N \ge 1$. -/
theorem clenshawOdeSolve_self {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (d : ℕ → ℝ) :
    clenshawOdeSolve N n d N = d N / (2 * (N : ℝ) + (n : ℝ) - 3) := by
  rw [clenshawOdeSolve, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]

/-- Sub-leading mode formula $a_{N-1} = (d_{N-1} - 4(N - 1)a_N) / (2N + n - 5)$ for $N \ge 2$. -/
theorem clenshawOdeSolve_pred {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (d : ℕ → ℝ) :
    clenshawOdeSolve N n d (N - 1) =
      (d (N - 1) - 4 * ((N : ℝ) - 1) * clenshawOdeSolve N n d N) /
        (2 * (N : ℝ) + (n : ℝ) - 5) := by
  conv_lhs => rw [clenshawOdeSolve]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (by omega)]

/-- Interior backward step for `clenshawOdeSolve N n d k` when $1 \le k$ and $k + 2 \le N$. -/
theorem clenshawOdeSolve_of_add_two_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 2 ≤ N) (n : ℕ)
    (d : ℕ → ℝ) :
    clenshawOdeSolve N n d k =
      (d k - d (k + 2) + ((n : ℝ) - 2 * (k : ℝ) - 3) * clenshawOdeSolve N n d (k + 2) -
          4 * (k : ℝ) * clenshawOdeSolve N n d (k + 1)) /
        (2 * (k : ℝ) + (n : ℝ) - 3) := by
  conv_lhs => rw [clenshawOdeSolve]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]

/-- Recursive Chebyshev coefficient generator implementing Steps 1--9 of the Appendix algorithm:
for $n \in \{2, 3\}$ it returns the discrete Chebyshev coefficients of the seed $Q_n$, for
$n \in \{4, 5\}$ it solves the backward recurrence from the discrete Chebyshev coefficients of
$G_n Q_{n-2}$, and for $n \ge 6$ it steps by $2$ using discrete Chebyshev coefficients of $G_n$,
truncated Chebyshev multiplication, and `clenshawOdeSolve`. -/
noncomputable def shoomChebyshevCoeffs (N : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | 2 => chebyshevZeroCoeff N (shiftedRegFn 2)
  | 3 => chebyshevZeroCoeff N (shiftedRegFn 3)
  | 4 =>
      clenshawOdeSolve N 4
        (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 4 y * shiftedRegFn 2 y))
  | 5 =>
      clenshawOdeSolve N 5
        (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 5 y * shiftedRegFn 3 y))
  | p + 6 =>
      let prev := shoomChebyshevCoeffs N (p + 4)
      let c := chebyshevZeroCoeff N (shiftedWeightFn (p + 6))
      let d := chebyshevTruncatedMulCoeff N c prev
      clenshawOdeSolve N (p + 6) d

/-- Seed step $p = 4$ of `shoomChebyshevCoeffs`. -/
theorem shoomChebyshevCoeffs_four (N : ℕ) :
    shoomChebyshevCoeffs N 4 =
      clenshawOdeSolve N 4
        (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 4 y * shiftedRegFn 2 y)) := by
  rfl

/-- Seed step $p = 5$ of `shoomChebyshevCoeffs`. -/
theorem shoomChebyshevCoeffs_five (N : ℕ) :
    shoomChebyshevCoeffs N 5 =
      clenshawOdeSolve N 5
        (chebyshevZeroCoeff N (fun y ↦ shiftedWeightFn 5 y * shiftedRegFn 3 y)) := by
  rfl

/-- Inductive step $p \mapsto p + 2$ ($p \ge 4$, i.e. $n \ge 6$) of `shoomChebyshevCoeffs`,
corresponding to Steps 6--8 of the Appendix algorithm. -/
theorem shoomChebyshevCoeffs_add_two_of_four_le (N : ℕ) {p : ℕ} (hp : 4 ≤ p) :
    shoomChebyshevCoeffs N (p + 2) =
      clenshawOdeSolve N (p + 2)
        (chebyshevTruncatedMulCoeff N (chebyshevZeroCoeff N (shiftedWeightFn (p + 2)))
          (shoomChebyshevCoeffs N p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rfl

/-- Clenshaw evaluation of the computed Chebyshev series on $y \in [-1, 1]$ (Last step of the
Appendix algorithm). -/
noncomputable def shoomShiftedApprox (N n : ℕ) (y : ℝ) : ℝ :=
  clenshawHalved N (shoomChebyshevCoeffs N n) y

/-- Unapplied definitional unfolding of `shoomShiftedApprox`. -/
theorem shoomShiftedApprox_def (N n : ℕ) :
    shoomShiftedApprox N n = fun y ↦ clenshawHalved N (shoomChebyshevCoeffs N n) y := by
  rfl

@[simp, grind =]
theorem shoomShiftedApprox_apply (N n : ℕ) (y : ℝ) :
    shoomShiftedApprox N n y = clenshawHalved N (shoomChebyshevCoeffs N n) y := by
  rfl

/-- Approximation of $q_n(x)$ on $[n - 1, n + 1]$ obtained from `shoomShiftedApprox` via the inverse
shift $y(x) = x - n$. -/
noncomputable def shoomRegApprox (N n : ℕ) (x : ℝ) : ℝ :=
  shoomShiftedApprox N n (x - (n : ℝ))

/-- Unapplied definitional unfolding of `shoomRegApprox`. -/
theorem shoomRegApprox_def (N n : ℕ) :
    shoomRegApprox N n = fun x ↦ shoomShiftedApprox N n (x - (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem shoomRegApprox_apply (N n : ℕ) (x : ℝ) :
    shoomRegApprox N n x = shoomShiftedApprox N n (x - (n : ℝ)) := by
  rfl

/-- Approximation of the Schläfli function $f_n(x)$ on $[n - 1, n + 1]$ reconstructed from
`shoomRegApprox` via the branch-point factorizations `(2.3a)` and `(2.3b)`. -/
noncomputable def shoomSchlafliApprox (N n : ℕ) (x : ℝ) : ℝ :=
  schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) * shoomRegApprox N n x

/-- Unapplied definitional unfolding of `shoomSchlafliApprox`. -/
theorem shoomSchlafliApprox_def (N n : ℕ) :
    shoomSchlafliApprox N n = fun x ↦
      schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) *
        shoomRegApprox N n x := by
  rfl

@[simp, grind =]
theorem shoomSchlafliApprox_apply (N n : ℕ) (x : ℝ) :
    shoomSchlafliApprox N n x =
      schlafliRegFactor n * (x - (n : ℝ) + 1) ^ (((n : ℝ) - 1) / 2) *
        shoomRegApprox N n x := by
  rfl

/-- Chebyshev series absolute tail truncation error $\epsilon = \sum_{i = N + 1}^\infty |a_i|$. -/
noncomputable def chebyshevTailError (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, |a (N + 1 + j)|

/-- Unapplied definitional unfolding of `chebyshevTailError`. -/
theorem chebyshevTailError_def (N : ℕ) :
    chebyshevTailError N = fun a ↦ ∑' j : ℕ, |a (N + 1 + j)| := by
  rfl

@[simp, grind =]
theorem chebyshevTailError_apply (N : ℕ) (a : ℕ → ℝ) :
    chebyshevTailError N a = ∑' j : ℕ, |a (N + 1 + j)| := by
  rfl

end Papers.arxiv_2401_11517
