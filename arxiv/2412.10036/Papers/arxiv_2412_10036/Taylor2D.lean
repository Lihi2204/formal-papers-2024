module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_10036.ExpSeries
public import Papers.arxiv_2412_10036.GaussianKernel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Multivariate 2D Taylor Theory and Generic 2D Laplacian LTE Reduction

This module builds the multivariate $C^N$ Taylor expansion engine on $\mathbb{R}^2$ and the
generic local truncation error reduction for orbit-symmetric 2D Laplacian RBF-HFD stencils:

1. **Higher-order 2D partial derivative calculus**: Clairaut/Schwarz symmetry
   `partialDeriv2D_10_01_comm`, smoothness inheritance `contDiff_partialDeriv2D`, and directional
   Leibniz expansion `iteratedDeriv_slice_2D`.
2. **Multivariate 2D Taylor expansions**: `taylor_shift_2D_isBigO` and
   `taylor_shift_laplacian2D_isBigO`.
3. **Generic 2D Laplacian LTE reduction**: `lap2DApprox`, `lap2DLTE`, `lap2DPolyTau`, and
   `lap2DLTE_sub_polyTau_isBigO`.
4. **Canonical carrier bridges**: `gaussian2D_eq_exp_norm` and
   `laplacian2D_eq_innerProductSpace_laplacian` connecting `gaussian2D` and `laplacian2D` on
   `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)` and `Laplacian.laplacian`.

## Main declarations

* `Papers.arxiv_2412_10036.partialDeriv2D_10_01_comm`,
  `Papers.arxiv_2412_10036.contDiff_partialDeriv2D`,
  `Papers.arxiv_2412_10036.iteratedDeriv_slice_2D`,
  `Papers.arxiv_2412_10036.taylor_shift_2D_isBigO`,
  `Papers.arxiv_2412_10036.taylor_shift_laplacian2D_isBigO`
* `Papers.arxiv_2412_10036.lap2DApprox`,
  `Papers.arxiv_2412_10036.lap2DLTE`,
  `Papers.arxiv_2412_10036.lap2DPolyTau`,
  `Papers.arxiv_2412_10036.lap2DLTE_sub_polyTau_isBigO`
* `Papers.arxiv_2412_10036.gaussian2D_eq_exp_norm`,
  `Papers.arxiv_2412_10036.laplacian2D_eq_innerProductSpace_laplacian`

## Source correspondence

Supports Section 5 (`\label{Two_dimensional_Laplacian_approximation}`, lines 540–775) of
`main.tex` (`arXiv:2412.10036v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. Multivariate 2D Smooth Taylor Theory -/

/-- `partialDeriv2D 0 0 u p = u p`. -/
theorem partialDeriv2D_zero_zero (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 0 u p = u p := by
  rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_zero]

/-- First $x$-partial derivative as Fréchet derivative along `(1, 0)`. -/
theorem partialDeriv2D_eq_fderiv_10 {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) :
    partialDeriv2D 1 0 u p = fderiv ℝ u p (1, 0) := by
  rw [partialDeriv2D_def, iteratedDeriv_one]
  simp only [iteratedDeriv_zero]
  have h1 : HasDerivAt (fun x ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

/-- First $y$-partial derivative as Fréchet derivative along `(0, 1)`. -/
theorem partialDeriv2D_eq_fderiv_01 {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) :
    partialDeriv2D 0 1 u p = fderiv ℝ u p (0, 1) := by
  rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
  have h1 : HasDerivAt (fun y ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

/-- Smoothness inheritance for `partialDeriv2D 0 1 u`. -/
theorem contDiff_partialDeriv2D_01 {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) u) :
    ContDiff ℝ (k : ℕ∞) (partialDeriv2D 0 1 u) := by
  have heq : partialDeriv2D 0 1 u = fun p : ℝ × ℝ ↦ fderiv ℝ u p (0, 1) := by
    ext p; exact partialDeriv2D_eq_fderiv_01 ((hu.differentiable (by simp)).differentiableAt)
  rw [heq]
  have hfd : ContDiff ℝ (k : ℕ∞) (fderiv ℝ u) := by
    have hu' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) u := by simpa [Nat.cast_add] using hu
    exact hu'.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

/-- Smoothness inheritance for `partialDeriv2D 1 0 u`. -/
theorem contDiff_partialDeriv2D_10 {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) u) :
    ContDiff ℝ (k : ℕ∞) (partialDeriv2D 1 0 u) := by
  have heq : partialDeriv2D 1 0 u = fun p : ℝ × ℝ ↦ fderiv ℝ u p (1, 0) := by
    ext p; exact partialDeriv2D_eq_fderiv_10 ((hu.differentiable (by simp)).differentiableAt)
  rw [heq]
  have hfd : ContDiff ℝ (k : ℕ∞) (fderiv ℝ u) := by
    have hu' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) u := by simpa [Nat.cast_add] using hu
    exact hu'.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

/-- Step `m + 1` in $x$-order as outer `partialDeriv2D 1 0`. -/
theorem partialDeriv2D_succ_left (m n : ℕ) (u : ℝ × ℝ → ℝ) :
    partialDeriv2D (m + 1) n u = partialDeriv2D 1 0 (partialDeriv2D m n u) := by
  ext p
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

/-- Step `n + 1` in $y$-order as outer `partialDeriv2D 0 1`. -/
theorem partialDeriv2D_zero_succ (n : ℕ) (u : ℝ × ℝ → ℝ) :
    partialDeriv2D 0 (n + 1) u = partialDeriv2D 0 1 (partialDeriv2D 0 n u) := by
  ext p
  simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ]

/-- Smoothness inheritance for `partialDeriv2D 0 n u`. -/
theorem contDiff_partialDeriv2D_zero_n {n k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((n + k : ℕ) : ℕ∞) u) :
    ContDiff ℝ (k : ℕ∞) (partialDeriv2D 0 n u) := by
  induction n generalizing k with
  | zero =>
    have heq : partialDeriv2D 0 0 u = u := funext fun p ↦ partialDeriv2D_zero_zero u p
    rw [heq]; simpa using hu
  | succ n ih =>
    rw [partialDeriv2D_zero_succ]
    apply contDiff_partialDeriv2D_01
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu

/-- Smoothness inheritance for arbitrary `partialDeriv2D m n u`. -/
theorem contDiff_partialDeriv2D {m n k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + n + k : ℕ) : ℕ∞) u) :
    ContDiff ℝ (k : ℕ∞) (partialDeriv2D m n u) := by
  induction m generalizing k with
  | zero =>
    apply contDiff_partialDeriv2D_zero_n
    simpa [Nat.zero_add] using hu
  | succ m ih =>
    rw [partialDeriv2D_succ_left]
    apply contDiff_partialDeriv2D_10
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu

/-- Schwarz/Clairaut symmetry of mixed partials for $C^2$ functions on $\mathbb{R}^2$. -/
theorem partialDeriv2D_10_01_comm {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (2 : ℕ∞) u) (p : ℝ × ℝ) :
    partialDeriv2D 1 0 (partialDeriv2D 0 1 u) p = partialDeriv2D 0 1 (partialDeriv2D 1 0 u) p := by
  have h01 : ContDiff ℝ (1 : ℕ∞) (partialDeriv2D 0 1 u) := contDiff_partialDeriv2D_01 hu
  have h10 : ContDiff ℝ (1 : ℕ∞) (partialDeriv2D 1 0 u) := contDiff_partialDeriv2D_10 hu
  rw [partialDeriv2D_eq_fderiv_10 (h01.differentiable (by simp)).differentiableAt,
      partialDeriv2D_eq_fderiv_01 (h10.differentiable (by simp)).differentiableAt]
  have heq01 : partialDeriv2D 0 1 u = fun q ↦ fderiv ℝ u q (0, 1) := by
    ext q; exact partialDeriv2D_eq_fderiv_01 (hu.differentiable (by simp)).differentiableAt
  have heq10 : partialDeriv2D 1 0 u = fun q ↦ fderiv ℝ u q (1, 0) := by
    ext q; exact partialDeriv2D_eq_fderiv_10 (hu.differentiable (by simp)).differentiableAt
  have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p := by
    have hu' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u := by norm_cast
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ u) := hu'.fderiv_right (by norm_cast)
    exact (hcd1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : fderiv ℝ (fun q ↦ fderiv ℝ u q (0, 1)) p (1, 0) =
      fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) := by
    have hclm := (hfd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).fderiv
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hclm
  have h2 : fderiv ℝ (fun q ↦ fderiv ℝ u q (1, 0)) p (0, 1) =
      fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0) := by
    have hclm := (hfd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).fderiv
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hclm
  rw [heq01, heq10, h1, h2]
  have hsym := hu.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)
  exact hsym.eq (1, 0) (0, 1)

/-- Step `n + 1` in $y$-order commutes past `m` $x$-derivatives for $C^{m+n+1}$ functions. -/
theorem partialDeriv2D_succ_right {m n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + n + 1 : ℕ) : ℕ∞) u) :
    partialDeriv2D m (n + 1) u = partialDeriv2D 0 1 (partialDeriv2D m n u) := by
  induction m generalizing n u with
  | zero => exact partialDeriv2D_zero_succ n u
  | succ m ih =>
    rw [partialDeriv2D_succ_left]
    have hu' : ContDiff ℝ ((m + (n + 1) + 1 : ℕ) : ℕ∞) u := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu
    have ih' : partialDeriv2D m (n + 1) u = partialDeriv2D 0 1 (partialDeriv2D m n u) :=
      ih (hu'.of_le (by norm_cast; omega))
    rw [ih']
    ext p
    have hu2 : ContDiff ℝ (2 : ℕ∞) (partialDeriv2D m n u) :=
      contDiff_partialDeriv2D (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu)
    rw [partialDeriv2D_10_01_comm hu2 p, ← partialDeriv2D_succ_left]

/-- Composition of `partialDeriv2D m n` with `partialDeriv2D 1 0`. -/
theorem partialDeriv2D_comp_10 {m n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + n + 1 : ℕ) : ℕ∞) u) :
    partialDeriv2D m n (partialDeriv2D 1 0 u) = partialDeriv2D (m + 1) n u := by
  induction n generalizing m u with
  | zero =>
    ext p
    simp only [partialDeriv2D_def, iteratedDeriv_zero]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
    simp only [← Function.iterate_add_apply, Nat.add_comm m 1]
  | succ n ihn =>
    rw [partialDeriv2D_succ_right (contDiff_partialDeriv2D_10
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu)),
        partialDeriv2D_succ_right (hu.of_le (by norm_cast; omega)),
        ihn (hu.of_le (by norm_cast; omega))]

/-- Composition of `partialDeriv2D m n` with `partialDeriv2D 0 1`. -/
theorem partialDeriv2D_comp_01 {m n : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((m + n + 1 : ℕ) : ℕ∞) u) :
    partialDeriv2D m n (partialDeriv2D 0 1 u) = partialDeriv2D m (n + 1) u := by
  have h1 : partialDeriv2D m n (partialDeriv2D 0 1 u) =
      partialDeriv2D 0 1 (partialDeriv2D m n u) := by
    induction m generalizing n u with
    | zero =>
      ext p
      simp only [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
      have hs : deriv^[n] (deriv (fun y ↦ u (p.1, y))) =
          deriv (deriv^[n] (fun y ↦ u (p.1, y))) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact congrFun hs p.2
    | succ m ihm =>
      rw [partialDeriv2D_succ_left]
      have hsub := ihm (n := n) (hu.of_le (by norm_cast; omega))
      rw [hsub]
      rw [partialDeriv2D_succ_left]
      ext q
      have hv2 : ContDiff ℝ (2 : ℕ∞) (partialDeriv2D m n u) :=
        contDiff_partialDeriv2D (hu.of_le (by norm_cast; omega))
      have hzero : partialDeriv2D 0 0 (partialDeriv2D 0 1 (partialDeriv2D m n u)) =
          partialDeriv2D 0 1 (partialDeriv2D m n u) := by
        ext r; exact partialDeriv2D_zero_zero _ r
      rw [hzero, partialDeriv2D_10_01_comm hv2 q, ← partialDeriv2D_succ_left]
  have h2 := partialDeriv2D_succ_right (m := m) (n := n) hu
  rw [h1, ← h2]

/-- Iterated directional derivative along $s \mapsto p + s (dx, dy)$ via binomial partial
derivative expansion. -/
theorem iteratedDeriv_slice_2D {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((k : ℕ) : ℕ∞) u) (dx dy : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ u (p.1 + dx * s, p.2 + dy * s)) t =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
        partialDeriv2D i (k - i) u (p.1 + dx * t, p.2 + dy * t) := by
  induction k generalizing u with
  | zero =>
    simp only [iteratedDeriv_zero, zero_add, Finset.range_one, zero_tsub, pow_zero, mul_one,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul]
    rw [partialDeriv2D_zero_zero]
  | succ k ih =>
    have hu1 : ContDiff ℝ (1 : ℕ∞) u := hu.of_le (by norm_cast; omega)
    have hderiv : deriv (fun s : ℝ ↦ u (p.1 + dx * s, p.2 + dy * s)) =
        fun s : ℝ ↦ (dx * partialDeriv2D 1 0 u (p.1 + dx * s, p.2 + dy * s) +
          dy * partialDeriv2D 0 1 u (p.1 + dx * s, p.2 + dy * s)) := by
      ext s
      have hd := (hu1.differentiable (by simp)).differentiableAt
        (x := (p.1 + dx * s, p.2 + dy * s))
      have hg : HasDerivAt (fun r : ℝ ↦ (p.1 + dx * r, p.2 + dy * r)) (dx, dy) s := by
        simpa using ((hasDerivAt_const s p.1).add ((hasDerivAt_id s).const_mul dx)).prodMk
          ((hasDerivAt_const s p.2).add ((hasDerivAt_id s).const_mul dy))
      have hcomp := (hd.hasFDerivAt.comp_hasDerivAt s hg).deriv
      change deriv (fun s ↦ u (p.1 + dx * s, p.2 + dy * s)) s = _ at hcomp
      rw [hcomp, partialDeriv2D_eq_fderiv_10 hd, partialDeriv2D_eq_fderiv_01 hd]
      have hvec : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [iteratedDeriv_succ', hderiv]
    have hcd10 : ContDiff ℝ ((k : ℕ) : ℕ∞) (partialDeriv2D 1 0 u) :=
      contDiff_partialDeriv2D_10 (by simpa [Nat.add_comm] using hu)
    have hcd01 : ContDiff ℝ ((k : ℕ) : ℕ∞) (partialDeriv2D 0 1 u) :=
      contDiff_partialDeriv2D_01 (by simpa [Nat.add_comm] using hu)
    have hlin : ContDiff ℝ ((k : ℕ) : ℕ∞) (fun s : ℝ ↦ (p.1 + dx * s, p.2 + dy * s)) :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
        (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hf1 : ContDiff ℝ ((k : ℕ) : ℕ∞)
        (fun s : ℝ ↦ dx * partialDeriv2D 1 0 u (p.1 + dx * s, p.2 + dy * s)) :=
      contDiff_const.mul (hcd10.comp hlin)
    have hf2 : ContDiff ℝ ((k : ℕ) : ℕ∞)
        (fun s : ℝ ↦ dy * partialDeriv2D 0 1 u (p.1 + dx * s, p.2 + dy * s)) :=
      contDiff_const.mul (hcd01.comp hlin)
    have hadd := iteratedDeriv_add (hf1.contDiffAt (x := t)) (hf2.contDiffAt (x := t))
    change iteratedDeriv k
        (fun s ↦ dx * partialDeriv2D 1 0 u (p.1 + dx * s, p.2 + dy * s) +
          dy * partialDeriv2D 0 1 u (p.1 + dx * s, p.2 + dy * s)) t =
      iteratedDeriv k (fun s ↦ dx * partialDeriv2D 1 0 u (p.1 + dx * s, p.2 + dy * s)) t +
      iteratedDeriv k (fun s ↦ dy * partialDeriv2D 0 1 u (p.1 + dx * s, p.2 + dy * s)) t at hadd
    rw [hadd, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      ih hcd10, ih hcd01]
    have hL : ∀ i ∈ Finset.range (k + 1),
        partialDeriv2D i (k - i) (partialDeriv2D 1 0 u) (p.1 + dx * t, p.2 + dy * t) =
        partialDeriv2D (i + 1) (k - i) u (p.1 + dx * t, p.2 + dy * t) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hu_sub : ContDiff ℝ ((i + (k - i) + 1 : ℕ) : ℕ∞) u := by
        simpa [Nat.add_sub_of_le hik] using hu
      exact congrFun (partialDeriv2D_comp_10 hu_sub) _
    have hR : ∀ i ∈ Finset.range (k + 1),
        partialDeriv2D i (k - i) (partialDeriv2D 0 1 u) (p.1 + dx * t, p.2 + dy * t) =
        partialDeriv2D i (k - i + 1) u (p.1 + dx * t, p.2 + dy * t) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hu_sub : ContDiff ℝ ((i + (k - i) + 1 : ℕ) : ℕ∞) u := by
        simpa [Nat.add_sub_of_le hik] using hu
      exact congrFun (partialDeriv2D_comp_01 hu_sub) _
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsL : (∑ x ∈ Finset.range (k + 1),
        dx * ((Nat.choose k x : ℝ) * dx ^ x * dy ^ (k - x) *
          partialDeriv2D x (k - x) (partialDeriv2D 1 0 u) (p.1 + dx * t, p.2 + dy * t))) =
        ∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * dx ^ (x + 1) * dy ^ (k - x) *
          partialDeriv2D (x + 1) (k - x) u (p.1 + dx * t, p.2 + dy * t) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hL i hi, pow_succ]; ring
    have hsR : (∑ x ∈ Finset.range (k + 1),
        dy * ((Nat.choose k x : ℝ) * dx ^ x * dy ^ (k - x) *
          partialDeriv2D x (k - x) (partialDeriv2D 0 1 u) (p.1 + dx * t, p.2 + dy * t))) =
        ∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * dx ^ x * dy ^ (k + 1 - x) *
          partialDeriv2D x (k + 1 - x) u (p.1 + dx * t, p.2 + dy * t) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : dy ^ (k + 1 - i) = dy ^ (k - i) * dy := by
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      rw [hR i hi, show k - i + 1 = k + 1 - i by omega, hpow]
      ring
    rw [hsL, hsR]
    have hlhs1 :
        ∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * dx ^ (x + 1) * dy ^ (k - x) *
          partialDeriv2D (x + 1) (k - x) u (p.1 + dx * t, p.2 + dy * t) =
        ∑ x ∈ Finset.range k, (Nat.choose k x : ℝ) * dx ^ (x + 1) * dy ^ (k - x) *
          partialDeriv2D (x + 1) (k - x) u (p.1 + dx * t, p.2 + dy * t) +
        dx ^ (k + 1) * partialDeriv2D (k + 1) 0 u (p.1 + dx * t, p.2 + dy * t) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    have hlhs2 :
        ∑ x ∈ Finset.range (k + 1), (Nat.choose k x : ℝ) * dx ^ x * dy ^ (k + 1 - x) *
          partialDeriv2D x (k + 1 - x) u (p.1 + dx * t, p.2 + dy * t) =
        ∑ x ∈ Finset.range k, (Nat.choose k (x + 1) : ℝ) * dx ^ (x + 1) * dy ^ (k + 1 - (x + 1)) *
          partialDeriv2D (x + 1) (k + 1 - (x + 1)) u (p.1 + dx * t, p.2 + dy * t) +
        dy ^ (k + 1) * partialDeriv2D 0 (k + 1) u (p.1 + dx * t, p.2 + dy * t) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hrhs_split :
        ∑ i ∈ Finset.range (k + 1 + 1),
          (Nat.choose (k + 1) i : ℝ) * dx ^ i * dy ^ (k + 1 - i) *
            partialDeriv2D i (k + 1 - i) u (p.1 + dx * t, p.2 + dy * t) =
        ∑ i ∈ Finset.range k,
          (Nat.choose (k + 1) (i + 1) : ℝ) * dx ^ (i + 1) * dy ^ (k + 1 - (i + 1)) *
            partialDeriv2D (i + 1) (k + 1 - (i + 1)) u (p.1 + dx * t, p.2 + dy * t) +
        dx ^ (k + 1) * partialDeriv2D (k + 1) 0 u (p.1 + dx * t, p.2 + dy * t) +
        dy ^ (k + 1) * partialDeriv2D 0 (k + 1) u (p.1 + dx * t, p.2 + dy * t) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
        Nat.sub_zero, Nat.sub_self, mul_one]
    rw [hlhs1, hlhs2, hrhs_split]
    have hmid : (∑ x ∈ Finset.range k,
        (Nat.choose k x : ℝ) * dx ^ (x + 1) * dy ^ (k - x) *
          partialDeriv2D (x + 1) (k - x) u (p.1 + dx * t, p.2 + dy * t) +
        ∑ x ∈ Finset.range k,
        (Nat.choose k (x + 1) : ℝ) * dx ^ (x + 1) * dy ^ (k + 1 - (x + 1)) *
          partialDeriv2D (x + 1) (k + 1 - (x + 1)) u (p.1 + dx * t, p.2 + dy * t)) =
      ∑ x ∈ Finset.range k,
        ((Nat.choose (k + 1) (x + 1) : ℝ) * dx ^ (x + 1) * dy ^ (k + 1 - (x + 1)) *
          partialDeriv2D (x + 1) (k + 1 - (x + 1)) u (p.1 + dx * t, p.2 + dy * t)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show k + 1 - (x + 1) = k - x by omega, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linarith

/-- Multivariate 2D smooth Taylor expansion of `u (p.1 + dx * h, p.2 + dy * h)` to `O(h^N)`. -/
theorem taylor_shift_2D_isBigO {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {dx dy : ℝ} {N : ℕ}
    (hu : ContDiff ℝ ((N : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ u (p.1 + dx * h, p.2 + dy * h) -
      ∑ k ∈ Finset.range N, (h ^ k / (Nat.factorial k : ℝ)) *
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
          partialDeriv2D i (k - i) u p) =O[𝓝 0] fun h : ℝ ↦ h ^ N := by
  let g : ℝ → ℝ := fun s ↦ u (p.1 + dx * s, p.2 + dy * s)
  have hg : ContDiff ℝ ((N : ℕ) : ℕ∞) g :=
    hu.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have h1 := taylor_shift_1D_isBigO (u := g) (x₀ := 0) (c := 1) (N := N) hg
  refine h1.congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [g]
  simp only [zero_add, one_mul, one_pow, one_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
  have hiter := iteratedDeriv_slice_2D (u := u) (k := k) (hu.of_le (by norm_cast)) dx dy p 0
  simp only [mul_zero, add_zero, Prod.mk.eta] at hiter
  change (Nat.factorial k : ℝ)⁻¹ *
      iteratedDeriv k (fun s ↦ u (p.1 + dx * s, p.2 + dy * s)) 0 * h ^ k =
    h ^ k / (Nat.factorial k : ℝ) *
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
        partialDeriv2D i (k - i) u p
  rw [hiter]
  ring

/-- Multivariate 2D smooth Taylor expansion of `laplacian2D u (p.1 + dx * h, p.2 + dy * h)` to
`O(h^N)`. -/
theorem taylor_shift_laplacian2D_isBigO {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {dx dy : ℝ} {N : ℕ}
    (hu : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ laplacian2D u (p.1 + dx * h, p.2 + dy * h) -
      ∑ k ∈ Finset.range N, (h ^ k / (Nat.factorial k : ℝ)) *
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
          (partialDeriv2D (i + 2) (k - i) u p + partialDeriv2D i (k - i + 2) u p)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ N := by
  have hu20 : ContDiff ℝ ((N : ℕ) : ℕ∞) (partialDeriv2D 2 0 u) :=
    contDiff_partialDeriv2D (by simpa [Nat.add_comm] using hu)
  have hu02 : ContDiff ℝ ((N : ℕ) : ℕ∞) (partialDeriv2D 0 2 u) :=
    contDiff_partialDeriv2D (by simpa [Nat.add_comm] using hu)
  have h20 := taylor_shift_2D_isBigO (p := p) (dx := dx) (dy := dy) hu20
  have h02 := taylor_shift_2D_isBigO (p := p) (dx := dx) (dy := dy) hu02
  refine (h20.add h02).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hlap : laplacian2D u (p.1 + dx * h, p.2 + dy * h) =
      partialDeriv2D 2 0 u (p.1 + dx * h, p.2 + dy * h) +
      partialDeriv2D 0 2 u (p.1 + dx * h, p.2 + dy * h) := rfl
  rw [hlap]
  have hcomp20 : ∀ i k, i ≤ k → k < N →
      partialDeriv2D i (k - i) (partialDeriv2D 2 0 u) p = partialDeriv2D (i + 2) (k - i) u p := by
    intro i k hik hkN
    have hu_sub1 : ContDiff ℝ ((i + 1 + (k - i) + 1 : ℕ) : ℕ∞) u :=
      hu.of_le (by norm_cast; omega)
    have h1 := partialDeriv2D_comp_10 (m := i + 1) (n := k - i) hu_sub1
    have hu_sub2 : ContDiff ℝ ((i + (k - i) + 1 : ℕ) : ℕ∞) (partialDeriv2D 1 0 u) :=
      contDiff_partialDeriv2D_10 (hu.of_le (by norm_cast; omega))
    have h2 := partialDeriv2D_comp_10 (m := i) (n := k - i) hu_sub2
    have heq : partialDeriv2D 2 0 u = partialDeriv2D 1 0 (partialDeriv2D 1 0 u) := by
      rw [partialDeriv2D_succ_left]
    rw [heq, h2]
    have h1' : partialDeriv2D (i + 1) (k - i) (partialDeriv2D 1 0 u) =
        partialDeriv2D (i + 2) (k - i) u := by
      simpa [Nat.add_assoc] using h1
    exact congrFun h1' p
  have hcomp02 : ∀ i k, i ≤ k → k < N →
      partialDeriv2D i (k - i) (partialDeriv2D 0 2 u) p = partialDeriv2D i (k - i + 2) u p := by
    intro i k hik hkN
    have hu_sub1 : ContDiff ℝ ((i + (k - i + 1) + 1 : ℕ) : ℕ∞) u :=
      hu.of_le (by norm_cast; omega)
    have h1 := partialDeriv2D_comp_01 (m := i) (n := k - i + 1) hu_sub1
    have hu_sub2 : ContDiff ℝ ((i + (k - i) + 1 : ℕ) : ℕ∞) (partialDeriv2D 0 1 u) :=
      contDiff_partialDeriv2D_01 (hu.of_le (by norm_cast; omega))
    have h2 := partialDeriv2D_comp_01 (m := i) (n := k - i) hu_sub2
    have heq : partialDeriv2D 0 2 u = partialDeriv2D 0 1 (partialDeriv2D 0 1 u) := by
      rw [partialDeriv2D_zero_succ]
    rw [heq, h2]
    have h1' : partialDeriv2D i (k - i + 1) (partialDeriv2D 0 1 u) =
        partialDeriv2D i (k - i + 2) u := by
      simpa [Nat.add_assoc] using h1
    exact congrFun h1' p
  have hsums :
      ∑ k ∈ Finset.range N, (h ^ k / (Nat.factorial k : ℝ)) *
          ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
            partialDeriv2D i (k - i) (partialDeriv2D 2 0 u) p +
        ∑ k ∈ Finset.range N, (h ^ k / (Nat.factorial k : ℝ)) *
          ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
            partialDeriv2D i (k - i) (partialDeriv2D 0 2 u) p =
      ∑ k ∈ Finset.range N, (h ^ k / (Nat.factorial k : ℝ)) *
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * dx ^ i * dy ^ (k - i) *
          (partialDeriv2D (i + 2) (k - i) u p + partialDeriv2D i (k - i + 2) u p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hkN := Finset.mem_range.mp hk
    have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hcomp20 i k hik hkN, hcomp02 i k hik hkN]
    ring
  linarith

/-- General symmetric 2D Laplacian RBF-HFD approximation of $\Delta u(p_0)$ over orbital
stencil supports `sOrbs` (with $\alpha_0 = -\sum_i |S_i| \alpha_i$) and `mOrbs`. -/
noncomputable def lap2DApprox {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (a : Fin nS → ℝ) (b : Fin nM → ℝ)
    (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (h : ℝ) : ℝ :=
  (∑ i : Fin nS, (a i / h ^ 2) *
    ((sOrbs i).map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) - u p₀).sum) +
  (∑ k : Fin nM, b k *
    ((mOrbs k).map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h)).sum)

/-- Local truncation error $\tau_0 = \mathrm{approx} - \Delta u(p_0)$ of a 2D Laplacian
RBF-HFD formula. -/
theorem lap2DApprox_def {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (a : Fin nS → ℝ) (b : Fin nM → ℝ)
    (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (h : ℝ) :
    lap2DApprox sOrbs mOrbs a b u p₀ h =
      (∑ i : Fin nS, (a i / h ^ 2) *
        ((sOrbs i).map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) - u p₀).sum) +
      (∑ k : Fin nM, b k *
        ((mOrbs k).map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h)).sum) := rfl

/-- Local truncation error $\tau_0 = \mathcal{L}_h u(x_0, y_0) - \Delta u(x_0, y_0)$ of an
orbit-symmetric compact 2D Laplacian formula. -/
noncomputable def lap2DLTE {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (a : Fin nS → ℝ) (b : Fin nM → ℝ)
    (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (h : ℝ) : ℝ :=
  lap2DApprox sOrbs mOrbs a b u p₀ h - laplacian2D u p₀

theorem lap2DLTE_def {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (a : Fin nS → ℝ) (b : Fin nM → ℝ)
    (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (h : ℝ) :
    lap2DLTE sOrbs mOrbs a b u p₀ h =
      lap2DApprox sOrbs mOrbs a b u p₀ h - laplacian2D u p₀ := rfl

/-- Truncated 2D polynomial surrogate of `lap2DLTE` obtained from polynomial weight truncations
`pa, pb / D` in $t = \varepsilon^2 h^2$ and 2D Taylor polynomials up to degree $2r + 2$. -/
noncomputable def lap2DPolyTau {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly)
    (D : ℤ) (r : ℕ) (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (ε h : ℝ) : ℝ :=
  (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    ∑ m ∈ Finset.range (2 * r + 2),
      (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
      ((sOrbs i).map fun q ↦
        ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
          (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum) +
  (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    ∑ m ∈ Finset.range (2 * r + 2),
      (h ^ m / (Nat.factorial m : ℝ)) *
      ((mOrbs k).map fun q ↦
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
          (q.2 : ℝ) ^ (m - j) *
          (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)).sum) -
  laplacian2D u p₀

theorem lap2DPolyTau_def {nS nM : ℕ} (sOrbs : Fin nS → List (ℤ × ℤ))
    (mOrbs : Fin nM → List (ℤ × ℤ)) (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly)
    (D : ℤ) (r : ℕ) (u : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (ε h : ℝ) :
    lap2DPolyTau sOrbs mOrbs pa pb D r u p₀ ε h =
      (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        ∑ m ∈ Finset.range (2 * r + 2),
          (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
          ((sOrbs i).map fun q ↦
            ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum) +
      (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        ∑ m ∈ Finset.range (2 * r + 2),
          (h ^ m / (Nat.factorial m : ℝ)) *
          ((mOrbs k).map fun q ↦
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m - j) *
              (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)).sum) -
      laplacian2D u p₀ := rfl

/-- **Master analytic reduction for 2D Laplacian LTE**: if all function orbits are balanced and
`a(t), b(t)` match `pa(t)/D, pb(t)/D` to `O(t^{r+1})`, then `lap2DLTE` matches
`lap2DPolyTau` to `O(h^{2r+2})` on `𝓝[≠] 0`. -/
theorem lap2DLTE_sub_polyTau_isBigO {nS nM : ℕ}
    (sOrbs : Fin nS → List (ℤ × ℤ)) (mOrbs : Fin nM → List (ℤ × ℤ))
    (hbal : ∀ i : Fin nS,
      ((sOrbs i).map fun q ↦ (q.1 : ℝ)).sum = 0 ∧
      ((sOrbs i).map fun q ↦ (q.2 : ℝ)).sum = 0)
    (a : ℝ → Fin nS → ℝ) (b : ℝ → Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (ha : ∀ i, (fun t ↦ a t i - IntPoly.eval (pa i) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    (hb : ∀ k, (fun t ↦ b t k - IntPoly.eval (pb k) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ((2 * r + 4 : ℕ) : ℕ∞) u) (p₀ : ℝ × ℝ) (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE sOrbs mOrbs (a (ε ^ 2 * h ^ 2)) (b (ε ^ 2 * h ^ 2)) u p₀ h -
      lap2DPolyTau sOrbs mOrbs pa pb D r u p₀ ε h) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have ht_tend : Tendsto (fun h : ℝ ↦ ε ^ 2 * h ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ ε ^ 2 * h ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have ht_pow : (fun h : ℝ ↦ (ε ^ 2 * h ^ 2) ^ (r + 1)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine Asymptotics.IsBigO.of_bound (|ε| ^ (2 * r + 2)) (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by omega,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have ha_h : ∀ i, (fun h : ℝ ↦ a (ε ^ 2 * h ^ 2) i -
      IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0] fun h ↦ h ^ (2 * r + 2) :=
    fun i ↦ (((ha i).comp_tendsto ht_tend).trans ht_pow).mono nhdsWithin_le_nhds
  have hb_h : ∀ k, (fun h : ℝ ↦ b (ε ^ 2 * h ^ 2) k -
      IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0] fun h ↦ h ^ (2 * r + 2) :=
    fun k ↦ (((hb k).comp_tendsto ht_tend).trans ht_pow).mono nhdsWithin_le_nhds
  have hpow1 : (fun h : ℝ ↦ h ^ (2 * r + 2)) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    have hc : Continuous (fun h : ℝ ↦ h ^ (2 * r + 2)) := continuous_pow (2 * r + 2)
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have intPoly_cont : ∀ q : IntPoly, Continuous (fun t : ℝ ↦ IntPoly.eval q t) := by
    intro q; induction q with
    | nil => exact continuous_const
    | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)
  have ha_bdd : ∀ i, (fun h : ℝ ↦ a (ε ^ 2 * h ^ 2) i) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    intro i
    have hp_bdd : (fun h : ℝ ↦ IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0]
        fun _ ↦ (1 : ℝ) := by
      have hc : Continuous (fun h : ℝ ↦ IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) :=
        ((intPoly_cont (pa i)).comp (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    exact (((ha_h i).trans hpow1).add hp_bdd).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hb_bdd : ∀ k, (fun h : ℝ ↦ b (ε ^ 2 * h ^ 2) k) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    intro k
    have hp_bdd : (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0]
        fun _ ↦ (1 : ℝ) := by
      have hc : Continuous (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) :=
        ((intPoly_cont (pb k)).comp (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    exact (((hb_h k).trans hpow1).add hp_bdd).congr'
      (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hS_orb : ∀ i : Fin nS,
      (fun h : ℝ ↦ ((sOrbs i).map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) - u p₀).sum /
          h ^ 2 -
        ∑ m ∈ Finset.range (2 * r + 2),
          (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
          ((sOrbs i).map fun q ↦
            ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum) =O[𝓝[≠] 0]
        fun h : ℝ ↦ h ^ (2 * r + 2) := by
    intro i
    -- Induction on list `l : List (ℤ × ℤ)` summing `taylor_shift_2D_isBigO`!
    have hlist : ∀ l : List (ℤ × ℤ),
        (fun h : ℝ ↦ (l.map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) -
          ∑ k ∈ Finset.range (2 * r + 4), (h ^ k / (Nat.factorial k : ℝ)) *
            ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (k - j) * partialDeriv2D j (k - j) u p₀).sum) =O[𝓝[≠] 0]
          fun h : ℝ ↦ h ^ (2 * r + 4) := by
      intro l
      induction l with
      | nil => simp [Asymptotics.isBigO_zero]
      | cons q qs ih =>
        have hq : (fun h : ℝ ↦ u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) -
            ∑ k ∈ Finset.range (2 * r + 4), (h ^ k / (Nat.factorial k : ℝ)) *
              ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (k - j) * partialDeriv2D j (k - j) u p₀) =O[𝓝[≠] 0]
            fun h : ℝ ↦ h ^ (2 * r + 4) :=
          (taylor_shift_2D_isBigO (p := p₀) (dx := q.1) (dy := q.2)
            (N := 2 * r + 4) hu).mono nhdsWithin_le_nhds
        refine (hq.add ih).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
        simp [List.map_cons, List.sum_cons]
    have hdiv := (hlist (sOrbs i)).mul
      (Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0))
    refine hdiv.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      have hbal1 := (hbal i).1
      have hbal2 := (hbal i).2
      have hsplit : ∀ l : List (ℤ × ℤ),
          (l.map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) -
            ∑ k ∈ Finset.range (2 * r + 4), (h ^ k / (Nat.factorial k : ℝ)) *
              ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (k - j) * partialDeriv2D j (k - j) u p₀).sum =
          (l.map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) - u p₀).sum -
          h * partialDeriv2D 0 1 u p₀ * (l.map fun q ↦ (q.2 : ℝ)).sum -
          h * partialDeriv2D 1 0 u p₀ * (l.map fun q ↦ (q.1 : ℝ)).sum -
          h ^ 2 * ∑ m ∈ Finset.range (2 * r + 2),
            (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
            (l.map fun q ↦
              ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum := by
        intro l
        induction l with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.sum_cons]
          have htay :
              ∑ k ∈ Finset.range (2 * r + 4), (h ^ k / (Nat.factorial k : ℝ)) *
                ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (q.1 : ℝ) ^ j *
                  (q.2 : ℝ) ^ (k - j) * partialDeriv2D j (k - j) u p₀ =
              u p₀ + h * partialDeriv2D 0 1 u p₀ * (q.2 : ℝ) +
                h * partialDeriv2D 1 0 u p₀ * (q.1 : ℝ) +
              h ^ 2 * ∑ m ∈ Finset.range (2 * r + 2),
                (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                  (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀ := by
            rw [show 2 * r + 4 = 2 + (2 * r + 2) by omega, Finset.sum_range_add]
            have hfst :
                ∑ k ∈ Finset.range 2, (h ^ k / (Nat.factorial k : ℝ)) *
                  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (k - j) * partialDeriv2D j (k - j) u p₀ =
                u p₀ + h * partialDeriv2D 0 1 u p₀ * (q.2 : ℝ) +
                  h * partialDeriv2D 1 0 u p₀ * (q.1 : ℝ) := by
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
                Nat.cast_one, div_one, Nat.choose_zero_right, Nat.choose_self,
                Nat.sub_self, one_mul, mul_one]
              rw [partialDeriv2D_zero_zero]
              ring
            have hsnd :
                ∑ x ∈ Finset.range (2 * r + 2),
                  (h ^ (2 + x) / (Nat.factorial (2 + x) : ℝ)) *
                  ∑ j ∈ Finset.range (2 + x + 1), (Nat.choose (2 + x) j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (2 + x - j) * partialDeriv2D j (2 + x - j) u p₀ =
                h ^ 2 * ∑ m ∈ Finset.range (2 * r + 2),
                  (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                  ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [show 2 + m = m + 2 by omega, pow_add]
              ring
            rw [hfst, hsnd]
          rw [htay, ihq]
          have hsum_add :
              (∑ m ∈ Finset.range (2 * r + 2),
                (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                  (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀) +
              (∑ m ∈ Finset.range (2 * r + 2),
                (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                (qs.map fun q ↦
                  ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum) =
              ∑ x ∈ Finset.range (2 * r + 2), (h ^ x / (Nat.factorial (x + 2) : ℝ)) *
                (∑ j ∈ Finset.range (x + 3), (Nat.choose (x + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (x + 2 - j) * partialDeriv2D j (x + 2 - j) u p₀ +
                 (qs.map fun q ↦
                    ∑ j ∈ Finset.range (x + 3), (Nat.choose (x + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                      (q.2 : ℝ) ^ (x + 2 - j) * partialDeriv2D j (x + 2 - j) u p₀).sum) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
          calc (u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) -
                (u p₀ + h * partialDeriv2D 0 1 u p₀ * (q.2 : ℝ) +
                  h * partialDeriv2D 1 0 u p₀ * (q.1 : ℝ) +
                  h ^ 2 * ∑ m ∈ Finset.range (2 * r + 2),
                    (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                    ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                      (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀)) +
              ((qs.map fun q ↦ u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) - u p₀).sum -
                h * partialDeriv2D 0 1 u p₀ * (qs.map fun q ↦ (q.2 : ℝ)).sum -
                h * partialDeriv2D 1 0 u p₀ * (qs.map fun q ↦ (q.1 : ℝ)).sum -
                h ^ 2 * ∑ m ∈ Finset.range (2 * r + 2),
                  (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                  (qs.map fun q ↦
                    ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                      (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum)
            _ = (u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) - u p₀ +
                  (qs.map fun q ↦ u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) - u p₀).sum) -
                h * partialDeriv2D 0 1 u p₀ * ((q.2 : ℝ) + (qs.map fun q ↦ (q.2 : ℝ)).sum) -
                h * partialDeriv2D 1 0 u p₀ * ((q.1 : ℝ) + (qs.map fun q ↦ (q.1 : ℝ)).sum) -
                h ^ 2 * ((∑ m ∈ Finset.range (2 * r + 2),
                    (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                    ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                      (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀) +
                  (∑ m ∈ Finset.range (2 * r + 2),
                    (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
                    (qs.map fun q ↦
                      ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                        (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum)) := by
                ring
            _ = _ := by rw [hsum_add]
      rw [hsplit (sOrbs i), hbal1, hbal2, mul_zero, mul_zero, sub_zero, sub_zero, sub_mul,
        mul_right_comm (h ^ 2), mul_comm (h ^ 2), inv_mul_cancel₀ (pow_ne_zero 2 hh),
        one_mul, div_eq_mul_inv]
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      rw [show 2 * r + 4 = (2 * r + 2) + 2 by omega, pow_add]
      field_simp
  have hM_orb : ∀ k : Fin nM,
      (fun h : ℝ ↦ ((mOrbs k).map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h)).sum -
        ∑ m ∈ Finset.range (2 * r + 2),
          (h ^ m / (Nat.factorial m : ℝ)) *
          ((mOrbs k).map fun q ↦
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m - j) *
              (partialDeriv2D (j + 2) (m - j) u p₀ +
                partialDeriv2D j (m - j + 2) u p₀)).sum) =O[𝓝[≠] 0]
        fun h : ℝ ↦ h ^ (2 * r + 2) := by
    intro k
    have hlist : ∀ l : List (ℤ × ℤ),
        (fun h : ℝ ↦ (l.map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) -
          ∑ m ∈ Finset.range (2 * r + 2), (h ^ m / (Nat.factorial m : ℝ)) *
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m - j) *
              (partialDeriv2D (j + 2) (m - j) u p₀ +
                partialDeriv2D j (m - j + 2) u p₀)).sum) =O[𝓝[≠] 0]
          fun h : ℝ ↦ h ^ (2 * r + 2) := by
      intro l
      induction l with
      | nil => simp [Asymptotics.isBigO_zero]
      | cons q qs ih =>
        have hq : (fun h : ℝ ↦ laplacian2D u (p₀.1 + (q.1 : ℝ) * h, p₀.2 + (q.2 : ℝ) * h) -
            ∑ m ∈ Finset.range (2 * r + 2), (h ^ m / (Nat.factorial m : ℝ)) *
              ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (m - j) *
                (partialDeriv2D (j + 2) (m - j) u p₀ +
                  partialDeriv2D j (m - j + 2) u p₀)) =O[𝓝[≠] 0]
            fun h : ℝ ↦ h ^ (2 * r + 2) :=
          (taylor_shift_laplacian2D_isBigO (p := p₀) (dx := q.1) (dy := q.2)
            (N := 2 * r + 2) (by simpa [Nat.add_assoc] using hu)).mono nhdsWithin_le_nhds
        refine (hq.add ih).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
        simp [List.map_cons, List.sum_cons]
    refine (hlist (mOrbs k)).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    have hswap : ∀ l : List (ℤ × ℤ),
        (l.map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) -
          ∑ m ∈ Finset.range (2 * r + 2), (h ^ m / (Nat.factorial m : ℝ)) *
            ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
              (q.2 : ℝ) ^ (m - j) *
              (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)).sum =
        (l.map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h)).sum -
        ∑ m ∈ Finset.range (2 * r + 2), (h ^ m / (Nat.factorial m : ℝ)) *
          (l.map fun q ↦ ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
            (q.2 : ℝ) ^ (m - j) *
            (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hsub_add : ∀ a b c d : ℝ, (a - b) + (c - d) = (a + c) - (b + d) := fun _ _ _ _ ↦ by
          ring
        rw [hsub_add, ← Finset.sum_add_distrib]
        have hfact :
            ∑ m ∈ Finset.range (2 * r + 2),
              ((h ^ m / (Nat.factorial m : ℝ)) *
                ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                  (q.2 : ℝ) ^ (m - j) *
                  (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀) +
               (h ^ m / (Nat.factorial m : ℝ)) *
                (qs.map fun q ↦
                  ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (m - j) *
                    (partialDeriv2D (j + 2) (m - j) u p₀ +
                      partialDeriv2D j (m - j + 2) u p₀)).sum) =
            ∑ m ∈ Finset.range (2 * r + 2), (h ^ m / (Nat.factorial m : ℝ)) *
              ((∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                  (q.2 : ℝ) ^ (m - j) *
                  (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)) +
               (qs.map fun q ↦
                  ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                    (q.2 : ℝ) ^ (m - j) *
                    (partialDeriv2D (j + 2) (m - j) u p₀ +
                      partialDeriv2D j (m - j + 2) u p₀)).sum) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
        rw [hfact]
    exact hswap (mOrbs k)
  have hS_sum : (fun h : ℝ ↦ ∑ i : Fin nS,
      ((a (ε ^ 2 * h ^ 2) i / h ^ 2) *
          ((sOrbs i).map fun q ↦ u (p₀.1 + q.1 * h, p₀.2 + q.2 * h) - u p₀).sum -
        (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          ∑ m ∈ Finset.range (2 * r + 2),
            (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
            ((sOrbs i).map fun q ↦
              ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun i _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ ∑ m ∈ Finset.range (2 * r + 2),
      (h ^ m / (Nat.factorial (m + 2) : ℝ)) *
      ((sOrbs i).map fun q ↦
        ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℝ) * (q.1 : ℝ) ^ j *
          (q.2 : ℝ) ^ (m + 2 - j) * partialDeriv2D j (m + 2 - j) u p₀).sum
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have h1 := ((ha_bdd i).mul (hS_orb i)).congr_right fun _ ↦ one_mul _
    have h2 := ((ha_h i).mul hT_bdd).congr_right fun _ ↦ mul_one _
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    dsimp only [T]
    ring
  have hM_sum : (fun h : ℝ ↦ ∑ k : Fin nM,
      (b (ε ^ 2 * h ^ 2) k *
          ((mOrbs k).map fun q ↦ laplacian2D u (p₀.1 + q.1 * h, p₀.2 + q.2 * h)).sum -
        (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          ∑ m ∈ Finset.range (2 * r + 2),
            (h ^ m / (Nat.factorial m : ℝ)) *
            ((mOrbs k).map fun q ↦
              ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
                (q.2 : ℝ) ^ (m - j) *
                (partialDeriv2D (j + 2) (m - j) u p₀ +
                  partialDeriv2D j (m - j + 2) u p₀)).sum)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun k _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ ∑ m ∈ Finset.range (2 * r + 2),
      (h ^ m / (Nat.factorial m : ℝ)) *
      ((mOrbs k).map fun q ↦
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * (q.1 : ℝ) ^ j *
          (q.2 : ℝ) ^ (m - j) *
          (partialDeriv2D (j + 2) (m - j) u p₀ + partialDeriv2D j (m - j + 2) u p₀)).sum
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have h1 := ((hb_bdd k).mul (hM_orb k)).congr_right fun _ ↦ one_mul _
    have h2 := ((hb_h k).mul hT_bdd).congr_right fun _ ↦ mul_one _
    refine (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only [T]
    ring
  refine (hS_sum.add hM_sum).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [lap2DLTE, lap2DApprox, lap2DPolyTau]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-! ### 4. Canonical Carrier Bridges to `EuclideanSpace ℝ (Fin 2)` -/

/-- Canonical Euclidean-norm form of `gaussian2D` on `EuclideanSpace ℝ (Fin 2)`:
$\phi(\varepsilon, (x_0, x_1), (y_0, y_1)) = \exp(-\varepsilon^2 \|x - y\|_2^2)$. -/
theorem gaussian2D_eq_exp_norm (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    gaussian2D ε (x 0, x 1) (y 0, y 1) = Real.exp (-ε ^ 2 * ‖x - y‖ ^ 2) := by
  rw [gaussian2D_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private theorem iteratedDeriv_two_line {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (2 : ℕ∞) u) (x v : EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ u (x + (s - t₀) • v)) t₀ =
      iteratedFDeriv ℝ 2 u x ![v, v] := by
  have hu1 : ContDiff ℝ (1 : ℕ∞) u := hu.of_le (by norm_cast)
  have h1 : deriv (fun s : ℝ ↦ u (x + (s - t₀) • v)) =
      fun s : ℝ ↦ fderiv ℝ u (x + (s - t₀) • v) v := by
    ext s
    have hg : HasDerivAt (fun r : ℝ ↦ x + (r - t₀) • v) v s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).smul_const v).const_add x
    have hf := (hu1.differentiable (by simp)).differentiableAt (x := x + (s - t₀) • v)
    exact (hf.hasFDerivAt.comp_hasDerivAt s hg).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, iteratedFDeriv_two_apply]
  have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x := by
    have hu' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u := by norm_cast
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ u) := hu'.fderiv_right (by norm_cast)
    exact (hcd1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hg₀ : HasDerivAt (fun r : ℝ ↦ x + (r - t₀) • v) v t₀ := by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const v).const_add x
  have hx₀ : x + (t₀ - t₀) • v = x := by simp
  rw [← hx₀] at hfd
  have hclm : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + (s - t₀) • v) v)
      (fderiv ℝ (fderiv ℝ u) x v v) t₀ := by
    have hcomp := (hfd.clm_apply (hasFDerivAt_const v (x + (t₀ - t₀) • v))).comp_hasDerivAt t₀ hg₀
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hcomp
  exact hclm.deriv

/-- Equivalence between coordinatewise `laplacian2D` on `ℝ × ℝ` and the canonical
`Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian2D_eq_innerProductSpace_laplacian {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (2 : ℕ∞) u) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fun p : ℝ × ℝ ↦ u !₂[p.1, p.2]) (x 0, x 1) =
      Laplacian.laplacian u x := by
  have hlap := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [hlap, Fin.sum_univ_two, laplacian2D_def, partialDeriv2D_def, partialDeriv2D_def]
  simp only [iteratedDeriv_zero]
  have hx0 : (fun s : ℝ ↦ u !₂[s, x 1]) =
      fun s : ℝ ↦ u (x + (s - x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
    ext s
    congr 1
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hx1 : (fun s : ℝ ↦ u !₂[x 0, s]) =
      fun s : ℝ ↦ u (x + (s - x 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    ext s
    congr 1
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hx0, hx1, iteratedDeriv_two_line hu x (EuclideanSpace.basisFun (Fin 2) ℝ 0) (x 0),
    iteratedDeriv_two_line hu x (EuclideanSpace.basisFun (Fin 2) ℝ 1) (x 1)]

end Papers.arxiv_2412_10036
