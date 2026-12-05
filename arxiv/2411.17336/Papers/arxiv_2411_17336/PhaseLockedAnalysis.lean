module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2411_17336.BlockSpectra
public import Papers.arxiv_2411_17336.Models
public import Papers.arxiv_2411_17336.OrderParameters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase-Locked States, Kuramoto Reduction, and Existence Boundaries (`arXiv:2411.17336`)

This module formalizes the analysis of the spatially collapsed phase-locked state in
Sections III, IV.A.4, IV.B.4, and Table 2 (`table2`) of Anwar, Ghosh, and O'Keeffe
(`arXiv:2411.17336v1`, `main-v2.tex`) in arbitrary spatial dimension $p \ge 1$ together with
explicit 1D ($p = 1$), 2D ($p = 2$, Eqs. (20)–(24)), and 3D ($p = 3$, Eqs. (33)–(35))
specializations under standard Lean axioms:

1. **Spatial collapse and Kuramoto reduction (`main-v2.tex:457-467, 583-594`)**:
   when $x_{i,d} = C_d$ for all $i$, the spatial velocity vanishes identically
   (`normPeriodicSpatialRHS_phaseLocked`) and the phase equation reduces unconditionally to the
   forced Kuramoto form
   $p K R_\theta \sin(\psi_\theta - \theta_i) - F \sin \theta_i$
   (`normPeriodicPhaseRHS_phaseLocked_eq_kuramoto`).
2. **Forced mean-field alignment (`ψ_θ = 0`) and `p * K * R_θ = -F`
   (`main-v2.tex:468-471, 595`)**:
   for any equilibrium with $x_{i,d} = C_d$, $F > 0$, $K < 0$, $p \ge 1$, and at least one
   non-pinned phase ($\sin \theta_i \neq 0$), summing the phase equations forces
   $\sum_i \sin \theta_i = 0$, making `kuramotoMeanField N θ` real and strictly positive; hence
   $\psi_\theta = 0$ is forced automatically, $p K R_\theta = -F$, $R_{x_d} = 1$, and
   $S_\pm = T_\pm = R_\theta < 1$ (`phaseLocked_relation_of_ne_zero`).
3. **Bifurcation endpoints, existence range, and symmetric two-branch realization
   (`main-v2.tex:474-486, 595-599, 572`)**:
   $R_\theta = 1/\sqrt{2}$ gives the sync-dots bifurcation $F = -pK/\sqrt{2}$, $R_\theta = 1$
   gives the pinned bifurcation $F = -pK$, and an explicit two-branch symmetric equilibrium
   `twoBranchPhaseLockedPhase` with $\theta_i = \pm \arccos(-F / (pK))$ exists across
   $(0, -pK)$ and exhibits positive cross-cluster spatial coupling $\cos(2\alpha) > 0$ (and all
   non-translational spatial eigenvalues strictly negative) if and only if
   $-pK / \sqrt{2} < F$ (`phaseLocked_spatial_coupling_pos_iff`,
   `charpoly_twoBranchPhaseLockedSpatialBlock`).

## Main declarations

- `Papers.arxiv_2411_17336.phaseLockedSpatialPos`, `normPeriodicSpatialRHS_phaseLocked`,
  `normPeriodicPhaseRHS_phaseLocked_eq`, `normPeriodicPhaseRHS_phaseLocked_eq_kuramoto`:
  spatial collapse and exact Kuramoto reduction.
- `Papers.arxiv_2411_17336.phaseLocked_sum_sin_eq_zero`, `phaseLocked_kuramotoMeanField_real`,
  `phaseLocked_cosAvg_eq`, `phaseLocked_relation_of_ne_zero`: forced mean-field alignment and
  phase-coherence law.
- `Papers.arxiv_2411_17336.phaseLocked_syncDots_bifurcation`,
  `phaseLocked_pinned_bifurcation`, `phaseLocked_existence_range`: bifurcation endpoints and
  existence interval.
- `Papers.arxiv_2411_17336.twoBranchPhaseLockedPhase`,
  `isPeriodicEquilibrium_twoBranchPhaseLocked`, `twoBranchPhaseLocked_in_existence_range`,
  `phaseLocked_spatial_coupling_pos_iff`, `twoBranchPhaseLockedSpatialBlock`,
  `charpoly_twoBranchPhaseLockedSpatialBlock`: explicit symmetric two-branch realization and exact
  spatial stability transition at $F = -pK / \sqrt{2}$, plus 1D/2D/3D specializations.

## Source correspondence

- `main-v2.tex` Section III (`main-v2.tex:317`), Section IV.A.4 (Eqs. (20)–(24), lines 455–487),
  Section IV.B.4 (Eqs. (33)–(35), lines 581–600), and Table 2 (`table2`, line 572).

## Formalization Notes

None for the phase-locked state identities and existence boundaries formalized in this module.
-/

public section

namespace Papers.arxiv_2411_17336

open Dynamics Matrix Polynomial

/-! ### 1. Spatial collapse and Kuramoto reduction -/

/-- Spatially collapsed position profile $x_{i,d} = C_d$ shared by all $N$ swarmalators
(`main-v2.tex:457-463, 583-590`). -/
def phaseLockedSpatialPos (N p : ℕ) (C : Fin p → ℝ) : Fin N → Fin p → ℝ :=
  fun _ d ↦ C d

theorem phaseLockedSpatialPos_def (N p : ℕ) (C : Fin p → ℝ) :
    phaseLockedSpatialPos N p C = fun _ d ↦ C d := by
  unfold phaseLockedSpatialPos
  rfl

@[simp]
theorem phaseLockedSpatialPos_apply (N p : ℕ) (C : Fin p → ℝ) (i : Fin N) (d : Fin p) :
    phaseLockedSpatialPos N p C i d = C d := by
  unfold phaseLockedSpatialPos
  rfl

/-- At any spatially collapsed configuration `x i = C`, the normalized spatial velocity vanishes
identically for every phase vector `θ`. -/
@[simp]
theorem normPeriodicSpatialRHS_phaseLocked {N p : ℕ} (C : Fin p → ℝ) (θ : Fin N → ℝ)
    (i : Fin N) (d : Fin p) :
    normPeriodicSpatialRHS (fun _ ↦ C) θ i d = 0 := by
  simp [normPeriodicSpatialRHS_def]

@[simp]
theorem normPeriodicSpatialRHS_phaseLockedSpatialPos {N p : ℕ} (C : Fin p → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) (d : Fin p) :
    normPeriodicSpatialRHS (phaseLockedSpatialPos N p C) θ i d = 0 := by
  rw [phaseLockedSpatialPos_def]
  exact normPeriodicSpatialRHS_phaseLocked C θ i d

/-- At any spatially collapsed configuration `x i = C`, all $p$ spatial cosines equal $1$, so
the normalized phase velocity collapses to a single-sum Kuramoto coupling. -/
theorem normPeriodicPhaseRHS_phaseLocked_eq {N p : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun _ ↦ C) θ i =
      -F * Real.sin (θ i) +
        ((p : ℝ) * K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  rw [normPeriodicPhaseRHS_def]
  have hcos : (∑ d : Fin p, Real.cos (C d - C d)) = (p : ℝ) := by simp
  simp only [hcos]
  rw [← Finset.sum_mul]
  ring

private lemma exp_ofReal_mul_I_im (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private lemma phaseOrderParam_mul_sin_arg_sub (N : ℕ) (θ : Fin N → ℝ) (i : Fin N) :
    phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) =
      ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
  have hR : phaseOrderParam N θ = ‖kuramotoMeanField N θ‖ := by
    rw [phaseOrderParam_def, kuramotoOrderParam_def]
  have hpol := Complex.norm_mul_exp_arg_mul_I (kuramotoMeanField N θ)
  have hmul := congrArg (· * Complex.exp (-((θ i : ℝ) : ℂ) * Complex.I)) hpol
  have him := congrArg Complex.im hmul
  have hlhs :
      (‖kuramotoMeanField N θ‖ * Complex.exp (Complex.arg (kuramotoMeanField N θ) * Complex.I) *
          Complex.exp (-((θ i : ℝ) : ℂ) * Complex.I)).im =
        phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) := by
    have hexp :
        Complex.exp (Complex.arg (kuramotoMeanField N θ) * Complex.I) *
            Complex.exp (-((θ i : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Complex.arg (kuramotoMeanField N θ) - θ i : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_assoc, hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hR, exp_ofReal_mul_I_im]
  have hrhs :
      (kuramotoMeanField N θ * Complex.exp (-((θ i : ℝ) : ℂ) * Complex.I)).im =
        ((N : ℝ)⁻¹) * ∑ j : Fin N, Real.sin (θ j - θ i) := by
    rw [kuramotoMeanField_def, mul_assoc, Finset.sum_mul]
    have hterm :
        (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) *
            Complex.exp (-((θ i : ℝ) : ℂ) * Complex.I)) =
          ∑ j : Fin N, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hterm, Complex.mul_im]
    simp only [Complex.ofReal_natCast, Complex.im_sum]
    have hinv_re : (((N : ℂ)⁻¹)).re = (N : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hinv_im : (((N : ℂ)⁻¹)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [hinv_re, hinv_im, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ exp_ofReal_mul_I_im (θ j - θ i)
  rw [← hlhs, ← hrhs, him]

/-- **Exact $p$-dimensional Kuramoto reduction (`main-v2.tex:466, 593`)**:
at any spatially collapsed profile `x i = C`, the normalized phase velocity equals
`p * K * R_θ * sin (ψ_θ - θ i) - F * sin (θ i)` identically (valid for all `N`, including
when `kuramotoMeanField N θ = 0` since then `phaseOrderParam N θ = 0`). -/
theorem normPeriodicPhaseRHS_phaseLocked_eq_kuramoto {N p : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun _ ↦ C) θ i =
      (p : ℝ) * K * phaseOrderParam N θ *
          Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
        F * Real.sin (θ i) := by
  rw [normPeriodicPhaseRHS_phaseLocked_eq, mul_assoc ((p : ℝ) * K),
    phaseOrderParam_mul_sin_arg_sub]
  ring

/-- 1D Kuramoto reduction (`p = 1`). -/
theorem normPeriodicPhaseRHS_phaseLocked_1D_eq_kuramoto {N : ℕ} (K F : ℝ) (C : Fin 1 → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun _ ↦ C) θ i =
      K * phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
        F * Real.sin (θ i) := by
  simpa using normPeriodicPhaseRHS_phaseLocked_eq_kuramoto K F C θ i

/-- 2D Kuramoto reduction (`p = 2`, Eq. (21), `main-v2.tex:466`). -/
theorem normPeriodicPhaseRHS_phaseLocked_2D_eq_kuramoto {N : ℕ} (K F : ℝ) (C : Fin 2 → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun _ ↦ C) θ i =
      2 * K * phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
        F * Real.sin (θ i) := by
  simpa using normPeriodicPhaseRHS_phaseLocked_eq_kuramoto K F C θ i

/-- 3D Kuramoto reduction (`p = 3`, Eq. (34), `main-v2.tex:593`). -/
theorem normPeriodicPhaseRHS_phaseLocked_3D_eq_kuramoto {N : ℕ} (K F : ℝ) (C : Fin 3 → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    normPeriodicPhaseRHS K F (fun _ ↦ C) θ i =
      3 * K * phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
        F * Real.sin (θ i) := by
  simpa using normPeriodicPhaseRHS_phaseLocked_eq_kuramoto K F C θ i

/-- Full 2D periodic-BC vector field at a spatially collapsed profile (`main-v2.tex:466`). -/
theorem swarmalator2DPeriodicRHS_phaseLocked_eq_kuramoto {N : ℕ} (K F Cx Cy : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    swarmalator2DPeriodicRHS 0 0 0 1 K F 0 (fun _ ↦ Cx) (fun _ ↦ Cy) θ 0 i =
      (0, 0,
        2 * K * phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
          F * Real.sin (θ i)) := by
  rw [← normPeriodicPhaseRHS_phaseLocked_2D_eq_kuramoto K F ![Cx, Cy] θ i,
    normPeriodicPhaseRHS_def, swarmalator2DPeriodicRHS_eq]
  simp only [sub_self, Real.sin_zero, Real.cos_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, zero_add, neg_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [zero_sub, Real.sin_neg]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp_rw [← Finset.sum_mul]
  ring

/-- Full 3D periodic-BC vector field at a spatially collapsed profile (`main-v2.tex:593`). -/
theorem swarmalator3DPeriodicRHS_phaseLocked_eq_kuramoto {N : ℕ} (K F Cx Cy Cz : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    swarmalator3DPeriodicRHS 0 0 0 0 1 K F 0
        (fun _ ↦ Cx) (fun _ ↦ Cy) (fun _ ↦ Cz) θ 0 i =
      (0, 0, 0,
        3 * K * phaseOrderParam N θ * Real.sin (Complex.arg (kuramotoMeanField N θ) - θ i) -
          F * Real.sin (θ i)) := by
  rw [← normPeriodicPhaseRHS_phaseLocked_3D_eq_kuramoto K F ![Cx, Cy, Cz] θ i,
    normPeriodicPhaseRHS_def, swarmalator3DPeriodicRHS_eq]
  simp only [sub_self, Real.sin_zero, Real.cos_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, zero_add, neg_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [zero_sub, Real.sin_neg]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  simp_rw [← Finset.sum_mul]
  ring

/-! ### 2. Forced mean-field alignment (`ψ_θ = 0`) and `p * K * R_θ = -F` -/

/-- Summing the phase-locked equilibrium equations cancels the skew-symmetric Kuramoto coupling
and forces $\sum_{i=1}^N \sin \theta_i = 0$ whenever $F \neq 0$. -/
theorem phaseLocked_sum_sin_eq_zero {N p : ℕ} {K F : ℝ} (hF : F ≠ 0)
    {C : Fin p → ℝ} {θ : Fin N → ℝ}
    (heq : IsPeriodicEquilibrium K F (fun _ ↦ C) θ) :
    ∑ i : Fin N, Real.sin (θ i) = 0 := by
  have hphase : ∀ i : Fin N, normPeriodicPhaseRHS K F (fun _ ↦ C) θ i = 0 :=
    (isPeriodicEquilibrium_iff K F (fun _ ↦ C) θ).mp heq |>.2
  have hsum : (∑ i : Fin N, normPeriodicPhaseRHS K F (fun _ ↦ C) θ i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hphase i
  simp_rw [normPeriodicPhaseRHS_phaseLocked_eq, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hskew : (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) = 0 := by
    have hneg :
        (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) =
          -(∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : θ j - θ i = -(θ i - θ j) := by ring
      rw [hsub, Real.sin_neg]
    linarith
  rw [hskew, mul_zero, add_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr hF)

/-- Consequently, the Kuramoto complex mean field of any forced spatially collapsed equilibrium
($F \neq 0$) is purely real. -/
theorem phaseLocked_kuramotoMeanField_real {N p : ℕ} {K F : ℝ} (hF : F ≠ 0)
    {C : Fin p → ℝ} {θ : Fin N → ℝ}
    (heq : IsPeriodicEquilibrium K F (fun _ ↦ C) θ) :
    kuramotoMeanField N θ = (((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j) : ℝ) : ℂ) := by
  rw [kuramotoMeanField_def]
  have hinv_re : (((N : ℝ)⁻¹ : ℂ)).re = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : (((N : ℝ)⁻¹ : ℂ)).im = 0 := by
    rw [← Complex.ofReal_inv, Complex.ofReal_im]
  apply Complex.ext
  · rw [Complex.mul_re, hinv_re, hinv_im, zero_mul, sub_zero, Complex.re_sum,
      Complex.ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [Complex.mul_im, hinv_re, hinv_im, zero_mul, add_zero, Complex.im_sum,
      Complex.ofReal_im]
    have him_sum :
        (∑ j : Fin N, (Complex.exp (Complex.I * (θ j : ℂ))).im) =
          ∑ j : Fin N, Real.sin (θ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [him_sum, phaseLocked_sum_sin_eq_zero hF heq, mul_zero]

/-- At any non-pinned/non-antipodal spatially collapsed equilibrium
($\exists i, \sin \theta_i \neq 0$) with $p > 0$, $K \neq 0$, and $F \neq 0$, the average cosine
satisfies $N^{-1} \sum_j \cos \theta_j = -F / (p K)$. -/
theorem phaseLocked_cosAvg_eq {N p : ℕ} (hp : 0 < p) {K F : ℝ} (hK : K ≠ 0) (hF : F ≠ 0)
    {C : Fin p → ℝ} {θ : Fin N → ℝ}
    (heq : IsPeriodicEquilibrium K F (fun _ ↦ C) θ)
    (hne : ∃ i : Fin N, Real.sin (θ i) ≠ 0) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j) = -F / ((p : ℝ) * K) := by
  obtain ⟨i, hi⟩ := hne
  have hphase : normPeriodicPhaseRHS K F (fun _ ↦ C) θ i = 0 :=
    (isPeriodicEquilibrium_iff K F (fun _ ↦ C) θ).mp heq |>.2 i
  rw [normPeriodicPhaseRHS_phaseLocked_eq] at hphase
  have hsum_sin_diff :
      (∑ j : Fin N, Real.sin (θ j - θ i)) =
        -(∑ j : Fin N, Real.cos (θ j)) * Real.sin (θ i) := by
    have hsplit : ∀ j : Fin N,
        Real.sin (θ j - θ i) =
          Real.sin (θ j) * Real.cos (θ i) - Real.cos (θ j) * Real.sin (θ i) :=
      fun j ↦ Real.sin_sub (θ j) (θ i)
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
      phaseLocked_sum_sin_eq_zero hF heq, zero_mul, zero_sub, neg_mul]
  rw [hsum_sin_diff] at hphase
  have hfac :
      (-F - (p : ℝ) * K * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j))) * Real.sin (θ i) = 0 := by
    calc
      (-F - (p : ℝ) * K * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j))) * Real.sin (θ i)
          = -F * Real.sin (θ i) +
              (p : ℝ) * K / (N : ℝ) * (-(∑ j : Fin N, Real.cos (θ j)) * Real.sin (θ i)) := by
            ring
      _ = 0 := hphase
  have hlin : -F - (p : ℝ) * K * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j)) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hi
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpK_ne : (p : ℝ) * K ≠ 0 := mul_ne_zero hp_ne hK
  apply eq_div_of_mul_eq hpK_ne
  linarith

/-- **Forced mean-field alignment and order-parameter identities
(`main-v2.tex:317, 468-471, 595`)**:
for any spatially collapsed equilibrium with $p \ge 1$, $K < 0$, $F > 0$, and at least one
swarmalator satisfying $\sin \theta_i \neq 0$, mean-field alignment $\psi_\theta = 0$ is forced
(not merely assumed), $p K R_\theta = -F$, $F < -pK$, $R_\theta = -F/(pK) < 1$, $R_{x_d} = 1$,
and $S_\pm = T_\pm = R_\theta < 1$. -/
theorem phaseLocked_relation_of_ne_zero {N p : ℕ} (hp : 1 ≤ p) {K F : ℝ} (hK : K < 0)
    (hF : 0 < F) {C : Fin p → ℝ} {θ : Fin N → ℝ}
    (heq : IsPeriodicEquilibrium K F (fun _ ↦ C) θ)
    (hne : ∃ i : Fin N, Real.sin (θ i) ≠ 0) :
    Complex.arg (kuramotoMeanField N θ) = 0 ∧
      (p : ℝ) * K * phaseOrderParam N θ = -F ∧
      phaseOrderParam N θ = -F / ((p : ℝ) * K) ∧
      F < -(p : ℝ) * K ∧
      phaseOrderParam N θ < 1 ∧
      (∀ d : Fin p, spatialOrderParam N p (fun _ ↦ C) d = 1) ∧
      (∀ d : Fin p, torusRainbowOrderParamPlus N p (fun _ ↦ C) θ d = phaseOrderParam N θ ∧
        torusRainbowOrderParamPlus N p (fun _ ↦ C) θ d < 1) ∧
      (∀ d : Fin p, torusRainbowOrderParamMinus N p (fun _ ↦ C) θ d = phaseOrderParam N θ ∧
        torusRainbowOrderParamMinus N p (fun _ ↦ C) θ d < 1) := by
  obtain ⟨i, hi⟩ := hne
  have hN : 0 < N := Fin.pos i
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hpK_neg : (p : ℝ) * K < 0 := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp_pos) hK
  have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j) = -F / ((p : ℝ) * K) :=
    phaseLocked_cosAvg_eq hp_pos hK.ne hF.ne' heq ⟨i, hi⟩
  have havg_pos : 0 < -F / ((p : ℝ) * K) := div_pos_of_neg_of_neg (neg_neg_of_pos hF) hpK_neg
  have hmf : kuramotoMeanField N θ = ((-F / ((p : ℝ) * K) : ℝ) : ℂ) := by
    rw [phaseLocked_kuramotoMeanField_real hF.ne' heq, havg]
  have harg : Complex.arg (kuramotoMeanField N θ) = 0 := by
    rw [hmf]
    exact Complex.arg_ofReal_of_nonneg havg_pos.le
  have hR : phaseOrderParam N θ = -F / ((p : ℝ) * K) := by
    rw [phaseOrderParam_def, kuramotoOrderParam_def, hmf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos havg_pos]
  have hrel : (p : ℝ) * K * phaseOrderParam N θ = -F := by
    rw [hR, mul_div_cancel₀ _ hpK_neg.ne]
  have hcos_lt : Real.cos (θ i) < 1 := by
    have hsq : Real.cos (θ i) ^ 2 < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (θ i), sq_pos_iff.mpr hi]
    have hle : Real.cos (θ i) ≤ 1 := Real.cos_le_one (θ i)
    rcases lt_or_eq_of_le hle with hlt | heq1
    · exact hlt
    · exfalso; rw [heq1, one_pow] at hsq; exact (lt_irrefl (1 : ℝ)) hsq
  have hsum_lt : (∑ j : Fin N, Real.cos (θ j)) < (N : ℝ) := by
    calc
      ∑ j : Fin N, Real.cos (θ j) < ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ Real.cos_le_one (θ j)) ⟨i, Finset.mem_univ i, hcos_lt⟩
      _ = (N : ℝ) := by simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hR_lt : phaseOrderParam N θ < 1 := by
    rw [hR, ← havg]
    calc
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.cos (θ j) < (N : ℝ)⁻¹ * (N : ℝ) := by
        gcongr
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
  have hF_lt : F < -(p : ℝ) * K := by
    have hdiv_lt : F / (-((p : ℝ) * K)) < 1 := by
      have heq_div : F / (-((p : ℝ) * K)) = -F / ((p : ℝ) * K) := by ring
      rw [heq_div, ← hR]
      exact hR_lt
    have hpos : 0 < -((p : ℝ) * K) := neg_pos.mpr hpK_neg
    linarith [(div_lt_one hpos).mp hdiv_lt]
  have hop := phaseLocked_orderParams hN C θ
  refine ⟨harg, hrel, hR, hF_lt, hR_lt, hop.1, fun d ↦ ⟨hop.2.1 d, ?_⟩,
    fun d ↦ ⟨hop.2.2 d, ?_⟩⟩
  · rw [hop.2.1 d]; exact hR_lt
  · rw [hop.2.2 d]; exact hR_lt

/-! ### 3. Bifurcation endpoints, existence range, and symmetric two-branch realization -/

/-- Sync-dots bifurcation endpoint (`main-v2.tex:474-477`): $p K (1/\sqrt{2}) = -F$ holds if and
only if $F = -p K / \sqrt{2}$. -/
theorem phaseLocked_syncDots_bifurcation (p : ℕ) (K F : ℝ) :
    (p : ℝ) * K * (1 / Real.sqrt 2) = -F ↔ F = -(p : ℝ) * K / Real.sqrt 2 := by
  have h1 : (p : ℝ) * K * (1 / Real.sqrt 2) = (p : ℝ) * K / Real.sqrt 2 := by ring
  have h2 : -((p : ℝ) * K / Real.sqrt 2) = -(p : ℝ) * K / Real.sqrt 2 := by ring
  constructor <;> intro h <;> linarith

/-- Pinned bifurcation endpoint (`main-v2.tex:478-479`): $p K \cdot 1 = -F$ holds if and only if
$F = -p K$. -/
theorem phaseLocked_pinned_bifurcation (p : ℕ) (K F : ℝ) :
    (p : ℝ) * K * 1 = -F ↔ F = -(p : ℝ) * K := by
  constructor <;> intro h <;> linarith

/-- **Phase-locked existence range (`main-v2.tex:484, 572, 597`)**:
when $p \ge 1$, $K < 0$, and $p K R_\theta = -F$, the phase-coherence bounds
$1/\sqrt{2} < R_\theta < 1$ hold if and only if $-p K / \sqrt{2} < F < -p K$. -/
theorem phaseLocked_existence_range {p N : ℕ} (hp : 1 ≤ p) {K : ℝ} (hK : K < 0) (F : ℝ)
    (θ : Fin N → ℝ) (hrel : (p : ℝ) * K * phaseOrderParam N θ = -F) :
    (1 / Real.sqrt 2 < phaseOrderParam N θ ∧ phaseOrderParam N θ < 1) ↔
      -(p : ℝ) * K / Real.sqrt 2 < F ∧ F < -(p : ℝ) * K := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpK_pos : 0 < -((p : ℝ) * K) := neg_pos.mpr (mul_neg_of_pos_of_neg hp_pos hK)
  have hF_eq : F = (-((p : ℝ) * K)) * phaseOrderParam N θ := by linarith
  have hleft_eq : (-((p : ℝ) * K)) * (1 / Real.sqrt 2) = -(p : ℝ) * K / Real.sqrt 2 := by ring
  have hright_eq : (-((p : ℝ) * K)) * 1 = -(p : ℝ) * K := by ring
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [hF_eq, ← hleft_eq]
      exact mul_lt_mul_of_pos_left hlo hpK_pos
    · rw [hF_eq, ← hright_eq]
      exact mul_lt_mul_of_pos_left hhi hpK_pos
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [hF_eq, ← hleft_eq] at hlo
      exact (mul_lt_mul_iff_right₀ hpK_pos).mp hlo
    · rw [hF_eq, ← hright_eq] at hhi
      exact (mul_lt_mul_iff_right₀ hpK_pos).mp hhi

/-- Equilibrium-based existence range: for any non-pinned/non-antipodal spatially collapsed
equilibrium (`∃ i, Real.sin (θ i) ≠ 0`, `p ≥ 1`, `K < 0`, `F > 0`), `1 / √2 < R_θ < 1` holds iff
`-pK / √2 < F < -pK`. -/
theorem phaseLocked_existence_range_of_eq {N p : ℕ} (hp : 1 ≤ p) {K F : ℝ} (hK : K < 0)
    (hF : 0 < F) {C : Fin p → ℝ} {θ : Fin N → ℝ}
    (heq : IsPeriodicEquilibrium K F (fun _ ↦ C) θ)
    (hne : ∃ i : Fin N, Real.sin (θ i) ≠ 0) :
    (1 / Real.sqrt 2 < phaseOrderParam N θ ∧ phaseOrderParam N θ < 1) ↔
      -(p : ℝ) * K / Real.sqrt 2 < F ∧ F < -(p : ℝ) * K :=
  phaseLocked_existence_range hp hK F θ (phaseLocked_relation_of_ne_zero hp hK hF heq hne).2.1

/-- Symmetric two-branch phase configuration on $N = 2m$ swarmalators, placing $m$ swarmalators
at phase $-\alpha$ and $m$ swarmalators at phase $+\alpha$. -/
def twoBranchPhaseLockedPhase (m : ℕ) (α : ℝ) : Fin (m + m) → ℝ :=
  Fin.addCases (fun _ : Fin m ↦ -α) (fun _ : Fin m ↦ α)

theorem twoBranchPhaseLockedPhase_def (m : ℕ) (α : ℝ) :
    twoBranchPhaseLockedPhase m α =
      Fin.addCases (fun _ : Fin m ↦ -α) (fun _ : Fin m ↦ α) := by
  unfold twoBranchPhaseLockedPhase
  rfl

@[simp]
theorem twoBranchPhaseLockedPhase_castAdd (m : ℕ) (α : ℝ) (i : Fin m) :
    twoBranchPhaseLockedPhase m α (Fin.castAdd m i) = -α := by
  simp only [twoBranchPhaseLockedPhase_def, Fin.addCases_left]

theorem twoBranchPhaseLockedPhase_natAdd (m : ℕ) (α : ℝ) (i : Fin m) :
    twoBranchPhaseLockedPhase m α (Fin.natAdd m i) = α := by
  simp only [twoBranchPhaseLockedPhase_def, Fin.addCases_right]

@[simp]
theorem twoBranchPhaseLockedPhase_addNat (m : ℕ) (α : ℝ) (i : Fin m) :
    twoBranchPhaseLockedPhase m α (i.addNat m) = α := by
  rw [← Fin.natAdd_eq_addNat]
  exact twoBranchPhaseLockedPhase_natAdd m α i

/-- Kuramoto mean field of the symmetric two-branch phase configuration ($m > 0$):
$\frac{1}{2m} \sum_j e^{\mathrm{i}\theta_j} = \cos \alpha$. -/
theorem kuramotoMeanField_twoBranchPhaseLocked {m : ℕ} (hm : 0 < m) (α : ℝ) :
    kuramotoMeanField (m + m) (twoBranchPhaseLockedPhase m α) = ((Real.cos α : ℝ) : ℂ) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp_sum :
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) + Complex.exp (Complex.I * (α : ℂ)) =
        ((2 * Real.cos α : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  rw [kuramotoMeanField_def, Fin.sum_univ_add]
  have hsum :
      (∑ i : Fin m,
          Complex.exp (Complex.I * (twoBranchPhaseLockedPhase m α (Fin.castAdd m i) : ℂ))) +
          ∑ i : Fin m,
            Complex.exp (Complex.I * (twoBranchPhaseLockedPhase m α (Fin.natAdd m i) : ℂ)) =
        (m : ℂ) * ((2 * Real.cos α : ℝ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    simp only [twoBranchPhaseLockedPhase_castAdd, twoBranchPhaseLockedPhase_natAdd,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_sum]
  rw [hsum]
  push_cast
  field_simp [hm_ne]
  ring

/-- Scalar Kuramoto order parameter of the symmetric two-branch configuration ($m > 0$):
$R_\theta = |\cos \alpha|$. -/
theorem phaseOrderParam_twoBranchPhaseLocked {m : ℕ} (hm : 0 < m) (α : ℝ) :
    phaseOrderParam (m + m) (twoBranchPhaseLockedPhase m α) = |Real.cos α| := by
  rw [phaseOrderParam_def, kuramotoOrderParam_def, kuramotoMeanField_twoBranchPhaseLocked hm,
    Complex.norm_real, Real.norm_eq_abs]

/-- Exact equilibrium characterization for the symmetric two-branch configuration ($m > 0$):
`(fun _ ↦ C, twoBranchPhaseLockedPhase m α)` is an equilibrium iff
`(F + p * K * cos α) * sin α = 0`. -/
theorem isPeriodicEquilibrium_twoBranchPhaseLocked_iff {p m : ℕ} (hm : 0 < m) (K F : ℝ)
    (C : Fin p → ℝ) (α : ℝ) :
    IsPeriodicEquilibrium K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) ↔
      (F + (p : ℝ) * K * Real.cos α) * Real.sin α = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcast :
      ∀ i₀ : Fin m,
        normPeriodicPhaseRHS K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) (Fin.castAdd m i₀) =
          (F + (p : ℝ) * K * Real.cos α) * Real.sin α := fun _ ↦ by
    rw [normPeriodicPhaseRHS_phaseLocked_eq, twoBranchPhaseLockedPhase_castAdd, Real.sin_neg,
      Fin.sum_univ_add]
    simp only [twoBranchPhaseLockedPhase_castAdd, twoBranchPhaseLockedPhase_natAdd, sub_self,
      Real.sin_zero, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : α - -α = 2 * α := by ring
    rw [h2, Real.sin_two_mul]
    push_cast
    field_simp [hm_ne]
    ring
  have hnat :
      ∀ i₀ : Fin m,
        normPeriodicPhaseRHS K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) (Fin.natAdd m i₀) =
          -((F + (p : ℝ) * K * Real.cos α) * Real.sin α) := fun _ ↦ by
    rw [normPeriodicPhaseRHS_phaseLocked_eq, twoBranchPhaseLockedPhase_natAdd, Fin.sum_univ_add]
    simp only [twoBranchPhaseLockedPhase_castAdd, twoBranchPhaseLockedPhase_natAdd, sub_self,
      Real.sin_zero, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : -α - α = -(2 * α) := by ring
    rw [h2, Real.sin_neg, Real.sin_two_mul]
    push_cast
    field_simp [hm_ne]
    ring
  rw [isPeriodicEquilibrium_iff]
  constructor
  · intro ⟨_, hphase⟩
    have h0 := hphase (Fin.castAdd m ⟨0, hm⟩)
    rwa [hcast ⟨0, hm⟩] at h0
  · intro heq
    refine ⟨fun i d ↦ normPeriodicSpatialRHS_phaseLocked C _ i d, fun i ↦ ?_⟩
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    cases x with
    | inl i₀ => rw [finSumFinEquiv_apply_left, hcast i₀, heq]
    | inr i₀ => rw [finSumFinEquiv_apply_right, hnat i₀, heq, neg_zero]

/-- **Explicit symmetric two-branch phase-locked equilibrium (`main-v2.tex:461, 470`)**:
for $p \ge 1$, $m > 0$, $K < 0$, and $0 < F < -pK$, setting
$\alpha = \arccos(-F / (pK))$ gives an exact equilibrium
`(fun _ ↦ C, twoBranchPhaseLockedPhase m α)` with $R_\theta = -F / (pK)$, $\psi_\theta = 0$,
$\alpha \in (0, \pi / 2)$, and $|\theta_i| < \pi / 2$ for every swarmalator. -/
theorem isPeriodicEquilibrium_twoBranchPhaseLocked {p m : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    {K F : ℝ} (hK : K < 0) (hF_pos : 0 < F) (hF_lt : F < -(p : ℝ) * K) (C : Fin p → ℝ) :
    let α : ℝ := Real.arccos (-F / ((p : ℝ) * K))
    IsPeriodicEquilibrium K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) ∧
      phaseOrderParam (m + m) (twoBranchPhaseLockedPhase m α) = -F / ((p : ℝ) * K) ∧
      0 < α ∧ α < Real.pi / 2 ∧
      (∀ i : Fin (m + m), |twoBranchPhaseLockedPhase m α i| < Real.pi / 2) ∧
      Complex.arg (kuramotoMeanField (m + m) (twoBranchPhaseLockedPhase m α)) = 0 := by
  intro α
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpK_neg : (p : ℝ) * K < 0 := mul_neg_of_pos_of_neg hp_pos hK
  have hpK_pos : 0 < -((p : ℝ) * K) := neg_pos.mpr hpK_neg
  have hr_pos : 0 < -F / ((p : ℝ) * K) := div_pos_of_neg_of_neg (neg_neg_of_pos hF_pos) hpK_neg
  have hr_lt : -F / ((p : ℝ) * K) < 1 := by
    have hdiv_eq : -F / ((p : ℝ) * K) = F / (-((p : ℝ) * K)) := by ring
    rw [hdiv_eq, div_lt_one hpK_pos]
    linarith [hF_lt]
  have hcos : Real.cos α = -F / ((p : ℝ) * K) :=
    Real.cos_arccos (by linarith) hr_lt.le
  have heq : IsPeriodicEquilibrium K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) := by
    rw [isPeriodicEquilibrium_twoBranchPhaseLocked_iff hm]
    rw [hcos, mul_div_cancel₀ _ hpK_neg.ne, add_neg_cancel, zero_mul]
  have hR : phaseOrderParam (m + m) (twoBranchPhaseLockedPhase m α) = -F / ((p : ℝ) * K) := by
    rw [phaseOrderParam_twoBranchPhaseLocked hm, hcos, abs_of_pos hr_pos]
  have hα_pos : 0 < α := Real.arccos_pos.mpr hr_lt
  have hα_lt : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hr_pos
  have habs : ∀ i : Fin (m + m), |twoBranchPhaseLockedPhase m α i| < Real.pi / 2 := by
    intro i
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    cases x with
    | inl i₀ =>
      rw [finSumFinEquiv_apply_left, twoBranchPhaseLockedPhase_castAdd, abs_neg,
        abs_of_pos hα_pos]
      exact hα_lt
    | inr i₀ =>
      rw [finSumFinEquiv_apply_right, twoBranchPhaseLockedPhase_natAdd, abs_of_pos hα_pos]
      exact hα_lt
  have harg : Complex.arg (kuramotoMeanField (m + m) (twoBranchPhaseLockedPhase m α)) = 0 := by
    rw [kuramotoMeanField_twoBranchPhaseLocked hm, hcos]
    exact Complex.arg_ofReal_of_nonneg hr_pos.le
  exact ⟨heq, hR, hα_pos, hα_lt, habs, harg⟩

/-- **Realization across the full existence interval (`main-v2.tex:317, 484, 572, 597`)**:
whenever $p \ge 1$, $m > 0$, $K < 0$, and $-pK/\sqrt{2} < F < -pK$, the symmetric two-branch
state with $\alpha = \arccos(-F / (pK))$ is an equilibrium satisfying $\alpha \in (0, \pi / 4)$,
$1/\sqrt{2} < R_\theta < 1$, $R_{x_d} = 1$, $S_\pm = T_\pm = R_\theta < 1$, and
$\langle V \rangle = 0$. -/
theorem twoBranchPhaseLocked_in_existence_range {p m : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    {K F : ℝ} (hK : K < 0) (hF_lo : -(p : ℝ) * K / Real.sqrt 2 < F)
    (hF_hi : F < -(p : ℝ) * K) (C : Fin p → ℝ) :
    let α : ℝ := Real.arccos (-F / ((p : ℝ) * K))
    let θ : Fin (m + m) → ℝ := twoBranchPhaseLockedPhase m α
    IsPeriodicEquilibrium K F (fun _ ↦ C) θ ∧
      (0 < α ∧ α < Real.pi / 4) ∧
      (1 / Real.sqrt 2 < phaseOrderParam (m + m) θ ∧ phaseOrderParam (m + m) θ < 1) ∧
      (∀ d : Fin p, spatialOrderParam (m + m) p (fun _ ↦ C) d = 1) ∧
      (∀ d : Fin p, torusRainbowOrderParamPlus (m + m) p (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ ∧
        torusRainbowOrderParamPlus (m + m) p (fun _ ↦ C) θ d < 1) ∧
      (∀ d : Fin p, torusRainbowOrderParamMinus (m + m) p (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ ∧
        torusRainbowOrderParamMinus (m + m) p (fun _ ↦ C) θ d < 1) ∧
      meanSpeedPeriodic (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) = 0 := by
  intro α θ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpK_neg : (p : ℝ) * K < 0 := mul_neg_of_pos_of_neg hp_pos hK
  have hpK_pos : 0 < -((p : ℝ) * K) := neg_pos.mpr hpK_neg
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hF_pos : 0 < F := lt_trans (div_pos (by linarith) hsqrt_pos) hF_lo
  have hbase := isPeriodicEquilibrium_twoBranchPhaseLocked hp hm hK hF_pos hF_hi C
  have hr_gt : Real.sqrt 2 / 2 < -F / ((p : ℝ) * K) := by
    have h1 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp [hsqrt_pos.ne']
      norm_num [Real.sq_sqrt]
    have hdiv_eq : -F / ((p : ℝ) * K) = F / (-((p : ℝ) * K)) := by ring
    rw [← h1, hdiv_eq, lt_div_iff₀ hpK_pos]
    linarith [hF_lo, show (-(p : ℝ) * K) / Real.sqrt 2 = 1 / Real.sqrt 2 * (-((p : ℝ) * K)) by
      ring]
  have hα_lt_pi4 : α < Real.pi / 4 := by
    have harc_pi4 : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 :=
      Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
        Real.cos_pi_div_four.symm
    have hlt_one : -F / ((p : ℝ) * K) < 1 := by
      have hdiv_eq : -F / ((p : ℝ) * K) = F / (-((p : ℝ) * K)) := by ring
      rw [hdiv_eq, div_lt_one hpK_pos]
      linarith [hF_hi]
    rw [← harc_pi4]
    exact Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg 2]) hr_gt hlt_one.le
  have hR_range :
      1 / Real.sqrt 2 < phaseOrderParam (m + m) θ ∧ phaseOrderParam (m + m) θ < 1 := by
    have hrel : (p : ℝ) * K * phaseOrderParam (m + m) θ = -F := by
      rw [hbase.2.1, mul_div_cancel₀ _ hpK_neg.ne]
    exact (phaseLocked_existence_range hp hK F θ hrel).mpr ⟨hF_lo, hF_hi⟩
  have hN : 0 < m + m := Nat.add_pos_left hm m
  have hop := phaseLocked_orderParams hN C θ
  have hvel : meanSpeedPeriodic (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) = 0 := by
    have hzero : (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) =
        fun (_ : Fin (m + m)) (_ : Fin p) ↦ (0 : ℝ) := by
      ext i d
      exact normPeriodicSpatialRHS_phaseLocked C θ i d
    rw [hzero, meanSpeedPeriodic_zero]
  refine ⟨hbase.1, ⟨hbase.2.2.1, hα_lt_pi4⟩, hR_range, hop.1,
    fun d ↦ ⟨hop.2.1 d, (hop.2.1 d).symm ▸ hR_range.2⟩,
    fun d ↦ ⟨hop.2.2 d, (hop.2.2 d).symm ▸ hR_range.2⟩, hvel⟩

/-- **Spatial coupling bifurcation criterion (`main-v2.tex:474-485`)**:
at `cos α = -F / (p K)` with `F > 0, K < 0, p ≥ 1`, the cross-cluster spatial coupling
coefficient satisfies `cos (2 α) = 2 * (F / (p K)) ^ 2 - 1` and is strictly positive if and
only if `-p K / √2 < F`, explaining why spatial collapse stabilizes above `-p K / √2` while
sync dots separate in space below `-p K / √2`. -/
theorem phaseLocked_spatial_coupling_pos_iff {p : ℕ} (hp : 1 ≤ p) {K F : ℝ} (hK : K < 0)
    (hF : 0 < F) {α : ℝ} (hcos : Real.cos α = -F / ((p : ℝ) * K)) :
    Real.cos (2 * α) = 2 * (F / ((p : ℝ) * K)) ^ 2 - 1 ∧
      (0 < Real.cos (2 * α) ↔ -(p : ℝ) * K / Real.sqrt 2 < F) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpK_pos : 0 < -((p : ℝ) * K) := neg_pos.mpr (mul_neg_of_pos_of_neg hp_pos hK)
  have hcos2 : Real.cos (2 * α) = 2 * (F / ((p : ℝ) * K)) ^ 2 - 1 := by
    rw [Real.cos_two_mul, hcos]
    ring
  refine ⟨hcos2, ?_⟩
  rw [hcos2]
  have hsq_eq : (F / ((p : ℝ) * K)) ^ 2 = (F / (-((p : ℝ) * K))) ^ 2 := by ring
  have hhalf : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hu_pos : 0 < F / (-((p : ℝ) * K)) := div_pos hF hpK_pos
  have hinv_nonneg : 0 ≤ 1 / Real.sqrt 2 := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
  calc
    0 < 2 * (F / ((p : ℝ) * K)) ^ 2 - 1 ↔ (1 / 2 : ℝ) < (F / (-((p : ℝ) * K))) ^ 2 := by
      rw [hsq_eq]; constructor <;> intro h <;> linarith
    _ ↔ (1 / Real.sqrt 2) ^ 2 < (F / (-((p : ℝ) * K))) ^ 2 := by rw [hhalf]
    _ ↔ 1 / Real.sqrt 2 < F / (-((p : ℝ) * K)) :=
      sq_lt_sq₀ hinv_nonneg hu_pos.le
    _ ↔ -(p : ℝ) * K / Real.sqrt 2 < F := by
      rw [lt_div_iff₀ hpK_pos]
      have hlhs : 1 / Real.sqrt 2 * (-((p : ℝ) * K)) = -(p : ℝ) * K / Real.sqrt 2 := by ring
      rw [hlhs]

/-- Exact $(2m) \times (2m)$ spatial Jacobian block $\partial \dot{x}_d / \partial x_d$ along
coordinate $d$ at the symmetric two-branch phase-locked configuration `(fun _ ↦ C,
twoBranchPhaseLockedPhase m α)`. -/
noncomputable def twoBranchPhaseLockedSpatialBlock (m : ℕ) (α : ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  let diag : ℝ := -(((m - 1 : ℕ) : ℝ) + (m : ℝ) * Real.cos (2 * α)) / ((m + m : ℕ) : ℝ)
  twoClusterCouplingMatrix m diag diag (((m + m : ℕ) : ℝ)⁻¹)
    (Real.cos (2 * α) / ((m + m : ℕ) : ℝ))

theorem twoBranchPhaseLockedSpatialBlock_def (m : ℕ) (α : ℝ) :
    twoBranchPhaseLockedSpatialBlock m α =
      twoClusterCouplingMatrix m
        (-(((m - 1 : ℕ) : ℝ) + (m : ℝ) * Real.cos (2 * α)) / ((m + m : ℕ) : ℝ))
        (-(((m - 1 : ℕ) : ℝ) + (m : ℝ) * Real.cos (2 * α)) / ((m + m : ℕ) : ℝ))
        (((m + m : ℕ) : ℝ)⁻¹) (Real.cos (2 * α) / ((m + m : ℕ) : ℝ)) := by
  unfold twoBranchPhaseLockedSpatialBlock
  rfl

private lemma hasDerivAt_sin_zero_pert (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) c 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).const_mul c
  simpa using h.sin

/-- Exact spatial partial derivatives at `(fun _ ↦ C, twoBranchPhaseLockedPhase m α)`, verifying
that `twoBranchPhaseLockedSpatialBlock m α` is the spatial Jacobian block along each axis `d`
and cross-axis spatial partials vanish. -/
theorem hasDerivAt_normPeriodicSpatialRHS_twoBranchPhaseLocked {p m : ℕ} (C : Fin p → ℝ)
    (α : ℝ) (xi xk : Fin m ⊕ Fin m) (d e : Fin p) :
    HasDerivAt
      (fun t ↦ normPeriodicSpatialRHS
        (Function.update (fun _ ↦ C) (finSumFinEquiv xk) (Function.update C e (C e + t)))
        (twoBranchPhaseLockedPhase m α) (finSumFinEquiv xi) d)
      (if d = e then twoBranchPhaseLockedSpatialBlock m α xi xk else 0) 0 := by
  set i : Fin (m + m) := finSumFinEquiv xi
  set k : Fin (m + m) := finSumFinEquiv xk
  set θ : Fin (m + m) → ℝ := twoBranchPhaseLockedPhase m α
  by_cases hde : d = e
  · subst hde
    simp only [↓reduceIte]
    have hcoeff : ∀ j : Fin (m + m),
        HasDerivAt
          (fun t ↦ Real.sin
            (Function.update (fun _ ↦ C) k (Function.update C d (C d + t)) j d -
              Function.update (fun _ ↦ C) k (Function.update C d (C d + t)) i d) *
            Real.cos (θ j - θ i))
          (((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) *
            Real.cos (θ j - θ i)) 0 := fun j ↦ by
      have hs :
          (fun t : ℝ ↦ Real.sin
            (Function.update (fun _ ↦ C) k (Function.update C d (C d + t)) j d -
              Function.update (fun _ ↦ C) k (Function.update C d (C d + t)) i d) *
            Real.cos (θ j - θ i)) =
            fun t : ℝ ↦ Real.sin (((if j = k then (1 : ℝ) else 0) -
              (if i = k then 1 else 0)) * t) * Real.cos (θ j - θ i) := by
        ext t
        by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
      rw [hs]
      exact (hasDerivAt_sin_zero_pert _).mul_const _
    have hsum :
        HasDerivAt
          (fun t ↦ normPeriodicSpatialRHS
            (Function.update (fun _ ↦ C) k (Function.update C d (C d + t))) θ i d)
          (((m + m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + m),
            ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) *
              Real.cos (θ j - θ i)) 0 := by
      simpa only [normPeriodicSpatialRHS_def, Finset.sum_apply] using
        (HasDerivAt.sum fun j _ ↦ hcoeff j).const_mul (((m + m : ℕ) : ℝ)⁻¹)
    convert hsum using 1
    have hind :
        (∑ j : Fin (m + m),
          ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) *
            Real.cos (θ j - θ i)) =
          Real.cos (θ k - θ i) -
            (if i = k then ∑ j : Fin (m + m), Real.cos (θ j - θ i) else 0) := by
      have h1 : ∀ j : Fin (m + m),
          ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) *
            Real.cos (θ j - θ i) =
            (if j = k then Real.cos (θ k - θ i) else 0) -
              (if i = k then Real.cos (θ j - θ i) else 0) := fun j ↦ by
        by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hik : i = k <;> simp [hik]
    rw [hind]
    have hsum_cos :
        (∑ j : Fin (m + m), Real.cos (θ j - θ i)) = (m : ℝ) + (m : ℝ) * Real.cos (2 * α) := by
      rw [Fin.sum_univ_add]
      cases xi with
      | inl i₀ =>
        simp only [i, θ, finSumFinEquiv_apply_left, twoBranchPhaseLockedPhase_castAdd,
          twoBranchPhaseLockedPhase_natAdd, sub_self, Real.cos_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          show α - -α = 2 * α by ring]
      | inr i₀ =>
        simp only [i, θ, finSumFinEquiv_apply_right, twoBranchPhaseLockedPhase_castAdd,
          twoBranchPhaseLockedPhase_natAdd, sub_self, Real.cos_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          show -α - α = -(2 * α) by ring, Real.cos_neg, add_comm]
    rw [twoBranchPhaseLockedSpatialBlock_def]
    rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
    · rw [twoClusterCouplingMatrix_apply_inl_inl]
      by_cases hik : i₀ = k₀
      · have hik' : i = k := by simp [i, k, hik]
        have hm_pos : 0 < m := Fin.pos i₀
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hik hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hik' hc), hsum_cos, hik', sub_self,
          Real.cos_zero, Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      · have hik' : i ≠ k := fun h ↦ hik (Sum.inl.inj (finSumFinEquiv.injective h))
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik')]
        simp only [sub_zero, i, k, θ, finSumFinEquiv_apply_left,
          twoBranchPhaseLockedPhase_castAdd, sub_self, Real.cos_zero, mul_one]
    · rw [twoClusterCouplingMatrix_apply_inl_inr]
      have hik' : i ≠ k := fun h ↦ by cases finSumFinEquiv.injective h
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik')]
      simp only [sub_zero, i, k, θ, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        twoBranchPhaseLockedPhase_castAdd, twoBranchPhaseLockedPhase_natAdd,
        show α - -α = 2 * α by ring]
      ring
    · rw [twoClusterCouplingMatrix_apply_inr_inl]
      have hik' : i ≠ k := fun h ↦ by cases finSumFinEquiv.injective h
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik')]
      simp only [sub_zero, i, k, θ, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        twoBranchPhaseLockedPhase_castAdd, twoBranchPhaseLockedPhase_natAdd,
        show -α - α = -(2 * α) by ring, Real.cos_neg]
      ring
    · rw [twoClusterCouplingMatrix_apply_inr_inr]
      by_cases hik : i₀ = k₀
      · have hik' : i = k := by simp [i, k, hik]
        have hm_pos : 0 < m := Fin.pos i₀
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hik hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hik' hc), hsum_cos, hik', sub_self,
          Real.cos_zero, Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      · have hik' : i ≠ k := fun h ↦ hik (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hik')]
        simp only [sub_zero, i, k, θ, finSumFinEquiv_apply_right,
          twoBranchPhaseLockedPhase_natAdd, sub_self, Real.cos_zero, mul_one]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hde)]
    have hconst :
        (fun t ↦ normPeriodicSpatialRHS
          (Function.update (fun _ ↦ C) k (Function.update C e (C e + t))) θ i d) =
          fun _ ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d := by
      ext t
      simp only [normPeriodicSpatialRHS_def, Function.update_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik, hde]
    rw [hconst]
    exact hasDerivAt_const 0 _

/-- Exact characteristic polynomial of `twoBranchPhaseLockedSpatialBlock m α` for $m > 0$:
$X (X + \cos(2\alpha)) (X + \cos^2 \alpha)^{2(m - 1)}$. -/
theorem charpoly_twoBranchPhaseLockedSpatialBlock {m : ℕ} (hm : 0 < m) (α : ℝ) :
    (twoBranchPhaseLockedSpatialBlock m α).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (Real.cos (2 * α))) *
        (Polynomial.X + Polynomial.C (Real.cos α ^ 2)) ^ (2 * (m - 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [twoBranchPhaseLockedSpatialBlock_def, charpoly_twoClusterCouplingMatrix hm]
  have hrow :
      -(((m - 1 : ℕ) : ℝ) + (m : ℝ) * Real.cos (2 * α)) / ((m + m : ℕ) : ℝ) +
          ((m - 1 : ℕ) : ℝ) * ((m + m : ℕ) : ℝ)⁻¹ =
        -(Real.cos (2 * α) / 2) := by
    rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast
    field_simp [hm_ne]
    ring
  have hoff :
      Real.cos (2 * α) / ((m + m : ℕ) : ℝ) * (Real.cos (2 * α) / ((m + m : ℕ) : ℝ)) *
          (m : ℝ) * (m : ℝ) =
        (Real.cos (2 * α) / 2) ^ 2 := by
    push_cast
    field_simp [hm_ne]
    ring
  have hdiff :
      -(((m - 1 : ℕ) : ℝ) + (m : ℝ) * Real.cos (2 * α)) / ((m + m : ℕ) : ℝ) -
          ((m + m : ℕ) : ℝ)⁻¹ =
        -(Real.cos α ^ 2) := by
    rw [Nat.cast_sub hm, Nat.cast_one, Real.cos_two_mul]
    push_cast
    field_simp [hm_ne]
    ring
  rw [hrow, hoff, hdiff]
  have hquad :
      (Polynomial.X - Polynomial.C (-(Real.cos (2 * α) / 2))) *
          (Polynomial.X - Polynomial.C (-(Real.cos (2 * α) / 2))) -
        Polynomial.C ((Real.cos (2 * α) / 2) ^ 2) =
      Polynomial.X * (Polynomial.X + Polynomial.C (Real.cos (2 * α))) := by
    have h2 :
        Polynomial.C (Real.cos (2 * α) / 2) + Polynomial.C (Real.cos (2 * α) / 2) =
          Polynomial.C (Real.cos (2 * α)) := by
      rw [← Polynomial.C_add]
      congr 1
      ring
    have hsq :
        Polynomial.C (Real.cos (2 * α) / 2) * Polynomial.C (Real.cos (2 * α) / 2) =
          Polynomial.C ((Real.cos (2 * α) / 2) ^ 2) := by
      rw [← Polynomial.C_mul, sq]
    simp only [map_neg, sub_neg_eq_add]
    linear_combination Polynomial.X * h2 + hsq
  rw [hquad]
  simp only [map_neg, sub_neg_eq_add]
  rw [mul_assoc, ← pow_add, ← two_mul]

/-- Exact spectral explanation of the `F = -p K / √2` bifurcation: for $p \ge 1$, $m > 0$,
$K < 0$, and $0 < F < -pK$ at $\alpha = \arccos(-F/(pK))$, `(fun _ ↦ C,
twoBranchPhaseLockedPhase m α)` is an equilibrium and every root of the non-translational factor
$(X + \cos(2\alpha))(X + \cos^2 \alpha)^{2(m-1)}$ of `twoBranchPhaseLockedSpatialBlock m α` is
strictly negative if and only if $-p K / \sqrt{2} < F$. -/
theorem twoBranchPhaseLocked_spatial_stable_iff {p m : ℕ} (hp : 1 ≤ p) (hm : 0 < m)
    {K F : ℝ} (hK : K < 0) (hF_pos : 0 < F) (hF_lt : F < -(p : ℝ) * K) (C : Fin p → ℝ) :
    let α : ℝ := Real.arccos (-F / ((p : ℝ) * K))
    let q : ℝ[X] :=
      (Polynomial.X + Polynomial.C (Real.cos (2 * α))) *
        (Polynomial.X + Polynomial.C (Real.cos α ^ 2)) ^ (2 * (m - 1))
    (IsPeriodicEquilibrium K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) ∧
      (twoBranchPhaseLockedSpatialBlock m α).charpoly = Polynomial.X * q ∧
      ((∀ μ : ℝ, q.IsRoot μ → μ < 0) ↔ -(p : ℝ) * K / Real.sqrt 2 < F)) := by
  intro α q
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpK_neg : (p : ℝ) * K < 0 := mul_neg_of_pos_of_neg hp_pos hK
  have hpK_pos : 0 < -((p : ℝ) * K) := neg_pos.mpr hpK_neg
  have hr_pos : 0 < -F / ((p : ℝ) * K) := div_pos_of_neg_of_neg (neg_neg_of_pos hF_pos) hpK_neg
  have hr_lt : -F / ((p : ℝ) * K) < 1 := by
    have hdiv_eq : -F / ((p : ℝ) * K) = F / (-((p : ℝ) * K)) := by ring
    rw [hdiv_eq, div_lt_one hpK_pos]
    linarith [hF_lt]
  have hcos : Real.cos α = -F / ((p : ℝ) * K) := Real.cos_arccos (by linarith) hr_lt.le
  have hcos2_pos_iff : 0 < Real.cos (2 * α) ↔ -(p : ℝ) * K / Real.sqrt 2 < F :=
    (phaseLocked_spatial_coupling_pos_iff hp hK hF_pos hcos).2
  have heq : IsPeriodicEquilibrium K F (fun _ ↦ C) (twoBranchPhaseLockedPhase m α) :=
    (isPeriodicEquilibrium_twoBranchPhaseLocked hp hm hK hF_pos hF_lt C).1
  have hchar : (twoBranchPhaseLockedSpatialBlock m α).charpoly = Polynomial.X * q := by
    simpa [q, mul_assoc] using charpoly_twoBranchPhaseLockedSpatialBlock hm α
  refine ⟨heq, hchar, ?_⟩
  constructor
  · intro hroots
    rw [← hcos2_pos_iff]
    have hroot : q.IsRoot (-Real.cos (2 * α)) := by
      simp [q]
    linarith [hroots (-Real.cos (2 * α)) hroot]
  · intro hF_gt μ hroot
    have hcos2_pos : 0 < Real.cos (2 * α) := hcos2_pos_iff.mpr hF_gt
    simp only [q, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, mul_eq_zero] at hroot
    rcases hroot with h1 | h2
    · linarith
    · have hzero := eq_zero_of_pow_eq_zero h2
      have hsq_pos : 0 < Real.cos α ^ 2 := by rw [hcos]; exact sq_pos_of_pos hr_pos
      linarith

/-! ### 4. 1D (`p = 1`), 2D (`p = 2`, Eq. (24)), and 3D (`p = 3`, Eq. (35)) specializations -/

/-- 1D phase-locked existence range (`p = 1`, `main-v2.tex:572`):
$-K / \sqrt{2} < F < -K$ for $K < 0$. -/
theorem phaseLocked_1D_existence_range {N : ℕ} {K : ℝ} (hK : K < 0) (F : ℝ) (θ : Fin N → ℝ)
    (hrel : K * phaseOrderParam N θ = -F) :
    (1 / Real.sqrt 2 < phaseOrderParam N θ ∧ phaseOrderParam N θ < 1) ↔
      -K / Real.sqrt 2 < F ∧ F < -K := by
  have h := phaseLocked_existence_range (p := 1) (by decide) hK F θ (by simpa using hrel)
  simpa using h

/-- 2D phase-locked existence range (`p = 2`, Eq. (24), `main-v2.tex:484, 572`):
$-K \sqrt{2} < F < -2 K$ for $K < 0$. -/
theorem phaseLocked_2D_existence_range {N : ℕ} {K : ℝ} (hK : K < 0) (F : ℝ) (θ : Fin N → ℝ)
    (hrel : 2 * K * phaseOrderParam N θ = -F) :
    (1 / Real.sqrt 2 < phaseOrderParam N θ ∧ phaseOrderParam N θ < 1) ↔
      -K * Real.sqrt 2 < F ∧ F < -(2 * K) := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h := phaseLocked_existence_range (p := 2) (by decide) hK F θ (by simpa using hrel)
  have h2K : -((2 : ℕ) : ℝ) * K / Real.sqrt 2 = -K * Real.sqrt 2 := by
    norm_num
    field_simp [hsqrt_ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hhi : -((2 : ℕ) : ℝ) * K = -(2 * K) := by norm_num
  rw [h2K, hhi] at h
  exact h

/-- 3D phase-locked existence range (`p = 3`, Eq. (35), `main-v2.tex:597, 572`):
$-3 K / \sqrt{2} < F < -3 K$ for $K < 0$. -/
theorem phaseLocked_3D_existence_range {N : ℕ} {K : ℝ} (hK : K < 0) (F : ℝ) (θ : Fin N → ℝ)
    (hrel : 3 * K * phaseOrderParam N θ = -F) :
    (1 / Real.sqrt 2 < phaseOrderParam N θ ∧ phaseOrderParam N θ < 1) ↔
      -(3 * K) / Real.sqrt 2 < F ∧ F < -(3 * K) := by
  have h := phaseLocked_existence_range (p := 3) (by decide) hK F θ (by simpa using hrel)
  simpa [mul_assoc, neg_mul] using h

/-- Explicit 1D two-branch realization across `-K / √2 < F < -K` (`K < 0`). -/
theorem exists_twoBranchPhaseLocked_1D {m : ℕ} (hm : 0 < m) {K F : ℝ} (hK : K < 0)
    (hF_lo : -K / Real.sqrt 2 < F) (hF_hi : F < -K) (C : Fin 1 → ℝ) :
    let α : ℝ := Real.arccos (-F / K)
    let θ : Fin (m + m) → ℝ := twoBranchPhaseLockedPhase m α
    IsPeriodicEquilibrium K F (fun _ ↦ C) θ ∧
      (0 < α ∧ α < Real.pi / 4) ∧
      (1 / Real.sqrt 2 < phaseOrderParam (m + m) θ ∧ phaseOrderParam (m + m) θ < 1) ∧
      spatialOrderParam (m + m) 1 (fun _ ↦ C) 0 = 1 ∧
      0 < Real.cos (2 * α) ∧
      meanSpeedPeriodic (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) = 0 := by
  have h := twoBranchPhaseLocked_in_existence_range (p := 1) (by decide) hm hK
    (by simpa using hF_lo) (by simpa using hF_hi) C
  simp only [Nat.cast_one, one_mul] at h
  have hF_pos : 0 < F :=
    lt_trans (div_pos (neg_pos.mpr hK) (Real.sqrt_pos.mpr (by norm_num))) hF_lo
  have hcos : Real.cos (Real.arccos (-F / K)) = -F / K := by
    have hr_pos : 0 < -F / K := div_pos_of_neg_of_neg (neg_neg_of_pos hF_pos) hK
    have hr_lt : -F / K < 1 := by
      rw [show -F / K = F / (-K) by ring, div_lt_one (neg_pos.mpr hK)]
      exact hF_hi
    exact Real.cos_arccos (by linarith) hr_lt.le
  have hpos := (phaseLocked_spatial_coupling_pos_iff (p := 1) (by decide) hK hF_pos
    (by simpa using hcos)).2.mpr (by simpa using hF_lo)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 0, hpos, h.2.2.2.2.2.2⟩

/-- Explicit 2D two-branch realization across `-K * √2 < F < -2 * K` (`K < 0`, Eq. (24),
`main-v2.tex:484`). -/
theorem exists_twoBranchPhaseLocked_2D {m : ℕ} (hm : 0 < m) {K F : ℝ} (hK : K < 0)
    (hF_lo : -K * Real.sqrt 2 < F) (hF_hi : F < -(2 * K)) (C : Fin 2 → ℝ) :
    let α : ℝ := Real.arccos (-F / (2 * K))
    let θ : Fin (m + m) → ℝ := twoBranchPhaseLockedPhase m α
    IsPeriodicEquilibrium K F (fun _ ↦ C) θ ∧
      (0 < α ∧ α < Real.pi / 4) ∧
      (1 / Real.sqrt 2 < phaseOrderParam (m + m) θ ∧ phaseOrderParam (m + m) θ < 1) ∧
      (∀ d : Fin 2, spatialOrderParam (m + m) 2 (fun _ ↦ C) d = 1) ∧
      (∀ d : Fin 2, torusRainbowOrderParamPlus (m + m) 2 (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ ∧
        torusRainbowOrderParamMinus (m + m) 2 (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ) ∧
      0 < Real.cos (2 * α) ∧
      meanSpeedPeriodic (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) = 0 := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlo : -(2 : ℝ) * K / Real.sqrt 2 < F := by
    have heq : -(2 : ℝ) * K / Real.sqrt 2 = -K * Real.sqrt 2 := by
      field_simp [hsqrt_ne]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hF_lo]
  have hhi : F < -(2 : ℝ) * K := by linarith [hF_hi]
  have h := twoBranchPhaseLocked_in_existence_range (p := 2) (by decide) hm hK hlo hhi C
  simp only [Nat.cast_ofNat] at h
  have hF_pos : 0 < F :=
    lt_trans (mul_pos (neg_pos.mpr hK) (Real.sqrt_pos.mpr (by norm_num))) hF_lo
  have hcos : Real.cos (Real.arccos (-F / (2 * K))) = -F / (2 * K) := by
    have hr_pos : 0 < -F / (2 * K) := div_pos_of_neg_of_neg (neg_neg_of_pos hF_pos) (by linarith)
    have hr_lt : -F / (2 * K) < 1 := by
      rw [show -F / (2 * K) = F / (-(2 * K)) by ring, div_lt_one (by linarith)]
      exact hF_hi
    exact Real.cos_arccos (by linarith) hr_lt.le
  have hpos := (phaseLocked_spatial_coupling_pos_iff (p := 2) (by decide) hK hF_pos
    (by simpa using hcos)).2.mpr (by simpa using hlo)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun d ↦ ⟨(h.2.2.2.2.1 d).1, (h.2.2.2.2.2.1 d).1⟩, hpos, h.2.2.2.2.2.2⟩

/-- Explicit 3D two-branch realization across `-(3 * K) / √2 < F < -(3 * K)` (`K < 0`, Eq. (35),
`main-v2.tex:597`). -/
theorem exists_twoBranchPhaseLocked_3D {m : ℕ} (hm : 0 < m) {K F : ℝ} (hK : K < 0)
    (hF_lo : -(3 * K) / Real.sqrt 2 < F) (hF_hi : F < -(3 * K)) (C : Fin 3 → ℝ) :
    let α : ℝ := Real.arccos (-F / (3 * K))
    let θ : Fin (m + m) → ℝ := twoBranchPhaseLockedPhase m α
    IsPeriodicEquilibrium K F (fun _ ↦ C) θ ∧
      (0 < α ∧ α < Real.pi / 4) ∧
      (1 / Real.sqrt 2 < phaseOrderParam (m + m) θ ∧ phaseOrderParam (m + m) θ < 1) ∧
      (∀ d : Fin 3, spatialOrderParam (m + m) 3 (fun _ ↦ C) d = 1) ∧
      (∀ d : Fin 3, torusRainbowOrderParamPlus (m + m) 3 (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ ∧
        torusRainbowOrderParamMinus (m + m) 3 (fun _ ↦ C) θ d =
          phaseOrderParam (m + m) θ) ∧
      0 < Real.cos (2 * α) ∧
      meanSpeedPeriodic (fun i d ↦ normPeriodicSpatialRHS (fun _ ↦ C) θ i d) = 0 := by
  have hlo : -(3 : ℝ) * K / Real.sqrt 2 < F := by
    rw [neg_mul]; exact hF_lo
  have hhi : F < -(3 : ℝ) * K := by
    rw [neg_mul]; exact hF_hi
  have h := twoBranchPhaseLocked_in_existence_range (p := 3) (by decide) hm hK hlo hhi C
  simp only [Nat.cast_ofNat] at h
  have hF_pos : 0 < F :=
    lt_trans (div_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))) hF_lo
  have hcos : Real.cos (Real.arccos (-F / (3 * K))) = -F / (3 * K) := by
    have hr_pos : 0 < -F / (3 * K) := div_pos_of_neg_of_neg (neg_neg_of_pos hF_pos) (by linarith)
    have hr_lt : -F / (3 * K) < 1 := by
      rw [show -F / (3 * K) = F / (-(3 * K)) by ring, div_lt_one (by linarith)]
      exact hF_hi
    exact Real.cos_arccos (by linarith) hr_lt.le
  have hpos := (phaseLocked_spatial_coupling_pos_iff (p := 3) (by decide) hK hF_pos
    (by simpa using hcos)).2.mpr (by simpa using hlo)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun d ↦ ⟨(h.2.2.2.2.1 d).1, (h.2.2.2.2.2.1 d).1⟩, hpos, h.2.2.2.2.2.2⟩

end Papers.arxiv_2411_17336

end
