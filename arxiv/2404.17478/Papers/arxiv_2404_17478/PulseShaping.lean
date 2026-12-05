module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17478.ErrorBudget
public import Papers.arxiv_2404_17478.Fidelity
public import Papers.arxiv_2404_17478.OptimalDrive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `sin^2` Pulse Shaping and Benchmark Witnesses (`arXiv:2404.17478`, Sec. V & App. D)

This module formalizes Section V and Appendix D (`main.tex:674–704, 886–910`): the exact Fourier
decomposition of `sin^2(h π t / T)`, exact second- and third-order shaped-pulse Magnus terms
(`Z_{2, sin^2}`, `Z_{3, sin^2}`), the optimal drive amplitude `Ω_{LD, sin^2}`, the universal `Z_3`
suppression theorem relative to rectangular driving (`main.tex:703`), Case-1 witnesses for
Section V / Appendix D, and unconditional joint non-vacuity witnesses at the paper benchmark
parameters (`main.tex:600–604`).

## Main definitions

* `sin2Mset`, `sin2Coeff`, `sin2Py`, `sin2Qy`, `sin2Px`, `sin2Qx`, `sin2P3`, `sin2Q3`,
  `omegaLDSin2`, `coeffZ3Sin2`: unified `sin^2(h π t / T)` Fourier profile and Appendix D
  polynomials (`main.tex:678–700, 889–910`).

## Main results

* `sin_sq_fourier`, `magnusZ2_sin2_gate`, `magnusZ2_sin2_m1`, `magnusZ2_sin2_m2`,
  `magnusZ3_sin2_m1`: exact shaped-pulse Magnus terms derived directly from `magnusZ2Coeff` and
  `magnusZ3Coeff` for arbitrary harmonic `h ≠ 0`.
* `omegaLDSin2_satisfies_gate_cond`: optimality of `Ω_{LD, sin^2}(h)` (`eq:Omega opt LD sin2`).
* `sin2_z3_suppressed_vs_rect`: universal proof that `|Z_{3, sin^2}(h)| < |Z_{3, rect}|` at their
  respective optimal `Ω_LD` amplitudes whenever `0 < L`, `0 < h`, `2 h ≤ K - L` (`main.tex:703`).
* Case-1 witnesses (`eqZ2_sin2_printed_sign_counterexample`,
  `sin2_h1_three_body_resonance_at_benchmark`, `appendixD_qx_typo_counterexample`,
  `appendixD_z3_factor4_counterexample`) and joint physical benchmark non-vacuity witnesses
  (`benchmark_rectangular_nonvacuity`, `benchmark_shaped_nonvacuity`).
-/

public section

noncomputable section

open Complex
open scoped TensorProduct

namespace Papers.arxiv_2404_17478

/-! ### Section V & Appendix D: Unified `sin^2(h π t / T)` Pulse Shaping (`main.tex:674–704,
  886–910`) -/

/-- Exact complex Fourier decomposition of `sin^2(h π t / T)`:
`sin^2(h π t / T) = 1/2 - (1/4) e^{i (2π/T) h t} - (1/4) e^{-i (2π/T) h t}` (`main.tex:678`). -/
theorem sin_sq_fourier (h : ℤ) {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    ((Real.sin ((h : ℝ) * Real.pi * t / T) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (1 / 4 : ℂ) * oscPhase T h t - (1 / 4 : ℂ) * oscPhase T (-h) t := by
  have hcos : Real.sin ((h : ℝ) * Real.pi * t / T) ^ 2 =
      (1 - Real.cos (2 * ((h : ℝ) * Real.pi * t / T))) / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos]
  push_cast
  rw [Complex.cos, oscPhase_eq_exp, oscPhase_eq_exp]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hpos : (2 * ((h : ℂ) * (Real.pi : ℂ) * (t : ℂ) / (T : ℂ))) * Complex.I =
      Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ)) * (h : ℂ) * (t : ℂ) := by
    field_simp [hTc]
  have hneg : -(2 * ((h : ℂ) * (Real.pi : ℂ) * (t : ℂ) / (T : ℂ))) * Complex.I =
      Complex.I * (2 * (Real.pi : ℂ) / (T : ℂ)) * ((-h : ℤ) : ℂ) * (t : ℂ) := by
    push_cast; field_simp [hTc]
  rw [hpos, hneg]
  ring

/-- Fourier harmonic support `{-h, 0, h}` of `sin^2(h π t / T)`. -/
def sin2Mset (h : ℤ) : Finset ℤ := {-h, 0, h}

/-- Fourier coefficients `c_0 = 1/2`, `c_{±h} = -1/4` of `sin^2(h π t / T)`. -/
def sin2Coeff (h : ℤ) (M : ℤ) : ℂ :=
  if M = 0 then (1 : ℂ) / 2 else if M = h ∨ M = -h then -((1 : ℂ) / 4) else 0

/-- Polynomial `p_y(K, L, h)` (`main.tex:890` at `h = 2`). -/
def sin2Py (K L h : ℝ) : ℝ :=
  3 * (K ^ 2 - L ^ 2) ^ 2 - h ^ 2 * (5 * K ^ 2 + 3 * L ^ 2 - 2 * h ^ 2)

/-- Polynomial `q_y(K, L, h)` (`main.tex:891` at `h = 2`). -/
def sin2Qy (K L h : ℝ) : ℝ :=
  8 * (K ^ 2 - L ^ 2) * ((K - L) ^ 2 - h ^ 2) * ((K + L) ^ 2 - h ^ 2)

/-- Polynomial `p_x(K, L, h)` (`main.tex:895` at `h = 2`). -/
def sin2Px (K L h : ℝ) : ℝ :=
  3 * (4 * K ^ 2 - L ^ 2) ^ 2 - h ^ 2 * (20 * K ^ 2 + 3 * L ^ 2 - 2 * h ^ 2)

/-- Repaired polynomial `q_x(K, L, h)` (repairing the `4 K^2 - L` typo in `main.tex:896`). -/
def sin2Qx (K L h : ℝ) : ℝ :=
  8 * (4 * K ^ 2 - L ^ 2) * ((2 * K - L) ^ 2 - h ^ 2) * ((2 * K + L) ^ 2 - h ^ 2)

/-- Polynomial `p_3(K, L, h)` (`main.tex:908` at `h = 2`). -/
def sin2P3 (K L h : ℝ) : ℝ :=
  (K ^ 2 + 3 * L ^ 2 - h ^ 2) * sin2Py K L h

/-- Polynomial `q_3(K, L, h)` (`main.tex:909` at `h = 2`). -/
def sin2Q3 (K L h : ℝ) : ℝ :=
  8 * (K ^ 2 - L ^ 2) ^ 2 * ((K - L) ^ 2 - h ^ 2) ^ 2 * ((K + L) ^ 2 - h ^ 2) ^ 2

/-- Optimal Lamb–Dicke drive amplitude `Ω_{LD, sin^2}(h)` (`main.tex:694`,
Eq. `eq:Omega opt LD sin2`). -/
def omegaLDSin2 (K L T η h : ℝ) : ℝ :=
  Real.pi / (η * T * Real.sqrt (2 * K)) * Real.sqrt (sin2Qy K L h / sin2Py K L h)

/-- Exact `Z_{3, sin^2}` coefficient `h^2 (K^2 Ω^3 T^3 η^5 / π^2) (p_3 / q_3)` (`main.tex:699`). -/
def coeffZ3Sin2 (K L Ω T η h : ℝ) : ℝ :=
  h ^ 2 * (K ^ 2 * Ω ^ 3 * T ^ 3 * η ^ 5 / Real.pi ^ 2) * (sin2P3 K L h / sin2Q3 K L h)

/-- Verification that `sin2Px K L 2` matches the expanded printed formula in `main.tex:895`. -/
theorem sin2Px_at_two (K L : ℝ) :
    sin2Px K L 2 =
      8 * (6 * K ^ 4 - 3 * K ^ 2 * L ^ 2 - 10 * K ^ 2 + 4) + 3 * (L ^ 4 - 4 * L ^ 2) := by
  unfold sin2Px; ring

/-- Exact 1D weighted inverse beat-note sums for `sin^2(h π t / T)`. -/
private lemma sin2_inv_sq_sum_one {K L h : ℤ} (hh : h ≠ 0)
    (h1 : (K : ℂ) + (L : ℂ) ≠ 0) (h2 : (K : ℂ) - (L : ℂ) ≠ 0)
    (h3 : (K : ℂ) + (L : ℂ) + (h : ℂ) ≠ 0) (h4 : (K : ℂ) + (L : ℂ) - (h : ℂ) ≠ 0)
    (h5 : (K : ℂ) - (L : ℂ) + (h : ℂ) ≠ 0) (h6 : (K : ℂ) - (L : ℂ) - (h : ℂ) ≠ 0) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M 1 μ : ℤ) : ℂ)) =
    2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ) := by
  have hne0 : (0 : ℤ) ≠ h := hh.symm
  have hne1 : -h ≠ 0 := by omega
  have hne2 : -h ≠ h := by omega
  have h4' : -(h : ℂ) + (K : ℂ) + (L : ℂ) ≠ 0 := by intro e; apply h4; linear_combination e
  have h6' : -(h : ℂ) + (K : ℂ) - (L : ℂ) ≠ 0 := by intro e; apply h6; linear_combination e
  have h3' : (h : ℂ) + (K : ℂ) + (L : ℂ) ≠ 0 := by intro e; apply h3; linear_combination e
  have h5' : (h : ℂ) + (K : ℂ) - (L : ℂ) ≠ 0 := by intro e; apply h5; linear_combination e
  have hqy_fac : (sin2Qy K L h : ℂ) =
      8 * (((K : ℂ) + (L : ℂ)) * ((K : ℂ) - (L : ℂ))) *
        (((K : ℂ) - (L : ℂ) + (h : ℂ)) * ((K : ℂ) - (L : ℂ) - (h : ℂ))) *
        (((K : ℂ) + (L : ℂ) + (h : ℂ)) * ((K : ℂ) + (L : ℂ) - (h : ℂ))) := by
    unfold sin2Qy; push_cast; ring
  rw [hqy_fac]
  unfold sin2Mset sin2Coeff sin2Py
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    sum_muSet, beatNoteShaped_eq, hh, hne0, hne1, hne2, or_self, or_true, true_or,
    not_false_eq_true, ↓reduceIte, mul_one]
  norm_num [Complex.normSq_apply]
  have hd1 : (-(h : ℂ) + (K : ℂ) + -(L : ℂ)) = (K : ℂ) - (L : ℂ) - (h : ℂ) := by ring
  have hd2 : (-(h : ℂ) + (K : ℂ) + (L : ℂ)) = (K : ℂ) + (L : ℂ) - (h : ℂ) := by ring
  have hd3 : ((K : ℂ) + -(L : ℂ)) = (K : ℂ) - (L : ℂ) := by ring
  have hd4 : ((h : ℂ) + (K : ℂ) + -(L : ℂ)) = (K : ℂ) - (L : ℂ) + (h : ℂ) := by ring
  have hd5 : ((h : ℂ) + (K : ℂ) + (L : ℂ)) = (K : ℂ) + (L : ℂ) + (h : ℂ) := by ring
  rw [hd1, hd2, hd3, hd4, hd5]
  field_simp [h1, h2, h3, h4, h5, h6, h3', h4', h5', h6']
  ring

private lemma sin2_inv_sq_sum_two {K L h : ℤ} (hh : h ≠ 0)
    (h1 : 2 * (K : ℂ) + (L : ℂ) ≠ 0) (h2 : 2 * (K : ℂ) - (L : ℂ) ≠ 0)
    (h3 : 2 * (K : ℂ) + (L : ℂ) + (h : ℂ) ≠ 0) (h4 : 2 * (K : ℂ) + (L : ℂ) - (h : ℂ) ≠ 0)
    (h5 : 2 * (K : ℂ) - (L : ℂ) + (h : ℂ) ≠ 0) (h6 : 2 * (K : ℂ) - (L : ℂ) - (h : ℂ) ≠ 0) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M 2 μ : ℤ) : ℂ)) =
    4 * (K : ℂ) * (sin2Px K L h : ℂ) / (sin2Qx K L h : ℂ) := by
  have hne0 : (0 : ℤ) ≠ h := hh.symm
  have hne1 : -h ≠ 0 := by omega
  have hne2 : -h ≠ h := by omega
  have h1' : (K : ℂ) * 2 + (L : ℂ) ≠ 0 := by intro e; apply h1; linear_combination e
  have h2' : (K : ℂ) * 2 - (L : ℂ) ≠ 0 := by intro e; apply h2; linear_combination e
  have h3' : (K : ℂ) * 2 + (L : ℂ) + (h : ℂ) ≠ 0 := by intro e; apply h3; linear_combination e
  have h4' : (K : ℂ) * 2 + (L : ℂ) - (h : ℂ) ≠ 0 := by intro e; apply h4; linear_combination e
  have h5' : (K : ℂ) * 2 - (L : ℂ) + (h : ℂ) ≠ 0 := by intro e; apply h5; linear_combination e
  have h6' : (K : ℂ) * 2 - (L : ℂ) - (h : ℂ) ≠ 0 := by intro e; apply h6; linear_combination e
  have hqx_fac : (sin2Qx K L h : ℂ) =
      8 * ((2 * (K : ℂ) + (L : ℂ)) * (2 * (K : ℂ) - (L : ℂ))) *
        ((2 * (K : ℂ) - (L : ℂ) + (h : ℂ)) * (2 * (K : ℂ) - (L : ℂ) - (h : ℂ))) *
        ((2 * (K : ℂ) + (L : ℂ) + (h : ℂ)) * (2 * (K : ℂ) + (L : ℂ) - (h : ℂ))) := by
    unfold sin2Qx; push_cast; ring
  rw [hqx_fac]
  unfold sin2Mset sin2Coeff sin2Px
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    sum_muSet, beatNoteShaped_eq, hh, hne0, hne1, hne2, or_self, or_true, true_or,
    not_false_eq_true, ↓reduceIte]
  norm_num [Complex.normSq_apply]
  have hd1 : (-(h : ℂ) + (K : ℂ) * 2 + -(L : ℂ)) = 2 * (K : ℂ) - (L : ℂ) - (h : ℂ) := by ring
  have hd2 : (-(h : ℂ) + (K : ℂ) * 2 + (L : ℂ)) = 2 * (K : ℂ) + (L : ℂ) - (h : ℂ) := by ring
  have hd3 : ((K : ℂ) * 2 + -(L : ℂ)) = 2 * (K : ℂ) - (L : ℂ) := by ring
  have hd3p : ((K : ℂ) * 2 + (L : ℂ)) = 2 * (K : ℂ) + (L : ℂ) := by ring
  have hd4 : ((h : ℂ) + (K : ℂ) * 2 + -(L : ℂ)) = 2 * (K : ℂ) - (L : ℂ) + (h : ℂ) := by ring
  have hd5 : ((h : ℂ) + (K : ℂ) * 2 + (L : ℂ)) = 2 * (K : ℂ) + (L : ℂ) + (h : ℂ) := by ring
  rw [hd1, hd2, hd3, hd3p, hd4, hd5]
  field_simp [h1, h2, h3, h4, h5, h6, h1', h2', h3', h4', h5', h6']
  ring

private lemma sin2_inv_lin_sum_one {K L h : ℤ} (hh : h ≠ 0)
    (h1 : (K : ℂ) + (L : ℂ) ≠ 0) (h2 : (K : ℂ) - (L : ℂ) ≠ 0)
    (h3 : (K : ℂ) + (L : ℂ) + (h : ℂ) ≠ 0) (h4 : (K : ℂ) + (L : ℂ) - (h : ℂ) ≠ 0)
    (h5 : (K : ℂ) - (L : ℂ) + (h : ℂ) ≠ 0) (h6 : (K : ℂ) - (L : ℂ) - (h : ℂ) ≠ 0) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      sin2Coeff h M / ((beatNoteShaped K L M 1 μ : ℤ) : ℂ)) =
    -(h : ℂ) ^ 2 * (K : ℂ) * ((K : ℂ) ^ 2 + 3 * (L : ℂ) ^ 2 - (h : ℂ) ^ 2) /
      (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * (((K : ℂ) - (L : ℂ)) ^ 2 - (h : ℂ) ^ 2) *
        (((K : ℂ) + (L : ℂ)) ^ 2 - (h : ℂ) ^ 2)) := by
  have hne0 : (0 : ℤ) ≠ h := hh.symm
  have hne1 : -h ≠ 0 := by omega
  have hne2 : -h ≠ h := by omega
  have hden_fac :
      ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * (((K : ℂ) - (L : ℂ)) ^ 2 - (h : ℂ) ^ 2) *
        (((K : ℂ) + (L : ℂ)) ^ 2 - (h : ℂ) ^ 2) =
      (((K : ℂ) + (L : ℂ)) * ((K : ℂ) - (L : ℂ))) *
        (((K : ℂ) - (L : ℂ) + (h : ℂ)) * ((K : ℂ) - (L : ℂ) - (h : ℂ))) *
        (((K : ℂ) + (L : ℂ) + (h : ℂ)) * ((K : ℂ) + (L : ℂ) - (h : ℂ))) := by ring
  rw [hden_fac]
  unfold sin2Mset sin2Coeff
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    sum_muSet, beatNoteShaped_eq, hh, hne0, hne1, hne2, or_self, or_true, true_or,
    not_false_eq_true, ↓reduceIte, mul_one]
  push_cast
  have hd1 : (-(h : ℂ) + (K : ℂ) + (L : ℂ) * -1) = (K : ℂ) - (L : ℂ) - (h : ℂ) := by ring
  have hd2 : (-(h : ℂ) + (K : ℂ) + (L : ℂ)) = (K : ℂ) + (L : ℂ) - (h : ℂ) := by ring
  have hd3 : ((K : ℂ) + (L : ℂ) * -1) = (K : ℂ) - (L : ℂ) := by ring
  have hd4 : ((h : ℂ) + (K : ℂ) + (L : ℂ) * -1) = (K : ℂ) - (L : ℂ) + (h : ℂ) := by ring
  have hd5 : ((h : ℂ) + (K : ℂ) + (L : ℂ)) = (K : ℂ) + (L : ℂ) + (h : ℂ) := by ring
  simp only [zero_add]
  rw [hd1, hd2, hd3, hd4, hd5]
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

private lemma sin2_inv_sq_sum_zero {K L h : ℤ} (hh : h ≠ 0)
    (h1 : (L : ℂ) ≠ 0) (h2 : (L : ℂ) + (h : ℂ) ≠ 0) (h3 : (L : ℂ) - (h : ℂ) ≠ 0) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M 0 μ : ℤ) : ℂ)) = 0 := by
  have hne0 : (0 : ℤ) ≠ h := hh.symm
  have hne1 : -h ≠ 0 := by omega
  have hne2 : -h ≠ h := by omega
  unfold sin2Mset sin2Coeff
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    sum_muSet, beatNoteShaped_eq, hh, hne0, hne1, hne2, or_self, or_true, true_or,
    not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
  norm_num [Complex.normSq_apply]
  have hd1 : (-(h : ℂ) + -(L : ℂ)) = -((L : ℂ) + (h : ℂ)) := by ring
  have hd2 : (-(h : ℂ) + (L : ℂ)) = (L : ℂ) - (h : ℂ) := by ring
  have hd4 : ((h : ℂ) + -(L : ℂ)) = -((L : ℂ) - (h : ℂ)) := by ring
  have hd5 : ((h : ℂ) + (L : ℂ)) = (L : ℂ) + (h : ℂ) := by ring
  rw [hd1, hd2, hd4, hd5]
  field_simp [h1, h2, h3]
  ring

private lemma sin2_inv_lin_sum_zero {K L h : ℤ} (hh : h ≠ 0)
    (h1 : (L : ℂ) ≠ 0) (h2 : (L : ℂ) + (h : ℂ) ≠ 0) (h3 : (L : ℂ) - (h : ℂ) ≠ 0) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      sin2Coeff h M / ((beatNoteShaped K L M 0 μ : ℤ) : ℂ)) = 0 := by
  have hne0 : (0 : ℤ) ≠ h := hh.symm
  have hne1 : -h ≠ 0 := by omega
  have hne2 : -h ≠ h := by omega
  unfold sin2Mset sin2Coeff
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    sum_muSet, beatNoteShaped_eq, hh, hne0, hne1, hne2, or_self, or_true, true_or,
    not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
  push_cast
  have hd1 : (-(h : ℂ) + (L : ℂ) * -1) = -((L : ℂ) + (h : ℂ)) := by ring
  have hd2 : (-(h : ℂ) + (L : ℂ)) = (L : ℂ) - (h : ℂ) := by ring
  have hd4 : ((h : ℂ) + (L : ℂ) * -1) = -((L : ℂ) - (h : ℂ)) := by ring
  have hd3 : (L : ℂ) * -1 = -(L : ℂ) := by ring
  have hd5 : ((h : ℂ) + (L : ℂ)) = (L : ℂ) + (h : ℂ) := by ring
  simp only [mul_one, zero_add]
  rw [hd1, hd2, hd4, hd3, hd5]
  field_simp [h1, h2, h3]
  ring

private lemma sin2Mset_neg_mem {h M : ℤ} (hM : M ∈ sin2Mset h) : -M ∈ sin2Mset h := by
  simp only [sin2Mset, Finset.mem_insert, Finset.mem_singleton] at hM ⊢
  rcases hM with rfl | rfl | rfl <;> omega

private lemma sin2_inv_sq_sum_neg {K L h : ℤ} (m : ℤ) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M (-m) μ : ℤ) : ℂ)) =
    -(∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) := by
  have hsym : ∀ M : ℤ, Complex.normSq (sin2Coeff h (-M)) = Complex.normSq (sin2Coeff h M) := by
    intro M; unfold sin2Coeff
    by_cases hM : M = 0
    · subst hM; simp
    · have hM' : -M ≠ 0 := by omega
      have hor : (-M = h ∨ -M = -h) ↔ (M = h ∨ M = -h) := by omega
      simp only [hM, hM', hor, ↓reduceIte]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun M ↦ ⟨fun hM ↦ sin2Mset_neg_mem hM, fun hM ↦ by simpa using sin2Mset_neg_mem hM⟩) ?_
  intro M _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun μ ↦ by simp only [mem_muSet, Equiv.neg_apply]; omega)
    ?_
  intro μ _
  have hbn : beatNoteShaped K L M (-m) μ = -beatNoteShaped K L (-M) m (-μ) := by
    rw [beatNoteShaped_eq, beatNoteShaped_eq]; ring
  simp only [Equiv.neg_apply, hsym M, hbn, Int.cast_neg, div_neg]

private lemma sin2_inv_lin_sum_neg {K L h : ℤ} (m : ℤ) :
    (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      sin2Coeff h M / ((beatNoteShaped K L M (-m) μ : ℤ) : ℂ)) =
    -(∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      sin2Coeff h M / ((beatNoteShaped K L M m μ : ℤ) : ℂ)) := by
  have hsym : ∀ M : ℤ, sin2Coeff h (-M) = sin2Coeff h M := by
    intro M; unfold sin2Coeff
    by_cases hM : M = 0
    · subst hM; simp
    · have hM' : -M ≠ 0 := by omega
      have hor : (-M = h ∨ -M = -h) ↔ (M = h ∨ M = -h) := by omega
      simp only [hM, hM', hor, ↓reduceIte]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun M ↦ ⟨fun hM ↦ sin2Mset_neg_mem hM, fun hM ↦ by simpa using sin2Mset_neg_mem hM⟩) ?_
  intro M _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.neg ℤ)
    (fun μ ↦ by simp only [mem_muSet, Equiv.neg_apply]; omega)
    ?_
  intro μ _
  have hbn : beatNoteShaped K L M (-m) μ = -beatNoteShaped K L (-M) m (-μ) := by
    rw [beatNoteShaped_eq, beatNoteShaped_eq]; ring
  simp only [Equiv.neg_apply, hsym M, hbn, Int.cast_neg, div_neg]

private lemma sin2Coeff_neg (h M : ℤ) : sin2Coeff h (-M) = star (sin2Coeff h M) := by
  unfold sin2Coeff
  by_cases hM : M = 0
  · subst hM; simp
  · have hM' : -M ≠ 0 := by omega
    have hor : (-M = h ∨ -M = -h) ↔ (M = h ∨ M = -h) := by omega
    simp only [hM, hM', hor, ↓reduceIte]
    split_ifs <;> simp

private lemma magnusZ2Coeff_sin2_factor {mset : Finset ℤ} {K L h : ℤ} {Ω T : ℝ} (r : ℕ)
    (hT : T ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ mset, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ m₁ ∈ mset, ∀ m₂ ∈ mset,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) :
    magnusZ2Coeff (sin2Mset h) mset (sin2Coeff h) K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ m₁ ∈ mset, ∑ m₂ ∈ mset,
        (if m₁ + m₂ = 0 then
          ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
            ∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
              (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M m₁ μ : ℤ) : ℂ)
        else 0) •
          ((spinJm m₁ * spinJm m₂) ⊗ₜ[ℂ] (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ (r - r₁))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hμ_symm : ∀ μ ∈ muSet, -μ ∈ muSet := by
    intro μ hμ; simp only [mem_muSet] at hμ ⊢; omega
  have hsum2 : ∀ m₁ ∈ mset, ∀ m₂ ∈ mset,
      (∑ M₁ ∈ sin2Mset h, ∑ M₂ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet,
        Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 2 *
          dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
          sin2Coeff h M₁ * sin2Coeff h M₂)) =
      if m₁ + m₂ = 0 then
        ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
          ∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
            (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M m₁ μ : ℤ) : ℂ)
      else 0 := by
    intro m₁ hm₁ m₂ hm₂
    have hinner : ∀ M₁ ∈ sin2Mset h, ∀ μ₁ ∈ muSet,
        (∑ M₂ ∈ sin2Mset h, ∑ μ₂ ∈ muSet,
          Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 2 *
            dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
            sin2Coeff h M₁ * sin2Coeff h M₂)) =
        if m₁ + m₂ = 0 then
          ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
            ((Complex.normSq (sin2Coeff h M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))
        else 0 := by
      intro M₁ hM₁ μ₁ hμ₁
      have hterm : ∀ M₂ ∈ sin2Mset h, ∀ μ₂ ∈ muSet,
          Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 2 *
            dysonIntegral T [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂] *
            sin2Coeff h M₁ * sin2Coeff h M₂) =
          if M₂ = -M₁ ∧ μ₂ = -μ₁ ∧ m₁ + m₂ = 0 then
            ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
              ((Complex.normSq (sin2Coeff h M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))
          else 0 := by
        intro M₂ hM₂ μ₂ hμ₂
        rw [dysonIntegral_two_of_ne_zero hT (hN M₁ hM₁ m₁ hm₁ μ₁ hμ₁) (hN M₂ hM₂ m₂ hm₂ μ₂ hμ₂)]
        have hres' := hres M₁ hM₁ M₂ hM₂ m₁ hm₁ m₂ hm₂ μ₁ hμ₁ μ₂ hμ₂
        by_cases hc : M₂ = -M₁ ∧ μ₂ = -μ₁ ∧ m₁ + m₂ = 0
        · rcases hc with ⟨rfl, rfl, hm12⟩
          have hm2 : m₂ = -m₁ := by omega
          subst hm2
          have h0 : beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L (-M₁) (-m₁) (-μ₁) = 0 :=
            hres'.mpr ⟨by omega, by omega, by omega⟩
          simp only [h0, hm12, and_self, ↓reduceIte]
          have hneg : beatNoteShaped K L (-M₁) (-m₁) (-μ₁) = -beatNoteShaped K L M₁ m₁ μ₁ :=
            beatNoteShaped_neg K L M₁ m₁ μ₁
          have hN1 : ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ) ≠ 0 :=
            Int.cast_ne_zero.mpr (hN M₁ hM₁ m₁ hm₁ μ₁ hμ₁)
          have hns : sin2Coeff h M₁ * star (sin2Coeff h M₁) =
              (Complex.normSq (sin2Coeff h M₁) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hneg, Int.cast_neg, sin2Coeff_neg h M₁, mul_assoc _ (sin2Coeff h M₁), hns,
            gateFreq_eq]
          field_simp [hpi, hTc, hN1]
          ring_nf
          simp
        · have h0 : beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ ≠ 0 := by
            intro heq; have ⟨a, b, c⟩ := hres'.mp heq; exact hc ⟨by omega, by omega, b⟩
          simp only [hc, h0, ↓reduceIte, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl fun M₂ hM₂ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦ hterm M₂ hM₂ μ₂ hμ₂]
      rw [Finset.sum_eq_single (-M₁)]
      · rw [Finset.sum_eq_single (-μ₁)]
        · simp
        · intro μ₂ _ hne; simp [hne]
        · intro hnot; exact (hnot (hμ_symm μ₁ hμ₁)).elim
      · intro M₂ _ hne; exact Finset.sum_eq_zero fun μ₂ _ ↦ by simp [hne]
      · intro hnot; exact (hnot (sin2Mset_neg_mem hM₁)).elim
    calc
      ∑ M₁ ∈ sin2Mset h, ∑ M₂ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, _
        = ∑ M₁ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ M₂ ∈ sin2Mset h, ∑ μ₂ ∈ muSet, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ M₁ ∈ sin2Mset h, ∑ μ₁ ∈ muSet,
            if m₁ + m₂ = 0 then
              ((Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) *
                ((Complex.normSq (sin2Coeff h M₁) : ℂ) / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ))
            else 0 :=
            Finset.sum_congr rfl fun M₁ hM₁ ↦ Finset.sum_congr rfl fun μ₁ hμ₁ ↦
              hinner M₁ hM₁ μ₁ hμ₁
      _ = _ := by
          split_ifs
          · simp_rw [← Finset.mul_sum]
          · simp
  rw [magnusZ2Coeff_eq_I_smul, dysonP2Coeff_factor_int, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  rw [smul_smul, ← hsum2 m₁ hm₁ m₂ hm₂]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sin2_denoms_m1 {K L h : ℤ}
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0) :
    ((L : ℂ) ≠ 0 ∧ (L : ℂ) + (h : ℂ) ≠ 0 ∧ (L : ℂ) - (h : ℂ) ≠ 0) ∧
    ((K : ℂ) + (L : ℂ) ≠ 0 ∧ (K : ℂ) - (L : ℂ) ≠ 0 ∧
     (K : ℂ) + (L : ℂ) + (h : ℂ) ≠ 0 ∧ (K : ℂ) + (L : ℂ) - (h : ℂ) ≠ 0 ∧
     (K : ℂ) - (L : ℂ) + (h : ℂ) ≠ 0 ∧ (K : ℂ) - (L : ℂ) - (h : ℂ) ≠ 0) := by
  have hm0 : (0 : ℤ) ∈ sidebandSet 1 := by decide
  have hm1 : (1 : ℤ) ∈ sidebandSet 1 := by decide
  have hM0 : (0 : ℤ) ∈ sin2Mset h := by simp [sin2Mset]
  have hMp : h ∈ sin2Mset h := by simp [sin2Mset]
  have hMn : -h ∈ sin2Mset h := by simp [sin2Mset]
  have hu1 : (1 : ℤ) ∈ muSet := by decide
  have hum : (-1 : ℤ) ∈ muSet := by decide
  have hnz : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet,
      (M : ℂ) + (m : ℂ) * (K : ℂ) + (μ : ℂ) * (L : ℂ) ≠ 0 := by
    intro M hM m hm μ hμ
    have h0 := hN M hM m hm μ hμ
    rw [beatNoteShaped_eq] at h0
    have h0' : M + m * K + μ * L ≠ 0 := by intro e; apply h0; linarith
    exact_mod_cast h0'
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using hnz 0 hM0 0 hm0 1 hu1
  · have := hnz h hMp 0 hm0 1 hu1; intro e; apply this; linear_combination e
  · have := hnz (-h) hMn 0 hm0 1 hu1; intro e; apply this; push_cast; linear_combination e
  · simpa using hnz 0 hM0 1 hm1 1 hu1
  · have := hnz 0 hM0 1 hm1 (-1) hum; intro e; apply this; push_cast; linear_combination e
  · have := hnz h hMp 1 hm1 1 hu1; intro e; apply this; linear_combination e
  · have := hnz (-h) hMn 1 hm1 1 hu1; intro e; apply this; push_cast; linear_combination e
  · have := hnz h hMp 1 hm1 (-1) hum; intro e; apply this; push_cast; linear_combination e
  · have := hnz (-h) hMn 1 hm1 (-1) hum; intro e; apply this; push_cast; linear_combination e

/-- **Exact `sin^2(h π t / T)` second-order Magnus gate term (`main.tex:689`, repaired overall `-`
sign, unifying `h = 1` and Appendix D's `h = 2`)**:
`Z_2^{[2]}(sin^2(h π t / T), |m| ≤ 1) = - (K Ω^2 T^2 / π) (p_y(h) / q_y(h)) J_y^2 ⊗ 1`. -/
theorem magnusZ2_sin2_gate {K L h : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hh : h ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) :
    magnusZ2Coeff (sin2Mset h) (sidebandSet 1) (sin2Coeff h) K L Ω T 2 =
      (-((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
        ((sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)))) •
        ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
  obtain ⟨⟨hL, hLh1, hLh2⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := sin2_denoms_m1 hN
  have hS0 := sin2_inv_sq_sum_zero (K := K) hh hL hLh1 hLh2
  have hS1 := sin2_inv_sq_sum_one hh h1 h2 h3 h4 h5 h6
  have hSn1 : (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M (-1) μ : ℤ) : ℂ)) =
      -(2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)) := by
    rw [sin2_inv_sq_sum_neg 1, hS1]
  have hs1 : sidebandSet 1 = {-1, 0, 1} := by decide
  have hr2 : Finset.range 3 = {0, 1, 2} := by decide
  rw [magnusZ2Coeff_sin2_factor 2 hT hN hres, hs1, hr2]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-1 : ℤ) ≠ 0 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide]
  simp only [hS0, hS1, hSn1, sidebandCoeff_one_zero, sidebandCoeff_neg_one_zero,
    sidebandCoeff_one_two, sidebandCoeff_neg_one_two, sidebandCoeff_zero_one]
  have hsm_neg1 : spinJm (-1) * spinJm 1 = -(spinJy ^ 2) := by
    simpa using spinJm_mul_neg (-1)
  norm_num [spinJm_mul_neg, hsm_neg1, TensorProduct.neg_tmul]
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
    ((sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ))
  have hc : (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) *
      (2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)) = C := by
    dsimp only [C]; ring
  rw [hc]
  calc
    C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 1)))
      = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ]
          (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
            sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) := by
        rw [TensorProduct.tmul_sub, smul_sub, neg_smul, neg_smul]; abel
    _ = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
        rw [sideband_m1_order2_comm]
    _ = -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace))) := neg_smul C _

/-- **Exact `sin^2(h π t / T)` order-`η^4` first-sideband Magnus term (`main.tex:689`, repaired
sign)**:
`Z_2^{[4]}(sin^2(h π t / T), |m| ≤ 1) =
  + (K Ω^2 T^2 / π) (p_y(h) / q_y(h)) J_y^2 ⊗ (2 a† a + 1)`. -/
theorem magnusZ2_sin2_m1 {K L h : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hh : h ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) :
    magnusZ2Coeff (sin2Mset h) (sidebandSet 1) (sin2Coeff h) K L Ω T 4 =
      ((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
        ((sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ))) •
        ((spinJy ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
  obtain ⟨⟨hL, hLh1, hLh2⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := sin2_denoms_m1 hN
  have hS0 := sin2_inv_sq_sum_zero (K := K) hh hL hLh1 hLh2
  have hS1 := sin2_inv_sq_sum_one hh h1 h2 h3 h4 h5 h6
  have hSn1 : (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M (-1) μ : ℤ) : ℂ)) =
      -(2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)) := by
    rw [sin2_inv_sq_sum_neg 1, hS1]
  have hs1 : sidebandSet 1 = {-1, 0, 1} := by decide
  have hr4 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  rw [magnusZ2Coeff_sin2_factor 4 hT hN hres, hs1, hr4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-1 : ℤ) ≠ 0 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide]
  simp only [hS0, hS1, hSn1, sidebandCoeff_one_zero, sidebandCoeff_neg_one_zero,
    sidebandCoeff_one_two, sidebandCoeff_neg_one_two,
    sidebandCoeff_eq_zero_of_odd_diff (m := 1) (r := 4) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := -1) (r := 4) (by decide)]
  have hsm_neg1 : spinJm (-1) * spinJm 1 = -(spinJy ^ 2) := by
    simpa using spinJm_mul_neg (-1)
  norm_num [spinJm_mul_neg, hsm_neg1, TensorProduct.neg_tmul]
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
    ((sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ))
  have hc : (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) *
      (2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)) = C := by
    dsimp only [C]; ring
  rw [hc]
  calc
    C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 3)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 3))) +
        (C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-1) 3 * sidebandCoeff 1 1)) +
        -(C • ((spinJy ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 1 3 * sidebandCoeff (-1) 1))))
      = (-C) • ((spinJy ^ 2) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 1 * sidebandCoeff (-1) 3 + sidebandCoeff 1 3 * sidebandCoeff (-1) 1) -
           (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 +
             sidebandCoeff (-1) 3 * sidebandCoeff 1 1))) := by
        simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, smul_sub, smul_add, neg_smul]
        abel
    _ = C • ((spinJy ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
        rw [sideband_m1_order4_comm, TensorProduct.tmul_neg, smul_neg, neg_smul, neg_neg]

/-- **Exact `sin^2(h π t / T)` order-`η^4` second-sideband Magnus term (`main.tex:689, 895–896`,
repaired sign and repaired `q_x`)**:
`Z_2^{[4]}(sin^2(h π t / T), |m| = 2) =
  - (K Ω^2 T^2 / π) (p_x(h) / q_x(h)) J_x^2 ⊗ (2 a† a + 1)`. -/
theorem magnusZ2_sin2_m2 {K L h : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hh : h ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ ({-2, 2} : Finset ℤ), ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h,
      ∀ m₁ ∈ ({-2, 2} : Finset ℤ), ∀ m₂ ∈ ({-2, 2} : Finset ℤ),
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) :
    magnusZ2Coeff (sin2Mset h) ({-2, 2} : Finset ℤ) (sin2Coeff h) K L Ω T 4 =
      (-((K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
        ((sin2Px K L h : ℂ) / (sin2Qx K L h : ℂ)))) •
        ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
  have hm2 : (2 : ℤ) ∈ ({-2, 2} : Finset ℤ) := by decide
  have hM0 : (0 : ℤ) ∈ sin2Mset h := by simp [sin2Mset]
  have hMp : h ∈ sin2Mset h := by simp [sin2Mset]
  have hMn : -h ∈ sin2Mset h := by simp [sin2Mset]
  have hu1 : (1 : ℤ) ∈ muSet := by decide
  have hum : (-1 : ℤ) ∈ muSet := by decide
  have hnz : ∀ M ∈ sin2Mset h, ∀ μ ∈ muSet,
      (M : ℂ) + 2 * (K : ℂ) + (μ : ℂ) * (L : ℂ) ≠ 0 := by
    intro M hM μ hμ
    have h0 := hN M hM 2 hm2 μ hμ
    rw [beatNoteShaped_eq] at h0
    have h0' : M + 2 * K + μ * L ≠ 0 := by intro e; apply h0; linarith
    exact_mod_cast h0'
  have h1 : 2 * (K : ℂ) + (L : ℂ) ≠ 0 := by simpa using hnz 0 hM0 1 hu1
  have h2 : 2 * (K : ℂ) - (L : ℂ) ≠ 0 := by
    have := hnz 0 hM0 (-1) hum; intro e; apply this; push_cast; linear_combination e
  have h3 : 2 * (K : ℂ) + (L : ℂ) + (h : ℂ) ≠ 0 := by
    have := hnz h hMp 1 hu1; intro e; apply this; linear_combination e
  have h4 : 2 * (K : ℂ) + (L : ℂ) - (h : ℂ) ≠ 0 := by
    have := hnz (-h) hMn 1 hu1; intro e; apply this; push_cast; linear_combination e
  have h5 : 2 * (K : ℂ) - (L : ℂ) + (h : ℂ) ≠ 0 := by
    have := hnz h hMp (-1) hum; intro e; apply this; push_cast; linear_combination e
  have h6 : 2 * (K : ℂ) - (L : ℂ) - (h : ℂ) ≠ 0 := by
    have := hnz (-h) hMn (-1) hum; intro e; apply this; push_cast; linear_combination e
  have hS2 := sin2_inv_sq_sum_two hh h1 h2 h3 h4 h5 h6
  have hSn2 : (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M (-2) μ : ℤ) : ℂ)) =
      -(4 * (K : ℂ) * (sin2Px K L h : ℂ) / (sin2Qx K L h : ℂ)) := by
    rw [sin2_inv_sq_sum_neg 2, hS2]
  have hr4 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  rw [magnusZ2Coeff_sin2_factor 4 hT hN hres, hr4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, show (-2 : ℤ) ≠ 2 by decide]
  simp only [hS2, hSn2,
    sidebandCoeff_eq_zero_of_lt_natAbs (m := 2) (r := 0) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := 2) (r := 1) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := -2) (r := 0) (by decide),
    sidebandCoeff_eq_zero_of_lt_natAbs (m := -2) (r := 1) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := 2) (r := 3) (by decide),
    sidebandCoeff_eq_zero_of_odd_diff (m := -2) (r := 3) (by decide)]
  have hsm_neg2 : spinJm (-2) * spinJm 2 = spinJx ^ 2 := by
    simpa using spinJm_mul_neg (-2)
  norm_num [spinJm_mul_neg, hsm_neg2]
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (Real.pi : ℂ) *
    ((sin2Px K L h : ℂ) / (sin2Qx K L h : ℂ))
  have hc : (Ω : ℂ) ^ 2 * (T : ℂ) ^ 2 / (2 * (Real.pi : ℂ)) *
      (4 * (K : ℂ) * (sin2Px K L h : ℂ) / (sin2Qx K L h : ℂ)) = 2 * C := by
    dsimp only [C]; ring
  rw [hc]
  calc
    -((2 * C) • ((spinJx ^ 2) ⊗ₜ[ℂ] (sidebandCoeff (-2) 2 * sidebandCoeff 2 2))) +
        (2 * C) • ((spinJx ^ 2) ⊗ₜ[ℂ] (sidebandCoeff 2 2 * sidebandCoeff (-2) 2))
      = (2 * C) • ((spinJx ^ 2) ⊗ₜ[ℂ]
          (sidebandCoeff 2 2 * sidebandCoeff (-2) 2 -
            sidebandCoeff (-2) 2 * sidebandCoeff 2 2)) := by
        rw [TensorProduct.tmul_sub, smul_sub]; abel
    _ = (-C) • ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1)) := by
        rw [sideband_m2_order4_comm, TensorProduct.tmul_smul, smul_smul]
        congr 1; ring
    _ = -(C • ((spinJx ^ 2) ⊗ₜ[ℂ] ((2 : ℂ) • fockNumber + 1))) := neg_smul C _

private def sin2IntSum3 (K L h : ℤ) (T : ℝ) (m₁ m₂ m₃ : ℤ) : ℂ :=
  ∑ M₁ ∈ sin2Mset h, ∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h,
    ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
      sin2Coeff h M₁ * sin2Coeff h M₂ * sin2Coeff h M₃ *
        dysonIntegral T
          [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
            beatNoteShaped K L M₃ m₃ μ₃]

private lemma sin2IntSum3_eval {K L h : ℤ} {T : ℝ} (hT : T ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres2 : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0)
    (hres3 : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ M₃ ∈ sin2Mset h,
      ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1, ∀ m₃ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ +
          beatNoteShaped K L M₃ m₃ μ₃ ≠ 0)
    {m₁ m₂ m₃ : ℤ} (hm₁ : m₁ ∈ sidebandSet 1) (hm₂ : m₂ ∈ sidebandSet 1)
    (hm₃ : m₃ ∈ sidebandSet 1) :
    sin2IntSum3 K L h T m₁ m₂ m₃ =
      ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((if m₁ + m₂ = 0 then
            (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
              (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M m₂ μ : ℤ) : ℂ)) *
            (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
              sin2Coeff h M / ((beatNoteShaped K L M m₃ μ : ℤ) : ℂ))
          else 0) -
         (if m₂ + m₃ = 0 then
            (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
              sin2Coeff h M / ((beatNoteShaped K L M m₁ μ : ℤ) : ℂ)) *
            (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
              (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M m₃ μ : ℤ) : ℂ))
          else 0)) := by
  have hμ_symm : ∀ μ ∈ muSet, -μ ∈ muSet := by
    intro μ hμ; simp only [mem_muSet] at hμ ⊢; omega
  have hns : ∀ M : ℤ, sin2Coeff h (-M) * sin2Coeff h M = (Complex.normSq (sin2Coeff h M) : ℂ) := by
    intro M; rw [sin2Coeff_neg, mul_comm, Complex.star_def, Complex.mul_conj]
  have hrew : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ M₃ ∈ sin2Mset h,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet,
        sin2Coeff h M₁ * sin2Coeff h M₂ * sin2Coeff h M₃ *
          dysonIntegral T
            [beatNoteShaped K L M₁ m₁ μ₁, beatNoteShaped K L M₂ m₂ μ₂,
              beatNoteShaped K L M₃ m₃ μ₃] =
        ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
          ((if M₁ = -M₂ ∧ μ₁ = -μ₂ ∧ m₁ + m₂ = 0 then
              ((Complex.normSq (sin2Coeff h M₂) : ℂ) / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ)) *
                (sin2Coeff h M₃ / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0) -
           (if M₂ = -M₃ ∧ μ₂ = -μ₃ ∧ m₂ + m₃ = 0 then
              (sin2Coeff h M₁ / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)) *
                ((Complex.normSq (sin2Coeff h M₃) : ℂ) / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0)) := by
    intro M₁ hM₁ M₂ hM₂ M₃ hM₃ μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃
    rw [dysonIntegral_three hT (hN M₁ hM₁ m₁ hm₁ μ₁ hμ₁) (hN M₂ hM₂ m₂ hm₂ μ₂ hμ₂)
      (hN M₃ hM₃ m₃ hm₃ μ₃ hμ₃)]
    have h123 := hres3 M₁ hM₁ M₂ hM₂ M₃ hM₃ m₁ hm₁ m₂ hm₂ m₃ hm₃ μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃
    have h12 := hres2 M₁ hM₁ M₂ hM₂ m₁ hm₁ m₂ hm₂ μ₁ hμ₁ μ₂ hμ₂
    have h23 := hres2 M₂ hM₂ M₃ hM₃ m₂ hm₂ m₃ hm₃ μ₂ hμ₂ μ₃ hμ₃
    have h12' : beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
        M₁ = -M₂ ∧ μ₁ = -μ₂ ∧ m₁ + m₂ = 0 := by rw [h12]; omega
    have h23' : beatNoteShaped K L M₂ m₂ μ₂ + beatNoteShaped K L M₃ m₃ μ₃ = 0 ↔
        M₂ = -M₃ ∧ μ₂ = -μ₃ ∧ m₂ + m₃ = 0 := by rw [h23]; omega
    simp only [h123, h12', h23', ↓reduceIte, add_zero]
    split_ifs with c12 c23 c23
    · rcases c12 with ⟨rfl, rfl, _⟩; rcases c23 with ⟨rfl, rfl, _⟩
      have h1 := hns (-M₃); have h2 := hns M₃
      have hsub1 : sin2Coeff h (-(-M₃)) * sin2Coeff h (-M₃) * sin2Coeff h M₃ =
          (Complex.normSq (sin2Coeff h (-M₃)) : ℂ) * sin2Coeff h M₃ := by rw [h1]
      have hsub2 : sin2Coeff h (-(-M₃)) * (sin2Coeff h (-M₃) * sin2Coeff h M₃) =
          sin2Coeff h (-(-M₃)) * (Complex.normSq (sin2Coeff h M₃) : ℂ) := by rw [h2]
      calc
        sin2Coeff h (-(-M₃)) * sin2Coeff h (-M₃) * sin2Coeff h M₃ *
            ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)) *
              (1 / ((beatNoteShaped K L (-M₃) m₂ (-μ₃) : ℤ) : ℂ) -
               1 / ((beatNoteShaped K L (-(-M₃)) m₁ (-(-μ₃)) : ℤ) : ℂ)))
          = ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
              (sin2Coeff h (-(-M₃)) * sin2Coeff h (-M₃) * sin2Coeff h M₃ /
                  (((beatNoteShaped K L (-M₃) m₂ (-μ₃) : ℤ) : ℂ) *
                    ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)) -
                sin2Coeff h (-(-M₃)) * (sin2Coeff h (-M₃) * sin2Coeff h M₃) /
                  (((beatNoteShaped K L (-(-M₃)) m₁ (-(-μ₃)) : ℤ) : ℂ) *
                    ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))) := by ring
        _ = _ := by rw [hsub1, hsub2]; ring
    · rcases c12 with ⟨rfl, rfl, _⟩
      have h1 := hns M₂
      calc
        sin2Coeff h (-M₂) * sin2Coeff h M₂ * sin2Coeff h M₃ *
            ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)) *
              (1 / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ) - 0))
          = ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
              ((sin2Coeff h (-M₂) * sin2Coeff h M₂) * sin2Coeff h M₃ /
                (((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ) *
                  ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))) := by ring
        _ = _ := by rw [h1]; ring
    · rcases c23 with ⟨rfl, rfl, _⟩
      have h2 := hns M₃
      calc
        sin2Coeff h M₁ * sin2Coeff h (-M₃) * sin2Coeff h M₃ *
            ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2 * ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)) *
              (0 - 1 / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)))
          = ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
              (-(sin2Coeff h M₁ * (sin2Coeff h (-M₃) * sin2Coeff h M₃) /
                (((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ) *
                  ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)))) := by ring
        _ = _ := by rw [h2]; ring
    · ring
  unfold sin2IntSum3
  rw [Finset.sum_congr rfl fun M₁ hM₁ ↦ Finset.sum_congr rfl fun M₂ hM₂ ↦
    Finset.sum_congr rfl fun M₃ hM₃ ↦ Finset.sum_congr rfl fun μ₁ hμ₁ ↦
    Finset.sum_congr rfl fun μ₂ hμ₂ ↦ Finset.sum_congr rfl fun μ₃ hμ₃ ↦
      hrew M₁ hM₁ M₂ hM₂ M₃ hM₃ μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · -- First 6-fold sum: collapse `M₁ = -M₂` and `μ₁ = -μ₂`.
    calc
      (∑ M₁ ∈ sin2Mset h, ∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h,
          ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            if M₁ = -M₂ ∧ μ₁ = -μ₂ ∧ m₁ + m₂ = 0 then
              ((Complex.normSq (sin2Coeff h M₂) : ℂ) / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ)) *
                (sin2Coeff h M₃ / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0)
        = ∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            ∑ M₁ ∈ sin2Mset h, ∑ μ₁ ∈ muSet,
              if M₁ = -M₂ ∧ μ₁ = -μ₂ ∧ m₁ + m₂ = 0 then
                ((Complex.normSq (sin2Coeff h M₂) : ℂ) / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ)) *
                  (sin2Coeff h M₃ / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          conv_lhs =>
            arg 2; ext M₁
            rw [Finset.sum_comm]
            arg 2; ext μ₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            if m₁ + m₂ = 0 then
              ((Complex.normSq (sin2Coeff h M₂) : ℂ) / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ)) *
                (sin2Coeff h M₃ / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0 := by
          refine Finset.sum_congr rfl fun M₂ hM₂ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun μ₂ hμ₂ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_eq_single (-M₂)]
          · rw [Finset.sum_eq_single (-μ₂)]
            · simp
            · intro μ₁ _ hne; simp [hne]
            · intro hnot; exact (hnot (hμ_symm μ₂ hμ₂)).elim
          · intro M₁ _ hne; exact Finset.sum_eq_zero fun μ₁ _ ↦ by simp [hne]
          · intro hnot; exact (hnot (sin2Mset_neg_mem hM₂)).elim
      _ = _ := by
          by_cases h12 : m₁ + m₂ = 0
          · simp only [h12, ↓reduceIte]
            calc
              (∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
                  ((Complex.normSq (sin2Coeff h M₂)
                    : ℂ) / ((beatNoteShaped K L M₂ m₂ μ₂ : ℤ) : ℂ)) *
                    (sin2Coeff h M₃ / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)))
                = ∑ M₂ ∈ sin2Mset h, ∑ μ₂ ∈ muSet, ∑ M₃ ∈ sin2Mset h, ∑ μ₃ ∈ muSet, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := by
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          · simp [h12]
  · -- Second 6-fold sum: collapse `M₂ = -M₃` and `μ₂ = -μ₃`.
    calc
      (∑ M₁ ∈ sin2Mset h, ∑ M₂ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h,
          ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            if M₂ = -M₃ ∧ μ₂ = -μ₃ ∧ m₂ + m₃ = 0 then
              (sin2Coeff h M₁ / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)) *
                ((Complex.normSq (sin2Coeff h M₃) : ℂ) / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0)
        = ∑ M₁ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ μ₃ ∈ muSet,
            ∑ M₂ ∈ sin2Mset h, ∑ μ₂ ∈ muSet,
              if M₂ = -M₃ ∧ μ₂ = -μ₃ ∧ m₂ + m₃ = 0 then
                (sin2Coeff h M₁ / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)) *
                  ((Complex.normSq (sin2Coeff h M₃) : ℂ) / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
              else 0 := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          conv_lhs => arg 2; ext M₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ M₁ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ μ₃ ∈ muSet,
            if m₂ + m₃ = 0 then
              (sin2Coeff h M₁ / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)) *
                ((Complex.normSq (sin2Coeff h M₃) : ℂ) / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ))
            else 0 := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun M₃ hM₃ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun μ₃ hμ₃ ↦ ?_
          rw [Finset.sum_eq_single (-M₃)]
          · rw [Finset.sum_eq_single (-μ₃)]
            · simp
            · intro μ₂ _ hne; simp [hne]
            · intro hnot; exact (hnot (hμ_symm μ₃ hμ₃)).elim
          · intro M₂ _ hne; exact Finset.sum_eq_zero fun μ₂ _ ↦ by simp [hne]
          · intro hnot; exact (hnot (sin2Mset_neg_mem hM₃)).elim
      _ = _ := by
          by_cases h23 : m₂ + m₃ = 0
          · simp only [h23, ↓reduceIte]
            calc
              (∑ M₁ ∈ sin2Mset h, ∑ M₃ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ μ₃ ∈ muSet,
                  (sin2Coeff h M₁ / ((beatNoteShaped K L M₁ m₁ μ₁ : ℤ) : ℂ)) *
                    ((Complex.normSq (sin2Coeff h M₃)
                      : ℂ) / ((beatNoteShaped K L M₃ m₃ μ₃ : ℤ) : ℂ)))
                = ∑ M₁ ∈ sin2Mset h, ∑ μ₁ ∈ muSet, ∑ M₃ ∈ sin2Mset h, ∑ μ₃ ∈ muSet, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := by
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          · simp [h23]

private lemma sin2_z3_r_sum :
    (∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁),
      ((-Complex.I • spinJy) ⊗ₜ[ℂ]
        ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
          (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
          sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
         (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
          (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
            sidebandCoeff (-1) (5 - r₁ - r₂)) +
          sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff (-1) (5 - r₁ - r₂))))) =
    ((2 : ℂ) • spinJy) ⊗ₜ[ℂ] (fockAnnih + fockCreate) := by
  have hkill : ∀ r₁ ∈ Finset.range 6, ∀ r₂ ∈ Finset.range (6 - r₁),
      (¬ ((r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 3 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 1))) →
      ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      sidebandCoeff a r₁ * sidebandCoeff b r₂ * sidebandCoeff c (5 - r₁ - r₂) = 0 := by
    intro r₁ hr₁ r₂ hr₂ hnot a b c ha hb hc
    have h1' : r₁ ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    have h2' : r₂ ≤ 5 - r₁ := by rw [Finset.mem_range] at hr₂; omega
    have hbad : (¬ Even ((r₁ : ℤ) - a) ∨ r₁ = 0) ∨ (¬ Even ((r₂ : ℤ) - b) ∨ r₂ = 0) ∨
        (¬ Even (((5 - r₁ - r₂ : ℕ) : ℤ) - c) ∨ 5 - r₁ - r₂ = 0) := by
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨⟨⟨t1, ht1⟩, hne1⟩, ⟨⟨t2, ht2⟩, hne2⟩, ⟨⟨t3, ht3⟩, hne3⟩⟩
      have ho1 : r₁ = 1 ∨ r₁ = 3 ∨ r₁ = 5 := by rcases ha with rfl | rfl <;> omega
      have ho2 : r₂ = 1 ∨ r₂ = 3 ∨ r₂ = 5 := by rcases hb with rfl | rfl <;> omega
      have ho3 : 5 - r₁ - r₂ = 1 ∨ 5 - r₁ - r₂ = 3 ∨ 5 - r₁ - r₂ = 5 := by
        rcases hc with rfl | rfl <;> omega
      omega
    rcases hbad with (he | h0) | (he | h0) | (he | h0)
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, zero_mul, zero_mul]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := a) (r := 0)
        (by rcases ha with rfl | rfl <;> decide), zero_mul, zero_mul]
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero, zero_mul]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := b) (r := 0)
        (by rcases hb with rfl | rfl <;> decide), mul_zero, zero_mul]
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := c) (r := 0)
        (by rcases hc with rfl | rfl <;> decide), mul_zero]
  have hsplit : ∀ r₁ ∈ Finset.range 6,
      (∑ r₂ ∈ Finset.range (6 - r₁),
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff 1 (5 - r₁ - r₂)) +
            sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
           (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂)) +
            sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂))))) =
      if r₁ = 1 then
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1 -
            (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1) +
            sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff 1 1) +
           (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1 -
            (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1) +
            sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1))) +
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3 -
            (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3) +
            sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff 1 3) +
           (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3 -
            (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3) +
            sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3)))
      else if r₁ = 3 then
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
            (2 : ℂ) • (sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1) +
            sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff 1 1) +
           (sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
            (2 : ℂ) • (sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1) +
            sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1)))
      else 0 := by
    intro r₁ hr₁
    have hterm0 : ∀ r₂ ∈ Finset.range (6 - r₁),
        ¬ ((r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 3 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 1)) →
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff 1 (5 - r₁ - r₂)) +
            sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
           (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂)) +
            sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂)))) = 0 := by
      intro r₂ hr₂ hnot
      rw [hkill r₁ hr₁ r₂ hr₂ hnot 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
      simp
    by_cases h11 : r₁ = 1
    · subst h11
      simp only [↓reduceIte, show (6 : ℕ) - 1 = 5 by decide,
        show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hterm0 0 (by decide) (by omega), hterm0 2 (by decide) (by omega),
        hterm0 4 (by decide) (by omega)]
      simp only [zero_add, add_zero, show (5 : ℕ) - 1 - 1 = 3 by decide,
        show (5 : ℕ) - 1 - 3 = 1 by decide]
      abel
    · by_cases h33 : r₁ = 3
      · subst h33
        simp only [h11, ↓reduceIte, show (6 : ℕ) - 3 = 3 by decide,
          show Finset.range 3 = {0, 1, 2} by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hterm0 0 (by decide) (by omega), hterm0 2 (by decide) (by omega)]
        simp [show (5 : ℕ) - 3 - 1 = 1 by decide]
      · simp only [h11, h33, ↓reduceIte]
        exact Finset.sum_eq_zero fun r₂ hr₂ ↦ hterm0 r₂ hr₂ (by omega)
  rw [Finset.sum_congr rfl hsplit, show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, zero_add, add_zero]
  rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
  have hrearr :
      (((sidebandCoeff 1 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1 -
          (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1) +
          sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff 1 1) +
         (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1 -
          (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1) +
          sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1)) +
        ((sidebandCoeff 1 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3 -
          (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3) +
          sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff 1 3) +
         (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3 -
          (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3) +
          sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3))) +
        ((sidebandCoeff 1 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
          (2 : ℂ) • (sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1) +
          sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff 1 1) +
         (sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
          (2 : ℂ) • (sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1) +
          sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1)) =
      ((2 : ℂ) * Complex.I) • (fockAnnih + fockCreate) := by
    have hcr := double_comm_create_order5
    have han := double_comm_annih_order5
    dsimp only at hcr han
    rw [smul_add, ← hcr, ← han]
    abel
  rw [hrearr, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
    show ((2 : ℂ) * Complex.I) * (-Complex.I) = 2 by ring_nf; simp]

/-- **Exact `sin^2(h π t / T)` third-order Magnus error term (`main.tex:699, 908–909`, unifying
`h = 1` and Appendix D's `h = 2` with the exact factor `h^2`)**:
`Z_3^{[5]}(sin^2(h π t / T), |m| ≤ 1) =
  + h^2 (K^2 Ω^3 T^3 / π^2) (p_3(h) / q_3(h)) J_y ⊗ (a + a†)`. -/
theorem magnusZ3_sin2_m1 {K L h : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hh : h ≠ 0)
    (hN : ∀ M ∈ sin2Mset h, ∀ m ∈ sidebandSet 1, ∀ μ ∈ muSet, beatNoteShaped K L M m μ ≠ 0)
    (hres2 : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ = 0 ↔
          M₁ + M₂ = 0 ∧ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0)
    (hres3 : ∀ M₁ ∈ sin2Mset h, ∀ M₂ ∈ sin2Mset h, ∀ M₃ ∈ sin2Mset h,
      ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1, ∀ m₃ ∈ sidebandSet 1,
      ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet,
        beatNoteShaped K L M₁ m₁ μ₁ + beatNoteShaped K L M₂ m₂ μ₂ +
          beatNoteShaped K L M₃ m₃ μ₃ ≠ 0) :
    magnusZ3Coeff (sin2Mset h) (sidebandSet 1) (sin2Coeff h) K L Ω T 5 =
      ((h : ℂ) ^ 2 * ((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2) *
        ((sin2P3 K L h : ℂ) / (sin2Q3 K L h : ℂ))) •
        (spinJy ⊗ₜ[ℂ] (fockAnnih + fockCreate)) := by
  rw [magnusZ3Coeff_eq_I_smul]
  obtain ⟨⟨hL, hLh1, hLh2⟩, ⟨h1, h2, h3, h4, h5, h6⟩⟩ := sin2_denoms_m1 hN
  have hSsq0 := sin2_inv_sq_sum_zero (K := K) hh hL hLh1 hLh2
  have hSlin0 := sin2_inv_lin_sum_zero (K := K) hh hL hLh1 hLh2
  have hSsq1 := sin2_inv_sq_sum_one hh h1 h2 h3 h4 h5 h6
  have hSlin1 := sin2_inv_lin_sum_one hh h1 h2 h3 h4 h5 h6
  set Ssq : ℂ := 2 * (K : ℂ) * (sin2Py K L h : ℂ) / (sin2Qy K L h : ℂ)
  set Slin : ℂ := -(h : ℂ) ^ 2 * (K : ℂ) * ((K : ℂ) ^ 2 + 3 * (L : ℂ) ^ 2 - (h : ℂ) ^ 2) /
    (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * (((K : ℂ) - (L : ℂ)) ^ 2 - (h : ℂ) ^ 2) *
      (((K : ℂ) + (L : ℂ)) ^ 2 - (h : ℂ) ^ 2))
  have hSn1_sq : (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      (Complex.normSq (sin2Coeff h M) : ℂ) / ((beatNoteShaped K L M (-1) μ : ℤ) : ℂ)) = -Ssq := by
    rw [sin2_inv_sq_sum_neg 1, hSsq1]
  have hSn1_lin : (∑ M ∈ sin2Mset h, ∑ μ ∈ muSet,
      sin2Coeff h M / ((beatNoteShaped K L M (-1) μ : ℤ) : ℂ)) = -Slin := by
    rw [sin2_inv_lin_sum_neg 1, hSlin1]
  -- Factor `dysonP3Coeff` through `sin2IntSum3`.
  have hfact : dysonP3Coeff (sin2Mset h) (sidebandSet 1) (sin2Coeff h) K L Ω T 5 =
      ∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1,
          ((-Complex.I * (Ω : ℂ)) ^ 3 * sin2IntSum3 K L h T m₁ m₂ m₃) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (5 - r₁ - r₂))) := by
    rw [dysonP3Coeff_factor_int]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
      Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
        Finset.sum_congr rfl fun m₃ _ ↦ ?_
    congr 2
    unfold sin2IntSum3
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfact]
  -- Evaluate the inner `(m₁, m₂, m₃)` sum into the double-commutator form.
  set C : ℂ := Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 *
    ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2) * (Ssq * Slin)))
  have hJodd : ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      spinJm a * spinJm b * spinJm c = (-Complex.I) • spinJy := by
    intro a b c ha hb hc
    have ho : ∀ m : ℤ, (m = 1 ∨ m = -1) → spinJm m = Complex.I • spinJy := fun m hm ↦ by
      rw [spinJm_eq_ite]; rcases hm with rfl | rfl <;> simp
    have hJy3 : spinJy * spinJy * spinJy = spinJy := by
      rw [← pow_two, ← pow_succ, spinJy_pow_three]
    rw [ho a ha, ho b hb, ho c hc, smul_mul_smul_comm, smul_mul_smul_comm, hJy3]
    congr 1; ring_nf; simp
  have hinner_m : ∀ r₁ r₂ : ℕ,
      Complex.I • (∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1,
        ((-Complex.I * (Ω : ℂ)) ^ 3 * sin2IntSum3 K L h T m₁ m₂ m₃) •
          ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (5 - r₁ - r₂)))) =
      C • ((-Complex.I • spinJy) ⊗ₜ[ℂ]
        ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
          (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
          sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
         (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
          (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
            sidebandCoeff (-1) (5 - r₁ - r₂)) +
          sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff (-1) (5 - r₁ - r₂)))) := by
    intro r₁ r₂
    have hs1 : sidebandSet 1 = {-1, 0, 1} := sidebandSet_one_eq
    have hm_eval : ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1, ∀ m₃ ∈ sidebandSet 1,
        Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 * sin2IntSum3 K L h T m₁ m₂ m₃) =
          if (m₁ = 1 ∧ m₂ = 1 ∧ m₃ = -1) ∨ (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = 1) ∨
             (m₁ = -1 ∧ m₂ = -1 ∧ m₃ = 1) ∨ (m₁ = 1 ∧ m₂ = -1 ∧ m₃ = -1) then C
          else if (m₁ = 1 ∧ m₂ = -1 ∧ m₃ = 1) ∨ (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = -1) then -(2 * C)
          else 0 := by
      intro m₁ hm₁ m₂ hm₂ m₃ hm₃
      rw [sin2IntSum3_eval hT hN hres2 hres3 hm₁ hm₂ hm₃]
      rw [hs1] at hm₁ hm₂ hm₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂ hm₃
      rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl <;>
        rcases hm₃ with rfl | rfl | rfl <;>
        (simp only [hSsq0, hSlin0, hSsq1, hSlin1, hSn1_sq, hSn1_lin, Ssq, Slin, C,
          show (-1 : ℤ) + 1 = 0 by decide, show (1 : ℤ) + -1 = 0 by decide,
          show (0 : ℤ) + 0 = 0 by decide, show (-1 : ℤ) + -1 ≠ 0 by decide,
          show (-1 : ℤ) + 0 ≠ 0 by decide, show (0 : ℤ) + -1 ≠ 0 by decide,
          show (0 : ℤ) + 1 ≠ 0 by decide, show (1 : ℤ) + 0 ≠ 0 by decide,
          show (1 : ℤ) + 1 ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
          show (1 : ℤ) ≠ -1 by decide, show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide,
          and_false, and_true, or_false, or_true, ↓reduceIte]; ring)
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦
      Finset.sum_congr rfl fun m₃ hm₃ ↦ by rw [hm_eval m₁ hm₁ m₂ hm₂ m₃ hm₃]]
    rw [hs1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (1 : ℤ) ≠ -1 by decide, show (0 : ℤ) ≠ -1 by decide,
      and_false, and_true, or_false, false_or,
      not_false_eq_true, ↓reduceIte, zero_smul, add_zero, zero_add,
      hJodd (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
      hJodd (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
      hJodd (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
      hJodd 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
      hJodd 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
      hJodd 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      smul_add, smul_sub, smul_smul, neg_smul]
    have h2C : C * (2 : ℂ) = 2 * C := by ring
    rw [h2C]
    abel
  have houter : Complex.I • (∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1,
          ((-Complex.I * (Ω : ℂ)) ^ 3 * sin2IntSum3 K L h T m₁ m₂ m₃) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (5 - r₁ - r₂)))) =
      C • (∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁),
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff 1 (5 - r₁ - r₂)) +
            sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
           (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂)) +
            sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ *
              sidebandCoeff (-1) (5 - r₁ - r₂))))) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r₂ _ ↦ hinner_m r₁ r₂
  rw [houter, sin2_z3_r_sum, ← TensorProduct.smul_tmul', smul_smul]
  refine congrArg (· • (spinJy ⊗ₜ[ℂ] (fockAnnih + fockCreate))) ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set D : ℂ := ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * (((K : ℂ) - (L : ℂ)) ^ 2 - (h : ℂ) ^ 2) *
    (((K : ℂ) + (L : ℂ)) ^ 2 - (h : ℂ) ^ 2)
  have hD : D ≠ 0 := by
    have ha : (K : ℂ) ^ 2 - (L : ℂ) ^ 2 = ((K : ℂ) + (L : ℂ)) * ((K : ℂ) - (L : ℂ)) := by ring
    have hb : ((K : ℂ) - (L : ℂ)) ^ 2 - (h : ℂ) ^ 2 =
        ((K : ℂ) - (L : ℂ) + (h : ℂ)) * ((K : ℂ) - (L : ℂ) - (h : ℂ)) := by ring
    have hc : ((K : ℂ) + (L : ℂ)) ^ 2 - (h : ℂ) ^ 2 =
        ((K : ℂ) + (L : ℂ) + (h : ℂ)) * ((K : ℂ) + (L : ℂ) - (h : ℂ)) := by ring
    dsimp only [D]; rw [ha, hb, hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h5 h6)) (mul_ne_zero h3 h4)
  have hq3_eq : (sin2Q3 K L h : ℂ) = 8 * D ^ 2 := by unfold sin2Q3; dsimp only [D]; push_cast; ring
  have hqy_eq : (sin2Qy K L h : ℂ) = 8 * D := by unfold sin2Qy; dsimp only [D]; push_cast; ring
  have hSlin_D :
      Slin = -(h : ℂ) ^ 2 * (K : ℂ) * ((K : ℂ) ^ 2 + 3 * (L : ℂ) ^ 2 - (h : ℂ) ^ 2) / D := rfl
  dsimp only [C, Ssq]
  rw [hq3_eq, hqy_eq, hSlin_D]
  unfold sin2P3
  push_cast
  field_simp [hpi, hD]
  ring_nf
  simp

/-- Case-1 witness for `main.tex:689` (`eq:Z2 sin2`): the printed positive sign on the leading
`sin^2` Gate term disagrees with the exact negative sign of `magnusZ2_sin2_gate` at
`K = 37, L = 30, Ω = 1, T = 1, h = 2`. -/
theorem eqZ2_sin2_printed_sign_counterexample :
    -((37 : ℂ) * 1 ^ 2 * 1 ^ 2 / (Real.pi : ℂ) *
        ((sin2Py 37 30 2 : ℂ) / (sin2Qy 37 30 2 : ℂ))) ≠
      ((37 : ℂ) * 1 ^ 2 * 1 ^ 2 / (Real.pi : ℂ) *
        ((sin2Py 37 30 2 : ℂ) / (sin2Qy 37 30 2 : ℂ))) := by
  unfold sin2Py sin2Qy
  intro h
  have h0 : (2 : ℂ) * ((37 : ℂ) * 1 ^ 2 * 1 ^ 2 / (Real.pi : ℂ) *
      (((3 * ((37 : ℝ) ^ 2 - 30 ^ 2) ^ 2 - 2 ^ 2 * (5 * 37 ^ 2 + 3 * 30 ^ 2 - 2 * 2 ^ 2) : ℝ) : ℂ) /
       ((8 * ((37 : ℝ) ^ 2 - 30 ^ 2) * ((37 - 30) ^ 2 - 2 ^ 2) * ((37 +
         30) ^ 2 - 2 ^ 2) : ℝ) : ℂ))) = 0 := by
    linear_combination -h
  norm_num at h0

/-- **Optimality of `Ω_{LD, sin^2}(h)` (`main.tex:694`, Eq. `eq:Omega opt LD sin2`)**:
at `Ω = Ω_{LD, sin^2}(h)`, the shaped-pulse Gate prefactor `- (K Ω^2 T^2 η^2 / π) (p_y / q_y)`
equals `-π/2`. -/
theorem omegaLDSin2_satisfies_gate_cond {K L T η h : ℝ}
    (hK : 0 < K) (hT : T ≠ 0) (hη : η ≠ 0)
    (hpy : 0 < sin2Py K L h) (hqy : 0 < sin2Qy K L h) :
    -(K * omegaLDSin2 K L T η h ^ 2 * T ^ 2 * η ^ 2 / Real.pi *
        (sin2Py K L h / sin2Qy K L h)) = -(Real.pi / 2) := by
  unfold omegaLDSin2
  rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hK.ne', hT, hη, hpy.ne', hqy.ne']

/-- **Universal `Z_3` pulse-shaping suppression theorem (`main.tex:703`)**:
for ALL positive real parameters with `0 < L`, `0 < h`, and `2 h ≤ K - L`, the magnitude of
the third-order error `Z_{3, sin^2}(h)` evaluated at its own optimal drive `Ω_{LD, sin^2}(h)` is
strictly smaller than the rectangular-pulse `Z_3^{(m=1)}` error evaluated at `Ω_{LD, rect}`. -/
theorem sin2_z3_suppressed_vs_rect {K L T η h : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hd : 2 * h ≤ K - L) (hT : 0 < T) (hη : 0 < η) :
    |coeffZ3Sin2 K L (omegaLDSin2 K L T η h) T η h| <
      |coeffZ3m1 K L (omegaLD K L T η) T η| := by
  have hK : 0 < K := by linarith
  have hKL : 0 < K ^ 2 - L ^ 2 := by nlinarith
  have hS : 0 < K + L := by linarith
  have hpy : 7 * h ^ 2 * (K + L) ^ 2 ≤ sin2Py K L h := by
    unfold sin2Py
    have h1 : 4 * h ^ 2 ≤ (K - L) ^ 2 := by nlinarith
    have h2 : (K ^ 2 - L ^ 2) ^ 2 = (K - L) ^ 2 * (K + L) ^ 2 := by ring
    have h3 : 5 * K ^ 2 + 3 * L ^ 2 - 2 * h ^ 2 ≤ 5 * (K + L) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (K + L)]
  have hpy_pos : 0 < sin2Py K L h := by
    have : 0 < 7 * h ^ 2 * (K + L) ^ 2 := by positivity
    linarith
  have hqy : 18 * h ^ 2 * (K ^ 2 - L ^ 2) * (K + L) ^ 2 ≤ sin2Qy K L h := by
    unfold sin2Qy
    have h1 : 3 * h ^ 2 ≤ (K - L) ^ 2 - h ^ 2 := by nlinarith
    have h2 : (3 / 4 : ℝ) * (K + L) ^ 2 ≤ (K + L) ^ 2 - h ^ 2 := by nlinarith
    have h3 : 0 < (K - L) ^ 2 - h ^ 2 := by nlinarith
    nlinarith [mul_le_mul h1 h2 (by positivity) h3.le]
  have hqy_pos : 0 < sin2Qy K L h := by
    have : 0 < 18 * h ^ 2 * (K ^ 2 - L ^ 2) * (K + L) ^ 2 := by positivity
    linarith
  have hK3L : 0 < K ^ 2 + 3 * L ^ 2 - h ^ 2 := by nlinarith
  have hK3L_ub : K ^ 2 + 3 * L ^ 2 - h ^ 2 ≤ 2 * (K + L) ^ 2 := by nlinarith
  have hp3_pos : 0 < sin2P3 K L h := by unfold sin2P3; positivity
  have hq3_pos : 0 < sin2Q3 K L h := by
    unfold sin2Q3
    have h1 : 0 < (K - L) ^ 2 - h ^ 2 := by nlinarith
    have h2 : 0 < (K + L) ^ 2 - h ^ 2 := by nlinarith
    positivity
  have hq3_eq : sin2Q3 K L h = sin2Qy K L h ^ 2 / 8 := by unfold sin2Q3 sin2Qy; ring
  have hω_pos : 0 < omegaLDSin2 K L T η h := by
    unfold omegaLDSin2; have hpi := Real.pi_pos; positivity
  have hLHS_pos : 0 < coeffZ3Sin2 K L (omegaLDSin2 K L T η h) T η h := by
    unfold coeffZ3Sin2; have hpi := Real.pi_pos; positivity
  rw [tableI_row4_col4 hK hKL hT.ne' hη.ne', abs_neg, abs_of_pos hLHS_pos]
  have hRHS_pos : 0 < Real.pi * η ^ 2 * Real.sqrt (K / (2 * (K ^ 2 - L ^ 2))) := by
    have hpi := Real.pi_pos; positivity
  rw [abs_of_pos hRHS_pos]
  -- Compare squares: `LHS^2 < RHS^2`.
  rw [← sq_lt_sq₀ hLHS_pos.le hRHS_pos.le]
  have hLHS_sq :
      coeffZ3Sin2 K L (omegaLDSin2 K L T η h) T η h ^ 2 =
        Real.pi ^ 2 * η ^ 4 * K *
          (8 * h ^ 4 * (K ^ 2 + 3 * L ^ 2 - h ^ 2) ^ 2 / (sin2Py K L h * sin2Qy K L h)) := by
    unfold coeffZ3Sin2 omegaLDSin2 sin2P3
    rw [hq3_eq]
    have hsq1 : Real.sqrt (2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (sin2Qy K L h / sin2Py K L h) ^ 2 = sin2Qy K L h / sin2Py K L h :=
      Real.sq_sqrt (by positivity)
    have hpow6 : ∀ x : ℝ, (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := fun x ↦ by ring
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      (h ^ 2 * (K ^ 2 * (Real.pi / (η * T * Real.sqrt (2 * K)) *
            Real.sqrt (sin2Qy K L h / sin2Py K L h)) ^ 3 * T ^ 3 * η ^ 5 / Real.pi ^ 2) *
          ((K ^ 2 + 3 * L ^ 2 - h ^ 2) * sin2Py K L h / (sin2Qy K L h ^ 2 / 8))) ^ 2
        = h ^ 4 * K ^ 4 *
            (((Real.pi / (η * T * Real.sqrt (2 * K))) ^ 2) ^ 3 *
              ((Real.sqrt (sin2Qy K L h / sin2Py K L h)) ^ 2) ^ 3) *
            T ^ 6 * η ^ 10 / Real.pi ^ 4 *
            ((K ^ 2 + 3 * L ^ 2 - h ^ 2) ^ 2 * sin2Py K L h ^ 2 / (sin2Qy K L h ^ 4 / 64)) := by
          ring
      _ = h ^ 4 * K ^ 4 *
            ((Real.pi ^ 2 / (η ^ 2 * T ^ 2 * (2 * K))) ^ 3 *
              (sin2Qy K L h / sin2Py K L h) ^ 3) *
            T ^ 6 * η ^ 10 / Real.pi ^ 4 *
            ((K ^ 2 + 3 * L ^ 2 - h ^ 2) ^ 2 * sin2Py K L h ^ 2 / (sin2Qy K L h ^ 4 / 64)) := by
          rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]
      _ = Real.pi ^ 2 * η ^ 4 * K *
            (8 * h ^ 4 * (K ^ 2 + 3 * L ^ 2 - h ^ 2) ^ 2 / (sin2Py K L h * sin2Qy K L h)) := by
          field_simp [hpi, hK.ne', hT.ne', hη.ne', hpy_pos.ne', hqy_pos.ne']
          ring
  have hRHS_sq :
      (Real.pi * η ^ 2 * Real.sqrt (K / (2 * (K ^ 2 - L ^ 2)))) ^ 2 =
        Real.pi ^ 2 * η ^ 4 * K * (1 / (2 * (K ^ 2 - L ^ 2))) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hLHS_sq, hRHS_sq]
  have hpref : 0 < Real.pi ^ 2 * η ^ 4 * K := by have hpi := Real.pi_pos; positivity
  refine mul_lt_mul_of_pos_left ?_ hpref
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hprod : 126 * h ^ 4 * (K ^ 2 - L ^ 2) * (K + L) ^ 4 ≤ sin2Py K L h * sin2Qy K L h := by
    have hmul := mul_le_mul hpy hqy (by positivity) hpy_pos.le
    linarith [show 7 * h ^ 2 * (K + L) ^ 2 * (18 * h ^ 2 * (K ^ 2 - L ^ 2) * (K + L) ^ 2) =
      126 * h ^ 4 * (K ^ 2 - L ^ 2) * (K + L) ^ 4 by ring]
  have hnum : (K ^ 2 + 3 * L ^ 2 - h ^ 2) ^ 2 ≤ 4 * (K + L) ^ 4 := by
    nlinarith [hK3L, hK3L_ub]
  have hpos_f : 0 < h ^ 4 * (K ^ 2 - L ^ 2) * (K + L) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 16 * h ^ 4 * (K ^ 2 - L ^ 2))]

/-! ### Case-1 Witnesses for Section V / Appendix D (`main.tex:678, 699, 896, 909`) -/

/-- Case-1 witness for `main.tex:678` at the benchmark parameters `K = 28, L = 25`:
for `sin^2(π t / T)` (`h = 1`, `M ∈ {-1, 0, 1}`), there is a genuine three-body resonance
`N(-1, 1, -1) + N(-1, 1, -1) + N(-1, -1, 1) = 2 + 2 + (-4) = 0`. -/
theorem sin2_h1_three_body_resonance_at_benchmark :
    beatNoteShaped 28 25 (-1) 1 (-1) + beatNoteShaped 28 25 (-1) 1 (-1) +
      beatNoteShaped 28 25 (-1) (-1) 1 = 0 ∧
    (-1 : ℤ) ∈ sin2Mset 1 ∧ (1 : ℤ) ∈ sidebandSet 1 ∧ (-1 : ℤ) ∈ sidebandSet 1 ∧
    (-1 : ℤ) ∈ muSet ∧ (1 : ℤ) ∈ muSet := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp only [beatNoteShaped_eq]; norm_num

/-- Case-1 witness for `main.tex:896`: the printed polynomial `q_x` has `4 K^2 - L` instead of
`4 K^2 - L^2`, differing by a factor of `> 1` at `K = 28, L = 25`. -/
theorem appendixD_qx_typo_counterexample :
    sin2Qx 28 25 2 ≠
      8 * (4 * (28 : ℝ) ^ 2 - 25) * ((2 * 28 - 25) ^ 2 - 4) * ((2 * 28 + 25) ^ 2 - 4) := by
  unfold sin2Qx; norm_num

/-- Case-1 witness for `main.tex:699, 909`: at `h = 2`, the true `Z_{3, sin^2}` coefficient has
factor `h^2 = 4` relative to `(K^2 Ω^3 T^3 η^5 / π^2) (p_3 / q_3)` (verified at
`K = 28, L = 25, Ω = 1, T = 1, η = 18/100`). -/
theorem appendixD_z3_factor4_counterexample :
    coeffZ3Sin2 28 25 1 1 (18 / 100) 2 ≠
      ((28 : ℝ) ^ 2 * 1 ^ 3 * 1 ^ 3 * (18 / 100) ^ 5 / Real.pi ^ 2) *
        (sin2P3 28 25 2 / sin2Q3 28 25 2) := by
  unfold coeffZ3Sin2 sin2P3 sin2Py sin2Q3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  intro h
  have hnz : ((28 : ℝ) ^ 2 * 1 ^ 3 * 1 ^ 3 * (18 / 100) ^ 5 / Real.pi ^ 2) *
      (((28 ^ 2 + 3 * 25 ^ 2 - 2 ^ 2) *
        (3 * (28 ^ 2 - 25 ^ 2) ^ 2 - 2 ^ 2 * (5 * 28 ^ 2 + 3 * 25 ^ 2 - 2 * 2 ^ 2))) /
        (8 * (28 ^ 2 - 25 ^ 2) ^ 2 * ((28 - 25) ^ 2 - 2 ^ 2) ^ 2 *
          ((28 + 25) ^ 2 - 2 ^ 2) ^ 2)) ≠ 0 := by
    have hp := Real.pi_pos
    positivity
  have h41 : (4 : ℝ) = 1 := by
    apply mul_right_cancel₀ hnz
    linarith [h]
  norm_num at h41

/-! ### Unconditional Joint Non-Vacuity Witnesses (`main.tex:600–604`) -/

/-- **Unconditional joint non-vacuity witness (rectangular pulse benchmark, `main.tex:600–604`)**:
at the paper's actual physical benchmark parameters `K = 28, L = 25, T = 28, η = 0.18, nbar = 0.02`,
all standing hypotheses for the Appendix C resonance conditions, Table I error budget (orders 2–4),
optimal drive amplitudes `Ω_LD, Ω_2, Ω_4`, and thermal Boltzmann fidelity are simultaneously
satisfied! -/
theorem benchmark_rectangular_nonvacuity :
    (0 : ℤ) < 28 ∧ (25 : ℤ) < 28 ∧ 4 * ((28 : ℤ) - 25) < 28 ∧
    (0 : ℝ) < (28 : ℝ) ^ 2 - 25 ^ 2 ∧
    (0 : ℝ) < 4 * (28 : ℝ) ^ 2 - 25 ^ 2 ∧
    (28 : ℝ) ^ 2 - 4 * 25 ^ 2 ≠ 0 ∧
    (0 : ℝ) < (18 / 100 : ℝ) ^ 2 * (2 * 25 ^ 2 - 5 * 28 ^ 2) + (4 * 28 ^ 2 - 25 ^ 2) ∧
    (28 : ℝ) ^ 2 - 25 ^ 2 ≤ sParam 28 25 (18 / 100) ^ 2 ∧
    0 < omegaLD 28 25 28 (18 / 100) ∧
    0 < omegaFourSq 28 25 28 (18 / 100) ∧
    HasSum (thermalProb (2 / 100)) 1 := by
  have hdisc : (28 : ℝ) ^ 2 - 25 ^ 2 ≤ sParam 28 25 (18 / 100) ^ 2 := by
    rw [sParam_sq (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hdisc,
    omegaLD_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    omegaFourSq_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hdisc,
    hasSum_thermalProb (by norm_num)⟩

/-- **Unconditional joint non-vacuity witness (`sin^2` pulse-shaping benchmark)**:
at `K = 37, L = 30, T = 37, η = 0.18`, both `h = 1` and `h = 2` satisfy `2 h ≤ K - L`, yielding
strict `Z_3` error suppression `|Z_{3, sin^2}(h)| < |Z_{3, rect}|` at optimal drive. -/
theorem benchmark_shaped_nonvacuity :
    |coeffZ3Sin2 37 30 (omegaLDSin2 37 30 37 (18 / 100) 1) 37 (18 / 100) 1| <
      |coeffZ3m1 37 30 (omegaLD 37 30 37 (18 / 100)) 37 (18 / 100)| ∧
    |coeffZ3Sin2 37 30 (omegaLDSin2 37 30 37 (18 / 100) 2) 37 (18 / 100) 2| <
      |coeffZ3m1 37 30 (omegaLD 37 30 37 (18 / 100)) 37 (18 / 100)| :=
  ⟨sin2_z3_suppressed_vs_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   sin2_z3_suppressed_vs_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2404_17478
