module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Energy Profiles, Kolmogorov Forcing, and Divergence-Free Initialization

This module formalizes the prescribed initial energy spectrum, Kolmogorov body force, dyadic
shell energy spectrum, spectral cut-off filter, and spectral Leray divergence-free projector
under standard Lean axioms from Syver Døving Agdestein and Benjamin Sanderse, *Discretize first,
filter next: learning divergence-consistent closure models for large-eddy simulation*
(`arXiv:2403.18088v2`).

## Main declarations

- **Initial energy spectrum and Kolmogorov body force**:
  `initialEnergySpectrum`, `hasDerivAt_initialEnergySpectrum`,
  `strictMonoOn_initialEnergySpectrum_Icc`, `strictAntiOn_initialEnergySpectrum_Ici`,
  `initialEnergySpectrum_le_peak`, `initialEnergySpectrum_20_19_lt_12`, `kolmogorovForce`,
  `sum_deriv_kolmogorovForce_eq_zero`.
- **Dyadic shell energy spectrum and spectral Leray projection**:
  `wavenumberNorm`, `modeEnergy`, `dyadicShell`, `dyadicShellSpectrum`,
  `dyadicShellModeSpectrum`, `spectralDiv`, `spectralCutoff_divergence_consistent`,
  `spectralProjector`, `spectralDiv_spectralProjector_mulVec`, `spectralProjector_mul_self`,
  `spectralProjector_conjTranspose`, `modeEnergy_normalized_spectralProjector`,
  `spectralDiv_normalized_spectralProjector`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 3.4.2 (lines 1332–1340): `spectralDiv`, `spectralCutoff_divergence_consistent`.
  - Section 5 (`\label{eq:energyprofile}`, `\label{eq:bodyforce}`, lines 1845–1868):
    `initialEnergySpectrum`, `kolmogorovForce`, and unimodal peak analysis.
  - Appendix B.1–B.2 (`\label{sec:energy}`, `\label{eq:energyspectrum}`, `\label{sec:ic}`,
    lines 2996–3071): `modeEnergy`, `dyadicShell`, `dyadicShellSpectrum`, `spectralProjector`.
-/

@[expose] public section

open scoped BigOperators Real

namespace Papers.arxiv_2403_18088

section SpectralInitialization

/-- Prescribed initial energy spectrum profile
`\hat{E}_k = (8π / (3 κ_p^5)) κ^4 exp(-2π (κ / κ_p)^2)`. -/
noncomputable def initialEnergySpectrum (κ_p κ : ℝ) : ℝ :=
  (8 * Real.pi / (3 * κ_p ^ 5)) * κ ^ 4 * Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2)

/-- Unfolding identity for `initialEnergySpectrum`. -/
theorem initialEnergySpectrum_def (κ_p κ : ℝ) :
    initialEnergySpectrum κ_p κ =
      (8 * Real.pi / (3 * κ_p ^ 5)) * κ ^ 4 * Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2) := rfl

/-- At `κ = 0`, `initialEnergySpectrum` vanishes. -/
@[simp]
theorem initialEnergySpectrum_zero (κ_p : ℝ) : initialEnergySpectrum κ_p 0 = 0 := by
  simp [initialEnergySpectrum]

/-- Evenness of `initialEnergySpectrum` in `κ`. -/
@[simp]
theorem initialEnergySpectrum_neg (κ_p κ : ℝ) :
    initialEnergySpectrum κ_p (-κ) = initialEnergySpectrum κ_p κ := by
  rw [initialEnergySpectrum, initialEnergySpectrum]
  have h4 : (-κ) ^ 4 = κ ^ 4 := by ring
  have h2 : (-κ / κ_p) ^ 2 = (κ / κ_p) ^ 2 := by ring
  rw [h4, h2]

/-- Nonnegativity of `initialEnergySpectrum` for `0 < κ_p`. -/
theorem initialEnergySpectrum_nonneg {κ_p : ℝ} (hκp : 0 < κ_p) (κ : ℝ) :
    0 ≤ initialEnergySpectrum κ_p κ := by
  rw [initialEnergySpectrum]; positivity

/-- Continuity of `initialEnergySpectrum κ_p`. -/
@[fun_prop]
theorem continuous_initialEnergySpectrum (κ_p : ℝ) :
    Continuous (initialEnergySpectrum κ_p) := by
  unfold initialEnergySpectrum; fun_prop

/-- Exact derivative of `κ ↦ initialEnergySpectrum κ_p κ` for `κ_p ≠ 0`. -/
theorem hasDerivAt_initialEnergySpectrum {κ_p : ℝ} (hκp : κ_p ≠ 0) (κ : ℝ) :
    HasDerivAt (initialEnergySpectrum κ_p)
      ((32 * Real.pi / (3 * κ_p ^ 5)) * κ ^ 3 * (1 - Real.pi * (κ / κ_p) ^ 2) *
        Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2)) κ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * Real.pi * (t / κ_p) ^ 2))
      (Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2) * (-4 * Real.pi * κ / κ_p ^ 2)) κ := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (t / κ_p) ^ 2) (2 * (κ / κ_p) ^ (2 - 1) * (1 / κ_p)) κ :=
      ((hasDerivAt_id κ).div_const κ_p).pow 2
    exact ((hsq.const_mul (-2 * Real.pi)).congr_deriv (by ring)).exp
  have hpow : HasDerivAt (fun t : ℝ ↦ (8 * Real.pi / (3 * κ_p ^ 5)) * t ^ 4)
      ((8 * Real.pi / (3 * κ_p ^ 5)) * (4 * κ ^ (4 - 1))) κ :=
    (hasDerivAt_pow 4 κ).const_mul _
  have hmul : HasDerivAt (initialEnergySpectrum κ_p)
      ((8 * Real.pi / (3 * κ_p ^ 5)) * (4 * κ ^ (4 - 1)) *
          Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2) +
        (8 * Real.pi / (3 * κ_p ^ 5)) * κ ^ 4 *
          (Real.exp (-2 * Real.pi * (κ / κ_p) ^ 2) * (-4 * Real.pi * κ / κ_p ^ 2))) κ := by
    change HasDerivAt (fun t : ℝ ↦ ((8 * Real.pi / (3 * κ_p ^ 5)) * t ^ 4) *
        Real.exp (-2 * Real.pi * (t / κ_p) ^ 2)) _ κ
    exact hpow.mul hexp
  refine hmul.congr_deriv ?_
  field_simp [hκp]
  ring

/-- `initialEnergySpectrum κ_p` is strictly increasing on `[0, κ_p / √π]`. -/
theorem strictMonoOn_initialEnergySpectrum_Icc {κ_p : ℝ} (hκp : 0 < κ_p) :
    StrictMonoOn (initialEnergySpectrum κ_p) (Set.Icc 0 (κ_p / Real.sqrt Real.pi)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_initialEnergySpectrum κ_p).continuousOn fun κ hκ ↦ ?_
  rw [interior_Icc] at hκ
  rw [(hasDerivAt_initialEnergySpectrum hκp.ne' κ).deriv]
  have hsq : (κ / κ_p) ^ 2 < 1 / Real.pi := by
    have h1 : κ / κ_p < 1 / Real.sqrt Real.pi := by
      rw [div_lt_div_iff₀ hκp (Real.sqrt_pos.mpr Real.pi_pos)]
      calc
        κ * Real.sqrt Real.pi < (κ_p / Real.sqrt Real.pi) * Real.sqrt Real.pi :=
          mul_lt_mul_of_pos_right hκ.2 (Real.sqrt_pos.mpr Real.pi_pos)
        _ = 1 * κ_p := by rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
    calc
      (κ / κ_p) ^ 2 < (1 / Real.sqrt Real.pi) ^ 2 :=
        sq_lt_sq' (by linarith [div_pos hκ.1 hκp]) h1
      _ = 1 / Real.pi := by rw [one_div_pow, Real.sq_sqrt Real.pi_pos.le]
  have hfactor : 0 < 1 - Real.pi * (κ / κ_p) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hsq Real.pi_pos
    rw [mul_one_div_cancel Real.pi_ne_zero] at h
    linarith
  have hκ_pos : 0 < κ := hκ.1
  positivity

/-- `initialEnergySpectrum κ_p` is strictly decreasing on `[κ_p / √π, ∞)`. -/
theorem strictAntiOn_initialEnergySpectrum_Ici {κ_p : ℝ} (hκp : 0 < κ_p) :
    StrictAntiOn (initialEnergySpectrum κ_p) (Set.Ici (κ_p / Real.sqrt Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_initialEnergySpectrum κ_p).continuousOn fun κ hκ ↦ ?_
  rw [interior_Ici] at hκ
  rw [(hasDerivAt_initialEnergySpectrum hκp.ne' κ).deriv]
  have hpeak_pos : 0 < κ_p / Real.sqrt Real.pi := div_pos hκp (Real.sqrt_pos.mpr Real.pi_pos)
  have hκ_pos : 0 < κ := hpeak_pos.trans hκ
  have hsq : 1 / Real.pi < (κ / κ_p) ^ 2 := by
    have h1 : 1 / Real.sqrt Real.pi < κ / κ_p := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos) hκp]
      calc
        1 * κ_p = (κ_p / Real.sqrt Real.pi) * Real.sqrt Real.pi := by
          rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne', one_mul]
        _ < κ * Real.sqrt Real.pi := mul_lt_mul_of_pos_right hκ (Real.sqrt_pos.mpr Real.pi_pos)
    calc
      1 / Real.pi = (1 / Real.sqrt Real.pi) ^ 2 := by
        rw [one_div_pow, Real.sq_sqrt Real.pi_pos.le]
      _ < (κ / κ_p) ^ 2 :=
        sq_lt_sq' (by linarith [div_pos one_pos (Real.sqrt_pos.mpr Real.pi_pos)]) h1
  have hfactor : 1 - Real.pi * (κ / κ_p) ^ 2 < 0 := by
    have h := mul_lt_mul_of_pos_left hsq Real.pi_pos
    rw [mul_one_div_cancel Real.pi_ne_zero] at h
    linarith
  have hpre : 0 < (32 * Real.pi / (3 * κ_p ^ 5)) * κ ^ 3 := by positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre hfactor) (Real.exp_pos _)

/-- Global maximum of `initialEnergySpectrum κ_p` is attained at `κ_p / √π`. -/
theorem initialEnergySpectrum_le_peak {κ_p : ℝ} (hκp : 0 < κ_p) (κ : ℝ) :
    initialEnergySpectrum κ_p κ ≤ initialEnergySpectrum κ_p (κ_p / Real.sqrt Real.pi) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      initialEnergySpectrum κ_p t ≤ initialEnergySpectrum κ_p (κ_p / Real.sqrt Real.pi) := by
    intro t ht
    have hpeak_pos : 0 < κ_p / Real.sqrt Real.pi := div_pos hκp (Real.sqrt_pos.mpr Real.pi_pos)
    rcases le_total t (κ_p / Real.sqrt Real.pi) with hle | hge
    · exact (strictMonoOn_initialEnergySpectrum_Icc hκp).monotoneOn
        ⟨ht, hle⟩ ⟨hpeak_pos.le, le_rfl⟩ hle
    · exact (strictAntiOn_initialEnergySpectrum_Ici hκp).antitoneOn
        Set.self_mem_Ici hge hge
  rcases le_total 0 κ with hκ | hκ
  · exact hnonneg κ hκ
  · rw [← initialEnergySpectrum_neg]
    exact hnonneg (-κ) (neg_nonneg.mpr hκ)

/-- Concrete witness at `κ_p = 20`: `initialEnergySpectrum 20 19 < initialEnergySpectrum 20 12`
despite `0 < 12 < 19 < 20`. -/
theorem initialEnergySpectrum_20_19_lt_12 :
    initialEnergySpectrum 20 19 < initialEnergySpectrum 20 12 := by
  have hC : 0 < (8 * Real.pi / (3 * (20 : ℝ) ^ 5)) := by positivity
  have hexp_arg : 3 < 2 * Real.pi * ((19 / 20 : ℝ) ^ 2 - (12 / 20 : ℝ) ^ 2) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsub : (19 / 20 : ℝ) ^ 2 - (12 / 20 : ℝ) ^ 2 = 217 / 400 := by norm_num
    rw [hsub]; linarith
  have hexp_3 : (8 : ℝ) < Real.exp 3 := by
    have hexp_1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have hexp_gt : (8 : ℝ) < Real.exp (2 * Real.pi * ((19 / 20 : ℝ) ^ 2 - (12 / 20 : ℝ) ^ 2)) :=
    hexp_3.trans (Real.exp_lt_exp.mpr hexp_arg)
  have hcore : (19 : ℝ) ^ 4 <
      (12 : ℝ) ^ 4 * Real.exp (2 * Real.pi * ((19 / 20 : ℝ) ^ 2 - (12 / 20 : ℝ) ^ 2)) :=
    lt_trans (by norm_num : (19 : ℝ) ^ 4 < (12 : ℝ) ^ 4 * 8)
      (mul_lt_mul_of_pos_left hexp_gt (by positivity))
  have hcore2 : (19 : ℝ) ^ 4 * Real.exp (-2 * Real.pi * (19 / 20 : ℝ) ^ 2) <
      (12 : ℝ) ^ 4 * Real.exp (-2 * Real.pi * (12 / 20 : ℝ) ^ 2) := by
    have hmul := mul_lt_mul_of_pos_right hcore (Real.exp_pos (-2 * Real.pi * (19 / 20 : ℝ) ^ 2))
    have hrhs : (12 : ℝ) ^ 4 * Real.exp (2 * Real.pi * ((19 / 20 : ℝ) ^ 2 - (12 / 20 : ℝ) ^ 2)) *
        Real.exp (-2 * Real.pi * (19 / 20 : ℝ) ^ 2) =
        (12 : ℝ) ^ 4 * Real.exp (-2 * Real.pi * (12 / 20 : ℝ) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    exact hmul.trans_eq hrhs
  rw [initialEnergySpectrum, initialEnergySpectrum]
  have hmul := mul_lt_mul_of_pos_left hcore2 hC
  linarith

/-- Kolmogorov sinusoidal body force `f^α(x) = A * δ_{α = 0} * sin (8 π x^1)` in `d ≥ 1`
dimensions (taking `0` when `d = 1` where no transverse coordinate exists). -/
noncomputable def kolmogorovForce (d : ℕ) [NeZero d] (A : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun α ↦ if α = 0 then if h : 1 < d then A * Real.sin (8 * Real.pi * x ⟨1, h⟩) else 0 else 0

/-- Unfolding identity for `kolmogorovForce`. -/
theorem kolmogorovForce_def (d : ℕ) [NeZero d] (A : ℝ) (x : Fin d → ℝ) (α : Fin d) :
    kolmogorovForce d A x α =
      if α = 0 then if h : 1 < d then A * Real.sin (8 * Real.pi * x ⟨1, h⟩) else 0 else 0 := rfl

/-- Evaluation of `kolmogorovForce` on nonzero components. -/
@[simp]
theorem kolmogorovForce_apply_of_ne_zero {d : ℕ} [NeZero d] (A : ℝ) (x : Fin d → ℝ)
    {α : Fin d} (hα : α ≠ 0) :
    kolmogorovForce d A x α = 0 := by simp [kolmogorovForce, hα]

/-- Evaluation of the first component of `kolmogorovForce` when `1 < d`. -/
theorem kolmogorovForce_apply_zero_of_one_lt {d : ℕ} [NeZero d] (hd : 1 < d) (A : ℝ)
    (x : Fin d → ℝ) :
    kolmogorovForce d A x 0 = A * Real.sin (8 * Real.pi * x ⟨1, hd⟩) := by
  simp [kolmogorovForce, hd]

/-- Every diagonal partial derivative `∂_{x^α} f^α` of `kolmogorovForce` vanishes identically,
establishing continuous divergence-freeness. -/
theorem hasDerivAt_kolmogorovForce_diag {d : ℕ} [NeZero d] (A : ℝ) (x : Fin d → ℝ)
    (α : Fin d) :
    HasDerivAt (fun t ↦ kolmogorovForce d A (Function.update x α t) α) 0 (x α) := by
  by_cases hα : α = 0
  · subst hα
    by_cases hd : 1 < d
    · have hne : (⟨1, hd⟩ : Fin d) ≠ 0 := by simp [Fin.ext_iff]
      have hconst : (fun t : ℝ ↦ kolmogorovForce d A (Function.update x 0 t) 0) =
          fun _ ↦ A * Real.sin (8 * Real.pi * x ⟨1, hd⟩) := by
        ext t; rw [kolmogorovForce_apply_zero_of_one_lt hd, Function.update_of_ne hne]
      rw [hconst]; exact hasDerivAt_const (x 0) _
    · have hconst : (fun t : ℝ ↦ kolmogorovForce d A (Function.update x 0 t) 0) = fun _ ↦ 0 := by
        ext t; simp [kolmogorovForce, hd]
      rw [hconst]; exact hasDerivAt_const (x 0) 0
  · have hconst : (fun t : ℝ ↦ kolmogorovForce d A (Function.update x α t) α) = fun _ ↦ 0 := by
      ext t; exact kolmogorovForce_apply_of_ne_zero A _ hα
    rw [hconst]; exact hasDerivAt_const (x α) 0

/-- Continuous divergence-freeness of `kolmogorovForce`. -/
theorem sum_deriv_kolmogorovForce_eq_zero {d : ℕ} [NeZero d] (A : ℝ) (x : Fin d → ℝ) :
    ∑ α : Fin d, deriv (fun t ↦ kolmogorovForce d A (Function.update x α t) α) (x α) = 0 :=
  Finset.sum_eq_zero fun α _ ↦ (hasDerivAt_kolmogorovForce_diag A x α).deriv

/-- Euclidean norm of a wavenumber vector measured via `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def wavenumberNorm {d : ℕ} (k : Fin d → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 k : EuclideanSpace ℝ (Fin d))‖

/-- Formula `wavenumberNorm k = √(∑ α, k α ^ 2)`. -/
theorem wavenumberNorm_eq_sqrt_sum_sq {d : ℕ} (k : Fin d → ℝ) :
    wavenumberNorm k = Real.sqrt (∑ α : Fin d, k α ^ 2) := by
  rw [wavenumberNorm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs]

/-- Spectral kinetic energy of a Fourier mode `uHat : Fin d → ℂ`:
`\hat{E}_k = (1 / 2) ∑ α, ‖uHat α‖ ^ 2`. -/
noncomputable def modeEnergy {d : ℕ} (uHat : Fin d → ℂ) : ℝ :=
  (1 / 2) * ∑ α : Fin d, ‖uHat α‖ ^ 2

/-- Unfolding identity for `modeEnergy`. -/
theorem modeEnergy_def {d : ℕ} (uHat : Fin d → ℂ) :
    modeEnergy uHat = (1 / 2) * ∑ α : Fin d, ‖uHat α‖ ^ 2 := rfl

/-- Connection between `modeEnergy` and the `EuclideanSpace ℂ (Fin d)` Hilbert norm. -/
theorem modeEnergy_eq_half_norm_sq {d : ℕ} (uHat : Fin d → ℂ) :
    modeEnergy uHat = (1 / 2) * ‖(WithLp.toLp 2 uHat : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
  rw [modeEnergy, EuclideanSpace.norm_sq_eq]

/-- Nonnegativity of `modeEnergy`. -/
theorem modeEnergy_nonneg {d : ℕ} (uHat : Fin d → ℂ) : 0 ≤ modeEnergy uHat := by
  rw [modeEnergy]; positivity

/-- Dyadic wavenumber shell `{k ∈ K | κ / a ≤ ‖k‖₂ ∧ ‖k‖₂ ≤ κ * a}` inside a finite wavenumber
lattice `K : Finset (Fin d → ℤ)`. -/
noncomputable def dyadicShell {d : ℕ} (K : Finset (Fin d → ℤ)) (a κ : ℝ) :
    Finset (Fin d → ℤ) := by
  classical
  exact K.filter (fun k ↦ κ / a ≤ wavenumberNorm (fun α ↦ (k α : ℝ)) ∧
    wavenumberNorm (fun α ↦ (k α : ℝ)) ≤ κ * a)

/-- Membership characterization for `dyadicShell`. -/
@[simp, grind =]
theorem mem_dyadicShell_iff {d : ℕ} {K : Finset (Fin d → ℤ)} {a κ : ℝ} {k : Fin d → ℤ} :
    k ∈ dyadicShell K a κ ↔
      k ∈ K ∧ κ / a ≤ wavenumberNorm (fun α ↦ (k α : ℝ)) ∧
        wavenumberNorm (fun α ↦ (k α : ℝ)) ≤ κ * a := by
  classical
  simp [dyadicShell]

/-- Dyadic shell energy spectrum `\hat{E}_κ = ∑_{k ∈ K_κ} E_k` summed over `dyadicShell K a κ`
without averaging prefactor. -/
noncomputable def dyadicShellSpectrum {d : ℕ} (K : Finset (Fin d → ℤ))
    (E : (Fin d → ℤ) → ℝ) (a κ : ℝ) : ℝ :=
  ∑ k ∈ dyadicShell K a κ, E k

/-- Unfolding identity for `dyadicShellSpectrum`. -/
theorem dyadicShellSpectrum_def {d : ℕ} (K : Finset (Fin d → ℤ))
    (E : (Fin d → ℤ) → ℝ) (a κ : ℝ) :
    dyadicShellSpectrum K E a κ = ∑ k ∈ dyadicShell K a κ, E k := rfl

/-- Dyadic shell energy spectrum evaluated on spectral velocity modes `uHat`. -/
noncomputable def dyadicShellModeSpectrum {d : ℕ} (K : Finset (Fin d → ℤ))
    (uHat : (Fin d → ℤ) → (Fin d → ℂ)) (a κ : ℝ) : ℝ :=
  dyadicShellSpectrum K (fun k ↦ modeEnergy (uHat k)) a κ

/-- Nonnegativity of `dyadicShellModeSpectrum`. -/
theorem dyadicShellModeSpectrum_nonneg {d : ℕ} (K : Finset (Fin d → ℤ))
    (uHat : (Fin d → ℤ) → (Fin d → ℂ)) (a κ : ℝ) :
    0 ≤ dyadicShellModeSpectrum K uHat a κ :=
  Finset.sum_nonneg fun k _ ↦ modeEnergy_nonneg (uHat k)

/-- Monotonicity of `dyadicShellSpectrum` with respect to the shell width parameter `a` for
nonnegative spectra and `0 < κ`. -/
theorem dyadicShellSpectrum_mono_width {d : ℕ} (K : Finset (Fin d → ℤ))
    {E : (Fin d → ℤ) → ℝ} (hE : ∀ k ∈ K, 0 ≤ E k) {a₁ a₂ κ : ℝ}
    (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) (hκ : 0 < κ) :
    dyadicShellSpectrum K E a₁ κ ≤ dyadicShellSpectrum K E a₂ κ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
    (fun k hk _ ↦ hE k (mem_dyadicShell_iff.mp hk).1)
  rw [mem_dyadicShell_iff] at hk ⊢
  exact ⟨hk.1, (div_le_div_of_nonneg_left hκ.le ha₁ hle).trans hk.2.1,
    hk.2.2.trans (mul_le_mul_of_nonneg_left hle hκ.le)⟩

/-- Spectral divergence operator `uHat ↦ 2 π i kᵀ uHat`. -/
noncomputable def spectralDiv {d : ℕ} (k : Fin d → ℝ) (uHat : Fin d → ℂ) : ℂ :=
  2 * Real.pi * Complex.I * ∑ α : Fin d, (k α : ℂ) * uHat α

/-- Unfolding identity for `spectralDiv`. -/
theorem spectralDiv_def {d : ℕ} (k : Fin d → ℝ) (uHat : Fin d → ℂ) :
    spectralDiv k uHat = 2 * Real.pi * Complex.I * ∑ α : Fin d, (k α : ℂ) * uHat α := rfl

/-- Scalar homogeneity of `spectralDiv`. -/
theorem spectralDiv_smul {d : ℕ} (k : Fin d → ℝ) (c : ℂ) (uHat : Fin d → ℂ) :
    spectralDiv k (c • uHat) = c * spectralDiv k uHat := by
  simp only [spectralDiv, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ α : Fin d, (k α : ℂ) * (c * uHat α)) =
      c * ∑ α : Fin d, (k α : ℂ) * uHat α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Spectral cut-off filters preserve spectral divergence-freeness modewise. -/
theorem spectralCutoff_divergence_consistent {d : ℕ} {uHat : (Fin d → ℝ) → Fin d → ℂ}
    (hdiv : ∀ k, spectralDiv k (uHat k) = 0) (K : ℝ) :
    ∀ k,
      spectralDiv k ((if ∑ α : Fin d, k α ^ 2 ≤ K ^ 2 then (1 : ℂ) else 0) • uHat k) = 0 :=
  fun k ↦ by rw [spectralDiv_smul, hdiv k, mul_zero]

/-- Spectral Leray divergence-free projector `\hat{P}_k = I - (k kᵀ) / (kᵀ k)` for `k ≠ 0`
and `1` at `k = 0`. -/
noncomputable def spectralProjector {d : ℕ} (k : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if k = 0 then 1
    else Matrix.of (fun α β ↦
      (if α = β then (1 : ℂ) else 0) -
        ((k α : ℂ) * (k β : ℂ)) / ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ))

/-- At `k = 0`, `spectralProjector` is the identity matrix. -/
@[simp]
theorem spectralProjector_zero {d : ℕ} :
    spectralProjector (0 : Fin d → ℝ) = 1 := by simp [spectralProjector]

/-- Entry formula for `spectralProjector` when `k ≠ 0`. -/
theorem spectralProjector_apply_of_ne_zero {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0)
    (α β : Fin d) :
    spectralProjector k α β =
      (if α = β then (1 : ℂ) else 0) -
        ((k α : ℂ) * (k β : ℂ)) / ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ) := by
  classical
  have hmat : spectralProjector k =
      Matrix.of (fun α β ↦
        (if α = β then (1 : ℂ) else 0) -
          ((k α : ℂ) * (k β : ℂ)) / ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ)) := by
    rw [spectralProjector, ite_eq_right hk]
  rw [hmat]; rfl

private theorem spectralProjector_eq_one_sub_vecMulVec {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0) :
    spectralProjector k =
      1 - (((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ))⁻¹ •
        Matrix.vecMulVec (fun α ↦ (k α : ℂ)) (fun β ↦ (k β : ℂ)) := by
  ext α β
  rw [spectralProjector_apply_of_ne_zero hk, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

private theorem sum_sq_pos_of_ne_zero {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0) :
    0 < ∑ γ : Fin d, k γ ^ 2 := by
  have hne : ∃ γ : Fin d, k γ ≠ 0 := by
    by_contra hall; push Not at hall; exact hk (funext hall)
  obtain ⟨γ, hγ⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (k i)) ⟨γ, Finset.mem_univ γ, sq_pos_of_ne_zero hγ⟩

private theorem dotProduct_ofReal_self {d : ℕ} (k : Fin d → ℝ) :
    ((fun α ↦ (k α : ℂ)) ⬝ᵥ fun α ↦ (k α : ℂ)) = ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every projected vector `(spectralProjector k).mulVec v` has zero spectral divergence. -/
theorem spectralDiv_spectralProjector_mulVec {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0)
    (v : Fin d → ℂ) :
    spectralDiv k ((spectralProjector k).mulVec v) = 0 := by
  have hden_ne : ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_sq_pos_of_ne_zero hk).ne'
  let kc : Fin d → ℂ := fun α ↦ (k α : ℂ)
  have hdot : kc ⬝ᵥ (spectralProjector k).mulVec v = 0 := by
    rw [spectralProjector_eq_one_sub_vecMulVec hk, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_ofReal_self,
      smul_eq_mul, smul_eq_mul]
    field_simp [hden_ne]
    ring
  rw [spectralDiv]
  change 2 * ↑Real.pi * Complex.I * (kc ⬝ᵥ (spectralProjector k).mulVec v) = 0
  rw [hdot, mul_zero]

/-- Idempotence `P_k^2 = P_k` of the spectral Leray projector. -/
theorem spectralProjector_mul_self {d : ℕ} (k : Fin d → ℝ) :
    spectralProjector k * spectralProjector k = spectralProjector k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hden_ne : ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sum_sq_pos_of_ne_zero hk).ne'
    let s : ℂ := ((∑ γ : Fin d, k γ ^ 2 : ℝ) : ℂ)⁻¹
    let kc : Fin d → ℂ := fun α ↦ (k α : ℂ)
    have hs_mul : (kc ⬝ᵥ kc) * s = 1 := by
      dsimp [s, kc]; rw [dotProduct_ofReal_self, mul_inv_cancel₀ hden_ne]
    rw [spectralProjector_eq_one_sub_vecMulVec hk]
    change (1 - s • Matrix.vecMulVec kc kc) * (1 - s • Matrix.vecMulVec kc kc) =
      1 - s • Matrix.vecMulVec kc kc
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    have hcoeff : s * s * (kc ⬝ᵥ kc) = s := by
      calc s * s * (kc ⬝ᵥ kc) = s * ((kc ⬝ᵥ kc) * s) := by ring
        _ = s := by rw [hs_mul, mul_one]
    rw [hcoeff]
    abel

/-- Hermitian self-adjointness `P_kᴴ = P_k` of the spectral Leray projector. -/
theorem spectralProjector_conjTranspose {d : ℕ} (k : Fin d → ℝ) :
    (spectralProjector k).conjTranspose = spectralProjector k := by
  by_cases hk : k = 0
  · subst hk; simp
  · ext α β
    rw [Matrix.conjTranspose_apply, spectralProjector_apply_of_ne_zero hk β α,
      spectralProjector_apply_of_ne_zero hk α β]
    simp only [star_sub, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hite : (starRingEnd ℂ) (if β = α then (1 : ℂ) else 0) = if α = β then 1 else 0 := by
      by_cases h : α = β
      · subst h; simp
      · have h' : β ≠ α := Ne.symm h
        simp [h, h']
    rw [hite, mul_comm (k β : ℂ) (k α : ℂ)]

/-- Energy preservation of the normalized projected spectral initial velocity mode. -/
theorem modeEnergy_normalized_spectralProjector {d : ℕ} (k : Fin d → ℝ) (e_k : Fin d → ℂ)
    (a_k : ℂ) {E_k : ℝ} (hE : 0 ≤ E_k) (ha : ‖a_k‖ = Real.sqrt (2 * E_k))
    (hw : (spectralProjector k).mulVec e_k ≠ 0) :
    let w := (spectralProjector k).mulVec e_k
    modeEnergy (fun α ↦ a_k * w α / ↑(Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2))) = E_k := by
  intro w
  have hS_pos : 0 < ∑ β : Fin d, ‖w β‖ ^ 2 := by
    have hne : ∃ β : Fin d, w β ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨β, hβ⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨β, Finset.mem_univ β,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hβ)⟩
  have hsqrt_pos : 0 < Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2) := Real.sqrt_pos.mpr hS_pos
  have hnorm_term : ∀ α : Fin d,
      ‖a_k * w α / ↑(Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2))‖ ^ 2 =
        (‖a_k‖ ^ 2 / (∑ β : Fin d, ‖w β‖ ^ 2)) * ‖w α‖ ^ 2 := by
    intro α
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_pow, mul_pow, Real.sq_sqrt hS_pos.le]
    ring
  rw [modeEnergy]
  simp_rw [hnorm_term, ← Finset.mul_sum]
  rw [div_mul_cancel₀ _ hS_pos.ne', ha, Real.sq_sqrt (by linarith)]
  ring

/-- Spectral divergence-freeness of the normalized projected spectral initial velocity mode. -/
theorem spectralDiv_normalized_spectralProjector {d : ℕ} {k : Fin d → ℝ} (hk : k ≠ 0)
    (e_k : Fin d → ℂ) (a_k : ℂ) :
    let w := (spectralProjector k).mulVec e_k
    spectralDiv k (fun α ↦ a_k * w α / ↑(Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2))) = 0 := by
  intro w
  have hsmul : (fun α ↦ a_k * w α / ↑(Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2))) =
      (a_k / ↑(Real.sqrt (∑ β : Fin d, ‖w β‖ ^ 2))) • w := by
    ext α; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsmul, spectralDiv_smul, spectralDiv_spectralProjector_mulVec hk e_k, mul_zero]

end SpectralInitialization

end Papers.arxiv_2403_18088
