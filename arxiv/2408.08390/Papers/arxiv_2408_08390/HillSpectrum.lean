module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2408_08390.HillEquation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Radius Criterion, Floquet Trichotomy, and Unforced Resonant Locus

This module formalizes the spectral stability characterization of Hill's equation, the Floquet
trajectory boundedness/instability trichotomy, the closed-form unforced ($\epsilon = 0$)
state-transition matrices across oscillatory ($a > 0$), parabolic ($a = 0$), and inverted Kapitza
($a < 0$) regimes, and the resonant locus $a = n^2 / 4$ ($n \in \mathbb{N}$).

## Main declarations

* `spectralRadius_complex_le_one_iff_abs_trace_le_two`,
  `one_lt_spectralRadius_complex_iff_two_lt_abs_trace`, `spectralRadius_hillMonodromy_le_one_iff`,
  `one_lt_spectralRadius_hillMonodromy_iff`, `exists_pos_forall_norm_le_of_abs_trace_lt_two`,
  `exists_exp_growth_of_two_lt_abs_trace`, `trace_hillMonodromy_eq_two_iff`,
  `trace_hillMonodromy_eq_neg_two_iff`: equivalence between unimodular spectral radius at most $1$
  and $|\mathrm{Tr}(M)| \le 2$, and Floquet trajectory boundedness/instability/boundary
  characterizations.
* `hillSTM_eps_zero_of_pos`, `hillSTM_eps_zero_zero`, `hillSTM_eps_zero_of_neg`,
  `trace_hillMonodromy_eps_zero_of_nonneg`, `trace_hillMonodromy_eps_zero_of_neg`,
  `two_lt_trace_hillMonodromy_eps_zero_of_neg`, `trace_hillMonodromy_nat_sq_div_four`,
  `hillMonodromy_nat_sq_div_four_of_pos`, `abs_trace_hillMonodromy_eps_zero_eq_two_iff`,
  `abs_trace_hillMonodromy_eps_zero_lt_two_iff`: closed-form unforced ($\epsilon = 0$)
  state-transition matrices across oscillatory ($a > 0$), parabolic ($a = 0$), and inverted Kapitza
  ($a < 0$) regimes, and characterization of the resonant locus $a = n^2 / 4$ ($n \in \mathbb{N}$).

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-properties}` (Section 3.1, line 148):
  `spectralRadius_hillMonodromy_le_one_iff`, `one_lt_spectralRadius_hillMonodromy_iff`,
  `exists_pos_forall_norm_le_of_abs_trace_lt_two`, `exists_exp_growth_of_two_lt_abs_trace`,
  `trace_hillMonodromy_eq_two_iff`, `trace_hillMonodromy_eq_neg_two_iff`.
* `\label{eq:hill-stability-criterion}` (Section 3.1, lines 152–156):
  `trace_hillMonodromy_eps_zero_of_nonneg`, `trace_hillMonodromy_nat_sq_div_four`,
  `abs_trace_hillMonodromy_eps_zero_eq_two_iff`, `abs_trace_hillMonodromy_eps_zero_lt_two_iff`.

## Formalization Notes

* Section 3.1, line 148 writes that $\det \Theta(t, 0) = 1$ and
  $\bar{\sigma}(\Theta(2\pi, 0)) \le 1$ imply stability iff $\mathrm{Tr}\{\Theta(2\pi, 0)\} = \pm 2$
  (the boundary equality rather than the closed interval inequality
  $|\mathrm{Tr}\{\Theta(2\pi, 0)\}| \le 2$, cf. Table A.1, line 380).
  `spectralRadius_hillMonodromy_le_one_iff` proves the repaired equivalence
  `spectralRadius ℂ ((hillMonodromy p a ε).map (algebraMap ℝ ℂ)) ≤ 1 ↔
  |(hillMonodromy p a ε).trace| ≤ 2` (see also `exists_pos_eps_cos_stable_trace_ne_pm_two` in
  `HillSensitivity.lean`).
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter Polynomial
open scoped Matrix Matrix.Norms.Operator Topology ENNReal NNReal

/-! ### 1. Unimodular Spectral Radius vs. Trace Criterion and Floquet Trajectory Trichotomy -/

private lemma mem_spectrum_complex_map_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Matrix.charpoly_fin_two]
  simp [Polynomial.IsRoot]

/-- For any unimodular $2 \times 2$ real matrix $M$ ($\det M = 1$), the complex spectral radius of
$M$ is at most $1$ if and only if $|\mathrm{Tr}(M)| \le 2$. -/
theorem spectralRadius_complex_le_one_iff_abs_trace_le_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) :
    spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) ≤ 1 ↔ |M.trace| ≤ 2 := by
  rw [spectralRadius_eq_of_unital]
  constructor
  · intro hsr
    have hnorm : ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖z‖ ≤ 1 := by
      intro z hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ 1 := le_trans (le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) z hz) hsr
      exact_mod_cast hle
    by_cases hle : |M.trace| ≤ 2
    · exact hle
    · exfalso
      have hgt : 2 < |M.trace| := not_le.1 hle
      have hdisc : 0 < M.trace ^ 2 - 4 := by
        have hsq : (2 : ℝ) ^ 2 < |M.trace| ^ 2 := sq_lt_sq.2 (by simpa using hgt)
        rw [sq_abs] at hsq
        linarith
      have hsqrt_pos : 0 < Real.sqrt (M.trace ^ 2 - 4) := Real.sqrt_pos.2 hdisc
      have hsqrt_sq : Real.sqrt (M.trace ^ 2 - 4) ^ 2 = M.trace ^ 2 - 4 := Real.sq_sqrt hdisc.le
      rcases lt_abs.1 hgt with hpos | hneg
      · set r : ℝ := (M.trace + Real.sqrt (M.trace ^ 2 - 4)) / 2
        have hr_gt : 1 < r := by dsimp [r]; linarith
        have hr_mem : (r : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
          rw [mem_spectrum_complex_map_iff, hdet]
          exact_mod_cast (show r ^ 2 - M.trace * r + 1 = 0 by dsimp [r]; nlinarith [hsqrt_sq])
        have hr_le := hnorm (r : ℂ) hr_mem
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hr_gt)] at hr_le
        linarith
      · set r : ℝ := (M.trace - Real.sqrt (M.trace ^ 2 - 4)) / 2
        have hr_lt : r < -1 := by dsimp [r]; linarith
        have hr_mem : (r : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
          rw [mem_spectrum_complex_map_iff, hdet]
          exact_mod_cast (show r ^ 2 - M.trace * r + 1 = 0 by dsimp [r]; nlinarith [hsqrt_sq])
        have hr_le := hnorm (r : ℂ) hr_mem
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hr_le
        linarith
  · intro htr
    refine iSup₂_le fun z hz ↦ ?_
    rw [mem_spectrum_complex_map_iff, hdet, Complex.ofReal_one] at hz
    set t := M.trace
    have ht_sq : t ^ 2 ≤ 4 := by
      have hsq : |t| ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.2 (by simpa using htr)
      rw [sq_abs] at hsq
      linarith
    have hdisc_nonneg : 0 ≤ 4 - t ^ 2 := sub_nonneg.2 ht_sq
    set s := Real.sqrt (4 - t ^ 2)
    have hs_sq : s ^ 2 = 4 - t ^ 2 := Real.sq_sqrt hdisc_nonneg
    set ζ₁ : ℂ := ((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
    set ζ₂ : ℂ := ((t / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
    have hfac : (z - ζ₁) * (z - ζ₂) = 0 := by
      calc (z - ζ₁) * (z - ζ₂)
          = z ^ 2 - (t : ℂ) * z + ((((t / 2) ^ 2 + (s / 2) ^ 2 : ℝ) : ℂ)) := by
              dsimp [ζ₁, ζ₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = z ^ 2 - (t : ℂ) * z + 1 := by
              congr 1; exact_mod_cast (show (t / 2) ^ 2 + (s / 2) ^ 2 = 1 by nlinarith [hs_sq])
        _ = 0 := hz
    have hnorm_eq : ‖z‖ = 1 := by
      rcases mul_eq_zero.1 hfac with hz1 | hz2
      · rw [sub_eq_zero.1 hz1, Complex.norm_def]
        have hns : Complex.normSq ζ₁ = 1 := by
          rw [Complex.normSq_apply, show ζ₁.re = t / 2 by simp [ζ₁],
            show ζ₁.im = s / 2 by simp [ζ₁]]
          nlinarith [hs_sq]
        rw [hns, Real.sqrt_one]
      · rw [sub_eq_zero.1 hz2, Complex.norm_def]
        have hns : Complex.normSq ζ₂ = 1 := by
          rw [Complex.normSq_apply, show ζ₂.re = t / 2 by simp [ζ₂],
            show ζ₂.im = -(s / 2) by simp [ζ₂]]
          nlinarith [hs_sq]
        rw [hns, Real.sqrt_one]
    exact_mod_cast hnorm_eq.le

/-- For any unimodular $2 \times 2$ real matrix $M$ ($\det M = 1$), the complex spectral radius of
$M$ exceeds $1$ if and only if $2 < |\mathrm{Tr}(M)|$. -/
theorem one_lt_spectralRadius_complex_iff_two_lt_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) :
    1 < spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) ↔ 2 < |M.trace| := by
  rw [← not_le, spectralRadius_complex_le_one_iff_abs_trace_le_two hdet, not_le]

/-- **Sharp trace stability criterion for Hill's monodromy matrix**: for continuous forcing `p`,
the spectral radius of $\Theta(2\pi, 0; a, \epsilon)$ is at most $1$ if and only if
$|\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}| \le 2$. -/
theorem spectralRadius_hillMonodromy_le_one_iff {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    spectralRadius ℂ ((hillMonodromy p a ε).map (algebraMap ℝ ℂ)) ≤ 1 ↔
      |(hillMonodromy p a ε).trace| ≤ 2 :=
  spectralRadius_complex_le_one_iff_abs_trace_le_two (det_hillMonodromy_eq_one hp a ε)

/-- **Spectral instability criterion for Hill's monodromy matrix**: for continuous forcing `p`, the
spectral radius of $\Theta(2\pi, 0; a, \epsilon)$ exceeds $1$ if and only if
$2 < |\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}|$. -/
theorem one_lt_spectralRadius_hillMonodromy_iff {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    1 < spectralRadius ℂ ((hillMonodromy p a ε).map (algebraMap ℝ ℂ)) ↔
      2 < |(hillMonodromy p a ε).trace| :=
  one_lt_spectralRadius_complex_iff_two_lt_abs_trace (det_hillMonodromy_eq_one hp a ε)

/-- **Elliptic trajectory stability of Hill's equation** ($|\mathrm{Tr}\{\Theta(2\pi, 0)\}| < 2$):
if `p` is continuous and $2\pi$-periodic and $|\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}| < 2$,
then there exists $C > 0$ such that every global solution of $\dot{x} = A(t; a, \epsilon) x$
satisfies $\|x(t)\| \le C \|x(0)\|$ for all $t \in \mathbb{R}$. -/
theorem exists_pos_forall_norm_le_of_abs_trace_lt_two {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) {a ε : ℝ}
    (htr : |(hillMonodromy p a ε).trace| < 2) :
    ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (hillGenerator p a ε t *ᵥ x t) t) →
      ∀ t : ℝ, ‖x t‖ ≤ C * ‖x 0‖ := by
  rw [trace_hillMonodromy_eq_hillDiscriminant] at htr
  exact TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (continuous_hillGenerator hp a ε) Real.two_pi_pos (periodic_hillGenerator hper a ε)
    (by simp [trace_hillGenerator]) htr

/-- **Hyperbolic exponential instability of Hill's equation**
($2 < |\mathrm{Tr}\{\Theta(2\pi, 0)\}|$): if `p` is continuous and $2\pi$-periodic and
$2 < |\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\}|$, then $\dot{x} = A(t; a, \epsilon) x$ admits a
global solution growing exponentially at period multiples $2\pi k$ and unbounded on $[0, \infty)$.
-/
theorem exists_exp_growth_of_two_lt_abs_trace {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) {a ε : ℝ}
    (htr : 2 < |(hillMonodromy p a ε).trace|) :
    ∃ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (hillGenerator p a ε t *ᵥ x t) t) ∧
      (∃ lam > 0, ∃ c > 0, ∀ k : ℕ,
        c * Real.exp (lam * (k * (2 * Real.pi))) ≤ ‖x (k * (2 * Real.pi))‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < ‖x t‖ := by
  rw [trace_hillMonodromy_eq_hillDiscriminant] at htr
  exact TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant
    (continuous_hillGenerator hp a ε) Real.two_pi_pos (periodic_hillGenerator hper a ε)
    (by simp [trace_hillGenerator]) htr

/-- **Periodic stability boundary ($\mathrm{Tr}\{\Theta(2\pi, 0)\} = 2$)**: for continuous
$2\pi$-periodic `p`, $\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\} = 2$ if and only if
$\dot{x} = A(t; a, \epsilon) x$ admits a nonzero $2\pi$-periodic solution. -/
theorem trace_hillMonodromy_eq_two_iff {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) (a ε : ℝ) :
    (hillMonodromy p a ε).trace = 2 ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (hillGenerator p a ε t *ᵥ x t) t) ∧
        Function.Periodic x (2 * Real.pi) := by
  rw [trace_hillMonodromy_eq_hillDiscriminant]
  exact TauCeti.hillDiscriminant_eq_two_iff (continuous_hillGenerator hp a ε)
    (periodic_hillGenerator hper a ε) (by simp [trace_hillGenerator])

/-- **Antiperiodic stability boundary ($\mathrm{Tr}\{\Theta(2\pi, 0)\} = -2$)**: for continuous
$2\pi$-periodic `p`, $\mathrm{Tr}\{\Theta(2\pi, 0; a, \epsilon)\} = -2$ if and only if
$\dot{x} = A(t; a, \epsilon) x$ admits a nonzero $2\pi$-antiperiodic solution
($x(t + 2\pi) = -x(t)$). -/
theorem trace_hillMonodromy_eq_neg_two_iff {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) (a ε : ℝ) :
    (hillMonodromy p a ε).trace = -2 ↔
      ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (hillGenerator p a ε t *ᵥ x t) t) ∧
        ∀ t, x (t + 2 * Real.pi) = -x t := by
  rw [trace_hillMonodromy_eq_hillDiscriminant]
  exact TauCeti.hillDiscriminant_eq_neg_two_iff (continuous_hillGenerator hp a ε)
    (periodic_hillGenerator hper a ε) (by simp [trace_hillGenerator])

/-! ### 2. Unforced ($\epsilon = 0$) Closed-Form Propagator and Resonant Locus $a = n^2 / 4$ -/

private noncomputable def unforcedOscSTM (om Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then Real.cos (om * Δ) else Real.sin (om * Δ) / om
    else
      if j = 0 then -(om * Real.sin (om * Δ)) else Real.cos (om * Δ)

private noncomputable def unforcedZeroSTM (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else Δ) else (if j = 0 then 0 else 1)

private noncomputable def unforcedHypSTM (μ Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then Real.cosh (μ * Δ) else Real.sinh (μ * Δ) / μ
    else
      if j = 0 then μ * Real.sinh (μ * Δ) else Real.cosh (μ * Δ)

private lemma eq_sum_smul_single_finTwo_spec (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

private lemma hasDerivAt_finTwo_of_entries_spec {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h : ∀ i j : Fin 2, HasDerivAt (fun τ ↦ F τ i j) (F' i j) t) :
    HasDerivAt F F' t := by
  have hd : HasDerivAt (fun τ ↦ ∑ i : Fin 2, ∑ j : Fin 2, F τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin 2, ∑ j : Fin 2, F' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _
  rwa [show (fun τ ↦ ∑ i : Fin 2, ∑ j : Fin 2, F τ i j • Matrix.single i j (1 : ℝ)) = F from
    funext fun τ ↦ (eq_sum_smul_single_finTwo_spec (F τ)).symm,
    ← eq_sum_smul_single_finTwo_spec F'] at hd

/-- Closed-form unforced ($\epsilon = 0$) state-transition matrix in the oscillatory regime
$0 < a$: $\Theta(t, s; a, 0)$ is the harmonic-oscillator propagator at frequency
$\omega = \sqrt{a}$. -/
theorem hillSTM_eps_zero_of_pos (p : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (t s : ℝ) :
    hillSTM p t s a 0 = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then Real.cos (Real.sqrt a * (t - s))
        else Real.sin (Real.sqrt a * (t - s)) / Real.sqrt a
      else
        if j = 0 then -(Real.sqrt a * Real.sin (Real.sqrt a * (t - s)))
        else Real.cos (Real.sqrt a * (t - s)) := by
  set om := Real.sqrt a
  have hom_ne : om ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hom_sq : om ^ 2 = a := Real.sq_sqrt ha.le
  have hgen : hillGenerator p a 0 = Matrix.hillCompanionMatrix (fun _ ↦ a) := by
    ext τ i j
    fin_cases i <;> fin_cases j <;> simp
  have hcont : Continuous (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ a)) :=
    Matrix.continuous_hillCompanionMatrix continuous_const
  have hY : ∀ τ, HasDerivAt (fun u ↦ unforcedOscSTM om (u - s))
      (Matrix.hillCompanionMatrix (fun _ ↦ a) τ * unforcedOscSTM om (τ - s)) τ := by
    intro τ
    have hlin : HasDerivAt (fun u ↦ om * (u - s)) om τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul om
    refine hasDerivAt_finTwo_of_entries_spec fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine (hlin.cos).congr_deriv ?_
      simp [unforcedOscSTM, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · refine ((hlin.sin).div_const om).congr_deriv ?_
      simp [unforcedOscSTM, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hom_ne]
    · refine ((hlin.sin.const_mul om).neg).congr_deriv ?_
      simp [unforcedOscSTM, Matrix.mul_apply, Fin.sum_univ_two, ← hom_sq]; ring
    · refine (hlin.cos).congr_deriv ?_
      simp [unforcedOscSTM, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hom_ne]
      rw [hom_sq, mul_comm]
  have heq := TauCeti.eq_linearPropagator_mul hcont hY t s
  have hself : unforcedOscSTM om (s - s) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unforcedOscSTM]
  rw [hself, mul_one] at heq
  rw [hillSTM_def, hgen, ← heq]; rfl

/-- Closed-form unforced ($\epsilon = 0$) state-transition matrix at $a = 0$: the free-particle
shear $\begin{bmatrix} 1 & t - s \\ 0 & 1 \end{bmatrix}$. -/
theorem hillSTM_eps_zero_zero (p : ℝ → ℝ) (t s : ℝ) :
    hillSTM p t s 0 0 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else t - s) else (if j = 0 then 0 else 1) := by
  have hgen : hillGenerator p 0 0 = Matrix.hillCompanionMatrix (fun _ ↦ 0) := by
    ext τ i j; fin_cases i <;> fin_cases j <;> simp
  have hcont : Continuous (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ (0 : ℝ))) :=
    Matrix.continuous_hillCompanionMatrix continuous_const
  have hY : ∀ τ, HasDerivAt (fun u ↦ unforcedZeroSTM (u - s))
      (Matrix.hillCompanionMatrix (fun _ ↦ (0 : ℝ)) τ * unforcedZeroSTM (τ - s)) τ := by
    intro τ
    refine hasDerivAt_finTwo_of_entries_spec fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [unforcedZeroSTM, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const τ (1 : ℝ)
    · simpa [unforcedZeroSTM, Matrix.mul_apply, Fin.sum_univ_two] using
        (hasDerivAt_id τ).sub_const s
    · simpa [unforcedZeroSTM, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const τ (0 : ℝ)
    · simpa [unforcedZeroSTM, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const τ (1 : ℝ)
  have heq := TauCeti.eq_linearPropagator_mul hcont hY t s
  have hself : unforcedZeroSTM (s - s) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unforcedZeroSTM]
  rw [hself, mul_one] at heq
  rw [hillSTM_def, hgen, ← heq]; rfl

/-- Closed-form unforced ($\epsilon = 0$) state-transition matrix in the inverted Kapitza regime
$a < 0$: hyperbolic propagator with growth rate $\mu = \sqrt{-a}$. -/
theorem hillSTM_eps_zero_of_neg (p : ℝ → ℝ) {a : ℝ} (ha : a < 0) (t s : ℝ) :
    hillSTM p t s a 0 = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then Real.cosh (Real.sqrt (-a) * (t - s))
        else Real.sinh (Real.sqrt (-a) * (t - s)) / Real.sqrt (-a)
      else
        if j = 0 then Real.sqrt (-a) * Real.sinh (Real.sqrt (-a) * (t - s))
        else Real.cosh (Real.sqrt (-a) * (t - s)) := by
  have hna : 0 < -a := neg_pos.2 ha
  set μ := Real.sqrt (-a)
  have hμ_ne : μ ≠ 0 := (Real.sqrt_pos.2 hna).ne'
  have hμ_sq : μ ^ 2 = -a := Real.sq_sqrt hna.le
  have hgen : hillGenerator p a 0 = Matrix.hillCompanionMatrix (fun _ ↦ a) := by
    ext τ i j; fin_cases i <;> fin_cases j <;> simp
  have hcont : Continuous (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ a)) :=
    Matrix.continuous_hillCompanionMatrix continuous_const
  have hY : ∀ τ, HasDerivAt (fun u ↦ unforcedHypSTM μ (u - s))
      (Matrix.hillCompanionMatrix (fun _ ↦ a) τ * unforcedHypSTM μ (τ - s)) τ := by
    intro τ
    have hlin : HasDerivAt (fun u ↦ μ * (u - s)) μ τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).const_mul μ
    refine hasDerivAt_finTwo_of_entries_spec fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · refine ((Real.hasDerivAt_cosh _).comp τ hlin).congr_deriv ?_
      simp [unforcedHypSTM, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · refine (((Real.hasDerivAt_sinh _).comp τ hlin).div_const μ).congr_deriv ?_
      simp [unforcedHypSTM, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hμ_ne]
    · refine (((Real.hasDerivAt_sinh _).comp τ hlin).const_mul μ).congr_deriv ?_
      simp [unforcedHypSTM, Matrix.mul_apply, Fin.sum_univ_two, show -a = μ ^ 2 from hμ_sq.symm]
      ring
    · refine ((Real.hasDerivAt_cosh _).comp τ hlin).congr_deriv ?_
      simp [unforcedHypSTM, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hμ_ne]
      rw [hμ_sq]; ring
  have heq := TauCeti.eq_linearPropagator_mul hcont hY t s
  have hself : unforcedHypSTM μ (s - s) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unforcedHypSTM]
  rw [hself, mul_one] at heq
  rw [hillSTM_def, hgen, ← heq]; rfl

/-- Unforced ($\epsilon = 0$) monodromy trace for $0 \le a$:
$\mathrm{Tr}\{\Theta(2\pi, 0; a, 0)\} = 2 \cos(2\pi \sqrt{a})$. -/
theorem trace_hillMonodromy_eps_zero_of_nonneg (p : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (hillMonodromy p a 0).trace = 2 * Real.cos (2 * Real.pi * Real.sqrt a) := by
  rw [hillMonodromy_def]
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [hillSTM_eps_zero_zero, Matrix.trace_fin_two]
    norm_num
  · rw [hillSTM_eps_zero_of_pos p hpos, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, sub_zero, one_ne_zero]
    rw [mul_comm (Real.sqrt a) (2 * Real.pi)]
    ring

/-- Unforced ($\epsilon = 0$) monodromy trace in the inverted Kapitza regime $a < 0$:
$\mathrm{Tr}\{\Theta(2\pi, 0; a, 0)\} = 2 \cosh(2\pi \sqrt{-a})$. -/
theorem trace_hillMonodromy_eps_zero_of_neg (p : ℝ → ℝ) {a : ℝ} (ha : a < 0) :
    (hillMonodromy p a 0).trace = 2 * Real.cosh (2 * Real.pi * Real.sqrt (-a)) := by
  rw [hillMonodromy_def, hillSTM_eps_zero_of_neg p ha, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, sub_zero, one_ne_zero]
  rw [mul_comm (Real.sqrt (-a)) (2 * Real.pi)]
  ring

/-- Every inverted unforced oscillator ($a < 0$, $\epsilon = 0$) has monodromy trace strictly
greater than $2$, so the nominal Kapitza inverted pendulum is exponentially unstable. -/
theorem two_lt_trace_hillMonodromy_eps_zero_of_neg (p : ℝ → ℝ) {a : ℝ} (ha : a < 0) :
    2 < (hillMonodromy p a 0).trace := by
  rw [trace_hillMonodromy_eps_zero_of_neg p ha]
  have hne : 2 * Real.pi * Real.sqrt (-a) ≠ 0 :=
    mul_ne_zero Real.two_pi_pos.ne' (Real.sqrt_pos.2 (neg_pos.2 ha)).ne'
  have hgt : 1 < Real.cosh (2 * Real.pi * Real.sqrt (-a)) := Real.one_lt_cosh.2 hne
  linarith

/-- At the resonant spring constants $a = n^2 / 4$ ($n \in \mathbb{N}$) and $\epsilon = 0$, the
monodromy trace equals $2 (-1)^n$. -/
theorem trace_hillMonodromy_nat_sq_div_four (p : ℝ → ℝ) (n : ℕ) :
    (hillMonodromy p ((n : ℝ) ^ 2 / 4) 0).trace = 2 * (-1 : ℝ) ^ n := by
  have ha : 0 ≤ (n : ℝ) ^ 2 / 4 := by positivity
  rw [trace_hillMonodromy_eps_zero_of_nonneg p ha]
  have hsq : (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity),
    show 2 * Real.pi * ((n : ℝ) / 2) = (n : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]

/-- For every positive integer $n > 0$, the unforced monodromy matrix at $a = n^2 / 4$ is the
signed identity $(-1)^n I_2$. -/
theorem hillMonodromy_nat_sq_div_four_of_pos (p : ℝ → ℝ) {n : ℕ} (hn : 0 < n) :
    hillMonodromy p ((n : ℝ) ^ 2 / 4) 0 = (-1 : ℝ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have ha : 0 < (n : ℝ) ^ 2 / 4 := by positivity
  rw [hillMonodromy_def, hillSTM_eps_zero_of_pos p ha]
  have hsqrt : Real.sqrt ((n : ℝ) ^ 2 / 4) = (n : ℝ) / 2 := by
    rw [show (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hang : Real.sqrt ((n : ℝ) ^ 2 / 4) * (2 * Real.pi - 0) = (n : ℝ) * Real.pi := by
    rw [hsqrt]
    ring
  ext i j
  rw [Matrix.of_apply, hang, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  fin_cases i <;> fin_cases j <;> simp

/-- **Resonant locus characterization at $\epsilon = 0$**: for $0 \le a$, the unforced monodromy
trace lies on the stability boundary $|\mathrm{Tr}\{\Theta(2\pi, 0; a, 0)\}| = 2$ if and only if
$a = n^2 / 4$ for some $n \in \mathbb{N}$. -/
theorem abs_trace_hillMonodromy_eps_zero_eq_two_iff (p : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    |(hillMonodromy p a 0).trace| = 2 ↔ ∃ n : ℕ, a = (n : ℝ) ^ 2 / 4 := by
  constructor
  · intro h
    rw [trace_hillMonodromy_eps_zero_of_nonneg p ha, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    have hcos : |Real.cos (2 * Real.pi * Real.sqrt a)| = 1 := by linarith
    obtain ⟨k, hk⟩ := Real.abs_cos_eq_one_iff.1 hcos
    have hk' : (k : ℝ) = 2 * Real.sqrt a := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    have hk_nonneg : 0 ≤ k := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) := by rw [hk']; positivity
      exact_mod_cast h0
    lift k to ℕ using hk_nonneg
    refine ⟨k, ?_⟩
    have hkn : (k : ℝ) = 2 * Real.sqrt a := by simpa only [Int.cast_natCast] using hk'
    have hsq : ((k : ℝ) / 2) ^ 2 = Real.sqrt a ^ 2 := by
      congr 1
      linarith
    rw [Real.sq_sqrt ha] at hsq
    linarith
  · rintro ⟨n, rfl⟩
    rw [trace_hillMonodromy_nat_sq_div_four, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Strict elliptic stability away from $n^2 / 4$ at $\epsilon = 0$**: for $0 \le a$,
$|\mathrm{Tr}\{\Theta(2\pi, 0; a, 0)\}| < 2$ if and only if $a \ne n^2 / 4$ for all
$n \in \mathbb{N}$. -/
theorem abs_trace_hillMonodromy_eps_zero_lt_two_iff (p : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    |(hillMonodromy p a 0).trace| < 2 ↔ ∀ n : ℕ, a ≠ (n : ℝ) ^ 2 / 4 := by
  have hle : |(hillMonodromy p a 0).trace| ≤ 2 := by
    rw [trace_hillMonodromy_eps_zero_of_nonneg p ha, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (2 * Real.pi * Real.sqrt a)]
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, abs_trace_hillMonodromy_eps_zero_eq_two_iff p ha]
  push Not
  rfl

end Papers.arxiv_2408_08390

end
