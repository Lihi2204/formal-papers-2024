module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stochastic Roots of 3 × 3 Circulant Matrices (`arXiv:2409.11125`, Section 6)

Complete formalization of Section 6 of Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125`:

1. **Parametric 3 × 3 circulant family (`circulantThree`)**:
   - Entries `circulantThreeEntry₁`, `circulantThreeEntry₂`, `circulantThreeEntry₃` and
     `circulantThree s t`, complex Fourier diagonalization
     `T * diag(1, e^{-s+it}, e^{-s-it}) * T⁻¹`, row sums equal to `1`, periodicity in `t`,
     special values `1`, `directedCycle ℝ 3`, `directedCycle ℝ 3 ^ 2`, and the multiplicative law
     `circulantThree s₁ t₁ * circulantThree s₂ t₂ = circulantThree (s₁ + s₂) (t₁ + t₂)`.
2. **Permutation and cycle-shift identities (`lem:A(s,t)permutations`)**:
   - Conjugation by `P₂₃ = 1 ⊕ C_2` negates `t`, and left multiplication by `directedCycle ℝ 3`
     and `directedCycle ℝ 3 ^ 2` shifts `t` by `-2π/3` and `+2π/3`.
3. **Nonnegativity and positive-angle intervals (`lem:hatneg`, `prop:3x3_circ_nng`)**:
   - Sign analysis of `hatGamma s t = 1 + 2 e^{-s} sin t` and characterization of
     `circulantThree s t ∈ rowStochastic ℝ (Fin 3)` via `psiCirc s` and `circulantPosAngleSet s`.
4. **Root sequences `B(c, k)` and floor/ceiling limits (`lem:negative`)**:
   - Real `c`-th roots `circulantThreeRoot s₀ t₀ c k`, floor/ceiling index sequences converging to
     `1`, `directedCycle ℝ 3 ^ 2`, and `directedCycle ℝ 3`, and sign-reflection symmetry of
     `stochasticRootExponents` and `stochasticRootLimits`.
5. **Local angle criterion and infinite divisibility (`lem:function_g`,
   `prop:circ_roots_around_0`, `rem:two sequences`, `lem:c=3q`, `thm:inf_div_circ`)**:
   - Global positivity of `g(z) = 1 - 2 e^{-sz} sin(π/6 + tz)` for `s ≥ √3 t`, characterization
     `1 ∈ stochasticRootLimits (circulantThree s₀ t₀) ↔ Real.sqrt 3 * |t₀| ≤ s₀` across all
     `t₀ ∈ circulantPosAngleSet s₀` (including `t₀ = π`), comparison of `B(c, 0)` and `B(c, -1)`,
     and characterization of `stochasticRootExponents` and `stochasticRootLimits`.
6. **Arbitrarily finely divisible non-infinitely-divisible family (`cor:condition_for_C3` and
   Example 6.11)**:
   - Sufficient cone conditions `Real.sqrt 3 * |t₀ ± 2π/3| ≤ s₀` implying
     `coprimePosNat 3 ⊆ stochasticRootExponents` and `directedCycle ℝ 3` or `directedCycle ℝ 3 ^ 2`
     in `stochasticRootLimits`, instantiated at the concrete witness
     `(s₀, t₀) = (Real.log 2, 2π/3)`.

## Main declarations

* `circulantThreeEntry₁`, `circulantThreeEntry₁_def`, `circulantThreeEntry₂`,
  `circulantThreeEntry₂_def`, `circulantThreeEntry₃`, `circulantThreeEntry₃_def`,
  `circulantThree`, `circulantThree_def`, `circulantThree_mul`, `circulantThree_pow`,
  `circulantThreeOmega`, `circulantThreeOmega_def`, `circulantThreeFourier`,
  `circulantThreeFourier_def`, `circulantThreeFourierInv`, `circulantThreeFourierInv_def`,
  `circulantThree_map_ofReal_eq_conj_diagonal`
* `P₂₃`, `P₂₃_def`, `circulantThree_neg_angle`, `circulantThree_sub_two_pi_div_three`,
  `circulantThree_add_two_pi_div_three`
* `hatGamma`, `hatGamma_def`, `zetaCirc`, `psiCirc`, `circulantPosAngleSet`,
  `forall_Icc_hatGamma_nonneg_iff`, `hatGamma_neg_of_mem_Ioo`,
  `forall_Icc_circulantThree_mem_rowStochastic_iff`,
  `circulantThree_mem_rowStochastic_of_mem_union`
* `circulantThreeRoot`, `circulantThreeRoot_pow`, `circulantFloorIdx`, `circulantCeilIdx`,
  `tendsto_circulantThreeRoot_floorIdx_zero`, `tendsto_circulantThreeRoot_ceilIdx_zero`,
  `tendsto_circulantThreeRoot_floorIdx_two_pi_div_three`,
  `tendsto_circulantThreeRoot_ceilIdx_two_pi_div_three`,
  `tendsto_circulantThreeRoot_floorIdx_neg_two_pi_div_three`,
  `tendsto_circulantThreeRoot_ceilIdx_neg_two_pi_div_three`,
  `stochasticRootExponents_circulantThree_neg_eq`,
  `one_mem_stochasticRootLimits_circulantThree_neg_iff`,
  `directedCycle_mem_stochasticRootLimits_circulantThree_neg_iff`
* `circulantThree_lem_function_g`, `one_mem_stochasticRootLimits_circulantThree_iff`,
  `stochasticRootExponents_circulantThree_eq_posNat`, `circulantThree_rem_two_sequences`,
  `circulantThreeRoot_three_mul`, `circulantThree_thm_inf_div`,
  `circulantThree_thm_inf_div_of_ne_zero`, `P₂₃_mem_stochasticRootLimits_circulantThree_one_zero`
* `circulantThree_cor_condition_for_C3_left`, `circulantThree_cor_condition_for_C3_right`,
  `circulantThree_example_criterion`, `circulantThree_log_two_two_pi_div_three_witness`

## Formalization Notes

1. **Lemma `\ref{lem:hatneg}`(2) sign typo**: In `arXiv:2409.11125`, Lemma `\ref{lem:hatneg}`(2)
   states that $\hat\gamma(s, t) = 1 + 2 e^{-s} \sin t < 0$ for $s < \log 2$ and
   $t \in I_{\pi/2}^-(s) = (\frac{\pi}{2} - \zeta(s), \frac{\pi}{2} + \zeta(s))$. Because
   $\sin(\pi/2) = 1$ whereas $\sin(-\pi/2) = -1$, $\hat\gamma(0, \pi/2) = 3 > 0$
   (`hatGamma_zero_pi_div_two_pos`); the negativity interval on $[-\pi, \pi]$ is
   $I_{-\pi/2}^-(s) = (-\frac{\pi}{2} - \zeta(s), -\frac{\pi}{2} + \zeta(s))$
   (`hatGamma_neg_of_mem_Ioo`).
2. **Boundary cases `(s, t) = (0, 0)` in Lemma `\ref{lem:function_g}` and `t₀ = 0` in Theorem
   `\ref{thm:inf_div_circ}`**: At `(s, t) = (0, 0)`, $g(z) = 0$ identically (`≥ 0` rather than
   `> 0`; strict positivity `0 < g z` holds for all $z > 0$ whenever $(s, t) \neq (0, 0)$ and
   $\sqrt{3} t \le s$). At `t₀ = 0` and $s_0 \ge 0$, $\Gamma(s_0, 0)$ commutes with $P_{23}$ and
   admits the additional transposition limits $\{P_{23}, C_3 P_{23}, C_3^2 P_{23}\}$ in
   $\mathcal{L}_+(\Gamma(s_0, 0))$ (`P₂₃_mem_stochasticRootLimits_circulantThree_one_zero`), while
   $\mathcal{L}_+(\Gamma(s_0, t_0)) = \{I_3, C_3, C_3^2\}$ holds for every
   $t_0 \in I^+(s_0) \setminus \{0\}$ with $s_0 \ge \sqrt{3}|t_0|$
   (`circulantThree_thm_inf_div_of_ne_zero`).
-/

@[expose] public section

open Filter Matrix Polynomial Real
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Parametric 3 × 3 circulant family and multiplicative group law -/

section CirculantThreeDef

/-- First circulant entry function `γ₁(s, t) = 1 + 2 e^{-s} sin(t + π / 2)`. -/
noncomputable def circulantThreeEntry₁ (s t : ℝ) : ℝ :=
  1 + 2 * Real.exp (-s) * Real.sin (t + Real.pi / 2)

/-- Second circulant entry function `γ₂(s, t) = 1 + 2 e^{-s} sin(t - π / 6)`. -/
noncomputable def circulantThreeEntry₂ (s t : ℝ) : ℝ :=
  1 + 2 * Real.exp (-s) * Real.sin (t - Real.pi / 6)

/-- Third circulant entry function `γ₃(s, t) = 1 + 2 e^{-s} sin(-t - π / 6)`. -/
noncomputable def circulantThreeEntry₃ (s t : ℝ) : ℝ :=
  1 + 2 * Real.exp (-s) * Real.sin (-t - Real.pi / 6)

/-- Definitional expansion of `circulantThreeEntry₁`. -/
theorem circulantThreeEntry₁_def (s t : ℝ) :
    circulantThreeEntry₁ s t = 1 + 2 * Real.exp (-s) * Real.sin (t + Real.pi / 2) := rfl

/-- Definitional expansion of `circulantThreeEntry₂`. -/
theorem circulantThreeEntry₂_def (s t : ℝ) :
    circulantThreeEntry₂ s t = 1 + 2 * Real.exp (-s) * Real.sin (t - Real.pi / 6) := rfl

/-- Definitional expansion of `circulantThreeEntry₃`. -/
theorem circulantThreeEntry₃_def (s t : ℝ) :
    circulantThreeEntry₃ s t = 1 + 2 * Real.exp (-s) * Real.sin (-t - Real.pi / 6) := rfl

/-- Parametric 3 × 3 circulant matrix `Γ(s, t)` with eigenvalues `1, e^{-s+it}, e^{-s-it}`. -/
noncomputable def circulantThree (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 : ℝ)⁻¹ • Matrix.of
    ![![circulantThreeEntry₁ s t, circulantThreeEntry₃ s t, circulantThreeEntry₂ s t],
      ![circulantThreeEntry₂ s t, circulantThreeEntry₁ s t, circulantThreeEntry₃ s t],
      ![circulantThreeEntry₃ s t, circulantThreeEntry₂ s t, circulantThreeEntry₁ s t]]

theorem circulantThree_def (s t : ℝ) :
    circulantThree s t =
      (3 : ℝ)⁻¹ • Matrix.of
        ![![circulantThreeEntry₁ s t, circulantThreeEntry₃ s t, circulantThreeEntry₂ s t],
          ![circulantThreeEntry₂ s t, circulantThreeEntry₁ s t, circulantThreeEntry₃ s t],
          ![circulantThreeEntry₃ s t, circulantThreeEntry₂ s t, circulantThreeEntry₁ s t]] := rfl

private lemma sin_add_pi_div_two_eq (t : ℝ) :
    Real.sin (t + Real.pi / 2) = Real.cos t :=
  Real.sin_add_pi_div_two t

private lemma sin_sub_pi_div_six_eq (t : ℝ) :
    Real.sin (t - Real.pi / 6) = (Real.sqrt 3 / 2) * Real.sin t - (1 / 2) * Real.cos t := by
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

private lemma sin_neg_sub_pi_div_six_eq (t : ℝ) :
    Real.sin (-t - Real.pi / 6) = -(Real.sqrt 3 / 2) * Real.sin t - (1 / 2) * Real.cos t := by
  rw [Real.sin_sub, Real.sin_neg, Real.sin_pi_div_six, Real.cos_neg, Real.cos_pi_div_six]
  ring

private lemma circulantThreeEntry₁_eq_cos (s t : ℝ) :
    circulantThreeEntry₁ s t = 1 + 2 * Real.exp (-s) * Real.cos t := by
  rw [circulantThreeEntry₁_def, sin_add_pi_div_two_eq]

private lemma circulantThreeEntry₂_eq_sin_cos (s t : ℝ) :
    circulantThreeEntry₂ s t =
      1 + Real.exp (-s) * (Real.sqrt 3 * Real.sin t - Real.cos t) := by
  rw [circulantThreeEntry₂_def, sin_sub_pi_div_six_eq]
  ring

private lemma circulantThreeEntry₃_eq_sin_cos (s t : ℝ) :
    circulantThreeEntry₃ s t =
      1 + Real.exp (-s) * (-Real.sqrt 3 * Real.sin t - Real.cos t) := by
  rw [circulantThreeEntry₃_def, sin_neg_sub_pi_div_six_eq]
  ring

/-- The three circulant entry functions sum to `3`. -/
theorem circulantThreeEntry_sum (s t : ℝ) :
    circulantThreeEntry₁ s t + circulantThreeEntry₂ s t + circulantThreeEntry₃ s t = 3 := by
  rw [circulantThreeEntry₁_eq_cos, circulantThreeEntry₂_eq_sin_cos,
    circulantThreeEntry₃_eq_sin_cos]
  ring

/-- Every row of `circulantThree s t` sums to `1`. -/
theorem circulantThree_mulVec_one (s t : ℝ) : circulantThree s t *ᵥ 1 = 1 := by
  ext i
  have hsum := circulantThreeEntry_sum s t
  fin_cases i <;>
    · simp [circulantThree_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith

/-- `circulantThree s t` is row-stochastic iff its three defining entries are nonnegative. -/
theorem circulantThree_mem_rowStochastic_iff (s t : ℝ) :
    circulantThree s t ∈ rowStochastic ℝ (Fin 3) ↔
      0 ≤ circulantThreeEntry₁ s t ∧ 0 ≤ circulantThreeEntry₂ s t ∧
        0 ≤ circulantThreeEntry₃ s t := by
  rw [mem_rowStochastic]
  refine ⟨fun ⟨hnn, _⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ ?_, circulantThree_mulVec_one s t⟩⟩
  · have h00 : 0 ≤ circulantThree s t 0 0 := hnn 0 0
    have h02 : 0 ≤ circulantThree s t 0 2 := hnn 0 2
    have h01 : 0 ≤ circulantThree s t 0 1 := hnn 0 1
    simp [circulantThree_def] at h00 h01 h02
    exact ⟨by linarith, by linarith, by linarith⟩
  · fin_cases i <;> fin_cases j <;>
      exact mul_nonneg (by norm_num) (by first | exact h1 | exact h2 | exact h3)

private lemma circulantThreeEntry₁_add_two_pi (s t : ℝ) :
    circulantThreeEntry₁ s (t + 2 * Real.pi) = circulantThreeEntry₁ s t := by
  rw [circulantThreeEntry₁_def, circulantThreeEntry₁_def, add_right_comm, Real.sin_add_two_pi]

private lemma circulantThreeEntry₂_add_two_pi (s t : ℝ) :
    circulantThreeEntry₂ s (t + 2 * Real.pi) = circulantThreeEntry₂ s t := by
  rw [circulantThreeEntry₂_def, circulantThreeEntry₂_def, add_sub_right_comm, Real.sin_add_two_pi]

theorem circulantThreeEntry₃_add_two_pi (s t : ℝ) :
    circulantThreeEntry₃ s (t + 2 * Real.pi) = circulantThreeEntry₃ s t := by
  have harg : -(t + 2 * Real.pi) - Real.pi / 6 = (-t - Real.pi / 6) - 2 * Real.pi := by ring
  rw [circulantThreeEntry₃_def, circulantThreeEntry₃_def, harg, Real.sin_sub_two_pi]

/-- Periodicity of `circulantThree s t` by `2π` in `t`. -/
theorem circulantThree_add_two_pi (s t : ℝ) :
    circulantThree s (t + 2 * Real.pi) = circulantThree s t := by
  simp only [circulantThree_def, circulantThreeEntry₁_add_two_pi,
    circulantThreeEntry₂_add_two_pi, circulantThreeEntry₃_add_two_pi]

/-- Integer-multiple `2π` periodicity of `circulantThree s t` in `t`. -/
theorem circulantThree_add_two_pi_mul_int (s t : ℝ) (k : ℤ) :
    circulantThree s (t + 2 * Real.pi * (k : ℝ)) = circulantThree s t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + 2 * Real.pi * ((k + 1 : ℤ) : ℝ) = (t + 2 * Real.pi * (k : ℝ)) + 2 * Real.pi := by
      push_cast; ring
    push_cast at ih
    rw [h, circulantThree_add_two_pi, ih]
  | pred k ih =>
    have h : t + 2 * Real.pi * ((-k : ℤ) : ℝ) =
        (t + 2 * Real.pi * ((-k - 1 : ℤ) : ℝ)) + 2 * Real.pi := by
      push_cast; ring
    rw [← ih, h, circulantThree_add_two_pi]

private lemma circulantThreeEntry₁_neg (s t : ℝ) :
    circulantThreeEntry₁ s (-t) = circulantThreeEntry₁ s t := by
  rw [circulantThreeEntry₁_eq_cos, circulantThreeEntry₁_eq_cos, Real.cos_neg]

private lemma circulantThreeEntry₂_neg (s t : ℝ) :
    circulantThreeEntry₂ s (-t) = circulantThreeEntry₃ s t := by
  rw [circulantThreeEntry₂_def, circulantThreeEntry₃_def]

theorem circulantThreeEntry₃_neg (s t : ℝ) :
    circulantThreeEntry₃ s (-t) = circulantThreeEntry₂ s t := by
  have h := circulantThreeEntry₂_neg s (-t)
  rw [neg_neg] at h
  exact h.symm

theorem circulantThreeEntry₁_eq_entry₃_sub (s t : ℝ) :
    circulantThreeEntry₁ s t = circulantThreeEntry₃ s (t - 2 * Real.pi / 3) := by
  rw [circulantThreeEntry₁_def, circulantThreeEntry₃_def]
  have harg : -(t - 2 * Real.pi / 3) - Real.pi / 6 = Real.pi - (t + Real.pi / 2) := by ring
  rw [harg, Real.sin_pi_sub]

/-- Multiplicative group law `Γ(s₁, t₁) * Γ(s₂, t₂) = Γ(s₁ + s₂, t₁ + t₂)`. -/
theorem circulantThree_mul (s₁ t₁ s₂ t₂ : ℝ) :
    circulantThree s₁ t₁ * circulantThree s₂ t₂ = circulantThree (s₁ + s₂) (t₁ + t₂) := by
  ext i j
  have hexp : Real.exp (-s₁) * Real.exp (-s₂) = Real.exp (-s₂ + -s₁) := by
    rw [← Real.exp_add]; ring_nf
  have hcos : Real.cos (t₁ + t₂) = Real.cos t₁ * Real.cos t₂ - Real.sin t₁ * Real.sin t₂ :=
    Real.cos_add t₁ t₂
  have hsin : Real.sin (t₁ + t₂) = Real.sin t₁ * Real.cos t₂ + Real.cos t₁ * Real.sin t₂ :=
    Real.sin_add t₁ t₂
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    · simp only [circulantThree_def,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        circulantThreeEntry₁_eq_cos, circulantThreeEntry₂_eq_sin_cos,
        circulantThreeEntry₃_eq_sin_cos, hcos, hsin]
      norm_num
      rw [← hexp]
      ring_nf
      rw [hsq]
      ring

/-- `Γ(0, 0) = I₃`. -/
theorem circulantThree_zero_zero : circulantThree 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circulantThree_def, circulantThreeEntry₁_def, circulantThreeEntry₂_def,
      circulantThreeEntry₃_def] <;> norm_num

/-- Natural-number powers of `Γ(s, t)`: `Γ(s, t) ^ c = Γ(c * s, c * t)`. -/
theorem circulantThree_pow (s t : ℝ) (c : ℕ) :
    circulantThree s t ^ c = circulantThree ((c : ℝ) * s) ((c : ℝ) * t) := by
  induction c with
  | zero => simp [circulantThree_zero_zero]
  | succ c ih =>
    rw [pow_succ, ih, circulantThree_mul]
    push_cast
    ring_nf

private lemma sin_neg_two_pi_div_three_add_pi_div_two :
    Real.sin (-2 * Real.pi / 3 + Real.pi / 2) = -(1 / 2) := by
  rw [show -2 * Real.pi / 3 + Real.pi / 2 = -(Real.pi / 6) by ring,
    Real.sin_neg, Real.sin_pi_div_six]

private lemma sin_two_pi_div_three_sub_pi_div_six :
    Real.sin (-(-2 * Real.pi / 3) - Real.pi / 6) = 1 := by
  rw [show -(-2 * Real.pi / 3) - Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma sin_neg_two_pi_div_three_sub_pi_div_six :
    Real.sin (-2 * Real.pi / 3 - Real.pi / 6) = -(1 / 2) := by
  rw [show -2 * Real.pi / 3 - Real.pi / 6 = -(Real.pi - Real.pi / 6) by ring,
    Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- `Γ(0, -2π / 3) = C₃`. -/
theorem circulantThree_zero_neg_two_pi_div_three :
    circulantThree 0 (-2 * Real.pi / 3) = directedCycle ℝ 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [circulantThree_def, circulantThreeEntry₁_def, circulantThreeEntry₂_def,
        circulantThreeEntry₃_def, directedCycle_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, zero_add]
      rw [sin_neg_two_pi_div_three_add_pi_div_two, sin_two_pi_div_three_sub_pi_div_six,
        sin_neg_two_pi_div_three_sub_pi_div_six]
      norm_num [Nat.ModEq]

/-- `Γ(0, 2π / 3) = C₃ ^ 2`. -/
theorem circulantThree_zero_two_pi_div_three :
    circulantThree 0 (2 * Real.pi / 3) = directedCycle ℝ 3 ^ 2 := by
  calc circulantThree 0 (2 * Real.pi / 3)
      = circulantThree 0 (-2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3) := by ring_nf
    _ = circulantThree 0 (-4 * Real.pi / 3 + 2 * Real.pi) := by ring_nf
    _ = circulantThree 0 (-4 * Real.pi / 3) := circulantThree_add_two_pi 0 _
    _ = circulantThree (0 + 0) (-2 * Real.pi / 3 + -2 * Real.pi / 3) := by ring_nf
    _ = circulantThree 0 (-2 * Real.pi / 3) * circulantThree 0 (-2 * Real.pi / 3) :=
        (circulantThree_mul _ _ _ _).symm
    _ = directedCycle ℝ 3 ^ 2 := by
        rw [circulantThree_zero_neg_two_pi_div_three, sq]

/-- Determinant of `Γ(s, t)` equals `e^{-2s}`. -/
theorem det_circulantThree (s t : ℝ) :
    (circulantThree s t).det = Real.exp (-2 * s) := by
  rw [circulantThree_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    circulantThreeEntry₁_eq_cos, circulantThreeEntry₂_eq_sin_cos, circulantThreeEntry₃_eq_sin_cos]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hexp : Real.exp (-s) ^ 2 = Real.exp (-(s * 2)) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp' : Real.exp (-(s * 2)) = Real.exp (-2 * s) := by ring_nf
  rw [← hexp']
  ring_nf
  simp only [hsq, hexp]
  linear_combination Real.exp (-(s * 2)) * hsc

/-- Continuity of `(s, t) ↦ circulantThree s t`. -/
theorem continuous_circulantThree :
    Continuous (fun p : ℝ × ℝ ↦ circulantThree p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ circulantThreeEntry₁ p.1 p.2) := by
    unfold circulantThreeEntry₁; fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ ↦ circulantThreeEntry₂ p.1 p.2) := by
    unfold circulantThreeEntry₂; fun_prop
  have h3 : Continuous (fun p : ℝ × ℝ ↦ circulantThreeEntry₃ p.1 p.2) := by
    unfold circulantThreeEntry₃; fun_prop
  have hmat : Continuous (fun p : ℝ × ℝ ↦
      (Matrix.of ![![circulantThreeEntry₁ p.1 p.2, circulantThreeEntry₃ p.1 p.2,
          circulantThreeEntry₂ p.1 p.2],
        ![circulantThreeEntry₂ p.1 p.2, circulantThreeEntry₁ p.1 p.2,
          circulantThreeEntry₃ p.1 p.2],
        ![circulantThreeEntry₃ p.1 p.2, circulantThreeEntry₂ p.1 p.2,
          circulantThreeEntry₁ p.1 p.2]] : Matrix (Fin 3) (Fin 3) ℝ)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp <;> assumption
  have hc : Continuous (fun _ : ℝ × ℝ ↦ (3⁻¹ : ℝ)) := continuous_const
  exact hc.smul hmat

end CirculantThreeDef

/-! ### 2. Complex Fourier diagonalization and permutation identities (Lemma 6.1) -/

section FourierAndPermutations

/-- Primitive cube root of unity `ω = exp(2πi / 3)` used in the Fourier matrix `T`. -/
noncomputable def circulantThreeOmega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional expansion of `circulantThreeOmega`. -/
theorem circulantThreeOmega_def :
    circulantThreeOmega = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

/-- Fourier diagonalizing matrix `T` for 3 × 3 circulant matrices. -/
noncomputable def circulantThreeFourier : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![1, 1, 1],
      ![1, circulantThreeOmega ^ 2, circulantThreeOmega],
      ![1, circulantThreeOmega, circulantThreeOmega ^ 2]]

/-- Definitional expansion of `circulantThreeFourier`. -/
theorem circulantThreeFourier_def :
    circulantThreeFourier =
      Matrix.of
        ![![1, 1, 1],
          ![1, circulantThreeOmega ^ 2, circulantThreeOmega],
          ![1, circulantThreeOmega, circulantThreeOmega ^ 2]] := rfl

/-- Explicit inverse `T⁻¹` of `circulantThreeFourier`. -/
noncomputable def circulantThreeFourierInv : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 : ℂ)⁻¹ • Matrix.of
    ![![1, 1, 1],
      ![1, circulantThreeOmega, circulantThreeOmega ^ 2],
      ![1, circulantThreeOmega ^ 2, circulantThreeOmega]]

/-- Definitional expansion of `circulantThreeFourierInv`. -/
theorem circulantThreeFourierInv_def :
    circulantThreeFourierInv =
      (3 : ℂ)⁻¹ • Matrix.of
        ![![1, 1, 1],
          ![1, circulantThreeOmega, circulantThreeOmega ^ 2],
          ![1, circulantThreeOmega ^ 2, circulantThreeOmega]] := rfl

private lemma circulantThreeOmega_cube : circulantThreeOmega ^ 3 = 1 := by
  rw [circulantThreeOmega, ← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma circulantThreeOmega_ne_one : circulantThreeOmega ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [circulantThreeOmega, Complex.exp_im] at him
  have hre : (2 * (Real.pi : ℂ) * Complex.I / 3).re = 0 := by simp
  have him_arg : (2 * (Real.pi : ℂ) * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
  rw [hre, him_arg, Real.exp_zero, one_mul, Complex.one_im] at him
  have hsin : 0 < Real.sin (2 * Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma circulantThreeOmega_sum :
    1 + circulantThreeOmega + circulantThreeOmega ^ 2 = 0 := by
  have hfact :
      (circulantThreeOmega - 1) * (1 + circulantThreeOmega + circulantThreeOmega ^ 2) = 0 := by
    linear_combination circulantThreeOmega_cube
  exact (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr circulantThreeOmega_ne_one)

private lemma circulantThreeFourier_mul_inv :
    circulantThreeFourier * circulantThreeFourierInv = 1 := by
  have h3 := circulantThreeOmega_cube
  have h4 : circulantThreeOmega ^ 4 = circulantThreeOmega := by
    calc circulantThreeOmega ^ 4 = circulantThreeOmega * circulantThreeOmega ^ 3 := by ring
      _ = circulantThreeOmega := by rw [h3, mul_one]
  have hs2 : circulantThreeOmega ^ 2 = -1 - circulantThreeOmega := by
    linear_combination circulantThreeOmega_sum
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [circulantThreeFourier, circulantThreeFourierInv,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.one_apply,
        smul_eq_mul]
      norm_num
      first | done | (ring_nf; simp only [h3, h4, hs2]; ring)

private lemma ofReal_entry₁ (s t : ℝ) :
    ((circulantThreeEntry₁ s t : ℝ) : ℂ) =
      1 + Complex.exp (-s + t * Complex.I) + Complex.exp (-s - t * Complex.I) := by
  rw [circulantThreeEntry₁_eq_cos]
  push_cast
  have h1 : Complex.exp (-(s : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (-(s : ℂ)) * (Complex.cos t + Complex.sin t * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_mul_I]
  have h2 : Complex.exp (-(s : ℂ) - (t : ℂ) * Complex.I) =
      Complex.exp (-(s : ℂ)) * (Complex.cos t - Complex.sin t * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2]
  ring

private lemma ofReal_entry₃ (s t : ℝ) :
    ((circulantThreeEntry₃ s t : ℝ) : ℂ) =
      1 + Complex.exp (-s + t * Complex.I) * circulantThreeOmega +
        Complex.exp (-s - t * Complex.I) * circulantThreeOmega ^ 2 := by
  rw [circulantThreeEntry₃_eq_sin_cos]
  push_cast
  have h1 : Complex.exp (-(s : ℂ) + (t : ℂ) * Complex.I) * circulantThreeOmega =
      Complex.exp (-(s : ℂ)) * Complex.exp (((t + 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [circulantThreeOmega, Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 : Complex.exp (-(s : ℂ) - (t : ℂ) * Complex.I) * circulantThreeOmega ^ 2 =
      Complex.exp (-(s : ℂ)) * Complex.exp (((-(t + 2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    have homega2 : circulantThreeOmega ^ 2 =
        Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [circulantThreeOmega, ← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
          ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [homega2, sub_eq_add_neg, Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_add, Complex.cos_add, Complex.sin_add]
  have hcos : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = -(1 / 2) := by
    have hr : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← Complex.ofReal_cos, hr]; push_cast; ring
  have hsin : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
    have hr : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [← Complex.ofReal_sin, hr]; push_cast; ring
  rw [hcos, hsin]
  ring

private lemma ofReal_entry₂ (s t : ℝ) :
    ((circulantThreeEntry₂ s t : ℝ) : ℂ) =
      1 + Complex.exp (-s + t * Complex.I) * circulantThreeOmega ^ 2 +
        Complex.exp (-s - t * Complex.I) * circulantThreeOmega := by
  have h := ofReal_entry₃ s (-t)
  rw [circulantThreeEntry₃_neg] at h
  rw [h]
  push_cast
  have h1 : -(s : ℂ) + -(t : ℂ) * Complex.I = -(s : ℂ) - (t : ℂ) * Complex.I := by ring
  have h2 : -(s : ℂ) - -(t : ℂ) * Complex.I = -(s : ℂ) + (t : ℂ) * Complex.I := by ring
  rw [h1, h2]
  ring

/-- Complex Fourier diagonalization `Γ(s, t) = T diag(1, e^{-s+it}, e^{-s-it}) T⁻¹`. -/
theorem circulantThree_map_ofReal_eq_conj_diagonal (s t : ℝ) :
    (circulantThree s t).map Complex.ofReal =
      circulantThreeFourier *
        Matrix.diagonal
          ![(1 : ℂ), Complex.exp (-s + t * Complex.I), Complex.exp (-s - t * Complex.I)] *
        circulantThreeFourierInv := by
  have h3 := circulantThreeOmega_cube
  have h4 : circulantThreeOmega ^ 4 = circulantThreeOmega := by
    calc circulantThreeOmega ^ 4 = circulantThreeOmega * circulantThreeOmega ^ 3 := by ring
      _ = circulantThreeOmega := by rw [h3, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [circulantThree_def, circulantThreeFourier, circulantThreeFourierInv,
        Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.diagonal_apply, Fin.sum_univ_three, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      norm_num
      try rw [ofReal_entry₁]
      try rw [ofReal_entry₂]
      try rw [ofReal_entry₃]
      ring_nf
      first | done | simp only [h3, h4, mul_one]

/-- Transposition permutation matrix `P₂₃ = 1 ⊕ C_2` swapping indices `1` and `2`. -/
def P₂₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

/-- Definitional expansion of `P₂₃`. -/
theorem P₂₃_def : P₂₃ = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] := rfl

theorem P₂₃_eq_permMatrix : P₂₃ = (Equiv.swap (1 : Fin 3) 2).permMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P₂₃_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.swap_apply_def]

theorem P₂₃_mul_self : P₂₃ * P₂₃ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P₂₃_def, Matrix.mul_apply, Fin.sum_univ_three]

theorem P₂₃_mem_rowStochastic : P₂₃ ∈ rowStochastic ℝ (Fin 3) := by
  rw [P₂₃_eq_permMatrix]
  exact permMatrix_mem_rowStochastic

theorem P₂₃_conj_directedCycle :
    P₂₃ * directedCycle ℝ 3 * P₂₃ = directedCycle ℝ 3 ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [P₂₃_def, directedCycle_apply, sq, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three]
      norm_num [Nat.ModEq]

/-- Lemma 6.1(1): `Γ(s, -t) = P₂₃ * Γ(s, t) * P₂₃`. -/
theorem circulantThree_neg_angle (s t : ℝ) :
    circulantThree s (-t) = P₂₃ * circulantThree s t * P₂₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circulantThree_def, P₂₃_def, Matrix.mul_apply,
      Fin.sum_univ_three, circulantThreeEntry₁_neg, circulantThreeEntry₂_neg,
      circulantThreeEntry₃_neg]

/-- Lemma 6.1(2): `Γ(s, t - 2π/3) = C₃ * Γ(s, t)`. -/
theorem circulantThree_sub_two_pi_div_three (s t : ℝ) :
    circulantThree s (t - 2 * Real.pi / 3) = directedCycle ℝ 3 * circulantThree s t := by
  rw [← circulantThree_zero_neg_two_pi_div_three, circulantThree_mul]
  ring_nf

/-- Lemma 6.1(3): `Γ(s, t + 2π/3) = C₃^2 * Γ(s, t)`. -/
theorem circulantThree_add_two_pi_div_three (s t : ℝ) :
    circulantThree s (t + 2 * Real.pi / 3) = directedCycle ℝ 3 ^ 2 * circulantThree s t := by
  rw [← circulantThree_zero_two_pi_div_three, circulantThree_mul]
  ring_nf

end FourierAndPermutations

/-! ### 3. Nonnegativity analysis and positive-angle intervals (Lemma 6.2 & Proposition 6.3) -/

section Nonnegativity

/-- Auxiliary function `\hatγ(s, t) = 1 + 2 e^{-s} sin t`. -/
noncomputable def hatGamma (s t : ℝ) : ℝ :=
  1 + 2 * Real.exp (-s) * Real.sin t

/-- Definitional expansion of `hatGamma`. -/
theorem hatGamma_def (s t : ℝ) :
    hatGamma s t = 1 + 2 * Real.exp (-s) * Real.sin t := rfl

/-- Half-width `ζ(s) = π / 2 - arcsin(e^s / 2)` of the negativity interval of `\hatγ(s, ·)`. -/
noncomputable def zetaCirc (s : ℝ) : ℝ :=
  Real.pi / 2 - Real.arcsin (Real.exp s / 2)

/-- Half-width `ψ(s) = -π / 6 + arcsin(e^s / 2)` of each nonnegativity interval of `Γ(s, ·)`. -/
noncomputable def psiCirc (s : ℝ) : ℝ :=
  -Real.pi / 6 + Real.arcsin (Real.exp s / 2)

/-- The set `I^+(s) ⊆ (-π, π]` of angles `t` for which `Γ(s, t)` is row-stochastic. -/
noncomputable def circulantPosAngleSet (s : ℝ) : Set ℝ :=
  {t ∈ Set.Ioc (-Real.pi) Real.pi | circulantThree s t ∈ rowStochastic ℝ (Fin 3)}

theorem mem_circulantPosAngleSet_iff {s t : ℝ} :
    t ∈ circulantPosAngleSet s ↔
      t ∈ Set.Ioc (-Real.pi) Real.pi ∧ circulantThree s t ∈ rowStochastic ℝ (Fin 3) :=
  Iff.rfl

private lemma exp_div_two_mem_Ioo_of_lt_log_two {s : ℝ} (hs : s < Real.log 2) :
    Real.exp s / 2 ∈ Set.Ioo 0 1 := by
  refine ⟨by positivity, ?_⟩
  have hexp : Real.exp s < 2 := by
    calc Real.exp s < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hs
      _ = 2 := Real.exp_log (by norm_num)
  linarith

private lemma arcsin_exp_div_two_mem_Ioo {s : ℝ} (hs : s < Real.log 2) :
    Real.arcsin (Real.exp s / 2) ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hmem := exp_div_two_mem_Ioo_of_lt_log_two hs
  exact ⟨Real.arcsin_pos.mpr hmem.1, Real.arcsin_lt_pi_div_two.mpr hmem.2⟩

/-- Lemma 6.2(1): `\hatγ(s, t) ≥ 0` on `[-π, π]` iff `log 2 ≤ s`. -/
theorem forall_Icc_hatGamma_nonneg_iff (s : ℝ) :
    (∀ t ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ hatGamma s t) ↔ Real.log 2 ≤ s := by
  constructor
  · intro h
    have hneg := h (-(Real.pi / 2))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp only [hatGamma, Real.sin_neg, Real.sin_pi_div_two] at hneg
    have hexp : 2 ≤ Real.exp s := by
      have hmul : 2 * Real.exp (-s) ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_left hmul (Real.exp_pos s).le
      rw [← mul_assoc, mul_comm (Real.exp s) 2, mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one, mul_one] at this
      exact this
    calc Real.log 2 ≤ Real.log (Real.exp s) := Real.log_le_log (by norm_num) hexp
      _ = s := Real.log_exp s
  · intro hs t _
    have hexp : 2 ≤ Real.exp s := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
    have hinv : 2 * Real.exp (-s) ≤ 1 := by
      have h1 : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-s)]
    have hsin : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    unfold hatGamma
    nlinarith [Real.exp_pos (-s)]

/-- Witness for the sign typo in Lemma `\ref{lem:hatneg}`(2): at `s = 0 < log 2` and
`t = π / 2 ∈ (π / 2 - ζ(0), π / 2 + ζ(0))`, `\hatγ(0, π / 2) = 3 > 0`. -/
theorem hatGamma_zero_pi_div_two_pos :
    0 < (Real.log 2) ∧
      Real.pi / 2 ∈ Set.Ioo (Real.pi / 2 - zetaCirc 0) (Real.pi / 2 + zetaCirc 0) ∧
      hatGamma 0 (Real.pi / 2) = 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) by simp [Real.sin_pi_div_six],
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hzeta : zetaCirc 0 = Real.pi / 3 := by
    simp only [zetaCirc, Real.exp_zero, harcsin]
    ring
  refine ⟨hlog, ?_, ?_⟩
  · rw [hzeta]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · simp [hatGamma]
    norm_num

/-- Sharp Lemma 6.2(2): for `s < log 2` and `t ∈ [-π, π]`, `\hatγ(s, t) < 0` iff
`t ∈ (-π / 2 - ζ(s), -π / 2 + ζ(s))`. -/
theorem hatGamma_neg_iff_of_mem_Icc {s t : ℝ} (hs : s < Real.log 2)
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    hatGamma s t < 0 ↔
      t ∈ Set.Ioo (-Real.pi / 2 - zetaCirc s) (-Real.pi / 2 + zetaCirc s) := by
  set a := Real.arcsin (Real.exp s / 2)
  have ha : a ∈ Set.Ioo 0 (Real.pi / 2) := arcsin_exp_div_two_mem_Ioo hs
  have hsin_a : Real.sin a = Real.exp s / 2 :=
    Real.sin_arcsin (by linarith [(exp_div_two_mem_Ioo_of_lt_log_two hs).1])
      (exp_div_two_mem_Ioo_of_lt_log_two hs).2.le
  have hprod : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_equiv : hatGamma s t < 0 ↔ Real.sin t < -Real.sin a := by
    unfold hatGamma
    rw [hsin_a]
    constructor
    · intro h
      have h1 : 2 * Real.exp (-s) * Real.sin t < -1 := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos s)
      have h3 : Real.exp s * (2 * Real.exp (-s) * Real.sin t) = 2 * Real.sin t := by
        calc Real.exp s * (2 * Real.exp (-s) * Real.sin t)
            = 2 * (Real.exp s * Real.exp (-s)) * Real.sin t := by ring
          _ = 2 * Real.sin t := by rw [hprod, mul_one]
      linarith
    · intro h
      have h1 := mul_lt_mul_of_pos_left h (mul_pos zero_lt_two (Real.exp_pos (-s)))
      linarith
  have h_int : Set.Ioo (-Real.pi / 2 - zetaCirc s) (-Real.pi / 2 + zetaCirc s) =
      Set.Ioo (-Real.pi + a) (-a) := by
    ext x
    simp only [Set.mem_Ioo, zetaCirc, a]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [h_equiv, h_int]
  constructor
  · intro hsin
    by_contra hnot
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle | hge
    · have h1 : -Real.sin a ≤ Real.sin t := by
        have hsin_eq : Real.sin t = -Real.sin (t + Real.pi) := by
          rw [Real.sin_add_pi, neg_neg]
        rw [hsin_eq, neg_le_neg_iff]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos])
          ha.2.le (by linarith [hle])
      linarith
    · have h1 : -Real.sin a ≤ Real.sin t := by
        rcases le_or_gt 0 t with ht0 | ht0
        · have hsin_pos : 0 < Real.sin a := by
            rw [hsin_a]; exact (exp_div_two_mem_Ioo_of_lt_log_two hs).1
          have hsin_nonneg : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht.2
          linarith
        · rw [← Real.sin_neg]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.2])
            (by linarith [ht0, Real.pi_pos]) hge
      linarith
  · rintro ⟨h1, h2⟩
    rcases le_total t (-(Real.pi / 2)) with hle | hge
    · have hsin_eq : Real.sin t = -Real.sin (t + Real.pi) := by
        rw [Real.sin_add_pi, neg_neg]
      rw [hsin_eq, neg_lt_neg_iff]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos])
        (by linarith [hle]) (by linarith [h1])
    · rw [← Real.sin_neg]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hge
        (by linarith [ha.1, Real.pi_pos]) h2

/-- Corollary of Lemma 6.2(2): if `s < log 2` and `t ∈ (-π / 2 - ζ(s), -π / 2 + ζ(s))`,
then `\hatγ(s, t) < 0`. -/
theorem hatGamma_neg_of_mem_Ioo {s t : ℝ} (hs : s < Real.log 2)
    (ht : t ∈ Set.Ioo (-Real.pi / 2 - zetaCirc s) (-Real.pi / 2 + zetaCirc s)) :
    hatGamma s t < 0 := by
  have ha := arcsin_exp_div_two_mem_Ioo hs
  have ht_Icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
    simp only [Set.mem_Ioo, zetaCirc] at ht
    exact ⟨by linarith [ht.1, ha.1], by linarith [ht.2, ha.1, Real.pi_pos]⟩
  exact (hatGamma_neg_iff_of_mem_Icc hs ht_Icc).mpr ht

/-- Proposition 6.3(1): `Γ(s, t) ∈ rowStochastic` for all
`t ∈ [-π, π]` iff `log 2 ≤ s`. -/
theorem forall_Icc_circulantThree_mem_rowStochastic_iff (s : ℝ) :
    (∀ t ∈ Set.Icc (-Real.pi) Real.pi, circulantThree s t ∈ rowStochastic ℝ (Fin 3)) ↔
      Real.log 2 ≤ s := by
  constructor
  · intro h
    refine (forall_Icc_hatGamma_nonneg_iff s).mp fun t ht ↦ ?_
    rcases le_or_gt (-(Real.pi / 2)) t with hge | hlt
    · have hmem : t - Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
      have h1 := (h (t - Real.pi / 2) hmem).1 0 0
      simp only [circulantThree_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        smul_eq_mul, circulantThreeEntry₁_def, sub_add_cancel] at h1
      unfold hatGamma
      linarith
    · have hmem : t + 3 * Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
      have h1 := (h (t + 3 * Real.pi / 2) hmem).1 0 0
      have harg : t + 3 * Real.pi / 2 + Real.pi / 2 = t + 2 * Real.pi := by ring
      simp only [circulantThree_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        smul_eq_mul, circulantThreeEntry₁_def, harg, Real.sin_add_two_pi] at h1
      unfold hatGamma
      linarith
  · intro hs t _
    have hnonneg := (forall_Icc_hatGamma_nonneg_iff s).mpr hs
    have hexp : 2 * Real.exp (-s) ≤ 1 := by
      have h0 := hnonneg (-(Real.pi / 2))
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      simp only [hatGamma, Real.sin_neg, Real.sin_pi_div_two] at h0
      linarith
    rw [circulantThree_mem_rowStochastic_iff]
    refine ⟨?_, ?_, ?_⟩
    · unfold circulantThreeEntry₁
      nlinarith [Real.exp_pos (-s), Real.neg_one_le_sin (t + Real.pi / 2)]
    · unfold circulantThreeEntry₂
      nlinarith [Real.exp_pos (-s), Real.neg_one_le_sin (t - Real.pi / 6)]
    · unfold circulantThreeEntry₃
      nlinarith [Real.exp_pos (-s), Real.neg_one_le_sin (-t - Real.pi / 6)]

/-- Proposition 6.3(2): for `s < log 2` and `t ∈ [-π, π]`,
`Γ(s, t)` is row-stochastic iff `t` lies in
`[-ψ(s), ψ(s)] ∪ [2π/3 - ψ(s), 2π/3 + ψ(s)] ∪ [-2π/3 - ψ(s), -2π/3 + ψ(s)]`. -/
theorem circulantThree_mem_rowStochastic_iff_of_lt_log_two {s t : ℝ} (hs : s < Real.log 2)
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    circulantThree s t ∈ rowStochastic ℝ (Fin 3) ↔
      t ∈ Set.Icc (-psiCirc s) (psiCirc s) ∪
        Set.Icc (2 * Real.pi / 3 - psiCirc s) (2 * Real.pi / 3 + psiCirc s) ∪
        Set.Icc (-2 * Real.pi / 3 - psiCirc s) (-2 * Real.pi / 3 + psiCirc s) := by
  set a := Real.arcsin (Real.exp s / 2)
  have ha : a ∈ Set.Ioo 0 (Real.pi / 2) := arcsin_exp_div_two_mem_Ioo hs
  have hpsi : psiCirc s = -Real.pi / 6 + a := rfl
  have hzeta : zetaCirc s = Real.pi / 2 - a := rfl
  have h1_neg : circulantThreeEntry₁ s t < 0 ↔
      t < -2 * Real.pi / 3 - psiCirc s ∨ 2 * Real.pi / 3 + psiCirc s < t := by
    have h1_eq : circulantThreeEntry₁ s t =
        if t ≤ Real.pi / 2 then hatGamma s (t + Real.pi / 2)
        else hatGamma s (t - 3 * Real.pi / 2) := by
      split_ifs with hle
      · rfl
      · simp only [circulantThreeEntry₁_def, hatGamma]
        have : t + Real.pi / 2 = (t - 3 * Real.pi / 2) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi]
    rw [h1_eq]
    split_ifs with hle
    · have hmem : t + Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩
      rw [hatGamma_neg_iff_of_mem_Icc hs hmem]
      simp only [Set.mem_Ioo, hzeta, hpsi]
      constructor
      · intro ⟨_, hhi⟩; left; linarith
      · rintro (hlo | hhi)
        · exact ⟨by linarith [ht.1, ha.1], by linarith⟩
        · exfalso; linarith [ha.1]
    · have hmem : t - 3 * Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
      rw [hatGamma_neg_iff_of_mem_Icc hs hmem]
      simp only [Set.mem_Ioo, hzeta, hpsi]
      constructor
      · intro ⟨hlo, _⟩; right; linarith
      · rintro (hlo | hhi)
        · exfalso; linarith [hle, ha.1, Real.pi_pos]
        · exact ⟨by linarith, by linarith [ht.2, ha.1, Real.pi_pos]⟩
  have h2_neg : circulantThreeEntry₂ s t < 0 ↔
      t ∈ Set.Ioo (-2 * Real.pi / 3 + psiCirc s) (-psiCirc s) := by
    rcases le_or_gt (-5 * Real.pi / 6) t with hge | hlt
    · have hmem : t - Real.pi / 6 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩
      change hatGamma s (t - Real.pi / 6) < 0 ↔ _
      rw [hatGamma_neg_iff_of_mem_Icc hs hmem]
      simp only [Set.mem_Ioo, hzeta, hpsi]
      constructor <;> intro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
    · have hpos : 0 < circulantThreeEntry₂ s t := by
        unfold circulantThreeEntry₂
        have hsin : 0 ≤ Real.sin (t - Real.pi / 6) := by
          have : Real.sin (t - Real.pi / 6) = Real.sin (t + 11 * Real.pi / 6) := by
            have harg : t + 11 * Real.pi / 6 = (t - Real.pi / 6) + 2 * Real.pi := by ring
            rw [harg, Real.sin_add_two_pi]
          rw [this]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
        nlinarith [Real.exp_pos (-s)]
      simp only [Set.mem_Ioo, hpsi]
      exact ⟨fun h ↦ absurd h (not_lt.mpr hpos.le), fun ⟨hlo, _⟩ ↦ absurd hlo (by linarith [ha.1])⟩
  have h3_neg : circulantThreeEntry₃ s t < 0 ↔
      t ∈ Set.Ioo (psiCirc s) (2 * Real.pi / 3 - psiCirc s) := by
    rcases le_or_gt t (5 * Real.pi / 6) with hle | hgt
    · have hmem : -t - Real.pi / 6 ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith, by linarith [ht.1, Real.pi_pos]⟩
      change hatGamma s (-t - Real.pi / 6) < 0 ↔ _
      rw [hatGamma_neg_iff_of_mem_Icc hs hmem]
      simp only [Set.mem_Ioo, hzeta, hpsi]
      constructor <;> intro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
    · have hpos : 0 < circulantThreeEntry₃ s t := by
        unfold circulantThreeEntry₃
        have hsin : 0 ≤ Real.sin (-t - Real.pi / 6) := by
          have : Real.sin (-t - Real.pi / 6) = Real.sin (-t + 11 * Real.pi / 6) := by
            have harg : -t + 11 * Real.pi / 6 = (-t - Real.pi / 6) + 2 * Real.pi := by ring
            rw [harg, Real.sin_add_two_pi]
          rw [this]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith)
        nlinarith [Real.exp_pos (-s)]
      simp only [Set.mem_Ioo, hpsi]
      exact ⟨fun h ↦ absurd h (not_lt.mpr hpos.le), fun ⟨_, hhi⟩ ↦ absurd hhi (by linarith [ha.1])⟩
  rw [circulantThree_mem_rowStochastic_iff]
  have hiff : (0 ≤ circulantThreeEntry₁ s t ∧ 0 ≤ circulantThreeEntry₂ s t ∧
      0 ≤ circulantThreeEntry₃ s t) ↔
      ¬ (circulantThreeEntry₁ s t < 0 ∨ circulantThreeEntry₂ s t < 0 ∨
        circulantThreeEntry₃ s t < 0) := by
    push Not; exact ⟨fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3⟩, fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3⟩⟩
  rw [hiff, h1_neg, h2_neg, h3_neg]
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioo, not_or, not_and_or, not_lt]
  have ha1 := ha.1
  have ha2 := ha.2
  constructor
  · rintro ⟨⟨hc1_lo, hc1_hi⟩, c2, c3⟩
    rcases c2 with hle2 | hge2
    · right; exact ⟨hc1_lo, hle2⟩
    · rcases c3 with hle3 | hge3
      · left; left; exact ⟨hge2, hle3⟩
      · left; right; exact ⟨hge3, hc1_hi⟩
  · rintro ((⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) | ⟨hlo, hhi⟩)
    · exact ⟨⟨by linarith [hpsi], by linarith [hpsi]⟩, Or.inr hlo, Or.inl hhi⟩
    · exact ⟨⟨by linarith [hpsi], hhi⟩, Or.inr (by linarith [hpsi]), Or.inr hlo⟩
    · exact ⟨⟨hlo, by linarith [hpsi]⟩, Or.inl hhi, Or.inl (by linarith [hpsi])⟩

theorem circulantThree_mem_rowStochastic_of_mem_union {s t : ℝ} (hs : s < Real.log 2)
    (ht : t ∈ Set.Icc (-psiCirc s) (psiCirc s) ∪
      Set.Icc (2 * Real.pi / 3 - psiCirc s) (2 * Real.pi / 3 + psiCirc s) ∪
      Set.Icc (-2 * Real.pi / 3 - psiCirc s) (-2 * Real.pi / 3 + psiCirc s)) :
    circulantThree s t ∈ rowStochastic ℝ (Fin 3) := by
  have ha := arcsin_exp_div_two_mem_Ioo hs
  have ht_Icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
    simp only [Set.mem_union, Set.mem_Icc, psiCirc] at ht
    rcases ht with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
      exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  exact (circulantThree_mem_rowStochastic_iff_of_lt_log_two hs ht_Icc).mpr ht

/-- Characterization of `circulantPosAngleSet s` for `log 2 ≤ s`. -/
theorem circulantPosAngleSet_eq_Ioc_of_log_two_le {s : ℝ} (hs : Real.log 2 ≤ s) :
    circulantPosAngleSet s = Set.Ioc (-Real.pi) Real.pi := by
  ext t
  simp only [mem_circulantPosAngleSet_iff, and_iff_left_iff_imp]
  intro ht
  exact (forall_Icc_circulantThree_mem_rowStochastic_iff s).mpr hs t (Set.Ioc_subset_Icc_self ht)

/-- Characterization of `circulantPosAngleSet s` for `s < log 2`. -/
theorem circulantPosAngleSet_eq_union_of_lt_log_two {s : ℝ} (hs : s < Real.log 2) :
    circulantPosAngleSet s =
      Set.Icc (-psiCirc s) (psiCirc s) ∪
        Set.Icc (2 * Real.pi / 3 - psiCirc s) (2 * Real.pi / 3 + psiCirc s) ∪
        Set.Icc (-2 * Real.pi / 3 - psiCirc s) (-2 * Real.pi / 3 + psiCirc s) := by
  have ha := arcsin_exp_div_two_mem_Ioo hs
  ext t
  simp only [mem_circulantPosAngleSet_iff]
  constructor
  · rintro ⟨ht, hst⟩
    exact (circulantThree_mem_rowStochastic_iff_of_lt_log_two hs
      (Set.Ioc_subset_Icc_self ht)).mp hst
  · intro ht
    have hst := circulantThree_mem_rowStochastic_of_mem_union hs ht
    refine ⟨?_, hst⟩
    simp only [Set.mem_union, Set.mem_Icc, psiCirc] at ht
    rcases ht with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
      exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩

/-- For `t ∈ circulantPosAngleSet s` with `t ≠ π`, `-t ∈ circulantPosAngleSet s`. -/
theorem neg_mem_circulantPosAngleSet {s t : ℝ} (ht : t ∈ circulantPosAngleSet s)
    (hne : t ≠ Real.pi) : -t ∈ circulantPosAngleSet s := by
  rw [mem_circulantPosAngleSet_iff] at ht ⊢
  refine ⟨⟨by linarith [lt_of_le_of_ne ht.1.2 hne], by linarith [ht.1.1]⟩, ?_⟩
  rw [circulantThree_neg_angle]
  exact mul_mem (mul_mem P₂₃_mem_rowStochastic ht.2) P₂₃_mem_rowStochastic

end Nonnegativity

/-! ### 4. Root sequences `B(c, k)`, floor/ceiling limits, and sign reflection (Lemma 6.4) -/

section RootSequencesAndReflection

/-- The `k`-th canonical real `c`-th root `B(c, k) = Γ(s₀ / c, (t₀ + 2π k) / c)`. -/
noncomputable def circulantThreeRoot (s₀ t₀ : ℝ) (c : ℕ) (k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  circulantThree (s₀ / (c : ℝ)) ((t₀ + 2 * Real.pi * (k : ℝ)) / (c : ℝ))

theorem circulantThreeRoot_def (s₀ t₀ : ℝ) (c : ℕ) (k : ℤ) :
    circulantThreeRoot s₀ t₀ c k =
      circulantThree (s₀ / (c : ℝ)) ((t₀ + 2 * Real.pi * (k : ℝ)) / (c : ℝ)) := rfl

/-- For `1 ≤ c`, `B(c, k) ^ c = Γ(s₀, t₀)`. -/
theorem circulantThreeRoot_pow {s₀ t₀ : ℝ} {c : ℕ} (hc : 1 ≤ c) (k : ℤ) :
    circulantThreeRoot s₀ t₀ c k ^ c = circulantThree s₀ t₀ := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [circulantThreeRoot_def, circulantThree_pow, mul_div_cancel₀ _ hc_ne,
    mul_div_cancel₀ _ hc_ne, circulantThree_add_two_pi_mul_int]

/-- Floor root index `k_⌊(α, c) = ⌊(c α - t₀) / (2π)⌋`. -/
noncomputable def circulantFloorIdx (t₀ α : ℝ) (c : ℕ) : ℤ :=
  ⌊((c : ℝ) * α - t₀) / (2 * Real.pi)⌋

@[simp, grind =]
theorem circulantFloorIdx_apply (t₀ α : ℝ) (c : ℕ) :
    circulantFloorIdx t₀ α c = ⌊((c : ℝ) * α - t₀) / (2 * Real.pi)⌋ := rfl

/-- Ceiling root index `k_⌈(α, c) = ⌈(c α - t₀) / (2π)⌉`. -/
noncomputable def circulantCeilIdx (t₀ α : ℝ) (c : ℕ) : ℤ :=
  ⌈((c : ℝ) * α - t₀) / (2 * Real.pi)⌉

@[simp, grind =]
theorem circulantCeilIdx_apply (t₀ α : ℝ) (c : ℕ) :
    circulantCeilIdx t₀ α c = ⌈((c : ℝ) * α - t₀) / (2 * Real.pi)⌉ := rfl

private lemma tendsto_approx_angle (t₀ α : ℝ) (k : ℕ → ℤ)
    (hk : ∀ c : ℕ, |((k c : ℝ) - ((c : ℝ) * α - t₀) / (2 * Real.pi))| ≤ 1) :
    Tendsto (fun c : ℕ ↦ (t₀ + 2 * Real.pi * (k c : ℝ)) / (c : ℝ)) atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ε)
  refine ⟨max N 1, fun c hc ↦ ?_⟩
  have hc1 : 1 ≤ c := le_trans (le_max_right N 1) hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hkc := abs_le.mp (hk c)
  have hmul1 : -2 * Real.pi ≤ (k c : ℝ) * (2 * Real.pi) - ((c : ℝ) * α - t₀) := by
    have := mul_le_mul_of_nonneg_right hkc.1 h2pi.le
    rw [sub_mul, div_mul_cancel₀ _ h2pi.ne'] at this
    linarith
  have hmul2 : (k c : ℝ) * (2 * Real.pi) - ((c : ℝ) * α - t₀) ≤ 2 * Real.pi := by
    have := mul_le_mul_of_nonneg_right hkc.2 h2pi.le
    rw [sub_mul, div_mul_cancel₀ _ h2pi.ne'] at this
    linarith
  have habs : |(t₀ + 2 * Real.pi * (k c : ℝ)) / (c : ℝ) - α| ≤ 2 * Real.pi / (c : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hc_pos]
      nlinarith [mul_comm (2 * Real.pi) (k c : ℝ), div_mul_cancel₀ (2 * Real.pi) hc_pos.ne']
    · rw [sub_le_iff_le_add, div_le_iff₀ hc_pos]
      nlinarith [mul_comm (2 * Real.pi) (k c : ℝ), div_mul_cancel₀ (2 * Real.pi) hc_pos.ne']
  have hbound : 2 * Real.pi / (c : ℝ) < ε := by
    rw [div_lt_iff₀ hc_pos]
    have hN_le : (N : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hc)
    have h1 : 2 * Real.pi < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_comm (N : ℝ) ε]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt habs hbound

private lemma tendsto_floor_angle (t₀ α : ℝ) :
    Tendsto (fun c : ℕ ↦ (t₀ + 2 * Real.pi * (circulantFloorIdx t₀ α c : ℝ)) / (c : ℝ))
      atTop (𝓝 α) :=
  tendsto_approx_angle t₀ α (circulantFloorIdx t₀ α) fun c ↦ by
    simp only [circulantFloorIdx_apply]
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith [Int.floor_le (((c : ℝ) * α - t₀) / (2 * Real.pi)),
      Int.lt_floor_add_one (((c : ℝ) * α - t₀) / (2 * Real.pi))]

private lemma tendsto_ceil_angle (t₀ α : ℝ) :
    Tendsto (fun c : ℕ ↦ (t₀ + 2 * Real.pi * (circulantCeilIdx t₀ α c : ℝ)) / (c : ℝ))
      atTop (𝓝 α) :=
  tendsto_approx_angle t₀ α (circulantCeilIdx t₀ α) fun c ↦ by
    simp only [circulantCeilIdx_apply]
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith [Int.le_ceil (((c : ℝ) * α - t₀) / (2 * Real.pi)),
      Int.ceil_lt_add_one (((c : ℝ) * α - t₀) / (2 * Real.pi))]

private lemma tendsto_div_nat_zero (s₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ s₀ / (c : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- General convergence of floor-indexed roots `B(c, k_⌊(α, c))` to `Γ(0, α)`. -/
theorem tendsto_circulantThreeRoot_floorIdx (s₀ t₀ α : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantFloorIdx t₀ α c))
      atTop (𝓝 (circulantThree 0 α)) := by
  have hpair : Tendsto
      (fun c : ℕ ↦ (s₀ / (c : ℝ),
        (t₀ + 2 * Real.pi * (circulantFloorIdx t₀ α c : ℝ)) / (c : ℝ)))
      atTop (𝓝 (0, α)) := by
    rw [nhds_prod_eq]
    exact (tendsto_div_nat_zero s₀).prodMk (tendsto_floor_angle t₀ α)
  convert (continuous_circulantThree.tendsto (0, α)).comp hpair using 1
  simp only [Function.comp_def, circulantThreeRoot]

/-- General convergence of ceiling-indexed roots `B(c, k_⌈(α, c))` to `Γ(0, α)`. -/
theorem tendsto_circulantThreeRoot_ceilIdx (s₀ t₀ α : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantCeilIdx t₀ α c))
      atTop (𝓝 (circulantThree 0 α)) := by
  have hpair : Tendsto
      (fun c : ℕ ↦ (s₀ / (c : ℝ),
        (t₀ + 2 * Real.pi * (circulantCeilIdx t₀ α c : ℝ)) / (c : ℝ)))
      atTop (𝓝 (0, α)) := by
    rw [nhds_prod_eq]
    exact (tendsto_div_nat_zero s₀).prodMk (tendsto_ceil_angle t₀ α)
  convert (continuous_circulantThree.tendsto (0, α)).comp hpair using 1
  simp only [Function.comp_def, circulantThreeRoot]

/-- First limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌊(0, c)) = I₃`. -/
theorem tendsto_circulantThreeRoot_floorIdx_zero (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantFloorIdx t₀ 0 c))
      atTop (𝓝 1) := by
  rw [← circulantThree_zero_zero]
  exact tendsto_circulantThreeRoot_floorIdx s₀ t₀ 0

/-- Second limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌈(0, c)) = I₃`. -/
theorem tendsto_circulantThreeRoot_ceilIdx_zero (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantCeilIdx t₀ 0 c))
      atTop (𝓝 1) := by
  rw [← circulantThree_zero_zero]
  exact tendsto_circulantThreeRoot_ceilIdx s₀ t₀ 0

/-- Third limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌊(2π/3, c)) = C₃ ^ 2`. -/
theorem tendsto_circulantThreeRoot_floorIdx_two_pi_div_three (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantFloorIdx t₀ (2 * Real.pi / 3) c))
      atTop (𝓝 (directedCycle ℝ 3 ^ 2)) := by
  rw [← circulantThree_zero_two_pi_div_three]
  exact tendsto_circulantThreeRoot_floorIdx s₀ t₀ (2 * Real.pi / 3)

/-- Fourth limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌈(2π/3, c)) = C₃ ^ 2`. -/
theorem tendsto_circulantThreeRoot_ceilIdx_two_pi_div_three (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantCeilIdx t₀ (2 * Real.pi / 3) c))
      atTop (𝓝 (directedCycle ℝ 3 ^ 2)) := by
  rw [← circulantThree_zero_two_pi_div_three]
  exact tendsto_circulantThreeRoot_ceilIdx s₀ t₀ (2 * Real.pi / 3)

/-- Fifth limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌊(-2π/3, c)) = C₃`. -/
theorem tendsto_circulantThreeRoot_floorIdx_neg_two_pi_div_three (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantFloorIdx t₀ (-2 * Real.pi / 3) c))
      atTop (𝓝 (directedCycle ℝ 3)) := by
  rw [← circulantThree_zero_neg_two_pi_div_three]
  exact tendsto_circulantThreeRoot_floorIdx s₀ t₀ (-2 * Real.pi / 3)

/-- Sixth limit identity in `\eqref{eq:limits}`: `lim B(c, k_⌈(-2π/3, c)) = C₃`. -/
theorem tendsto_circulantThreeRoot_ceilIdx_neg_two_pi_div_three (s₀ t₀ : ℝ) :
    Tendsto (fun c : ℕ ↦ circulantThreeRoot s₀ t₀ c (circulantCeilIdx t₀ (-2 * Real.pi / 3) c))
      atTop (𝓝 (directedCycle ℝ 3)) := by
  rw [← circulantThree_zero_neg_two_pi_div_three]
  exact tendsto_circulantThreeRoot_ceilIdx s₀ t₀ (-2 * Real.pi / 3)

private lemma circulantThree_neg_eq_reindex (s t : ℝ) :
    circulantThree s (-t) =
      (circulantThree s t).reindex (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, circulantThree_def,
      circulantThreeEntry₁_neg, circulantThreeEntry₂_neg, circulantThreeEntry₃_neg,
      Equiv.swap_apply_def]

private lemma isPermSimilar_circulantThree_neg (s t : ℝ) :
    IsPermSimilar (circulantThree s t) (circulantThree s (-t)) :=
  ⟨Equiv.swap (1 : Fin 3) 2, (circulantThree_neg_eq_reindex s t).symm⟩

private lemma reindex_swap_directedCycle :
    (directedCycle ℝ 3).reindex (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2) =
      directedCycle ℝ 3 ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, directedCycle_apply, Nat.ModEq, sq,
      Matrix.mul_apply, Fin.sum_univ_three, Equiv.swap_apply_def]

/-- Lemma 6.4(1): `P_+(Γ(s₀, t₀)) = P_+(Γ(s₀, -t₀))`. -/
theorem stochasticRootExponents_circulantThree_neg_eq (s₀ t₀ : ℝ) :
    stochasticRootExponents (circulantThree s₀ t₀) =
      stochasticRootExponents (circulantThree s₀ (-t₀)) :=
  isPermSimilar_stochasticRootExponents_eq (isPermSimilar_circulantThree_neg s₀ t₀)

/-- Lemma 6.4(2): `I₃ ∈ L_+(Γ(s₀, t₀)) ↔ I₃ ∈ L_+(Γ(s₀, -t₀))`. -/
theorem one_mem_stochasticRootLimits_circulantThree_neg_iff (s₀ t₀ : ℝ) :
    1 ∈ stochasticRootLimits (circulantThree s₀ t₀) ↔
      1 ∈ stochasticRootLimits (circulantThree s₀ (-t₀)) := by
  rw [circulantThree_neg_eq_reindex,
    ← mem_stochasticRootLimits_reindex_iff (Equiv.swap (1 : Fin 3) 2)]
  simp

/-- Lemma 6.4(3): `C₃ ∈ L_+(Γ(s₀, t₀)) ↔ C₃ ^ 2 ∈ L_+(Γ(s₀, -t₀))`. -/
theorem directedCycle_mem_stochasticRootLimits_circulantThree_neg_iff (s₀ t₀ : ℝ) :
    directedCycle ℝ 3 ∈ stochasticRootLimits (circulantThree s₀ t₀) ↔
      directedCycle ℝ 3 ^ 2 ∈ stochasticRootLimits (circulantThree s₀ (-t₀)) := by
  rw [circulantThree_neg_eq_reindex, ← reindex_swap_directedCycle,
    mem_stochasticRootLimits_reindex_iff]

end RootSequencesAndReflection


end Papers.arxiv_2409_11125
