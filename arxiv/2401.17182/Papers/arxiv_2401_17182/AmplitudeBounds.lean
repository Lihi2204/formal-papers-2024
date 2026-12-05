module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbo Li and Christopher Phillips, "Detailed
   Error Analysis of the HHL Algorithm", arXiv:2401.17182 (v1),
   https://arxiv.org/abs/2401.17182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17182.Circuit

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# QPE Amplitude Formulas, Periodicity, and Decay Bounds

Formalizes Section 3 and Appendices C and D of *Detailed Error Analysis
of the HHL Algorithm* (`arXiv:2401.17182v1` by Xinbo Li and Christopher Phillips):

- The single-variable QPE amplitude function $\alpha(\delta)$ parameterized by clock dimension $T$
  and phase residual $\delta = \lambda_j t_0 - 2\pi k$;
- Even symmetry $\abs{\alpha(-\delta)} = \abs{\alpha(\delta)}$ and $2\pi T$-periodicity
  $\abs{\alpha(\delta + 2\pi T m)} = \abs{\alpha(\delta)}$;
- Closed-form trigonometric expressions for $\alpha(\delta)$ and $\abs{\alpha(\delta)}$ via
  geometric-series summation;
- The inverse-quadratic amplitude decay bound $\abs{\alpha(\delta)} < 8\pi / \delta^2$ on
  $2\pi < \abs{\delta} \le \pi T$ for $T \ge 3$;
- Hyperparameter selection criteria for $t_0$ and $T$ ensuring $R\{\lambda_j\} \subseteq
  R\{\tilde{\lambda}_k\}$ and wrapped-phase tail bounds for $t_0 \le \pi T$.

## Main declarations

- `Papers.arxiv_2401_17182.qpeAmpOfPhase`: QPE amplitude $\alpha(\delta)$ as a function of
  clock dimension $T$ and phase residual $\delta$.
- `Papers.arxiv_2401_17182.qpeAmp_eq_qpeAmpOfPhase`: identification of `cfg.qpeAmp k j` with
  `qpeAmpOfPhase cfg.dimC (cfg.phaseError k j)`.
- `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_neg`,
  `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_add_two_pi_mul`: evenness and $2\pi T$-periodicity
  of `‖qpeAmpOfPhase T δ‖`.
- `Papers.arxiv_2401_17182.qpeAmpOfPhase_eq`, `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_eq`:
  closed-form trigonometric expressions for $\alpha(\delta)$ and $\abs{\alpha(\delta)}$.
- `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_lt`,
  `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_le`: inverse-quadratic tail bound
  `‖qpeAmpOfPhase T δ‖ < 8 * Real.pi / δ ^ 2` for `3 ≤ T` and `2 * Real.pi < |δ| ≤ Real.pi * T`.
- `Papers.arxiv_2401_17182.eigRange_subset_approxEigRange`,
  `Papers.arxiv_2401_17182.abs_phaseError_le_pi_mul_of_le_pi_mul`,
  `Papers.arxiv_2401_17182.norm_qpeAmp_wrapped_lt`: eigenvalue range inclusion and wrapped-phase
  amplitude bounds for $t_0 \le \pi T$.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), and `\label{appd: upper bound of alpha_mag}` (all
  proved under
  standard Lean axioms).

## Formalization Notes

- In `\label{appd: upper bound of alpha_mag}`, `\label{eq: 6th order poly}` writes `√2 / T` on the
  left-hand side of the polynomial inequality in `a = δ / (π T)`; clearing `a^2` from
  `\label{eq: delta and T bounded by constant}` yields `√2 / T^2` (and an additional positive term
  `√2 π^2 / (12 T^4)`). Both the strengthened inequality without that term and the full rational
  inequality hold for `T ≥ 3` and `2 / T < a ≤ 1`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_17182

/-! ### Single-Variable QPE Amplitude, Symmetry, and Periodicity -/

/-- QPE amplitude `α(δ)` as a function of clock register dimension `T` and phase residual `δ`. -/
noncomputable def qpeAmpOfPhase (T : ℕ) (δ : ℝ) : ℂ :=
  ((Real.sqrt 2 / T : ℝ) : ℂ) *
    ∑ τ : Fin T,
      ((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ))

theorem qpeAmpOfPhase_def (T : ℕ) (δ : ℝ) :
    qpeAmpOfPhase T δ =
      ((Real.sqrt 2 / T : ℝ) : ℂ) *
        ∑ τ : Fin T,
          ((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) := by rfl

/-- Identification of the circuit QPE amplitude `cfg.qpeAmp k j` with
`qpeAmpOfPhase cfg.dimC (cfg.phaseError k j)`. -/
@[simp]
theorem qpeAmp_eq_qpeAmpOfPhase (cfg : HHLCircuit) (k : Fin cfg.dimC) (j : Fin cfg.dimI) :
    cfg.qpeAmp k j = qpeAmpOfPhase cfg.dimC (cfg.phaseError k j) := by
  rw [cfg.qpeAmp_def, qpeAmpOfPhase_def]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 2
  have ht₀ : cfg.t₀ ≠ 0 := cfg.ht₀.ne'
  rw [cfg.phaseError_def, cfg.approxEig_def]
  push_cast
  field_simp [ht₀]

/-- Even symmetry of the QPE amplitude magnitude: `‖qpeAmpOfPhase T (-δ)‖ = ‖qpeAmpOfPhase T δ‖`. -/
theorem norm_qpeAmpOfPhase_neg (T : ℕ) (δ : ℝ) :
    ‖qpeAmpOfPhase T (-δ)‖ = ‖qpeAmpOfPhase T δ‖ := by
  have hconj : (starRingEnd ℂ) (qpeAmpOfPhase T δ) = qpeAmpOfPhase T (-δ) := by
    rw [qpeAmpOfPhase_def, qpeAmpOfPhase_def, map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    push_cast
    ring
  rw [← hconj, Complex.norm_conj]

/-- `2π T`-periodicity of the QPE amplitude:
`qpeAmpOfPhase T (δ + 2 * Real.pi * T * m) = qpeAmpOfPhase T δ`. -/
theorem qpeAmpOfPhase_add_two_pi_mul (T : ℕ) (δ : ℝ) (m : ℤ) :
    qpeAmpOfPhase T (δ + 2 * Real.pi * T * m) = qpeAmpOfPhase T δ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [qpeAmpOfPhase]
  · have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    rw [qpeAmpOfPhase_def, qpeAmpOfPhase_def]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have hexp :
        Complex.I * (((δ + 2 * Real.pi * T * m) / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ) =
          Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ) +
            (((m * (τ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast
      field_simp [hT_ne]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `2π T`-periodicity of the QPE amplitude magnitude:
`‖qpeAmpOfPhase T (δ + 2 * Real.pi * T * m)‖ = ‖qpeAmpOfPhase T δ‖`. -/
theorem norm_qpeAmpOfPhase_add_two_pi_mul (T : ℕ) (δ : ℝ) (m : ℤ) :
    ‖qpeAmpOfPhase T (δ + 2 * Real.pi * T * m)‖ = ‖qpeAmpOfPhase T δ‖ := by
  rw [qpeAmpOfPhase_add_two_pi_mul]

/-! ### Closed-Form Trigonometric Expressions -/

private lemma sin_ne_zero_of_neg_pi_lt_of_lt_pi {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi)
    (hx : x ≠ 0) : Real.sin x ≠ 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos' : 0 < -x := by linarith
    have hlt' : -x < Real.pi := by linarith
    have hsin_neg : Real.sin x = -Real.sin (-x) := by rw [Real.sin_neg, neg_neg]
    rw [hsin_neg]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').ne'
  · exact absurd rfl hx
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'

/-- Nonvanishing of the sine denominators `sin((δ ± π) / (2T))` on `π < |δ| ≤ π T` for `T ≥ 2`. -/
theorem sin_phase_div_two_T_ne_zero {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hδ1 : Real.pi < |δ|) (hδ2 : |δ| ≤ Real.pi * T) :
    Real.sin ((δ + Real.pi) / (2 * T)) ≠ 0 ∧ Real.sin ((δ - Real.pi) / (2 * T)) ≠ 0 := by
  have hT_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < 2 * T := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs := abs_le.mp hδ2
  have hlt := lt_abs.mp hδ1
  have hpi_lt_piT : Real.pi < Real.pi * T := by nlinarith
  refine ⟨sin_ne_zero_of_neg_pi_lt_of_lt_pi ?_ ?_ ?_,
    sin_ne_zero_of_neg_pi_lt_of_lt_pi ?_ ?_ ?_⟩
  · rw [lt_div_iff₀ hT_pos]
    linarith
  · rw [div_lt_iff₀ hT_pos]
    linarith
  · intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases hlt with hgt | hlt' <;> linarith
    · linarith
  · rw [lt_div_iff₀ hT_pos]
    linarith
  · rw [div_lt_iff₀ hT_pos]
    linarith
  · intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases hlt with hgt | hlt' <;> linarith
    · linarith

private lemma complex_sin_ofReal_eq (θ : ℝ) :
    ((Real.sin θ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
        (2 * Complex.I) := by
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  field_simp [hI]
  ring

private lemma one_sub_exp_two_mul_I_eq (θ : ℝ) :
    1 - Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
      -2 * Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sin θ : ℝ) : ℂ) := by
  rw [complex_sin_ofReal_eq]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc 1 - Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ))
      = Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) -
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [hexp1, hexp2]
    _ = -2 * Complex.I * Complex.exp (Complex.I * (θ : ℂ)) *
          ((Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
            (2 * Complex.I)) := by
        field_simp [hI]
        ring

private lemma exp_two_mul_I_ne_one {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) ≠ 1 := by
  intro h
  have h1 := one_sub_exp_two_mul_I_eq θ
  rw [h, sub_self] at h1
  have hmul : -2 * Complex.I * Complex.exp (Complex.I * (θ : ℂ)) * ((Real.sin θ : ℝ) : ℂ) = 0 :=
    h1.symm
  simp only [mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self,
    Complex.exp_ne_zero, false_or, Complex.ofReal_eq_zero] at hmul
  exact hsin hmul

/-- Closed-form complex trigonometric expression for `qpeAmpOfPhase T δ`. -/
theorem qpeAmpOfPhase_eq {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hsin1 : Real.sin ((δ + Real.pi) / (2 * T)) ≠ 0)
    (hsin2 : Real.sin ((δ - Real.pi) / (2 * T)) ≠ 0) :
    qpeAmpOfPhase T δ =
      -((Real.sqrt 2 / T : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) *
        ((Real.sin (Real.pi / (2 * T)) * (Real.cos (δ / (2 * T)) * Real.cos (δ / 2)) /
          (Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))) : ℝ) : ℂ) := by
  have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hT_ne_C : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ₁ : ℝ := (δ + Real.pi) / (2 * T)
  let θ₂ : ℝ := (δ - Real.pi) / (2 * T)
  let w₁ : ℂ := Complex.exp (Complex.I * ((2 * θ₁ : ℝ) : ℂ))
  let w₂ : ℂ := Complex.exp (Complex.I * ((2 * θ₂ : ℝ) : ℂ))
  have hw₁_ne : w₁ ≠ 1 := exp_two_mul_I_ne_one hsin1
  have hw₂_ne : w₂ ≠ 1 := exp_two_mul_I_ne_one hsin2
  have hw₁_pow : w₁ ^ T = -Complex.exp (Complex.I * (δ : ℂ)) := by
    dsimp [w₁, θ₁]
    rw [← Complex.exp_nat_mul]
    have harg : (T : ℂ) * (Complex.I * ((2 * ((δ + Real.pi) / (2 * T)) : ℝ) : ℂ)) =
        Complex.I * (δ : ℂ) + Real.pi * Complex.I := by
      push_cast
      field_simp [hT_ne_C]
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hw₂_pow : w₂ ^ T = -Complex.exp (Complex.I * (δ : ℂ)) := by
    dsimp [w₂, θ₂]
    rw [← Complex.exp_nat_mul]
    have harg : (T : ℂ) * (Complex.I * ((2 * ((δ - Real.pi) / (2 * T)) : ℝ) : ℂ)) =
        Complex.I * (δ : ℂ) - Real.pi * Complex.I := by
      push_cast
      field_simp [hT_ne_C]
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have hterm : ∀ τ : Fin T,
      ((Real.sin (Real.pi / T * ((τ : ℝ) + 1 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) =
        (1 / (2 * Complex.I)) *
          (Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) * w₁ ^ (τ : ℕ) -
            Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) * w₂ ^ (τ : ℕ)) := by
    intro τ
    let α : ℝ := Real.pi / T * ((τ : ℝ) + 1 / 2)
    have hexp1 : Complex.exp (Complex.I * (α : ℂ)) *
        Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) * w₁ ^ (τ : ℕ) := by
      dsimp [α, w₁, θ₁]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hT_ne_C]
      ring
    have hexp2 : Complex.exp (-Complex.I * (α : ℂ)) *
        Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) =
        Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) * w₂ ^ (τ : ℕ) := by
      dsimp [α, w₂, θ₂]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hT_ne_C]
      ring
    change ((Real.sin α : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) = _
    rw [complex_sin_ofReal_eq]
    calc ((Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (α : ℂ))) /
            (2 * Complex.I)) *
          Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ))
        = (1 / (2 * Complex.I)) *
            (Complex.exp (Complex.I * (α : ℂ)) *
                Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ)) -
              Complex.exp (-Complex.I * (α : ℂ)) *
                Complex.exp (Complex.I * ((δ / T : ℝ) : ℂ) * ((τ : ℕ) : ℂ))) := by ring
      _ = _ := by rw [hexp1, hexp2]
  have hsum1 : ∑ τ : Fin T, w₁ ^ (τ : ℕ) = (1 + Complex.exp (Complex.I * (δ : ℂ))) / (1 - w₁) := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hw₁_ne, hw₁_pow]
    have hne : (1 : ℂ) - w₁ ≠ 0 := sub_ne_zero.mpr hw₁_ne.symm
    have hne' : w₁ - 1 ≠ 0 := sub_ne_zero.mpr hw₁_ne
    field_simp [hne, hne']
    ring
  have hsum2 : ∑ τ : Fin T, w₂ ^ (τ : ℕ) = (1 + Complex.exp (Complex.I * (δ : ℂ))) / (1 - w₂) := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hw₂_ne, hw₂_pow]
    have hne : (1 : ℂ) - w₂ ≠ 0 := sub_ne_zero.mpr hw₂_ne.symm
    have hne' : w₂ - 1 ≠ 0 := sub_ne_zero.mpr hw₂_ne
    field_simp [hne, hne']
    ring
  have hq₁ : Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) / (1 - w₁) =
      Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) /
        (-2 * Complex.I * ((Real.sin θ₁ : ℝ) : ℂ)) := by
    dsimp [w₁]
    rw [one_sub_exp_two_mul_I_eq]
    have hsin1C : ((Real.sin θ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1
    have hI : (-2 * Complex.I : ℂ) ≠ 0 := by simp
    have hexp_eq : Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ₁ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ₁]
      push_cast
      field_simp [hT_ne_C]
      ring
    rw [hexp_eq]
    have hexp_ne : Complex.exp (Complex.I * (θ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hsin1C, hI, hexp_ne]
  have hq₂ : Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) / (1 - w₂) =
      Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) /
        (-2 * Complex.I * ((Real.sin θ₂ : ℝ) : ℂ)) := by
    dsimp [w₂]
    rw [one_sub_exp_two_mul_I_eq]
    have hsin2C : ((Real.sin θ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin2
    have hI : (-2 * Complex.I : ℂ) ≠ 0 := by simp
    have hexp_eq : Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ₂]
      push_cast
      field_simp [hT_ne_C]
      ring
    rw [hexp_eq]
    have hexp_ne : Complex.exp (Complex.I * (θ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hsin2C, hI, hexp_ne]
  have hcos_half : 1 + Complex.exp (Complex.I * (δ : ℂ)) =
      2 * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) * ((Real.cos (δ / 2) : ℝ) : ℂ) := by
    have hcos : ((Real.cos (δ / 2) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ))) / 2 := by
      have h1 : Complex.I * ((δ / 2 : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      have h2 : -Complex.I * ((δ / 2 : ℝ) : ℂ) = (-((δ / 2 : ℝ) : ℂ)) * Complex.I := by ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos]
      ring
    rw [hcos]
    have hexp1 : Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * (δ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hzero : Complex.I * ((δ / 2 : ℝ) : ℂ) + -Complex.I * ((δ / 2 : ℝ) : ℂ) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    calc 1 + Complex.exp (Complex.I * (δ : ℂ))
        = Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) := by rw [hexp1, hexp2]
      _ = _ := by ring
  have hsin_diff : Real.sin θ₂ - Real.sin θ₁ =
      -2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T)) := by
    have h1 : θ₁ = δ / (2 * T) + Real.pi / (2 * T) := by dsimp [θ₁]; ring
    have h2 : θ₂ = δ / (2 * T) - Real.pi / (2 * T) := by dsimp [θ₂]; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  have hexp_phase : Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hT_ne_C]
    ring
  rw [qpeAmpOfPhase_def]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2]
  have h1 : Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) *
      ((1 + Complex.exp (Complex.I * (δ : ℂ))) / (1 - w₁)) =
      (1 + Complex.exp (Complex.I * (δ : ℂ))) *
        (Complex.exp (Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) / (1 - w₁)) := by ring
  have h2 : Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) *
      ((1 + Complex.exp (Complex.I * (δ : ℂ))) / (1 - w₂)) =
      (1 + Complex.exp (Complex.I * (δ : ℂ))) *
        (Complex.exp (-Complex.I * ((Real.pi / (2 * T) : ℝ) : ℂ)) / (1 - w₂)) := by ring
  rw [h1, h2, hq₁, hq₂, hcos_half]
  have hsin1C : ((Real.sin θ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1
  have hsin2C : ((Real.sin θ₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin2
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hdiffC : ((Real.sin θ₂ : ℝ) : ℂ) - ((Real.sin θ₁ : ℝ) : ℂ) =
      ((-2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hsin_diff]
  calc ((Real.sqrt 2 / T : ℝ) : ℂ) * ((1 / (2 * Complex.I)) *
        ((2 * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) * ((Real.cos (δ / 2) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) /
            (-2 * Complex.I * ((Real.sin θ₁ : ℝ) : ℂ))) -
         (2 * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) * ((Real.cos (δ / 2) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ)) /
            (-2 * Complex.I * ((Real.sin θ₂ : ℝ) : ℂ)))))
      = ((Real.sqrt 2 / T : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((δ / (2 * T) : ℝ) : ℂ))) *
          ((Real.cos (δ / 2) : ℝ) : ℂ) *
          ((((Real.sin θ₂ : ℝ) : ℂ) - ((Real.sin θ₁ : ℝ) : ℂ)) /
            ((-2 * Complex.I ^ 2) * (((Real.sin θ₁ : ℝ) : ℂ) * ((Real.sin θ₂ : ℝ) : ℂ)))) := by
        field_simp [hsin1C, hsin2C, hI]
        ring
    _ = -((Real.sqrt 2 / T : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) *
          ((Real.sin (Real.pi / (2 * T)) * (Real.cos (δ / (2 * T)) * Real.cos (δ / 2)) /
            (Real.sin θ₁ * Real.sin θ₂) : ℝ) : ℂ) := by
        rw [hexp_phase, hdiffC, Complex.I_sq]
        push_cast
        field_simp [hsin1C, hsin2C]

/-- Closed-form magnitude of the QPE amplitude `‖qpeAmpOfPhase T δ‖`. -/
theorem norm_qpeAmpOfPhase_eq {T : ℕ} (hT : 2 ≤ T) {δ : ℝ}
    (hsin1 : Real.sin ((δ + Real.pi) / (2 * T)) ≠ 0)
    (hsin2 : Real.sin ((δ - Real.pi) / (2 * T)) ≠ 0) :
    ‖qpeAmpOfPhase T δ‖ =
      (Real.sqrt 2 / T) * Real.sin (Real.pi / (2 * T)) *
        (|Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| /
          |Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))|) := by
  rw [qpeAmpOfPhase_eq hT hsin1 hsin2, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hexp_norm : ‖Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hcoef_nonneg : 0 ≤ Real.sqrt 2 / T := by positivity
  have hT_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * T)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have hdiv : Real.pi / (2 * (T : ℝ)) ≤ Real.pi / 4 := by
      gcongr
      linarith
    linarith [Real.pi_pos]
  rw [hexp_norm, mul_one, abs_of_nonneg hcoef_nonneg, abs_div, abs_mul (Real.sin _),
    abs_of_nonneg hsin_nonneg]
  ring

/-! ### Appendix C Amplitude Decay Bound (`2π < |δ| ≤ π T`) -/

private lemma poly_ineq_appd_c_of_le {T : ℕ} (hT : 3 ≤ T) {a : ℝ}
    (ha1 : 2 / (T : ℝ) ≤ a) (ha2 : a ≤ 1) :
    Real.sqrt 2 / (T : ℝ) ^ 2 ≤
      -(Real.pi ^ 4 / 384) * a ^ 6 +
        (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 +
        (Real.sqrt 2 - 1) * a ^ 2 := by
  have hs2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_lt : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hT_ge : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT2_ge : (9 : ℝ) ≤ (T : ℝ) ^ 2 := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hT_ge 2
  have hT4_ge : (81 : ℝ) ≤ (T : ℝ) ^ 4 := by
    calc (81 : ℝ) = 3 ^ 4 := by norm_num
      _ ≤ (T : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hT_ge 4
  have hpi2_gt : (9 : ℝ) < Real.pi ^ 2 := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ < Real.pi ^ 2 := pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
  have hpi4_lt : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
  let u : ℝ := a ^ 2
  let u₀ : ℝ := 4 / (T : ℝ) ^ 2
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hu₀_le : u₀ ≤ u := by
    have h1 : (2 / (T : ℝ)) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha1 2
    have h2 : (2 / (T : ℝ)) ^ 2 = u₀ := by dsimp [u₀]; ring
    exact h2 ▸ h1
  have hu_le : u ≤ 1 := by
    have ha0 : 0 ≤ a := le_trans (by positivity) ha1
    have h1 : a ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ ha0 ha2 2
    change u ≤ 1 ^ 2 at h1
    linarith
  have hu₀_lt_one : u₀ < 1 := by
    dsimp [u₀]
    rw [div_lt_one (by positivity)]
    linarith
  let f : ℝ → ℝ := fun x ↦
    -(Real.pi ^ 4 / 384) * x ^ 3 +
      (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * x ^ 2 +
      (Real.sqrt 2 - 1) * x
  have hid : (1 - u₀) * f u - ((1 - u) * f u₀ + (u - u₀) * f 1) =
      (1 - u) * (u - u₀) * (1 - u₀) *
        ((Real.pi ^ 4 / 384) * (1 + u + u₀) - (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2) := by
    dsimp [f]
    ring
  have hconc : 0 ≤ (Real.pi ^ 4 / 384) * (1 + u + u₀) -
      (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 := by
    have h1u : 1 ≤ 1 + u + u₀ := by linarith
    have hpi4_ge : Real.pi ^ 4 / 384 ≤ (Real.pi ^ 4 / 384) * (1 + u + u₀) :=
      le_mul_of_one_le_right (by positivity) h1u
    have hgap : (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 ≤ Real.pi ^ 4 / 384 := by
      have hc : 1 / 8 - Real.sqrt 2 / 12 < 9 / 384 := by linarith
      have hmul : (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 < (9 / 384) * Real.pi ^ 2 :=
        mul_lt_mul_of_pos_right hc (by positivity)
      have hmul2 : (9 / 384) * Real.pi ^ 2 < (Real.pi ^ 2 / 384) * Real.pi ^ 2 := by
        gcongr
      have hpow : (Real.pi ^ 2 / 384) * Real.pi ^ 2 = Real.pi ^ 4 / 384 := by ring
      linarith
    linarith
  have hconv : (1 - u) * f u₀ + (u - u₀) * f 1 ≤ (1 - u₀) * f u := by
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : 0 ≤ u - u₀ := by linarith
    have h3 : 0 ≤ 1 - u₀ := by linarith
    have hprod : 0 ≤ (1 - u) * (u - u₀) * (1 - u₀) *
        ((Real.pi ^ 4 / 384) * (1 + u + u₀) - (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hconc
    linarith [hid]
  have hfu₀ : Real.sqrt 2 / (T : ℝ) ^ 2 ≤ f u₀ := by
    have hrew : f u₀ - Real.sqrt 2 / (T : ℝ) ^ 2 =
        (1 / (T : ℝ) ^ 2) *
          ((3 * Real.sqrt 2 - 4) +
            (2 - 4 * Real.sqrt 2 / 3) * Real.pi ^ 2 / (T : ℝ) ^ 2 -
            (Real.pi ^ 4 / 6) / (T : ℝ) ^ 4) := by
      dsimp [f, u₀]
      field_simp [hT_pos.ne']
      ring
    have hterm1 : (0.2426 : ℝ) < 3 * Real.sqrt 2 - 4 := by linarith
    have hterm2 : 0 ≤ (2 - 4 * Real.sqrt 2 / 3) * Real.pi ^ 2 / (T : ℝ) ^ 2 := by
      have hpos1 : 0 ≤ 2 - 4 * Real.sqrt 2 / 3 := by linarith
      positivity
    have hterm3 : (Real.pi ^ 4 / 6) / (T : ℝ) ^ 4 < 0.2426 := by
      have hdiv : (Real.pi ^ 4 / 6) / (T : ℝ) ^ 4 < ((3.1416 : ℝ) ^ 4 / 6) / 81 := by
        gcongr
      linarith
    have hbrack : 0 ≤ (3 * Real.sqrt 2 - 4) +
        (2 - 4 * Real.sqrt 2 / 3) * Real.pi ^ 2 / (T : ℝ) ^ 2 -
        (Real.pi ^ 4 / 6) / (T : ℝ) ^ 4 := by linarith
    have hdiff : 0 ≤ f u₀ - Real.sqrt 2 / (T : ℝ) ^ 2 := by
      rw [hrew]
      positivity
    linarith
  have hf1 : Real.sqrt 2 / (T : ℝ) ^ 2 ≤ f 1 := by
    have hleft : Real.sqrt 2 / (T : ℝ) ^ 2 < 0.1572 := by
      have hdiv : Real.sqrt 2 / (T : ℝ) ^ 2 < 1.4143 / 9 := by
        gcongr
      linarith
    have hc2 : 0 < 1 / 8 - Real.sqrt 2 / 12 := by linarith
    have hmid : (1 / 8 - Real.sqrt 2 / 12) * 9 < (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 :=
      mul_lt_mul_of_pos_left hpi2_gt hc2
    have hf1_val : f 1 = -(Real.pi ^ 4 / 384) + (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 +
        (Real.sqrt 2 - 1) := by
      dsimp [f]
      ring
    linarith
  have hmin : (1 - u₀) * (Real.sqrt 2 / (T : ℝ) ^ 2) ≤ (1 - u₀) * f u := by
    have h1 : (1 - u) * (Real.sqrt 2 / (T : ℝ) ^ 2) ≤ (1 - u) * f u₀ :=
      mul_le_mul_of_nonneg_left hfu₀ (by linarith)
    have h2 : (u - u₀) * (Real.sqrt 2 / (T : ℝ) ^ 2) ≤ (u - u₀) * f 1 :=
      mul_le_mul_of_nonneg_left hf1 (by linarith)
    have hsum : (1 - u) * (Real.sqrt 2 / (T : ℝ) ^ 2) +
        (u - u₀) * (Real.sqrt 2 / (T : ℝ) ^ 2) = (1 - u₀) * (Real.sqrt 2 / (T : ℝ) ^ 2) := by
      ring
    linarith
  have hfu_eq : f u = -(Real.pi ^ 4 / 384) * a ^ 6 +
      (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 + (Real.sqrt 2 - 1) * a ^ 2 := by
    dsimp [f, u]
    ring
  rw [← hfu_eq]
  exact le_of_mul_le_mul_left hmin (by linarith)

/-- Degree-6 polynomial lower bound in the scaled phase variable `a = δ / (π T)` for `T ≥ 3` and
`2π < δ ≤ π T`. -/
theorem sqrt_two_div_sq_le_poly_of_phase {T : ℕ} (hT : 3 ≤ T) {δ : ℝ}
    (hδ1 : 2 * Real.pi < δ) (hδ2 : δ ≤ Real.pi * T) :
    let a := δ / (Real.pi * T)
    Real.sqrt 2 / (T : ℝ) ^ 2 ≤
      -(Real.pi ^ 4 / 384) * a ^ 6 +
        (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 +
        (Real.sqrt 2 - 1) * a ^ 2 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hpiT_pos : (0 : ℝ) < Real.pi * T := mul_pos Real.pi_pos hT_pos
  have ha1 : 2 / (T : ℝ) ≤ δ / (Real.pi * T) := by
    rw [div_le_div_iff₀ hT_pos hpiT_pos]
    calc 2 * (Real.pi * T) = (2 * Real.pi) * T := by ring
      _ ≤ δ * T := mul_le_mul_of_nonneg_right hδ1.le hT_pos.le
  have ha2 : δ / (Real.pi * T) ≤ 1 := (div_le_one hpiT_pos).mpr hδ2
  exact poly_ineq_appd_c_of_le hT ha1 ha2

private lemma cos_lt_one_sub_sq_div_two_add {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let y : ℝ := x / 2
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hsin := Real.sin_gt_sub_cube hy0
  have hy_sq_le : y ^ 2 ≤ 1 := by
    calc y ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hy0.le hy1 2
      _ = 1 := by norm_num
  have hy_sub_pos : 0 < y - y ^ 3 / 6 := by
    have hfac : y - y ^ 3 / 6 = y * (1 - y ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_pos hy0 (by linarith)
  have hsin_sq : (y - y ^ 3 / 6) ^ 2 < Real.sin y ^ 2 :=
    sq_lt_sq' (by linarith) hsin
  have hcos_eq : Real.cos x = 1 - 2 * Real.sin y ^ 2 := by
    have hx2y : x = 2 * y := by dsimp [y]; ring
    rw [hx2y, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos_eq]
  have hy_poly : 1 - 2 * (y - y ^ 3 / 6) ^ 2 = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152 := by
    dsimp [y]
    ring
  have hx6_pos : 0 < x ^ 6 / 1152 := by positivity
  linarith

private lemma norm_qpeAmpOfPhase_lt_of_pos_of_le {T : ℕ} (hT : 3 ≤ T) {δ : ℝ}
    (hδ1 : 2 * Real.pi ≤ δ) (hδ2 : δ ≤ Real.pi * T) :
    ‖qpeAmpOfPhase T δ‖ < 8 * Real.pi / δ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hT_ge : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hδ_pos : 0 < δ := by linarith
  have hpi_lt_δ : Real.pi < |δ| := by
    rw [abs_of_pos hδ_pos]
    linarith
  have habs_le : |δ| ≤ Real.pi * T := by
    rw [abs_of_pos hδ_pos]
    exact hδ2
  obtain ⟨hsin1, hsin2⟩ := sin_phase_div_two_T_ne_zero (by omega : 2 ≤ T) hpi_lt_δ habs_le
  rw [norm_qpeAmpOfPhase_eq (by omega : 2 ≤ T) hsin1 hsin2]
  have hsin_top : Real.sin (Real.pi / (2 * T)) < Real.pi / (2 * T) :=
    Real.sin_lt (by positivity)
  have hcos_half : |Real.cos (δ / 2)| ≤ 1 := Real.abs_cos_le_one (δ / 2)
  have hcos_small_nonneg : 0 ≤ Real.cos (δ / (2 * T)) := by
    apply Real.cos_nonneg_of_mem_Icc
    refine ⟨by linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < 2 * T)], ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcos_small_lt : Real.cos (δ / (2 * T)) <
      1 - (δ / (2 * T)) ^ 2 / 2 + (δ / (2 * T)) ^ 4 / 24 := by
    apply cos_lt_one_sub_sq_div_two_add (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hpi_le_4 : Real.pi ≤ 4 := by linarith
    calc δ ≤ Real.pi * T := hδ2
      _ ≤ 4 * T := mul_le_mul_of_nonneg_right hpi_le_4 hT_pos.le
      _ = 2 * (2 * (T : ℝ)) := by ring
  have hnum_abs : |Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| ≤ Real.cos (δ / (2 * T)) := by
    rw [abs_mul, abs_of_nonneg hcos_small_nonneg]
    exact mul_le_of_le_one_right hcos_small_nonneg hcos_half
  have hnum_lt : |Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| <
      1 - δ ^ 2 / (8 * (T : ℝ) ^ 2) + δ ^ 4 / (384 * (T : ℝ) ^ 4) := by
    have hpoly : 1 - (δ / (2 * T)) ^ 2 / 2 + (δ / (2 * T)) ^ 4 / 24 =
        1 - δ ^ 2 / (8 * (T : ℝ) ^ 2) + δ ^ 4 / (384 * (T : ℝ) ^ 4) := by ring
    linarith
  let x₁ : ℝ := (δ + Real.pi) / (2 * T)
  let x₂ : ℝ := (δ - Real.pi) / (2 * T)
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx₂_pos : 0 < x₂ := by dsimp [x₂]; apply div_pos <;> linarith
  have hpi2_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_lt hpi.le (by norm_num)
  have hx₁_cube : 0 < x₁ - x₁ ^ 3 / 6 := by
    have hx₁_le : x₁ ≤ 2 * Real.pi / 3 := by
      dsimp [x₁]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul : 3 * Real.pi ≤ Real.pi * T := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hT_ge hpi.le
      linarith
    have hx₁_sq : x₁ ^ 2 < 6 := by
      have hsq : x₁ ^ 2 ≤ (2 * Real.pi / 3) ^ 2 := pow_le_pow_left₀ hx₁_pos.le hx₁_le 2
      have hpow : (2 * Real.pi / 3) ^ 2 = 4 / 9 * Real.pi ^ 2 := by ring
      linarith
    have hfac : x₁ - x₁ ^ 3 / 6 = x₁ * (1 - x₁ ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_pos hx₁_pos (by linarith)
  have hx₂_cube : 0 < x₂ - x₂ ^ 3 / 6 := by
    have hx₂_lt : x₂ < Real.pi / 2 := by
      dsimp [x₂]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hx₂_sq : x₂ ^ 2 < 6 := by
      have hsq : x₂ ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hx₂_lt hx₂_pos.le (by norm_num)
      have hpow : (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 := by ring
      linarith
    have hfac : x₂ - x₂ ^ 3 / 6 = x₂ * (1 - x₂ ^ 2 / 6) := by ring
    rw [hfac]
    exact mul_pos hx₂_pos (by linarith)
  have hsin_x₁ : x₁ - x₁ ^ 3 / 6 < Real.sin x₁ := Real.sin_gt_sub_cube hx₁_pos
  have hsin_x₂ : x₂ - x₂ ^ 3 / 6 < Real.sin x₂ := Real.sin_gt_sub_cube hx₂_pos
  have hden_prod : (x₁ - x₁ ^ 3 / 6) * (x₂ - x₂ ^ 3 / 6) < Real.sin x₁ * Real.sin x₂ :=
    mul_lt_mul'' hsin_x₁ hsin_x₂ hx₁_cube.le hx₂_cube.le
  have hden_abs : (x₁ - x₁ ^ 3 / 6) * (x₂ - x₂ ^ 3 / 6) < |Real.sin x₁ * Real.sin x₂| :=
    lt_of_lt_of_le hden_prod (le_abs_self _)
  have hden_factor : (x₁ - x₁ ^ 3 / 6) * (x₂ - x₂ ^ 3 / 6) =
      (x₁ * x₂) * ((1 - (x₁ ^ 2 / 6 + x₂ ^ 2 / 6)) + (x₁ ^ 2 / 6) * (x₂ ^ 2 / 6)) := by ring
  have hden_ge : (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) *
      (1 - (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2)) ≤ (x₁ - x₁ ^ 3 / 6) * (x₂ - x₂ ^ 3 / 6) := by
    have hx_prod : x₁ * x₂ = (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) := by
      dsimp [x₁, x₂]; ring
    have hx_sum : x₁ ^ 2 / 6 + x₂ ^ 2 / 6 = (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2) := by
      dsimp [x₁, x₂]; ring
    have hx_pos_prod : 0 ≤ (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) :=
      hx_prod ▸ mul_nonneg hx₁_pos.le hx₂_pos.le
    have hx_sq_nonneg : 0 ≤ (x₁ ^ 2 / 6) * (x₂ ^ 2 / 6) := by positivity
    rw [hden_factor, hx_prod, hx_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx_sq_nonneg) hx_pos_prod
  have hδ2_gt_pi2 : Real.pi ^ 2 < δ ^ 2 := by
    have hpi_lt_δ' : Real.pi < δ := by linarith
    exact pow_lt_pow_left₀ hpi_lt_δ' hpi.le (by norm_num)
  have hden_main_pos : 0 < (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) *
      (1 - (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2)) := by
    have hf1 : 0 < (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) :=
      div_pos (sub_pos.mpr hδ2_gt_pi2) (by positivity)
    have hf2 : 0 < 1 - (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      have h1 : δ ^ 2 ≤ (Real.pi * T) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ2 2
      have h2 : (9 : ℝ) ≤ (T : ℝ) ^ 2 := by
        calc (9 : ℝ) = 3 ^ 2 := by norm_num
          _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hT_ge 2
      have h3 : Real.pi ^ 2 ≤ Real.pi ^ 2 * ((T : ℝ) ^ 2 / 9) := by
        have : 1 ≤ (T : ℝ) ^ 2 / 9 := by linarith
        exact le_mul_of_one_le_right (by positivity) this
      have h4 : (Real.pi * T) ^ 2 + Real.pi ^ 2 ≤ (10 / 9 * Real.pi ^ 2) * (T : ℝ) ^ 2 := by
        have hpow : (Real.pi * T) ^ 2 = Real.pi ^ 2 * (T : ℝ) ^ 2 := by ring
        linarith
      have h5 : (10 / 9 * Real.pi ^ 2) * (T : ℝ) ^ 2 < 12 * (T : ℝ) ^ 2 := by
        gcongr
        linarith
      linarith
    exact mul_pos hf1 hf2
  have hden_lt : (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) *
      (1 - (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2)) < |Real.sin x₁ * Real.sin x₂| :=
    lt_of_le_of_lt hden_ge hden_abs
  let N_num : ℝ := 1 - δ ^ 2 / (8 * (T : ℝ) ^ 2) + δ ^ 4 / (384 * (T : ℝ) ^ 4)
  let D_den : ℝ := 1 - Real.pi ^ 2 / δ ^ 2 - δ ^ 2 / (12 * (T : ℝ) ^ 2) +
    Real.pi ^ 4 / (12 * δ ^ 2 * (T : ℝ) ^ 2)
  have hden_rew : (δ ^ 2 - Real.pi ^ 2) / (4 * (T : ℝ) ^ 2) *
      (1 - (δ ^ 2 + Real.pi ^ 2) / (12 * (T : ℝ) ^ 2)) = (δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den := by
    dsimp [D_den]
    field_simp [hδ_pos.ne', hT_pos.ne']
    ring
  have hD_pos : 0 < D_den := by
    have hmul_pos : 0 < (δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den := hden_rew ▸ hden_main_pos
    exact pos_of_mul_pos_right hmul_pos (by positivity)
  have hpoly_ratio : N_num ≤ Real.sqrt 2 * D_den := by
    let a : ℝ := δ / (Real.pi * T)
    have ha1 : 2 / (T : ℝ) ≤ a := by
      dsimp [a]
      rw [div_le_div_iff₀ hT_pos (by positivity)]
      calc 2 * (Real.pi * T) = (2 * Real.pi) * T := by ring
        _ ≤ δ * T := mul_le_mul_of_nonneg_right hδ1 hT_pos.le
    have ha2 : a ≤ 1 := by
      dsimp [a]
      rw [div_le_one (by positivity)]
      exact hδ2
    have hpoly := poly_ineq_appd_c_of_le hT ha1 ha2
    have hmul_a2 : Real.sqrt 2 / (T : ℝ) ^ 2 ≤
        -(Real.pi ^ 4 / 384) * a ^ 6 +
          (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 +
          (Real.sqrt 2 - 1) * a ^ 2 +
          Real.sqrt 2 * Real.pi ^ 2 / (12 * (T : ℝ) ^ 4) := by
      have hextra : 0 ≤ Real.sqrt 2 * Real.pi ^ 2 / (12 * (T : ℝ) ^ 4) := by positivity
      linarith
    have hdiv_a2 : Real.sqrt 2 * D_den - N_num =
        (1 / a ^ 2) *
          ((-(Real.pi ^ 4 / 384) * a ^ 6 +
            (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 +
            (Real.sqrt 2 - 1) * a ^ 2 +
            Real.sqrt 2 * Real.pi ^ 2 / (12 * (T : ℝ) ^ 4)) -
            Real.sqrt 2 / (T : ℝ) ^ 2) := by
      dsimp [D_den, N_num, a]
      field_simp [hδ_pos.ne', hT_pos.ne', hpi.ne']
      ring
    have hdiff_nonneg : 0 ≤ Real.sqrt 2 * D_den - N_num := by
      rw [hdiv_a2]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hmul_a2)
    linarith
  have hN_pos : 0 < N_num := lt_of_le_of_lt (abs_nonneg _) hnum_lt
  have hfrac_lt : |Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| /
      |Real.sin x₁ * Real.sin x₂| <
      N_num / ((δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den) := by
    have h1 : |Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| / |Real.sin x₁ * Real.sin x₂| <
        N_num / |Real.sin x₁ * Real.sin x₂| :=
      div_lt_div_of_pos_right hnum_lt (lt_trans hden_main_pos hden_lt)
    have h2 : N_num / |Real.sin x₁ * Real.sin x₂| <
        N_num / ((δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den) :=
      div_lt_div_of_pos_left hN_pos (hden_rew ▸ hden_main_pos) (hden_rew ▸ hden_lt)
    exact lt_trans h1 h2
  have hpref_lt : (Real.sqrt 2 / T) * Real.sin (Real.pi / (2 * T)) <
      (Real.sqrt 2 / T) * (Real.pi / (2 * T)) :=
    mul_lt_mul_of_pos_left hsin_top (by positivity)
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (2 * T)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have hdiv : Real.pi / (2 * (T : ℝ)) ≤ Real.pi / 6 := by
      gcongr
      linarith
    linarith
  have hfrac_nonneg : 0 ≤ |Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| /
      |Real.sin x₁ * Real.sin x₂| := by positivity
  have hcomb : (Real.sqrt 2 / T) * Real.sin (Real.pi / (2 * T)) *
      (|Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| / |Real.sin x₁ * Real.sin x₂|) <
      ((Real.sqrt 2 / T) * (Real.pi / (2 * T))) *
        (N_num / ((δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den)) :=
    mul_lt_mul'' hpref_lt hfrac_lt (by positivity) hfrac_nonneg
  have hsimpl : ((Real.sqrt 2 / T) * (Real.pi / (2 * T))) *
      (N_num / ((δ ^ 2 / (4 * (T : ℝ) ^ 2)) * D_den)) =
      (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * (N_num / D_den) := by
    field_simp [hT_pos.ne', hδ_pos.ne', hD_pos.ne']
    ring
  have hratio_le : N_num / D_den ≤ Real.sqrt 2 := (div_le_iff₀ hD_pos).mpr hpoly_ratio
  have hfour_pi : (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * (N_num / D_den) ≤
      4 * Real.pi / δ ^ 2 := by
    have h1 : (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * (N_num / D_den) ≤
        (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have h2 : (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * Real.sqrt 2 = 4 * Real.pi / δ ^ 2 := by
      calc (2 * Real.sqrt 2 * Real.pi / δ ^ 2) * Real.sqrt 2
          = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.pi / δ ^ 2 := by ring
        _ = 2 * 2 * Real.pi / δ ^ 2 := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 4 * Real.pi / δ ^ 2 := by ring
    linarith
  have height_pi : 4 * Real.pi / δ ^ 2 < 8 * Real.pi / δ ^ 2 := by
    gcongr
    linarith
  change (Real.sqrt 2 / T) * Real.sin (Real.pi / (2 * T)) *
      (|Real.cos (δ / (2 * T)) * Real.cos (δ / 2)| / |Real.sin x₁ * Real.sin x₂|) <
      8 * Real.pi / δ ^ 2
  linarith

/-- Inverse-quadratic upper bound `‖qpeAmpOfPhase T δ‖ < 8 * Real.pi / δ ^ 2` for `T ≥ 3` and
`2 * Real.pi < |δ| ≤ Real.pi * T`. -/
theorem norm_qpeAmpOfPhase_lt {T : ℕ} (hT : 3 ≤ T) {δ : ℝ}
    (hδ1 : 2 * Real.pi < |δ|) (hδ2 : |δ| ≤ Real.pi * T) :
    ‖qpeAmpOfPhase T δ‖ < 8 * Real.pi / δ ^ 2 := by
  rcases le_total 0 δ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hδ1 hδ2
    exact norm_qpeAmpOfPhase_lt_of_pos_of_le hT hδ1.le hδ2
  · rw [abs_of_nonpos hnonpos] at hδ1 hδ2
    rw [← norm_qpeAmpOfPhase_neg T δ]
    have hsq : (-δ) ^ 2 = δ ^ 2 := by ring
    rw [← hsq]
    exact norm_qpeAmpOfPhase_lt_of_pos_of_le hT hδ1.le hδ2

/-- Non-strict inverse-quadratic upper bound `‖qpeAmpOfPhase T δ‖ ≤ 8 * Real.pi / δ ^ 2` for
`T ≥ 3` and `2 * Real.pi ≤ |δ| ≤ Real.pi * T`. -/
theorem norm_qpeAmpOfPhase_le {T : ℕ} (hT : 3 ≤ T) {δ : ℝ}
    (hδ1 : 2 * Real.pi ≤ |δ|) (hδ2 : |δ| ≤ Real.pi * T) :
    ‖qpeAmpOfPhase T δ‖ ≤ 8 * Real.pi / δ ^ 2 := by
  rcases le_total 0 δ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hδ1 hδ2
    exact (norm_qpeAmpOfPhase_lt_of_pos_of_le hT hδ1 hδ2).le
  · rw [abs_of_nonpos hnonpos] at hδ1 hδ2
    rw [← norm_qpeAmpOfPhase_neg T δ]
    have hsq : (-δ) ^ 2 = δ ^ 2 := by ring
    rw [← hsq]
    exact (norm_qpeAmpOfPhase_lt_of_pos_of_le hT hδ1 hδ2).le

/-! ### Section 3 Hyperparameter Selection and Wrapped-Phase Bounds -/

/-- Inclusion of the rescaled eigenvalue interval `[(T - 1) / (T * κ), (T - 1) / T]` into the
estimable QPE eigenvalue range `[2π / t₀, 2π * (T - 1) / t₀]`. -/
theorem eigRange_subset_approxEigRange {t₀ κ : ℝ} {T : ℕ}
    (ht₀_pos : 0 < t₀) (hκ : 1 ≤ κ) (hT : 2 ≤ T) (ht₀_le : t₀ ≤ 2 * Real.pi * T)
    (hlow : 2 * Real.pi / t₀ ≤ ((T : ℝ) - 1) / T * (1 / κ)) :
    Set.Icc (((T : ℝ) - 1) / T * (1 / κ)) (((T : ℝ) - 1) / T) ⊆
      Set.Icc (2 * Real.pi / t₀) (2 * Real.pi * ((T : ℝ) - 1) / t₀) := by
  intro lam ⟨hlam1, hlam2⟩
  have hT_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_sub_nonneg : 0 ≤ (T : ℝ) - 1 := by linarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  refine ⟨le_trans hlow hlam1, le_trans hlam2 ?_⟩
  rw [le_div_iff₀ ht₀_pos]
  calc ((T : ℝ) - 1) / T * t₀
      ≤ ((T : ℝ) - 1) / T * (2 * Real.pi * T) :=
        mul_le_mul_of_nonneg_left ht₀_le (div_nonneg hT_sub_nonneg hT_pos.le)
    _ = 2 * Real.pi * ((T : ℝ) - 1) := by
        field_simp [hT_pos.ne']

/-- Clock register lower bound `κ / γ + 1 ≤ T` required by the smallest-eigenvalue coverage
condition `2π / t₀ ≤ ((T - 1) / T) * (1 / κ)` when `t₀ = γ * (2π T)` with `0 < γ`. -/
theorem clockDim_ge_of_t₀_eq_gamma_two_pi_mul {κ γ : ℝ} {T : ℕ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hT : 1 ≤ T)
    (hlow : 2 * Real.pi / (γ * (2 * Real.pi * T)) ≤ ((T : ℝ) - 1) / T * (1 / κ)) :
    κ / γ + 1 ≤ (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : 2 * Real.pi / (γ * (2 * Real.pi * T)) = 1 / (γ * T) := by
    field_simp [hγ.ne', hT_pos.ne', hpi]
  have hrhs : ((T : ℝ) - 1) / T * (1 / κ) = ((T : ℝ) - 1) / (T * κ) := by ring
  rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)] at hlow
  have hmul : κ ≤ ((T : ℝ) - 1) * γ := by nlinarith
  rw [div_add_one hγ.ne', div_le_iff₀ hγ]
  linarith

/-- Clock register lower bound `κ + 1 ≤ T` at the full-period boundary choice `t₀ = 2π T`. -/
theorem clockDim_ge_of_t₀_eq_two_pi_mul {κ : ℝ} {T : ℕ}
    (hκ : 0 < κ) (hT : 1 ≤ T)
    (hlow : 2 * Real.pi / (2 * Real.pi * T) ≤ ((T : ℝ) - 1) / T * (1 / κ)) :
    κ + 1 ≤ (T : ℝ) := by
  have h := clockDim_ge_of_t₀_eq_gamma_two_pi_mul hκ zero_lt_one hT (by simpa using hlow)
  simpa using h

/-- Clock register lower bound `2 * κ + 1 ≤ T` at the half-period choice `t₀ = π T`. -/
theorem clockDim_ge_of_t₀_eq_pi_mul {κ : ℝ} {T : ℕ}
    (hκ : 0 < κ) (hT : 1 ≤ T)
    (hlow : 2 * Real.pi / (Real.pi * T) ≤ ((T : ℝ) - 1) / T * (1 / κ)) :
    2 * κ + 1 ≤ (T : ℝ) := by
  have hrew : Real.pi * (T : ℝ) = (1 / 2 : ℝ) * (2 * Real.pi * T) := by ring
  rw [hrew] at hlow
  have h := clockDim_ge_of_t₀_eq_gamma_two_pi_mul hκ (by norm_num : (0 : ℝ) < 1 / 2) hT hlow
  linarith

/-- Upper bound `cfg.phaseError k j ≤ Real.pi * cfg.dimC` for all clock indices `k` whenever
`cfg.t₀ ≤ Real.pi * cfg.dimC` and `cfg.eig j ≤ 1`. -/
theorem phaseError_le_pi_mul_of_le_pi_mul (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hlam1 : cfg.eig j ≤ 1) (k : Fin cfg.dimC) :
    cfg.phaseError k j ≤ Real.pi * cfg.dimC := by
  rw [cfg.phaseError_def]
  have hmul : cfg.eig j * cfg.t₀ ≤ 1 * (Real.pi * cfg.dimC) :=
    mul_le_mul hlam1 ht₀ cfg.ht₀.le zero_le_one
  have hk_nonneg : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
  linarith

/-- Phase-error magnitude bound `|cfg.phaseError k j| ≤ Real.pi * cfg.dimC` for clock indices
in the lower half `2 * k ≤ cfg.dimC` when `cfg.t₀ ≤ Real.pi * cfg.dimC` and
`0 ≤ cfg.eig j ≤ 1`. -/
theorem abs_phaseError_le_pi_mul_of_le_pi_mul (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hlam0 : 0 ≤ cfg.eig j) (hlam1 : cfg.eig j ≤ 1) (k : Fin cfg.dimC)
    (hk : 2 * (k : ℕ) ≤ cfg.dimC) :
    |cfg.phaseError k j| ≤ Real.pi * cfg.dimC := by
  rw [abs_le]
  refine ⟨?_, phaseError_le_pi_mul_of_le_pi_mul cfg ht₀ j hlam1 k⟩
  rw [cfg.phaseError_def]
  have hprod_nonneg : 0 ≤ cfg.eig j * cfg.t₀ := mul_nonneg hlam0 cfg.ht₀.le
  have hk_le : (2 * (k : ℕ) : ℝ) ≤ cfg.dimC := by exact_mod_cast hk
  have hk_pi : 2 * Real.pi * (k : ℝ) ≤ Real.pi * cfg.dimC := by
    calc 2 * Real.pi * (k : ℝ) = Real.pi * (2 * (k : ℕ) : ℝ) := by ring
      _ ≤ Real.pi * cfg.dimC := mul_le_mul_of_nonneg_left hk_le Real.pi_pos.le
  linarith

/-- Phase-error magnitude bound `|cfg.phaseError k j| ≤ Real.pi * cfg.dimC` whenever
`-Real.pi * cfg.dimC ≤ cfg.phaseError k j`, `cfg.t₀ ≤ Real.pi * cfg.dimC`, and `cfg.eig j ≤ 1`. -/
theorem abs_phaseError_le_pi_mul_of_neg_pi_mul_le (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hlam1 : cfg.eig j ≤ 1) (k : Fin cfg.dimC)
    (hlow : -Real.pi * cfg.dimC ≤ cfg.phaseError k j) :
    |cfg.phaseError k j| ≤ Real.pi * cfg.dimC :=
  abs_le.mpr ⟨by linarith, phaseError_le_pi_mul_of_le_pi_mul cfg ht₀ j hlam1 k⟩

/-- Wrapped-phase amplitude bound for `t₀ ≤ π T`: when `cfg.phaseError k j < -Real.pi * cfg.dimC`,
shifting by one `2π T` period places the residual strictly inside `(2π, π T)`, forces
`3 ≤ cfg.dimC`, and yields `‖cfg.qpeAmp k j‖ < 8π / (λ_j t₀ + 2π(T - k))^2`. -/
theorem norm_qpeAmp_wrapped_lt (cfg : HHLCircuit)
    (ht₀ : cfg.t₀ ≤ Real.pi * cfg.dimC) (j : Fin cfg.dimI)
    (hlam0 : 0 < cfg.eig j) (hlam1 : cfg.eig j ≤ 1) (k : Fin cfg.dimC)
    (hwrap : cfg.phaseError k j < -Real.pi * cfg.dimC) :
    2 * Real.pi < cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) ∧
      cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) < Real.pi * cfg.dimC ∧
      3 ≤ cfg.dimC ∧
      ‖cfg.qpeAmp k j‖ <
        8 * Real.pi /
          (cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)) ^ 2 := by
  let δ' : ℝ := cfg.eig j * cfg.t₀ + 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ)
  have hk_lt : (k : ℕ) < cfg.dimC := k.isLt
  have hsub_cast : ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) = (cfg.dimC : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk_lt.le]
  have hδ'_eq : δ' = cfg.phaseError k j + 2 * Real.pi * cfg.dimC * ((1 : ℤ) : ℝ) := by
    dsimp [δ']
    rw [hsub_cast, cfg.phaseError_def]
    push_cast
    ring
  have h1_le_sub : (1 : ℝ) ≤ ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ cfg.dimC - (k : ℕ))
  have hprod_pos : 0 < cfg.eig j * cfg.t₀ := mul_pos hlam0 cfg.ht₀
  have hpi_le_term : 2 * Real.pi ≤ 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) := by
    calc 2 * Real.pi = 2 * Real.pi * 1 := by ring
      _ ≤ 2 * Real.pi * ((cfg.dimC - (k : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1_le_sub (by positivity)
  have hgt_two_pi : 2 * Real.pi < δ' := by
    dsimp [δ']
    linarith
  have hlt_pi_T : δ' < Real.pi * cfg.dimC := by
    have h1 : cfg.phaseError k j + 2 * Real.pi * cfg.dimC * ((1 : ℤ) : ℝ) <
        -Real.pi * cfg.dimC + 2 * Real.pi * cfg.dimC * ((1 : ℤ) : ℝ) := by
      linarith
    have h2 : -Real.pi * cfg.dimC + 2 * Real.pi * cfg.dimC * ((1 : ℤ) : ℝ) =
        Real.pi * cfg.dimC := by
      push_cast
      ring
    linarith [hδ'_eq]
  have htwo_lt_T : (2 : ℝ) < cfg.dimC := by
    have hmul : Real.pi * 2 < Real.pi * cfg.dimC := by linarith
    exact lt_of_mul_lt_mul_left hmul Real.pi_pos.le
  have hT_ge_three : 3 ≤ cfg.dimC := by
    have h2 : 2 < cfg.dimC := by exact_mod_cast htwo_lt_T
    omega
  have hδ'_pos : 0 < δ' := lt_trans (by positivity) hgt_two_pi
  have habs1 : 2 * Real.pi < |δ'| := by
    rw [abs_of_pos hδ'_pos]
    exact hgt_two_pi
  have habs2 : |δ'| ≤ Real.pi * cfg.dimC := by
    rw [abs_of_pos hδ'_pos]
    exact hlt_pi_T.le
  have hphase_le : cfg.phaseError k j ≤ Real.pi * cfg.dimC :=
    phaseError_le_pi_mul_of_le_pi_mul cfg ht₀ j hlam1 k
  have hbound : ‖cfg.qpeAmp k j‖ < 8 * Real.pi / δ' ^ 2 := by
    rw [qpeAmp_eq_qpeAmpOfPhase,
      ← norm_qpeAmpOfPhase_add_two_pi_mul cfg.dimC (cfg.phaseError k j) 1, ← hδ'_eq]
    exact norm_qpeAmpOfPhase_lt hT_ge_three habs1 habs2
  exact ⟨hgt_two_pi, hlt_pi_T, hT_ge_three, hbound⟩

end Papers.arxiv_2401_17182
