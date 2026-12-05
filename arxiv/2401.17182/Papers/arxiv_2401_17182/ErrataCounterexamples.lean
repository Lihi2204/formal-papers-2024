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
public import Papers.arxiv_2401_17182.AmplitudeBounds
public import Papers.arxiv_2401_17182.FilterLipschitz
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Erroneous Inequalities and Claims in HHL Error Analysis

Constructs explicit, self-contained counterexamples on genuine `HHLCircuit` instances and real
parameters for four errata in *Detailed Error Analysis of the HHL Algorithm* (`arXiv:2401.17182v1`
by Xinbo Li and Christopher Phillips) under standard Lean axioms:

1. Unconditional inverse-quadratic QPE amplitude bound `|α_{k|j}| < 8π / δ_{k|j}^2` for
   `|δ_{k|j}| > 2π` when the upper bound `|δ_{k|j}| ≤ π T` is omitted;
2. Two-sided inverse-square phase-error tail sum bound `< 1 / 24` and the claim that
   `|k - λ_j t₀ / (2π)| > 1` forces `k ≥ ⌈λ_j t₀ / (2π)⌉ + 1` (omitting the lower branch
   `k ≤ ⌊λ_j t₀ / (2π)⌋ - 1`);
3. Degree-6 polynomial inequality in `a = δ / (π T)` with `√2 / T` in place of `√2 / T^2`;
4. Unnormalized inverse state `A⁻¹ |b⟩` compared against `|Φ̄_f⟩` and unit-norm states even when
   `|b⟩` lies strictly inside the well-conditioned subspace.

## Main declarations

- `Papers.arxiv_2401_17182.erratum_unbounded_phase_amp_counterexample`: explicit `HHLCircuit`
  with `t₀ = 2π T`, Section 3 eigenvalue-range coverage, and eigenvalues in `[1/κ, 1]` (and
  `(T - 1)/T * [1/κ, 1]`) where `2π < |δ_{k|i₀}|` yet `8π / δ_{k|i₀}^2 < ‖α_{k|i₀}‖`.
- `Papers.arxiv_2401_17182.erratum_tail_sum_one_div_24_counterexample`: explicit `HHLCircuit`
  with `t₀ ≤ π T`, Section 3 eigenvalue-range coverage, and eigenvalues in `[1/κ, 1]` (and
  `(T - 1)/T * [1/κ, 1]`) refuting both the lower-branch exclusion `k ≥ ⌈λ_j t₀ / (2π)⌉ + 1` and
  the `1 / 24` two-sided tail bound.
- `Papers.arxiv_2401_17182.erratum_poly_missing_sq_counterexample`: explicit `(T, a)` with
  `3 ≤ T` and `2 / T < a < 1` violating the degree-6 polynomial bound with `√2 / T`.
- `Papers.arxiv_2401_17182.erratum_ideal_well_normalization_counterexample`: explicit
  `HHLCircuit` with invertible `A` and `|b⟩` supported on `[1/κ̃, 1]` where
  `‖A⁻¹ |b⟩‖ = 2 ≠ ‖|Φ̄_f⟩‖` and `‖A⁻¹ |b⟩‖ ≠ 1`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.17182v1`), `\label{sec: algorithm detail}` and
  `\label{eq: final state, ideal}` (ideal state normalization), and `\label{eq: upper bound for
  alpha}` (unbounded-phase
  amplitude bound), and
  `\label{appd: sum over k for poor eigenvalue approximation}` (`1 / 24` tail-sum claim and
  poor-approximation index branch), and `\label{appd: upper bound of alpha_mag}` and
  `\label{eq: 6th order poly}` (degree-6 polynomial inequality).

## Formalization Notes

- Provides formal counterexamples on genuine `HHLCircuit` instances and real parameters for each
  of the four compiled-source discrepancies listed above.
-/

public section

open scoped BigOperators ComplexInnerProductSpace Matrix

namespace Papers.arxiv_2401_17182

/-! ### Private Helpers for 2x2 Diagonal Hermitian Circuits -/

private def diagMat2 (r₀ r₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ ((if i.1 = 0 then r₀ else r₁ : ℝ) : ℂ))

private lemma diagMat2_isHermitian (r₀ r₁ : ℝ) : (diagMat2 r₀ r₁).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagMat2]

private lemma cfg_eig_of_u_ne_zero (cfg : HHLCircuit) {d : Fin cfg.dimI → ℝ}
    (hA_eq : cfg.A = Matrix.diagonal (fun i ↦ (d i : ℂ))) (j a : Fin cfg.dimI)
    (ha : cfg.u j a ≠ 0) :
    cfg.eig j = d a := by
  have ha_eq := congr_fun (cfg.mulVec_u j) a
  rw [hA_eq] at ha_eq
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at ha_eq
  exact Complex.ofReal_injective (mul_right_cancel₀ ha ha_eq).symm

private lemma cfg_eig_exists (cfg : HHLCircuit) {d : Fin cfg.dimI → ℝ}
    (hA_eq : cfg.A = Matrix.diagonal (fun i ↦ (d i : ℂ))) (j : Fin cfg.dimI) :
    ∃ a : Fin cfg.dimI, cfg.eig j = d a := by
  have hnorm : ‖cfg.u j‖ = 1 := cfg.norm_u j
  have hex : ∃ a : Fin cfg.dimI, cfg.u j a ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : cfg.u j = 0 := by ext a; exact h a
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨a, ha⟩ := hex
  exact ⟨a, cfg_eig_of_u_ne_zero cfg hA_eq j a ha⟩

private lemma cfg_eig_of_beta_ne_zero (cfg : HHLCircuit) {d : Fin cfg.dimI → ℝ}
    (hA_eq : cfg.A = Matrix.diagonal (fun i ↦ (d i : ℂ))) {a₀ : Fin cfg.dimI}
    (hb_eq : cfg.b = EuclideanSpace.single a₀ (1 : ℂ)) {j : Fin cfg.dimI}
    (hβ : cfg.beta j ≠ 0) :
    cfg.eig j = d a₀ := by
  have hu_ne : cfg.u j a₀ ≠ 0 := by
    intro hzero
    apply hβ
    rw [cfg.beta_def, hb_eq]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.single_apply, hzero]
  exact cfg_eig_of_u_ne_zero cfg hA_eq j a₀ hu_ne

private lemma exists_beta_ne_zero (cfg : HHLCircuit) : ∃ j : Fin cfg.dimI, cfg.beta j ≠ 0 := by
  have hsum := cfg.sum_norm_sq_beta
  by_contra h
  push Not at h
  simp [h] at hsum

/-! ### Counterexample 1: Unbounded-Phase QPE Amplitude Estimate -/

private noncomputable def cfg1 : HHLCircuit where
  n := 1
  n_t := 3
  hn := by decide
  hnt := by decide
  A := diagMat2 (1 / 7) (7 / 8)
  hA := diagMat2_isHermitian (1 / 7) (7 / 8)
  κ := 7
  κTilde := 7
  t₀ := 2 * Real.pi * 8
  hκ := by norm_num
  hκTilde := by norm_num
  ht₀ := by positivity
  b := EuclideanSpace.single ⟨1, by decide⟩ (1 : ℂ)
  hb := by simp

private lemma norm_qpeAmpOfPhase_eight_two_pi :
    1 / 8 < ‖qpeAmpOfPhase 8 (2 * Real.pi)‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin1_pos : 0 < Real.sin (3 * Real.pi / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsin2_pos : 0 < Real.sin (Real.pi / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have harg1 : (2 * Real.pi + Real.pi) / (2 * (8 : ℕ)) = 3 * Real.pi / 16 := by
    push_cast; ring
  have harg2 : (2 * Real.pi - Real.pi) / (2 * (8 : ℕ)) = Real.pi / 16 := by
    push_cast; ring
  have harg3 : 2 * Real.pi / (2 * (8 : ℕ)) = Real.pi / 8 := by
    push_cast; ring
  have harg4 : 2 * Real.pi / 2 = Real.pi := by ring
  have harg5 : Real.pi / (2 * (8 : ℕ)) = Real.pi / 16 := by
    push_cast; ring
  have hsin1 : Real.sin ((2 * Real.pi + Real.pi) / (2 * (8 : ℕ))) ≠ 0 := by
    rw [harg1]; exact hsin1_pos.ne'
  have hsin2 : Real.sin ((2 * Real.pi - Real.pi) / (2 * (8 : ℕ))) ≠ 0 := by
    rw [harg2]; exact hsin2_pos.ne'
  rw [norm_qpeAmpOfPhase_eq (by decide) hsin1 hsin2, harg1, harg2, harg3, harg4, harg5,
    Real.cos_pi]
  have hcos8_gt : Real.sqrt 2 / 2 < Real.cos (Real.pi / 8) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcos8_pos : 0 < Real.cos (Real.pi / 8) := lt_trans (by positivity) hcos8_gt
  have hnum_abs : |Real.cos (Real.pi / 8) * (-1)| = Real.cos (Real.pi / 8) := by
    rw [mul_neg_one, abs_neg, abs_of_pos hcos8_pos]
  have hden_abs : |Real.sin (3 * Real.pi / 16) * Real.sin (Real.pi / 16)| =
      Real.sin (3 * Real.pi / 16) * Real.sin (Real.pi / 16) :=
    abs_of_pos (mul_pos hsin1_pos hsin2_pos)
  rw [hnum_abs, hden_abs]
  have hcancel : (Real.sqrt 2 / (8 : ℕ)) * Real.sin (Real.pi / 16) *
      (Real.cos (Real.pi / 8) / (Real.sin (3 * Real.pi / 16) * Real.sin (Real.pi / 16))) =
      (Real.sqrt 2 / 8) * Real.cos (Real.pi / 8) / Real.sin (3 * Real.pi / 16) := by
    push_cast
    field_simp [hsin1_pos.ne', hsin2_pos.ne']
  rw [hcancel]
  have hsin1_le : Real.sin (3 * Real.pi / 16) ≤ 1 := Real.sin_le_one _
  have hge_num : (Real.sqrt 2 / 8) * Real.cos (Real.pi / 8) ≤
      (Real.sqrt 2 / 8) * Real.cos (Real.pi / 8) / Real.sin (3 * Real.pi / 16) :=
    (le_div_iff₀ hsin1_pos).mpr (mul_le_of_le_one_right (by positivity) hsin1_le)
  have hlt_num : 1 / 8 < (Real.sqrt 2 / 8) * Real.cos (Real.pi / 8) := by
    have hmul : (Real.sqrt 2 / 8) * (Real.sqrt 2 / 2) <
        (Real.sqrt 2 / 8) * Real.cos (Real.pi / 8) :=
      mul_lt_mul_of_pos_left hcos8_gt (by positivity)
    have hsq : (Real.sqrt 2 / 8) * (Real.sqrt 2 / 2) = 1 / 8 := by
      calc (Real.sqrt 2 / 8) * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 * Real.sqrt 2) / 16 := by ring
        _ = 2 / 16 := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 1 / 8 := by ring
    linarith
  exact lt_of_lt_of_le hlt_num hge_num

/-- Explicit `HHLCircuit` instance with `cfg.t₀ = 2π cfg.dimC`, Section 3 eigenvalue-range
coverage `2π / cfg.t₀ ≤ ((cfg.dimC - 1) / cfg.dimC) * (1 / cfg.κ)`, and eigenvalues in both
`[1 / cfg.κ, 1]` and `((cfg.dimC - 1) / cfg.dimC) * [1 / cfg.κ, 1]` exhibiting a clock index `k`
and eigenindex `i₀` where `2π < |cfg.phaseError k i₀|` yet
`8π / cfg.phaseError k i₀ ^ 2 < ‖cfg.qpeAmp k i₀‖`, showing that the upper bound
`|cfg.phaseError k i₀| ≤ π cfg.dimC` is necessary for the inverse-quadratic decay estimate. -/
theorem erratum_unbounded_phase_amp_counterexample :
    ∃ (cfg : HHLCircuit) (k : Fin cfg.dimC) (i₀ : Fin cfg.dimI),
      (∀ i : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig i ∧ cfg.eig i ≤ 1) ∧
      (∀ i : Fin cfg.dimI,
        ((cfg.dimC : ℝ) - 1) / cfg.dimC * (1 / cfg.κ) ≤ cfg.eig i ∧
          cfg.eig i ≤ ((cfg.dimC : ℝ) - 1) / cfg.dimC) ∧
      cfg.t₀ = 2 * Real.pi * cfg.dimC ∧
      2 * Real.pi / cfg.t₀ ≤ ((cfg.dimC : ℝ) - 1) / cfg.dimC * (1 / cfg.κ) ∧
      2 * Real.pi < |cfg.phaseError k i₀| ∧
      8 * Real.pi / cfg.phaseError k i₀ ^ 2 < ‖cfg.qpeAmp k i₀‖ := by
  let d : Fin cfg1.dimI → ℝ := fun a ↦ if a.1 = 0 then 1 / 7 else 7 / 8
  have hA_eq : cfg1.A = Matrix.diagonal (fun i ↦ (d i : ℂ)) := rfl
  obtain ⟨i₀, hβ₀⟩ := exists_beta_ne_zero cfg1
  have hi₀ : cfg1.eig i₀ = 7 / 8 := by
    have h := cfg_eig_of_beta_ne_zero cfg1 hA_eq (a₀ := ⟨1, by decide⟩) rfl hβ₀
    simpa [d] using h
  let k : Fin cfg1.dimC := ⟨0, by decide⟩
  refine ⟨cfg1, k, i₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := cfg_eig_exists cfg1 hA_eq i
    rw [ha]
    dsimp [d]
    split_ifs <;> (change (1 / 7 : ℝ) ≤ _ ∧ _ ≤ 1; norm_num)
  · intro i
    obtain ⟨a, ha⟩ := cfg_eig_exists cfg1 hA_eq i
    rw [ha]
    dsimp [d]
    split_ifs <;> (change (((8 : ℕ) : ℝ) - 1) / (8 : ℕ) * (1 / 7) ≤ _ ∧
      _ ≤ (((8 : ℕ) : ℝ) - 1) / (8 : ℕ); norm_num)
  · change 2 * Real.pi * 8 = 2 * Real.pi * ((8 : ℕ) : ℝ)
    norm_num
  · change 2 * Real.pi / (2 * Real.pi * 8) ≤ (((8 : ℕ) : ℝ) - 1) / (8 : ℕ) * (1 / 7)
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
    field_simp [hpi]
    norm_num
  · have hphase : cfg1.phaseError k i₀ = 14 * Real.pi := by
      rw [cfg1.phaseError_def, hi₀]
      change (7 / 8 : ℝ) * (2 * Real.pi * 8) - 2 * Real.pi * ((0 : ℕ) : ℝ) = 14 * Real.pi
      norm_num
      ring
    have habs : |cfg1.phaseError k i₀| = 14 * Real.pi := by
      rw [hphase, abs_of_pos (by linarith [Real.pi_pos])]
    rw [habs]
    linarith [Real.pi_pos]
  · have hphase : cfg1.phaseError k i₀ = 14 * Real.pi := by
      rw [cfg1.phaseError_def, hi₀]
      change (7 / 8 : ℝ) * (2 * Real.pi * 8) - 2 * Real.pi * ((0 : ℕ) : ℝ) = 14 * Real.pi
      norm_num
      ring
    have hshift : 14 * Real.pi + 2 * Real.pi * ((8 : ℕ) : ℝ) * ((-1 : ℤ) : ℝ) =
        -(2 * Real.pi) := by
      norm_num
      ring
    have hamp : 1 / 8 < ‖cfg1.qpeAmp k i₀‖ := by
      rw [qpeAmp_eq_qpeAmpOfPhase, hphase,
        ← norm_qpeAmpOfPhase_add_two_pi_mul cfg1.dimC (14 * Real.pi) (-1)]
      change 1 / 8 <
        ‖qpeAmpOfPhase 8 (14 * Real.pi + 2 * Real.pi * ((8 : ℕ) : ℝ) * ((-1 : ℤ) : ℝ))‖
      rw [hshift, norm_qpeAmpOfPhase_neg]
      exact norm_qpeAmpOfPhase_eight_two_pi
    have hbound : 8 * Real.pi / cfg1.phaseError k i₀ ^ 2 = 2 / (49 * Real.pi) := by
      rw [hphase]
      field_simp [Real.pi_ne_zero]
      ring
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlt1 : 2 / (49 * Real.pi) < 2 / (49 * 3) := by gcongr
    have hlt2 : (2 / (49 * 3) : ℝ) < 1 / 8 := by norm_num
    linarith

/-! ### Counterexample 2: Two-Sided Inverse-Square Tail Sum Exceeding 1/24 -/

private noncomputable def cfg2 : HHLCircuit where
  n := 1
  n_t := 4
  hn := by decide
  hnt := by decide
  A := diagMat2 (1 / 2) (15 / 16)
  hA := diagMat2_isHermitian (1 / 2) (15 / 16)
  κ := 2
  κTilde := 2
  t₀ := (201 / 25 : ℝ) * Real.pi
  hκ := by norm_num
  hκTilde := by norm_num
  ht₀ := by positivity
  b := EuclideanSpace.single ⟨0, by decide⟩ (1 : ℂ)
  hb := by simp

private lemma cfg2_phaseError_eq (i₀ : Fin cfg2.dimI) (hi₀ : cfg2.eig i₀ = 1 / 2)
    (k : Fin cfg2.dimC) :
    cfg2.phaseError k i₀ = ((201 / 50 : ℝ) - 2 * (k : ℝ)) * Real.pi := by
  rw [cfg2.phaseError_def, hi₀]
  change (1 / 2 : ℝ) * ((201 / 25 : ℝ) * Real.pi) - 2 * Real.pi * (k : ℝ) =
    ((201 / 50 : ℝ) - 2 * (k : ℝ)) * Real.pi
  ring

/-- Explicit `HHLCircuit` instance with `cfg.t₀ ≤ π cfg.dimC`, Section 3 eigenvalue-range coverage
`2π / cfg.t₀ ≤ ((cfg.dimC - 1) / cfg.dimC) * (1 / cfg.κ)`, and eigenvalues in both
`[1 / cfg.κ, 1]` and `((cfg.dimC - 1) / cfg.dimC) * [1 / cfg.κ, 1]` exhibiting a clock index `k`
and active eigenindex `i₀` where `2π < |cfg.phaseError k i₀|` with `k` strictly below
`Int.ceil (cfg.eig i₀ * cfg.t₀ / (2π))`, and where the two-sided inverse-square phase-error tail
sum strictly exceeds `1 / 24`. -/
theorem erratum_tail_sum_one_div_24_counterexample :
    ∃ (cfg : HHLCircuit) (k : Fin cfg.dimC) (i₀ : Fin cfg.dimI),
      (∀ i : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig i ∧ cfg.eig i ≤ 1) ∧
      (∀ i : Fin cfg.dimI,
        ((cfg.dimC : ℝ) - 1) / cfg.dimC * (1 / cfg.κ) ≤ cfg.eig i ∧
          cfg.eig i ≤ ((cfg.dimC : ℝ) - 1) / cfg.dimC) ∧
      cfg.t₀ ≤ Real.pi * cfg.dimC ∧
      2 * Real.pi / cfg.t₀ ≤ ((cfg.dimC : ℝ) - 1) / cfg.dimC * (1 / cfg.κ) ∧
      2 * Real.pi < |cfg.phaseError k i₀| ∧
      ((k : ℕ) : ℤ) < Int.ceil (cfg.eig i₀ * cfg.t₀ / (2 * Real.pi)) ∧
      1 / 24 <
        ∑ j : Fin cfg.dimI, ‖cfg.beta j‖ ^ 2 *
          ∑ k' ∈ Finset.univ.filter
            (fun k' : Fin cfg.dimC ↦ 2 * Real.pi < |cfg.phaseError k' j|),
            1 / cfg.phaseError k' j ^ 2 := by
  let d : Fin cfg2.dimI → ℝ := fun a ↦ if a.1 = 0 then 1 / 2 else 15 / 16
  have hA_eq : cfg2.A = Matrix.diagonal (fun i ↦ (d i : ℂ)) := rfl
  obtain ⟨i₀, hβ₀⟩ := exists_beta_ne_zero cfg2
  have hi₀ : cfg2.eig i₀ = 1 / 2 := by
    have h := cfg_eig_of_beta_ne_zero cfg2 hA_eq (a₀ := ⟨0, by decide⟩) rfl hβ₀
    simpa [d] using h
  let k : Fin cfg2.dimC := ⟨1, by decide⟩
  refine ⟨cfg2, k, i₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := cfg_eig_exists cfg2 hA_eq i
    rw [ha]
    dsimp [d]
    split_ifs <;> (change (1 / 2 : ℝ) ≤ _ ∧ _ ≤ 1; norm_num)
  · intro i
    obtain ⟨a, ha⟩ := cfg_eig_exists cfg2 hA_eq i
    rw [ha]
    dsimp [d]
    split_ifs <;> (change (((16 : ℕ) : ℝ) - 1) / (16 : ℕ) * (1 / 2) ≤ _ ∧
      _ ≤ (((16 : ℕ) : ℝ) - 1) / (16 : ℕ); norm_num)
  · change (201 / 25 : ℝ) * Real.pi ≤ Real.pi * ((16 : ℕ) : ℝ)
    linarith [Real.pi_pos]
  · change 2 * Real.pi / ((201 / 25 : ℝ) * Real.pi) ≤ (((16 : ℕ) : ℝ) - 1) / (16 : ℕ) * (1 / 2)
    field_simp [Real.pi_ne_zero]
    norm_num
  · rw [cfg2_phaseError_eq i₀ hi₀ k]
    change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * Real.pi|
    rw [show ((201 / 50 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * Real.pi = (101 / 50 : ℝ) * Real.pi by
      ring, abs_of_pos (by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  · rw [Int.lt_ceil, hi₀]
    change (((1 : ℕ) : ℤ) : ℝ) < (1 / 2 : ℝ) * ((201 / 25 : ℝ) * Real.pi) / (2 * Real.pi)
    have hval : (1 / 2 : ℝ) * ((201 / 25 : ℝ) * Real.pi) / (2 * Real.pi) = 201 / 100 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [hval]
    norm_num
  · let F : Fin cfg2.dimI → ℝ := fun j ↦
      ∑ k' ∈ Finset.univ.filter
        (fun k' : Fin cfg2.dimC ↦ 2 * Real.pi < |cfg2.phaseError k' j|),
        1 / cfg2.phaseError k' j ^ 2
    have hsum_j : (∑ j : Fin cfg2.dimI, ‖cfg2.beta j‖ ^ 2 * F j) = F i₀ := by
      have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin cfg2.dimI)),
          ‖cfg2.beta j‖ ^ 2 * F j = ‖cfg2.beta j‖ ^ 2 * F i₀ := by
        intro j _
        rcases eq_or_ne (cfg2.beta j) 0 with h0 | hnz
        · simp [h0]
        · have hj_eig : cfg2.eig j = 1 / 2 := by
            have h := cfg_eig_of_beta_ne_zero cfg2 hA_eq (a₀ := ⟨0, by decide⟩) rfl hnz
            simpa [d] using h
          have hphase_eq : ∀ k' : Fin cfg2.dimC,
              cfg2.phaseError k' j = cfg2.phaseError k' i₀ := fun k' ↦ by
            rw [cfg2.phaseError_def, cfg2.phaseError_def, hj_eig, hi₀]
          have hFj : F j = F i₀ := by
            dsimp [F]
            simp_rw [hphase_eq]
          rw [hFj]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, cfg2.sum_norm_sq_beta, one_mul]
    rw [hsum_j]
    let k₀ : Fin cfg2.dimC := ⟨0, by decide⟩
    let k₁ : Fin cfg2.dimC := ⟨1, by decide⟩
    let k₄ : Fin cfg2.dimC := ⟨4, by decide⟩
    let k₅ : Fin cfg2.dimC := ⟨5, by decide⟩
    let k₆ : Fin cfg2.dimC := ⟨6, by decide⟩
    let s : Finset (Fin cfg2.dimC) := Finset.univ.filter
      (fun k' : Fin cfg2.dimC ↦ 2 * Real.pi < |cfg2.phaseError k' i₀|)
    let s₅ : Finset (Fin cfg2.dimC) := {k₀, k₁, k₄, k₅, k₆}
    have hs₅ : s₅ ⊆ s := by
      intro m hm
      simp only [s₅, Finset.mem_insert, Finset.mem_singleton] at hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · rw [cfg2_phaseError_eq i₀ hi₀ k₀]
        change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((0 : ℕ) : ℝ)) * Real.pi|
        rw [show ((201 / 50 : ℝ) - 2 * ((0 : ℕ) : ℝ)) * Real.pi = (201 / 50 : ℝ) * Real.pi by
          ring, abs_of_pos (by linarith [Real.pi_pos])]
        linarith [Real.pi_pos]
      · rw [cfg2_phaseError_eq i₀ hi₀ k₁]
        change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * Real.pi|
        rw [show ((201 / 50 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * Real.pi = (101 / 50 : ℝ) * Real.pi by
          ring, abs_of_pos (by linarith [Real.pi_pos])]
        linarith [Real.pi_pos]
      · rw [cfg2_phaseError_eq i₀ hi₀ k₄]
        change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((4 : ℕ) : ℝ)) * Real.pi|
        rw [show ((201 / 50 : ℝ) - 2 * ((4 : ℕ) : ℝ)) * Real.pi =
          -((199 / 50 : ℝ) * Real.pi) by ring, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
        linarith [Real.pi_pos]
      · rw [cfg2_phaseError_eq i₀ hi₀ k₅]
        change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((5 : ℕ) : ℝ)) * Real.pi|
        rw [show ((201 / 50 : ℝ) - 2 * ((5 : ℕ) : ℝ)) * Real.pi =
          -((299 / 50 : ℝ) * Real.pi) by ring, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
        linarith [Real.pi_pos]
      · rw [cfg2_phaseError_eq i₀ hi₀ k₆]
        change 2 * Real.pi < |((201 / 50 : ℝ) - 2 * ((6 : ℕ) : ℝ)) * Real.pi|
        rw [show ((201 / 50 : ℝ) - 2 * ((6 : ℕ) : ℝ)) * Real.pi =
          -((399 / 50 : ℝ) * Real.pi) by ring, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
        linarith [Real.pi_pos]
    have hsub : (∑ m ∈ s₅, 1 / cfg2.phaseError m i₀ ^ 2) ≤ F i₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs₅ (fun _ _ _ ↦ by positivity)
    have h0_not : k₀ ∉ ({k₁, k₄, k₅, k₆} : Finset (Fin cfg2.dimC)) := by decide
    have h1_not : k₁ ∉ ({k₄, k₅, k₆} : Finset (Fin cfg2.dimC)) := by decide
    have h4_not : k₄ ∉ ({k₅, k₆} : Finset (Fin cfg2.dimC)) := by decide
    have h5_not : k₅ ∉ ({k₆} : Finset (Fin cfg2.dimC)) := by decide
    have ht₀ : 1 / cfg2.phaseError k₀ i₀ ^ 2 = (1 / (4 * Real.pi ^ 2)) * (10000 / 40401) := by
      rw [cfg2_phaseError_eq i₀ hi₀ k₀]
      change 1 / (((201 / 50 : ℝ) - 2 * ((0 : ℕ) : ℝ)) * Real.pi) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (10000 / 40401)
      field_simp [Real.pi_ne_zero]
      norm_num
    have ht₁ : 1 / cfg2.phaseError k₁ i₀ ^ 2 = (1 / (4 * Real.pi ^ 2)) * (10000 / 10201) := by
      rw [cfg2_phaseError_eq i₀ hi₀ k₁]
      change 1 / (((201 / 50 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * Real.pi) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (10000 / 10201)
      field_simp [Real.pi_ne_zero]
      norm_num
    have ht₄ : 1 / cfg2.phaseError k₄ i₀ ^ 2 = (1 / (4 * Real.pi ^ 2)) * (10000 / 39601) := by
      rw [cfg2_phaseError_eq i₀ hi₀ k₄]
      change 1 / (((201 / 50 : ℝ) - 2 * ((4 : ℕ) : ℝ)) * Real.pi) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (10000 / 39601)
      field_simp [Real.pi_ne_zero]
      norm_num
    have ht₅ : 1 / cfg2.phaseError k₅ i₀ ^ 2 = (1 / (4 * Real.pi ^ 2)) * (10000 / 89401) := by
      rw [cfg2_phaseError_eq i₀ hi₀ k₅]
      change 1 / (((201 / 50 : ℝ) - 2 * ((5 : ℕ) : ℝ)) * Real.pi) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (10000 / 89401)
      field_simp [Real.pi_ne_zero]
      norm_num
    have ht₆ : 1 / cfg2.phaseError k₆ i₀ ^ 2 = (1 / (4 * Real.pi ^ 2)) * (10000 / 159201) := by
      rw [cfg2_phaseError_eq i₀ hi₀ k₆]
      change 1 / (((201 / 50 : ℝ) - 2 * ((6 : ℕ) : ℝ)) * Real.pi) ^ 2 =
        (1 / (4 * Real.pi ^ 2)) * (10000 / 159201)
      field_simp [Real.pi_ne_zero]
      norm_num
    have hs₅_eq : (∑ m ∈ s₅, 1 / cfg2.phaseError m i₀ ^ 2) =
        (1 / (4 * Real.pi ^ 2)) *
          (10000 / 40401 + 10000 / 10201 + 10000 / 39601 + 10000 / 89401 + 10000 / 159201) := by
      dsimp [s₅]
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_insert h4_not,
        Finset.sum_insert h5_not, Finset.sum_singleton, ht₀, ht₁, ht₄, ht₅, ht₆]
      ring
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 :=
      pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
    have hrat : Real.pi ^ 2 / 6 <
        10000 / 40401 + 10000 / 10201 + 10000 / 39601 + 10000 / 89401 + 10000 / 159201 := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hrat (by positivity : 0 < 1 / (4 * Real.pi ^ 2))
    have h24 : (1 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 6) = 1 / 24 := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith

/-! ### Counterexample 3: Degree-6 Polynomial Inequality Scaling -/

/-- Explicit clock dimension `T` with `3 ≤ T` and interior scaled phase variable `a` with
`2 / (T : ℝ) < a < 1` for which the degree-6 trigonometric-Taylor polynomial is strictly less than
`Real.sqrt 2 / (T : ℝ)`, showing that the `1 / T ^ 2` scaling on the lower bound is required. -/
theorem erratum_poly_missing_sq_counterexample :
    ∃ (T : ℕ) (a : ℝ), 3 ≤ T ∧ 2 / (T : ℝ) < a ∧ a < 1 ∧
      -(Real.pi ^ 4 / 384) * a ^ 6 +
        (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 * a ^ 4 +
        (Real.sqrt 2 - 1) * a ^ 2 < Real.sqrt 2 / (T : ℝ) := by
  refine ⟨4, 3 / 5, by decide, by norm_num, by norm_num, ?_⟩
  have hs2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2_lt : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 :=
    pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by norm_num)
  have hpi4_gt : (3 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_gt (by norm_num) (by norm_num)
  have hmid : (1 / 8 - Real.sqrt 2 / 12) * Real.pi ^ 2 <
      (1 / 8 - 1.4142 / 12) * 3.1416 ^ 2 := by
    nlinarith
  linarith

/-! ### Counterexample 4: Unnormalized Inverse State vs Ideal Final State -/

private noncomputable def cfg4 : HHLCircuit where
  n := 1
  n_t := 2
  hn := by decide
  hnt := by decide
  A := diagMat2 (1 / 2) 1
  hA := diagMat2_isHermitian (1 / 2) 1
  κ := 2
  κTilde := 2
  t₀ := 4 * Real.pi
  hκ := by norm_num
  hκTilde := by norm_num
  ht₀ := by positivity
  b := EuclideanSpace.single ⟨0, by decide⟩ (1 : ℂ)
  hb := by simp

/-- Explicit `HHLCircuit` instance with invertible `cfg.A`, eigenvalues in `[1 / cfg.κ, 1]`, and
input state supported on `[1 / cfg.κTilde, 1]` for which `‖WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp)‖`
equals `2` and therefore differs from both `‖cfg.idealFinalState‖` and `1`. -/
theorem erratum_ideal_well_normalization_counterexample :
    ∃ cfg : HHLCircuit,
      Nonempty (Invertible cfg.A) ∧
      (∀ i : Fin cfg.dimI, 1 / cfg.κ ≤ cfg.eig i ∧ cfg.eig i ≤ 1) ∧
      (∀ i : Fin cfg.dimI, cfg.beta i ≠ 0 → 1 / cfg.κTilde ≤ cfg.eig i) ∧
      ‖WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp)‖ = 2 ∧
      ‖WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp)‖ ≠ ‖cfg.idealFinalState‖ ∧
      ‖WithLp.toLp 2 (cfg.A⁻¹ *ᵥ cfg.b.ofLp)‖ ≠ 1 := by
  let d : Fin cfg4.dimI → ℝ := fun a ↦ if a.1 = 0 then 1 / 2 else 1
  have hA_eq : cfg4.A = Matrix.diagonal (fun i ↦ (d i : ℂ)) := rfl
  let invA : Matrix (Fin cfg4.dimI) (Fin cfg4.dimI) ℂ := diagMat2 2 1
  have hleft : invA * cfg4.A = 1 := by
    change (diagMat2 2 1 * diagMat2 (1 / 2) 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp [diagMat2]
  have hright : cfg4.A * invA = 1 := by
    change (diagMat2 (1 / 2) 1 * diagMat2 2 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp [diagMat2]
  let inv : Invertible cfg4.A := ⟨invA, hleft, hright⟩
  have hinv_eq : cfg4.A⁻¹ = invA := Matrix.inv_eq_left_inv hleft
  have hvec : WithLp.toLp 2 (cfg4.A⁻¹ *ᵥ cfg4.b.ofLp) =
      (2 : ℂ) • (EuclideanSpace.single ⟨0, by decide⟩ (1 : ℂ) :
        EuclideanSpace ℂ (Fin cfg4.dimI)) := by
    rw [hinv_eq]
    change WithLp.toLp 2 (diagMat2 2 1 *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) =
      WithLp.toLp 2 ((2 : ℂ) • (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp)
    congr 1
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [diagMat2]
  have hnorm_inv : ‖WithLp.toLp 2 (cfg4.A⁻¹ *ᵥ cfg4.b.ofLp)‖ = 2 := by
    rw [hvec, norm_smul]
    simp
  have hnorm_ideal : ‖cfg4.idealFinalState‖ = 1 := cfg4.norm_idealFinalState
  refine ⟨cfg4, ⟨inv⟩, ?_, ?_, hnorm_inv, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha⟩ := cfg_eig_exists cfg4 hA_eq i
    rw [ha]
    dsimp [d]
    split_ifs <;> (change (1 / 2 : ℝ) ≤ _ ∧ _ ≤ 1; norm_num)
  · intro i hβ
    have hi_eig : cfg4.eig i = 1 / 2 := by
      have h := cfg_eig_of_beta_ne_zero cfg4 hA_eq (a₀ := ⟨0, by decide⟩) rfl hβ
      simpa [d] using h
    rw [hi_eig]
    change (1 / 2 : ℝ) ≤ 1 / 2
    norm_num
  · rw [hnorm_inv, hnorm_ideal]
    norm_num
  · rw [hnorm_inv]
    norm_num

end Papers.arxiv_2401_17182
