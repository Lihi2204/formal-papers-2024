module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Rossini, Felix M. Weidner, Joachim
   Ankerhold, Hans A. Kestler, "A Novel Quantum Algorithm for Efficient Attractor Search in Gene
   Regulatory Networks", arXiv:2408.08814, https://arxiv.org/abs/2408.08814. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08814.AmplitudeSuppression

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexample Witnesses for Formalization Notes

This module collects compiling standard-Lean-axiom counterexamples documenting the two formula
discrepancies between the literal text of `arXiv:2408.08814` (`main.tex:155, 163-170`) and the
exact amplitude-suppression theorems proved in `AmplitudeSuppression.lean`:

1. **`main.tex:163-170` (`β = M / N` vs `arcsin(√(M / N))`)**: Using `β = M / N` directly in the
   iteration count `J = ⌈π / (2π - 4β) - 1/2⌉` collapses to `J = 1` for every `0 < M ≤ N`
   (`literalSteps_eq_one_of_pos_le`), failing to suppress the Giacomantonio large-basin regime
   `M = 28, N = 32` for any real angle `φ` (`literalSteps_fails_giacomantonio_large_basin`), and
   also leaving strictly positive residual probability even in the `M / N = 1 / 2 < 3 / 4` regime
   (`literalPhase_fails_suppression_half`).
2. **`main.tex:155` vs `main.tex:157, 159` (Step 1.4 phase sign)**: The prose description on
   `main.tex:155` specifies `e^{-iφ}` on `|0⟩_n` and `e^{iπ} = -1` on all other states, whereas
   the displayed formula `-\hat{I}_0 = -\hat{I} - (e^{iφ} - 1)|0⟩⟨0|` (`main.tex:157`) applies
   `-e^{iφ}` on `|0⟩_n` and `-1` elsewhere (matching the global-phase shift to `e^{+iφ}` on
   `main.tex:159`). The prose operator differs from `negPhaseShiftZero`
   (`proseNegPhaseShiftZero_ne_negPhaseShiftZero`) and cannot suppress a `1/4`-fraction marked set
   in one step for any real angle `φ` (`proseDiffusion_fails_suppression_quarter`).
-/

public section

namespace Papers.arxiv_2408_08814

open Cslib.Quantum Finset Matrix

private lemma star_exp_neg_I_mul_self' (φ : ℝ) :
    star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ : ℂ))) *
      Complex.exp (-Complex.I * (φ : ℂ)) = 1
  rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  have h0 : - -Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma exp_I_mul_mul_exp_neg_I_mul' (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- The literal iteration count formula from `main.tex:163-165` using `β = M / N` directly
instead of the mixing angle `arcsin(√(M / N))`. -/
noncomputable def literalSteps (M N : ℕ) : ℕ :=
  Nat.ceil (Real.pi / (2 * Real.pi - 4 * ((M : ℝ) / N)) - 1 / 2)

/-- The literal phase angle formula from `main.tex:169` using `β = M / N` directly. -/
noncomputable def literalPhase (M N : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sin (Real.pi / (4 * (literalSteps M N : ℝ) + 2)) /
    Real.cos ((M : ℝ) / N))

/-- **Discrepancy witness 1a (`main.tex:163-165`)**: for every `0 < M ≤ N`, the literal
formula with `β = M / N` collapses to `literalSteps M N = 1`, never producing `J ≥ 2` even when
`M / N > 3 / 4`. -/
theorem literalSteps_eq_one_of_pos_le {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    literalSteps M N = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)
  have hβ_pos : 0 < (M : ℝ) / N := div_pos (Nat.cast_pos.mpr hM) hN
  have hβ_le : (M : ℝ) / N ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr hMN)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < 2 * Real.pi - 4 * ((M : ℝ) / N) := by linarith
  have hpos : 0 < Real.pi / (2 * Real.pi - 4 * ((M : ℝ) / N)) - 1 / 2 := by
    have h1 : (1 / 2 : ℝ) < Real.pi / (2 * Real.pi - 4 * ((M : ℝ) / N)) := by
      rw [div_lt_div_iff₀ two_pos hden_pos]
      linarith
    linarith
  have hle1 : Real.pi / (2 * Real.pi - 4 * ((M : ℝ) / N)) - 1 / 2 ≤ 1 := by
    have h1 : Real.pi / (2 * Real.pi - 4 * ((M : ℝ) / N)) ≤ 3 / 2 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    linarith
  have hge1 : 1 ≤ literalSteps M N :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hle1' : literalSteps M N ≤ 1 := Nat.ceil_le.mpr (by norm_num; linarith)
  omega

/-- **Discrepancy witness 1b (`main.tex:111, 163-170`)**: on the 5-gene, 32-state Giacomantonio
large-basin parameters (`M = 28, N = 32`), the literal `β = M / N` formula gives
`literalSteps 28 32 = 1`, for which no real phase angle `φ` suppresses the 28-state basin. -/
theorem literalSteps_fails_giacomantonio_large_basin (B : Finset (Fin 5 → Bool))
    (hB : B.card = 28) (φ : ℝ) :
    0 < measureProb
      (unitaryEquiv (abstractSuppressionOp B φ ^ literalSteps 28 32) uniformState) B := by
  have hcard : Fintype.card (Fin 5 → Bool) = 32 := by simp
  have hlit : literalSteps 28 32 = 1 := literalSteps_eq_one_of_pos_le (by norm_num) (by norm_num)
  have hlt_steps : literalSteps 28 32 < suppressionSteps B.card (Fintype.card (Fin 5 → Bool)) := by
    rw [hlit, hB, hcard, suppressionSteps_twentyeight_thirtytwo]
    norm_num
  exact measureProb_abstractSuppressionOp_pow_pos_of_lt
    (by omega) (by rw [hB, hcard]; norm_num) hlt_steps φ

/-- **Discrepancy witness 1c (`main.tex:163-170`)**: even inside the single-step regime
`M / N = 1 / 2 < 3 / 4` (`n = 1, N = 2, M = 1`), the literal formula `β = M / N` yields a phase
angle `literalPhase 1 2` that fails to suppress the marked state. -/
theorem literalPhase_fails_suppression_half (B : Finset (Fin 1 → Bool)) (hB : B.card = 1) :
    0 < measureProb
      (unitaryEquiv
        (abstractSuppressionOp B (literalPhase 1 2) ^ literalSteps 1 2) uniformState) B := by
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp
  have hlit : literalSteps 1 2 = 1 := literalSteps_eq_one_of_pos_le (by norm_num) (by norm_num)
  rw [measureProb_abstractSuppressionOp_pow_marked (by omega) (by rw [hB, hcard]; norm_num),
    hB, hcard, hlit]
  have hcos_lb : (7 / 8 : ℝ) ≤ Real.cos (1 / 2) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 2 : ℝ))
    linarith
  have hcos_pos : 0 < Real.cos (1 / 2) := by linarith
  have hratio_le : (1 / 2 : ℝ) / Real.cos (1 / 2) ≤ 4 / 7 := by
    rw [div_le_iff₀ hcos_pos]
    linarith
  have hratio_nonneg : 0 ≤ (1 / 2 : ℝ) / Real.cos (1 / 2) := div_nonneg (by norm_num) hcos_pos.le
  have hsin_phi : Real.sin (literalPhase 1 2 / 2) = (1 / 2 : ℝ) / Real.cos (1 / 2) := by
    unfold literalPhase
    rw [hlit, mul_div_cancel_left₀ _ two_ne_zero]
    have hpi6 : Real.pi / (4 * (1 : ℝ) + 2) = Real.pi / 6 := by ring
    norm_num [hpi6, Real.sin_pi_div_six]
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hsinθ : Real.sin (searchAngle 2 1) = (Real.sqrt 2)⁻¹ := by
    have h := sin_searchAngle (N := 2) (t := 1) (by norm_num)
    norm_num at h
    exact h
  have hcosθ : Real.cos (searchAngle 2 1) = (Real.sqrt 2)⁻¹ := by
    have h := cos_searchAngle (N := 2) 1
    norm_num at h
    exact h
  have hrec1 := suppressionRec_one_fst (searchAngle 2 1) (literalPhase 1 2)
  have hcos_phi : Real.cos (literalPhase 1 2) = 1 - 2 * Real.sin (literalPhase 1 2 / 2) ^ 2 := by
    have h2 : literalPhase 1 2 = 2 * (literalPhase 1 2 / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (literalPhase 1 2 / 2)]
  have hval_pos :
      0 < Real.sin (searchAngle 2 1) *
        (2 * (Real.cos (literalPhase 1 2) * Real.cos (searchAngle 2 1) ^ 2 +
          Real.sin (searchAngle 2 1) ^ 2) - 1) := by
    rw [hsinθ, hcosθ, hcos_phi, hsin_phi, inv_pow, Real.sq_sqrt (by norm_num)]
    have hsq : ((1 / 2 : ℝ) / Real.cos (1 / 2)) ^ 2 ≤ (4 / 7) ^ 2 := by nlinarith
    have hsqrt_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    nlinarith
  have ha_ne : (suppressionRec (searchAngle 2 1) (literalPhase 1 2) 1).1 ≠ 0 := by
    rw [hrec1]
    exact_mod_cast hval_pos.ne'
  exact pow_pos (norm_pos_iff.mpr ha_ne) 2

/-- The operator described in the prose of Step 1.4 (`main.tex:155`): phase `e^{-iφ}` on `|x₀⟩`
and `e^{iπ} = -1` on all other basis states. -/
noncomputable def proseNegPhaseShiftZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι) (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ if x = x₀ then Complex.exp (-Complex.I * (φ : ℂ)) else -1,
    diag_mem_unitaryGroup _ fun x ↦ by
      by_cases hx : x = x₀
      · simp only [hx, ↓reduceIte]
        exact star_exp_neg_I_mul_self' φ
      · simp [hx]⟩

/-- **Discrepancy witness 2a (`main.tex:155` vs `main.tex:157`)**: the prose operator applying
`e^{-iφ}` on `|0⟩` and `-1` elsewhere differs from the displayed equation
`-\hat{I}_0 = -\hat{I} - (e^{iφ} - 1)|0⟩⟨0|` (which applies `-e^{iφ}` on `|0⟩`). -/
theorem proseNegPhaseShiftZero_ne_negPhaseShiftZero :
    proseNegPhaseShiftZero (0 : Fin 2) 0 ≠ negPhaseShiftZero (0 : Fin 2) 0 := by
  intro heq
  have h00 := congr_arg
    (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
  rw [negPhaseShiftZero_matrix_apply_self] at h00
  have hLHS : (proseNegPhaseShiftZero (0 : Fin 2) 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) := by
    simp [proseNegPhaseShiftZero]
  rw [hLHS] at h00
  norm_num at h00

/-- The Hadamard-conjugated diffusion operator `-I + (e^{-iφ} + 1)|ψ⟩⟨ψ|` corresponding to the
prose Step 1.4 operator `proseNegPhaseShiftZero`. -/
noncomputable def proseDiffusionOp {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨-(1 : Matrix ι ι ℂ) - (-Complex.exp (-Complex.I * (φ : ℂ)) - 1) • uniformProjMatrix,
    rankOne_phase_mem_unitaryGroup _ (by
      rw [star_neg, neg_mul_neg]
      exact star_exp_neg_I_mul_self' φ)⟩

/-- **Discrepancy witness 2b (`main.tex:155`)**: the prose diffusion operator
`-I + (e^{-iφ} + 1)|ψ⟩⟨ψ|` cannot suppress a `1/4`-fraction marked set (`n = 2, N = 4, M = 1`)
in a single iteration for any real phase angle `φ : ℝ`. -/
theorem proseDiffusion_fails_suppression_quarter (B : Finset (Fin 2 → Bool)) (hB : B.card = 1)
    (φ : ℝ) :
    0 < measureProb
      (unitaryEquiv (proseDiffusionOp φ * phaseShiftNotMarked B φ) uniformState) B := by
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by simp
  rcases Finset.card_eq_one.mp hB with ⟨x₀, rfl⟩
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  set w : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
  have hzw : z * w = 1 := exp_I_mul_mul_exp_neg_I_mul' φ
  have hfirst : (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp x₀ = (1 / 2 : ℂ) := by
    rw [phaseShiftNotMarked_apply, uniformState_apply, hcard]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [h4]
  have hsum :
      ∑ y : Fin 2 → Bool, (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp y =
        (1 + 3 * z) * (1 / 2 : ℂ) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun y : Fin 2 → Bool ↦ (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp y)
      (Finset.mem_univ x₀)
    rw [← hsplit, hfirst]
    have hrest :
        ∑ y ∈ Finset.univ.erase x₀,
            (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp y =
          3 * z * (1 / 2 : ℂ) := by
      have hcongr :
          ∑ y ∈ Finset.univ.erase x₀,
              (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp y =
            ∑ _y ∈ Finset.univ.erase x₀, z * (1 / 2 : ℂ) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
        rw [phaseShiftNotMarked_apply, uniformState_apply, hcard]
        have h4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp [hne, h4, z]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, hcard]
      norm_num [nsmul_eq_mul]
      ring
    rw [hrest]
    ring
  have hamp :
      (unitaryEquiv (proseDiffusionOp φ * phaseShiftNotMarked {x₀} φ) uniformState).ofLp x₀ =
        (w + 3 * z) / 8 := by
    rw [unitaryEquiv_mul, unitaryEquiv_apply]
    change ((-(1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        (-w - 1) • uniformProjMatrix) *ᵥ
      (unitaryEquiv (phaseShiftNotMarked {x₀} φ) uniformState).ofLp) x₀ = _
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      uniformProjMatrix_apply, hcard]
    rw [← Finset.mul_sum, hfirst, hsum]
    norm_num
    linear_combination (3 / 8 : ℂ) * hzw
  have hnorm_pos : 0 < ‖(w + 3 * z) / 8‖ := by
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖3 * z‖ - ‖w‖ ≤ ‖w + 3 * z‖ := by
      have h := norm_sub_norm_le (3 * z) (-w)
      rw [norm_neg, sub_neg_eq_add, add_comm] at h
      exact h
    have h3z : ‖3 * z‖ = 3 := by
      have hz : ‖z‖ = 1 := by
        dsimp only [z]
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, Complex.norm_ofNat, hz, mul_one]
    have hw : ‖w‖ = 1 := by
      dsimp only [w]
      have h : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    linarith
  unfold measureProb
  rw [Finset.sum_singleton, hamp]
  exact pow_pos hnorm_pos 2

end Papers.arxiv_2408_08814
