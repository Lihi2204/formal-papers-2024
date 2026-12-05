module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, "Nonuniform complete
   observability; preservation by output feedback and duality results", arXiv:2410.04656,
   https://arxiv.org/abs/2410.04656. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04656.DualityAndExample
public import Papers.arxiv_2410_04656.OutputFeedback
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Input Feedback Invariance of Nonuniform Complete Controllability and Joint Benchmark

This module formalizes Section 4.2 of `arXiv:2410.04656v1` and provides a concrete
two-dimensional (`Fin 2`) nonautonomous linear control system jointly satisfying all hypotheses
of the paper's main theorems:

1. **Quantitative nonuniform bounded growth under input feedback**: if $A$ has nonuniform bounded
   growth with constants $(K_0, a, \varepsilon)$, $\|L^\top(z)\| \le \mathcal{L} e^{\ell z}$,
   $\|B^\top(z)\| \le \mathcal{B} e^{-\beta z}$, and $\beta - (\varepsilon + \ell) > 0$, then
   $A - BL$ has nonuniform bounded growth on $[0, +\infty)$ with constants
   $(K_0 \exp(K_0 \mathcal{L} \mathcal{B} / (\beta - (\varepsilon + \ell))), a, \varepsilon)$.
2. **Preservation of nonuniform complete controllability under input feedback (Theorem 4.2)**:
   via duality (`isNUCO_iff_isNUCC_dual`) and output feedback invariance of NUCO
   (`isNUCO_iff_outputFeedback_of_nubg`), $(A, B)$ is nonuniformly completely controllable if and
   only if $(A - BL, B)$ is nonuniformly completely controllable.
3. **Non-degenerate two-dimensional joint witness**: an explicit time-varying `Fin 2` system with
   unbounded feedback gains demonstrating joint consistency and non-vacuity of Lemma 4.1,
   Theorem 3.1, Section 3.2, Theorem 4.1, and Theorem 4.2.

## Main declarations

* `Papers.arxiv_2410_04656.hasNonuniformBoundedGrowthWith_sub_inputFeedback`: quantitative
  preservation of nonuniform bounded growth under input feedback $A \mapsto A - BL$.
* `Papers.arxiv_2410_04656.theorem_inputFeedback_invariance`,
  `Papers.arxiv_2410_04656.isNUCC_iff_inputFeedback_of_nubg`: preservation of nonuniform complete
  controllability under input feedback $A \mapsto A - BL$ (Section 4.2, Theorem 4.2).
* `Papers.arxiv_2410_04656.benchmarkPlant`, `Papers.arxiv_2410_04656.benchmarkOutput`,
  `Papers.arxiv_2410_04656.benchmarkOutputGain`, `Papers.arxiv_2410_04656.benchmarkInput`,
  `Papers.arxiv_2410_04656.benchmarkInputGain`,
  `Papers.arxiv_2410_04656.benchmark_joint_main_theorems`: non-degenerate `Fin 2` verification
  of the joint main-theorem hypotheses.

## Source correspondence

* Section 4.2 (lines 695–713): Theorem 4.2 and its duality proof from Theorem 3.1 and Theorem 4.1.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2410_04656

section DualIdentities

private lemma dual_sub_inputFeedback_eq {n p : Type*} [Fintype p]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n p ℝ) (L : ℝ → Matrix p n ℝ) :
    (fun r ↦ -(A r - B r * L r)ᵀ) =
      fun r ↦ -(A r)ᵀ - (-(L r)ᵀ) * (B r)ᵀ := by
  ext r i j
  simp [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply]
  ring

private lemma dual_dual_plant_eq {n : Type*} (A : ℝ → Matrix n n ℝ) :
    (fun r ↦ -(-(A r)ᵀ)ᵀ) = A := by
  ext r i j
  simp

private lemma dual_dual_input_eq {n p : Type*} (B : ℝ → Matrix n p ℝ) :
    (fun r ↦ ((B r)ᵀ)ᵀ) = B := by
  ext r i j
  simp

end DualIdentities

section Theorem42

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Quantitative preservation of nonuniform bounded growth under input feedback $A \mapsto A - BL$
on $[0, +\infty)$. -/
theorem hasNonuniformBoundedGrowthWith_sub_inputFeedback {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {L : ℝ → Matrix p n ℝ} {K₀ a ε ℒ ℬ ℓ β : ℝ}
    (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (hL : IsLocBoundedMeasurable L)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (hℒ : 0 ≤ ℒ) (hℬ : 0 ≤ ℬ)
    (hLbnd : ∀ z : ℝ, 0 ≤ z → ‖(L z)ᵀ‖ ≤ ℒ * Real.exp (ℓ * z))
    (hBbnd : ∀ z : ℝ, 0 ≤ z → ‖(B z)ᵀ‖ ≤ ℬ * Real.exp (-β * z))
    (hbel : 0 < β - (ε + ℓ)) :
    HasNonuniformBoundedGrowthWith (fun t ↦ A t - B t * L t)
      (K₀ * Real.exp (K₀ * ℒ * ℬ / (β - (ε + ℓ)))) (a + ε + ε) ε := by
  have hdual := hasNonuniformBoundedGrowthWith_sub_gain
    (IsLocBoundedMeasurable.neg (IsLocBoundedMeasurable.transpose hA))
    (IsLocBoundedMeasurable.neg (IsLocBoundedMeasurable.transpose hL))
    (IsLocBoundedMeasurable.transpose hB) hN.neg_transpose hℒ hℬ
    (fun z hz ↦ by rw [norm_neg]; exact hLbnd z hz) hBbnd hbel
  rw [← dual_sub_inputFeedback_eq A B L] at hdual
  have hback := hdual.neg_transpose
  rw [dual_dual_plant_eq] at hback
  exact hback

/-- Preservation of nonuniform complete controllability under input feedback $A \mapsto A - BL$
on $[0, +\infty)$ (Section 4.2, Theorem 4.2). -/
theorem theorem_inputFeedback_invariance {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {L : ℝ → Matrix p n ℝ} {K₀ a ε ℒ ℬ ℓ β : ℝ}
    (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (hL : IsLocBoundedMeasurable L)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (hℒ : 0 ≤ ℒ) (hℬ : 0 ≤ ℬ)
    (hLbnd : ∀ z : ℝ, 0 ≤ z → ‖(L z)ᵀ‖ ≤ ℒ * Real.exp (ℓ * z))
    (hBbnd : ∀ z : ℝ, 0 ≤ z → ‖(B z)ᵀ‖ ≤ ℬ * Real.exp (-β * z))
    (hbel : 0 < β - (ε + ℓ)) :
    IsNUCC A B ↔ IsNUCC (fun t ↦ A t - B t * L t) B := by
  have hNA : HasNonuniformBoundedGrowth A :=
    (hasNonuniformBoundedGrowth_iff A).mpr ⟨K₀, a, ε, hN⟩
  have hNÃ : HasNonuniformBoundedGrowth (fun t ↦ A t - B t * L t) :=
    (hasNonuniformBoundedGrowth_iff _).mpr ⟨_, a + ε + ε, ε,
      hasNonuniformBoundedGrowthWith_sub_inputFeedback hA hB hL hN hℒ hℬ hLbnd hBbnd hbel⟩
  have hdual1 : IsNUCO (fun r ↦ -(A r)ᵀ) (fun r ↦ (B r)ᵀ) ↔ IsNUCC A B := by
    have h := isNUCO_iff_isNUCC_dual (A := fun r ↦ -(A r)ᵀ) (C := fun r ↦ (B r)ᵀ) hNA.neg_transpose
    rw [dual_dual_plant_eq, dual_dual_input_eq] at h
    exact h
  have hobs_iff : IsNUCO (fun r ↦ -(A r)ᵀ) (fun r ↦ (B r)ᵀ) ↔
      IsNUCO (fun r ↦ -(A r - B r * L r)ᵀ) (fun r ↦ (B r)ᵀ) := by
    rw [dual_sub_inputFeedback_eq A B L]
    exact isNUCO_iff_outputFeedback_of_nubg
      (IsLocBoundedMeasurable.neg (IsLocBoundedMeasurable.transpose hA))
      (IsLocBoundedMeasurable.neg (IsLocBoundedMeasurable.transpose hL))
      (IsLocBoundedMeasurable.transpose hB)
      hN.neg_transpose hℒ hℬ (fun z hz ↦ by rw [norm_neg]; exact hLbnd z hz) hBbnd hbel
  have hdual2 : IsNUCO (fun r ↦ -(A r - B r * L r)ᵀ) (fun r ↦ (B r)ᵀ) ↔
      IsNUCC (fun t ↦ A t - B t * L t) B := by
    have h := isNUCO_iff_isNUCC_dual
      (A := fun r ↦ -(A r - B r * L r)ᵀ) (C := fun r ↦ (B r)ᵀ) hNÃ.neg_transpose
    rw [dual_dual_plant_eq, dual_dual_input_eq] at h
    exact h
  exact hdual1.symm.trans (hobs_iff.trans hdual2)

/-- Equivalent form of Theorem 4.2 stated directly in terms of $\|L(z)\|$ and $\|B(z)\|$. -/
theorem isNUCC_iff_inputFeedback_of_nubg {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n p ℝ} {L : ℝ → Matrix p n ℝ} {K₀ a ε ℒ ℬ ℓ β : ℝ}
    (hA : IsLocBoundedMeasurable A) (hB : IsLocBoundedMeasurable B)
    (hL : IsLocBoundedMeasurable L)
    (hN : HasNonuniformBoundedGrowthWith A K₀ a ε) (hℒ : 0 ≤ ℒ) (hℬ : 0 ≤ ℬ)
    (hLbnd : ∀ z : ℝ, 0 ≤ z → ‖L z‖ ≤ ℒ * Real.exp (ℓ * z))
    (hBbnd : ∀ z : ℝ, 0 ≤ z → ‖B z‖ ≤ ℬ * Real.exp (-β * z))
    (hbel : 0 < β - (ε + ℓ)) :
    IsNUCC A B ↔ IsNUCC (fun t ↦ A t - B t * L t) B :=
  theorem_inputFeedback_invariance hA hB hL hN hℒ hℬ
    (fun z hz ↦ by
      have htr : ‖(L z)ᵀ‖ = ‖L z‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (L z)
      rw [htr]; exact hLbnd z hz)
    (fun z hz ↦ by
      have htr : ‖(B z)ᵀ‖ = ‖B z‖ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (B z)
      rw [htr]; exact hBbnd z hz) hbel

end Theorem42

/-! ### Non-Degenerate Two-Dimensional Joint Benchmark -/

section NonDegenerateBenchmark

/-- Two-dimensional damped plant $A(t) = -I_2$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkPlant : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ -(1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Time-varying exponentially decaying output matrix $C(t) = e^{-4t} I_2$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkOutput : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t ↦ Real.exp (-4 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Unbounded exponentially growing output feedback gain $K(t) = e^{2t} I_2$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkOutputGain : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t ↦ Real.exp (2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Time-varying exponentially decaying input matrix $B(t) = e^{-4t} I_2$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkInput : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t ↦ Real.exp (-4 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Unbounded exponentially growing state feedback gain $L(t) = e^{2t} I_2$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkInputGain : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t ↦ Real.exp (2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma norm_smul_one_fin2 (c : ℝ) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]

private lemma transitionMatrix_smul_one_fin2 (c t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    transitionMatrix (fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t τ =
      Real.exp (c * (t - τ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun r ↦ Real.exp (c * (r - τ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hX_cont : Continuous X :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
      continuous_const)
  have hX_eq : ∀ r : ℝ, X r = X τ +
      ∫ s in τ..r, (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * X s := by
    intro r
    have hprod : ∀ s : ℝ, (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * X s =
        (c * Real.exp (c * (s - τ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun s ↦ by
      dsimp only [X]; rw [smul_mul_smul_comm, mul_one]
    simp_rw [hprod]
    have hXτ : X τ = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [X]
    rw [hXτ, intervalIntegral.integral_smul_const, ← add_smul]
    have hderiv : ∀ s ∈ Set.uIcc τ r,
        HasDerivAt (fun u ↦ Real.exp (c * (u - τ))) (c * Real.exp (c * (s - τ))) s := fun s _ ↦ by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const τ).const_mul c).exp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable τ r)
    rw [hint, sub_self, mul_zero, Real.exp_zero]
    dsimp only [X]; congr 2; ring
  have huniq := eq_transitionMatrix_mul_of_integral (isLocBoundedMeasurable_const _)
    (a := 0) (b := max t τ) (s := τ) le_rfl (le_max_of_le_right hτ) ⟨hτ, le_max_right t τ⟩
    hX_cont.continuousOn (fun r _ ↦ hX_eq r) t ⟨ht, le_max_left t τ⟩
  simpa only [X, sub_self, mul_zero, Real.exp_zero, one_smul, Matrix.mul_one] using huniq.symm

private lemma benchmarkPlant_nubg : HasNonuniformBoundedGrowthWith benchmarkPlant 1 1 1 := by
  rw [hasNonuniformBoundedGrowthWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun t ht τ hτ ↦ ?_⟩
  have hplant : benchmarkPlant = fun _ ↦ (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r i j; simp [benchmarkPlant]
  rw [hplant, transitionMatrix_smul_one_fin2 _ t τ ht hτ, norm_smul_one_fin2,
    abs_of_pos (Real.exp_pos _), one_mul, one_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [neg_le_abs (t - τ)])

private lemma benchmarkOutput_bounds :
    ∀ t : ℝ, 0 ≤ t →
      (1 * Real.exp (-2 * 4 * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (benchmarkOutput t)ᵀ * benchmarkOutput t ∧
      (benchmarkOutput t)ᵀ * benchmarkOutput t ≤
        (1 * Real.exp (2 * 1 * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro t ht
  have hprod : (benchmarkOutput t)ᵀ * benchmarkOutput t =
      Real.exp (-8 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [benchmarkOutput, Matrix.transpose_smul, Matrix.transpose_one,
      smul_mul_smul_comm, mul_one, ← Real.exp_add]
    congr 1; ring_nf
  rw [hprod]
  refine ⟨?_, ?_⟩
  · have hcoeff : 1 * Real.exp (-2 * 4 * t) = Real.exp (-8 * t) := by ring_nf
    rw [hcoeff]
  · rw [Matrix.le_iff]
    have hdiff : (1 * Real.exp (2 * 1 * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        Real.exp (-8 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (Real.exp (2 * t) - Real.exp (-8 * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← sub_smul]; congr 1; ring_nf
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))

/-- Joint verification that the non-degenerate `Fin 2` system
$(A, B, C, K, L)$ simultaneously satisfies the hypotheses and conclusions of Lemma 4.1,
Theorem 3.1, Section 3.2, Theorem 4.1 (`theorem_observableconK`), and Theorem 4.2
(`theorem_inputFeedback_invariance`). -/
theorem benchmark_joint_main_theorems :
    HasNonuniformBoundedGrowthWith benchmarkPlant 1 1 1 ∧
    IsNUCO benchmarkPlant benchmarkOutput ∧
    IsNUCO (fun t ↦ benchmarkPlant t - benchmarkOutputGain t * benchmarkOutput t)
      benchmarkOutput ∧
    IsNUCC benchmarkPlant benchmarkInput ∧
    IsNUCC (fun t ↦ benchmarkPlant t - benchmarkInput t * benchmarkInputGain t)
      benchmarkInput := by
  have hA : IsLocBoundedMeasurable benchmarkPlant := isLocBoundedMeasurable_const _
  have hC : IsLocBoundedMeasurable benchmarkOutput :=
    IsLocBoundedMeasurable.of_continuous
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const)
  have hK : IsLocBoundedMeasurable benchmarkOutputGain :=
    IsLocBoundedMeasurable.of_continuous
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const)
  have hB : IsLocBoundedMeasurable benchmarkInput := hC
  have hL : IsLocBoundedMeasurable benchmarkInputGain := hK
  have hN := benchmarkPlant_nubg
  have hCnorm : ∀ z : ℝ, 0 ≤ z → ‖benchmarkOutput z‖ ≤ 1 * Real.exp (-4 * z) := fun z _ ↦ by
    dsimp only [benchmarkOutput]
    rw [norm_smul_one_fin2, abs_of_pos (Real.exp_pos _), one_mul]
  have hKnorm : ∀ z : ℝ, 0 ≤ z → ‖benchmarkOutputGain z‖ ≤ 1 * Real.exp (2 * z) := fun z _ ↦ by
    dsimp only [benchmarkOutputGain]
    rw [norm_smul_one_fin2, abs_of_pos (Real.exp_pos _), one_mul]
  have hnuco : IsNUCO benchmarkPlant benchmarkOutput :=
    isNUCO_of_nubg_and_output_bounds hA hC hN zero_lt_one zero_lt_one
      (by positivity) zero_lt_one benchmarkOutput_bounds
  have hnuco_cl : IsNUCO (fun t ↦ benchmarkPlant t - benchmarkOutputGain t * benchmarkOutput t)
      benchmarkOutput :=
    (theorem_observableconK hA hK hC hN zero_le_one zero_le_one hKnorm hCnorm
      (by norm_num : (0 : ℝ) < 4 - (1 + 2))
      (by norm_num : (0 : ℝ) < -1 + 1 + 2)).mp hnuco
  have hnucc : IsNUCC benchmarkPlant benchmarkInput := by
    have hN_dual : HasNonuniformBoundedGrowth (fun r ↦ -(benchmarkPlant r)ᵀ) :=
      ((hasNonuniformBoundedGrowth_iff _).mpr ⟨1, 1, 1, hN⟩).neg_transpose
    have hdual_eq : (fun r ↦ -(benchmarkPlant r)ᵀ) =
        fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r i j; simp [benchmarkPlant, Matrix.one_apply]
    have hdual_C : (fun r ↦ (benchmarkInput r)ᵀ) = benchmarkOutput := by
      ext r i j; simp [benchmarkInput, benchmarkOutput, Matrix.one_apply, eq_comm]
    have hdual_nubg : HasNonuniformBoundedGrowthWith (fun r ↦ -(benchmarkPlant r)ᵀ) 1 1 1 := by
      rw [hasNonuniformBoundedGrowthWith_iff]
      refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun t ht τ hτ ↦ ?_⟩
      rw [hdual_eq, transitionMatrix_smul_one_fin2 _ t τ ht hτ, norm_smul_one_fin2,
        abs_of_pos (Real.exp_pos _), one_mul, one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_abs_self (t - τ)])
    have hnuco_dual : IsNUCO (fun r ↦ -(benchmarkPlant r)ᵀ) (fun r ↦ (benchmarkInput r)ᵀ) := by
      rw [hdual_C]
      exact isNUCO_of_nubg_and_output_bounds
        (IsLocBoundedMeasurable.neg (IsLocBoundedMeasurable.transpose hA)) hC hdual_nubg
        zero_lt_one zero_lt_one (by positivity) zero_lt_one benchmarkOutput_bounds
    have h := (isNUCO_iff_isNUCC_dual
      (A := fun r ↦ -(benchmarkPlant r)ᵀ) (C := fun r ↦ (benchmarkInput r)ᵀ) hN_dual).mp hnuco_dual
    rw [dual_dual_plant_eq, dual_dual_input_eq] at h
    exact h
  have hnucc_cl : IsNUCC (fun t ↦ benchmarkPlant t - benchmarkInput t * benchmarkInputGain t)
      benchmarkInput :=
    (isNUCC_iff_inputFeedback_of_nubg hA hB hL hN zero_le_one zero_le_one hKnorm hCnorm
      (by norm_num : (0 : ℝ) < 4 - (1 + 2))).mp hnucc
  exact ⟨hN, hnuco, hnuco_cl, hnucc, hnucc_cl⟩

end NonDegenerateBenchmark

end Papers.arxiv_2410_04656
