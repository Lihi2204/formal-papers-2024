module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.EventBind
public import Papers.arxiv_2411_01420.Algorithm1Channel

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sample Complexity of Algorithm 1 (Single-POVM, Sequential, and Small-Commutator Bounds)

Formalizes the complete statistical analysis of Algorithm 1 in Sections 3.2, 3.6, 3.7, and 3.8 of
Pulkit Sinha, *Dimension Independent and Computationally Efficient Shadow Tomography*
(`arXiv:2411.01420`):

- Lemma 3.1 (`lem_single_estimation`, `main.tex:432-445`): single-POVM shadow estimation from
  $n$ copies and $k$ ancilla qubits.
- Section 3.6 (`sec_bnd_dv`, `main.tex:502-522`): one-step expectation-value perturbation under
  Hadamard-basis phase kickback.
- Theorem 3.2 (`thm_sample_cmpl`, `main.tex:527-536,547-601`): per-index accuracy of sequential
  Algorithm 1 via Azuma's martingale inequality on the first-order commutator sum and sub-Gaussian
  exponential moments on the second-order sum of squares.
- Corollary 3.3 (`cor_main`, `main.tex:538-543`): simultaneous estimation of all $m$ shadows with
  sample complexity $n = O(\frac{\sqrt{m}}{\epsilon^2}\log\frac{m}{\delta})$.
- Small-commutator refinement (`main.tex:219,634-643`): improved constraints and simultaneous
  sample complexity when $\|[M_i, M_j]\| \le C_{\max}$.

## Main results

- `single_estimation_bound`, `lem_single_estimation`: Lemma 3.1 (`main.tex:432-445`).
- `expectVal_phaseKickback_sub_bound`: one-step perturbation bound (`main.tex:512-521`).
- `first_order_martingale_tail`: Azuma concentration for the first-order perturbation
  (`main.tex:574-579`).
- `second_order_sum_sq_tail`: sub-Gaussian sum-of-squares tail bound (`main.tex:589-599`).
- `thm_sample_cmpl_commutator`, `thm_sample_cmpl`: Theorem 3.2 (`main.tex:527-536,636-641`).
-/

public section

noncomputable section

open Cslib.Quantum Cslib.Probability.PMF Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_01420

/-! ### Helper Bounds on Single-POVM Angle and Estimator -/

section SingleEstimation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma thetaOfEigen_mem_Icc {M : Matrix ι ι ℂ} (hM : IsPOVMElement M)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ι) :
    thetaOfEigen hM.isHermitian n a ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_nonneg : 0 ≤ ∑ r : Fin n, hM.isHermitian.eigenvalues (a r) :=
    Finset.sum_nonneg fun r _ ↦ (isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM (a r)).1
  have hsum_le : ∑ r : Fin n, hM.isHermitian.eigenvalues (a r) ≤ n := by
    calc
      ∑ r : Fin n, hM.isHermitian.eigenvalues (a r)
        ≤ ∑ _r : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ (isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM (a r)).2
      _ = n := by simp
  have havg_nonneg : 0 ≤ (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) := by positivity
  have havg_le : (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr hsum_le
  have htheta : thetaOfEigen hM.isHermitian n a =
      Real.pi / 3 +
        (Real.pi / 3) * ((∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ)) := by
    rw [thetaOfEigen_eq_add]
    ring
  rw [htheta]
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

private lemma sin_sq_thetaOfEigen_mem_Icc {M : Matrix ι ι ℂ} (hM : IsPOVMElement M)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ι) :
    Real.sin (thetaOfEigen hM.isHermitian n a / 2) ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hθ := thetaOfEigen_mem_Icc hM hn a
  have hhalf_lo : Real.pi / 6 ≤ thetaOfEigen hM.isHermitian n a / 2 := by linarith [hθ.1]
  have hhalf_hi : thetaOfEigen hM.isHermitian n a / 2 ≤ Real.pi / 3 := by linarith [hθ.2]
  have hsin_lo : 1 / 2 ≤ Real.sin (thetaOfEigen hM.isHermitian n a / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hhalf_lo
  have hsin_hi : Real.sin (thetaOfEigen hM.isHermitian n a / 2) ≤ Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hhalf_hi
  constructor
  · nlinarith
  · have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]

private lemma shadowEstimator_sin_sq_thetaOfEigen {M : Matrix ι ι ℂ} (hM : IsPOVMElement M)
    {n : ℕ} (hn : 0 < n) (a : Fin n → ι) :
    (6 / Real.pi) * Real.arcsin (Real.sqrt (Real.sin (thetaOfEigen hM.isHermitian n a / 2) ^ 2))
      - 1 = (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) := by
  have hθ := thetaOfEigen_mem_Icc hM hn a
  have hsin_nonneg : 0 ≤ Real.sin (thetaOfEigen hM.isHermitian n a / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])
  rw [Real.sqrt_sq hsin_nonneg,
    Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos]),
    thetaOfEigen_eq_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hpi, hnR]
  ring

/-- General quantitative form of Lemma 3.1 (`main.tex:432-445`): for `0 < ε ≤ 1 / 2`, `0 < δ`,
`k ≥ (8 / ε ^ 2) * log (4 / δ)`, and `n ≥ k` (with `k ≥ 1`), the single-POVM Algorithm 1
estimator has additive error at most `ε` with probability at least `1 - δ`. -/
theorem single_estimation_bound (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : IsPOVMElement M) {n k : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ)
    (hk_pos : 0 < k) (hnk : k ≤ n)
    (hk : (8 / ε ^ 2) * Real.log (4 / δ) ≤ (k : ℝ)) :
    ((algorithm1SinglePMF ρ hρ M hM n k).toOuterMeasure
      {b | ε < |algorithm1Estimate b - expectVal ρ M|}).toReal ≤ δ := by
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hnk
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  rw [algorithm1SinglePMF_eq_bind_eigen]
  let pA := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)
  let ker : (Fin n → ι) → PMF (Fin k → Bool) := fun a ↦
    Cslib.Probability.PMF.pi (fun _ : Fin k ↦ rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a))
  let pre : Set (Fin n → ι) :=
    {a | |(∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) - expectVal ρ M| < ε / 4}
  let fail : Set (Fin k → Bool) := {b | ε < |algorithm1Estimate b - expectVal ρ M|}
  have hexp_k : 2 * Real.exp (-2 * (k : ℝ) * (ε / 4) ^ 2) ≤ δ / 2 := by
    have harg : -Real.log (4 / δ) ≥ -2 * (k : ℝ) * (ε / 4) ^ 2 := by
      have h1 : Real.log (4 / δ) ≤ (k : ℝ) * ε ^ 2 / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ ε ^ 2 / 8)
        have hlhs : (8 / ε ^ 2) * Real.log (4 / δ) * (ε ^ 2 / 8) = Real.log (4 / δ) := by
          field_simp [hε0.ne']
        linarith
      linarith
    have h2 : Real.exp (-2 * (k : ℝ) * (ε / 4) ^ 2) ≤ δ / 4 := by
      calc
        Real.exp (-2 * (k : ℝ) * (ε / 4) ^ 2)
          ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (4 / δ)))⁻¹ := Real.exp_neg _
        _ = (4 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = δ / 4 := by field_simp [hδ0.ne']
    linarith
  have hexp_n : 2 * Real.exp (-2 * (n : ℝ) * (ε / 4) ^ 2) ≤ δ / 2 := by
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hnk
    have hmono : Real.exp (-2 * (n : ℝ) * (ε / 4) ^ 2) ≤
        Real.exp (-2 * (k : ℝ) * (ε / 4) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (ε / 4)]
    linarith
  have hstep : ∀ a ∈ pA.support, a ∈ pre → ((ker a).toOuterMeasure fail).toReal ≤ δ / 2 := by
    intro a _ ha
    have ha_dev : |(∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) -
        expectVal ρ M| < ε / 4 := ha
    set p_a : ℝ := Real.sin (thetaOfEigen hM.isHermitian n a / 2) ^ 2
    have hp_Icc : p_a ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := sin_sq_thetaOfEigen_mem_Icc hM hn_pos a
    have hsub : fail ⊆ {b : Fin k → Bool | (k : ℝ) * (ε / 4) ≤
        |(∑ s : Fin k, if b s then (1 : ℝ) else 0) -
          ∑ _s : Fin k, ∑ x : Bool,
            ((rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a)) x).toReal *
              (if x then (1 : ℝ) else 0)|} := by
      intro b hb
      change ε < |algorithm1Estimate b - expectVal ρ M| at hb
      have hmean_b : ∑ x : Bool,
          ((rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a)) x).toReal *
            (if x then (1 : ℝ) else 0) = p_a := by
        rw [Fintype.sum_bool]
        simp only [rotXBernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true,
          mul_one, mul_zero, add_zero]
        exact ENNReal.toReal_ofReal (sq_nonneg _)
      simp only [Set.mem_ofPred_eq, hmean_b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      by_contra hlt
      push Not at hlt
      have hfrac_dev : |fracOnes b - p_a| < ε / 4 := by
        have hdiff : (∑ s : Fin k, if b s then (1 : ℝ) else 0) - (k : ℝ) * p_a =
            (k : ℝ) * (fracOnes b - p_a) := by
          rw [fracOnes_eq_sum_div]
          field_simp [hkR.ne']
        rw [hdiff, abs_mul, abs_of_pos hkR] at hlt
        exact (mul_lt_mul_iff_right₀ hkR).mp hlt
      have hfrac_Icc : fracOnes b ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
        have h1 := (abs_lt.mp hfrac_dev).1
        have h2 := (abs_lt.mp hfrac_dev).2
        exact ⟨by linarith [hp_Icc.1], by linarith [hp_Icc.2]⟩
      have hp_ext : p_a ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
        ⟨by linarith [hp_Icc.1], by linarith [hp_Icc.2]⟩
      have hest_lip := abs_shadowEstimator_sub_le hfrac_Icc hp_ext
      rw [shadowEstimator_sin_sq_thetaOfEigen hM hn_pos a,
        ← algorithm1Estimate_eq_arcsin] at hest_lip
      have htri : |algorithm1Estimate b - expectVal ρ M| ≤
          |algorithm1Estimate b - (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ)| +
          |(∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) - expectVal ρ M| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (algorithm1Estimate b - (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ))
          ((∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) - expectVal ρ M)
      linarith
    have hhoeff := pi_sum_abs_sub_mean_ge_card_mul
      (p := fun _ : Fin k ↦ rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a))
      (score := fun _ x ↦ if x then (1 : ℝ) else 0)
      (fun _ x _ ↦ by cases x <;> simp) (γ := ε / 4) (by positivity)
    simp only [Fintype.card_fin] at hhoeff
    have hmono : ((ker a).toOuterMeasure fail).toReal ≤
        ((ker a).toOuterMeasure {b : Fin k → Bool | (k : ℝ) * (ε / 4) ≤
          |(∑ s : Fin k, if b s then (1 : ℝ) else 0) -
            ∑ _s : Fin k, ∑ x : Bool,
              ((rotXBernoulliPMF (thetaOfEigen hM.isHermitian n a)) x).toReal *
                (if x then (1 : ℝ) else 0)|}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    exact hmono.trans (hhoeff.trans hexp_k)
  have hbind := toOuterMeasure_bind_failure_toReal_le pA ker pre fail (by positivity) hstep
  have hpre_sub : preᶜ ⊆ {a : Fin n → ι | (n : ℝ) * (ε / 4) ≤
      |(∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) -
        ∑ _r : Fin n, ∑ x : ι,
          ((eigenPMF hM.isHermitian ρ hρ) x).toReal * hM.isHermitian.eigenvalues x|} := by
    intro a ha
    have ha' : ε / 4 ≤ |(∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) -
        expectVal ρ M| := not_lt.mp ha
    have hmean_a : ∑ x : ι,
        ((eigenPMF hM.isHermitian ρ hρ) x).toReal * hM.isHermitian.eigenvalues x =
        expectVal ρ M := by
      have h1 : ∀ x : ι, ((eigenPMF hM.isHermitian ρ hρ) x).toReal =
          eigenProb hM.isHermitian ρ x := fun x ↦ by
        rw [eigenPMF_apply, ENNReal.toReal_ofReal (eigenProb_nonneg hM.isHermitian hρ.posSemidef x)]
      simp_rw [h1]
      exact sum_eigenProb_mul_eigenvalues hM.isHermitian
    simp only [Set.mem_ofPred_eq, hmean_a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hdiff : (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) - (n : ℝ) * expectVal ρ M =
        (n : ℝ) * ((∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) / (n : ℝ) - expectVal ρ M) := by
      field_simp [hnR.ne']
    rw [hdiff, abs_mul, abs_of_pos hnR]
    exact mul_le_mul_of_nonneg_left ha' hnR.le
  have hhoeffA := pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)
    (score := fun _ x ↦ hM.isHermitian.eigenvalues x)
    (fun _ x _ ↦ isHermitian_eigenvalues_mem_Icc_of_isPOVMElement hM x) (γ := ε / 4) (by positivity)
  simp only [Fintype.card_fin] at hhoeffA
  have hA : (pA.toOuterMeasure preᶜ).toReal ≤ δ / 2 :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hpre_sub)).trans
      (hhoeffA.trans hexp_n)
  linarith

/-- Lemma 3.1 (`lem_single_estimation`, `main.tex:432-445`): for `0 < ε ≤ 1 / 2`, `0 < δ ≤ 1 / 2`,
`k ≥ (24 / ε ^ 2) * log (1 / δ)`, and `n ≥ 10 * k`, the single-POVM Algorithm 1 procedure
estimates `𝔼_ρ[M]` within additive error `ε` with probability at least `1 - δ`. -/
theorem lem_single_estimation (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : IsPOVMElement M) {n k : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hk : (24 / ε ^ 2) * Real.log (1 / δ) ≤ (k : ℝ))
    (hn : 10 * k ≤ n) :
    ((algorithm1SinglePMF ρ hρ M hM n k).toOuterMeasure
      {b | ε < |algorithm1Estimate b - expectVal ρ M|}).toReal ≤ δ := by
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog4 : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h4 : (4 : ℝ) / δ = 2 * 2 * (1 / δ) := by ring
    rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hk_pos : 0 < k := by
    have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2
    have hpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
    exact Nat.cast_pos.mp hpos
  have hk' : (8 / ε ^ 2) * Real.log (4 / δ) ≤ (k : ℝ) := by
    have h1 : (8 / ε ^ 2) * Real.log (4 / δ) ≤ (8 / ε ^ 2) * (3 * Real.log (1 / δ)) :=
      mul_le_mul_of_nonneg_left hlog4 (by positivity)
    have h2 : (8 / ε ^ 2) * (3 * Real.log (1 / δ)) = (24 / ε ^ 2) * Real.log (1 / δ) := by ring
    linarith
  exact single_estimation_bound ρ hρ M hM hε0 hε1 hδ0 hk_pos (by omega) hk'

end SingleEstimation

/-! ### One-Step Perturbation and Telescoping Bounds (`sec_bnd_dv`, `main.tex:502-522`) -/

section PerturbationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order commutator coefficient $q_j = \mathrm{Tr}[i [M_j, M_i] \rho_j]$
(`main.tex:517,568`). -/
def firstOrderCoeff (M_j M_i ρ_j : Matrix ι ι ℂ) : ℝ :=
  ((Complex.I • commutator M_j M_i) * ρ_j).trace.re

theorem firstOrderCoeff_eq_re_trace (M_j M_i ρ_j : Matrix ι ι ℂ) :
    firstOrderCoeff M_j M_i ρ_j = ((Complex.I • commutator M_j M_i) * ρ_j).trace.re := by
  rw [firstOrderCoeff]

theorem abs_firstOrderCoeff_le {M_j M_i ρ_j : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ_j) :
    |firstOrderCoeff M_j M_i ρ_j| ≤ ‖commutator M_j M_i‖ := by
  calc
    |firstOrderCoeff M_j M_i ρ_j|
      = |((Complex.I • commutator M_j M_i) * ρ_j).trace.re| := rfl
    _ ≤ ‖((Complex.I • commutator M_j M_i) * ρ_j).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Complex.I • commutator M_j M_i‖ := norm_trace_mul_le_of_isDensityMatrix hρ _
    _ = ‖commutator M_j M_i‖ := by rw [norm_smul, Complex.norm_I, one_mul]

/-- One-step expectation perturbation bound (`sec_bnd_dv`, `main.tex:502-522`):
for POVM elements `M_j, M_i`, density matrix `ρ_j`, `n ≥ 1`, and `|lam| ≤ n`,
`|𝔼_{ρ_{j+1}}[M_i] - 𝔼_{ρ_j}[M_i] - (π * lam / (6 * n)) * Tr[i [M_j, M_i] ρ_j]|
  ≤ (π^2 / 18) * ‖[M_j, M_i]‖ * (lam^2 / n^2)`. -/
theorem expectVal_phaseKickback_sub_bound {ρ_j M_j M_i : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ_j) (hMj : IsPOVMElement M_j) (hMi : IsPOVMElement M_i)
    {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : |lam| ≤ (n : ℝ)) :
    |expectVal (phaseKickback M_j n lam ρ_j) M_i - expectVal ρ_j M_i -
        (Real.pi * lam / (6 * (n : ℝ))) * firstOrderCoeff M_j M_i ρ_j| ≤
      (Real.pi ^ 2 / 18) * ‖commutator M_j M_i‖ * (lam ^ 2 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let α : ℝ := Real.pi * lam / (6 * (n : ℝ))
  let A : Matrix ι ι ℂ := (α : ℂ) • M_j
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hMj.isHermitian.eq]
  have hA_norm : ‖A‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hα_le : |α| ≤ 1 := by
      have h1 : |α| = Real.pi / 6 * (|lam| / (n : ℝ)) := by
        simp only [α, abs_div, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos (by positivity : (0 : ℝ) < 6 * (n : ℝ))]
        ring
      rw [h1]
      have hdiv : |lam| / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlam
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    calc
      |α| * ‖M_j‖ ≤ 1 * 1 := mul_le_mul hα_le (l2_opNorm_le_one_of_isPOVMElement hMj)
        (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hV_eq : phaseKickbackUnitary M_j n lam = NormedSpace.exp (-(Complex.I • A)) := by
    rw [phaseKickbackUnitary_eq_exp]
    congr 1
    simp only [A, α, smul_smul, neg_mul, neg_smul]
  have hVh_eq : (phaseKickbackUnitary M_j n lam)ᴴ = NormedSpace.exp (Complex.I • A) := by
    let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [hV_eq, ← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul,
      Complex.star_def, Complex.conj_I, hA_herm.eq, neg_smul, neg_neg]
  let rem : Matrix ι ι ℂ :=
    NormedSpace.exp (Complex.I • A) * M_i * NormedSpace.exp (-(Complex.I • A)) -
      M_i - Complex.I • commutator A M_i
  have htr_diff : expectVal (phaseKickback M_j n lam ρ_j) M_i - expectVal ρ_j M_i -
      α * firstOrderCoeff M_j M_i ρ_j = (rem * ρ_j).trace.re := by
    have h1 : (M_i * phaseKickback M_j n lam ρ_j).trace =
        (NormedSpace.exp (Complex.I • A) * M_i *
          NormedSpace.exp (-(Complex.I • A)) * ρ_j).trace := by
      rw [phaseKickback_eq_conj, hVh_eq, hV_eq, Matrix.trace_mul_comm]
      have hassoc : NormedSpace.exp (-(Complex.I • A)) * ρ_j * NormedSpace.exp (Complex.I • A) *
          M_i = (NormedSpace.exp (-(Complex.I • A)) * ρ_j) *
            (NormedSpace.exp (Complex.I • A) * M_i) := by simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hcommA : Complex.I • commutator A M_i = (α : ℂ) • (Complex.I • commutator M_j M_i) := by
      simp only [A, commutator_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, mul_comm]
    have hrem_tr : (rem * ρ_j).trace =
        (M_i * phaseKickback M_j n lam ρ_j).trace - (M_i * ρ_j).trace -
          (α : ℂ) * ((Complex.I • commutator M_j M_i) * ρ_j).trace := by
      simp only [rem, sub_mul, Matrix.trace_sub, h1, hcommA, smul_mul_assoc, Matrix.trace_smul,
        smul_eq_mul]
    rw [hrem_tr, expectVal_eq_re_trace, expectVal_eq_re_trace, firstOrderCoeff]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hconj := norm_exp_conj_sub_sub_commutator_le hA_herm hMi.isHermitian hA_norm
  have hcomm2 : ‖commutator A (commutator A M_i)‖ ≤ α ^ 2 * ‖commutator M_j M_i‖ := by
    have heq : commutator A (commutator A M_i) =
        ((α ^ 2 : ℝ) : ℂ) • commutator M_j (commutator M_j M_i) := by
      simp only [A, commutator_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
      push_cast
      rw [sq]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg α)]
    exact mul_le_mul_of_nonneg_left
      (l2_opNorm_commutator_commutator_le_of_isPOVMElement hMj) (sq_nonneg α)
  have hexp2 : (Real.exp 2 - 3) / 4 ≤ 2 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hexp2_nonneg : 0 ≤ (Real.exp 2 - 3) / 4 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  have hα_sq : α ^ 2 = (Real.pi ^ 2 / 36) * (lam ^ 2 / (n : ℝ) ^ 2) := by
    simp only [α]
    ring
  calc
    |expectVal (phaseKickback M_j n lam ρ_j) M_i - expectVal ρ_j M_i -
        (Real.pi * lam / (6 * (n : ℝ))) * firstOrderCoeff M_j M_i ρ_j|
      = |(rem * ρ_j).trace.re| := by rw [htr_diff]
    _ ≤ ‖(rem * ρ_j).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖rem‖ := norm_trace_mul_le_of_isDensityMatrix hρ rem
    _ ≤ ‖commutator A (commutator A M_i)‖ * ((Real.exp 2 - 3) / 4) := hconj
    _ ≤ (α ^ 2 * ‖commutator M_j M_i‖) * 2 :=
        mul_le_mul hcomm2 hexp2 hexp2_nonneg (by positivity)
    _ = (Real.pi ^ 2 / 18) * ‖commutator M_j M_i‖ * (lam ^ 2 / (n : ℝ) ^ 2) := by
        rw [hα_sq]; ring

/-- Prefix extraction on `Fin t → Fin k → Bool` for `j ≤ t`. -/
def takePrefix {t k : ℕ} {j : ℕ} (hjt : j ≤ t) (x : Fin t → Fin k → Bool) :
    Fin j → Fin k → Bool :=
  fun r ↦ x ⟨r.1, lt_of_lt_of_le r.2 hjt⟩

/-- Telescoping bound (`main.tex:560-566`): the drift in `𝔼_{ρ_i}[M_i] - 𝔼_ρ[M_i]` after `i`
rounds is bounded by the first-order martingale sum plus the second-order sum of squares. -/
theorem perturbedState_expectVal_sub_le {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsPOVMElement (M j))
    {C_max : ℝ} (hC : ∀ j : Fin m, ∀ i : Fin m, ‖commutator (M j) (M i)‖ ≤ C_max)
    {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (i : Fin m)
    (x : Fin i.1 → Fin k → Bool) :
    |expectVal (perturbedState ρ M n k i.2.le x) (M i) - expectVal ρ (M i)| ≤
      (Real.pi / (6 * (n : ℝ))) *
        |∑ j : Fin i.1, rademacherSum (x j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))| +
      (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 *
        ∑ j : Fin i.1, rademacherSum (x j) ^ 2 := by
  have hgen : ∀ (t : ℕ) (ht : t ≤ i.1) (y : Fin t → Fin k → Bool),
      |expectVal (perturbedState ρ M n k (ht.trans i.2.le) y) (M i) - expectVal ρ (M i)| ≤
        (Real.pi / (6 * (n : ℝ))) *
          |∑ j : Fin t, rademacherSum (y j) *
            firstOrderCoeff (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)
              (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
                (takePrefix j.2.le y))| +
        (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 *
          ∑ j : Fin t, rademacherSum (y j) ^ 2 := by
    intro t ht y
    have htele : ∀ (s : ℕ) (hs : s ≤ t),
        expectVal (perturbedState ρ M n k ((hs.trans ht).trans i.2.le) (takePrefix hs y)) (M i) -
            expectVal ρ (M i) =
          ∑ j : Fin s,
            (expectVal
              (perturbedState ρ M n k (lt_of_lt_of_le (lt_of_lt_of_le j.2 hs) (ht.trans i.2.le))
                (takePrefix (lt_of_lt_of_le j.2 hs) y)) (M i) -
             expectVal
              (perturbedState ρ M n k
                (le_of_lt (lt_of_lt_of_le (lt_of_lt_of_le j.2 hs) (ht.trans i.2.le)))
                (takePrefix (lt_of_lt_of_le j.2 hs).le y)) (M i)) := by
      intro s hs
      induction s with
      | zero => simp [perturbedState_zero]
      | succ s ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [← ih (Nat.le_of_succ_le hs)]
        ring
    have htele_t := htele t le_rfl
    have hy_id : takePrefix le_rfl y = y := rfl
    rw [hy_id] at htele_t
    let S1 : Fin t → ℝ := fun j ↦
      (Real.pi * rademacherSum (y j) / (6 * (n : ℝ))) *
        firstOrderCoeff (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)
          (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
            (takePrefix j.2.le y))
    let S2 : Fin t → ℝ := fun j ↦
      (expectVal
          (perturbedState ρ M n k (lt_of_lt_of_le j.2 ht |>.trans_le i.2.le)
            (takePrefix j.2 y)) (M i) -
        expectVal
          (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 ht |>.trans_le i.2.le))
            (takePrefix j.2.le y)) (M i)) - S1 j
    have hsum_eq : expectVal (perturbedState ρ M n k (ht.trans i.2.le) y) (M i) -
        expectVal ρ (M i) = (∑ j : Fin t, S1 j) + ∑ j : Fin t, S2 j := by
      rw [htele_t, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [S2]
      ring
    have hS1_eq : |∑ j : Fin t, S1 j| =
        (Real.pi / (6 * (n : ℝ))) *
          |∑ j : Fin t, rademacherSum (y j) *
            firstOrderCoeff (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)
              (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
                (takePrefix j.2.le y))| := by
      have hfac : ∑ j : Fin t, S1 j =
          (Real.pi / (6 * (n : ℝ))) *
            ∑ j : Fin t, rademacherSum (y j) *
              firstOrderCoeff (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
                  (takePrefix j.2.le y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [S1]
        ring
      rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have hS2_le : ∀ j : Fin t, |S2 j| ≤
        (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 * rademacherSum (y j) ^ 2 := fun j ↦ by
      have hlam : |rademacherSum (y j)| ≤ (n : ℝ) := by
        have hk_le : |rademacherSum (y j)| ≤ (k : ℝ) := by
          rw [rademacherSum_eq_sum]
          calc
            |∑ s : Fin k, if y j s then (-1 : ℝ) else 1|
              ≤ ∑ s : Fin k, |if y j s then (-1 : ℝ) else 1| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _s : Fin k, (1 : ℝ) :=
                Finset.sum_congr rfl fun s _ ↦ by cases y j s <;> simp
            _ = k := by simp
        exact hk_le.trans (Nat.cast_le.mpr hkn)
      have hstep_state :
          perturbedState ρ M n k (lt_of_lt_of_le j.2 ht |>.trans_le i.2.le)
            (takePrefix j.2 y) =
          phaseKickback (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) n (rademacherSum (y j))
            (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
              (takePrefix j.2.le y)) := by
        rw [perturbedState_succ]
        rfl
      have hρj := isDensityMatrix_perturbedState hρ (fun r ↦ (hM r).isHermitian) n k
        (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le))) (takePrefix j.2.le y)
      have hbnd := expectVal_phaseKickback_sub_bound hρj
        (hM ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (hM i) hn hlam
      have hC_j := hC ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩ i
      calc
        |S2 j| ≤ (Real.pi ^ 2 / 18) *
              ‖commutator (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)‖ *
              (rademacherSum (y j) ^ 2 / (n : ℝ) ^ 2) := by
            simpa only [S2, S1, hstep_state] using hbnd
        _ ≤ (Real.pi ^ 2 / 18) * C_max * (rademacherSum (y j) ^ 2 / (n : ℝ) ^ 2) := by
            gcongr
        _ = (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 * rademacherSum (y j) ^ 2 := by ring
    calc
      |expectVal (perturbedState ρ M n k (ht.trans i.2.le) y) (M i) - expectVal ρ (M i)|
        = |(∑ j : Fin t, S1 j) + ∑ j : Fin t, S2 j| := by rw [hsum_eq]
      _ ≤ |∑ j : Fin t, S1 j| + |∑ j : Fin t, S2 j| := abs_add_le _ _
      _ ≤ |∑ j : Fin t, S1 j| + ∑ j : Fin t, |S2 j| :=
          add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ (Real.pi / (6 * (n : ℝ))) *
            |∑ j : Fin t, rademacherSum (y j) *
              firstOrderCoeff (M ⟨j.1, lt_of_lt_of_le j.2 (ht.trans i.2.le)⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_of_lt_of_le j.2 (ht.trans i.2.le)))
                  (takePrefix j.2.le y))| +
          ∑ j : Fin t, (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 * rademacherSum (y j) ^ 2 := by
          rw [hS1_eq]
          exact add_le_add_right (Finset.sum_le_sum fun j _ ↦ hS2_le j) _
      _ = _ := by rw [← Finset.mul_sum]
  exact hgen i.1 le_rfl x

end PerturbationBounds

/-! ### Concentration of First-Order Martingale and Second-Order Sum of Squares -/

section ConcentrationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma seqProcess_uniformBool (T : ℕ) :
    seqProcess (fun _ _ ↦ uniformOfFintype Bool) T = uniformOfFintype (Fin T → Bool) := by
  ext h
  rw [seqProcess_apply, uniformOfFintype_apply]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

/-- First-order martingale concentration bound (`eqn_first_order_prob`, `main.tex:567-582,635`):
under uniform prior Hadamard outcomes `x : Fin i.1 → Fin k → Bool`,
`Pr[γ ≤ (π / (6 * n)) * |∑ j, λ_j * q_j|]` is bounded by
`2 * exp(-n^2 * γ^2 / (2 * m * k * (π / 6)^2 * C_max^2))`.
When `C_max = 0` or `k = 0`, the failure probability is `0` for any `γ > 0`. -/
theorem first_order_martingale_tail {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, IsPOVMElement (M j))
    {C_max : ℝ} (hC0 : 0 ≤ C_max)
    (hC : ∀ j : Fin m, ∀ i : Fin m, ‖commutator (M j) (M i)‖ ≤ C_max)
    {n k : ℕ} (hn : 0 < n) (i : Fin m) {γ : ℝ} (hγ : 0 < γ) :
    ((uniformOfFintype (Fin i.1 → Fin k → Bool)).toOuterMeasure
      {x | γ ≤ (Real.pi / (6 * (n : ℝ))) *
        |∑ j : Fin i.1, rademacherSum (x j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))|}).toReal ≤
      if C_max = 0 ∨ k = 0 then 0
      else 2 * Real.exp (-(γ ^ 2 * (n : ℝ) ^ 2) /
        (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hdeg : C_max = 0 ∨ k = 0
  · simp only [hdeg, ↓reduceIte]
    have hempty : {x : Fin i.1 → Fin k → Bool | γ ≤ (Real.pi / (6 * (n : ℝ))) *
        |∑ j : Fin i.1, rademacherSum (x j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : (∑ j : Fin i.1, rademacherSum (x j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases hdeg with rfl | rfl
        · have hρj := isDensityMatrix_perturbedState hρ (fun r ↦ (hM r).isHermitian) n k
            (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x)
          have hq : |firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
              (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))| ≤ 0 :=
            (abs_firstOrderCoeff_le hρj).trans (hC ⟨j.1, lt_trans j.2 i.2⟩ i)
          have hq0 : firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
              (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x)) = 0 :=
            abs_nonpos_iff.mp hq
          simp [hq0]
        · simp [rademacherSum_zero]
      rw [hzero, abs_zero, mul_zero]
      exact hγ
    rw [hempty]
    simp
  · simp only [hdeg, ↓reduceIte]
    push Not at hdeg
    have hC_pos : 0 < C_max := lt_of_le_of_ne hC0 (Ne.symm hdeg.1)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hdeg.2
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
    let extractPref : ∀ {t : ℕ}, (Fin t → Bool) → Fin (t / k) → Fin k → Bool :=
      fun {t} h r s ↦ h ⟨r.1 * k + s.1, by
        have hr : r.1 + 1 ≤ t / k := r.2
        have h1 : (r.1 + 1) * k ≤ (t / k) * k := Nat.mul_le_mul_right k hr
        have h2 : (t / k) * k ≤ t := Nat.div_mul_le_self t k
        have h3 : r.1 * k + s.1 < r.1 * k + k := Nat.add_lt_add_left s.2 (r.1 * k)
        linarith⟩
    let stepCoeff : ∀ (t : ℕ), (Fin t → Bool) → ℝ := fun t h ↦
      if hlt : t / k < i.1 then
        firstOrderCoeff (M ⟨t / k, lt_trans hlt i.2⟩) (M i)
          (perturbedState ρ M n k (le_of_lt (lt_trans hlt i.2)) (extractPref h))
      else 0
    let X : ∀ (t : ℕ), (Fin t → Bool) → ℝ := Nat.rec (fun _ ↦ 0)
      (fun t prev h ↦
        prev (Fin.init h) + (if h (Fin.last t) then (-1 : ℝ) else 1) * stepCoeff t (Fin.init h))
    have hX_succ : ∀ (t : ℕ) (h : Fin t → Bool) (b : Bool),
        X (t + 1) (Fin.snoc h b) = X t h + (if b then (-1 : ℝ) else 1) * stepCoeff t h := by
      intro t h b
      simp [X, Fin.init_snoc, Fin.snoc_last]
    have hcoeff_abs : ∀ (t : ℕ) (h : Fin t → Bool), |stepCoeff t h| ≤ C_max := by
      intro t h
      dsimp only [stepCoeff]
      split_ifs with hlt
      · have hρt := isDensityMatrix_perturbedState hρ (fun r ↦ (hM r).isHermitian) n k
          (le_of_lt (lt_trans hlt i.2)) (extractPref h)
        exact (abs_firstOrderCoeff_le hρt).trans (hC ⟨t / k, lt_trans hlt i.2⟩ i)
      · simp [hC0]
    let e : (Fin i.1 → Fin k → Bool) ≃ (Fin (i.1 * k) → Bool) :=
      { toFun := fun x t ↦
          x ⟨t.1 / k, (Nat.div_lt_iff_lt_mul hk_pos).mpr t.2⟩ ⟨t.1 % k, Nat.mod_lt t.1 hk_pos⟩
        invFun := fun h j s ↦ h ⟨j.1 * k + s.1, by
          have hj : j.1 + 1 ≤ i.1 := j.2
          have h1 : (j.1 + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
          have h2 : j.1 * k + s.1 < j.1 * k + k := Nat.add_lt_add_left s.2 (j.1 * k)
          linarith⟩
        left_inv := fun x ↦ by
          ext j s
          have hd : (j.1 * k + s.1) / k = j.1 := by
            rw [mul_comm j.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt s.2, add_zero]
          have hm : (j.1 * k + s.1) % k = s.1 := by
            rw [mul_comm j.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
          have h1 : (⟨(j.1 * k + s.1) / k, (Nat.div_lt_iff_lt_mul hk_pos).mpr (by
            have hj : j.1 + 1 ≤ i.1 := j.2
            have h1 : (j.1 + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
            have h2 : j.1 * k + s.1 < j.1 * k + k := Nat.add_lt_add_left s.2 (j.1 * k)
            linarith)⟩ : Fin i.1) = j := Fin.ext hd
          have h2 : (⟨(j.1 * k + s.1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = s := Fin.ext hm
          exact congrArg₂ x h1 h2
        right_inv := fun h ↦ by
          ext t
          have hdm : t.1 / k * k + t.1 % k = t.1 := by
            rw [mul_comm]; exact Nat.div_add_mod t.1 k
          exact congrArg h (Fin.ext hdm) }
    have hX_eq : ∀ (x : Fin i.1 → Fin k → Bool),
        X (i.1 * k) (e x) = ∑ j : Fin i.1, rademacherSum (x j) *
          firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
            (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x)) := by
      intro x
      have hrec : ∀ (j : ℕ) (hj : j ≤ i.1),
          X (j * k) (fun t : Fin (j * k) ↦
            e x ⟨t.1, lt_of_lt_of_le t.2 (Nat.mul_le_mul_right k hj)⟩) =
            ∑ r : Fin j, rademacherSum (x ⟨r.1, lt_of_lt_of_le r.2 hj⟩) *
              firstOrderCoeff (M ⟨r.1, lt_trans (lt_of_lt_of_le r.2 hj) i.2⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_trans (lt_of_lt_of_le r.2 hj) i.2))
                  (takePrefix (lt_of_lt_of_le r.2 hj).le x)) := by
        intro j hj
        induction j with
        | zero =>
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          have h0 : ∀ (a : ℕ) (ha : a = 0) (u : Fin a → Bool), X a u = 0 := by
            rintro _ rfl _; rfl
          exact h0 (0 * k) (Nat.zero_mul k) _
        | succ j ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (Nat.le_of_succ_le hj)]
          have hinner : ∀ (s : ℕ) (hs : s ≤ k),
              X (j * k + s)
                (fun t : Fin (j * k + s) ↦ e x ⟨t.1, by
                  have h1 : (j + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
                  linarith [t.2]⟩) =
              X (j * k)
                (fun t : Fin (j * k) ↦ e x ⟨t.1, lt_of_lt_of_le t.2
                  (Nat.mul_le_mul_right k (Nat.le_of_succ_le hj))⟩) +
              (∑ u : Fin s, if x ⟨j, hj⟩ ⟨u.1, lt_of_lt_of_le u.2 hs⟩ then (-1 : ℝ) else 1) *
                firstOrderCoeff (M ⟨j, lt_trans hj i.2⟩) (M i)
                  (perturbedState ρ M n k (le_of_lt (lt_trans hj i.2))
                    (takePrefix (Nat.le_of_succ_le hj) x)) := by
            intro s hs
            induction s with
            | zero => simp
            | succ s ihs =>
              let hfull : Fin (j * k + s + 1) → Bool := fun t ↦
                e x ⟨t.1, by
                  have h1 : (j + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
                  linarith [t.2]⟩
              let hprev : Fin (j * k + s) → Bool := fun t ↦
                e x ⟨t.1, by
                  have h1 : (j + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
                  linarith [t.2]⟩
              have hdiv_eq : (j * k + s) / k = j := by
                rw [mul_comm j k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hs, add_zero]
              have hmod_eq : (j * k + s) % k = s := by
                rw [mul_comm j k, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
              have hsnoc : hfull = Fin.snoc hprev (x ⟨j, hj⟩ ⟨s, hs⟩) := by
                ext t
                refine Fin.lastCases ?_ ?_ t
                · simp only [hfull, Fin.snoc_last, e, Equiv.coe_fn_mk, Fin.val_last]
                  exact congrArg₂ x (Fin.ext hdiv_eq) (Fin.ext hmod_eq)
                · intro t'
                  simp [hfull, hprev]
              have hcoeff_eq : stepCoeff (j * k + s) hprev =
                  firstOrderCoeff (M ⟨j, lt_trans hj i.2⟩) (M i)
                    (perturbedState ρ M n k (le_of_lt (lt_trans hj i.2))
                      (takePrefix (Nat.le_of_succ_le hj) x)) := by
                have hlt : (j * k + s) / k < i.1 := by rw [hdiv_eq]; exact hj
                simp only [stepCoeff, hlt, ↓reduceDIte]
                have hstate_eq :
                    perturbedState ρ M n k (le_of_lt (lt_trans hlt i.2)) (extractPref hprev) =
                    perturbedState ρ M n k (le_of_lt (lt_trans hj i.2))
                      (takePrefix (Nat.le_of_succ_le hj) x) := by
                  have hfn : ∀ (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) (hab : a = b)
                      (u : Fin a → Fin k → Bool) (v : Fin b → Fin k → Bool)
                      (huv : ∀ (r : Fin a) (c : Fin k), u r c = v ⟨r.1, hab ▸ r.2⟩ c),
                      perturbedState ρ M n k ha u = perturbedState ρ M n k hb v := by
                    rintro a _ ha hb rfl u v huv
                    congr 1; ext r c; exact huv r c
                  refine hfn _ _ _ _ hdiv_eq _ _ fun r c ↦ ?_
                  simp only [extractPref, hprev, takePrefix, e, Equiv.coe_fn_mk]
                  have hd : (r.1 * k + c.1) / k = r.1 := by
                    rw [mul_comm r.1 k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt c.2, add_zero]
                  have hm : (r.1 * k + c.1) % k = c.1 := by
                    rw [mul_comm r.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
                  exact congrArg₂ x (Fin.ext hd) (Fin.ext hm)
                rw [hstate_eq]
                congr 2
                exact Fin.ext hdiv_eq
              change X (j * k + s + 1) hfull = _
              rw [hsnoc, hX_succ, ihs (Nat.le_of_succ_le hs), hcoeff_eq, Fin.sum_univ_castSucc,
                add_mul, add_assoc]
              rfl
          have hk_step := hinner k le_rfl
          have hmul_eq : (j + 1) * k = j * k + k := by ring
          have hcast : X ((j + 1) * k)
              (fun t : Fin ((j + 1) * k) ↦ e x ⟨t.1, lt_of_lt_of_le t.2
                (Nat.mul_le_mul_right k hj)⟩) =
              X (j * k + k)
                (fun t : Fin (j * k + k) ↦ e x ⟨t.1, by
                  have h1 : (j + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hj
                  linarith [t.2]⟩) := by
            have hfn : ∀ (a b : ℕ) (hab : a = b) (u : Fin a → Bool) (v : Fin b → Bool)
                (huv : ∀ t : Fin a, u t = v ⟨t.1, hab ▸ t.2⟩), X a u = X b v := by
              rintro a _ rfl u v huv
              congr 1; ext t; exact huv t
            exact hfn _ _ hmul_eq _ _ fun _ ↦ rfl
          rw [hcast, hk_step, rademacherSum_eq_sum]
      simpa using hrec i.1 le_rfl
    have hmap : (uniformOfFintype (Fin i.1 → Fin k → Bool)).map e =
        uniformOfFintype (Fin (i.1 * k) → Bool) :=
      uniformOfFintype_map_equiv e
    let γ' : ℝ := γ * (6 * (n : ℝ) / Real.pi)
    have hγ'_nonneg : 0 ≤ γ' := by positivity
    have hevent_eq :
        ((uniformOfFintype (Fin i.1 → Fin k → Bool)).toOuterMeasure
          {x | γ ≤ (Real.pi / (6 * (n : ℝ))) *
            |∑ j : Fin i.1, rademacherSum (x j) *
              firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2))
                  (takePrefix j.2.le x))|}).toReal =
        ((seqProcess (fun _ _ ↦ uniformOfFintype Bool) (i.1 * k)).toOuterMeasure
          {h | γ' ≤ |X (i.1 * k) h - X 0 Fin.elim0|}).toReal := by
      rw [seqProcess_uniformBool, ← hmap, PMF.toOuterMeasure_map_apply]
      congr 2
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hX_eq x]
      have hX0 : X 0 Fin.elim0 = 0 := rfl
      rw [hX0, sub_zero]
      have hpos : 0 < Real.pi / (6 * (n : ℝ)) := by positivity
      constructor
      · intro hx
        have h1 := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ) / Real.pi)
        have h2 : Real.pi / (6 * (n : ℝ)) *
            |∑ j : Fin i.1, rademacherSum (x j) *
              firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))| *
            (6 * (n : ℝ) / Real.pi) =
            |∑ j : Fin i.1, rademacherSum (x j) *
              firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
                (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))| := by
          field_simp [Real.pi_ne_zero, hn_pos.ne']
        linarith
      · intro hx
        have h1 := mul_le_mul_of_nonneg_left hx hpos.le
        have h2 : Real.pi / (6 * (n : ℝ)) * γ' = γ := by
          simp only [γ']; field_simp [Real.pi_ne_zero, hn_pos.ne']
        linarith
    rw [hevent_eq]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · have hempty : {h : Fin (i.1 * k) → Bool | γ' ≤ |X (i.1 * k) h - X 0 Fin.elim0|} = ∅ := by
        ext h
        have hX_zero : X (i.1 * k) h = 0 := by
          have : ∀ (a : ℕ) (ha : a = 0) (u : Fin a → Bool), X a u = 0 := by
            rintro _ rfl _; rfl
          exact this (i.1 * k) (by simp [hi0]) h
        have hX0 : X 0 Fin.elim0 = 0 := rfl
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hX_zero, hX0,
          sub_zero, abs_zero]
        positivity
      rw [hempty, measure_empty, ENNReal.toReal_zero]
      positivity
    · have hazuma := seqProcess_abs_sub_ge_le
        (step := fun _ _ ↦ uniformOfFintype Bool) (X := X) (c := fun _ ↦ 2 * C_max) (n := i.1 * k)
        (hmean := fun t _ h _ ↦ by
          rw [tsum_fintype, Fintype.sum_bool]
          simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, hX_succ, ↓reduceIte, Bool.false_eq_true]
          ring)
        (hrange := fun t _ h _ ↦ by
          refine ⟨X t h - C_max, X t h + C_max, by ring_nf; exact le_rfl, fun b _ ↦ ?_⟩
          rw [hX_succ]
          have hc := abs_le.mp (hcoeff_abs t h)
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
            constructor <;> linarith [hc.1, hc.2])
        hγ'_nonneg
      refine hazuma.trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
      have hi_le_m : (i.1 : ℝ) ≤ m := Nat.cast_le.mpr i.2.le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hLHS : -2 * γ' ^ 2 / ((i.1 : ℝ) * (k : ℝ) * (2 * C_max) ^ 2) =
          -(γ ^ 2 * (n : ℝ) ^ 2) / (2 * (i.1 : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2) := by
        simp only [γ']
        field_simp [Real.pi_ne_zero, hn_pos.ne', hC_pos.ne',
          (Nat.cast_pos.mpr hi_pos).ne', (Nat.cast_pos.mpr hk_pos).ne']
      rw [hLHS, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- Exponential square-moment bound for the Rademacher sum `rademacherSum` (`main.tex:587-591`):
`(((2 : ℝ) ^ k)⁻¹) * ∑ x : Fin k → Bool, Real.exp ((rademacherSum x)^2 / (6 * k)) ≤ 2`. -/
theorem rademacherSum_exp_sq_avg_le_two (k : ℕ) :
    (((2 : ℝ) ^ k)⁻¹) * ∑ x : Fin k → Bool, Real.exp (rademacherSum x ^ 2 / (6 * (k : ℝ))) ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x ↦ funext fun s ↦ Fin.elim0 s
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [rademacherSum_zero]
    · intro x _ hx; exact (hx (huniq x)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · let : MeasurableSpace (Fin k → Bool) := ⊤
    let μ : Measure (Fin k → Bool) := (uniformOfFintype (Fin k → Bool)).toMeasure
    have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
    have hμ_sing : ∀ x : Fin k → Bool, μ {x} = ((2 : ℝ≥0∞) ^ k)⁻¹ := fun x ↦ by
      simp only [μ, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
        uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    have hμ_real : ∀ x : Fin k → Bool, (μ {x}).toReal = ((2 : ℝ) ^ k)⁻¹ := fun x ↦ by
      rw [hμ_sing x, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hint_eq : ∀ f : (Fin k → Bool) → ℝ,
        ∫ x, f x ∂μ = (((2 : ℝ) ^ k)⁻¹) * ∑ x : Fin k → Bool, f x := fun f ↦ by
      rw [integral_fintype (Integrable.of_finite), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Measure.real, hμ_real x, smul_eq_mul]
    have hsubG : HasSubgaussianMGF rademacherSum (k : ℝ≥0) μ := by
      refine ⟨fun t ↦ Integrable.of_finite, fun t ↦ ?_⟩
      rw [mgf, hint_eq]
      have hfactor : ∑ x : Fin k → Bool, Real.exp (t * rademacherSum x) =
          (Real.exp t + Real.exp (-t)) ^ k := by
        have hpt : ∀ x : Fin k → Bool,
            Real.exp (t * rademacherSum x) =
              ∏ s : Fin k, Real.exp (t * if x s then (-1 : ℝ) else 1) := fun x ↦ by
          rw [rademacherSum_eq_sum, Finset.mul_sum, Real.exp_sum]
        simp_rw [hpt]
        rw [← Fintype.prod_sum
          (fun (_ : Fin k) (b : Bool) ↦ Real.exp (t * if b then (-1 : ℝ) else 1))]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_neg_one, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]
      rw [hfactor, ← inv_pow, ← mul_pow]
      have hcosh : (2 : ℝ)⁻¹ * (Real.exp t + Real.exp (-t)) ≤ Real.exp (t ^ 2 / 2) := by
        have hc : (2 : ℝ)⁻¹ * (Real.exp t + Real.exp (-t)) = Real.cosh t := by
          rw [Real.cosh_eq]; ring
        rw [hc]
        exact Real.cosh_le_exp_half_sq t
      calc
        ((2 : ℝ)⁻¹ * (Real.exp t + Real.exp (-t))) ^ k
          ≤ (Real.exp (t ^ 2 / 2)) ^ k := pow_le_pow_left₀ (by positivity) hcosh k
        _ = Real.exp ((k : ℝ≥0) * t ^ 2 / 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            simp only [NNReal.coe_natCast]
            ring
    have hnorm : subGaussianNorm rademacherSum μ ≤ ENNReal.ofReal (Real.sqrt (6 * (k : ℝ))) := by
      simpa only [NNReal.coe_natCast] using subGaussianNorm_le_of_hasSubgaussianMGF hsubG
    have hK_pos : 0 < Real.sqrt (6 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hmeas : AEMeasurable rademacherSum μ := (measurable_from_top).aemeasurable
    have hlint := lintegral_exp_div_sq_le_two_of_subGaussianNorm_le hmeas hK_pos hnorm
    have hsq : Real.sqrt (6 * (k : ℝ)) ^ 2 = 6 * (k : ℝ) := Real.sq_sqrt (by positivity)
    simp_rw [hsq] at hlint
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (rademacherSum x ^ 2 / (6 * (k : ℝ)))) ∂μ =
        ENNReal.ofReal ((((2 : ℝ) ^ k)⁻¹) *
          ∑ x : Fin k → Bool, Real.exp (rademacherSum x ^ 2 / (6 * (k : ℝ)))) := by
      rw [lintegral_fintype]
      simp_rw [hμ_sing]
      rw [← Finset.sum_mul, mul_comm, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    rw [hlint_eq] at hlint
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlint

/-- Second-order sum-of-squares tail bound (`main.tex:589-599`):
under uniform `x : Fin i.1 → Fin k → Bool`,
`Pr[α ≤ ∑ j, (rademacherSum (x j))^2] ≤ 2^m * exp(-α / (6 * k))`. -/
theorem second_order_sum_sq_tail {m k : ℕ} (hk : 0 < k) (i : Fin m) {α : ℝ} :
    ((uniformOfFintype (Fin i.1 → Fin k → Bool)).toOuterMeasure
      {x | α ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2}).toReal ≤
      (2 : ℝ) ^ m * Real.exp (-α / (6 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hexp_prod : (((2 : ℝ) ^ (i.1 * k))⁻¹) *
      ∑ x : Fin i.1 → Fin k → Bool,
        Real.exp ((∑ j : Fin i.1, rademacherSum (x j) ^ 2) / (6 * (k : ℝ))) ≤ (2 : ℝ) ^ i.1 := by
    have hpt : ∀ x : Fin i.1 → Fin k → Bool,
        Real.exp ((∑ j : Fin i.1, rademacherSum (x j) ^ 2) / (6 * (k : ℝ))) =
          ∏ j : Fin i.1, Real.exp (rademacherSum (x j) ^ 2 / (6 * (k : ℝ))) := fun x ↦ by
      rw [Finset.sum_div, Real.exp_sum]
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (_ : Fin i.1) (y : Fin k → Bool) ↦
      Real.exp (rademacherSum y ^ 2 / (6 * (k : ℝ))))]
    rw [mul_comm i.1 k, pow_mul, ← inv_pow]
    have hconst_prod : (((2 : ℝ) ^ k)⁻¹) ^ i.1 = ∏ _j : Fin i.1, ((2 : ℝ) ^ k)⁻¹ := by
      simp [Finset.prod_const]
    rw [hconst_prod, ← Finset.prod_mul_distrib]
    calc
      ∏ _j : Fin i.1, (((2 : ℝ) ^ k)⁻¹ *
          ∑ y : Fin k → Bool, Real.exp (rademacherSum y ^ 2 / (6 * (k : ℝ))))
        ≤ ∏ _j : Fin i.1, (2 : ℝ) := by
          gcongr
          exact rademacherSum_exp_sq_avg_le_two k
      _ = (2 : ℝ) ^ i.1 := by simp
  have hmarkov : ((uniformOfFintype (Fin i.1 → Fin k → Bool)).toOuterMeasure
      {x | α ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2}).toReal *
      Real.exp (α / (6 * (k : ℝ))) ≤ (2 : ℝ) ^ i.1 := by
    rw [toOuterMeasure_apply_toReal]
    have hcard : ∀ x : Fin i.1 → Fin k → Bool,
        ((uniformOfFintype (Fin i.1 → Fin k → Bool)) x).toReal = ((2 : ℝ) ^ (i.1 * k))⁻¹ := by
      intro x
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        pow_mul, mul_comm]
    simp_rw [hcard, Finset.sum_mul]
    calc
      ∑ x : Fin i.1 → Fin k → Bool,
          (if x ∈ {x | α ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2}
            then ((2 : ℝ) ^ (i.1 * k))⁻¹ else 0) * Real.exp (α / (6 * (k : ℝ)))
        ≤ ∑ x : Fin i.1 → Fin k → Bool,
            ((2 : ℝ) ^ (i.1 * k))⁻¹ *
              Real.exp ((∑ j : Fin i.1, rademacherSum (x j) ^ 2) / (6 * (k : ℝ))) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : α ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx (by positivity))) (by positivity)
          · simp only [Set.mem_ofPred_eq, hx, ↓reduceIte, zero_mul]
            positivity
      _ = (((2 : ℝ) ^ (i.1 * k))⁻¹) * ∑ x : Fin i.1 → Fin k → Bool,
            Real.exp ((∑ j : Fin i.1, rademacherSum (x j) ^ 2) / (6 * (k : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ i.1 := hexp_prod
  have h1 : ((uniformOfFintype (Fin i.1 → Fin k → Bool)).toOuterMeasure
      {x | α ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2}).toReal ≤
      (2 : ℝ) ^ i.1 * Real.exp (-α / (6 * (k : ℝ))) := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov
  have h2pow : (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two i.2.le
  exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le)

end ConcentrationBounds

/-! ### Theorem 3.2, Corollary 3.3, and Small-Commutator Refinement -/

section MainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Small-commutator version of Theorem 3.2 (`main.tex:634-642`): when all pairwise commutators
satisfy `‖[M_j, M_i]‖ ≤ C_max`, Algorithm 1 estimates any fixed `𝔼_ρ[M_i]` within additive error
`ε` with probability at least `1 - δ` under the four constraints with absolute constants
`c_0 = 360`, `c_1 = π`, `c_2 = π^2`, `C = 2`. -/
theorem thm_sample_cmpl_commutator {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j))
    {C_max : ℝ} (hC0 : 0 ≤ C_max)
    (hC : ∀ j : Fin m, ∀ i : Fin m, ‖commutator (M j) (M i)‖ ≤ C_max)
    {n k : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hk : 360 * (1 / ε ^ 2) * Real.log (1 / δ) ≤ (k : ℝ))
    (hnk : 10 * k ≤ n)
    (hfirst : 2 * Real.pi ^ 2 * C_max ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) *
        Real.log (1 / δ) ≤ (n : ℝ) ^ 2)
    (hsecond : Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * C_max * Real.log 2 +
        Real.pi ^ 2 * 2 ^ 2 * C_max * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ) ≤ ε)
    (i : Fin m) :
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  have hlog2 : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2
  have hk_pos : 0 < k := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.2
  -- Rewrite via exact i-th marginal `algorithm1PMF_map_eval`.
  have hmap_eq : ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal =
      (((algorithm1PMF ρ hρ M hM n k).map (fun b ↦ b i)).toOuterMeasure
        {bi | ε < |algorithm1Estimate bi - expectVal ρ (M i)|}).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap_eq, algorithm1PMF_map_eval]
  let u := uniformOfFintype (Fin i.1 → Fin k → Bool)
  let ker : (Fin i.1 → Fin k → Bool) → PMF (Fin k → Bool) := fun x ↦
    algorithm1SinglePMF (perturbedState ρ M n k i.2.le x)
      (isDensityMatrix_perturbedState hρ (fun j ↦ (hM j).isHermitian) n k i.2.le x)
      (M i) (hM i) n k
  let pre : Set (Fin i.1 → Fin k → Bool) :=
    {x | |expectVal (perturbedState ρ M n k i.2.le x) (M i) - expectVal ρ (M i)| ≤ 2 * ε / 3}
  let fail : Set (Fin k → Bool) := {bi | ε < |algorithm1Estimate bi - expectVal ρ (M i)|}
  -- Step 1: conditioned on `x ∈ pre`, single-POVM estimation fails with probability `≤ δ / 4`.
  have hstep : ∀ x ∈ u.support, x ∈ pre → ((ker x).toOuterMeasure fail).toReal ≤ δ / 4 := by
    intro x _ hx
    have hx' : |expectVal (perturbedState ρ M n k i.2.le x) (M i) - expectVal ρ (M i)| ≤
        2 * ε / 3 := hx
    have hsub : fail ⊆ {bi | ε / 3 < |algorithm1Estimate bi -
        expectVal (perturbedState ρ M n k i.2.le x) (M i)|} := by
      intro bi hbi
      change ε < |algorithm1Estimate bi - expectVal ρ (M i)| at hbi
      change ε / 3 < |algorithm1Estimate bi - expectVal (perturbedState ρ M n k i.2.le x) (M i)|
      have htri : |algorithm1Estimate bi - expectVal ρ (M i)| ≤
          |algorithm1Estimate bi - expectVal (perturbedState ρ M n k i.2.le x) (M i)| +
          |expectVal (perturbedState ρ M n k i.2.le x) (M i) - expectVal ρ (M i)| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (algorithm1Estimate bi - expectVal (perturbedState ρ M n k i.2.le x) (M i))
          (expectVal (perturbedState ρ M n k i.2.le x) (M i) - expectVal ρ (M i))
      linarith
    have hlog16 : Real.log (4 / (δ / 4)) ≤ 5 * Real.log (1 / δ) := by
      have h16 : (4 : ℝ) / (δ / 4) = 2 * 2 * 2 * 2 * (1 / δ) := by ring
      rw [h16, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hk_single : (8 / (ε / 3) ^ 2) * Real.log (4 / (δ / 4)) ≤ (k : ℝ) := by
      have h1 : (8 / (ε / 3) ^ 2) * Real.log (4 / (δ / 4)) ≤
          (72 / ε ^ 2) * (5 * Real.log (1 / δ)) := by
        have h72 : 8 / (ε / 3) ^ 2 = 72 / ε ^ 2 := by field_simp [hε0.ne']; ring
        rw [h72]
        exact mul_le_mul_of_nonneg_left hlog16 (by positivity)
      have h2 : (72 / ε ^ 2) * (5 * Real.log (1 / δ)) = 360 * (1 / ε ^ 2) * Real.log (1 / δ) := by
        ring
      linarith
    have hsing := single_estimation_bound (perturbedState ρ M n k i.2.le x)
      (isDensityMatrix_perturbedState hρ (fun j ↦ (hM j).isHermitian) n k i.2.le x)
      (M i) (hM i) (by positivity : 0 < ε / 3) (by linarith) (by positivity : 0 < δ / 4)
      hk_pos (by omega : k ≤ n) hk_single
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)).trans
      hsing
  have hbind := toOuterMeasure_bind_failure_toReal_le u ker pre fail (by positivity) hstep
  -- Step 2: decompose `preᶜ` into first-order (`≥ ε / 3`) and second-order (`≥ ε / 3`) events.
  let E1 : Set (Fin i.1 → Fin k → Bool) :=
    {x | ε / 3 ≤ (Real.pi / (6 * (n : ℝ))) *
      |∑ j : Fin i.1, rademacherSum (x j) *
        firstOrderCoeff (M ⟨j.1, lt_trans j.2 i.2⟩) (M i)
          (perturbedState ρ M n k (le_of_lt (lt_trans j.2 i.2)) (takePrefix j.2.le x))|}
  let E2 : Set (Fin i.1 → Fin k → Bool) :=
    {x | ε / 3 ≤ (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2 *
      ∑ j : Fin i.1, rademacherSum (x j) ^ 2}
  have hpre_sub : preᶜ ⊆ E1 ∪ E2 := by
    intro x hx
    have hx' : 2 * ε / 3 < |expectVal (perturbedState ρ M n k i.2.le x) (M i) -
        expectVal ρ (M i)| := not_le.mp hx
    have htel := perturbedState_expectVal_sub_le hρ hM hC hn_pos (by omega) i x
    by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, Set.mem_ofPred_eq, not_le] at hnot
    linarith
  have hunion : (u.toOuterMeasure preᶜ).toReal ≤
      (u.toOuterMeasure E1).toReal + (u.toOuterMeasure E2).toReal := by
    have h1 : u.toOuterMeasure preᶜ ≤ u.toOuterMeasure E1 + u.toOuterMeasure E2 :=
      (MeasureTheory.measure_mono hpre_sub).trans (MeasureTheory.measure_union_le E1 E2)
    exact ENNReal.toReal_le_add h1 (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hlog4 : Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
    have h4 : (4 : ℝ) / δ = 2 * 2 * (1 / δ) := by ring
    rw [h4, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  -- Step 2a: bound `(u.toOuterMeasure E1).toReal ≤ δ / 2`.
  have hE1 : (u.toOuterMeasure E1).toReal ≤ δ / 2 := by
    have ht := first_order_martingale_tail hρ hM hC0 hC hn_pos (k := k) i
      (γ := ε / 3) (by positivity)
    by_cases hC0' : C_max = 0
    · simp only [hC0', true_or, ↓reduceIte] at ht
      linarith
    · have hnotdeg : ¬ (C_max = 0 ∨ k = 0) := by push Not; exact ⟨hC0', hk_pos.ne'⟩
      simp only [hnotdeg, ↓reduceIte] at ht
      have hC_pos : 0 < C_max := lt_of_le_of_ne hC0 (Ne.symm hC0')
      refine ht.trans ?_
      have harg : Real.log (4 / δ) ≤
          ((ε / 3) ^ 2 * (n : ℝ) ^ 2) /
            (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2) := by
        have hden : 0 < 2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2 := by positivity
        rw [le_div_iff₀ hden]
        have hmul := mul_le_mul_of_nonneg_left hfirst (by positivity : (0 : ℝ) ≤ (ε / 3) ^ 2)
        have h1 : (ε / 3) ^ 2 * (2 * Real.pi ^ 2 * C_max ^ 2 * (m : ℝ) * (k : ℝ) *
            (1 / ε ^ 2) * Real.log (1 / δ)) =
            4 * Real.log (1 / δ) * (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2) := by
          field_simp [hε0.ne']
          ring
        have h2 : Real.log (4 / δ) * (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2) ≤
            4 * Real.log (1 / δ) * (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hden.le
        linarith
      have hexp : Real.exp (-((ε / 3) ^ 2 * (n : ℝ) ^ 2) /
          (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2)) ≤ δ / 4 := by
        calc
          Real.exp (-((ε / 3) ^ 2 * (n : ℝ) ^ 2) /
              (2 * (m : ℝ) * (k : ℝ) * (Real.pi / 6) ^ 2 * C_max ^ 2))
            ≤ Real.exp (-Real.log (4 / δ)) := by
              apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
          _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / 4 := by field_simp [hδ0.ne']
      linarith
  -- Step 2b: bound `(u.toOuterMeasure E2).toReal ≤ δ / 4`.
  have hE2 : (u.toOuterMeasure E2).toReal ≤ δ / 4 := by
    by_cases hC0' : C_max = 0
    · have hempty : E2 = ∅ := by
        ext x
        simp only [E2, hC0', mul_zero, zero_div, zero_mul, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_le]
        positivity
      rw [hempty, measure_empty, ENNReal.toReal_zero]
      positivity
    · have hC_pos : 0 < C_max := lt_of_le_of_ne hC0 (Ne.symm hC0')
      set c_fac : ℝ := (Real.pi ^ 2 / 18) * C_max / (n : ℝ) ^ 2
      have hcfac_pos : 0 < c_fac := by positivity
      have hE2_eq : E2 = {x | (ε / 3) / c_fac ≤ ∑ j : Fin i.1, rademacherSum (x j) ^ 2} := by
        ext x
        simp only [E2, Set.mem_ofPred_eq, div_le_iff₀' hcfac_pos, c_fac]
      rw [hE2_eq]
      have htail := second_order_sum_sq_tail hk_pos i (α := (ε / 3) / c_fac)
      refine htail.trans ?_
      have harg : (m : ℝ) * Real.log 2 + Real.log (4 / δ) ≤
          ((ε / 3) / c_fac) / (6 * (k : ℝ)) := by
        have hsimp : ((ε / 3) / c_fac) / (6 * (k : ℝ)) =
            (n : ℝ) ^ 2 * ε / (Real.pi ^ 2 * C_max * (k : ℝ)) := by
          simp only [c_fac]
          field_simp [Real.pi_ne_zero, hC_pos.ne', (Nat.cast_pos.mpr hn_pos).ne',
            (Nat.cast_pos.mpr hk_pos).ne']
          ring
        rw [hsimp, le_div_iff₀ (by positivity)]
        have h1 : (Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * C_max * Real.log 2 +
            Real.pi ^ 2 * 2 ^ 2 * C_max * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ)) *
            (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsecond (by positivity)
        have h2 : (Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * C_max * Real.log 2 +
            Real.pi ^ 2 * 2 ^ 2 * C_max * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ)) *
            (n : ℝ) ^ 2 =
            (4 * (m : ℝ) * Real.log 2 + 4 * Real.log (1 / δ)) *
              (Real.pi ^ 2 * C_max * (k : ℝ)) := by
          field_simp [(Nat.cast_pos.mpr hn_pos).ne']
          ring
        have h3 : ((m : ℝ) * Real.log 2 + Real.log (4 / δ)) * (Real.pi ^ 2 * C_max * (k : ℝ)) ≤
            (4 * (m : ℝ) * Real.log 2 + 4 * Real.log (1 / δ)) *
              (Real.pi ^ 2 * C_max * (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hmlog : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
          linarith
        linarith
      have h2m : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2m, ← Real.exp_add]
      calc
        Real.exp ((m : ℝ) * Real.log 2 + -((ε / 3) / c_fac) / (6 * (k : ℝ)))
          ≤ Real.exp (-Real.log (4 / δ)) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div]
            linarith
        _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / 4 := by field_simp [hδ0.ne']
  linarith

/-- Theorem 3.2 (`thm_sample_cmpl`, `main.tex:527-536`): for any sequence of `m` POVM elements,
Algorithm 1 outputs an estimate for any chosen index `i : Fin m` with additive error at most `ε`
and probability at least `1 - δ` under the four constraints (with absolute constants `c_0 = 360`,
`c_1 = π`, `c_2 = π^2`, `C = 2`). -/
theorem thm_sample_cmpl {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsPOVMElement (M j))
    {n k : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hk : 360 * (1 / ε ^ 2) * Real.log (1 / δ) ≤ (k : ℝ))
    (hnk : 10 * k ≤ n)
    (hfirst : 8 * Real.pi ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) * Real.log (1 / δ) ≤ (n : ℝ) ^ 2)
    (hsecond : Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * Real.log 2 +
        Real.pi ^ 2 * 2 ^ 2 * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ) ≤ ε)
    (i : Fin m) :
    ((algorithm1PMF ρ hρ M hM n k).toOuterMeasure
      {b | ε < |algorithm1Estimate (b i) - expectVal ρ (M i)|}).toReal ≤ δ := by
  have hC : ∀ j r : Fin m, ‖commutator (M j) (M r)‖ ≤ 1 := fun j r ↦
    (l2_opNorm_commutator_le_half_of_isPOVMElement (hM j) (hM r)).trans (by norm_num)
  have hfirst' : 2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 * (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) *
      Real.log (1 / δ) ≤ (n : ℝ) ^ 2 := by
    have hlog_nonneg : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
    nlinarith [sq_nonneg Real.pi, show (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) * (1 / ε ^ 2) *
      Real.log (1 / δ) by positivity]
  have hsecond' : Real.pi ^ 2 * 2 ^ 2 * ((m : ℝ) * (k : ℝ) / (n : ℝ) ^ 2) * (1 : ℝ) * Real.log 2 +
      Real.pi ^ 2 * 2 ^ 2 * (1 : ℝ) * ((k : ℝ) / (n : ℝ) ^ 2) * Real.log (1 / δ) ≤ ε := by
    simpa only [mul_one] using hsecond
  exact thm_sample_cmpl_commutator ρ hρ M hM zero_le_one hC hε0 hε1 hδ0 hδ1 hk hnk
    hfirst' hsecond' i

end MainTheorems

end Papers.arxiv_2411_01420
