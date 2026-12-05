module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.Duhamel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Module

/-!
# Exponential-integral helpers and 2-node error bounds (Section 4.1)

Formalization of Section 4.1 (`main.tex:349-381`) of Dubus–Cunningham–Roland (`arXiv:2411.06485`,
"New random compiler for Hamiltonians via Markov Chains",
`main.tex`), together with elementary exponential-integral
identities reused by the `Q`-node error bounds:

* `integral_exp_neg_mul_sub`, `integral_exp_neg_mul_sub_lt`, `integral_one_sub_exp_neg_le`.
* `twoNode_isRateMatrix_eq_balanced`: every 2-node CTMC rate matrix is balanced (`main.tex:350`).
* `residualState_twoNode_eq`: `𝓡 = ρ̃ ⊗ (|0⟩⟨0| - |1⟩⟨1|)` (`main.tex:350`).
* `unitarilyInvariantSeminorm_exact_sub_sim_twoNode_le`: **Eq. (19)** (`main.tex:352`).
* `hasDerivAt_rhoTilde`: **Eq. (20)** (`main.tex:356`).
* `unitarilyInvariantSeminorm_rhoTilde_le`: **Eq. (22)** (`main.tex:366`).
* `schattenNorm_exact_sub_sim_twoNode_double_integral`: **Eq. (23)** (`main.tex:371`).
* `inducedSchattenNorm_exact_sub_sim_twoNode_le`: **Eq. (24)** (`Eq:Norm2Node`, `main.tex:378`).
* `tendsto_inducedSchattenNorm_twoNode_zero`: unbiased limit `λ → ∞` (`main.tex:380`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set Filter
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instTwoNodeL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Elementary exponential-integral helpers -/

section ExpIntegralHelpers

/-- Exact value `∫ τ in 0..t, exp (-a * (t - τ)) = (1 - exp (-a * t)) / a` for `a ≠ 0`. -/
theorem integral_exp_neg_mul_sub {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ τ in 0..t, Real.exp (-a * (t - τ)) = (1 - Real.exp (-a * t)) / a := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp (-a * (t - τ)) / a
  have hF : ∀ τ, HasDerivAt F (Real.exp (-a * (t - τ))) τ := fun τ ↦ by
    have hinner : HasDerivAt (fun s ↦ -a * (t - s)) a τ := by
      have h1 : HasDerivAt (fun s ↦ t - s) (-1) τ := (hasDerivAt_id τ).const_sub t
      refine (h1.const_mul (-a)).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s ↦ Real.exp (-a * (t - s))) (Real.exp (-a * (t - τ)) * a) τ :=
      hinner.exp
    refine (hexp.div_const a).congr_deriv ?_
    exact mul_div_cancel_right₀ _ ha
  have hcont : Continuous fun τ ↦ Real.exp (-a * (t - τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun τ _ ↦ hF τ) (hcont.intervalIntegrable (μ := volume) 0 t)
  rw [hftc]
  simp only [F, sub_self, mul_zero, Real.exp_zero, sub_zero, sub_div]

/-- For `0 < a` and any `t`, `∫ τ in 0..t, exp (-a * (t - τ)) < 1 / a`. -/
theorem integral_exp_neg_mul_sub_lt {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ τ in 0..t, Real.exp (-a * (t - τ)) < 1 / a := by
  rw [integral_exp_neg_mul_sub ha.ne', div_lt_div_iff_of_pos_right ha]
  linarith [Real.exp_pos (-a * t)]

/-- Upper bound `∫ τ in 0..t, (1 - exp (-a * τ)) ≤ t * (1 - exp (-a * t))` for `0 < a`, `0 ≤ t`. -/
theorem integral_one_sub_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ τ in 0..t, (1 - Real.exp (-a * τ)) ≤ t * (1 - Real.exp (-a * t)) := by
  have hcont : Continuous fun τ ↦ 1 - Real.exp (-a * τ) :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hle : ∀ τ ∈ Set.uIcc 0 t, 1 - Real.exp (-a * τ) ≤ 1 - Real.exp (-a * t) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    have hexp : Real.exp (-a * t) ≤ Real.exp (-a * τ) :=
      Real.exp_le_exp.mpr (by nlinarith [hτ.2])
    linarith
  calc ∫ τ in 0..t, (1 - Real.exp (-a * τ))
      ≤ ∫ _τ in 0..t, (1 - Real.exp (-a * t)) :=
        intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable (μ := volume) 0 t)
          (continuous_const.intervalIntegrable (μ := volume) 0 t) fun τ hτ ↦
            hle τ (Set.uIcc_of_le ht ▸ hτ)
    _ = t * (1 - Real.exp (-a * t)) := by simp; ring

end ExpIntegralHelpers

/-! ### Section 4.1: The 2-node case -/

section TwoNodeDefs

variable {ι : Type*}

/-- Every 2-node classical CTMC rate matrix is automatically balanced (`main.tex:350`). -/
theorem twoNode_isRateMatrix_eq_balanced {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsRateMatrix A) :
    A = balancedRateMatrix (fun j ↦ if j = 0 then A 1 0 else A 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change A 0 0 = balancedRateMatrix (fun j ↦ if j = 0 then A 1 0 else A 0 1) 0 0
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [hA.diag_eq_neg_sum 0, herase, Finset.sum_singleton]
    simp [balancedRateMatrix_apply, Fin.sum_univ_two]
  · change A 0 1 = balancedRateMatrix (fun j ↦ if j = 0 then A 1 0 else A 0 1) 0 1
    simp [balancedRateMatrix_apply]
  · change A 1 0 = balancedRateMatrix (fun j ↦ if j = 0 then A 1 0 else A 0 1) 1 0
    simp [balancedRateMatrix_apply]
  · change A 1 1 = balancedRateMatrix (fun j ↦ if j = 0 then A 1 0 else A 0 1) 1 1
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [hA.diag_eq_neg_sum 1, herase, Finset.sum_singleton]
    simp [balancedRateMatrix_apply, Fin.sum_univ_two]

/-- Effective 2-node Hamiltonian `H̃ := w₁ H₀ + w₀ H₁` (paper's `w₂ H₁ + w₁ H₂`, `main.tex:358`). -/
def twoNodeEffHam (w : Fin 2 → ℝ) (H : Fin 2 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (w 1 : ℂ) • H 0 + (w 0 : ℂ) • H 1

/-- Continuity of `s ↦ twoNodeEffHam (w s) (H s)`. -/
theorem continuous_twoNodeEffHam {w : ℝ → Fin 2 → ℝ} {H : ℝ → Fin 2 → Matrix ι ι ℂ}
    (hw : Continuous w) (hH : Continuous H) :
    Continuous fun s ↦ twoNodeEffHam (w s) (H s) :=
  ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hw)).smul
      ((continuous_apply 0).comp hH)).add
    ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp hw)).smul
      ((continuous_apply 1).comp hH))

/-- Hermiticity of `twoNodeEffHam w H` when `H 0` and `H 1` are Hermitian. -/
theorem isHermitian_twoNodeEffHam (w : Fin 2 → ℝ) {H : Fin 2 → Matrix ι ι ℂ}
    (hHerm : ∀ k, (H k).IsHermitian) :
    (twoNodeEffHam w H).IsHermitian := by
  unfold twoNodeEffHam
  rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, (hHerm 0).eq, (hHerm 1).eq]

end TwoNodeDefs

section TwoNodeCase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The 2-node residual block `ρ̃(t) := ⟨0|𝓡(t)|0⟩` (`main.tex:350`). -/
noncomputable def rhoTilde (H : ℝ → Fin 2 → Matrix ι ι ℂ) (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℝ → Fin 2 → ℝ) (t : ℝ) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagBlock (residualState H A w t σ) 0

/-- At `t = 0`, `ρ̃(0) = 0` whenever `∑ k : Fin 2, w 0 k = 1` (`main.tex:358`). -/
theorem rhoTilde_zero {H : ℝ → Fin 2 → Matrix ι ι ℂ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {w : ℝ → Fin 2 → ℝ} (hw0 : ∑ k : Fin 2, w 0 k = 1) (σ : Matrix ι ι ℂ) :
    rhoTilde H A w 0 σ = 0 := by
  unfold rhoTilde
  rw [residualState_zero hw0 σ]
  ext i j; simp

/-- Continuity of `s ↦ rhoTilde H A w s σ`. -/
theorem continuous_rhoTilde {H : ℝ → Fin 2 → Matrix ι ι ℂ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {w : ℝ → Fin 2 → ℝ} (hH : Continuous H) (hA : Continuous A) (hw : Continuous w)
    (σ : Matrix ι ι ℂ) :
    Continuous fun s ↦ rhoTilde H A w s σ := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [rhoTilde, diagBlock_apply]
  exact (continuous_apply (j, (0 : Fin 2))).comp
    ((continuous_apply (i, (0 : Fin 2))).comp (continuous_residualState hH hA hw σ))

/-- **2-node residual decomposition** (`main.tex:350`):
`𝓡(t) = ρ̃(t) ⊗ (|0⟩⟨0| - |1⟩⟨1|)` whenever `∑ k : Fin 2, w t k = 1`. -/
theorem residualState_twoNode_eq {H : ℝ → Fin 2 → Matrix ι ι ℂ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {w : ℝ → Fin 2 → ℝ} (hH : Continuous H) (hA : Continuous A)
    {t : ℝ} (hwt : ∑ k : Fin 2, w t k = 1) (σ : Matrix ι ι ℂ) :
    residualState H A w t σ =
      rhoTilde H A w t σ ⊗ₖ
        (Matrix.single (0 : Fin 2) 0 (1 : ℂ) - Matrix.single (1 : Fin 2) 1 (1 : ℂ)) := by
  have hbd := residualState_eq_blockDiag hH hA w σ t
  have htr : partialTraceRight (residualState H A w t σ) = 0 :=
    partialTraceRight_residualState hwt σ
  rw [hbd, partialTraceRight_blockDiag, Fin.sum_univ_two] at htr
  have h1 : diagBlock (residualState H A w t σ) 1 = -rhoTilde H A w t σ :=
    eq_neg_of_add_eq_zero_right htr
  rw [hbd]
  ext ⟨a, k⟩ ⟨b, l⟩
  simp only [blockDiag_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.single,
    Matrix.of_apply]
  fin_cases k <;> fin_cases l
  · simp [rhoTilde]
  · simp
  · simp
  · have h1ab := congrFun (congrFun h1 a) b
    simpa [diagBlock_apply] using h1ab

/-- **Eq. (19)** (`main.tex:352`): for any 2-node system and any unitarily invariant seminorm `N`,
`N((E_t - S_t)(σ)) ≤ ∫_0^t N([H₀(τ) - H₁(τ), ρ̃(τ)]) dτ`. -/
theorem unitarilyInvariantSeminorm_exact_sub_sim_twoNode_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {H : ℝ → Fin 2 → Matrix ι ι ℂ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℝ → Fin 2 → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hA : Continuous A) (hw : Continuous w) (hw_sum : ∀ s, ∑ k : Fin 2, w s k = 1)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    N (exactChannel (fun s ↦ targetHam (w s) (H s)) t σ -
        simChannel H A (w 0) hH hA t σ).toEuclideanLin ≤
      ∫ τ in 0..t, N ((H τ 0 - H τ 1) * rhoTilde H A w τ σ -
        rhoTilde H A w τ σ * (H τ 0 - H τ 1)).toEuclideanLin := by
  have h17 := unitarilyInvariantSeminorm_exact_sub_sim_le N hH hHerm hA hw (hw_sum 0) σ ht
  refine h17.trans_eq ?_
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  congr 2
  have hbd := residualState_eq_blockDiag hH hA w σ τ
  have htr : partialTraceRight (residualState H A w τ σ) = 0 :=
    partialTraceRight_residualState (hw_sum τ) σ
  rw [hbd, partialTraceRight_blockDiag, Fin.sum_univ_two] at htr
  have h1 : diagBlock (residualState H A w τ σ) 1 = -rhoTilde H A w τ σ :=
    eq_neg_of_add_eq_zero_right htr
  rw [hbd, controlledHam_eq_blockDiag, blockDiag_commutator, partialTraceRight_blockDiag,
    Fin.sum_univ_two, h1]
  change H τ 0 * rhoTilde H A w τ σ - rhoTilde H A w τ σ * H τ 0 +
      (H τ 1 * (-rhoTilde H A w τ σ) - (-rhoTilde H A w τ σ) * H τ 1) = _
  noncomm_ring

/-- Continuity helper for the balanced 2-node weight curve `w`, rates `a`, and rate matrix `A`. -/
private theorem continuous_balanced_twoNode_rates {w w' : ℝ → Fin 2 → ℝ} {lam : ℝ → ℝ}
    (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s) :
    Continuous w ∧
    Continuous (fun s k ↦ w' s k + lam s * w s k) ∧
    Continuous (fun s ↦ balancedRateMatrix (fun k ↦ w' s k + lam s * w s k)) := by
  have hw_cont : Continuous w :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
  have ha_cont : Continuous (fun s k ↦ w' s k + lam s * w s k) :=
    continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
      (hlam.mul ((continuous_apply k).comp hw_cont))
  have hA_cont : Continuous (fun s ↦ balancedRateMatrix (fun k ↦ w' s k + lam s * w s k)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [balancedRateMatrix_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ((continuous_apply j).comp ha_cont).sub
        (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ w' s k + lam s * w s k)
          fun k _ ↦ (continuous_apply k).comp ha_cont)
    · simp only [hij, ↓reduceIte]
      exact (continuous_apply j).comp ha_cont
  exact ⟨hw_cont, ha_cont, hA_cont⟩

/-- **Eq. (20)** (`main.tex:356`): governing ODE for the 2-node residual block `ρ̃(t)`:
`∂_t ρ̃ = -i [H̃, ρ̃] - λ ρ̃ - i w₀ w₁ [ΔH, ρ]`. -/
theorem hasDerivAt_rhoTilde {H : ℝ → Fin 2 → Matrix ι ι ℂ}
    {w w' : ℝ → Fin 2 → ℝ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_sum : ∀ s, ∑ k : Fin 2, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam s * w s k)
    (σ : Matrix ι ι ℂ) (t : ℝ) :
    let a : ℝ → Fin 2 → ℝ := fun s k ↦ w' s k + lam s * w s k
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ balancedRateMatrix (a s)
    let ρ : Matrix ι ι ℂ := partialTraceRight (coupledState H A (w 0) t σ)
    HasDerivAt (fun s ↦ rhoTilde H A w s σ)
      ((-Complex.I) • (twoNodeEffHam (w t) (H t) * rhoTilde H A w t σ -
          rhoTilde H A w t σ * twoNodeEffHam (w t) (H t)) -
        lam t • rhoTilde H A w t σ +
        (-Complex.I) • (((w t 0 * w t 1 : ℝ) : ℂ) •
          ((H t 0 - H t 1) * ρ - ρ * (H t 0 - H t 1)))) t := by
  intro a A ρ
  obtain ⟨hw_cont, ha_cont, hA_cont⟩ := continuous_balanced_twoNode_rates hw' hlam hw_deriv
  have hR_deriv := hasDerivAt_residualState_balanced hH hw' hlam hw_deriv hw_sum ha_nonneg σ t
  refine (hasDerivAt_diagBlock (0 : Fin 2) hR_deriv).congr_deriv ?_
  have hw_add : w t 0 + w t 1 = 1 := by simpa [Fin.sum_univ_two] using hw_sum t
  have hw_addC : (w t 0 : ℂ) + (w t 1 : ℂ) = 1 := by exact_mod_cast hw_add
  have hw1_eq : (w t 1 : ℂ) = 1 - (w t 0 : ℂ) := by linear_combination hw_addC
  have hbd := residualState_eq_blockDiag hH hA_cont w σ t
  have htr : partialTraceRight (residualState H A w t σ) = 0 :=
    partialTraceRight_residualState (hw_sum t) σ
  rw [hbd, partialTraceRight_blockDiag, Fin.sum_univ_two] at htr
  have hR1 : diagBlock (residualState H A w t σ) 1 = -rhoTilde H A w t σ :=
    eq_neg_of_add_eq_zero_right htr
  set R := residualState H A w t σ
  set rt := rhoTilde H A w t σ
  have hcomm_R : controlledHam (H t) * R - R * controlledHam (H t) =
      blockDiag (fun k ↦ H t k * diagBlock R k - diagBlock R k * H t k) := by
    conv_lhs => rw [hbd]
    rw [controlledHam_eq_blockDiag, blockDiag_commutator]
  have hpi0 : diagBlock (projPi (w t) (controlledHam (H t) * R - R * controlledHam (H t))) 0 =
      twoNodeEffHam (w t) (H t) * rt - rt * twoNodeEffHam (w t) (H t) := by
    rw [projPi_eq, hcomm_R, partialTraceRight_blockDiag, kronecker_diagonal_eq_blockDiag,
      ← blockDiag_sub, diagBlock_blockDiag, Fin.sum_univ_two, hR1]
    unfold twoNodeEffHam
    change H t 0 * rt - rt * H t 0 -
        (w t 0 : ℂ) • (H t 0 * rt - rt * H t 0 + (H t 1 * (-rt) - (-rt) * H t 1)) = _
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.neg_mul, hw1_eq]
    module
  have hsrc0 : diagBlock
        ((controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w t k : ℂ))) -
          (ρ ⊗ₖ Matrix.diagonal (fun k ↦ (w t k : ℂ))) *
            (controlledHam (H t) - targetHam (w t) (H t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 =
      ((w t 0 * w t 1 : ℝ) : ℂ) • ((H t 0 - H t 1) * ρ - ρ * (H t 0 - H t 1)) := by
    have hone : targetHam (w t) (H t) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        blockDiag (fun _ : Fin 2 ↦ targetHam (w t) (H t)) := by
      have : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      rw [this, kronecker_diagonal_eq_blockDiag]
      congr 1; funext _; simp
    rw [controlledHam_eq_blockDiag, hone, ← blockDiag_sub, kronecker_diagonal_eq_blockDiag,
      blockDiag_commutator, diagBlock_blockDiag, targetHam_eq_sum, Fin.sum_univ_two]
    have hdiff : H t 0 - ((w t 0 : ℂ) • H t 0 + (w t 1 : ℂ) • H t 1) =
        (w t 1 : ℂ) • (H t 0 - H t 1) := by
      rw [hw1_eq]; module
    rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Complex.ofReal_mul]
    module
  have hdiag_add : ∀ X Y : Matrix (ι × Fin 2) (ι × Fin 2) ℂ,
      diagBlock (X + Y) 0 = diagBlock X 0 + diagBlock Y 0 := fun _ _ ↦ by ext i j; simp
  have hdiag_sub : ∀ X Y : Matrix (ι × Fin 2) (ι × Fin 2) ℂ,
      diagBlock (X - Y) 0 = diagBlock X 0 - diagBlock Y 0 := fun _ _ ↦ by ext i j; simp
  have hdiag_smul : ∀ (c : ℂ) (X : Matrix (ι × Fin 2) (ι × Fin 2) ℂ),
      diagBlock (c • X) 0 = c • diagBlock X 0 := fun _ _ ↦ by ext i j; simp
  have hdiag_rsmul : ∀ (r : ℝ) (X : Matrix (ι × Fin 2) (ι × Fin 2) ℂ),
      diagBlock (r • X) 0 = r • diagBlock X 0 := fun r X ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hdiag_smul (r : ℂ) X
  rw [hdiag_add, hdiag_sub, hdiag_smul, hdiag_rsmul, hdiag_smul, hpi0, hsrc0]
  rfl

/-- **Eq. (22)** (`main.tex:366`): norm bound on the 2-node residual block `ρ̃(t)` in any unitarily
invariant seminorm `N`:
`N(ρ̃(t)) ≤ ∫_0^t w₀(τ) w₁(τ) exp(-∫_τ^t λ) N([ΔH(τ), ρ(τ)]) dτ`. -/
theorem unitarilyInvariantSeminorm_rhoTilde_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {H : ℝ → Fin 2 → Matrix ι ι ℂ} {w w' : ℝ → Fin 2 → ℝ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_nonneg : ∀ s k, 0 ≤ w s k)
    (hw_sum : ∀ s, ∑ k : Fin 2, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam s * w s k)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let a : ℝ → Fin 2 → ℝ := fun s k ↦ w' s k + lam s * w s k
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ balancedRateMatrix (a s)
    N (rhoTilde H A w t σ).toEuclideanLin ≤
      ∫ τ in 0..t, (w τ 0 * w τ 1) * Real.exp (-∫ u in τ..t, lam u) *
        N ((H τ 0 - H τ 1) * partialTraceRight (coupledState H A (w 0) τ σ) -
          partialTraceRight (coupledState H A (w 0) τ σ) * (H τ 0 - H τ 1)).toEuclideanLin := by
  intro a A
  obtain ⟨hw_cont, _ha_cont, hA_cont⟩ := continuous_balanced_twoNode_rates hw' hlam hw_deriv
  let ρ : ℝ → Matrix ι ι ℂ := fun s ↦ partialTraceRight (coupledState H A (w 0) s σ)
  have hρ_cont : Continuous ρ :=
    continuous_partialTraceRight (continuous_coupledState hH hA_cont (w 0) σ)
  let F : ℝ → Matrix ι ι ℂ := fun s ↦
    (-Complex.I) • (((w s 0 * w s 1 : ℝ) : ℂ) •
      ((H s 0 - H s 1) * ρ s - ρ s * (H s 0 - H s 1)))
  have hF_cont : Continuous F := by
    have hΔH : Continuous fun s ↦ H s 0 - H s 1 :=
      ((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH)
    have hprod : Continuous fun s ↦ ((w s 0 * w s 1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((continuous_apply 0).comp hw_cont).mul ((continuous_apply 1).comp hw_cont))
    exact (hprod.smul ((hΔH.mul hρ_cont).sub (hρ_cont.mul hΔH))).const_smul (-Complex.I)
  have hbound := unitarilyInvariantSeminorm_le_of_hasDerivAt_commutator_damped N
    (continuous_twoNodeEffHam hw_cont hH)
    (fun s ↦ isHermitian_twoNodeEffHam (w s) (hHerm s))
    hlam hF_cont (hasDerivAt_rhoTilde hH hw' hlam hw_deriv hw_sum ha_nonneg σ) ht
  rw [rhoTilde_zero (hw_sum 0) σ, map_zero, map_zero, mul_zero, zero_add] at hbound
  refine hbound.trans_eq ?_
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hw01_nn : 0 ≤ w τ 0 * w τ 1 := mul_nonneg (hw_nonneg τ 0) (hw_nonneg τ 1)
  simp only [F, map_smul, map_smul_eq_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hw01_nn]
  ring

/-- **Eq. (23)** (`main.tex:371`): double-integral Schatten `p`-norm bound for the 2-node scheme
(`1 ≤ p ≤ ∞`). -/
theorem schattenNorm_exact_sub_sim_twoNode_double_integral (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : ℝ → Fin 2 → Matrix ι ι ℂ} {w w' : ℝ → Fin 2 → ℝ} {lam : ℝ → ℝ}
    (hH : Continuous H) (hHerm : ∀ s k, (H s k).IsHermitian)
    (hw' : Continuous w') (hlam : Continuous lam)
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_nonneg : ∀ s k, 0 ≤ w s k)
    (hw_sum : ∀ s, ∑ k : Fin 2, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam s * w s k)
    (σ : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let a : ℝ → Fin 2 → ℝ := fun s k ↦ w' s k + lam s * w s k
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ balancedRateMatrix (a s)
    schattenNorm p (exactChannel (fun s ↦ targetHam (w s) (H s)) t σ -
        partialTraceRight (coupledState H A (w 0) t σ)) ≤
      4 * schattenNorm p σ *
        ∫ τ in 0..t, ‖H τ 0 - H τ 1‖ *
          ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) *
            (w τ' 0 * w τ' 1 * ‖H τ' 0 - H τ' 1‖) := by
  intro a A
  obtain ⟨hw_cont, ha_cont, hA_cont⟩ := continuous_balanced_twoNode_rates hw' hlam hw_deriv
  have h19 := unitarilyInvariantSeminorm_exact_sub_sim_twoNode_le
    (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) p)
    hH hHerm hA_cont hw_cont hw_sum σ ht
  simp only [simChannel_apply, ← schattenNorm_eq_uis] at h19
  have hL_cont : Continuous fun s ↦ ∫ u in 0..s, lam u :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hlam.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  have hΔH_cont : Continuous fun s ↦ ‖H s 0 - H s 1‖ :=
    continuous_norm.comp (((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH))
  have hrt_cont : Continuous fun s ↦ rhoTilde H A w s σ :=
    continuous_rhoTilde hH hA_cont hw_cont σ
  have hlhs_cont : Continuous fun τ ↦
      schattenNorm p ((H τ 0 - H τ 1) * rhoTilde H A w τ σ -
        rhoTilde H A w τ σ * (H τ 0 - H τ 1)) :=
    (continuous_schattenNorm p).comp
      ((((((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH)).mul hrt_cont).sub
        (hrt_cont.mul (((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH)))))
  let g : ℝ → ℝ := fun τ' ↦ w τ' 0 * w τ' 1 * ‖H τ' 0 - H τ' 1‖
  have hg_cont : Continuous g :=
    (((continuous_apply 0).comp hw_cont).mul ((continuous_apply 1).comp hw_cont)).mul hΔH_cont
  have hinner_eq : ∀ τ, (∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ') =
      Real.exp (-∫ u in 0..τ, lam u) *
        ∫ τ' in 0..τ, Real.exp (∫ u in 0..τ', lam u) * g τ' := fun τ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ' _ ↦ ?_
    have hsp : (∫ u in 0..τ', lam u) + ∫ u in τ'..τ, lam u = ∫ u in 0..τ, lam u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hlam.intervalIntegrable 0 τ') (hlam.intervalIntegrable τ' τ)
    have hexp : Real.exp (-∫ u in τ'..τ, lam u) =
        Real.exp (-∫ u in 0..τ, lam u) * Real.exp (∫ u in 0..τ', lam u) := by
      rw [← Real.exp_add]; congr 1; linarith
    rw [hexp, mul_assoc]
  have hinner_cont : Continuous fun τ ↦ ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ' := by
    simp_rw [hinner_eq]
    have hint_cont : Continuous fun τ ↦ ∫ τ' in 0..τ, Real.exp (∫ u in 0..τ', lam u) * g τ' :=
      continuous_iff_continuousAt.mpr fun τ ↦
        (((Real.continuous_exp.comp hL_cont).mul hg_cont).integral_hasStrictDerivAt 0
          τ).hasDerivAt.continuousAt
    exact (Real.continuous_exp.comp hL_cont.neg).mul hint_cont
  have hpt : ∀ τ ∈ Set.Icc 0 t,
      schattenNorm p ((H τ 0 - H τ 1) * rhoTilde H A w τ σ -
        rhoTilde H A w τ σ * (H τ 0 - H τ 1)) ≤
      4 * schattenNorm p σ * (‖H τ 0 - H τ 1‖ *
        ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ') := by
    intro τ hτ
    have h22 := unitarilyInvariantSeminorm_rhoTilde_le
      (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) p)
      hH hHerm hw' hlam hw_deriv hw_nonneg hw_sum ha_nonneg σ hτ.1
    simp only [← schattenNorm_eq_uis] at h22
    have hρ_cont : Continuous fun s ↦ partialTraceRight (coupledState H A (w 0) s σ) :=
      continuous_partialTraceRight (continuous_coupledState hH hA_cont (w 0) σ)
    have hexp_cont : Continuous fun τ' ↦ Real.exp (-∫ u in τ'..τ, lam u) := by
      have hrew : (fun τ' ↦ Real.exp (-∫ u in τ'..τ, lam u)) =
          fun τ' ↦ Real.exp ((∫ u in 0..τ', lam u) - ∫ u in 0..τ, lam u) := by
        funext τ'; congr 1
        have hsp : (∫ u in 0..τ', lam u) + ∫ u in τ'..τ, lam u = ∫ u in 0..τ, lam u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hlam.intervalIntegrable 0 τ') (hlam.intervalIntegrable τ' τ)
        linarith
      rw [hrew]
      exact Real.continuous_exp.comp (hL_cont.sub continuous_const)
    have hint_lhs_cont : Continuous fun τ' ↦
        (w τ' 0 * w τ' 1) * Real.exp (-∫ u in τ'..τ, lam u) *
          schattenNorm p ((H τ' 0 - H τ' 1) * partialTraceRight (coupledState H A (w 0) τ' σ) -
            partialTraceRight (coupledState H A (w 0) τ' σ) * (H τ' 0 - H τ' 1)) :=
      ((((continuous_apply 0).comp hw_cont).mul ((continuous_apply 1).comp hw_cont)).mul
        hexp_cont).mul ((continuous_schattenNorm p).comp
          (((((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH)).mul hρ_cont).sub
            (hρ_cont.mul (((continuous_apply 0).comp hH).sub ((continuous_apply 1).comp hH)))))
    have hinner_le : ∫ τ' in 0..τ, (w τ' 0 * w τ' 1) * Real.exp (-∫ u in τ'..τ, lam u) *
          schattenNorm p ((H τ' 0 - H τ' 1) * partialTraceRight (coupledState H A (w 0) τ' σ) -
            partialTraceRight (coupledState H A (w 0) τ' σ) * (H τ' 0 - H τ' 1)) ≤
        ∫ τ' in 0..τ, (2 * schattenNorm p σ) * (Real.exp (-∫ u in τ'..τ, lam u) * g τ') := by
      refine intervalIntegral.integral_mono_on hτ.1
        (hint_lhs_cont.intervalIntegrable (μ := volume) 0 τ)
        ((continuous_const.mul (hexp_cont.mul hg_cont)).intervalIntegrable (μ := volume) 0 τ) ?_
      intro τ' hτ'
      have hcomm : schattenNorm p ((H τ' 0 - H τ' 1) *
            partialTraceRight (coupledState H A (w 0) τ' σ) -
            partialTraceRight (coupledState H A (w 0) τ' σ) * (H τ' 0 - H τ' 1)) ≤
          2 * ‖H τ' 0 - H τ' 1‖ * schattenNorm p σ := by
        calc schattenNorm p _ ≤ 2 * ‖H τ' 0 - H τ' 1‖ *
              schattenNorm p (partialTraceRight (coupledState H A (w 0) τ' σ)) :=
              schattenNorm_commutator_le p _ _
          _ ≤ 2 * ‖H τ' 0 - H τ' 1‖ * schattenNorm p σ := by
              gcongr
              exact schattenNorm_simChannel_le p hH hHerm ha_cont ha_nonneg (hw_nonneg 0)
                (hw_sum 0) σ hτ'.1
      have hw01 : 0 ≤ (w τ' 0 * w τ' 1) * Real.exp (-∫ u in τ'..τ, lam u) :=
        mul_nonneg (mul_nonneg (hw_nonneg τ' 0) (hw_nonneg τ' 1)) (Real.exp_pos _).le
      calc (w τ' 0 * w τ' 1) * Real.exp (-∫ u in τ'..τ, lam u) *
            schattenNorm p ((H τ' 0 - H τ' 1) * partialTraceRight (coupledState H A (w 0) τ' σ) -
              partialTraceRight (coupledState H A (w 0) τ' σ) * (H τ' 0 - H τ' 1))
          ≤ (w τ' 0 * w τ' 1) * Real.exp (-∫ u in τ'..τ, lam u) *
              (2 * ‖H τ' 0 - H τ' 1‖ * schattenNorm p σ) := mul_le_mul_of_nonneg_left hcomm hw01
        _ = (2 * schattenNorm p σ) * (Real.exp (-∫ u in τ'..τ, lam u) * g τ') := by
              dsimp only [g]; ring
    rw [intervalIntegral.integral_const_mul] at hinner_le
    calc schattenNorm p ((H τ 0 - H τ 1) * rhoTilde H A w τ σ -
            rhoTilde H A w τ σ * (H τ 0 - H τ 1))
        ≤ 2 * ‖H τ 0 - H τ 1‖ * schattenNorm p (rhoTilde H A w τ σ) :=
          schattenNorm_commutator_le p _ _
      _ ≤ 2 * ‖H τ 0 - H τ 1‖ * ((2 * schattenNorm p σ) *
            ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ') := by
          gcongr
          exact h22.trans hinner_le
      _ = 4 * schattenNorm p σ * (‖H τ 0 - H τ 1‖ *
            ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ') := by ring
  calc schattenNorm p (exactChannel (fun s ↦ targetHam (w s) (H s)) t σ -
          partialTraceRight (coupledState H A (w 0) t σ))
      ≤ ∫ τ in 0..t, schattenNorm p ((H τ 0 - H τ 1) * rhoTilde H A w τ σ -
          rhoTilde H A w τ σ * (H τ 0 - H τ 1)) := h19
    _ ≤ ∫ τ in 0..t, 4 * schattenNorm p σ * (‖H τ 0 - H τ 1‖ *
          ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ') :=
        intervalIntegral.integral_mono_on ht (hlhs_cont.intervalIntegrable (μ := volume) 0 t)
          ((continuous_const.mul (hΔH_cont.mul hinner_cont)).intervalIntegrable (μ := volume) 0 t)
          hpt
    _ = 4 * schattenNorm p σ * ∫ τ in 0..t, ‖H τ 0 - H τ 1‖ *
          ∫ τ' in 0..τ, Real.exp (-∫ u in τ'..τ, lam u) * g τ' :=
        intervalIntegral.integral_const_mul _ _

/-- **Eq. (24)** (`Eq:Norm2Node`, `main.tex:378`): for constant Hermitian Hamiltonians `H₀, H₁`,
constant finite rate `λ > 0`, and weight product bounded by `M` (`w₀(τ) w₁(τ) ≤ M`),
`‖E_T - S_T‖_{p → p} ≤ (4 T / λ) * M * ‖H₀ - H₁‖_∞²`. -/
theorem inducedSchattenNorm_exact_sub_sim_twoNode_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : Fin 2 → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w w' : ℝ → Fin 2 → ℝ} {lam M T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hw' : Continuous w')
    (hw_deriv : ∀ s i, HasDerivAt (fun u ↦ w u i) (w' s i) s)
    (hw_nonneg : ∀ s k, 0 ≤ w s k)
    (hw_sum : ∀ s, ∑ k : Fin 2, w s k = 1)
    (ha_nonneg : ∀ s k, 0 ≤ w' s k + lam * w s k)
    (hw_prod : ∀ τ ∈ Set.Icc 0 T, w τ 0 * w τ 1 ≤ M) :
    let a : ℝ → Fin 2 → ℝ := fun s k ↦ w' s k + lam * w s k
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ balancedRateMatrix (a s)
    have hA_cont : Continuous A := by
      have hw_c : Continuous w :=
        continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
      have ha_c : Continuous a :=
        continuous_pi fun k ↦ ((continuous_apply k).comp hw').add
          (continuous_const.mul ((continuous_apply k).comp hw_c))
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [A, balancedRateMatrix_apply]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact ((continuous_apply j).comp ha_c).sub
          (continuous_finset_sum_of_continuous Finset.univ (fun k s ↦ a s k)
            fun k _ ↦ (continuous_apply k).comp ha_c)
      · simp only [hij, ↓reduceIte]
        exact (continuous_apply j).comp ha_c
    inducedSchattenNorm p
      (exactChannel (fun s ↦ targetHam (w s) H) T -
        simChannel (fun _ ↦ H) A (w 0) continuous_const hA_cont T) ≤
      (4 * T / lam) * M * ‖H 0 - H 1‖ ^ 2 := by
  intro a A hA_cont
  have hB_nn : 0 ≤ (4 * T / lam) * M * ‖H 0 - H 1‖ ^ 2 := by positivity
  rw [inducedSchattenNorm_le_iff p _ hB_nn]
  intro σ
  have h23 := schattenNorm_exact_sub_sim_twoNode_double_integral p
    (H := fun _ ↦ H) continuous_const (fun _ ↦ hHerm) hw' continuous_const hw_deriv hw_nonneg
    hw_sum ha_nonneg σ hT
  have hw_cont : Continuous w :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s k).continuousAt
  have hinner_le : ∀ τ ∈ Set.Icc 0 T,
      ∫ τ' in 0..τ, Real.exp (-∫ _u in τ'..τ, lam) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) ≤
        (M * ‖H 0 - H 1‖) / lam := by
    intro τ hτ
    have hexp_simpl : ∀ τ', Real.exp (-∫ _u in τ'..τ, lam) = Real.exp (-lam * (τ - τ')) := by
      intro τ'
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; ring
    simp_rw [hexp_simpl]
    have hcont1 : Continuous fun τ' ↦
        Real.exp (-lam * (τ - τ')) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        ((((continuous_apply 0).comp hw_cont).mul ((continuous_apply 1).comp hw_cont)).mul
          continuous_const)
    have hcont2 : Continuous fun τ' ↦ Real.exp (-lam * (τ - τ')) * (M * ‖H 0 - H 1‖) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const
    calc ∫ τ' in 0..τ, Real.exp (-lam * (τ - τ')) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖)
        ≤ ∫ τ' in 0..τ, Real.exp (-lam * (τ - τ')) * (M * ‖H 0 - H 1‖) :=
          intervalIntegral.integral_mono_on hτ.1 (hcont1.intervalIntegrable (μ := volume) 0 τ)
            (hcont2.intervalIntegrable (μ := volume) 0 τ) fun τ' hτ' ↦
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hw_prod τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩) (norm_nonneg _))
                (Real.exp_pos _).le
      _ = (∫ τ' in 0..τ, Real.exp (-lam * (τ - τ'))) * (M * ‖H 0 - H 1‖) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ (1 / lam) * (M * ‖H 0 - H 1‖) :=
          mul_le_mul_of_nonneg_right (integral_exp_neg_mul_sub_lt hlam τ).le
            (mul_nonneg hM (norm_nonneg _))
      _ = (M * ‖H 0 - H 1‖) / lam := by ring
  have houter_cont : Continuous fun τ ↦ ‖H 0 - H 1‖ *
      ∫ τ' in 0..τ, Real.exp (-∫ _u in τ'..τ, lam) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) := by
    have hrew : ∀ τ, (∫ τ' in 0..τ, Real.exp (-∫ _u in τ'..τ, lam) *
          (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖)) =
        Real.exp (-lam * τ) * ∫ τ' in 0..τ, Real.exp (lam * τ') *
          (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) := fun τ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ' _ ↦ ?_
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      have hexp : Real.exp (-((τ - τ') * lam)) = Real.exp (-lam * τ) * Real.exp (lam * τ') := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, mul_assoc]
    simp_rw [hrew]
    have hg : Continuous fun τ' ↦ Real.exp (lam * τ') * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((((continuous_apply 0).comp hw_cont).mul ((continuous_apply 1).comp hw_cont)).mul
          continuous_const)
    have hint : Continuous fun τ ↦ ∫ τ' in 0..τ, Real.exp (lam * τ') *
        (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        (hg.integral_hasStrictDerivAt 0 τ).hasDerivAt.continuousAt
    exact continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hint)
  have houter_le : ∫ τ in 0..T, ‖H 0 - H 1‖ *
        ∫ τ' in 0..τ, Real.exp (-∫ _u in τ'..τ, lam) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖) ≤
      T * (‖H 0 - H 1‖ * ((M * ‖H 0 - H 1‖) / lam)) := by
    calc ∫ τ in 0..T, ‖H 0 - H 1‖ *
            ∫ τ' in 0..τ, Real.exp (-∫ _u in τ'..τ, lam) * (w τ' 0 * w τ' 1 * ‖H 0 - H 1‖)
        ≤ ∫ _τ in 0..T, ‖H 0 - H 1‖ * ((M * ‖H 0 - H 1‖) / lam) :=
          intervalIntegral.integral_mono_on hT (houter_cont.intervalIntegrable (μ := volume) 0 T)
            (continuous_const.intervalIntegrable (μ := volume) 0 T) fun τ hτ ↦
              mul_le_mul_of_nonneg_left (hinner_le τ hτ) (norm_nonneg _)
      _ = T * (‖H 0 - H 1‖ * ((M * ‖H 0 - H 1‖) / lam)) := by simp; ring
  have hstep : schattenNorm p
      ((exactChannel (fun s ↦ targetHam (w s) H) T -
          simChannel (fun _ ↦ H) A (w 0) continuous_const hA_cont T) σ) ≤
      4 * schattenNorm p σ * (T * (‖H 0 - H 1‖ * ((M * ‖H 0 - H 1‖) / lam))) := by
    change schattenNorm p (exactChannel (fun s ↦ targetHam (w s) H) T σ -
        simChannel (fun _ ↦ H) A (w 0) continuous_const hA_cont T σ) ≤ _
    rw [simChannel_apply]
    exact h23.trans
      (mul_le_mul_of_nonneg_left houter_le (mul_nonneg (by norm_num) (schattenNorm_nonneg p σ)))
  refine hstep.trans_eq ?_
  ring

/-- **Unbiased `λ → ∞` limit for the 2-node balanced scheme** (`main.tex:380`): for constant
Hermitian `H₀, H₁`, constant weights `w` (`w₀, w₁ ≥ 0`, `w₀ + w₁ = 1`), and `T ≥ 0`, the
simulation error `‖E_T - S_T(λ)‖_{p → p}` converges to `0` as `λ → ∞`. -/
theorem tendsto_inducedSchattenNorm_twoNode_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : Fin 2 → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : Fin 2 → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin 2, w k = 1)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto
      (fun lam : ℝ ↦ inducedSchattenNorm p
        (exactChannel (fun _ ↦ targetHam w H) T -
          simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k))
            w continuous_const continuous_const T))
      atTop (𝓝 0) := by
  let C0 : ℝ := 4 * T * (w 0 * w 1) * ‖H 0 - H 1‖ ^ 2
  have hupper : Tendsto (fun lam : ℝ ↦ C0 / lam) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C0)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun lam ↦ inducedSchattenNorm_nonneg p _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have h24 := inducedSchattenNorm_exact_sub_sim_twoNode_le p hHerm (w := fun _ ↦ w)
      (w' := fun _ _ ↦ 0) hlam hT (mul_nonneg (hw_nonneg 0) (hw_nonneg 1))
      continuous_const (fun s i ↦ hasDerivAt_const s (w i)) (fun _ ↦ hw_nonneg)
      (fun _ ↦ hw_sum) (fun _ k ↦ by simpa using mul_nonneg hlam.le (hw_nonneg k))
      (fun _ _ ↦ le_rfl)
    have hbound : inducedSchattenNorm p
        (exactChannel (fun _ ↦ targetHam w H) T -
          simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k))
            w continuous_const continuous_const T) ≤
        (4 * T / lam) * (w 0 * w 1) * ‖H 0 - H 1‖ ^ 2 := by
      convert h24 using 4
      simp
    refine hbound.trans_eq ?_
    dsimp only [C0]
    ring

end TwoNodeCase

end Papers.arxiv_2411_06485
