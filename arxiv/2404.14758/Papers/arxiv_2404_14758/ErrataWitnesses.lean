module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.ErrataBasic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Formal Source Discrepancy Counterexamples #5–#9 (`arxiv-2404.14758`)

Re-exports `ErrataBasic` (`erratum1`–`erratum4`) and provides compiling Lean counterexamples on
genuine `FiniteSumProblem` instances satisfying all standing assumptions of `arXiv:2404.14758` for
Errata #5–#9:

5. `erratum5_lemma9_indicator_not_supermartingale` (`Convergence_analysis.tex:464-531`, Lemma 9,
   `\ref{submartingale_setup}`): freezing `Y_{t+1}^i = Y_t^i` on `¬ 𝒜_t^i` without predictable
   drift compensation censors negative log-ratios and violates `𝔼_t[Y_{t+1}^i] ≤ Y_t^i`.
6. `erratum6_theorem4_case2_freedman_fails` (`Convergence_analysis.tex:534, 550-573`, Theorem 4,
   `\ref{freedman_concentration}`): omitting `b ≤ γ n / (800² β² ln(n / (b δ))⁴)` in Case 2
   (`b ≥ 8 κ / 9`) admits parameters violating `exp(-1 / (4 R)) ≤ δ b / n` and `s ≤ 3 / (25 L)`.
7. `erratum7_remark5c_cond_prob_fails` (`Convergence_analysis.tex:608-611`, Remark 5(c),
   `\eqref{Freedman_conclusion_3}`): when `{T_0 < n / b}` occurs only on rare upward-overshoot
   paths, the conditional probability `Pr(‖Δ_{T_0}‖_H² ≤ (κ α² γ / n) ‖Δ̃‖_H² | T_0 < n / b)` is
   `0 < 1 - δ (b / n)`.
8. `erratum8a_line783_bregman_reverse_false` and `erratum8b_theorem5_log_sq_vs_cube`
   (`Convergence_analysis.tex:698-705, 783, 789`, Theorem 5, `\ref{final_result}`): line 783's
   `f(x̃) - f(x*) ≥ 2(1 + ε₀)‖Δ̃‖_H²` fails for every `x̃ ≠ 0`, `ε₀ ≥ 0`, and line 702's
   `ln(n / δ)²` factor undercounts the `ln(n / δ)³` rate for every fixed constant `c₃`.
9. `erratum9_theorem6_eta_two_noncontraction` (`Convergence_analysis.tex:802-808`,
   `appendix.tex:297, 328-330`, Theorem 6, `\ref{global_convergence}`):
   `η = min{2/(κ√α), b/(8κ³α^{3/2})}` evaluates to `η = 2` at `b = n = 16, κ = α = 1`, giving
   `𝔼[f(x_{n/b}) - f(x*)] = f(x̃) - f(x*)` with no `ρ' < 1` strict contraction.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section Erratum5

private lemma integral_uniformBatch_4_2 (g : Batch 4 2 → ℝ) :
    ∫ β : Batch 4 2, g β ∂(uniformBatch 4 2) =
      (16 : ℝ)⁻¹ * ∑ p : Fin 4 × Fin 4, g ![p.1, p.2] := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have huf : ∀ i : Fin 4, (uniformFin 4 {i}).toReal = (4 : ℝ)⁻¹ := fun i ↦ by
    have hi := integral_uniformFin (n := 4)
      (Set.indicator ({i} : Set (Fin 4)) (fun _ ↦ (1 : ℝ)))
    rw [integral_indicator (MeasurableSet.singleton i), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def] at hi
    rw [hi, smul_eq_mul]
    simp
  have hmass : ∀ β : Batch 4 2, (uniformBatch 4 2).real {β} = (16 : ℝ)⁻¹ := fun β ↦ by
    have hpi : (uniformBatch 4 2) {β} = (Measure.pi fun _ : Fin 2 ↦ uniformFin 4) {β} := rfl
    rw [Measure.real_def, hpi, Measure.pi_singleton, Fin.prod_univ_two,
      ENNReal.toReal_mul, huf, huf]
    norm_num
  simp_rw [hmass, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  let e : Fin 4 × Fin 4 ≃ Batch 4 2 :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun β ↦ (β 0, β 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun β ↦ by ext m; fin_cases m <;> rfl }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Counterexample showing that freezing the uncompensated log-ratio sequence outside the step
gradient-noise event `𝒜_t^0` fails the supermartingale drift inequality `𝔼_t[Y_{t+1}^0] ≤ Y_t^0`:
on a 4-component problem (`b = 2, tMax = 2, μ = 1, λ = κ = 4 / 3, α = 1, β = 1 / 64, γ = 1,
δ = 7 / 4`), `L_0 = 0 < 1 < 2 = T_0` everywhere while censoring the single low-norm batch `![0, 0]`
makes `(epochMeasure 4 2 2)[Y_2^0 | ℱ_1] > Y_1^0` at every sample path. -/
theorem erratum5_lemma9_indicator_not_supermartingale :
    let P : FiniteSumProblem (Fin 1) 4 :=
      twoTypeQuadProblem 4 ![0] ![2 / 3] (4 / 3) (by norm_num)
        (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num)
        (fun j ↦ by fin_cases j; norm_num) (fun j ↦ by fin_cases j; norm_num)
        (fun j ↦ by fin_cases j; norm_num)
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let s0 : ℝ := ((2 : ℝ) ^ (14 : ℕ))⁻¹
    let xtilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![s0]
    let Hhat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let alpha : ℝ := 1
    let beta : ℝ := 1 / 64
    let gamma : ℝ := 1
    let delta : ℝ := 7 / 4
    let eps0 : ℝ := 1 / 64
    let eta : ℝ := (2 : ℝ) * Real.sqrt alpha * beta / 4
    let Llog : ℝ := Real.log ((4 : ℝ) / ((2 : ℝ) * delta))
    let A0 : ℕ → Set (EpochSample 4 2 2) := fun t ↦
      {ω | ∀ (j : ℕ), j ≤ t → (hj : j < 2) →
        ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
            svrgGrad P (ω ⟨j, hj⟩) xtilde (innerIterate P Hhat eta xtilde ω j)‖ ≤
          6 * noiseParamM P 2 * Llog *
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xtilde)}
    let A0_lma3 : ℕ → Set (EpochSample 4 2 2) := fun t ↦
      {ω | ∀ (j : ℕ), j ≤ t → (hj : j < 2) →
        ‖P.grad (innerIterate P Hhat eta xtilde ω j) -
            svrgGrad P (ω ⟨j, hj⟩) xtilde (innerIterate P Hhat eta xtilde ω j)‖ ≤
          lma3Bound P 2 delta xStar xtilde (innerIterate P Hhat eta xtilde ω j)}
    let Y_paper : ℕ → EpochSample 4 2 2 → ℝ :=
      Nat.rec
        (fun ω ↦ Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω 0 - xStar)))
        (fun t prev ω ↦ by
          classical
          exact if ω ∈ A0 t then
            Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (t + 1) - xStar)) +
              ∑ j ∈ Finset.range (t + 1),
                Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) /
                  stepCondMean P xStar Hhat eta xtilde 2 (innerIterate P Hhat eta xtilde ω j))
          else prev ω)
    let Y_lma3 : ℕ → EpochSample 4 2 2 → ℝ :=
      Nat.rec
        (fun ω ↦ Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω 0 - xStar)))
        (fun t prev ω ↦ by
          classical
          exact if ω ∈ A0_lma3 t then
            Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω (t + 1) - xStar)) +
              ∑ j ∈ Finset.range (t + 1),
                Real.log (P.localNorm xStar (innerIterate P Hhat eta xtilde ω j - xStar) /
                  stepCondMean P xStar Hhat eta xtilde 2 (innerIterate P Hhat eta xtilde ω j))
          else prev ω)
    IsMinOn P.obj Set.univ xStar ∧
      IsHessianApprox P alpha xtilde Hhat ∧
      (4 : ℝ) > (96 ^ 2 * beta ^ 2 * Llog ^ 2 / gamma) * P.kappa ∧
      xtilde ∈ localNeighborhood P xStar (eps0 * eta) ∧
      xtilde ∈ paperNeighborhood P xStar (eps0 * eta) ∧
      0 ≤ eps0 ∧ eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha) ∧
      eta ≤ min (1 / (4 * Real.sqrt alpha)) ((2 : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa)) ∧
      (2 : ℝ) < min ((4 : ℝ) / (4 * alpha * beta))
        (gamma * (4 : ℝ) / (96 ^ 2 * beta ^ 2 * Llog ^ 2)) ∧
      0 < beta ∧ 0 < gamma ∧ 0 < delta ∧
      (∀ ω : EpochSample 4 2 2,
        resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 = 0 ∧
          stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 = 2) ∧
      (∀ ω : EpochSample 4 2 2,
        Y_paper 1 ω < (epochMeasure 4 2 2)[Y_paper 2 | epochFiltration 4 2 2 1] ω) ∧
      ¬ Supermartingale Y_paper (epochFiltration 4 2 2) (epochMeasure 4 2 2) ∧
      (∀ ω : EpochSample 4 2 2,
        Y_lma3 1 ω < (epochMeasure 4 2 2)[Y_lma3 2 | epochFiltration 4 2 2 1] ω) ∧
      ¬ Supermartingale Y_lma3 (epochFiltration 4 2 2) (epochMeasure 4 2 2) := by
  intro P xStar s0 xtilde Hhat alpha beta gamma delta eps0 eta Llog A0 A0_lma3 Y_paper Y_lma3
  have hκ : P.kappa = 4 / 3 := twoTypeQuadProblem_kappa _ _ _
  have hhess : P.hess xtilde = 1 := twoTypeQuadProblem_hess _ _ _ xtilde
  have hH : IsHessianApprox P alpha xtilde Hhat := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [alpha, Hhat, ← hhess, P.isSymm_hess xtilde]
  have heta_val : eta = 1 / 128 := by dsimp [eta, alpha, beta]; norm_num
  have hL_eq : Llog = Real.log (8 / 7) := by
    dsimp [Llog, delta]; congr 1; norm_num
  have hL_ub : Llog ≤ 1 / 7 := by
    rw [hL_eq]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have hL_lb : 1 / 8 ≤ Llog := by
    have hinv : -Llog ≤ -1 / 8 := by
      rw [hL_eq, ← Real.log_inv, show ((8 / 7 : ℝ)⁻¹) = 7 / 8 by norm_num]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
    linarith
  have hlnorm : ∀ v : EuclideanSpace ℝ (Fin 1), P.localNorm xStar v = |v 0| := fun v ↦ by
    have hnn : 0 ≤ P.localNorm xStar v := by
      rw [FiniteSumProblem.localNorm_def]; exact Optimization.hessianLocalNorm_nonneg _ _ _
    rw [← Real.sqrt_sq hnn, twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
  let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(127 / 128 : ℝ) * s0]
  have hstep0 : ∀ β : Batch 4 2, svrnStep P Hhat eta xtilde β xtilde = x1 := fun β ↦ by
    ext j; fin_cases j
    dsimp only [P, Hhat]; rw [heta_val, twoTypeQuadProblem_svrnStep_apply]
    simp [xtilde, x1]; ring
  have hx1_eq : ∀ ω : EpochSample 4 2 2, innerIterate P Hhat eta xtilde ω 1 = x1 := fun ω ↦ by
    rw [innerIterate_succ_of_lt _ _ _ _ _ (by omega), innerIterate_zero, hstep0]
  have hT0 : ∀ ω : EpochSample 4 2 2,
      resumeTime P xStar Hhat eta xtilde alpha gamma ω 0 = 0 ∧
        stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 = 2 := fun ω ↦ by
    refine ⟨rfl, ?_⟩
    have hge : 1 ≤ stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 := by
      simpa using (stoppingTime_ge_add P xStar Hhat eta xtilde alpha gamma ω 0).1
    have hle := stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω 0
    by_contra hne
    have heq1 : stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 = 1 := by omega
    have hsp := stopPred_of_stoppingTime_lt P xStar Hhat eta xtilde alpha gamma ω 0 (by omega)
    rw [heq1, stopPred_iff, hx1_eq ω, hκ] at hsp
    have hn1 : P.localNorm xStar (x1 - xStar) ^ 2 = (127 / 128 : ℝ) ^ 2 * s0 ^ 2 := by
      rw [hlnorm]; dsimp [xStar]; rw [sub_zero]; simp [x1]; ring
    have hn0 : P.localNorm xStar (xtilde - xStar) ^ 2 = s0 ^ 2 := by
      rw [hlnorm]; dsimp [xStar]; rw [sub_zero]; simp [xtilde]
    rw [hn1, hn0] at hsp
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    rcases hsp with hgt | hlt
    · nlinarith [sq_pos_of_pos hs0_pos]
    · dsimp [alpha, gamma] at hlt; nlinarith [sq_pos_of_pos hs0_pos]
  have hE0 : stepCondMean P xStar Hhat eta xtilde 2 xtilde = (127 / 128 : ℝ) * s0 := by
    rw [stepCondMean_def]
    simp_rw [hstep0, hlnorm]
    rw [integral_const, probReal_univ, one_smul]
    dsimp [xStar]; rw [sub_zero]
    simp only [x1, Matrix.cons_val_zero]
    exact abs_of_pos (by positivity)
  have hstep1_norm : ∀ i k : Fin 4,
      P.localNorm xStar (svrnStep P Hhat eta xtilde ![i, k] x1 - xStar) =
        (127 / 128 - (1 / 128) *
          ((1 / 2) * ((if i = 0 then 0 else (4 / 3 : ℝ)) + (if k = 0 then 0 else 4 / 3)) *
            (-1 / 128) + 1)) * s0 := fun i k ↦ by
    rw [hlnorm]
    have hv : (svrnStep P Hhat eta xtilde ![i, k] x1 - xStar) 0 =
        (127 / 128 - (1 / 128) *
          ((1 / 2) * ((if i = 0 then 0 else (4 / 3 : ℝ)) + (if k = 0 then 0 else 4 / 3)) *
            (-1 / 128) + 1)) * s0 := by
      dsimp only [P, Hhat, xStar]; rw [sub_zero]
      rw [heta_val, twoTypeQuadProblem_svrnStep_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k <;> simp [x1, xtilde] <;> ring
    rw [hv, abs_of_nonneg]
    by_cases hi : i = 0 <;> by_cases hk : k = 0 <;>
      simp only [hi, hk, ↓reduceIte] <;> positivity
  have hE1 : stepCondMean P xStar Hhat eta xtilde 2 x1 = (48387 / 49152 : ℝ) * s0 := by
    rw [stepCondMean_def, integral_uniformBatch_4_2, Fintype.sum_prod_type]
    simp_rw [hstep1_norm]
    simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hthr_bounds : 1 / 3 < 6 * noiseParamM P 2 * Llog ∧ 6 * noiseParamM P 2 * Llog < 1 := by
    have hM : noiseParamM P 2 = Real.sqrt (2 / 3) := by
      rw [noiseParamM_def, hκ]
      split_ifs with hlt
      · exfalso; norm_num at hlt
      · congr 1; norm_num
    have hs_lo : (4 / 5 : ℝ) < Real.sqrt (2 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : Real.sqrt (2 / 3) < 5 / 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hM]
    exact ⟨by nlinarith, by nlinarith⟩
  have hA0_0 : ∀ ω : EpochSample 4 2 2, ω ∈ A0 0 := fun ω j hj0 hj2 ↦ by
    have hj : j = 0 := by omega
    subst hj
    simp only [innerIterate_zero, svrgGrad_self, sub_self, norm_zero,
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero, mul_zero, le_rfl]
  have hY1 : ∀ ω : EpochSample 4 2 2, Y_paper 1 ω = Real.log s0 := fun ω ↦ by
    change (if ω ∈ A0 0 then _ else _) = Real.log s0
    have hm0 : ω ∈ A0 0 := hA0_0 ω
    simp only [hm0, ↓reduceIte]
    rw [Finset.sum_range_one, innerIterate_zero, hx1_eq ω, hE0, hlnorm, hlnorm]
    dsimp [xStar]; rw [sub_zero, sub_zero]
    simp only [x1, xtilde, Matrix.cons_val_zero]
    rw [abs_of_pos (show (0 : ℝ) < 127 / 128 * s0 by positivity), abs_of_pos hs0_pos,
      show s0 / (127 / 128 * s0) = (128 / 127 : ℝ) by field_simp [hs0_pos.ne'],
      ← Real.log_mul (by positivity) (by norm_num)]
    congr 1; ring
  have hA0_1 : ∀ ω : EpochSample 4 2 2, ω ∈ A0 1 ↔ ¬ (ω 1 0 = 0 ∧ ω 1 1 = 0) := fun ω ↦ by
    have hnorm_diff : ∀ i k : Fin 4,
        ‖P.grad x1 - svrgGrad P ![i, k] xtilde x1‖ =
          (if i = 0 ∧ k = 0 then (1 : ℝ) else 1 / 3) * ((1 / 128 : ℝ) * s0) := fun i k ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hcoord : (P.grad x1 - svrgGrad P ![i, k] xtilde x1) 0 =
          (if i = 0 ∧ k = 0 then (-1 : ℝ) else if i = 0 ∨ k = 0 then -1 / 3 else 1 / 3) *
            ((1 / 128 : ℝ) * s0) := by
        simp only [PiLp.sub_apply]
        dsimp only [P]
        rw [twoTypeQuadProblem_grad, twoTypeQuadProblem_svrgGrad_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases k <;> simp [x1, xtilde] <;> ring
      rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hcoord, abs_mul,
        abs_of_pos (show (0 : ℝ) < (1 / 128 : ℝ) * s0 by positivity)]
      congr 1; fin_cases i <;> fin_cases k <;> norm_num
    have hxt_diff : P.localNorm xStar (x1 - xtilde) = (1 / 128 : ℝ) * s0 := by
      rw [hlnorm]
      have hv : (x1 - xtilde) 0 = (-1 / 128 : ℝ) * s0 := by simp [x1, xtilde]; ring
      rw [hv, abs_mul, abs_of_pos hs0_pos]; norm_num
    have hβ_eq : ω 1 = ![ω 1 0, ω 1 1] := by ext m; fin_cases m <;> rfl
    constructor
    · intro hmem h00
      have h1 := hmem 1 le_rfl (by omega)
      change ‖P.grad (innerIterate P Hhat eta xtilde ω 1) -
          svrgGrad P (ω 1) xtilde (innerIterate P Hhat eta xtilde ω 1)‖ ≤ _ at h1
      rw [hx1_eq ω, hβ_eq, hnorm_diff, hxt_diff, h00.1, h00.2] at h1
      simp only [and_self, ↓reduceIte] at h1
      nlinarith [hthr_bounds.2]
    · intro hnot00 j hj1 hj2
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hA0_0 ω 0 le_rfl hj2
      · change ‖P.grad (innerIterate P Hhat eta xtilde ω 1) -
            svrgGrad P (ω 1) xtilde (innerIterate P Hhat eta xtilde ω 1)‖ ≤ _
        rw [hx1_eq ω, hβ_eq, hnorm_diff, hxt_diff]
        simp only [hnot00, ↓reduceIte]
        nlinarith [hthr_bounds.1]
  let y2Val : Batch 4 2 → ℝ := fun β ↦
    Real.log s0 +
      if β 0 = 0 ∧ β 1 = 0 then 0
      else if β 0 = 0 ∨ β 1 = 0 then Real.log (48386 / 48387)
      else Real.log (48388 / 48387)
  have hy2_pair : ∀ (i k : Fin 4), ¬ (i = 0 ∧ k = 0) →
      Real.log ((127 / 128 - (1 / 128) *
          ((1 / 2) * ((if i = 0 then 0 else (4 / 3 : ℝ)) + (if k = 0 then 0 else 4 / 3)) *
            (-1 / 128) + 1)) * s0) +
        (Real.log (s0 / ((127 / 128 : ℝ) * s0)) +
          Real.log (((127 / 128 : ℝ) * s0) / ((48387 / 49152 : ℝ) * s0))) =
        y2Val ![i, k] := fun i k hne00 ↦ by
    simp only [y2Val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show s0 / (127 / 128 * s0) = (128 / 127 : ℝ) by field_simp [hs0_pos.ne'],
      show 127 / 128 * s0 / (48387 / 49152 * s0) = (48768 / 48387 : ℝ) by
        field_simp [hs0_pos.ne']; ring,
      ← Real.log_mul (by norm_num) (by norm_num)]
    by_cases hi : i = 0 <;> by_cases hk : k = 0
    · exact False.elim (hne00 ⟨hi, hk⟩)
    · simp only [hi, hk, ↓reduceIte, and_false, true_or]
      rw [Real.log_mul (by norm_num) hs0_pos.ne', add_comm _ (Real.log s0), add_assoc,
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; congr 1; norm_num
    · simp only [hi, hk, ↓reduceIte, false_and, or_true]
      rw [Real.log_mul (by norm_num) hs0_pos.ne', add_comm _ (Real.log s0), add_assoc,
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; congr 1; norm_num
    · simp only [hi, hk, ↓reduceIte, false_and, or_self]
      rw [Real.log_mul (by norm_num) hs0_pos.ne', add_comm _ (Real.log s0), add_assoc,
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; congr 1; norm_num
  have hY2 : ∀ ω : EpochSample 4 2 2, Y_paper 2 ω = y2Val (ω 1) := fun ω ↦ by
    change (if ω ∈ A0 1 then _ else Y_paper 1 ω) = y2Val (ω 1)
    rw [hY1 ω]
    by_cases h00 : ω 1 0 = 0 ∧ ω 1 1 = 0
    · have hnot : ω ∉ A0 1 := fun hm ↦ (hA0_1 ω).mp hm h00
      simp only [hnot, ↓reduceIte]
      dsimp [y2Val]; rw [h00.1, h00.2]; simp
    · have hmem : ω ∈ A0 1 := (hA0_1 ω).mpr h00
      simp only [hmem, ↓reduceIte]
      rw [Finset.sum_range_succ, Finset.sum_range_one, innerIterate_zero,
        innerIterate_succ_of_lt _ _ _ _ _ (by omega : 1 < 2), hx1_eq ω, hE0, hE1]
      have hβ_eq : ω 1 = ![ω 1 0, ω 1 1] := by ext m; fin_cases m <;> rfl
      change Real.log (P.localNorm xStar (svrnStep P Hhat eta xtilde (ω 1) x1 - xStar)) + _ = _
      rw [hβ_eq, hstep1_norm, hlnorm, hlnorm]
      dsimp [xStar]; rw [sub_zero, sub_zero]
      simp only [xtilde, x1, Matrix.cons_val_zero]
      rw [abs_of_pos hs0_pos, abs_of_pos (show (0 : ℝ) < 127 / 128 * s0 by positivity)]
      exact hy2_pair (ω 1 0) (ω 1 1) h00
  have hint_y2 : Real.log s0 < ∫ β : Batch 4 2, y2Val β ∂(uniformBatch 4 2) := by
    rw [integral_uniformBatch_4_2, Fintype.sum_prod_type]
    have hsum : (16 : ℝ)⁻¹ * ∑ x : Fin 4, ∑ y : Fin 4, y2Val ![x, y] =
        Real.log s0 +
          (16 : ℝ)⁻¹ * (6 * Real.log (48386 / 48387) + 9 * Real.log (48388 / 48387)) := by
      simp only [y2Val, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, and_self, ↓reduceIte, Fin.reduceEq, and_false, false_and,
        true_or, or_true, or_self]
      ring
    rw [hsum]
    have hl1 : -1 / 48386 ≤ Real.log (48386 / 48387) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48387 / 48386)
      rw [show (48387 / 48386 : ℝ) = (48386 / 48387)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hl2 : 1 / 48388 ≤ Real.log (48388 / 48387) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48387 / 48388)
      rw [show (48387 / 48388 : ℝ) = (48388 / 48387)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    linarith
  have hce_gt : ∀ ω : EpochSample 4 2 2,
      Y_paper 1 ω < (epochMeasure 4 2 2)[Y_paper 2 | epochFiltration 4 2 2 1] ω := by
    have hY2_eq : Y_paper 2 = fun ω : EpochSample 4 2 2 ↦ y2Val (ω ⟨1, by omega⟩) :=
      funext hY2
    have hae := condExp_epochFiltration_step (n := 4) (b := 2) (tMax := 2) (by omega : 1 < 2)
      (fun _ β ↦ y2Val β) (fun _ ↦ stronglyMeasurable_const)
    rw [← hY2_eq] at hae
    have hpt := ae_iff_forall_epochMeasure.mp hae
    intro ω
    rw [hpt ω, hY1 ω]
    exact hint_y2
  have hnot_sm : ¬ Supermartingale Y_paper (epochFiltration 4 2 2) (epochMeasure 4 2 2) := by
    intro hsm
    have hle := ae_iff_forall_epochMeasure.mp (hsm.2.1 1 2 (by omega)) (fun _ _ ↦ 0)
    linarith [hce_gt (fun _ _ ↦ 0)]
  have hlma3_eq : ∀ xt, lma3Bound P 2 delta xStar xtilde xt =
      4 * Real.sqrt (2 / 3) * Llog * P.localNorm xStar (xt - xtilde) := fun xt ↦ by
    rw [lma3Bound_def, hκ]
    split_ifs with hlt
    · exfalso; norm_num at hlt
    · change 4 * Real.sqrt ((4 / 3 : ℝ) / 2) * Llog * P.localNorm xStar (xt - xtilde) = _
      congr 3; norm_num
  have hthr_lma3 : 1 / 3 < 4 * Real.sqrt (2 / 3) * Llog ∧ 4 * Real.sqrt (2 / 3) * Llog < 1 := by
    have hs_lo : (4 / 5 : ℝ) < Real.sqrt (2 / 3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : Real.sqrt (2 / 3) < 5 / 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  have hA0_lma3_0 : ∀ ω : EpochSample 4 2 2, ω ∈ A0_lma3 0 := fun ω j hj0 hj2 ↦ by
    have hj : j = 0 := by omega
    subst hj
    simp only [innerIterate_zero, svrgGrad_self, sub_self, norm_zero, hlma3_eq,
      FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_zero, mul_zero, le_rfl]
  have hA0_lma3_1 : ∀ ω : EpochSample 4 2 2, ω ∈ A0_lma3 1 ↔ ¬ (ω 1 0 = 0 ∧ ω 1 1 = 0) := by
    intro ω
    have hnorm_diff : ∀ i k : Fin 4,
        ‖P.grad x1 - svrgGrad P ![i, k] xtilde x1‖ =
          (if i = 0 ∧ k = 0 then (1 : ℝ) else 1 / 3) * ((1 / 128 : ℝ) * s0) := fun i k ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have hcoord : (P.grad x1 - svrgGrad P ![i, k] xtilde x1) 0 =
          (if i = 0 ∧ k = 0 then (-1 : ℝ) else if i = 0 ∨ k = 0 then -1 / 3 else 1 / 3) *
            ((1 / 128 : ℝ) * s0) := by
        simp only [PiLp.sub_apply]
        dsimp only [P]
        rw [twoTypeQuadProblem_grad, twoTypeQuadProblem_svrgGrad_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases k <;> simp [x1, xtilde] <;> ring
      rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, hcoord, abs_mul,
        abs_of_pos (show (0 : ℝ) < (1 / 128 : ℝ) * s0 by positivity)]
      congr 1; fin_cases i <;> fin_cases k <;> norm_num
    have hxt_diff : P.localNorm xStar (x1 - xtilde) = (1 / 128 : ℝ) * s0 := by
      rw [hlnorm]
      have hv : (x1 - xtilde) 0 = (-1 / 128 : ℝ) * s0 := by simp [x1, xtilde]; ring
      rw [hv, abs_mul, abs_of_pos hs0_pos]; norm_num
    have hβ_eq : ω 1 = ![ω 1 0, ω 1 1] := by ext m; fin_cases m <;> rfl
    constructor
    · intro hmem h00
      have h1 := hmem 1 le_rfl (by omega)
      change ‖P.grad (innerIterate P Hhat eta xtilde ω 1) -
          svrgGrad P (ω 1) xtilde (innerIterate P Hhat eta xtilde ω 1)‖ ≤ _ at h1
      rw [hlma3_eq, hx1_eq ω, hβ_eq, hnorm_diff, hxt_diff, h00.1, h00.2] at h1
      simp only [and_self, ↓reduceIte] at h1
      nlinarith [hthr_lma3.2]
    · intro hnot00 j hj1 hj2
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hA0_lma3_0 ω 0 le_rfl hj2
      · change ‖P.grad (innerIterate P Hhat eta xtilde ω 1) -
            svrgGrad P (ω 1) xtilde (innerIterate P Hhat eta xtilde ω 1)‖ ≤ _
        rw [hlma3_eq, hx1_eq ω, hβ_eq, hnorm_diff, hxt_diff]
        simp only [hnot00, ↓reduceIte]
        nlinarith [hthr_lma3.1]
  have hY1_lma3_eq : Y_lma3 1 = Y_paper 1 := by
    ext ω
    change (if ω ∈ A0_lma3 0 then _ else _) = (if ω ∈ A0 0 then _ else _)
    simp only [hA0_lma3_0 ω, hA0_0 ω, ↓reduceIte]
  have hY2_lma3_eq : Y_lma3 2 = Y_paper 2 := by
    ext ω
    change (if ω ∈ A0_lma3 1 then _ else Y_lma3 1 ω) = (if ω ∈ A0 1 then _ else Y_paper 1 ω)
    rw [hY1_lma3_eq]
    by_cases h00 : ω 1 0 = 0 ∧ ω 1 1 = 0
    · have h1 : ω ∉ A0_lma3 1 := fun hm ↦ (hA0_lma3_1 ω).mp hm h00
      have h2 : ω ∉ A0 1 := fun hm ↦ (hA0_1 ω).mp hm h00
      simp only [h1, h2, ↓reduceIte]
    · have h1 : ω ∈ A0_lma3 1 := (hA0_lma3_1 ω).mpr h00
      have h2 : ω ∈ A0 1 := (hA0_1 ω).mpr h00
      simp only [h1, h2, ↓reduceIte]
  have hce_gt_lma3 : ∀ ω : EpochSample 4 2 2,
      Y_lma3 1 ω < (epochMeasure 4 2 2)[Y_lma3 2 | epochFiltration 4 2 2 1] ω := by
    rw [hY1_lma3_eq, hY2_lma3_eq]
    exact hce_gt
  have hnot_sm_lma3 : ¬ Supermartingale Y_lma3 (epochFiltration 4 2 2) (epochMeasure 4 2 2) := by
    intro hsm
    have hle := ae_iff_forall_epochMeasure.mp (hsm.2.1 1 2 (by omega)) (fun _ _ ↦ 0)
    linarith [hce_gt_lma3 (fun _ _ ↦ 0)]
  refine ⟨twoTypeQuadProblem_isMinOn_zero _ _ _, hH, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, hT0, hce_gt, hnot_sm, hce_gt_lma3, hnot_sm_lma3⟩
  · rw [hκ]; dsimp [beta, gamma]
    have hsq : Llog ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL_ub 2
    linarith
  · rw [mem_localNeighborhood_iff, hlnorm]
    dsimp [xStar]; rw [sub_zero]
    simp only [xtilde, Matrix.cons_val_zero, abs_of_pos hs0_pos]
    change s0 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
    rw [heta_val]; dsimp [s0, eps0]; norm_num
  · rw [mem_paperNeighborhood_iff_loc, hlnorm]
    dsimp [xStar]; rw [sub_zero]
    simp only [xtilde, Matrix.cons_val_zero, sq_abs]
    change s0 ^ 2 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
    rw [heta_val]; dsimp [s0, eps0]; norm_num
  · dsimp [eps0, alpha]
    rw [Real.sqrt_one, mul_one, lt_div_iff₀ (by positivity)]
    linarith [exp_two_lt_eight_err]
  · rw [heta_val, hκ]; dsimp [alpha]; norm_num
  · refine lt_min (by dsimp [alpha, beta]; norm_num) ?_
    have hsq : Llog ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL_ub 2
    have hden : 0 < 96 ^ 2 * beta ^ 2 * Llog ^ 2 := by dsimp [beta]; nlinarith
    rw [lt_div_iff₀ hden]; dsimp [gamma, beta]; nlinarith

end Erratum5

section Erratum6

/-- Counterexample showing the necessity of the `ln⁴` mini-batch upper bound
`b ≤ γ n / (800² β² ln(n / (b δ))⁴)` in the large-batch Freedman concentration regime
(`b ≥ 8 κ / 9`): `(n = 10¹⁰, b = 10⁷, α = 1, κ = 1, β = 1, δ = 1/4, γ = 20000)` satisfies the
`ln²` bounds while `s > 3 / (25 L)` and `exp(-1 / (4 R)) > 1 / 3 > δ (b / n)`. -/
theorem erratum6_theorem4_case2_freedman_fails :
    let n : ℕ := 10 ^ 10
    let _hne : NeZero n := ⟨by norm_num [n]⟩
    let P := stdQuadProblem n
    let b : ℕ := 10 ^ 7
    let alpha : ℝ := 1
    let beta : ℝ := 1
    let delta : ℝ := 1 / 4
    let gamma : ℝ := 20000
    let eta : ℝ := (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ)
    let Llog : ℝ := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let omega_bv : ℝ := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let s : ℝ := 96 * eta * omega_bv * Real.sqrt alpha * noiseParamM P b * Llog
    let R : ℝ := 2 * Real.log (1 + s)
    (n : ℝ) > 400 * P.kappa * alpha ^ 2 * gamma * Llog ^ 2 ∧
      gamma > 1280 * beta ^ 2 * Llog ∧
      eta ≤ min (1 / (4 * Real.sqrt alpha)) ((b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa)) ∧
      (b : ℝ) < min ((n : ℝ) / (4 * alpha * beta))
        (gamma * (n : ℝ) / (96 ^ 2 * beta ^ 2 * Llog ^ 2)) ∧
      3 / (25 * Llog) < s ∧
      delta * ((b : ℝ) / (n : ℝ)) < Real.exp (-1 / (4 * R)) := by
  intro n _hne P b alpha beta delta gamma eta Llog omega_bv s R
  have hκ : P.kappa = 1 := stdQuadProblem_kappa n
  have harg : (n : ℝ) / ((b : ℝ) * delta) = 4000 := by
    dsimp [n, b, delta]
    norm_num
  have he1_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he1_gt : 2.7 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hlog_gt8 : 8 < Llog := by
    dsimp [Llog]
    rw [harg, ← Real.log_exp 8]
    refine Real.log_lt_log (Real.exp_pos 8) ?_
    have he8 : Real.exp 8 = Real.exp 1 ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he8]
    have hpow : (2.72 : ℝ) ^ 8 < 4000 := by norm_num
    exact (pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)).trans hpow
  have hlog_lt9 : Llog < 9 := by
    dsimp [Llog]
    rw [harg, ← Real.log_exp 9]
    refine Real.log_lt_log (by norm_num) ?_
    have he9 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he9]
    have hpow : (4000 : ℝ) < (2.7 : ℝ) ^ 9 := by norm_num
    exact hpow.trans (pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num))
  have hb_ge : ¬ ((b : ℝ) < (8 / 9 : ℝ) * P.kappa) := by
    rw [hκ]; dsimp [b]; norm_num
  have hM : noiseParamM P b = Real.sqrt (1 / (b : ℝ)) := by
    rw [noiseParamM_def]
    split_ifs
    rw [hκ]
  have hs_gt : (3 / 20 : ℝ) < s := by
    have hωM : omega_bv * noiseParamM P b = Real.sqrt (1 / 20) := by
      rw [hM]
      dsimp [omega_bv]
      rw [hκ, ← Real.sqrt_mul (by positivity)]
      congr 1
      dsimp [n, b, alpha, gamma]
      norm_num
    have hs20 : (1 / 5 : ℝ) < Real.sqrt (1 / 20) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hs_eq : s = 96 * (1 / 1000 : ℝ) * Real.sqrt (1 / 20) * Llog := by
      dsimp [s, eta, alpha]
      have heq_eta : (b : ℝ) * Real.sqrt 1 * beta / (n : ℝ) = 1 / 1000 := by
        dsimp [n, b, beta]; norm_num
      rw [heq_eta, Real.sqrt_one, mul_one]
      calc
        96 * (1 / 1000 : ℝ) * omega_bv * noiseParamM P b * Llog
            = 96 * (1 / 1000 : ℝ) * (omega_bv * noiseParamM P b) * Llog := by ring
        _ = 96 * (1 / 1000 : ℝ) * Real.sqrt (1 / 20) * Llog := by rw [hωM]
    rw [hs_eq]
    have h1 : 96 * (1 / 1000 : ℝ) * (1 / 5 : ℝ) * 8 <
        96 * (1 / 1000 : ℝ) * Real.sqrt (1 / 20) * Llog := by
      have hpos : (0 : ℝ) < 96 * (1 / 1000 : ℝ) := by norm_num
      exact mul_lt_mul (mul_lt_mul_of_pos_left hs20 hpos) hlog_gt8.le (by norm_num) (by positivity)
    linarith
  have hR_gt : 1 / 4 < R := by
    have hexp_lt : Real.exp (1 / 8) < 1 + s := by
      have he8_lt : Real.exp (1 / 8 : ℝ) ^ 8 < (23 / 20 : ℝ) ^ 8 := by
        have heq : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [heq]
        exact he1_lt.trans (by norm_num)
      have hlt23 : Real.exp (1 / 8 : ℝ) < 23 / 20 := by
        by_contra h
        have hle := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 8
        linarith
      linarith [hs_gt]
    have hlog_gt : 1 / 8 < Real.log (1 + s) := by
      have hlt := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at hlt
    dsimp [R]
    linarith
  have hexp_gt : delta * ((b : ℝ) / (n : ℝ)) < Real.exp (-1 / (4 * R)) := by
    have hR_pos : 0 < R := by linarith
    have harg_gt : -1 < -1 / (4 * R) := by
      have h1 : 1 < 4 * R := by linarith
      rw [neg_div, neg_lt_neg_iff]
      exact (div_lt_one (by positivity)).mpr h1
    have he_inv : 1 / 3 < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      exact (div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith only [he1_lt])
    have hdbn : delta * ((b : ℝ) / (n : ℝ)) = 1 / 4000 := by
      dsimp [n, b, delta]; norm_num
    rw [hdbn]
    have h1 : (1 / 4000 : ℝ) < 1 / 3 := by norm_num
    exact h1.trans (he_inv.trans (Real.exp_lt_exp.mpr harg_gt))
  refine ⟨?_, ?_, ?_, ?_, ?_, hexp_gt⟩
  · rw [hκ]; dsimp [n, alpha, gamma]
    have hsq : Llog ^ 2 < 9 ^ 2 := pow_lt_pow_left₀ hlog_lt9 (by linarith) (by norm_num)
    nlinarith
  · dsimp [gamma, beta]; nlinarith
  · rw [hκ]; dsimp [eta, alpha, beta, b, n]; norm_num
  · refine lt_min ?_ ?_
    · dsimp [n, b, alpha, beta]; norm_num
    · have hsq : Llog ^ 2 < 9 ^ 2 := pow_lt_pow_left₀ hlog_lt9 (by linarith) (by norm_num)
      have hden_pos : 0 < 96 ^ 2 * beta ^ 2 * Llog ^ 2 := by
        have : 0 < Llog := by linarith
        dsimp [beta]; positivity
      rw [lt_div_iff₀ hden_pos]
      dsimp [b, gamma, n, beta]
      nlinarith
  · have h3 : 3 / (25 * Llog) < 3 / (25 * 8) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith [h3, hs_gt]

end Erratum6

section Erratum7

/-- Counterexample showing that conditioning on `{T_0 < n / b}` in the first-stopping-time
bound fails when `{T_0 < n / b}` occurs only on rare upward-overshoot outlier trajectories: on a
2D problem (`n = 2⁵⁶, b = 2⁵³, tMax = n / b = 8, μ = 1, λ = κ = 16, α = 1, β = 3 / 2, δ = 2⁻¹⁰,
γ = 180000 ln(n / (b δ))⁴`) satisfying both the `ln²` and `ln⁴` Freedman hypotheses, `{T_0 < 8}`
has positive probability yet `‖Δ_{T_0}‖_H² > (κ α² γ / n) ‖Δ̃‖_H²` on every trajectory, giving
conditional probability `0 < 1 - δ (b / n)`. -/
theorem erratum7_remark5c_cond_prob_fails :
    let n : ℕ := 2 ^ 56
    let _hne : NeZero n := ⟨by norm_num [n]⟩
    let b : ℕ := 2 ^ 53
    let a1_0 : ℝ := ((2 : ℝ) ^ 56 - 16) / (2 * ((2 : ℝ) ^ 56 - 1))
    let P : FiniteSumProblem (Fin 2) n :=
      twoTypeQuadProblem n ![8, 1 / 2] ![a1_0, 1 / 2] 16 (by norm_num)
        (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
        (fun j ↦ by fin_cases j <;> dsimp [a1_0] <;> norm_num)
        (fun j ↦ by fin_cases j <;> dsimp [a1_0] <;> norm_num)
        (fun j ↦ by fin_cases j <;> dsimp [n, a1_0] <;> norm_num)
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let s0 : ℝ := ((2 : ℝ) ^ (30 : ℕ))⁻¹
    let xtilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s0, s0]
    let Hhat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let alpha : ℝ := 1
    let beta : ℝ := 3 / 2
    let delta : ℝ := ((2 : ℝ) ^ (10 : ℕ))⁻¹
    let eps0 : ℝ := 1 / 128
    let eta : ℝ := (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ)
    let Llog : ℝ := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let gamma : ℝ := 180000 * Llog ^ 4
    let C : Set (EpochSample n b 8) :=
      {ω | stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0 < 8}
    let E : Set (EpochSample n b 8) :=
      {ω | P.localNorm xStar
          (innerIterate P Hhat eta xtilde ω
            (stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0) - xStar) ^ 2 ≤
        (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2}
    IsMinOn P.obj Set.univ xStar ∧
      xtilde ≠ xStar ∧
      IsHessianApprox P alpha xtilde Hhat ∧
      n / b = 8 ∧
      0 ≤ eps0 ∧ eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha) ∧
      0 ≤ eta ∧ eta < 1 / (4 * Real.sqrt alpha) ∧
      eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa) ∧
      0 < beta ∧ 0 < gamma ∧ 0 < delta ∧ delta ≤ 1 ∧ 4 ≤ Llog ∧
      1280 * beta ^ 2 * Llog < gamma ∧
      400 * P.kappa * alpha ^ 2 * gamma * Llog ^ 2 < (n : ℝ) ∧
      P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1 ∧
      (800 : ℝ) ^ 2 * beta ^ 2 * Llog ^ 4 * P.kappa / gamma ≤ (n : ℝ) ∧
      (b : ℝ) ≤ gamma * (n : ℝ) / ((800 : ℝ) ^ 2 * beta ^ 2 * Llog ^ 4) ∧
      (b : ℝ) < min ((n : ℝ) / (4 * alpha * beta))
        (gamma * (n : ℝ) / (96 ^ 2 * beta ^ 2 * Llog ^ 2)) ∧
      3 * beta / gamma < 1 / 16 ∧
      xtilde ∈ localNeighborhood P xStar (eps0 * eta) ∧
      xtilde ∈ paperNeighborhood P xStar (eps0 * eta) ∧
      epochMeasure n b 8 C ≠ 0 ∧
      ((epochMeasure n b 8)[|C]).real E = 0 ∧
      ((epochMeasure n b 8)[|C]).real E < 1 - delta * ((b : ℝ) / (n : ℝ)) := by
  intro n _hne b a1_0 P xStar s0 xtilde Hhat alpha beta delta eps0 eta Llog gamma C E
  have hκ : P.kappa = 16 := twoTypeQuadProblem_kappa _ _ _
  have hhess : P.hess xtilde = 1 := twoTypeQuadProblem_hess _ _ _ xtilde
  have hH : IsHessianApprox P alpha xtilde Hhat := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [alpha, Hhat, ← hhess, P.isSymm_hess xtilde]
  have heta_val : eta = 3 / 16 := by dsimp [eta, b, alpha, beta, n]; norm_num
  have hL_eq : Llog = 13 * Real.log 2 := by
    have harg : (n : ℝ) / ((b : ℝ) * delta) = (2 : ℝ) ^ (13 : ℕ) := by
      dsimp [n, b, delta]; norm_num
    dsimp [Llog]; rw [harg, Real.log_pow, Nat.cast_ofNat]
  have hL_lb : 13 / 2 < Llog := by rw [hL_eq]; linarith [log_two_gt_half_err]
  have hL_ub : Llog < 13 := by rw [hL_eq]; linarith [log_two_lt_one_err]
  have hL4_pos : 0 < Llog ^ 4 := by positivity
  have hγ_lb : 180000 * (13 / 2 : ℝ) ^ 4 < gamma := by
    dsimp [gamma]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hL_lb (by norm_num) (by norm_num)) (by norm_num)
  have hnorm0_sq : P.localNorm xStar (xtilde - xStar) ^ 2 = 2 * s0 ^ 2 := by
    rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_two]
    simp [xStar, xtilde]; ring
  have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
  have hcoord1 : ∀ (ω : EpochSample n b 8) (t : ℕ), t ≤ 8 →
      innerIterate P Hhat eta xtilde ω t 1 = (13 / 16 : ℝ) ^ t * s0 := by
    intro ω t
    induction t with
    | zero => intro _; simp [innerIterate_zero, xtilde]
    | succ t ih =>
      intro ht1
      have ht8 : t < 8 := by omega
      have hih := ih ht8.le
      rw [innerIterate_succ_of_lt _ _ _ _ _ ht8]
      have hstep : svrnStep P Hhat eta xtilde (ω ⟨t, ht8⟩)
          (innerIterate P Hhat eta xtilde ω t) 1 =
          innerIterate P Hhat eta xtilde ω t 1 - (3 / 16 : ℝ) *
            (((b : ℝ)⁻¹ * ∑ m : Fin b,
              2 * (if ω ⟨t, ht8⟩ m = 0 then (![8, (1 / 2 : ℝ)] : Fin 2 → ℝ) 1
                else (![a1_0, (1 / 2 : ℝ)] : Fin 2 → ℝ) 1)) *
              (innerIterate P Hhat eta xtilde ω t 1 - xtilde 1) + xtilde 1) := by
        simpa only [P, Hhat, heta_val] using
          twoTypeQuadProblem_svrnStep_apply (n := n) ![8, 1 / 2] ![a1_0, 1 / 2] 16 (3 / 16) xtilde
            (ω ⟨t, ht8⟩) (innerIterate P Hhat eta xtilde ω t) 1
      rw [hstep, hih]
      have hconst : ∀ m : Fin b,
          (2 : ℝ) * (if ω ⟨t, ht8⟩ m = 0 then (![8, (1 / 2 : ℝ)] : Fin 2 → ℝ) 1
            else (![a1_0, (1 / 2 : ℝ)] : Fin 2 → ℝ) 1) = 1 := fun m ↦ by
        split_ifs <;> norm_num
      simp_rw [hconst]
      have hb_ne : (b : ℝ) ≠ 0 := by dsimp [b]; norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hb_ne, one_mul, xtilde, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hemp : E = ∅ := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    set T0 := stoppingTime P xStar Hhat eta xtilde alpha gamma ω 0
    have hT0_le : T0 ≤ 8 := stoppingTime_le P xStar Hhat eta xtilde alpha gamma ω 0
    have hsq_ge : ((13 / 16 : ℝ) ^ 8 * s0) ^ 2 ≤
        P.localNorm xStar (innerIterate P Hhat eta xtilde ω T0 - xStar) ^ 2 := by
      rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_two]
      dsimp [xStar]; rw [sub_zero, hcoord1 ω T0 hT0_le]
      have hpow : (13 / 16 : ℝ) ^ 8 ≤ (13 / 16 : ℝ) ^ T0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hT0_le
      have hmul : (13 / 16 : ℝ) ^ 8 * s0 ≤ (13 / 16 : ℝ) ^ T0 * s0 :=
        mul_le_mul_of_nonneg_right hpow hs0_pos.le
      have hsq := pow_le_pow_left₀ (by positivity) hmul 2
      nlinarith [sq_nonneg (innerIterate P Hhat eta xtilde ω T0 0)]
    have hcoeff_lt : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * (2 * s0 ^ 2) <
        ((13 / 16 : ℝ) ^ 8 * s0) ^ 2 := by
      rw [hκ]; dsimp [alpha, gamma, n]
      have hL4_ub : Llog ^ 4 < (13 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hL_ub (by linarith) (by norm_num)
      have hnum : (16 * 1 ^ 2 * (180000 * (13 : ℝ) ^ 4) / (2 : ℝ) ^ 56) * 2 <
          ((13 / 16 : ℝ) ^ 8) ^ 2 := by norm_num
      have hs0_sq : 0 < s0 ^ 2 := sq_pos_of_pos hs0_pos
      nlinarith
    rw [hnorm0_sq]
    exact hcoeff_lt.trans_le hsq_ge
  let ω0 : EpochSample n b 8 := fun _ _ ↦ 0
  have hstep_ω0 : ∀ t : ℕ, (ht : t < 8) →
      innerIterate P Hhat eta xtilde ω0 (t + 1) 0 =
        -2 * innerIterate P Hhat eta xtilde ω0 t 0 + (45 / 16 : ℝ) * s0 := fun t ht ↦ by
    rw [innerIterate_succ_of_lt _ _ _ _ _ ht]
    dsimp only [P, Hhat]
    rw [heta_val, twoTypeQuadProblem_svrnStep_apply]
    have hb_ne : (b : ℝ) ≠ 0 := by dsimp [b]; norm_num
    simp only [ω0, ↓reduceIte, Matrix.cons_val_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, xtilde]
    have h16 : (b : ℝ)⁻¹ * ((b : ℝ) * (2 * 8)) = 16 := by field_simp [hb_ne]; ring
    rw [h16]; ring
  have hx6_ω0 : innerIterate P Hhat eta xtilde ω0 6 0 = (79 / 16 : ℝ) * s0 := by
    have h0 : innerIterate P Hhat eta xtilde ω0 0 0 = s0 := by simp [innerIterate_zero, xtilde]
    rw [hstep_ω0 5 (by omega), hstep_ω0 4 (by omega), hstep_ω0 3 (by omega),
      hstep_ω0 2 (by omega), hstep_ω0 1 (by omega), hstep_ω0 0 (by omega), h0]
    ring
  have hC_ω0 : ω0 ∈ C := by
    dsimp [C]
    by_contra hge
    have hgt6 : 6 < stoppingTime P xStar Hhat eta xtilde alpha gamma ω0 0 := by omega
    have hns := not_stopPred_between P xStar Hhat eta xtilde alpha gamma ω0 0 6
      (by simp [resumeTime_zero]) hgt6
    apply hns; rw [stopPred_iff]; left
    rw [twoTypeQuadProblem_localNorm_sq, Fin.sum_univ_two, hnorm0_sq]
    dsimp [xStar]; rw [sub_zero, hx6_ω0]
    have hs0_sq : 0 < s0 ^ 2 := sq_pos_of_pos hs0_pos
    nlinarith [exp_two_lt_eight_err, sq_nonneg (innerIterate P Hhat eta xtilde ω0 6 1)]
  have hC_ne : epochMeasure n b 8 C ≠ 0 := fun h0 ↦
    epochMeasure_singleton_ne_zero ω0 (measure_mono_null (Set.singleton_subset_iff.mpr hC_ω0) h0)
  have hn_paper : 400 * P.kappa * alpha ^ 2 * gamma * Llog ^ 2 < (n : ℝ) := by
    rw [hκ]; dsimp [alpha, gamma, n]
    have hL6 : Llog ^ 6 < (13 : ℝ) ^ 6 := pow_lt_pow_left₀ hL_ub (by linarith) (by norm_num)
    have hEq : 400 * 16 * 1 ^ 2 * (180000 * Llog ^ 4) * Llog ^ 2 = 1152000000 * Llog ^ 6 := by ring
    rw [hEq]
    have hnum : (1152000000 : ℝ) * 13 ^ 6 < (2 : ℝ) ^ 56 := by norm_num
    linarith
  refine ⟨twoTypeQuadProblem_isMinOn_zero _ _ _, ?_, hH, by dsimp [n, b], by norm_num,
    ?_, by rw [heta_val]; norm_num, ?_, ?_, by norm_num, by positivity,
    by dsimp [delta]; positivity, by dsimp [delta]; norm_num, by linarith, ?_, hn_paper,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hC_ne, by rw [hemp, measureReal_empty], ?_⟩
  · intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp [xtilde, xStar, hs0_pos.ne'] at h0
  · dsimp [eps0, alpha]
    rw [Real.sqrt_one, mul_one, lt_div_iff₀ (by positivity)]
    linarith [exp_two_lt_eight_err]
  · rw [heta_val]; dsimp [alpha]; norm_num
  · rw [heta_val, hκ]; dsimp [b, alpha]; norm_num
  · dsimp [beta, gamma]
    have hL3 : (1 : ℝ) < Llog ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    nlinarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
    rw [div_le_one hn_pos]
    have hL2 : (1 : ℝ) ≤ Llog ^ 2 := by nlinarith
    have hnn : 0 ≤ P.kappa * alpha ^ 2 * gamma := by rw [hκ]; positivity
    nlinarith
  · rw [hκ]; dsimp [beta, gamma, n]
    rw [show (800 : ℝ) ^ 2 * (3 / 2) ^ 2 * Llog ^ 4 * 16 / (180000 * Llog ^ 4) =
      (128 * Llog ^ 4) / Llog ^ 4 by ring, mul_div_cancel_right₀ _ hL4_pos.ne']
    norm_num
  · rw [le_div_iff₀ (by dsimp [beta]; positivity)]
    dsimp [b, gamma, n, beta]
    linarith
  · refine lt_min (by dsimp [b, n, alpha, beta]; norm_num) ?_
    have hden : 0 < 96 ^ 2 * beta ^ 2 * Llog ^ 2 := by dsimp [beta]; positivity
    rw [lt_div_iff₀ hden]; dsimp [b, gamma, n, beta]
    have hL2 : (4 : ℝ) ^ 2 < Llog ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hn_pos : (0 : ℝ) < (2 : ℝ) ^ 53 := by positivity
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]; dsimp [beta]; linarith [hγ_lb]
  · have hnn : 0 ≤ P.localNorm xStar (xtilde - xStar) := by
      rw [FiniteSumProblem.localNorm_def]; exact Optimization.hessianLocalNorm_nonneg _ _ _
    rw [mem_localNeighborhood_iff, ← Real.sqrt_sq hnn, hnorm0_sq]
    have hrt : Real.sqrt (2 * s0 ^ 2) < 2 * s0 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith [sq_pos_of_pos hs0_pos]
    have hub : 2 * s0 < (P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta) := by
      change 2 * s0 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
      rw [heta_val]; dsimp [s0, eps0]; norm_num
    exact hrt.trans hub
  · rw [mem_paperNeighborhood_iff_loc, hnorm0_sq]
    change 2 * s0 ^ 2 < ((1 : ℝ) ^ ((3 : ℝ) / 2) / 1) * (eps0 * eta)
    rw [heta_val]; dsimp [s0, eps0]; norm_num
  · rw [hemp, measureReal_empty]; dsimp [delta, b, n]; norm_num

end Erratum7

section Erratum8

/-- Counterexample showing that the reversed quadratic lower bound
`f(x̃) - f(x*) ≥ 2(1 + ε₀)‖x̃ - x*‖_H²` fails for every `x̃ ≠ 0` and `ε₀ ≥ 0` on the standard
quadratic `f(x) = x² / 2`, where `f(x̃) - f(x*) = (1 / 2) ‖x̃ - x*‖_H²`. -/
theorem erratum8a_line783_bregman_reverse_false :
    let P := stdQuadProblem 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    ∀ (xtilde : EuclideanSpace ℝ (Fin 1)) (eps0 : ℝ), xtilde ≠ xStar → 0 ≤ eps0 →
      ¬ (2 * (1 + eps0) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤ P.obj xtilde - P.obj xStar) := by
  intro P xStar xtilde eps0 hne heps0 hle
  have hobj : P.obj = quadCosSum ![1 / 2] ![0] := stdQuadProblem_obj 1
  have hhess0 : P.hess xStar 0 0 = 1 := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [xStar]
  have hnorm : P.localNorm xStar (xtilde - xStar) ^ 2 = (xtilde 0) ^ 2 := by
    have h1 := localNorm_fin1_of_hess00 (P := P) xStar (xtilde - xStar) (by norm_num) hhess0
    rw [h1, Real.sqrt_one, one_mul, sq_abs]
    simp [xStar]
  have hobj_x : P.obj xtilde - P.obj xStar = (1 / 2 : ℝ) * (xtilde 0) ^ 2 := by
    rw [hobj]
    simp [xStar, quadCosSum_def, quadCos1D_def]
  have hx0_ne : xtilde 0 ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    simpa [xStar] using h0
  have hx0_pos : 0 < (xtilde 0) ^ 2 := sq_pos_of_ne_zero hx0_ne
  rw [hnorm, hobj_x] at hle
  nlinarith

/-- Counterexample showing that a fixed constant `c₃` cannot absorb the missing logarithmic factor
between `ln(n / δ)²` and `ln(n / δ)³` in the local convergence rate: for every `c₃ : ℝ`, taking
`n = 2 ^ k` sufficiently large (`α = 1, κ = 1, b = 1, δ = 1 / 4`) satisfies all local-convergence
size hypotheses while `c₃ κ α² ln(n / δ)² / n` is strictly smaller than the actual
`6 e² · 1280 · 32² κ α² ln(n / (2 α² κ))² ln(n / (b δ)) / n` contraction factor. -/
theorem erratum8b_theorem5_log_sq_vs_cube (c3 : ℝ) :
    ∃ (n : ℕ) (_hne : NeZero n) (P : FiniteSumProblem (Fin 1) n),
      let xStar : EuclideanSpace ℝ (Fin 1) := 0
      let b : ℕ := 1
      let alpha : ℝ := 1
      let delta : ℝ := 1 / 4
      let c1 : ℝ := 400 * 1280 * 32 ^ 2
      IsMinOn P.obj Set.univ xStar ∧
        c1 * P.kappa * alpha ^ 2 *
          (Real.log (2 * c1 * P.kappa * alpha ^ 2 / delta)) ^ 7 < (n : ℝ) ∧
        (b : ℝ) < (n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) ∧
        c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 2 / (n : ℝ) <
          (6 * Real.exp 2 * 1280 * 32 ^ 2) * P.kappa * alpha ^ 2 *
            (Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) ^ 2 *
            Real.log ((n : ℝ) / ((b : ℝ) * delta)) / (n : ℝ) := by
  obtain ⟨k0, hk0⟩ := exists_nat_gt (max (80 : ℝ) (c3 + 1))
  let k : ℕ := k0 + 80
  let n : ℕ := 2 ^ k
  have hne : NeZero n := ⟨Nat.ne_of_gt (by positivity)⟩
  let P := stdQuadProblem n
  refine ⟨n, hne, P, ?_⟩
  intro xStar b alpha delta c1
  have hobj : P.obj = quadCosSum ![1 / 2] ![0] := stdQuadProblem_obj n
  have hmin : IsMinOn P.obj Set.univ xStar := by
    rw [hobj]
    exact isMinOn_quadCosSum_zero fun i ↦ by fin_cases i; norm_num
  have hκ : P.kappa = 1 := stdQuadProblem_kappa n
  have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half_err
  have hlog2_ub : Real.log 2 < 1 := log_two_lt_one_err
  have hk_ge80 : 80 ≤ k := Nat.le_add_left 80 k0
  have hk_gt_c3 : c3 + 1 < (k : ℝ) := by
    have h1 : c3 + 1 ≤ max (80 : ℝ) (c3 + 1) := le_max_right _ _
    have h2 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_right k0 80
    linarith
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ k := by dsimp [n]; push_cast; rfl
  have hn_ge_pow : (2 : ℝ) ^ 80 ≤ (n : ℝ) := by
    rw [hn_cast]
    exact pow_le_pow_right₀ (by norm_num) hk_ge80
  have hn_cond : c1 * P.kappa * alpha ^ 2 *
      (Real.log (2 * c1 * P.kappa * alpha ^ 2 / delta)) ^ 7 < (n : ℝ) := by
    have harg_lt : 2 * c1 * P.kappa * alpha ^ 2 / delta < (2 : ℝ) ^ 40 := by
      rw [hκ]; dsimp [c1, alpha, delta]; norm_num
    have harg_ge1 : (1 : ℝ) ≤ 2 * c1 * P.kappa * alpha ^ 2 / delta := by
      rw [hκ]; dsimp [c1, alpha, delta]; norm_num
    have hlog_lt : Real.log (2 * c1 * P.kappa * alpha ^ 2 / delta) < 30 := by
      rw [← Real.log_exp 30]
      exact Real.log_lt_log (by linarith) (harg_lt.trans exp_30_gt_two_pow_40_err)
    have hpow7 : (Real.log (2 * c1 * P.kappa * alpha ^ 2 / delta)) ^ 7 < (30 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ hlog_lt (Real.log_nonneg harg_ge1) (by norm_num)
    have hnum : c1 * P.kappa * alpha ^ 2 * (30 : ℝ) ^ 7 < (2 : ℝ) ^ 80 := by
      rw [hκ]; dsimp [c1, alpha]; norm_num
    have hc_pos : 0 < c1 * P.kappa * alpha ^ 2 := by rw [hκ]; dsimp [c1, alpha]; positivity
    have hmul := mul_lt_mul_of_pos_left hpow7 hc_pos
    exact (hmul.trans hnum).trans_le hn_ge_pow
  have hb_cond :
      (b : ℝ) < (n : ℝ) / (128 * alpha * Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) := by
    have heq : (n : ℝ) / (2 * alpha ^ 2 * P.kappa) = (2 : ℝ) ^ (k - 1) := by
      rw [hn_cast, hκ]; dsimp [alpha]
      have hk1 : 1 ≤ k := by omega
      calc
        (2 : ℝ) ^ k / (2 * 1 ^ 2 * 1) = (2 : ℝ) ^ ((k - 1) + 1) / 2 := by
          rw [Nat.sub_add_cancel hk1, show (2 : ℝ) * 1 ^ 2 * 1 = 2 by norm_num]
        _ = (2 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
    rw [heq, Real.log_pow]
    have hden_pos : 0 < 128 * alpha * (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ k - 1)
      dsimp [alpha]; positivity
    rw [lt_div_iff₀ hden_pos]
    have hlog_lt_k : ((k - 1 : ℕ) : ℝ) * Real.log 2 < (k : ℝ) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      nlinarith only [hk1, hpos, hlog2_lb, hlog2_ub]
    have hpow_gt : 128 * (k : ℝ) < (2 : ℝ) ^ k := by
      have hind : ∀ m : ℕ, 80 ≤ m → 128 * (m : ℝ) < (2 : ℝ) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [Nat.cast_add, Nat.cast_one, pow_succ]
          linarith [show (128 : ℝ) < 128 * (m : ℝ) by
            have : (80 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith]
      exact hind k hk_ge80
    dsimp [b, alpha]
    rw [Nat.cast_one, one_mul, mul_one]
    linarith only [hn_cast, hlog_lt_k, hpow_gt]
  have hrate : c3 * P.kappa * alpha ^ 2 * (Real.log ((n : ℝ) / delta)) ^ 2 / (n : ℝ) <
      (6 * Real.exp 2 * 1280 * 32 ^ 2) * P.kappa * alpha ^ 2 *
        (Real.log ((n : ℝ) / (2 * alpha ^ 2 * P.kappa))) ^ 2 *
        Real.log ((n : ℝ) / ((b : ℝ) * delta)) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    refine div_lt_div_of_pos_right ?_ hn_pos
    rw [hκ]; dsimp [alpha, b, delta]
    simp only [one_pow, mul_one, Nat.cast_one, one_mul]
    have harg1 : (n : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (k + 2) := by
      rw [hn_cast, div_div_eq_mul_div, div_one, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
    have harg2 : (n : ℝ) / 2 = (2 : ℝ) ^ (k - 1) := by
      rw [hn_cast]
      have hk1 : 1 ≤ k := by omega
      calc
        (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ ((k - 1) + 1) / 2 := by rw [Nat.sub_add_cancel hk1]
        _ = (2 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
    rw [harg1, Real.log_pow, harg2, Real.log_pow]
    have hk_real : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge80
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_ofNat, hk1_eq]
    have hl_ub : ((k : ℝ) + 2) * Real.log 2 ≤ (k : ℝ) + 2 := by
      nlinarith only [hk_real, hlog2_ub]
    have hl_lb : ((k : ℝ) + 2) * (1 / 2 : ℝ) ≤ ((k : ℝ) + 2) * Real.log 2 := by
      nlinarith only [hk_real, hlog2_lb]
    have hm_lb : ((k : ℝ) - 1) * (1 / 2 : ℝ) ≤ ((k : ℝ) - 1) * Real.log 2 := by
      nlinarith only [hk_real, hlog2_lb]
    have hl_sq_ub : (((k : ℝ) + 2) * Real.log 2) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hl_ub 2
    have hm_sq_lb : (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 ≤ (((k : ℝ) - 1) * Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hk_real]) hm_lb 2
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    set C : ℝ := 6 * Real.exp 2 * 1280 * 32 ^ 2
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hc3_lt : c3 * (((k : ℝ) + 2) * Real.log 2) ^ 2 ≤ max c3 0 * ((k : ℝ) + 2) ^ 2 := by
      by_cases hc3 : 0 ≤ c3
      · rw [max_eq_left hc3]
        exact mul_le_mul_of_nonneg_left hl_sq_ub hc3
      · have hc3_neg : c3 < 0 := lt_of_not_ge hc3
        rw [max_eq_right hc3_neg.le, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hc3_neg.le (sq_nonneg _)
    have hmax_lt : max c3 0 * ((k : ℝ) + 2) ^ 2 <
        C * (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 * (((k : ℝ) + 2) * (1 / 2 : ℝ)) := by
      have hk_gt_max : max c3 0 < (k : ℝ) :=
        max_lt (by linarith only [hk_gt_c3]) (by linarith only [hk_real])
      have hquad : (1 / 32 : ℝ) * ((k : ℝ) + 2) ^ 2 * (k : ℝ) ≤
          (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 * (((k : ℝ) + 2) * (1 / 2 : ℝ)) := by
        have h1 : ((k : ℝ) + 2) / 4 ≤ ((k : ℝ) - 1) * (1 / 2 : ℝ) := by linarith only [hk_real]
        have h2 : (((k : ℝ) + 2) / 4) ^ 2 ≤ (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hk_real]) h1 2
        have h3 : (k : ℝ) / 2 ≤ ((k : ℝ) + 2) * (1 / 2 : ℝ) := by linarith only
        have h4 := mul_le_mul h2 h3 (by linarith only [hk_real]) (by positivity)
        linarith only [h4]
      have hcoeff : 1 ≤ C * (1 / 32 : ℝ) := by dsimp [C]; linarith only [he2]
      have hmul1 : max c3 0 * ((k : ℝ) + 2) ^ 2 < (k : ℝ) * ((k : ℝ) + 2) ^ 2 :=
        mul_lt_mul_of_pos_right hk_gt_max (by positivity)
      have hmul2 : (k : ℝ) * ((k : ℝ) + 2) ^ 2 ≤
          (C * (1 / 32 : ℝ)) * ((k : ℝ) + 2) ^ 2 * (k : ℝ) := by
        have hnn : 0 ≤ ((k : ℝ) + 2) ^ 2 * (k : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
        linarith only [hmul]
      have hmul3 : (C * (1 / 32 : ℝ)) * ((k : ℝ) + 2) ^ 2 * (k : ℝ) ≤
          C * (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 * (((k : ℝ) + 2) * (1 / 2 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hquad hC_nn
        linarith only [hmul]
      linarith only [hmul1, hmul2, hmul3]
    have hrhs_le : C * (((k : ℝ) - 1) * (1 / 2 : ℝ)) ^ 2 * (((k : ℝ) + 2) * (1 / 2 : ℝ)) ≤
        C * (((k : ℝ) - 1) * Real.log 2) ^ 2 * (((k : ℝ) + 2) * Real.log 2) := by
      have hprod := mul_le_mul hm_sq_lb hl_lb (by linarith only [hk_real]) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod hC_nn
      linarith only [hmul]
    linarith only [hc3_lt, hmax_lt, hrhs_le]
  exact ⟨hmin, hn_cond, hb_cond, hrate⟩

end Erratum8

section Erratum9

/-- Counterexample showing that the unguarded global step size
`η = min{2 / (κ √α), b / (8 κ³ α^{3/2})}` fails strict contraction when `b ≥ 16 κ² α`: taking
`n = 16, b = 16, κ = α = 1` gives `η = 2`, so one SVRN step maps `xtilde ↦ -xtilde`
deterministically and preserves the objective gap with zero strict contraction `ρ' < 1`. -/
theorem erratum9_theorem6_eta_two_noncontraction :
    let n : ℕ := 16
    let _hne : NeZero n := ⟨by norm_num [n]⟩
    let P := stdQuadProblem n
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let xtilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let b : ℕ := 16
    let alpha : ℝ := 1
    let Hhat : Matrix (Fin 1) (Fin 1) ℝ := P.hess xtilde
    let eta : ℝ := min (2 / (P.kappa * Real.sqrt alpha))
      ((b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2)))
    IsMinOn P.obj Set.univ xStar ∧
      xtilde ≠ xStar ∧
      IsHessianApprox P alpha xtilde Hhat ∧
      eta = 2 ∧
      ¬ ∃ rho' < 1,
        ∫ ω : EpochSample n b (n / b),
            (P.obj (innerIterate P Hhat eta xtilde ω (n / b)) - P.obj xStar)
              ∂(epochMeasure n b (n / b)) <
          rho' * (P.obj xtilde - P.obj xStar) := by
  intro n _hne P xStar xtilde b alpha Hhat eta
  have hobj : P.obj = quadCosSum ![1 / 2] ![0] := stdQuadProblem_obj n
  have hmin : IsMinOn P.obj Set.univ xStar := by
    rw [hobj]
    exact isMinOn_quadCosSum_zero fun i ↦ by fin_cases i; norm_num
  have hne : xtilde ≠ xStar := by
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    simp [xtilde, xStar] at h0
  have hH : IsHessianApprox P alpha xtilde Hhat := by
    refine ⟨le_rfl, P.isSymm_hess xtilde, ?_, ?_⟩ <;> simp [alpha, Hhat]
  have hκ : P.kappa = 1 := stdQuadProblem_kappa n
  have heta : eta = 2 := by
    dsimp [eta, alpha, b]
    rw [hκ]
    norm_num
  have hhess_xtilde : P.hess xtilde 0 0 = 1 := by
    rw [FiniteSumProblem.hess_def, hobj, hessianMat_quadCosSum_fin1_zero_zero]
    simp [xtilde]
  have hHhat_eq1 : Hhat = 1 := smul_one_eq_of_entry00 hhess_xtilde |>.trans (one_smul _ _)
  have hgrad_xtilde : P.grad xtilde = xtilde := by
    rw [FiniteSumProblem.grad_def, hobj, gradient_quadCosSum]
    ext i; fin_cases i
    simp [gradQuadCosSum_apply, xtilde]
  have hn_div_b : n / b = 1 := by dsimp [n, b]
  have hstep : ∀ (t : ℕ), t = 1 → ∀ ω : EpochSample n b t,
      innerIterate P Hhat eta xtilde ω t = -xtilde := by
    rintro t rfl ω
    rw [innerIterate_succ_of_lt _ _ _ _ _ zero_lt_one, innerIterate_zero,
      svrnStep_def, svrgGrad_self, hgrad_xtilde, hHhat_eq1, inv_one, Matrix.one_mulVec,
      WithLp.toLp_ofLp, heta]
    module
  have hval : ∀ ω : EpochSample n b (n / b),
      P.obj (innerIterate P Hhat eta xtilde ω (n / b)) - P.obj xStar =
        P.obj xtilde - P.obj xStar := fun ω ↦ by
    rw [hstep (n / b) hn_div_b ω, hobj]
    simp [quadCosSum_def, quadCos1D_def, xtilde, xStar]
  have hint_eq :
      ∫ ω : EpochSample n b (n / b),
          (P.obj (innerIterate P Hhat eta xtilde ω (n / b)) - P.obj xStar)
            ∂(epochMeasure n b (n / b)) =
        P.obj xtilde - P.obj xStar := by
    simp_rw [hval]
    rw [integral_const, probReal_univ, one_smul]
  have hgap : P.obj xtilde - P.obj xStar = 1 / 2 := by
    rw [hobj]
    simp [quadCosSum_def, quadCos1D_def, xtilde, xStar]
  refine ⟨hmin, hne, hH, heta, ?_⟩
  rintro ⟨rho', hrho_lt, hlt⟩
  rw [hint_eq, hgap] at hlt
  linarith

end Erratum9

end Papers.arxiv_2404_14758
