module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaPrimalDrift
public import Papers.arxiv_2410_18774.RandomGraph

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Consensus-Error Drift Contraction and $K_2$ Counterexample for `FSPDA-SA`

This module formalizes the mean-zero primal noise decomposition, the concrete Bernoulli $K_2$
counterexample showing that the unadjusted preliminary step-size bound carries an extraneous
$\rho_{\max}$ factor when $\rho_{\max} < 1$, and the sharp consensus-error contraction recursion
for `FSPDA-SA` (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean
axioms.

## Main declarations

- **Primal step decomposition and random-graph noise bounds**:
  `fspdaSa_x_next_decomp`, `norm_toEuclideanLin_transpose_randIncidence_le`,
  `fspdaSa_es_integrable_and_variance_le`.
- **$K_2$ Bernoulli counterexample and sharp consensus contraction**:
  `fspdaSa_consensus_literal_counterexample`, `integrable_fspdaSa_consensus_next`,
  `fspdaSa_consensus`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix C:
- Consensus Error Lemma (`\label{lemma:consensus}`, lines 1311–1320 and 1430–1528):
  `fspdaSa_consensus_literal_counterexample`, `fspdaSa_consensus`.

## Formalization Notes

- In Appendix C (`\label{eq:stepsizecond-consensus}`, line 1312, and `\label{eq:e_s_bound}`, line
  1491), the random-graph variance term includes an extra $\rho_{\max}$ factor
  ($\gamma^2 \sigma_A^2 \rho_{\max}$ and $\gamma \le \frac{\rho_{\min}}{2 \sigma_A^2 \rho_{\max}}$)
  retained from an earlier formulation of `\label{assm:graph_var}`. On $K_2$ with Bernoulli edge
  activation $p = 1/8$ ($\rho_{\min} = \rho_{\max} = 1/4$, $\sigma_A = \sqrt{7}/4$), setting
  $\gamma = 8/7 = \frac{\rho_{\min}}{2 \sigma_A^2 \rho_{\max}}$ satisfies all standing assumptions
  and `\label{eq:stepsizecond-consensus}`, yet strictly violates `\label{lemma:consensus}`
  (`fspdaSa_consensus_literal_counterexample`). Replacing $2 \sigma_A^2 \rho_{\max}$ by
  $2 \sigma_A^2$ ($2 \sigma_A^2 \gamma \le \rho_{\min}$) yields `fspdaSa_consensus`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. $K_2$ Bernoulli Counterexample to the Unadjusted Consensus Step-Size Bound -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

private theorem norm_add_three_sq_le {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * inner ℝ a b + 2 * inner ℝ a c + 2 * inner ℝ b c := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]; ring
  linarith [h1, norm_sub_sq_real a b, norm_sub_sq_real a c, norm_sub_sq_real b c,
    sq_nonneg ‖a - b‖, sq_nonneg ‖a - c‖, sq_nonneg ‖b - c‖]

private def vec1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ c

@[simp] private theorem vec1_apply (c : ℝ) (k : Fin 1) : vec1 c k = c := rfl

private def pairVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  ofAgentBlocks ![vec1 a, vec1 b]

private theorem pairVec_apply_zero (a b : ℝ) : pairVec a b (0, 0) = a := rfl
private theorem pairVec_apply_one (a b : ℝ) : pairVec a b (1, 0) = b := rfl

private theorem single_zero_eq_vec1 (c : ℝ) :
    EuclideanSpace.single (0 : Fin 1) c = vec1 c := by
  ext k; fin_cases k; simp [vec1]

private theorem weightedNormSq_consensusMat_pairVec (a b : ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (pairVec a b) =
      (a - (a + b) / 2) ^ 2 + (b - (a + b) / 2) ^ 2 := by
  rw [weightedNormSq_consensusMat_eq_sum (by decide), Fin.sum_univ_two]
  have havg : netAvg (pairVec a b) = vec1 ((a + b) / 2) := by
    ext k; fin_cases k
    simp only [netAvg_apply, Fin.sum_univ_two, pairVec, ofAgentBlocks_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, vec1_apply]; ring
  have hnorm : ∀ c : ℝ, ‖vec1 c‖ ^ 2 = c ^ 2 := fun c ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, vec1_apply, Real.norm_eq_abs, sq_abs]
  have hsub : ∀ u v : ℝ, vec1 u - vec1 v = vec1 (u - v) := fun u v ↦ by ext; rfl
  rw [havg]
  simp only [pairVec, agentBlock_ofAgentBlocks, Matrix.cons_val_zero, Matrix.cons_val_one,
    hsub, hnorm]

private theorem toEuclideanLin_lap_top_k2_pairVec (a b : ℝ) :
    ((graphIncidence (completeOrientation 2) 1)ᵀ *
      graphIncidence (completeOrientation 2) 1).toEuclideanLin (pairVec a b) =
      pairVec (a - b) (b - a) := by
  rw [graphIncidence_transpose_mul_self (isOrientationOf_completeOrientation 2),
    lapMatrix_top_eq_smul_centeringProj 2]
  have hsmul : (((2 : ℕ) : ℝ) • Matrix.centeringProj (Fin 2)) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((2 : ℕ) : ℝ) • consensusMat 2 1 := by
    rw [consensusMat_def, Matrix.smul_kronecker]
  rw [hsmul, map_smul, LinearMap.smul_apply, toEuclideanLin_consensusMat_of_pos (by decide)]
  ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
    simp [pairVec_apply_zero, pairVec_apply_one, netAvg_apply, Fin.sum_univ_two] <;> ring

/-- Counterexample on the Bernoulli complete graph $K_2$ ($n = 2, d = 1$, $p = 1/8$,
$\rho_{\min} = \rho_{\max} = 1/4$, $\bar{\rho}_{\min} = \bar{\rho}_{\max} = 2$,
$\sigma_A = \sqrt{7}/4$, zero objectives with $L = 1, \sigma = 0$) showing that all standing
optimization, spectral-gap, and noise-variance assumptions together with the unadjusted step-size
inequality $\gamma \le \min\{\rho_{\min}/\rho_{\max}^2, \rho_{\min}/(2\sigma_A^2 \rho_{\max})\}$
hold at $\gamma = 8/7$, $\alpha = 1/1000$, $\eta = 1/2$, yet the literal consensus-error drift
bound fails strictly at $\mathbf{x} = (1, -1), \bm{\lambda} = \mathbf{0}$. -/
theorem fspdaSa_consensus_literal_counterexample :
    let D := completeOrientation 2
    let A := graphIncidence D 1
    let p : ℝ≥0 := 1 / 8
    let hp1 : p ≤ 1 := by exact_mod_cast (by norm_num : (1 / 8 : ℝ) ≤ 1)
    let P_a : Measure Bool := bernoulliBoolMeasure p hp1
    let P_i : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let stocGrad : Fin 2 → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ 0
    let σ : Fin 2 → ℝ := fun _ ↦ 0
    let L : ℝ := 1
    let ρ_min : ℝ := 1 / 4
    let ρ_max : ℝ := 1 / 4
    let bar_ρ_min : ℝ := 2
    let bar_ρ_max : ℝ := 2
    let σ_A : ℝ := Real.sqrt 7 / 4
    let γ : ℝ := 8 / 7
    let α : ℝ := 1 / 1000
    let η : ℝ := 1 / 2
    let R := expectedMask P_a uniformBoolMask
    let K := consensusMat 2 1
    let x : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      ofAgentBlocks ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]
    let lam : EuclideanSpace ℝ ((Fin 2 × Fin 2) × Fin 1) := 0
    let v := dualTrackVec α η gradf A x lam
    IsSmoothLowerBounded L 0 f gradf ∧
      HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R ∧
      HasBoundedGradVar P_i gradf stocGrad σ ∧
      HasBoundedGraphVar P_a uniformBoolMask A σ_A ∧
      0 < γ ∧ γ ≤ min (ρ_min / ρ_max ^ 2) (ρ_min / (2 * σ_A ^ 2 * ρ_max)) ∧
      0 < α ∧ α ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      (1 - (γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        2 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v -
        2 * η * (K - γ • (Aᵀ * R * A)).weightedInner x v +
        α ^ 2 * (2 : ℝ) * avgVar σ <
      ∫ ω : (Fin 2 → Unit) × Bool,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
          (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1)
            (uniformBoolMask ω.2))
        ∂((Measure.pi P_i).prod P_a) := by
  dsimp only
  let p : ℝ≥0 := 1 / 8
  have hp_coe : (p : ℝ) = 1 / 8 := by push_cast [p]; norm_num
  have hp0 : 0 < p := NNReal.coe_pos.mp (by rw [hp_coe]; norm_num)
  have hp1 : p ≤ 1 := NNReal.coe_le_coe.mp (by rw [hp_coe]; push_cast; norm_num)
  have hsq7 : (Real.sqrt 7 / 4) ^ 2 = (7 / 16 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨hspec0, hvarA0⟩ := hasSpectralGap_and_hasBoundedGraphVar_top_bernoulliBoolMeasure
    (n := 2) (d := 1) (by decide) (completeOrientation 2)
    (isOrientationOf_completeOrientation 2) hp0 hp1
  rw [hp_coe, show (1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 4 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num] at hspec0
  have hsig_eq : Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * ((2 : ℕ) : ℝ) = Real.sqrt 7 / 4 := by
    rw [hp_coe, show (1 / 8 : ℝ) * (1 - 1 / 8) = 7 / 8 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; push_cast; ring
  rw [hsig_eq] at hvarA0
  have hsmooth : IsSmoothLowerBounded 1 0
      (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : ℝ))
      (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨fun _ ↦ ⟨zero_le_one, fun z ↦ ?_, fun _ _ ↦ by simp⟩, fun _ _ ↦ le_rfl⟩
    simpa [zero_mul] using
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt z)
        |>.const_mul (0 : ℝ)
  have hvarG : HasBoundedGradVar (fun _ : Fin 2 ↦ Measure.dirac ())
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 0) :=
    ⟨fun _ ↦ measurable_const, fun _ _ ↦ integrable_const 0, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
  have hγ_cond : (8 / 7 : ℝ) ≤
      min ((1 / 4 : ℝ) / (1 / 4) ^ 2) ((1 / 4) / (2 * (Real.sqrt 7 / 4) ^ 2 * (1 / 4))) := by
    rw [hsq7]; norm_num
  refine ⟨hsmooth, hspec0, hvarG, hvarA0, by norm_num, hγ_cond,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let A := graphIncidence (completeOrientation 2) 1
  have hx_eq : (ofAgentBlocks
      ![EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)]) = pairVec 1 (-1) := by
    rw [single_zero_eq_vec1, single_zero_eq_vec1]; rfl
  rw [hx_eq]
  have hv0 : dualTrackVec (1 / 1000) (1 / 2)
      (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      A (pairVec 1 (-1)) 0 = 0 := by
    rw [dualTrackVec_def, map_zero, zero_add]
    have hsg0 : stackedGrad
        (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (oneTensor 2 (netAvg (pairVec 1 (-1)))) = 0 := by
      ext ⟨i, k⟩; simp [stackedGrad_def]
    rw [hsg0, smul_zero]
  have havgVar0 : avgVar (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by simp [avgVar_def]
  have hK_x :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq (pairVec 1 (-1)) = 2 := by
    rw [weightedNormSq_consensusMat_pairVec]; norm_num
  rw [hv0, havgVar0, hK_x, ContinuousLinearMap.weightedNormSq_zero, Matrix.weightedInner_zero_right]
  have hstoc0 : ∀ u : Fin 2 → Unit,
      stackedStocGrad
        (fun (_ : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦
          (0 : EuclideanSpace ℝ (Fin 1))) (pairVec 1 (-1)) u = 0 := fun u ↦ by
    ext ⟨i, k⟩; simp [stackedStocGrad_def]
  let g_b : Bool → ℝ := fun b ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq
      (fspdaSaPrimalStep (1 / 1000) (1 / 2) (8 / 7) A (pairVec 1 (-1)) 0 0
        (uniformBoolMask b))
  have hint_prod : (fun ω : (Fin 2 → Unit) × Bool ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat 2 1)).weightedNormSq
        (fspdaSaPrimalStep (1 / 1000) (1 / 2) (8 / 7) A (pairVec 1 (-1)) 0
          (stackedStocGrad (fun _ _ _ ↦ 0) (pairVec 1 (-1)) ω.1) (uniformBoolMask ω.2))) =
      fun ω ↦ (fun _ : Fin 2 → Unit ↦ (1 : ℝ)) ω.1 * g_b ω.2 := by
    ext ω; simp [g_b, hstoc0]
  rw [hint_prod, integral_prod_mul (fun _ : Fin 2 → Unit ↦ (1 : ℝ)) g_b,
    integral_const, probReal_univ, one_smul, one_mul,
    integral_bernoulliBoolMeasure p hp1 g_b, hp_coe]
  have hg_true : g_b true = 162 / 49 := by
    dsimp only [g_b]
    have hrand_t : randIncidence A (uniformBoolMask true) = A := by
      ext q r; simp
    rw [fspdaSaPrimalStep_def, smul_zero, sub_zero, map_zero, smul_zero, sub_zero,
      hrand_t, toEuclideanLin_lap_top_k2_pairVec]
    have hstep_t : pairVec 1 (-1) - (8 / 7 : ℝ) • pairVec (1 - -1) (-1 - 1) =
        pairVec (-9 / 7) (9 / 7) := by
      ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;>
        simp [pairVec_apply_zero, pairVec_apply_one] <;> norm_num
    rw [hstep_t, weightedNormSq_consensusMat_pairVec]; norm_num
  have hg_false : g_b false = 2 := by
    dsimp only [g_b]
    have hrand_f : randIncidence A (uniformBoolMask false) = 0 := by
      ext q r; simp
    rw [fspdaSaPrimalStep_def, smul_zero, sub_zero, map_zero, smul_zero, sub_zero,
      hrand_f, Matrix.mul_zero, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, hK_x]
  rw [hg_true, hg_false]
  norm_num

/-! ### 2. Primal Step Decomposition and Sharp Consensus-Error Contraction -/

/-- Exact decomposition of the `FSPDA-SA` primal step into expected gossip contraction
$(\mathbf{I} - \gamma \mathbf{A}^\top \mathbf{R}\mathbf{A})\mathbf{x}$, dual tracking drift
$-\eta \mathbf{v}$, consensus-gradient discrepancy $\mathbf{e}_g$, and zero-mean noise
$\mathbf{e}_s$. -/
theorem fspdaSa_x_next_decomp {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (α : ℝ) {η : ℝ} (hη : η ≠ 0) (γ : ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (g : EuclideanSpace ℝ (Fin n × Fin d)) (ξ_a : E × Fin d → ℝ) :
    let v := dualTrackVec α η gradf A x lam
    let e_s := α • (stackedGrad gradf x - g) +
      γ • (Aᵀ * R * A - Aᵀ * randIncidence A ξ_a).toEuclideanLin x
    let e_g := α • (stackedGrad gradf (oneTensor n (netAvg x)) - stackedGrad gradf x)
    fspdaSaPrimalStep α η γ A x lam g ξ_a =
      ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x - (η • v - e_g)) + e_s := by
  intro v e_s e_g
  have hv_smul :
      η • v = η • Aᵀ.toEuclideanLin lam + α • stackedGrad gradf (oneTensor n (netAvg x)) := by
    dsimp only [v]; rw [dualTrackVec_def, smul_add, smul_smul, mul_div_cancel₀ _ hη]
  dsimp only [e_s, e_g]
  rw [fspdaSaPrimalStep_def, hv_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin = LinearMap.id from
      Matrix.toLpLin_one 2,
    LinearMap.id_apply, map_sub, LinearMap.sub_apply, smul_sub, smul_sub, smul_sub]
  abel

/-- Pointwise operator-norm bound on `(Aᵀ * randIncidence A ξ_a).toEuclideanLin x` for any binary
mask `ξ_a`. -/
theorem norm_toEuclideanLin_transpose_randIncidence_le {E : Type*} [Fintype E] [DecidableEq E]
    {n d : ℕ} (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    {ξ_a : E × Fin d → ℝ} (hbin : IsBinaryMask ξ_a)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖(Aᵀ * randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 ≤
      ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
  calc ‖(Aᵀ * randIncidence A ξ_a).toEuclideanLin x‖ ^ 2
      = ‖Aᵀ.toEuclideanLin.toContinuousLinearMap
          ((maskDiag ξ_a).toEuclideanLin (A.toEuclideanLin x))‖ ^ 2 := by
        rw [toEuclideanLin_mul, randIncidence_def, toEuclideanLin_mul]; rfl
    _ ≤ (‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(maskDiag ξ_a).toEuclideanLin (A.toEuclideanLin x)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (Aᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm _) 2
    _ = ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
          ‖(maskDiag ξ_a).toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 :=
        mul_pow _ _ 2
    _ ≤ ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hbin.norm_toEuclideanLin_maskDiag_sq_le _) (sq_nonneg _)

/-- Zero-mean and $\mathbf{K}$-weighted second-moment properties of the combined stochastic
gradient and random-Laplacian perturbation $\mathbf{e}_s$ over `(Measure.pi P_i).prod P_a`. -/
theorem fspdaSa_es_integrable_and_variance_le {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ} {σ_A : ℝ}
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    (α γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let e_s : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) := fun ω ↦
      α • (stackedGrad gradf x - stackedStocGrad stocGrad x ω.1) +
        γ • (Aᵀ * R * A - Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x
    Integrable e_s ((Measure.pi P_i).prod P_a) ∧
      (∫ ω, e_s ω ∂((Measure.pi P_i).prod P_a) = 0) ∧
      Integrable (fun ω ↦ ‖e_s ω‖ ^ 2) ((Measure.pi P_i).prod P_a) ∧
      Integrable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω))
        ((Measure.pi P_i).prod P_a) ∧
      (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω)
          ∂((Measure.pi P_i).prod P_a) ≤
        α ^ 2 * (n : ℝ) * avgVar σ +
          γ ^ 2 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) := by
  intro R K e_s
  let u_f : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ α • (stackedGrad gradf x - stackedStocGrad stocGrad x ζ)
  let u_a : Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω_a ↦ γ • (Aᵀ * R * A - Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x
  have huf_int : Integrable u_f (Measure.pi P_i) :=
    ((integrable_const _).sub (hvar.integrable_stackedStocGrad x)).smul α
  have hua_int : Integrable u_a P_a := by
    have heq : u_a = fun ω_a ↦
        γ • ((Aᵀ * R * A).toEuclideanLin x -
          (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x) := by
      ext ω_a; dsimp only [u_a]; rw [map_sub, LinearMap.sub_apply]
    rw [heq]
    exact ((integrable_const _).sub
      (hvarA.1.integrable_toEuclideanLin_transpose_randIncidence P_a A x)).smul γ
  have huf_zero : ∫ ζ, u_f ζ ∂(Measure.pi P_i) = 0 := by
    dsimp only [u_f]
    have hsub : (fun ζ ↦ stackedGrad gradf x - stackedStocGrad stocGrad x ζ) =
        fun ζ ↦ -(stackedStocGrad stocGrad x ζ - stackedGrad gradf x) := by
      ext ζ; simp
    rw [integral_smul, hsub, integral_neg, hvar.integral_stackedStocGrad_sub_eq_zero x,
      neg_zero, smul_zero]
  have hua_zero : ∫ ω_a, u_a ω_a ∂P_a = 0 := by
    have heq : u_a = fun ω_a ↦
        γ • ((Aᵀ * R * A).toEuclideanLin x -
          (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x) := by
      ext ω_a; dsimp only [u_a]; rw [map_sub, LinearMap.sub_apply]
    rw [heq, integral_smul, integral_sub (integrable_const _)
      (hvarA.1.integrable_toEuclideanLin_transpose_randIncidence P_a A x),
      integral_const, probReal_univ, one_smul,
      hvarA.integral_toEuclideanLin_transpose_randIncidence x, sub_self, smul_zero]
  have hes_int : Integrable e_s ((Measure.pi P_i).prod P_a) :=
    (huf_int.comp_fst P_a).add (hua_int.comp_snd (Measure.pi P_i))
  have hes_zero : ∫ ω, e_s ω ∂((Measure.pi P_i).prod P_a) = 0 := by
    change ∫ ω, u_f ω.1 + u_a ω.2 ∂((Measure.pi P_i).prod P_a) = 0
    rw [integral_add (huf_int.comp_fst P_a) (hua_int.comp_snd (Measure.pi P_i))]
    have h1 : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, u_f ω.1 ∂((Measure.pi P_i).prod P_a) = 0 := by
      rw [integral_prod _ (huf_int.comp_fst P_a)]
      simp [huf_zero]
    have h2 : ∫ ω : (∀ i, Ξ_i i) × Ξ_a, u_a ω.2 ∂((Measure.pi P_i).prod P_a) = 0 := by
      rw [integral_prod_symm _ (hua_int.comp_snd (Measure.pi P_i))]
      simp [hua_zero]
    rw [h1, h2, add_zero]
  have huf_sq_int : Integrable (fun ζ ↦ ‖u_f ζ‖ ^ 2) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ ‖u_f ζ‖ ^ 2) = fun ζ ↦
        α ^ 2 * ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 := by
      ext ζ; dsimp only [u_f]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
    rw [heq]
    exact (hvar.integrable_norm_stackedStocGrad_sub_sq x).const_mul _
  have hua_sq_int : Integrable (fun ω_a ↦ ‖u_a ω_a‖ ^ 2) P_a := by
    refine (integrable_const
      (γ ^ 2 * (2 * ‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 +
        2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hua_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω_a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [u_a]
    rw [map_sub, LinearMap.sub_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
    have hsub := norm_add_sq_le_two ((Aᵀ * R * A).toEuclideanLin x)
      (-(Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x)
    rw [← sub_eq_add_neg, norm_neg] at hsub
    linarith [norm_toEuclideanLin_transpose_randIncidence_le A (hvarA.1.2 ω_a) x]
  have hes_sq_int : Integrable (fun ω ↦ ‖e_s ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    refine (((huf_sq_int.comp_fst P_a).const_mul 2).add
      ((hua_sq_int.comp_snd (Measure.pi P_i)).const_mul 2)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hes_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_add_sq_le_two (u_f ω.1) (u_a ω.2)
  have hK_es_int : Integrable
      (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω))
      ((Measure.pi P_i).prod P_a) := by
    refine hes_sq_int.mono'
      ((((continuous_pow 2).comp continuous_norm).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).continuous).comp_aestronglyMeasurable
        hes_int.aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun ω ↦ norm_sq_toEuclideanLin_consensusMat n d (e_s ω)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)]
    exact weightedNormSq_consensusMat_le_norm_sq n d (e_s ω)
  refine ⟨hes_int, hes_zero, hes_sq_int, hK_es_int, ?_⟩
  have hK_uf_int : Integrable
      (fun ζ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ)) (Measure.pi P_i) := by
    refine huf_sq_int.mono'
      ((((continuous_pow 2).comp continuous_norm).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).continuous).comp_aestronglyMeasurable
        huf_int.aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun ζ ↦ norm_sq_toEuclideanLin_consensusMat n d (u_f ζ)))
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)]
    exact weightedNormSq_consensusMat_le_norm_sq n d (u_f ζ)
  have hK_ua_int : Integrable
      (fun ω_a ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_a ω_a)) P_a := by
    refine hua_sq_int.mono'
      ((((continuous_pow 2).comp continuous_norm).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).continuous).comp_aestronglyMeasurable
        hua_int.aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun ω_a ↦
          norm_sq_toEuclideanLin_consensusMat n d (u_a ω_a)))
      (Filter.Eventually.of_forall fun ω_a ↦ ?_)
    rw [Real.norm_of_nonneg
      (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)]
    exact weightedNormSq_consensusMat_le_norm_sq n d (u_a ω_a)
  have hexp_K : ∀ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω) =
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ω.1) +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_a ω.2)) +
          2 * inner ℝ (u_f ω.1) (K.toEuclideanLin (u_a ω.2)) := fun ω ↦ by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ω.1 + u_a ω.2) = _
    rw [matWeightedNormSq_add (isSymm_consensusMat n d), Matrix.weightedInner_def]; ring
  have hcross_int : Integrable
      (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ 2 * inner ℝ (u_f ω.1) (K.toEuclideanLin (u_a ω.2)))
      ((Measure.pi P_i).prod P_a) := by
    have hK_ua : Integrable (fun ω_a ↦ K.toEuclideanLin (u_a ω_a)) P_a :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).integrable_comp hua_int
    have hK_ua_sq : Integrable (fun ω_a ↦ ‖K.toEuclideanLin (u_a ω_a)‖ ^ 2) P_a :=
      hK_ua_int.congr (Filter.Eventually.of_forall fun ω_a ↦
        (norm_sq_toEuclideanLin_consensusMat n d (u_a ω_a)).symm)
    have haesm : AEStronglyMeasurable
        (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦ 2 * inner ℝ (u_f ω.1) (K.toEuclideanLin (u_a ω.2)))
        ((Measure.pi P_i).prod P_a) :=
      (continuous_const.mul continuous_inner).comp_aestronglyMeasurable
        (huf_int.aestronglyMeasurable.comp_fst.prodMk hK_ua.aestronglyMeasurable.comp_snd)
    refine ((huf_sq_int.comp_fst P_a).add (hK_ua_sq.comp_snd (Measure.pi P_i))).mono' haesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hcs := abs_real_inner_le_norm (u_f ω.1) (K.toEuclideanLin (u_a ω.2))
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖u_f ω.1‖ - ‖K.toEuclideanLin (u_a ω.2)‖)]
  have hcross_zero : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      2 * inner ℝ (u_f ω.1) (K.toEuclideanLin (u_a ω.2)) ∂((Measure.pi P_i).prod P_a) = 0 := by
    rw [integral_prod _ hcross_int]
    have hinner0 : ∀ ζ : ∀ i, Ξ_i i,
        ∫ ω_a : Ξ_a, 2 * inner ℝ (u_f ζ) (K.toEuclideanLin (u_a ω_a)) ∂P_a = 0 := fun ζ ↦ by
      have hK_ua : Integrable (fun ω_a ↦ K.toEuclideanLin (u_a ω_a)) P_a :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).integrable_comp hua_int
      have hK0 : ∫ ω_a, K.toEuclideanLin (u_a ω_a) ∂P_a = 0 := by
        rw [integral_toEuclideanLin P_a K hua_int, hua_zero, map_zero]
      rw [integral_const_mul]
      have hc := (innerSL ℝ (u_f ζ)).integral_comp_comm hK_ua
      simp only [innerSL_apply_apply, hK0, map_zero] at hc
      rw [hc, mul_zero]
    simp [hinner0]
  have hpart1 : Integrable
      (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ω.1) +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_a ω.2))
      ((Measure.pi P_i).prod P_a) :=
    (hK_uf_int.comp_fst P_a).add (hK_ua_int.comp_snd (Measure.pi P_i))
  simp_rw [hexp_K]
  rw [integral_add hpart1 hcross_int, hcross_zero, add_zero,
    integral_add (hK_uf_int.comp_fst P_a) (hK_ua_int.comp_snd (Measure.pi P_i))]
  have h1 : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ω.1)
      ∂((Measure.pi P_i).prod P_a) ≤ α ^ 2 * (n : ℝ) * avgVar σ := by
    rw [integral_prod _ (hK_uf_int.comp_fst P_a)]
    simp only [integral_const, probReal_univ, one_smul]
    calc ∫ ζ, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_f ζ) ∂(Measure.pi P_i)
        ≤ ∫ ζ, ‖u_f ζ‖ ^ 2 ∂(Measure.pi P_i) :=
          integral_mono hK_uf_int huf_sq_int fun ζ ↦
            weightedNormSq_consensusMat_le_norm_sq n d (u_f ζ)
      _ = α ^ 2 * ∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2
            ∂(Measure.pi P_i) := by
          have heq : (fun ζ ↦ ‖u_f ζ‖ ^ 2) = fun ζ ↦
              α ^ 2 * ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 := by
            ext ζ; dsimp only [u_f]
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
          rw [heq, integral_const_mul]
      _ ≤ α ^ 2 * ((n : ℝ) * avgVar σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
          rw [mul_avgVar_eq_sum hn]
          exact hvar.integral_norm_stackedStocGrad_sub_sq_le x
      _ = α ^ 2 * (n : ℝ) * avgVar σ := by ring
  have h2 : ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_a ω.2)
      ∂((Measure.pi P_i).prod P_a) ≤
      γ ^ 2 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    rw [integral_prod_symm _ (hK_ua_int.comp_snd (Measure.pi P_i))]
    simp only [integral_const, probReal_univ, one_smul]
    calc ∫ ω_a, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (u_a ω_a) ∂P_a
        ≤ ∫ ω_a, ‖u_a ω_a‖ ^ 2 ∂P_a :=
          integral_mono hK_ua_int hua_sq_int fun ω_a ↦
            weightedNormSq_consensusMat_le_norm_sq n d (u_a ω_a)
      _ = γ ^ 2 *
            ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x‖ ^ 2 ∂P_a := by
          have heq : (fun ω_a ↦ ‖u_a ω_a‖ ^ 2) = fun ω_a ↦
              γ ^ 2 * ‖(Aᵀ * randIncidence A (mask ω_a) - Aᵀ * R * A).toEuclideanLin x‖ ^ 2 := by
            ext ω_a; dsimp only [u_a]
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_sub, map_sub,
              LinearMap.sub_apply, LinearMap.sub_apply, norm_sub_rev]
          rw [heq, integral_const_mul]
      _ ≤ γ ^ 2 * (σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) :=
          mul_le_mul_of_nonneg_left (hvarA.integral_norm_transpose_randIncidence_sub_sq_le x)
            (sq_nonneg γ)
      _ = γ ^ 2 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by ring
  exact add_le_add h1 h2

/-- Bochner integrability of the post-step consensus error
`(Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x_next` over
`(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaSa_consensus_next {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)))
      ((Measure.pi P_i).prod P_a) := by
  let x_step : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)
  have hx_int : Integrable x_step ((Measure.pi P_i).prod P_a) := by
    have heq : x_step = fun ω ↦
        (x - η • Aᵀ.toEuclideanLin lam) - α • stackedStocGrad stocGrad x ω.1 -
          γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x := by
      ext ω; dsimp only [x_step]; rw [fspdaSaPrimalStep_def]; abel_nf
    rw [heq]
    exact ((integrable_const _).sub
      ((hvar.integrable_stackedStocGrad x).smul α |>.comp_fst P_a)).sub
      (((hmask.integrable_toEuclideanLin_transpose_randIncidence P_a A x).smul γ).comp_snd
        (Measure.pi P_i))
  have hx_sq_int : Integrable (fun ω ↦ ‖x_step ω‖ ^ 2) ((Measure.pi P_i).prod P_a) := by
    let c₀ := x - η • Aᵀ.toEuclideanLin lam
    have hdom : Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
        3 * ‖c₀‖ ^ 2 + 3 * α ^ 2 * ‖stackedStocGrad stocGrad x ω.1‖ ^ 2 +
          3 * γ ^ 2 * ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2)
        ((Measure.pi P_i).prod P_a) :=
      ((integrable_const _).add
        (((integrable_norm_stackedStocGrad_sq P_i hvar x).const_mul (3 * α ^ 2)).comp_fst
          P_a)).add (integrable_const _)
    refine hdom.mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hx_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsplit : x_step ω = c₀ + (-(α • stackedStocGrad stocGrad x ω.1)) +
        (-(γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x)) := by
      dsimp only [x_step, c₀]; rw [fspdaSaPrimalStep_def]; abel
    rw [hsplit]
    have h3 := norm_add_three_sq_le c₀ (-(α • stackedStocGrad stocGrad x ω.1))
      (-(γ • (Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x))
    rw [norm_neg, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs] at h3
    nlinarith [sq_nonneg γ,
      norm_toEuclideanLin_transpose_randIncidence_le A (hmask.2 ω.2) x]
  refine hx_sq_int.mono'
    ((((continuous_pow 2).comp continuous_norm).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).continuous).comp_aestronglyMeasurable
      hx_int.aestronglyMeasurable |>.congr
      (Filter.Eventually.of_forall fun ω ↦ norm_sq_toEuclideanLin_consensusMat n d (x_step ω)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) _)]
  exact weightedNormSq_consensusMat_le_norm_sq n d (x_step ω)

/-- One-step conditional expectation contraction inequality for the consensus error
$\|\mathbf{x}\|_{\mathbf{K}}^2$ under `FSPDA-SA` over `(Measure.pi P_i).prod P_a`, with the sharp
random-graph variance condition $2 \sigma_A^2 \gamma \le \rho_{\min}$. -/
theorem fspdaSa_consensus {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {α η γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hη : η ≠ 0)
    (hγ0 : 0 ≤ γ) (hγ_lap : γ ≤ ρ_min / ρ_max ^ 2) (hγ_var : 2 * σ_A ^ 2 * γ ≤ ρ_min)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let v := dualTrackVec α η gradf A x lam
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
      ∂((Measure.pi P_i).prod P_a) ≤
    (1 - (γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
      2 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v -
      2 * η * (K - γ • (Aᵀ * R * A)).weightedInner x v +
      α ^ 2 * (n : ℝ) * avgVar σ := by
  intro R K v
  let e_g := α • (stackedGrad gradf (oneTensor n (netAvg x)) - stackedGrad gradf x)
  let det_part := (1 - γ • (Aᵀ * R * A)).toEuclideanLin x - (η • v - e_g)
  let e_s : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) := fun ω ↦
    α • (stackedGrad gradf x - stackedStocGrad stocGrad x ω.1) +
      γ • (Aᵀ * R * A - Aᵀ * randIncidence A (mask ω.2)).toEuclideanLin x
  obtain ⟨hes_int, hes_zero, _, hK_es_int, hK_es_le⟩ :=
    fspdaSa_es_integrable_and_variance_le P_i P_a hvar hvarA hn α γ x
  have hexp : ∀ ω : (∀ i, Ξ_i i) × Ξ_a,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)) =
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq det_part +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω)) +
        2 * inner ℝ (K.toEuclideanLin det_part) (e_s ω) := fun ω ↦ by
    rw [fspdaSa_x_next_decomp α hη γ gradf A R x lam _ (mask ω.2),
      matWeightedNormSq_add (isSymm_consensusMat n d), Matrix.weightedInner_def,
      inner_toEuclideanLin_right, (isSymm_consensusMat n d).eq]
    ring
  have hcross_int : Integrable (fun ω ↦ 2 * inner ℝ (K.toEuclideanLin det_part) (e_s ω))
      ((Measure.pi P_i).prod P_a) :=
    ((innerSL ℝ (K.toEuclideanLin det_part)).integrable_comp hes_int).const_mul 2
  have hcross_zero : ∫ ω, 2 * inner ℝ (K.toEuclideanLin det_part) (e_s ω)
      ∂((Measure.pi P_i).prod P_a) = 0 := by
    rw [integral_const_mul]
    have hc := (innerSL ℝ (K.toEuclideanLin det_part)).integral_comp_comm hes_int
    simp only [innerSL_apply_apply, hes_zero, map_zero] at hc
    rw [hc, mul_zero]
  have hK_es_int' : Integrable
      (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω))
      ((Measure.pi P_i).prod P_a) := hK_es_int
  have hpart1 : Integrable
      (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq det_part +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω))
      ((Measure.pi P_i).prod P_a) := (integrable_const _).add hK_es_int'
  simp_rw [hexp]
  rw [integral_add hpart1 hcross_int, hcross_zero, add_zero,
    integral_add (integrable_const _) hK_es_int', integral_const, probReal_univ, one_smul]
  have hdet_expand : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq det_part =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) +
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (η • v - e_g) -
        2 * K.weightedInner ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) (η • v) +
        2 * K.weightedInner ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) e_g := by
    dsimp only [det_part]
    rw [matWeightedNormSq_sub (isSymm_consensusMat n d), matWeightedInner_sub_right]; ring
  have ht1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq
        ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) ≤
      (1 - γ * ρ_min) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x :=
    hspec.weightedNormSq_one_sub_smul_lap_le hγ0 hγ_lap x
  have ht2 : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (η • v - e_g) ≤
      2 * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g := by
    have h := matWeightedNormSq_add_le_of_posSemidef (posSemidef_consensusMat n d) zero_lt_one
      (η • v) (-e_g)
    rw [← sub_eq_add_neg, ContinuousLinearMap.weightedNormSq_smul, matWeightedNormSq_neg] at h
    linarith
  have ht3_eq : K.weightedInner ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) (η • v) =
      η * (K - γ • (Aᵀ * R * A)).weightedInner x v := by
    rw [Matrix.weightedInner_smul_right, Matrix.weightedInner_def, Matrix.weightedInner_def,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin = LinearMap.id from
        Matrix.toLpLin_one 2,
      LinearMap.id_apply, inner_sub_left, real_inner_smul_left, inner_toEuclideanLin_left,
      hspec.isSymm_lap.eq, ← toEuclideanLin_mul, hspec.lap_mul_consensusMat,
      map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right]
  have ht4 : 2 * K.weightedInner ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) e_g ≤
      α * (1 - γ * ρ_min) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        α⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g := by
    have hy := two_mul_weightedInner_le_of_posSemidef (posSemidef_consensusMat n d) hα0
      ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) e_g
    nlinarith [ht1]
  have heg_le : (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g ≤
      α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    calc (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g
        ≤ ‖e_g‖ ^ 2 := weightedNormSq_consensusMat_le_norm_sq n d e_g
      _ = α ^ 2 * ‖stackedGrad gradf x - stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 := by
          dsimp only [e_g]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev]
      _ ≤ α ^ 2 * (L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) :=
          mul_le_mul_of_nonneg_left (hsmooth.norm_stackedGrad_sub_oneTensor_sq_le hn x)
            (sq_nonneg α)
      _ = α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by ring
  have heg_comb : (2 + α⁻¹) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g ≤
      3 * α * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    have hK_nn : 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x :=
      matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x
    have h1 : (2 + α⁻¹) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq e_g ≤
        (2 + α⁻¹) * (α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) :=
      mul_le_mul_of_nonneg_left heg_le (by positivity)
    have h2 : (2 + α⁻¹) * (α ^ 2 * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x) =
        (2 * α ^ 2 + α) * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      field_simp [hα0.ne']
    have h3 : (2 * α ^ 2 + α) * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x ≤
        3 * α * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
      have hα_sq : α ^ 2 ≤ α := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L))
        hK_nn
    linarith
  have hK_coeff : ((1 + α) * (1 - γ * ρ_min) + γ ^ 2 * σ_A ^ 2 + 3 * α * L ^ 2) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x ≤
      (1 - (γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := by
    have hK_nn : 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x :=
      matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x
    refine mul_le_mul_of_nonneg_right ?_ hK_nn
    have hγ_var' : γ ^ 2 * σ_A ^ 2 ≤ (γ / 2) * ρ_min := by
      have := mul_le_mul_of_nonneg_left hγ_var hγ0
      linarith
    have hαγ : 0 ≤ α * γ * ρ_min := mul_nonneg (mul_nonneg hα0.le hγ0) hspec.1.le
    linarith
  have hK_es_le' : ∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (e_s ω)
      ∂((Measure.pi P_i).prod P_a) ≤
      α ^ 2 * (n : ℝ) * avgVar σ +
        γ ^ 2 * σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x := hK_es_le
  linarith [hdet_expand, ht1, ht2, ht3_eq, ht4, heg_comb, hK_es_le', hK_coeff]

end Papers.arxiv_2410_18774

end
