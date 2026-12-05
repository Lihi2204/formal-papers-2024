module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Consensus
public import Papers.arxiv_2412_11660.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Convergence Rate and Complexity Theorems (`main.tex:1278-1363`)

Combines the descent lemma, gradient-error Lyapunov recursion, and consensus error bounds from
`Consensus.lean`, `Variance.lean`, `Lemma1.lean`, `Parameters.lean`, and `Defs.lean` to prove:

## Main results

* `Papers.arxiv_2412_11660.theorem_convergence_master_bound`:
  The exact finite-time stationarity inequality (`main.tex:1351`) on
  `(1 / T) ∑_{t < T} 𝔼‖∇ f(ω̄_t)‖^2`.
* `Papers.arxiv_2412_11660.theorem1_convergence_rate`:
  **Theorem 1** (`main.tex:1278-1295`): convergence rate
  `O((f(ω_0) - f*) / (N^{2v/3} T^{1 - v/3})) + Õ((σ^2 + ζ^2) / (N^{2v/3} T^{1 - v/3}))`
  under the local-update / batch-size tradeoff `E ≤ cE (T / N^2)^{v/3}`,
  `b ≥ cB (T / N^2)^{(1 - v)/2}`.
* `Papers.arxiv_2412_11660.theorem2_convergence_and_complexity`:
  **Theorem 2 (i)–(iii)** (`main.tex:1332-1363`): constructive existence of `(T, E, b)` achieving
  `𝔼‖∇ f(ω̄_t)‖^2 ≤ ε` with explicit `Õ(N^{-1} ε^{-3/2})` per-client sample complexity,
  `Õ(ε^{-3/2})` total sample complexity, and `Õ(ε^{-1})` communication complexity.
* `Papers.arxiv_2412_11660.theorem2_unsquared_stationarity`:
  Bridge to **Definition I** (`main.tex:339`, `𝔼‖∇ f(ω̄_t)‖ ≤ ε`), yielding `Õ(ε^{-3})` sample
  complexity and `Õ(ε^{-2})` communication complexity.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

section ConvergenceProofs

variable {T N b E : ℕ} {V Ξ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ]

/-! ### Integrability of objective values and global gradient norms along `fedMVR` -/

/-- Integrability of `globalObjective P.obj (avgIter (st t ξ))` and
`‖globalGrad P.grad (avgIter (st t ξ))‖^2` along `fedMVR`. -/
private lemma integrable_obj_and_grad_avgIter (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) (t : ℕ) :
    let st := fun ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ t
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    Integrable (fun ξ ↦ globalObjective P.obj (avgIter (st ξ))) μ ∧
    Integrable (fun ξ ↦ ‖globalGrad P.grad (avgIter (st ξ))‖ ^ 2) μ := by
  intro st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hsm := isLSmooth_globalObjective P.hN P.smooth
  have hmeas_st := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad η β x₀ t
  have hmeas_avg : Measurable (fun ξ ↦ avgIter (st ξ)) := by
    simp_rw [avgIter_eq, clientAvg_eq]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_st.1 i).const_smul _
  set R := ‖x₀‖ + ∑ u ∈ Finset.range t, η u * ((2 * u + 1 : ℕ) : ℝ) * P.G
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    refine add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun u _ ↦ ?_)
    have := hη0 u; have := P.hG; positivity
  have hnorm_avg : ∀ ξ, ‖avgIter (st ξ)‖ ≤ R := fun ξ ↦
    norm_clientAvg_le P.hN fun i ↦
      norm_fedMVR_iter_le P.hN hb hE P.boundedGrad hη0 hβ0 hβ1 x₀ ξ t i
  refine ⟨?_, ?_⟩
  · have hm : Measurable (fun ξ ↦ globalObjective P.obj (avgIter (st ξ))) :=
      (continuous_of_isLSmooth hsm).measurable.comp hmeas_avg
    refine integrable_of_measurable_bounded hm
      (C := |globalObjective P.obj 0| + ‖globalGrad P.grad 0‖ * R + 2 * P.L * R ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs]
    have habs := abs_sub_le_of_isLSmooth hsm (avgIter (st ξ))
    have htri : |globalObjective P.obj (avgIter (st ξ))| ≤
        |globalObjective P.obj (avgIter (st ξ)) - globalObjective P.obj 0| +
          |globalObjective P.obj 0| := by
      have := abs_add_le (globalObjective P.obj (avgIter (st ξ)) - globalObjective P.obj 0)
        (globalObjective P.obj 0)
      simpa using this
    have h1 : ‖globalGrad P.grad 0‖ * ‖avgIter (st ξ)‖ ≤ ‖globalGrad P.grad 0‖ * R :=
      mul_le_mul_of_nonneg_left (hnorm_avg ξ) (norm_nonneg _)
    have h2 : 2 * P.L * ‖avgIter (st ξ)‖ ^ 2 ≤ 2 * P.L * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_avg ξ) 2)
        (by have := P.hL; positivity)
    linarith
  · have hm : Measurable (fun ξ ↦ ‖globalGrad P.grad (avgIter (st ξ))‖ ^ 2) :=
      (((continuous_grad_of_isLSmooth hsm).measurable.comp hmeas_avg).norm).pow_const 2
    refine integrable_of_measurable_bounded hm
      (C := (‖globalGrad P.grad 0‖ + P.L * R) ^ 2) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hlip := hsm.grad_lip (avgIter (st ξ)) 0
    simp only [sub_zero] at hlip
    have htri := norm_sub_norm_le (globalGrad P.grad (avgIter (st ξ))) (globalGrad P.grad 0)
    have hR := hnorm_avg ξ
    nlinarith [P.hL.le]

/-! ### Key Lemma 1: One-step expected descent on `f(ω̄_t)` -/

/-- **Key Lemma 1 (One-step descent)**: for any `t < T` with `0 ≤ η t ≤ 1 / (16 L)`,
`𝔼[f(ω̄_{t+1})] - 𝔼[f(ω̄_t)] ≤ -(η_t / 2) 𝔼‖∇ f(ω̄_t)‖^2 - (15 / 32) η_t 𝔼‖d̄_t‖^2 +`
`η_t 𝔼‖e_t‖^2 + η_t L^2 𝔼[Δ_t^ω]`. -/
theorem descent_step_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hη_le : ∀ s, η s ≤ 1 / (16 * P.L))
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (x₀ : V) {t : ℕ} (ht : t < T) :
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    (∫ ξ, globalObjective P.obj (avgIter (st (t + 1) ξ)) ∂μ) -
        (∫ ξ, globalObjective P.obj (avgIter (st t ξ)) ∂μ) ≤
      -(η t / 2) * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
      (15 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
      η t * ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ +
      η t * P.L ^ 2 * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
  intro st μ
  have hsm := isLSmooth_globalObjective P.hN P.smooth
  have hLη : P.L * η t ≤ 1 / 16 := by
    have h1 := hη_le t
    rw [le_div_iff₀ (by have := P.hL; positivity)] at h1
    linarith
  have hpw : ∀ ξ,
      globalObjective P.obj (avgIter (st (t + 1) ξ)) -
          globalObjective P.obj (avgIter (st t ξ)) ≤
        -(η t / 2) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
        (15 / 32 : ℝ) * η t * ‖avgMom (st t ξ)‖ ^ 2 +
        η t * ‖gradError P.grad (st t ξ)‖ ^ 2 +
        η t * P.L ^ 2 * iterConsensusErr (st t ξ) := by
    intro ξ
    have hnext : avgIter (st (t + 1) ξ) = avgIter (st t ξ) - η t • avgMom (st t ξ) := by
      dsimp only [st]
      rw [fedMVR_succ hE P.stochGrad η β x₀ ξ ht, avgIter_fedMVRStep P.hN hE P.stochGrad]
    have hdesc := descent_lemma_of_isLSmooth hsm (avgIter (st t ξ)) (avgIter (st (t + 1) ξ))
    rw [hnext, sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (hη0 t), mul_pow] at hdesc
    have hinner :
        -⟪globalGrad P.grad (avgIter (st t ξ)), avgMom (st t ξ)⟫ =
          -(1 / 2 : ℝ) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
          (1 / 2 : ℝ) * ‖avgMom (st t ξ)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖globalGrad P.grad (avgIter (st t ξ)) - avgMom (st t ξ)‖ ^ 2 := by
      have hsq := norm_sub_sq_real (globalGrad P.grad (avgIter (st t ξ))) (avgMom (st t ξ))
      linarith
    have hdiff_split :
        ‖globalGrad P.grad (avgIter (st t ξ)) - avgMom (st t ξ)‖ ^ 2 ≤
          2 * ‖globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ)‖ ^ 2 +
          2 * ‖gradError P.grad (st t ξ)‖ ^ 2 := by
      have heq : globalGrad P.grad (avgIter (st t ξ)) - avgMom (st t ξ) =
          (globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ)) -
            gradError P.grad (st t ξ) := by
        rw [gradError_eq]; abel
      rw [heq]
      have h1 := norm_sub_sq_real
        (globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ))
        (gradError P.grad (st t ξ))
      have h2 := norm_add_sq_real
        (globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ))
        (gradError P.grad (st t ξ))
      nlinarith [sq_nonneg ‖(globalGrad P.grad (avgIter (st t ξ)) -
        avgTrueGrad P.grad (st t ξ)) + gradError P.grad (st t ξ)‖]
    have hgrad_cons :
        ‖globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ)‖ ^ 2 ≤
          P.L ^ 2 * iterConsensusErr (st t ξ) := by
      have havg : globalGrad P.grad (avgIter (st t ξ)) - avgTrueGrad P.grad (st t ξ) =
          clientAvg fun i ↦ P.grad i (avgIter (st t ξ)) - P.grad i ((st t ξ).iter i) := by
        change clientAvg (fun i ↦ P.grad i (avgIter (st t ξ))) -
            clientAvg (fun i ↦ P.grad i ((st t ξ).iter i)) = _
        rw [← clientAvg_sub]
      rw [havg]
      calc
        ‖clientAvg fun i ↦ P.grad i (avgIter (st t ξ)) - P.grad i ((st t ξ).iter i)‖ ^ 2
            ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
                ‖P.grad i (avgIter (st t ξ)) - P.grad i ((st t ξ).iter i)‖ ^ 2 :=
              norm_clientAvg_sq_le P.hN _
        _ ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N,
              (P.L ^ 2 * ‖(st t ξ).iter i - avgIter (st t ξ)‖ ^ 2) := by
              gcongr with i
              have hlip := (P.smooth i).grad_lip (avgIter (st t ξ)) ((st t ξ).iter i)
              rw [norm_sub_rev (avgIter (st t ξ))] at hlip
              calc
                ‖P.grad i (avgIter (st t ξ)) - P.grad i ((st t ξ).iter i)‖ ^ 2
                    ≤ (P.L * ‖(st t ξ).iter i - avgIter (st t ξ)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hlip 2
                _ = P.L ^ 2 * ‖(st t ξ).iter i - avgIter (st t ξ)‖ ^ 2 := mul_pow _ _ 2
        _ = P.L ^ 2 * iterConsensusErr (st t ξ) := by
              rw [iterConsensusErr_eq, ← Finset.mul_sum]; ring
    have hcoeff_d : (P.L / 2) * (η t) ^ 2 - (η t / 2) ≤ -(15 / 32 : ℝ) * η t := by
      nlinarith [hη0 t, hLη]
    have hdiff_le :
        ‖globalGrad P.grad (avgIter (st t ξ)) - avgMom (st t ξ)‖ ^ 2 ≤
          2 * (P.L ^ 2 * iterConsensusErr (st t ξ)) + 2 * ‖gradError P.grad (st t ξ)‖ ^ 2 := by
      linarith [hdiff_split, hgrad_cons]
    have h1 := mul_le_mul_of_nonneg_left hdiff_le (hη0 t)
    have hinner' : -(η t * ⟪globalGrad P.grad (avgIter (st t ξ)), avgMom (st t ξ)⟫) =
        η t * (-⟪globalGrad P.grad (avgIter (st t ξ)), avgMom (st t ξ)⟫) := by ring
    rw [hinner] at hinner'
    rw [hnext]
    nlinarith only [hdesc, hinner', h1, hcoeff_d, sq_nonneg ‖avgMom (st t ξ)‖]
  have hobj_t := integrable_obj_and_grad_avgIter (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hobj_t1 := integrable_obj_and_grad_avgIter (T := T) hE hb P hη0 hβ0 hβ1 x₀ (t + 1)
  have hstats := integrable_fedMVR_stats (T := T) hE hb P hη0 hβ0 hβ1 x₀ t
  have hf_t : Integrable (fun ξ ↦ globalObjective P.obj (avgIter (st t ξ))) μ := hobj_t.1
  have hf_t1 : Integrable (fun ξ ↦ globalObjective P.obj (avgIter (st (t + 1) ξ))) μ := hobj_t1.1
  have hg_t : Integrable (fun ξ ↦ ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2) μ := hobj_t.2
  have hd_t : Integrable (fun ξ ↦ ‖avgMom (st t ξ)‖ ^ 2) μ := hstats.1
  have hω_t : Integrable (fun ξ ↦ iterConsensusErr (st t ξ)) μ := hstats.2.1
  have he_t : Integrable (fun ξ ↦ ‖gradError P.grad (st t ξ)‖ ^ 2) μ := hstats.2.2.2
  have hr1 : Integrable (fun ξ ↦ -(η t / 2) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
      (15 / 32 : ℝ) * η t * ‖avgMom (st t ξ)‖ ^ 2) μ :=
    (hg_t.const_mul _).sub (hd_t.const_mul _)
  have hr2 : Integrable (fun ξ ↦ (-(η t / 2) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
      (15 / 32 : ℝ) * η t * ‖avgMom (st t ξ)‖ ^ 2) + η t * ‖gradError P.grad (st t ξ)‖ ^ 2) μ :=
    hr1.add (he_t.const_mul _)
  have hr3 : Integrable (fun ξ ↦
      -(η t / 2) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
      (15 / 32 : ℝ) * η t * ‖avgMom (st t ξ)‖ ^ 2 +
      η t * ‖gradError P.grad (st t ξ)‖ ^ 2 +
      η t * P.L ^ 2 * iterConsensusErr (st t ξ)) μ :=
    hr2.add (hω_t.const_mul _)
  rw [← integral_sub hf_t1 hf_t]
  calc
    ∫ ξ, (globalObjective P.obj (avgIter (st (t + 1) ξ)) -
        globalObjective P.obj (avgIter (st t ξ))) ∂μ
        ≤ ∫ ξ, (-(η t / 2) * ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 -
            (15 / 32 : ℝ) * η t * ‖avgMom (st t ξ)‖ ^ 2 +
            η t * ‖gradError P.grad (st t ξ)‖ ^ 2 +
            η t * P.L ^ 2 * iterConsensusErr (st t ξ)) ∂μ :=
          integral_mono (hf_t1.sub hf_t) hr3 hpw
    _ = -(η t / 2) * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
        (15 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
        η t * ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ +
        η t * P.L ^ 2 * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
          rw [integral_add hr2 (hω_t.const_mul _), integral_add hr1 (he_t.const_mul _),
            integral_sub (hg_t.const_mul _) (hd_t.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-! ### Key Lemma 2: Gradient-error Lyapunov potential step -/

/-- **Key Lemma 2 (Gradient-error Lyapunov step)**: under `η = stepSize`, `β = momentumWeight`,
for every `t < T`:
`(b N / (64 L^2)) (𝔼‖e_{t+1}‖^2 / η_t - 𝔼‖e_t‖^2 / prevStepSize t) ≤`
`- η_t 𝔼‖e_t‖^2 + (c^2 σ^2 / (32 L^2)) η_t^3 + (1 / 32) η_t 𝔼‖d̄_t‖^2 +`
`(1 / 32) η_t 𝔼[Δ_t^d] + (if (t + 1) % E = 0 then (1 / (32 E η_t)) 𝔼[Δ_t^ω] else 0)`. -/
theorem gradError_potential_step_le (hE : 0 < E) (hb : 0 < b) (P : FedProblem N V Ξ)
    (x₀ : V) {t : ℕ} (ht : t < T) :
    let η := stepSize P.L P.σ b N E
    let prev := prevStepSize P.L P.σ b N E
    let β := momentumWeight P.L P.σ b N E
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    let Kerr := (b : ℝ) * (N : ℝ) / (64 * P.L ^ 2)
    Kerr * ((∫ ξ, ‖gradError P.grad (st (t + 1) ξ)‖ ^ 2 ∂μ) / η t -
        (∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ) / prev t) ≤
      -η t * ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ +
      paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 +
      (1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
      (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
      if (t + 1) % E = 0 then
        (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
      else 0 := by
  intro η prev β st μ Kerr
  have hηpos : ∀ s, 0 < η s := fun s ↦ stepSize_pos P.hL P.hσ hb P.hN E s
  have hη0 : ∀ s, 0 ≤ η s := fun s ↦ (hηpos s).le
  have hβ0 : ∀ s, 0 ≤ β s := fun s ↦ (momentumWeight_pos P.hL P.hσ hb P.hN hE s).le
  have hβ1 : ∀ s, β s ≤ 1 := fun s ↦ momentumWeight_le_one P.hL P.hσ hb P.hN hE s
  have hrec := (fedMVR_gradError_sq_succ (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht).2
  dsimp only at hrec
  have hcancel := one_sub_momentumWeight_sq_div_stepSize_sub_le P.hL P.hσ hb P.hN hE t
  have hKerr_pos : 0 < Kerr := by
    dsimp only [Kerr]; have := P.hL; have := P.hN; positivity
  have herr0 : 0 ≤ ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have havg0 : 0 ≤ ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hmom0 : 0 ≤ ∫ ξ, momConsensusErr (st t ξ) ∂μ :=
    integral_nonneg fun ξ ↦ momConsensusErr_nonneg (st t ξ)
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hEge1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hsplit :
      Kerr * ((∫ ξ, ‖gradError P.grad (st (t + 1) ξ)‖ ^ 2 ∂μ) / η t -
          (∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ) / prev t) =
        (Kerr * ((1 - β t) ^ 2 / η t - (prev t)⁻¹)) *
          (∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ) +
        (Kerr / η t) *
          ∫ ξ, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 ∂μ := by
    rw [hrec]
    have hηt : η t ≠ 0 := (hηpos t).ne'
    have hprevt : prev t ≠ 0 := (prevStepSize_pos P.hL P.hσ hb P.hN E t).ne'
    field_simp [hηt, hprevt]
    ring
  rw [hsplit]
  have hterm_err :
      (Kerr * ((1 - β t) ^ 2 / η t - (prev t)⁻¹)) *
          (∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ) ≤
        -η t * ∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ := by
    have h1 : Kerr * ((1 - β t) ^ 2 / η t - (prev t)⁻¹) ≤ -η t := by
      calc
        Kerr * ((1 - β t) ^ 2 / η t - (prev t)⁻¹)
            ≤ Kerr * (-(64 * P.L ^ 2 / ((b : ℝ) * (N : ℝ))) * η t) :=
              mul_le_mul_of_nonneg_left hcancel hKerr_pos.le
        _ = -η t := by
              dsimp only [Kerr]
              field_simp [P.hL.ne', hbpos.ne', hNpos.ne']
    exact mul_le_mul_of_nonneg_right h1 herr0
  have hterm_Z :
      (Kerr / η t) *
          ∫ ξ, ‖globalInnovation (b := b) hE P (η t) (β t) t (st t ξ)
            (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)‖ ^ 2 ∂μ ≤
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 +
        (1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
        (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
        if (t + 1) % E = 0 then
          (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
        else 0 := by
    have hKη_pos : 0 < Kerr / η t := div_pos hKerr_pos (hηpos t)
    have hβsq : (β t) ^ 2 = paramC P.L P.σ b N E ^ 2 * (η t) ^ 4 := by
      dsimp only [β, η]; rw [momentumWeight_eq]; ring
    by_cases hsync : (t + 1) % E = 0
    · simp only [hsync, ↓reduceIte]
      have hZ := fedMVR_innovation_sq_le_sync (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht hsync
      dsimp only at hZ
      have h1 := mul_le_mul_of_nonneg_left hZ hKη_pos.le
      have halg :
          (Kerr / η t) *
              (2 * (β t) ^ 2 * P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) +
                2 * P.L ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ)) *
                  (∫ ξ, iterConsensusErr (st t ξ) ∂μ +
                    (η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ)) =
            (E : ℝ)⁻¹ * (paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3) +
            (E : ℝ)⁻¹ * ((1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ) +
            (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
        rw [hβsq]
        dsimp only [Kerr]
        field_simp [P.hL.ne', hbpos.ne', hNpos.ne', hEpos.ne', (hηpos t).ne']
        ring
      have hEinv : (E : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hEge1
      have hA0 : 0 ≤ paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 := by
        have := hη0 t; positivity
      have hB0 : 0 ≤ (1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ := by
        have := hη0 t; positivity
      have hC0 : 0 ≤ (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ := by
        have := hη0 t; positivity
      have hA_le : (E : ℝ)⁻¹ *
          (paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3) ≤
          paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 := by
        simpa using mul_le_mul_of_nonneg_right hEinv hA0
      have hB_le : (E : ℝ)⁻¹ * ((1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ) ≤
          (1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ := by
        simpa using mul_le_mul_of_nonneg_right hEinv hB0
      linarith
    · simp only [hsync, ↓reduceIte, add_zero]
      have hZ := fedMVR_innovation_sq_le_local (T := T) hE hb P hη0 hβ0 hβ1 x₀ ht hsync
      dsimp only at hZ
      have h1 := mul_le_mul_of_nonneg_left hZ hKη_pos.le
      have halg :
          (Kerr / η t) *
              (2 * (β t) ^ 2 * P.σ ^ 2 / ((b : ℝ) * (N : ℝ)) +
                2 * P.L ^ 2 / ((b : ℝ) * (N : ℝ)) *
                  ((η t) ^ 2 * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
                    (η t) ^ 2 * ∫ ξ, momConsensusErr (st t ξ) ∂μ)) =
            paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 +
            (1 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
            (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ := by
        rw [hβsq]
        dsimp only [Kerr]
        field_simp [P.hL.ne', hbpos.ne', hNpos.ne', (hηpos t).ne']
        ring
      linarith
  linarith

/-! ### Master Finite-Time Convergence Inequality (`main.tex:1351`) -/

/-- **Master Finite-Time Convergence Inequality** (`main.tex:1351`):
For any `FedProblem N V Ξ`, positive `T, b, E`, and initial point `x₀ : V`, running `fedMVR`
with the repaired adaptive schedule `η_t = stepSize P.L P.σ b N E t` and
`β_{t+1} = momentumWeight P.L P.σ b N E t` satisfies:
`(1 / T) ∑_{t < T} 𝔼‖∇ f(ω̄_t)‖^2 ≤`
`  [32 L E / T + 2 L / ((b N)^{2/3} T^{2/3})] (f(x₀) - f*) +`
`  [8 E / T + 1 / (2 (b N)^{2/3} T^{2/3})] σ^2 +`
`  [256^2 E / T + 64^2 / ((b N)^{2/3} T^{2/3})] σ^2 log(T + 1) +`
`  [256^2 E / T + 64^2 / ((b N)^{2/3} T^{2/3})] ζ^2 ((E - 1) / E) log(T + 1)`. -/
theorem theorem_convergence_master_bound (hT : 0 < T) (hb : 0 < b) (hE : 0 < E)
    (P : FedProblem N V Ξ) (x₀ : V) :
    let η := stepSize P.L P.σ b N E
    let β := momentumWeight P.L P.σ b N E
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
        ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
      (32 * P.L * (E : ℝ) / (T : ℝ) +
          2 * P.L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
        (globalObjective P.obj x₀ - P.fStar) +
      (8 * (E : ℝ) / (T : ℝ) +
          1 / (2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)))) *
        P.σ ^ 2 +
      (256 ^ 2 * (E : ℝ) / (T : ℝ) +
          64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
        P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
      (256 ^ 2 * (E : ℝ) / (T : ℝ) +
          64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
        P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
  intro η β st μ
  have _ := P.isProb
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  let prev := prevStepSize P.L P.σ b N E
  let Kerr := (b : ℝ) * (N : ℝ) / (64 * P.L ^ 2)
  have hηpos : ∀ s, 0 < η s := fun s ↦ stepSize_pos P.hL P.hσ hb P.hN E s
  have hη0 : ∀ s, 0 ≤ η s := fun s ↦ (hηpos s).le
  have hη_anti : ∀ s t, s ≤ t → η t ≤ η s := fun s t hst ↦
    stepSize_antitone P.hL P.hσ hb P.hN E hst
  have hη_le_E : ∀ s, η s ≤ 1 / (16 * P.L * (E : ℝ)) := fun s ↦
    stepSize_le P.hL P.hσ hb P.hN hE s
  have hη_le_L : ∀ s, η s ≤ 1 / (16 * P.L) := fun s ↦ by
    have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hLpos := P.hL
    refine (hη_le_E s).trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith [P.hL]
  have hη_ratio : ∀ s t, s ≤ t → t - s < E → η s ≤ 2 * η t := fun s t h1 h2 ↦
    stepSize_le_two_mul_of_sub_lt P.hL P.hσ hb P.hN hE h1 h2
  have hβ0 : ∀ s, 0 ≤ β s := fun s ↦ (momentumWeight_pos P.hL P.hσ hb P.hN hE s).le
  have hβ1 : ∀ s, β s ≤ 1 := fun s ↦ momentumWeight_le_one P.hL P.hσ hb P.hN hE s
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hEge1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  -- Lyapunov potential Φ t.
  let Φ : ℕ → ℝ := fun t ↦
    (∫ ξ, globalObjective P.obj (avgIter (st t ξ)) ∂μ) +
      Kerr * ((∫ ξ, ‖gradError P.grad (st t ξ)‖ ^ 2 ∂μ) / prev t)
  -- Per-step combined Lyapunov inequality for t < T.
  have hstep : ∀ t ∈ Finset.range T,
      Φ (t + 1) - Φ t ≤
        -(η t / 2) * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
        (14 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
        η t * P.L ^ 2 * ∫ ξ, iterConsensusErr (st t ξ) ∂μ +
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 +
        (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
        if (t + 1) % E = 0 then
          (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
        else 0 := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    have h1 := descent_step_le (T := T) hE hb P hη0 hη_le_L hβ0 hβ1 x₀ htT
    have h2 := gradError_potential_step_le (T := T) hE hb P x₀ htT
    dsimp only [Φ, prev] at h1 h2 ⊢
    rw [prevStepSize_succ]
    linarith
  -- Sum over t ∈ range T and telescope Φ T - Φ 0.
  have htelesc : ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t) = Φ T - Φ 0 :=
    Finset.sum_range_sub Φ T
  -- Lower bound on Φ T and upper bound on Φ 0.
  have hΦT_ge : P.fStar ≤ Φ T := by
    have hobj_int := (integrable_obj_and_grad_avgIter (T := T) hE hb P hη0 hβ0 hβ1 x₀ T).1
    have hfT : P.fStar ≤ ∫ ξ, globalObjective P.obj (avgIter (st T ξ)) ∂μ := by
      calc
        P.fStar = ∫ _ξ, P.fStar ∂μ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ξ, globalObjective P.obj (avgIter (st T ξ)) ∂μ :=
              integral_mono (integrable_const _) hobj_int fun ξ ↦ P.lowerBound _
    have herr_nonneg : 0 ≤ Kerr * ((∫ ξ, ‖gradError P.grad (st T ξ)‖ ^ 2 ∂μ) / prev T) := by
      have hK0 : 0 ≤ Kerr := by dsimp only [Kerr]; positivity
      have hInt0 : 0 ≤ ∫ ξ, ‖gradError P.grad (st T ξ)‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hpr0 : 0 ≤ prev T := (prevStepSize_pos P.hL P.hσ hb P.hN E T).le
      positivity
    dsimp only [Φ]; linarith
  have hΦ0_le : Φ 0 ≤ globalObjective P.obj x₀ + P.σ ^ 2 / (4 * P.L) := by
    have hf0 : ∫ ξ, globalObjective P.obj (avgIter (st 0 ξ)) ∂μ = globalObjective P.obj x₀ := by
      have hconst : ∀ ξ, globalObjective P.obj (avgIter (st 0 ξ)) = globalObjective P.obj x₀ := by
        intro ξ; dsimp only [st]; rw [fedMVR_zero, avgIter_fedMVRInit P.hN]
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
    have hη0_eq : prev 0 = 1 / (16 * P.L * (E : ℝ)) := by
      dsimp only [prev]
      rw [prevStepSize_zero]
      exact stepSize_zero_eq P.hL P.hσ hb P.hN hE
    have he0 := fedMVR_init_gradError_sq_le (T := T) hE hb P η β x₀
    have hKerr0 : 0 ≤ Kerr := by dsimp only [Kerr]; positivity
    have herr_le : Kerr * ((∫ ξ, ‖gradError P.grad (st 0 ξ)‖ ^ 2 ∂μ) / prev 0) ≤
        P.σ ^ 2 / (4 * P.L) := by
      rw [hη0_eq]
      calc
        Kerr * ((∫ ξ, ‖gradError P.grad (st 0 ξ)‖ ^ 2 ∂μ) / (1 / (16 * P.L * (E : ℝ))))
            ≤ Kerr * ((P.σ ^ 2 / (((b : ℝ) * (E : ℝ)) * (N : ℝ))) /
                (1 / (16 * P.L * (E : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right he0 (by have := P.hL; positivity)) hKerr0
        _ = P.σ ^ 2 / (4 * P.L) := by
              dsimp only [Kerr]
              field_simp [P.hL.ne', hbpos.ne', hEpos.ne', hNpos.ne']
              ring
    dsimp only [Φ]; linarith
  -- Sum the per-step bound and plug in Consensus bounds (Key Lemmas 3a, 3b, 4).
  have hsum_step :
      P.fStar - (globalObjective P.obj x₀ + P.σ ^ 2 / (4 * P.L)) ≤
        -(1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
            η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
        (14 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
        P.L ^ 2 * ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ +
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) *
          ∑ t ∈ Finset.range T, (η t) ^ 3 +
        (1 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
        ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
          (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
    have hsum := Finset.sum_le_sum hstep
    rw [htelesc] at hsum
    have hrhs_eq :
        ∑ t ∈ Finset.range T,
            (-(η t / 2) * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
              (14 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
              η t * P.L ^ 2 * ∫ ξ, iterConsensusErr (st t ξ) ∂μ +
              paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 +
              (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
              if (t + 1) % E = 0 then
                (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
              else 0) =
          -(1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
              η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ -
          (14 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ +
          P.L ^ 2 * ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ +
          paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) *
            ∑ t ∈ Finset.range T, (η t) ^ 3 +
          (1 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ +
          ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
            (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
      have h1 : ∑ t ∈ Finset.range T, -(η t / 2) *
          ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ =
          -(1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
            η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      have h2 : ∑ t ∈ Finset.range T, (14 / 32 : ℝ) * η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ =
          (14 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      have h3 : ∑ t ∈ Finset.range T, η t * P.L ^ 2 * ∫ ξ, iterConsensusErr (st t ξ) ∂μ =
          P.L ^ 2 * ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      have h4 : ∑ t ∈ Finset.range T,
          paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * (η t) ^ 3 =
          paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) *
            ∑ t ∈ Finset.range T, (η t) ^ 3 := by
        rw [Finset.mul_sum]
      have h5 : ∑ t ∈ Finset.range T, (1 / 32 : ℝ) * η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ =
          (1 / 32 : ℝ) * ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [h1, h2, h3, h4, h5]
    rw [hrhs_eq] at hsum
    linarith [hΦT_ge, hΦ0_le, hsum]
  -- Apply Key Lemmas 3a, 3b, 4.
  have hkl3a := sum_iterConsensusErr_le (T := T) hE hb P hη0 hη_anti hη_le_E hβ0 hβ1 x₀
  have hkl3b := sum_sync_iterConsensusErr_le (T := T) hE hb P hηpos hη_ratio hβ0 hβ1 x₀
  have hkl4 := sum_momConsensusErr_le (T := T) hE hb P hη0 hη_anti hη_le_E hβ0 hβ1 x₀
  dsimp only at hkl3a hkl3b hkl4
  -- Bound ∑ η_u β_u^2 in terms of ∑ η_u^3.
  have hsum_ηβ2 :
      ∑ u ∈ Finset.range T, η u * (β u) ^ 2 ≤
        paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2) *
          ∑ u ∈ Finset.range T, (η u) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hη2 : (η u) ^ 2 ≤ (1 / (16 * P.L * (E : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (hη0 u) (hη_le_E u) 2
    have hβu : η u * (β u) ^ 2 = paramC P.L P.σ b N E ^ 2 * (η u) ^ 2 * (η u) ^ 3 := by
      dsimp only [β, η]; rw [momentumWeight_eq]; ring
    rw [hβu]
    calc
      paramC P.L P.σ b N E ^ 2 * (η u) ^ 2 * (η u) ^ 3
          ≤ paramC P.L P.σ b N E ^ 2 * (1 / (16 * P.L * (E : ℝ))) ^ 2 * (η u) ^ 3 := by
            have := hη0 u; gcongr
      _ = paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2) * (η u) ^ 3 := by
            field_simp [P.hL.ne', hEpos.ne']; ring
  -- Nonnegativity helpers for clean cancellation.
  have hsum_d_nonneg : 0 ≤ ∑ u ∈ Finset.range T, η u * ∫ ξ, ‖avgMom (st u ξ)‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hη0 u) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_η3_nonneg : 0 ≤ ∑ u ∈ Finset.range T, (η u) ^ 3 :=
    Finset.sum_nonneg fun u _ ↦ pow_nonneg (hη0 u) 3
  -- Bound consensus contributions to σ^2 and ζ^2 terms.
  have hE1_nonneg : 0 ≤ (E : ℝ) - 1 := by linarith
  have hσ_extra :
      (25 / 256 : ℝ) * (12 * ((E : ℝ) - 1) * P.σ ^ 2 *
          (paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2))) ≤
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) := by
    have hfrac : ((E : ℝ) - 1) / (E : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hEpos)]
      nlinarith
    have h1 : (25 / 256 : ℝ) * (12 * ((E : ℝ) - 1) * P.σ ^ 2 *
          (paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2))) =
        (300 / 65536 : ℝ) * (((E : ℝ) - 1) / (E : ℝ) ^ 2) *
          (paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / P.L ^ 2) := by
      field_simp [P.hL.ne', hEpos.ne']; ring
    rw [h1]
    have hbase0 : 0 ≤ paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / P.L ^ 2 := by positivity
    have hcoef : (300 / 65536 : ℝ) * (((E : ℝ) - 1) / (E : ℝ) ^ 2) ≤ 1 / 32 := by
      linarith only [hfrac]
    calc
      (300 / 65536 : ℝ) * (((E : ℝ) - 1) / (E : ℝ) ^ 2) *
          (paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / P.L ^ 2)
          ≤ (1 / 32 : ℝ) * (paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / P.L ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hbase0
      _ = paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) := by ring
  have hζ_extra :
      (25 / 256 : ℝ) * (6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 *
          (paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2))) ≤
        paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) := by
    have hratio_le1 : ((E : ℝ) - 1) / (E : ℝ) ≤ 1 := by
      rw [div_le_one hEpos]; linarith only [hEge1]
    have hratio0 : 0 ≤ ((E : ℝ) - 1) / (E : ℝ) := div_nonneg hE1_nonneg hEpos.le
    have hsq_le : (((E : ℝ) - 1) / (E : ℝ)) ^ 2 ≤ ((E : ℝ) - 1) / (E : ℝ) := by
      nlinarith only [hratio0, hratio_le1]
    have h1 : (25 / 256 : ℝ) * (6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 *
          (paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2))) =
        (150 / 65536 : ℝ) * ((((E : ℝ) - 1) / (E : ℝ)) ^ 2) *
          (paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / P.L ^ 2) := by
      field_simp [P.hL.ne', hEpos.ne']; ring
    rw [h1]
    have hbase0 : 0 ≤ paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / P.L ^ 2 := by positivity
    have hcoef : (150 / 65536 : ℝ) * ((((E : ℝ) - 1) / (E : ℝ)) ^ 2) ≤
        (1 / 16 : ℝ) * (((E : ℝ) - 1) / (E : ℝ)) := by
      linarith only [hsq_le, hratio0]
    calc
      (150 / 65536 : ℝ) * ((((E : ℝ) - 1) / (E : ℝ)) ^ 2) *
          (paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / P.L ^ 2)
          ≤ ((1 / 16 : ℝ) * (((E : ℝ) - 1) / (E : ℝ))) *
              (paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / P.L ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hbase0
      _ = paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) := by
            ring
  -- Combine into weighted gradient sum bound (abstract sums to plain ℝ scalars for speed).
  have hweighted_grad :
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
        (globalObjective P.obj x₀ - P.fStar) +
        P.σ ^ 2 / (4 * P.L) +
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (16 * P.L ^ 2) *
          ∑ u ∈ Finset.range T, (η u) ^ 3 +
        paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) *
          ∑ u ∈ Finset.range T, (η u) ^ 3 := by
    set Sgrad := ∑ t ∈ Finset.range T, η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ
    set Savg := ∑ t ∈ Finset.range T, η t * ∫ ξ, ‖avgMom (st t ξ)‖ ^ 2 ∂μ
    set Siter := ∑ t ∈ Finset.range T, η t * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
    set Smom := ∑ t ∈ Finset.range T, η t * ∫ ξ, momConsensusErr (st t ξ) ∂μ
    set Ssync := ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
      (1 / (32 * (E : ℝ) * η t)) * ∫ ξ, iterConsensusErr (st t ξ) ∂μ
    set Sη3 := ∑ u ∈ Finset.range T, (η u) ^ 3
    set Sηβ2 := ∑ u ∈ Finset.range T, η u * (β u) ^ 2
    set Kβ := paramC P.L P.σ b N E ^ 2 / (256 * P.L ^ 2 * (E : ℝ) ^ 2)
    have hs_step : P.fStar - (globalObjective P.obj x₀ + P.σ ^ 2 / (4 * P.L)) ≤
        -(1 / 2 : ℝ) * Sgrad - (14 / 32 : ℝ) * Savg + P.L ^ 2 * Siter +
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * Sη3 +
        (1 / 32 : ℝ) * Smom + Ssync := hsum_step
    have h3a : P.L ^ 2 * Siter ≤ (1 / 256 : ℝ) * Smom := hkl3a
    have h3b : Ssync ≤ (1 / 16 : ℝ) * Smom := hkl3b
    have h4 : Smom ≤ (6 / 256 : ℝ) * Savg + 12 * ((E : ℝ) - 1) * P.σ ^ 2 * Sηβ2 +
        6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 * Sηβ2 := hkl4
    have hβ_le : Sηβ2 ≤ Kβ * Sη3 := hsum_ηβ2
    have hstep_β : 12 * ((E : ℝ) - 1) * P.σ ^ 2 * Sηβ2 ≤
        (12 * ((E : ℝ) - 1) * P.σ ^ 2 * Kβ) * Sη3 := by
      rw [mul_assoc (12 * ((E : ℝ) - 1) * P.σ ^ 2) Kβ Sη3]
      exact mul_le_mul_of_nonneg_left hβ_le (by positivity)
    have hstep_ζ : 6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 * Sηβ2 ≤
        (6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 * Kβ) * Sη3 := by
      rw [mul_assoc (6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2) Kβ Sη3]
      exact mul_le_mul_of_nonneg_left hβ_le (by positivity)
    have hσ_mul : (25 / 256 : ℝ) * ((12 * ((E : ℝ) - 1) * P.σ ^ 2 * Kβ) * Sη3) ≤
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * Sη3 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hσ_extra hsum_η3_nonneg
    have hζ_mul : (25 / 256 : ℝ) * ((6 * ((E : ℝ) - 1) ^ 2 * P.ζ ^ 2 * Kβ) * Sη3) ≤
        paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) * Sη3 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hζ_extra hsum_η3_nonneg
    have h232 : paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * Sη3 +
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (32 * P.L ^ 2) * Sη3 =
        paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (16 * P.L ^ 2) * Sη3 := by ring
    have havg0 : 0 ≤ Savg := hsum_d_nonneg
    linarith only [hs_step, h3a, h3b, h4, hstep_β, hstep_ζ, hσ_mul, hζ_mul, h232, havg0]
  -- Apply `sum_stepSize_cube_le` and `paramC_sq_mul_paramK_cube_div_le`.
  have hlog_sum := sum_stepSize_cube_le P.hL P.hσ hb P.hN E T
  have hconst_c := paramC_sq_mul_paramK_cube_div_le P.hL P.hσ hb P.hN hE
  have hlog0 : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith only [hTpos])
  have hσ_log :
      paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (16 * P.L ^ 2) *
          ∑ u ∈ Finset.range T, (η u) ^ 3 ≤
        (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) := by
    calc
      paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (16 * P.L ^ 2) * ∑ u ∈ Finset.range T, (η u) ^ 3
          ≤ paramC P.L P.σ b N E ^ 2 * P.σ ^ 2 / (16 * P.L ^ 2) *
              (paramK P.L P.σ b N ^ 3 / P.σ ^ 2 * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlog_sum (by positivity)
      _ = (paramC P.L P.σ b N E ^ 2 * paramK P.L P.σ b N ^ 3 / (16 * P.L ^ 2 * P.σ ^ 2)) *
            P.σ ^ 2 * Real.log ((T : ℝ) + 1) := by
            field_simp [P.hL.ne', P.hσ.ne']
      _ ≤ (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) := by gcongr
  have hζ_log :
      paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) *
          ∑ u ∈ Finset.range T, (η u) ^ 3 ≤
        (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
    have hEr0 : 0 ≤ ((E : ℝ) - 1) / (E : ℝ) := div_nonneg hE1_nonneg hEpos.le
    calc
      paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) *
          ∑ u ∈ Finset.range T, (η u) ^ 3
          ≤ paramC P.L P.σ b N E ^ 2 * P.ζ ^ 2 / (16 * P.L ^ 2) * (((E : ℝ) - 1) / (E : ℝ)) *
              (paramK P.L P.σ b N ^ 3 / P.σ ^ 2 * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlog_sum (by positivity)
      _ = (paramC P.L P.σ b N E ^ 2 * paramK P.L P.σ b N ^ 3 / (16 * P.L ^ 2 * P.σ ^ 2)) *
            P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
            field_simp [P.hL.ne', P.hσ.ne']
      _ ≤ (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
            gcongr
  -- Lower bound LHS by `(1 / 2) * η (T - 1) * ∑_{t < T} 𝔼‖∇ f(ω̄_t)‖^2`.
  have hlhs_ge :
      (1 / 2 : ℝ) * η (T - 1) *
          ∑ t ∈ Finset.range T, ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          η t * ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := by
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (by norm_num)
    have htle : t ≤ T - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp ht)
    exact mul_le_mul_of_nonneg_right (hη_anti t (T - 1) htle)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  -- Divide by `(1 / 2) * η (T - 1) * T` and apply `two_div_stepSize_mul_T_le`.
  have hηT_pos : 0 < η (T - 1) := hηpos (T - 1)
  have hpref := two_div_stepSize_mul_T_le P.hL P.hσ hb P.hN hE hT
  have hR_nonneg : 0 ≤ (globalObjective P.obj x₀ - P.fStar) + P.σ ^ 2 / (4 * P.L) +
      (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
      (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
    have hf0 : 0 ≤ globalObjective P.obj x₀ - P.fStar := sub_nonneg.mpr (P.lowerBound x₀)
    have hEr0 : 0 ≤ ((E : ℝ) - 1) / (E : ℝ) := div_nonneg hE1_nonneg hEpos.le
    have := P.hL
    positivity
  have havg_le :
      ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
          ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
        (2 / (η (T - 1) * (T : ℝ))) *
          ((globalObjective P.obj x₀ - P.fStar) + P.σ ^ 2 / (4 * P.L) +
            (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
            (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1)) := by
    have hcomb :
        (1 / 2 : ℝ) * η (T - 1) *
            ∑ t ∈ Finset.range T, ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
          (globalObjective P.obj x₀ - P.fStar) + P.σ ^ 2 / (4 * P.L) +
          (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
          (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
      linarith only [hlhs_ge, hweighted_grad, hσ_log, hζ_log]
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 2 / (η (T - 1) * (T : ℝ)) by positivity)
    have hlhs_eq :
        2 / (η (T - 1) * (T : ℝ)) * ((1 / 2 : ℝ) * η (T - 1) *
          ∑ t ∈ Finset.range T, ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ) =
        ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
          ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := by
      field_simp [hηT_pos.ne', hTpos.ne']
    linarith only [hmul, hlhs_eq]
  have hden_pos : (0 : ℝ) < ((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    positivity
  calc
    ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
        ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ
        ≤ (2 / (η (T - 1) * (T : ℝ))) * _ := havg_le
    _ ≤ (32 * P.L * (E : ℝ) / (T : ℝ) +
          2 * P.L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
          ((globalObjective P.obj x₀ - P.fStar) + P.σ ^ 2 / (4 * P.L) +
            (2048 / P.L) * P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
            (2048 / P.L) * P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hpref hR_nonneg
    _ = (32 * P.L * (E : ℝ) / (T : ℝ) +
            2 * P.L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
          (globalObjective P.obj x₀ - P.fStar) +
        (8 * (E : ℝ) / (T : ℝ) +
            1 / (2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)))) *
          P.σ ^ 2 +
        (256 ^ 2 * (E : ℝ) / (T : ℝ) +
            64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
          P.σ ^ 2 * Real.log ((T : ℝ) + 1) +
        (256 ^ 2 * (E : ℝ) / (T : ℝ) +
            64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
          P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) := by
          field_simp [P.hL.ne', hTpos.ne', hden_pos.ne']
          ring

/-! ### Theorem 1 (`main.tex:1278-1295`): Tradeoff Convergence Rate -/

/-- **Theorem 1** (`main.tex:1278-1295`, eq. `eq:Eb`):
Under the local-update / batch-size tradeoff `E ≤ cE (T / N^2)^{v/3}` and
`cB (T / N^2)^{(1 - v)/2} ≤ b` (`cB > 0`, `v : ℝ`), both the time-averaged squared
gradient norm and the best iterate `t < T` satisfy the exact
`O((f(x₀) - f*) / (N^{2v/3} T^{1 - v/3})) + Õ((σ^2 + ζ^2) / (N^{2v/3} T^{1 - v/3}))` bound
with explicit constants. -/
theorem theorem1_convergence_rate (hT : 0 < T) (hb : 0 < b) (hE : 0 < E)
    (P : FedProblem N V Ξ) (x₀ : V) {v cE cB : ℝ} (hcB : 0 < cB)
    (hE_scale : (E : ℝ) ≤ cE * ((T : ℝ) / (N : ℝ) ^ 2) ^ (v / 3))
    (hb_scale : cB * ((T : ℝ) / (N : ℝ) ^ 2) ^ ((1 - v) / 2) ≤ (b : ℝ)) :
    let η := stepSize P.L P.σ b N E
    let β := momentumWeight P.L P.σ b N E
    let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
    let μ := sampleMeasure (T := T) (B := b * E) P.dist
    let r := 1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))
    let bound :=
      (32 * P.L * cE + 2 * P.L * cB ^ (-(2 : ℝ) / 3)) *
          (globalObjective P.obj x₀ - P.fStar) * r +
        ((8 * cE + (1 / 2 : ℝ) * cB ^ (-(2 : ℝ) / 3)) +
          (256 ^ 2 * cE + 64 ^ 2 * cB ^ (-(2 : ℝ) / 3)) * Real.log ((T : ℝ) + 1)) *
          P.σ ^ 2 * r +
        (256 ^ 2 * cE + 64 ^ 2 * cB ^ (-(2 : ℝ) / 3)) * Real.log ((T : ℝ) + 1) *
          P.ζ ^ 2 * r
    (((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
        ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤ bound) ∧
    ∃ t ∈ Finset.range T,
      IsSqEpsStationary μ bound (globalGrad P.grad) (fun ξ ↦ avgIter (st t ξ)) := by
  intro η β st μ r bound
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr P.hN
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hE_rate := rate_term_E_div_T hTpos hNpos hE_scale
  have hb_rate := rate_term_bN_T hTpos hNpos hcB hb_scale
  have hmaster := theorem_convergence_master_bound hT hb hE P x₀
  dsimp only at hmaster
  have hf0 : 0 ≤ globalObjective P.obj x₀ - P.fStar := sub_nonneg.mpr (P.lowerBound x₀)
  have hlog0 : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hEratio_le : ((E : ℝ) - 1) / (E : ℝ) ≤ 1 := by
    rw [div_le_one hEpos]; linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have h1 : 32 * P.L * (E : ℝ) / (T : ℝ) +
      2 * P.L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤
      (32 * P.L * cE + 2 * P.L * cB ^ (-(2 : ℝ) / 3)) * r := by
    have hA : 32 * P.L * (E : ℝ) / (T : ℝ) = 32 * P.L * ((E : ℝ) / (T : ℝ)) := by ring
    have hB : 2 * P.L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) =
        2 * P.L * (1 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) := by
      ring
    rw [hA, hB]
    have h1a := mul_le_mul_of_nonneg_left hE_rate (show 0 ≤ 32 * P.L by have := P.hL; positivity)
    have h1b := mul_le_mul_of_nonneg_left hb_rate (show 0 ≤ 2 * P.L by have := P.hL; positivity)
    have hEq : 32 * P.L * (cE / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
        2 * P.L * (cB ^ (-(2 : ℝ) / 3) / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) =
        (32 * P.L * cE + 2 * P.L * cB ^ (-(2 : ℝ) / 3)) * r := by
      dsimp only [r]; ring
    linarith
  have h2 : 8 * (E : ℝ) / (T : ℝ) +
      1 / (2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) ≤
      (8 * cE + (1 / 2 : ℝ) * cB ^ (-(2 : ℝ) / 3)) * r := by
    have hA : 8 * (E : ℝ) / (T : ℝ) = 8 * ((E : ℝ) / (T : ℝ)) := by ring
    have hB : 1 / (2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) =
        (1 / 2 : ℝ) * (1 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) := by
      ring
    rw [hA, hB]
    have h2a := mul_le_mul_of_nonneg_left hE_rate (by norm_num : (0 : ℝ) ≤ 8)
    have h2b := mul_le_mul_of_nonneg_left hb_rate (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hEq : 8 * (cE / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
        (1 / 2 : ℝ) * (cB ^ (-(2 : ℝ) / 3) / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) =
        (8 * cE + (1 / 2 : ℝ) * cB ^ (-(2 : ℝ) / 3)) * r := by
      dsimp only [r]; ring
    linarith
  have h3 : 256 ^ 2 * (E : ℝ) / (T : ℝ) +
      64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) ≤
      (256 ^ 2 * cE + 64 ^ 2 * cB ^ (-(2 : ℝ) / 3)) * r := by
    have hA : 256 ^ 2 * (E : ℝ) / (T : ℝ) = 256 ^ 2 * ((E : ℝ) / (T : ℝ)) := by ring
    have hB : 64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) =
        64 ^ 2 * (1 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) := by
      ring
    rw [hA, hB]
    have h3a := mul_le_mul_of_nonneg_left hE_rate (by norm_num : (0 : ℝ) ≤ 256 ^ 2)
    have h3b := mul_le_mul_of_nonneg_left hb_rate (by norm_num : (0 : ℝ) ≤ 64 ^ 2)
    have hEq : 256 ^ 2 * (cE / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
        64 ^ 2 * (cB ^ (-(2 : ℝ) / 3) / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) =
        (256 ^ 2 * cE + 64 ^ 2 * cB ^ (-(2 : ℝ) / 3)) * r := by
      dsimp only [r]; ring
    linarith
  have havg : ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
      ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤ bound := by
    have ht1 := mul_le_mul_of_nonneg_right h1 hf0
    have ht2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg P.σ)
    have ht3 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg P.σ) hlog0)
    have ht4 : (256 ^ 2 * (E : ℝ) / (T : ℝ) +
          64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
          P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) ≤
        (256 ^ 2 * cE + 64 ^ 2 * cB ^ (-(2 : ℝ) / 3)) * Real.log ((T : ℝ) + 1) * P.ζ ^ 2 * r := by
      have hpos3 : 0 ≤ 256 ^ 2 * (E : ℝ) / (T : ℝ) +
          64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
        positivity
      have hstep1 : (256 ^ 2 * (E : ℝ) / (T : ℝ) +
            64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
            P.ζ ^ 2 * (((E : ℝ) - 1) / (E : ℝ)) * Real.log ((T : ℝ) + 1) ≤
          (256 ^ 2 * (E : ℝ) / (T : ℝ) +
            64 ^ 2 / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))) *
            P.ζ ^ 2 * 1 * Real.log ((T : ℝ) + 1) := by gcongr
      have hstep2 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg P.ζ) hlog0)
      linarith
    dsimp only [bound]
    linarith [hmaster, ht1, ht2, ht3, ht4]
  refine ⟨havg, ?_⟩
  by_contra hno
  push Not at hno
  have hgt : ∀ t ∈ Finset.range T,
      bound < ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := fun t ht ↦ by
    have h := hno t ht
    rw [isSqEpsStationary_iff] at h
    exact lt_of_not_ge h
  have hsum_gt : (T : ℝ) * bound < ∑ t ∈ Finset.range T,
      ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := by
    have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
    have hlt := Finset.sum_lt_sum_of_nonempty hne hgt
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have havg_gt : bound < ((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
      ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ := by
    have := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hTpos)
    rwa [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul] at this
  linarith

/-! ### Theorem 2 (`main.tex:1332-1363`): Constructive Sample & Communication Complexity -/

/-- Problem-dependent rate constant for `cE = cB = 1` in Theorem 1 / Theorem 2. -/
@[expose]
noncomputable def problemRateConst (P : FedProblem N V Ξ) (x₀ : V) : ℝ :=
  max (34 * P.L * (globalObjective P.obj x₀ - P.fStar) +
      (8 + (1 / 2 : ℝ) + 256 ^ 2 + 64 ^ 2) * P.σ ^ 2 +
      (256 ^ 2 + 64 ^ 2) * P.ζ ^ 2) 1

/-- Positivity of `problemRateConst`. -/
theorem problemRateConst_ge_one (P : FedProblem N V Ξ) (x₀ : V) :
    1 ≤ problemRateConst P x₀ :=
  le_max_right _ _

/-- **Theorem 2 (i)–(iii)** (`main.tex:1332-1363`):
For any `FedProblem N V Ξ`, `x₀ : V`, tradeoff parameter `v ∈ [0, 1]`, and target squared-gradient
accuracy `0 < ε ≤ problemRateConst P x₀ / N^2`, letting `A = problemRateConst P x₀` and
`M = 1 + Real.log (4 * A / ε)`, there exist positive integers `T, E, b` satisfying the tradeoff
scaling `(1 / 2) (T / N^2)^{v/3} ≤ E ≤ (T / N^2)^{v/3}` and
`(T / N^2)^{(1 - v)/2} ≤ b ≤ 2 (T / N^2)^{(1 - v)/2}` such that running `fedMVR` with the
adaptive schedule achieves:
1. **(i) Convergence / `ε`-stationarity**: both the time-averaged squared gradient norm and an
   output iterate `t < T` satisfy `𝔼‖∇ f(ω̄_t)‖^2 ≤ ε` (`IsSqEpsStationary ε`).
2. **(ii) Sample complexity**: each client performs at most
   `40 * N⁻¹ * (4 * A * M)^{3/2} * ε^{-3/2}` (`Õ(N^{-1} ε^{-3/2})`) gradient evaluations, and the
   total system performs at most `40 * (4 * A * M)^{3/2} * ε^{-3/2}` (`Õ(ε^{-3/2})`) gradient
   evaluations.
3. **(iii) Communication complexity**: the total number of communication rounds is at most
   `5 * (4 * A * M) * ε^{-1}` (`Õ(ε^{-1})`). -/
theorem theorem2_convergence_and_complexity (P : FedProblem N V Ξ) (x₀ : V)
    {v ε : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hε0 : 0 < ε)
    (hε_small : ε ≤ problemRateConst P x₀ / (N : ℝ) ^ 2) :
    let A := problemRateConst P x₀
    let M := 1 + Real.log (4 * A / ε)
    ∃ (T E b : ℕ) (_hT : 0 < T) (hE : 0 < E) (_hb : 0 < b),
      let η := stepSize P.L P.σ b N E
      let β := momentumWeight P.L P.σ b N E
      let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
      let μ := sampleMeasure (T := T) (B := b * E) P.dist
      ((1 / 2 : ℝ) * ((T : ℝ) / (N : ℝ) ^ 2) ^ (v / 3) ≤ (E : ℝ) ∧
        (E : ℝ) ≤ ((T : ℝ) / (N : ℝ) ^ 2) ^ (v / 3)) ∧
      (((T : ℝ) / (N : ℝ) ^ 2) ^ ((1 - v) / 2) ≤ (b : ℝ) ∧
        (b : ℝ) ≤ 2 * ((T : ℝ) / (N : ℝ) ^ 2) ^ ((1 - v) / 2)) ∧
      (((T : ℝ)⁻¹) * ∑ t ∈ Finset.range T,
          ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤ ε) ∧
      (∃ t ∈ Finset.range T,
        IsSqEpsStationary μ ε (globalGrad P.grad) (fun ξ ↦ avgIter (st t ξ))) ∧
      ((clientGradEvals T b E : ℝ) ≤
        40 * (N : ℝ)⁻¹ * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2)) ∧
      ((N : ℝ) * (clientGradEvals T b E : ℝ) ≤
        40 * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2)) ∧
      ((commRounds T E : ℝ) ≤ 5 * (4 * A * M) * ε⁻¹) := by
  intro A M
  have hA1 : 1 ≤ A := problemRateConst_ge_one P x₀
  have hApos : 0 < A := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast P.hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h4Aε : 4 ≤ 4 * A / ε := by
    rw [le_div_iff₀ hε0]
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hεA : ε ≤ A := hε_small.trans (div_le_self hApos.le hN2)
    linarith
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    have : 0 ≤ Real.log (4 * A / ε) := Real.log_nonneg (by linarith)
    linarith
  have hMpos : 0 < M := by linarith
  set δ := ε / (4 * A * M)
  have hδpos : 0 < δ := by positivity
  have hδ_le_invN2 : δ ≤ 1 / (N : ℝ) ^ 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hNpos)]
    have h1 : ε * (N : ℝ) ^ 2 ≤ A := (le_div_iff₀ (sq_pos_of_pos hNpos)).mp hε_small
    nlinarith [hApos, hM1]
  have hδ_le1 : δ ≤ 1 := hδ_le_invN2.trans (by
    rw [div_le_one (sq_pos_of_pos hNpos)]; nlinarith)
  have h3v : (3 - v : ℝ) ≠ 0 := by linarith
  have h3v_pos : (0 : ℝ) < 3 - v := by linarith
  set Treal := (N : ℝ) ^ (-(2 * v / (3 - v))) * δ ^ (-(3 / (3 - v)))
  have hTreal_pos : 0 < Treal := by positivity
  have hTreal_ge_N2 : (N : ℝ) ^ 2 ≤ Treal := by
    dsimp only [Treal]
    have hδ_ge : ((N : ℝ) ^ 2) ^ (3 / (3 - v)) ≤ δ ^ (-(3 / (3 - v))) := by
      have hinv : (N : ℝ) ^ 2 ≤ δ⁻¹ := by
        rw [le_inv_comm₀ (sq_pos_of_pos hNpos) hδpos]
        simpa [one_div] using hδ_le_invN2
      calc
        ((N : ℝ) ^ 2) ^ (3 / (3 - v)) ≤ (δ⁻¹) ^ (3 / (3 - v)) :=
          Real.rpow_le_rpow (sq_nonneg _) hinv (by positivity)
        _ = δ ^ (-(3 / (3 - v))) := by rw [Real.inv_rpow hδpos.le, ← Real.rpow_neg hδpos.le]
    have hNpow : (N : ℝ) ^ (-(2 * v / (3 - v))) * ((N : ℝ) ^ 2) ^ (3 / (3 - v)) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      push_cast
      have hexp : -(2 * v / (3 - v)) + 2 * (3 / (3 - v)) = 2 := by field_simp [h3v]; ring
      rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (N : ℝ) ^ 2 = (N : ℝ) ^ (-(2 * v / (3 - v))) * ((N : ℝ) ^ 2) ^ (3 / (3 - v)) := hNpow.symm
      _ ≤ (N : ℝ) ^ (-(2 * v / (3 - v))) * δ ^ (-(3 / (3 - v))) :=
            mul_le_mul_of_nonneg_left hδ_ge (Real.rpow_nonneg hNpos.le _)
  have hTreal_ge1 : 1 ≤ Treal := (show (1 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith).trans hTreal_ge_N2
  have hTreal_le_δ : Treal ≤ δ ^ (-(3 : ℝ) / 2) := by
    dsimp only [Treal]
    have hN_le1 : (N : ℝ) ^ (-(2 * v / (3 - v))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : 0 ≤ 2 * v / (3 - v) := by positivity
        linarith)
    have hδ_pow : δ ^ (-(3 / (3 - v))) ≤ δ ^ (-(3 : ℝ) / 2) := by
      have hexp : -(3 : ℝ) / 2 ≤ -(3 / (3 - v)) := by
        rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ h3v_pos (by norm_num)]
        linarith
      exact Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hexp
    calc
      (N : ℝ) ^ (-(2 * v / (3 - v))) * δ ^ (-(3 / (3 - v)))
          ≤ 1 * δ ^ (-(3 : ℝ) / 2) :=
            mul_le_mul hN_le1 hδ_pow (Real.rpow_nonneg hδpos.le _) zero_le_one
      _ = δ ^ (-(3 : ℝ) / 2) := one_mul _
  -- Construct integer T, E, b.
  let T : ℕ := ⌈Treal⌉₊
  have hTr_ge : Treal ≤ (T : ℝ) := Nat.le_ceil Treal
  have hTr_lt : (T : ℝ) < Treal + 1 := Nat.ceil_lt_add_one hTreal_pos.le
  have hTr_le2 : (T : ℝ) ≤ 2 * Treal := by linarith
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le hTreal_pos hTr_ge
    exact_mod_cast this
  have hT_div_N2_ge1 : 1 ≤ (T : ℝ) / (N : ℝ) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hNpos)]; linarith
  set Ereal := ((T : ℝ) / (N : ℝ) ^ 2) ^ (v / 3)
  set breal := ((T : ℝ) / (N : ℝ) ^ 2) ^ ((1 - v) / 2)
  have hEreal_ge1 : 1 ≤ Ereal := Real.one_le_rpow hT_div_N2_ge1 (by positivity)
  have hbreal_ge1 : 1 ≤ breal := Real.one_le_rpow hT_div_N2_ge1 (by linarith)
  let E : ℕ := ⌊Ereal⌋₊
  let b : ℕ := ⌈breal⌉₊
  have hE_le : (E : ℝ) ≤ Ereal := Nat.floor_le (by linarith)
  have hE_pos : 0 < E := Nat.le_floor (by simpa using hEreal_ge1)
  have hE_ge : (1 / 2 : ℝ) * Ereal ≤ (E : ℝ) := by
    by_cases h2 : 2 ≤ Ereal
    · have := Nat.sub_one_lt_floor Ereal; linarith
    · have h1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE_pos
      linarith
  have hb_ge : breal ≤ (b : ℝ) := Nat.le_ceil breal
  have hb_le : (b : ℝ) ≤ 2 * breal := by
    have := Nat.ceil_lt_add_one (show 0 ≤ breal by linarith); linarith
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by linarith) hb_ge
    exact_mod_cast this
  -- Log bound: 1 + log(T + 1) ≤ 4 * M.
  have hlog_le : 1 + Real.log ((T : ℝ) + 1) ≤ 4 * M := by
    have hT1_le : (T : ℝ) + 1 ≤ 3 * (4 * A * M / ε) ^ ((3 : ℝ) / 2) := by
      have hinvδ : δ ^ (-(3 : ℝ) / 2) = (4 * A * M / ε) ^ ((3 : ℝ) / 2) := by
        dsimp only [δ]
        rw [neg_div, Real.rpow_neg hδpos.le, ← Real.inv_rpow hδpos.le, inv_div]
      linarith [hTr_lt, hTreal_ge1, hTreal_le_δ, hinvδ]
    have hlog_T1 : Real.log ((T : ℝ) + 1) ≤
        Real.log 3 + (3 / 2 : ℝ) * Real.log (4 * A / ε) + (3 / 2 : ℝ) * Real.log M := by
      calc
        Real.log ((T : ℝ) + 1)
            ≤ Real.log (3 * (4 * A * M / ε) ^ ((3 : ℝ) / 2)) :=
              Real.log_le_log (by positivity) hT1_le
        _ = Real.log 3 + (3 / 2 : ℝ) * Real.log (4 * A * M / ε) := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]
        _ = Real.log 3 + (3 / 2 : ℝ) * (Real.log (4 * A / ε) + Real.log M) := by
              have heq : 4 * A * M / ε = (4 * A / ε) * M := by ring
              rw [heq, Real.log_mul (by positivity) hMpos.ne']
        _ = Real.log 3 + (3 / 2 : ℝ) * Real.log (4 * A / ε) + (3 / 2 : ℝ) * Real.log M := by ring
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hlogM : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hMpos
    have hlog4A : Real.log (4 * A / ε) = M - 1 := by dsimp only [M]; ring
    linarith [hlog_T1, hlog3, hlogM, hlog4A, hM1]
  -- Apply Theorem 1 with cE = cB = 1.
  have hthm1 := theorem1_convergence_rate hT_pos hb_pos hE_pos P x₀
    (v := v) (cE := 1) (cB := 1) zero_lt_one
    (by simpa using hE_le) (by simpa using hb_ge)
  dsimp only at hthm1
  -- Show Theorem 1 bound ≤ ε using exact scaling identities.
  have hscale := complexity_scaling_identities hNpos hδpos (by linarith : v ≠ 3)
  dsimp only at hscale
  have hr_le_δ : 1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3)) ≤ δ := by
    have hTpow : Treal ^ (1 - v / 3) ≤ (T : ℝ) ^ (1 - v / 3) :=
      Real.rpow_le_rpow hTreal_pos.le hTr_ge (by linarith)
    calc
      1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))
          ≤ 1 / ((N : ℝ) ^ (2 * v / 3) * Treal ^ (1 - v / 3)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hTpow (Real.rpow_nonneg hNpos.le _))
      _ = δ := hscale.1
  have hbound_le_ε :
      (32 * P.L * 1 + 2 * P.L * (1 : ℝ) ^ (-(2 : ℝ) / 3)) *
          (globalObjective P.obj x₀ - P.fStar) *
          (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
        ((8 * 1 + (1 / 2 : ℝ) * (1 : ℝ) ^ (-(2 : ℝ) / 3)) +
          (256 ^ 2 * 1 + 64 ^ 2 * (1 : ℝ) ^ (-(2 : ℝ) / 3)) * Real.log ((T : ℝ) + 1)) *
          P.σ ^ 2 * (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
        (256 ^ 2 * 1 + 64 ^ 2 * (1 : ℝ) ^ (-(2 : ℝ) / 3)) * Real.log ((T : ℝ) + 1) *
          P.ζ ^ 2 * (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) ≤ ε := by
    simp only [Real.one_rpow, mul_one]
    have hlog0 : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hf0 : 0 ≤ globalObjective P.obj x₀ - P.fStar := sub_nonneg.mpr (P.lowerBound x₀)
    have hA_ge : 34 * P.L * (globalObjective P.obj x₀ - P.fStar) +
        (8 + (1 / 2 : ℝ) + 256 ^ 2 + 64 ^ 2) * P.σ ^ 2 +
        (256 ^ 2 + 64 ^ 2) * P.ζ ^ 2 ≤ A := le_max_left _ _
    have hsum_le :
        (32 * P.L + 2 * P.L) * (globalObjective P.obj x₀ - P.fStar) +
        ((8 + (1 / 2 : ℝ)) + (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1)) * P.σ ^ 2 +
        (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1) * P.ζ ^ 2 ≤
        A * (1 + Real.log ((T : ℝ) + 1)) := by
      have h1log : (1 : ℝ) ≤ 1 + Real.log ((T : ℝ) + 1) := by linarith only [hlog0]
      have h1 : (32 * P.L + 2 * P.L) * (globalObjective P.obj x₀ - P.fStar) ≤
          34 * P.L * (globalObjective P.obj x₀ - P.fStar) * (1 + Real.log ((T : ℝ) + 1)) := by
        have h34 : 0 ≤ 34 * P.L * (globalObjective P.obj x₀ - P.fStar) :=
          mul_nonneg (mul_nonneg (by norm_num) P.hL.le) hf0
        have := mul_le_mul_of_nonneg_left h1log h34
        linarith only [this]
      have h2 : ((8 + (1 / 2 : ℝ)) + (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1)) * P.σ ^ 2 ≤
          (8 + (1 / 2 : ℝ) + 256 ^ 2 + 64 ^ 2) * P.σ ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by
        have hσ2 : 0 ≤ P.σ ^ 2 := sq_nonneg P.σ
        have hmul1 : 0 ≤ (8 + (1 / 2 : ℝ)) * Real.log ((T : ℝ) + 1) * P.σ ^ 2 := by positivity
        have hmul2 : 0 ≤ (256 ^ 2 + 64 ^ 2) * P.σ ^ 2 := by positivity
        linarith only [hmul1, hmul2]
      have h3 : (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1) * P.ζ ^ 2 ≤
          (256 ^ 2 + 64 ^ 2) * P.ζ ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by
        have hζ2 : 0 ≤ (256 ^ 2 + 64 ^ 2) * P.ζ ^ 2 := by positivity
        linarith only [hζ2]
      have h4 := mul_le_mul_of_nonneg_right hA_ge (show 0 ≤ 1 + Real.log ((T : ℝ) + 1) by
        linarith only [hlog0])
      linarith only [h1, h2, h3, h4]
    have hr0 : 0 ≤ 1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3)) := by positivity
    calc
      (32 * P.L + 2 * P.L) * (globalObjective P.obj x₀ - P.fStar) *
            (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
          ((8 + (1 / 2 : ℝ)) + (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1)) *
            P.σ ^ 2 * (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) +
          (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1) * P.ζ ^ 2 *
            (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3)))
          = ((32 * P.L + 2 * P.L) * (globalObjective P.obj x₀ - P.fStar) +
              ((8 + (1 / 2 : ℝ)) + (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1)) * P.σ ^ 2 +
              (256 ^ 2 + 64 ^ 2) * Real.log ((T : ℝ) + 1) * P.ζ ^ 2) *
            (1 / ((N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3))) := by ring
      _ ≤ (A * (1 + Real.log ((T : ℝ) + 1))) * δ :=
            mul_le_mul hsum_le hr_le_δ hr0 (by positivity)
      _ ≤ (A * (4 * M)) * δ := by gcongr
      _ = ε := by dsimp only [δ]; field_simp [hApos.ne', hMpos.ne']
  -- Sample complexity bound.
  have hE_le_T : E ≤ T := by
    have h1 : Ereal ≤ (T : ℝ) := by
      have hdiv : (T : ℝ) / (N : ℝ) ^ 2 ≤ (T : ℝ) :=
        div_le_self (Nat.cast_nonneg T) (by nlinarith)
      have hpow : Ereal ≤ ((T : ℝ) / (N : ℝ) ^ 2) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hT_div_N2_ge1 (by linarith)
      rw [Real.rpow_one] at hpow
      exact hpow.trans hdiv
    exact_mod_cast hE_le.trans h1
  have hgrad_evals : (clientGradEvals T b E : ℝ) ≤
      40 * (N : ℝ)⁻¹ * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
    have hle1 : clientGradEvals T b E ≤ 5 * b * T := by
      have h := clientGradEvals_le T b E hE_pos
      have hbe : b * E ≤ b * T := Nat.mul_le_mul_left b hE_le_T
      calc
        clientGradEvals T b E ≤ b * E + 4 * b * T := h
        _ ≤ b * T + 4 * b * T := Nat.add_le_add_right hbe _
        _ = 5 * b * T := by ring
    have hle1R : (clientGradEvals T b E : ℝ) ≤ 5 * (b : ℝ) * (T : ℝ) := by exact_mod_cast hle1
    have hbT : (b : ℝ) * (T : ℝ) ≤ 8 * ((N : ℝ)⁻¹ * δ ^ (-(3 : ℝ) / 2)) := by
      have hbreal_le : breal ≤ 2 * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) := by
        dsimp only [breal]
        have h1 : (T : ℝ) / (N : ℝ) ^ 2 ≤ 2 * (Treal / (N : ℝ) ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hTr_le2 (sq_nonneg _)
        calc
          ((T : ℝ) / (N : ℝ) ^ 2) ^ ((1 - v) / 2)
              ≤ (2 * (Treal / (N : ℝ) ^ 2)) ^ ((1 - v) / 2) :=
                Real.rpow_le_rpow (by positivity) h1 (by linarith only [hv1])
          _ = 2 ^ ((1 - v) / 2) * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) :=
                Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 ^ (1 : ℝ) * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                    (by linarith only [hv0])) (by positivity)
          _ = 2 * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) := by rw [Real.rpow_one]
      have hb_le4 : (b : ℝ) ≤ 4 * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) := by linarith
      calc
        (b : ℝ) * (T : ℝ)
            ≤ (4 * (Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2)) * (2 * Treal) :=
              mul_le_mul hb_le4 hTr_le2 (Nat.cast_nonneg T) (by positivity)
        _ = 8 * ((Treal / (N : ℝ) ^ 2) ^ ((1 - v) / 2) * Treal) := by ring
        _ = 8 * ((N : ℝ)⁻¹ * δ ^ (-(3 : ℝ) / 2)) := by rw [hscale.2.1]
    have hδpow : δ ^ (-(3 : ℝ) / 2) = (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
      dsimp only [δ]
      rw [neg_div, Real.rpow_neg (by positivity), Real.div_rpow hε0.le (by positivity),
        inv_div, div_eq_mul_inv, Real.rpow_neg hε0.le]
    calc
      (clientGradEvals T b E : ℝ) ≤ 5 * (b : ℝ) * (T : ℝ) := hle1R
      _ = 5 * ((b : ℝ) * (T : ℝ)) := by ring
      _ ≤ 5 * (8 * ((N : ℝ)⁻¹ * δ ^ (-(3 : ℝ) / 2))) := by linarith
      _ = 40 * (N : ℝ)⁻¹ * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
            rw [hδpow]; ring
  have htotal_evals : (N : ℝ) * (clientGradEvals T b E : ℝ) ≤
      40 * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
    calc
      (N : ℝ) * (clientGradEvals T b E : ℝ)
          ≤ (N : ℝ) * (40 * (N : ℝ)⁻¹ * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hgrad_evals hNpos.le
      _ = 40 * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
            field_simp [hNpos.ne']
  -- Communication complexity bound.
  have hcomm_bound : (commRounds T E : ℝ) ≤ 5 * (4 * A * M) * ε⁻¹ := by
    have h1 : (commRounds T E : ℝ) ≤ 1 + (T : ℝ) / (E : ℝ) := by
      have hcr := commRounds_le T E hE_pos
      have hcrR : (commRounds T E : ℝ) ≤ 1 + ((T / E : ℕ) : ℝ) := by exact_mod_cast hcr
      have hdiv : ((T / E : ℕ) : ℝ) ≤ (T : ℝ) / (E : ℝ) :=
        Nat.cast_div_le
      linarith
    have hTE_le : (T : ℝ) / (E : ℝ) ≤ 4 * δ⁻¹ := by
      have hEreal_pos : 0 < Ereal := by linarith only [hEreal_ge1]
      have hTE1 : (T : ℝ) / (E : ℝ) ≤ 2 * ((T : ℝ) / Ereal) := by
        have hinv : ((E : ℝ))⁻¹ ≤ ((1 / 2 : ℝ) * Ereal)⁻¹ :=
          inv_anti₀ (by positivity) hE_ge
        calc
          (T : ℝ) / (E : ℝ) = (T : ℝ) * (E : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (T : ℝ) * ((1 / 2 : ℝ) * Ereal)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg T)
          _ = 2 * ((T : ℝ) / Ereal) := by field_simp [hEreal_pos.ne']
      have hTE2 : (T : ℝ) / Ereal ≤ 2 * (Treal / (Treal / (N : ℝ) ^ 2) ^ (v / 3)) := by
        have hEq : ∀ x : ℝ, 0 < x → x / (x / (N : ℝ) ^ 2) ^ (v / 3) =
            (N : ℝ) ^ (2 * v / 3) * x ^ (1 - v / 3) := fun x hx ↦ by
          rw [Real.div_rpow hx.le (sq_nonneg _), ← Real.rpow_natCast (N : ℝ) 2,
            ← Real.rpow_mul hNpos.le]
          push_cast
          have h23 : (2 : ℝ) * (v / 3) = 2 * v / 3 := by ring
          rw [h23, div_div_eq_mul_div, mul_div_right_comm]
          have hxsub : x / x ^ (v / 3) = x ^ (1 - v / 3) := by
            conv_lhs => lhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx]
          rw [hxsub, mul_comm]
        dsimp only [Ereal]
        rw [hEq (T : ℝ) (Nat.cast_pos.mpr hT_pos), hEq Treal hTreal_pos]
        have hTpow : (T : ℝ) ^ (1 - v / 3) ≤ (2 * Treal) ^ (1 - v / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg T) hTr_le2 (by linarith)
        have h2pow : (2 : ℝ) ^ (1 - v / 3) ≤ 2 := by
          calc
            (2 : ℝ) ^ (1 - v / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        calc
          (N : ℝ) ^ (2 * v / 3) * (T : ℝ) ^ (1 - v / 3)
              ≤ (N : ℝ) ^ (2 * v / 3) * (2 * Treal) ^ (1 - v / 3) :=
                mul_le_mul_of_nonneg_left hTpow (Real.rpow_nonneg hNpos.le _)
          _ = (2 : ℝ) ^ (1 - v / 3) * ((N : ℝ) ^ (2 * v / 3) * Treal ^ (1 - v / 3)) := by
                rw [Real.mul_rpow (by norm_num) hTreal_pos.le]; ring
          _ ≤ 2 * ((N : ℝ) ^ (2 * v / 3) * Treal ^ (1 - v / 3)) :=
                mul_le_mul_of_nonneg_right h2pow (by positivity)
      rw [hscale.2.2.2] at hTE2
      linarith only [hTE1, hTE2]
    have h1_le_invδ : 1 ≤ δ⁻¹ := one_le_inv₀ hδpos |>.mpr hδ_le1
    have hinvδ : δ⁻¹ = (4 * A * M) * ε⁻¹ := by
      dsimp only [δ]; field_simp [hε0.ne', hApos.ne', hMpos.ne']
    linarith only [h1, hTE_le, h1_le_invδ, hinvδ]
  refine ⟨T, E, b, hT_pos, hE_pos, hb_pos, ⟨hE_ge, hE_le⟩, ⟨hb_ge, hb_le⟩,
    hthm1.1.trans hbound_le_ε, ?_, hgrad_evals, htotal_evals, hcomm_bound⟩
  rcases hthm1.2 with ⟨t, ht, hstat⟩
  exact ⟨t, ht, hstat.trans hbound_le_ε⟩

/-! ### Corollary: Unsquared Definition I Stationarity (`main.tex:339`) -/

/-- **Definition I (`main.tex:339`) Corollary**:
Applying `theorem2_convergence_and_complexity` at squared tolerance `ε^2` yields an
`ε`-stationary point in the unsquared norm sense `𝔼‖∇ f(ω̄_t)‖ ≤ ε`, with
per-client sample complexity `Õ(N^{-1} ε^{-3})`, total sample complexity `Õ(ε^{-3})`, and
communication complexity `Õ(ε^{-2})`. -/
theorem theorem2_unsquared_stationarity (P : FedProblem N V Ξ) (x₀ : V)
    {v ε : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hε0 : 0 < ε)
    (hε_small : ε ^ 2 ≤ problemRateConst P x₀ / (N : ℝ) ^ 2) :
    let A := problemRateConst P x₀
    let M := 1 + Real.log (4 * A / ε ^ 2)
    ∃ (T E b : ℕ) (_hT : 0 < T) (hE : 0 < E) (_hb : 0 < b),
      let η := stepSize P.L P.σ b N E
      let β := momentumWeight P.L P.σ b N E
      let st := fun s ξ ↦ fedMVR (T := T) hE P.stochGrad η β x₀ ξ s
      let μ := sampleMeasure (T := T) (B := b * E) P.dist
      (∃ t ∈ Finset.range T, ∫ ξ, ‖globalGrad P.grad (avgIter (st t ξ))‖ ∂μ ≤ ε) ∧
      ((clientGradEvals T b E : ℝ) ≤
        40 * (N : ℝ)⁻¹ * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ))) ∧
      ((N : ℝ) * (clientGradEvals T b E : ℝ) ≤
        40 * (4 * A * M) ^ ((3 : ℝ) / 2) * ε ^ (-(3 : ℝ))) ∧
      ((commRounds T E : ℝ) ≤ 5 * (4 * A * M) * (ε ^ 2)⁻¹) := by
  intro A M
  have _ := P.isProb
  have hres := theorem2_convergence_and_complexity P x₀ hv0 hv1 (sq_pos_of_pos hε0) hε_small
  dsimp only at hres
  rcases hres with ⟨T, E, b, hT, hE, hb, _, _, _, ⟨t, ht, hsq⟩, hgrad, htot, hcomm⟩
  have _ := isProbabilityMeasure_sampleMeasure (T := T) (B := b * E) (D := P.dist)
  have hη0 : ∀ s, 0 ≤ stepSize P.L P.σ b N E s := fun s ↦
    (stepSize_pos P.hL P.hσ hb P.hN E s).le
  have hβ0 : ∀ s, 0 ≤ momentumWeight P.L P.σ b N E s := fun s ↦
    (momentumWeight_pos P.hL P.hσ hb P.hN hE s).le
  have hβ1 : ∀ s, momentumWeight P.L P.σ b N E s ≤ 1 := fun s ↦
    momentumWeight_le_one P.hL P.hσ hb P.hN hE s
  have hgrad_sq_int := (integrable_obj_and_grad_avgIter (T := T) hE hb P hη0 hβ0 hβ1 x₀ t).2
  have hmeas_g : AEStronglyMeasurable
      (fun ξ ↦ ‖globalGrad P.grad (avgIter (fedMVR (T := T) hE P.stochGrad
        (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ ξ t))‖)
      (sampleMeasure (T := T) (B := b * E) P.dist) := by
    have hsm := isLSmooth_globalObjective P.hN P.smooth
    have hms := measurable_fedMVR (T := T) (b := b) hE P.meas_stochGrad
      (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ t
    have hma : Measurable (fun ξ : SampleSpace T N (b * E) Ξ ↦
        avgIter (fedMVR (T := T) hE P.stochGrad
          (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ ξ t)) := by
      simp_rw [avgIter_eq, clientAvg_eq]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ hms.1 i).const_smul _
    exact (((continuous_grad_of_isLSmooth hsm).measurable.comp hma).norm).aestronglyMeasurable
  have hint_g : Integrable
      (fun ξ ↦ ‖globalGrad P.grad (avgIter (fedMVR (T := T) hE P.stochGrad
        (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ ξ t))‖)
      (sampleMeasure (T := T) (B := b * E) P.dist) := by
    refine ((integrable_const (1 : ℝ)).add hgrad_sq_int).mono' hmeas_g
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖globalGrad P.grad (avgIter (fedMVR (T := T) hE P.stochGrad
      (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ ξ t))‖ - 1)]
  have huns : ∫ ξ, ‖globalGrad P.grad (avgIter (fedMVR (T := T) hE P.stochGrad
      (stepSize P.L P.σ b N E) (momentumWeight P.L P.σ b N E) x₀ ξ t))‖
      ∂sampleMeasure (T := T) (B := b * E) P.dist ≤ ε :=
    integral_norm_le_of_isSqEpsStationary hε0.le hint_g hgrad_sq_int hsq
  have hpow : (ε ^ 2) ^ (-(3 : ℝ) / 2) = ε ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε0.le]; norm_num
  rw [hpow] at hgrad htot
  exact ⟨T, E, b, hT, hE, hb, ⟨t, ht, huns⟩, hgrad, htot, hcomm⟩

end ConvergenceProofs

end Papers.arxiv_2412_11660
