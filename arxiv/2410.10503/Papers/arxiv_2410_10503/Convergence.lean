module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2410_10503.Lyapunov

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic SPDHG Expectation Contraction and Epoch-$K$ Convergence

Formalizes the stochastic expectation contraction and epoch-$K$ mean-squared error decay of
single-gate SPDHG under i.i.d. uniform gate sampling (`arXiv:2410.10503v1`, Section 2.2,
`summary.tex:399-400, 405-406`).

## Main declarations

- `integral_spdhgLyapunovEnergy_succ_le`: one-step Bochner-integral contraction
  $\mathbb{E}[\mathcal{E}_{k+1}] \le \theta \, \mathbb{E}[\mathcal{E}_k]$.
- `integral_spdhgLyapunovEnergy_le`: $m$-step Lyapunov energy decay
  $\mathbb{E}[\mathcal{E}_m] \le \theta^m \mathcal{E}_0$.
- `integral_spdhg_epoch_error_le`: epoch-$K$ mean-squared error linear convergence
  $\mathbb{E}[\|(x_{\mathrm{SPDHG}}^{N K}, y_{\mathrm{SPDHG}}^{N K}) - (x^*, y^*)\|^2]
  \le \tilde{C} (\tilde{r}^{\mathrm{SPDHG}}_N)^K$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_10503

section StochasticExpectation

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma integrable_of_fin_history {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N k : ℕ}
    {ξ : ℕ → Ω → Fin N} (hmeas : ∀ m : ℕ, Measurable (ξ m))
    (F : (Fin k → Fin N) → ℝ) :
    Integrable (fun ω ↦ F (fun m : Fin k ↦ ξ m.1 ω)) μ := by
  have hmeas_hist : Measurable (fun ω (m : Fin k) ↦ ξ m.1 ω) :=
    Measurable.of_eval fun m ↦ hmeas m.1
  have hmeas_F : Measurable F := Measurable.of_discrete
  refine Integrable.of_bound (hmeas_F.comp hmeas_hist).aestronglyMeasurable
    (∑ u : Fin k → Fin N, ‖F u‖) (ae_of_all μ fun ω ↦ ?_)
  exact Finset.single_le_sum (fun u _ ↦ norm_nonneg (F u)) (Finset.mem_univ _)

private lemma integral_indicator_mul_fin_history {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N k : ℕ}
    {ξ : ℕ → Ω → Fin N} (hmeas : ∀ m : ℕ, Measurable (ξ m))
    (hunif : ∀ (m : ℕ) (i : Fin N), μ {ω | ξ m ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
    (hindep : IndepFun (ξ k) (fun ω (m : Fin k) ↦ ξ m.1 ω) μ)
    (j : Fin N) (F : (Fin k → Fin N) → ℝ) :
    ∫ ω, ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F (fun m : Fin k ↦ ξ m.1 ω) ∂μ =
      (N : ℝ)⁻¹ * ∫ ω, F (fun m : Fin k ↦ ξ m.1 ω) ∂μ := by
  have hset_meas : MeasurableSet {ω | ξ k ω = j} := hmeas k (measurableSet_singleton j)
  have hind_eq : {ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) =
      ({j} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) ∘ ξ k := by
    ext ω; by_cases hω : ξ k ω = j <;> simp [Set.indicator, hω]
  have hcomp_indep : IndepFun
      (({j} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) ∘ ξ k)
      (F ∘ fun ω (m : Fin k) ↦ ξ m.1 ω) μ :=
    hindep.comp (Measurable.of_discrete) (Measurable.of_discrete)
  have hmul := hcomp_indep.integral_fun_mul_eq_mul_integral
    ((Measurable.of_discrete.comp (hmeas k)).aestronglyMeasurable)
    (integrable_of_fin_history μ hmeas F).aestronglyMeasurable
  dsimp only [Function.comp_apply] at hmul
  have hsub_ind : (fun x ↦ ({j} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) (ξ k x)) =
      {ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : ξ k x = j <;> simp [Set.indicator, hx]
  rw [hind_eq]
  dsimp only [Function.comp_apply]
  rw [hmul, hsub_ind, integral_indicator_const (1 : ℝ) hset_meas,
    smul_eq_mul, mul_one, Measure.real, hunif k j,
    ENNReal.toReal_ofReal (by positivity)]

private lemma integrable_finset_univ_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      have ht_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq]; exact ha_int.add ht_int

private lemma integral_finset_univ_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      have ht_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
        integrable_finset_univ_sum μ t f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have heq1 : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [heq1, integral_add ha_int ht_int, Finset.sum_insert ha,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private noncomputable def histSpdhgState (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) :
    (k : ℕ) → (Fin k → Fin N) → SPDHGState X Y N × PiLp 2 (fun _ : Fin N ↦ Y)
  | 0, _ => (spdhgInit, 0)
  | k + 1, u =>
      let prev := histSpdhgState α A D d σ τ θ k (fun m : Fin k ↦ u m.castSucc)
      let next := spdhgSingleGateStep α A D d σ τ θ (u (Fin.last k)) prev.1
      (next, next.y - prev.1.y)

private lemma histSpdhgState_eq_randomSpdhgIter {Ω : Type*} (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    (σ : Fin N → ℝ≥0) (τ : ℝ≥0) (θ : ℝ) (ξ : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    histSpdhgState α A D d σ τ θ k (fun m : Fin k ↦ ξ m.1 ω) =
      (randomSpdhgIter α A D d σ τ θ ξ k ω, randomSpdhgDualDiff α A D d σ τ θ ξ k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [histSpdhgState, Fin.val_castSucc, Fin.val_last, ih]
      rfl

/-- **One-Step Expectation Contraction of SPDHG Lyapunov Energy** (`summary.tex:399-400`):
along an i.i.d. uniform single-gate schedule `ξ : ℕ → Ω → Fin N`,
$\mathbb{E}[\mathcal{E}_{k+1}] \le \theta \, \mathbb{E}[\mathcal{E}_k]$. -/
theorem integral_spdhgLyapunovEnergy_succ_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖)
    {ξ : ℕ → Ω → Fin N} (hmeas : ∀ m : ℕ, Measurable (ξ m))
    (hunif : ∀ (m : ℕ) (i : Fin N), μ {ω | ξ m ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
    (hindep : ∀ m : ℕ, IndepFun (ξ m) (fun ω (r : Fin m) ↦ ξ r.1 ω) μ) (k : ℕ) :
    let hNpos : 0 < N := by omega
    let θ := spdhgOptimalTheta α hNpos A D
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (k + 1) ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (k + 1) ω) ∂μ ≤
      θ * ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ k ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ k ω) ∂μ := by
  intro hNpos θ τ σ
  let F_j : Fin N → (Fin k → Fin N) → ℝ := fun j u ↦
    let st := histSpdhgState α A D d (fun _ ↦ σ) τ θ k u
    let nxt := spdhgSingleGateStep α A D d (fun _ ↦ σ) τ θ j st.1
    spdhgLyapunovEnergy α A D σ τ xStar yStar nxt (nxt.y - st.1.y)
  let F_cur : (Fin k → Fin N) → ℝ := fun u ↦
    let st := histSpdhgState α A D d (fun _ ↦ σ) τ θ k u
    spdhgLyapunovEnergy α A D σ τ xStar yStar st.1 st.2
  have hpointwise : ∀ ω : Ω,
      spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (k + 1) ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (k + 1) ω) =
      ∑ j : Fin N, ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F_j j (fun m : Fin k ↦ ξ m.1 ω) := by
    intro ω
    rw [Finset.sum_eq_single (ξ k ω)]
    · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem, one_mul]
      dsimp only [F_j]
      rw [histSpdhgState_eq_randomSpdhgIter]
      rfl
    · intro j _ hij
      have hne : ξ k ω ≠ j := hij.symm
      simp [Set.indicator, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint_prod : ∀ j : Fin N,
      Integrable (fun ω ↦ ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F_j j (fun m : Fin k ↦ ξ m.1 ω)) μ := by
    intro j
    have hset_meas : MeasurableSet {ω | ξ k ω = j} := hmeas k (measurableSet_singleton j)
    have hind_meas : Measurable ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hset_meas
    have hhist_meas : Measurable (fun ω (m : Fin k) ↦ ξ m.1 ω) :=
      Measurable.of_eval fun m ↦ hmeas m.1
    have hprod_meas : Measurable (fun ω ↦ ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F_j j (fun m : Fin k ↦ ξ m.1 ω)) :=
      hind_meas.mul ((Measurable.of_discrete (f := F_j j)).comp hhist_meas)
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable
      (∑ u : Fin k → Fin N, ‖F_j j u‖) (ae_of_all μ fun ω ↦ ?_)
    have h1 : ‖({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F_j j (fun m : Fin k ↦ ξ m.1 ω)‖ ≤ ‖F_j j (fun m : Fin k ↦ ξ m.1 ω)‖ := by
      by_cases hω : ξ k ω = j <;> simp [Set.indicator, hω]
    exact h1.trans (Finset.single_le_sum (fun u _ ↦ norm_nonneg (F_j j u)) (Finset.mem_univ _))
  simp_rw [hpointwise]
  rw [integral_finset_univ_sum μ Finset.univ (fun j ω ↦
    ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) * F_j j (fun m : Fin k ↦ ξ m.1 ω))
    (fun j _ ↦ hint_prod j)]
  have heach : ∀ j : Fin N,
      ∫ ω, ({ω | ξ k ω = j}.indicator (fun _ ↦ (1 : ℝ)) ω) *
        F_j j (fun m : Fin k ↦ ξ m.1 ω) ∂μ =
      (N : ℝ)⁻¹ * ∫ ω, F_j j (fun m : Fin k ↦ ξ m.1 ω) ∂μ := fun j ↦
    integral_indicator_mul_fin_history μ hmeas hunif (hindep k) j (F_j j)
  simp_rw [heach, ← Finset.mul_sum,
    ← integral_finset_univ_sum μ Finset.univ (fun j ω ↦ F_j j (fun m : Fin k ↦ ξ m.1 ω))
      (fun j _ ↦ integrable_of_fin_history μ hmeas (F_j j))]
  have hcur_eq : (fun ω ↦ F_cur (fun m : Fin k ↦ ξ m.1 ω)) =
      fun ω ↦ spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ k ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ k ω) := by
    ext ω; dsimp only [F_cur]; rw [histSpdhgState_eq_randomSpdhgIter]
  rw [← hcur_eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    ((integrable_of_fin_history μ hmeas
      (fun u ↦ ∑ j : Fin N, F_j j u)).const_mul _)
    ((integrable_of_fin_history μ hmeas F_cur).const_mul _) fun ω ↦ ?_
  dsimp only [F_j, F_cur]
  rw [histSpdhgState_eq_randomSpdhgIter]
  exact oneStep_spdhgLyapunovEnergy_expectation_le hα hN hs hL
    (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ k ω)
    (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ k ω)
    (randomSpdhgIter_z_eq_sum_adjoint α A D d (fun _ ↦ σ) τ θ ξ k ω)
    (randomSpdhgIter_zBar_sub_z α A D d (fun _ ↦ σ) τ θ ξ k ω)
    (randomSpdhgDualDiff_sparse α hNpos A D d (fun _ ↦ σ) τ θ ξ k ω)

/-- Multi-step expectation decay of `spdhgLyapunovEnergy` at iteration $m$:
$\mathbb{E}[\mathcal{E}_m] \le \theta^m \mathcal{E}_0$. -/
theorem integral_spdhgLyapunovEnergy_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    {A : X →L[ℝ] Y} {D : Fin N → (X →L[ℝ] X)} {d : Fin N → Y}
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖)
    {ξ : ℕ → Ω → Fin N} (hmeas : ∀ m : ℕ, Measurable (ξ m))
    (hunif : ∀ (m : ℕ) (i : Fin N), μ {ω | ξ m ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
    (hindep : ∀ m : ℕ, IndepFun (ξ m) (fun ω (r : Fin m) ↦ ξ r.1 ω) μ) (m : ℕ) :
    let hNpos : 0 < N := by omega
    let θ := spdhgOptimalTheta α hNpos A D
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω) ∂μ ≤
      θ ^ m * spdhgLyapunovEnergy α A D σ τ xStar yStar spdhgInit 0 := by
  intro hNpos θ τ σ
  have hθ_nn : 0 ≤ θ := (spdhgOptimalStepSize_props hα hN hL).1.le
  induction m with
  | zero =>
      simp [randomSpdhgIter_zero]
  | succ m ih =>
      calc ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
              (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω)
              (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω) ∂μ
          ≤ θ * ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
              (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω)
              (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω) ∂μ :=
            integral_spdhgLyapunovEnergy_succ_le μ hα hN hs hL hmeas hunif hindep m
        _ ≤ θ * (θ ^ m * spdhgLyapunovEnergy α A D σ τ xStar yStar spdhgInit 0) :=
            mul_le_mul_of_nonneg_left ih hθ_nn
        _ = θ ^ (m + 1) * spdhgLyapunovEnergy α A D σ τ xStar yStar spdhgInit 0 := by ring

/-- **SPDHG Epoch-$K$ Linear Convergence** (`summary.tex:399-400, 405-406`):
for $N \ge 2$ gates, $\alpha > 0$, and $\|(A_1, \dots, A_N)\| > 0$, there exists $\tilde{C} \ge 0$
such that at every epoch $K \ge 0$ ($N \cdot K$ serial SPDHG iterations),
$\mathbb{E}\bigl[\|(x_{\mathrm{SPDHG}}^{N K}, y_{\mathrm{SPDHG}}^{N K}) - (x^*, y^*)\|^2\bigr]
\le \tilde{C} \, (\tilde{r}^{\mathrm{SPDHG}}_N)^K$ with
$\tilde{r}^{\mathrm{SPDHG}}_N = l(N \kappa^{\mathrm{SPDHG}}_N, N)$. -/
theorem integral_spdhg_epoch_error_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) (d : Fin N → Y)
    {xStar : X} {yStar : PiLp 2 (fun _ : Fin N ↦ Y)}
    (hs : IsMCIRSaddlePoint α A D d xStar yStar) (hL : 0 < ‖stackedGateOp A D‖) :
    let hNpos : 0 < N := by omega
    let θ := spdhgOptimalTheta α hNpos A D
    let τ := spdhgOptimalTau α hNpos A D
    let σ := spdhgOptimalSigma α hNpos A D
    ∃ C_tilde : ℝ, 0 ≤ C_tilde ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {ξ : ℕ → Ω → Fin N} (_ : ∀ m : ℕ, Measurable (ξ m))
        (_ : ∀ (m : ℕ) (i : Fin N), μ {ω | ξ m ω = i} = ENNReal.ofReal ((N : ℝ)⁻¹))
        (_ : ∀ m : ℕ, IndepFun (ξ m) (fun ω (r : Fin m) ↦ ξ r.1 ω) μ)
        (K : ℕ),
        ∫ ω, (‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).x - xStar‖ ^ 2 +
            ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).y - yStar‖ ^ 2) ∂μ ≤
          C_tilde * (spdhgEffEpochRate α hNpos A D) ^ K := by
  intro hNpos θ τ σ
  obtain ⟨hθ_pos, hθ_lt1, hτ_pos, hσ_pos, _, _, _, _⟩ := spdhgOptimalStepSize_props hα hN hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hσ_r : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ_pos
  set E0 : ℝ := spdhgLyapunovEnergy α A D σ τ xStar yStar spdhgInit 0
  have hE0_nn : 0 ≤ E0 :=
    (spdhgLyapunovEnergy_nonneg_and_dual_le hα hN hL xStar yStar spdhgInit 0
      (randomSpdhgDualDiff_sparse α hNpos A D d (fun _ ↦ σ) τ θ (fun _ _ ↦ ⟨0, hNpos⟩) 0
        ())).1
  set wy : ℝ := (N : ℝ) * (1 / (2 * (σ : ℝ)) + (N : ℝ) / 2)
  have hwy_pos : 0 < wy := by positivity
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖gateOp A D i‖ ^ 2) :=
    le_trans (sq_nonneg _)
      (Finset.le_sup' (fun i ↦ ‖gateOp A D i‖ ^ 2) (Finset.mem_univ ⟨0, hNpos⟩))
  set c_dy : ℝ := ((N : ℝ) ^ 2 * (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    fun i ↦ ‖gateOp A D i‖ ^ 2) / (4 * (1 / (2 * (τ : ℝ)) + α)))
  have hcdy_nn : 0 ≤ c_dy := by dsimp only [c_dy]; positivity
  set C_tilde : ℝ := (1 / α + 1 / wy + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * E0
  refine ⟨C_tilde, by dsimp only [C_tilde]; positivity, ?_⟩
  intro Ω _ μ _ ξ hmeas hunif hindep K
  have hrate_pow : (spdhgEffEpochRate α hNpos A D) ^ K = θ ^ (N * K) := by
    rw [← spdhgOptimalTheta_pow_eq_spdhgEffEpochRate, ← pow_mul]
  rw [hrate_pow]
  have hint_E (m : ℕ) :
      Integrable (fun ω ↦ spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω)) μ := by
    let FE : (Fin m → Fin N) → ℝ := fun u ↦
      let st := histSpdhgState α A D d (fun _ ↦ σ) τ θ m u
      spdhgLyapunovEnergy α A D σ τ xStar yStar st.1 st.2
    have heq : (fun ω ↦ spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω)) =
        fun ω ↦ FE (fun r : Fin m ↦ ξ r.1 ω) := by
      ext ω; dsimp only [FE]; rw [histSpdhgState_eq_randomSpdhgIter]
    rw [heq]; exact integrable_of_fin_history μ hmeas FE
  have hint_x (m : ℕ) :
      Integrable (fun ω ↦ ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).x - xStar‖ ^ 2) μ := by
    let Fx : (Fin m → Fin N) → ℝ := fun u ↦
      ‖(histSpdhgState α A D d (fun _ ↦ σ) τ θ m u).1.x - xStar‖ ^ 2
    have heq : (fun ω ↦ ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).x - xStar‖ ^ 2) =
        fun ω ↦ Fx (fun r : Fin m ↦ ξ r.1 ω) := by
      ext ω; dsimp only [Fx]; rw [histSpdhgState_eq_randomSpdhgIter]
    rw [heq]; exact integrable_of_fin_history μ hmeas Fx
  have hint_y (m : ℕ) :
      Integrable (fun ω ↦ ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2) μ := by
    let Fy : (Fin m → Fin N) → ℝ := fun u ↦
      ‖(histSpdhgState α A D d (fun _ ↦ σ) τ θ m u).1.y - yStar‖ ^ 2
    have heq : (fun ω ↦ ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2) =
        fun ω ↦ Fy (fun r : Fin m ↦ ξ r.1 ω) := by
      ext ω; dsimp only [Fy]; rw [histSpdhgState_eq_randomSpdhgIter]
    rw [heq]; exact integrable_of_fin_history μ hmeas Fy
  have hint_dy (m : ℕ) :
      Integrable (fun ω ↦ ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω‖ ^ 2) μ := by
    let Fdy : (Fin m → Fin N) → ℝ := fun u ↦
      ‖(histSpdhgState α A D d (fun _ ↦ σ) τ θ m u).2‖ ^ 2
    have heq : (fun ω ↦ ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω‖ ^ 2) =
        fun ω ↦ Fdy (fun r : Fin m ↦ ξ r.1 ω) := by
      ext ω; dsimp only [Fdy]; rw [histSpdhgState_eq_randomSpdhgIter]
    rw [heq]; exact integrable_of_fin_history μ hmeas Fdy
  have hy_bound (m : ℕ) :
      ∫ ω, ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2 ∂μ ≤
        (1 / wy) * (θ ^ m * E0) := by
    have hpt : ∀ ω : Ω, wy * ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2 ≤
        spdhgLyapunovEnergy α A D σ τ xStar yStar
          (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω)
          (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ m ω) := fun ω ↦
      (spdhgLyapunovEnergy_nonneg_and_dual_le hα hN hL xStar yStar _ _
        (randomSpdhgDualDiff_sparse α hNpos A D d (fun _ ↦ σ) τ θ ξ m ω)).2
    have hint_le : wy * ∫ ω, ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2 ∂μ ≤
        θ ^ m * E0 := by
      rw [← integral_const_mul]
      exact (integral_mono ((hint_y m).const_mul wy) (hint_E m) hpt).trans
        (integral_spdhgLyapunovEnergy_le μ hα hN hs hL hmeas hunif hindep m)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hwy_pos, mul_comm]
    exact hint_le
  have hdy_bound :
      ∫ ω, ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω‖ ^ 2 ∂μ ≤
        2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (N * K) * E0) := by
    cases hNK : N * K with
    | zero =>
        simp only [randomSpdhgDualDiff_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero]
        positivity
    | succ m =>
        have htri : ∀ ω : Ω,
            ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω‖ ^ 2 ≤
              2 * ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω).y - yStar‖ ^ 2 +
                2 * ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ ^ 2 := by
          intro ω
          have hsplit : randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω =
              ((randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω).y - yStar) -
                ((randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar) := by
            rw [randomSpdhgDualDiff_succ]; abel
          have hnorm_le : ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω‖ ≤
              ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω).y - yStar‖ +
                ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖ := by
            rw [hsplit]; exact norm_sub_le _ _
          nlinarith [norm_nonneg (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω),
            norm_nonneg ((randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω).y - yStar),
            norm_nonneg ((randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar),
            sq_nonneg (‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω).y - yStar‖ -
              ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ m ω).y - yStar‖)]
        have hint_step := integral_mono (hint_dy (m + 1))
          (((hint_y (m + 1)).const_mul 2).add ((hint_y m).const_mul 2)) htri
        simp only [Pi.add_apply] at hint_step
        have hsum_int := integral_add ((hint_y (m + 1)).const_mul 2) ((hint_y m).const_mul 2)
        rw [integral_const_mul, integral_const_mul] at hsum_int
        have hm1 := hy_bound (m + 1)
        have hm0 := hy_bound m
        have hpow_rel : θ ^ m = θ⁻¹ * θ ^ (m + 1) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
        calc ∫ ω, ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (m + 1) ω‖ ^ 2 ∂μ
            ≤ 2 * ((1 / wy) * (θ ^ (m + 1) * E0)) + 2 * ((1 / wy) * (θ ^ m * E0)) := by
              linarith
          _ = 2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (m + 1) * E0) := by
              rw [hpow_rel]; ring
  have hx_bound :
      ∫ ω, ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).x - xStar‖ ^ 2 ∂μ ≤
        (1 / α + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * (θ ^ (N * K) * E0) := by
    have hpt : ∀ ω : Ω,
        α * ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).x - xStar‖ ^ 2 ≤
          spdhgLyapunovEnergy α A D σ τ xStar yStar
            (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω)
            (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω) +
          c_dy * ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω‖ ^ 2 := fun ω ↦
      primal_sq_le_spdhgLyapunovEnergy_add hα hN hL xStar yStar _ _
        (randomSpdhgDualDiff_sparse α hNpos A D d (fun _ ↦ σ) τ θ ξ (N * K) ω)
    have hint_le := integral_mono ((hint_x (N * K)).const_mul α)
      ((hint_E (N * K)).add ((hint_dy (N * K)).const_mul c_dy)) hpt
    simp only [Pi.add_apply] at hint_le
    have hsum_int2 := integral_add (hint_E (N * K)) ((hint_dy (N * K)).const_mul c_dy)
    rw [integral_const_mul] at hint_le hsum_int2
    have hE_NK := integral_spdhgLyapunovEnergy_le μ hα hN hs hL hmeas hunif hindep (N * K)
    change ∫ ω, spdhgLyapunovEnergy α A D σ τ xStar yStar
        (randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω)
        (randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω) ∂μ ≤
      θ ^ (N * K) * E0 at hE_NK
    have hcombined :
        α * ∫ ω, ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).x - xStar‖ ^ 2 ∂μ ≤
          (1 + c_dy * 2 * (1 / wy) * (1 + θ⁻¹)) * (θ ^ (N * K) * E0) := by
      have hmul_dy : c_dy * ∫ ω, ‖randomSpdhgDualDiff α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω‖ ^ 2 ∂μ ≤
          c_dy * (2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (N * K) * E0)) :=
        mul_le_mul_of_nonneg_left hdy_bound hcdy_nn
      linarith [show c_dy * (2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (N * K) * E0)) =
        c_dy * 2 * (1 / wy) * (1 + θ⁻¹) * (θ ^ (N * K) * E0) by ring]
    rw [mul_comm, ← le_div_iff₀ hα] at hcombined
    calc ∫ ω, ‖(randomSpdhgIter α A D d (fun _ ↦ σ) τ θ ξ (N * K) ω).x - xStar‖ ^ 2 ∂μ
        ≤ (1 + c_dy * 2 * (1 / wy) * (1 + θ⁻¹)) * (θ ^ (N * K) * E0) / α := hcombined
      _ = (1 / α + (2 * c_dy / α) * (1 / wy) * (1 + θ⁻¹)) * (θ ^ (N * K) * E0) := by
          field_simp [hα.ne']
  rw [integral_add (hint_x (N * K)) (hint_y (N * K))]
  have hy_NK := hy_bound (N * K)
  dsimp only [C_tilde]
  linarith

end StochasticExpectation

end Papers.arxiv_2410_10503
