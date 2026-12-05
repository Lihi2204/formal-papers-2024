module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05545.StochGrad

/-!
# FedProx Iterates, Single-Round Deviation/Divergence, and Step Helpers

Baseline FedProx recursive iterates, causal dependence and `MemLp 2` closure, single-round local
deviation and local divergence bounds (Lemmas A.1 and A.2), and shared per-step stochastic
integration helpers for the strongly convex and nonconvex FedProx convergence analyses in
`arXiv:2410.05545v1` (`appendices/analysis_fedprox.tex`).

## Main declarations
- `fedProxStep`, `fedProxLocalInRound`, `fedProxRoundInit`, `fedProxLocal`, `fedProxAvg`:
  explicit recursive FedProx iterates (`analysis_fedprox.tex` Eqs. 15–16, 20), with causal
  dependence (`dependsOnlyOn_fedProxLocal`, `dependsOnlyOn_fedProxAvg`) and `L²` closure
  (`memLp_two_fedProxLocal`, `memLp_two_fedProxAvg`).
- `norm_sq_recurrence_integral_le`, `fedProx_local_deviation_step_le`,
  `lemma_fedprox_single_round_local_deviation`: Lemma A.1.
- `fedProx_local_divergence_step_le`, `lemma_fedprox_single_round_local_divergence`: Lemma A.2.
- `fedProx_step_L2`, `fedProx_step_noise_ortho_and_var`, `fedProx_weighted_div_dev_step_le`:
  shared per-step `L²`, noise-orthogonality/variance, and weighted divergence/deviation helpers.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Recursive Definition of FedProx Iterates and `L²` / Causal API -/

section FedProxIterates

variable {D C : ℕ} {Ω Ξ : Type*}

/-- Single local FedProx step (`analysis_fedprox.tex` Eq. 15):
`w ↦ (1 - α γ) w + (α γ) w0_round - γ g_i(w, ξ_i)`. -/
noncomputable def fedProxStep (α γ : ℝ) (w0_round : EuclideanSpace ℝ (Fin D))
    (g_i : EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)) (ξ_i : Ξ)
    (w : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (1 - α * γ) • w + (α * γ) • w0_round - γ • g_i w ξ_i

theorem fedProxStep_def (α γ : ℝ) (w0_round : EuclideanSpace ℝ (Fin D))
    (g_i : EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)) (ξ_i : Ξ)
    (w : EuclideanSpace ℝ (Fin D)) :
    fedProxStep α γ w0_round g_i ξ_i w =
      (1 - α * γ) • w + (α * γ) • w0_round - γ • g_i w ξ_i := by rfl

/-- Local FedProx iterates within a single global round starting from `w0_round`. -/
noncomputable def fedProxLocalInRound (α γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) : ℕ → Fin C → Ω → EuclideanSpace ℝ (Fin D)
  | 0, _, ω => w0_round ω
  | k + 1, i, ω => fedProxStep α γ (w0_round ω) (g i) (ξ_round k i ω)
      (fedProxLocalInRound α γ w0_round g ξ_round k i ω)

@[simp]
theorem fedProxLocalInRound_zero (α γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) (i : Fin C) (ω : Ω) :
    fedProxLocalInRound α γ w0_round g ξ_round 0 i ω = w0_round ω := by rfl

@[simp]
theorem fedProxLocalInRound_succ (α γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) (k : ℕ) (i : Fin C) (ω : Ω) :
    fedProxLocalInRound α γ w0_round g ξ_round (k + 1) i ω =
      (1 - α * γ) • fedProxLocalInRound α γ w0_round g ξ_round k i ω + (α * γ) • w0_round ω -
        γ • g i (fedProxLocalInRound α γ w0_round g ξ_round k i ω) (ξ_round k i ω) := by rfl

section ExplicitIterates

variable (p : Fin C → ℝ) (α : ℝ) (γ : ℕ → ℝ) (E : ℕ) (w0 : EuclideanSpace ℝ (Fin D))
  (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
  (ξ : ℕ → ℕ → Fin C → Ω → Ξ)

/-- Initial global FedProx iterate `w̄_{t, 0}` at the start of round `t`. -/
noncomputable def fedProxRoundInit : ℕ → Ω → EuclideanSpace ℝ (Fin D)
  | 0, _ => w0
  | t + 1, ω =>
    ∑ i : Fin C, p i • fedProxLocalInRound α (γ t) (fedProxRoundInit t) g (ξ t) E i ω

@[simp]
theorem fedProxRoundInit_zero (ω : Ω) :
    fedProxRoundInit p α γ E w0 g ξ 0 ω = w0 := by rfl

theorem fedProxRoundInit_succ (t : ℕ) (ω : Ω) :
    fedProxRoundInit p α γ E w0 g ξ (t + 1) ω =
      ∑ i : Fin C, p i • fedProxLocalInRound α (γ t)
        (fedProxRoundInit p α γ E w0 g ξ t) g (ξ t) E i ω := by rfl

/-- Local FedProx iterate `w_{t, k}^i(ω)` at round `t`, step `k`, client `i`. -/
noncomputable def fedProxLocal (t k : ℕ) (i : Fin C) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  fedProxLocalInRound α (γ t) (fedProxRoundInit p α γ E w0 g ξ t) g (ξ t) k i ω

/-- Weighted global average FedProx iterate `w̄_{t, k}(ω) = ∑ i, p_i w_{t, k}^i(ω)`. -/
noncomputable def fedProxAvg (t k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  ∑ i : Fin C, p i • fedProxLocal p α γ E w0 g ξ t k i ω

theorem fedProxAvg_def (t k : ℕ) (ω : Ω) :
    fedProxAvg p α γ E w0 g ξ t k ω =
      ∑ i : Fin C, p i • fedProxLocal p α γ E w0 g ξ t k i ω := by rfl

@[simp]
theorem fedProxLocal_zero (t : ℕ) (i : Fin C) (ω : Ω) :
    fedProxLocal p α γ E w0 g ξ t 0 i ω = fedProxRoundInit p α γ E w0 g ξ t ω := by rfl

theorem fedProxLocal_succ (t k : ℕ) (i : Fin C) (ω : Ω) :
    fedProxLocal p α γ E w0 g ξ t (k + 1) i ω =
      (1 - α * γ t) • fedProxLocal p α γ E w0 g ξ t k i ω +
        (α * γ t) • fedProxRoundInit p α γ E w0 g ξ t ω -
        γ t • g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω) := by rfl

theorem fedProxRoundInit_succ_eq_avg_end (t : ℕ) (ω : Ω) :
    fedProxRoundInit p α γ E w0 g ξ (t + 1) ω = fedProxAvg p α γ E w0 g ξ t E ω := by rfl

theorem fedProxAvg_succ (t k : ℕ) (ω : Ω) :
    fedProxAvg p α γ E w0 g ξ t (k + 1) ω =
      (1 - α * γ t) • fedProxAvg p α γ E w0 g ξ t k ω +
        (α * γ t) • fedProxAvg p α γ E w0 g ξ t 0 ω -
        γ t • ∑ i : Fin C, p i • g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω) := by
  simp only [fedProxAvg_def, fedProxLocal_succ, fedProxLocal_zero, smul_sub, smul_add,
    smul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

end ExplicitIterates

theorem fedProxAvg_zero {p : Fin C → ℝ} (hsum : ∑ i : Fin C, p i = 1) (α : ℝ) (γ : ℕ → ℝ)
    (E : ℕ) (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t : ℕ) (ω : Ω) :
    fedProxAvg p α γ E w0 g ξ t 0 ω = fedProxRoundInit p α γ E w0 g ξ t ω := by
  simp only [fedProxAvg_def, fedProxLocal_zero, ← Finset.sum_smul, hsum, one_smul]

theorem fedProxLocal_zero_eq_avg_zero {p : Fin C → ℝ} (hsum : ∑ i : Fin C, p i = 1) (α : ℝ)
    (γ : ℕ → ℝ) (E : ℕ) (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t : ℕ) (i : Fin C) (ω : Ω) :
    fedProxLocal p α γ E w0 g ξ t 0 i ω = fedProxAvg p α γ E w0 g ξ t 0 ω := by
  rw [fedProxLocal_zero, fedProxAvg_zero hsum]

section CausalAndL2

variable [MeasurableSpace Ξ]

private theorem dependsOnlyOn_fedProxLocalInRound {ξ : ℕ → ℕ → Fin C → Ω → Ξ} {t E : ℕ}
    {α γ : ℝ} {w0_round : Ω → EuclideanSpace ℝ (Fin D)}
    (hw0 : DependsOnlyOn ξ (pastIndices C E t 0) w0_round)
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i))) (k : ℕ) (i : Fin C) :
    DependsOnlyOn ξ (pastIndices C E t k)
      (fedProxLocalInRound α γ w0_round g (ξ t) k i) := by
  induction k with
  | zero => exact hw0
  | succ k ih =>
    have hprev := ih.mono (pastIndices_subset_succ_step C E t k)
    have hξk : DependsOnlyOn ξ (pastIndices C E t (k + 1)) (ξ t k i) :=
      dependsOnlyOn_coord ξ (mem_pastIndices.mpr (Or.inr ⟨rfl, Nat.lt_succ_self k⟩))
    rw [show fedProxLocalInRound α γ w0_round g (ξ t) (k + 1) i = _ from
      funext (fedProxLocalInRound_succ α γ w0_round g (ξ t) k i)]
    exact ((hprev.const_smul (1 - α * γ)).add
      ((hw0.mono (pastIndices_mono_round C E t t (k + 1) le_rfl)).const_smul (α * γ))).sub
      (((hprev.prodMk hξk).comp (hg_meas i)).const_smul γ)

theorem dependsOnlyOn_fedProxRoundInit (p : Fin C → ℝ) (α : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t : ℕ) :
    DependsOnlyOn ξ (pastIndices C E t 0) (fedProxRoundInit p α γ E w0 g ξ t) := by
  induction t with
  | zero => exact dependsOnlyOn_const ξ (pastIndices C E 0 0) w0
  | succ t ih =>
    rw [show fedProxRoundInit p α γ E w0 g ξ (t + 1) = _ from
      funext (fedProxRoundInit_succ p α γ E w0 g ξ t)]
    exact DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
      ((dependsOnlyOn_fedProxLocalInRound ih hg_meas E i).mono
        (pastIndices_subset_succ_round C E t E le_rfl)).const_smul (p i)

theorem dependsOnlyOn_fedProxLocal (p : Fin C → ℝ) (α : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i))) (ξ : ℕ → ℕ → Fin C → Ω → Ξ)
    (t k : ℕ) (i : Fin C) :
    DependsOnlyOn ξ (pastIndices C E t k) (fedProxLocal p α γ E w0 g ξ t k i) :=
  dependsOnlyOn_fedProxLocalInRound
    (dependsOnlyOn_fedProxRoundInit p α γ E w0 hg_meas ξ t) hg_meas k i

theorem dependsOnlyOn_fedProxAvg (p : Fin C → ℝ) (α : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i))) (ξ : ℕ → ℕ → Fin C → Ω → Ξ)
    (t k : ℕ) : DependsOnlyOn ξ (pastIndices C E t k) (fedProxAvg p α γ E w0 g ξ t k) :=
  DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
    (dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i).const_smul (p i)

private theorem memLp_two_fedProxLocal_step [MeasurableSpace Ω] {ℙ : Measure Ω}
    {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E : ℕ} {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    {t K : ℕ} (hw0 : MemLp (fedProxRoundInit p α γ E w0 g ξ t) 2 ℙ)
    (hg_L2 : ∀ k' < K, ∀ i, Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t k' i ω) (ξ t k' i ω)‖ ^ 2) ℙ)
    {k : ℕ} (hk : k ≤ K) (i : Fin C) :
    MemLp (fedProxLocal p α γ E w0 g ξ t k i) 2 ℙ := by
  induction k with
  | zero => exact hw0
  | succ k ih =>
    have hg_mem := memLp_two_of_integrable_norm_sq ((hg_meas i).comp
      (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i).measurable hξ_meas).prodMk
        (hξ_meas t k i))).aestronglyMeasurable (hg_L2 k hk i)
    rw [show fedProxLocal p α γ E w0 g ξ t (k + 1) i = _ from
      funext (fedProxLocal_succ p α γ E w0 g ξ t k i)]
    exact (((ih (Nat.le_of_lt hk)).const_smul (1 - α * γ t)).add
      (hw0.const_smul (α * γ t))).sub (hg_mem.const_smul (γ t))

theorem memLp_two_fedProxRoundInit [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E : ℕ} {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i)) {t : ℕ}
    (hg_L2 : ∀ t' < t, ∀ k' < E, ∀ i, Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (fedProxRoundInit p α γ E w0 g ξ t) 2 ℙ := by
  induction t with
  | zero => exact memLp_const w0
  | succ t ih =>
    rw [show fedProxRoundInit p α γ E w0 g ξ (t + 1) = _ from
      funext (fedProxRoundInit_succ_eq_avg_end p α γ E w0 g ξ t),
      show fedProxAvg p α γ E w0 g ξ t E = _ from funext (fedProxAvg_def p α γ E w0 g ξ t E)]
    exact memLp_two_finsetSum Finset.univ fun i _ ↦ (memLp_two_fedProxLocal_step hg_meas
      hξ_meas (ih fun t' ht' k' hk' j ↦ hg_L2 t' (Nat.lt_succ_of_lt ht') k' hk' j)
      (hg_L2 t (Nat.lt_succ_self t)) le_rfl i).const_smul (p i)

theorem memLp_two_fedProxLocal [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E : ℕ} {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i)) {t k : ℕ}
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (i : Fin C) : MemLp (fedProxLocal p α γ E w0 g ξ t k i) 2 ℙ :=
  memLp_two_fedProxLocal_step hg_meas hξ_meas
    (memLp_two_fedProxRoundInit hg_meas hξ_meas fun t' ht' k' hk' j ↦
      hg_L2 t' k' j (.inl ⟨ht', hk'⟩))
    (fun k' hk' j ↦ hg_L2 t k' j (.inr ⟨rfl, hk'⟩)) le_rfl i

theorem memLp_two_fedProxAvg [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E : ℕ} {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i)) {t k : ℕ}
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (fedProxAvg p α γ E w0 g ξ t k) 2 ℙ :=
  memLp_two_finsetSum Finset.univ fun i _ ↦
    (memLp_two_fedProxLocal hg_meas hξ_meas hg_L2 i).const_smul (p i)

end CausalAndL2

end FedProxIterates

/-! ### 2. Single-Round Local Deviation and Local Divergence (Lemmas A.1 and A.2) -/

section FedProxDeviationDivergence

variable {D C : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω}

/-- Squared-norm expectation bound for a damped linear recurrence `d_{m+1} = (1 - c) d_m - γ v_m`
with `d_0 = 0` and `0 ≤ c ≤ 1`. -/
theorem norm_sq_recurrence_integral_le (c γ : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (d v : ℕ → Ω → EuclideanSpace ℝ (Fin D)) (hd0 : ∀ ω, d 0 ω = 0)
    (hd_step : ∀ m ω, d (m + 1) ω = (1 - c) • d m ω - γ • v m ω) (k : ℕ)
    (hv_meas : ∀ m < k, Measurable (v m))
    (hv_L2 : ∀ m < k, Integrable (fun ω ↦ ‖v m ω‖ ^ 2) ℙ) :
    Integrable (fun ω ↦ ‖d k ω‖ ^ 2) ℙ ∧
      ∫ ω, ‖d k ω‖ ^ 2 ∂ℙ ≤ γ ^ 2 * (k : ℝ) * ∑ m ∈ Finset.range k, ∫ ω, ‖v m ω‖ ^ 2 ∂ℙ := by
  have hformula : ∀ n ω, d n ω = (-γ) • ∑ m ∈ Finset.range n, (1 - c) ^ (n - 1 - m) • v m ω :=
    fun n ω ↦ by
    induction n with
    | zero => simp [hd0 ω]
    | succ n ih =>
      have hcong :
          ∑ m ∈ Finset.range n, (1 - c) • ((-γ) • ((1 - c) ^ (n - 1 - m) • v m ω)) =
            ∑ m ∈ Finset.range n, (-γ) • ((1 - c) ^ (n + 1 - 1 - m) • v m ω) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have := mem_range.mp hm
          rw [show n + 1 - 1 - m = (n - 1 - m) + 1 by omega, pow_succ', smul_smul, smul_smul,
            smul_smul, mul_comm (1 - c), mul_assoc]
      rw [hd_step n ω, ih, Finset.sum_range_succ, Finset.smul_sum, Finset.smul_sum, hcong,
        ← Finset.smul_sum, show n + 1 - 1 - n = 0 by omega, pow_zero, one_smul]
      simp only [smul_add, neg_smul, sub_eq_add_neg]
  have ha_b : ∀ m, 0 ≤ (1 - c) ^ m ∧ (1 - c) ^ m ≤ 1 := fun m ↦
    ⟨pow_nonneg (sub_nonneg.mpr hc1) m, pow_le_one₀ (sub_nonneg.mpr hc1) (by linarith)⟩
  have hpt : ∀ ω, ‖d k ω‖ ^ 2 ≤ γ ^ 2 * (k : ℝ) * ∑ m ∈ Finset.range k, ‖v m ω‖ ^ 2 :=
    fun ω ↦ by
    rw [hformula k ω, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hcs := norm_sq_weighted_sum_le_mul (Finset.range k)
      (fun m ↦ (1 - c) ^ (k - 1 - m)) (fun m ↦ v m ω) fun m _ ↦ (ha_b _).1
    have hs1 : ∑ m ∈ Finset.range k, (1 - c) ^ (k - 1 - m) ≤ (k : ℝ) :=
      (Finset.sum_le_sum fun m _ ↦ (ha_b (k - 1 - m)).2).trans_eq (by simp)
    have hs2 := Finset.sum_le_sum (s := Finset.range k)
      fun m _ ↦ mul_le_of_le_one_left (sq_nonneg ‖v m ω‖) (ha_b (k - 1 - m)).2
    have hsnn : 0 ≤ ∑ m ∈ Finset.range k, (1 - c) ^ (k - 1 - m) * ‖v m ω‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (ha_b _).1 (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul hs1 hs2 hsnn (Nat.cast_nonneg k))) (sq_nonneg γ)).trans_eq (by ring)
  have hd_meas : ∀ m ≤ k, Measurable (d m) := fun m ↦ by
    induction m with
    | zero => intro _; rw [show d 0 = 0 from funext hd0]; exact measurable_const
    | succ m ih =>
      intro hm
      rw [show d (m + 1) = _ from funext (hd_step m)]
      exact ((ih (Nat.le_of_lt hm)).const_smul (1 - c)).sub ((hv_meas m hm).const_smul γ)
  have hrhs_int : Integrable (fun ω ↦ γ ^ 2 * (k : ℝ) * ∑ m ∈ Finset.range k, ‖v m ω‖ ^ 2) ℙ :=
    (integrable_finsetSum _ fun m hm ↦ hv_L2 m (mem_range.mp hm)).const_mul _
  have hd_int : Integrable (fun ω ↦ ‖d k ω‖ ^ 2) ℙ :=
    hrhs_int.mono' ((hd_meas k le_rfl).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hd_int, (integral_mono hd_int hrhs_int hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun m hm ↦ hv_L2 m (mem_range.mp hm)]

/-- Per-step form of **Lemma A.1** (`analysis_fedprox.tex` L25–59):
`𝔼‖w_{t, k}^i - w̄_{t, 0}‖² ≤ γ_t² k² G²`. -/
theorem fedProx_local_deviation_step_le {p : Fin C → ℝ} (hsum : ∑ j : Fin C, p j = 1)
    {α G : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hα : 0 < α) (hγ0 : 0 ≤ γ t) (hγ1 : γ t ≤ 1 / α)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ j, Measurable (Function.uncurry (g j)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' j, Measurable (ξ t' k' j)) (i : Fin C)
    (hg_L2 : ∀ m < k, Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ)
    (hG : ∀ m < k, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖fedProxLocal p α γ E w0 g ξ t k i ω - fedProxAvg p α γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤
      (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 := by
  let d := fun m ω ↦ fedProxLocal p α γ E w0 g ξ t m i ω - fedProxRoundInit p α γ E w0 g ξ t ω
  let v := fun m ω ↦ g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)
  have hc1 : α * γ t ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ1 hα.le).trans_eq (by rw [mul_one_div, div_self hα.ne'])
  have hrec := (norm_sq_recurrence_integral_le (α * γ t) (γ t) (mul_nonneg hα.le hγ0) hc1 d v
    (fun ω ↦ by dsimp only [d]; rw [fedProxLocal_zero, sub_self])
    (fun m ω ↦ by dsimp only [d, v]; rw [fedProxLocal_succ, smul_sub]; module) k
    (fun m _ ↦ (hg_meas i).comp
      (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t m i).measurable hξ_meas).prodMk
        (hξ_meas t m i))) hg_L2).2
  have hsum_le : ∑ m ∈ Finset.range k, ∫ ω, ‖v m ω‖ ^ 2 ∂ℙ ≤ (k : ℝ) * G ^ 2 :=
    (Finset.sum_le_sum fun m hm ↦ hG m (mem_range.mp hm)).trans_eq (by simp [nsmul_eq_mul])
  simp_rw [fedProxAvg_zero hsum]
  exact (hrec.trans (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))).trans_eq (by ring)

/-- **Lemma A.1** (`analysis_fedprox.tex`, `lemma:single_round_local_deviation`):
`𝔼‖w_{t, k}^i - w̄_{t, 0}‖² ≤ γ_t² E² G²` for `k ≤ E`. -/
theorem lemma_fedprox_single_round_local_deviation {p : Fin C → ℝ}
    (hsum : ∑ j : Fin C, p j = 1) {α G : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    (hα : 0 < α) (hγ0 : 0 ≤ γ t) (hγ1 : γ t ≤ 1 / α) (hk : k ≤ E)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ j, Measurable (Function.uncurry (g j)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' j, Measurable (ξ t' k' j)) (i : Fin C)
    (hg_L2 : ∀ m < k, Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ)
    (hG : ∀ m < k, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖fedProxLocal p α γ E w0 g ξ t k i ω - fedProxAvg p α γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤
      (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
  have hk_le : (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2
  have h2 := mul_le_mul_of_nonneg_left hk_le (mul_nonneg (sq_nonneg (γ t)) (sq_nonneg G))
  linarith [fedProx_local_deviation_step_le hsum hα hγ0 hγ1 w0 hg_meas hξ_meas i hg_L2 hG]

/-- Per-step form of **Lemma A.2** (`analysis_fedprox.tex` L63–106):
`𝔼‖w̄_{t, k} - w_{t, k}^i‖² ≤ 4 γ_t² k² G²`. -/
theorem fedProx_local_divergence_step_le {p : Fin C → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin C, p j = 1)
    {α G : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hα : 0 < α) (hγ0 : 0 ≤ γ t) (hγ1 : γ t ≤ 1 / α)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ j, Measurable (Function.uncurry (g j)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' j, Measurable (ξ t' k' j)) (i : Fin C)
    (hg_L2 : ∀ m < k, ∀ j, Integrable (fun ω ↦
      ‖g j (fedProxLocal p α γ E w0 g ξ t m j ω) (ξ t m j ω)‖ ^ 2) ℙ)
    (hG : ∀ m < k, ∀ j, ∫ ω,
      ‖g j (fedProxLocal p α γ E w0 g ξ t m j ω) (ξ t m j ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖fedProxAvg p α γ E w0 g ξ t k ω - fedProxLocal p α γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
      4 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 := by
  let wloc := fedProxLocal p α γ E w0 g ξ t
  have hc1 : α * γ t ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ1 hα.le).trans_eq (by rw [mul_one_div, div_self hα.ne'])
  have hpair_full : ∀ j : Fin C, Integrable (fun ω ↦ ‖wloc k j ω - wloc k i ω‖ ^ 2) ℙ ∧
      ∫ ω, ‖wloc k j ω - wloc k i ω‖ ^ 2 ∂ℙ ≤ 4 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 :=
    fun j ↦ by
    let d := fun m ω ↦ wloc m j ω - wloc m i ω
    let v := fun m ω ↦ g j (wloc m j ω) (ξ t m j ω) - g i (wloc m i ω) (ξ t m i ω)
    have hv_meas : ∀ m < k, Measurable (v m) := fun m _ ↦
      ((hg_meas j).comp (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t m j).measurable
        hξ_meas).prodMk (hξ_meas t m j))).sub ((hg_meas i).comp
        (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t m i).measurable hξ_meas).prodMk
          (hξ_meas t m i)))
    have hdom : ∀ m < k, Integrable (fun ω ↦
        2 * ‖g j (wloc m j ω) (ξ t m j ω)‖ ^ 2 +
          2 * ‖g i (wloc m i ω) (ξ t m i ω)‖ ^ 2) ℙ :=
      fun m hm ↦ ((hg_L2 m hm j).const_mul 2).add ((hg_L2 m hm i).const_mul 2)
    have hv_L2 : ∀ m < k, Integrable (fun ω ↦ ‖v m ω‖ ^ 2) ℙ := fun m hm ↦
      (hdom m hm).mono' ((hv_meas m hm).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact norm_sub_sq_le_two_mul_add _ _)
    have hv_int_le : ∀ m < k, ∫ ω, ‖v m ω‖ ^ 2 ∂ℙ ≤ 4 * G ^ 2 := fun m hm ↦ by
      have hm1 := integral_mono (hv_L2 m hm) (hdom m hm) fun ω ↦ norm_sub_sq_le_two_mul_add _ _
      rw [integral_add ((hg_L2 m hm j).const_mul 2) ((hg_L2 m hm i).const_mul 2),
        integral_const_mul, integral_const_mul] at hm1
      linarith [hG m hm j, hG m hm i]
    obtain ⟨hd_int, hrec⟩ := norm_sq_recurrence_integral_le (α * γ t) (γ t)
      (mul_nonneg hα.le hγ0) hc1 d v
      (fun ω ↦ by dsimp only [d, wloc]; rw [fedProxLocal_zero, fedProxLocal_zero, sub_self])
      (fun m ω ↦ by
        dsimp only [d, v, wloc]; rw [fedProxLocal_succ, fedProxLocal_succ]; module)
      k hv_meas hv_L2
    have hsum_le : ∑ m ∈ Finset.range k, ∫ ω, ‖v m ω‖ ^ 2 ∂ℙ ≤ (k : ℝ) * (4 * G ^ 2) :=
      (Finset.sum_le_sum fun m hm ↦ hv_int_le m (mem_range.mp hm)).trans_eq
        (by simp [nsmul_eq_mul])
    exact ⟨hd_int, (hrec.trans (mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))).trans_eq (by ring)⟩
  have hjensen : ∀ ω, ‖fedProxAvg p α γ E w0 g ξ t k ω - wloc k i ω‖ ^ 2 ≤
      ∑ j : Fin C, p j * ‖wloc k j ω - wloc k i ω‖ ^ 2 := fun ω ↦ by
    have h1 : wloc k i ω = ∑ j : Fin C, p j • wloc k i ω := by
      rw [← Finset.sum_smul, hsum, one_smul]
    have hdiff : fedProxAvg p α γ E w0 g ξ t k ω - wloc k i ω =
        ∑ j : Fin C, p j • (wloc k j ω - wloc k i ω) := by
      rw [fedProxAvg_def]
      conv_lhs => rhs; rw [h1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    rw [hdiff]
    exact norm_sq_convex_sum_le Finset.univ p _ (fun j _ ↦ hp j) hsum
  have hlhs_meas : Measurable (fun ω ↦ fedProxAvg p α γ E w0 g ξ t k ω - wloc k i ω) :=
    ((dependsOnlyOn_fedProxAvg p α γ E w0 hg_meas ξ t k).measurable hξ_meas).sub
      ((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i).measurable hξ_meas)
  have hrhs_int : Integrable (fun ω ↦ ∑ j : Fin C, p j * ‖wloc k j ω - wloc k i ω‖ ^ 2) ℙ :=
    integrable_finsetSum _ fun j _ ↦ (hpair_full j).1.const_mul _
  have hlhs_int : Integrable (fun ω ↦ ‖fedProxAvg p α γ E w0 g ξ t k ω - wloc k i ω‖ ^ 2) ℙ :=
    hrhs_int.mono' (hlhs_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hjensen ω)
  exact (integral_mono hlhs_int hrhs_int hjensen).trans
    (integral_weighted_le Finset.univ p (fun j _ ↦ hp j) hsum
      (fun j _ ↦ (hpair_full j).1) (fun j _ ↦ (hpair_full j).2))

/-- **Lemma A.2** (`analysis_fedprox.tex`, `lemma:single_round_local_divergence`):
`𝔼‖w̄_{t, k} - w_{t, k}^i‖² ≤ 4 γ_t² E² G²` for `k ≤ E`. -/
theorem lemma_fedprox_single_round_local_divergence {p : Fin C → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin C, p j = 1)
    {α G : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hα : 0 < α) (hγ0 : 0 ≤ γ t) (hγ1 : γ t ≤ 1 / α)
    (hk : k ≤ E) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ j, Measurable (Function.uncurry (g j)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' j, Measurable (ξ t' k' j)) (i : Fin C)
    (hg_L2 : ∀ m < k, ∀ j, Integrable (fun ω ↦
      ‖g j (fedProxLocal p α γ E w0 g ξ t m j ω) (ξ t m j ω)‖ ^ 2) ℙ)
    (hG : ∀ m < k, ∀ j, ∫ ω,
      ‖g j (fedProxLocal p α γ E w0 g ξ t m j ω) (ξ t m j ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖fedProxAvg p α γ E w0 g ξ t k ω - fedProxLocal p α γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
      4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
  have hk_le : (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2
  have h2 := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 4 * (γ t) ^ 2 * G ^ 2)
  linarith [fedProx_local_divergence_step_le hp hsum hα hγ0 hγ1 w0 hg_meas hξ_meas i hg_L2 hG]

end FedProxDeviationDivergence

/-! ### 3. Shared Per-Step Probabilistic Noise and Integration Helpers -/

section SharedStochHelpers

variable {D C : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- `MemLp 2` closure for the FedProx iterates at step `k < E` within round `t`. -/
theorem fedProx_step_L2 {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hk : k < E)
    {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (fedProxAvg p α γ E w0 g ξ t k) 2 ℙ ∧ MemLp (fedProxAvg p α γ E w0 g ξ t 0) 2 ℙ ∧
      MemLp (fedProxAvg p α γ E w0 g ξ t (k + 1)) 2 ℙ ∧
      (∀ i, MemLp (fedProxLocal p α γ E w0 g ξ t k i) 2 ℙ) := by
  have h_k : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ :=
    fun t' k' i h ↦ hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans hk⟩)
  exact ⟨memLp_two_fedProxAvg hg_meas hξ_meas h_k,
    memLp_two_fedProxAvg hg_meas hξ_meas fun t' k' i h ↦
      hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans (by omega)⟩),
    memLp_two_fedProxAvg hg_meas hξ_meas fun t' k' i h ↦
      hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', lt_of_lt_of_le hk' hk⟩),
    fun i ↦ memLp_two_fedProxLocal hg_meas hξ_meas h_k i⟩

/-- Per-step `MemLp 2`, zero-mean cross inner product, and weighted variance bound
`weightSqSum p * σ²` for the aggregated FedProx stochastic gradient noise. -/
theorem fedProx_step_noise_ortho_and_var {L σ : ℝ}
    {p : Fin C → ℝ} {α : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ i, Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω)‖ ^ 2) ℙ)
    (hw_L2 : ∀ i, MemLp (fedProxLocal p α γ E w0 g ξ t k i) 2 ℙ)
    {U : Ω → EuclideanSpace ℝ (Fin D)}
    (hU_dep : DependsOnlyOn ξ (pastIndices C E t k) U) (hU_L2 : MemLp U 2 ℙ) :
    let e_noise : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦
      ∑ i : Fin C, p i • (g i (fedProxLocal p α γ E w0 g ξ t k i ω) (ξ t k i ω) -
        gradient (f i) (fedProxLocal p α γ E w0 g ξ t k i ω))
    MemLp e_noise 2 ℙ ∧ (∫ ω, ⟪U ω, e_noise ω⟫ ∂ℙ = 0) ∧
      (∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ ≤ weightSqSum p * σ ^ 2) := by
  intro e_noise
  let wloc := fedProxLocal p α γ E w0 g ξ t k
  have he_i : ∀ i : Fin C, MemLp (fun ω ↦
      g i (wloc i ω) (ξ t k i ω) - gradient (f i) (wloc i ω)) 2 ℙ := fun i ↦
    (memLp_two_of_integrable_norm_sq ((hg_meas i).comp
      (((dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i).measurable hξ_meas).prodMk
        (hξ_meas t k i))).aestronglyMeasurable (hg_L2 i)).sub
      (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (hw_L2 i))
  have hcross : ∫ ω, ⟪U ω, e_noise ω⟫ ∂ℙ = 0 := by
    have hzero_i : ∀ i : Fin C,
        ∫ ω, ⟪U ω, g i (wloc i ω) (ξ t k i ω) - gradient (f i) (wloc i ω)⟫ ∂ℙ = 0 :=
      fun i ↦ by
      have hw_dep := dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i
      exact integral_inner_stochGrad_sub_eq_zero (hf_sm i) (hg_meas i)
        (hU_dep.measurable hξ_meas) (hw_dep.measurable hξ_meas) (hξ_meas t k i)
        ((hU_dep.prodMk hw_dep).indepFun_of_notMem hξ_meas hξ_indep
          (notMem_pastIndices_self C E t k i))
        hU_L2 (hw_L2 i) (hg_L2 i) (h_unbiased i) (h_int_g i)
    simp_rw [show ∀ ω, ⟪U ω, e_noise ω⟫ = ∑ i : Fin C, p i *
        ⟪U ω, g i (wloc i ω) (ξ t k i ω) - gradient (f i) (wloc i ω)⟫ from fun ω ↦ by
      simp only [e_noise, wloc, inner_sum, inner_smul_right]]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_inner_of_memLp_two hU_L2 (he_i i)).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hzero_i i, mul_zero]
  exact ⟨memLp_two_finsetSum Finset.univ fun i _ ↦ (he_i i).const_smul (p i), hcross,
    integral_norm_sq_weighted_stochGrad_sub_le hf_sm hg_meas hξ_meas hξ_indep
      (notMem_pastIndices_self C E t k)
      (fun i ↦ dependsOnlyOn_fedProxLocal p α γ E w0 hg_meas ξ t k i)
      hw_L2 hg_L2 h_unbiased h_int_g h_var⟩

omit [IsProbabilityMeasure ℙ] in
/-- Integrability and weighted expected bounds for the per-step FedProx local divergence and local
deviation sums. -/
theorem fedProx_weighted_div_dev_step_le {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin C, p i = 1) {α G : ℝ} {γ : ℕ → ℝ} {E t k : ℕ} (hk : k < E)
    (hα : 0 < α) (hγ0 : 0 ≤ γ t) (hγα : γ t ≤ 1 / α) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hg_L2 : ∀ t' k' i, (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable (fun ω ↦
      ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ m < E, ∀ i, ∫ ω,
      ‖g i (fedProxLocal p α γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2)
    (hwbar_k_L2 : MemLp (fedProxAvg p α γ E w0 g ξ t k) 2 ℙ)
    (hwbar_0_L2 : MemLp (fedProxAvg p α γ E w0 g ξ t 0) 2 ℙ)
    (hw_L2 : ∀ i, MemLp (fedProxLocal p α γ E w0 g ξ t k i) 2 ℙ) :
    Integrable (fun ω ↦ ∑ i : Fin C, p i * ‖fedProxAvg p α γ E w0 g ξ t k ω -
      fedProxLocal p α γ E w0 g ξ t k i ω‖ ^ 2) ℙ ∧
    Integrable (fun ω ↦ ∑ i : Fin C, p i * ‖fedProxLocal p α γ E w0 g ξ t k i ω -
      fedProxAvg p α γ E w0 g ξ t 0 ω‖ ^ 2) ℙ ∧
    (∫ ω, ∑ i : Fin C, p i * ‖fedProxAvg p α γ E w0 g ξ t k ω -
        fedProxLocal p α γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤ 4 * (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2) ∧
    (∫ ω, ∑ i : Fin C, p i * ‖fedProxLocal p α γ E w0 g ξ t k i ω -
        fedProxAvg p α γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤ (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2) := by
  have hdiv : ∀ i : Fin C, Integrable (fun ω ↦
      ‖fedProxAvg p α γ E w0 g ξ t k ω - fedProxLocal p α γ E w0 g ξ t k i ω‖ ^ 2) ℙ :=
    fun i ↦ integrable_norm_sq_of_memLp_two (hwbar_k_L2.sub (hw_L2 i))
  have hdev : ∀ i : Fin C, Integrable (fun ω ↦
      ‖fedProxLocal p α γ E w0 g ξ t k i ω - fedProxAvg p α γ E w0 g ξ t 0 ω‖ ^ 2) ℙ :=
    fun i ↦ integrable_norm_sq_of_memLp_two ((hw_L2 i).sub hwbar_0_L2)
  exact ⟨integrable_finsetSum _ fun i _ ↦ (hdiv i).const_mul _,
    integrable_finsetSum _ fun i _ ↦ (hdev i).const_mul _,
    integral_weighted_le Finset.univ p (fun i _ ↦ hp i) hsum (fun i _ ↦ hdiv i) fun i _ ↦
      fedProx_local_divergence_step_le hp hsum hα hγ0 hγα w0 hg_meas hξ_meas i
        (fun m hm j ↦ hg_L2 t m j (.inr ⟨rfl, hm.trans hk⟩))
        (fun m hm j ↦ hG m (hm.trans hk) j),
    integral_weighted_le Finset.univ p (fun i _ ↦ hp i) hsum (fun i _ ↦ hdev i) fun i _ ↦
      fedProx_local_deviation_step_le hsum hα hγ0 hγα w0 hg_meas hξ_meas i
        (fun m hm ↦ hg_L2 t m i (.inr ⟨rfl, hm.trans hk⟩))
        (fun m hm ↦ hG m (hm.trans hk) i)⟩

end SharedStochHelpers

end Papers.arxiv_2410_05545
